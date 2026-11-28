/*
Minimal Hyper-V / OpenHCL hardware layer for Azure Confidential VMs (AMD SEV-SNP & Intel TDX)
and standard Hyper-V UEFI guests.

This file does ONLY what Lean cannot do directly:
  - CPUID detection of Hyper-V & Confidential VM isolation config (0x40000000, 0x4000000c);
  - Page-table manipulation (CR3) to map shared pages above the vTOM / SharedGpaBoundary;
  - Hyper-V hypercalls (paravisor hypercall page for HvCallModifySparseGpaPageHostVisibility,
    plus TDX TDG.VP.VMCALL or SEV-SNP GHCB VMGEXIT for host SynIC / VMBus messaging);
  - SynIC SIMP / SIEFP setup in polling mode (no APIC interrupts needed).

All VMBus, GPADL, NVSP, and RNDIS protocol logic lives in pure Lean 4
(Kernel/Vmbus.lean, Kernel/Net/Netvsc.lean).
*/
#include "efi.h"
#include "../boot.h"
#include "../../rt/rt.h"

#define HV_X64_MSR_GUEST_OS_ID  0x40000000u
#define HV_X64_MSR_HYPERCALL    0x40000001u
#define HV_X64_MSR_VP_INDEX     0x40000002u
#define HV_X64_MSR_SCONTROL     0x40000080u
#define HV_X64_MSR_SIEFP        0x40000082u
#define HV_X64_MSR_SIMP         0x40000083u
#define HV_X64_MSR_EOM          0x40000084u
#define HV_X64_MSR_SINT0        0x40000090u
#define VMBUS_MESSAGE_SINT      2u

#define MSR_AMD64_SEV_ES_GHCB   0xc0010130u
#define GHCB_MSR_SEV_INFO_REQ   0x002ULL
#define GHCB_MSR_SEV_INFO_RESP  0x001ULL
#define GHCB_DEFAULT_USAGE      0u
#define GHCB_USAGE_HYPERV_CALL  1u
#define SVM_EXIT_MSR            0x7cULL

#define HVCALL_POST_MESSAGE                             0x005cULL
#define HVCALL_SIGNAL_EVENT                             0x005dULL
#define HVCALL_MODIFY_SPARSE_GPA_PAGE_HOST_VISIBILITY   0x00dbULL
#define HV_HYPERCALL_FAST_BIT                           (1ULL << 16)
#define HV_PARTITION_ID_SELF                            (~0ULL)
#define VMBUS_PAGE_VISIBLE_READ_WRITE                   3u
#define HV_MAX_MODIFY_GPA_REP_COUNT                     510u

#define HV_ISOLATION_NONE 0u
#define HV_ISOLATION_VBS  1u
#define HV_ISOLATION_SNP  2u
#define HV_ISOLATION_TDX  3u

#ifndef HV_SHARED_ARENA_BYTES
#define HV_SHARED_ARENA_BYTES (4u << 20)
#endif

typedef struct __attribute__((packed)) {
    uint64_t partition_id;
    uint32_t host_visibility;
    uint32_t reserved1;
    uint64_t gpa_page_list[HV_MAX_MODIFY_GPA_REP_COUNT];
} HvVisibilityInput;
_Static_assert(sizeof(HvVisibilityInput) == 4096, "HvVisibilityInput page size");

typedef struct __attribute__((packed)) {
    uint32_t connection_id;
    uint32_t reserved;
    uint32_t message_type;
    uint32_t payload_size;
    uint8_t  payload[240];
} HvPostMsgInput;
_Static_assert(sizeof(HvPostMsgInput) == 256, "HvPostMsgInput size");

typedef struct __attribute__((packed)) {
    uint32_t message_type;
    uint8_t  payload_size;
    uint8_t  message_flags;
    uint16_t reserved;
    uint64_t sender;
    uint8_t  payload[240];
} HvMessage;
_Static_assert(sizeof(HvMessage) == 256, "HvMessage size");

typedef union __attribute__((packed)) {
    uint8_t raw[4096];
    struct __attribute__((packed)) {
        uint8_t  pad0[0x1f8];
        uint64_t rax;
        uint8_t  pad1[0x308 - 0x200];
        uint64_t rcx;
        uint64_t rdx;
        uint8_t  pad2[0x390 - 0x318];
        uint64_t sw_exit_code;
        uint64_t sw_exit_info_1;
        uint64_t sw_exit_info_2;
        uint8_t  pad3[0x3f0 - 0x3a8];
        uint8_t  valid_bitmap[16];
        uint8_t  pad4[0xffa - 0x400];
        uint16_t protocol_version;
        uint32_t ghcb_usage;
    } save;
    struct __attribute__((packed)) {
        uint64_t hypercalldata[509];
        uint64_t outputgpa;
        uint64_t io_word;
        uint16_t reserved_pad;
        uint16_t protocol_version;
        uint32_t ghcb_usage;
    } hc;
} HvGhcb;
_Static_assert(sizeof(HvGhcb) == 4096, "HvGhcb size");
_Static_assert(offsetof(HvGhcb, save.rax) == 0x1f8, "ghcb rax");
_Static_assert(offsetof(HvGhcb, save.rcx) == 0x308, "ghcb rcx");
_Static_assert(offsetof(HvGhcb, save.rdx) == 0x310, "ghcb rdx");
_Static_assert(offsetof(HvGhcb, save.sw_exit_code) == 0x390, "ghcb sw_exit_code");
_Static_assert(offsetof(HvGhcb, save.valid_bitmap) == 0x3f0, "ghcb valid_bitmap");
_Static_assert(offsetof(HvGhcb, save.protocol_version) == 0xffa, "ghcb protocol_version");
_Static_assert(offsetof(HvGhcb, save.ghcb_usage) == 0xffc, "ghcb ghcb_usage");
_Static_assert(offsetof(HvGhcb, hc.outputgpa) == 0xfe8, "ghcb hc.outputgpa");
_Static_assert(offsetof(HvGhcb, hc.io_word) == 0xff0, "ghcb hc.io_word");

static bool     hv_ready;
static bool     hv_is_hyperv;
static bool     hv_paravisor;
static uint32_t hv_iso_type;
static uint32_t hv_shared_bits;
static uint64_t hv_shared_boundary;
static uint16_t hv_ghcb_ver;

static void              *hv_hypercall_pg;
static HvVisibilityInput *hv_priv_input_pg;
static HvPostMsgInput    *hv_post_msg_pg;
static volatile HvGhcb   *hv_ghcb;
static volatile HvMessage *hv_simp;
static volatile HvMessage *hv_para_simp;
static bool hv_conf_vmbus = false;
static uint32_t hv_vsp_eax = 0;
static uint8_t           *hv_arena_base;
static size_t             hv_arena_size;
static char               hv_diag_buf[512];

static void cpuid_raw(uint32_t leaf, uint32_t sub, uint32_t *a, uint32_t *b, uint32_t *c, uint32_t *d) {
    uint32_t eax = leaf, ebx = 0, ecx = sub, edx = 0;
    __asm__ volatile("cpuid" : "+a"(eax), "=b"(ebx), "+c"(ecx), "+d"(edx));
    *a = eax; *b = ebx; *c = ecx; *d = edx;
}

static uint64_t rdmsr_raw(uint32_t msr) {
    uint32_t lo = 0, hi = 0;
    __asm__ volatile("rdmsr" : "=a"(lo), "=d"(hi) : "c"(msr));
    return ((uint64_t)hi << 32) | lo;
}

static void wrmsr_raw(uint32_t msr, uint64_t val) {
    __asm__ volatile("wrmsr" : : "c"(msr), "a"((uint32_t)val), "d"((uint32_t)(val >> 32)) : "memory");
}

static inline void vmgexit(void) {
    __asm__ volatile(".byte 0xf3, 0x0f, 0x01, 0xd9" : : : "memory");
}

static inline void ghcb_set_bit(volatile HvGhcb *g, size_t off) {
    size_t bit = off / 8;
    g->save.valid_bitmap[bit / 8] |= (uint8_t)(1u << (bit & 7));
}

static bool ghcb_negotiate(void) {
    uint64_t saved = rdmsr_raw(MSR_AMD64_SEV_ES_GHCB);
    wrmsr_raw(MSR_AMD64_SEV_ES_GHCB, GHCB_MSR_SEV_INFO_REQ);
    vmgexit();
    uint64_t resp = rdmsr_raw(MSR_AMD64_SEV_ES_GHCB);
    wrmsr_raw(MSR_AMD64_SEV_ES_GHCB, saved);
    if ((resp & 0xfffULL) != GHCB_MSR_SEV_INFO_RESP) return false;
    uint16_t max_ver = (uint16_t)((resp >> 48) & 0xffffu);
    hv_ghcb_ver = max_ver >= 2 ? 2 : max_ver;
    return hv_ghcb_ver >= 1;
}

static uint64_t ghcb_msr_read(uint32_t msr) {
    volatile HvGhcb *g = hv_ghcb;
    if (!g) return 0;
    for (size_t i = 0; i < 16; i++) g->save.valid_bitmap[i] = 0;
    g->save.rcx = msr;                ghcb_set_bit(g, offsetof(HvGhcb, save.rcx));
    g->save.sw_exit_code = SVM_EXIT_MSR; ghcb_set_bit(g, offsetof(HvGhcb, save.sw_exit_code));
    g->save.sw_exit_info_1 = 0;       ghcb_set_bit(g, offsetof(HvGhcb, save.sw_exit_info_1));
    g->save.sw_exit_info_2 = 0;       ghcb_set_bit(g, offsetof(HvGhcb, save.sw_exit_info_2));
    g->save.protocol_version = hv_ghcb_ver;
    g->save.ghcb_usage = GHCB_DEFAULT_USAGE;
    __sync_synchronize();
    vmgexit();
    __sync_synchronize();
    uint64_t val = (g->save.rax & 0xffffffffULL) | ((g->save.rdx & 0xffffffffULL) << 32);
    for (size_t i = 0; i < 16; i++) g->save.valid_bitmap[i] = 0;
    return val;
}

static void ghcb_msr_write(uint32_t msr, uint64_t val) {
    volatile HvGhcb *g = hv_ghcb;
    if (!g) return;
    for (size_t i = 0; i < 16; i++) g->save.valid_bitmap[i] = 0;
    g->save.rcx = msr;                ghcb_set_bit(g, offsetof(HvGhcb, save.rcx));
    g->save.rax = val & 0xffffffffULL; ghcb_set_bit(g, offsetof(HvGhcb, save.rax));
    g->save.rdx = val >> 32;          ghcb_set_bit(g, offsetof(HvGhcb, save.rdx));
    g->save.sw_exit_code = SVM_EXIT_MSR; ghcb_set_bit(g, offsetof(HvGhcb, save.sw_exit_code));
    g->save.sw_exit_info_1 = 1;       ghcb_set_bit(g, offsetof(HvGhcb, save.sw_exit_info_1));
    g->save.sw_exit_info_2 = 0;       ghcb_set_bit(g, offsetof(HvGhcb, save.sw_exit_info_2));
    g->save.protocol_version = hv_ghcb_ver;
    g->save.ghcb_usage = GHCB_DEFAULT_USAGE;
    __sync_synchronize();
    vmgexit();
    __sync_synchronize();
    for (size_t i = 0; i < 16; i++) g->save.valid_bitmap[i] = 0;
}

static uint64_t ghcb_hypercall(uint64_t callcode, const void *in, size_t in_len) {
    volatile HvGhcb *g = hv_ghcb;
    if (!g || in_len > sizeof(g->hc.hypercalldata)) return 0xffffULL;
    g->hc.protocol_version = hv_ghcb_ver;
    g->hc.ghcb_usage = GHCB_USAGE_HYPERV_CALL;
    g->hc.outputgpa = 0;
    g->hc.io_word = callcode & 0xffffULL;
    if (in_len) {
        const uint8_t *s = (const uint8_t *)in;
        volatile uint8_t *d = (volatile uint8_t *)g->hc.hypercalldata;
        for (size_t i = 0; i < in_len; i++) d[i] = s[i];
    }
    __sync_synchronize();
    vmgexit();
    __sync_synchronize();
    uint64_t status = g->hc.io_word & 0xffffULL;
    g->hc.ghcb_usage = 0xffffffffu;
    for (size_t i = 0; i < 16; i++) g->save.valid_bitmap[i] = 0;
    return status;
}

static uint64_t tdx_msr_read(uint32_t msr) {
    uint64_t call = 0, mask = 0x3c00;
    register uint64_t r10 __asm__("r10") = 0;
    register uint64_t r11 __asm__("r11") = 0x1f; /* EXIT_REASON_MSR_READ */
    register uint64_t r12 __asm__("r12") = msr;
    register uint64_t r13 __asm__("r13") = 0;
    __asm__ volatile(".byte 0x66,0x0f,0x01,0xcc"
                     : "+a"(call), "+c"(mask), "+r"(r10), "+r"(r11), "+r"(r12), "+r"(r13)
                     : : "cc", "memory");
    return (call == 0 && r10 == 0) ? r11 : 0;
}

static void tdx_msr_write(uint32_t msr, uint64_t val) {
    uint64_t call = 0, mask = 0x3c00;
    register uint64_t r10 __asm__("r10") = 0;
    register uint64_t r11 __asm__("r11") = 0x20; /* EXIT_REASON_MSR_WRITE */
    register uint64_t r12 __asm__("r12") = msr;
    register uint64_t r13 __asm__("r13") = val;
    __asm__ volatile(".byte 0x66,0x0f,0x01,0xcc"
                     : "+a"(call), "+c"(mask), "+r"(r10), "+r"(r11), "+r"(r12), "+r"(r13)
                     : : "cc", "memory");
}

static uint64_t tdx_last_r10, tdx_last_r11;

static uint64_t tdx_hypercall(uint64_t control, uint64_t param1, uint64_t param2) {
    /* Match Linux __tdx_hypercall: expose RDX|RBX|RSI|RDI|R8..R15 (0xFFCC) */
    uint64_t call = 0, mask = 0xffccULL;
    uint64_t rdx = param1;
    register uint64_t r8  __asm__("r8")  = param2;
    register uint64_t r9  __asm__("r9")  = 0;
    register uint64_t r10 __asm__("r10") = control;
    register uint64_t r11 __asm__("r11") = 0xdeadbeefULL;
    register uint64_t r12 __asm__("r12") = 0;
    register uint64_t r13 __asm__("r13") = 0;
    register uint64_t r14 __asm__("r14") = 0;
    register uint64_t r15 __asm__("r15") = 0;
    uint64_t rsi = 0, rdi = 0;
    __asm__ volatile(
        "pushq %%rbx\n\t"
        "xorl %%ebx, %%ebx\n\t"
        ".byte 0x66,0x0f,0x01,0xcc\n\t"
        "popq %%rbx"
        : "+a"(call), "+c"(mask), "+d"(rdx), "+S"(rsi), "+D"(rdi),
          "+r"(r8), "+r"(r9), "+r"(r10), "+r"(r11), "+r"(r12), "+r"(r13), "+r"(r14), "+r"(r15)
        : : "cc", "memory");
    tdx_last_r10 = r10;
    tdx_last_r11 = r11;
    return call == 0 ? r11 : 0xffffULL;
}

static uint64_t hv_std_hypercall(uint64_t control, uint64_t input_gpa, uint64_t output_gpa) {
    if (!hv_hypercall_pg) return 0xffffULL;
    uint64_t status = 0;
    register uint64_t r8 __asm__("r8") = output_gpa;
    __asm__ volatile("call *%4"
                     : "=a"(status), "+c"(control), "+d"(input_gpa), "+r"(r8)
                     : "r"(hv_hypercall_pg)
                     : "cc", "memory", "r9", "r10", "r11");
    return status;
}

static uint64_t host_msr_read(uint32_t msr) {
    if (hv_paravisor) {
        if (hv_iso_type == HV_ISOLATION_TDX) return tdx_msr_read(msr);
        if (hv_iso_type == HV_ISOLATION_SNP) return ghcb_msr_read(msr);
    }
    return rdmsr_raw(msr);
}

static void host_msr_write(uint32_t msr, uint64_t val) {
    if (hv_paravisor) {
        if (hv_iso_type == HV_ISOLATION_TDX) { tdx_msr_write(msr, val); return; }
        if (hv_iso_type == HV_ISOLATION_SNP) { ghcb_msr_write(msr, val); return; }
    }
    wrmsr_raw(msr, val);
}

static uint64_t alloc_pages_zero(size_t pages, uint32_t mem_type) {
    uint64_t addr = 0;
    if (efi_system_table->boot->allocate_pages(0, mem_type, pages, &addr) != 0 || !addr) return 0;
    memset((void *)(uintptr_t)addr, 0, pages * 4096u);
    return addr;
}

/* Map a single 4 KiB page at VA == pa with physical address (pa | shared_boundary). */
static bool map_decrypted_4k(uint64_t pa) {
    if (hv_shared_boundary == 0) return true;
    pa &= ~0xfffULL;
    uint64_t cr0 = 0, cr3 = 0, cr4 = 0;
    __asm__ volatile("mov %%cr0, %0" : "=r"(cr0));
    __asm__ volatile("mov %%cr3, %0" : "=r"(cr3));
    __asm__ volatile("mov %%cr4, %0" : "=r"(cr4));

    bool wp = (cr0 & (1ULL << 16)) != 0;
    if (wp) {
        uint64_t cr0_nw = cr0 & ~(1ULL << 16);
        __asm__ volatile("mov %0, %%cr0" : : "r"(cr0_nw) : "memory");
    }

    uint64_t addr_mask = 0x000ffffffffff000ULL & ~hv_shared_boundary;
    uint64_t *tbl = (uint64_t *)(uintptr_t)(cr3 & addr_mask);
    int top_level = (cr4 & (1ULL << 12)) ? 5 : 4; /* LA57 */

    bool ok = true;
    for (int level = top_level; level > 1; level--) {
        size_t idx = (size_t)((pa >> (12 + 9 * (level - 1))) & 0x1ffu);
        uint64_t e = tbl[idx];
        if (!(e & 1ULL)) {
            uint64_t nt = alloc_pages_zero(1, 4);
            if (!nt) { ok = false; break; }
            tbl[idx] = nt | 0x03ULL;
            tbl = (uint64_t *)(uintptr_t)nt;
        } else if (e & (1ULL << 7)) {
            /* Split 1 GiB (level==3) or 2 MiB (level==2) huge page */
            uint64_t nt = alloc_pages_zero(1, 4);
            if (!nt) { ok = false; break; }
            uint64_t *sub = (uint64_t *)(uintptr_t)nt;
            uint64_t huge_mask = (level == 3) ? 0x000fffffc0000000ULL : 0x000fffffffe00000ULL;
            uint64_t base = e & huge_mask & ~hv_shared_boundary;
            uint64_t flags = e & 0x67ULL;
            uint64_t step = (level == 3) ? (2ULL << 20) : 4096ULL;
            uint64_t leaf_flags = (level == 3) ? (flags | (1ULL << 7)) : flags;
            /* Keep NX bit (bit 63) if set */
            uint64_t nx = e & (1ULL << 63);
            for (size_t i = 0; i < 512; i++) {
                sub[i] = (base + i * step) | leaf_flags | nx;
            }
            tbl[idx] = nt | 0x03ULL;
            tbl = sub;
        } else {
            tbl = (uint64_t *)(uintptr_t)(e & addr_mask);
        }
    }

    if (ok) {
        size_t pt_idx = (size_t)((pa >> 12) & 0x1ffu);
        tbl[pt_idx] = (pa | hv_shared_boundary) | 0x03ULL; /* P | RW, WB */
        __asm__ volatile("invlpg (%0)" : : "r"((uintptr_t)pa) : "memory");
    }

    if (wp) {
        __asm__ volatile("mov %0, %%cr0" : : "r"(cr0) : "memory");
    }
    return ok;
}

static bool mark_pages_host_visible(uint64_t base_pa, size_t page_count) {
    if (hv_shared_boundary == 0) return true;
    size_t done = 0;
    while (done < page_count) {
        size_t batch = page_count - done;
        if (batch > HV_MAX_MODIFY_GPA_REP_COUNT) batch = HV_MAX_MODIFY_GPA_REP_COUNT;
        memset(hv_priv_input_pg, 0, sizeof(*hv_priv_input_pg));
        hv_priv_input_pg->partition_id = HV_PARTITION_ID_SELF;
        hv_priv_input_pg->host_visibility = VMBUS_PAGE_VISIBLE_READ_WRITE;
        for (size_t i = 0; i < batch; i++) {
            hv_priv_input_pg->gpa_page_list[i] = (base_pa >> 12) + done + i;
        }
        size_t rep_start = 0;
        while (rep_start < batch) {
            uint64_t ctrl = HVCALL_MODIFY_SPARSE_GPA_PAGE_HOST_VISIBILITY
                          | ((uint64_t)batch << 32)
                          | ((uint64_t)rep_start << 48);
            uint64_t ret = hv_std_hypercall(ctrl, (uint64_t)(uintptr_t)hv_priv_input_pg, 0);
            uint16_t status = (uint16_t)(ret & 0xffffu);
            if (status != 0) return false;
            size_t processed = (size_t)((ret >> 32) & 0xfffu);
            if (processed == 0 || processed >= batch) break;
            if (processed <= rep_start) return false;
            rep_start = processed;
        }
        done += batch;
    }
    for (size_t i = 0; i < page_count; i++) {
        if (!map_decrypted_4k(base_pa + i * 4096ULL)) return false;
    }
    /* Flush TLB cleanly */
    uint64_t cr3 = 0;
    __asm__ volatile("mov %%cr3, %0; mov %0, %%cr3" : "=&r"(cr3) : : "memory");
    memset((void *)(uintptr_t)base_pa, 0, page_count * 4096u);
    return true;
}

static size_t diag_append_str(char *dst, size_t pos, size_t cap, const char *s) {
    while (*s && pos + 1 < cap) dst[pos++] = *s++;
    dst[pos] = 0;
    return pos;
}

static size_t diag_append_hex(char *dst, size_t pos, size_t cap, uint64_t v, int digits) {
    static const char hd[] = "0123456789abcdef";
    for (int i = (digits - 1) * 4; i >= 0 && pos + 1 < cap; i -= 4)
        dst[pos++] = hd[(v >> i) & 0xf];
    dst[pos] = 0;
    return pos;
}

void silo_hv_detect_cvm(uint64_t *out_packed) {
    uint32_t a = 0, b = 0, c = 0, d = 0;
    cpuid_raw(1, 0, &a, &b, &c, &d);
    if (!((c >> 31) & 1u)) { *out_packed = 0; return; }
    cpuid_raw(0x40000000u, 0, &a, &b, &c, &d);
    uint32_t sig[3] = {b, c, d};
    if (memcmp(sig, "Microsoft Hv", 12) != 0) { *out_packed = 0; return; }
    uint32_t max_hv = a;
    uint32_t iso_type = 0, paravisor = 0, sbits = 0;
    if (max_hv >= 0x4000000cu) {
        uint32_t priv_hi = 0;
        cpuid_raw(0x40000003u, 0, &a, &b, &c, &d);
        priv_hi = b;
        if (priv_hi & (1u << 22)) { /* HV_ISOLATION */
            cpuid_raw(0x4000000cu, 0, &a, &b, &c, &d);
            paravisor = a & 1u;
            iso_type = b & 0xfu;
            if (b & (1u << 5)) sbits = (b >> 6) & 0x3fu;
        }
    }
    *out_packed = (uint64_t)iso_type
                | (1ULL << 8)
                | ((uint64_t)paravisor << 9)
                | ((uint64_t)sbits << 16);
}

uint8_t silo_hv_init(void) {
    if (hv_ready) return 1;
    uint64_t packed = 0;
    silo_hv_detect_cvm(&packed);
    hv_is_hyperv = ((packed >> 8) & 1u) != 0;
    if (!hv_is_hyperv) return 0;

    hv_iso_type    = (uint32_t)(packed & 0xffu);
    hv_paravisor   = ((packed >> 9) & 1u) != 0;
    hv_shared_bits = (uint32_t)((packed >> 16) & 0xffu);
    hv_shared_boundary = hv_shared_bits ? (1ULL << hv_shared_bits) : 0;

    size_t dp = 0; hv_diag_buf[0] = 0;
    dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), "hv iso=");
    dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), hv_iso_type, 1);
    dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " pv=");
    dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), hv_paravisor ? 1 : 0, 1);
    dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " sbits=");
    dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), hv_shared_bits, 2);

    /* 1. Ensure Guest OS ID and Hypercall page are enabled on paravisor / hypervisor */
    uint64_t os_id = rdmsr_raw(HV_X64_MSR_GUEST_OS_ID);
    if (os_id == 0) {
        os_id = 0x8100000100000000ULL;
        wrmsr_raw(HV_X64_MSR_GUEST_OS_ID, os_id);
    }
    uint64_t hc_msr = rdmsr_raw(HV_X64_MSR_HYPERCALL);
    if (hc_msr & 1ULL) {
        hv_hypercall_pg = (void *)(uintptr_t)(hc_msr & ~0xfffULL);
    } else {
        uint64_t pg = alloc_pages_zero(1, 1); /* EfiLoaderCode (executable) */
        if (!pg) { dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " err=hc_alloc"); return 0; }
        wrmsr_raw(HV_X64_MSR_HYPERCALL, pg | 1ULL);
        hv_hypercall_pg = (void *)(uintptr_t)pg;
    }
    dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " hc=");
    dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), (uint64_t)(uintptr_t)hv_hypercall_pg, 12);

    /* 2. On SEV-SNP with paravisor: negotiate GHCB and map the paravisor-provided GHCB page */
    if (hv_paravisor && hv_iso_type == HV_ISOLATION_SNP) {
        if (!ghcb_negotiate()) {
            dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " err=ghcb_neg");
            return 0;
        }
        uint64_t ghcb_gpa = rdmsr_raw(MSR_AMD64_SEV_ES_GHCB) & ~0xfffULL;
        uint64_t ghcb_pa = ghcb_gpa & ~hv_shared_boundary;
        if (!map_decrypted_4k(ghcb_pa)) {
            dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " err=ghcb_map");
            return 0;
        }
        hv_ghcb = (volatile HvGhcb *)(uintptr_t)ghcb_pa;
        dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " ghcb=");
        dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), ghcb_pa, 12);
    }

    /* Also write Guest OS ID to host hypervisor when paravisor is present */
    if (hv_paravisor) {
        if (host_msr_read(HV_X64_MSR_GUEST_OS_ID) == 0) {
            host_msr_write(HV_X64_MSR_GUEST_OS_ID, os_id);
        }
    }

    /* 3. Private input page for paravisor hypercalls (HvCallModifySparseGpaPageHostVisibility) */
    uint64_t priv_pa = alloc_pages_zero(1, 4);
    if (!priv_pa) { dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " err=priv_alloc"); return 0; }
    hv_priv_input_pg = (HvVisibilityInput *)(uintptr_t)priv_pa;

    /* Detect Confidential VMBus (CPUID 0x40000082 bit 3) when paravisor is present */
    if (hv_paravisor) {
        uint32_t va = 0, vb = 0, vc = 0, vd = 0;
        cpuid_raw(0x40000082u, 0, &va, &vb, &vc, &vd);
        hv_vsp_eax = va;
        hv_conf_vmbus = ((va & (1u << 3)) != 0);
        dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " vsp=");
        dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), hv_vsp_eax, 4);
        dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " cvmb=");
        dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), hv_conf_vmbus ? 1 : 0, 1);
    }

    /* 4. Allocate post_msg page: PRIVATE when Confidential VMBus, host-visible otherwise */
    uint64_t pmsg_pa = alloc_pages_zero(1, 4);
    if (!pmsg_pa || (!hv_conf_vmbus && !mark_pages_host_visible(pmsg_pa, 1))) {
        dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " err=pmsg_vis");
        return 0;
    }
    hv_post_msg_pg = (HvPostMsgInput *)(uintptr_t)pmsg_pa;

    /* 5. Allocate and decrypt the 4 MiB shared arena and register with hw.c */
    size_t arena_pages = HV_SHARED_ARENA_BYTES / 4096u;
    uint64_t arena_pa = alloc_pages_zero(arena_pages, 4);
    if (!arena_pa || !mark_pages_host_visible(arena_pa, arena_pages)) {
        dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " err=arena_vis");
        return 0;
    }
    hv_arena_base = (uint8_t *)(uintptr_t)arena_pa;
    hv_arena_size = HV_SHARED_ARENA_BYTES;
    silo_hw_set_arena(hv_arena_base, hv_arena_size);
    dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " arena=");
    dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), arena_pa, 12);

    /* 6. Map and enable SynIC SIMP & SIEFP in polling mode on host hypervisor */
    uint64_t simp_msr = host_msr_read(HV_X64_MSR_SIMP);
    uint64_t siefp_msr = host_msr_read(HV_X64_MSR_SIEFP);
    uint64_t simp_pa = 0, siefp_pa = 0;

    if (hv_paravisor) {
        simp_pa = (simp_msr & ~0xfffULL) & ~hv_shared_boundary;
        siefp_pa = (siefp_msr & ~0xfffULL) & ~hv_shared_boundary;
        if (!simp_pa || !siefp_pa || !map_decrypted_4k(simp_pa) || !map_decrypted_4k(siefp_pa)) {
            dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " err=synic_map");
            return 0;
        }
        uint64_t cr3 = 0;
        __asm__ volatile("mov %%cr3, %0; mov %0, %%cr3" : "=&r"(cr3) : : "memory");
        host_msr_write(HV_X64_MSR_SIMP, simp_msr | 1ULL);
        host_msr_write(HV_X64_MSR_SIEFP, siefp_msr | 1ULL);
    } else {
        simp_pa = alloc_pages_zero(1, 4);
        siefp_pa = alloc_pages_zero(1, 4);
        if (!simp_pa || !siefp_pa ||
            !mark_pages_host_visible(simp_pa, 1) ||
            !mark_pages_host_visible(siefp_pa, 1)) {
            dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " err=synic_alloc");
            return 0;
        }
        host_msr_write(HV_X64_MSR_SIMP, simp_pa | 1ULL);
        host_msr_write(HV_X64_MSR_SIEFP, siefp_pa | 1ULL);
    }
    hv_simp = (volatile HvMessage *)(uintptr_t)simp_pa;

    /* Configure SINT2 in polling mode (vector=0x20, masked=0, auto_eoi=1, polling=1) so Hyper-V
       delivers SynIC messages to SIMP[2] without asserting APIC interrupts. */
    if (hv_conf_vmbus) {
        /* Confidential VMBus: allocate PRIVATE paravisor SIMP & SIEFP and enable paravisor SynIC */
        uint64_t psimp_pa = alloc_pages_zero(1, 4);
        uint64_t psiefp_pa = alloc_pages_zero(1, 4);
        if (!psimp_pa || !psiefp_pa) {
            dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " err=psynic_alloc");
            return 0;
        }
        wrmsr_raw(HV_X64_MSR_SIMP, psimp_pa | 1ULL);
        wrmsr_raw(HV_X64_MSR_SIEFP, psiefp_pa | 1ULL);
        hv_para_simp = (volatile HvMessage *)(uintptr_t)psimp_pa;
    }

    uint64_t sint2_old = host_msr_read(HV_X64_MSR_SINT0 + VMBUS_MESSAGE_SINT);
    uint64_t sint2 = (sint2_old & ~0x1fffffULL) | 0x20ULL | (1ULL << 17) | (1ULL << 18);
    host_msr_write(HV_X64_MSR_SINT0 + VMBUS_MESSAGE_SINT, sint2);
    if (hv_paravisor) {
        /* proxy=0 when Confidential VMBus (paravisor owns VMBus), proxy=1 otherwise */
        uint64_t ps2 = hv_conf_vmbus ? (sint2 & ~(1ULL << 17)) : (sint2 | (1ULL << 20));
        wrmsr_raw(HV_X64_MSR_SINT0 + VMBUS_MESSAGE_SINT, ps2);
        if (hv_conf_vmbus) {
            wrmsr_raw(HV_X64_MSR_SCONTROL, rdmsr_raw(HV_X64_MSR_SCONTROL) | 1ULL);
        }
    }
    dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " s2o=");
    dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), sint2_old, 8);
    dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " s2a=");
    dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), host_msr_read(HV_X64_MSR_SINT0 + VMBUS_MESSAGE_SINT), 8);

    uint64_t sctrl = host_msr_read(HV_X64_MSR_SCONTROL);
    host_msr_write(HV_X64_MSR_SCONTROL, sctrl | 1ULL);

    dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " sm=");
    dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), simp_msr, 16);
    dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " pm=");
    dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), rdmsr_raw(HV_X64_MSR_SIMP), 12);
    dp = diag_append_str(hv_diag_buf, dp, sizeof(hv_diag_buf), " vp=");
    dp = diag_append_hex(hv_diag_buf, dp, sizeof(hv_diag_buf), host_msr_read(HV_X64_MSR_VP_INDEX), 4);
    hv_ready = true;
    return 1;
}

uint32_t silo_hv_post_message(uint32_t conn_id, uint32_t msg_type, b_lean_obj_arg payload) {
    if (!hv_ready) return 0xffffu;
    size_t len = lean_sarray_size(payload);
    if (len > 240u) return 0xffffu;

    HvPostMsgInput *msg = hv_post_msg_pg;
    memset(msg, 0, sizeof(*msg));
    msg->connection_id = conn_id;
    msg->reserved = 0;
    msg->message_type = msg_type;
    msg->payload_size = (uint32_t)len;
    if (len) memcpy(msg->payload, lean_sarray_cptr(payload), len);
    __sync_synchronize();

    uint64_t status = 0xffffULL;
    if (hv_paravisor && !hv_conf_vmbus) {
        if (hv_iso_type == HV_ISOLATION_TDX) {
            status = tdx_hypercall(HVCALL_POST_MESSAGE, (uint64_t)(uintptr_t)msg, 0);
        } else if (hv_iso_type == HV_ISOLATION_SNP) {
            status = ghcb_hypercall(HVCALL_POST_MESSAGE, msg, sizeof(*msg));
        }
    } else {
        status = hv_std_hypercall(HVCALL_POST_MESSAGE, (uint64_t)(uintptr_t)msg, 0);
    }
    return (uint32_t)(status & 0xffffu);
}

lean_obj_res silo_hv_poll_message(void) {
    volatile HvMessage *base = (hv_conf_vmbus && hv_para_simp) ? hv_para_simp : hv_simp;
    if (!hv_ready || !base) return lean_alloc_sarray(1, 0, 0);
    volatile HvMessage *slot = &base[VMBUS_MESSAGE_SINT];
    __sync_synchronize();
    uint32_t mtype = slot->message_type;
    if (mtype == 0) return lean_alloc_sarray(1, 0, 0);
    uint8_t plen = slot->payload_size;
    if (plen > 240u) plen = 240u;
    uint8_t flags = slot->message_flags;

    lean_object *out = lean_alloc_sarray(1, plen, plen);
    uint8_t *dst = lean_sarray_cptr(out);
    for (size_t i = 0; i < plen; i++) dst[i] = slot->payload[i];

    __sync_synchronize();
    slot->message_type = 0;
    __sync_synchronize();
    if (flags & 1u) {
        if (hv_conf_vmbus) wrmsr_raw(HV_X64_MSR_EOM, 0);
        else host_msr_write(HV_X64_MSR_EOM, 0);
    }
    return out;
}

lean_obj_res silo_hv_signal_event(uint32_t conn_id) {
    if (!hv_ready) return lean_box(0);
    uint64_t sig_in = (uint64_t)(conn_id & 0x00ffffffu);
    if (hv_paravisor) {
        if (hv_iso_type == HV_ISOLATION_TDX) {
            (void)tdx_hypercall(HVCALL_SIGNAL_EVENT | HV_HYPERCALL_FAST_BIT, sig_in, 0);
        } else if (hv_iso_type == HV_ISOLATION_SNP) {
            (void)ghcb_hypercall(HVCALL_SIGNAL_EVENT, &sig_in, sizeof(sig_in));
        }
    } else {
        (void)hv_std_hypercall(HVCALL_SIGNAL_EVENT | HV_HYPERCALL_FAST_BIT, sig_in, 0);
    }
    return lean_box(0);
}

uint64_t silo_hv_shared_boundary(void) {
    return hv_shared_boundary;
}

uint64_t silo_hv_shared_pfn(uint64_t address) {
    uint64_t start = (uint64_t)(uintptr_t)hv_arena_base;
    if (!hv_ready || !hv_arena_base || address < start || address - start >= hv_arena_size)
        rt_stop("a Hyper-V driver asked for the PFN of an address outside its shared arena");
    return address >> 12;
}

lean_obj_res silo_hv_diag(void) {
    static char out[600];
    size_t p = 0;
    p = diag_append_str(out, p, sizeof(out), hv_diag_buf);

    if (hv_simp) {
        p = diag_append_str(out, p, sizeof(out), " m2=");
        p = diag_append_hex(out, p, sizeof(out), hv_simp[VMBUS_MESSAGE_SINT].message_type, 4);
    }
    if (hv_para_simp) {
        p = diag_append_str(out, p, sizeof(out), " pm2=");
        p = diag_append_hex(out, p, sizeof(out), hv_para_simp[VMBUS_MESSAGE_SINT].message_type, 4);
    }
    if (hv_iso_type == HV_ISOLATION_TDX) {
        p = diag_append_str(out, p, sizeof(out), " tr10=");
        p = diag_append_hex(out, p, sizeof(out), tdx_last_r10, 8);
        p = diag_append_str(out, p, sizeof(out), " tr11=");
        p = diag_append_hex(out, p, sizeof(out), tdx_last_r11, 8);
    }
    return lean_mk_string(out);
}
