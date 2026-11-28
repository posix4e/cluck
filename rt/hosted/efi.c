/* A hosted process has no EFI network device. Lake links this for the
   executable's normal host build. The EFI image links the firmware adapter. */
#include <lean/lean.h>

lean_object * lean_mk_io_user_error(lean_object * message);

static lean_obj_res unavailable(void) {
    return lean_io_result_mk_error(lean_mk_io_user_error(
        lean_mk_string("this target needs EFI boot services")));
}

lean_obj_res silo_efi_mac(void) { return unavailable(); }
lean_obj_res silo_efi_receive(void) { return unavailable(); }
lean_obj_res silo_efi_send(b_lean_obj_arg bytes) { (void)bytes; return unavailable(); }
lean_obj_res silo_efi_millis(void) { return unavailable(); }
lean_obj_res silo_efi_idle(void) { return unavailable(); }
lean_obj_res silo_efi_report(b_lean_obj_arg bytes) { (void)bytes; return unavailable(); }
uint64_t silo_efi_quote_ask(uint64_t address, uint64_t size) { (void)address; (void)size; return ~(uint64_t)0; }

lean_obj_res silo_efi_cvm_info(void) { return lean_io_result_mk_ok(lean_box_uint64(0)); }
lean_obj_res silo_efi_tpm_submit(b_lean_obj_arg cmd) { (void)cmd; return unavailable(); }

uint8_t silo_hv_init(void) { return 0; }
uint32_t silo_hv_post_message(uint32_t conn_id, uint32_t msg_type, b_lean_obj_arg payload) {
    (void)conn_id; (void)msg_type; (void)payload; return 0xffffu;
}
lean_obj_res silo_hv_poll_message(void) { return lean_alloc_sarray(1, 0, 0); }
lean_obj_res silo_hv_signal_event(uint32_t conn_id) { (void)conn_id; return lean_box(0); }
uint64_t silo_hv_shared_boundary(void) { return 0; }
uint64_t silo_hv_shared_pfn(uint64_t address) { (void)address; return 0; }
lean_obj_res silo_hv_diag(void) { return lean_mk_string("hosted"); }
