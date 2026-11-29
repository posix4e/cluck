import Lake
open Lake DSL

/-! The smallest app on silo-os, in a package of its own, as an app of yours would be: one file of Lean
(`Main.lean`) and this one. README.md here says how it becomes a machine. -/

package «hello»

/-- The OS. Here it is the directory two above. An app outside this repository pins a commit instead,
since what is pinned is part of what its image measures:
`require «silo-os» from git "https://github.com/posix4e/cluck" @ "<commit>"`. -/
require «silo-os» from "../.."

/-- Where the OS's own files are, wherever Lake put it: beside this package here, under `.lake/packages`
for an app that takes it from git. -/
def os : FetchM System.FilePath := do
  let some os ← findPackageByName? `«silo-os» | error "this package does not require silo-os"
  return os.dir

/-- The platform as an ordinary process. The image's build starts from the program built as a process,
and as a process it has to link; in the image the OS's own platform takes this one's place. -/
target platformHosted pkg : System.FilePath := do
  let src ← inputTextFile ((← os) / "rt" / "hosted" / "platform.c")
  buildO (pkg.buildDir / "rt" / "platform_hosted.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC"] "cc"

/-- The EFI services as an ordinary process finds them: absent. -/
target efiHosted pkg : System.FilePath := do
  let src ← inputTextFile ((← os) / "rt" / "hosted" / "efi.c")
  buildO (pkg.buildDir / "rt" / "efi_hosted.o") src
    #["-I", (← getLeanIncludeDir).toString] #["-O2", "-fPIC"] "cc"

/-- The app. -/
@[default_target]
lean_exe «hello» where
  root := `Main
  moreLinkObjs := #[platformHosted, efiHosted]
