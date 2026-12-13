import Lake
open Lake DSL System

package shuffle_square where
  version := v!"0.1.0"

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.35.0"

-- Compile only the small executable checker, which has no Mathlib dependencies.
lean_lib Checker where
  precompileModules := true

-- Recreate the untrusted witness before elaborating the proof, including
-- on a clean checkout. Lake tracks changes to the inputs and the result.
target certificate pkg : FilePath := do
  let paths : Array FilePath := #["Makefile", "code/short_table.py", "code/make_certificate.cpp", "code/pack.py"]
  let files ← paths.mapM (fun p => inputTextFile (pkg.dir / p))
  buildFileAfterDep (pkg.dir / "build" / "certificate.txt")
      (Job.collectArray files) fun _ => do
    proc { cmd := "make", args := #["certificate"], cwd := some pkg.dir } (quiet := true)

@[default_target]
lean_lib ShuffleSquare where
  needs := #[certificate]
