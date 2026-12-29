#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --paranoid ) ]]; then
  echo "Usage: $0 [--paranoid]" >&2
  exit 2
fi

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
if ! command -v elan >/dev/null; then
  curl -fsSL https://raw.githubusercontent.com/leanprover/elan/v4.2.4/elan-init.sh |
    sh -s -- -y --no-modify-path --default-toolchain none
fi
lake_cmd=(elan run --install "$(cat lean-toolchain)" lake)
"${lake_cmd[@]}" --version

# Lake materializes the pinned git dependencies before running Mathlib's cache tool.
find . -path ./.lake -prune -o -name '*.lean' -exec awk '
  $1 == "import" && $2 ~ /^Mathlib\./ { print $2 }
' {} + | sort -u | xargs "${lake_cmd[@]}" exe cache get

"${lake_cmd[@]}" --wfail build +DimensionReduction
work=$(mktemp -d)
trap 'rm -f "$work/roots" "$work/proof" && rmdir "$work"' EXIT
L1DR_ROOTS="$work/roots" "${lake_cmd[@]}" env lean --stdin -DwarningAsError=true <<'LEAN'
import DimensionReduction
import Lean.Util.CollectAxioms
import Lean.Util.Path

#print axioms L1DR.rank_I
#print axioms L1DR.rank_II
#print axioms L1DR.bound_I
#print axioms L1DR.bound_II

open Lean in
run_cmd do
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  let env ← getEnv
  let mut used : NameSet := {}
  -- Generated lemmas may occur in several modules. Keep a stable order across filesystems.
  let mut roots : Std.TreeSet String := {}
  let mut count : Nat := 0
  for file in ← System.FilePath.walkDir "." (fun dir => pure (dir.fileName != some ".lake")) do
    unless file.extension == some "lean" do continue
    let mod ← moduleNameOfFileName file (some ".")
    let some idx := env.getModuleIdx? mod
      | throwError "{file} is outside the imports of DimensionReduction"
    for name in env.header.moduleData[idx]!.constNames do
      -- leanexport skips unsafe declarations and reads names from the command line.
      let decl ← getConstInfo name
      if decl.isUnsafe then
        throwError "{name} in {mod} is unsafe"
      if let .defnInfo d := decl then
        if d.safety == .partial then
          throwError "{name} in {mod} is partial"
      let root := name.toString
      if root.startsWith "--" || root.contains '\n' ||
          Syntax.decodeNameLit ("`" ++ root) != some name then
        throwError "cannot export {name} in {mod}"
      roots := roots.insert root
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} in {mod} depends on unexpected axiom {ax}"
        used := used.insert ax
    count := count + 1
  if roots.isEmpty then throwError "no local declarations found"
  let some path ← IO.getEnv "L1DR_ROOTS" | throwError "missing export path"
  IO.FS.writeFile path (String.intercalate "\n" roots.toList ++ "\n")
  logInfo m!"Checked all declarations in {count} modules. Axioms used: {used.toList}"
LEAN

if [[ ${1:-} == --paranoid ]]; then
  mapfile -t roots < "$work/roots"
  echo "Exporting ${#roots[@]} local declarations and their dependencies"
  export LEAN_ABORT_ON_PANIC=1
  "${lake_cmd[@]}" env leanexport DimensionReduction -- "${roots[@]}" > "$work/proof"
  "${lake_cmd[@]}" check --paranoid --from-export "$work/proof"
fi
