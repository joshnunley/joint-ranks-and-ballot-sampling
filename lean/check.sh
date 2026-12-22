#!/usr/bin/env bash
# Run from a checkout with the pinned dependencies already built.
set -euo pipefail
cd "$(dirname "$0")/.."
out="$(mktemp -d "${TMPDIR:-/tmp}/joint-ranks.XXXXXXXX")"
trap 'rm -r -- "$out"' EXIT
packages="${MATHLIB_PACKAGES:-$PWD/.lake/packages}"
export LEAN_PATH="$out"
for dir in "$packages"/*/.lake/build/lib/lean; do
  if [[ -d "$dir" ]]; then export LEAN_PATH="$LEAN_PATH:$dir"; fi
done
mathlib="$(git -C "$packages/mathlib" rev-parse HEAD)"
printf 'Mathlib checkout %s\n' "$mathlib"
test "$mathlib" = 0df444a360eaa60ab8c11dca51a86af692955474
test -z "${PYTHONOPTIMIZE:-}" || { echo 'Enable Python assertions.' >&2; exit 1; }
version="$(lean --version)"
printf '%s\n' "$version"
[[ "$version" == *"version 4.33.1,"* ]] || { echo 'Expected Lean 4.33.1.' >&2; exit 1; }
modules=()
while read -r file; do modules+=("${file%.lean}"); done < lean/modules.txt
reports=0
all_names=()
for mod in "${modules[@]}"; do
  src="lean/$mod.lean"
  log="$out/$mod.log"
  printf '\nChecking %s\n' "$src"
  if grep -En '(^|[^[:alnum:]_])(axiom|admit|sorry|sorryAx|unsafe|native_decide|run_tac|implemented_by|extern)([^[:alnum:]_]|$)' "$src"; then
    echo "Unexpected construct in $src" >&2
    exit 1
  fi
  if ! lean -DwarningAsError=true -R lean -o "$out/$mod.olean" "$src" > "$log" 2>&1; then
    cat "$log"
    exit 1
  fi
  cat "$log"
  # A report is required for every explicit #print command, in source order.
  sed -n 's/^#print axioms //p' "$src" | sed '/^JointRanks\./!s/^/JointRanks./' > "$out/names"
  test -s "$out/names"
  sed -nE "s/^'([^']+)' (depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms)$/\1/p" "$log" > "$out/reports"
  if ! diff -u "$out/names" "$out/reports" || grep -Eq 'warning:|error:|sorryAx' "$log"; then
    echo "Check diagnostics and dependencies for $mod" >&2
    exit 1
  fi
  while read -r theorem; do all_names+=("$theorem"); done < "$out/names"
  reports=$((reports + $(wc -l < "$out/reports")))
done
for f in lean/*.lean; do
  test -f "$out/$(basename "$f" .lean).olean" || { echo "Omitted $f" >&2; exit 1; }
done
# Check the union of the declarations as well as the separate import trees.
for mod in "${modules[@]}"; do printf 'import %s\n' "$mod"; done > "$out/Combined.lean"
lean -DwarningAsError=true "$out/Combined.lean"
printf 'Combined import passed.\n'
printf '\nChecked %d modules and %d axiom reports.\n' "${#modules[@]}" "$reports"
lean --run tests/KernelReplay.lean "${modules[@]}" CHECK "${all_names[@]}"
python3 -B interface.py "$out/Precision.log"
