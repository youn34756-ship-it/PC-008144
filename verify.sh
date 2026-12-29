#!/usr/bin/env bash
# Run with lean 4.35.0 on PATH and a prepared mathlib build on LEAN_PATH.
set -euo pipefail
p=$(cd "$(dirname "$0")" && pwd)
d=$(mktemp -d)

# Keep the temporary build private to this run. Set TMPDIR to choose a filesystem.
lean --version
test -n "${LEAN_PATH:-}"
mods=$(cat "$p/modules.txt")
cp "$p"/submission/*.lean "$d/"
# lake env can supply relative paths. Resolve them before changing directory.
IFS=: read -r -a dirs <<< "$LEAN_PATH"
paths=.
for dir in "${dirs[@]}"; do
  if [[ -n "$dir" ]]; then paths="$paths:$(realpath -m "$dir")"; fi
done
export LEAN_PATH="$paths"
cd "$d"
for m in $mods; do
  echo "$m"
  lean -j3 -s65536 -o "$m.olean" "$m.lean"
done
lean -s65536 "$p/ScopeAudit.lean"
mapfile -t deps < <(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
lean -s65536 --run "$p/RecheckAll.lean" "${deps[@]}" -- $mods
