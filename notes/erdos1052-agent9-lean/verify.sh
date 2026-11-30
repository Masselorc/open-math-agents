#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
mathlib=$(cd -- "${1:?Usage: verify.sh MATHLIB_CHECKOUT PRIMITIVE_DIVISOR_FILE}" && pwd)
external=$(realpath -- "${2:?Provide the pinned public PrimitiveDivisor.lean file}")
expected_revision=0df444a360eaa60ab8c11dca51a86af692955474
expected_digest=d58a6392dd7742a189e0bbe3bf8f428ec907069b0211869c53784933f29202eb
test "$(git -C "$mathlib" rev-parse HEAD)" = "$expected_revision"
printf 'Mathlib %s\n' "$expected_revision"
printf '%s  %s\n' "$expected_digest" "$external" | sha256sum -c -
ver=$(lean --version)
printf '%s\n' "$ver"
[[ "$ver" == *'version 4.33.1'* ]]
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir -p "$build/src/MatrixMortality" "$build/out/MatrixMortality"
cp -- "$external" "$build/src/MatrixMortality/PrimitiveDivisor.lean"
cd "$mathlib"
leancheck() {
  lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec lean -j1 -DwarningAsError=true "$@"' bash "$build/out" "$@"
}
run() {
  local module=$1
  shift
  local rc=0
  leancheck "$@" > "$build/lean-current.log" 2>&1 || rc=$?
  cat "$build/lean-current.log"
  printf '%s EXIT=%s\n' "$module" "$rc"
  (( rc == 0 ))
  if grep -qE 'sorryAx|declaration uses .sorry.' "$build/lean-current.log"; then
    echo 'Rejected placeholder proof.'
    return 1
  fi
}
run MatrixMortality.PrimitiveDivisor --root="$build/src" -o "$build/out/MatrixMortality/PrimitiveDivisor.olean" "$build/src/MatrixMortality/PrimitiveDivisor.lean"
for module in HalfOrder LargeDivisors LiteralSquareCut LiteralSeedGlue LiteralFactorRecovery SquareFactorRecovery SequenceAssembly PoweredSourceAssembly PrimitiveAdapter; do
  run "$module" --root="$source_dir" -o "$build/out/$module.olean" "$source_dir/$module.lean"
done
echo KERNEL_CLEAN_REPLAY_EXIT=0
