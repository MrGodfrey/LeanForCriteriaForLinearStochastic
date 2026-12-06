#!/usr/bin/env bash
set -eu
: "${CANDIDATE:?path to built arxiv/2610.14975}" "${ORIGINAL:?path to built original formalization directory}"
audit_dir="$(cd "$(dirname "$0")" && pwd)"
p="$(cd "$CANDIDATE" && lake env printenv LEAN_PATH)"
o="$(cd "$ORIGINAL" && lake env printenv LEAN_PATH)"
cd "$CANDIDATE"
export LEAN_PATH="$p:$o"
lean --run "$audit_dir/FiniteChannelBridges.lean" "$audit_dir/direct-eight.txt"
lean "$audit_dir/ProbabilityMeasureBridge.lean"
lean "$audit_dir/CoordinateBridge.lean"
lean --run "$audit_dir/DownstreamBridges.lean" "$audit_dir/downstream-names.txt"
