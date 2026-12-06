#!/usr/bin/env bash
set -eu
: "${CANDIDATE:?path to built arxiv/2610.14975}" "${ORIGINAL:?path to built original formalization directory}"
audit_dir="$(cd "$(dirname "$0")" && pwd)"
candidate_paths="$(cd "$CANDIDATE" && lake env printenv LEAN_PATH)"
original_paths="$(cd "$ORIGINAL" && lake env printenv LEAN_PATH)"
cd "$CANDIDATE"
export LEAN_PATH="$candidate_paths:$original_paths"
exec lean "$audit_dir/${1:-Bridges.lean}"
