#!/bin/sh
set -eu
source_dir="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
: "${OMA_FC:?Set OMA_FC to the checked-out formal-conjectures directory with its mathlib cache}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp -R "$source_dir/OMAStatements" "$source_dir/OMAReductions" "$work/"
cp "$source_dir"/*.lean "$work/"
cd "$OMA_FC"
lake env sh -eu -c '
    work="$1"
    export LEAN_PATH="$work:$LEAN_PATH"
    for module in OMAStatements/S_oeis_a380494 OMAReductions/R_oeis_a380494_R1 Solution Certificate Histogram Coefficient Rows97 Instance97 WideHistogram GeneralRows More101 More103 More107 More109 More113 More127 FiniteOrder; do
        lean --root="$work" -o "$work/$module.olean" "$work/$module.lean"
    done
' sh "$work"
