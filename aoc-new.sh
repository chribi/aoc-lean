#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 2 ]]; then
    echo "usage: '$0 <year> <day>'"
    exit 1
fi

year="$1"
day="$2"

module="Solutions.Aoc${year}_${day}"
exe="aoc${year}_${day}"
file="Solutions/Aoc${year}_${day}.lean"

if [[ -e "$file" ]]; then
    echo "$file already exists"
    exit 1
fi

cp template.lean "$file"

cat >> lakefile.toml <<EOF

[[lean_exe]]
name = "${exe}"
root = "${module}"
EOF
