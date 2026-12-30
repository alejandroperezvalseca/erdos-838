#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O3 ordered/gain.cpp -o "$tmp/gain"
python3 -I -B ordered/prepare.py regular | "$tmp/gain" > "$tmp/gains.txt"
cmp "$tmp/gains.txt" ordered/gains.txt
python3 -I -B ordered/prepare.py changed | "$tmp/gain" > "$tmp/changes.txt"
cmp "$tmp/changes.txt" ordered/changes.txt
sha256sum ordered/gains.txt ordered/changes.txt
