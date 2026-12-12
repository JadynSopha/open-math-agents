#!/bin/sh
# Optional reconstruction of routes.zip from small search inputs.
# The generators rely on the libstdc++ implementations of shuffle and unordered_map.
set -eu
cd "$(dirname "$0")"
root=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp generator/seeds.txt generator/pairs "$work/"
cd "$work"
g++ -O3 -std=c++17 "$root/generator/long.cpp" -o long
g++ -O3 -std=c++17 "$root/generator/construction.cpp" -o construct
./long 5999 >steps.txt
./construct 6000 12719 >finish.txt
cmp tables.txt blocks.txt
python3 "$root/generator/pack.py"
# codec.py compares the exact SHA-256 of cert.bin before encoding.
python3 "$root/codec.py" cert.bin
