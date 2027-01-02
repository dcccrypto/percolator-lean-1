#!/bin/bash
# build.sh ISSUE, in the checkout: undoes the check (vary.py), builds and certifies the one program it is in, into build/, and puts
# the source back. Your own file is kept in build/own/. build.sh back: copies your own files back.
set -eu
T=$(cd "$(dirname "$0")" && pwd)
if [ "$1" = back ]; then cp -p build/own/*.so build/; rm build/own/*.so; exit 0; fi
case $1 in 430) F=limit_book ;; 499) F=reward_module ;; 431) F=buffer_pools ;; 497) F=ewma_oracle ;; 459) F=incentives_module ;; *) F=percolator ;; esac
git diff --quiet -- Percolator || { echo "Percolator/ has changes of your own: commit or stash them first" >&2; exit 1; }
mkdir -p build/own; [ -e "build/own/$F.so" ] || cp -p "build/$F.so" build/own/
trap 'git checkout -q -- Percolator' EXIT
python3 "$T/vary.py" "$1"
read -r mod entry _ < <(grep " $F.so" "$T/programs.txt")
lake build lean-svm:lean-svm
lake build "$mod"
LEAN_PATH=.lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean .lake/packages/lean-svm/.lake/build/bin/lean-svm build "$mod" "$entry" -o "build/$F.so" --certify
sha256sum "build/$F.so"
