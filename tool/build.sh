#!/bin/bash
# build.sh ISSUE, in the checkout: undoes the check (vary.py), then builds and certifies the one program it is in, into build/
set -eu
T=$(cd "$(dirname "$0")" && pwd)
case $1 in 430) F=limit_book ;; 499) F=reward_module ;; 431) F=buffer_pools ;; 497) F=ewma_oracle ;; 459) F=incentives_module ;; *) F=percolator ;; esac
python3 "$T/vary.py" "$1"
read -r mod entry _ < <(grep " $F.so" "$T/programs.txt")
lake build lean-svm:lean-svm
lake build "$mod"
LEAN_PATH=.lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean .lake/packages/lean-svm/.lake/build/bin/lean-svm build "$mod" "$entry" -o "build/$F.so" --certify
sha256sum "build/$F.so"
