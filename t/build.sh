#!/bin/bash
# build.sh TOOLCHAIN OUTDIR : makes PassLog.(so|dylib) for stock v4.36.0
set -e
T=$1; O=$2; D=$(cd "$(dirname "$0")" && pwd); mkdir -p $O
python3 -I $D/gen.py $T/src/lean/Lean/Compiler/LCNF/Specialize.lean $D/head.lean $D/keys.lean $O/PassLog.lean $D/tail.lean
cd $O
nice -n 20 $T/bin/lean PassLog.lean -o PassLog.olean -i PassLog.ilean -c PassLog.c
[ "$(uname)" = Darwin ] && X=dylib || X=so
nice -n 20 $T/bin/leanc -DLEAN_EXPORTING -shared -O2 -o PassLog.$X PassLog.c $([ "$(uname)" = Darwin ] && echo "-lleanshared -lleanshared_1 -lleanshared_2 -lInit_shared -L$T/lib/lean" )
ls -la PassLog.$X
