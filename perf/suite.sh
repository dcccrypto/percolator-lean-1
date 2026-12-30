mkdir -p out; cd svm
/usr/bin/time -v bash scripts/build-and-test.sh 2>&1 | python3 -u ../perf/stamp.py > ../out/suite.log; grep '===' ../out/suite.log; tail -5 ../out/suite.log; exit 0
