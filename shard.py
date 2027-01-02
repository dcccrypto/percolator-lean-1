import sys
p, k, out = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(p).read()
a = 'start() {\n  local running\n'
assert s.count(a) == 1 and s.count('trap wait EXIT') == 1
s = s.replace(a, 'nth=0\nstart() {\n  local running\n  nth=$((nth + 1)); [ $((nth % 4)) -eq K ] || return 0\n  echo "SHARD $2 $3"\n'.replace('K', k))
s = s.replace('trap wait EXIT', "trap 'wait; echo \"SHARD-TOTAL $nth\"' EXIT")
open(out, 'w').write(s)
