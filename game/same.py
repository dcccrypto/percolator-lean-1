# every built file against the digests that the repo names
import glob, hashlib, json
have = {hashlib.sha256(open(f, "rb").read()).hexdigest(): f for f in glob.glob("build/*.so")}
want = json.load(open("programs.json"))
want = want if isinstance(want, list) else want.get("programs", list(want.values()))
missing = [p for p in want if p["sha256"] not in have]
print(len(want), "named,", len(want) - len(missing), "the same;", "missing:", [p.get("name", p.get("file", "?")) for p in missing])
