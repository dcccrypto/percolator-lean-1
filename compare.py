#!/usr/bin/env python3
"""compare.py BUILD_DIR: fetches each program from the chain and compares it, byte by byte, with the file built here. Nothing is trusted but the chain
and the build. After the file the account may only hold zeros. Fails if one byte differs or somebody can replace a program."""
import base64, hashlib, json, sys, time, urllib.request
C = json.load(open("programs.json")); A = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def b58(b):
    n = int.from_bytes(b, "big"); s = ""
    while n: n, r = divmod(n, 58); s = A[r] + s
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + s
def account(key):
    why = None
    for i in range(8):
        try:
            q = {"jsonrpc": "2.0", "id": 1, "method": "getAccountInfo", "params": [key, {"encoding": "base64", "commitment": "finalized"}]}
            r = urllib.request.Request(C["rpc"][i % len(C["rpc"])], json.dumps(q).encode(), {"content-type": "application/json", "user-agent": "recheck"})
            j = json.load(urllib.request.urlopen(r, timeout=40))
            if "result" in j: return j["result"]["context"]["slot"], base64.b64decode(j["result"]["value"]["data"][0])
            why = j
        except Exception as e: why = e
        time.sleep(2 * (i + 1))
    sys.exit(f"could not read {key}: {why}")
bad = 0
for p in C["programs"]:
    built = open(f"{sys.argv[1]}/{p['file']}", "rb").read()
    _, head = account(p["id"]); slot, data = account(b58(head[4:36]))
    same = len(built) > 1000 and data[45:45 + len(built)] == built and not any(data[45 + len(built):])
    key = b58(data[13:45]) if data[12] else None
    bad += not same or key is not None
    print(f"{p['file']:22} {'SAME' if same else 'DIFFERENT'}  {len(built)} bytes  sha256 {hashlib.sha256(built).hexdigest()}  slot {slot}  "
          + (f"CAN BE REPLACED by {key}" if key else "nobody can replace it"))
sys.exit(1 if bad else 0)
