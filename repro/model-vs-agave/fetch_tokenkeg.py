#!/usr/bin/env python3
"""Read-only: dump the mainnet SPL Token program ELF (ProgramData of TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA)."""
import base64, json, sys, urllib.request
RPC = "https://api.mainnet-beta.solana.com"
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
def rpc(m, p):
    req = urllib.request.Request(RPC, json.dumps({"jsonrpc": "2.0", "id": 1, "method": m, "params": p}).encode(), {"content-type": "application/json"})
    return json.load(urllib.request.urlopen(req, timeout=60))
def b58(b):
    n = int.from_bytes(b, "big"); s = ""
    while n: n, m = divmod(n, 58); s = B58[m] + s
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + s
d = base64.b64decode(rpc("getAccountInfo", ["TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA", {"encoding": "base64"}])["result"]["value"]["data"][0])
pd = b58(d[4:36])
pdd = base64.b64decode(rpc("getAccountInfo", [pd, {"encoding": "base64"}])["result"]["value"]["data"][0])
open(sys.argv[1], "wb").write(pdd[45:])
print("wrote", sys.argv[1], len(pdd) - 45, "bytes from", pd)
