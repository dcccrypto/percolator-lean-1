import json,re,sys
sha,url=sys.argv[1:3]
d=json.load(open("lake-manifest.json"))
for p in d["packages"]:
    if p["name"].strip("«»")=="lean-svm": p["rev"]=p["inputRev"]=sha; p["url"]=url
json.dump(d,open("lake-manifest.json","w"),indent=1)
t=open("lakefile.toml").read()
t,n=re.subn(r'(name = "lean-svm"\n)git = "[^"]+"\nrev = "[^"]+"',rf'\1git = "{url}"\nrev = "{sha}"',t,count=1); assert n==1
open("lakefile.toml","w").write(t)
