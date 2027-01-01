import hashlib, json, os, re
t = open('programs.json').read()
for e in json.loads(t):
    f = 'build/' + e['file']
    b = open(f, 'rb').read()
    h = hashlib.sha256(b).hexdigest()
    if h != e['sha256']:
        print('HASH CHANGED', e['file'], e['size'], '->', len(b), h)
        t = re.sub(r'(?<="size": )%d(?=,\s+"sha256": "%s")' % (e['size'], e['sha256']), str(len(b)), t)
        t = t.replace(e['sha256'], h)
open('programs.json', 'w').write(t)
