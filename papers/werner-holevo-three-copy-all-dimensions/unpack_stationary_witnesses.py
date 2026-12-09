from pathlib import Path
import gzip,json,lzma,re
files=sorted(Path('.').glob('stationary-witnesses.json.xz.part*'))
assert files and [p.name for p in files]==[f'stationary-witnesses.json.xz.part{i:03}' for i in range(len(files))]
o=json.loads(lzma.decompress(b''.join(f.read_bytes() for f in files)))
for name,doc in o.items():
 assert re.fullmatch(r'certificate(?:11|13|17)-[0-9_]+-twirl-(?:stationary-)?structural\.json\.gz',name)
 with gzip.open(name,'wt') as q:json.dump(doc,q,separators=(',',':'))
