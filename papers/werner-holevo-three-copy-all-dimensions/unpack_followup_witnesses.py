from pathlib import Path
from fractions import Fraction
import gzip,json,lzma,re,sys
files=sorted(Path('.').glob('followup-witnesses.json.xz.part*'));assert files
assert [p.name for p in files]==[f'followup-witnesses.json.xz.part{i:03}' for i in range(len(files))]
p=json.loads(lzma.decompress(b''.join(f.read_bytes() for f in files)))
assert p
for f,d in p.items():
 assert re.fullmatch(r'certificate(?:11|13|14|15|16)-[0-9_]+-(?:twirl-|cap-)?structural\.json\.gz',f)
 with gzip.open(f,'wt') as z:json.dump(d,z,separators=(',',':'))
