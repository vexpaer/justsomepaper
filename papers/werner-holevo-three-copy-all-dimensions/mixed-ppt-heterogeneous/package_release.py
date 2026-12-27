"""Verify the inspected PDF bytes and package the independent replay sources."""
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from zipfile import ZipFile, ZIP_DEFLATED
from pypdf import PdfReader

note = Path(__file__).resolve().parent
project = note.parent
tag = 'werner-holevo-three-copy-all-dimensions-v1.23.0'
checks = {
    'mixed-ppt-chambers.pdf': ('8f7c622cbcab17006cdf5270d21a5ac6f931b746a7a177ea57333d3340355f25', 5),
    'unequal-five-six.pdf': ('25c3cd598b58151fbb63fe21f77fb6d1e6677c2bc6a48d26690059f50a49ce8f', 3),
}
out = project / 'mixed-heterogeneous-release'
out.mkdir(exist_ok=False)
for name, (digest, n) in checks.items():
    pdf = note / name
    assert sha256(pdf.read_bytes()).hexdigest() == digest
    R = PdfReader(pdf)
    assert len(R.pages) == n
    assert R.metadata.author == 'Ximing Wang'
    copyfile(pdf, out / name)
certs = sorted(note.glob('mixed5-compact-*.json.gz'))
assert len(certs) == 10
with ZipFile(out / f'{tag}-source.zip', 'w', ZIP_DEFLATED) as z:
    z.write(project / 'mixed-three' / 'verify_mixed_three.py', 'mixed-three/verify_mixed_three.py')
    for p in sorted(note.glob('*.py')) + sorted(note.glob('*.md')) + sorted(note.glob('*.tex')) + certs:
        z.write(p, 'mixed-ppt-heterogeneous/' + p.name)
