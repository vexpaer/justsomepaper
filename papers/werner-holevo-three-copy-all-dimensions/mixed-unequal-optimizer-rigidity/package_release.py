from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from zipfile import ZipFile,ZIP_DEFLATED
from pypdf import PdfReader
note=Path(__file__).resolve().parent
p=note.parent
tag="werner-holevo-three-copy-all-dimensions-v1.26.0"
pdf=note/"unequal-optimizer-rigidity.pdf"
assert sha256(pdf.read_bytes()).hexdigest()=="7b652785a9e47b9c0352be73e9735645e3ee2bc2c9c4cf0598700047c3c916c4"
R=PdfReader(pdf)
assert R.metadata.author=="Ximing Wang" and len(R.pages)==4
out=p/'mixed-rigidity-release'
out.mkdir(exist_ok=False)
copyfile(pdf,out/pdf.name)
with ZipFile(out/(tag+'-source.zip'),'w',ZIP_DEFLATED)as z:
    for d,n in [('mixed-three','verify_mixed_three.py'),
                ('mixed-ppt-heterogeneous','verify_mixed5_aniso_limit.py')]:
        z.write(p/d/n,d+'/'+n)
    for d,count in [('mixed-fourth-qutrit',22),('mixed-fourth-ququart',21)]:
        root=p/d
        anchors=sorted((root/'certificates').glob('*.json.gz'))
        assert len(anchors)==count
        for f in sorted(root.glob('*.py'))+[root/'compression-kernels.tar.gz',root/'certificates'/'manifest.json']+anchors:
            z.write(f,str(f.relative_to(p)))
    for f in sorted(note.glob('*.py'))+sorted(note.glob('*.md'))+sorted(note.glob('*.tex')):
        z.write(f,str(f.relative_to(p)))
