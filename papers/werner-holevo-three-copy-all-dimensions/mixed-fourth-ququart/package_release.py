from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from zipfile import ZipFile,ZIP_DEFLATED
from pypdf import PdfReader
note=Path(__file__).resolve().parent
parent=note.parent
tag="werner-holevo-three-copy-all-dimensions-v1.25.0"
pdf=note/"uniform-four-dimensional-fourth.pdf"
assert sha256(pdf.read_bytes()).hexdigest()=="987095217c0320680b17007ca0a0ea4a9541bf313a657e7ae89472852082c075"
R=PdfReader(pdf)
assert R.metadata.author=="Ximing Wang" and len(R.pages)==3
out=parent/'uniform-ququart-release'
out.mkdir(exist_ok=False)
copyfile(pdf,out/pdf.name)
certs=sorted((note/'certificates').glob('*.json.gz'))
assert len(certs)==21
with ZipFile(out/(tag+'-source.zip'),'w',ZIP_DEFLATED)as z:
    for d,n in [('mixed-three','verify_mixed_three.py'),('mixed-ppt-heterogeneous','verify_mixed5_aniso_limit.py')]:
        z.write(parent/d/n,d+'/'+n)
    files=sorted(note.glob('*.py'))+sorted(note.glob('*.md'))+sorted(note.glob('*.tex'))
    files+=[note/'compression-kernels.tar.gz',note/'certificates'/'manifest.json']+certs
    for p in files:z.write(p,'mixed-fourth-ququart/'+str(p.relative_to(note)))
