from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from zipfile import ZipFile,ZIP_DEFLATED
from pypdf import PdfReader
note=Path(__file__).resolve().parent
parent=note.parent
tag="werner-holevo-three-copy-all-dimensions-v1.27.0"
pdf=note/"uniform-five-dimensional-fourth.pdf"
assert sha256(pdf.read_bytes()).hexdigest()=="2fc71c285135c2e79c1bd32908eabe50de272770917f04f6cab0d0dc069846d2"
R=PdfReader(pdf)
assert R.metadata.author=="Ximing Wang" and len(R.pages)==3 and "Ximing Wang" in R.pages[0].extract_text()
out=parent/'uniform-dimension-five-release'
out.mkdir(exist_ok=False)
copyfile(pdf,out/pdf.name)
certs=sorted((note/'certificates').glob('*.json.gz'))
assert len(certs)==25
with ZipFile(out/(tag+'-source.zip'),'w',ZIP_DEFLATED)as z:
    for d,n in [('mixed-three','verify_mixed_three.py'),('mixed-ppt-heterogeneous','verify_mixed5_aniso_limit.py')]:
        z.write(parent/d/n,d+'/'+n)
    files=sorted(note.glob('*.py'))+sorted(note.glob('*.md'))+sorted(note.glob('*.tex'))
    files+=[note/'compression-d5.tar.gz',note/'certificates'/'manifest.json']+certs
    for p in files:z.write(p,'mixed-fourth-dimension-five/'+str(p.relative_to(note)))
