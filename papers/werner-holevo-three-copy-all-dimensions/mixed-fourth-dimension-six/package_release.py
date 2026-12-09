from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from zipfile import ZipFile,ZIP_DEFLATED
from pypdf import PdfReader
note=Path(__file__).resolve().parent
parent=note.parent
tag="werner-holevo-three-copy-all-dimensions-v1.28.0"
pdf=note/"uniform-six-dimensional-fourth.pdf"
assert sha256(pdf.read_bytes()).hexdigest()=="99128dc4f13d1c80ad92a761dab6f26d3a2ab4c1f7c8ca2d474095af70d6cfda"
R=PdfReader(pdf)
assert R.metadata.author=="Ximing Wang" and len(R.pages)==3 and "Ximing Wang" in R.pages[0].extract_text()
out=parent/'uniform-dimension-six-release'
out.mkdir(exist_ok=False)
copyfile(pdf,out/pdf.name)
certs=sorted((note/'certificates').glob('*.json.gz'))
assert len(certs)==27
with ZipFile(out/(tag+'-source.zip'),'w',ZIP_DEFLATED)as z:
    for d,n in [('mixed-three','verify_mixed_three.py'),('mixed-ppt-heterogeneous','verify_mixed5_aniso_limit.py')]:
        z.write(parent/d/n,d+'/'+n)
    files=sorted(note.glob('*.py'))+sorted(note.glob('*.md'))+sorted(note.glob('*.tex'))
    files+=[note/'compression-d6.tar.gz',note/'certificates'/'manifest.json']+certs
    for p in files:z.write(p,'mixed-fourth-dimension-six/'+str(p.relative_to(note)))
