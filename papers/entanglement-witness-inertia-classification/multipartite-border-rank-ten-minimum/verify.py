import zipfile,tempfile,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as d:
 with zipfile.ZipFile(here/'certificates.zip') as z:
  assert all(not Path(n).is_absolute() and '..' not in Path(n).parts for n in z.namelist())
  z.extractall(d)
 subprocess.check_call(['python3',str(Path(d)/'verify.py')],cwd=d)
