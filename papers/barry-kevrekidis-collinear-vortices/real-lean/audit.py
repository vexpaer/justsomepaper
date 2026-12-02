"""Build dependency-first and audit every configured declaration in one Lean session.

An unsuccessful or blocked module fails CI; only independently compiled modules
contribute to the diagnostic audit. A full build is required on success.
"""
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GROUPS = json.loads((ROOT / "audit-targets.json").read_text())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {n for g in GROUPS for n in g["names"]}


def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, **kwargs)


def local_deps(module):
    source = ROOT / (module.replace(".", "/") + ".lean")
    if not source.is_file():
        raise RuntimeError(f"Missing local module {module}")
    deps = []
    for line in source.read_text().splitlines():
        match = re.match(r"^\s*import\s+([\w.]+)\s*$", line)
        if match and (ROOT / (match[1].replace(".", "/") + ".lean")).is_file():
            deps.append(match[1])
    return deps


status = {}
visiting = set()


def build(module):
    if module in status:
        return status[module]
    if module in visiting:
        raise RuntimeError(f"Local import cycle: {module}")
    visiting.add(module)
    deps = [build(dep) for dep in local_deps(module)]
    visiting.remove(module)
    if not all(deps):
        print(f"BLOCKED MODULE: {module}", flush=True)
        status[module] = False
    else:
        print(f"BUILD MODULE: {module}", flush=True)
        status[module] = run("lake", "build", module).returncode == 0
        if not status[module]:
            print(f"FAILED MODULE: {module}", flush=True)
    return status[module]


for group in GROUPS:
    build(group["module"])

ready = [g for g in GROUPS if status[g["module"]]]
names = sorted({n for g in ready for n in g["names"]})
imports = list(dict.fromkeys(g["module"] for g in ready))
if not names:
    raise SystemExit("No independently compiled audit targets")
audit_input = "\n".join(["import " + m for m in imports] +
                       ["#print axioms " + n for n in names]) + "\n"
result = run("lake", "env", "lean", "--stdin", input=audit_input,
             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
audit = result.stdout
(ROOT / "combined-axioms.txt").write_text(audit)
print(audit, end="", flush=True)
if result.returncode:
    raise SystemExit("Lean audit process failed")

passed = set()
for name in names:
    match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", audit)
    if match:
        actual = {a.strip() for a in match[1].split(",") if a.strip()}
        if not actual <= ALLOWED:
            raise SystemExit(f"Disallowed axioms: {name}: {actual - ALLOWED}")
    elif f"'{name}' does not depend on any axioms" not in audit:
        raise SystemExit(f"Missing audit for {name}")
    passed.add(name)

for group in ready:
    assert set(group["names"]) <= passed
    print(f"{group['module']} AXIOM AUDIT PASSED: {len(group['names'])} declarations")
print(f"DISTINCT AXIOM AUDIT PASSED: {len(passed)}/{len(EXPECTED)} declarations")
if passed != EXPECTED or not all(status.values()):
    raise SystemExit("Unverified modules remain")
if run("lake", "build").returncode:
    raise SystemExit("Full project build failed")
