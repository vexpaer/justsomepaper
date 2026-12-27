"""Build every declared library, then audit all named theorems at this SHA."""
import pathlib
import re
import subprocess
import sys
import time
import tomllib

root = pathlib.Path(".")
out = root / "audit-logs"
out.mkdir(exist_ok=True)
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad_source = []
for source in root.glob("*.lean"):
    for line_no, line in enumerate(source.read_text().splitlines(), 1):
        if re.search(r"^\s*(axiom|opaque)\s|\b(sorry|admit)\b", line):
            bad_source.append(f"{source}:{line_no}: {line}")
if bad_source:
    print("\n".join(bad_source), flush=True)
    sys.exit(1)

def run(cmd, logfile, timeout_sec=None):
    print("+", " ".join(cmd), flush=True)
    t0 = time.monotonic()
    with logfile.open("w") as log:
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, bufsize=1)
        assert proc.stdout is not None
        try:
            out_data, _ = proc.communicate(timeout=timeout_sec)
        except subprocess.TimeoutExpired:
            proc.kill()
            out_data, _ = proc.communicate()
            elapsed = time.monotonic() - t0
            msg = f"\nTIMEOUT after {elapsed:.1f}s: {' '.join(cmd)}\n"
            print(out_data, end="", flush=True)
            print(msg, flush=True)
            log.write(out_data + msg)
            return 124
        elapsed = time.monotonic() - t0
        print(out_data, end="", flush=True)
        print(f"DONE (rc={proc.returncode}, {elapsed:.1f}s): {' '.join(cmd)}", flush=True)
        log.write(out_data)
        return proc.returncode

config = tomllib.loads((root / "lakefile.toml").read_text())
libs = [lib["name"] for lib in config["lean_lib"]]
assert "QutritFull" in libs, "Missing final theorem library"
build_rc = 0
failed_libs = []
with (out / "build.txt").open("w") as combined:
    for lib in libs:
        lib_log = out / f"build_{lib}.txt"
        rc = run(["lake", "build", lib], lib_log, timeout_sec=1800)
        combined.write(f"=== {lib} (rc={rc}) ===\n" + lib_log.read_text() + "\n")
        if rc:
            build_rc = rc
            failed_libs.append((lib, rc))
            if rc == 124:
                print(f"STOPPING EARLY: {lib} timed out after 1800s", flush=True)
                break
failures = []
audited = set()
audit_files = sorted(root.glob("Audit*.lean"))
assert any(f.name == "AuditFull.lean" for f in audit_files)
for audit in audit_files:
    names = re.findall(r"^\s*#print\s+axioms\s+(\S+)\s*$", audit.read_text(), re.M)
    if not names:
        failures.append(f"{audit.name}: no theorem audit commands")
        continue
    logfile = out / (audit.stem + ".txt")
    rc = run(["lake", "env", "lean", audit.name], logfile)
    result = logfile.read_text()
    if rc:
        failures.append(f"{audit.name}: Lean exit {rc}")
        continue
    local_bad = []
    for name in names:
        matches = re.findall(r"'" + re.escape(name) +
            r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result)
        if len(matches) != 1:
            local_bad.append(name + ": expected exactly one axiom report")
            continue
        deps = {x.strip() for x in matches[0].split(",") if x.strip()}
        if deps - allowed:
            local_bad.append(name + ": " + str(sorted(deps - allowed)))
        else:
            audited.add(name)
    if local_bad:
        failures.extend(audit.name + ": " + item for item in local_bad)
    else:
        print(f"AUDIT PASSED: {audit.name} ({len(names)} named theorems)", flush=True)

final = "QutritWernerHolevo.qutrit_werner_holevo_all_tensor_powers"
summary = {"build_exit": build_rc, "failed_libs": failed_libs, "libraries": len(libs),
           "audit_files": len(audit_files), "audited_unique_theorems": len(audited),
           "final_theorem_audited": final in audited, "failures": failures}
import json
(out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2), flush=True)
if build_rc:
    build_lines = (out / "build.txt").read_text().splitlines()
    err_idx = [i for i, l in enumerate(build_lines) if "error:" in l]
    if err_idx:
        print("=== BUILD ERROR SUMMARY ===", flush=True)
        for idx in err_idx[:20]:
            print("\n".join(build_lines[max(0, idx - 1):min(len(build_lines), idx + 5)]), flush=True)
            print("---", flush=True)
    else:
        for lib, rc in failed_libs:
            print(f"=== FAILED LIB TAIL: {lib} (rc={rc}) ===", flush=True)
            tail_lines = (out / f"build_{lib}.txt").read_text().splitlines()[-30:]
            print("\n".join(tail_lines), flush=True)
if build_rc or failures or final not in audited:
    sys.exit(1)
