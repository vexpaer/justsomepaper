import pathlib
import re
import sys

text = pathlib.Path(sys.argv[1]).read_text()
names = [
    "MO495803.mo_495803_strong",
    "MO495803.mo_495803_original",
    "MO495803.sharpness_noncyclic_central_C2xC2",
    "MO495803.sharpness_char_two_D8",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    lines = [line for line in text.splitlines() if name in line and
             ("depends on axioms:" in line or "does not depend on any axioms" in line)]
    assert len(lines) == 1, f"missing or duplicate axiom report for {name}: {lines}"
    line = lines[0]
    match = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
    actual = ({part.strip() for part in match.group(1).split(",") if part.strip()}
              if match else set())
    if not match:
        assert "does not depend on any axioms" in line, line
    assert actual <= allowed, f"unexpected axioms for {name}: {actual}"
print("Axiom audit passed for all four declarations.")
