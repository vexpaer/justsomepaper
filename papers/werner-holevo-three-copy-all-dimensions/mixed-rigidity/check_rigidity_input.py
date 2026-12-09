"""Check the unconditional positive y^4 Newton ray used for optimizer rigidity."""
from fractions import Fraction
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertion checking enabled (no -O).")
certificate = Path(__file__).resolve().parents[1] / "mixed-three" / "mixed-three-certificate.json"
data = json.loads(certificate.read_text())
assert data["degree"] == 4
found = False
for kind, j, coords, k, weight in data["terms"]:
    if kind != "gram" or k != 4 or Fraction(weight) <= 0:
        continue
    g = data["groups"][j]
    if g["typ"] != "newton-2--1":
        continue
    assert not g["sf"] and g["K"] == [[[1]]]
    p = list(map(Fraction, g["div"]))
    assert p[0] > 0 and min(p) >= 0
    assert len(coords) == 1 and coords[0][0] == 0 and Fraction(coords[0][1]) != 0
    found = True
assert found
print("Positive unconditional Newton ray present for all 0 < y <= 1")
