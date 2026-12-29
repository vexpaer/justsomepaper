# Higher-rank prime-support exclusions at septenary height one (R28)

Ximing Wang, South China University of Technology. AI-assisted research: Gemini2 G2-02 R28 and dot independent proof audit.

For a hypothetical odd distinct covering with least common multiple Q and v7(Q)=1, eight additional necessary support constraints are proved; the largest rank threshold is 27. See [paper](paper.pdf) and [TeX](paper.tex). All other finite heights besides the stated ternary/quinary/septenary conditions are unrestricted.

Reproduction (Python standard library only):
```sh
gzip -dk certificates_r28.json.gz
python r28_replay.py
python independent_dp.py
python r28_cert.py
```
The generator recreates the original JSON byte-for-byte (SHA-256 d7af1a6e4cfad85c6df883265748efb6618d857e10524234abc20a677b2021c8); independent cumulative-count DP agrees with all 1,084 exact stages in 64 masks. No general Erdős–Selfridge solution, global Q record, or Lean verification. Parent A/74 retained.
