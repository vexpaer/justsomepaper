# Migration provenance

Source: `vexpaer/f19-wigner-phase-area`.

- Stable main snapshot: `6bf3bc2a58c45e8513de83bd8999403bce6f2380`.
- Verified research baseline: `ddeab5edf826752e1588932ac238f204d472ae57` (CI run 45998583445).
- Subsequent successful stable CI and PDF build: `f125496e5c3a01b48881e0a8270b0e8009a55295`.
- Prior release: `v0.1.0`, target `a54d82a2317736bbb83c3e3aba1378e6f0827cda`. The collection uses its own paper-specific release series.
- PR #4: `9a9189cbc35c7bfaccf61e372a26b677088ca15f`, full tree preserved under `research/f19/pure-state/`; prior CI failed.
- PR #1: `f412525fe163f66bdc215663b28d0e7a2cd81d2b`, historical snapshot preserved.
- PR #3: `cdbcb72734d551d189832d1fc475b66aceecfb18`, historical snapshot preserved.
- Old baseline tree is preserved separately. Original Git history, PR discussions and CI logs are not transferred; source commit IDs and blob hashes record provenance.

Stable research files copied verbatim:

| Path | Git blob SHA |
| --- | --- |
| `.gitignore` | `ae73679948e8ab42b43d663e78f13a0c6640fb41` |
| `F19.lean` | `8c519862112327828daba2a85005cd5e7aad5f75` |
| `F19/Algebra.lean` | `916af1f88078c4651e78d7cf4d2f76f908067cbb` |
| `LICENSE` | `fb8852dfa4ad0fd020b13701fbba1045ff3411b8` |
| `LICENSE-MIT` | `128ddaa51590e5f053f6990228eef3fa8fce51f0` |
| `lakefile.toml` | `44963f369e3f4ae2dbb01ed826221aabfd10f8c7` |
| `lean-toolchain` | `7aca1d8a939cc24c413eddd793671cdce7070b74` |
| `paper/manuscript.pdf` | `80a924e277ebfa249087fa3fca0a6283a6b36bc0` |
| `paper/manuscript.tex` | `616392ed64cff1d0adbd709630ecce2193b46d56` |
| `requirements.txt` | `58b140d0034d9f1c4e3580f27a22c2e89587bf45` |
| `verify.py` | `5dfedfab1aa39e4bb1407318c0f2b488ab451d4a` |

Collection README, metadata, and workflows are adjusted for the new location.
