# Migration and provenance

The complete project is copied from `vexpaer/txgraffiti-conjecture-1` at commit `924ca125b0f7bda8c8113a6f60e5886ae896ade9`. At migration, all 22 tracked files matched the source blob hashes. The manuscript PDF/TeX and README were subsequently revised for attribution, AI disclosure, reproducibility and typesetting; the original proof sources, pinned Lake projects, license and Palomar metadata are unchanged. The original repository is retained.

The mathematical proof follows Chakshu Gupta (arXiv:2606.29553); an independent mathematical proof is due to Kadrawi and Levit (arXiv:2607.01438). The contribution is AI-assisted Lean formalization, not a new mathematical proof. No priority or external acceptance is claimed. See the original README and `palomar/formalization.yaml` for detailed attribution and AI disclosure.

## Reproduce from this collection

```sh
git clone https://github.com/vexpaer/justsomepaper.git
cd justsomepaper/papers/txgraffiti-conjecture-1
lake exe cache get
lake build
cd palomar
lake exe cache get
lake build
```

Original project uses Lean v4.33.1; Palomar uses Lean v4.35.0. The supplied build reports and axiom audit have been preserved. Migration verified file identity. A subsequent public Lean CI replay passed both pinned builds and the final theorem axiom audits in [run 46041629849](https://github.com/vexpaer/justsomepaper/actions/runs/46041629849). This is not independent mathematical review. Palomar packaging does not imply registry acceptance.
