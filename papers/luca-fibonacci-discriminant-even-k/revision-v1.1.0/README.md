# Revised Luca Conjecture 1.2: provisional mathematics, partial Lean support

2026-12-07. The original v1.0.0 even-order proof is preserved in the parent directory. This revision adds the odd-order cluster argument. The submitted ZIP preserves the PDF, TeX, checker and Lean source exactly as received; the separate TeX and checker are identical to the selected Drive files.

## Priority

Mathematics: 🟡 provisional first proof of the odd branch, extending the previously published even correction. The original paper (2021, printed pp. 298–307, conjecture on p. 299) states the odd branch as open. The even printed formula already conflicts with Table 1; its general correction was released in v1.0.0. Targeted literature and GitHub searches found no independent earlier proof of the odd branch. Young (2018), https://math.colgate.edu/~integers/s1/s1.pdf, is prior background on 2-adic Fibonacci valuations; Luca (2024), https://doi.org/10.1080/00150517.2024.12459535, concerns the characteristic polynomial rather than the pair-product polynomial. Original: https://www.fq.math.ca/Papers/59-4/luca10142020.pdf.

## Mathematical review and precision corrections

The latest manuscript repairs the previous incorrect derivative residue: E_d'(alpha)/2 reduces to omega_d^(E-2) for e>=2; for e=1 it reduces to omega_d+1. Thus the normalized uniformizer-ratio obstruction is omega_d/omega_c, not 1.

The printed second-order expansions in a ramified extension should be interpreted as congruences in the valuation ring, not automatically as an integral-power series in a uniformizer of that entire extension. Here is the required precision argument. Put n=E-1 and let P(S)=S^n+c_(n-1)S^(n-1)+...+c_0 be the monic tame auxiliary polynomial used for C_0 or a translated nonzero cluster, with v(c_0)=1 and v(c_j)>=1 for 1<=j<n. Choose pi^n=-c_0. For a root S, Y=S/pi is a unit and Y^n-1 has valuation >=1/n from the scaled equation. For its Teichmuller residue eta (eta^n=1), the quotient (Y^n-eta^n)/(Y-eta) is a unit, since n is odd. Therefore Y=eta+pi B with B integral. Expanding the scaled polynomial modulo terms of valuation >1/n gives residue B=kappa eta^2, with kappa the reduction of -c_1/pi^n (n reduces to 1). Hence S=pi eta+pi^2 B, and replacing B by any lift of kappa eta^2 introduces an error of valuation strictly greater than 2/n. This is all that the second-order cancellation argument requires. Teichmuller sums whose residues vanish have valuation >=1; in the four-root product difference they do not affect the coefficient at valuation 2/n. The surviving product term is nonzero because two distinct unordered pairs over a field cannot have both equal sum and product.

For cross-block leading terms, only a remainder of valuation strictly greater than 1/E is needed, rather than the stronger O(pi_*^(E/(E-1))) bound as printed. Divide the Eisenstein equation E_a(omega_a+T)=0 by 2 with pi_*^E=2. The intermediate coefficients have valuation >=1, so reduction gives (T/pi_*)^E = -E_a(omega_a)/2 in the residue field, yielding the stated leading residue. Distinct unordered blocks with equal omega_a omega_b have distinct leading residues by their distinct sums. The first-order mixed-cluster expansion likewise needs only an error of valuation strictly greater than 1/(E-1). These precision corrections are sufficient for the valuation comparisons; the manuscript itself is retained unchanged as a provisional research draft.

## Lean status

Lean priority: ❌ for the actual discriminant theorem. Gemini reports Lean 4.36.0, 12/12 build jobs, 57 theorems and no placeholders. The new Algebraic.lean defines fibPoly and generic characteristic-two algebra; Main.lean audits supporting identities. There is still no definition of h_k or its polynomial discriminant and no theorem identifying v2(Disc(h_k)) with ahExact. The final odd_k_total_from_clusters theorem assumes the cluster valuation formulas. CI builds and audits this supporting package; a green build does not certify the manuscript's p-adic theorem.

Source folder: https://drive.google.com/drive/folders/1SEUwhliy4ijsO_W6kNCLGHlUCiTaI8Ua.
