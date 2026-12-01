Round 12 — Elementary Proof and Pure Lean 4 Formalization of Conjecture 10.3 (Part 2) of Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934v1)
Problem Statement
Source: Abdulaziz M. Alanazi, Gitartha Kalita, Pankaj Jyoti Mahanta, and Manjil P. Saikia, Inequalities and Parity Biases involving Partitions with Parts Separated by Parity, arXiv:2611.38934v1 (submitted November 28, 2026; PDF), Section 10, Conjecture 10.3 (Part 2), p. 19.
Theorem (alanazi_conjecture_10_3_part2). In Convention (BW) (where single-parity partitions are included), $$p_{ou}^{ed}(n) > 2,p_{ed}^{ou}(n) \qquad \text{for } n = 23 \text{ and all } n \ge 25.$$
The boundary is sharp: the inequality fails for all $1 \le n \le 22$ and for $n = 24$ ($266 > 264$ at $n=23$, $316 \not> 322$ at $n=24$, $371 > 356$ at $n=25$).
Literature & Prior-Art Search Scope
Before developing the proof, we searched:
arXiv (math.CO, math.NT) for any follow-ups to arXiv:2611.38934v1;
public open-problem and formalization repositories (s66lem/conjectures, the-omega-institute/trureturing, lefttosolve2/open-math-agents, Heman10x-NGU/solved-conjectures-H, google-deepmind/formal-conjectures, and global GitHub search);
classical and recent general theorems on parity-separated partitions. Bringmann, Craig, and Nazaroglu (Electron. J. Combin. 32(1), 2025, P1.2) establish only the non-effective asymptotic ratio $p_{ou}^{ed,(BW)}(n)/p_{ed}^{ou,(BW)}(n) \sim \frac{3^{1/4}}{\sqrt{2}} n^{1/4} \to \infty$ (explicitly noted by the authors on p. 20 as leaving the effective threshold open).
No prior proof or Lean formalization of Conjecture 10.3 (Part 2) was found.
Proof Overview
The proof is 100% elementary and uses zero analytic asymptotics:
Exact Odd-Ramp Bijection (Bijections.lean): Subtracting $(2t-1, 2t-3, \dots, 1)$ from the $t$ distinct even parts gives $p_{ou}^{ed}(n) = \sum_{t \ge 0} p_o^{(\ge t)}(n - t^2)$, yielding lower bounds from layers $t = 0, \dots, 6$ ($n \ge 42$) and $t = 0, \dots, 8$ ($n \ge 72$).
Disjoint Shifted Glaisher Injections (Bijections.lean): Using Glaisher's bijection $G : P_o \to D$, $\Psi_1(O; e_1, \dots) = G(O) \cup {e_1 - 5, e_2, \dots, 1}$ ($e_1 \ge 8$) and $\Psi_2(O; e_1, \dots) = G(O) \cup {e_1 - 7, e_2, \dots, 3}$ ($e_1 \ge 12$) inject disjointly into $D(n - 4)$ (of size $p_o(n-4)$), cancelling $2p_o(n) + p_o(n-4)$ and leaving 39 explicit remainder terms $R(n)$.
5-Pool Disjoint $c_1$-Block Peeling (Peeling.lean): Greedily peeling all 39 terms across pools $t \in {3, 4, 5, 6, 7}$ ($\max k = 9$, final shifts [128, 124, 124, 126, 130]) reduces Conjecture 10.3 (Part 2) for all $n \ge 130$ to $p_o(n - 72) > 40\binom{\lfloor n/2 \rfloor + 8}{7}$.
Three-Regime Closure (Analytic.lean, Regime2.lean, Regime1b.lean, Regime1a.lean):
Regime 3 ($n \ge 3320$): Elementary subset lower bound $2^r \le (M+1)p_o(M)$ ($r(r+1)/2 \le M$) and induction for all $r \ge 80$.
Regime 2 ($597 \le n \le 3319$): 6 monotone checkpoints [597, 598], [599, 604], [605, 624], [625, 696], [697, 1015], [1016, 3319] verified via the truncated odd-part lower bound (poTableSteps 944 100).
Regime 1b ($59 \le n \le 596$): Exact reduction $R(n) < p_o(n-12) + p_o(n-20) + p_o(n-30) + p_o(n-42)$ verified via poTable 596.
Regime 1a ($n = 23$ and $25 \le n \le 58$): Exact DP decomposition of $p_{ou}^{ed}(n)$ and $p_{ed}^{ou}(n)$.
Lean 4 Formalization & Audit Results
Toolchain: leanprover/lean4:v4.36.0 (Lake 5.0.0-src+611c117), zero Mathlib dependencies (pure Lean 4 core).
Main Theorem: AlanaziParityPartitions.alanazi_conjecture_10_3_part2
theorem alanazi_conjecture_10_3_part2 (n : Nat) (hn : n = 23 ∨ 25 ≤ n) :
    2 * p_ed_ou_BW n < p_ou_ed_BW n

Build Result: lake build succeeded with exit code 0, 0 errors, 0 warnings, 0 sorry, 0 custom axioms, and 0 native_decide (all finite checks verified in the Lean kernel via decide).
Axiom Audit (#print axioms AlanaziParityPartitions.alanazi_conjecture_10_3_part2):
'AlanaziParityPartitions.alanazi_conjecture_10_3_part2' depends on axioms: [propext, Classical.choice, Quot.sound]

Modules:
AlanaziParityPartitions/Defs.lean
AlanaziParityPartitions/Bijections.lean
AlanaziParityPartitions/Peeling.lean
AlanaziParityPartitions/Analytic.lean
AlanaziParityPartitions/DP.lean
AlanaziParityPartitions/Regime2.lean
AlanaziParityPartitions/Regime1b.lean
AlanaziParityPartitions/Regime1a.lean
AlanaziParityPartitions.lean
Reproducing the Build & Verification
# 1. Build and audit the pure Lean 4 formalization
cd lean
lake build
lake env lean --stdin << 'EOF'
import AlanaziParityPartitions
#print axioms AlanaziParityPartitions.alanazi_conjecture_10_3_part2
EOF
# 2. Run the independent zero-dependency Python 3 verification script
cd ..
python3 verify_conjecture_10_3_part2.py
AI Tool Disclosure
This proof, LaTeX/Google Doc manuscript, independent Python 3 verification script, and pure Lean 4 formalization were developed with AI assistance (Gemini).