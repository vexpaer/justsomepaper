# Universal Dual Bounds and Exact Closed-Form Formulas for the Capacity-c Bridge and Torch Problem

**Author:** Ximing Wang (`vexpaer@gmail.com`)

## Contents
- `bridge_torch_capacity.pdf`: Compiled English research paper (8 pages, LuaLaTeX, 0 errors/warnings/overfull).
- `bridge_torch_capacity.tex`: Complete LaTeX source.
- `BridgeTorchCapacity.lean`: Complete Lean 4 formalization (1,348 lines, Lean 4.33.1 + Mathlib, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Main Results
1. **Universal Dual Lower Bound (all $c \ge 3$, $n \ge 3c - 2$)**:
   $$2c \cdot \operatorname{cost}(\sigma) \ge n^2 + (c + 9)n - 17c + 18 \implies T_c(n) \ge \left\lceil \frac{n^2 + (c + 9)n - 17c + 18}{2c} \right\rceil.$$
2. **Universal Period-$2c$ Block Reduction (all $c \ge 3$, $n \ge 2c + 3$)**:
   $$T_c(n) \le T_c(n - 2c) + 2n + 9 - c.$$
3. **Exact Closed-Form Formula & Bounded-Order Recurrence ($c \in \{3, 4, 5, 6, 7, 8\}$)**:
   For $N_0(3) = 7$ and $N_0(c) = 5c - 5$ ($4 \le c \le 8$), and all $n \ge N_0(c)$,
   $$T_c(n) = \left\lceil \frac{n^2 + (c + 9)n - 17c + 18}{2c} \right\rceil,$$
   and $T_c(n) = T_c(n - 2c) + 2n + 9 - c$ for all $n \ge N_0(c) + 2c$ (in particular, $T_4(n) = \lceil (n^2 + 13n - 50)/8 \rceil$ for $n \ge 15$ and $T_4(n) = T_4(n - 8) + 2n + 5$ for $n \ge 23$).
