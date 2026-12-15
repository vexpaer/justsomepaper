# Asymptotic Rank and SLOCC Irreversibility of Jordan Cubics

**Ximing Wang** · O.W.L. [provisional E / 76](RATING.md). No Lean formalization or new external deposit.

- **Cartan cubic:** Its full 27-dimensional tensor has tight support and exact asymptotic subrank **27**, while its asymptotic rank is **>29.86649**. The traceless Albert trace cubic has a tight 25-dimensional restriction of exact subrank **25**; its ambient subrank is between 25 and 26, and its rank bound remains **>28.22985**.
- **Traceless Albert:** Every Kronecker power is non-tight in any three bases, and none degenerates to a tight tensor of full asymptotic subrank in the same format. In the finite Pauli basis, coordinate deletion gives at most 3(343/16)^n diagonal terms from n copies, below the base-25 lower bound in the torus basis. These obstructions do not determine the ambient asymptotic subrank.
- **Classical rank:** In the traceless families, asymptotic rank exceeds local dimension for complex sizes n≥3, real-symmetric sizes n≥12, and quaternionic sizes n=3 or n≥5. The same real-symmetric and quaternionic ranges now hold against the **full** local dimensions. At real-symmetric n=12 the lower bound is >78.47 against full dimension 78; at quaternionic n=5 it is >45.98 against full dimension 45.
- **Classical subrank:** Explicit tight weight restrictions attain their own local dimensions, within O(n) of ambient. The classical SLOCC irreversibility tends to ω(ℂ)/2; the ambient subranks are not determined exactly.

See [paper.tex](paper.tex), [scope and prior art](PRIORITY.md) and run the exact checks in [verify_triality.py](verify_triality.py) and [verify_five_grade.py](verify_five_grade.py) (requires SymPy), as well as [verify_stabilizer.py](verify_stabilizer.py) (standard library). Balanced small-Coppersmith–Winograd/Dicke bounds are credited to Tomar.
