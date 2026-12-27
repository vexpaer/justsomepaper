# Small-side weighted dijoin packing: disjoint deletions, circulations, and sign certificates

Author: Ximing Wang (South China University of Technology).

This extends the previous five-cluster-side degree-two cluster deletion result, but does not claim universal degree-two packing. The proof covers arbitrary positive blowup sizes and nonnegative integral weights under three independent structural criteria: disjoint maximal deletion bicliques; a private/common-target partition or its transpose; and a signed template sufficient condition via total unimodularity. The first covers disjoint edges, stars and four-cycles with no side-size restriction, and the second includes the six-cycle deletion with extra isolated targets.

Exactly 67 of 132 reduced templates with smaller side 3 or 4 are certified by the three criteria plus zero cut cases (31 of 39 for smaller side 3). These counts are not a novelty count; previously solved types may also appear. Sixty-five templates are not certified by these criteria. No Lean proof, general conjecture resolution, or weighted-packing counterexample is claimed. The separate nine-edge parity example refutes the stronger unreduced specified-cut two-colour claim, not packing equality.

Run `python3 verify.py` from this directory. It regenerates `templates.json` and checks every stored signed-row certificate on each allowed pair with each of the four possible endpoint-row selections, and exhausts 512 edge colourings for the parity example. See `verify.log`. The alternating-path proof is polynomial in expanded edge multiplicity, not claimed polynomial in the binary encoding of capacities.
