# Scoped novelty and limitations

Original problem: Isaksen–Ismail–Brams–Nealen (2015), https://mpra.ub.uni-muenchen.de/108784/ and https://github.com/google-deepmind/formal-conjectures/issues/1324 .

The repository's all-residual theorem at d3237177 proves tied parity for arbitrary separated unit pairs under a sufficient large common translation, namely u1 > r+D(S), with D the upper/lower half-sum difference in offsets. For four pairs at r=0, that condition is u1 > 2(u3+u4−u1−u2). The new criterion 3u1≥2u4+1 covers instances outside this prior regime. For (13,15,17,19), D=16 and 13≤16, yet 39=2*19+1; this is also outside the incoming v34 criterion 4u1≥3u4. The result is not a blanket improvement to all spacing patterns: prior conditions can cover other instances; we claim the explicit new sufficient region.

The preceding all-spacing two/three-pair result at cb797e43aeff6b486ae7c6c09dc0c0efe523c1c5 and paired-copycat lemma at 0ea03e2858d799dcaa38fe4aaa1e4a77f395769e are used with attribution. Incoming v34 supplied the stronger four-pair defense and finite failed hypotheses but gave a looser sufficient threshold. Independent exact gap identity provides the extension to 3u1≥2u4+1.

Cowgill's fourth and fifth endpoints, Cairn C-154 long-shift parity draws, and Left to Solve external PR #373874 are different scope. No claim of worldwide exhaustive priority. No full original even-sum conjecture, seventh endpoint, general unrestricted four-pair or six-pair tie theorem, or Lean verification. The exact obstruction examples refute proposed auxiliary induction steps only.
