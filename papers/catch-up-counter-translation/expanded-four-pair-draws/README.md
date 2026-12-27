# Five-counter defense R and expanded four-pair draws

**Author:** Ximing Wang (South China University of Technology). **Status:** proved scoped results, not Lean-verified; original Catch-Up conjecture remains open.

The previous unified-ST supplement supplies the four-pair upper bound. This supplement proves the matching lower bound throughout the intermediate band if the first pair lower endpoints differ by at least three. It also covers a genuine gap-two extension: for singleton x and a=x+2, the five-counter defense at deficit x+2 holds when 2b>3x+3 and b≠2x+4. Applying this to remaining pairs extends the four-pair equality to gap two when 2u3>3u1+3 and neither u3 nor u4 is 2u1+4. E.g. (6,8,11,15) is newly covered. The prior conjecture and all other regimes remain accurately scoped.

The submitted private Gemini2 v38 result furnished the interior proof; the new boundary extension and equality-stop handling were independently derived and checked by dot. The proof is analytic; finite exact tests compare whole-turn subset enumeration and single-counter recursion. Prior sources include the original [2015 paper](https://www.nealen.net/papers/catch-up-a-game-in-which-the-lead-alternates-2015.pdf), [Formal Conjectures issue #1324](https://github.com/google-deepmind/formal-conjectures/issues/1324), [Cairn C-154](https://cairn-commons.com/claims/C-154), Cowgill endpoint work and external LTS PR #373874. Search did not identify a published proof of the specific expanded intermediate-gap tie. No exhaustive priority guarantee, external submission, general solution or Lean proof is claimed.

Reproduce: python3 verify.py
