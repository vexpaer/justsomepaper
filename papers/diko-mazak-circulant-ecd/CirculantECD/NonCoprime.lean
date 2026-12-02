/-
  CirculantECD/NonCoprime.lean


  Complete proof of the non-coprime case for connected simple 4-regular circulants
  C_n(a, b) with odd n ≥ 7, 0 < a < b < n/2, gcd(n, a, b) = 1, and
  gcd(n, a) > 1 ∨ gcd(n, b) > 1:
    - Case 2a (`twisted_torus_Lge5_small_3ecd`): twisted torus T(d, L; c) for odd d ≥ 3,
      odd L ≥ 5, any twist c < L, with class-2 support ≤ 8
    - Case 2b: L = 3, c = 0 reduces to Case 2a by swapping a ↔ b (support ≤ 8)
    - Case 2c (`c3d_1_d_has_3ecd`): 6-line closed-form 3-ecd of C_{3d}(1, d) for odd d ≥ 3
    - Complete non-coprime theorem (`noncoprime_4reg_has_3ecd`)
-/
import CirculantECD.Basic
import CirculantECD.CoprimeStrip


namespace CirculantECD


/-! ### Case 2c: 6-line closed-form 3-ecd of `C_{3d}(1, d)` for odd `d ≥ 3` -/


def c3d_col1 (d u : Nat) : Nat :=
  if u < d then 4 + (u % 2)
  else if (u - d) % 2 == 1 then 2
  else if u - d ≤ d - 1 then 0
  else 1


def c3d_colD (d u : Nat) : Nat :=
  if u == 0 then 5
  else if u == d then 1
  else if u == 2 * d then 3
  else if u < d then 1
  else if u < 2 * d then 3
  else 0


/-- 6-line closed-form 3-ecd of C_{3d}(1, d) for every odd d ≥ 3. -/
theorem c3d_1_d_has_3ecd {d : Nat} (hd : d ≥ 3) (hodd : d % 2 = 1) :
    HasKEcd4 (3 * d) 1 d 3 := by
  let n := 3 * d
  refine ⟨c3d_col1 d, c3d_colD d, ?_, ?_⟩
  · intro u _
    constructor
    · unfold c3d_col1; split <;> (try split) <;> (try split) <;> omega
    · unfold c3d_colD; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
  · intro v hv cl hcl
    unfold inc4
    -- Evaluate all 4 incident edges at v by splitting on v = 0, 0 < v < d, v = d, d < v < 2d, v = 2d, 2d < v < 3d
    by_cases hv0 : v = 0
    · rw [hv0]
      have hm1 : (0 + n - 1) % n = 3 * d - 1 := by
        have : 0 + n - 1 = 3 * d - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hmd : (0 + n - d) % n = 2 * d := by
        have : 0 + n - d = 2 * d := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hmd]
      have h1 : c3d_col1 d 0 = 4 := by unfold c3d_col1; simp [show 0 < d by omega]
      have h2 : c3d_col1 d (3 * d - 1) = 2 := by
        unfold c3d_col1
        have ha : ¬ (3 * d - 1 < d) := by omega
        have hb : ((3 * d - 1 - d) % 2 == 1) = true := by simp; omega
        simp [ha, hb]
      have h3 : c3d_colD d 0 = 5 := by unfold c3d_colD; simp
      have h4 : c3d_colD d (2 * d) = 3 := by
        unfold c3d_colD
        have ha : (2 * d == 0) = false := by simp; omega
        have hb : (2 * d == d) = false := by simp; omega
        simp [ha, hb]
      rw [h1, h2, h3, h4]
      exact classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
    · by_cases hvd_lt : v < d
      · have hm1 : (v + n - 1) % n = v - 1 := by
          have : v + n - 1 = (v - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hmd : (v + n - d) % n = v + 2 * d := by
          have : v + n - d = v + 2 * d := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hmd]
        have h1 : c3d_col1 d v = 4 + v % 2 := by unfold c3d_col1; simp [hvd_lt]
        have h2 : c3d_col1 d (v - 1) = 4 + (v - 1) % 2 := by
          unfold c3d_col1; simp [show v - 1 < d by omega]
        have h3 : c3d_colD d v = 1 := by
          unfold c3d_colD
          have ha : (v == 0) = false := by simp; omega
          have hb : (v == d) = false := by simp; omega
          have hc : (v == 2 * d) = false := by simp; omega
          simp [ha, hb, hc, hvd_lt]
        have h4 : c3d_colD d (v + 2 * d) = 0 := by
          unfold c3d_colD
          have ha : (v + 2 * d == 0) = false := by simp; omega
          have hb : (v + 2 * d == d) = false := by simp; omega
          have hc : (v + 2 * d == 2 * d) = false := by simp; omega
          have hd1 : ¬ (v + 2 * d < d) := by omega
          have hd2 : ¬ (v + 2 * d < 2 * d) := by omega
          simp [ha, hb, hc, hd1, hd2]
        rw [h1, h2, h3, h4]
        by_cases hev : v % 2 = 0
        · have ho : (v - 1) % 2 = 1 := by omega
          rw [hev, ho]
          exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
        · have ho : v % 2 = 1 := by omega
          have he : (v - 1) % 2 = 0 := by omega
          rw [ho, he]
          exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
      · by_cases hvd : v = d
        · rw [hvd]
          have hm1 : (d + n - 1) % n = d - 1 := by
            have : d + n - 1 = (d - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hmd : (d + n - d) % n = 0 := by
            have : d + n - d = n := by omega
            rw [this, Nat.mod_self]
          rw [hm1, hmd]
          have h1 : c3d_col1 d d = 0 := by
            unfold c3d_col1
            have ha : ¬ (d < d) := by omega
            simp [ha]
          have h2 : c3d_col1 d (d - 1) = 4 := by
            unfold c3d_col1
            have ha : d - 1 < d := by omega
            have hb : (d - 1) % 2 = 0 := by omega
            simp [ha, hb]
          have h3 : c3d_colD d d = 1 := by
            unfold c3d_colD
            have ha : (d == 0) = false := by simp; omega
            simp [ha]
          have h4 : c3d_colD d 0 = 5 := by unfold c3d_colD; simp
          rw [h1, h2, h3, h4]
          exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
        · by_cases hv2d_lt : v < 2 * d
          · have hm1 : (v + n - 1) % n = v - 1 := by
              have : v + n - 1 = (v - 1) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hmd : (v + n - d) % n = v - d := by
              have : v + n - d = (v - d) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hm1, hmd]
            have h3 : c3d_colD d v = 3 := by
              unfold c3d_colD
              have ha : (v == 0) = false := by simp; omega
              have hb : (v == d) = false := by simp; omega
              have hc : (v == 2 * d) = false := by simp; omega
              have hd1 : ¬ (v < d) := by omega
              simp [ha, hb, hc, hd1, hv2d_lt]
            have h4 : c3d_colD d (v - d) = 1 := by
              unfold c3d_colD
              have ha : (v - d == 0) = false := by simp; omega
              have hb : (v - d == d) = false := by simp; omega
              have hc : (v - d == 2 * d) = false := by simp; omega
              have hd1 : v - d < d := by omega
              simp [ha, hb, hc, hd1]
            rw [h3, h4]
            by_cases hev : (v - d) % 2 = 0
            · have h1 : c3d_col1 d v = 0 := by
                unfold c3d_col1
                have ha : ¬ (v < d) := by omega
                have hb : ((v - d) % 2 == 1) = false := by simp [hev]
                have hc : v - d ≤ d - 1 := by omega
                simp [ha, hb, hc]
              have h2 : c3d_col1 d (v - 1) = 2 := by
                unfold c3d_col1
                have ha : ¬ (v - 1 < d) := by omega
                have hb : ((v - 1 - d) % 2 == 1) = true := by simp; omega
                simp [ha, hb]
              rw [h1, h2]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
            · have h1 : c3d_col1 d v = 2 := by
                unfold c3d_col1
                have ha : ¬ (v < d) := by omega
                have hb : ((v - d) % 2 == 1) = true := by simp; omega
                simp [ha, hb]
              have h2 : c3d_col1 d (v - 1) = 0 := by
                unfold c3d_col1
                have ha : ¬ (v - 1 < d) := by omega
                have hb : ((v - 1 - d) % 2 == 1) = false := by simp; omega
                have hc : v - 1 - d ≤ d - 1 := by omega
                simp [ha, hb, hc]
              rw [h1, h2]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
          · by_cases hv2d : v = 2 * d
            · rw [hv2d]
              have hm1 : (2 * d + n - 1) % n = 2 * d - 1 := by
                have : 2 * d + n - 1 = (2 * d - 1) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hmd : (2 * d + n - d) % n = d := by
                have : 2 * d + n - d = d + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hm1, hmd]
              have h1 : c3d_col1 d (2 * d) = 2 := by
                unfold c3d_col1
                have ha : ¬ (2 * d < d) := by omega
                have hb : ((2 * d - d) % 2 == 1) = true := by simp; omega
                simp [ha, hb]
              have h2 : c3d_col1 d (2 * d - 1) = 0 := by
                unfold c3d_col1
                have ha : ¬ (2 * d - 1 < d) := by omega
                have hb : ((2 * d - 1 - d) % 2 == 1) = false := by simp; omega
                have hc : 2 * d - 1 - d ≤ d - 1 := by omega
                simp [ha, hb, hc]
              have h3 : c3d_colD d (2 * d) = 3 := by
                unfold c3d_colD
                have ha : (2 * d == 0) = false := by simp; omega
                have hb : (2 * d == d) = false := by simp; omega
                simp [ha, hb]
              have h4 : c3d_colD d d = 1 := by
                unfold c3d_colD
                have ha : (d == 0) = false := by simp; omega
                simp [ha]
              rw [h1, h2, h3, h4]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
            · -- 2 * d < v < 3 * d
              have hm1 : (v + n - 1) % n = v - 1 := by
                have : v + n - 1 = (v - 1) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have hmd : (v + n - d) % n = v - d := by
                have : v + n - d = (v - d) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hm1, hmd]
              have h3 : c3d_colD d v = 0 := by
                unfold c3d_colD
                have ha : (v == 0) = false := by simp; omega
                have hb : (v == d) = false := by simp; omega
                have hc : (v == 2 * d) = false := by simp; omega
                have hd1 : ¬ (v < d) := by omega
                have hd2 : ¬ (v < 2 * d) := by omega
                simp [ha, hb, hc, hd1, hd2]
              have h4 : c3d_colD d (v - d) = 3 := by
                unfold c3d_colD
                have ha : (v - d == 0) = false := by simp; omega
                have hb : (v - d == d) = false := by simp; omega
                have hc : (v - d == 2 * d) = false := by simp; omega
                have hd1 : ¬ (v - d < d) := by omega
                have hd2 : v - d < 2 * d := by omega
                simp [ha, hb, hc, hd1, hd2]
              rw [h3, h4]
              by_cases hev : (v - d) % 2 = 0
              · have h1 : c3d_col1 d v = 1 := by
                  unfold c3d_col1
                  have ha : ¬ (v < d) := by omega
                  have hb : ((v - d) % 2 == 1) = false := by simp [hev]
                  have hc : ¬ (v - d ≤ d - 1) := by omega
                  simp [ha, hb, hc]
                have h2 : c3d_col1 d (v - 1) = 2 := by
                  unfold c3d_col1
                  have ha : ¬ (v - 1 < d) := by omega
                  have hb : ((v - 1 - d) % 2 == 1) = true := by simp; omega
                  simp [ha, hb]
                rw [h1, h2]
                exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
              · have h1 : c3d_col1 d v = 2 := by
                  unfold c3d_col1
                  have ha : ¬ (v < d) := by omega
                  have hb : ((v - d) % 2 == 1) = true := by simp; omega
                  simp [ha, hb]
                have h2 : c3d_col1 d (v - 1) = 1 := by
                  unfold c3d_col1
                  have ha : ¬ (v - 1 < d) := by omega
                  have hb : ((v - 1 - d) % 2 == 1) = false := by simp; omega
                  have hc : ¬ (v - 1 - d ≤ d - 1) := by omega
                  simp [ha, hb, hc]
                rw [h1, h2]
                exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl


/-! ### Case 2a: Twisted Torus `T(d, L; c)` for odd `d ≥ 3`, odd `L ≥ 5`, any `c < L` (support ≤ 8) -/


/-- Horizontal edge colour `H[x][y]` on the twisted torus T(d, L; c) for odd d ≥ 3, odd L ≥ 5. -/
def torusH (d L x y : Nat) : Nat :=
  if x == 0 then 0
  else if x < d - 2 then
    if x % 2 == 1 then
      if y == 0 then 2 else if y == 1 then 3 else 1
    else 0
  else if x == d - 2 then
    -- Old column 1
    if y == 0 then 1
    else if y == L - 3 || y == L - 2 then 5
    else if y == L - 1 then 3
    else 2
  else
    -- Old column 2 (x = d - 1)
    if y == L - 3 then 4
    else if y == L - 2 then 1
    else if y == L - 1 then 5
    else 3


/-- Vertical edge colour `V[x][y]` on the twisted torus T(d, L; c) for odd d ≥ 3, odd L ≥ 5. -/
def torusV (d L c x y : Nat) : Nat :=
  if x == 0 then
    let r := (y + L - c) % L
    if r == L - 3 then 5
    else if r == L - 2 then 4
    else if r == L - 1 then 1
    else if r % 2 == 0 then 2
    else 1
  else if x < d - 2 then
    if x % 2 == 1 then
      if y == 0 then 1 else 2 + (y - 1) % 2
    else
      if y == 0 then 1 else 2 + (L - y) % 2
  else if x == d - 2 then
    -- Old column 1
    if y == L - 3 then 4
    else if y == L - 1 then 2
    else if y % 2 == 0 then 3
    else 1
  else
    -- Old column 2 (x = d - 1)
    if y == L - 2 then 4
    else if y == L - 1 then 2
    else y % 2


/-- Local Proposition 2 check on the twisted torus T(d, L; c) at vertex `(x, y)`. -/
theorem torus_local_ok {d L c x y cl : Nat}
    (hd : d ≥ 3) (hd_odd : d % 2 = 1)
    (hL : L ≥ 5) (hL_odd : L % 2 = 1)
    (hc : c < L) (hx : x < d) (hy : y < L) (hcl : cl < 3) :
    let h_in := if x == 0 then torusH d L (d - 1) ((y + L - c) % L) else torusH d L (x - 1) y
    let h_out := torusH d L x y
    let v_out := torusV d L c x y
    let v_in := torusV d L c x ((y + L - 1) % L)
    ClassOkAt [h_out, h_in, v_out, v_in] cl := by
  dsimp only
  -- Split on the 5 column types: x = 0, x odd < d-2, x even < d-2, x = d-2, x = d-1
  by_cases hx0 : x = 0
  · subst hx0
    have h_out : torusH d L 0 y = 0 := by unfold torusH; simp
    let r := (y + L - c) % L
    have hr_lt : r < L := Nat.mod_lt _ (by omega)
    have hr_pred : ((y + L - 1) % L + L - c) % L = (r + L - 1) % L := by
      have h1 : (y + L - 1) % L + L - c + c = (y + L - 1) % L + L := by omega
      have h2 : (((y + L - 1) % L + L - c) % L + c) % L = (y + L - 1) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.add_mod_right, Nat.mod_mod]
      have h3 : (((r + L - 1) % L) + c) % L = (y + L - 1) % L := by
        have hr1 : (r + c) % L = y := by
          have : r = (y + L - c) % L := rfl
          rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : y + L - c + c = y + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
        have hstep : (((r + L - 1) % L) + c + 1) % L = (y + L - 1 + 1) % L := by
          have hL1 : (((r + L - 1) % L) + c + 1) % L = ((r + L - 1) + 1 + c) % L := by
            have : (r + L - 1) % L + c + 1 = ((r + L - 1) % L + 1) + c := by omega
            rw [this, Nat.add_mod ((r + L - 1) % L + 1), Nat.add_mod ((r + L - 1) % L), Nat.mod_mod,
                ← Nat.add_mod (r + L - 1), ← Nat.add_mod]
          rw [hL1]
          have hL2 : r + L - 1 + 1 + c = (r + c) + L := by omega
          rw [hL2, Nat.add_mod_right, hr1]
          have hR : y + L - 1 + 1 = y + L := by omega
          rw [hR, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
        exact mod_cancel_add (by omega : 1 < L) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by
          rw [Nat.add_mod (((r + L - 1) % L + c) % L), Nat.mod_mod, ← Nat.add_mod]
          rw [Nat.add_mod ((y + L - 1) % L), Nat.mod_mod, ← Nat.add_mod]
          exact hstep)
      exact mod_cancel_add hc (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (h2.trans h3.symm)
    have h_in : torusH d L (d - 1) r =
        if r == L - 3 then 4 else if r == L - 2 then 1 else if r == L - 1 then 5 else 3 := by
      unfold torusH
      have ha : (d - 1 == 0) = false := by simp; omega
      have hb : ¬ (d - 1 < d - 2) := by omega
      have hc1 : (d - 1 == d - 2) = false := by simp; omega
      simp [ha, hb, hc1]
    have hv_out : torusV d L c 0 y =
        if r == L - 3 then 5 else if r == L - 2 then 4 else if r == L - 1 then 1 else if r % 2 == 0 then 2 else 1 := by
      unfold torusV; simp [r]
    have hv_in : torusV d L c 0 ((y + L - 1) % L) =
        let rp := (r + L - 1) % L
        if rp == L - 3 then 5 else if rp == L - 2 then 4 else if rp == L - 1 then 1 else if rp % 2 == 0 then 2 else 1 := by
      unfold torusV; simp [hr_pred]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [h_out, hv_out, hv_in]
    change ClassOkAt [0, torusH d L (d - 1) r, _, _] cl
    rw [h_in]
    dsimp only
    by_cases hr0 : r = 0
    · have hrp : (r + L - 1) % L = L - 1 := by
        have : r + L - 1 = L - 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [hrp, hr0]
      have h1 : (0 == L - 3) = false := by simp; omega
      have h2 : (0 == L - 2) = false := by simp; omega
      have h3 : (0 == L - 1) = false := by simp; omega
      have h4 : (L - 1 == L - 3) = false := by simp; omega
      have h5 : (L - 1 == L - 2) = false := by simp; omega
      simp only [h1, h2, h3, h4, h5, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_mod]
      exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
    · have hrp : (r + L - 1) % L = r - 1 := by
        have : r + L - 1 = (r - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hrp]
      by_cases hr3 : r = L - 3
      · rw [hr3]
        have h1 : (L - 3 - 1 == L - 3) = false := by simp; omega
        have h2 : (L - 3 - 1 == L - 2) = false := by simp; omega
        have h3 : (L - 3 - 1 == L - 1) = false := by simp; omega
        have h4 : ((L - 3 - 1) % 2 == 0) = false := by simp; omega
        simp only [beq_self_eq_true, ↓reduceIte, h1, h2, h3, h4, Bool.false_eq_true]
        exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
      · by_cases hr2 : r = L - 2
        · rw [hr2]
          have h1 : (L - 2 == L - 3) = false := by simp; omega
          have h2 : (L - 2 - 1 == L - 3) = true := by simp; omega
          simp only [h1, h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
        · by_cases hr1 : r = L - 1
          · rw [hr1]
            have h1 : (L - 1 == L - 3) = false := by simp; omega
            have h2 : (L - 1 == L - 2) = false := by simp; omega
            have h3 : (L - 1 - 1 == L - 3) = false := by simp; omega
            have h4 : (L - 1 - 1 == L - 2) = true := by simp; omega
            simp only [h1, h2, h3, h4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
          · -- 1 ≤ r ≤ L - 4
            have h1 : (r == L - 3) = false := by simp; omega
            have h2 : (r == L - 2) = false := by simp; omega
            have h3 : (r == L - 1) = false := by simp; omega
            have h4 : (r - 1 == L - 3) = false := by simp; omega
            have h5 : (r - 1 == L - 2) = false := by simp; omega
            have h6 : (r - 1 == L - 1) = false := by simp; omega
            simp only [h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ↓reduceIte]
            by_cases hev : r % 2 = 0
            · have ho : ((r - 1) % 2 == 0) = false := by simp; omega
              simp only [hev, beq_self_eq_true, ↓reduceIte, ho, Bool.false_eq_true]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
            · have he : ((r - 1) % 2 == 0) = true := by simp; omega
              have hne : (r % 2 == 0) = false := by simp; omega
              simp only [hne, he, Bool.false_eq_true, ↓reduceIte]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
  · have hx0b : (x == 0) = false := beq_false_of_ne hx0
    simp only [hx0b, Bool.false_eq_true, ↓reduceIte]
    by_cases hmid : x < d - 2
    · by_cases hxodd : x % 2 = 1
      · -- Column A (odd x, 1 ≤ x ≤ d - 3)
        have h_in : torusH d L (x - 1) y = 0 := by
          unfold torusH
          by_cases hx1 : x = 1
          · rw [hx1]; simp
          · have ha : (x - 1 == 0) = false := by simp; omega
            have hb : x - 1 < d - 2 := by omega
            have hc1 : ((x - 1) % 2 == 1) = false := by simp; omega
            simp [ha, hb, hc1]
        have h_out : torusH d L x y = if y == 0 then 2 else if y == 1 then 3 else 1 := by
          unfold torusH; simp [hx0b, hmid, hxodd]
        have hv_out : torusV d L c x y = if y == 0 then 1 else 2 + (y - 1) % 2 := by
          unfold torusV; simp [hx0b, hmid, hxodd]
        have hv_in : torusV d L c x ((y + L - 1) % L) =
            if (y + L - 1) % L == 0 then 1 else 2 + ((y + L - 1) % L - 1) % 2 := by
          unfold torusV; simp [hx0b, hmid, hxodd]
        rw [h_in, h_out, hv_out, hv_in]
        by_cases hy0 : y = 0
        · rw [hy0]
          have hm : (0 + L - 1) % L = L - 1 := by
            have : 0 + L - 1 = L - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hm]
          have h1 : (L - 1 == 0) = false := by simp; omega
          have h2 : (L - 1 - 1) % 2 = 1 := by omega
          simp only [beq_self_eq_true, ↓reduceIte, h1, Bool.false_eq_true, h2]
          exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
        · have hm : (y + L - 1) % L = y - 1 := by
            have : y + L - 1 = (y - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]
          by_cases hy1 : y = 1
          · rw [hy1]
            exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
          · have h1 : (y == 0) = false := by simp; omega
            have h2 : (y == 1) = false := by simp; omega
            have h3 : (y - 1 == 0) = false := by simp; omega
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
            by_cases hev : (y - 1) % 2 = 0
            · have ho : (y - 1 - 1) % 2 = 1 := by omega
              rw [hev, ho]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
            · have ho : (y - 1) % 2 = 1 := by omega
              have he : (y - 1 - 1) % 2 = 0 := by omega
              rw [ho, he]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
      · -- Column B (even x, 2 ≤ x ≤ d - 3)
        have h_in : torusH d L (x - 1) y = if y == 0 then 2 else if y == 1 then 3 else 1 := by
          unfold torusH
          have ha : (x - 1 == 0) = false := by simp; omega
          have hb : x - 1 < d - 2 := by omega
          have hc1 : ((x - 1) % 2 == 1) = true := by simp; omega
          simp [ha, hb, hc1]
        have h_out : torusH d L x y = 0 := by
          unfold torusH
          have hc1 : (x % 2 == 1) = false := by simp; omega
          simp [hx0b, hmid, hc1]
        have hv_out : torusV d L c x y = if y == 0 then 1 else 2 + (L - y) % 2 := by
          unfold torusV
          have hc1 : (x % 2 == 1) = false := by simp; omega
          simp [hx0b, hmid, hc1]
        have hv_in : torusV d L c x ((y + L - 1) % L) =
            if (y + L - 1) % L == 0 then 1 else 2 + (L - (y + L - 1) % L) % 2 := by
          unfold torusV
          have hc1 : (x % 2 == 1) = false := by simp; omega
          simp [hx0b, hmid, hc1]
        rw [h_in, h_out, hv_out, hv_in]
        by_cases hy0 : y = 0
        · rw [hy0]
          have hm : (0 + L - 1) % L = L - 1 := by
            have : 0 + L - 1 = L - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hm]
          have h1 : (L - 1 == 0) = false := by simp; omega
          have h2 : (L - (L - 1)) % 2 = 1 := by omega
          simp only [beq_self_eq_true, ↓reduceIte, h1, Bool.false_eq_true, h2]
          exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
        · have hm : (y + L - 1) % L = y - 1 := by
            have : y + L - 1 = (y - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]
          by_cases hy1 : y = 1
          · rw [hy1]
            have h1 : (1 == 0) = false := by simp
            have h2 : (L - 1) % 2 = 0 := by omega
            simp only [h1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, h2]
            exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
          · have h1 : (y == 0) = false := by simp; omega
            have h2 : (y == 1) = false := by simp; omega
            have h3 : (y - 1 == 0) = false := by simp; omega
            simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
            by_cases hev : (L - y) % 2 = 0
            · have ho : (L - (y - 1)) % 2 = 1 := by omega
              rw [hev, ho]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
            · have ho : (L - y) % 2 = 1 := by omega
              have he : (L - (y - 1)) % 2 = 0 := by omega
              rw [ho, he]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
    · by_cases hxd2 : x = d - 2
      · -- Column d - 2 (old column 1)
        subst hxd2
        have h_in : torusH d L (d - 2 - 1) y = 0 := by
          unfold torusH
          by_cases hd3 : d = 3
          · subst hd3; simp
          · have ha : (d - 2 - 1 == 0) = false := by simp; omega
            have hb : d - 2 - 1 < d - 2 := by omega
            have hc1 : ((d - 2 - 1) % 2 == 1) = false := by simp; omega
            simp [ha, hb, hc1]
        have h_out : torusH d L (d - 2) y =
            if y == 0 then 1 else if y == L - 3 || y == L - 2 then 5 else if y == L - 1 then 3 else 2 := by
          unfold torusH
          have ha : (d - 2 == 0) = false := by simp; omega
          simp [ha]
        have hv_out : torusV d L c (d - 2) y =
            if y == L - 3 then 4 else if y == L - 1 then 2 else if y % 2 == 0 then 3 else 1 := by
          unfold torusV
          have ha : (d - 2 == 0) = false := by simp; omega
          simp [ha]
        have hv_in : torusV d L c (d - 2) ((y + L - 1) % L) =
            let yp := (y + L - 1) % L
            if yp == L - 3 then 4 else if yp == L - 1 then 2 else if yp % 2 == 0 then 3 else 1 := by
          unfold torusV
          have ha : (d - 2 == 0) = false := by simp; omega
          simp [ha]
        rw [h_in, h_out, hv_out, hv_in]; dsimp only
        by_cases hy0 : y = 0
        · rw [hy0]
          have hm : (0 + L - 1) % L = L - 1 := by
            have : 0 + L - 1 = L - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hm]
          have h1 : (0 == L - 3) = false := by simp; omega
          have h2 : (0 == L - 1) = false := by simp; omega
          have h3 : (L - 1 == L - 3) = false := by simp; omega
          simp only [beq_self_eq_true, ↓reduceIte, h1, h2, h3, Bool.false_eq_true, Nat.zero_mod]
          exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
        · have hm : (y + L - 1) % L = y - 1 := by
            have : y + L - 1 = (y - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]
          by_cases hy3 : y = L - 3
          · rw [hy3]
            have h1 : (L - 3 == 0) = false := by simp; omega
            have h2 : (L - 3 - 1 == L - 3) = false := by simp; omega
            have h3 : (L - 3 - 1 == L - 1) = false := by simp; omega
            have h4 : ((L - 3 - 1) % 2 == 0) = false := by simp; omega
            simp only [h1, h2, h3, h4, beq_self_eq_true, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
            exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
          · by_cases hy2 : y = L - 2
            · rw [hy2]
              have h1 : (L - 2 == 0) = false := by simp; omega
              have h2 : (L - 2 == L - 3) = false := by simp; omega
              have h3 : (L - 2 == L - 1) = false := by simp; omega
              have h4 : ((L - 2) % 2 == 0) = false := by simp; omega
              have h5 : (L - 2 - 1 == L - 3) = true := by simp; omega
              simp only [h1, h2, h3, h4, h5, beq_self_eq_true, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
            · by_cases hy1 : y = L - 1
              · rw [hy1]
                have h1 : (L - 1 == 0) = false := by simp; omega
                have h2 : (L - 1 == L - 3) = false := by simp; omega
                have h3 : (L - 1 == L - 2) = false := by simp; omega
                have h4 : (L - 1 - 1 == L - 3) = false := by simp; omega
                have h5 : (L - 1 - 1 == L - 1) = false := by simp; omega
                have h6 : ((L - 1 - 1) % 2 == 0) = false := by simp; omega
                simp only [h1, h2, h3, h4, h5, h6, beq_self_eq_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
              · -- 1 ≤ y ≤ L - 4
                have h1 : (y == 0) = false := by simp; omega
                have h2 : (y == L - 2) = false := by simp; omega
                have h3 : (y == L - 1) = false := by simp; omega
                have h4 : (y == L - 3) = false := by simp; omega
                have h5 : (y - 1 == L - 3) = false := by simp; omega
                have h6 : (y - 1 == L - 1) = false := by simp; omega
                simp only [h1, h2, h3, h4, h5, h6, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                by_cases hev : y % 2 = 0
                · have ho : ((y - 1) % 2 == 0) = false := by simp; omega
                  simp only [hev, beq_self_eq_true, ↓reduceIte, ho, Bool.false_eq_true]
                  exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
                · have he : ((y - 1) % 2 == 0) = true := by simp; omega
                  have hne : (y % 2 == 0) = false := by simp; omega
                  simp only [hne, he, Bool.false_eq_true, ↓reduceIte]
                  exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
      · -- Column d - 1 (old column 2)
        have hxd1 : x = d - 1 := by omega
        subst hxd1
        have h_in : torusH d L (d - 1 - 1) y =
            if y == 0 then 1 else if y == L - 3 || y == L - 2 then 5 else if y == L - 1 then 3 else 2 := by
          unfold torusH
          have ha : (d - 1 - 1 == 0) = false := by simp; omega
          have hb : ¬ (d - 1 - 1 < d - 2) := by omega
          have hc1 : (d - 1 - 1 == d - 2) = true := by simp; omega
          simp [ha, hb, hc1]
        have h_out : torusH d L (d - 1) y =
            if y == L - 3 then 4 else if y == L - 2 then 1 else if y == L - 1 then 5 else 3 := by
          unfold torusH
          have ha : (d - 1 == 0) = false := by simp; omega
          have hb : ¬ (d - 1 < d - 2) := by omega
          have hc1 : (d - 1 == d - 2) = false := by simp; omega
          simp [ha, hb, hc1]
        have hv_out : torusV d L c (d - 1) y =
            if y == L - 2 then 4 else if y == L - 1 then 2 else y % 2 := by
          unfold torusV
          have ha : (d - 1 == 0) = false := by simp; omega
          have hb : ¬ (d - 1 < d - 2) := by omega
          have hc1 : (d - 1 == d - 2) = false := by simp; omega
          simp [ha, hb, hc1]
        have hv_in : torusV d L c (d - 1) ((y + L - 1) % L) =
            let yp := (y + L - 1) % L
            if yp == L - 2 then 4 else if yp == L - 1 then 2 else yp % 2 := by
          unfold torusV
          have ha : (d - 1 == 0) = false := by simp; omega
          have hb : ¬ (d - 1 < d - 2) := by omega
          have hc1 : (d - 1 == d - 2) = false := by simp; omega
          simp [ha, hb, hc1]
        rw [h_in, h_out, hv_out, hv_in]; dsimp only
        by_cases hy0 : y = 0
        · rw [hy0]
          have hm : (0 + L - 1) % L = L - 1 := by
            have : 0 + L - 1 = L - 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega)]
          rw [hm]
          have h1 : (0 == L - 3) = false := by simp; omega
          have h2 : (0 == L - 2) = false := by simp; omega
          have h3 : (0 == L - 1) = false := by simp; omega
          have h4 : (L - 1 == L - 2) = false := by simp; omega
          simp only [beq_self_eq_true, ↓reduceIte, h1, h2, h3, h4, Bool.false_eq_true, Nat.zero_mod]
          exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
        · have hm : (y + L - 1) % L = y - 1 := by
            have : y + L - 1 = (y - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm]
          by_cases hy3 : y = L - 3
          · rw [hy3]
            have h1 : (L - 3 == 0) = false := by simp; omega
            have h2 : (L - 3 == L - 2) = false := by simp; omega
            have h3 : (L - 3 == L - 1) = false := by simp; omega
            have h4 : (L - 3 - 1 == L - 2) = false := by simp; omega
            have h5 : (L - 3 - 1 == L - 1) = false := by simp; omega
            have h6 : (L - 3) % 2 = 0 := by omega
            have h7 : (L - 3 - 1) % 2 = 1 := by omega
            simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, h1, h2, h3, h4, h5, Bool.false_eq_true, h6, h7]
            exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
          · by_cases hy2 : y = L - 2
            · rw [hy2]
              have h1 : (L - 2 == 0) = false := by simp; omega
              have h2 : (L - 2 == L - 3) = false := by simp; omega
              have h3 : (L - 2 - 1 == L - 2) = false := by simp; omega
              have h4 : (L - 2 - 1 == L - 1) = false := by simp; omega
              have h5 : (L - 2 - 1) % 2 = 0 := by omega
              simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, h1, h2, h3, h4, Bool.false_eq_true, h5]
              exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
            · by_cases hy1 : y = L - 1
              · rw [hy1]
                have h1 : (L - 1 == 0) = false := by simp; omega
                have h2 : (L - 1 == L - 3) = false := by simp; omega
                have h3 : (L - 1 == L - 2) = false := by simp; omega
                have h4 : (L - 1 - 1 == L - 2) = true := by simp; omega
                simp only [beq_self_eq_true, Bool.or_self, ↓reduceIte, h1, h2, h3, h4, Bool.false_eq_true]
                exact classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl
              · -- 1 ≤ y ≤ L - 4
                have h1 : (y == 0) = false := by simp; omega
                have h3 : (y == L - 3) = false := by simp; omega
                have h4 : (y == L - 2) = false := by simp; omega
                have h5 : (y == L - 1) = false := by simp; omega
                have h6 : (y - 1 == L - 2) = false := by simp; omega
                have h7 : (y - 1 == L - 1) = false := by simp; omega
                simp only [h1, h3, h4, h5, h6, h7, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                by_cases hev : y % 2 = 0
                · have ho : (y - 1) % 2 = 1 := by omega
                  rw [hev, ho]
                  exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl
                · have ho : y % 2 = 1 := by omega
                  have he : (y - 1) % 2 = 0 := by omega
                  rw [ho, he]
                  exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by right; decide) (by left; decide) hcl


/-- Helper: when `d = gcd n b`, `L = n / d`, `d ≥ 3`, `L ≥ 5` odd, and `gcd n (gcd a b) = 1`,
    C_n(a, b) is isomorphic to T(d, L; c) and hence has a 3-ecd with support ≤ 8. -/
theorem noncoprime_Lge5_small_3ecd {n a b : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1)
    (_ha_pos : 0 < a) (ha_lt : a < n) (_hb_pos : 0 < b) (hb_lt : b < n)
    (hgcd_ab : Nat.gcd n (Nat.gcd a b) = 1)
    (hd_ge3 : Nat.gcd n b ≥ 3) (hL_ge5 : n / Nat.gcd n b ≥ 5) :
    HasSmallSupport3Ecd4 n a b 8 := by
  let d := Nat.gcd n b
  let L := n / d
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n b
  have hd_dvd_b : d ∣ b := Nat.gcd_dvd_right n b
  have hn_eq : d * L = n := Nat.mul_div_cancel' hd_dvd_n
  have hd_odd : d % 2 = 1 := by
    rcases hd_dvd_n with ⟨k, hk⟩
    by_cases hev : d % 2 = 0
    · have : (d * k) % 2 = 0 := by rw [Nat.mul_mod, hev]; simp
      omega
    · omega
  have hL_odd : L % 2 = 1 := by
    by_cases hev : L % 2 = 0
    · have : (d * L) % 2 = 0 := by rw [Nat.mul_mod, hev]; simp
      omega
    · omega
  -- gcd(d, a) = 1
  have hgcd_da : Nat.gcd d a = 1 := by
    have hdiv : ∀ g, g ∣ d → g ∣ a → g ∣ 1 := by
      intro g hgd hga
      have hgn : g ∣ n := Nat.dvd_trans hgd hd_dvd_n
      have hgb : g ∣ b := Nat.dvd_trans hgd hd_dvd_b
      have hgab : g ∣ Nat.gcd a b := Nat.dvd_gcd hga hgb
      have hgnab : g ∣ Nat.gcd n (Nat.gcd a b) := Nat.dvd_gcd hgn hgab
      rw [hgcd_ab] at hgnab; exact hgnab
    exact Nat.dvd_one.mp (hdiv (Nat.gcd d a) (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_right d a))
  -- b_red = b / d satisfies gcd(L, b_red) = 1
  let b_red := b / d
  have hb_eq : d * b_red = b := Nat.mul_div_cancel' hd_dvd_b
  have hgcd_Lbr : Nat.gcd L b_red = 1 := by
    let g := Nat.gcd L b_red
    have hgdL : g ∣ L := Nat.gcd_dvd_left L b_red
    have hgdbr : g ∣ b_red := Nat.gcd_dvd_right L b_red
    have hdg_n : d * g ∣ n := by
      rw [← hn_eq]; exact Nat.mul_dvd_mul_left d hgdL
    have hdg_b : d * g ∣ b := by
      rw [← hb_eq]; exact Nat.mul_dvd_mul_left d hgdbr
    have hdg_d : d * g ∣ d := Nat.dvd_gcd hdg_n hdg_b
    have hg1 : g ∣ 1 := by
      rcases hdg_d with ⟨k, hk⟩
      have : g * k = 1 := by
        have h1 : d * (g * k) = d * 1 := by rw [← Nat.mul_assoc, ← hk, Nat.mul_one]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) h1
      exact ⟨k, this.symm⟩
    exact Nat.dvd_one.mp hg1
  obtain ⟨invA_d, _, hinvA_lt, ha_invd⟩ := exists_modInv (by omega : d ≥ 2) hgcd_da
  have hL5' : L ≥ 5 := hL_ge5
  have hd3' : d ≥ 3 := hd_ge3
  obtain ⟨invB_L, _, hinvB_lt, hb_invL⟩ := exists_modInv (by omega : L ≥ 2) hgcd_Lbr
  let c := (a * invB_L) % L
  have hc_lt : c < L := Nat.mod_lt _ (by omega)
  -- Coordinate functions xOf u ∈ [0, d-1], yOf u ∈ [0, L-1]
  let xOf : Nat → Nat := fun u => (u * invA_d) % d
  let yOf : Nat → Nat := fun u => (((u + n - (xOf u * a) % n) % n) / d * invB_L) % L
  -- Key property: u = (xOf u * a + yOf u * b) % n for u < n
  have hdiv_d : ∀ u, d ∣ ((u + n - (xOf u * a) % n) % n) := by
    intro u
    rw [Nat.dvd_mod_iff hd_dvd_n]
    -- Show (u + n - (xOf u * a) % n) % d = 0
    have hxa : (xOf u * a) % d = u % d := by
      calc (xOf u * a) % d
          = ((u * invA_d) % d * a) % d := rfl
        _ = (u * invA_d * a) % d := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (u * (a * invA_d)) % d := by rw [Nat.mul_assoc, Nat.mul_comm invA_d a]
        _ = ((u % d) * ((a * invA_d) % d)) % d := Nat.mul_mod _ _ _
        _ = u % d := by rw [ha_invd, Nat.mul_one, Nat.mod_mod]
    have hxa_n : ((xOf u * a) % n) % d = u % d := by
      rw [Nat.mod_mod_of_dvd _ hd_dvd_n, hxa]
    have hle : (xOf u * a) % n < n := Nat.mod_lt _ (by omega)
    have hsum : (u + n - (xOf u * a) % n) + (xOf u * a) % n = u + n := by omega
    have hmod_sum : ((u + n - (xOf u * a) % n) % d + ((xOf u * a) % n) % d) % d = u % d := by
      rw [← Nat.add_mod, hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd_dvd_n, Nat.add_zero, Nat.mod_mod]
    rw [hxa_n] at hmod_sum
    have h0 : (u + n - (xOf u * a) % n) % d = 0 := by
      have hadd : ((u + n - (xOf u * a) % n) % d + u % d) % d = (0 + u % d) % d := by
        rw [hmod_sum, Nat.zero_add, Nat.mod_mod]
      exact mod_cancel_add (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega) hadd
    exact Nat.dvd_of_mod_eq_zero h0
  have hrecon : ∀ u, u < n → (xOf u * a + yOf u * b) % n = u := by
    intro u hu
    let w := (u + n - (xOf u * a) % n) % n
    have hw_dvd : d ∣ w := hdiv_d u
    have hwb : (yOf u * b) % n = w := by
      have hq : w / d < L := by
        have hw_lt : w < d * L := by rw [hn_eq]; exact Nat.mod_lt _ (by omega)
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by rw [Nat.mul_comm]; exact hw_lt)
      have hy_mul : (yOf u * b_red) % L = w / d := by
        calc (yOf u * b_red) % L
            = ((w / d * invB_L) % L * b_red) % L := rfl
          _ = (w / d * invB_L * b_red) % L := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (w / d * (b_red * invB_L)) % L := by rw [Nat.mul_assoc, Nat.mul_comm invB_L b_red]
          _ = ((w / d % L) * ((b_red * invB_L) % L)) % L := Nat.mul_mod _ _ _
          _ = w / d := by rw [hb_invL, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hq]
      calc (yOf u * b) % n
          = (d * (yOf u * b_red)) % (d * L) := by
              rw [hn_eq, ← hb_eq, Nat.mul_left_comm]
        _ = d * ((yOf u * b_red) % L) := Nat.mul_mod_mul_left d _ L
        _ = d * (w / d) := by rw [hy_mul]
        _ = w := Nat.mul_div_cancel' hw_dvd
    have hw_add : ((xOf u * a) % n + w) % n = u := by
      have hle : (xOf u * a) % n < n := Nat.mod_lt _ (by omega)
      calc ((xOf u * a) % n + w) % n
          = ((xOf u * a) % n % n + (u + n - (xOf u * a) % n) % n) % n := by rw [Nat.add_mod ((xOf u * a) % n) w]; dsimp only [w]; rw [Nat.mod_mod, Nat.mod_mod]
        _ = ((xOf u * a) % n + (u + n - (xOf u * a) % n)) % n := (Nat.add_mod _ _ _).symm
        _ = (u + n) % n := by congr 1; omega
        _ = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu]
    calc (xOf u * a + yOf u * b) % n
        = ((xOf u * a) % n + (yOf u * b) % n) % n := Nat.add_mod _ _ _
      _ = ((xOf u * a) % n + w) % n := by rw [hwb]
      _ = u := hw_add
  -- Also prove (xOf ((x*a + y*b) % n), yOf ((x*a + y*b) % n)) = (x, y) for x < d, y < L
  have hxy_of_phi : ∀ x y, x < d → y < L →
      xOf ((x * a + y * b) % n) = x ∧ yOf ((x * a + y * b) % n) = y := by
    intro x y hx hy
    have hxe : xOf ((x * a + y * b) % n) = x := by
      change (((x * a + y * b) % n) * invA_d) % d = x
      rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ hd_dvd_n, ← Nat.mul_mod]
      have hmod_b : (x * a + y * b) % d = (x * a) % d := by
        rw [Nat.add_mod, Nat.mul_mod y b d, Nat.mod_eq_zero_of_dvd hd_dvd_b, Nat.mul_zero, Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
      calc ((x * a + y * b) * invA_d) % d
          = (((x * a + y * b) % d) * (invA_d % d)) % d := Nat.mul_mod _ _ _
        _ = (((x * a) % d) * (invA_d % d)) % d := by rw [hmod_b]
        _ = (x * a * invA_d) % d := (Nat.mul_mod _ _ _).symm
        _ = (x * (a * invA_d)) % d := by rw [Nat.mul_assoc]
        _ = ((x % d) * ((a * invA_d) % d)) % d := Nat.mul_mod _ _ _
        _ = x := by rw [ha_invd, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx]
    refine ⟨hxe, ?_⟩
    -- Now compute yOf
    change ((((x * a + y * b) % n + n - (xOf ((x * a + y * b) % n) * a) % n) % n) / d * invB_L) % L = y
    rw [hxe]
    have hw_eq : ((x * a + y * b) % n + n - (x * a) % n) % n = (y * b) % n := by
      have hadd : (((x * a + y * b) % n + n - (x * a) % n) % n + (x * a) % n) % n =
                  ((y * b) % n + (x * a) % n) % n := by
        have hL1 : (((x * a + y * b) % n + n - (x * a) % n) % n + (x * a) % n) % n = (x * a + y * b) % n := by
          rw [Nat.add_mod (((x * a + y * b) % n + n - (x * a) % n) % n), Nat.mod_mod, ← Nat.add_mod]
          have hle : (x * a) % n < n := Nat.mod_lt _ (by omega)
          have hsum : (x * a + y * b) % n + n - (x * a) % n + (x * a) % n = (x * a + y * b) % n + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_mod]
        have hR1 : ((y * b) % n + (x * a) % n) % n = (x * a + y * b) % n := by
          rw [Nat.add_comm ((y * b) % n), ← Nat.add_mod]
        rw [hL1, hR1]
      exact mod_cancel_add (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadd
    rw [hw_eq]
    have hdiv_yb : ((y * b) % n) / d = (y * b_red) % L := by
      have h1 : (y * b) % n = d * ((y * b_red) % L) := by
        rw [← hn_eq, ← hb_eq, Nat.mul_left_comm, Nat.mul_mod_mul_left]
      rw [h1, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
    rw [hdiv_yb]
    calc ((y * b_red) % L * invB_L) % L
        = (y * b_red * invB_L) % L := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (y * (b_red * invB_L)) % L := by rw [Nat.mul_assoc]
      _ = ((y % L) * ((b_red * invB_L) % L)) % L := Nat.mul_mod _ _ _
      _ = y := by rw [hb_invL, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hy]
  -- Transition formulas for step -b and step -a
  have hstep_b : ∀ v, v < n →
      xOf ((v + n - b) % n) = xOf v ∧ yOf ((v + n - b) % n) = (yOf v + L - 1) % L := by
    intro v hv
    have hx := Nat.mod_lt (v * invA_d) (by omega : 0 < d)
    have hy := Nat.mod_lt (((v + n - (xOf v * a) % n) % n) / d * invB_L) (by omega : 0 < L)
    have hv_eq : (v + n - b) % n = (xOf v * a + ((yOf v + L - 1) % L) * b) % n := by
      have hadd : ((v + n - b) % n + b) % n = ((xOf v * a + ((yOf v + L - 1) % L) * b) % n + b) % n := by
        have hL1 : ((v + n - b) % n + b) % n = v := by
          rw [Nat.add_mod ((v + n - b) % n), Nat.mod_mod, ← Nat.add_mod]
          have : v + n - b + b = v + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        have hR1 : ((xOf v * a + ((yOf v + L - 1) % L) * b) % n + b) % n = v := by
          rw [Nat.add_mod ((xOf v * a + ((yOf v + L - 1) % L) * b) % n), Nat.mod_mod, ← Nat.add_mod]
          have hLb : (L * b) % n = 0 := by
            have : L * b = b_red * n := by
              rw [← hn_eq, ← hb_eq]; rw [Nat.mul_comm L (d * b_red), Nat.mul_assoc, Nat.mul_comm b_red, ← Nat.mul_assoc, Nat.mul_comm (d * L) b_red]
            rw [this, Nat.mul_mod_left]
          have h1 : (((yOf v + L - 1) % L) * b + b) % n = (yOf v * b) % n := by
            have hsum : ((yOf v + L - 1) % L + 1) % L = yOf v := by
              rw [Nat.add_mod ((yOf v + L - 1) % L), Nat.mod_mod, ← Nat.add_mod]
              have : yOf v + L - 1 + 1 = yOf v + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
            have hmul : (((yOf v + L - 1) % L + 1) * b) % n = (yOf v * b) % n := by
              have hq := Nat.div_add_mod ((yOf v + L - 1) % L + 1) L
              rw [hsum] at hq
              have hmul2 : ((yOf v + L - 1) % L + 1) * b = (((yOf v + L - 1) % L + 1) / L) * (L * b) + yOf v * b := by
                calc ((yOf v + L - 1) % L + 1) * b
                    = (L * (((yOf v + L - 1) % L + 1) / L) + yOf v) * b := by rw [hq]
                  _ = L * (((yOf v + L - 1) % L + 1) / L) * b + yOf v * b := Nat.add_mul _ _ _
                  _ = (((yOf v + L - 1) % L + 1) / L) * (L * b) + yOf v * b := by
                      rw [Nat.mul_comm L, Nat.mul_assoc]
              rw [hmul2, Nat.add_mod, Nat.mul_mod, hLb, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
            have : ((yOf v + L - 1) % L) * b + b = ((yOf v + L - 1) % L + 1) * b := by
              rw [Nat.add_mul, Nat.one_mul]
            rw [this, hmul]
          calc (xOf v * a + ((yOf v + L - 1) % L) * b + b) % n
              = (xOf v * a + (((yOf v + L - 1) % L) * b + b)) % n := by rw [Nat.add_assoc]
            _ = (xOf v * a + yOf v * b) % n := by
                rw [Nat.add_mod (xOf v * a), h1, ← Nat.add_mod]
            _ = v := hrecon v hv
        rw [hL1, hR1]
      exact mod_cancel_add hb_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadd
    rw [hv_eq]
    exact hxy_of_phi (xOf v) ((yOf v + L - 1) % L) hx (Nat.mod_lt _ (by omega))
  have hstep_a : ∀ v, v < n →
      (xOf v = 0 → xOf ((v + n - a) % n) = d - 1 ∧ yOf ((v + n - a) % n) = (yOf v + L - c) % L) ∧
      (xOf v > 0 → xOf ((v + n - a) % n) = xOf v - 1 ∧ yOf ((v + n - a) % n) = yOf v) := by
    intro v hv
    have hx := Nat.mod_lt (v * invA_d) (by omega : 0 < d)
    have hy := Nat.mod_lt (((v + n - (xOf v * a) % n) % n) / d * invB_L) (by omega : 0 < L)
    have hda_cb : (d * a) % n = (c * b) % n := by
      have hcb : (c * b_red) % L = a % L := by
        calc (c * b_red) % L
            = ((a * invB_L) % L * b_red) % L := rfl
          _ = (a * invB_L * b_red) % L := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (a * (b_red * invB_L)) % L := by rw [Nat.mul_assoc, Nat.mul_comm invB_L b_red]
          _ = ((a % L) * ((b_red * invB_L) % L)) % L := Nat.mul_mod _ _ _
          _ = a % L := by rw [hb_invL, Nat.mul_one, Nat.mod_mod]
      calc (d * a) % n
          = (d * a) % (d * L) := by rw [hn_eq]
        _ = d * (a % L) := Nat.mul_mod_mul_left d a L
        _ = d * ((c * b_red) % L) := by rw [hcb]
        _ = (d * (c * b_red)) % (d * L) := (Nat.mul_mod_mul_left d (c * b_red) L).symm
        _ = (c * b) % n := by rw [hn_eq, ← hb_eq, Nat.mul_left_comm]
    have hLb : (L * b) % n = 0 := by
      have : L * b = b_red * n := by
        rw [← hn_eq, ← hb_eq]; rw [Nat.mul_comm L (d * b_red), Nat.mul_assoc, Nat.mul_comm b_red, ← Nat.mul_assoc, Nat.mul_comm (d * L) b_red]
      rw [this, Nat.mul_mod_left]
    constructor
    · intro hx0
      have hv_eq : (v + n - a) % n = ((d - 1) * a + ((yOf v + L - c) % L) * b) % n := by
        have hadd : ((v + n - a) % n + a) % n = (((d - 1) * a + ((yOf v + L - c) % L) * b) % n + a) % n := by
          have hL1 : ((v + n - a) % n + a) % n = v := by
            rw [Nat.add_mod ((v + n - a) % n), Nat.mod_mod, ← Nat.add_mod]
            have : v + n - a + a = v + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
          have hR1 : (((d - 1) * a + ((yOf v + L - c) % L) * b) % n + a) % n = v := by
            rw [Nat.add_mod (((d - 1) * a + ((yOf v + L - c) % L) * b) % n), Nat.mod_mod, ← Nat.add_mod]
            have hda : (d - 1) * a + a = d * a := by
              calc (d - 1) * a + a = (d - 1) * a + 1 * a := by simp
                _ = (d - 1 + 1) * a := (Nat.add_mul (d - 1) 1 a).symm
                _ = d * a := by congr 1; omega
            have hsum_y : (((yOf v + L - c) % L + c) * b) % n = (yOf v * b) % n := by
              have hmodL : ((yOf v + L - c) % L + c) % L = yOf v := by
                rw [Nat.add_mod ((yOf v + L - c) % L), Nat.mod_mod, ← Nat.add_mod]
                have : yOf v + L - c + c = yOf v + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
              have hq := Nat.div_add_mod ((yOf v + L - c) % L + c) L
              rw [hmodL] at hq
              have hmul2 : ((yOf v + L - c) % L + c) * b = (((yOf v + L - c) % L + c) / L) * (L * b) + yOf v * b := by
                calc ((yOf v + L - c) % L + c) * b
                    = (L * (((yOf v + L - c) % L + c) / L) + yOf v) * b := by rw [hq]
                  _ = L * (((yOf v + L - c) % L + c) / L) * b + yOf v * b := Nat.add_mul _ _ _
                  _ = (((yOf v + L - c) % L + c) / L) * (L * b) + yOf v * b := by
                      rw [Nat.mul_comm L, Nat.mul_assoc]
              rw [hmul2, Nat.add_mod, Nat.mul_mod, hLb, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
            calc ((d - 1) * a + ((yOf v + L - c) % L) * b + a) % n
                = (d * a + ((yOf v + L - c) % L) * b) % n := by
                    congr 1; omega
              _ = ((d * a) % n + (((yOf v + L - c) % L) * b) % n) % n := Nat.add_mod _ _ _
              _ = ((c * b) % n + (((yOf v + L - c) % L) * b) % n) % n := by rw [hda_cb]
              _ = (c * b + ((yOf v + L - c) % L) * b) % n := (Nat.add_mod _ _ _).symm
              _ = (((yOf v + L - c) % L + c) * b) % n := by rw [Nat.add_comm, ← Nat.add_mul]
              _ = (yOf v * b) % n := hsum_y
              _ = (xOf v * a + yOf v * b) % n := by rw [hx0, Nat.zero_mul, Nat.zero_add]
              _ = v := hrecon v hv
          rw [hL1, hR1]
        exact mod_cancel_add ha_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadd
      rw [hv_eq]
      exact hxy_of_phi (d - 1) ((yOf v + L - c) % L) (by omega) (Nat.mod_lt _ (by omega))
    · intro hxpos
      have hv_eq : (v + n - a) % n = ((xOf v - 1) * a + yOf v * b) % n := by
        have hadd : ((v + n - a) % n + a) % n = (((xOf v - 1) * a + yOf v * b) % n + a) % n := by
          have hL1 : ((v + n - a) % n + a) % n = v := by
            rw [Nat.add_mod ((v + n - a) % n), Nat.mod_mod, ← Nat.add_mod]
            have : v + n - a + a = v + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
          have hR1 : (((xOf v - 1) * a + yOf v * b) % n + a) % n = v := by
            rw [Nat.add_mod (((xOf v - 1) * a + yOf v * b) % n), Nat.mod_mod, ← Nat.add_mod]
            have hxa : (xOf v - 1) * a + a = xOf v * a := by
              calc (xOf v - 1) * a + a = (xOf v - 1) * a + 1 * a := by simp
                _ = (xOf v - 1 + 1) * a := (Nat.add_mul _ _ _).symm
                _ = xOf v * a := by congr 1; omega
            have hrearr : (xOf v - 1) * a + yOf v * b + a = xOf v * a + yOf v * b := by omega
            rw [hrearr, hrecon v hv]
          rw [hL1, hR1]
        exact mod_cancel_add ha_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadd
      rw [hv_eq]
      have hxv : xOf v < d := hx
      exact hxy_of_phi (xOf v - 1) (yOf v) (by omega) hy
  -- Define the 3-ecd colouring on C_n(a, b) via torusH / torusV
  let colA : Nat → Nat := fun u => torusH d L (xOf u) (yOf u)
  let colB : Nat → Nat := fun u => torusV d L c (xOf u) (yOf u)
  refine ⟨colA, colB, ⟨?_, ?_⟩, 2, by omega, ?_⟩
  · intro u _
    constructor
    · unfold colA torusH; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
    · unfold colB torusV; dsimp only; split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
  · intro v hv cl hcl
    have hx : xOf v < d := Nat.mod_lt (v * invA_d) (by omega : 0 < d)
    have hy : yOf v < L := Nat.mod_lt (((v + n - (xOf v * a) % n) % n) / d * invB_L) (by omega : 0 < L)
    have hloc := torus_local_ok (d := d) (L := L) (c := c) hd3' hd_odd hL5' hL_odd hc_lt hx hy hcl
    have hsb := hstep_b v hv
    have hsa := hstep_a v hv
    unfold inc4
    dsimp only [colA, colB]
    rw [hsb.1, hsb.2]
    by_cases hx0 : xOf v = 0
    · have h0 := hsa.1 hx0
      rw [h0.1, h0.2]
      simp only [hx0, beq_self_eq_true, ↓reduceIte] at hloc
      rw [hx0]; exact hloc
    · have hp := hsa.2 (by omega)
      rw [hp.1, hp.2]
      have hx0b : (xOf v == 0) = false := beq_false_of_ne hx0
      simp only [hx0b, Bool.false_eq_true, ↓reduceIte] at hloc
      exact hloc
  · -- Support of class 2 is covered by 8 explicit vertices
    unfold SupportCount4
    let phi := fun x y => (x * a + y * b) % n
    let S : List Nat := [
      phi (d - 2) (L - 3), phi (d - 2) (L - 2),
      phi (d - 1) (L - 3), phi (d - 1) (L - 2), phi (d - 1) (L - 1),
      phi 0 ((L - 3 + c) % L), phi 0 ((L - 2 + c) % L), phi 0 ((L - 1 + c) % L)
    ]
    have hcov : ∀ v, v < n → inSupport4 n a b colA colB 2 v = true → v ∈ S := by
      intro v hv hsupp
      let x := xOf v
      let y := yOf v
      have hx : x < d := Nat.mod_lt _ (by omega)
      have hy : y < L := Nat.mod_lt _ (by omega)
      have hv_phi : v = phi x y := (hrecon v hv).symm
      have hsb := hstep_b v hv
      have hsa := hstep_a v hv
      -- Show that if (x, y) is not one of the 8 pairs, all 4 incident colours are < 4
      by_cases h8 :
          (x = d - 2 ∧ (y = L - 3 ∨ y = L - 2)) ∨
          (x = d - 1 ∧ (y = L - 3 ∨ y = L - 2 ∨ y = L - 1)) ∨
          (x = 0 ∧ (y = (L - 3 + c) % L ∨ y = (L - 2 + c) % L ∨ y = (L - 1 + c) % L))
      · rw [hv_phi]
        rcases h8 with ⟨hx1, hy1 | hy1⟩ | ⟨hx1, hy1 | hy1 | hy1⟩ | ⟨hx1, hy1 | hy1 | hy1⟩ <;> rw [hx1, hy1] <;> simp [S]
      · exfalso
        -- Check each of the 4 incident colours is < 4
        have hH_lt4 : ∀ x' y', x' < d → y' < L →
            ¬ (x' = d - 2 ∧ (y' = L - 3 ∨ y' = L - 2)) →
            ¬ (x' = d - 1 ∧ (y' = L - 3 ∨ y' = L - 1)) →
            torusH d L x' y' < 4 := by
          intro x' y' _ _ h1 h2
          unfold torusH
          split
          · omega
          · split
            · split <;> (try split) <;> (try split) <;> omega
            · split
              · next heq =>
                have hx' : x' = d - 2 := eq_of_beq heq
                split
                · omega
                · split
                  · next h32 =>
                    simp only [Bool.or_eq_true, beq_iff_eq] at h32
                    exact absurd ⟨hx', h32⟩ h1
                  · split <;> omega
              · next hne =>
                have hne_d2 : x' ≠ d - 2 := fun h => hne (by simp [h])
                have hx' : x' = d - 1 := by omega
                split
                · next heq => exact absurd ⟨hx', Or.inl (eq_of_beq heq)⟩ h2
                · split
                  · omega
                  · split
                    · next heq => exact absurd ⟨hx', Or.inr (eq_of_beq heq)⟩ h2
                    · omega
        have hV_lt4 : ∀ x' y', x' < d → y' < L →
            ¬ (x' = 0 ∧ ((y' + L - c) % L = L - 3 ∨ (y' + L - c) % L = L - 2)) →
            ¬ (x' = d - 2 ∧ y' = L - 3) →
            ¬ (x' = d - 1 ∧ y' = L - 2) →
            torusV d L c x' y' < 4 := by
          intro x' y' _ _ h1 h2 h3
          unfold torusV
          split
          · next heq =>
            have hx' : x' = 0 := eq_of_beq heq
            dsimp only
            split
            · next hr3 => exact absurd ⟨hx', Or.inl (eq_of_beq hr3)⟩ h1
            · split
              · next hr2 => exact absurd ⟨hx', Or.inr (eq_of_beq hr2)⟩ h1
              · split <;> (try split) <;> omega
          · split
            · split <;> (try split) <;> omega
            · split
              · next heq =>
                have hx' : x' = d - 2 := eq_of_beq heq
                split
                · next hy3 => exact absurd ⟨hx', eq_of_beq hy3⟩ h2
                · split <;> (try split) <;> omega
              · next hne =>
                have hne_d2 : x' ≠ d - 2 := fun h => hne (by simp [h])
                have hx' : x' = d - 1 := by omega
                split
                · next hy2 => exact absurd ⟨hx', eq_of_beq hy2⟩ h3
                · split <;> omega
        -- Helper: (y + L - c) % L = k ↔ y = (k + c) % L
        have hrc_iff : ∀ k, k < L → ((y + L - c) % L = k ↔ y = (k + c) % L) := by
          intro k hk
          constructor
          · intro h
            have h1 : ((y + L - c) % L + c) % L = y := by
              rw [Nat.add_mod ((y + L - c) % L), Nat.mod_mod, ← Nat.add_mod]
              have : y + L - c + c = y + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
            rw [h] at h1; exact h1.symm
          · intro h; rw [h]
            have h1 : (((k + c) % L + L - c) % L + c) % L = (k + c) % L := by
              rw [Nat.add_mod (((k + c) % L + L - c) % L), Nat.mod_mod, ← Nat.add_mod]
              have : (k + c) % L + L - c + c = (k + c) % L + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_mod]
            exact mod_cancel_add hc_lt (Nat.mod_lt _ (by omega)) hk h1
        have hrc_pred_iff : ∀ k, k < L → (((y + L - 1) % L + L - c) % L = k ↔ y = (k + 1 + c) % L) := by
          intro k hk
          have hstep : ((y + L - 1) % L + L - c) % L = k ↔ (y + L - 1) % L = (k + c) % L := by
            constructor
            · intro h
              have h1 : (((y + L - 1) % L + L - c) % L + c) % L = (y + L - 1) % L := by
                rw [Nat.add_mod (((y + L - 1) % L + L - c) % L), Nat.mod_mod, ← Nat.add_mod]
                have : (y + L - 1) % L + L - c + c = (y + L - 1) % L + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_mod]
              rw [h] at h1; exact h1.symm
            · intro h; rw [h]
              have h1 : (((k + c) % L + L - c) % L + c) % L = (k + c) % L := by
                rw [Nat.add_mod (((k + c) % L + L - c) % L), Nat.mod_mod, ← Nat.add_mod]
                have : (k + c) % L + L - c + c = (k + c) % L + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_mod]
              exact mod_cancel_add hc_lt (Nat.mod_lt _ (by omega)) hk h1
          rw [hstep]
          constructor
          · intro h
            have h1 : ((y + L - 1) % L + 1) % L = y := by
              rw [Nat.add_mod ((y + L - 1) % L), Nat.mod_mod, ← Nat.add_mod]
              have : y + L - 1 + 1 = y + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
            rw [h, Nat.add_mod ((k + c) % L), Nat.mod_mod, ← Nat.add_mod] at h1
            have : k + c + 1 = k + 1 + c := by omega
            rw [this] at h1; exact h1.symm
          · intro h; rw [h]
            have h1 : (((k + 1 + c) % L + L - 1) % L + 1) % L = ((k + c) % L + 1) % L := by
              rw [Nat.add_mod (((k + 1 + c) % L + L - 1) % L), Nat.mod_mod, ← Nat.add_mod]
              have : (k + 1 + c) % L + L - 1 + 1 = (k + 1 + c) % L + L := by omega
              rw [this, Nat.add_mod_right, Nat.mod_mod]
              rw [Nat.add_mod ((k + c) % L), Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            exact mod_cancel_add (by omega : 1 < L) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
        have hc1 : colA v < 4 := hH_lt4 x y hx hy (by intro ⟨h1, h2⟩; exact h8 (Or.inl ⟨h1, h2⟩))
          (by intro ⟨h1, h2⟩; exact h8 (Or.inr (Or.inl ⟨h1, by rcases h2 with h | h <;> simp [h]⟩)))
        have hc2 : colA ((v + n - a) % n) < 4 := by
          dsimp only [colA]
          by_cases hx0 : x = 0
          · have h0 := hsa.1 hx0
            rw [h0.1, h0.2]
            apply hH_lt4 (d - 1) ((y + L - c) % L) (by omega) (Nat.mod_lt _ (by omega))
            · omega
            · rintro ⟨_, h31⟩
              rcases h31 with h3 | h1
              · exact h8 (Or.inr (Or.inr ⟨hx0, Or.inl ((hrc_iff (L - 3) (by omega)).mp h3)⟩))
              · exact h8 (Or.inr (Or.inr ⟨hx0, Or.inr (Or.inr ((hrc_iff (L - 1) (by omega)).mp h1))⟩))
          · have hp := hsa.2 (by omega)
            rw [hp.1, hp.2]
            apply hH_lt4 (x - 1) y (by omega) hy
            · rintro ⟨h1, h2⟩; exact h8 (Or.inr (Or.inl ⟨by omega, by rcases h2 with h | h <;> simp [h]⟩))
            · omega
        have hc3 : colB v < 4 := hV_lt4 x y hx hy
          (by rintro ⟨hx0, h32⟩
              rcases h32 with h3 | h2
              · exact h8 (Or.inr (Or.inr ⟨hx0, Or.inl ((hrc_iff (L - 3) (by omega)).mp h3)⟩))
              · exact h8 (Or.inr (Or.inr ⟨hx0, Or.inr (Or.inl ((hrc_iff (L - 2) (by omega)).mp h2))⟩)))
          (by rintro ⟨h1, h2⟩; exact h8 (Or.inl ⟨h1, Or.inl h2⟩))
          (by rintro ⟨h1, h2⟩; exact h8 (Or.inr (Or.inl ⟨h1, Or.inr (Or.inl h2)⟩)))
        have hc4 : colB ((v + n - b) % n) < 4 := by
          dsimp only [colB]; rw [hsb.1, hsb.2]
          apply hV_lt4 x ((y + L - 1) % L) hx (Nat.mod_lt _ (by omega))
          · rintro ⟨hx0, h32⟩
            rcases h32 with h3 | h2
            · have hy2 := (hrc_pred_iff (L - 3) (by omega)).mp h3
              have : L - 3 + 1 + c = L - 2 + c := by omega
              rw [this] at hy2
              exact h8 (Or.inr (Or.inr ⟨hx0, Or.inr (Or.inl hy2)⟩))
            · have hy1 := (hrc_pred_iff (L - 2) (by omega)).mp h2
              have : L - 2 + 1 + c = L - 1 + c := by omega
              rw [this] at hy1
              exact h8 (Or.inr (Or.inr ⟨hx0, Or.inr (Or.inr hy1)⟩))
          · rintro ⟨hx1, hy3⟩
            have hy_eq : y = L - 2 := by
              have : ((y + L - 1) % L + 1) % L = y := by
                rw [Nat.add_mod ((y + L - 1) % L), Nat.mod_mod, ← Nat.add_mod]
                have : y + L - 1 + 1 = y + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
              rw [hy3] at this
              have : (L - 3 + 1) % L = L - 2 := by
                have h1 : L - 3 + 1 = L - 2 := by omega
                rw [h1, Nat.mod_eq_of_lt (by omega)]
              omega
            exact h8 (Or.inl ⟨hx1, Or.inr hy_eq⟩)
          · rintro ⟨hx2, hy2⟩
            have hy_eq : y = L - 1 := by
              have : ((y + L - 1) % L + 1) % L = y := by
                rw [Nat.add_mod ((y + L - 1) % L), Nat.mod_mod, ← Nat.add_mod]
                have : y + L - 1 + 1 = y + L := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
              rw [hy2] at this
              have : (L - 2 + 1) % L = L - 1 := by
                have h1 : L - 2 + 1 = L - 1 := by omega
                rw [h1, Nat.mod_eq_of_lt (by omega)]
              omega
            exact h8 (Or.inr (Or.inl ⟨hx2, Or.inr (Or.inr hy_eq)⟩))
        unfold inSupport4 inc4 at hsupp
        simp only [countVal] at hsupp
        have hne4 : ∀ z, z < 4 → (z == 4) = false := fun z hz => beq_false_of_ne (by omega)
        have hne5 : ∀ z, z < 4 → (z == 5) = false := fun z hz => beq_false_of_ne (by omega)
        simp only [hne4 _ hc1, hne4 _ hc2, hne4 _ hc3, hne4 _ hc4,
                   hne5 _ hc1, hne5 _ hc2, hne5 _ hc3, hne5 _ hc4] at hsupp
        simp at hsupp
    exact sumRange_indicator_le_card n _ S hcov


/-! ### Complete Non-Coprime Case (`gcd(n, a) > 1 ∨ gcd(n, b) > 1`) -/


private theorem noncoprime_gb_gt1 {n a b : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1)
    (ha_pos : 0 < a) (ha_lt : a < n) (hb_pos : 0 < b) (hb_lt : b < n)
    (hb_half : 2 * b < n)
    (hgcd_ab : Nat.gcd n (Nat.gcd a b) = 1)
    (hgb_gt1 : Nat.gcd n b > 1) :
    HasKEcd4 n a b 3 := by
  let d := Nat.gcd n b
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_left n b
  have hd_dvd_b : d ∣ b := Nat.gcd_dvd_right n b
  have hd_odd : d % 2 = 1 := by
    rcases hd_dvd_n with ⟨k, hk⟩
    by_cases hev : d % 2 = 0
    · have : (d * k) % 2 = 0 := by rw [Nat.mul_mod, hev]; simp
      omega
    · omega
  have hd_ge3 : d ≥ 3 := by omega
  let L := n / d
  have hn_eq : d * L = n := Nat.mul_div_cancel' hd_dvd_n
  have hL_odd : L % 2 = 1 := by
    by_cases hev : L % 2 = 0
    · have : (d * L) % 2 = 0 := by rw [Nat.mul_mod, hev]; simp
      omega
    · omega
  have hd_le_b : d ≤ b := Nat.le_of_dvd hb_pos hd_dvd_b
  have hL_ge3 : L ≥ 3 := by
    have : d * 2 < d * L := by omega
    have : 2 < L := Nat.lt_of_mul_lt_mul_left this
    omega
  by_cases hL5 : L ≥ 5
  · exact hasSmallSupport3Ecd4_implies_has3Ecd
      (noncoprime_Lge5_small_3ecd hn hodd ha_pos ha_lt hb_pos hb_lt hgcd_ab hd_ge3 hL5)
  · -- L = 3, so n = 3 * d
    have hL3 : L = 3 := by omega
    have hn3d : n = 3 * d := by rw [← hn_eq, hL3, Nat.mul_comm]
    -- Check whether 3 ∣ a
    by_cases h3a : 3 ∣ a
    · -- Case 2b: 3 ∣ a and gcd(d, a) = 1 => gcd(n, a) = 3, d ≥ 5, so swap a ↔ b gives L' = d ≥ 5!
      have hgcd_da : Nat.gcd d a = 1 := by
        have hdiv : ∀ g, g ∣ d → g ∣ a → g ∣ 1 := by
          intro g hgd hga
          have hgn : g ∣ n := Nat.dvd_trans hgd hd_dvd_n
          have hgb : g ∣ b := Nat.dvd_trans hgd hd_dvd_b
          have hgnab : g ∣ Nat.gcd n (Nat.gcd a b) := Nat.dvd_gcd hgn (Nat.dvd_gcd hga hgb)
          rw [hgcd_ab] at hgnab; exact hgnab
        exact Nat.dvd_one.mp (hdiv (Nat.gcd d a) (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_right d a))
      have hd_ne3 : d ≠ 3 := by
        intro hd3
        have h3d : 3 ∣ d := by rw [hd3]; exact Nat.dvd_refl 3
        have h3g : 3 ∣ Nat.gcd d a := Nat.dvd_gcd h3d h3a
        rw [hgcd_da] at h3g
        have : 3 ≤ 1 := Nat.le_of_dvd (by omega) h3g
        omega
      have hd_ge5 : d ≥ 5 := by omega
      have hga_eq3 : Nat.gcd n a = 3 := by
        have h3n : 3 ∣ n := by rw [hn3d]; exact Nat.dvd_mul_right 3 d
        have h3ga : 3 ∣ Nat.gcd n a := Nat.dvd_gcd h3n h3a
        have hga_dvd3 : Nat.gcd n a ∣ 3 := by
          let g := Nat.gcd n a
          have hgn : g ∣ 3 * d := by rw [← hn3d]; exact Nat.gcd_dvd_left n a
          have hga : g ∣ a := Nat.gcd_dvd_right n a
          have hgcd_gd : Nat.gcd g d = 1 := by
            have h1 : Nat.gcd g d ∣ Nat.gcd d a :=
              Nat.dvd_gcd (Nat.gcd_dvd_right g d) (Nat.dvd_trans (Nat.gcd_dvd_left g d) hga)
            rw [hgcd_da] at h1; exact Nat.dvd_one.mp h1
          -- Since gcd(g, d) = 1 and g ∣ 3 * d, g ∣ 3!
          have hcop : Nat.Coprime g d := hgcd_gd
          exact hcop.dvd_of_dvd_mul_right hgn
        exact Nat.dvd_antisymm hga_dvd3 h3ga
      have hgcd_ba : Nat.gcd n (Nat.gcd b a) = 1 := by rw [Nat.gcd_comm b a]; exact hgcd_ab
      have hsub := noncoprime_Lge5_small_3ecd hn hodd hb_pos hb_lt ha_pos ha_lt hgcd_ba
        (by rw [hga_eq3]; omega) (by rw [hga_eq3, hn3d, Nat.mul_div_cancel_left _ (by omega)]; exact hd_ge5)
      exact hasSmallSupport3Ecd4_implies_has3Ecd (swap_steps_small hsub)
    · -- Case 2c: 3 ∤ a and gcd(d, a) = 1 => gcd(n, a) = 1!
      have hgcd_da : Nat.gcd d a = 1 := by
        have hdiv : ∀ g, g ∣ d → g ∣ a → g ∣ 1 := by
          intro g hgd hga
          have hgn : g ∣ n := Nat.dvd_trans hgd hd_dvd_n
          have hgb : g ∣ b := Nat.dvd_trans hgd hd_dvd_b
          have hgnab : g ∣ Nat.gcd n (Nat.gcd a b) := Nat.dvd_gcd hgn (Nat.dvd_gcd hga hgb)
          rw [hgcd_ab] at hgnab; exact hgnab
        exact Nat.dvd_one.mp (hdiv (Nat.gcd d a) (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_right d a))
      have hgcd_3a : Nat.gcd 3 a = 1 := by
        have hle : Nat.gcd 3 a ≤ 3 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left 3 a)
        have hd3 : Nat.gcd 3 a ∣ 3 := Nat.gcd_dvd_left 3 a
        have hda : Nat.gcd 3 a ∣ a := Nat.gcd_dvd_right 3 a
        by_cases h1 : Nat.gcd 3 a = 3
        · rw [h1] at hda; exact absurd hda h3a
        · by_cases h2 : Nat.gcd 3 a = 2
          · rw [h2] at hd3; omega
          · have hpos : Nat.gcd 3 a > 0 := Nat.gcd_pos_of_pos_left a (by omega)
            omega
      have hgcd_na : Nat.gcd n a = 1 := by
        rw [hn3d]
        have hcop3 : Nat.Coprime 3 a := hgcd_3a
        have hcopd : Nat.Coprime d a := hgcd_da
        exact hcop3.mul_left hcopd
      obtain ⟨invA, _, _, ha_inv⟩ := exists_modInv (by omega : n ≥ 2) hgcd_na
      have hinvA_a : (invA * a) % n = 1 := by rw [Nat.mul_comm]; exact ha_inv
      let s := (invA * b) % n
      have hs_lt : s < n := Nat.mod_lt _ (by omega)
      have hs_dvd : d ∣ s := by
        rw [Nat.dvd_mod_iff hd_dvd_n]
        exact Nat.dvd_trans hd_dvd_b (Nat.dvd_mul_left b invA)
      have hs_ne0 : s ≠ 0 := by
        intro hs0
        have hmul : (a * s) % n = b := by
          calc (a * ((invA * b) % n)) % n
              = (a * (invA * b)) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = ((a * invA) * b) % n := by rw [Nat.mul_assoc]
            _ = (((a * invA) % n) * (b % n)) % n := Nat.mul_mod _ _ _
            _ = b := by rw [ha_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hb_lt]
        rw [hs0, Nat.mul_zero, Nat.zero_mod] at hmul; omega
      -- Since d ∣ s, 0 < s < 3*d, s ∈ {d, 2*d}
      rcases hs_dvd with ⟨k, hk⟩
      have hk12 : k = 1 ∨ k = 2 := by
        by_cases hk0 : k = 0
        · rw [hk0, Nat.mul_zero] at hk; exact absurd hk hs_ne0
        · by_cases hk3 : k ≥ 3
          · have : d * 3 ≤ d * k := Nat.mul_le_mul_left d hk3
            omega
          · omega
      obtain ⟨col1, colD, hcol3d⟩ := c3d_1_d_has_3ecd hd_ge3 hd_odd
      rw [← hn3d] at hcol3d
      rcases hk12 with rfl | rfl
      · have hs_eq : s = d := by omega
        exact ⟨_, _, pullback_mul (m := invA) (by omega) ha_lt hb_lt (by omega) (by omega)
          hinvA_a hs_eq hcol3d⟩
      · have hs_eq : s = 2 * d := by omega
        exact ⟨_, _, pullback_mul_neg_b (m := invA) (by omega) ha_lt hb_lt (by omega) (by omega)
          hinvA_a (by
            calc (invA * b + d) % n
                = ((invA * b) % n + d % n) % n := Nat.add_mod _ _ _
              _ = (2 * d + d) % n := by rw [show (invA * b) % n = s from rfl, hs_eq, Nat.mod_eq_of_lt (by omega : d < n)]
              _ = n % n := by congr 1; omega
              _ = 0 := Nat.mod_self n) hcol3d⟩


/-- Complete non-coprime theorem: every connected simple 4-regular circulant C_n(a, b)
    of odd order n ≥ 7 with gcd(n, a) > 1 ∨ gcd(n, b) > 1 admits a 3-ecd colouring. -/
theorem noncoprime_4reg_has_3ecd {n a b : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1)
    (ha_pos : 0 < a) (hab : a < b) (hb_hi : 2 * b < n)
    (hgcd_ab : Nat.gcd n (Nat.gcd a b) = 1)
    (hnoncop : Nat.gcd n a > 1 ∨ Nat.gcd n b > 1) :
    HasKEcd4 n a b 3 := by
  rcases hnoncop with hga | hgb
  · have hgcd_ba : Nat.gcd n (Nat.gcd b a) = 1 := by rw [Nat.gcd_comm b a]; exact hgcd_ab
    obtain ⟨colB, colA, hcol⟩ := noncoprime_gb_gt1 hn hodd (by omega) (by omega) ha_pos (by omega)
      (by omega) hgcd_ba hga
    exact ⟨colA, colB, swap_steps hcol⟩
  · exact noncoprime_gb_gt1 hn hodd ha_pos (by omega) (by omega) (by omega) hb_hi hgcd_ab hgb


end CirculantECD
