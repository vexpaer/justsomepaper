/-
  CirculantECD/TwoFourCycles.lean


  The Two-4-Cycle (`two_Q`) construction and complete proof of the coprime case
  (Cases 1a, 1b, 1c, 1d) for connected simple 4-regular circulants C_n(a, b)
  with odd n ≥ 7, gcd(n, a) = gcd(n, b) = 1:
    - Generic `twoQ_generic` lemma with support ≤ 8
    - Regime A (`two_Q_regimeA`): 2 ≤ x ≤ b - 2 and ((x + 1) * t) % n % 2 = (b + x) % 2
    - Regime B (`two_Q_regimeB`): n = b * r + 1 with b ≥ 4, r ≥ 6 even, x = 3 * b
    - Complete coprime theorem (`coprime_1b_small_3ecd`, `coprime_4reg_small_3ecd`)
-/
import CirculantECD.Basic
import CirculantECD.CoprimeStrip


namespace CirculantECD


/-! ### Generic Two-4-Cycle colouring and verification -/


def twoQ_col1 (s1 s2 s3 cP0 cP1 cP2 cP3 u : Nat) : Nat :=
  if u == 0 || u == s1 || u == s2 || u == s3 then 4
  else if u < s1 then 2 * ((cP0 + (u - 1)) % 2)
  else if u < s2 then 2 * ((cP1 + (u - s1 - 1)) % 2)
  else if u < s3 then 2 * ((cP2 + (u - s2 - 1)) % 2)
  else 2 * ((cP3 + (u - s3 - 1)) % 2)


def twoQ_colB (n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 u : Nat) : Nat :=
  let p := (u * t) % n
  if p == 0 || p == p1 || p == p2 || p == p3 then 5
  else if p < p1 then 2 * ((cQ0 + (p - 1)) % 2) + 1
  else if p < p2 then 2 * ((cQ1 + (p - p1 - 1)) % 2) + 1
  else if p < p3 then 2 * ((cQ2 + (p - p2 - 1)) % 2) + 1
  else 2 * ((cQ3 + (p - p3 - 1)) % 2) + 1


theorem twoQ_col1_lt4 {s1 s2 s3 cP0 cP1 cP2 cP3 u : Nat}
    (h0 : u ≠ 0) (h1 : u ≠ s1) (h2 : u ≠ s2) (h3 : u ≠ s3) :
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 u < 4 := by
  unfold twoQ_col1
  have hne : (u == 0 || u == s1 || u == s2 || u == s3) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · omega
  · split
    · omega
    · split <;> omega


theorem twoQ_colB_lt4 {n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 u : Nat}
    (h0 : (u * t) % n ≠ 0) (h1 : (u * t) % n ≠ p1)
    (h2 : (u * t) % n ≠ p2) (h3 : (u * t) % n ≠ p3) :
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 u < 4 := by
  unfold twoQ_colB; dsimp only
  have hne : ((u * t) % n == 0 || (u * t) % n == p1 || (u * t) % n == p2 || (u * t) % n == p3) = false := by
    simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · omega
  · split
    · omega
    · split <;> omega


/-- Generic Two-4-Cycle theorem: once the 8 endpoint vertices are checked,
    all remaining vertices satisfy Proposition 2 automatically and class-2 support is ≤ 8. -/
theorem twoQ_generic {n b t s1 s2 s3 p1 p2 p3 cP0 cP1 cP2 cP3 cQ0 cQ1 cQ2 cQ3 : Nat}
    (hn : n ≥ 7) (hb : b < n) (hbt : (b * t) % n = 1)
    (hs1 : 2 ≤ s1) (hs2 : s1 + 2 ≤ s2) (hs3 : s2 + 2 ≤ s3) (hsn : s3 + 2 ≤ n)
    (hp1 : 2 ≤ p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 + 2 ≤ p3) (_hpn : p3 + 2 ≤ n)
    (hset : ∀ v, v < n →
      ((v = 0 ∨ v = 1 ∨ v = s1 ∨ v = s1 + 1 ∨ v = s2 ∨ v = s2 + 1 ∨ v = s3 ∨ v = s3 + 1) ↔
      ((v * t) % n = 0 ∨ (v * t) % n = 1 ∨ (v * t) % n = p1 ∨ (v * t) % n = p1 + 1 ∨
       (v * t) % n = p2 ∨ (v * t) % n = p2 + 1 ∨ (v * t) % n = p3 ∨ (v * t) % n = p3 + 1)))
    (hend : ∀ v, (v = 0 ∨ v = 1 ∨ v = s1 ∨ v = s1 + 1 ∨ v = s2 ∨ v = s2 + 1 ∨ v = s3 ∨ v = s3 + 1) →
      ∀ cl, cl < 3 →
      ClassOkAt (inc4 n 1 b
        (twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3)
        (twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3) v) cl) :
    HasSmallSupport3Ecd4 n 1 b 8 := by
  let col1 := twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3
  let colB := twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3
  refine ⟨col1, colB, ⟨?_, ?_⟩, 2, by omega, ?_⟩
  · intro u _
    constructor
    · unfold col1 twoQ_col1; split <;> (try split) <;> (try split) <;> (try split) <;> omega
    · unfold colB twoQ_colB; dsimp only; split <;> (try split) <;> (try split) <;> (try split) <;> omega
  · intro v hv cl hcl
    by_cases hsp : v = 0 ∨ v = 1 ∨ v = s1 ∨ v = s1 + 1 ∨ v = s2 ∨ v = s2 + 1 ∨ v = s3 ∨ v = s3 + 1
    · exact hend v hsp cl hcl
    · have hspP : ¬ ((v * t) % n = 0 ∨ (v * t) % n = 1 ∨ (v * t) % n = p1 ∨ (v * t) % n = p1 + 1 ∨
                     (v * t) % n = p2 ∨ (v * t) % n = p2 + 1 ∨ (v * t) % n = p3 ∨ (v * t) % n = p3 + 1) :=
        fun h => hsp ((hset v hv).mpr h)
      have hpred1 : (v + n - 1) % n = v - 1 := by
        have : v + n - 1 = (v - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      let p := (v * t) % n
      have hp_lt : p < n := Nat.mod_lt _ (by omega)
      have hpredB : ((v + n - b) % n * t) % n = p - 1 := by
        rw [stepB_pred_coord (by omega) hb hbt]
        have : p + n - 1 = (p - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      unfold inc4
      rw [hpred1]
      apply classOkAt_0213 _ _ _ _ _ _ cl hcl
      · unfold col1 twoQ_col1
        have h1 : (v == 0 || v == s1 || v == s2 || v == s3) = false := by simp; omega
        have h2 : (v - 1 == 0 || v - 1 == s1 || v - 1 == s2 || v - 1 == s3) = false := by simp; omega
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        by_cases ha : v < s1
        · have ha' : v - 1 < s1 := by omega
          simp only [ha, ha', ↓reduceIte]; omega
        · by_cases hb1 : v < s2
          · have ha' : ¬ (v - 1 < s1) := by omega
            have hb1' : v - 1 < s2 := by omega
            simp only [ha, ha', hb1, hb1', ↓reduceIte]; omega
          · by_cases hc : v < s3
            · have ha' : ¬ (v - 1 < s1) := by omega
              have hb1' : ¬ (v - 1 < s2) := by omega
              have hc' : v - 1 < s3 := by omega
              simp only [ha, ha', hb1, hb1', hc, hc', ↓reduceIte]; omega
            · have ha' : ¬ (v - 1 < s1) := by omega
              have hb1' : ¬ (v - 1 < s2) := by omega
              have hc' : ¬ (v - 1 < s3) := by omega
              simp only [ha, ha', hb1, hb1', hc, hc', ↓reduceIte]; omega
      · unfold colB twoQ_colB; dsimp only; rw [hpredB]
        have h1 : (p == 0 || p == p1 || p == p2 || p == p3) = false := by simp; omega
        have h2 : (p - 1 == 0 || p - 1 == p1 || p - 1 == p2 || p - 1 == p3) = false := by simp; omega
        change (if (p == 0 || p == p1 || p == p2 || p == p3) = true then 5
          else if p < p1 then 2 * ((cQ0 + (p - 1)) % 2) + 1
          else if p < p2 then 2 * ((cQ1 + (p - p1 - 1)) % 2) + 1
          else if p < p3 then 2 * ((cQ2 + (p - p2 - 1)) % 2) + 1
          else 2 * ((cQ3 + (p - p3 - 1)) % 2) + 1) = 1 ∧
          (if (p - 1 == 0 || p - 1 == p1 || p - 1 == p2 || p - 1 == p3) = true then 5
          else if p - 1 < p1 then 2 * ((cQ0 + (p - 1 - 1)) % 2) + 1
          else if p - 1 < p2 then 2 * ((cQ1 + (p - 1 - p1 - 1)) % 2) + 1
          else if p - 1 < p3 then 2 * ((cQ2 + (p - 1 - p2 - 1)) % 2) + 1
          else 2 * ((cQ3 + (p - 1 - p3 - 1)) % 2) + 1) = 3 ∨
          (if (p == 0 || p == p1 || p == p2 || p == p3) = true then 5
          else if p < p1 then 2 * ((cQ0 + (p - 1)) % 2) + 1
          else if p < p2 then 2 * ((cQ1 + (p - p1 - 1)) % 2) + 1
          else if p < p3 then 2 * ((cQ2 + (p - p2 - 1)) % 2) + 1
          else 2 * ((cQ3 + (p - p3 - 1)) % 2) + 1) = 3 ∧
          (if (p - 1 == 0 || p - 1 == p1 || p - 1 == p2 || p - 1 == p3) = true then 5
          else if p - 1 < p1 then 2 * ((cQ0 + (p - 1 - 1)) % 2) + 1
          else if p - 1 < p2 then 2 * ((cQ1 + (p - 1 - p1 - 1)) % 2) + 1
          else if p - 1 < p3 then 2 * ((cQ2 + (p - 1 - p2 - 1)) % 2) + 1
          else 2 * ((cQ3 + (p - 1 - p3 - 1)) % 2) + 1) = 1
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        by_cases ha : p < p1
        · have ha' : p - 1 < p1 := by omega
          simp only [ha, ha', ↓reduceIte]; omega
        · by_cases hb1 : p < p2
          · have ha' : ¬ (p - 1 < p1) := by omega
            have hb1' : p - 1 < p2 := by omega
            simp only [ha, ha', hb1, hb1', ↓reduceIte]; omega
          · by_cases hc : p < p3
            · have ha' : ¬ (p - 1 < p1) := by omega
              have hb1' : ¬ (p - 1 < p2) := by omega
              have hc' : p - 1 < p3 := by omega
              simp only [ha, ha', hb1, hb1', hc, hc', ↓reduceIte]; omega
            · have ha' : ¬ (p - 1 < p1) := by omega
              have hb1' : ¬ (p - 1 < p2) := by omega
              have hc' : ¬ (p - 1 < p3) := by omega
              simp only [ha, ha', hb1, hb1', hc, hc', ↓reduceIte]; omega
  · unfold SupportCount4
    have hcov : ∀ v, v < n → inSupport4 n 1 b col1 colB 2 v = true →
        v ∈ [0, 1, s1, s1 + 1, s2, s2 + 1, s3, s3 + 1] := by
      intro v hv hsupp
      by_cases hsp : v = 0 ∨ v = 1 ∨ v = s1 ∨ v = s1 + 1 ∨ v = s2 ∨ v = s2 + 1 ∨ v = s3 ∨ v = s3 + 1
      · rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · exfalso
        have hspP : ¬ ((v * t) % n = 0 ∨ (v * t) % n = 1 ∨ (v * t) % n = p1 ∨ (v * t) % n = p1 + 1 ∨
                       (v * t) % n = p2 ∨ (v * t) % n = p2 + 1 ∨ (v * t) % n = p3 ∨ (v * t) % n = p3 + 1) :=
          fun h => hsp ((hset v hv).mpr h)
        have hpred1 : (v + n - 1) % n = v - 1 := by
          have : v + n - 1 = (v - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        let p := (v * t) % n
        have hp_lt : p < n := Nat.mod_lt _ (by omega)
        have hpredB : ((v + n - b) % n * t) % n = p - 1 := by
          rw [stepB_pred_coord (by omega) hb hbt]
          have : p + n - 1 = (p - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hc1 : col1 v < 4 := twoQ_col1_lt4 (by omega) (by omega) (by omega) (by omega)
        have hc2 : col1 ((v + n - 1) % n) < 4 := by
          rw [hpred1]; exact twoQ_col1_lt4 (by omega) (by omega) (by omega) (by omega)
        have hc3 : colB v < 4 := twoQ_colB_lt4 (by omega) (by omega) (by omega) (by omega)
        have hc4 : colB ((v + n - b) % n) < 4 :=
          twoQ_colB_lt4 (by rw [hpredB]; omega) (by rw [hpredB]; omega)
            (by rw [hpredB]; omega) (by rw [hpredB]; omega)
        unfold inSupport4 inc4 at hsupp
        simp only [countVal] at hsupp
        have hne4 : ∀ x, x < 4 → (x == 4) = false := fun x hx => beq_false_of_ne (by omega)
        have hne5 : ∀ x, x < 4 → (x == 5) = false := fun x hx => beq_false_of_ne (by omega)
        simp only [hne4 _ hc1, hne4 _ hc2, hne4 _ hc3, hne4 _ hc4,
                   hne5 _ hc1, hne5 _ hc2, hne5 _ hc3, hne5 _ hc4] at hsupp
        simp at hsupp
    exact sumRange_indicator_le_card n _ [0, 1, s1, s1 + 1, s2, s2 + 1, s3, s3 + 1] hcov


/-! ### Concise endpoint-matching lemmas -/


private theorem classOk_4_2a_5_2c1 {a c cl : Nat} (h : a % 2 = c % 2) (hcl : cl < 3) :
    ClassOkAt [4, 2 * (a % 2), 5, 2 * (c % 2) + 1] cl := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rw [ha] at h ⊢ <;> rw [← h]
  · exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
  · exact classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl


private theorem classOk_4_2a_2c1_5 {a c cl : Nat} (h : a % 2 = c % 2) (hcl : cl < 3) :
    ClassOkAt [4, 2 * (a % 2), 2 * (c % 2) + 1, 5] cl := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rw [ha] at h ⊢ <;> rw [← h]
  · exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
  · exact classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl


private theorem classOk_2a_4_5_2c1 {a c cl : Nat} (h : a % 2 = c % 2) (hcl : cl < 3) :
    ClassOkAt [2 * (a % 2), 4, 5, 2 * (c % 2) + 1] cl := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rw [ha] at h ⊢ <;> rw [← h]
  · exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
  · exact classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl


private theorem classOk_2a_4_2c1_5 {a c cl : Nat} (h : a % 2 = c % 2) (hcl : cl < 3) :
    ClassOkAt [2 * (a % 2), 4, 2 * (c % 2) + 1, 5] cl := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rw [ha] at h ⊢ <;> rw [← h]
  · exact classOkAt_list_dec _ _ _ _ cl (by right; decide) (by left; decide) (by right; decide) hcl
  · exact classOkAt_list_dec _ _ _ _ cl (by left; decide) (by right; decide) (by right; decide) hcl


/-- Helper: injectivity of `u ↦ (u * t) % n` on `{0, ..., n - 1}`. -/
private theorem mul_t_inj {n b t u v : Nat} (hbt : (b * t) % n = 1)
    (hu : u < n) (hv : v < n) (heq : (u * t) % n = (v * t) % n) : u = v := by
  have hrec : ∀ w, w < n → (((w * t) % n) * b) % n = w := fun w hw => by
    calc ((w * t) % n * b) % n
        = (w * t * b) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (w * (b * t)) % n := by rw [Nat.mul_assoc, Nat.mul_comm t b]
      _ = ((w % n) * ((b * t) % n)) % n := Nat.mul_mod _ _ _
      _ = w := by rw [hbt, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hw]
  have h1 := hrec u hu
  have h2 := hrec v hv
  rw [heq] at h1
  exact h1.symm.trans h2


/-- Helper: `(u * t) % n` at `u + b` is `((u * t) % n + 1) % n`. -/
private theorem mul_t_add_b {n b t u : Nat} (hbt : (b * t) % n = 1) :
    ((u + b) * t) % n = ((u * t) % n + 1) % n := by
  rw [Nat.add_mul, Nat.add_mod, hbt]


/-- Helper: `(u * t) % n` at `u + 1` is `((u * t) % n + t) % n`. -/
private theorem mul_t_add_one {n t u : Nat} :
    ((u + 1) * t) % n = ((u * t) % n + t) % n := by
  calc ((u + 1) * t) % n = (u * t + t) % n := by rw [Nat.add_mul, Nat.one_mul]
    _ = ((u * t) % n + t % n) % n := Nat.add_mod _ _ _
    _ = ((u * t) % n + t) % n := by rw [Nat.add_mod ((u * t) % n) t, Nat.mod_mod]


/-! ### Step-1 evaluation helpers at the 8 endpoints of `(0, s1, s2, s3)` -/


private theorem twoQ_col1_inc_at_0 {n s1 s2 s3 cP0 cP1 cP2 cP3 : Nat}
    (hs1 : 2 ≤ s1) (hs2 : s1 + 2 ≤ s2) (hs3 : s2 + 2 ≤ s3) (hsn : s3 + 2 ≤ n) :
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 0 = 4 ∧
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 ((0 + n - 1) % n) = 2 * ((cP3 + (n - 1 - s3 - 1)) % 2) := by
  have hm : (0 + n - 1) % n = n - 1 := by
    have : 0 + n - 1 = n - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold twoQ_col1; simp, ?_⟩
  rw [hm]; unfold twoQ_col1
  have h1 : (n - 1 == 0 || n - 1 == s1 || n - 1 == s2 || n - 1 == s3) = false := by simp; omega
  have h2 : ¬ (n - 1 < s1) := by omega
  have h3 : ¬ (n - 1 < s2) := by omega
  have h4 : ¬ (n - 1 < s3) := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4]


private theorem twoQ_col1_inc_at_1 {n s1 s2 s3 cP0 cP1 cP2 cP3 : Nat}
    (hs1 : 2 ≤ s1) (hs2 : s1 + 2 ≤ s2) (hs3 : s2 + 2 ≤ s3) (_hsn : s3 + 2 ≤ n) :
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 1 = 2 * (cP0 % 2) ∧
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 ((1 + n - 1) % n) = 4 := by
  have hm : (1 + n - 1) % n = 0 := by
    have : 1 + n - 1 = n := by omega
    rw [this, Nat.mod_self]
  refine ⟨?_, by rw [hm]; unfold twoQ_col1; simp⟩
  unfold twoQ_col1
  have h1 : (1 == 0 || 1 == s1 || 1 == s2 || 1 == s3) = false := by simp; omega
  have h2 : 1 < s1 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, Nat.sub_self, Nat.add_zero]


private theorem twoQ_col1_inc_at_s1 {n s1 s2 s3 cP0 cP1 cP2 cP3 : Nat}
    (hs1 : 2 ≤ s1) (hs2 : s1 + 2 ≤ s2) (hs3 : s2 + 2 ≤ s3) (hsn : s3 + 2 ≤ n) :
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 s1 = 4 ∧
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 ((s1 + n - 1) % n) = 2 * ((cP0 + (s1 - 2)) % 2) := by
  have hm : (s1 + n - 1) % n = s1 - 1 := by
    have : s1 + n - 1 = (s1 - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold twoQ_col1; simp, ?_⟩
  rw [hm]; unfold twoQ_col1
  have h1 : (s1 - 1 == 0 || s1 - 1 == s1 || s1 - 1 == s2 || s1 - 1 == s3) = false := by simp; omega
  have h2 : s1 - 1 < s1 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
  have : s1 - 1 - 1 = s1 - 2 := by omega
  rw [this]


private theorem twoQ_col1_inc_at_s1p1 {n s1 s2 s3 cP0 cP1 cP2 cP3 : Nat}
    (hs1 : 2 ≤ s1) (hs2 : s1 + 2 ≤ s2) (hs3 : s2 + 2 ≤ s3) (hsn : s3 + 2 ≤ n) :
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 (s1 + 1) = 2 * (cP1 % 2) ∧
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 ((s1 + 1 + n - 1) % n) = 4 := by
  have hm : (s1 + 1 + n - 1) % n = s1 := by
    have : s1 + 1 + n - 1 = s1 + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by rw [hm]; unfold twoQ_col1; simp⟩
  unfold twoQ_col1
  have h1 : (s1 + 1 == 0 || s1 + 1 == s1 || s1 + 1 == s2 || s1 + 1 == s3) = false := by simp; omega
  have h2 : ¬ (s1 + 1 < s1) := by omega
  have h3 : s1 + 1 < s2 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3]
  have : s1 + 1 - s1 - 1 = 0 := by omega
  rw [this, Nat.add_zero]


private theorem twoQ_col1_inc_at_s2 {n s1 s2 s3 cP0 cP1 cP2 cP3 : Nat}
    (hs1 : 2 ≤ s1) (hs2 : s1 + 2 ≤ s2) (hs3 : s2 + 2 ≤ s3) (hsn : s3 + 2 ≤ n) :
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 s2 = 4 ∧
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 ((s2 + n - 1) % n) = 2 * ((cP1 + (s2 - 2 - s1)) % 2) := by
  have hm : (s2 + n - 1) % n = s2 - 1 := by
    have : s2 + n - 1 = (s2 - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold twoQ_col1; simp, ?_⟩
  rw [hm]; unfold twoQ_col1
  have h1 : (s2 - 1 == 0 || s2 - 1 == s1 || s2 - 1 == s2 || s2 - 1 == s3) = false := by simp; omega
  have h2 : ¬ (s2 - 1 < s1) := by omega
  have h3 : s2 - 1 < s2 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3]
  have : s2 - 1 - s1 - 1 = s2 - 2 - s1 := by omega
  rw [this]


private theorem twoQ_col1_inc_at_s2p1 {n s1 s2 s3 cP0 cP1 cP2 cP3 : Nat}
    (hs1 : 2 ≤ s1) (hs2 : s1 + 2 ≤ s2) (hs3 : s2 + 2 ≤ s3) (hsn : s3 + 2 ≤ n) :
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 (s2 + 1) = 2 * (cP2 % 2) ∧
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 ((s2 + 1 + n - 1) % n) = 4 := by
  have hm : (s2 + 1 + n - 1) % n = s2 := by
    have : s2 + 1 + n - 1 = s2 + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by rw [hm]; unfold twoQ_col1; simp⟩
  unfold twoQ_col1
  have h1 : (s2 + 1 == 0 || s2 + 1 == s1 || s2 + 1 == s2 || s2 + 1 == s3) = false := by simp; omega
  have h2 : ¬ (s2 + 1 < s1) := by omega
  have h3 : ¬ (s2 + 1 < s2) := by omega
  have h4 : s2 + 1 < s3 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4]
  have : s2 + 1 - s2 - 1 = 0 := by omega
  rw [this, Nat.add_zero]


private theorem twoQ_col1_inc_at_s3 {n s1 s2 s3 cP0 cP1 cP2 cP3 : Nat}
    (hs1 : 2 ≤ s1) (hs2 : s1 + 2 ≤ s2) (hs3 : s2 + 2 ≤ s3) (hsn : s3 + 2 ≤ n) :
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 s3 = 4 ∧
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 ((s3 + n - 1) % n) = 2 * ((cP2 + (s3 - 2 - s2)) % 2) := by
  have hm : (s3 + n - 1) % n = s3 - 1 := by
    have : s3 + n - 1 = (s3 - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold twoQ_col1; simp, ?_⟩
  rw [hm]; unfold twoQ_col1
  have h1 : (s3 - 1 == 0 || s3 - 1 == s1 || s3 - 1 == s2 || s3 - 1 == s3) = false := by simp; omega
  have h2 : ¬ (s3 - 1 < s1) := by omega
  have h3 : ¬ (s3 - 1 < s2) := by omega
  have h4 : s3 - 1 < s3 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4]
  have : s3 - 1 - s2 - 1 = s3 - 2 - s2 := by omega
  rw [this]


private theorem twoQ_col1_inc_at_s3p1 {n s1 s2 s3 cP0 cP1 cP2 cP3 : Nat}
    (hs1 : 2 ≤ s1) (hs2 : s1 + 2 ≤ s2) (hs3 : s2 + 2 ≤ s3) (hsn : s3 + 2 ≤ n) :
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 (s3 + 1) = 2 * (cP3 % 2) ∧
    twoQ_col1 s1 s2 s3 cP0 cP1 cP2 cP3 ((s3 + 1 + n - 1) % n) = 4 := by
  have hm : (s3 + 1 + n - 1) % n = s3 := by
    have : s3 + 1 + n - 1 = s3 + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by rw [hm]; unfold twoQ_col1; simp⟩
  unfold twoQ_col1
  have h1 : (s3 + 1 == 0 || s3 + 1 == s1 || s3 + 1 == s2 || s3 + 1 == s3) = false := by simp; omega
  have h2 : ¬ (s3 + 1 < s1) := by omega
  have h3 : ¬ (s3 + 1 < s2) := by omega
  have h4 : ¬ (s3 + 1 < s3) := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4]
  have : s3 + 1 - s3 - 1 = 0 := by omega
  rw [this, Nat.add_zero]


/-! ### Step-b evaluation helpers at the 8 endpoints of `(0, p1, p2, p3)` -/


private theorem twoQ_colB_inc_at_0 {n b t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v : Nat}
    (hb : b < n) (hbt : (b * t) % n = 1)
    (hp1 : 2 ≤ p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 + 2 ≤ p3) (hpn : p3 + 2 ≤ n)
    (hvp : (v * t) % n = 0) :
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v = 5 ∧
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 ((v + n - b) % n) = 2 * ((cQ3 + (n - 1 - p3 - 1)) % 2) + 1 := by
  have hm : ((v + n - b) % n * t) % n = n - 1 := by
    rw [stepB_pred_coord (by omega) hb hbt, hvp]
    have : 0 + n - 1 = n - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold twoQ_colB; dsimp only; rw [hvp]; simp, ?_⟩
  unfold twoQ_colB; dsimp only; rw [hm]
  have h1 : (n - 1 == 0 || n - 1 == p1 || n - 1 == p2 || n - 1 == p3) = false := by simp; omega
  have h2 : ¬ (n - 1 < p1) := by omega
  have h3 : ¬ (n - 1 < p2) := by omega
  have h4 : ¬ (n - 1 < p3) := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4]


private theorem twoQ_colB_inc_at_1 {n b t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v : Nat}
    (hb : b < n) (hbt : (b * t) % n = 1)
    (hp1 : 2 ≤ p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 + 2 ≤ p3) (hpn : p3 + 2 ≤ n)
    (hvp : (v * t) % n = 1) :
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v = 2 * (cQ0 % 2) + 1 ∧
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 ((v + n - b) % n) = 5 := by
  have hm : ((v + n - b) % n * t) % n = 0 := by
    rw [stepB_pred_coord (by omega) hb hbt, hvp]
    have : 1 + n - 1 = n := by omega
    rw [this, Nat.mod_self]
  refine ⟨?_, by unfold twoQ_colB; dsimp only; rw [hm]; simp⟩
  unfold twoQ_colB; dsimp only; rw [hvp]
  have h1 : (1 == 0 || 1 == p1 || 1 == p2 || 1 == p3) = false := by simp; omega
  have h2 : 1 < p1 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, Nat.sub_self, Nat.add_zero]


private theorem twoQ_colB_inc_at_p1 {n b t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v : Nat}
    (hb : b < n) (hbt : (b * t) % n = 1)
    (hp1 : 2 ≤ p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 + 2 ≤ p3) (hpn : p3 + 2 ≤ n)
    (hvp : (v * t) % n = p1) :
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v = 5 ∧
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 ((v + n - b) % n) = 2 * ((cQ0 + (p1 - 2)) % 2) + 1 := by
  have hm : ((v + n - b) % n * t) % n = p1 - 1 := by
    rw [stepB_pred_coord (by omega) hb hbt, hvp]
    have : p1 + n - 1 = (p1 - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold twoQ_colB; dsimp only; rw [hvp]; simp, ?_⟩
  unfold twoQ_colB; dsimp only; rw [hm]
  have h1 : (p1 - 1 == 0 || p1 - 1 == p1 || p1 - 1 == p2 || p1 - 1 == p3) = false := by simp; omega
  have h2 : p1 - 1 < p1 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
  have : p1 - 1 - 1 = p1 - 2 := by omega
  rw [this]


private theorem twoQ_colB_inc_at_p1p1 {n b t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v : Nat}
    (hb : b < n) (hbt : (b * t) % n = 1)
    (hp1 : 2 ≤ p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 + 2 ≤ p3) (hpn : p3 + 2 ≤ n)
    (hvp : (v * t) % n = p1 + 1) :
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v = 2 * (cQ1 % 2) + 1 ∧
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 ((v + n - b) % n) = 5 := by
  have hm : ((v + n - b) % n * t) % n = p1 := by
    rw [stepB_pred_coord (by omega) hb hbt, hvp]
    have : p1 + 1 + n - 1 = p1 + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by unfold twoQ_colB; dsimp only; rw [hm]; simp⟩
  unfold twoQ_colB; dsimp only; rw [hvp]
  have h1 : (p1 + 1 == 0 || p1 + 1 == p1 || p1 + 1 == p2 || p1 + 1 == p3) = false := by simp; omega
  have h2 : ¬ (p1 + 1 < p1) := by omega
  have h3 : p1 + 1 < p2 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3]
  have h0 : p1 + 1 - p1 - 1 = 0 := by omega
  simp only [h0, Nat.add_zero]


private theorem twoQ_colB_inc_at_p2 {n b t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v : Nat}
    (hb : b < n) (hbt : (b * t) % n = 1)
    (hp1 : 2 ≤ p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 + 2 ≤ p3) (hpn : p3 + 2 ≤ n)
    (hvp : (v * t) % n = p2) :
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v = 5 ∧
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 ((v + n - b) % n) = 2 * ((cQ1 + (p2 - 2 - p1)) % 2) + 1 := by
  have hm : ((v + n - b) % n * t) % n = p2 - 1 := by
    rw [stepB_pred_coord (by omega) hb hbt, hvp]
    have : p2 + n - 1 = (p2 - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold twoQ_colB; dsimp only; rw [hvp]; simp, ?_⟩
  unfold twoQ_colB; dsimp only; rw [hm]
  have h1 : (p2 - 1 == 0 || p2 - 1 == p1 || p2 - 1 == p2 || p2 - 1 == p3) = false := by simp; omega
  have h2 : ¬ (p2 - 1 < p1) := by omega
  have h3 : p2 - 1 < p2 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3]
  have : p2 - 1 - p1 - 1 = p2 - 2 - p1 := by omega
  rw [this]


private theorem twoQ_colB_inc_at_p2p1 {n b t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v : Nat}
    (hb : b < n) (hbt : (b * t) % n = 1)
    (hp1 : 2 ≤ p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 + 2 ≤ p3) (hpn : p3 + 2 ≤ n)
    (hvp : (v * t) % n = p2 + 1) :
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v = 2 * (cQ2 % 2) + 1 ∧
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 ((v + n - b) % n) = 5 := by
  have hm : ((v + n - b) % n * t) % n = p2 := by
    rw [stepB_pred_coord (by omega) hb hbt, hvp]
    have : p2 + 1 + n - 1 = p2 + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by unfold twoQ_colB; dsimp only; rw [hm]; simp⟩
  unfold twoQ_colB; dsimp only; rw [hvp]
  have h1 : (p2 + 1 == 0 || p2 + 1 == p1 || p2 + 1 == p2 || p2 + 1 == p3) = false := by simp; omega
  have h2 : ¬ (p2 + 1 < p1) := by omega
  have h3 : ¬ (p2 + 1 < p2) := by omega
  have h4 : p2 + 1 < p3 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4]
  have h0 : p2 + 1 - p2 - 1 = 0 := by omega
  simp only [h0, Nat.add_zero]


private theorem twoQ_colB_inc_at_p3 {n b t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v : Nat}
    (hb : b < n) (hbt : (b * t) % n = 1)
    (hp1 : 2 ≤ p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 + 2 ≤ p3) (hpn : p3 + 2 ≤ n)
    (hvp : (v * t) % n = p3) :
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v = 5 ∧
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 ((v + n - b) % n) = 2 * ((cQ2 + (p3 - 2 - p2)) % 2) + 1 := by
  have hm : ((v + n - b) % n * t) % n = p3 - 1 := by
    rw [stepB_pred_coord (by omega) hb hbt, hvp]
    have : p3 + n - 1 = (p3 - 1) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by unfold twoQ_colB; dsimp only; rw [hvp]; simp, ?_⟩
  unfold twoQ_colB; dsimp only; rw [hm]
  have h1 : (p3 - 1 == 0 || p3 - 1 == p1 || p3 - 1 == p2 || p3 - 1 == p3) = false := by simp; omega
  have h2 : ¬ (p3 - 1 < p1) := by omega
  have h3 : ¬ (p3 - 1 < p2) := by omega
  have h4 : p3 - 1 < p3 := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4]
  have : p3 - 1 - p2 - 1 = p3 - 2 - p2 := by omega
  rw [this]


private theorem twoQ_colB_inc_at_p3p1 {n b t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v : Nat}
    (hb : b < n) (hbt : (b * t) % n = 1)
    (hp1 : 2 ≤ p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 + 2 ≤ p3) (hpn : p3 + 2 ≤ n)
    (hvp : (v * t) % n = p3 + 1) :
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 v = 2 * (cQ3 % 2) + 1 ∧
    twoQ_colB n t p1 p2 p3 cQ0 cQ1 cQ2 cQ3 ((v + n - b) % n) = 5 := by
  have hm : ((v + n - b) % n * t) % n = p3 := by
    rw [stepB_pred_coord (by omega) hb hbt, hvp]
    have : p3 + 1 + n - 1 = p3 + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, by unfold twoQ_colB; dsimp only; rw [hm]; simp⟩
  unfold twoQ_colB; dsimp only; rw [hvp]
  have h1 : (p3 + 1 == 0 || p3 + 1 == p1 || p3 + 1 == p2 || p3 + 1 == p3) = false := by simp; omega
  have h2 : ¬ (p3 + 1 < p1) := by omega
  have h3 : ¬ (p3 + 1 < p2) := by omega
  have h4 : ¬ (p3 + 1 < p3) := by omega
  simp only [h1, Bool.false_eq_true, ↓reduceIte, h2, h3, h4]
  have h0 : p3 + 1 - p3 - 1 = 0 := by omega
  simp only [h0, Nat.add_zero]


/-! ### Regime A: `2 ≤ x ≤ b - 2` and `((x + 1) * t) % n % 2 = (b + x) % 2` -/


private theorem two_Q_A1 {n b t x q qp : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1) (hb : b < n) (hbt : (b * t) % n = 1)
    (hs1 : 2 ≤ x) (hs2 : x + 2 ≤ b) (hs3 : b + 2 ≤ x + b) (hsn : x + b + 2 ≤ n)
    (hp1 : 2 ≤ t) (hp2 : t + 2 ≤ q) (hp3 : q + 2 ≤ qp) (hpn : qp + 2 ≤ n)
    (hqp_val : qp = q + t) (hcong : qp % 2 = (b + x) % 2)
    (hp_0 : (0 * t) % n = 0) (hp_1 : (1 * t) % n = t) (hp_b : (b * t) % n = 1)
    (hp_b1 : ((b + 1) * t) % n = t + 1) (hp_x : (x * t) % n = q)
    (hp_xb : ((x + b) * t) % n = q + 1) (hp_x1 : ((x + 1) * t) % n = qp)
    (hp_xb1 : ((x + b + 1) * t) % n = qp + 1)
    (hset : ∀ v, v < n →
      ((v = 0 ∨ v = 1 ∨ v = x ∨ v = x + 1 ∨ v = b ∨ v = b + 1 ∨ v = x + b ∨ v = x + b + 1) ↔
      ((v * t) % n = 0 ∨ (v * t) % n = 1 ∨ (v * t) % n = t ∨ (v * t) % n = t + 1 ∨
       (v * t) % n = q ∨ (v * t) % n = q + 1 ∨ (v * t) % n = qp ∨ (v * t) % n = qp + 1))) :
    HasSmallSupport3Ecd4 n 1 b 8 := by
  refine twoQ_generic (s1 := x) (s2 := b) (s3 := x + b)
    (p1 := t) (p2 := q) (p3 := qp)
    (cP0 := 0) (cP1 := (t + b + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2)
    (cQ0 := t % 2) (cQ1 := b % 2) (cQ2 := (b + x) % 2) (cQ3 := (b + x) % 2)
    hn hb hbt hs1 hs2 hs3 hsn hp1 hp2 hp3 hpn hset ?_
  intro v hv cl hcl; unfold inc4
  rcases hv with hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv]
  · have h1 := twoQ_col1_inc_at_0 (cP0 := 0) (cP1 := (t + b + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_0 (cQ0 := t % 2) (cQ1 := b % 2) (cQ2 := (b + x) % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_0
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_1 (cP0 := 0) (cP1 := (t + b + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p1 (cQ0 := t % 2) (cQ1 := b % 2) (cQ2 := (b + x) % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s1 (cP0 := 0) (cP1 := (t + b + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p2 (cQ0 := t % 2) (cQ1 := b % 2) (cQ2 := (b + x) % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_x
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s1p1 (cP0 := 0) (cP1 := (t + b + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p3 (cQ0 := t % 2) (cQ1 := b % 2) (cQ2 := (b + x) % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_x1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s2 (cP0 := 0) (cP1 := (t + b + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_1 (cQ0 := t % 2) (cQ1 := b % 2) (cQ2 := (b + x) % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_b
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s2p1 (cP0 := 0) (cP1 := (t + b + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p1p1 (cQ0 := t % 2) (cQ1 := b % 2) (cQ2 := (b + x) % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_b1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s3 (cP0 := 0) (cP1 := (t + b + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p2p1 (cQ0 := t % 2) (cQ1 := b % 2) (cQ2 := (b + x) % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_xb
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s3p1 (cP0 := 0) (cP1 := (t + b + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p3p1 (cQ0 := t % 2) (cQ1 := b % 2) (cQ2 := (b + x) % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_xb1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_2c1_5 (by omega) hcl


private theorem two_Q_A2 {n b t x q qp : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1) (hb : b < n) (hbt : (b * t) % n = 1)
    (hs1 : 2 ≤ x) (hs2 : x + 2 ≤ b) (hs3 : b + 2 ≤ x + b) (hsn : x + b + 2 ≤ n)
    (hp1 : 2 ≤ q) (hp2 : q + 2 ≤ t) (hp3 : t + 2 ≤ qp) (hpn : qp + 2 ≤ n)
    (hqp_val : qp = q + t) (hcong : qp % 2 = (b + x) % 2)
    (hp_0 : (0 * t) % n = 0) (hp_1 : (1 * t) % n = t) (hp_b : (b * t) % n = 1)
    (hp_b1 : ((b + 1) * t) % n = t + 1) (hp_x : (x * t) % n = q)
    (hp_xb : ((x + b) * t) % n = q + 1) (hp_x1 : ((x + 1) * t) % n = qp)
    (hp_xb1 : ((x + b + 1) * t) % n = qp + 1)
    (hset : ∀ v, v < n →
      ((v = 0 ∨ v = 1 ∨ v = x ∨ v = x + 1 ∨ v = b ∨ v = b + 1 ∨ v = x + b ∨ v = x + b + 1) ↔
      ((v * t) % n = 0 ∨ (v * t) % n = 1 ∨ (v * t) % n = q ∨ (v * t) % n = q + 1 ∨
       (v * t) % n = t ∨ (v * t) % n = t + 1 ∨ (v * t) % n = qp ∨ (v * t) % n = qp + 1))) :
    HasSmallSupport3Ecd4 n 1 b 8 := by
  refine twoQ_generic (s1 := x) (s2 := b) (s3 := x + b)
    (p1 := q) (p2 := t) (p3 := qp)
    (cP0 := 0) (cP1 := (t + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2)
    (cQ0 := (b + t) % 2) (cQ1 := (b + x) % 2) (cQ2 := b % 2) (cQ3 := (b + x) % 2)
    hn hb hbt hs1 hs2 hs3 hsn hp1 hp2 hp3 hpn hset ?_
  intro v hv cl hcl; unfold inc4
  rcases hv with hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv]
  · have h1 := twoQ_col1_inc_at_0 (cP0 := 0) (cP1 := (t + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_0 (cQ0 := (b + t) % 2) (cQ1 := (b + x) % 2) (cQ2 := b % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_0
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_1 (cP0 := 0) (cP1 := (t + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p2 (cQ0 := (b + t) % 2) (cQ1 := (b + x) % 2) (cQ2 := b % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s1 (cP0 := 0) (cP1 := (t + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p1 (cQ0 := (b + t) % 2) (cQ1 := (b + x) % 2) (cQ2 := b % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_x
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s1p1 (cP0 := 0) (cP1 := (t + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p3 (cQ0 := (b + t) % 2) (cQ1 := (b + x) % 2) (cQ2 := b % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_x1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s2 (cP0 := 0) (cP1 := (t + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_1 (cQ0 := (b + t) % 2) (cQ1 := (b + x) % 2) (cQ2 := b % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_b
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s2p1 (cP0 := 0) (cP1 := (t + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p2p1 (cQ0 := (b + t) % 2) (cQ1 := (b + x) % 2) (cQ2 := b % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_b1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s3 (cP0 := 0) (cP1 := (t + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p1p1 (cQ0 := (b + t) % 2) (cQ1 := (b + x) % 2) (cQ2 := b % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_xb
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s3p1 (cP0 := 0) (cP1 := (t + x) % 2) (cP2 := b % 2) (cP3 := (b + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p3p1 (cQ0 := (b + t) % 2) (cQ1 := (b + x) % 2) (cQ2 := b % 2) (cQ3 := (b + x) % 2) hb hbt hp1 hp2 hp3 hpn hp_xb1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_2c1_5 (by omega) hcl


private theorem two_Q_A3 {n b t x q qp : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1) (hb : b < n) (hbt : (b * t) % n = 1)
    (hs1 : 2 ≤ x) (hs2 : x + 2 ≤ b) (hs3 : b + 2 ≤ x + b) (hsn : x + b + 2 ≤ n)
    (hp1 : 2 ≤ qp) (hp2 : qp + 2 ≤ t) (hp3 : t + 2 ≤ q) (hpn : q + 2 ≤ n)
    (hqp_val : qp = q + t - n) (hsum : q + t ≥ n) (hcong : qp % 2 = (b + x) % 2)
    (hp_0 : (0 * t) % n = 0) (hp_1 : (1 * t) % n = t) (hp_b : (b * t) % n = 1)
    (hp_b1 : ((b + 1) * t) % n = t + 1) (hp_x : (x * t) % n = q)
    (hp_xb : ((x + b) * t) % n = q + 1) (hp_x1 : ((x + 1) * t) % n = qp)
    (hp_xb1 : ((x + b + 1) * t) % n = qp + 1)
    (hset : ∀ v, v < n →
      ((v = 0 ∨ v = 1 ∨ v = x ∨ v = x + 1 ∨ v = b ∨ v = b + 1 ∨ v = x + b ∨ v = x + b + 1) ↔
      ((v * t) % n = 0 ∨ (v * t) % n = 1 ∨ (v * t) % n = qp ∨ (v * t) % n = qp + 1 ∨
       (v * t) % n = t ∨ (v * t) % n = t + 1 ∨ (v * t) % n = q ∨ (v * t) % n = q + 1))) :
    HasSmallSupport3Ecd4 n 1 b 8 := by
  refine twoQ_generic (s1 := x) (s2 := b) (s3 := x + b)
    (p1 := qp) (p2 := t) (p3 := q)
    (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (b + t + x) % 2)
    (cQ0 := 0) (cQ1 := (b + t + x) % 2) (cQ2 := (b + 1) % 2) (cQ3 := (b + x + 1) % 2)
    hn hb hbt hs1 hs2 hs3 hsn hp1 hp2 hp3 hpn hset ?_
  intro v hv cl hcl; unfold inc4
  rcases hv with hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv]
  · have h1 := twoQ_col1_inc_at_0 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (b + t + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_0 (cQ0 := 0) (cQ1 := (b + t + x) % 2) (cQ2 := (b + 1) % 2) (cQ3 := (b + x + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_0
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_1 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (b + t + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p2 (cQ0 := 0) (cQ1 := (b + t + x) % 2) (cQ2 := (b + 1) % 2) (cQ3 := (b + x + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s1 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (b + t + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p3 (cQ0 := 0) (cQ1 := (b + t + x) % 2) (cQ2 := (b + 1) % 2) (cQ3 := (b + x + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_x
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s1p1 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (b + t + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p1 (cQ0 := 0) (cQ1 := (b + t + x) % 2) (cQ2 := (b + 1) % 2) (cQ3 := (b + x + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_x1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s2 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (b + t + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_1 (cQ0 := 0) (cQ1 := (b + t + x) % 2) (cQ2 := (b + 1) % 2) (cQ3 := (b + x + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_b
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s2p1 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (b + t + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p2p1 (cQ0 := 0) (cQ1 := (b + t + x) % 2) (cQ2 := (b + 1) % 2) (cQ3 := (b + x + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_b1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s3 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (b + t + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p3p1 (cQ0 := 0) (cQ1 := (b + t + x) % 2) (cQ2 := (b + 1) % 2) (cQ3 := (b + x + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_xb
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s3p1 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (b + t + x) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p1p1 (cQ0 := 0) (cQ1 := (b + t + x) % 2) (cQ2 := (b + 1) % 2) (cQ3 := (b + x + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_xb1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_2c1_5 (by omega) hcl


private theorem two_Q_A4 {n b t x q qp : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1) (hb : b < n) (hbt : (b * t) % n = 1)
    (hs1 : 2 ≤ x) (hs2 : x + 2 ≤ b) (hs3 : b + 2 ≤ x + b) (hsn : x + b + 2 ≤ n)
    (hp1 : 2 ≤ qp) (hp2 : qp + 2 ≤ q) (hp3 : q + 2 ≤ t) (hpn : t + 2 ≤ n)
    (hqp_val : qp = q + t - n) (hsum : q + t ≥ n) (hcong : qp % 2 = (b + x) % 2)
    (hp_0 : (0 * t) % n = 0) (hp_1 : (1 * t) % n = t) (hp_b : (b * t) % n = 1)
    (hp_b1 : ((b + 1) * t) % n = t + 1) (hp_x : (x * t) % n = q)
    (hp_xb : ((x + b) * t) % n = q + 1) (hp_x1 : ((x + 1) * t) % n = qp)
    (hp_xb1 : ((x + b + 1) * t) % n = qp + 1)
    (hset : ∀ v, v < n →
      ((v = 0 ∨ v = 1 ∨ v = x ∨ v = x + 1 ∨ v = b ∨ v = b + 1 ∨ v = x + b ∨ v = x + b + 1) ↔
      ((v * t) % n = 0 ∨ (v * t) % n = 1 ∨ (v * t) % n = qp ∨ (v * t) % n = qp + 1 ∨
       (v * t) % n = q ∨ (v * t) % n = q + 1 ∨ (v * t) % n = t ∨ (v * t) % n = t + 1))) :
    HasSmallSupport3Ecd4 n 1 b 8 := by
  refine twoQ_generic (s1 := x) (s2 := b) (s3 := x + b)
    (p1 := qp) (p2 := q) (p3 := t)
    (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (t + x + 1) % 2)
    (cQ0 := 0) (cQ1 := (t + x + 1) % 2) (cQ2 := (b + x + 1) % 2) (cQ3 := (b + 1) % 2)
    hn hb hbt hs1 hs2 hs3 hsn hp1 hp2 hp3 hpn hset ?_
  intro v hv cl hcl; unfold inc4
  rcases hv with hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv]
  · have h1 := twoQ_col1_inc_at_0 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (t + x + 1) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_0 (cQ0 := 0) (cQ1 := (t + x + 1) % 2) (cQ2 := (b + x + 1) % 2) (cQ3 := (b + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_0
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_1 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (t + x + 1) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p3 (cQ0 := 0) (cQ1 := (t + x + 1) % 2) (cQ2 := (b + x + 1) % 2) (cQ3 := (b + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s1 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (t + x + 1) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p2 (cQ0 := 0) (cQ1 := (t + x + 1) % 2) (cQ2 := (b + x + 1) % 2) (cQ3 := (b + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_x
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s1p1 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (t + x + 1) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p1 (cQ0 := 0) (cQ1 := (t + x + 1) % 2) (cQ2 := (b + x + 1) % 2) (cQ3 := (b + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_x1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_5_2c1 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s2 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (t + x + 1) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_1 (cQ0 := 0) (cQ1 := (t + x + 1) % 2) (cQ2 := (b + x + 1) % 2) (cQ3 := (b + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_b
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s2p1 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (t + x + 1) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p3p1 (cQ0 := 0) (cQ1 := (t + x + 1) % 2) (cQ2 := (b + x + 1) % 2) (cQ3 := (b + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_b1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s3 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (t + x + 1) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p2p1 (cQ0 := 0) (cQ1 := (t + x + 1) % 2) (cQ2 := (b + x + 1) % 2) (cQ3 := (b + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_xb
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_2c1_5 (by omega) hcl
  · have h1 := twoQ_col1_inc_at_s3p1 (cP0 := 0) (cP1 := (b + x) % 2) (cP2 := (b + 1) % 2) (cP3 := (t + x + 1) % 2) hs1 hs2 hs3 hsn
    have h2 := twoQ_colB_inc_at_p1p1 (cQ0 := 0) (cQ1 := (t + x + 1) % 2) (cQ2 := (b + x + 1) % 2) (cQ3 := (b + 1) % 2) hb hbt hp1 hp2 hp3 hpn hp_xb1
    rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_2c1_5 (by omega) hcl


theorem two_Q_regimeA {n b t x : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1)
    (hb_lo : 4 ≤ b) (hb_hi : 2 * b < n)
    (ht_lo : 2 ≤ t) (ht_hi : t < n)
    (hbt : (b * t) % n = 1)
    (hx_lo : 2 ≤ x) (hx_hi : x + 2 ≤ b)
    (hcong : ((x + 1) * t) % n % 2 = (b + x) % 2) :
    HasSmallSupport3Ecd4 n 1 b 8 := by
  let q := (x * t) % n
  let qp := ((x + 1) * t) % n
  have hq_lt : q < n := Nat.mod_lt _ (by omega)
  have hqp_lt : qp < n := Nat.mod_lt _ (by omega)
  have hqp_eq : qp = (q + t) % n := mul_t_add_one
  have hp_0 : (0 * t) % n = 0 := by simp
  have hp_1 : (1 * t) % n = t := by rw [Nat.one_mul, Nat.mod_eq_of_lt ht_hi]
  have hp_b : (b * t) % n = 1 := hbt
  have hp_x : (x * t) % n = q := rfl
  have hp_x1 : ((x + 1) * t) % n = qp := rfl
  have hne : ∀ u v, u < n → v < n → u ≠ v → (u * t) % n ≠ (v * t) % n :=
    fun u v hu hv hne heq => hne (mul_t_inj hbt hu hv heq)
  have hsep : ∀ u1 u2,
      (u1 = 1 ∨ u1 = x ∨ u1 = x + 1) →
      (u2 = 0 ∨ u2 = 1 ∨ u2 = x ∨ u2 = x + 1) →
      u1 ≠ u2 →
      (u1 * t) % n ≠ (u2 * t) % n ∧
      (u1 * t) % n ≠ ((u2 * t) % n + 1) % n ∧
      ((u1 * t) % n + 1) % n ≠ (u2 * t) % n := by
    intro u1 u2 h1 h2 h12
    have hu1 : u1 < n := by rcases h1 with rfl | rfl | rfl <;> omega
    have hu2 : u2 < n := by rcases h2 with rfl | rfl | rfl | rfl <;> omega
    have hu1b : u1 + b < n := by rcases h1 with rfl | rfl | rfl <;> omega
    have hu2b : u2 + b < n := by rcases h2 with rfl | rfl | rfl | rfl <;> omega
    refine ⟨hne u1 u2 hu1 hu2 h12, ?_, ?_⟩
    · rw [← mul_t_add_b hbt]; apply hne u1 (u2 + b) hu1 hu2b
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> omega
    · rw [← mul_t_add_b hbt]; apply hne (u1 + b) u2 hu1b hu2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> omega
  have hgap : ∀ a c : Nat, a < n → c < n → a ≠ c → a ≠ (c + 1) % n → (a + 1) % n ≠ c →
      (a < c → a + 2 ≤ c) ∧ (c < a → c + 2 ≤ a) := by
    intro a c ha hc h1 h2 h3
    constructor
    · intro hlt
      by_cases hstep : a + 1 = c
      · exfalso; apply h3; rw [hstep, Nat.mod_eq_of_lt hc]
      · omega
    · intro hlt
      by_cases hstep : c + 1 = a
      · exfalso; apply h2; rw [hstep, Nat.mod_eq_of_lt ha]
      · omega
  have hbounds : ∀ u, (u = 1 ∨ u = x ∨ u = x + 1) → 2 ≤ (u * t) % n ∧ (u * t) % n + 2 ≤ n := by
    intro u hu
    have h0 := hsep u 0 hu (Or.inl rfl) (by rcases hu with rfl | rfl | rfl <;> omega)
    rw [hp_0] at h0
    have hlt : (u * t) % n < n := Nat.mod_lt _ (by omega)
    have hne0 : (u * t) % n ≠ 0 := h0.1
    have hne1 : (u * t) % n ≠ 1 := by
      have : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      rw [this] at h0; exact h0.2.1
    have hne_last : (u * t) % n ≠ n - 1 := by
      intro hlast
      have hzero : ((u * t) % n + 1) % n = 0 := by rw [hlast]; exact (congrArg (· % n) (by omega : n - 1 + 1 = n)).trans (Nat.mod_self n)
      exact h0.2.2 hzero
    omega
  have ht_b := hbounds 1 (Or.inl rfl); rw [hp_1] at ht_b
  have hq_b := hbounds x (Or.inr (Or.inl rfl))
  have hqp_b := hbounds (x + 1) (Or.inr (Or.inr rfl))
  have hsep_tq := hsep 1 x (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (by omega)
  rw [hp_1] at hsep_tq
  have hsep_tqp := hsep 1 (x + 1) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (by omega)
  rw [hp_1] at hsep_tqp
  have hsep_qqp := hsep x (x + 1) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) (by omega)
  have hgap_tq := hgap t q ht_hi hq_lt hsep_tq.1 hsep_tq.2.1 hsep_tq.2.2
  have hgap_tqp := hgap t qp ht_hi hqp_lt hsep_tqp.1 hsep_tqp.2.1 hsep_tqp.2.2
  have hgap_qqp := hgap q qp hq_lt hqp_lt hsep_qqp.1 hsep_qqp.2.1 hsep_qqp.2.2
  have hp_b1 : ((b + 1) * t) % n = t + 1 := by
    have : b + 1 = 1 + b := by omega
    rw [this, mul_t_add_b hbt, hp_1, Nat.mod_eq_of_lt (by omega)]
  have hp_xb : ((x + b) * t) % n = q + 1 := by
    rw [mul_t_add_b hbt, Nat.mod_eq_of_lt (by omega)]
  have hp_xb1 : ((x + b + 1) * t) % n = qp + 1 := by
    have : x + b + 1 = (x + 1) + b := by omega
    rw [this, mul_t_add_b hbt, Nat.mod_eq_of_lt (by omega)]
  have hset_base : ∀ v, v < n →
      ((v = 0 ∨ v = 1 ∨ v = x ∨ v = x + 1 ∨ v = b ∨ v = b + 1 ∨ v = x + b ∨ v = x + b + 1) ↔
      ((v * t) % n = 0 ∨ (v * t) % n = 1 ∨ (v * t) % n = t ∨ (v * t) % n = t + 1 ∨
       (v * t) % n = q ∨ (v * t) % n = q + 1 ∨ (v * t) % n = qp ∨ (v * t) % n = qp + 1)) := by
    intro v hv
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl hp_0
      · exact Or.inr (Or.inr (Or.inl hp_1))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_x))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_x1))))))
      · exact Or.inr (Or.inl hp_b)
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp_b1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_xb)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp_xb1))))))
    · rintro (h | h | h | h | h | h | h | h)
      · exact Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_0.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_b.symm))))))
      · exact Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_1.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_b1.symm)))))))
      · exact Or.inr (Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_x.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_xb.symm))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_x1.symm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mul_t_inj hbt hv (by omega) (h.trans hp_xb1.symm))))))))
  have hs1 : 2 ≤ x := hx_lo
  have hs2 : x + 2 ≤ b := hx_hi
  have hs3 : b + 2 ≤ x + b := by omega
  have hsn : x + b + 2 ≤ n := by omega
  by_cases hsum : q + t < n
  · have hqp_val : qp = q + t := by rw [hqp_eq, Nat.mod_eq_of_lt hsum]
    by_cases htq : t < q
    · exact two_Q_A1 hn hodd (by omega) hbt hs1 hs2 hs3 hsn ht_b.1 (hgap_tq.1 htq) (hgap_qqp.1 (by omega)) hqp_b.2
        hqp_val hcong hp_0 hp_1 hp_b hp_b1 hp_x hp_xb hp_x1 hp_xb1 hset_base
    · have hqt : q < t := by have := hsep_tq.1; omega
      exact two_Q_A2 hn hodd (by omega) hbt hs1 hs2 hs3 hsn hq_b.1 (hgap_tq.2 hqt) (hgap_tqp.1 (by omega)) hqp_b.2
        hqp_val hcong hp_0 hp_1 hp_b hp_b1 hp_x hp_xb hp_x1 hp_xb1
        (fun v hv => by rw [hset_base v hv]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h, q, qp]))
  · have hqp_val : qp = q + t - n := by
      have hsub : q + t - n < n := by omega
      have hadd : q + t = (q + t - n) + n := by omega
      calc qp = (q + t) % n := hqp_eq
        _ = ((q + t - n) + n) % n := congrArg (· % n) hadd
        _ = (q + t - n) % n := Nat.add_mod_right _ _
        _ = q + t - n := Nat.mod_eq_of_lt hsub
    by_cases htq : t < q
    · exact two_Q_A3 hn hodd (by omega) hbt hs1 hs2 hs3 hsn hqp_b.1 (hgap_tqp.2 (by omega)) (hgap_tq.1 htq) hq_b.2
        hqp_val (by omega) hcong hp_0 hp_1 hp_b hp_b1 hp_x hp_xb hp_x1 hp_xb1
        (fun v hv => by rw [hset_base v hv]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h, q, qp]))
    · have hqt : q < t := by have := hsep_tq.1; omega
      exact two_Q_A4 hn hodd (by omega) hbt hs1 hs2 hs3 hsn hqp_b.1 (hgap_qqp.2 (by omega)) (hgap_tq.2 hqt) ht_b.2
        hqp_val (by omega) hcong hp_0 hp_1 hp_b hp_b1 hp_x hp_xb hp_x1 hp_xb1
        (fun v hv => by rw [hset_base v hv]; constructor <;> (rintro (h|h|h|h|h|h|h|h) <;> simp [h, q, qp]))


/-! ### Regime B: `n = b * r + 1` with `b ≥ 4` even, `r ≥ 6` even (`x = 3 * b`) -/


theorem two_Q_regimeB {b r : Nat}
    (hb : 4 ≤ b) (hbe : b % 2 = 0)
    (hr : 6 ≤ r) (hre : r % 2 = 0) :
    HasSmallSupport3Ecd4 (b * r + 1) 1 b 8 := by
  let n := b * r + 1
  let t := n - r
  have hn : n ≥ 25 := by
    have : b * r ≥ 4 * 6 := Nat.mul_le_mul hb hr
    omega
  have hbt : (b * t) % n = 1 := by
    -- Direct: b * (b * r + 1 - r) = (b - 1) * (b * r + 1) + 1
    have heq : b * t = (b - 1) * n + 1 := by
      have hrn : r ≤ n := by have : 4 * r ≤ b * r := Nat.mul_le_mul_right r hb; omega
      have h1 : b * t + b * r = b * n := by
        rw [← Nat.mul_add]; congr 1; omega
      have h3 : (b - 1) * n + n = b * n := by
        calc (b - 1) * n + n = (b - 1) * n + 1 * n := by simp
          _ = (b - 1 + 1) * n := (Nat.add_mul (b - 1) 1 n).symm
          _ = b * n := by congr 1; omega
      omega
    rw [heq, Nat.mul_comm (b - 1) n, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h4b : 4 * b + 2 ≤ n := by
    have : 6 * b ≤ b * r := by rw [Nat.mul_comm 6 b]; exact Nat.mul_le_mul_left b hr
    omega
  have hr_lt : r + 4 ≤ t := by
    have : 4 * r ≤ b * r := Nat.mul_le_mul_right r hb
    omega
  have hs1 : 2 ≤ b := by omega
  have hs2 : b + 2 ≤ 3 * b := by omega
  have hs3 : 3 * b + 2 ≤ 4 * b := by omega
  have hsn : 4 * b + 2 ≤ n := h4b
  have hp1 : 2 ≤ 3 := by omega
  have hp2 : 3 + 2 ≤ t := by omega
  have hp3 : t + 2 ≤ t + 3 := by omega
  have hpn : t + 3 + 2 ≤ n := by omega
  have hp_0 : (0 * t) % n = 0 := by simp
  have hp_1 : (1 * t) % n = t := by rw [Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  have hp_b : (b * t) % n = 1 := hbt
  have hp_b1 : ((b + 1) * t) % n = t + 1 := by
    have : b + 1 = 1 + b := by omega
    rw [this, mul_t_add_b hbt, hp_1, Nat.mod_eq_of_lt (by omega)]
  have hp_3b : ((3 * b) * t) % n = 3 := by
    rw [Nat.mul_assoc, Nat.mul_mod, hbt, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hp_3b1 : ((3 * b + 1) * t) % n = t + 3 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, hp_3b, Nat.mod_eq_of_lt (by omega : t < n),
        Nat.mod_eq_of_lt (by omega : 3 + t < n)]
    omega
  have hp_4b : ((4 * b) * t) % n = 4 := by
    rw [Nat.mul_assoc, Nat.mul_mod, hbt, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hp_4b1 : ((4 * b + 1) * t) % n = t + 4 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, hp_4b, Nat.mod_eq_of_lt (by omega : t < n),
        Nat.mod_eq_of_lt (by omega : 4 + t < n)]
    omega
  refine twoQ_generic (s1 := b) (s2 := 3 * b) (s3 := 4 * b)
    (p1 := 3) (p2 := t) (p3 := t + 3)
    (cP0 := 0) (cP1 := 1) (cP2 := 0) (cP3 := 0)
    (cQ0 := 0) (cQ1 := 0) (cQ2 := 1) (cQ3 := 0)
    (by omega) (by omega) hbt hs1 hs2 hs3 hsn hp1 hp2 hp3 hpn ?_ ?_
  · intro v hv
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl hp_0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_1))))
      · exact Or.inr (Or.inl hp_b)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_b1)))))
      · exact Or.inr (Or.inr (Or.inl hp_3b))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_3b1))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp_4b)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp_4b1))))))
    · rintro (h | h | h | h | h | h | h | h)
      · exact Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_0.symm))
      · exact Or.inr (Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_b.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_3b.symm))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_4b.symm))))))))
      · exact Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_1.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_b1.symm)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mul_t_inj hbt hv (by omega) (h.trans hp_3b1.symm)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mul_t_inj hbt hv (by omega) (h.trans hp_4b1.symm))))))))
  · intro v hv cl hcl; unfold inc4
    have hn_odd : n % 2 = 1 := by
      have : (b * r) % 2 = 0 := by rw [Nat.mul_mod, hbe]; simp
      omega
    rcases hv with hv | hv | hv | hv | hv | hv | hv | hv <;> rw [hv]
    · have h1 := twoQ_col1_inc_at_0 (cP0 := 0) (cP1 := 1) (cP2 := 0) (cP3 := 0) hs1 hs2 hs3 hsn
      have h2 := twoQ_colB_inc_at_0 (cQ0 := 0) (cQ1 := 0) (cQ2 := 1) (cQ3 := 0) (by omega) hbt hp1 hp2 hp3 hpn hp_0
      rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_5_2c1 (by omega) hcl
    · have h1 := twoQ_col1_inc_at_1 (cP0 := 0) (cP1 := 1) (cP2 := 0) (cP3 := 0) hs1 hs2 hs3 hsn
      have h2 := twoQ_colB_inc_at_p2 (cQ0 := 0) (cQ1 := 0) (cQ2 := 1) (cQ3 := 0) (by omega) hbt hp1 hp2 hp3 hpn hp_1
      rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_5_2c1 (by omega) hcl
    · have h1 := twoQ_col1_inc_at_s1 (cP0 := 0) (cP1 := 1) (cP2 := 0) (cP3 := 0) hs1 hs2 hs3 hsn
      have h2 := twoQ_colB_inc_at_1 (cQ0 := 0) (cQ1 := 0) (cQ2 := 1) (cQ3 := 0) (by omega) hbt hp1 hp2 hp3 hpn hp_b
      rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_2c1_5 (by omega) hcl
    · have h1 := twoQ_col1_inc_at_s1p1 (cP0 := 0) (cP1 := 1) (cP2 := 0) (cP3 := 0) hs1 hs2 hs3 hsn
      have h2 := twoQ_colB_inc_at_p2p1 (cQ0 := 0) (cQ1 := 0) (cQ2 := 1) (cQ3 := 0) (by omega) hbt hp1 hp2 hp3 hpn hp_b1
      rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_2c1_5 (by omega) hcl
    · have h1 := twoQ_col1_inc_at_s2 (cP0 := 0) (cP1 := 1) (cP2 := 0) (cP3 := 0) hs1 hs2 hs3 hsn
      have h2 := twoQ_colB_inc_at_p1 (cQ0 := 0) (cQ1 := 0) (cQ2 := 1) (cQ3 := 0) (by omega) hbt hp1 hp2 hp3 hpn hp_3b
      rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_5_2c1 (by omega) hcl
    · have h1 := twoQ_col1_inc_at_s2p1 (cP0 := 0) (cP1 := 1) (cP2 := 0) (cP3 := 0) hs1 hs2 hs3 hsn
      have h2 := twoQ_colB_inc_at_p3 (cQ0 := 0) (cQ1 := 0) (cQ2 := 1) (cQ3 := 0) (by omega) hbt hp1 hp2 hp3 hpn hp_3b1
      rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_5_2c1 (by omega) hcl
    · have h1 := twoQ_col1_inc_at_s3 (cP0 := 0) (cP1 := 1) (cP2 := 0) (cP3 := 0) hs1 hs2 hs3 hsn
      have h2 := twoQ_colB_inc_at_p1p1 (cQ0 := 0) (cQ1 := 0) (cQ2 := 1) (cQ3 := 0) (by omega) hbt hp1 hp2 hp3 hpn hp_4b
      rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_4_2a_2c1_5 (by omega) hcl
    · have h1 := twoQ_col1_inc_at_s3p1 (cP0 := 0) (cP1 := 1) (cP2 := 0) (cP3 := 0) hs1 hs2 hs3 hsn
      have h2 := twoQ_colB_inc_at_p3p1 (cQ0 := 0) (cQ1 := 0) (cQ2 := 1) (cQ3 := 0) (by omega) hbt hp1 hp2 hp3 hpn hp_4b1
      rw [h1.1, h1.2, h2.1, h2.2]; exact classOk_2a_4_2c1_5 (by omega) hcl


/-! ### Complete Coprime Case: `C_n(1, b)` and `C_n(a, b)` -/


/-- Support-bound monotonicity helper. -/
theorem hasSmallSupport3Ecd4_mono {n a b b1 b2 : Nat} (hle : b1 ≤ b2)
    (h : HasSmallSupport3Ecd4 n a b b1) : HasSmallSupport3Ecd4 n a b b2 := by
  rcases h with ⟨colA, colB, hcol, cl, hcl, hsupp⟩
  exact ⟨colA, colB, hcol, cl, hcl, Nat.le_trans hsupp hle⟩


/-- Case 1b: `b` odd, `t` even, `2 ≤ b < n/2`, `(b * t) % n = 1`. -/
private theorem coprime_case1b {n b t : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1)
    (hb_lo : 2 ≤ b) (hb_hi : 2 * b < n)
    (ht_lo : 2 ≤ t) (ht_hi : t < n)
    (hbt : (b * t) % n = 1) (hb_odd : b % 2 = 1) (ht_even : t % 2 = 0) :
    HasSmallSupport3Ecd4 n 1 b 8 := by
  by_cases hb3 : b = 3
  · subst hb3
    -- 3 * t % n = 1 and t even => n % 6 = 5, n ≥ 11
    have hn6 : n % 6 = 5 := by
      have h3 : n % 3 ≠ 0 := by
        intro hdiv
        have : (3 * t) % 3 = 0 := Nat.mul_mod_right 3 t
        have h1 : ((3 * t) % n) % 3 = (3 * t) % 3 := Nat.mod_mod_of_dvd (3 * t) (Nat.dvd_of_mod_eq_zero hdiv)
        rw [hbt] at h1; omega
      by_cases h1 : n % 6 = 1
      · -- If n = 6k + 1, then (3 * ((2n + 1)/3)) % n = 1, so t = (2n + 1)/3 is odd, contradicting ht_even!
        exfalso
        let t0 := (2 * n + 1) / 3
        have ht0_lt : t0 < n := by omega
        have h3t0 : (3 * t0) % n = 1 := by
          have : 3 * t0 = 2 * n + 1 := by omega
          rw [this, Nat.add_comm, Nat.mul_comm 2 n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hteq : t = t0 := by
          have : (t * 3) % n = (t0 * 3) % n := by rw [Nat.mul_comm t 3, Nat.mul_comm t0 3, hbt, h3t0]
          exact mul_t_inj (by rw [Nat.mul_comm]; exact h3t0) ht_hi ht0_lt this
        omega
      · omega
    have hn11 : n ≥ 11 := by omega
    let k := (n - 11) / 6
    have hneq : n = 6 * k + 11 := by omega
    rw [hneq]
    exact hasSmallSupport3Ecd4_mono (by omega : 6 ≤ 8) (cn_1_3_mod6_eq5 k)
  · -- b ≥ 5 odd: use two_Q_regimeA with x = b - 2
    have hb5 : 5 ≤ b := by omega
    have hcong : ((b - 2 + 1) * t) % n % 2 = (b + (b - 2)) % 2 := by
      have hsub : b - 2 + 1 = b - 1 := by omega
      rw [hsub]
      -- (b - 1) * t ≡ 1 - t ≡ n + 1 - t (mod n), which is even!
      have hmod : ((b - 1) * t) % n = n + 1 - t := by
        have hlt : n + 1 - t < n := by omega
        have hadd : (((b - 1) * t) % n + t) % n = ((n + 1 - t) + t) % n := by
          have hL : (((b - 1) * t) % n + t) % n = 1 := by
            calc (((b - 1) * t) % n + t) % n
                = ((b - 1) * t + t) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              _ = (b * t) % n := by
                  congr 1
                  calc (b - 1) * t + t = (b - 1) * t + 1 * t := by simp
                    _ = (b - 1 + 1) * t := (Nat.add_mul (b - 1) 1 t).symm
                    _ = b * t := by congr 1; omega
              _ = 1 := hbt
          have hR : (n + 1 - t + t) % n = 1 := by
            have : n + 1 - t + t = 1 + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hL, hR]
        exact mod_cancel_add ht_hi (Nat.mod_lt _ (by omega)) hlt hadd
      rw [hmod]; omega
    exact two_Q_regimeA hn hodd (by omega) hb_hi ht_lo ht_hi hbt (by omega) (by omega) hcong


/-- Case 1d when `b ≥ r ≥ 4` even and `b * r ≥ 2 * n - 1`. -/
private theorem coprime_case1d_large {n b r : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1)
    (hb_lo : 4 ≤ b) (hb_hi : 2 * b < n) (hb_ev : b % 2 = 0)
    (hr_lo : 4 ≤ r) (hr_le : r ≤ b) (hr_ev : r % 2 = 0)
    (hbr_mod : (b * (n - r)) % n = 1) (hbr_big : b * r ≥ 2 * n - 1) :
    HasSmallSupport3Ecd4 n 1 b 8 := by
  let t := n - r
  let m := (n + r - 1) / r
  let x := if m % 2 = 1 then m - 1 else m
  have hm_ge3 : 3 ≤ m := by
    have : 3 * r ≤ n + r - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr this
  have hmr_hi : m * r ≤ n + r - 1 := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le (n + r - 1) r
  have hmr_lo : n < m * r := by
    have hdiv := Nat.div_add_mod (n + r - 1) r
    have hrem : (n + r - 1) % r < r := Nat.mod_lt _ (by omega)
    have hge : n ≤ m * r := by
      have hcm : r * m = m * r := Nat.mul_comm r m
      change r * m + (n + r - 1) % r = n + r - 1 at hdiv
      omega
    have hne : m * r ≠ n := by
      intro heq
      have : (m * r) % 2 = 0 := by rw [Nat.mul_mod, hr_ev]; rfl
      omega
    omega
  have hx_ev : x % 2 = 0 := by dsimp [x]; split <;> omega
  have hx_lo : 2 ≤ x := by dsimp [x]; split <;> omega
  have hx_le_m : x ≤ m := by dsimp [x]; split <;> omega
  have hb_ge_2m : 2 * m ≤ b := by
    have h1 : (2 * m - 2) * r < b * r := by
      have : (2 * m - 2) * r = 2 * (m * r) - 2 * r := by
        have hmul : (2 * m - 2) * r + 2 * r = 2 * (m * r) := by
          calc (2 * m - 2) * r + 2 * r = (2 * m - 2 + 2) * r := (Nat.add_mul _ _ _).symm
            _ = (2 * m) * r := by congr 1; omega
            _ = 2 * (m * r) := Nat.mul_assoc 2 m r
        omega
      omega
    have h2 : 2 * m - 2 < b := Nat.lt_of_mul_lt_mul_right h1
    omega
  have hx_hi : x + 2 ≤ b := by omega
  have hxr_lo : n < (x + 1) * r := by
    have hge : m ≤ x + 1 := by dsimp [x]; split <;> omega
    exact Nat.lt_of_lt_of_le hmr_lo (Nat.mul_le_mul_right r hge)
  have hxr_hi : (x + 1) * r < 2 * n := by
    have hle : x + 1 ≤ m + 1 := by omega
    have h1 : (x + 1) * r ≤ (m + 1) * r := Nat.mul_le_mul_right r hle
    have h2 : (m + 1) * r = m * r + r := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hcong : ((x + 1) * t) % n % 2 = (b + x) % 2 := by
    have hmod : ((x + 1) * t) % n = 2 * n - (x + 1) * r := by
      have hlt : 2 * n - (x + 1) * r < n := by omega
      have hsum : (x + 1) * t + (x + 1) * r = (x + 1) * n := by
        rw [← Nat.mul_add]
        have : t + r = n := by omega
        rw [this]
      have hadd : (((x + 1) * t) % n + ((x + 1) * r) % n) % n = ((2 * n - (x + 1) * r) + ((x + 1) * r) % n) % n := by
        have hL : (((x + 1) * t) % n + ((x + 1) * r) % n) % n = 0 := by
          rw [← Nat.add_mod, hsum, Nat.mul_mod_left]
        have hR : ((2 * n - (x + 1) * r) + ((x + 1) * r) % n) % n = 0 := by
          have : ((2 * n - (x + 1) * r) + ((x + 1) * r) % n) % n =
                 ((2 * n - (x + 1) * r) + (x + 1) * r) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [this]
          have h2n : 2 * n - (x + 1) * r + (x + 1) * r = 2 * n := by omega
          rw [h2n, Nat.mul_mod_left]
        rw [hL, hR]
      exact mod_cancel_add (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hlt hadd
    rw [hmod]
    have hev : ((x + 1) * r) % 2 = 0 := by rw [Nat.mul_mod, hr_ev]; rfl
    omega
  exact two_Q_regimeA hn hodd hb_lo hb_hi (by omega) (by omega) hbr_mod hx_lo hx_hi hcong


/-- Complete theorem for coprime `C_n(1, b)` with odd `n ≥ 7`, `2 ≤ b < n/2`, `gcd(n, b) = 1`. -/
theorem coprime_1b_small_3ecd {n b : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1)
    (hb_lo : 2 ≤ b) (hb_hi : 2 * b < n)
    (hgcd : Nat.gcd n b = 1) :
    HasSmallSupport3Ecd4 n 1 b 8 := by
  obtain ⟨t, ht_pos, ht_lt, hbt⟩ := exists_modInv (by omega : n ≥ 2) hgcd
  have ht_ge2 : 2 ≤ t := by
    by_cases ht1 : t = 1
    · rw [ht1, Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at hbt; omega
    · omega
  -- Case 1a: b % 2 = t % 2
  by_cases hpar : b % 2 = t % 2
  · exact hasSmallSupport3Ecd4_mono (by omega : 4 ≤ 8)
      (one_Q_small_3ecd hn hodd hb_lo hb_hi ht_ge2 ht_lt hbt hpar)
  -- Case 1b: b odd, t even
  by_cases hb_odd : b % 2 = 1
  · have ht_ev : t % 2 = 0 := by omega
    exact coprime_case1b hn hodd hb_lo hb_hi ht_ge2 ht_lt hbt hb_odd ht_ev
  -- Now b even, t odd
  have hb_ev : b % 2 = 0 := by omega
  have ht_odd : t % 2 = 1 := by omega
  -- Case 1c: 2 * t < n -> swap 1 <-> b via pullback_mul with m = t
  by_cases ht_half : 2 * t < n
  · have htb : (t * b) % n = 1 := by rw [Nat.mul_comm]; exact hbt
    have hsub := coprime_case1b hn hodd ht_ge2 ht_half hb_lo (by omega) htb ht_odd hb_ev
    have hsw := swap_steps_small hsub
    exact pullback_mul_small (m := t) (inv := b) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by rw [Nat.mul_one, Nat.mod_eq_of_lt ht_lt]) htb htb hsw
  -- Case 1d: 2 * t > n -> r = n - t is even, 2 ≤ r < n/2
  let r := n - t
  have hr_ev : r % 2 = 0 := by omega
  have hr_hi : 2 * r < n := by omega
  have hr_lo : 2 ≤ r := by
    by_cases hr0 : r = 0
    · omega
    · omega
  -- Helper to swap (1, b) to (1, r) via pullback_mul_neg_b with m = t, inv = b
  have hswap_r : HasSmallSupport3Ecd4 n 1 r 8 → HasSmallSupport3Ecd4 n 1 b 8 := by
    intro h
    have htb : (t * b) % n = 1 := by rw [Nat.mul_comm]; exact hbt
    have hsw := swap_steps_small h
    -- Need pullback_mul_neg_b_small from (r, 1) to (1, b)? Wait:
    -- Let m = t, inv = b. Then m * b % n = 1, and (m * 1 + r) % n = (t + (n - t)) % n = 0!
    -- So pullback_mul_neg_b_small sends (1, r) -> (b, 1), then swap_steps_small gives (1, b)!
    have hpb := pullback_mul_neg_b_small (a := b) (b := 1) (a' := 1) (b' := r) (m := t) (inv := b)
      (by omega) (by omega) (by omega) (by omega) (by omega) htb
      (by exact (congrArg (· % n) (by omega : t * 1 + r = n)).trans (Nat.mod_self n)) htb h
    exact swap_steps_small hpb
  by_cases hb2 : b = 2
  · subst hb2
    -- 2 * t % n = 1 with t odd => n % 4 = 1, n ≥ 9
    have hn4 : n % 4 = 1 := by
      have h2t_lt : 2 * t < 2 * n := by omega
      have h2t_ge : n ≤ 2 * t := by omega
      have hsub : 2 * t - n < n := by omega
      have hadd : 2 * t = (2 * t - n) + n := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hbt
      omega
    let k := (n - 9) / 4
    have hneq : n = 4 * k + 9 := by omega
    rw [hneq]
    exact hasSmallSupport3Ecd4_mono (by omega : 4 ≤ 8) (cn_1_2_mod4_eq1 k)
  by_cases hr2 : r = 2
  · apply hswap_r
    rw [hr2]
    have hn4 : n % 4 = 1 := by
      have hteq : t = n - 2 := by omega
      have hbt2 : (b * (n - 2)) % n = 1 := by rw [← hteq]; exact hbt
      have hsum : b * (n - 2) + 2 * b = b * n := by
        have h1 : b * (n - 2) + b * 2 = b * (n - 2 + 2) := (Nat.mul_add b (n - 2) 2).symm
        have h2 : n - 2 + 2 = n := by omega
        rw [h2] at h1; omega
      have h2bn : (2 * b + 1) % n = 0 := by
        calc (2 * b + 1) % n = (2 * b + (b * (n - 2)) % n) % n := by rw [hbt2]
          _ = (b * (n - 2) + 2 * b) % n := by rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = 0 := by rw [hsum, Nat.mul_mod_left]
      have : 2 * b + 1 = n := by
        by_cases hlt' : 2 * b + 1 < n
        · rw [Nat.mod_eq_of_lt hlt'] at h2bn; omega
        · omega
      omega
    let k := (n - 9) / 4
    have hneq : n = 4 * k + 9 := by omega
    rw [hneq]
    exact hasSmallSupport3Ecd4_mono (by omega : 4 ≤ 8) (cn_1_2_mod4_eq1 k)
  -- Now b ≥ 4 and r ≥ 4 are both even, and (b * r + 1) % n = 0
  have hb4 : 4 ≤ b := by omega
  have hr4 : 4 ≤ r := by omega
  have hbr_zero : (b * r + 1) % n = 0 := by
    have hsum : b * t + b * r = b * n := by
      rw [← Nat.mul_add]; congr 1; omega
    calc (b * r + 1) % n = (b * r + (b * t) % n) % n := by rw [hbt]
      _ = (b * t + b * r) % n := by rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = 0 := by rw [hsum, Nat.mul_mod_left]
  have hbr_ge : b * r ≥ n - 1 := by
    by_cases hlt : b * r + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hbr_zero; omega
    · omega
  by_cases hbig : b * r > n - 1
  · -- b * r ≥ 2 * n - 1
    have hbr_2n : b * r ≥ 2 * n - 1 := by
      by_cases hlt : b * r + 1 < 2 * n
      · have hsub : b * r + 1 - n < n := by omega
        have hadd : b * r + 1 = (b * r + 1 - n) + n := by omega
        rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hbr_zero
        omega
      · omega
    by_cases hbr_ord : r ≤ b
    · have hnr : n - r = t := by omega
      exact coprime_case1d_large hn hodd hb4 hb_hi hb_ev hr4 hbr_ord hr_ev (by rw [hnr]; exact hbt) hbr_2n
    · apply hswap_r
      have hrb_mod : (r * (n - b)) % n = 1 := by
        have hsum : r * (n - b) + b * r = r * n := by
          have : r * (n - b) + r * b = r * (n - b + b) := (Nat.mul_add r (n - b) b).symm
          have hnb : n - b + b = n := by omega
          rw [hnb] at this; rw [Nat.mul_comm b r]; exact this
        have hadd : ((r * (n - b)) % n + (b * r) % n) % n = (1 + (b * r) % n) % n := by
          have hL : ((r * (n - b)) % n + (b * r) % n) % n = 0 := by
            rw [← Nat.add_mod, hsum, Nat.mul_mod_left]
          have hR : (1 + (b * r) % n) % n = 0 := by
            rw [Nat.add_comm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hbr_zero
          rw [hL, hR]
        exact mod_cancel_add (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega) hadd
      exact coprime_case1d_large hn hodd hr4 hr_hi hr_ev hb4 (by omega) hb_ev hrb_mod
        (by rw [Nat.mul_comm]; exact hbr_2n)
  · -- b * r = n - 1, i.e., n = b * r + 1
    have hneq : n = b * r + 1 := by omega
    by_cases hr6 : 6 ≤ r
    · rw [hneq]; exact two_Q_regimeB hb4 hb_ev hr6 hr_ev
    · by_cases hb6 : 6 ≤ b
      · apply hswap_r
        have hneq' : n = r * b + 1 := by rw [Nat.mul_comm]; exact hneq
        rw [hneq']; exact two_Q_regimeB hr4 hr_ev hb6 hb_ev
      · -- Unique finite exception: b = 4, r = 4, n = 17
        have hb_eq4 : b = 4 := by omega
        have hr_eq4 : r = 4 := by omega
        have hn_eq17 : n = 17 := by rw [hneq, hb_eq4, hr_eq4]
        rw [hn_eq17, hb_eq4]
        exact c17_1_4_small_3ecd


/-- Complete coprime theorem for ANY `C_n(a, b)` with odd `n ≥ 7`, `0 < a < b < n/2`,
    and `gcd(n, a) = gcd(n, b) = 1`. -/
theorem coprime_4reg_small_3ecd {n a b : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1)
    (ha_pos : 0 < a) (hab : a < b) (hb_hi : 2 * b < n)
    (hga : Nat.gcd n a = 1) (hgb : Nat.gcd n b = 1) :
    HasSmallSupport3Ecd4 n a b 8 := by
  obtain ⟨invA, hinvA_pos, hinvA_lt, ha_inv⟩ := exists_modInv (by omega : n ≥ 2) hga
  have hinvA_a : (invA * a) % n = 1 := by rw [Nat.mul_comm]; exact ha_inv
  let s := (invA * b) % n
  have hs_lt : s < n := Nat.mod_lt _ (by omega)
  have hs_ne0 : s ≠ 0 := by
    intro hs0
    have hmul : (a * s) % n = b := by
      calc (a * ((invA * b) % n)) % n
          = (a * (invA * b)) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((a * invA) * b) % n := by rw [Nat.mul_assoc]
        _ = (((a * invA) % n) * (b % n)) % n := Nat.mul_mod _ _ _
        _ = b := by rw [ha_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hs0, Nat.mul_zero, Nat.zero_mod] at hmul; omega
  have hs_ne1 : s ≠ 1 := by
    intro hs1
    have hmul : (a * s) % n = b := by
      calc (a * ((invA * b) % n)) % n
          = (a * (invA * b)) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((a * invA) * b) % n := by rw [Nat.mul_assoc]
        _ = (((a * invA) % n) * (b % n)) % n := Nat.mul_mod _ _ _
        _ = b := by rw [ha_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hs1, Nat.mul_one, Nat.mod_eq_of_lt (by omega)] at hmul; omega
  have hs_ne_last : s ≠ n - 1 := by
    intro hsl
    have hsum : (a + b) % n = 0 := by
      have hb_eq : (a * s) % n = b := by
        calc (a * ((invA * b) % n)) % n
            = (a * (invA * b)) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((a * invA) * b) % n := by rw [Nat.mul_assoc]
          _ = (((a * invA) % n) * (b % n)) % n := Nat.mul_mod _ _ _
          _ = b := by rw [ha_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      calc (a + b) % n = (a + (a * (n - 1)) % n) % n := by rw [← hsl, hb_eq]
        _ = (a + a * (n - 1)) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (a * n) % n := by
            congr 1
            calc a + a * (n - 1) = a * 1 + a * (n - 1) := by simp
              _ = a * (1 + (n - 1)) := (Nat.mul_add a 1 (n - 1)).symm
              _ = a * n := by congr 1; omega
        _ = 0 := Nat.mul_mod_left a n
    have hlt : a + b < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hsum; omega
  -- Prove gcd(n, s) = 1 from gcd(n, b) = 1 and (a * s) % n = b
  obtain ⟨invB, _, _, hb_inv⟩ := exists_modInv (by omega : n ≥ 2) hgb
  have hgs : Nat.gcd n s = 1 := by
    have hdiv : ∀ d, d ∣ n → d ∣ s → d ∣ 1 := by
      intro d hdn hds
      have hda_s : d ∣ (a * s) := Nat.dvd_trans hds (Nat.dvd_mul_left s a)
      have hdb : d ∣ b := by
        have hmod : b = (a * s) % n := by
          symm
          calc (a * ((invA * b) % n)) % n
              = (a * (invA * b)) % n := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = ((a * invA) * b) % n := by rw [Nat.mul_assoc]
            _ = (((a * invA) % n) * (b % n)) % n := Nat.mul_mod _ _ _
            _ = b := by rw [ha_inv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        exact (Nat.dvd_mod_iff hdn).mpr hda_s
      have hdg : d ∣ Nat.gcd n b := Nat.dvd_gcd hdn hdb
      rw [hgb] at hdg; exact hdg
    exact Nat.dvd_one.mp (hdiv (Nat.gcd n s) (Nat.gcd_dvd_left n s) (Nat.gcd_dvd_right n s))
  by_cases hs_half : 2 * s < n
  · have hsub := coprime_1b_small_3ecd hn hodd (by omega) hs_half hgs
    exact pullback_mul_small (m := invA) (inv := a) (by omega) (by omega) (by omega)
      (by omega) hs_lt hinvA_a rfl hinvA_a hsub
  · let s2 := n - s
    have hgs2 : Nat.gcd n s2 = 1 := by
      have hdiv : ∀ d, d ∣ n → d ∣ s2 → d ∣ 1 := by
        intro d hdn hds2
        have hds : d ∣ s := by
          have : s = n - s2 := by omega
          rw [this]; exact Nat.dvd_sub hdn hds2
        have hdg : d ∣ Nat.gcd n s := Nat.dvd_gcd hdn hds
        rw [hgs] at hdg; exact hdg
      exact Nat.dvd_one.mp (hdiv (Nat.gcd n s2) (Nat.gcd_dvd_left n s2) (Nat.gcd_dvd_right n s2))
    have hsub := coprime_1b_small_3ecd hn hodd (by omega) (by omega) hgs2
    exact pullback_mul_neg_b_small (m := invA) (inv := a) (by omega) (by omega) (by omega)
      (by omega) (by omega) hinvA_a
      (by
        calc (invA * b + s2) % n = ((invA * b) % n + s2 % n) % n := Nat.add_mod _ _ _
          _ = ((invA * b) % n + s2) % n := by rw [Nat.add_mod ((invA * b) % n) s2, Nat.mod_mod]
          _ = n % n := by congr 1; omega
          _ = 0 := Nat.mod_self n)
      hinvA_a hsub


end CirculantECD
