/-
  PTRTStability/SteinLyapunov.lean
  General Hermitian LDL* positivity, Stein Lyapunov stability bound,
  and Stein Lyapunov exponential lower bound / instability certificate
  over an arbitrary OrderedField K, plus QRat -> RatQ lifting lemmas.
-/


import PTRTStability.Algebra
import PTRTStability.QRatField


namespace PTRTStability


def powK {K : Type} [OrderedField K] (x : K) : Nat → K
  | 0 => 1
  | m + 1 => powK x m * x


theorem powK_nonneg {K : Type} [OrderedField K] (x : K) (hx : 0 ≤ x) (m : Nat) :
    0 ≤ powK x m := by
  induction m with
  | zero =>
    have := sq_nonneg (1 : K)
    rwa [OrderedField.one_mul] at this
  | succ m ih => exact OrderedField.mul_nonneg _ _ ih hx


section ComplexMatrixLemmas
variable {K : Type} [OrderedField K]


instance : Std.Associative (α := K) (· + ·) := ⟨OrderedField.add_assoc⟩
instance : Std.Commutative (α := K) (· + ·) := ⟨OrderedField.add_comm⟩
instance : Std.Associative (α := K) (· * ·) := ⟨OrderedField.mul_assoc⟩
instance : Std.Commutative (α := K) (· * ·) := ⟨OrderedField.mul_comm⟩


theorem cx_add_re (a b : Cx K) : (a + b).re = a.re + b.re := rfl
theorem cx_add_im (a b : Cx K) : (a + b).im = a.im + b.im := rfl
theorem cx_sub_re (a b : Cx K) : (a - b).re = a.re - b.re := rfl
theorem cx_mul_re (a b : Cx K) : (a * b).re = a.re * b.re - a.im * b.im := rfl
theorem cx_mul_im (a b : Cx K) : (a * b).im = a.re * b.im + a.im * b.re := rfl
theorem cx_conj_re (a : Cx K) : a.conj.re = a.re := rfl
theorem cx_conj_im (a : Cx K) : a.conj.im = -a.im := rfl


theorem cx_mul_comm (a b : Cx K) : a * b = b * a := by
  apply Cx.ext
  · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im
    rw [OrderedField.mul_comm a.re b.re, OrderedField.mul_comm a.im b.im]
  · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re
    rw [OrderedField.mul_comm a.re b.im, OrderedField.mul_comm a.im b.re, OrderedField.add_comm]


theorem cx_mul_assoc (a b c : Cx K) : (a * b) * c = a * (b * c) := by
  apply Cx.ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      neg_mul, mul_neg, neg_add]
    ac_rfl
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, right_distrib,
      neg_mul, mul_neg]
    ac_rfl


theorem cx_add_comm (a b : Cx K) : a + b = b + a := by
  apply Cx.ext <;> change _ = _ <;> exact OrderedField.add_comm _ _


theorem cx_add_assoc (a b c : Cx K) : (a + b) + c = a + (b + c) := by
  apply Cx.ext <;> change _ = _ <;> exact OrderedField.add_assoc _ _ _


instance : Std.Associative (α := Cx K) (· + ·) := ⟨cx_add_assoc⟩
instance : Std.Commutative (α := Cx K) (· + ·) := ⟨cx_add_comm⟩
instance : Std.Associative (α := Cx K) (· * ·) := ⟨cx_mul_assoc⟩
instance : Std.Commutative (α := Cx K) (· * ·) := ⟨cx_mul_comm⟩


theorem cx_zero_add (a : Cx K) : (0 : Cx K) + a = a := by
  apply Cx.ext <;> change (0 : K) + _ = _ <;> exact OrderedField.zero_add _


theorem cx_add_zero (a : Cx K) : a + (0 : Cx K) = a := by
  rw [cx_add_comm, cx_zero_add]


theorem cx_zero_mul (a : Cx K) : (0 : Cx K) * a = 0 := by
  apply Cx.ext
  · change (0 : K) * a.re - (0 : K) * a.im = 0
    rw [zero_mul, zero_mul, sub_self]
  · change (0 : K) * a.im + (0 : K) * a.re = 0
    rw [zero_mul, zero_mul, add_zero]


theorem cx_mul_zero (a : Cx K) : a * (0 : Cx K) = 0 := by
  rw [cx_mul_comm, cx_zero_mul]


theorem cx_one_mul (a : Cx K) : (1 : Cx K) * a = a := by
  apply Cx.ext
  · change (1 : K) * a.re - (0 : K) * a.im = a.re
    rw [OrderedField.one_mul, zero_mul, OrderedField.sub_eq_add_neg]
    have h0 : -(0 : K) = 0 := by
      have := OrderedField.add_neg_cancel (0 : K)
      rw [OrderedField.zero_add] at this
      exact this
    rw [h0, add_zero]
  · change (1 : K) * a.im + (0 : K) * a.re = a.im
    rw [OrderedField.one_mul, zero_mul, add_zero]


theorem cx_mul_one (a : Cx K) : a * (1 : Cx K) = a := by
  rw [cx_mul_comm, cx_one_mul]


theorem cx_left_distrib (a b c : Cx K) : a * (b + c) = a * b + a * c := by
  apply Cx.ext
  · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
           (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im)
    simp only [OrderedField.left_distrib, OrderedField.sub_eq_add_neg, neg_add]
    ac_rfl
  · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
           (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)
    simp only [OrderedField.left_distrib]
    ac_rfl


theorem cx_right_distrib (a b c : Cx K) : (a + b) * c = a * c + b * c := by
  rw [cx_mul_comm, cx_left_distrib, cx_mul_comm c a, cx_mul_comm c b]


theorem cx_conj_add (a b : Cx K) : (a + b).conj = a.conj + b.conj := by
  apply Cx.ext
  · rfl
  · exact neg_add a.im b.im


theorem cx_conj_mul (a b : Cx K) : (a * b).conj = a.conj * b.conj := by
  apply Cx.ext
  · change a.re * b.re - a.im * b.im = a.re * b.re - (-a.im) * (-b.im)
    rw [neg_mul, mul_neg, neg_neg]
  · change -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re
    rw [neg_add, mul_neg, neg_mul]


theorem cx_conj_conj (a : Cx K) : a.conj.conj = a := by
  apply Cx.ext
  · rfl
  · exact neg_neg a.im


theorem cx_ofReal_mul_left (r : K) (a : Cx K) : Cx.ofReal r * a = ⟨r * a.re, r * a.im⟩ := by
  apply Cx.ext
  · change r * a.re - 0 * a.im = r * a.re
    rw [zero_mul, OrderedField.sub_eq_add_neg]
    have h0 : -(0 : K) = 0 := by
      have := OrderedField.add_neg_cancel (0 : K)
      rw [OrderedField.zero_add] at this
      exact this
    rw [h0, add_zero]
  · change r * a.im + 0 * a.re = r * a.im
    rw [zero_mul, add_zero]


theorem cx_finSum_re (n : Nat) (f : Fin n → Cx K) :
    (finSum n f).re = finSum n (fun i => (f i).re) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih, cx_add_re]


theorem cx_finSum_conj (n : Nat) (f : Fin n → Cx K) :
    (finSum n f).conj = finSum n (fun i => (f i).conj) := by
  induction n with
  | zero =>
    apply Cx.ext
    · rfl
    · change -(0 : K) = 0
      have := OrderedField.add_neg_cancel (0 : K)
      rw [OrderedField.zero_add] at this
      exact this
  | succ n ih =>
    simp only [finSum]
    rw [cx_conj_add, ih]


theorem cx_finSum_mul_left (n : Nat) (c : Cx K) (f : Fin n → Cx K) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [finSum, cx_mul_zero]
  | succ n ih => simp only [finSum, cx_left_distrib, ih]


theorem cx_finSum_mul_right (n : Nat) (f : Fin n → Cx K) (c : Cx K) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  induction n with
  | zero => simp [finSum, cx_zero_mul]
  | succ n ih => simp only [finSum, cx_right_distrib, ih]


theorem cx_finSum_add (n : Nat) (f g : Fin n → Cx K) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum, cx_add_zero]
  | succ n ih =>
    simp only [finSum, ih]
    ac_rfl


theorem cx_finSum_swap (m n : Nat) (f : Fin m → Fin n → Cx K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [finSum]
    induction m with
    | zero => rfl
    | succ m ih => simp only [finSum, cx_add_zero]; exact ih (fun i => f i.castSucc)
  | succ n ih =>
    simp only [finSum]
    rw [← ih (fun i j => f i j.castSucc)]
    rw [← cx_finSum_add]


/-- Quadratic form identity for `Q = L * diag(d) * L^*`:
    `Re(v^* Q v) = ∑_k d_k * |(L^* v)_k|^2`. -/
theorem quadFormRe_ldl {n : Nat} (Q L : CMat K n) (d : Fin n → K) (v : CVec K n)
    (hQ : ∀ i j, Q i j = finSum n (fun k => L i k * Cx.ofReal (d k) * (L j k).conj)) :
    quadFormRe Q v = finSum n (fun k => d k * (cmatVec (cmatConjT L) v k).normSq) := by
  unfold quadFormRe cmatVec cmatConjT
  have h1 : ∀ i, ((v i).conj * finSum n (fun j => Q i j * v j)).re =
            (finSum n (fun j => (v i).conj * (Q i j * v j))).re := by
    intro i; rw [cx_finSum_mul_left]
  rw [finSum_congr h1]
  have h2 : finSum n (fun i => (finSum n (fun j => (v i).conj * (Q i j * v j))).re) =
            finSum n (fun i => finSum n (fun j => ((v i).conj * (Q i j * v j)).re)) := by
    apply finSum_congr; intro i; exact cx_finSum_re n _
  rw [h2]
  have h3 : (fun i j => ((v i).conj * (Q i j * v j)).re) =
            (fun i j => (finSum n (fun k => Cx.ofReal (d k) * (((L i k).conj * v i).conj * ((L j k).conj * v j)))).re) := by
    funext i j
    rw [hQ i j, cx_finSum_mul_right, cx_finSum_mul_left]
    congr 1
    apply finSum_congr; intro k
    rw [cx_conj_mul, cx_conj_conj]
    ac_rfl
  rw [show finSum n (fun i => finSum n (fun j => ((v i).conj * (Q i j * v j)).re)) =
           finSum n (fun i => finSum n (fun j => (finSum n (fun k => Cx.ofReal (d k) * (((L i k).conj * v i).conj * ((L j k).conj * v j)))).re))
      by exact finSum_congr (fun i => finSum_congr (fun j => congrFun (congrFun h3 i) j))]
  have h4 : finSum n (fun i => finSum n (fun j => (finSum n (fun k => Cx.ofReal (d k) * (((L i k).conj * v i).conj * ((L j k).conj * v j)))).re)) =
            (finSum n (fun i => finSum n (fun j => finSum n (fun k => Cx.ofReal (d k) * (((L i k).conj * v i).conj * ((L j k).conj * v j)))))).re := by
    rw [cx_finSum_re]
    apply finSum_congr; intro i
    rw [cx_finSum_re]
  rw [h4]
  have h5 : finSum n (fun i => finSum n (fun j => finSum n (fun k => Cx.ofReal (d k) * (((L i k).conj * v i).conj * ((L j k).conj * v j))))) =
            finSum n (fun k => Cx.ofReal (d k) * ((finSum n (fun i => (L i k).conj * v i)).conj * finSum n (fun j => (L j k).conj * v j))) := by
    rw [cx_finSum_swap]
    have h5a : ∀ j, finSum n (fun i => finSum n (fun k => Cx.ofReal (d k) * (((L i k).conj * v i).conj * ((L j k).conj * v j)))) =
               finSum n (fun k => finSum n (fun i => Cx.ofReal (d k) * (((L i k).conj * v i).conj * ((L j k).conj * v j)))) := by
      intro j; exact cx_finSum_swap n n _
    rw [finSum_congr h5a, cx_finSum_swap]
    apply finSum_congr; intro k
    rw [cx_finSum_conj, cx_finSum_mul_right, cx_finSum_mul_left, cx_finSum_swap]
    apply finSum_congr; intro j
    rw [cx_finSum_mul_left, cx_finSum_mul_left]
  rw [h5, cx_finSum_re]
  apply finSum_congr; intro k
  rw [cx_ofReal_mul_left]
  exact congrArg (fun x => d k * x) (Cx.conj_mul_self_re _)


theorem quadFormRe_nonneg_of_ldl {n : Nat} (Q L : CMat K n) (d : Fin n → K) (v : CVec K n)
    (hQ : ∀ i j, Q i j = finSum n (fun k => L i k * Cx.ofReal (d k) * (L j k).conj))
    (hd : ∀ k, 0 ≤ d k) :
    0 ≤ quadFormRe Q v := by
  rw [quadFormRe_ldl Q L d v hQ]
  apply finSum_nonneg
  intro k
  exact OrderedField.mul_nonneg _ _ (hd k) (Cx.normSq_nonneg _)


theorem quadFormRe_sub {n : Nat} (A B : CMat K n) (v : CVec K n) :
    quadFormRe (cmatSub A B) v = quadFormRe A v - quadFormRe B v := by
  unfold quadFormRe cmatSub cmatVec
  have h1 : ∀ i, ((v i).conj * finSum n (fun j => (A i j - B i j) * v j)).re =
            ((v i).conj * finSum n (fun j => A i j * v j)).re -
            ((v i).conj * finSum n (fun j => B i j * v j)).re := by
    intro i
    have hmul : ∀ j, (A i j - B i j) * v j = A i j * v j + (-(B i j * v j)) := by
      intro j
      apply Cx.ext
      · change ((A i j).re - (B i j).re) * (v j).re - ((A i j).im - (B i j).im) * (v j).im =
               ((A i j).re * (v j).re - (A i j).im * (v j).im) + (-((B i j).re * (v j).re - (B i j).im * (v j).im))
        simp only [OrderedField.sub_eq_add_neg, right_distrib, neg_mul, neg_neg, neg_add]
        ac_rfl
      · change ((A i j).re - (B i j).re) * (v j).im + ((A i j).im - (B i j).im) * (v j).re =
               ((A i j).re * (v j).im + (A i j).im * (v j).re) + (-((B i j).re * (v j).im + (B i j).im * (v j).re))
        simp only [OrderedField.sub_eq_add_neg, right_distrib, neg_mul, neg_add]
        ac_rfl
    rw [finSum_congr hmul]
    have hsum : finSum n (fun j => A i j * v j + -(B i j * v j)) =
                finSum n (fun j => A i j * v j) + finSum n (fun j => -(B i j * v j)) :=
      cx_finSum_add n _ _
    rw [hsum, cx_left_distrib]
    have hfin_neg : ∀ (m : Nat) (g : Fin m → Cx K),
        finSum m (fun j => -g j) = -finSum m g := by
      intro m g
      induction m with
      | zero =>
        have hz : (0 : K) = -(0 : K) := by
          have := OrderedField.add_neg_cancel (0 : K)
          rw [OrderedField.zero_add] at this; exact this.symm
        apply Cx.ext
        · change (0 : K) = -(0 : K); exact hz
        · change (0 : K) = -(0 : K); exact hz
      | succ m ih =>
        simp only [finSum]
        rw [ih (fun j => g j.castSucc)]
        apply Cx.ext
        · change -(finSum m (fun j => g j.castSucc)).re + -(g ⟨m, Nat.lt_succ_self m⟩).re =
                 -((finSum m (fun j => g j.castSucc)).re + (g ⟨m, Nat.lt_succ_self m⟩).re)
          exact (neg_add _ _).symm
        · change -(finSum m (fun j => g j.castSucc)).im + -(g ⟨m, Nat.lt_succ_self m⟩).im =
                 -((finSum m (fun j => g j.castSucc)).im + (g ⟨m, Nat.lt_succ_self m⟩).im)
          exact (neg_add _ _).symm
    have hneg_elem : ∀ j, (v i).conj * -(B i j * v j) = -((v i).conj * (B i j * v j)) := by
      intro j
      apply Cx.ext
      · change (v i).re * (-(B i j * v j).re) - (-(v i).im) * (-(B i j * v j).im) =
               -((v i).re * (B i j * v j).re - (-(v i).im) * (B i j * v j).im)
        simp only [OrderedField.sub_eq_add_neg, mul_neg, neg_add, neg_neg]
      · change (v i).re * (-(B i j * v j).im) + (-(v i).im) * (-(B i j * v j).re) =
               -((v i).re * (B i j * v j).im + (-(v i).im) * (B i j * v j).re)
        simp only [mul_neg, neg_add]
    have hneg_sum : (v i).conj * finSum n (fun j => -(B i j * v j)) =
                    -((v i).conj * finSum n (fun j => B i j * v j)) := by
      rw [cx_finSum_mul_left, finSum_congr hneg_elem, hfin_neg, ← cx_finSum_mul_left]
    rw [hneg_sum]
    change _ = _
    rw [cx_add_re]
    exact (OrderedField.sub_eq_add_neg _ _).symm
  rw [finSum_congr h1]
  clear h1
  have hsplit : ∀ (m : Nat) (f g : Fin m → K),
      finSum m (fun i => f i - g i) = finSum m f - finSum m g := by
    intro m f g
    induction m with
    | zero => simp [finSum, sub_self]
    | succ m ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      simp only [OrderedField.sub_eq_add_neg, neg_add]
      ac_rfl
  exact hsplit n _ _


theorem quadFormRe_scale {n : Nat} (c : K) (A : CMat K n) (v : CVec K n) :
    quadFormRe (fun i j => Cx.ofReal c * A i j) v = c * quadFormRe A v := by
  unfold quadFormRe cmatVec
  rw [finSum_mul_left]
  apply finSum_congr; intro i
  have h1 : finSum n (fun j => (Cx.ofReal c * A i j) * v j) =
            Cx.ofReal c * finSum n (fun j => A i j * v j) := by
    rw [cx_finSum_mul_left]
    apply finSum_congr; intro j; exact cx_mul_assoc _ _ _
  rw [h1]
  have h2 : (v i).conj * (Cx.ofReal c * finSum n (fun j => A i j * v j)) =
            Cx.ofReal c * ((v i).conj * finSum n (fun j => A i j * v j)) := by ac_rfl
  rw [h2, cx_ofReal_mul_left]


theorem quadFormRe_id {n : Nat} (v : CVec K n) :
    quadFormRe (fun i j => if i == j then (1 : Cx K) else 0) v = cvecNormSq v := by
  unfold quadFormRe cmatVec cvecNormSq
  apply finSum_congr; intro i
  have hsum : finSum n (fun j => (if i == j then (1 : Cx K) else 0) * v j) = v i := by
    have hgen : ∀ (m : Nat) (f : Fin m → Cx K) (i0 : Fin m),
        finSum m (fun j => if i0 == j then f j else 0) = f i0 := by
      intro m f i0
      induction m with
      | zero => exact Fin.elim0 i0
      | succ m ih =>
        simp only [finSum]
        by_cases hlast : i0.val = m
        · have hi0 : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
          subst hi0
          have h0 : finSum m (fun j => if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) == j.castSucc then f j.castSucc else 0) = 0 := by
            have hzero : ∀ j : Fin m, (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) == j.castSucc then f j.castSucc else 0) = 0 := by
              intro j
              have hne : ((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) == j.castSucc) = false := by
                apply Bool.eq_false_iff.mpr; intro heq
                have := congrArg Fin.val (beq_iff_eq.mp heq)
                simp at this; omega
              rw [hne]; rfl
            rw [finSum_congr hzero]
            have hcz : ∀ (k : Nat), finSum k (fun _ : Fin k => (0 : Cx K)) = 0 := by
              intro k
              induction k with
              | zero => rfl
              | succ k ihk => simp only [finSum, cx_add_zero]; exact ihk
            exact hcz m
          rw [h0, cx_zero_add]
          simp
        · have hlt : i0.val < m := by omega
          let i0' : Fin m := ⟨i0.val, hlt⟩
          have hi0 : i0 = i0'.castSucc := Fin.ext rfl
          rw [hi0]
          have hlast_ne : (i0'.castSucc == (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))) = false := by
            apply Bool.eq_false_iff.mpr; intro heq
            have := congrArg Fin.val (beq_iff_eq.mp heq)
            simp [i0'] at this; omega
          simp only [hlast_ne]
          change finSum m (fun j => if (i0'.castSucc == j.castSucc) = true then f j.castSucc else 0) + 0 = f i0'.castSucc
          rw [cx_add_zero]
          have hcast : ∀ j : Fin m, (if i0'.castSucc == j.castSucc then f j.castSucc else 0) =
                       (if i0' == j then f j.castSucc else 0) := by
            intro j
            by_cases hj : i0' = j
            · subst hj; simp
            · have h1 : (i0' == j) = false := beq_false_of_ne hj
              have h2 : (i0'.castSucc == j.castSucc) = false :=
                beq_false_of_ne (fun h => hj (Fin.ext (by have := congrArg Fin.val h; exact this)))
              simp [h1, h2]
          rw [finSum_congr hcast]
          exact ih (fun j => f j.castSucc) i0'
    have hterm : ∀ j, (if i == j then (1 : Cx K) else 0) * v j =
                 if i == j then v j else 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; simp [cx_one_mul]
      · have hb : (i == j) = false := beq_false_of_ne hij
        simp [hb, cx_zero_mul]
    rw [finSum_congr hterm]
    exact hgen n v i
  rw [hsum]
  exact Cx.conj_mul_self_re _


theorem quadFormRe_conj_mul {n : Nat} (A P : CMat K n) (v : CVec K n) :
    quadFormRe (cmatMul (cmatMul (cmatConjT A) P) A) v = quadFormRe P (cmatVec A v) := by
  unfold quadFormRe cmatMul cmatVec cmatConjT
  have hL : ∀ i, ((v i).conj * finSum n (fun j => finSum n (fun l => finSum n (fun k => (A k i).conj * P k l) * A l j) * v j)).re =
            (finSum n (fun j => finSum n (fun l => finSum n (fun k => (v i).conj * (((A k i).conj * P k l) * A l j * v j))))).re := by
    intro i; congr 1
    rw [cx_finSum_mul_left]
    apply finSum_congr; intro j
    rw [cx_finSum_mul_right, cx_finSum_mul_left]
    apply finSum_congr; intro l
    rw [cx_finSum_mul_right, cx_finSum_mul_right, cx_finSum_mul_left]
  have hR : ∀ k, (((finSum n (fun i => A k i * v i)).conj) * finSum n (fun l => P k l * finSum n (fun j => A l j * v j))).re =
            (finSum n (fun l => finSum n (fun j => finSum n (fun i => (v i).conj * (((A k i).conj * P k l) * A l j * v j))))).re := by
    intro k; congr 1
    rw [cx_finSum_conj, cx_finSum_mul_left]
    apply finSum_congr; intro l
    rw [cx_finSum_mul_right]
    rw [show (finSum n fun i => (A k i * v i).conj * (P k l * finSum n fun j => A l j * v j)) =
             finSum n (fun j => finSum n (fun i => (v i).conj * (((A k i).conj * P k l) * A l j * v j))) by
      have hi : ∀ i, (A k i * v i).conj * (P k l * finSum n fun j => A l j * v j) =
                     finSum n (fun j => (v i).conj * (((A k i).conj * P k l) * A l j * v j)) := by
        intro i
        rw [cx_finSum_mul_left, cx_finSum_mul_left]
        apply finSum_congr; intro j
        rw [cx_conj_mul]
        ac_rfl
      rw [finSum_congr hi, cx_finSum_swap]]
  rw [finSum_congr hL, finSum_congr hR]
  rw [← cx_finSum_re, ← cx_finSum_re]
  congr 1
  let f := fun (i j l k : Fin n) => (v i).conj * (((A k i).conj * P k l) * A l j * v j)
  change finSum n (fun i => finSum n (fun j => finSum n (fun l => finSum n (fun k => f i j l k)))) =
         finSum n (fun k => finSum n (fun l => finSum n (fun j => finSum n (fun i => f i j l k))))
  calc finSum n (fun i => finSum n (fun j => finSum n (fun l => finSum n (fun k => f i j l k))))
      = finSum n (fun j => finSum n (fun i => finSum n (fun l => finSum n (fun k => f i j l k)))) := cx_finSum_swap n n _
    _ = finSum n (fun j => finSum n (fun l => finSum n (fun i => finSum n (fun k => f i j l k)))) :=
          finSum_congr (fun j => cx_finSum_swap n n _)
    _ = finSum n (fun j => finSum n (fun l => finSum n (fun k => finSum n (fun i => f i j l k)))) :=
          finSum_congr (fun j => finSum_congr (fun l => cx_finSum_swap n n _))
    _ = finSum n (fun l => finSum n (fun j => finSum n (fun k => finSum n (fun i => f i j l k)))) := cx_finSum_swap n n _
    _ = finSum n (fun l => finSum n (fun k => finSum n (fun j => finSum n (fun i => f i j l k)))) :=
          finSum_congr (fun l => cx_finSum_swap n n _)
    _ = finSum n (fun k => finSum n (fun l => finSum n (fun j => finSum n (fun i => f i j l k)))) := cx_finSum_swap n n _


/-- Stein Stability Theorem:
    If `P - cP * I = L_P * diag(d_P) * L_P^*` (`0 ≤ d_P`) and
    `r0^2 * P - A^* P A = L_Q * diag(d_Q) * L_Q^*` (`0 ≤ d_Q`),
    then `cP * ||A^m v||^2 ≤ (r0^2)^m * Re(v^* P v)` for all `m` and `v`. -/
theorem stein_stability_bound {n : Nat} (A P : CMat K n) (r0 cP : K)
    (L_P L_Q : CMat K n) (d_P d_Q : Fin n → K)
    (hdP : ∀ k, 0 ≤ d_P k) (hdQ : ∀ k, 0 ≤ d_Q k)
    (hP_ldl : ∀ i j, cmatSub P (fun a b => if a == b then Cx.ofReal cP else 0) i j =
      finSum n (fun k => L_P i k * Cx.ofReal (d_P k) * (L_P j k).conj))
    (hStein_ldl : ∀ i j,
      cmatSub (fun a b => Cx.ofReal (r0 * r0) * P a b)
              (cmatMul (cmatMul (cmatConjT A) P) A) i j =
      finSum n (fun k => L_Q i k * Cx.ofReal (d_Q k) * (L_Q j k).conj)) :
    (∀ v, cP * cvecNormSq v ≤ quadFormRe P v) ∧
    (∀ v, quadFormRe P (cmatVec A v) ≤ (r0 * r0) * quadFormRe P v) ∧
    (∀ m v, cP * cvecNormSq (cmatPowVec A m v) ≤ powK (r0 * r0) m * quadFormRe P v) := by
  have hP_lb : ∀ v, cP * cvecNormSq v ≤ quadFormRe P v := by
    intro v
    have hnn := quadFormRe_nonneg_of_ldl _ L_P d_P v hP_ldl hdP
    have hsub := quadFormRe_sub P (fun a b : Fin n => if a == b then Cx.ofReal cP else 0) v
    have hid : quadFormRe (fun a b : Fin n => if a == b then Cx.ofReal cP else 0) v = cP * cvecNormSq v := by
      have heq : (fun a b : Fin n => if a == b then Cx.ofReal cP else (0 : Cx K)) =
                (fun a b : Fin n => Cx.ofReal cP * (if a == b then (1 : Cx K) else 0)) := by
        funext a b
        by_cases hab : a == b
        · simp [hab, cx_mul_one]
        · simp [hab, cx_mul_zero]
      rw [heq]
      have hsc := quadFormRe_scale cP (fun a b : Fin n => if a == b then (1 : Cx K) else 0) v
      rw [hsc, quadFormRe_id]
    rw [hsub, hid] at hnn
    have h1 := OrderedField.add_le_add_left 0 (quadFormRe P v - cP * cvecNormSq v) (cP * cvecNormSq v) hnn
    rw [add_zero, OrderedField.sub_eq_add_neg, OrderedField.add_comm (cP * cvecNormSq v),
        OrderedField.add_assoc, OrderedField.add_comm (- (cP * cvecNormSq v)),
        OrderedField.add_neg_cancel, add_zero] at h1
    exact h1
  have hstep : ∀ v, quadFormRe P (cmatVec A v) ≤ (r0 * r0) * quadFormRe P v := by
    intro v
    have hnn := quadFormRe_nonneg_of_ldl _ L_Q d_Q v hStein_ldl hdQ
    have hsub := quadFormRe_sub (fun a b => Cx.ofReal (r0 * r0) * P a b)
                   (cmatMul (cmatMul (cmatConjT A) P) A) v
    rw [hsub, quadFormRe_scale, quadFormRe_conj_mul] at hnn
    have h1 := OrderedField.add_le_add_left 0 ((r0 * r0) * quadFormRe P v - quadFormRe P (cmatVec A v))
                 (quadFormRe P (cmatVec A v)) hnn
    rw [add_zero, OrderedField.sub_eq_add_neg, OrderedField.add_comm (quadFormRe P (cmatVec A v)),
        OrderedField.add_assoc, OrderedField.add_comm (-quadFormRe P (cmatVec A v)),
        OrderedField.add_neg_cancel, add_zero] at h1
    exact h1
  refine ⟨hP_lb, hstep, ?_⟩
  intro m v
  have hiter : ∀ k, quadFormRe P (cmatPowVec A k v) ≤ powK (r0 * r0) k * quadFormRe P v := by
    intro k
    induction k with
    | zero =>
      change quadFormRe P v ≤ (1 : K) * quadFormRe P v
      rw [OrderedField.one_mul]
      exact OrderedField.le_refl _
    | succ k ih =>
      change quadFormRe P (cmatVec A (cmatPowVec A k v)) ≤ (powK (r0 * r0) k * (r0 * r0)) * quadFormRe P v
      have h1 := hstep (cmatPowVec A k v)
      have hr2 : 0 ≤ r0 * r0 := sq_nonneg r0
      have hdiff : 0 ≤ powK (r0 * r0) k * quadFormRe P v - quadFormRe P (cmatPowVec A k v) := by
        have := OrderedField.add_le_add_left (quadFormRe P (cmatPowVec A k v))
                  (powK (r0 * r0) k * quadFormRe P v) (-quadFormRe P (cmatPowVec A k v)) ih
        rw [OrderedField.add_comm (-_), OrderedField.add_neg_cancel,
            OrderedField.add_comm, ← OrderedField.sub_eq_add_neg] at this
        exact this
      have hm := OrderedField.mul_nonneg _ _ hr2 hdiff
      rw [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg,
          ← OrderedField.sub_eq_add_neg] at hm
      have h2 := OrderedField.add_le_add_left 0 _ ((r0 * r0) * quadFormRe P (cmatPowVec A k v)) hm
      rw [add_zero, OrderedField.sub_eq_add_neg, OrderedField.add_comm ((r0 * r0) * quadFormRe P (cmatPowVec A k v)),
          OrderedField.add_assoc, OrderedField.add_comm (-((r0 * r0) * quadFormRe P (cmatPowVec A k v))),
          OrderedField.add_neg_cancel, add_zero] at h2
      have hassoc : (r0 * r0) * (powK (r0 * r0) k * quadFormRe P v) =
                    (powK (r0 * r0) k * (r0 * r0)) * quadFormRe P v := by ac_rfl
      rw [hassoc] at h2
      exact OrderedField.le_trans _ _ _ h1 h2
  exact OrderedField.le_trans _ _ _ (hP_lb (cmatPowVec A m v)) (hiter m)


/-- Stein Exponential Lower Bound / Instability Theorem:
    If `P + CP * I = L_P * diag(d_P) * L_P^*` (`0 ≤ d_P`),
    `r0^2 * P - A^* P A = L_Q * diag(d_Q) * L_Q^*` (`0 ≤ d_Q`),
    and `quadFormRe P v0 < 0`, then
    `0 < -quadFormRe P v0` and
    `(-quadFormRe P v0) * (r0^2)^m ≤ CP * ||A^m v0||^2` for all `m`. -/
theorem stein_instability_bound {n : Nat} (A P : CMat K n) (r0 CP : K) (v0 : CVec K n)
    (L_P L_Q : CMat K n) (d_P d_Q : Fin n → K)
    (hdP : ∀ k, 0 ≤ d_P k) (hdQ : ∀ k, 0 ≤ d_Q k)
    (hP_lb : ∀ i j,
      cmatSub P (fun a b => if a == b then Cx.ofReal (-CP) else 0) i j =
      finSum n (fun k => L_P i k * Cx.ofReal (d_P k) * (L_P j k).conj))
    (hStein_ldl : ∀ i j,
      cmatSub (fun a b => Cx.ofReal (r0 * r0) * P a b)
              (cmatMul (cmatMul (cmatConjT A) P) A) i j =
      finSum n (fun k => L_Q i k * Cx.ofReal (d_Q k) * (L_Q j k).conj))
    (hv0 : quadFormRe P v0 < 0) :
    (0 < -quadFormRe P v0) ∧
    (∀ m, (-quadFormRe P v0) * powK (r0 * r0) m ≤ CP * cvecNormSq (cmatPowVec A m v0)) := by
  have hE0 : 0 < -quadFormRe P v0 := pos_of_lt_zero _ hv0
  have hE_ub : ∀ v, -quadFormRe P v ≤ CP * cvecNormSq v := by
    intro v
    have hnn := quadFormRe_nonneg_of_ldl _ L_P d_P v hP_lb hdP
    have hsub := quadFormRe_sub P (fun a b : Fin n => if a == b then Cx.ofReal (-CP) else 0) v
    rw [hsub] at hnn
    have hid : quadFormRe (fun a b : Fin n => if a == b then Cx.ofReal (-CP) else (0 : Cx K)) v =
               (-CP) * cvecNormSq v := by
      have heq : (fun a b : Fin n => if a == b then Cx.ofReal (-CP) else (0 : Cx K)) =
                (fun a b : Fin n => Cx.ofReal (-CP) * (if a == b then (1 : Cx K) else 0)) := by
        funext a b
        by_cases hab : a == b
        · simp [hab, cx_mul_one]
        · simp [hab, cx_mul_zero]
      rw [heq]
      have hsc := quadFormRe_scale (-CP) (fun a b : Fin n => if a == b then (1 : Cx K) else 0) v
      rw [hsc, quadFormRe_id]
    rw [hid, OrderedField.sub_eq_add_neg, neg_mul, neg_neg] at hnn
    have h1 := OrderedField.add_le_add_left 0 (quadFormRe P v + CP * cvecNormSq v) (-quadFormRe P v) hnn
    rw [add_zero, ← OrderedField.add_assoc, OrderedField.add_comm (-quadFormRe P v) (quadFormRe P v),
        OrderedField.add_neg_cancel, OrderedField.zero_add] at h1
    exact h1
  have hstep : ∀ v, (r0 * r0) * (-quadFormRe P v) ≤ -quadFormRe P (cmatVec A v) := by
    intro v
    have hnn := quadFormRe_nonneg_of_ldl _ L_Q d_Q v hStein_ldl hdQ
    have hsub := quadFormRe_sub (fun a b => Cx.ofReal (r0 * r0) * P a b)
                   (cmatMul (cmatMul (cmatConjT A) P) A) v
    rw [hsub, quadFormRe_scale, quadFormRe_conj_mul] at hnn
    have h1 := OrderedField.add_le_add_left 0 ((r0 * r0) * quadFormRe P v - quadFormRe P (cmatVec A v))
                 (-((r0 * r0) * quadFormRe P v)) hnn
    rw [add_zero, OrderedField.sub_eq_add_neg, ← OrderedField.add_assoc,
        OrderedField.add_comm (-((r0 * r0) * quadFormRe P v)),
        OrderedField.add_neg_cancel, OrderedField.zero_add, ← mul_neg] at h1
    exact h1
  refine ⟨hE0, ?_⟩
  intro m
  have hiter : (-quadFormRe P v0) * powK (r0 * r0) m ≤ -quadFormRe P (cmatPowVec A m v0) := by
    induction m with
    | zero =>
      change (-quadFormRe P v0) * 1 ≤ -quadFormRe P v0
      rw [mul_one]
      exact OrderedField.le_refl _
    | succ m ih =>
      change (-quadFormRe P v0) * (powK (r0 * r0) m * (r0 * r0)) ≤ -quadFormRe P (cmatVec A (cmatPowVec A m v0))
      have hr2 : 0 ≤ r0 * r0 := sq_nonneg r0
      have hdiff : 0 ≤ -quadFormRe P (cmatPowVec A m v0) - (-quadFormRe P v0) * powK (r0 * r0) m := by
        have := OrderedField.add_le_add_left ((-quadFormRe P v0) * powK (r0 * r0) m)
                  (-quadFormRe P (cmatPowVec A m v0)) (-((-quadFormRe P v0) * powK (r0 * r0) m)) ih
        rw [OrderedField.add_comm (-_), OrderedField.add_neg_cancel,
            OrderedField.add_comm, ← OrderedField.sub_eq_add_neg] at this
        exact this
      have hm := OrderedField.mul_nonneg _ _ hr2 hdiff
      rw [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg] at hm
      have h2 := OrderedField.add_le_add_left 0 _ ((r0 * r0) * ((-quadFormRe P v0) * powK (r0 * r0) m)) hm
      rw [add_zero, mul_neg (r0 * r0) ((-quadFormRe P v0) * powK (r0 * r0) m),
          OrderedField.add_comm (-(r0 * r0 * quadFormRe P (cmatPowVec A m v0))),
          ← OrderedField.add_assoc, OrderedField.add_neg_cancel,
          OrderedField.zero_add, ← mul_neg] at h2
      have hassoc : (r0 * r0) * ((-quadFormRe P v0) * powK (r0 * r0) m) =
                    (-quadFormRe P v0) * (powK (r0 * r0) m * (r0 * r0)) := by ac_rfl
      rw [hassoc] at h2
      exact OrderedField.le_trans _ _ _ h2 (hstep (cmatPowVec A m v0))
  exact OrderedField.le_trans _ _ _ hiter (hE_ub (cmatPowVec A m v0))


end ComplexMatrixLemmas


/-! ## QRat -> RatQ Lifting for Decidable Certificate Verification -/


abbrev CQRat := Cx QRat
abbrev CQMat (n : Nat) := Fin n → Fin n → CQRat
abbrev CQVec (n : Nat) := Fin n → CQRat


def liftCx (z : CQRat) : Cx RatQ := ⟨RatQ.mk z.re, RatQ.mk z.im⟩
def liftMat {n : Nat} (A : CQMat n) : CMat RatQ n := fun i j => liftCx (A i j)
def liftVec {n : Nat} (v : CQVec n) : CVec RatQ n := fun i => liftCx (v i)


def cqmatMul {n : Nat} (A B : CQMat n) : CQMat n :=
  fun i j => finSum n (fun k => A i k * B k j)


def cqmatConjT {n : Nat} (A : CQMat n) : CQMat n :=
  fun i j => (A j i).conj


def cqmatSub {n : Nat} (A B : CQMat n) : CQMat n :=
  fun i j => A i j - B i j


def cqquadFormRe {n : Nat} (P : CQMat n) (v : CQVec n) : QRat :=
  finSum n (fun i => ((v i).conj * finSum n (fun j => P i j * v j)).re)


theorem liftCx_zero : liftCx (0 : CQRat) = (0 : Cx RatQ) := rfl
theorem liftCx_one : liftCx (1 : CQRat) = (1 : Cx RatQ) := rfl
theorem liftCx_ofReal (r : QRat) : liftCx (Cx.ofReal r) = Cx.ofReal (RatQ.mk r) := rfl
theorem liftCx_add (a b : CQRat) : liftCx (a + b) = liftCx a + liftCx b := rfl
theorem liftCx_sub (a b : CQRat) : liftCx (a - b) = liftCx a - liftCx b := rfl
theorem liftCx_mul (a b : CQRat) : liftCx (a * b) = liftCx a * liftCx b := rfl
theorem liftCx_conj (a : CQRat) : liftCx a.conj = (liftCx a).conj := rfl


theorem liftCx_finSum (n : Nat) (f : Fin n → CQRat) :
    liftCx (finSum n f) = finSum n (fun i => liftCx (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change liftCx (finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩) =
           finSum n (fun i => liftCx (f i.castSucc)) + liftCx (f ⟨n, Nat.lt_succ_self n⟩)
    rw [liftCx_add, ih]


theorem liftQRat_finSum (n : Nat) (f : Fin n → QRat) :
    RatQ.mk (finSum n f) = finSum n (fun i => RatQ.mk (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change RatQ.mk (finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩) =
           finSum n (fun i => RatQ.mk (f i.castSucc)) + RatQ.mk (f ⟨n, Nat.lt_succ_self n⟩)
    rw [← ih]
    rfl


theorem liftMat_cmatMul {n : Nat} (A B : CQMat n) :
    liftMat (cqmatMul A B) = cmatMul (liftMat A) (liftMat B) := by
  funext i j
  unfold liftMat cqmatMul cmatMul
  rw [liftCx_finSum]
  apply finSum_congr; intro k
  rw [liftCx_mul]


theorem liftMat_cmatConjT {n : Nat} (A : CQMat n) :
    liftMat (cqmatConjT A) = cmatConjT (liftMat A) := by
  funext i j; rfl


theorem liftMat_cmatSub {n : Nat} (A B : CQMat n) :
    liftMat (cqmatSub A B) = cmatSub (liftMat A) (liftMat B) := by
  funext i j; rfl


theorem liftVec_quadFormRe {n : Nat} (P : CQMat n) (v : CQVec n) :
    RatQ.mk (cqquadFormRe P v) = quadFormRe (liftMat P) (liftVec v) := by
  unfold cqquadFormRe quadFormRe cmatVec
  rw [liftQRat_finSum]
  apply finSum_congr; intro i
  have h : liftCx ((v i).conj * finSum n (fun j => P i j * v j)) =
           (liftVec v i).conj * finSum n (fun j => liftMat P i j * liftVec v j) := by
    rw [liftCx_mul, liftCx_conj, liftCx_finSum]
    rfl
  exact congrArg Cx.re h




/-! ## GCD-free raw rational matrix arithmetic for fast kernel `decide` -/


def rawNeg (a : QRat) : QRat := ⟨-a.num, a.den, a.den_pos⟩


def rawAdd (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩


def rawSub (a b : QRat) : QRat := rawAdd a (rawNeg b)


def rawMul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩


theorem ratQ_mk_rawNeg (a : QRat) : RatQ.mk (rawNeg a) = -RatQ.mk a := by
  rw [RatQ.mk_neg]
  apply RatQ.lift_eqv
  change (-a.num) * ((-a).den : Int) = (-a).num * (a.den : Int)
  have h : (-a).num * (a.den : Int) = (-a.num) * ((-a).den : Int) := by
    change (QRat.neg a).num * (a.den : Int) = (-a.num) * ((QRat.neg a).den : Int)
    rfl
  exact h.symm


theorem ratQ_mk_rawAdd (a b : QRat) : RatQ.mk (rawAdd a b) = RatQ.mk a + RatQ.mk b := by
  rw [RatQ.mk_add]
  apply RatQ.lift_eqv
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a + b).den : Int) =
         (a + b).num * ((a.den * b.den : Nat) : Int)
  rw [Int.natCast_mul]
  exact (QRat.add_eqv_raw a b).symm


theorem ratQ_mk_rawSub (a b : QRat) : RatQ.mk (rawSub a b) = RatQ.mk a - RatQ.mk b := by
  unfold rawSub
  rw [ratQ_mk_rawAdd, ratQ_mk_rawNeg]
  exact (OrderedField.sub_eq_add_neg (RatQ.mk a) (RatQ.mk b)).symm


theorem ratQ_mk_rawMul (a b : QRat) : RatQ.mk (rawMul a b) = RatQ.mk a * RatQ.mk b := by
  rw [RatQ.mk_mul]
  apply RatQ.lift_eqv
  change (a.num * b.num) * ((a * b).den : Int) = (a * b).num * ((a.den * b.den : Nat) : Int)
  rw [Int.natCast_mul]
  exact (QRat.mul_eqv_raw a b).symm


def rawCxAdd (a b : CQRat) : CQRat := ⟨rawAdd a.re b.re, rawAdd a.im b.im⟩
def rawCxSub (a b : CQRat) : CQRat := ⟨rawSub a.re b.re, rawSub a.im b.im⟩
def rawCxMul (a b : CQRat) : CQRat :=
  ⟨rawSub (rawMul a.re b.re) (rawMul a.im b.im),
   rawAdd (rawMul a.re b.im) (rawMul a.im b.re)⟩


def rawCxFinSum : (n : Nat) → (Fin n → CQRat) → CQRat
  | 0, _ => 0
  | n + 1, f => rawCxAdd (rawCxFinSum n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)


def rawCQMatMul {n : Nat} (A B : CQMat n) : CQMat n :=
  fun i j => rawCxFinSum n (fun k => rawCxMul (A i k) (B k j))


def rawCQMatSub {n : Nat} (A B : CQMat n) : CQMat n :=
  fun i j => rawCxSub (A i j) (B i j)


def rawEqv (a b : CQRat) : Bool :=
  (a.re.num * (b.re.den : Int) == b.re.num * (a.re.den : Int)) &&
  (a.im.num * (b.im.den : Int) == b.im.num * (a.im.den : Int))


theorem liftCx_rawCxAdd (a b : CQRat) : liftCx (rawCxAdd a b) = liftCx a + liftCx b := by
  unfold liftCx rawCxAdd
  change Cx.mk (RatQ.mk (rawAdd a.re b.re)) (RatQ.mk (rawAdd a.im b.im)) =
         Cx.mk (RatQ.mk a.re + RatQ.mk b.re) (RatQ.mk a.im + RatQ.mk b.im)
  rw [ratQ_mk_rawAdd, ratQ_mk_rawAdd]


theorem liftCx_rawCxSub (a b : CQRat) : liftCx (rawCxSub a b) = liftCx a - liftCx b := by
  unfold liftCx rawCxSub
  change Cx.mk (RatQ.mk (rawSub a.re b.re)) (RatQ.mk (rawSub a.im b.im)) =
         Cx.mk (RatQ.mk a.re - RatQ.mk b.re) (RatQ.mk a.im - RatQ.mk b.im)
  rw [ratQ_mk_rawSub, ratQ_mk_rawSub]


theorem liftCx_rawCxMul (a b : CQRat) : liftCx (rawCxMul a b) = liftCx a * liftCx b := by
  unfold liftCx rawCxMul
  change Cx.mk (RatQ.mk (rawSub (rawMul a.re b.re) (rawMul a.im b.im)))
               (RatQ.mk (rawAdd (rawMul a.re b.im) (rawMul a.im b.re))) =
         Cx.mk (RatQ.mk a.re * RatQ.mk b.re - RatQ.mk a.im * RatQ.mk b.im)
               (RatQ.mk a.re * RatQ.mk b.im + RatQ.mk a.im * RatQ.mk b.re)
  rw [ratQ_mk_rawSub, ratQ_mk_rawAdd, ratQ_mk_rawMul, ratQ_mk_rawMul, ratQ_mk_rawMul, ratQ_mk_rawMul]


theorem liftCx_rawCxFinSum (n : Nat) (f : Fin n → CQRat) :
    liftCx (rawCxFinSum n f) = finSum n (fun i => liftCx (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change liftCx (rawCxAdd (rawCxFinSum n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)) =
           finSum n (fun i => liftCx (f i.castSucc)) + liftCx (f ⟨n, Nat.lt_succ_self n⟩)
    rw [liftCx_rawCxAdd, ih]


theorem liftCx_eq_of_rawEqv {a b : CQRat} (h : rawEqv a b = true) :
    liftCx a = liftCx b := by
  unfold rawEqv at h
  have hre : a.re.num * (b.re.den : Int) = b.re.num * (a.re.den : Int) := by
    cases h1 : (a.re.num * (b.re.den : Int) == b.re.num * (a.re.den : Int)) <;> simp_all
  have him : a.im.num * (b.im.den : Int) = b.im.num * (a.im.den : Int) := by
    cases h2 : (a.im.num * (b.im.den : Int) == b.im.num * (a.im.den : Int)) <;> simp_all
  have h1 : RatQ.mk a.re = RatQ.mk b.re := RatQ.lift_eqv hre
  have h2 : RatQ.mk a.im = RatQ.mk b.im := RatQ.lift_eqv him
  unfold liftCx
  rw [h1, h2]




def rawFinSumQRat : (n : Nat) → (Fin n → QRat) → QRat
  | 0, _ => 0
  | n + 1, f => rawAdd (rawFinSumQRat n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)


theorem liftQRat_rawFinSumQRat (n : Nat) (f : Fin n → QRat) :
    RatQ.mk (rawFinSumQRat n f) = finSum n (fun i => RatQ.mk (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change RatQ.mk (rawAdd (rawFinSumQRat n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)) =
           finSum n (fun i => RatQ.mk (f i.castSucc)) + RatQ.mk (f ⟨n, Nat.lt_succ_self n⟩)
    rw [ratQ_mk_rawAdd, ih]


def rawQuadFormRe {n : Nat} (P : CQMat n) (v : CQVec n) : QRat :=
  rawFinSumQRat n (fun i => (rawCxMul (v i).conj (rawCxFinSum n (fun j => rawCxMul (P i j) (v j)))).re)


theorem liftVec_rawQuadFormRe {n : Nat} (P : CQMat n) (v : CQVec n) :
    RatQ.mk (rawQuadFormRe P v) = quadFormRe (liftMat P) (liftVec v) := by
  unfold rawQuadFormRe quadFormRe cmatVec
  rw [liftQRat_rawFinSumQRat]
  apply finSum_congr; intro i
  have h : liftCx (rawCxMul (v i).conj (rawCxFinSum n (fun j => rawCxMul (P i j) (v j)))) =
           (liftVec v i).conj * finSum n (fun j => liftMat P i j * liftVec v j) := by
    rw [liftCx_rawCxMul, liftCx_rawCxFinSum]
    change (liftVec v i).conj * finSum n (fun j => liftCx (rawCxMul (P i j) (v j))) = _
    simp only [liftCx_rawCxMul]; rfl
  exact congrArg Cx.re h


end PTRTStability