import AlonDefant.RatLinAlg

/-!
# Tensor Embedding, Determinant Pairing, and Orthogonality Quotient Bound

Implements Section 2 of the paper:
- `wordVec d x ∈ Vec (2^d)` representing `⨂_i (1, x_i)`
- Nondegenerate determinant pairing `detPair d` with `detPair d (wordVec d x) (wordVec d y) = ∏_i (y_i - x_i)`
- Orthogonality quotient bound: `|U| + 2 * rank(L) ≤ 2^d`
- Linear independence of canonical 0/1 mask tensors `wordVec d (maskWord d m)` via upper-triangularity
-/

namespace AlonDefant

abbrev Word (d : Nat) := Fin d → Nat

def wordTail {d : Nat} (x : Word (d + 1)) : Word d :=
  fun i => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def wordCons {d : Nat} (a : Nat) (x : Word d) : Word (d + 1) :=
  fun i => if h : i.val = 0 then a else x ⟨i.val - 1, by have := i.isLt; omega⟩

@[simp] theorem wordCons_zero {d : Nat} (a : Nat) (x : Word d) :
    wordCons a x ⟨0, Nat.zero_lt_succ d⟩ = a := rfl

@[simp] theorem wordTail_wordCons {d : Nat} (a : Nat) (x : Word d) :
    wordTail (wordCons a x) = x := by
  funext i; simp [wordTail, wordCons]

theorem pow_two_succ (d : Nat) : 2 ^ (d + 1) = 2 * 2 ^ d := by
  rw [Nat.pow_succ, Nat.mul_comm]

/-! ### Recursive slices of `Vec (2^(d+1))` -/

def slice0 {d : Nat} (a : Vec (2 ^ (d + 1))) : Vec (2 ^ d) :=
  fun q => a ⟨2 * q.val, by rw [pow_two_succ]; omega⟩

def slice1 {d : Nat} (a : Vec (2 ^ (d + 1))) : Vec (2 ^ d) :=
  fun q => a ⟨2 * q.val + 1, by rw [pow_two_succ]; omega⟩

def unslice {d : Nat} (a0 a1 : Vec (2 ^ d)) : Vec (2 ^ (d + 1)) :=
  fun m =>
    if m.val % 2 = 0 then a0 ⟨m.val / 2, by have h : m.val < 2 * 2 ^ d := pow_two_succ d ▸ m.isLt; omega⟩
    else a1 ⟨m.val / 2, by have h : m.val < 2 * 2 ^ d := pow_two_succ d ▸ m.isLt; omega⟩

@[simp] theorem slice0_unslice {d : Nat} (a0 a1 : Vec (2 ^ d)) :
    slice0 (unslice a0 a1) = a0 := by
  funext q
  simp only [slice0, unslice]
  have hmod : (2 * q.val) % 2 = 0 := by omega
  simp only [hmod, ↓reduceIte]
  congr 1; apply Fin.ext; simp

@[simp] theorem slice1_unslice {d : Nat} (a0 a1 : Vec (2 ^ d)) :
    slice1 (unslice a0 a1) = a1 := by
  funext q
  simp only [slice1, unslice]
  have hmod : (2 * q.val + 1) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceIte]
  congr 1; apply Fin.ext; simp; omega

theorem vec_eq_of_slices {d : Nat} {a b : Vec (2 ^ (d + 1))}
    (h0 : slice0 a = slice0 b) (h1 : slice1 a = slice1 b) : a = b := by
  funext m
  by_cases hm : m.val % 2 = 0
  · have hq : m.val / 2 < 2 ^ d := by have h : m.val < 2 * 2 ^ d := pow_two_succ d ▸ m.isLt; omega
    have h := congrFun h0 ⟨m.val / 2, hq⟩
    simp only [slice0] at h
    have heq : (⟨2 * (m.val / 2), Nat.lt_of_lt_of_eq (by omega : 2 * (m.val / 2) < 2 * 2 ^ d) (pow_two_succ d).symm⟩ : Fin (2 ^ (d + 1))) = m := by
      apply Fin.ext; simp; omega
    rwa [heq] at h
  · have hq : m.val / 2 < 2 ^ d := by have h : m.val < 2 * 2 ^ d := pow_two_succ d ▸ m.isLt; omega
    have h := congrFun h1 ⟨m.val / 2, hq⟩
    simp only [slice1] at h
    have heq : (⟨2 * (m.val / 2) + 1, Nat.lt_of_lt_of_eq (by omega : 2 * (m.val / 2) + 1 < 2 * 2 ^ d) (pow_two_succ d).symm⟩ : Fin (2 ^ (d + 1))) = m := by
      apply Fin.ext; simp; omega
    rwa [heq] at h

@[simp] theorem slice0_vzero {d : Nat} : slice0 (vzero : Vec (2 ^ (d + 1))) = vzero := rfl
@[simp] theorem slice1_vzero {d : Nat} : slice1 (vzero : Vec (2 ^ (d + 1))) = vzero := rfl
@[simp] theorem slice0_vadd {d : Nat} (u v : Vec (2 ^ (d + 1))) :
    slice0 (vadd u v) = vadd (slice0 u) (slice0 v) := rfl
@[simp] theorem slice1_vadd {d : Nat} (u v : Vec (2 ^ (d + 1))) :
    slice1 (vadd u v) = vadd (slice1 u) (slice1 v) := rfl
@[simp] theorem slice0_vsmul {d : Nat} (c : Rat) (u : Vec (2 ^ (d + 1))) :
    slice0 (vsmul c u) = vsmul c (slice0 u) := rfl
@[simp] theorem slice1_vsmul {d : Nat} (c : Rat) (u : Vec (2 ^ (d + 1))) :
    slice1 (vsmul c u) = vsmul c (slice1 u) := rfl

theorem slice0_linComb {d : Nat} :
    (S : List (Vec (2 ^ (d + 1)))) → (c : Fin S.length → Rat) →
    slice0 (linComb S c) = linComb (S.map slice0) (fun i => c ⟨i.val, by simpa using i.isLt⟩)
  | [], _ => rfl
  | v :: vs, c => by
    change vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) (slice0 v))
      (slice0 (linComb vs (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) =
      vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) (slice0 v))
      (linComb (vs.map slice0) (fun i => c ⟨i.val + 1, by have := i.isLt; simp only [List.length_map, List.length_cons] at this ⊢; omega⟩))
    rw [slice0_linComb vs]

theorem slice1_linComb {d : Nat} :
    (S : List (Vec (2 ^ (d + 1)))) → (c : Fin S.length → Rat) →
    slice1 (linComb S c) = linComb (S.map slice1) (fun i => c ⟨i.val, by simpa using i.isLt⟩)
  | [], _ => rfl
  | v :: vs, c => by
    change vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) (slice1 v))
      (slice1 (linComb vs (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))) =
      vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) (slice1 v))
      (linComb (vs.map slice1) (fun i => c ⟨i.val + 1, by have := i.isLt; simp only [List.length_map, List.length_cons] at this ⊢; omega⟩))
    rw [slice1_linComb vs]

/-! ### Tensor embedding `wordVec` and determinant pairing `detPair` -/

def wordVec : (d : Nat) → Word d → Vec (2 ^ d)
  | 0, _ => fun _ => 1
  | d + 1, x =>
    unslice (wordVec d (wordTail x)) (vsmul (x ⟨0, Nat.zero_lt_succ d⟩ : Rat) (wordVec d (wordTail x)))

@[simp] theorem slice0_wordVec {d : Nat} (x : Word (d + 1)) :
    slice0 (wordVec (d + 1) x) = wordVec d (wordTail x) := by
  simp [wordVec]

@[simp] theorem slice1_wordVec {d : Nat} (x : Word (d + 1)) :
    slice1 (wordVec (d + 1) x) = vsmul (x ⟨0, Nat.zero_lt_succ d⟩ : Rat) (wordVec d (wordTail x)) := by
  simp [wordVec]

def detPair : (d : Nat) → Vec (2 ^ d) → Vec (2 ^ d) → Rat
  | 0, a, b => a ⟨0, by decide⟩ * b ⟨0, by decide⟩
  | d + 1, a, b => detPair d (slice0 a) (slice1 b) - detPair d (slice1 a) (slice0 b)

theorem detPair_add_left : (d : Nat) → (u v w : Vec (2 ^ d)) →
    detPair d (vadd u v) w = detPair d u w + detPair d v w
  | 0, u, v, w => by simp [detPair, Rat.add_mul]
  | d + 1, u, v, w => by
    simp only [detPair, slice0_vadd, slice1_vadd, detPair_add_left d]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
    rw [Rat.add_assoc, ← Rat.add_assoc (detPair d (slice0 v) (slice1 w)),
        Rat.add_comm (detPair d (slice0 v) (slice1 w)) (-detPair d (slice1 u) (slice0 w)),
        Rat.add_assoc, ← Rat.add_assoc]

theorem detPair_smul_left : (d : Nat) → (c : Rat) → (u w : Vec (2 ^ d)) →
    detPair d (vsmul c u) w = c * detPair d u w
  | 0, c, u, w => by simp [detPair, Rat.mul_assoc]
  | d + 1, c, u, w => by
    simp only [detPair, slice0_vsmul, slice1_vsmul, detPair_smul_left d]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

theorem detPair_add_right : (d : Nat) → (u v w : Vec (2 ^ d)) →
    detPair d u (vadd v w) = detPair d u v + detPair d u w
  | 0, u, v, w => by simp [detPair, Rat.mul_add]
  | d + 1, u, v, w => by
    simp only [detPair, slice0_vadd, slice1_vadd, detPair_add_right d]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
    rw [Rat.add_assoc, ← Rat.add_assoc (detPair d (slice0 u) (slice1 w)),
        Rat.add_comm (detPair d (slice0 u) (slice1 w)) (-detPair d (slice1 u) (slice0 v)),
        Rat.add_assoc, ← Rat.add_assoc]

theorem detPair_smul_right : (d : Nat) → (c : Rat) → (u v : Vec (2 ^ d)) →
    detPair d u (vsmul c v) = c * detPair d u v
  | 0, c, u, v => by
    simp only [detPair, vsmul_apply]
    rw [← Rat.mul_assoc, Rat.mul_comm (u _) c, Rat.mul_assoc]
  | d + 1, c, u, v => by
    simp only [detPair, slice0_vsmul, slice1_vsmul, detPair_smul_right d]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]

theorem detPair_zero_right : (d : Nat) → (u : Vec (2 ^ d)) → detPair d u vzero = 0
  | d, u => by
    have := detPair_smul_right d 0 u vzero
    simpa [vsmul_zero, Rat.zero_mul] using this

theorem detPair_nondeg_left : (d : Nat) → (u : Vec (2 ^ d)) →
    (∀ w, detPair d u w = 0) → u = vzero
  | 0, u, h => by
    funext i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    have h1 := h (fun _ => 1)
    simpa [detPair, Rat.mul_one] using h1
  | d + 1, u, h => by
    apply vec_eq_of_slices
    · apply detPair_nondeg_left d (slice0 u)
      intro c
      have hc := h (unslice vzero c)
      simp only [detPair, slice0_unslice, slice1_unslice, detPair_zero_right d,
        Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at hc
      exact hc
    · apply detPair_nondeg_left d (slice1 u)
      intro c
      have hc := h (unslice c vzero)
      simp only [detPair, slice0_unslice, slice1_unslice, detPair_zero_right d,
        Rat.sub_eq_add_neg, Rat.zero_add] at hc
      have := congrArg (fun t => -t) hc
      simpa [Rat.neg_neg, Rat.neg_zero] using this

def detBilinear (d : Nat) : NondegBilinear (2 ^ d) where
  pair := detPair d
  add_left := detPair_add_left d
  smul_left := detPair_smul_left d
  add_right := detPair_add_right d
  smul_right := detPair_smul_right d
  nondeg_left := detPair_nondeg_left d

/-! ### Product formula `detPair d (wordVec d x) (wordVec d y) = ∏_i (y_i - x_i)` -/

def wordDiffProd : (d : Nat) → Word d → Word d → Rat
  | 0, _, _ => 1
  | d + 1, x, y =>
    ((y ⟨0, Nat.zero_lt_succ d⟩ : Rat) - (x ⟨0, Nat.zero_lt_succ d⟩ : Rat)) *
      wordDiffProd d (wordTail x) (wordTail y)

theorem detPair_wordVec : (d : Nat) → (x y : Word d) →
    detPair d (wordVec d x) (wordVec d y) = wordDiffProd d x y
  | 0, _, _ => by simp [detPair, wordVec, wordDiffProd]
  | d + 1, x, y => by
    simp only [detPair, slice0_wordVec, slice1_wordVec, detPair_smul_right, detPair_smul_left,
      detPair_wordVec d, wordDiffProd]
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

private theorem rat_natCast_sub_ne_zero {a b : Nat} (h : a ≠ b) : (b : Rat) - (a : Rat) ≠ 0 := by
  intro heq
  have hab : (b : Rat) = (a : Rat) := by
    have := congrArg (fun t => t + (a : Rat)) heq
    rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at this
    exact this
  have : b = a := by
    have hnum := congrArg Rat.num hab
    simp at hnum
    omega
  exact h this.symm

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have := congrArg (fun t => a⁻¹ * t) h
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ ha, Rat.one_mul, Rat.mul_zero] at this
  exact hb this

theorem wordDiffProd_ne_zero_iff : (d : Nat) → (x y : Word d) →
    (wordDiffProd d x y ≠ 0 ↔ ∀ i : Fin d, x i ≠ y i)
  | 0, _, _ => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; simp [wordDiffProd]
  | d + 1, x, y => by
    simp only [wordDiffProd]
    constructor
    · intro hne i
      cases i with
      | mk idx hidx =>
        cases idx with
        | zero =>
          intro h0
          apply hne
          rw [h0, Rat.sub_self, Rat.zero_mul]
        | succ k =>
          have htail : wordDiffProd d (wordTail x) (wordTail y) ≠ 0 := by
            intro ht; apply hne; rw [ht, Rat.mul_zero]
          exact (wordDiffProd_ne_zero_iff d (wordTail x) (wordTail y)).mp htail
            ⟨k, Nat.lt_of_succ_lt_succ hidx⟩
    · intro hall
      apply rat_mul_ne_zero
      · exact rat_natCast_sub_ne_zero (hall ⟨0, Nat.zero_lt_succ d⟩)
      · exact (wordDiffProd_ne_zero_iff d (wordTail x) (wordTail y)).mpr
          (fun i => hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem detPair_wordVec_ne_zero_iff {d : Nat} (x y : Word d) :
    detPair d (wordVec d x) (wordVec d y) ≠ 0 ↔ ∀ i : Fin d, x i ≠ y i := by
  rw [detPair_wordVec]
  exact wordDiffProd_ne_zero_iff d x y

theorem detPair_wordVec_eq_zero_of_agree {d : Nat} {x y : Word d} (h : ∃ i : Fin d, x i = y i) :
    detPair d (wordVec d x) (wordVec d y) = 0 := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨i, hi⟩ := h
  exact (detPair_wordVec_ne_zero_iff x y).mp hne i hi

/-! ### Orthogonality Quotient Bound: `|U| + 2 * rank(L) ≤ 2^d` -/

theorem orthogonality_quotient_bound {d : Nat}
    (L_words U_words P_words : List (Word d))
    (hlen : U_words.length = P_words.length)
    (hL_indep : ∀ x ∈ L_words, ∀ y ∈ L_words, ∃ i, x i = y i)
    (hLU : ∀ x ∈ L_words, ∀ u ∈ U_words, ∃ i, x i = u i)
    (hLP : ∀ x ∈ L_words, ∀ p ∈ P_words, ∃ i, x i = p i)
    (hUP : ∀ (k : Fin U_words.length) (j : Fin P_words.length),
      (∀ i, U_words[k.val] i ≠ P_words[j.val] i) ↔ k.val = j.val) :
    U_words.length + 2 * rank (L_words.map (wordVec d)) ≤ 2 ^ d := by
  obtain ⟨B, hBi, hBs, hBsub⟩ := exists_basis (L_words.map (wordVec d))
  have hBrank : rank (L_words.map (wordVec d)) = B.length :=
    rank_eq_of_hasRank ⟨B, hBi, hBs, rfl⟩
  rw [hBrank]
  let U_vecs := U_words.map (wordVec d)
  let Z := B ++ U_vecs
  have horth : ∀ b ∈ B, ∀ z ∈ Z, (detBilinear d).pair b z = 0 := by
    intro b hb z hz
    obtain ⟨xb, hxb, rfl⟩ := List.mem_map.mp (hBsub b hb)
    rcases List.mem_append.mp hz with hzB | hzU
    · obtain ⟨xz, hxz, rfl⟩ := List.mem_map.mp (hBsub z hzB)
      exact detPair_wordVec_eq_zero_of_agree (hL_indep xb hxb xz hxz)
    · obtain ⟨xu, hxu, rfl⟩ := List.mem_map.mp hzU
      exact detPair_wordVec_eq_zero_of_agree (hLU xb hxb xu hxu)
  have hZ : LinIndep Z := by
    intro c hc
    rw [linComb_append] at hc
    let a : Fin B.length → Rat := fun i => c ⟨i.val, by simp only [Z, List.length_append]; omega⟩
    let b : Fin U_vecs.length → Rat := fun j => c ⟨B.length + j.val, by simp only [Z, List.length_append]; omega⟩
    have hb : ∀ j : Fin U_vecs.length, b j = 0 := by
      intro j
      have hjP : j.val < P_words.length := by
        have := j.isLt; simp only [U_vecs, List.length_map] at this; omega
      let pj := P_words[j.val]'hjP
      have hpair := congrArg (fun v => (detBilinear d).pair v (wordVec d pj)) hc
      rw [(detBilinear d).zero_left, (detBilinear d).add_left] at hpair
      have ha0 : (detBilinear d).pair (linComb B a) (wordVec d pj) = 0 := by
        apply (detBilinear d).linComb_left_eq_zero
        intro s hs
        obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp (hBsub s hs)
        exact detPair_wordVec_eq_zero_of_agree (hLP xs hxs pj (List.getElem_mem _))
      rw [ha0, Rat.zero_add] at hpair
      obtain ⟨b', hb'⟩ := linComb_eraseIdx_split U_vecs j b
      rw [hb', (detBilinear d).add_left, (detBilinear d).smul_left] at hpair
      have hUlen : U_vecs.length = U_words.length := List.length_map _
      have hrest0 : (detBilinear d).pair (linComb (U_vecs.eraseIdx j.val) b') (wordVec d pj) = 0 := by
        apply (detBilinear d).linComb_left_eq_zero
        intro s hs
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hs
        have hlenE : (U_vecs.eraseIdx j.val).length = U_vecs.length - 1 := by
          simp [List.length_eraseIdx, j.isLt]
        by_cases hmj : m < j.val
        · have heq : (U_vecs.eraseIdx j.val)[m]'hm = U_vecs[m]'(by omega) :=
            List.getElem_eraseIdx_of_lt hm hmj
          rw [heq]
          have hmU : m < U_words.length := by omega
          have : U_vecs[m]'(by omega) = wordVec d U_words[m] := by simp [U_vecs]
          rw [this]
          apply Classical.byContradiction
          intro hne
          have hiff : m = j.val := (hUP ⟨m, hmU⟩ ⟨j.val, hjP⟩).mp ((detPair_wordVec_ne_zero_iff _ _).mp hne)
          omega
        · have heq : (U_vecs.eraseIdx j.val)[m]'hm = U_vecs[m + 1]'(by omega) :=
            List.getElem_eraseIdx_of_ge hm (by omega)
          rw [heq]
          have hmU : m + 1 < U_words.length := by omega
          have : U_vecs[m + 1]'(by omega) = wordVec d U_words[m + 1] := by simp [U_vecs]
          rw [this]
          apply Classical.byContradiction
          intro hne
          have hiff : m + 1 = j.val := (hUP ⟨m + 1, hmU⟩ ⟨j.val, hjP⟩).mp ((detPair_wordVec_ne_zero_iff _ _).mp hne)
          omega
      rw [hrest0, Rat.add_zero] at hpair
      have hjU : j.val < U_words.length := hUlen ▸ j.isLt
      have hdiag : (detBilinear d).pair U_vecs[j.val] (wordVec d pj) ≠ 0 := by
        have : U_vecs[j.val] = wordVec d U_words[j.val] := by simp [U_vecs]
        rw [this]
        exact (detPair_wordVec_ne_zero_iff _ _).mpr ((hUP ⟨j.val, hjU⟩ ⟨j.val, hjP⟩).mpr rfl)
      apply Classical.byContradiction
      intro hbj
      exact rat_mul_ne_zero hbj hdiag hpair
    have hb_zero : linComb U_vecs b = vzero := by
      rw [linComb_congr hb, linComb_zero]
    have ha_zero : linComb B a = vzero := by
      have : vadd (linComb B a) (linComb U_vecs b) = vzero := hc
      rwa [hb_zero, vadd_zero] at this
    have ha : ∀ i : Fin B.length, a i = 0 := hBi a ha_zero
    intro k
    by_cases hk : k.val < B.length
    · exact ha ⟨k.val, hk⟩
    · have hkj : k.val - B.length < U_vecs.length := by
        have := k.isLt; simp only [Z, List.length_append] at this; omega
      have h := hb ⟨k.val - B.length, hkj⟩
      simpa [b, Nat.add_sub_of_le (Nat.le_of_not_lt hk)] using h
  have hbound := (detBilinear d).perp_rank_bound hBi hZ horth
  simp only [Z, U_vecs, List.length_append, List.length_map] at hbound
  omega

/-! ### Canonical 0/1 mask words and their linear independence -/

def maskBit {d : Nat} (m : Fin (2 ^ d)) (i : Fin d) : Bool :=
  (m.val / 2 ^ i.val) % 2 == 1

def maskWord (d : Nat) (m : Fin (2 ^ d)) : Word d :=
  fun i => if maskBit m i then 1 else 0

theorem maskWord_even {d : Nat} (q : Fin (2 ^ d)) :
    maskWord (d + 1) ⟨2 * q.val, by rw [pow_two_succ]; omega⟩ = wordCons 0 (maskWord d q) := by
  funext i
  cases i with
  | mk idx hidx =>
    cases idx with
    | zero =>
      simp [maskWord, maskBit, wordCons]
    | succ k =>
      simp only [maskWord, maskBit, wordCons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel]
      have hdiv : (2 * q.val) / 2 ^ (k + 1) = q.val / 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_div_mul_left _ _ (by decide)]
      simp only [hdiv]

theorem maskWord_odd {d : Nat} (q : Fin (2 ^ d)) :
    maskWord (d + 1) ⟨2 * q.val + 1, by rw [pow_two_succ]; omega⟩ = wordCons 1 (maskWord d q) := by
  funext i
  cases i with
  | mk idx hidx =>
    cases idx with
    | zero =>
      simp [maskWord, maskBit, wordCons]
    | succ k =>
      simp only [maskWord, maskBit, wordCons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel]
      have hdiv : (2 * q.val + 1) / 2 ^ (k + 1) = q.val / 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
        have : (2 * q.val + 1) / 2 = q.val := by omega
        rw [this]
      simp only [hdiv]

theorem wordVec_maskWord_self : (d : Nat) → (m : Fin (2 ^ d)) →
    wordVec d (maskWord d m) m = 1
  | 0, m => by simp [wordVec]
  | d + 1, m => by
    let q : Fin (2 ^ d) := ⟨m.val / 2, by have h : m.val < 2 * 2 ^ d := pow_two_succ d ▸ m.isLt; omega⟩
    by_cases hm : m.val % 2 = 0
    · have hmeq : m = ⟨2 * q.val, by rw [pow_two_succ]; omega⟩ := by
        apply Fin.ext; simp [q]; omega
      rw [hmeq, maskWord_even]
      have : wordVec (d + 1) (wordCons 0 (maskWord d q)) ⟨2 * q.val, by rw [pow_two_succ]; omega⟩ =
          slice0 (wordVec (d + 1) (wordCons 0 (maskWord d q))) q := rfl
      rw [this, slice0_wordVec, wordTail_wordCons]
      exact wordVec_maskWord_self d q
    · have hmeq : m = ⟨2 * q.val + 1, by rw [pow_two_succ]; omega⟩ := by
        apply Fin.ext; simp [q]; omega
      rw [hmeq, maskWord_odd]
      have : wordVec (d + 1) (wordCons 1 (maskWord d q)) ⟨2 * q.val + 1, by rw [pow_two_succ]; omega⟩ =
          slice1 (wordVec (d + 1) (wordCons 1 (maskWord d q))) q := rfl
      rw [this, slice1_wordVec, wordCons_zero, wordTail_wordCons]
      simp [vsmul, wordVec_maskWord_self d q]

theorem wordVec_maskWord_lt : (d : Nat) → (m k : Fin (2 ^ d)) →
    m.val < k.val → wordVec d (maskWord d m) k = 0
  | 0, m, k, hlt => by have := m.isLt; have := k.isLt; omega
  | d + 1, m, k, hlt => by
    let qm : Fin (2 ^ d) := ⟨m.val / 2, by have h : m.val < 2 * 2 ^ d := pow_two_succ d ▸ m.isLt; omega⟩
    let qk : Fin (2 ^ d) := ⟨k.val / 2, by have h : k.val < 2 * 2 ^ d := pow_two_succ d ▸ k.isLt; omega⟩
    by_cases hq : qm.val < qk.val
    · have hih := wordVec_maskWord_lt d qm qk hq
      by_cases hm : m.val % 2 = 0
      · have hmeq : m = ⟨2 * qm.val, by rw [pow_two_succ]; omega⟩ := by apply Fin.ext; simp [qm]; omega
        rw [hmeq, maskWord_even]
        by_cases hk : k.val % 2 = 0
        · have hkeq : k = ⟨2 * qk.val, by rw [pow_two_succ]; omega⟩ := by apply Fin.ext; simp [qk]; omega
          rw [hkeq]
          change slice0 (wordVec (d + 1) (wordCons 0 (maskWord d qm))) qk = 0
          rw [slice0_wordVec, wordTail_wordCons]; exact hih
        · have hkeq : k = ⟨2 * qk.val + 1, by rw [pow_two_succ]; omega⟩ := by apply Fin.ext; simp [qk]; omega
          rw [hkeq]
          change slice1 (wordVec (d + 1) (wordCons 0 (maskWord d qm))) qk = 0
          rw [slice1_wordVec, wordCons_zero]; simp [vsmul]
      · have hmeq : m = ⟨2 * qm.val + 1, by rw [pow_two_succ]; omega⟩ := by apply Fin.ext; simp [qm]; omega
        rw [hmeq, maskWord_odd]
        by_cases hk : k.val % 2 = 0
        · have hkeq : k = ⟨2 * qk.val, by rw [pow_two_succ]; omega⟩ := by apply Fin.ext; simp [qk]; omega
          rw [hkeq]
          change slice0 (wordVec (d + 1) (wordCons 1 (maskWord d qm))) qk = 0
          rw [slice0_wordVec, wordTail_wordCons]; exact hih
        · have hkeq : k = ⟨2 * qk.val + 1, by rw [pow_two_succ]; omega⟩ := by apply Fin.ext; simp [qk]; omega
          rw [hkeq]
          change slice1 (wordVec (d + 1) (wordCons 1 (maskWord d qm))) qk = 0
          rw [slice1_wordVec, wordCons_zero, wordTail_wordCons]; simp [vsmul, hih]
    · have hqeq : qm.val = qk.val := by simp only [qm, qk] at hq ⊢; omega
      have hm0 : m.val % 2 = 0 := by simp only [qm, qk] at hqeq; omega
      have hk1 : k.val % 2 = 1 := by simp only [qm, qk] at hqeq; omega
      have hmeq : m = ⟨2 * qm.val, by rw [pow_two_succ]; omega⟩ := by apply Fin.ext; simp [qm]; omega
      have hkeq : k = ⟨2 * qk.val + 1, by rw [pow_two_succ]; omega⟩ := by apply Fin.ext; simp [qk]; omega
      have hm_rewrite : wordVec (d + 1) (maskWord (d + 1) m) k =
          wordVec (d + 1) (maskWord (d + 1) ⟨2 * qm.val, by rw [pow_two_succ]; omega⟩)
            ⟨2 * qk.val + 1, by rw [pow_two_succ]; omega⟩ := by
        congr 1
        · congr 1
      rw [hm_rewrite, maskWord_even]
      change slice1 (wordVec (d + 1) (wordCons 0 (maskWord d qm))) qk = 0
      rw [slice1_wordVec, wordCons_zero]; simp [vsmul]

private theorem exists_max_nonzero {d : Nat} :
    (D : List (Fin (2 ^ d))) → (c : Fin D.length → Rat) →
    (∃ k : Fin D.length, c k ≠ 0) →
    ∃ kmax : Fin D.length, c kmax ≠ 0 ∧ ∀ j : Fin D.length, c j ≠ 0 → D[j.val].val ≤ D[kmax.val].val
  | [], _, ⟨k, _⟩ => Fin.elim0 k
  | m :: ms, c, hex => by
    by_cases htail : ∃ k : Fin ms.length, c ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ ≠ 0
    · obtain ⟨km, hkm_ne, hkm_max⟩ := exists_max_nonzero ms
        (fun k => c ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) htail
      by_cases h0 : c ⟨0, Nat.zero_lt_succ _⟩ ≠ 0 ∧ m.val > ms[km.val].val
      · refine ⟨⟨0, Nat.zero_lt_succ _⟩, h0.1, ?_⟩
        intro j hj
        cases j with
        | mk jj hjj =>
          cases jj with
          | zero => exact Nat.le_refl _
          | succ j' =>
            have hj' : j' < ms.length := Nat.lt_of_succ_lt_succ hjj
            have hle : ms[j'].val ≤ ms[km.val].val := hkm_max ⟨j', hj'⟩ hj
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            omega
      · refine ⟨⟨km.val + 1, Nat.succ_lt_succ km.isLt⟩, hkm_ne, ?_⟩
        intro j hj
        cases j with
        | mk jj hjj =>
          cases jj with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            apply Classical.byContradiction
            intro hgt
            exact h0 ⟨hj, by omega⟩
          | succ j' =>
            exact hkm_max ⟨j', Nat.lt_of_succ_lt_succ hjj⟩ hj
    · refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, ?_⟩
      · obtain ⟨k, hk⟩ := hex
        cases k with
        | mk kk hkk =>
          cases kk with
          | zero => exact hk
          | succ k' => exact False.elim (htail ⟨⟨k', Nat.lt_of_succ_lt_succ hkk⟩, hk⟩)
      · intro j hj
        cases j with
        | mk jj hjj =>
          cases jj with
          | zero => exact Nat.le_refl _
          | succ j' => exact False.elim (htail ⟨⟨j', Nat.lt_of_succ_lt_succ hjj⟩, hj⟩)

private theorem linComb_eval_zero_of_all {n : Nat} :
    (S : List (Vec n)) → (c : Fin S.length → Rat) → (k : Fin n) →
    (∀ j : Fin S.length, c j * S[j.val] k = 0) → linComb S c k = 0
  | [], _, _, _ => rfl
  | v :: vs, c, k, hall => by
    simp only [linComb, vadd_apply, vsmul_apply]
    have h0 := hall ⟨0, Nat.zero_lt_succ _⟩
    simp only [List.getElem_cons_zero] at h0
    rw [h0, Rat.zero_add]
    exact linComb_eval_zero_of_all vs (fun j => c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) k
      (fun j => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

private theorem linComb_eval_single {n : Nat} :
    (S : List (Vec n)) → (c : Fin S.length → Rat) → (k : Fin S.length) → (idx : Fin n) →
    (∀ j : Fin S.length, j ≠ k → c j * S[j.val] idx = 0) →
    linComb S c idx = c k * S[k.val] idx
  | [], _, k, _, _ => Fin.elim0 k
  | v :: vs, c, ⟨0, _⟩, idx, h => by
    simp only [linComb, vadd_apply, vsmul_apply, List.getElem_cons_zero]
    have hrest : linComb vs (fun j => c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) idx = 0 := by
      apply linComb_eval_zero_of_all
      intro j
      exact h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (by intro heq; simp [Fin.ext_iff] at heq)
    rw [hrest, Rat.add_zero]
  | v :: vs, c, ⟨k + 1, hk⟩, idx, h => by
    simp only [linComb, vadd_apply, vsmul_apply, List.getElem_cons_succ]
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩ (by intro heq; simp [Fin.ext_iff] at heq)
    simp only [List.getElem_cons_zero] at h0
    rw [h0, Rat.zero_add]
    exact linComb_eval_single vs (fun j => c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      ⟨k, Nat.lt_of_succ_lt_succ hk⟩ idx
      (fun j hj => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        (by intro heq; apply hj; apply Fin.ext; simp [Fin.ext_iff] at heq; omega))

private theorem nodup_getElem_inj {α : Type} :
    (l : List α) → l.Nodup → (i j : Nat) → (hi : i < l.length) → (hj : j < l.length) →
    l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: l, hnd, 0, 0, _, _, _ => rfl
  | a :: l, hnd, 0, j + 1, _, hj, heq => by
    have ⟨ha, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact False.elim (ha (heq ▸ List.getElem_mem _))
  | a :: l, hnd, i + 1, 0, hi, _, heq => by
    have ⟨ha, _⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact False.elim (ha (heq.symm ▸ List.getElem_mem _))
  | a :: l, hnd, i + 1, j + 1, hi, hj, heq => by
    have ⟨_, hl⟩ := List.nodup_cons.mp hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg Nat.succ (nodup_getElem_inj l hl i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem linIndep_maskWords_of_nodup {d : Nat} (D : List (Fin (2 ^ d))) (hnd : D.Nodup) :
    LinIndep (D.map (fun m => wordVec d (maskWord d m))) := by
  intro c hc
  apply Classical.byContradiction
  intro hnot
  have hex : ∃ k : Fin D.length, c ⟨k.val, by simp [k.isLt]⟩ ≠ 0 := by
    apply Classical.byContradiction
    intro hnone
    apply hnot
    intro i
    apply Classical.byContradiction
    intro hi
    exact hnone ⟨⟨i.val, by have := i.isLt; simp at this; exact this⟩, hi⟩
  obtain ⟨kmax, hne, hmax⟩ := exists_max_nonzero D (fun k => c ⟨k.val, by simp [k.isLt]⟩) hex
  let V := D.map (fun m => wordVec d (maskWord d m))
  let kmaxV : Fin V.length := ⟨kmax.val, by simp [V]⟩
  have heval := congrFun hc D[kmax.val]
  have hsingle : linComb V c D[kmax.val] = c kmaxV * V[kmaxV.val] D[kmax.val] := by
    apply linComb_eval_single V c kmaxV D[kmax.val]
    intro j hjne
    by_cases hcj : c j = 0
    · rw [hcj, Rat.zero_mul]
    · have hjD : j.val < D.length := by have := j.isLt; simp only [V, List.length_map] at this; exact this
      have hle : D[j.val].val ≤ D[kmax.val].val := hmax ⟨j.val, hjD⟩ hcj
      have hne_val : D[j.val] ≠ D[kmax.val] := by
        intro heq
        have hidx : j.val = kmax.val := nodup_getElem_inj D hnd j.val kmax.val hjD kmax.isLt heq
        apply hjne
        exact Fin.ext hidx
      have hlt : D[j.val].val < D[kmax.val].val := by
        have : D[j.val].val ≠ D[kmax.val].val := fun h => hne_val (Fin.ext h)
        omega
      have hVeq : V[j.val] = wordVec d (maskWord d D[j.val]) := by simp [V]
      rw [hVeq, wordVec_maskWord_lt d D[j.val] D[kmax.val] hlt, Rat.mul_zero]
  rw [hsingle, vzero_apply] at heval
  have hdiag : V[kmaxV.val] D[kmax.val] = 1 := by
    simp only [V, kmaxV, List.getElem_map]
    exact wordVec_maskWord_self d D[kmax.val]
  rw [hdiag, Rat.mul_one] at heval
  exact hne heval

end AlonDefant
