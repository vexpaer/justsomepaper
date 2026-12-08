import AlonDefant.Compression

/-!
# Arbitrary-Coordinate Rank Monotonicity, Full Compression, and Support Downset

Completes Section 3 of the paper:
- Coordinate-swap invariance of tensor rank (`rank_compress_le` for all `i : Fin d`)
- Well-founded termination of iterated compression (`exists_compressed_downset`)
- Support downset `D` of the compressed family with `D.length ≤ rank(F)`, no complementary pairs,
  and weight upper-bounded by the support-mask weight sum
-/

namespace AlonDefant

/-! ### Bit-level formula for `wordVec` and coordinate swap invariance -/

def maskBitProd {d : Nat} (x : Word d) (m : Fin (2 ^ d)) : Rat :=
  (List.finRange d).foldr (fun i acc => (if maskBit m i then (x i : Rat) else 1) * acc) 1

private theorem foldr_finRange_succ {α : Type} (d : Nat) (f : Fin (d + 1) → α → α) (init : α) :
    (List.finRange (d + 1)).foldr f init =
    f ⟨0, Nat.zero_lt_succ d⟩ ((List.finRange d).foldr (fun i acc => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ acc) init) := by
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

private theorem maskBit_zero {d : Nat} (m : Fin (2 ^ (d + 1))) :
    maskBit m ⟨0, Nat.zero_lt_succ d⟩ = (m.val % 2 == 1) := by
  simp [maskBit]

private theorem maskBit_succ {d : Nat} (m : Fin (2 ^ (d + 1))) (i : Fin d) :
    maskBit m ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
    maskBit ⟨m.val / 2, by have h : m.val < 2 * 2 ^ d := pow_two_succ d ▸ m.isLt; omega⟩ i := by
  simp only [maskBit]
  have hdiv : m.val / 2 ^ (i.val + 1) = (m.val / 2) / 2 ^ i.val := by
    have hpow : 2 ^ (i.val + 1) = 2 * 2 ^ i.val := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, ← Nat.div_div_eq_div_mul]
  simp only [hdiv]

theorem wordVec_eq_maskBitProd : (d : Nat) → (x : Word d) → (m : Fin (2 ^ d)) →
    wordVec d x m = maskBitProd x m
  | 0, x, m => by
    simp [wordVec, maskBitProd, List.finRange]
  | d + 1, x, m => by
    unfold maskBitProd
    rw [foldr_finRange_succ]
    let q : Fin (2 ^ d) := ⟨m.val / 2, by have h : m.val < 2 * 2 ^ d := pow_two_succ d ▸ m.isLt; omega⟩
    have htail : (List.finRange d).foldr
        (fun i acc => (if maskBit m ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then (x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Rat) else 1) * acc) 1 =
        maskBitProd (wordTail x) q := by
      unfold maskBitProd
      congr 1
      funext i acc
      rw [maskBit_succ m i]
      rfl
    rw [htail, ← wordVec_eq_maskBitProd d (wordTail x) q]
    simp only [wordVec, unslice, vsmul_apply, maskBit_zero]
    by_cases hm : m.val % 2 = 0
    · simp [hm, q, Rat.one_mul]
    · have hm1 : m.val % 2 = 1 := by omega
      simp [hm1, q]

/-! ### Swapping coordinate `0` and coordinate `i` -/

def swap0 {d : Nat} (i : Fin d) (j : Fin d) : Fin d :=
  if j = i then ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  else if j.val = 0 then i
  else j

theorem swap0_invol {d : Nat} (i j : Fin d) : swap0 i (swap0 i j) = j := by
  unfold swap0
  by_cases hji : j = i
  · subst hji
    by_cases hj0 : j.val = 0
    · have : j = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ := Fin.ext hj0
      simp [this]
    · simp [Fin.ext_iff]
  · by_cases hj0 : j.val = 0
    · simp [hji, hj0, Fin.ext_iff]
    · simp [hji, hj0]

def swapWord {d : Nat} (i : Fin d) (x : Word d) : Word d :=
  fun j => x (swap0 i j)

theorem swapWord_invol {d : Nat} (i : Fin d) (x : Word d) : swapWord i (swapWord i x) = x := by
  funext j; simp [swapWord, swap0_invol]

/-- Build a mask from a Boolean predicate on `Fin d`. -/
def mkMask : (d : Nat) → (Fin d → Bool) → Fin (2 ^ d)
  | 0, _ => ⟨0, by decide⟩
  | d + 1, f =>
    let q := mkMask d (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    let r := if f ⟨0, Nat.zero_lt_succ d⟩ then 1 else 0
    ⟨2 * q.val + r, by rw [pow_two_succ]; have := q.isLt; simp only [r]; split <;> omega⟩

theorem maskBit_mkMask : (d : Nat) → (f : Fin d → Bool) → (i : Fin d) →
    maskBit (mkMask d f) i = f i
  | 0, _, i => Fin.elim0 i
  | d + 1, f, ⟨0, _⟩ => by
    simp only [mkMask, maskBit_zero]
    cases f ⟨0, Nat.zero_lt_succ d⟩ <;> simp
  | d + 1, f, ⟨k + 1, hk⟩ => by
    rw [maskBit_succ (mkMask (d + 1) f) ⟨k, Nat.lt_of_succ_lt_succ hk⟩]
    have hq : (⟨(mkMask (d + 1) f).val / 2, by
        have h : (mkMask (d + 1) f).val < 2 * 2 ^ d := pow_two_succ d ▸ (mkMask (d + 1) f).isLt; omega⟩ : Fin (2 ^ d)) =
        mkMask d (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      apply Fin.ext
      simp only [mkMask]
      cases f ⟨0, Nat.zero_lt_succ d⟩ <;> simp <;> omega
    rw [hq]
    exact maskBit_mkMask d (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem mkMask_maskBit : (d : Nat) → (m : Fin (2 ^ d)) → mkMask d (maskBit m) = m
  | 0, m => Fin.ext (by have := m.isLt; change 0 = m.val; omega)
  | d + 1, m => by
    apply Fin.ext
    simp only [mkMask]
    let q : Fin (2 ^ d) := ⟨m.val / 2, by have h : m.val < 2 * 2 ^ d := pow_two_succ d ▸ m.isLt; omega⟩
    have hfun : (fun i : Fin d => maskBit m ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = maskBit q := by
      funext i; exact maskBit_succ m i
    rw [hfun, mkMask_maskBit d q, maskBit_zero]
    by_cases hm : m.val % 2 = 0
    · simp [hm, q]; omega
    · have hm1 : m.val % 2 = 1 := by omega
      simp [hm1, q]; omega

def swapMask {d : Nat} (i : Fin d) (m : Fin (2 ^ d)) : Fin (2 ^ d) :=
  mkMask d (fun j => maskBit m (swap0 i j))

theorem maskBit_swapMask {d : Nat} (i : Fin d) (m : Fin (2 ^ d)) (j : Fin d) :
    maskBit (swapMask i m) j = maskBit m (swap0 i j) :=
  maskBit_mkMask d _ j

theorem swapMask_invol {d : Nat} (i : Fin d) (m : Fin (2 ^ d)) :
    swapMask i (swapMask i m) = m := by
  have h : (fun j => maskBit (swapMask i m) (swap0 i j)) = maskBit m := by
    funext j; rw [maskBit_swapMask, swap0_invol]
  change mkMask d (fun j => maskBit (swapMask i m) (swap0 i j)) = m
  rw [h, mkMask_maskBit]

def swapVec {d : Nat} (i : Fin d) (v : Vec (2 ^ d)) : Vec (2 ^ d) :=
  fun m => v (swapMask i m)

theorem swapVec_invol {d : Nat} (i : Fin d) (v : Vec (2 ^ d)) :
    swapVec i (swapVec i v) = v := by
  funext m; simp [swapVec, swapMask_invol]

theorem swapVec_linComb {d : Nat} (i : Fin d) :
    (S : List (Vec (2 ^ d))) → (c : Fin S.length → Rat) →
    swapVec i (linComb S c) = linComb (S.map (swapVec i)) (fun k => c ⟨k.val, by have := k.isLt; simp only [List.length_map] at this; exact this⟩)
  | [], _ => rfl
  | v :: vs, c => by
    change vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) (swapVec i v))
      (swapVec i (linComb vs (fun k => c ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))) =
      vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) (swapVec i v))
      (linComb (vs.map (swapVec i)) (fun k => c ⟨k.val + 1, by have := k.isLt; simp only [List.length_map, List.length_cons] at this ⊢; omega⟩))
    rw [swapVec_linComb i vs]

private theorem foldr_rat_mul_swap {α : Type} [DecidableEq α] (a b : α) (f : α → Rat) :
    (l : List α) → l.Nodup → a ∈ l → b ∈ l →
    l.foldr (fun k acc => f (if k = a then b else if k = b then a else k) * acc) 1 =
    l.foldr (fun k acc => f k * acc) 1 := by
  intro l hnd ha hb
  -- Prove by pulling out a and b (or if a = b, trivial)
  by_cases hab : a = b
  · subst hab
    congr 1; funext k acc
    by_cases hka : k = a <;> simp [hka]
  · -- General helper: pull an element out of a nodup foldr product
    have hpull : ∀ (g : α → Rat) (L : List α) (x : α), x ∈ L → L.Nodup →
        L.foldr (fun k acc => g k * acc) 1 = g x * (L.erase x).foldr (fun k acc => g k * acc) 1 := by
      intro g L x hx hLnd
      induction L with
      | nil => simp at hx
      | cons y ys ih =>
        have ⟨hy, hys⟩ := List.nodup_cons.mp hLnd
        by_cases hyx : y = x
        · subst hyx; simp [List.erase_cons_head]
        · have hxys : x ∈ ys := by
            rcases List.mem_cons.mp hx with rfl | h
            · exact False.elim (hyx rfl)
            · exact h
          have hbeq : (y == x) = false := beq_false_of_ne hyx
          simp only [List.foldr_cons, List.erase_cons_tail (a := x) (b := y) (by simp [hbeq])]
          rw [ih hxys hys, ← Rat.mul_assoc, Rat.mul_comm (g y) (g x), Rat.mul_assoc]
    have hnodup_erase : ∀ (L : List α) (x : α), L.Nodup → (L.erase x).Nodup := by
      intro L x hLnd
      induction L with
      | nil => exact List.nodup_nil
      | cons y ys ih =>
        have ⟨hy, hys⟩ := List.nodup_cons.mp hLnd
        by_cases hyx : y = x
        · subst hyx; simp [List.erase_cons_head, hys]
        · have hbeq : (y == x) = false := beq_false_of_ne hyx
          simp only [List.erase_cons_tail (a := x) (b := y) (by simp [hbeq]), List.nodup_cons]
          exact ⟨fun hm => hy (List.mem_of_mem_erase hm), ih hys⟩
    let g : α → Rat := fun k => f (if k = a then b else if k = b then a else k)
    have hga : g a = f b := by simp [g]
    have hgb : g b = f a := by simp [g, Ne.symm hab]
    have hb_in_ea : b ∈ l.erase a := by
      have : ∀ (L : List α), b ∈ L → b ≠ a → b ∈ L.erase a := by
        intro L hbL hba
        induction L with
        | nil => simp at hbL
        | cons y ys ih =>
          by_cases hya : y = a
          · subst hya
            simp only [List.erase_cons_head]
            rcases List.mem_cons.mp hbL with rfl | h
            · exact False.elim (hba rfl)
            · exact h
          · have hbeq : (y == a) = false := beq_false_of_ne hya
            simp only [List.erase_cons_tail (a := a) (b := y) (by simp [hbeq])]
            rcases List.mem_cons.mp hbL with rfl | h
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem y (ih h)
      exact this l hb (Ne.symm hab)
    rw [hpull g l a ha hnd, hpull g (l.erase a) b hb_in_ea (hnodup_erase l a hnd)]
    rw [hpull f l a ha hnd, hpull f (l.erase a) b hb_in_ea (hnodup_erase l a hnd)]
    rw [hga, hgb, ← Rat.mul_assoc, Rat.mul_comm (f b) (f a), Rat.mul_assoc]
    congr 1; congr 1
    -- On (l.erase a).erase b, g k = f k for all k!
    have hrest : ∀ (L : List α), (∀ k ∈ L, k ≠ a ∧ k ≠ b) →
        L.foldr (fun k acc => g k * acc) 1 = L.foldr (fun k acc => f k * acc) 1 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons y ys ih =>
        have ⟨hya, hyb⟩ := hL y (List.mem_cons_self ..)
        simp only [List.foldr_cons, g, hya, hyb, ↓reduceIte]
        rw [ih (fun k hk => hL k (List.mem_cons_of_mem y hk))]
    apply hrest
    intro k hk
    have hnotb : k ≠ b := by
      intro hkb; subst hkb
      have hnd1 := hnodup_erase l a hnd
      have : ∀ (L : List α), L.Nodup → k ∉ L.erase k := by
        intro L hLnd
        induction L with
        | nil => simp
        | cons y ys ih =>
          have ⟨hy, hys⟩ := List.nodup_cons.mp hLnd
          by_cases hyk : y = k
          · subst hyk; simp [List.erase_cons_head, hy]
          · have hbeq : (y == k) = false := beq_false_of_ne hyk
            simp only [List.erase_cons_tail (a := k) (b := y) (by simp [hbeq]), List.mem_cons, not_or]
            exact ⟨Ne.symm hyk, ih hys⟩
      exact this (l.erase a) hnd1 hk
    have hnota : k ≠ a := by
      intro hka; subst hka
      have hk_ea := List.mem_of_mem_erase hk
      have : ∀ (L : List α), L.Nodup → k ∉ L.erase k := by
        intro L hLnd
        induction L with
        | nil => simp
        | cons y ys ih =>
          have ⟨hy, hys⟩ := List.nodup_cons.mp hLnd
          by_cases hyk : y = k
          · subst hyk; simp [List.erase_cons_head, hy]
          · have hbeq : (y == k) = false := beq_false_of_ne hyk
            simp only [List.erase_cons_tail (a := k) (b := y) (by simp [hbeq]), List.mem_cons, not_or]
            exact ⟨Ne.symm hyk, ih hys⟩
      exact this l hnd hk_ea
    exact ⟨hnota, hnotb⟩

theorem wordVec_swapWord {d : Nat} (i : Fin d) (x : Word d) :
    wordVec d (swapWord i x) = swapVec i (wordVec d x) := by
  funext m
  simp only [swapVec]
  rw [wordVec_eq_maskBitProd, wordVec_eq_maskBitProd]
  unfold maskBitProd swapWord
  let z : Fin d := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have h1 : (List.finRange d).foldr (fun k acc => (if maskBit (swapMask i m) k then (x k : Rat) else 1) * acc) 1 =
      (List.finRange d).foldr (fun k acc => (if maskBit m (swap0 i k) then (x k : Rat) else 1) * acc) 1 := by
    congr 1; funext k acc; rw [maskBit_swapMask]
  rw [h1]
  have h2 := foldr_rat_mul_swap i z (fun k => if maskBit m (swap0 i k) then (x k : Rat) else 1)
    (List.finRange d) (List.nodup_finRange d) (List.mem_finRange i) (List.mem_finRange z)
  rw [← h2]
  congr 1; funext k acc
  have hswap : (if k = i then z else if k = z then i else k) = swap0 i k := by
    unfold swap0
    by_cases hki : k = i
    · simp [hki, z]
    · by_cases hkz : k = z
      · simp [hkz, z]
      · have hk0 : k.val ≠ 0 := fun h0 => hkz (Fin.ext h0)
        simp [hki, hkz, hk0]
  rw [hswap, swap0_invol]

theorem rank_swapVec {d : Nat} (i : Fin d) (S : List (Vec (2 ^ d))) :
    rank (S.map (swapVec i)) = rank S := by
  have hle : ∀ (T : List (Vec (2 ^ d))), rank (T.map (swapVec i)) ≤ rank T := by
    intro T
    obtain ⟨B, hBi, hBs, hBlen⟩ := rank_spec T
    have hspan : ∀ v ∈ T.map (swapVec i), InSpan (B.map (swapVec i)) v := by
      intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      obtain ⟨c, hc⟩ := (hBs t).mpr (inSpan_mem ht)
      refine ⟨fun k => c ⟨k.val, by have := k.isLt; simp only [List.length_map] at this; exact this⟩, ?_⟩
      rw [← swapVec_linComb, hc]
    have h1 : rank (T.map (swapVec i)) ≤ rank (B.map (swapVec i)) := rank_le_of_span hspan
    have h2 : rank (B.map (swapVec i)) ≤ (B.map (swapVec i)).length := rank_le_length _
    simp only [List.length_map] at h2
    omega
  have h1 := hle S
  have h2 := hle (S.map (swapVec i))
  have hinvol : (S.map (swapVec i)).map (swapVec i) = S := by
    rw [List.map_map]
    have : (swapVec i ∘ swapVec i) = id := funext (swapVec_invol i)
    rw [this, List.map_id]
  rw [hinvol] at h2
  omega

/-- Compression commutes with swapping coordinate `i` to coordinate `0`. -/
theorem swapWord_compressWord {d : Nat} (F : List (Word d)) (i : Fin d) (x : Word d) :
    swapWord i (compressWord F i x) =
    compressWord (F.map (swapWord i)) ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ (swapWord i x) := by
  let z : Fin d := ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
  have hrank : fiberRank F i x = fiberRank (F.map (swapWord i)) z (swapWord i x) := by
    unfold fiberRank
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro y _
    have hse : sameExcept i x y = sameExcept z (swapWord i x) (swapWord i y) := by
      apply Bool.eq_iff_iff.mpr
      rw [sameExcept_iff, sameExcept_iff]
      constructor
      · intro h j hj
        simp only [swapWord]
        apply h
        intro heq
        have := congrArg (swap0 i) heq
        rw [swap0_invol] at this
        apply hj
        rw [this]
        unfold swap0; simp [z]
      · intro h j hj
        have hsw : swap0 i j ≠ z := by
          intro heq
          have := congrArg (swap0 i) heq
          rw [swap0_invol] at this
          apply hj
          rw [this]
          unfold swap0
          by_cases hzi : z = i
          · simp [hzi, z]
          · simp [hzi, z]
        have hres := h (swap0 i j) hsw
        simpa [swapWord, swap0_invol] using hres
    have hs0 : swap0 i z = i := by
      unfold swap0
      by_cases hzi : z = i
      · simp [hzi, z]
      · simp [hzi, z]
    have hlt : decide (y i < x i) = decide (swapWord i y z < swapWord i x z) := by
      simp [swapWord, hs0]
    change (sameExcept i x y && decide (y i < x i)) =
      (sameExcept z (swapWord i x) (swapWord i y) && decide (swapWord i y z < swapWord i x z))
    rw [hse, hlt]
  have hs0 : swap0 i z = i := by
    unfold swap0
    by_cases hzi : z = i
    · simp [hzi, z]
    · simp [hzi, z]
  funext j
  change compressWord F i x (swap0 i j) = compressWord (F.map (swapWord i)) z (swapWord i x) j
  unfold compressWord updateWord
  by_cases hjz : j = z
  · subst hjz; simp [hs0, hrank]
  · have hne : swap0 i j ≠ i := by
      intro heq
      have := congrArg (swap0 i) heq
      rw [swap0_invol] at this
      apply hjz
      rw [this]
      unfold swap0; simp [z]
    simp [hjz, hne, swapWord]

theorem rank_compress_le {d : Nat} (F : List (Word d)) (i : Fin d) :
    rank ((compressFamily F i).map (wordVec d)) ≤ rank (F.map (wordVec d)) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d' =>
    let F' := F.map (swapWord i)
    have hcomm : (compressFamily F i).map (swapWord i) =
        compressFamily F' ⟨0, Nat.zero_lt_succ d'⟩ := by
      unfold compressFamily F'
      rw [List.map_map, List.map_map]
      congr 1; funext x
      exact swapWord_compressWord F i x
    have hr1 : rank ((compressFamily F i).map (wordVec (d' + 1))) =
        rank ((compressFamily F' ⟨0, Nat.zero_lt_succ d'⟩).map (wordVec (d' + 1))) := by
      rw [← rank_swapVec i, List.map_map, ← hcomm, List.map_map]
      congr 1; congr 1; funext x
      exact (wordVec_swapWord i x).symm
    have hr2 : rank (F.map (wordVec (d' + 1))) = rank (F'.map (wordVec (d' + 1))) := by
      rw [← rank_swapVec i, List.map_map]
      unfold F'
      rw [List.map_map]
      congr 1; congr 1; funext x
      exact (wordVec_swapWord i x).symm
    rw [hr1, hr2]
    exact rank_compress_zero_le F'

/-! ### Full Compression Termination -/

def CoordDownset {d : Nat} (F : List (Word d)) : Prop :=
  ∀ x ∈ F, ∀ i : Fin d, ∀ v : Nat, v < x i → updateWord x i v ∈ F

private theorem exists_compressed_downset_aux {d : Nat} {w : Fin d → Nat → Nat}
    (hw : ∀ i a b, a ≤ b → w i b ≤ w i a) :
    (P : Nat) → (F : List (Word d)) →
    potential F ≤ P → F.Nodup → Intersecting F →
    ∃ F' : List (Word d),
      F'.Nodup ∧ Intersecting F' ∧ CoordDownset F' ∧
      F'.length = F.length ∧
      familyWeight w F ≤ familyWeight w F' ∧
      rank (F'.map (wordVec d)) ≤ rank (F.map (wordVec d)) ∧
      (∀ x ∈ F', ∀ i, x i ≤ (F.foldr (fun y acc => max (y i) acc) 0))
  | 0, F, hP, hnd, hint => by
    have hall0 : ∀ x ∈ F, ∀ i : Fin d, x i = 0 := by
      intro x hx i
      have hws : wordSum x = 0 := by
        have hle : ∀ (L : List (Word d)), x ∈ L → wordSum x ≤ potential L := by
          intro L hxL
          induction L with
          | nil => simp at hxL
          | cons y ys ih =>
            simp only [potential, List.foldr_cons]
            rcases List.mem_cons.mp hxL with rfl | h
            · omega
            · have : wordSum x ≤ ys.foldr (fun y acc => wordSum y + acc) 0 := ih h; omega
        have := hle F hx; omega
      have hle_i : ∀ (L : List (Fin d)), i ∈ L → x i ≤ L.foldr (fun j acc => x j + acc) 0 := by
        intro L hiL
        induction L with
        | nil => simp at hiL
        | cons j js ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hiL with rfl | h
          · omega
          · have := ih h; omega
      have := hle_i (List.finRange d) (List.mem_finRange i)
      unfold wordSum at hws; omega
    refine ⟨F, hnd, hint, ?_, rfl, Nat.le_refl _, Nat.le_refl _, ?_⟩
    · intro x hx i v hv; rw [hall0 x hx i] at hv; omega
    · intro x hx i; rw [hall0 x hx i]; exact Nat.zero_le _
  | P + 1, F, hP, hnd, hint => by
    by_cases hstep : ∃ i : Fin d, ∃ x ∈ F, fiberRank F i x < x i
    · obtain ⟨i, x, hx, hlt⟩ := hstep
      let F1 := compressFamily F i
      have hpot : potential F1 < potential F := compressFamily_potential_lt hnd i ⟨x, hx, hlt⟩
      have hnd1 : F1.Nodup := compressFamily_nodup hnd i
      have hint1 : Intersecting F1 := compressFamily_intersecting hint i
      have hwt1 : familyWeight w F ≤ familyWeight w F1 := compressFamily_weight_ge hw hnd i
      have hrk1 : rank (F1.map (wordVec d)) ≤ rank (F.map (wordVec d)) := rank_compress_le F i
      have hlen1 : F1.length = F.length := List.length_map _
      obtain ⟨F', hnd', hint', hdown', hlen', hwt', hrk', hmax'⟩ :=
        exists_compressed_downset_aux hw P F1 (by omega) hnd1 hint1
      refine ⟨F', hnd', hint', hdown', hlen'.trans hlen1, Nat.le_trans hwt1 hwt', Nat.le_trans hrk' hrk1, ?_⟩
      intro y hy j
      have h1 := hmax' y hy j
      have hmax_le : F1.foldr (fun z acc => max (z j) acc) 0 ≤ F.foldr (fun z acc => max (z j) acc) 0 := by
        unfold F1 compressFamily
        have hfold_map : ∀ (L : List (Word d)) (g : Word d → Word d),
            (∀ z ∈ L, g z j ≤ z j) →
            (L.map g).foldr (fun z acc => max (z j) acc) 0 ≤ L.foldr (fun z acc => max (z j) acc) 0 := by
          intro L g hg
          induction L with
          | nil => exact Nat.le_refl 0
          | cons a as ih =>
            simp only [List.map_cons, List.foldr_cons]
            have h1 := hg a (List.mem_cons_self ..)
            have h2 := ih (fun z hz => hg z (List.mem_cons_of_mem a hz))
            omega
        apply hfold_map F (compressWord F i)
        intro z _
        by_cases hji : j = i
        · subst hji; simp only [compressWord, updateWord_self]; exact fiberRank_le F hnd j z
        · simp [compressWord, hji]
      exact Nat.le_trans h1 hmax_le
    · have hall_eq : ∀ i : Fin d, ∀ x ∈ F, fiberRank F i x = x i := by
        intro i x hx
        have hle := fiberRank_le F hnd i x
        have hnotlt : ¬ fiberRank F i x < x i := fun h => hstep ⟨i, x, hx, h⟩
        omega
      refine ⟨F, hnd, hint, ?_, rfl, Nat.le_refl _, Nat.le_refl _, ?_⟩
      · intro x hx i v hv
        exact downset_coord_of_fiberRank_eq hnd i (hall_eq i) x hx v hv
      · intro x hx j
        have hmem_max : ∀ (L : List (Word d)), x ∈ L → x j ≤ L.foldr (fun y acc => max (y j) acc) 0 := by
          intro L hxL
          induction L with
          | nil => simp at hxL
          | cons y ys ih =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hxL with rfl | h
            · omega
            · have := ih h; omega
        exact hmem_max F hx

theorem exists_compressed_downset {d : Nat} {w : Fin d → Nat → Nat}
    (hw : ∀ i a b, a ≤ b → w i b ≤ w i a)
    {F : List (Word d)} (hnd : F.Nodup) (hint : Intersecting F) :
    ∃ F' : List (Word d),
      F'.Nodup ∧ Intersecting F' ∧ CoordDownset F' ∧
      F'.length = F.length ∧
      familyWeight w F ≤ familyWeight w F' ∧
      rank (F'.map (wordVec d)) ≤ rank (F.map (wordVec d)) ∧
      (∀ x ∈ F', ∀ i, x i ≤ F.foldr (fun y acc => max (y i) acc) 0) :=
  exists_compressed_downset_aux hw (potential F) F (Nat.le_refl _) hnd hint

/-! ### Support Downset Extraction -/

def supportMask {d : Nat} (x : Word d) : Fin (2 ^ d) :=
  mkMask d (fun i => decide (0 < x i))

theorem maskBit_supportMask {d : Nat} (x : Word d) (i : Fin d) :
    maskBit (supportMask x) i = decide (0 < x i) :=
  maskBit_mkMask d _ i

theorem supportMask_maskWord {d : Nat} (m : Fin (2 ^ d)) :
    supportMask (maskWord d m) = m := by
  unfold supportMask
  have h : (fun i : Fin d => decide (0 < maskWord d m i)) = maskBit m := by
    funext i
    unfold maskWord
    cases maskBit m i <;> decide
  rw [h, mkMask_maskBit]

def complMask {d : Nat} (m : Fin (2 ^ d)) : Fin (2 ^ d) :=
  mkMask d (fun i => !maskBit m i)

theorem maskBit_complMask {d : Nat} (m : Fin (2 ^ d)) (i : Fin d) :
    maskBit (complMask m) i = !maskBit m i :=
  maskBit_mkMask d _ i

theorem complMask_invol {d : Nat} (m : Fin (2 ^ d)) : complMask (complMask m) = m := by
  unfold complMask
  have h : (fun i => !maskBit (mkMask d fun j => !maskBit m j) i) = maskBit m := by
    funext i; rw [maskBit_mkMask]; cases maskBit m i <;> rfl
  rw [h, mkMask_maskBit]

def maskSub {d : Nat} (k m : Fin (2 ^ d)) : Prop :=
  ∀ i : Fin d, maskBit k i = true → maskBit m i = true

/-- Lowering a word `x ∈ F'` to any `y ≤ x` stays in a coordinatewise downset `F'`. -/
theorem coordDownset_le {d : Nat} {F' : List (Word d)} (hdown : CoordDownset F')
    {x y : Word d} (hx : x ∈ F') (hle : ∀ i : Fin d, y i ≤ x i) : y ∈ F' := by
  -- Induct on the number of coordinates where y i < x i
  have haux : ∀ (k : Nat) (x : Word d), x ∈ F' → (∀ i, y i ≤ x i) →
      (List.finRange d).foldr (fun i acc => (if y i < x i then 1 else 0) + acc) 0 ≤ k → y ∈ F' := by
    intro k
    induction k with
    | zero =>
      intro x hx hle hk0
      have heq : y = x := by
        funext i
        have hi0 : (if y i < x i then 1 else 0) = 0 := by
          have hmem : ∀ (L : List (Fin d)), i ∈ L →
              (if y i < x i then 1 else 0) ≤ L.foldr (fun j acc => (if y j < x j then 1 else 0) + acc) 0 := by
            intro L hiL
            induction L with
            | nil => simp at hiL
            | cons j js ih =>
              simp only [List.foldr_cons]
              rcases List.mem_cons.mp hiL with rfl | h
              · omega
              · have := ih h; omega
          have := hmem (List.finRange d) (List.mem_finRange i)
          omega
        have hnotlt : ¬ y i < x i := by intro h; simp [h] at hi0
        have := hle i; omega
      exact heq ▸ hx
    | succ k ih =>
      intro x hx hle hk
      by_cases hdiff : ∃ i : Fin d, y i < x i
      · obtain ⟨i, hi⟩ := hdiff
        let x' := updateWord x i (y i)
        have hx' : x' ∈ F' := hdown x hx i (y i) hi
        have hle' : ∀ j, y j ≤ x' j := by
          intro j; by_cases hji : j = i
          · subst hji; simp [x']
          · simp [x', hji, hle j]
        have hdec : (List.finRange d).foldr (fun j acc => (if y j < x' j then 1 else 0) + acc) 0 <
            (List.finRange d).foldr (fun j acc => (if y j < x j then 1 else 0) + acc) 0 := by
          apply foldr_add_lt
          · intro j _
            by_cases hji : j = i
            · subst hji; simp [x', Nat.lt_irrefl]
            · simp [x', hji]
          · exact ⟨i, List.mem_finRange i, by simp [x', hi, Nat.lt_irrefl]⟩
        exact ih x' hx' hle' (by omega)
      · have heq : y = x := by
          funext i
          have hnotlt : ¬ y i < x i := fun h => hdiff ⟨i, h⟩
          have := hle i; omega
        exact heq ▸ hx
  exact haux d x hx hle (by
    have : ∀ (L : List (Fin d)), L.foldr (fun j acc => (if y j < x j then 1 else 0) + acc) 0 ≤ L.length := by
      intro L
      induction L with
      | nil => exact Nat.le_refl 0
      | cons j js ih =>
        simp only [List.foldr_cons, List.length_cons]
        split <;> omega
    have h := this (List.finRange d)
    simpa using h)

/-- Support downset of a coordinatewise downset `F'`. -/
def supportDownset {d : Nat} (F' : List (Word d)) : List (Fin (2 ^ d)) :=
  (List.finRange (2 ^ d)).filter (fun m => decide (maskWord d m ∈ F'))

theorem supportDownset_nodup {d : Nat} (F' : List (Word d)) : (supportDownset F').Nodup :=
  nodup_filter _ _ (List.nodup_finRange (2 ^ d))

theorem mem_supportDownset_iff {d : Nat} (F' : List (Word d)) (m : Fin (2 ^ d)) :
    m ∈ supportDownset F' ↔ maskWord d m ∈ F' := by
  simp [supportDownset, List.mem_finRange]

theorem supportMask_mem_supportDownset {d : Nat} {F' : List (Word d)} (hdown : CoordDownset F')
    {x : Word d} (hx : x ∈ F') : supportMask x ∈ supportDownset F' := by
  rw [mem_supportDownset_iff]
  apply coordDownset_le hdown hx
  intro i
  simp only [maskWord, maskBit_supportMask]
  by_cases h : 0 < x i
  · simp [h]; omega
  · simp [h]

theorem supportDownset_downclosed {d : Nat} {F' : List (Word d)} (hdown : CoordDownset F')
    {m k : Fin (2 ^ d)} (hm : m ∈ supportDownset F') (hkm : maskSub k m) :
    k ∈ supportDownset F' := by
  rw [mem_supportDownset_iff] at hm ⊢
  apply coordDownset_le hdown hm
  intro i
  simp only [maskWord]
  cases hk : maskBit k i
  · simp
  · rw [hkm i hk]; simp

theorem supportDownset_compl_free {d : Nat} {F' : List (Word d)} (hint : Intersecting F')
    {m : Fin (2 ^ d)} (hm : m ∈ supportDownset F') : complMask m ∉ supportDownset F' := by
  intro hc
  rw [mem_supportDownset_iff] at hm hc
  obtain ⟨i, hi⟩ := hint (maskWord d m) hm (maskWord d (complMask m)) hc
  simp only [maskWord, maskBit_complMask] at hi
  cases hbit : maskBit m i <;> simp [hbit] at hi

theorem supportDownset_length_le_rank {d : Nat} (F' : List (Word d)) :
    (supportDownset F').length ≤ rank (F'.map (wordVec d)) := by
  have hindep := linIndep_maskWords_of_nodup (supportDownset F') (supportDownset_nodup F')
  have hsub : ∀ v ∈ (supportDownset F').map (fun m => wordVec d (maskWord d m)),
      InSpan (F'.map (wordVec d)) v := by
    intro v hv
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hv
    exact inSpan_mem (List.mem_map.mpr ⟨maskWord d m, (mem_supportDownset_iff F' m).mp hm, rfl⟩)
  have h := linIndep_le_rank hindep hsub
  simpa using h

end AlonDefant
