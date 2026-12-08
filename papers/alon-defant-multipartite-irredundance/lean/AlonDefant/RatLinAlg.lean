import Std

/-!
# Self-Contained Finite-Dimensional Linear Algebra over `Rat`

Provides vector spaces `Vec n := Fin n → Rat`, linear combinations, span, linear independence,
Steinitz exchange, rank, and the dual-basis orthogonal complement rank bound for nondegenerate
bilinear forms, using only Lean 4 `Init`/`Std` (zero Mathlib).
-/

namespace AlonDefant

abbrev Vec (n : Nat) := Fin n → Rat

def vzero {n : Nat} : Vec n := fun _ => 0
def vadd {n : Nat} (u v : Vec n) : Vec n := fun i => u i + v i
def vneg {n : Nat} (u : Vec n) : Vec n := fun i => -u i
def vsub {n : Nat} (u v : Vec n) : Vec n := fun i => u i - v i
def vsmul {n : Nat} (c : Rat) (u : Vec n) : Vec n := fun i => c * u i
def vbasis {n : Nat} (j : Fin n) : Vec n := fun i => if i = j then 1 else 0

@[simp] theorem vzero_apply {n : Nat} (i : Fin n) : vzero i = 0 := rfl
@[simp] theorem vadd_apply {n : Nat} (u v : Vec n) (i : Fin n) : vadd u v i = u i + v i := rfl
@[simp] theorem vneg_apply {n : Nat} (u : Vec n) (i : Fin n) : vneg u i = -u i := rfl
@[simp] theorem vsub_apply {n : Nat} (u v : Vec n) (i : Fin n) : vsub u v i = u i - v i := rfl
@[simp] theorem vsmul_apply {n : Nat} (c : Rat) (u : Vec n) (i : Fin n) : vsmul c u i = c * u i := rfl
@[simp] theorem vbasis_apply {n : Nat} (j i : Fin n) : vbasis j i = if i = j then 1 else 0 := rfl

theorem vadd_comm {n : Nat} (u v : Vec n) : vadd u v = vadd v u := by
  funext i; exact Rat.add_comm _ _

theorem vadd_assoc {n : Nat} (u v w : Vec n) : vadd (vadd u v) w = vadd u (vadd v w) := by
  funext i; exact Rat.add_assoc _ _ _

theorem vzero_add {n : Nat} (u : Vec n) : vadd vzero u = u := by
  funext i; exact Rat.zero_add _

theorem vadd_zero {n : Nat} (u : Vec n) : vadd u vzero = u := by
  funext i; exact Rat.add_zero _

theorem vsmul_zero {n : Nat} (u : Vec n) : vsmul 0 u = vzero := by
  funext i; exact Rat.zero_mul _

theorem vsmul_one {n : Nat} (u : Vec n) : vsmul 1 u = u := by
  funext i; exact Rat.one_mul _

theorem vsmul_vzero {n : Nat} (c : Rat) : vsmul c (vzero : Vec n) = vzero := by
  funext i; exact Rat.mul_zero _

theorem vsmul_vadd {n : Nat} (c : Rat) (u v : Vec n) :
    vsmul c (vadd u v) = vadd (vsmul c u) (vsmul c v) := by
  funext i; exact Rat.mul_add _ _ _

theorem vadd_vsmul {n : Nat} (a b : Rat) (u : Vec n) :
    vsmul (a + b) u = vadd (vsmul a u) (vsmul b u) := by
  funext i; exact Rat.add_mul _ _ _

theorem vsmul_vsmul {n : Nat} (a b : Rat) (u : Vec n) :
    vsmul a (vsmul b u) = vsmul (a * b) u := by
  funext i; exact (Rat.mul_assoc a b (u i)).symm

theorem vsub_eq_vadd_neg {n : Nat} (u v : Vec n) : vsub u v = vadd u (vsmul (-1) v) := by
  funext i
  simp [vsub, vadd, vsmul, Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]

theorem vsub_self {n : Nat} (u : Vec n) : vsub u u = vzero := by
  funext i; exact Rat.sub_self

theorem vadd_vsub_cancel {n : Nat} (u v : Vec n) : vadd (vsub u v) v = u := by
  funext i
  simp [vadd, vsub, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

/-! ### Linear combinations, span, and linear independence -/

def linComb {n : Nat} : (S : List (Vec n)) → (Fin S.length → Rat) → Vec n
  | [], _ => vzero
  | v :: vs, c => vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) v)
                       (linComb vs (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

def InSpan {n : Nat} (S : List (Vec n)) (x : Vec n) : Prop :=
  ∃ c : Fin S.length → Rat, linComb S c = x

def LinIndep {n : Nat} (S : List (Vec n)) : Prop :=
  ∀ c : Fin S.length → Rat, linComb S c = vzero → ∀ i, c i = 0

def SpanSub {n : Nat} (S T : List (Vec n)) : Prop :=
  ∀ x, InSpan S x → InSpan T x

def SameSpan {n : Nat} (S T : List (Vec n)) : Prop :=
  ∀ x, InSpan S x ↔ InSpan T x

theorem linComb_zero {n : Nat} : (S : List (Vec n)) → linComb S (fun _ => 0) = vzero
  | [] => rfl
  | _ :: vs => by
    simp [linComb, vsmul_zero, linComb_zero vs, vzero_add]

theorem linComb_add {n : Nat} :
    (S : List (Vec n)) → (a b : Fin S.length → Rat) →
    linComb S (fun i => a i + b i) = vadd (linComb S a) (linComb S b)
  | [], _, _ => by simp [linComb, vzero_add]
  | v :: vs, a, b => by
    simp only [linComb]
    rw [linComb_add vs, vadd_vsmul]
    funext i
    simp [vadd, Rat.add_assoc, Rat.add_left_comm]

theorem linComb_smul {n : Nat} :
    (S : List (Vec n)) → (k : Rat) → (a : Fin S.length → Rat) →
    linComb S (fun i => k * a i) = vsmul k (linComb S a)
  | [], _, _ => by simp [linComb, vsmul_vzero]
  | v :: vs, k, a => by
    simp only [linComb]
    rw [linComb_smul vs, vsmul_vadd, vsmul_vsmul]

theorem linComb_congr {n : Nat} {S : List (Vec n)} {a b : Fin S.length → Rat}
    (h : ∀ i, a i = b i) : linComb S a = linComb S b := by
  have : a = b := funext h
  rw [this]

theorem linComb_single {n : Nat} :
    (S : List (Vec n)) → (k : Fin S.length) →
    linComb S (fun i => if i = k then 1 else 0) = S[k.val]
  | [], k => Fin.elim0 k
  | v :: vs, ⟨0, _⟩ => by
    simp only [linComb, ↓reduceIte, vsmul_one]
    have htail : (fun i : Fin vs.length =>
        if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (vs.length + 1)) = ⟨0, Nat.zero_lt_succ vs.length⟩
        then (1 : Rat) else 0) = (fun _ => 0) := by
      funext i
      simp [Fin.ext_iff]
    rw [htail, linComb_zero, vadd_zero]
    rfl
  | v :: vs, ⟨k + 1, hk⟩ => by
    simp only [linComb]
    have hne : (⟨0, Nat.zero_lt_succ vs.length⟩ : Fin (vs.length + 1)) ≠ ⟨k + 1, hk⟩ := by
      simp [Fin.ext_iff]
    simp only [hne, ↓reduceIte, vsmul_zero, vzero_add]
    have htail : (fun i : Fin vs.length =>
        if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (vs.length + 1)) = ⟨k + 1, hk⟩
        then (1 : Rat) else 0) = (fun i : Fin vs.length => if i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ then 1 else 0) := by
      funext i
      simp [Fin.ext_iff]
    rw [htail]
    exact linComb_single vs ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem inSpan_zero {n : Nat} (S : List (Vec n)) : InSpan S vzero :=
  ⟨fun _ => 0, linComb_zero S⟩

theorem inSpan_getElem {n : Nat} (S : List (Vec n)) (k : Fin S.length) : InSpan S S[k.val] :=
  ⟨fun i => if i = k then 1 else 0, linComb_single S k⟩

theorem inSpan_mem {n : Nat} {S : List (Vec n)} {v : Vec n} (hv : v ∈ S) : InSpan S v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  exact inSpan_getElem S ⟨k, hk⟩

theorem inSpan_add {n : Nat} {S : List (Vec n)} {x y : Vec n}
    (hx : InSpan S x) (hy : InSpan S y) : InSpan S (vadd x y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨fun i => a i + b i, linComb_add S a b⟩

theorem inSpan_smul {n : Nat} {S : List (Vec n)} {x : Vec n} (k : Rat)
    (hx : InSpan S x) : InSpan S (vsmul k x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨fun i => k * a i, linComb_smul S k a⟩

theorem inSpan_sub {n : Nat} {S : List (Vec n)} {x y : Vec n}
    (hx : InSpan S x) (hy : InSpan S y) : InSpan S (vsub x y) := by
  rw [vsub_eq_vadd_neg]
  exact inSpan_add hx (inSpan_smul (-1) hy)

theorem inSpan_cons_of_inSpan {n : Nat} {S : List (Vec n)} {v x : Vec n}
    (hx : InSpan S x) : InSpan (v :: S) x := by
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun i => match i with | ⟨0, _⟩ => 0 | ⟨k + 1, hk⟩ => c ⟨k, Nat.lt_of_succ_lt_succ hk⟩, ?_⟩
  simp [linComb, vsmul_zero, vzero_add]

theorem inSpan_linComb {n : Nat} :
    (S : List (Vec n)) → (T : List (Vec n)) → (c : Fin S.length → Rat) →
    (∀ v ∈ S, InSpan T v) → InSpan T (linComb S c)
  | [], T, _, _ => inSpan_zero T
  | v :: vs, T, c, h => by
    simp only [linComb]
    apply inSpan_add
    · exact inSpan_smul _ (h v (List.mem_cons_self ..))
    · exact inSpan_linComb vs T _ (fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem spanSub_of_mem {n : Nat} {S T : List (Vec n)}
    (h : ∀ v ∈ S, InSpan T v) : SpanSub S T := by
  intro x ⟨c, hx⟩
  rw [← hx]
  exact inSpan_linComb S T c h

theorem spanSub_trans {n : Nat} {S T U : List (Vec n)}
    (h1 : SpanSub S T) (h2 : SpanSub T U) : SpanSub S U :=
  fun x hx => h2 x (h1 x hx)

theorem spanSub_refl {n : Nat} (S : List (Vec n)) : SpanSub S S :=
  fun _ hx => hx

theorem inSpan_append_left {n : Nat} {S T : List (Vec n)} {x : Vec n}
    (hx : InSpan S x) : InSpan (S ++ T) x :=
  spanSub_of_mem (fun _ hv => inSpan_mem (List.mem_append_left T hv)) x hx

theorem inSpan_append_right {n : Nat} {S T : List (Vec n)} {x : Vec n}
    (hx : InSpan T x) : InSpan (S ++ T) x :=
  spanSub_of_mem (fun _ hv => inSpan_mem (List.mem_append_right S hv)) x hx

theorem linComb_append {n : Nat} :
    (S T : List (Vec n)) → (c : Fin (S ++ T).length → Rat) →
    linComb (S ++ T) c =
      vadd (linComb S (fun i => c ⟨i.val, by simp only [List.length_append]; omega⟩))
           (linComb T (fun j => c ⟨S.length + j.val, by simp only [List.length_append]; omega⟩))
  | [], T, c => by
    simp only [List.nil_append, linComb, vzero_add]
    exact linComb_congr (fun j => by simp)
  | v :: vs, T, c => by
    simp only [List.cons_append, linComb]
    rw [linComb_append vs T, ← vadd_assoc]
    congr 2
    funext j; congr 1; apply Fin.ext; simp only [List.length_cons]; omega

theorem inSpan_append_iff {n : Nat} (S T : List (Vec n)) (x : Vec n) :
    InSpan (S ++ T) x ↔ ∃ a : Fin S.length → Rat, ∃ b : Fin T.length → Rat,
      vadd (linComb S a) (linComb T b) = x := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, _, (linComb_append S T c).symm⟩
  · rintro ⟨a, b, rfl⟩
    exact inSpan_add (inSpan_append_left ⟨a, rfl⟩) (inSpan_append_right ⟨b, rfl⟩)

/-! ### Linear independence and basis extraction -/

theorem linIndep_nil {n : Nat} : LinIndep ([] : List (Vec n)) :=
  fun _ _ i => Fin.elim0 i

theorem linIndep_cons_iff {n : Nat} {v : Vec n} {S : List (Vec n)} :
    LinIndep (v :: S) ↔ LinIndep S ∧ ¬ InSpan S v := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro c hc i
      let c' : Fin (v :: S).length → Rat := fun j =>
        if h0 : j.val = 0 then 0 else c ⟨j.val - 1, by have := j.isLt; simp only [List.length_cons] at this; omega⟩
      have h0 : linComb (v :: S) c' = vzero := by
        simp only [linComb]
        have hhead : c' ⟨0, Nat.zero_lt_succ _⟩ = 0 := by simp [c']
        have htail : (fun k : Fin S.length => c' ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = c := by
          funext k; simp [c']
        rw [hhead, htail, vsmul_zero, vzero_add, hc]
      have hres := h c' h0 ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      simpa [c'] using hres
    · rintro ⟨c, hc⟩
      let c' : Fin (v :: S).length → Rat := fun j =>
        if h0 : j.val = 0 then -1 else c ⟨j.val - 1, by have := j.isLt; simp only [List.length_cons] at this; omega⟩
      have h0 : linComb (v :: S) c' = vzero := by
        simp only [linComb]
        have hhead : c' ⟨0, Nat.zero_lt_succ _⟩ = -1 := by simp [c']
        have htail : (fun k : Fin S.length => c' ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) = c := by
          funext k; simp [c']
        rw [hhead, htail, hc]
        funext j
        simp [vadd, vsmul, Rat.neg_mul, Rat.one_mul, Rat.neg_add_cancel]
      have hne := h c' h0 ⟨0, Nat.zero_lt_succ _⟩
      simp only [c', ↓reduceDIte] at hne
      exact absurd hne (by decide)
  · rintro ⟨hS, hv⟩ c hc
    have hc0 : c ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
      apply Classical.byContradiction
      intro hne
      apply hv
      refine ⟨fun i => -(c ⟨0, Nat.zero_lt_succ _⟩)⁻¹ * c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, ?_⟩
      rw [linComb_smul]
      have hsum : vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) v)
          (linComb S (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) = vzero := hc
      funext j
      have hj := congrFun hsum j
      simp only [vadd_apply, vsmul_apply, vzero_apply] at hj ⊢
      have h1 : linComb S (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) j =
          -(c ⟨0, Nat.zero_lt_succ _⟩ * v j) := by
        have := congrArg (fun t => t + -(c ⟨0, Nat.zero_lt_succ _⟩ * v j)) hj
        rw [Rat.zero_add, Rat.add_comm (c ⟨0, Nat.zero_lt_succ _⟩ * v j), Rat.add_assoc,
            Rat.add_neg_cancel, Rat.add_zero] at this
        exact this
      rw [h1, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul]
    have htail : linComb S (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = vzero := by
      simp only [linComb, hc0, vsmul_zero, vzero_add] at hc
      exact hc
    intro i
    cases i with
    | mk idx hidx =>
      cases idx with
      | zero => exact hc0
      | succ k => exact hS _ htail ⟨k, Nat.lt_of_succ_lt_succ hidx⟩

theorem exists_basis {n : Nat} :
    (S : List (Vec n)) → ∃ B : List (Vec n), LinIndep B ∧ SameSpan B S ∧ (∀ b ∈ B, b ∈ S)
  | [] => ⟨[], linIndep_nil, fun _ => Iff.rfl, fun _ h => h⟩
  | v :: vs => by
    obtain ⟨B, hBi, hBs, hBsub⟩ := exists_basis vs
    by_cases hv : InSpan B v
    · refine ⟨B, hBi, ?_, fun b hb => List.mem_cons_of_mem v (hBsub b hb)⟩
      intro x
      constructor
      · intro hx
        exact inSpan_cons_of_inSpan ((hBs x).mp hx)
      · intro hx
        apply spanSub_of_mem _ x hx
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hv
        · exact (hBs u).mpr (inSpan_mem hu')
    · refine ⟨v :: B, linIndep_cons_iff.mpr ⟨hBi, hv⟩, ?_, ?_⟩
      · intro x
        constructor
        · intro hx
          apply spanSub_of_mem _ x hx
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact inSpan_mem (List.mem_cons_self ..)
          · exact inSpan_cons_of_inSpan ((hBs u).mp (inSpan_mem hu'))
        · intro hx
          apply spanSub_of_mem _ x hx
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact inSpan_mem (List.mem_cons_self ..)
          · exact inSpan_cons_of_inSpan ((hBs u).mpr (inSpan_mem hu'))
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem v (hBsub b hb')

/-! ### Steinitz Exchange Lemma -/

theorem linComb_eraseIdx_split {n : Nat} :
    (V : List (Vec n)) → (k : Fin V.length) → (b : Fin V.length → Rat) →
    ∃ b' : Fin (V.eraseIdx k.val).length → Rat,
      linComb V b = vadd (vsmul (b k) V[k.val]) (linComb (V.eraseIdx k.val) b')
  | [], k, _ => Fin.elim0 k
  | v :: vs, ⟨0, _⟩, b => by
    simp only [List.eraseIdx_cons_zero, linComb]
    exact ⟨fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, rfl⟩
  | v :: vs, ⟨k + 1, hk⟩, b => by
    simp only [List.eraseIdx_cons_succ, linComb]
    obtain ⟨b', hb'⟩ := linComb_eraseIdx_split vs ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      (fun i => b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    let b'' : Fin (v :: vs.eraseIdx k).length → Rat := fun j =>
      if h0 : j.val = 0 then b ⟨0, Nat.zero_lt_succ _⟩
      else b' ⟨j.val - 1, by have := j.isLt; simp only [List.length_cons] at this; change j.val - 1 < (vs.eraseIdx k).length; omega⟩
    refine ⟨b'', ?_⟩
    rw [hb']
    have hhead : b'' ⟨0, Nat.zero_lt_succ _⟩ = b ⟨0, Nat.zero_lt_succ _⟩ := by simp [b'']
    have htail : (fun i : Fin (vs.eraseIdx k).length => b'' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = b' := by
      funext i; simp [b'']
    rw [hhead, htail]
    funext i
    simp [vadd, Rat.add_left_comm]

private theorem steinitz_aux {n : Nat} :
    (U : List (Vec n)) → (V : List (Vec n)) →
    LinIndep U → (∀ u ∈ U, InSpan V u) →
    ∃ V' : List (Vec n), V'.length + U.length = V.length ∧ SpanSub V (U ++ V')
  | [], V, _, _ => ⟨V, by simp, spanSub_refl V⟩
  | u :: U', V, hU, hUV => by
    have ⟨hU', huNot⟩ := linIndep_cons_iff.mp hU
    obtain ⟨V1, hlen1, hspan1⟩ := steinitz_aux U' V hU' (fun x hx => hUV x (List.mem_cons_of_mem u hx))
    have huSpan : InSpan (U' ++ V1) u := hspan1 u (hUV u (List.mem_cons_self ..))
    obtain ⟨a, b, hab⟩ := (inSpan_append_iff U' V1 u).mp huSpan
    have hex : ∃ k : Fin V1.length, b k ≠ 0 := by
      apply Classical.byContradiction
      intro hnone
      have hbz : ∀ k, b k = 0 := fun k => Classical.byContradiction (fun h => hnone ⟨k, h⟩)
      have hb0 : linComb V1 b = vzero := by
        rw [linComb_congr hbz, linComb_zero]
      rw [hb0, vadd_zero] at hab
      exact huNot ⟨a, hab⟩
    obtain ⟨k, hbk⟩ := hex
    obtain ⟨b', hb'⟩ := linComb_eraseIdx_split V1 k b
    let V2 := V1.eraseIdx k.val
    have hVkSpan : InSpan ((u :: U') ++ V2) V1[k.val] := by
      have heq : V1[k.val] = vsmul (b k)⁻¹ (vsub (vsub u (linComb U' a)) (linComb V2 b')) := by
        rw [← hab, hb']
        funext i
        simp only [vsmul_apply, vsub_apply, vadd_apply]
        have h1 : (linComb U' a i + (b k * V1[k.val] i + linComb V2 b' i)) - linComb U' a i - linComb V2 b' i =
            b k * V1[k.val] i := by
          rw [Rat.add_comm (linComb U' a i), Rat.add_sub_cancel, Rat.add_sub_cancel]
        rw [h1, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hbk, Rat.one_mul]
      rw [heq]
      apply inSpan_smul
      apply inSpan_sub
      · apply inSpan_sub
        · exact inSpan_mem (List.mem_cons_self ..)
        · exact inSpan_linComb U' _ a (fun x hx => inSpan_mem (List.mem_cons_of_mem u (List.mem_append_left V2 hx)))
      · exact inSpan_linComb V2 _ b' (fun x hx => inSpan_mem (List.mem_cons_of_mem u (List.mem_append_right U' hx)))
    have hV1sub : SpanSub (U' ++ V1) ((u :: U') ++ V2) := by
      apply spanSub_of_mem
      intro x hx
      rcases List.mem_append.mp hx with hxU | hxV1
      · exact inSpan_mem (List.mem_cons_of_mem u (List.mem_append_left V2 hxU))
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxV1
        by_cases hjk : j = k.val
        · subst hjk; exact hVkSpan
        · have hmem : V1[j] ∈ V2 := by
            by_cases hlt : j < k.val
            · have hj2 : j < V2.length := by simp [V2, List.length_eraseIdx, k.isLt]; omega
              have : V2[j]'hj2 = V1[j] := by
                simp only [V2]
                exact List.getElem_eraseIdx_of_lt hj2 hlt
              rw [← this]; exact List.getElem_mem _
            · have hgt : k.val < j := by omega
              have hj1 : j - 1 < V2.length := by simp [V2, List.length_eraseIdx, k.isLt]; omega
              have : V2[j - 1]'hj1 = V1[j] := by
                simp only [V2]
                rw [List.getElem_eraseIdx_of_ge hj1 (by omega)]
                congr 1; omega
              rw [← this]; exact List.getElem_mem _
          exact inSpan_mem (List.mem_cons_of_mem u (List.mem_append_right U' hmem))
    refine ⟨V2, ?_, spanSub_trans hspan1 hV1sub⟩
    have hlenV2 : V2.length = V1.length - 1 := by
      simp [V2, List.length_eraseIdx, k.isLt]
    have hkpos : 0 < V1.length := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    simp only [List.length_cons]
    omega

theorem steinitz_exchange {n : Nat} {U V : List (Vec n)}
    (hU : LinIndep U) (hUV : ∀ u ∈ U, InSpan V u) : U.length ≤ V.length := by
  obtain ⟨V', hlen, _⟩ := steinitz_aux U V hU hUV
  omega

/-! ### Standard basis and rank -/

def stdBasis (n : Nat) : List (Vec n) :=
  (List.finRange n).map vbasis

theorem stdBasis_length (n : Nat) : (stdBasis n).length = n := by
  simp [stdBasis]

private theorem linComb_stdBasis_aux {n : Nat} :
    (l : List (Fin n)) → l.Nodup → (x : Vec n) → (i : Fin n) →
    linComb (l.map vbasis) (fun k => x (l[k.val]'(by simpa using k.isLt))) i =
      if i ∈ l then x i else 0
  | [], _, _, _ => rfl
  | a :: l, hnd, x, i => by
    have ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    change vadd (vsmul (x a) (vbasis a))
      (linComb (l.map vbasis) (fun k => x (l[k.val]'(by simpa using k.isLt)))) i = _
    simp only [vadd_apply, vsmul_apply, vbasis_apply]
    rw [linComb_stdBasis_aux l hl x i]
    by_cases hia : i = a
    · subst hia
      simp [ha, Rat.mul_one, Rat.add_zero]
    · simp [hia, Rat.mul_zero, Rat.zero_add]

theorem inSpan_stdBasis {n : Nat} (x : Vec n) : InSpan (stdBasis n) x := by
  refine ⟨fun k => x ((List.finRange n)[k.val]'(by simpa [stdBasis] using k.isLt)), ?_⟩
  funext i
  have h := linComb_stdBasis_aux (List.finRange n) (List.nodup_finRange n) x i
  simpa [stdBasis, List.mem_finRange] using h

theorem linIndep_le_dim {n : Nat} {U : List (Vec n)} (hU : LinIndep U) : U.length ≤ n := by
  have h := steinitz_exchange hU (fun u _ => inSpan_stdBasis u)
  rwa [stdBasis_length] at h

/-! ### Rank of a finite list of vectors -/

def HasRank {n : Nat} (S : List (Vec n)) (r : Nat) : Prop :=
  ∃ B : List (Vec n), LinIndep B ∧ SameSpan B S ∧ B.length = r

theorem exists_rank {n : Nat} (S : List (Vec n)) : ∃ r, HasRank S r := by
  obtain ⟨B, hBi, hBs, _⟩ := exists_basis S
  exact ⟨B.length, B, hBi, hBs, rfl⟩

theorem hasRank_unique {n : Nat} {S : List (Vec n)} {r1 r2 : Nat}
    (h1 : HasRank S r1) (h2 : HasRank S r2) : r1 = r2 := by
  obtain ⟨B1, hB1i, hB1s, rfl⟩ := h1
  obtain ⟨B2, hB2i, hB2s, rfl⟩ := h2
  have hle1 : B1.length ≤ B2.length :=
    steinitz_exchange hB1i (fun u hu => (hB2s u).mpr ((hB1s u).mp (inSpan_mem hu)))
  have hle2 : B2.length ≤ B1.length :=
    steinitz_exchange hB2i (fun u hu => (hB1s u).mpr ((hB2s u).mp (inSpan_mem hu)))
  omega

noncomputable def rank {n : Nat} (S : List (Vec n)) : Nat :=
  Classical.choose (exists_rank S)

theorem rank_spec {n : Nat} (S : List (Vec n)) : HasRank S (rank S) :=
  Classical.choose_spec (exists_rank S)

theorem rank_eq_of_hasRank {n : Nat} {S : List (Vec n)} {r : Nat} (h : HasRank S r) :
    rank S = r :=
  hasRank_unique (rank_spec S) h

theorem linIndep_le_rank {n : Nat} {U S : List (Vec n)}
    (hU : LinIndep U) (hUS : ∀ u ∈ U, InSpan S u) : U.length ≤ rank S := by
  obtain ⟨B, _, hBs, hBlen⟩ := rank_spec S
  rw [← hBlen]
  exact steinitz_exchange hU (fun u hu => (hBs u).mpr (hUS u hu))

theorem rank_le_of_span {n : Nat} {S T : List (Vec n)}
    (hST : ∀ s ∈ S, InSpan T s) : rank S ≤ rank T := by
  obtain ⟨B, hBi, hBs, hBlen⟩ := rank_spec S
  rw [← hBlen]
  exact linIndep_le_rank hBi (fun b hb => spanSub_of_mem hST b ((hBs b).mp (inSpan_mem hb)))

theorem rank_le_length {n : Nat} (S : List (Vec n)) : rank S ≤ S.length := by
  obtain ⟨B, hBi, hBs, hBlen⟩ := rank_spec S
  rw [← hBlen]
  exact steinitz_exchange hBi (fun b hb => (hBs b).mp (inSpan_mem hb))

/-! ### Nondegenerate bilinear form and orthogonal complement rank bound -/

structure NondegBilinear (n : Nat) where
  pair : Vec n → Vec n → Rat
  add_left : ∀ u v w, pair (vadd u v) w = pair u w + pair v w
  smul_left : ∀ c u w, pair (vsmul c u) w = c * pair u w
  add_right : ∀ u v w, pair u (vadd v w) = pair u v + pair u w
  smul_right : ∀ c u v, pair u (vsmul c v) = c * pair u v
  nondeg_left : ∀ u, (∀ w, pair u w = 0) → u = vzero

theorem NondegBilinear.zero_left {n : Nat} (B : NondegBilinear n) (w : Vec n) :
    B.pair vzero w = 0 := by
  have := B.smul_left 0 vzero w
  simpa [vsmul_zero, Rat.zero_mul] using this

theorem NondegBilinear.zero_right {n : Nat} (B : NondegBilinear n) (u : Vec n) :
    B.pair u vzero = 0 := by
  have := B.smul_right 0 u vzero
  simpa [vsmul_zero, Rat.zero_mul] using this

theorem NondegBilinear.sub_left {n : Nat} (B : NondegBilinear n) (u v w : Vec n) :
    B.pair (vsub u v) w = B.pair u w - B.pair v w := by
  rw [vsub_eq_vadd_neg, B.add_left, B.smul_left]
  simp [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]

theorem NondegBilinear.sub_right {n : Nat} (B : NondegBilinear n) (u v w : Vec n) :
    B.pair u (vsub v w) = B.pair u v - B.pair u w := by
  rw [vsub_eq_vadd_neg, B.add_right, B.smul_right]
  simp [Rat.sub_eq_add_neg, Rat.neg_mul, Rat.one_mul]

theorem NondegBilinear.linComb_right_eq_zero {n : Nat} (B : NondegBilinear n) (u : Vec n) :
    (S : List (Vec n)) → (c : Fin S.length → Rat) →
    (∀ s ∈ S, B.pair u s = 0) → B.pair u (linComb S c) = 0
  | [], _, _ => B.zero_right u
  | v :: vs, c, h => by
    simp only [linComb, B.add_right, B.smul_right]
    rw [h v (List.mem_cons_self ..), Rat.mul_zero, Rat.zero_add]
    exact B.linComb_right_eq_zero u vs _ (fun s hs => h s (List.mem_cons_of_mem v hs))

theorem NondegBilinear.linComb_left_eq_zero {n : Nat} (B : NondegBilinear n) (w : Vec n) :
    (S : List (Vec n)) → (c : Fin S.length → Rat) →
    (∀ s ∈ S, B.pair s w = 0) → B.pair (linComb S c) w = 0
  | [], _, _ => B.zero_left w
  | v :: vs, c, h => by
    simp only [linComb, B.add_left, B.smul_left]
    rw [h v (List.mem_cons_self ..), Rat.mul_zero, Rat.zero_add]
    exact B.linComb_left_eq_zero w vs _ (fun s hs => h s (List.mem_cons_of_mem v hs))

private theorem NondegBilinear.linComb_dual_eval {n : Nat} (B : NondegBilinear n) :
    (W Y : List (Vec n)) → (hlen : Y.length = W.length) →
    (hdual : ∀ (i : Fin W.length) (j : Fin Y.length),
      B.pair W[i.val] Y[j.val] = if i.val = j.val then 1 else 0) →
    (i : Fin W.length) → (c : Fin Y.length → Rat) →
    B.pair W[i.val] (linComb Y c) = c ⟨i.val, hlen.symm ▸ i.isLt⟩
  | [], [], _, _, i, _ => Fin.elim0 i
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _ => by simp at hlen
  | w :: ws, y :: ys, hlen, hdual, ⟨0, _⟩, c => by
    simp only [List.getElem_cons_zero, linComb, B.add_right, B.smul_right]
    have h00 := hdual ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩
    simp only [List.getElem_cons_zero, ↓reduceIte] at h00
    rw [h00, Rat.mul_one]
    have hrest : B.pair w (linComb ys (fun k => c ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) = 0 := by
      apply B.linComb_right_eq_zero
      intro s hs
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
      have h0j := hdual ⟨0, Nat.zero_lt_succ _⟩ ⟨j + 1, Nat.succ_lt_succ hj⟩
      simpa using h0j
    rw [hrest, Rat.add_zero]
  | w :: ws, y :: ys, hlen, hdual, ⟨k + 1, hk⟩, c => by
    simp only [List.getElem_cons_succ, linComb, B.add_right, B.smul_right]
    have hk0 := hdual ⟨k + 1, hk⟩ ⟨0, Nat.zero_lt_succ _⟩
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.succ_ne_zero, ↓reduceIte] at hk0
    rw [hk0, Rat.mul_zero, Rat.zero_add]
    have hlen' : ys.length = ws.length := Nat.succ.inj hlen
    have hdual' : ∀ (i : Fin ws.length) (j : Fin ys.length),
        B.pair ws[i.val] ys[j.val] = if i.val = j.val then 1 else 0 := by
      intro i j
      have := hdual ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      simpa using this
    exact B.linComb_dual_eval ws ys hlen' hdual' ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      (fun j => c ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

private theorem NondegBilinear.linComb_left_sum {n : Nat} (B : NondegBilinear n) :
    (W Y : List (Vec n)) → (hlen : Y.length = W.length) → (u x : Vec n) →
    B.pair (linComb W (fun j => B.pair u (Y[j.val]'(hlen.symm ▸ j.isLt)))) x =
    B.pair u (linComb Y (fun j => B.pair (W[j.val]'(hlen ▸ j.isLt)) x))
  | [], [], _, _, _ => by simp [linComb, B.zero_left, B.zero_right]
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | w :: ws, y :: ys, hlen, u, x => by
    simp only [linComb, B.add_left, B.smul_left, B.add_right, B.smul_right, List.getElem_cons_zero]
    rw [Rat.mul_comm (B.pair u y) (B.pair w x)]
    congr 1
    exact B.linComb_left_sum ws ys (Nat.succ.inj hlen) u x

/-- Dual basis lemma: every linearly independent list `W` has a dual list `Y` with `B(W_i, Y_j) = δ_{ij}`. -/
theorem NondegBilinear.exists_dual {n : Nat} (B : NondegBilinear n) :
    (W : List (Vec n)) → LinIndep W →
    ∃ Y : List (Vec n), ∃ hlen : Y.length = W.length,
      ∀ (i : Fin W.length) (j : Fin Y.length),
        B.pair W[i.val] Y[j.val] = if i.val = j.val then 1 else 0
  | [], _ => ⟨[], rfl, fun i => Fin.elim0 i⟩
  | w :: ws, hW => by
    have ⟨hws, hwNot⟩ := linIndep_cons_iff.mp hW
    obtain ⟨Ys, hlen, hdual⟩ := B.exists_dual ws hws
    have hy0_ex : ∃ y0 : Vec n, (∀ i : Fin ws.length, B.pair ws[i.val] y0 = 0) ∧ B.pair w y0 ≠ 0 := by
      apply Classical.byContradiction
      intro hnone
      have himp : ∀ y : Vec n, (∀ i : Fin ws.length, B.pair ws[i.val] y = 0) → B.pair w y = 0 := by
        intro y hy
        exact Classical.byContradiction (fun hne => hnone ⟨y, hy, hne⟩)
      have hall : ∀ x : Vec n,
          B.pair (vsub w (linComb ws (fun j => B.pair w (Ys[j.val]'(hlen.symm ▸ j.isLt))))) x = 0 := by
        intro x
        let y := vsub x (linComb Ys (fun j => B.pair (ws[j.val]'(hlen ▸ j.isLt)) x))
        have hy : ∀ i : Fin ws.length, B.pair ws[i.val] y = 0 := by
          intro i
          simp only [y, B.sub_right]
          rw [B.linComb_dual_eval ws Ys hlen hdual i]
          exact Rat.sub_self
        have hwy := himp y hy
        simp only [y, B.sub_right] at hwy
        rw [B.sub_left, B.linComb_left_sum ws Ys hlen w x]
        exact hwy
      have hzero := B.nondeg_left _ hall
      apply hwNot
      refine ⟨fun j => B.pair w (Ys[j.val]'(hlen.symm ▸ j.isLt)), ?_⟩
      have := vadd_vsub_cancel w (linComb ws (fun j => B.pair w (Ys[j.val]'(hlen.symm ▸ j.isLt))))
      rw [hzero, vzero_add] at this
      exact this
    obtain ⟨y0raw, hy0_orth, hy0_ne⟩ := hy0_ex
    let y0 := vsmul (B.pair w y0raw)⁻¹ y0raw
    have hy0_w : B.pair w y0 = 1 := by
      simp only [y0, B.smul_right]
      exact Rat.inv_mul_cancel _ hy0_ne
    have hy0_ws : ∀ i : Fin ws.length, B.pair ws[i.val] y0 = 0 := by
      intro i
      simp only [y0, B.smul_right, hy0_orth i, Rat.mul_zero]
    let Ys' := Ys.map (fun y => vsub y (vsmul (B.pair w y) y0))
    refine ⟨y0 :: Ys', by simp [Ys', hlen], ?_⟩
    intro i j
    cases i with
    | mk ii hii =>
      cases j with
      | mk jj hjj =>
        cases ii with
        | zero =>
          cases jj with
          | zero => simpa using hy0_w
          | succ jj' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Ys', List.getElem_map,
              B.sub_right, B.smul_right, hy0_w, Rat.mul_one, Rat.sub_self]
            rfl
        | succ ii' =>
          cases jj with
          | zero =>
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            rw [hy0_ws ⟨ii', Nat.lt_of_succ_lt_succ hii⟩]
            rfl
          | succ jj' =>
            simp only [List.getElem_cons_succ, Ys', List.getElem_map, B.sub_right, B.smul_right]
            rw [hy0_ws ⟨ii', Nat.lt_of_succ_lt_succ hii⟩, Rat.mul_zero, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]
            have h := hdual ⟨ii', Nat.lt_of_succ_lt_succ hii⟩ ⟨jj', by simp [Ys'] at hjj; omega⟩
            simpa using h

/-- Orthogonal complement rank bound: if `W` is linearly independent of length `r`
    and `Z` is linearly independent of length `m` in `W^⊥`, then `m + r ≤ n`. -/
theorem NondegBilinear.perp_rank_bound {n : Nat} (B : NondegBilinear n)
    {W Z : List (Vec n)} (hW : LinIndep W) (hZ : LinIndep Z)
    (horth : ∀ w ∈ W, ∀ z ∈ Z, B.pair w z = 0) :
    Z.length + W.length ≤ n := by
  obtain ⟨Y, hlen, hdual⟩ := B.exists_dual W hW
  have hZY : LinIndep (Z ++ Y) := by
    intro c hc
    rw [linComb_append] at hc
    let a : Fin Z.length → Rat := fun i => c ⟨i.val, by simp only [List.length_append]; omega⟩
    let b : Fin Y.length → Rat := fun j => c ⟨Z.length + j.val, by simp only [List.length_append]; omega⟩
    have hb : ∀ j : Fin Y.length, b j = 0 := by
      intro j
      let i : Fin W.length := ⟨j.val, hlen ▸ j.isLt⟩
      have hpair := congrArg (B.pair W[i.val]) hc
      rw [B.zero_right, B.add_right] at hpair
      have hz0 : B.pair W[i.val] (linComb Z a) = 0 :=
        B.linComb_right_eq_zero W[i.val] Z a (fun z hz => horth W[i.val] (List.getElem_mem _) z hz)
      rw [hz0, Rat.zero_add] at hpair
      have hy := B.linComb_dual_eval W Y hlen hdual i b
      rw [hy] at hpair
      exact hpair
    have hy0 : linComb Y b = vzero := by
      rw [linComb_congr hb, linComb_zero]
    have hz_zero : linComb Z a = vzero := by
      have : vadd (linComb Z a) (linComb Y b) = vzero := hc
      rwa [hy0, vadd_zero] at this
    have ha : ∀ i : Fin Z.length, a i = 0 := hZ a hz_zero
    intro k
    by_cases hk : k.val < Z.length
    · exact ha ⟨k.val, hk⟩
    · have hkj : k.val - Z.length < Y.length := by
        have := k.isLt; simp [List.length_append] at this; omega
      have h := hb ⟨k.val - Z.length, hkj⟩
      simpa [b, Nat.add_sub_of_le (Nat.le_of_not_lt hk)] using h
  have hle := linIndep_le_dim hZY
  simp only [List.length_append, hlen] at hle
  exact hle

end AlonDefant
