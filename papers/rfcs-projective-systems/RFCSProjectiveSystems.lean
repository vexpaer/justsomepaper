/-!
# Resolution of Conjecture 1 (Problem 5.1) of Li, Li, and Luo (arXiv:2610.42006v1)

This file provides a completely self-contained, zero-`sorry`, zero-dependency Lean 4 formalization
of the complete resolution of Conjecture 1 / Problem 5.1 from:
  Shitao Li, Yang Li, and Gaojun Luo,
  "Extremal character spectra of finite projective systems",
  arXiv:2610.42006v1 (30 Oct 2026).

Main results formalized:
1. `boosted_covering_bound`: For any field `F`, any `d`-dimensional subspace `V` of `F^k`,
   any finitely supported weighted projective system `M` supported in `V`, and any `a : Nat`,
   if every `x < char M V` lies in `[char M W, char M W + (d - dim W) + a]` for some proper
   subspace `W < V`, then `char M V ≤ (2 ^ d - 1) * (a + 2)`.
2. `boosted_covering_sharp`: The bound `(2 ^ d - 1) * (a + 2)` is attained for all `d, a : Nat`.
3. `rfcs_necessity`: Every `r`-FCS projective `[n, k]` system over `F` satisfies
   `n - r + 1 < 2 ^ (k - r + 1)`.
4. `rfcs_sufficiency`: Whenever `1 ≤ r ≤ k ≤ n` and `n - r + 1 < 2 ^ (k - r + 1)`, there
   exists an `r`-FCS projective `[n, k]` system over `F`.
5. `conjecture1_full_characterization`: The full biconditional characterizing the existence of
   `r`-FCS projective `[n, k]` systems over any field `F`.
-/

namespace RFCS

/-- Classical boolean decision without polluting typeclass search for `omega`. -/
noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

@[simp] theorem propBool_eq_true (P : Prop) : propBool P = true ↔ P := by
  unfold propBool
  exact Iff.of_eq (@decide_eq_true_eq P (Classical.propDecidable P))

@[simp] theorem propBool_eq_false (P : Prop) : propBool P = false ↔ ¬ P := by
  unfold propBool
  exact @decide_eq_false_iff_not P (Classical.propDecidable P)

theorem propBool_pos {P : Prop} (h : P) : propBool P = true :=
  (propBool_eq_true P).mpr h

theorem propBool_neg {P : Prop} (h : ¬ P) : propBool P = false :=
  (propBool_eq_false P).mpr h

theorem nodup_map_of_inj {α β : Type _} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hba⟩
    exact hnd.1 (hinj b a hba ▸ hb)

/-! ## Section 1: Fields and Coordinate Vector Spaces `F^k` -/

class Field (F : Type u) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_comm : ∀ a b : F, add a b = add b a
  add_neg : ∀ a : F, add a (neg a) = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  mul_comm : ∀ a b : F, mul a b = mul b a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a : F, a ≠ zero → mul a (inv a) = one

section FieldLemmas

variable {F : Type u} [Field F]

theorem add_zero (a : F) : Field.add a Field.zero = a := by
  rw [Field.add_comm, Field.zero_add]

theorem neg_add (a : F) : Field.add (Field.neg a) a = Field.zero := by
  rw [Field.add_comm, Field.add_neg]

theorem mul_one (a : F) : Field.mul a Field.one = a := by
  rw [Field.mul_comm, Field.one_mul]

theorem right_distrib (a b c : F) :
    Field.mul (Field.add a b) c = Field.add (Field.mul a c) (Field.mul b c) := by
  rw [Field.mul_comm, Field.left_distrib, Field.mul_comm c a, Field.mul_comm c b]

theorem inv_mul (a : F) (h : a ≠ Field.zero) : Field.mul (Field.inv a) a = Field.one := by
  rw [Field.mul_comm, Field.mul_inv a h]

theorem add_left_cancel {a b c : F} (h : Field.add a b = Field.add a c) : b = c := by
  have h1 : Field.add (Field.neg a) (Field.add a b) = Field.add (Field.neg a) (Field.add a c) :=
    congrArg (Field.add (Field.neg a)) h
  rw [← Field.add_assoc, ← Field.add_assoc, neg_add, Field.zero_add, Field.zero_add] at h1
  exact h1

theorem zero_mul (a : F) : Field.mul Field.zero a = Field.zero := by
  have h : Field.add (Field.mul Field.zero a) (Field.mul Field.zero a) =
      Field.add (Field.mul Field.zero a) Field.zero := by
    rw [← right_distrib, Field.zero_add, add_zero]
  exact add_left_cancel h

theorem mul_zero (a : F) : Field.mul a Field.zero = Field.zero := by
  rw [Field.mul_comm, zero_mul]

theorem neg_eq_of_add_eq_zero {a b : F} (h : Field.add a b = Field.zero) : b = Field.neg a := by
  have h1 : Field.add a b = Field.add a (Field.neg a) := by rw [h, Field.add_neg]
  exact add_left_cancel h1

theorem neg_zero : Field.neg (Field.zero : F) = Field.zero := by
  symm; exact neg_eq_of_add_eq_zero (Field.zero_add Field.zero)

theorem neg_neg (a : F) : Field.neg (Field.neg a) = a := by
  symm; exact neg_eq_of_add_eq_zero (neg_add a)

theorem neg_mul (a b : F) : Field.mul (Field.neg a) b = Field.neg (Field.mul a b) := by
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, Field.add_neg, zero_mul]

theorem mul_neg (a b : F) : Field.mul a (Field.neg b) = Field.neg (Field.mul a b) := by
  rw [Field.mul_comm, neg_mul, Field.mul_comm]

theorem one_ne_zero : (Field.one : F) ≠ Field.zero := fun h => Field.zero_ne_one h.symm

end FieldLemmas

abbrev Vec (F : Type u) (k : Nat) := Fin k → F

section VecSpace

variable {F : Type u} [Field F] {k : Nat}

def vzero : Vec F k := fun _ => Field.zero
def vadd (u v : Vec F k) : Vec F k := fun i => Field.add (u i) (v i)
def vneg (u : Vec F k) : Vec F k := fun i => Field.neg (u i)
def vsub (u v : Vec F k) : Vec F k := vadd u (vneg v)
def vsmul (c : F) (u : Vec F k) : Vec F k := fun i => Field.mul c (u i)

def stdBasis (j : Fin k) : Vec F k :=
  fun i => if i = j then Field.one else Field.zero

theorem vadd_assoc (u v w : Vec F k) : vadd (vadd u v) w = vadd u (vadd v w) := by
  funext i; exact Field.add_assoc _ _ _

theorem vadd_comm (u v : Vec F k) : vadd u v = vadd v u := by
  funext i; exact Field.add_comm _ _

theorem vzero_add (u : Vec F k) : vadd vzero u = u := by
  funext i; exact Field.zero_add _

theorem vadd_zero (u : Vec F k) : vadd u vzero = u := by
  funext i; exact add_zero _

theorem vadd_neg (u : Vec F k) : vadd u (vneg u) = vzero := by
  funext i; exact Field.add_neg _

theorem vneg_add (u : Vec F k) : vadd (vneg u) u = vzero := by
  funext i; exact neg_add _

theorem vsmul_zero_scalar (u : Vec F k) : vsmul Field.zero u = vzero := by
  funext i; exact zero_mul _

theorem vsmul_zero_vec (c : F) : vsmul c (vzero : Vec F k) = vzero := by
  funext i; exact mul_zero _

theorem vsmul_one (u : Vec F k) : vsmul Field.one u = u := by
  funext i; exact Field.one_mul _

theorem vsmul_mul (a b : F) (u : Vec F k) : vsmul a (vsmul b u) = vsmul (Field.mul a b) u := by
  funext i; exact (Field.mul_assoc a b (u i)).symm

theorem vsmul_add (c : F) (u v : Vec F k) :
    vsmul c (vadd u v) = vadd (vsmul c u) (vsmul c v) := by
  funext i; exact Field.left_distrib c (u i) (v i)

theorem vadd_smul (a b : F) (u : Vec F k) :
    vsmul (Field.add a b) u = vadd (vsmul a u) (vsmul b u) := by
  funext i; exact right_distrib a b (u i)

theorem vneg_eq_smul (u : Vec F k) : vneg u = vsmul (Field.neg Field.one) u := by
  funext i
  change Field.neg (u i) = Field.mul (Field.neg Field.one) (u i)
  rw [neg_mul, Field.one_mul]

theorem vsub_add_right (a b : Vec F k) : vsub (vadd a b) b = a := by
  unfold vsub
  rw [vadd_assoc, vadd_neg, vadd_zero]

theorem vsub_add_left (a b : Vec F k) : vsub (vadd a b) a = b := by
  rw [vadd_comm, vsub_add_right]

theorem stdBasis_ne_zero (j : Fin k) : (stdBasis (F := F) j) ≠ vzero := by
  intro h
  have hj := congrFun h j
  simp [stdBasis, vzero] at hj
  exact one_ne_zero hj

/-! ### Linear Combinations, Span, and Linear Independence -/

def linComb : List (F × Vec F k) → Vec F k
  | [] => vzero
  | (c, v) :: rest => vadd (vsmul c v) (linComb rest)

theorem linComb_append (l₁ l₂ : List (F × Vec F k)) :
    linComb (l₁ ++ l₂) = vadd (linComb l₁) (linComb l₂) := by
  induction l₁ with
  | nil => simp [linComb, vzero_add]
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp [linComb, ih, vadd_assoc]

theorem vsmul_linComb (a : F) (l : List (F × Vec F k)) :
    vsmul a (linComb l) = linComb (l.map fun p => (Field.mul a p.1, p.2)) := by
  induction l with
  | nil => simp [linComb, vsmul_zero_vec]
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp [linComb, vsmul_add, vsmul_mul, ih]

def InSpan (S : List (Vec F k)) (v : Vec F k) : Prop :=
  ∃ l : List (F × Vec F k), (∀ p ∈ l, p.2 ∈ S) ∧ linComb l = v

theorem inSpan_zero (S : List (Vec F k)) : InSpan S vzero :=
  ⟨[], by simp, rfl⟩

theorem inSpan_mem {S : List (Vec F k)} {v : Vec F k} (hv : v ∈ S) : InSpan S v :=
  ⟨[(Field.one, v)], by intro p hp; simp at hp; rw [hp]; exact hv,
    by simp [linComb, vsmul_one, vadd_zero]⟩

theorem inSpan_add {S : List (Vec F k)} {u v : Vec F k}
    (hu : InSpan S u) (hv : InSpan S v) : InSpan S (vadd u v) := by
  rcases hu with ⟨l₁, h₁, rfl⟩
  rcases hv with ⟨l₂, h₂, rfl⟩
  refine ⟨l₁ ++ l₂, ?_, linComb_append l₁ l₂⟩
  intro p hp
  rw [List.mem_append] at hp
  cases hp with
  | inl h => exact h₁ p h
  | inr h => exact h₂ p h

theorem inSpan_smul {S : List (Vec F k)} {u : Vec F k} (c : F) (hu : InSpan S u) :
    InSpan S (vsmul c u) := by
  rcases hu with ⟨l, hl, rfl⟩
  refine ⟨l.map (fun p => (Field.mul c p.1, p.2)), ?_, (vsmul_linComb c l).symm⟩
  intro p hp
  rw [List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact hl q hq

theorem inSpan_neg {S : List (Vec F k)} {u : Vec F k} (hu : InSpan S u) :
    InSpan S (vneg u) := by
  rw [vneg_eq_smul]; exact inSpan_smul _ hu

theorem inSpan_sub {S : List (Vec F k)} {u v : Vec F k}
    (hu : InSpan S u) (hv : InSpan S v) : InSpan S (vsub u v) :=
  inSpan_add hu (inSpan_neg hv)

theorem inSpan_mono {S₁ S₂ : List (Vec F k)} (hsub : ∀ v ∈ S₁, v ∈ S₂)
    {v : Vec F k} (hv : InSpan S₁ v) : InSpan S₂ v := by
  rcases hv with ⟨l, hl, rfl⟩
  exact ⟨l, fun p hp => hsub p.2 (hl p hp), rfl⟩

theorem inSpan_trans {S₁ S₂ : List (Vec F k)} (h : ∀ v ∈ S₁, InSpan S₂ v)
    {v : Vec F k} (hv : InSpan S₁ v) : InSpan S₂ v := by
  rcases hv with ⟨l, hl, rfl⟩
  induction l with
  | nil => exact inSpan_zero S₂
  | cons p rest ih =>
    rcases p with ⟨c, w⟩
    have hw : InSpan S₂ w := h w (hl (c, w) (by simp))
    have hrest : InSpan S₂ (linComb rest) := ih (fun q hq => hl q (by simp [hq]))
    exact inSpan_add (inSpan_smul c hw) hrest

theorem inSpan_cons_iff {w : Vec F k} {S : List (Vec F k)} {v : Vec F k} :
    InSpan (w :: S) v ↔ ∃ c : F, ∃ u : Vec F k, InSpan S u ∧ v = vadd (vsmul c w) u := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact ⟨Field.zero, vzero, inSpan_zero S, by simp [linComb, vsmul_zero_scalar, vzero_add]⟩
    | cons p rest ih =>
      rcases p with ⟨c, x⟩
      have hx : x ∈ w :: S := hl (c, x) (by simp)
      rcases ih (fun q hq => hl q (by simp [hq])) with ⟨c', u, hu, hrest⟩
      rw [List.mem_cons] at hx
      cases hx with
      | inl hxw =>
        subst hxw
        refine ⟨Field.add c c', u, hu, ?_⟩
        simp only [linComb, hrest, vadd_smul, vadd_assoc]
      | inr hxS =>
        refine ⟨c', vadd (vsmul c x) u, inSpan_add (inSpan_smul c (inSpan_mem hxS)) hu, ?_⟩
        simp only [linComb, hrest]
        rw [← vadd_assoc, vadd_comm (vsmul c x) (vsmul c' w), vadd_assoc]
  · rintro ⟨c, u, hu, rfl⟩
    exact inSpan_add (inSpan_smul c (inSpan_mem (by simp))) (inSpan_mono (by intro x hx; simp [hx]) hu)

theorem inSpan_append_iff {S₁ S₂ : List (Vec F k)} {v : Vec F k} :
    InSpan (S₁ ++ S₂) v ↔ ∃ u₁ u₂ : Vec F k, InSpan S₁ u₁ ∧ InSpan S₂ u₂ ∧ v = vadd u₁ u₂ := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact ⟨vzero, vzero, inSpan_zero _, inSpan_zero _, by simp [linComb, vzero_add]⟩
    | cons p rest ih =>
      rcases p with ⟨c, x⟩
      rcases ih (fun q hq => hl q (by simp [hq])) with ⟨u₁, u₂, hu₁, hu₂, hrest⟩
      have hx := hl (c, x) (by simp)
      rw [List.mem_append] at hx
      cases hx with
      | inl hx₁ =>
        refine ⟨vadd (vsmul c x) u₁, u₂, inSpan_add (inSpan_smul c (inSpan_mem hx₁)) hu₁, hu₂, ?_⟩
        simp [linComb, hrest, vadd_assoc]
      | inr hx₂ =>
        refine ⟨u₁, vadd (vsmul c x) u₂, hu₁, inSpan_add (inSpan_smul c (inSpan_mem hx₂)) hu₂, ?_⟩
        simp only [linComb, hrest]
        rw [← vadd_assoc, vadd_comm (vsmul c x) u₁, vadd_assoc]
  · rintro ⟨u₁, u₂, hu₁, hu₂, rfl⟩
    exact inSpan_add (inSpan_mono (fun x hx => List.mem_append_left _ hx) hu₁)
      (inSpan_mono (fun x hx => List.mem_append_right _ hx) hu₂)

inductive LinIndep : List (Vec F k) → Prop
  | nil : LinIndep []
  | cons {v : Vec F k} {L : List (Vec F k)} :
      ¬ InSpan L v → LinIndep L → LinIndep (v :: L)

theorem linIndep_ne_zero {v : Vec F k} {L : List (Vec F k)} (h : LinIndep (v :: L)) :
    v ≠ vzero := by
  cases h with
  | cons hv _ => intro h0; subst h0; exact hv (inSpan_zero L)

theorem linIndep_tail {v : Vec F k} {L : List (Vec F k)} (h : LinIndep (v :: L)) :
    LinIndep L := by
  cases h with | cons _ hL => exact hL

theorem linIndep_head_not_inSpan {v : Vec F k} {L : List (Vec F k)} (h : LinIndep (v :: L)) :
    ¬ InSpan L v := by
  cases h with | cons hv _ => exact hv

theorem linIndep_swap {a b : Vec F k} {L : List (Vec F k)}
    (h : LinIndep (a :: b :: L)) : LinIndep (b :: a :: L) := by
  cases h with
  | cons ha h' =>
    cases h' with
    | cons hb hL =>
      apply LinIndep.cons
      · intro hba
        rw [inSpan_cons_iff] at hba
        rcases hba with ⟨c, u, hu, hbu⟩
        by_cases hc : c = Field.zero
        · subst hc; rw [vsmul_zero_scalar, vzero_add] at hbu; subst hbu; exact hb hu
        · apply ha
          have ha_eq : a = vsmul (Field.inv c) (vsub b u) := by
            rw [hbu, vsub_add_right, vsmul_mul, inv_mul c hc, vsmul_one]
          rw [ha_eq]
          exact inSpan_smul _ (inSpan_sub (inSpan_mem (by simp))
            (inSpan_mono (fun x hx => by simp [hx]) hu))
      · exact LinIndep.cons (fun haL => ha (inSpan_mono (fun x hx => by simp [hx]) haL)) hL

theorem span_replace_mem {S : List (Vec F k)} {v : Vec F k}
    (hv : InSpan S v) (hne : v ≠ vzero) :
    ∃ S' : List (Vec F k), S'.length + 1 = S.length ∧
      (∀ x ∈ S, InSpan (v :: S') x) := by
  induction S generalizing v with
  | nil =>
    rcases hv with ⟨l, hl, rfl⟩
    cases l with
    | nil => exact False.elim (hne rfl)
    | cons p _ => exact False.elim (by simpa using hl p (by simp))
  | cons s rest ih =>
    rw [inSpan_cons_iff] at hv
    rcases hv with ⟨c, u, hu, hvu⟩
    by_cases hc : c = Field.zero
    · subst hc
      rw [vsmul_zero_scalar, vzero_add] at hvu
      subst hvu
      rcases ih hu hne with ⟨S', hlen, hspan⟩
      refine ⟨s :: S', by simp [hlen], ?_⟩
      intro x hx
      rw [List.mem_cons] at hx
      cases hx with
      | inl h => subst h; exact inSpan_mem (by simp)
      | inr h =>
        exact inSpan_mono (by
          intro y hy
          rw [List.mem_cons] at hy
          cases hy with
          | inl h1 => subst h1; simp
          | inr h1 => simp [h1]) (hspan x h)
    · refine ⟨rest, rfl, ?_⟩
      intro x hx
      rw [List.mem_cons] at hx
      cases hx with
      | inl hxs =>
        subst hxs
        have hs_eq : x = vsmul (Field.inv c) (vsub v u) := by
          rw [hvu, vsub_add_right, vsmul_mul, inv_mul c hc, vsmul_one]
        rw [hs_eq]
        exact inSpan_smul _ (inSpan_sub (inSpan_mem (by simp))
          (inSpan_mono (fun y hy => by simp [hy]) hu))
      | inr hxrest =>
        exact inSpan_mem (by simp [hxrest])

/-- **Steinitz Exchange Lemma**: any linearly independent list contained in the span of `S`
    has length at most `S.length`. -/
theorem steinitz_le : ∀ {L S : List (Vec F k)},
    LinIndep L → (∀ v ∈ L, InSpan S v) → L.length ≤ S.length := by
  intro L S
  suffices h : ∀ n : Nat, ∀ {L S : List (Vec F k)}, L.length = n →
      LinIndep L → (∀ v ∈ L, InSpan S v) → L.length ≤ S.length from
    h L.length rfl
  intro n
  induction n with
  | zero =>
    intro L S hlen _ _
    omega
  | succ n' ih =>
    intro L S hlen hli hspan
    cases L with
    | nil => simp at hlen
    | cons v rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hv_ne : v ≠ vzero := linIndep_ne_zero hli
      have hv_in : InSpan S v := hspan v (by simp)
      rcases span_replace_mem hv_in hv_ne with ⟨S', hS'len, hS'span⟩
      have hrest_span : ∀ w ∈ rest, InSpan (v :: S') w := fun w hw =>
        inSpan_trans hS'span (hspan w (by simp [hw]))
      have hgen : ∀ (R : List (Vec F k)), LinIndep (v :: R) → (∀ w ∈ R, InSpan (v :: S') w) →
          ∃ U : List (Vec F k), U.length = R.length ∧ LinIndep (v :: U) ∧
            (∀ u ∈ U, InSpan S' u) ∧ (∀ x, InSpan (v :: U) x ↔ InSpan (v :: R) x) := by
        intro R
        induction R with
        | nil =>
          intro hR _
          exact ⟨[], rfl, hR, by simp, fun _ => Iff.rfl⟩
        | cons w rs ihr =>
          intro hR hRspan
          have hli_vrs : LinIndep (v :: rs) := by
            apply LinIndep.cons
            · intro hsp
              exact linIndep_head_not_inSpan hR (inSpan_mono (fun x hx => by simp [hx]) hsp)
            · exact linIndep_tail (linIndep_tail hR)
          rcases ihr hli_vrs (fun x hx => hRspan x (by simp [hx])) with
            ⟨U', hU'len, hU'li, hU'span, hU'eq⟩
          rcases (inSpan_cons_iff).mp (hRspan w (by simp)) with ⟨c, u, huS', hwu⟩
          have hu_not : ¬ InSpan (v :: U') u := by
            intro hu_in
            have hu_vrs : InSpan (v :: rs) u := (hU'eq u).mp hu_in
            have hw_vrs : InSpan (v :: rs) w := by
              rw [hwu]
              exact inSpan_add (inSpan_smul c (inSpan_mem (by simp))) hu_vrs
            have hswap := linIndep_swap hR
            exact linIndep_head_not_inSpan hswap hw_vrs
          have hli_vuU' : LinIndep (v :: u :: U') := by
            apply linIndep_swap
            exact LinIndep.cons hu_not hU'li
          refine ⟨u :: U', by simp [hU'len], hli_vuU', ?_, ?_⟩
          · intro x hx
            rw [List.mem_cons] at hx
            cases hx with
            | inl h => subst h; exact huS'
            | inr h => exact hU'span x h
          · intro x
            constructor
            · intro hx
              apply inSpan_trans (S₁ := v :: u :: U') _ hx
              intro y hy
              rw [List.mem_cons] at hy
              cases hy with
              | inl h => subst h; exact inSpan_mem (by simp)
              | inr hy' =>
                rw [List.mem_cons] at hy'
                cases hy' with
                | inl h =>
                  subst h
                  have hy_eq : y = vsub w (vsmul c v) := by
                    rw [hwu, vsub_add_left]
                  rw [hy_eq]
                  exact inSpan_sub (inSpan_mem (by simp)) (inSpan_smul c (inSpan_mem (by simp)))
                | inr hyU' =>
                  have hy_vrs : InSpan (v :: rs) y := (hU'eq y).mp (inSpan_mem (by simp [hyU']))
                  exact inSpan_mono (fun z hz => by
                    rw [List.mem_cons] at hz
                    cases hz with
                    | inl h => subst h; simp
                    | inr h => simp [h]) hy_vrs
            · intro hx
              apply inSpan_trans (S₁ := v :: w :: rs) _ hx
              intro y hy
              rw [List.mem_cons] at hy
              cases hy with
              | inl h => subst h; exact inSpan_mem (by simp)
              | inr hy' =>
                rw [List.mem_cons] at hy'
                cases hy' with
                | inl h =>
                  subst h
                  rw [hwu]
                  exact inSpan_add (inSpan_smul c (inSpan_mem (by simp))) (inSpan_mem (by simp))
                | inr hyrs =>
                  have hy_vU' : InSpan (v :: U') y := (hU'eq y).mpr (inSpan_mem (by simp [hyrs]))
                  exact inSpan_mono (fun z hz => by
                    rw [List.mem_cons] at hz
                    cases hz with
                    | inl h => subst h; simp
                    | inr h => simp [h]) hy_vU'
      rcases hgen rest hli hrest_span with ⟨U, hUlen, hUli, hUspan, _⟩
      have hle : U.length ≤ S'.length := ih (by omega) (linIndep_tail hUli) hUspan
      simp only [List.length_cons]
      omega

/-! ## Section 2: Subspaces, Bases, and Dimension Theory -/

structure Subspace (F : Type u) [Field F] (k : Nat) where
  mem : Vec F k → Prop
  zero_mem : mem vzero
  add_mem : ∀ {u v}, mem u → mem v → mem (vadd u v)
  smul_mem : ∀ (c : F) {u}, mem u → mem (vsmul c u)

theorem Subspace.neg_mem (W : Subspace F k) {u : Vec F k} (hu : W.mem u) : W.mem (vneg u) := by
  rw [vneg_eq_smul]; exact W.smul_mem _ hu

theorem Subspace.sub_mem (W : Subspace F k) {u v : Vec F k} (hu : W.mem u) (hv : W.mem v) :
    W.mem (vsub u v) :=
  W.add_mem hu (W.neg_mem hv)

theorem Subspace.inSpan_mem (W : Subspace F k) {S : List (Vec F k)}
    (hS : ∀ v ∈ S, W.mem v) {v : Vec F k} (hv : InSpan S v) : W.mem v := by
  rcases hv with ⟨l, hl, rfl⟩
  induction l with
  | nil => exact W.zero_mem
  | cons p rest ih =>
    rcases p with ⟨c, w⟩
    exact W.add_mem (W.smul_mem c (hS w (hl (c, w) (by simp))))
      (ih (fun q hq => hl q (by simp [hq])))

def Subspace.le (W₁ W₂ : Subspace F k) : Prop := ∀ v, W₁.mem v → W₂.mem v
def Subspace.lt (W₁ W₂ : Subspace F k) : Prop := W₁.le W₂ ∧ ∃ v, W₂.mem v ∧ ¬ W₁.mem v

def topSubspace : Subspace F k where
  mem := fun _ => True
  zero_mem := trivial
  add_mem := fun _ _ => trivial
  smul_mem := fun _ _ _ => trivial

def botSubspace : Subspace F k where
  mem := fun v => v = vzero
  zero_mem := rfl
  add_mem := fun hu hv => by rw [hu, hv, vzero_add]
  smul_mem := fun c _ hu => by rw [hu, vsmul_zero_vec]

def interSubspace (W₁ W₂ : Subspace F k) : Subspace F k where
  mem := fun v => W₁.mem v ∧ W₂.mem v
  zero_mem := ⟨W₁.zero_mem, W₂.zero_mem⟩
  add_mem := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨W₁.add_mem h1 h3, W₂.add_mem h2 h4⟩
  smul_mem := fun c _ ⟨h1, h2⟩ => ⟨W₁.smul_mem c h1, W₂.smul_mem c h2⟩

def spanSubspace (S : List (Vec F k)) : Subspace F k where
  mem := InSpan S
  zero_mem := inSpan_zero S
  add_mem := inSpan_add
  smul_mem := fun c _ hu => inSpan_smul c hu

@[simp] theorem spanSubspace_mem (S : List (Vec F k)) (v : Vec F k) :
    (spanSubspace S).mem v = InSpan S v := rfl

def IsBasis (W : Subspace F k) (B : List (Vec F k)) : Prop :=
  LinIndep B ∧ ∀ v, W.mem v ↔ InSpan B v

def HasDim (W : Subspace F k) (d : Nat) : Prop :=
  ∃ B : List (Vec F k), B.length = d ∧ IsBasis W B

theorem hasDim_unique {W : Subspace F k} {d₁ d₂ : Nat}
    (h₁ : HasDim W d₁) (h₂ : HasDim W d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨B₁, rfl, hli₁, hsp₁⟩
  rcases h₂ with ⟨B₂, rfl, hli₂, hsp₂⟩
  have h12 : B₁.length ≤ B₂.length :=
    steinitz_le hli₁ (fun v hv => (hsp₂ v).mp ((hsp₁ v).mpr (inSpan_mem hv)))
  have h21 : B₂.length ≤ B₁.length :=
    steinitz_le hli₂ (fun v hv => (hsp₁ v).mp ((hsp₂ v).mpr (inSpan_mem hv)))
  omega

def stdBasisList (k : Nat) : List (Vec F k) :=
  (List.finRange k).map stdBasis

theorem stdBasisList_length : (stdBasisList (F := F) k).length = k := by
  simp [stdBasisList]

theorem inSpan_stdBasisList (v : Vec F k) : InSpan (stdBasisList (F := F) k) v := by
  refine ⟨(List.finRange k).map (fun i => (v i, stdBasis i)), ?_, ?_⟩
  · intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨i, hi, rfl⟩
    simp [stdBasisList]
  · funext j
    have hcoord : ∀ (l : List (Fin k)), l.Nodup →
        linComb (l.map (fun i => (v i, stdBasis i))) j = if j ∈ l then v j else Field.zero := by
      intro l
      induction l with
      | nil => intro _; simp [linComb, vzero]
      | cons a rest ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, linComb, vadd, vsmul, stdBasis]
        rw [ih hnd.2]
        by_cases hja : j = a
        · subst hja
          simp [mul_one, hnd.1]
          exact add_zero (v j)
        · simp [hja, mul_zero, Field.zero_add]
    rw [hcoord (List.finRange k) (List.nodup_finRange k)]
    simp

theorem stdBasis_linIndep : LinIndep (stdBasisList (F := F) k) := by
  have hgen : ∀ (l : List (Fin k)), l.Nodup → LinIndep (l.map (stdBasis (F := F))) := by
    intro l
    induction l with
    | nil => intro _; exact LinIndep.nil
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      apply LinIndep.cons
      · intro hsp
        rcases hsp with ⟨cs, hcs, heq⟩
        have hzero : linComb cs a = Field.zero := by
          clear heq
          induction cs with
          | nil => rfl
          | cons p ps ihp =>
            rcases p with ⟨c, w⟩
            have hw := hcs (c, w) (by simp)
            rw [List.mem_map] at hw
            rcases hw with ⟨b, hb, rfl⟩
            have hba : a ≠ b := fun h => hnd.1 (h ▸ hb)
            simp [linComb, vadd, vsmul, stdBasis, hba, mul_zero, Field.zero_add]
            exact ihp (fun q hq => hcs q (by simp [hq]))
        have hone : stdBasis (F := F) a a = Field.one := by simp [stdBasis]
        rw [heq] at hzero
        rw [hone] at hzero
        exact one_ne_zero hzero
      · exact ih hnd.2
  exact hgen (List.finRange k) (List.nodup_finRange k)

theorem topSubspace_hasDim : HasDim (topSubspace (F := F) (k := k)) k := by
  refine ⟨stdBasisList k, stdBasisList_length, stdBasis_linIndep, ?_⟩
  intro v
  exact ⟨fun _ => inSpan_stdBasisList v, fun _ => trivial⟩

theorem exists_basis_extension (W : Subspace F k) (L : List (Vec F k))
    (hli : LinIndep L) (hLW : ∀ v ∈ L, W.mem v) :
    ∃ B : List (Vec F k), L.length ≤ B.length ∧ (∀ v ∈ L, v ∈ B) ∧ IsBasis W B := by
  suffices h : ∀ m : Nat, ∀ L : List (Vec F k),
      k - L.length ≤ m → LinIndep L → (∀ v ∈ L, W.mem v) →
      ∃ B : List (Vec F k), L.length ≤ B.length ∧ (∀ v ∈ L, v ∈ B) ∧ IsBasis W B from
    h k L (Nat.sub_le k L.length) hli hLW
  intro m
  induction m with
  | zero =>
    intro L hle hli hLW
    refine ⟨L, Nat.le_refl _, fun v hv => hv, hli, ?_⟩
    intro v
    constructor
    · intro hv
      by_cases hsp : InSpan L v
      · exact hsp
      · exfalso
        have hli' : LinIndep (v :: L) := LinIndep.cons hsp hli
        have hbound : (v :: L).length ≤ (stdBasisList (F := F) k).length :=
          steinitz_le hli' (fun x _ => inSpan_stdBasisList x)
        rw [stdBasisList_length, List.length_cons] at hbound
        omega
    · exact W.inSpan_mem hLW
  | succ m ih =>
    intro L hle hli hLW
    by_cases hfull : ∀ v, W.mem v → InSpan L v
    · exact ⟨L, Nat.le_refl _, fun v hv => hv, hli,
        fun v => ⟨hfull v, W.inSpan_mem hLW⟩⟩
    · have hex : ∃ v, W.mem v ∧ ¬ InSpan L v := by
        apply Classical.byContradiction
        intro hno
        apply hfull
        intro v hv
        exact Classical.byContradiction fun hnot => hno ⟨v, hv, hnot⟩
      rcases hex with ⟨v, hvW, hvNot⟩
      have hli' : LinIndep (v :: L) := LinIndep.cons hvNot hli
      have hLW' : ∀ x ∈ v :: L, W.mem x := by
        intro x hx
        rw [List.mem_cons] at hx
        cases hx with
        | inl h => subst h; exact hvW
        | inr h => exact hLW x h
      have hLle : L.length ≤ k := by
        have := steinitz_le hli (fun x _ => inSpan_stdBasisList x)
        rw [stdBasisList_length] at this
        exact this
      have hle' : k - (v :: L).length ≤ m := by simp; omega
      rcases ih (v :: L) hle' hli' hLW' with ⟨B, hBlen, hBmem, hBbasis⟩
      exact ⟨B, by simp at hBlen; omega, fun x hx => hBmem x (by simp [hx]), hBbasis⟩

theorem subspace_exists_dim (W : Subspace F k) : ∃ d : Nat, HasDim W d := by
  rcases exists_basis_extension W [] LinIndep.nil (by simp) with ⟨B, _, _, hB⟩
  exact ⟨B.length, B, rfl, hB⟩

theorem hasDim_le_of_le {W₁ W₂ : Subspace F k} {d₁ d₂ : Nat}
    (h₁ : HasDim W₁ d₁) (h₂ : HasDim W₂ d₂) (hle : W₁.le W₂) : d₁ ≤ d₂ := by
  rcases h₁ with ⟨B₁, rfl, hli₁, hsp₁⟩
  rcases h₂ with ⟨B₂, rfl, _, hsp₂⟩
  exact steinitz_le hli₁ (fun v hv => (hsp₂ v).mp (hle v ((hsp₁ v).mpr (inSpan_mem hv))))

theorem eq_of_le_of_hasDim_eq {W₁ W₂ : Subspace F k} {d : Nat}
    (h₁ : HasDim W₁ d) (h₂ : HasDim W₂ d) (hle : W₁.le W₂) :
    ∀ v, W₁.mem v ↔ W₂.mem v := by
  rcases h₁ with ⟨B₁, hlen₁, hli₁, hsp₁⟩
  rcases h₂ with ⟨B₂, hlen₂, _, hsp₂⟩
  intro v
  constructor
  · exact hle v
  · intro hv₂
    by_cases hv₁ : W₁.mem v
    · exact hv₁
    · exfalso
      have hnot : ¬ InSpan B₁ v := fun h => hv₁ ((hsp₁ v).mpr h)
      have hli' : LinIndep (v :: B₁) := LinIndep.cons hnot hli₁
      have hbound : (v :: B₁).length ≤ B₂.length := by
        apply steinitz_le hli'
        intro x hx
        rw [List.mem_cons] at hx
        cases hx with
        | inl h => subst h; exact (hsp₂ x).mp hv₂
        | inr h => exact (hsp₂ x).mp (hle x ((hsp₁ x).mpr (inSpan_mem h)))
      simp [hlen₁, hlen₂] at hbound
      omega

theorem hasDim_lt_of_lt {W₁ W₂ : Subspace F k} {d₁ d₂ : Nat}
    (h₁ : HasDim W₁ d₁) (h₂ : HasDim W₂ d₂) (hlt : W₁.lt W₂) : d₁ < d₂ := by
  have hle := hasDim_le_of_le h₁ h₂ hlt.1
  by_cases heq : d₁ = d₂
  · subst heq
    rcases hlt.2 with ⟨v, hv₂, hv₁⟩
    exact False.elim (hv₁ ((eq_of_le_of_hasDim_eq h₁ h₂ hlt.1 v).mpr hv₂))
  · omega

theorem exists_hyperplane_containing {V W : Subspace F k} {d : Nat}
    (hV : HasDim V d) (hd : 1 ≤ d) (hW : W.lt V) :
    ∃ H : Subspace F k, HasDim H (d - 1) ∧ W.le H ∧ H.lt V := by
  rcases subspace_exists_dim W with ⟨dW, B_W, rfl, hliW, hspW⟩
  have hWleV : ∀ v ∈ B_W, V.mem v := fun v hv => hW.1 v ((hspW v).mpr (inSpan_mem hv))
  suffices hstep : ∀ (L : List (Vec F k)),
      LinIndep L → (∀ x ∈ L, V.mem x) → L.length ≤ d - 1 →
      ∃ L' : List (Vec F k), L'.length = d - 1 ∧ LinIndep L' ∧
        (∀ x ∈ L, x ∈ L') ∧ (∀ x ∈ L', V.mem x) by
    have hBWlt : B_W.length < d := hasDim_lt_of_lt ⟨B_W, rfl, hliW, hspW⟩ hV hW
    rcases hstep B_W hliW hWleV (by omega) with ⟨B_H, hBHlen, hBHli, hBHsub, hBHinV⟩
    let H := spanSubspace B_H
    have hHdim : HasDim H (d - 1) := ⟨B_H, hBHlen, hBHli, fun _ => by simp [H]⟩
    have hWH : W.le H := fun v hv => inSpan_mono hBHsub ((hspW v).mp hv)
    have hHVle : H.le V := fun v hv => V.inSpan_mem hBHinV hv
    have hHVlt : H.lt V := by
      refine ⟨hHVle, ?_⟩
      apply Classical.byContradiction
      intro hno
      have hVleH : V.le H := fun v hv => Classical.byContradiction fun hnv => hno ⟨v, hv, hnv⟩
      have hdle : d ≤ d - 1 := hasDim_le_of_le hV hHdim hVleH
      omega
    exact ⟨H, hHdim, hWH, hHVlt⟩
  intro L hli hLV hlen
  suffices hrec : ∀ m : Nat, ∀ L : List (Vec F k),
      (d - 1) - L.length = m → LinIndep L → (∀ x ∈ L, V.mem x) → L.length ≤ d - 1 →
      ∃ L' : List (Vec F k), L'.length = d - 1 ∧ LinIndep L' ∧
        (∀ x ∈ L, x ∈ L') ∧ (∀ x ∈ L', V.mem x) from
    hrec ((d - 1) - L.length) L rfl hli hLV hlen
  intro m
  induction m with
  | zero =>
    intro L hm hli hLV hlen
    exact ⟨L, by omega, hli, fun _ h => h, hLV⟩
  | succ m ih =>
    intro L hm hli hLV hlen
    have hex_v : ∃ v, V.mem v ∧ ¬ InSpan L v := by
      apply Classical.byContradiction
      intro hno
      have hVle : V.le (spanSubspace L) :=
        fun v hv => Classical.byContradiction fun hnv => hno ⟨v, hv, hnv⟩
      have hdle : d ≤ L.length := hasDim_le_of_le hV ⟨L, rfl, hli, fun _ => by simp⟩ hVle
      omega
    rcases hex_v with ⟨v, hvV, hvNot⟩
    have hli' : LinIndep (v :: L) := LinIndep.cons hvNot hli
    have hLV' : ∀ x ∈ v :: L, V.mem x := by
      intro x hx
      rw [List.mem_cons] at hx
      cases hx with
      | inl h => subst h; exact hvV
      | inr h => exact hLV x h
    rcases ih (v :: L) (by simp; omega) hli' hLV' (by simp; omega) with ⟨L', h1, h2, h3, h4⟩
    exact ⟨L', h1, h2, fun x hx => h3 x (by simp [hx]), h4⟩

theorem hyperplane_inter_dim {V H W : Subspace F k} {d dW dU : Nat}
    (hV : HasDim V d) (hH : HasDim H (d - 1)) (hHV : H.le V)
    (hWV : W.le V) (hnot : ¬ W.le H)
    (hdW : HasDim W dW) (hdU : HasDim (interSubspace W H) dU) :
    dU + 1 = dW := by
  have hex : ∃ v, W.mem v ∧ ¬ H.mem v := by
    apply Classical.byContradiction
    intro hno
    apply hnot
    intro v hv
    exact Classical.byContradiction fun hnv => hno ⟨v, hv, hnv⟩
  rcases hex with ⟨v, hvW, hvH⟩
  rcases hH with ⟨B_H, hBHlen, hBHli, hBHsp⟩
  rcases hdU with ⟨B_U, hBUlen, hBUli, hBUsp⟩
  have hv_not_BH : ¬ InSpan B_H v := fun h => hvH ((hBHsp v).mpr h)
  have hli_vBH : LinIndep (v :: B_H) := LinIndep.cons hv_not_BH hBHli
  have h1le : 1 ≤ d := by
    by_cases hd0 : d = 0
    · subst hd0
      have hv_in_V : V.mem v := hWV v hvW
      have hbot : HasDim (botSubspace (F := F) (k := k)) 0 :=
        ⟨[], rfl, LinIndep.nil, fun u => ⟨fun h => h ▸ inSpan_zero [], fun h => by
          rcases h with ⟨l, hl, rfl⟩
          cases l with
          | nil => rfl
          | cons p _ => exact False.elim (by simpa using hl p (by simp))⟩⟩
      have hv0 : v = vzero := (eq_of_le_of_hasDim_eq hbot hV (fun u hu => hu ▸ V.zero_mem) v).mpr hv_in_V
      exact False.elim (hvH (hv0 ▸ H.zero_mem))
    · omega
  have hspan_vBH : ∀ x, V.mem x → InSpan (v :: B_H) x := by
    intro x hx
    have hle_sub : (spanSubspace (v :: B_H)).le V := by
      intro y hy
      rw [spanSubspace_mem] at hy
      apply V.inSpan_mem _ hy
      intro z hz
      rw [List.mem_cons] at hz
      cases hz with
      | inl h => rw [h]; exact hWV v hvW
      | inr h => exact hHV z ((hBHsp z).mpr (inSpan_mem h))
    have hdim_vBH : HasDim (spanSubspace (v :: B_H)) d :=
      ⟨v :: B_H, by simp [hBHlen]; omega, hli_vBH, fun _ => by simp⟩
    exact (eq_of_le_of_hasDim_eq hdim_vBH hV hle_sub x).mpr hx
  have hv_not_BU : ¬ InSpan B_U v := fun h => hvH ((hBUsp v).mpr h).2
  have hli_vBU : LinIndep (v :: B_U) := LinIndep.cons hv_not_BU hBUli
  have hsp_vBU : ∀ x, W.mem x ↔ InSpan (v :: B_U) x := by
    intro x
    constructor
    · intro hxW
      have hxV : V.mem x := hWV x hxW
      rcases (inSpan_cons_iff).mp (hspan_vBH x hxV) with ⟨c, h, hhBH, hxeq⟩
      have hhH : H.mem h := (hBHsp h).mpr hhBH
      have hhW : W.mem h := by
        have hheq : h = vsub x (vsmul c v) := by
          rw [hxeq, vsub_add_left]
        rw [hheq]
        exact W.sub_mem hxW (W.smul_mem c hvW)
      have hhU : InSpan B_U h := (hBUsp h).mp ⟨hhW, hhH⟩
      rw [hxeq]
      exact inSpan_add (inSpan_smul c (inSpan_mem (by simp)))
        (inSpan_mono (fun y hy => by simp [hy]) hhU)
    · intro hx
      apply W.inSpan_mem _ hx
      intro y hy
      rw [List.mem_cons] at hy
      cases hy with
      | inl h => rw [h]; exact hvW
      | inr h => exact ((hBUsp y).mpr (inSpan_mem h)).1
  have hdW' : HasDim W (dU + 1) := ⟨v :: B_U, by simp [hBUlen], hli_vBU, hsp_vBU⟩
  exact hasDim_unique hdW' hdW

theorem span_add_vec_dim {W : Subspace F k} {dW : Nat} {v : Vec F k}
    (hdW : HasDim W dW) (hv : ¬ W.mem v) :
    ∃ W' : Subspace F k, HasDim W' (dW + 1) ∧ W.le W' ∧ W'.mem v ∧
      ∀ U : Subspace F k, W.le U → U.mem v → W'.le U := by
  rcases hdW with ⟨B_W, hlen, hli, hsp⟩
  have hnot : ¬ InSpan B_W v := fun h => hv ((hsp v).mpr h)
  let W' := spanSubspace (v :: B_W)
  refine ⟨W', ⟨v :: B_W, by simp [hlen], LinIndep.cons hnot hli, fun _ => by simp [W']⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact inSpan_mono (fun y hy => by simp [hy]) ((hsp x).mp hx)
  · exact inSpan_mem (by simp)
  · intro U hWU hvU x hx
    rw [spanSubspace_mem] at hx
    apply U.inSpan_mem _ hx
    intro y hy
    rw [List.mem_cons] at hy
    cases hy with
    | inl h => rw [h]; exact hvU
    | inr h => exact hWU y ((hsp y).mpr (inSpan_mem h))

/-! ## Section 3: Projective Points, Weighted Systems, and Character Spectra -/

def NonzeroVec (F : Type u) [Field F] (k : Nat) := { v : Vec F k // v ≠ vzero }

def collinear (u v : NonzeroVec F k) : Prop :=
  ∃ c : F, c ≠ Field.zero ∧ u.1 = vsmul c v.1

def ProjPt (F : Type u) [Field F] (k : Nat) := Quot (collinear (F := F) (k := k))

def mkProjPt (v : Vec F k) (hv : v ≠ vzero) : ProjPt F k :=
  Quot.mk _ ⟨v, hv⟩

def ptInSubspace (P : ProjPt F k) (W : Subspace F k) : Prop :=
  Quot.lift (fun u : NonzeroVec F k => W.mem u.1)
    (by
      intro a b hab
      rcases hab with ⟨c, hc, heq⟩
      apply propext
      constructor
      · intro ha
        have hb : b.1 = vsmul (Field.inv c) a.1 := by
          rw [heq, vsmul_mul, inv_mul c hc, vsmul_one]
        rw [hb]; exact W.smul_mem _ ha
      · intro hb
        rw [heq]; exact W.smul_mem c hb) P

theorem ptInSubspace_mk (v : Vec F k) (hv : v ≠ vzero) (W : Subspace F k) :
    ptInSubspace (mkProjPt v hv) W ↔ W.mem v := Iff.rfl

noncomputable def ptRep (P : ProjPt F k) : Vec F k :=
  (Classical.choose (Quot.exists_rep P)).1

theorem ptRep_ne_zero (P : ProjPt F k) : ptRep P ≠ vzero :=
  (Classical.choose (Quot.exists_rep P)).2

theorem ptInSubspace_iff_rep (P : ProjPt F k) (W : Subspace F k) :
    ptInSubspace P W ↔ W.mem (ptRep P) := by
  have hq : mkProjPt (ptRep P) (ptRep_ne_zero P) = P :=
    Classical.choose_spec (Quot.exists_rep P)
  have h : ptInSubspace (mkProjPt (ptRep P) (ptRep_ne_zero P)) W ↔ W.mem (ptRep P) := Iff.rfl
  rwa [hq] at h

structure WeightedProjSystem (F : Type u) [Field F] (k : Nat) where
  support : List (ProjPt F k)
  nodup : support.Nodup
  mult : ProjPt F k → Nat
  pos_on_support : ∀ P ∈ support, 1 ≤ mult P

noncomputable def char (M : WeightedProjSystem F k) (W : Subspace F k) : Nat :=
  ((M.support.filter (fun P => propBool (ptInSubspace P W))).map M.mult).sum

def totalWeight (M : WeightedProjSystem F k) : Nat :=
  (M.support.map M.mult).sum

theorem list_sum_filter_add_not {α : Type _} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum + ((l.filter (fun x => !p x)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hpa : p a <;> simp [hpa] <;> omega

theorem list_sum_filter_le {α : Type _} (l : List α) (p q : α → Bool) (f : α → Nat)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    ((l.filter p).map f).sum ≤ ((l.filter q).map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih (fun x hx => h x (by simp [hx]))
    cases hpa : p a with
    | false =>
      cases hqa : q a <;> simp [hpa, hqa] <;> omega
    | true =>
      have hqa : q a = true := h a (by simp) hpa
      simp [hpa, hqa]
      omega

theorem char_mono (M : WeightedProjSystem F k) {W₁ W₂ : Subspace F k} (hle : W₁.le W₂) :
    char M W₁ ≤ char M W₂ := by
  unfold char
  apply list_sum_filter_le
  intro P _ hP
  rw [propBool_eq_true] at hP ⊢
  rw [ptInSubspace_iff_rep] at hP ⊢
  exact hle _ hP

theorem char_top (M : WeightedProjSystem F k) : char M topSubspace = totalWeight M := by
  unfold char totalWeight
  have hfilt : M.support.filter (fun P => propBool (ptInSubspace P topSubspace)) = M.support := by
    apply List.filter_eq_self.mpr
    intro P _
    rw [propBool_eq_true, ptInSubspace_iff_rep]
    trivial
  rw [hfilt]

theorem char_inter_add_compl (M : WeightedProjSystem F k) (W H : Subspace F k) :
    char M W ≤ char M (interSubspace W H) + (totalWeight M - char M H) := by
  have hkey : ∀ (l : List (ProjPt F k)),
      ((l.filter (fun P => propBool (ptInSubspace P W))).map M.mult).sum ≤
      ((l.filter (fun P => propBool (ptInSubspace P (interSubspace W H)))).map M.mult).sum +
      ((l.filter (fun P => !propBool (ptInSubspace P H))).map M.mult).sum := by
    intro l
    induction l with
    | nil => simp
    | cons P rest ih =>
      by_cases hPW : ptInSubspace P W
      · by_cases hPH : ptInSubspace P H
        · have hPWH : ptInSubspace P (interSubspace W H) := by
            rw [ptInSubspace_iff_rep] at hPW hPH ⊢; exact ⟨hPW, hPH⟩
          simp [propBool_pos hPW, propBool_pos hPH, propBool_pos hPWH]; omega
        · have hPWH : ¬ ptInSubspace P (interSubspace W H) := by
            rw [ptInSubspace_iff_rep] at hPH ⊢; intro h; exact hPH h.2
          simp [propBool_pos hPW, propBool_neg hPH, propBool_neg hPWH]; omega
      · have hPWH : ¬ ptInSubspace P (interSubspace W H) := by
          rw [ptInSubspace_iff_rep] at hPW ⊢; intro h; exact hPW h.1
        by_cases hPH : ptInSubspace P H
        · simp [propBool_neg hPW, propBool_pos hPH, propBool_neg hPWH]; omega
        · simp [propBool_neg hPW, propBool_neg hPH, propBool_neg hPWH]; omega
  have h1 := hkey M.support
  have h2 := list_sum_filter_add_not M.support (fun P => propBool (ptInSubspace P H)) M.mult
  unfold char totalWeight at *
  omega

theorem char_inter_add_compl_subspace (M : WeightedProjSystem F k) (V W H : Subspace F k)
    (hsupp : ∀ P ∈ M.support, ptInSubspace P V) :
    char M W ≤ char M (interSubspace W H) + (char M V - char M H) := by
  have hV : char M V = totalWeight M := by
    unfold char totalWeight
    have hfilt : M.support.filter (fun P => propBool (ptInSubspace P V)) = M.support := by
      apply List.filter_eq_self.mpr
      intro P hP
      exact propBool_pos (hsupp P hP)
    rw [hfilt]
  rw [hV]
  exact char_inter_add_compl M W H

theorem exists_support_not_in (M : WeightedProjSystem F k) (V W : Subspace F k)
    (hlt : char M W < char M V) :
    ∃ P ∈ M.support, ¬ ptInSubspace P W := by
  apply Classical.byContradiction
  intro hno
  have hle : char M V ≤ char M W := by
    unfold char
    apply list_sum_filter_le
    intro P hP _
    exact propBool_pos (Classical.byContradiction fun hnot => hno ⟨P, hP, hnot⟩)
  omega

theorem char_lt_add_pt (M : WeightedProjSystem F k) {W W' : Subspace F k} {P : ProjPt F k}
    (hWW' : W.le W') (hPmem : P ∈ M.support) (hPnotW : ¬ ptInSubspace P W) (hPW' : ptInSubspace P W') :
    char M W + M.mult P ≤ char M W' := by
  unfold char
  have hgen : ∀ (l : List (ProjPt F k)), l.Nodup → P ∈ l →
      ((l.filter (fun Q => propBool (ptInSubspace Q W))).map M.mult).sum + M.mult P ≤
      ((l.filter (fun Q => propBool (ptInSubspace Q W'))).map M.mult).sum := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons Q rest ih =>
      intro hnd hPin
      rw [List.nodup_cons] at hnd
      rw [List.mem_cons] at hPin
      cases hPin with
      | inl hPQ =>
        subst hPQ
        have hle := list_sum_filter_le rest
          (fun R => propBool (ptInSubspace R W))
          (fun R => propBool (ptInSubspace R W')) M.mult (by
            intro R _ hRW
            rw [propBool_eq_true, ptInSubspace_iff_rep] at hRW ⊢
            exact hWW' _ hRW)
        simp [propBool_neg hPnotW, propBool_pos hPW']
        omega
      | inr hPrest =>
        have ih' := ih hnd.2 hPrest
        by_cases hQW : ptInSubspace Q W
        · have hQW' : ptInSubspace Q W' := by
            rw [ptInSubspace_iff_rep] at hQW ⊢; exact hWW' _ hQW
          simp [propBool_pos hQW, propBool_pos hQW']; omega
        · by_cases hQW' : ptInSubspace Q W'
          · simp [propBool_neg hQW, propBool_pos hQW']; omega
          · simp [propBool_neg hQW, propBool_neg hQW']; omega
  exact hgen M.support M.nodup hPmem

noncomputable def restrictSystem (M : WeightedProjSystem F k) (H : Subspace F k) :
    WeightedProjSystem F k where
  support := M.support.filter (fun P => propBool (ptInSubspace P H))
  nodup := M.nodup.filter _
  mult := M.mult
  pos_on_support := fun P hP => M.pos_on_support P (List.mem_filter.mp hP).1

theorem restrictSystem_supported (M : WeightedProjSystem F k) (H : Subspace F k) :
    ∀ P ∈ (restrictSystem M H).support, ptInSubspace P H := by
  intro P hP
  unfold restrictSystem at hP
  exact (propBool_eq_true _).mp (List.mem_filter.mp hP).2

theorem char_restrictSystem (M : WeightedProjSystem F k) (H U : Subspace F k) (hUH : U.le H) :
    char (restrictSystem M H) U = char M U := by
  unfold char restrictSystem
  congr 1
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro P _
  by_cases hPU : ptInSubspace P U
  · have hPH : ptInSubspace P H := by
      rw [ptInSubspace_iff_rep] at hPU ⊢; exact hUH _ hPU
    simp [propBool_pos hPU, propBool_pos hPH]
  · simp [propBool_neg hPU]

/-! ## Section 4: Boosted Covering Bound and Exact Sharpness -/

theorem hyperplane_lifting (M : WeightedProjSystem F k) {V : Subspace F k} {d : Nat}
    (hV : HasDim V d) (hd : 1 ≤ d) (hsupp : ∀ P ∈ M.support, ptInSubspace P V) :
    ∀ (c : Nat) (W : Subspace F k) (dW : Nat),
      HasDim W dW → W.lt V → d - dW = c →
      ∃ H : Subspace F k, HasDim H (d - 1) ∧ W.le H ∧ H.lt V ∧
        (char M H = char M V ∨ char M W + c ≤ char M H + 1) := by
  intro c
  induction c with
  | zero =>
    intro W dW hdW hWlt hceq
    have hlt := hasDim_lt_of_lt hdW hV hWlt
    omega
  | succ c' ih =>
    intro W dW hdW hWlt hceq
    by_cases hfull : char M W = char M V
    · rcases exists_hyperplane_containing hV hd hWlt with ⟨H, hHdim, hWH, hHV⟩
      have h1 : char M W ≤ char M H := char_mono M hWH
      have h2 : char M H ≤ char M V := char_mono M hHV.1
      exact ⟨H, hHdim, hWH, hHV, Or.inl (by omega)⟩
    · cases c' with
      | zero =>
        have hdW_eq : dW = d - 1 := by omega
        subst hdW_eq
        exact ⟨W, hdW, fun _ h => h, hWlt, Or.inr (by omega)⟩
      | succ c'' =>
        have hlt_char : char M W < char M V := by
          have := char_mono M hWlt.1
          omega
        rcases exists_support_not_in M V W hlt_char with ⟨P, hPmem, hPnotW⟩
        have hPV : ptInSubspace P V := hsupp P hPmem
        have hv_notW : ¬ W.mem (ptRep P) := fun h => hPnotW ((ptInSubspace_iff_rep P W).mpr h)
        rcases span_add_vec_dim hdW hv_notW with ⟨W', hW'dim, hWW', hvW', hW'min⟩
        have hW'leV : W'.le V := hW'min V hWlt.1 ((ptInSubspace_iff_rep P V).mp hPV)
        have hW'ltV : W'.lt V := by
          refine ⟨hW'leV, ?_⟩
          apply Classical.byContradiction
          intro hno
          have hVleW' : V.le W' := fun x hx => Classical.byContradiction fun hnx => hno ⟨x, hx, hnx⟩
          have hdle := hasDim_le_of_le hV hW'dim hVleW'
          omega
        have hPW' : ptInSubspace P W' := (ptInSubspace_iff_rep P W').mpr hvW'
        have hchar_step : char M W + 1 ≤ char M W' := by
          have h1 := char_lt_add_pt M hWW' hPmem hPnotW hPW'
          have h2 := M.pos_on_support P hPmem
          omega
        rcases ih W' (dW + 1) hW'dim hW'ltV (by omega) with ⟨H, hHdim, hW'H, hHV, hcase⟩
        refine ⟨H, hHdim, fun x hx => hW'H x (hWW' x hx), hHV, ?_⟩
        cases hcase with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (by omega)

theorem nat_step_t0 (p a : Nat) (hp : 1 ≤ p) :
    (p - 1) * (a + 3) ≤ (2 * p - 1) * (a + 2) := by
  cases p with
  | zero => omega
  | succ m =>
    have h1 : m + 1 - 1 = m := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1, h2]
    have h3 : (2 * m + 1) * (a + 2) = m * (a + 2) + m * (a + 2) + (a + 2) := by
      rw [Nat.add_mul, Nat.two_mul, Nat.add_mul, Nat.one_mul]
    have h4 : m * (a + 3) = m * (a + 2) + m := by
      rw [show a + 3 = (a + 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
    have h5 : m ≤ m * (a + 2) := by
      rw [Nat.mul_add]
      omega
    omega

theorem nat_step_tpos (p a t : Nat) (hp : 1 ≤ p) (ht : t ≤ a + 2) :
    (p - 1) * (a + t + 2) + t ≤ (2 * p - 1) * (a + 2) := by
  cases p with
  | zero => omega
  | succ m =>
    have h1 : m + 1 - 1 = m := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h1, h2]
    have h3 : m * (a + t + 2) + t = m * (a + 2) + (m + 1) * t := by
      rw [show a + t + 2 = (a + 2) + t by omega, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
    have h4 : (m + 1) * t ≤ (m + 1) * (a + 2) := Nat.mul_le_mul_left (m + 1) ht
    have h5 : m * (a + 2) + (m + 1) * (a + 2) = (2 * m + 1) * (a + 2) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega

/-- **Main Structural Theorem (Boosted Covering Bound)**:
    For any `d, a : Nat`, any `d`-dimensional subspace `V` of `F^k`, and any weighted projective
    system `M` supported in `V`: if every `x < char M V` is covered by some proper subspace
    `W < V` via `char M W ≤ x ≤ char M W + (d - dim W) + a`, then
    `char M V ≤ (2 ^ d - 1) * (a + 2)`. -/
theorem boosted_covering_bound :
    ∀ (d a : Nat) (V : Subspace F k) (M : WeightedProjSystem F k),
      HasDim V d →
      (∀ P ∈ M.support, ptInSubspace P V) →
      (∀ x : Nat, x < char M V →
        ∃ (W : Subspace F k) (dW : Nat), HasDim W dW ∧ W.lt V ∧
          char M W ≤ x ∧ x ≤ char M W + (d - dW) + a) →
      char M V ≤ (2 ^ d - 1) * (a + 2) := by
  intro d
  induction d with
  | zero =>
    intro a V M hV _ hcov
    by_cases h0 : char M V = 0
    · simp [h0]
    · exfalso
      rcases hcov 0 (by omega) with ⟨W, dW, hdW, hWlt, _, _⟩
      have := hasDim_lt_of_lt hdW hV hWlt
      omega
  | succ d' ih =>
    intro a V M hV hsupp hcov
    by_cases hN0 : char M V = 0
    · simp [hN0]
    · have h_hyp_exists : ∃ H : Subspace F k, HasDim H d' ∧ H.lt V := by
        have hbot_le : (botSubspace (F := F) (k := k)).le V := fun v hv => hv ▸ V.zero_mem
        have hbot_lt : (botSubspace (F := F) (k := k)).lt V := by
          refine ⟨hbot_le, ?_⟩
          apply Classical.byContradiction
          intro hno
          have hVle : V.le botSubspace := fun v hv => Classical.byContradiction fun hnv => hno ⟨v, hv, hnv⟩
          have hbot_dim : HasDim (botSubspace (F := F) (k := k)) 0 :=
            ⟨[], rfl, LinIndep.nil, fun u => ⟨fun h => h ▸ inSpan_zero [], fun h => by
              rcases h with ⟨l, hl, rfl⟩
              cases l with
              | nil => rfl
              | cons p _ => exact False.elim (by simpa using hl p (by simp))⟩⟩
          have := hasDim_le_of_le hV hbot_dim hVle
          omega
        rcases exists_hyperplane_containing hV (by omega) hbot_lt with ⟨H, hHdim, _, hHV⟩
        exact ⟨H, by simpa using hHdim, hHV⟩
      have hmax : ∃ H : Subspace F k, HasDim H d' ∧ H.lt V ∧
          ∀ H' : Subspace F k, HasDim H' d' → H'.lt V → char M H' ≤ char M H := by
        have hex_max : ∀ B : Nat,
            (∃ H : Subspace F k, HasDim H d' ∧ H.lt V ∧ char M H ≤ B) →
            (∀ H' : Subspace F k, HasDim H' d' → H'.lt V → char M H' ≤ B) →
            ∃ H : Subspace F k, HasDim H d' ∧ H.lt V ∧
              ∀ H' : Subspace F k, HasDim H' d' → H'.lt V → char M H' ≤ char M H := by
          intro B
          induction B with
          | zero =>
            intro ⟨H, hHd, hHV, hle⟩ hall
            exact ⟨H, hHd, hHV, fun H' h1 h2 => by have := hall H' h1 h2; omega⟩
          | succ B' ihB =>
            intro _ hall
            by_cases hit : ∃ H : Subspace F k, HasDim H d' ∧ H.lt V ∧ char M H = B' + 1
            · rcases hit with ⟨H, hHd, hHV, heq⟩
              exact ⟨H, hHd, hHV, fun H' h1 h2 => by have := hall H' h1 h2; omega⟩
            · have hall' : ∀ H' : Subspace F k, HasDim H' d' → H'.lt V → char M H' ≤ B' := by
                intro H' h1 h2
                have hle := hall H' h1 h2
                have hne : char M H' ≠ B' + 1 := fun heq => hit ⟨H', h1, h2, heq⟩
                omega
              rcases h_hyp_exists with ⟨H₀, hH₀d, hH₀V⟩
              exact ihB ⟨H₀, hH₀d, hH₀V, hall' H₀ hH₀d hH₀V⟩ hall'
        rcases h_hyp_exists with ⟨H₀, hH₀d, hH₀V⟩
        exact hex_max (char M V) ⟨H₀, hH₀d, hH₀V, char_mono M hH₀V.1⟩
          (fun H' _ hH'V => char_mono M hH'V.1)
      rcases hmax with ⟨H, hHdim, hHV, hHmax⟩
      let N := char M V
      let M_val := char M H
      have hMN : M_val ≤ N := char_mono M hHV.1
      let t := N - M_val
      have ht_le : t ≤ a + 2 := by
        by_cases ht0 : t = 0
        · omega
        · have hltM : M_val < N := by omega
          rcases hcov (N - 1) (by omega) with ⟨W, dW, hdW, hWlt, _, hWup⟩
          rcases hyperplane_lifting M hV (by omega) hsupp (d' + 1 - dW) W dW hdW hWlt rfl with
            ⟨H', hH'dim, _, hH'V, hcase⟩
          have hH'dim' : HasDim H' d' := by simpa using hH'dim
          have hH'le : char M H' ≤ M_val := hHmax H' hH'dim' hH'V
          cases hcase with
          | inl hEq => omega
          | inr hLift => omega
      let a' := a + max 1 t
      let MH := restrictSystem M H
      have hMH_supp : ∀ P ∈ MH.support, ptInSubspace P H := restrictSystem_supported M H
      have hMH_charH : char MH H = M_val := char_restrictSystem M H H (fun _ h => h)
      have hMH_cov : ∀ x : Nat, x < char MH H →
          ∃ (U : Subspace F k) (dU : Nat), HasDim U dU ∧ U.lt H ∧
            char MH U ≤ x ∧ x ≤ char MH U + (d' - dU) + a' := by
        intro x hx
        rw [hMH_charH] at hx
        rcases hcov x (by omega) with ⟨W, dW, hdW, hWlt, hWlo, hWup⟩
        let U := interSubspace W H
        have hUH : U.le H := fun _ h => h.2
        have hUW : U.le W := fun _ h => h.1
        have hUltH : U.lt H := by
          refine ⟨hUH, ?_⟩
          apply Classical.byContradiction
          intro hno
          have hHleW : H.le W := fun v hv =>
            Classical.byContradiction fun hnv => hno ⟨v, hv, fun h => hnv h.1⟩
          have hchar_le : M_val ≤ char M W := char_mono M hHleW
          omega
        rcases subspace_exists_dim U with ⟨dU, hdU⟩
        have hcharU : char MH U = char M U := char_restrictSystem M H U hUH
        refine ⟨U, dU, hdU, hUltH, ?_, ?_⟩
        · rw [hcharU]
          exact Nat.le_trans (char_mono M hUW) hWlo
        · rw [hcharU]
          by_cases hWH : W.le H
          · have hWU : W.le U := fun v hv => ⟨hv, hWH v hv⟩
            have hdUW : dU = dW :=
              Nat.le_antisymm (hasDim_le_of_le hdU hdW hUW) (hasDim_le_of_le hdW hdU hWU)
            have hchar_eq : char M U = char M W :=
              Nat.le_antisymm (char_mono M hUW) (char_mono M hWU)
            have hdW_lt : dW < d' + 1 := hasDim_lt_of_lt hdW hV hWlt
            have hmax1 : 1 ≤ max 1 t := Nat.le_max_left 1 t
            omega
          · have hdim_eq : dU + 1 = dW :=
              hyperplane_inter_dim hV (by simpa using hHdim) hHV.1 hWlt.1 hWH hdW hdU
            have hchar_le : char M W ≤ char M U + t :=
              char_inter_add_compl_subspace M V W H hsupp
            have hmax_t : t ≤ max 1 t := Nat.le_max_right 1 t
            omega
      have hIH : M_val ≤ (2 ^ d' - 1) * (a' + 2) := by
        rw [← hMH_charH]
        exact ih a' H MH hHdim hMH_supp hMH_cov
      have hpow_pos : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
      have hpow_succ : 2 ^ (d' + 1) = 2 * 2 ^ d' := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow_succ]
      by_cases ht0 : t = 0
      · have ha'_eq : a' = a + 1 := by simp [a', ht0]
        rw [ha'_eq, show a + 1 + 2 = a + 3 by omega] at hIH
        have hdiff := nat_step_t0 (2 ^ d') a hpow_pos
        omega
      · have ha'_eq : a' = a + t := by
          have : max 1 t = t := Nat.max_eq_right (by omega)
          simp [a', this]
        rw [ha'_eq] at hIH
        have hstep := nat_step_tpos (2 ^ d') a t hpow_pos ht_le
        omega

theorem exists_subset_sum_pow2 (d : Nat) :
    ∀ m < 2 ^ d, ∃ S : List (Fin d), S.Nodup ∧ (S.map (fun i => 2 ^ i.val)).sum = m := by
  induction d with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨[], List.nodup_nil, rfl⟩
  | succ d' ih =>
    intro m hm
    have hpow : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [Nat.pow_succ]; omega
    have hcomp : ((fun i : Fin (d' + 1) => 2 ^ i.val) ∘ Fin.castSucc) = (fun i : Fin d' => 2 ^ i.val) := rfl
    by_cases hlt : m < 2 ^ d'
    · rcases ih m hlt with ⟨S, hnd, hsum⟩
      refine ⟨S.map Fin.castSucc, nodup_map_of_inj (fun a b h => Fin.castSucc_inj.mp h) hnd, ?_⟩
      rw [List.map_map, hcomp, hsum]
    · rcases ih (m - 2 ^ d') (by omega) with ⟨S, hnd, hsum⟩
      let S' := Fin.last d' :: S.map Fin.castSucc
      have hnotmem : Fin.last d' ∉ S.map Fin.castSucc := by
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨i, _, hi⟩
        have := congrArg Fin.val hi
        simp at this
        omega
      refine ⟨S', List.nodup_cons.mpr ⟨hnotmem, nodup_map_of_inj (fun a b h => Fin.castSucc_inj.mp h) hnd⟩, ?_⟩
      simp only [S', List.map_cons, List.sum_cons, Fin.val_last, List.map_map, hcomp, hsum]
      omega

theorem sum_pow2_finRange (d : Nat) :
    ((List.finRange d).map (fun i : Fin d => 2 ^ i.val)).sum = 2 ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d' ih =>
    rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map]
    have hcomp : (fun i : Fin d' => 2 ^ i.val) = ((fun i : Fin (d' + 1) => 2 ^ i.val) ∘ Fin.castSucc) := rfl
    rw [← hcomp, ih]
    simp only [List.map_singleton, List.sum_singleton, Fin.val_last]
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
    omega

theorem stdBasis_pt_inj {m : Nat} (i j : Fin m)
    (hij : mkProjPt (stdBasis (F := F) i) (stdBasis_ne_zero i) =
           mkProjPt (stdBasis (F := F) j) (stdBasis_ne_zero j)) : i = j := by
  have hmem : ptInSubspace (mkProjPt (stdBasis (F := F) i) (stdBasis_ne_zero i))
      (spanSubspace [stdBasis j]) := by
    rw [hij, ptInSubspace_mk, spanSubspace_mem]
    exact inSpan_mem (by simp)
  rw [ptInSubspace_mk, spanSubspace_mem, inSpan_cons_iff] at hmem
  rcases hmem with ⟨c, u, hu, heq⟩
  have hu0 : u = vzero := by
    rcases hu with ⟨l, hl, rfl⟩
    cases l with
    | nil => rfl
    | cons p _ => exact False.elim (by simpa using hl p (by simp))
  rw [hu0, vadd_zero] at heq
  have hval := congrFun heq i
  by_cases h : i = j
  · exact h
  · exfalso
    simp [stdBasis, vsmul, h, mul_zero] at hval
    exact one_ne_zero hval

/-- **Exact Sharpness of the Boosted Covering Bound**: for every `d, a : Nat` and any field `F`,
    there exists a weighted projective system `M` in `F^d` with `char M topSubspace = (2^d - 1)(a + 2)`
    such that every `x < char M topSubspace` is covered by a proper subspace `W < topSubspace`. -/
theorem boosted_covering_sharp (d a : Nat) :
    ∃ M : WeightedProjSystem F d,
      char M topSubspace = (2 ^ d - 1) * (a + 2) ∧
      ∀ x < char M topSubspace,
        ∃ (W : Subspace F d) (dW : Nat), HasDim W dW ∧ W.lt topSubspace ∧
          char M W ≤ x ∧ x ≤ char M W + (d - dW) + a := by
  let ptOf : Fin d → ProjPt F d := fun i => mkProjPt (stdBasis i) (stdBasis_ne_zero i)
  let supp : List (ProjPt F d) := (List.finRange d).map ptOf
  have hnd_supp : supp.Nodup := nodup_map_of_inj stdBasis_pt_inj (List.nodup_finRange d)
  let multFn : ProjPt F d → Nat := fun P =>
    if h : propBool (∃ i : Fin d, ptOf i = P) = true then
      2 ^ (Classical.choose ((propBool_eq_true _).mp h)).val * (a + 2)
    else 0
  have hmult_pt : ∀ i : Fin d, multFn (ptOf i) = 2 ^ i.val * (a + 2) := by
    intro i
    simp only [multFn]
    have hex : ∃ j : Fin d, ptOf j = ptOf i := ⟨i, rfl⟩
    have hpb : propBool (∃ j : Fin d, ptOf j = ptOf i) = true := propBool_pos hex
    simp only [hpb, dite_true]
    have hchoose : Classical.choose ((propBool_eq_true _).mp hpb) = i :=
      stdBasis_pt_inj _ _ (Classical.choose_spec ((propBool_eq_true _).mp hpb))
    rw [hchoose]
  let M : WeightedProjSystem F d :=
    { support := supp
      nodup := hnd_supp
      mult := multFn
      pos_on_support := by
        intro P hP
        rw [List.mem_map] at hP
        rcases hP with ⟨i, _, rfl⟩
        rw [hmult_pt i]
        have h1 : 1 ≤ 2 ^ i.val := Nat.one_le_two_pow
        exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega)) }
  have htot : char M topSubspace = (2 ^ d - 1) * (a + 2) := by
    rw [char_top]
    unfold totalWeight
    change ((supp.map multFn)).sum = (2 ^ d - 1) * (a + 2)
    simp only [supp, List.map_map]
    have hmap : (List.finRange d).map (multFn ∘ ptOf) =
        (List.finRange d).map (fun i : Fin d => 2 ^ i.val * (a + 2)) := by
      apply List.map_congr_left
      intro i _; exact hmult_pt i
    rw [hmap]
    have hfact : ∀ (l : List (Fin d)),
        (l.map (fun i => 2 ^ i.val * (a + 2))).sum = (l.map (fun i => 2 ^ i.val)).sum * (a + 2) := by
      intro l
      induction l with
      | nil => simp
      | cons i rest ihr => simp [ihr, Nat.add_mul]
    rw [hfact, sum_pow2_finRange]
  refine ⟨M, htot, ?_⟩
  intro x hx
  rw [htot] at hx
  have hdiv_le : (x / (a + 2)) * (a + 2) ≤ x := Nat.div_mul_le_self x (a + 2)
  have hq_lt : x / (a + 2) < 2 ^ d - 1 := by
    have h2 : (x / (a + 2)) * (a + 2) < (2 ^ d - 1) * (a + 2) := Nat.lt_of_le_of_lt hdiv_le hx
    exact Nat.lt_of_mul_lt_mul_right h2
  have hq_lt2 : x / (a + 2) < 2 ^ d := Nat.lt_of_lt_of_le hq_lt (Nat.sub_le _ _)
  rcases exists_subset_sum_pow2 d (x / (a + 2)) hq_lt2 with ⟨S, hSnd, hSsum⟩
  let W := spanSubspace (S.map (stdBasis (F := F)))
  have hSli : LinIndep (S.map (stdBasis (F := F))) := by
    have hgen : ∀ (l : List (Fin d)), l.Nodup → LinIndep (l.map (stdBasis (F := F))) := by
      intro l
      induction l with
      | nil => intro _; exact LinIndep.nil
      | cons i rest ihr =>
        intro hnd
        rw [List.nodup_cons] at hnd
        apply LinIndep.cons
        · intro hsp
          rcases hsp with ⟨cs, hcs, heq⟩
          have hzero : linComb cs i = Field.zero := by
            clear heq
            induction cs with
            | nil => rfl
            | cons p ps ihp =>
              rcases p with ⟨c, w⟩
              have hw := hcs (c, w) (by simp)
              rw [List.mem_map] at hw
              rcases hw with ⟨j, hj, rfl⟩
              have hij : i ≠ j := fun h => hnd.1 (h ▸ hj)
              simp [linComb, vadd, vsmul, stdBasis, hij, mul_zero, Field.zero_add]
              exact ihp (fun r hr => hcs r (by simp [hr]))
          rw [heq] at hzero
          simp [stdBasis] at hzero
          exact one_ne_zero hzero
        · exact ihr hnd.2
    exact hgen S hSnd
  have hWdim : HasDim W S.length := ⟨S.map stdBasis, by simp, hSli, fun _ => by simp [W]⟩
  have hmem_iff : ∀ i : Fin d, ptInSubspace (ptOf i) W ↔ i ∈ S := by
    intro i
    rw [ptInSubspace_mk, spanSubspace_mem]
    constructor
    · intro hsp
      by_cases hi : i ∈ S
      · exact hi
      · exfalso
        rcases hsp with ⟨cs, hcs, heq⟩
        have hzero : linComb cs i = Field.zero := by
          clear heq
          induction cs with
          | nil => rfl
          | cons p ps ihp =>
            rcases p with ⟨c, w⟩
            have hw := hcs (c, w) (by simp)
            rw [List.mem_map] at hw
            rcases hw with ⟨j, hj, rfl⟩
            have hij : i ≠ j := fun h => hi (h ▸ hj)
            simp [linComb, vadd, vsmul, stdBasis, hij, mul_zero, Field.zero_add]
            exact ihp (fun r hr => hcs r (by simp [hr]))
        rw [heq] at hzero
        simp [stdBasis] at hzero
        exact one_ne_zero hzero
    · intro hi
      exact inSpan_mem (List.mem_map.mpr ⟨i, hi, rfl⟩)
  have hS_proper : ∃ j : Fin d, j ∉ S := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ j : Fin d, j ∈ S := fun j => Classical.byContradiction fun h => hno ⟨j, h⟩
    have hperm : ((List.finRange d).map (fun i : Fin d => 2 ^ i.val)).sum ≤
        (S.map (fun i : Fin d => 2 ^ i.val)).sum := by
      have hgen : ∀ (l₁ l₂ : List (Fin d)), l₁.Nodup → (∀ i ∈ l₁, i ∈ l₂) →
          (l₁.map (fun i => 2 ^ i.val)).sum ≤ (l₂.map (fun i => 2 ^ i.val)).sum := by
        intro l₁
        induction l₁ with
        | nil => intro _ _ _; simp
        | cons a rest ih1 =>
          intro l₂ hnd hsub
          rw [List.nodup_cons] at hnd
          have ha : a ∈ l₂ := hsub a (by simp)
          rcases List.append_of_mem ha with ⟨pre, suf, rfl⟩
          have hsub' : ∀ x ∈ rest, x ∈ pre ++ suf := by
            intro x hx
            have h1 := hsub x (by simp [hx])
            simp only [List.mem_append, List.mem_cons] at h1 ⊢
            rcases h1 with h | h | h
            · exact Or.inl h
            · exact False.elim (hnd.1 (h ▸ hx))
            · exact Or.inr h
          have ih' := ih1 (pre ++ suf) hnd.2 hsub'
          simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih' ⊢
          omega
      exact hgen (List.finRange d) S (List.nodup_finRange d) (fun i _ => hall i)
    rw [sum_pow2_finRange, hSsum] at hperm
    omega
  rcases hS_proper with ⟨j₀, hj₀⟩
  have hWlt : W.lt topSubspace :=
    ⟨fun _ _ => trivial, stdBasis j₀, trivial, fun h => hj₀ ((hmem_iff j₀).mp h)⟩
  have hcharW : char M W = (x / (a + 2)) * (a + 2) := by
    unfold char
    have hsum_eq : ∀ (l : List (Fin d)),
        (((l.map ptOf).filter (fun P => propBool (ptInSubspace P W))).map multFn).sum =
        ((l.filter (fun i => propBool (i ∈ S))).map (fun i => 2 ^ i.val * (a + 2))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i rest ihr =>
        by_cases hi : i ∈ S
        · have hPi : ptInSubspace (ptOf i) W := (hmem_iff i).mpr hi
          simp [propBool_pos hi, propBool_pos hPi, hmult_pt i, ihr]
        · have hPi : ¬ ptInSubspace (ptOf i) W := fun h => hi ((hmem_iff i).mp h)
          simp [propBool_neg hi, propBool_neg hPi, ihr]
    change (((List.finRange d).map ptOf).filter (fun P => propBool (ptInSubspace P W)) |>.map multFn).sum = _
    rw [hsum_eq (List.finRange d)]
    have hperm_sum : ∀ (f : Fin d → Nat) (l₁ l₂ : List (Fin d)),
        l₁.Nodup → l₂.Nodup → (∀ i, i ∈ l₁ ↔ i ∈ l₂) →
        (l₁.map f).sum = (l₂.map f).sum := by
      intro f l₁
      induction l₁ with
      | nil =>
        intro l₂ _ _ hiff
        cases l₂ with
        | nil => rfl
        | cons b _ => exact False.elim (by simpa using (hiff b).mpr (by simp))
      | cons a rest ih1 =>
        intro l₂ hnd₁ hnd₂ hiff
        rw [List.nodup_cons] at hnd₁
        have ha : a ∈ l₂ := (hiff a).mp (by simp)
        rcases List.append_of_mem ha with ⟨pre, suf, rfl⟩
        have hnd' : (pre ++ suf).Nodup := by
          rw [List.nodup_append] at hnd₂ ⊢
          rcases hnd₂ with ⟨h1, h2, h3⟩
          rw [List.nodup_cons] at h2
          refine ⟨h1, h2.2, fun x hx y hy => h3 x hx y (by simp [hy])⟩
        have ha_not_ps : a ∉ pre ++ suf := by
          rw [List.nodup_append] at hnd₂
          rcases hnd₂ with ⟨_, h2, h3⟩
          rw [List.nodup_cons] at h2
          intro hmem
          rw [List.mem_append] at hmem
          cases hmem with
          | inl h => exact h3 a h a (by simp) rfl
          | inr h => exact h2.1 h
        have hiff' : ∀ i, i ∈ rest ↔ i ∈ pre ++ suf := by
          intro i
          have h := hiff i
          by_cases hia : i = a
          · subst hia; exact ⟨fun h1 => False.elim (hnd₁.1 h1), fun h1 => False.elim (ha_not_ps h1)⟩
          · simp only [List.mem_cons, hia, false_or, List.mem_append] at h ⊢
            exact h
        have ih' := ih1 (pre ++ suf) hnd₁.2 hnd' hiff'
        simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at ih' ⊢
        omega
    rw [hperm_sum (fun i => 2 ^ i.val * (a + 2)) ((List.finRange d).filter (fun i => propBool (i ∈ S))) S
      ((List.nodup_finRange d).filter _) hSnd (by intro i; simp)]
    have hfact : ∀ (l : List (Fin d)),
        (l.map (fun i => 2 ^ i.val * (a + 2))).sum = (l.map (fun i => 2 ^ i.val)).sum * (a + 2) := by
      intro l
      induction l with
      | nil => simp
      | cons i rest ihr => simp [ihr, Nat.add_mul]
    rw [hfact, hSsum]
  have hSlt : S.length < d := hasDim_lt_of_lt hWdim topSubspace_hasDim hWlt
  have hdiv_add : (x / (a + 2)) * (a + 2) + x % (a + 2) = x := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod x (a + 2)
  have hmod_lt : x % (a + 2) < a + 2 := Nat.mod_lt x (by omega)
  refine ⟨W, S.length, hWdim, hWlt, ?_, ?_⟩
  · rw [hcharW]; exact hdiv_le
  · rw [hcharW]; omega

/-! ## Section 5: Complete Resolution of Conjecture 1 (Problem 5.1) -/

def IsProjectiveSystem (M : WeightedProjSystem F k) (n : Nat) : Prop :=
  totalWeight M = n ∧ ∀ v : Vec F k, InSpan (M.support.map ptRep) v

def IsRFCS (M : WeightedProjSystem F k) (n r : Nat) : Prop :=
  IsProjectiveSystem M n ∧
  ∀ x : Nat, (∃ U : Subspace F k, HasDim U (k - r) ∧ char M U = x) ↔ x ≤ n - r

/-- **Theorem (Necessity — Resolution of Problem 5.1)**:
    Every `r`-FCS projective `[n, k]` system over any field `F` satisfies
    `n - r + 1 < 2 ^ (k - r + 1)`. -/
theorem rfcs_necessity {n r : Nat} (_hr1 : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n)
    (M : WeightedProjSystem F k) (hM : IsRFCS M n r) :
    n - r + 1 < 2 ^ (k - r + 1) := by
  have hU₀_ex : ∃ U₀ : Subspace F k, HasDim U₀ (k - r) ∧ char M U₀ = n - r :=
    (hM.2 (n - r)).mpr (Nat.le_refl _)
  rcases hU₀_ex with ⟨U₀, hU₀dim, hU₀char⟩
  let S_out := M.support.filter (fun P => !propBool (ptInSubspace P U₀))
  have hsum_out : (S_out.map M.mult).sum = r := by
    have hsplit := list_sum_filter_add_not M.support (fun P => propBool (ptInSubspace P U₀)) M.mult
    have htot : (M.support.map M.mult).sum = n := hM.1.1
    have hU₀' : ((M.support.filter (fun P => propBool (ptInSubspace P U₀))).map M.mult).sum = n - r :=
      hU₀char
    change ((M.support.filter (fun P => !propBool (ptInSubspace P U₀))).map M.mult).sum = r
    omega
  have hlen_le : S_out.length ≤ r := by
    have hgen : ∀ (l : List (ProjPt F k)), (∀ P ∈ l, 1 ≤ M.mult P) → l.length ≤ (l.map M.mult).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons P rest ih =>
        intro hpos
        have h1 := hpos P (by simp)
        have h2 := ih (fun Q hQ => hpos Q (by simp [hQ]))
        simp; omega
    have := hgen S_out (fun P hP => M.pos_on_support P (List.mem_filter.mp hP).1)
    omega
  rcases hU₀dim with ⟨B₀, hB₀len, hB₀li, hB₀sp⟩
  have hspan_all : ∀ v : Vec F k, InSpan (B₀ ++ S_out.map ptRep) v := by
    intro v
    apply inSpan_trans (S₁ := M.support.map ptRep) _ (hM.1.2 v)
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨P, hPmem, rfl⟩
    by_cases hPU₀ : ptInSubspace P U₀
    · exact inSpan_mono (fun x hx => List.mem_append_left _ hx)
        ((hB₀sp (ptRep P)).mp ((ptInSubspace_iff_rep P U₀).mp hPU₀))
    · have hPin : P ∈ S_out := List.mem_filter.mpr ⟨hPmem, by simp [propBool_neg hPU₀]⟩
      exact inSpan_mem (List.mem_append_right _ (List.mem_map.mpr ⟨P, hPin, rfl⟩))
  have hlen_ge : k ≤ B₀.length + S_out.length := by
    have hst := steinitz_le stdBasis_linIndep (fun v _ => hspan_all v)
    rw [stdBasisList_length, List.length_append, List.length_map] at hst
    exact hst
  have hS_out_len : S_out.length = r := by omega
  have hmult_one : ∀ P ∈ S_out, M.mult P = 1 := by
    have hgen : ∀ (l : List (ProjPt F k)),
        (∀ P ∈ l, 1 ≤ M.mult P) → (l.map M.mult).sum = l.length → ∀ P ∈ l, M.mult P = 1 := by
      intro l
      induction l with
      | nil => intro _ _ P hP; simp at hP
      | cons Q rest ih =>
        intro hpos hsum P hP
        have hQ : 1 ≤ M.mult Q := hpos Q (by simp)
        have hpos_rest : ∀ x ∈ rest, 1 ≤ M.mult x := fun x hx => hpos x (by simp [hx])
        have hrest_le : rest.length ≤ (rest.map M.mult).sum := by
          clear ih hsum hP P hQ Q hpos
          induction rest with
          | nil => simp
          | cons a bs ihb =>
            have ha := hpos_rest a (by simp)
            have hb := ihb (fun x hx => hpos_rest x (by simp [hx]))
            simp; omega
        simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
        rw [List.mem_cons] at hP
        cases hP with
        | inl h => subst h; omega
        | inr h => exact ih hpos_rest (by omega) P h
    exact hgen S_out (fun P hP => M.pos_on_support P (List.mem_filter.mp hP).1) (by omega)
  have hli_direct : LinIndep (B₀ ++ S_out.map ptRep) := by
    have hgen : ∀ (L : List (Vec F k)), L.length = k → (∀ v : Vec F k, InSpan L v) → LinIndep L := by
      intro L hlen hsp
      have hrec : ∀ (A B : List (Vec F k)), (A ++ B).length = k →
          (∀ v : Vec F k, InSpan (A ++ B) v) → LinIndep B := by
        intro A B
        induction B generalizing A with
        | nil => intro _ _; exact LinIndep.nil
        | cons x rest ihB =>
          intro hABlen hABsp
          apply LinIndep.cons
          · intro hx_in
            have hsp' : ∀ v : Vec F k, InSpan (A ++ rest) v := by
              intro v
              apply inSpan_trans (S₁ := A ++ x :: rest) _ (hABsp v)
              intro y hy
              rw [List.mem_append, List.mem_cons] at hy
              rcases hy with hyA | rfl | hyr
              · exact inSpan_mem (List.mem_append_left _ hyA)
              · exact inSpan_mono (fun z hz => List.mem_append_right _ hz) hx_in
              · exact inSpan_mem (List.mem_append_right _ hyr)
            have hst := steinitz_le stdBasis_linIndep (fun v _ => hsp' v)
            rw [stdBasisList_length] at hst
            simp at hABlen hst
            omega
          · have hlen' : ((A ++ [x]) ++ rest).length = k := by simp at hABlen ⊢; omega
            have hsp' : ∀ v : Vec F k, InSpan ((A ++ [x]) ++ rest) v := by
              intro v
              have := hABsp v
              rwa [List.append_assoc, List.singleton_append]
            exact ihB (A ++ [x]) hlen' hsp'
      exact hrec [] L hlen hsp
    exact hgen (B₀ ++ S_out.map ptRep) (by simp [hB₀len, hS_out_len]; omega) hspan_all
  have hli_sub_out : ∀ (W : Subspace F k) (B_W : List (Vec F k)) (J : List (ProjPt F k)),
      IsBasis W B_W → W.le U₀ → J.Nodup → (∀ P ∈ J, P ∈ S_out) →
      LinIndep (B_W ++ J.map ptRep) := by
    intro W B_W J ⟨hBWli, hBWsp⟩ hWU₀ hJnd hJsub
    have hno_dep : ∀ (l₁ l₂ : List (Vec F k)),
        LinIndep (l₁ ++ l₂) → ∀ (a : Vec F k) (r : List (Vec F k)),
          l₂ = a :: r → ¬ InSpan (l₁ ++ r) a := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ hli a r heq
        subst heq
        exact linIndep_head_not_inSpan hli
      | cons x xs ih₁ =>
        intro l₂ hli a r heq
        subst heq
        intro ha
        simp only [List.cons_append] at hli ha
        rw [inSpan_cons_iff] at ha
        rcases ha with ⟨c, u, hu, haeq⟩
        by_cases hc : c = Field.zero
        · subst hc
          rw [vsmul_zero_scalar, vzero_add] at haeq
          rw [← haeq] at hu
          exact ih₁ (a :: r) (linIndep_tail hli) a r rfl hu
        · apply linIndep_head_not_inSpan hli
          have hx_eq : x = vsmul (Field.inv c) (vsub a u) := by
            rw [haeq, vsub_add_right, vsmul_mul, inv_mul c hc, vsmul_one]
          rw [hx_eq]
          refine inSpan_smul _ (inSpan_sub (inSpan_mem (List.mem_append_right _ (by simp))) ?_)
          exact inSpan_mono (fun z hz => by
            rw [List.mem_append] at hz ⊢
            cases hz with
            | inl h => exact Or.inl h
            | inr h => exact Or.inr (by simp [h])) hu
    have hli_drop : ∀ (A B : List (Vec F k)) (v : Vec F k),
        LinIndep (A ++ v :: B) → LinIndep (A ++ B) := by
      intro A
      induction A with
      | nil => intro B v h; exact linIndep_tail h
      | cons x xs ihA =>
        intro B v h
        simp only [List.cons_append] at h ⊢
        apply LinIndep.cons
        · intro hsp
          exact linIndep_head_not_inSpan h (inSpan_mono (fun z hz => by
            rw [List.mem_append] at hz ⊢
            cases hz with
            | inl h1 => exact Or.inl h1
            | inr h1 => exact Or.inr (by simp [h1])) hsp)
        · exact ihA B v (linIndep_tail h)
    have hli_sub_S : ∀ (S : List (ProjPt F k)) (J : List (ProjPt F k)),
        LinIndep (B₀ ++ S.map ptRep) → J.Nodup → (∀ P ∈ J, P ∈ S) →
        LinIndep (B₀ ++ J.map ptRep) := by
      intro S J
      induction J generalizing S with
      | nil =>
        intro _ _ _
        simpa using hB₀li
      | cons P rest ihJ =>
        intro hli hnd hsub
        rw [List.nodup_cons] at hnd
        have hP : P ∈ S := hsub P (by simp)
        rcases List.append_of_mem hP with ⟨pre, suf, rfl⟩
        have hli' : LinIndep (B₀ ++ (pre ++ suf).map ptRep) := by
          have h1 : B₀ ++ (pre ++ P :: suf).map ptRep =
              (B₀ ++ pre.map ptRep) ++ ptRep P :: suf.map ptRep := by simp [List.append_assoc]
          rw [h1] at hli
          have h2 := hli_drop (B₀ ++ pre.map ptRep) (suf.map ptRep) (ptRep P) hli
          simpa [List.append_assoc] using h2
        have hsub' : ∀ Q ∈ rest, Q ∈ pre ++ suf := by
          intro Q hQ
          have h1 := hsub Q (by simp [hQ])
          simp only [List.mem_append, List.mem_cons] at h1 ⊢
          rcases h1 with h | h | h
          · exact Or.inl h
          · exact False.elim (hnd.1 (h ▸ hQ))
          · exact Or.inr h
        have hrest_li := ihJ (pre ++ suf) hli' hnd.2 hsub'
        have hPnot : ¬ InSpan (B₀ ++ rest.map ptRep) (ptRep P) := by
          intro hsp
          have h1 : B₀ ++ (pre ++ P :: suf).map ptRep =
              (B₀ ++ pre.map ptRep) ++ ptRep P :: suf.map ptRep := by simp [List.append_assoc]
          rw [h1] at hli
          have hnd_P := hno_dep (B₀ ++ pre.map ptRep) (ptRep P :: suf.map ptRep) hli (ptRep P) (suf.map ptRep) rfl
          apply hnd_P
          apply inSpan_mono _ hsp
          intro z hz
          rw [List.mem_append] at hz
          cases hz with
          | inl h => exact List.mem_append_left _ (List.mem_append_left _ h)
          | inr h =>
            rw [List.mem_map] at h
            rcases h with ⟨Q, hQ, rfl⟩
            have hQ' := hsub' Q hQ
            rw [List.mem_append] at hQ'
            cases hQ' with
            | inl h1 => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨Q, h1, rfl⟩))
            | inr h1 => exact List.mem_append_right _ (List.mem_map.mpr ⟨Q, h1, rfl⟩)
        have h_ins : ∀ (A B : List (Vec F k)) (v : Vec F k),
            LinIndep (A ++ B) → ¬ InSpan (A ++ B) v → LinIndep (A ++ v :: B) := by
          intro A
          induction A with
          | nil => intro B v h1 h2; exact LinIndep.cons h2 h1
          | cons x xs ihA =>
            intro B v h1 h2
            simp only [List.cons_append] at h1 h2 ⊢
            apply LinIndep.cons
            · intro hx
              rw [inSpan_append_iff] at hx
              rcases hx with ⟨u₁, u₂, hu₁, hu₂, hxeq⟩
              rw [inSpan_cons_iff] at hu₂
              rcases hu₂ with ⟨c, u₃, hu₃, hu₂eq⟩
              subst hu₂eq
              by_cases hc : c = Field.zero
              · subst hc
                rw [vsmul_zero_scalar, vzero_add] at hxeq
                apply linIndep_head_not_inSpan h1
                rw [hxeq]
                exact inSpan_append_iff.mpr ⟨u₁, u₃, hu₁, hu₃, rfl⟩
              · apply h2
                have hv_eq : v = vsmul (Field.inv c) (vsub x (vadd u₁ u₃)) := by
                  rw [hxeq]
                  have hre : vadd u₁ (vadd (vsmul c v) u₃) = vadd (vsmul c v) (vadd u₁ u₃) := by
                    rw [← vadd_assoc, vadd_comm u₁ (vsmul c v), vadd_assoc]
                  rw [hre, vsub_add_right, vsmul_mul, inv_mul c hc, vsmul_one]
                rw [hv_eq]
                refine inSpan_smul _ (inSpan_sub (inSpan_mem (by simp)) ?_)
                exact inSpan_add (inSpan_mono (fun z hz => by simp [hz]) hu₁)
                  (inSpan_mono (fun z hz => by simp [hz]) hu₃)
            · exact ihA B v (linIndep_tail h1)
                (fun hv => h2 (inSpan_mono (fun z hz => by simp [hz]) hv))
        exact h_ins B₀ (rest.map ptRep) (ptRep P) hrest_li hPnot
    have hB₀J : LinIndep (B₀ ++ J.map ptRep) := hli_sub_S S_out J hli_direct hJnd hJsub
    have hJ_li : LinIndep (J.map ptRep) := by
      have htail : ∀ (A B : List (Vec F k)), LinIndep (A ++ B) → LinIndep B := by
        intro A
        induction A with
        | nil => intro B h; exact h
        | cons _ _ ihA => intro B h; exact ihA B (linIndep_tail h)
      exact htail B₀ (J.map ptRep) hB₀J
    have hrep : ∀ (L : List (Vec F k)), LinIndep L → (∀ x ∈ L, InSpan B₀ x) →
        LinIndep (L ++ J.map ptRep) := by
      intro L
      induction L with
      | nil => intro _ _; exact hJ_li
      | cons x xs ihL =>
        intro hliL hLspan
        simp only [List.cons_append]
        apply LinIndep.cons
        · intro hx
          rw [inSpan_append_iff] at hx
          rcases hx with ⟨u₁, u₂, hu₁, hu₂, hxeq⟩
          have hu₂_in_B₀ : InSpan B₀ u₂ := by
            have hu₂_eq : u₂ = vsub x u₁ := by
              rw [hxeq, vsub_add_left]
            rw [hu₂_eq]
            exact inSpan_sub (hLspan x (by simp))
              (inSpan_trans (fun y hy => hLspan y (by simp [hy])) hu₁)
          have hu₂_zero : u₂ = vzero := by
            have hdisj : ∀ (R : List (Vec F k)) (v : Vec F k),
                LinIndep (B₀ ++ R) → InSpan B₀ v → InSpan R v → v = vzero := by
              intro R
              induction R with
              | nil =>
                intro v _ _ hvR
                rcases hvR with ⟨l, hl, rfl⟩
                cases l with
                | nil => rfl
                | cons p _ => exact False.elim (by simpa using hl p (by simp))
              | cons r rs ihR =>
                intro v hliR hvB₀ hvR
                rw [inSpan_cons_iff] at hvR
                rcases hvR with ⟨c, w, hw, hveq⟩
                by_cases hc : c = Field.zero
                · subst hc
                  rw [vsmul_zero_scalar, vzero_add] at hveq
                  rw [← hveq] at hw
                  exact ihR v (hli_drop B₀ rs r hliR) hvB₀ hw
                · exfalso
                  have hr_in : InSpan (B₀ ++ rs) r := by
                    have hr_eq : r = vsmul (Field.inv c) (vsub v w) := by
                      rw [hveq, vsub_add_right, vsmul_mul, inv_mul c hc, vsmul_one]
                    rw [hr_eq]
                    exact inSpan_smul _ (inSpan_sub (inSpan_mono (fun z hz => List.mem_append_left _ hz) hvB₀)
                      (inSpan_mono (fun z hz => List.mem_append_right _ hz) hw))
                  exact hno_dep B₀ (r :: rs) hliR r rs rfl hr_in
            exact hdisj (J.map ptRep) u₂ hB₀J hu₂_in_B₀ hu₂
          rw [hu₂_zero, vadd_zero] at hxeq
          subst hxeq
          exact linIndep_head_not_inSpan hliL hu₁
        · exact ihL (linIndep_tail hliL) (fun y hy => hLspan y (by simp [hy]))
    exact hrep B_W hBWli (fun x hx => (hB₀sp x).mp (hWU₀ x ((hBWsp x).mpr (inSpan_mem hx))))
  let M₀ := restrictSystem M U₀
  have hM₀_supp : ∀ P ∈ M₀.support, ptInSubspace P U₀ := restrictSystem_supported M U₀
  have hM₀_char : char M₀ U₀ = n - r := by
    rw [char_restrictSystem M U₀ U₀ (fun _ h => h), hU₀char]
  have hM₀_cov : ∀ x : Nat, x < char M₀ U₀ →
      ∃ (W : Subspace F k) (dW : Nat), HasDim W dW ∧ W.lt U₀ ∧
        char M₀ W ≤ x ∧ x ≤ char M₀ W + ((k - r) - dW) + 0 := by
    intro x hx
    rw [hM₀_char] at hx
    rcases (hM.2 x).mpr (by omega) with ⟨U, hUdim, hUchar⟩
    let W := interSubspace U U₀
    have hWU₀ : W.le U₀ := fun _ h => h.2
    have hWU : W.le U := fun _ h => h.1
    have hWltU₀ : W.lt U₀ := by
      refine ⟨hWU₀, ?_⟩
      apply Classical.byContradiction
      intro hno
      have hU₀leU : U₀.le U := fun v hv =>
        Classical.byContradiction fun hnv => hno ⟨v, hv, fun h => hnv h.1⟩
      have heq_sub := eq_of_le_of_hasDim_eq ⟨B₀, hB₀len, hB₀li, hB₀sp⟩ hUdim hU₀leU
      have hchar_eq : char M U = char M U₀ := by
        unfold char
        congr 1; congr 1
        apply List.filter_congr
        intro P _
        by_cases hPU₀ : ptInSubspace P U₀
        · have hPU : ptInSubspace P U := (ptInSubspace_iff_rep P U).mpr
            ((heq_sub (ptRep P)).mp ((ptInSubspace_iff_rep P U₀).mp hPU₀))
          simp [propBool_pos hPU, propBool_pos hPU₀]
        · have hPU : ¬ ptInSubspace P U := fun h => hPU₀ ((ptInSubspace_iff_rep P U₀).mpr
            ((heq_sub (ptRep P)).mpr ((ptInSubspace_iff_rep P U).mp h)))
          simp [propBool_neg hPU, propBool_neg hPU₀]
      omega
    rcases subspace_exists_dim W with ⟨dW, B_W, hBWlen, hBWbasis⟩
    let J := S_out.filter (fun P => propBool (ptInSubspace P U))
    have hJnd : J.Nodup := (M.nodup.filter _).filter _
    have hJsub : ∀ P ∈ J, P ∈ S_out := fun P hP => (List.mem_filter.mp hP).1
    have hchar_split : char M U = char M W + J.length := by
      unfold char
      have hgen : ∀ (l : List (ProjPt F k)),
          (∀ P ∈ l, ¬ ptInSubspace P U₀ → M.mult P = 1) →
          ((l.filter (fun P => propBool (ptInSubspace P U))).map M.mult).sum =
          ((l.filter (fun P => propBool (ptInSubspace P W))).map M.mult).sum +
          ((l.filter (fun P => !propBool (ptInSubspace P U₀))).filter
            (fun P => propBool (ptInSubspace P U))).length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons P rest ih =>
          intro h1
          have ih' := ih (fun Q hQ => h1 Q (by simp [hQ]))
          by_cases hPU : ptInSubspace P U
          · by_cases hPU₀ : ptInSubspace P U₀
            · have hPW : ptInSubspace P W := by
                rw [ptInSubspace_iff_rep] at hPU hPU₀ ⊢; exact ⟨hPU, hPU₀⟩
              simp only [List.filter_cons, propBool_pos hPU, propBool_pos hPU₀, propBool_pos hPW,
                Bool.not_true, ite_true, ite_false, Bool.false_eq_true, List.map_cons, List.sum_cons]
              omega
            · have hPW : ¬ ptInSubspace P W := by
                rw [ptInSubspace_iff_rep] at hPU₀ ⊢; intro h; exact hPU₀ h.2
              have hm1 : M.mult P = 1 := h1 P (by simp) hPU₀
              simp only [List.filter_cons, propBool_pos hPU, propBool_neg hPU₀, propBool_neg hPW,
                Bool.not_false, ite_true, ite_false, Bool.false_eq_true, List.map_cons, List.sum_cons,
                List.length_cons, hm1]
              omega
          · have hPW : ¬ ptInSubspace P W := by
              rw [ptInSubspace_iff_rep] at hPU ⊢; intro h; exact hPU h.1
            by_cases hPU₀ : ptInSubspace P U₀
            · simp only [List.filter_cons, propBool_neg hPU, propBool_pos hPU₀, propBool_neg hPW,
                Bool.not_true, ite_false, Bool.false_eq_true]
              exact ih'
            · simp only [List.filter_cons, propBool_neg hPU, propBool_neg hPU₀, propBool_neg hPW,
                Bool.not_false, ite_true, ite_false, Bool.false_eq_true]
              exact ih'
      exact hgen M.support (fun P hP hnot => hmult_one P (List.mem_filter.mpr ⟨hP, by simp [propBool_neg hnot]⟩))
    have hdim_bound : dW + J.length ≤ k - r := by
      have hli_WJ : LinIndep (B_W ++ J.map ptRep) := hli_sub_out W B_W J hBWbasis hWU₀ hJnd hJsub
      rcases hUdim with ⟨B_U, hBUlen, _, hBUsp⟩
      have hspan_U : ∀ v ∈ B_W ++ J.map ptRep, InSpan B_U v := by
        intro v hv
        rw [List.mem_append] at hv
        cases hv with
        | inl h => exact (hBUsp v).mp (hWU v ((hBWbasis.2 v).mpr (inSpan_mem h)))
        | inr h =>
          rw [List.mem_map] at h
          rcases h with ⟨P, hP, rfl⟩
          have hPU : ptInSubspace P U := (propBool_eq_true _).mp (List.mem_filter.mp hP).2
          exact (hBUsp (ptRep P)).mp ((ptInSubspace_iff_rep P U).mp hPU)
      have hst := steinitz_le hli_WJ hspan_U
      rw [List.length_append, List.length_map, hBWlen, hBUlen] at hst
      exact hst
    have hM₀W : char M₀ W = char M W := char_restrictSystem M U₀ W hWU₀
    refine ⟨W, dW, ⟨B_W, hBWlen, hBWbasis⟩, hWltU₀, by omega, by omega⟩
  have hbound := boosted_covering_bound (k - r) 0 U₀ M₀ ⟨B₀, hB₀len, hB₀li, hB₀sp⟩ hM₀_supp hM₀_cov
  rw [hM₀_char] at hbound
  have hpow : 2 ^ (k - r + 1) = 2 ^ (k - r) * 2 := Nat.pow_succ _ _
  have hpos : 1 ≤ 2 ^ (k - r) := Nat.one_le_two_pow
  omega

theorem exists_full_subset_sum_weights :
    ∀ k₀ N : Nat, 1 ≤ k₀ → k₀ ≤ N → N < 2 ^ k₀ →
      ∃ ws : List Nat, ws.length = k₀ ∧ (∀ w ∈ ws, 1 ≤ w) ∧ ws.sum = N ∧
        ∀ m ≤ N, ∃ mask : List Bool, mask.length = k₀ ∧
          ((mask.zip ws).map (fun p => if p.1 then p.2 else 0)).sum = m := by
  intro k₀
  induction k₀ with
  | zero => intro _ h; omega
  | succ k' ih =>
    intro N _ hkN hNlt
    cases k' with
    | zero =>
      have hN1 : N = 1 := by omega
      subst hN1
      refine ⟨[1], rfl, by simp, rfl, ?_⟩
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨[false], rfl, rfl⟩
      · have hm1 : m = 1 := by omega
        subst hm1; exact ⟨[true], rfl, rfl⟩
    | succ k'' =>
      have hk₁_pow : k'' + 1 < 2 ^ (k'' + 1) := by
        clear ih hkN hNlt N
        induction (k'' + 1) with
        | zero => omega
        | succ m ihm =>
          rw [Nat.pow_succ]
          have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          omega
      have hpow : 2 ^ (k'' + 2) = 2 * 2 ^ (k'' + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      let w_last := min ((N + 1) / 2) (N - (k'' + 1))
      let N' := N - w_last
      have hw_pos : 1 ≤ w_last := by omega
      have hN'_ge : k'' + 1 ≤ N' := by omega
      have hN'_lt : N' < 2 ^ (k'' + 1) := by omega
      have hw_le_N' : w_last ≤ N' + 1 := by omega
      rcases ih N' (by omega) hN'_ge hN'_lt with ⟨ws, hlen, hpos, hsum, hcov⟩
      refine ⟨w_last :: ws, by simp [hlen], ?_, by simp [hsum]; omega, ?_⟩
      · intro w hw
        rw [List.mem_cons] at hw
        cases hw with
        | inl h => subst h; exact hw_pos
        | inr h => exact hpos w h
      · intro m hm
        by_cases hle : m ≤ N'
        · rcases hcov m hle with ⟨mask, hmlen, hmsum⟩
          exact ⟨false :: mask, by simp [hmlen], by simp [hmsum]⟩
        · rcases hcov (m - w_last) (by omega) with ⟨mask, hmlen, hmsum⟩
          exact ⟨true :: mask, by simp [hmlen], by simp [hmsum]; omega⟩

/-- **Theorem (Sufficiency)**:
    Whenever `1 ≤ r ≤ k ≤ n` and `n - r + 1 < 2 ^ (k - r + 1)`, there exists an `r`-FCS
    projective `[n, k]` system over any field `F`. -/
theorem rfcs_sufficiency {n r : Nat} (hr1 : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n)
    (hbound : n - r + 1 < 2 ^ (k - r + 1)) :
    ∃ M : WeightedProjSystem F k, IsRFCS M n r := by
  let k₀ := k - r + 1
  let N := n - r + 1
  rcases exists_full_subset_sum_weights k₀ N (by omega) (by omega) hbound with
    ⟨ws, hwslen, hwspos, hwssum, hwscov⟩
  let allWeights : List Nat := ws ++ List.replicate (r - 1) 1
  have hall_len : allWeights.length = k := by
    simp only [allWeights, List.length_append, List.length_replicate, hwslen, k₀]
    omega
  let wFn : Fin k → Nat := fun i => allWeights[i.val]'(by rw [hall_len]; exact i.isLt)
  have hwFn_pos : ∀ i : Fin k, 1 ≤ wFn i := by
    intro i
    have hmem : allWeights[i.val]'(by rw [hall_len]; exact i.isLt) ∈ allWeights :=
      List.getElem_mem _
    rw [List.mem_append] at hmem
    cases hmem with
    | inl h => exact hwspos _ h
    | inr h => rcases List.mem_replicate.mp h with ⟨_, h1⟩; change 1 ≤ allWeights[i.val]'(by rw [hall_len]; exact i.isLt); rw [h1]; exact Nat.le_refl 1
  let ptOf : Fin k → ProjPt F k := fun i => mkProjPt (stdBasis i) (stdBasis_ne_zero i)
  let supp := (List.finRange k).map ptOf
  have hnd_supp : supp.Nodup := nodup_map_of_inj stdBasis_pt_inj (List.nodup_finRange k)
  let multFn : ProjPt F k → Nat := fun P =>
    if h : propBool (∃ i : Fin k, ptOf i = P) = true then
      wFn (Classical.choose ((propBool_eq_true _).mp h))
    else 0
  have hmult_pt : ∀ i : Fin k, multFn (ptOf i) = wFn i := by
    intro i
    simp only [multFn]
    have hex : ∃ j : Fin k, ptOf j = ptOf i := ⟨i, rfl⟩
    have hpb : propBool (∃ j : Fin k, ptOf j = ptOf i) = true := propBool_pos hex
    simp only [hpb, dite_true]
    have hchoose : Classical.choose ((propBool_eq_true _).mp hpb) = i :=
      stdBasis_pt_inj _ _ (Classical.choose_spec ((propBool_eq_true _).mp hpb))
    rw [hchoose]
  let M : WeightedProjSystem F k :=
    { support := supp
      nodup := hnd_supp
      mult := multFn
      pos_on_support := by
        intro P hP
        rw [List.mem_map] at hP
        rcases hP with ⟨i, _, rfl⟩
        rw [hmult_pt i]
        exact hwFn_pos i }
  have htot : totalWeight M = n := by
    unfold totalWeight
    change (supp.map multFn).sum = n
    simp only [supp, List.map_map]
    have hmap : (List.finRange k).map (multFn ∘ ptOf) = allWeights := by
      apply List.ext_getElem (by simp [hall_len])
      intro idx h1 h2
      simp only [List.getElem_map, Function.comp, hmult_pt, List.getElem_finRange]
      rfl
    rw [hmap]
    have hrep : ∀ m : Nat, (List.replicate m 1).sum = m := by
      intro m; induction m with | zero => rfl | succ m' ih => simp [List.replicate_succ, ih]; omega
    simp only [allWeights, List.sum_append, hwssum, N, hrep]
    omega
  have hspan : ∀ v : Vec F k, InSpan (M.support.map ptRep) v := by
    intro v
    apply inSpan_trans (S₁ := stdBasisList k) _ (inSpan_stdBasisList v)
    intro w hw
    simp only [stdBasisList, List.mem_map] at hw
    rcases hw with ⟨i, hi, rfl⟩
    have hPi : ptOf i ∈ M.support := List.mem_map.mpr ⟨i, hi, rfl⟩
    have hmem_sp : ptInSubspace (ptOf i) (spanSubspace [ptRep (ptOf i)]) := by
      rw [ptInSubspace_iff_rep, spanSubspace_mem]
      exact inSpan_mem (by simp)
    rw [ptInSubspace_mk, spanSubspace_mem] at hmem_sp
    exact inSpan_mono (fun z hz => by
      simp at hz; subst hz; exact List.mem_map.mpr ⟨ptOf i, hPi, rfl⟩) hmem_sp
  refine ⟨M, ⟨htot, hspan⟩, ?_⟩
  intro x
  constructor
  · rintro ⟨U, ⟨B_U, hBUlen, _, hBUsp⟩, rfl⟩
    let inU := (List.finRange k).filter (fun i => propBool (U.mem (stdBasis i)))
    have hinU_li : LinIndep (inU.map (stdBasis (F := F))) := by
      have hgen : ∀ (l : List (Fin k)), l.Nodup → LinIndep (l.map (stdBasis (F := F))) := by
        intro l
        induction l with
        | nil => intro _; exact LinIndep.nil
        | cons a rest ihr =>
          intro hnd
          rw [List.nodup_cons] at hnd
          apply LinIndep.cons
          · intro hsp
            rcases hsp with ⟨cs, hcs, heq⟩
            have hzero : linComb cs a = Field.zero := by
              clear heq
              induction cs with
              | nil => rfl
              | cons p ps ihp =>
                rcases p with ⟨c, w⟩
                have hw := hcs (c, w) (by simp)
                rw [List.mem_map] at hw
                rcases hw with ⟨b, hb, rfl⟩
                have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
                simp [linComb, vadd, vsmul, stdBasis, hab, mul_zero, Field.zero_add]
                exact ihp (fun q hq => hcs q (by simp [hq]))
            rw [heq] at hzero
            simp [stdBasis] at hzero
            exact one_ne_zero hzero
          · exact ihr hnd.2
      exact hgen inU ((List.nodup_finRange k).filter _)
    have hinU_le : inU.length ≤ k - r := by
      have hst := steinitz_le hinU_li (by
        intro v hv
        rw [List.mem_map] at hv
        rcases hv with ⟨i, hi, rfl⟩
        have hU : U.mem (stdBasis i) := (propBool_eq_true _).mp (List.mem_filter.mp hi).2
        exact (hBUsp _).mp hU)
      rw [List.length_map, hBUlen] at hst
      exact hst
    let outU := (List.finRange k).filter (fun i => !propBool (U.mem (stdBasis i)))
    have hsplit_len : inU.length + outU.length = k := by
      have hgen : ∀ (l : List (Fin k)) (p : Fin k → Bool),
          (l.filter p).length + (l.filter (fun i => !p i)).length = l.length := by
        intro l p
        induction l with
        | nil => simp
        | cons a rest ih => cases hpa : p a <;> simp [hpa] <;> omega
      have := hgen (List.finRange k) (fun i => propBool (U.mem (stdBasis i)))
      simpa [inU, outU] using this
    have houtU_ge : r ≤ outU.length := by omega
    have houtU_sum : outU.length ≤ (outU.map wFn).sum := by
      have hgen : ∀ (l : List (Fin k)), l.length ≤ (l.map wFn).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a rest ih =>
          have := hwFn_pos a
          simp; omega
      exact hgen outU
    have hchar_split : char M U + (outU.map wFn).sum = totalWeight M := by
      unfold char totalWeight
      have h1 := list_sum_filter_add_not (List.finRange k) (fun i => propBool (U.mem (stdBasis i))) wFn
      have h_in : (((List.finRange k).map ptOf).filter (fun P => propBool (ptInSubspace P U)) |>.map multFn).sum =
          (inU.map wFn).sum := by
        have hgen : ∀ (l : List (Fin k)),
            (((l.map ptOf).filter (fun P => propBool (ptInSubspace P U))).map multFn).sum =
            ((l.filter (fun i => propBool (U.mem (stdBasis i)))).map wFn).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a rest ih =>
            by_cases ha : U.mem (stdBasis a)
            · have hPa : ptInSubspace (ptOf a) U := ha
              simp [propBool_pos ha, propBool_pos hPa, hmult_pt a, ih]
            · have hPa : ¬ ptInSubspace (ptOf a) U := ha
              simp [propBool_neg ha, propBool_neg hPa, ih]
        exact hgen (List.finRange k)
      have h_tot : (((List.finRange k).map ptOf).map multFn).sum = ((List.finRange k).map wFn).sum := by
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _; exact hmult_pt i
      change (((List.finRange k).map ptOf).filter (fun P => propBool (ptInSubspace P U)) |>.map multFn).sum +
        (outU.map wFn).sum = (((List.finRange k).map ptOf).map multFn).sum
      rw [h_in, h_tot]
      exact h1
    omega
  · intro hx
    rcases hwscov x (by omega) with ⟨mask, hmlen, hmsum⟩
    have hex_false : ∃ j₀ : Fin k₀, mask[j₀.val]'(by omega) = false := by
      apply Classical.byContradiction
      intro hno
      have hall_true : ∀ (l₁ : List Bool) (l₂ : List Nat),
          l₁.length = l₂.length → (∀ b ∈ l₁, b = true) →
          ((l₁.zip l₂).map (fun p => if p.1 then p.2 else 0)).sum = l₂.sum := by
        intro l₁
        induction l₁ with
        | nil =>
          intro l₂ hlen _
          cases l₂ with
          | nil => rfl
          | cons _ _ => simp at hlen
        | cons b rest ih =>
          intro l₂ hlen htrue
          cases l₂ with
          | nil => simp at hlen
          | cons w ws' =>
            have hb : b = true := htrue b (by simp)
            simp [hb, ih ws' (by simp at hlen; omega) (fun c hc => htrue c (by simp [hc]))]
      have htr : ∀ b ∈ mask, b = true := by
        intro b hb
        rcases List.getElem_of_mem hb with ⟨idx, hidx, rfl⟩
        cases hval : mask[idx]'hidx with
        | true => rfl
        | false =>
          exfalso
          exact hno ⟨⟨idx, by omega⟩, hval⟩
      have heq := hall_true mask ws (by omega) htr
      omega
    rcases hex_false with ⟨j₀, hj₀⟩
    let inS : Fin k → Bool := fun i =>
      if h : i.val < k₀ then mask[i.val]'(by omega) else false
    let inT : Fin k → Bool := fun i =>
      if h : i.val < k₀ then !(mask[i.val]'(by omega)) else false
    let j₀' : Fin k := ⟨j₀.val, by omega⟩
    have hj₀'_T : inT j₀' = true := by
      simp only [inT, j₀', j₀.isLt, dite_true, hj₀, Bool.not_false]
    let B_S := ((List.finRange k).filter inS).map (stdBasis (F := F))
    let T_rest := (List.finRange k).filter (fun i => inT i && decide (i ≠ j₀'))
    let B_T := T_rest.map (fun i => vsub (stdBasis (F := F) i) (stdBasis j₀'))
    let B_U := B_S ++ B_T
    let U := spanSubspace B_U
    let T_all := (List.finRange k).filter inT
    let fsum : List (Fin k) → Vec F k → F := fun l v =>
      l.foldr (fun i acc => Field.add (v i) acc) Field.zero
    have hfsum_zero : ∀ l, fsum l (vzero : Vec F k) = Field.zero := by
      intro l; induction l with
      | nil => rfl
      | cons a rest ih =>
        change Field.add (vzero a) (fsum rest vzero) = Field.zero
        rw [ih]; exact Field.zero_add Field.zero
    have hfsum_add : ∀ l (u v : Vec F k), fsum l (vadd u v) = Field.add (fsum l u) (fsum l v) := by
      intro l u v
      induction l with
      | nil => simp [fsum, Field.zero_add]
      | cons a rest ih =>
        change Field.add (Field.add (u a) (v a)) (fsum rest (vadd u v)) =
          Field.add (Field.add (u a) (fsum rest u)) (Field.add (v a) (fsum rest v))
        rw [ih]
        rw [Field.add_assoc, ← Field.add_assoc (v a), Field.add_comm (v a) (fsum rest u),
            Field.add_assoc (fsum rest u), ← Field.add_assoc]
    have hfsum_smul : ∀ l (c : F) (v : Vec F k), fsum l (vsmul c v) = Field.mul c (fsum l v) := by
      intro l c v
      induction l with
      | nil => simp [fsum, mul_zero]
      | cons a rest ih =>
        change Field.add (Field.mul c (v a)) (fsum rest (vsmul c v)) =
          Field.mul c (Field.add (v a) (fsum rest v))
        rw [ih, Field.left_distrib]
    have hfsum_std : ∀ (l : List (Fin k)), l.Nodup → ∀ i : Fin k,
        fsum l (stdBasis i) = if i ∈ l then Field.one else Field.zero := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons a rest ih =>
        intro hnd i
        rw [List.nodup_cons] at hnd
        change Field.add (stdBasis i a) (fsum rest (stdBasis i)) =
          if i ∈ a :: rest then Field.one else Field.zero
        rw [ih hnd.2 i]
        by_cases hia : a = i
        · subst hia
          simp [stdBasis, hnd.1]
          exact add_zero Field.one
        · have hne : i ≠ a := fun h => hia h.symm
          simp [stdBasis, hia, hne, Field.zero_add]
    have hfsum_BU : ∀ v ∈ B_U, fsum T_all v = Field.zero := by
      intro v hv
      rw [List.mem_append] at hv
      cases hv with
      | inl hvS =>
        rw [List.mem_map] at hvS
        rcases hvS with ⟨i, hi, rfl⟩
        rw [hfsum_std T_all ((List.nodup_finRange k).filter _) i]
        have hiS : inS i = true := (List.mem_filter.mp hi).2
        have hiNotT : i ∉ T_all := by
          intro hmem
          have hiT : inT i = true := (List.mem_filter.mp hmem).2
          simp only [inS, inT] at hiS hiT
          split at hiS <;> split at hiT <;> simp_all
        simp [hiNotT]
      | inr hvT =>
        rw [List.mem_map] at hvT
        rcases hvT with ⟨i, hi, rfl⟩
        have hiT : inT i = true := by
          have := (List.mem_filter.mp hi).2
          simp at this; exact this.1
        have hi_in : i ∈ T_all := List.mem_filter.mpr ⟨List.mem_finRange i, hiT⟩
        have hj₀_in : j₀' ∈ T_all := List.mem_filter.mpr ⟨List.mem_finRange j₀', hj₀'_T⟩
        unfold vsub
        rw [hfsum_add, vneg_eq_smul, hfsum_smul,
            hfsum_std T_all ((List.nodup_finRange k).filter _) i,
            hfsum_std T_all ((List.nodup_finRange k).filter _) j₀']
        simp [hi_in, hj₀_in, neg_mul, Field.one_mul, Field.add_neg]
    have hfsum_U : ∀ v, U.mem v → fsum T_all v = Field.zero := by
      intro v hv
      rw [spanSubspace_mem] at hv
      rcases hv with ⟨l, hl, rfl⟩
      induction l with
      | nil => exact hfsum_zero T_all
      | cons p rest ih =>
        rcases p with ⟨c, w⟩
        simp only [linComb]
        rw [hfsum_add, hfsum_smul, hfsum_BU w (hl (c, w) (by simp)),
            ih (fun q hq => hl q (by simp [hq])), mul_zero, Field.zero_add]
    have hzero_tail : ∀ v, U.mem v → ∀ i : Fin k, k₀ ≤ i.val → v i = Field.zero := by
      intro v hv i hi
      rw [spanSubspace_mem] at hv
      rcases hv with ⟨l, hl, rfl⟩
      induction l with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨c, w⟩
        have hw := hl (c, w) (by simp)
        have hwi : w i = Field.zero := by
          rw [List.mem_append] at hw
          cases hw with
          | inl hwS =>
            rw [List.mem_map] at hwS
            rcases hwS with ⟨j, hj, rfl⟩
            have hjS := (List.mem_filter.mp hj).2
            have hjlt : j.val < k₀ := by
              simp only [inS] at hjS; split at hjS <;> simp_all
            have hij : i ≠ j := fun h => by subst h; omega
            simp [stdBasis, hij]
          | inr hwT =>
            rw [List.mem_map] at hwT
            rcases hwT with ⟨j, hj, rfl⟩
            have hjT := (List.mem_filter.mp hj).2
            have hjlt : j.val < k₀ := by
              simp only [Bool.and_eq_true, inT] at hjT
              have h1 := hjT.1; split at h1 <;> simp_all
            have hij : i ≠ j := fun h => by subst h; omega
            have hij₀ : i ≠ j₀' := fun h => by subst h; simp [j₀'] at hi; omega
            simp [vsub, vadd, vneg, stdBasis, hij, hij₀, neg_zero, Field.zero_add]
        simp [linComb, vadd, vsmul, hwi, mul_zero, Field.zero_add, ih (fun q hq => hl q (by simp [hq]))]
    have hBU_li : LinIndep B_U := by
      let pivots := (List.finRange k).filter inS ++ T_rest
      let vecOf : Fin k → Vec F k := fun i =>
        if inS i then stdBasis i else vsub (stdBasis i) (stdBasis j₀')
      have hBU_eq : B_U = pivots.map vecOf := by
        simp only [B_U, pivots, B_S, B_T, List.map_append]
        congr 1
        · apply List.map_congr_left
          intro i hi
          have hiS : inS i = true := (List.mem_filter.mp hi).2
          simp [vecOf, hiS]
        · apply List.map_congr_left
          intro i hi
          have hiT : inT i = true := by
            have := (List.mem_filter.mp hi).2; simp at this; exact this.1
          have hiNotS : inS i = false := by
            simp only [inS, inT] at hiT ⊢
            split at hiT
            · next h => simp [h] at hiT ⊢; exact hiT
            · simp at hiT
          simp [vecOf, hiNotS]
      have hpiv_nd : pivots.Nodup := by
        rw [List.nodup_append]
        refine ⟨(List.nodup_finRange k).filter _, (List.nodup_finRange k).filter _, ?_⟩
        intro a ha b hb hab
        subst hab
        have haS : inS a = true := (List.mem_filter.mp ha).2
        have haT : inT a = true := by
          have := (List.mem_filter.mp hb).2; simp at this; exact this.1
        simp only [inS, inT] at haS haT
        split at haS <;> split at haT <;> simp_all
      have hpiv_ne : ∀ i ∈ pivots, i ≠ j₀' := by
        intro i hi
        rw [List.mem_append] at hi
        cases hi with
        | inl h =>
          have hiS : inS i = true := (List.mem_filter.mp h).2
          intro heq; subst heq
          simp only [inS, j₀', j₀.isLt, dite_true, hj₀] at hiS
          exact Bool.false_ne_true hiS
        | inr h =>
          have := (List.mem_filter.mp h).2; simp at this; exact this.2
      have hgen : ∀ (l : List (Fin k)), l.Nodup → (∀ i ∈ l, i ≠ j₀') → LinIndep (l.map vecOf) := by
        intro l
        induction l with
        | nil => intro _ _; exact LinIndep.nil
        | cons a rest ih =>
          intro hnd hne
          rw [List.nodup_cons] at hnd
          apply LinIndep.cons
          · intro hsp
            rcases hsp with ⟨cs, hcs, heq⟩
            have hzero : linComb cs a = Field.zero := by
              clear heq
              induction cs with
              | nil => rfl
              | cons p ps ihp =>
                rcases p with ⟨c, w⟩
                have hw := hcs (c, w) (by simp)
                rw [List.mem_map] at hw
                rcases hw with ⟨b, hb, rfl⟩
                have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
                have ha_ne_j₀ : a ≠ j₀' := hne a (by simp)
                have hwa : vecOf b a = Field.zero := by
                  simp only [vecOf]
                  split
                  · simp [stdBasis, hab]
                  · simp [vsub, vadd, vneg, stdBasis, hab, ha_ne_j₀, neg_zero, Field.zero_add]
                simp [linComb, vadd, vsmul, hwa, mul_zero, Field.zero_add]
                exact ihp (fun q hq => hcs q (by simp [hq]))
            have ha_ne_j₀ : a ≠ j₀' := hne a (by simp)
            have hva : vecOf a a = Field.one := by
              simp only [vecOf]
              split
              · simp [stdBasis]
              · simp [vsub, vadd, vneg, stdBasis, ha_ne_j₀, neg_zero]
                exact add_zero Field.one
            rw [heq, hva] at hzero
            exact one_ne_zero hzero
          · exact ih hnd.2 (fun i hi => hne i (by simp [hi]))
      rw [hBU_eq]
      exact hgen pivots hpiv_nd hpiv_ne
    have hBU_len : B_U.length = k - r := by
      have h1 : ((List.finRange k).filter inS).length + T_all.length = k₀ := by
        have hgen : ∀ (l : List (Fin k)),
            (l.filter inS).length + (l.filter inT).length = (l.filter (fun i => decide (i.val < k₀))).length := by
          intro l
          induction l with
          | nil => simp
          | cons a rest ih =>
            by_cases ha : a.val < k₀
            · cases hma : mask[a.val]'(by omega) with
              | true =>
                have hSa : inS a = true := by simp only [inS, ha, dite_true, hma]
                have hTa : inT a = false := by simp only [inT, ha, dite_true, hma, Bool.not_true]
                simp only [List.filter_cons, hSa, hTa, decide_eq_true ha, ite_true, ite_false,
                  Bool.false_eq_true, List.length_cons]
                omega
              | false =>
                have hSa : inS a = false := by simp only [inS, ha, dite_true, hma]
                have hTa : inT a = true := by simp only [inT, ha, dite_true, hma, Bool.not_false]
                simp only [List.filter_cons, hSa, hTa, decide_eq_true ha, ite_true, ite_false,
                  Bool.false_eq_true, List.length_cons]
                omega
            · have hSa : inS a = false := by simp only [inS, ha, dite_false]
              have hTa : inT a = false := by simp only [inT, ha, dite_false]
              simp only [List.filter_cons, hSa, hTa, decide_eq_false ha, ite_false, Bool.false_eq_true]
              exact ih
        have hcount : ((List.finRange k).filter (fun i => decide (i.val < k₀))).length = k₀ := by
          have hk₀le : k₀ ≤ k := by omega
          have hgen2 : ∀ (m : Nat), m ≤ k →
              ((List.finRange k).filter (fun i => decide (i.val < m))).length = m := by
            intro m
            induction m with
            | zero =>
              intro _
              have : (List.finRange k).filter (fun i => decide (i.val < 0)) = [] := by
                apply List.filter_eq_nil_iff.mpr; intro i _; simp
              rw [this]; rfl
            | succ m' ihm =>
              intro hle
              have hsplit : ∀ (l : List (Fin k)), l.Nodup → (⟨m', by omega⟩ : Fin k) ∈ l →
                  (l.filter (fun i => decide (i.val < m' + 1))).length =
                  (l.filter (fun i => decide (i.val < m'))).length + 1 := by
                intro l
                induction l with
                | nil => intro _ h; simp at h
                | cons a rest ih =>
                  intro hnd hmem
                  rw [List.nodup_cons] at hnd
                  rw [List.mem_cons] at hmem
                  cases hmem with
                  | inl heq =>
                    subst heq
                    have hrest_eq : rest.filter (fun i => decide (i.val < m' + 1)) =
                        rest.filter (fun i => decide (i.val < m')) := by
                      apply List.filter_congr
                      intro x hx
                      have hne : x.val ≠ m' := fun h => by
                        have hfin : (⟨m', by omega⟩ : Fin k) = x := Fin.ext h.symm
                        exact hnd.1 (hfin ▸ hx)
                      by_cases hlt : x.val < m' <;> simp [hlt] <;> omega
                    simp [hrest_eq]
                  | inr hrest =>
                    have ih' := ih hnd.2 hrest
                    have hne : a.val ≠ m' := fun h => by
                      have hfin : a = (⟨m', by omega⟩ : Fin k) := Fin.ext h
                      exact hnd.1 (hfin ▸ hrest)
                    by_cases hlt : a.val < m'
                    · have hlt1 : a.val < m' + 1 := by omega
                      simp [hlt, hlt1]; omega
                    · have hlt1 : ¬ (a.val < m' + 1) := by omega
                      simp [hlt, hlt1]; exact ih'
              rw [hsplit (List.finRange k) (List.nodup_finRange k) (List.mem_finRange _), ihm (by omega)]
          exact hgen2 k₀ hk₀le
        rw [← hcount]; exact hgen (List.finRange k)
      have h2 : T_rest.length + 1 = T_all.length := by
        have hsplit : ∀ (l : List (Fin k)), l.Nodup → j₀' ∈ l →
            (l.filter (fun i => inT i && decide (i ≠ j₀'))).length + 1 =
            (l.filter inT).length := by
          intro l
          induction l with
          | nil => intro _ h; simp at h
          | cons a rest ih =>
            intro hnd hmem
            rw [List.nodup_cons] at hnd
            rw [List.mem_cons] at hmem
            cases hmem with
            | inl heq =>
              subst heq
              have hrest_eq : rest.filter (fun i => inT i && decide (i ≠ j₀')) = rest.filter inT := by
                apply List.filter_congr
                intro x hx
                have hne : x ≠ j₀' := fun h => hnd.1 (h ▸ hx)
                simp [hne]
              simp only [List.filter_cons, hj₀'_T, ne_eq, not_true_eq_false, decide_false,
                Bool.and_false, ite_true, ite_false, Bool.false_eq_true, List.length_cons]
              rw [hrest_eq]
            | inr hrest =>
              have ih' := ih hnd.2 hrest
              have hne : a ≠ j₀' := fun h => hnd.1 (h ▸ hrest)
              cases hta : inT a <;> simp [hta, hne] <;> omega
        exact hsplit (List.finRange k) (List.nodup_finRange k) (List.mem_finRange _)
      simp only [B_U, B_S, B_T, List.length_append, List.length_map]
      omega
    have hmem_U : ∀ i : Fin k, U.mem (stdBasis i) ↔ inS i = true := by
      intro i
      constructor
      · intro hiU
        by_cases hlt : i.val < k₀
        · cases hm : mask[i.val]'(by omega) with
          | true => simp only [inS, hlt, dite_true, hm]
          | false =>
            exfalso
            have hiT : inT i = true := by simp only [inT, hlt, dite_true, hm, Bool.not_false]
            have hf := hfsum_U (stdBasis i) hiU
            rw [hfsum_std T_all ((List.nodup_finRange k).filter _) i] at hf
            have hi_in : i ∈ T_all := List.mem_filter.mpr ⟨List.mem_finRange i, hiT⟩
            simp [hi_in] at hf
            exact one_ne_zero hf
        · exfalso
          have h0 := hzero_tail (stdBasis i) hiU i (by omega)
          simp [stdBasis] at h0
          exact one_ne_zero h0
      · intro hiS
        rw [spanSubspace_mem]
        exact inSpan_mem (List.mem_append_left _ (List.mem_map.mpr
          ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hiS⟩, rfl⟩))
    have hchar_U : char M U = x := by
      unfold char
      have hgen : ∀ (l : List (Fin k)),
          (((l.map ptOf).filter (fun P => propBool (ptInSubspace P U))).map multFn).sum =
          (l.map (fun i => if inS i then wFn i else 0)).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a rest ih =>
          by_cases ha : inS a = true
          · have hPa : ptInSubspace (ptOf a) U := (hmem_U a).mpr ha
            simp [ha, propBool_pos hPa, hmult_pt a, ih]
          · have hPa : ¬ ptInSubspace (ptOf a) U := fun h => ha ((hmem_U a).mp h)
            have haF : inS a = false := by cases h : inS a <;> simp_all
            simp [haF, propBool_neg hPa, ih]
      change (((List.finRange k).map ptOf).filter (fun P => propBool (ptInSubspace P U)) |>.map multFn).sum = x
      rw [hgen (List.finRange k)]
      have hsum_zip : ((List.finRange k).map (fun i => if inS i then wFn i else 0)).sum =
          ((mask.zip ws).map (fun p => if p.1 then p.2 else 0)).sum := by
        have hstep : ∀ (m : Nat) (hm : m ≤ k₀),
            ((List.finRange k).map (fun i => if i.val < m then (if inS i then wFn i else 0) else 0)).sum =
            (((mask.take m).zip (ws.take m)).map (fun p => if p.1 then p.2 else 0)).sum := by
          intro m
          induction m with
          | zero =>
            intro _
            have h0 : ∀ (l : List (Fin k)), (l.map (fun _ => (0 : Nat))).sum = 0 := by
              intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
            simpa using h0 (List.finRange k)
          | succ m' ihm =>
            intro hm
            have hmlt : m' < k := by omega
            have hfin_split : ∀ (l : List (Fin k)), l.Nodup → (⟨m', hmlt⟩ : Fin k) ∈ l →
                (l.map (fun i => if i.val < m' + 1 then (if inS i then wFn i else 0) else 0)).sum =
                (l.map (fun i => if i.val < m' then (if inS i then wFn i else 0) else 0)).sum +
                (if inS ⟨m', hmlt⟩ then wFn ⟨m', hmlt⟩ else 0) := by
              intro l
              induction l with
              | nil => intro _ h; simp at h
              | cons a rest ih =>
                intro hnd hmem
                rw [List.nodup_cons] at hnd
                rw [List.mem_cons] at hmem
                cases hmem with
                | inl heq =>
                  subst heq
                  have hrest : rest.map (fun i => if i.val < m' + 1 then (if inS i then wFn i else 0) else 0) =
                      rest.map (fun i => if i.val < m' then (if inS i then wFn i else 0) else 0) := by
                    apply List.map_congr_left
                    intro y hy
                    have hne : y.val ≠ m' := fun h => by
                      have hfin : (⟨m', hmlt⟩ : Fin k) = y := Fin.ext h.symm
                      exact hnd.1 (hfin ▸ hy)
                    by_cases hlt : y.val < m' <;> simp [hlt] <;> omega
                  simp [hrest]; omega
                | inr hrest =>
                  have ih' := ih hnd.2 hrest
                  have hne : a.val ≠ m' := fun h => by
                    have hfin : a = (⟨m', hmlt⟩ : Fin k) := Fin.ext h
                    exact hnd.1 (hfin ▸ hrest)
                  by_cases hlt : a.val < m'
                  · have hlt1 : a.val < m' + 1 := by omega
                    simp [hlt, hlt1]; omega
                  · have hlt1 : ¬ (a.val < m' + 1) := by omega
                    simp [hlt, hlt1]; exact ih'
            rw [hfin_split (List.finRange k) (List.nodup_finRange k) (List.mem_finRange _), ihm (by omega)]
            rw [List.take_succ_eq_append_getElem (by omega : m' < mask.length),
                List.take_succ_eq_append_getElem (by omega : m' < ws.length)]
            have hzip_app : (mask.take m' ++ [mask[m']]).zip (ws.take m' ++ [ws[m']]) =
                (mask.take m').zip (ws.take m') ++ [(mask[m'], ws[m'])] := by
              rw [List.zip_append (by simp [hmlen, hwslen])]
              rfl
            rw [hzip_app, List.map_append, List.sum_append]
            simp only [List.map_singleton, List.sum_singleton]
            have hm'k₀ : m' < k₀ := by omega
            have h_inS_eq : inS ⟨m', hmlt⟩ = mask[m'] := by
              simp only [inS, hm'k₀, dite_true]
            have h_wFn_eq : wFn ⟨m', hmlt⟩ = ws[m'] := by
              simp only [wFn, allWeights]
              rw [List.getElem_append_left (by omega)]
            rw [h_inS_eq, h_wFn_eq]
        have hfull := hstep k₀ (Nat.le_refl k₀)
        have htake1 : mask.take k₀ = mask := List.take_of_length_le (by omega)
        have htake2 : ws.take k₀ = ws := List.take_of_length_le (by omega)
        rw [htake1, htake2] at hfull
        have hcongr : (List.finRange k).map (fun i => if inS i then wFn i else 0) =
            (List.finRange k).map (fun i => if i.val < k₀ then (if inS i then wFn i else 0) else 0) := by
          apply List.map_congr_left
          intro i _
          by_cases h : i.val < k₀
          · simp [h]
          · simp [h, inS]
        rw [hcongr, hfull]
      rw [hsum_zip, hmsum]
    exact ⟨U, ⟨B_U, hBU_len, hBU_li, fun _ => by simp [U]⟩, hchar_U⟩

/-- **Full Characterization (Conjecture 1 / Problem 5.1 of Li–Li–Luo, arXiv:2610.42006v1)**:
    For any field `F` and integers `1 ≤ r ≤ k ≤ n`, an `r`-FCS projective `[n, k]` system over `F`
    exists if and only if `n - r + 1 < 2 ^ (k - r + 1)`. -/
theorem conjecture1_full_characterization {n r : Nat}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n) :
    (∃ M : WeightedProjSystem F k, IsRFCS M n r) ↔ n - r + 1 < 2 ^ (k - r + 1) :=
  ⟨fun ⟨M, hM⟩ => rfcs_necessity hr1 hrk hkn M hM, rfcs_sufficiency hr1 hrk hkn⟩

end VecSpace

end RFCS

#print axioms RFCS.boosted_covering_bound
#print axioms RFCS.boosted_covering_sharp
#print axioms RFCS.rfcs_necessity
#print axioms RFCS.rfcs_sufficiency
#print axioms RFCS.conjecture1_full_characterization
