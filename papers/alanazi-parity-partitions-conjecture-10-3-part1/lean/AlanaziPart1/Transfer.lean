/-
  AlanaziPart1/Transfer.lean
  Two core combinatorial injections for Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934v1):
    1. Theorem A (Theorem 1.7 + Remark 10.4):
       For all m >= 1, q_{eu}^{od,(A)}(2m) >= q_{od}^{eu,(A)}(2m) + p(m),
       via the staircase transfer map `psiTransfer` and doubling `doubleParts`.
    2. Theorem B (Diagonal-Shift Injection):
       For all m >= 1, q_{od}^{eu,(A)}(2m) <= sum_{t=1}^{m} (if 2t(t-1) <= m then p_{>=2}(m - 2t(t-1)) else 0),
       via the explicit diagonal-shift injection `phiShift` per odd-pair count `t`.
-/

import AlanaziPart1.Basic

namespace AlanaziPart1

/-! ### Structural lemmas on `isWeaklyDec`, `isStrictlyDec`, `allGe`, `evenParts`, `oddParts` -/

theorem allGe_iff {lo : Nat} {l : List Nat} :
    allGe lo l = true ↔ ∀ x ∈ l, lo ≤ x := by
  induction l with
  | nil => simp [allGe]
  | cons a as ih =>
    simp only [allGe, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, ih]
    constructor
    · rintro ⟨ha, has⟩ x (rfl | hx); exact ha; exact has x hx
    · intro h; exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

theorem allGe_append {lo : Nat} {l₁ l₂ : List Nat} :
    allGe lo (l₁ ++ l₂) = true ↔ allGe lo l₁ = true ∧ allGe lo l₂ = true := by
  simp only [allGe_iff, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h₁, h₂⟩ x (hx | hx); exact h₁ x hx; exact h₂ x hx

theorem isWeaklyDecLe_mem {ub : Nat} {l : List Nat} :
    isWeaklyDecLe ub l = true → ∀ x ∈ l, x ≤ ub := by
  induction l generalizing ub with
  | nil => intro _ _ hx; cases hx
  | cons a as ih =>
    simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    rintro ⟨ha, has⟩ x (rfl | hx)
    · exact ha
    · exact Nat.le_trans (ih has x hx) ha

theorem isStrictlyDecLt_mem {ub : Nat} {l : List Nat} :
    isStrictlyDecLt ub l = true → ∀ x ∈ l, x < ub := by
  induction l generalizing ub with
  | nil => intro _ _ hx; cases hx
  | cons a as ih =>
    simp only [isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    rintro ⟨ha, has⟩ x (rfl | hx)
    · exact ha
    · exact Nat.lt_trans (ih has x hx) ha

theorem isWeaklyDecLe_of_isWeaklyDec {l : List Nat} {ub : Nat}
    (hdec : isWeaklyDec l = true) (hmem : ∀ x ∈ l, x ≤ ub) :
    isWeaklyDecLe ub l = true := by
  cases l with
  | nil => rfl
  | cons a as =>
    simp only [isWeaklyDec] at hdec
    simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hmem a List.mem_cons_self, hdec⟩

theorem isWeaklyDec_of_isWeaklyDecLe {l : List Nat} {ub : Nat}
    (h : isWeaklyDecLe ub l = true) : isWeaklyDec l = true := by
  cases l with
  | nil => rfl
  | cons a as =>
    simp only [isWeaklyDecLe, Bool.and_eq_true] at h
    exact h.2

theorem isWeaklyDecLe_append {l₁ l₂ : List Nat} {ub : Nat}
    (h₁ : isWeaklyDecLe ub l₁ = true) (h₂ : isWeaklyDec l₂ = true)
    (hsep : ∀ x ∈ l₁, ∀ y ∈ l₂, y ≤ x)
    (hub₂ : ∀ y ∈ l₂, y ≤ ub) :
    isWeaklyDecLe ub (l₁ ++ l₂) = true := by
  induction l₁ generalizing ub with
  | nil =>
    simp only [List.nil_append]
    exact isWeaklyDecLe_of_isWeaklyDec h₂ hub₂
  | cons a as ih =>
    simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at h₁
    simp only [List.cons_append, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h₁.1, ih h₁.2 ?_ ?_⟩
    · intro x hx y hy; exact hsep x (List.mem_cons_of_mem a hx) y hy
    · intro y hy; exact hsep a List.mem_cons_self y hy

theorem isWeaklyDec_append {l₁ l₂ : List Nat}
    (h₁ : isWeaklyDec l₁ = true) (h₂ : isWeaklyDec l₂ = true)
    (hsep : ∀ x ∈ l₁, ∀ y ∈ l₂, y ≤ x) :
    isWeaklyDec (l₁ ++ l₂) = true := by
  cases l₁ with
  | nil => simpa using h₂
  | cons a as =>
    simp only [isWeaklyDec] at h₁
    simp only [List.cons_append, isWeaklyDec]
    exact isWeaklyDecLe_append h₁ h₂
      (fun x hx y hy => hsep x (List.mem_cons_of_mem a hx) y hy)
      (fun y hy => hsep a List.mem_cons_self y hy)

theorem isStrictlyDecLt_of_isStrictlyDec {l : List Nat} {ub : Nat}
    (hdec : isStrictlyDec l = true) (hmem : ∀ x ∈ l, x < ub) :
    isStrictlyDecLt ub l = true := by
  cases l with
  | nil => rfl
  | cons a as =>
    simp only [isStrictlyDec] at hdec
    simp only [isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hmem a List.mem_cons_self, hdec⟩

theorem isStrictlyDecLt_append {l₁ l₂ : List Nat} {ub : Nat}
    (h₁ : isStrictlyDecLt ub l₁ = true) (h₂ : isStrictlyDec l₂ = true)
    (hsep : ∀ x ∈ l₁, ∀ y ∈ l₂, y < x)
    (hub₂ : ∀ y ∈ l₂, y < ub) :
    isStrictlyDecLt ub (l₁ ++ l₂) = true := by
  induction l₁ generalizing ub with
  | nil =>
    simp only [List.nil_append]
    exact isStrictlyDecLt_of_isStrictlyDec h₂ hub₂
  | cons a as ih =>
    simp only [isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq] at h₁
    simp only [List.cons_append, isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨h₁.1, ih h₁.2 ?_ ?_⟩
    · intro x hx y hy; exact hsep x (List.mem_cons_of_mem a hx) y hy
    · intro y hy; exact hsep a List.mem_cons_self y hy

theorem isStrictlyDec_append {l₁ l₂ : List Nat}
    (h₁ : isStrictlyDec l₁ = true) (h₂ : isStrictlyDec l₂ = true)
    (hsep : ∀ x ∈ l₁, ∀ y ∈ l₂, y < x) :
    isStrictlyDec (l₁ ++ l₂) = true := by
  cases l₁ with
  | nil => simpa using h₂
  | cons a as =>
    simp only [isStrictlyDec] at h₁
    simp only [List.cons_append, isStrictlyDec]
    exact isStrictlyDecLt_append h₁ h₂
      (fun x hx y hy => hsep x (List.mem_cons_of_mem a hx) y hy)
      (fun y hy => hsep a List.mem_cons_self y hy)

theorem isWeaklyDecLe_of_isStrictlyDecLt {ub : Nat} {l : List Nat} :
    isStrictlyDecLt ub l = true → isWeaklyDecLe ub l = true := by
  induction l generalizing ub with
  | nil => intro _; rfl
  | cons a as ih =>
    simp only [isStrictlyDecLt, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
    intro ⟨ha, has⟩
    exact ⟨Nat.le_of_lt ha, ih has⟩

theorem isWeaklyDec_of_isStrictlyDec {l : List Nat} :
    isStrictlyDec l = true → isWeaklyDec l = true := by
  cases l with
  | nil => intro _; rfl
  | cons a as => exact isWeaklyDecLe_of_isStrictlyDecLt

theorem isWeaklyDecLe_filter {p : Nat → Bool} {ub : Nat} {l : List Nat} :
    isWeaklyDecLe ub l = true → isWeaklyDecLe ub (l.filter p) = true := by
  induction l generalizing ub with
  | nil => intro _; rfl
  | cons a as ih =>
    simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq, List.filter_cons]
    intro ⟨ha, has⟩
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (isWeaklyDecLe_mono ha has)
    · simp only [↓reduceIte, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ha, ih has⟩

theorem isWeaklyDec_filter {p : Nat → Bool} {l : List Nat} :
    isWeaklyDec l = true → isWeaklyDec (l.filter p) = true := by
  cases l with
  | nil => intro _; rfl
  | cons a as =>
    simp only [isWeaklyDec, List.filter_cons]
    intro h
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact isWeaklyDec_of_isWeaklyDecLe (isWeaklyDecLe_filter h)
    · simp only [↓reduceIte]
      exact isWeaklyDecLe_filter h

theorem isWeaklyDecLe_take {ub : Nat} {l : List Nat} {k : Nat} :
    isWeaklyDecLe ub l = true → isWeaklyDecLe ub (l.take k) = true := by
  induction l generalizing ub k with
  | nil => intro _; simp [isWeaklyDecLe]
  | cons a as ih =>
    cases k with
    | zero => intro _; simp [isWeaklyDecLe]
    | succ k' =>
      simp only [List.take_succ_cons, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨ha, has⟩
      exact ⟨ha, ih has⟩

theorem isWeaklyDec_take {l : List Nat} {k : Nat} (h : isWeaklyDec l = true) :
    isWeaklyDec (l.take k) = true := by
  cases l with
  | nil => simp [isWeaklyDec]
  | cons a as =>
    cases k with
    | zero => simp [isWeaklyDec]
    | succ k' => exact isWeaklyDecLe_take h

theorem isWeaklyDecLe_drop {ub : Nat} {l : List Nat} {k : Nat} :
    isWeaklyDecLe ub l = true → isWeaklyDecLe ub (l.drop k) = true := by
  induction l generalizing ub k with
  | nil => intro _; simp [isWeaklyDecLe]
  | cons a as ih =>
    cases k with
    | zero => intro h; simpa using h
    | succ k' =>
      simp only [List.drop_succ_cons, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨ha, has⟩
      exact ih (isWeaklyDecLe_mono ha has)

theorem isWeaklyDec_drop {l : List Nat} {k : Nat} (h : isWeaklyDec l = true) :
    isWeaklyDec (l.drop k) = true := by
  cases l with
  | nil => simp [isWeaklyDec]
  | cons a as =>
    cases k with
    | zero => simpa using h
    | succ k' =>
      simp only [List.drop_succ_cons]
      exact isWeaklyDec_of_isWeaklyDecLe (isWeaklyDecLe_drop h)

theorem isStrictlyDecLt_take {ub : Nat} {l : List Nat} {k : Nat} :
    isStrictlyDecLt ub l = true → isStrictlyDecLt ub (l.take k) = true := by
  induction l generalizing ub k with
  | nil => intro _; simp [isStrictlyDecLt]
  | cons a as ih =>
    cases k with
    | zero => intro _; simp [isStrictlyDecLt]
    | succ k' =>
      simp only [List.take_succ_cons, isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨ha, has⟩
      exact ⟨ha, ih has⟩

theorem isStrictlyDec_take {l : List Nat} {k : Nat} (h : isStrictlyDec l = true) :
    isStrictlyDec (l.take k) = true := by
  cases l with
  | nil => simp [isStrictlyDec]
  | cons a as =>
    cases k with
    | zero => simp [isStrictlyDec]
    | succ k' => exact isStrictlyDecLt_take h

theorem isStrictlyDecLt_drop {ub : Nat} {l : List Nat} {k : Nat} :
    isStrictlyDecLt ub l = true → isStrictlyDecLt ub (l.drop k) = true := by
  induction l generalizing ub k with
  | nil => intro _; simp [isStrictlyDecLt]
  | cons a as ih =>
    cases k with
    | zero => intro h; simpa using h
    | succ k' =>
      simp only [List.drop_succ_cons, isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨ha, has⟩
      have hmono : ∀ {u₁ u₂ : Nat} {xs : List Nat}, u₁ ≤ u₂ →
          isStrictlyDecLt u₁ xs = true → isStrictlyDecLt u₂ xs = true := by
        intro u₁ u₂ xs hu hxs
        cases xs with
        | nil => rfl
        | cons y ys =>
          simp only [isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq] at hxs ⊢
          exact ⟨Nat.lt_of_lt_of_le hxs.1 hu, hxs.2⟩
      exact ih (hmono (Nat.le_of_lt ha) has)

theorem isStrictlyDec_drop {l : List Nat} {k : Nat} (h : isStrictlyDec l = true) :
    isStrictlyDec (l.drop k) = true := by
  cases l with
  | nil => simp [isStrictlyDec]
  | cons a as =>
    cases k with
    | zero => simpa using h
    | succ k' =>
      simp only [List.drop_succ_cons]
      have hd := isStrictlyDecLt_drop (k := k') h
      cases hdrop : as.drop k' with
      | nil => rfl
      | cons y ys =>
        rw [hdrop] at hd
        simp only [isStrictlyDecLt, Bool.and_eq_true] at hd
        exact hd.2

theorem evenParts_append (l₁ l₂ : List Nat) :
    evenParts (l₁ ++ l₂) = evenParts l₁ ++ evenParts l₂ := by
  simp [evenParts, List.filter_append]

theorem oddParts_append (l₁ l₂ : List Nat) :
    oddParts (l₁ ++ l₂) = oddParts l₁ ++ oddParts l₂ := by
  simp [oddParts, List.filter_append]

theorem evenParts_eq_self {l : List Nat} (h : ∀ x ∈ l, x % 2 = 0) : evenParts l = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : a % 2 = 0 := h a List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    unfold evenParts at ih' ⊢
    simp [ha, ih']

theorem evenParts_eq_nil {l : List Nat} (h : ∀ x ∈ l, x % 2 = 1) : evenParts l = [] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : a % 2 = 1 := h a List.mem_cons_self
    have hne : ¬ (a % 2 = 0) := by omega
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    unfold evenParts at ih' ⊢
    simp [hne, ih']

theorem oddParts_eq_self {l : List Nat} (h : ∀ x ∈ l, x % 2 = 1) : oddParts l = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : a % 2 = 1 := h a List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    unfold oddParts at ih' ⊢
    simp [ha, ih']

theorem oddParts_eq_nil {l : List Nat} (h : ∀ x ∈ l, x % 2 = 0) : oddParts l = [] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : a % 2 = 0 := h a List.mem_cons_self
    have hne : ¬ (a % 2 = 1) := by omega
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    unfold oddParts at ih' ⊢
    simp [hne, ih']

theorem mem_evenParts {x : Nat} {l : List Nat} : x ∈ evenParts l ↔ x ∈ l ∧ x % 2 = 0 := by
  simp [evenParts]

theorem mem_oddParts {x : Nat} {l : List Nat} : x ∈ oddParts l ↔ x ∈ l ∧ x % 2 = 1 := by
  simp [oddParts]

theorem listSum_even_add_odd (l : List Nat) :
    listSum (evenParts l) + listSum (oddParts l) = listSum l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases h : a % 2 = 0
    · have h1 : ¬ (a % 2 = 1) := by omega
      have hev : evenParts (a :: as) = a :: evenParts as := by simp [evenParts, h]
      have hod : oddParts (a :: as) = oddParts as := by simp [oddParts, h1]
      rw [hev, hod, listSum_cons, listSum_cons]
      omega
    · have h1 : a % 2 = 1 := by omega
      have hev : evenParts (a :: as) = evenParts as := by simp [evenParts, h]
      have hod : oddParts (a :: as) = a :: oddParts as := by simp [oddParts, h1]
      rw [hev, hod, listSum_cons, listSum_cons]
      omega

theorem getLast_le_of_isWeaklyDec {l : List Nat} {x m : Nat}
    (hdec : isWeaklyDec l = true) (hlast : l.getLast? = some m) (hx : x ∈ l) : m ≤ x := by
  induction l generalizing x with
  | nil => cases hx
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      simp only [List.mem_singleton] at hx
      subst hlast; subst hx; exact Nat.le_refl _
    | cons b bs =>
      have hlast' : (b :: bs).getLast? = some m := by simpa using hlast
      simp only [isWeaklyDec, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at hdec
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hmb : m ≤ b := ih hdec.2 hlast' List.mem_cons_self
        exact Nat.le_trans hmb hdec.1
      · exact ih hdec.2 hlast' hx'

theorem le_head_of_isWeaklyDec {l : List Nat} {x M : Nat}
    (hdec : isWeaklyDec l = true) (hhead : l.head? = some M) (hx : x ∈ l) : x ≤ M := by
  cases l with
  | nil => cases hx
  | cons a as =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_refl _
    · exact isWeaklyDecLe_mem hdec x hx'

theorem eq_evenParts_append_oddParts {l : List Nat}
    (hdec : isWeaklyDec l = true)
    (hsep : ∀ e ∈ evenParts l, ∀ o ∈ oddParts l, o < e) :
    l = evenParts l ++ oddParts l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hdec_as : isWeaklyDec as = true := isWeaklyDec_of_isWeaklyDecLe hdec
    have hsep_as : ∀ e ∈ evenParts as, ∀ o ∈ oddParts as, o < e := by
      intro e he o ho
      rw [mem_evenParts] at he; rw [mem_oddParts] at ho
      exact hsep e (mem_evenParts.mpr ⟨List.mem_cons_of_mem a he.1, he.2⟩)
                 o (mem_oddParts.mpr ⟨List.mem_cons_of_mem a ho.1, ho.2⟩)
    by_cases ha : a % 2 = 0
    · have ha1 : ¬ (a % 2 = 1) := by omega
      have hev : evenParts (a :: as) = a :: evenParts as := by simp [evenParts, ha]
      have hod : oddParts (a :: as) = oddParts as := by simp [oddParts, ha1]
      rw [hev, hod, List.cons_append]
      exact congrArg (a :: ·) (ih hdec_as hsep_as)
    · have ha1 : a % 2 = 1 := by omega
      have hall_odd_as : ∀ x ∈ as, x % 2 = 1 := by
        intro x hx
        by_cases hx0 : x % 2 = 0
        · have hxa : x ≤ a := isWeaklyDecLe_mem hdec x hx
          have hlt : a < x := hsep x (mem_evenParts.mpr ⟨List.mem_cons_of_mem a hx, hx0⟩)
                                   a (mem_oddParts.mpr ⟨List.mem_cons_self, ha1⟩)
          omega
        · omega
      have hev_as : evenParts as = [] := evenParts_eq_nil hall_odd_as
      have hod_as : oddParts as = as := oddParts_eq_self hall_odd_as
      have hev : evenParts (a :: as) = evenParts as := by simp [evenParts, ha]
      have hod : oddParts (a :: as) = a :: oddParts as := by simp [oddParts, ha1]
      rw [hev, hod, hev_as, hod_as]; rfl

/-! ### Part 1: Halving/Doubling injection `doubleParts : enumPartitions m → enumQEuOdA (2 * m)` -/

def doubleParts (l : List Nat) : List Nat := l.map (fun x => 2 * x)

theorem listSum_doubleParts (l : List Nat) : listSum (doubleParts l) = 2 * listSum l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    unfold doubleParts at ih ⊢
    simp only [List.map_cons, listSum_cons, ih]
    omega

theorem isWeaklyDecLe_doubleParts {ub : Nat} {l : List Nat}
    (h : isWeaklyDecLe ub l = true) : isWeaklyDecLe (2 * ub) (doubleParts l) = true := by
  induction l generalizing ub with
  | nil => rfl
  | cons a as ih =>
    simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [doubleParts, List.map_cons, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, ih h.2⟩

theorem isWeaklyDec_doubleParts {l : List Nat} (h : isWeaklyDec l = true) :
    isWeaklyDec (doubleParts l) = true := by
  cases l with
  | nil => rfl
  | cons a as => exact isWeaklyDecLe_doubleParts h

theorem doubleParts_mem_enumQEuOdA {m : Nat} {l : List Nat} (hl : l ∈ enumPartitions m) :
    doubleParts l ∈ enumQEuOdA (2 * m) := by
  rw [mem_enumPartitions] at hl
  simp only [isPartition, Bool.and_eq_true, decide_eq_true_eq] at hl
  rw [mem_enumQEuOdA]
  have hall_ev : ∀ x ∈ doubleParts l, x % 2 = 0 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; omega
  have hod_nil : oddParts (doubleParts l) = [] := oddParts_eq_nil hall_ev
  simp only [isQEuOdA, hod_nil, isStrictlyDec, List.getLast?_nil, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨isWeaklyDec_doubleParts hl.1.1, ?_⟩, ?_⟩, trivial⟩, trivial⟩
  · rw [allGe_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy1 : 1 ≤ y := allGe_iff.mp hl.1.2 y hy
    omega
  · rw [listSum_doubleParts, hl.2]

theorem doubleParts_inj {l₁ l₂ : List Nat} (h : doubleParts l₁ = doubleParts l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases l₂ with
    | nil => cases h
    | cons b bs =>
      simp only [doubleParts, List.map_cons, List.cons.injEq] at h
      have hab : a = b := by omega
      have hbs : as = bs := ih h.2
      rw [hab, hbs]

/-! ### Part 2: Staircase transfer injection `psiTransfer : enumQOdEuA (2 * m) → enumQEuOdA (2 * m)` -/

/-- The staircase `[2r - 1, 2r - 3, ..., 1]` of length `r`. -/
def staircase : Nat → List Nat
  | 0 => []
  | r + 1 => (2 * r + 1) :: staircase r

theorem length_staircase (r : Nat) : (staircase r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [staircase, ih]

theorem mem_staircase_odd {r x : Nat} (hx : x ∈ staircase r) : x % 2 = 1 := by
  induction r with
  | zero => cases hx
  | succ r ih =>
    simp only [staircase, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · omega
    · exact ih hx'

theorem listSum_zipWith_add (u s : List Nat) (h : u.length = s.length) :
    listSum (List.zipWith (· + ·) u s) = listSum u + listSum s := by
  induction u generalizing s with
  | nil => cases s with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases s with
    | nil => cases h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, listSum_cons, ih bs h]
      omega

theorem listSum_zipWith_sub (u s : List Nat) (h : u.length = s.length)
    (hle : ∀ i, (hi : i < u.length) → s[i]'(h ▸ hi) ≤ u[i]'hi) :
    listSum (List.zipWith (· - ·) u s) + listSum s = listSum u := by
  induction u generalizing s with
  | nil => cases s with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases s with
    | nil => cases h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have h0 : b ≤ a := hle 0 (by simp)
      have hrest : ∀ i, (hi : i < as.length) → bs[i]'(h ▸ hi) ≤ as[i]'hi := by
        intro i hi
        exact hle (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.zipWith_cons_cons, listSum_cons]
      have hsub := ih bs h hrest
      omega

theorem zipWith_sub_add (u s : List Nat) (h : u.length = s.length) :
    List.zipWith (· - ·) (List.zipWith (· + ·) u s) s = u := by
  induction u generalizing s with
  | nil => cases s with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases s with
    | nil => cases h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [List.zipWith_cons_cons, ih bs h]

theorem zipWith_add_sub (u s : List Nat) (h : u.length = s.length)
    (hle : ∀ i, (hi : i < u.length) → s[i]'(h ▸ hi) ≤ u[i]'hi) :
    List.zipWith (· + ·) (List.zipWith (· - ·) u s) s = u := by
  induction u generalizing s with
  | nil => cases s with | nil => rfl | cons _ _ => cases h
  | cons a as ih =>
    cases s with
    | nil => cases h
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have h0 : b ≤ a := hle 0 (by simp)
      have hrest : ∀ i, (hi : i < as.length) → bs[i]'(h ▸ hi) ≤ as[i]'hi := by
        intro i hi; exact hle (i + 1) (Nat.succ_lt_succ hi)
      simp only [List.zipWith_cons_cons, List.cons.injEq]
      exact ⟨by omega, ih bs h hrest⟩

/-- Strictly decreasing odd list of length `r` with all entries `>= 3` satisfies `x_i >= st[i] + 2`. -/
theorem odd_strictlyDec_ge_staircase :
    ∀ (r : Nat) (v : List Nat), (hv : v.length = r) → isStrictlyDec v = true →
      (∀ x ∈ v, x % 2 = 1 ∧ 3 ≤ x) →
      ∀ i (hi : i < v.length), (staircase r)[i]'(by rw [length_staircase, ← hv]; exact hi) + 2 ≤ v[i]'hi := by
  intro r
  induction r with
  | zero => intro v hv _ _ i hi; omega
  | succ r ih =>
    intro v hv hdec hodd i hi
    cases v with
    | nil => cases hv
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hv
      cases r with
      | zero =>
        cases as with
        | nil =>
          cases i with
          | zero =>
            have ha := (hodd a List.mem_cons_self).2
            simp [staircase]; omega
          | succ _ => simp at hi
        | cons _ _ => cases hv
      | succ r' =>
        have hdec_as : isStrictlyDec as = true := by
          cases as with
          | nil => cases hv
          | cons b bs =>
            simp only [isStrictlyDec, isStrictlyDecLt, Bool.and_eq_true] at hdec
            exact hdec.2
        have hodd_as : ∀ x ∈ as, x % 2 = 1 ∧ 3 ≤ x := fun x hx => hodd x (List.mem_cons_of_mem a hx)
        cases i with
        | zero =>
          have h0 := ih as hv hdec_as hodd_as 0 (by omega)
          cases as with
          | nil => cases hv
          | cons b bs =>
            simp only [isStrictlyDec, isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq] at hdec
            have ha1 := (hodd a List.mem_cons_self).1
            have hb1 := (hodd b (List.mem_cons_of_mem a List.mem_cons_self)).1
            simp only [staircase, List.getElem_cons_zero] at h0 ⊢
            omega
        | succ i' =>
          exact ih as hv hdec_as hodd_as i' (Nat.lt_of_succ_lt_succ hi)

theorem zipWith_add_staircase_strictlyDec :
    ∀ (r : Nat) (u : List Nat), u.length = r → isWeaklyDec u = true →
      isStrictlyDec (List.zipWith (· + ·) u (staircase r)) = true := by
  intro r
  induction r with
  | zero => intro u hu _; cases u with | nil => rfl | cons _ _ => cases hu
  | succ r ih =>
    intro u hu hdec
    cases u with
    | nil => cases hu
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hu
      cases r with
      | zero =>
        cases as with
        | nil => simp [staircase, isStrictlyDec, isStrictlyDecLt]
        | cons _ _ => cases hu
      | succ r' =>
        cases as with
        | nil => cases hu
        | cons b bs =>
          simp only [isWeaklyDec, isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq] at hdec
          have ih' := ih (b :: bs) hu hdec.2
          simp only [staircase, List.zipWith_cons_cons, isStrictlyDec, isStrictlyDecLt,
            Bool.and_eq_true, decide_eq_true_eq] at ih' ⊢
          exact ⟨by omega, ih'⟩

theorem zipWith_sub_staircase_weaklyDec :
    ∀ (r : Nat) (v : List Nat), v.length = r → isStrictlyDec v = true →
      (∀ x ∈ v, x % 2 = 1 ∧ 3 ≤ x) →
      isWeaklyDec (List.zipWith (· - ·) v (staircase r)) = true := by
  intro r
  induction r with
  | zero => intro v hv _ _; cases v with | nil => rfl | cons _ _ => cases hv
  | succ r ih =>
    intro v hv hdec hodd
    cases v with
    | nil => cases hv
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hv
      cases r with
      | zero =>
        cases as with
        | nil => simp [staircase, isWeaklyDec, isWeaklyDecLe]
        | cons _ _ => cases hv
      | succ r' =>
        cases as with
        | nil => cases hv
        | cons b bs =>
          simp only [isStrictlyDec, isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq] at hdec
          have hodd_as : ∀ x ∈ (b :: bs), x % 2 = 1 ∧ 3 ≤ x :=
            fun x hx => hodd x (List.mem_cons_of_mem a hx)
          have ih' := ih (b :: bs) hv hdec.2 hodd_as
          have ha1 := (hodd a List.mem_cons_self).1
          have hb1 := (hodd b (List.mem_cons_of_mem a List.mem_cons_self)).1
          have hge := odd_strictlyDec_ge_staircase (r' + 1) (b :: bs) hv hdec.2 hodd_as 0 (by simp)
          simp only [staircase, List.getElem_cons_zero] at hge
          simp only [staircase, List.zipWith_cons_cons, isWeaklyDec, isWeaklyDecLe,
            Bool.and_eq_true, decide_eq_true_eq] at ih' ⊢
          exact ⟨by omega, ih'⟩

/-- The staircase transfer map `psiTransfer : Q_{od}^{eu,(A)}(n) → Q_{eu}^{od,(A)}(n)`. -/
def psiTransfer (l : List Nat) : List Nat :=
  let ev := evenParts l
  let od := oddParts l
  let r := Nat.min ev.length od.length
  if r = 0 then od
  else
    let st := staircase r
    let newOdd := List.zipWith (· + ·) (ev.take r) st ++ od.take (od.length - r)
    let newEven := ev.drop r ++ List.zipWith (· - ·) (od.drop (od.length - r)) st
    newOdd ++ newEven

/-- Explicit inverse of `psiTransfer` on its image. -/
def psiInverse (l : List Nat) : List Nat :=
  let ev := evenParts l
  let od := oddParts l
  let r := Nat.min ev.length od.length
  if r = 0 then od
  else
    let st := staircase r
    let origEven := List.zipWith (· - ·) (od.take r) st ++ ev.take (ev.length - r)
    let origOdd := od.drop r ++ List.zipWith (· + ·) (ev.drop (ev.length - r)) st
    origEven ++ origOdd

theorem mem_zipWith_iff {α β γ : Type} {f : α → β → γ} {u : List α} {v : List β} {z : γ} :
    z ∈ List.zipWith f u v ↔ ∃ i, ∃ (hu : i < u.length) (hv : i < v.length), f (u[i]'hu) (v[i]'hv) = z := by
  induction u generalizing v with
  | nil => simp
  | cons a as ih =>
    cases v with
    | nil => simp
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hu, hv, rfl⟩)
        · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl⟩
        · exact ⟨i + 1, Nat.succ_lt_succ hu, Nat.succ_lt_succ hv, rfl⟩
      · rintro ⟨i, hu, hv, h⟩
        cases i with
        | zero => exact Or.inl h.symm
        | succ i' => exact Or.inr ⟨i', Nat.lt_of_succ_lt_succ hu, Nat.lt_of_succ_lt_succ hv, h⟩

theorem psiTransfer_mem_and_inv {n : Nat} {l : List Nat} (hl : l ∈ enumQOdEuA n) :
    psiTransfer l ∈ enumQEuOdA n ∧
    oddParts (psiTransfer l) ≠ [] ∧
    psiInverse (psiTransfer l) = l := by
  rw [mem_enumQOdEuA] at hl
  simp only [isQOdEuA, Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨hdec, hge2⟩, hsum⟩, hod_dec⟩, hod_ne⟩, hsep_opt⟩
  let ev := evenParts l
  let od := oddParts l
  have hev_dec : isWeaklyDec ev = true := isWeaklyDec_filter hdec
  have hev_ge2 : ∀ x ∈ ev, 2 ≤ x := fun x hx => allGe_iff.mp hge2 x (mem_evenParts.mp hx).1
  have hev_even : ∀ x ∈ ev, x % 2 = 0 := fun x hx => (mem_evenParts.mp hx).2
  have hod_ge3 : ∀ x ∈ od, x % 2 = 1 ∧ 3 ≤ x := by
    intro x hx
    have ⟨hxl, hx1⟩ := mem_oddParts.mp hx
    have hx2 : 2 ≤ x := allGe_iff.mp hge2 x hxl
    exact ⟨hx1, by omega⟩
  have hsep : ∀ e ∈ ev, ∀ o ∈ od, o < e := by
    intro e he o ho
    cases hev_last : ev.getLast? with
    | none =>
      have : ev = [] := List.getLast?_eq_none_iff.mp hev_last
      rw [this] at he; cases he
    | some eMin =>
      cases hod_head : od.head? with
      | none =>
        have : od = [] := List.head?_eq_none_iff.mp hod_head
        rw [this] at ho; cases ho
      | some oMax =>
        have hsep' := hsep_opt
        change (match ev.getLast?, od.head? with
                | some eMin, some oMax => decide (oMax < eMin)
                | _, _ => true) = true at hsep'
        rw [hev_last, hod_head] at hsep'
        simp only [decide_eq_true_eq] at hsep'
        have h1 : eMin ≤ e := getLast_le_of_isWeaklyDec hev_dec hev_last he
        have h2 : o ≤ oMax := le_head_of_isWeaklyDec (isWeaklyDec_of_isStrictlyDec hod_dec) hod_head ho
        omega
  have hl_eq : l = ev ++ od := eq_evenParts_append_oddParts hdec hsep
  let r := Nat.min ev.length od.length
  by_cases hr0 : r = 0
  · have hod_len_pos : 0 < od.length := by
      cases h : od with | nil => change (!od.isEmpty) = true at hod_ne; rw [h] at hod_ne; simp at hod_ne | cons _ _ => simp
    have hev_nil : ev = [] := by
      have hrmin : (if ev.length ≤ od.length then ev.length else od.length) = 0 := by
        rw [← Nat.min_def]; exact hr0
      by_cases hle : ev.length ≤ od.length
      · simp only [hle, ↓reduceIte] at hrmin; exact List.eq_nil_of_length_eq_zero hrmin
      · simp only [hle, ↓reduceIte] at hrmin; omega
    have hl_od : l = od := by rw [hl_eq, hev_nil]; rfl
    have hpsi : psiTransfer l = od := by
      unfold psiTransfer; simp only [ev, od, r] at hr0 ⊢; simp [hr0]
    have h1 : evenParts od = [] := evenParts_eq_nil (fun x hx => (hod_ge3 x hx).1)
    have h2 : oddParts od = od := oddParts_eq_self (fun x hx => (hod_ge3 x hx).1)
    have hinv : psiInverse od = od := by
      unfold psiInverse; simp [h1, h2]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpsi, mem_enumQEuOdA]
      simp only [isQEuOdA, h1, h2, List.head?_nil, Bool.and_eq_true, decide_eq_true_eq]
      have hsum_od : listSum od = n := by rw [← hl_od]; exact hsum
      have hge2_od : allGe 2 od = true := by rw [← hl_od]; exact hge2
      have hmatch : (match od.getLast?, (none : Option Nat) with
          | some oMin, some eMax => decide (eMax < oMin)
          | _, _ => true) = true := by cases od.getLast? <;> rfl
      exact ⟨⟨⟨⟨isWeaklyDec_of_isStrictlyDec hod_dec, hge2_od⟩, hsum_od⟩, hod_dec⟩, hmatch⟩
    · rw [hpsi, h2]
      intro hnil; change (!od.isEmpty) = true at hod_ne; rw [hnil] at hod_ne; simp at hod_ne
    · rw [hpsi, hinv, ← hl_od]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    have hr_le_ev : r ≤ ev.length := Nat.min_le_left _ _
    have hr_le_od : r ≤ od.length := Nat.min_le_right _ _
    let st := staircase r
    let u := ev.take r
    let v := od.drop (od.length - r)
    have hu_len : u.length = r := by simp [u, hr_le_ev]
    have hv_len : v.length = r := by simp [v]; omega
    have hst_len : st.length = r := length_staircase r
    let newOdd := List.zipWith (· + ·) u st ++ od.take (od.length - r)
    let newEven := ev.drop r ++ List.zipWith (· - ·) v st
    have hpsi_eq : psiTransfer l = newOdd ++ newEven := by
      unfold psiTransfer
      change (if r = 0 then od else newOdd ++ newEven) = newOdd ++ newEven
      simp [hr0]
    have hv_dec : isStrictlyDec v = true := isStrictlyDec_drop hod_dec
    have hv_odd : ∀ x ∈ v, x % 2 = 1 ∧ 3 ≤ x := fun x hx => hod_ge3 x (List.mem_of_mem_drop hx)
    have hv_ge_st : ∀ i (hi : i < v.length), st[i]'(by omega) + 2 ≤ v[i]'hi :=
      odd_strictlyDec_ge_staircase r v hv_len hv_dec hv_odd
    have hnewOdd_odd : ∀ x ∈ newOdd, x % 2 = 1 := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · rcases mem_zipWith_iff.mp h1 with ⟨i, hi1, hi2, rfl⟩
        have he : u[i]'hi1 % 2 = 0 := hev_even _ (List.mem_of_mem_take (List.getElem_mem hi1))
        have hs : st[i]'hi2 % 2 = 1 := mem_staircase_odd (List.getElem_mem hi2)
        omega
      · exact (hod_ge3 x (List.mem_of_mem_take h2)).1
    have hnewEven_even : ∀ x ∈ newEven, x % 2 = 0 := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hev_even x (List.mem_of_mem_drop h1)
      · rcases mem_zipWith_iff.mp h2 with ⟨i, hi1, hi2, rfl⟩
        have hv1 : v[i]'hi1 % 2 = 1 := (hv_odd _ (List.getElem_mem hi1)).1
        have hs1 : st[i]'hi2 % 2 = 1 := mem_staircase_odd (List.getElem_mem hi2)
        have hle : st[i]'hi2 + 2 ≤ v[i]'hi1 := hv_ge_st i hi1
        omega
    have hnewOdd_ge2 : ∀ x ∈ newOdd, 2 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · rcases mem_zipWith_iff.mp h1 with ⟨i, hi1, _, rfl⟩
        have he : 2 ≤ u[i]'hi1 := hev_ge2 _ (List.mem_of_mem_take (List.getElem_mem hi1))
        omega
      · have := (hod_ge3 x (List.mem_of_mem_take h2)).2; omega
    have hnewEven_ge2 : ∀ x ∈ newEven, 2 ≤ x := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hev_ge2 x (List.mem_of_mem_drop h1)
      · rcases mem_zipWith_iff.mp h2 with ⟨i, hi1, _, rfl⟩
        have hle : st[i]'(by omega) + 2 ≤ v[i]'hi1 := hv_ge_st i hi1
        omega
    have hsep_new : ∀ o ∈ newOdd, ∀ e ∈ newEven, e < o := by
      intro o ho e he
      rcases List.mem_append.mp ho with ho1 | ho2 <;>
      rcases List.mem_append.mp he with he1 | he2
      · rcases mem_zipWith_iff.mp ho1 with ⟨i, hi1, hi2, rfl⟩
        have hs_pos : 1 ≤ st[i]'hi2 := by
          have := mem_staircase_odd (List.getElem_mem hi2); omega
        have he_le_u : e ≤ u[i]'hi1 := by
          have hget : ∀ (L : List Nat) (a b : Nat) (ha : a < L.length) (hb : b < L.length),
              isWeaklyDec L = true → a ≤ b → L[b]'hb ≤ L[a]'ha := by
            intro L
            induction L with
            | nil => intro a b ha; simp at ha
            | cons x xs ihL =>
              intro a b ha hb hL hab
              cases a with
              | zero =>
                cases b with
                | zero => exact Nat.le_refl _
                | succ b' => exact isWeaklyDecLe_mem hL _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hb))
              | succ a' =>
                cases b with
                | zero => omega
                | succ b' =>
                  exact ihL a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
                    (isWeaklyDec_of_isWeaklyDecLe hL) (Nat.le_of_succ_le_succ hab)
          rcases List.mem_iff_getElem.mp he1 with ⟨j, hj, rfl⟩
          have hj_ev : r + j < ev.length := by simp at hj; omega
          have hi_ev : i < ev.length := by omega
          have h1 : (ev.drop r)[j]'hj = ev[r + j]'hj_ev := List.getElem_drop
          have h2 : u[i]'hi1 = ev[i]'hi_ev := List.getElem_take
          rw [h1, h2]
          exact hget ev i (r + j) hi_ev hj_ev hev_dec (by omega)
        omega
      · rcases mem_zipWith_iff.mp ho1 with ⟨i, hi1, _, rfl⟩
        rcases mem_zipWith_iff.mp he2 with ⟨j, hj1, _, rfl⟩
        have hlt : v[j]'hj1 < u[i]'hi1 :=
          hsep _ (List.mem_of_mem_take (List.getElem_mem hi1))
               _ (List.mem_of_mem_drop (List.getElem_mem hj1))
        omega
      · have h0 : od.length - r = 0 ∨ ev.length - r = 0 := by
          have hrm : r = Nat.min ev.length od.length := rfl
          simp only [Nat.min_def] at hrm
          split at hrm <;> omega
        rcases h0 with h0 | h0
        · rw [h0, List.take_zero] at ho2; cases ho2
        · have : ev.drop r = [] := List.drop_eq_nil_of_le (by omega)
          rw [this] at he1; cases he1
      · rcases mem_zipWith_iff.mp he2 with ⟨j, hj1, hj2, rfl⟩
        have hs_pos : 1 ≤ st[j]'hj2 := by
          have := mem_staircase_odd (List.getElem_mem hj2); omega
        have hget : ∀ (L : List Nat) (a b : Nat) (ha : a < L.length) (hb : b < L.length),
            isStrictlyDec L = true → a < b → L[b]'hb < L[a]'ha := by
          intro L
          induction L with
          | nil => intro a b ha; simp at ha
          | cons x xs ihL =>
            intro a b ha hb hL hab
            cases a with
            | zero =>
              cases b with
              | zero => omega
              | succ b' => exact isStrictlyDecLt_mem hL _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hb))
            | succ a' =>
              cases b with
              | zero => omega
              | succ b' =>
                have hxs : isStrictlyDec xs = true := by
                  cases xs with
                  | nil => rfl
                  | cons y ys =>
                    simp only [isStrictlyDec, isStrictlyDecLt, Bool.and_eq_true] at hL
                    exact hL.2
                exact ihL a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
                  hxs (Nat.lt_of_succ_lt_succ hab)
        rcases List.mem_iff_getElem.mp ho2 with ⟨i, hi, rfl⟩
        have hi_od : i < od.length := by simp at hi; omega
        have hj_od : (od.length - r) + j < od.length := by simp [v] at hj1; omega
        have h1 : (od.take (od.length - r))[i]'hi = od[i]'hi_od := List.getElem_take
        have h2 : v[j]'hj1 = od[(od.length - r) + j]'hj_od := List.getElem_drop
        rw [h1, h2]
        have hlt := hget od i ((od.length - r) + j) hi_od hj_od hod_dec (by simp at hi; omega)
        omega
    have hnewOdd_dec : isStrictlyDec newOdd = true := by
      apply isStrictlyDec_append
      · exact zipWith_add_staircase_strictlyDec r u hu_len (isWeaklyDec_take hev_dec)
      · exact isStrictlyDec_take hod_dec
      · intro x hx y hy
        rcases mem_zipWith_iff.mp hx with ⟨i, hi1, _, rfl⟩
        have hlt : y < u[i]'hi1 :=
          hsep _ (List.mem_of_mem_take (List.getElem_mem hi1)) _ (List.mem_of_mem_take hy)
        omega
    have hnewEven_dec : isWeaklyDec newEven = true := by
      apply isWeaklyDec_append
      · exact isWeaklyDec_drop hev_dec
      · exact zipWith_sub_staircase_weaklyDec r v hv_len hv_dec hv_odd
      · intro x hx y hy
        rcases mem_zipWith_iff.mp hy with ⟨j, hj1, _, rfl⟩
        have hlt : v[j]'hj1 < x := hsep x (List.mem_of_mem_drop hx) _ (List.mem_of_mem_drop (List.getElem_mem hj1))
        omega
    have hsum_new : listSum (newOdd ++ newEven) = n := by
      rw [listSum_append, listSum_append, listSum_append]
      rw [listSum_zipWith_add u st (by omega)]
      have hsub := listSum_zipWith_sub v st (by omega)
        (fun i hi => Nat.le_trans (Nat.le_add_right _ 2) (hv_ge_st i hi))
      have hev_split : listSum u + listSum (ev.drop r) = listSum ev := by
        rw [← listSum_append, List.take_append_drop]
      have hod_split : listSum (od.take (od.length - r)) + listSum v = listSum od := by
        rw [← listSum_append, List.take_append_drop]
      have htot : listSum ev + listSum od = n := by
        rw [listSum_even_add_odd, hsum]
      omega
    have hodd_new : oddParts (newOdd ++ newEven) = newOdd := by
      rw [oddParts_append, oddParts_eq_self hnewOdd_odd, oddParts_eq_nil hnewEven_even, List.append_nil]
    have heven_new : evenParts (newOdd ++ newEven) = newEven := by
      rw [evenParts_append, evenParts_eq_nil hnewOdd_odd, evenParts_eq_self hnewEven_even, List.nil_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpsi_eq, mem_enumQEuOdA]
      simp only [isQEuOdA, hodd_new, heven_new, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨isWeaklyDec_append (isWeaklyDec_of_isStrictlyDec hnewOdd_dec) hnewEven_dec
        (fun x hx y hy => Nat.le_of_lt (hsep_new x hx y hy)), ?_⟩, hsum_new⟩, hnewOdd_dec⟩, ?_⟩
      · rw [allGe_append, allGe_iff, allGe_iff]; exact ⟨hnewOdd_ge2, hnewEven_ge2⟩
      · cases hlast : newOdd.getLast? with
        | none => rfl
        | some oMin =>
          cases hhead : newEven.head? with
          | none => rfl
          | some eMax =>
            simp only [decide_eq_true_eq]
            exact hsep_new oMin (List.mem_of_getLast? hlast) eMax (List.mem_of_head? hhead)
    · rw [hpsi_eq, hodd_new]
      intro hnil
      have : newOdd.length = 0 := by rw [hnil]; rfl
      simp [newOdd, u, st, hr_le_ev, hst_len] at this
      omega
    · rw [hpsi_eq]
      unfold psiInverse
      simp only [hodd_new, heven_new]
      have hlen_no : newOdd.length = od.length := by
        simp [newOdd, u, st, hu_len, hst_len]; omega
      have hlen_ne : newEven.length = ev.length := by
        simp [newEven, v, st, hv_len, hst_len]; omega
      have hr_eq : Nat.min newEven.length newOdd.length = r := by
        rw [hlen_ne, hlen_no]
      simp only [hr_eq, hr0, ↓reduceIte]
      have hlen_z1 : (List.zipWith (· + ·) u st).length = r := by simp [hu_len, hst_len]
      have hlen_d1 : (ev.drop r).length = ev.length - r := by simp
      have ht_no : newOdd.take r = List.zipWith (· + ·) u st := by
        simp [newOdd, hlen_z1]
      have hd_no : newOdd.drop r = od.take (od.length - r) := by
        simp [newOdd, hlen_z1]
      have ht_ne : newEven.take (newEven.length - r) = ev.drop r := by
        rw [hlen_ne]
        simp [newEven, hlen_d1]
      have hd_ne : newEven.drop (newEven.length - r) = List.zipWith (· - ·) v st := by
        rw [hlen_ne]
        simp [newEven, hlen_d1]
      rw [ht_no, hd_no, ht_ne, hd_ne]
      rw [zipWith_sub_add u st (by omega)]
      rw [zipWith_add_sub v st (by omega)
        (fun i hi => Nat.le_trans (Nat.le_add_right _ 2) (hv_ge_st i hi))]
      rw [List.take_append_drop, List.take_append_drop, ← hl_eq]

/-- **Theorem A** (Theorem 1.7 + Remark 10.4 of Alanazi–Kalita–Mahanta–Saikia):
    For every `m`, `q_{eu}^{od,(A)}(2m) ≥ q_{od}^{eu,(A)}(2m) + p(m)`. -/
theorem qEuOdCount_ge_qOdEuCount_add_partCount (m : Nat) :
    qOdEuCount (2 * m) + partCount m ≤ qEuOdCount (2 * m) := by
  unfold qOdEuCount partCount qEuOdCount
  exact length_add_le_of_disj_inj
    (enumQOdEuA (2 * m)) (enumPartitions m) (enumQEuOdA (2 * m))
    psiTransfer doubleParts
    (nodup_enumQOdEuA (2 * m)) (nodup_enumPartitions m)
    (fun l hl => (psiTransfer_mem_and_inv hl).1)
    (fun l hl => doubleParts_mem_enumQEuOdA hl)
    (fun l₁ hl₁ l₂ hl₂ heq => by
      have h1 := (psiTransfer_mem_and_inv hl₁).2.2
      have h2 := (psiTransfer_mem_and_inv hl₂).2.2
      rw [← h1, ← h2, heq])
    (fun _ _ _ _ heq => doubleParts_inj heq)
    (fun l₁ hl₁ l₂ _ heq => by
      have hne := (psiTransfer_mem_and_inv hl₁).2.1
      have hnil : oddParts (doubleParts l₂) = [] := oddParts_eq_nil (by
        intro x hx; rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; omega)
      rw [heq] at hne
      exact hne hnil)

/-! ### Part 3: Diagonal-shift injection `phiShift : Q_{od,t}^{eu,(A)}(2m) → P_{>=2}(m - 2t(t-1))` -/

/-- Sum of `f t` for `t = 1, 2, ..., n`. -/
def sum1To (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sum1To k f + f (k + 1)

theorem sum1To_congr {n : Nat} {f g : Nat → Nat} (h : ∀ t, 1 ≤ t → t ≤ n → f t = g t) :
    sum1To n f = sum1To n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sum1To]
    rw [ih (fun t h1 h2 => h t h1 (Nat.le_succ_of_le h2)), h (k + 1) (Nat.succ_pos k) (Nat.le_refl _)]

theorem listSum_mod2_odd (l : List Nat) (h : ∀ x ∈ l, x % 2 = 1) :
    listSum l % 2 = l.length % 2 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [listSum_cons, List.length_cons]
    omega

theorem listSum_mod2_even (l : List Nat) (h : ∀ x ∈ l, x % 2 = 0) :
    listSum l % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [listSum_cons]
    omega

/-- Helper: `diagShift offset a` replaces `a[i]` by `a[i] + 1 - (offset + i)`. -/
def diagShift (offset : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1 - offset) :: diagShift (offset + 1) xs

def diagUnshift (offset : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds => (d + offset - 1) :: diagUnshift (offset + 1) ds

theorem diagShift_length (offset : Nat) (a : List Nat) :
    (diagShift offset a).length = a.length := by
  induction a generalizing offset with
  | nil => rfl
  | cons _ as ih => simp [diagShift, ih]

theorem diagUnshift_diagShift (offset : Nat) (a : List Nat)
    (hge : ∀ i (hi : i < a.length), offset + i + 1 ≤ a[i]'hi) :
    diagUnshift offset (diagShift offset a) = a := by
  induction a generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    have h0 : offset + 1 ≤ x := by
      have := hge 0 (by simp); simpa using this
    have hrest : ∀ i (hi : i < xs.length), (offset + 1) + i + 1 ≤ xs[i]'hi := by
      intro i hi
      have := hge (i + 1) (Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    simp only [diagShift, diagUnshift, List.cons.injEq]
    exact ⟨by omega, ih (offset + 1) hrest⟩

theorem diagShift_sum (offset : Nat) (a : List Nat)
    (hge : ∀ i (hi : i < a.length), offset + i + 1 ≤ a[i]'hi) :
    listSum (diagShift offset a) + offset * a.length + a.length * (a.length - 1) / 2 =
      listSum a + a.length := by
  induction a generalizing offset with
  | nil => simp [diagShift]
  | cons x xs ih =>
    have h0 : offset + 1 ≤ x := by
      have := hge 0 (by simp); simpa using this
    have hrest : ∀ i (hi : i < xs.length), (offset + 1) + i + 1 ≤ xs[i]'hi := by
      intro i hi
      have := hge (i + 1) (Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    have ih' := ih (offset + 1) hrest
    simp only [diagShift, listSum_cons, List.length_cons, Nat.add_sub_cancel]
    have htri : (xs.length + 1) * xs.length / 2 = xs.length * (xs.length - 1) / 2 + xs.length := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        have h1 : (ys.length + 1 + 1) * (ys.length + 1) =
            (ys.length + 1) * ys.length + 2 * (ys.length + 1) := by
          have ha : (ys.length + 1 + 1) * (ys.length + 1) = (ys.length + 1) * (ys.length + 1) + 1 * (ys.length + 1) := Nat.add_mul _ _ _
          have hb : (ys.length + 1) * (ys.length + 1) = (ys.length + 1) * ys.length + (ys.length + 1) * 1 := Nat.mul_add _ _ _
          rw [ha, hb, Nat.one_mul, Nat.mul_one]; omega
        rw [h1, Nat.add_mul_div_left _ _ (by omega)]
    have hmul : (offset + 1) * xs.length = offset * xs.length + xs.length := by
      rw [Nat.add_mul, Nat.one_mul]
    have hmul2 : offset * (xs.length + 1) = offset * xs.length + offset := by
      rw [Nat.mul_add, Nat.mul_one]
    rw [htri, hmul2]
    rw [hmul] at ih'
    omega

theorem diagShift_ge2 (offset : Nat) (a : List Nat)
    (hge : ∀ i (hi : i < a.length), offset + i + 1 ≤ a[i]'hi) :
    ∀ d ∈ diagShift offset a, 2 ≤ d := by
  induction a generalizing offset with
  | nil => intro _ hd; cases hd
  | cons x xs ih =>
    intro d hd
    simp only [diagShift, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · have h0 : offset + 1 ≤ x := by have := hge 0 (by simp); simpa using this
      omega
    · exact ih (offset + 1) (fun i hi => by
        have := hge (i + 1) (Nat.succ_lt_succ hi)
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this) d hd'

theorem diagShift_getElem (offset : Nat) (a : List Nat) (i : Nat) (hi : i < a.length) :
    (diagShift offset a)[i]'(by rw [diagShift_length]; exact hi) = a[i]'hi + 1 - (offset + i) := by
  induction a generalizing offset i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [diagShift]
    | succ i' =>
      simp only [diagShift, List.getElem_cons_succ]
      rw [ih (offset + 1) i' (Nat.lt_of_succ_lt_succ hi)]
      congr 1; omega

theorem isWeaklyDecLe_of_getElem :
    ∀ (L : List Nat) (ub : Nat),
      (∀ i j (hi : i < L.length) (hj : j < L.length), i ≤ j → L[j]'hj ≤ L[i]'hi) →
      (∀ x ∈ L, x ≤ ub) →
      isWeaklyDecLe ub L = true := by
  intro L
  induction L with
  | nil => intro _ _ _; rfl
  | cons x xs ih =>
    intro ub hdec hub
    simp only [isWeaklyDecLe, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hub x List.mem_cons_self, ih x ?_ ?_⟩
    · intro i j hi hj hij
      exact hdec (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hij)
    · intro y hy
      rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
      exact hdec 0 (i + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi) (Nat.zero_le _)

/-- Diagonal-shift map `phiShift : Q_{od,t}^{eu,(A)}(2m) → P_{>=2}(m - 2t(t-1))`. -/
def phiShift (l : List Nat) : List Nat :=
  let ev := evenParts l
  let od := oddParts l
  let bs := ev.map (· / 2)
  let a := od.reverse.map (fun o => (o - 1) / 2)
  let ds := diagShift 0 a
  bs ++ ds.reverse

/-- Explicit left-inverse of `phiShift` for a fixed `t ≥ 1`. -/
def phiShiftInv (t : Nat) (pi : List Nat) : List Nat :=
  let rev := pi.reverse
  let ds := rev.take (2 * t)
  let bsRev := rev.drop (2 * t)
  let a := diagUnshift 0 ds
  let od := (a.map (fun x => 2 * x + 1)).reverse
  let ev := bsRev.reverse.map (fun b => 2 * b)
  ev ++ od

theorem phiShift_props {m t : Nat} {l : List Nat}
    (hl : l ∈ enumQOdEuA (2 * m)) (ht : (oddParts l).length = 2 * t) :
    1 ≤ t ∧ 2 * t * (t - 1) ≤ m ∧
    phiShift l ∈ enumPartitionsGe2 (m - 2 * t * (t - 1)) ∧
    phiShiftInv t (phiShift l) = l := by
  rw [mem_enumQOdEuA] at hl
  simp only [isQOdEuA, Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨hdec, hge2⟩, hsum⟩, hod_dec⟩, hod_ne⟩, hsep_opt⟩
  let ev := evenParts l
  let od := oddParts l
  have ht_pos : 1 ≤ t := by
    cases h : od with
    | nil => change (!od.isEmpty) = true at hod_ne; rw [h] at hod_ne; simp at hod_ne
    | cons _ _ => change od.length = 2 * t at ht; rw [h] at ht; simp at ht; omega
  have hev_dec : isWeaklyDec ev = true := isWeaklyDec_filter hdec
  have hev_even : ∀ x ∈ ev, x % 2 = 0 := fun x hx => (mem_evenParts.mp hx).2
  have hod_ge3 : ∀ x ∈ od, x % 2 = 1 ∧ 3 ≤ x := by
    intro x hx
    have ⟨hxl, hx1⟩ := mem_oddParts.mp hx
    have hx2 := allGe_iff.mp hge2 x hxl
    exact ⟨hx1, by omega⟩
  have hsep : ∀ e ∈ ev, ∀ o ∈ od, o < e := by
    intro e he o ho
    cases hev_last : ev.getLast? with
    | none =>
      have : ev = [] := List.getLast?_eq_none_iff.mp hev_last
      rw [this] at he; cases he
    | some eMin =>
      cases hod_head : od.head? with
      | none =>
        have : od = [] := List.head?_eq_none_iff.mp hod_head
        rw [this] at ho; cases ho
      | some oMax =>
        have hsep' := hsep_opt
        change (match ev.getLast?, od.head? with
                | some eMin, some oMax => decide (oMax < eMin)
                | _, _ => true) = true at hsep'
        rw [hev_last, hod_head] at hsep'
        simp only [decide_eq_true_eq] at hsep'
        have h1 := getLast_le_of_isWeaklyDec hev_dec hev_last he
        have h2 := le_head_of_isWeaklyDec (isWeaklyDec_of_isStrictlyDec hod_dec) hod_head ho
        omega
  have hl_eq : l = ev ++ od := eq_evenParts_append_oddParts hdec hsep
  let bs := ev.map (· / 2)
  let a := od.reverse.map (fun o => (o - 1) / 2)
  let ds := diagShift 0 a
  have ha_len : a.length = 2 * t := by simp [a, od, ht]
  have hds_len : ds.length = 2 * t := by rw [diagShift_length, ha_len]
  have ha_strict : ∀ i j (hi : i < a.length) (hj : j < a.length), i ≤ j →
      a[i]'hi + (j - i) ≤ a[j]'hj := by
    intro i j hi hj hij
    have hi_r : i < od.reverse.length := by rw [List.length_reverse]; simp [a] at hi; exact hi
    have hj_r : j < od.reverse.length := by rw [List.length_reverse]; simp [a] at hj; exact hj
    have hi_o : od.length - 1 - i < od.length := by simp at hi_r; omega
    have hj_o : od.length - 1 - j < od.length := by simp at hj_r; omega
    have hgap2 : ∀ (L : List Nat), isStrictlyDec L = true → (∀ x ∈ L, x % 2 = 1) →
        ∀ p q (hp : p < L.length) (hq : q < L.length), p ≤ q →
          L[q]'hq + 2 * (q - p) ≤ L[p]'hp := by
      intro L
      induction L with
      | nil => intro _ _ p _ hp; simp at hp
      | cons x xs ihL =>
        intro hL hoddL p q hp hq hpq
        cases p with
        | zero =>
          cases q with
          | zero => simp
          | succ q' =>
            cases xs with
            | nil => simp at hq
            | cons y ys =>
              simp only [isStrictlyDec, isStrictlyDecLt, Bool.and_eq_true, decide_eq_true_eq] at hL
              have hrec := ihL hL.2 (fun z hz => hoddL z (List.mem_cons_of_mem x hz))
                0 q' (by simp) (Nat.lt_of_succ_lt_succ hq) (Nat.zero_le _)
              have hx1 := hoddL x List.mem_cons_self
              have hy1 := hoddL y (List.mem_cons_of_mem x List.mem_cons_self)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hrec ⊢
              omega
        | succ p' =>
          cases q with
          | zero => omega
          | succ q' =>
            have hxs : isStrictlyDec xs = true := by
              cases xs with
              | nil => rfl
              | cons y ys =>
                simp only [isStrictlyDec, isStrictlyDecLt, Bool.and_eq_true] at hL; exact hL.2
            have hrec := ihL hxs (fun z hz => hoddL z (List.mem_cons_of_mem x hz))
              p' q' (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq) (Nat.le_of_succ_le_succ hpq)
            simpa [Nat.succ_sub_succ] using hrec
    have h2 := hgap2 od hod_dec (fun x hx => (hod_ge3 x hx).1)
      (od.length - 1 - j) (od.length - 1 - i) hj_o hi_o (by omega)
    have hrev_i : od.reverse[i]'hi_r = od[od.length - 1 - i]'hi_o := List.getElem_reverse hi_r
    have hrev_j : od.reverse[j]'hj_r = od[od.length - 1 - j]'hj_o := List.getElem_reverse hj_r
    have hai : a[i]'hi = (od[od.length - 1 - i]'hi_o - 1) / 2 := by simp [a]
    have haj : a[j]'hj = (od[od.length - 1 - j]'hj_o - 1) / 2 := by simp [a]
    have hodd_i := hod_ge3 _ (List.getElem_mem hi_o)
    have hodd_j := hod_ge3 _ (List.getElem_mem hj_o)
    have hdiff : (od.length - 1 - i) - (od.length - 1 - j) = j - i := by simp at hi_r hj_r; omega
    rw [hdiff] at h2
    rw [hai, haj]
    omega
  have ha_ge : ∀ i (hi : i < a.length), 0 + i + 1 ≤ a[i]'hi := by
    intro i hi
    have h0 : 1 ≤ a[0]'(by omega) := by
      have h0_r : 0 < od.reverse.length := by rw [List.length_reverse]; simp [a] at hi; omega
      have h0_o : od.length - 1 - 0 < od.length := by simp at h0_r; omega
      have hrev0 : od.reverse[0]'h0_r = od[od.length - 1 - 0]'h0_o := List.getElem_reverse h0_r
      have ha0 : a[0]'(by omega) = (od[od.length - 1 - 0]'h0_o - 1) / 2 := by simp [a]
      have hodd0 := hod_ge3 _ (List.getElem_mem h0_o)
      rw [ha0]; omega
    have hstep := ha_strict 0 i (by omega) hi (Nat.zero_le i)
    omega
  have hsum_bs : 2 * listSum bs = listSum ev := by
    have : ∀ L : List Nat, (∀ x ∈ L, x % 2 = 0) → 2 * listSum (L.map (· / 2)) = listSum L := by
      intro L hL; induction L with
      | nil => rfl
      | cons x xs ih =>
        have hx := hL x List.mem_cons_self
        have ih' := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
        simp only [List.map_cons, listSum_cons]; omega
    exact this ev hev_even
  have hsum_a : 2 * listSum a + 2 * t = listSum od := by
    have : ∀ L : List Nat, (∀ x ∈ L, x % 2 = 1) →
        2 * listSum (L.map (fun o => (o - 1) / 2)) + L.length = listSum L := by
      intro L hL; induction L with
      | nil => rfl
      | cons x xs ih =>
        have hx := hL x List.mem_cons_self
        have ih' := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
        simp only [List.map_cons, listSum_cons, List.length_cons]; omega
    have h1 := this od.reverse (fun x hx => (hod_ge3 x (List.mem_reverse.mp hx)).1)
    rw [List.length_reverse, ht, listSum_reverse] at h1
    exact h1
  have hsum_ds := diagShift_sum 0 a ha_ge
  rw [ha_len, Nat.zero_mul, Nat.add_zero] at hsum_ds
  have htri_2t : (2 * t) * (2 * t - 1) / 2 = t * (2 * t - 1) := by
    have : (2 * t) * (2 * t - 1) = 2 * (t * (2 * t - 1)) := by rw [Nat.mul_assoc]
    rw [this, Nat.mul_div_right _ (by omega)]
  rw [htri_2t] at hsum_ds
  have hsum_tot : listSum ev + listSum od = 2 * m := by rw [listSum_even_add_odd, hsum]
  have hsum_bs_a : listSum bs + listSum a + t = m := by omega
  have hquad_id : t * (2 * t - 1) = 2 * t * (t - 1) + t := by
    cases t with
    | zero => omega
    | succ t' =>
      have h1 : 2 * (t' + 1) - 1 = 2 * t' + 1 := by omega
      have h2 : t' + 1 - 1 = t' := by omega
      rw [h1, h2, Nat.mul_add, Nat.mul_one]
      have h3 : (t' + 1) * (2 * t') = 2 * (t' + 1) * t' := by
        rw [Nat.mul_comm (t' + 1) (2 * t'), Nat.mul_assoc, Nat.mul_comm t' (t' + 1), ← Nat.mul_assoc]
      omega
  have h2tt : 2 * t * (t - 1) ≤ m := by omega
  have hsum_ds' : listSum ds + t * (2 * t - 1) = listSum a + 2 * t := hsum_ds
  have hsum_phi : listSum (bs ++ ds.reverse) = m - 2 * t * (t - 1) := by
    rw [listSum_append, listSum_reverse]; omega
  have hbs_dec : isWeaklyDec bs = true := by
    have hmap : ∀ (ub : Nat) (L : List Nat), isWeaklyDecLe ub L = true →
        isWeaklyDecLe (ub / 2) (L.map (· / 2)) = true := by
      intro ub L; induction L generalizing ub with
      | nil => intro _; rfl
      | cons x xs ih =>
        simp only [isWeaklyDecLe, List.map_cons, Bool.and_eq_true, decide_eq_true_eq]
        intro ⟨hx, hxs⟩; exact ⟨Nat.div_le_div_right hx, ih x hxs⟩
    cases h : ev with
    | nil => simp [bs, h, isWeaklyDec]
    | cons x xs =>
      change isWeaklyDec (ev.map (· / 2)) = true
      rw [h] at hev_dec ⊢
      exact hmap x xs hev_dec
  have hds_inc : ∀ i j (hi : i < ds.length) (hj : j < ds.length), i ≤ j →
      ds[i]'hi ≤ ds[j]'hj := by
    intro i j hi hj hij
    have hi' : i < a.length := by rw [diagShift_length] at hi; exact hi
    have hj' : j < a.length := by rw [diagShift_length] at hj; exact hj
    rw [diagShift_getElem 0 a i hi', diagShift_getElem 0 a j hj']
    have hst := ha_strict i j hi' hj' hij
    omega
  have hds_rev_dec : isWeaklyDec ds.reverse = true := by
    apply isWeaklyDec_of_isWeaklyDecLe (ub := listSum ds.reverse)
    apply isWeaklyDecLe_of_getElem
    · intro i j hi hj hij
      have hi' : ds.length - 1 - i < ds.length := by simp at hi; omega
      have hj' : ds.length - 1 - j < ds.length := by simp at hj; omega
      rw [List.getElem_reverse, List.getElem_reverse]
      exact hds_inc _ _ hj' hi' (by omega)
    · intro x hx; exact head_le_listSum hx
  have hsep_phi : ∀ b ∈ bs, ∀ d ∈ ds.reverse, d ≤ b := by
    intro b hb d hd
    rcases List.mem_map.mp hb with ⟨e, he, rfl⟩
    have hd' : d ∈ ds := List.mem_reverse.mp hd
    rcases List.mem_iff_getElem.mp hd' with ⟨i, hi, rfl⟩
    have hi' : i < a.length := by rw [diagShift_length] at hi; exact hi
    rw [diagShift_getElem 0 a i hi']
    have ha_mem : a[i]'hi' ∈ a := List.getElem_mem hi'
    rcases List.mem_map.mp ha_mem with ⟨o, ho, heo⟩
    have ho_od : o ∈ od := List.mem_reverse.mp ho
    have hlt : o < e := hsep e he o ho_od
    have he0 := hev_even e he
    have ho1 := (hod_ge3 o ho_od).1
    omega
  have hge2_bs : ∀ b ∈ bs, 2 ≤ b := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨e, he, rfl⟩
    cases h : od with
    | nil => change (!od.isEmpty) = true at hod_ne; rw [h] at hod_ne; simp at hod_ne
    | cons o0 _ =>
      have ho0 : o0 ∈ od := by rw [h]; exact List.mem_cons_self
      have hlt := hsep e he o0 ho0
      have ho3 := (hod_ge3 o0 ho0).2
      have he0 := hev_even e he
      omega
  have hge2_ds : ∀ d ∈ ds.reverse, 2 ≤ d := fun d hd => diagShift_ge2 0 a ha_ge d (List.mem_reverse.mp hd)
  refine ⟨ht_pos, h2tt, ?_, ?_⟩
  · rw [mem_enumPartitionsGe2]
    simp only [isPartitionGe2, Bool.and_eq_true, phiShift]
    refine ⟨⟨isWeaklyDec_append hbs_dec hds_rev_dec hsep_phi, ?_⟩, decide_eq_true hsum_phi⟩
    rw [allGe_append, allGe_iff, allGe_iff]
    exact ⟨hge2_bs, hge2_ds⟩
  · simp only [phiShift, phiShiftInv, List.reverse_append, List.reverse_reverse]
    have ht_ds : (ds ++ bs.reverse).take (2 * t) = ds := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hd_ds : (ds ++ bs.reverse).drop (2 * t) = bs.reverse := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
      simp
    rw [ht_ds, hd_ds, List.reverse_reverse, diagUnshift_diagShift 0 a ha_ge]
    have hmap_ev : bs.map (fun b => 2 * b) = ev := by
      have : ∀ L : List Nat, (∀ x ∈ L, x % 2 = 0) → (L.map (· / 2)).map (fun b => 2 * b) = L := by
        intro L hL; induction L with
        | nil => rfl
        | cons x xs ih =>
          have hx := hL x List.mem_cons_self
          simp only [List.map_cons, List.cons.injEq]
          exact ⟨by omega, ih (fun y hy => hL y (List.mem_cons_of_mem x hy))⟩
      exact this ev hev_even
    have hmap_od : (a.map (fun x => 2 * x + 1)).reverse = od := by
      have : ∀ L : List Nat, (∀ x ∈ L, x % 2 = 1) →
          (L.map (fun o => (o - 1) / 2)).map (fun x => 2 * x + 1) = L := by
        intro L hL; induction L with
        | nil => rfl
        | cons x xs ih =>
          have hx := hL x List.mem_cons_self
          simp only [List.map_cons, List.cons.injEq]
          exact ⟨by omega, ih (fun y hy => hL y (List.mem_cons_of_mem x hy))⟩
      rw [this od.reverse (fun x hx => (hod_ge3 x (List.mem_reverse.mp hx)).1), List.reverse_reverse]
    rw [hmap_ev, hmap_od, ← hl_eq]

/-- Filter-partitioning cardinality lemma: if every element `x ∈ L` has `1 ≤ f x ≤ K`,
    then `L.length ≤ ∑_{t=1}^K (L.filter (fun x => f x == t)).length`. -/
theorem length_le_sum_filter {α : Type} (L : List α) (f : α → Nat) (K : Nat)
    (hb : ∀ x ∈ L, 1 ≤ f x ∧ f x ≤ K) :
    L.length ≤ sum1To K (fun t => (L.filter (fun x => decide (f x = t))).length) := by
  induction L with
  | nil =>
    simp only [List.length_nil]
    exact Nat.zero_le _
  | cons a as ih =>
    have ha := hb a List.mem_cons_self
    have ih' := ih (fun x hx => hb x (List.mem_cons_of_mem a hx))
    have hstep : ∀ n, sum1To n (fun t => ((a :: as).filter (fun x => decide (f x = t))).length) =
        sum1To n (fun t => (as.filter (fun x => decide (f x = t))).length) +
        (if 1 ≤ f a ∧ f a ≤ n then 1 else 0) := by
      intro n
      induction n with
      | zero =>
        simp only [sum1To]
        have : ¬ (1 ≤ f a ∧ f a ≤ 0) := by omega
        simp only [this, ↓reduceIte]
      | succ n' ihn =>
        simp only [sum1To]
        rw [ihn]
        by_cases hfa : f a = n' + 1
        · have h1 : ¬ (1 ≤ f a ∧ f a ≤ n') := by omega
          have h2 : 1 ≤ f a ∧ f a ≤ n' + 1 := by omega
          have hflt : ((a :: as).filter (fun x => decide (f x = n' + 1))).length =
              (as.filter (fun x => decide (f x = n' + 1))).length + 1 := by
            simp [hfa]
          rw [hflt]; split <;> omega
        · have hiff : (1 ≤ f a ∧ f a ≤ n' + 1) ↔ (1 ≤ f a ∧ f a ≤ n') := by omega
          have hflt : ((a :: as).filter (fun x => decide (f x = n' + 1))).length =
              (as.filter (fun x => decide (f x = n' + 1))).length := by
            simp [hfa]
          rw [hflt]
          by_cases hc : 1 ≤ f a ∧ f a ≤ n'
          · split <;> split <;> omega
          · split <;> split <;> omega
    rw [hstep K]
    simp only [ha, and_self, ↓reduceIte, List.length_cons]
    omega

/-- **Theorem B** (Diagonal-Shift Bound):
    For every `m`, `q_{od}^{eu,(A)}(2m) ≤ ∑_{t=1}^{m} (if 2t(t-1) ≤ m then p_{>=2}(m - 2t(t-1)) else 0)`. -/
theorem qOdEuCount_le_sum_p2 (m : Nat) :
    qOdEuCount (2 * m) ≤
      sum1To m (fun t => if 2 * t * (t - 1) ≤ m then partGe2Count (m - 2 * t * (t - 1)) else 0) := by
  unfold qOdEuCount
  let L := enumQOdEuA (2 * m)
  have hbound : ∀ l ∈ L, 1 ≤ (oddParts l).length / 2 ∧ (oddParts l).length / 2 ≤ m := by
    intro l hl
    have hl' := hl
    rw [mem_enumQOdEuA] at hl'
    simp only [isQOdEuA, Bool.and_eq_true, decide_eq_true_eq] at hl'
    rcases hl' with ⟨⟨⟨⟨⟨_, hge2⟩, hsum⟩, _⟩, hod_ne⟩, _⟩
    have hev_even : ∀ x ∈ evenParts l, x % 2 = 0 := fun x hx => (mem_evenParts.mp hx).2
    have hod_odd : ∀ x ∈ oddParts l, x % 2 = 1 := fun x hx => (mem_oddParts.mp hx).2
    have hsum_mod : listSum (oddParts l) % 2 = 0 := by
      have h1 := listSum_even_add_odd l
      have h2 := listSum_mod2_even (evenParts l) hev_even
      omega
    have hlen_mod : (oddParts l).length % 2 = 0 := by
      rw [← listSum_mod2_odd (oddParts l) hod_odd]; exact hsum_mod
    have hlen_pos : 0 < (oddParts l).length := by
      cases h : oddParts l with | nil => rw [h] at hod_ne; simp at hod_ne | cons _ _ => simp
    have hlen_le : 3 * (oddParts l).length ≤ listSum (oddParts l) := by
      have : ∀ xs : List Nat, (∀ x ∈ xs, 3 ≤ x) → 3 * xs.length ≤ listSum xs := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons x rest ihr =>
          have hx := hxs x List.mem_cons_self
          have hr := ihr (fun y hy => hxs y (List.mem_cons_of_mem x hy))
          simp only [List.length_cons, listSum_cons]; omega
      exact this (oddParts l) (fun x hx => by
        have ⟨hxl, hx1⟩ := mem_oddParts.mp hx
        have hx2 := allGe_iff.mp hge2 x hxl; omega)
    have htot := listSum_even_add_odd l
    omega
  have hsplit := length_le_sum_filter L (fun l => (oddParts l).length / 2) m hbound
  have hmono : ∀ K (f g : Nat → Nat), (∀ t, 1 ≤ t → t ≤ K → f t ≤ g t) →
      sum1To K f ≤ sum1To K g := by
    intro K f g hfg
    induction K with
    | zero => simp [sum1To]
    | succ K' ih =>
      simp only [sum1To]
      have h1 := ih (fun t h1 h2 => hfg t h1 (Nat.le_succ_of_le h2))
      have h2 := hfg (K' + 1) (Nat.succ_pos K') (Nat.le_refl _)
      omega
  refine Nat.le_trans hsplit (hmono m _ _ ?_)
  intro t _ _
  let Lt := L.filter (fun l => decide ((oddParts l).length / 2 = t))
  by_cases h2tt : 2 * t * (t - 1) ≤ m
  · simp only [h2tt, ↓reduceIte]
    unfold partGe2Count
    apply length_le_of_inj Lt (enumPartitionsGe2 (m - 2 * t * (t - 1))) phiShift
    · exact (nodup_enumQOdEuA (2 * m)).filter _
    · intro l hl
      have ⟨hlL, hlt⟩ := mem_filter_iff.mp hl
      simp only [decide_eq_true_eq] at hlt
      have hlen_eq : (oddParts l).length = 2 * t := by
        have hl' := hlL; rw [mem_enumQOdEuA] at hl'
        simp only [isQOdEuA, Bool.and_eq_true, decide_eq_true_eq] at hl'
        have h1 := listSum_even_add_odd l
        have h2 := listSum_mod2_even (evenParts l) (fun x hx => (mem_evenParts.mp hx).2)
        have h3 := listSum_mod2_odd (oddParts l) (fun x hx => (mem_oddParts.mp hx).2)
        omega
      exact (phiShift_props hlL hlen_eq).2.2.1
    · intro l₁ hl₁ l₂ hl₂ heq
      have ⟨hl₁L, hlt₁⟩ := mem_filter_iff.mp hl₁
      have ⟨hl₂L, hlt₂⟩ := mem_filter_iff.mp hl₂
      simp only [decide_eq_true_eq] at hlt₁ hlt₂
      have heven_len : ∀ l ∈ L, (oddParts l).length % 2 = 0 := by
        intro l hlL
        rw [mem_enumQOdEuA] at hlL
        simp only [isQOdEuA, Bool.and_eq_true, decide_eq_true_eq] at hlL
        have h1 := listSum_even_add_odd l
        have h2 := listSum_mod2_even (evenParts l) (fun x hx => (mem_evenParts.mp hx).2)
        have h3 := listSum_mod2_odd (oddParts l) (fun x hx => (mem_oddParts.mp hx).2)
        omega
      have hlen₁ : (oddParts l₁).length = 2 * t := by have := heven_len l₁ hl₁L; omega
      have hlen₂ : (oddParts l₂).length = 2 * t := by have := heven_len l₂ hl₂L; omega
      have hinv₁ := (phiShift_props hl₁L hlen₁).2.2.2
      have hinv₂ := (phiShift_props hl₂L hlen₂).2.2.2
      rw [← hinv₁, ← hinv₂, heq]
  · simp only [h2tt, ↓reduceIte]
    cases hLt : Lt with
    | nil => change Lt.length ≤ 0; rw [hLt]; exact Nat.le_refl 0
    | cons l _ =>
      have hl : l ∈ Lt := by rw [hLt]; exact List.mem_cons_self
      have ⟨hlL, hlt⟩ := mem_filter_iff.mp hl
      simp only [decide_eq_true_eq] at hlt
      have hlen_eq : (oddParts l).length = 2 * t := by
        have hl' := hlL; rw [mem_enumQOdEuA] at hl'
        simp only [isQOdEuA, Bool.and_eq_true, decide_eq_true_eq] at hl'
        have h1 := listSum_even_add_odd l
        have h2 := listSum_mod2_even (evenParts l) (fun x hx => (mem_evenParts.mp hx).2)
        have h3 := listSum_mod2_odd (oddParts l) (fun x hx => (mem_oddParts.mp hx).2)
        omega
      exact absurd (phiShift_props hlL hlen_eq).2.1 h2tt

end AlanaziPart1
