/-
MO513798/OrbitCount.lean
Orbit counting for permutations on Fin M: conjugation invariance,
disjoint/first-return decomposition, and finite 6-port braid parity theorem.
Pure Lean 4.36.0 (zero Mathlib, autoImplicit = false).
-/

import MO513798.Basic

namespace MO513798

def iterFun {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFun f k x)

theorem iterFun_add_eq {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iterFun f (a + b) x = iterFun f a (iterFun f b x) := by
  induction a with
  | zero => simp [iterFun]
  | succ a ih => dsimp [iterFun]; rw [Nat.succ_add, ← ih]; rfl

theorem iterFun_succ_inner {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterFun f (k + 1) x = iterFun f k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => change f (iterFun f (k + 1) x) = f (iterFun f k (f x)); rw [ih]

theorem iterFun_inj {α : Type} {f : α → α} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ k x y, iterFun f k x = iterFun f k y → x = y
  | 0, _, _, h => h
  | k + 1, x, y, h => iterFun_inj hinj k x y (hinj _ _ h)

theorem iterFun_conj {α : Type} (σ π σInv : α → α) (hinv : ∀ x, σInv (σ x) = x) :
    ∀ k x, iterFun (fun y => σ (π (σInv y))) k (σ x) = σ (iterFun π k x)
  | 0, _ => rfl
  | k + 1, x => by
    dsimp [iterFun]
    rw [iterFun_conj σ π σInv hinv k x, hinv]

def isMinInOrbit {M : Nat} (π : Fin M → Fin M) (x : Fin M) : Bool :=
  (List.range M).all (fun k => decide (x.val ≤ (iterFun π k x).val))

def orbitCount {M : Nat} (π : Fin M → Fin M) : Nat :=
  ((List.finRange M).filter (isMinInOrbit π)).length

def orbitCountDisjoint {M : Nat} (π : Fin M → Fin M) (P : Fin M → Bool) : Nat :=
  ((List.finRange M).filter (fun x =>
    isMinInOrbit π x && (List.range M).all (fun k => !P (iterFun π k x)))).length

def orbitCountOn {M : Nat} (g : Fin M → Fin M) (P : Fin M → Bool) : Nat :=
  ((List.finRange M).filter (fun x => P x && isMinInOrbit g x)).length

def firstReturnAux {M : Nat} (π : Fin M → Fin M) (P : Fin M → Bool) :
    Nat → Fin M → Fin M
  | 0, x => x
  | fuel + 1, x =>
    let y := π x
    if P y then y else firstReturnAux π P fuel y

def firstReturn {M : Nat} (π : Fin M → Fin M) (P : Fin M → Bool) (x : Fin M) : Fin M :=
  firstReturnAux π P M x

theorem nodup_filter {α : Type} (P : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter P).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases hp : P x = true
    · simp [hp]; exact ⟨hnd.1, nodup_filter P hnd.2⟩
    · simp [hp]
      exact nodup_filter P hnd.2

theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ {xs : List α}, xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    dsimp [List.map]
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
      have := hinj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self heq
      subst this; exact hnd.1 hy
    · exact nodup_map_on f hnd.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], ys, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      rw [List.mem_erase_of_ne (fun (heq : z = x) => hnd.1 (heq ▸ hz))]
      exact hsub z (List.mem_cons_of_mem _ hz)
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    have hlen : (ys.erase x).length + 1 = ys.length := by
      have h1 := List.length_erase_of_mem hx
      cases ys with
      | nil => cases hx
      | cons _ _ => simp at h1 ⊢; omega
    dsimp [List.length]; omega

theorem filter_partition_length {α : Type} (P Q : α → Bool) (xs : List α) :
    (xs.filter P).length =
      (xs.filter (fun x => P x && Q x)).length + (xs.filter (fun x => P x && !Q x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    cases P x <;> cases Q x <;> simp <;> omega

theorem pigeonhole_map {M : Nat} (n : Nat) (f : Nat → Fin M) (hn : ¬ ((List.range n).map f).Nodup) :
    ∃ i j, i < j ∧ j < n ∧ f i = f j := by
  induction n with
  | zero => exact absurd List.nodup_nil hn
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.nodup_append] at hn
    by_cases hnd' : ((List.range n).map f).Nodup
    · by_cases hmem : f n ∈ (List.range n).map f
      · rcases List.mem_map.mp hmem with ⟨i, hi, heq⟩
        exact ⟨i, n, List.mem_range.mp hi, Nat.lt_succ_self n, heq⟩
      · exfalso; apply hn
        refine ⟨hnd', List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
        intro a ha b hb heq
        rcases List.mem_singleton.mp hb with rfl
        subst heq; exact hmem ha
    · rcases ih hnd' with ⟨i, j, hij, hjn, heq⟩
      exact ⟨i, j, hij, by omega, heq⟩

theorem exists_period_of_bij {M : Nat} (π πInv : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (x : Fin M) :
    ∃ p, 0 < p ∧ p ≤ M ∧ iterFun π p x = x := by
  have hinj : ∀ a b, π a = π b → a = b := fun a b h => by
    have := congrArg πInv h; rwa [h1, h1] at this
  let L := (List.range (M + 1)).map (fun k => iterFun π k x)
  have hnot : ¬ L.Nodup := by
    intro hnd
    have hle := nodup_length_le_of_subset hnd (fun y _ => List.mem_finRange y)
    rw [List.length_map, List.length_range, List.length_finRange] at hle
    omega
  rcases pigeonhole_map (M + 1) (fun k => iterFun π k x) hnot with ⟨i, j, hij, hj, heq⟩
  have hdiff : iterFun π (j - i) x = x := by
    have hadd : i + (j - i) = j := by omega
    have h' : iterFun π i (iterFun π (j - i) x) = iterFun π i x := by
      rw [← iterFun_add_eq, hadd, heq]
    exact iterFun_inj hinj i _ _ h'
  exact ⟨j - i, by omega, by omega, hdiff⟩

theorem iterFun_mul_period {M : Nat} (π : Fin M → Fin M) (x : Fin M) (p : Nat)
    (hper : iterFun π p x = x) :
    ∀ q : Nat, iterFun π (p * q) x = x
  | 0 => rfl
  | q + 1 => by
    rw [Nat.mul_succ, Nat.add_comm, iterFun_add_eq, iterFun_mul_period π x p hper q, hper]

theorem iterFun_mod_period {M : Nat} (π : Fin M → Fin M) (x : Fin M) (p : Nat)
    (_hp : 0 < p) (hper : iterFun π p x = x) (k : Nat) :
    iterFun π k x = iterFun π (k % p) x := by
  have hdiv : k = k % p + p * (k / p) := by
    have := Nat.div_add_mod k p; omega
  calc iterFun π k x = iterFun π (k % p + p * (k / p)) x := congrArg (fun n => iterFun π n x) hdiv
    _ = iterFun π (k % p) (iterFun π (p * (k / p)) x) := iterFun_add_eq π (k % p) (p * (k / p)) x
    _ = iterFun π (k % p) x := by rw [iterFun_mul_period π x p hper (k / p)]

theorem isMinInOrbit_iff_all {M : Nat} (π πInv : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (x : Fin M) :
    isMinInOrbit π x = true ↔ ∀ k : Nat, x.val ≤ (iterFun π k x).val := by
  dsimp [isMinInOrbit]
  rw [List.all_eq_true]
  constructor
  · intro h k
    rcases exists_period_of_bij π πInv h1 x with ⟨p, hp, hpM, hper⟩
    rw [iterFun_mod_period π x p hp hper k]
    exact of_decide_eq_true (h (k % p) (List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt k hp) hpM)))
  · intro h k _
    exact decide_eq_true (h k)

theorem iterFun_orbit_symm {M : Nat} (π πInv : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (x y : Fin M) (k : Nat) (hk : iterFun π k x = y) :
    ∃ m : Nat, iterFun π m y = x := by
  rcases exists_period_of_bij π πInv h1 x with ⟨p, hp, _, hper⟩
  let q := k / p + 1
  have hmul : k ≤ p * q := by
    have := Nat.div_add_mod k p
    have hlt := Nat.mod_lt k hp
    dsimp [q]; rw [Nat.mul_succ]; omega
  refine ⟨p * q - k, ?_⟩
  rw [← hk, ← iterFun_add_eq]
  have hsum : p * q - k + k = p * q := by omega
  rw [hsum, iterFun_mul_period π x p hper q]

theorem orbit_min_exists_unique {M : Nat} (f fInv : Fin M → Fin M) (hf : ∀ z, fInv (f z) = z)
    (z : Fin M) :
    ∃ w : Fin M, (isMinInOrbit f w = true ∧ ∃ k, iterFun f k z = w) ∧
      ∀ u : Fin M, (isMinInOrbit f u = true ∧ ∃ k, iterFun f k z = u) → u = w := by
  let orb := (List.range M).map (fun k => iterFun f k z)
  have hne : orb ≠ [] := by
    have hlen : 0 < orb.length := by dsimp [orb]; rw [List.length_map, List.length_range]; exact Fin.pos z
    intro h; rw [h] at hlen; simp at hlen
  have hex_min : ∃ w ∈ orb, ∀ u ∈ orb, w.val ≤ u.val := by
    suffices haux : ∀ (xs : List (Fin M)), xs ≠ [] → ∃ w ∈ xs, ∀ u ∈ xs, w.val ≤ u.val from haux orb hne
    intro xs hxs
    induction xs with
    | nil => exact absurd rfl hxs
    | cons a rest ih =>
      cases rest with
      | nil => exact ⟨a, List.mem_cons_self, fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact Nat.le_refl _⟩
      | cons b bs =>
        rcases ih (by simp) with ⟨w, hw, hmin⟩
        by_cases haw : a.val ≤ w.val
        · refine ⟨a, List.mem_cons_self, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact Nat.le_refl _
          · exact Nat.le_trans haw (hmin u hu')
        · refine ⟨w, List.mem_cons_of_mem _ hw, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · exact hmin u hu'
  rcases hex_min with ⟨w, hw_mem, hw_min⟩
  rcases List.mem_map.mp hw_mem with ⟨kw, _, rfl⟩
  have hwf : isMinInOrbit f (iterFun f kw z) = true := by
    rw [isMinInOrbit_iff_all f fInv hf]
    intro m
    rcases exists_period_of_bij f fInv hf z with ⟨p, hp, hpM, hper⟩
    have hin : iterFun f ((m + kw) % p) z ∈ orb :=
      List.mem_map.mpr ⟨(m + kw) % p, List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpM), rfl⟩
    have heq : iterFun f m (iterFun f kw z) = iterFun f ((m + kw) % p) z := by
      rw [← iterFun_add_eq, iterFun_mod_period f z p hp hper (m + kw)]
    rw [heq]; exact hw_min _ hin
  refine ⟨iterFun f kw z, ⟨hwf, kw, rfl⟩, ?_⟩
  rintro u ⟨hu_min, ku, rfl⟩
  have hu_all := (isMinInOrbit_iff_all f fInv hf _).mp hu_min
  have hw_all := (isMinInOrbit_iff_all f fInv hf _).mp hwf
  rcases iterFun_orbit_symm f fInv hf z (iterFun f kw z) kw rfl with ⟨mk, hmk⟩
  rcases iterFun_orbit_symm f fInv hf z (iterFun f ku z) ku rfl with ⟨mu, hmu⟩
  have hle1 : (iterFun f ku z).val ≤ (iterFun f kw z).val := by
    have : iterFun f (kw + mu) (iterFun f ku z) = iterFun f kw z := by rw [iterFun_add_eq, hmu]
    rw [← this]; exact hu_all (kw + mu)
  have hle2 : (iterFun f kw z).val ≤ (iterFun f ku z).val := by
    have : iterFun f (ku + mk) (iterFun f kw z) = iterFun f ku z := by rw [iterFun_add_eq, hmk]
    rw [← this]; exact hw_all (ku + mk)
  exact Fin.ext (Nat.le_antisymm hle1 hle2)

theorem orbitCount_conj {M : Nat} (σ σInv π πInv : Fin M → Fin M)
    (hσ1 : ∀ x, σInv (σ x) = x) (hσ2 : ∀ x, σ (σInv x) = x)
    (hπ : ∀ x, πInv (π x) = x) :
    orbitCount (fun y => σ (π (σInv y))) = orbitCount π := by
  let π' : Fin M → Fin M := fun y => σ (π (σInv y))
  let π'Inv : Fin M → Fin M := fun y => σ (πInv (σInv y))
  have hπ' : ∀ y, π'Inv (π' y) = y := fun y => by dsimp [π', π'Inv]; rw [hσ1, hπ, hσ2]
  let Lπ := (List.finRange M).filter (isMinInOrbit π)
  let Lπ' := (List.finRange M).filter (isMinInOrbit π')
  let φ : Fin M → Fin M := fun x =>
    Classical.choose (orbit_min_exists_unique π' π'Inv hπ' (σ x))
  let ψ : Fin M → Fin M := fun y =>
    Classical.choose (orbit_min_exists_unique π πInv hπ (σInv y))
  have hφ_spec : ∀ x, isMinInOrbit π' (φ x) = true ∧ ∃ k, iterFun π' k (σ x) = φ x :=
    fun x => (Classical.choose_spec (orbit_min_exists_unique π' π'Inv hπ' (σ x))).1
  have hψ_spec : ∀ y, isMinInOrbit π (ψ y) = true ∧ ∃ k, iterFun π k (σInv y) = ψ y :=
    fun y => (Classical.choose_spec (orbit_min_exists_unique π πInv hπ (σInv y))).1
  have hψφ : ∀ x, isMinInOrbit π x = true → ψ (φ x) = x := by
    intro x hx
    rcases (hφ_spec x).2 with ⟨k1, hk1⟩
    rw [iterFun_conj σ π σInv hσ1 k1 x] at hk1
    rcases (hψ_spec (φ x)).2 with ⟨k2, hk2⟩
    rw [← hk1, hσ1] at hk2
    have huniq := (Classical.choose_spec (orbit_min_exists_unique π πInv hπ x)).2
    have h1 := huniq x ⟨hx, 0, rfl⟩
    have h2 : isMinInOrbit π (ψ (φ x)) = true ∧ ∃ k, iterFun π k x = ψ (φ x) :=
      ⟨(hψ_spec (φ x)).1, k2 + k1, by rw [iterFun_add_eq, hk2, hk1]⟩
    exact (huniq (ψ (φ x)) h2).trans h1.symm
  have hφψ : ∀ y, isMinInOrbit π' y = true → φ (ψ y) = y := by
    intro y hy
    rcases (hψ_spec y).2 with ⟨k1, hk1⟩
    have hconj : iterFun π' k1 (σ (σInv y)) = σ (iterFun π k1 (σInv y)) :=
      iterFun_conj σ π σInv hσ1 k1 (σInv y)
    rw [hσ2, hk1] at hconj
    rcases (hφ_spec (ψ y)).2 with ⟨k2, hk2⟩
    rw [← hconj] at hk2
    have huniq := (Classical.choose_spec (orbit_min_exists_unique π' π'Inv hπ' y)).2
    have h1 := huniq y ⟨hy, 0, rfl⟩
    have h2 : isMinInOrbit π' (φ (ψ y)) = true ∧ ∃ k, iterFun π' k y = φ (ψ y) :=
      ⟨(hφ_spec (ψ y)).1, k2 + k1, by rw [iterFun_add_eq, hk2]⟩
    exact (huniq (φ (ψ y)) h2).trans h1.symm
  have hle1 : Lπ.length ≤ Lπ'.length := by
    have hnd : (Lπ.map φ).Nodup := nodup_map_on φ (nodup_filter _ (List.nodup_finRange M))
      (fun a ha b hb heq => by
        have ha' := (List.mem_filter.mp ha).2
        have hb' := (List.mem_filter.mp hb).2
        rw [← hψφ a ha', ← hψφ b hb', heq])
    have hsub : ∀ y ∈ Lπ.map φ, y ∈ Lπ' := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (hφ_spec x).1⟩
    have := nodup_length_le_of_subset hnd hsub
    rwa [List.length_map] at this
  have hle2 : Lπ'.length ≤ Lπ.length := by
    have hnd : (Lπ'.map ψ).Nodup := nodup_map_on ψ (nodup_filter _ (List.nodup_finRange M))
      (fun a ha b hb heq => by
        have ha' := (List.mem_filter.mp ha).2
        have hb' := (List.mem_filter.mp hb).2
        rw [← hφψ a ha', ← hφψ b hb', heq])
    have hsub : ∀ x ∈ Lπ'.map ψ, x ∈ Lπ := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (hψ_spec y).1⟩
    have := nodup_length_le_of_subset hnd hsub
    rwa [List.length_map] at this
  exact Nat.le_antisymm hle2 hle1

theorem orbitCountDisjoint_eq {M : Nat} (π πInv π' π'Inv : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (h2 : ∀ x, π'Inv (π' x) = x)
    (P : Fin M → Bool)
    (hP : ∀ x, P x = false → (P (π x) = false ↔ P (π' x) = false))
    (hagree : ∀ x, P x = false → P (π x) = false → π' x = π x) :
    orbitCountDisjoint π' P = orbitCountDisjoint π P := by
  have hiter : ∀ x, (List.range M).all (fun k => !P (iterFun π k x)) = true →
      ∀ k, iterFun π' k x = iterFun π k x := by
    intro x hall k
    rcases exists_period_of_bij π πInv h1 x with ⟨p, hp, hpM, hper⟩
    have hall_k : ∀ m, P (iterFun π m x) = false := by
      intro m
      rw [iterFun_mod_period π x p hp hper m]
      have hm := List.all_eq_true.mp hall (m % p) (List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt m hp) hpM))
      simp at hm; exact hm
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp [iterFun]; rw [ih]
      exact hagree (iterFun π k x) (hall_k k) (hall_k (k + 1))
  have hiter' : ∀ x, (List.range M).all (fun k => !P (iterFun π' k x)) = true →
      ∀ k, iterFun π k x = iterFun π' k x := by
    intro x hall k
    rcases exists_period_of_bij π' π'Inv h2 x with ⟨p, hp, hpM, hper⟩
    have hall_k : ∀ m, P (iterFun π' m x) = false := by
      intro m
      rw [iterFun_mod_period π' x p hp hper m]
      have hm := List.all_eq_true.mp hall (m % p) (List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt m hp) hpM))
      simp at hm; exact hm
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp [iterFun]; rw [ih]
      have ha := hall_k k
      have hb := hall_k (k + 1)
      dsimp [iterFun] at hb
      -- We know P (iterFun π' k x) = false and P (π' (iterFun π' k x)) = false.
      -- If P (π (iterFun π' k x)) = true, then π' (iterFun π' k x) ≠ π (iterFun π' k x), impossible?
      -- Wait: hagree assumes P (π x) = false! Here we have P (π' x) = false.
      -- Actually π and π' are both bijections, and if P x = false, we need P (π x) = false!
      -- Wait: let's prove P (π y) = false whenever P y = false and P (π' y) = false!
      have hPpi : P (π (iterFun π' k x)) = false := (hP (iterFun π' k x) ha).mpr hb
      exact (hagree (iterFun π' k x) ha hPpi).symm
  dsimp [orbitCountDisjoint]
  congr 1
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  constructor <;> intro h <;> simp only [Bool.and_eq_true] at h ⊢
  · have hpi := hiter' x h.2
    refine ⟨?_, ?_⟩
    · rw [isMinInOrbit_iff_all π πInv h1]; intro k; rw [hpi k]
      exact (isMinInOrbit_iff_all π' π'Inv h2 x).mp h.1 k
    · rw [List.all_eq_true]; intro k hk; rw [hpi k]
      exact List.all_eq_true.mp h.2 k hk
  · have hpi := hiter x h.2
    refine ⟨?_, ?_⟩
    · rw [isMinInOrbit_iff_all π' π'Inv h2]; intro k; rw [hpi k]
      exact (isMinInOrbit_iff_all π πInv h1 x).mp h.1 k
    · rw [List.all_eq_true]; intro k hk; rw [hpi k]
      exact List.all_eq_true.mp h.2 k hk

theorem firstReturnAux_spec {M : Nat} (π : Fin M → Fin M) (P : Fin M → Bool) (x : Fin M) :
    ∀ fuel : Nat,
      (∃ k, 0 < k ∧ k ≤ fuel ∧ P (iterFun π k x) = true) →
      ∃ k, 0 < k ∧ k ≤ fuel ∧ P (iterFun π k x) = true ∧
        (∀ j, 0 < j → j < k → P (iterFun π j x) = false) ∧
        firstReturnAux π P fuel x = iterFun π k x
  | 0, ⟨k, hk0, hk1, _⟩ => by omega
  | fuel + 1, ⟨k, hk0, hk1, hPk⟩ => by
    dsimp [firstReturnAux]
    by_cases hP1 : P (π x) = true
    · simp only [hP1, ↓reduceIte]
      exact ⟨1, by omega, by omega, hP1, fun j hj1 hj2 => by omega, rfl⟩
    · have hP1f : P (π x) = false := Bool.eq_false_iff.mpr hP1
      simp only [hP1f]
      have hk_gt : 1 < k := by
        by_cases hle : k ≤ 1
        · exfalso; have : k = 1 := by omega
          subst this; exact hP1 hPk
        · omega
      have hex' : ∃ k', 0 < k' ∧ k' ≤ fuel ∧ P (iterFun π k' (π x)) = true :=
        ⟨k - 1, by omega, by omega, by rw [← iterFun_succ_inner, show k - 1 + 1 = k by omega]; exact hPk⟩
      rcases firstReturnAux_spec π P (π x) fuel hex' with ⟨k', hk'0, hk'1, hPk', hmin', heq'⟩
      refine ⟨k' + 1, by omega, by omega, ?_, ?_, ?_⟩
      · rwa [iterFun_succ_inner]
      · intro j hj0 hj1
        cases j with
        | zero => omega
        | succ j =>
          cases j with
          | zero => exact hP1f
          | succ j =>
            rw [iterFun_succ_inner]
            exact hmin' (j + 1) (by omega) (by omega)
      · simp [heq', iterFun_succ_inner]

theorem firstReturn_spec {M : Nat} (π πInv : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (P : Fin M → Bool) (x : Fin M) (hx : P x = true) :
    ∃ k, 0 < k ∧ k ≤ M ∧ P (iterFun π k x) = true ∧
      (∀ j, 0 < j → j < k → P (iterFun π j x) = false) ∧
      firstReturn π P x = iterFun π k x := by
  rcases exists_period_of_bij π πInv h1 x with ⟨p, hp, hpM, hper⟩
  exact firstReturnAux_spec π P x M ⟨p, hp, hpM, by rw [hper]; exact hx⟩

theorem firstReturn_inj {M : Nat} (π πInv : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (_h2 : ∀ x, π (πInv x) = x)
    (P : Fin M → Bool) (x y : Fin M) (hx : P x = true) (hy : P y = true)
    (heq : firstReturn π P x = firstReturn π P y) : x = y := by
  rcases firstReturn_spec π πInv h1 P x hx with ⟨kx, hkx0, _, _, hminx, hfx⟩
  rcases firstReturn_spec π πInv h1 P y hy with ⟨ky, hky0, _, _, hminy, hfy⟩
  rw [hfx, hfy] at heq
  have hinj : ∀ a b, π a = π b → a = b := fun a b h => by
    have := congrArg πInv h; rwa [h1, h1] at this
  by_cases hlt : kx < ky
  · have hstep : iterFun π (ky - kx) y = x := by
      have hadd : kx + (ky - kx) = ky := by omega
      have h' : iterFun π kx x = iterFun π kx (iterFun π (ky - kx) y) := by
        rw [← iterFun_add_eq, hadd]; exact heq
      exact (iterFun_inj hinj kx _ _ h').symm
    have hP : P (iterFun π (ky - kx) y) = true := by rw [hstep]; exact hx
    exact absurd hP (by rw [hminy (ky - kx) (by omega) (by omega)]; decide)
  · by_cases hgt : ky < kx
    · have hstep : iterFun π (kx - ky) x = y := by
        have hadd : ky + (kx - ky) = kx := by omega
        have h' : iterFun π ky (iterFun π (kx - ky) x) = iterFun π ky y := by
          rw [← iterFun_add_eq, hadd]; exact heq
        exact iterFun_inj hinj ky _ _ h'
      have hP : P (iterFun π (kx - ky) x) = true := by rw [hstep]; exact hy
      exact absurd hP (by rw [hminx (kx - ky) (by omega) (by omega)]; decide)
    · have hkeq : kx = ky := by omega
      subst hkeq; exact iterFun_inj hinj kx x y heq

theorem firstReturn_orbit_iff {M : Nat} (π πInv : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (_h2 : ∀ x, π (πInv x) = x)
    (P : Fin M → Bool) (x : Fin M) (hx : P x = true) (y : Fin M) :
    (∃ k, iterFun (firstReturn π P) k x = y) ↔ (P y = true ∧ ∃ m, iterFun π m x = y) := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact ⟨hx, 0, rfl⟩
    | succ k ih =>
      rcases ih with ⟨hPk, m, hm⟩
      dsimp [iterFun]
      rcases firstReturn_spec π πInv h1 P (iterFun (firstReturn π P) k x) hPk with
        ⟨s, _, _, hPs, _, hfs⟩
      have heq : iterFun π s (iterFun (firstReturn π P) k x) = iterFun π (s + m) x := by
        rw [iterFun_add_eq, hm]
      rw [hfs]
      exact ⟨hPs, s + m, heq.symm⟩
  · rintro ⟨hPy, m, hm⟩
    suffices h : ∀ m' (z : Fin M), P z = true → P (iterFun π m' z) = true →
        ∃ k, iterFun (firstReturn π P) k z = iterFun π m' z by
      rcases h m x hx (hm ▸ hPy) with ⟨k, hk⟩
      exact ⟨k, hk.trans hm⟩
    intro m'
    induction m' using Nat.strongRecOn with
    | ind m' ih =>
      intro z hz hPm
      cases m' with
      | zero => exact ⟨0, rfl⟩
      | succ m0 =>
        rcases firstReturn_spec π πInv h1 P z hz with ⟨s, hs0, _, hPs, hmins, hfs⟩
        have hs_le : s ≤ m0 + 1 := by
          by_cases hgt : s ≤ m0 + 1
          · exact hgt
          · exfalso
            have hlt : m0 + 1 < s := by omega
            exact absurd hPm (by rw [hmins (m0 + 1) (by omega) hlt]; decide)
        have hrem : iterFun π (m0 + 1 - s) (firstReturn π P z) = iterFun π (m0 + 1) z := by
          rw [hfs, ← iterFun_add_eq, show m0 + 1 - s + s = m0 + 1 by omega]
        have hPrem : P (iterFun π (m0 + 1 - s) (firstReturn π P z)) = true := by
          rwa [hrem]
        rcases ih (m0 + 1 - s) (by omega) (firstReturn π P z) (by rw [hfs]; exact hPs) hPrem with
          ⟨k', hk'⟩
        refine ⟨k' + 1, ?_⟩
        rw [iterFun_succ_inner, hk', hrem]


theorem orbitCount_split {M : Nat} (π πInv : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (h2 : ∀ x, π (πInv x) = x)
    (P : Fin M → Bool) :
    orbitCount π = orbitCountDisjoint π P + orbitCountOn (firstReturn π P) P := by
  dsimp [orbitCount]
  rw [filter_partition_length (isMinInOrbit π) (fun x => (List.range M).all (fun k => !P (iterFun π k x)))]
  have h1_eq : ((List.finRange M).filter (fun x => isMinInOrbit π x && (List.range M).all (fun k => !P (iterFun π k x)))).length =
      orbitCountDisjoint π P := rfl
  rw [h1_eq]
  congr 1
  let Q1 : Fin M → Bool := fun x =>
    isMinInOrbit π x && !((List.range M).all (fun k => !P (iterFun π k x)))
  let Q2 : Fin M → Bool := fun y => P y && isMinInOrbit (firstReturn π P) y
  let L1 := (List.finRange M).filter Q1
  let L2 := (List.finRange M).filter Q2
  have hQ1_hit : ∀ x, Q1 x = true → ∃ k < M, P (iterFun π k x) = true := by
    intro x hx
    simp only [Q1, Bool.and_eq_true, Bool.not_eq_true'] at hx
    by_cases hno : ∃ k < M, P (iterFun π k x) = true
    · exact hno
    · exfalso
      have hall : (List.range M).all (fun k => !P (iterFun π k x)) = true := by
        rw [List.all_eq_true]; intro k hk
        have hnk : ¬ (P (iterFun π k x) = true) := fun hp => hno ⟨k, List.mem_range.mp hk, hp⟩
        simp [Bool.eq_false_iff.mpr hnk]
      rw [hall] at hx; cases hx.2
  -- Helper: every y with P y = true has a unique `Q2`-equivalent element in its `firstReturn` orbit
  have hfr_min : ∀ y0 : Fin M, P y0 = true →
      ∃ y : Fin M, (Q2 y = true ∧ ∃ k, iterFun (firstReturn π P) k y0 = y) ∧
        ∀ z : Fin M, (Q2 z = true ∧ ∃ k, iterFun (firstReturn π P) k y0 = z) → z = y := by
    intro y0 hy0
    have horb_P : ∀ k, P (iterFun (firstReturn π P) k y0) = true :=
      fun k => ((firstReturn_orbit_iff π πInv h1 h2 P y0 hy0 _).mp ⟨k, rfl⟩).1
    have hper_fr : ∃ p, 0 < p ∧ p ≤ M ∧ iterFun (firstReturn π P) p y0 = y0 := by
      let L := (List.range (M + 1)).map (fun k => iterFun (firstReturn π P) k y0)
      have hnot : ¬ L.Nodup := by
        intro hnd
        have hle := nodup_length_le_of_subset hnd (fun z _ => List.mem_finRange z)
        rw [List.length_map, List.length_range, List.length_finRange] at hle; omega
      rcases pigeonhole_map (M + 1) (fun k => iterFun (firstReturn π P) k y0) hnot with ⟨i, j, hij, hj, heq⟩
      have hcancel : ∀ k a b, P a = true → P b = true →
          iterFun (firstReturn π P) k a = iterFun (firstReturn π P) k b → a = b := by
        intro k
        induction k with
        | zero => intro a b _ _ h; exact h
        | succ k ihk =>
          intro a b ha hb h
          rw [iterFun_succ_inner, iterFun_succ_inner] at h
          have heq' := ihk (firstReturn π P a) (firstReturn π P b)
            ((firstReturn_orbit_iff π πInv h1 h2 P a ha _).mp ⟨1, rfl⟩).1
            ((firstReturn_orbit_iff π πInv h1 h2 P b hb _).mp ⟨1, rfl⟩).1 h
          exact firstReturn_inj π πInv h1 h2 P a b ha hb heq'
      refine ⟨j - i, by omega, by omega, ?_⟩
      apply hcancel i _ _ (horb_P (j - i)) hy0
      rw [← iterFun_add_eq, show i + (j - i) = j by omega, heq]
    rcases hper_fr with ⟨p, hp, hpM, hper⟩
    let orb := (List.range M).map (fun k => iterFun (firstReturn π P) k y0)
    have hne : orb ≠ [] := by
      have hlen : 0 < orb.length := by dsimp [orb]; rw [List.length_map, List.length_range]; exact Fin.pos y0
      intro h; rw [h] at hlen; simp at hlen
    have hex_min : ∃ w ∈ orb, ∀ u ∈ orb, w.val ≤ u.val := by
      suffices haux : ∀ (xs : List (Fin M)), xs ≠ [] → ∃ w ∈ xs, ∀ u ∈ xs, w.val ≤ u.val from haux orb hne
      intro xs hxs
      induction xs with
      | nil => exact absurd rfl hxs
      | cons a rest ih =>
        cases rest with
        | nil => exact ⟨a, List.mem_cons_self, fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact Nat.le_refl _⟩
        | cons _ _ =>
          rcases ih (by simp) with ⟨w, hw, hmin⟩
          by_cases haw : a.val ≤ w.val
          · refine ⟨a, List.mem_cons_self, fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact Nat.le_refl _
            · exact Nat.le_trans haw (hmin u hu')
          · refine ⟨w, List.mem_cons_of_mem _ hw, fun u hu => ?_⟩
            rcases List.mem_cons.mp hu with rfl | hu'
            · omega
            · exact hmin u hu'
    rcases hex_min with ⟨w, hw_mem, hw_min⟩
    rcases List.mem_map.mp hw_mem with ⟨kw, _, rfl⟩
    have hy_min : isMinInOrbit (firstReturn π P) (iterFun (firstReturn π P) kw y0) = true := by
      dsimp [isMinInOrbit]; rw [List.all_eq_true]; intro m _
      have heq : iterFun (firstReturn π P) m (iterFun (firstReturn π P) kw y0) =
          iterFun (firstReturn π P) ((m + kw) % p) y0 := by
        rw [← iterFun_add_eq, iterFun_mod_period (firstReturn π P) y0 p hp hper (m + kw)]
      rw [heq]
      exact decide_eq_true (hw_min _ (List.mem_map.mpr ⟨(m + kw) % p,
        List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpM), rfl⟩))
    have hy_Q2 : Q2 (iterFun (firstReturn π P) kw y0) = true := by
      simp [Q2, horb_P kw, hy_min]
    refine ⟨iterFun (firstReturn π P) kw y0, ⟨hy_Q2, kw, rfl⟩, ?_⟩
    rintro z ⟨hz_Q2, kz, rfl⟩
    simp only [Q2, Bool.and_eq_true] at hz_Q2
    have hkz_mod : iterFun (firstReturn π P) kz y0 = iterFun (firstReturn π P) (kz % p) y0 :=
      iterFun_mod_period (firstReturn π P) y0 p hp hper kz
    have hle1 : (iterFun (firstReturn π P) kw y0).val ≤ (iterFun (firstReturn π P) kz y0).val := by
      rw [hkz_mod]
      exact hw_min _ (List.mem_map.mpr ⟨kz % p, List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpM), rfl⟩)
    -- Also z is min in its firstReturn orbit (for all m < M), and kw < M!
    -- Wait: to get z ≤ y, we need `kw` or `kw - kz mod p` < M!
    -- Since p ≤ M and we can take `(kw + p - kz % p) % p < p ≤ M`:
    have hstep : iterFun (firstReturn π P) ((kw + p - kz % p) % p) (iterFun (firstReturn π P) kz y0) =
        iterFun (firstReturn π P) kw y0 := by
      rw [← iterFun_add_eq, iterFun_mod_period (firstReturn π P) y0 p hp hper]
      have hmod_eq : ((kw + p - kz % p) % p + kz) % p = kw % p := by
        have h1 : kz = kz % p + p * (kz / p) := by have := Nat.div_add_mod kz p; omega
        have h2 : (kw + p - kz % p) % p + kz = (kw + p - kz % p) % p + kz % p + p * (kz / p) := by omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_add_mod]
        have hlt : kz % p < p := Nat.mod_lt kz hp
        have h3 : kw + p - kz % p + kz % p = kw + p := by omega
        rw [h3, Nat.add_mod_right]
      rw [hmod_eq, ← iterFun_mod_period (firstReturn π P) y0 p hp hper kw]
    have hle2 : (iterFun (firstReturn π P) kz y0).val ≤ (iterFun (firstReturn π P) kw y0).val := by
      rw [← hstep]
      have hlt_M : (kw + p - kz % p) % p < M := Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpM
      exact of_decide_eq_true (List.all_eq_true.mp hz_Q2.2 _ (List.mem_range.mpr hlt_M))
    exact Fin.ext (Nat.le_antisymm hle2 hle1)
  -- Define φ : Q1 → Q2 and ψ : Q2 → Q1
  let φ : Fin M → Fin M := fun x =>
    if hx : Q1 x = true then
      let k0 := Classical.choose (hQ1_hit x hx)
      let y0 := iterFun π k0 x
      Classical.choose (hfr_min y0 (Classical.choose_spec (hQ1_hit x hx)).2)
    else x
  let ψ : Fin M → Fin M := fun y =>
    Classical.choose (orbit_min_exists_unique π πInv h1 y)
  have hφ_Q2 : ∀ x, Q1 x = true → Q2 (φ x) = true ∧ ∃ m, iterFun π m x = φ x := by
    intro x hx
    simp only [φ, hx, ↓reduceDIte]
    let k0 := Classical.choose (hQ1_hit x hx)
    have hk0 := (Classical.choose_spec (hQ1_hit x hx)).2
    have hspec := (Classical.choose_spec (hfr_min (iterFun π k0 x) hk0)).1
    have horb := (firstReturn_orbit_iff π πInv h1 h2 P (iterFun π k0 x) hk0 _).mp hspec.2
    rcases horb.2 with ⟨m, hm⟩
    exact ⟨hspec.1, m + k0, by rw [iterFun_add_eq, hm]⟩
  have hψ_Q1 : ∀ y, Q2 y = true → Q1 (ψ y) = true ∧ ∃ m, iterFun π m (ψ y) = y := by
    intro y hy
    simp only [Q2, Bool.and_eq_true] at hy
    have hspec := (Classical.choose_spec (orbit_min_exists_unique π πInv h1 y)).1
    rcases iterFun_orbit_symm π πInv h1 y (ψ y) (Classical.choose hspec.2) (Classical.choose_spec hspec.2) with ⟨m, hm⟩
    have hnot : (List.range M).all (fun k => !P (iterFun π k (ψ y))) = false := by
      rw [Bool.eq_false_iff]; intro hall
      rcases exists_period_of_bij π πInv h1 (ψ y) with ⟨p, hp, hpM, hper⟩
      have hmp := List.all_eq_true.mp hall (m % p) (List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpM))
      have heq : iterFun π (m % p) (ψ y) = y := by
        rw [← iterFun_mod_period π (ψ y) p hp hper m, hm]
      rw [heq, hy.1] at hmp; cases hmp
    have hspec1 : isMinInOrbit π (ψ y) = true := hspec.1
    exact ⟨by simp [Q1, hspec1, hnot], m, hm⟩
  have hψφ : ∀ x, Q1 x = true → ψ (φ x) = x := by
    intro x hx
    rcases hφ_Q2 x hx with ⟨_, m, hm⟩
    have hx_min : isMinInOrbit π x = true := (Bool.and_eq_true _ _ |>.mp hx).1
    have hspec := (Classical.choose_spec (orbit_min_exists_unique π πInv h1 (φ x))).1
    have huniq := (Classical.choose_spec (orbit_min_exists_unique π πInv h1 (φ x))).2
    rcases iterFun_orbit_symm π πInv h1 x (φ x) m hm with ⟨m', hm'⟩
    have h1' := huniq x ⟨hx_min, m', hm'⟩
    have h2' := huniq (ψ (φ x)) hspec
    exact h2'.trans h1'.symm
  have hφψ : ∀ y, Q2 y = true → φ (ψ y) = y := by
    intro y hy
    rcases hψ_Q1 y hy with ⟨hx_Q1, m, hm⟩
    rcases hφ_Q2 (ψ y) hx_Q1 with ⟨hy'_Q2, m', hm'⟩
    -- Both y and φ(ψ y) are in the π-orbit of ψ y, and both have Q2 = true!
    -- So φ(ψ y) is in the firstReturn-orbit of y!
    have hy_P : P y = true := (Bool.and_eq_true _ _ |>.mp hy).1
    have hy'_P : P (φ (ψ y)) = true := (Bool.and_eq_true _ _ |>.mp hy'_Q2).1
    rcases iterFun_orbit_symm π πInv h1 (ψ y) y m hm with ⟨my, hmy⟩
    have hsame : ∃ k, iterFun π k y = φ (ψ y) := ⟨m' + my, by rw [iterFun_add_eq, hmy, hm']⟩
    have hfr_same := (firstReturn_orbit_iff π πInv h1 h2 P y hy_P (φ (ψ y))).mpr ⟨hy'_P, hsame⟩
    have huniq := (Classical.choose_spec (hfr_min y hy_P)).2
    exact (huniq (φ (ψ y)) ⟨hy'_Q2, hfr_same⟩).trans (huniq y ⟨hy, 0, rfl⟩).symm
  have hle1 : L1.length ≤ L2.length := by
    have hnd : (L1.map φ).Nodup := nodup_map_on φ (nodup_filter _ (List.nodup_finRange M))
      (fun a ha b hb heq => by
        rw [← hψφ a (List.mem_filter.mp ha).2, ← hψφ b (List.mem_filter.mp hb).2, heq])
    have hsub : ∀ y ∈ L1.map φ, y ∈ L2 := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (hφ_Q2 x (List.mem_filter.mp hx).2).1⟩
    have := nodup_length_le_of_subset hnd hsub
    rwa [List.length_map] at this
  have hle2 : L2.length ≤ L1.length := by
    have hnd : (L2.map ψ).Nodup := nodup_map_on ψ (nodup_filter _ (List.nodup_finRange M))
      (fun a ha b hb heq => by
        rw [← hφψ a (List.mem_filter.mp ha).2, ← hφψ b (List.mem_filter.mp hb).2, heq])
    have hsub : ∀ x ∈ L2.map ψ, x ∈ L1 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _, (hψ_Q1 y (List.mem_filter.mp hy).2).1⟩
    have := nodup_length_le_of_subset hnd hsub
    rwa [List.length_map] at this
  exact Nat.le_antisymm hle1 hle2

def comp6 (f g : Fin 6 → Fin 6) (x : Fin 6) : Fin 6 := f (g x)

def swap01 (x : Fin 6) : Fin 6 :=
  if x == 0 then 1 else if x == 1 then 0 else x

def swap23 (x : Fin 6) : Fin 6 :=
  if x == 2 then 3 else if x == 3 then 2 else x

def swap45 (x : Fin 6) : Fin 6 :=
  if x == 4 then 5 else if x == 5 then 4 else x

def applyParitySwaps6 (pa pb pc : Bool) (x : Fin 6) : Fin 6 :=
  let x1 := if pa then swap01 x else x
  let x2 := if pb then swap23 x1 else x1
  if pc then swap45 x2 else x2

def ivert6 (x : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => ⟨2, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 4 => ⟨1, by decide⟩
  | 3 => ⟨5, by decide⟩
  | _ => ⟨3, by decide⟩

def cycPos6 (x : Fin 6) : Nat :=
  match x.val with
  | 0 => 0
  | 5 => 1
  | 3 => 2
  | 1 => 3
  | 4 => 4
  | _ => 5

def chordsCross6 (a b c d : Fin 6) : Bool :=
  let p1 := min (cycPos6 a) (cycPos6 b)
  let q1 := max (cycPos6 a) (cycPos6 b)
  let p2 := min (cycPos6 c) (cycPos6 d)
  let q2 := max (cycPos6 c) (cycPos6 d)
  (p1 < p2 && p2 < q1 && q1 < q2) || (p2 < p1 && p1 < q2 && q2 < q1)

def isNonCrossing6 (M : Fin 6 → Fin 6) : Bool :=
  (List.finRange 6).all (fun a =>
    (List.finRange 6).all (fun c =>
      !chordsCross6 a (M a) c (M c)))

def fpfInvol6List : List (Fin 6 → Fin 6) :=
  let mk (a0 a1 a2 a3 a4 a5 : Fin 6) : Fin 6 → Fin 6 := fun x =>
    match x.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5
  [ mk 1 0 3 2 5 4,
    mk 1 0 4 5 2 3,
    mk 1 0 5 4 3 2,
    mk 2 3 0 1 5 4,
    mk 2 4 0 5 1 3,
    mk 2 5 0 4 3 1,
    mk 3 2 1 0 5 4,
    mk 3 4 5 0 1 2,
    mk 3 5 4 0 2 1,
    mk 4 2 1 5 0 3,
    mk 4 3 5 1 0 2,
    mk 4 5 3 2 0 1,
    mk 5 2 1 4 3 0,
    mk 5 3 4 1 2 0,
    mk 5 4 3 2 1 0 ]

theorem braid_six_port_parity_aux :
    fpfInvol6List.all (fun M =>
      if !isNonCrossing6 M then true
      else
        [false, true].all (fun pa =>
          [false, true].all (fun pb =>
            [false, true].all (fun pc =>
              if (!pa && M 0 != 1) || (!pb && M 2 != 3) || (!pc && M 4 != 5) then true
              else
                let τ := applyParitySwaps6 pa pb pc
                let M' := comp6 τ (comp6 M τ)
                decide (orbitCount (comp6 M ivert6) % 4 == orbitCount (comp6 M' ivert6) % 4))))) = true := by
  decide

end MO513798
