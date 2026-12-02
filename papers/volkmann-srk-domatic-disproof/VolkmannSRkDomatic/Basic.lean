/-
  VolkmannSRkDomatic/Basic.lean
  Core definitions of finite simple digraphs, complement digraphs,
  regularity, signed Roman k-dominating functions (SRkDFs),
  signed Roman k-dominating families (SRkD families), and general
  upper bounds (Volkmann 2016, Theorems 2.1, 2.8-divisibility, and 3.1).
  Pure Lean 4.36.0, zero external dependencies.
-/

namespace VolkmannSRkDomatic

/-- A finite simple digraph on a finite vertex type `V`, enumerated without
    duplicates by `verts`. `arc u v = true` represents the directed arc `(u, v)`. -/
structure SimpleDigraph (V : Type) where
  verts : List V
  verts_nodup : verts.Nodup
  verts_mem : ∀ v : V, v ∈ verts
  arc : V → V → Bool
  loopless : ∀ v : V, arc v v = false

namespace SimpleDigraph

variable {V : Type} [DecidableEq V]

def order (D : SimpleDigraph V) : Nat := D.verts.length

def inNeighbors (D : SimpleDigraph V) (v : V) : List V :=
  D.verts.filter (fun u => D.arc u v)

def outNeighbors (D : SimpleDigraph V) (v : V) : List V :=
  D.verts.filter (fun w => D.arc v w)

def closedInNeighbors (D : SimpleDigraph V) (v : V) : List V :=
  D.verts.filter (fun u => decide (u = v) || D.arc u v)

def inDeg (D : SimpleDigraph V) (v : V) : Nat :=
  (D.inNeighbors v).length

def outDeg (D : SimpleDigraph V) (v : V) : Nat :=
  (D.outNeighbors v).length

def IsRegular (D : SimpleDigraph V) (δ : Nat) : Prop :=
  ∀ v : V, D.inDeg v = δ ∧ D.outDeg v = δ

/-- Complement digraph `D̄`: for distinct `u, v`, `(u, v) ∈ A(D̄)` iff `(u, v) ∉ A(D)`. -/
def complement (D : SimpleDigraph V) : SimpleDigraph V where
  verts := D.verts
  verts_nodup := D.verts_nodup
  verts_mem := D.verts_mem
  arc u v := decide (u ≠ v) && !(D.arc u v)
  loopless v := by simp

@[simp] theorem complement_order (D : SimpleDigraph V) :
    D.complement.order = D.order := rfl

end SimpleDigraph

/-- Integer sum of a list of integers. -/
def intSum : List Int → Int
  | [] => 0
  | x :: xs => x + intSum xs

@[simp] theorem intSum_nil : intSum [] = 0 := rfl
@[simp] theorem intSum_cons (x : Int) (xs : List Int) :
    intSum (x :: xs) = x + intSum xs := rfl

theorem intSum_append (l1 l2 : List Int) :
    intSum (l1 ++ l2) = intSum l1 + intSum l2 := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem intSum_map_const {α : Type} (l : List α) (c : Int) :
    intSum (l.map (fun _ => c)) = (l.length : Int) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, intSum_cons, List.length_cons, ih]
    rw [Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul]
    omega

theorem intSum_map_add {α : Type} (l : List α) (f g : α → Int) :
    intSum (l.map (fun x => f x + g x)) = intSum (l.map f) + intSum (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, intSum_cons, ih]
    omega

theorem intSum_map_le {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x ≤ g x) :
    intSum (l.map f) ≤ intSum (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, intSum_cons]
    have hx : f x ≤ g x := h x (by simp)
    have hxs : intSum (xs.map f) ≤ intSum (xs.map g) :=
      ih (fun y hy => h y (by simp [hy]))
    omega

theorem intSum_map_eq {α : Type} (l : List α) (f g : α → Int)
    (h : ∀ x ∈ l, f x = g x) :
    intSum (l.map f) = intSum (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, intSum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem intSum_filter_eq_ite {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    intSum ((l.filter p).map f) = intSum (l.map (fun x => if p x then f x else 0)) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, ih]

theorem intSum_swap {α β : Type} (la : List α) (lb : List β) (F : α → β → Int) :
    intSum (la.map (fun a => intSum (lb.map (fun b => F a b)))) =
    intSum (lb.map (fun b => intSum (la.map (fun a => F a b)))) := by
  induction la with
  | nil =>
    simp only [List.map_nil, intSum_nil]
    rw [intSum_map_const]
    omega
  | cons a as ih =>
    simp only [List.map_cons, intSum_cons]
    rw [ih, ← intSum_map_add]

theorem intSum_filter_add_not {α : Type} (l : List α) (p : α → Bool) (f : α → Int) :
    intSum ((l.filter p).map f) + intSum ((l.filter (fun x => !p x)).map f) =
    intSum (l.map f) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

theorem length_filter_eq_of_nodup_mem {α : Type} [DecidableEq α]
    (l : List α) (hn : l.Nodup) (v : α) (hv : v ∈ l) :
    (l.filter (fun u => decide (u = v))).length = 1 := by
  induction l with
  | nil => cases hv
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simp only [List.mem_cons] at hv
    by_cases hxv : x = v
    · subst hxv
      have hzero : (xs.filter (fun u => decide (u = x))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro u hu
        simp only [decide_eq_true_eq]
        intro hux
        subst hux
        exact hn.1 hu
      simp [hzero]
    · have hv' : v ∈ xs := hv.resolve_left (Ne.symm hxv)
      simp [hxv, ih hn.2 hv']

theorem intSum_filter_eq_of_nodup_mem {α : Type} [DecidableEq α]
    (l : List α) (hn : l.Nodup) (v : α) (hv : v ∈ l) (f : α → Int) :
    intSum ((l.filter (fun u => decide (u = v))).map f) = f v := by
  induction l with
  | nil => cases hv
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simp only [List.mem_cons] at hv
    by_cases hxv : x = v
    · subst hxv
      have hnil : xs.filter (fun u => decide (u = x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        simp only [decide_eq_true_eq]
        intro hux
        subst hux
        exact hn.1 hu
      simp [hnil]
    · have hv' : v ∈ xs := hv.resolve_left (Ne.symm hxv)
      simp [hxv, ih hn.2 hv']

theorem length_filter_or_disjoint {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ l, !(p x && q x) = true) :
    (l.filter (fun x => p x || q x)).length =
    (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hdisj x (by simp)
    have hxs := ih (fun y hy => hdisj y (by simp [hy]))
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

theorem intSum_filter_or_disjoint {α : Type} (l : List α) (p q : α → Bool) (f : α → Int)
    (hdisj : ∀ x ∈ l, !(p x && q x) = true) :
    intSum ((l.filter (fun x => p x || q x)).map f) =
    intSum ((l.filter p).map f) + intSum ((l.filter q).map f) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hdisj x (by simp)
    have hxs := ih (fun y hy => hdisj y (by simp [hy]))
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

namespace SimpleDigraph

variable {V : Type} [DecidableEq V]

theorem closedInNeighbors_length (D : SimpleDigraph V) (v : V) :
    (D.closedInNeighbors v).length = D.inDeg v + 1 := by
  unfold closedInNeighbors inDeg inNeighbors
  rw [length_filter_or_disjoint]
  · rw [length_filter_eq_of_nodup_mem D.verts D.verts_nodup v (D.verts_mem v)]
    omega
  · intro x _
    by_cases hxv : x = v
    · subst hxv; simp [D.loopless]
    · simp [hxv]

theorem closedInNeighbors_sum (D : SimpleDigraph V) (v : V) (f : V → Int) :
    intSum ((D.closedInNeighbors v).map f) = f v + intSum ((D.inNeighbors v).map f) := by
  unfold closedInNeighbors inNeighbors
  rw [intSum_filter_or_disjoint]
  · rw [intSum_filter_eq_of_nodup_mem D.verts D.verts_nodup v (D.verts_mem v) f]
  · intro x _
    by_cases hxv : x = v
    · subst hxv; simp [D.loopless]
    · simp [hxv]

theorem complement_closedInNeighbors_sum (D : SimpleDigraph V) (v : V) (f : V → Int) :
    intSum ((D.complement.closedInNeighbors v).map f) + intSum ((D.inNeighbors v).map f) =
    intSum (D.verts.map f) := by
  have hpred : ∀ u : V, (decide (u = v) || (decide (u ≠ v) && !D.arc u v)) = !D.arc u v := by
    intro u
    by_cases huv : u = v
    · subst huv; simp [D.loopless]
    · simp [huv]
  have hfilt : D.complement.closedInNeighbors v = D.verts.filter (fun u => !D.arc u v) := by
    unfold closedInNeighbors complement
    simp only
    congr 1
    funext u
    exact hpred u
  rw [hfilt]
  unfold inNeighbors
  have h := intSum_filter_add_not D.verts (fun u => D.arc u v) f
  omega

theorem complement_inDeg_add (D : SimpleDigraph V) (v : V) :
    D.complement.inDeg v + D.inDeg v + 1 = D.order := by
  have h1 := D.complement.closedInNeighbors_length v
  have hpred : ∀ u : V, (decide (u = v) || (decide (u ≠ v) && !D.arc u v)) = !D.arc u v := by
    intro u
    by_cases huv : u = v
    · subst huv; simp [D.loopless]
    · simp [huv]
  have hfilt : D.complement.closedInNeighbors v = D.verts.filter (fun u => !D.arc u v) := by
    unfold closedInNeighbors complement
    simp only
    congr 1
    funext u
    exact hpred u
  rw [hfilt] at h1
  have h2 := length_filter_add_not D.verts (fun u => D.arc u v)
  unfold inDeg inNeighbors order at *
  omega

theorem complement_outDeg_add (D : SimpleDigraph V) (v : V) :
    D.complement.outDeg v + D.outDeg v + 1 = D.order := by
  have hpred : ∀ w : V, (decide (v = w) || (decide (v ≠ w) && !D.arc v w)) = !D.arc v w := by
    intro w
    by_cases hvw : v = w
    · subst hvw; simp [D.loopless]
    · simp [hvw]
  have hdisj : ∀ w ∈ D.verts, !(decide (v = w) && (decide (v ≠ w) && !D.arc v w)) = true := by
    intro w _
    by_cases hvw : v = w
    · subst hvw; simp
    · simp [hvw]
  have hlen := length_filter_or_disjoint D.verts
    (fun w => decide (v = w)) (fun w => decide (v ≠ w) && !D.arc v w) hdisj
  have hfilt : D.verts.filter (fun w => decide (v = w) || (decide (v ≠ w) && !D.arc v w)) =
      D.verts.filter (fun w => !D.arc v w) := by
    congr 1; funext w; exact hpred w
  rw [hfilt] at hlen
  have heq : (D.verts.filter (fun w => decide (v = w))).length = 1 := by
    have hsw : (fun w : V => decide (v = w)) = (fun w : V => decide (w = v)) := by
      funext w; by_cases h : v = w <;> simp [h, eq_comm]
    rw [hsw]
    exact length_filter_eq_of_nodup_mem D.verts D.verts_nodup v (D.verts_mem v)
  have h2 := length_filter_add_not D.verts (fun w => D.arc v w)
  unfold outDeg outNeighbors complement order at *
  simp only at *
  omega

theorem complement_isRegular (D : SimpleDigraph V) {δ : Nat} (hreg : D.IsRegular δ) :
    D.complement.IsRegular (D.order - 1 - δ) := by
  intro v
  have hin := D.complement_inDeg_add v
  have hout := D.complement_outDeg_add v
  have hv := hreg v
  omega

end SimpleDigraph

/-- A signed Roman `k`-dominating function (SRkDF) on a digraph `D`
    (Volkmann 2016, Section 1, pp. 445–446). -/
def IsSRkDF {V : Type} [DecidableEq V] (D : SimpleDigraph V) (k : Nat) (f : V → Int) : Prop :=
  (∀ v : V, f v = -1 ∨ f v = 1 ∨ f v = 2) ∧
  (∀ v : V, intSum ((D.closedInNeighbors v).map f) ≥ (k : Int)) ∧
  (∀ u : V, f u = -1 → ∃ w : V, D.arc w u = true ∧ f w = 2)

/-- A signed Roman `k`-dominating family (SRkD family) on `D`: a list of pairwise
    distinct SRkDFs whose pointwise sum at every vertex is at most `k`. -/
def IsSRkDFamily {V : Type} [DecidableEq V] (D : SimpleDigraph V) (k : Nat)
    (fs : List (V → Int)) : Prop :=
  fs.Pairwise (· ≠ ·) ∧
  (∀ f ∈ fs, IsSRkDF D k f) ∧
  (∀ v : V, intSum (fs.map (fun f => f v)) ≤ (k : Int))

/-- `d_{sR}^k(D) ≥ d`. -/
def HasDomaticAtLeast {V : Type} [DecidableEq V] (D : SimpleDigraph V) (k d : Nat) : Prop :=
  ∃ fs : List (V → Int), fs.length = d ∧ IsSRkDFamily D k fs

/-- `d_{sR}^k(D) = d`: there exists an SRkD family of size `d`, and no SRkD family
    has size exceeding `d`. -/
def HasDomaticExact {V : Type} [DecidableEq V] (D : SimpleDigraph V) (k d : Nat) : Prop :=
  HasDomaticAtLeast D k d ∧ ∀ fs : List (V → Int), IsSRkDFamily D k fs → fs.length ≤ d

/-- Volkmann (2016), Theorem 2.1: for every vertex `v` and every SRkD family `fs`
    with `k ≥ 1`, `|fs| ≤ d^-(v) + 1`. -/
theorem domatic_le_inDeg_succ {V : Type} [DecidableEq V]
    (D : SimpleDigraph V) {k : Nat} (hk : 1 ≤ k) (v : V)
    (fs : List (V → Int)) (hfam : IsSRkDFamily D k fs) :
    fs.length ≤ D.inDeg v + 1 := by
  have h1 : (fs.length : Int) * (k : Int) ≤
      intSum (fs.map (fun f => intSum ((D.closedInNeighbors v).map f))) := by
    rw [← intSum_map_const fs (k : Int)]
    exact intSum_map_le fs (fun _ => (k : Int)) (fun f => intSum ((D.closedInNeighbors v).map f))
      (fun f hf => (hfam.2.1 f hf).2.1 v)
  have h2 : intSum (fs.map (fun f => intSum ((D.closedInNeighbors v).map f))) =
      intSum ((D.closedInNeighbors v).map (fun x => intSum (fs.map (fun f => f x)))) :=
    intSum_swap fs (D.closedInNeighbors v) (fun f x => f x)
  have h3 : intSum ((D.closedInNeighbors v).map (fun x => intSum (fs.map (fun f => f x)))) ≤
      ((D.closedInNeighbors v).length : Int) * (k : Int) := by
    rw [← intSum_map_const (D.closedInNeighbors v) (k : Int)]
    exact intSum_map_le (D.closedInNeighbors v)
      (fun x => intSum (fs.map (fun f => f x))) (fun _ => (k : Int))
      (fun x _ => hfam.2.2 x)
  have hlen := D.closedInNeighbors_length v
  have hmul : (fs.length : Int) * (k : Int) ≤ ((D.inDeg v + 1 : Nat) : Int) * (k : Int) := by
    rw [← hlen]; omega
  have hmul_nat : fs.length * k ≤ (D.inDeg v + 1) * k := by omega
  exact Nat.le_of_mul_le_mul_right hmul_nat (by omega)

/-- Volkmann (2016), Theorem 3.1: `d_{sR}^k(D) + d_{sR}^k(D̄) ≤ n + 1` for any nonempty
    digraph `D` and `k ≥ 1`. -/
theorem nordhaus_gaddum_upper {V : Type} [DecidableEq V]
    (D : SimpleDigraph V) {k : Nat} (hk : 1 ≤ k)
    (v0 : V) (fs gs : List (V → Int))
    (hfam : IsSRkDFamily D k fs) (hgam : IsSRkDFamily D.complement k gs) :
    fs.length + gs.length ≤ D.order + 1 := by
  have h1 := domatic_le_inDeg_succ D hk v0 fs hfam
  have h2 := domatic_le_inDeg_succ D.complement hk v0 gs hgam
  have h3 := D.complement_inDeg_add v0
  omega

/-- Divisibility consequence of Volkmann (2016), Theorem 2.8: if `D` is `δ`-regular
    and admits an SRkD family of size `δ + 1`, then `(δ + 1) ∣ k * n`. -/
theorem tight_family_divisibility {V : Type} [DecidableEq V]
    (D : SimpleDigraph V) {k δ : Nat} (hreg : D.IsRegular δ)
    (fs : List (V → Int)) (hfam : IsSRkDFamily D k fs) (hsize : fs.length = δ + 1) :
    (δ + 1) ∣ k * D.order := by
  have hne : fs ≠ [] := by intro h; rw [h] at hsize; simp at hsize
  cases hfs : fs with
  | nil => exact absurd hfs hne
  | cons f0 rest =>
    have hlower : ∀ f ∈ fs, (k : Int) * (D.order : Int) ≤
        ((δ + 1 : Nat) : Int) * intSum (D.verts.map f) := by
      intro f hf
      have hsum_ge : (D.order : Int) * (k : Int) ≤
          intSum (D.verts.map (fun v => intSum ((D.closedInNeighbors v).map f))) := by
        unfold SimpleDigraph.order
        rw [← intSum_map_const D.verts (k : Int)]
        exact intSum_map_le D.verts (fun _ => (k : Int))
          (fun v => intSum ((D.closedInNeighbors v).map f))
          (fun v _ => (hfam.2.1 f hf).2.1 v)
      have hdouble : intSum (D.verts.map (fun v => intSum ((D.closedInNeighbors v).map f))) =
          intSum (D.verts.map (fun v => intSum (D.verts.map (fun u =>
            if decide (u = v) || D.arc u v then f u else 0)))) := by
        apply intSum_map_eq
        intro v _
        exact intSum_filter_eq_ite D.verts (fun u => decide (u = v) || D.arc u v) f
      have hswap := intSum_swap D.verts D.verts
        (fun v u => if decide (u = v) || D.arc u v then f u else 0)
      have hinner : ∀ u ∈ D.verts,
          intSum (D.verts.map (fun v => if decide (u = v) || D.arc u v then f u else 0)) =
          ((δ + 1 : Nat) : Int) * f u := by
        intro u _
        rw [← intSum_filter_eq_ite D.verts (fun v => decide (u = v) || D.arc u v) (fun _ => f u)]
        rw [intSum_map_const]
        have hdisj : ∀ x ∈ D.verts, !(decide (u = x) && D.arc u x) = true := by
          intro x _
          by_cases hux : u = x
          · subst hux; simp [D.loopless]
          · simp [hux]
        rw [length_filter_or_disjoint D.verts (fun x => decide (u = x)) (fun x => D.arc u x) hdisj]
        have heq : (D.verts.filter (fun x => decide (u = x))).length = 1 := by
          have hsw : (fun x : V => decide (u = x)) = (fun x : V => decide (x = u)) := by
            funext x; by_cases h : u = x <;> simp [h, eq_comm]
          rw [hsw]
          exact length_filter_eq_of_nodup_mem D.verts D.verts_nodup u (D.verts_mem u)
        have hout : (D.verts.filter (fun x => D.arc u x)).length = δ := (hreg u).2
        rw [heq, hout]
        have : (1 + δ : Nat) = δ + 1 := by omega
        rw [this]
      have htotal : intSum (D.verts.map (fun u => ((δ + 1 : Nat) : Int) * f u)) =
          ((δ + 1 : Nat) : Int) * intSum (D.verts.map f) := by
        clear hsum_ge hdouble hswap hinner
        induction D.verts with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, intSum_cons, ih]
          rw [Int.mul_add]
      rw [hdouble, hswap, intSum_map_eq D.verts _ _ hinner, htotal] at hsum_ge
      rw [Int.mul_comm] at hsum_ge
      exact hsum_ge
    have hupper : intSum (fs.map (fun f => intSum (D.verts.map f))) ≤ (k : Int) * (D.order : Int) := by
      rw [intSum_swap]
      unfold SimpleDigraph.order
      rw [Int.mul_comm, ← intSum_map_const D.verts (k : Int)]
      exact intSum_map_le D.verts (fun v => intSum (fs.map (fun f => f v))) (fun _ => (k : Int))
        (fun v _ => hfam.2.2 v)
    have hfactor : intSum (fs.map (fun f => ((δ + 1 : Nat) : Int) * intSum (D.verts.map f))) =
        ((δ + 1 : Nat) : Int) * intSum (fs.map (fun f => intSum (D.verts.map f))) := by
      clear hlower hupper hfs hne hsize hfam
      induction fs with
      | nil => simp
      | cons f rest' ih =>
        simp only [List.map_cons, intSum_cons, ih]
        rw [Int.mul_add]
    have hrest_lower : (rest.length : Int) * ((k : Int) * (D.order : Int)) ≤
        intSum (rest.map (fun f => ((δ + 1 : Nat) : Int) * intSum (D.verts.map f))) := by
      rw [← intSum_map_const rest ((k : Int) * (D.order : Int))]
      exact intSum_map_le rest _ _ (fun f hf => hlower f (by rw [hfs]; simp [hf]))
    have hf0_lower : (k : Int) * (D.order : Int) ≤
        ((δ + 1 : Nat) : Int) * intSum (D.verts.map f0) := hlower f0 (by rw [hfs]; simp)
    have hmul_upper : intSum (fs.map (fun f => ((δ + 1 : Nat) : Int) * intSum (D.verts.map f))) ≤
        ((δ + 1 : Nat) : Int) * ((k : Int) * (D.order : Int)) := by
      rw [hfactor]
      exact Int.mul_le_mul_of_nonneg_left hupper (by omega)
    rw [hfs] at hsize hmul_upper
    simp only [List.length_cons, List.map_cons, intSum_cons] at hsize hmul_upper
    have hf0_eq : ((δ + 1 : Nat) : Int) * intSum (D.verts.map f0) = (k : Int) * (D.order : Int) := by
      have hlen_eq : (rest.length : Int) + 1 = ((δ + 1 : Nat) : Int) := by omega
      have hkn : ((δ + 1 : Nat) : Int) * ((k : Int) * (D.order : Int)) =
          (k : Int) * (D.order : Int) + (rest.length : Int) * ((k : Int) * (D.order : Int)) := by
        rw [← hlen_eq, Int.add_mul, Int.one_mul, Int.add_comm]
      omega
    have hw_nonneg : 0 ≤ intSum (D.verts.map f0) := by
      have hkn_nonneg : (0 : Int) ≤ (k : Int) * (D.order : Int) :=
        Int.mul_nonneg (by omega) (by omega)
      by_cases hneg : 0 ≤ intSum (D.verts.map f0)
      · exact hneg
      · have hle : intSum (D.verts.map f0) ≤ -1 := by omega
        have hmul_neg : ((δ + 1 : Nat) : Int) * intSum (D.verts.map f0) ≤
            ((δ + 1 : Nat) : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hle (by omega)
        omega
    refine ⟨(intSum (D.verts.map f0)).toNat, ?_⟩
    have htoNat : ((intSum (D.verts.map f0)).toNat : Int) = intSum (D.verts.map f0) :=
      Int.toNat_of_nonneg hw_nonneg
    have hcast : (((δ + 1) * (intSum (D.verts.map f0)).toNat : Nat) : Int) =
        ((k * D.order : Nat) : Int) := by
      simp only [Int.natCast_mul, htoNat]
      exact hf0_eq
    exact Int.ofNat.inj hcast.symm

end VolkmannSRkDomatic
