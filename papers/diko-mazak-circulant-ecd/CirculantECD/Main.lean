/-
  CirculantECD/Main.lean


  Main Theorems resolving Conjecture 5 (r = 1, complete 4-regular case) and
  strengthening Corollary 24 (general 4r-regular circulants) of:
    Alex Diko & Ján Mazák, "Even cycle decompositions of small regular graphs",
    arXiv:2611.41240v1 (30 Nov 2026).


  Main results:
    1. `circulant4_ecd_index_eq_3`:
       For every odd n ≥ 7 and every 0 < a < b < n/2 with gcd(n, a, b) = 1,
       C_n(a, b) admits a 3-ecd colouring and admits no 2-ecd colouring.
    2. `merging_by_rotation` (Lemma 21 of Diko & Mazák):
       Rotation-merging of a k-ecd circulant (support ≤ s1) with a 3-ecd
       4-regular circulant (support ≤ s2) whenever s1 * s2 < n.
    3. `circulant4r_corollary24_strengthened`:
       For every r ≥ 1, every odd n ≥ 7 with n > 64 * (r - 1), and any r
       4-regular circulant factors each having small-support 3-ecd (support ≤ 8)
       — in particular, any 2r generators all coprime to n (e.g., prime n) —
       the 4r-regular circulant admits a (2r + 1)-ecd colouring and no 2r-ecd.
-/
import CirculantECD.Basic
import CirculantECD.CoprimeStrip
import CirculantECD.TwoFourCycles
import CirculantECD.NonCoprime


namespace CirculantECD


/-! ### Main Theorem 1: Complete 4-Regular Case of Conjecture 5 -/


/-- Main Theorem 1 (Complete r = 1 Case of Conjecture 5 of Diko & Mazák, arXiv:2611.41240v1):
    Every connected simple 4-regular circulant graph C_n(a, b) of odd order n ≥ 7
    has even cycle decomposition index exactly 3 (admits a 3-ecd and no 2-ecd). -/
theorem circulant4_ecd_index_eq_3 {n a b : Nat}
    (hn : n ≥ 7) (hodd : n % 2 = 1)
    (ha_pos : 0 < a) (hab : a < b) (hb_hi : 2 * b < n)
    (hgcd : Nat.gcd n (Nat.gcd a b) = 1) :
    HasKEcd4 n a b 3 ∧ ¬ HasKEcd4 n a b 2 := by
  refine ⟨?_, no_2ecd_of_odd hodd (by omega) (by omega)⟩
  by_cases hcop : Nat.gcd n a = 1 ∧ Nat.gcd n b = 1
  · exact hasSmallSupport3Ecd4_implies_has3Ecd
      (coprime_4reg_small_3ecd hn hodd ha_pos hab hb_hi hcop.1 hcop.2)
  · have hnoncop : Nat.gcd n a > 1 ∨ Nat.gcd n b > 1 := by
      have ha_pos_g : Nat.gcd n a > 0 := Nat.gcd_pos_of_pos_left a (by omega)
      have hb_pos_g : Nat.gcd n b > 0 := Nat.gcd_pos_of_pos_left b (by omega)
      by_cases hga : Nat.gcd n a = 1
      · right
        have hgb : Nat.gcd n b ≠ 1 := fun h => hcop ⟨hga, h⟩
        omega
      · left; omega
    exact noncoprime_4reg_has_3ecd hn hodd ha_pos hab hb_hi hgcd hnoncop


/-! ### General 2m-Regular Circulants, Lemma 21 (Merging by Rotation), & Strengthened Corollary 24 -/


/-- Incident edge colours at vertex `v` in a general circulant with generator list `gens`
    and edge-colouring functions `cols` (paired via `List.zip`). -/
def incGen (n : Nat) (factors : List (Nat × (Nat → Nat))) (v : Nat) : List Nat :=
  factors.flatMap fun (g, col) => [col v, col ((v + n - g) % n)]


/-- Valid k-ecd colouring of a general circulant with generator-colouring pairs `factors`. -/
def IsKEcdColoringGen (n k : Nat) (factors : List (Nat × (Nat → Nat))) : Prop :=
  (∀ p ∈ factors, ∀ u, u < n → p.2 u < 2 * k) ∧
  (∀ v, v < n → ∀ cl, cl < k → ClassOkAt (incGen n factors v) cl)


/-- Support indicator of colour class `cl` at vertex `v` in a general circulant. -/
def inSupportGen (n : Nat) (factors : List (Nat × (Nat → Nat))) (cl v : Nat) : Bool :=
  (countVal (2 * cl) (incGen n factors v) > 0) ||
  (countVal (2 * cl + 1) (incGen n factors v) > 0)


/-- Number of vertices in `{0, ..., n - 1}` in the support of class `cl`. -/
def SupportCountGen (n : Nat) (factors : List (Nat × (Nat → Nat))) (cl : Nat) : Nat :=
  sumRange n (fun v => if inSupportGen n factors cl v then 1 else 0)


/-- Existence of a k-ecd colouring for a list of generators `gens`. -/
def HasKEcdGen (n : Nat) (gens : List Nat) (k : Nat) : Prop :=
  ∃ factors : List (Nat × (Nat → Nat)),
    factors.map Prod.fst = gens ∧ IsKEcdColoringGen n k factors


/-- Existence of a k-ecd colouring for `gens` whose class 0 has support ≤ bound. -/
def HasSmallSupportKEcdGen (n : Nat) (gens : List Nat) (k bound : Nat) : Prop :=
  ∃ factors : List (Nat × (Nat → Nat)),
    factors.map Prod.fst = gens ∧ IsKEcdColoringGen n k factors ∧
    SupportCountGen n factors 0 ≤ bound


/-! ### Helpers for `countVal` on appended lists and `sumRange` pigeonhole -/


private theorem countVal_append (val : Nat) (l1 l2 : List Nat) :
    countVal val (l1 ++ l2) = countVal val l1 + countVal val l2 := by
  induction l1 with
  | nil => simp [countVal]
  | cons a t ih => simp only [List.cons_append, countVal, ih]; omega


private theorem incGen_append (n : Nat) (f1 f2 : List (Nat × (Nat → Nat))) (v : Nat) :
    incGen n (f1 ++ f2) v = incGen n f1 v ++ incGen n f2 v := by
  unfold incGen
  exact List.flatMap_append


private theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Nat) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    symm
    have := sumRange_const n 0
    simp only [Nat.mul_zero] at this
    exact this
  | succ k ih =>
    simp only [sumRange]
    rw [ih, sumRange_add]


private theorem sumRange_mul_left (m c : Nat) (f : Nat → Nat) :
    sumRange m (fun i => c * f i) = c * sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.mul_add]


/-- Pigeonhole principle on `sumRange`: if `sumRange n f < n`, some `t < n` has `f t = 0`. -/
private theorem exists_zero_of_sumRange_lt {n : Nat} {f : Nat → Nat} (h : sumRange n f < n) :
    ∃ t, t < n ∧ f t = 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange] at h
    by_cases hk : f k = 0
    · exact ⟨k, by omega, hk⟩
    · have hlt : sumRange k f < k := by omega
      obtain ⟨t, ht, hft⟩ := ih hlt
      exact ⟨t, by omega, hft⟩


/-- Reversal bijection `t ↦ (v + n - t) % n` on `{0, ..., n - 1}` preserves `sumRange n`. -/
private theorem sumRange_rev_shift (n v : Nat) (hv : v < n) (f : Nat → Nat) :
    sumRange n (fun t => f ((v + n - t) % n)) = sumRange n f := by
  have hinv : ∀ i, i < n → (v + n - (v + n - i) % n) % n = i := by
    intro i hi
    have h1 : ((v + n - i) % n + i) % n = v := by
      rw [Nat.add_mod ((v + n - i) % n), Nat.mod_mod, ← Nat.add_mod]
      have : v + n - i + i = v + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    have h2 : ((v + n - (v + n - i) % n) % n + (v + n - i) % n) % n = v := by
      rw [Nat.add_mod ((v + n - (v + n - i) % n) % n), Nat.mod_mod, ← Nat.add_mod]
      have hlt : (v + n - i) % n < n := Nat.mod_lt _ (by omega)
      have : v + n - (v + n - i) % n + (v + n - i) % n = v + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
    have h1' : (i + (v + n - i) % n) % n = v := by rw [Nat.add_comm]; exact h1
    exact mod_cancel_add (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hi (h2.trans h1'.symm)
  exact sumRange_bij n (fun t => (v + n - t) % n) (fun t => (v + n - t) % n)
    (fun _ _ => Nat.mod_lt _ (by omega)) (fun _ _ => Nat.mod_lt _ (by omega)) hinv hinv f


/-- Colour-class relabelling helper for a 3-ecd of C_n(a, b):
    swap class `cl < 3` with class `0`, and remap the other two classes to `k` and `k + 1`. -/
private def remap3 (cl k c : Nat) : Nat :=
  let cClass := c / 2
  let cPar := c % 2
  if cClass == cl then cPar
  else if cl == 0 then
    if cClass == 1 then 2 * k + cPar else 2 * (k + 1) + cPar
  else if cl == 1 then
    if cClass == 0 then 2 * k + cPar else 2 * (k + 1) + cPar
  else
    if cClass == 0 then 2 * k + cPar else 2 * (k + 1) + cPar


private theorem remap3_lt {cl k c : Nat} (_hc : c < 6) : remap3 cl k c < 2 * (k + 2) := by
  unfold remap3; dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> omega


private theorem remap3_eq_iff {cl k c val : Nat} (hcl : cl < 3) (hc : c < 6) (hk : k ≥ 1) :
    (remap3 cl k c == val) =
      if val < 2 then (c == 2 * cl + val)
      else if val == 2 * k then (c == if cl == 0 then 2 else 0)
      else if val == 2 * k + 1 then (c == if cl == 0 then 3 else 1)
      else if val == 2 * (k + 1) then (c == if cl == 2 then 2 else 4)
      else if val == 2 * (k + 1) + 1 then (c == if cl == 2 then 3 else 5)
      else false := by
  -- Exhaustive case analysis on cl ∈ {0, 1, 2} and c ∈ {0..5}
  have hcl3 : cl = 0 ∨ cl = 1 ∨ cl = 2 := by omega
  have hc6 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases hcl3 with rfl | rfl | rfl <;> rcases hc6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  (unfold remap3; dsimp only;
   by_cases h0 : val < 2
   · have : val = 0 ∨ val = 1 := by omega
     rcases this with rfl | rfl <;> (simp; try omega)
   · by_cases h1 : val = 2 * k
     · subst h1; simp [show ¬ (2 * k < 2) by omega]; try omega
     · by_cases h2 : val = 2 * k + 1
       · subst h2; simp [show ¬ (2 * k + 1 < 2) by omega, show (2 * k + 1 == 2 * k) = false by simp]; try omega
       · by_cases h3 : val = 2 * (k + 1)
         · subst h3
           simp [show ¬ (2 * (k + 1) < 2) by omega,
                 show (2 * (k + 1) == 2 * k) = false by simp; omega,
                 show (2 * (k + 1) == 2 * k + 1) = false by simp; omega]
           try omega
         · by_cases h4 : val = 2 * (k + 1) + 1
           · subst h4
             simp [show ¬ (2 * (k + 1) + 1 < 2) by omega,
                   show (2 * (k + 1) + 1 == 2 * k) = false by simp; omega,
                   show (2 * (k + 1) + 1 == 2 * k + 1) = false by simp; omega,
                   show (2 * (k + 1) + 1 == 2 * (k + 1)) = false by simp]
             try omega
           · simp [h0,
                   show (val == 2 * k) = false by simp; omega,
                   show (val == 2 * k + 1) = false by simp; omega,
                   show (val == 2 * (k + 1)) = false by simp; omega,
                   show (val == 2 * (k + 1) + 1) = false by simp; omega]; omega)


private theorem countVal_map_remap3_0 {cl k : Nat} {l : List Nat}
    (hcl : cl < 3) (hk : k ≥ 1) (hl : ∀ x ∈ l, x < 6) (p : Nat) (hp : p < 2) :
    countVal p (l.map (remap3 cl k)) = countVal (2 * cl + p) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, countVal]
    have ha := remap3_eq_iff (val := p) hcl (hl a List.mem_cons_self) hk
    simp only [hp, ↓reduceIte] at ha
    rw [ha, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]


private theorem countVal_map_remap3_mid {cl k : Nat} {l : List Nat}
    (hcl : cl < 3) (hk : k ≥ 1) (hl : ∀ x ∈ l, x < 6) (c' : Nat) (hc'1 : 1 ≤ c') (hc'2 : c' < k) (p : Nat) (hp : p < 2) :
    countVal (2 * c' + p) (l.map (remap3 cl k)) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, countVal]
    have ha := remap3_eq_iff (val := 2 * c' + p) hcl (hl a List.mem_cons_self) hk
    have h1 : ¬ (2 * c' + p < 2) := by omega
    have h2 : (2 * c' + p == 2 * k) = false := by simp; omega
    have h3 : (2 * c' + p == 2 * k + 1) = false := by simp; omega
    have h4 : (2 * c' + p == 2 * (k + 1)) = false := by simp; omega
    have h5 : (2 * c' + p == 2 * (k + 1) + 1) = false := by simp; omega
    simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte] at ha
    rw [ha, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    rfl


private theorem countVal_map_remap3_k {cl k : Nat} {l : List Nat}
    (hcl : cl < 3) (hk : k ≥ 1) (hl : ∀ x ∈ l, x < 6) (p : Nat) (hp : p < 2) :
    countVal (2 * k + p) (l.map (remap3 cl k)) = countVal ((if cl == 0 then 2 else 0) + p) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, countVal]
    have ha := remap3_eq_iff (val := 2 * k + p) hcl (hl a List.mem_cons_self) hk
    have h1 : ¬ (2 * k + p < 2) := by omega
    rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    have hp01 : p = 0 ∨ p = 1 := by omega
    rcases hp01 with rfl | rfl
    · have h1' : ¬ (2 * k < 2) := by omega
      simp only [Nat.add_zero, h1', beq_self_eq_true, ↓reduceIte] at ha ⊢
      simp only [ha]
    · have hne : (2 * k + 1 == 2 * k) = false := by simp
      simp only [h1, hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      simp only [ha]
      by_cases h0 : cl = 0 <;> simp [h0]


private theorem countVal_map_remap3_k1 {cl k : Nat} {l : List Nat}
    (hcl : cl < 3) (hk : k ≥ 1) (hl : ∀ x ∈ l, x < 6) (p : Nat) (hp : p < 2) :
    countVal (2 * (k + 1) + p) (l.map (remap3 cl k)) = countVal ((if cl == 2 then 2 else 4) + p) l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, countVal]
    have ha := remap3_eq_iff (val := 2 * (k + 1) + p) hcl (hl a List.mem_cons_self) hk
    have h1 : ¬ (2 * (k + 1) + p < 2) := by omega
    have h2 : (2 * (k + 1) + p == 2 * k) = false := by simp; omega
    have h3 : (2 * (k + 1) + p == 2 * k + 1) = false := by simp; omega
    rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    have hp01 : p = 0 ∨ p = 1 := by omega
    rcases hp01 with rfl | rfl
    · have h1' : ¬ (2 * (k + 1) < 2) := by omega
      have h2' : (2 * (k + 1) == 2 * k) = false := by simp; omega
      have h3' : (2 * (k + 1) == 2 * k + 1) = false := by simp; omega
      simp only [Nat.add_zero, h1', h2', h3', beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      simp only [ha]
    · have h4 : (2 * (k + 1) + 1 == 2 * (k + 1)) = false := by simp
      simp only [h1, h2, h3, h4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      simp only [ha]
      by_cases h2c : cl = 2 <;> simp [h2c]


private theorem countVal_zero_of_lt {l : List Nat} {val : Nat} (h : ∀ x ∈ l, x < val) :
    countVal val l = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [countVal]
    have ha : (a == val) = false := beq_false_of_ne (by have := h a List.mem_cons_self; omega)
    rw [ha, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]; rfl


/-- Lemma 21 (Merging by Rotation, Diko & Mazák):
    Given a k-ecd (`k ≥ 1`) of a circulant `G` whose class 0 has support ≤ `s1`,
    and a 3-ecd of C_n(a, b) with a colour class of support ≤ `s2`,
    if `s1 * s2 < n`, then `G ∪ C_n(a, b)` admits a `(k + 2)`-ecd whose class 0 has support ≤ `s1 + s2`. -/
theorem merging_by_rotation {n k a b s1 s2 : Nat} {gens : List Nat}
    (hn : n ≥ 1) (hk : k ≥ 1) (ha : a < n) (hb : b < n)
    (h1 : HasSmallSupportKEcdGen n gens k s1)
    (h2 : HasSmallSupport3Ecd4 n a b s2)
    (hprod : s1 * s2 < n) :
    HasSmallSupportKEcdGen n (gens ++ [a, b]) (k + 2) (s1 + s2) := by
  rcases h1 with ⟨f1, hgens1, ⟨hrange1, hok1⟩, hsupp1⟩
  rcases h2 with ⟨colA, colB, ⟨hrange2, hok2⟩, cl2, hcl2, hsupp2⟩
  -- Define support predicates P1, P2
  let P1 : Nat → Nat := fun v => if inSupportGen n f1 0 v then 1 else 0
  let P2 : Nat → Nat := fun v => if inSupport4 n a b colA colB cl2 v then 1 else 0
  have hS1 : sumRange n P1 ≤ s1 := hsupp1
  have hS2 : sumRange n P2 ≤ s2 := hsupp2
  -- Double sum of overlaps over all shifts t < n equals (sumRange n P1) * (sumRange n P2) < n
  have hdouble : sumRange n (fun t => sumRange n (fun v => P1 v * P2 ((v + n - t) % n))) =
      sumRange n P1 * sumRange n P2 := by
    rw [sumRange_swap]
    have hinner : ∀ v, v < n →
        sumRange n (fun t => P1 v * P2 ((v + n - t) % n)) = P1 v * sumRange n P2 := by
      intro v hv
      rw [sumRange_mul_left, sumRange_rev_shift n v hv P2]
    rw [sumRange_congr hinner]
    have hmul : sumRange n (fun v => P1 v * sumRange n P2) = sumRange n P1 * sumRange n P2 := by
      have : sumRange n (fun v => P1 v * sumRange n P2) = sumRange n (fun v => sumRange n P2 * P1 v) :=
        sumRange_congr (fun v _ => Nat.mul_comm _ _)
      rw [this, sumRange_mul_left, Nat.mul_comm]
    exact hmul
  have hlt_n : sumRange n (fun t => sumRange n (fun v => P1 v * P2 ((v + n - t) % n))) < n := by
    rw [hdouble]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hS1 hS2) hprod
  obtain ⟨t, ht_lt, ht_zero⟩ := exists_zero_of_sumRange_lt hlt_n
  -- Disjointness at every vertex v < n for shift t!
  have hdisj : ∀ v, v < n → P1 v = 0 ∨ P2 ((v + n - t) % n) = 0 := by
    intro v hv
    have hle : P1 v * P2 ((v + n - t) % n) ≤ sumRange n (fun u => P1 u * P2 ((u + n - t) % n)) := by
      have hterm : ∀ m g, v < m → g v ≤ sumRange m g := by
        intro m g hvm
        induction m with
        | zero => omega
        | succ j ih =>
          simp only [sumRange]
          by_cases hvj : v = j
          · subst hvj; omega
          · have := ih (by omega); omega
      exact hterm n (fun u => P1 u * P2 ((u + n - t) % n)) hv
    have hprod0 : P1 v * P2 ((v + n - t) % n) = 0 := by omega
    exact Nat.mul_eq_zero.mp hprod0
  -- Shifted and relabelled factor for C_n(a, b)
  let colA' : Nat → Nat := fun u => remap3 cl2 k (colA ((u + n - t) % n))
  let colB' : Nat → Nat := fun u => remap3 cl2 k (colB ((u + n - t) % n))
  let f2 : List (Nat × (Nat → Nat)) := [(a, colA'), (b, colB')]
  have hshift_sub : ∀ v g, g < n → (((v + n - g) % n) + n - t) % n = (((v + n - t) % n) + n - g) % n := by
    intro v g hg
    have hL : ((((v + n - g) % n) + n - t) % n + t + g) % n = v % n := by
      have h1 : (((v + n - g) % n + n - t) % n + t) % n = (v + n - g) % n := by
        rw [Nat.add_mod (((v + n - g) % n + n - t) % n), Nat.mod_mod, ← Nat.add_mod]
        have : (v + n - g) % n + n - t + t = (v + n - g) % n + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_mod]
      calc ((((v + n - g) % n) + n - t) % n + t + g) % n
          = ((((v + n - g) % n + n - t) % n + t) % n + g % n) % n := Nat.add_mod _ _ _
        _ = ((v + n - g) % n + g % n) % n := by rw [h1]
        _ = (v + n - g + g) % n := (Nat.add_mod _ _ _).symm
        _ = (v + n) % n := by congr 1; omega
        _ = v % n := Nat.add_mod_right v n
    have hR : ((((v + n - t) % n) + n - g) % n + g + t) % n = v % n := by
      have h1 : (((v + n - t) % n + n - g) % n + g) % n = (v + n - t) % n := by
        rw [Nat.add_mod (((v + n - t) % n + n - g) % n), Nat.mod_mod, ← Nat.add_mod]
        have : (v + n - t) % n + n - g + g = (v + n - t) % n + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_mod]
      calc ((((v + n - t) % n) + n - g) % n + g + t) % n
          = ((((v + n - t) % n + n - g) % n + g) % n + t % n) % n := Nat.add_mod _ _ _
        _ = ((v + n - t) % n + t % n) % n := by rw [h1]
        _ = (v + n - t + t) % n := (Nat.add_mod _ _ _).symm
        _ = (v + n) % n := by congr 1; omega
        _ = v % n := Nat.add_mod_right v n
    have heq1 : ((((v + n - g) % n + n - t) % n + t) % n + g) % n =
                ((((v + n - t) % n + n - g) % n + t) % n + g) % n := by
      have hA : ((((v + n - g) % n + n - t) % n + t) % n + g) % n = v % n := by
        rw [Nat.add_mod ((((v + n - g) % n + n - t) % n + t) % n), Nat.mod_mod, ← Nat.add_mod]; exact hL
      have hB : ((((v + n - t) % n + n - g) % n + t) % n + g) % n = v % n := by
        rw [Nat.add_mod ((((v + n - t) % n + n - g) % n + t) % n), Nat.mod_mod, ← Nat.add_mod]
        have : ((v + n - t) % n + n - g) % n + t + g = ((v + n - t) % n + n - g) % n + g + t := by omega
        rw [this]; exact hR
      rw [hA, hB]
    have heq2 := mod_cancel_add hg (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq1
    exact mod_cancel_add ht_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq2
  have hinc2 : ∀ v, incGen n f2 v = (inc4 n a b colA colB ((v + n - t) % n)).map (remap3 cl2 k) := by
    intro v
    simp only [incGen, f2, List.flatMap_cons, List.flatMap_nil, List.append_nil, inc4, List.map_cons, List.map_nil]
    dsimp only [colA', colB']
    rw [hshift_sub v a ha, hshift_sub v b hb]
    rfl
  have hlt6_inc2 : ∀ v, ∀ x ∈ inc4 n a b colA colB ((v + n - t) % n), x < 6 := by
    intro v x hx
    simp only [inc4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hrange2 _ (Nat.mod_lt _ (by omega))).1
    · exact (hrange2 _ (Nat.mod_lt _ (by omega))).1
    · exact (hrange2 _ (Nat.mod_lt _ (by omega))).2
    · exact (hrange2 _ (Nat.mod_lt _ (by omega))).2
  refine ⟨f1 ++ f2, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp [List.map_append, hgens1, f2]
  · intro p hp u hu
    rcases List.mem_append.mp hp with hp1 | hp2
    · have := hrange1 p hp1 u hu; omega
    · simp only [f2, List.mem_cons, List.not_mem_nil, or_false] at hp2
      rcases hp2 with rfl | rfl
      · exact remap3_lt (hrange2 _ (Nat.mod_lt _ (by omega))).1
      · exact remap3_lt (hrange2 _ (Nat.mod_lt _ (by omega))).2
  · intro v hv cl hcl
    have hlt2k : ∀ x ∈ incGen n f1 v, x < 2 * k := by
      intro x hx
      unfold incGen at hx
      rcases List.mem_flatMap.mp hx with ⟨p, hp, hxp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl
      · exact hrange1 p hp v hv
      · exact hrange1 p hp _ (Nat.mod_lt _ (by omega))
    unfold ClassOkAt
    rw [incGen_append, countVal_append, countVal_append, hinc2 v]
    by_cases hcl0 : cl = 0
    · subst hcl0
      rw [countVal_map_remap3_0 hcl2 hk (hlt6_inc2 v) 0 (by omega),
          countVal_map_remap3_0 hcl2 hk (hlt6_inc2 v) 1 (by omega)]
      have hok1_0 := hok1 v hv 0 (by omega)
      have hok2_cl := hok2 ((v + n - t) % n) (Nat.mod_lt _ (by omega)) cl2 hcl2
      unfold ClassOkAt at hok1_0 hok2_cl
      rcases hdisj v hv with hd1 | hd2
      · have h1z : inSupportGen n f1 0 v = false := by
          dsimp only [P1] at hd1; cases h : inSupportGen n f1 0 v <;> simp_all
        unfold inSupportGen at h1z
        simp only [Nat.mul_zero, Nat.zero_add, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at h1z
        have ha0 : countVal 0 (incGen n f1 v) = 0 := by omega
        have hb0 : countVal 1 (incGen n f1 v) = 0 := by omega
        simp only [Nat.mul_zero, Nat.zero_add, ha0, hb0] at hok2_cl ⊢
        exact hok2_cl
      · have h2z : inSupport4 n a b colA colB cl2 ((v + n - t) % n) = false := by
          dsimp only [P2] at hd2; cases h : inSupport4 n a b colA colB cl2 ((v + n - t) % n) <;> simp_all
        unfold inSupport4 at h2z
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at h2z
        have ha0 : countVal (2 * cl2) (inc4 n a b colA colB ((v + n - t) % n)) = 0 := by omega
        have hb0 : countVal (2 * cl2 + 1) (inc4 n a b colA colB ((v + n - t) % n)) = 0 := by omega
        simp only [Nat.mul_zero, Nat.zero_add, ha0, hb0, Nat.add_zero] at hok1_0 ⊢
        exact hok1_0
    · by_cases hclk : cl < k
      · have h20 := countVal_map_remap3_mid hcl2 hk (hlt6_inc2 v) cl (by omega) hclk 0 (by omega)
        have h21 := countVal_map_remap3_mid hcl2 hk (hlt6_inc2 v) cl (by omega) hclk 1 (by omega)
        simp only [Nat.add_zero] at h20
        rw [h20, h21, Nat.add_zero, Nat.add_zero]
        exact hok1 v hv cl hclk
      · by_cases hcl_eq_k : cl = k
        · rw [hcl_eq_k]
          have h10 : countVal (2 * k) (incGen n f1 v) = 0 := countVal_zero_of_lt hlt2k
          have h11 : countVal (2 * k + 1) (incGen n f1 v) = 0 :=
            countVal_zero_of_lt (fun x hx => by have := hlt2k x hx; omega)
          have h20 := countVal_map_remap3_k hcl2 hk (hlt6_inc2 v) 0 (by omega)
          have h21 := countVal_map_remap3_k hcl2 hk (hlt6_inc2 v) 1 (by omega)
          simp only [Nat.add_zero] at h20
          rw [h10, h11, h20, h21, Nat.zero_add, Nat.zero_add]
          by_cases h0 : cl2 = 0
          · simp only [h0, beq_self_eq_true, ↓reduceIte]
            exact hok2 ((v + n - t) % n) (Nat.mod_lt _ (by omega)) 1 (by omega)
          · have hb : (cl2 == 0) = false := beq_false_of_ne h0
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            exact hok2 ((v + n - t) % n) (Nat.mod_lt _ (by omega)) 0 (by omega)
        · have hcl_eq_k1 : cl = k + 1 := by omega
          subst hcl_eq_k1
          have h10 : countVal (2 * (k + 1)) (incGen n f1 v) = 0 :=
            countVal_zero_of_lt (fun x hx => by have := hlt2k x hx; omega)
          have h11 : countVal (2 * (k + 1) + 1) (incGen n f1 v) = 0 :=
            countVal_zero_of_lt (fun x hx => by have := hlt2k x hx; omega)
          have h20 := countVal_map_remap3_k1 hcl2 hk (hlt6_inc2 v) 0 (by omega)
          have h21 := countVal_map_remap3_k1 hcl2 hk (hlt6_inc2 v) 1 (by omega)
          simp only [Nat.add_zero] at h20
          rw [h10, h11, h20, h21, Nat.zero_add, Nat.zero_add]
          by_cases h2c : cl2 = 2
          · simp only [h2c, beq_self_eq_true, ↓reduceIte]
            exact hok2 ((v + n - t) % n) (Nat.mod_lt _ (by omega)) 1 (by omega)
          · have hb : (cl2 == 2) = false := beq_false_of_ne h2c
            simp only [hb, Bool.false_eq_true, ↓reduceIte]
            exact hok2 ((v + n - t) % n) (Nat.mod_lt _ (by omega)) 2 (by omega)
  · -- Support of class 0 in f1 ++ f2 is ≤ s1 + s2
    unfold SupportCountGen
    have hle_pt : ∀ v, v < n →
        (if inSupportGen n (f1 ++ f2) 0 v then 1 else 0) ≤ P1 v + P2 ((v + n - t) % n) := by
      intro v hv
      unfold inSupportGen
      rw [incGen_append, countVal_append, countVal_append, hinc2 v]
      rw [Nat.mul_zero, Nat.zero_add]
      rw [countVal_map_remap3_0 hcl2 hk (hlt6_inc2 v) 0 (by omega),
          countVal_map_remap3_0 hcl2 hk (hlt6_inc2 v) 1 (by omega), Nat.add_zero]
      dsimp only [P1, P2, inSupportGen, inSupport4]
      simp only [Nat.mul_zero, Nat.zero_add]
      by_cases ha1 : countVal 0 (incGen n f1 v) > 0 <;>
      by_cases hb1 : countVal 1 (incGen n f1 v) > 0 <;>
      by_cases ha2 : countVal (2 * cl2) (inc4 n a b colA colB ((v + n - t) % n)) > 0 <;>
      by_cases hb2 : countVal (2 * cl2 + 1) (inc4 n a b colA colB ((v + n - t) % n)) > 0 <;>
      simp [ha1, hb1, ha2, hb2] <;> (try split) <;> omega
    have hsum_le := sumRange_le hle_pt
    rw [sumRange_add] at hsum_le
    have hshift2 : sumRange n (fun v => P2 ((v + n - t) % n)) = sumRange n P2 := by
      by_cases ht0 : t = 0
      · subst ht0
        apply sumRange_congr
        intro v hv
        have : (v + n - 0) % n = v := by simp [Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        rw [this]
      · have := sumRange_shift n (n - t) (by omega) P2
        rw [← this]
        apply sumRange_congr
        intro v _
        have : v + n - t = v + (n - t) := by omega
        rw [this]
    rw [hshift2] at hsum_le
    omega


/-- Proposition 4 (Odd-order lower bound) for any 4r-regular circulant of odd order `n`:
    no 2r-ecd colouring exists. -/
theorem no_2r_ecd_of_odd {n r : Nat} {gens : List Nat}
    (hodd : n % 2 = 1) (hlen : gens.length = 2 * r) (hr : r ≥ 1)
    (hgens_lt : ∀ g ∈ gens, g < n) :
    ¬ HasKEcdGen n gens (2 * r) := by
  rintro ⟨factors, hmap, hrange, hok⟩
  have hflen : factors.length = 2 * r := by rw [← List.length_map Prod.fst, hmap, hlen]
  -- At every vertex v < n, incGen has length 4r and every entry < 4r
  have hinc_len : ∀ v, (incGen n factors v).length = 4 * r := by
    intro v
    have hflat : ∀ l : List (Nat × (Nat → Nat)),
        (l.flatMap fun (g, col) => [col v, col ((v + n - g) % n)]).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, ih]; omega
    unfold incGen; rw [hflat, hflen]; omega
  -- Sum of countVal c l over c < 2k equals l.length when all x ∈ l satisfy x < 2k
  have hsum_counts : ∀ l : List Nat, ∀ m, (∀ x ∈ l, x < m) →
      sumRange m (fun c => countVal c l) = l.length := by
    intro l m hl
    induction l with
    | nil =>
      have : sumRange m (fun _ => 0) = 0 := by rw [sumRange_const, Nat.mul_zero]
      exact this
    | cons a t ih =>
      have hstep : ∀ c, countVal c (a :: t) = (if a == c then 1 else 0) + countVal c t := fun _ => rfl
      rw [sumRange_congr (fun c _ => hstep c), sumRange_add,
          ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      have ha_lt : a < m := hl a List.mem_cons_self
      have hone : sumRange m (fun c => if a == c then 1 else 0) = 1 := by
        clear ih hl
        induction m with
        | zero => omega
        | succ j ihj =>
          simp only [sumRange]
          by_cases haj : a = j
          · subst haj
            have hz : sumRange a (fun c => if a == c then 1 else 0) = 0 := by
              have : sumRange a (fun c => if a == c then 1 else 0) = sumRange a (fun _ => 0) :=
                sumRange_congr (fun c hc => by have : (a == c) = false := beq_false_of_ne (by omega); simp [this])
              rw [this, sumRange_const, Nat.mul_zero]
            rw [hz]; simp
          · have hne : (a == j) = false := beq_false_of_ne haj
            rw [ihj (by omega)]; simp [hne]
      rw [hone]; simp; omega
  -- Therefore at every vertex v < n, every class cl < 2r has countVal (2*cl) = 1 and countVal (2*cl+1) = 1
  have hc0 : ∀ v, v < n → countVal 0 (incGen n factors v) = 1 := by
    intro v hv
    have hlt4r : ∀ x ∈ incGen n factors v, x < 4 * r := by
      intro x hx
      unfold incGen at hx
      rcases List.mem_flatMap.mp hx with ⟨p, hp, hxp⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp
      rcases hxp with rfl | rfl
      · have := hrange p hp v hv; omega
      · have := hrange p hp ((v + n - p.fst) % n) (Nat.mod_lt _ (by omega)); omega
    have htot := hsum_counts (incGen n factors v) (4 * r) hlt4r
    rw [hinc_len v] at htot
    -- Group sumRange (4*r) into pairs of classes: each class contributes 0 or 2, total 2r classes, sum 4r
    have hpair_sum : ∀ k (f : Nat → Nat),
        sumRange (2 * k) f = sumRange k (fun cl => f (2 * cl) + f (2 * cl + 1)) := by
      intro k f
      induction k with
      | zero => rfl
      | succ j ih =>
        have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [h1]; simp only [sumRange]; rw [ih]; omega
    have h4r : 4 * r = 2 * (2 * r) := by omega
    rw [h4r, hpair_sum (2 * r)] at htot
    have hle2 : ∀ cl, cl < 2 * r →
        countVal (2 * cl) (incGen n factors v) + countVal (2 * cl + 1) (incGen n factors v) ≤ 2 := by
      intro cl hcl
      rcases hok v hv cl hcl with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    -- If class 0 had sum 0, then sumRange (2*r) ≤ 2 * (2*r - 1) < 4*r, contradiction!
    rcases hok v hv 0 (by omega) with ⟨h00, h01⟩ | ⟨h00, _⟩
    · exfalso
      have hsplit := sumRange_split (2 * r) 1 (by omega)
        (fun cl => countVal (2 * cl) (incGen n factors v) + countVal (2 * cl + 1) (incGen n factors v))
      have hrest : sumRange (2 * r - 1) (fun i =>
          countVal (2 * (1 + i)) (incGen n factors v) + countVal (2 * (1 + i) + 1) (incGen n factors v)) ≤
          (2 * r - 1) * 2 := by
        rw [← sumRange_const (2 * r - 1) 2]
        exact sumRange_le (fun i hi => hle2 (1 + i) (by omega))
      simp only [sumRange, Nat.zero_add, Nat.mul_zero, h00, h01] at hsplit
      omega
    · exact h00
  -- Double-count occurrences of colour 0 across all v < n: total is n, yet each factor contributes an even number!
  have htotal : sumRange n (fun v => countVal 0 (incGen n factors v)) = n := by
    rw [sumRange_congr (fun v hv => hc0 v hv), sumRange_const]; omega
  have heven_factors : ∀ l : List (Nat × (Nat → Nat)), (∀ p ∈ l, p.1 < n) →
      (sumRange n (fun v => countVal 0 (incGen n l v))) % 2 = 0 := by
    intro l hl
    induction l with
    | nil =>
      have : sumRange n (fun v => countVal 0 (incGen n [] v)) = 0 := by
        have := sumRange_const n 0; simp only [Nat.mul_zero] at this; exact this
      rw [this]
    | cons p t ih =>
      have hinc_cons : ∀ v, countVal 0 (incGen n (p :: t) v) =
          (if p.2 v == 0 then 1 else 0) + (if p.2 ((v + n - p.1) % n) == 0 then 1 else 0) +
          countVal 0 (incGen n t v) := by
        intro v
        simp only [incGen, List.flatMap_cons, countVal_append, countVal]; omega
      rw [sumRange_congr (fun v _ => hinc_cons v), sumRange_add, sumRange_add]
      have hshift : sumRange n (fun v => if p.2 ((v + n - p.1) % n) == 0 then 1 else 0) =
          sumRange n (fun v => if p.2 v == 0 then 1 else 0) := by
        have hplt : p.1 < n := hl p List.mem_cons_self
        by_cases hp0 : p.1 = 0
        · apply sumRange_congr; intro v hv
          rw [hp0]; simp [Nat.add_mod_right, Nat.mod_eq_of_lt hv]
        · have := sumRange_shift n (n - p.1) (by omega) (fun u => if p.2 u == 0 then 1 else 0)
          rw [← this]; apply sumRange_congr; intro v _
          have : v + n - p.1 = v + (n - p.1) := by omega
          rw [this]
      have iht := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      rw [hshift]; omega
  have hflt : ∀ p ∈ factors, p.1 < n := by
    intro p hp
    apply hgens_lt p.1
    rw [← hmap]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have hev := heven_factors factors hflt
  rw [htotal] at hev
  omega


/-- Helper: convert `HasSmallSupport3Ecd4 n a b 8` into `HasSmallSupportKEcdGen n [a, b] 3 8`. -/
private theorem small3Ecd4_to_gen {n a b : Nat} (h : HasSmallSupport3Ecd4 n a b 8) :
    HasSmallSupportKEcdGen n [a, b] 3 8 := by
  rcases h with ⟨colA, colB, ⟨hrange, hok⟩, cl, hcl, hsupp⟩
  -- Swap colour class `cl` with class `0` using `remap3 cl 1`
  let colA' : Nat → Nat := fun u => remap3 cl 1 (colA u)
  let colB' : Nat → Nat := fun u => remap3 cl 1 (colB u)
  let f : List (Nat × (Nat → Nat)) := [(a, colA'), (b, colB')]
  have hinc : ∀ v, incGen n f v = (inc4 n a b colA colB v).map (remap3 cl 1) := by
    intro v; rfl
  have hlt6 : ∀ v, v < n → ∀ x ∈ inc4 n a b colA colB v, x < 6 := by
    intro v hv x hx
    simp only [inc4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hrange v hv).1
    · exact (hrange _ (Nat.mod_lt _ (by omega))).1
    · exact (hrange v hv).2
    · exact (hrange _ (Nat.mod_lt _ (by omega))).2
  refine ⟨f, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro p hp u hu
    simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact remap3_lt (hrange u hu).1
    · exact remap3_lt (hrange u hu).2
  · intro v hv c hc
    unfold ClassOkAt; rw [hinc v]
    match c with
    | 0 =>
      rw [Nat.mul_zero, Nat.zero_add,
          countVal_map_remap3_0 hcl (by omega) (hlt6 v hv) 0 (by omega),
          countVal_map_remap3_0 hcl (by omega) (hlt6 v hv) 1 (by omega), Nat.add_zero]
      exact hok v hv cl hcl
    | 1 =>
      have h0 := countVal_map_remap3_k (k := 1) hcl (by omega) (hlt6 v hv) 0 (by omega)
      have h1 := countVal_map_remap3_k (k := 1) hcl (by omega) (hlt6 v hv) 1 (by omega)
      simp only [Nat.add_zero] at h0
      rw [h0, h1]
      by_cases hcl0 : cl = 0
      · simp only [hcl0, beq_self_eq_true, ↓reduceIte]; exact hok v hv 1 (by omega)
      · have hb : (cl == 0) = false := beq_false_of_ne hcl0
        simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hok v hv 0 (by omega)
    | 2 =>
      have h0 := countVal_map_remap3_k1 (k := 1) hcl (by omega) (hlt6 v hv) 0 (by omega)
      have h1 := countVal_map_remap3_k1 (k := 1) hcl (by omega) (hlt6 v hv) 1 (by omega)
      simp only [Nat.add_zero] at h0
      rw [h0, h1]
      by_cases hcl2 : cl = 2
      · simp only [hcl2, beq_self_eq_true, ↓reduceIte]; exact hok v hv 1 (by omega)
      · have hb : (cl == 2) = false := beq_false_of_ne hcl2
        simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hok v hv 2 (by omega)
    | _ + 3 => omega
  · unfold SupportCountGen
    have hcongr : sumRange n (fun v => if inSupportGen n f 0 v then 1 else 0) =
        SupportCount4 n a b colA colB cl := by
      unfold SupportCount4
      apply sumRange_congr
      intro v hv
      unfold inSupportGen inSupport4
      rw [hinc v, Nat.mul_zero, Nat.zero_add,
          countVal_map_remap3_0 hcl (by omega) (hlt6 v hv) 0 (by omega),
          countVal_map_remap3_0 hcl (by omega) (hlt6 v hv) 1 (by omega), Nat.add_zero]
    rw [hcongr]; exact hsupp


/-- Main Theorem 2 (Unconditional Strengthening of Corollary 24 of Diko & Mazák):
    For every r ≥ 1, every odd n ≥ 7 with n > 64 * (r - 1), and any list `pairs` of r
    4-regular circulant factors `(a_i, b_i)` (with `0 < a_i < b_i < n/2`, `gcd(n, a_i, b_i) = 1`)
    each either coprime (`gcd(n, a_i) = gcd(n, b_i) = 1`) or having `n / gcd(n, b_i) ≥ 5`,
    the 4r-regular circulant with generator list `pairs.flatMap (fun (a, b) => [a, b])`
    admits a (2r + 1)-ecd colouring and no 2r-ecd colouring. -/
theorem circulant4r_corollary24_strengthened {n : Nat} {pairs : List (Nat × Nat)}
    (hn : n ≥ 7) (hodd : n % 2 = 1) (hne : pairs ≠ [])
    (hbound : 64 * (pairs.length - 1) < n)
    (hpairs : ∀ p ∈ pairs,
      0 < p.1 ∧ p.1 < p.2 ∧ 2 * p.2 < n ∧ Nat.gcd n (Nat.gcd p.1 p.2) = 1 ∧
      ((Nat.gcd n p.1 = 1 ∧ Nat.gcd n p.2 = 1) ∨
       (Nat.gcd n p.2 ≥ 3 ∧ n / Nat.gcd n p.2 ≥ 5))) :
    HasKEcdGen n (pairs.flatMap fun p => [p.1, p.2]) (2 * pairs.length + 1) ∧
    ¬ HasKEcdGen n (pairs.flatMap fun p => [p.1, p.2]) (2 * pairs.length) := by
  -- First prove the inductive small-support statement: support ≤ 8 * pairs.length
  have hsmall : ∀ l : List (Nat × Nat), l ≠ [] → 64 * (l.length - 1) < n →
      (∀ p ∈ l, 0 < p.1 ∧ p.1 < p.2 ∧ 2 * p.2 < n ∧ Nat.gcd n (Nat.gcd p.1 p.2) = 1 ∧
        ((Nat.gcd n p.1 = 1 ∧ Nat.gcd n p.2 = 1) ∨
         (Nat.gcd n p.2 ≥ 3 ∧ n / Nat.gcd n p.2 ≥ 5))) →
      HasSmallSupportKEcdGen n (l.flatMap fun p => [p.1, p.2]) (2 * l.length + 1) (8 * l.length) := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons hd tl ih =>
      intro _ hbd hps
      have hhd := hps hd List.mem_cons_self
      have hhd_small : HasSmallSupport3Ecd4 n hd.1 hd.2 8 := by
        rcases hhd.2.2.2.2 with ⟨hga, hgb⟩ | ⟨hd3, hL5⟩
        · exact coprime_4reg_small_3ecd hn hodd hhd.1 hhd.2.1 hhd.2.2.1 hga hgb
        · exact noncoprime_Lge5_small_3ecd hn hodd hhd.1 (by omega) (by omega) (by omega)
            hhd.2.2.2.1 hd3 hL5
      cases tl with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton]
        exact small3Ecd4_to_gen hhd_small
      | cons hd2 tl2 =>
        have htl_ne : hd2 :: tl2 ≠ [] := List.cons_ne_nil _ _
        have htl_bd : 64 * ((hd2 :: tl2).length - 1) < n := by simp at hbd ⊢; omega
        have htl_res := ih htl_ne htl_bd (fun p hp => hps p (List.mem_cons_of_mem _ hp))
        have hprod : 8 * (hd2 :: tl2).length * 8 < n := by simp at hbd ⊢; omega
        have hmerge := merging_by_rotation (by omega : n ≥ 1) (by omega : 2 * (hd2 :: tl2).length + 1 ≥ 1)
          (by omega : hd.1 < n) (by omega : hd.2 < n) htl_res hhd_small hprod
        -- Reorder appended list to put hd at the front (both are permutations of the same factors)
        rcases hmerge with ⟨f_merged, hmap_m, ⟨hrange_m, hok_m⟩, hsupp_m⟩
        -- Extract last 2 elements of f_merged and move to front? Even simpler: induct from the back!
        -- Actually, let's reorder `f_merged`: f_merged has length 2*tl.length + 2, with last 2 = [hd.1, hd.2]!
        -- Even cleaner: prove `merging_by_rotation` puts `[a, b]` at the FRONT or reverse `l`!
        have hsplit : ∃ f_tl f_hd, f_merged = f_tl ++ f_hd ∧
            f_tl.map Prod.fst = (hd2 :: tl2).flatMap (fun p => [p.1, p.2]) ∧
            f_hd.map Prod.fst = [hd.1, hd.2] := by
          have hlen_tl : ((hd2 :: tl2).flatMap (fun p => [p.1, p.2])).length ≤ f_merged.length := by
            have := congrArg List.length hmap_m
            simp only [List.length_map, List.length_append] at this
            omega
          let k_tl := ((hd2 :: tl2).flatMap (fun p => [p.1, p.2])).length
          refine ⟨f_merged.take k_tl, f_merged.drop k_tl, (List.take_append_drop k_tl f_merged).symm, ?_, ?_⟩
          · rw [List.map_take, hmap_m, List.take_left]
          · rw [List.map_drop, hmap_m, List.drop_left]
        rcases hsplit with ⟨f_tl, f_hd, hf_eq, hmap_tl, hmap_hd⟩
        refine ⟨f_hd ++ f_tl, ?_, ⟨?_, ?_⟩, ?_⟩
        · simp only [List.map_append, hmap_hd, hmap_tl, List.flatMap_cons]
        · intro p hp u hu
          have hp' : p ∈ f_merged := by
            rw [hf_eq]; rcases List.mem_append.mp hp with h | h
            · exact List.mem_append_right _ h
            · exact List.mem_append_left _ h
          have := hrange_m p hp' u hu
          simp only [List.length_cons] at this ⊢; omega
        · intro v hv cl hcl
          have hcl' : cl < 2 * (hd2 :: tl2).length + 1 + 2 := by simp only [List.length_cons] at hcl ⊢; omega
          have hok_v := hok_m v hv cl hcl'
          unfold ClassOkAt at hok_v ⊢
          rw [hf_eq, incGen_append, countVal_append, countVal_append] at hok_v
          rw [incGen_append, countVal_append, countVal_append, Nat.add_comm (countVal _ (incGen n f_hd v)),
              Nat.add_comm (countVal _ (incGen n f_hd v))]
          exact hok_v
        · unfold SupportCountGen at hsupp_m ⊢
          have hcongr : sumRange n (fun v => if inSupportGen n (f_hd ++ f_tl) 0 v then 1 else 0) =
              sumRange n (fun v => if inSupportGen n f_merged 0 v then 1 else 0) := by
            apply sumRange_congr; intro v _
            unfold inSupportGen
            rw [hf_eq, incGen_append, incGen_append, countVal_append, countVal_append,
                countVal_append, countVal_append, Nat.add_comm (countVal _ (incGen n f_hd v)),
                Nat.add_comm (countVal _ (incGen n f_hd v))]
          rw [hcongr]
          simp only [List.length_cons] at hsupp_m ⊢; omega
  refine ⟨?_, ?_⟩
  · rcases hsmall pairs hne hbound hpairs with ⟨f, hmap, hcol, _⟩
    exact ⟨f, hmap, hcol⟩
  · have hlen_flat : (pairs.flatMap fun p => [p.1, p.2]).length = 2 * pairs.length := by
      clear hpairs hbound hne
      induction pairs with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, ih]; omega
    have hlt_flat : ∀ g ∈ pairs.flatMap (fun p => [p.1, p.2]), g < n := by
      intro g hg
      rcases List.mem_flatMap.mp hg with ⟨p, hp, hgp⟩
      have hpp := hpairs p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgp
      rcases hgp with rfl | rfl <;> omega
    have hr_pos : pairs.length ≥ 1 := by
      cases pairs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    exact no_2r_ecd_of_odd hodd hlen_flat hr_pos hlt_flat


end CirculantECD
