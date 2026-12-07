import QutritCore

open scoped BigOperators Matrix InnerProductSpace

namespace QutritWernerHolevo

set_option maxRecDepth 4096
set_option maxHeartbeats 0

/-! Root-coordinate certificate for the two cubic trace invariants of
the complexified qutrit adjoint.  Only actual infinitesimal invariance
equations are assumed; the classification is proved by exact elimination. -/

def slBasisEntry : ℕ → ℕ → ℕ → ℤ
  | 0, 0, 1 => 1
  | 1, 1, 0 => 1
  | 2, 1, 2 => 1
  | 3, 2, 1 => 1
  | 4, 0, 2 => 1
  | 5, 2, 0 => 1
  | 6, 0, 0 => 1
  | 6, 1, 1 => (-1)
  | 7, 1, 1 => 1
  | 7, 2, 2 => (-1)
  | _, _, _ => 0

def slAd : ℕ → ℕ → ℕ → ℤ
  | 0, 1, 6 => 1
  | 0, 2, 4 => 1
  | 0, 5, 3 => (-1)
  | 0, 6, 0 => (-2)
  | 0, 7, 0 => 1
  | 1, 0, 6 => (-1)
  | 1, 3, 5 => (-1)
  | 1, 4, 2 => 1
  | 1, 6, 1 => 2
  | 1, 7, 1 => (-1)
  | 2, 0, 4 => (-1)
  | 2, 3, 7 => 1
  | 2, 5, 1 => 1
  | 2, 6, 2 => 1
  | 2, 7, 2 => (-2)
  | 3, 1, 5 => 1
  | 3, 2, 7 => (-1)
  | 3, 4, 0 => (-1)
  | 3, 6, 3 => (-1)
  | 3, 7, 3 => 2
  | 4, 1, 2 => (-1)
  | 4, 3, 0 => 1
  | 4, 5, 6 => 1
  | 4, 5, 7 => 1
  | 4, 6, 4 => (-1)
  | 4, 7, 4 => (-1)
  | 5, 0, 3 => 1
  | 5, 2, 1 => (-1)
  | 5, 4, 6 => (-1)
  | 5, 4, 7 => (-1)
  | 5, 6, 5 => 1
  | 5, 7, 5 => 1
  | 6, 0, 0 => 2
  | 6, 1, 1 => (-2)
  | 6, 2, 2 => (-1)
  | 6, 3, 3 => 1
  | 6, 4, 4 => 1
  | 6, 5, 5 => (-1)
  | 7, 0, 0 => (-1)
  | 7, 1, 1 => 1
  | 7, 2, 2 => 2
  | 7, 3, 3 => (-2)
  | 7, 4, 4 => 1
  | 7, 5, 5 => (-1)
  | _, _, _ => 0

def slWeight : ℕ → ℕ → ℤ
  | 0, 0 => 2
  | 1, 0 => (-1)
  | 0, 1 => (-2)
  | 1, 1 => 1
  | 0, 2 => (-1)
  | 1, 2 => 2
  | 0, 3 => 1
  | 1, 3 => (-2)
  | 0, 4 => 1
  | 1, 4 => 1
  | 0, 5 => (-1)
  | 1, 5 => (-1)
  | _, _ => 0

def slTraceF : ℕ → ℕ → ℕ → ℤ
  | 0, 1, 6 => 1
  | 0, 2, 5 => 1
  | 0, 6, 1 => (-1)
  | 0, 7, 1 => 1
  | 1, 0, 6 => (-1)
  | 1, 0, 7 => 1
  | 1, 4, 3 => 1
  | 1, 6, 0 => 1
  | 2, 3, 6 => (-1)
  | 2, 3, 7 => 1
  | 2, 5, 0 => 1
  | 2, 7, 3 => (-1)
  | 3, 1, 4 => 1
  | 3, 2, 7 => (-1)
  | 3, 6, 2 => (-1)
  | 3, 7, 2 => 1
  | 4, 3, 1 => 1
  | 4, 5, 6 => 1
  | 4, 7, 5 => (-1)
  | 5, 0, 2 => 1
  | 5, 4, 7 => (-1)
  | 5, 6, 4 => 1
  | 6, 0, 1 => 1
  | 6, 1, 0 => (-1)
  | 6, 2, 3 => (-1)
  | 6, 4, 5 => 1
  | 6, 6, 7 => 1
  | 6, 7, 6 => 1
  | 6, 7, 7 => (-1)
  | 7, 1, 0 => 1
  | 7, 2, 3 => 1
  | 7, 3, 2 => (-1)
  | 7, 5, 4 => (-1)
  | 7, 6, 6 => 1
  | 7, 6, 7 => (-1)
  | 7, 7, 6 => (-1)
  | _, _, _ => 0

theorem sl_commutator_table (r b : Fin 8) :
    ∀ i j : Fin 3,
      sumN 3 (fun l => slBasisEntry r.val i.val l * slBasisEntry b.val l j.val -
        slBasisEntry b.val i.val l * slBasisEntry r.val l j.val) =
      sumN 8 (fun a => slAd r.val b.val a * slBasisEntry a i.val j.val) := by
  fin_cases r <;> fin_cases b <;> decide

theorem sl_trace_table (a b : Fin 8) :
    ∀ c : Fin 8, slTraceF a.val b.val c.val =
      sumN 3 (fun i => sumN 3 (fun j => sumN 3 (fun k =>
        slBasisEntry a.val i j * slBasisEntry b.val j k * slBasisEntry c.val k i))) := by
  fin_cases a <;> fin_cases b <;> decide

theorem sl_cartan_table (k : Fin 2) (b : Fin 8) :
    ∀ a : Fin 8, slAd (k.val+6) b.val a.val =
      if a=b then slWeight k.val b.val else 0 := by
  fin_cases k <;> fin_cases b <;> decide

def slWeightSum (k : ℕ) (a b c : Fin 8) : ℤ :=
  slWeight k a.val + slWeight k b.val + slWeight k c.val

def slDeriv (T : Fin 8 → Fin 8 → Fin 8 → ℂ) (r : Fin 4) (a b c : Fin 8) : ℂ :=
  (∑ j : Fin 8, (slAd r.val a.val j.val:ℂ)*T j b c) +
  (∑ j : Fin 8, (slAd r.val b.val j.val:ℂ)*T a j c) +
  (∑ j : Fin 8, (slAd r.val c.val j.val:ℂ)*T a b j)

theorem sl_trace_weight_support (a b c : Fin 8) :
    (slWeightSum 0 a b c ≠ 0 ∨ slWeightSum 1 a b c ≠ 0) →
      slTraceF a.val b.val c.val=0 ∧ slTraceF a.val c.val b.val=0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

def slZeroTriples : List (Fin 8 × Fin 8 × Fin 8) :=
  [(0,1,6),(0,1,7),(0,2,5),(0,5,2),(0,6,1),(0,7,1),(1,0,6),(1,0,7),(1,3,4),(1,4,3),(1,6,0),(1,7,0),(2,0,5),(2,3,6),(2,3,7),(2,5,0),(2,6,3),(2,7,3),(3,1,4),(3,2,6),(3,2,7),(3,4,1),(3,6,2),(3,7,2),(4,1,3),(4,3,1),(4,5,6),(4,5,7),(4,6,5),(4,7,5),(5,0,2),(5,2,0),(5,4,6),(5,4,7),(5,6,4),(5,7,4),(6,0,1),(6,1,0),(6,2,3),(6,3,2),(6,4,5),(6,5,4),(6,6,6),(6,6,7),(6,7,6),(6,7,7),(7,0,1),(7,1,0),(7,2,3),(7,3,2),(7,4,5),(7,5,4),(7,6,6),(7,6,7),(7,7,6),(7,7,7)]

/-- Exact list of zero-weight triples. -/
theorem sl_zero_weight_cases (a b c : Fin 8) :
    slWeightSum 0 a b c=0 ∧ slWeightSum 1 a b c=0 →
      (a,b,c) ∈ slZeroTriples := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Every trilinear coefficient tensor invariant under the two Cartan
directions and four simple root directions lies in the span of
Tr(ABC) and Tr(ACB).  The 56 weight-zero coordinates are determined by
two entries, with the elimination replayed over the complex numbers. -/
theorem sl_cubic_invariant_classification
    (T : Fin 8 → Fin 8 → Fin 8 → ℂ)
    (hcartan : ∀ k : Fin 2, ∀ a b c : Fin 8,
      (slWeightSum k.val a b c:ℂ)*T a b c=0)
    (hroot : ∀ r : Fin 4, ∀ a b c : Fin 8, slDeriv T r a b c=0) :
    ∀ a b c : Fin 8,
      T a b c = (slTraceF a.val b.val c.val:ℂ)*T 0 2 5 +
        (slTraceF a.val c.val b.val:ℂ)*T 0 5 2 := by
  have hE0 : 1 * T 0 1 6 + 1 * T 0 6 1 = 0 := by
    have h := hroot 0 0 1 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE1 : 1 * T 1 0 6 + 1 * T 6 0 1 = 0 := by
    have h := hroot 0 1 0 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE3 : 1 * T 1 4 3 + 1 * T 6 2 3 = 0 := by
    have h := hroot 0 1 2 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE6 : (-1) * T 1 3 4 + 1 * T 6 5 4 = 0 := by
    have h := hroot 0 1 5 4
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE7 : (-2) * T 1 0 6 + (-2) * T 1 6 0 + 1 * T 6 6 6 = 0 := by
    have h := hroot 0 1 6 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE8 : (-2) * T 1 0 7 + 1 * T 1 6 0 + 1 * T 6 6 7 = 0 := by
    have h := hroot 0 1 6 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE10 : 1 * T 1 0 7 + 1 * T 1 7 0 + 1 * T 6 7 7 = 0 := by
    have h := hroot 0 1 7 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE11 : 1 * T 2 6 3 + 1 * T 4 1 3 = 0 := by
    have h := hroot 0 2 1 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE12 : 1 * T 2 3 6 + 1 * T 4 3 1 = 0 := by
    have h := hroot 0 2 3 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE13 : (-1) * T 2 3 6 + (-2) * T 2 5 0 + 1 * T 4 5 6 = 0 := by
    have h := hroot 0 2 5 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE14 : (-1) * T 2 3 7 + 1 * T 2 5 0 + 1 * T 4 5 7 = 0 := by
    have h := hroot 0 2 5 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE15 : (-2) * T 2 0 5 + (-1) * T 2 6 3 + 1 * T 4 6 5 = 0 := by
    have h := hroot 0 2 6 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE16 : 1 * T 2 0 5 + (-1) * T 2 7 3 + 1 * T 4 7 5 = 0 := by
    have h := hroot 0 2 7 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE18 : 1 * T 3 2 6 + 1 * T 3 4 1 = 0 := by
    have h := hroot 0 3 2 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE19 : (-1) * T 4 1 3 + 1 * T 4 6 5 = 0 := by
    have h := hroot 0 4 1 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE20 : (-1) * T 4 3 1 + 1 * T 4 5 6 = 0 := by
    have h := hroot 0 4 5 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE21 : (-1) * T 3 1 4 + 1 * T 5 6 4 = 0 := by
    have h := hroot 0 5 1 4
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE22 : (-1) * T 3 2 6 + (-2) * T 5 2 0 + 1 * T 5 4 6 = 0 := by
    have h := hroot 0 5 2 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE23 : (-1) * T 3 2 7 + 1 * T 5 2 0 + 1 * T 5 4 7 = 0 := by
    have h := hroot 0 5 2 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE25 : (-1) * T 3 6 2 + (-2) * T 5 0 2 + 1 * T 5 6 4 = 0 := by
    have h := hroot 0 5 6 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE26 : (-1) * T 3 7 2 + 1 * T 5 0 2 + 1 * T 5 7 4 = 0 := by
    have h := hroot 0 5 7 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE27 : (-2) * T 0 1 6 + (-2) * T 6 1 0 + 1 * T 6 6 6 = 0 := by
    have h := hroot 0 6 1 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE28 : (-2) * T 0 1 7 + 1 * T 6 1 0 + 1 * T 6 6 7 = 0 := by
    have h := hroot 0 6 1 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE29 : (-2) * T 0 2 5 + (-1) * T 6 2 3 + 1 * T 6 4 5 = 0 := by
    have h := hroot 0 6 2 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE30 : (-2) * T 0 5 2 + (-1) * T 6 3 2 + 1 * T 6 5 4 = 0 := by
    have h := hroot 0 6 5 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE32 : (-2) * T 0 7 1 + 1 * T 6 0 1 + 1 * T 6 7 6 = 0 := by
    have h := hroot 0 6 7 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE36 : 1 * T 0 5 2 + (-1) * T 7 3 2 + 1 * T 7 5 4 = 0 := by
    have h := hroot 0 7 5 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE37 : 1 * T 0 6 1 + (-2) * T 7 0 1 + 1 * T 7 6 6 = 0 := by
    have h := hroot 0 7 6 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE38 : 1 * T 0 7 1 + 1 * T 7 0 1 + 1 * T 7 7 6 = 0 := by
    have h := hroot 0 7 7 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE39 : (-1) * T 0 6 1 + (-1) * T 6 0 1 = 0 := by
    have h := hroot 1 0 0 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE41 : (-1) * T 0 2 5 + (-1) * T 6 2 3 = 0 := by
    have h := hroot 1 0 2 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE42 : (-1) * T 0 5 2 + (-1) * T 6 3 2 = 0 := by
    have h := hroot 1 0 3 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE45 : 2 * T 0 1 6 + 2 * T 0 6 1 + (-1) * T 6 6 6 = 0 := by
    have h := hroot 1 0 6 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE48 : (-1) * T 0 1 7 + (-1) * T 0 7 1 + (-1) * T 6 7 7 = 0 := by
    have h := hroot 1 0 7 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE52 : (-1) * T 3 6 2 + (-1) * T 5 0 2 = 0 := by
    have h := hroot 1 3 0 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE53 : (-1) * T 3 2 6 + (-1) * T 5 2 0 = 0 := by
    have h := hroot 1 3 2 0
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE73 : (-1) * T 1 0 7 + (-1) * T 7 0 1 + (-1) * T 7 6 7 = 0 := by
    have h := hroot 1 7 0 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE75 : (-1) * T 1 4 3 + 1 * T 7 2 3 + (-1) * T 7 4 5 = 0 := by
    have h := hroot 1 7 4 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE76 : (-1) * T 1 6 0 + 2 * T 7 1 0 + (-1) * T 7 6 6 = 0 := by
    have h := hroot 1 7 6 0
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE78 : 1 * T 0 1 7 + (-1) * T 4 1 3 = 0 := by
    have h := hroot 2 0 1 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE79 : 1 * T 0 7 1 + (-1) * T 4 3 1 = 0 := by
    have h := hroot 2 0 3 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE80 : 1 * T 0 1 6 + 1 * T 0 5 2 + (-1) * T 4 5 6 = 0 := by
    have h := hroot 2 0 5 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE81 : 1 * T 0 1 7 + (-2) * T 0 5 2 + (-1) * T 4 5 7 = 0 := by
    have h := hroot 2 0 5 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE82 : 1 * T 0 2 5 + 1 * T 0 6 1 + (-1) * T 4 6 5 = 0 := by
    have h := hroot 2 0 6 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE83 : (-2) * T 0 2 5 + 1 * T 0 7 1 + (-1) * T 4 7 5 = 0 := by
    have h := hroot 2 0 7 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE87 : (-1) * T 3 4 1 + 1 * T 7 0 1 = 0 := by
    have h := hroot 2 3 0 1
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE88 : (-1) * T 3 1 4 + 1 * T 7 1 0 = 0 := by
    have h := hroot 2 3 1 0
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE89 : 1 * T 3 2 7 + 1 * T 7 2 3 = 0 := by
    have h := hroot 2 3 2 3
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE90 : 1 * T 3 7 2 + 1 * T 7 3 2 = 0 := by
    have h := hroot 2 3 3 2
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE91 : 1 * T 3 4 1 + 1 * T 7 4 5 = 0 := by
    have h := hroot 2 3 4 5
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE92 : 1 * T 3 1 4 + 1 * T 7 5 4 = 0 := by
    have h := hroot 2 3 5 4
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE94 : 1 * T 3 2 7 + (-2) * T 3 6 2 + 1 * T 7 6 7 = 0 := by
    have h := hroot 2 3 6 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE95 : (-2) * T 3 2 6 + 1 * T 3 7 2 + 1 * T 7 7 6 = 0 := by
    have h := hroot 2 3 7 6
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hE96 : (-2) * T 3 2 7 + (-2) * T 3 7 2 + 1 * T 7 7 7 = 0 := by
    have h := hroot 2 3 7 7
    norm_num [slDeriv, slAd, Fin.sum_univ_succ] at h ⊢
    linear_combination h
  have hT016 : T 0 1 6 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (4 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE88 + (-1) * hE21 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE87
  have hT017 : T 0 1 7 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE87
  have hT025 : T 0 2 5 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    ring
  have hT052 : T 0 5 2 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    ring
  have hT061 : T 0 6 1 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE87
  have hT071 : T 0 7 1 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT106 : T 1 0 6 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + hE1 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + hE39 + (2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE87
  have hT107 : T 1 0 7 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE1 + (-2 / 8 : ℂ) * hE7 + (-4 / 8 : ℂ) * hE39 + (-1) * hE82 + hE78 + (-1) * hE19 + (-4 / 8 : ℂ) * hE8 + (4 / 8 : ℂ) * hE28 + (2 / 8 : ℂ) * hE27
  have hT134 : T 1 3 4 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-1) * hE6 + (-1) * hE42 + hE30
  have hT143 : T 1 4 3 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination hE41 + hE3
  have hT160 : T 1 6 0 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-1) * hE1 + (-4 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE8 + (4 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-1) * hE39 + (-2 / 8 : ℂ) * hE37 + (-3 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE88 + (-1) * hE21 + (-2 / 8 : ℂ) * hE76 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE87
  have hT170 : T 1 7 0 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination hE10 + (4 / 8 : ℂ) * hE8 + hE48 + (-4 / 8 : ℂ) * hE28 + (-2 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE1 + (2 / 8 : ℂ) * hE7 + (4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE39 + (-1) * hE80 + hE79 + (-1) * hE20
  have hT205 : T 2 0 5 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE11 + (-4 / 8 : ℂ) * hE15 + (-4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE87
  have hT236 : T 2 3 6 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination hE12 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE95 + (4 / 8 : ℂ) * hE87 + hE18 + (-4 / 8 : ℂ) * hE90 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + hE21 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91
  have hT237 : T 2 3 7 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-1) * hE14 + (-4 / 8 : ℂ) * hE12 + (-4 / 8 : ℂ) * hE13 + (-4 / 8 : ℂ) * hE20 + (-1) * hE81 + hE0 + (-1) * hE80 + (-1) * hE82 + hE78 + (-1) * hE19
  have hT250 : T 2 5 0 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE12 + (-4 / 8 : ℂ) * hE13 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT263 : T 2 6 3 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination hE11 + (4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE88 + (-1) * hE21 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE87
  have hT273 : T 2 7 3 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE11 + (-1) * hE16 + (-4 / 8 : ℂ) * hE15 + (-1) * hE83 + hE0 + (-1) * hE82 + (-1) * hE80 + hE79 + (-1) * hE20 + (-4 / 8 : ℂ) * hE19
  have hT314 : T 3 1 4 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE39 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE87
  have hT326 : T 3 2 6 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-2 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE95 + (4 / 8 : ℂ) * hE90 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE39
  have hT327 : T 3 2 7 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination hE89 + (-1) * hE41 + (-1) * hE75 + (-1) * hE3 + (2 / 8 : ℂ) * hE0 + (-1) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT341 : T 3 4 1 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (2 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT362 : T 3 6 2 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE0 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE39 + (-4 / 8 : ℂ) * hE94 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE87
  have hT372 : T 3 7 2 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination hE90 + (2 / 8 : ℂ) * hE0 + hE36 + (-1) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE87 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE39
  have hT413 : T 4 1 3 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE87
  have hT431 : T 4 3 1 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT456 : T 4 5 6 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT457 : T 4 5 7 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-1) * hE81 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE87 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + hE21 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91
  have hT465 : T 4 6 5 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE87
  have hT475 : T 4 7 5 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-1) * hE83 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT502 : T 5 0 2 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-1) * hE52 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE39 + (4 / 8 : ℂ) * hE94 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE87
  have hT520 : T 5 2 0 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-1) * hE53 + (2 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT546 : T 5 4 6 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination hE22 + (-16 / 8 : ℂ) * hE53 + (2 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE95 + (-4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT547 : T 5 4 7 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination hE89 + hE23 + hE53 + hE18 + (-1) * hE41 + (-1) * hE75 + (-1) * hE3 + (-1) * hE91
  have hT564 : T 5 6 4 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE39 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE87
  have hT574 : T 5 7 4 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination hE90 + hE26 + (-1) * hE52 + hE25 + (-1) * hE21 + hE36 + (-1) * hE92
  have hT601 : T 6 0 1 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-1) * hE39 + (-2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (4 / 8 : ℂ) * hE88 + (-1) * hE21 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE87
  have hT610 : T 6 1 0 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-5 / 8 : ℂ) * hE27 + (-5 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE87
  have hT623 : T 6 2 3 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-1) * hE41
  have hT632 : T 6 3 2 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-1) * hE42
  have hT645 : T 6 4 5 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-1) * hE41 + hE29
  have hT654 : T 6 5 4 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-1) * hE42 + hE30
  have hT666 : T 6 6 6 = 0 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-1) * hE45 + (16 / 8 : ℂ) * hE0
  have hT667 : T 6 6 7 = 1 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (2 / 8 : ℂ) * hE37 + (3 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (4 / 8 : ℂ) * hE0 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-4 / 8 : ℂ) * hE88 + hE21 + (2 / 8 : ℂ) * hE76 + (-12 / 8 : ℂ) * hE82 + (12 / 8 : ℂ) * hE78 + (-12 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (6 / 8 : ℂ) * hE28 + (3 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE87
  have hT676 : T 6 7 6 = 1 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination hE39 + (4 / 8 : ℂ) * hE38 + hE32 + (-2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE88 + (12 / 8 : ℂ) * hE0 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE87 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (-12 / 8 : ℂ) * hE80 + (12 / 8 : ℂ) * hE79 + (-12 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT677 : T 6 7 7 = (-1) * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-1) * hE0 + (-1) * hE48 + hE82 + (-1) * hE78 + hE19 + hE80 + (-1) * hE79 + hE20
  have hT701 : T 7 0 1 = 0 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (2 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE95 + hE87 + hE18 + (-4 / 8 : ℂ) * hE90 + (-2 / 8 : ℂ) * hE37 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (4 / 8 : ℂ) * hE88 + (-2 / 8 : ℂ) * hE76 + (1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT710 : T 7 1 0 = 1 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE0 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (-2 / 8 : ℂ) * hE39 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + hE88 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91 + (4 / 8 : ℂ) * hE87
  have hT723 : T 7 2 3 = 1 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination hE41 + hE75 + hE3 + (-2 / 8 : ℂ) * hE0 + hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE39
  have hT732 : T 7 3 2 = (-1) * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (-2 / 8 : ℂ) * hE0 + (-1) * hE36 + hE92 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + hE21 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE87 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE39
  have hT745 : T 7 4 5 = 0 * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-2 / 8 : ℂ) * hE0 + hE91 + (-4 / 8 : ℂ) * hE95 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (-1 / 8 : ℂ) * hE45 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE39
  have hT754 : T 7 5 4 = (-1) * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE0 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (2 / 8 : ℂ) * hE39 + hE92 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + hE21 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE87
  have hT766 : T 7 6 6 = 1 * T 0 2 5 + 1 * T 0 5 2 := by
    linear_combination (12 / 8 : ℂ) * hE88 + (-6 / 8 : ℂ) * hE76 + (4 / 8 : ℂ) * hE1 + (2 / 8 : ℂ) * hE7 + (3 / 8 : ℂ) * hE45 + (4 / 8 : ℂ) * hE39 + (12 / 8 : ℂ) * hE87 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE95 + hE18 + (-4 / 8 : ℂ) * hE90 + (-4 / 8 : ℂ) * hE80 + (4 / 8 : ℂ) * hE79 + (-4 / 8 : ℂ) * hE20 + (-4 / 8 : ℂ) * hE38 + (-4 / 8 : ℂ) * hE36 + (4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE82 + (4 / 8 : ℂ) * hE78 + (-4 / 8 : ℂ) * hE19 + (4 / 8 : ℂ) * hE73 + (-2 / 8 : ℂ) * hE8 + (2 / 8 : ℂ) * hE28 + (1 / 8 : ℂ) * hE27 + (4 / 8 : ℂ) * hE94 + hE25 + (-16 / 8 : ℂ) * hE52 + (-4 / 8 : ℂ) * hE89 + (-1) * hE21 + (4 / 8 : ℂ) * hE41 + (4 / 8 : ℂ) * hE75 + (4 / 8 : ℂ) * hE3 + (4 / 8 : ℂ) * hE91
  have hT767 : T 7 6 7 = (-1) * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-4 / 8 : ℂ) * hE95 + (-1) * hE87 + (-1) * hE18 + (4 / 8 : ℂ) * hE90 + (2 / 8 : ℂ) * hE37 + (4 / 8 : ℂ) * hE80 + (-4 / 8 : ℂ) * hE79 + (4 / 8 : ℂ) * hE20 + (4 / 8 : ℂ) * hE38 + (4 / 8 : ℂ) * hE36 + (-4 / 8 : ℂ) * hE92 + (-4 / 8 : ℂ) * hE88 + (2 / 8 : ℂ) * hE76 + (2 / 8 : ℂ) * hE1 + (1 / 8 : ℂ) * hE7 + (-1 / 8 : ℂ) * hE45 + (2 / 8 : ℂ) * hE39 + hE82 + (-1) * hE78 + hE19 + (-1) * hE73 + (4 / 8 : ℂ) * hE8 + (-4 / 8 : ℂ) * hE28 + (-2 / 8 : ℂ) * hE27 + (-6 / 8 : ℂ) * hE0
  have hT776 : T 7 7 6 = (-1) * T 0 2 5 + (-1) * T 0 5 2 := by
    linear_combination (-6 / 8 : ℂ) * hE0 + (4 / 8 : ℂ) * hE37 + hE80 + (-1) * hE79 + hE20 + hE38 + (-2 / 8 : ℂ) * hE1 + (-1 / 8 : ℂ) * hE7 + (-2 / 8 : ℂ) * hE39 + (4 / 8 : ℂ) * hE82 + (-4 / 8 : ℂ) * hE78 + (4 / 8 : ℂ) * hE19 + (-4 / 8 : ℂ) * hE73 + (2 / 8 : ℂ) * hE8 + (-2 / 8 : ℂ) * hE28 + (-1 / 8 : ℂ) * hE27 + (-4 / 8 : ℂ) * hE94 + (-1) * hE25 + (16 / 8 : ℂ) * hE52 + (4 / 8 : ℂ) * hE89 + (-1) * hE88 + hE21 + (4 / 8 : ℂ) * hE76 + (-2 / 8 : ℂ) * hE45 + (-4 / 8 : ℂ) * hE41 + (-4 / 8 : ℂ) * hE75 + (-4 / 8 : ℂ) * hE3 + (-4 / 8 : ℂ) * hE91 + (-4 / 8 : ℂ) * hE87
  have hT777 : T 7 7 7 = 0 * T 0 2 5 + 0 * T 0 5 2 := by
    linear_combination hE96 + hE90 + hE0 + (-4 / 8 : ℂ) * hE37 + (-1) * hE80 + hE79 + (-1) * hE20 + (-1) * hE38 + hE36 + (-1) * hE92 + hE88 + (-4 / 8 : ℂ) * hE76 + (2 / 8 : ℂ) * hE45 + hE94 + (16 / 8 : ℂ) * hE25 + (-32 / 8 : ℂ) * hE52 + (-16 / 8 : ℂ) * hE21 + hE95 + hE87 + (16 / 8 : ℂ) * hE18 + hE89 + (-1) * hE82 + hE78 + (-1) * hE19 + (-1) * hE41 + (-1) * hE75 + (-1) * hE3 + hE73 + (-4 / 8 : ℂ) * hE8 + (4 / 8 : ℂ) * hE28 + (2 / 8 : ℂ) * hE27 + (-1) * hE91
  intro a b c
  by_cases hz : slWeightSum 0 a b c = 0 ∧ slWeightSum 1 a b c = 0
  · have hcase := sl_zero_weight_cases a b c hz
    simp only [slZeroTriples,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hcase
    rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT016
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT017
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT025
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT052
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT061
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT071
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT106
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT107
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT134
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT143
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT160
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT170
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT205
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT236
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT237
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT250
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT263
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT273
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT314
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT326
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT327
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT341
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT362
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT372
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT413
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT431
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT456
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT457
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT465
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT475
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT502
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT520
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT546
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT547
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT564
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT574
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT601
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT610
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT623
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT632
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT645
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT654
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT666
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT667
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT676
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT677
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT701
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT710
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT723
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT732
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT745
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT754
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT766
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT767
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT776
    · norm_num [slTraceF] <;> simpa only [zero_mul,one_mul,zero_add,add_zero,neg_one_mul] using hT777
  · have hne : slWeightSum 0 a b c ≠ 0 ∨ slWeightSum 1 a b c ≠ 0 := by tauto
    have hT : T a b c=0 := by
      rcases hne with h | h
      · exact (mul_eq_zero.mp (hcartan 0 a b c)).resolve_left (by exact_mod_cast h)
      · exact (mul_eq_zero.mp (hcartan 1 a b c)).resolve_left (by exact_mod_cast h)
    obtain ⟨hf,hr⟩ := sl_trace_weight_support a b c hne
    simp [hT,hf,hr]


abbrev M3 := Matrix (Fin 3) (Fin 3) ℂ

def slBasisC (b : Fin 8) : M3 :=
  fun i j => (slBasisEntry b.val i.val j.val:ℂ)

def slCoords (X : M3) : Fin 8 → ℂ :=
  ![X 0 1,X 1 0,X 1 2,X 2 1,X 0 2,X 2 0,X 0 0,-X 2 2]

theorem sl_basis_reconstruct (X : M3) (hX : Matrix.trace X=0) :
    X = ∑ b : Fin 8, slCoords X b • slBasisC b := by
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_three] at hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [slCoords,slBasisC,slBasisEntry,Fin.sum_univ_succ,Matrix.sum_apply,Matrix.smul_apply] <;>
    linear_combination hX

theorem sl_basis_commutator (r b : Fin 8) :
    slBasisC r * slBasisC b - slBasisC b * slBasisC r =
      ∑ a : Fin 8, (slAd r.val b.val a.val:ℂ) • slBasisC a := by
  ext i j
  have h := sl_commutator_table r b i j
  simp_rw [sumN_eq_sum_fin] at h
  have hc := congrArg (fun z : ℤ => (z:ℂ)) h
  push_cast at hc
  simpa [slBasisC,Matrix.sub_apply,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,Finset.sum_sub_distrib] using hc

theorem sl_basis_trace (a b c : Fin 8) :
    Matrix.trace (slBasisC a * slBasisC b * slBasisC c) =
      (slTraceF a.val b.val c.val:ℂ) := by
  have h := sl_trace_table a b c
  simp_rw [sumN_eq_sum_fin] at h
  have hc := congrArg (fun z : ℤ => (z:ℂ)) h
  push_cast at hc
  symm
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
      (slBasisC a i j) * (slBasisC b j k) * (slBasisC c k i) := hc
    _ = _ := by
      simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]

theorem sl_basis_cartan (k : Fin 2) (b : Fin 8) :
    let r : Fin 8 := ⟨k.val+6,by omega⟩
    slBasisC r * slBasisC b - slBasisC b * slBasisC r =
      (slWeight k.val b.val:ℂ) • slBasisC b := by
  dsimp
  rw [sl_basis_commutator]
  simp only [sl_cartan_table]
  simp [apply_ite,ite_smul]

abbrev CubicLinear := M3 →ₗ[ℂ] M3 →ₗ[ℂ] M3 →ₗ[ℂ] ℂ

/-- Genuine matrix Lie-invariant trilinear forms, on the eight explicit
basis vectors. This theorem derives the root and Cartan constraints
from infinitesimal conjugation invariance rather than assuming them. -/
theorem sl_matrix_invariant_basis (T : CubicLinear)
    (hinv : ∀ X A B C : M3,
      T (X*A-A*X) B C + T A (X*B-B*X) C + T A B (X*C-C*X)=0) :
    ∀ a b c : Fin 8,
      T (slBasisC a) (slBasisC b) (slBasisC c) =
        Matrix.trace (slBasisC a*slBasisC b*slBasisC c) *
          T (slBasisC 0) (slBasisC 2) (slBasisC 5) +
        Matrix.trace (slBasisC a*slBasisC c*slBasisC b) *
          T (slBasisC 0) (slBasisC 5) (slBasisC 2) := by
  let t : Fin 8 → Fin 8 → Fin 8 → ℂ :=
    fun a b c => T (slBasisC a) (slBasisC b) (slBasisC c)
  have hcartan : ∀ k : Fin 2, ∀ a b c : Fin 8,
      (slWeightSum k.val a b c:ℂ)*t a b c=0 := by
    intro k a b c
    let r : Fin 8 := ⟨k.val+6,by omega⟩
    have h := hinv (slBasisC r) (slBasisC a) (slBasisC b) (slBasisC c)
    have ha := sl_basis_cartan k a
    have hb := sl_basis_cartan k b
    have hc := sl_basis_cartan k c
    change slBasisC r*slBasisC a-slBasisC a*slBasisC r =
      (slWeight k.val a.val:ℂ) • slBasisC a at ha
    change slBasisC r*slBasisC b-slBasisC b*slBasisC r =
      (slWeight k.val b.val:ℂ) • slBasisC b at hb
    change slBasisC r*slBasisC c-slBasisC c*slBasisC r =
      (slWeight k.val c.val:ℂ) • slBasisC c at hc
    rw [ha,hb,hc] at h
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h
    simp only [slWeightSum,Int.cast_add,t]
    linear_combination h
  have hroot : ∀ r : Fin 4, ∀ a b c : Fin 8, slDeriv t r a b c=0 := by
    intro r a b c
    let R : Fin 8 := ⟨r.val,by omega⟩
    have h := hinv (slBasisC R) (slBasisC a) (slBasisC b) (slBasisC c)
    rw [sl_basis_commutator,sl_basis_commutator,sl_basis_commutator] at h
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at h
    exact h
  intro a b c
  rw [sl_basis_trace,sl_basis_trace]
  exact sl_cubic_invariant_classification t hcartan hroot a b c


private theorem invariant_sum_reverse (F : Fin 8 → Fin 8 → Fin 8 → ℂ) :
    (∑ k, ∑ j, ∑ i, F i j k) = ∑ i, ∑ j, ∑ k, F i j k := by
  calc
    _ = ∑ k, ∑ i, ∑ j, F i j k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ k, ∑ j, F i j k := by rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]

/-- Extend the checked coordinate classification to arbitrary traceless
complex matrices by their exact basis expansion. -/
theorem sl_matrix_invariant_traceless (T : CubicLinear)
    (hinv : ∀ X A B C : M3,
      T (X*A-A*X) B C + T A (X*B-B*X) C + T A B (X*C-C*X)=0)
    (A B C : M3) (hA : Matrix.trace A=0) (hB : Matrix.trace B=0)
    (hC : Matrix.trace C=0) :
    T A B C =
      Matrix.trace (A*B*C)*T (slBasisC 0) (slBasisC 2) (slBasisC 5) +
      Matrix.trace (A*C*B)*T (slBasisC 0) (slBasisC 5) (slBasisC 2) := by
  let a := slCoords A
  let b := slCoords B
  let c := slCoords C
  have ha : A=∑ i : Fin 8, a i • slBasisC i := sl_basis_reconstruct A hA
  have hb : B=∑ j : Fin 8, b j • slBasisC j := sl_basis_reconstruct B hB
  have hc : C=∑ k : Fin 8, c k • slBasisC k := sl_basis_reconstruct C hC
  let u := T (slBasisC 0) (slBasisC 2) (slBasisC 5)
  let v := T (slBasisC 0) (slBasisC 5) (slBasisC 2)
  change T A B C=Matrix.trace (A*B*C)*u+Matrix.trace (A*C*B)*v
  have ht :
      T A B C=∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,
        a i*b j*c k*T (slBasisC i) (slBasisC j) (slBasisC k) := by
    conv_lhs => rw [ha,hb,hc]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum]
    calc
      _ = ∑ k : Fin 8, ∑ j : Fin 8, ∑ i : Fin 8, a i*b j*c k*T (slBasisC i) (slBasisC j) (slBasisC k) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := invariant_sum_reverse _
  have htr₁ :
      Matrix.trace (A*B*C)=∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,
        a i*b j*c k*Matrix.trace (slBasisC i*slBasisC j*slBasisC k) := by
    conv_lhs => rw [ha,hb,hc]
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Finset.mul_sum]
    calc
      _ = ∑ k : Fin 8, ∑ j : Fin 8, ∑ i : Fin 8, a i*b j*c k*Matrix.trace (slBasisC i*slBasisC j*slBasisC k) := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := invariant_sum_reverse _
  have htr₂ :
      Matrix.trace (A*C*B)=∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,
        a i*b j*c k*Matrix.trace (slBasisC i*slBasisC k*slBasisC j) := by
    conv_lhs => rw [ha,hb,hc]
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,Finset.mul_sum]
    calc
      _ = ∑ j : Fin 8, ∑ k : Fin 8, ∑ i : Fin 8,
          a i*b j*c k*Matrix.trace (slBasisC i*slBasisC k*slBasisC j) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ j : Fin 8, ∑ i : Fin 8, ∑ k : Fin 8,
          a i*b j*c k*Matrix.trace (slBasisC i*slBasisC k*slBasisC j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
  rw [ht,htr₁,htr₂]
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [sl_matrix_invariant_basis T hinv]
  dsimp [u,v]
  ring

end QutritWernerHolevo
