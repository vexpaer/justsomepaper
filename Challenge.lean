module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sort
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

@[expose] public section

open Filter Topology BigOperators

namespace FlattenGame
noncomputable def expNegPartial (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j / (j.factorial : ℝ)

noncomputable def cThresh (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((k - 1).factorial : ℝ) * (Real.exp (-1) - expNegPartial k)

def isPart (l : List ℕ) : Prop :=
  l.Pairwise (· ≥ ·) ∧ ∀ x ∈ l, 0 < x

def minPart (l : List ℕ) : ℕ := l.getLastD 0

def ValidMove (l l' : List ℕ) : Prop :=
  isPart l ∧ isPart l' ∧ l ≠ [] ∧ l' ≠ [] ∧
  l'.sum = l.sum ∧
  l.length < l'.length ∧
  (∀ i < l.length, l'.getD i 0 ≤ l.getD i 0) ∧
  (∀ i, l.length - 1 ≤ i → i < l'.length - 1 → l'.getD i 0 = minPart l) ∧
  (l'.getD (l'.length - 1) 0 < minPart l → ∀ i < l'.length - 1, l'.getD i 0 = minPart l)

lemma len_le_sum {l : List ℕ} (hp : isPart l) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hpos := hp.2 a (by simp)
    have ht : isPart t := ⟨(List.pairwise_cons.1 hp.1).2, fun x hx => hp.2 x (by simp [hx])⟩
    simp only [List.length_cons, List.sum_cons]
    have h := ih ht
    omega


theorem validMove_wf : WellFounded (fun l' l => ValidMove l l') := by
  refine Subrelation.wf (r := InvImage (· < ·) (fun l : List ℕ => l.sum - l.length)) ?_
    (InvImage.wf _ Nat.lt_wfRel.wf)
  intro l' l h
  obtain ⟨hpl, hpl', _, _, hsum, hlen, _, _, _⟩ := h
  have hle' := len_le_sum hpl'
  show l'.sum - l'.length < l.sum - l.length
  omega

def IsPPos : List ℕ → Prop :=
  validMove_wf.fix (fun l ih => ∀ l', (h : ValidMove l l') → ¬ ih l' h)

def addMToAll (k m : ℕ) (l : List ℕ) : List ℕ :=
  (l ++ List.replicate (k - l.length) 0).map (· + m)

def partsLe : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | _ + 1, 0 => ∅
  | n + 1, k + 1 =>
      partsLe (n + 1) k ∪
      if k ≤ n then (partsLe (n - k) (k + 1)).image (addMToAll (k + 1) 1) else ∅
termination_by n k => n + k

def partsEq (n k : ℕ) : Finset (List ℕ) :=
  (partsLe n k).filter (fun l => l.length = k)

def partsAll (n : ℕ) : Finset (List ℕ) :=
  partsLe n n


theorem card_ppos_partsEq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((partsEq n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card =
      if k * (Nat.floor (cThresh k * (n : ℝ)) + 1) ≤ n
      then (partsLe (n - k * (Nat.floor (cThresh k * (n : ℝ)) + 1)) k).card
      else 0 := by
  sorry

theorem card_ppos_partsLe (n k : ℕ) (hn : 1 ≤ n) :
    ((partsLe n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card =
      ∑ j ∈ Finset.Icc 1 k,
        if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
        then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
        else 0 := by
  sorry

theorem card_ppos_partsAll (n : ℕ) (hn : 1 ≤ n) :
    ((partsAll n).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card =
      ∑ j ∈ Finset.Icc 1 n,
        if j * (Nat.floor (cThresh j * (n : ℝ)) + 1) ≤ n
        then (partsLe (n - j * (Nat.floor (cThresh j * (n : ℝ)) + 1)) j).card
        else 0 := by
  sorry

theorem prob_partsEq_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      (((partsEq n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsEq n k).card : ℝ)) atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
  sorry

theorem prob_partsLe_tendsto (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
      (((partsLe n k).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsLe n k).card : ℝ)) atTop (𝓝 ((cThresh (k + 1)) ^ (k - 1))) := by
  sorry

theorem limit_k_bounds (k : ℕ) (hk : 2 ≤ k) :
    (1 / ((k : ℝ) + 2)) ^ (k - 1) < (cThresh (k + 1)) ^ (k - 1) ∧
    (cThresh (k + 1)) ^ (k - 1) < (1 / ((k : ℝ) + 1)) ^ (k - 1) := by
  sorry

theorem limit_k_tendsto_zero :
    Tendsto (fun k : ℕ => (cThresh (k + 1)) ^ (k - 1)) atTop (𝓝 0) := by
  sorry

theorem prob_partsAll_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (((partsAll n).filter (fun l => @decide (IsPPos l) (Classical.propDecidable _))).card : ℝ) /
      ((partsAll n).card : ℝ)) atTop (𝓝 0) := by
  sorry

end FlattenGame
