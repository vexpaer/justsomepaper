import ForbiddenSumComplementary
import A394576GapCore

namespace ForbiddenSumComplementary

private theorem three_M : M_val 3 = 2 := by decide

private theorem three_bound (q : Nat) : e_star 3 q ≤ 2 := by
  have h := e_star_le_M 3 q
  rwa [three_M] at h

private theorem three_count : A394576Gap.countBridge (e_star 3) (g_star 3) := by
  intro n q hq
  exact p_star_lt_iff_le_g_star 3 n q (by omega) hq

private theorem three_v (t : Nat) : v_val 3 t = u_val 3 t + delta_val 3 t := by
  unfold v_val
  simp [three_M]

private theorem three_odd_one (j q : Nat)
    (h₁ : u_val 3 (2*j+1)+1 ≤ q) (h₂ : q ≤ v_val 3 (2*j+1)) :
    e_star 3 q = 1 := by
  have hd := delta_val_pos 3 (2*j+1) (by omega)
  have ht := v_val_lt_u_val_succ 3 (2*j+1) (by omega)
  rw [e_star_in_phase 3 q (2*j+1) (by omega) (by omega) (by omega)]
  simp only [three_M, show (2*j+1)%2 ≠ 0 by omega, if_false]
  rw [A394576Gap.ceil_step_one hd h₁ (by simpa only [three_v] using h₂)]
  decide

private theorem three_even_one (j q : Nat)
    (h₁ : u_val 3 (2*j)+1 ≤ q) (h₂ : q ≤ v_val 3 (2*j)) :
    e_star 3 q = 1 := by
  have hd := delta_val_pos 3 (2*j) (by omega)
  have ht := v_val_lt_u_val_succ 3 (2*j) (by omega)
  rw [e_star_in_phase 3 q (2*j) (by omega) (by omega) (by omega)]
  simp only [three_M, show (2*j)%2 = 0 by omega, if_true]
  rw [A394576Gap.ceil_step_one hd h₁ (by simpa only [three_v] using h₂)]
  decide

private theorem pscale (j : Nat) : 3^(2*j+2) = (9:Nat)^(j+1) := by
  rw [show 2*j+2 = 2*(j+1) by omega, pow_mul]
  rfl

/-- Exact gap-word characterization of A394576 Conjecture 3: the k-th gap,
starting immediately after the preceding stable block, is
X^A Y^B X^C 1. The result is expressed with pointwise word indexing. -/
theorem a394576_gap_structure (k : Nat) (hk : 2 ≤ k)
    {a b : Nat → Nat} (h : IsForbiddenSumPair 3 a b)
    (i : Nat) (hi : i < 6*9^(k-2)-2) :
    let n := E_block 3 (k-1)+1+i
    let A := (9^(k-2)-1)/4
    let B := 9^(k-2)
    let C := 3*A
    (4*n-1)/3 - a n = A394576Gap.gapWord A B C i := by
  have hun := (forbidden_sum_pair_unique 3 (by omega) h).1
  by_cases hk2 : k=2
  · subst k
    have hn : E_block 3 (2-1)+1+i = 4+i := by simp [E_block]
    have h1 : e_star 3 1=2 := by
      simpa [u_val,three_M] using e_star_at_u_even 3 0 (by omega)
    have h2 : e_star 3 2=1 := by
      apply three_even_one 0 2 <;> decide
    have hx := A394576Gap.wave_gap_word (e_star 3) (g_star 3) three_bound three_count
      (u:=0) (A:=0) (B:=1) (C:=0)
      (by intro q h₁ h₂; omega)
      (by intro q h₁ h₂; have he : q=1 := by omega
          simpa [he] using h1)
      (by intro q h₁ h₂; have he : q=2 := by omega
          simpa [he] using h2)
      i (by simpa using hi)
    dsimp at hx
    dsimp
    rw [hn, hun (4+i) (by omega)]
    simpa [a_star] using hx
  · let j := k-3
    have hj : k=j+3 := by dsimp [j]; omega
    let u := u_val 3 (2*j+1)
    let A := delta_val 3 (2*j+1)
    let B := 9^(j+1)
    let C := delta_val 3 (2*j+2)-1
    have hv1 : v_val 3 (2*j+1)=u+A := by rw [three_v]
    have hu2 : u_val 3 (2*j+2)=u+A+B := by
      have hq := u_sub_v_eq_pow 3 (2*j+1) (by omega)
      rw [hv1, show 2*j+1+1=2*j+2 by omega, pscale j] at hq
      simpa [B] using hq.symm
    have hd2 := delta_val_pos 3 (2*j+2) (by omega)
    have hv2 : v_val 3 (2*j+2)=u+A+B+C+1 := by
      rw [three_v,hu2]
      dsimp [C]; omega
    have hA : 4*A+1=B := by
      have hA' := delta_val_closed_odd 3 j (by omega)
      change 4 * A + 1 = 3^(2*j+2) at hA'
      rw [pscale] at hA'
      exact hA'
    have hC : 4*C+3=3*B := by
      have hC' := delta_val_closed_even 3 (j+1) (by omega)
      rw [show 2*(j+1)=2*j+2 by omega,
          show 2*j+2+1=(2*j+2)+1 by omega,pow_succ, pscale j] at hC'
      dsimp [C,B]
      omega
    have hcounts := A394576Gap.gap_count_formula B A B C (by dsimp [B]; positivity) hA rfl hC
    have hpow : 9^(k-2)=B := by rw [hj]; congr 1
    have hlen : i<3*(A+B+C)+1 := by rw [hcounts.2.2.1,←hpow]; exact hi
    have HX1 : ∀ q, u+1≤q → q≤u+A → e_star 3 q=1 := by
      intro q h1 h2
      apply three_odd_one j q h1
      rwa [hv1]
    have HY : ∀ q, u+A+1≤q → q≤u+A+B → e_star 3 q=2 := by
      intro q h1 h2
      have he := e_star_eq_M_on_plateau 3 j q (by omega) (by rwa [hv1]) (by rwa [hu2])
      simpa [three_M] using he
    have HX2 : ∀ q, u+A+B+1≤q → q≤u+A+B+C+1 → e_star 3 q=1 := by
      intro q h1 h2
      apply three_even_one (j+1) q
      · rwa [show 2*(j+1)=2*j+2 by omega,hu2]
      · rwa [show 2*(j+1)=2*j+2 by omega,hv2]
    have hx := A394576Gap.wave_gap_word (e_star 3) (g_star 3) three_bound three_count
      HX1 HY HX2 i hlen
    have hstart : E_block 3 (k-1)+1+i = 3*(u+1)+1+i := by
      unfold E_block
      have hn : ¬ k ≤ 2 := by omega
      have hj2 : k-1-2=j := by omega
      simp [hn, hj2, u]
    dsimp at hx ⊢
    rw [hstart,hun _ (by omega)]
    have hc3 : C=3*A := by omega
    rw [hpow, ←hcounts.1,←hc3]
    simpa [a_star] using hx

/-- The complete gap has exactly the claimed number of terms and ones. -/
theorem a394576_gap_count (k : Nat) (hk : 2 ≤ k)
    {a b : Nat → Nat} (h : IsForbiddenSumPair 3 a b) :
    let p := 9^(k-2)
    let first := E_block 3 (k-1)+1
    S_block 3 k - first = 6*p-2 ∧
      A394576Gap.sumRange (fun i => (4*(first+i)-1)/3 - a (first+i))
        (6*p-2) = 3*p := by
  dsimp
  have hgap := (a394576_conjectures_1_2 h).2.2.2 k hk
  constructor
  · omega
  · let p := 9^(k-2)
    let A := (p-1)/4
    let C := 3*A
    have hpow : p % 4 = 1 := by
      dsimp [p]
      rw [Nat.pow_mod]
      simp
    have hA : 4*A+1=p := by dsimp [A]; omega
    have hC : 4*C+3=3*p := by dsimp [C]; omega
    have hpos : 0<p := by dsimp [p]; positivity
    have hcounts := A394576Gap.gap_count_formula p A p C hpos hA rfl hC
    have hm :
      A394576Gap.sumRange
        (fun i => (4*(E_block 3 (k-1)+1+i)-1)/3 - a (E_block 3 (k-1)+1+i))
        (6*p-2) = A394576Gap.sumRange (A394576Gap.gapWord A p C) (6*p-2) := by
      apply A394576Gap.sumRange_congr
      intro i hi
      exact a394576_gap_structure k hk h i hi
    rw [hm,←hcounts.2.2.1,A394576Gap.gapWord_sum,hcounts.2.2.2]

#print axioms a394576_gap_count
#print axioms a394576_gap_structure
end ForbiddenSumComplementary
