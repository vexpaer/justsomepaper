import AlanaziParityPartitions.DP

/-!
# Regime 2 Closure (`597 ≤ n ≤ 3319`) via 6 Monotone Checkpoints (`poTableSteps 944 100`)
-/

namespace AlanaziParityPartitions

theorem regime2_interval {lo hi : Nat} (hlo : 130 ≤ lo)
    (hchk : 40 * choose (hi / 2 + 8) 7 < p_o (lo - 72)) :
    ∀ n, lo ≤ n → n ≤ hi → 2 * p_ed_ou_BW n < p_ou_ed_BW n := by
  intro n h1 h2
  apply reduction_peeling (by omega)
  have hc : choose (n / 2 + 8) 7 ≤ choose (hi / 2 + 8) 7 := choose_mono_left (by omega)
  have hp : p_o (lo - 72) ≤ p_o (n - 72) := p_o_mono (by omega)
  omega

def checkRegime2 : Bool :=
  let tbl := (poTableSteps 944 100).toArray
  let ok (lo hi : Nat) : Bool := decide (40 * choose7 (hi / 2) < tbl[lo - 72]!)
  ok 597 598 && ok 599 604 && ok 605 624 && ok 625 696 && ok 697 1015 && ok 1016 3319

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checkRegime2_true : checkRegime2 = true := by decide

theorem regime2 {n : Nat} (hlo : 597 ≤ n) (hhi : n ≤ 3319) :
    2 * p_ed_ou_BW n < p_ou_ed_BW n := by
  have h := checkRegime2_true
  unfold checkRegime2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, getElem!_toArray] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have p1 := getElem!_poTableSteps_le_p_o 944 100 (597 - 72) (by omega)
  have p2 := getElem!_poTableSteps_le_p_o 944 100 (599 - 72) (by omega)
  have p3 := getElem!_poTableSteps_le_p_o 944 100 (605 - 72) (by omega)
  have p4 := getElem!_poTableSteps_le_p_o 944 100 (625 - 72) (by omega)
  have p5 := getElem!_poTableSteps_le_p_o 944 100 (697 - 72) (by omega)
  have p6 := getElem!_poTableSteps_le_p_o 944 100 (1016 - 72) (by omega)
  have c598 := choose_eq_choose7_le (598 / 2)
  have c604 := choose_eq_choose7_le (604 / 2)
  have c624 := choose_eq_choose7_le (624 / 2)
  have c696 := choose_eq_choose7_le (696 / 2)
  have c1015 := choose_eq_choose7_le (1015 / 2)
  have c3319 := choose_eq_choose7_le (3319 / 2)
  have h1' : 40 * choose (598 / 2 + 8) 7 < p_o (597 - 72) := by omega
  have h2' : 40 * choose (604 / 2 + 8) 7 < p_o (599 - 72) := by omega
  have h3' : 40 * choose (624 / 2 + 8) 7 < p_o (605 - 72) := by omega
  have h4' : 40 * choose (696 / 2 + 8) 7 < p_o (625 - 72) := by omega
  have h5' : 40 * choose (1015 / 2 + 8) 7 < p_o (697 - 72) := by omega
  have h6' : 40 * choose (3319 / 2 + 8) 7 < p_o (1016 - 72) := by omega
  by_cases c1 : n ≤ 598
  · exact regime2_interval (by omega) h1' n hlo c1
  · by_cases c2 : n ≤ 604
    · exact regime2_interval (by omega) h2' n (by omega) c2
    · by_cases c3 : n ≤ 624
      · exact regime2_interval (by omega) h3' n (by omega) c3
      · by_cases c4 : n ≤ 696
        · exact regime2_interval (by omega) h4' n (by omega) c4
        · by_cases c5 : n ≤ 1015
          · exact regime2_interval (by omega) h5' n (by omega) c5
          · exact regime2_interval (by omega) h6' n (by omega) hhi

end AlanaziParityPartitions
