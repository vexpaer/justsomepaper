import Mathlib

/-!
# Exact Rational Certificates for Rank-Five Schmidt-Number Bounds (n = 4, 5, 6)

Lean 4.36.0 + Mathlib formalization of the algebraic core and exact rational
certificates from `rank-five-four-to-six/paper.tex` (2026-12-28):
1. Three-site rank-five compact spin-flip seed normalization `D = a² + 2 + 2c²`,
   Pauli layer sums `A₀, A₁, A₂, A₃` summing to `8D`, and nonnegativity of `A₀, A₁, A₃`.
2. Certified exact rational Bell brackets `4 < (2 f_n)^n < 5`, `(2 ub_n)^n > 5`,
   and bracket widths `ub_n - f_n < gap_n` for `n = 4, 5, 6`.
3. Certified exact rational diagonal factor-width-five parity obstructions
   `3/2 < E_n < 8/5` and `24 (2 - E_n) (E_n - 1) < O_n²` for `n = 4, 5, 6`.
4. Exact rational five-seed convex-mixture certificate for `n = 4`:
   strict positivity (`w4_i > 7047 / 100000`), total probability `1`, and exact
   moment matching across all five rows `j = 0, 1, 2, 3, 4`.
5. Exact rational six-seed convex-mixture certificate for `n = 5`:
   strict positivity (`w5_i > 772 / 100000`), total probability `1`, and exact
   moment matching on rows `j = 4, 5`.
-/

namespace IsotropicZeroErrorSchmidt.RankFiveFourToSix

/-- Squared Frobenius norm `D = a² + 2 + 2c²` of the 3-site rank-five seed. -/
def compactD (a c : ℚ) : ℚ := a ^ 2 + 2 + 2 * c ^ 2

/-- Unnormalized Pauli layer sums `A₀, A₁, A₂, A₃` of the 3-site rank-five seed. -/
def compactA0 (_s a c : ℚ) : ℚ := (a + 2 + 2 * c) ^ 2
def compactA1 (s a _c : ℚ) : ℚ := (a + 2 * s) ^ 2 + 2 * a ^ 2
def compactA3 (s a _c : ℚ) : ℚ := (a - 2 * s) ^ 2
def compactA2 (s a c : ℚ) : ℚ := 8 * compactD a c - compactA0 s a c - compactA1 s a c - compactA3 s a c

theorem compact_sum_eq_eight_D (s a c : ℚ) :
    compactA0 s a c + compactA1 s a c + compactA2 s a c + compactA3 s a c = 8 * compactD a c := by
  unfold compactA2
  ring

theorem compact_layers_nonneg (s a c : ℚ) :
    0 ≤ compactA0 s a c ∧ 0 ≤ compactA1 s a c ∧ 0 ≤ compactA3 s a c := by
  refine ⟨sq_nonneg _, ?_, sq_nonneg _⟩
  unfold compactA1
  positivity

/-- Krawtchouk-transformed moments `R_j` (`j = 1, 2, 3`) of the 3-site rank-five seed. -/
def compactR1 (s a c : ℚ) : ℚ :=
  (3 * compactA0 s a c + compactA1 s a c - compactA2 s a c - 3 * compactA3 s a c) / (8 * compactD a c)

def compactR2 (s a c : ℚ) : ℚ :=
  (3 * compactA0 s a c - compactA1 s a c - compactA2 s a c + 3 * compactA3 s a c) / (8 * compactD a c)

def compactR3 (s a c : ℚ) : ℚ :=
  (compactA0 s a c - compactA1 s a c + compactA2 s a c - compactA3 s a c) / (8 * compactD a c)

/-- Certified lower and upper rational endpoints for `n = 4, 5, 6`. -/
def f4 : ℚ := 746660539 / 1000000000
def ub4 : ℚ := 747674390611 / 1000000000000
def f5 : ℚ := 6896791071 / 10000000000
def ub5 : ℚ := 689864830731 / 1000000000000
def f6 : ℚ := 653815226 / 1000000000
def ub6 : ℚ := 653830243006 / 1000000000000

theorem n4_bell_bracket :
    4 < (2 * f4) ^ 4 ∧ (2 * f4) ^ 4 < 5 ∧ 5 < (2 * ub4) ^ 4 ∧ ub4 - f4 < 1013852 / 1000000000 := by
  simp only [f4, ub4]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem n5_bell_bracket :
    4 < (2 * f5) ^ 5 ∧ (2 * f5) ^ 5 < 5 ∧ 5 < (2 * ub5) ^ 5 ∧ ub5 - f5 < 185724 / 1000000000 := by
  simp only [f5, ub5]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem n6_bell_bracket :
    4 < (2 * f6) ^ 6 ∧ (2 * f6) ^ 6 < 5 ∧ 5 < (2 * ub6) ^ 6 ∧ ub6 - f6 < 15018 / 1000000000 := by
  simp only [f6, ub6]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Even and odd equal-fidelity moment totals for `n` copies at fidelity `f`. -/
def evenTotal (n : ℕ) (f : ℚ) : ℚ :=
  let r := 2 * f - 1
  ((1 + r) ^ n + (1 - r) ^ n) / 2 - 1

def oddTotal (n : ℕ) (f : ℚ) : ℚ :=
  let r := 2 * f - 1
  ((1 + r) ^ n - (1 - r) ^ n) / 2

theorem n4_parity_obstruction :
    3 / 2 < evenTotal 4 f4 ∧ evenTotal 4 f4 < 8 / 5 ∧
    24 * (2 - evenTotal 4 f4) * (evenTotal 4 f4 - 1) < oddTotal 4 f4 ^ 2 := by
  simp only [evenTotal, oddTotal, f4]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem n5_parity_obstruction :
    3 / 2 < evenTotal 5 f5 ∧ evenTotal 5 f5 < 8 / 5 ∧
    24 * (2 - evenTotal 5 f5) * (evenTotal 5 f5 - 1) < oddTotal 5 f5 ^ 2 := by
  simp only [evenTotal, oddTotal, f5]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem n6_parity_obstruction :
    3 / 2 < evenTotal 6 f6 ∧ evenTotal 6 f6 < 8 / 5 ∧
    24 * (2 - evenTotal 6 f6) * (evenTotal 6 f6 - 1) < oddTotal 6 f6 ^ 2 := by
  simp only [evenTotal, oddTotal, f6]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Moments of 5-word diagonal seed supported on `{0, 3, 1, 2, 4}` (distance counts: 1×5, 2×4, 3×1, 4×0). -/
def diagD1 (a0 a1 a2 a3 a4 : ℚ) : ℚ :=
  let D := a0^2 + a1^2 + a2^2 + a3^2 + a4^2
  2 * (a0*a2 + a0*a3 + a0*a4 + a1*a2 + a1*a3) / D

def diagD2 (a0 a1 a2 a3 a4 : ℚ) : ℚ :=
  let D := a0^2 + a1^2 + a2^2 + a3^2 + a4^2
  2 * (a0*a1 + a2*a3 + a2*a4 + a3*a4) / D

def diagD3 (a0 a1 a2 a3 a4 : ℚ) : ℚ :=
  let D := a0^2 + a1^2 + a2^2 + a3^2 + a4^2
  2 * (a1*a4) / D

/-- Moments of 5-word diagonal seed supported on `{0, 15, 1, 2, 13}`. -/
def diagE1 (a0 a1 a2 a3 a4 : ℚ) : ℚ :=
  let D := a0^2 + a1^2 + a2^2 + a3^2 + a4^2
  2 * (a0*a2 + a0*a3 + a1*a4) / D

def diagE2 (a0 a1 a2 a3 a4 : ℚ) : ℚ :=
  let D := a0^2 + a1^2 + a2^2 + a3^2 + a4^2
  2 * (a2*a3 + a2*a4) / D

def diagE3 (a0 a1 a2 a3 a4 : ℚ) : ℚ :=
  let D := a0^2 + a1^2 + a2^2 + a3^2 + a4^2
  2 * (a0*a4 + a1*a2 + a1*a3) / D

def diagE4 (a0 a1 a2 a3 a4 : ℚ) : ℚ :=
  let D := a0^2 + a1^2 + a2^2 + a3^2 + a4^2
  2 * (a0*a1 + a3*a4) / D

/-- Moments of 5-word diagonal seed supported on `{0, 15, 1, 2, 31}`. -/
def diagF4 (a0 a1 a2 a3 a4 : ℚ) : ℚ :=
  let D := a0^2 + a1^2 + a2^2 + a3^2 + a4^2
  2 * (a0*a1 + a2*a4 + a3*a4) / D

def diagF5 (a0 a1 a2 a3 a4 : ℚ) : ℚ :=
  let D := a0^2 + a1^2 + a2^2 + a3^2 + a4^2
  2 * (a0*a4) / D

/-- Exact rational convex weights for the 5-seed `n = 4` rank-five certificate. -/
def w4_0 : ℚ := 563539980489140566942956905982060452142662307300223688344677338629489465662393139224161246287703963 / 1413297523655720889144293641666828158113441461062210883337571750000000000000000000000000000000000000
def w4_1 : ℚ := 820659573836680003444763257220940872641369364821420520290152716552006751612979876594335045507871847 / 8479785141934325334865761850000968948680648766373265300025430500000000000000000000000000000000000000
def w4_2 : ℚ := 11774174836985163404685269705028996610188398096855306909044165020887060771958611277936747811066307 / 67838281135474602678926094800007751589445190130986122400203444000000000000000000000000000000000000
def w4_3 : ℚ := 27239490772121422499849409466744332325685135844447 / 386519569008479265625000000000000000000000000000000
def w4_4 : ℚ := 748140722335350895889834560601683986510651215939906655500652906745942281651943481636156936119 / 2872555942389676603951816344851276744133011099719940819791812500000000000000000000000000000000

theorem n4_weights_pos_and_lower_bound :
    7047 / 100000 < w4_0 ∧ 7047 / 100000 < w4_1 ∧ 7047 / 100000 < w4_2 ∧
    7047 / 100000 < w4_3 ∧ 7047 / 100000 < w4_4 := by
  simp only [w4_0, w4_1, w4_2, w4_3, w4_4]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem n4_weights_sum_one :
    w4_0 + w4_1 + w4_2 + w4_3 + w4_4 = 1 := by
  simp only [w4_0, w4_1, w4_2, w4_3, w4_4]
  norm_num

theorem n4_moment_row0_exact :
    w4_0 * 1 + w4_1 * 1 + w4_2 * 1 + w4_3 * 1 + w4_4 * 1 = (2 * f4 - 1) ^ 0 := by
  simpa using n4_weights_sum_one

theorem n4_moment_row1_exact :
    w4_0 * diagD1 (120259419/10^8) (114013638/10^8) (103183328/10^8) (103183306/10^8) (95745865/10^8) +
    w4_1 * diagD1 (120259419/10^8) (114013638/10^8) (103283328/10^8) (103183306/10^8) (95745865/10^8) +
    w4_2 * diagD1 (120259419/10^8) (114013638/10^8) (103183328/10^8) (103083306/10^8) (95745865/10^8) +
    w4_3 * diagE1 (121634513/10^8) (115683923/10^8) (96744531/10^8) (103409586/10^8) (103144159/10^8) +
    w4_4 * compactR1 (75204280/10^8) (111428701/10^8) (99999711/10^8) =
      4 * (2 * f4 - 1) ^ 1 := by
  simp only [w4_0, w4_1, w4_2, w4_3, w4_4, diagD1, diagE1, compactR1, compactA0, compactA1, compactA2, compactA3, compactD, f4]
  norm_num

theorem n4_moment_row2_exact :
    w4_0 * diagD2 (120259419/10^8) (114013638/10^8) (103183328/10^8) (103183306/10^8) (95745865/10^8) +
    w4_1 * diagD2 (120259419/10^8) (114013638/10^8) (103283328/10^8) (103183306/10^8) (95745865/10^8) +
    w4_2 * diagD2 (120259419/10^8) (114013638/10^8) (103183328/10^8) (103083306/10^8) (95745865/10^8) +
    w4_3 * diagE2 (121634513/10^8) (115683923/10^8) (96744531/10^8) (103409586/10^8) (103144159/10^8) +
    w4_4 * compactR2 (75204280/10^8) (111428701/10^8) (99999711/10^8) =
      6 * (2 * f4 - 1) ^ 2 := by
  simp only [w4_0, w4_1, w4_2, w4_3, w4_4, diagD2, diagE2, compactR2, compactA0, compactA1, compactA2, compactA3, compactD, f4]
  norm_num

theorem n4_moment_row3_exact :
    w4_0 * diagD3 (120259419/10^8) (114013638/10^8) (103183328/10^8) (103183306/10^8) (95745865/10^8) +
    w4_1 * diagD3 (120259419/10^8) (114013638/10^8) (103283328/10^8) (103183306/10^8) (95745865/10^8) +
    w4_2 * diagD3 (120259419/10^8) (114013638/10^8) (103183328/10^8) (103083306/10^8) (95745865/10^8) +
    w4_3 * diagE3 (121634513/10^8) (115683923/10^8) (96744531/10^8) (103409586/10^8) (103144159/10^8) +
    w4_4 * compactR3 (75204280/10^8) (111428701/10^8) (99999711/10^8) =
      4 * (2 * f4 - 1) ^ 3 := by
  simp only [w4_0, w4_1, w4_2, w4_3, w4_4, diagD3, diagE3, compactR3, compactA0, compactA1, compactA2, compactA3, compactD, f4]
  norm_num

theorem n4_moment_row4_exact :
    w4_3 * diagE4 (121634513/10^8) (115683923/10^8) (96744531/10^8) (103409586/10^8) (103144159/10^8) =
      (2 * f4 - 1) ^ 4 := by
  simp only [w4_3, diagE4, f4]
  norm_num

/-- Exact rational convex weights for the 6-seed `n = 5` rank-five certificate. -/
def w5_0 : ℚ := 240430618134347468344603018399776543285567867861108606048026760273448038863092841543899533863557485922675902948915390541929157 / 647731921932368071202786396650534028469703102659898512415813153928069179245000000000000000000000000000000000000000000000000000
def w5_1 : ℚ := 2915496191393507226876630624044228446838424807965694140258137439568770707889063018141909883667770677091378989278643504530898198723 / 32386596096618403560139319832526701423485155132994925620790657696403458962250000000000000000000000000000000000000000000000000000000
def w5_2 : ℚ := 528620820216864801823886407482404864520120446839794538962880764857296945276734283850591320398257481445713487083128756532689749 / 68470604855430028668370655037054337047537325862568553109493990901487228250000000000000000000000000000000000000000000000000000000
def w5_3 : ℚ := 1577712671260378323046022713377319791154201390407430868157923 / 81305453198750000000000000000000000000000000000000000000000000
def w5_4 : ℚ := 660127528619163409088531677805548031301446827965354974043709641911982931748847658919103935876842677714226278542440387659663176291 / 7197021354804089680030959962783711427441145585109983471286812821422990880500000000000000000000000000000000000000000000000000000000
def w5_5 : ℚ := 274757644463903412190224334693594312600833284333831370117518650908886549244762867960153501321650901603789749169675327646250238519 / 654274668618553607275541814798519220676467780464543951935164801947544625500000000000000000000000000000000000000000000000000000000

theorem n5_weights_pos_and_lower_bound :
    772 / 100000 < w5_0 ∧ 772 / 100000 < w5_1 ∧ 772 / 100000 < w5_2 ∧
    772 / 100000 < w5_3 ∧ 772 / 100000 < w5_4 ∧ 772 / 100000 < w5_5 := by
  simp only [w5_0, w5_1, w5_2, w5_3, w5_4, w5_5]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem n5_weights_sum_one :
    w5_0 + w5_1 + w5_2 + w5_3 + w5_4 + w5_5 = 1 := by
  simp only [w5_0, w5_1, w5_2, w5_3, w5_4, w5_5]
  norm_num

theorem n5_moment_row4_exact :
    w5_1 * diagE4 (111289437/10^8) (107693144/10^8) (97873153/10^8) (101711649/10^8) (101630589/10^8) +
    w5_2 * diagE4 (111289437/10^8) (107693144/10^8) (97973153/10^8) (101711649/10^8) (101630589/10^8) +
    w5_3 * diagF4 (106283530/10^8) (106091257/10^8) (99869486/10^8) (99869486/10^8) (99999020/10^8) =
      5 * (2 * f5 - 1) ^ 4 := by
  simp only [w5_1, w5_2, w5_3, diagE4, diagF4, f5]
  norm_num

theorem n5_moment_row5_exact :
    w5_3 * diagF5 (106283530/10^8) (106091257/10^8) (99869486/10^8) (99869486/10^8) (99999020/10^8) =
      (2 * f5 - 1) ^ 5 := by
  simp only [w5_3, diagF5, f5]
  norm_num

end IsotropicZeroErrorSchmidt.RankFiveFourToSix
