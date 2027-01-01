import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore
import GramFactorCertCore
import ExactFiveSixCore
import ExactFiveSixN5Data
import ExactFiveSixN5
import FullHetBoxCore

/-!
# Full Heterogeneous Rank-5 Box Certification for `n = 5`

Unconditional Lean 4 + Mathlib proof of Theorem 1 (`n = 5`) of
`papers/isotropic-zero-error-schmidt/rank-five-full-heterogeneous-boxes`:
full 4-dimensional surface & 5-dimensional box `I_5 = [171/250, 87/125]`,
cube radius `29/5000` around `q_5 = 5^{1/5} / 2`.
-/

namespace IsotropicZeroErrorSchmidt.FullHetBoxN5

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.ExactFiveSixCore
  IsotropicZeroErrorSchmidt.ExactFiveSixN5
  IsotropicZeroErrorSchmidt.FullHetBoxCore

private abbrev L {α : Type} := @BinTree.leaf α
private abbrev N {α : Type} {k : ℕ} := @BinTree.node α k

private def p5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Fin 5)
    (h1 : ∀ i : Fin 5, fn5 b0 b1 b2 b3 b4 (fn5 a0 a1 a2 a3 a4 i) = i := by decide)
    (h2 : ∀ i : Fin 5, fn5 a0 a1 a2 a3 a4 (fn5 b0 b1 b2 b3 b4 i) = i := by decide) : Equiv.Perm (Fin 5) :=
  mkPerm5 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 h1 h2

private def Q5 : ℕ := 1000000000000000
private def W5 : ℕ := 1000000000000000
private def orb5 : Fin 5 → ℕ
  | ⟨0, _⟩ => 30 | ⟨1, _⟩ => 120 | ⟨2, _⟩ => 120 | ⟨3, _⟩ => 120 | ⟨4, _⟩ => 120
private lemma horb5 : ∀ k : Fin 5, 30 ≤ orb5 k := fun k => by fin_cases k <;> decide

private def sM5_0 : BinTree ℤ 5 := (N (N (N (N (N (L 1000000000000000) (L 759991196016116)) (N (L 759991196016116) (L 655971828026675))) (N (N (L 400000000000000) (L 440008803983883)) (N (L 440008803983883) (L 544028171973324)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))))
private lemma hsM5_0 : sM5_0 = scaledM Q5 M5_0 := rfl
private def sM5_1 : BinTree ℤ 5 := (N (N (N (N (N (L 1000000000000000) (L 704934664621163)) (N (L 704581151554656) (L 705067034764107))) (N (N (L (-306125461164453)) (L (-306091598818524))) (N (L (-306083854488792)) (L (-306047311313801))))) (N (N (N (L (-306573322955564)) (L (-306455962020038))) (N (L (-306415568320938)) (L (-306351792618091)))) (N (N (L 407298824704681) (L 602033980207865)) (N (L 602372515037741) (L 601835167463098))))) (N (N (N (N (L (-7948522595707)) (L (-202458102345461))) (N (L (-202810055163186)) (L (-202122172381776)))) (N (N (L 306083903747949) (L 306396105689710)) (N (L 306343696231350) (L 306686969783358)))) (N (N (N (L 306977739733750) (L 306697067991049)) (N (L 306818250696572) (L 306584476032710))) (N (N (L 263210507160) (L 94956301958249)) (N (L 95204668675886) (L 94347994785263))))))
private lemma hsM5_1 : sM5_1 = scaledM Q5 M5_1 := rfl
private def sM5_2 : BinTree ℤ 5 := (N (N (N (N (N (L 1000000000000000) (L 799895049749675)) (N (L 799895056897936) (L 800102912456605))) (N (N (L 399792956416095) (L 400000669316196)) (N (L 400000684831673) (L 399792526223379)))) (N (N (N (L (-103957468783)) (L 103977797154)) (N (L 103968296920) (L (-103885596499)))) (N (N (L 103745976930) (L (-103685895206))) (N (L (-103709484849)) (L 103819479043))))) (N (N (N (N (L (-103948241577)) (L 103927114443)) (N (L 103945284547) (L (-103912563393)))) (N (N (L 103723446620) (L (-103723175243))) (N (L (-103713251001)) (L 103734068254)))) (N (N (N (L 206911145897) (L (-1600656763))) (N (L (-1599833435)) (L 207207695128))) (N (N (L (-102057876629)) (L 105385127219)) (N (L 105380125897) (L 212593754))))))
private lemma hsM5_2 : sM5_2 = scaledM Q5 M5_2 := rfl
private def sM5_3 : BinTree ℤ 5 := (N (N (N (N (N (L 1000000000000000) (L 782292806767100)) (N (L 781780898715772) (L 790725441270905))) (N (N (L 44738398285024) (L 25429138555058)) (N (L 25258974720764) (L 19320089805707)))) (N (N (N (L (-21432309711508)) (L (-9587209385163))) (N (L (-9431087289984)) (L (-12953933222165)))) (N (N (L 15568429829199) (L 40076216507800)) (N (L 40959171329012) (L 14140338451243))))) (N (N (N (N (L (-21562350223973)) (L (-5181703602646))) (N (L (-5199923093986)) (L (-11725834883821)))) (N (N (L (-2405316916806)) (L 14509024542014)) (N (L 14634152317564) (L 3408393272646)))) (N (N (N (L 42787677714839) (L 32497928944181)) (N (L 32008604237418) (L 32887192223153))) (N (N (L 342270171051599) (L 319904094470027)) (N (L 319988104059198) (L 364294421259814))))))
private lemma hsM5_3 : sM5_3 = scaledM Q5 M5_3 := rfl
private def sM5_4 : BinTree ℤ 5 := (N (N (N (N (N (L 1000000000000000) (L 768825946441329)) (N (L 768825953222648) (L 769848675643826))) (N (N (L 324550247764979) (L 221256238851314)) (N (L 221256251657484) (L 223149682468643)))) (N (N (N (L (-117)) (L 31174053558419)) (N (L 31174046777124) (L 30151324355579))) (N (N (L 75449752234804) (L 178743761148380)) (N (L 178743748342327) (L 176850317531494))))) (N (N (N (N (L (-114)) (L 87)) (N (L 53) (L 46))) (N (N (L 207) (L 362)) (N (L 269) (L 314)))) (N (N (N (L 164) (L 26)) (N (L 16) (L 64))) (N (N (L 40) (L 87)) (N (L 78) (L 52))))))
private lemma hsM5_4 : sM5_4 = scaledM Q5 M5_4 := rfl
private def sM5 : Fin 5 → BinTree ℤ 5
  | ⟨0, _⟩ => sM5_0 | ⟨1, _⟩ => sM5_1 | ⟨2, _⟩ => sM5_2 | ⟨3, _⟩ => sM5_3 | ⟨4, _⟩ => sM5_4
private lemma hsM5 : ∀ k : Fin 5, sM5 k = scaledM Q5 (M5 k) := fun k => by
  fin_cases k <;> [exact hsM5_0; exact hsM5_1; exact hsM5_2; exact hsM5_3; exact hsM5_4]

private def rsQ5 : Fin 5 → ℤ
  | ⟨0, _⟩ => 510000000000000000 | ⟨1, _⟩ => 160710212545983550 | ⟨2, _⟩ => 51578011523817889 | ⟨3, _⟩ => 39286312054517835 | ⟨4, _⟩ => 54553717210011746

private lemma hrsQ5 : ∀ c : Fin 5,
    |(∑ k : Fin 5, (orb5 k : ℝ) *
        (((cardSumsTree (M5 k)).getD c.val 0 : ℝ) /
          (((5 : ℕ).choose c.val : ℝ) * ((evalTree (M5 k) 0 : ℤ) : ℝ)))) -
      (rsQ5 c : ℝ) / (Q5 : ℝ)| ≤ 1 / (Q5 : ℝ) := by
  intro c
  fin_cases c <;>
    (rw [Fin.sum_univ_five]; simp only [M5, orb5, rsQ5, Q5, cs5_0, cs5_1, cs5_2, cs5_3, cs5_4, den5_0, den5_1, den5_2, den5_3, den5_4]; norm_num [List.getD, Nat.choose])

private def mkJs4 (a0 a1 a2 a3 : Fin 3) : Fin 4 → Fin 3
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3

private def extra5_0 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 2 4 3 1 0 2 4 3), 33746758508514),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 28084760020233),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 32248494179380),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 38285097119087),
  (0, (p5 4 1 3 2 0 4 1 3 2 0), 42349410618738),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 39380587754120),
  (0, (p5 4 3 2 1 0 4 3 2 1 0), 57684996881140),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 65641295294609),
  (2, (p5 1 2 3 0 4 3 0 1 2 4), 19995432883135),
  (2, (p5 2 0 3 1 4 1 3 0 2 4), 11715597722605),
  (2, (p5 2 0 4 3 1 1 4 0 3 2), 1572922368599),
  (2, (p5 3 0 2 1 4 1 3 2 0 4), 6916035839507),
  (2, (p5 3 2 1 0 4 3 2 1 0 4), 45402758064818),
  (2, (p5 4 0 2 3 1 1 4 2 3 0), 56824780689784),
  (3, (p5 0 4 3 2 1 0 4 3 2 1), 11837134835399),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 9091601432043),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 69757758300922),
  (4, (p5 0 3 2 1 4 0 3 2 1 4), 15159198759527),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 32835025909513),
  (4, (p5 1 4 2 3 0 4 0 2 3 1), 63194527904791),
  (4, (p5 2 0 4 1 3 1 3 0 4 2), 35730540654632),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 24139747250261),
  (4, (p5 2 3 1 0 4 3 2 0 1 4), 37118658741677),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 28482447312675),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 39108559984207),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 19141065932862),
  (4, (p5 3 4 1 2 0 4 2 3 0 1), 13766517641425),
  (4, (p5 4 0 3 2 1 1 4 3 2 0), 12798438079654),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 62028575127652),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 43932635197654)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_0 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 0 0 0 0)) 3977723519 42386 sM5 rsQ5 extra5_0 (bTargetTree 171 174 250 (mkJs4 0 0 0 0)) = true := rfl

private lemma cert5_0 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 0 0 0 0)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 0 0 0 0)) 3977723519 42386 0 997971361009163
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_0 rfl rfl (bTargetTree 171 174 250 (mkJs4 0 0 0 0)) hchk5_0
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 0 0 0 0) u).symm) htree

private def extra5_1 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 2 4 3 1 0 2 4 3), 52037165489392),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 32500295418450),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 8261304135801),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 47851951497306),
  (0, (p5 4 1 3 2 0 4 1 3 2 0), 45742295542682),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 24920373630617),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 49867018034082),
  (0, (p5 4 3 1 2 0 4 2 3 1 0), 13485626940779),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 21529403140695),
  (2, (p5 1 2 3 0 4 3 0 1 2 4), 39955939188703),
  (2, (p5 2 0 3 1 4 1 3 0 2 4), 15483571885852),
  (2, (p5 3 0 2 1 4 1 3 2 0 4), 5194263064747),
  (2, (p5 3 0 4 1 2 1 3 4 0 2), 23617779083617),
  (2, (p5 3 2 1 0 4 3 2 1 0 4), 44237331673095),
  (2, (p5 4 0 2 3 1 1 4 2 3 0), 58512973120149),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 394625587121),
  (3, (p5 0 2 3 4 1 0 4 1 2 3), 155808057319),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 19678587348966),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 44977473311676),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 22715631173007),
  (4, (p5 1 0 4 2 3 1 0 3 4 2), 25828106020968),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 67607962785642),
  (4, (p5 1 4 2 3 0 4 0 2 3 1), 19778469484282),
  (4, (p5 2 0 4 3 1 1 4 0 3 2), 26462549789834),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 57965793031890),
  (4, (p5 2 3 1 0 4 3 2 0 1 4), 31140486786758),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 35623853319830),
  (4, (p5 3 4 1 2 0 4 2 3 0 1), 45899944423285),
  (4, (p5 4 2 1 3 0 4 2 1 3 0), 42552747585389),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 70058251664055)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_1 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 0 0 0 1)) 11691015216 45256 sM5 rsQ5 extra5_1 (bTargetTree 171 174 250 (mkJs4 0 0 0 1)) = true := rfl

private lemma cert5_1 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 0 0 0 1)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 0 0 0 1)) 11691015216 45256 0 994037582215989
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_1 rfl rfl (bTargetTree 171 174 250 (mkJs4 0 0 0 1)) hchk5_1
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 0 0 0 1) u).symm) htree

private def extra5_2 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 2 4 3 1 0 2 4 3), 42425075118941),
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 11538142937034),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 39935574984793),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 34708077919672),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 42716074168123),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 14383696546835),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 34201799885502),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 55291980269827),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 8339641755510),
  (2, (p5 1 2 3 0 4 3 0 1 2 4), 46735631740340),
  (2, (p5 1 4 3 2 0 4 0 3 2 1), 49312850136120),
  (2, (p5 3 0 1 2 4 1 2 3 0 4), 14384024454403),
  (2, (p5 3 2 1 0 4 3 2 1 0 4), 43058127189021),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 47254315266725),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 19631754695807),
  (4, (p5 0 1 2 3 4 0 1 2 3 4), 4778613453964),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 65989190483441),
  (4, (p5 1 2 0 3 4 2 0 1 3 4), 30181371995303),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 60072523575836),
  (4, (p5 1 4 2 3 0 4 0 2 3 1), 22876924326839),
  (4, (p5 2 0 4 3 1 1 4 0 3 2), 60950193008312),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 34879781644082),
  (4, (p5 2 4 1 3 0 4 2 0 3 1), 19414957302794),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 12455674093736),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 1943917916434),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 41744543577272),
  (4, (p5 3 2 1 0 4 3 2 1 0 4), 25075735363629),
  (4, (p5 4 2 1 3 0 4 2 1 3 0), 4521297467575),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 67757608637838),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 36750058701701)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_2 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 0 0 0 2)) 13119296801 48968 sM5 rsQ5 extra5_2 (bTargetTree 171 174 250 (mkJs4 0 0 0 2)) = true := rfl

private lemma cert5_2 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 0 0 0 2)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 0 0 0 2)) 13119296801 48968 0 993309158617409
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_2 rfl rfl (bTargetTree 171 174 250 (mkJs4 0 0 0 2)) hchk5_2
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 0 0 0 2) u).symm) htree

private def extra5_3 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 45963068290886),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 43887421137337),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 10224110198132),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 51770609047553),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 33386354319025),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 38729272334172),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 52971154179093),
  (2, (p5 0 1 2 3 4 0 1 2 3 4), 8844191796756),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 25965314987345),
  (2, (p5 1 2 3 0 4 3 0 1 2 4), 22353651026196),
  (2, (p5 1 4 2 3 0 4 0 2 3 1), 50024393644094),
  (2, (p5 3 0 4 1 2 1 3 4 0 2), 37615885280688),
  (2, (p5 3 2 1 0 4 3 2 1 0 4), 40194022624335),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 24579235615691),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 18978452373596),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 70363233403111),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 199299279468),
  (4, (p5 1 2 0 3 4 2 0 1 3 4), 30519522549723),
  (4, (p5 1 2 3 0 4 3 0 1 2 4), 4779456418235),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 53345312093687),
  (4, (p5 1 4 2 0 3 3 0 2 4 1), 23445044964686),
  (4, (p5 2 0 4 1 3 1 3 0 4 2), 60698955002733),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 53391297275307),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 635872585703),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 18877761081285),
  (4, (p5 3 2 1 0 4 3 2 1 0 4), 32323011647511),
  (4, (p5 3 4 1 2 0 4 2 3 0 1), 25539228706898),
  (4, (p5 4 0 3 2 1 1 4 3 2 0), 9895229409519),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 67409269864340),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 34041045278140)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_3 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 0 0 1 1)) 17743771674 47749 sM5 rsQ5 extra5_3 (bTargetTree 171 174 250 (mkJs4 0 0 1 1)) = true := rfl

private lemma cert5_3 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 0 0 1 1)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 0 0 1 1)) 17743771674 47749 0 990950676415245
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_3 rfl rfl (bTargetTree 171 174 250 (mkJs4 0 0 1 1)) hchk5_3
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 0 0 1 1) u).symm) htree

private def extra5_4 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 42107023352778),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 39289493828597),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 30255230120367),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 39219883593032),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 31405322893366),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 37834708854988),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 56760970105335),
  (2, (p5 0 1 2 3 4 0 1 2 3 4), 13260306336669),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 40039010820870),
  (2, (p5 1 2 3 0 4 3 0 1 2 4), 11254608625454),
  (2, (p5 1 4 2 3 0 4 0 2 3 1), 51206196993236),
  (2, (p5 3 0 4 1 2 1 3 4 0 2), 23672775549080),
  (2, (p5 3 2 1 0 4 3 2 1 0 4), 41137732868998),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 28984336716987),
  (3, (p5 2 4 1 0 3 3 2 0 4 1), 19001572738173),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 72042525516458),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 2049438740574),
  (4, (p5 1 2 0 3 4 2 0 1 3 4), 20934989099465),
  (4, (p5 1 2 3 0 4 3 0 1 2 4), 23651877864947),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 52278993605754),
  (4, (p5 1 4 2 0 3 3 0 2 4 1), 15262566311920),
  (4, (p5 2 0 4 3 1 1 4 0 3 2), 64189370242868),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 30909510256903),
  (4, (p5 2 3 1 0 4 3 2 0 1 4), 19030192090943),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 7248989627343),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 4232187489557),
  (4, (p5 3 1 4 2 0 4 1 3 0 2), 20232771629350),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 45656293221713),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 65895759464583),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 41987280137670)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_4 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 0 0 1 2)) 17584473131 45508 sM5 rsQ5 extra5_4 (bTargetTree 171 174 250 (mkJs4 0 0 1 2)) = true := rfl

private lemma cert5_4 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 0 0 1 2)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 0 0 1 2)) 17584473131 45508 0 991031918697978
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_4 rfl rfl (bTargetTree 171 174 250 (mkJs4 0 0 1 2)) hchk5_4
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 0 0 1 2) u).symm) htree

private def extra5_5 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 2 4 3 1 0 2 4 3), 50596866239585),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 39643090865713),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 28874091064722),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 43492326354101),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 20676341627604),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 39077085347494),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 53885765918879),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 59593139824757),
  (2, (p5 1 2 3 0 4 3 0 1 2 4), 4698307567466),
  (2, (p5 2 0 3 1 4 1 3 0 2 4), 8569630377517),
  (2, (p5 3 0 2 1 4 1 3 2 0 4), 13755815809508),
  (2, (p5 3 2 1 0 4 3 2 1 0 4), 35928994576903),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 44374261363157),
  (2, (p5 4 1 3 2 0 4 1 3 2 0), 42458430731650),
  (3, (p5 0 3 2 4 1 0 4 2 1 3), 2774397076028),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 16463488686002),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 71691008190905),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 7619291302514),
  (4, (p5 0 3 2 1 4 0 3 2 1 4), 3281950864457),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 56161004549662),
  (4, (p5 1 4 2 0 3 3 0 2 4 1), 51845815820336),
  (4, (p5 2 0 4 3 1 1 4 0 3 2), 63491618048895),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 50777202042980),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 6687108252952),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 20757014800558),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 4253053735306),
  (4, (p5 3 2 1 0 4 3 2 1 0 4), 47102642192051),
  (4, (p5 4 0 3 2 1 1 4 3 2 0), 12309735025485),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 65660348406572),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 25386038182717)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_5 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 0 0 2 2)) 15910068950 42424 sM5 rsQ5 extra5_5 (bTargetTree 171 174 250 (mkJs4 0 0 2 2)) = true := rfl

private lemma cert5_5 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 0 0 2 2)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 0 0 2 2)) 15910068950 42424 0 991885864846476
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_5 rfl rfl (bTargetTree 171 174 250 (mkJs4 0 0 2 2)) hchk5_5
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 0 0 2 2) u).symm) htree

private def extra5_6 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 31275696321279),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 43671139394767),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 26788493833684),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 45876635626394),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 37796622673404),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 35496431092753),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 57685840513245),
  (2, (p5 0 1 2 3 4 0 1 2 3 4), 18988742654848),
  (2, (p5 0 1 4 3 2 0 1 4 3 2), 650504818548),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 38143506928023),
  (2, (p5 1 2 3 0 4 3 0 1 2 4), 10705093739508),
  (2, (p5 1 4 3 2 0 4 0 3 2 1), 52770298562899),
  (2, (p5 3 0 4 1 2 1 3 4 0 2), 25408265709879),
  (2, (p5 3 2 1 0 4 3 2 1 0 4), 39624818912844),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 23743806184212),
  (3, (p5 2 4 1 0 3 3 2 0 4 1), 18354496895150),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 73898860158340),
  (4, (p5 1 2 0 3 4 2 0 1 3 4), 15522423642670),
  (4, (p5 1 2 3 0 4 3 0 1 2 4), 25761785248703),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 37233752763513),
  (4, (p5 1 4 2 3 0 4 0 2 3 1), 32574574193594),
  (4, (p5 2 0 4 1 3 1 3 0 4 2), 58380341470759),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 50750398990605),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 16772979861690),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 23700614492767),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 20350163552964),
  (4, (p5 3 2 1 0 4 3 2 1 0 4), 16524886596980),
  (4, (p5 4 2 1 3 0 4 2 1 3 0), 13423820124122),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 68183734165669),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 28632814318413)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_6 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 0 1 1 1)) 22173444207 46457 sM5 rsQ5 extra5_6 (bTargetTree 171 174 250 (mkJs4 0 1 1 1)) = true := rfl

private lemma cert5_6 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 0 1 1 1)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 0 1 1 1)) 22173444207 46457 0 988691543442226
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_6 rfl rfl (bTargetTree 171 174 250 (mkJs4 0 1 1 1)) hchk5_6
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 0 1 1 1) u).symm) htree

private def extra5_7 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 35179938722249),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 45794348520787),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 18252219354804),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 45068878186151),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 35099901084592),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 33665123685921),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 64890357454417),
  (2, (p5 0 1 2 3 4 0 1 2 3 4), 21899113210663),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 50235678614419),
  (2, (p5 1 4 3 2 0 4 0 3 2 1), 46978287040123),
  (2, (p5 2 3 1 0 4 3 2 0 1 4), 35883629877813),
  (2, (p5 3 0 4 1 2 1 3 4 0 2), 29213607705434),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 25635620746847),
  (3, (p5 0 3 2 4 1 0 4 2 1 3), 3193443398967),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 15403620381083),
  (4, (p5 0 1 2 3 4 0 1 2 3 4), 3310765153138),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 73295573063960),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 6523591964500),
  (4, (p5 1 2 3 0 4 3 0 1 2 4), 20390253759788),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 60735343864546),
  (4, (p5 1 4 2 0 3 3 0 2 4 1), 25178781679301),
  (4, (p5 2 0 4 1 3 1 3 0 4 2), 54754431205484),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 54455942109797),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 6662715012370),
  (4, (p5 3 1 4 2 0 4 1 3 0 2), 28522099160956),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 19792201057634),
  (4, (p5 3 2 1 0 4 3 2 1 0 4), 28104322376808),
  (4, (p5 4 0 3 2 1 1 4 3 2 0), 11757010429109),
  (4, (p5 4 2 1 0 3 3 2 1 4 0), 26705423622264),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 62981608021418)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_7 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 0 1 1 2)) 20463077525 43149 sM5 rsQ5 extra5_7 (bTargetTree 171 174 250 (mkJs4 0 1 1 2)) = true := rfl

private lemma cert5_7 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 0 1 1 2)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 0 1 1 2)) 20463077525 43149 0 989563830465343
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_7 rfl rfl (bTargetTree 171 174 250 (mkJs4 0 1 1 2)) hchk5_7
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 0 1 1 2) u).symm) htree

private def extra5_8 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 43615521059391),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 37515355002400),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 5394568284221),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 38743840980877),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 57654424882233),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 40094512329723),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 53737893853843),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 68159401232511),
  (2, (p5 2 3 1 0 4 3 2 0 1 4), 31949501119804),
  (2, (p5 3 0 2 1 4 1 3 2 0 4), 9209070504178),
  (2, (p5 3 0 4 1 2 1 3 4 0 2), 50083045945299),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 1809327652711),
  (2, (p5 4 1 3 2 0 4 1 3 2 0), 48304158968339),
  (3, (p5 0 3 2 4 1 0 4 2 1 3), 8254575993056),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 10792026513674),
  (4, (p5 0 1 2 3 4 0 1 2 3 4), 7875111124110),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 82220984355487),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 5697880118561),
  (4, (p5 1 2 0 3 4 2 0 1 3 4), 4207251259940),
  (4, (p5 1 2 3 0 4 3 0 1 2 4), 24661048436973),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 26977156286243),
  (4, (p5 1 4 2 3 0 4 0 2 3 1), 42964193374937),
  (4, (p5 2 0 4 1 3 1 3 0 4 2), 61417998598276),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 22541984606447),
  (4, (p5 2 3 1 0 4 3 2 0 1 4), 25491313127467),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 19894209368448),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 32527096393483),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 36217595493854),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 64807002344764),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 28372624140079)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_8 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 0 1 2 2)) 17273189511 43324 sM5 rsQ5 extra5_8 (bTargetTree 171 174 250 (mkJs4 0 1 2 2)) = true := rfl

private lemma cert5_8 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 0 1 2 2)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 0 1 2 2)) 17273189511 43324 0 991190673351329
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_8 rfl rfl (bTargetTree 171 174 250 (mkJs4 0 1 2 2)) hchk5_8
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 0 1 2 2) u).symm) htree

private def extra5_9 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 31231056608837),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 50096501829256),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 52980440454440),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 52517369767870),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 28165769761630),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 60029061828571),
  (2, (p5 0 1 2 3 4 0 1 2 3 4), 10392208544124),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 31452253238157),
  (2, (p5 1 4 3 2 0 4 0 3 2 1), 66673033497887),
  (2, (p5 3 2 0 1 4 2 3 1 0 4), 37953239760483),
  (2, (p5 4 0 1 3 2 1 2 4 3 0), 13234473537040),
  (2, (p5 4 0 2 3 1 1 4 2 3 0), 33532867979464),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 15814270077610),
  (3, (p5 0 4 1 2 3 0 2 3 4 1), 1003044953242),
  (3, (p5 0 4 3 2 1 0 4 3 2 1), 3056706154742),
  (3, (p5 2 4 1 0 3 3 2 0 4 1), 15637233052059),
  (4, (p5 0 1 2 3 4 0 1 2 3 4), 11029891400891),
  (4, (p5 0 1 3 2 4 0 1 3 2 4), 25531871808855),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 37384573267597),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 18723445890253),
  (4, (p5 1 0 4 2 3 1 0 3 4 2), 35338699454059),
  (4, (p5 1 2 3 0 4 3 0 1 2 4), 72950025995323),
  (4, (p5 2 0 4 3 1 1 4 0 3 2), 47831162740058),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 53066039572263),
  (4, (p5 3 0 4 1 2 1 3 4 0 2), 27340957569958),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 41596551501590),
  (4, (p5 3 1 4 0 2 3 1 4 0 2), 9854261967140),
  (4, (p5 4 0 3 2 1 1 4 3 2 0), 4915032246028),
  (4, (p5 4 2 1 0 3 3 2 1 4 0), 40619023158645),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 63603324333917)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_9 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 0 2 2 2)) 12638447163 48960 sM5 rsQ5 extra5_9 (bTargetTree 171 174 250 (mkJs4 0 2 2 2)) = true := rfl

private lemma cert5_9 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 0 2 2 2)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 0 2 2 2)) 12638447163 48960 0 993554391951989
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_9 rfl rfl (bTargetTree 171 174 250 (mkJs4 0 2 2 2)) hchk5_9
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 0 2 2 2) u).symm) htree

private def extra5_10 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 36784821140027),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 42136813643467),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 12819211254457),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 45480286065010),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 45748005868214),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 37186940495284),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 59499583397781),
  (2, (p5 0 1 2 3 4 0 1 2 3 4), 17571656002861),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 55172030622547),
  (2, (p5 2 0 4 3 1 1 4 0 3 2), 3319887890013),
  (2, (p5 3 0 4 1 2 1 3 4 0 2), 36812554076376),
  (2, (p5 3 2 1 0 4 3 2 1 0 4), 36116821480400),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 14163568151010),
  (2, (p5 4 1 3 2 0 4 1 3 2 0), 47157620466377),
  (3, (p5 0 2 3 4 1 0 4 1 2 3), 1378990209621),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 16577197021715),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 72445051869803),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 7351448890407),
  (4, (p5 1 2 3 0 4 3 0 1 2 4), 3041183175518),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 59185955144796),
  (4, (p5 1 4 2 0 3 3 0 2 4 1), 42073288640267),
  (4, (p5 2 0 4 1 3 1 3 0 4 2), 57237721474984),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 51298953733465),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 16879153441288),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 18440946696738),
  (4, (p5 3 2 1 0 4 3 2 1 0 4), 44300292977511),
  (4, (p5 4 0 3 2 1 1 4 3 2 0), 8449197397113),
  (4, (p5 4 2 1 3 0 4 2 1 3 0), 6778770698351),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 64988153474341),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 26845318991398)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_10 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 1 1 1 1)) 25016814912 44672 sM5 rsQ5 extra5_10 (bTargetTree 171 174 250 (mkJs4 1 1 1 1)) = true := rfl

private lemma cert5_10 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 1 1 1 1)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 1 1 1 1)) 25016814912 44672 0 987241424391140
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_10 rfl rfl (bTargetTree 171 174 250 (mkJs4 1 1 1 1)) hchk5_10
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 1 1 1 1) u).symm) htree

private def extra5_11 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 48947626837534),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 33119379095904),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 11480046170954),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 35908762075440),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 53169743629046),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 39591609924447),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 56230806659731),
  (2, (p5 0 3 4 2 1 0 4 3 1 2), 41431147422512),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 64739859975708),
  (2, (p5 1 2 3 0 4 3 0 1 2 4), 2616217470741),
  (2, (p5 2 3 1 0 4 3 2 0 1 4), 35339208786812),
  (2, (p5 3 0 2 1 4 1 3 2 0 4), 12978665620021),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 6461082070565),
  (2, (p5 4 1 3 2 0 4 1 3 2 0), 46403996216502),
  (3, (p5 0 3 2 4 1 0 4 2 1 3), 5755333990783),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 12656615494411),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 77456918966587),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 13825609978716),
  (4, (p5 1 2 3 0 4 3 0 1 2 4), 13158122946791),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 45360231677840),
  (4, (p5 1 4 2 0 3 3 0 2 4 1), 39414552797359),
  (4, (p5 2 0 4 1 3 1 3 0 4 2), 62763306891542),
  (4, (p5 2 1 0 3 4 2 1 0 3 4), 4323949114033),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 8170779887597),
  (4, (p5 2 3 1 0 4 3 2 0 1 4), 33372587515170),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 22388382053208),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 12868887765822),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 52425575720871),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 64969686946245),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 31557769823184)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_11 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 1 1 1 2)) 21791247998 41124 sM5 rsQ5 extra5_11 (bTargetTree 171 174 250 (mkJs4 1 1 1 2)) = true := rfl

private lemma cert5_11 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 1 1 1 2)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 1 1 1 2)) 21791247998 41124 0 988886463526076
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_11 rfl rfl (bTargetTree 171 174 250 (mkJs4 1 1 1 2)) hchk5_11
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 1 1 1 2) u).symm) htree

private def extra5_12 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 20680578836987),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 42805037064491),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 37701887896711),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 26672057914397),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 50975442333975),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 42885237025340),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 54978751659667),
  (2, (p5 0 1 3 2 4 0 1 3 2 4), 28704997385711),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 58079547068621),
  (2, (p5 1 3 2 0 4 3 0 2 1 4), 18705453384332),
  (2, (p5 2 3 1 0 4 3 2 0 1 4), 34298767307805),
  (2, (p5 3 0 4 1 2 1 3 4 0 2), 11702055394756),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 10125683626425),
  (2, (p5 4 1 3 2 0 4 1 3 2 0), 47879185155896),
  (3, (p5 0 3 2 4 1 0 4 2 1 3), 8241636649315),
  (3, (p5 0 3 4 1 2 0 3 4 1 2), 4631520310209),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 6195364187440),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 80842725978487),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 19684867516837),
  (4, (p5 0 3 2 1 4 0 3 2 1 4), 7193401222935),
  (4, (p5 1 2 3 0 4 3 0 1 2 4), 35501874945219),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 8591111191033),
  (4, (p5 1 4 2 3 0 4 0 2 3 1), 43338388828490),
  (4, (p5 2 0 4 1 3 1 3 0 4 2), 62074599968838),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 39399309559996),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 30348538800008),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 41339884505021),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 25196435236579),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 66469077757970),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 26024807984865)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_12 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 1 1 2 2)) 17121124152 42922 sM5 rsQ5 extra5_12 (bTargetTree 171 174 250 (mkJs4 1 1 2 2)) = true := rfl

private lemma cert5_12 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 1 1 2 2)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 1 1 2 2)) 17121124152 42922 0 991268226698356
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_12 rfl rfl (bTargetTree 171 174 250 (mkJs4 1 1 2 2)) hchk5_12
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 1 1 2 2) u).symm) htree

private def extra5_13 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 37609230121548),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 40742215307182),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 15290241411229),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 25547336613982),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 64359183534301),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 36170501368652),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 54703399752368),
  (2, (p5 0 1 2 3 4 0 1 2 3 4), 4264678675553),
  (2, (p5 1 2 0 3 4 2 0 1 3 4), 75309707289843),
  (2, (p5 1 4 3 2 0 4 0 3 2 1), 43616212090267),
  (2, (p5 2 0 4 3 1 1 4 0 3 2), 179957255950),
  (2, (p5 3 0 4 1 2 1 3 4 0 2), 53151368934015),
  (2, (p5 3 2 0 1 4 2 3 1 0 4), 32379849528273),
  (3, (p5 0 2 3 4 1 0 4 1 2 3), 6655441392328),
  (3, (p5 2 4 1 0 3 3 2 0 4 1), 13264385224598),
  (4, (p5 0 1 3 2 4 0 1 3 2 4), 1686113972426),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 89438609267893),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 10152312998294),
  (4, (p5 1 3 0 2 4 2 0 3 1 4), 9190256560141),
  (4, (p5 1 3 2 0 4 3 0 2 1 4), 51840339824955),
  (4, (p5 1 4 2 3 0 4 0 2 3 1), 37861739112859),
  (4, (p5 2 0 4 1 3 1 3 0 4 2), 60903036127092),
  (4, (p5 2 3 0 1 4 2 3 0 1 4), 37848451415740),
  (4, (p5 2 3 1 0 4 3 2 0 1 4), 9969460503413),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 18241364027442),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 51520252416492),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 14887402555829),
  (4, (p5 4 0 3 1 2 1 3 4 2 0), 5070505972127),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 65397140488758),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 27118643614879)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_13 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 1 2 2 2)) 11040515007 43128 sM5 rsQ5 extra5_13 (bTargetTree 171 174 250 (mkJs4 1 2 2 2)) = true := rfl

private lemma cert5_13 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 1 2 2 2)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 1 2 2 2)) 11040515007 43128 0 994369337358429
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_13 rfl rfl (bTargetTree 171 174 250 (mkJs4 1 2 2 2)) hchk5_13
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 1 2 2 2) u).symm) htree

private def extra5_14 : List (Fin 5 × Equiv.Perm (Fin 5) × ℤ) := [
  (0, (p5 1 0 3 4 2 1 0 4 2 3), 32568799172078),
  (0, (p5 2 0 1 4 3 1 2 0 4 3), 34777550241194),
  (0, (p5 3 0 4 2 1 1 4 3 0 2), 55863637936930),
  (0, (p5 3 1 4 2 0 4 1 3 0 2), 25761645563208),
  (0, (p5 4 0 2 3 1 1 4 2 3 0), 36159884714375),
  (0, (p5 4 2 1 3 0 4 2 1 3 0), 45241746588302),
  (0, (p5 4 3 0 2 1 2 4 3 1 0), 41257531462281),
  (2, (p5 0 1 2 3 4 0 1 2 3 4), 5013374196040),
  (2, (p5 1 4 2 3 0 4 0 2 3 1), 57736066140862),
  (2, (p5 1 4 3 2 0 4 0 3 2 1), 8286511766243),
  (2, (p5 2 1 0 3 4 2 1 0 3 4), 63586769162021),
  (2, (p5 3 0 4 1 2 1 3 4 0 2), 16165661440884),
  (2, (p5 3 2 0 1 4 2 3 1 0 4), 36638737209670),
  (2, (p5 4 0 3 1 2 1 3 4 2 0), 20771926290608),
  (3, (p5 0 4 3 2 1 0 4 3 2 1), 15468267502515),
  (3, (p5 2 4 1 3 0 4 2 0 3 1), 5491571184734),
  (4, (p5 0 1 2 3 4 0 1 2 3 4), 1479649208778),
  (4, (p5 0 1 3 2 4 0 1 3 2 4), 40661325980032),
  (4, (p5 0 1 4 3 2 0 1 4 3 2), 65894037767680),
  (4, (p5 0 2 1 3 4 0 2 1 3 4), 13022853653216),
  (4, (p5 1 0 4 2 3 1 0 3 4 2), 19364788174861),
  (4, (p5 1 2 0 3 4 2 0 1 3 4), 3839428482042),
  (4, (p5 1 3 2 0 4 3 0 2 1 4), 59544616937099),
  (4, (p5 2 0 4 1 3 1 3 0 4 2), 77916885916148),
  (4, (p5 2 3 1 0 4 3 2 0 1 4), 5384977349545),
  (4, (p5 3 0 4 2 1 1 4 3 0 2), 15519510132185),
  (4, (p5 3 1 0 2 4 2 1 3 0 4), 23542404140339),
  (4, (p5 3 2 0 1 4 2 3 1 0 4), 59868327769332),
  (4, (p5 4 2 3 1 0 4 3 1 2 0), 60688861791472),
  (4, (p5 4 3 1 2 0 4 2 3 1 0), 50655362882433)
]

set_option maxHeartbeats 4000000 in
private lemma hchk5_14 : checkHetRep Q5 W5 (bTargetDen 171 174 250 (mkJs4 2 2 2 2)) 3582920113 42517 sM5 rsQ5 extra5_14 (bTargetTree 171 174 250 (mkJs4 2 2 2 2)) = true := rfl

private lemma cert5_14 : HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (mkJs4 2 2 2 2)) := by
  have htree := proj_point_hasProjMix X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
    orb5 30 horb5 Q5 (by decide) sM5 hsM5 rsQ5 hrsQ5
    pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
    V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide) h5_err h5_V
    W5 (bTargetDen 171 174 250 (mkJs4 2 2 2 2)) 3582920113 42517 0 998172710757107
    (by decide) (bTargetDen_pos 171 174 250 (by decide) (by norm_num) (by norm_num) _)
    extra5_14 rfl rfl (bTargetTree 171 174 250 (mkJs4 2 2 2 2)) hchk5_14
    (by simp only [Q5, W5]; norm_num [Nat.factorial])
  exact hasProjMix_congr (fun u _ => (bTarget_eq_bTargetTree 171 174 250 (by decide) (by norm_num) (by norm_num) (mkJs4 2 2 2 2) u).symm) htree

private lemma all_sorted_n5 : ∀ js : Fin 4 → Fin 3, Monotone js →
    HasProjMix (bTarget (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) js) := by
  intro js hmono
  have h01 : js 0 ≤ js 1 := hmono (by decide)
  have h12 : js 1 ≤ js 2 := hmono (by decide)
  have h23 : js 2 ≤ js 3 := hmono (by decide)
  have hjs : js = mkJs4 (js 0) (js 1) (js 2) (js 3) := by
    ext i; fin_cases i <;> rfl
  rw [hjs]
  generalize js 0 = a0 at h01 ⊢
  generalize js 1 = a1 at h01 h12 ⊢
  generalize js 2 = a2 at h12 h23 ⊢
  generalize js 3 = a3 at h23 ⊢
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3
  · exact cert5_0
  · exact cert5_1
  · exact cert5_2
  · exact absurd h23 (by decide)
  · exact cert5_3
  · exact cert5_4
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact cert5_5
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h23 (by decide)
  · exact cert5_6
  · exact cert5_7
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact cert5_8
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact cert5_9
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h23 (by decide)
  · exact cert5_10
  · exact cert5_11
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact cert5_12
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact cert5_13
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h12 (by decide)
  · exact absurd h23 (by decide)
  · exact absurd h23 (by decide)
  · exact cert5_14

/-- Unconditional Theorem 1 (`n = 5`) of
`papers/isotropic-zero-error-schmidt/rank-five-full-heterogeneous-boxes`:
exact rank-5 Bell-surface threshold across the full 4D box `I_5^4` (`I_5 = [171/250, 87/125]`),
full 5D box `I_5^5`, and `l_∞` cube of radius `29/5000` around `f_5 = 5^{1/5} / 2`. -/
theorem thm_full_het_box_n5 :
    (∀ F : Fin 5 → ℝ,
      (∀ i : Fin 4, (171 / 250 : ℝ) ≤ F i.succ ∧ F i.succ ≤ (87 / 125 : ℝ)) →
      (1 / 4 : ℝ) < 5 / (2 * ∏ i : Fin 4, (2 * F i.succ)) ∧
      5 / (2 * ∏ i : Fin 4, (2 * F i.succ)) < 1) ∧
    (∀ F : Fin 5 → ℝ,
      (∀ i : Fin 4, (171 / 250 : ℝ) ≤ F i.succ ∧ F i.succ ≤ (87 / 125 : ℝ)) →
      (1 / 4 : ℝ) ≤ F 0 → F 0 ≤ 1 →
      (IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ↔
        F 0 ≤ 5 / (2 * ∏ i : Fin 4, (2 * F i.succ))) ∧
      ((4 : ℝ) < ∏ i : Fin 5, (2 * F i) →
        ∏ i : Fin 5, (2 * F i) ≤ 5 →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) F))) ∧
    (∀ F : Fin 5 → ℝ,
      (∀ i : Fin 5, (171 / 250 : ℝ) ≤ F i ∧ F i ≤ (87 / 125 : ℝ)) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) F)) ↔
        ∏ i : Fin 5, (2 * F i) ≤ 5)) ∧
    (∀ F : Fin 5 → ℝ,
      (∀ i : Fin 5, |F i - f5_exact| ≤ (29 / 5000 : ℝ)) →
      ∀ i : Fin 5, (171 / 250 : ℝ) ≤ F i ∧ F i ≤ (87 / 125 : ℝ)) := by
  have hhi : (87 / 125 : ℝ) = ((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ) := by norm_num
  have hlo : (171 / 250 : ℝ) = ((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ) := by norm_num
  rw [hlo, hhi]
  exact fullHetBox_theorem (((171 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((174 : ℤ) : ℝ) / ((250 : ℤ) : ℝ))
    (29 / 5000 : ℝ) f5_exact
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    f5_exact_pow (by unfold f5_exact; positivity)
    all_sorted_n5

end IsotropicZeroErrorSchmidt.FullHetBoxN5
