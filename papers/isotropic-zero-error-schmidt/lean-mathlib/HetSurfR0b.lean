import Mathlib
import GramFactorTwirlCore
import GramFactorCertCore
import HetSurfCore
import HetSurfData
import HetSurfR0a

namespace IsotropicZeroErrorSchmidt.HetSurfR0b

open Matrix BigOperators IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.HetSurfCore
  IsotropicZeroErrorSchmidt.HetSurfData
  IsotropicZeroErrorSchmidt.HetSurfR0a

private def pivK_r0_022 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨11, by decide⟩ ⟨9, by decide⟩
private def pivP_r0_022 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm1 pm2 pm5 pm14 pm17 pm18 pm19 pm11 pm3 pm7 pm8 pm12 pm21 pm10 pm22
private def V_r0_022 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 (-84396) 22710 21604 21156 20896 21610 22575 15777 21014 21603 22445 15553 23204 15200 15194 30426)
    (t4 685593 (-203012) (-202910) (-128981) (-203128) (-128752) (-128873) (-179254) (-203061) (-128820) (-128924) (-179197) (-128712) (-179050) (-179282) (-131172))
    (t4 (-154495) 48592 48591 24368 48556 24414 24402 43887 48591 24368 24545 43771 24402 43887 43744 21652)
    (t4 975563 (-288810) (-286557) (-185089) (-285593) (-185954) (-187817) (-253177) (-286505) (-184962) (-187089) (-253778) (-187872) (-253299) (-252384) (-192296))
    (t4 1096579 (-328833) (-326999) (-200663) (-327245) (-200463) (-201978) (-291006) (-326408) (-201109) (-202860) (-290716) (-202606) (-290430) (-289670) (-201445))
    (t4 (-980941) 293959 292846 179517 292556 179743 180659 259857 292794 179389 180514 260378 180714 259979 259468 180007)
    (t4 (-980540) 293765 291795 180180 292294 179752 181553 259494 291946 180019 181851 259451 181392 259290 258365 181680)
    (t4 24908 (-7407) (-7405) (-4627) (-7370) (-4490) (-4661) (-6692) (-7405) (-4627) (-4621) (-6576) (-4661) (-6692) (-6549) (-4489))
    (t4 (-181966) 53740 51757 35885 50928 36629 38279 45677 51757 35885 37606 46090 38279 45677 44996 40558)
    (t4 (-358740) 107595 109209 63508 109537 63276 61925 98329 109209 63508 62213 98345 61925 98329 98797 58287)
    (t4 604849 (-181212) (-180843) (-110397) (-180343) (-110909) (-111209) (-160459) (-180843) (-110397) (-110823) (-160888) (-111209) (-160459) (-160246) (-110164))
    (t4 (-180295) 54391 54562 31986 54152 32353 32208 48672 53409 32947 32837 48510 33170 48306 48335 31298)
    (t4 (-250339) 75077 73763 46287 74696 45550 46643 66933 74916 45326 46474 67121 45681 67298 66840 44950)
    (t4 402290 (-120580) (-119437) (-74093) (-119961) (-73723) (-74671) (-106163) (-119437) (-74093) (-75131) (-106189) (-74671) (-106163) (-105732) (-75432))
    (t4 146484 (-46474) (-46474) (-22470) (-46474) (-22470) (-22470) (-42052) (-46474) (-22470) (-22470) (-42052) (-22470) (-42052) (-42052) (-19286))
    (t4 (-764452) 226500 226500 143435 226500 143435 143435 200176 226500 143435 143435 200176 143435 200176 200176 145426)
private def w0_r0_022 : BinTree ℤ 4 :=
  t4 603742489593312 4558892474182134 3854637231866846 761260567528502 3213063653756945 4802853371299274 2424876647155769 5542302009417647 680358435326347 366111137127469 634237731257815 299827158560249 4707104875907 53151649675886 1928548184316260 3789583394249638
private def cCols_r0_022 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r0_022 j)) (permG2 (evalTree pivP_r0_022 j) u)))
private def cRows_r0_022 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r0_022 j) u))
private def bNum_r0_022 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 14947 56 20000 (fn3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r0_022 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r0_022 id V_r0_022 = true := rfl
private lemma hAbs_r0_022 : checkRowsAbsScaled 4979010 V_r0_022 = true := rfl
private lemma hWMin_r0_022 : checkAllGe 4707104875907 w0_r0_022 = true := rfl
private lemma hWSum_r0_022 : decide (sumTree w0_r0_022 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r0_022 : checkResTree 10000000000000000 10000000000000000 1280000000000000000000000000000 2 w0_r0_022 cRows_r0_022 bNum_r0_022 = true := rfl
theorem cert_0_2_2 :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 1280000000000000000000000000000 4979010 2 4707104875907
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r0_022 pivP_r0_022
    (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
    cCols_r0_022 cRows_r0_022 bNum_r0_022 w0_r0_022 V_r0_022
    (fun j u => by simp [cCols_r0_022, evalTree_buildTree])
    (fun u j => by simp [cRows_r0_022, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r0_022, evalTree_buildTree]
      simpa [show (1280000000000000000000000000000 : ℝ) = (20000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 14947 56 20000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r0_022 hAbs_r0_022 hWMin_r0_022 hWSum_r0_022 hRes_r0_022
    (by norm_num) (by norm_num)

private def pivK_r0_111 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨12, by decide⟩ ⟨7, by decide⟩ ⟨10, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨11, by decide⟩ ⟨9, by decide⟩
private def pivP_r0_111 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm1 pm2 pm5 pm14 pm15 pm17 pm19 pm23 pm17 pm10 pm5 pm20 pm9 pm14 pm4 pm22
private def V_r0_111 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 (-129701) 39749 41903 20420 40744 21382 19654 37010 41980 20351 18624 37402 19665 36974 37359 16704)
    (t4 (-114035) 35304 36226 18002 37337 17080 16227 33602 36327 17910 17240 33144 16242 33554 34015 13711)
    (t4 506254 (-146423) (-146448) (-101297) (-144280) (-103096) (-102961) (-125072) (-143447) (-103621) (-103669) (-124946) (-105618) (-124146) (-124447) (-114614))
    (t4 11841 (-3701) (-3686) (-1898) (-3797) (-1805) (-1652) (-3627) (-3853) (-1746) (-1776) (-3507) (-1676) (-3548) (-3660) (-1119))
    (t4 1006844 (-301304) (-303686) (-181329) (-304467) (-180640) (-178781) (-272815) (-304230) (-180837) (-178978) (-272740) (-178333) (-272702) (-273309) (-171084))
    (t4 (-670368) 198667 197718 127224 196304 128356 129003 171088 194761 129508 130338 170988 131665 170141 170268 138024)
    (t4 (-945490) 282471 284204 171704 284625 171484 169981 253948 284770 171192 169871 254132 169536 253825 254430 165383)
    (t4 916939 (-273805) (-275271) (-166968) (-275506) (-166902) (-165613) (-245252) (-275348) (-166898) (-165792) (-245592) (-165624) (-245216) (-245774) (-162645))
    (t4 (-205722) 62717 64721 33243 66114 32087 30480 61868 67264 31128 29521 62233 28269 62747 63105 20513)
    (t4 (-50921) 16498 16257 7530 15591 8094 8373 14159 16147 7629 7908 14336 8357 14211 13804 7622)
    (t4 216740 (-67198) (-67188) (-35411) (-69013) (-33897) (-33990) (-62992) (-69703) (-33321) (-33415) (-63211) (-31775) (-63884) (-63518) (-25790))
    (t4 104050 (-31896) (-33668) (-16368) (-32571) (-17289) (-15868) (-29490) (-33587) (-16441) (-15020) (-29812) (-15856) (-29529) (-29845) (-13665))
    (t4 (-95665) 29527 30403 14862 31013 14356 13652 29238 30363 14898 14195 29032 13647 29257 29414 9133)
    (t4 67314 (-20637) (-21514) (-10681) (-22124) (-10175) (-9472) (-19794) (-21474) (-10717) (-10014) (-19588) (-9466) (-19813) (-19970) (-8316))
    (t4 146493 (-46477) (-46477) (-22472) (-46477) (-22472) (-22472) (-42054) (-46477) (-22472) (-22472) (-42054) (-22472) (-42054) (-42054) (-19288))
    (t4 (-764474) 226506 226506 143439 226506 143439 143439 200182 226506 143439 143439 200182 143439 200182 200182 145431)
private def w0_r0_111 : BinTree ℤ 4 :=
  t4 4996226540043623 2635018270799145 2881139173160917 5560174208620128 364818602545931 1865807571029507 5055319083596583 3251656363899702 384397953043193 696750724059263 270462418700528 488593853635141 203545042810752 96406137746919 2278227310316008 2364969307222658
private def cCols_r0_111 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r0_111 j)) (permG2 (evalTree pivP_r0_111 j) u)))
private def cRows_r0_111 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r0_111 j) u))
private def bNum_r0_111 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 14947 56 20000 (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r0_111 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r0_111 id V_r0_111 = true := rfl
private lemma hAbs_r0_111 : checkRowsAbsScaled 4562079 V_r0_111 = true := rfl
private lemma hWMin_r0_111 : checkAllGe 96406137746919 w0_r0_111 = true := rfl
private lemma hWSum_r0_111 : decide (sumTree w0_r0_111 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r0_111 : checkResTree 10000000000000000 10000000000000000 1280000000000000000000000000000 2 w0_r0_111 cRows_r0_111 bNum_r0_111 = true := rfl
theorem cert_1_1_1 :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 1280000000000000000000000000000 4562079 2 96406137746919
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r0_111 pivP_r0_111
    (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
    cCols_r0_111 cRows_r0_111 bNum_r0_111 w0_r0_111 V_r0_111
    (fun j u => by simp [cCols_r0_111, evalTree_buildTree])
    (fun u j => by simp [cRows_r0_111, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r0_111, evalTree_buildTree]
      simpa [show (1280000000000000000000000000000 : ℝ) = (20000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 14947 56 20000 (by norm_num) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩) u)
    hErr_r0_111 hAbs_r0_111 hWMin_r0_111 hWSum_r0_111 hRes_r0_111
    (by norm_num) (by norm_num)

private def pivK_r0_112 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨12, by decide⟩ ⟨8, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨11, by decide⟩ ⟨11, by decide⟩ ⟨9, by decide⟩
private def pivP_r0_112 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm2 pm4 pm5 pm15 pm17 pm18 pm19 pm22 pm17 pm3 pm13 pm21 pm1 pm16 pm8
private def V_r0_112 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 (-37440) 11970 8842 7993 12395 5016 7626 10690 12501 4928 7538 10723 4744 11711 10720 4618)
    (t4 35637 (-12026) (-9712) (-5845) (-11911) (-3999) (-5894) (-11544) (-11142) (-4641) (-6536) (-11300) (-4873) (-11858) (-10874) (-2922))
    (t4 (-34058) 11527 9270 5551 11412 3764 5600 11111 10700 4346 6365 10747 4578 11425 10321 2853)
    (t4 763870 (-226352) (-226413) (-143239) (-226314) (-143322) (-143259) (-200049) (-226229) (-143222) (-143342) (-200160) (-143425) (-200129) (-200010) (-145137))
    (t4 711165 (-206388) (-208619) (-139454) (-209298) (-138852) (-137026) (-180662) (-212411) (-136255) (-134428) (-181649) (-133827) (-181612) (-182570) (-144112))
    (t4 (-872517) 259200 264513 159516 258736 164301 159903 226283 260670 162564 158166 227424 162951 225342 227277 167037)
    (t4 (-1465) 483 544 129 445 212 332 344 360 295 232 456 315 425 305 333)
    (t4 (-710476) 206240 208413 139263 209149 138785 136835 180438 212205 136064 134297 181544 133637 181388 182466 143983)
    (t4 727571 (-213694) (-215880) (-138056) (-213656) (-140048) (-138259) (-187729) (-215696) (-138222) (-136433) (-188904) (-138242) (-187810) (-188753) (-142294))
    (t4 66264 (-21922) (-23029) (-7839) (-20666) (-9811) (-8887) (-19567) (-18975) (-11223) (-10299) (-19032) (-12271) (-18283) (-18634) (-8437))
    (t4 (-2117) 2043 3151 (-3166) 787 (-1194) (-2118) 3113 (-904) 217 (-707) 2577 1265 1828 2179 (-2883))
    (t4 (-21746) 5621 5713 5285 7395 3881 3804 5977 7719 3611 3534 6079 2130 6612 6641 2569)
    (t4 (-6607) 3269 3177 (-1104) 1495 300 377 3468 1171 570 647 3365 2051 2832 2803 (-1752))
    (t4 65321 (-21721) (-19767) (-9299) (-21721) (-7669) (-9299) (-21775) (-19767) (-9299) (-10930) (-21156) (-9299) (-21775) (-21156) (-3755))
    (t4 81174 (-24756) (-26710) (-13173) (-24756) (-14803) (-13173) (-20280) (-26710) (-13173) (-11543) (-20899) (-13173) (-20280) (-20899) (-15533))
    (t4 (-764477) 226507 226507 143439 226507 143439 143439 200183 226507 143439 143439 200183 143439 200183 200183 145431)
private def w0_r0_112 : BinTree ℤ 4 :=
  t4 4304847192056342 3596894859831101 2084164654169038 2519542121758118 4980840902855140 836161239007939 5694005549095245 477201792381251 1835680084143073 896175024490799 884178630444435 101167851672238 222613918765254 198454182873234 1944443562195336 2942252168531456
private def cCols_r0_112 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r0_112 j)) (permG2 (evalTree pivP_r0_112 j) u)))
private def cRows_r0_112 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r0_112 j) u))
private def bNum_r0_112 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 14947 56 20000 (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r0_112 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r0_112 id V_r0_112 = true := rfl
private lemma hAbs_r0_112 : checkRowsAbsScaled 3956400 V_r0_112 = true := rfl
private lemma hWMin_r0_112 : checkAllGe 101167851672238 w0_r0_112 = true := rfl
private lemma hWSum_r0_112 : decide (sumTree w0_r0_112 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r0_112 : checkResTree 10000000000000000 10000000000000000 1280000000000000000000000000000 2 w0_r0_112 cRows_r0_112 bNum_r0_112 = true := rfl
theorem cert_1_1_2 :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 1280000000000000000000000000000 3956400 2 101167851672238
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r0_112 pivP_r0_112
    (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
    cCols_r0_112 cRows_r0_112 bNum_r0_112 w0_r0_112 V_r0_112
    (fun j u => by simp [cCols_r0_112, evalTree_buildTree])
    (fun u j => by simp [cRows_r0_112, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r0_112, evalTree_buildTree]
      simpa [show (1280000000000000000000000000000 : ℝ) = (20000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 14947 56 20000 (by norm_num) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r0_112 hAbs_r0_112 hWMin_r0_112 hWSum_r0_112 hRes_r0_112
    (by norm_num) (by norm_num)

private def pivK_r0_122 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨12, by decide⟩ ⟨8, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨11, by decide⟩ ⟨9, by decide⟩
private def pivP_r0_122 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm1 pm2 pm5 pm14 pm17 pm18 pm19 pm22 pm17 pm3 pm7 pm9 pm19 pm21 pm10 pm22
private def V_r0_122 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 248498 (-72991) (-74871) (-46221) (-72958) (-47813) (-46257) (-64551) (-72958) (-47813) (-46257) (-64551) (-47730) (-63945) (-64630) (-48716))
    (t4 (-125375) 39848 39932 19049 39848 19131 19049 36089 39914 19064 19165 35972 19064 36085 35972 16457)
    (t4 784176 (-232344) (-232320) (-147151) (-232397) (-147086) (-147095) (-205388) (-232331) (-146970) (-147162) (-205506) (-147101) (-205520) (-205381) (-148900))
    (t4 224779 (-68764) (-69882) (-37763) (-68923) (-38568) (-37594) (-61819) (-68989) (-38501) (-37710) (-61701) (-38360) (-61478) (-61480) (-36613))
    (t4 (-1339640) 401586 400536 244554 401813 243432 244312 356476 400751 244181 245245 356529 244208 356501 356147 241407)
    (t4 (-280970) 85190 86038 48928 84614 50117 49543 75473 84614 50117 49543 75473 50597 75056 74864 49931)
    (t4 (-219709) 65519 64435 41352 65533 40594 41337 57815 65467 40478 41404 57933 40513 58034 57899 41067)
    (t4 1290534 (-387086) (-382910) (-236892) (-386572) (-233950) (-237439) (-345215) (-385510) (-234700) (-238372) (-345269) (-235334) (-345853) (-344512) (-230275))
    (t4 590191 (-176293) (-175105) (-109336) (-176329) (-108281) (-109297) (-156105) (-175093) (-109313) (-110329) (-155714) (-109403) (-155828) (-155628) (-108776))
    (t4 (-190221) 55764 57371 35426 55779 36741 35411 49362 55779 36741 35411 49362 36777 48749 49328 37629)
    (t4 (-335820) 100649 97855 62904 100671 60534 62881 90288 99435 61566 63912 89896 61620 90624 89845 59827)
    (t4 313034 (-93230) (-91778) (-59064) (-93251) (-57816) (-59042) (-82377) (-93251) (-57816) (-59042) (-82377) (-57866) (-82690) (-82329) (-58630))
    (t4 50014 (-14460) (-14102) (-10352) (-13314) (-11003) (-11306) (-11583) (-13314) (-11003) (-11306) (-11583) (-11982) (-11279) (-11201) (-13398))
    (t4 (-391403) 116581 114770 73597 115456 73000 74530 103405 115456 73000 74530 103405 74030 103415 102975 72845)
    (t4 146499 (-46479) (-46479) (-22473) (-46479) (-22473) (-22473) (-42056) (-46479) (-22473) (-22473) (-42056) (-22473) (-42056) (-42056) (-19289))
    (t4 (-764486) 226510 226510 143441 226510 143441 143441 200186 226510 143441 143441 200186 143441 200186 200186 145432)
private def w0_r0_122 : BinTree ℤ 4 :=
  t4 4526684436763836 3965574799023026 1563760929766419 3963365712811831 4261825525470650 1798001695002363 5445207662068085 335513865610560 203081521926087 1018176869099053 466021760827654 30522167239642 112171388739174 216247822733688 1936341437235001 3801706050912929
private def cCols_r0_122 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r0_122 j)) (permG2 (evalTree pivP_r0_122 j) u)))
private def cRows_r0_122 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r0_122 j) u))
private def bNum_r0_122 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 14947 56 20000 (fn3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r0_122 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r0_122 id V_r0_122 = true := rfl
private lemma hAbs_r0_122 : checkRowsAbsScaled 6077318 V_r0_122 = true := rfl
private lemma hWMin_r0_122 : checkAllGe 30522167239642 w0_r0_122 = true := rfl
private lemma hWSum_r0_122 : decide (sumTree w0_r0_122 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r0_122 : checkResTree 10000000000000000 10000000000000000 1280000000000000000000000000000 2 w0_r0_122 cRows_r0_122 bNum_r0_122 = true := rfl
theorem cert_1_2_2 :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 1280000000000000000000000000000 6077318 2 30522167239642
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r0_122 pivP_r0_122
    (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
    cCols_r0_122 cRows_r0_122 bNum_r0_122 w0_r0_122 V_r0_122
    (fun j u => by simp [cCols_r0_122, evalTree_buildTree])
    (fun u j => by simp [cRows_r0_122, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r0_122, evalTree_buildTree]
      simpa [show (1280000000000000000000000000000 : ℝ) = (20000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 14947 56 20000 (by norm_num) (fn3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r0_122 hAbs_r0_122 hWMin_r0_122 hWSum_r0_122 hRes_r0_122
    (by norm_num) (by norm_num)

private def pivK_r0_222 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨4, by decide⟩ ⟨9, by decide⟩ ⟨13, by decide⟩
private def pivP_r0_222 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm1 pm2 pm5 pm12 pm17 pm18 pm19 pm22 pm19 pm13 pm19 pm7 pm10 pm22 pm14
private def V_r0_222 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 375795 (-111905) (-138015) (-59545) (-138966) (-58798) (-36977) (-77580) (-138967) (-58797) (-36977) (-77580) (-36047) (-78271) (-86292) (-92943))
    (t4 (-419235) 125863 149039 68265 153189 64837 45465 89652 153190 64837 45465 89652 42036 91218 98310 99116)
    (t4 2241013 (-663186) (-717504) (-400372) (-720704) (-397691) (-352381) (-543552) (-717560) (-400326) (-354833) (-542694) (-352335) (-543570) (-560917) (-474433))
    (t4 (-341438) 101285 128107 53207 128107 53207 30840 68328 128282 53232 30681 68246 30681 68246 76882 88014)
    (t4 (-2668217) 791012 871554 468680 875705 465251 398061 634253 872562 467886 400513 633395 397084 634962 660618 576440)
    (t4 2427487 (-717398) (-793731) (-429719) (-797882) (-426291) (-362612) (-568960) (-798560) (-425861) (-361999) (-568785) (-358571) (-570351) (-594674) (-538006))
    (t4 2598749 (-769266) (-848575) (-458327) (-852726) (-454899) (-388567) (-614902) (-852727) (-454898) (-388565) (-614903) (-385137) (-616469) (-641873) (-565307))
    (t4 (-8857) 2713 2929 1391 2960 1537 1185 2253 2785 1512 1343 2336 1306 2207 2414 1652)
    (t4 (-2425000) 716726 792958 429350 797079 425776 362182 568330 797757 425346 361569 568155 358178 569850 594141 537451)
    (t4 117733 (-36178) (-38236) (-18745) (-38236) (-18745) (-17028) (-32228) (-35601) (-20943) (-19226) (-31393) (-19226) (-31393) (-32045) (-18795))
    (t4 (-57890) 17575 19737 8504 19737 8504 6700 16819 17103 10703 8898 15984 8898 15984 16669 8382)
    (t4 (-98504) 29684 31387 16649 31387 16649 15228 26488 31387 16649 15228 26488 15228 26488 27028 15595)
    (t4 52673 (-16860) (-13600) (-10442) (-17121) (-7504) (-10224) (-14573) (-17121) (-7504) (-10224) (-14573) (-7287) (-15689) (-14656) (-7442))
    (t4 161323 (-49626) (-54525) (-24028) (-51004) (-26965) (-22878) (-43881) (-51004) (-26965) (-22878) (-43881) (-25816) (-42766) (-44318) (-26066))
    (t4 354475 (-105173) (-132336) (-55436) (-132336) (-55436) (-32772) (-71668) (-132337) (-55436) (-32771) (-71668) (-32771) (-71668) (-80275) (-90290))
    (t4 (-2310008) 684733 740810 410566 740810 410566 363777 561221 740811 410566 363776 561221 363776 561221 578988 486631)
private def w0_r0_222 : BinTree ℤ 4 :=
  t4 2031179086720177 2661344179332243 2717427559365004 1343624341549988 3053183667066947 4829840829312496 1646280566337342 5427743405661531 552294702333011 718661501270336 845684870725246 460430125593514 1264596508916055 341168282166751 4065944064526283 1810850359393076
private def cCols_r0_222 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r0_222 j)) (permG2 (evalTree pivP_r0_222 j) u)))
private def cRows_r0_222 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r0_222 j) u))
private def bNum_r0_222 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 14947 56 20000 (fn3 ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r0_222 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r0_222 id V_r0_222 = true := rfl
private lemma hAbs_r0_222 : checkRowsAbsScaled 11816193 V_r0_222 = true := rfl
private lemma hWMin_r0_222 : checkAllGe 341168282166751 w0_r0_222 = true := rfl
private lemma hWSum_r0_222 : decide (sumTree w0_r0_222 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r0_222 : checkResTree 10000000000000000 10000000000000000 1280000000000000000000000000000 2 w0_r0_222 cRows_r0_222 bNum_r0_222 = true := rfl
theorem cert_2_2_2 :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 1280000000000000000000000000000 11816193 2 341168282166751
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r0_222 pivP_r0_222
    (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
    cCols_r0_222 cRows_r0_222 bNum_r0_222 w0_r0_222 V_r0_222
    (fun j u => by simp [cCols_r0_222, evalTree_buildTree])
    (fun u j => by simp [cRows_r0_222, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r0_222, evalTree_buildTree]
      simpa [show (1280000000000000000000000000000 : ℝ) = (20000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 14947 56 20000 (by norm_num) (fn3 ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r0_222 hAbs_r0_222 hWMin_r0_222 hWSum_r0_222 hRes_r0_222
    (by norm_num) (by norm_num)

theorem all_sorted_R0 (a0 a1 a2 : Fin 3) (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 a0 a1 a2)) := by
  fin_cases a0
  · fin_cases a1
    · fin_cases a2
      · exact cert_0_0_0
      · exact cert_0_0_1
      · exact cert_0_0_2
    · fin_cases a2
      · exact absurd h12 (by decide)
      · exact cert_0_1_1
      · exact cert_0_1_2
    · fin_cases a2
      · exact absurd h12 (by decide)
      · exact absurd h12 (by decide)
      · exact cert_0_2_2
  · fin_cases a1
    · exact absurd h01 (by decide)
    · fin_cases a2
      · exact absurd h12 (by decide)
      · exact cert_1_1_1
      · exact cert_1_1_2
    · fin_cases a2
      · exact absurd h12 (by decide)
      · exact absurd h12 (by decide)
      · exact cert_1_2_2
  · fin_cases a1
    · exact absurd h01 (by decide)
    · exact absurd h01 (by decide)
    · fin_cases a2
      · exact absurd h12 (by decide)
      · exact absurd h12 (by decide)
      · exact cert_2_2_2

end IsotropicZeroErrorSchmidt.HetSurfR0b
