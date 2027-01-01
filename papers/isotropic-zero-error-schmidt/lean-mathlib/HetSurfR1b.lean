import Mathlib
import GramFactorTwirlCore
import GramFactorCertCore
import HetSurfCore
import HetSurfData
import HetSurfR1a

namespace IsotropicZeroErrorSchmidt.HetSurfR1b

open Matrix BigOperators IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.HetSurfCore
  IsotropicZeroErrorSchmidt.HetSurfData
  IsotropicZeroErrorSchmidt.HetSurfR1a

private def pivK_r1_022 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨24, by decide⟩ ⟨4, by decide⟩ ⟨28, by decide⟩ ⟨29, by decide⟩ ⟨5, by decide⟩ ⟨17, by decide⟩ ⟨23, by decide⟩ ⟨9, by decide⟩ ⟨22, by decide⟩ ⟨19, by decide⟩
private def pivP_r1_022 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm14 pm18 pm19 pm22 pm0 pm12 pm7 pm4 pm14 pm2 pm8 pm22 pm8 pm20 pm21
private def V_r1_022 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 34038 (-8889) (-11001) (-6981) (-10409) (-7490) (-5725) (-7468) (-8938) (-8699) (-6954) (-7005) (-7278) (-6982) (-7621) (-8902))
    (t4 (-55974) 14978 18096 11177 17267 11883 9316 12478 16123 12828 10275 12102 10791 11992 13225 14186)
    (t4 44360 (-11656) (-14319) (-9088) (-13623) (-9683) (-7324) (-9775) (-12515) (-10583) (-8423) (-9278) (-8830) (-9213) (-10433) (-11404))
    (t4 116718 (-34613) (-26336) (-24757) (-12619) (-36031) (-43106) (-33701) (-34516) (-17804) (-24770) (-40600) (-36287) (-36375) (-33576) (-17835))
    (t4 153077 (-42125) (-44670) (-33320) (-54700) (-25071) (-22972) (-36321) (-41879) (-35845) (-33526) (-32579) (-25276) (-35198) (-36243) (-37915))
    (t4 136440 (-41759) (-42811) (-23370) (-43292) (-22971) (-22090) (-35320) (-41661) (-24319) (-23451) (-34806) (-23052) (-34979) (-35289) (-24879))
    (t4 15859 (-4383) (-5129) (-3038) (-4956) (-3182) (-2561) (-3686) (-5087) (-3078) (-2453) (-3717) (-2594) (-3656) (-3907) (-3911))
    (t4 (-41129) 10820 13194 8449 12729 8841 6856 9127 10849 10389 8427 8533 8816 8414 9134 10802)
    (t4 (-129217) 35044 37810 28523 46810 21010 18714 30885 35722 30290 27959 27306 20444 30129 31098 31975)
    (t4 15710 (-5009) (-4747) (-2727) (-4570) (-2875) (-3094) (-3638) (-4147) (-3224) (-3449) (-3500) (-3594) (-3449) (-3363) (-4007))
    (t4 (-1091736) 338418 357608 170807 340572 185048 169006 287895 337669 187340 171466 287011 185671 281820 287630 193040)
    (t4 59143 (-15808) (-18755) (-12128) (-18688) (-12151) (-9738) (-13331) (-15900) (-14634) (-12055) (-12300) (-12075) (-12048) (-13357) (-15510))
    (t4 771902 (-244059) (-267615) (-108928) (-263456) (-112456) (-92729) (-203863) (-243436) (-129010) (-109535) (-197604) (-112970) (-196727) (-203595) (-133005))
    (t4 (-333) 119 112 28 108 31 49 124 171 150 (-15) 4 (-13) 2 140 148)
    (t4 (-7036) 2299 2168 1114 1883 1365 1462 1682 1841 1385 1670 1528 1736 1581 1396 1907)
    (t4 (-21720) 6622 6393 4240 6943 3734 3938 4912 5706 4814 4833 4906 4510 4690 4760 5308)
private def w0_r1_022 : BinTree ℤ 4 :=
  t4 4989818708695897 3123058110517181 2492525873878739 1909855298599731 1518053378173723 148789647399 152046087942795 637941386771688 1353964291213999 105786668968054 547852131149937 2229030667836334 803207257413380 5433044963290454 5546964696047488 2618445587425681
private def cCols_r1_022 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r1_022 j)) (permG2 (evalTree pivP_r1_022 j) u)))
private def cRows_r1_022 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r1_022 j) u))
private def bNum_r1_022 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 37368 75 50000 (fn3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r1_022 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r1_022 id V_r1_022 = true := rfl
private lemma hAbs_r1_022 : checkRowsAbsScaled 4872737 V_r1_022 = true := rfl
private lemma hWMin_r1_022 : checkAllGe 148789647399 w0_r1_022 = true := rfl
private lemma hWSum_r1_022 : decide (sumTree w0_r1_022 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r1_022 : checkResTree 10000000000000000 10000000000000000 781250000000000000000000000000000 2 w0_r1_022 cRows_r1_022 bNum_r1_022 = true := rfl
theorem cert_0_2_2 :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 781250000000000000000000000000000 4872737 2 148789647399
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r1_022 pivP_r1_022
    (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
    cCols_r1_022 cRows_r1_022 bNum_r1_022 w0_r1_022 V_r1_022
    (fun j u => by simp [cCols_r1_022, evalTree_buildTree])
    (fun u j => by simp [cRows_r1_022, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r1_022, evalTree_buildTree]
      simpa [show (781250000000000000000000000000000 : ℝ) = (50000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 37368 75 50000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r1_022 hAbs_r1_022 hWMin_r1_022 hWSum_r1_022 hRes_r1_022
    (by norm_num) (by norm_num)

private def pivK_r1_111 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨25, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨30, by decide⟩ ⟨30, by decide⟩ ⟨26, by decide⟩ ⟨17, by decide⟩ ⟨9, by decide⟩ ⟨27, by decide⟩ ⟨22, by decide⟩ ⟨19, by decide⟩
private def pivP_r1_111 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm14 pm20 pm22 pm22 pm13 pm19 pm21 pm3 pm11 pm1 pm8 pm8 pm5 pm20 pm21
private def V_r1_111 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 109907 (-31421) (-34875) (-20025) (-31354) (-22988) (-20097) (-27152) (-31379) (-22949) (-20075) (-27147) (-22836) (-26136) (-27289) (-24198))
    (t4 305209 (-92881) (-90236) (-55770) (-93078) (-53343) (-55560) (-81025) (-92492) (-53842) (-56017) (-80827) (-53849) (-81618) (-80499) (-53555))
    (t4 285236 (-82787) (-85726) (-54540) (-83298) (-56554) (-53996) (-71812) (-83948) (-55998) (-53605) (-71831) (-55469) (-71180) (-72563) (-58718))
    (t4 534589 (-161058) (-156840) (-100002) (-160502) (-96854) (-100595) (-139380) (-161494) (-96095) (-99575) (-140043) (-96744) (-141104) (-139353) (-97599))
    (t4 231241 (-71463) (-71499) (-39867) (-71461) (-39931) (-39870) (-59403) (-71400) (-39949) (-39919) (-59410) (-39952) (-59367) (-59413) (-41002))
    (t4 936827 (-278978) (-279212) (-175077) (-278917) (-175223) (-175141) (-240804) (-279317) (-174906) (-174736) (-240817) (-175035) (-240723) (-240880) (-181424))
    (t4 (-709492) 210656 210880 133365 211767 132536 132448 183047 212116 132264 132094 183074 131405 183369 183479 135917)
    (t4 152759 (-45026) (-46019) (-28522) (-46167) (-28378) (-27573) (-39458) (-45349) (-29069) (-28245) (-39172) (-28129) (-39222) (-39550) (-29993))
    (t4 (-826617) 244715 248828 153820 244653 157243 153886 211324 244944 156992 153588 211316 157105 209954 211386 163404)
    (t4 581767 (-174132) (-177117) (-105049) (-174101) (-107520) (-105082) (-151157) (-175170) (-106627) (-104154) (-151443) (-106697) (-150480) (-151474) (-109496))
    (t4 (-238131) 71361 71691 43468 71349 43734 43481 62123 70999 44023 43754 61996 44055 61887 62006 44395)
    (t4 25265 (-7554) (-7639) (-4632) (-7553) (-4535) (-4633) (-6619) (-7575) (-4684) (-4601) (-6489) (-4687) (-6597) (-6491) (-4671))
    (t4 (-464083) 139968 135523 87384 139949 83488 87404 120773 140233 83442 87109 120682 83506 122509 120695 85376)
    (t4 504770 (-152057) (-147648) (-95013) (-152089) (-91101) (-94980) (-131237) (-152352) (-90902) (-94711) (-131275) (-91099) (-133107) (-131167) (-93043))
    (t4 (-258053) 79566 79711 44633 79562 44805 44637 66339 79515 44795 44845 66211 44800 66269 66217 46136)
    (t4 (-1171094) 351093 350178 215828 351241 214620 215671 304442 352667 213505 214247 305174 213626 305546 304896 218473)
private def w0_r1_111 : BinTree ℤ 4 :=
  t4 5305860614116361 2523324352681504 2785348780982305 5191991973572319 461356926453847 15580274416366 107460116403248 182727138138061 222207512150023 11107216456950 308455548148987 5427456410502567 2963399653230007 2551972250554864 5131521573568701 205082714644370
private def cCols_r1_111 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r1_111 j)) (permG2 (evalTree pivP_r1_111 j) u)))
private def cRows_r1_111 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r1_111 j) u))
private def bNum_r1_111 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 37368 75 50000 (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r1_111 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r1_111 id V_r1_111 = true := rfl
private lemma hAbs_r1_111 : checkRowsAbsScaled 5302301 V_r1_111 = true := rfl
private lemma hWMin_r1_111 : checkAllGe 11107216456950 w0_r1_111 = true := rfl
private lemma hWSum_r1_111 : decide (sumTree w0_r1_111 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r1_111 : checkResTree 10000000000000000 10000000000000000 781250000000000000000000000000000 2 w0_r1_111 cRows_r1_111 bNum_r1_111 = true := rfl
theorem cert_1_1_1 :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 781250000000000000000000000000000 5302301 2 11107216456950
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r1_111 pivP_r1_111
    (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
    cCols_r1_111 cRows_r1_111 bNum_r1_111 w0_r1_111 V_r1_111
    (fun j u => by simp [cCols_r1_111, evalTree_buildTree])
    (fun u j => by simp [cRows_r1_111, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r1_111, evalTree_buildTree]
      simpa [show (781250000000000000000000000000000 : ℝ) = (50000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 37368 75 50000 (by norm_num) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩) u)
    hErr_r1_111 hAbs_r1_111 hWMin_r1_111 hWSum_r1_111 hRes_r1_111
    (by norm_num) (by norm_num)

private def pivK_r1_112 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨24, by decide⟩ ⟨24, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨30, by decide⟩ ⟨5, by decide⟩ ⟨17, by decide⟩ ⟨31, by decide⟩ ⟨9, by decide⟩ ⟨22, by decide⟩ ⟨19, by decide⟩
private def pivP_r1_112 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm14 pm18 pm22 pm3 pm12 pm22 pm3 pm9 pm13 pm4 pm8 pm4 pm8 pm20 pm21
private def V_r1_112 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 199344 (-56238) (-57786) (-40518) (-56519) (-41506) (-40299) (-50351) (-56605) (-41452) (-40202) (-50318) (-41116) (-50149) (-50550) (-43153))
    (t4 (-36550) 9896 12309 6716 9243 9282 7308 7818 10453 8259 6304 8193 8689 7392 8372 9782)
    (t4 87187 (-24583) (-26626) (-16952) (-24141) (-19013) (-17197) (-21145) (-25054) (-18232) (-16604) (-21276) (-18511) (-20676) (-21661) (-19623))
    (t4 (-26784) 7968 8315 4892 8182 4875 4578 6853 7952 5019 4908 6379 4892 6876 6842 5890)
    (t4 149863 (-45696) (-46086) (-26206) (-45645) (-26563) (-26248) (-39042) (-45637) (-26560) (-26249) (-39040) (-26625) (-38928) (-39018) (-27109))
    (t4 (-137218) 40033 39492 27044 40494 26161 26661 35829 39820 26738 27203 35586 26388 35947 35735 26860)
    (t4 10968 (-3135) (-3332) (-2178) (-3779) (-1805) (-1641) (-2699) (-3133) (-2345) (-2180) (-2491) (-1807) (-2633) (-2698) (-2487))
    (t4 103572 (-30423) (-29784) (-20345) (-29237) (-20761) (-21337) (-26084) (-29087) (-20899) (-21452) (-25998) (-21918) (-25867) (-25631) (-23010))
    (t4 319742 (-94170) (-94564) (-60754) (-94862) (-60421) (-60180) (-82994) (-94940) (-60382) (-60082) (-82959) (-59867) (-83133) (-83187) (-62059))
    (t4 (-498611) 146021 147771 95299 145465 97087 95768 127493 145382 97174 95793 127369 97767 126812 127197 101508)
    (t4 (-683066) 209902 221103 109932 210076 119181 109791 179561 210112 119080 109770 179582 118958 176058 179658 122401)
    (t4 (-47232) 14650 12200 9461 14578 7485 9511 13375 14547 7370 9537 13476 7594 14473 13331 7670)
    (t4 545143 (-170181) (-178880) (-83860) (-169861) (-91324) (-84118) (-145046) (-169781) (-91331) (-84204) (-145043) (-91750) (-142494) (-144831) (-93831))
    (t4 9902 (-2864) (-2866) (-1967) (-2870) (-1961) (-1950) (-2537) (-2848) (-1809) (-1979) (-2668) (-1978) (-2673) (-2530) (-1864))
    (t4 (-22531) 6637 6723 4225 6696 4254 4176 5878 6665 4268 4371 5725 4224 5862 5745 4541)
    (t4 26371 (-7818) (-7988) (-4787) (-7819) (-4970) (-4822) (-6910) (-7847) (-4899) (-4936) (-6520) (-4940) (-6867) (-6774) (-5515))
private def w0_r1_112 : BinTree ℤ 4 :=
  t4 5054699520372342 3057523410072313 2523684777729938 2792943948168016 193839046945622 95006088256523 104948946967892 248788341488238 16323201235921 102366347923085 1286750303686668 2491089381982851 1651368962110580 5483166948548683 5656420329165491 2702959137718319
private def cCols_r1_112 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r1_112 j)) (permG2 (evalTree pivP_r1_112 j) u)))
private def cRows_r1_112 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r1_112 j) u))
private def bNum_r1_112 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 37368 75 50000 (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r1_112 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r1_112 id V_r1_112 = true := rfl
private lemma hAbs_r1_112 : checkRowsAbsScaled 3058231 V_r1_112 = true := rfl
private lemma hWMin_r1_112 : checkAllGe 16323201235921 w0_r1_112 = true := rfl
private lemma hWSum_r1_112 : decide (sumTree w0_r1_112 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r1_112 : checkResTree 10000000000000000 10000000000000000 781250000000000000000000000000000 2 w0_r1_112 cRows_r1_112 bNum_r1_112 = true := rfl
theorem cert_1_1_2 :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 781250000000000000000000000000000 3058231 2 16323201235921
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r1_112 pivP_r1_112
    (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
    cCols_r1_112 cRows_r1_112 bNum_r1_112 w0_r1_112 V_r1_112
    (fun j u => by simp [cCols_r1_112, evalTree_buildTree])
    (fun u j => by simp [cRows_r1_112, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r1_112, evalTree_buildTree]
      simpa [show (781250000000000000000000000000000 : ℝ) = (50000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 37368 75 50000 (by norm_num) (fn3 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r1_112 hAbs_r1_112 hWMin_r1_112 hWSum_r1_112 hRes_r1_112
    (by norm_num) (by norm_num)

private def pivK_r1_122 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨8, by decide⟩ ⟨3, by decide⟩ ⟨28, by decide⟩ ⟨29, by decide⟩ ⟨17, by decide⟩ ⟨23, by decide⟩ ⟨9, by decide⟩ ⟨22, by decide⟩ ⟨19, by decide⟩ ⟨32, by decide⟩
private def pivP_r1_122 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm13 pm14 pm19 pm20 pm22 pm3 pm3 pm4 pm14 pm8 pm22 pm8 pm20 pm21 pm23
private def V_r1_122 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 (-157459) 49061 49310 26253 50206 25494 25286 41537 49269 26276 26067 41237 25492 41385 41465 27332)
    (t4 (-380863) 126114 132919 45378 115780 59709 53985 108598 116889 58627 53080 109106 67406 103900 105671 51850)
    (t4 82440 (-26185) (-26088) (-13046) (-26268) (-12884) (-12931) (-22341) (-26152) (-12982) (-13026) (-22305) (-13048) (-22222) (-21942) (-13579))
    (t4 1970754 (-607215) (-632869) (-317407) (-591035) (-352193) (-330898) (-520708) (-605147) (-340214) (-319122) (-525215) (-354090) (-512468) (-519914) (-349336))
    (t4 (-78526) 25016 24905 12299 25028 12185 12414 21257 24872 12329 12372 21346 12441 21245 20822 12963)
    (t4 234153 (-69390) (-73774) (-41926) (-79012) (-37684) (-34037) (-59911) (-66445) (-48201) (-44385) (-56295) (-40141) (-57459) (-58977) (-48145))
    (t4 120308 (-36440) (-37165) (-21441) (-38405) (-20407) (-19802) (-30735) (-36858) (-21694) (-21092) (-30240) (-20059) (-30640) (-30867) (-22661))
    (t4 28609 (-10731) (-9834) (-2371) (-8930) (-3124) (-3873) (-9230) (-10476) (-1842) (-2584) (-9723) (-3337) (-9427) (-9149) (-1640))
    (t4 (-230755) 69328 72970 40229 77857 36155 33116 60394 67345 44917 41885 57043 37810 58616 59765 44508)
    (t4 (-92346) 28743 29766 14663 29563 14832 13979 24979 29939 14522 13665 25098 13834 25031 25358 14594)
    (t4 345690 (-112864) (-121036) (-42371) (-104932) (-55806) (-48987) (-97253) (-103331) (-57145) (-50330) (-96761) (-63759) (-91643) (-94229) (-50302))
    (t4 (-1938835) 595118 622221 314629 581156 348910 326282 510246 592416 339298 316885 513845 351165 500964 509388 348297)
    (t4 6776 (-1985) (-2157) (-1227) (-2130) (-1250) (-1094) (-1653) (-2047) (-1148) (-1176) (-1765) (-1198) (-1757) (-1673) (-1307))
    (t4 4242959 (-1292139) (-1369417) (-702121) (-1331392) (-733884) (-669394) (-1096057) (-1314897) (-747454) (-683121) (-1090707) (-714896) (-1078912) (-1103277) (-794058))
    (t4 15896 (-5631) (-5224) (-1670) (-5161) (-1768) (-2096) (-5451) (-6623) (-507) (-1012) (-5526) (-928) (-5891) (-5628) (-185))
    (t4 (-4168701) 1269199 1345474 690129 1307675 721715 658051 1076329 1291245 735216 671894 1070862 703309 1059277 1083185 781669)
private def w0_r1_122 : BinTree ℤ 4 :=
  t4 5173842023766526 438116647525321 3236886231018579 475500814790297 2451707302396809 1358033456310650 81746155149911 533372734281343 1415102531930507 50396581268946 1725874479560053 2847272157275674 5454527458540135 4459522363852016 2668957490410442 1158180425447271
private def cCols_r1_122 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r1_122 j)) (permG2 (evalTree pivP_r1_122 j) u)))
private def cRows_r1_122 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r1_122 j) u))
private def bNum_r1_122 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 37368 75 50000 (fn3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r1_122 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r1_122 id V_r1_122 = true := rfl
private lemma hAbs_r1_122 : checkRowsAbsScaled 18964685 V_r1_122 = true := rfl
private lemma hWMin_r1_122 : checkAllGe 50396581268946 w0_r1_122 = true := rfl
private lemma hWSum_r1_122 : decide (sumTree w0_r1_122 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r1_122 : checkResTree 10000000000000000 10000000000000000 781250000000000000000000000000000 2 w0_r1_122 cRows_r1_122 bNum_r1_122 = true := rfl
theorem cert_1_2_2 :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 781250000000000000000000000000000 18964685 2 50396581268946
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r1_122 pivP_r1_122
    (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
    cCols_r1_122 cRows_r1_122 bNum_r1_122 w0_r1_122 V_r1_122
    (fun j u => by simp [cCols_r1_122, evalTree_buildTree])
    (fun u j => by simp [cRows_r1_122, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r1_122, evalTree_buildTree]
      simpa [show (781250000000000000000000000000000 : ℝ) = (50000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 37368 75 50000 (by norm_num) (fn3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r1_122 hAbs_r1_122 hWMin_r1_122 hWSum_r1_122 hRes_r1_122
    (by norm_num) (by norm_num)

private def pivK_r1_222 : BinTree (Fin 79) 4 :=
  t4 ⟨33, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨28, by decide⟩ ⟨18, by decide⟩ ⟨6, by decide⟩ ⟨6, by decide⟩ ⟨34, by decide⟩ ⟨9, by decide⟩ ⟨22, by decide⟩ ⟨13, by decide⟩ ⟨32, by decide⟩
private def pivP_r1_222 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm4 pm0 pm8 pm19 pm20 pm22 pm4 pm9 pm15 pm9 pm21 pm2 pm8 pm20 pm0 pm2
private def V_r1_222 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 (-287519) 87495 89919 49865 91310 48706 46683 74401 89373 50314 48297 73781 47138 74236 75000 52123)
    (t4 241696 (-71530) (-76251) (-42474) (-77264) (-41634) (-37710) (-63467) (-70916) (-46950) (-42999) (-61395) (-41976) (-61808) (-63409) (-48014))
    (t4 (-121527) 36890 38002 21068 38565 20610 19719 31504 36920 21983 21090 30970 20450 31285 31901 22538)
    (t4 2210269 (-668005) (-680787) (-394661) (-688490) (-388090) (-377584) (-564339) (-680595) (-394667) (-384139) (-561659) (-377752) (-564439) (-568211) (-419101))
    (t4 26941 (-8206) (-8340) (-4747) (-8475) (-4634) (-4351) (-7023) (-8360) (-4717) (-4618) (-6847) (-4505) (-6891) (-7072) (-4867))
    (t4 (-2316628) 707900 720025 402777 740674 385419 375268 601124 710766 410306 400337 591119 383162 598105 601650 426456)
    (t4 1083541 (-332215) (-337833) (-186335) (-343103) (-181941) (-177258) (-281548) (-333720) (-189751) (-185078) (-278526) (-180685) (-280223) (-282027) (-197467))
    (t4 (-205202) 60481 64827 36131 65682 35411 31798 54030 59819 40323 36684 52115 35964 52338 53819 41272)
    (t4 (-835982) 256275 257755 146373 271541 134898 133635 217891 258491 145671 144523 213796 133049 218362 218597 152621)
    (t4 (-2412187) 737251 749933 418959 770398 401890 391324 625595 739437 427708 417135 615632 400066 622158 626291 444742)
    (t4 (-1465385) 446940 457619 253587 463850 248402 239487 378861 447143 262270 253419 373522 248233 375595 378925 271629)
    (t4 61942 (-26333) (-25495) (-259) (-37946) 10116 9437 (-25043) (-16246) (-7984) (-8679) (-18203) 1695 (-22248) (-21830) 474)
    (t4 2344165 (-716387) (-728818) (-407207) (-748676) (-390643) (-380274) (-607840) (-718562) (-415583) (-405391) (-598289) (-388828) (-604623) (-608533) (-432250))
    (t4 3473273 (-1047570) (-1095703) (-608798) (-1103891) (-601977) (-561846) (-873454) (-1086306) (-616672) (-576462) (-867623) (-569641) (-870293) (-885790) (-677357))
    (t4 (-4120532) 1246872 1297172 719600 1308563 710109 668126 1042118 1285630 729241 687370 1034428 677879 1038133 1053935 794907)
    (t4 2323236 (-709860) (-722026) (-403880) (-742738) (-386641) (-376456) (-602811) (-712874) (-411492) (-401488) (-592821) (-384249) (-599688) (-603246) (-427705))
private def w0_r1_222 : BinTree ℤ 4 :=
  t4 606191113497793 3845663227253777 3179818608744692 319474527928466 5675048883996753 577735916854203 182725211680345 1731431251471961 2777654948650852 233125722313303 538617521387821 1771661253295433 5234211543975851 1697910668523599 315019429400963 4910043980500669
private def cCols_r1_222 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r1_222 j)) (permG2 (evalTree pivP_r1_222 j) u)))
private def cRows_r1_222 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r1_222 j) u))
private def bNum_r1_222 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 37368 75 50000 (fn3 ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r1_222 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r1_222 id V_r1_222 = true := rfl
private lemma hAbs_r1_222 : checkRowsAbsScaled 18414615 V_r1_222 = true := rfl
private lemma hWMin_r1_222 : checkAllGe 182725211680345 w0_r1_222 = true := rfl
private lemma hWSum_r1_222 : decide (sumTree w0_r1_222 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r1_222 : checkResTree 10000000000000000 10000000000000000 781250000000000000000000000000000 2 w0_r1_222 cRows_r1_222 bNum_r1_222 = true := rfl
theorem cert_2_2_2 :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 781250000000000000000000000000000 18414615 2 182725211680345
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r1_222 pivP_r1_222
    (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩))
    cCols_r1_222 cRows_r1_222 bNum_r1_222 w0_r1_222 V_r1_222
    (fun j u => by simp [cCols_r1_222, evalTree_buildTree])
    (fun u j => by simp [cRows_r1_222, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r1_222, evalTree_buildTree]
      simpa [show (781250000000000000000000000000000 : ℝ) = (50000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 37368 75 50000 (by norm_num) (fn3 ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r1_222 hAbs_r1_222 hWMin_r1_222 hWSum_r1_222 hRes_r1_222
    (by norm_num) (by norm_num)

theorem all_sorted_R1 (a0 a1 a2 : Fin 3) (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 a0 a1 a2)) := by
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

end IsotropicZeroErrorSchmidt.HetSurfR1b
