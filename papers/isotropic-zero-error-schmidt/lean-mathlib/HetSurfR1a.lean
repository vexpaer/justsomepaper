import Mathlib
import GramFactorTwirlCore
import GramFactorCertCore
import HetSurfCore
import HetSurfData

namespace IsotropicZeroErrorSchmidt.HetSurfR1a

open Matrix BigOperators IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.HetSurfCore
  IsotropicZeroErrorSchmidt.HetSurfData

private def pivK_r1_000 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨14, by decide⟩ ⟨15, by decide⟩ ⟨16, by decide⟩ ⟨5, by decide⟩ ⟨17, by decide⟩ ⟨18, by decide⟩ ⟨6, by decide⟩ ⟨9, by decide⟩ ⟨19, by decide⟩
private def pivP_r1_000 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm9 pm14 pm15 pm18 pm19 pm23 pm12 pm20 pm0 pm13 pm8 pm11 pm7 pm8 pm20
private def V_r1_000 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 (-1183229) 374604 372128 190459 371313 191124 193195 314644 371373 191077 193080 314699 193995 314266 313533 200087)
    (t4 (-1621544) 545372 504911 241266 522935 226202 259989 438342 521631 227486 260857 438040 246026 443501 430997 256035)
    (t4 4688325 (-1506105) (-1465671) (-746679) (-1460274) (-751162) (-784886) (-1235613) (-1460306) (-751143) (-784540) (-1235769) (-789533) (-1233775) (-1220960) (-816204))
    (t4 1472463 (-459962) (-442402) (-255873) (-470044) (-232765) (-247473) (-398713) (-468956) (-233854) (-248231) (-398344) (-225271) (-406736) (-401674) (-230708))
    (t4 (-76182) 24806 23798 11953 23501 12189 13167 19697 23541 12168 12955 19851 13382 19616 18913 14352)
    (t4 (-568571) 168610 168318 107845 182565 96095 96210 152777 182506 96143 96324 152727 84326 156882 157268 84633)
    (t4 644485 (-193344) (-192311) (-119538) (-205850) (-108368) (-109238) (-172015) (-205774) (-108476) (-109227) (-172347) (-97993) (-176142) (-175904) (-99476))
    (t4 (-4677139) 1502103 1462309 745044 1456990 749475 782699 1232881 1456963 749505 782407 1233017 787160 1231187 1218824 813424)
    (t4 88981 (-28180) (-27823) (-14602) (-27390) (-14964) (-15262) (-22840) (-28167) (-14315) (-14616) (-23082) (-14975) (-22949) (-22834) (-16144))
    (t4 (-4340) 1422 1242 661 1023 842 993 1440 1807 189 330 1698 521 1619 1570 (-160))
    (t4 (-13476) 4280 4191 2173 4300 2094 2157 3674 4259 2117 2358 3525 2100 3695 3532 2308)
    (t4 (-893189) 287959 270917 146181 284050 135212 149445 242856 283070 136041 150066 242688 139304 246707 241465 144515)
    (t4 612696 (-183020) (-181933) (-114825) (-196817) (-102408) (-103311) (-164603) (-195809) (-103247) (-104204) (-164258) (-91733) (-168999) (-168614) (-92614))
    (t4 1218447 (-385726) (-383188) (-196146) (-382354) (-196840) (-198962) (-324009) (-382354) (-196842) (-198895) (-324046) (-199658) (-323744) (-322993) (-205938))
    (t4 1009116 (-362724) (-323166) (-126156) (-325939) (-123815) (-156840) (-273888) (-326064) (-123738) (-156467) (-274212) (-154423) (-274806) (-262497) (-163127))
    (t4 (-696744) 209905 208682 128236 221990 117088 118116 185369 222279 116891 117804 185812 106771 189677 189376 109016)
private def w0_r1_000 : BinTree ℤ 4 :=
  t4 1819039978445544 2195437347796332 1483803673297964 1117102372616949 2956421952711800 2103165189436201 3314102967514361 938374319101791 308270775049768 25460478202124 5309820469947812 2371423030225976 689999390289525 3674808829244014 2734389070700501 2152559606783818
private def cCols_r1_000 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r1_000 j)) (permG2 (evalTree pivP_r1_000 j) u)))
private def cRows_r1_000 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r1_000 j) u))
private def bNum_r1_000 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 37368 75 50000 (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r1_000 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r1_000 id V_r1_000 = true := rfl
private lemma hAbs_r1_000 : checkRowsAbsScaled 20930945 V_r1_000 = true := rfl
private lemma hWMin_r1_000 : checkAllGe 25460478202124 w0_r1_000 = true := rfl
private lemma hWSum_r1_000 : decide (sumTree w0_r1_000 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r1_000 : checkResTree 10000000000000000 10000000000000000 781250000000000000000000000000000 2 w0_r1_000 cRows_r1_000 bNum_r1_000 = true := rfl
theorem cert_0_0_0 :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 781250000000000000000000000000000 20930945 2 25460478202124
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r1_000 pivP_r1_000
    (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
    cCols_r1_000 cRows_r1_000 bNum_r1_000 w0_r1_000 V_r1_000
    (fun j u => by simp [cCols_r1_000, evalTree_buildTree])
    (fun u j => by simp [cRows_r1_000, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r1_000, evalTree_buildTree]
      simpa [show (781250000000000000000000000000000 : ℝ) = (50000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 37368 75 50000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) u)
    hErr_r1_000 hAbs_r1_000 hWMin_r1_000 hWSum_r1_000 hRes_r1_000
    (by norm_num) (by norm_num)

private def pivK_r1_001 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨5, by decide⟩ ⟨20, by decide⟩ ⟨17, by decide⟩ ⟨6, by decide⟩ ⟨6, by decide⟩ ⟨21, by decide⟩ ⟨9, by decide⟩ ⟨22, by decide⟩ ⟨19, by decide⟩
private def pivP_r1_001 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm14 pm18 pm19 pm23 pm6 pm14 pm19 pm14 pm8 pm1 pm19 pm3 pm8 pm20 pm21
private def V_r1_001 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 890482 (-285088) (-274103) (-146622) (-276273) (-144838) (-153989) (-231011) (-276197) (-144852) (-154070) (-230995) (-152085) (-231926) (-228319) (-157206))
    (t4 (-602315) 188403 187748 100181 186538 101207 101785 157745 186545 101171 101777 157750 102622 157539 157547 105427)
    (t4 547457 (-171045) (-170315) (-91315) (-169872) (-91700) (-92170) (-144131) (-169160) (-92254) (-92929) (-143776) (-93137) (-143800) (-143928) (-94705))
    (t4 (-408387) 145927 134391 50575 134757 50441 59892 107477 134402 50670 60269 107439 59881 107441 103910 62325)
    (t4 (-138393) 43142 42840 23424 43675 22606 22843 36773 43093 23032 23462 36207 22647 37018 36760 23175)
    (t4 104015 (-32815) (-32760) (-17054) (-31666) (-17968) (-18014) (-26290) (-32790) (-17026) (-17082) (-26639) (-17989) (-26304) (-26277) (-19650))
    (t4 336174 (-105197) (-104242) (-56137) (-104817) (-55660) (-56454) (-88940) (-103696) (-56577) (-57381) (-88596) (-56912) (-88793) (-88470) (-57509))
    (t4 (-731099) 231890 229815 116820 220002 125000 126751 191360 219907 125090 126853 191206 134996 188051 187536 139210)
    (t4 (-191452) 59947 59350 31897 59581 31706 32201 50956 59610 31667 32171 50984 31988 51071 50855 31408)
    (t4 912088 (-284388) (-286356) (-151004) (-278775) (-157308) (-155699) (-236743) (-278788) (-157380) (-155686) (-236621) (-161980) (-234069) (-234961) (-165872))
    (t4 (-922296) 295257 283889 151874 286197 149962 159432 239343 286121 149976 159514 239328 157585 240166 236435 162822)
    (t4 (-590347) 183543 186203 97669 179238 103492 101261 151855 179178 103470 101325 151839 107132 149721 150461 110602)
    (t4 23912 (-25603) (-14644) 13249 (-16042) 14382 5286 (-6351) (-15667) 14117 4886 (-6300) 6096 (-7007) (-3144) 4452)
    (t4 91650 (-28632) (-28387) (-15338) (-28570) (-15187) (-15378) (-24422) (-28536) (-15036) (-15414) (-24562) (-15268) (-24628) (-24395) (-14731))
    (t4 543633 (-173371) (-171747) (-85378) (-161337) (-94042) (-95432) (-141616) (-161964) (-93553) (-94764) (-141821) (-103569) (-138327) (-138109) (-107395))
    (t4 134977 (-41969) (-41682) (-22841) (-42636) (-22094) (-22319) (-36006) (-42059) (-22516) (-22933) (-35444) (-22007) (-36153) (-35899) (-22352))
private def w0_r1_001 : BinTree ℤ 4 :=
  t4 5211173441567990 1770453245810991 3335426515717997 1493465653123941 2373296121738801 544865773932571 123526169658401 4161312509016171 30942265229590 2837255563968697 195166875746312 40982449633409 1165530957247804 5548488424828370 1177601794439639 3251448546455796
private def cCols_r1_001 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r1_001 j)) (permG2 (evalTree pivP_r1_001 j) u)))
private def cRows_r1_001 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r1_001 j) u))
private def bNum_r1_001 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 37368 75 50000 (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r1_001 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r1_001 id V_r1_001 = true := rfl
private lemma hAbs_r1_001 : checkRowsAbsScaled 4120197 V_r1_001 = true := rfl
private lemma hWMin_r1_001 : checkAllGe 30942265229590 w0_r1_001 = true := rfl
private lemma hWSum_r1_001 : decide (sumTree w0_r1_001 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r1_001 : checkResTree 10000000000000000 10000000000000000 781250000000000000000000000000000 2 w0_r1_001 cRows_r1_001 bNum_r1_001 = true := rfl
theorem cert_0_0_1 :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 781250000000000000000000000000000 4120197 2 30942265229590
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r1_001 pivP_r1_001
    (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
    cCols_r1_001 cRows_r1_001 bNum_r1_001 w0_r1_001 V_r1_001
    (fun j u => by simp [cCols_r1_001, evalTree_buildTree])
    (fun u j => by simp [cRows_r1_001, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r1_001, evalTree_buildTree]
      simpa [show (781250000000000000000000000000000 : ℝ) = (50000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 37368 75 50000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) u)
    hErr_r1_001 hAbs_r1_001 hWMin_r1_001 hWSum_r1_001 hRes_r1_001
    (by norm_num) (by norm_num)

private def pivK_r1_002 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨17, by decide⟩ ⟨23, by decide⟩ ⟨9, by decide⟩ ⟨22, by decide⟩ ⟨19, by decide⟩
private def pivP_r1_002 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm14 pm18 pm19 pm23 pm8 pm9 pm14 pm15 pm13 pm19 pm8 pm20 pm8 pm20 pm21
private def V_r1_002 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 311 (-96) (-93) (-57) (-39) (-115) (-117) (-9) (-41) (-113) (-116) (-9) 9 (-131) (-129) (-51))
    (t4 (-248820) 77010 82193 38413 77522 42329 38030 65978 77672 42170 37914 66043 41640 64755 66572 42382)
    (t4 252457 (-78158) (-83407) (-38951) (-78670) (-42922) (-38397) (-67108) (-78879) (-42700) (-38402) (-67056) (-42184) (-65750) (-67721) (-42706))
    (t4 157183 (-32971) (-34486) (-47576) (-40877) (-42070) (-40985) (-40717) (-40568) (-42399) (-41140) (-40540) (-35908) (-42652) (-43055) (-35155))
    (t4 (-18963) 4834 7109 3117 6461 3535 1623 5540 6702 3279 1559 5234 1977 5569 6132 2278)
    (t4 126696 (-39881) (-39828) (-20720) (-38826) (-21558) (-21600) (-32727) (-38885) (-21495) (-21554) (-32748) (-22389) (-32452) (-32409) (-23099))
    (t4 11798 (-3056) (-3660) (-2710) (-2292) (-3850) (-3350) (-1360) (-3413) (-2923) (-2422) (-1690) (-3552) (-1247) (-1466) (-5859))
    (t4 150964 (-46534) (-49978) (-23358) (-47168) (-25706) (-22828) (-40165) (-47259) (-25610) (-22756) (-40207) (-25101) (-39348) (-40392) (-25671))
    (t4 (-49443) 14614 17782 6879 15668 8646 5997 14190 16894 7606 4972 14606 6743 13957 14916 5480)
    (t4 (-161030) 49873 50979 27198 46343 31070 30148 37832 46421 30986 30105 37810 33948 36372 36716 38910)
    (t4 (-1113509) 356377 358219 170857 337750 187955 186403 288630 338144 187536 186157 288665 203161 282351 282782 210942)
    (t4 264742 (-82714) (-86019) (-41694) (-79986) (-46701) (-43982) (-67733) (-79433) (-47290) (-44450) (-67416) (-49437) (-65319) (-66679) (-51532))
    (t4 (-451227) 125201 129565 93635 131665 91852 88257 118213 131516 92011 88286 118107 86589 118523 120278 86092)
    (t4 23872 (-6831) (-8903) (-3231) (-7638) (-4288) (-2544) (-7016) (-8428) (-3447) (-1895) (-7425) (-2956) (-7037) (-7526) (-1964))
    (t4 1043063 (-335045) (-334624) (-159908) (-315527) (-175847) (-176200) (-269669) (-315817) (-175538) (-175867) (-269801) (-191896) (-263765) (-263645) (-199316))
    (t4 12006 (-2621) (-4848) (-1895) (-4386) (-2329) (-456) (-3876) (-4626) (-2073) (-391) (-3572) (-644) (-3827) (-4374) (-731))
private def w0_r1_002 : BinTree ℤ 4 :=
  t4 5411489700969338 2735987379149856 2805075372557811 142748810016611 2517522805833137 52768459301165 317488159466096 85055135935560 66755681152000 306573012010103 3619092046318873 1932079176453342 2890733375099665 5498283778172367 1812881530844956 3133158741587600
private def cCols_r1_002 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r1_002 j)) (permG2 (evalTree pivP_r1_002 j) u)))
private def cRows_r1_002 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r1_002 j) u))
private def bNum_r1_002 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 37368 75 50000 (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r1_002 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r1_002 id V_r1_002 = true := rfl
private lemma hAbs_r1_002 : checkRowsAbsScaled 4979438 V_r1_002 = true := rfl
private lemma hWMin_r1_002 : checkAllGe 52768459301165 w0_r1_002 = true := rfl
private lemma hWSum_r1_002 : decide (sumTree w0_r1_002 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r1_002 : checkResTree 10000000000000000 10000000000000000 781250000000000000000000000000000 2 w0_r1_002 cRows_r1_002 bNum_r1_002 = true := rfl
theorem cert_0_0_2 :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 781250000000000000000000000000000 4979438 2 52768459301165
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r1_002 pivP_r1_002
    (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩))
    cCols_r1_002 cRows_r1_002 bNum_r1_002 w0_r1_002 V_r1_002
    (fun j u => by simp [cCols_r1_002, evalTree_buildTree])
    (fun u j => by simp [cRows_r1_002, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r1_002, evalTree_buildTree]
      simpa [show (781250000000000000000000000000000 : ℝ) = (50000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 37368 75 50000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r1_002 hAbs_r1_002 hWMin_r1_002 hWSum_r1_002 hRes_r1_002
    (by norm_num) (by norm_num)

private def pivK_r1_011 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨24, by decide⟩ ⟨25, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨26, by decide⟩ ⟨17, by decide⟩ ⟨23, by decide⟩ ⟨9, by decide⟩ ⟨27, by decide⟩ ⟨22, by decide⟩ ⟨19, by decide⟩
private def pivP_r1_011 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm14 pm18 pm23 pm0 pm22 pm3 pm6 pm1 pm1 pm8 pm20 pm8 pm5 pm20 pm21
private def V_r1_011 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 (-67890) 23331 22243 8928 21288 9721 10621 18049 21183 9808 10719 18008 11675 17563 17229 12103)
    (t4 3439 (-4153) (-1658) 2169 (-2290) 2693 662 (-1770) (-808) 1464 (-583) (-1312) (-219) (-1370) (-328) 690)
    (t4 (-35492) 13621 12015 3268 12012 3272 4735 10029 10984 4137 5430 9846 5596 9702 8808 5382)
    (t4 1058108 (-325709) (-332204) (-177640) (-314644) (-192338) (-187015) (-271305) (-315299) (-191763) (-186347) (-271799) (-201121) (-265950) (-267904) (-208198))
    (t4 71248 (-20717) (-19901) (-14649) (-21206) (-13541) (-14242) (-18383) (-21328) (-13447) (-14128) (-18414) (-13051) (-18838) (-18570) (-13343))
    (t4 28462 (-8081) (-8122) (-5926) (-8682) (-5451) (-5426) (-7107) (-8043) (-5990) (-5956) (-6893) (-5490) (-7073) (-7091) (-6375))
    (t4 (-220526) 62443 61250 46480 62849 45053 46148 56340 62866 45088 46095 56258 44792 56804 56422 47081)
    (t4 112511 (-32898) (-34684) (-20392) (-34847) (-20233) (-18767) (-30412) (-34733) (-20337) (-18849) (-30366) (-18726) (-30434) (-30983) (-19178))
    (t4 68980 (-24023) (-22763) (-8716) (-21666) (-9642) (-10682) (-18340) (-21598) (-9697) (-10751) (-18310) (-11653) (-17958) (-17571) (-12091))
    (t4 (-75585) 21971 22647 14164 23836 13152 12608 21014 22868 13964 13400 20708 12424 21102 21293 11910)
    (t4 1001324 (-305118) (-313615) (-171154) (-296812) (-185052) (-178103) (-255860) (-297387) (-184672) (-177619) (-255796) (-191610) (-250465) (-253306) (-199607))
    (t4 (-1107055) 336183 343848 192138 328204 205214 198815 282962 328961 204522 198177 283077 211201 277987 280696 219876)
    (t4 (-1018930) 314254 320959 170032 303485 184549 179036 261165 303928 184269 178678 261066 193247 255766 257796 200972)
    (t4 1013915 (-312754) (-319463) (-169108) (-301995) (-183622) (-178091) (-259862) (-302409) (-183194) (-177769) (-259896) (-192334) (-254597) (-256489) (-199818))
    (t4 237327 (-67395) (-66115) (-49762) (-67693) (-48334) (-49520) (-60587) (-67746) (-48354) (-49263) (-60652) (-48151) (-61055) (-60783) (-50433))
    (t4 (-1069735) 329044 335563 180169 318163 194560 189221 274069 318560 194202 188767 274475 203419 268815 270781 211028)
private def w0_r1_011 : BinTree ℤ 4 :=
  t4 5405044594134546 2015483562300983 3184259807606659 4252495635293201 10186483114272 95715482897317 440760605426193 426109068776634 56346647346303 109239752091244 4631515470823723 846071599629168 3924933706753165 1574118738294195 5079218769939212 1276327495241665
private def cCols_r1_011 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r1_011 j)) (permG2 (evalTree pivP_r1_011 j) u)))
private def cRows_r1_011 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r1_011 j) u))
private def bNum_r1_011 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 37368 75 50000 (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r1_011 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r1_011 id V_r1_011 = true := rfl
private lemma hAbs_r1_011 : checkRowsAbsScaled 4998916 V_r1_011 = true := rfl
private lemma hWMin_r1_011 : checkAllGe 10186483114272 w0_r1_011 = true := rfl
private lemma hWSum_r1_011 : decide (sumTree w0_r1_011 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r1_011 : checkResTree 10000000000000000 10000000000000000 781250000000000000000000000000000 2 w0_r1_011 cRows_r1_011 bNum_r1_011 = true := rfl
theorem cert_0_1_1 :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 781250000000000000000000000000000 4998916 2 10186483114272
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r1_011 pivP_r1_011
    (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
    cCols_r1_011 cRows_r1_011 bNum_r1_011 w0_r1_011 V_r1_011
    (fun j u => by simp [cCols_r1_011, evalTree_buildTree])
    (fun u j => by simp [cRows_r1_011, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r1_011, evalTree_buildTree]
      simpa [show (781250000000000000000000000000000 : ℝ) = (50000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 37368 75 50000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩) u)
    hErr_r1_011 hAbs_r1_011 hWMin_r1_011 hWSum_r1_011 hRes_r1_011
    (by norm_num) (by norm_num)

private def pivK_r1_012 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨24, by decide⟩ ⟨24, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨28, by decide⟩ ⟨17, by decide⟩ ⟨23, by decide⟩ ⟨9, by decide⟩ ⟨22, by decide⟩ ⟨19, by decide⟩
private def pivP_r1_012 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm1 pm14 pm18 pm22 pm8 pm16 pm22 pm9 pm7 pm4 pm8 pm20 pm8 pm20 pm21
private def V_r1_012 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 1585402 (-489063) (-520924) (-247790) (-494074) (-270226) (-243611) (-421392) (-493955) (-270131) (-243745) (-421452) (-265991) (-413406) (-423043) (-272091))
    (t4 (-1842924) 570836 603009 288293 572082 314114 287245 488247 571866 314085 287473 488252 313280 478815 488518 321100)
    (t4 (-1582589) 488395 519937 247252 493140 269644 243330 420575 493022 269549 243463 420635 265666 412605 422393 271459)
    (t4 1561134 (-481817) (-513038) (-243768) (-486650) (-265819) (-239601) (-415095) (-486504) (-265736) (-239928) (-415009) (-261789) (-407106) (-416933) (-267303))
    (t4 1260872 (-384405) (-394275) (-215088) (-377522) (-229066) (-220976) (-326335) (-378058) (-228613) (-220378) (-326772) (-234507) (-321202) (-324203) (-242466))
    (t4 39503 (-11625) (-10385) (-8547) (-11662) (-7472) (-8516) (-9993) (-11638) (-7493) (-8528) (-9984) (-7472) (-10397) (-9995) (-7425))
    (t4 235169 (-72515) (-74478) (-39010) (-69930) (-42792) (-41168) (-60064) (-70527) (-42276) (-40677) (-60228) (-44467) (-58837) (-59412) (-46639))
    (t4 (-42056) 12967 12980 7126 11834 8076 8072 10841 12532 7491 7488 11057 8446 10706 10696 8225)
    (t4 (-196006) 61066 60844 33027 56955 36259 36458 49090 56809 36360 36589 49016 39827 47839 47718 41380)
    (t4 253049 (-80739) (-80717) (-39471) (-76628) (-42882) (-42904) (-65660) (-76532) (-42946) (-42998) (-65606) (-46396) (-64348) (-64309) (-48081))
    (t4 (-861450) 261638 268717 148062 259032 156049 150241 224065 258572 156403 150606 223836 158715 220950 223011 163972)
    (t4 1963423 (-605688) (-639358) (-311443) (-605683) (-339501) (-311452) (-517389) (-605292) (-339773) (-311811) (-517179) (-339882) (-506672) (-517186) (-349031))
    (t4 (-1946305) 599379 632657 310234 601919 336006 308118 513865 601614 336049 308404 513834 334025 504099 514643 342590)
    (t4 1573 (-425) (-406) (-384) (-328) (-448) (-453) (-301) (-364) (-247) (-435) (-451) (-500) (-427) (-281) (-391))
    (t4 29040 (-8960) (-9052) (-4924) (-8615) (-5274) (-5212) (-7402) (-8640) (-5264) (-5020) (-7547) (-5556) (-7275) (-7437) (-5595))
    (t4 (-457737) 140957 144488 76432 136129 83331 80429 116949 137095 82541 79496 117599 86601 114654 115821 90296)
private def w0_r1_012 : BinTree ℤ 4 :=
  t4 5068972770621945 165730857675407 3224873524113455 2392444220617484 2356022097310085 174050002158351 66910358599869 111063151148126 186076299483387 269465516097000 479754838751386 2196556485594336 2978043341586019 5477805130427750 5588751149406692 2658198787629188
private def cCols_r1_012 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r1_012 j)) (permG2 (evalTree pivP_r1_012 j) u)))
private def cRows_r1_012 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r1_012 j) u))
private def bNum_r1_012 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 37368 75 50000 (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r1_012 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r1_012 id V_r1_012 = true := rfl
private lemma hAbs_r1_012 : checkRowsAbsScaled 8780763 V_r1_012 = true := rfl
private lemma hWMin_r1_012 : checkAllGe 66910358599869 w0_r1_012 = true := rfl
private lemma hWSum_r1_012 : decide (sumTree w0_r1_012 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r1_012 : checkResTree 10000000000000000 10000000000000000 781250000000000000000000000000000 2 w0_r1_012 cRows_r1_012 bNum_r1_012 = true := rfl
theorem cert_0_1_2 :
    HasGramFactorMix (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 781250000000000000000000000000000 8780763 2 66910358599869
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r1_012 pivP_r1_012
    (bTarget ((37368 : ℝ) / 50000) ((75 : ℝ) / 50000) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
    cCols_r1_012 cRows_r1_012 bNum_r1_012 w0_r1_012 V_r1_012
    (fun j u => by simp [cCols_r1_012, evalTree_buildTree])
    (fun u j => by simp [cRows_r1_012, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r1_012, evalTree_buildTree]
      simpa [show (781250000000000000000000000000000 : ℝ) = (50000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 37368 75 50000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r1_012 hAbs_r1_012 hWMin_r1_012 hWSum_r1_012 hRes_r1_012
    (by norm_num) (by norm_num)

end IsotropicZeroErrorSchmidt.HetSurfR1a
