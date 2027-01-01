import Mathlib
import GramFactorTwirlCore
import GramFactorCertCore
import HetSurfCore
import HetSurfData

namespace IsotropicZeroErrorSchmidt.HetSurfR0a

open Matrix BigOperators IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.HetSurfCore
  IsotropicZeroErrorSchmidt.HetSurfData

private def pivK_r0_000 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩
private def pivP_r0_000 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm2 pm4 pm6 pm9 pm11 pm15 pm17 pm18 pm23 pm10 pm9 pm8 pm14 pm0 pm19 pm7
private def V_r0_000 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 (-58588) 22355 18402 6737 21059 4532 7866 16503 21059 4532 7866 16503 5478 17483 16482 7022)
    (t4 (-340592) 158717 125980 6199 124065 7797 35065 91441 123323 8403 35855 91067 37452 90461 79699 42062)
    (t4 1055046 (-385239) (-340284) (-128102) (-342941) (-125897) (-163406) (-280034) (-342941) (-125897) (-163406) (-280034) (-161019) (-281014) (-266771) (-169302))
    (t4 82207 (-31718) (-26711) (-8435) (-28196) (-7333) (-11374) (-23112) (-28144) (-7205) (-11429) (-23234) (-10144) (-23314) (-22118) (-10163))
    (t4 (-68001) 26454 22034 6837 23437 5803 9367 19241 23437 5803 9367 19241 8150 19295 18423 8365)
    (t4 9554 (-3758) (-3259) (-850) (-3207) (-723) (-1310) (-2694) (-3259) (-850) (-1255) (-2572) (-1310) (-2694) (-2398) (-1175))
    (t4 (-14083) 3992 3894 3084 4557 2359 2612 3561 5148 1913 1983 4138 1442 4487 4317 1897)
    (t4 (-111788) 38625 34990 15738 36905 14140 17344 30789 37647 13534 16555 31162 14957 31769 30479 14583)
    (t4 10229 (-2568) (-2639) (-2497) (-3272) (-1968) (-2080) (-2558) (-3863) (-1522) (-1451) (-3135) (-923) (-3336) (-3220) (-1299))
    (t4 (-203533) 78109 66840 20786 69171 18841 28244 56775 69171 18841 28244 56775 26300 57513 53943 25627)
    (t4 174086 (-61650) (-55395) (-22745) (-57725) (-20801) (-26020) (-48235) (-57725) (-20801) (-26020) (-48235) (-24076) (-48973) (-46991) (-22892))
    (t4 (-125339) 45778 40790 14652 41943 13690 17851 35002 40790 14652 18813 34637 17851 35002 33422 16453)
    (t4 (-63851) 26332 22252 4307 21099 5269 8673 17437 22252 4307 7711 17803 8673 17437 16145 8179)
    (t4 822478 (-303092) (-270281) (-93576) (-270281) (-93576) (-120953) (-222246) (-270281) (-93576) (-120953) (-222246) (-120953) (-222246) (-211851) (-123337))
    (t4 440264 (-197510) (-158444) (-16253) (-158444) (-16253) (-48848) (-119073) (-158444) (-16253) (-48848) (-119073) (-48848) (-119073) (-106696) (-54528))
    (t4 (-1607990) 585173 521830 194119 521830 194119 246970 427203 521830 194119 246970 427203 246970 427203 407135 258509)
private def w0_r0_000 : BinTree ℤ 4 :=
  t4 1743377258475508 2485946331098692 134886699667663 2355501810823353 3393031057625052 5703200956464981 1854589951471246 3691475963302195 3850402608738457 345855945870083 1338757857928014 4037683113291 634220814056623 142846291874200 575291343565697 4766160925634946
private def cCols_r0_000 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r0_000 j)) (permG2 (evalTree pivP_r0_000 j) u)))
private def cRows_r0_000 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r0_000 j) u))
private def bNum_r0_000 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 14947 56 20000 (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r0_000 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r0_000 id V_r0_000 = true := rfl
private lemma hAbs_r0_000 : checkRowsAbsScaled 7029173 V_r0_000 = true := rfl
private lemma hWMin_r0_000 : checkAllGe 4037683113291 w0_r0_000 = true := rfl
private lemma hWSum_r0_000 : decide (sumTree w0_r0_000 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r0_000 : checkResTree 10000000000000000 10000000000000000 1280000000000000000000000000000 2 w0_r0_000 cRows_r0_000 bNum_r0_000 = true := rfl
theorem cert_0_0_0 :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 1280000000000000000000000000000 7029173 2 4037683113291
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r0_000 pivP_r0_000
    (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩))
    cCols_r0_000 cRows_r0_000 bNum_r0_000 w0_r0_000 V_r0_000
    (fun j u => by simp [cCols_r0_000, evalTree_buildTree])
    (fun u j => by simp [cRows_r0_000, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r0_000, evalTree_buildTree]
      simpa [show (1280000000000000000000000000000 : ℝ) = (20000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 14947 56 20000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩) u)
    hErr_r0_000 hAbs_r0_000 hWMin_r0_000 hWSum_r0_000 hRes_r0_000
    (by norm_num) (by norm_num)

private def pivK_r0_001 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨4, by decide⟩ ⟨9, by decide⟩
private def pivP_r0_001 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm1 pm2 pm6 pm11 pm12 pm17 pm18 pm19 pm4 pm3 pm10 pm9 pm14 pm2 pm16 pm22
private def V_r0_001 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 645338 (-191041) (-190036) (-122035) (-191279) (-120945) (-121819) (-169222) (-191469) (-120804) (-121655) (-169229) (-120589) (-169425) (-169376) (-122612))
    (t4 332873 (-97555) (-97525) (-64433) (-95632) (-66074) (-66105) (-83998) (-97525) (-64433) (-64380) (-84948) (-66105) (-83998) (-84051) (-69808))
    (t4 (-1398461) 417267 416318 258852 416073 259104 259923 366809 415093 259826 260773 366770 261081 366031 365885 264011)
    (t4 778566 (-230596) (-230663) (-146167) (-230689) (-146147) (-146079) (-203857) (-230693) (-145971) (-146089) (-204004) (-146066) (-204005) (-203885) (-147910))
    (t4 (-335139) 98598 98627 63878 99220 63615 63585 86971 99851 62903 62955 87873 62428 87749 87697 64296)
    (t4 775716 (-229199) (-229265) (-146018) (-230640) (-145178) (-145111) (-204206) (-229235) (-146214) (-146330) (-204151) (-145124) (-204058) (-203940) (-144937))
    (t4 (-170600) 49775 49856 33229 50207 32797 32897 44438 51289 31999 31959 44480 31667 44641 44496 32466)
    (t4 (-46012) 13711 13649 8552 13702 8687 8567 11948 13649 8552 8626 12093 8567 11948 12059 8856)
    (t4 (-1022861) 303583 303669 191044 303166 191641 191554 267614 303669 191044 191195 268281 191554 267614 267461 194303)
    (t4 361076 (-108826) (-107615) (-65940) (-108153) (-65543) (-66549) (-95036) (-107615) (-65940) (-67016) (-95015) (-66549) (-95036) (-94599) (-66844))
    (t4 291604 (-87200) (-88459) (-52673) (-86605) (-54267) (-53212) (-76137) (-86129) (-54617) (-53625) (-76119) (-55156) (-75399) (-75751) (-55693))
    (t4 434327 (-127435) (-127473) (-83436) (-128286) (-82837) (-82798) (-112895) (-129803) (-81492) (-81559) (-113602) (-80854) (-113633) (-113565) (-83085))
    (t4 (-28346) 8888 8888 4180 8888 4180 4180 9443 8888 4180 4180 9443 4180 9443 9443 816)
    (t4 986385 (-294532) (-294604) (-180889) (-296136) (-179760) (-179686) (-263028) (-294603) (-180889) (-181016) (-262968) (-179686) (-263028) (-262899) (-176444))
    (t4 (-839897) 248056 248128 158418 249660 157289 157215 220975 248128 158418 158545 220915 157215 220975 220846 157157)
    (t4 (-764469) 226505 226505 143438 226505 143438 143438 200181 226505 143438 143438 200181 143438 200181 200181 145429)
private def w0_r0_001 : BinTree ℤ 4 :=
  t4 4314222575054922 3631598293669714 520961011111363 1891210126817432 2357789940954966 4838998206682233 2286879435635116 5627968053860248 621840128792277 85473425798501 297058957203416 656818789440375 353954385282938 893593304349172 1011809455698853 3753582862718474
private def cCols_r0_001 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r0_001 j)) (permG2 (evalTree pivP_r0_001 j) u)))
private def cRows_r0_001 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r0_001 j) u))
private def bNum_r0_001 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 14947 56 20000 (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r0_001 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r0_001 id V_r0_001 = true := rfl
private lemma hAbs_r0_001 : checkRowsAbsScaled 6352277 V_r0_001 = true := rfl
private lemma hWMin_r0_001 : checkAllGe 85473425798501 w0_r0_001 = true := rfl
private lemma hWSum_r0_001 : decide (sumTree w0_r0_001 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r0_001 : checkResTree 10000000000000000 10000000000000000 1280000000000000000000000000000 2 w0_r0_001 cRows_r0_001 bNum_r0_001 = true := rfl
theorem cert_0_0_1 :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 1280000000000000000000000000000 6352277 2 85473425798501
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r0_001 pivP_r0_001
    (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
    cCols_r0_001 cRows_r0_001 bNum_r0_001 w0_r0_001 V_r0_001
    (fun j u => by simp [cCols_r0_001, evalTree_buildTree])
    (fun u j => by simp [cRows_r0_001, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r0_001, evalTree_buildTree]
      simpa [show (1280000000000000000000000000000 : ℝ) = (20000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 14947 56 20000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) u)
    hErr_r0_001 hAbs_r0_001 hWMin_r0_001 hWSum_r0_001 hRes_r0_001
    (by norm_num) (by norm_num)

private def pivK_r0_002 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨10, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨11, by decide⟩ ⟨9, by decide⟩
private def pivP_r0_002 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm0 pm1 pm2 pm4 pm11 pm12 pm17 pm18 pm19 pm4 pm5 pm9 pm14 pm2 pm16 pm8
private def V_r0_002 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 (-762246) 226034 225532 143103 226065 142612 143066 199818 226065 142612 143066 199818 142758 199597 199689 144943)
    (t4 761831 (-225876) (-225374) (-143077) (-225876) (-142624) (-143077) (-199638) (-225876) (-142624) (-143077) (-199638) (-142624) (-199546) (-199638) (-144861))
    (t4 743420 (-220858) (-220858) (-139042) (-218138) (-141436) (-141436) (-191668) (-219393) (-140265) (-140265) (-192594) (-142659) (-191204) (-191204) (-146886))
    (t4 (-865872) 259110 262254 156559 257356 160782 158146 226240 255954 161816 159363 226185 163403 224244 225102 164918)
    (t4 724813 (-213505) (-216649) (-135601) (-213632) (-138118) (-135483) (-188914) (-213662) (-137922) (-135469) (-189062) (-137987) (-188106) (-188964) (-140174))
    (t4 65568 (-21750) (-21750) (-8943) (-20350) (-9941) (-9941) (-18119) (-19096) (-11111) (-11111) (-17193) (-12292) (-16888) (-16888) (-10934))
    (t4 (-128958) 42511 42511 18390 39312 20889 20889 33055 39312 20889 20889 33055 23570 32180 32180 24910)
    (t4 36989 (-12606) (-12431) (-4525) (-11774) (-5244) (-5219) (-10035) (-10371) (-6278) (-6436) (-9980) (-6973) (-9633) (-9716) (-6425))
    (t4 6744 (-2101) (-2276) (-1007) (-2004) (-1063) (-1088) (-1858) (-1974) (-1259) (-1101) (-1710) (-1340) (-1762) (-1679) (-1132))
    (t4 121781 (-39389) (-42024) (-16291) (-37521) (-20048) (-17850) (-31859) (-35191) (-21992) (-19794) (-31120) (-23551) (-29694) (-30528) (-22613))
    (t4 31371 (-10232) (-7597) (-6384) (-10232) (-4186) (-6384) (-8951) (-10232) (-4186) (-6384) (-8951) (-4186) (-9786) (-8951) (-3874))
    (t4 (-89004) 29743 29743 11670 27874 13228 13228 24355 25544 15173 15173 23616 16731 23024 23024 15167)
    (t4 (-28354) 8890 8890 4181 8890 4181 4181 9445 8890 4181 4181 9445 4181 9445 9445 817)
    (t4 249 1645 1645 (-1677) (-1875) 1261 1261 (-4402) (-1875) 1260 1260 (-4402) 4198 (-5517) (-5517) 8697)
    (t4 146248 (-48123) (-48123) (-20796) (-44603) (-23733) (-23733) (-37653) (-44603) (-23733) (-23733) (-37653) (-26670) (-36538) (-36538) (-27986))
    (t4 (-764479) 226508 226508 143440 226508 143440 143440 200184 226508 143440 143440 200184 143440 200184 200184 145431)
private def w0_r0_002 : BinTree ℤ 4 :=
  t4 776895307607372 4519208156876142 3888971603326758 782480251542111 574015733556248 2602812091304115 4324128554889719 2575069342988959 5522913337564449 289252784129600 1027639995491975 350774192146832 355185874636127 316454447667053 1596630729017623 3765502003684917
private def cCols_r0_002 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r0_002 j)) (permG2 (evalTree pivP_r0_002 j) u)))
private def cRows_r0_002 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r0_002 j) u))
private def bNum_r0_002 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 14947 56 20000 (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r0_002 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r0_002 id V_r0_002 = true := rfl
private lemma hAbs_r0_002 : checkRowsAbsScaled 3927304 V_r0_002 = true := rfl
private lemma hWMin_r0_002 : checkAllGe 289252784129600 w0_r0_002 = true := rfl
private lemma hWSum_r0_002 : decide (sumTree w0_r0_002 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r0_002 : checkResTree 10000000000000000 10000000000000000 1280000000000000000000000000000 2 w0_r0_002 cRows_r0_002 bNum_r0_002 = true := rfl
theorem cert_0_0_2 :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 1280000000000000000000000000000 3927304 2 289252784129600
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r0_002 pivP_r0_002
    (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩))
    cCols_r0_002 cRows_r0_002 bNum_r0_002 w0_r0_002 V_r0_002
    (fun j u => by simp [cCols_r0_002, evalTree_buildTree])
    (fun u j => by simp [cRows_r0_002, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r0_002, evalTree_buildTree]
      simpa [show (1280000000000000000000000000000 : ℝ) = (20000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 14947 56 20000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r0_002 hAbs_r0_002 hWMin_r0_002 hWSum_r0_002 hRes_r0_002
    (by norm_num) (by norm_num)

private def pivK_r0_011 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨11, by decide⟩ ⟨9, by decide⟩
private def pivP_r0_011 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm1 pm2 pm5 pm6 pm14 pm15 pm17 pm19 pm23 pm10 pm20 pm9 pm6 pm16 pm4 pm22
private def V_r0_011 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 (-154048) 50265 46767 25470 46767 25470 28512 38218 46767 25470 28512 38218 28512 38218 36582 30766)
    (t4 (-158648) 51715 47853 26518 50510 24313 27523 39976 47853 26518 29911 38996 27523 39976 38614 32345)
    (t4 764629 (-226543) (-226513) (-143517) (-226513) (-143517) (-143530) (-200178) (-226543) (-143321) (-143517) (-200326) (-143517) (-200326) (-200178) (-145289))
    (t4 186337 (-60803) (-54558) (-32071) (-57215) (-29867) (-35201) (-47296) (-57215) (-29867) (-35201) (-47296) (-32814) (-48276) (-45769) (-34871))
    (t4 22083 (-6305) (-8962) (-1989) (-8962) (-1989) 398 (-8957) (-6305) (-4194) (-1989) (-7977) (-1989) (-7977) (-8957) 243)
    (t4 926960 (-279756) (-274825) (-170802) (-276258) (-169572) (-173845) (-241018) (-276258) (-169572) (-173845) (-241018) (-172615) (-241221) (-239382) (-176996))
    (t4 (-1003584) 301732 301702 181319 303134 180089 180102 268201 301732 181123 181319 268147 180089 268349 268201 177945)
    (t4 (-921215) 278062 273041 169785 274443 168751 172928 239275 274474 168554 172915 239423 171698 239477 237748 176334)
    (t4 919770 (-277407) (-273545) (-168854) (-274947) (-167820) (-171030) (-239340) (-273545) (-168854) (-172247) (-239285) (-171030) (-239340) (-237978) (-176117))
    (t4 96143 (-29691) (-29691) (-16224) (-32021) (-14280) (-14280) (-26970) (-29691) (-16224) (-16224) (-26231) (-14280) (-26970) (-26970) (-14463))
    (t4 (-27746) 9050 6720 5646 9050 3702 5646 7917 9050 3702 5646 7917 3702 8655 7917 3426)
    (t4 (-4249) 763 3093 (-427) 3093 (-427) (-2371) 2598 763 1517 (-427) 1860 (-427) 1860 2598 (-283))
    (t4 (-28353) 8890 8890 4181 8890 4181 4181 9445 8890 4181 4181 9445 4181 9445 9445 817)
    (t4 94504 (-27368) (-31759) (-13921) (-31759) (-13921) (-10257) (-32622) (-31759) (-13921) (-10258) (-32622) (-10257) (-32622) (-34013) (-1982))
    (t4 51992 (-19110) (-14719) (-8552) (-14719) (-8552) (-12215) (-9433) (-14719) (-8552) (-12215) (-9433) (-12215) (-9433) (-8042) (-17307))
    (t4 (-764477) 226507 226507 143439 226507 143439 143439 200183 226507 143439 143439 200183 143439 200183 200183 145431)
private def w0_r0_011 : BinTree ℤ 4 :=
  t4 4995096602999123 2432492076349170 2620581845332438 228936989192621 5152738834760128 243914056697052 2219412174199863 5435073459478567 2806141167145865 1466938188523500 161578612614163 138747326438842 321303468303416 693486856352343 1434170256882933 2917789472919974
private def cCols_r0_011 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r0_011 j)) (permG2 (evalTree pivP_r0_011 j) u)))
private def cRows_r0_011 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r0_011 j) u))
private def bNum_r0_011 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 14947 56 20000 (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r0_011 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r0_011 id V_r0_011 = true := rfl
private lemma hAbs_r0_011 : checkRowsAbsScaled 4546768 V_r0_011 = true := rfl
private lemma hWMin_r0_011 : checkAllGe 138747326438842 w0_r0_011 = true := rfl
private lemma hWSum_r0_011 : decide (sumTree w0_r0_011 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r0_011 : checkResTree 10000000000000000 10000000000000000 1280000000000000000000000000000 2 w0_r0_011 cRows_r0_011 bNum_r0_011 = true := rfl
theorem cert_0_1_1 :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 1280000000000000000000000000000 4546768 2 138747326438842
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r0_011 pivP_r0_011
    (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩))
    cCols_r0_011 cRows_r0_011 bNum_r0_011 w0_r0_011 V_r0_011
    (fun j u => by simp [cCols_r0_011, evalTree_buildTree])
    (fun u j => by simp [cRows_r0_011, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r0_011, evalTree_buildTree]
      simpa [show (1280000000000000000000000000000 : ℝ) = (20000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 14947 56 20000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩) u)
    hErr_r0_011 hAbs_r0_011 hWMin_r0_011 hWSum_r0_011 hRes_r0_011
    (by norm_num) (by norm_num)

private def pivK_r0_012 : BinTree (Fin 79) 4 :=
  t4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨11, by decide⟩ ⟨9, by decide⟩
private def pivP_r0_012 : BinTree (Equiv.Perm (Fin 4)) 4 :=
  t4 pm2 pm4 pm6 pm11 pm15 pm17 pm18 pm19 pm22 pm5 pm11 pm6 pm14 pm17 pm10 pm8
private def V_r0_012 : BinTree (BinTree ℤ 4) 4 :=
  t4
    (t4 47470 (-14636) (-15138) (-7044) (-15000) (-7147) (-6694) (-15755) (-15000) (-7147) (-6694) (-15755) (-6980) (-15573) (-15480) (-1882))
    (t4 (-69437) 23142 24623 8493 20385 12029 10746 17113 19644 12636 11536 16740 15072 15397 15477 15218)
    (t4 (-419) 130 130 54 220 (-33) (-33) 255 220 (-33) (-33) 255 63 145 145 (-65))
    (t4 729111 (-214900) (-218137) (-136171) (-214952) (-138829) (-136116) (-190028) (-214900) (-138702) (-136171) (-190150) (-138829) (-189140) (-190028) (-140995))
    (t4 761828 (-225876) (-225374) (-143077) (-225876) (-142623) (-143077) (-199637) (-225876) (-142623) (-143077) (-199637) (-142623) (-199545) (-199637) (-144860))
    (t4 (-862997) 256242 256549 160067 259202 157819 157598 231026 259740 157246 157024 231724 154776 232313 232662 152608)
    (t4 2565 (-1309) 1031 (-763) (-2051) 1808 27 (-3767) (-1309) 1201 (-763) (-3394) 1808 (-4370) (-3767) 4782)
    (t4 (-759381) 225198 224614 142612 225160 142293 142644 198819 225108 142166 142700 198941 142198 198724 198928 144697)
    (t4 733545 (-217032) (-217339) (-138314) (-216130) (-139460) (-139238) (-189143) (-216668) (-138886) (-138664) (-189842) (-139627) (-189069) (-189417) (-145143))
    (t4 31371 (-10232) (-7597) (-6384) (-10232) (-4186) (-6384) (-8951) (-10232) (-4186) (-6384) (-8951) (-4186) (-9786) (-8951) (-3874))
    (t4 32777 (-9647) (-12281) (-4622) (-9647) (-6820) (-4622) (-7504) (-9647) (-6820) (-4622) (-7504) (-6820) (-6669) (-7504) (-7446))
    (t4 (-60400) 18518 19822 9050 19671 9176 8088 18360 18518 10137 9050 17995 9176 17947 18360 6056)
    (t4 32049 (-9628) (-10932) (-4869) (-10781) (-4995) (-3907) (-8916) (-9628) (-5957) (-4869) (-8550) (-4995) (-8503) (-8916) (-5239))
    (t4 146800 (-44424) (-44424) (-24563) (-48815) (-20899) (-20900) (-47543) (-48815) (-20899) (-20900) (-47543) (-17236) (-48934) (-48934) (-8441))
    (t4 (-305) (-2053) (-2053) 2091 2337 (-1573) (-1573) 5488 2337 (-1573) (-1573) 5488 (-5236) 6879 6879 (-10847))
    (t4 (-764476) 226507 226507 143439 226507 143439 143439 200183 226507 143439 143439 200183 143439 200183 200183 145431)
private def w0_r0_012 : BinTree ℤ 4 :=
  t4 2344821064207699 1577150265913655 5433716405784610 992848858129731 5106076951296252 2595009231313996 4838214212288489 417340432609797 2737148425853436 1077432617679968 663146571186579 156909205648550 176936622542270 366045192544073 1697711269806141 3212536496504754
private def cCols_r0_012 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun j => buildTree 4 (fun u => evalTree (SAll (evalTree pivK_r0_012 j)) (permG2 (evalTree pivP_r0_012 j) u)))
private def cRows_r0_012 : BinTree (BinTree ℤ 4) 4 :=
  buildTree 4 (fun u => buildTree 4 (fun j => evalTree (evalTree cCols_r0_012 j) u))
private def bNum_r0_012 : BinTree ℤ 4 :=
  buildTree 4 (bTargetNum 14947 56 20000 (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
set_option maxHeartbeats 4000000 in
private lemma hErr_r0_012 : checkRowsErrScaled 1000000000000000000 250000000000000000 cCols_r0_012 id V_r0_012 = true := rfl
private lemma hAbs_r0_012 : checkRowsAbsScaled 3919593 V_r0_012 = true := rfl
private lemma hWMin_r0_012 : checkAllGe 156909205648550 w0_r0_012 = true := rfl
private lemma hWSum_r0_012 : decide (sumTree w0_r0_012 ≤ 40000000000000000) = true := rfl
set_option maxHeartbeats 4000000 in
private lemma hRes_r0_012 : checkResTree 10000000000000000 10000000000000000 1280000000000000000000000000000 2 w0_r0_012 cRows_r0_012 bNum_r0_012 = true := rfl
theorem cert_0_1_2 :
    HasGramFactorMix (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)) := by
  refine gramFactor_point_exists_weights (m := 79) 100 10000000000000000 10000000000000000 1280000000000000000000000000000 3919593 2 156909205648550
    (by decide) (by decide) (by decide) (by decide) (by decide)
    XAll MAll SAll hMAll hSAll hDAll pivK_r0_012 pivP_r0_012
    (bTarget ((14947 : ℝ) / 20000) ((56 : ℝ) / 20000) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
    cCols_r0_012 cRows_r0_012 bNum_r0_012 w0_r0_012 V_r0_012
    (fun j u => by simp [cCols_r0_012, evalTree_buildTree])
    (fun u j => by simp [cRows_r0_012, evalTree_buildTree])
    (fun u => by
      simp only [bNum_r0_012, evalTree_buildTree]
      simpa [show (1280000000000000000000000000000 : ℝ) = (20000 : ℝ) ^ 7 by norm_num] using
        bTargetNum_div_eq 14947 56 20000 (by norm_num) (fn3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) u)
    hErr_r0_012 hAbs_r0_012 hWMin_r0_012 hWSum_r0_012 hRes_r0_012
    (by norm_num) (by norm_num)

end IsotropicZeroErrorSchmidt.HetSurfR0a
