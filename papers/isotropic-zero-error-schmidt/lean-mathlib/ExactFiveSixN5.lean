import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore
import GramFactorCertCore
import ExactFiveSixCore
import ExactFiveSixN5Data

/-!
# Exact Rank-5 Bell Threshold for `n = 5` (`f_5 = 5^{1/5} / 2`)

Unconditional Lean 4 + Mathlib proof of Theorem 1 (`n = 5`) of
`papers/isotropic-zero-error-schmidt/rank-five-exact-five-six`.
-/

namespace IsotropicZeroErrorSchmidt.ExactFiveSixN5

private abbrev L {α : Type} := @IsotropicZeroErrorSchmidt.GramFactorCertCore.BinTree.leaf α
private abbrev N {α : Type} {k : ℕ} := @IsotropicZeroErrorSchmidt.GramFactorCertCore.BinTree.node α k

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore
  IsotropicZeroErrorSchmidt.ExactFiveSixCore

private def V5_00 : BinTree (BinTree ℤ 5) 3 := (N (N (N (L (N (N (N (N (N (L (-1326)) (L 39)) (N (L 190) (L 1031))) (N (N (L 168) (L 693)) (N (L 535) (L (-241))))) (N (N (N (L 288) (L 580)) (N (L 412) (L (-116)))) (N (N (L 460) (L 226)) (N (L 376) (L 894))))) (N (N (N (N (L 180) (L 700)) (N (L 520) (L (-237)))) (N (N (L 549) (L 160)) (N (L 294) (L 939)))) (N (N (N (L 415) (L 271)) (N (L 385) (L 840))) (N (N (L 370) (L 505)) (N (L 343) (L 0))))))) (L (N (N (N (N (N (L 303) (L (-733))) (N (L (-512)) (L 692))) (N (N (L (-315)) (L 448)) (N (L 225) (L 34)))) (N (N (N (L (-122)) (L 283)) (N (L 25) (L 216))) (N (N (L 165) (L 32)) (N (L 262) (L 60))))) (N (N (N (N (L (-809)) (L 1032)) (N (L 716) (L (-541)))) (N (N (L 577) (L (-245))) (N (L 8) (L 172)))) (N (N (N (L 337) (L (-59))) (N (L 41) (L (-33)))) (N (N (L 2) (L 312)) (N (L 139) (L 0)))))))) (N (L (N (N (N (N (N (L (-890)) (L 352)) (N (L 211) (L 43))) (N (N (L 584) (L (-215))) (N (L (-73)) (L 599)))) (N (N (N (L 293) (L (-20))) (N (L 415) (L 9))) (N (N (L (-206)) (L 669)) (N (L 228) (L 18))))) (N (N (N (N (L (-167)) (L 504)) (N (L 632) (L (-27)))) (N (N (L 286) (L 283)) (N (L 211) (L 168)))) (N (N (N (L 545) (L 130)) (N (L (-399)) (L 882))) (N (N (L 220) (L 88)) (N (L 555) (L 0))))))) (L (N (N (N (N (N (L (-3610)) (L 2138)) (N (L 2209) (L (-833)))) (N (N (L 1710) (L (-229))) (N (L (-403)) (L 821)))) (N (N (N (L 1732) (L 56)) (N (L (-36)) (L (-139)))) (N (N (L 313) (L (-164))) (N (L 151) (L 2519))))) (N (N (N (N (L 3875) (L (-2110))) (N (L (-2288)) (L 2245))) (N (N (L (-1851)) (L 1204)) (N (L 1461) (L (-374))))) (N (N (N (L (-1589)) (L 746)) (N (L 1460) (L (-466)))) (N (N (L 824) (L (-429))) (N (L 268) (L 0))))))))) (N (N (L (N (N (N (N (N (L (-53)) (L (-819))) (N (L (-285)) (L 583))) (N (N (L (-725)) (L 1093)) (N (L 766) (L (-33))))) (N (N (N (L (-1245)) (L 1630)) (N (L 1002) (L (-209)))) (N (N (L 1469) (L (-523))) (N (L (-497)) (L 1021))))) (N (N (N (N (L (-465)) (L 783)) (N (L 256) (L 569))) (N (N (L 658) (L 63)) (N (L 218) (L 156)))) (N (N (N (L 1220) (L (-442))) (N (L 175) (L 318))) (N (N (L (-292)) (L 639)) (N (L 581) (L 0))))))) (L (N (N (N (N (N (L (-426)) (L 1577)) (N (L 838) (L (-1550)))) (N (N (L 1076) (L (-1516))) (N (L (-1074)) (L 581)))) (N (N (N (L 935) (L (-1662))) (N (L (-842)) (L 845))) (N (N (L (-1154)) (L 645)) (N (L 331) (L (-766)))))) (N (N (N (N (L 678) (L (-1399))) (N (L (-591)) (L 594))) (N (N (L (-830)) (L 426)) (N (L 128) (L (-352))))) (N (N (N (L (-693)) (L 537)) (N (L (-137)) (L (-805)))) (N (N (L 140) (L (-668))) (N (L (-352)) (L 0)))))))) (N (L (N (N (N (N (N (L 3566) (L (-1407))) (N (L (-1056)) (L (-291)))) (N (N (L (-848)) (L (-614))) (N (L (-964)) (L (-865))))) (N (N (N (L (-422)) (L (-1008))) (N (L (-1388)) (L (-475)))) (N (N (L (-1653)) (L (-328))) (N (L 36) (L (-1507)))))) (N (N (N (N (L (-588)) (L (-818))) (N (L (-1228)) (L (-652)))) (N (N (L (-1474)) (L (-469))) (N (L (-182)) (L (-1356))))) (N (N (N (L (-1506)) (L (-438))) (N (L (-173)) (L (-1278)))) (N (N (L 93) (L (-1526))) (N (L (-1930)) (L 0))))))) (L (N (N (N (N (N (L 3573) (L (-2693))) (N (L 1525) (L (-1077)))) (N (N (L (-2319)) (L 2477)) (N (L (-1936)) (L (-2371))))) (N (N (N (L 1142) (L (-774))) (N (L (-5053)) (L 386))) (N (N (L (-1208)) (L (-2791))) (N (L 1100) (L (-449)))))) (N (N (N (N (L 545) (L 365)) (N (L (-4787)) (L (-89)))) (N (N (L (-768)) (L (-3684))) (N (L 205) (L 128)))) (N (N (N (L (-4182)) (L (-839))) (N (L 2651) (L (-4461)))) (N (N (L 356) (L 601)) (N (L (-4286)) (L 0))))))))))
private def V5_01 : BinTree (BinTree ℤ 5) 3 := (N (N (N (L (N (N (N (N (N (L (-3664)) (L 1482)) (N (L 750) (L 526))) (N (N (L 1017) (L 367)) (N (L 1111) (L 1040)))) (N (N (N (L 282) (L 1042)) (N (L 1851) (L 344))) (N (N (L 1589) (L 686)) (N (L (-62)) (L 1282))))) (N (N (N (N (L 1020) (L 223)) (N (L 1120) (L 1149))) (N (N (L 1105) (L 1034)) (N (L 372) (L 1079)))) (N (N (N (L 1494) (L 715)) (N (L 199) (L 1286))) (N (N (L (-143)) (L 1542)) (N (L 2309) (L 0))))))) (L (N (N (N (N (N (L 153) (L (-102))) (N (L 82) (L 127))) (N (N (L 926) (L (-843))) (N (L (-750)) (L 201)))) (N (N (N (L 2067) (L (-1829))) (N (L (-1946)) (L 1022))) (N (N (L (-3002)) (L 1609)) (N (L 1698) (L (-1749)))))) (N (N (N (N (L (-526)) (L 850)) (N (L 706) (L (-1778)))) (N (N (L (-71)) (L (-371))) (N (L (-530)) (L 2098)))) (N (N (N (L (-1231)) (L 526)) (N (L (-125)) (L (-372)))) (N (N (L 1149) (L (-1142))) (N (L (-2257)) (L 0)))))))) (N (L (N (N (N (N (N (L (-2209)) (L (-6980))) (N (L (-4110)) (L 9649))) (N (N (L (-4588)) (L 10798)) (N (L 7475) (L (-3489))))) (N (N (N (L (-3741)) (L 9314)) (N (L 6061) (L (-2918)))) (N (N (L 6885) (L (-3122))) (N (L (-524)) (L 6590))))) (N (N (N (N (L (-3068)) (L 8622)) (N (L 5436) (L (-2322)))) (N (N (L 5979) (L (-2495))) (N (L 24) (L 5453)))) (N (N (N (L 5121) (L (-1223))) (N (L 1436) (L 5129))) (N (N (L 586) (L 5955)) (N (L 2845) (L 0))))))) (L (N (N (N (N (N (L (-23299)) (L 8747)) (N (L 6781) (L 2569))) (N (N (L 5884) (L 3988)) (N (L 6065) (L 5581)))) (N (N (N (L 4352) (L 5453)) (N (L 7620) (L 3958))) (N (N (L 8782) (L 3298)) (N (L 1356) (L 8302))))) (N (N (N (N (L 4758) (L 4968)) (N (L 7222) (L 4426))) (N (N (L 8339) (L 3674)) (N (L 2022) (L 8006)))) (N (N (N (L 9995) (L 2276)) (N (L 663) (L 9186))) (N (N (L (-482)) (L 10314)) (N (L 12532) (L 0))))))))) (N (N (L (N (N (N (N (N (L (-3567)) (L 471)) (N (L (-640)) (L 2744))) (N (N (L (-671)) (L 2145)) (N (L 3521) (L (-605))))) (N (N (N (L (-480)) (L 2511)) (N (L 4099) (L (-274)))) (N (N (L 3395) (L (-445))) (N (L (-1566)) (L 3898))))) (N (N (N (N (L 1494) (L 57)) (N (L 1403) (L 1125))) (N (N (L 1337) (L 1421)) (N (L 236) (L 1533)))) (N (N (N (L 1191) (L 1103)) (N (L (-17)) (L 1490))) (N (N (L 439) (L 1283)) (N (L 2563) (L 0))))))) (L (N (N (N (N (N (L (-2922)) (L 381)) (N (L 587) (L 1839))) (N (N (L 1993) (L (-130))) (N (L (-261)) (L 651)))) (N (N (N (L 2488) (L (-478))) (N (L (-980)) (L 1373))) (N (N (L (-2262)) (L 2408)) (N (L 2873) (L (-1087)))))) (N (N (N (N (L (-565)) (L 3154)) (N (L 2739) (L (-1089)))) (N (N (L 1145) (L (-462))) (N (L (-143)) (L 2710)))) (N (N (N (L 494) (L (-17))) (N (L 58) (L 1898))) (N (N (L 1597) (L 149)) (N (L (-239)) (L 0)))))))) (N (L (N (N (N (N (N (L 5381) (L (-5162))) (N (L (-3747)) (L 2387))) (N (N (L (-3055)) (L 1875)) (N (L 885) (L (-310))))) (N (N (N (L (-4282)) (L 3098)) (N (L 1751) (L (-1235)))) (N (N (L 1318) (L (-769))) (N (L 1048) (L (-1435)))))) (N (N (N (N (L (-5923)) (L 4971)) (N (L 3209) (L (-2742)))) (N (N (L 2666) (L (-1826))) (N (L (-877)) (L 122)))) (N (N (N (L 3773) (L (-2808))) (N (L (-2077)) (L 1138))) (N (N (L (-1531)) (L 922)) (N (L (-862)) (L 0))))))) (L (N (N (N (N (N (L 6596) (L (-2801))) (N (L (-4770)) (L 705))) (N (N (L (-3940)) (L 144)) (N (L 1983) (L (-1222))))) (N (N (N (L (-2302)) (L (-1347))) (N (L 267) (L 556))) (N (N (L (-174)) (L 1388)) (N (L (-731)) (L (-2637)))))) (N (N (N (N (L (-4953)) (L 856)) (N (L 3055) (L (-1921)))) (N (N (L 2292) (L (-1398))) (N (L (-2787)) (L (-409))))) (N (N (N (L 392) (L 141)) (N (L (-1713)) (L (-1692)))) (N (N (L (-949)) (L (-2583))) (N (L (-980)) (L 0))))))))))
private def V5_10 : BinTree (BinTree ℤ 5) 3 := (N (N (N (L (N (N (N (N (N (L (-4098)) (L 3430)) (N (L 2231) (L (-1861)))) (N (N (L 1588) (L (-725))) (N (L 29) (L 1263)))) (N (N (N (L 883) (L (-482))) (N (L 1225) (L 486))) (N (N (L 1673) (L 155)) (N (L (-831)) (L 1677))))) (N (N (N (N (L 2807) (L (-1838))) (N (L (-1014)) (L 2470))) (N (N (L (-2)) (L 2294)) (N (L 527) (L (-88))))) (N (N (N (L 183) (L 628)) (N (L 315) (L (-435)))) (N (N (L (-755)) (L 856)) (N (L 2700) (L 0))))))) (L (N (N (N (N (N (L 9237) (L (-4720))) (N (L (-4341)) (L 827))) (N (N (L (-4333)) (L 475)) (N (L 468) (L (-2893))))) (N (N (N (L (-3070)) (L (-318))) (N (L (-1229)) (L (-1605)))) (N (N (L (-1204)) (L (-1936))) (N (L (-1199)) (L (-2389)))))) (N (N (N (N (L (-3633)) (L 278)) (N (L (-526)) (L (-2481)))) (N (N (L (-746)) (L (-2238))) (N (L (-1793)) (L (-1858))))) (N (N (N (L (-1418)) (L (-145))) (N (L (-900)) (L (-2173)))) (N (N (L (-572)) (L (-2286))) (N (L (-3740)) (L 0)))))))) (N (L (N (N (N (N (N (L (-4865)) (L 1167)) (N (L 1966) (L 318))) (N (N (L 9) (L 2506)) (N (L 1897) (L 613)))) (N (N (N (L (-217)) (L 2813)) (N (L 1893) (L 577))) (N (N (L 4004) (L (-1049))) (N (L (-715)) (L 3025))))) (N (N (N (N (L 2474) (L (-280))) (N (L (-442)) (L 2958))) (N (N (L 1316) (L 1096)) (N (L 2505) (L 533)))) (N (N (N (L 1267) (L 1055)) (N (L 1730) (L 884))) (N (N (L (-216)) (L 2492)) (N (L 1933) (L 0))))))) (L (N (N (N (N (N (L 7463) (L (-3457))) (N (L 21) (L (-2280)))) (N (N (L (-2670)) (L 614)) (N (L (-3470)) (L (-1896))))) (N (N (N (L (-1231)) (L (-978))) (N (L (-4290)) (L (-937)))) (N (N (L (-1840)) (L (-3034))) (N (L 29) (L (-2389)))))) (N (N (N (N (L (-868)) (L (-1263))) (N (L (-4845)) (L (-268)))) (N (N (L (-2426)) (L (-2724))) (N (L 39) (L (-3147))))) (N (N (N (L (-3408)) (L (-1700))) (N (L 2296) (L (-4233)))) (N (N (L (-700)) (L (-1688))) (N (L (-4572)) (L 0))))))))) (N (N (L (N (N (N (N (N (L 4932) (L (-3620))) (N (L (-4221)) (L 2307))) (N (N (L (-3677)) (L 1578)) (N (L 2476) (L (-1468))))) (N (N (N (L (-3255)) (L 1200)) (N (L 1576) (L (-431)))) (N (N (L 1146) (L (-408))) (N (L (-826)) (L (-1717)))))) (N (N (N (N (L (-5391)) (L 3024)) (N (L 3817) (L (-2466)))) (N (N (L 3322) (L (-1383))) (N (L (-2226)) (L 731)))) (N (N (N (L 2596) (L (-802))) (N (L (-1745)) (L 888))) (N (N (L (-1037)) (L 804)) (N (L 105) (L 0))))))) (L (N (N (N (N (N (L 5589) (L (-2502))) (N (L (-2717)) (L 336))) (N (N (L (-1482)) (L (-986))) (N (L (-814)) (L (-842))))) (N (N (N (L (-1785)) (L (-517))) (N (L (-491)) (L (-1310)))) (N (N (L (-1893)) (L (-244))) (N (L (-186)) (L (-2333)))))) (N (N (N (N (L (-3433)) (L 1176)) (N (L 1041) (L (-2769)))) (N (N (L 6) (L (-1518))) (N (L (-1194)) (L 22)))) (N (N (N (L 334) (L (-1941))) (N (L (-1982)) (L (-773)))) (N (N (L (-842)) (L (-1641))) (N (L (-584)) (L 0)))))))) (N (L (N (N (N (N (N (L (-632)) (L (-90))) (N (L 633) (L (-254)))) (N (N (L (-1106)) (L 1647)) (N (L 545) (L (-252))))) (N (N (N (L (-1697)) (L 2104)) (N (L 1263) (L (-582)))) (N (N (L 3241) (L (-2019))) (N (L (-1230)) (L 1847))))) (N (N (N (N (L 1035) (L (-751))) (N (L (-1311)) (L 1955))) (N (N (L 123) (L 126)) (N (L 684) (L (-1737))))) (N (N (N (L 759) (L (-322))) (N (L 811) (L 179))) (N (N (L (-876)) (L 1404)) (N (L 2122) (L 0))))))) (L (N (N (N (N (N (L (-5118)) (L 3188)) (N (L (-1050)) (L 1340))) (N (N (L 2822) (L (-2241))) (N (L 2188) (L 2773)))) (N (N (N (L (-685)) (L 1047)) (N (L 5369) (L (-51)))) (N (N (L 1488) (L 3184)) (N (L (-748)) (L 794))))) (N (N (N (N (L (-74)) (L 243)) (N (L 5084) (L 99))) (N (N (L 1021) (L 3677)) (N (L 177) (L 595)))) (N (N (N (L 4482) (L 797)) (N (L (-2324)) (L 5269))) (N (N (L 13) (L 117)) (N (L 4652) (L 0))))))))))
private def V5_11 : BinTree (BinTree ℤ 5) 3 := (N (N (N (L (N (N (N (N (N (L 791) (L 1441)) (N (L (-2321)) (L (-86)))) (N (N (L 617) (L (-2816))) (N (L 1246) (L 697)))) (N (N (N (L (-2101)) (L (-366))) (N (L 3954) (L (-2034)))) (N (N (L 701) (L 1168)) (N (L (-2794)) (L 695))))) (N (N (N (N (L (-720)) (L (-1866))) (N (L 2746) (L (-879)))) (N (N (L (-761)) (L 2229)) (N (L (-1361)) (L (-1313))))) (N (N (N (L 2114) (L (-79))) (N (L (-3444)) (L 1755))) (N (N (L (-1123)) (L (-790))) (N (L 2671) (L 0))))))) (L (N (N (N (N (N (L 92) (L 1055)) (N (L 1159) (L (-1701)))) (N (N (L (-413)) (L (-17))) (N (L (-217)) (L (-719))))) (N (N (N (L (-565)) (L 45)) (N (L 36) (L (-884)))) (N (N (L 1979) (L (-2191))) (N (L (-2165)) (L 1374))))) (N (N (N (N (L 2580) (L (-3346))) (N (L (-3222)) (L 2730))) (N (N (L (-1871)) (L 618)) (N (L 484) (L (-1362))))) (N (N (N (L (-1533)) (L 406)) (N (L 906) (L (-1091)))) (N (N (L (-886)) (L 83)) (N (L (-126)) (L 0)))))))) (N (L (N (N (N (N (N (L (-6302)) (L 6772)) (N (L 4358) (L (-3137)))) (N (N (L 5548) (L (-4625))) (N (L (-1632)) (L 800)))) (N (N (N (L 7340) (L (-6428))) (N (L (-3644)) (L 2464))) (N (N (L (-5050)) (L 3367)) (N (L 1349) (L (-1039)))))) (N (N (N (N (L 5494) (L (-4440))) (N (L (-1874)) (L 628))) (N (N (L (-2977)) (L 1873)) (N (L (-270)) (L 1048)))) (N (N (N (L (-4908)) (L 3575)) (N (L 1083) (L (-1056)))) (N (N (L 2406) (L (-2074))) (N (L 503) (L 0))))))) (L (N (N (N (N (N (L 5334) (L (-2561))) (N (L 1312) (L (-1979)))) (N (N (L (-1289)) (L 389)) (N (L (-3645)) (L (-2093))))) (N (N (N (L 1884) (L (-2592))) (N (L (-6930)) (L 1271))) (N (N (L (-4218)) (L (-1690))) (N (L 2188) (L (-3064)))))) (N (N (N (N (L (-994)) (L 606)) (N (L (-3995)) (L (-2039)))) (N (N (L (-804)) (L (-4286))) (N (L (-886)) (L (-674))))) (N (N (N (L (-4346)) (L (-1344))) (N (L 1562) (L (-3218)))) (N (N (L (-106)) (L (-979))) (N (L (-5289)) (L 0))))))))) (N (N (L (N (N (N (N (N (L 4486) (L 5001)) (N (L 2951) (L (-8530)))) (N (N (L 2729) (L (-8857))) (N (L (-6687)) (L 3335)))) (N (N (N (L 1147) (L (-7344))) (N (L (-5089)) (L 1670))) (N (N (L (-5151)) (L 1346)) (N (L (-678)) (L (-5991)))))) (N (N (N (N (L 1554) (L (-7835))) (N (L (-5478)) (L 2124))) (N (N (L (-5370)) (L 1545)) (N (L (-188)) (L (-6033))))) (N (N (N (L (-3664)) (L 105)) (N (L (-1581)) (L (-4805)))) (N (N (L (-1466)) (L (-5079))) (N (L (-2796)) (L 0))))))) (L (N (N (N (N (N (L (-14303)) (L 8695)) (N (L 11109) (L (-4562)))) (N (N (L 9919) (L (-3074))) (N (L (-6067)) (L 4225)))) (N (N (N (L 8127) (L (-1271))) (N (L (-4055)) (L 2561))) (N (N (L (-2649)) (L 1658)) (N (L 3676) (L 1760))))) (N (N (N (N (L 9973) (L (-3259))) (N (L (-5825)) (L 4397))) (N (N (L (-4722)) (L 3152)) (N (L 5295) (L (-327))))) (N (N (N (L (-2791)) (L 1450)) (N (L 3942) (L 1777))) (N (N (L 2619) (L 2795)) (N (L 218) (L 0)))))))) (N (L (N (N (N (N (N (L 20788) (L (-8291))) (N (L (-9143)) (L 117))) (N (N (L (-5159)) (L (-4349))) (N (L (-3424)) (L (-3917))))) (N (N (N (L (-5758)) (L (-3758))) (N (L (-2846)) (L (-4539)))) (N (N (L (-6944)) (L (-1127))) (N (L (-1950)) (L (-7203)))))) (N (N (N (N (L (-6289)) (L (-3207))) (N (L (-2277)) (L (-5166)))) (N (N (L (-6047)) (L (-1775))) (N (L (-2453)) (L (-6464))))) (N (N (N (L (-5442)) (L (-2302))) (N (L (-3095)) (L (-6026)))) (N (N (L 1163) (L (-9977))) (N (L (-9026)) (L 0))))))) (L (N (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0))))) (N (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 0)))) (N (N (N (L 0) (L 0)) (N (L 0) (L 0))) (N (N (L 0) (L 0)) (N (L 0) (L 1000))))))))))
private def V5_tree : BinTree (BinTree ℤ 5) 5 := .node (.node V5_00 V5_01) (.node V5_10 V5_11)

set_option maxHeartbeats 4000000 in
private lemma h5_err_00 : checkRowsErr 1000 1000 3 cCols5 cDens5 (fun bs => .cons false (.cons false bs)) V5_00 = true := rfl

set_option maxHeartbeats 4000000 in
private lemma h5_err_01 : checkRowsErr 1000 1000 3 cCols5 cDens5 (fun bs => .cons false (.cons true bs)) V5_01 = true := rfl

set_option maxHeartbeats 4000000 in
private lemma h5_err_10 : checkRowsErr 1000 1000 3 cCols5 cDens5 (fun bs => .cons true (.cons false bs)) V5_10 = true := rfl

set_option maxHeartbeats 4000000 in
private lemma h5_err_11 : checkRowsErr 1000 1000 3 cCols5 cDens5 (fun bs => .cons true (.cons true bs)) V5_11 = true := rfl

private lemma h5_err : checkRowsErr 1000 1000 3 cCols5 cDens5 id V5_tree = true := by
  simp only [V5_tree, checkRowsErr, Bool.and_eq_true]
  exact ⟨⟨h5_err_00, h5_err_01⟩, ⟨h5_err_10, h5_err_11⟩⟩

private lemma h5_V : checkRowsAbs 194898 V5_tree = true := rfl

/-- Exact 5-copy rank-5 Bell threshold `f_5 = 5^(1/5) / 2`. -/
noncomputable def f5_exact : ℝ := (5 : ℝ) ^ ((1 : ℝ) / 5) / 2

lemma f5_exact_pow : (2 * f5_exact) ^ 5 = (5 : ℝ) := by
  have h1 : 2 * f5_exact = (5 : ℝ) ^ ((1 : ℝ) / 5) := by unfold f5_exact; ring
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

lemma f5_exact_bracket : r5_lo < 2 * f5_exact - 1 ∧ 2 * f5_exact - 1 < r5_hi := by
  have hpow : (1 + (2 * f5_exact - 1)) ^ 5 = (5 : ℝ) := by
    have : 1 + (2 * f5_exact - 1) = 2 * f5_exact := by ring
    rw [this, f5_exact_pow]
  have hpos : 0 ≤ 2 * f5_exact := by
    unfold f5_exact; positivity
  constructor
  · by_contra hle; push Not at hle
    have h1 : (1 + (2 * f5_exact - 1)) ^ 5 ≤ (1 + r5_lo) ^ 5 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 5
    linarith [hr5_bracket.1, hpow]
  · by_contra hle; push Not at hle
    have h1 : (1 + r5_hi) ^ 5 ≤ (1 + (2 * f5_exact - 1)) ^ 5 :=
      pow_le_pow_left₀ (by simp [r5_hi]; norm_num) (by linarith) 5
    linarith [hr5_bracket.2, hpow]

/-- Unconditional `n = 5` exact rank-5 Bell-threshold and local unequal-fidelity criterion theorem
(`f_5 = 5^{1/5} / 2`, neighborhood radius `10^{-16}`). -/
theorem thm_exact_five_six_n5 :
    sSup { x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) (fun _ => x)) } = f5_exact ∧
    IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) (fun _ => f5_exact)) ∧
    ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) (fun _ => f5_exact)) ∧
    (∀ F : Fin 5 → ℝ, (∀ i : Fin 5, |F i - f5_exact| ≤ (10 : ℝ) ^ (-16 : ℤ)) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 5 => 2) F)) ↔
        ∏ i : Fin 5, (2 * F i) ≤ 5) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 5 => 2) (fun i => 2 * F i - 1))) := by
  have hbr := f5_exact_bracket
  have hf_lo_num : (1 + r5_lo) / 2 < f5_exact := by linarith [hbr.1]
  have hf_hi_num : f5_exact < (1 + r5_hi) / 2 := by linarith [hbr.2]
  have h_base_match : ∀ c : Fin 5,
      |(∑ k : Fin 5, w5_base k * (((cardSumsTree (M5 k)).getD c.val 0 : ℝ) /
        (((5 : ℕ).choose c.val : ℝ) * ((evalTree (M5 k) 0 : ℤ) : ℝ)))) -
        (2 * f5_exact - 1) ^ c.val| ≤ (1 / 10 ^ 14 : ℝ) := by
    intro c
    have hb := h5_base_match_bounds c
    have hpow_lo : r5_lo ^ c.val ≤ (2 * f5_exact - 1) ^ c.val :=
      pow_le_pow_left₀ (by simp [r5_lo]; norm_num) (le_of_lt hbr.1) c.val
    have hr_nn : (0 : ℝ) ≤ 2 * f5_exact - 1 := by
      have : (0 : ℝ) ≤ r5_lo := by simp [r5_lo]; norm_num
      linarith [hbr.1]
    have hpow_hi : (2 * f5_exact - 1) ^ c.val ≤ r5_hi ^ c.val :=
      pow_le_pow_left₀ hr_nn (le_of_lt hbr.2) c.val
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_surf : ∀ F : Fin 5 → ℝ, (∀ i : Fin 5, |F i - f5_exact| ≤ (10 : ℝ) ^ (-14 : ℤ)) →
      (∏ i : Fin 5, (2 * F i) = 5) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 5 => 2) F) :=
    exactProjector_surface_isSchmidtNumberLe_five (by omega)
      f5_exact ((10 : ℝ) ^ (-14 : ℤ)) (1 / 10 ^ 14 : ℝ) w5_min
      (by norm_num) (by norm_num)
      (by simp only [r5_lo] at hf_lo_num; norm_num at hf_lo_num ⊢; linarith)
      (by simp only [r5_hi] at hf_hi_num; norm_num at hf_hi_num ⊢; linarith)
      X5 A5 d5 hAdj5 M5 hM5 hD5_pos hBell5
      w5_base hw5_min h_base_match
      pivK5 pivP5 h_piv5_inj cCols5 cDens5 hcCols5 hcDens5
      V5_tree 1000 1000 3 194898 (by decide) (by decide) (by decide)
      h5_err h5_V (by simp only [w5_min]; norm_num [Nat.factorial])
  have h_fw_old : ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin 5 => 2)
      (fun _ => (2 * (6896791071 / 10000000000 : ℝ) - 1))) :=
    coherenceKernel_fw_gt_five_of_parity (n := 5) (2 * (6896791071 / 10000000000 : ℝ) - 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_sn4_lb : (4 : ℝ) < (2 * (f5_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ 5 := by
    have h1 : (2 * ((1 + r5_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 5 ≤
        (2 * (f5_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ 5 :=
      pow_le_pow_left₀ (by simp [r5_lo]; norm_num) (by linarith) 5
    have h2 : (4 : ℝ) < (2 * ((1 + r5_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 5 := by
      simp only [r5_lo]; norm_num
    exact lt_of_lt_of_le h2 h1
  have h_raise_ub : (5 : ℝ) / (2 * (2 * (f5_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ (5 - 1)) ≤
      f5_exact + (10 : ℝ) ^ (-14 : ℤ) := by
    have h1 : (2 * ((1 + r5_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 4 ≤
        (2 * (f5_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ 4 :=
      pow_le_pow_left₀ (by simp [r5_lo]; norm_num) (by linarith) 4
    have hpos1 : (0 : ℝ) < 2 * (2 * ((1 + r5_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 4 := by
      simp only [r5_lo]; positivity
    have h2 : (5 : ℝ) / (2 * (2 * (f5_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ 4) ≤
        (5 : ℝ) / (2 * (2 * ((1 + r5_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 4) :=
      div_le_div_of_nonneg_left (by norm_num) hpos1 (by linarith)
    have h3 : (5 : ℝ) / (2 * (2 * ((1 + r5_lo) / 2 - (10 : ℝ) ^ (-16 : ℤ))) ^ 4) ≤
        (1 + r5_lo) / 2 + (10 : ℝ) ^ (-14 : ℤ) := by
      simp only [r5_lo]; norm_num
    change (5 : ℝ) / (2 * (2 * (f5_exact - (10 : ℝ) ^ (-16 : ℤ))) ^ 4) ≤ f5_exact + (10 : ℝ) ^ (-14 : ℤ)
    linarith
  exact exactEndpoint_box_criterion (by omega)
    f5_exact ((10 : ℝ) ^ (-16 : ℤ)) ((10 : ℝ) ^ (-14 : ℤ))
    (2 * (6896791071 / 10000000000 : ℝ) - 1)
    f5_exact_pow (by norm_num) (by norm_num)
    (by simp only [r5_lo] at hf_lo_num; norm_num at hf_lo_num ⊢; linarith)
    (by simp only [r5_hi] at hf_hi_num; norm_num at hf_hi_num ⊢; linarith)
    h_sn4_lb h_raise_ub h_surf
    (by norm_num)
    (by simp only [r5_lo] at hf_lo_num; norm_num at hf_lo_num ⊢; linarith)
    h_fw_old

end IsotropicZeroErrorSchmidt.ExactFiveSixN5
