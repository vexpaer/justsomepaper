import Mathlib
import GramFactorTwirlCore
import GramFactorCertCore
import GramFactorImproveN6X0
import GramFactorImproveN6X1

/-!
# Rank-5 Gram-Factor Certificate Data for `n = 6`

Combined Gram factors `X6`, Walsh moment trees `M6`, `S_6`-averaged base weights `w6_base`,
and pivot column matrix `cCols6`, `cDens6` for `f_6 = 32691 / 50000 = 0.65382` (`M_V = 1000`, `eMax = 2`).
-/

namespace IsotropicZeroErrorSchmidt.GramFactorImproveN6

open Matrix BigOperators IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore

def fn6 (a0 a1 a2 a3 a4 a5 : Fin 6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5

def mkPerm6 (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Fin 6)
    (h1 : ∀ i : Fin 6, fn6 b0 b1 b2 b3 b4 b5 (fn6 a0 a1 a2 a3 a4 a5 i) = i)
    (h2 : ∀ i : Fin 6, fn6 a0 a1 a2 a3 a4 a5 (fn6 b0 b1 b2 b3 b4 b5 i) = i) : Equiv.Perm (Fin 6) :=
  ⟨fn6 a0 a1 a2 a3 a4 a5, fn6 b0 b1 b2 b3 b4 b5, h1, h2⟩

def X6 : Fin 7 → BinTree Vec5 6
  | ⟨0, _⟩ => X6_0
  | ⟨1, _⟩ => X6_1
  | ⟨2, _⟩ => X6_2
  | ⟨3, _⟩ => X6_3
  | ⟨4, _⟩ => X6_4
  | ⟨5, _⟩ => X6_5
  | ⟨6, _⟩ => X6_6

def M6 : Fin 7 → BinTree ℤ 6
  | ⟨0, _⟩ => M6_0
  | ⟨1, _⟩ => M6_1
  | ⟨2, _⟩ => M6_2
  | ⟨3, _⟩ => M6_3
  | ⟨4, _⟩ => M6_4
  | ⟨5, _⟩ => M6_5
  | ⟨6, _⟩ => M6_6

lemma gramMomentsTree_X6 : ∀ k : Fin 7, gramMomentsTree (X6 k) = M6 k := by
  intro k; fin_cases k
  · exact gramMomentsTree_X6_0
  · exact gramMomentsTree_X6_1
  · exact gramMomentsTree_X6_2
  · exact gramMomentsTree_X6_3
  · exact gramMomentsTree_X6_4
  · exact gramMomentsTree_X6_5
  · exact gramMomentsTree_X6_6

lemma hD6_pos : ∀ k : Fin 7, 0 < evalTree (M6 k) 0 := by
  intro k; fin_cases k <;> decide

noncomputable def w6_base : Fin 7 → ℝ
  | ⟨0, _⟩ => (385124208027068 : ℝ) / (10000000000000000 : ℝ)
  | ⟨1, _⟩ => (6505574673333147 : ℝ) / (10000000000000000 : ℝ)
  | ⟨2, _⟩ => (10722450964725 : ℝ) / (10000000000000000 : ℝ)
  | ⟨3, _⟩ => (14078608669676 : ℝ) / (10000000000000000 : ℝ)
  | ⟨4, _⟩ => (136491883495875 : ℝ) / (10000000000000000 : ℝ)
  | ⟨5, _⟩ => (1755169810143067 : ℝ) / (10000000000000000 : ℝ)
  | ⟨6, _⟩ => (1192838365366442 : ℝ) / (10000000000000000 : ℝ)

lemma hw6_min : ∀ k : Fin 7, ((10722450964725 : ℝ) / (10000000000000000 : ℝ)) ≤ w6_base k := by
  intro k; fin_cases k <;> norm_num [w6_base]

lemma cs6_0 : cardSumsTree M6_0 = [3239341472110696425102462021673060775339136, 3921164646697876135748107438886286804857856, 2510054932727695987458046669283602374284416, 3902944826570290784427340801117190023492608, 2617709329117406507622455164513428940771328, 0, 0] := rfl
lemma cs6_1 : cardSumsTree M6_1 = [3233116942244026711918108644474933351719040, 6327790398791369829374612806526372058508288, 5009094647312081442030751994772981151462400, 1593573388022126303744945883343071006054528, 0, 0, 0] := rfl
lemma cs6_2 : cardSumsTree M6_2 = [124031066470766957894542856640620195558934784, -10696040679813665994914956398895059775802112, 242499418726108308580020927650755570096715392, 36209761687827169486152957749462405416673920, -78399597531062568859077281495045228231671168, 279872034667071702935169615934274619655874304, 26638189790705138976678286864586619236164480] := rfl
lemma cs6_3 : cardSumsTree M6_3 = [181814788693735752527640815220282149787952192, 142111843064835499313154369021832138116627584, 151984157310541050585468103163287904073854208, 13772489854935926697591434423578764919090304, 53711671542290360352810326607520200359994368, 292624222055539124587366784709126490218021248, 73054547504778100680021135260904700096784512] := rfl
lemma cs6_4 : cardSumsTree M6_4 = [316257402801583027196715792390940994487869760, 325702361478622826263351931580614500583930368, 110888604259257419813947837298642690126059520, 189345933248537781998590181068666521245300608, 365911001552776931479111760075824602759651968, 272368652854148949421565851494797415441877248, 812913812724004130356127227564117815612928] := rfl
lemma cs6_5 : cardSumsTree M6_5 = [18043532057840051040066299155671691968415360, 35859276746575333105250256592687933196152448, 28999753264352325803317242547492366558554240, 7253304791079638632104341741644985561582976, 51673504159202269027565337217877029562368, 8386830013667865861818416418479565769472, 1703663362051579864621065095064418305536] := rfl
lemma cs6_6 : cardSumsTree M6_6 = [5268992258883390630948523421309899731857984, 7159409265646733294848525865086908710242176, 4051788991975179985030837323415304332483456, 6012339712306948793236968096966943869759232, 3851914740869373204541402415302160030013312, 509414558021807519117043301516165893248, 4272271317591199123096887810998944768] := rfl
lemma d6_0 : evalTree M6_0 0 = 3239341472110696425102462021673060775339136 := rfl
lemma d6_1 : evalTree M6_1 0 = 3233116942244026711918108644474933351719040 := rfl
lemma d6_2 : evalTree M6_2 0 = 124031066470766957894542856640620195558934784 := rfl
lemma d6_3 : evalTree M6_3 0 = 181814788693735752527640815220282149787952192 := rfl
lemma d6_4 : evalTree M6_4 0 = 316257402801583027196715792390940994487869760 := rfl
lemma d6_5 : evalTree M6_5 0 = 18043532057840051040066299155671691968415360 := rfl
lemma d6_6 : evalTree M6_6 0 = 5268992258883390630948523421309899731857984 := rfl

lemma h6_base_match (c : Fin 7) :
    |(∑ k : Fin 7, w6_base k *
        (((cardSumsTree (M6 k)).getD c.val 0 : ℝ) /
          (((6 : ℕ).choose c.val : ℝ) * ((evalTree (M6 k) 0 : ℤ) : ℝ)))) -
      (2 * (32691 / 50000 : ℝ) - 1) ^ c.val| ≤ (1 / 10 ^ 14 : ℝ) := by
  fin_cases c <;> (rw [Fin.sum_univ_seven]; simp only [M6, cs6_0, cs6_1, cs6_2, cs6_3, cs6_4, cs6_5, cs6_6, d6_0, d6_1, d6_2, d6_3, d6_4, d6_5, d6_6, w6_base]; norm_num [List.getD, Nat.choose])

def pivK6 : BinTree (Fin 7) 6 :=
  (.node
    (.node
      (.node
        (.node
          (.node (.node (.leaf (⟨2, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨2, by decide⟩))))
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩)))))
        (.node
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))))
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨2, by decide⟩))))))
      (.node
        (.node
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨2, by decide⟩))))
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨2, by decide⟩)))))
        (.node
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))))
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨2, by decide⟩)) (.leaf (⟨2, by decide⟩)))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))))
          (.node (.node (.leaf (⟨5, by decide⟩)) (.leaf (⟨5, by decide⟩))) (.node (.leaf (⟨5, by decide⟩)) (.leaf (⟨0, by decide⟩)))))
        (.node
          (.node (.node (.leaf (⟨3, by decide⟩)) (.leaf (⟨5, by decide⟩))) (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨3, by decide⟩))))
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨3, by decide⟩)) (.leaf (⟨0, by decide⟩))))))
      (.node
        (.node
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨3, by decide⟩))) (.node (.leaf (⟨5, by decide⟩)) (.leaf (⟨5, by decide⟩))))
          (.node (.node (.leaf (⟨2, by decide⟩)) (.leaf (⟨0, by decide⟩))) (.node (.leaf (⟨5, by decide⟩)) (.leaf (⟨5, by decide⟩)))))
        (.node
          (.node (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨5, by decide⟩))) (.node (.leaf (⟨0, by decide⟩)) (.leaf (⟨0, by decide⟩))))
          (.node (.node (.leaf (⟨4, by decide⟩)) (.leaf (⟨4, by decide⟩))) (.node (.leaf (⟨6, by decide⟩)) (.leaf (⟨1, by decide⟩))))))))

def pivP6 : BinTree (Equiv.Perm (Fin 6)) 6 :=
  (.node
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (mkPerm6 0 1 2 3 4 5 0 1 2 3 4 5 (by decide) (by decide))) (.leaf (mkPerm6 0 1 2 4 3 5 0 1 2 4 3 5 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 4 5 1 3 2 0 5 2 4 3 0 1 (by decide) (by decide))) (.leaf (mkPerm6 3 2 4 1 5 0 5 3 1 0 2 4 (by decide) (by decide)))))
          (.node
            (.node (.leaf (mkPerm6 0 2 3 4 1 5 0 4 1 2 3 5 (by decide) (by decide))) (.leaf (mkPerm6 3 5 1 2 4 0 5 2 3 0 4 1 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 2 3 4 5 0 1 4 5 0 1 2 3 (by decide) (by decide))) (.leaf (mkPerm6 1 2 0 3 5 4 2 0 1 3 5 4 (by decide) (by decide))))))
        (.node
          (.node
            (.node (.leaf (mkPerm6 0 4 1 5 3 2 0 2 5 4 1 3 (by decide) (by decide))) (.leaf (mkPerm6 3 4 0 5 1 2 2 4 5 0 1 3 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 1 5 0 2 4 3 2 0 3 5 4 1 (by decide) (by decide))) (.leaf (mkPerm6 1 4 2 3 0 5 4 0 2 3 1 5 (by decide) (by decide)))))
          (.node
            (.node (.leaf (mkPerm6 1 3 0 4 2 5 2 0 4 1 3 5 (by decide) (by decide))) (.leaf (mkPerm6 2 5 1 4 3 0 5 2 0 4 3 1 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 0 5 2 3 1 4 0 4 2 3 5 1 (by decide) (by decide))) (.leaf (mkPerm6 4 3 1 2 0 5 4 2 3 1 0 5 (by decide) (by decide)))))))
      (.node
        (.node
          (.node
            (.node (.leaf (mkPerm6 0 3 1 4 5 2 0 2 5 1 3 4 (by decide) (by decide))) (.leaf (mkPerm6 2 4 3 5 1 0 5 4 0 2 1 3 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 0 2 1 3 4 5 0 2 1 3 4 5 (by decide) (by decide))) (.leaf (mkPerm6 5 1 2 4 3 0 5 1 2 4 3 0 (by decide) (by decide)))))
          (.node
            (.node (.leaf (mkPerm6 2 4 0 1 3 5 2 3 0 4 1 5 (by decide) (by decide))) (.leaf (mkPerm6 0 1 3 5 4 2 0 1 5 2 4 3 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 2 3 0 4 5 1 2 5 0 1 3 4 (by decide) (by decide))) (.leaf (mkPerm6 1 5 4 3 0 2 4 0 5 3 2 1 (by decide) (by decide))))))
        (.node
          (.node
            (.node (.leaf (mkPerm6 1 2 0 5 3 4 2 0 1 4 5 3 (by decide) (by decide))) (.leaf (mkPerm6 1 3 2 5 4 0 5 0 2 1 4 3 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 0 4 1 2 5 3 0 2 3 5 1 4 (by decide) (by decide))) (.leaf (mkPerm6 0 5 1 3 2 4 0 2 4 3 5 1 (by decide) (by decide)))))
          (.node
            (.node (.leaf (mkPerm6 3 5 2 4 1 0 5 4 2 0 3 1 (by decide) (by decide))) (.leaf (mkPerm6 3 4 1 5 0 2 4 2 5 0 1 3 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 1 2 5 4 0 3 4 0 1 5 3 2 (by decide) (by decide))) (.leaf (mkPerm6 5 4 3 0 2 1 3 5 4 2 1 0 (by decide) (by decide))))))))
    (.node
      (.node
        (.node
          (.node
            (.node (.leaf (mkPerm6 0 3 4 5 1 2 0 4 5 1 2 3 (by decide) (by decide))) (.leaf (mkPerm6 4 5 0 2 1 3 2 4 3 5 0 1 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 2 5 3 4 1 0 5 4 0 2 3 1 (by decide) (by decide))) (.leaf (mkPerm6 0 5 1 2 3 4 0 2 3 4 5 1 (by decide) (by decide)))))
          (.node
            (.node (.leaf (mkPerm6 2 5 0 4 3 1 2 5 0 4 3 1 (by decide) (by decide))) (.leaf (mkPerm6 0 3 4 2 1 5 0 4 3 1 2 5 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 5 0 3 1 4 2 1 3 5 2 4 0 (by decide) (by decide))) (.leaf (mkPerm6 1 4 0 2 3 5 2 0 3 4 1 5 (by decide) (by decide))))))
        (.node
          (.node
            (.node (.leaf (mkPerm6 5 1 3 4 2 0 5 1 4 2 3 0 (by decide) (by decide))) (.leaf (mkPerm6 1 4 5 3 2 0 5 0 4 3 1 2 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 2 3 0 5 4 1 2 5 0 1 4 3 (by decide) (by decide))) (.leaf (mkPerm6 2 0 5 1 4 3 1 3 0 5 4 2 (by decide) (by decide)))))
          (.node
            (.node (.leaf (mkPerm6 1 5 0 4 3 2 2 0 5 4 3 1 (by decide) (by decide))) (.leaf (mkPerm6 2 4 1 5 0 3 4 2 0 5 1 3 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 2 5 0 1 3 4 2 3 0 4 5 1 (by decide) (by decide))) (.leaf (mkPerm6 3 4 0 1 5 2 2 3 5 0 1 4 (by decide) (by decide)))))))
      (.node
        (.node
          (.node
            (.node (.leaf (mkPerm6 0 1 4 5 2 3 0 1 4 5 2 3 (by decide) (by decide))) (.leaf (mkPerm6 4 5 2 3 1 0 5 4 2 3 0 1 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 5 2 4 3 1 0 5 4 1 3 2 0 (by decide) (by decide))) (.leaf (mkPerm6 1 0 4 2 5 3 1 0 3 5 2 4 (by decide) (by decide)))))
          (.node
            (.node (.leaf (mkPerm6 5 0 4 1 2 3 1 3 4 5 2 0 (by decide) (by decide))) (.leaf (mkPerm6 1 3 0 2 5 4 2 0 3 1 5 4 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 5 1 0 4 3 2 2 1 5 4 3 0 (by decide) (by decide))) (.leaf (mkPerm6 1 2 0 5 4 3 2 0 1 5 4 3 (by decide) (by decide))))))
        (.node
          (.node
            (.node (.leaf (mkPerm6 2 5 1 3 4 0 5 2 0 3 4 1 (by decide) (by decide))) (.leaf (mkPerm6 0 3 5 4 2 1 0 5 4 1 3 2 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 0 3 1 5 2 4 0 2 4 1 5 3 (by decide) (by decide))) (.leaf (mkPerm6 2 4 1 3 5 0 5 2 0 3 1 4 (by decide) (by decide)))))
          (.node
            (.node (.leaf (mkPerm6 1 5 3 0 4 2 3 0 5 2 4 1 (by decide) (by decide))) (.leaf (mkPerm6 5 2 4 3 1 0 5 4 1 3 2 0 (by decide) (by decide))))
            (.node (.leaf (mkPerm6 4 1 3 0 2 5 3 1 4 2 0 5 (by decide) (by decide))) (.leaf (mkPerm6 0 3 5 2 1 4 0 4 3 1 5 2 (by decide) (by decide)))))))))

private def pivKey6 (p : Fin 7 × Equiv.Perm (Fin 6)) : ℕ :=
  p.1.val * 46656 + (p.2 0).val * 7776 + (p.2 1).val * 1296 + (p.2 2).val * 216 + (p.2 3).val * 36 + (p.2 4).val * 6 + (p.2 5).val

set_option maxHeartbeats 4000000 in
lemma h_piv6_inj : Function.Injective (fun j : G2 6 => (evalTree pivK6 j, evalTree pivP6 j)) := by
  have hnd : (treeToList (mapTree pivKey6 (zipTree Prod.mk pivK6 pivP6))).Nodup := by decide
  have hinj := treeToList_nodup_injective hnd
  intro j1 j2 h
  apply hinj
  simp only [evalTree_mapTree, evalTree_zipTree, h]

def cCols6 : BinTree (BinTree ℤ 6) 6 :=
  buildTree 6 (fun j => buildTree 6 (fun u => evalTree (M6 (evalTree pivK6 j)) (permG2 (evalTree pivP6 j) u)))

def cDens6 : BinTree ℤ 6 :=
  buildTree 6 (fun j => evalTree (M6 (evalTree pivK6 j)) 0)

lemma hcCols6 : ∀ j u : G2 6,
    evalTree (evalTree cCols6 j) u = evalTree (M6 (evalTree pivK6 j)) (permG2 (evalTree pivP6 j) u) := by
  intro j u; rw [cCols6, evalTree_buildTree, evalTree_buildTree]

lemma hcDens6 : ∀ j : G2 6, evalTree cDens6 j = evalTree (M6 (evalTree pivK6 j)) 0 := by
  intro j; rw [cDens6, evalTree_buildTree]

end IsotropicZeroErrorSchmidt.GramFactorImproveN6
