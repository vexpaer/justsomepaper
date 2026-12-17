/-
  PTRTStability/AcousticUpperBound.lean
  Theorem 4: Exact rational Stein Lyapunov instability certificate for the 5×5
  y-even acoustic block L_even at (k_x, k_y) = (π/2, π), u_x = 1/5,
  ω_1 = 199/100, ω_2 = 39/20, r_0 = 201/200 > 1 (explaining the upper boundary
  ω_{2,max} of the optimal plateau in Remark 2.8).
-/


import PTRTStability.Algebra
import PTRTStability.D2Q9Basis
import PTRTStability.QRatField
import PTRTStability.SteinLyapunov
import PTRTStability.RestState
import PTRTStability.ShearBlockLowerBound


namespace PTRTStability


def A_even_t4 : CQMat 5 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (⟨2, 9, by decide⟩)
  | 0, 1 => ⟨0, ⟨1, 3, by decide⟩⟩
  | 0, 2 => Cx.ofReal (⟨-1, 3, by decide⟩)
  | 0, 3 => Cx.ofReal (⟨-4, 3, by decide⟩)
  | 0, 4 => ⟨0, QRat.ofInt (-2)⟩
  | 1, 0 => ⟨0, ⟨1, 9, by decide⟩⟩
  | 1, 2 => ⟨0, ⟨1, 3, by decide⟩⟩
  | 1, 3 => ⟨0, ⟨-2, 3, by decide⟩⟩
  | 2, 0 => ⟨⟨313, 5625, by decide⟩, ⟨199, 2250, by decide⟩⟩
  | 2, 1 => ⟨0, ⟨-1849, 7500, by decide⟩⟩
  | 2, 2 => ⟨⟨-313, 3750, by decide⟩, ⟨199, 750, by decide⟩⟩
  | 2, 3 => ⟨⟨-626, 1875, by decide⟩, ⟨-199, 375, by decide⟩⟩
  | 2, 4 => ⟨0, ⟨1849, 1250, by decide⟩⟩
  | 3, 0 => Cx.ofReal (⟨22, 75, by decide⟩)
  | 3, 1 => ⟨0, ⟨11, 25, by decide⟩⟩
  | 3, 2 => Cx.ofReal (⟨-11, 25, by decide⟩)
  | 3, 3 => Cx.ofReal (⟨11, 50, by decide⟩)
  | 3, 4 => ⟨0, ⟨33, 100, by decide⟩⟩
  | 4, 0 => ⟨0, ⟨19, 135, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨19, 45, by decide⟩⟩
  | 4, 3 => ⟨0, ⟨19, 180, by decide⟩⟩
  | _, _ => 0


def P_even_t4 : CQMat 5 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (⟨-1323, 1000, by decide⟩)
  | 0, 1 => ⟨⟨186, 125, by decide⟩, ⟨-149, 250, by decide⟩⟩
  | 0, 2 => ⟨⟨499, 250, by decide⟩, ⟨6239, 1000, by decide⟩⟩
  | 0, 3 => ⟨⟨-12, 125, by decide⟩, ⟨3879, 500, by decide⟩⟩
  | 0, 4 => ⟨⟨-953, 500, by decide⟩, ⟨-6019, 500, by decide⟩⟩
  | 1, 0 => ⟨⟨186, 125, by decide⟩, ⟨149, 250, by decide⟩⟩
  | 1, 1 => Cx.ofReal (⟨-223, 1000, by decide⟩)
  | 1, 2 => ⟨⟨203, 200, by decide⟩, ⟨-2027, 500, by decide⟩⟩
  | 1, 3 => ⟨⟨3533, 1000, by decide⟩, ⟨-2691, 500, by decide⟩⟩
  | 1, 4 => ⟨⟨-4691, 1000, by decide⟩, ⟨4987, 500, by decide⟩⟩
  | 2, 0 => ⟨⟨499, 250, by decide⟩, ⟨-6239, 1000, by decide⟩⟩
  | 2, 1 => ⟨⟨203, 200, by decide⟩, ⟨2027, 500, by decide⟩⟩
  | 2, 2 => Cx.ofReal (⟨-1057, 100, by decide⟩)
  | 2, 3 => ⟨⟨-1619, 100, by decide⟩, ⟨-817, 250, by decide⟩⟩
  | 2, 4 => ⟨⟨283, 8, by decide⟩, ⟨304, 125, by decide⟩⟩
  | 3, 0 => ⟨⟨-12, 125, by decide⟩, ⟨-3879, 500, by decide⟩⟩
  | 3, 1 => ⟨⟨3533, 1000, by decide⟩, ⟨2691, 500, by decide⟩⟩
  | 3, 2 => ⟨⟨-1619, 100, by decide⟩, ⟨817, 250, by decide⟩⟩
  | 3, 3 => Cx.ofReal (⟨-7909, 500, by decide⟩)
  | 3, 4 => ⟨⟨4413, 125, by decide⟩, ⟨-8091, 1000, by decide⟩⟩
  | 4, 0 => ⟨⟨-953, 500, by decide⟩, ⟨6019, 500, by decide⟩⟩
  | 4, 1 => ⟨⟨-4691, 1000, by decide⟩, ⟨-4987, 500, by decide⟩⟩
  | 4, 2 => ⟨⟨283, 8, by decide⟩, ⟨-304, 125, by decide⟩⟩
  | 4, 3 => ⟨⟨4413, 125, by decide⟩, ⟨8091, 1000, by decide⟩⟩
  | 4, 4 => Cx.ofReal (⟨-56593, 1000, by decide⟩)
  | _, _ => 0


def AP_even_t4 : CQMat 5 := fun i j =>
  match i.val, j.val with
  | 0, 0 => ⟨⟨33667673, 33750000, by decide⟩, ⟨-45502801, 16875000, by decide⟩⟩
  | 0, 1 => ⟨⟨319189, 843750, by decide⟩, ⟨76513937, 33750000, by decide⟩⟩
  | 0, 2 => ⟨⟨-4797899, 843750, by decide⟩, ⟨-1222807, 675000, by decide⟩⟩
  | 0, 3 => ⟨⟨-79657, 15000, by decide⟩, ⟨-1678498, 703125, by decide⟩⟩
  | 0, 4 => ⟨⟨14877029, 1125000, by decide⟩, ⟨14995021, 33750000, by decide⟩⟩
  | 1, 0 => ⟨⟨-14065489, 7500000, by decide⟩, ⟨914363, 937500, by decide⟩⟩
  | 1, 1 => ⟨⟨1462459, 1250000, by decide⟩, ⟨-2700433, 1500000, by decide⟩⟩
  | 1, 2 => ⟨⟨263819, 75000, by decide⟩, ⟨2889307, 750000, by decide⟩⟩
  | 1, 3 => ⟨⟨6359383, 1875000, by decide⟩, ⟨2250409, 750000, by decide⟩⟩
  | 1, 4 => ⟨⟨-15323017, 1875000, by decide⟩, ⟨-617731, 100000, by decide⟩⟩
  | 2, 0 => ⟨⟨44354291, 11250000, by decide⟩, ⟨41775961, 11250000, by decide⟩⟩
  | 2, 1 => ⟨⟨-11859349, 2250000, by decide⟩, ⟨-8123881, 11250000, by decide⟩⟩
  | 2, 2 => ⟨⟨5582623, 1125000, by decide⟩, ⟨-1798589, 112500, by decide⟩⟩
  | 2, 3 => ⟨⟨284323, 31250, by decide⟩, ⟨-6609977, 468750, by decide⟩⟩
  | 2, 4 => ⟨⟨-10410827, 750000, by decide⟩, ⟨263722927, 11250000, by decide⟩⟩
  | 3, 0 => ⟨⟨59182379, 11250000, by decide⟩, ⟨29572129, 11250000, by decide⟩⟩
  | 3, 1 => ⟨⟨-5343467, 1125000, by decide⟩, ⟨33982477, 22500000, by decide⟩⟩
  | 3, 2 => ⟨⟨-279233, 1125000, by decide⟩, ⟨-14639593, 900000, by decide⟩⟩
  | 3, 3 => ⟨⟨822961, 100000, by decide⟩, ⟨-18014641, 937500, by decide⟩⟩
  | 3, 4 => ⟨⟨-1770419, 187500, by decide⟩, ⟨789241241, 22500000, by decide⟩⟩
  | 4, 0 => ⟨⟨-7368043, 625000, by decide⟩, ⟨-869813, 156250, by decide⟩⟩
  | 4, 1 => ⟨⟨11205921, 1250000, by decide⟩, ⟨154361, 500000, by decide⟩⟩
  | 4, 2 => ⟨⟨-284989, 25000, by decide⟩, ⟨6242461, 250000, by decide⟩⟩
  | 4, 3 => ⟨⟨-6359383, 312500, by decide⟩, ⟨7244047, 250000, by decide⟩⟩
  | 4, 4 => ⟨⟨62508461, 2500000, by decide⟩, ⟨-3389451, 50000, by decide⟩⟩
  | _, _ => 0


def LP_even_t4 : CQMat 5 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨⟨1488, 104677, by decide⟩, ⟨596, 104677, by decide⟩⟩
  | 1, 1 => Cx.ofReal (QRat.ofInt (1))
  | 2, 0 => ⟨⟨1996, 104677, by decide⟩, ⟨-6239, 104677, by decide⟩⟩
  | 2, 1 => ⟨⟨106995551, 11069849669, by decide⟩, ⟨434833806, 11069849669, by decide⟩⟩
  | 2, 2 => Cx.ofReal (QRat.ofInt (1))
  | 3, 0 => ⟨⟨-96, 104677, by decide⟩, ⟨-7758, 104677, by decide⟩⟩
  | 3, 1 => ⟨⟨374590457, 11069849669, by decide⟩, ⟨574858302, 11069849669, by decide⟩⟩
  | 3, 2 => ⟨⟨-187090129039319, 1049942319225100, by decide⟩, ⟨1387344976142, 37497939972325, by decide⟩⟩
  | 3, 3 => Cx.ofReal (QRat.ofInt (1))
  | 4, 0 => ⟨⟨-1906, 104677, by decide⟩, ⟨12038, 104677, by decide⟩⟩
  | 4, 1 => ⟨⟨-495378327, 11069849669, by decide⟩, ⟨-1063096918, 11069849669, by decide⟩⟩
  | 4, 2 => ⟨⟨28918808042029, 74995879944650, by decide⟩, ⟨-14588251575769, 524971159612550, by decide⟩⟩
  | 4, 3 => ⟨⟨45668873134535509558, 90357244449994098527, by decide⟩, ⟨9685403776378830286, 90357244449994098527, by decide⟩⟩
  | 4, 4 => Cx.ofReal (QRat.ofInt (1))
  | _, _ => 0


def dP_even_t4 : Fin 5 → QRat := fun k =>
  match k.val with
  | 0 => ⟨104677, 1000, by decide⟩
  | 1 => ⟨11069849669, 104677000, by decide⟩
  | 2 => ⟨10499423192251, 110698496690, by decide⟩
  | 3 => ⟨90357244449994098527, 1049942319225100000, by decide⟩
  | 4 => ⟨436043359061184526039719, 45178622224997049263500, by decide⟩
  | _ => 0


def LQ_even_t4 : CQMat 5 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨⟨1243226880, 1714664992841, by decide⟩, ⟨-814116924, 1714664992841, by decide⟩⟩
  | 1, 1 => Cx.ofReal (QRat.ofInt (1))
  | 2, 0 => ⟨⟨-304536324, 1714664992841, by decide⟩, ⟨-1338955515, 1714664992841, by decide⟩⟩
  | 2, 1 => ⟨⟨-87843076873913421, 290345727758997211033, by decide⟩, ⟨341195441489233206, 290345727758997211033, by decide⟩⟩
  | 2, 2 => Cx.ofReal (QRat.ofInt (1))
  | 3, 0 => ⟨⟨-833220696, 1714664992841, by decide⟩, ⟨1458622890, 1714664992841, by decide⟩⟩
  | 3, 1 => ⟨⟨-47858448136032207, 290345727758997211033, by decide⟩, ⟨112759390120387878, 290345727758997211033, by decide⟩⟩
  | 3, 2 => ⟨⟨-662303245244327605766735, 607441193865632602362914708, by decide⟩, ⟨78503162121155289284656, 151860298466408150590728677, by decide⟩⟩
  | 3, 3 => Cx.ofReal (QRat.ofInt (1))
  | 4, 0 => ⟨⟨1361531430, 1714664992841, by decide⟩, ⟨-785642706, 1714664992841, by decide⟩⟩
  | 4, 1 => ⟨⟨-3005515084801155, 290345727758997211033, by decide⟩, ⟨-448576366715887086, 290345727758997211033, by decide⟩⟩
  | 4, 2 => ⟨⟨468593181291381290490991, 303720596932816301181457354, by decide⟩, ⟨737524951356206800733531, 303720596932816301181457354, by decide⟩⟩
  | 4, 3 => ⟨⟨-6668213872213730821000958321630, 2123397312175328122830894731487101, by decide⟩, ⟨-7754903242552580128523303651842, 6370191936525984368492684194461303, by decide⟩⟩
  | 4, 4 => Cx.ofReal (QRat.ofInt (1))
  | _, _ => 0


def dQ_even_t4 : Fin 5 → QRat := fun k =>
  match k.val with
  | 0 => ⟨1714664992841, 3645000000000, by decide⟩
  | 1 => ⟨290345727758997211033, 617279397422760000000, by decide⟩
  | 2 => ⟨80396628599863138548032829, 170791604564116006490000000, by decide⟩
  | 3 => ⟨57331727428733859316434157750151727, 121488238773126520472582941600000000, by decide⟩
  | 4 => ⟨19993318453579590989591758431666594047661, 42467946243506562456617894629742020000000, by decide⟩
  | _ => 0


def v0_even_t4 : CQVec 5 := fun k =>
  match k.val with
  | 0 => Cx.ofReal (⟨3, 4, by decide⟩)
  | 1 => ⟨⟨-1, 20, by decide⟩, ⟨1, 20, by decide⟩⟩
  | 2 => ⟨⟨-1, 10, by decide⟩, ⟨9, 20, by decide⟩⟩
  | 3 => ⟨0, ⟨7, 20, by decide⟩⟩
  | 4 => ⟨⟨1, 20, by decide⟩, ⟨-1, 4, by decide⟩⟩
  | _ => 0


def r0_even_t4 : QRat := ⟨201, 200, by decide⟩


def CP_even_t4 : QRat := QRat.ofInt (106)


theorem hdP_even_t4 : ∀ k : Fin 5, 0 ≤ dP_even_t4 k := by decide


theorem hdQ_even_t4 : ∀ k : Fin 5, 0 ≤ dQ_even_t4 k := by decide


theorem hv0_even_t4 : rawQuadFormRe P_even_t4 v0_even_t4 < 0 := by decide


theorem AP_even_t4_eq : ∀ i j : Fin 5,
    rawEqv (rawCQMatMul (cqmatConjT A_even_t4) P_even_t4 i j) (AP_even_t4 i j) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert


theorem hP_lb_even_t4 : ∀ i j : Fin 5,
    rawEqv (rawCQMatSub P_even_t4 (fun a b => if a == b then Cx.ofReal (rawNeg CP_even_t4) else 0) i j)
           (rawCxFinSum 5 (fun k => rawCxMul (rawCxMul (LP_even_t4 i k) (Cx.ofReal (dP_even_t4 k))) (LP_even_t4 j k).conj)) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert


theorem hStein_even_t4 : ∀ i j : Fin 5,
    rawEqv (rawCQMatSub (fun a b => rawCxMul (Cx.ofReal (rawMul r0_even_t4 r0_even_t4)) (P_even_t4 a b))
                        (rawCQMatMul AP_even_t4 A_even_t4) i j)
           (rawCxFinSum 5 (fun k => rawCxMul (rawCxMul (LQ_even_t4 i k) (Cx.ofReal (dQ_even_t4 k))) (LQ_even_t4 j k).conj)) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert


theorem even_t4_stein_instability :
    (0 < -quadFormRe (liftMat P_even_t4) (liftVec v0_even_t4)) ∧
    (∀ m : Nat,
      (-quadFormRe (liftMat P_even_t4) (liftVec v0_even_t4)) *
        powK (RatQ.mk r0_even_t4 * RatQ.mk r0_even_t4) m ≤
      RatQ.mk CP_even_t4 * cvecNormSq (cmatPowVec (liftMat A_even_t4) m (liftVec v0_even_t4))) := by
  exact stein_instability_bound (liftMat A_even_t4) (liftMat P_even_t4)
    (RatQ.mk r0_even_t4) (RatQ.mk CP_even_t4) (liftVec v0_even_t4)
    (liftMat LP_even_t4) (liftMat LQ_even_t4)
    (fun k => RatQ.mk (dP_even_t4 k)) (fun k => RatQ.mk (dQ_even_t4 k))
    (fun k => by change RatQ.mk 0 ≤ RatQ.mk (dP_even_t4 k); rw [RatQ.mk_le]; exact hdP_even_t4 k)
    (fun k => by change RatQ.mk 0 ≤ RatQ.mk (dQ_even_t4 k); rw [RatQ.mk_le]; exact hdQ_even_t4 k)
    (fun i j => by
      have h := liftCx_eq_of_rawEqv (hP_lb_even_t4 i j)
      rw [liftCx_rawCxFinSum] at h
      change liftCx (rawCxSub (P_even_t4 i j) (if i == j then Cx.ofReal (rawNeg CP_even_t4) else 0)) = _ at h
      rw [liftCx_rawCxSub] at h
      have hneg : Cx.ofReal (-RatQ.mk CP_even_t4) = liftCx (Cx.ofReal (rawNeg CP_even_t4)) := by
        unfold liftCx; rw [← ratQ_mk_rawNeg]; rfl
      change liftMat P_even_t4 i j - (if i == j then Cx.ofReal (-RatQ.mk CP_even_t4) else 0) = _
      by_cases hij : (i == j) = true
      · simp only [hij, ↓reduceIte, hneg] at h ⊢
        simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h
      · simp only [hij, Bool.false_eq_true, ↓reduceIte, liftCx_zero] at h ⊢
        simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h)
    (fun i j => by
      have h := liftCx_eq_of_rawEqv (hStein_even_t4 i j)
      rw [liftCx_rawCxFinSum] at h
      have hAP : liftMat AP_even_t4 =
                 cmatMul (cmatConjT (liftMat A_even_t4)) (liftMat P_even_t4) := by
        funext a b
        have hap := liftCx_eq_of_rawEqv (AP_even_t4_eq a b)
        unfold rawCQMatMul at hap
        rw [liftCx_rawCxFinSum] at hap
        simp only [liftCx_rawCxMul] at hap
        exact hap.symm
      have hAP_A : liftCx (rawCQMatMul AP_even_t4 A_even_t4 i j) =
                   cmatMul (cmatMul (cmatConjT (liftMat A_even_t4)) (liftMat P_even_t4)) (liftMat A_even_t4) i j := by
        change liftCx (rawCxFinSum 5 (fun k => rawCxMul (AP_even_t4 i k) (A_even_t4 k j))) = _
        rw [liftCx_rawCxFinSum]
        unfold cmatMul
        apply finSum_congr; intro k
        rw [liftCx_rawCxMul]
        have h1 : liftCx (AP_even_t4 i k) = cmatMul (cmatConjT (liftMat A_even_t4)) (liftMat P_even_t4) i k :=
          congrFun (congrFun hAP i) k
        rw [h1]; rfl
      change liftCx (rawCxSub (rawCxMul (Cx.ofReal (rawMul r0_even_t4 r0_even_t4)) (P_even_t4 i j))
                              (rawCQMatMul AP_even_t4 A_even_t4 i j)) = _ at h
      rw [liftCx_rawCxSub, liftCx_rawCxMul, liftCx_ofReal, ratQ_mk_rawMul, hAP_A] at h
      change (Cx.ofReal (RatQ.mk r0_even_t4 * RatQ.mk r0_even_t4) * liftMat P_even_t4 i j) -
             (cmatMul (cmatMul (cmatConjT (liftMat A_even_t4)) (liftMat P_even_t4)) (liftMat A_even_t4) i j) = _
      simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h)
    (by
      rw [← liftVec_rawQuadFormRe]
      change RatQ.mk (rawQuadFormRe P_even_t4 v0_even_t4) < RatQ.mk 0
      rw [RatQ.mk_lt]; exact hv0_even_t4)


theorem thm3_and_thm4_instability_radii_gt_one :
    (1 < RatQ.mk r0_odd_t3) ∧ (1 < RatQ.mk r0_even_t4) := by
  constructor
  · change RatQ.mk 1 < RatQ.mk r0_odd_t3
    rw [RatQ.mk_lt]; decide
  · change RatQ.mk 1 < RatQ.mk r0_even_t4
    rw [RatQ.mk_lt]; decide


end PTRTStability