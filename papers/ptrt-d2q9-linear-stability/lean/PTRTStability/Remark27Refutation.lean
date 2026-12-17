/-
  PTRTStability/Remark27Refutation.lean
  Theorem 2: Exact rational Stein Lyapunov counterexample to Remark 2.7 Eq. (61)
  at (k_x, k_y) = (π/2, π/2), (ω1, ω2) = (3/2, 19/10), u = (0, 0):
  TRT satisfies ||L_TRT^m v||^2 ≤ (21/25)^{2m} * 2 * ||v||_P^2 (ρ(L_TRT) < 0.84),
  whereas P-TRT satisfies ||L_P-TRT^m v_0||^2 ≥ c_0 * (17/20)^{2m} (ρ(L_P-TRT) > 0.85 > 0.84).
-/


import PTRTStability.Algebra
import PTRTStability.D2Q9Basis
import PTRTStability.QRatField
import PTRTStability.SteinLyapunov
import PTRTStability.RestState


namespace PTRTStability


def C_trt_rest_q (w1 w2 : QRat) : CQMat 9 :=
  fun i j =>
    if i == j then
      match i.val with
      | 0 => 1 | 1 => 1 | 2 => 1
      | 3 => Cx.ofReal (1 - w1) | 4 => Cx.ofReal (1 - w1) | 5 => Cx.ofReal (1 - w1)
      | 6 => Cx.ofReal (1 - w2) | 7 => Cx.ofReal (1 - w2)
      | _ => Cx.ofReal (1 - w1)
    else 0


def A_trt_pi2 : CQMat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (⟨4, 9, by decide⟩)
  | 0, 1 => ⟨0, ⟨2, 3, by decide⟩⟩
  | 0, 2 => ⟨0, ⟨2, 3, by decide⟩⟩
  | 0, 3 => Cx.ofReal (⟨-2, 3, by decide⟩)
  | 0, 4 => Cx.ofReal (⟨-2, 3, by decide⟩)
  | 0, 5 => Cx.ofReal (QRat.ofInt (-1))
  | 0, 6 => ⟨0, QRat.ofInt (-1)⟩
  | 0, 7 => ⟨0, QRat.ofInt (-1)⟩
  | 0, 8 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨0, ⟨2, 9, by decide⟩⟩
  | 1, 2 => Cx.ofReal (⟨-1, 3, by decide⟩)
  | 1, 3 => ⟨0, ⟨2, 3, by decide⟩⟩
  | 1, 4 => ⟨0, ⟨-1, 3, by decide⟩⟩
  | 1, 7 => Cx.ofReal (QRat.ofInt (-1))
  | 1, 8 => ⟨0, QRat.ofInt (-1)⟩
  | 2, 0 => ⟨0, ⟨2, 9, by decide⟩⟩
  | 2, 1 => Cx.ofReal (⟨-1, 3, by decide⟩)
  | 2, 3 => ⟨0, ⟨-1, 3, by decide⟩⟩
  | 2, 4 => ⟨0, ⟨2, 3, by decide⟩⟩
  | 2, 6 => Cx.ofReal (QRat.ofInt (-1))
  | 2, 8 => ⟨0, QRat.ofInt (-1)⟩
  | 3, 0 => Cx.ofReal (⟨2, 27, by decide⟩)
  | 3, 1 => ⟨0, ⟨-2, 9, by decide⟩⟩
  | 3, 2 => ⟨0, ⟨1, 9, by decide⟩⟩
  | 3, 3 => Cx.ofReal (⟨-1, 9, by decide⟩)
  | 3, 4 => Cx.ofReal (⟨-1, 9, by decide⟩)
  | 3, 5 => Cx.ofReal (⟨1, 3, by decide⟩)
  | 3, 6 => ⟨0, ⟨1, 3, by decide⟩⟩
  | 3, 7 => ⟨0, ⟨-1, 6, by decide⟩⟩
  | 3, 8 => Cx.ofReal (⟨1, 6, by decide⟩)
  | 4, 0 => Cx.ofReal (⟨2, 27, by decide⟩)
  | 4, 1 => ⟨0, ⟨1, 9, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨-2, 9, by decide⟩⟩
  | 4, 3 => Cx.ofReal (⟨-1, 9, by decide⟩)
  | 4, 4 => Cx.ofReal (⟨-1, 9, by decide⟩)
  | 4, 5 => Cx.ofReal (⟨1, 3, by decide⟩)
  | 4, 6 => ⟨0, ⟨-1, 6, by decide⟩⟩
  | 4, 7 => ⟨0, ⟨1, 3, by decide⟩⟩
  | 4, 8 => Cx.ofReal (⟨1, 6, by decide⟩)
  | 5, 0 => Cx.ofReal (⟨1, 18, by decide⟩)
  | 5, 3 => Cx.ofReal (⟨1, 6, by decide⟩)
  | 5, 4 => Cx.ofReal (⟨1, 6, by decide⟩)
  | 5, 8 => Cx.ofReal (⟨1, 2, by decide⟩)
  | 6, 0 => ⟨0, ⟨1, 15, by decide⟩⟩
  | 6, 2 => Cx.ofReal (⟨1, 5, by decide⟩)
  | 6, 3 => ⟨0, ⟨1, 5, by decide⟩⟩
  | 6, 4 => ⟨0, ⟨-1, 10, by decide⟩⟩
  | 6, 7 => Cx.ofReal (⟨3, 5, by decide⟩)
  | 6, 8 => ⟨0, ⟨-3, 10, by decide⟩⟩
  | 7, 0 => ⟨0, ⟨1, 15, by decide⟩⟩
  | 7, 1 => Cx.ofReal (⟨1, 5, by decide⟩)
  | 7, 3 => ⟨0, ⟨-1, 10, by decide⟩⟩
  | 7, 4 => ⟨0, ⟨1, 5, by decide⟩⟩
  | 7, 6 => Cx.ofReal (⟨3, 5, by decide⟩)
  | 7, 8 => ⟨0, ⟨-3, 10, by decide⟩⟩
  | 8, 0 => Cx.ofReal (⟨-2, 81, by decide⟩)
  | 8, 1 => ⟨0, ⟨2, 27, by decide⟩⟩
  | 8, 2 => ⟨0, ⟨2, 27, by decide⟩⟩
  | 8, 3 => Cx.ofReal (⟨1, 27, by decide⟩)
  | 8, 4 => Cx.ofReal (⟨1, 27, by decide⟩)
  | 8, 5 => Cx.ofReal (⟨2, 9, by decide⟩)
  | 8, 6 => ⟨0, ⟨-1, 9, by decide⟩⟩
  | 8, 7 => ⟨0, ⟨-1, 9, by decide⟩⟩
  | 8, 8 => Cx.ofReal (⟨-1, 18, by decide⟩)
  | _, _ => 0


def P_trt_pi2 : CQMat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (⟨529, 25, by decide⟩)
  | 0, 1 => ⟨0, ⟨353, 100, by decide⟩⟩
  | 0, 2 => ⟨0, ⟨353, 100, by decide⟩⟩
  | 0, 3 => Cx.ofReal (⟨101, 100, by decide⟩)
  | 0, 4 => Cx.ofReal (⟨101, 100, by decide⟩)
  | 0, 5 => Cx.ofReal (⟨-367, 100, by decide⟩)
  | 0, 6 => ⟨0, ⟨3927, 100, by decide⟩⟩
  | 0, 7 => ⟨0, ⟨3927, 100, by decide⟩⟩
  | 0, 8 => Cx.ofReal (⟨-1711, 100, by decide⟩)
  | 1, 0 => ⟨0, ⟨-353, 100, by decide⟩⟩
  | 1, 1 => Cx.ofReal (⟨557, 20, by decide⟩)
  | 1, 2 => Cx.ofReal (⟨651, 25, by decide⟩)
  | 1, 3 => ⟨0, ⟨547, 20, by decide⟩⟩
  | 1, 4 => ⟨0, ⟨2681, 100, by decide⟩⟩
  | 1, 5 => ⟨0, ⟨1513, 50, by decide⟩⟩
  | 1, 6 => Cx.ofReal (⟨156, 25, by decide⟩)
  | 1, 7 => Cx.ofReal (⟨281, 50, by decide⟩)
  | 1, 8 => ⟨0, ⟨-7191, 100, by decide⟩⟩
  | 2, 0 => ⟨0, ⟨-353, 100, by decide⟩⟩
  | 2, 1 => Cx.ofReal (⟨651, 25, by decide⟩)
  | 2, 2 => Cx.ofReal (⟨557, 20, by decide⟩)
  | 2, 3 => ⟨0, ⟨2681, 100, by decide⟩⟩
  | 2, 4 => ⟨0, ⟨547, 20, by decide⟩⟩
  | 2, 5 => ⟨0, ⟨1513, 50, by decide⟩⟩
  | 2, 6 => Cx.ofReal (⟨281, 50, by decide⟩)
  | 2, 7 => Cx.ofReal (⟨156, 25, by decide⟩)
  | 2, 8 => ⟨0, ⟨-7191, 100, by decide⟩⟩
  | 3, 0 => Cx.ofReal (⟨101, 100, by decide⟩)
  | 3, 1 => ⟨0, ⟨-547, 20, by decide⟩⟩
  | 3, 2 => ⟨0, ⟨-2681, 100, by decide⟩⟩
  | 3, 3 => Cx.ofReal (⟨163, 5, by decide⟩)
  | 3, 4 => Cx.ofReal (⟨1411, 50, by decide⟩)
  | 3, 5 => Cx.ofReal (⟨3373, 100, by decide⟩)
  | 3, 6 => ⟨0, ⟨369, 50, by decide⟩⟩
  | 3, 7 => ⟨0, ⟨767, 100, by decide⟩⟩
  | 3, 8 => Cx.ofReal (⟨-1583, 20, by decide⟩)
  | 4, 0 => Cx.ofReal (⟨101, 100, by decide⟩)
  | 4, 1 => ⟨0, ⟨-2681, 100, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨-547, 20, by decide⟩⟩
  | 4, 3 => Cx.ofReal (⟨1411, 50, by decide⟩)
  | 4, 4 => Cx.ofReal (⟨163, 5, by decide⟩)
  | 4, 5 => Cx.ofReal (⟨3373, 100, by decide⟩)
  | 4, 6 => ⟨0, ⟨767, 100, by decide⟩⟩
  | 4, 7 => ⟨0, ⟨369, 50, by decide⟩⟩
  | 4, 8 => Cx.ofReal (⟨-1583, 20, by decide⟩)
  | 5, 0 => Cx.ofReal (⟨-367, 100, by decide⟩)
  | 5, 1 => ⟨0, ⟨-1513, 50, by decide⟩⟩
  | 5, 2 => ⟨0, ⟨-1513, 50, by decide⟩⟩
  | 5, 3 => Cx.ofReal (⟨3373, 100, by decide⟩)
  | 5, 4 => Cx.ofReal (⟨3373, 100, by decide⟩)
  | 5, 5 => Cx.ofReal (⟨4189, 100, by decide⟩)
  | 5, 6 => ⟨0, ⟨111, 20, by decide⟩⟩
  | 5, 7 => ⟨0, ⟨111, 20, by decide⟩⟩
  | 5, 8 => Cx.ofReal (⟨-793, 10, by decide⟩)
  | 6, 0 => ⟨0, ⟨-3927, 100, by decide⟩⟩
  | 6, 1 => Cx.ofReal (⟨156, 25, by decide⟩)
  | 6, 2 => Cx.ofReal (⟨281, 50, by decide⟩)
  | 6, 3 => ⟨0, ⟨-369, 50, by decide⟩⟩
  | 6, 4 => ⟨0, ⟨-767, 100, by decide⟩⟩
  | 6, 5 => ⟨0, ⟨-111, 20, by decide⟩⟩
  | 6, 6 => Cx.ofReal (⟨10133, 100, by decide⟩)
  | 6, 7 => Cx.ofReal (⟨9511, 100, by decide⟩)
  | 6, 8 => ⟨0, ⟨1427, 50, by decide⟩⟩
  | 7, 0 => ⟨0, ⟨-3927, 100, by decide⟩⟩
  | 7, 1 => Cx.ofReal (⟨281, 50, by decide⟩)
  | 7, 2 => Cx.ofReal (⟨156, 25, by decide⟩)
  | 7, 3 => ⟨0, ⟨-767, 100, by decide⟩⟩
  | 7, 4 => ⟨0, ⟨-369, 50, by decide⟩⟩
  | 7, 5 => ⟨0, ⟨-111, 20, by decide⟩⟩
  | 7, 6 => Cx.ofReal (⟨9511, 100, by decide⟩)
  | 7, 7 => Cx.ofReal (⟨10133, 100, by decide⟩)
  | 7, 8 => ⟨0, ⟨1427, 50, by decide⟩⟩
  | 8, 0 => Cx.ofReal (⟨-1711, 100, by decide⟩)
  | 8, 1 => ⟨0, ⟨7191, 100, by decide⟩⟩
  | 8, 2 => ⟨0, ⟨7191, 100, by decide⟩⟩
  | 8, 3 => Cx.ofReal (⟨-1583, 20, by decide⟩)
  | 8, 4 => Cx.ofReal (⟨-1583, 20, by decide⟩)
  | 8, 5 => Cx.ofReal (⟨-793, 10, by decide⟩)
  | 8, 6 => ⟨0, ⟨-1427, 50, by decide⟩⟩
  | 8, 7 => ⟨0, ⟨-1427, 50, by decide⟩⟩
  | 8, 8 => Cx.ofReal (⟨11887, 50, by decide⟩)
  | _, _ => 0


def AP_trt_pi2 : CQMat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (⟨240389, 81000, by decide⟩)
  | 0, 1 => ⟨0, ⟨-251989, 13500, by decide⟩⟩
  | 0, 2 => ⟨0, ⟨-251989, 13500, by decide⟩⟩
  | 0, 3 => Cx.ofReal (⟨64199, 3240, by decide⟩)
  | 0, 4 => Cx.ofReal (⟨64199, 3240, by decide⟩)
  | 0, 5 => Cx.ofReal (⟨329833, 16200, by decide⟩)
  | 0, 6 => ⟨0, ⟨311819, 81000, by decide⟩⟩
  | 0, 7 => ⟨0, ⟨311819, 81000, by decide⟩⟩
  | 0, 8 => Cx.ofReal (⟨-2339309, 40500, by decide⟩)
  | 1, 0 => ⟨0, ⟨-261959, 13500, by decide⟩⟩
  | 1, 1 => Cx.ofReal (⟨14503, 4500, by decide⟩)
  | 1, 2 => Cx.ofReal (⟨2884, 1125, by decide⟩)
  | 1, 3 => ⟨0, ⟨-3956, 3375, by decide⟩⟩
  | 1, 4 => ⟨0, ⟨-37181, 13500, by decide⟩⟩
  | 1, 5 => ⟨0, ⟨1177, 1350, by decide⟩⟩
  | 1, 6 => Cx.ofReal (⟨272881, 6750, by decide⟩)
  | 1, 7 => Cx.ofReal (⟨558461, 13500, by decide⟩)
  | 1, 8 => ⟨0, ⟨99089, 6750, by decide⟩⟩
  | 2, 0 => ⟨0, ⟨-261959, 13500, by decide⟩⟩
  | 2, 1 => Cx.ofReal (⟨2884, 1125, by decide⟩)
  | 2, 2 => Cx.ofReal (⟨14503, 4500, by decide⟩)
  | 2, 3 => ⟨0, ⟨-37181, 13500, by decide⟩⟩
  | 2, 4 => ⟨0, ⟨-3956, 3375, by decide⟩⟩
  | 2, 5 => ⟨0, ⟨1177, 1350, by decide⟩⟩
  | 2, 6 => Cx.ofReal (⟨558461, 13500, by decide⟩)
  | 2, 7 => Cx.ofReal (⟨272881, 6750, by decide⟩)
  | 2, 8 => ⟨0, ⟨99089, 6750, by decide⟩⟩
  | 3, 0 => Cx.ofReal (⟨-139591, 6750, by decide⟩)
  | 3, 1 => ⟨0, ⟨-41797, 4500, by decide⟩⟩
  | 3, 2 => ⟨0, ⟨-6563, 900, by decide⟩⟩
  | 3, 3 => Cx.ofReal (⟨51931, 13500, by decide⟩)
  | 3, 4 => Cx.ofReal (⟨86933, 27000, by decide⟩)
  | 3, 5 => Cx.ofReal (⟨5756, 675, by decide⟩)
  | 3, 6 => ⟨0, ⟨-11077, 270, by decide⟩⟩
  | 3, 7 => ⟨0, ⟨-520289, 13500, by decide⟩⟩
  | 3, 8 => Cx.ofReal (⟨46819, 13500, by decide⟩)
  | 4, 0 => Cx.ofReal (⟨-139591, 6750, by decide⟩)
  | 4, 1 => ⟨0, ⟨-6563, 900, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨-41797, 4500, by decide⟩⟩
  | 4, 3 => Cx.ofReal (⟨86933, 27000, by decide⟩)
  | 4, 4 => Cx.ofReal (⟨51931, 13500, by decide⟩)
  | 4, 5 => Cx.ofReal (⟨5756, 675, by decide⟩)
  | 4, 6 => ⟨0, ⟨-520289, 13500, by decide⟩⟩
  | 4, 7 => ⟨0, ⟨-11077, 270, by decide⟩⟩
  | 4, 8 => Cx.ofReal (⟨46819, 13500, by decide⟩)
  | 5, 0 => Cx.ofReal (⟨-1093, 45, by decide⟩)
  | 5, 1 => ⟨0, ⟨-1681, 300, by decide⟩⟩
  | 5, 2 => ⟨0, ⟨-1681, 300, by decide⟩⟩
  | 5, 3 => Cx.ofReal (⟨1507, 900, by decide⟩)
  | 5, 4 => Cx.ofReal (⟨1507, 900, by decide⟩)
  | 5, 5 => Cx.ofReal (⟨7681, 900, by decide⟩)
  | 5, 6 => ⟨0, ⟨-9134, 225, by decide⟩⟩
  | 5, 7 => ⟨0, ⟨-9134, 225, by decide⟩⟩
  | 5, 8 => Cx.ofReal (⟨15457, 900, by decide⟩)
  | 6, 0 => ⟨0, ⟨-8473, 9000, by decide⟩⟩
  | 6, 1 => Cx.ofReal (⟨-116509, 3000, by decide⟩)
  | 6, 2 => Cx.ofReal (⟨-120013, 3000, by decide⟩)
  | 6, 3 => ⟨0, ⟨-204119, 4500, by decide⟩⟩
  | 6, 4 => ⟨0, ⟨-195911, 4500, by decide⟩⟩
  | 6, 5 => ⟨0, ⟨-93047, 1800, by decide⟩⟩
  | 6, 6 => Cx.ofReal (⟨148759, 9000, by decide⟩)
  | 6, 7 => Cx.ofReal (⟨22259, 1125, by decide⟩)
  | 6, 8 => ⟨0, ⟨1003781, 9000, by decide⟩⟩
  | 7, 0 => ⟨0, ⟨-8473, 9000, by decide⟩⟩
  | 7, 1 => Cx.ofReal (⟨-120013, 3000, by decide⟩)
  | 7, 2 => Cx.ofReal (⟨-116509, 3000, by decide⟩)
  | 7, 3 => ⟨0, ⟨-195911, 4500, by decide⟩⟩
  | 7, 4 => ⟨0, ⟨-204119, 4500, by decide⟩⟩
  | 7, 5 => ⟨0, ⟨-93047, 1800, by decide⟩⟩
  | 7, 6 => Cx.ofReal (⟨22259, 1125, by decide⟩)
  | 7, 7 => Cx.ofReal (⟨148759, 9000, by decide⟩)
  | 7, 8 => ⟨0, ⟨1003781, 9000, by decide⟩⟩
  | 8, 0 => Cx.ofReal (⟨115277, 2250, by decide⟩)
  | 8, 1 => ⟨0, ⟨98479, 3000, by decide⟩⟩
  | 8, 2 => ⟨0, ⟨98479, 3000, by decide⟩⟩
  | 8, 3 => Cx.ofReal (⟨-1241, 72, by decide⟩)
  | 8, 4 => Cx.ofReal (⟨-1241, 72, by decide⟩)
  | 8, 5 => Cx.ofReal (⟨-43679, 1800, by decide⟩)
  | 8, 6 => ⟨0, ⟨526189, 4500, by decide⟩⟩
  | 8, 7 => ⟨0, ⟨526189, 4500, by decide⟩⟩
  | 8, 8 => Cx.ofReal (⟨34138, 1125, by decide⟩)
  | _, _ => 0


def LP_trt_pi2 : CQMat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨0, ⟨-353, 2066, by decide⟩⟩
  | 1, 1 => Cx.ofReal (QRat.ofInt (1))
  | 2, 0 => ⟨0, ⟨-353, 2066, by decide⟩⟩
  | 2, 1 => Cx.ofReal (⟨5255255, 5525901, by decide⟩)
  | 2, 2 => Cx.ofReal (QRat.ofInt (1))
  | 3, 0 => Cx.ofReal (⟨101, 2066, by decide⟩)
  | 3, 1 => ⟨0, ⟨-5686163, 5525901, by decide⟩⟩
  | 3, 2 => ⟨0, ⟨-446488699, 1412331436, by decide⟩⟩
  | 3, 3 => Cx.ofReal (QRat.ofInt (1))
  | 4, 0 => Cx.ofReal (⟨101, 2066, by decide⟩)
  | 4, 1 => ⟨0, ⟨-5574599, 5525901, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨-1028671123, 1412331436, by decide⟩⟩
  | 4, 3 => Cx.ofReal (⟨-25844892233, 490701854039, by decide⟩)
  | 4, 4 => Cx.ofReal (QRat.ofInt (1))
  | 5, 0 => Cx.ofReal (⟨-367, 2066, by decide⟩)
  | 5, 1 => ⟨0, ⟨-6122165, 5525901, by decide⟩⟩
  | 5, 2 => ⟨0, ⟨-6122165, 10781156, by decide⟩⟩
  | 5, 3 => Cx.ofReal (⟨417801221955, 490701854039, by decide⟩)
  | 5, 4 => Cx.ofReal (⟨354369145, 394280714, by decide⟩)
  | 5, 5 => Cx.ofReal (QRat.ofInt (1))
  | 6, 0 => ⟨0, ⟨-3927, 2066, by decide⟩⟩
  | 6, 1 => Cx.ofReal (⟨-10783, 613989, by decide⟩)
  | 6, 2 => Cx.ofReal (⟨-355319019, 1412331436, by decide⟩)
  | 6, 3 => ⟨0, ⟨-674188186339, 490701854039, by decide⟩⟩
  | 6, 4 => ⟨0, ⟨-248267258931647, 170016998122512, by decide⟩⟩
  | 6, 5 => ⟨0, ⟨-119411898691, 69625946690, by decide⟩⟩
  | 6, 6 => Cx.ofReal (QRat.ofInt (1))
  | 7, 0 => ⟨0, ⟨-3927, 2066, by decide⟩⟩
  | 7, 1 => Cx.ofReal (⟨-225139, 5525901, by decide⟩)
  | 7, 2 => Cx.ofReal (⟨313112653, 1412331436, by decide⟩)
  | 7, 3 => ⟨0, ⟨-679050487695, 490701854039, by decide⟩⟩
  | 7, 4 => ⟨0, ⟨-246666873513521, 170016998122512, by decide⟩⟩
  | 7, 5 => ⟨0, ⟨-119411898691, 69625946690, by decide⟩⟩
  | 7, 6 => Cx.ofReal (⟨4352003025000403783, 20643349743291626833, by decide⟩)
  | 7, 7 => Cx.ofReal (QRat.ofInt (1))
  | 8, 0 => Cx.ofReal (⟨-1711, 2066, by decide⟩)
  | 8, 1 => ⟨0, ⟨15460589, 5525901, by decide⟩⟩
  | 8, 2 => ⟨0, ⟨15460589, 10781156, by decide⟩⟩
  | 8, 3 => Cx.ofReal (⟨-21339944671, 490701854039, by decide⟩)
  | 8, 4 => Cx.ofReal (⟨-162900341, 3548526426, by decide⟩)
  | 8, 5 => Cx.ofReal (⟨57599415426, 34812973345, by decide⟩)
  | 8, 6 => ⟨0, ⟨4946350815607186216, 20643349743291626833, by decide⟩⟩
  | 8, 7 => ⟨0, ⟨103238245441793, 521692953086743, by decide⟩⟩
  | 8, 8 => Cx.ofReal (QRat.ofInt (1))
  | _, _ => 0


def dP_trt_pi2 : Fin 9 → QRat := fun k =>
  match k.val with
  | 0 => ⟨1033, 50, by decide⟩
  | 1 => ⟨5525901, 206600, by decide⟩
  | 2 => ⟨353082859, 138147525, by decide⟩
  | 3 => ⟨490701854039, 141233143600, by decide⟩
  | 4 => ⟨42504249530628, 12267546350975, by decide⟩
  | 5 => ⟨6962594669, 3942807140, by decide⟩
  | 6 => ⟨20643349743291626833, 3002326522030152000, by decide⟩
  | 7 => ⟨2712616068280905459263, 412866994865832536660, by decide⟩
  | 8 => ⟨153477725095120559, 52169295308674300, by decide⟩
  | _ => 0


def LQ_trt_pi2 : CQMat 9 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨0, ⟨-930012, 551205739, by decide⟩⟩
  | 1, 1 => Cx.ofReal (QRat.ofInt (1))
  | 2, 0 => ⟨0, ⟨-930012, 551205739, by decide⟩⟩
  | 2, 1 => Cx.ofReal (⟨-1333186944595, 104671393545451, by decide⟩)
  | 2, 2 => Cx.ofReal (QRat.ofInt (1))
  | 3, 0 => Cx.ofReal (⟨783372, 78743677, by decide⟩)
  | 3, 1 => ⟨0, ⟨3740584177449, 209342787090902, by decide⟩⟩
  | 3, 2 => ⟨0, ⟨392504465016788671, 13248922576158013856, by decide⟩⟩
  | 3, 3 => Cx.ofReal (QRat.ofInt (1))
  | 4, 0 => Cx.ofReal (⟨783372, 78743677, by decide⟩)
  | 4, 1 => ⟨0, ⟨3076605848526, 104671393545451, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨241734021586139767, 13248922576158013856, by decide⟩⟩
  | 4, 3 => Cx.ofReal (⟨-51887371455367744535803, 1680494006519578884703949, by decide⟩)
  | 4, 4 => Cx.ofReal (QRat.ofInt (1))
  | 5, 0 => Cx.ofReal (⟨6983082, 551205739, by decide⟩)
  | 5, 1 => ⟨0, ⟨1962964221360, 104671393545451, by decide⟩⟩
  | 5, 2 => ⟨0, ⟨81790175890, 4305758608369, by decide⟩⟩
  | 5, 3 => Cx.ofReal (⟨-33697955707722501401120, 1680494006519578884703949, by decide⟩)
  | 5, 4 => Cx.ofReal (⟨-175223622345344080, 8468476736296947389, by decide⟩)
  | 5, 5 => Cx.ofReal (QRat.ofInt (1))
  | 6, 0 => ⟨0, ⟨31525317, 551205739, by decide⟩⟩
  | 6, 1 => Cx.ofReal (⟨-7672293727419, 209342787090902, by decide⟩)
  | 6, 2 => Cx.ofReal (⟨-677830898295218949, 13248922576158013856, by decide⟩)
  | 6, 3 => ⟨0, ⟨2210076844174127607951, 1680494006519578884703949, by decide⟩⟩
  | 6, 4 => ⟨0, ⟨-1850155077854999459846986851, 47322385657546852766624780221, by decide⟩⟩
  | 6, 5 => ⟨0, ⟨-4042510491752216007279, 118304785129613057881660, by decide⟩⟩
  | 6, 6 => Cx.ofReal (QRat.ofInt (1))
  | 7, 0 => ⟨0, ⟨31525317, 551205739, by decide⟩⟩
  | 7, 1 => Cx.ofReal (⟨-5305385761014, 104671393545451, by decide⟩)
  | 7, 2 => Cx.ofReal (⟨-494198905165497837, 13248922576158013856, by decide⟩)
  | 7, 3 => ⟨0, ⟨-65707584116046827599545, 1680494006519578884703949, by decide⟩⟩
  | 7, 4 => ⟨0, ⟨5109464803095638602163082, 47322385657546852766624780221, by decide⟩⟩
  | 7, 5 => ⟨0, ⟨-4042510491752216007279, 118304785129613057881660, by decide⟩⟩
  | 7, 6 => Cx.ofReal (⟨-455454802726839676280325032129665007, 2795206254927151506642464731920841793, by decide⟩)
  | 7, 7 => Cx.ofReal (QRat.ofInt (1))
  | 8, 0 => Cx.ofReal (⟨-2915667, 78743677, by decide⟩)
  | 8, 1 => ⟨0, ⟨-7252400696436, 104671393545451, by decide⟩⟩
  | 8, 2 => ⟨0, ⟨-604366724703, 8611517216738, by decide⟩⟩
  | 8, 3 => Cx.ofReal (⟨171764869923281599248864, 1680494006519578884703949, by decide⟩)
  | 8, 4 => Cx.ofReal (⟨893148028345734576, 8468476736296947389, by decide⟩)
  | 8, 5 => Cx.ofReal (⟨10603687421866186023663, 118304785129613057881660, by decide⟩)
  | 8, 6 => ⟨0, ⟨31053881453337432540387404772774311, 2795206254927151506642464731920841793, by decide⟩⟩
  | 8, 7 => ⟨0, ⟨5557181215722839569260199, 418705237835266089325947474, by decide⟩⟩
  | 8, 8 => Cx.ofReal (QRat.ofInt (1))
  | _, _ => 0


def dQ_trt_pi2 : Fin 9 → QRat := fun k =>
  match k.val with
  | 0 => ⟨551205739, 1640250000, by decide⟩
  | 1 => ⟨104671393545451, 310053228187500, by decide⟩
  | 2 => ⟨1656115322019751732, 4906471572443015625, by decide⟩
  | 3 => ⟨1680494006519578884703949, 4968345966059255196000000, by decide⟩
  | 4 => ⟨141967156972640558299874340663, 420123501629894721175987250000, by decide⟩
  | 5 => ⟨17745717769441958682249, 52927979601855921181250, by decide⟩
  | 6 => ⟨25156856294344363559782182587287576137, 82636831294597607680768491088967500000, by decide⟩
  | 7 => ⟨2588572239064792980736371145999617104217, 8735019546647348458257702287252630603125, by decide⟩
  | 8 => ⟨2218747470422737703796412323639, 8723025788234710194290572375000, by decide⟩
  | _ => 0


def r0_trt_pi2 : QRat := ⟨21, 25, by decide⟩


def cP_trt_pi2 : QRat := ⟨1, 2, by decide⟩


theorem hdP_trt_pi2 : ∀ k : Fin 9, 0 ≤ dP_trt_pi2 k := by decide


theorem hdQ_trt_pi2 : ∀ k : Fin 9, 0 ≤ dQ_trt_pi2 k := by decide


theorem AP_trt_pi2_eq : ∀ i j : Fin 9,
    rawEqv (rawCQMatMul (cqmatConjT A_trt_pi2) P_trt_pi2 i j) (AP_trt_pi2 i j) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 0, 5 => decide +revert
  | 0, 6 => decide +revert
  | 0, 7 => decide +revert
  | 0, 8 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 1, 5 => decide +revert
  | 1, 6 => decide +revert
  | 1, 7 => decide +revert
  | 1, 8 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 2, 5 => decide +revert
  | 2, 6 => decide +revert
  | 2, 7 => decide +revert
  | 2, 8 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 3, 5 => decide +revert
  | 3, 6 => decide +revert
  | 3, 7 => decide +revert
  | 3, 8 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert
  | 4, 5 => decide +revert
  | 4, 6 => decide +revert
  | 4, 7 => decide +revert
  | 4, 8 => decide +revert
  | 5, 0 => decide +revert
  | 5, 1 => decide +revert
  | 5, 2 => decide +revert
  | 5, 3 => decide +revert
  | 5, 4 => decide +revert
  | 5, 5 => decide +revert
  | 5, 6 => decide +revert
  | 5, 7 => decide +revert
  | 5, 8 => decide +revert
  | 6, 0 => decide +revert
  | 6, 1 => decide +revert
  | 6, 2 => decide +revert
  | 6, 3 => decide +revert
  | 6, 4 => decide +revert
  | 6, 5 => decide +revert
  | 6, 6 => decide +revert
  | 6, 7 => decide +revert
  | 6, 8 => decide +revert
  | 7, 0 => decide +revert
  | 7, 1 => decide +revert
  | 7, 2 => decide +revert
  | 7, 3 => decide +revert
  | 7, 4 => decide +revert
  | 7, 5 => decide +revert
  | 7, 6 => decide +revert
  | 7, 7 => decide +revert
  | 7, 8 => decide +revert
  | 8, 0 => decide +revert
  | 8, 1 => decide +revert
  | 8, 2 => decide +revert
  | 8, 3 => decide +revert
  | 8, 4 => decide +revert
  | 8, 5 => decide +revert
  | 8, 6 => decide +revert
  | 8, 7 => decide +revert
  | 8, 8 => decide +revert


theorem hP_lb_trt_pi2 : ∀ i j : Fin 9,
    rawEqv (rawCQMatSub P_trt_pi2 (fun a b => if a == b then Cx.ofReal cP_trt_pi2 else 0) i j)
           (rawCxFinSum 9 (fun k => rawCxMul (rawCxMul (LP_trt_pi2 i k) (Cx.ofReal (dP_trt_pi2 k))) (LP_trt_pi2 j k).conj)) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 0, 5 => decide +revert
  | 0, 6 => decide +revert
  | 0, 7 => decide +revert
  | 0, 8 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 1, 5 => decide +revert
  | 1, 6 => decide +revert
  | 1, 7 => decide +revert
  | 1, 8 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 2, 5 => decide +revert
  | 2, 6 => decide +revert
  | 2, 7 => decide +revert
  | 2, 8 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 3, 5 => decide +revert
  | 3, 6 => decide +revert
  | 3, 7 => decide +revert
  | 3, 8 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert
  | 4, 5 => decide +revert
  | 4, 6 => decide +revert
  | 4, 7 => decide +revert
  | 4, 8 => decide +revert
  | 5, 0 => decide +revert
  | 5, 1 => decide +revert
  | 5, 2 => decide +revert
  | 5, 3 => decide +revert
  | 5, 4 => decide +revert
  | 5, 5 => decide +revert
  | 5, 6 => decide +revert
  | 5, 7 => decide +revert
  | 5, 8 => decide +revert
  | 6, 0 => decide +revert
  | 6, 1 => decide +revert
  | 6, 2 => decide +revert
  | 6, 3 => decide +revert
  | 6, 4 => decide +revert
  | 6, 5 => decide +revert
  | 6, 6 => decide +revert
  | 6, 7 => decide +revert
  | 6, 8 => decide +revert
  | 7, 0 => decide +revert
  | 7, 1 => decide +revert
  | 7, 2 => decide +revert
  | 7, 3 => decide +revert
  | 7, 4 => decide +revert
  | 7, 5 => decide +revert
  | 7, 6 => decide +revert
  | 7, 7 => decide +revert
  | 7, 8 => decide +revert
  | 8, 0 => decide +revert
  | 8, 1 => decide +revert
  | 8, 2 => decide +revert
  | 8, 3 => decide +revert
  | 8, 4 => decide +revert
  | 8, 5 => decide +revert
  | 8, 6 => decide +revert
  | 8, 7 => decide +revert
  | 8, 8 => decide +revert


theorem hStein_trt_pi2 : ∀ i j : Fin 9,
    rawEqv (rawCQMatSub (fun a b => rawCxMul (Cx.ofReal (rawMul r0_trt_pi2 r0_trt_pi2)) (P_trt_pi2 a b))
                        (rawCQMatMul AP_trt_pi2 A_trt_pi2) i j)
           (rawCxFinSum 9 (fun k => rawCxMul (rawCxMul (LQ_trt_pi2 i k) (Cx.ofReal (dQ_trt_pi2 k))) (LQ_trt_pi2 j k).conj)) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 0, 5 => decide +revert
  | 0, 6 => decide +revert
  | 0, 7 => decide +revert
  | 0, 8 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 1, 5 => decide +revert
  | 1, 6 => decide +revert
  | 1, 7 => decide +revert
  | 1, 8 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 2, 5 => decide +revert
  | 2, 6 => decide +revert
  | 2, 7 => decide +revert
  | 2, 8 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 3, 5 => decide +revert
  | 3, 6 => decide +revert
  | 3, 7 => decide +revert
  | 3, 8 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert
  | 4, 5 => decide +revert
  | 4, 6 => decide +revert
  | 4, 7 => decide +revert
  | 4, 8 => decide +revert
  | 5, 0 => decide +revert
  | 5, 1 => decide +revert
  | 5, 2 => decide +revert
  | 5, 3 => decide +revert
  | 5, 4 => decide +revert
  | 5, 5 => decide +revert
  | 5, 6 => decide +revert
  | 5, 7 => decide +revert
  | 5, 8 => decide +revert
  | 6, 0 => decide +revert
  | 6, 1 => decide +revert
  | 6, 2 => decide +revert
  | 6, 3 => decide +revert
  | 6, 4 => decide +revert
  | 6, 5 => decide +revert
  | 6, 6 => decide +revert
  | 6, 7 => decide +revert
  | 6, 8 => decide +revert
  | 7, 0 => decide +revert
  | 7, 1 => decide +revert
  | 7, 2 => decide +revert
  | 7, 3 => decide +revert
  | 7, 4 => decide +revert
  | 7, 5 => decide +revert
  | 7, 6 => decide +revert
  | 7, 7 => decide +revert
  | 7, 8 => decide +revert
  | 8, 0 => decide +revert
  | 8, 1 => decide +revert
  | 8, 2 => decide +revert
  | 8, 3 => decide +revert
  | 8, 4 => decide +revert
  | 8, 5 => decide +revert
  | 8, 6 => decide +revert
  | 8, 7 => decide +revert
  | 8, 8 => decide +revert


theorem trt_pi2_stein_stability (v : CVec RatQ 9) (m : Nat) :
    RatQ.mk cP_trt_pi2 * cvecNormSq (cmatPowVec (liftMat A_trt_pi2) m v) ≤
    powK (RatQ.mk r0_trt_pi2 * RatQ.mk r0_trt_pi2) m * quadFormRe (liftMat P_trt_pi2) v := by
  have h1 := stein_stability_bound (liftMat A_trt_pi2) (liftMat P_trt_pi2)
    (RatQ.mk r0_trt_pi2) (RatQ.mk cP_trt_pi2) (liftMat LP_trt_pi2) (liftMat LQ_trt_pi2)
    (fun k => RatQ.mk (dP_trt_pi2 k)) (fun k => RatQ.mk (dQ_trt_pi2 k))
    (fun k => by change RatQ.mk 0 ≤ RatQ.mk (dP_trt_pi2 k); rw [RatQ.mk_le]; exact hdP_trt_pi2 k)
    (fun k => by change RatQ.mk 0 ≤ RatQ.mk (dQ_trt_pi2 k); rw [RatQ.mk_le]; exact hdQ_trt_pi2 k)
    (fun i j => by
      have h := liftCx_eq_of_rawEqv (hP_lb_trt_pi2 i j)
      rw [liftCx_rawCxFinSum] at h
      change liftCx (rawCxSub (P_trt_pi2 i j) (if i == j then Cx.ofReal cP_trt_pi2 else 0)) = _ at h
      rw [liftCx_rawCxSub] at h
      change liftMat P_trt_pi2 i j - (if i == j then Cx.ofReal (RatQ.mk cP_trt_pi2) else 0) = _
      by_cases hij : (i == j) = true
      · simp only [hij, ↓reduceIte, liftCx_ofReal] at h ⊢
        simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h
      · simp only [hij, Bool.false_eq_true, ↓reduceIte, liftCx_zero] at h ⊢
        simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h)
    (fun i j => by
      have h := liftCx_eq_of_rawEqv (hStein_trt_pi2 i j)
      rw [liftCx_rawCxFinSum] at h
      have hAP : liftMat AP_trt_pi2 =
                 cmatMul (cmatConjT (liftMat A_trt_pi2)) (liftMat P_trt_pi2) := by
        funext a b
        have hap := liftCx_eq_of_rawEqv (AP_trt_pi2_eq a b)
        unfold rawCQMatMul at hap
        rw [liftCx_rawCxFinSum] at hap
        simp only [liftCx_rawCxMul] at hap
        exact hap.symm
      have hAP_A : liftCx (rawCQMatMul AP_trt_pi2 A_trt_pi2 i j) =
                   cmatMul (cmatMul (cmatConjT (liftMat A_trt_pi2)) (liftMat P_trt_pi2)) (liftMat A_trt_pi2) i j := by
        change liftCx (rawCxFinSum 9 (fun k => rawCxMul (AP_trt_pi2 i k) (A_trt_pi2 k j))) = _
        rw [liftCx_rawCxFinSum]
        unfold cmatMul
        apply finSum_congr; intro k
        rw [liftCx_rawCxMul]
        have h1 : liftCx (AP_trt_pi2 i k) = cmatMul (cmatConjT (liftMat A_trt_pi2)) (liftMat P_trt_pi2) i k :=
          congrFun (congrFun hAP i) k
        rw [h1]; rfl
      change liftCx (rawCxSub (rawCxMul (Cx.ofReal (rawMul r0_trt_pi2 r0_trt_pi2)) (P_trt_pi2 i j))
                              (rawCQMatMul AP_trt_pi2 A_trt_pi2 i j)) = _ at h
      rw [liftCx_rawCxSub, liftCx_rawCxMul, liftCx_ofReal, ratQ_mk_rawMul, hAP_A] at h
      change (Cx.ofReal (RatQ.mk r0_trt_pi2 * RatQ.mk r0_trt_pi2) * liftMat P_trt_pi2 i j) -
             (cmatMul (cmatMul (cmatConjT (liftMat A_trt_pi2)) (liftMat P_trt_pi2)) (liftMat A_trt_pi2) i j) = _
      simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h)
  exact h1.2.2 m v


def A_ptrt_pi2 : CQMat 8 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (⟨4, 9, by decide⟩)
  | 0, 1 => ⟨0, ⟨2, 3, by decide⟩⟩
  | 0, 2 => ⟨0, ⟨2, 3, by decide⟩⟩
  | 0, 3 => Cx.ofReal (⟨-2, 3, by decide⟩)
  | 0, 4 => Cx.ofReal (⟨-2, 3, by decide⟩)
  | 0, 5 => Cx.ofReal (QRat.ofInt (-1))
  | 0, 6 => ⟨0, QRat.ofInt (-1)⟩
  | 0, 7 => ⟨0, QRat.ofInt (-1)⟩
  | 1, 0 => ⟨0, ⟨2, 9, by decide⟩⟩
  | 1, 2 => Cx.ofReal (⟨-1, 3, by decide⟩)
  | 1, 3 => ⟨0, ⟨2, 3, by decide⟩⟩
  | 1, 4 => ⟨0, ⟨-1, 3, by decide⟩⟩
  | 1, 7 => Cx.ofReal (QRat.ofInt (-1))
  | 2, 0 => ⟨0, ⟨2, 9, by decide⟩⟩
  | 2, 1 => Cx.ofReal (⟨-1, 3, by decide⟩)
  | 2, 3 => ⟨0, ⟨-1, 3, by decide⟩⟩
  | 2, 4 => ⟨0, ⟨2, 3, by decide⟩⟩
  | 2, 6 => Cx.ofReal (QRat.ofInt (-1))
  | 3, 0 => Cx.ofReal (⟨2, 27, by decide⟩)
  | 3, 1 => ⟨0, ⟨-2, 9, by decide⟩⟩
  | 3, 2 => ⟨0, ⟨1, 9, by decide⟩⟩
  | 3, 3 => Cx.ofReal (⟨-1, 9, by decide⟩)
  | 3, 4 => Cx.ofReal (⟨-1, 9, by decide⟩)
  | 3, 5 => Cx.ofReal (⟨1, 3, by decide⟩)
  | 3, 6 => ⟨0, ⟨1, 3, by decide⟩⟩
  | 3, 7 => ⟨0, ⟨-1, 6, by decide⟩⟩
  | 4, 0 => Cx.ofReal (⟨2, 27, by decide⟩)
  | 4, 1 => ⟨0, ⟨1, 9, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨-2, 9, by decide⟩⟩
  | 4, 3 => Cx.ofReal (⟨-1, 9, by decide⟩)
  | 4, 4 => Cx.ofReal (⟨-1, 9, by decide⟩)
  | 4, 5 => Cx.ofReal (⟨1, 3, by decide⟩)
  | 4, 6 => ⟨0, ⟨-1, 6, by decide⟩⟩
  | 4, 7 => ⟨0, ⟨1, 3, by decide⟩⟩
  | 5, 0 => Cx.ofReal (⟨1, 18, by decide⟩)
  | 5, 3 => Cx.ofReal (⟨1, 6, by decide⟩)
  | 5, 4 => Cx.ofReal (⟨1, 6, by decide⟩)
  | 6, 0 => ⟨0, ⟨1, 15, by decide⟩⟩
  | 6, 2 => Cx.ofReal (⟨1, 5, by decide⟩)
  | 6, 3 => ⟨0, ⟨1, 5, by decide⟩⟩
  | 6, 4 => ⟨0, ⟨-1, 10, by decide⟩⟩
  | 6, 7 => Cx.ofReal (⟨3, 5, by decide⟩)
  | 7, 0 => ⟨0, ⟨1, 15, by decide⟩⟩
  | 7, 1 => Cx.ofReal (⟨1, 5, by decide⟩)
  | 7, 3 => ⟨0, ⟨-1, 10, by decide⟩⟩
  | 7, 4 => ⟨0, ⟨1, 5, by decide⟩⟩
  | 7, 6 => Cx.ofReal (⟨3, 5, by decide⟩)
  | _, _ => 0


def P_ptrt_pi2 : CQMat 8 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (⟨-2583, 1000, by decide⟩)
  | 0, 1 => ⟨0, ⟨303, 1000, by decide⟩⟩
  | 0, 2 => ⟨0, ⟨303, 1000, by decide⟩⟩
  | 0, 3 => Cx.ofReal (⟨679, 500, by decide⟩)
  | 0, 4 => Cx.ofReal (⟨679, 500, by decide⟩)
  | 0, 5 => Cx.ofReal (⟨451, 100, by decide⟩)
  | 0, 6 => ⟨0, ⟨2941, 250, by decide⟩⟩
  | 0, 7 => ⟨0, ⟨2941, 250, by decide⟩⟩
  | 1, 0 => ⟨0, ⟨-303, 1000, by decide⟩⟩
  | 1, 1 => Cx.ofReal (⟨73, 125, by decide⟩)
  | 1, 2 => Cx.ofReal (⟨11, 100, by decide⟩)
  | 1, 3 => ⟨0, ⟨387, 1000, by decide⟩⟩
  | 1, 4 => ⟨0, ⟨61, 250, by decide⟩⟩
  | 1, 5 => ⟨0, ⟨1, 2, by decide⟩⟩
  | 1, 6 => Cx.ofReal (⟨-323, 500, by decide⟩)
  | 1, 7 => Cx.ofReal (⟨-803, 1000, by decide⟩)
  | 2, 0 => ⟨0, ⟨-303, 1000, by decide⟩⟩
  | 2, 1 => Cx.ofReal (⟨11, 100, by decide⟩)
  | 2, 2 => Cx.ofReal (⟨73, 125, by decide⟩)
  | 2, 3 => ⟨0, ⟨61, 250, by decide⟩⟩
  | 2, 4 => ⟨0, ⟨387, 1000, by decide⟩⟩
  | 2, 5 => ⟨0, ⟨1, 2, by decide⟩⟩
  | 2, 6 => Cx.ofReal (⟨-803, 1000, by decide⟩)
  | 2, 7 => Cx.ofReal (⟨-323, 500, by decide⟩)
  | 3, 0 => Cx.ofReal (⟨679, 500, by decide⟩)
  | 3, 1 => ⟨0, ⟨-387, 1000, by decide⟩⟩
  | 3, 2 => ⟨0, ⟨-61, 250, by decide⟩⟩
  | 3, 3 => Cx.ofReal (⟨359, 1000, by decide⟩)
  | 3, 4 => Cx.ofReal (⟨-96, 125, by decide⟩)
  | 3, 5 => Cx.ofReal (⟨-1737, 1000, by decide⟩)
  | 3, 6 => ⟨0, ⟨-1269, 250, by decide⟩⟩
  | 3, 7 => ⟨0, ⟨-999, 200, by decide⟩⟩
  | 4, 0 => Cx.ofReal (⟨679, 500, by decide⟩)
  | 4, 1 => ⟨0, ⟨-61, 250, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨-387, 1000, by decide⟩⟩
  | 4, 3 => Cx.ofReal (⟨-96, 125, by decide⟩)
  | 4, 4 => Cx.ofReal (⟨359, 1000, by decide⟩)
  | 4, 5 => Cx.ofReal (⟨-1737, 1000, by decide⟩)
  | 4, 6 => ⟨0, ⟨-999, 200, by decide⟩⟩
  | 4, 7 => ⟨0, ⟨-1269, 250, by decide⟩⟩
  | 5, 0 => Cx.ofReal (⟨451, 100, by decide⟩)
  | 5, 1 => ⟨0, ⟨-1, 2, by decide⟩⟩
  | 5, 2 => ⟨0, ⟨-1, 2, by decide⟩⟩
  | 5, 3 => Cx.ofReal (⟨-1737, 1000, by decide⟩)
  | 5, 4 => Cx.ofReal (⟨-1737, 1000, by decide⟩)
  | 5, 5 => Cx.ofReal (⟨-6067, 1000, by decide⟩)
  | 5, 6 => ⟨0, ⟨-17021, 1000, by decide⟩⟩
  | 5, 7 => ⟨0, ⟨-17021, 1000, by decide⟩⟩
  | 6, 0 => ⟨0, ⟨-2941, 250, by decide⟩⟩
  | 6, 1 => Cx.ofReal (⟨-323, 500, by decide⟩)
  | 6, 2 => Cx.ofReal (⟨-803, 1000, by decide⟩)
  | 6, 3 => ⟨0, ⟨1269, 250, by decide⟩⟩
  | 6, 4 => ⟨0, ⟨999, 200, by decide⟩⟩
  | 6, 5 => ⟨0, ⟨17021, 1000, by decide⟩⟩
  | 6, 6 => Cx.ofReal (⟨-43861, 1000, by decide⟩)
  | 6, 7 => Cx.ofReal (⟨-45449, 1000, by decide⟩)
  | 7, 0 => ⟨0, ⟨-2941, 250, by decide⟩⟩
  | 7, 1 => Cx.ofReal (⟨-803, 1000, by decide⟩)
  | 7, 2 => Cx.ofReal (⟨-323, 500, by decide⟩)
  | 7, 3 => ⟨0, ⟨999, 200, by decide⟩⟩
  | 7, 4 => ⟨0, ⟨1269, 250, by decide⟩⟩
  | 7, 5 => ⟨0, ⟨17021, 1000, by decide⟩⟩
  | 7, 6 => Cx.ofReal (⟨-45449, 1000, by decide⟩)
  | 7, 7 => Cx.ofReal (⟨-43861, 1000, by decide⟩)
  | _, _ => 0


def AP_ptrt_pi2 : CQMat 8 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (⟨-323927, 135000, by decide⟩)
  | 0, 1 => ⟨0, ⟨341, 135000, by decide⟩⟩
  | 0, 2 => ⟨0, ⟨341, 135000, by decide⟩⟩
  | 0, 3 => Cx.ofReal (⟨347863, 270000, by decide⟩)
  | 0, 4 => Cx.ofReal (⟨347863, 270000, by decide⟩)
  | 0, 5 => Cx.ofReal (⟨351157, 90000, by decide⟩)
  | 0, 6 => ⟨0, ⟨58877, 6000, by decide⟩⟩
  | 0, 7 => ⟨0, ⟨58877, 6000, by decide⟩⟩
  | 1, 0 => ⟨0, ⟨-17051, 45000, by decide⟩⟩
  | 1, 1 => Cx.ofReal (⟨2863, 45000, by decide⟩)
  | 1, 2 => Cx.ofReal (⟨-4979, 45000, by decide⟩)
  | 1, 3 => ⟨0, ⟨1597, 9000, by decide⟩⟩
  | 1, 4 => ⟨0, ⟨-1292, 5625, by decide⟩⟩
  | 1, 5 => ⟨0, ⟨71, 1875, by decide⟩⟩
  | 1, 6 => Cx.ofReal (⟨-6097, 15000, by decide⟩)
  | 1, 7 => Cx.ofReal (⟨-841, 5000, by decide⟩)
  | 2, 0 => ⟨0, ⟨-17051, 45000, by decide⟩⟩
  | 2, 1 => Cx.ofReal (⟨-4979, 45000, by decide⟩)
  | 2, 2 => Cx.ofReal (⟨2863, 45000, by decide⟩)
  | 2, 3 => ⟨0, ⟨-1292, 5625, by decide⟩⟩
  | 2, 4 => ⟨0, ⟨1597, 9000, by decide⟩⟩
  | 2, 5 => ⟨0, ⟨71, 1875, by decide⟩⟩
  | 2, 6 => Cx.ofReal (⟨-841, 5000, by decide⟩)
  | 2, 7 => Cx.ofReal (⟨-6097, 15000, by decide⟩)
  | 3, 0 => Cx.ofReal (⟨10063, 11250, by decide⟩)
  | 3, 1 => ⟨0, ⟨-46709, 90000, by decide⟩⟩
  | 3, 2 => ⟨0, ⟨19, 9000, by decide⟩⟩
  | 3, 3 => Cx.ofReal (⟨-10283, 22500, by decide⟩)
  | 3, 4 => Cx.ofReal (⟨-56189, 90000, by decide⟩)
  | 3, 5 => Cx.ofReal (⟨-13223, 7500, by decide⟩)
  | 3, 6 => ⟨0, ⟨-25851, 5000, by decide⟩⟩
  | 3, 7 => ⟨0, ⟨-5671, 1250, by decide⟩⟩
  | 4, 0 => Cx.ofReal (⟨10063, 11250, by decide⟩)
  | 4, 1 => ⟨0, ⟨19, 9000, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨-46709, 90000, by decide⟩⟩
  | 4, 3 => Cx.ofReal (⟨-56189, 90000, by decide⟩)
  | 4, 4 => Cx.ofReal (⟨-10283, 22500, by decide⟩)
  | 4, 5 => Cx.ofReal (⟨-13223, 7500, by decide⟩)
  | 4, 6 => ⟨0, ⟨-5671, 1250, by decide⟩⟩
  | 4, 7 => ⟨0, ⟨-25851, 5000, by decide⟩⟩
  | 5, 0 => Cx.ofReal (⟨2093, 600, by decide⟩)
  | 5, 1 => ⟨0, ⟨-77, 150, by decide⟩⟩
  | 5, 2 => ⟨0, ⟨-77, 150, by decide⟩⟩
  | 5, 3 => Cx.ofReal (⟨-4483, 3000, by decide⟩)
  | 5, 4 => Cx.ofReal (⟨-4483, 3000, by decide⟩)
  | 5, 5 => Cx.ofReal (⟨-1417, 250, by decide⟩)
  | 5, 6 => ⟨0, ⟨-15121, 1000, by decide⟩⟩
  | 5, 7 => ⟨0, ⟨-15121, 1000, by decide⟩⟩
  | 6, 0 => ⟨0, ⟨-143471, 15000, by decide⟩⟩
  | 6, 1 => Cx.ofReal (⟨-14747, 15000, by decide⟩)
  | 6, 2 => Cx.ofReal (⟨-38743, 30000, by decide⟩)
  | 6, 3 => ⟨0, ⟨1159, 300, by decide⟩⟩
  | 6, 4 => ⟨0, ⟨129973, 30000, by decide⟩⟩
  | 6, 5 => ⟨0, ⟨145121, 10000, by decide⟩⟩
  | 6, 6 => Cx.ofReal (⟨-390899, 10000, by decide⟩)
  | 6, 7 => Cx.ofReal (⟨-47817, 1250, by decide⟩)
  | 7, 0 => ⟨0, ⟨-143471, 15000, by decide⟩⟩
  | 7, 1 => Cx.ofReal (⟨-38743, 30000, by decide⟩)
  | 7, 2 => Cx.ofReal (⟨-14747, 15000, by decide⟩)
  | 7, 3 => ⟨0, ⟨129973, 30000, by decide⟩⟩
  | 7, 4 => ⟨0, ⟨1159, 300, by decide⟩⟩
  | 7, 5 => ⟨0, ⟨145121, 10000, by decide⟩⟩
  | 7, 6 => Cx.ofReal (⟨-47817, 1250, by decide⟩)
  | 7, 7 => Cx.ofReal (⟨-390899, 10000, by decide⟩)
  | _, _ => 0


def LP_ptrt_pi2 : CQMat 8 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨0, ⟨-101, 34139, by decide⟩⟩
  | 1, 1 => Cx.ofReal (QRat.ofInt (1))
  | 2, 0 => ⟨0, ⟨-101, 34139, by decide⟩⟩
  | 2, 1 => Cx.ofReal (⟨3724687, 3604501573, by decide⟩)
  | 2, 2 => Cx.ofReal (QRat.ofInt (1))
  | 3, 0 => Cx.ofReal (⟨194, 14631, by decide⟩)
  | 3, 1 => ⟨0, ⟨-13348951, 3604501573, by decide⟩⟩
  | 3, 2 => ⟨0, ⟨-178504706567, 76114811309448, by decide⟩⟩
  | 3, 3 => Cx.ofReal (QRat.ofInt (1))
  | 4, 0 => Cx.ofReal (⟨194, 14631, by decide⟩)
  | 4, 1 => ⟨0, ⟨-8467074, 3604501573, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨-281699977603, 76114811309448, by decide⟩⟩
  | 4, 3 => Cx.ofReal (⟨-59966395755035781, 8017855427158993967, by decide⟩)
  | 4, 4 => Cx.ofReal (QRat.ofInt (1))
  | 5, 0 => Cx.ofReal (⟨4510, 102417, by decide⟩)
  | 5, 1 => ⟨0, ⟨-17525010, 3604501573, by decide⟩⟩
  | 5, 2 => ⟨0, ⟨-1752501, 360822626, by decide⟩⟩
  | 5, 3 => Cx.ofReal (⟨-136999367978236996, 8017855427158993967, by decide⟩)
  | 5, 4 => Cx.ofReal (⟨-3896676943462, 226346465424767, by decide⟩)
  | 5, 5 => Cx.ofReal (QRat.ofInt (1))
  | 6, 0 => ⟨0, ⟨-11764, 102417, by decide⟩⟩
  | 6, 1 => Cx.ofReal (⟨-23241958, 3604501573, by decide⟩)
  | 6, 2 => Cx.ofReal (⟨-3017329025053, 380574056547240, by decide⟩)
  | 6, 3 => ⟨0, ⟨398572882562851935, 8017855427158993967, by decide⟩⟩
  | 6, 4 => ⟨0, ⟨124954582229405886313123, 2533636039148552140156483, by decide⟩⟩
  | 6, 5 => ⟨0, ⟨4012063036106217610, 22333026287633321303, by decide⟩⟩
  | 6, 6 => Cx.ofReal (QRat.ofInt (1))
  | 7, 0 => ⟨0, ⟨-11764, 102417, by decide⟩⟩
  | 7, 1 => Cx.ofReal (⟨-28601781, 3604501573, by decide⟩)
  | 7, 2 => Cx.ofReal (⟨-2450837502233, 380574056547240, by decide⟩)
  | 7, 3 => ⟨0, ⟨392423784504339299, 8017855427158993967, by decide⟩⟩
  | 7, 4 => ⟨0, ⟨126883267559541796708404, 2533636039148552140156483, by decide⟩⟩
  | 7, 5 => ⟨0, ⟨4012063036106217610, 22333026287633321303, by decide⟩⟩
  | 7, 6 => Cx.ofReal (⟨-63136562492827376211033690549557407, 70091343775079723837252326793275148, by decide⟩)
  | 7, 7 => Cx.ofReal (QRat.ofInt (1))
  | _, _ => 0


def dP_ptrt_pi2 : Fin 8 → QRat := fun k =>
  match k.val with
  | 0 => ⟨102417, 1000, by decide⟩
  | 1 => ⟨3604501573, 34139000, by decide⟩
  | 2 => ⟨9514351413681, 90112539325, by decide⟩
  | 3 => ⟨8017855427158993967, 76114811309448000, by decide⟩
  | 4 => ⟨2533636039148552140156483, 24053566281476981901000, by decide⟩
  | 5 => ⟨22333026287633321303, 226346465424767000, by decide⟩
  | 6 => ⟨17522835943769930959313081698318787, 312484227218952765218002387433750, by decide⟩
  | 7 => ⟨741294174294817195218082172088805582233, 70091343775079723837252326793275148000, by decide⟩
  | _ => 0


def LQ_ptrt_pi2 : CQMat 8 := fun i j =>
  match i.val, j.val with
  | 0, 0 => Cx.ofReal (QRat.ofInt (1))
  | 1, 0 => ⟨0, ⟨4137, 29764877, by decide⟩⟩
  | 1, 1 => Cx.ofReal (QRat.ofInt (1))
  | 2, 0 => ⟨0, ⟨4137, 29764877, by decide⟩⟩
  | 2, 1 => Cx.ofReal (⟨13539500533, 10837298902567, by decide⟩)
  | 2, 2 => Cx.ofReal (QRat.ofInt (1))
  | 3, 0 => Cx.ofReal (⟨-100002, 29764877, by decide⟩)
  | 3, 1 => ⟨0, ⟨-6550073241, 10837298902567, by decide⟩⟩
  | 3, 2 => ⟨0, ⟨1221879764620121, 263054705238672680, by decide⟩⟩
  | 3, 3 => Cx.ofReal (QRat.ofInt (1))
  | 4, 0 => Cx.ofReal (⟨-100002, 29764877, by decide⟩)
  | 4, 1 => ⟨0, ⟨50330606706, 10837298902567, by decide⟩⟩
  | 4, 2 => ⟨0, ⟨-160517047934819, 263054705238672680, by decide⟩⟩
  | 4, 3 => Cx.ofReal (⟨-50247044126397426803, 6460969957292547921881, by decide⟩)
  | 4, 4 => Cx.ofReal (QRat.ofInt (1))
  | 5, 0 => Cx.ofReal (⟨27630, 29764877, by decide⟩)
  | 5, 1 => ⟨0, ⟨26392935450, 10837298902567, by decide⟩⟩
  | 5, 2 => ⟨0, ⟨527858709, 217016768062, by decide⟩⟩
  | 5, 3 => Cx.ofReal (⟨-2912862688708961484, 6460969957292547921881, by decide⟩)
  | 5, 4 => Cx.ofReal (⟨-8010248235102, 17629214758378159, by decide⟩)
  | 5, 5 => Cx.ofReal (QRat.ofInt (1))
  | 6, 0 => ⟨0, ⟨-36864, 29764877, by decide⟩⟩
  | 6, 1 => Cx.ofReal (⟨-12717641310, 10837298902567, by decide⟩)
  | 6, 2 => Cx.ofReal (⟨1417026426650451, 1315273526193363400, by decide⟩)
  | 6, 3 => ⟨0, ⟨139876525611364825053, 32304849786462739609405, by decide⟩⟩
  | 6, 4 => ⟨0, ⟨-8620657007914599468442521, 1322336101969131231636218095, by decide⟩⟩
  | 6, 5 => ⟨0, ⟨35855510949089471554, 3566274760766196886955, by decide⟩⟩
  | 6, 6 => Cx.ofReal (QRat.ofInt (1))
  | 7, 0 => ⟨0, ⟨-36864, 29764877, by decide⟩⟩
  | 7, 1 => Cx.ofReal (⟨11659792953, 10837298902567, by decide⟩)
  | 7, 2 => Cx.ofReal (⟨-1545252457395849, 1315273526193363400, by decide⟩)
  | 7, 3 => ⟨0, ⟨-211678900212090701367, 32304849786462739609405, by decide⟩⟩
  | 7, 4 => ⟨0, ⟨5658530164258568984247324, 1322336101969131231636218095, by decide⟩⟩
  | 7, 5 => ⟨0, ⟨35855510949089471554, 3566274760766196886955, by decide⟩⟩
  | 7, 6 => Cx.ofReal (⟨-118910280806952345398567392615508067, 10868645570779236079652800580999791808, by decide⟩)
  | 7, 7 => Cx.ofReal (QRat.ofInt (1))
  | _, _ => 0


def dQ_ptrt_pi2 : Fin 8 → QRat := fun k =>
  match k.val with
  | 0 => ⟨29764877, 291600000, by decide⟩
  | 1 => ⟨10837298902567, 107153557200000, by decide⟩
  | 2 => ⟨6576367630966817, 65023793415402000, by decide⟩
  | 3 => ⟨6460969957292547921881, 63133129257281443200000, by decide⟩
  | 4 => ⟨264467220393826246327243619, 2584387982917019168752400000, by decide⟩
  | 5 => ⟨713254952153239377391, 7051685903351263600000, by decide⟩
  | 6 => ⟨169822587043425563744575009078121747, 1671874616345756337906200770145468750, by decide⟩
  | 7 => ⟨88309042237344721230200299303596161745889, 869491645662338886372224046479983344640000, by decide⟩
  | _ => 0


def v0_ptrt_pi2 : CQVec 8 := fun k =>
  match k.val with
  | 0 => Cx.ofReal (⟨19, 20, by decide⟩)
  | 3 => Cx.ofReal (⟨1, 20, by decide⟩)
  | 4 => Cx.ofReal (⟨1, 20, by decide⟩)
  | 5 => Cx.ofReal (⟨1, 10, by decide⟩)
  | 6 => ⟨0, ⟨1, 4, by decide⟩⟩
  | 7 => ⟨0, ⟨1, 4, by decide⟩⟩
  | _ => 0


def r0_ptrt_pi2 : QRat := ⟨17, 20, by decide⟩


def CP_ptrt_pi2 : QRat := QRat.ofInt (105)


theorem hdP_ptrt_pi2 : ∀ k : Fin 8, 0 ≤ dP_ptrt_pi2 k := by decide


theorem hdQ_ptrt_pi2 : ∀ k : Fin 8, 0 ≤ dQ_ptrt_pi2 k := by decide


theorem hv0_ptrt_pi2 : rawQuadFormRe P_ptrt_pi2 v0_ptrt_pi2 < 0 := by decide


theorem AP_ptrt_pi2_eq : ∀ i j : Fin 8,
    rawEqv (rawCQMatMul (cqmatConjT A_ptrt_pi2) P_ptrt_pi2 i j) (AP_ptrt_pi2 i j) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 0, 5 => decide +revert
  | 0, 6 => decide +revert
  | 0, 7 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 1, 5 => decide +revert
  | 1, 6 => decide +revert
  | 1, 7 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 2, 5 => decide +revert
  | 2, 6 => decide +revert
  | 2, 7 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 3, 5 => decide +revert
  | 3, 6 => decide +revert
  | 3, 7 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert
  | 4, 5 => decide +revert
  | 4, 6 => decide +revert
  | 4, 7 => decide +revert
  | 5, 0 => decide +revert
  | 5, 1 => decide +revert
  | 5, 2 => decide +revert
  | 5, 3 => decide +revert
  | 5, 4 => decide +revert
  | 5, 5 => decide +revert
  | 5, 6 => decide +revert
  | 5, 7 => decide +revert
  | 6, 0 => decide +revert
  | 6, 1 => decide +revert
  | 6, 2 => decide +revert
  | 6, 3 => decide +revert
  | 6, 4 => decide +revert
  | 6, 5 => decide +revert
  | 6, 6 => decide +revert
  | 6, 7 => decide +revert
  | 7, 0 => decide +revert
  | 7, 1 => decide +revert
  | 7, 2 => decide +revert
  | 7, 3 => decide +revert
  | 7, 4 => decide +revert
  | 7, 5 => decide +revert
  | 7, 6 => decide +revert
  | 7, 7 => decide +revert


theorem hP_lb_ptrt_pi2 : ∀ i j : Fin 8,
    rawEqv (rawCQMatSub P_ptrt_pi2 (fun a b => if a == b then Cx.ofReal (rawNeg CP_ptrt_pi2) else 0) i j)
           (rawCxFinSum 8 (fun k => rawCxMul (rawCxMul (LP_ptrt_pi2 i k) (Cx.ofReal (dP_ptrt_pi2 k))) (LP_ptrt_pi2 j k).conj)) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 0, 5 => decide +revert
  | 0, 6 => decide +revert
  | 0, 7 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 1, 5 => decide +revert
  | 1, 6 => decide +revert
  | 1, 7 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 2, 5 => decide +revert
  | 2, 6 => decide +revert
  | 2, 7 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 3, 5 => decide +revert
  | 3, 6 => decide +revert
  | 3, 7 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert
  | 4, 5 => decide +revert
  | 4, 6 => decide +revert
  | 4, 7 => decide +revert
  | 5, 0 => decide +revert
  | 5, 1 => decide +revert
  | 5, 2 => decide +revert
  | 5, 3 => decide +revert
  | 5, 4 => decide +revert
  | 5, 5 => decide +revert
  | 5, 6 => decide +revert
  | 5, 7 => decide +revert
  | 6, 0 => decide +revert
  | 6, 1 => decide +revert
  | 6, 2 => decide +revert
  | 6, 3 => decide +revert
  | 6, 4 => decide +revert
  | 6, 5 => decide +revert
  | 6, 6 => decide +revert
  | 6, 7 => decide +revert
  | 7, 0 => decide +revert
  | 7, 1 => decide +revert
  | 7, 2 => decide +revert
  | 7, 3 => decide +revert
  | 7, 4 => decide +revert
  | 7, 5 => decide +revert
  | 7, 6 => decide +revert
  | 7, 7 => decide +revert


theorem hStein_ptrt_pi2 : ∀ i j : Fin 8,
    rawEqv (rawCQMatSub (fun a b => rawCxMul (Cx.ofReal (rawMul r0_ptrt_pi2 r0_ptrt_pi2)) (P_ptrt_pi2 a b))
                        (rawCQMatMul AP_ptrt_pi2 A_ptrt_pi2) i j)
           (rawCxFinSum 8 (fun k => rawCxMul (rawCxMul (LQ_ptrt_pi2 i k) (Cx.ofReal (dQ_ptrt_pi2 k))) (LQ_ptrt_pi2 j k).conj)) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 0, 5 => decide +revert
  | 0, 6 => decide +revert
  | 0, 7 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 1, 5 => decide +revert
  | 1, 6 => decide +revert
  | 1, 7 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 2, 5 => decide +revert
  | 2, 6 => decide +revert
  | 2, 7 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 3, 5 => decide +revert
  | 3, 6 => decide +revert
  | 3, 7 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert
  | 4, 5 => decide +revert
  | 4, 6 => decide +revert
  | 4, 7 => decide +revert
  | 5, 0 => decide +revert
  | 5, 1 => decide +revert
  | 5, 2 => decide +revert
  | 5, 3 => decide +revert
  | 5, 4 => decide +revert
  | 5, 5 => decide +revert
  | 5, 6 => decide +revert
  | 5, 7 => decide +revert
  | 6, 0 => decide +revert
  | 6, 1 => decide +revert
  | 6, 2 => decide +revert
  | 6, 3 => decide +revert
  | 6, 4 => decide +revert
  | 6, 5 => decide +revert
  | 6, 6 => decide +revert
  | 6, 7 => decide +revert
  | 7, 0 => decide +revert
  | 7, 1 => decide +revert
  | 7, 2 => decide +revert
  | 7, 3 => decide +revert
  | 7, 4 => decide +revert
  | 7, 5 => decide +revert
  | 7, 6 => decide +revert
  | 7, 7 => decide +revert


theorem ptrt_pi2_stein_instability :
    (0 < -quadFormRe (liftMat P_ptrt_pi2) (liftVec v0_ptrt_pi2)) ∧
    (∀ m : Nat,
      (-quadFormRe (liftMat P_ptrt_pi2) (liftVec v0_ptrt_pi2)) *
        powK (RatQ.mk r0_ptrt_pi2 * RatQ.mk r0_ptrt_pi2) m ≤
      RatQ.mk CP_ptrt_pi2 * cvecNormSq (cmatPowVec (liftMat A_ptrt_pi2) m (liftVec v0_ptrt_pi2))) := by
  exact stein_instability_bound (liftMat A_ptrt_pi2) (liftMat P_ptrt_pi2)
    (RatQ.mk r0_ptrt_pi2) (RatQ.mk CP_ptrt_pi2) (liftVec v0_ptrt_pi2)
    (liftMat LP_ptrt_pi2) (liftMat LQ_ptrt_pi2)
    (fun k => RatQ.mk (dP_ptrt_pi2 k)) (fun k => RatQ.mk (dQ_ptrt_pi2 k))
    (fun k => by change RatQ.mk 0 ≤ RatQ.mk (dP_ptrt_pi2 k); rw [RatQ.mk_le]; exact hdP_ptrt_pi2 k)
    (fun k => by change RatQ.mk 0 ≤ RatQ.mk (dQ_ptrt_pi2 k); rw [RatQ.mk_le]; exact hdQ_ptrt_pi2 k)
    (fun i j => by
      have h := liftCx_eq_of_rawEqv (hP_lb_ptrt_pi2 i j)
      rw [liftCx_rawCxFinSum] at h
      change liftCx (rawCxSub (P_ptrt_pi2 i j) (if i == j then Cx.ofReal (rawNeg CP_ptrt_pi2) else 0)) = _ at h
      rw [liftCx_rawCxSub] at h
      have hneg : Cx.ofReal (-RatQ.mk CP_ptrt_pi2) = liftCx (Cx.ofReal (rawNeg CP_ptrt_pi2)) := by
        unfold liftCx; rw [← ratQ_mk_rawNeg]; rfl
      change liftMat P_ptrt_pi2 i j - (if i == j then Cx.ofReal (-RatQ.mk CP_ptrt_pi2) else 0) = _
      by_cases hij : (i == j) = true
      · simp only [hij, ↓reduceIte, hneg] at h ⊢
        simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h
      · simp only [hij, Bool.false_eq_true, ↓reduceIte, liftCx_zero] at h ⊢
        simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h)
    (fun i j => by
      have h := liftCx_eq_of_rawEqv (hStein_ptrt_pi2 i j)
      rw [liftCx_rawCxFinSum] at h
      have hAP : liftMat AP_ptrt_pi2 =
                 cmatMul (cmatConjT (liftMat A_ptrt_pi2)) (liftMat P_ptrt_pi2) := by
        funext a b
        have hap := liftCx_eq_of_rawEqv (AP_ptrt_pi2_eq a b)
        unfold rawCQMatMul at hap
        rw [liftCx_rawCxFinSum] at hap
        simp only [liftCx_rawCxMul] at hap
        exact hap.symm
      have hAP_A : liftCx (rawCQMatMul AP_ptrt_pi2 A_ptrt_pi2 i j) =
                   cmatMul (cmatMul (cmatConjT (liftMat A_ptrt_pi2)) (liftMat P_ptrt_pi2)) (liftMat A_ptrt_pi2) i j := by
        change liftCx (rawCxFinSum 8 (fun k => rawCxMul (AP_ptrt_pi2 i k) (A_ptrt_pi2 k j))) = _
        rw [liftCx_rawCxFinSum]
        unfold cmatMul
        apply finSum_congr; intro k
        rw [liftCx_rawCxMul]
        have h1 : liftCx (AP_ptrt_pi2 i k) = cmatMul (cmatConjT (liftMat A_ptrt_pi2)) (liftMat P_ptrt_pi2) i k :=
          congrFun (congrFun hAP i) k
        rw [h1]; rfl
      change liftCx (rawCxSub (rawCxMul (Cx.ofReal (rawMul r0_ptrt_pi2 r0_ptrt_pi2)) (P_ptrt_pi2 i j))
                              (rawCQMatMul AP_ptrt_pi2 A_ptrt_pi2 i j)) = _ at h
      rw [liftCx_rawCxSub, liftCx_rawCxMul, liftCx_ofReal, ratQ_mk_rawMul, hAP_A] at h
      change (Cx.ofReal (RatQ.mk r0_ptrt_pi2 * RatQ.mk r0_ptrt_pi2) * liftMat P_ptrt_pi2 i j) -
             (cmatMul (cmatMul (cmatConjT (liftMat A_ptrt_pi2)) (liftMat P_ptrt_pi2)) (liftMat A_ptrt_pi2) i j) = _
      simpa only [liftMat, liftCx_rawCxMul, liftCx_conj, liftCx_ofReal] using h)
    (by
      rw [← liftVec_rawQuadFormRe]
      change RatQ.mk (rawQuadFormRe P_ptrt_pi2 v0_ptrt_pi2) < RatQ.mk 0
      rw [RatQ.mk_lt]; exact hv0_ptrt_pi2)


theorem A_trt_pi2_eq_operator :
    ∀ i j : Fin 9, rawEqv (rawCQMatMul (C_trt_rest_q (⟨3, 2, by decide⟩) (⟨19, 10, by decide⟩)) A_tilde_pi2_tbl i j)
      (A_trt_pi2 i j) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 0, 5 => decide +revert
  | 0, 6 => decide +revert
  | 0, 7 => decide +revert
  | 0, 8 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 1, 5 => decide +revert
  | 1, 6 => decide +revert
  | 1, 7 => decide +revert
  | 1, 8 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 2, 5 => decide +revert
  | 2, 6 => decide +revert
  | 2, 7 => decide +revert
  | 2, 8 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 3, 5 => decide +revert
  | 3, 6 => decide +revert
  | 3, 7 => decide +revert
  | 3, 8 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert
  | 4, 5 => decide +revert
  | 4, 6 => decide +revert
  | 4, 7 => decide +revert
  | 4, 8 => decide +revert
  | 5, 0 => decide +revert
  | 5, 1 => decide +revert
  | 5, 2 => decide +revert
  | 5, 3 => decide +revert
  | 5, 4 => decide +revert
  | 5, 5 => decide +revert
  | 5, 6 => decide +revert
  | 5, 7 => decide +revert
  | 5, 8 => decide +revert
  | 6, 0 => decide +revert
  | 6, 1 => decide +revert
  | 6, 2 => decide +revert
  | 6, 3 => decide +revert
  | 6, 4 => decide +revert
  | 6, 5 => decide +revert
  | 6, 6 => decide +revert
  | 6, 7 => decide +revert
  | 6, 8 => decide +revert
  | 7, 0 => decide +revert
  | 7, 1 => decide +revert
  | 7, 2 => decide +revert
  | 7, 3 => decide +revert
  | 7, 4 => decide +revert
  | 7, 5 => decide +revert
  | 7, 6 => decide +revert
  | 7, 7 => decide +revert
  | 7, 8 => decide +revert
  | 8, 0 => decide +revert
  | 8, 1 => decide +revert
  | 8, 2 => decide +revert
  | 8, 3 => decide +revert
  | 8, 4 => decide +revert
  | 8, 5 => decide +revert
  | 8, 6 => decide +revert
  | 8, 7 => decide +revert
  | 8, 8 => decide +revert


theorem A_ptrt_pi2_eq_operator :
    ∀ i j : Fin 8, rawEqv (rawCQMatMul (C_trt_rest_q (⟨3, 2, by decide⟩) (⟨19, 10, by decide⟩)) A_tilde_pi2_tbl i.castSucc j.castSucc)
      (A_ptrt_pi2 i j) = true := by
  intro i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => decide +revert
  | 0, 1 => decide +revert
  | 0, 2 => decide +revert
  | 0, 3 => decide +revert
  | 0, 4 => decide +revert
  | 0, 5 => decide +revert
  | 0, 6 => decide +revert
  | 0, 7 => decide +revert
  | 1, 0 => decide +revert
  | 1, 1 => decide +revert
  | 1, 2 => decide +revert
  | 1, 3 => decide +revert
  | 1, 4 => decide +revert
  | 1, 5 => decide +revert
  | 1, 6 => decide +revert
  | 1, 7 => decide +revert
  | 2, 0 => decide +revert
  | 2, 1 => decide +revert
  | 2, 2 => decide +revert
  | 2, 3 => decide +revert
  | 2, 4 => decide +revert
  | 2, 5 => decide +revert
  | 2, 6 => decide +revert
  | 2, 7 => decide +revert
  | 3, 0 => decide +revert
  | 3, 1 => decide +revert
  | 3, 2 => decide +revert
  | 3, 3 => decide +revert
  | 3, 4 => decide +revert
  | 3, 5 => decide +revert
  | 3, 6 => decide +revert
  | 3, 7 => decide +revert
  | 4, 0 => decide +revert
  | 4, 1 => decide +revert
  | 4, 2 => decide +revert
  | 4, 3 => decide +revert
  | 4, 4 => decide +revert
  | 4, 5 => decide +revert
  | 4, 6 => decide +revert
  | 4, 7 => decide +revert
  | 5, 0 => decide +revert
  | 5, 1 => decide +revert
  | 5, 2 => decide +revert
  | 5, 3 => decide +revert
  | 5, 4 => decide +revert
  | 5, 5 => decide +revert
  | 5, 6 => decide +revert
  | 5, 7 => decide +revert
  | 6, 0 => decide +revert
  | 6, 1 => decide +revert
  | 6, 2 => decide +revert
  | 6, 3 => decide +revert
  | 6, 4 => decide +revert
  | 6, 5 => decide +revert
  | 6, 6 => decide +revert
  | 6, 7 => decide +revert
  | 7, 0 => decide +revert
  | 7, 1 => decide +revert
  | 7, 2 => decide +revert
  | 7, 3 => decide +revert
  | 7, 4 => decide +revert
  | 7, 5 => decide +revert
  | 7, 6 => decide +revert
  | 7, 7 => decide +revert


theorem remark27_strict_separation :
    (RatQ.mk r0_trt_pi2 < RatQ.mk r0_ptrt_pi2) := by
  change RatQ.mk r0_trt_pi2 < RatQ.mk r0_ptrt_pi2
  rw [RatQ.mk_lt]; decide


end PTRTStability