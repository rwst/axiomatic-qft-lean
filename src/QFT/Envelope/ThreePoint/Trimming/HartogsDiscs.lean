import QFT.Envelope.Core.Basic
import QFT.Envelope.ThreePoint.Trimming.ChartsAndBase

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma kwHartogsDisc_base_mem_KW {z : Fin 3 → ℂ} (hz : z ∈ kwBaseB0)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    kwHartogsDisc z u ∈ kallenWightmanDomain3 := by
  have hz_tube := kwBaseB0_sub_kwTubeW hz
  have hcut : kwHartogsDisc z u ∈ invariantCutDomain3 :=
    kwHartogsDisc_u_ball_cut (kwTubeW_sub_kwDomU hz_tube)
      (Metric.closedBall_subset_ball (by norm_num) hu)
  have hb0 := kw_complex_abs_re_im_le hz.1
  have hb1 := kw_complex_abs_re_im_le hz.2.1
  simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_sub] at hb0 hb1
  norm_num at hb0 hb1
  have hb0r := abs_lt.mp hb0.1
  have hb0i := abs_lt.mp hb0.2
  have hb1r := abs_lt.mp hb1.1
  have hb1i := abs_lt.mp hb1.2
  have hb2r := abs_lt.mp hz.2.2.1
  have hb2i := abs_lt.mp hz.2.2.2
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hu_sq : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    have hns : ‖u‖ ^ 2 = Complex.normSq u := (Complex.normSq_eq_norm_sq u).symm
    rw [Complex.normSq_apply] at hns
    nlinarith [sq_abs ‖u‖, norm_nonneg u]
  have hu_re : |u.re| ≤ 1 := (Complex.abs_re_le_norm u).trans hu
  have hu_im : |u.im| ≤ 1 := (Complex.abs_im_le_norm u).trans hu
  rw [abs_le] at hu_re hu_im
  have hxy : -(1 / 2 : ℝ) ≤ u.re * u.im ∧ u.re * u.im ≤ 1 / 2 := by
    constructor <;> nlinarith [sq_nonneg (u.re + u.im), sq_nonneg (u.re - u.im)]
  have hud : -(1 : ℝ) ≤ u.re ^ 2 - u.im ^ 2 ∧ u.re ^ 2 - u.im ^ 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.re, sq_nonneg u.im, hu_sq]
  have hall := s61_base_bounds_helper (z 0).re (z 0).im (z 1).re (z 1).im (z 2).re (z 2).im
    (u.re ^ 2 - u.im ^ 2) (u.re * u.im) u.re u.im
    ⟨by linarith only [hb0r.1], by linarith only [hb0r.2]⟩
    ⟨by linarith only [hb0i.1], by linarith only [hb0i.2]⟩
    ⟨by linarith only [hb1r.1], by linarith only [hb1r.2]⟩
    ⟨by linarith only [hb1i.1], by linarith only [hb1i.2]⟩
    ⟨by linarith only [hb2r.1], by linarith only [hb2r.2]⟩
    ⟨by linarith only [hb2i.1], by linarith only [hb2i.2]⟩
    hud hxy hu_re hu_im
  let W := kwHartogsDisc z u
  have hW0_re : (W 0).re = (z 0).re + (1 / 10) * (u.re ^ 2 - u.im ^ 2) :=
    kwHartogsDisc_0_re z u
  have hW0_im : (W 0).im = (z 0).im + (1 / 5) * (u.re * u.im) := kwHartogsDisc_0_im z u
  have hW1_re : (W 1).re = (z 1).re + (1 / 10) * (u.re ^ 2 - u.im ^ 2) :=
    kwHartogsDisc_1_re z u
  have hW1_im : (W 1).im = (z 1).im + (1 / 5) * (u.re * u.im) := kwHartogsDisc_1_im z u
  have hW2_re : (W 2).re = (z 2).re - 2 * u.im := kwHartogsDisc_2_re z u
  have hW2_im : (W 2).im = (z 2).im + 2 * u.re := kwHartogsDisc_2_im z u
  have hW0i_neg : (W 0).im < 0 := hW0_im ▸ hall.1
  have hW1i_neg : (W 1).im < 0 := hW1_im ▸ hall.2.1
  have hW2r_neg : (W 2).re < 0 := hW2_re ▸ hall.2.2.2.1
  have hW2_abs : |(W 2).im| < -(W 2).re := by
    rw [hW2_re, hW2_im]; exact hall.2.2.2.2.1
  have h01_im : 0 < (W 0 * W 1).im := by
    rw [Complex.mul_im, hW0_re, hW0_im, hW1_re, hW1_im]; exact hall.2.2.2.2.2.1
  have h02_re : 0 < (W 0 * W 2).re := by
    rw [Complex.mul_re, hW0_re, hW0_im, hW2_re, hW2_im]; exact hall.2.2.2.2.2.2.1
  have h01 : |cutArg (W 0) + cutArg (W 1)| < Real.pi :=
    (abs_cutArg_add_lt_pi_of_im_neg hW0i_neg hW1i_neg).mpr h01_im
  have h12 : |cutArg (W 1) + cutArg (W 2)| < Real.pi :=
    abs_cutArg_add_lt_pi_of_im_neg_and_q4 hW1i_neg hW2r_neg hW2_abs fun h2neg => by
      rw [hW2_im] at h2neg
      rw [Complex.mul_im, hW1_re, hW1_im, hW2_re, hW2_im]
      exact hall.2.2.2.2.2.2.2 h2neg
  have h20 : |cutArg (W 2) + cutArg (W 0)| < Real.pi := by
    rw [add_comm]
    exact abs_cutArg_add_lt_pi_of_mul_re_pos hW0i_neg hW2r_neg hW2_abs h02_re
  apply kwSmallPairSumOpen3_subset_kallenWightmanDomain3
  refine ⟨hcut, fun a b hab => ?_⟩
  rcases s61_fin3_cases a with rfl | rfl | rfl <;>
    rcases s61_fin3_cases b with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact h01
  · rw [add_comm]; exact h20
  · rw [add_comm]; exact h01
  · exact (hab rfl).elim
  · exact h12
  · exact h20
  · rw [add_comm]; exact h12
  · exact (hab rfl).elim

private lemma s61_res_case1 {sr pr pi si : ℝ}
    (hsr : sr < 10) (hpr : pr < -3 / 2)
    (hpi_lo : -1 / 10 ≤ pi) (hpi_hi : pi ≤ 0) (hsi : 11 / 10 ≤ si) :
    pi ^ 2 - pi * sr * si + pr * si ^ 2 < 0 := by
  have h1 : pi ^ 2 ≤ 1 / 100 := by nlinarith [sq_nonneg (pi + 1 / 10)]
  have h2a : 0 ≤ (-pi * si) * (10 - sr) :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hpi_hi) (by linarith)) (by linarith)
  have h2b : 0 ≤ (1 / 10 + pi) * si := mul_nonneg (by linarith) (by linarith)
  have h3 : pr * si ^ 2 < -(3 / 2) * si ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < si)]
  nlinarith [sq_nonneg (si - 11 / 10)]

private lemma s61_res_case2 {sr pr pi si : ℝ}
    (hsr : sr < 8) (hpr : pr < -3 / 2)
    (hpi_lo : -1 / 4 ≤ pi) (hpi_hi : pi ≤ 0) (hsi : 7 / 5 ≤ si) :
    pi ^ 2 - pi * sr * si + pr * si ^ 2 < 0 := by
  have h1 : pi ^ 2 ≤ 1 / 16 := by nlinarith
  have h2a : 0 ≤ (-pi * si) * (8 - sr) :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hpi_hi) (by linarith)) (by linarith)
  have h2b : 0 ≤ (1 / 4 + pi) * si := mul_nonneg (by linarith) (by linarith)
  have h3 : pr * si ^ 2 < -(3 / 2) * si ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < si)]
  nlinarith [sq_nonneg (si - 7 / 5)]

private lemma s61_res_case3a {sr pr pi si : ℝ}
    (hsr : sr < 46 / 5) (hpr : pr < -167 / 100)
    (hpi_lo : -23 / 100 ≤ pi) (hpi_hi : pi ≤ 0) (hsi : 13 / 10 ≤ si) :
    pi ^ 2 - pi * sr * si + pr * si ^ 2 < 0 := by
  have h1 : pi ^ 2 ≤ (23 / 100) ^ 2 := by nlinarith
  have h2a : 0 ≤ (-pi * si) * (46 / 5 - sr) :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hpi_hi) (by linarith)) (by linarith)
  have h2b : 0 ≤ (23 / 100 + pi) * si := mul_nonneg (by linarith) (by linarith)
  have h3 : pr * si ^ 2 < -(167 / 100) * si ^ 2 := by
    nlinarith [sq_pos_of_pos (by linarith : 0 < si)]
  nlinarith [sq_nonneg (si - 13 / 10)]

private lemma s61_res_case3b {sr pr pi si : ℝ}
    (hsr : sr < 10) (hpr : pr < -3 / 2)
    (hpi_lo : -1 / 10 ≤ pi) (hpi_hi : pi ≤ 0) (hsi : 6 / 5 ≤ si) :
    pi ^ 2 - pi * sr * si + pr * si ^ 2 < 0 := by
  have h1 : pi ^ 2 ≤ 1 / 100 := by nlinarith
  have h2a : 0 ≤ (-pi * si) * (10 - sr) :=
    mul_nonneg (mul_nonneg (neg_nonneg.mpr hpi_hi) (by linarith)) (by linarith)
  have h2b : 0 ≤ (1 / 10 + pi) * si := mul_nonneg (by linarith) (by linarith)
  have h3 : pr * si ^ 2 < -(3 / 2) * si ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < si)]
  nlinarith [sq_nonneg (si - 6 / 5)]

private lemma s61_sphere_pr_lt_part1 (z0r z1r d : ℝ)
    (hz0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (hz1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hd : -1 ≤ d ∧ d ≤ 1) :
    (z0r + (1 / 10) * d) * (z1r + (1 / 10) * d) < -49 / 50 := by
  have h1 : z0r * z1r < -9997 / 10000 := by nlinarith [hz0r.1, hz0r.2, hz1r.1, hz1r.2]
  have h2 : (1 / 10) * d * (z0r + z1r) < 1 / 10000 := by
    nlinarith [hz0r.1, hz0r.2, hz1r.1, hz1r.2, hd.1, hd.2]
  have h3 : (1 / 100 : ℝ) * d ^ 2 ≤ 1 / 100 := by nlinarith [hd.1, hd.2]
  linarith

private lemma s61_sphere_pr_lt (z0r z0i z1r z1i d xy t : ℝ)
    (hz0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (ht : t < 3 / 10)
    (hz0i : -(1 / 10000 : ℝ) < z0i + (1 - t) ∧ z0i + (1 - t) < 1 / 10000)
    (hz1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hz1i : -(1 / 10000 : ℝ) < z1i + 1 ∧ z1i + 1 < 1 / 10000)
    (hd : -1 ≤ d ∧ d ≤ 1) (hxy : -(1 / 2 : ℝ) ≤ xy ∧ xy ≤ 1 / 2) :
    (z0r + (1 / 10) * d) * (z1r + (1 / 10) * d) -
      (z0i + (1 / 5) * xy) * (z1i + (1 / 5) * xy) < -3 / 2 := by
  have h1 := s61_sphere_pr_lt_part1 z0r z1r d hz0r hz1r hd
  have h2a : z0i + (1 / 5) * xy < -59 / 100 := by linarith [hz0i.2, ht, hxy.2]
  have h2b : z1i + (1 / 5) * xy < -89 / 100 := by linarith [hz1i.2, hxy.2]
  nlinarith

private lemma s61_sphere_pr_lt_neg_xy (z0r z0i z1r z1i d xy t : ℝ)
    (hz0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (ht : t < 3 / 10)
    (hz0i : -(1 / 10000 : ℝ) < z0i + (1 - t) ∧ z0i + (1 - t) < 1 / 10000)
    (hz1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hz1i : -(1 / 10000 : ℝ) < z1i + 1 ∧ z1i + 1 < 1 / 10000)
    (hd : -1 ≤ d ∧ d ≤ 1) (hxy : xy ≤ 0) :
    (z0r + (1 / 10) * d) * (z1r + (1 / 10) * d) -
      (z0i + (1 / 5) * xy) * (z1i + (1 / 5) * xy) < -167 / 100 := by
  have h1 := s61_sphere_pr_lt_part1 z0r z1r d hz0r hz1r hd
  have h2a : z0i + (1 / 5) * xy < -699 / 1000 := by linarith [hz0i.2, ht, hxy]
  have h2b : z1i + (1 / 5) * xy < -999 / 1000 := by linarith [hz1i.2, hxy]
  nlinarith

private lemma s61_sphere_pim_expr (z0r z0i z1r z1i d xy : ℝ) :
    (z0r + (1 / 10) * d) * (z1i + (1 / 5) * xy) +
      (z0i + (1 / 5) * xy) * (z1r + (1 / 10) * d) =
    z0r * z1i + z0i * z1r + (1 / 10) * d * (z0i + z1i) +
      (1 / 5) * xy * (z0r + z1r) + (1 / 25) * xy * d := by ring

private lemma s61_sphere_pim_pos_of_t_ge (z0r z0i z1r z1i d xy t : ℝ)
    (hz0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (ht : 3 / 10 ≤ t ∧ t < 11 / 20)
    (hz0i : -(1 / 10000 : ℝ) < z0i + (1 - t) ∧ z0i + (1 - t) < 1 / 10000)
    (hz1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hz1i : -(1 / 10000 : ℝ) < z1i + 1 ∧ z1i + 1 < 1 / 10000)
    (hd : -1 ≤ d ∧ d ≤ 1) (hxy : -(1 / 2 : ℝ) ≤ xy ∧ xy ≤ 1 / 2) :
    0 < z0r * z1i + z0i * z1r + (1 / 10) * d * (z0i + z1i) +
      (1 / 5) * xy * (z0r + z1r) + (1 / 25) * xy * d := by
  nlinarith [hz0r.1, hz0r.2, hz0i.1, hz0i.2, ht.1, ht.2, hz1r.1, hz1r.2, hz1i.1, hz1i.2,
    hd.1, hd.2, hxy.1, hxy.2]

private lemma s61_sphere_pim_ge_neg_quarter (z0r z0i z1r z1i d xy t : ℝ)
    (hz0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (ht : -(1 / 2000 : ℝ) < t)
    (hz0i : -(1 / 10000 : ℝ) < z0i + (1 - t) ∧ z0i + (1 - t) < 1 / 10000)
    (hz1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hz1i : -(1 / 10000 : ℝ) < z1i + 1 ∧ z1i + 1 < 1 / 10000)
    (hd : -1 ≤ d ∧ d ≤ 1) (hxy : -(1 / 2 : ℝ) ≤ xy ∧ xy ≤ 1 / 2) :
    -1 / 4 ≤ z0r * z1i + z0i * z1r + (1 / 10) * d * (z0i + z1i) +
      (1 / 5) * xy * (z0r + z1r) + (1 / 25) * xy * d := by
  nlinarith [hz0r.1, hz0r.2, hz0i.1, hz0i.2, ht, hz1r.1, hz1r.2, hz1i.1, hz1i.2,
    hd.1, hd.2, hxy.1, hxy.2]

private lemma s61_sphere_pim_ge_neg23 (z0r z0i z1r z1i d xy t : ℝ)
    (hz0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (ht : -(1 / 2000 : ℝ) < t)
    (hz0i : -(1 / 10000 : ℝ) < z0i + (1 - t) ∧ z0i + (1 - t) < 1 / 10000)
    (hz1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hz1i : -(1 / 10000 : ℝ) < z1i + 1 ∧ z1i + 1 < 1 / 10000)
    (hd : -1 ≤ d ∧ d ≤ 1) (hxy : -(1 / 2 : ℝ) ≤ xy ∧ xy ≤ 1 / 2) :
    -23 / 100 ≤ z0r * z1i + z0i * z1r + (1 / 10) * d * (z0i + z1i) +
      (1 / 5) * xy * (z0r + z1r) + (1 / 25) * xy * d := by
  nlinarith [hz0r.1, hz0r.2, hz0i.1, hz0i.2, ht, hz1r.1, hz1r.2, hz1i.1, hz1i.2,
    hd.1, hd.2, hxy.1, hxy.2]

private lemma s61_sphere_pim_ge_neg_tenth (z0r z0i z1r z1i d xy t : ℝ)
    (hz0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (ht : -(1 / 2000 : ℝ) < t)
    (hz0i : -(1 / 10000 : ℝ) < z0i + (1 - t) ∧ z0i + (1 - t) < 1 / 10000)
    (hz1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hz1i : -(1 / 10000 : ℝ) < z1i + 1 ∧ z1i + 1 < 1 / 10000)
    (hd : 0 ≤ d ∧ d < 7 / 25) (hxy : -(1 / 2 : ℝ) ≤ xy ∧ xy ≤ 0) :
    -1 / 10 ≤ z0r * z1i + z0i * z1r + (1 / 10) * d * (z0i + z1i) +
      (1 / 5) * xy * (z0r + z1r) + (1 / 25) * xy * d := by
  nlinarith [hz0r.1, hz0r.2, hz0i.1, hz0i.2, ht, hz1r.1, hz1r.2, hz1i.1, hz1i.2,
    hd.1, hd.2, hxy.1, hxy.2]

private lemma s61_sphere_pim_case1_pos_xy (z0r z0i z1r z1i d xy t : ℝ)
    (hz0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (ht_lo : -(1 / 2000 : ℝ) < t) (ht : t < 3 / 10)
    (hz0i : -(1 / 10000 : ℝ) < z0i + (1 - t) ∧ z0i + (1 - t) < 1 / 10000)
    (hz1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hz1i : -(1 / 10000 : ℝ) < z1i + 1 ∧ z1i + 1 < 1 / 10000)
    (hd : -1 ≤ d ∧ d ≤ -7 / 25) (hxy : 0 ≤ xy ∧ xy ≤ 1 / 2) :
    0 < z0r * z1i + z0i * z1r + (1 / 10) * d * (z0i + z1i) +
      (1 / 5) * xy * (z0r + z1r) + (1 / 25) * xy * d := by
  have h1 : -1 / 1000 < z0r * z1i + z0i * z1r := by
    nlinarith [hz0r.1, hz0r.2, hz0i.1, ht_lo, hz1r.1, hz1i.2]
  have h2 : z0i + z1i < -169 / 100 := by linarith [hz0i.2, ht, hz1i.2]
  have h3 : (2 / 100 : ℝ) ≤ (1 / 10) * d * (z0i + z1i) + (1 / 25) * xy * d := by
    nlinarith [hd.1, hd.2, hxy.1, hxy.2, h2]
  have h4 : -1 / 1000 < (1 / 5) * xy * (z0r + z1r) := by
    nlinarith [hz0r.1, hz0r.2, hz1r.1, hz1r.2, hxy.1, hxy.2]
  linarith

private lemma s61_sphere_pim_case1_neg_xy (z0r z0i z1r z1i d xy t : ℝ)
    (hz0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (ht_lo : -(1 / 2000 : ℝ) < t) (ht : t < 3 / 10)
    (hz0i : -(1 / 10000 : ℝ) < z0i + (1 - t) ∧ z0i + (1 - t) < 1 / 10000)
    (hz1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hz1i : -(1 / 10000 : ℝ) < z1i + 1 ∧ z1i + 1 < 1 / 10000)
    (hd : -1 ≤ d ∧ d ≤ -7 / 100) (hxy : -(1 / 2 : ℝ) ≤ xy ∧ xy ≤ 0) :
    0 < z0r * z1i + z0i * z1r + (1 / 10) * d * (z0i + z1i) +
      (1 / 5) * xy * (z0r + z1r) + (1 / 25) * xy * d := by
  have h1 : -1 / 1000 < z0r * z1i + z0i * z1r := by
    nlinarith [hz0r.1, hz0r.2, hz0i.1, ht_lo, hz1r.1, hz1i.2]
  have h2 : z0i + z1i < -169 / 100 := by linarith [hz0i.2, ht, hz1i.2]
  have h3 : (1 / 100 : ℝ) < (1 / 10) * d * (z0i + z1i) := by nlinarith [hd.2, h2]
  have h4 : (0 : ℝ) ≤ (1 / 25) * xy * d :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hxy.2)
      (by linarith only [hd.2])
  have h5 : -1 / 1000 < (1 / 5) * xy * (z0r + z1r) := by
    nlinarith [hz0r.1, hz0r.2, hz1r.1, hz1r.2, hxy.1, hxy.2]
  linarith

private lemma s61_sphere_pim_case1_ge (z0r z0i z1r z1i d xy t : ℝ)
    (hz0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (ht : -(1 / 2000 : ℝ) < t)
    (hz0i : -(1 / 10000 : ℝ) < z0i + (1 - t) ∧ z0i + (1 - t) < 1 / 10000)
    (hz1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hz1i : -(1 / 10000 : ℝ) < z1i + 1 ∧ z1i + 1 < 1 / 10000)
    (hd : -1 ≤ d ∧ d ≤ 7 / 100) (hxy : -(1 / 2 : ℝ) ≤ xy ∧ xy ≤ 1 / 2) :
    -1 / 10 ≤ z0r * z1i + z0i * z1r + (1 / 10) * d * (z0i + z1i) +
      (1 / 5) * xy * (z0r + z1r) + (1 / 25) * xy * d := by
  nlinarith [hz0r.1, hz0r.2, hz0i.1, hz0i.2, ht, hz1r.1, hz1r.2, hz1i.1, hz1i.2,
    hd.1, hd.2, hxy.1, hxy.2]

private lemma s61_sphere_res_contra
    {sr si pr pi z0r z0i z1r z1i z2r z2i t ure uim : ℝ}
    (hres_eq : pi ^ 2 - pi * sr * si + pr * si ^ 2 = 0)
    (hSim_nn : 0 ≤ si) (hPim_le : pi ≤ 0)
    (hb0r : -(1 / 10000 : ℝ) < z0r + 1 ∧ z0r + 1 < 1 / 10000)
    (ht : -(1 / 2000 : ℝ) < t ∧ t < 11 / 20)
    (hb0i : -(1 / 10000 : ℝ) < z0i + (1 - t) ∧ z0i + (1 - t) < 1 / 10000)
    (hb1r : -(1 / 10000 : ℝ) < z1r - 1 ∧ z1r - 1 < 1 / 10000)
    (hb1i : -(1 / 10000 : ℝ) < z1i + 1 ∧ z1i + 1 < 1 / 10000)
    (hb2r : -(1 / 50 : ℝ) < z2r + 31 / 4 ∧ z2r + 31 / 4 < 1 / 50)
    (hb2i : -(1 / 50 : ℝ) < z2i + 2 ∧ z2i + 2 < 1 / 50)
    (hu_sq : ure ^ 2 + uim ^ 2 = 1)
    (hu_re : -1 ≤ ure ∧ ure ≤ 1) (hu_im : -1 ≤ uim ∧ uim ≤ 1)
    (hxy : -(1 / 2 : ℝ) ≤ ure * uim ∧ ure * uim ≤ 1 / 2)
    (hud : -1 ≤ ure ^ 2 - uim ^ 2 ∧ ure ^ 2 - uim ^ 2 ≤ 1)
    (hsr_expr : sr = z0r + z1r - z2r + (1 / 5) * (ure ^ 2 - uim ^ 2) + 2 * uim)
    (hpr_expr : pr = (z0r + (1 / 10) * (ure ^ 2 - uim ^ 2)) *
        (z1r + (1 / 10) * (ure ^ 2 - uim ^ 2)) -
      (z0i + (1 / 5) * (ure * uim)) * (z1i + (1 / 5) * (ure * uim)))
    (hPim_expr : pi = z0r * z1i + z0i * z1r + (1 / 10) * (ure ^ 2 - uim ^ 2) * (z0i + z1i) +
      (1 / 5) * (ure * uim) * (z0r + z1r) + (1 / 25) * (ure * uim) * (ure ^ 2 - uim ^ 2))
    (hSim_expr : si = z0i + z1i - z2i + (2 / 5) * (ure * uim) - 2 * ure) :
    False := by
  have hSre_ub : sr < 10 := by
    rw [hsr_expr]
    linarith only [hb0r.2, hb1r.2, hb2r.1, hud.2, hu_im.2]
  have ht1 : -(1 / 2000 : ℝ) < t := by linarith only [ht.1]
  have ht_lt : t < 3 / 10 := by
    by_contra hge
    push Not at hge
    have hpos : 0 < pi := by
      rw [hPim_expr]
      exact s61_sphere_pim_pos_of_t_ge z0r z0i z1r z1i
        (ure ^ 2 - uim ^ 2) (ure * uim) t hb0r ⟨hge, ht.2⟩ hb0i hb1r hb1i hud hxy
    linarith only [hpos, hPim_le]
  have hPre_bnd : pr < -3 / 2 := by
    rw [hpr_expr]
    exact s61_sphere_pr_lt z0r z0i z1r z1i
      (ure ^ 2 - uim ^ 2) (ure * uim) t hb0r ht_lt hb0i hb1r hb1i hud hxy
  have hPim_ge : -1 / 4 ≤ pi := by
    rw [hPim_expr]
    exact s61_sphere_pim_ge_neg_quarter z0r z0i z1r z1i
      (ure ^ 2 - uim ^ 2) (ure * uim) t hb0r ht1 hb0i hb1r hb1i hud hxy
  by_cases hur : ure < -73 / 100
  · have hSim_ge : 6 / 5 ≤ si := by
      rw [hSim_expr]
      linarith only [hb0i.1, hb1i.1, hb2i.2, ht1, hur, hxy.1]
    by_cases huim : uim < 0
    · have hsr8 : sr < 8 := by
        rw [hsr_expr]
        linarith only [hb0r.2, hb1r.2, hb2r.1, hud.2, huim]
      have hxy_pos : 0 < ure * uim := mul_pos_of_neg_of_neg (lt_trans hur (by norm_num)) huim
      have hSim_case2 : 7 / 5 ≤ si := by
        rw [hSim_expr]
        linarith only [hb0i.1, hb1i.1, hb2i.2, ht1, hur, hxy_pos]
      exact absurd hres_eq (s61_res_case2 hsr8 hPre_bnd hPim_ge hPim_le hSim_case2).ne
    · push Not at huim
      by_cases hur4 : ure ≤ -4 / 5
      · have huim_ub : uim ≤ 3 / 5 := by
          have h1 : uim ^ 2 ≤ (3 / 5) ^ 2 := by nlinarith only [hu_sq, hur4]
          nlinarith only [h1, huim]
        have hsr_tight : sr < 46 / 5 := by
          rw [hsr_expr]
          linarith only [hb0r.2, hb1r.2, hb2r.1, hud.2, huim_ub]
        have hxy_np : ure * uim ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_trans hur4 (by norm_num)) huim
        have hPre_tight : pr < -167 / 100 := by
          rw [hpr_expr]
          exact s61_sphere_pr_lt_neg_xy z0r z0i z1r z1i
            (ure ^ 2 - uim ^ 2) (ure * uim) t hb0r ht_lt hb0i hb1r hb1i hud hxy_np
        have hxy_lb : -3 / 5 ≤ ure * uim := by nlinarith only [hu_re.1, huim, huim_ub]
        have hsi_tight : 13 / 10 ≤ si := by
          rw [hSim_expr]
          linarith only [hb0i.1, hb1i.1, hb2i.2, ht1, hur4, hxy_lb]
        have hpi_tight : -23 / 100 ≤ pi := by
          rw [hPim_expr]
          exact s61_sphere_pim_ge_neg23 z0r z0i z1r z1i
            (ure ^ 2 - uim ^ 2) (ure * uim) t hb0r ht1 hb0i hb1r hb1i hud hxy
        exact absurd hres_eq
          (s61_res_case3a hsr_tight hPre_tight hpi_tight hPim_le hsi_tight).ne
      · push Not at hur4
        have hd_nn : 0 ≤ ure ^ 2 - uim ^ 2 := by
          have h1 : (1 / 2 : ℝ) < ure ^ 2 := by nlinarith only [hur]
          linarith only [h1, hu_sq]
        have hxy_np : ure * uim ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_trans (le_of_lt hur) (by norm_num)) huim
        have hud_ub : ure ^ 2 - uim ^ 2 < 7 / 25 := by
          have hsq : ure ^ 2 < 16 / 25 := by nlinarith only [hur4, hur]
          linarith only [hsq, hu_sq]
        have hpi_tight : -1 / 10 ≤ pi := by
          rw [hPim_expr]
          exact s61_sphere_pim_ge_neg_tenth z0r z0i z1r z1i
            (ure ^ 2 - uim ^ 2) (ure * uim) t hb0r ht1 hb0i hb1r hb1i
            ⟨hd_nn, hud_ub⟩ ⟨hxy.1, hxy_np⟩
        exact absurd hres_eq
          (s61_res_case3b hSre_ub hPre_bnd hpi_tight hPim_le hSim_ge).ne
  · push Not at hur
    have hSim_ge : 11 / 10 ≤ si := by
      by_contra hlt
      push Not at hlt
      have hur_ub : ure ≤ 3 / 10 := by
        rw [hSim_expr] at hSim_nn
        linarith only [hSim_nn, hb0i.2, hb1i.2, hb2i.1, ht_lt, hxy.2]
      have hP_pos : 0 < pi := by
        rw [hPim_expr]
        by_cases hxy_sgn : 0 ≤ ure * uim
        · have hur_lb : -3 / 5 < ure := by
            rw [hSim_expr] at hlt
            linarith only [hlt, hb0i.1, hb1i.1, hb2i.2, ht1, hxy_sgn]
          have hu_diff : ure ^ 2 - uim ^ 2 ≤ -7 / 25 := by
            have hsq1 : ure ^ 2 < 9 / 25 := by nlinarith only [hur_lb, hur_ub]
            nlinarith only [hsq1, hu_sq]
          exact s61_sphere_pim_case1_pos_xy z0r z0i z1r z1i
            (ure ^ 2 - uim ^ 2) (ure * uim) t hb0r ht1 ht_lt hb0i hb1r hb1i
            ⟨hud.1, hu_diff⟩ ⟨hxy_sgn, hxy.2⟩
        · push Not at hxy_sgn
          have hur_lb : -17 / 25 < ure := by
            rw [hSim_expr] at hlt
            linarith only [hlt, hb0i.1, hb1i.1, hb2i.2, ht1, hxy.1]
          have hu_diff : ure ^ 2 - uim ^ 2 ≤ -7 / 100 := by
            have hsq1 : ure ^ 2 < (17 / 25) ^ 2 := by nlinarith only [hur_lb, hur_ub]
            nlinarith only [hsq1, hu_sq]
          exact s61_sphere_pim_case1_neg_xy z0r z0i z1r z1i
            (ure ^ 2 - uim ^ 2) (ure * uim) t hb0r ht1 ht_lt hb0i hb1r hb1i
            ⟨hud.1, hu_diff⟩ ⟨hxy.1, hxy_sgn.le⟩
      linarith only [hP_pos, hPim_le]
    have hur_np : ure ≤ 0 := by
      rw [hSim_expr] at hSim_ge
      linarith only [hSim_ge, hb0i.2, hb1i.2, hb2i.1, ht_lt, hxy.2]
    have hu_diff_c1 : ure ^ 2 - uim ^ 2 ≤ 7 / 100 := by
      have hsq1 : ure ^ 2 ≤ (73 / 100) ^ 2 := by nlinarith only [hur, hur_np]
      nlinarith only [hsq1, hu_sq]
    have hpi_c1 : -1 / 10 ≤ pi := by
      rw [hPim_expr]
      exact s61_sphere_pim_case1_ge z0r z0i z1r z1i
        (ure ^ 2 - uim ^ 2) (ure * uim) t hb0r ht1 hb0i hb1r hb1i
        ⟨hud.1, hu_diff_c1⟩ hxy
    exact absurd hres_eq (s61_res_case1 hSre_ub hPre_bnd hpi_c1 hPim_le hSim_ge).ne

private lemma kwHartogsDisc_sphere_mem_safe {z : Fin 3 → ℂ} (hz : z ∈ kwTubeW)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    kwHartogsDisc z u ∈ kwSafeOpenSet3 := by
  have hcut : kwHartogsDisc z u ∈ invariantCutDomain3 :=
    kwHartogsDisc_u_ball_cut (kwTubeW_sub_kwDomU hz)
      (Metric.sphere_subset_ball (by norm_num) hu)
  rcases kwTubeW_bounds hz with ⟨hb0r, ⟨t, ht, hb0i⟩, hb1r, hb1i, hb2r, hb2i⟩
  rw [abs_lt] at hb0r hb0i hb1r hb1i hb2r hb2i
  rw [Metric.mem_sphere, dist_zero_right] at hu
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns : ‖u‖ ^ 2 = Complex.normSq u := (Complex.normSq_eq_norm_sq u).symm
    rw [Complex.normSq_apply, hu, one_pow] at hns
    linarith [hns]
  have hu_re : -1 ≤ u.re ∧ u.re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.im]
  have hu_im : -1 ≤ u.im ∧ u.im ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.re]
  have hxy : -(1 / 2 : ℝ) ≤ u.re * u.im ∧ u.re * u.im ≤ 1 / 2 := by
    constructor <;> nlinarith [sq_nonneg (u.re + u.im), sq_nonneg (u.re - u.im)]
  have hud : -(1 : ℝ) ≤ u.re ^ 2 - u.im ^ 2 ∧ u.re ^ 2 - u.im ^ 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.re, sq_nonneg u.im, hu_sq]
  let W := kwHartogsDisc z u
  have hW0_re : (W 0).re = (z 0).re + (1 / 10) * (u.re ^ 2 - u.im ^ 2) :=
    kwHartogsDisc_0_re z u
  have hW0_im : (W 0).im = (z 0).im + (1 / 5) * (u.re * u.im) := kwHartogsDisc_0_im z u
  have hW1_re : (W 1).re = (z 1).re + (1 / 10) * (u.re ^ 2 - u.im ^ 2) :=
    kwHartogsDisc_1_re z u
  have hW1_im : (W 1).im = (z 1).im + (1 / 5) * (u.re * u.im) := kwHartogsDisc_1_im z u
  have hW2_re : (W 2).re = (z 2).re - 2 * u.im := kwHartogsDisc_2_re z u
  have hW2_im : (W 2).im = (z 2).im + 2 * u.re := kwHartogsDisc_2_im z u
  have hW0i_neg : (W 0).im < 0 := by linarith [hb0i.2, ht.2, hxy.2]
  have hW1i_neg : (W 1).im < 0 := by linarith [hb1i.2, hxy.2]
  have hW1r_pos : 0 < (W 1).re := by linarith [hb1r.1, hud.1]
  have hW2r_neg : (W 2).re < 0 := by linarith [hb2r.2, hu_im.1]
  have hW2_abs : |(W 2).im| < -(W 2).re := by
    rw [abs_lt]
    constructor <;> linarith [hb2r.2, hb2i.1, hb2i.2, hu_re.1, hu_re.2, hu_im.1, hu_im.2]
  have h02_re : 0 < (W 0 * W 2).re := by
    have h0r : -(111 / 100 : ℝ) < (W 0).re ∧ (W 0).re < -(89 / 100) := by
      rw [hW0_re]
      have hx : -(101 / 100 : ℝ) < (z 0).re ∧ (z 0).re < -(99 / 100) :=
        ⟨by linarith only [hb0r.1], by linarith only [hb0r.2]⟩
      have h := s61_add_tenth hx hud
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    have h0i : -(111 / 100 : ℝ) < (W 0).im ∧ (W 0).im < -(34 / 100) := by
      rw [hW0_im]
      have hx : -(101 / 100 : ℝ) < (z 0).im ∧ (z 0).im < -(44 / 100) :=
        ⟨by linarith only [hb0i.1, ht.1], by linarith only [hb0i.2, ht.2]⟩
      have h := s61_add_fifth hx hxy
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    have h2r : -(98 / 10 : ℝ) < (W 2).re ∧ (W 2).re < -(57 / 10) := by
      rw [hW2_re]
      have hx : -(78 / 10 : ℝ) < (z 2).re ∧ (z 2).re < -(77 / 10) :=
        ⟨by linarith only [hb2r.1], by linarith only [hb2r.2]⟩
      have h := s61_sub_two hx hu_im
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    have h2i : -(41 / 10 : ℝ) < (W 2).im ∧ (W 2).im < 1 / 10 := by
      rw [hW2_im]
      have hx : -(21 / 10 : ℝ) < (z 2).im ∧ (z 2).im < -(19 / 10) :=
        ⟨by linarith only [hb2i.1], by linarith only [hb2i.2]⟩
      have h := s61_add_two hx hu_re
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    rw [Complex.mul_re]
    exact s61_mul_re_pos h0r h0i h2r h2i
  have h12 : |cutArg (W 1) + cutArg (W 2)| < Real.pi :=
    abs_cutArg_add_lt_pi_of_im_neg_and_q4 hW1i_neg hW2r_neg hW2_abs fun h2neg => by
      have h1r : 89 / 100 < (W 1).re ∧ (W 1).re < 111 / 100 := by
        rw [hW1_re]
        have hx : 99 / 100 < (z 1).re ∧ (z 1).re < 101 / 100 :=
          ⟨by linarith only [hb1r.1], by linarith only [hb1r.2]⟩
        have h := s61_add_tenth hx hud
        exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
      have h1i : -(111 / 100 : ℝ) < (W 1).im ∧ (W 1).im < -(89 / 100) := by
        rw [hW1_im]
        have hx : -(101 / 100 : ℝ) < (z 1).im ∧ (z 1).im < -(99 / 100) :=
          ⟨by linarith only [hb1i.1], by linarith only [hb1i.2]⟩
        have h := s61_add_fifth hx hxy
        exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
      have h2r : -(98 / 10 : ℝ) < (W 2).re ∧ (W 2).re < -(57 / 10) := by
        rw [hW2_re]
        have hx : -(78 / 10 : ℝ) < (z 2).re ∧ (z 2).re < -(77 / 10) :=
          ⟨by linarith only [hb2r.1], by linarith only [hb2r.2]⟩
        have h := s61_sub_two hx hu_im
        exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
      have h2i : -(41 / 10 : ℝ) < (W 2).im := by
        rw [hW2_im]; linarith only [hb2i.1, hu_re.1]
      rw [Complex.mul_im]
      exact s61_mul12_im_pos h1r h1i h2r ⟨h2i, h2neg⟩
  have h20 : |cutArg (W 2) + cutArg (W 0)| < Real.pi := by
    rw [add_comm]
    exact abs_cutArg_add_lt_pi_of_mul_re_pos hW0i_neg hW2r_neg hW2_abs h02_re
  refine ⟨hcut, ?_⟩
  rintro ((⟨_, h01_ang, r, hr, hpoly⟩ | ⟨_, h12_ang, _⟩) | ⟨_, h20_ang, _⟩)
  · have hPim_le : (W 0 * W 1).im ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have h01 := (abs_cutArg_add_lt_pi_of_im_neg hW0i_neg hW1i_neg).mpr hpos
      exact not_lt_of_ge h01_ang h01
    let S : ℂ := W 0 + W 1 - W 2
    let P : ℂ := W 0 * W 1
    set sr : ℝ := S.re
    set si : ℝ := S.im
    set pr : ℝ := P.re
    set pi : ℝ := P.im
    have him_eq : r * si + pi = 0 := by
      have hm := congrArg Complex.im hpoly
      rw [Complex.zero_im, kwPoly_im_eq] at hm
      have hsi_eq : si = (W 0).im + (W 1).im - (W 2).im := by simp [si, S]
      have hpi_eq : pi = (W 0).re * (W 1).im + (W 0).im * (W 1).re := by
        simp [pi, P, Complex.mul_im]
      rw [← hsi_eq, ← hpi_eq] at hm
      linarith only [hm]
    have hre_eq : r ^ 2 + sr * r + pr = 0 := by
      have hm := congrArg Complex.re hpoly
      rw [Complex.zero_re, kwPoly_re_eq] at hm
      have hsr_eq : sr = (W 0).re + (W 1).re - (W 2).re := by simp [sr, S]
      have hpr_eq : pr = (W 0).re * (W 1).re - (W 0).im * (W 1).im := by
        simp [pr, P, Complex.mul_re]
      rw [← hsr_eq, ← hpr_eq] at hm
      exact hm
    have hSim_nn : 0 ≤ si := by
      by_contra hneg
      push Not at hneg
      have : r * si < 0 := mul_neg_of_pos_of_neg hr hneg
      linarith
    have hPim_eq : pi = -r * si := by linarith
    have hres_eq : pi ^ 2 - pi * sr * si + pr * si ^ 2 = 0 := by
      calc pi ^ 2 - pi * sr * si + pr * si ^ 2
          = (-r * si) ^ 2 - (-r * si) * sr * si + pr * si ^ 2 := by rw [hPim_eq]
        _ = si ^ 2 * (r ^ 2 + sr * r + pr) := by ring
        _ = 0 := by rw [hre_eq, mul_zero]
    have hsr_expr : sr = (z 0).re + (z 1).re - (z 2).re +
        (1 / 5) * (u.re ^ 2 - u.im ^ 2) + 2 * u.im := by
      have hsr_eq : sr = (W 0).re + (W 1).re - (W 2).re := by simp [sr, S]
      rw [hsr_eq, hW0_re, hW1_re, hW2_re]
      ring
    have hpr_expr : pr = ((z 0).re + (1 / 10) * (u.re ^ 2 - u.im ^ 2)) *
          ((z 1).re + (1 / 10) * (u.re ^ 2 - u.im ^ 2)) -
        ((z 0).im + (1 / 5) * (u.re * u.im)) * ((z 1).im + (1 / 5) * (u.re * u.im)) := by
      have hpr_eq : pr = (W 0).re * (W 1).re - (W 0).im * (W 1).im := Complex.mul_re (W 0) (W 1)
      rw [hpr_eq, hW0_re, hW0_im, hW1_re, hW1_im]
    have hPim_expr : pi = (z 0).re * (z 1).im + (z 0).im * (z 1).re +
        (1 / 10) * (u.re ^ 2 - u.im ^ 2) * ((z 0).im + (z 1).im) +
        (1 / 5) * (u.re * u.im) * ((z 0).re + (z 1).re) +
        (1 / 25) * (u.re * u.im) * (u.re ^ 2 - u.im ^ 2) := by
      have hpi_eq : pi = (W 0).re * (W 1).im + (W 0).im * (W 1).re := Complex.mul_im (W 0) (W 1)
      rw [hpi_eq, hW0_re, hW0_im, hW1_re, hW1_im]
      exact s61_sphere_pim_expr (z 0).re (z 0).im (z 1).re (z 1).im
        (u.re ^ 2 - u.im ^ 2) (u.re * u.im)
    have hSim_expr : si = (z 0).im + (z 1).im - (z 2).im +
        (2 / 5) * (u.re * u.im) - 2 * u.re := by
      have hsi_eq : si = (W 0).im + (W 1).im - (W 2).im := by simp [si, S]
      rw [hsi_eq, hW0_im, hW1_im, hW2_im]
      ring
    exact s61_sphere_res_contra hres_eq hSim_nn hPim_le hb0r ⟨by linarith only [ht.1], ht.2⟩ hb0i
      hb1r hb1i hb2r hb2i hu_sq hu_re hu_im hxy hud hsr_expr hpr_expr hPim_expr hSim_expr
  · exact not_lt_of_ge h12_ang h12
  · exact not_lt_of_ge h20_ang h20

private lemma kwHartogsDisc_sphere_mem_KW {z : Fin 3 → ℂ} (hz : z ∈ kwTubeW)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    kwHartogsDisc z u ∈ kallenWightmanDomain3 := by
  let g : ℝ → Fin 3 → ℂ := fun θ => kwHartogsDisc z (Complex.exp ((θ : ℂ) * Complex.I))
  have hg_cont : Continuous g := by
    have hu_cont : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    refine continuous_pi fun k => ?_
    rcases s61_fin3_cases k with rfl | rfl | rfl
    · exact continuous_const.add (continuous_const.mul (hu_cont.pow 2))
    · exact continuous_const.add (continuous_const.mul (hu_cont.pow 2))
    · exact continuous_const.add (continuous_const.mul hu_cont)
  have hS_pre : IsPreconnected (g '' Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).image g hg_cont.continuousOn
  have hS_safe : g '' Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ kwSafeOpenSet3 := by
    rintro _ ⟨θ, _, rfl⟩
    refine kwHartogsDisc_sphere_mem_safe hz ?_
    rw [Metric.mem_sphere, dist_zero_right]
    exact Complex.norm_exp_ofReal_mul_I θ
  have hpi2_mem : g (Real.pi / 2) ∈ kallenWightmanDomain3 := by
    have hexp_I : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    change kwHartogsDisc z (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) ∈
      kallenWightmanDomain3
    rw [hexp_I]
    rcases kwTubeW_bounds hz with ⟨hb0r, ⟨t, ht, hb0i⟩, hb1r, hb1i, hb2r, hb2i⟩
    rw [abs_lt] at hb0r hb0i hb1r hb1i hb2r hb2i
    let W := kwHartogsDisc z Complex.I
    have hcut := kwHartogsDisc_u_ball_cut (kwTubeW_sub_kwDomU hz)
      (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_I]; norm_num)
    have hW0_re : (W 0).re = (z 0).re - 1 / 10 := by
      simp [W, kwHartogsDisc]; ring
    have hW0_im : (W 0).im = (z 0).im := by simp [W, kwHartogsDisc]
    have hW1_re : (W 1).re = (z 1).re - 1 / 10 := by
      simp [W, kwHartogsDisc]; ring
    have hW1_im : (W 1).im = (z 1).im := by simp [W, kwHartogsDisc]
    have hW2_re : (W 2).re = (z 2).re - 2 := by simp [W, kwHartogsDisc]; ring
    have hW2_im : (W 2).im = (z 2).im := by simp [W, kwHartogsDisc]
    have hW0i : (W 0).im < 0 := by linarith [hb0i.2, ht.2]
    have hW1i : (W 1).im < 0 := by linarith [hb1i.2]
    have hW1r : 0 < (W 1).re := by linarith [hb1r.1]
    have hW2r : (W 2).re < 0 := by linarith [hb2r.2]
    have hW2a : |(W 2).im| < -(W 2).re := by rw [abs_lt]; constructor <;> linarith
    have h01m : 0 < (W 0 * W 1).im := by
      rw [Complex.mul_im, hW0_re, hW0_im, hW1_re, hW1_im]
      nlinarith [hb0r.1, hb0r.2, hb0i.1, hb0i.2, ht.1, ht.2, hb1r.1, hb1r.2, hb1i.1, hb1i.2]
    have h02r : 0 < (W 0 * W 2).re := by
      rw [Complex.mul_re, hW0_re, hW0_im, hW2_re, hW2_im]
      nlinarith [hb0r.1, hb0r.2, hb0i.1, hb0i.2, ht.1, ht.2, hb2r.1, hb2r.2, hb2i.1, hb2i.2]
    have h01 := (abs_cutArg_add_lt_pi_of_im_neg hW0i hW1i).mpr h01m
    have h12 := abs_cutArg_add_lt_pi_of_im_neg_and_q4 hW1i hW2r hW2a fun h2neg => by
      rw [hW2_im] at h2neg
      rw [Complex.mul_im, hW1_re, hW1_im, hW2_re, hW2_im]
      exact s61_mul12_im_pos ⟨by linarith [hb1r.1], by linarith [hb1r.2]⟩
        ⟨by linarith [hb1i.1], by linarith [hb1i.2]⟩
        ⟨by linarith [hb2r.1], by linarith [hb2r.2]⟩ ⟨by linarith [hb2i.1], h2neg⟩
    have h20 : |cutArg (W 2) + cutArg (W 0)| < Real.pi := by
      rw [add_comm]
      exact abs_cutArg_add_lt_pi_of_mul_re_pos hW0i hW2r hW2a h02r
    apply kwSmallPairSumOpen3_subset_kallenWightmanDomain3
    refine ⟨hcut, fun a b hab => ?_⟩
    rcases s61_fin3_cases a with rfl | rfl | rfl <;>
      rcases s61_fin3_cases b with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact h01
    · rw [add_comm]; exact h20
    · rw [add_comm]; exact h01
    · exact (hab rfl).elim
    · exact h12
    · exact h20
    · rw [add_comm]; exact h12
    · exact (hab rfl).elim
  have hsub := isPreconnected_subset_kallenWightmanDomain3 hS_pre hS_safe
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩ hpi2_mem
  rw [Metric.mem_sphere, dist_zero_right] at hu
  have hre_bnd : u.re ∈ Set.Icc (-1 : ℝ) 1 := by
    have h := Complex.abs_re_le_norm u
    rw [hu, abs_le] at h
    exact h
  let θ := if 0 ≤ u.im then Real.arccos u.re else 2 * Real.pi - Real.arccos u.re
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp [θ]
    split_ifs
    · exact ⟨Real.arccos_nonneg _, le_trans (Real.arccos_le_pi _) (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Real.arccos_le_pi u.re, Real.pi_pos],
        by linarith [Real.arccos_nonneg u.re, Real.pi_pos]⟩
  have hu_eq : Complex.exp ((θ : ℂ) * Complex.I) = u := by
    have hns : u.re ^ 2 + u.im ^ 2 = 1 := by
      have h := (Complex.normSq_eq_norm_sq u).symm
      rw [Complex.normSq_apply, hu, one_pow] at h
      linarith [h]
    have hsin_sq : Real.sin (Real.arccos u.re) ^ 2 = u.im ^ 2 := by
      rw [Real.sin_arccos]
      have : (Real.sqrt (1 - u.re ^ 2)) ^ 2 = 1 - u.re ^ 2 :=
        Real.sq_sqrt (by nlinarith [hre_bnd.1, hre_bnd.2])
      linarith
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      dsimp [θ]
      split_ifs
      · exact Real.cos_arccos hre_bnd.1 hre_bnd.2
      · rw [Real.cos_two_pi_sub, Real.cos_arccos hre_bnd.1 hre_bnd.2]
    · rw [Complex.exp_ofReal_mul_I]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      dsimp [θ]
      split_ifs with him
      · have hsn : 0 ≤ Real.sin (Real.arccos u.re) := Real.sin_arccos _ ▸ Real.sqrt_nonneg _
        nlinarith [sq_nonneg (Real.sin (Real.arccos u.re) - u.im)]
      · push Not at him
        rw [Real.sin_two_pi_sub]
        have hsn : 0 ≤ Real.sin (Real.arccos u.re) := Real.sin_arccos _ ▸ Real.sqrt_nonneg _
        nlinarith [sq_nonneg (-Real.sin (Real.arccos u.re) - u.im)]
  rw [← hu_eq]
  exact hsub ⟨θ, hθ_mem, rfl⟩

private lemma kwTubeW_inter_safe_mem {W : Fin 3 → ℂ} (hW : W ∈ kwTubeW)
    (h12 : W ∉ kwSurface12) : W ∈ kwSafeOpenSet3 := by
  rcases kwTubeW_bounds hW with ⟨hb0r, ⟨t, ht, hb0i⟩, hb1r, hb1i, hb2r, hb2i⟩
  rw [abs_lt] at hb0r hb0i hb1r hb1i hb2r hb2i
  have hcut : W ∈ invariantCutDomain3 := kwDomU_sub_invariantCutDomain3 (kwTubeW_sub_kwDomU hW)
  have hW0i : (W 0).im < 0 := by linarith [hb0i.2, ht.2]
  have hW1i : (W 1).im < 0 := by linarith [hb1i.2]
  have hW1r : 0 < (W 1).re := by linarith [hb1r.1]
  have hW2r : (W 2).re < 0 := by linarith [hb2r.2]
  have hW2a : |(W 2).im| < -(W 2).re := by rw [abs_lt]; constructor <;> linarith
  have h02r : 0 < (W 0 * W 2).re := by
    rw [Complex.mul_re]
    nlinarith [hb0r.1, hb0r.2, hb0i.1, hb0i.2, ht.1, ht.2, hb2r.1, hb2r.2, hb2i.1, hb2i.2]
  have h12_ang : |cutArg (W 1) + cutArg (W 2)| < Real.pi :=
    abs_cutArg_add_lt_pi_of_im_neg_and_q4 hW1i hW2r hW2a fun h2neg => by
      rw [Complex.mul_im]
      exact s61_mul12_im_pos ⟨by linarith [hb1r.1], by linarith [hb1r.2]⟩
        ⟨by linarith [hb1i.1], by linarith [hb1i.2]⟩
        ⟨by linarith [hb2r.1], by linarith [hb2r.2]⟩ ⟨by linarith [hb2i.1], h2neg⟩
  have h20_ang : |cutArg (W 2) + cutArg (W 0)| < Real.pi := by
    rw [add_comm]
    exact abs_cutArg_add_lt_pi_of_mul_re_pos hW0i hW2r hW2a h02r
  refine ⟨hcut, ?_⟩
  rintro ((h_12 | ⟨_, h23_ang, _⟩) | ⟨_, h31_ang, _⟩)
  · exact h12 h_12
  · exact not_lt_of_ge h23_ang h12_ang
  · exact not_lt_of_ge h31_ang h20_ang

private lemma kwTubeW_top_mem_KW {W : Fin 3 → ℂ} (hW : W ∈ kwTubeW)
    (htop : -1 + 1 / 1000 ≤ (W 0).im) : W ∈ kallenWightmanDomain3 := by
  rcases kwTubeW_bounds hW with ⟨hb0r, ⟨t, ht, hb0i⟩, hb1r, hb1i, hb2r, hb2i⟩
  rw [abs_lt] at hb0r hb0i hb1r hb1i hb2r hb2i
  have h01m : 0 < (W 0 * W 1).im := by
    rw [Complex.mul_im]
    nlinarith [hb0r.1, hb0r.2, hb0i.2, ht.2, hb1r.1, hb1r.2, hb1i.1, hb1i.2]
  have hW0i : (W 0).im < 0 := by linarith [hb0i.2, ht.2]
  have hW1i : (W 1).im < 0 := by linarith [hb1i.2]
  have hW1r : 0 < (W 1).re := by linarith [hb1r.1]
  have hW2r : (W 2).re < 0 := by linarith [hb2r.2]
  have hW2a : |(W 2).im| < -(W 2).re := by rw [abs_lt]; constructor <;> linarith
  have h02r : 0 < (W 0 * W 2).re := by
    rw [Complex.mul_re]
    nlinarith [hb0r.1, hb0r.2, hb0i.1, hb0i.2, ht.1, ht.2, hb2r.1, hb2r.2, hb2i.1, hb2i.2]
  have h01 := (abs_cutArg_add_lt_pi_of_im_neg hW0i hW1i).mpr h01m
  have h12 := abs_cutArg_add_lt_pi_of_im_neg_and_q4 hW1i hW2r hW2a fun h2neg => by
    rw [Complex.mul_im]
    exact s61_mul12_im_pos ⟨by linarith [hb1r.1], by linarith [hb1r.2]⟩
      ⟨by linarith [hb1i.1], by linarith [hb1i.2]⟩
      ⟨by linarith [hb2r.1], by linarith [hb2r.2]⟩ ⟨by linarith [hb2i.1], h2neg⟩
  have h20 : |cutArg (W 2) + cutArg (W 0)| < Real.pi := by
    rw [add_comm]
    exact abs_cutArg_add_lt_pi_of_mul_re_pos hW0i hW2r hW2a h02r
  apply kwSmallPairSumOpen3_subset_kallenWightmanDomain3
  refine ⟨kwDomU_sub_invariantCutDomain3 (kwTubeW_sub_kwDomU hW), fun a b hab => ?_⟩
  rcases s61_fin3_cases a with rfl | rfl | rfl <;>
    rcases s61_fin3_cases b with rfl | rfl | rfl
  · exact (hab rfl).elim
  · exact h01
  · rw [add_comm]; exact h20
  · rw [add_comm]; exact h01
  · exact (hab rfl).elim
  · exact h12
  · exact h20
  · rw [add_comm]; exact h12
  · exact (hab rfl).elim

private lemma s61_quad_root_bounds {sr pr : ℝ}
    (hsr : 77 / 10 < sr ∧ sr < 78 / 10) (hpr : -201 / 100 < pr ∧ pr < -199 / 100) :
    let disc := sr ^ 2 - 4 * pr
    let r0 := (-sr + Real.sqrt disc) / 2
    r0 ^ 2 + sr * r0 + pr = 0 ∧ (1 / 5 < r0 ∧ r0 < 3 / 10) ∧
      ∀ r : ℝ, 0 < r → r ^ 2 + sr * r + pr = 0 → r = r0 := by
  intro disc r0
  have hdisc_pos : 0 ≤ disc := by dsimp [disc]; nlinarith [hsr.1, hpr.2]
  have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos
  have hr0_eq : r0 ^ 2 + sr * r0 + pr = 0 := by dsimp [r0, disc] at hsq ⊢; nlinarith [hsq]
  have h1 : (sr + 2 / 5) ^ 2 < disc := by dsimp [disc]; nlinarith [hsr.1, hsr.2, hpr.2]
  have h2 : disc < (sr + 3 / 5) ^ 2 := by dsimp [disc]; nlinarith [hsr.1, hsr.2, hpr.1]
  have hs1 : sr + 2 / 5 < Real.sqrt disc := by
    by_contra hle; push Not at hle
    have hsq_le : Real.sqrt disc ^ 2 ≤ (sr + 2 / 5) ^ 2 :=
      by nlinarith [hle, Real.sqrt_nonneg disc, hsr.1]
    linarith [h1, hsq, hsq_le]
  have hs2 : Real.sqrt disc < sr + 3 / 5 := by
    by_contra hle; push Not at hle
    have hsq_le : (sr + 3 / 5) ^ 2 ≤ Real.sqrt disc ^ 2 :=
      by nlinarith [hle, Real.sqrt_nonneg disc, hsr.1]
    linarith [h2, hsq, hsq_le]
  have hbnd : 1 / 5 < r0 ∧ r0 < 3 / 10 := by dsimp [r0]; constructor <;> linarith
  refine ⟨hr0_eq, hbnd, fun r hr hreq => ?_⟩
  have hfac : (r - r0) * (r + r0 + sr) = 0 := by nlinarith [hr0_eq, hreq]
  have hpos_sum : r + r0 + sr ≠ 0 := by linarith [hbnd.1, hsr.1]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos_sum)

private lemma kwTubeW_seg_mem {W_a W_b : Fin 3 → ℂ} (hWa : W_a ∈ kwTubeW) (hWb : W_b ∈ kwTubeW)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (1 - s) • W_a + s • W_b ∈ kwTubeW :=
  kwTubeW_convex hWa hWb (sub_nonneg.mpr hs.2) hs.1 (by ring)

private lemma kwTubeW_path_to_top {W W_m : Fin 3 → ℂ} {W0_hi : ℂ}
    (hW_tube : W ∈ kwTubeW) (hW_KW : W ∈ kallenWightmanDomain3)
    (hWm_tube : W_m ∈ kwTubeW)
    (hWm_safe : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • W + s • W_m ∈ kwSafeOpenSet3)
    (h_top_safe : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) • W_m + s • vec3 W0_hi (W_m 1) (W_m 2) ∈ kwSafeOpenSet3)
    (h_wtop_tube : vec3 W0_hi (W_m 1) (W_m 2) ∈
      { W' ∈ kwTubeW | -1 + 1 / 1000 ≤ (W' 0).im }) :
    ∃ W_t ∈ { W' ∈ kwTubeW | -1 + 1 / 1000 ≤ (W' 0).im },
      W_t ∈ connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W := by
  let W_t := vec3 W0_hi (W_m 1) (W_m 2)
  let γ₁ : ℝ → Fin 3 → ℂ := fun s => (1 - s) • W + s • W_m
  have hγ₁_cont : Continuous γ₁ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ₁_safe : γ₁ '' Set.Icc (0 : ℝ) 1 ⊆ kwSafeOpenSet3 := by
    rintro _ ⟨s, hs, rfl⟩; exact hWm_safe s hs
  have hγ₁_KW : γ₁ '' Set.Icc (0 : ℝ) 1 ⊆ kallenWightmanDomain3 :=
    isPreconnected_subset_kallenWightmanDomain3
      ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ₁ hγ₁_cont.continuousOn)
      hγ₁_safe ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ₁]⟩ hW_KW
  have hWm_KW : W_m ∈ kallenWightmanDomain3 :=
    hγ₁_KW ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ₁]⟩
  have hγ₁_S : γ₁ '' Set.Icc (0 : ℝ) 1 ⊆ kwTubeW ∩ kallenWightmanDomain3 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨kwTubeW_seg_mem hW_tube hWm_tube hs, hγ₁_KW ⟨s, hs, rfl⟩⟩
  have hWm_cc : W_m ∈ connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W :=
    ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ₁
      hγ₁_cont.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ₁]⟩ hγ₁_S ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ₁]⟩
  let γ₂ : ℝ → Fin 3 → ℂ := fun s => (1 - s) • W_m + s • W_t
  have hγ₂_cont : Continuous γ₂ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ₂_safe : γ₂ '' Set.Icc (0 : ℝ) 1 ⊆ kwSafeOpenSet3 := by
    rintro _ ⟨s, hs, rfl⟩; exact h_top_safe s hs
  have hγ₂_KW : γ₂ '' Set.Icc (0 : ℝ) 1 ⊆ kallenWightmanDomain3 :=
    isPreconnected_subset_kallenWightmanDomain3
      ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ₂ hγ₂_cont.continuousOn)
      hγ₂_safe ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ₂]⟩ hWm_KW
  have hγ₂_S : γ₂ '' Set.Icc (0 : ℝ) 1 ⊆ kwTubeW ∩ kallenWightmanDomain3 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨kwTubeW_seg_mem hWm_tube h_wtop_tube.1 hs, hγ₂_KW ⟨s, hs, rfl⟩⟩
  have hWt_cc : W_t ∈ connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W_m :=
    ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ₂
      hγ₂_cont.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ₂]⟩ hγ₂_S ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ₂]⟩
  rw [← connectedComponentIn_eq hWm_cc] at hWt_cc
  exact ⟨W_t, h_wtop_tube, hWt_cc⟩

private lemma kwTubeW_connect_top_neg_res {W : Fin 3 → ℂ} {r₀ : ℝ}
    (hW_tube : W ∈ kwTubeW) (hW_KW : W ∈ kallenWightmanDomain3)
    (hb0r : -(1 / 10000 : ℝ) < (W 0).re + 1 ∧ (W 0).re + 1 < 1 / 10000)
    (hb1i : -(1 / 10000 : ℝ) < (W 1).im + 1 ∧ (W 1).im + 1 < 1 / 10000)
    (hb2r : -(1 / 50 : ℝ) < (W 2).re + 31 / 4 ∧ (W 2).re + 31 / 4 < 1 / 50)
    (hb2i : -(1 / 50 : ℝ) < (W 2).im + 2 ∧ (W 2).im + 2 < 1 / 50)
    (htop : (W 0).im < -1 + 1 / 1000)
    (hr₀_bnd : 1 / 5 < r₀ ∧ r₀ < 3 / 10)
    (hr₀_unique : ∀ r : ℝ, 0 < r →
      r ^ 2 + (W 0 + W 1 - W 2).re * r + (W 0 * W 1).re = 0 → r = r₀)
    (hneg : r₀ * (W 0 + W 1 - W 2).im + (W 0 * W 1).im < 0) :
    ∃ W_t ∈ { W' ∈ kwTubeW | -1 + 1 / 1000 ≤ (W' 0).im },
      W_t ∈ connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W := by
  let W0_hi : ℂ := ((W 0).re : ℂ) - (1997 / 2000 : ℂ) * Complex.I
  have hW0_hi_tube : dist W0_hi (-1 - ((1 - (3 / 2000 : ℝ) : ℝ) : ℂ) * Complex.I) < 1 / 10000 := by
    have hdiff : W0_hi - (-1 - ((1 - (3 / 2000 : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((W 0).re + 1 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [W0_hi]
      · simp [W0_hi]; norm_num
    rw [Complex.dist_eq, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hb0r
  let y_hi : ℝ := max (W 2).im (-1985 / 1000)
  let W_m : Fin 3 → ℂ := vec3 (W 0) (W 1) ((W 2).re + (y_hi : ℂ) * Complex.I)
  have hy_bnd : |y_hi + 2| < 1 / 50 := by
    dsimp [y_hi]
    rcases max_cases (W 2).im (-1985 / 1000 : ℝ) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact abs_lt.mpr hb2i
    · rw [heq]; norm_num
  have hWm_tube : W_m ∈ kwTubeW := by
    refine ⟨by simpa [W_m] using hW_tube.1, hW_tube.2.1, ?_, ?_⟩
    · simpa [W_m] using abs_lt.mpr hb2r
    · simpa [W_m] using hy_bnd
  have hWm_im_ge : -1985 / 1000 ≤ (W_m 2).im := by simp [W_m, y_hi]
  have h_seg1_safe : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • W + s • W_m ∈ kwSafeOpenSet3 := by
    intro s hs
    let Q := (1 - s) • W + s • W_m
    have hQ_tube : Q ∈ kwTubeW := kwTubeW_seg_mem hW_tube hWm_tube hs
    refine kwTubeW_inter_safe_mem hQ_tube fun h12 => ?_
    rcases h12 with ⟨_, _, r, hr, hpoly⟩
    change kallenWightmanPoly (Q 0) (Q 1) (Q 2) r = 0 at hpoly
    have hQ0 : Q 0 = W 0 := by simp [Q, W_m]; ring
    have hQ1 : Q 1 = W 1 := by simp [Q, W_m]; ring
    have hQ2_re : (Q 2).re = (W 2).re := by simp [Q, W_m]; ring
    have hQ2_im : (Q 2).im = (W 2).im + s * (y_hi - (W 2).im) := by simp [Q, W_m]; ring
    have hre : r ^ 2 + (W 0 + W 1 - W 2).re * r + (W 0 * W 1).re = 0 := by
      have hm := congrArg Complex.re hpoly
      rw [Complex.zero_re, kwPoly_re_eq, hQ0, hQ1, hQ2_re] at hm
      have hSre : (W 0 + W 1 - W 2).re = (W 0).re + (W 1).re - (W 2).re := by
        rw [Complex.sub_re, Complex.add_re]
      have hPre : (W 0 * W 1).re = (W 0).re * (W 1).re - (W 0).im * (W 1).im :=
        Complex.mul_re (W 0) (W 1)
      rw [hSre, hPre]
      exact hm
    have hr_eq : r = r₀ := hr₀_unique r hr hre
    have him : r * ((W 0).im + (W 1).im - (Q 2).im) + (W 0 * W 1).im = 0 := by
      have hm := congrArg Complex.im hpoly
      rw [Complex.zero_im, kwPoly_im_eq, hQ0, hQ1, ← Complex.mul_im (W 0) (W 1)] at hm
      linarith only [hm]
    have hSim_eq : (W 0 + W 1 - W 2).im = (W 0).im + (W 1).im - (W 2).im := by
      rw [Complex.sub_im, Complex.add_im]
    rw [hr_eq, hQ2_im] at him
    have hle : y_hi ≥ (W 2).im := le_max_left _ _
    have hmul : 0 ≤ s * (y_hi - (W 2).im) := mul_nonneg hs.1 (sub_nonneg.mpr hle)
    nlinarith [hr₀_bnd.1, hneg, hSim_eq]
  have h_seg2_safe : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) • W_m + s • vec3 W0_hi (W_m 1) (W_m 2) ∈ kwSafeOpenSet3 := by
    intro s hs
    let Q := (1 - s) • W_m + s • vec3 W0_hi (W_m 1) (W_m 2)
    have hW_top_tube : vec3 W0_hi (W_m 1) (W_m 2) ∈ kwTubeW :=
      ⟨⟨3 / 2000, ⟨by norm_num, by norm_num⟩, hW0_hi_tube⟩, hWm_tube.2.1, hWm_tube.2.2⟩
    have hQ_tube : Q ∈ kwTubeW := kwTubeW_seg_mem hWm_tube hW_top_tube hs
    refine kwTubeW_inter_safe_mem hQ_tube fun h12 => ?_
    rcases h12 with ⟨_, h12_ang, r, hr, hpoly⟩
    change kallenWightmanPoly (Q 0) (Q 1) (Q 2) r = 0 at hpoly
    have hQ0_im : (Q 0).im = (W 0).im + s * (-(1997 / 2000 : ℝ) - (W 0).im) := by
      simp [Q, W_m, W0_hi]; ring
    have hQ1 : Q 1 = W 1 := by simp [Q, W_m]; ring
    have hQ2 : Q 2 = W_m 2 := by simp [Q, W_m]; ring
    have hQ0_im_le : (Q 0).im ≤ -1997 / 2000 := by rw [hQ0_im]; nlinarith [hs.1, hs.2]
    have hQ1_im_ub : (Q 1).im < -999 / 1000 := by rw [hQ1]; linarith [hb1i.2]
    have hQ1_im_neg : (Q 1).im < 0 := by linarith [hQ1_im_ub]
    have hSQ_im : ((Q 0).im + (Q 1).im - (Q 2).im) < 0 := by
      rw [hQ2]; linarith [hQ1_im_ub, hQ0_im_le, hWm_im_ge]
    have hPQ_im : (Q 0 * Q 1).im ≤ 0 := by
      by_contra hPpos'
      push Not at hPpos'
      have h01 := (abs_cutArg_add_lt_pi_of_im_neg (by linarith) hQ1_im_neg).mpr hPpos'
      exact not_lt_of_ge h12_ang h01
    have him : r * ((Q 0).im + (Q 1).im - (Q 2).im) + (Q 0 * Q 1).im = 0 := by
      have hm := congrArg Complex.im hpoly
      rw [Complex.zero_im, kwPoly_im_eq, ← Complex.mul_im (Q 0) (Q 1)] at hm
      linarith only [hm]
    nlinarith [mul_neg_of_pos_of_neg hr hSQ_im]
  exact kwTubeW_path_to_top hW_tube hW_KW hWm_tube h_seg1_safe h_seg2_safe
    ⟨⟨⟨3 / 2000, ⟨by norm_num, by norm_num⟩, hW0_hi_tube⟩, hWm_tube.2.1, hWm_tube.2.2⟩,
      by simp [W0_hi]; norm_num⟩

private lemma s61_pos_res_quad {r sr pr : ℝ}
    (hr : 0 < r) (hr_lt : r < 1 / 10) (hsr : sr < 78 / 10) (hpr : pr < -199 / 100) :
    r ^ 2 + sr * r + pr < 0 := by
  nlinarith [sq_nonneg r]

private lemma s61_pos_res_pq (w0r q0i w1r w1i : ℝ)
    (hw0r : -(1 / 10000 : ℝ) < w0r + 1 ∧ w0r + 1 < 1 / 10000)
    (hq0i : -1 - 6 / 10000 < q0i ∧ q0i ≤ -1997 / 2000)
    (hw1r : -(1 / 10000 : ℝ) < w1r - 1 ∧ w1r - 1 < 1 / 10000)
    (hw1i : -(1 / 10000 : ℝ) < w1i + 1 ∧ w1i + 1 < 1 / 10000) :
    -1 / 1000 < w0r * w1i + q0i * w1r ∧ w0r * w1r - q0i * w1i < -199 / 100 := by
  constructor <;> nlinarith [hw0r.1, hw0r.2, hq0i.1, hq0i.2, hw1r.1, hw1r.2, hw1i.1, hw1i.2]

private lemma kwTubeW_connect_top_pos_res {W : Fin 3 → ℂ} {t r₀ : ℝ}
    (hW_tube : W ∈ kwTubeW) (hW_KW : W ∈ kallenWightmanDomain3)
    (ht : t ∈ Set.Ioo (-1 / 2000 : ℝ) (11 / 20))
    (hb0r : -(1 / 10000 : ℝ) < (W 0).re + 1 ∧ (W 0).re + 1 < 1 / 10000)
    (hb0i : -(1 / 10000 : ℝ) < (W 0).im + (1 - t) ∧ (W 0).im + (1 - t) < 1 / 10000)
    (hb1r : -(1 / 10000 : ℝ) < (W 1).re - 1 ∧ (W 1).re - 1 < 1 / 10000)
    (hb1i : -(1 / 10000 : ℝ) < (W 1).im + 1 ∧ (W 1).im + 1 < 1 / 10000)
    (hb2r : -(1 / 50 : ℝ) < (W 2).re + 31 / 4 ∧ (W 2).re + 31 / 4 < 1 / 50)
    (hb2i : -(1 / 50 : ℝ) < (W 2).im + 2 ∧ (W 2).im + 2 < 1 / 50)
    (htop : (W 0).im < -1 + 1 / 1000)
    (hr₀_bnd : 1 / 5 < r₀ ∧ r₀ < 3 / 10)
    (hr₀_unique : ∀ r : ℝ, 0 < r →
      r ^ 2 + (W 0 + W 1 - W 2).re * r + (W 0 * W 1).re = 0 → r = r₀)
    (hpos : 0 < r₀ * (W 0 + W 1 - W 2).im + (W 0 * W 1).im) :
    ∃ W_t ∈ { W' ∈ kwTubeW | -1 + 1 / 1000 ≤ (W' 0).im },
      W_t ∈ connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W := by
  let W0_hi : ℂ := ((W 0).re : ℂ) - (1997 / 2000 : ℂ) * Complex.I
  have hW0_hi_tube : dist W0_hi (-1 - ((1 - (3 / 2000 : ℝ) : ℝ) : ℂ) * Complex.I) < 1 / 10000 := by
    have hdiff : W0_hi - (-1 - ((1 - (3 / 2000 : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((W 0).re + 1 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [W0_hi]
      · simp [W0_hi]; norm_num
    rw [Complex.dist_eq, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact hb0r
  let y_lo : ℝ := min (W 2).im (-2015 / 1000)
  let W_m : Fin 3 → ℂ := vec3 (W 0) (W 1) ((W 2).re + (y_lo : ℂ) * Complex.I)
  have hy_bnd : |y_lo + 2| < 1 / 50 := by
    dsimp [y_lo]
    rcases min_cases (W 2).im (-2015 / 1000 : ℝ) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; exact abs_lt.mpr hb2i
    · rw [heq]; norm_num
  have hWm_tube : W_m ∈ kwTubeW := by
    refine ⟨by simpa [W_m] using hW_tube.1, hW_tube.2.1, ?_, ?_⟩
    · simpa [W_m] using abs_lt.mpr hb2r
    · simpa [W_m] using hy_bnd
  have hWm_im_le : (W_m 2).im ≤ -2015 / 1000 := by simp [W_m, y_lo]
  have h_seg1_safe : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • W + s • W_m ∈ kwSafeOpenSet3 := by
    intro s hs
    let Q := (1 - s) • W + s • W_m
    have hQ_tube : Q ∈ kwTubeW := kwTubeW_seg_mem hW_tube hWm_tube hs
    refine kwTubeW_inter_safe_mem hQ_tube fun h12 => ?_
    rcases h12 with ⟨_, _, r, hr, hpoly⟩
    change kallenWightmanPoly (Q 0) (Q 1) (Q 2) r = 0 at hpoly
    have hQ0 : Q 0 = W 0 := by simp [Q, W_m]; ring
    have hQ1 : Q 1 = W 1 := by simp [Q, W_m]; ring
    have hQ2_re : (Q 2).re = (W 2).re := by simp [Q, W_m]; ring
    have hQ2_im : (Q 2).im = (W 2).im + s * (y_lo - (W 2).im) := by simp [Q, W_m]; ring
    have hre : r ^ 2 + (W 0 + W 1 - W 2).re * r + (W 0 * W 1).re = 0 := by
      have hm := congrArg Complex.re hpoly
      rw [Complex.zero_re, kwPoly_re_eq, hQ0, hQ1, hQ2_re] at hm
      have hSre : (W 0 + W 1 - W 2).re = (W 0).re + (W 1).re - (W 2).re := by
        rw [Complex.sub_re, Complex.add_re]
      have hPre : (W 0 * W 1).re = (W 0).re * (W 1).re - (W 0).im * (W 1).im :=
        Complex.mul_re (W 0) (W 1)
      rw [hSre, hPre]
      exact hm
    have hr_eq : r = r₀ := hr₀_unique r hr hre
    have him : r * ((W 0).im + (W 1).im - (Q 2).im) + (W 0 * W 1).im = 0 := by
      have hm := congrArg Complex.im hpoly
      rw [Complex.zero_im, kwPoly_im_eq, hQ0, hQ1, ← Complex.mul_im (W 0) (W 1)] at hm
      linarith only [hm]
    have hSim_eq : (W 0 + W 1 - W 2).im = (W 0).im + (W 1).im - (W 2).im := by
      rw [Complex.sub_im, Complex.add_im]
    rw [hr_eq, hQ2_im] at him
    have hle : y_lo ≤ (W 2).im := min_le_left _ _
    have hmul : s * (y_lo - (W 2).im) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs.1 (sub_nonpos.mpr hle)
    nlinarith [hr₀_bnd.1, hpos, hSim_eq]
  have h_seg2_safe : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) • W_m + s • vec3 W0_hi (W_m 1) (W_m 2) ∈ kwSafeOpenSet3 := by
    intro s hs
    let Q := (1 - s) • W_m + s • vec3 W0_hi (W_m 1) (W_m 2)
    have hW_top_tube : vec3 W0_hi (W_m 1) (W_m 2) ∈ kwTubeW :=
      ⟨⟨3 / 2000, ⟨by norm_num, by norm_num⟩, hW0_hi_tube⟩, hWm_tube.2.1, hWm_tube.2.2⟩
    have hQ_tube : Q ∈ kwTubeW := kwTubeW_seg_mem hWm_tube hW_top_tube hs
    refine kwTubeW_inter_safe_mem hQ_tube fun h12 => ?_
    rcases h12 with ⟨_, h12_ang, r, hr, hpoly⟩
    change kallenWightmanPoly (Q 0) (Q 1) (Q 2) r = 0 at hpoly
    have hQ0_re : (Q 0).re = (W 0).re := by simp [Q, W_m, W0_hi]; ring
    have hQ0_im : (Q 0).im = (W 0).im + s * (-(1997 / 2000 : ℝ) - (W 0).im) := by
      simp [Q, W_m, W0_hi]; ring
    have hQ1 : Q 1 = W 1 := by simp [Q, W_m]; ring
    have hQ2 : Q 2 = W_m 2 := by simp [Q, W_m]; ring
    have hQ2_re : (Q 2).re = (W 2).re := by rw [hQ2]; simp [W_m]
    have hQ0_im_bnd : -1 - 6 / 10000 < (Q 0).im ∧ (Q 0).im ≤ -1997 / 2000 := by
      rw [hQ0_im]; constructor <;> nlinarith [hs.1, hs.2, hb0i.1, ht.1]
    have hQ1_im_neg : (Q 1).im < 0 := by rw [hQ1]; linarith [hb1i.2]
    have hSQ_im : 13 / 1000 < (Q 0).im + (Q 1).im - (Q 2).im := by
      rw [hQ1, hQ2]; linarith [hb1i.1, hWm_im_le, hQ0_im_bnd.1]
    have hpq := s61_pos_res_pq (W 0).re (Q 0).im (W 1).re (W 1).im hb0r hQ0_im_bnd hb1r hb1i
    have hPQ_im : -1 / 1000 < (Q 0 * Q 1).im ∧ (Q 0 * Q 1).im ≤ 0 := by
      constructor
      · rw [Complex.mul_im, hQ0_re, hQ1]; exact hpq.1
      · by_contra hPpos'
        push Not at hPpos'
        have h01 := (abs_cutArg_add_lt_pi_of_im_neg
          (by linarith [hQ0_im_bnd.2]) hQ1_im_neg).mpr hPpos'
        exact not_lt_of_ge h12_ang h01
    have him : r * ((Q 0).im + (Q 1).im - (Q 2).im) + (Q 0 * Q 1).im = 0 := by
      have hm := congrArg Complex.im hpoly
      rw [Complex.zero_im, kwPoly_im_eq, ← Complex.mul_im (Q 0) (Q 1)] at hm
      linarith only [hm]
    have hr_lt : r < 1 / 10 := by nlinarith [hr, hSQ_im, hPQ_im.1]
    have hre : r ^ 2 + ((Q 0).re + (Q 1).re - (Q 2).re) * r + (Q 0 * Q 1).re = 0 := by
      have hm := congrArg Complex.re hpoly
      rw [Complex.zero_re, kwPoly_re_eq, ← Complex.mul_re (Q 0) (Q 1)] at hm
      exact hm
    have hSQ_re : 77 / 10 < (Q 0).re + (Q 1).re - (Q 2).re ∧
        (Q 0).re + (Q 1).re - (Q 2).re < 78 / 10 := by
      rw [hQ0_re, hQ1, hQ2_re]
      constructor <;> linarith [hb0r.1, hb0r.2, hb1r.1, hb1r.2, hb2r.1, hb2r.2]
    have hPQ_re : (Q 0 * Q 1).re < -199 / 100 := by
      rw [Complex.mul_re, hQ0_re, hQ1]; exact hpq.2
    exact absurd hre (s61_pos_res_quad hr hr_lt hSQ_re.2 hPQ_re).ne
  exact kwTubeW_path_to_top hW_tube hW_KW hWm_tube h_seg1_safe h_seg2_safe
    ⟨⟨⟨3 / 2000, ⟨by norm_num, by norm_num⟩, hW0_hi_tube⟩, hWm_tube.2.1, hWm_tube.2.2⟩,
      by simp [W0_hi]; norm_num⟩

private lemma kwTubeW_connect_top_of_Pim_nonpos {W : Fin 3 → ℂ}
    (hW_tube : W ∈ kwTubeW) (hW_KW : W ∈ kallenWightmanDomain3)
    (htop : (W 0).im < -1 + 1 / 1000) (hPpos : (W 0 * W 1).im ≤ 0) :
    ∃ W_t ∈ { W' ∈ kwTubeW | -1 + 1 / 1000 ≤ (W' 0).im },
      W_t ∈ connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W := by
  rcases kwTubeW_bounds hW_tube with ⟨hb0r, ⟨t, ht, hb0i⟩, hb1r, hb1i, hb2r, hb2i⟩
  rw [abs_lt] at hb0r hb0i hb1r hb1i hb2r hb2i
  have ht_lt : t < 11 / 10000 := by linarith
  let S : ℂ := W 0 + W 1 - W 2
  let P : ℂ := W 0 * W 1
  have hSre : 77 / 10 < S.re ∧ S.re < 78 / 10 := by
    change ((W 0 + W 1) - W 2).re > _ ∧ _
    rw [Complex.sub_re, Complex.add_re]
    constructor <;> linarith only [hb0r.1, hb0r.2, hb1r.1, hb1r.2, hb2r.1, hb2r.2]
  have hPre_eq : P.re = (W 0).re * (W 1).re - (W 0).im * (W 1).im := Complex.mul_re (W 0) (W 1)
  have ha0 : -(10001 / 10000 : ℝ) < (W 0).re ∧ (W 0).re < -(9999 / 10000) :=
    ⟨by linarith only [hb0r.1], by linarith only [hb0r.2]⟩
  have hb0_p : -(10006 / 10000 : ℝ) < (W 0).im ∧ (W 0).im < -(9988 / 10000) :=
    ⟨by linarith only [hb0i.1, ht.1], by linarith only [hb0i.2, ht_lt]⟩
  have ha1 : (9999 / 10000 : ℝ) < (W 1).re ∧ (W 1).re < 10001 / 10000 :=
    ⟨by linarith only [hb1r.1], by linarith only [hb1r.2]⟩
  have hb1_p : -(10001 / 10000 : ℝ) < (W 1).im ∧ (W 1).im < -(9999 / 10000) :=
    ⟨by linarith only [hb1i.1], by linarith only [hb1i.2]⟩
  have hPre : -201 / 100 < P.re ∧ P.re < -199 / 100 := by
    rw [hPre_eq]; exact (s61_tubeW_Pre_Pim ha0 hb0_p ha1 hb1_p).1
  set sr : ℝ := S.re
  set pr : ℝ := P.re
  have hquad := s61_quad_root_bounds hSre hPre
  set r₀ : ℝ := (-sr + Real.sqrt (sr ^ 2 - 4 * pr)) / 2
  have h_no_r0_eq : r₀ * S.im + P.im ≠ 0 := by
    intro heq0
    have h12 : W ∈ kwSurface12 := by
      refine ⟨kallenWightmanDomain3_subset_invariantCutDomain3 hW_KW, ?_, r₀,
        lt_trans (by norm_num : (0 : ℝ) < 1 / 5) hquad.2.1.1, ?_⟩
      · by_contra hlt
        push Not at hlt
        exact absurd ((abs_cutArg_add_lt_pi_of_im_neg (by linarith [ht.2]) (by linarith)).mp hlt)
          (not_lt_of_ge hPpos)
      · apply Complex.ext
        · rw [Complex.zero_re, kwPoly_re_eq]
          have hSre_eq : S.re = (W 0).re + (W 1).re - (W 2).re := by simp [S]
          have hPre_eq' : P.re = (W 0).re * (W 1).re - (W 0).im * (W 1).im :=
            Complex.mul_re (W 0) (W 1)
          rw [← hSre_eq, ← hPre_eq']
          exact hquad.1
        · rw [Complex.zero_im, kwPoly_im_eq]
          have hSim_eq : S.im = (W 0).im + (W 1).im - (W 2).im := by simp [S]
          have hPim_eq' : P.im = (W 0).re * (W 1).im + (W 0).im * (W 1).re :=
            Complex.mul_im (W 0) (W 1)
          rw [← hSim_eq, ← hPim_eq']
          linarith only [heq0]
    exact (kallenWightmanDomain3_subset_kwSafeOpenSet3 hW_KW).2 (Or.inl (Or.inl h12))
  rcases lt_or_gt_of_ne h_no_r0_eq with hneg | hpos
  · exact kwTubeW_connect_top_neg_res hW_tube hW_KW hb0r hb1i hb2r hb2i htop
      hquad.2.1 hquad.2.2 hneg
  · exact kwTubeW_connect_top_pos_res hW_tube hW_KW ht hb0r hb0i hb1r hb1i hb2r hb2i htop
      hquad.2.1 hquad.2.2 hpos

private lemma kwTubeW_inter_KW_preconnected :
    IsPreconnected (kwTubeW ∩ kallenWightmanDomain3) := by
  let U_top : Set (Fin 3 → ℂ) := { W ∈ kwTubeW | -1 + 1 / 1000 ≤ (W 0).im }
  have hU_top_conv : Convex ℝ U_top := by
    intro W₁ h₁ W₂ h₂ a b ha hb hab
    refine ⟨kwTubeW_convex h₁.1 h₂.1 ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    nlinarith [h₁.2, h₂.2]
  have hU_top_sub : U_top ⊆ kwTubeW ∩ kallenWightmanDomain3 :=
    fun W hW => ⟨hW.1, kwTubeW_top_mem_KW hW.1 hW.2⟩
  let W_star : Fin 3 → ℂ := kwSlide (1 / 2)
  have hW_star_top : W_star ∈ U_top := by
    refine ⟨kwBaseB0_sub_kwTubeW ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [W_star, kwSlide, Complex.dist_eq]; ring_nf; simp
    · simp [W_star, kwSlide]
    · simp [W_star, kwSlide]
    · simp [W_star, kwSlide]
    · simp [W_star, kwSlide]; norm_num
  have hU_in_cc : U_top ⊆ connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W_star :=
    hU_top_conv.isPreconnected.subset_connectedComponentIn hW_star_top hU_top_sub
  have h_connect_top : ∀ W ∈ kwTubeW ∩ kallenWightmanDomain3,
      ∃ W_t ∈ U_top, W_t ∈ connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W := by
    intro W ⟨hW_tube, hW_KW⟩
    by_cases htop : -1 + 1 / 1000 ≤ (W 0).im
    · exact ⟨W, ⟨hW_tube, htop⟩, mem_connectedComponentIn ⟨hW_tube, hW_KW⟩⟩
    push Not at htop
    rcases kwTubeW_bounds hW_tube with ⟨hb0r, ⟨t, ht, hb0i⟩, hb1r, hb1i, hb2r, hb2i⟩
    rw [abs_lt] at hb0r hb0i hb1r hb1i hb2r hb2i
    let W0_hi : ℂ := ((W 0).re : ℂ) - (1997 / 2000 : ℂ) * Complex.I
    have hW0_hi_tube :
        dist W0_hi (-1 - ((1 - (3 / 2000 : ℝ) : ℝ) : ℂ) * Complex.I) < 1 / 10000 := by
      have hdiff : W0_hi - (-1 - ((1 - (3 / 2000 : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((W 0).re + 1 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [W0_hi]
        · simp [W0_hi]; norm_num
      rw [Complex.dist_eq, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact hb0r
    have hseg_tube : ∀ {W_a W_b : Fin 3 → ℂ}, W_a ∈ kwTubeW → W_b ∈ kwTubeW →
        ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • W_a + s • W_b ∈ kwTubeW := fun hWa hWb s hs =>
      kwTubeW_convex hWa hWb (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have h_no12_of_Pim_pos : ∀ {W' : Fin 3 → ℂ}, W' ∈ kwTubeW → 0 < (W' 0 * W' 1).im →
        W' ∉ kwSurface12 := by
      intro W' hW' hpos h12
      rcases kwTubeW_bounds hW' with ⟨_, ⟨t', ht', hb0i'⟩, _, hb1i', _, _⟩
      rw [abs_lt] at hb0i' hb1i'
      have hlt := (abs_cutArg_add_lt_pi_of_im_neg (by linarith [ht'.2]) (by linarith)).mpr hpos
      exact not_lt_of_ge h12.2.1 hlt
    by_cases hPpos : 0 < (W 0 * W 1).im
    · let W_t := vec3 W0_hi (W 1) (W 2)
      have hWt_tube : W_t ∈ kwTubeW :=
        ⟨⟨3 / 2000, ⟨by norm_num, by norm_num⟩, hW0_hi_tube⟩, hW_tube.2.1, hW_tube.2.2⟩
      have hWt_top : W_t ∈ U_top := ⟨hWt_tube, by simp [W_t, W0_hi]; norm_num⟩
      let γ : ℝ → Fin 3 → ℂ := fun s => (1 - s) • W + s • W_t
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hγ_safe : γ '' Set.Icc (0 : ℝ) 1 ⊆ kwSafeOpenSet3 := by
        rintro _ ⟨s, hs, rfl⟩
        let Q := (1 - s) • W + s • W_t
        have hQ_tube : Q ∈ kwTubeW := hseg_tube hW_tube hWt_tube s hs
        refine kwTubeW_inter_safe_mem hQ_tube (h_no12_of_Pim_pos hQ_tube ?_)
        have hQ0_re : (Q 0).re = (W 0).re := by dsimp [Q, W_t, W0_hi]; simp; ring
        have hQ0_im : (Q 0).im = (W 0).im + s * (-(1997 / 2000 : ℝ) - (W 0).im) := by
          dsimp [Q, W_t, W0_hi]; simp; ring
        have hQ1_re : (Q 1).re = (W 1).re := by dsimp [Q, W_t]; simp; ring
        have hQ1_im : (Q 1).im = (W 1).im := by dsimp [Q, W_t]; simp; ring
        have hinc : 0 ≤ -(1997 / 2000 : ℝ) - (W 0).im := by linarith
        have hw1r : 0 < (W 1).re := by linarith [hb1r.1]
        have hmul : (Q 0 * Q 1).im = (Q 0).re * (Q 1).im + (Q 0).im * (Q 1).re :=
          Complex.mul_im (Q 0) (Q 1)
        rw [hmul, hQ0_re, hQ0_im, hQ1_re, hQ1_im]
        have hWim : (W 0 * W 1).im = (W 0).re * (W 1).im + (W 0).im * (W 1).re :=
          Complex.mul_im (W 0) (W 1)
        have hadd : (W 0).re * (W 1).im + ((W 0).im + s * (-(1997 / 2000 : ℝ) - (W 0).im)) *
              (W 1).re =
            (W 0 * W 1).im + s * (-(1997 / 2000 : ℝ) - (W 0).im) * (W 1).re := by
          rw [hWim]; ring
        have hnonneg : 0 ≤ s * (-(1997 / 2000 : ℝ) - (W 0).im) * (W 1).re :=
          mul_nonneg (mul_nonneg hs.1 hinc) hw1r.le
        linarith [hadd, hnonneg, hPpos]
      have hγ_KW : γ '' Set.Icc (0 : ℝ) 1 ⊆ kallenWightmanDomain3 :=
        isPreconnected_subset_kallenWightmanDomain3
          ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ hγ_cont.continuousOn)
          hγ_safe ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩ hW_KW
      have hγ_S : γ '' Set.Icc (0 : ℝ) 1 ⊆ kwTubeW ∩ kallenWightmanDomain3 := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨hseg_tube hW_tube hWt_tube s hs, hγ_KW ⟨s, hs, rfl⟩⟩
      exact ⟨W_t, hWt_top,
        ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ
          hγ_cont.continuousOn).subset_connectedComponentIn
          ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩ hγ_S ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩⟩
    · push Not at hPpos
      exact kwTubeW_connect_top_of_Pim_nonpos hW_tube hW_KW htop hPpos
  have hS_sub : kwTubeW ∩ kallenWightmanDomain3 ⊆
      connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W_star := by
    intro W hW
    obtain ⟨Wt, hWt_top, hWt_cc⟩ := h_connect_top W hW
    have h_st := hU_in_cc hWt_top
    have h1 : connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W =
        connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W_star :=
      (connectedComponentIn_eq hWt_cc).trans (connectedComponentIn_eq h_st).symm
    rw [← h1]
    exact mem_connectedComponentIn hW
  have h_eq : kwTubeW ∩ kallenWightmanDomain3 =
      connectedComponentIn (kwTubeW ∩ kallenWightmanDomain3) W_star :=
    Set.Subset.antisymm hS_sub (connectedComponentIn_subset _ _)
  rw [h_eq]
  exact isPreconnected_connectedComponentIn

theorem not_isDomainOfHolomorphyC_kallenWightmanDomain3 :
    ¬ IsDomainOfHolomorphyC kallenWightmanDomain3 := by
  have h_ext := isHolomorphicExtensionDomainC_union_of_hartogsDiscOn
    isOpen_kallenWightmanDomain3 isConnected_kallenWightmanDomain3
    kwTubeW_open kwTubeW_connected kwTubeW_inter_KW_preconnected
    kwBaseB0_open kwBaseB0_ne (fun W hB => ⟨kwBaseB0_sub_kwTubeW hB, by
      have heq : kwHartogsDisc W 0 = W := by
        ext k; rcases s61_fin3_cases k with rfl | rfl | rfl <;> simp [kwHartogsDisc]
      rw [← heq]
      exact kwHartogsDisc_base_mem_KW hB (Metric.mem_closedBall_self zero_le_one)⟩)
    kwDomU_open Metric.isOpen_ball kwTubeW_sub_kwDomU
    (fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; linarith)
    kwHartogsDisc_contDiffOn
    (fun z _ => by ext k; rcases s61_fin3_cases k with rfl | rfl | rfl <;> simp [kwHartogsDisc])
    (fun z hz u hu => kwHartogsDisc_sphere_mem_KW hz hu)
    (fun z hz u hu => kwHartogsDisc_base_mem_KW hz hu)
  intro h_hol
  have h_eq := h_hol.2.2 (kallenWightmanDomain3 ∪ kwTubeW) h_ext
  have h_mem : kwEdgeWitness3 ∈ kallenWightmanDomain3 := by
    have h_u : kwEdgeWitness3 ∈ kallenWightmanDomain3 ∪ kwTubeW := Or.inr kwEdgeWitness3_mem_kwTubeW
    rwa [← h_eq]
  exact kwEdgeWitness3_notMem_kallenWightmanDomain3 h_mem

theorem not_isDomainOfHolomorphy_kallenWightmanLift3 :
    ¬ IsDomainOfHolomorphy kallenWightmanLift3 := by
  change ¬ IsDomainOfHolomorphy (invariantMap3 ⁻¹' kallenWightmanDomain3)
  exact not_isDomainOfHolomorphy_preimage_invariantMap3_of_hartogs
    isOpen_kallenWightmanDomain3 isConnected_kallenWightmanDomain3
    kallenWightmanDomain3_subset_invariantCutDomain3
    kwTubeW_open kwTubeW_connected kwTubeW_inter_KW_preconnected
    kwBaseB0_open kwBaseB0_ne (fun W hB => ⟨kwBaseB0_sub_kwTubeW hB, by
      have heq : kwHartogsDisc W 0 = W := by
        ext k; rcases s61_fin3_cases k with rfl | rfl | rfl <;> simp [kwHartogsDisc]
      rw [← heq]
      exact kwHartogsDisc_base_mem_KW hB (Metric.mem_closedBall_self zero_le_one)⟩)
    kwDomU_open Metric.isOpen_ball kwTubeW_sub_kwDomU kwDomU_sub_invariantCutDomain3
    (fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; linarith)
    kwHartogsDisc_contDiffOn
    (fun z hz u hu => kwHartogsDisc_u_ball_cut hz hu)
    (fun z _ => by ext k; rcases s61_fin3_cases k with rfl | rfl | rfl <;> simp [kwHartogsDisc])
    (fun z hz u hu => kwHartogsDisc_sphere_mem_KW hz hu)
    (fun z hz u hu => kwHartogsDisc_base_mem_KW hz hu)
    ⟨kwEdgeWitness3_mem_kwTubeW, kwEdgeWitness3_notMem_kallenWightmanDomain3⟩

lemma s61_exp_bound_3 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6)‖ ≤ ‖z‖ ^ 4 * (5 / 96) := by
  have h := Complex.exp_bound hz (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, z ^ m / (m.factorial : ℂ)) =
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul]
    ring
  have hc : ((Nat.succ 4 : ℕ) : ℝ) * (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℕ))⁻¹ = 5 / 96 := by
    norm_num [Nat.factorial]
  rw [hsum, hc] at h
  exact h

lemma s61_exp_bound_1 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ + (3 / 4) * ‖z‖ ^ 2 := by
  have h := Complex.exp_bound hz (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) = 1 + z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
  have hc : ((Nat.succ 2 : ℕ) : ℝ) * (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℕ))⁻¹ = 3 / 4 := by
    norm_num [Nat.factorial]
  rw [hsum, hc] at h
  have htri : ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z - (1 + z)‖ + ‖z‖ := by
    calc ‖Complex.exp z - 1‖ = ‖(Complex.exp z - (1 + z)) + z‖ := by ring_nf
      _ ≤ ‖Complex.exp z - (1 + z)‖ + ‖z‖ := norm_add_le _ _
  linarith

def pierceWitness3 : Fin 3 → ℂ :=
  vec3 (3 - 4 * Complex.I) (3 - 4 * Complex.I) (329 / 60 - 18 * Complex.I)

def pierceCenterLog : Fin 3 → ℂ :=
  invLogMap3 pierceWitness3

def pierceVLog : Fin 3 → ℂ :=
  vec3 (1 / 10 - (1 / 2 : ℂ) * Complex.I) (-(1 / 10 : ℂ) + (9 / 20 : ℂ) * Complex.I)
    (-(1 / 10 : ℂ) + (1 / 20 : ℂ) * Complex.I)

def pierceSlideDirLog : Fin 3 → ℂ :=
  vec3 (-(1 / 4 : ℂ) * Complex.I) (-(1 / 4 : ℂ) * Complex.I) (-(1 / 4 : ℂ) * Complex.I)

def pierceSlideLog (t : ℝ) : Fin 3 → ℂ :=
  fun k => pierceCenterLog k + (t : ℂ) * pierceSlideDirLog k

def stage61LogTube3 : Set (Fin 3 → ℂ) :=
  { Z | ∃ t ∈ Set.Ioo (-1 / 500 : ℝ) 1, ∀ k : Fin 3, dist (Z k) (pierceSlideLog t k) < 1 / 5000 }

def stage61LogBaseB0 : Set (Fin 3 → ℂ) :=
  { Z | ∃ t ∈ Set.Ioo (3 / 10 : ℝ) (9 / 10),
    ∀ k : Fin 3, dist (Z k) (pierceSlideLog t k) < 1 / 5000 }

def stage61PierceTube3 : Set (Fin 3 → ℂ) :=
  invExpMap3 '' stage61LogTube3

def stage61BaseB0 : Set (Fin 3 → ℂ) :=
  invExpMap3 '' stage61LogBaseB0

def pierceHartogsDisc (W : Fin 3 → ℂ) (u : ℂ) : Fin 3 → ℂ :=
  invExpMap3 (fun k => invLogMap3 W k + u * pierceVLog k)

def stage61DomU : Set (Fin 3 → ℂ) :=
  invExpMap3 '' { Z | ∃ t ∈ Set.Ioo (-1 / 250 : ℝ) (11 / 10),
    ∀ k : Fin 3, dist (Z k) (pierceSlideLog t k) < 1 / 2500 }

def stage61Tube0 : Set (Fin 3 → ℂ) :=
  stage61PierceTube3

def stage61Tube1 : Set (Fin 3 → ℂ) :=
  permInv3 (Equiv.swap 1 2) '' stage61PierceTube3

def stage61Tube2 : Set (Fin 3 → ℂ) :=
  permInv3 (Equiv.swap 0 1) '' stage61PierceTube3

def stage61InvExtDomain3 : Set (Fin 3 → ℂ) :=
  globalInvExtDomain3 ∪ stage61Tube0 ∪ stage61Tube1 ∪ stage61Tube2

def stage61ConfigExtDomain3 : Set (Fin 3 → Fin 4 → ℂ) :=
  invariantMap3 ⁻¹' stage61InvExtDomain3

private lemma s61_neg_complex_polar {w : ℂ} (hne : -w ≠ 0) :
    -w = (‖-w‖ : ℂ) * Complex.exp ((cutArg w : ℂ) * Complex.I) := by
  have hn : (‖-w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hne
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
    have hc : Real.cos (cutArg w) = (-w).re / ‖-w‖ := Complex.cos_arg hne
    rw [hc]
    field_simp [hn]
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, zero_mul, add_zero, mul_one, zero_add]
    have hs : Real.sin (cutArg w) = (-w).im / ‖-w‖ := Complex.sin_arg (-w)
    rw [hs]
    field_simp [hn]

lemma s61_norm_pierce0 : ‖-(pierceWitness3 0)‖ = 5 := by
  have h1 : ‖-(pierceWitness3 0)‖ ^ 2 = (5 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pierceWitness3, vec3]; norm_num
  nlinarith [norm_nonneg (-(pierceWitness3 0))]

lemma s61_norm_pierce1 : ‖-(pierceWitness3 1)‖ = 5 := by
  have h1 : ‖-(pierceWitness3 1)‖ ^ 2 = (5 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pierceWitness3, vec3]; norm_num
  nlinarith [norm_nonneg (-(pierceWitness3 1))]

lemma s61_norm_pierce2 : ‖-(pierceWitness3 2)‖ = 1129 / 60 := by
  have h1 : ‖-(pierceWitness3 2)‖ ^ 2 = (1129 / 60 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pierceWitness3, vec3]; norm_num
  nlinarith [norm_nonneg (-(pierceWitness3 2))]

private lemma s61_cutArg_q2_sin_bounds {w : ℂ} {r : ℝ} (hr : ‖-w‖ = r) (hr_pos : 0 < r)
    (hre : (-w).re < 0) (him : 0 < (-w).im) :
    Real.pi / 2 + (-(-w).re / r) < cutArg w ∧ cutArg w < Real.pi - (-w).im / r := by
  have hn : (-w) ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hsin : 0 < Real.sin (-w).arg := by
    rw [Complex.sin_arg, hr]; exact div_pos him hr_pos
  have hcos : Real.cos (-w).arg < 0 := by
    rw [Complex.cos_arg hn, hr]; exact div_neg_of_neg_of_pos hre hr_pos
  have hpos_arg : 0 < (-w).arg := by
    by_contra hle
    push Not at hle
    have hmem : -(-w).arg ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith, by linarith [Complex.neg_pi_lt_arg (-w)]⟩
    have hsn : 0 ≤ Real.sin (-(-w).arg) := Real.sin_nonneg_of_mem_Icc hmem
    rw [Real.sin_neg] at hsn
    linarith
  have hlt_pi : (-w).arg < Real.pi := by
    have hle := Complex.arg_le_pi (-w)
    by_contra hge
    push Not at hge
    have heq : (-w).arg = Real.pi := le_antisymm hle hge
    rw [heq, Real.sin_pi] at hsin
    linarith
  have hpi2_lt : Real.pi / 2 < (-w).arg := by
    by_contra hle
    push Not at hle
    have hcn : 0 ≤ Real.cos (-w).arg :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
    linarith
  have hα_pos : 0 < (-w).arg - Real.pi / 2 := sub_pos.mpr hpi2_lt
  have hβ_pos : 0 < Real.pi - (-w).arg := sub_pos.mpr hlt_pi
  have h1 : Real.sin ((-w).arg - Real.pi / 2) = -(-w).re / r := by
    rw [Real.sin_sub_pi_div_two, Complex.cos_arg hn, hr]; ring
  have h2 : Real.sin (Real.pi - (-w).arg) = (-w).im / r := by
    rw [Real.sin_pi_sub, Complex.sin_arg, hr]
  have hs1 := Real.sin_lt hα_pos
  have hs2 := Real.sin_lt hβ_pos
  rw [h1] at hs1
  rw [h2] at hs2
  change Real.pi / 2 + (-(-w).re / r) < (-w).arg ∧ (-w).arg < Real.pi - (-w).im / r
  constructor <;> linarith

lemma s61_cutArg_pierce0 :
    Real.pi / 2 + 1 / 2 < cutArg (pierceWitness3 0) ∧
      cutArg (pierceWitness3 0) < Real.pi - 4 / 5 := by
  have hre : (-(pierceWitness3 0)).re < 0 := by simp [pierceWitness3, vec3]
  have him : 0 < (-(pierceWitness3 0)).im := by simp [pierceWitness3, vec3]
  have h := s61_cutArg_q2_sin_bounds s61_norm_pierce0 (by norm_num) hre him
  have hre_eq : (-(pierceWitness3 0)).re = -3 := by simp [pierceWitness3, vec3]
  have him_eq : (-(pierceWitness3 0)).im = 4 := by simp [pierceWitness3, vec3]
  rw [hre_eq, him_eq] at h
  constructor <;> linarith

lemma s61_cutArg_pierce1 :
    Real.pi / 2 + 1 / 2 < cutArg (pierceWitness3 1) ∧
      cutArg (pierceWitness3 1) < Real.pi - 4 / 5 := by
  have heq : pierceWitness3 1 = pierceWitness3 0 := rfl
  rw [heq]
  exact s61_cutArg_pierce0

lemma s61_fin3_add12 (x : Fin 3) : x + 1 + 2 = x := by
  fin_cases x <;> decide

lemma s61_fin3_add21 (x : Fin 3) : x + 2 + 1 = x := by
  fin_cases x <;> decide

lemma s61_cutArg_pierce2 :
    Real.pi / 2 + 29 / 100 < cutArg (pierceWitness3 2) ∧
      cutArg (pierceWitness3 2) < Real.pi - 9 / 10 := by
  have hre : (-(pierceWitness3 2)).re < 0 := by simp [pierceWitness3, vec3]
  have him : 0 < (-(pierceWitness3 2)).im := by simp [pierceWitness3, vec3]
  have h := s61_cutArg_q2_sin_bounds s61_norm_pierce2 (by norm_num) hre him
  have hre_eq : (-(pierceWitness3 2)).re = -(329 / 60) := by simp [pierceWitness3, vec3]
  have him_eq : (-(pierceWitness3 2)).im = 18 := by simp [pierceWitness3, vec3]
  rw [hre_eq, him_eq] at h
  constructor <;> linarith

lemma s61_pierceWitness3_cut : pierceWitness3 ∈ invariantCutDomain3 := by
  intro k hray
  rcases s61_fin3_cases k with rfl | rfl | rfl
  · have hm := hray.1; simp [pierceWitness3, vec3] at hm
  · have hm := hray.1; simp [pierceWitness3, vec3] at hm
  · have hm := hray.1; simp [pierceWitness3, vec3] at hm

private lemma s61_pierceWitness3_sum_cutArg :
    0 < cutArg (pierceWitness3 0) + cutArg (pierceWitness3 1) + cutArg (pierceWitness3 2) -
        2 * Real.pi ∧
      cutArg (pierceWitness3 0) + cutArg (pierceWitness3 1) + cutArg (pierceWitness3 2) -
        2 * Real.pi < 12 / 1000 := by
  set θ0 : ℝ := cutArg (pierceWitness3 0)
  set θ1 : ℝ := cutArg (pierceWitness3 1)
  set θ2 : ℝ := cutArg (pierceWitness3 2)
  have hne0 : -(pierceWitness3 0) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [pierceWitness3, vec3] at this
  have hne1 : -(pierceWitness3 1) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [pierceWitness3, vec3] at this
  have hne2 : -(pierceWitness3 2) ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp [pierceWitness3, vec3] at this
  have hp0 : -(pierceWitness3 0) = (5 : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I) := by
    have h := s61_neg_complex_polar hne0; rw [s61_norm_pierce0] at h; exact h
  have hp1 : -(pierceWitness3 1) = (5 : ℂ) * Complex.exp ((θ1 : ℂ) * Complex.I) := by
    have h := s61_neg_complex_polar hne1; rw [s61_norm_pierce1] at h; exact h
  have hp2 : -(pierceWitness3 2) = ((1129 / 60 : ℝ) : ℂ) * Complex.exp ((θ2 : ℂ) * Complex.I) := by
    have h := s61_neg_complex_polar hne2; rw [s61_norm_pierce2] at h; exact h
  have hprod_alg : (-(pierceWitness3 0)) * (-(pierceWitness3 1)) * (-(pierceWitness3 2)) =
      (28223 / 60 : ℂ) + (28 / 5 : ℂ) * Complex.I := by
    simp [pierceWitness3, vec3]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hprod_pol : (-(pierceWitness3 0)) * (-(pierceWitness3 1)) * (-(pierceWitness3 2)) =
      ((28225 / 60 : ℝ) : ℂ) * Complex.exp (((θ0 + θ1 + θ2 : ℝ) : ℂ) * Complex.I) := by
    rw [hp0, hp1, hp2]
    have hexp : Complex.exp ((θ0 : ℂ) * Complex.I) * Complex.exp ((θ1 : ℂ) * Complex.I) *
        Complex.exp ((θ2 : ℂ) * Complex.I) =
        Complex.exp (((θ0 + θ1 + θ2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc ((5 : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I)) *
          ((5 : ℂ) * Complex.exp ((θ1 : ℂ) * Complex.I)) *
          (((1129 / 60 : ℝ) : ℂ) * Complex.exp ((θ2 : ℂ) * Complex.I))
        = (28225 / 60 : ℂ) * (Complex.exp ((θ0 : ℂ) * Complex.I) *
            Complex.exp ((θ1 : ℂ) * Complex.I) * Complex.exp ((θ2 : ℂ) * Complex.I)) := by
            norm_num; ring
      _ = ((28225 / 60 : ℝ) : ℂ) * Complex.exp (((θ0 + θ1 + θ2 : ℝ) : ℂ) * Complex.I) := by
          rw [hexp]; push_cast; norm_num
  have him_eq : Real.sin (θ0 + θ1 + θ2) = 336 / 28225 := by
    have h := congrArg Complex.im (hprod_alg.symm.trans hprod_pol)
    rw [Complex.exp_ofReal_mul_I] at h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, zero_add] at h
    norm_num at h
    linarith
  set δ : ℝ := θ0 + θ1 + θ2 - 2 * Real.pi
  have hsin_δ : Real.sin δ = 336 / 28225 := by
    dsimp [δ]; rw [Real.sin_sub_two_pi, him_eq]
  have hb0 := s61_cutArg_pierce0
  have hb1 := s61_cutArg_pierce1
  have hb2 := s61_cutArg_pierce2
  have hδ_lo : -Real.pi / 2 < δ := by linarith [Real.pi_gt_three, Real.pi_lt_four]
  have hδ_hi : δ < Real.pi / 2 := by linarith [Real.pi_gt_three, Real.pi_lt_four]
  have hδ_pos : 0 < δ := by
    by_contra hle
    push Not at hle
    have hsn : 0 ≤ Real.sin (-δ) := Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [Real.sin_neg, hsin_δ] at hsn
    linarith
  have hcube := Real.sin_gt_sub_cube hδ_pos
  rw [hsin_δ] at hcube
  have hδ_lt_32 : δ < 3 / 2 := by linarith [Real.pi_lt_four]
  have hδ_lt1 : δ < 1 := by
    by_contra hge
    push Not at hge
    have hp1 : 0 ≤ (δ - 1) * (δ ^ 2 + δ + 1) := mul_nonneg (by linarith) (by nlinarith)
    have hsub : δ ^ 3 - 1 = (δ - 1) * (δ ^ 2 + δ + 1) := by ring
    nlinarith [sq_nonneg δ]
  refine ⟨hδ_pos, ?_⟩
  by_contra hge
  push Not at hge
  have hfac : 0 ≤ (δ - 12 / 1000) * (1 - (δ ^ 2 + δ * (12 / 1000) + (12 / 1000) ^ 2) / 6) := by
    apply mul_nonneg (by linarith)
    nlinarith [sq_nonneg δ]
  have hid : (δ - δ ^ 3 / 6) - ((12 / 1000) - (12 / 1000) ^ 3 / 6) =
      (δ - 12 / 1000) * (1 - (δ ^ 2 + δ * (12 / 1000) + (12 / 1000) ^ 2) / 6) := by ring
  linarith

private lemma pierceWitness3_kwPoly12 :
    kallenWightmanPoly (pierceWitness3 0) (pierceWitness3 1) (pierceWitness3 2) (12 / 5) = 0 := by
  apply Complex.ext
  · rw [Complex.zero_re, kwPoly_re_eq]
    simp [pierceWitness3, vec3]; norm_num
  · rw [Complex.zero_im, kwPoly_im_eq]
    simp [pierceWitness3, vec3]; norm_num

private lemma pierceWitness3_mem_kwSurface12 : pierceWitness3 ∈ kwSurface12 := by
  refine ⟨s61_pierceWitness3_cut, ?_, 12 / 5, by norm_num, pierceWitness3_kwPoly12⟩
  have hs := s61_pierceWitness3_sum_cutArg
  have hb2 := s61_cutArg_pierce2
  rw [abs_of_pos (by linarith [Real.pi_pos, s61_cutArg_pierce0.1, s61_cutArg_pierce1.1])]
  linarith

private lemma pierceWitness3_notMem_bochnerInvDomain3 :
    pierceWitness3 ∉ bochnerInvDomain3 := by
  intro ⟨_, hlog⟩
  have h1 := (abs_lt.mp hlog.2.2).2
  linarith [s61_pierceWitness3_sum_cutArg.1]

lemma q4_spinors_of_q4_mul {a b : ℂ} (ha : 0 < -a.im) (hb : 0 < -b.im)
    (hre : 0 < (a * b).re) (him : (a * b).im < 0) : 0 < a.re ∧ 0 < b.re := by
  rw [Complex.mul_re] at hre
  rw [Complex.mul_im] at him
  by_cases ha0 : 0 < a.re
  · by_cases hb0 : 0 < b.re
    · exact ⟨ha0, hb0⟩
    · push Not at hb0
      nlinarith
  · push Not at ha0
    have hb_neg : b.re < 0 := by nlinarith
    nlinarith

lemma invariantTube11D3_norm_lt_two_of_q4 {W : Fin 3 → ℂ} (hW : W ∈ invariantTube11D3)
    (hW0 : 0 < (W 0).re ∧ (W 0).im < 0) (hW1 : 0 < (W 1).re ∧ (W 1).im < 0) :
    ‖W 0‖ < ‖W 2‖ ∧ ‖W 1‖ < ‖W 2‖ := by
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0_eq, hW1_eq, hW2_eq⟩
  rw [hW0_eq] at hW0
  rw [hW1_eq] at hW1
  have ⟨hζ₁_re, hζ₂_re⟩ := q4_spinors_of_q4_mul hζ₁ hζ₂ hW0.1 hW0.2
  have ⟨hξ₁_re, hξ₂_re⟩ := q4_spinors_of_q4_mul hξ₁ hξ₂ hW1.1 hW1.2
  have hsq_z1 : ‖ζ₁‖ < ‖ζ₁ + ξ₁‖ := by
    have hs : ‖ζ₁‖ ^ 2 < ‖ζ₁ + ξ₁‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im]
      nlinarith
    nlinarith [norm_nonneg ζ₁, norm_nonneg (ζ₁ + ξ₁)]
  have hsq_z2 : ‖ζ₂‖ < ‖ζ₂ + ξ₂‖ := by
    have hs : ‖ζ₂‖ ^ 2 < ‖ζ₂ + ξ₂‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im]
      nlinarith
    nlinarith [norm_nonneg ζ₂, norm_nonneg (ζ₂ + ξ₂)]
  have hsq_x1 : ‖ξ₁‖ < ‖ζ₁ + ξ₁‖ := by
    have hs : ‖ξ₁‖ ^ 2 < ‖ζ₁ + ξ₁‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im]
      nlinarith
    nlinarith [norm_nonneg ξ₁, norm_nonneg (ζ₁ + ξ₁)]
  have hsq_x2 : ‖ξ₂‖ < ‖ζ₂ + ξ₂‖ := by
    have hs : ‖ξ₂‖ ^ 2 < ‖ζ₂ + ξ₂‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im]
      nlinarith
    nlinarith [norm_nonneg ξ₂, norm_nonneg (ζ₂ + ξ₂)]
  rw [hW0_eq, hW1_eq, hW2_eq, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul]
  exact ⟨by nlinarith [hsq_z1, hsq_z2, norm_nonneg ζ₁, norm_nonneg ζ₂,
      norm_nonneg (ζ₁ + ξ₁), norm_nonneg (ζ₂ + ξ₂)],
    by nlinarith [hsq_x1, hsq_x2, norm_nonneg ξ₁, norm_nonneg ξ₂,
      norm_nonneg (ζ₁ + ξ₁), norm_nonneg (ζ₂ + ξ₂)]⟩

lemma invariantTube11D3_mul_exp_neg_I_of_q4 {W : Fin 3 → ℂ} (hW : W ∈ invariantTube11D3)
    (hW0 : 0 < (W 0).re ∧ (W 0).im < 0) (hW1 : 0 < (W 1).re ∧ (W 1).im < 0)
    {α : ℝ} (hα : α ∈ Set.Icc 0 (Real.pi / 2)) :
    (fun k => Complex.exp (-(α : ℂ) * Complex.I) * W k) ∈ invariantTube11D3 := by
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0_eq, hW1_eq, hW2_eq⟩
  rw [hW0_eq] at hW0
  rw [hW1_eq] at hW1
  have ⟨hζ₁_re, hζ₂_re⟩ := q4_spinors_of_q4_mul hζ₁ hζ₂ hW0.1 hW0.2
  have ⟨hξ₁_re, hξ₂_re⟩ := q4_spinors_of_q4_mul hξ₁ hξ₂ hW1.1 hW1.2
  let rot : ℂ := Complex.exp (((-(α / 2) : ℝ) : ℂ) * Complex.I)
  have hrot_sq : rot * rot = Complex.exp (-(α : ℂ) * Complex.I) := by
    dsimp [rot]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hcos_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos, hα.2]⟩
  have hsin_nn : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [Real.pi_pos, hα.2]⟩
  have hrot_eq : rot = (Real.cos (α / 2) : ℂ) - (Real.sin (α / 2) : ℂ) * Complex.I := by
    dsimp [rot]
    rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hrot_im : ∀ v : ℂ, 0 < v.re → 0 < -v.im → 0 < -(rot * v).im := by
    intro v hvre hvim
    have hre_rot : rot.re = Real.cos (α / 2) := by
      rw [hrot_eq]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      ring
    have him_rot : rot.im = -Real.sin (α / 2) := by
      rw [hrot_eq]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re]
      ring
    rw [Complex.mul_im, hre_rot, him_rot]
    nlinarith
  refine ⟨rot * ζ₁, rot * ζ₂, rot * ξ₁, rot * ξ₂,
    hrot_im ζ₁ hζ₁_re hζ₁, hrot_im ζ₂ hζ₂_re hζ₂, hrot_im ξ₁ hξ₁_re hξ₁, hrot_im ξ₂ hξ₂_re hξ₂,
    ?_, ?_, ?_⟩
  · dsimp only; rw [hW0_eq]
    calc Complex.exp (-(α : ℂ) * Complex.I) * (ζ₁ * ζ₂)
        = (rot * rot) * (ζ₁ * ζ₂) := by rw [hrot_sq]
      _ = (rot * ζ₁) * (rot * ζ₂) := by ring
  · dsimp only; rw [hW1_eq]
    calc Complex.exp (-(α : ℂ) * Complex.I) * (ξ₁ * ξ₂)
        = (rot * rot) * (ξ₁ * ξ₂) := by rw [hrot_sq]
      _ = (rot * ξ₁) * (rot * ξ₂) := by ring
  · dsimp only; rw [hW2_eq]
    calc Complex.exp (-(α : ℂ) * Complex.I) * ((ζ₁ + ξ₁) * (ζ₂ + ξ₂))
        = (rot * rot) * ((ζ₁ + ξ₁) * (ζ₂ + ξ₂)) := by rw [hrot_sq]
      _ = (rot * ζ₁ + rot * ξ₁) * (rot * ζ₂ + rot * ξ₂) := by ring

private lemma s61_kwPoly_swap (a b c : ℂ) (r : ℝ) :
    kallenWightmanPoly a b c r = kallenWightmanPoly b a c r := by
  dsimp [kallenWightmanPoly]; ring

private lemma pierceWitness3_notMem_invariantPermutedTube3 :
    pierceWitness3 ∉ invariantPermutedTube3 := by
  intro hmem
  rw [invariantPermutedTube3_eq_union_perm] at hmem
  rcases Set.mem_iUnion.mp hmem with ⟨π, hπ⟩
  rw [Set.mem_preimage] at hπ
  have hET : permInv3 π pierceWitness3 ∈ invariantExtendedTube3 := hπ
  rw [invariantExtendedTube3_eq_invariantTube11D3] at hET
  have hq4 : ∀ k : Fin 3, 0 < (pierceWitness3 k).re ∧ (pierceWitness3 k).im < 0 := by
    intro k
    rcases s61_fin3_cases k with rfl | rfl | rfl <;> simp [pierceWitness3, vec3]
  have hperm_q4 : ∀ k : Fin 3,
      0 < (permInv3 π pierceWitness3 k).re ∧ (permInv3 π pierceWitness3 k).im < 0 :=
    fun k => hq4 ((π (k + 2) : Fin 3) + 1)
  have hnorm_lt := invariantTube11D3_norm_lt_two_of_q4 hET (hperm_q4 0) (hperm_q4 1)
  have hn0 : ‖pierceWitness3 0‖ = 5 := by
    have heq : pierceWitness3 0 = -(-(pierceWitness3 0)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce0]
  have hn1 : ‖pierceWitness3 1‖ = 5 := by
    have heq : pierceWitness3 1 = -(-(pierceWitness3 1)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce1]
  have hn2 : ‖pierceWitness3 2‖ = 1129 / 60 := by
    have heq : pierceWitness3 2 = -(-(pierceWitness3 2)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce2]
  have h_fin : ∀ π : Equiv.Perm (Fin 3), π = 1 ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2 ∨
      π = Equiv.swap 0 2 ∨ π = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      π = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  rcases h_fin π with rfl | rfl | rfl | rfl | rfl | rfl
  · refine invariantExtendedTube3_kwPoly_ne_zero hπ (by norm_num : (0 : ℝ) ≤ 12 / 5) ?_
    have h0 : permInv3 (1 : Equiv.Perm (Fin 3)) pierceWitness3 0 = pierceWitness3 0 := by
      dsimp [permInv3]
    have h1 : permInv3 (1 : Equiv.Perm (Fin 3)) pierceWitness3 1 = pierceWitness3 1 := by
      dsimp [permInv3]
    have h2 : permInv3 (1 : Equiv.Perm (Fin 3)) pierceWitness3 2 = pierceWitness3 2 := by
      dsimp [permInv3]
    rw [h0, h1, h2]
    exact pierceWitness3_kwPoly12
  · have h : (permInv3 (Equiv.swap 0 1) pierceWitness3) 1 = pierceWitness3 2 := rfl
    have h' : (permInv3 (Equiv.swap 0 1) pierceWitness3) 2 = pierceWitness3 1 := rfl
    rw [h, h', hn2, hn1] at hnorm_lt
    linarith [hnorm_lt.2]
  · have h : (permInv3 (Equiv.swap 1 2) pierceWitness3) 0 = pierceWitness3 2 := rfl
    have h' : (permInv3 (Equiv.swap 1 2) pierceWitness3) 2 = pierceWitness3 0 := rfl
    rw [h, h', hn2, hn0] at hnorm_lt
    linarith [hnorm_lt.1]
  · refine invariantExtendedTube3_kwPoly_ne_zero hπ (by norm_num : (0 : ℝ) ≤ 12 / 5) ?_
    have h0 : permInv3 (Equiv.swap 0 2) pierceWitness3 0 = pierceWitness3 1 := rfl
    have h1 : permInv3 (Equiv.swap 0 2) pierceWitness3 1 = pierceWitness3 0 := rfl
    have h2 : permInv3 (Equiv.swap 0 2) pierceWitness3 2 = pierceWitness3 2 := rfl
    rw [h0, h1, h2, s61_kwPoly_swap]
    exact pierceWitness3_kwPoly12
  · have h : (permInv3 (Equiv.swap 0 1 * Equiv.swap 1 2) pierceWitness3) 1 =
        pierceWitness3 2 := by dsimp [permInv3]; congr 1
    have h' : (permInv3 (Equiv.swap 0 1 * Equiv.swap 1 2) pierceWitness3) 2 =
        pierceWitness3 0 := by dsimp [permInv3]; congr 1
    rw [h, h', hn2, hn0] at hnorm_lt
    linarith [hnorm_lt.2]
  · have h : (permInv3 (Equiv.swap 1 2 * Equiv.swap 0 1) pierceWitness3) 0 =
        pierceWitness3 2 := by dsimp [permInv3]; congr 1
    have h' : (permInv3 (Equiv.swap 1 2 * Equiv.swap 0 1) pierceWitness3) 2 =
        pierceWitness3 1 := by dsimp [permInv3]; congr 1
    rw [h, h', hn2, hn1] at hnorm_lt
    linarith [hnorm_lt.1]

lemma pierceWitness3_notMem_globalInvExtDomain3 :
    pierceWitness3 ∉ globalInvExtDomain3 := fun h =>
  h.elim pierceWitness3_notMem_invariantPermutedTube3 pierceWitness3_notMem_bochnerInvDomain3

private lemma s61_pierceCenterLog_re (k : Fin 3) :
    (pierceCenterLog k).re = Real.log ‖pierceWitness3 k‖ := by
  dsimp [pierceCenterLog, invLogMap3]
  rw [Complex.log_re, norm_neg]

lemma s61_pierceCenterLog_im (k : Fin 3) :
    (pierceCenterLog k).im = cutArg (pierceWitness3 k) := by
  dsimp [pierceCenterLog, invLogMap3, cutArg]
  exact Complex.log_im _

lemma s61_stage61LogBase_bounds {a b r : ℝ} (ha : -1 / 100 < a) (hb : b ≤ 11 / 10)
    (hr : r ≤ 1 / 2500) {Z : Fin 3 → ℂ}
    (hZ : ∃ t ∈ Set.Ioo a b, ∀ k : Fin 3, dist (Z k) (pierceSlideLog t k) < r) :
    Z ∈ TubeDomain logStripBase3 := by
  rcases hZ with ⟨t, ht, hdist⟩
  intro k
  have hd : |(Z k).im - (pierceSlideLog t k).im| < r := by
    have h1 := Complex.abs_im_le_norm (Z k - pierceSlideLog t k)
    rw [← Complex.dist_eq] at h1
    change |(Z k).im - (pierceSlideLog t k).im| ≤ dist (Z k) (pierceSlideLog t k) at h1
    linarith [hdist k]
  have him_eq : (pierceSlideLog t k).im = cutArg (pierceWitness3 k) - t / 4 := by
    dsimp [pierceSlideLog]
    rw [s61_pierceCenterLog_im]
    rcases s61_fin3_cases k with rfl | rfl | rfl <;> · simp [pierceSlideDirLog, vec3]; ring
  rw [abs_lt] at hd ⊢
  rcases s61_fin3_cases k with rfl | rfl | rfl
  · have hc := s61_cutArg_pierce0
    constructor <;> linarith [Real.pi_gt_three, ht.1, ht.2, hd.1, hd.2]
  · have hc := s61_cutArg_pierce1
    constructor <;> linarith [Real.pi_gt_three, ht.1, ht.2, hd.1, hd.2]
  · have hc := s61_cutArg_pierce2
    constructor <;> linarith [Real.pi_gt_three, ht.1, ht.2, hd.1, hd.2]

lemma stage61LogTube3_sub_strip : stage61LogTube3 ⊆ TubeDomain logStripBase3 :=
  fun _ hZ => s61_stage61LogBase_bounds (by norm_num) (by norm_num) (by norm_num) hZ

private lemma s61_isOpen_logTubular {a b r : ℝ} :
    IsOpen { Z : Fin 3 → ℂ |
      ∃ t ∈ Set.Ioo a b, ∀ k : Fin 3, dist (Z k) (pierceSlideLog t k) < r } := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro Z ⟨t, ht, hdist⟩
  let r0 : ℝ := min (r - dist (Z 0) (pierceSlideLog t 0))
    (min (r - dist (Z 1) (pierceSlideLog t 1)) (r - dist (Z 2) (pierceSlideLog t 2)))
  have hr0 : 0 < r0 := lt_min (sub_pos.mpr (hdist 0))
    (lt_min (sub_pos.mpr (hdist 1)) (sub_pos.mpr (hdist 2)))
  refine ⟨Metric.ball Z r0, ?_, Metric.isOpen_ball, Metric.mem_ball_self hr0⟩
  intro Z' hZ'
  refine ⟨t, ht, fun k => ?_⟩
  have hZZ' : dist (Z' k) (Z k) < r0 := by
    rw [Metric.mem_ball, dist_eq_norm] at hZ'
    rw [dist_eq_norm]
    exact (norm_le_pi_norm (Z' - Z) k).trans_lt hZ'
  have hr0_le : r0 ≤ r - dist (Z k) (pierceSlideLog t k) := by
    rcases s61_fin3_cases k with rfl | rfl | rfl
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  linarith [dist_triangle (Z' k) (Z k) (pierceSlideLog t k)]

lemma s61_convex_logTubular {a b r : ℝ} :
    Convex ℝ { Z : Fin 3 → ℂ |
      ∃ t ∈ Set.Ioo a b, ∀ k : Fin 3, dist (Z k) (pierceSlideLog t k) < r } := by
  rintro Z₁ ⟨t₁, ht₁, hd₁⟩ Z₂ ⟨t₂, ht₂, hd₂⟩ c₁ c₂ hc₁ hc₂ hcc
  refine ⟨c₁ * t₁ + c₂ * t₂, ⟨?_, ?_⟩, fun k => ?_⟩
  · have heq : c₁ * t₁ + c₂ * t₂ - a = c₁ * (t₁ - a) + c₂ * (t₂ - a) := by
      calc c₁ * t₁ + c₂ * t₂ - a = c₁ * t₁ + c₂ * t₂ - (c₁ + c₂) * a := by rw [hcc, one_mul]
        _ = _ := by ring
    by_cases h1 : c₁ = 0
    · rw [h1, zero_mul, zero_add]
      have h2 : c₂ = 1 := by linarith
      rw [h2, one_mul]; exact ht₂.1
    · have hc1p : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm h1)
      have hpos1 : 0 < c₁ * (t₁ - a) := mul_pos hc1p (sub_pos.mpr ht₁.1)
      have hnn2 : 0 ≤ c₂ * (t₂ - a) := mul_nonneg hc₂ (sub_nonneg.mpr ht₂.1.le)
      linarith
  · have heq : b - (c₁ * t₁ + c₂ * t₂) = c₁ * (b - t₁) + c₂ * (b - t₂) := by
      calc b - (c₁ * t₁ + c₂ * t₂) = (c₁ + c₂) * b - (c₁ * t₁ + c₂ * t₂) := by rw [hcc, one_mul]
        _ = _ := by ring
    by_cases h1 : c₁ = 0
    · rw [h1, zero_mul, zero_add]
      have h2 : c₂ = 1 := by linarith
      rw [h2, one_mul]; exact ht₂.2
    · have hc1p : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm h1)
      have hpos1 : 0 < c₁ * (b - t₁) := mul_pos hc1p (sub_pos.mpr ht₁.2)
      have hnn2 : 0 ≤ c₂ * (b - t₂) := mul_nonneg hc₂ (sub_nonneg.mpr ht₂.2.le)
      linarith
  · have hlin : (c₁ • Z₁ + c₂ • Z₂) k - pierceSlideLog (c₁ * t₁ + c₂ * t₂) k =
        (c₁ : ℂ) * (Z₁ k - pierceSlideLog t₁ k) + (c₂ : ℂ) * (Z₂ k - pierceSlideLog t₂ k) := by
      change (c₁ : ℂ) * Z₁ k + (c₂ : ℂ) * Z₂ k -
          (pierceCenterLog k + ((c₁ * t₁ + c₂ * t₂ : ℝ) : ℂ) * pierceSlideDirLog k) =
        (c₁ : ℂ) * (Z₁ k - (pierceCenterLog k + (t₁ : ℂ) * pierceSlideDirLog k)) +
        (c₂ : ℂ) * (Z₂ k - (pierceCenterLog k + (t₂ : ℂ) * pierceSlideDirLog k))
      have hcc_c : (c₁ : ℂ) + (c₂ : ℂ) = 1 := by exact_mod_cast hcc
      calc (c₁ : ℂ) * Z₁ k + (c₂ : ℂ) * Z₂ k -
            (pierceCenterLog k + ((c₁ * t₁ + c₂ * t₂ : ℝ) : ℂ) * pierceSlideDirLog k)
          = (c₁ : ℂ) * Z₁ k + (c₂ : ℂ) * Z₂ k -
              (((c₁ : ℂ) + (c₂ : ℂ)) * pierceCenterLog k +
                ((c₁ : ℂ) * (t₁ : ℂ) + (c₂ : ℂ) * (t₂ : ℂ)) * pierceSlideDirLog k) := by
              rw [hcc_c, one_mul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
        _ = _ := by ring
    rw [dist_eq_norm, hlin]
    have htri := norm_add_le ((c₁ : ℂ) * (Z₁ k - pierceSlideLog t₁ k))
      ((c₂ : ℂ) * (Z₂ k - pierceSlideLog t₂ k))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂] at htri
    have h2 : c₂ * ‖Z₂ k - pierceSlideLog t₂ k‖ ≤ c₂ * r :=
      mul_le_mul_of_nonneg_left (le_of_lt (by simpa [dist_eq_norm] using hd₂ k)) hc₂
    by_cases hc1z : c₁ = 0
    · rw [hc1z] at htri ⊢
      simp only [Complex.ofReal_zero, zero_mul, zero_add] at htri ⊢
      have hc2o : c₂ = 1 := by linarith
      simp only [hc2o, Complex.ofReal_one, one_mul] at htri ⊢
      exact htri.trans_lt (by simpa [dist_eq_norm] using hd₂ k)
    · have hc1p : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc1z)
      have hm1 : c₁ * ‖Z₁ k - pierceSlideLog t₁ k‖ < c₁ * r :=
        mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hd₁ k) hc1p
      have hr_sum : c₁ * r + c₂ * r = r := by rw [← add_mul, hcc, one_mul]
      linarith

private lemma isOpen_invExpMap3_of_sub_strip {U : Set (Fin 3 → ℂ)}
    (hU_open : IsOpen U) (hU_sub : U ⊆ TubeDomain logStripBase3) :
    IsOpen (invExpMap3 '' U) ∧ invExpMap3 '' U ⊆ invariantCutDomain3 := by
  have h_eq : invExpMap3 '' U = invariantCutDomain3 ∩ invLogMap3 ⁻¹' U := by
    ext W
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact ⟨invExpMap3_mem_invariantCutDomain3 (hU_sub hZ),
        by rwa [Set.mem_preimage, invLogMap3_invExpMap3 (hU_sub hZ)]⟩
    · rintro ⟨hW_cut, hW_U⟩
      exact ⟨invLogMap3 W, hW_U, invExpMap3_invLogMap3 hW_cut⟩
  refine ⟨?_, fun _ ⟨Z, hZ, h⟩ => h ▸ invExpMap3_mem_invariantCutDomain3 (hU_sub hZ)⟩
  rw [h_eq, isOpen_iff_mem_nhds]
  intro W hW
  rw [← isOpen_invariantCutDomain3.nhdsWithin_eq hW.1]
  exact Filter.inter_mem self_mem_nhdsWithin
    ((continuousOn_invLogMap3 W hW.1).preimage_mem_nhdsWithin (hU_open.mem_nhds hW.2))

lemma stage61PierceTube3_open : IsOpen stage61PierceTube3 :=
  (isOpen_invExpMap3_of_sub_strip s61_isOpen_logTubular stage61LogTube3_sub_strip).1

lemma stage61PierceTube3_sub_cut : stage61PierceTube3 ⊆ invariantCutDomain3 :=
  (isOpen_invExpMap3_of_sub_strip s61_isOpen_logTubular stage61LogTube3_sub_strip).2

lemma stage61PierceTube3_connected : IsConnected stage61PierceTube3 := by
  have hne : stage61LogTube3.Nonempty :=
    ⟨pierceSlideLog (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩,
      fun k => by rw [dist_self]; norm_num⟩
  have hconn : IsConnected stage61LogTube3 := ⟨hne, s61_convex_logTubular.isPreconnected⟩
  exact hconn.image invExpMap3 continuous_invExpMap3.continuousOn

lemma stage61BaseB0_open : IsOpen stage61BaseB0 :=
  (isOpen_invExpMap3_of_sub_strip s61_isOpen_logTubular
    (fun _ hZ => s61_stage61LogBase_bounds (by norm_num) (by norm_num) (by norm_num) hZ)).1

lemma stage61BaseB0_ne : stage61BaseB0.Nonempty :=
  ⟨invExpMap3 (pierceSlideLog (1 / 2)), pierceSlideLog (1 / 2),
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun k => by rw [dist_self]; norm_num⟩, rfl⟩

lemma stage61DomU_open_and_sub_cut :
    IsOpen stage61DomU ∧ stage61DomU ⊆ invariantCutDomain3 :=
  isOpen_invExpMap3_of_sub_strip s61_isOpen_logTubular
    (fun _ hZ => s61_stage61LogBase_bounds (by norm_num) (by norm_num) (by norm_num) hZ)

lemma stage61PierceTube3_sub_domU : stage61PierceTube3 ⊆ stage61DomU := by
  rintro _ ⟨Z, ⟨t, ht, hd⟩, rfl⟩
  exact ⟨Z, ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun k => by linarith [hd k]⟩, rfl⟩

lemma pierceWitness3_mem_stage61PierceTube3 : pierceWitness3 ∈ stage61PierceTube3 := by
  refine ⟨pierceCenterLog, ⟨0, ⟨by norm_num, by norm_num⟩, fun k => ?_⟩,
    invExpMap3_invLogMap3 s61_pierceWitness3_cut⟩
  have heq : pierceSlideLog 0 k = pierceCenterLog k := by simp [pierceSlideLog]
  rw [heq, dist_self]
  norm_num

private lemma pierceHartogsDisc_u_ball_cut {W : Fin 3 → ℂ} (hW : W ∈ stage61DomU)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (6 / 5)) :
    (fun k => invLogMap3 W k + u * pierceVLog k) ∈ TubeDomain logStripBase3 := by
  rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
  have hZ_strip := s61_stage61LogBase_bounds (a := -1 / 250) (b := 11 / 10) (r := 1 / 2500)
    (by norm_num) (by norm_num) (by norm_num) ⟨t, ht, hdist⟩
  rw [invLogMap3_invExpMap3 hZ_strip]
  rw [Metric.mem_ball, dist_zero_right] at hu
  intro k
  have hd : |(Z k).im - (pierceSlideLog t k).im| < 1 / 2500 := by
    have h1 := Complex.abs_im_le_norm (Z k - pierceSlideLog t k)
    rw [← Complex.dist_eq] at h1
    change |(Z k).im - (pierceSlideLog t k).im| ≤ dist (Z k) (pierceSlideLog t k) at h1
    linarith [hdist k]
  have him_slide : (pierceSlideLog t k).im = cutArg (pierceWitness3 k) - t / 4 := by
    dsimp [pierceSlideLog]
    rw [s61_pierceCenterLog_im]
    rcases s61_fin3_cases k with rfl | rfl | rfl <;> · simp [pierceSlideDirLog, vec3]; ring
  have hv_bnd : |(u * pierceVLog k).im| < (6 / 5) * (13 / 25) := by
    have h1 : |(u * pierceVLog k).im| ≤ ‖u * pierceVLog k‖ := Complex.abs_im_le_norm _
    have h2 : ‖pierceVLog k‖ ≤ 13 / 25 := by
      have hsq : ‖pierceVLog k‖ ^ 2 ≤ (13 / 25 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        rcases s61_fin3_cases k with rfl | rfl | rfl <;> · simp [pierceVLog, vec3]; norm_num
      nlinarith [norm_nonneg (pierceVLog k)]
    rw [norm_mul] at h1
    nlinarith [norm_nonneg u, norm_nonneg (pierceVLog k)]
  rw [abs_lt] at hd hv_bnd
  dsimp only
  rw [Complex.add_im, abs_lt]
  rcases s61_fin3_cases k with rfl | rfl | rfl
  · have hc := s61_cutArg_pierce0
    constructor <;> linarith [Real.pi_gt_three, ht.1, ht.2, hd.1, hd.2, hv_bnd.1, hv_bnd.2]
  · have hc := s61_cutArg_pierce1
    constructor <;> linarith [Real.pi_gt_three, ht.1, ht.2, hd.1, hd.2, hv_bnd.1, hv_bnd.2]
  · have hc := s61_cutArg_pierce2
    constructor <;> linarith [Real.pi_gt_three, ht.1, ht.2, hd.1, hd.2, hv_bnd.1, hv_bnd.2]

lemma pierceHartogsDisc_mem_cut {W : Fin 3 → ℂ} (hW : W ∈ stage61DomU)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (6 / 5)) :
    pierceHartogsDisc W u ∈ invariantCutDomain3 :=
  invExpMap3_mem_invariantCutDomain3 (pierceHartogsDisc_u_ball_cut hW hu)

lemma pierceHartogsDisc_contDiffOn :
    ContDiffOn ℂ 1 (Function.uncurry pierceHartogsDisc)
      (stage61DomU ×ˢ Metric.ball (0 : ℂ) (6 / 5)) := by
  let g : (Fin 3 → ℂ) × ℂ → Fin 3 → ℂ := fun p k => p.1 k * Complex.exp (p.2 * pierceVLog k)
  have hg_cd : ContDiff ℂ 1 g := by
    refine contDiff_pi.mpr fun k => ?_
    have h1 : ContDiff ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => p.1 k) :=
      (contDiff_apply ℂ (fun _ => ℂ) k).comp contDiff_fst
    have h2 : ContDiff ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => Complex.exp (p.2 * pierceVLog k)) :=
      Complex.contDiff_exp.comp (contDiff_snd.mul contDiff_const)
    exact h1.mul h2
  refine hg_cd.contDiffOn.congr fun p hp => ?_
  ext k
  have hcut := stage61DomU_open_and_sub_cut.2 hp.1 k
  have hne : -p.1 k ≠ 0 := fun h0 => hcut (by
    rw [neg_eq_zero.mp h0]
    exact ⟨rfl, le_rfl⟩)
  dsimp [Function.uncurry, pierceHartogsDisc, invExpMap3, invLogMap3, g]
  rw [Complex.exp_add, Complex.exp_log hne]
  ring

lemma stage61PierceTube3_norm_q4 {W : Fin 3 → ℂ} (hW : W ∈ stage61PierceTube3) :
    ‖W 0‖ < 10 ∧ ‖W 1‖ < 10 ∧ 12 < ‖W 2‖ ∧
      (∀ k : Fin 3, 0 < (W k).re ∧ (W k).im < 0) := by
  rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
  have hre_bnd : ∀ k : Fin 3, |(Z k).re - Real.log ‖pierceWitness3 k‖| < 1 / 5000 := by
    intro k
    have h1 := Complex.abs_re_le_norm (Z k - pierceSlideLog t k)
    rw [Complex.sub_re, ← Complex.dist_eq] at h1
    have hre_slide : (pierceSlideLog t k).re = Real.log ‖pierceWitness3 k‖ := by
      dsimp [pierceSlideLog]
      rw [s61_pierceCenterLog_re]
      rcases s61_fin3_cases k with rfl | rfl | rfl <;> simp [pierceSlideDirLog, vec3]
    rw [← hre_slide]
    linarith [h1, hdist k]
  have him_bnd : ∀ k : Fin 3, Real.pi / 2 < (Z k).im ∧ (Z k).im < Real.pi := by
    intro k
    have h1 := Complex.abs_im_le_norm (Z k - pierceSlideLog t k)
    rw [Complex.sub_im, ← Complex.dist_eq] at h1
    have him_slide : (pierceSlideLog t k).im = cutArg (pierceWitness3 k) - t / 4 := by
      dsimp [pierceSlideLog]
      rw [s61_pierceCenterLog_im]
      rcases s61_fin3_cases k with rfl | rfl | rfl <;> · simp [pierceSlideDirLog, vec3]; ring
    have hd : |(Z k).im - (cutArg (pierceWitness3 k) - t / 4)| < 1 / 5000 := by
      rw [← him_slide]; linarith [h1, hdist k]
    rw [abs_lt] at hd
    rcases s61_fin3_cases k with rfl | rfl | rfl
    · have hc := s61_cutArg_pierce0; constructor <;> linarith [ht.1, ht.2, hd.1, hd.2]
    · have hc := s61_cutArg_pierce1; constructor <;> linarith [ht.1, ht.2, hd.1, hd.2]
    · have hc := s61_cutArg_pierce2; constructor <;> linarith [ht.1, ht.2, hd.1, hd.2]
  have hn0 : ‖pierceWitness3 0‖ = 5 := by
    have heq : pierceWitness3 0 = -(-(pierceWitness3 0)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce0]
  have hn1 : ‖pierceWitness3 1‖ = 5 := by
    have heq : pierceWitness3 1 = -(-(pierceWitness3 1)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce1]
  have hn2 : ‖pierceWitness3 2‖ = 1129 / 60 := by
    have heq : pierceWitness3 2 = -(-(pierceWitness3 2)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce2]
  have hexp_sm : Real.exp (1 / 5000 : ℝ) < 3 / 2 := by
    have h1 := Real.exp_bound (x := (1 / 5000 : ℝ)) (by norm_num) (n := 1) (by norm_num)
    simp at h1
    linarith [abs_le.mp h1]
  have hexp_inv : (2 / 3 : ℝ) < Real.exp (-1 / 5000 : ℝ) := by
    have h_neg : (-1 / 5000 : ℝ) = -(1 / 5000) := by ring
    rw [h_neg, Real.exp_neg]
    have hp : (0 : ℝ) < Real.exp (1 / 5000) := Real.exp_pos _
    rw [← one_div, lt_div_iff₀ hp]
    linarith [hexp_sm]
  have hnorm_exp : ∀ k : Fin 3, ‖invExpMap3 Z k‖ = Real.exp (Z k).re := by
    intro k; dsimp [invExpMap3]; rw [norm_neg, Complex.norm_exp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnorm_exp 0]
    have hle : (Z 0).re < Real.log 5 + 1 / 5000 := by
      have hb := (abs_lt.mp (hre_bnd 0)).2; rw [hn0] at hb; linarith
    calc Real.exp (Z 0).re < Real.exp (Real.log 5 + 1 / 5000) := Real.exp_lt_exp.mpr hle
      _ = 5 * Real.exp (1 / 5000) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ < 10 := by linarith
  · rw [hnorm_exp 1]
    have hle : (Z 1).re < Real.log 5 + 1 / 5000 := by
      have hb := (abs_lt.mp (hre_bnd 1)).2; rw [hn1] at hb; linarith
    calc Real.exp (Z 1).re < Real.exp (Real.log 5 + 1 / 5000) := Real.exp_lt_exp.mpr hle
      _ = 5 * Real.exp (1 / 5000) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ < 10 := by linarith
  · rw [hnorm_exp 2]
    have hge : Real.log (1129 / 60) + -1 / 5000 < (Z 2).re := by
      have hb := (abs_lt.mp (hre_bnd 2)).1; rw [hn2] at hb; linarith
    calc (12 : ℝ) < (1129 / 60) * (2 / 3) := by norm_num
      _ < (1129 / 60) * Real.exp (-1 / 5000) := by linarith
      _ = Real.exp (Real.log (1129 / 60) + -1 / 5000) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ < Real.exp (Z 2).re := Real.exp_lt_exp.mpr hge
  · intro k
    have hi := him_bnd k
    have hcos : Real.cos (Z k).im < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hi.1 (by linarith [hi.2])
    have hsin : 0 < Real.sin (Z k).im :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hi.1]) hi.2
    dsimp [invExpMap3]
    rw [Complex.exp_re, Complex.exp_im]
    exact ⟨neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) hcos),
      neg_lt_zero.mpr (mul_pos (Real.exp_pos _) hsin)⟩

lemma stage61_large_t_or_uim_mem_bochner {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 500 : ℝ) 1)
    {δZ : Fin 3 → ℂ} (hδ : ∀ k : Fin 3, ‖δZ k‖ < 1 / 5000)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1)
    (hcond : 9 / 50 ≤ t ∨ 3 / 20 ≤ u.im) :
    invExpMap3 (fun k => pierceSlideLog t k + δZ k + u * pierceVLog k) ∈ bochnerInvDomain3 := by
  let Z' : Fin 3 → ℂ := fun k => pierceSlideLog t k + δZ k + u * pierceVLog k
  have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have him_Z' : ∀ k : Fin 3,
      (Z' k).im = cutArg (pierceWitness3 k) - t / 4 + (δZ k).im + (u * pierceVLog k).im := by
    intro k
    dsimp [Z', pierceSlideLog]
    rw [s61_pierceCenterLog_im]
    rcases s61_fin3_cases k with rfl | rfl | rfl <;> · simp [pierceSlideDirLog, vec3]; ring
  have hδ_im : ∀ k : Fin 3, |(δZ k).im| < 1 / 5000 :=
    fun k => (Complex.abs_im_le_norm (δZ k)).trans_lt (hδ k)
  have hu_v_im : ∀ k : Fin 3, |(u * pierceVLog k).im| ≤ 13 / 25 := by
    intro k
    have h1 : |(u * pierceVLog k).im| ≤ ‖u‖ * ‖pierceVLog k‖ := by
      simpa [norm_mul] using Complex.abs_im_le_norm (u * pierceVLog k)
    have h2 : ‖pierceVLog k‖ ≤ 13 / 25 := by
      have hsq : ‖pierceVLog k‖ ^ 2 ≤ (13 / 25 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        rcases s61_fin3_cases k with rfl | rfl | rfl <;> · simp [pierceVLog, vec3]; norm_num
      nlinarith [norm_nonneg (pierceVLog k)]
    nlinarith [norm_nonneg (pierceVLog k)]
  have hsum_v : (u * pierceVLog 0).im + (u * pierceVLog 1).im + (u * pierceVLog 2).im =
      -(1 / 10) * u.im := by
    simp [pierceVLog, vec3, Complex.mul_im]; ring
  have hsum_ca := s61_pierceWitness3_sum_cutArg
  have hca0 := s61_cutArg_pierce0
  have hca1 := s61_cutArg_pierce1
  have hca2 := s61_cutArg_pierce2
  have hlog : (fun k => (Z' k).im) ∈ bochnerLogBase3 := by
    refine ⟨fun k => ?_, fun i j => ?_, ?_⟩
    · dsimp only; rw [him_Z', abs_lt]
      have hd := abs_lt.mp (hδ_im k)
      have hv := abs_le.mp (hu_v_im k)
      rcases s61_fin3_cases k with rfl | rfl | rfl <;>
        constructor <;> linarith [Real.pi_gt_three, ht.1, ht.2, hd.1, hd.2, hv.1, hv.2]
    · dsimp only; rw [abs_lt, him_Z', him_Z']
      have hdi := abs_lt.mp (hδ_im i)
      have hdj := abs_lt.mp (hδ_im j)
      have hvi := abs_le.mp (hu_v_im i)
      have hvj := abs_le.mp (hu_v_im j)
      have hbounds : ∀ m : Fin 3,
          Real.pi / 2 + 29 / 100 ≤ cutArg (pierceWitness3 m) ∧
            cutArg (pierceWitness3 m) ≤ Real.pi - 4 / 5 := by
        intro m; rcases s61_fin3_cases m with rfl | rfl | rfl <;> constructor <;> linarith
      constructor <;>
        linarith [Real.pi_gt_three, (hbounds i).1, (hbounds i).2, (hbounds j).1, (hbounds j).2,
          hdi.1, hdi.2, hdj.1, hdj.2, hvi.1, hvi.2, hvj.1, hvj.2]
    · dsimp only; rw [abs_lt, him_Z' 0, him_Z' 1, him_Z' 2]
      have heq_sum : (cutArg (pierceWitness3 0) - t / 4 + (δZ 0).im + (u * pierceVLog 0).im) +
          (cutArg (pierceWitness3 1) - t / 4 + (δZ 1).im + (u * pierceVLog 1).im) +
          (cutArg (pierceWitness3 2) - t / 4 + (δZ 2).im + (u * pierceVLog 2).im) =
          (cutArg (pierceWitness3 0) + cutArg (pierceWitness3 1) + cutArg (pierceWitness3 2)) -
          (3 / 4) * t + ((δZ 0).im + (δZ 1).im + (δZ 2).im) - (1 / 10) * u.im := by
        linarith [hsum_v]
      rw [heq_sum]
      have hd0 := abs_lt.mp (hδ_im 0)
      have hd1 := abs_lt.mp (hδ_im 1)
      have hd2 := abs_lt.mp (hδ_im 2)
      have hu_im_bnd : -1 ≤ u.im ∧ u.im ≤ 1 := by
        have h1 := (Complex.abs_im_le_norm u).trans hu_norm
        exact abs_le.mp h1
      constructor
      · linarith [Real.pi_gt_three, ht.2, hd0.1, hd1.1, hd2.1, hu_im_bnd.2, hsum_ca.1]
      · rcases hcond with h_t | h_u
        · linarith [hd0.2, hd1.2, hd2.2, hu_im_bnd.1, hsum_ca.2, h_t]
        · linarith [ht.1, hd0.2, hd1.2, hd2.2, hsum_ca.2, h_u]
  rw [bochnerInvDomain3_eq_image_invExpMap3]
  exact ⟨Z', hlog, rfl⟩

structure A3Box where
  kind : ℕ
  alo : ℝ
  ahi : ℝ
  xlo : ℝ
  xhi : ℝ
  ylo : ℝ
  yhi : ℝ
  du : ℝ
  t0_ub : ℝ
  t1_ub : ℝ
  t2_ub : ℝ
  t01_ub : ℝ

def a3T3 (z : ℂ) : ℂ :=
  1 + z + z * z / 2 + z * z * z / 6

def a3TcR (ucx ucy vx vy : ℝ) : ℝ × ℝ :=
  let zx := ucx * vx - ucy * vy
  let zy := 1 / 2000 + (ucx * vy + ucy * vx)
  let z2x := zx ^ 2 - zy ^ 2
  let z2y := 2 * zx * zy
  let z3x := z2x * zx - z2y * zy
  let z3y := z2x * zy + z2y * zx
  (1 + zx + z2x / 2 + z3x / 6, zy + z2y / 2 + z3y / 6)

def a3T01cR (ucx ucy : ℝ) : ℝ × ℝ :=
  let zx := ucx * 0 - ucy * (-1 / 20)
  let zy := 1 / 1000 + (ucx * (-1 / 20) + ucy * 0)
  let z2x := zx ^ 2 - zy ^ 2
  let z2y := 2 * zx * zy
  let z3x := z2x * zx - z2y * zy
  let z3y := z2x * zy + z2y * zx
  (1 + zx + z2x / 2 + z3x / 6, zy + z2y / 2 + z3y / 6)

def a3CmulR (a b : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def a3ErrK (du v_ub zc_ub wp_ub t_ub : ℝ) : ℝ :=
  let del := 1 / 5000 + du * v_ub
  let ez := zc_ub ^ 4 * (5 / 96)
  let ed := del + (3 / 4) * del ^ 2
  wp_ub * (ez + (t_ub + ez) * ed)

def a3Err01 (du t01_ub : ℝ) : ℝ :=
  let del := 2 / 5000 + du * (1 / 20)
  let ez := (52 / 1000 : ℝ) ^ 4 * (5 / 96)
  let ed := del + (3 / 4) * del ^ 2
  25 * (ez + (t01_ub + ez) * ed)

def a3BoxOk (b : A3Box) : Prop :=
  b.xlo ≤ b.xhi ∧ b.ylo ≤ b.yhi ∧ 0 ≤ b.du ∧
  0 ≤ b.t0_ub ∧ 0 ≤ b.t1_ub ∧ 0 ≤ b.t2_ub ∧ 0 ≤ b.t01_ub ∧
  ((b.xhi - b.xlo) / 2) ^ 2 + ((b.yhi - b.ylo) / 2) ^ 2 ≤ b.du ^ 2 ∧
  ((b.xlo + b.xhi) / 2) ^ 2 + ((b.ylo + b.yhi) / 2) ^ 2 ≤ (1002 / 1000 : ℝ) ^ 2 ∧
  (1 / 5000 + b.du * (13 / 25) ≤ 1) ∧
  (let ucx := (b.xlo + b.xhi) / 2
   let ucy := (b.ylo + b.yhi) / 2
   let tc0 := a3TcR ucx ucy (1 / 10) (-1 / 2)
   let tc1 := a3TcR ucx ucy (-1 / 10) (9 / 20)
   let tc2 := a3TcR ucx ucy (-1 / 10) (1 / 20)
   let t01 := a3T01cR ucx ucy
   tc0.1 ^ 2 + tc0.2 ^ 2 ≤ b.t0_ub ^ 2 ∧
   tc1.1 ^ 2 + tc1.2 ^ 2 ≤ b.t1_ub ^ 2 ∧
   tc2.1 ^ 2 + tc2.2 ^ 2 ≤ b.t2_ub ^ 2 ∧
   t01.1 ^ 2 + t01.2 ^ 2 ≤ b.t01_ub ^ 2 ∧
   let wc0 := a3CmulR (3, -4) tc0
   let wc1 := a3CmulR (3, -4) tc1
   let wc2 := a3CmulR (329 / 60, -18) tc2
   let pc := a3CmulR (-7, -24) t01
   let e0 := a3ErrK b.du (13 / 25) (53 / 100) 5 b.t0_ub
   let e1 := a3ErrK b.du (47 / 100) (12 / 25) 5 b.t1_ub
   let e2 := a3ErrK b.du (3 / 25) (13 / 100) 19 b.t2_ub
   let eP := a3Err01 b.du b.t01_ub
   let eS := e0 + e1 + e2
   let sr_hi := wc0.1 + wc1.1 - wc2.1 + eS
   let si_lo := wc0.2 + wc1.2 - wc2.2 - eS
   let si_hi := wc0.2 + wc1.2 - wc2.2 + eS
   let pr_hi := pc.1 + eP
   let pi_lo := pc.2 - eP
   let pi_hi := pc.2 + eP
   0 < wc0.1 - e0 ∧ wc0.2 + e0 < 0 ∧
   0 < wc1.1 - e1 ∧ wc1.2 + e1 < 0 ∧
   0 < wc2.1 - e2 ∧ wc2.2 + e2 < 0 ∧
   0 < si_lo ∧ pr_hi < 0 ∧ pi_hi < 0 ∧
   pi_lo ^ 2 + (-pi_lo) * max sr_hi 0 * si_hi +
     (-pi_hi) * min sr_hi 0 * si_lo + pr_hi * si_lo ^ 2 < 0) ∧
  (if b.kind = 0 then
    b.ylo = b.alo ∧ b.yhi = b.ahi ∧ b.xhi ≤ 0 ∧
    1 - (if b.ylo ≤ 0 ∧ 0 ≤ b.yhi then 0 else min (b.ylo ^ 2) (b.yhi ^ 2)) ≤ b.xlo ^ 2 ∧
    b.xhi ^ 2 ≤ 1 - max (b.ylo ^ 2) (b.yhi ^ 2)
  else if b.kind = 1 then
    b.xlo = b.alo ∧ b.xhi = b.ahi ∧ b.yhi ≤ 0 ∧
    1 - (if b.xlo ≤ 0 ∧ 0 ≤ b.xhi then 0 else min (b.xlo ^ 2) (b.xhi ^ 2)) ≤ b.ylo ^ 2 ∧
    b.yhi ^ 2 ≤ 1 - max (b.xlo ^ 2) (b.xhi ^ 2)
  else
    b.ylo = b.alo ∧ b.yhi = b.ahi ∧ 0 ≤ b.xlo ∧
    1 - (if b.ylo ≤ 0 ∧ 0 ≤ b.yhi then 0 else min (b.ylo ^ 2) (b.yhi ^ 2)) ≤ b.xhi ^ 2 ∧
    b.xlo ^ 2 ≤ 1 - max (b.ylo ^ 2) (b.yhi ^ 2))

def a3BoxAt (k : ℕ) : A3Box :=
  match k with
    | 0 => ⟨0, -(4 / 5), -(27 / 40), -(369 / 500), -(3 / 5),
        -(4 / 5), -(27 / 40), 47 / 500, 13 / 20, 3 / 2, 111 / 100, 97 / 100⟩
    | 1 => ⟨0, -(27 / 40), -(11 / 20), -(209 / 250), -(737 / 1000),
        -(27 / 40), -(11 / 20), 2 / 25, 69 / 100, 143 / 100, 28 / 25, 97 / 100⟩
    | 2 => ⟨0, -(11 / 20), -(17 / 40), -(453 / 500), -(167 / 200),
        -(11 / 20), -(17 / 40), 9 / 125, 73 / 100, 137 / 100, 28 / 25, 49 / 50⟩
    | 3 => ⟨0, -(17 / 40), -(3 / 10), -(477 / 500), -(181 / 200),
        -(17 / 40), -(3 / 10), 17 / 250, 77 / 100, 13 / 10, 28 / 25, 99 / 100⟩
    | 4 => ⟨0, -(3 / 10), -(7 / 40), -(197 / 200), -(953 / 1000),
        -(3 / 10), -(7 / 40), 13 / 200, 81 / 100, 123 / 100, 28 / 25, 99 / 100⟩
    | 5 => ⟨0, -(7 / 40), -(1 / 20), -(999 / 1000), -(123 / 125),
        -(7 / 40), -(1 / 20), 63 / 1000, 43 / 50, 117 / 100, 28 / 25, 1⟩
    | 6 => ⟨0, -(1 / 20), 1 / 20, -1, -(499 / 500),
        -(1 / 20), 1 / 20, 51 / 1000, 91 / 100, 111 / 100, 111 / 100, 1⟩
    | 7 => ⟨0, 1 / 20, 3 / 20, -(999 / 1000), -(247 / 250),
        1 / 20, 3 / 20, 51 / 1000, 19 / 20, 53 / 50, 11 / 10, 101 / 100⟩
    | 8 => ⟨1, -(3 / 5), -(12 / 25), -(3 / 5), -(12 / 25),
        -(439 / 500), -(4 / 5), 9 / 125, 63 / 100, 77 / 50, 111 / 100, 24 / 25⟩
    | 9 => ⟨1, -(12 / 25), -(9 / 25), -(12 / 25), -(9 / 25),
        -(933 / 1000), -(877 / 1000), 67 / 1000, 61 / 100, 157 / 100, 11 / 10, 24 / 25⟩
    | 10 => ⟨1, -(9 / 25), -(6 / 25), -(9 / 25), -(6 / 25),
        -(971 / 1000), -(233 / 250), 8 / 125, 61 / 100, 79 / 50, 109 / 100, 24 / 25⟩
    | 11 => ⟨1, -(6 / 25), -(3 / 25), -(6 / 25), -(3 / 25),
        -(993 / 1000), -(97 / 100), 31 / 500, 3 / 5, 159 / 100, 107 / 100, 24 / 25⟩
    | 12 => ⟨1, -(3 / 25), 0, -(3 / 25), 0,
        -1, -(124 / 125), 61 / 1000, 61 / 100, 79 / 50, 53 / 50, 24 / 25⟩
    | 13 => ⟨1, 0, 3 / 25, 0, 3 / 25,
        -1, -(124 / 125), 61 / 1000, 31 / 50, 39 / 25, 21 / 20, 24 / 25⟩
    | 14 => ⟨1, 3 / 25, 6 / 25, 3 / 25, 6 / 25,
        -(993 / 1000), -(97 / 100), 31 / 500, 63 / 100, 153 / 100, 26 / 25, 24 / 25⟩
    | 15 => ⟨1, 6 / 25, 9 / 25, 6 / 25, 9 / 25,
        -(971 / 1000), -(233 / 250), 8 / 125, 13 / 20, 149 / 100, 51 / 50, 24 / 25⟩
    | 16 => ⟨1, 9 / 25, 12 / 25, 9 / 25, 12 / 25,
        -(933 / 1000), -(877 / 1000), 67 / 1000, 67 / 100, 29 / 20, 101 / 100, 24 / 25⟩
    | 17 => ⟨1, 12 / 25, 3 / 5, 12 / 25, 3 / 5,
        -(439 / 500), -(4 / 5), 9 / 125, 7 / 10, 139 / 100, 99 / 100, 24 / 25⟩
    | 18 => ⟨2, -(4 / 5), -(27 / 40), 3 / 5, 369 / 500,
        -(4 / 5), -(27 / 40), 47 / 500, 3 / 4, 131 / 100, 49 / 50, 97 / 100⟩
    | 19 => ⟨2, -(27 / 40), -(11 / 20), 737 / 1000, 209 / 250,
        -(27 / 40), -(11 / 20), 2 / 25, 4 / 5, 61 / 50, 24 / 25, 97 / 100⟩
    | 20 => ⟨2, -(11 / 20), -(17 / 40), 167 / 200, 453 / 500,
        -(11 / 20), -(17 / 40), 9 / 125, 43 / 50, 23 / 20, 47 / 50, 49 / 50⟩
    | 21 => ⟨2, -(17 / 40), -(3 / 10), 181 / 200, 477 / 500,
        -(17 / 40), -(3 / 10), 17 / 250, 23 / 25, 27 / 25, 93 / 100, 99 / 100⟩
    | 22 => ⟨2, -(3 / 10), -(7 / 40), 953 / 1000, 197 / 200,
        -(3 / 10), -(7 / 40), 13 / 200, 49 / 50, 101 / 100, 23 / 25, 99 / 100⟩
    | 23 => ⟨2, -(7 / 40), -(1 / 20), 123 / 125, 999 / 1000,
        -(7 / 40), -(1 / 20), 63 / 1000, 21 / 20, 24 / 25, 23 / 25, 1⟩
    | 24 => ⟨2, -(1 / 20), 1 / 20, 499 / 500, 1,
        -(1 / 20), 1 / 20, 51 / 1000, 111 / 100, 91 / 100, 91 / 100, 1⟩
    | 25 => ⟨2, 1 / 20, 3 / 20, 247 / 250, 999 / 1000,
        1 / 20, 3 / 20, 51 / 1000, 117 / 100, 87 / 100, 91 / 100, 101 / 100⟩
    | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def a3Boxes (i : Fin 26) : A3Box := a3BoxAt i.1

lemma a3Box_ok_p0 {k : ℕ} (hk : k < 6) : a3BoxOk (a3BoxAt k) := by
  interval_cases k <;>
    norm_num [a3BoxAt, a3BoxOk, a3TcR, a3T01cR, a3CmulR, a3ErrK, a3Err01]

lemma a3Box_ok_p1 {k : ℕ} (hk1 : 6 ≤ k) (hk2 : k < 12) : a3BoxOk (a3BoxAt k) := by
  interval_cases k <;>
    norm_num [a3BoxAt, a3BoxOk, a3TcR, a3T01cR, a3CmulR, a3ErrK, a3Err01]

lemma a3Box_ok_p2 {k : ℕ} (hk1 : 12 ≤ k) (hk2 : k < 18) : a3BoxOk (a3BoxAt k) := by
  interval_cases k <;>
    norm_num [a3BoxAt, a3BoxOk, a3TcR, a3T01cR, a3CmulR, a3ErrK, a3Err01]

lemma a3Box_ok_p3 {k : ℕ} (hk1 : 18 ≤ k) (hk2 : k < 22) : a3BoxOk (a3BoxAt k) := by
  interval_cases k <;>
    norm_num [a3BoxAt, a3BoxOk, a3TcR, a3T01cR, a3CmulR, a3ErrK, a3Err01]

lemma a3Box_ok_p4 {k : ℕ} (hk1 : 22 ≤ k) (hk2 : k < 26) : a3BoxOk (a3BoxAt k) := by
  interval_cases k <;>
    norm_num [a3BoxAt, a3BoxOk, a3TcR, a3T01cR, a3CmulR, a3ErrK, a3Err01]


end

end QFT
