import QFT.Envelope.ThreePoint.Trimming
import QFT.Envelope.ThreePoint.Barriers.B2Soundness

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma b3_logBase_sub_strip {a b r : ℝ} (ha : 16 / 100 ≤ a) (hb : b ≤ 101 / 100)
    (hr : r ≤ 1 / 1000000) :
    { Z : Fin 3 → ℂ | ∃ s ∈ Set.Ioo a b, ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < r } ⊆
      TubeDomain logStripBase3 := by
  intro Z ⟨s, hs, hdist⟩ k
  have him_dist : |(Z k).im - (b3SlideLog s k).im| < r := by
    have h1 := Complex.abs_im_le_norm (Z k - b3SlideLog s k)
    rw [← Complex.dist_eq] at h1
    change |(Z k).im - (b3SlideLog s k).im| ≤ dist (Z k) (b3SlideLog s k) at h1
    linarith only [h1, hdist k]
  have hslide : (b3SlideLog s k).im = s * b3ThetaEq := by
    simp only [b3SlideLog, b3CenterLog0, b3SlideDir, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
      zero_add, add_zero]
  have hth := b3_thetaEq_bounds
  have hpi := s62_pi_gt_frac
  rw [hslide, abs_lt] at him_dist
  dsimp only [logStripBase3]
  rw [abs_lt]
  have hs_pos : 0 < s := by linarith only [ha, hs.1]
  have hs_lo : 16 / 100 * (2103300 / 1000000 : ℝ) < s * b3ThetaEq := by
    nlinarith only [ha, hs.1, hth.1]
  have hs_hi : s * b3ThetaEq < 101 / 100 * (2103301 / 1000000 : ℝ) := by
    nlinarith only [hb, hs.2, hth.2, hs_pos]
  constructor <;> linarith only [him_dist.1, him_dist.2, hr, hs_lo, hs_hi, hpi]

lemma b3DomUW_open_and_sub_cut :
    IsOpen b3DomUW ∧ b3DomUW ⊆ invariantCutDomain3 := by
  have heq : { Z : Fin 3 → ℂ | ∃ s ∈ Set.Ioo (169 / 1000 : ℝ) (10008 / 10000),
      ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < 1 / 5000000000 } =
      { Z : Fin 3 → ℂ | ∃ s ∈ Set.Ioo (169 / 1000 : ℝ) (10008 / 10000),
      ∀ k : Fin 3, dist (Z k) (b3CenterLog0 k + s • b3SlideDir k) < 1 / 5000000000 } := by
    ext Z; simp only [Set.mem_ofPred_eq, b3SlideLog, Complex.real_smul]
  rw [b3DomUW, heq]
  refine s62_isOpen_invExpMap3_of_sub_strip s62_isOpen_logTubular ?_
  have hs := b3_logBase_sub_strip (a := 169 / 1000) (b := 10008 / 10000) (r := 1 / 5000000000)
    (by norm_num) (by norm_num) (by norm_num)
  simpa only [b3SlideLog, Complex.real_smul] using hs

lemma b3LogTube3_sub_strip : b3LogTube3 ⊆ TubeDomain logStripBase3 :=
  b3_logBase_sub_strip (by norm_num) (by norm_num) (by norm_num)

lemma b3PierceTube3_open : IsOpen b3PierceTube3 := by
  have heq : b3LogTube3 = { Z : Fin 3 → ℂ | ∃ s ∈ Set.Ioo (17 / 100 : ℝ) (10005 / 10000),
      ∀ k : Fin 3, dist (Z k) (b3CenterLog0 k + s • b3SlideDir k) < 1 / 10000000000 } := by
    ext Z; simp only [b3LogTube3, Set.mem_ofPred_eq, b3SlideLog, Complex.real_smul]
  rw [b3PierceTube3, heq]
  refine (s62_isOpen_invExpMap3_of_sub_strip s62_isOpen_logTubular ?_).1
  simpa only [b3LogTube3, b3SlideLog, Complex.real_smul] using b3LogTube3_sub_strip

lemma b3PierceTube3_sub_cut : b3PierceTube3 ⊆ invariantCutDomain3 :=
  fun _ ⟨_, hZ, h⟩ => h ▸ invExpMap3_mem_invariantCutDomain3 (b3LogTube3_sub_strip hZ)

lemma b3PierceTube3_sub_domU : b3PierceTube3 ⊆ b3DomUW := by
  rintro _ ⟨Z, ⟨s, hs, hdist⟩, rfl⟩
  exact ⟨Z, ⟨s, ⟨by linarith only [hs.1], by linarith only [hs.2]⟩,
    fun k => by linarith only [hdist k]⟩, rfl⟩

lemma b3PierceTube3_connected : IsConnected b3PierceTube3 := by
  have hne : b3LogTube3.Nonempty :=
    ⟨b3SlideLog (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, fun k => by rw [dist_self]; norm_num⟩
  have hconv : Convex ℝ b3LogTube3 := by
    have heq : b3LogTube3 = { Z : Fin 3 → ℂ | ∃ s ∈ Set.Ioo (17 / 100 : ℝ) (10005 / 10000),
        ∀ k : Fin 3, dist (Z k) (b3CenterLog0 k + s • b3SlideDir k) < 1 / 10000000000 } := by
      ext Z; simp only [b3LogTube3, Set.mem_ofPred_eq, b3SlideLog, Complex.real_smul]
    rw [heq]; exact s62_convex_logTubular
  exact ⟨⟨_, hne.some, hne.some_mem, rfl⟩,
    hconv.isPreconnected.image invExpMap3 continuous_invExpMap3.continuousOn⟩

lemma b3BaseB0_open : IsOpen b3BaseB0 := by
  have heq : b3LogBaseB0 = { Z : Fin 3 → ℂ | ∃ s ∈ Set.Ioo (171 / 1000 : ℝ) (179 / 1000),
      ∀ k : Fin 3, dist (Z k) (b3CenterLog0 k + s • b3SlideDir k) < 1 / 10000000000 } := by
    ext Z; simp only [b3LogBaseB0, Set.mem_ofPred_eq, b3SlideLog, Complex.real_smul]
  rw [b3BaseB0, heq]
  refine (s62_isOpen_invExpMap3_of_sub_strip s62_isOpen_logTubular ?_).1
  have hs := b3_logBase_sub_strip (a := 171 / 1000) (b := 179 / 1000) (r := 1 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num)
  simpa only [b3SlideLog, Complex.real_smul] using hs

lemma b3BaseB0_ne : b3BaseB0.Nonempty :=
  ⟨invExpMap3 (b3SlideLog (175 / 1000)), b3SlideLog (175 / 1000),
    ⟨175 / 1000, ⟨by norm_num, by norm_num⟩, fun _ => by rw [dist_self]; norm_num⟩, rfl⟩

lemma b3_mu0_norm_sq : b3Mu0 * starRingEnd ℂ b3Mu0 = 1 ∧ ‖b3Mu0‖ = 1 := by
  have hmul : b3Mu0 * starRingEnd ℂ b3Mu0 = 1 := by
    have hm : b3Mu0 = (((1659 : ℝ) : ℂ) - ((2900 : ℝ) : ℂ) * Complex.I) / ((3341 : ℝ) : ℂ) :=
      rfl
    rw [hm, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
    calc ((((1659 : ℝ) : ℂ) - ((2900 : ℝ) : ℂ) * Complex.I) / ((3341 : ℝ) : ℂ)) *
          ((((1659 : ℝ) : ℂ) + ((2900 : ℝ) : ℂ) * Complex.I) / ((3341 : ℝ) : ℂ))
        = ((((1659 : ℝ) : ℂ) ^ 2 - ((2900 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2) /
            ((3341 : ℝ) : ℂ) ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hns : ‖b3Mu0‖ ^ 2 = 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3Mu0]; norm_num
  exact ⟨hmul, by nlinarith only [hns, norm_nonneg b3Mu0]⟩

lemma b3_polyP_bound {v : ℂ} (hv : ‖v‖ ≤ 1005 / 1000) :
    ‖b3PolyP v‖ ≤ 74 / 100 := by
  have hc1 : ‖b3C1‖ ≤ 466 / 1000 := by
    have hsq : ‖b3C1‖ ^ 2 ≤ (466 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C1]; norm_num
    nlinarith only [hsq, norm_nonneg b3C1]
  have hc2 : ‖b3C2‖ ≤ 136 / 1000 := by
    have hsq : ‖b3C2‖ ^ 2 ≤ (136 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C2]; norm_num
    nlinarith only [hsq, norm_nonneg b3C2]
  have hc3 : ‖b3C3‖ ≤ 131 / 1000 := by
    have hsq : ‖b3C3‖ ^ 2 ≤ (131 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C3]; norm_num
    nlinarith only [hsq, norm_nonneg b3C3]
  have h1 : ‖b3C1 * v‖ ≤ (466 / 1000) * (1005 / 1000) := by
    rw [norm_mul]; exact mul_le_mul hc1 hv (norm_nonneg _) (by norm_num)
  have h2 : ‖b3C2 * v ^ 2‖ ≤ (136 / 1000) * (1005 / 1000) ^ 2 := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul hc2 (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity) (by norm_num)
  have h3 : ‖b3C3 * v ^ 3‖ ≤ (131 / 1000) * (1005 / 1000) ^ 3 := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul hc3 (pow_le_pow_left₀ (norm_nonneg _) hv 3) (by positivity) (by norm_num)
  have ht1 := norm_add_le (b3C1 * v + b3C2 * v ^ 2) (b3C3 * v ^ 3)
  have ht2 := norm_add_le (b3C1 * v) (b3C2 * v ^ 2)
  change ‖b3C1 * v + b3C2 * v ^ 2 + b3C3 * v ^ 3‖ ≤ 74 / 100
  linarith only [ht1, ht2, h1, h2, h3]

private lemma b3_paramS_sub_norm {Z : Fin 3 → ℂ} {s r : ℝ}
    (hs : s ∈ Set.Ioo (16 / 100 : ℝ) (101 / 100)) (hr : r ≤ 1 / 1000000)
    (hdist : ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < r) :
    ‖b3ParamS (invExpMap3 Z) - (s : ℂ)‖ ≤ r / 2 := by
  have hstrip := b3_logBase_sub_strip (by norm_num) (by norm_num) hr ⟨s, hs, hdist⟩
  have hinv := invLogMap3_invExpMap3 hstrip
  have hth := b3_thetaEq_bounds
  have hth_ne : ((b3ThetaEq : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him; linarith only [hth.1, him]
  have hth_re_ne : (b3ThetaEq : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith only [hth.1])
  have heq : b3ParamS (invExpMap3 Z) - (s : ℂ) =
      ((Z 0 - b3SlideLog s 0) + (Z 1 - b3SlideLog s 1) + (Z 2 - b3SlideLog s 2)) /
        (3 * ((b3ThetaEq : ℂ) * Complex.I)) := by
    dsimp [b3ParamS]; rw [hinv]
    have hs_eq : ∀ k : Fin 3, b3SlideLog s k = (Real.log 65 : ℂ) +
        (s : ℂ) * ((b3ThetaEq : ℂ) * Complex.I) := fun k => rfl
    rw [hs_eq 0, hs_eq 1, hs_eq 2]
    field_simp [hth_re_ne, Complex.I_ne_zero]
    ring
  rw [heq, norm_div]
  have hden : (6 : ℝ) ≤ ‖3 * ((b3ThetaEq : ℂ) * Complex.I)‖ := by
    rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg (by linarith only [hth.1])]
    linarith only [hth.1]
  have hr0 : 0 ≤ r := by
    have h0 := hdist 0
    rw [Complex.dist_eq] at h0
    exact le_trans (norm_nonneg _) h0.le
  have hnum : ‖(Z 0 - b3SlideLog s 0) + (Z 1 - b3SlideLog s 1) + (Z 2 - b3SlideLog s 2)‖ ≤
      3 * r := by
    have t1 := norm_add_le ((Z 0 - b3SlideLog s 0) + (Z 1 - b3SlideLog s 1)) (Z 2 - b3SlideLog s 2)
    have t2 := norm_add_le (Z 0 - b3SlideLog s 0) (Z 1 - b3SlideLog s 1)
    have d0 : ‖Z 0 - b3SlideLog s 0‖ < r := by rw [← Complex.dist_eq]; exact hdist 0
    have d1 : ‖Z 1 - b3SlideLog s 1‖ < r := by rw [← Complex.dist_eq]; exact hdist 1
    have d2 : ‖Z 2 - b3SlideLog s 2‖ < r := by rw [← Complex.dist_eq]; exact hdist 2
    linarith only [t1, t2, d0, d1, d2]
  have h1 : ‖(Z 0 - b3SlideLog s 0) + (Z 1 - b3SlideLog s 1) + (Z 2 - b3SlideLog s 2)‖ /
      ‖3 * ((b3ThetaEq : ℂ) * Complex.I)‖ ≤ (3 * r) / 6 :=
    div_le_div₀ (by positivity) hnum (by norm_num) hden
  linarith only [h1]

private lemma b3_paramS_bound {W : Fin 3 → ℂ} (hW : W ∈ b3DomUW) :
    ‖b3ParamS W‖ ≤ 1001 / 1000 := by
  rcases hW with ⟨Z, ⟨s, hs, hdist⟩, rfl⟩
  have hd := b3_paramS_sub_norm ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    (by norm_num) hdist
  have htri : ‖b3ParamS (invExpMap3 Z)‖ ≤ ‖(s : ℂ)‖ + ‖b3ParamS (invExpMap3 Z) - (s : ℂ)‖ := by
    have hid : b3ParamS (invExpMap3 Z) = (s : ℂ) + (b3ParamS (invExpMap3 Z) - (s : ℂ)) := by ring
    nth_rw 1 [hid]; exact norm_add_le _ _
  have hs_n : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith only [hs.1])]
  linarith only [htri, hs_n, hd, hs.2]

lemma b3HartogsDisc_zero (W : Fin 3 → ℂ) : b3HartogsDisc W 0 = W := by
  ext k
  simp [b3HartogsDisc, b3PolyP, b3CayleySq]

private lemma b3_contDiffOn_invLogMap3 :
    ContDiffOn ℂ 1 invLogMap3 invariantCutDomain3 := by
  rw [contDiffOn_pi]
  intro k
  have hlog : ContDiffOn ℂ 1 Complex.log Complex.slitPlane :=
    DifferentiableOn.contDiffOn
      (fun _ hz => (Complex.differentiableAt_log hz).differentiableWithinAt)
      Complex.isOpen_slitPlane
  have hneg : ContDiffOn ℂ 1 (fun W : Fin 3 → ℂ => -W k) invariantCutDomain3 :=
    (contDiff_neg.comp (contDiff_apply ℂ (fun _ => ℂ) k)).contDiffOn
  refine hlog.comp hneg fun W hW => ?_
  exact notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k)

lemma b3HartogsDisc_contDiffOn :
    ContDiffOn ℂ 1 (Function.uncurry b3HartogsDisc)
      (b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) := by
  rw [contDiffOn_pi]
  intro k
  have hW : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => p.1 k)
      (b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) :=
    ((contDiff_apply ℂ (fun _ => ℂ) k).comp contDiff_fst).contDiffOn
  have hlog : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => invLogMap3 p.1)
      (b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) :=
    b3_contDiffOn_invLogMap3.comp contDiff_fst.contDiffOn fun p hp =>
      b3DomUW_open_and_sub_cut.2 hp.1
  have hlog_j : ∀ j : Fin 3, ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => invLogMap3 p.1 j)
      (b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) := fun j =>
    (contDiff_apply ℂ (fun _ => ℂ) j).contDiffOn.comp hlog fun _ _ => Set.mem_univ _
  have hs : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => b3ParamS p.1)
      (b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) := by
    dsimp [b3ParamS]
    exact (((((hlog_j 0).add (hlog_j 1)).add (hlog_j 2)).div_const 3).sub
      contDiffOn_const).div_const _
  have hv : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => s62Omega ^ (k : ℕ) * p.2)
      (b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) :=
    (contDiff_const.mul contDiff_snd).contDiffOn
  have hp : ContDiffOn ℂ 1
      (fun p : (Fin 3 → ℂ) × ℂ => b3PolyP (s62Omega ^ (k : ℕ) * p.2))
      (b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) := by
    dsimp [b3PolyP]
    exact ((contDiffOn_const.mul hv).add (contDiffOn_const.mul (hv.pow 2))).add
      (contDiffOn_const.mul (hv.pow 3))
  have hh : ContDiffOn ℂ 1
      (fun p : (Fin 3 → ℂ) × ℂ => b3ParamS p.1 * b3PolyP (s62Omega ^ (k : ℕ) * p.2))
      (b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) := hs.mul hp
  have hnum : ContDiffOn ℂ 1
      (fun p : (Fin 3 → ℂ) × ℂ =>
        1 + b3Mu0 * (b3ParamS p.1 * b3PolyP (s62Omega ^ (k : ℕ) * p.2)))
      (b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) :=
    contDiffOn_const.add (contDiffOn_const.mul hh)
  have hden : ContDiffOn ℂ 1
      (fun p : (Fin 3 → ℂ) × ℂ =>
        1 - starRingEnd ℂ b3Mu0 * (b3ParamS p.1 * b3PolyP (s62Omega ^ (k : ℕ) * p.2)))
      (b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) :=
    contDiffOn_const.sub (contDiffOn_const.mul hh)
  have hne : ∀ p ∈ b3DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000),
      1 - starRingEnd ℂ b3Mu0 * (b3ParamS p.1 * b3PolyP (s62Omega ^ (k : ℕ) * p.2)) ≠ 0 := by
    intro p hp_mem h0
    have hvu : ‖s62Omega ^ (k : ℕ) * p.2‖ ≤ 1005 / 1000 := by
      rw [norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul]
      have hb := hp_mem.2
      rw [Metric.mem_ball, dist_zero_right] at hb
      exact hb.le
    have hp_b := b3_polyP_bound hvu
    have hs_b := b3_paramS_bound hp_mem.1
    have hmu : ‖starRingEnd ℂ b3Mu0‖ = 1 := by
      rw [Complex.norm_conj]; exact b3_mu0_norm_sq.2
    have hmul : ‖starRingEnd ℂ b3Mu0 * (b3ParamS p.1 * b3PolyP (s62Omega ^ (k : ℕ) * p.2))‖ <
        1 := by
      rw [norm_mul, norm_mul, hmu, one_mul]
      have hprod := mul_le_mul hs_b hp_b (norm_nonneg _) (by norm_num)
      linarith only [hprod]
    have h1 : starRingEnd ℂ b3Mu0 * (b3ParamS p.1 * b3PolyP (s62Omega ^ (k : ℕ) * p.2)) = 1 :=
      (sub_eq_zero.mp h0).symm
    rw [h1, norm_one] at hmul
    exact lt_irrefl 1 hmul
  exact hW.mul ((hnum.div hden hne).pow 2)

private lemma b3_paramS_perm (π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    b3ParamS (permInv3 π W) = b3ParamS W := by
  dsimp [b3ParamS, permInv3, invLogMap3]
  let e : Fin 3 ≃ Fin 3 :=
    (Equiv.addRight (2 : Fin 3)).trans (π.trans (Equiv.addRight (1 : Fin 3)))
  have hsum := Equiv.sum_comp e (fun j : Fin 3 => Complex.log (-W j))
  have h012 : Complex.log (-W (π 2 + 1)) + Complex.log (-W (π 0 + 1)) +
      Complex.log (-W (π 1 + 1)) =
      Complex.log (-W 0) + Complex.log (-W 1) + Complex.log (-W 2) := by
    simpa [e, Fin.sum_univ_three] using hsum
  rw [h012]

lemma b3_pierceTube3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ b3PierceTube3) : permInv3 π W ∈ b3PierceTube3 := by
  rcases hW with ⟨Z, ⟨s, hs, hdist⟩, rfl⟩
  refine ⟨fun k => Z (π (k + 2) + 1), ⟨s, hs, fun k => ?_⟩, ?_⟩
  · simpa [b3SlideLog, b3CenterLog0, b3SlideDir] using hdist (π (k + 2) + 1)
  · ext k; simp [permInv3, invExpMap3]

def b3CycPerm : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private lemma b3CycPerm_apply (x : Fin 3) : b3CycPerm x = x + 1 := by
  fin_cases x <;> decide

lemma b3_hartogsDisc_cyc_equiv (W : Fin 3 → ℂ) (u : ℂ) (m : Fin 3) :
    b3HartogsDisc W (s62Omega ^ (m : ℕ) * u) =
      permInv3 (b3CycPerm ^ (m : ℕ)) (b3HartogsDisc (permInv3 (b3CycPerm ^ (m : ℕ))⁻¹ W) u) := by
  ext k
  have hidx1 : (b3CycPerm ^ (m : ℕ)) (k + 2) + 1 = k + m := by
    fin_cases m <;> fin_cases k <;>
      simp [pow_zero, pow_one, pow_two, b3CycPerm_apply]
  have hidx2 : (b3CycPerm ^ (m : ℕ))⁻¹ ((k + m) + 2) + 1 = k := by
    have heq : (b3CycPerm ^ (m : ℕ)) (k + 2) = (k + m) + 2 := by
      fin_cases m <;> fin_cases k <;>
        simp [pow_zero, pow_one, pow_two, b3CycPerm_apply]
    have hinv : (b3CycPerm ^ (m : ℕ))⁻¹ ((k + m) + 2) = k + 2 :=
      (b3CycPerm ^ (m : ℕ)).symm_apply_eq.mpr heq.symm
    rw [hinv]; simp [s62_fin3_add21]
  have heq_om : s62Omega ^ (k : ℕ) * (s62Omega ^ (m : ℕ) * u) =
      s62Omega ^ ((k + m : Fin 3) : ℕ) * u := by
    have hc := s62Omega_cube
    rcases s62_fin3_cases k with rfl | rfl | rfl <;> rcases s62_fin3_cases m with rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · rw [show ((1 + 1 : Fin 3) : ℕ) = 2 from rfl]
      simp only [Fin.val_one, pow_one]; ring
    · rw [show ((1 + 2 : Fin 3) : ℕ) = 0 from rfl]
      simp only [Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
      calc s62Omega * (s62Omega ^ 2 * u) = s62Omega ^ 3 * u := by ring
        _ = u := by rw [hc, one_mul]
    · simp
    · rw [show ((2 + 1 : Fin 3) : ℕ) = 0 from rfl]
      simp only [Fin.val_two, Fin.val_one, pow_zero, pow_one, one_mul]
      calc s62Omega ^ 2 * (s62Omega * u) = s62Omega ^ 3 * u := by ring
        _ = u := by rw [hc, one_mul]
    · rw [show ((2 + 2 : Fin 3) : ℕ) = 1 from rfl]
      simp only [Fin.val_two, pow_one]
      calc s62Omega ^ 2 * (s62Omega ^ 2 * u) = s62Omega ^ 3 * (s62Omega * u) := by ring
        _ = s62Omega * u := by rw [hc, one_mul]
  have hinv_sym : (b3CycPerm ^ (m : ℕ))⁻¹ = (b3CycPerm ^ (m : ℕ)).symm := rfl
  dsimp [b3HartogsDisc, permInv3]
  rw [hidx1, ← hinv_sym]
  change W k * b3CayleySq (b3ParamS W * b3PolyP (s62Omega ^ (k : ℕ) * (s62Omega ^ (m : ℕ) * u))) =
    W ((b3CycPerm ^ (m : ℕ))⁻¹ ((k + m) + 2) + 1) *
      b3CayleySq (b3ParamS (permInv3 (b3CycPerm ^ (m : ℕ))⁻¹ W) *
        b3PolyP (s62Omega ^ ((k + m : Fin 3) : ℕ) * u))
  rw [hidx2, b3_paramS_perm, heq_om]

lemma b3_tube_disc_approx {Z : Fin 3 → ℂ} {s : ℝ}
    (hs : s ∈ Set.Ioo (17 / 100 : ℝ) (10005 / 10000))
    (hdist : ∀ j : Fin 3, dist (Z j) (b3SlideLog s j) < 1 / 10000000000)
    {u : ℂ} (hu : ‖u‖ ≤ 1) (k : Fin 3) :
    let W_sp : Fin 3 → ℂ := fun j =>
      (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) *
        b3CayleySq ((s : ℂ) * b3PolyP (s62Omega ^ (j : ℕ) * u))
    s62Norm1 (b3HartogsDisc (invExpMap3 Z) u k - W_sp k) ≤ s62Scale 4 := by
  intro W_sp
  let W := invExpMap3 Z
  have hstrip := b3LogTube3_sub_strip ⟨s, hs, hdist⟩
  have hW_mem : W ∈ b3DomUW := b3PierceTube3_sub_domU ⟨Z, ⟨s, hs, hdist⟩, rfl⟩
  have hZ_k : ‖Z k - b3SlideLog s k‖ ≤ 1 / 10000000000 := by
    rw [← Complex.dist_eq]; exact (hdist k).le
  have hW_sp0 : (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) =
      invExpMap3 (b3SlideLog s) k := by
    dsimp [invExpMap3, b3SlideLog, b3CenterLog0, b3SlideDir]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 65)]
    push_cast; ring_nf
  have hW_err : ‖W k - (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I)‖ ≤
      13 / 1000000000 := by
    rw [hW_sp0]
    dsimp [W, invExpMap3]
    have h1 : -Complex.exp (Z k) - -Complex.exp (b3SlideLog s k) =
        -Complex.exp (b3SlideLog s k) * (Complex.exp (Z k - b3SlideLog s k) - 1) := by
      rw [neg_mul, mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]; ring
    rw [h1, norm_mul, norm_neg, Complex.norm_exp]
    have hre : (b3SlideLog s k).re = Real.log 65 := by
      simp only [b3SlideLog, b3CenterLog0, b3SlideDir, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, Real.exp_log (by norm_num)]
    have he2 := s62_exp_sub_one_le (by linarith only [hZ_k] : ‖Z k - b3SlideLog s k‖ ≤ 1 / 2)
    have hmul := mul_le_mul_of_nonneg_left (by linarith only [he2, hZ_k] :
      ‖Complex.exp (Z k - b3SlideLog s k) - 1‖ ≤ 2 * (1 / 10000000000)) (by norm_num : (0 : ℝ) ≤ 65)
    linarith only [hmul]
  have hs_err : ‖b3ParamS W - (s : ℂ)‖ ≤ 1 / 20000000000 :=
    (b3_paramS_sub_norm ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      (by norm_num) hdist).trans (by norm_num)
  let v := s62Omega ^ (k : ℕ) * u
  have hv : ‖v‖ ≤ 1 := by
    dsimp [v]; rw [norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul]; exact hu
  have hp_b := b3_polyP_bound (hv.trans (by norm_num))
  let h1 := b3ParamS W * b3PolyP v
  let h2 := (s : ℂ) * b3PolyP v
  have hh1_b : ‖h1‖ ≤ 75 / 100 := by
    dsimp [h1]; rw [norm_mul]
    have hs_b := b3_paramS_bound hW_mem
    have hp := mul_le_mul hs_b hp_b (norm_nonneg _) (by norm_num)
    linarith only [hp]
  have hh2_b : ‖h2‖ ≤ 75 / 100 := by
    dsimp [h2]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hs.1])]
    have hp := mul_le_mul hs.2.le hp_b (norm_nonneg _) (by norm_num)
    linarith only [hp]
  have hdiff_h : ‖h1 - h2‖ ≤ 1 / 20000000000 := by
    dsimp [h1, h2]; rw [← sub_mul, norm_mul]
    have hp := mul_le_mul hs_err hp_b (norm_nonneg _) (by norm_num)
    linarith only [hp]
  have hB_lb : ∀ z : ℂ, ‖z‖ ≤ 75 / 100 → (1 / 4 : ℝ) ≤ ‖1 - starRingEnd ℂ b3Mu0 * z‖ := by
    intro z hz
    have hmu : ‖starRingEnd ℂ b3Mu0‖ = 1 := by rw [Complex.norm_conj]; exact b3_mu0_norm_sq.2
    have htri := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ b3Mu0 * z)
    rw [norm_one, norm_mul, hmu, one_mul] at htri
    linarith only [htri, hz]
  have hA_ub : ∀ z : ℂ, ‖z‖ ≤ 75 / 100 → ‖1 + b3Mu0 * z‖ ≤ 7 / 4 := by
    intro z hz
    have htri := norm_add_le (1 : ℂ) (b3Mu0 * z)
    rw [norm_one, norm_mul, b3_mu0_norm_sq.2, one_mul] at htri
    linarith only [htri, hz]
  have hq_diff : ∀ z1 z2 : ℂ, ‖z1‖ ≤ 75 / 100 → ‖z2‖ ≤ 75 / 100 →
      ‖(1 + b3Mu0 * z1) / (1 - starRingEnd ℂ b3Mu0 * z1) -
        (1 + b3Mu0 * z2) / (1 - starRingEnd ℂ b3Mu0 * z2)‖ ≤ 32 * ‖z1 - z2‖ := by
    intro z1 z2 hz1 hz2
    have hb1 : (1 - starRingEnd ℂ b3Mu0 * z1) ≠ 0 := by
      intro h0; have := hB_lb z1 hz1; rw [h0, norm_zero] at this; linarith
    have hb2 : (1 - starRingEnd ℂ b3Mu0 * z2) ≠ 0 := by
      intro h0; have := hB_lb z2 hz2; rw [h0, norm_zero] at this; linarith
    have hid : (1 + b3Mu0 * z1) / (1 - starRingEnd ℂ b3Mu0 * z1) -
        (1 + b3Mu0 * z2) / (1 - starRingEnd ℂ b3Mu0 * z2) =
        ((b3Mu0 + starRingEnd ℂ b3Mu0) * (z1 - z2)) /
          ((1 - starRingEnd ℂ b3Mu0 * z1) * (1 - starRingEnd ℂ b3Mu0 * z2)) := by
      rw [div_sub_div _ _ hb1 hb2]; congr 1; ring
    rw [hid, norm_div, norm_mul, norm_mul]
    have hmu_s : ‖b3Mu0 + starRingEnd ℂ b3Mu0‖ ≤ 2 := by
      have h1 := norm_add_le b3Mu0 (starRingEnd ℂ b3Mu0)
      rw [Complex.norm_conj, b3_mu0_norm_sq.2] at h1; linarith only [h1]
    have hden_p : (1 / 16 : ℝ) ≤
        ‖1 - starRingEnd ℂ b3Mu0 * z1‖ * ‖1 - starRingEnd ℂ b3Mu0 * z2‖ := by
      have b1 := hB_lb z1 hz1; have b2 := hB_lb z2 hz2; nlinarith only [b1, b2]
    have hnum_p : ‖b3Mu0 + starRingEnd ℂ b3Mu0‖ * ‖z1 - z2‖ ≤ 2 * ‖z1 - z2‖ :=
      mul_le_mul_of_nonneg_right hmu_s (norm_nonneg _)
    have hdv := div_le_div₀ (by positivity) hnum_p (by norm_num) hden_p
    linarith only [hdv]
  have hq_ub : ∀ z : ℂ, ‖z‖ ≤ 75 / 100 →
      ‖(1 + b3Mu0 * z) / (1 - starRingEnd ℂ b3Mu0 * z)‖ ≤ 7 := by
    intro z hz
    rw [norm_div]
    exact (div_le_div₀ (by positivity) (hA_ub z hz) (by norm_num) (hB_lb z hz)).trans (by norm_num)
  have hf_diff : ‖b3CayleySq h1 - b3CayleySq h2‖ ≤ 14 * 32 * ‖h1 - h2‖ := by
    dsimp [b3CayleySq]
    have hid : ((1 + b3Mu0 * h1) / (1 - starRingEnd ℂ b3Mu0 * h1)) ^ 2 -
        ((1 + b3Mu0 * h2) / (1 - starRingEnd ℂ b3Mu0 * h2)) ^ 2 =
        ((1 + b3Mu0 * h1) / (1 - starRingEnd ℂ b3Mu0 * h1) -
          (1 + b3Mu0 * h2) / (1 - starRingEnd ℂ b3Mu0 * h2)) *
        ((1 + b3Mu0 * h1) / (1 - starRingEnd ℂ b3Mu0 * h1) +
          (1 + b3Mu0 * h2) / (1 - starRingEnd ℂ b3Mu0 * h2)) := by ring
    rw [hid, norm_mul]
    have hsum : ‖(1 + b3Mu0 * h1) / (1 - starRingEnd ℂ b3Mu0 * h1) +
        (1 + b3Mu0 * h2) / (1 - starRingEnd ℂ b3Mu0 * h2)‖ ≤ 14 :=
      (norm_add_le _ _).trans (by linarith only [hq_ub h1 hh1_b, hq_ub h2 hh2_b])
    have hm := mul_le_mul (hq_diff h1 h2 hh1_b hh2_b) hsum (norm_nonneg _) (by positivity)
    linarith only [hm]
  have hf2_ub : ‖b3CayleySq h2‖ ≤ 49 := by
    dsimp [b3CayleySq]; rw [norm_pow]
    have := hq_ub h2 hh2_b
    nlinarith only [this, norm_nonneg ((1 + b3Mu0 * h2) / (1 - starRingEnd ℂ b3Mu0 * h2))]
  have hW_n : ‖W k‖ ≤ 66 := by
    have htri : ‖W k‖ ≤ ‖W k - (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I)‖ +
        ‖(-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I)‖ := by
      have hid : W k = (W k - (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I)) +
          (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) := by ring
      nth_rw 1 [hid]; exact norm_add_le _ _
    have hn65 : ‖(-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I)‖ = 65 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
    linarith only [htri, hW_err, hn65]
  have htot : ‖b3HartogsDisc W u k - W_sp k‖ ≤ 66 * (14 * 32 * (1 / 20000000000)) +
      (13 / 1000000000) * 49 := by
    dsimp [b3HartogsDisc, W_sp, v, h1, h2]
    have hid : W k * b3CayleySq (b3ParamS W * b3PolyP v) -
        (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) *
          b3CayleySq ((s : ℂ) * b3PolyP v) =
        W k * (b3CayleySq h1 - b3CayleySq h2) +
          (W k - (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I)) *
            b3CayleySq h2 := by
      dsimp [h1, h2]; ring
    rw [hid]
    have ht := norm_add_le (W k * (b3CayleySq h1 - b3CayleySq h2))
      ((W k - (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I)) * b3CayleySq h2)
    rw [norm_mul, norm_mul] at ht
    have p1 := mul_le_mul hW_n (by linarith only [hf_diff, hdiff_h] :
      ‖b3CayleySq h1 - b3CayleySq h2‖ ≤ 14 * 32 * (1 / 20000000000)) (norm_nonneg _)
      (by norm_num)
    have p2 := mul_le_mul hW_err hf2_ub (norm_nonneg _) (by norm_num)
    linarith only [ht, p1, p2]
  have hn1 := s62_norm1_le (b3HartogsDisc W u k - W_sp k)
  have h1' := mul_le_mul_of_nonneg_left htot (by norm_num : (0 : ℝ) ≤ 71 / 50)
  have h4 : s62Scale 4 = 4 / 1000000 := by dsimp [s62Scale]; norm_num
  rw [h4]
  linarith only [hn1, h1']

private lemma b3_sqrt3_bounds :
    (1732050 / 1000000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1732051 / 1000000 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  exact ⟨by nlinarith only [hsq, hnn], by nlinarith only [hsq, hnn]⟩

lemma s62_norm_of_re_im_le {z : ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hre : |z.re| ≤ a) (him : |z.im| ≤ a) : ‖z‖ ≤ (3 / 2 : ℝ) * a := by
  have hsq : ‖z‖ ^ 2 ≤ ((3 / 2 : ℝ) * a) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith only [abs_le.mp hre, abs_le.mp him, ha]
  nlinarith only [hsq, norm_nonneg z, ha]

private lemma s62B3_cmulD_norm (a b : S62C) :
    ‖s62ToC (s62CmulD a b) - s62ToC a * s62ToC b‖ ≤ 3 / 2000000 := by
  have hre : |(s62ToC (s62CmulD a b) - s62ToC a * s62ToC b).re| ≤ 1 / 1000000 := by
    have h1 := s62_re_le_norm1 (s62ToC (s62CmulD a b) - s62ToC a * s62ToC b)
    have h2 := s62_norm1_cmulD_sub a b
    have h3 : (s62ToC (s62CmulD a b) - s62ToC a * s62ToC b).re =
        ((((a.1 * b.1 - a.2 * b.2) / s62D : Int) : ℝ) -
          ((a.1 * b.1 - a.2 * b.2 : Int) : ℝ) / (s62D : ℝ)) / 1000000 := by
      simp [s62CmulD, s62ToC, s62Scale, s62D]; ring
    rw [h3, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    exact div_le_div_of_nonneg_right (s62_abs_ediv_sub_le (n := a.1 * b.1 - a.2 * b.2)
      (by decide : (0 : Int) < s62D)) (by norm_num)
  have him : |(s62ToC (s62CmulD a b) - s62ToC a * s62ToC b).im| ≤ 1 / 1000000 := by
    have h3 : (s62ToC (s62CmulD a b) - s62ToC a * s62ToC b).im =
        ((((a.1 * b.2 + a.2 * b.1) / s62D : Int) : ℝ) -
          ((a.1 * b.2 + a.2 * b.1 : Int) : ℝ) / (s62D : ℝ)) / 1000000 := by
      simp [s62CmulD, s62ToC, s62Scale, s62D]; ring
    rw [h3, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    exact div_le_div_of_nonneg_right (s62_abs_ediv_sub_le (n := a.1 * b.2 + a.2 * b.1)
      (by decide : (0 : Int) < s62D)) (by norm_num)
  exact (s62_norm_of_re_im_le (by norm_num) hre him).trans (by norm_num)

private lemma s62_norm1_omPow_sub (k : Fin 3) :
    s62Norm1 (s62ToC (s62OmPow k.1) - s62Omega ^ (k : ℕ)) ≤ s62Scale 1 := by
  have hs3 := b3_sqrt3_bounds
  rcases s62_fin3_cases k with rfl | rfl | rfl
  · rw [Fin.val_zero, show s62ToC (s62OmPow 0) - s62Omega ^ 0 = 0 by
      simp [s62OmPow, s62ToC, s62Scale]]
    simp [s62Norm1, s62Scale]
  · rw [Fin.val_one]
    have hre : (s62ToC (s62OmPow 1) - s62Omega ^ 1).re = 0 := by
      simp [s62OmPow, s62ToC, s62Scale, s62Omega]; ring
    have him : |(s62ToC (s62OmPow 1) - s62Omega ^ 1).im| ≤ s62Scale 1 := by
      have him_eq : (s62ToC (s62OmPow 1) - s62Omega ^ 1).im =
          866025 / 1000000 - Real.sqrt 3 / 2 := by
        simp [s62OmPow, s62ToC, s62Scale, s62Omega]
      rw [him_eq, abs_le]; dsimp [s62Scale]; push_cast; constructor <;> linarith only [hs3.1, hs3.2]
    dsimp [s62Norm1]; rw [← Complex.sub_re, hre, ← Complex.sub_im, abs_zero, zero_add]; exact him
  · rw [Fin.val_two]
    have hre : (s62ToC (s62OmPow 2) - s62Omega ^ 2).re = 0 := by
      rw [s62Omega_sq]; simp [s62OmPow, s62ToC, s62Scale]; norm_num
    have him : |(s62ToC (s62OmPow 2) - s62Omega ^ 2).im| ≤ s62Scale 1 := by
      have him_eq : (s62ToC (s62OmPow 2) - s62Omega ^ 2).im =
          -(866025 / 1000000) + Real.sqrt 3 / 2 := by
        rw [s62Omega_sq]; simp [s62OmPow, s62ToC, s62Scale]; ring
      rw [him_eq, abs_le]; dsimp [s62Scale]; push_cast; constructor <;> linarith only [hs3.1, hs3.2]
    dsimp [s62Norm1]; rw [← Complex.sub_re, hre, ← Complex.sub_im, abs_zero, zero_add]; exact him

lemma b3_cmul_mu0_norm (z : S62C) :
    ‖s62ToC (s62MulMu0 z) - b3Mu0 * s62ToC z‖ ≤ 3 / 2000000 ∧
      ‖s62ToC (s62MulConjMu0 z) - starRingEnd ℂ b3Mu0 * s62ToC z‖ ≤ 3 / 2000000 := by
  have hd : (0 : Int) < 3341 := by decide
  have hconj : starRingEnd ℂ b3Mu0 =
      (((1659 : ℝ) : ℂ) + ((2900 : ℝ) : ℂ) * Complex.I) / ((3341 : ℝ) : ℂ) := by
    have hm : b3Mu0 = (((1659 : ℝ) : ℂ) - ((2900 : ℝ) : ℂ) * Complex.I) / ((3341 : ℝ) : ℂ) :=
      rfl
    rw [hm, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
  have hre1 : |(s62ToC (s62MulMu0 z) - b3Mu0 * s62ToC z).re| ≤ 1 / 1000000 := by
    have ha := s62_abs_ediv_sub_le (n := 1659 * z.1 + 2900 * z.2) hd
    have heq : (s62ToC (s62MulMu0 z) - b3Mu0 * s62ToC z).re =
        ((((1659 * z.1 + 2900 * z.2) / 3341 : Int) : ℝ) -
          ((1659 * z.1 + 2900 * z.2 : Int) : ℝ) / 3341) / 1000000 := by
      simp [s62ToC, s62MulMu0, b3Mu0, s62Scale]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    exact div_le_div_of_nonneg_right ha (by norm_num)
  have him1 : |(s62ToC (s62MulMu0 z) - b3Mu0 * s62ToC z).im| ≤ 1 / 1000000 := by
    have ha := s62_abs_ediv_sub_le (n := 1659 * z.2 - 2900 * z.1) hd
    have heq : (s62ToC (s62MulMu0 z) - b3Mu0 * s62ToC z).im =
        ((((1659 * z.2 - 2900 * z.1) / 3341 : Int) : ℝ) -
          ((1659 * z.2 - 2900 * z.1 : Int) : ℝ) / 3341) / 1000000 := by
      simp [s62ToC, s62MulMu0, b3Mu0, s62Scale]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    exact div_le_div_of_nonneg_right ha (by norm_num)
  have hre2 : |(s62ToC (s62MulConjMu0 z) - starRingEnd ℂ b3Mu0 * s62ToC z).re| ≤ 1 / 1000000 := by
    have ha := s62_abs_ediv_sub_le (n := 1659 * z.1 - 2900 * z.2) hd
    have heq : (s62ToC (s62MulConjMu0 z) - starRingEnd ℂ b3Mu0 * s62ToC z).re =
        ((((1659 * z.1 - 2900 * z.2) / 3341 : Int) : ℝ) -
          ((1659 * z.1 - 2900 * z.2 : Int) : ℝ) / 3341) / 1000000 := by
      rw [hconj]; simp [s62ToC, s62MulConjMu0, s62Scale]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    exact div_le_div_of_nonneg_right ha (by norm_num)
  have him2 : |(s62ToC (s62MulConjMu0 z) - starRingEnd ℂ b3Mu0 * s62ToC z).im| ≤ 1 / 1000000 := by
    have ha := s62_abs_ediv_sub_le (n := 1659 * z.2 + 2900 * z.1) hd
    have heq : (s62ToC (s62MulConjMu0 z) - starRingEnd ℂ b3Mu0 * s62ToC z).im =
        ((((1659 * z.2 + 2900 * z.1) / 3341 : Int) : ℝ) -
          ((1659 * z.2 + 2900 * z.1 : Int) : ℝ) / 3341) / 1000000 := by
      rw [hconj]; simp [s62ToC, s62MulConjMu0, s62Scale]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    exact div_le_div_of_nonneg_right ha (by norm_num)
  exact ⟨(s62_norm_of_re_im_le (by norm_num) hre1 him1).trans (by norm_num),
    (s62_norm_of_re_im_le (by norm_num) hre2 him2).trans (by norm_num)⟩

private lemma b3_polyP_taylor (x y : ℂ) :
    b3PolyP x - b3PolyP y - b3PolyDP y * (x - y) =
      (x - y) ^ 2 * (b3C2 + b3C3 * (x + 2 * y)) := by
  dsimp [b3PolyP, b3PolyDP]; ring

private lemma b3_cayleySq_taylor (h hc : ℂ)
    (hbh : 1 - starRingEnd ℂ b3Mu0 * h ≠ 0)
    (hbc : 1 - starRingEnd ℂ b3Mu0 * hc ≠ 0) :
    let A : ℂ → ℂ := fun z => 1 + b3Mu0 * z
    let B : ℂ → ℂ := fun z => 1 - starRingEnd ℂ b3Mu0 * z
    let cm : ℂ := b3Mu0 + starRingEnd ℂ b3Mu0
    b3CayleySq h - b3CayleySq hc - (2 * cm * A hc / B hc ^ 3) * (h - hc) =
      (h - hc) ^ 2 * (cm ^ 2 / (B h ^ 2 * B hc ^ 2) +
        2 * cm * starRingEnd ℂ b3Mu0 * A hc / (B h * B hc ^ 3)) := by
  intro A B cm
  have h1 : b3CayleySq h - b3CayleySq hc =
      (A h / B h - A hc / B hc) ^ 2 + 2 * (A hc / B hc) * (A h / B h - A hc / B hc) := by
    dsimp [b3CayleySq, A, B]; ring
  have hq : A h / B h - A hc / B hc = cm * (h - hc) / (B h * B hc) := by
    dsimp [A, B, cm]; rw [div_sub_div _ _ hbh hbc]; congr 1; ring
  have hlin : 1 / (B h * B hc ^ 2) - 1 / B hc ^ 3 =
      starRingEnd ℂ b3Mu0 * (h - hc) / (B h * B hc ^ 3) := by
    have hbc2 : B hc ^ 2 ≠ 0 := pow_ne_zero 2 hbc
    have hbc3 : B hc ^ 3 ≠ 0 := pow_ne_zero 3 hbc
    rw [div_sub_div _ _ (mul_ne_zero hbh hbc2) hbc3]
    have hnum : 1 * B hc ^ 3 - B h * B hc ^ 2 * 1 =
        B hc ^ 2 * (starRingEnd ℂ b3Mu0 * (h - hc)) := by dsimp [B]; ring
    have hden : B h * B hc ^ 2 * B hc ^ 3 = B hc ^ 2 * (B h * B hc ^ 3) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hbc2]
  have hlin2 : 2 * (A hc / B hc) * (cm * (h - hc) / (B h * B hc)) =
      2 * cm * A hc * (h - hc) * (1 / (B h * B hc ^ 2)) := by
    field_simp [hbh, hbc]
  rw [h1, hq]
  calc (cm * (h - hc) / (B h * B hc)) ^ 2 +
        2 * (A hc / B hc) * (cm * (h - hc) / (B h * B hc)) -
        2 * cm * A hc / B hc ^ 3 * (h - hc)
      = (h - hc) ^ 2 * (cm ^ 2 / (B h ^ 2 * B hc ^ 2)) +
          2 * cm * A hc * (h - hc) * (1 / (B h * B hc ^ 2) - 1 / B hc ^ 3) := by
        have hbh' : B h ≠ 0 := hbh
        have hbc' : B hc ≠ 0 := hbc
        rw [hlin2]; field_simp [hbh', hbc']; ring
    _ = (h - hc) ^ 2 * (cm ^ 2 / (B h ^ 2 * B hc ^ 2)) +
          2 * cm * A hc * (h - hc) * (starRingEnd ℂ b3Mu0 * (h - hc) / (B h * B hc ^ 3)) := by
        rw [hlin]
    _ = (h - hc) ^ 2 * (cm ^ 2 / (B h ^ 2 * B hc ^ 2) +
          2 * cm * starRingEnd ℂ b3Mu0 * A hc / (B h * B hc ^ 3)) := by ring

private lemma b3_exp_ofReal_mul_I_quad {x : ℝ} (hx : |x| ≤ 9 / 20) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I)‖ ≤
      (52 / 100 : ℝ) * x ^ 2 := by
  have hx1 : ‖(x : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]; linarith only [hx]
  have hb := Complex.exp_bound hx1 (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, ((x : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) =
      1 + (x : ℂ) * Complex.I - ((x ^ 2 / 2 : ℝ) : ℂ) - ((x ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul]
    rw [show ((x : ℂ) * Complex.I) ^ 2 = (x : ℂ) ^ 2 * Complex.I ^ 2 by ring,
      show ((x : ℂ) * Complex.I) ^ 3 = (x : ℂ) ^ 3 * (Complex.I ^ 2 * Complex.I) by ring,
      Complex.I_sq]
    push_cast; ring
  have hc : ((Nat.succ 4 : ℕ) : ℝ) * (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℕ))⁻¹ =
      5 / 96 := by norm_num [Nat.factorial]
  have hnorm : ‖(x : ℂ) * Complex.I‖ = |x| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  rw [hsum, hc, hnorm] at hb
  have hx4 : |x| ^ 4 * (5 / 96 : ℝ) ≤ (11 / 1000 : ℝ) * x ^ 2 := by
    have h0 : 0 ≤ x ^ 2 := sq_nonneg x
    have ha2 : |x| ^ 2 = x ^ 2 := sq_abs x
    have ha4 : |x| ^ 4 = x ^ 2 * x ^ 2 := by rw [← ha2]; ring
    have hsq : x ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by nlinarith only [abs_le.mp hx]
    rw [ha4]
    nlinarith only [h0, hsq]
  have hp : ‖((x ^ 2 / 2 : ℝ) : ℂ) + ((x ^ 3 / 6 : ℝ) : ℂ) * Complex.I‖ ≤
      (506 / 1000 : ℝ) * x ^ 2 := by
    have h0 : 0 ≤ x ^ 2 := sq_nonneg x
    have hsq : x ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by nlinarith only [abs_le.mp hx]
    have hns : ‖((x ^ 2 / 2 : ℝ) : ℂ) + ((x ^ 3 / 6 : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤
        ((506 / 1000 : ℝ) * x ^ 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
        zero_add]
      nlinarith only [h0, hsq, sq_nonneg x]
    nlinarith only [hns, h0,
      norm_nonneg (((x ^ 2 / 2 : ℝ) : ℂ) + ((x ^ 3 / 6 : ℝ) : ℂ) * Complex.I)]
  have htri : ‖Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I)‖ ≤
      ‖Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I -
        ((x ^ 2 / 2 : ℝ) : ℂ) - ((x ^ 3 / 6 : ℝ) : ℂ) * Complex.I)‖ +
        ‖((x ^ 2 / 2 : ℝ) : ℂ) + ((x ^ 3 / 6 : ℝ) : ℂ) * Complex.I‖ := by
    have hid : Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I) =
        (Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I -
          ((x ^ 2 / 2 : ℝ) : ℂ) - ((x ^ 3 / 6 : ℝ) : ℂ) * Complex.I)) -
          (((x ^ 2 / 2 : ℝ) : ℂ) + ((x ^ 3 / 6 : ℝ) : ℂ) * Complex.I) := by ring
    rw [hid]; exact norm_sub_le _ _
  linarith only [htri, hb, hx4, hp, sq_nonneg x]

private lemma b3_exp_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  have hsq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (Complex.exp ((x : ℂ) * Complex.I) - 1).re = Real.cos x - 1 := by
      rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (Complex.exp ((x : ℂ) * Complex.I) - 1).im = Real.sin x := by
      rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have ha : x = x / 2 + x / 2 := by ring
      nth_rw 1 [ha]; rw [Real.cos_add]; linarith only [Real.sin_sq_add_cos_sq (x / 2)]
    have hsin2 : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := Real.cos_sq_add_sin_sq x
    have hid : (Complex.exp ((x : ℂ) * Complex.I) - 1).re *
        (Complex.exp ((x : ℂ) * Complex.I) - 1).re +
        (Complex.exp ((x : ℂ) * Complex.I) - 1).im *
        (Complex.exp ((x : ℂ) * Complex.I) - 1).im = 4 * Real.sin (x / 2) ^ 2 := by
      rw [hre, him]
      linarith only [hcos, hsin2,
        show (Real.cos x - 1) * (Real.cos x - 1) + Real.sin x * Real.sin x =
          (Real.cos x ^ 2 + Real.sin x ^ 2) - 2 * Real.cos x + 1 by ring]
    rw [hid]
    have hs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have hs2 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs]; linarith only [hs2]
  nlinarith only [hsq, norm_nonneg (Complex.exp ((x : ℂ) * Complex.I) - 1), abs_nonneg x]

lemma b3_polyP_diff_le {v v0 : ℂ} (hv : ‖v‖ = 1) (hv0 : ‖v0‖ ≤ 1000001 / 1000000)
    {r : ℝ} (hvv0 : ‖v - v0‖ ≤ r) :
    ‖b3PolyP v - b3PolyP v0‖ ≤ (119 / 100 : ℝ) * r := by
  have hfac : b3PolyP v - b3PolyP v0 = (v - v0) *
      (b3C1 + b3C2 * (v + v0) + b3C3 * (v ^ 2 + v * v0 + v0 ^ 2)) := by
    dsimp [b3PolyP]; ring
  have hc1_b : ‖b3C1‖ ≤ 466 / 1000 := by
    have hsq : ‖b3C1‖ ^ 2 ≤ (466 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C1]; norm_num
    nlinarith only [hsq, norm_nonneg b3C1]
  have hc2_b : ‖b3C2‖ ≤ 136 / 1000 := by
    have hsq : ‖b3C2‖ ^ 2 ≤ (136 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C2]; norm_num
    nlinarith only [hsq, norm_nonneg b3C2]
  have hc3_b : ‖b3C3‖ ≤ 131 / 1000 := by
    have hsq : ‖b3C3‖ ^ 2 ≤ (131 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C3]; norm_num
    nlinarith only [hsq, norm_nonneg b3C3]
  have hsum_v : ‖v + v0‖ ≤ 2000001 / 1000000 :=
    (norm_add_le v v0).trans (by linarith only [hv, hv0])
  have hsum_v2 : ‖v ^ 2 + v * v0 + v0 ^ 2‖ ≤ 3000004 / 1000000 := by
    have t1 := norm_add_le (v ^ 2 + v * v0) (v0 ^ 2)
    have t2 := norm_add_le (v ^ 2) (v * v0)
    have h1 : ‖v ^ 2‖ = 1 := by rw [norm_pow, hv, one_pow]
    have h2 : ‖v * v0‖ = ‖v0‖ := by rw [norm_mul, hv, one_mul]
    have h3 : ‖v0 ^ 2‖ = ‖v0‖ ^ 2 := norm_pow v0 2
    have hv02 : ‖v0‖ ^ 2 ≤ (1000001 / 1000000 : ℝ) ^ 2 := by nlinarith only [hv0, norm_nonneg v0]
    linarith only [t1, t2, h1, h2, h3, hv0, hv02]
  have hd_b : ‖b3C1 + b3C2 * (v + v0) + b3C3 * (v ^ 2 + v * v0 + v0 ^ 2)‖ ≤ 119 / 100 := by
    have t1 := norm_add_le (b3C1 + b3C2 * (v + v0)) (b3C3 * (v ^ 2 + v * v0 + v0 ^ 2))
    have t2 := norm_add_le b3C1 (b3C2 * (v + v0))
    rw [norm_mul] at t1 t2
    have m2 := mul_le_mul hc2_b hsum_v (norm_nonneg _) (by positivity)
    have m3 := mul_le_mul hc3_b hsum_v2 (norm_nonneg _) (by positivity)
    linarith only [t1, t2, hc1_b, m2, m3]
  rw [hfac, norm_mul, mul_comm]
  exact mul_le_mul hd_b hvv0 (norm_nonneg _) (by norm_num)

lemma s62B3_uc_tau_bounds {ch alo ahi bc : Int}
    (hdiff : s62Abs (s62D * s62D - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2 * s62D)
    (hbc_lo : 500000 ≤ bc)
    (hac_hi : s62Abs (5 * (alo + ahi)) ≤ 800000) :
    ‖s62ToC (s62EvalUc ch alo ahi bc)‖ ≤ 1000001 / 1000000 ∧
      ‖s62ToC (s62EvalTau ch alo ahi bc)‖ ≤ 17 / 10 := by
  let ac := 5 * (alo + ahi)
  have hsq_uc : ‖s62ToC (s62EvalUc ch alo ahi bc)‖ ^ 2 =
      ((ac : ℝ) ^ 2 + (bc : ℝ) ^ 2) / 1000000000000 := by
    dsimp [s62EvalUc]
    split_ifs <;>
    · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [s62ToC, s62Scale, ac]; ring
  have hdiff_r : |(1000000 : ℝ) ^ 2 - (ac : ℝ) ^ 2 - (bc : ℝ) ^ 2| ≤ 2000000 := by
    have h1' : s62Abs (s62D * s62D - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2 * s62D := hdiff
    dsimp [s62Abs, s62D] at h1'
    split_ifs at h1' with hlt
    · have h2 : -(s62D * s62D - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2 * s62D := by
        dsimp [s62D]; exact h1'
      have h3 : (1000000 : ℝ) ^ 2 - (ac : ℝ) ^ 2 - (bc : ℝ) ^ 2 < 0 := by
        dsimp [ac]; exact_mod_cast (hlt :
          1000000 * 1000000 - (5 * (alo + ahi)) ^ 2 - bc ^ 2 < 0)
      rw [abs_of_neg h3]
      dsimp [ac]; exact_mod_cast (by omega :
        -((1000000 : Int) ^ 2 - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2000000)
    · have h3 : 0 ≤ (1000000 : ℝ) ^ 2 - (ac : ℝ) ^ 2 - (bc : ℝ) ^ 2 := by
        dsimp [ac]; exact_mod_cast (not_lt.mp hlt :
          0 ≤ 1000000 * 1000000 - (5 * (alo + ahi)) ^ 2 - bc ^ 2)
      rw [abs_of_nonneg h3]
      dsimp [ac]; exact_mod_cast (by omega :
        (1000000 : Int) ^ 2 - (5 * (alo + ahi)) ^ 2 - bc ^ 2 ≤ 2000000)
  have hac_r : |(ac : ℝ)| ≤ 800000 := by
    rw [abs_le]
    dsimp [s62Abs] at hac_hi
    split_ifs at hac_hi <;>
      exact ⟨by exact_mod_cast (by omega : -800000 ≤ ac),
        by exact_mod_cast (by omega : ac ≤ 800000)⟩
  have hsum_le : (ac : ℝ) ^ 2 + (bc : ℝ) ^ 2 ≤ 1000002000000 := by
    linarith only [(abs_le.mp hdiff_r).1]
  have hsum_ge : (999998000000 : ℝ) ≤ (ac : ℝ) ^ 2 + (bc : ℝ) ^ 2 := by
    linarith only [(abs_le.mp hdiff_r).2]
  have huc_sq : ‖s62ToC (s62EvalUc ch alo ahi bc)‖ ^ 2 ≤ (1000001 / 1000000 : ℝ) ^ 2 := by
    rw [hsq_uc]; linarith only [hsum_le]
  have huc : ‖s62ToC (s62EvalUc ch alo ahi bc)‖ ≤ 1000001 / 1000000 := by
    nlinarith only [huc_sq, norm_nonneg (s62ToC (s62EvalUc ch alo ahi bc))]
  have hbc_sq : (359998000000 : ℝ) ≤ (bc : ℝ) ^ 2 := by
    have hac2 : (ac : ℝ) ^ 2 ≤ 640000000000 := by nlinarith only [abs_le.mp hac_r]
    linarith only [hsum_ge, hac2]
  have hbc_pos : (0 : ℝ) < (bc : ℝ) := by
    have h1 : (500000 : ℝ) ≤ (bc : ℝ) := by exact_mod_cast hbc_lo
    linarith only [h1]
  have hslope_le : |(((ac * s62D) / bc : Int) : ℝ) - (ac : ℝ) * 1000000 / (bc : ℝ)| ≤ 1 := by
    have hbc_ip : (0 : Int) < bc := by omega
    have h1 := s62_abs_ediv_sub_le (n := ac * s62D) hbc_ip
    simpa [s62D] using h1
  have hsl_sq : (((ac * s62D) / bc : Int) : ℝ) ^ 2 / 1000000000000 + 1 ≤
      (17 / 10 : ℝ) ^ 2 := by
    have hfrac : ((ac : ℝ) / (bc : ℝ)) ^ 2 ≤ 640000000000 / 359998000000 := by
      have hac2 : (ac : ℝ) ^ 2 ≤ 640000000000 := by nlinarith only [abs_le.mp hac_r]
      rw [div_pow]
      exact div_le_div₀ (by positivity) hac2 (by positivity) hbc_sq
    have h1 : |(((ac * s62D) / bc : Int) : ℝ) / 1000000 - (ac : ℝ) / (bc : ℝ)| ≤
        1 / 1000000 := by
      have heq : (((ac * s62D) / bc : Int) : ℝ) / 1000000 - (ac : ℝ) / (bc : ℝ) =
          ((((ac * s62D) / bc : Int) : ℝ) - (ac : ℝ) * 1000000 / (bc : ℝ)) / 1000000 := by
        field_simp [hbc_pos.ne']
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
      exact div_le_div_of_nonneg_right hslope_le (by norm_num)
    have h2 : |((ac : ℝ) / (bc : ℝ))| ≤ 134 / 100 := by
      have hsq : ((ac : ℝ) / (bc : ℝ)) ^ 2 ≤ (134 / 100 : ℝ) ^ 2 := by linarith only [hfrac]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
    have h3 : |(((ac * s62D) / bc : Int) : ℝ) / 1000000| ≤ 135 / 100 := by
      have ha := abs_add_le ((((ac * s62D) / bc : Int) : ℝ) / 1000000 - (ac : ℝ) / (bc : ℝ))
        ((ac : ℝ) / (bc : ℝ))
      have heq : (((ac * s62D) / bc : Int) : ℝ) / 1000000 - (ac : ℝ) / (bc : ℝ) +
          (ac : ℝ) / (bc : ℝ) = (((ac * s62D) / bc : Int) : ℝ) / 1000000 := by ring
      rw [heq] at ha; linarith only [ha, h1, h2]
    have h4 : ((((ac * s62D) / bc : Int) : ℝ) / 1000000) ^ 2 ≤ (135 / 100 : ℝ) ^ 2 := by
      nlinarith only [abs_le.mp h3]
    linarith only [h4]
  have htau_sq : ‖s62ToC (s62EvalTau ch alo ahi bc)‖ ^ 2 ≤ (17 / 10 : ℝ) ^ 2 := by
    have heq : ‖s62ToC (s62EvalTau ch alo ahi bc)‖ ^ 2 =
        (((ac * s62D) / bc : Int) : ℝ) ^ 2 / 1000000000000 + 1 := by
      dsimp [s62EvalTau]
      split_ifs <;>
      · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [s62ToC, s62Scale, s62D, ac]; ring
    rw [heq]; exact hsl_sq
  exact ⟨huc, by nlinarith only [htau_sq, norm_nonneg (s62ToC (s62EvalTau ch alo ahi bc))]⟩

lemma s62B3_p0_p1_err (uc tau : S62C) (k : Fin 3)
    (huc : ‖s62ToC uc‖ ≤ 1000001 / 1000000) (htau : ‖s62ToC tau‖ ≤ 17 / 10) :
    let c1 : S62C := (-135000, -445000)
    let c2 : S62C := (-10000, 135000)
    let c3 : S62C := (-90000, 95000)
    let u1 := s62CmulD (s62OmPow k.1) uc
    let u12 := s62CmulD u1 u1
    let u13 := s62CmulD u12 u1
    let p0 := s62Cadd (s62CmulD c1 u1) (s62Cadd (s62CmulD c2 u12) (s62CmulD c3 u13))
    let dp := s62Cadd c1 (s62Cadd (s62CmulD (-20000, 270000) u1)
      (s62CmulD (-270000, 285000) u12))
    let p1 := s62CmulD dp (s62CmulD (s62OmPow k.1) tau)
    let v0 := s62Omega ^ (k : ℕ) * s62ToC uc
    ‖s62ToC p0 - b3PolyP v0‖ ≤ 11 / 1000000 ∧ ‖b3PolyP v0‖ ≤ 74 / 100 ∧
      ‖s62ToC p1 - b3PolyDP v0 * (s62Omega ^ (k : ℕ) * s62ToC tau)‖ ≤ 22 / 1000000 ∧
      ‖b3PolyDP v0‖ ≤ 125 / 100 := by
  intro c1 c2 c3 u1 u12 u13 p0 dp p1 v0
  have hom := s62_norm1_omPow_sub k
  have hom_n : ‖s62ToC (s62OmPow k.1) - s62Omega ^ (k : ℕ)‖ ≤ 1 / 1000000 :=
    (s62_norm_le_norm1 _).trans (by dsimp [s62Scale] at hom; push_cast at hom; exact hom)
  have hu1_e : ‖s62ToC u1 - v0‖ ≤ 31 / 10000000 := by
    have hcm := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub (s62OmPow k.1) uc)
    have hid : s62ToC u1 - v0 = (s62ToC (s62CmulD (s62OmPow k.1) uc) -
        s62ToC (s62OmPow k.1) * s62ToC uc) +
        (s62ToC (s62OmPow k.1) - s62Omega ^ (k : ℕ)) * s62ToC uc := by
      dsimp [u1, v0]; ring
    rw [hid]
    have ht := norm_add_le (s62ToC (s62CmulD (s62OmPow k.1) uc) -
      s62ToC (s62OmPow k.1) * s62ToC uc)
      ((s62ToC (s62OmPow k.1) - s62Omega ^ (k : ℕ)) * s62ToC uc)
    rw [norm_mul] at ht
    have h2 := mul_le_mul hom_n huc (norm_nonneg _) (by positivity)
    dsimp [s62Scale] at hcm
    linarith only [ht, hcm, h2]
  have hv0_n : ‖v0‖ ≤ 1000001 / 1000000 := by
    dsimp [v0]; rw [norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul]; exact huc
  have hu1_n : ‖s62ToC u1‖ ≤ 101 / 100 := by
    have ht := norm_sub_le (s62ToC u1 - v0) (-v0)
    have hid : s62ToC u1 = (s62ToC u1 - v0) - (-v0) := by ring
    rw [← hid, norm_neg] at ht
    linarith only [ht, hu1_e, hv0_n]
  have hu12_e : ‖s62ToC u12 - v0 ^ 2‖ ≤ 9 / 1000000 := by
    have hcm := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub u1 u1)
    have hid : s62ToC u12 - v0 ^ 2 = (s62ToC (s62CmulD u1 u1) - s62ToC u1 * s62ToC u1) +
        (s62ToC u1 - v0) * (s62ToC u1 + v0) := by
      dsimp [u12]; ring
    rw [hid]
    have ht := norm_add_le (s62ToC (s62CmulD u1 u1) - s62ToC u1 * s62ToC u1)
      ((s62ToC u1 - v0) * (s62ToC u1 + v0))
    rw [norm_mul] at ht
    have hs : ‖s62ToC u1 + v0‖ ≤ 202 / 100 :=
      (norm_add_le (s62ToC u1) v0).trans (by linarith only [hu1_n, hv0_n])
    have h2 := mul_le_mul hu1_e hs (norm_nonneg _) (by positivity)
    dsimp [s62Scale] at hcm
    linarith only [ht, hcm, h2]
  have hu12_n : ‖s62ToC u12‖ ≤ 103 / 100 := by
    have hv02 : ‖v0 ^ 2‖ ≤ (1000001 / 1000000 : ℝ) ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hv0_n 2
    have ht := norm_sub_le (s62ToC u12 - v0 ^ 2) (-(v0 ^ 2))
    have hid : s62ToC u12 = (s62ToC u12 - v0 ^ 2) - (-(v0 ^ 2)) := by ring
    rw [← hid, norm_neg] at ht
    linarith only [ht, hu12_e, hv02]
  have hu13_e : ‖s62ToC u13 - v0 ^ 3‖ ≤ 16 / 1000000 := by
    have hcm := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub u12 u1)
    have hid : s62ToC u13 - v0 ^ 3 = (s62ToC (s62CmulD u12 u1) - s62ToC u12 * s62ToC u1) +
        (s62ToC u12 - v0 ^ 2) * s62ToC u1 + v0 ^ 2 * (s62ToC u1 - v0) := by
      dsimp [u13]; ring
    rw [hid]
    have ht1 := norm_add_le ((s62ToC (s62CmulD u12 u1) - s62ToC u12 * s62ToC u1) +
      (s62ToC u12 - v0 ^ 2) * s62ToC u1) (v0 ^ 2 * (s62ToC u1 - v0))
    have ht2 := norm_add_le (s62ToC (s62CmulD u12 u1) - s62ToC u12 * s62ToC u1)
      ((s62ToC u12 - v0 ^ 2) * s62ToC u1)
    rw [norm_mul] at ht1; rw [norm_mul] at ht2
    have h2 := mul_le_mul hu12_e hu1_n (norm_nonneg _) (by positivity)
    have hv02 : ‖v0 ^ 2‖ ≤ (1000001 / 1000000 : ℝ) ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hv0_n 2
    have h3 := mul_le_mul hv02 hu1_e (norm_nonneg _) (by positivity)
    dsimp [s62Scale] at hcm
    linarith only [ht1, ht2, hcm, h2, h3]
  have hc1_eq : s62ToC c1 = b3C1 := by
    apply Complex.ext <;> simp [c1, b3C1, s62ToC, s62Scale]
  have hc2_eq : s62ToC c2 = b3C2 := by
    apply Complex.ext <;> simp [c2, b3C2, s62ToC, s62Scale]
  have hc3_eq : s62ToC c3 = b3C3 := by
    apply Complex.ext <;> simp [c3, b3C3, s62ToC, s62Scale]
  have h2c2_eq : s62ToC (-20000, 270000) = 2 * b3C2 := by
    apply Complex.ext <;> (simp [b3C2, s62ToC, s62Scale]; norm_num)
  have h3c3_eq : s62ToC (-270000, 285000) = 3 * b3C3 := by
    apply Complex.ext <;> (simp [b3C3, s62ToC, s62Scale]; norm_num)
  have hc1_b : ‖b3C1‖ ≤ 466 / 1000 := by
    have hsq : ‖b3C1‖ ^ 2 ≤ (466 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C1]; norm_num
    nlinarith only [hsq, norm_nonneg b3C1]
  have hc2_b : ‖b3C2‖ ≤ 136 / 1000 := by
    have hsq : ‖b3C2‖ ^ 2 ≤ (136 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C2]; norm_num
    nlinarith only [hsq, norm_nonneg b3C2]
  have hc3_b : ‖b3C3‖ ≤ 131 / 1000 := by
    have hsq : ‖b3C3‖ ^ 2 ≤ (131 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C3]; norm_num
    nlinarith only [hsq, norm_nonneg b3C3]
  have hp0_err : ‖s62ToC p0 - b3PolyP v0‖ ≤ 11 / 1000000 := by
    have he1 := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub c1 u1)
    have he2 := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub c2 u12)
    have he3 := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub c3 u13)
    have hid : s62ToC p0 - b3PolyP v0 =
        ((s62ToC (s62CmulD c1 u1) - s62ToC c1 * s62ToC u1) +
          (s62ToC (s62CmulD c2 u12) - s62ToC c2 * s62ToC u12) +
          (s62ToC (s62CmulD c3 u13) - s62ToC c3 * s62ToC u13)) +
        (b3C1 * (s62ToC u1 - v0) + b3C2 * (s62ToC u12 - v0 ^ 2) +
          b3C3 * (s62ToC u13 - v0 ^ 3)) := by
      dsimp [p0, b3PolyP]
      rw [s62_toC_add, s62_toC_add, hc1_eq, hc2_eq, hc3_eq]
      ring
    rw [hid]
    have t1 := norm_add_le ((s62ToC (s62CmulD c1 u1) - s62ToC c1 * s62ToC u1) +
      (s62ToC (s62CmulD c2 u12) - s62ToC c2 * s62ToC u12) +
      (s62ToC (s62CmulD c3 u13) - s62ToC c3 * s62ToC u13))
      (b3C1 * (s62ToC u1 - v0) + b3C2 * (s62ToC u12 - v0 ^ 2) +
        b3C3 * (s62ToC u13 - v0 ^ 3))
    have t2 := norm_add_le ((s62ToC (s62CmulD c1 u1) - s62ToC c1 * s62ToC u1) +
      (s62ToC (s62CmulD c2 u12) - s62ToC c2 * s62ToC u12))
      (s62ToC (s62CmulD c3 u13) - s62ToC c3 * s62ToC u13)
    have t3 := norm_add_le (s62ToC (s62CmulD c1 u1) - s62ToC c1 * s62ToC u1)
      (s62ToC (s62CmulD c2 u12) - s62ToC c2 * s62ToC u12)
    have t4 := norm_add_le (b3C1 * (s62ToC u1 - v0) + b3C2 * (s62ToC u12 - v0 ^ 2))
      (b3C3 * (s62ToC u13 - v0 ^ 3))
    have t5 := norm_add_le (b3C1 * (s62ToC u1 - v0)) (b3C2 * (s62ToC u12 - v0 ^ 2))
    rw [norm_mul] at t4; rw [norm_mul, norm_mul] at t5
    have m1 := mul_le_mul hc1_b hu1_e (norm_nonneg _) (by positivity)
    have m2 := mul_le_mul hc2_b hu12_e (norm_nonneg _) (by positivity)
    have m3 := mul_le_mul hc3_b hu13_e (norm_nonneg _) (by positivity)
    dsimp [s62Scale] at he1 he2 he3
    linarith only [t1, t2, t3, t4, t5, he1, he2, he3, m1, m2, m3]
  have hp0_b : ‖b3PolyP v0‖ ≤ 74 / 100 :=
    b3_polyP_bound (hv0_n.trans (by norm_num))
  have hdp_err : ‖s62ToC dp - b3PolyDP v0‖ ≤ 85 / 10000000 := by
    have he2 := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub (-20000, 270000) u1)
    have he3 := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub (-270000, 285000) u12)
    have hid : s62ToC dp - b3PolyDP v0 =
        ((s62ToC (s62CmulD (-20000, 270000) u1) - s62ToC (-20000, 270000) * s62ToC u1) +
          (s62ToC (s62CmulD (-270000, 285000) u12) - s62ToC (-270000, 285000) * s62ToC u12)) +
        (2 * b3C2 * (s62ToC u1 - v0) + 3 * b3C3 * (s62ToC u12 - v0 ^ 2)) := by
      dsimp [dp, b3PolyDP]
      rw [s62_toC_add, s62_toC_add, hc1_eq, h2c2_eq, h3c3_eq]
      ring
    rw [hid]
    have t1 := norm_add_le
      ((s62ToC (s62CmulD (-20000, 270000) u1) - s62ToC (-20000, 270000) * s62ToC u1) +
        (s62ToC (s62CmulD (-270000, 285000) u12) - s62ToC (-270000, 285000) * s62ToC u12))
      (2 * b3C2 * (s62ToC u1 - v0) + 3 * b3C3 * (s62ToC u12 - v0 ^ 2))
    have t2 := norm_add_le
      (s62ToC (s62CmulD (-20000, 270000) u1) - s62ToC (-20000, 270000) * s62ToC u1)
      (s62ToC (s62CmulD (-270000, 285000) u12) - s62ToC (-270000, 285000) * s62ToC u12)
    have t3 := norm_add_le (2 * b3C2 * (s62ToC u1 - v0)) (3 * b3C3 * (s62ToC u12 - v0 ^ 2))
    rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      show ‖(3 : ℂ)‖ = 3 by norm_num] at t3
    have m2 := mul_le_mul hc2_b hu1_e (norm_nonneg _) (by positivity)
    have m3 := mul_le_mul hc3_b hu12_e (norm_nonneg _) (by positivity)
    dsimp [s62Scale] at he2 he3
    linarith only [t1, t2, t3, he2, he3, m2, m3]
  have hdp_b : ‖b3PolyDP v0‖ ≤ 125 / 100 := by
    dsimp [b3PolyDP]
    have t1 := norm_add_le (b3C1 + 2 * b3C2 * v0) (3 * b3C3 * v0 ^ 2)
    have t2 := norm_add_le b3C1 (2 * b3C2 * v0)
    rw [norm_mul, norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num] at t1
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at t2
    have m2 := mul_le_mul hc2_b hv0_n (norm_nonneg _) (by positivity)
    have hv02 : ‖v0‖ ^ 2 ≤ (1000001 / 1000000 : ℝ) ^ 2 := by
      nlinarith only [hv0_n, norm_nonneg v0]
    have m3 := mul_le_mul hc3_b hv02 (by positivity) (by positivity)
    linarith only [t1, t2, hc1_b, m2, m3]
  have hp1_err : ‖s62ToC p1 - b3PolyDP v0 * (s62Omega ^ (k : ℕ) * s62ToC tau)‖ ≤
      22 / 1000000 := by
    let omtau := s62CmulD (s62OmPow k.1) tau
    have homt_e : ‖s62ToC omtau - s62Omega ^ (k : ℕ) * s62ToC tau‖ ≤ 38 / 10000000 := by
      have hcm := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub (s62OmPow k.1) tau)
      have hid : s62ToC omtau - s62Omega ^ (k : ℕ) * s62ToC tau =
          (s62ToC (s62CmulD (s62OmPow k.1) tau) - s62ToC (s62OmPow k.1) * s62ToC tau) +
            (s62ToC (s62OmPow k.1) - s62Omega ^ (k : ℕ)) * s62ToC tau := by
        dsimp [omtau]; ring
      rw [hid]
      have ht := norm_add_le (s62ToC (s62CmulD (s62OmPow k.1) tau) -
        s62ToC (s62OmPow k.1) * s62ToC tau)
        ((s62ToC (s62OmPow k.1) - s62Omega ^ (k : ℕ)) * s62ToC tau)
      rw [norm_mul] at ht
      have m1 := mul_le_mul hom_n htau (norm_nonneg _) (by positivity)
      dsimp [s62Scale] at hcm
      linarith only [ht, hcm, m1]
    have he_p1 := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub dp omtau)
    have hdp_n : ‖s62ToC dp‖ ≤ 126 / 100 := by
      have hid : s62ToC dp = (s62ToC dp - b3PolyDP v0) + b3PolyDP v0 := by ring
      have ht := norm_add_le (s62ToC dp - b3PolyDP v0) (b3PolyDP v0)
      rw [← hid] at ht
      linarith only [ht, hdp_err, hdp_b]
    have hom_t_b : ‖s62Omega ^ (k : ℕ) * s62ToC tau‖ ≤ 17 / 10 := by
      rw [norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul]; exact htau
    have hid : s62ToC p1 - b3PolyDP v0 * (s62Omega ^ (k : ℕ) * s62ToC tau) =
        (s62ToC (s62CmulD dp omtau) - s62ToC dp * s62ToC omtau) +
          (s62ToC dp * (s62ToC omtau - s62Omega ^ (k : ℕ) * s62ToC tau) +
            (s62ToC dp - b3PolyDP v0) * (s62Omega ^ (k : ℕ) * s62ToC tau)) := by
      dsimp [p1, omtau]; ring
    rw [hid]
    have t1 := norm_add_le (s62ToC (s62CmulD dp omtau) - s62ToC dp * s62ToC omtau)
      (s62ToC dp * (s62ToC omtau - s62Omega ^ (k : ℕ) * s62ToC tau) +
        (s62ToC dp - b3PolyDP v0) * (s62Omega ^ (k : ℕ) * s62ToC tau))
    have t2 := norm_add_le (s62ToC dp * (s62ToC omtau - s62Omega ^ (k : ℕ) * s62ToC tau))
      ((s62ToC dp - b3PolyDP v0) * (s62Omega ^ (k : ℕ) * s62ToC tau))
    rw [norm_mul, norm_mul] at t2
    have m1 := mul_le_mul hdp_n homt_e (norm_nonneg _) (by positivity)
    have m2 := mul_le_mul hdp_err hom_t_b (norm_nonneg _) (by positivity)
    dsimp [s62Scale] at he_p1
    linarith only [t1, t2, he_p1, m1, m2]
  exact ⟨hp0_err, hp0_b, hp1_err, hdp_b⟩

private lemma s62B3_cayley_inv_bounds {hk : S62C} {bd dh : Int}
    (hhc_n : ‖s62ToC hk‖ ≤ 742 / 1000)
    (hbd_sq : bd * bd ≤
      (s62D - (s62MulConjMu0 hk).1) * (s62D - (s62MulConjMu0 hk).1) +
        (-(s62MulConjMu0 hk).2) * (-(s62MulConjMu0 hk).2))
    (hdh_nn : 0 ≤ dh)
    (hdenlb_lo : 150000 ≤ bd - dh - 10) :
    let mh := s62MulMu0 hk
    let cmh := s62MulConjMu0 hk
    let num : S62C := (s62D + mh.1, mh.2)
    let den : S62C := (s62D - cmh.1, -cmh.2)
    let denlb := bd - dh - 10
    let inv1 := (s62D * s62D) / denlb + 1
    let inv2 := (inv1 * inv1) / s62D + 1
    let inv3 := (inv2 * inv1) / s62D + 1
    let inv4 := (inv2 * inv2) / s62D + 1
    let hc := s62ToC hk
    let A : ℂ → ℂ := fun z => 1 + b3Mu0 * z
    let B : ℂ → ℂ := fun z => 1 - starRingEnd ℂ b3Mu0 * z
    0 ≤ inv1 ∧ 0 ≤ inv2 ∧ 0 ≤ inv3 ∧ 0 ≤ inv4 ∧
      ‖s62ToC den - B hc‖ ≤ 3 / 2000000 ∧
      ‖s62ToC num - A hc‖ ≤ 3 / 2000000 ∧
      s62Scale bd ≤ ‖s62ToC den‖ ∧
      s62Scale denlb ≤ ‖B hc‖ ∧ 0 < s62Scale denlb ∧ B hc ≠ 0 ∧ ‖A hc‖ ≤ 175 / 100 ∧
      1 / s62Scale denlb ≤ s62Scale inv1 ∧ 57 / 100 ≤ s62Scale inv1 ∧
      s62Scale inv1 ^ 2 ≤ s62Scale inv2 ∧
      s62Scale inv2 * s62Scale inv1 ≤ s62Scale inv3 ∧
      s62Scale inv2 ^ 2 ≤ s62Scale inv4 ∧
      s62Scale inv2 ≤ 46 ∧ s62Scale inv3 ≤ 310 ∧
      s62Scale inv2 ≤ s62Scale inv1 ^ 2 + 1 / 1000000 ∧
      s62Scale inv4 ≤ 2200 ∧
      s62Scale inv2 ≤ (176 / 100 : ℝ) * s62Scale inv3 ∧
      s62Scale inv1 ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv3) ∧
      max 1 (s62Scale inv3) ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv4) ∧
      max 1 (s62Scale inv3) * s62Scale inv1 ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv4) ∧
      s62Scale inv4 ≤ (20 / 3 : ℝ) * s62Scale inv3 + 1 / 200 := by
  intro mh cmh num den denlb inv1 inv2 inv3 inv4 hc A B
  let dn2 := den.1 * den.1 + den.2 * den.2
  have hD : (0 : Int) < s62D := by decide
  have hdh_nn_r : (0 : ℝ) ≤ (dh : ℝ) := by exact_mod_cast hdh_nn
  have hinv1_nn : 0 ≤ inv1 := by
    have := Int.ediv_nonneg (Int.mul_nonneg hD.le hD.le) (by omega : (0 : Int) ≤ denlb)
    dsimp [inv1]; linarith
  have hinv2_nn : 0 ≤ inv2 := by
    have := Int.ediv_nonneg (Int.mul_nonneg hinv1_nn hinv1_nn) hD.le
    dsimp [inv2]; linarith
  have hinv3_nn : 0 ≤ inv3 := by
    have := Int.ediv_nonneg (Int.mul_nonneg hinv2_nn hinv1_nn) hD.le
    dsimp [inv3]; linarith
  have hinv4_nn : 0 ≤ inv4 := by
    have := Int.ediv_nonneg (Int.mul_nonneg hinv2_nn hinv2_nn) hD.le
    dsimp [inv4]; linarith
  have hden_err : ‖s62ToC den - B hc‖ ≤ 3 / 2000000 := by
    have hc_eq : s62ToC den - B hc = -(s62ToC cmh - starRingEnd ℂ b3Mu0 * hc) := by
      have h1 : s62ToC den = 1 - s62ToC cmh := by
        apply Complex.ext <;> (simp [den, s62ToC, s62Scale, s62D]; ring)
      dsimp [B]; rw [h1]; ring
    rw [hc_eq, norm_neg]; exact (b3_cmul_mu0_norm hk).2
  have hnum_err : ‖s62ToC num - A hc‖ ≤ 3 / 2000000 := by
    have hn_eq : s62ToC num - A hc = s62ToC mh - b3Mu0 * hc := by
      have h1 : s62ToC num = 1 + s62ToC mh := by
        apply Complex.ext
        · simp [num, s62ToC, s62Scale, s62D]; ring
        · simp [num, s62ToC, s62Scale, s62D]
      dsimp [A]; rw [h1]; ring
    rw [hn_eq]; exact (b3_cmul_mu0_norm hk).1
  have hden_lb : s62Scale bd ≤ ‖s62ToC den‖ := by
    have h1 : (s62Scale bd) ^ 2 ≤ ‖s62ToC den‖ ^ 2 := by
      have hdn_eq : dn2 = (den.1 : Int) * den.1 + den.2 * den.2 := rfl
      have hsq : (bd : ℝ) ^ 2 ≤ (den.1 : ℝ) ^ 2 + (den.2 : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith only [hbd_sq, hdn_eq] :
          bd ^ 2 ≤ den.1 ^ 2 + den.2 ^ 2)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [s62ToC, s62Scale]
      linarith only [hsq]
    nlinarith only [h1, norm_nonneg (s62ToC den), s62Scale_nonneg (by omega : 0 ≤ bd)]
  have hBhc_lb : s62Scale denlb ≤ ‖B hc‖ := by
    have htri : ‖s62ToC den‖ - ‖s62ToC den - B hc‖ ≤ ‖B hc‖ := by
      have hid : s62ToC den = (s62ToC den - B hc) + B hc := by ring
      have ht := norm_add_le (s62ToC den - B hc) (B hc)
      rw [← hid] at ht; linarith only [ht]
    have hsub : s62Scale denlb ≤ s62Scale bd - s62Scale 2 := by
      dsimp [denlb, s62Scale]; push_cast; linarith only [hdh_nn_r]
    dsimp [s62Scale] at hsub hden_lb ⊢
    linarith only [htri, hden_lb, hden_err, hsub]
  have hdl_pos : 0 < s62Scale denlb := by
    dsimp [s62Scale]; have : (150000 : ℝ) ≤ (denlb : ℝ) := by exact_mod_cast hdenlb_lo
    linarith only [this]
  have hBhc_ne : B hc ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hBhc_lb; linarith only [hdl_pos, hBhc_lb]
  have hAhc_ub : ‖A hc‖ ≤ 175 / 100 := by
    dsimp [A]; have ht := norm_add_le (1 : ℂ) (b3Mu0 * hc)
    rw [norm_one, norm_mul, b3_mu0_norm_sq.2, one_mul] at ht
    linarith only [ht, hhc_n]
  have hBhc_ub : ‖B hc‖ ≤ 1745 / 1000 := by
    dsimp [B]; have ht := norm_sub_le (1 : ℂ) (starRingEnd ℂ b3Mu0 * hc)
    rw [norm_one, norm_mul, Complex.norm_conj, b3_mu0_norm_sq.2, one_mul] at ht
    linarith only [ht, hhc_n]
  have hinv1_ub : 1 / s62Scale denlb ≤ s62Scale inv1 := by
    have hdp : 0 < (denlb : ℝ) := by exact_mod_cast (by omega : 0 < denlb)
    have hed := s62_real_div_le_ediv_add_one (n := s62D * s62D) (by omega : 0 < denlb)
    have heq : 1 / s62Scale denlb = ((s62D * s62D : Int) : ℝ) / (denlb : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; field_simp [hdp.ne']; ring
    rw [heq]; dsimp [s62Scale, inv1]; push_cast at hed ⊢
    exact div_le_div_of_nonneg_right hed (by norm_num)
  have hinv1_lo : 57 / 100 ≤ s62Scale inv1 := by
    have hden_ub : ‖s62ToC den‖ ≤ 1747 / 1000 := by
      have ht := norm_add_le (s62ToC den - B hc) (B hc)
      have hid : s62ToC den = (s62ToC den - B hc) + B hc := by ring
      rw [← hid] at ht; linarith only [ht, hden_err, hBhc_ub]
    have hdl_ub : s62Scale denlb ≤ 1747 / 1000 := by
      have hsub : s62Scale denlb ≤ s62Scale bd := by
        dsimp [denlb, s62Scale]; push_cast; linarith only [hdh_nn_r]
      linarith only [hsub, hden_lb, hden_ub]
    have h1 : (57 / 100 : ℝ) ≤ 1 / s62Scale denlb := by
      rw [le_div_iff₀ hdl_pos]; linarith only [hdl_ub]
    exact h1.trans hinv1_ub
  have hinv2_mul : s62Scale inv1 ^ 2 ≤ s62Scale inv2 := by
    have h1 := s62_scale_mul_div_le inv1 inv1
    rw [sq]; simpa [inv2] using h1
  have hinv3_mul : s62Scale inv2 * s62Scale inv1 ≤ s62Scale inv3 := by
    simpa [inv3] using s62_scale_mul_div_le inv2 inv1
  have hinv4_mul : s62Scale inv2 ^ 2 ≤ s62Scale inv4 := by
    have h1 := s62_scale_mul_div_le inv2 inv2
    rw [sq]; simpa [inv4] using h1
  have hinv1_ub7 : s62Scale inv1 ≤ 20 / 3 + 1 / 100000 := by
    have hdp : 0 < (denlb : ℝ) := by exact_mod_cast (by omega : 0 < denlb)
    have hdl15 : (15 / 100 : ℝ) ≤ s62Scale denlb := by
      dsimp [s62Scale]; have : (150000 : ℝ) ≤ (denlb : ℝ) := by exact_mod_cast hdenlb_lo
      linarith only [this]
    have hed : (((s62D * s62D) / denlb : Int) : ℝ) * (denlb : ℝ) ≤ 1000000000000 := by
      have h1 : ((s62D * s62D) / denlb : Int) * denlb ≤ 1000000000000 := by
        dsimp [s62D]; exact Int.ediv_mul_le (1000000 * 1000000) (by omega : denlb ≠ 0)
      exact_mod_cast h1
    have hrec : (1000000 : ℝ) * 3 ≤ 20 * (denlb : ℝ) := by
      dsimp [s62Scale] at hdl15; linarith only [hdl15]
    have hhed : (((s62D * s62D) / denlb : Int) : ℝ) / 1000000 ≤ 20 / 3 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have hm : (((s62D * s62D) / denlb : Int) : ℝ) * 3 * (denlb : ℝ) ≤
          20 * 1000000 * (denlb : ℝ) := by nlinarith only [hed, hrec]
      exact le_of_mul_le_mul_right hm hdp
    dsimp [inv1, s62Scale, s62D] at hhed ⊢; push_cast; linarith only [hhed]
  have hinv2_ub50 : s62Scale inv2 ≤ 46 := by
    have hed : (((inv1 * inv1) / s62D : Int) : ℝ) ≤ (inv1 : ℝ) * (inv1 : ℝ) / (1000000 : ℝ) := by
      have h1 : (((inv1 * inv1) / s62D : Int) : ℝ) * (s62D : ℝ) ≤ (inv1 * inv1 : Int) := by
        exact_mod_cast Int.ediv_mul_le (inv1 * inv1) (by omega : s62D ≠ 0)
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
      push_cast [s62D] at h1; exact h1
    have h1 := hinv1_ub7
    dsimp [inv2, s62Scale, s62D] at h1 ⊢
    push_cast at h1 ⊢
    have h2 : (((inv1 * inv1) / 1000000 : Int) : ℝ) / 1000000 ≤
        ((inv1 : ℝ) / 1000000) ^ 2 := by
      have h3 : (((inv1 * inv1) / s62D : Int) : ℝ) / 1000000 ≤
          (inv1 : ℝ) * (inv1 : ℝ) / 1000000 / 1000000 :=
        div_le_div_of_nonneg_right hed (by norm_num)
      dsimp [s62D] at h3; linarith only [h3, show (inv1 : ℝ) * (inv1 : ℝ) / 1000000 / 1000000 =
        ((inv1 : ℝ) / 1000000) ^ 2 by ring]
    have h4 : ((inv1 : ℝ) / 1000000) ^ 2 ≤ (20 / 3 + 1 / 100000 : ℝ) ^ 2 := by
      have hn : 0 ≤ (inv1 : ℝ) / 1000000 := by
        have := s62Scale_nonneg hinv1_nn; dsimp [s62Scale] at this; exact this
      nlinarith only [h1, hn]
    linarith only [h2, h4]
  have hinv3_ub : s62Scale inv3 ≤ 310 := by
    have hed : (((inv2 * inv1) / s62D : Int) : ℝ) ≤ (inv2 : ℝ) * (inv1 : ℝ) / 1000000 := by
      have h1 : (((inv2 * inv1) / s62D : Int) : ℝ) * (s62D : ℝ) ≤ (inv2 * inv1 : Int) := by
        exact_mod_cast Int.ediv_mul_le (inv2 * inv1) (by omega : s62D ≠ 0)
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
      push_cast [s62D] at h1; exact h1
    have h1 := hinv1_ub7; have h2 := hinv2_ub50
    dsimp [inv3, s62Scale, s62D] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    have h3 : (((inv2 * inv1) / 1000000 : Int) : ℝ) / 1000000 ≤
        ((inv2 : ℝ) / 1000000) * ((inv1 : ℝ) / 1000000) := by
      have h4 := div_le_div_of_nonneg_right hed (by norm_num : (0 : ℝ) ≤ 1000000)
      dsimp [s62D] at h4; linarith only [h4,
        show (inv2 : ℝ) * (inv1 : ℝ) / 1000000 / 1000000 =
          ((inv2 : ℝ) / 1000000) * ((inv1 : ℝ) / 1000000) by ring]
    have h4 : ((inv2 : ℝ) / 1000000) * ((inv1 : ℝ) / 1000000) ≤
        46 * (20 / 3 + 1 / 100000) := by
      have hn1 : 0 ≤ (inv1 : ℝ) / 1000000 := by
        have := s62Scale_nonneg hinv1_nn; dsimp [s62Scale] at this; exact this
      have hn2 : 0 ≤ (inv2 : ℝ) / 1000000 := by
        have := s62Scale_nonneg hinv2_nn; dsimp [s62Scale] at this; exact this
      exact mul_le_mul h2 h1 hn1 (by norm_num)
    linarith only [h3, h4]
  have hinv2_ub_sq : s62Scale inv2 ≤ s62Scale inv1 ^ 2 + 1 / 1000000 := by
    have hed : (((inv1 * inv1) / s62D : Int) : ℝ) ≤ (inv1 : ℝ) * (inv1 : ℝ) / 1000000 := by
      have h1 : (((inv1 * inv1) / s62D : Int) : ℝ) * (s62D : ℝ) ≤ (inv1 * inv1 : Int) := by
        exact_mod_cast Int.ediv_mul_le (inv1 * inv1) (by omega : s62D ≠ 0)
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
      push_cast [s62D] at h1; exact h1
    dsimp [inv2, s62Scale, s62D]; push_cast
    have h4 := div_le_div_of_nonneg_right hed (by norm_num : (0 : ℝ) ≤ 1000000)
    dsimp [s62D] at h4
    linarith only [h4, show (inv1 : ℝ) * (inv1 : ℝ) / 1000000 / 1000000 =
      ((inv1 : ℝ) / 1000000) ^ 2 by ring]
  have hinv3_ub_mul : s62Scale inv3 ≤ s62Scale inv2 * s62Scale inv1 + 1 / 1000000 := by
    have hed : (((inv2 * inv1) / s62D : Int) : ℝ) ≤ (inv2 : ℝ) * (inv1 : ℝ) / 1000000 := by
      have h1 : (((inv2 * inv1) / s62D : Int) : ℝ) * (s62D : ℝ) ≤ (inv2 * inv1 : Int) := by
        exact_mod_cast Int.ediv_mul_le (inv2 * inv1) (by omega : s62D ≠ 0)
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
      push_cast [s62D] at h1; exact h1
    dsimp [inv3, s62Scale, s62D]; push_cast
    have h4 := div_le_div_of_nonneg_right hed (by norm_num : (0 : ℝ) ≤ 1000000)
    dsimp [s62D] at h4
    linarith only [h4, show (inv2 : ℝ) * (inv1 : ℝ) / 1000000 / 1000000 =
      ((inv2 : ℝ) / 1000000) * ((inv1 : ℝ) / 1000000) by ring]
  have hinv4_ub_sq : s62Scale inv4 ≤ s62Scale inv2 ^ 2 + 1 / 1000000 := by
    have hed : (((inv2 * inv2) / s62D : Int) : ℝ) ≤ (inv2 : ℝ) * (inv2 : ℝ) / 1000000 := by
      have h1 : (((inv2 * inv2) / s62D : Int) : ℝ) * (s62D : ℝ) ≤ (inv2 * inv2 : Int) := by
        exact_mod_cast Int.ediv_mul_le (inv2 * inv2) (by omega : s62D ≠ 0)
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)]
      push_cast [s62D] at h1; exact h1
    dsimp [inv4, s62Scale, s62D]; push_cast
    have h4 := div_le_div_of_nonneg_right hed (by norm_num : (0 : ℝ) ≤ 1000000)
    dsimp [s62D] at h4
    linarith only [h4, show (inv2 : ℝ) * (inv2 : ℝ) / 1000000 / 1000000 =
      ((inv2 : ℝ) / 1000000) ^ 2 by ring]
  have hinv4_ub : s62Scale inv4 ≤ 2200 := by
    have h2 : s62Scale inv2 ^ 2 ≤ 46 ^ 2 := by
      nlinarith only [hinv2_ub50, s62Scale_nonneg hinv2_nn]
    linarith only [hinv4_ub_sq, h2]
  have hinv2_3 : s62Scale inv2 ≤ (176 / 100 : ℝ) * s62Scale inv3 := by
    have hm := mul_le_mul_of_nonneg_left hinv1_lo (s62Scale_nonneg hinv2_nn)
    linarith only [hm, hinv3_mul, s62Scale_nonneg hinv2_nn]
  have hinv1_m3 : s62Scale inv1 ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv3) := by
    rcases le_total (s62Scale inv1) 1 with h | h
    · exact h.trans (by linarith only [le_max_left (1 : ℝ) (s62Scale inv3)])
    · have h12 : s62Scale inv1 ≤ s62Scale inv2 := by nlinarith only [h, hinv2_mul]
      have h23 : s62Scale inv2 ≤ s62Scale inv3 := by nlinarith only [h, h12, hinv3_mul]
      have hm_r := le_max_right (1 : ℝ) (s62Scale inv3)
      have hm_l := le_max_left (1 : ℝ) (s62Scale inv3)
      exact (h12.trans h23).trans (by linarith only [hm_r, hm_l])
  have hm3_m4 : max 1 (s62Scale inv3) ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv4) := by
    rcases le_total (s62Scale inv1) 1 with h | h
    · have h2 : s62Scale inv2 ≤ 1 + 1 / 1000000 := by
        nlinarith only [h, hinv2_ub_sq, s62Scale_nonneg hinv1_nn]
      have h3 : s62Scale inv3 ≤ 101 / 100 := by
        nlinarith only [h, h2, hinv3_ub_mul, s62Scale_nonneg hinv1_nn, s62Scale_nonneg hinv2_nn]
      have h14 : (1 : ℝ) ≤ max 1 (s62Scale inv4) := le_max_left _ _
      exact max_le (by linarith only [h14]) (h3.trans (by linarith only [h14]))
    · have h12 : s62Scale inv1 ≤ s62Scale inv2 := by nlinarith only [h, hinv2_mul]
      have h23 : s62Scale inv2 ≤ s62Scale inv3 := by nlinarith only [h, h12, hinv3_mul]
      have h3ge : 1 ≤ s62Scale inv3 := h.trans (h12.trans h23)
      have h14 : (1 : ℝ) ≤ max 1 (s62Scale inv4) := le_max_left _ _
      have h34 : s62Scale inv3 ≤ s62Scale inv4 + 1 / 1000000 := by
        nlinarith only [h, h12, hinv3_ub_mul, hinv4_mul, s62Scale_nonneg hinv2_nn]
      have hm4 : s62Scale inv4 ≤ max 1 (s62Scale inv4) := le_max_right _ _
      exact max_le (by linarith only [h14]) (by linarith only [h34, hm4, h14])
  have hm3_mul1 : max 1 (s62Scale inv3) * s62Scale inv1 ≤
      (101 / 100 : ℝ) * max 1 (s62Scale inv4) := by
    rcases le_total (s62Scale inv1) 1 with h | h
    · have h2 : s62Scale inv2 ≤ 1 + 1 / 1000000 := by
        nlinarith only [h, hinv2_ub_sq, s62Scale_nonneg hinv1_nn]
      have h3 : s62Scale inv3 ≤ 1005 / 1000 := by
        nlinarith only [h, h2, hinv3_ub_mul, s62Scale_nonneg hinv1_nn, s62Scale_nonneg hinv2_nn]
      have hm3 : max 1 (s62Scale inv3) ≤ 1005 / 1000 := max_le (by norm_num) h3
      have hm := mul_le_mul hm3 h (s62Scale_nonneg hinv1_nn) (by norm_num)
      exact hm.trans (by linarith only [le_max_left (1 : ℝ) (s62Scale inv4)])
    · have h12 : s62Scale inv1 ≤ s62Scale inv2 := by nlinarith only [h, hinv2_mul]
      have h23 : s62Scale inv2 ≤ s62Scale inv3 := by nlinarith only [h, h12, hinv3_mul]
      have h3ge : 1 ≤ s62Scale inv3 := h.trans (h12.trans h23)
      rw [max_eq_right h3ge]
      have hp1 : s62Scale inv3 * s62Scale inv1 ≤
          (s62Scale inv2 * s62Scale inv1 + 1 / 1000000) * s62Scale inv1 :=
        mul_le_mul_of_nonneg_right hinv3_ub_mul (s62Scale_nonneg hinv1_nn)
      have hp2 : s62Scale inv2 * s62Scale inv1 ^ 2 ≤ s62Scale inv2 ^ 2 := by
        have := mul_le_mul_of_nonneg_left hinv2_mul (s62Scale_nonneg hinv2_nn)
        linarith only [this, show s62Scale inv2 * s62Scale inv1 ^ 2 =
          s62Scale inv2 * s62Scale inv1 ^ 2 by ring,
          show s62Scale inv2 * s62Scale inv2 = s62Scale inv2 ^ 2 by ring]
      have h1_4 : (1 : ℝ) ≤ s62Scale inv4 := by nlinarith only [h, h12, hinv4_mul]
      have h4m : s62Scale inv4 ≤ max 1 (s62Scale inv4) := le_max_right _ _
      nlinarith only [hp1, hp2, hinv4_mul, hinv1_ub7, h1_4, h4m, s62Scale_nonneg hinv1_nn]
  have hinv4_inv3 : s62Scale inv4 ≤ (20 / 3 : ℝ) * s62Scale inv3 + 1 / 200 := by
    have h1 : s62Scale inv2 ≤ (20 / 3 + 1 / 100000) * s62Scale inv1 + 1 / 1000000 := by
      have hm := mul_le_mul_of_nonneg_right hinv1_ub7 (s62Scale_nonneg hinv1_nn)
      linarith only [hinv2_ub_sq, hm, show s62Scale inv1 ^ 2 =
        s62Scale inv1 * s62Scale inv1 by ring]
    have h2 : s62Scale inv2 ^ 2 ≤
        (20 / 3 + 1 / 100000) * (s62Scale inv1 * s62Scale inv2) +
        (1 / 1000000) * s62Scale inv2 := by
      have hm := mul_le_mul_of_nonneg_right h1 (s62Scale_nonneg hinv2_nn)
      linarith only [hm, show s62Scale inv2 ^ 2 = s62Scale inv2 * s62Scale inv2 by ring,
        show s62Scale inv1 * s62Scale inv2 = s62Scale inv2 * s62Scale inv1 by ring]
    have h3 := mul_le_mul_of_nonneg_left hinv3_mul (by norm_num : (0 : ℝ) ≤ 20 / 3 + 1 / 100000)
    rw [mul_comm (s62Scale inv1) (s62Scale inv2)] at h2
    linarith only [hinv4_ub_sq, h2, h3, hinv2_ub50, hinv3_ub, s62Scale_nonneg hinv2_nn]
  exact ⟨hinv1_nn, hinv2_nn, hinv3_nn, hinv4_nn, hden_err, hnum_err, hden_lb, hBhc_lb, hdl_pos,
    hBhc_ne, hAhc_ub, hinv1_ub, hinv1_lo, hinv2_mul, hinv3_mul, hinv4_mul, hinv2_ub50, hinv3_ub,
    hinv2_ub_sq, hinv4_ub, hinv2_3, hinv1_m3, hm3_m4, hm3_mul1, hinv4_inv3⟩

lemma s62B3_cayley_approx {hk : S62C} {bd dh : Int}
    (hhc_n : ‖s62ToC hk‖ ≤ 742 / 1000)
    (hdn2_lo : s62D * s62D / 10 ≤
      (s62D - (s62MulConjMu0 hk).1) * (s62D - (s62MulConjMu0 hk).1) +
        (-(s62MulConjMu0 hk).2) * (-(s62MulConjMu0 hk).2))
    (_ : 0 ≤ bd)
    (hbd_sq : bd * bd ≤
      (s62D - (s62MulConjMu0 hk).1) * (s62D - (s62MulConjMu0 hk).1) +
        (-(s62MulConjMu0 hk).2) * (-(s62MulConjMu0 hk).2))
    (hdh_nn : 0 ≤ dh)
    (hdenlb_lo : 150000 ≤ bd - dh - 10) :
    let mh := s62MulMu0 hk
    let cmh := s62MulConjMu0 hk
    let num : S62C := (s62D + mh.1, mh.2)
    let den : S62C := (s62D - cmh.1, -cmh.2)
    let dn2 := den.1 * den.1 + den.2 * den.2
    let denlb := bd - dh - 10
    let invden : S62C := ((den.1 * s62D) * s62D / dn2, (-den.2 * s62D) * s62D / dn2)
    let q := s62CmulD num invden
    let f0 := s62CmulD q q
    let invden2 := s62CmulD invden invden
    let invden3 := s62CmulD invden2 invden
    let cmu := (6636 * s62D) / 3341
    let dfdh := s62CmulD ((cmu * num.1) / s62D, (cmu * num.2) / s62D) invden3
    let inv1 := (s62D * s62D) / denlb + 1
    let inv2 := (inv1 * inv1) / s62D + 1
    let inv3 := (inv2 * inv1) / s62D + 1
    let inv4 := (inv2 * inv2) / s62D + 1
    let hc := s62ToC hk
    let A : ℂ → ℂ := fun z => 1 + b3Mu0 * z
    let B : ℂ → ℂ := fun z => 1 - starRingEnd ℂ b3Mu0 * z
    ‖s62ToC f0 - b3CayleySq hc‖ ≤ (35 / 1000000 : ℝ) * max 1 (s62Scale inv3) ∧
      ‖s62ToC dfdh - 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc / B hc ^ 3‖ ≤
        (65 / 1000000 : ℝ) * max 1 (s62Scale inv4) ∧
      0 ≤ inv1 ∧ 0 ≤ inv2 ∧ 0 ≤ inv3 ∧ 0 ≤ inv4 ∧
      s62Scale denlb ≤ ‖B hc‖ ∧ B hc ≠ 0 ∧ ‖A hc‖ ≤ 175 / 100 ∧
      1 / s62Scale denlb ≤ s62Scale inv1 ∧
      s62Scale inv1 ^ 2 ≤ s62Scale inv2 ∧
      s62Scale inv2 * s62Scale inv1 ≤ s62Scale inv3 ∧
      s62Scale inv2 ^ 2 ≤ s62Scale inv4 ∧
      s62Scale inv2 ≤ (176 / 100 : ℝ) * s62Scale inv3 ∧
      max 1 (s62Scale inv3) ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv4) ∧
      s62Scale inv4 ≤ (20 / 3 : ℝ) * s62Scale inv3 + 1 / 200 ∧
      s62Scale inv3 ≤ 310 ∧ s62Scale inv4 ≤ 2200 ∧
      ‖2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc / B hc ^ 3‖ ≤ (35 / 10 : ℝ) * s62Scale inv3 ∧
      ‖b3CayleySq hc‖ ≤ (307 / 100 : ℝ) * s62Scale inv2 := by
  intro mh cmh num den dn2 denlb invden q f0 invden2 invden3 cmu dfdh
    inv1 inv2 inv3 inv4 hc A B
  have hD : (0 : Int) < s62D := by decide
  have hdh_nn_r : (0 : ℝ) ≤ (dh : ℝ) := by exact_mod_cast hdh_nn
  obtain ⟨hinv1_nn, hinv2_nn, hinv3_nn, hinv4_nn, hden_err, hnum_err, hden_lb, hBhc_lb, hdl_pos,
      hBhc_ne, hAhc_ub, hinv1_ub, hinv1_lo, hinv2_mul, hinv3_mul, hinv4_mul, hinv2_ub50, hinv3_ub,
      hinv2_ub_sq, hinv4_ub, hinv2_3, hinv1_m3, hm3_m4, hm3_mul1, hinv4_inv3⟩ :=
    s62B3_cayley_inv_bounds hhc_n hbd_sq hdh_nn hdenlb_lo
  have hdn2_pos : (0 : Int) < dn2 := by
    have hdn_eq : dn2 = (s62D - cmh.1) * (s62D - cmh.1) + (-cmh.2) * (-cmh.2) := rfl
    have : (1000000 : Int) * 1000000 / 10 ≤ dn2 := by rw [hdn_eq]; exact hdn2_lo
    omega
  have he1 := s62_abs_ediv_sub_le (n := (den.1 * s62D) * s62D) hdn2_pos
  have he2 := s62_abs_ediv_sub_le (n := (-den.2 * s62D) * s62D) hdn2_pos
  have hden_ne : s62ToC den ≠ 0 := fun h0 => by
    have : (15 / 100 : ℝ) ≤ s62Scale bd := by
      dsimp [s62Scale]; have : (150000 : ℝ) ≤ (bd : ℝ) := by exact_mod_cast (by omega : 150000 ≤ bd)
      linarith only [this]
    rw [h0, norm_zero] at hden_lb; linarith only [this, hden_lb]
  have hinv_den : (s62ToC den)⁻¹ =
      ((((den.1 * s62D : Int) : ℝ) * s62D / (dn2 : ℝ)) / 1000000 : ℂ) +
      (((((-den.2 * s62D : Int) : ℝ) * s62D / (dn2 : ℝ)) / 1000000) : ℝ) * Complex.I := by
    have hmul : s62ToC den *
        (((((den.1 * s62D : Int) : ℝ) * s62D / (dn2 : ℝ)) / 1000000 : ℂ) +
        (((((-den.2 * s62D : Int) : ℝ) * s62D / (dn2 : ℝ)) / 1000000) : ℝ) * Complex.I) = 1 := by
      have hdn_r : (dn2 : ℝ) ≠ 0 := by exact_mod_cast hdn2_pos.ne'
      have hdn_eq : (den.1 : ℝ) ^ 2 + (den.2 : ℝ) ^ 2 = (dn2 : ℝ) := by
        exact_mod_cast (by dsimp [dn2]; rw [sq, sq] : den.1 ^ 2 + den.2 ^ 2 = dn2)
      apply Complex.ext
      · simp [s62ToC, s62Scale, s62D]
        field_simp [hdn_r]; rw [← hdn_eq]; ring
      · simp [s62ToC, s62Scale, s62D]; ring
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hround : ‖s62ToC invden - (s62ToC den)⁻¹‖ ≤ 3 / 2000000 := by
    have hre' : |(s62ToC invden - (s62ToC den)⁻¹).re| ≤ 1 / 1000000 := by
      rw [hinv_den]
      have heq2 : (s62ToC invden -
          (((((den.1 * s62D : Int) : ℝ) * s62D / (dn2 : ℝ)) / 1000000 : ℂ) +
          (((((-den.2 * s62D : Int) : ℝ) * s62D / (dn2 : ℝ)) / 1000000) : ℝ) *
            Complex.I)).re =
          ((((den.1 * s62D) * s62D / dn2 : Int) : ℝ) -
            ((den.1 * s62D) * s62D : Int) / (dn2 : ℝ)) / 1000000 := by
        simp [invden, s62ToC, s62Scale, s62D]; ring
      rw [heq2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
      exact div_le_div_of_nonneg_right he1 (by norm_num)
    have him' : |(s62ToC invden - (s62ToC den)⁻¹).im| ≤ 1 / 1000000 := by
      rw [hinv_den]
      have heq2 : (s62ToC invden -
          (((((den.1 * s62D : Int) : ℝ) * s62D / (dn2 : ℝ)) / 1000000 : ℂ) +
          (((((-den.2 * s62D : Int) : ℝ) * s62D / (dn2 : ℝ)) / 1000000) : ℝ) *
            Complex.I)).im =
          ((((-den.2 * s62D) * s62D / dn2 : Int) : ℝ) -
            ((-den.2 * s62D) * s62D : Int) / (dn2 : ℝ)) / 1000000 := by
        simp [invden, s62ToC, s62Scale, s62D]; ring
      rw [heq2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
      exact div_le_div_of_nonneg_right he2 (by norm_num)
    exact (s62_norm_of_re_im_le (by norm_num) hre' him').trans (by norm_num)
  have hinv_diff : ‖(s62ToC den)⁻¹ - (B hc)⁻¹‖ ≤ (3 / 2000000 : ℝ) * s62Scale inv2 := by
    have hid : (s62ToC den)⁻¹ - (B hc)⁻¹ = (B hc - s62ToC den) / (s62ToC den * B hc) := by
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hden_ne hBhc_ne]; ring
    rw [hid, norm_div, norm_mul]
    have hden_s : s62Scale denlb ≤ ‖s62ToC den‖ := by
      have hsub : s62Scale denlb ≤ s62Scale bd := by
        dsimp [denlb, s62Scale]; push_cast; linarith only [hdh_nn_r]
      exact hsub.trans hden_lb
    have hprod_lb : s62Scale denlb * s62Scale denlb ≤ ‖s62ToC den‖ * ‖B hc‖ :=
      mul_le_mul hden_s hBhc_lb hdl_pos.le (norm_nonneg _)
    have hdiv : ‖B hc - s62ToC den‖ / (‖s62ToC den‖ * ‖B hc‖) ≤
        (3 / 2000000 : ℝ) / (s62Scale denlb * s62Scale denlb) := by
      rw [norm_sub_rev]
      exact div_le_div₀ (by positivity) hden_err (by positivity) hprod_lb
    have hsq : 1 / (s62Scale denlb * s62Scale denlb) ≤ s62Scale inv2 := by
      calc 1 / (s62Scale denlb * s62Scale denlb)
          = (1 / s62Scale denlb) * (1 / s62Scale denlb) := by ring
        _ ≤ s62Scale inv1 ^ 2 := by
            rw [sq]; exact mul_le_mul hinv1_ub hinv1_ub (by positivity) (s62Scale_nonneg hinv1_nn)
        _ ≤ s62Scale inv2 := hinv2_mul
    have h2 : (3 / 2000000 : ℝ) / (s62Scale denlb * s62Scale denlb) =
        (3 / 2000000 : ℝ) * (1 / (s62Scale denlb * s62Scale denlb)) := by ring
    rw [h2] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hinv_e : ‖s62ToC invden - (B hc)⁻¹‖ ≤ (3 / 2000000 : ℝ) * (1 + s62Scale inv2) := by
    have ht := norm_add_le (s62ToC invden - (s62ToC den)⁻¹) ((s62ToC den)⁻¹ - (B hc)⁻¹)
    have hid : s62ToC invden - (B hc)⁻¹ =
        (s62ToC invden - (s62ToC den)⁻¹) + ((s62ToC den)⁻¹ - (B hc)⁻¹) := by ring
    rw [← hid] at ht; linarith only [ht, hround, hinv_diff]
  have hinv_b : ‖s62ToC invden - (B hc)⁻¹‖ ≤ (10 / 1000000 : ℝ) * s62Scale inv2 := by
    have h1 : (1 : ℝ) ≤ 4 * s62Scale inv2 := by nlinarith only [hinv1_lo, hinv2_mul]
    linarith only [hinv_e, h1]
  have hBhc_inv : ‖(B hc)⁻¹‖ ≤ s62Scale inv1 := by
    rw [norm_inv, ← one_div]; exact (one_div_le_one_div_of_le hdl_pos hBhc_lb).trans hinv1_ub
  have hinvden_n : ‖s62ToC invden‖ ≤ s62Scale inv1 + 1 / 2000 := by
    have ht := norm_add_le (s62ToC invden - (B hc)⁻¹) (B hc)⁻¹
    have hid : s62ToC invden = (s62ToC invden - (B hc)⁻¹) + (B hc)⁻¹ := by ring
    rw [← hid] at ht
    linarith only [ht, hinv_b, hinv2_ub50, hBhc_inv]
  have hinv2_e : ‖s62ToC invden2 - (B hc)⁻¹ ^ 2‖ ≤
      (8 / 1000000 : ℝ) * max 1 (s62Scale inv3) := by
    have hcm := s62B3_cmulD_norm invden invden
    have hid : s62ToC invden2 - (B hc)⁻¹ ^ 2 =
        (s62ToC (s62CmulD invden invden) - s62ToC invden * s62ToC invden) +
        (s62ToC invden - (B hc)⁻¹) * (s62ToC invden + (B hc)⁻¹) := by
      dsimp [invden2]; ring
    rw [hid]
    have ht := norm_add_le
      (s62ToC (s62CmulD invden invden) - s62ToC invden * s62ToC invden)
      ((s62ToC invden - (B hc)⁻¹) * (s62ToC invden + (B hc)⁻¹))
    rw [norm_mul] at ht
    have hs : ‖s62ToC invden + (B hc)⁻¹‖ ≤ 2 * s62Scale inv1 + 1 / 2000 :=
      (norm_add_le _ _).trans (by linarith only [hinvden_n, hBhc_inv])
    have hm := mul_le_mul hinv_e hs (norm_nonneg _)
      (by have := s62Scale_nonneg hinv2_nn; positivity)
    have hm3_1 : (1 : ℝ) ≤ max 1 (s62Scale inv3) := le_max_left _ _
    have hm3_3 : s62Scale inv3 ≤ max 1 (s62Scale inv3) := le_max_right _ _
    nlinarith only [ht, hcm, hm, hinv3_mul, hinv1_m3, hm3_1, hm3_3, hinv2_ub50]
  have hinv3_e : ‖s62ToC invden3 - (B hc)⁻¹ ^ 3‖ ≤
      (16 / 1000000 : ℝ) * max 1 (s62Scale inv4) := by
    have hcm := s62B3_cmulD_norm invden2 invden
    have hid : s62ToC invden3 - (B hc)⁻¹ ^ 3 =
        (s62ToC (s62CmulD invden2 invden) - s62ToC invden2 * s62ToC invden) +
        (s62ToC invden2 - (B hc)⁻¹ ^ 2) * s62ToC invden +
        (B hc)⁻¹ ^ 2 * (s62ToC invden - (B hc)⁻¹) := by
      dsimp [invden3]; ring
    rw [hid]
    have t1 := norm_add_le
      (s62ToC (s62CmulD invden2 invden) - s62ToC invden2 * s62ToC invden +
        (s62ToC invden2 - (B hc)⁻¹ ^ 2) * s62ToC invden)
      ((B hc)⁻¹ ^ 2 * (s62ToC invden - (B hc)⁻¹))
    have t2 := norm_add_le (s62ToC (s62CmulD invden2 invden) - s62ToC invden2 * s62ToC invden)
      ((s62ToC invden2 - (B hc)⁻¹ ^ 2) * s62ToC invden)
    rw [norm_mul, norm_pow] at t1; rw [norm_mul] at t2
    have m1 := mul_le_mul hinv2_e hinvden_n (norm_nonneg _)
      (by have := s62Scale_nonneg hinv3_nn; positivity)
    have hsq : ‖(B hc)⁻¹‖ ^ 2 ≤ s62Scale inv2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hBhc_inv 2).trans hinv2_mul
    have m2 := mul_le_mul hsq hinv_e (norm_nonneg _)
      (by have := s62Scale_nonneg hinv2_nn; positivity)
    have hm4_1 : (1 : ℝ) ≤ max 1 (s62Scale inv4) := le_max_left _ _
    have hm4_4 : s62Scale inv4 ≤ max 1 (s62Scale inv4) := le_max_right _ _
    have h2_4 : s62Scale inv2 ≤ (178 / 100 : ℝ) * max 1 (s62Scale inv4) := by
      have h34 := hinv2_3.trans (mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (s62Scale inv3))
        (by norm_num))
      exact h34.trans (by linarith only [hm3_m4, hm4_1])
    have hexp1 : (8 / 1000000 : ℝ) * max 1 (s62Scale inv3) * (s62Scale inv1 + 1 / 2000) =
        (8 / 1000000) * (max 1 (s62Scale inv3) * s62Scale inv1) +
        (1 / 250000000) * max 1 (s62Scale inv3) := by ring
    have hexp2 : s62Scale inv2 * ((3 / 2000000 : ℝ) * (1 + s62Scale inv2)) =
        (3 / 2000000) * s62Scale inv2 + (3 / 2000000) * s62Scale inv2 ^ 2 := by ring
    linarith only [t1, t2, hcm, m1, hexp1, hm3_mul1, hm3_m4, m2, hexp2, h2_4,
      hinv4_mul, hm4_4, hm4_1]
  have hq_e : ‖s62ToC q - A hc / B hc‖ ≤ (9 / 1000000 : ℝ) * max 1 (s62Scale inv2) := by
    have hcm := s62B3_cmulD_norm num invden
    have hid : s62ToC q - A hc / B hc =
        (s62ToC (s62CmulD num invden) - s62ToC num * s62ToC invden) +
        (s62ToC num - A hc) * s62ToC invden + A hc * (s62ToC invden - (B hc)⁻¹) := by
      dsimp [q]; rw [div_eq_mul_inv]; ring
    rw [hid]
    have t1 := norm_add_le (s62ToC (s62CmulD num invden) - s62ToC num * s62ToC invden +
      (s62ToC num - A hc) * s62ToC invden) (A hc * (s62ToC invden - (B hc)⁻¹))
    have t2 := norm_add_le (s62ToC (s62CmulD num invden) - s62ToC num * s62ToC invden)
      ((s62ToC num - A hc) * s62ToC invden)
    rw [norm_mul] at t1; rw [norm_mul] at t2
    have m1 := mul_le_mul hnum_err hinvden_n (norm_nonneg _) (by positivity)
    have m2 := mul_le_mul hAhc_ub hinv_e (norm_nonneg _) (by positivity)
    have hm2_1 : (1 : ℝ) ≤ max 1 (s62Scale inv2) := le_max_left _ _
    have hm2_2 : s62Scale inv2 ≤ max 1 (s62Scale inv2) := le_max_right _ _
    have h1_2 : s62Scale inv1 ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv2) := by
      rcases le_total (s62Scale inv1) 1 with h | h
      · exact h.trans (by linarith only [hm2_1])
      · exact (by nlinarith only [h, hinv2_mul] : s62Scale inv1 ≤ s62Scale inv2).trans
          (by linarith only [hm2_1, hm2_2])
    linarith only [t1, t2, hcm, m1, m2, hm2_1, hm2_2, h1_2]
  have hf0_e : ‖s62ToC f0 - b3CayleySq hc‖ ≤ (35 / 1000000 : ℝ) * max 1 (s62Scale inv3) := by
    have hcm := s62B3_cmulD_norm q q
    have hQ_n : ‖A hc / B hc‖ ≤ (175 / 100 : ℝ) * s62Scale inv1 := by
      rw [div_eq_mul_inv, norm_mul]
      exact mul_le_mul hAhc_ub hBhc_inv (norm_nonneg _) (by norm_num)
    have hqQ_sum : ‖s62ToC q + A hc / B hc‖ ≤ (355 / 100 : ℝ) * s62Scale inv1 := by
      have ht := norm_add_le (s62ToC q - A hc / B hc) (2 * (A hc / B hc))
      have hid : s62ToC q + A hc / B hc = (s62ToC q - A hc / B hc) + 2 * (A hc / B hc) := by ring
      rw [← hid, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at ht
      have hm2 : max 1 (s62Scale inv2) ≤ 46 := max_le (by norm_num) hinv2_ub50
      have h1_lo : (57 / 100 : ℝ) ≤ s62Scale inv1 := hinv1_lo
      linarith only [ht, hq_e, hm2, h1_lo, hQ_n]
    have hid : s62ToC f0 - b3CayleySq hc =
        (s62ToC (s62CmulD q q) - s62ToC q * s62ToC q) +
        (s62ToC q - A hc / B hc) * (s62ToC q + A hc / B hc) := by
      dsimp [f0, b3CayleySq]; ring
    rw [hid]
    have t1 := norm_add_le (s62ToC (s62CmulD q q) - s62ToC q * s62ToC q)
      ((s62ToC q - A hc / B hc) * (s62ToC q + A hc / B hc))
    rw [norm_mul] at t1
    have m1 := mul_le_mul hq_e hqQ_sum (norm_nonneg _) (by positivity)
    have hm2_1 : max 1 (s62Scale inv2) * s62Scale inv1 ≤
        (101 / 100 : ℝ) * max 1 (s62Scale inv3) := by
      rcases le_total (s62Scale inv1) 1 with h | h
      · have h2 : s62Scale inv2 ≤ 1 + 1 / 1000000 := by
          nlinarith only [h, hinv2_ub_sq, s62Scale_nonneg hinv1_nn]
        have hm := mul_le_mul (max_le (by norm_num : (1 : ℝ) ≤ 1 + 1 / 1000000) h2)
          h (s62Scale_nonneg hinv1_nn) (by norm_num)
        exact hm.trans (by linarith only [le_max_left (1 : ℝ) (s62Scale inv3)])
      · have h12 : s62Scale inv1 ≤ s62Scale inv2 := by nlinarith only [h, hinv2_mul]
        have h2ge : 1 ≤ s62Scale inv2 := h.trans h12
        rw [max_eq_right h2ge]
        have hm_r := le_max_right (1 : ℝ) (s62Scale inv3)
        have hm_l := le_max_left (1 : ℝ) (s62Scale inv3)
        exact hinv3_mul.trans (by linarith only [hm_r, hm_l])
    have hm3_1 : (1 : ℝ) ≤ max 1 (s62Scale inv3) := le_max_left _ _
    nlinarith only [t1, hcm, m1, hm2_1, hm3_1]
  have hcm_eq : 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) = ((2 * (3318 / 3341 : ℝ) : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ b3Mu0 =
        (((1659 : ℝ) : ℂ) + ((2900 : ℝ) : ℂ) * Complex.I) / ((3341 : ℝ) : ℂ) := by
      have hm : b3Mu0 = (((1659 : ℝ) : ℂ) - ((2900 : ℝ) : ℂ) * Complex.I) /
          ((3341 : ℝ) : ℂ) := rfl
      rw [hm, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
    apply Complex.ext <;> (rw [hconj]; simp [b3Mu0]; norm_num)
  have hdfdh_e : ‖s62ToC dfdh - 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc / B hc ^ 3‖ ≤
      (65 / 1000000 : ℝ) * max 1 (s62Scale inv4) := by
    let cmuN : S62C := ((cmu * num.1) / s62D, (cmu * num.2) / s62D)
    have hcm := s62B3_cmulD_norm cmuN invden3
    have hcmu_v : |s62Scale cmu - 2 * (3318 / 3341 : ℝ)| ≤ 1 / 1000000 := by
      have ha := s62_abs_ediv_sub_le (n := 6636 * s62D) (by decide : (0 : Int) < 3341)
      have heq : s62Scale cmu - 2 * (3318 / 3341 : ℝ) =
          ((((6636 * s62D) / 3341 : Int) : ℝ) - ((6636 * s62D : Int) : ℝ) / 3341) /
            1000000 := by
        dsimp [cmu, s62Scale, s62D]; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
      exact div_le_div_of_nonneg_right ha (by norm_num)
    have hcmuN_err : ‖s62ToC cmuN - 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc‖ ≤
        65 / 10000000 := by
      have ha1 := s62_abs_ediv_sub_le (n := cmu * num.1) hD
      have ha2 := s62_abs_ediv_sub_le (n := cmu * num.2) hD
      have hr_div : ‖s62ToC cmuN - (s62Scale cmu : ℂ) * s62ToC num‖ ≤ 3 / 2000000 := by
        have hre' : |(s62ToC cmuN - (s62Scale cmu : ℂ) * s62ToC num).re| ≤ 1 / 1000000 := by
          have heq : (s62ToC cmuN - (s62Scale cmu : ℂ) * s62ToC num).re =
              ((((cmu * num.1) / s62D : Int) : ℝ) - ((cmu * num.1 : Int) : ℝ) / (s62D : ℝ)) /
                1000000 := by
            dsimp [cmuN, s62ToC, s62Scale, s62D]; simp; ring
          rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
          exact div_le_div_of_nonneg_right ha1 (by norm_num)
        have him' : |(s62ToC cmuN - (s62Scale cmu : ℂ) * s62ToC num).im| ≤ 1 / 1000000 := by
          have heq : (s62ToC cmuN - (s62Scale cmu : ℂ) * s62ToC num).im =
              ((((cmu * num.2) / s62D : Int) : ℝ) - ((cmu * num.2 : Int) : ℝ) / (s62D : ℝ)) /
                1000000 := by
            dsimp [cmuN, s62ToC, s62Scale, s62D]; simp; ring
          rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
          exact div_le_div_of_nonneg_right ha2 (by norm_num)
        exact (s62_norm_of_re_im_le (by norm_num) hre' him').trans (by norm_num)
      have hcmu_b : |s62Scale cmu| ≤ 2 := by
        have ht := abs_add_le (s62Scale cmu - 2 * (3318 / 3341 : ℝ)) (2 * (3318 / 3341 : ℝ))
        have hid : s62Scale cmu - 2 * (3318 / 3341 : ℝ) + 2 * (3318 / 3341 : ℝ) =
            s62Scale cmu := by ring
        rw [hid] at ht
        have h2 : |2 * (3318 / 3341 : ℝ)| = 2 * (3318 / 3341) := abs_of_pos (by norm_num)
        linarith only [ht, hcmu_v, h2]
      have hid : s62ToC cmuN - 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc =
          (s62ToC cmuN - (s62Scale cmu : ℂ) * s62ToC num) +
          ((s62Scale cmu : ℂ) * (s62ToC num - A hc) +
            ((s62Scale cmu - 2 * (3318 / 3341 : ℝ) : ℝ) : ℂ) * A hc) := by
        rw [hcm_eq]; push_cast; ring
      rw [hid]
      have t1 := norm_add_le (s62ToC cmuN - (s62Scale cmu : ℂ) * s62ToC num)
        ((s62Scale cmu : ℂ) * (s62ToC num - A hc) +
          ((s62Scale cmu - 2 * (3318 / 3341 : ℝ) : ℝ) : ℂ) * A hc)
      have t2 := norm_add_le ((s62Scale cmu : ℂ) * (s62ToC num - A hc))
        (((s62Scale cmu - 2 * (3318 / 3341 : ℝ) : ℝ) : ℂ) * A hc)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs] at t2
      have m1 := mul_le_mul hcmu_b hnum_err (norm_nonneg _) (by positivity)
      have m2 := mul_le_mul hcmu_v hAhc_ub (norm_nonneg _) (by positivity)
      linarith only [t1, t2, hr_div, m1, m2]
    have hcm_a_ub : ‖2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc‖ ≤ 35 / 10 := by
      rw [hcm_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hm := mul_le_mul (by norm_num : 2 * (3318 / 3341 : ℝ) ≤ 2) hAhc_ub (norm_nonneg _)
        (by norm_num)
      linarith only [hm]
    have hinv3_b : ‖s62ToC invden3‖ ≤ s62Scale inv3 + 1 / 10 := by
      have ht := norm_add_le (s62ToC invden3 - (B hc)⁻¹ ^ 3) ((B hc)⁻¹ ^ 3)
      have hid : s62ToC invden3 = (s62ToC invden3 - (B hc)⁻¹ ^ 3) + (B hc)⁻¹ ^ 3 := by ring
      rw [← hid, norm_pow] at ht
      have h1 : ‖(B hc)⁻¹‖ ^ 3 ≤ s62Scale inv3 := by
        have h2 : ‖(B hc)⁻¹‖ ^ 2 ≤ s62Scale inv2 :=
          (pow_le_pow_left₀ (norm_nonneg _) hBhc_inv 2).trans hinv2_mul
        calc ‖(B hc)⁻¹‖ ^ 3 = ‖(B hc)⁻¹‖ ^ 2 * ‖(B hc)⁻¹‖ := by ring
          _ ≤ s62Scale inv2 * s62Scale inv1 :=
              mul_le_mul h2 hBhc_inv (norm_nonneg _) (s62Scale_nonneg hinv2_nn)
          _ ≤ s62Scale inv3 := hinv3_mul
      have hm4_ub : max 1 (s62Scale inv4) ≤ 2200 := max_le (by norm_num) hinv4_ub
      linarith only [ht, hinv3_e, h1, hm4_ub]
    have hid : s62ToC dfdh - 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc / B hc ^ 3 =
        (s62ToC (s62CmulD cmuN invden3) - s62ToC cmuN * s62ToC invden3) +
        (s62ToC cmuN - 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc) * s62ToC invden3 +
        2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc * (s62ToC invden3 - (B hc)⁻¹ ^ 3) := by
      dsimp [dfdh, cmuN]; rw [div_eq_mul_inv, inv_pow]; ring
    rw [hid]
    have t1 := norm_add_le
      ((s62ToC (s62CmulD cmuN invden3) - s62ToC cmuN * s62ToC invden3) +
        (s62ToC cmuN - 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc) * s62ToC invden3)
      (2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc * (s62ToC invden3 - (B hc)⁻¹ ^ 3))
    have t2 := norm_add_le (s62ToC (s62CmulD cmuN invden3) - s62ToC cmuN * s62ToC invden3)
      ((s62ToC cmuN - 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc) * s62ToC invden3)
    rw [norm_mul] at t1; rw [norm_mul] at t2
    have m1 := mul_le_mul hcmuN_err hinv3_b (norm_nonneg _) (by positivity)
    have m2 := mul_le_mul hcm_a_ub hinv3_e (norm_nonneg _) (by positivity)
    have hm4_1 : (1 : ℝ) ≤ max 1 (s62Scale inv4) := le_max_left _ _
    have h3_m4 : s62Scale inv3 ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv4) :=
      (le_max_right (1 : ℝ) (s62Scale inv3)).trans hm3_m4
    have hinv3_b' : s62Scale inv3 + 1 / 10 ≤ (111 / 100 : ℝ) * max 1 (s62Scale inv4) := by
      linarith only [h3_m4, hm4_1]
    have m1' : ‖s62ToC cmuN - 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc‖ * ‖s62ToC invden3‖ ≤
        (73 / 10000000 : ℝ) * max 1 (s62Scale inv4) := by
      refine m1.trans ?_
      have h0 := mul_le_mul_of_nonneg_left hinv3_b' (by norm_num : (0 : ℝ) ≤ 65 / 10000000)
      linarith only [h0, hm4_1]
    linarith only [t1, t2, hcm, m1', m2, hm4_1]
  have hdf_hc_b : ‖2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * A hc / B hc ^ 3‖ ≤
      (35 / 10 : ℝ) * s62Scale inv3 := by
    have hcm_b : ‖2 * (b3Mu0 + starRingEnd ℂ b3Mu0)‖ ≤ 2 := by
      rw [hcm_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_num
    rw [norm_div, norm_mul, norm_pow]
    have hinv_b3 : (1 / ‖B hc‖) ^ 3 ≤ s62Scale inv3 := by
      have h1 : 1 / ‖B hc‖ ≤ s62Scale inv1 :=
        (one_div_le_one_div_of_le hdl_pos hBhc_lb).trans hinv1_ub
      calc (1 / ‖B hc‖) ^ 3 = (1 / ‖B hc‖) ^ 2 * (1 / ‖B hc‖) := by ring
        _ ≤ s62Scale inv1 ^ 2 * s62Scale inv1 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) h1 (by positivity) (by positivity)
        _ ≤ s62Scale inv2 * s62Scale inv1 :=
            mul_le_mul_of_nonneg_right hinv2_mul (s62Scale_nonneg hinv1_nn)
        _ ≤ s62Scale inv3 := hinv3_mul
    rw [div_eq_mul_one_div, show 1 / ‖B hc‖ ^ 3 = (1 / ‖B hc‖) ^ 3 by ring]
    have hm_cm_a : ‖2 * (b3Mu0 + starRingEnd ℂ b3Mu0)‖ * ‖A hc‖ ≤ 35 / 10 :=
      (mul_le_mul hcm_b hAhc_ub (norm_nonneg _) (by norm_num)).trans (by norm_num)
    exact mul_le_mul hm_cm_a hinv_b3 (by positivity) (by norm_num)
  have hf_hc_b : ‖b3CayleySq hc‖ ≤ (307 / 100 : ℝ) * s62Scale inv2 := by
    have hQ : ‖A hc / B hc‖ ≤ (175 / 100 : ℝ) * s62Scale inv1 := by
      rw [div_eq_mul_inv, norm_mul]; exact mul_le_mul hAhc_ub hBhc_inv (norm_nonneg _) (by norm_num)
    dsimp [b3CayleySq]; rw [norm_pow]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hQ 2
    nlinarith only [h1, hinv2_mul]
  exact ⟨hf0_e, hdfdh_e, hinv1_nn, hinv2_nn, hinv3_nn, hinv4_nn, hBhc_lb, hBhc_ne, hAhc_ub,
    hinv1_ub, hinv2_mul, hinv3_mul, hinv4_mul, hinv2_3, hm3_m4, hinv4_inv3, hinv3_ub, hinv4_ub,
    hdf_hc_b, hf_hc_b⟩

private lemma s62_scale_max_eq (n : Int) :
    s62Scale (max s62D n) = max 1 (s62Scale n) := by
  dsimp [s62Scale, s62D]
  rcases le_total (1000000 : Int) n with h' | h'
  · have hr : (1 : ℝ) ≤ (n : ℝ) / 1000000 := by
      have : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h'
      linarith only [this]
    rw [max_eq_right h', max_eq_right hr]
  · have hl : (n : ℝ) / 1000000 ≤ 1 := by
      have : (n : ℝ) ≤ 1000000 := by exact_mod_cast h'
      linarith only [this]
    rw [max_eq_left h', max_eq_left hl]; norm_num

lemma s62B3Coord_wc_part {e0 f0 : S62C} {erre0 inv3 : Int}
    (herre0 : erre0 = 600)
    {hc e0_exact : ℂ}
    (hf0_e : ‖s62ToC f0 - b3CayleySq hc‖ ≤ (35 / 1000000 : ℝ) * max 1 (s62Scale inv3))
    (he0_n : ‖e0_exact‖ = 65)
    (he0_err : s62Norm1 (e0_exact - s62ToC e0) ≤ s62Scale erre0) :
    let wck_v := s62CmulD e0 f0
    let errwc := (erre0 * s62CL1 f0) / s62D + (20000 * max s62D inv3) / s62D + 500
    s62Norm1 (e0_exact * b3CayleySq hc - s62ToC wck_v) ≤
      s62Scale errwc - (4300 / 1000000 : ℝ) * max 1 (s62Scale inv3) := by
  intro wck_v errwc
  have hD : (0 : Int) < s62D := by decide
  let δe0 := e0_exact - s62ToC e0
  let f_hc := b3CayleySq hc
  have hcm := s62_norm1_cmulD_sub e0 f0
  have hm1 : s62Norm1 (δe0 * s62ToC f0) ≤ s62Scale ((erre0 * s62CL1 f0) / s62D + 1) := by
    refine (s62_norm1_mul δe0 (s62ToC f0)).trans ?_
    rw [s62_norm1_toC]
    exact (mul_le_mul he0_err le_rfl (s62Scale_nonneg (s62_cl1_nonneg f0))
      (s62Scale_nonneg (by omega))).trans (s62_scale_mul_div_le erre0 (s62CL1 f0))
  have hm2 : s62Norm1 (e0_exact * (f_hc - s62ToC f0)) ≤
      (71 / 50 : ℝ) * 65 * ((35 / 1000000 : ℝ) * max 1 (s62Scale inv3)) := by
    refine (s62_norm1_le (e0_exact * (f_hc - s62ToC f0))).trans ?_
    rw [norm_mul, he0_n]
    nlinarith only [hf0_e, norm_sub_rev f_hc (s62ToC f0)]
  have hid : e0_exact * f_hc - s62ToC wck_v =
      δe0 * s62ToC f0 + e0_exact * (f_hc - s62ToC f0) -
        (s62ToC (s62CmulD e0 f0) - s62ToC e0 * s62ToC f0) := by
    dsimp [wck_v, δe0]; ring
  rw [hid]
  have t1 := s62_norm1_sub (δe0 * s62ToC f0 + e0_exact * (f_hc - s62ToC f0))
    (s62ToC (s62CmulD e0 f0) - s62ToC e0 * s62ToC f0)
  have t2 := s62_norm1_add (δe0 * s62ToC f0) (e0_exact * (f_hc - s62ToC f0))
  have hed := s62_abs_ediv_sub_le (n := 20000 * max s62D inv3) hD
  have h20 : ((20000 : ℝ) * max 1 (s62Scale inv3)) / 1000000 ≤
      s62Scale ((20000 * max s62D inv3) / s62D) + 1 / 1000000 := by
    have hlo := (abs_le.mp hed).1
    have h1 : (((20000 * max s62D inv3 : Int) : ℝ) / 1000000 - 1) ≤
        (((20000 * max s62D inv3) / s62D : Int) : ℝ) := by
      dsimp [s62D] at hlo ⊢; linarith only [hlo]
    rw [← s62_scale_max_eq inv3]
    dsimp [s62Scale]; push_cast at h1 ⊢
    linarith only [h1]
  have hm3_1 : (1 : ℝ) ≤ max 1 (s62Scale inv3) := le_max_left _ _
  have hm2' : s62Norm1 (e0_exact * (f_hc - s62ToC f0)) +
      (4300 / 1000000 : ℝ) * max 1 (s62Scale inv3) ≤
      ((20000 : ℝ) * max 1 (s62Scale inv3)) / 1000000 := by
    linarith only [hm2, hm3_1]
  dsimp [s62Scale, errwc] at hm1 hm2' hcm h20 hm3_1 ⊢
  push_cast at hm1 hm2' hcm h20 hm3_1 ⊢
  linarith only [t1, t2, hm1, hm2', hcm, h20, hm3_1]

lemma s62B3Coord_wsk_part {e0 f0 dfdh p0 uc : S62C} (k : Fin 3)
    {erre0 inv3 inv4 : Int}
    (herre0 : erre0 = 600) (hinv3_nn : 0 ≤ inv3) (_ : 0 ≤ inv4)
    {f_hc df_hc e0_exact : ℂ}
    (hf0_e : ‖s62ToC f0 - f_hc‖ ≤ (35 / 1000000 : ℝ) * max 1 (s62Scale inv3))
    (hdfdh_e : ‖s62ToC dfdh - df_hc‖ ≤ (65 / 1000000 : ℝ) * max 1 (s62Scale inv4))
    (hdf_n_ub : ‖s62ToC dfdh‖ ≤ (35 / 10 : ℝ) * s62Scale inv3 + 1)
    (hp0_e : ‖s62ToC p0 - b3PolyP (s62Omega ^ (k : ℕ) * s62ToC uc)‖ ≤ 11 / 1000000)
    (hp0_b : ‖b3PolyP (s62Omega ^ (k : ℕ) * s62ToC uc)‖ ≤ 74 / 100)
    (hm3_m4 : max 1 (s62Scale inv3) ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv4))
    (he0_n : ‖e0_exact‖ = 65)
    (he0_err : s62Norm1 (e0_exact - s62ToC e0) ≤ s62Scale erre0) :
    let itf0 : S62C := (-(2103500 * f0.2) / s62D, (2103500 * f0.1) / s62D)
    let wsk_v := s62CmulD e0 (s62Cadd itf0 (s62CmulD dfdh p0))
    let errws := (erre0 * (s62CL1 f0 * 3 + s62CL1 (s62CmulD dfdh p0))) / s62D +
      (93 * 2500 * s62CL1 f0) / s62D + (30000 * max s62D inv4) / s62D + 500
    let v0 := s62Omega ^ (k : ℕ) * s62ToC uc
    s62Norm1 (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0) -
      s62ToC wsk_v) ≤ s62Scale errws := by
  intro itf0 wsk_v errws v0
  have hD : (0 : Int) < s62D := by decide
  have hth := b3_thetaEq_bounds
  let δe0 := e0_exact - s62ToC e0
  have h_itf0 : s62Norm1 (((b3ThetaEq : ℂ) * Complex.I) * f_hc - s62ToC itf0) ≤
      200 / 1000000 * s62Scale (s62CL1 f0) +
      (110 : ℝ) / 1000000 * max 1 (s62Scale inv3) + 2 / 1000000 := by
    have ha1 := s62_abs_ediv_sub_le (n := -(2103500 * f0.2)) hD
    have ha2 := s62_abs_ediv_sub_le (n := 2103500 * f0.1) hD
    have hth_d : |b3ThetaEq - 2103500 / 1000000| ≤ 200 / 1000000 := by
      rw [abs_le]; constructor <;> linarith only [hth.1, hth.2]
    have hid1 : ((b3ThetaEq : ℂ) * Complex.I) * f_hc - s62ToC itf0 =
        (((b3ThetaEq - 2103500 / 1000000 : ℝ) : ℂ) * Complex.I) * s62ToC f0 +
        ((b3ThetaEq : ℂ) * Complex.I) * (f_hc - s62ToC f0) +
        ((((2103500 / 1000000 : ℝ) : ℂ) * Complex.I) * s62ToC f0 - s62ToC itf0) := by
      push_cast; ring
    have hn_a : s62Norm1 ((((b3ThetaEq - 2103500 / 1000000 : ℝ) : ℂ) * Complex.I) *
        s62ToC f0) ≤ 200 / 1000000 * s62Scale (s62CL1 f0) := by
      have h1 := s62_norm1_mul (((b3ThetaEq - 2103500 / 1000000 : ℝ) : ℂ) * Complex.I)
        (s62ToC f0)
      have h2 : s62Norm1 (((b3ThetaEq - 2103500 / 1000000 : ℝ) : ℂ) * Complex.I) =
          |b3ThetaEq - 2103500 / 1000000| := by dsimp [s62Norm1]; simp
      rw [h2, s62_norm1_toC] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hth_d (s62Scale_nonneg (s62_cl1_nonneg f0)))
    have hn_b : s62Norm1 (((b3ThetaEq : ℂ) * Complex.I) * (f_hc - s62ToC f0)) ≤
        110 / 1000000 * max 1 (s62Scale inv3) := by
      refine (s62_norm1_le _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by linarith only [hth.1])]
      have hf0_e' : ‖f_hc - s62ToC f0‖ ≤ (35 / 1000000 : ℝ) * max 1 (s62Scale inv3) := by
        rw [norm_sub_rev]; exact hf0_e
      have hm := mul_le_mul (by linarith only [hth.2] : b3ThetaEq ≤ 211 / 100)
        hf0_e' (norm_nonneg _) (by norm_num)
      linarith only [hm, le_max_left (1 : ℝ) (s62Scale inv3)]
    have hn_c : s62Norm1 ((((2103500 / 1000000 : ℝ) : ℂ) * Complex.I) * s62ToC f0 -
        s62ToC itf0) ≤ 2 / 1000000 := by
      have hre' : |((((2103500 / 1000000 : ℝ) : ℂ) * Complex.I) * s62ToC f0 -
          s62ToC itf0).re| ≤ 1 / 1000000 := by
        have heq : ((((2103500 / 1000000 : ℝ) : ℂ) * Complex.I) * s62ToC f0 -
            s62ToC itf0).re =
            (-(2103500 * (f0.2 : ℝ)) / (s62D : ℝ) -
              ((-(2103500 * f0.2) / s62D : Int) : ℝ)) / 1000000 := by
          simp [itf0, s62ToC, s62Scale, s62D]; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000), abs_sub_comm]
        exact div_le_div_of_nonneg_right
          (by dsimp [s62D] at ha1 ⊢; push_cast at ha1 ⊢; exact ha1) (by norm_num)
      have him' : |((((2103500 / 1000000 : ℝ) : ℂ) * Complex.I) * s62ToC f0 -
          s62ToC itf0).im| ≤ 1 / 1000000 := by
        have heq : ((((2103500 / 1000000 : ℝ) : ℂ) * Complex.I) * s62ToC f0 -
            s62ToC itf0).im =
            ((2103500 * (f0.1 : ℝ)) / (s62D : ℝ) -
              ((2103500 * f0.1 / s62D : Int) : ℝ)) / 1000000 := by
          simp [itf0, s62ToC, s62Scale, s62D]; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000), abs_sub_comm]
        exact div_le_div_of_nonneg_right
          (by dsimp [s62D] at ha2 ⊢; push_cast at ha2 ⊢; exact ha2) (by norm_num)
      dsimp [s62Norm1]
      exact (add_le_add hre' him').trans_eq (by norm_num)
    rw [hid1]
    have t1 := s62_norm1_add
      ((((b3ThetaEq - 2103500 / 1000000 : ℝ) : ℂ) * Complex.I) * s62ToC f0 +
        ((b3ThetaEq : ℂ) * Complex.I) * (f_hc - s62ToC f0))
      ((((2103500 / 1000000 : ℝ) : ℂ) * Complex.I) * s62ToC f0 - s62ToC itf0)
    have t2 := s62_norm1_add
      ((((b3ThetaEq - 2103500 / 1000000 : ℝ) : ℂ) * Complex.I) * s62ToC f0)
      (((b3ThetaEq : ℂ) * Complex.I) * (f_hc - s62ToC f0))
    have hcl0 := s62Scale_nonneg (s62_cl1_nonneg f0)
    linarith only [t1, t2, hn_a, hn_b, hn_c, hcl0]
  have h_dfdhp0 : s62Norm1 (df_hc * b3PolyP v0 - s62ToC (s62CmulD dfdh p0)) ≤
      (145 : ℝ) / 1000000 * max 1 (s62Scale inv4) := by
    have hcm := s62_norm1_cmulD_sub dfdh p0
    have hid : df_hc * b3PolyP v0 - s62ToC (s62CmulD dfdh p0) =
        (df_hc - s62ToC dfdh) * b3PolyP v0 + s62ToC dfdh * (b3PolyP v0 - s62ToC p0) -
          (s62ToC (s62CmulD dfdh p0) - s62ToC dfdh * s62ToC p0) := by ring
    have hn1 : s62Norm1 ((df_hc - s62ToC dfdh) * b3PolyP v0) ≤
        (71 / 50 : ℝ) * ((65 / 1000000 : ℝ) * max 1 (s62Scale inv4)) * (74 / 100) := by
      refine (s62_norm1_le ((df_hc - s62ToC dfdh) * b3PolyP v0)).trans ?_
      rw [norm_mul, norm_sub_rev]
      have hm := mul_le_mul hdfdh_e hp0_b (norm_nonneg _) (by positivity)
      nlinarith only [hm]
    have hn2 : s62Norm1 (s62ToC dfdh * (b3PolyP v0 - s62ToC p0)) ≤
        (71 / 50 : ℝ) * ((35 / 10 : ℝ) * s62Scale inv3 + 1) * (11 / 1000000) := by
      refine (s62_norm1_le (s62ToC dfdh * (b3PolyP v0 - s62ToC p0))).trans ?_
      rw [norm_mul, norm_sub_rev]
      have hdf_nn : 0 ≤ (35 / 10 : ℝ) * s62Scale inv3 + 1 := by
        have := s62Scale_nonneg hinv3_nn; positivity
      have hm := mul_le_mul hdf_n_ub hp0_e (norm_nonneg _) hdf_nn
      nlinarith only [hm]
    rw [hid]
    have t1 := s62_norm1_sub ((df_hc - s62ToC dfdh) * b3PolyP v0 +
      s62ToC dfdh * (b3PolyP v0 - s62ToC p0))
      (s62ToC (s62CmulD dfdh p0) - s62ToC dfdh * s62ToC p0)
    have t2 := s62_norm1_add ((df_hc - s62ToC dfdh) * b3PolyP v0)
      (s62ToC dfdh * (b3PolyP v0 - s62ToC p0))
    have hm4_1 : (1 : ℝ) ≤ max 1 (s62Scale inv4) := le_max_left _ _
    have h3_4 : s62Scale inv3 ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv4) :=
      (le_max_right (1 : ℝ) (s62Scale inv3)).trans hm3_m4
    have hinv3_0 := s62Scale_nonneg hinv3_nn
    dsimp [s62Scale] at hcm; push_cast at hcm
    linarith only [t1, t2, hn1, hn2, hcm, hm4_1, h3_4, hinv3_0]
  have hcm_e := s62_norm1_cmulD_sub e0 (s62Cadd itf0 (s62CmulD dfdh p0))
  have hm_d : s62Norm1 (δe0 * s62ToC (s62Cadd itf0 (s62CmulD dfdh p0))) ≤
      s62Scale ((erre0 * (s62CL1 f0 * 3 + s62CL1 (s62CmulD dfdh p0))) / s62D + 2) := by
    have hit_l1 : s62Norm1 (s62ToC itf0) ≤ 3 * s62Scale (s62CL1 f0) + 2 / 1000000 := by
      have h1 : |((-(2103500 * f0.2) / s62D : Int) : ℝ)| ≤
          (2103500 * |(f0.2 : ℝ)|) / 1000000 + 1 := by
        have hd := s62_abs_ediv_sub_le (n := -(2103500 * f0.2)) hD
        have hd' : |(((-(2103500 * f0.2) / 1000000 : Int) : ℝ) -
            (-(2103500 * (f0.2 : ℝ))) / 1000000)| ≤ 1 := by
          dsimp [s62D] at hd; push_cast at hd; exact hd
        have ha := abs_add_le
          (((-(2103500 * f0.2) / 1000000 : Int) : ℝ) - (-(2103500 * (f0.2 : ℝ))) / 1000000)
          ((-(2103500 * (f0.2 : ℝ))) / 1000000)
        rw [sub_add_cancel, abs_div, abs_neg, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2103500),
          abs_of_pos (by norm_num : (0 : ℝ) < 1000000)] at ha
        dsimp [s62D]; linarith only [hd', ha]
      have h2 : |(((2103500 * f0.1) / s62D : Int) : ℝ)| ≤
          (2103500 * |(f0.1 : ℝ)|) / 1000000 + 1 := by
        have hd := s62_abs_ediv_sub_le (n := 2103500 * f0.1) hD
        have hd' : |(((2103500 * f0.1) / 1000000 : Int) : ℝ) -
            (2103500 * (f0.1 : ℝ)) / 1000000| ≤ 1 := by
          dsimp [s62D] at hd; push_cast at hd; exact hd
        have ha := abs_add_le
          ((((2103500 * f0.1) / 1000000 : Int) : ℝ) - (2103500 * (f0.1 : ℝ)) / 1000000)
          ((2103500 * (f0.1 : ℝ)) / 1000000)
        rw [sub_add_cancel, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2103500),
          abs_of_pos (by norm_num : (0 : ℝ) < 1000000)] at ha
        dsimp [s62D]; linarith only [hd', ha]
      have hf_eq := s62_norm1_toC f0
      dsimp [s62Norm1, s62ToC, itf0, s62Scale] at hf_eq ⊢
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.mul_im,
        zero_add] at hf_eq ⊢
      rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)] at hf_eq ⊢
      dsimp [s62D] at h1 h2 ⊢
      linarith only [h1, h2, hf_eq, abs_nonneg (f0.1 : ℝ), abs_nonneg (f0.2 : ℝ)]
    have htot_s1 : s62Norm1 (s62ToC (s62Cadd itf0 (s62CmulD dfdh p0))) ≤
        s62Scale (s62CL1 f0 * 3 + s62CL1 (s62CmulD dfdh p0)) + 2 / 1000000 := by
      have ht' := s62_norm1_add (s62ToC itf0) (s62ToC (s62CmulD dfdh p0))
      nth_rw 2 [s62_norm1_toC] at ht'; rw [s62_toC_add]
      dsimp [s62Scale] at hit_l1 ht' ⊢; push_cast at hit_l1 ht' ⊢; linarith only [ht', hit_l1]
    have hm := mul_le_mul he0_err htot_s1 (s62_norm1_nonneg _) (s62Scale_nonneg (by omega))
    have hmul_sc := s62_scale_mul_div_le erre0 (s62CL1 f0 * 3 + s62CL1 (s62CmulD dfdh p0))
    have he0_v : s62Scale erre0 * (2 / 1000000) ≤ 1 / 1000000 := by
      rw [herre0]; dsimp [s62Scale]; push_cast; norm_num
    refine (s62_norm1_mul δe0 (s62ToC (s62Cadd itf0 (s62CmulD dfdh p0)))).trans ?_
    dsimp [s62Scale] at hm hmul_sc he0_v ⊢; push_cast at hm hmul_sc he0_v ⊢
    nlinarith only [hm, hmul_sc, he0_v, s62_cl1_nonneg f0, s62_cl1_nonneg (s62CmulD dfdh p0)]
  have h_lin_err : s62Norm1 (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc +
      df_hc * b3PolyP v0 - s62ToC (s62Cadd itf0 (s62CmulD dfdh p0)))) ≤
      (923 / 10 : ℝ) * ((200 / 1000000 * s62Scale (s62CL1 f0) +
        (110 : ℝ) / 1000000 * max 1 (s62Scale inv3) + 2 / 1000000) +
        (145 : ℝ) / 1000000 * max 1 (s62Scale inv4)) := by
    have hid1 : ((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0 -
        s62ToC (s62Cadd itf0 (s62CmulD dfdh p0)) =
        (((b3ThetaEq : ℂ) * Complex.I) * f_hc - s62ToC itf0) +
          (df_hc * b3PolyP v0 - s62ToC (s62CmulD dfdh p0)) := by
      rw [s62_toC_add]; ring
    rw [hid1]
    have ht := s62_norm1_add (((b3ThetaEq : ℂ) * Complex.I) * f_hc - s62ToC itf0)
      (df_hc * b3PolyP v0 - s62ToC (s62CmulD dfdh p0))
    have hm := s62_norm1_mul e0_exact ((((b3ThetaEq : ℂ) * Complex.I) * f_hc - s62ToC itf0) +
      (df_hc * b3PolyP v0 - s62ToC (s62CmulD dfdh p0)))
    have he0_1 : s62Norm1 e0_exact ≤ 923 / 10 := by
      have := s62_norm1_le e0_exact; rw [he0_n] at this; linarith only [this]
    have hsum := le_trans ht (add_le_add h_itf0 h_dfdhp0)
    exact hm.trans (mul_le_mul he0_1 hsum (s62_norm1_nonneg _) (by norm_num))
  have hid : e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0) -
      s62ToC wsk_v =
      δe0 * s62ToC (s62Cadd itf0 (s62CmulD dfdh p0)) +
      e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0 -
        s62ToC (s62Cadd itf0 (s62CmulD dfdh p0))) -
      (s62ToC (s62CmulD e0 (s62Cadd itf0 (s62CmulD dfdh p0))) -
        s62ToC e0 * s62ToC (s62Cadd itf0 (s62CmulD dfdh p0))) := by
    dsimp [wsk_v, δe0]; ring
  rw [hid]
  have t1 := s62_norm1_sub
    (δe0 * s62ToC (s62Cadd itf0 (s62CmulD dfdh p0)) +
      e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0 -
        s62ToC (s62Cadd itf0 (s62CmulD dfdh p0))))
    (s62ToC (s62CmulD e0 (s62CmulD dfdh p0 |> s62Cadd itf0)) -
      s62ToC e0 * s62ToC (s62Cadd itf0 (s62CmulD dfdh p0)))
  have t2 := s62_norm1_add (δe0 * s62ToC (s62Cadd itf0 (s62CmulD dfdh p0)))
    (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0 -
      s62ToC (s62Cadd itf0 (s62CmulD dfdh p0))))
  have hed_f := s62_abs_ediv_sub_le (n := 93 * 2500 * s62CL1 f0) hD
  have hf_lo : (93 * 2500 : ℝ) * (s62CL1 f0 : ℝ) / 1000000000000 - 1 / 1000000 ≤
      s62Scale ((93 * 2500 * s62CL1 f0) / s62D) := by
    have hlo := (abs_le.mp hed_f).1
    dsimp [s62Scale, s62D] at hlo ⊢; push_cast at hlo ⊢; linarith only [hlo]
  have hed_30 := s62_abs_ediv_sub_le (n := 30000 * max s62D inv4) hD
  have h30_lo : (30000 : ℝ) * max 1 (s62Scale inv4) / 1000000 - 1 / 1000000 ≤
      s62Scale ((30000 * max s62D inv4) / s62D) := by
    have hlo := (abs_le.mp hed_30).1
    rw [← s62_scale_max_eq inv4]
    dsimp [s62Scale, s62D] at hlo ⊢; push_cast at hlo ⊢; linarith only [hlo]
  have hm4_1 : (1 : ℝ) ≤ max 1 (s62Scale inv4) := le_max_left _ _
  have hcl0 := s62Scale_nonneg (s62_cl1_nonneg f0)
  dsimp [s62Scale, errws] at hm_d hcm_e h_lin_err hf_lo h30_lo hm3_m4 hm4_1 hcl0 ⊢
  push_cast at hm_d hcm_e h_lin_err hf_lo h30_lo hm3_m4 hm4_1 hcl0 ⊢
  linarith only [t1, t2, hm_d, hcm_e, h_lin_err, hf_lo, h30_lo, hm3_m4, hm4_1, hcl0]

lemma s62B3Coord_wak_part {e0 dfdh p1 uc tau : S62C} (k : Fin 3)
    {sc erre0 inv3 inv4 : Int}
    (hsc0 : 0 ≤ sc) (hsc_hi : sc ≤ 1001000) (herre0 : erre0 = 600)
    (hinv3_nn : 0 ≤ inv3) (_ : 0 ≤ inv4)
    (htau_b : ‖s62ToC tau‖ ≤ 17 / 10)
    {df_hc e0_exact : ℂ}
    (hdfdh_e : ‖s62ToC dfdh - df_hc‖ ≤ (65 / 1000000 : ℝ) * max 1 (s62Scale inv4))
    (hdf_n_ub : ‖s62ToC dfdh‖ ≤ (35 / 10 : ℝ) * s62Scale inv3 + 1)
    (hp1_e : ‖s62ToC p1 - b3PolyDP (s62Omega ^ (k : ℕ) * s62ToC uc) *
      (s62Omega ^ (k : ℕ) * s62ToC tau)‖ ≤ 22 / 1000000)
    (hdp_b : ‖b3PolyDP (s62Omega ^ (k : ℕ) * s62ToC uc)‖ ≤ 125 / 100)
    (hm3_m4 : max 1 (s62Scale inv3) ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv4))
    (he0_n : ‖e0_exact‖ = 65)
    (he0_err : s62Norm1 (e0_exact - s62ToC e0) ≤ s62Scale erre0) :
    let scP1 : S62C := ((sc * p1.1) / s62D, (sc * p1.2) / s62D)
    let wak_v := s62CmulD e0 (s62CmulD dfdh scP1)
    let errwa := (erre0 * s62CL1 (s62CmulD dfdh scP1)) / s62D +
      (50000 * max s62D inv4) / s62D + 500
    let dp_v0_tau := b3PolyDP (s62Omega ^ (k : ℕ) * s62ToC uc) * (s62Omega ^ (k : ℕ) * s62ToC tau)
    s62Norm1 (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau)) - s62ToC wak_v) ≤
      s62Scale errwa := by
  intro scP1 wak_v errwa dp_v0_tau
  have hD : (0 : Int) < s62D := by decide
  let δe0 := e0_exact - s62ToC e0
  have hsc_nn : 0 ≤ s62Scale sc := s62Scale_nonneg hsc0
  have hsc_ub : s62Scale sc ≤ 1001 / 1000 := by
    have : (sc : ℝ) ≤ 1001000 := by exact_mod_cast hsc_hi
    dsimp [s62Scale]; linarith only [this]
  have hscP1_e : ‖s62ToC scP1 - (s62Scale sc : ℂ) * dp_v0_tau‖ ≤ 24 / 1000000 := by
    have ha1 := s62_abs_ediv_sub_le (n := sc * p1.1) hD
    have ha2 := s62_abs_ediv_sub_le (n := sc * p1.2) hD
    have hr : ‖s62ToC scP1 - (s62Scale sc : ℂ) * s62ToC p1‖ ≤ 3 / 2000000 := by
      have hre' : |(s62ToC scP1 - (s62Scale sc : ℂ) * s62ToC p1).re| ≤ 1 / 1000000 := by
        have heq : (s62ToC scP1 - (s62Scale sc : ℂ) * s62ToC p1).re =
            ((((sc * p1.1) / s62D : Int) : ℝ) - ((sc * p1.1 : Int) : ℝ) / (s62D : ℝ)) /
              1000000 := by
          dsimp [scP1, s62ToC, s62Scale, s62D]; simp; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
        exact div_le_div_of_nonneg_right ha1 (by norm_num)
      have him' : |(s62ToC scP1 - (s62Scale sc : ℂ) * s62ToC p1).im| ≤ 1 / 1000000 := by
        have heq : (s62ToC scP1 - (s62Scale sc : ℂ) * s62ToC p1).im =
            ((((sc * p1.2) / s62D : Int) : ℝ) - ((sc * p1.2 : Int) : ℝ) / (s62D : ℝ)) /
              1000000 := by
          dsimp [scP1, s62ToC, s62Scale, s62D]; simp; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
        exact div_le_div_of_nonneg_right ha2 (by norm_num)
      exact (s62_norm_of_re_im_le (by norm_num) hre' him').trans (by norm_num)
    have hid : s62ToC scP1 - (s62Scale sc : ℂ) * dp_v0_tau =
        (s62ToC scP1 - (s62Scale sc : ℂ) * s62ToC p1) +
          (s62Scale sc : ℂ) * (s62ToC p1 - dp_v0_tau) := by ring
    rw [hid]
    have ht := norm_add_le (s62ToC scP1 - (s62Scale sc : ℂ) * s62ToC p1)
      ((s62Scale sc : ℂ) * (s62ToC p1 - dp_v0_tau))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_nn] at ht
    have hm := mul_le_mul hsc_ub hp1_e (norm_nonneg _) (by norm_num)
    linarith only [ht, hr, hm]
  have hdp_tau_b : ‖(s62Scale sc : ℂ) * dp_v0_tau‖ ≤ 213 / 100 := by
    dsimp [dp_v0_tau]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hsc_nn, norm_pow, s62Omega_norm_one, one_pow, one_mul]
    have hm1 := mul_le_mul hdp_b htau_b (norm_nonneg _) (by norm_num)
    have hm2 := mul_le_mul hsc_ub hm1 (by positivity) (by norm_num)
    linarith only [hm2]
  have h_dfdh_sc : s62Norm1 (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau) -
      s62ToC (s62CmulD dfdh scP1)) ≤ (360 / 1000000 : ℝ) * max 1 (s62Scale inv4) := by
    have hcm := s62_norm1_cmulD_sub dfdh scP1
    have hid : df_hc * ((s62Scale sc : ℂ) * dp_v0_tau) - s62ToC (s62CmulD dfdh scP1) =
        (df_hc - s62ToC dfdh) * ((s62Scale sc : ℂ) * dp_v0_tau) +
          s62ToC dfdh * ((s62Scale sc : ℂ) * dp_v0_tau - s62ToC scP1) -
          (s62ToC (s62CmulD dfdh scP1) - s62ToC dfdh * s62ToC scP1) := by ring
    have hn1 : s62Norm1 ((df_hc - s62ToC dfdh) * ((s62Scale sc : ℂ) * dp_v0_tau)) ≤
        (71 / 50 : ℝ) * ((65 / 1000000 : ℝ) * max 1 (s62Scale inv4)) * (213 / 100) := by
      refine (s62_norm1_le _).trans ?_
      rw [norm_mul, norm_sub_rev]
      have hm := mul_le_mul hdfdh_e hdp_tau_b (norm_nonneg _) (by positivity)
      nlinarith only [hm]
    have hn2 : s62Norm1 (s62ToC dfdh * ((s62Scale sc : ℂ) * dp_v0_tau - s62ToC scP1)) ≤
        (71 / 50 : ℝ) * ((35 / 10 : ℝ) * s62Scale inv3 + 1) * (24 / 1000000) := by
      refine (s62_norm1_le _).trans ?_
      rw [norm_mul, norm_sub_rev]
      have hdf_nn : 0 ≤ (35 / 10 : ℝ) * s62Scale inv3 + 1 := by
        have := s62Scale_nonneg hinv3_nn; positivity
      have hm := mul_le_mul hdf_n_ub hscP1_e (norm_nonneg _) hdf_nn
      nlinarith only [hm]
    rw [hid]
    have t1 := s62_norm1_sub
      ((df_hc - s62ToC dfdh) * ((s62Scale sc : ℂ) * dp_v0_tau) +
        s62ToC dfdh * ((s62Scale sc : ℂ) * dp_v0_tau - s62ToC scP1))
      (s62ToC (s62CmulD dfdh scP1) - s62ToC dfdh * s62ToC scP1)
    have t2 := s62_norm1_add ((df_hc - s62ToC dfdh) * ((s62Scale sc : ℂ) * dp_v0_tau))
      (s62ToC dfdh * ((s62Scale sc : ℂ) * dp_v0_tau - s62ToC scP1))
    have hm4_1 : (1 : ℝ) ≤ max 1 (s62Scale inv4) := le_max_left _ _
    have h3_4 : s62Scale inv3 ≤ (101 / 100 : ℝ) * max 1 (s62Scale inv4) :=
      (le_max_right (1 : ℝ) (s62Scale inv3)).trans hm3_m4
    have hinv3_0 := s62Scale_nonneg hinv3_nn
    dsimp [s62Scale] at hcm; push_cast at hcm
    linarith only [t1, t2, hn1, hn2, hcm, hm4_1, h3_4, hinv3_0]
  have hcm_e := s62_norm1_cmulD_sub e0 (s62CmulD dfdh scP1)
  have hm_d : s62Norm1 (δe0 * s62ToC (s62CmulD dfdh scP1)) ≤
      s62Scale ((erre0 * s62CL1 (s62CmulD dfdh scP1)) / s62D + 1) := by
    refine (s62_norm1_mul δe0 (s62ToC (s62CmulD dfdh scP1))).trans ?_
    rw [s62_norm1_toC]
    exact (mul_le_mul he0_err le_rfl (s62Scale_nonneg (s62_cl1_nonneg _))
      (s62Scale_nonneg (by omega))).trans (s62_scale_mul_div_le erre0 _)
  have h_e_d : s62Norm1 (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau) -
      s62ToC (s62CmulD dfdh scP1))) ≤
      (923 / 10 : ℝ) * ((360 / 1000000 : ℝ) * max 1 (s62Scale inv4)) := by
    have hm := s62_norm1_mul e0_exact (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau) -
      s62ToC (s62CmulD dfdh scP1))
    have he0_1 : s62Norm1 e0_exact ≤ 923 / 10 := by
      have := s62_norm1_le e0_exact; rw [he0_n] at this; linarith only [this]
    exact hm.trans (mul_le_mul he0_1 h_dfdh_sc (s62_norm1_nonneg _) (by norm_num))
  have hid : e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau)) - s62ToC wak_v =
      δe0 * s62ToC (s62CmulD dfdh scP1) +
      e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau) - s62ToC (s62CmulD dfdh scP1)) -
      (s62ToC (s62CmulD e0 (s62CmulD dfdh scP1)) -
        s62ToC e0 * s62ToC (s62CmulD dfdh scP1)) := by
    dsimp [wak_v, δe0]; ring
  rw [hid]
  have t1 := s62_norm1_sub
    (δe0 * s62ToC (s62CmulD dfdh scP1) +
      e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau) - s62ToC (s62CmulD dfdh scP1)))
    (s62ToC (s62CmulD e0 (s62CmulD dfdh scP1)) - s62ToC e0 * s62ToC (s62CmulD dfdh scP1))
  have t2 := s62_norm1_add (δe0 * s62ToC (s62CmulD dfdh scP1))
    (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau) - s62ToC (s62CmulD dfdh scP1)))
  have hed_50 := s62_abs_ediv_sub_le (n := 50000 * max s62D inv4) hD
  have h50_lo : (50000 : ℝ) * max 1 (s62Scale inv4) / 1000000 - 1 / 1000000 ≤
      s62Scale ((50000 * max s62D inv4) / s62D) := by
    have hlo := (abs_le.mp hed_50).1
    rw [← s62_scale_max_eq inv4]
    dsimp [s62Scale, s62D] at hlo ⊢; push_cast at hlo ⊢; linarith only [hlo]
  have hm4_1 : (1 : ℝ) ≤ max 1 (s62Scale inv4) := le_max_left _ _
  have h_sum_b : s62Scale ((erre0 * s62CL1 (s62CmulD dfdh scP1)) / s62D + 1) +
      (923 / 10 : ℝ) * ((360 / 1000000 : ℝ) * max 1 (s62Scale inv4)) +
      2 / 1000000 ≤ s62Scale errwa := by
    dsimp [s62Scale, s62D, errwa] at h50_lo hm4_1 ⊢
    push_cast at h50_lo hm4_1 ⊢
    linarith only [h50_lo, hm4_1]
  dsimp [s62Scale] at hcm_e
  linarith only [t1, t2, hm_d, hcm_e, h_e_d, h_sum_b]

lemma s62B3Coord_rem_quad {uc tau p0 : S62C} (k : Fin 3)
    {sc rs dh ru remu denlb inv1 inv2 inv3 inv4 : Int}
    (hsc0 : 0 ≤ sc) (hsc_hi : sc ≤ 1001000) (hrs0 : 0 ≤ rs) (hrs_ub : rs ≤ 200001)
    (hdh_nn : 0 ≤ dh) (hdh_eq : dh = (75 * rs) / 100 + (120 * ru) / 100 + 30)
    (hru0 : 0 ≤ ru) (hremu0 : 0 ≤ remu)
    (hinv1_nn : 0 ≤ inv1) (hinv2_nn : 0 ≤ inv2) (hinv3_nn : 0 ≤ inv3) (hinv4_nn : 0 ≤ inv4)
    {u : ℂ} (hu_n : ‖u‖ = 1) (huc_b : ‖s62ToC uc‖ ≤ 1000001 / 1000000)
    {δa δs s : ℝ}
    (huc_err : s62Norm1 (u - s62ToC uc) ≤ s62Scale ru)
    (hrem_err : s62Norm1 (u - s62ToC uc - (δa : ℂ) * s62ToC tau) ≤ s62Scale remu)
    (hδs : |δs| ≤ s62Scale rs) (hs_eq : s = s62Scale sc + δs)
    (hs0 : 0 ≤ s) (hs_hi : s ≤ 10005 / 10000)
    {hc : ℂ} (hhc_n : ‖hc‖ ≤ 742 / 1000)
    (hh_hc : ‖(s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u) - hc‖ ≤ s62Scale dh)
    (hhk_eq : ‖hc - (s62Scale sc : ℂ) * s62ToC p0‖ ≤ 3 / 2000000)
    (hp0_e : ‖s62ToC p0 - b3PolyP (s62Omega ^ (k : ℕ) * s62ToC uc)‖ ≤ 11 / 1000000)
    (hdl_pos : 0 < s62Scale denlb)
    (hBh_lb : s62Scale denlb ≤
      ‖1 - starRingEnd ℂ b3Mu0 * ((s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u))‖)
    (hBhc_lb : s62Scale denlb ≤ ‖1 - starRingEnd ℂ b3Mu0 * hc‖)
    (hBh_ne : 1 - starRingEnd ℂ b3Mu0 * ((s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u)) ≠ 0)
    (hBhc_ne : 1 - starRingEnd ℂ b3Mu0 * hc ≠ 0)
    (hinv1_ub : 1 / s62Scale denlb ≤ s62Scale inv1)
    (hinv2_mul : s62Scale inv1 ^ 2 ≤ s62Scale inv2)
    (hinv3_mul : s62Scale inv2 * s62Scale inv1 ≤ s62Scale inv3)
    (hinv4_mul : s62Scale inv2 ^ 2 ≤ s62Scale inv4)
    (hinv2_3 : s62Scale inv2 ≤ (176 / 100 : ℝ) * s62Scale inv3)
    (_ : s62Scale inv3 ≤ 310)
    (hdp_b : ‖b3PolyDP (s62Omega ^ (k : ℕ) * s62ToC uc)‖ ≤ 125 / 100)
    (hf_hc_b : ‖b3CayleySq hc‖ ≤ (307 / 100 : ℝ) * s62Scale inv2)
    (hdf_hc_b : ‖2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * (1 + b3Mu0 * hc) /
      (1 - starRingEnd ℂ b3Mu0 * hc) ^ 3‖ ≤ (35 / 10 : ℝ) * s62Scale inv3) :
    let v0 := s62Omega ^ (k : ℕ) * s62ToC uc
    let e0_exact := (-65 : ℂ) * Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I)
    let f_hc := b3CayleySq hc
    let df_hc := 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * (1 + b3Mu0 * hc) /
      (1 - starRingEnd ℂ b3Mu0 * hc) ^ 3
    let dp_v0_tau := b3PolyDP v0 * (s62Omega ^ (k : ℕ) * s62ToC tau)
    let W_sp := (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) *
      b3CayleySq ((s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u))
    let quadh := (900 * inv4 * ((dh * dh) / s62D + 1)) / s62D
    let quads := (2000 * inv3 * ((rs * rs) / s62D + (dh * dh) / s62D + remu + 2)) / s62D
    s62Norm1 (W_sp - (e0_exact * f_hc +
      (δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0)) +
      (δa : ℂ) * (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau))))) ≤
      s62Scale (quadh + quads + 5) + (4300 / 1000000 : ℝ) * max 1 (s62Scale inv3) := by
  intro v0 e0_exact f_hc df_hc dp_v0_tau W_sp quadh quads
  have hD : (0 : Int) < s62D := by decide
  have hth := b3_thetaEq_bounds
  let v := s62Omega ^ (k : ℕ) * u
  let h := (s : ℂ) * b3PolyP v
  let B : ℂ → ℂ := fun z => 1 - starRingEnd ℂ b3Mu0 * z
  have hv_n : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul, hu_n]
  have hv0_n : ‖v0‖ ≤ 1000001 / 1000000 := by
    dsimp [v0]; rw [norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul]; exact huc_b
  have hvv0 : ‖v - v0‖ ≤ s62Scale ru := by
    have heq : v - v0 = s62Omega ^ (k : ℕ) * (u - s62ToC uc) := by dsimp [v, v0]; ring
    rw [heq, norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul]
    exact (s62_norm_le_norm1 _).trans huc_err
  have hsc_nn : 0 ≤ s62Scale sc := s62Scale_nonneg hsc0
  have hsc_ub : s62Scale sc ≤ 1001 / 1000 := by
    have : (sc : ℝ) ≤ 1001000 := by exact_mod_cast hsc_hi
    dsimp [s62Scale]; linarith only [this]
  have he0_n : ‖e0_exact‖ = 65 := by
    dsimp [e0_exact]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
  let e_ds : ℂ := Complex.exp (((δs * b3ThetaEq : ℝ) : ℂ) * Complex.I)
  let lin_e : ℂ := 1 + ((δs * b3ThetaEq : ℝ) : ℂ) * Complex.I
  let δh_lin : ℂ := (δs : ℂ) * b3PolyP v0 + (δa : ℂ) * ((s62Scale sc : ℂ) * dp_v0_tau)
  have hW_factor : W_sp = e0_exact * (e_ds * b3CayleySq h) := by
    dsimp [W_sp, e0_exact, e_ds, h, v]
    rw [hs_eq]
    have hexp : (((s62Scale sc + δs) * b3ThetaEq : ℝ) : ℂ) * Complex.I =
        ((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I +
          ((δs * b3ThetaEq : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_add]; ring
  have heds_quad : ‖e_ds - lin_e‖ ≤ (52 / 100 : ℝ) * (δs * b3ThetaEq) ^ 2 := by
    have hrs_r : s62Scale rs ≤ 200001 / 1000000 := by
      have : (rs : ℝ) ≤ 200001 := by exact_mod_cast hrs_ub
      dsimp [s62Scale]; linarith only [this]
    have hx : |δs * b3ThetaEq| ≤ 9 / 20 := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hth.1] : 0 ≤ b3ThetaEq)]
      exact (mul_le_mul (hδs.trans hrs_r) hth.2.le (by linarith only [hth.1] : 0 ≤ b3ThetaEq)
        (by norm_num)).trans (by norm_num)
    exact b3_exp_ofReal_mul_I_quad hx
  have heds_sub1 : ‖e_ds - 1‖ ≤ |δs * b3ThetaEq| := b3_exp_sub_one_le (δs * b3ThetaEq)
  have hpv_diff : ‖b3PolyP v - b3PolyP v0‖ ≤ (119 / 100 : ℝ) * s62Scale ru :=
    b3_polyP_diff_le hv_n hv0_n hvv0
  have hAh_ub : ‖1 + b3Mu0 * h‖ ≤ 1742 / 1000 := by
    have hpv_b : ‖b3PolyP v‖ ≤ 74 / 100 := b3_polyP_bound (by rw [hv_n]; norm_num)
    have hh_n : ‖h‖ ≤ 742 / 1000 := by
      dsimp [h]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
      exact (mul_le_mul hs_hi hpv_b (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have ht := norm_add_le (1 : ℂ) (b3Mu0 * h)
    rw [norm_one, norm_mul, b3_mu0_norm_sq.2, one_mul] at ht
    linarith only [ht, hh_n]
  have hcm_eq : 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) = ((2 * (3318 / 3341 : ℝ) : ℝ) : ℂ) := by
    have hconj : starRingEnd ℂ b3Mu0 =
        (((1659 : ℝ) : ℂ) + ((2900 : ℝ) : ℂ) * Complex.I) / ((3341 : ℝ) : ℂ) := by
      have hm : b3Mu0 = (((1659 : ℝ) : ℂ) - ((2900 : ℝ) : ℂ) * Complex.I) /
          ((3341 : ℝ) : ℂ) := rfl
      rw [hm, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_neg_eq_add]
    apply Complex.ext <;> (rw [hconj]; simp [b3Mu0]; norm_num)
  have hcm_b : ‖b3Mu0 + starRingEnd ℂ b3Mu0‖ ≤ 994 / 1000 := by
    have h1 : b3Mu0 + starRingEnd ℂ b3Mu0 = ((3318 / 3341 : ℝ) : ℂ) := by
      have : (2 : ℂ) * (b3Mu0 + starRingEnd ℂ b3Mu0) =
          (2 : ℂ) * ((3318 / 3341 : ℝ) : ℂ) := by
        rw [hcm_eq]; push_cast; ring
      exact mul_left_cancel₀ (by norm_num) this
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_num
  have hCh_diff : ‖b3CayleySq h - f_hc‖ ≤ (348 / 100 : ℝ) * s62Scale inv3 * s62Scale dh := by
    let Ah := 1 + b3Mu0 * h
    let Ac := 1 + b3Mu0 * hc
    let Bh := B h
    let Bc := B hc
    have hq_diff : Ah / Bh - Ac / Bc =
        (b3Mu0 + starRingEnd ℂ b3Mu0) * (h - hc) / (Bh * Bc) := by
      dsimp [Ah, Ac, Bh, Bc, B]
      rw [div_sub_div _ _ hBh_ne hBhc_ne]
      exact congrArg (· / _) (by ring)
    have hid : b3CayleySq h - f_hc =
        ((b3Mu0 + starRingEnd ℂ b3Mu0) * (h - hc) / (Bh * Bc)) * (Ah / Bh + Ac / Bc) := by
      change (Ah / Bh) ^ 2 - (Ac / Bc) ^ 2 = _
      rw [sq_sub_sq, mul_comm, hq_diff]
    rw [hid, norm_mul, norm_div, norm_mul, norm_mul]
    have hinv_bhc : 1 / (‖Bh‖ * ‖Bc‖) ≤ s62Scale inv2 := by
      have hprod := mul_le_mul hBh_lb hBhc_lb hdl_pos.le (norm_nonneg _)
      have h1 := one_div_le_one_div_of_le (by positivity) hprod
      calc 1 / (‖Bh‖ * ‖Bc‖) ≤ 1 / (s62Scale denlb * s62Scale denlb) := h1
        _ = (1 / s62Scale denlb) ^ 2 := by ring
        _ ≤ s62Scale inv1 ^ 2 := pow_le_pow_left₀ (by positivity) hinv1_ub 2
        _ ≤ s62Scale inv2 := hinv2_mul
    have hq_sum : ‖Ah / Bh + Ac / Bc‖ ≤ (3492 / 1000 : ℝ) * s62Scale inv1 := by
      have ht : ‖Ah / Bh + Ac / Bc‖ ≤ ‖Ah‖ * (1 / ‖Bh‖) + ‖Ac‖ * (1 / ‖Bc‖) :=
        (norm_add_le (Ah / Bh) (Ac / Bc)).trans_eq (by rw [norm_div, norm_div]; ring)
      have b1 : 1 / ‖Bh‖ ≤ s62Scale inv1 :=
        (one_div_le_one_div_of_le hdl_pos hBh_lb).trans hinv1_ub
      have b2 : 1 / ‖Bc‖ ≤ s62Scale inv1 :=
        (one_div_le_one_div_of_le hdl_pos hBhc_lb).trans hinv1_ub
      have hAh_ub' : ‖Ah‖ ≤ 175 / 100 := hAh_ub.trans (by norm_num)
      have m1 := mul_le_mul hAh_ub' b1 (by positivity) (by norm_num)
      have hAc_ub : ‖Ac‖ ≤ 1742 / 1000 := by
        dsimp [Ac]; have ht' := norm_add_le (1 : ℂ) (b3Mu0 * hc)
        rw [norm_one, norm_mul, b3_mu0_norm_sq.2, one_mul] at ht'
        linarith only [ht', hhc_n]
      have m2 := mul_le_mul hAc_ub b2 (by positivity) (by norm_num)
      linarith only [ht, m1, m2, s62Scale_nonneg hinv1_nn]
    have h1 : ‖b3Mu0 + starRingEnd ℂ b3Mu0‖ * ‖h - hc‖ / (‖Bh‖ * ‖Bc‖) ≤
        (994 / 1000 : ℝ) * s62Scale dh * s62Scale inv2 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (mul_le_mul hcm_b hh_hc (norm_nonneg _) (by norm_num))
        hinv_bhc (by positivity) (mul_nonneg (by norm_num) (s62Scale_nonneg hdh_nn))
    have h2 := mul_le_mul h1 hq_sum (norm_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (s62Scale_nonneg hdh_nn)) (s62Scale_nonneg hinv2_nn))
    have h3 : (994 / 1000 : ℝ) * s62Scale dh * s62Scale inv2 *
        ((3492 / 1000 : ℝ) * s62Scale inv1) =
        (994 / 1000 * (3492 / 1000) : ℝ) * (s62Scale inv2 * s62Scale inv1) * s62Scale dh := by
      ring
    rw [h3] at h2
    nlinarith only [h2, hinv3_mul, s62Scale_nonneg hdh_nn, s62Scale_nonneg hinv3_nn]
  have ht1 : s62Norm1 (e0_exact * ((e_ds - lin_e) * f_hc)) ≤
      (1151 : ℝ) * s62Scale inv3 * s62Scale rs ^ 2 := by
    refine (s62_norm1_le _).trans ?_
    rw [norm_mul, he0_n, norm_mul]
    have hrs2 : (δs * b3ThetaEq) ^ 2 ≤ (2106 / 1000 : ℝ) ^ 2 * s62Scale rs ^ 2 := by
      have hth_ub : b3ThetaEq ≤ 2106 / 1000 := by linarith only [hth.2]
      have h1 : |δs| * b3ThetaEq ≤ s62Scale rs * (2106 / 1000) :=
        mul_le_mul hδs hth_ub (by linarith only [hth.1] : 0 ≤ b3ThetaEq) (s62Scale_nonneg hrs0)
      have h2 : |δs * b3ThetaEq| ≤ s62Scale rs * (2106 / 1000) := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hth.1] : 0 ≤ b3ThetaEq)]; exact h1
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [sq_abs] at h3; nlinarith only [h3]
    have hm1 := heds_quad.trans (mul_le_mul_of_nonneg_left hrs2 (by norm_num))
    have hm2 := mul_le_mul hm1 hf_hc_b (norm_nonneg _) (by positivity)
    have hm3 : (52 / 100 : ℝ) * ((2106 / 1000) ^ 2 * s62Scale rs ^ 2) *
        ((307 / 100 : ℝ) * s62Scale inv2) ≤
        (52 / 100 * (2106 / 1000) ^ 2 * (307 / 100) * (176 / 100) : ℝ) *
          s62Scale inv3 * s62Scale rs ^ 2 := by
      have := mul_le_mul_of_nonneg_left hinv2_3 (by positivity :
        0 ≤ (52 / 100 : ℝ) * ((2106 / 1000) ^ 2 * s62Scale rs ^ 2) * (307 / 100))
      linarith only [this]
    nlinarith only [hm2, hm3, s62Scale_nonneg hinv3_nn, sq_nonneg (s62Scale rs)]
  have ht2 : s62Norm1 (e0_exact * ((e_ds - 1) * (b3CayleySq h - f_hc))) ≤
      (606 : ℝ) * s62Scale inv3 * s62Scale rs ^ 2 +
      (754 : ℝ) * s62Scale inv3 * s62Scale dh ^ 2 := by
    refine (s62_norm1_le _).trans ?_
    rw [norm_mul, he0_n, norm_mul]
    have h1 : |δs * b3ThetaEq| ≤ (2106 / 1000 : ℝ) * s62Scale rs := by
      have hth_ub : b3ThetaEq ≤ 2106 / 1000 := by linarith only [hth.2]
      rw [abs_mul, abs_of_nonneg (by linarith only [hth.1] : 0 ≤ b3ThetaEq)]
      have hm0 := mul_le_mul hδs hth_ub (by linarith only [hth.1] : 0 ≤ b3ThetaEq)
        (s62Scale_nonneg hrs0)
      linarith only [hm0]
    have hm := mul_le_mul (heds_sub1.trans h1) hCh_diff (norm_nonneg _)
      (mul_nonneg (by norm_num) (s62Scale_nonneg hrs0))
    have ham : s62Scale rs * s62Scale dh ≤
        (45 / 100 : ℝ) * s62Scale rs ^ 2 + (56 / 100 : ℝ) * s62Scale dh ^ 2 := by
      nlinarith only [sq_nonneg (s62Scale rs * (9 / 10) - s62Scale dh)]
    have hm2 := mul_le_mul_of_nonneg_left ham (s62Scale_nonneg hinv3_nn)
    nlinarith only [hm, hm2, s62Scale_nonneg hinv3_nn]
  have ht3 : s62Norm1 (e0_exact * (b3CayleySq h - f_hc - df_hc * (h - hc))) ≤
      (900 : ℝ) * s62Scale inv4 * s62Scale dh ^ 2 := by
    refine (s62_norm1_le _).trans ?_
    rw [norm_mul, he0_n]
    have hid_t : b3CayleySq h - f_hc - df_hc * (h - hc) =
        (h - hc) ^ 2 * ((b3Mu0 + starRingEnd ℂ b3Mu0) ^ 2 / (B h ^ 2 * B hc ^ 2) +
          2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * starRingEnd ℂ b3Mu0 * (1 + b3Mu0 * hc) /
            (B h * B hc ^ 3)) :=
      b3_cayleySq_taylor h hc hBh_ne hBhc_ne
    rw [hid_t, norm_mul, norm_pow]
    have hinv4_p1 : (1 / ‖B h‖) ^ 2 * (1 / ‖B hc‖) ^ 2 ≤ s62Scale inv4 := by
      have b1 : 1 / ‖B h‖ ≤ s62Scale inv1 :=
        (one_div_le_one_div_of_le hdl_pos hBh_lb).trans hinv1_ub
      have b2 : 1 / ‖B hc‖ ≤ s62Scale inv1 :=
        (one_div_le_one_div_of_le hdl_pos hBhc_lb).trans hinv1_ub
      have s1 : (1 / ‖B h‖) ^ 2 ≤ s62Scale inv2 :=
        (pow_le_pow_left₀ (by positivity) b1 2).trans hinv2_mul
      have s2 : (1 / ‖B hc‖) ^ 2 ≤ s62Scale inv2 :=
        (pow_le_pow_left₀ (by positivity) b2 2).trans hinv2_mul
      exact (mul_le_mul s1 s2 (by positivity) (s62Scale_nonneg hinv2_nn)).trans
        (by rw [← sq]; exact hinv4_mul)
    have hinv4_p2 : (1 / ‖B h‖) * (1 / ‖B hc‖) ^ 3 ≤ s62Scale inv4 := by
      have b1 : 1 / ‖B h‖ ≤ s62Scale inv1 :=
        (one_div_le_one_div_of_le hdl_pos hBh_lb).trans hinv1_ub
      have b2 : 1 / ‖B hc‖ ≤ s62Scale inv1 :=
        (one_div_le_one_div_of_le hdl_pos hBhc_lb).trans hinv1_ub
      have s1 : (1 / ‖B hc‖) ^ 2 ≤ s62Scale inv2 :=
        (pow_le_pow_left₀ (by positivity) b2 2).trans hinv2_mul
      have p12 : (1 / ‖B h‖) * (1 / ‖B hc‖) ≤ s62Scale inv2 :=
        (mul_le_mul b1 b2 (by positivity) (s62Scale_nonneg hinv1_nn)).trans
          (by rw [← sq]; exact hinv2_mul)
      calc (1 / ‖B h‖) * (1 / ‖B hc‖) ^ 3 =
            ((1 / ‖B h‖) * (1 / ‖B hc‖)) * (1 / ‖B hc‖) ^ 2 := by ring
        _ ≤ s62Scale inv2 * s62Scale inv2 :=
            mul_le_mul p12 s1 (by positivity) (s62Scale_nonneg hinv2_nn)
        _ ≤ s62Scale inv4 := by rw [← sq]; exact hinv4_mul
    have hAc_ub : ‖1 + b3Mu0 * hc‖ ≤ 1742 / 1000 := by
      have ht := norm_add_le (1 : ℂ) (b3Mu0 * hc)
      rw [norm_one, norm_mul, b3_mu0_norm_sq.2, one_mul] at ht
      linarith only [ht, hhc_n]
    have hkern : ‖(b3Mu0 + starRingEnd ℂ b3Mu0) ^ 2 / (B h ^ 2 * B hc ^ 2) +
        2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * starRingEnd ℂ b3Mu0 * (1 + b3Mu0 * hc) /
          (B h * B hc ^ 3)‖ ≤ (446 / 100 : ℝ) * s62Scale inv4 := by
      have ht := norm_add_le
        ((b3Mu0 + starRingEnd ℂ b3Mu0) ^ 2 / (B h ^ 2 * B hc ^ 2))
        (2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * starRingEnd ℂ b3Mu0 * (1 + b3Mu0 * hc) /
          (B h * B hc ^ 3))
      rw [norm_div, norm_div, norm_pow, norm_mul, norm_pow, norm_pow,
        norm_mul, norm_mul, norm_mul, norm_mul, norm_pow,
        show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_conj, b3_mu0_norm_sq.2, mul_one] at ht
      have m1 : ‖b3Mu0 + starRingEnd ℂ b3Mu0‖ ^ 2 / (‖B h‖ ^ 2 * ‖B hc‖ ^ 2) ≤
          (994 / 1000 : ℝ) ^ 2 * s62Scale inv4 := by
        rw [div_eq_mul_one_div, show 1 / (‖B h‖ ^ 2 * ‖B hc‖ ^ 2) =
          (1 / ‖B h‖) ^ 2 * (1 / ‖B hc‖) ^ 2 by ring]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcm_b 2) hinv4_p1
          (by positivity) (by positivity)
      have m2 : 2 * ‖b3Mu0 + starRingEnd ℂ b3Mu0‖ * ‖1 + b3Mu0 * hc‖ /
          (‖B h‖ * ‖B hc‖ ^ 3) ≤
          (2 * (994 / 1000) * (1742 / 1000) : ℝ) * s62Scale inv4 := by
        rw [div_eq_mul_one_div, show 1 / (‖B h‖ * ‖B hc‖ ^ 3) =
          (1 / ‖B h‖) * (1 / ‖B hc‖) ^ 3 by ring]
        exact mul_le_mul (mul_le_mul (by linarith only [hcm_b]) hAc_ub (norm_nonneg _)
          (by norm_num)) hinv4_p2 (by positivity) (by positivity)
      linarith only [ht, m1, m2, s62Scale_nonneg hinv4_nn]
    have hh2 := pow_le_pow_left₀ (norm_nonneg _) hh_hc 2
    have hprod := mul_le_mul hh2 hkern (norm_nonneg _) (by positivity)
    nlinarith only [hprod, s62Scale_nonneg hinv4_nn, sq_nonneg (s62Scale dh)]
  have ht4 : s62Norm1 (e0_exact * (df_hc * (h - hc - δh_lin))) ≤
      (97 : ℝ) * s62Scale inv3 * s62Scale rs ^ 2 +
      (395 : ℝ) * s62Scale inv3 * s62Scale dh ^ 2 +
      (408 : ℝ) * s62Scale inv3 * s62Scale remu +
      (4300 / 1000000 : ℝ) * max 1 (s62Scale inv3) := by
    refine (s62_norm1_le _).trans ?_
    rw [norm_mul, he0_n, norm_mul]
    have hRu : ‖b3PolyP v - b3PolyP v0 - b3PolyDP v0 * (v - v0)‖ ≤
        (54 / 100 : ℝ) * s62Scale ru ^ 2 := by
      rw [b3_polyP_taylor v v0, norm_mul, norm_pow]
      have hc2_b : ‖b3C2‖ ≤ 136 / 1000 := by
        have hsq : ‖b3C2‖ ^ 2 ≤ (136 / 1000 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C2]; norm_num
        nlinarith only [hsq, norm_nonneg b3C2]
      have hc3_b : ‖b3C3‖ ≤ 131 / 1000 := by
        have hsq : ‖b3C3‖ ^ 2 ≤ (131 / 1000 : ℝ) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C3]; norm_num
        nlinarith only [hsq, norm_nonneg b3C3]
      have hvv2 : ‖b3C2 + b3C3 * (v + 2 * v0)‖ ≤ 54 / 100 := by
        have ht1 := norm_add_le b3C2 (b3C3 * (v + 2 * v0))
        have ht2 : ‖v + 2 * v0‖ ≤ 3000002 / 1000000 := by
          have h := norm_add_le v (2 * v0)
          rw [hv_n, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h
          linarith only [h, hv0_n]
        rw [norm_mul] at ht1
        have m2 := mul_le_mul hc3_b ht2 (norm_nonneg _) (by positivity)
        linarith only [ht1, hc2_b, m2]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hvv0 2) hvv2
        (norm_nonneg _) (by positivity) |>.trans_eq (mul_comm _ _)
    have hrem_v : ‖b3PolyDP v0 * (v - v0 - (δa : ℂ) * (s62Omega ^ (k : ℕ) * s62ToC tau))‖ ≤
        (125 / 100 : ℝ) * s62Scale remu := by
      have heq : v - v0 - (δa : ℂ) * (s62Omega ^ (k : ℕ) * s62ToC tau) =
          s62Omega ^ (k : ℕ) * (u - s62ToC uc - (δa : ℂ) * s62ToC tau) := by
        dsimp [v, v0]; ring
      rw [norm_mul, heq, norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul]
      exact mul_le_mul hdp_b ((s62_norm_le_norm1 _).trans hrem_err)
        (norm_nonneg _) (by norm_num)
    have hP_lin : ‖b3PolyP v - (b3PolyP v0 + (δa : ℂ) * dp_v0_tau)‖ ≤
        (125 / 100 : ℝ) * s62Scale remu + (54 / 100 : ℝ) * s62Scale ru ^ 2 := by
      have hid : b3PolyP v - (b3PolyP v0 + (δa : ℂ) * dp_v0_tau) =
          (b3PolyP v - b3PolyP v0 - b3PolyDP v0 * (v - v0)) +
            b3PolyDP v0 * (v - v0 - (δa : ℂ) * (s62Omega ^ (k : ℕ) * s62ToC tau)) := by
        dsimp [dp_v0_tau]; ring
      rw [hid]
      linarith only [norm_add_le (b3PolyP v - b3PolyP v0 - b3PolyDP v0 * (v - v0))
        (b3PolyDP v0 * (v - v0 - (δa : ℂ) * (s62Omega ^ (k : ℕ) * s62ToC tau))), hRu, hrem_v]
    have hsc_e : ‖(s : ℂ) * b3PolyP v - ((s62Scale sc : ℂ) * b3PolyP v0 +
        (δs : ℂ) * b3PolyP v0 + (δa : ℂ) * ((s62Scale sc : ℂ) * dp_v0_tau))‖ ≤
        (126 / 100 : ℝ) * s62Scale remu + (55 / 100 : ℝ) * s62Scale ru ^ 2 +
          (119 / 100 : ℝ) * s62Scale rs * s62Scale ru := by
      have hid : (s : ℂ) * b3PolyP v - ((s62Scale sc : ℂ) * b3PolyP v0 +
          (δs : ℂ) * b3PolyP v0 + (δa : ℂ) * ((s62Scale sc : ℂ) * dp_v0_tau)) =
          (s62Scale sc : ℂ) * (b3PolyP v - (b3PolyP v0 + (δa : ℂ) * dp_v0_tau)) +
            (δs : ℂ) * (b3PolyP v - b3PolyP v0) := by
        rw [hs_eq]; push_cast; ring
      rw [hid]
      have t1 := norm_add_le ((s62Scale sc : ℂ) *
        (b3PolyP v - (b3PolyP v0 + (δa : ℂ) * dp_v0_tau)))
        ((δs : ℂ) * (b3PolyP v - b3PolyP v0))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_nn,
        Complex.norm_real, Real.norm_eq_abs] at t1
      have m1 := mul_le_mul hsc_ub hP_lin (norm_nonneg _) (by norm_num)
      have m2 := mul_le_mul hδs hpv_diff (norm_nonneg _) (s62Scale_nonneg hrs0)
      linarith only [t1, m1, m2, s62Scale_nonneg hremu0, sq_nonneg (s62Scale ru)]
    have hh_lin : ‖h - hc - δh_lin‖ ≤
        (126 / 100 : ℝ) * s62Scale remu + (55 / 100 : ℝ) * s62Scale ru ^ 2 +
          (119 / 100 : ℝ) * s62Scale rs * s62Scale ru + 13 / 1000000 := by
      have hid : h - hc - δh_lin =
          ((s : ℂ) * b3PolyP v - ((s62Scale sc : ℂ) * b3PolyP v0 +
            (δs : ℂ) * b3PolyP v0 + (δa : ℂ) * ((s62Scale sc : ℂ) * dp_v0_tau))) +
          ((s62Scale sc : ℂ) * (b3PolyP v0 - s62ToC p0) -
            (hc - (s62Scale sc : ℂ) * s62ToC p0)) := by
        dsimp [h, δh_lin]; ring
      rw [hid]
      have t1 := norm_add_le
        ((s : ℂ) * b3PolyP v - ((s62Scale sc : ℂ) * b3PolyP v0 +
          (δs : ℂ) * b3PolyP v0 + (δa : ℂ) * ((s62Scale sc : ℂ) * dp_v0_tau)))
        ((s62Scale sc : ℂ) * (b3PolyP v0 - s62ToC p0) -
          (hc - (s62Scale sc : ℂ) * s62ToC p0))
      have t2 := norm_sub_le ((s62Scale sc : ℂ) * (b3PolyP v0 - s62ToC p0))
        (hc - (s62Scale sc : ℂ) * s62ToC p0)
      have m3 : ‖(s62Scale sc : ℂ) * (b3PolyP v0 - s62ToC p0)‖ ≤ 111 / 10000000 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_nn, norm_sub_rev]
        exact (mul_le_mul hsc_ub hp0_e (norm_nonneg _) (by norm_num)).trans (by norm_num)
      linarith only [t1, t2, hsc_e, m3, hhk_eq]
    have hru_dh : s62Scale ru ≤ (100 / 120 : ℝ) * s62Scale dh := by
      have hrs_q : 0 ≤ (75 * rs) / 100 := Int.ediv_nonneg (by omega) (by decide)
      have hru_ed := s62_abs_ediv_sub_le (n := 120 * ru) (by decide : (0 : Int) < 100)
      have hru_lo : (120 * (ru : ℝ) / 100 - 1) / 1000000 ≤ s62Scale ((120 * ru) / 100) := by
        have h := div_le_div_of_nonneg_right (abs_le.mp hru_ed).1
          (by norm_num : (0 : ℝ) ≤ 1000000)
        dsimp [s62Scale]; push_cast at h ⊢; linarith only [h]
      have hdh_ge : s62Scale ((120 * ru) / 100) + 30 / 1000000 ≤ s62Scale dh := by
        rw [hdh_eq]; dsimp [s62Scale]; push_cast
        have : (0 : ℝ) ≤ (((75 * rs) / 100 : Int) : ℝ) := by exact_mod_cast hrs_q
        linarith only [this]
      dsimp [s62Scale] at hru_lo hdh_ge ⊢
      linarith only [hru_lo, hdh_ge]
    have hru2_dh2 : s62Scale ru ^ 2 ≤ (70 / 100 : ℝ) * s62Scale dh ^ 2 := by
      have h := pow_le_pow_left₀ (s62Scale_nonneg hru0) hru_dh 2
      nlinarith only [h, sq_nonneg (s62Scale dh)]
    have hrs_ru : s62Scale rs * s62Scale ru ≤
        (1 / 4 : ℝ) * s62Scale rs ^ 2 + s62Scale ru ^ 2 := by
      nlinarith only [sq_nonneg (s62Scale rs / 2 - s62Scale ru)]
    have hh_lin_dh : ‖h - hc - δh_lin‖ ≤ (126 / 100 : ℝ) * s62Scale remu +
        (119 / 400 : ℝ) * s62Scale rs ^ 2 + (122 / 100 : ℝ) * s62Scale dh ^ 2 +
        13 / 1000000 := by
      linarith only [hh_lin, hru2_dh2, hrs_ru, sq_nonneg (s62Scale dh)]
    have hm := mul_le_mul hdf_hc_b hh_lin_dh (norm_nonneg _)
      (mul_nonneg (by norm_num) (s62Scale_nonneg hinv3_nn))
    have hm3_3 : s62Scale inv3 ≤ max 1 (s62Scale inv3) := le_max_right _ _
    nlinarith only [hm, hm3_3, s62Scale_nonneg hinv3_nn, s62Scale_nonneg hremu0,
      sq_nonneg (s62Scale rs), sq_nonneg (s62Scale dh)]
  have hid_tot : W_sp - (e0_exact * f_hc +
      (δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0)) +
      (δa : ℂ) * (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau)))) =
      e0_exact * ((e_ds - lin_e) * f_hc) +
      e0_exact * ((e_ds - 1) * (b3CayleySq h - f_hc)) +
      e0_exact * (b3CayleySq h - f_hc - df_hc * (h - hc)) +
      e0_exact * (df_hc * (h - hc - δh_lin)) := by
    rw [hW_factor]; simp only [lin_e, δh_lin]; push_cast; ring
  rw [hid_tot]
  have s1 := s62_norm1_add
    (e0_exact * ((e_ds - lin_e) * f_hc) + e0_exact * ((e_ds - 1) * (b3CayleySq h - f_hc)) +
      e0_exact * (b3CayleySq h - f_hc - df_hc * (h - hc)))
    (e0_exact * (df_hc * (h - hc - δh_lin)))
  have s2 := s62_norm1_add
    (e0_exact * ((e_ds - lin_e) * f_hc) + e0_exact * ((e_ds - 1) * (b3CayleySq h - f_hc)))
    (e0_exact * (b3CayleySq h - f_hc - df_hc * (h - hc)))
  have s3 := s62_norm1_add
    (e0_exact * ((e_ds - lin_e) * f_hc))
    (e0_exact * ((e_ds - 1) * (b3CayleySq h - f_hc)))
  have hqh_lo : (900 : ℝ) * s62Scale inv4 * s62Scale dh ^ 2 ≤ s62Scale quadh + 1 / 1000000 := by
    have hd1 := s62_abs_ediv_sub_le (n := dh * dh) hD
    have hd2 := s62_abs_ediv_sub_le (n := 900 * inv4 * ((dh * dh) / s62D + 1)) hD
    have hlo1 := (abs_le.mp hd1).1
    have hlo2 := (abs_le.mp hd2).1
    have h1 : s62Scale dh ^ 2 ≤ s62Scale ((dh * dh) / s62D + 1) := by
      dsimp [s62Scale, s62D] at hlo1 ⊢; push_cast at hlo1 ⊢; nlinarith only [hlo1]
    have h2 : (900 : ℝ) * s62Scale inv4 * s62Scale ((dh * dh) / s62D + 1) ≤
        s62Scale quadh + 1 / 1000000 := by
      dsimp [quadh, s62Scale, s62D] at hlo2 ⊢; push_cast at hlo2 ⊢; linarith only [hlo2]
    have h3 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 900) (s62Scale_nonneg hinv4_nn))
    exact h3.trans h2
  have hqs_lo : (2000 : ℝ) * s62Scale inv3 * (s62Scale rs ^ 2 + s62Scale dh ^ 2 +
      s62Scale remu) ≤ s62Scale quads + 1 / 1000000 := by
    have hrs1 := s62_abs_ediv_sub_le (n := rs * rs) hD
    have hdh1 := s62_abs_ediv_sub_le (n := dh * dh) hD
    have hdq := s62_abs_ediv_sub_le (n := 2000 * inv3 * ((rs * rs) / s62D +
      (dh * dh) / s62D + remu + 2)) hD
    have hs1 : s62Scale rs ^ 2 ≤ (((rs * rs) / s62D + 1 : Int) : ℝ) / 1000000 := by
      have h := (abs_le.mp hrs1).1
      dsimp [s62Scale, s62D] at h ⊢; push_cast at h ⊢; nlinarith only [h]
    have hs2 : s62Scale dh ^ 2 ≤ (((dh * dh) / s62D + 1 : Int) : ℝ) / 1000000 := by
      have h := (abs_le.mp hdh1).1
      dsimp [s62Scale, s62D] at h ⊢; push_cast at h ⊢; nlinarith only [h]
    have hsum : s62Scale rs ^ 2 + s62Scale dh ^ 2 + s62Scale remu ≤
        (((rs * rs) / s62D + (dh * dh) / s62D + remu + 2 : Int) : ℝ) / 1000000 := by
      dsimp [s62Scale] at hs1 hs2 ⊢; push_cast at hs1 hs2 ⊢; linarith only [hs1, hs2]
    have hm := mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) (s62Scale_nonneg hinv3_nn))
    have hlo := div_le_div_of_nonneg_right (abs_le.mp hdq).1 (by norm_num : (0 : ℝ) ≤ 1000000)
    have heq : (2000 : ℝ) * ((inv3 : ℝ) / 1000000) *
        ((((rs * rs) / 1000000 + (dh * dh) / 1000000 + remu + 2 : Int) : ℝ) / 1000000) =
        (((2000 * inv3 * ((rs * rs) / 1000000 + (dh * dh) / 1000000 + remu + 2) : Int) : ℝ) /
          1000000) / 1000000 := by
      push_cast; ring
    dsimp [quads, s62Scale, s62D] at hm hlo ⊢; push_cast at hm hlo ⊢
    linarith only [hm, hlo, heq]
  have hq_sum : s62Scale quadh + 1 / 1000000 + (s62Scale quads + 1 / 1000000) ≤
      s62Scale (quadh + quads + 5) := by
    dsimp [s62Scale]; push_cast; linarith
  nlinarith only [s1, s2, s3, ht1, ht2, ht3, ht4, hqh_lo, hqs_lo, hq_sum,
    s62Scale_nonneg hinv3_nn, sq_nonneg (s62Scale rs), sq_nonneg (s62Scale dh),
    s62Scale_nonneg hremu0]


end

end QFT
