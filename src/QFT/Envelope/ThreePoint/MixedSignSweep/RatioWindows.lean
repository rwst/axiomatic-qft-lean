import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars
import QFT.Envelope.ThreePoint.MixedSignSweep.SetupAndCutArg

open scoped Topology BigOperators
open Filter
namespace QFT
noncomputable section

lemma ppmAng1_im_mem_Ioo {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    (ppmAng1 p u).im ∈ Set.Ioo (ppmALo1 p) (ppmAHi1 p) := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hok := ppmFLo1_w_sm_ok hp
  have him := arcLogSafe_im_mem_Ioo_closedBall (a := 0) (b := ppmFLo1 p)
    hK hp.hw_pos (by linarith [hok.1]) (by linarith [hok.2]) hρ0 hp.hρ_hi
    (ppmRot_mem_closedBall (p := p) hu)
  rw [ppmAng1_eq hp u]
  have hre : (Complex.I * (ppmAHi1 p : ℂ) -
      ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
        (u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).im =
      ppmAHi1 p - ppmC p * (arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
        (u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).im := by
    simp [Complex.sub_im, Complex.mul_im]
  rw [hre]
  have hC := ppmC_pos hp
  have hCpi : ppmC p * Real.pi = ppmAHi1 p - ppmALo1 p := by
    rw [← (ppmAHi_sub_ppmALo_eq p).1]
    dsimp [ppmC]; field_simp [Real.pi_ne_zero]
  exact ⟨by nlinarith [him.2], by nlinarith [him.1]⟩

lemma ppmAng_re_abs_le {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    |(ppmAng0 p u).re| ≤ ppmC p * ppmBRe p ∧
    |(ppmAng1 p u).re| ≤ ppmC p * ppmBRe p ∧
    |(ppmHv p u).re| ≤ 2 * ppmCH p * ppmBRe p := by
  have h0 : |(arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u).re| ≤ ppmBRe p :=
    arcLogSafe_re_abs_le hp.hK_ge hp.hw_pos hp.hw_half hp.hρ_lo hp.hρ_hi hp.hK_log hu
  have h1 : |(arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
      (u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).re| ≤ ppmBRe p :=
    arcLogSafe_re_abs_le hp.hK_ge hp.hw_pos hp.hw_half hp.hρ_lo hp.hρ_hi hp.hK_log
      (ppmRot_mem_closedBall hu)
  have h2a : |(arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u).re| ≤ ppmBRe p :=
    arcLogSafe_re_abs_le hp.hK_ge hp.hw_pos hp.hw_half hp.hρ_lo hp.hρ_hi hp.hK_log hu
  have h2b : |(arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2)
      p.ρ p.w_sm p.K u).re| ≤ ppmBRe p :=
    arcLogSafe_re_abs_le hp.hK_ge hp.hw_pos hp.hw_half hp.hρ_lo hp.hρ_hi hp.hK_log hu
  have hC := (ppmC_pos hp).le
  have hCH : 0 ≤ ppmCH p := by dsimp [ppmCH]; linarith [hp.he₀_pos, hp.he₁_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [ppmAng0_eq hp u]
    have hre : (Complex.I * (ppmALo0 p : ℂ) +
        ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u).re =
        ppmC p * (arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u).re := by
      simp [Complex.add_re, Complex.mul_re]
    rw [hre, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left h0 hC
  · rw [ppmAng1_eq hp u]
    have hre : (Complex.I * (ppmAHi1 p : ℂ) -
        ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
          (u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).re =
        -(ppmC p * (arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
          (u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).re) := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [hre, abs_neg, abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left h1 hC
  · dsimp [ppmHv]
    have hre : (((ppmCH p : ℝ) : ℂ) *
        (arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u +
          arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2) p.ρ p.w_sm p.K u -
          Complex.I * Real.pi * ((4 * p.ov : ℝ) : ℂ))).re =
        ppmCH p * ((arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u).re +
          (arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2)
            p.ρ p.w_sm p.K u).re) := by
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re]
    rw [hre, abs_mul, abs_of_nonneg hCH]
    have habs : |(arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u).re +
        (arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2)
          p.ρ p.w_sm p.K u).re| ≤ 2 * ppmBRe p := by
      calc |(arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u).re +
            (arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2)
              p.ρ p.w_sm p.K u).re|
          ≤ |(arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u).re| +
              |(arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2)
                p.ρ p.w_sm p.K u).re| := abs_add_le _ _
        _ ≤ ppmBRe p + ppmBRe p := add_le_add h2a h2b
        _ = 2 * ppmBRe p := by ring
    have hmul := mul_le_mul_of_nonneg_left habs hCH
    linarith

lemma mem_sphere_zero_one_iff_exp {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      u = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  rw [Metric.mem_sphere, dist_zero_right] at hu
  let φ : ℝ := Complex.arg u
  have hφ_lo : -Real.pi < φ := Complex.neg_pi_lt_arg u
  have hφ_hi : φ ≤ Real.pi := Complex.arg_le_pi u
  have hu_eq : u = Complex.exp ((φ : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at this
    exact this.symm
  by_cases h0 : 0 ≤ φ
  · refine ⟨φ / (2 * Real.pi), ⟨div_nonneg h0 (by positivity), ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith [Real.pi_pos]
    · have h2 : 2 * Real.pi * (φ / (2 * Real.pi)) = φ := by
        field_simp [Real.pi_ne_zero]
      rw [h2, hu_eq]
  · push Not at h0
    refine ⟨(φ + 2 * Real.pi) / (2 * Real.pi),
        ⟨div_nonneg (by linarith) (by positivity), ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]; linarith
    · have h2 : 2 * Real.pi * ((φ + 2 * Real.pi) / (2 * Real.pi)) = φ + 2 * Real.pi := by
        field_simp [Real.pi_ne_zero]
      rw [h2]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hu_eq]

private lemma cexp_two_pi_sub_one {t : ℝ} :
    Complex.exp (((2 * Real.pi * (t - 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  have h : ((2 * Real.pi * (t - 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

private lemma cexp_two_pi_add_one {t : ℝ} :
    Complex.exp (((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  have h : ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma cexp_two_pi_rot {t ov : ℝ} :
    Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((2 * Real.pi * ov : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((2 * Real.pi * (t - ov) : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ppmFHi0_gt_four_ov {p : PPMDiscParams} (hp : PPMValid p) :
    4 * p.ov < ppmFHi0 p := by
  have h1 : 2 * p.ov < ppmFLo1 p := lt_of_lt_of_le hp.hov_gap (min_le_left _ _)
  have heq := ppmFHi0_sub_ppmFLo1 hp
  linarith

private lemma ppmHv_im_eq (p : PPMDiscParams) (u : ℂ) :
    (ppmHv p u).im = ppmCH p *
      ((arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u).im +
        (arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2) p.ρ p.w_sm p.K u).im -
        4 * p.ov * Real.pi) := by
  dsimp [ppmHv]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.sub_im, Complex.add_im]
  have hpi : ((Complex.I * ↑Real.pi).re * 0 + (Complex.I.re * 0 + Complex.I.im * Real.pi) *
      (4 * p.ov)) = 4 * p.ov * Real.pi := by simp; ring
  rw [hpi]

private lemma ppmHv_im_ge_closedBall {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    -4 * p.ov * Real.pi * ppmCH p < (ppmHv p u).im := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hw2 : p.w_sm < 2 * p.ov := by linarith [hp.hw_le, hp.hov_pos]
  have hab1 : 2 * p.ov + p.w_sm < 1 := by linarith [hp.hov_lt, hp.hw_le, hp.hov_pos]
  have h1 := arcLogSafe_im_mem_Ioo_closedBall (a := -p.ov / 2) (b := 3 * p.ov / 2)
    hK hp.hw_pos (by linarith) (by linarith) hρ0 hp.hρ_hi hu
  have h2 := arcLogSafe_im_mem_Ioo_closedBall
    (a := ppmFHi0 p - 3 * p.ov / 2) (b := ppmFHi0 p + p.ov / 2)
    hK hp.hw_pos (by linarith) (by linarith) hρ0 hp.hρ_hi hu
  have hCH : 0 < ppmCH p := by dsimp [ppmCH]; linarith [hp.he₀_pos, hp.he₁_pos]
  rw [ppmHv_im_eq]
  nlinarith [h1.1, h2.1]

private lemma ppmHv_arc1_im_le {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (ht_lo : 7 * p.ov / 4 ≤ t) (ht_hi : t ≤ 1 - 3 * p.ov / 4) :
    (arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K
      (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im ≤ ppmErr p := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hγ : 0 < p.ov / 10 := by linarith [hp.hov_pos]
  exact arcLogSafe_im_le_outside hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_pos]) hρ0 hp.hρ_hi
    hγ (by linarith [hp.hw_le]) (by linarith [hp.hw_le])

private lemma ppmHv_arc2_im_le {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (hcases : (0 ≤ t ∧ t ≤ ppmFHi0 p - 7 * p.ov / 4) ∨
      (ppmFHi0 p + 3 * p.ov / 4 ≤ t ∧ t < 1)) :
    (arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2) p.ρ p.w_sm p.K
      (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im ≤ ppmErr p := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hγ : 0 < p.ov / 10 := by linarith [hp.hov_pos]
  have h4 := ppmFHi0_gt_four_ov hp
  have hgap : 2 * p.ov < 1 - ppmFHi0 p := lt_of_lt_of_le hp.hov_gap (min_le_right _ _)
  rcases hcases with ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩
  · rw [← cexp_two_pi_add_one (t := t)]
    exact arcLogSafe_im_le_outside (t := t + 1) hK hp.hw_pos
      (by linarith [hp.hw_le, hp.hov_pos]) hρ0 hp.hρ_hi
      hγ (by linarith [hp.hw_le]) (by linarith [hp.hw_le])
  · exact arcLogSafe_im_le_outside (t := t) hK hp.hw_pos
      (by linarith [hp.hw_le, hp.hov_pos]) hρ0 hp.hρ_hi
      hγ (by linarith [hp.hw_le]) (by linarith [hp.hw_le])

private lemma ppmHv_arc1_im_ge {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (hcases : (0 ≤ t ∧ t ≤ 6 * p.ov / 5) ∨ (1 - p.ov / 5 ≤ t ∧ t < 1)) :
    Real.pi - ppmErr p ≤
      (arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hγ : 0 < p.ov / 10 := by linarith [hp.hov_pos]
  rcases hcases with ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩
  · exact arcLogSafe_im_ge_inside hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_lt]) hρ0 hp.hρ_hi
      hγ (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hw_le, hp.hov_pos])
  · rw [← cexp_two_pi_sub_one (t := t)]
    exact arcLogSafe_im_ge_inside hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_lt]) hρ0 hp.hρ_hi
      hγ (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hw_le, hp.hov_pos])

private lemma ppmHv_arc2_im_ge {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (ht_lo : ppmFHi0 p - 6 * p.ov / 5 ≤ t) (ht_hi : t ≤ ppmFHi0 p + p.ov / 5) :
    Real.pi - ppmErr p ≤
      (arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2) p.ρ p.w_sm p.K
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hγ : 0 < p.ov / 10 := by linarith [hp.hov_pos]
  exact arcLogSafe_im_ge_inside hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_lt]) hρ0 hp.hρ_hi
    hγ (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hw_le, hp.hov_pos])

private lemma ppmAng0_im_ge_plateau {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (ht_lo : p.ov / 5 ≤ t) (ht_hi : t ≤ ppmFHi0 p - p.ov / 5) :
    ppmAHi0 p - ppmC p * ppmErr p ≤
      (ppmAng0 p (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hγ : 0 < p.ov / 10 := by linarith [hp.hov_pos]
  have hok := ppmFHi0_w_sm_ok hp
  have hge := arcLogSafe_im_ge_inside (a := 0) (b := ppmFHi0 p) (t := t)
    hK hp.hw_pos (by linarith [hok.2]) hρ0 hp.hρ_hi hγ
    (by linarith [hp.hw_le]) (by linarith [hp.hw_le])
  rw [ppmAng0_eq hp]
  have him : (Complex.I * (ppmALo0 p : ℂ) +
      ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im =
      ppmALo0 p + ppmC p * (arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im := by
    simp [Complex.add_im, Complex.mul_im]
  rw [him]
  have hCpi : ppmALo0 p + ppmC p * Real.pi = ppmAHi0 p := by
    dsimp [ppmC]; field_simp [Real.pi_ne_zero]; ring
  dsimp only [ppmErr] at *
  nlinarith [(ppmC_pos hp).le]

private lemma ppmAng0_im_le_plateau {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (ht_lo : ppmFHi0 p + p.ov / 5 ≤ t) (ht_hi : t ≤ 1 - p.ov / 5) :
    (ppmAng0 p (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im ≤
      ppmALo0 p + ppmC p * ppmErr p := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hγ : 0 < p.ov / 10 := by linarith [hp.hov_pos]
  have hok := ppmFHi0_w_sm_ok hp
  have hle := arcLogSafe_im_le_outside (a := 0) (b := ppmFHi0 p) (t := t)
    hK hp.hw_pos (by linarith [hok.1]) hρ0 hp.hρ_hi hγ
    (by linarith [hp.hw_le]) (by linarith [hp.hw_le])
  rw [ppmAng0_eq hp]
  have him : (Complex.I * (ppmALo0 p : ℂ) +
      ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im =
      ppmALo0 p + ppmC p * (arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im := by
    simp [Complex.add_im, Complex.mul_im]
  rw [him]
  dsimp only [ppmErr] at *
  nlinarith [(ppmC_pos hp).le]

private lemma ppmAng1_im_ge_plateau {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (hcases : (0 ≤ t ∧ t ≤ 4 * p.ov / 5) ∨
      (ppmFHi0 p - 4 * p.ov / 5 ≤ t ∧ t < 1)) :
    ppmAHi1 p - ppmC p * ppmErr p ≤
      (ppmAng1 p (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hγ : 0 < p.ov / 10 := by linarith [hp.hov_pos]
  have hok := ppmFLo1_w_sm_ok hp
  have heq := ppmFHi0_sub_ppmFLo1 hp
  have hgap : 2 * p.ov < 1 - ppmFHi0 p := lt_of_lt_of_le hp.hov_gap (min_le_right _ _)
  have hle : (arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
      (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).im ≤ ppmErr p := by
    rw [cexp_two_pi_rot]
    rcases hcases with ⟨ht0, ht1⟩ | ⟨ht0, ht1⟩
    · rw [← cexp_two_pi_add_one (t := t - p.ov)]
      rw [show t - p.ov + 1 = t + 1 - p.ov from by ring]
      exact arcLogSafe_im_le_outside (a := 0) (b := ppmFLo1 p)
        hK hp.hw_pos (by linarith [hok.1]) hρ0 hp.hρ_hi hγ
        (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hw_le])
    · exact arcLogSafe_im_le_outside (a := 0) (b := ppmFLo1 p)
        hK hp.hw_pos (by linarith [hok.1]) hρ0 hp.hρ_hi hγ
        (by linarith [hp.hw_le]) (by linarith [hp.hw_le, hp.hov_pos])
  rw [ppmAng1_eq hp]
  have him : (Complex.I * (ppmAHi1 p : ℂ) -
      ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).im =
      ppmAHi1 p - ppmC p * (arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).im := by
    simp [Complex.sub_im, Complex.mul_im]
  rw [him]
  nlinarith [(ppmC_pos hp).le]

private lemma ppmAng1_im_le_plateau {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (ht_lo : 6 * p.ov / 5 ≤ t) (ht_hi : t ≤ ppmFHi0 p - 6 * p.ov / 5) :
    (ppmAng1 p (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im ≤
      ppmALo1 p + ppmC p * ppmErr p := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hγ : 0 < p.ov / 10 := by linarith [hp.hov_pos]
  have hok := ppmFLo1_w_sm_ok hp
  have heq := ppmFHi0_sub_ppmFLo1 hp
  have hge : Real.pi - ppmErr p ≤ (arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
      (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).im := by
    rw [cexp_two_pi_rot]
    exact arcLogSafe_im_ge_inside (a := 0) (b := ppmFLo1 p)
      hK hp.hw_pos (by linarith [hok.2]) hρ0 hp.hρ_hi hγ
      (by linarith [hp.hw_le]) (by linarith [hp.hw_le])
  rw [ppmAng1_eq hp]
  have him : (Complex.I * (ppmAHi1 p : ℂ) -
      ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).im =
      ppmAHi1 p - ppmC p * (arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
        (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))).im := by
    simp [Complex.sub_im, Complex.mul_im]
  rw [him]
  have hCpi : ppmAHi1 p - ppmC p * Real.pi = ppmALo1 p := by
    have hsub := (ppmAHi_sub_ppmALo_eq p).1
    dsimp [ppmC]; rw [hsub]; field_simp [Real.pi_ne_zero]; ring
  nlinarith [(ppmC_pos hp).le]

private lemma ppmHv_im_le_window {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (hcases : ((0 ≤ t ∧ t ≤ 7 * p.ov / 4) ∨ (1 - 3 * p.ov / 4 ≤ t ∧ t < 1)) ∨
      (ppmFHi0 p - 7 * p.ov / 4 ≤ t ∧ t ≤ ppmFHi0 p + 3 * p.ov / 4)) :
    (ppmHv p (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im ≤
      ppmCH p * (Real.pi + ppmErr p - 4 * p.ov * Real.pi) := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hγ : 0 < p.ov / 10 := by linarith [hp.hov_pos]
  have h4 := ppmFHi0_gt_four_ov hp
  have hgap : 2 * p.ov < 1 - ppmFHi0 p := lt_of_lt_of_le hp.hov_gap (min_le_right _ _)
  let u := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hu : u ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
  have hCH : 0 ≤ ppmCH p := by dsimp [ppmCH]; linarith [hp.he₀_pos, hp.he₁_pos]
  rw [ppmHv_im_eq]
  refine mul_le_mul_of_nonneg_left ?_ hCH
  rcases hcases with (⟨ht0, ht1⟩ | ⟨ht0, ht1⟩) | ⟨ht0, ht1⟩
  · have ha1 := arcLogSafe_im_mem_Ioo_closedBall (a := -p.ov / 2) (b := 3 * p.ov / 2)
      hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hov_lt, hp.hw_le])
      hρ0 hp.hρ_hi hu
    have ha2 := ppmHv_arc2_im_le hp (Or.inl ⟨ht0, by linarith [h4]⟩)
    linarith [ha1.2]
  · have ha1 := arcLogSafe_im_mem_Ioo_closedBall (a := -p.ov / 2) (b := 3 * p.ov / 2)
      hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hov_lt, hp.hw_le])
      hρ0 hp.hρ_hi hu
    have ha2 := ppmHv_arc2_im_le hp (Or.inr ⟨by linarith, ht1⟩)
    linarith [ha1.2]
  · have ha2 := arcLogSafe_im_mem_Ioo_closedBall
      (a := ppmFHi0 p - 3 * p.ov / 2) (b := ppmFHi0 p + p.ov / 2)
      hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hov_lt, hp.hw_le])
      hρ0 hp.hρ_hi hu
    have ha1 := ppmHv_arc1_im_le hp (t := t) (by linarith) (by linarith)
    linarith [ha2.2]

private lemma ppmAng2_im_bounds_sphere {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    Real.pi + (p.a₀ + p.a₁ - Real.pi) / 4 ≤ (ppmAng2 p u).im ∧
    (ppmAng2 p u).im ≤ 2 * Real.pi -
      min ((p.e₀ + p.e₁) * Real.pi / 80) ((2 * Real.pi - (p.a₀ + p.a₁)) / 4) := by
  obtain ⟨t, ht, rfl⟩ := mem_sphere_zero_one_iff_exp hu
  let u := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
  have h0_cb := ppmAng0_im_mem_Ioo hp hu_cb
  have h1_cb := ppmAng1_im_mem_Ioo hp hu_cb
  have hhv_cb := ppmHv_im_ge_closedBall hp hu_cb
  have hov1_pos : 0 < 1 - 2 * p.ov := by linarith [hp.hov_lt]
  have hASum_ge : p.a₀ + p.a₁ - 4 * p.ov * Real.pi ≤ ppmASum p := ppmASum_ge hp
  have hCH_pos : 0 < ppmCH p := by dsimp [ppmCH]; linarith [hp.he₀_pos, hp.he₁_pos]
  have hCH_lt : 4 * p.ov * Real.pi * ppmCH p ≤
      (p.a₀ + p.a₁ - Real.pi) / 8 := by
    have hch1 : ppmCH p ≤ 1 / 4 := by
      dsimp [ppmCH]; linarith [hp.he_sum_small]
    have h4ov_nn : 0 ≤ 4 * p.ov * Real.pi := by nlinarith [hp.hov_pos, Real.pi_pos]
    have h1 : 4 * p.ov * Real.pi * ppmCH p ≤ 4 * p.ov * Real.pi * (1 / 4) :=
      mul_le_mul_of_nonneg_left hch1 h4ov_nn
    linarith [hp.hov_sum]
  have hASum_le : ppmASum p ≤ 2 * Real.pi - (2 * Real.pi - (p.a₀ + p.a₁)) / 2 := by
    have he2 : (p.e₀ + p.e₁) * Real.pi < 2 * Real.pi - (p.a₀ + p.a₁) := by
      linarith [hp.he₀_lt, hp.he₁_lt]
    have h4ov : 2 * p.ov ≤ 1 / 10 := by linarith [hp.hov_lt]
    have h2e : 2 * p.ov * ((p.e₀ + p.e₁) * Real.pi) ≤ (2 * Real.pi - (p.a₀ + p.a₁)) / 10 := by
      have hsub : 0 ≤ 2 * Real.pi - (p.a₀ + p.a₁) := by linarith [hp.ha₀_lt, hp.ha₁_lt]
      have hmul := mul_le_mul_of_nonneg_left he2.le (by linarith [hp.hov_pos] : 0 ≤ 2 * p.ov)
      have h10 : 2 * p.ov * (2 * Real.pi - (p.a₀ + p.a₁)) ≤
          (1 / 10 : ℝ) * (2 * Real.pi - (p.a₀ + p.a₁)) :=
        mul_le_mul_of_nonneg_right h4ov hsub
      linarith
    have hdiff : 2 * Real.pi - ppmASum p =
        (2 * Real.pi - (p.a₀ + p.a₁) - 2 * p.ov * ((p.e₀ + p.e₁) * Real.pi)) / (1 - 2 * p.ov) := by
      dsimp [ppmASum, ppmAHi0, ppmAHi1]
      field_simp [hov1_pos.ne']
      ring
    have hge_half : (2 * Real.pi - (p.a₀ + p.a₁)) / 2 ≤ 2 * Real.pi - ppmASum p := by
      rw [hdiff, le_div_iff₀ hov1_pos]
      have hsub : 0 < 2 * Real.pi - (p.a₀ + p.a₁) := by linarith [hp.ha₀_lt, hp.ha₁_lt]
      nlinarith [hp.hov_pos, hp.hov_lt]
    linarith
  have herr_m := hp.herr_small
  have herr_1 : (2 * ppmC p + 2 * ppmCH p) * ppmErr p < (p.a₀ + p.a₁ - Real.pi) / 8 :=
    lt_of_lt_of_le herr_m (min_le_left _ _)
  have herr_2 : (2 * ppmC p + 2 * ppmCH p) * ppmErr p < (p.e₀ + p.e₁) * Real.pi / 80 :=
    lt_of_lt_of_le herr_m (min_le_right _ _)
  have hC_nn : 0 ≤ ppmC p := (ppmC_pos hp).le
  have herr_nn : 0 ≤ ppmErr p := by
    dsimp [ppmErr]
    have hsin : 0 < Real.sin (Real.pi * (p.ov / 10)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hp.hov_pos])
        (by nlinarith [Real.pi_pos, hp.hov_lt])
    have h1ρ : 0 < 1 - p.ρ := by linarith [hp.hρ_hi]
    have h2ρ : 0 < 1 + p.ρ := by linarith [hp.hρ_lo]
    positivity
  have hCerr : ppmC p * ppmErr p ≤ (2 * ppmC p + 2 * ppmCH p) * ppmErr p := by
    nlinarith [hC_nn, hCH_pos, herr_nn]
  have hCHerr : 2 * ppmCH p * ppmErr p ≤ (2 * ppmC p + 2 * ppmCH p) * ppmErr p := by
    nlinarith [hC_nn, hCH_pos, herr_nn]
  have him2_eq : (ppmAng2 p u).im = (ppmAng0 p u).im + (ppmAng1 p u).im + (ppmHv p u).im := by
    dsimp [ppmAng2]
  have hlo : Real.pi + (p.a₀ + p.a₁ - Real.pi) / 4 ≤ (ppmAng2 p u).im := by
    have hge_one : ppmASum p - ppmC p * ppmErr p ≤
        (ppmAng0 p u).im + (ppmAng1 p u).im := by
      by_cases h1 : t ≤ p.ov / 5
      · have := ppmAng1_im_ge_plateau hp (Or.inl ⟨ht.1, by linarith [hp.hov_pos]⟩)
        dsimp [ppmALo0] at h0_cb
        linarith [h0_cb.1]
      · push Not at h1
        by_cases h2 : t ≤ ppmFHi0 p - p.ov / 5
        · have := ppmAng0_im_ge_plateau hp h1.le h2
          dsimp [ppmALo1] at h1_cb
          linarith [h1_cb.1]
        · push Not at h2
          have := ppmAng1_im_ge_plateau hp (Or.inr ⟨by linarith [hp.hov_pos], ht.2⟩)
          dsimp [ppmALo0] at h0_cb
          linarith [h0_cb.1]
    rw [him2_eq]
    linarith [hASum_ge, hp.hov_sum, hCH_lt, hhv_cb, hCerr]
  have hhi : (ppmAng2 p u).im ≤
      2 * Real.pi - min ((p.e₀ + p.e₁) * Real.pi / 80) ((2 * Real.pi - (p.a₀ + p.a₁)) / 4) := by
    have hwin_bound : (ppmHv p u).im ≤
        ppmCH p * (Real.pi + ppmErr p - 4 * p.ov * Real.pi) →
        (ppmAng2 p u).im ≤ 2 * Real.pi - (p.e₀ + p.e₁) * Real.pi / 80 := by
      intro hhv_le
      rw [him2_eq]
      have h01_le : (ppmAng0 p u).im + (ppmAng1 p u).im ≤
          (2 - (p.e₀ + p.e₁)) * Real.pi := by
        have h0' : (ppmAng0 p u).im ≤ ppmAHi0 p := h0_cb.2.le
        have h1' : (ppmAng1 p u).im ≤ ppmAHi1 p := h1_cb.2.le
        dsimp [ppmAHi0, ppmAHi1] at h0' h1'
        linarith
      have hch_bound : ppmCH p * (Real.pi + ppmErr p - 4 * p.ov * Real.pi) ≤
          (39 / 40 : ℝ) * (p.e₀ + p.e₁) * Real.pi + ppmCH p * ppmErr p := by
        dsimp [ppmCH]
        have h4ov : 0 ≤ 4 * p.ov * Real.pi := by nlinarith [hp.hov_pos, Real.pi_pos]
        nlinarith [hp.he₀_pos, hp.he₁_pos]
      have hsmall_err : ppmCH p * ppmErr p ≤ (2 * ppmC p + 2 * ppmCH p) * ppmErr p := by
        nlinarith [hC_nn, hCH_pos, herr_nn]
      linarith
    have hgap : 2 * p.ov < 1 - ppmFHi0 p := lt_of_lt_of_le hp.hov_gap (min_le_right _ _)
    have h4ov_nn : 0 ≤ 4 * p.ov * Real.pi := by nlinarith [hp.hov_pos, Real.pi_pos]
    by_cases h1 : t ≤ 7 * p.ov / 4
    · have hhv_le := ppmHv_im_le_window hp (Or.inl (Or.inl ⟨ht.1, h1⟩))
      exact le_trans (hwin_bound hhv_le) (sub_le_sub_left (min_le_left _ _) _)
    · push Not at h1
      by_cases h2 : t ≤ ppmFHi0 p - 7 * p.ov / 4
      · have h0_le := h0_cb.2
        have h1_le := ppmAng1_im_le_plateau hp (t := t)
          (by linarith [hp.hov_pos]) (by linarith [hp.hov_pos])
        have ha1 := ppmHv_arc1_im_le hp (t := t) h1.le (by linarith [hgap, hp.hov_pos])
        have ha2_err := ppmHv_arc2_im_le hp (Or.inl ⟨ht.1, h2⟩)
        have hhv_le : (ppmHv p u).im ≤ 2 * ppmCH p * ppmErr p := by
          rw [ppmHv_im_eq]
          have hm := mul_le_mul_of_nonneg_left
            (by linarith [ha1, ha2_err, h4ov_nn] :
              (arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u).im +
                (arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2)
                  p.ρ p.w_sm p.K u).im - 4 * p.ov * Real.pi ≤ 2 * ppmErr p)
            hCH_pos.le
          linarith
        have hle_sum : (ppmAng2 p u).im ≤
            2 * Real.pi - (2 * Real.pi - (p.a₀ + p.a₁)) / 4 := by
          rw [him2_eq]
          dsimp [ppmALo1] at h1_le
          linarith [hASum_le, hp.herr_sum]
        exact le_trans hle_sum (sub_le_sub_left (min_le_right _ _) _)
      · push Not at h2
        by_cases h3 : t ≤ ppmFHi0 p + 3 * p.ov / 4
        · have hhv_le := ppmHv_im_le_window hp (Or.inr ⟨h2.le, h3⟩)
          exact le_trans (hwin_bound hhv_le) (sub_le_sub_left (min_le_left _ _) _)
        · push Not at h3
          by_cases h4 : t ≤ 1 - 3 * p.ov / 4
          · have h1_le := h1_cb.2
            have h0_le := ppmAng0_im_le_plateau hp (t := t)
              (by linarith [hp.hov_pos]) (by linarith [hp.hov_pos])
            have ha1 := ppmHv_arc1_im_le hp (t := t)
              (by linarith [ppmFHi0_gt_four_ov hp, hp.hov_pos]) h4
            have ha2 := ppmHv_arc2_im_le hp (t := t) (Or.inr ⟨h3.le, ht.2⟩)
            have hhv_le : (ppmHv p u).im ≤ 2 * ppmCH p * ppmErr p := by
              rw [ppmHv_im_eq]
              have hm := mul_le_mul_of_nonneg_left
                (by linarith [ha1, ha2, h4ov_nn] :
                  (arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u).im +
                    (arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2)
                      p.ρ p.w_sm p.K u).im - 4 * p.ov * Real.pi ≤ 2 * ppmErr p)
                hCH_pos.le
              linarith
            have hle_sum : (ppmAng2 p u).im ≤
                2 * Real.pi - (2 * Real.pi - (p.a₀ + p.a₁)) / 4 := by
              rw [him2_eq]
              dsimp [ppmALo0] at h0_le
              linarith [hASum_le, hp.herr_sum]
            exact le_trans hle_sum (sub_le_sub_left (min_le_right _ _) _)
          · push Not at h4
            have hhv_le := ppmHv_im_le_window hp (Or.inl (Or.inr ⟨h4.le, ht.2⟩))
            exact le_trans (hwin_bound hhv_le) (sub_le_sub_left (min_le_left _ _) _)
  exact ⟨hlo, hhi⟩

lemma ppmAng2_im_mem_Ioo_closedBall {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    Real.pi + (p.a₀ + p.a₁ - Real.pi) / 4 ≤ (ppmAng2 p u).im ∧
    (ppmAng2 p u).im ≤ 2 * Real.pi -
      min ((p.e₀ + p.e₁) * Real.pi / 80) ((2 * Real.pi - (p.a₀ + p.a₁)) / 4) := by
  have hρ : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hρinv : 1 < p.ρ⁻¹ := (one_lt_inv₀ hρ).mpr hp.hρ_hi
  have hc_ang : ContDiffOn ℂ 1 (ppmAng2 p) (Metric.ball 0 p.ρ⁻¹) := by
    have hrot : ContDiffOn ℂ 1
        (fun z : ℂ => z * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))
        (Metric.ball 0 p.ρ⁻¹) := contDiffOn_id.mul contDiffOn_const
    have hmaps : Set.MapsTo
        (fun z : ℂ => z * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))
        (Metric.ball 0 p.ρ⁻¹) (Metric.ball 0 p.ρ⁻¹) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, show -(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I) =
          ((-(2 * Real.pi * p.ov) : ℝ) : ℂ) * Complex.I from by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hz
    have hcU0 : ContDiffOn ℂ 1 (ppmU0 p) (Metric.ball 0 p.ρ⁻¹) :=
      (contDiffOn_const.mul (contDiffOn_arcLogSafe 0 (ppmFHi0 p) hρ p.w_sm p.K)).sub
        (contDiffOn_const.mul (contDiffOn_arcLogSafe (ppmFHi0 p) 1 hρ p.w_sm p.K))
    have hcU1 : ContDiffOn ℂ 1 (ppmU1 p) (Metric.ball 0 p.ρ⁻¹) :=
      (contDiffOn_const.mul
        ((contDiffOn_arcLogSafe 0 (ppmFLo1 p) hρ p.w_sm p.K).comp hrot hmaps)).sub
        (contDiffOn_const.mul
          ((contDiffOn_arcLogSafe (ppmFLo1 p) 1 hρ p.w_sm p.K).comp hrot hmaps))
    have hcHv : ContDiffOn ℂ 1 (ppmHv p) (Metric.ball 0 p.ρ⁻¹) :=
      contDiffOn_const.mul
        (((contDiffOn_arcLogSafe (-p.ov / 2) (3 * p.ov / 2) hρ p.w_sm p.K).add
          (contDiffOn_arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2)
            hρ p.w_sm p.K)).sub contDiffOn_const)
    exact ((contDiffOn_const.add (contDiffOn_const.mul hcU0)).add
      (contDiffOn_const.sub (contDiffOn_const.mul hcU1))).add hcHv
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) p.ρ⁻¹ :=
    Metric.closedBall_subset_ball hρinv
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall (0 : ℂ) 1 :=
    closure_ball (0 : ℂ) one_ne_zero
  have hfr : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere (0 : ℂ) 1 :=
    frontier_ball (0 : ℂ) one_ne_zero
  have hbd : Bornology.IsBounded (Metric.ball (0 : ℂ) 1) := Metric.isBounded_ball
  let lo : ℝ := Real.pi + (p.a₀ + p.a₁ - Real.pi) / 4
  let hi : ℝ := 2 * Real.pi - min ((p.e₀ + p.e₁) * Real.pi / 80) ((2 * Real.pi - (p.a₀ + p.a₁)) / 4)
  let f1 : ℂ → ℂ := fun z => Complex.exp (Complex.I * ppmAng2 p z)
  let f2 : ℂ → ℂ := fun z => Complex.exp (-Complex.I * ppmAng2 p z)
  have hf1_diff : DiffContOnCl ℂ f1 (Metric.ball (0 : ℂ) 1) := by
    have hc : ContDiffOn ℂ 1 f1 (Metric.ball 0 p.ρ⁻¹) := (contDiffOn_const.mul hc_ang).cexp
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (hc.differentiableOn one_ne_zero z (hsub (hcl ▸ subset_closure hz))).mono
        (Metric.ball_subset_ball hρinv.le)
    · rw [hcl]
      exact hc.continuousOn.mono hsub
  have hf2_diff : DiffContOnCl ℂ f2 (Metric.ball (0 : ℂ) 1) := by
    have hc : ContDiffOn ℂ 1 f2 (Metric.ball 0 p.ρ⁻¹) := (contDiffOn_const.mul hc_ang).cexp
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (hc.differentiableOn one_ne_zero z (hsub (hcl ▸ subset_closure hz))).mono
        (Metric.ball_subset_ball hρinv.le)
    · rw [hcl]
      exact hc.continuousOn.mono hsub
  have hnorm1 : ∀ z : ℂ, ‖f1 z‖ = Real.exp (-(ppmAng2 p z).im) := fun z => by
    dsimp [f1]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hnorm2 : ∀ z : ℂ, ‖f2 z‖ = Real.exp ((ppmAng2 p z).im) := fun z => by
    dsimp [f2]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hle1 : ‖f1 u‖ ≤ Real.exp (-lo) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hbd hf1_diff (fun z hz => ?_)
      (by rwa [hcl])
    rw [hfr] at hz
    rw [hnorm1 z, Real.exp_le_exp]
    dsimp only [lo]
    linarith [(ppmAng2_im_bounds_sphere hp hz).1]
  have hle2 : ‖f2 u‖ ≤ Real.exp hi := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hbd hf2_diff (fun z hz => ?_)
      (by rwa [hcl])
    rw [hfr] at hz
    rw [hnorm2 z, Real.exp_le_exp]
    dsimp only [hi]
    linarith [(ppmAng2_im_bounds_sphere hp hz).2]
  rw [hnorm1 u, Real.exp_le_exp] at hle1
  rw [hnorm2 u, Real.exp_le_exp] at hle2
  dsimp only [lo, hi] at hle1 hle2
  exact ⟨by linarith, by linarith⟩

lemma ppmDisc_mem_invariantCutDomain3_closedBall {p : PPMDiscParams} (hp : PPMValid p)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    (ppmDisc p u 0).im < 0 ∧ (ppmDisc p u 1).im < 0 ∧ 0 < (ppmDisc p u 2).im ∧
      ppmDisc p u ∈ invariantCutDomain3 := by
  have h0_im := ppmAng0_im_mem_Ioo hp hu
  have h1_im := ppmAng1_im_mem_Ioo hp hu
  have h2_im := ppmAng2_im_mem_Ioo_closedBall hp hu
  have h0_rng : (ppmAng0 p u).im ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_trans (ppmALo0_pos hp) h0_im.1, lt_trans h0_im.2 (ppmAHi0_lt_pi hp)⟩
  have h1_rng : (ppmAng1 p u).im ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_trans (ppmALo1_pos hp) h1_im.1, lt_trans h1_im.2 (ppmAHi1_lt_pi hp)⟩
  have h2_rng : (ppmAng2 p u).im ∈ Set.Ioo Real.pi (2 * Real.pi) := by
    have hmin_pos : 0 < min ((p.e₀ + p.e₁) * Real.pi / 80) ((2 * Real.pi - (p.a₀ + p.a₁)) / 4) := by
      refine lt_min (by positivity [hp.he₀_pos, hp.he₁_pos, Real.pi_pos]) ?_
      linarith [hp.ha₀_lt, hp.ha₁_lt]
    exact ⟨by linarith [hp.ha_sum, h2_im.1], by linarith [h2_im.2]⟩
  have him0 : (ppmDisc p u 0).im < 0 := by
    have him0_eq : (ppmDisc p u 0).im =
        -(p.r₀ * Real.exp (ppmAng0 p u).re * Real.sin (ppmAng0 p u).im) := by
      dsimp [ppmDisc]; simp [Complex.mul_im, Complex.exp_im]; ring
    rw [him0_eq]
    have hsin : 0 < Real.sin (ppmAng0 p u).im := Real.sin_pos_of_pos_of_lt_pi h0_rng.1 h0_rng.2
    have hexp : 0 < Real.exp (ppmAng0 p u).re := Real.exp_pos _
    exact neg_lt_zero.mpr (mul_pos (mul_pos hp.hr₀_pos hexp) hsin)
  have him1 : (ppmDisc p u 1).im < 0 := by
    have him1_eq : (ppmDisc p u 1).im =
        -(p.r₁ * Real.exp (ppmAng1 p u).re * Real.sin (ppmAng1 p u).im) := by
      dsimp [ppmDisc]; simp [Complex.mul_im, Complex.exp_im]; ring
    rw [him1_eq]
    have hsin : 0 < Real.sin (ppmAng1 p u).im := Real.sin_pos_of_pos_of_lt_pi h1_rng.1 h1_rng.2
    have hexp : 0 < Real.exp (ppmAng1 p u).re := Real.exp_pos _
    exact neg_lt_zero.mpr (mul_pos (mul_pos hp.hr₁_pos hexp) hsin)
  have him2 : 0 < (ppmDisc p u 2).im := by
    have him2_eq : (ppmDisc p u 2).im =
        -(p.r₂ * Real.exp (ppmAng2 p u).re * Real.sin (ppmAng2 p u).im) := by
      dsimp [ppmDisc]; simp [Complex.mul_im, Complex.exp_im]; ring
    rw [him2_eq]
    have hsin_neg : Real.sin (ppmAng2 p u).im < 0 := by
      rw [← Real.sin_sub_two_pi (ppmAng2 p u).im]
      have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi - (ppmAng2 p u).im)
        (by linarith [h2_rng.2]) (by linarith [h2_rng.1])
      rw [show (ppmAng2 p u).im - 2 * Real.pi = -(2 * Real.pi - (ppmAng2 p u).im) from by ring,
        Real.sin_neg]
      linarith
    have hexp : 0 < Real.exp (ppmAng2 p u).re := Real.exp_pos _
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hp.hr₂_pos hexp) hsin_neg)
  refine ⟨him0, him1, him2, fun k ⟨him, _⟩ => ?_⟩
  fin_cases k
  · exact him0.ne him
  · exact him1.ne him
  · exact him2.ne' him

lemma abs_sin_sub_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  simpa [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_sin.dist_le_mul x y

private lemma abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  simpa [Real.dist_eq, NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul x y

lemma cexp_neg_ofReal_mul_I (x : ℝ) :
    Complex.exp (-((x : ℂ) * Complex.I)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  rw [show -((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I from by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma quadCritVal_exact_poly {A B C : ℂ} {r₂ : ℝ} {U V : ℂ}
    (hU : (r₂ : ℂ) * U = -B * star A) (hV : (r₂ : ℂ) * V = -B * star C)
    (hr₂ : r₂ ≠ 0) (hA : A ≠ 0) :
    Complex.normSq A ^ 3 * quadCritVal A B C =
      r₂ * (r₂ * Complex.normSq A * U.im * V.im -
        ((A - C) * star A).re * U.im * (C * star A).im -
        U.re * (C * star A).im ^ 2) := by
  let N : ℝ := Complex.normSq A
  let Z : ℂ := C * star A
  have hN_pos : 0 < N := Complex.normSq_pos.mpr hA
  have hAA : A * star A = (N : ℂ) := by
    change A * (starRingEnd ℂ) A = (Complex.normSq A : ℂ)
    exact Complex.mul_conj A
  have hp_eq : (A + B - C) / A = ((A + B - C) * star A) / (N : ℂ) := by
    calc (A + B - C) / A = ((A + B - C) * star A) / (A * star A) :=
          (mul_div_mul_right _ _ (star_ne_zero.mpr hA)).symm
      _ = ((A + B - C) * star A) / (N : ℂ) := by rw [hAA]
  have hq_eq : B / A = -((r₂ : ℂ) * U) / (N : ℂ) := by
    calc B / A = (B * star A) / (A * star A) :=
          (mul_div_mul_right _ _ (star_ne_zero.mpr hA)).symm
      _ = -((r₂ : ℂ) * U) / (N : ℂ) := by
          rw [hAA, show B * star A = -(-B * star A) from by ring, hU]
  have hAC : (A - C) * star A = (N : ℂ) - Z := by
    rw [← hAA]; dsimp [Z]; ring
  have hD_eq : ((A - C) * star A).re = N - Z.re := by
    rw [hAC, Complex.sub_re, Complex.ofReal_re]
  have hnum_p : (A + B - C) * star A = (N : ℂ) - Z - (r₂ : ℂ) * U := by
    calc (A + B - C) * star A = (A - C) * star A + B * star A := by ring
      _ = (N : ℂ) - Z - (-B * star A) := by rw [hAC]; ring
      _ = (N : ℂ) - Z - (r₂ : ℂ) * U := by rw [hU]
  have hp_re : ((A + B - C) / A).re = (N - Z.re - r₂ * U.re) / N := by
    rw [hp_eq, hnum_p]
    simp [Complex.div_ofReal_re]
  have hp_im : ((A + B - C) / A).im = (-r₂ * U.im - Z.im) / N := by
    rw [hp_eq, hnum_p]
    simp [Complex.div_ofReal_im]
    ring
  have hq_re : (B / A).re = -r₂ * U.re / N := by
    rw [hq_eq]; simp [Complex.div_ofReal_re]
  have hq_im : (B / A).im = -r₂ * U.im / N := by
    rw [hq_eq]; simp [Complex.div_ofReal_im]
  have hUZ : (U * star Z).im = N * V.im := by
    have hZ_star : star Z = A * star C := by dsimp [Z]; simp [mul_comm]
    have hmul : (r₂ : ℂ) * (U * star Z) = (r₂ : ℂ) * ((N : ℂ) * V) := by
      calc (r₂ : ℂ) * (U * star Z) = ((r₂ : ℂ) * U) * star Z := by ring
        _ = (-B * star A) * (A * star C) := by rw [hU, hZ_star]
        _ = (A * star A) * (-B * star C) := by ring
        _ = (N : ℂ) * ((r₂ : ℂ) * V) := by rw [hAA, hV]
        _ = (r₂ : ℂ) * ((N : ℂ) * V) := by ring
    have hrc : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂
    have heq := mul_left_cancel₀ hrc hmul
    simpa [Complex.mul_im] using congrArg Complex.im heq
  have hUZ_im : U.im * Z.re - U.re * Z.im = N * V.im := by
    have h1 : (U * star Z).im = U.re * (-Z.im) + U.im * Z.re := by simp [Complex.mul_im]
    linarith
  dsimp [quadCritVal]
  change N ^ 3 * _ = r₂ * (r₂ * N * U.im * V.im - ((A - C) * star A).re * U.im * Z.im -
    U.re * Z.im ^ 2)
  rw [hp_re, hp_im, hq_re, hq_im, hD_eq]
  have hN_ne : N ≠ 0 := hN_pos.ne'
  field_simp [hN_ne]
  rw [show N * r₂ * V.im = r₂ * (N * V.im) from by ring, ← hUZ_im]
  ring

private lemma quadCrit_div_im_eq {A B C : ℂ} {r₂ : ℝ} {U : ℂ}
    (hU : (r₂ : ℂ) * U = -B * star A) (hA : A ≠ 0) :
    ((A + B - C) / A).im = (-(C * star A).im - r₂ * U.im) / Complex.normSq A := by
  let N : ℝ := Complex.normSq A
  have hAA : A * star A = (N : ℂ) := by
    change A * (starRingEnd ℂ) A = (Complex.normSq A : ℂ)
    exact Complex.mul_conj A
  have hp_eq : (A + B - C) / A = ((A + B - C) * star A) / (N : ℂ) := by
    calc (A + B - C) / A = ((A + B - C) * star A) / (A * star A) :=
          (mul_div_mul_right _ _ (star_ne_zero.mpr hA)).symm
      _ = ((A + B - C) * star A) / (N : ℂ) := by rw [hAA]
  have hnum_p : (A + B - C) * star A = (N : ℂ) - C * star A - (r₂ : ℂ) * U := by
    calc (A + B - C) * star A = A * star A - C * star A - (-B * star A) := by ring
      _ = (N : ℂ) - C * star A - (r₂ : ℂ) * U := by rw [hAA, hU]
  rw [hp_eq, hnum_p]
  simp only [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, zero_mul, add_zero]
  ring

lemma ppmDisc_entry_forms {p : PPMDiscParams} (u : ℂ) :
    let r₀' := p.r₀ * Real.exp (ppmAng0 p u).re
    let r₁' := p.r₁ * Real.exp (ppmAng1 p u).re
    let r₂' := p.r₂ * Real.exp (ppmAng2 p u).re
    let d₀ := Real.pi - (ppmAng0 p u).im
    let d₁ := Real.pi - (ppmAng1 p u).im
    let d₂ := 2 * Real.pi - (ppmAng2 p u).im
    ppmDisc p u 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) ∧
    ppmDisc p u 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) ∧
    ppmDisc p u 2 = -(r₂' : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) ∧
    d₂ = d₀ + d₁ - (ppmHv p u).im := by
  have him2 : (ppmAng2 p u).im = (ppmAng0 p u).im + (ppmAng1 p u).im + (ppmHv p u).im := by
    dsimp [ppmAng2]
  have hexp0 : Complex.exp (ppmAng0 p u) =
      -((Real.exp (ppmAng0 p u).re : ℝ) : ℂ) *
        Complex.exp (-(((Real.pi - (ppmAng0 p u).im : ℝ) : ℂ) * Complex.I)) := by
    nth_rw 1 [show ppmAng0 p u = ((ppmAng0 p u).re : ℂ) +
        (Real.pi : ℂ) * Complex.I +
          (-(((Real.pi - (ppmAng0 p u).im : ℝ) : ℂ) * Complex.I)) from by
      apply Complex.ext <;> simp]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    ring
  have hexp1 : Complex.exp (ppmAng1 p u) =
      -((Real.exp (ppmAng1 p u).re : ℝ) : ℂ) *
        Complex.exp (-(((Real.pi - (ppmAng1 p u).im : ℝ) : ℂ) * Complex.I)) := by
    nth_rw 1 [show ppmAng1 p u = ((ppmAng1 p u).re : ℂ) +
        (Real.pi : ℂ) * Complex.I +
          (-(((Real.pi - (ppmAng1 p u).im : ℝ) : ℂ) * Complex.I)) from by
      apply Complex.ext <;> simp]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
    ring
  have hexp2 : Complex.exp (ppmAng2 p u) =
      ((Real.exp (ppmAng2 p u).re : ℝ) : ℂ) *
        Complex.exp (-(((2 * Real.pi - (ppmAng2 p u).im : ℝ) : ℂ) * Complex.I)) := by
    nth_rw 1 [show ppmAng2 p u = ((ppmAng2 p u).re : ℂ) +
        (2 * Real.pi : ℂ) * Complex.I +
          (-(((2 * Real.pi - (ppmAng2 p u).im : ℝ) : ℂ) * Complex.I)) from by
      apply Complex.ext <;> simp]
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I, ← Complex.ofReal_exp]
    ring
  refine ⟨?_, ?_, ?_, by linarith⟩
  · dsimp [ppmDisc]; rw [hexp0]; push_cast; ring
  · dsimp [ppmDisc]; rw [hexp1]; push_cast; ring
  · dsimp [ppmDisc]; rw [hexp2]; push_cast; ring

private lemma cexp_conj_neg_ofReal_mul_I (R r x : ℝ) :
    star ((R : ℂ) + (r : ℂ) * Complex.exp (-((x : ℂ) * Complex.I))) =
      (R : ℂ) + (r : ℂ) * Complex.exp ((x : ℂ) * Complex.I) := by
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp

private lemma quadCrit_021_algebra_U_V (R r₀ r₁ r₂ d₀ d₁ hv : ℝ) :
    let d₂ : ℝ := d₀ + d₁ - hv
    let A : ℂ := (R : ℂ) + (r₀ : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))
    let B : ℂ := -(r₂ : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I))
    let C : ℂ := (R : ℂ) + (r₁ : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))
    let U : ℂ := (R : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) +
      (r₀ : ℂ) * Complex.exp (-(((d₁ - hv : ℝ) : ℂ) * Complex.I))
    let V : ℂ := (R : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) +
      (r₁ : ℂ) * Complex.exp (-(((d₀ - hv : ℝ) : ℂ) * Complex.I))
    (r₂ : ℂ) * U = -B * star A ∧ (r₂ : ℂ) * V = -B * star C ∧
    U.re = R * Real.cos d₂ + r₀ * Real.cos (d₁ - hv) ∧
    U.im = -R * Real.sin d₂ - r₀ * Real.sin (d₁ - hv) ∧
    V.im = -R * Real.sin d₂ - r₁ * Real.sin (d₀ - hv) ∧
    (C * star A).im = R * r₀ * Real.sin d₀ - R * r₁ * Real.sin d₁ - r₀ * r₁ * Real.sin (d₁ - d₀) ∧
    ((A - C) * star A).re =
      R * (r₀ * Real.cos d₀ - r₁ * Real.cos d₁) + r₀ ^ 2 - r₀ * r₁ * Real.cos (d₁ - d₀) ∧
    Complex.normSq A = R ^ 2 + 2 * R * r₀ * Real.cos d₀ + r₀ ^ 2 := by
  intro d₂ A B C U V
  have hstarA : star A = (R : ℂ) + (r₀ : ℂ) * Complex.exp ((d₀ : ℂ) * Complex.I) :=
    cexp_conj_neg_ofReal_mul_I R r₀ d₀
  have hstarC : star C = (R : ℂ) + (r₁ : ℂ) * Complex.exp ((d₁ : ℂ) * Complex.I) :=
    cexp_conj_neg_ofReal_mul_I R r₁ d₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstarA]; dsimp [B, U, d₂]
    have hex : Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((d₀ : ℂ) * Complex.I) =
        Complex.exp (-(((d₁ - hv : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (r₂ : ℂ) * ((R : ℂ) * Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I)) +
          (r₀ : ℂ) * Complex.exp (-(((d₁ - hv : ℝ) : ℂ) * Complex.I)))
        = (r₂ : ℂ) * (R : ℂ) * Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I)) +
          (r₂ : ℂ) * (r₀ : ℂ) * (Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((d₀ : ℂ) * Complex.I)) := by rw [hex]; ring
      _ = -(-(r₂ : ℂ) * Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I))) *
          ((R : ℂ) + (r₀ : ℂ) * Complex.exp ((d₀ : ℂ) * Complex.I)) := by ring
  · rw [hstarC]; dsimp [B, V, d₂]
    have hex : Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I)) *
        Complex.exp ((d₁ : ℂ) * Complex.I) =
        Complex.exp (-(((d₀ - hv : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (r₂ : ℂ) * ((R : ℂ) * Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I)) +
          (r₁ : ℂ) * Complex.exp (-(((d₀ - hv : ℝ) : ℂ) * Complex.I)))
        = (r₂ : ℂ) * (R : ℂ) * Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I)) +
          (r₂ : ℂ) * (r₁ : ℂ) * (Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I)) *
            Complex.exp ((d₁ : ℂ) * Complex.I)) := by rw [hex]; ring
      _ = -(-(r₂ : ℂ) * Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I))) *
          ((R : ℂ) + (r₁ : ℂ) * Complex.exp ((d₁ : ℂ) * Complex.I)) := by ring
  · dsimp [U]; rw [cexp_neg_ofReal_mul_I, cexp_neg_ofReal_mul_I]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · dsimp [U]; rw [cexp_neg_ofReal_mul_I, cexp_neg_ofReal_mul_I]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · dsimp [V]; rw [cexp_neg_ofReal_mul_I, cexp_neg_ofReal_mul_I]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [hstarA]; dsimp [C]
    rw [cexp_neg_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_add, add_zero, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub]
    rw [Real.sin_sub]
    ring
  · rw [hstarA]; dsimp [A, C]
    rw [cexp_neg_ofReal_mul_I, cexp_neg_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add, add_zero, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub]
    have hsc := Real.cos_sq_add_sin_sq d₀
    rw [Real.cos_sub]
    linear_combination r₀ ^ 2 * hsc
  · dsimp [A]
    rw [cexp_neg_ofReal_mul_I, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add,
      add_zero, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub]
    have hsc := Real.cos_sq_add_sin_sq d₀
    linear_combination r₀ ^ 2 * hsc

private lemma quadCrit_021_real_poly_bound
    {R r₀ r₁ r₂ δ sin_d₁ cos_d₁ sin_d₂ sin_d₀hv Ure Uim Vim Zim D N : ℝ}
    (hR : 0 ≤ R) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hprod : r₂ * R < r₀ * r₁)
    (hδ_pos : 0 < δ) (hsd₁_pos : 0 < sin_d₁)
    (hcd₁_abs : |cos_d₁| ≤ 1) (hsd₂_nn : 0 ≤ sin_d₂) (hsd₂_le1 : sin_d₂ ≤ 1)
    (hsd₂_le : sin_d₂ ≤ sin_d₁ + δ) (hsd₂_diff : |sin_d₂ - sin_d₁| ≤ δ)
    (hsum_le : sin_d₁ + δ ≤ 2)
    (hVim : Vim = -R * sin_d₂ - r₁ * sin_d₀hv)
    (hU_neg : Uim < 0)
    (hUim_diff : |Uim - (-(R + r₀) * sin_d₁)| ≤ (R + r₀) * δ)
    (hUre_diff : |Ure - (R + r₀) * cos_d₁| ≤ (R + r₀) * δ)
    (hZ_diff : |Zim - (-(R + r₀) * r₁ * sin_d₁)| ≤ (R + r₀) * max r₀ r₁ * δ)
    (hD_diff : |D - (R + r₀) * (r₀ - r₁ * cos_d₁)| ≤ (R + r₀) * max r₀ r₁ * δ)
    (hN_diff : |N - (R + r₀) ^ 2| ≤ 2 * R * r₀ * δ)
    (hN_bound : 0 ≤ N ∧ N ≤ (R + r₀) ^ 2)
    (hcrit : 16 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) +
      max 0 (r₂ * (sin_d₁ + δ) * r₁ * sin_d₀hv) < (r₀ * r₁ - r₂ * R) * sin_d₁ ^ 2) :
    r₂ * N * Uim * Vim - D * Uim * Zim - Ure * Zim ^ 2 < 0 := by
  have hA₀_pos : 0 < R + r₀ := by linarith
  have hM0 : r₀ ≤ max r₀ r₁ := le_max_left _ _
  have hM1 : r₁ ≤ max r₀ r₁ := le_max_right _ _
  have hM_pos : 0 < max r₀ r₁ := lt_of_lt_of_le hr₀ hM0
  have hs_add_pos : 0 < sin_d₁ + δ := by linarith
  have hlead : r₂ * (R + r₀) ^ 2 * (-(R + r₀) * sin_d₁) * (-R * sin_d₁) -
      ((R + r₀) * (r₀ - r₁ * cos_d₁)) * (-(R + r₀) * sin_d₁) * (-(R + r₀) * r₁ * sin_d₁) -
      ((R + r₀) * cos_d₁) * (-(R + r₀) * r₁ * sin_d₁) ^ 2 =
      (R + r₀) ^ 3 * sin_d₁ ^ 2 * (r₂ * R - r₀ * r₁) := by ring
  have hU_abs : |Uim| ≤ (R + r₀) * (sin_d₁ + δ) := by
    have h1 := abs_add_le (-(R + r₀) * sin_d₁) (Uim - -(R + r₀) * sin_d₁)
    rw [show -(R + r₀) * sin_d₁ + (Uim - -(R + r₀) * sin_d₁) = Uim from by ring] at h1
    have h0 : |-(R + r₀) * sin_d₁| = (R + r₀) * sin_d₁ := by
      rw [neg_mul, abs_neg, abs_mul, abs_of_pos hA₀_pos, abs_of_pos hsd₁_pos]
    linarith
  have hZ_abs : |Zim| ≤ (R + r₀) * max r₀ r₁ * (sin_d₁ + δ) := by
    have h1 := abs_add_le (-(R + r₀) * r₁ * sin_d₁) (Zim - -(R + r₀) * r₁ * sin_d₁)
    rw [show -(R + r₀) * r₁ * sin_d₁ + (Zim - -(R + r₀) * r₁ * sin_d₁) = Zim from by ring] at h1
    have h0 : |-(R + r₀) * r₁ * sin_d₁| = (R + r₀) * r₁ * sin_d₁ := by
      rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hA₀_pos, abs_of_pos hr₁,
        abs_of_pos hsd₁_pos]
    have h0' : (R + r₀) * r₁ * sin_d₁ ≤ (R + r₀) * max r₀ r₁ * sin_d₁ := by gcongr
    linarith
  have hD₀_abs : |(R + r₀) * (r₀ - r₁ * cos_d₁)| ≤ 2 * (R + r₀) * max r₀ r₁ := by
    rw [abs_mul, abs_of_pos hA₀_pos]
    have h1 : |r₀ - r₁ * cos_d₁| ≤ r₀ + r₁ := by
      calc |r₀ - r₁ * cos_d₁| ≤ |r₀| + |r₁ * cos_d₁| := abs_sub _ _
        _ = r₀ + r₁ * |cos_d₁| := by rw [abs_of_pos hr₀, abs_mul, abs_of_pos hr₁]
        _ ≤ r₀ + r₁ * 1 := by gcongr
        _ = r₀ + r₁ := by ring
    have h2 : r₀ + r₁ ≤ 2 * max r₀ r₁ := by linarith
    calc (R + r₀) * |r₀ - r₁ * cos_d₁| ≤ (R + r₀) * (2 * max r₀ r₁) := by gcongr; linarith
      _ = 2 * (R + r₀) * max r₀ r₁ := by ring
  have hr₂R : r₂ * R ≤ max r₀ r₁ ^ 2 := by
    have hsq : r₀ * r₁ ≤ max r₀ r₁ ^ 2 := by
      calc r₀ * r₁ ≤ max r₀ r₁ * max r₀ r₁ := mul_le_mul hM0 hM1 hr₁.le hM_pos.le
        _ = max r₀ r₁ ^ 2 := (sq _).symm
    linarith
  have hr₂R_nn : 0 ≤ r₂ * R := mul_nonneg hr₂.le hR
  have hus : -Uim ≤ (R + r₀) * (sin_d₁ + δ) := by
    rw [abs_of_neg hU_neg] at hU_abs; exact hU_abs
  have hterm1 : r₂ * N * Uim * Vim -
      r₂ * (R + r₀) ^ 2 * (-(R + r₀) * sin_d₁) * (-R * sin_d₁) ≤
      4 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) +
      (R + r₀) ^ 3 * max 0 (r₂ * (sin_d₁ + δ) * r₁ * sin_d₀hv) := by
    have hV_split : r₂ * N * Uim * Vim =
        r₂ * N * Uim * (-R * sin_d₂) + r₂ * N * Uim * (-r₁ * sin_d₀hv) := by
      rw [hVim]; ring
    have ht1_a : r₂ * N * Uim * (-R * sin_d₂) -
        r₂ * (R + r₀) ^ 2 * (-(R + r₀) * sin_d₁) * (-R * sin_d₁) =
        (r₂ * R) * ((N - (R + r₀) ^ 2) * (-Uim) * sin_d₂ +
          (R + r₀) ^ 2 * ((-Uim) - (R + r₀) * sin_d₁) * sin_d₂ +
          (R + r₀) ^ 2 * ((R + r₀) * sin_d₁) * (sin_d₂ - sin_d₁)) := by ring
    have hsub1 : (r₂ * R) * ((N - (R + r₀) ^ 2) * (-Uim) * sin_d₂) ≤
        2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
      have hs₁ := (abs_le.mp hN_diff).2
      have ha : (N - (R + r₀) ^ 2) * (-Uim) ≤ (2 * R * r₀ * δ) * ((R + r₀) * (sin_d₁ + δ)) := by
        by_cases hn : 0 ≤ N - (R + r₀) ^ 2
        · exact mul_le_mul hs₁ hus (by linarith) (by positivity)
        · push Not at hn
          have : (N - (R + r₀) ^ 2) * (-Uim) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hn.le (by linarith)
          have : 0 ≤ (2 * R * r₀ * δ) * ((R + r₀) * (sin_d₁ + δ)) := by positivity
          linarith
      have hb1 : (N - (R + r₀) ^ 2) * (-Uim) * sin_d₂ ≤
          (2 * R * r₀ * δ) * ((R + r₀) * (sin_d₁ + δ)) * 1 :=
        mul_le_mul ha hsd₂_le1 hsd₂_nn (by positivity)
      have h1' : (r₂ * R) * ((N - (R + r₀) ^ 2) * (-Uim) * sin_d₂) ≤
          (r₂ * R) * ((2 * R * r₀ * δ) * ((R + r₀) * (sin_d₁ + δ))) := by
        calc (r₂ * R) * ((N - (R + r₀) ^ 2) * (-Uim) * sin_d₂)
            ≤ (r₂ * R) * ((2 * R * r₀ * δ) * ((R + r₀) * (sin_d₁ + δ)) * 1) := by gcongr
          _ = _ := by ring
      have hb2 : (r₂ * R) * ((2 * R * r₀ * δ) * ((R + r₀) * (sin_d₁ + δ))) ≤
          2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
        have hRA : R ≤ R + r₀ := by linarith
        have hrA : r₀ ≤ R + r₀ := by linarith
        calc (r₂ * R) * ((2 * R * r₀ * δ) * ((R + r₀) * (sin_d₁ + δ)))
            = 2 * (r₂ * R) * R * r₀ * (R + r₀) * δ * (sin_d₁ + δ) := by ring
          _ ≤ 2 * max r₀ r₁ ^ 2 * (R + r₀) * (R + r₀) * (R + r₀) * δ * (sin_d₁ + δ) := by gcongr
          _ = 2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by ring
      exact le_trans h1' hb2
    have hsub2 : (r₂ * R) * ((R + r₀) ^ 2 * ((-Uim) - (R + r₀) * sin_d₁) * sin_d₂) ≤
        (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
      have hb1 : (-Uim) - (R + r₀) * sin_d₁ ≤ (R + r₀) * δ := by
        have := (abs_le.mp hUim_diff).1; linarith
      have hb2 : (R + r₀) ^ 2 * ((-Uim) - (R + r₀) * sin_d₁) * sin_d₂ ≤
          (R + r₀) ^ 2 * ((R + r₀) * δ) * (sin_d₁ + δ) := by
        by_cases hdu : 0 ≤ (-Uim) - (R + r₀) * sin_d₁
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hsd₂_le hsd₂_nn
            (by positivity)
        · push Not at hdu
          have : (R + r₀) ^ 2 * ((-Uim) - (R + r₀) * sin_d₁) * sin_d₂ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) hdu.le) hsd₂_nn
          have : 0 ≤ (R + r₀) ^ 2 * ((R + r₀) * δ) * (sin_d₁ + δ) := by positivity
          linarith
      exact le_trans (mul_le_mul_of_nonneg_left hb2 hr₂R_nn)
        (le_trans (mul_le_mul_of_nonneg_right hr₂R (by positivity)) (le_of_eq (by ring)))
    have hsub3 : (r₂ * R) * ((R + r₀) ^ 2 * ((R + r₀) * sin_d₁) * (sin_d₂ - sin_d₁)) ≤
        (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
      have h2 : sin_d₂ - sin_d₁ ≤ δ := (abs_le.mp hsd₂_diff).2
      have hb1 : (R + r₀) ^ 2 * ((R + r₀) * sin_d₁) * (sin_d₂ - sin_d₁) ≤
          (R + r₀) ^ 2 * ((R + r₀) * sin_d₁) * δ := by
        by_cases hs : 0 ≤ sin_d₂ - sin_d₁
        · exact mul_le_mul_of_nonneg_left h2 (by positivity)
        · push Not at hs
          have : (R + r₀) ^ 2 * ((R + r₀) * sin_d₁) * (sin_d₂ - sin_d₁) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hs.le
          have : 0 ≤ (R + r₀) ^ 2 * ((R + r₀) * sin_d₁) * δ := by positivity
          linarith
      have hsin_le : sin_d₁ ≤ sin_d₁ + δ := by linarith
      calc (r₂ * R) * ((R + r₀) ^ 2 * ((R + r₀) * sin_d₁) * (sin_d₂ - sin_d₁))
          ≤ max r₀ r₁ ^ 2 * ((R + r₀) ^ 2 * ((R + r₀) * (sin_d₁ + δ)) * δ) := by
            calc _ ≤ (r₂ * R) * ((R + r₀) ^ 2 * ((R + r₀) * sin_d₁) * δ) := by gcongr
              _ ≤ max r₀ r₁ ^ 2 * ((R + r₀) ^ 2 * ((R + r₀) * (sin_d₁ + δ)) * δ) := by gcongr
        _ = (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by ring
    have h_extra : r₂ * N * Uim * (-r₁ * sin_d₀hv) ≤
        (R + r₀) ^ 3 * max 0 (r₂ * (sin_d₁ + δ) * r₁ * sin_d₀hv) := by
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
      by_cases hs : 0 ≤ sin_d₀hv
      · have h2 : N * (-Uim) ≤ (R + r₀) ^ 2 * ((R + r₀) * (sin_d₁ + δ)) :=
          mul_le_mul hN_bound.2 hus (by linarith) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ r₂ * r₁ * sin_d₀hv)
        have h4 : r₂ * N * Uim * (-r₁ * sin_d₀hv) =
            (r₂ * r₁ * sin_d₀hv) * (N * (-Uim)) := by ring
        have h5 : (r₂ * r₁ * sin_d₀hv) * ((R + r₀) ^ 2 * ((R + r₀) * (sin_d₁ + δ))) =
            (R + r₀) ^ 3 * (r₂ * (sin_d₁ + δ) * r₁ * sin_d₀hv) := by ring
        exact le_trans (by linarith) (le_max_right _ _)
      · push Not at hs
        have h1 : r₂ * N * Uim * (-r₁ * sin_d₀hv) ≤ 0 := by
          have hpos1 : 0 ≤ r₂ * N := mul_nonneg hr₂.le hN_bound.1
          have hpos2 : 0 ≤ -r₁ * sin_d₀hv := by
            rw [neg_mul]
            exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr₁.le hs.le)
          have hneg1 : Uim * (-r₁ * sin_d₀hv) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hU_neg.le hpos2
          rw [mul_assoc]
          exact mul_nonpos_of_nonneg_of_nonpos hpos1 hneg1
        exact le_trans h1 (le_max_left _ _)
    linarith
  have hterm2 : -(D * Uim * Zim) -
      -(((R + r₀) * (r₀ - r₁ * cos_d₁)) * (-(R + r₀) * sin_d₁) * (-(R + r₀) * r₁ * sin_d₁)) ≤
      8 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
    have hsplit : -(D * Uim * Zim) -
        -(((R + r₀) * (r₀ - r₁ * cos_d₁)) * (-(R + r₀) * sin_d₁) * (-(R + r₀) * r₁ * sin_d₁)) =
        -((D - (R + r₀) * (r₀ - r₁ * cos_d₁)) * Uim * Zim +
          ((R + r₀) * (r₀ - r₁ * cos_d₁)) * (Uim - -(R + r₀) * sin_d₁) * Zim +
          ((R + r₀) * (r₀ - r₁ * cos_d₁)) * (-(R + r₀) * sin_d₁) *
            (Zim - -(R + r₀) * r₁ * sin_d₁)) := by ring
    rw [hsplit]
    have ha : |(D - (R + r₀) * (r₀ - r₁ * cos_d₁)) * Uim * Zim| ≤
        2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
      rw [abs_mul, abs_mul]
      have hsq : (sin_d₁ + δ) ^ 2 ≤ 2 * (sin_d₁ + δ) := by
        calc (sin_d₁ + δ) ^ 2 = (sin_d₁ + δ) * (sin_d₁ + δ) := sq _
          _ ≤ 2 * (sin_d₁ + δ) := mul_le_mul_of_nonneg_right hsum_le hs_add_pos.le
      calc |D - (R + r₀) * (r₀ - r₁ * cos_d₁)| * |Uim| * |Zim|
          ≤ ((R + r₀) * max r₀ r₁ * δ) * ((R + r₀) * (sin_d₁ + δ)) *
              ((R + r₀) * max r₀ r₁ * (sin_d₁ + δ)) := by gcongr
        _ = (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) ^ 2 := by ring
        _ ≤ (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (2 * (sin_d₁ + δ)) := by gcongr
        _ = 2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by ring
    have hb : |((R + r₀) * (r₀ - r₁ * cos_d₁)) * (Uim - -(R + r₀) * sin_d₁) * Zim| ≤
        2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
      rw [abs_mul, abs_mul]
      calc |(R + r₀) * (r₀ - r₁ * cos_d₁)| * |Uim - -(R + r₀) * sin_d₁| * |Zim|
          ≤ (2 * (R + r₀) * max r₀ r₁) * ((R + r₀) * δ) *
              ((R + r₀) * max r₀ r₁ * (sin_d₁ + δ)) := by gcongr
        _ = 2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by ring
    have hc : |((R + r₀) * (r₀ - r₁ * cos_d₁)) * (-(R + r₀) * sin_d₁) *
        (Zim - -(R + r₀) * r₁ * sin_d₁)| ≤
        2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
      rw [abs_mul, abs_mul]
      have hU0_abs : |-(R + r₀) * sin_d₁| ≤ (R + r₀) * (sin_d₁ + δ) := by
        rw [neg_mul, abs_neg, abs_mul, abs_of_pos hA₀_pos, abs_of_pos hsd₁_pos]
        have : sin_d₁ ≤ sin_d₁ + δ := by linarith
        gcongr
      calc |(R + r₀) * (r₀ - r₁ * cos_d₁)| * |-(R + r₀) * sin_d₁| *
              |Zim - -(R + r₀) * r₁ * sin_d₁|
          ≤ (2 * (R + r₀) * max r₀ r₁) * ((R + r₀) * (sin_d₁ + δ)) *
              ((R + r₀) * max r₀ r₁ * δ) := by gcongr
        _ = 2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by ring
    have hsum := abs_add_le
      ((D - (R + r₀) * (r₀ - r₁ * cos_d₁)) * Uim * Zim +
        ((R + r₀) * (r₀ - r₁ * cos_d₁)) * (Uim - -(R + r₀) * sin_d₁) * Zim)
      (((R + r₀) * (r₀ - r₁ * cos_d₁)) * (-(R + r₀) * sin_d₁) *
        (Zim - -(R + r₀) * r₁ * sin_d₁))
    have hsum2 := abs_add_le
      ((D - (R + r₀) * (r₀ - r₁ * cos_d₁)) * Uim * Zim)
      (((R + r₀) * (r₀ - r₁ * cos_d₁)) * (Uim - -(R + r₀) * sin_d₁) * Zim)
    have hbound : |(D - (R + r₀) * (r₀ - r₁ * cos_d₁)) * Uim * Zim +
        ((R + r₀) * (r₀ - r₁ * cos_d₁)) * (Uim - -(R + r₀) * sin_d₁) * Zim +
        ((R + r₀) * (r₀ - r₁ * cos_d₁)) * (-(R + r₀) * sin_d₁) *
          (Zim - -(R + r₀) * r₁ * sin_d₁)| ≤
        8 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
      have hpos : 0 ≤ (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by positivity
      linarith
    have hneg := (abs_le.mp hbound).1
    linarith
  have hterm3 : -(Ure * Zim ^ 2) - -(((R + r₀) * cos_d₁) * (-(R + r₀) * r₁ * sin_d₁) ^ 2) ≤
      4 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
    have hsplit : -(Ure * Zim ^ 2) - -(((R + r₀) * cos_d₁) * (-(R + r₀) * r₁ * sin_d₁) ^ 2) =
        -((Ure - (R + r₀) * cos_d₁) * Zim ^ 2 +
          ((R + r₀) * cos_d₁) * (Zim - -(R + r₀) * r₁ * sin_d₁) *
            (Zim + -(R + r₀) * r₁ * sin_d₁)) := by ring
    rw [hsplit]
    have hZ0_abs : |-(R + r₀) * r₁ * sin_d₁| ≤ (R + r₀) * max r₀ r₁ * (sin_d₁ + δ) := by
      rw [neg_mul, neg_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hA₀_pos, abs_of_pos hr₁,
        abs_of_pos hsd₁_pos]
      have : sin_d₁ ≤ sin_d₁ + δ := by linarith
      gcongr
    have hU0re_abs : |(R + r₀) * cos_d₁| ≤ R + r₀ := by
      rw [abs_mul, abs_of_pos hA₀_pos]
      exact mul_le_of_le_one_right hA₀_pos.le hcd₁_abs
    have ha : |(Ure - (R + r₀) * cos_d₁) * Zim ^ 2| ≤
        2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
      rw [abs_mul, abs_pow]
      have hsq : (sin_d₁ + δ) ^ 2 ≤ 2 * (sin_d₁ + δ) := by
        calc (sin_d₁ + δ) ^ 2 = (sin_d₁ + δ) * (sin_d₁ + δ) := sq _
          _ ≤ 2 * (sin_d₁ + δ) := mul_le_mul_of_nonneg_right hsum_le hs_add_pos.le
      calc |Ure - (R + r₀) * cos_d₁| * |Zim| ^ 2
          ≤ ((R + r₀) * δ) * ((R + r₀) * max r₀ r₁ * (sin_d₁ + δ)) ^ 2 := by gcongr
        _ = (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) ^ 2 := by ring
        _ ≤ (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (2 * (sin_d₁ + δ)) := by gcongr
        _ = 2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by ring
    have hb : |((R + r₀) * cos_d₁) * (Zim - -(R + r₀) * r₁ * sin_d₁) *
        (Zim + -(R + r₀) * r₁ * sin_d₁)| ≤
        2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by
      rw [abs_mul, abs_mul]
      have hZ_sum : |Zim + -(R + r₀) * r₁ * sin_d₁| ≤ 2 * (R + r₀) * max r₀ r₁ * (sin_d₁ + δ) :=
        le_trans (abs_add_le _ _) (by linarith)
      calc |(R + r₀) * cos_d₁| * |Zim - -(R + r₀) * r₁ * sin_d₁| *
              |Zim + -(R + r₀) * r₁ * sin_d₁|
          ≤ (R + r₀) * ((R + r₀) * max r₀ r₁ * δ) *
              (2 * (R + r₀) * max r₀ r₁ * (sin_d₁ + δ)) := by gcongr
        _ = 2 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by ring
    have hsum := abs_add_le ((Ure - (R + r₀) * cos_d₁) * Zim ^ 2)
      (((R + r₀) * cos_d₁) * (Zim - -(R + r₀) * r₁ * sin_d₁) * (Zim + -(R + r₀) * r₁ * sin_d₁))
    have hbound : |(Ure - (R + r₀) * cos_d₁) * Zim ^ 2 +
        ((R + r₀) * cos_d₁) * (Zim - -(R + r₀) * r₁ * sin_d₁) *
          (Zim + -(R + r₀) * r₁ * sin_d₁)| ≤
        4 * (R + r₀) ^ 3 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) := by linarith
    have hneg := (abs_le.mp hbound).1
    linarith
  have htot : r₂ * N * Uim * Vim - D * Uim * Zim - Ure * Zim ^ 2 ≤
      (R + r₀) ^ 3 * (sin_d₁ ^ 2 * (r₂ * R - r₀ * r₁) +
        16 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) +
        max 0 (r₂ * (sin_d₁ + δ) * r₁ * sin_d₀hv)) := by
    have h1 : r₂ * N * Uim * Vim - D * Uim * Zim - Ure * Zim ^ 2 =
        (r₂ * (R + r₀) ^ 2 * (-(R + r₀) * sin_d₁) * (-R * sin_d₁) -
          ((R + r₀) * (r₀ - r₁ * cos_d₁)) * (-(R + r₀) * sin_d₁) * (-(R + r₀) * r₁ * sin_d₁) -
          ((R + r₀) * cos_d₁) * (-(R + r₀) * r₁ * sin_d₁) ^ 2) +
        (r₂ * N * Uim * Vim - r₂ * (R + r₀) ^ 2 * (-(R + r₀) * sin_d₁) * (-R * sin_d₁)) +
        (-(D * Uim * Zim) -
          -(((R + r₀) * (r₀ - r₁ * cos_d₁)) * (-(R + r₀) * sin_d₁) * (-(R + r₀) * r₁ * sin_d₁))) +
        (-(Ure * Zim ^ 2) - -(((R + r₀) * cos_d₁) * (-(R + r₀) * r₁ * sin_d₁) ^ 2)) := by ring
    linarith
  have hneg_rhs : sin_d₁ ^ 2 * (r₂ * R - r₀ * r₁) +
      16 * max r₀ r₁ ^ 2 * δ * (sin_d₁ + δ) +
      max 0 (r₂ * (sin_d₁ + δ) * r₁ * sin_d₀hv) < 0 := by linarith
  exact lt_of_le_of_lt htot (mul_neg_of_pos_of_neg (pow_pos hA₀_pos 3) hneg_rhs)

lemma quadCrit_021_core {R r₀ r₁ r₂ d₀ d₁ hv : ℝ}
    (hR : 0 ≤ R) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hprod : r₂ * R < r₀ * r₁)
    (hd₀_pos : 0 < d₀) (hd₁_pos : 0 < d₁) (hd₁_lt : d₁ < Real.pi)
    (hd₂_pos : 0 < d₀ + d₁ - hv) (hd₂_lt : d₀ + d₁ - hv < Real.pi)
    (hd₁hv_pos : 0 < d₁ - hv) (hd₁hv_lt : d₁ - hv < Real.pi)
    (hδ_le : d₀ + |hv| ≤ 1 / 2)
    (hcrit : 16 * max r₀ r₁ ^ 2 * (d₀ + |hv|) * (Real.sin d₁ + (d₀ + |hv|)) +
      max 0 (r₂ * (Real.sin d₁ + (d₀ + |hv|)) * r₁ * Real.sin (d₀ - hv)) <
      (r₀ * r₁ - r₂ * R) * Real.sin d₁ ^ 2) :
    let A : ℂ := (R : ℂ) + (r₀ : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))
    let B : ℂ := -(r₂ : ℂ) * Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I))
    let C : ℂ := (R : ℂ) + (r₁ : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))
    A ≠ 0 ∧ B ≠ 0 ∧ 0 < ((A + B - C) / A).im ∧ quadCritVal A B C < 0 := by
  let d₂ : ℝ := d₀ + d₁ - hv
  let A : ℂ := (R : ℂ) + (r₀ : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))
  let B : ℂ := -(r₂ : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I))
  let C : ℂ := (R : ℂ) + (r₁ : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))
  let U : ℂ := (R : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) +
    (r₀ : ℂ) * Complex.exp (-(((d₁ - hv : ℝ) : ℂ) * Complex.I))
  let V : ℂ := (R : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) +
    (r₁ : ℂ) * Complex.exp (-(((d₀ - hv : ℝ) : ℂ) * Complex.I))
  obtain ⟨hU_eq, hV_eq, hU_re, hU_im, hV_im, hZ_im, hD_re, hN_eq⟩ :=
    quadCrit_021_algebra_U_V R r₀ r₁ r₂ d₀ d₁ hv
  have hsin_d₀ : 0 < Real.sin d₀ :=
    Real.sin_pos_of_pos_of_lt_pi hd₀_pos (by linarith [abs_nonneg hv, Real.pi_gt_three])
  have hsin_d₁ : 0 < Real.sin d₁ := Real.sin_pos_of_pos_of_lt_pi hd₁_pos hd₁_lt
  have hsin_d₂ : 0 < Real.sin d₂ := Real.sin_pos_of_pos_of_lt_pi hd₂_pos hd₂_lt
  have hsin_d₁hv : 0 < Real.sin (d₁ - hv) := Real.sin_pos_of_pos_of_lt_pi hd₁hv_pos hd₁hv_lt
  have hA_im : A.im = -r₀ * Real.sin d₀ := by
    dsimp [A]; rw [cexp_neg_ofReal_mul_I]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hA_ne : A ≠ 0 := fun h => by
    have := congrArg Complex.im h; rw [hA_im, Complex.zero_im] at this; nlinarith
  have hB_ne : B ≠ 0 := by
    dsimp [B]; exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr₂.ne'))
      (Complex.exp_ne_zero _)
  have hpoly := quadCritVal_exact_poly hU_eq hV_eq hr₂.ne' hA_ne
  let δ : ℝ := d₀ + |hv|
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [abs_nonneg hv]
  have hd₀_δ : d₀ ≤ δ := by dsimp [δ]; linarith [abs_nonneg hv]
  have hd₂_diff : |d₂ - d₁| ≤ δ := by
    dsimp [d₂, δ]; rw [show d₀ + d₁ - hv - d₁ = d₀ - hv from by ring]
    exact le_trans (abs_sub _ _) (by rw [abs_of_pos hd₀_pos])
  have hhv_δ : |(d₁ - hv) - d₁| ≤ δ := by
    rw [show d₁ - hv - d₁ = -hv from by ring, abs_neg]; dsimp [δ]; linarith [hd₀_pos]
  have hU_im_diff : |U.im - -(R + r₀) * Real.sin d₁| ≤ (R + r₀) * δ := by
    rw [hU_im, show -R * Real.sin d₂ - r₀ * Real.sin (d₁ - hv) - -(R + r₀) * Real.sin d₁ =
        -(R * (Real.sin d₂ - Real.sin d₁) + r₀ * (Real.sin (d₁ - hv) - Real.sin d₁)) from by ring,
      abs_neg]
    calc |R * (Real.sin d₂ - Real.sin d₁) + r₀ * (Real.sin (d₁ - hv) - Real.sin d₁)|
        ≤ |R * (Real.sin d₂ - Real.sin d₁)| + |r₀ * (Real.sin (d₁ - hv) - Real.sin d₁)| :=
          abs_add_le _ _
      _ = R * |Real.sin d₂ - Real.sin d₁| + r₀ * |Real.sin (d₁ - hv) - Real.sin d₁| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hR, abs_of_pos hr₀]
      _ ≤ R * |d₂ - d₁| + r₀ * |(d₁ - hv) - d₁| :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_sin_sub_le _ _) hR)
            (mul_le_mul_of_nonneg_left (abs_sin_sub_le _ _) hr₀.le)
      _ ≤ R * δ + r₀ * δ := add_le_add (mul_le_mul_of_nonneg_left hd₂_diff hR)
            (mul_le_mul_of_nonneg_left hhv_δ hr₀.le)
      _ = (R + r₀) * δ := by ring
  have hU_re_diff : |U.re - (R + r₀) * Real.cos d₁| ≤ (R + r₀) * δ := by
    rw [hU_re, show R * Real.cos d₂ + r₀ * Real.cos (d₁ - hv) - (R + r₀) * Real.cos d₁ =
        R * (Real.cos d₂ - Real.cos d₁) + r₀ * (Real.cos (d₁ - hv) - Real.cos d₁) from by ring]
    calc |R * (Real.cos d₂ - Real.cos d₁) + r₀ * (Real.cos (d₁ - hv) - Real.cos d₁)|
        ≤ |R * (Real.cos d₂ - Real.cos d₁)| + |r₀ * (Real.cos (d₁ - hv) - Real.cos d₁)| :=
          abs_add_le _ _
      _ = R * |Real.cos d₂ - Real.cos d₁| + r₀ * |Real.cos (d₁ - hv) - Real.cos d₁| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hR, abs_of_pos hr₀]
      _ ≤ R * |d₂ - d₁| + r₀ * |(d₁ - hv) - d₁| :=
          add_le_add (mul_le_mul_of_nonneg_left (abs_cos_sub_le _ _) hR)
            (mul_le_mul_of_nonneg_left (abs_cos_sub_le _ _) hr₀.le)
      _ ≤ R * δ + r₀ * δ := add_le_add (mul_le_mul_of_nonneg_left hd₂_diff hR)
            (mul_le_mul_of_nonneg_left hhv_δ hr₀.le)
      _ = (R + r₀) * δ := by ring
  have hUre_abs : |U.re| ≤ R + r₀ := by
    rw [hU_re]
    calc |R * Real.cos d₂ + r₀ * Real.cos (d₁ - hv)|
        ≤ |R * Real.cos d₂| + |r₀ * Real.cos (d₁ - hv)| := abs_add_le _ _
      _ = R * |Real.cos d₂| + r₀ * |Real.cos (d₁ - hv)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hR, abs_of_pos hr₀]
      _ ≤ R * 1 + r₀ * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hR)
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hr₀.le)
      _ = R + r₀ := by ring
  have hZ_diff : |(C * star A).im - -(R + r₀) * r₁ * Real.sin d₁| ≤ (R + r₀) * max r₀ r₁ * δ := by
    rw [hZ_im, show R * r₀ * Real.sin d₀ - R * r₁ * Real.sin d₁ - r₀ * r₁ * Real.sin (d₁ - d₀) -
        -(R + r₀) * r₁ * Real.sin d₁ =
        R * r₀ * (Real.sin d₀ - Real.sin 0) + r₀ * r₁ * (Real.sin d₁ - Real.sin (d₁ - d₀)) from by
      rw [Real.sin_zero]; ring]
    have h0 : |Real.sin d₀ - Real.sin 0| ≤ d₀ := by
      simpa [abs_of_pos hd₀_pos] using abs_sin_sub_le d₀ 0
    have h1 : |Real.sin d₁ - Real.sin (d₁ - d₀)| ≤ d₀ := by
      simpa [abs_of_pos hd₀_pos] using abs_sin_sub_le d₁ (d₁ - d₀)
    have hM0 : r₀ ≤ max r₀ r₁ := le_max_left _ _
    have hM1 : r₁ ≤ max r₀ r₁ := le_max_right _ _
    calc |R * r₀ * (Real.sin d₀ - Real.sin 0) + r₀ * r₁ * (Real.sin d₁ - Real.sin (d₁ - d₀))|
        ≤ |R * r₀ * (Real.sin d₀ - Real.sin 0)| + |r₀ * r₁ * (Real.sin d₁ - Real.sin (d₁ - d₀))| :=
          abs_add_le _ _
      _ = R * r₀ * |Real.sin d₀ - Real.sin 0| + r₀ * r₁ * |Real.sin d₁ - Real.sin (d₁ - d₀)| := by
          rw [abs_mul (R * r₀), abs_mul (r₀ * r₁), abs_of_nonneg (mul_nonneg hR hr₀.le),
            abs_of_nonneg (mul_nonneg hr₀.le hr₁.le)]
      _ ≤ R * r₀ * d₀ + r₀ * r₁ * d₀ :=
          add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
            (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ ≤ (R + r₀) * max r₀ r₁ * δ := by
          calc R * r₀ * d₀ + r₀ * r₁ * d₀ = (R * r₀ + r₀ * r₁) * d₀ := by ring
            _ ≤ (R * max r₀ r₁ + r₀ * max r₀ r₁) * δ := by gcongr
            _ = (R + r₀) * max r₀ r₁ * δ := by ring
  have hD_diff : |((A - C) * star A).re - (R + r₀) * (r₀ - r₁ * Real.cos d₁)| ≤
      (R + r₀) * max r₀ r₁ * δ := by
    rw [hD_re, show R * (r₀ * Real.cos d₀ - r₁ * Real.cos d₁) + r₀ ^ 2 -
        r₀ * r₁ * Real.cos (d₁ - d₀) - (R + r₀) * (r₀ - r₁ * Real.cos d₁) =
        R * r₀ * (Real.cos d₀ - Real.cos 0) + r₀ * r₁ * (Real.cos d₁ - Real.cos (d₁ - d₀)) from by
      rw [Real.cos_zero]; ring]
    have h0 : |Real.cos d₀ - Real.cos 0| ≤ d₀ := by
      simpa [abs_of_pos hd₀_pos] using abs_cos_sub_le d₀ 0
    have h1 : |Real.cos d₁ - Real.cos (d₁ - d₀)| ≤ d₀ := by
      simpa [abs_of_pos hd₀_pos] using abs_cos_sub_le d₁ (d₁ - d₀)
    have hM0 : r₀ ≤ max r₀ r₁ := le_max_left _ _
    have hM1 : r₁ ≤ max r₀ r₁ := le_max_right _ _
    calc |R * r₀ * (Real.cos d₀ - Real.cos 0) + r₀ * r₁ * (Real.cos d₁ - Real.cos (d₁ - d₀))|
        ≤ |R * r₀ * (Real.cos d₀ - Real.cos 0)| + |r₀ * r₁ * (Real.cos d₁ - Real.cos (d₁ - d₀))| :=
          abs_add_le _ _
      _ = R * r₀ * |Real.cos d₀ - Real.cos 0| + r₀ * r₁ * |Real.cos d₁ - Real.cos (d₁ - d₀)| := by
          rw [abs_mul (R * r₀), abs_mul (r₀ * r₁), abs_of_nonneg (mul_nonneg hR hr₀.le),
            abs_of_nonneg (mul_nonneg hr₀.le hr₁.le)]
      _ ≤ R * r₀ * d₀ + r₀ * r₁ * d₀ :=
          add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
            (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ ≤ (R + r₀) * max r₀ r₁ * δ := by
          calc R * r₀ * d₀ + r₀ * r₁ * d₀ = (R * r₀ + r₀ * r₁) * d₀ := by ring
            _ ≤ (R * max r₀ r₁ + r₀ * max r₀ r₁) * δ := by gcongr
            _ = (R + r₀) * max r₀ r₁ * δ := by ring
  have hN_diff : |Complex.normSq A - (R + r₀) ^ 2| ≤ 2 * R * r₀ * δ := by
    rw [hN_eq, show R ^ 2 + 2 * R * r₀ * Real.cos d₀ + r₀ ^ 2 - (R + r₀) ^ 2 =
        2 * R * r₀ * (Real.cos d₀ - Real.cos 0) from by rw [Real.cos_zero]; ring]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h0 : |Real.cos d₀ - Real.cos 0| ≤ d₀ := by
      simpa [abs_of_pos hd₀_pos] using abs_cos_sub_le d₀ 0
    exact mul_le_mul_of_nonneg_left (h0.trans hd₀_δ) (by positivity)
  have hN_bound : 0 ≤ Complex.normSq A ∧ Complex.normSq A ≤ (R + r₀) ^ 2 := by
    refine ⟨Complex.normSq_nonneg A, ?_⟩
    rw [hN_eq]
    calc R ^ 2 + 2 * R * r₀ * Real.cos d₀ + r₀ ^ 2
        ≤ R ^ 2 + 2 * R * r₀ * 1 + r₀ ^ 2 := by gcongr; exact Real.cos_le_one d₀
      _ = (R + r₀) ^ 2 := by ring
  have hsin_d₂_diff : |Real.sin d₂ - Real.sin d₁| ≤ δ := le_trans (abs_sin_sub_le _ _) hd₂_diff
  have hsin_d₂_le : Real.sin d₂ ≤ Real.sin d₁ + δ := by
    linarith [(abs_le.mp hsin_d₂_diff).2]
  have hU_neg : U.im < 0 := by
    have h1 : 0 ≤ R * Real.sin d₂ := mul_nonneg hR hsin_d₂.le
    have h2 : 0 < r₀ * Real.sin (d₁ - hv) := mul_pos hr₀ hsin_d₁hv
    rw [hU_im]; linarith
  have hpoly_neg := quadCrit_021_real_poly_bound hR hr₀ hr₁ hr₂ hprod hδ_pos hsin_d₁
    (Real.abs_cos_le_one d₁) hsin_d₂.le (Real.sin_le_one d₂) hsin_d₂_le
    hsin_d₂_diff (by linarith [Real.sin_le_one d₁]) hV_im hU_neg hU_im_diff hU_re_diff
    hZ_diff hD_diff hN_diff hN_bound hcrit
  have hN_pos : 0 < Complex.normSq A := Complex.normSq_pos.mpr hA_ne
  have hp_pos : 0 < ((A + B - C) / A).im := by
    have hM_pos : 0 < max r₀ r₁ := lt_of_lt_of_le hr₀ (le_max_left _ _)
    have hmax_r : r₀ * r₁ - r₂ * R ≤ r₁ * max r₀ r₁ := by
      have hrr : 0 ≤ r₂ * R := mul_nonneg hr₂.le hR
      have hrm : r₀ * r₁ ≤ max r₀ r₁ * r₁ := mul_le_mul_of_nonneg_right (le_max_left _ _) hr₁.le
      linarith
    have h1 : 16 * max r₀ r₁ ^ 2 * δ * Real.sin d₁ ≤
        16 * max r₀ r₁ ^ 2 * δ * (Real.sin d₁ + δ) := by gcongr; linarith
    have h2 : 0 ≤ max 0 (r₂ * (Real.sin d₁ + δ) * r₁ * Real.sin (d₀ - hv)) := le_max_left _ _
    have h3 : (r₀ * r₁ - r₂ * R) * Real.sin d₁ ^ 2 ≤ r₁ * max r₀ r₁ * Real.sin d₁ ^ 2 :=
      mul_le_mul_of_nonneg_right hmax_r (sq_nonneg _)
    have h16_lt : 16 * max r₀ r₁ ^ 2 * δ * Real.sin d₁ < r₁ * max r₀ r₁ * Real.sin d₁ ^ 2 := by
      linarith
    have hpos_f : 0 < max r₀ r₁ * Real.sin d₁ := mul_pos hM_pos hsin_d₁
    have h16_simp : 16 * max r₀ r₁ * δ < r₁ * Real.sin d₁ := by
      have hlt : (16 * max r₀ r₁ * δ) * (max r₀ r₁ * Real.sin d₁) <
          (r₁ * Real.sin d₁) * (max r₀ r₁ * Real.sin d₁) := by linarith
      exact lt_of_mul_lt_mul_right hlt hpos_f.le
    have hA₀ : 0 < R + r₀ := by linarith
    have hZ_neg : (C * star A).im < 0 := by
      have hup := (abs_le.mp hZ_diff).2
      have hlt : (R + r₀) * (16 * max r₀ r₁ * δ) < (R + r₀) * (r₁ * Real.sin d₁) :=
        mul_lt_mul_of_pos_left h16_simp hA₀
      have h1_lt : (R + r₀) * max r₀ r₁ * δ < (R + r₀) * r₁ * Real.sin d₁ := by
        have : 0 ≤ (R + r₀) * max r₀ r₁ * δ := by positivity
        linarith
      linarith
    rw [quadCrit_div_im_eq hU_eq hA_ne]
    exact div_pos (by linarith [mul_pos hr₂ (neg_pos.mpr hU_neg)]) hN_pos
  have hq_neg : quadCritVal A B C < 0 := by
    have hneg_prod : Complex.normSq A ^ 3 * quadCritVal A B C < 0 := by
      rw [hpoly]; exact mul_neg_of_pos_of_neg hr₂ hpoly_neg
    exact ((mul_neg_iff.mp hneg_prod).resolve_right
      (fun h => not_lt_of_gt (pow_pos hN_pos 3) h.1)).2
  exact ⟨hA_ne, hB_ne, hp_pos, hq_neg⟩

private lemma ppmDisc_leftShift3_neg_perm021 {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hprod : p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) <
      p.r₀ * Real.exp (ppmAng0 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re))
    (hd₁hv_pos : 0 < (Real.pi - (ppmAng1 p u).im) - (ppmHv p u).im)
    (hd₁hv_lt : (Real.pi - (ppmAng1 p u).im) - (ppmHv p u).im < Real.pi)
    (hδ_le : (Real.pi - (ppmAng0 p u).im) + |(ppmHv p u).im| ≤ 1 / 2)
    (hcrit : 16 * max (p.r₀ * Real.exp (ppmAng0 p u).re) (p.r₁ * Real.exp (ppmAng1 p u).re) ^ 2 *
        ((Real.pi - (ppmAng0 p u).im) + |(ppmHv p u).im|) *
        (Real.sin (Real.pi - (ppmAng1 p u).im) +
          ((Real.pi - (ppmAng0 p u).im) + |(ppmHv p u).im|)) +
        max 0 (p.r₂ * Real.exp (ppmAng2 p u).re *
          (Real.sin (Real.pi - (ppmAng1 p u).im) +
            ((Real.pi - (ppmAng0 p u).im) + |(ppmHv p u).im|)) *
          (p.r₁ * Real.exp (ppmAng1 p u).re) *
          Real.sin ((Real.pi - (ppmAng0 p u).im) - (ppmHv p u).im)) <
        (p.r₀ * Real.exp (ppmAng0 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re) -
          p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ)) *
        Real.sin (Real.pi - (ppmAng1 p u).im) ^ 2) :
    leftShift3 (-Δ) (ppmDisc p u) ∈ m5D1Domain3 := by
  have hcut := ppmDisc_mem_invariantCutDomain3_closedBall hp hu
  have h0_im := ppmAng0_im_mem_Ioo hp hu
  have h1_im := ppmAng1_im_mem_Ioo hp hu
  have h2_im := ppmAng2_im_mem_Ioo_closedBall hp hu
  have hd₀_pos : 0 < Real.pi - (ppmAng0 p u).im := by
    linarith [h0_im.2, ppmAHi0_lt_pi hp]
  have hd₁_pos : 0 < Real.pi - (ppmAng1 p u).im := by
    linarith [h1_im.2, ppmAHi1_lt_pi hp]
  have hd₁_lt : Real.pi - (ppmAng1 p u).im < Real.pi := by
    linarith [h1_im.1, ppmALo1_pos hp]
  have hd₂_pos : 0 < 2 * Real.pi - (ppmAng2 p u).im := by
    have hmin : 0 < min ((p.e₀ + p.e₁) * Real.pi / 80) ((2 * Real.pi - (p.a₀ + p.a₁)) / 4) :=
      lt_min (by positivity [hp.he₀_pos, hp.he₁_pos, Real.pi_pos])
        (by linarith [hp.ha₀_lt, hp.ha₁_lt])
    linarith [h2_im.2, hmin]
  have hd₂_lt : 2 * Real.pi - (ppmAng2 p u).im < Real.pi := by
    linarith [hp.ha_sum, h2_im.1]
  have hf := ppmDisc_entry_forms (p := p) u
  have hd₂_eq : 2 * Real.pi - (ppmAng2 p u).im =
      (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) - (ppmHv p u).im := hf.2.2.2
  rw [hd₂_eq] at hd₂_pos hd₂_lt
  have hcore := quadCrit_021_core (by linarith [hp.hR_nonneg])
    (mul_pos hp.hr₀_pos (Real.exp_pos _)) (mul_pos hp.hr₁_pos (Real.exp_pos _))
    (mul_pos hp.hr₂_pos (Real.exp_pos _)) hprod hd₀_pos hd₁_pos hd₁_lt hd₂_pos hd₂_lt
    hd₁hv_pos hd₁hv_lt hδ_le hcrit
  let W := leftShift3 (-Δ) (ppmDisc p u)
  have hperm : permInv3 (Equiv.swap 0 1) W = ![W 0, W 2, W 1] := by
    ext k; fin_cases k <;> rfl
  have hW0 : W 0 = ((p.R + Δ : ℝ) : ℂ) +
      ((p.r₀ * Real.exp (ppmAng0 p u).re : ℝ) : ℂ) *
        Complex.exp (-(((Real.pi - (ppmAng0 p u).im : ℝ) : ℂ) * Complex.I)) := by
    dsimp [W, leftShift3]; rw [hf.1]; push_cast; ring
  have hW1 : W 1 = ((p.R + Δ : ℝ) : ℂ) +
      ((p.r₁ * Real.exp (ppmAng1 p u).re : ℝ) : ℂ) *
        Complex.exp (-(((Real.pi - (ppmAng1 p u).im : ℝ) : ℂ) * Complex.I)) := by
    dsimp [W, leftShift3]; rw [hf.2.1]; push_cast; ring
  have hW2 : W 2 = -((p.r₂ * Real.exp (ppmAng2 p u).re : ℝ) : ℂ) *
      Complex.exp (-((((Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) -
        (ppmHv p u).im : ℝ) : ℂ) * Complex.I)) := by
    dsimp [W, leftShift3]; rw [hf.2.2.1, ← hd₂_eq]
  have him0 : (W 0).im < 0 := by dsimp [W, leftShift3]; simp [hcut.1]
  have h2_pos : 0 < (W 2).im := by dsimp [W, leftShift3]; exact hcut.2.2.1
  refine mem_m5D1Domain3_of_invariantPermutedTube3 ?_
  refine mem_invariantPermutedTube3_of_perm_quadCrit (Equiv.swap 0 1) ?_ ?_ ?_ ?_
  · rw [hperm]; exact him0
  · rw [hperm]; exact h2_pos
  · rw [hperm]; dsimp; rw [hW0, hW1, hW2]; exact hcore.2.2.1
  · rw [hperm]; dsimp; rw [hW0, hW1, hW2]; exact hcore.2.2.2

private lemma ppmDisc_leftShift3_neg_perm120 {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hprod : p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) <
      p.r₁ * Real.exp (ppmAng1 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re))
    (hd₀hv_pos : 0 < (Real.pi - (ppmAng0 p u).im) - (ppmHv p u).im)
    (hd₀hv_lt : (Real.pi - (ppmAng0 p u).im) - (ppmHv p u).im < Real.pi)
    (hδ_le : (Real.pi - (ppmAng1 p u).im) + |(ppmHv p u).im| ≤ 1 / 2)
    (hcrit : 16 * max (p.r₁ * Real.exp (ppmAng1 p u).re) (p.r₀ * Real.exp (ppmAng0 p u).re) ^ 2 *
        ((Real.pi - (ppmAng1 p u).im) + |(ppmHv p u).im|) *
        (Real.sin (Real.pi - (ppmAng0 p u).im) +
          ((Real.pi - (ppmAng1 p u).im) + |(ppmHv p u).im|)) +
        max 0 (p.r₂ * Real.exp (ppmAng2 p u).re *
          (Real.sin (Real.pi - (ppmAng0 p u).im) +
            ((Real.pi - (ppmAng1 p u).im) + |(ppmHv p u).im|)) *
          (p.r₀ * Real.exp (ppmAng0 p u).re) *
          Real.sin ((Real.pi - (ppmAng1 p u).im) - (ppmHv p u).im)) <
        (p.r₁ * Real.exp (ppmAng1 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re) -
          p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ)) *
        Real.sin (Real.pi - (ppmAng0 p u).im) ^ 2) :
    leftShift3 (-Δ) (ppmDisc p u) ∈ m5D1Domain3 := by
  have hcut := ppmDisc_mem_invariantCutDomain3_closedBall hp hu
  have h0_im := ppmAng0_im_mem_Ioo hp hu
  have h1_im := ppmAng1_im_mem_Ioo hp hu
  have h2_im := ppmAng2_im_mem_Ioo_closedBall hp hu
  have hd₁_pos : 0 < Real.pi - (ppmAng1 p u).im := by
    linarith [h1_im.2, ppmAHi1_lt_pi hp]
  have hd₀_pos : 0 < Real.pi - (ppmAng0 p u).im := by
    linarith [h0_im.2, ppmAHi0_lt_pi hp]
  have hd₀_lt : Real.pi - (ppmAng0 p u).im < Real.pi := by
    linarith [h0_im.1, ppmALo0_pos hp]
  have hd₂_pos : 0 < 2 * Real.pi - (ppmAng2 p u).im := by
    have hmin : 0 < min ((p.e₀ + p.e₁) * Real.pi / 80) ((2 * Real.pi - (p.a₀ + p.a₁)) / 4) :=
      lt_min (by positivity [hp.he₀_pos, hp.he₁_pos, Real.pi_pos])
        (by linarith [hp.ha₀_lt, hp.ha₁_lt])
    linarith [h2_im.2, hmin]
  have hd₂_lt : 2 * Real.pi - (ppmAng2 p u).im < Real.pi := by
    linarith [hp.ha_sum, h2_im.1]
  have hf := ppmDisc_entry_forms (p := p) u
  have hd₂_eq : 2 * Real.pi - (ppmAng2 p u).im =
      (Real.pi - (ppmAng1 p u).im) + (Real.pi - (ppmAng0 p u).im) - (ppmHv p u).im := by
    linarith [hf.2.2.2]
  rw [hd₂_eq] at hd₂_pos hd₂_lt
  have hcore := quadCrit_021_core (by linarith [hp.hR_nonneg])
    (mul_pos hp.hr₁_pos (Real.exp_pos _)) (mul_pos hp.hr₀_pos (Real.exp_pos _))
    (mul_pos hp.hr₂_pos (Real.exp_pos _)) hprod hd₁_pos hd₀_pos hd₀_lt hd₂_pos hd₂_lt
    hd₀hv_pos hd₀hv_lt hδ_le hcrit
  let W := leftShift3 (-Δ) (ppmDisc p u)
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hperm : permInv3 τ W = ![W 1, W 2, W 0] := by
    ext k; fin_cases k <;> rfl
  have hW0 : W 0 = ((p.R + Δ : ℝ) : ℂ) +
      ((p.r₀ * Real.exp (ppmAng0 p u).re : ℝ) : ℂ) *
        Complex.exp (-(((Real.pi - (ppmAng0 p u).im : ℝ) : ℂ) * Complex.I)) := by
    dsimp [W, leftShift3]; rw [hf.1]; push_cast; ring
  have hW1 : W 1 = ((p.R + Δ : ℝ) : ℂ) +
      ((p.r₁ * Real.exp (ppmAng1 p u).re : ℝ) : ℂ) *
        Complex.exp (-(((Real.pi - (ppmAng1 p u).im : ℝ) : ℂ) * Complex.I)) := by
    dsimp [W, leftShift3]; rw [hf.2.1]; push_cast; ring
  have hW2 : W 2 = -((p.r₂ * Real.exp (ppmAng2 p u).re : ℝ) : ℂ) *
      Complex.exp (-((((Real.pi - (ppmAng1 p u).im) + (Real.pi - (ppmAng0 p u).im) -
        (ppmHv p u).im : ℝ) : ℂ) * Complex.I)) := by
    dsimp [W, leftShift3]; rw [hf.2.2.1, ← hd₂_eq]
  have him1 : (W 1).im < 0 := by dsimp [W, leftShift3]; simp [hcut.2.1]
  have h2_pos : 0 < (W 2).im := by dsimp [W, leftShift3]; exact hcut.2.2.1
  refine mem_m5D1Domain3_of_invariantPermutedTube3 ?_
  refine mem_invariantPermutedTube3_of_perm_quadCrit τ ?_ ?_ ?_ ?_
  · rw [hperm]; exact him1
  · rw [hperm]; exact h2_pos
  · rw [hperm]; dsimp; rw [hW1, hW0, hW2]; exact hcore.2.2.1
  · rw [hperm]; dsimp; rw [hW1, hW0, hW2]; exact hcore.2.2.2

lemma sin_ge_two_div_pi_mul_min {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    2 / Real.pi * min x (Real.pi - x) ≤ Real.sin x := by
  by_cases hx : x ≤ Real.pi / 2
  · rw [min_eq_left (by linarith)]
    exact Real.mul_le_sin hx0 hx
  · push Not at hx
    rw [min_eq_right (by linarith), ← Real.sin_pi_sub]
    exact Real.mul_le_sin (by linarith) (by linarith)

lemma exists_ppmValid_of_e0_e1 {R r₀ r₁ r₂ a₀ a₁ ov e₀ e₁ : ℝ}
    (hR : 0 ≤ R) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₂_le : r₂ * R ≤ r₀ * r₁)
    (ha₀ : a₀ ∈ Set.Ioo 0 Real.pi) (ha₁ : a₁ ∈ Set.Ioo 0 Real.pi) (ha_sum : Real.pi < a₀ + a₁)
    (hov_pos : 0 < ov) (hov_lt : ov < 1 / 20)
    (hov_sum : 4 * ov * Real.pi < (a₀ + a₁ - Real.pi) / 2)
    (hov_gap : 2 * ov ≤ (9 / 20 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) /
      (2 * Real.pi - (a₀ + a₁)))
    (he₀_pos : 0 < e₀) (he₁_pos : 0 < e₁) (he_sum_small : e₀ + e₁ ≤ 1 / 8)
    (he₀_half : e₀ * Real.pi ≤ (Real.pi - a₀) / 2)
    (he₁_half : e₁ * Real.pi ≤ (Real.pi - a₁) / 2) :
    ∃ ρ : ℝ, ∃ K : ℕ,
      let p : PPMDiscParams := ⟨R, r₀, r₁, r₂, a₀, a₁, ov, e₀, e₁, ρ, ov / 10, K⟩
      PPMValid p ∧ ppmErr p ≤ min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100) := by
  have hE_pos : 0 < 2 * Real.pi - (a₀ + a₁) := by linarith [ha₀.2, ha₁.2]
  have hS_pos : 0 < Real.sin (Real.pi * (ov / 10)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  let τ : ℝ := min
    (min ((a₀ + a₁ - Real.pi) / 8) ((e₀ + e₁) * Real.pi / 80))
    (min ((2 * Real.pi - (a₀ + a₁)) / 4) (min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100))) / 3
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    positivity [ha_sum, Real.pi_pos]
  let ε : ℝ := min (1 / 4 : ℝ) (Real.sin (Real.pi * (ov / 10)) * τ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  let ρ : ℝ := 1 - ε
  let K : ℕ := Nat.ceil (3 * |Real.log (1 - ρ)|) + 3
  refine ⟨ρ, K, ?_⟩
  intro p
  have hρ_lo : 1 / 2 < ρ := by dsimp [ρ]; linarith
  have hρ_hi : ρ < 1 := by dsimp [ρ]; linarith
  have he₀_lt : e₀ * Real.pi < Real.pi - a₀ := by linarith [ha₀.2]
  have he₁_lt : e₁ * Real.pi < Real.pi - a₁ := by linarith [ha₁.2]
  have hov1_pos : 0 < 1 - 2 * ov := by linarith
  have hAHi0_gt : (Real.pi - a₀) / 2 ≤ ppmAHi0 p - a₀ := by
    dsimp [p, ppmAHi0]; linarith
  have hAHi1_gt : (Real.pi - a₁) / 2 ≤ ppmAHi1 p - a₁ := by
    dsimp [p, ppmAHi1]; linarith
  have hden_eq : ppmAHi0 p - ppmALo0 p =
      (ppmAHi0 p + ppmAHi1 p - a₀ - a₁) / (1 - 2 * ov) := by
    have h1 : (1 - 2 * ov) * (ppmAHi0 p - ppmALo0 p) =
        ppmAHi0 p + ppmAHi1 p - a₀ - a₁ := by
      have hs : (1 - 2 * ov) * ppmASum p =
          a₀ + a₁ - 2 * ov * (ppmAHi0 p + ppmAHi1 p) := by
        have hsdef : ppmASum p =
            (a₀ + a₁ - 2 * ov * (ppmAHi0 p + ppmAHi1 p)) / (1 - 2 * ov) := by
          dsimp [p, ppmASum]
        rw [hsdef, mul_div_cancel₀ _ hov1_pos.ne']
      have hlo : ppmALo0 p = ppmASum p - ppmAHi1 p := rfl
      rw [hlo]; linarith only [hs]
    exact eq_div_of_mul_eq hov1_pos.ne' (by rw [mul_comm, h1])
  have hden_pos : 0 < ppmAHi0 p - ppmALo0 p := by
    rw [hden_eq]; exact div_pos (by linarith [ha₀.2, ha₁.2]) hov1_pos
  have hden_lt : ppmAHi0 p - ppmALo0 p < (10 / 9 : ℝ) * (2 * Real.pi - (a₀ + a₁)) := by
    rw [hden_eq, div_lt_iff₀ hov1_pos]
    have hnum_lt : ppmAHi0 p + ppmAHi1 p - a₀ - a₁ < 2 * Real.pi - (a₀ + a₁) := by
      dsimp [p, ppmAHi0, ppmAHi1]
      linarith [mul_pos he₀_pos Real.pi_pos, mul_pos he₁_pos Real.pi_pos]
    have h910 : (9 / 10 : ℝ) < 1 - 2 * ov := by linarith
    calc ppmAHi0 p + ppmAHi1 p - a₀ - a₁ < 2 * Real.pi - (a₀ + a₁) := hnum_lt
      _ = (10 / 9 : ℝ) * (2 * Real.pi - (a₀ + a₁)) * (9 / 10 : ℝ) := by ring
      _ < (10 / 9 : ℝ) * (2 * Real.pi - (a₀ + a₁)) * (1 - 2 * ov) := by gcongr
  have hgap_ok : 2 * ov < min (ppmFLo1 p) (1 - ppmFHi0 p) := by
    have hf0 : 1 - ppmFHi0 p = (ppmAHi0 p - a₀) / (ppmAHi0 p - ppmALo0 p) := by
      have hdef : ppmFHi0 p = (a₀ - ppmALo0 p) / (ppmAHi0 p - ppmALo0 p) := rfl
      rw [hdef, one_sub_div hden_pos.ne']; congr 1; ring
    have hf1 : ppmFLo1 p = (ppmAHi1 p - a₁) / (ppmAHi0 p - ppmALo0 p) := by
      have heq := (ppmAHi_sub_ppmALo_eq p).1
      dsimp [ppmFLo1] at heq ⊢; rw [← heq]
    have h0_gt : (9 / 20 : ℝ) * (Real.pi - a₀) / (2 * Real.pi - (a₀ + a₁)) <
        1 - ppmFHi0 p := by
      rw [hf0, lt_div_iff₀ hden_pos]
      have hpos : 0 < (9 / 20 : ℝ) * (Real.pi - a₀) / (2 * Real.pi - (a₀ + a₁)) :=
        div_pos (mul_pos (by norm_num) (by linarith [ha₀.2])) hE_pos
      have h1 : (9 / 20 : ℝ) * (Real.pi - a₀) / (2 * Real.pi - (a₀ + a₁)) *
          (ppmAHi0 p - ppmALo0 p) <
          (9 / 20 : ℝ) * (Real.pi - a₀) / (2 * Real.pi - (a₀ + a₁)) *
            ((10 / 9 : ℝ) * (2 * Real.pi - (a₀ + a₁))) :=
        mul_lt_mul_of_pos_left hden_lt hpos
      have h2 : (9 / 20 : ℝ) * (Real.pi - a₀) / (2 * Real.pi - (a₀ + a₁)) *
          ((10 / 9 : ℝ) * (2 * Real.pi - (a₀ + a₁))) = (Real.pi - a₀) / 2 := by
        rw [show (9 / 20 : ℝ) * (Real.pi - a₀) / (2 * Real.pi - (a₀ + a₁)) *
              ((10 / 9 : ℝ) * (2 * Real.pi - (a₀ + a₁))) =
            ((Real.pi - a₀) / 2) *
              ((2 * Real.pi - (a₀ + a₁)) / (2 * Real.pi - (a₀ + a₁))) from by ring,
          div_self hE_pos.ne', mul_one]
      linarith
    have h1_gt : (9 / 20 : ℝ) * (Real.pi - a₁) / (2 * Real.pi - (a₀ + a₁)) <
        ppmFLo1 p := by
      rw [hf1, lt_div_iff₀ hden_pos]
      have hpos : 0 < (9 / 20 : ℝ) * (Real.pi - a₁) / (2 * Real.pi - (a₀ + a₁)) :=
        div_pos (mul_pos (by norm_num) (by linarith [ha₁.2])) hE_pos
      have h1 : (9 / 20 : ℝ) * (Real.pi - a₁) / (2 * Real.pi - (a₀ + a₁)) *
          (ppmAHi0 p - ppmALo0 p) <
          (9 / 20 : ℝ) * (Real.pi - a₁) / (2 * Real.pi - (a₀ + a₁)) *
            ((10 / 9 : ℝ) * (2 * Real.pi - (a₀ + a₁))) :=
        mul_lt_mul_of_pos_left hden_lt hpos
      have h2 : (9 / 20 : ℝ) * (Real.pi - a₁) / (2 * Real.pi - (a₀ + a₁)) *
          ((10 / 9 : ℝ) * (2 * Real.pi - (a₀ + a₁))) = (Real.pi - a₁) / 2 := by
        rw [show (9 / 20 : ℝ) * (Real.pi - a₁) / (2 * Real.pi - (a₀ + a₁)) *
              ((10 / 9 : ℝ) * (2 * Real.pi - (a₀ + a₁))) =
            ((Real.pi - a₁) / 2) *
              ((2 * Real.pi - (a₀ + a₁)) / (2 * Real.pi - (a₀ + a₁))) from by ring,
          div_self hE_pos.ne', mul_one]
      linarith
    refine lt_min ?_ ?_
    · exact lt_of_le_of_lt (le_trans hov_gap (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hE_pos.le)) h1_gt
    · exact lt_of_le_of_lt (le_trans hov_gap (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hE_pos.le)) h0_gt
  have herr_lt : ppmErr p < τ := by
    dsimp [p, ppmErr]
    have h1m : 1 - ρ = ε := by dsimp [ρ]; ring
    have h1p : (3 / 2 : ℝ) < 1 + ρ := by dsimp [ρ]; linarith
    have hdiv : (1 - ρ) / (1 + ρ) < ε := by
      rw [h1m]
      exact div_lt_self hε_pos (by linarith)
    have h2div : 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * (ov / 10)) <
        2 * ε / Real.sin (Real.pi * (ov / 10)) :=
      div_lt_div_of_pos_right (by linarith) hS_pos
    have hε_bound : 2 * ε / Real.sin (Real.pi * (ov / 10)) ≤ τ / 2 := by
      have h1 : ε ≤ Real.sin (Real.pi * (ov / 10)) * τ / 4 := min_le_right _ _
      rw [div_le_iff₀ hS_pos]
      linarith
    linarith
  have herr_nn : 0 ≤ ppmErr p := by
    dsimp [p, ppmErr]
    have h1ρ : 0 ≤ 1 - ρ := by linarith
    have h2ρ : 0 < 1 + ρ := by linarith
    positivity
  have hC_lt1 : ppmC p < 1 := by
    have hA0_lt : ppmAHi0 p < Real.pi := by
      have heq : ppmAHi0 p = Real.pi - e₀ * Real.pi := by dsimp [p, ppmAHi0]; ring
      linarith only [heq, mul_pos he₀_pos Real.pi_pos]
    have hA1_lt : ppmAHi1 p < Real.pi := by
      have heq : ppmAHi1 p = Real.pi - e₁ * Real.pi := by dsimp [p, ppmAHi1]; ring
      linarith only [heq, mul_pos he₁_pos Real.pi_pos]
    have hsum_ge : a₀ + a₁ - 4 * ov * Real.pi ≤ ppmASum p := by
      have heq : ppmASum p = (a₀ + a₁ - 2 * ov * (ppmAHi0 p + ppmAHi1 p)) / (1 - 2 * ov) := by
        dsimp [p, ppmASum]
      rw [heq, le_div_iff₀ hov1_pos]
      have h2 : 2 * ov * (ppmAHi0 p + ppmAHi1 p) ≤ 2 * ov * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left (by linarith only [hA0_lt, hA1_lt]) (by linarith only [hov_pos])
      have h4 : 0 ≤ 2 * ov * (a₀ + a₁ - 4 * ov * Real.pi) :=
        mul_nonneg (by linarith only [hov_pos]) (by linarith only [ha_sum, hov_sum, Real.pi_pos])
      linarith only [h2, h4]
    have hLo0_pos : 0 < ppmALo0 p := by
      have heq : ppmALo0 p = ppmASum p - ppmAHi1 p := rfl
      linarith only [heq, hsum_ge, hA1_lt, ha_sum, hov_sum]
    have hCeq : ppmC p = (ppmAHi0 p - ppmALo0 p) / Real.pi := rfl
    rw [hCeq, div_lt_one Real.pi_pos]
    linarith only [hA0_lt, hLo0_pos]
  have hcoef_lt3 : 2 * ppmC p + 2 * ppmCH p < 3 := by
    have hCH : ppmCH p ≤ 1 / 4 := by dsimp [p, ppmCH]; linarith
    linarith
  have hprod_lt : (2 * ppmC p + 2 * ppmCH p) * ppmErr p < 3 * τ := by
    rcases eq_or_lt_of_le herr_nn with heq | hpos
    · rw [← heq, mul_zero]; positivity
    · exact lt_trans (mul_lt_mul_of_pos_right hcoef_lt3 hpos) (by linarith)
  have herr_small : (2 * ppmC p + 2 * ppmCH p) * ppmErr p <
      min ((a₀ + a₁ - Real.pi) / 8) ((e₀ + e₁) * Real.pi / 80) := by
    refine lt_of_lt_of_le hprod_lt ?_
    dsimp [τ]; linarith [min_le_left ((a₀ + a₁ - Real.pi) / 8) ((e₀ + e₁) * Real.pi / 80),
      min_le_left (min ((a₀ + a₁ - Real.pi) / 8) ((e₀ + e₁) * Real.pi / 80))
        (min ((2 * Real.pi - (a₀ + a₁)) / 4) (min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100)))]
  have herr_sum : (2 * ppmC p + 2 * ppmCH p) * ppmErr p <
      (2 * Real.pi - (a₀ + a₁)) / 4 := by
    refine lt_of_lt_of_le hprod_lt ?_
    dsimp [τ]
    have hm1 := min_le_right (min ((a₀ + a₁ - Real.pi) / 8) ((e₀ + e₁) * Real.pi / 80))
      (min ((2 * Real.pi - (a₀ + a₁)) / 4) (min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100)))
    have hm2 := min_le_left ((2 * Real.pi - (a₀ + a₁)) / 4)
      (min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100))
    linarith
  have herr_tight : ppmErr p ≤ min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100) := by
    refine le_trans herr_lt.le ?_
    dsimp [τ]
    have hm1 := min_le_right (min ((a₀ + a₁ - Real.pi) / 8) ((e₀ + e₁) * Real.pi / 80))
      (min ((2 * Real.pi - (a₀ + a₁)) / 4) (min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100)))
    have hm2 := min_le_right ((2 * Real.pi - (a₀ + a₁)) / 4)
      (min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100))
    have hmin_nn : 0 ≤ min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100) :=
      le_min (by positivity) (by positivity)
    linarith [hm1, hm2, hmin_nn]
  refine ⟨⟨hR, hr₀, hr₁, hr₂, hr₂_le, ha₀.1, ha₀.2, ha₁.1, ha₁.2, ha_sum,
    he₀_pos, he₁_pos, he_sum_small, he₀_lt, he₁_lt, hov_pos, hov_lt, hov_sum, hgap_ok,
    by positivity, le_rfl, show p.w_sm ≤ 1 / 2 by change ov / 10 ≤ 1 / 2; linarith only [hov_lt],
    hρ_lo, hρ_hi, Nat.le_add_left 3 _,
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 3),
    herr_small, herr_sum⟩, herr_tight⟩

lemma ppmDisc_re_exp_bounds {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) (Δ : ℝ) :
    Real.exp (-ppmC p * ppmBRe p) ≤ Real.exp (ppmAng0 p u).re ∧
    Real.exp (ppmAng0 p u).re ≤ Real.exp (ppmC p * ppmBRe p) ∧
    Real.exp (-ppmC p * ppmBRe p) ≤ Real.exp (ppmAng1 p u).re ∧
    Real.exp (ppmAng1 p u).re ≤ Real.exp (ppmC p * ppmBRe p) ∧
    Real.exp (-2 * ppmCH p * ppmBRe p) ≤ Real.exp (ppmHv p u).re ∧
    Real.exp (ppmHv p u).re ≤ Real.exp (2 * ppmCH p * ppmBRe p) ∧
    p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) =
      Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
        (p.r₂ * Real.exp (ppmHv p u).re * (p.R + Δ)) := by
  obtain ⟨h0, h1, h2⟩ := ppmAng_re_abs_le hp hu
  obtain ⟨h0lo, h0hi⟩ := abs_le.mp h0
  obtain ⟨h1lo, h1hi⟩ := abs_le.mp h1
  obtain ⟨h2lo, h2hi⟩ := abs_le.mp h2
  refine ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr h0hi,
    Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr h1hi,
    Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr h2hi, ?_⟩
  have hre : (ppmAng2 p u).re = (ppmAng0 p u).re + (ppmAng1 p u).re + (ppmHv p u).re := rfl
  rw [hre, Real.exp_add, Real.exp_add]
  ring

lemma ppmHv_abs_im_le_closedBall {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    |(ppmHv p u).im| ≤ 2 * (p.e₀ + p.e₁) * Real.pi := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have ha1 := arcLogSafe_im_mem_Ioo_closedBall (a := -p.ov / 2) (b := 3 * p.ov / 2)
    hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hov_lt, hp.hw_le])
    hρ0 hp.hρ_hi hu
  have ha2 := arcLogSafe_im_mem_Ioo_closedBall
    (a := ppmFHi0 p - 3 * p.ov / 2) (b := ppmFHi0 p + p.ov / 2)
    hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hov_lt, hp.hw_le])
    hρ0 hp.hρ_hi hu
  have hge := ppmHv_im_ge_closedBall hp hu
  have hCH : 0 < ppmCH p := by dsimp [ppmCH]; linarith [hp.he₀_pos, hp.he₁_pos]
  have hle : (ppmHv p u).im ≤ 2 * Real.pi * ppmCH p := by
    rw [ppmHv_im_eq]
    have h4ov : 0 ≤ 4 * p.ov * Real.pi := by nlinarith [hp.hov_pos, Real.pi_pos]
    have hsum : (arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u).im +
        (arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2) p.ρ p.w_sm p.K u).im -
        4 * p.ov * Real.pi ≤ 2 * Real.pi := by linarith [ha1.2, ha2.2]
    nlinarith
  have hCH_eq : ppmCH p = (39 / 40 : ℝ) * (p.e₀ + p.e₁) := rfl
  have hpi_nn : 0 ≤ (p.e₀ + p.e₁) * Real.pi := by
    nlinarith [hp.he₀_pos, hp.he₁_pos, Real.pi_pos]
  rw [abs_le]
  constructor
  · have h4 : 4 * p.ov ≤ 1 / 5 := by linarith [hp.hov_lt]
    nlinarith [hge, hp.hov_pos, Real.pi_pos, hp.he₀_pos, hp.he₁_pos]
  · nlinarith [hle]

lemma arg_neg_add_cexp_neg_sub_le {r d c : ℝ} (hr : 0 < r) (hd0 : 0 < d)
    (hd2 : d ≤ Real.pi / 2) (hc : 0 ≤ c) :
    0 ≤ (-((c : ℂ) + (r : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)))).arg - (Real.pi - d) ∧
    (-((c : ℂ) + (r : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)))).arg - (Real.pi - d) ≤
      (Real.pi / 2) * (c / r) * d := by
  let w : ℂ := -((c : ℂ) + (r : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)))
  let ξ : ℂ := ((r + c * Real.cos d : ℝ) : ℂ) + ((c * Real.sin d : ℝ) : ℂ) * Complex.I
  have hcos_nn : 0 ≤ Real.cos d := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hd2⟩
  have hsin_pos : 0 < Real.sin d := Real.sin_pos_of_pos_of_lt_pi hd0 (by linarith [Real.pi_pos])
  have hre_ξ : 0 < ξ.re := by
    have heq : ξ.re = r + c * Real.cos d := by
      dsimp [ξ]
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    nlinarith
  have him_ξ : 0 ≤ ξ.im := by
    have heq : ξ.im = c * Real.sin d := by
      dsimp [ξ]
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [heq]
    exact mul_nonneg hc hsin_pos.le
  have hξ_ne : ξ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre_ξ; exact lt_irrefl 0 hre_ξ
  have hnorm_ge : r ≤ ‖ξ‖ := by
    have hre_eq : ξ.re = r + c * Real.cos d := by
      dsimp [ξ]
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have h1 : r ≤ ξ.re := by rw [hre_eq]; linarith [mul_nonneg hc hcos_nn]
    exact h1.trans (Complex.re_le_norm ξ)
  have harg_lo : 0 ≤ ξ.arg := Complex.arg_nonneg_iff.mpr him_ξ
  have harg_hi : ξ.arg < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_ξ)
  have hw_eq : w = ξ * Complex.exp (((Real.pi - d : ℝ) : ℂ) * Complex.I) := by
    have hc1 : (Complex.exp (-((d : ℂ) * Complex.I))).re = Real.cos d := by
      rw [show -((d : ℂ) * Complex.I) = ((-d : ℝ) : ℂ) * Complex.I from by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hs1 : (Complex.exp (-((d : ℂ) * Complex.I))).im = -Real.sin d := by
      rw [show -((d : ℂ) * Complex.I) = ((-d : ℝ) : ℂ) * Complex.I from by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have hc2 : (Complex.exp (((Real.pi - d : ℝ) : ℂ) * Complex.I)).re = -Real.cos d := by
      rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]
    have hs2 : (Complex.exp (((Real.pi - d : ℝ) : ℂ) * Complex.I)).im = Real.sin d := by
      rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]
    have hξre : ξ.re = r + c * Real.cos d := by
      dsimp [ξ]
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hξim : ξ.im = c * Real.sin d := by
      dsimp [ξ]
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hsc : Real.sin d ^ 2 + Real.cos d ^ 2 = 1 := Real.sin_sq_add_cos_sq d
    apply Complex.ext
    · rw [Complex.mul_re, hξre, hξim, hc2, hs2]
      dsimp [w]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hc1, hs1]
      nlinarith
    · rw [Complex.mul_im, hξre, hξim, hc2, hs2]
      dsimp [w]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hc1, hs1]
      ring
  have hw_im_pos : 0 < w.im := by
    have hs1 : (Complex.exp (-((d : ℂ) * Complex.I))).im = -Real.sin d := by
      rw [show -((d : ℂ) * Complex.I) = ((-d : ℝ) : ℂ) * Complex.I from by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have h1 : w.im = r * Real.sin d := by
      dsimp [w]
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hs1]
      ring
    rw [h1]; exact mul_pos hr hsin_pos
  have hw_polar : w = (‖ξ‖ : ℂ) * Complex.exp (((ξ.arg + (Real.pi - d) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hw_eq, ← Complex.norm_mul_exp_arg_mul_I ξ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hsum_lt_pi : ξ.arg + (Real.pi - d) < Real.pi := by
    by_contra hge
    push Not at hge
    have hsin_le : Real.sin (ξ.arg + (Real.pi - d)) ≤ 0 := by
      have hsub_nn : 0 ≤ ξ.arg + (Real.pi - d) - Real.pi := by linarith
      have hsub_le : ξ.arg + (Real.pi - d) - Real.pi ≤ Real.pi := by linarith
      have hpos : 0 ≤ Real.sin (ξ.arg + (Real.pi - d) - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hsub_nn hsub_le
      rw [Real.sin_sub_pi] at hpos
      linarith
    have him' : w.im = ‖ξ‖ * Real.sin (ξ.arg + (Real.pi - d)) := by
      rw [hw_polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
      ring
    nlinarith [norm_nonneg ξ]
  have hexp_arg : (Complex.exp (((ξ.arg + (Real.pi - d) : ℝ) : ℂ) * Complex.I)).arg =
      ξ.arg + (Real.pi - d) := by
    rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, hsum_lt_pi.le⟩
  have hw_arg : w.arg = ξ.arg + (Real.pi - d) := by
    have hIoc : (Complex.ofReal ‖ξ‖).arg +
        (Complex.exp (((ξ.arg + (Real.pi - d) : ℝ) : ℂ) * Complex.I)).arg ∈
        Set.Ioc (-Real.pi) Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _), zero_add, hexp_arg]
      exact ⟨by linarith, hsum_lt_pi.le⟩
    rw [hw_polar, Complex.arg_mul (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hξ_ne).ne')
        (Complex.exp_ne_zero _) hIoc,
      Complex.arg_ofReal_of_nonneg (norm_nonneg _), zero_add, hexp_arg]
  have hsub : w.arg - (Real.pi - d) = ξ.arg := by linarith
  rw [hsub]
  refine ⟨harg_lo, ?_⟩
  have h2pi : 2 / Real.pi * ξ.arg ≤ Real.sin ξ.arg := Real.mul_le_sin harg_lo harg_hi.le
  have hsin_arg : Real.sin ξ.arg = c * Real.sin d / ‖ξ‖ := by
    have hξim : ξ.im = c * Real.sin d := by
      dsimp [ξ]
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.sin_arg, hξim]
  have hsin_d : Real.sin d ≤ d := Real.sin_le hd0.le
  have hsin_bound : Real.sin ξ.arg ≤ c / r * d := by
    rw [hsin_arg]
    have h1 : c * Real.sin d / ‖ξ‖ ≤ c * Real.sin d / r :=
      div_le_div_of_nonneg_left (mul_nonneg hc hsin_pos.le) hr hnorm_ge
    have h2 : c * Real.sin d / r ≤ c * d / r :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsin_d hc) hr.le
    linarith [show c * d / r = c / r * d from by ring]
  have h_le : 2 / Real.pi * ξ.arg ≤ c / r * d := le_trans h2pi hsin_bound
  have hpi2 : 0 < Real.pi / 2 := half_pos Real.pi_pos
  calc ξ.arg = (Real.pi / 2) * (2 / Real.pi * ξ.arg) := by field_simp [Real.pi_ne_zero]
    _ ≤ (Real.pi / 2) * (c / r * d) := mul_le_mul_of_nonneg_left h_le hpi2.le
    _ = (Real.pi / 2) * (c / r) * d := by ring

private lemma ppmASum_le_two_pi_sub {p : PPMDiscParams} (hp : PPMValid p) :
    ppmASum p ≤ 2 * Real.pi - (2 * Real.pi - (p.a₀ + p.a₁)) / 2 := by
  have hov1_pos : 0 < 1 - 2 * p.ov := by linarith [hp.hov_lt]
  have he2 : (p.e₀ + p.e₁) * Real.pi < 2 * Real.pi - (p.a₀ + p.a₁) := by
    linarith [hp.he₀_lt, hp.he₁_lt]
  have h4ov : 2 * p.ov ≤ 1 / 10 := by linarith [hp.hov_lt]
  have hsub : 0 < 2 * Real.pi - (p.a₀ + p.a₁) := by linarith [hp.ha₀_lt, hp.ha₁_lt]
  have h2e : 2 * p.ov * ((p.e₀ + p.e₁) * Real.pi) ≤ (2 * Real.pi - (p.a₀ + p.a₁)) / 10 := by
    have hmul := mul_le_mul_of_nonneg_left he2.le (by linarith [hp.hov_pos] : 0 ≤ 2 * p.ov)
    have h10 : 2 * p.ov * (2 * Real.pi - (p.a₀ + p.a₁)) ≤
        (1 / 10 : ℝ) * (2 * Real.pi - (p.a₀ + p.a₁)) :=
      mul_le_mul_of_nonneg_right h4ov hsub.le
    linarith
  have hdiff : 2 * Real.pi - ppmASum p =
      (2 * Real.pi - (p.a₀ + p.a₁) - 2 * p.ov * ((p.e₀ + p.e₁) * Real.pi)) / (1 - 2 * p.ov) := by
    dsimp [ppmASum, ppmAHi0, ppmAHi1]
    field_simp [hov1_pos.ne']
    ring
  have hge_half : (2 * Real.pi - (p.a₀ + p.a₁)) / 2 ≤ 2 * Real.pi - ppmASum p := by
    rw [hdiff, le_div_iff₀ hov1_pos]
    nlinarith [hp.hov_pos, hp.hov_lt]
  linarith

private lemma ppmErr_lt_pi_div_40 {p : PPMDiscParams} (hp : PPMValid p) :
    ppmErr p < Real.pi / 40 := by
  have herr_m := hp.herr_small
  have herr_2 : (2 * ppmC p + 2 * ppmCH p) * ppmErr p < (p.e₀ + p.e₁) * Real.pi / 80 :=
    lt_of_lt_of_le herr_m (min_le_right _ _)
  have hC_pos : 0 < ppmC p := ppmC_pos hp
  have herr_nn : 0 ≤ ppmErr p := by
    dsimp [ppmErr]
    have hsin : 0 < Real.sin (Real.pi * (p.ov / 10)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hp.hov_pos])
        (by nlinarith [Real.pi_pos, hp.hov_lt])
    have h1ρ : 0 < 1 - p.ρ := by linarith [hp.hρ_hi]
    have h2ρ : 0 < 1 + p.ρ := by linarith [hp.hρ_lo]
    positivity
  have hCH_eq : ppmCH p = (39 / 40 : ℝ) * (p.e₀ + p.e₁) := rfl
  have hmul : 2 * ppmCH p * ppmErr p < (p.e₀ + p.e₁) * Real.pi / 80 := by nlinarith
  have hes : 0 < p.e₀ + p.e₁ := by linarith [hp.he₀_pos, hp.he₁_pos]
  nlinarith

private lemma ppmAng0_add_ppmAng1_im_ge {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ppmASum p - ppmC p * ppmErr p ≤
      (ppmAng0 p (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im +
      (ppmAng1 p (Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))).im := by
  let u := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
  have h0_cb := ppmAng0_im_mem_Ioo hp hu_cb
  have h1_cb := ppmAng1_im_mem_Ioo hp hu_cb
  by_cases h1 : t ≤ p.ov / 5
  · have := ppmAng1_im_ge_plateau hp (Or.inl ⟨ht.1, by linarith [hp.hov_pos]⟩)
    dsimp [ppmALo0] at h0_cb
    linarith [h0_cb.1]
  · push Not at h1
    by_cases h2 : t ≤ ppmFHi0 p - p.ov / 5
    · have := ppmAng0_im_ge_plateau hp h1.le h2
      dsimp [ppmALo1] at h1_cb
      linarith [h1_cb.1]
    · push Not at h2
      have := ppmAng1_im_ge_plateau hp (Or.inr ⟨by linarith [hp.hov_pos], ht.2⟩)
      dsimp [ppmALo0] at h0_cb
      linarith [h0_cb.1]

lemma ppmDisc_plateau1_bounds {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (ht_lo : 6 * p.ov / 5 ≤ t) (ht_hi : t ≤ ppmFHi0 p - 6 * p.ov / 5) :
    let u := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    Real.pi - (ppmAng0 p u).im ≤ p.e₀ * Real.pi + ppmC p * ppmErr p ∧
    Real.pi - ppmALo1 p - ppmC p * ppmErr p ≤ Real.pi - (ppmAng1 p u).im ∧
    Real.pi - (ppmAng1 p u).im < Real.pi - ppmALo1 p ∧
    (p.a₀ + p.a₁ - Real.pi) / 2 < ppmALo1 p ∧
    (2 * Real.pi - (p.a₀ + p.a₁)) / 2 - p.e₀ * Real.pi ≤ Real.pi - ppmALo1 p := by
  intro u
  have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
  have h0 := ppmAng0_im_ge_plateau hp (t := t)
    (by linarith [hp.hov_pos]) (by linarith [hp.hov_pos])
  have h1 := ppmAng1_im_le_plateau hp ht_lo ht_hi
  have h1_cb := ppmAng1_im_mem_Ioo hp hu_cb
  have hA0_eq : Real.pi - ppmAHi0 p = p.e₀ * Real.pi := by dsimp [ppmAHi0]; ring
  have hALo1_gt : (p.a₀ + p.a₁ - Real.pi) / 2 < ppmALo1 p := by
    have hs := ppmASum_ge hp
    have heq : ppmALo1 p = ppmASum p - ppmAHi0 p := rfl
    have hA0 : ppmAHi0 p = Real.pi - p.e₀ * Real.pi := by dsimp [ppmAHi0]; ring
    linarith [hp.hov_sum, mul_pos hp.he₀_pos Real.pi_pos]
  have hALo1_le : (2 * Real.pi - (p.a₀ + p.a₁)) / 2 - p.e₀ * Real.pi ≤ Real.pi - ppmALo1 p := by
    have hs := ppmASum_le_two_pi_sub hp
    have heq : ppmALo1 p = ppmASum p - ppmAHi0 p := rfl
    have hA0 : ppmAHi0 p = Real.pi - p.e₀ * Real.pi := by dsimp [ppmAHi0]; ring
    linarith
  exact ⟨by linarith [hA0_eq], by linarith, by linarith [h1_cb.1], hALo1_gt, hALo1_le⟩

lemma ppmDisc_plateau2_bounds {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (ht_lo : ppmFHi0 p + p.ov / 5 ≤ t) (ht_hi : t ≤ 1 - p.ov / 5) :
    let u := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    Real.pi - (ppmAng1 p u).im ≤ p.e₁ * Real.pi + ppmC p * ppmErr p ∧
    Real.pi - ppmALo0 p - ppmC p * ppmErr p ≤ Real.pi - (ppmAng0 p u).im ∧
    Real.pi - (ppmAng0 p u).im < Real.pi - ppmALo0 p ∧
    (p.a₀ + p.a₁ - Real.pi) / 2 < ppmALo0 p ∧
    (2 * Real.pi - (p.a₀ + p.a₁)) / 2 - p.e₁ * Real.pi ≤ Real.pi - ppmALo0 p := by
  intro u
  have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
  have ht_lt1 : t < 1 := by linarith [hp.hov_pos]
  have h1 := ppmAng1_im_ge_plateau hp (Or.inr ⟨by linarith [hp.hov_pos], ht_lt1⟩)
  have h0 := ppmAng0_im_le_plateau hp ht_lo ht_hi
  have h0_cb := ppmAng0_im_mem_Ioo hp hu_cb
  have hA1_eq : Real.pi - ppmAHi1 p = p.e₁ * Real.pi := by dsimp [ppmAHi1]; ring
  have hALo0_gt : (p.a₀ + p.a₁ - Real.pi) / 2 < ppmALo0 p := by
    have hs := ppmASum_ge hp
    have heq : ppmALo0 p = ppmASum p - ppmAHi1 p := rfl
    have hA1 : ppmAHi1 p = Real.pi - p.e₁ * Real.pi := by dsimp [ppmAHi1]; ring
    linarith [hp.hov_sum, mul_pos hp.he₁_pos Real.pi_pos]
  have hALo0_le : (2 * Real.pi - (p.a₀ + p.a₁)) / 2 - p.e₁ * Real.pi ≤ Real.pi - ppmALo0 p := by
    have hs := ppmASum_le_two_pi_sub hp
    have heq : ppmALo0 p = ppmASum p - ppmAHi1 p := rfl
    have hA1 : ppmAHi1 p = Real.pi - p.e₁ * Real.pi := by dsimp [ppmAHi1]; ring
    linarith
  exact ⟨by linarith [hA1_eq], by linarith, by linarith [h0_cb.1], hALo0_gt, hALo0_le⟩

lemma ppmDisc_window_bounds {p : PPMDiscParams} (hp : PPMValid p) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (ht_not1 : ¬ (6 * p.ov / 5 ≤ t ∧ t ≤ ppmFHi0 p - 6 * p.ov / 5))
    (ht_not2 : ¬ (ppmFHi0 p + p.ov / 5 ≤ t ∧ t ≤ 1 - p.ov / 5)) :
    let u := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    (3 / 4 : ℝ) * ppmCH p * Real.pi ≤ (ppmHv p u).im ∧
    (Real.pi - (ppmAng0 p u).im ≤ p.e₀ * Real.pi + ppmC p * ppmErr p ∨
      Real.pi - (ppmAng1 p u).im ≤ p.e₁ * Real.pi + ppmC p * ppmErr p) ∧
    (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ≤
      (2 * Real.pi - ppmASum p) + ppmC p * ppmErr p := by
  intro u
  have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have ha1 := arcLogSafe_im_mem_Ioo_closedBall (a := -p.ov / 2) (b := 3 * p.ov / 2)
    hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hov_lt, hp.hw_le])
    hρ0 hp.hρ_hi hu_cb
  have ha2 := arcLogSafe_im_mem_Ioo_closedBall
    (a := ppmFHi0 p - 3 * p.ov / 2) (b := ppmFHi0 p + p.ov / 2)
    hK hp.hw_pos (by linarith [hp.hw_le, hp.hov_pos]) (by linarith [hp.hov_lt, hp.hw_le])
    hρ0 hp.hρ_hi hu_cb
  have hCH : 0 < ppmCH p := by dsimp [ppmCH]; linarith [hp.he₀_pos, hp.he₁_pos]
  have herr_pi : ppmErr p < Real.pi / 40 := ppmErr_lt_pi_div_40 hp
  have hhv_core : Real.pi - ppmErr p - 4 * p.ov * Real.pi ≤ (ppmHv p u).im / ppmCH p →
      (3 / 4 : ℝ) * ppmCH p * Real.pi ≤ (ppmHv p u).im := by
    intro hle
    have h4 : 4 * p.ov * Real.pi ≤ Real.pi / 5 := by nlinarith [hp.hov_lt, Real.pi_pos]
    have hpi : (3 / 4 : ℝ) * Real.pi ≤ Real.pi - ppmErr p - 4 * p.ov * Real.pi := by
      linarith only [herr_pi, h4, Real.pi_pos]
    have hm := mul_le_mul_of_nonneg_left (le_trans hpi hle) hCH.le
    rw [mul_div_cancel₀ _ hCH.ne'] at hm
    linarith
  have h4 := ppmFHi0_gt_four_ov hp
  have hgap : 2 * p.ov < 1 - ppmFHi0 p := lt_of_lt_of_le hp.hov_gap (min_le_right _ _)
  have hA0_eq : Real.pi - ppmAHi0 p = p.e₀ * Real.pi := by dsimp [ppmAHi0]; ring
  have hA1_eq : Real.pi - ppmAHi1 p = p.e₁ * Real.pi := by dsimp [ppmAHi1]; ring
  have hsum := ppmAng0_add_ppmAng1_im_ge hp ht
  have hhv_ge : (3 / 4 : ℝ) * ppmCH p * Real.pi ≤ (ppmHv p u).im := by
    refine hhv_core ?_
    rw [ppmHv_im_eq, mul_div_cancel_left₀ _ hCH.ne']
    rcases lt_or_ge t (6 * p.ov / 5) with ht1 | ht1
    · have h1 := ppmHv_arc1_im_ge hp (Or.inl ⟨ht.1, ht1.le⟩)
      linarith [ha2.1]
    · rcases le_or_gt t (ppmFHi0 p + p.ov / 5) with ht2 | ht2
      · have ht2_lo : ppmFHi0 p - 6 * p.ov / 5 ≤ t := by
          by_contra hlt
          push Not at hlt
          exact ht_not1 ⟨ht1, hlt.le⟩
        have h2 := ppmHv_arc2_im_ge hp ht2_lo ht2
        linarith [ha1.1]
      · have ht3_lo : 1 - p.ov / 5 ≤ t := by
          by_contra hlt
          push Not at hlt
          exact ht_not2 ⟨ht2.le, hlt.le⟩
        have h1 := ppmHv_arc1_im_ge hp (Or.inr ⟨ht3_lo, ht.2⟩)
        linarith [ha2.1]
  have hmin_small : Real.pi - (ppmAng0 p u).im ≤ p.e₀ * Real.pi + ppmC p * ppmErr p ∨
      Real.pi - (ppmAng1 p u).im ≤ p.e₁ * Real.pi + ppmC p * ppmErr p := by
    rcases lt_or_ge t (6 * p.ov / 5) with ht1 | ht1
    · rcases le_or_gt t (4 * p.ov / 5) with ht1a | ht1a
      · have h1 := ppmAng1_im_ge_plateau hp (Or.inl ⟨ht.1, ht1a⟩)
        exact Or.inr (by linarith [hA1_eq])
      · have h0 := ppmAng0_im_ge_plateau hp (t := t)
          (by linarith [hp.hov_pos]) (by linarith [h4])
        exact Or.inl (by linarith [hA0_eq])
    · rcases le_or_gt t (ppmFHi0 p + p.ov / 5) with ht2 | ht2
      · have ht2_lo : ppmFHi0 p - 6 * p.ov / 5 ≤ t := by
          by_contra hlt
          push Not at hlt
          exact ht_not1 ⟨ht1, hlt.le⟩
        rcases le_or_gt t (ppmFHi0 p - p.ov / 5) with ht2a | ht2a
        · have h0 := ppmAng0_im_ge_plateau hp (t := t)
            (by linarith [h4, hp.hov_pos]) ht2a
          exact Or.inl (by linarith [hA0_eq])
        · have h1 := ppmAng1_im_ge_plateau hp (t := t)
            (Or.inr ⟨by linarith [hp.hov_pos], by linarith⟩)
          exact Or.inr (by linarith [hA1_eq])
      · have ht3_lo : 1 - p.ov / 5 ≤ t := by
          by_contra hlt
          push Not at hlt
          exact ht_not2 ⟨ht2.le, hlt.le⟩
        have h1 := ppmAng1_im_ge_plateau hp (Or.inr ⟨by linarith [hp.hov_pos], ht.2⟩)
        exact Or.inr (by linarith [hA1_eq])
  exact ⟨hhv_ge, hmin_small, by linarith⟩

lemma ppm_quadCrit_021_of_ratio {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) {Δ g s_min B : ℝ} (hΔ : 0 ≤ Δ)
    (hg_pos : 0 < g) (hs_pos : 0 < s_min)
    (hB_ang : |(ppmAng0 p u).re| ≤ B ∧ |(ppmAng1 p u).re| ≤ B ∧ |(ppmHv p u).re| ≤ B)
    (hg_prod : p.r₂ * Real.exp (ppmHv p u).re * (p.R + Δ) ≤ p.r₀ * p.r₁ - g)
    (hd₁hv_pos : 0 < Real.pi - (ppmAng1 p u).im - (ppmHv p u).im)
    (hd₁hv_lt : Real.pi - (ppmAng1 p u).im - (ppmHv p u).im < Real.pi)
    (hδ_le : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| ≤ 1 / 2)
    (hδ_s : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| ≤ s_min)
    (hs_sin : s_min ≤ Real.sin (Real.pi - (ppmAng1 p u).im))
    (hcrit_ratio :
      (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₁ * Real.exp (6 * B)) *
        (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) < g * s_min) :
    leftShift3 (-Δ) (ppmDisc p u) ∈ m5D1Domain3 := by
  have hB0 := abs_le.mp hB_ang.1
  have hB1 := abs_le.mp hB_ang.2.1
  have hB2 := abs_le.mp hB_ang.2.2
  have hexp0_le : Real.exp (ppmAng0 p u).re ≤ Real.exp B := Real.exp_le_exp.mpr hB0.2
  have hexp1_le : Real.exp (ppmAng1 p u).re ≤ Real.exp B := Real.exp_le_exp.mpr hB1.2
  have hexp0_ge : Real.exp (-B) ≤ Real.exp (ppmAng0 p u).re := Real.exp_le_exp.mpr hB0.1
  have hexp1_ge : Real.exp (-B) ≤ Real.exp (ppmAng1 p u).re := Real.exp_le_exp.mpr hB1.1
  have hexp2_le : Real.exp (ppmAng2 p u).re ≤ Real.exp (3 * B) := by
    have hre : (ppmAng2 p u).re = (ppmAng0 p u).re + (ppmAng1 p u).re + (ppmHv p u).re := rfl
    rw [hre]; exact Real.exp_le_exp.mpr (by linarith)
  have hprod_eq : p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) =
      Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
        (p.r₂ * Real.exp (ppmHv p u).re * (p.R + Δ)) := by
    have hre : (ppmAng2 p u).re = (ppmAng0 p u).re + (ppmAng1 p u).re + (ppmHv p u).re := rfl
    rw [hre, Real.exp_add, Real.exp_add]; ring
  have hgap_prod : Real.exp (-2 * B) * g ≤
      p.r₀ * Real.exp (ppmAng0 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re) -
        p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) := by
    have hfac : p.r₀ * Real.exp (ppmAng0 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re) -
        p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) =
        Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
          (p.r₀ * p.r₁ - p.r₂ * Real.exp (ppmHv p u).re * (p.R + Δ)) := by
      rw [hprod_eq]; ring
    rw [hfac]
    have he_ge : Real.exp (-2 * B) ≤ Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re := by
      rw [show -2 * B = -B + -B from by ring, Real.exp_add]
      exact mul_le_mul hexp0_ge hexp1_ge (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_le_mul he_ge (by linarith) hg_pos.le (by positivity)
  have hprod : p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) <
      p.r₀ * Real.exp (ppmAng0 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re) := by
    linarith [mul_pos (Real.exp_pos (-2 * B)) hg_pos]
  let d₀ := Real.pi - (ppmAng0 p u).im
  let d₁ := Real.pi - (ppmAng1 p u).im
  let hv := (ppmHv p u).im
  let δ := d₀ + |hv|
  have hsin_d1 : s_min ≤ Real.sin d₁ := hs_sin
  have hsin_pos : 0 < Real.sin d₁ := lt_of_lt_of_le hs_pos hsin_d1
  have hδ_pos : 0 < δ := by
    have h0 := ppmAng0_im_mem_Ioo hp hu
    have := ppmAHi0_lt_pi hp
    exact add_pos_of_pos_of_nonneg (by linarith [h0.2]) (abs_nonneg _)
  have hsum_le : Real.sin d₁ + δ ≤ 2 * Real.sin d₁ := by linarith
  have hsin_hv_le : Real.sin (d₀ - hv) ≤ δ := by
    have h0 := ppmAng0_im_mem_Ioo hp hu
    have habs : |Real.sin (d₀ - hv) - Real.sin 0| ≤ |d₀ - hv - 0| := abs_sin_sub_le (d₀ - hv) 0
    rw [Real.sin_zero, sub_zero, sub_zero] at habs
    have htr : |d₀ - hv| ≤ δ := by
      calc |d₀ - hv| ≤ |d₀| + |hv| := abs_sub _ _
        _ = δ := by rw [abs_of_pos (by linarith [h0.2, ppmAHi0_lt_pi hp])]
    exact le_trans (le_abs_self _) (le_trans habs htr)
  refine ppmDisc_leftShift3_neg_perm021 hp hu hΔ hprod hd₁hv_pos hd₁hv_lt hδ_le ?_
  have hr0_le : p.r₀ * Real.exp (ppmAng0 p u).re ≤ max p.r₀ p.r₁ * Real.exp B :=
    mul_le_mul (le_max_left _ _) hexp0_le (Real.exp_pos _).le (le_max_of_le_left hp.hr₀_pos.le)
  have hr1_le : p.r₁ * Real.exp (ppmAng1 p u).re ≤ max p.r₀ p.r₁ * Real.exp B :=
    mul_le_mul (le_max_right _ _) hexp1_le (Real.exp_pos _).le (le_max_of_le_left hp.hr₀_pos.le)
  have hrmax_sq : max (p.r₀ * Real.exp (ppmAng0 p u).re) (p.r₁ * Real.exp (ppmAng1 p u).re) ^ 2 ≤
      max p.r₀ p.r₁ ^ 2 * Real.exp (2 * B) := by
    have h1 : max (p.r₀ * Real.exp (ppmAng0 p u).re) (p.r₁ * Real.exp (ppmAng1 p u).re) ≤
        max p.r₀ p.r₁ * Real.exp B := max_le hr0_le hr1_le
    have hnn : 0 ≤ max (p.r₀ * Real.exp (ppmAng0 p u).re) (p.r₁ * Real.exp (ppmAng1 p u).re) :=
      le_max_of_le_left (mul_pos hp.hr₀_pos (Real.exp_pos _)).le
    have hsq := mul_le_mul h1 h1 hnn (mul_nonneg (le_max_of_le_left hp.hr₀_pos.le)
      (Real.exp_pos _).le)
    rw [← sq] at hsq
    have hrhs : max p.r₀ p.r₁ * Real.exp B * (max p.r₀ p.r₁ * Real.exp B) =
        max p.r₀ p.r₁ ^ 2 * Real.exp (2 * B) := by
      rw [show 2 * B = B + B from by ring, Real.exp_add]; ring
    linarith [hsq, hrhs]
  have ht1 : 16 * max (p.r₀ * Real.exp (ppmAng0 p u).re) (p.r₁ * Real.exp (ppmAng1 p u).re) ^ 2 *
        δ * (Real.sin d₁ + δ) ≤
      32 * max p.r₀ p.r₁ ^ 2 * Real.exp (2 * B) * δ * Real.sin d₁ := by
    calc 16 * max (p.r₀ * Real.exp (ppmAng0 p u).re) (p.r₁ * Real.exp (ppmAng1 p u).re) ^ 2 *
          δ * (Real.sin d₁ + δ)
        ≤ 16 * (max p.r₀ p.r₁ ^ 2 * Real.exp (2 * B)) * δ * (2 * Real.sin d₁) := by
          gcongr
      _ = 32 * max p.r₀ p.r₁ ^ 2 * Real.exp (2 * B) * δ * Real.sin d₁ := by ring
  have hr2r1 : p.r₂ * Real.exp (ppmAng2 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re) ≤
      p.r₂ * p.r₁ * Real.exp (4 * B) := by
    have he4 : Real.exp (ppmAng2 p u).re * Real.exp (ppmAng1 p u).re ≤ Real.exp (4 * B) := by
      rw [show 4 * B = 3 * B + B from by ring, Real.exp_add]
      exact mul_le_mul hexp2_le hexp1_le (Real.exp_pos _).le (Real.exp_pos _).le
    calc p.r₂ * Real.exp (ppmAng2 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re)
        = p.r₂ * p.r₁ * (Real.exp (ppmAng2 p u).re * Real.exp (ppmAng1 p u).re) := by ring
      _ ≤ p.r₂ * p.r₁ * Real.exp (4 * B) := by
          exact mul_le_mul_of_nonneg_left he4 (mul_pos hp.hr₂_pos hp.hr₁_pos).le
  have ht2 : max 0 (p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₁ + δ) *
        (p.r₁ * Real.exp (ppmAng1 p u).re) * Real.sin (d₀ - hv)) ≤
      2 * p.r₂ * p.r₁ * Real.exp (4 * B) * δ * Real.sin d₁ := by
    have hrhs_nn : 0 ≤ 2 * p.r₂ * p.r₁ * Real.exp (4 * B) * δ * Real.sin d₁ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.hr₂_pos.le)
        hp.hr₁_pos.le) (Real.exp_pos _).le) hδ_pos.le) hsin_pos.le
    refine max_le hrhs_nn ?_
    have hA_nn : 0 ≤ p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₁ + δ) *
        (p.r₁ * Real.exp (ppmAng1 p u).re) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp.hr₂_pos.le (Real.exp_pos _).le)
        (by linarith only [hsin_pos, hδ_pos])) (mul_nonneg hp.hr₁_pos.le (Real.exp_pos _).le)
    rcases le_or_gt 0 (Real.sin (d₀ - hv)) with hsn | hsn
    · have h12 : p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₁ + δ) *
          (p.r₁ * Real.exp (ppmAng1 p u).re) ≤
          2 * (p.r₂ * p.r₁ * Real.exp (4 * B)) * Real.sin d₁ := by
        have hstep1 : p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₁ + δ) ≤
            p.r₂ * Real.exp (ppmAng2 p u).re * (2 * Real.sin d₁) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hp.hr₂_pos.le (Real.exp_pos _).le)
        have hstep2 : p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₁ + δ) *
              (p.r₁ * Real.exp (ppmAng1 p u).re) ≤
            p.r₂ * Real.exp (ppmAng2 p u).re * (2 * Real.sin d₁) *
              (p.r₁ * Real.exp (ppmAng1 p u).re) :=
          mul_le_mul_of_nonneg_right hstep1 (mul_nonneg hp.hr₁_pos.le (Real.exp_pos _).le)
        have hstep3 : p.r₂ * Real.exp (ppmAng2 p u).re * (2 * Real.sin d₁) *
              (p.r₁ * Real.exp (ppmAng1 p u).re) ≤
            2 * (p.r₂ * p.r₁ * Real.exp (4 * B)) * Real.sin d₁ := by
          rw [show p.r₂ * Real.exp (ppmAng2 p u).re * (2 * Real.sin d₁) *
                (p.r₁ * Real.exp (ppmAng1 p u).re) =
              2 * (p.r₂ * Real.exp (ppmAng2 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re)) *
                Real.sin d₁ from by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr2r1 (by norm_num)) hsin_pos.le
        exact le_trans hstep2 hstep3
      calc p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₁ + δ) *
            (p.r₁ * Real.exp (ppmAng1 p u).re) * Real.sin (d₀ - hv)
          ≤ 2 * (p.r₂ * p.r₁ * Real.exp (4 * B)) * Real.sin d₁ * δ :=
            mul_le_mul h12 hsin_hv_le hsn
              (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp.hr₂_pos.le
                hp.hr₁_pos.le) (Real.exp_pos _).le)) hsin_pos.le)
        _ = 2 * p.r₂ * p.r₁ * Real.exp (4 * B) * δ * Real.sin d₁ := by ring
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hA_nn hsn.le) hrhs_nn
  have hlhs_le : 16 * max (p.r₀ * Real.exp (ppmAng0 p u).re)
        (p.r₁ * Real.exp (ppmAng1 p u).re) ^ 2 * δ * (Real.sin d₁ + δ) +
      max 0 (p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₁ + δ) *
        (p.r₁ * Real.exp (ppmAng1 p u).re) * Real.sin (d₀ - hv)) ≤
      Real.exp (-2 * B) *
        ((32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₁ * Real.exp (6 * B)) * δ) *
        Real.sin d₁ := by
    have he1 : Real.exp (-2 * B) * Real.exp (4 * B) = Real.exp (2 * B) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-2 * B) * Real.exp (6 * B) = Real.exp (4 * B) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : Real.exp (-2 * B) *
        ((32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₁ * Real.exp (6 * B)) * δ) *
        Real.sin d₁ =
        32 * max p.r₀ p.r₁ ^ 2 * (Real.exp (-2 * B) * Real.exp (4 * B)) * δ * Real.sin d₁ +
          2 * p.r₂ * p.r₁ * (Real.exp (-2 * B) * Real.exp (6 * B)) * δ * Real.sin d₁ := by ring
    rw [heq, he1, he2]
    linarith
  have hstep : Real.exp (-2 * B) *
        ((32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₁ * Real.exp (6 * B)) * δ) *
        Real.sin d₁ <
      Real.exp (-2 * B) * g * Real.sin d₁ ^ 2 := by
    have hlt1 : (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₁ * Real.exp (6 * B)) *
        δ < g * Real.sin d₁ :=
      lt_of_lt_of_le hcrit_ratio (mul_le_mul_of_nonneg_left hs_sin hg_pos.le)
    have hlt2 := mul_lt_mul_of_pos_left hlt1 (Real.exp_pos (-2 * B))
    have hlt3 := mul_lt_mul_of_pos_right hlt2 hsin_pos
    linarith
  have hrhs_ge : Real.exp (-2 * B) * g * Real.sin d₁ ^ 2 ≤
      (p.r₀ * Real.exp (ppmAng0 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re) -
        p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ)) * Real.sin d₁ ^ 2 :=
    mul_le_mul_of_nonneg_right hgap_prod (sq_nonneg _)
  exact lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hstep hrhs_ge)

lemma ppm_quadCrit_120_of_ratio {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) {Δ g s_min B : ℝ} (hΔ : 0 ≤ Δ)
    (hg_pos : 0 < g) (hs_pos : 0 < s_min)
    (hB_ang : |(ppmAng0 p u).re| ≤ B ∧ |(ppmAng1 p u).re| ≤ B ∧ |(ppmHv p u).re| ≤ B)
    (hg_prod : p.r₂ * Real.exp (ppmHv p u).re * (p.R + Δ) ≤ p.r₀ * p.r₁ - g)
    (hd₀hv_pos : 0 < Real.pi - (ppmAng0 p u).im - (ppmHv p u).im)
    (hd₀hv_lt : Real.pi - (ppmAng0 p u).im - (ppmHv p u).im < Real.pi)
    (hδ_le : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| ≤ 1 / 2)
    (hδ_s : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| ≤ s_min)
    (hs_sin : s_min ≤ Real.sin (Real.pi - (ppmAng0 p u).im))
    (hcrit_ratio :
      (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₀ * Real.exp (6 * B)) *
        (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) < g * s_min) :
    leftShift3 (-Δ) (ppmDisc p u) ∈ m5D1Domain3 := by
  have hB0 := abs_le.mp hB_ang.1
  have hB1 := abs_le.mp hB_ang.2.1
  have hB2 := abs_le.mp hB_ang.2.2
  have hexp0_le : Real.exp (ppmAng0 p u).re ≤ Real.exp B := Real.exp_le_exp.mpr hB0.2
  have hexp1_le : Real.exp (ppmAng1 p u).re ≤ Real.exp B := Real.exp_le_exp.mpr hB1.2
  have hexp0_ge : Real.exp (-B) ≤ Real.exp (ppmAng0 p u).re := Real.exp_le_exp.mpr hB0.1
  have hexp1_ge : Real.exp (-B) ≤ Real.exp (ppmAng1 p u).re := Real.exp_le_exp.mpr hB1.1
  have hexp2_le : Real.exp (ppmAng2 p u).re ≤ Real.exp (3 * B) := by
    have hre : (ppmAng2 p u).re = (ppmAng0 p u).re + (ppmAng1 p u).re + (ppmHv p u).re := rfl
    rw [hre]; exact Real.exp_le_exp.mpr (by linarith)
  have hprod_eq : p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) =
      Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
        (p.r₂ * Real.exp (ppmHv p u).re * (p.R + Δ)) := by
    have hre : (ppmAng2 p u).re = (ppmAng0 p u).re + (ppmAng1 p u).re + (ppmHv p u).re := rfl
    rw [hre, Real.exp_add, Real.exp_add]; ring
  have hgap_prod : Real.exp (-2 * B) * g ≤
      p.r₁ * Real.exp (ppmAng1 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re) -
        p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) := by
    have hfac : p.r₁ * Real.exp (ppmAng1 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re) -
        p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) =
        Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
          (p.r₀ * p.r₁ - p.r₂ * Real.exp (ppmHv p u).re * (p.R + Δ)) := by
      rw [hprod_eq]; ring
    rw [hfac]
    have he_ge : Real.exp (-2 * B) ≤ Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re := by
      rw [show -2 * B = -B + -B from by ring, Real.exp_add]
      exact mul_le_mul hexp0_ge hexp1_ge (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_le_mul he_ge (by linarith) hg_pos.le (by positivity)
  have hprod : p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ) <
      p.r₁ * Real.exp (ppmAng1 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re) := by
    linarith [mul_pos (Real.exp_pos (-2 * B)) hg_pos]
  let d₀ := Real.pi - (ppmAng0 p u).im
  let d₁ := Real.pi - (ppmAng1 p u).im
  let hv := (ppmHv p u).im
  let δ := d₁ + |hv|
  have hsin_d0 : s_min ≤ Real.sin d₀ := hs_sin
  have hsin_pos : 0 < Real.sin d₀ := lt_of_lt_of_le hs_pos hsin_d0
  have hδ_pos : 0 < δ := by
    have h1 := ppmAng1_im_mem_Ioo hp hu
    have := ppmAHi1_lt_pi hp
    exact add_pos_of_pos_of_nonneg (by linarith [h1.2]) (abs_nonneg _)
  have hsum_le : Real.sin d₀ + δ ≤ 2 * Real.sin d₀ := by linarith
  have hsin_hv_le : Real.sin (d₁ - hv) ≤ δ := by
    have h1 := ppmAng1_im_mem_Ioo hp hu
    have habs : |Real.sin (d₁ - hv) - Real.sin 0| ≤ |d₁ - hv - 0| := abs_sin_sub_le (d₁ - hv) 0
    rw [Real.sin_zero, sub_zero, sub_zero] at habs
    have htr : |d₁ - hv| ≤ δ := by
      calc |d₁ - hv| ≤ |d₁| + |hv| := abs_sub _ _
        _ = δ := by rw [abs_of_pos (by linarith [h1.2, ppmAHi1_lt_pi hp])]
    exact le_trans (le_abs_self _) (le_trans habs htr)
  refine ppmDisc_leftShift3_neg_perm120 hp hu hΔ hprod hd₀hv_pos hd₀hv_lt hδ_le ?_
  have hr0_le : p.r₀ * Real.exp (ppmAng0 p u).re ≤ max p.r₀ p.r₁ * Real.exp B :=
    mul_le_mul (le_max_left _ _) hexp0_le (Real.exp_pos _).le (le_max_of_le_left hp.hr₀_pos.le)
  have hr1_le : p.r₁ * Real.exp (ppmAng1 p u).re ≤ max p.r₀ p.r₁ * Real.exp B :=
    mul_le_mul (le_max_right _ _) hexp1_le (Real.exp_pos _).le (le_max_of_le_left hp.hr₀_pos.le)
  have hrmax_sq : max (p.r₁ * Real.exp (ppmAng1 p u).re) (p.r₀ * Real.exp (ppmAng0 p u).re) ^ 2 ≤
      max p.r₀ p.r₁ ^ 2 * Real.exp (2 * B) := by
    have h1 : max (p.r₁ * Real.exp (ppmAng1 p u).re) (p.r₀ * Real.exp (ppmAng0 p u).re) ≤
        max p.r₀ p.r₁ * Real.exp B := max_le hr1_le hr0_le
    have hnn : 0 ≤ max (p.r₁ * Real.exp (ppmAng1 p u).re) (p.r₀ * Real.exp (ppmAng0 p u).re) :=
      le_max_of_le_left (mul_pos hp.hr₁_pos (Real.exp_pos _)).le
    have hsq := mul_le_mul h1 h1 hnn (mul_nonneg (le_max_of_le_left hp.hr₀_pos.le)
      (Real.exp_pos _).le)
    rw [← sq] at hsq
    have hrhs : max p.r₀ p.r₁ * Real.exp B * (max p.r₀ p.r₁ * Real.exp B) =
        max p.r₀ p.r₁ ^ 2 * Real.exp (2 * B) := by
      rw [show 2 * B = B + B from by ring, Real.exp_add]; ring
    linarith [hsq, hrhs]
  have ht1 : 16 * max (p.r₁ * Real.exp (ppmAng1 p u).re) (p.r₀ * Real.exp (ppmAng0 p u).re) ^ 2 *
        δ * (Real.sin d₀ + δ) ≤
      32 * max p.r₀ p.r₁ ^ 2 * Real.exp (2 * B) * δ * Real.sin d₀ := by
    calc 16 * max (p.r₁ * Real.exp (ppmAng1 p u).re) (p.r₀ * Real.exp (ppmAng0 p u).re) ^ 2 *
          δ * (Real.sin d₀ + δ)
        ≤ 16 * (max p.r₀ p.r₁ ^ 2 * Real.exp (2 * B)) * δ * (2 * Real.sin d₀) := by
          gcongr
      _ = 32 * max p.r₀ p.r₁ ^ 2 * Real.exp (2 * B) * δ * Real.sin d₀ := by ring
  have hr2r0 : p.r₂ * Real.exp (ppmAng2 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re) ≤
      p.r₂ * p.r₀ * Real.exp (4 * B) := by
    have he4 : Real.exp (ppmAng2 p u).re * Real.exp (ppmAng0 p u).re ≤ Real.exp (4 * B) := by
      rw [show 4 * B = 3 * B + B from by ring, Real.exp_add]
      exact mul_le_mul hexp2_le hexp0_le (Real.exp_pos _).le (Real.exp_pos _).le
    calc p.r₂ * Real.exp (ppmAng2 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re)
        = p.r₂ * p.r₀ * (Real.exp (ppmAng2 p u).re * Real.exp (ppmAng0 p u).re) := by ring
      _ ≤ p.r₂ * p.r₀ * Real.exp (4 * B) := by
          exact mul_le_mul_of_nonneg_left he4 (mul_pos hp.hr₂_pos hp.hr₀_pos).le
  have ht2 : max 0 (p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₀ + δ) *
        (p.r₀ * Real.exp (ppmAng0 p u).re) * Real.sin (d₁ - hv)) ≤
      2 * p.r₂ * p.r₀ * Real.exp (4 * B) * δ * Real.sin d₀ := by
    have hrhs_nn : 0 ≤ 2 * p.r₂ * p.r₀ * Real.exp (4 * B) * δ * Real.sin d₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.hr₂_pos.le)
        hp.hr₀_pos.le) (Real.exp_pos _).le) hδ_pos.le) hsin_pos.le
    refine max_le hrhs_nn ?_
    have hA_nn : 0 ≤ p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₀ + δ) *
        (p.r₀ * Real.exp (ppmAng0 p u).re) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp.hr₂_pos.le (Real.exp_pos _).le)
        (by linarith only [hsin_pos, hδ_pos])) (mul_nonneg hp.hr₀_pos.le (Real.exp_pos _).le)
    rcases le_or_gt 0 (Real.sin (d₁ - hv)) with hsn | hsn
    · have h12 : p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₀ + δ) *
          (p.r₀ * Real.exp (ppmAng0 p u).re) ≤
          2 * (p.r₂ * p.r₀ * Real.exp (4 * B)) * Real.sin d₀ := by
        have hstep1 : p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₀ + δ) ≤
            p.r₂ * Real.exp (ppmAng2 p u).re * (2 * Real.sin d₀) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hp.hr₂_pos.le (Real.exp_pos _).le)
        have hstep2 : p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₀ + δ) *
              (p.r₀ * Real.exp (ppmAng0 p u).re) ≤
            p.r₂ * Real.exp (ppmAng2 p u).re * (2 * Real.sin d₀) *
              (p.r₀ * Real.exp (ppmAng0 p u).re) :=
          mul_le_mul_of_nonneg_right hstep1 (mul_nonneg hp.hr₀_pos.le (Real.exp_pos _).le)
        have hstep3 : p.r₂ * Real.exp (ppmAng2 p u).re * (2 * Real.sin d₀) *
              (p.r₀ * Real.exp (ppmAng0 p u).re) ≤
            2 * (p.r₂ * p.r₀ * Real.exp (4 * B)) * Real.sin d₀ := by
          rw [show p.r₂ * Real.exp (ppmAng2 p u).re * (2 * Real.sin d₀) *
                (p.r₀ * Real.exp (ppmAng0 p u).re) =
              2 * (p.r₂ * Real.exp (ppmAng2 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re)) *
                Real.sin d₀ from by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr2r0 (by norm_num)) hsin_pos.le
        exact le_trans hstep2 hstep3
      calc p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₀ + δ) *
            (p.r₀ * Real.exp (ppmAng0 p u).re) * Real.sin (d₁ - hv)
          ≤ 2 * (p.r₂ * p.r₀ * Real.exp (4 * B)) * Real.sin d₀ * δ :=
            mul_le_mul h12 hsin_hv_le hsn
              (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hp.hr₂_pos.le
                hp.hr₀_pos.le) (Real.exp_pos _).le)) hsin_pos.le)
        _ = 2 * p.r₂ * p.r₀ * Real.exp (4 * B) * δ * Real.sin d₀ := by ring
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hA_nn hsn.le) hrhs_nn
  have hlhs_le : 16 * max (p.r₁ * Real.exp (ppmAng1 p u).re)
        (p.r₀ * Real.exp (ppmAng0 p u).re) ^ 2 * δ * (Real.sin d₀ + δ) +
      max 0 (p.r₂ * Real.exp (ppmAng2 p u).re * (Real.sin d₀ + δ) *
        (p.r₀ * Real.exp (ppmAng0 p u).re) * Real.sin (d₁ - hv)) ≤
      Real.exp (-2 * B) *
        ((32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₀ * Real.exp (6 * B)) * δ) *
        Real.sin d₀ := by
    have he1 : Real.exp (-2 * B) * Real.exp (4 * B) = Real.exp (2 * B) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-2 * B) * Real.exp (6 * B) = Real.exp (4 * B) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : Real.exp (-2 * B) *
        ((32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₀ * Real.exp (6 * B)) * δ) *
        Real.sin d₀ =
        32 * max p.r₀ p.r₁ ^ 2 * (Real.exp (-2 * B) * Real.exp (4 * B)) * δ * Real.sin d₀ +
          2 * p.r₂ * p.r₀ * (Real.exp (-2 * B) * Real.exp (6 * B)) * δ * Real.sin d₀ := by ring
    rw [heq, he1, he2]
    linarith
  have hstep : Real.exp (-2 * B) *
        ((32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₀ * Real.exp (6 * B)) * δ) *
        Real.sin d₀ <
      Real.exp (-2 * B) * g * Real.sin d₀ ^ 2 := by
    have hlt1 : (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₀ * Real.exp (6 * B)) *
        δ < g * Real.sin d₀ :=
      lt_of_lt_of_le hcrit_ratio (mul_le_mul_of_nonneg_left hs_sin hg_pos.le)
    have hlt2 := mul_lt_mul_of_pos_left hlt1 (Real.exp_pos (-2 * B))
    have hlt3 := mul_lt_mul_of_pos_right hlt2 hsin_pos
    linarith
  have hrhs_ge : Real.exp (-2 * B) * g * Real.sin d₀ ^ 2 ≤
      (p.r₁ * Real.exp (ppmAng1 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re) -
        p.r₂ * Real.exp (ppmAng2 p u).re * (p.R + Δ)) * Real.sin d₀ ^ 2 :=
    mul_le_mul_of_nonneg_right hgap_prod (sq_nonneg _)
  exact lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hstep hrhs_ge)


end

end QFT
