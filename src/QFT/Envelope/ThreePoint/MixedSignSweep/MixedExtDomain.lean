import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars
import QFT.Envelope.ThreePoint.MixedSignSweep.DiscExtension

open scoped Topology BigOperators
open Filter
namespace QFT
noncomputable section

private lemma ppmDiscOff_strict_window_branch {p : PPMDiscParams} {ε : ℝ}
    {u : ℂ} {t R₀ r₀ r₁ r₂ a₀ a₁ B M_B E' T e₀ e₁ g : ℝ}
    (hvalp : PPMValid p) (hR₀_pos : 0 < R₀) (hpR : p.R = R₀)
    (hpr0 : p.r₀ = r₀) (hpr1 : p.r₁ = r₁) (hpr2 : p.r₂ = r₂)
    (hpa0 : p.a₀ = a₀) (hpa1 : p.a₁ = a₁) (hpe0 : p.e₀ = e₀) (hpe1 : p.e₁ = e₁)
    (hBp : ppmBRe p = B)
    (ha₀ : a₀ ∈ Set.Ioo 0 Real.pi) (ha₁ : a₁ ∈ Set.Ioo 0 Real.pi)
    (hsub_pos : 0 < a₀ + a₁ - Real.pi) (hov_sum : 4 * p.ov * Real.pi < (a₀ + a₁ - Real.pi) / 2)
    (hMB_ge : 1 ≤ M_B) (hE'_eq : E' = 2 * Real.pi - (a₀ + a₁)) (hE'_lt : E' < 1 / 4)
    (hT_pos : 0 < T) (hT_eq : T = E' / (48 * M_B))
    (he₀_pos : 0 < e₀) (he₁_pos : 0 < e₁) (he_eq : (e₀ + e₁) * Real.pi = T / 2)
    (herr_lt_e : ppmErr p ≤ (e₀ + e₁) * Real.pi / 100) (hC_lt1 : ppmC p < 1)
    (herr_nn : 0 ≤ ppmErr p) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ (e₀ + e₁) * Real.pi / 4)
    (h2_lo : Real.pi < (ppmAng2 p u).im - ε) (h2_hi : (ppmAng2 p u).im - ε < 2 * Real.pi)
    (hB_ang : |(ppmAng0 p u).re| ≤ B ∧ |(ppmAng1 p u).re| ≤ B ∧ |(ppmHv p u).re| ≤ B)
    (hg_pos : 0 < g) (hg_prod : p.r₂ * Real.exp (ppmHv p u).re * p.R ≤ p.r₀ * p.r₁ - g)
    (hMB_prod : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₁ * Real.exp (6 * B) < M_B * g)
    (hMB_prod0 : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₀ * Real.exp (6 * B) < M_B * g)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) (hu_eq : u = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))
    (hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1)
    (hp1 : ¬(6 * p.ov / 5 ≤ t ∧ t ≤ ppmFHi0 p - 6 * p.ov / 5))
    (hp2 : ¬(ppmFHi0 p + p.ov / 5 ≤ t ∧ t ≤ 1 - p.ov / 5)) :
    let W' := ppmDiscOff p ε u
    W' ∈ m5D1Domain3 ∨ W' ∈ O_ppm_eq ∨
      (W' ∈ O_ppm_strict ∧ kw58R W' < R₀ ∧
        2 * Real.pi - (kw58Ang0 W' + kw58Ang1 W') < E' / 2 ∧
        r₀ * Real.exp (-ppmC p * B) ≤ kw58Rad0 W' ∧
        r₁ * Real.exp (-ppmC p * B) ≤ kw58Rad1 W' ∧
        kw58Rad0 W' + kw58R W' ≤ r₀ * Real.exp (ppmC p * B) + R₀ ∧
        kw58Rad1 W' + kw58R W' ≤ r₁ * Real.exp (ppmC p * B) + R₀ ∧
        ‖W' 2‖ ≤ r₂ * Real.exp ((2 * ppmC p + 2 * ppmCH p) * B) ∧
        kw58Lam W' ≤ (r₂ * R₀ / (r₀ * r₁)) * Real.exp (2 * ppmCH p * B)) := by
  have hw := ppmDisc_window_bounds hvalp ht hp1 hp2
  change _ at hw
  dsimp only at hw
  rw [← hu_eq] at hw
  have hhv_abs : |(ppmHv p u).im| ≤ 2 * (e₀ + e₁) * Real.pi := by
    have h1 := ppmHv_abs_im_le_closedBall hvalp hu_cb
    rwa [hpe0, hpe1] at h1
  have hhv_lo : (1 / 4 : ℝ) * (e₀ + e₁) * Real.pi ≤ (ppmHv p u).im - ε := by
    have hCH_eq : ppmCH p = (39 / 40 : ℝ) * (e₀ + e₁) := by dsimp [ppmCH]; rw [hpe0, hpe1]
    have hnn : 0 ≤ (e₀ + e₁) * Real.pi := by positivity
    have hw1 : (3 / 4 : ℝ) * ppmCH p * Real.pi ≤ (ppmHv p u).im := hw.1
    rw [hCH_eq] at hw1
    linarith only [hw1, hε_le, hnn]
  have hhv_pos : 0 < (ppmHv p u).im - ε := by
    have : 0 < (1 / 4 : ℝ) * (e₀ + e₁) * Real.pi := by positivity
    linarith only [this, hhv_lo]
  have hhv_eff_abs : |(ppmHv p u).im - ε| ≤ (9 / 4 : ℝ) * (e₀ + e₁) * Real.pi := by
    rw [abs_le]
    have := abs_le.mp hhv_abs
    constructor <;> linarith only [this.1, this.2, hε_nn, hε_le]
  have hδ_le_of : ∀ x, x ≤ max e₀ e₁ * Real.pi + ppmC p * ppmErr p →
      x + |(ppmHv p u).im - ε| ≤ 4 * (e₀ + e₁) * Real.pi := by
    intro x hx
    have hce : ppmC p * ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
      nlinarith only [hC_lt1, herr_lt_e, herr_nn]
    have hmax : max e₀ e₁ * Real.pi ≤ (e₀ + e₁) * Real.pi := by
      have hm : max e₀ e₁ ≤ e₀ + e₁ :=
        max_le (by linarith only [he₁_pos]) (by linarith only [he₀_pos])
      exact mul_le_mul_of_nonneg_right hm Real.pi_pos.le
    have hpi_nn : 0 ≤ (e₀ + e₁) * Real.pi := by positivity
    linarith only [hx, hce, hmax, hhv_eff_abs, hpi_nn]
  have h4e_half : 4 * (e₀ + e₁) * Real.pi ≤ 1 / 2 := by
    have h1 : 4 * (e₀ + e₁) * Real.pi = 2 * T := by rw [mul_assoc 4, he_eq]; ring
    have hT_le : T ≤ 1 / 192 := by
      rw [hT_eq]
      calc E' / (48 * M_B) ≤ (1 / 4) / (48 * 1) :=
            div_le_div₀ (by positivity) hE'_lt.le (by positivity) (by nlinarith only [hMB_ge])
        _ = 1 / 192 := by norm_num
    linarith only [h1, hT_le]
  have h0_cb := ppmAng0_im_mem_Ioo hvalp hu_cb
  have h1_cb := ppmAng1_im_mem_Ioo hvalp hu_cb
  have hALo0_gt : (a₀ + a₁ - Real.pi) / 2 < ppmALo0 p := by
    have hs := ppmASum_ge hvalp
    have heq : ppmALo0 p = ppmASum p - ppmAHi1 p := rfl
    have hA1 : ppmAHi1 p = Real.pi - e₁ * Real.pi := by dsimp [ppmAHi1]; rw [hpe1]; ring
    rw [hpa0, hpa1] at hs
    linarith only [hs, heq, hA1, hov_sum, mul_pos he₁_pos Real.pi_pos]
  have hALo1_gt : (a₀ + a₁ - Real.pi) / 2 < ppmALo1 p := by
    have hs := ppmASum_ge hvalp
    have heq : ppmALo1 p = ppmASum p - ppmAHi0 p := rfl
    have hA0 : ppmAHi0 p = Real.pi - e₀ * Real.pi := by dsimp [ppmAHi0]; rw [hpe0]; ring
    rw [hpa0, hpa1] at hs
    linarith only [hs, heq, hA0, hov_sum, mul_pos he₀_pos Real.pi_pos]
  obtain ⟨cut, hcut_def⟩ : ∃ cut : ℝ, cut = 4 * Real.pi * M_B * (e₀ + e₁) * Real.pi := ⟨_, rfl⟩
  have hcut_eq_T : cut = 2 * Real.pi * M_B * T := by
    rw [hcut_def, mul_assoc (4 * Real.pi * M_B), he_eq]; ring
  have hcut_sub : cut ≤ (a₀ + a₁ - Real.pi) / 4 := by
    have hMT : M_B * T = E' / 48 := by
      rw [hT_eq]; field_simp [(by linarith only [hMB_ge] : (0 : ℝ) < M_B).ne']
    have hE_sub : E' ≤ a₀ + a₁ - Real.pi := by
      have ha_sub : a₀ + a₁ - Real.pi = Real.pi - E' := by linarith only [hE'_eq]
      rw [ha_sub]; linarith only [hE'_lt, Real.pi_gt_three]
    rw [hcut_eq_T, show 2 * Real.pi * M_B * T = 2 * Real.pi * (M_B * T) from by ring, hMT]
    have hE'_pos : 0 < E' := by linarith only [hE'_eq, ha₀.2, ha₁.2]
    calc 2 * Real.pi * (E' / 48) ≤ 2 * 4 * (E' / 48) := by
          gcongr; linarith only [Real.pi_lt_four]
      _ ≤ 2 * 4 * ((a₀ + a₁ - Real.pi) / 48) := by gcongr
      _ = (a₀ + a₁ - Real.pi) / 6 := by ring
      _ ≤ (a₀ + a₁ - Real.pi) / 4 := by gcongr; norm_num
  have hcut_pi4 : cut ≤ Real.pi / 4 := by
    have hsub_lt : a₀ + a₁ - Real.pi < Real.pi := by linarith only [ha₀.2, ha₁.2]
    linarith only [hcut_sub, hsub_lt]
  have hwin_both : Real.pi - (ppmAng0 p u).im ≤ Real.pi / 4 →
      Real.pi - (ppmAng1 p u).im ≤ Real.pi / 4 →
      (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ≤
        (4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi →
      ppmDiscOff p ε u ∈ m5D1Domain3 ∨ ppmDiscOff p ε u ∈ O_ppm_eq ∨
        (ppmDiscOff p ε u ∈ O_ppm_strict ∧ kw58R (ppmDiscOff p ε u) < R₀ ∧
          2 * Real.pi - (kw58Ang0 (ppmDiscOff p ε u) + kw58Ang1 (ppmDiscOff p ε u)) < E' / 2 ∧
          r₀ * Real.exp (-ppmC p * B) ≤ kw58Rad0 (ppmDiscOff p ε u) ∧
          r₁ * Real.exp (-ppmC p * B) ≤ kw58Rad1 (ppmDiscOff p ε u) ∧
          kw58Rad0 (ppmDiscOff p ε u) + kw58R (ppmDiscOff p ε u) ≤
            r₀ * Real.exp (ppmC p * B) + R₀ ∧
          kw58Rad1 (ppmDiscOff p ε u) + kw58R (ppmDiscOff p ε u) ≤
            r₁ * Real.exp (ppmC p * B) + R₀ ∧
          ‖ppmDiscOff p ε u 2‖ ≤ r₂ * Real.exp ((2 * ppmC p + 2 * ppmCH p) * B) ∧
          kw58Lam (ppmDiscOff p ε u) ≤ (r₂ * R₀ / (r₀ * r₁)) * Real.exp (2 * ppmCH p * B)) := by
    intro hd0_pi4 hd1_pi4 hsum_d
    have hstep := ppmDiscOff_strict_window_step hvalp (by rw [hpR]; exact hR₀_pos) hu_cb hg_pos
      hg_prod hhv_pos h2_lo h2_hi hd0_pi4 hd1_pi4
    rcases hstep with h1 | h2 | ⟨h3a, h3b, h3c, h3d, h3e, h3f, h3g, h3h, h3i⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ⟨h3a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      · rwa [hpR] at h3b
      · have hsum_lt : (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) < E' / 2 := by
          have h4T : (4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi =
              (2 * Real.pi * M_B + 1) * T := by
            rw [mul_assoc (4 * Real.pi * M_B + 2), he_eq]; ring
          have hlt1 : 2 * Real.pi * M_B + 1 < 24 * M_B := by
            nlinarith only [Real.pi_lt_four, hMB_ge]
          have hlt2 : (2 * Real.pi * M_B + 1) * T < (24 * M_B) * T :=
            mul_lt_mul_of_pos_right hlt1 hT_pos
          have h24T : (24 * M_B) * T = E' / 2 := by
            rw [hT_eq]; field_simp [(by linarith only [hMB_ge] : (0 : ℝ) < M_B).ne']; ring
          linarith only [hsum_d, h4T, hlt2, h24T]
        exact lt_trans h3c hsum_lt
      · rwa [hpr0, hBp] at h3d
      · rwa [hpr1, hBp] at h3e
      · rwa [hpr0, hBp, hpR] at h3f
      · rwa [hpr1, hBp, hpR] at h3g
      · rwa [hpr2, hBp] at h3h
      · rwa [hpr2, hpR, hpr0, hpr1, hBp] at h3i
  rcases hw.2.1 with hd0_sm | hd1_sm
  · have hd₀_4e : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε| ≤ 4 * (e₀ + e₁) * Real.pi := by
      rw [hpe0] at hd0_sm
      exact hδ_le_of _ (le_trans hd0_sm (by gcongr; exact le_max_left _ _))
    rcases le_or_gt cut (Real.pi - (ppmAng1 p u).im) with hd1_big | hd1_sm
    · obtain ⟨s_min, hs_def⟩ : ∃ s_min : ℝ, s_min = 8 * M_B * (e₀ + e₁) * Real.pi := ⟨_, rfl⟩
      have hs_pos : 0 < s_min := by rw [hs_def]; positivity
      have hs_sin : s_min ≤ Real.sin (Real.pi - (ppmAng1 p u).im) := by
        have hd₁_nn : 0 ≤ Real.pi - (ppmAng1 p u).im := by
          linarith only [h1_cb.2, ppmAHi1_lt_pi hvalp]
        have hd₁_pi : Real.pi - (ppmAng1 p u).im ≤ Real.pi := by
          linarith only [h1_cb.1, hALo1_gt, hsub_pos]
        have hsin_ge := sin_ge_two_div_pi_mul_min hd₁_nn hd₁_pi
        have hmin_ge : cut ≤ min (Real.pi - (ppmAng1 p u).im)
            (Real.pi - (Real.pi - (ppmAng1 p u).im)) := by
          refine le_min hd1_big ?_
          have hlt : (a₀ + a₁ - Real.pi) / 2 < Real.pi - (Real.pi - (ppmAng1 p u).im) := by
            linarith only [h1_cb.1, hALo1_gt]
          linarith only [hcut_sub, hlt, hsub_pos]
        have hs_eq : (2 / Real.pi) * cut = s_min := by
          rw [hcut_def, hs_def]; field_simp [Real.pi_ne_zero]; ring
        linarith only [hs_eq, hsin_ge,
          mul_le_mul_of_nonneg_left hmin_ge (by positivity : 0 ≤ 2 / Real.pi)]
      have hδ_s_MB : (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|) * M_B < s_min := by
        have h1 : 4 * (e₀ + e₁) * Real.pi * M_B = s_min / 2 := by rw [hs_def]; ring
        have h2 : (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|) * M_B ≤
            4 * (e₀ + e₁) * Real.pi * M_B := by gcongr
        linarith only [h1, h2, hs_pos]
      have hδ_s : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε| ≤ s_min := by
        have h0 : 0 ≤ Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε| := by
          linarith only [h0_cb.2, ppmAHi0_lt_pi hvalp, abs_nonneg ((ppmHv p u).im - ε)]
        calc Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|
            ≤ (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|) * M_B :=
              le_mul_of_one_le_right h0 hMB_ge
          _ ≤ s_min := hδ_s_MB.le
      have hcrit : (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) +
            2 * p.r₂ * p.r₁ * Real.exp (6 * B)) *
            (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|) < g * s_min := by
        rw [hpr0, hpr1, hpr2]
        have h0 : 0 ≤ Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε| := by
          linarith only [h0_cb.2, ppmAHi0_lt_pi hvalp, abs_nonneg ((ppmHv p u).im - ε)]
        have h1 : (32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₁ * Real.exp (6 * B)) *
              (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|) ≤
            (M_B * g) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|) :=
          mul_le_mul_of_nonneg_right hMB_prod.le h0
        have h2 : (M_B * g) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|) < g * s_min := by
          rw [show (M_B * g) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|) =
              g * ((Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|) * M_B) from by ring]
          exact mul_lt_mul_of_pos_left hδ_s_MB hg_pos
        exact lt_of_le_of_lt h1 h2
      have hd₁hv_pos : 0 < Real.pi - (ppmAng1 p u).im - ((ppmHv p u).im - ε) := by
        have hhv_le : (ppmHv p u).im - ε ≤ (9 / 4 : ℝ) * (e₀ + e₁) * Real.pi :=
          (abs_le.mp hhv_eff_abs).2
        have hcut_gt : (9 / 4 : ℝ) * (e₀ + e₁) * Real.pi < cut := by
          rw [hcut_def]
          have h2lt : (9 / 4 : ℝ) < 4 * Real.pi * M_B := by
            nlinarith only [Real.pi_gt_three, hMB_ge]
          have hes : 0 < (e₀ + e₁) * Real.pi := by positivity
          nlinarith only [h2lt, hes]
        linarith only [hd1_big, hhv_le, hcut_gt]
      have hd₁hv_lt : Real.pi - (ppmAng1 p u).im - ((ppmHv p u).im - ε) < Real.pi := by
        have hhv_ge : -((9 / 4 : ℝ) * (e₀ + e₁) * Real.pi) ≤ (ppmHv p u).im - ε :=
          (abs_le.mp hhv_eff_abs).1
        have h2e_le : (9 / 4 : ℝ) * (e₀ + e₁) * Real.pi ≤ (a₀ + a₁ - Real.pi) / 4 := by
          have : (9 / 4 : ℝ) * (e₀ + e₁) * Real.pi ≤ cut := by
            rw [hcut_def]
            have h2le : (9 / 4 : ℝ) ≤ 4 * Real.pi * M_B := by
              nlinarith only [Real.pi_gt_three, hMB_ge]
            have hes : 0 < (e₀ + e₁) * Real.pi := by positivity
            nlinarith only [h2le, hes]
          linarith only [this, hcut_sub]
        linarith only [h1_cb.1, hALo1_gt, hhv_ge, h2e_le, hsub_pos]
      exact Or.inl (ppmDiscOff_quadCrit_021 hvalp hu_cb hg_pos hs_pos hB_ang hg_prod h2_lo h2_hi
        hd₁hv_pos hd₁hv_lt (le_trans hd₀_4e h4e_half) hδ_s hs_sin hcrit)
    · have hd₀_le2 : Real.pi - (ppmAng0 p u).im ≤ 2 * (e₀ + e₁) * Real.pi := by
        have hce : ppmC p * ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
          nlinarith only [hC_lt1, herr_lt_e, herr_nn]
        have he0le : e₀ * Real.pi ≤ (e₀ + e₁) * Real.pi := by nlinarith only [he₁_pos, Real.pi_pos]
        have hpi_nn : 0 ≤ (e₀ + e₁) * Real.pi := by positivity
        rw [hpe0] at hd0_sm
        linarith only [hd0_sm, hce, he0le, hpi_nn]
      have hd₀_pi4 : Real.pi - (ppmAng0 p u).im ≤ Real.pi / 4 := by
        have h1 : 2 * (e₀ + e₁) * Real.pi ≤ cut := by
          rw [hcut_def]
          have h2le : 2 ≤ 4 * Real.pi * M_B := by nlinarith only [Real.pi_gt_three, hMB_ge]
          have hes : 0 < (e₀ + e₁) * Real.pi := by positivity
          nlinarith only [h2le, hes]
        linarith only [hd₀_le2, h1, hcut_pi4]
      have hd₁_pi4 : Real.pi - (ppmAng1 p u).im ≤ Real.pi / 4 := by linarith only [hd1_sm, hcut_pi4]
      have hsum_d : (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ≤
          (4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi := by
        rw [hcut_def] at hd1_sm; linarith only [hd₀_le2, hd1_sm]
      exact hwin_both hd₀_pi4 hd₁_pi4 hsum_d
  · have hd₁_4e : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε| ≤ 4 * (e₀ + e₁) * Real.pi := by
      rw [hpe1] at hd1_sm
      exact hδ_le_of _ (le_trans hd1_sm (by gcongr; exact le_max_right _ _))
    rcases le_or_gt cut (Real.pi - (ppmAng0 p u).im) with hd0_big | hd0_sm
    · obtain ⟨s_min, hs_def⟩ : ∃ s_min : ℝ, s_min = 8 * M_B * (e₀ + e₁) * Real.pi := ⟨_, rfl⟩
      have hs_pos : 0 < s_min := by rw [hs_def]; positivity
      have hs_sin : s_min ≤ Real.sin (Real.pi - (ppmAng0 p u).im) := by
        have hd₀_nn : 0 ≤ Real.pi - (ppmAng0 p u).im := by
          linarith only [h0_cb.2, ppmAHi0_lt_pi hvalp]
        have hd₀_pi : Real.pi - (ppmAng0 p u).im ≤ Real.pi := by
          linarith only [h0_cb.1, hALo0_gt, hsub_pos]
        have hsin_ge := sin_ge_two_div_pi_mul_min hd₀_nn hd₀_pi
        have hmin_ge : cut ≤ min (Real.pi - (ppmAng0 p u).im)
            (Real.pi - (Real.pi - (ppmAng0 p u).im)) := by
          refine le_min hd0_big ?_
          have hlt : (a₀ + a₁ - Real.pi) / 2 < Real.pi - (Real.pi - (ppmAng0 p u).im) := by
            linarith only [h0_cb.1, hALo0_gt]
          linarith only [hcut_sub, hlt, hsub_pos]
        have hs_eq : (2 / Real.pi) * cut = s_min := by
          rw [hcut_def, hs_def]; field_simp [Real.pi_ne_zero]; ring
        linarith only [hs_eq, hsin_ge,
          mul_le_mul_of_nonneg_left hmin_ge (by positivity : 0 ≤ 2 / Real.pi)]
      have hδ_s_MB : (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) * M_B < s_min := by
        have h1 : 4 * (e₀ + e₁) * Real.pi * M_B = s_min / 2 := by rw [hs_def]; ring
        have h2 : (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) * M_B ≤
            4 * (e₀ + e₁) * Real.pi * M_B := by gcongr
        linarith only [h1, h2, hs_pos]
      have hδ_s : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε| ≤ s_min := by
        have h0 : 0 ≤ Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε| := by
          linarith only [h1_cb.2, ppmAHi1_lt_pi hvalp, abs_nonneg ((ppmHv p u).im - ε)]
        calc Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|
            ≤ (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) * M_B :=
              le_mul_of_one_le_right h0 hMB_ge
          _ ≤ s_min := hδ_s_MB.le
      have hcrit : (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) +
            2 * p.r₂ * p.r₀ * Real.exp (6 * B)) *
            (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) < g * s_min := by
        rw [hpr0, hpr1, hpr2]
        have h0 : 0 ≤ Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε| := by
          linarith only [h1_cb.2, ppmAHi1_lt_pi hvalp, abs_nonneg ((ppmHv p u).im - ε)]
        have h1 : (32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₀ * Real.exp (6 * B)) *
              (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) ≤
            (M_B * g) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) :=
          mul_le_mul_of_nonneg_right hMB_prod0.le h0
        have h2 : (M_B * g) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) < g * s_min := by
          rw [show (M_B * g) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) =
              g * ((Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) * M_B) from by ring]
          exact mul_lt_mul_of_pos_left hδ_s_MB hg_pos
        exact lt_of_le_of_lt h1 h2
      have hd₀hv_pos : 0 < Real.pi - (ppmAng0 p u).im - ((ppmHv p u).im - ε) := by
        have hhv_le : (ppmHv p u).im - ε ≤ (9 / 4 : ℝ) * (e₀ + e₁) * Real.pi :=
          (abs_le.mp hhv_eff_abs).2
        have hcut_gt : (9 / 4 : ℝ) * (e₀ + e₁) * Real.pi < cut := by
          rw [hcut_def]
          have h2lt : (9 / 4 : ℝ) < 4 * Real.pi * M_B := by
            nlinarith only [Real.pi_gt_three, hMB_ge]
          have hes : 0 < (e₀ + e₁) * Real.pi := by positivity
          nlinarith only [h2lt, hes]
        linarith only [hd0_big, hhv_le, hcut_gt]
      have hd₀hv_lt : Real.pi - (ppmAng0 p u).im - ((ppmHv p u).im - ε) < Real.pi := by
        have hhv_ge : -((9 / 4 : ℝ) * (e₀ + e₁) * Real.pi) ≤ (ppmHv p u).im - ε :=
          (abs_le.mp hhv_eff_abs).1
        have h2e_le : (9 / 4 : ℝ) * (e₀ + e₁) * Real.pi ≤ (a₀ + a₁ - Real.pi) / 4 := by
          have : (9 / 4 : ℝ) * (e₀ + e₁) * Real.pi ≤ cut := by
            rw [hcut_def]
            have h2le : (9 / 4 : ℝ) ≤ 4 * Real.pi * M_B := by
              nlinarith only [Real.pi_gt_three, hMB_ge]
            have hes : 0 < (e₀ + e₁) * Real.pi := by positivity
            nlinarith only [h2le, hes]
          linarith only [this, hcut_sub]
        linarith only [h0_cb.1, hALo0_gt, hhv_ge, h2e_le, hsub_pos]
      exact Or.inl (ppmDiscOff_quadCrit_120 hvalp hu_cb hg_pos hs_pos hB_ang hg_prod h2_lo h2_hi
        hd₀hv_pos hd₀hv_lt (le_trans hd₁_4e h4e_half) hδ_s hs_sin hcrit)
    · have hd₁_le2 : Real.pi - (ppmAng1 p u).im ≤ 2 * (e₀ + e₁) * Real.pi := by
        have hce : ppmC p * ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
          nlinarith only [hC_lt1, herr_lt_e, herr_nn]
        have he1le : e₁ * Real.pi ≤ (e₀ + e₁) * Real.pi := by nlinarith only [he₀_pos, Real.pi_pos]
        have hpi_nn : 0 ≤ (e₀ + e₁) * Real.pi := by positivity
        rw [hpe1] at hd1_sm
        linarith only [hd1_sm, hce, he1le, hpi_nn]
      have hd₁_pi4 : Real.pi - (ppmAng1 p u).im ≤ Real.pi / 4 := by
        have h1 : 2 * (e₀ + e₁) * Real.pi ≤ cut := by
          rw [hcut_def]
          have h2le : 2 ≤ 4 * Real.pi * M_B := by nlinarith only [Real.pi_gt_three, hMB_ge]
          have hes : 0 < (e₀ + e₁) * Real.pi := by positivity
          nlinarith only [h2le, hes]
        linarith only [hd₁_le2, h1, hcut_pi4]
      have hd₀_pi4 : Real.pi - (ppmAng0 p u).im ≤ Real.pi / 4 := by linarith only [hd0_sm, hcut_pi4]
      have hsum_d : (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ≤
          (4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi := by
        rw [hcut_def] at hd0_sm; linarith only [hd₁_le2, hd0_sm]
      exact hwin_both hd₀_pi4 hd₁_pi4 hsum_d

private lemma arg_sub_mem_Ioo_of_im_neg {R₀ : ℝ} {z : ℂ} (hz : z.im < 0) :
    ((R₀ : ℂ) - z).arg ∈ Set.Ioo 0 Real.pi := by
  have him : 0 < ((R₀ : ℂ) - z).im := by simp [hz]
  refine ⟨?_, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hlt
  · have := (Complex.arg_eq_zero_iff.mp h0).2; linarith
  · have := Complex.arg_neg_iff.mp hlt; linarith

private structure PPMP2Data (W : Fin 3 → ℂ) (M R₂ : ℝ) where
  p : PPMDiscParams
  ε : ℝ
  R₀ : ℝ
  r₀ : ℝ
  r₁ : ℝ
  r₂ : ℝ
  r₀' : ℝ
  r₁' : ℝ
  a₀' : ℝ
  a₁' : ℝ
  E : ℝ
  E' : ℝ
  T : ℝ
  e₀ : ℝ
  e₁ : ℝ
  hvalp : PPMValid p
  hp_zero : ppmDiscOff p ε 0 = W
  hR₀_pos : 0 < R₀
  hpR : p.R = R₀
  hR₀_eq : R₀ = kw58R W - ppmP2DRCap M R₂
  hpr0 : p.r₀ = r₀'
  hpr1 : p.r₁ = r₁'
  hpr2 : p.r₂ = r₂
  hpa0 : p.a₀ = a₀'
  hpa1 : p.a₁ = a₁'
  hpe0 : p.e₀ = e₀
  hpe1 : p.e₁ = e₁
  hBp : ppmBRe p = ppmP2B M R₂
  hr₀_def : r₀ = kw58Rad0 W
  hr₁_def : r₁ = kw58Rad1 W
  hr₂_def : r₂ = ‖W 2‖
  hr₀_pos : 0 < r₀
  hr₁_pos : 0 < r₁
  hr₂_pos : 0 < r₂
  hr0'_ge : r₀ ≤ r₀'
  hr1'_ge : r₁ ≤ r₁'
  hr0'_le : r₀' ≤ r₀ + ppmP2DRCap M R₂
  hr1'_le : r₁' ≤ r₁ + ppmP2DRCap M R₂
  hr₀'_pos : 0 < r₀'
  hr₁'_pos : 0 < r₁'
  ha₀' : a₀' ∈ Set.Ioo 0 Real.pi
  ha₁' : a₁' ∈ Set.Ioo 0 Real.pi
  hsub'_gt : 2 < a₀' + a₁' - Real.pi
  hE_eq : E = 2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)
  hE_pos : 0 < E
  hE_lt : E < ppmP2ECap M R₂
  hE'_eq : E' = 2 * Real.pi - (a₀' + a₁')
  hE'_pos : 0 < E'
  hE'_le : E' ≤ E
  hE'_lt : E' < 1 / 4
  hT_pos : 0 < T
  hT_eq : T = E' / (48 * ppmP2MB M R₂)
  he₀_pos : 0 < e₀
  he₁_pos : 0 < e₁
  he₀_eq_e₁ : e₀ = e₁
  he_eq : (e₀ + e₁) * Real.pi = T / 2
  he_sum_small : e₀ + e₁ ≤ 1 / 8
  herr_lt_e : ppmErr p ≤ (e₀ + e₁) * Real.pi / 100
  herr_nn : 0 ≤ ppmErr p
  hε_nn : 0 ≤ ε
  hε_le_e : ε ≤ (e₀ + e₁) * Real.pi / 4
  hov_sum : 4 * p.ov * Real.pi < (a₀' + a₁' - Real.pi) / 2
  h2_rng : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
    Real.pi < (ppmAng2 p u).im - ε ∧ (ppmAng2 p u).im - ε < 2 * Real.pi
  hr2'_le : r₂ * R₀ ≤ (1 - M⁻¹) * (r₀' * r₁')

private noncomputable def mkPPMP2Data {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict)
    {M R₂ : ℝ} (hM : 2 ≤ M) (hR₂ : 1 ≤ R₂)
    (hr0_lo : M⁻¹ ≤ kw58Rad0 W) (hr1_lo : M⁻¹ ≤ kw58Rad1 W) (hlam_hi : M⁻¹ ≤ 1 - kw58Lam W)
    (hE_lt : 2 * Real.pi - (kw58Ang0 W + kw58Ang1 W) < ppmP2ECap M R₂)
    (hcol : ppmStrictCollar M R₂ < kw58R W)
    (hedge : ppmEdgeRatio M R₂ * (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) <
      min (Real.pi - kw58Ang0 W) (Real.pi - kw58Ang1 W)) :
    PPMP2Data W M R₂ :=
  let hM0 : 0 < M := by linarith only [hM]
  let hM1 : 1 ≤ M := by linarith only [hM]
  let hR₂0 : 0 ≤ R₂ := by linarith only [hR₂]
  let hECap_le : ppmP2ECap M R₂ ≤ 1 / 4 := min_le_left _ _
  let hE_14 : 2 * Real.pi - (kw58Ang0 W + kw58Ang1 W) < 1 / 4 := lt_of_lt_of_le hE_lt hECap_le
  let hspec := kw58R_spec hW
  let R : ℝ := kw58R W
  let r₀ : ℝ := kw58Rad0 W
  let r₁ : ℝ := kw58Rad1 W
  let r₂ : ℝ := ‖W 2‖
  let a₀ : ℝ := kw58Ang0 W
  let a₁ : ℝ := kw58Ang1 W
  let d₀ : ℝ := Real.pi - a₀
  let d₁ : ℝ := Real.pi - a₁
  let E : ℝ := 2 * Real.pi - (a₀ + a₁)
  have h2_ne : W 2 ≠ 0 := fun h => by
    have := hW.1.2.2.2; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hr₀_pos : 0 < r₀ := kw58Rad0_pos hW
  have hr₁_pos : 0 < r₁ := kw58Rad1_pos hW
  have hr₂_pos : 0 < r₂ := norm_pos_iff.mpr h2_ne
  have ha₀ : a₀ ∈ Set.Ioo 0 Real.pi := kw58Ang0_mem_Ioo hW
  have ha₁ : a₁ ∈ Set.Ioo 0 Real.pi := kw58Ang1_mem_Ioo hW
  have hd₀_pos : 0 < d₀ := sub_pos.mpr ha₀.2
  have hd₁_pos : 0 < d₁ := sub_pos.mpr ha₁.2
  have hE_pos : 0 < E := by dsimp [E]; linarith only [ha₀.2, ha₁.2]
  have hd₀_pi2 : d₀ ≤ Real.pi / 2 := by
    have h1 : d₀ ≤ E := by dsimp [d₀, d₁, E]; linarith only [hd₁_pos]
    linarith only [h1, hE_14, Real.pi_gt_three]
  have hd₁_pi2 : d₁ ≤ Real.pi / 2 := by
    have h1 : d₁ ≤ E := by dsimp [d₀, d₁, E]; linarith only [hd₀_pos]
    linarith only [h1, hE_14, Real.pi_gt_three]
  have ha₂ : cutArg (W 2) ∈ Set.Ioo (-Real.pi) 0 := cutArg_neg_of_im_pos hW.1.2.2.2
  have ha_eq : cutArg (W 2) = a₀ + a₁ - 2 * Real.pi := by
    have him := hspec.2
    rw [kw58MixedSumLog_im 0 1 2 hspec.1 W] at him
    change a₀ + a₁ - cutArg (W 2) = 2 * Real.pi at him
    linarith only [him]
  let ΔR : ℝ := ppmP2DRCap M R₂
  have hΔR_pos : 0 < ΔR := ppmP2DRCap_pos hM1 hR₂0
  have hΔR_col : ΔR ≤ ppmStrictCollar M R₂ / 2 := min_le_left _ _
  have hΔR_cap : ΔR ≤ 1 / (8 * Real.pi * M * 48 * ppmP2MB M R₂) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  let R₀ : ℝ := R - ΔR
  have hR₀_pos : 0 < R₀ := by
    have hcol2 := ppmStrictCollar_pos hM1 hR₂0
    dsimp [R₀, R]; linarith only [hcol, hΔR_col, hcol2]
  let B_box : ℝ := ppmP2B M R₂
  let MB_box : ℝ := ppmP2MB M R₂
  have hB_box_ge : 12 ≤ B_box := ppmP2B_ge_12 M R₂
  have hMB_box_ge : 1 ≤ MB_box := ppmP2MB_ge_one hM0.le hR₂0
  have hMB_box_pos : 0 < MB_box := by linarith only [hMB_box_ge]
  have hW0_eq : W 0 = (R : ℂ) + (r₀ : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := by
    have hpol := Complex.norm_mul_exp_arg_mul_I ((R : ℂ) - W 0)
    change (r₀ : ℂ) * Complex.exp ((a₀ : ℂ) * Complex.I) = (R : ℂ) - W 0 at hpol
    have hex : Complex.exp (-((d₀ : ℂ) * Complex.I)) = -Complex.exp ((a₀ : ℂ) * Complex.I) := by
      dsimp [d₀]
      rw [show -(((Real.pi - a₀ : ℝ) : ℂ) * Complex.I) =
          ((a₀ : ℂ) * Complex.I) + (-((Real.pi : ℂ) * Complex.I)) from by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    rw [hex]
    calc W 0 = (R : ℂ) - ((R : ℂ) - W 0) := by ring
      _ = (R : ℂ) - (r₀ : ℂ) * Complex.exp ((a₀ : ℂ) * Complex.I) := by rw [hpol]
      _ = (R : ℂ) + (r₀ : ℂ) * (-Complex.exp ((a₀ : ℂ) * Complex.I)) := by ring
  have hW1_eq : W 1 = (R : ℂ) + (r₁ : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) := by
    have hpol := Complex.norm_mul_exp_arg_mul_I ((R : ℂ) - W 1)
    change (r₁ : ℂ) * Complex.exp ((a₁ : ℂ) * Complex.I) = (R : ℂ) - W 1 at hpol
    have hex : Complex.exp (-((d₁ : ℂ) * Complex.I)) = -Complex.exp ((a₁ : ℂ) * Complex.I) := by
      dsimp [d₁]
      rw [show -(((Real.pi - a₁ : ℝ) : ℂ) * Complex.I) =
          ((a₁ : ℂ) * Complex.I) + (-((Real.pi : ℂ) * Complex.I)) from by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    rw [hex]
    calc W 1 = (R : ℂ) - ((R : ℂ) - W 1) := by ring
      _ = (R : ℂ) - (r₁ : ℂ) * Complex.exp ((a₁ : ℂ) * Complex.I) := by rw [hpol]
      _ = (R : ℂ) + (r₁ : ℂ) * (-Complex.exp ((a₁ : ℂ) * Complex.I)) := by ring
  have hRW0_eq : (R₀ : ℂ) - W 0 =
      -(((ΔR : ℝ) : ℂ) + (r₀ : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))) := by
    dsimp [R₀]; rw [hW0_eq]; push_cast; ring
  have hRW1_eq : (R₀ : ℂ) - W 1 =
      -(((ΔR : ℝ) : ℂ) + (r₁ : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))) := by
    dsimp [R₀]; rw [hW1_eq]; push_cast; ring
  let r₀' : ℝ := ‖(R₀ : ℂ) - W 0‖
  let r₁' : ℝ := ‖(R₀ : ℂ) - W 1‖
  let a₀' : ℝ := ((R₀ : ℂ) - W 0).arg
  let a₁' : ℝ := ((R₀ : ℂ) - W 1).arg
  let d₀' : ℝ := Real.pi - a₀'
  let d₁' : ℝ := Real.pi - a₁'
  have hr0'_ge : r₀ ≤ r₀' := by
    dsimp [r₀']; rw [hRW0_eq]; exact norm_neg_add_cexp_neg_ge hd₀_pos hd₀_pi2 hΔR_pos.le
  have hr1'_ge : r₁ ≤ r₁' := by
    dsimp [r₁']; rw [hRW1_eq]; exact norm_neg_add_cexp_neg_ge hd₁_pos hd₁_pi2 hΔR_pos.le
  have hr0'_le : r₀' ≤ r₀ + ΔR := by
    dsimp [r₀']; rw [hRW0_eq]; exact norm_neg_add_cexp_neg_le hΔR_pos.le hr₀_pos.le
  have hr1'_le : r₁' ≤ r₁ + ΔR := by
    dsimp [r₁']; rw [hRW1_eq]; exact norm_neg_add_cexp_neg_le hΔR_pos.le hr₁_pos.le
  have hr₀'_pos : 0 < r₀' := lt_of_lt_of_le hr₀_pos hr0'_ge
  have hr₁'_pos : 0 < r₁' := lt_of_lt_of_le hr₁_pos hr1'_ge
  have ha₀' : a₀' ∈ Set.Ioo 0 Real.pi := arg_sub_mem_Ioo_of_im_neg hW.1.2.1
  have ha₁' : a₁' ∈ Set.Ioo 0 Real.pi := arg_sub_mem_Ioo_of_im_neg hW.1.2.2.1
  have harg0_b :
      0 ≤ a₀' - (Real.pi - d₀) ∧ a₀' - (Real.pi - d₀) ≤ (Real.pi / 2) * (ΔR / r₀) * d₀ := by
    have h := arg_neg_add_cexp_neg_sub_le hr₀_pos hd₀_pos hd₀_pi2 hΔR_pos.le
    rwa [← hRW0_eq] at h
  have harg1_b :
      0 ≤ a₁' - (Real.pi - d₁) ∧ a₁' - (Real.pi - d₁) ≤ (Real.pi / 2) * (ΔR / r₁) * d₁ := by
    have h := arg_neg_add_cexp_neg_sub_le hr₁_pos hd₁_pos hd₁_pi2 hΔR_pos.le
    rwa [← hRW1_eq] at h
  have hpi2M : (Real.pi / 2) * M * ΔR ≤ 1 / (16 * 48 * MB_box) := by
    have h1 : (Real.pi / 2) * M * ΔR ≤
        (Real.pi / 2) * M * (1 / (8 * Real.pi * M * 48 * MB_box)) :=
      mul_le_mul_of_nonneg_left hΔR_cap (by positivity)
    have h2 : (Real.pi / 2) * M * (1 / (8 * Real.pi * M * 48 * MB_box)) =
        1 / (16 * 48 * MB_box) := by
      field_simp [Real.pi_ne_zero, hM0.ne', hMB_box_pos.ne']; ring
    linarith only [h1, h2]
  have hd0_diff_nn : 0 ≤ d₀ - d₀' := by change 0 ≤ d₀ - (Real.pi - a₀'); linarith only [harg0_b.1]
  have hd1_diff_nn : 0 ≤ d₁ - d₁' := by change 0 ≤ d₁ - (Real.pi - a₁'); linarith only [harg1_b.1]
  have hd0_diff_le : d₀ - d₀' ≤ (Real.pi / 2) * M * ΔR * d₀ := by
    have hinv_r0 : ΔR / r₀ ≤ M * ΔR := by
      rw [div_eq_mul_inv, mul_comm ΔR r₀⁻¹]
      exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ hr₀_pos hM0).mpr hr0_lo) hΔR_pos.le
    have h1 : d₀ - d₀' ≤ (Real.pi / 2) * (ΔR / r₀) * d₀ := by
      change d₀ - (Real.pi - a₀') ≤ _; linarith only [harg0_b.2]
    have h2 : (Real.pi / 2) * (ΔR / r₀) * d₀ ≤ (Real.pi / 2) * (M * ΔR) * d₀ := by gcongr
    linarith only [h1, h2]
  have hd1_diff_le : d₁ - d₁' ≤ (Real.pi / 2) * M * ΔR * d₁ := by
    have hinv_r1 : ΔR / r₁ ≤ M * ΔR := by
      rw [div_eq_mul_inv, mul_comm ΔR r₁⁻¹]
      exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ hr₁_pos hM0).mpr hr1_lo) hΔR_pos.le
    have h1 : d₁ - d₁' ≤ (Real.pi / 2) * (ΔR / r₁) * d₁ := by
      change d₁ - (Real.pi - a₁') ≤ _; linarith only [harg1_b.2]
    have h2 : (Real.pi / 2) * (ΔR / r₁) * d₁ ≤ (Real.pi / 2) * (M * ΔR) * d₁ := by gcongr
    linarith only [h1, h2]
  let ε : ℝ := (d₀ - d₀') + (d₁ - d₁')
  have hε_nn : 0 ≤ ε := by dsimp [ε]; linarith only [hd0_diff_nn, hd1_diff_nn]
  have hε_le_E : ε ≤ E / (16 * 48 * MB_box) := by
    have h1 : ε ≤ (Real.pi / 2) * M * ΔR * E := by
      dsimp [ε, E, d₀, d₁]; linarith only [hd0_diff_le, hd1_diff_le]
    have h2 : (Real.pi / 2) * M * ΔR * E ≤ (1 / (16 * 48 * MB_box)) * E :=
      mul_le_mul_of_nonneg_right hpi2M hE_pos.le
    have h3 : (1 / (16 * 48 * MB_box)) * E = E / (16 * 48 * MB_box) := by ring
    linarith only [h1, h2, h3]
  have hε_half : ε ≤ E / 2 :=
    le_trans hε_le_E (div_le_div_of_nonneg_left hE_pos.le (by norm_num)
      (by nlinarith only [hMB_box_ge]))
  let E' : ℝ := 2 * Real.pi - (a₀' + a₁')
  have hE'_pos : 0 < E' := by dsimp [E']; linarith only [ha₀'.2, ha₁'.2]
  have hE'_eq_E : E' = E - ε := by dsimp [E', E, ε, d₀, d₁, d₀', d₁']; ring
  have hE'_ge : E / 2 ≤ E' := by linarith only [hE'_eq_E, hε_half]
  have hE'_le : E' ≤ E := by linarith only [hE'_eq_E, hε_nn]
  have hE'_lt : E' < 1 / 4 := lt_of_le_of_lt hE'_le hE_14
  have hsub'_gt : 2 < a₀' + a₁' - Real.pi := by
    have : a₀' + a₁' - Real.pi = Real.pi - E' := by dsimp [E']; ring
    linarith only [this, hE'_lt, Real.pi_gt_three]
  have hε_div_E' : ε ≤ E' / (8 * 48 * MB_box) := by
    have h1 : E / (16 * 48 * MB_box) ≤ (2 * E') / (16 * 48 * MB_box) :=
      div_le_div_of_nonneg_right (by linarith only [hE'_ge]) (by positivity)
    have h2 : (2 * E') / (16 * 48 * MB_box) = E' / (8 * 48 * MB_box) := by
      field_simp [hMB_box_pos.ne']; ring
    linarith only [hε_le_E, h1, h2]
  have hd0'_ge : d₀ / 2 ≤ d₀' := by
    have h1 : (Real.pi / 2) * M * ΔR * d₀ ≤ (1 / 2 : ℝ) * d₀ :=
      mul_le_mul_of_nonneg_right (le_trans hpi2M (one_div_le_one_div_of_le (by norm_num)
        (by nlinarith only [hMB_box_ge]))) hd₀_pos.le
    linarith only [hd0_diff_le, h1]
  have hd1'_ge : d₁ / 2 ≤ d₁' := by
    have h1 : (Real.pi / 2) * M * ΔR * d₁ ≤ (1 / 2 : ℝ) * d₁ :=
      mul_le_mul_of_nonneg_right (le_trans hpi2M (one_div_le_one_div_of_le (by norm_num)
        (by nlinarith only [hMB_box_ge]))) hd₁_pos.le
    linarith only [hd1_diff_le, h1]
  have hr2'_le : r₂ * R₀ ≤ (1 - M⁻¹) * (r₀' * r₁') := by
    have h1 : kw58Lam W ≤ 1 - M⁻¹ := by linarith only [hlam_hi]
    change r₂ * R / (r₀ * r₁) ≤ 1 - M⁻¹ at h1
    have hr2R_le : r₂ * R ≤ (1 - M⁻¹) * (r₀ * r₁) :=
      (div_le_iff₀ (mul_pos hr₀_pos hr₁_pos)).mp h1
    have h1M_nn : 0 ≤ 1 - M⁻¹ := by
      have : M⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith only [hM]
      linarith only [this]
    have hr01_le : r₀ * r₁ ≤ r₀' * r₁' := mul_le_mul hr0'_ge hr1'_ge hr₁_pos.le hr₀'_pos.le
    have hR₀_le : r₂ * R₀ ≤ r₂ * R :=
      mul_le_mul_of_nonneg_left (by dsimp [R₀]; linarith only [hΔR_pos]) hr₂_pos.le
    exact le_trans hR₀_le (le_trans hr2R_le (mul_le_mul_of_nonneg_left hr01_le h1M_nn))
  have hr2'_le1 : r₂ * R₀ ≤ r₀' * r₁' := by
    have hM_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr hM0.le
    have hnn : 0 ≤ r₀' * r₁' := (mul_pos hr₀'_pos hr₁'_pos).le
    exact le_trans hr2'_le (by nlinarith only [hM_nn, hnn])
  let ov : ℝ := ppmP2OvLo M R₂
  have hov_pos : 0 < ov := ppmP2OvLo_pos hM0 hR₂0
  have hov_lt : ov < 1 / 20 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hov_sum : 4 * ov * Real.pi < (a₀' + a₁' - Real.pi) / 2 := by
    have h1 : ov ≤ 1 / (8 * Real.pi) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : 4 * ov * Real.pi ≤ 1 / 2 :=
      calc 4 * ov * Real.pi ≤ 4 * (1 / (8 * Real.pi)) * Real.pi := by gcongr
        _ = 1 / 2 := by field_simp [Real.pi_ne_zero]; ring
    linarith only [h2, hsub'_gt]
  have hov_gap : 2 * ov ≤ (9 / 20 : ℝ) * min (Real.pi - a₀') (Real.pi - a₁') /
      (2 * Real.pi - (a₀' + a₁')) := by
    have h1 : ov ≤ (9 / 80 : ℝ) * ppmEdgeRatio M R₂ :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hm'_ge : (1 / 2 : ℝ) * min d₀ d₁ ≤ min d₀' d₁' :=
      le_min (le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
          (by linarith only [hd0'_ge]))
        (le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
          (by linarith only [hd1'_ge]))
    have hc_ge : (1 / 2 : ℝ) * ppmEdgeRatio M R₂ ≤ min d₀' d₁' / E' := by
      rw [le_div_iff₀ hE'_pos]
      calc (1 / 2 : ℝ) * ppmEdgeRatio M R₂ * E'
          ≤ (1 / 2 : ℝ) * ppmEdgeRatio M R₂ * E :=
            mul_le_mul_of_nonneg_left hE'_le (mul_nonneg (by norm_num)
              (ppmEdgeRatio_pos hM0 hR₂0).le)
        _ = (1 / 2 : ℝ) * (ppmEdgeRatio M R₂ * E) := by ring
        _ ≤ (1 / 2 : ℝ) * min d₀ d₁ := mul_le_mul_of_nonneg_left hedge.le (by norm_num)
        _ ≤ min d₀' d₁' := hm'_ge
    calc 2 * ov ≤ 2 * ((9 / 80 : ℝ) * ppmEdgeRatio M R₂) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (9 / 20 : ℝ) * ((1 / 2 : ℝ) * ppmEdgeRatio M R₂) := by ring
      _ ≤ (9 / 20 : ℝ) * (min d₀' d₁' / E') := mul_le_mul_of_nonneg_left hc_ge (by norm_num)
      _ = (9 / 20 : ℝ) * min (Real.pi - a₀') (Real.pi - a₁') / (2 * Real.pi - (a₀' + a₁')) := by
        dsimp only [d₀', d₁', E']; ring
  let T : ℝ := E' / (48 * MB_box)
  let e₀ : ℝ := T / (4 * Real.pi)
  let e₁ : ℝ := T / (4 * Real.pi)
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have he₀_pos : 0 < e₀ := by dsimp [e₀]; positivity
  have he₁_pos : 0 < e₁ := by dsimp [e₁]; positivity
  have he_eq : (e₀ + e₁) * Real.pi = T / 2 := by
    dsimp [e₀, e₁]; field_simp [Real.pi_ne_zero]; ring
  have he_sum_small : e₀ + e₁ ≤ 1 / 8 := by
    have h1 : e₀ + e₁ = T / (2 * Real.pi) := by dsimp [e₀, e₁]; ring
    have hT14 : T ≤ 1 / 4 := by
      dsimp [T]
      calc E' / (48 * MB_box) ≤ (1 / 4) / (48 * 1) :=
            div_le_div₀ (by positivity) hE'_lt.le (by positivity) (by nlinarith only [hMB_box_ge])
        _ ≤ 1 / 4 := by norm_num
    rw [h1]
    calc T / (2 * Real.pi) ≤ (1 / 4 : ℝ) / (2 * Real.pi) := by gcongr
      _ ≤ (1 / 4 : ℝ) / 2 := by gcongr; linarith only [Real.pi_gt_three]
      _ = 1 / 8 := by norm_num
  have hMB_edge : 400 * M ^ 3 * (M ^ 2 + R₂ * M + 1) ≤ MB_box := by
    have hexp4 : (4 : ℝ) ≤ Real.exp (4 * B_box) := by
      linarith only [show (49 : ℝ) ≤ 1 + 4 * B_box from by linarith only [hB_box_ge],
        Real.add_one_le_exp (4 * B_box)]
    have hexp6 : (4 : ℝ) ≤ Real.exp (6 * B_box) := by
      linarith only [show (73 : ℝ) ≤ 1 + 6 * B_box from by linarith only [hB_box_ge],
        Real.add_one_le_exp (6 * B_box)]
    have hsum_ge : M ^ 2 + R₂ * M + 1 ≤ (M + 1) ^ 2 + R₂ * (M + 1) := by
      nlinarith only [hM, hR₂]
    have hprod1 : 4 * (M ^ 2 + R₂ * M + 1) ≤
        (M + 1) ^ 2 * Real.exp (4 * B_box) + R₂ * (M + 1) * Real.exp (6 * B_box) := by
      have h1 : 4 * (M + 1) ^ 2 ≤ (M + 1) ^ 2 * Real.exp (4 * B_box) := by
        nlinarith only [hexp4, sq_nonneg (M + 1)]
      have h2 : 4 * (R₂ * (M + 1)) ≤ R₂ * (M + 1) * Real.exp (6 * B_box) := by
        have hnn : 0 ≤ R₂ * (M + 1) := by positivity
        nlinarith only [hexp6, hnn]
      linarith only [hsum_ge, h1, h2]
    have hprod2 : 400 * M ^ 3 * (M ^ 2 + R₂ * M + 1) ≤
        100 * M * ((M + 1) ^ 2 * Real.exp (4 * B_box) +
          R₂ * (M + 1) * Real.exp (6 * B_box)) * M ^ 2 := by
      have heq : 100 * M * (4 * (M ^ 2 + R₂ * M + 1)) * M ^ 2 =
          400 * M ^ 3 * (M ^ 2 + R₂ * M + 1) := by ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod1 (by positivity)) (sq_nonneg M)
    change _ ≤ ppmP2MB M R₂
    dsimp [ppmP2MB]
    linarith only [hprod2]
  have he_half : T / 4 ≤ min d₀' d₁' / 2 := by
    have h1 : (1 / 4 : ℝ) * ppmEdgeRatio M R₂ * E' ≤ min d₀' d₁' / 2 := by
      have hm'_ge : (1 / 2 : ℝ) * min d₀ d₁ ≤ min d₀' d₁' :=
        le_min (le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
            (by linarith only [hd0'_ge]))
          (le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
            (by linarith only [hd1'_ge]))
      have hc : ppmEdgeRatio M R₂ * E' ≤ 2 * min d₀' d₁' :=
        calc ppmEdgeRatio M R₂ * E' ≤ ppmEdgeRatio M R₂ * E :=
              mul_le_mul_of_nonneg_left hE'_le (ppmEdgeRatio_pos hM0 hR₂0).le
          _ ≤ min d₀ d₁ := hedge.le
          _ ≤ 2 * min d₀' d₁' := by linarith only [hm'_ge]
      linarith only [hc]
    have h2 : 1 / (192 * MB_box) ≤ (1 / 4 : ℝ) * ppmEdgeRatio M R₂ := by
      dsimp [ppmEdgeRatio]
      have hmul : 4 * (200 * M ^ 3 * (M ^ 2 + R₂ * M + 1)) ≤ 192 * MB_box :=
        calc 4 * (200 * M ^ 3 * (M ^ 2 + R₂ * M + 1))
            = 2 * (400 * M ^ 3 * (M ^ 2 + R₂ * M + 1)) := by ring
          _ ≤ 2 * MB_box := by gcongr
          _ ≤ 192 * MB_box := by nlinarith only [hMB_box_ge]
      calc 1 / (192 * MB_box) ≤ 1 / (4 * (200 * M ^ 3 * (M ^ 2 + R₂ * M + 1))) :=
            one_div_le_one_div_of_le (by positivity) hmul
        _ = (1 / 4 : ℝ) * (1 / (200 * M ^ 3 * (M ^ 2 + R₂ * M + 1))) := by
          have hx : (0 : ℝ) < 200 * M ^ 3 * (M ^ 2 + R₂ * M + 1) := by positivity [hM0, hR₂0]
          field_simp [hx.ne']
    have hT4 : T / 4 = E' * (1 / (192 * MB_box)) := by dsimp [T]; ring
    have h2' := mul_le_mul_of_nonneg_left h2 hE'_pos.le
    linarith only [hT4, h2', h1]
  have he₀_half : e₀ * Real.pi ≤ (Real.pi - a₀') / 2 := by
    have h1 : e₀ * Real.pi = T / 4 := by dsimp [e₀]; field_simp [Real.pi_ne_zero]
    rw [h1]; exact le_trans he_half (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have he₁_half : e₁ * Real.pi ≤ (Real.pi - a₁') / 2 := by
    have h1 : e₁ * Real.pi = T / 4 := by dsimp [e₁]; field_simp [Real.pi_ne_zero]
    rw [h1]; exact le_trans he_half (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  let spec := exists_ppmValid_of_e0_e1 (R := R₀) hR₀_pos.le hr₀'_pos hr₁'_pos hr₂_pos hr2'_le1
    ha₀' ha₁' (by linarith only [hsub'_gt]) hov_pos hov_lt hov_sum hov_gap
    he₀_pos he₁_pos he_sum_small he₀_half he₁_half
  let ρ : ℝ := spec.choose
  let K : ℕ := spec.choose_spec.choose
  let p : PPMDiscParams := ⟨R₀, r₀', r₁', r₂, a₀', a₁', ov, e₀, e₁, ρ, ov / 10, K⟩
  have hvalp : PPMValid p := spec.choose_spec.choose_spec.1
  have herr_tightp : ppmErr p ≤ min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100) :=
    spec.choose_spec.choose_spec.2
  have hp_zero : ppmDiscOff p ε 0 = W := by
    have h00 := ppmDisc_zero hvalp
    ext k; fin_cases k
    · dsimp [ppmDiscOff]; rw [h00]; dsimp [ppmDisc]
      change (R₀ : ℂ) - (r₀' : ℂ) * Complex.exp (Complex.I * (a₀' : ℂ)) = W 0
      have hpol := Complex.norm_mul_exp_arg_mul_I ((R₀ : ℂ) - W 0)
      change (r₀' : ℂ) * Complex.exp ((a₀' : ℂ) * Complex.I) = (R₀ : ℂ) - W 0 at hpol
      rw [mul_comm Complex.I (a₀' : ℂ), hpol]; ring
    · dsimp [ppmDiscOff]; rw [h00]; dsimp [ppmDisc]
      change (R₀ : ℂ) - (r₁' : ℂ) * Complex.exp (Complex.I * (a₁' : ℂ)) = W 1
      have hpol := Complex.norm_mul_exp_arg_mul_I ((R₀ : ℂ) - W 1)
      change (r₁' : ℂ) * Complex.exp ((a₁' : ℂ) * Complex.I) = (R₀ : ℂ) - W 1 at hpol
      rw [mul_comm Complex.I (a₁' : ℂ), hpol]; ring
    · dsimp [ppmDiscOff]; rw [h00]; dsimp [ppmDisc]
      change -(r₂ : ℂ) * Complex.exp (Complex.I * ((a₀' : ℂ) + (a₁' : ℂ))) *
        Complex.exp (-((ε : ℂ) * Complex.I)) = W 2
      have hpol := Complex.norm_mul_exp_arg_mul_I (-W 2)
      have h2 : ‖-W 2‖ = r₂ := norm_neg (W 2)
      have ha : (-W 2).arg = cutArg (W 2) := rfl
      rw [h2, ha, ha_eq] at hpol
      have hexp : Complex.exp (((a₀ + a₁ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((a₀ + a₁ : ℝ) : ℂ) * Complex.I) := by
        rw [show ((a₀ + a₁ - 2 * Real.pi : ℝ) : ℂ) * Complex.I =
            ((a₀ + a₁ : ℝ) : ℂ) * Complex.I + (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I)) from by
              push_cast; ring,
          Complex.exp_add, Complex.exp_neg, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I =
            2 * Real.pi * Complex.I from by push_cast; ring,
          Complex.exp_two_pi_mul_I, inv_one, mul_one]
      rw [hexp] at hpol
      have hsum_eq : (a₀' : ℂ) + (a₁' : ℂ) - (ε : ℂ) = (a₀ : ℂ) + (a₁ : ℂ) := by
        have hr_eq : a₀' + a₁' - ε = a₀ + a₁ := by
          dsimp [ε, d₀, d₁, d₀', d₁']; ring
        exact_mod_cast hr_eq
      rw [mul_assoc, ← Complex.exp_add,
        show Complex.I * ((a₀' : ℂ) + (a₁' : ℂ)) + -((ε : ℂ) * Complex.I) =
          ((a₀' : ℂ) + (a₁' : ℂ) - (ε : ℂ)) * Complex.I from by ring, hsum_eq,
        show ((a₀ : ℂ) + (a₁ : ℂ)) * Complex.I = ((a₀ + a₁ : ℝ) : ℂ) * Complex.I from by
          push_cast; ring]
      calc -(r₂ : ℂ) * Complex.exp (((a₀ + a₁ : ℝ) : ℂ) * Complex.I)
          = -((r₂ : ℂ) * Complex.exp (((a₀ + a₁ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = -(-W 2) := by rw [hpol]
        _ = W 2 := neg_neg _
  have herr_lt_e : ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
    have h1 : ppmErr p ≤ e₀ * Real.pi / 100 := le_trans herr_tightp (min_le_left _ _)
    have h2 : e₀ * Real.pi / 100 ≤ (e₀ + e₁) * Real.pi / 100 := by
      gcongr; linarith only [he₁_pos]
    exact le_trans h1 h2
  have herr_nn : 0 ≤ ppmErr p := by
    dsimp [ppmErr]
    have h1 : 0 < 1 - p.ρ := sub_pos.mpr hvalp.hρ_hi
    have h2 : 0 < 1 + p.ρ := by linarith only [hvalp.hρ_lo]
    have h3 : 0 < Real.sin (Real.pi * (p.ov / 10)) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith only [Real.pi_pos, hvalp.hov_pos])
        (by nlinarith only [Real.pi_pos, hvalp.hov_lt])
    positivity
  have hε_le_e : ε ≤ (e₀ + e₁) * Real.pi / 4 := by
    have h1 : E' / (8 * 48 * MB_box) = (e₀ + e₁) * Real.pi / 4 := by
      rw [he_eq]; dsimp [T]; field_simp [hMB_box_pos.ne']; ring
    linarith only [hε_div_E', h1]
  have h2_rng : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      Real.pi < (ppmAng2 p u).im - ε ∧ (ppmAng2 p u).im - ε < 2 * Real.pi := by
    intro u hu_cb
    have h2_im := ppmAng2_im_mem_Ioo_closedBall hvalp hu_cb
    have hmin_pos : 0 < min ((p.e₀ + p.e₁) * Real.pi / 80) ((2 * Real.pi - (p.a₀ + p.a₁)) / 4) :=
      lt_min (by positivity [hvalp.he₀_pos, hvalp.he₁_pos, Real.pi_pos])
        (by linarith [hvalp.ha₀_lt, hvalp.ha₁_lt])
    refine ⟨?_, by linarith [h2_im.2, hmin_pos, hε_nn]⟩
    have h4 : (1 / 2 : ℝ) < (p.a₀ + p.a₁ - Real.pi) / 4 := by
      change (1 / 2 : ℝ) < (a₀' + a₁' - Real.pi) / 4; linarith only [hsub'_gt]
    have hε_sm : ε < 1 / 2 := by linarith only [hε_half, hE_14]
    linarith [h2_im.1, h4, hε_sm]
  { p := p, ε := ε, R₀ := R₀, r₀ := r₀, r₁ := r₁, r₂ := r₂, r₀' := r₀', r₁' := r₁',
    a₀' := a₀', a₁' := a₁', E := E, E' := E', T := T, e₀ := e₀, e₁ := e₁,
    hvalp := hvalp, hp_zero := hp_zero, hR₀_pos := hR₀_pos, hpR := rfl, hR₀_eq := rfl,
    hpr0 := rfl, hpr1 := rfl, hpr2 := rfl, hpa0 := rfl, hpa1 := rfl, hpe0 := rfl, hpe1 := rfl,
    hBp := rfl, hr₀_def := rfl, hr₁_def := rfl, hr₂_def := rfl, hr₀_pos := hr₀_pos,
    hr₁_pos := hr₁_pos, hr₂_pos := hr₂_pos, hr0'_ge := hr0'_ge, hr1'_ge := hr1'_ge,
    hr0'_le := hr0'_le, hr1'_le := hr1'_le, hr₀'_pos := hr₀'_pos, hr₁'_pos := hr₁'_pos,
    ha₀' := ha₀', ha₁' := ha₁', hsub'_gt := hsub'_gt, hE_eq := rfl, hE_pos := hE_pos,
    hE_lt := hE_lt, hE'_eq := rfl, hE'_pos := hE'_pos, hE'_le := hE'_le, hE'_lt := hE'_lt,
    hT_pos := hT_pos, hT_eq := rfl, he₀_pos := he₀_pos, he₁_pos := he₁_pos, he_eq := he_eq,
    he_sum_small := he_sum_small, herr_lt_e := herr_lt_e, herr_nn := herr_nn, hε_nn := hε_nn,
    hε_le_e := hε_le_e, hov_sum := hov_sum, h2_rng := h2_rng, hr2'_le := hr2'_le,
    he₀_eq_e₁ := rfl }

private lemma ppmP2_sphere_bounds {W : Fin 3 → ℂ} {M R₂ : ℝ} (d : PPMP2Data W M R₂)
    (hM : 2 ≤ M) (hR₂ : 1 ≤ R₂) (hr0_lo : M⁻¹ ≤ kw58Rad0 W) (hr0_hi : kw58Rad0 W ≤ M)
    (hr1_lo : M⁻¹ ≤ kw58Rad1 W) (hr1_hi : kw58Rad1 W ≤ M) (hr2_hi : ‖W 2‖ ≤ R₂)
    {u : ℂ} (hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1) :
    ∃ g : ℝ, 0 < g ∧
      d.p.r₂ * Real.exp (ppmHv d.p u).re * d.p.R ≤ d.p.r₀ * d.p.r₁ - g ∧
      32 * max d.r₀' d.r₁' ^ 2 * Real.exp (4 * ppmP2B M R₂) +
        2 * d.r₂ * d.r₁' * Real.exp (6 * ppmP2B M R₂) < ppmP2MB M R₂ * g ∧
      32 * max d.r₀' d.r₁' ^ 2 * Real.exp (4 * ppmP2B M R₂) +
        2 * d.r₂ * d.r₀' * Real.exp (6 * ppmP2B M R₂) < ppmP2MB M R₂ * g ∧
      (|(ppmAng0 d.p u).re| ≤ ppmP2B M R₂ ∧ |(ppmAng1 d.p u).re| ≤ ppmP2B M R₂ ∧
        |(ppmHv d.p u).re| ≤ ppmP2B M R₂) ∧
      |(ppmHv d.p u).im - d.ε| ≤ (9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi ∧
      4 * (d.e₀ + d.e₁) * Real.pi ≤ 1 / 2 ∧
      (d.a₀' + d.a₁' - Real.pi) / 2 < ppmALo0 d.p ∧
      (d.a₀' + d.a₁' - Real.pi) / 2 < ppmALo1 d.p := by
  have hM0 : 0 < M := by linarith only [hM]
  have hR₂0 : 0 ≤ R₂ := by linarith only [hR₂]
  let B_box : ℝ := ppmP2B M R₂
  let MB_box : ℝ := ppmP2MB M R₂
  have hB_box_ge : 12 ≤ B_box := ppmP2B_ge_12 M R₂
  have hB_box_pos : 0 < B_box := by linarith only [hB_box_ge]
  have hMB_box_ge : 1 ≤ MB_box := ppmP2MB_ge_one hM0.le hR₂0
  have hMB_box_pos : 0 < MB_box := by linarith only [hMB_box_ge]
  have hB_ang : |(ppmAng0 d.p u).re| ≤ B_box ∧ |(ppmAng1 d.p u).re| ≤ B_box ∧
      |(ppmHv d.p u).re| ≤ B_box := by
    have hre := ppmAng_re_abs_le d.hvalp hu_cb
    have hC1 : ppmC d.p < 1 := ppmC_lt_one d.hvalp
    have hCH1 : 2 * ppmCH d.p ≤ 1 / 4 := by
      have hch : ppmCH d.p = (39 / 40 : ℝ) * (d.e₀ + d.e₁) := by
        dsimp [ppmCH]; rw [d.hpe0, d.hpe1]
      linarith only [hch, d.he_sum_small]
    rw [d.hBp] at hre
    exact ⟨le_trans hre.1 (mul_le_of_le_one_left hB_box_pos.le hC1.le),
      le_trans hre.2.1 (mul_le_of_le_one_left hB_box_pos.le hC1.le),
      le_trans hre.2.2 (mul_le_of_le_one_left hB_box_pos.le (by linarith only [hCH1]))⟩
  let g : ℝ := M⁻¹ / 2 * (d.r₀' * d.r₁')
  have hg_pos : 0 < g := by dsimp [g]; positivity [d.hr₀'_pos, d.hr₁'_pos]
  have hg_prod : d.p.r₂ * Real.exp (ppmHv d.p u).re * d.p.R ≤ d.p.r₀ * d.p.r₁ - g := by
    rw [d.hpR, d.hpr2, d.hpr0, d.hpr1]
    have hexp_bound : Real.exp (ppmHv d.p u).re ≤ 1 + M⁻¹ / 2 := by
      have hre := ppmAng_re_abs_le d.hvalp hu_cb
      have hhv_le : (ppmHv d.p u).re ≤ 2 * ppmCH d.p * B_box := by
        rw [d.hBp] at hre; exact (abs_le.mp hre.2.2).2
      have hTB : d.T * B_box ≤ M⁻¹ * Real.pi / 4 := by
        have hE_cap : d.E ≤ 12 * Real.pi * MB_box / (M * B_box) :=
          le_trans d.hE_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
        have h1 : d.T * B_box = d.E' * B_box / (48 * MB_box) := by rw [d.hT_eq]; ring
        have h2 : d.E' * B_box ≤ 12 * Real.pi * MB_box * M⁻¹ :=
          calc d.E' * B_box ≤ d.E * B_box := mul_le_mul_of_nonneg_right d.hE'_le hB_box_pos.le
            _ ≤ (12 * Real.pi * MB_box / (M * B_box)) * B_box :=
                mul_le_mul_of_nonneg_right hE_cap hB_box_pos.le
            _ = 12 * Real.pi * MB_box * M⁻¹ := by field_simp [hM0.ne', hB_box_pos.ne']
        rw [h1]
        calc d.E' * B_box / (48 * MB_box) ≤ (12 * Real.pi * MB_box * M⁻¹) / (48 * MB_box) :=
              div_le_div_of_nonneg_right h2 (by positivity)
          _ = M⁻¹ * Real.pi / 4 := by field_simp [hMB_box_pos.ne']; ring
      have hch_le : 2 * ppmCH d.p * B_box ≤ M⁻¹ / 4 := by
        have hch : 2 * ppmCH d.p = (39 / 40 : ℝ) * (d.T / Real.pi) := by
          dsimp [ppmCH]; rw [d.hpe0, d.hpe1]; have hsum := d.he_eq
          field_simp [Real.pi_ne_zero]; linarith only [hsum]
        have h1 : (d.T / Real.pi) * B_box ≤ M⁻¹ / 4 := by
          rw [show (d.T / Real.pi) * B_box = (d.T * B_box) / Real.pi from by ring,
            div_le_iff₀ Real.pi_pos]
          linarith only [hTB]
        have heq : 2 * ppmCH d.p * B_box = (39 / 40 : ℝ) * ((d.T / Real.pi) * B_box) := by
          rw [hch]; ring
        linarith only [heq, h1, inv_pos.mpr hM0]
      have hch_12 : 2 * ppmCH d.p * B_box ≤ 1 / 2 := by
        have hM12 : M⁻¹ ≤ 1 / 2 := by rw [inv_le_iff_one_le_mul₀ hM0]; linarith only [hM]
        linarith only [hch_le, hM12]
      rcases le_or_gt (ppmHv d.p u).re 0 with hneg | hpos
      · have hexp1 : Real.exp (ppmHv d.p u).re ≤ 1 := Real.exp_le_one_iff.mpr hneg
        linarith only [hexp1, inv_pos.mpr hM0]
      · exact le_trans (real_exp_le_one_add_two_mul hpos.le (le_trans hhv_le hch_12))
          (by linarith only [hhv_le, hch_le])
    have hlam_prod : (1 - M⁻¹) * (1 + M⁻¹ / 2) ≤ 1 - M⁻¹ / 2 := by
      nlinarith only [sq_nonneg (M⁻¹)]
    have h1M_nn : 0 ≤ 1 - M⁻¹ := by
      have : M⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith only [hM]
      linarith only [this]
    calc d.r₂ * Real.exp (ppmHv d.p u).re * d.R₀ = (d.r₂ * d.R₀) * Real.exp (ppmHv d.p u).re := by
          ring
      _ ≤ ((1 - M⁻¹) * (d.r₀' * d.r₁')) * (1 + M⁻¹ / 2) :=
          mul_le_mul d.hr2'_le hexp_bound (Real.exp_pos _).le
            (mul_nonneg h1M_nn (mul_pos d.hr₀'_pos d.hr₁'_pos).le)
      _ = (1 - M⁻¹) * (1 + M⁻¹ / 2) * (d.r₀' * d.r₁') := by ring
      _ ≤ (1 - M⁻¹ / 2) * (d.r₀' * d.r₁') :=
          mul_le_mul_of_nonneg_right hlam_prod (mul_pos d.hr₀'_pos d.hr₁'_pos).le
      _ = d.r₀' * d.r₁' - g := by dsimp [g]; ring
  have hΔR_one : ppmP2DRCap M R₂ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr0'_ub : d.r₀' ≤ M + 1 := by
    have : d.r₀ ≤ M := by rw [d.hr₀_def]; exact hr0_hi
    linarith only [d.hr0'_le, this, hΔR_one]
  have hr1'_ub : d.r₁' ≤ M + 1 := by
    have : d.r₁ ≤ M := by rw [d.hr₁_def]; exact hr1_hi
    linarith only [d.hr1'_le, this, hΔR_one]
  have hr01_lo : M⁻¹ ^ 2 ≤ d.r₀' * d.r₁' := by
    have h0 : M⁻¹ ≤ d.r₀ := by rw [d.hr₀_def]; exact hr0_lo
    have h1 : M⁻¹ ≤ d.r₁ := by rw [d.hr₁_def]; exact hr1_lo
    rw [sq]; exact mul_le_mul (le_trans h0 d.hr0'_ge) (le_trans h1 d.hr1'_ge)
      (inv_nonneg.mpr hM0.le) d.hr₀'_pos.le
  have hMB_gt : 64 * M * ((M + 1) ^ 2 * Real.exp (4 * B_box) +
      R₂ * (M + 1) * Real.exp (6 * B_box)) * M ^ 2 < MB_box := by
    dsimp [MB_box, ppmP2MB]
    have hpos : 0 < M * ((M + 1) ^ 2 * Real.exp (4 * B_box) +
        R₂ * (M + 1) * Real.exp (6 * B_box)) * M ^ 2 := by positivity
    linarith only [hpos]
  have hg_ge : M⁻¹ ^ 3 / 2 ≤ g := by
    dsimp [g]
    have : M⁻¹ / 2 * M⁻¹ ^ 2 ≤ M⁻¹ / 2 * (d.r₀' * d.r₁') :=
      mul_le_mul_of_nonneg_left hr01_lo (by positivity)
    linarith only [this, show M⁻¹ / 2 * M⁻¹ ^ 2 = M⁻¹ ^ 3 / 2 from by ring]
  have hRHS_gt : 32 * ((M + 1) ^ 2 * Real.exp (4 * B_box) +
      R₂ * (M + 1) * Real.exp (6 * B_box)) < MB_box * (M⁻¹ ^ 3 / 2) := by
    have heq : 64 * M * ((M + 1) ^ 2 * Real.exp (4 * B_box) +
          R₂ * (M + 1) * Real.exp (6 * B_box)) * M ^ 2 * (M⁻¹ ^ 3 / 2) =
        32 * ((M + 1) ^ 2 * Real.exp (4 * B_box) +
          R₂ * (M + 1) * Real.exp (6 * B_box)) := by
      field_simp [hM0.ne']; ring
    rw [← heq]
    exact mul_lt_mul_of_pos_right hMB_gt (by positivity)
  have hRHS_le : MB_box * (M⁻¹ ^ 3 / 2) ≤ MB_box * g :=
    mul_le_mul_of_nonneg_left hg_ge hMB_box_pos.le
  have hsq : max d.r₀' d.r₁' ^ 2 ≤ (M + 1) ^ 2 := by
    have hnn : 0 ≤ max d.r₀' d.r₁' := le_max_of_le_left d.hr₀'_pos.le
    have hrmax : max d.r₀' d.r₁' ≤ M + 1 := max_le hr0'_ub hr1'_ub
    gcongr
  have hMB_prod : 32 * max d.r₀' d.r₁' ^ 2 * Real.exp (4 * B_box) +
      2 * d.r₂ * d.r₁' * Real.exp (6 * B_box) < MB_box * g := by
    have h1 : 32 * max d.r₀' d.r₁' ^ 2 * Real.exp (4 * B_box) ≤
        32 * ((M + 1) ^ 2 * Real.exp (4 * B_box)) := by
      nlinarith only [hsq, Real.exp_pos (4 * B_box)]
    have h2 : 2 * d.r₂ * d.r₁' * Real.exp (6 * B_box) ≤
        32 * (R₂ * (M + 1) * Real.exp (6 * B_box)) := by
      have hr2' : d.r₂ ≤ R₂ := by rw [d.hr₂_def]; exact hr2_hi
      have hr2r1 : d.r₂ * d.r₁' ≤ R₂ * (M + 1) :=
        mul_le_mul hr2' hr1'_ub d.hr₁'_pos.le hR₂0
      have hnn : 0 ≤ d.r₂ * d.r₁' := (mul_pos d.hr₂_pos d.hr₁'_pos).le
      nlinarith only [hr2r1, hnn, Real.exp_pos (6 * B_box)]
    linarith only [h1, h2, hRHS_gt, hRHS_le]
  have hMB_prod0 : 32 * max d.r₀' d.r₁' ^ 2 * Real.exp (4 * B_box) +
      2 * d.r₂ * d.r₀' * Real.exp (6 * B_box) < MB_box * g := by
    have h1 : 32 * max d.r₀' d.r₁' ^ 2 * Real.exp (4 * B_box) ≤
        32 * ((M + 1) ^ 2 * Real.exp (4 * B_box)) := by
      nlinarith only [hsq, Real.exp_pos (4 * B_box)]
    have h2 : 2 * d.r₂ * d.r₀' * Real.exp (6 * B_box) ≤
        32 * (R₂ * (M + 1) * Real.exp (6 * B_box)) := by
      have hr2' : d.r₂ ≤ R₂ := by rw [d.hr₂_def]; exact hr2_hi
      have hr2r0 : d.r₂ * d.r₀' ≤ R₂ * (M + 1) :=
        mul_le_mul hr2' hr0'_ub d.hr₀'_pos.le hR₂0
      have hnn : 0 ≤ d.r₂ * d.r₀' := (mul_pos d.hr₂_pos d.hr₀'_pos).le
      nlinarith only [hr2r0, hnn, Real.exp_pos (6 * B_box)]
    linarith only [h1, h2, hRHS_gt, hRHS_le]
  have hhv_eff_abs : |(ppmHv d.p u).im - d.ε| ≤ (9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi := by
    have h1 := ppmHv_abs_im_le_closedBall d.hvalp hu_cb
    rw [d.hpe0, d.hpe1] at h1
    rw [abs_le]
    have h2 := abs_le.mp h1
    constructor <;> linarith only [h2.1, h2.2, d.hε_nn, d.hε_le_e]
  have h4e_half : 4 * (d.e₀ + d.e₁) * Real.pi ≤ 1 / 2 := by
    have h1 : 4 * (d.e₀ + d.e₁) * Real.pi = 2 * d.T := by rw [mul_assoc 4, d.he_eq]; ring
    have hT_le : d.T ≤ 1 / 192 := by
      rw [d.hT_eq]
      calc d.E' / (48 * MB_box) ≤ (1 / 4) / (48 * 1) :=
            div_le_div₀ (by positivity) d.hE'_lt.le (by positivity) (by nlinarith only [hMB_box_ge])
        _ = 1 / 192 := by norm_num
    linarith only [h1, hT_le]
  have hALo0_gt : (d.a₀' + d.a₁' - Real.pi) / 2 < ppmALo0 d.p := by
    have hs := ppmASum_ge d.hvalp
    have heq : ppmALo0 d.p = ppmASum d.p - ppmAHi1 d.p := rfl
    have hA1 : ppmAHi1 d.p = Real.pi - d.e₁ * Real.pi := by
      dsimp [ppmAHi1]; rw [d.hpe1]; ring
    rw [d.hpa0, d.hpa1] at hs
    linarith only [hs, heq, hA1, d.hov_sum, mul_pos d.he₁_pos Real.pi_pos]
  have hALo1_gt : (d.a₀' + d.a₁' - Real.pi) / 2 < ppmALo1 d.p := by
    have hs := ppmASum_ge d.hvalp
    have heq : ppmALo1 d.p = ppmASum d.p - ppmAHi0 d.p := rfl
    have hA0 : ppmAHi0 d.p = Real.pi - d.e₀ * Real.pi := by
      dsimp [ppmAHi0]; rw [d.hpe0]; ring
    rw [d.hpa0, d.hpa1] at hs
    linarith only [hs, heq, hA0, d.hov_sum, mul_pos d.he₀_pos Real.pi_pos]
  exact ⟨g, hg_pos, hg_prod, hMB_prod, hMB_prod0, hB_ang, hhv_eff_abs, h4e_half,
    hALo0_gt, hALo1_gt⟩

private lemma ppmP2_plateau1_branch {W : Fin 3 → ℂ} {M R₂ : ℝ} (d : PPMP2Data W M R₂)
    (hM : 2 ≤ M) (hR₂ : 1 ≤ R₂) {u : ℂ} {t g : ℝ}
    (hu_eq : u = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))
    (hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1)
    (hg_pos : 0 < g) (hg_prod : d.p.r₂ * Real.exp (ppmHv d.p u).re * d.p.R ≤ d.p.r₀ * d.p.r₁ - g)
    (hMB_prod : 32 * max d.r₀' d.r₁' ^ 2 * Real.exp (4 * ppmP2B M R₂) +
      2 * d.r₂ * d.r₁' * Real.exp (6 * ppmP2B M R₂) < ppmP2MB M R₂ * g)
    (hB_ang : |(ppmAng0 d.p u).re| ≤ ppmP2B M R₂ ∧ |(ppmAng1 d.p u).re| ≤ ppmP2B M R₂ ∧
      |(ppmHv d.p u).re| ≤ ppmP2B M R₂)
    (hhv_eff_abs : |(ppmHv d.p u).im - d.ε| ≤ (9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi)
    (h4e_half : 4 * (d.e₀ + d.e₁) * Real.pi ≤ 1 / 2)
    (hp1 : 6 * d.p.ov / 5 ≤ t ∧ t ≤ ppmFHi0 d.p - 6 * d.p.ov / 5) :
    ppmDiscOff d.p d.ε u ∈ m5D1Domain3 := by
  have hM0 : 0 < M := by linarith only [hM]
  have hR₂0 : 0 ≤ R₂ := by linarith only [hR₂]
  have hMB_box_ge : 1 ≤ ppmP2MB M R₂ := ppmP2MB_ge_one hM0.le hR₂0
  have hMB_box_pos : 0 < ppmP2MB M R₂ := by linarith only [hMB_box_ge]
  have hC_lt1 : ppmC d.p < 1 := ppmC_lt_one d.hvalp
  have h0_cb := ppmAng0_im_mem_Ioo d.hvalp hu_cb
  have hb := ppmDisc_plateau1_bounds d.hvalp hp1.1 hp1.2
  change _ at hb; dsimp only at hb; rw [← hu_eq] at hb
  have hδ_4e : Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε| ≤
      4 * (d.e₀ + d.e₁) * Real.pi := by
    have hce : ppmC d.p * ppmErr d.p ≤ (d.e₀ + d.e₁) * Real.pi / 100 := by
      nlinarith only [hC_lt1, d.herr_lt_e, d.herr_nn]
    have he0le : d.e₀ * Real.pi ≤ (d.e₀ + d.e₁) * Real.pi := by
      nlinarith only [d.he₁_pos, Real.pi_pos]
    have hpi_nn : 0 ≤ (d.e₀ + d.e₁) * Real.pi := by
      positivity [d.he₀_pos, d.he₁_pos, Real.pi_pos]
    have hb1 : Real.pi - (ppmAng0 d.p u).im ≤ d.e₀ * Real.pi + ppmC d.p * ppmErr d.p := by
      simpa [d.hpe0] using hb.1
    linarith only [hb1, hce, he0le, hhv_eff_abs, hpi_nn]
  have hδ_le' : Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε| ≤ 1 / 2 :=
    le_trans hδ_4e h4e_half
  have hd₁_lo : d.E' / 4 ≤ Real.pi - (ppmAng1 d.p u).im := by
    have hce : ppmC d.p * ppmErr d.p ≤ (d.e₀ + d.e₁) * Real.pi / 100 := by
      nlinarith only [hC_lt1, d.herr_lt_e, d.herr_nn]
    have hT_E48 : d.T ≤ d.E' / 48 := by
      rw [d.hT_eq]
      exact div_le_div_of_nonneg_left d.hE'_pos.le (by norm_num) (by linarith only [hMB_box_ge])
    have he0pi : d.e₀ * Real.pi ≤ d.T / 4 := by
      have hpi : d.e₀ * Real.pi = d.e₁ * Real.pi := by rw [d.he₀_eq_e₁]
      linarith only [d.he_eq, hpi]
    have hep_E : (d.e₀ + d.e₁) * Real.pi ≤ d.E' / 96 := by rw [d.he_eq]; linarith only [hT_E48]
    have hb21 : Real.pi - ppmALo1 d.p - ppmC d.p * ppmErr d.p ≤ Real.pi - (ppmAng1 d.p u).im :=
      hb.2.1
    have hb4 := hb.2.2.2.2
    rw [d.hpa0, d.hpa1, ← d.hE'_eq, d.hpe0] at hb4
    linarith only [hb21, hb4, hce, he0pi, hT_E48, hep_E, d.hE'_pos]
  have hd₁_up : Real.pi - (ppmAng1 d.p u).im < Real.pi - (d.a₀' + d.a₁' - Real.pi) / 2 := by
    have h21 := hb.2.2.1; have h22 := hb.2.2.2.1; rw [d.hpa0, d.hpa1] at h22
    linarith only [h21, h22]
  have hd₁_nn : 0 ≤ Real.pi - (ppmAng1 d.p u).im := by linarith only [hd₁_lo, d.hE'_pos]
  have hd₁_pi : Real.pi - (ppmAng1 d.p u).im ≤ Real.pi := by linarith only [hd₁_up, d.hsub'_gt]
  let s_min : ℝ := (2 / Real.pi) * (d.E' / 4)
  have hs_pos : 0 < s_min := by dsimp [s_min]; positivity [d.hE'_pos]
  have hs_sin : s_min ≤ Real.sin (Real.pi - (ppmAng1 d.p u).im) := by
    have hsin_ge := sin_ge_two_div_pi_mul_min hd₁_nn hd₁_pi
    have hmin_ge : d.E' / 4 ≤ min (Real.pi - (ppmAng1 d.p u).im)
        (Real.pi - (Real.pi - (ppmAng1 d.p u).im)) := by
      refine le_min hd₁_lo ?_
      have hsub_ge : (d.a₀' + d.a₁' - Real.pi) / 2 ≤ Real.pi - (Real.pi - (ppmAng1 d.p u).im) := by
        linarith only [hd₁_up]
      linarith only [hsub_ge, d.hsub'_gt, d.hE'_lt]
    exact le_trans (mul_le_mul_of_nonneg_left hmin_ge (by positivity)) hsin_ge
  have hδ_s_MB : (Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε|) * ppmP2MB M R₂ <
      s_min := by
    have h4e : 4 * (d.e₀ + d.e₁) * Real.pi * ppmP2MB M R₂ = 2 * d.T * ppmP2MB M R₂ := by
      rw [mul_assoc 4, d.he_eq]; ring
    have h2T : 2 * d.T * ppmP2MB M R₂ = d.E' / 24 := by
      rw [d.hT_eq]; field_simp [hMB_box_pos.ne']; ring
    have hs_eq : s_min = d.E' / (2 * Real.pi) := by dsimp [s_min]; ring
    have h24_lt : d.E' / 24 < d.E' / (2 * Real.pi) :=
      div_lt_div_of_pos_left d.hE'_pos (by positivity) (by linarith only [Real.pi_lt_four])
    calc (Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε|) * ppmP2MB M R₂
        ≤ 4 * (d.e₀ + d.e₁) * Real.pi * ppmP2MB M R₂ := by gcongr
      _ = d.E' / 24 := by rw [h4e, h2T]
      _ < s_min := by rw [hs_eq]; exact h24_lt
  have hδ_s : Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε| ≤ s_min := by
    have h0 : 0 ≤ Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε| := by
      linarith only [h0_cb.2, ppmAHi0_lt_pi d.hvalp, abs_nonneg ((ppmHv d.p u).im - d.ε)]
    calc Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε|
        ≤ (Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε|) * ppmP2MB M R₂ :=
          le_mul_of_one_le_right h0 hMB_box_ge
      _ ≤ s_min := hδ_s_MB.le
  have hcrit : (32 * max d.p.r₀ d.p.r₁ ^ 2 * Real.exp (4 * ppmP2B M R₂) +
        2 * d.p.r₂ * d.p.r₁ * Real.exp (6 * ppmP2B M R₂)) *
        (Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε|) < g * s_min := by
    rw [d.hpr0, d.hpr1, d.hpr2]
    have h0 : 0 ≤ Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε| := by
      linarith only [h0_cb.2, ppmAHi0_lt_pi d.hvalp, abs_nonneg ((ppmHv d.p u).im - d.ε)]
    have h1 : (32 * max d.r₀' d.r₁' ^ 2 * Real.exp (4 * ppmP2B M R₂) +
          2 * d.r₂ * d.r₁' * Real.exp (6 * ppmP2B M R₂)) *
          (Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε|) ≤
        (ppmP2MB M R₂ * g) * (Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε|) :=
      mul_le_mul_of_nonneg_right hMB_prod.le h0
    have h2 : (ppmP2MB M R₂ * g) * (Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε|) <
        g * s_min := by
      rw [show (ppmP2MB M R₂ * g) * (Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε|) =
          g * ((Real.pi - (ppmAng0 d.p u).im + |(ppmHv d.p u).im - d.ε|) * ppmP2MB M R₂) from by
            ring]
      exact mul_lt_mul_of_pos_left hδ_s_MB hg_pos
    exact lt_of_le_of_lt h1 h2
  have hd₁hv_pos : 0 < Real.pi - (ppmAng1 d.p u).im - ((ppmHv d.p u).im - d.ε) := by
    have hhv_le : (ppmHv d.p u).im - d.ε ≤ (9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi :=
      (abs_le.mp hhv_eff_abs).2
    have h94 : (9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi = (9 / 8 : ℝ) * d.T := by
      rw [mul_assoc (9 / 4 : ℝ), d.he_eq]; ring
    have hT_E : d.T ≤ d.E' / 48 := by
      rw [d.hT_eq]
      exact div_le_div_of_nonneg_left d.hE'_pos.le (by norm_num) (by linarith only [hMB_box_ge])
    linarith only [hd₁_lo, hhv_le, h94, hT_E, d.hE'_pos]
  have hd₁hv_lt : Real.pi - (ppmAng1 d.p u).im - ((ppmHv d.p u).im - d.ε) < Real.pi := by
    have hhv_ge : -((9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi) ≤ (ppmHv d.p u).im - d.ε :=
      (abs_le.mp hhv_eff_abs).1
    have h94 : (9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi = (9 / 8 : ℝ) * d.T := by
      rw [mul_assoc (9 / 4 : ℝ), d.he_eq]; ring
    have hT_E : d.T ≤ d.E' / 48 := by
      rw [d.hT_eq]
      exact div_le_div_of_nonneg_left d.hE'_pos.le (by norm_num) (by linarith only [hMB_box_ge])
    linarith only [hd₁_up, hhv_ge, h94, hT_E, d.hE'_lt, d.hsub'_gt]
  exact ppmDiscOff_quadCrit_021 d.hvalp hu_cb hg_pos hs_pos hB_ang hg_prod
    (d.h2_rng u hu_cb).1 (d.h2_rng u hu_cb).2 hd₁hv_pos hd₁hv_lt hδ_le' hδ_s hs_sin hcrit

private lemma ppmP2_plateau2_branch {W : Fin 3 → ℂ} {M R₂ : ℝ} (d : PPMP2Data W M R₂)
    (hM : 2 ≤ M) (hR₂ : 1 ≤ R₂) {u : ℂ} {t g : ℝ}
    (hu_eq : u = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))
    (hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1)
    (hg_pos : 0 < g) (hg_prod : d.p.r₂ * Real.exp (ppmHv d.p u).re * d.p.R ≤ d.p.r₀ * d.p.r₁ - g)
    (hMB_prod0 : 32 * max d.r₀' d.r₁' ^ 2 * Real.exp (4 * ppmP2B M R₂) +
      2 * d.r₂ * d.r₀' * Real.exp (6 * ppmP2B M R₂) < ppmP2MB M R₂ * g)
    (hB_ang : |(ppmAng0 d.p u).re| ≤ ppmP2B M R₂ ∧ |(ppmAng1 d.p u).re| ≤ ppmP2B M R₂ ∧
      |(ppmHv d.p u).re| ≤ ppmP2B M R₂)
    (hhv_eff_abs : |(ppmHv d.p u).im - d.ε| ≤ (9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi)
    (h4e_half : 4 * (d.e₀ + d.e₁) * Real.pi ≤ 1 / 2)
    (hp2 : ppmFHi0 d.p + d.p.ov / 5 ≤ t ∧ t ≤ 1 - d.p.ov / 5) :
    ppmDiscOff d.p d.ε u ∈ m5D1Domain3 := by
  have hM0 : 0 < M := by linarith only [hM]
  have hR₂0 : 0 ≤ R₂ := by linarith only [hR₂]
  have hMB_box_ge : 1 ≤ ppmP2MB M R₂ := ppmP2MB_ge_one hM0.le hR₂0
  have hMB_box_pos : 0 < ppmP2MB M R₂ := by linarith only [hMB_box_ge]
  have hC_lt1 : ppmC d.p < 1 := ppmC_lt_one d.hvalp
  have h1_cb := ppmAng1_im_mem_Ioo d.hvalp hu_cb
  have hb := ppmDisc_plateau2_bounds d.hvalp hp2.1 hp2.2
  change _ at hb; dsimp only at hb; rw [← hu_eq] at hb
  have hδ_4e : Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε| ≤
      4 * (d.e₀ + d.e₁) * Real.pi := by
    have hce : ppmC d.p * ppmErr d.p ≤ (d.e₀ + d.e₁) * Real.pi / 100 := by
      nlinarith only [hC_lt1, d.herr_lt_e, d.herr_nn]
    have he1le : d.e₁ * Real.pi ≤ (d.e₀ + d.e₁) * Real.pi := by
      nlinarith only [d.he₀_pos, Real.pi_pos]
    have hpi_nn : 0 ≤ (d.e₀ + d.e₁) * Real.pi := by
      positivity [d.he₀_pos, d.he₁_pos, Real.pi_pos]
    have hb1 : Real.pi - (ppmAng1 d.p u).im ≤ d.e₁ * Real.pi + ppmC d.p * ppmErr d.p := by
      simpa [d.hpe1] using hb.1
    linarith only [hb1, hce, he1le, hhv_eff_abs, hpi_nn]
  have hδ_le' : Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε| ≤ 1 / 2 :=
    le_trans hδ_4e h4e_half
  have hd₀_lo : d.E' / 4 ≤ Real.pi - (ppmAng0 d.p u).im := by
    have hce : ppmC d.p * ppmErr d.p ≤ (d.e₀ + d.e₁) * Real.pi / 100 := by
      nlinarith only [hC_lt1, d.herr_lt_e, d.herr_nn]
    have hT_E48 : d.T ≤ d.E' / 48 := by
      rw [d.hT_eq]
      exact div_le_div_of_nonneg_left d.hE'_pos.le (by norm_num) (by linarith only [hMB_box_ge])
    have he1pi : d.e₁ * Real.pi ≤ d.T / 4 := by
      have hpi : d.e₀ * Real.pi = d.e₁ * Real.pi := by rw [d.he₀_eq_e₁]
      linarith only [d.he_eq, hpi]
    have hep_E : (d.e₀ + d.e₁) * Real.pi ≤ d.E' / 96 := by rw [d.he_eq]; linarith only [hT_E48]
    have hb21 : Real.pi - ppmALo0 d.p - ppmC d.p * ppmErr d.p ≤ Real.pi - (ppmAng0 d.p u).im :=
      hb.2.1
    have hb4 := hb.2.2.2.2
    rw [d.hpa0, d.hpa1, ← d.hE'_eq, d.hpe1] at hb4
    linarith only [hb21, hb4, hce, he1pi, hT_E48, hep_E, d.hE'_pos]
  have hd₀_up : Real.pi - (ppmAng0 d.p u).im < Real.pi - (d.a₀' + d.a₁' - Real.pi) / 2 := by
    have h21 := hb.2.2.1; have h22 := hb.2.2.2.1; rw [d.hpa0, d.hpa1] at h22
    linarith only [h21, h22]
  have hd₀_nn : 0 ≤ Real.pi - (ppmAng0 d.p u).im := by linarith only [hd₀_lo, d.hE'_pos]
  have hd₀_pi : Real.pi - (ppmAng0 d.p u).im ≤ Real.pi := by linarith only [hd₀_up, d.hsub'_gt]
  let s_min : ℝ := (2 / Real.pi) * (d.E' / 4)
  have hs_pos : 0 < s_min := by dsimp [s_min]; positivity [d.hE'_pos]
  have hs_sin : s_min ≤ Real.sin (Real.pi - (ppmAng0 d.p u).im) := by
    have hsin_ge := sin_ge_two_div_pi_mul_min hd₀_nn hd₀_pi
    have hmin_ge : d.E' / 4 ≤ min (Real.pi - (ppmAng0 d.p u).im)
        (Real.pi - (Real.pi - (ppmAng0 d.p u).im)) := by
      refine le_min hd₀_lo ?_
      have hsub_ge : (d.a₀' + d.a₁' - Real.pi) / 2 ≤ Real.pi - (Real.pi - (ppmAng0 d.p u).im) := by
        linarith only [hd₀_up]
      linarith only [hsub_ge, d.hsub'_gt, d.hE'_lt]
    exact le_trans (mul_le_mul_of_nonneg_left hmin_ge (by positivity)) hsin_ge
  have hδ_s_MB : (Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε|) * ppmP2MB M R₂ <
      s_min := by
    have h4e : 4 * (d.e₀ + d.e₁) * Real.pi * ppmP2MB M R₂ = 2 * d.T * ppmP2MB M R₂ := by
      rw [mul_assoc 4, d.he_eq]; ring
    have h2T : 2 * d.T * ppmP2MB M R₂ = d.E' / 24 := by
      rw [d.hT_eq]; field_simp [hMB_box_pos.ne']; ring
    have hs_eq : s_min = d.E' / (2 * Real.pi) := by dsimp [s_min]; ring
    have h24_lt : d.E' / 24 < d.E' / (2 * Real.pi) :=
      div_lt_div_of_pos_left d.hE'_pos (by positivity) (by linarith only [Real.pi_lt_four])
    calc (Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε|) * ppmP2MB M R₂
        ≤ 4 * (d.e₀ + d.e₁) * Real.pi * ppmP2MB M R₂ := by gcongr
      _ = d.E' / 24 := by rw [h4e, h2T]
      _ < s_min := by rw [hs_eq]; exact h24_lt
  have hδ_s : Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε| ≤ s_min := by
    have h0 : 0 ≤ Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε| := by
      linarith only [h1_cb.2, ppmAHi1_lt_pi d.hvalp, abs_nonneg ((ppmHv d.p u).im - d.ε)]
    calc Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε|
        ≤ (Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε|) * ppmP2MB M R₂ :=
          le_mul_of_one_le_right h0 hMB_box_ge
      _ ≤ s_min := hδ_s_MB.le
  have hcrit : (32 * max d.p.r₀ d.p.r₁ ^ 2 * Real.exp (4 * ppmP2B M R₂) +
        2 * d.p.r₂ * d.p.r₀ * Real.exp (6 * ppmP2B M R₂)) *
        (Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε|) < g * s_min := by
    rw [d.hpr0, d.hpr1, d.hpr2]
    have h0 : 0 ≤ Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε| := by
      linarith only [h1_cb.2, ppmAHi1_lt_pi d.hvalp, abs_nonneg ((ppmHv d.p u).im - d.ε)]
    have h1 : (32 * max d.r₀' d.r₁' ^ 2 * Real.exp (4 * ppmP2B M R₂) +
          2 * d.r₂ * d.r₀' * Real.exp (6 * ppmP2B M R₂)) *
          (Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε|) ≤
        (ppmP2MB M R₂ * g) * (Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε|) :=
      mul_le_mul_of_nonneg_right hMB_prod0.le h0
    have h2 : (ppmP2MB M R₂ * g) * (Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε|) <
        g * s_min := by
      rw [show (ppmP2MB M R₂ * g) * (Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε|) =
          g * ((Real.pi - (ppmAng1 d.p u).im + |(ppmHv d.p u).im - d.ε|) * ppmP2MB M R₂) from by
            ring]
      exact mul_lt_mul_of_pos_left hδ_s_MB hg_pos
    exact lt_of_le_of_lt h1 h2
  have hd₀hv_pos : 0 < Real.pi - (ppmAng0 d.p u).im - ((ppmHv d.p u).im - d.ε) := by
    have hhv_le : (ppmHv d.p u).im - d.ε ≤ (9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi :=
      (abs_le.mp hhv_eff_abs).2
    have h94 : (9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi = (9 / 8 : ℝ) * d.T := by
      rw [mul_assoc (9 / 4 : ℝ), d.he_eq]; ring
    have hT_E : d.T ≤ d.E' / 48 := by
      rw [d.hT_eq]
      exact div_le_div_of_nonneg_left d.hE'_pos.le (by norm_num) (by linarith only [hMB_box_ge])
    linarith only [hd₀_lo, hhv_le, h94, hT_E, d.hE'_pos]
  have hd₀hv_lt : Real.pi - (ppmAng0 d.p u).im - ((ppmHv d.p u).im - d.ε) < Real.pi := by
    have hhv_ge : -((9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi) ≤ (ppmHv d.p u).im - d.ε :=
      (abs_le.mp hhv_eff_abs).1
    have h94 : (9 / 4 : ℝ) * (d.e₀ + d.e₁) * Real.pi = (9 / 8 : ℝ) * d.T := by
      rw [mul_assoc (9 / 4 : ℝ), d.he_eq]; ring
    have hT_E : d.T ≤ d.E' / 48 := by
      rw [d.hT_eq]
      exact div_le_div_of_nonneg_left d.hE'_pos.le (by norm_num) (by linarith only [hMB_box_ge])
    linarith only [hd₀_up, hhv_ge, h94, hT_E, d.hE'_lt, d.hsub'_gt]
  exact ppmDiscOff_quadCrit_120 d.hvalp hu_cb hg_pos hs_pos hB_ang hg_prod
    (d.h2_rng u hu_cb).1 (d.h2_rng u hu_cb).2 hd₀hv_pos hd₀hv_lt hδ_le' hδ_s hs_sin hcrit

private lemma exists_ppmDiscOff_strict_phase2_step {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict)
    {M R₂ : ℝ} (hM : 2 ≤ M) (hR₂ : 1 ≤ R₂)
    (hr0_lo : M⁻¹ ≤ kw58Rad0 W) (hr0_hi : kw58Rad0 W ≤ M)
    (hr1_lo : M⁻¹ ≤ kw58Rad1 W) (hr1_hi : kw58Rad1 W ≤ M)
    (hr2_hi : ‖W 2‖ ≤ R₂) (hlam_hi : M⁻¹ ≤ 1 - kw58Lam W)
    (hE_lt : 2 * Real.pi - (kw58Ang0 W + kw58Ang1 W) < ppmP2ECap M R₂) :
    W ∈ ppmEqExtDomain3 ∨ ∃ (p : PPMDiscParams) (ε : ℝ),
      PPMValid p ∧ ppmDiscOff p ε 0 = W ∧
      (∀ u ∈ Metric.closedBall (0 : ℂ) 1, 0 < (ppmDiscOff p ε u 2).im) ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) 1,
        let W' := ppmDiscOff p ε u
        W' ∈ m5D1Domain3 ∨ W' ∈ O_ppm_eq ∨
          (W' ∈ O_ppm_strict ∧ kw58R W' < kw58R W - ppmP2DRCap M R₂ ∧
            2 * Real.pi - (kw58Ang0 W' + kw58Ang1 W') <
              (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) / 2 ∧
            kw58Rad0 W * Real.exp (-((2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) * ppmP2B M R₂)) ≤
              kw58Rad0 W' ∧
            kw58Rad1 W * Real.exp (-((2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) * ppmP2B M R₂)) ≤
              kw58Rad1 W' ∧
            kw58Rad0 W' + kw58R W' ≤ kw58Rad0 W + kw58R W +
              (M + 1) * (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) * ppmP2B M R₂ ∧
            kw58Rad1 W' + kw58R W' ≤ kw58Rad1 W + kw58R W +
              (M + 1) * (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) * ppmP2B M R₂ ∧
            ‖W' 2‖ ≤ ‖W 2‖ * Real.exp (2 * (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) *
              ppmP2B M R₂) ∧
            kw58Lam W' ≤ kw58Lam W * Real.exp ((2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) *
              ppmP2B M R₂))) := by
  have hM0 : 0 < M := by linarith only [hM]
  have hM1 : 1 ≤ M := by linarith only [hM]
  have hR₂0 : 0 ≤ R₂ := by linarith only [hR₂]
  have hE_14 : 2 * Real.pi - (kw58Ang0 W + kw58Ang1 W) < 1 / 4 :=
    lt_of_lt_of_le hE_lt (min_le_left _ _)
  by_cases hcol : kw58R W ≤ ppmStrictCollar M R₂
  · exact Or.inl (mem_ppmEqExtDomain3_of_O_ppm_strict_collar hW hM1 hR₂0 hr0_lo hr0_hi
      hr1_lo hr1_hi hr2_hi hlam_hi hE_14 hcol)
  · push Not at hcol
    by_cases hedge : min (Real.pi - kw58Ang0 W) (Real.pi - kw58Ang1 W) ≤
        ppmEdgeRatio M R₂ * (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W))
    · exact Or.inl (m5D1Domain3_subset_ppmEqExtDomain3
        (mem_m5D1Domain3_of_O_ppm_strict_edge hW hM1 hR₂0 hr0_lo hr0_hi hr1_lo hr1_hi hr2_hi
          hlam_hi hE_14 hedge))
    · push Not at hedge
      let d := mkPPMP2Data hW hM hR₂ hr0_lo hr1_lo hlam_hi hE_lt hcol hedge
      refine Or.inr ⟨d.p, d.ε, d.hvalp, d.hp_zero,
        fun u hu_cb => ppmDiscOff_im2_pos d.hvalp (d.h2_rng u hu_cb).1 (d.h2_rng u hu_cb).2,
        fun u hu => ?_⟩
      obtain ⟨t, ht, hu_eq⟩ := mem_sphere_zero_one_iff_exp hu
      have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, hu_eq, Complex.norm_exp_ofReal_mul_I]
      obtain ⟨g, hg_pos, hg_prod, hMB_prod, hMB_prod0, hB_ang, hhv_eff_abs, h4e_half,
        _, _⟩ := ppmP2_sphere_bounds d hM hR₂ hr0_lo hr0_hi hr1_lo hr1_hi hr2_hi hu_cb
      by_cases hp1 : 6 * d.p.ov / 5 ≤ t ∧ t ≤ ppmFHi0 d.p - 6 * d.p.ov / 5
      · exact Or.inl (ppmP2_plateau1_branch d hM hR₂ hu_eq hu_cb hg_pos hg_prod hMB_prod hB_ang
          hhv_eff_abs h4e_half hp1)
      · by_cases hp2 : ppmFHi0 d.p + d.p.ov / 5 ≤ t ∧ t ≤ 1 - d.p.ov / 5
        · exact Or.inl (ppmP2_plateau2_branch d hM hR₂ hu_eq hu_cb hg_pos hg_prod hMB_prod0 hB_ang
            hhv_eff_abs h4e_half hp2)
        · have hMB_box_ge : 1 ≤ ppmP2MB M R₂ := ppmP2MB_ge_one hM0.le hR₂0
          have hB_box_ge : 12 ≤ ppmP2B M R₂ := ppmP2B_ge_12 M R₂
          have hB_box_pos : 0 < ppmP2B M R₂ := by linarith only [hB_box_ge]
          have hwin := ppmDiscOff_strict_window_branch d.hvalp d.hR₀_pos d.hpR d.hpr0 d.hpr1
            d.hpr2 d.hpa0 d.hpa1 d.hpe0 d.hpe1 d.hBp d.ha₀' d.ha₁'
            (by linarith only [d.hsub'_gt]) d.hov_sum hMB_box_ge d.hE'_eq d.hE'_lt d.hT_pos
            d.hT_eq d.he₀_pos d.he₁_pos d.he_eq d.herr_lt_e (ppmC_lt_one d.hvalp) d.herr_nn
            d.hε_nn d.hε_le_e (d.h2_rng u hu_cb).1 (d.h2_rng u hu_cb).2 hB_ang hg_pos hg_prod
            hMB_prod hMB_prod0 ht hu_eq hu_cb hp1 hp2
          rcases hwin with hD | heq | ⟨hstr, hR_lt, hE_half, h0_lo, h1_lo, h0_hi, h1_hi,
              h2_hi, hlam_w⟩
          · exact Or.inl hD
          · exact Or.inr (Or.inl heq)
          · have hC_le : ppmC d.p ≤ d.E / 2 := by
              have hc1 := ppmC_le_two_pi_sub_div_two d.hvalp
              rw [d.hpa0, d.hpa1, ← d.hE'_eq] at hc1
              linarith only [hc1, d.hE'_le]
            have hCH_le : 2 * ppmCH d.p ≤ d.E := by
              have hch : 2 * ppmCH d.p = (39 / 40 : ℝ) * (d.T / Real.pi) := by
                dsimp [ppmCH]; rw [d.hpe0, d.hpe1]; have hsum := d.he_eq
                field_simp [Real.pi_ne_zero]; linarith only [hsum]
              have hT_E : d.T ≤ d.E / 48 := by
                rw [d.hT_eq]
                exact le_trans (div_le_div_of_nonneg_left d.hE'_pos.le (by norm_num)
                  (by linarith only [hMB_box_ge]))
                  (div_le_div_of_nonneg_right d.hE'_le (by norm_num))
              have h1 : d.T / Real.pi ≤ d.E := by
                have : 1 ≤ Real.pi := by linarith only [Real.pi_gt_three]
                calc d.T / Real.pi ≤ d.T / 1 :=
                      div_le_div_of_nonneg_left d.hT_pos.le zero_lt_one this
                  _ = d.T := div_one _
                  _ ≤ d.E := le_trans hT_E (by linarith only [d.hE_pos])
              linarith only [hch, h1, d.hE_pos]
            have hEB_le : d.E * ppmP2B M R₂ ≤ 1 / 4 := by
              have hE_cap : d.E ≤ 1 / (4 * ppmP2B M R₂) :=
                le_trans d.hE_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
              calc d.E * ppmP2B M R₂ ≤ (1 / (4 * ppmP2B M R₂)) * ppmP2B M R₂ :=
                    mul_le_mul_of_nonneg_right hE_cap hB_box_pos.le
                _ = 1 / 4 := by field_simp [hB_box_pos.ne']
            have hCB_nn : 0 ≤ ppmC d.p * ppmP2B M R₂ :=
              mul_nonneg (ppmC_pos d.hvalp).le hB_box_pos.le
            have hCB_le : ppmC d.p * ppmP2B M R₂ ≤ d.E * ppmP2B M R₂ / 2 := by
              nlinarith only [hC_le, hB_box_pos]
            have hexp_le : Real.exp (ppmC d.p * ppmP2B M R₂) ≤ 1 + d.E * ppmP2B M R₂ := by
              have h1 := real_exp_le_one_add_two_mul hCB_nn (by linarith only [hCB_le, hEB_le])
              linarith only [h1, hCB_le]
            have hexp_ge : Real.exp (-(d.E * ppmP2B M R₂)) ≤ Real.exp (-ppmC d.p * ppmP2B M R₂) :=
              Real.exp_le_exp.mpr (by
                have : ppmC d.p ≤ d.E := by linarith only [hC_le, d.hE_pos]
                nlinarith only [this, hB_box_pos])
            have hΔR_one : ppmP2DRCap M R₂ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
            refine Or.inr (Or.inr ⟨hstr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
            · rwa [d.hR₀_eq] at hR_lt
            · rw [← d.hE_eq]; exact lt_of_lt_of_le hE_half
                (div_le_div_of_nonneg_right d.hE'_le (by norm_num))
            · rw [← d.hr₀_def, ← d.hE_eq]
              exact le_trans (mul_le_mul_of_nonneg_right d.hr0'_ge (Real.exp_pos _).le)
                (le_trans (mul_le_mul_of_nonneg_left hexp_ge d.hr₀'_pos.le) h0_lo)
            · rw [← d.hr₁_def, ← d.hE_eq]
              exact le_trans (mul_le_mul_of_nonneg_right d.hr1'_ge (Real.exp_pos _).le)
                (le_trans (mul_le_mul_of_nonneg_left hexp_ge d.hr₁'_pos.le) h1_lo)
            · have hr0'_ub : d.r₀' ≤ M + 1 := by
                have : d.r₀ ≤ M := by rw [d.hr₀_def]; exact hr0_hi
                linarith only [d.hr0'_le, this, hΔR_one]
              have h1 : d.r₀' * Real.exp (ppmC d.p * ppmP2B M R₂) ≤
                  d.r₀' * (1 + d.E * ppmP2B M R₂) :=
                mul_le_mul_of_nonneg_left hexp_le d.hr₀'_pos.le
              have h2 : d.r₀' * (d.E * ppmP2B M R₂) ≤ (M + 1) * (d.E * ppmP2B M R₂) :=
                mul_le_mul_of_nonneg_right hr0'_ub (by positivity [d.hE_pos])
              rw [← d.hr₀_def, ← d.hE_eq]
              linarith only [h0_hi, h1, h2, d.hr0'_le, d.hR₀_eq]
            · have hr1'_ub : d.r₁' ≤ M + 1 := by
                have : d.r₁ ≤ M := by rw [d.hr₁_def]; exact hr1_hi
                linarith only [d.hr1'_le, this, hΔR_one]
              have h1 : d.r₁' * Real.exp (ppmC d.p * ppmP2B M R₂) ≤
                  d.r₁' * (1 + d.E * ppmP2B M R₂) :=
                mul_le_mul_of_nonneg_left hexp_le d.hr₁'_pos.le
              have h2 : d.r₁' * (d.E * ppmP2B M R₂) ≤ (M + 1) * (d.E * ppmP2B M R₂) :=
                mul_le_mul_of_nonneg_right hr1'_ub (by positivity [d.hE_pos])
              rw [← d.hr₁_def, ← d.hE_eq]
              linarith only [h1_hi, h1, h2, d.hr1'_le, d.hR₀_eq]
            · have h2E : (2 * ppmC d.p + 2 * ppmCH d.p) * ppmP2B M R₂ ≤ 2 * d.E * ppmP2B M R₂ := by
                nlinarith only [hC_le, hCH_le, hB_box_pos]
              rw [← d.hr₂_def, ← d.hE_eq]
              exact le_trans h2_hi
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2E) d.hr₂_pos.le)
            · have hΔR_pos : 0 < ppmP2DRCap M R₂ := ppmP2DRCap_pos hM1 hR₂0
              have hlam_base : d.r₂ * d.R₀ / (d.r₀' * d.r₁') ≤ kw58Lam W := by
                have hR₀_le : d.r₂ * d.R₀ ≤ d.r₂ * kw58R W :=
                  mul_le_mul_of_nonneg_left (by rw [d.hR₀_eq]; linarith only [hΔR_pos]) d.hr₂_pos.le
                have hr01_le : d.r₀ * d.r₁ ≤ d.r₀' * d.r₁' :=
                  mul_le_mul d.hr0'_ge d.hr1'_ge d.hr₁_pos.le d.hr₀'_pos.le
                calc d.r₂ * d.R₀ / (d.r₀' * d.r₁') ≤ d.r₂ * kw58R W / (d.r₀ * d.r₁) :=
                      div_le_div₀ (mul_nonneg d.hr₂_pos.le (kw58R_spec hW).1.le) hR₀_le
                        (mul_pos d.hr₀_pos d.hr₁_pos) hr01_le
                  _ = kw58Lam W := by rw [kw58Lam, d.hr₀_def, d.hr₁_def, d.hr₂_def]
              have hexp_le' : Real.exp (2 * ppmCH d.p * ppmP2B M R₂) ≤
                  Real.exp (d.E * ppmP2B M R₂) :=
                Real.exp_le_exp.mpr (by nlinarith only [hCH_le, hB_box_pos])
              rw [← d.hE_eq]
              calc kw58Lam (ppmDiscOff d.p d.ε u)
                  ≤ (d.r₂ * d.R₀ / (d.r₀' * d.r₁')) * Real.exp (2 * ppmCH d.p * ppmP2B M R₂) :=
                    hlam_w
                _ ≤ kw58Lam W * Real.exp (d.E * ppmP2B M R₂) :=
                    mul_le_mul hlam_base hexp_le' (Real.exp_pos _).le (kw58Lam_mem_Ioo hW).1.le

private structure PPMSweepState where
  D : Set (Fin 3 → ℂ)
  hD_open : IsOpen D
  hD_conn : IsConnected D
  hD_sub : m5D1Domain3 ⊆ D
  hD_sub_kw : D ⊆ kw58ExplicitSet3
  hD_sub_m5 : D ⊆ m5D1Domain3 ∪ O_ppm_KW58
  hD_shift : ∀ W ∈ D ∩ O_ppm_KW58, ∀ t : ℝ, 0 ≤ t → leftShift3 t W ∈ D

private structure PPMSweepPatch (D : Set (Fin 3 → ℂ)) where
  W₀ : Fin 3 → ℂ
  p : PPMDiscParams
  ε : ℝ
  h0_kw : W₀ ∈ O_ppm_KW58
  hvalp : PPMValid p
  hp0 : ppmDiscOff p ε 0 = W₀
  h2_im_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, 0 < (ppmDiscOff p ε u 2).im
  h_sphere : ∀ u ∈ Metric.sphere (0 : ℂ) 1, ppmDiscOff p ε u ∈ D

private noncomputable def ppmPatchSpec (S : PPMSweepState)
    (q : PPMSweepPatch S.D) : ShiftPatchSpec S.D :=
  mkShiftPatchSpec S.hD_open S.hD_sub S.hD_sub_kw S.hD_shift (le_refl (0 : ℝ))
    q.hvalp q.hp0 q.h2_im_pos q.h0_kw
    (fun s hs => by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      simpa [leftShift3_zero] using q.h0_kw)
    (fun s hs u hu => by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      subst hs0
      simpa [leftShift3_zero] using q.h_sphere u hu)

private lemma ppmPatchSpec_W₀_mem (S : PPMSweepState) (q : PPMSweepPatch S.D) :
    q.W₀ ∈ (ppmPatchSpec S q).W := by
  have h := (ppmPatchSpec S q).self_mem_W
  simpa [ppmPatchSpec, mkShiftPatchSpec_W₀] using h

private noncomputable def ppmSweepNextD (S : PPMSweepState) : Set (Fin 3 → ℂ) :=
  S.D ∪ ⋃ q : PPMSweepPatch S.D, (ppmPatchSpec S q).W

private noncomputable def ppmSweepNext (S : PPMSweepState) : PPMSweepState where
  D := ppmSweepNextD S
  hD_open := isOpen_shiftPatches S.hD_open (ppmPatchSpec S)
  hD_conn := isConnected_shiftPatches S.hD_conn S.hD_shift (ppmPatchSpec S)
  hD_sub := S.hD_sub.trans Set.subset_union_left
  hD_sub_m5 := by
    rintro W (hD | hU)
    · exact S.hD_sub_m5 hD
    · rcases Set.mem_iUnion.mp hU with ⟨q, hq⟩
      exact Or.inr ((ppmPatchSpec S q).W_subset_O_ppm_KW58 hq)
  hD_sub_kw := by
    rintro W (hD | hU)
    · exact S.hD_sub_kw hD
    · rcases Set.mem_iUnion.mp hU with ⟨q, hq⟩
      exact ((ppmPatchSpec S q).W_subset_O_ppm_KW58 hq).1
  hD_shift := shiftPatches_leftShift3 S.hD_shift (ppmPatchSpec S)

private noncomputable def ppmSweepSeq : ℕ → PPMSweepState
  | 0 =>
    { D := ppmEqExtDomain3
      hD_open := isOpen_ppmEqExtDomain3
      hD_conn := isConnected_ppmEqExtDomain3
      hD_sub := m5D1Domain3_subset_ppmEqExtDomain3
      hD_sub_kw := ppmEqExtDomain3_subset_kw58ExplicitSet3
      hD_sub_m5 := ppmEqExtDomain3_subset
      hD_shift := ppmEqExtDomain3_leftShift3_mem }
  | n + 1 => ppmSweepNext (ppmSweepSeq n)

private lemma ppmSweepSeq_mono {m n : ℕ} (hmn : m ≤ n) :
    (ppmSweepSeq m).D ⊆ (ppmSweepSeq n).D := by
  induction n with
  | zero =>
    rcases Nat.le_zero.mp hmn with rfl
    exact Set.Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans Set.subset_union_left

private lemma isHolomorphicExtensionDomainC_ppmSweepUnion :
    IsHolomorphicExtensionDomainC m5D1Domain3 (⋃ k : ℕ, (ppmSweepSeq k).D) := by
  have h_chain : IsHolomorphicExtensionDomainC (ppmSweepSeq 0).D
      (⋃ k : ℕ, (ppmSweepSeq k).D) :=
    isHolomorphicExtensionDomainC_iUnion_chain (fun k => (ppmSweepSeq k).D)
      isOpen_ppmEqExtDomain3 isConnected_ppmEqExtDomain3 fun k =>
        isHolomorphicExtensionDomainC_shiftPatches (ppmSweepSeq k).hD_open
          (ppmSweepSeq k).hD_conn (ppmSweepSeq k).hD_shift (ppmPatchSpec (ppmSweepSeq k))
  exact isHolomorphicExtensionDomainC_trans
    isHolomorphicExtensionDomainC_m5D1Domain3_ppmEqExtDomain3 h_chain

private lemma mem_ppmSweepSeq_zero_of_m5_or_eq {W : Fin 3 → ℂ}
    (hW : W ∈ m5D1Domain3 ∨ W ∈ O_ppm_eq) : W ∈ (ppmSweepSeq 0).D := by
  rcases hW with hD | heq
  · exact m5D1Domain3_subset_ppmEqExtDomain3 hD
  · exact O_ppm_eq_subset_ppmEqExtDomain3 heq

private lemma ppmSweepSeq_phase2_reach {M₀ R₂₀ δ₀ : ℝ} (hM₀ : 2 ≤ M₀) (hR₂₀ : 1 ≤ R₂₀)
    (hδ₀_pos : 0 < δ₀)
    (hδ₀_cap : δ₀ ≤ min (ppmP2ECap (2 * M₀) (2 * R₂₀))
      (1 / (16 * M₀ * (2 * M₀ + 1) * ppmP2B (2 * M₀) (2 * R₂₀)))) :
    ∀ k : ℕ, ∀ W : Fin 3 → ℂ,
      let M := 2 * M₀
      let R₂ := 2 * R₂₀
      let ΔR := ppmP2DRCap M R₂
      let B := ppmP2B M R₂
      let K := Nat.ceil (R₂₀ / ΔR) + 1
      k ≤ K →
      (W ∈ (ppmSweepSeq k).D ∨
        (W ∈ O_ppm_strict ∧
          kw58R W ≤ R₂₀ - ((K - k : ℕ) : ℝ) * ΔR ∧
          2 * Real.pi - (kw58Ang0 W + kw58Ang1 W) < δ₀ / (2 : ℝ) ^ (K - k) ∧
          M₀⁻¹ * Real.exp (-2 * (1 - (1 / 2 : ℝ) ^ (K - k)) * δ₀ * B) ≤ kw58Rad0 W ∧
          kw58Rad0 W + kw58R W ≤ M₀ + 2 * (1 - (1 / 2 : ℝ) ^ (K - k)) * (M + 1) * δ₀ * B ∧
          M₀⁻¹ * Real.exp (-2 * (1 - (1 / 2 : ℝ) ^ (K - k)) * δ₀ * B) ≤ kw58Rad1 W ∧
          kw58Rad1 W + kw58R W ≤ M₀ + 2 * (1 - (1 / 2 : ℝ) ^ (K - k)) * (M + 1) * δ₀ * B ∧
          ‖W 2‖ ≤ R₂₀ * Real.exp (4 * (1 - (1 / 2 : ℝ) ^ (K - k)) * δ₀ * B) ∧
          kw58Lam W ≤ (1 - M₀⁻¹) * Real.exp (2 * (1 - (1 / 2 : ℝ) ^ (K - k)) * δ₀ * B))) →
      W ∈ (ppmSweepSeq k).D := by
  intro k
  induction k with
  | zero =>
    intro W M R₂ ΔR B K _ hcond
    rcases hcond with hmem | ⟨hstr, hR_le, _⟩
    · exact hmem
    · exfalso
      have hM : 2 ≤ M := by dsimp [M]; linarith only [hM₀]
      have hR₂ : 1 ≤ R₂ := by dsimp [R₂]; linarith only [hR₂₀]
      have hΔR_pos : 0 < ΔR := ppmP2DRCap_pos (by linarith only [hM]) (by linarith only [hR₂])
      have hceil : R₂₀ / ΔR ≤ ((Nat.ceil (R₂₀ / ΔR) : ℕ) : ℝ) := Nat.le_ceil _
      have hK_gt : R₂₀ < ((K : ℕ) : ℝ) * ΔR := by
        have h1 : R₂₀ / ΔR < ((K : ℕ) : ℝ) := by dsimp [K]; push_cast; linarith only [hceil]
        exact (div_lt_iff₀ hΔR_pos).mp h1
      have hR_pos := (kw58R_spec hstr).1
      rw [Nat.sub_zero] at hR_le
      linarith only [hR_le, hK_gt, hR_pos]
  | succ k ih =>
    intro W M R₂ ΔR B K hk_le hcond
    rcases hcond with hmem | ⟨hstr, hR_le, hE_lt, hr0_lo, hr0_hi, hr1_lo, hr1_hi, hr2_hi,
        hlam_hi⟩
    · exact hmem
    · have hM₀_pos : 0 < M₀ := by linarith only [hM₀]
      have hR₂₀_pos : 0 < R₂₀ := by linarith only [hR₂₀]
      have hM : 2 ≤ M := by dsimp [M]; linarith only [hM₀]
      have hR₂ : 1 ≤ R₂ := by dsimp [R₂]; linarith only [hR₂₀]
      have hB_ge : 12 ≤ B := ppmP2B_ge_12 M R₂
      have hB_pos : 0 < B := by linarith only [hB_ge]
      have hMB_pos : 0 < 16 * M₀ * (M + 1) * B := by positivity
      have hδ_box : δ₀ ≤ 1 / (16 * M₀ * (M + 1) * B) :=
        le_trans hδ₀_cap (min_le_right _ _)
      have hδBM : δ₀ * B ≤ 1 / (16 * M₀) := by
        have h1 : 1 ≤ M + 1 := by linarith only [hM]
        have h2 : δ₀ * (16 * M₀ * (M + 1) * B) ≤ 1 := (le_div_iff₀ hMB_pos).mp hδ_box
        rw [le_div_iff₀ (by positivity [hM₀_pos])]
        nlinarith only [h2, h1, hδ₀_pos, hB_pos, hM₀_pos]
      have hδBM_12 : 2 * δ₀ * B ≤ 1 / (8 * M₀) := by
        have h_eq : 2 * (1 / (16 * M₀)) = 1 / (8 * M₀) := by
          rw [mul_one_div, div_eq_div_iff (by positivity [hM₀_pos]) (by positivity [hM₀_pos])]
          ring
        linarith only [hδBM, h_eq]
      have h2δB_half : 2 * δ₀ * B ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ≤ 8 * M₀ := by linarith only [hM₀]
        have h2 : 1 / (8 * M₀) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
        linarith only [hδBM_12, h2]
      have hk1_le : k ≤ K := Nat.le_of_succ_le hk_le
      set j : ℕ := K - (k + 1)
      have hj_pow_nn : 0 ≤ (1 / 2 : ℝ) ^ j := pow_nonneg (by norm_num) j
      have hj_pow_le1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hg_le2 : 2 * (1 - (1 / 2 : ℝ) ^ j) ≤ 2 := by linarith only [hj_pow_nn]
      have hg_nn : 0 ≤ 2 * (1 - (1 / 2 : ℝ) ^ j) := by linarith only [hj_pow_le1]
      have hE_cap : 2 * Real.pi - (kw58Ang0 W + kw58Ang1 W) < ppmP2ECap M R₂ := by
        have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hdiv_le : δ₀ / (2 : ℝ) ^ j ≤ δ₀ := div_le_self hδ₀_pos.le hpow_ge1
        exact lt_of_lt_of_le (lt_of_lt_of_le hE_lt hdiv_le)
          (le_trans hδ₀_cap (min_le_left _ _))
      have hr0_M : M⁻¹ ≤ kw58Rad0 W := by
        have h1 : 1 - 2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B ≤
            Real.exp (-2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B) := by
          linarith only [Real.add_one_le_exp (-2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B)]
        have h2 : 1 / 2 ≤ 1 - 2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B := by
          have hmul : 2 * (1 - (1 / 2 : ℝ) ^ j) * (δ₀ * B) ≤ 2 * (δ₀ * B) :=
            mul_le_mul_of_nonneg_right hg_le2 (mul_nonneg hδ₀_pos.le hB_pos.le)
          have h_eq : 2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B =
              2 * (1 - (1 / 2 : ℝ) ^ j) * (δ₀ * B) := by ring
          have h_eq2 : 2 * δ₀ * B = 2 * (δ₀ * B) := by ring
          linarith only [hmul, h2δB_half, h_eq, h_eq2]
        have hM_eq : M⁻¹ = M₀⁻¹ * (1 / 2) := by
          dsimp [M]; field_simp [hM₀_pos.ne']
        rw [hM_eq]
        exact le_trans (mul_le_mul_of_nonneg_left (le_trans h2 h1) (inv_pos.mpr hM₀_pos).le)
          hr0_lo
      have hr1_M : M⁻¹ ≤ kw58Rad1 W := by
        have h1 : 1 - 2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B ≤
            Real.exp (-2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B) := by
          linarith only [Real.add_one_le_exp (-2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B)]
        have h2 : 1 / 2 ≤ 1 - 2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B := by
          have hmul : 2 * (1 - (1 / 2 : ℝ) ^ j) * (δ₀ * B) ≤ 2 * (δ₀ * B) :=
            mul_le_mul_of_nonneg_right hg_le2 (mul_nonneg hδ₀_pos.le hB_pos.le)
          have h_eq : 2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B =
              2 * (1 - (1 / 2 : ℝ) ^ j) * (δ₀ * B) := by ring
          have h_eq2 : 2 * δ₀ * B = 2 * (δ₀ * B) := by ring
          linarith only [hmul, h2δB_half, h_eq, h_eq2]
        have hM_eq : M⁻¹ = M₀⁻¹ * (1 / 2) := by
          dsimp [M]; field_simp [hM₀_pos.ne']
        rw [hM_eq]
        exact le_trans (mul_le_mul_of_nonneg_left (le_trans h2 h1) (inv_pos.mpr hM₀_pos).le)
          hr1_lo
      have hM_box_add : 2 * (1 - (1 / 2 : ℝ) ^ j) * (M + 1) * δ₀ * B ≤ 1 := by
        have h1 : (M + 1) * δ₀ * B ≤ 1 / (16 * M₀) := by
          have h2 : δ₀ * (16 * M₀ * (M + 1) * B) ≤ 1 := (le_div_iff₀ hMB_pos).mp hδ_box
          have h16 : (16 * M₀) * ((M + 1) * δ₀ * B) ≤ 1 := by linarith only [h2]
          rw [le_div_iff₀ (by positivity [hM₀_pos])]
          linarith only [h16]
        have h16 : 1 / (16 * M₀) ≤ (1 / 2 : ℝ) := by
          rw [div_le_iff₀ (by positivity [hM₀_pos])]; linarith only [hM₀]
        nlinarith only [hg_le2, hg_nn, h1, h16]
      have hr0_ub : kw58Rad0 W ≤ M := by
        have hR_pos := (kw58R_spec hstr).1
        have : M₀ + 2 * (1 - (1 / 2 : ℝ) ^ j) * (M + 1) * δ₀ * B ≤ M := by
          dsimp [M]; linarith only [hM₀, hM_box_add]
        linarith only [hr0_hi, hR_pos, this]
      have hr1_ub : kw58Rad1 W ≤ M := by
        have hR_pos := (kw58R_spec hstr).1
        have : M₀ + 2 * (1 - (1 / 2 : ℝ) ^ j) * (M + 1) * δ₀ * B ≤ M := by
          dsimp [M]; linarith only [hM₀, hM_box_add]
        linarith only [hr1_hi, hR_pos, this]
      have hr2_ub : ‖W 2‖ ≤ R₂ := by
        have hx_nn : 0 ≤ 4 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B := by
          have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ j := by linarith only [hj_pow_le1]
          positivity
        have hx_le : 4 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B ≤ 1 / 2 := by
          have h_eq : 4 * (1 / (16 * M₀)) = 1 / (4 * M₀) := by
            rw [mul_one_div, div_eq_div_iff (by positivity [hM₀_pos]) (by positivity [hM₀_pos])]
            ring
          have h1 : 4 * δ₀ * B ≤ 1 / (4 * M₀) := by linarith only [hδBM, h_eq]
          have h2 : 1 / (4 * M₀) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith only [hM₀])
          have h3 : 2 * (1 - (1 / 2 : ℝ) ^ j) * (2 * δ₀ * B) ≤ 2 * (2 * δ₀ * B) :=
            mul_le_mul_of_nonneg_right hg_le2 (by positivity [hδ₀_pos, hB_pos])
          have h4 : 4 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B =
              2 * (1 - (1 / 2 : ℝ) ^ j) * (2 * δ₀ * B) := by ring
          linarith only [h1, h2, h3, h4]
        have hexp2 : Real.exp (4 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B) ≤ 2 :=
          le_trans (real_exp_le_one_add_two_mul hx_nn hx_le) (by linarith only [hx_le])
        dsimp [R₂]
        exact le_trans hr2_hi (by nlinarith only [hexp2, hR₂₀_pos])
      have hlam_M : M⁻¹ ≤ 1 - kw58Lam W := by
        have hx_nn : 0 ≤ 2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B := by
          have h1 : 0 ≤ 1 - (1 / 2 : ℝ) ^ j := by linarith only [hj_pow_le1]
          positivity
        have hx_le : 2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B ≤ 1 / (8 * M₀) := by
          have h3 : 2 * (1 - (1 / 2 : ℝ) ^ j) * (δ₀ * B) ≤ 2 * (δ₀ * B) :=
            mul_le_mul_of_nonneg_right hg_le2 (by positivity)
          have h4 : 2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B =
              2 * (1 - (1 / 2 : ℝ) ^ j) * (δ₀ * B) := by ring
          have h5 : 2 * δ₀ * B = 2 * (δ₀ * B) := by ring
          linarith only [h3, hδBM_12, h4, h5]
        have hx_half : 2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B ≤ 1 / 2 :=
          le_trans hx_le (one_div_le_one_div_of_le (by norm_num) (by linarith only [hM₀]))
        have hexp_le : Real.exp (2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B) ≤ 1 + 1 / (4 * M₀) := by
          have h_eq : 2 * (1 / (8 * M₀)) = 1 / (4 * M₀) := by
            rw [mul_one_div, div_eq_div_iff (by positivity [hM₀_pos]) (by positivity [hM₀_pos])]
            ring
          exact le_trans (real_exp_le_one_add_two_mul hx_nn hx_half)
            (by linarith only [hx_le, h_eq])
        have h1m_nn : 0 ≤ 1 - M₀⁻¹ := by
          have : M₀⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith only [hM₀]
          linarith only [this]
        have hlam_bound : (1 - M₀⁻¹) * (1 + 1 / (4 * M₀)) ≤ 1 - M⁻¹ := by
          have hinv : 1 / (4 * M₀) = (4 * M₀)⁻¹ := one_div _
          have hM_inv : M⁻¹ = M₀⁻¹ * (1 / 2) := by
            dsimp [M]; field_simp [hM₀_pos.ne']
          have hq : M₀⁻¹ * (4 * M₀)⁻¹ ≥ 0 := by positivity [hM₀_pos]
          have h4 : (4 * M₀)⁻¹ = M₀⁻¹ * (1 / 4) := by field_simp [hM₀_pos.ne']
          rw [hinv, hM_inv, h4]
          nlinarith only [hq, inv_pos.mpr hM₀_pos]
        have hlam_ub : kw58Lam W ≤ 1 - M⁻¹ :=
          le_trans hlam_hi (le_trans (mul_le_mul_of_nonneg_left hexp_le h1m_nn) hlam_bound)
        linarith only [hlam_ub]
      rcases exists_ppmDiscOff_strict_phase2_step hstr hM hR₂ hr0_M hr0_ub hr1_M hr1_ub hr2_ub
          hlam_M hE_cap with
        heq_dom | ⟨p, ε, hvalp, hp0, h2_pos, hsphere⟩
      · exact ppmSweepSeq_mono (Nat.zero_le (k + 1)) heq_dom
      · have h_step_sphere : ∀ u ∈ Metric.sphere (0 : ℂ) 1,
            ppmDiscOff p ε u ∈ (ppmSweepSeq k).D := by
          intro u hu
          rcases hsphere u hu with hD | heq | ⟨hstr', hR', hE', hr0_lo', hr1_lo', hr0_hi',
              hr1_hi', hr2_hi', hlam_w'⟩
          · exact ppmSweepSeq_mono (Nat.zero_le k)
              (mem_ppmSweepSeq_zero_of_m5_or_eq (Or.inl hD))
          · exact ppmSweepSeq_mono (Nat.zero_le k)
              (mem_ppmSweepSeq_zero_of_m5_or_eq (Or.inr heq))
          · refine ih _ hk1_le (Or.inr ⟨hstr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
            · have hsub_eq : ((K - k : ℕ) : ℝ) = ((j : ℕ) : ℝ) + 1 := by
                have hnat : K - k = j + 1 := by dsimp [j]; omega
                rw [hnat]; push_cast; ring
              rw [hsub_eq]
              linarith only [hR', hR_le]
            · have hnat : K - k = j + 1 := by dsimp [j]; omega
              rw [hnat, pow_succ]
              have hdiv_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
              have h2E : (2 * Real.pi - (kw58Ang0 (ppmDiscOff p ε u) +
                  kw58Ang1 (ppmDiscOff p ε u))) <
                  (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) / 2 := hE'
              calc 2 * Real.pi - (kw58Ang0 (ppmDiscOff p ε u) +
                    kw58Ang1 (ppmDiscOff p ε u))
                  < (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) / 2 := h2E
                _ < (δ₀ / (2 : ℝ) ^ j) / 2 := div_lt_div_of_pos_right hE_lt (by norm_num)
                _ = δ₀ / ((2 : ℝ) ^ j * 2) := by ring
            · have hnat : K - k = j + 1 := by dsimp [j]; omega
              rw [hnat, pow_succ]
              have hexp_gap : Real.exp (-(δ₀ / (2 : ℝ) ^ j * B)) ≤
                  Real.exp (-((2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) * B)) := by
                refine Real.exp_le_exp.mpr ?_
                nlinarith only [hE_lt, hB_pos]
              have hdiv_pow : δ₀ / (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * δ₀ := by
                rw [one_div, inv_pow]; ring
              have hexp_comb :
                  M₀⁻¹ * Real.exp (-2 * (1 - (1 / 2 : ℝ) ^ j * (1 / 2)) * δ₀ * B) =
                  (M₀⁻¹ * Real.exp (-2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B)) *
                    Real.exp (-(δ₀ / (2 : ℝ) ^ j * B)) := by
                rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
                congr 2
                rw [hdiv_pow]
                ring
              rw [hexp_comb]
              exact le_trans (mul_le_mul hr0_lo hexp_gap (Real.exp_pos _).le
                  (kw58Rad0_pos hstr).le) hr0_lo'
            · have hnat : K - k = j + 1 := by dsimp [j]; omega
              rw [hnat, pow_succ]
              have hdiv_pow : δ₀ / (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * δ₀ := by
                rw [one_div, inv_pow]; ring
              have hstep_le :
                  (M + 1) * (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) * B ≤
                  (1 / 2 : ℝ) ^ j * (M + 1) * δ₀ * B := by
                have h1 : (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) ≤ (1 / 2 : ℝ) ^ j * δ₀ := by
                  rw [← hdiv_pow]; exact hE_lt.le
                have hnn : 0 ≤ (M + 1) * B := by positivity [hM, hB_pos]
                nlinarith only [h1, hnn]
              linarith only [hr0_hi', hr0_hi, hstep_le]
            · have hnat : K - k = j + 1 := by dsimp [j]; omega
              rw [hnat, pow_succ]
              have hexp_gap : Real.exp (-(δ₀ / (2 : ℝ) ^ j * B)) ≤
                  Real.exp (-((2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) * B)) := by
                refine Real.exp_le_exp.mpr ?_
                nlinarith only [hE_lt, hB_pos]
              have hdiv_pow : δ₀ / (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * δ₀ := by
                rw [one_div, inv_pow]; ring
              have hexp_comb :
                  M₀⁻¹ * Real.exp (-2 * (1 - (1 / 2 : ℝ) ^ j * (1 / 2)) * δ₀ * B) =
                  (M₀⁻¹ * Real.exp (-2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B)) *
                    Real.exp (-(δ₀ / (2 : ℝ) ^ j * B)) := by
                rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
                congr 2
                rw [hdiv_pow]
                ring
              rw [hexp_comb]
              exact le_trans (mul_le_mul hr1_lo hexp_gap (Real.exp_pos _).le
                  (kw58Rad1_pos hstr).le) hr1_lo'
            · have hnat : K - k = j + 1 := by dsimp [j]; omega
              rw [hnat, pow_succ]
              have hdiv_pow : δ₀ / (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * δ₀ := by
                rw [one_div, inv_pow]; ring
              have hstep_le :
                  (M + 1) * (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) * B ≤
                  (1 / 2 : ℝ) ^ j * (M + 1) * δ₀ * B := by
                have h1 : (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) ≤ (1 / 2 : ℝ) ^ j * δ₀ := by
                  rw [← hdiv_pow]; exact hE_lt.le
                have hnn : 0 ≤ (M + 1) * B := by positivity [hM, hB_pos]
                nlinarith only [h1, hnn]
              linarith only [hr1_hi', hr1_hi, hstep_le]
            · have hnat : K - k = j + 1 := by dsimp [j]; omega
              rw [hnat, pow_succ]
              have hexp_gap :
                  Real.exp (2 * (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) * B) ≤
                  Real.exp (2 * (δ₀ / (2 : ℝ) ^ j) * B) := by
                refine Real.exp_le_exp.mpr ?_
                nlinarith only [hE_lt, hB_pos]
              have hdiv_pow : δ₀ / (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * δ₀ := by
                rw [one_div, inv_pow]; ring
              have hexp_comb :
                  R₂₀ * Real.exp (4 * (1 - (1 / 2 : ℝ) ^ j * (1 / 2)) * δ₀ * B) =
                  (R₂₀ * Real.exp (4 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B)) *
                    Real.exp (2 * (δ₀ / (2 : ℝ) ^ j) * B) := by
                rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
                congr 2
                rw [hdiv_pow]
                ring
              rw [hexp_comb]
              exact le_trans hr2_hi'
                (mul_le_mul hr2_hi hexp_gap (Real.exp_pos _).le
                  (mul_nonneg hR₂₀_pos.le (Real.exp_pos _).le))
            · have hnat : K - k = j + 1 := by dsimp [j]; omega
              rw [hnat, pow_succ]
              have hexp_gap :
                  Real.exp ((2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) * B) ≤
                  Real.exp ((δ₀ / (2 : ℝ) ^ j) * B) := by
                refine Real.exp_le_exp.mpr ?_
                nlinarith only [hE_lt, hB_pos]
              have hdiv_pow : δ₀ / (2 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * δ₀ := by
                rw [one_div, inv_pow]; ring
              have hexp_comb :
                  (1 - M₀⁻¹) * Real.exp (2 * (1 - (1 / 2 : ℝ) ^ j * (1 / 2)) * δ₀ * B) =
                  ((1 - M₀⁻¹) * Real.exp (2 * (1 - (1 / 2 : ℝ) ^ j) * δ₀ * B)) *
                    Real.exp ((δ₀ / (2 : ℝ) ^ j) * B) := by
                rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
                congr 2
                rw [hdiv_pow]
                ring
              rw [hexp_comb]
              have h1m_nn : 0 ≤ 1 - M₀⁻¹ := by
                have : M₀⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith only [hM₀]
                linarith only [this]
              exact le_trans hlam_w'
                (mul_le_mul hlam_hi hexp_gap (Real.exp_pos _).le
                  (mul_nonneg h1m_nn (Real.exp_pos _).le))
        let q : PPMSweepPatch (ppmSweepSeq k).D :=
          ⟨W, p, ε, hstr.1, hvalp, hp0, h2_pos, h_step_sphere⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨q, ppmPatchSpec_W₀_mem (ppmSweepSeq k) q⟩)

private lemma O_ppm_strict_subset_ppmSweepUnion :
    O_ppm_strict ⊆ ⋃ k : ℕ, (ppmSweepSeq k).D := by
  intro W_init hW
  let M₀ := ppmP1M₀ W_init
  let R₂₀ := ppmP1R₂₀ W_init
  have hM₀ : 2 ≤ M₀ := ppmP1M₀_ge_two W_init
  have hR₂₀ : 1 ≤ R₂₀ := ppmP1R₂₀_ge_one W_init
  have hM₀_pos : 0 < M₀ := by linarith only [hM₀]
  have hR₂₀_pos : 0 < R₂₀ := by linarith only [hR₂₀]
  let M := 2 * M₀
  let R₂ := 2 * R₂₀
  have hM : 2 ≤ M := by dsimp [M]; linarith only [hM₀]
  have hR₂ : 1 ≤ R₂ := by dsimp [R₂]; linarith only [hR₂₀]
  let δ₀ : ℝ := min (ppmP2ECap M R₂) (1 / (16 * M₀ * (M + 1) * ppmP2B M R₂))
  have hECap_pos : 0 < ppmP2ECap M R₂ :=
    ppmP2ECap_pos (by linarith only [hM]) (by linarith only [hR₂])
  have hB_ge : 12 ≤ ppmP2B M R₂ := ppmP2B_ge_12 M R₂
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min hECap_pos ?_
    positivity [hM₀_pos, hM, hB_ge]
  obtain ⟨p, hvalp, hp0, hsphere⟩ := exists_ppmDisc_strict_phase1 hW hδ₀_pos
  let K : ℕ := Nat.ceil (R₂₀ / ppmP2DRCap M R₂) + 1
  have h2_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, 0 < (ppmDiscOff p 0 u 2).im := by
    intro u hu
    rw [ppmDiscOff_zero_eps]
    exact (ppmDisc_mem_invariantCutDomain3_closedBall hvalp hu).2.2.1
  have h_step_sphere : ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      ppmDiscOff p 0 u ∈ (ppmSweepSeq K).D := by
    intro u hu
    rw [ppmDiscOff_zero_eps]
    rcases hsphere u hu with hD | heq | ⟨hstr', hE', hr0_lo', hr0_ub', hr1_lo', hr1_ub',
        hr2_hi', hR_le', hlam_hi'⟩
    · exact ppmSweepSeq_mono (Nat.zero_le K) (mem_ppmSweepSeq_zero_of_m5_or_eq (Or.inl hD))
    · exact ppmSweepSeq_mono (Nat.zero_le K) (mem_ppmSweepSeq_zero_of_m5_or_eq (Or.inr heq))
    · refine ppmSweepSeq_phase2_reach hM₀ hR₂₀ hδ₀_pos le_rfl K (ppmDisc p u) le_rfl
        (Or.inr ⟨hstr', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      · rw [Nat.sub_self]; simpa using hR_le'
      · rw [Nat.sub_self, pow_zero, div_one]; exact hE'
      · rw [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, Real.exp_zero,
          mul_one]
        exact hr0_lo'
      · rw [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, zero_mul, add_zero]
        exact hr0_ub'
      · rw [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, Real.exp_zero,
          mul_one]
        exact hr1_lo'
      · rw [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, zero_mul, add_zero]
        exact hr1_ub'
      · rw [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, Real.exp_zero,
          mul_one]
        exact hr2_hi'
      · rw [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, zero_mul, Real.exp_zero,
          mul_one]
        linarith only [hlam_hi']
  have hp0_off : ppmDiscOff p 0 0 = W_init := by rw [ppmDiscOff_zero_eps, hp0]
  let q : PPMSweepPatch (ppmSweepSeq K).D :=
    ⟨W_init, p, 0, hW.1, hvalp, hp0_off, h2_pos, h_step_sphere⟩
  exact Set.mem_iUnion.mpr
    ⟨K + 1, Or.inr (Set.mem_iUnion.mpr ⟨q, ppmPatchSpec_W₀_mem (ppmSweepSeq K) q⟩)⟩

private lemma O_ppm_KW58_subset_parts {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_KW58) :
    W ∈ m5D1Domain3 ∨ W ∈ O_ppm_eq ∨ W ∈ O_ppm_strict := by
  rcases lt_trichotomy (cutArg (W 0) + cutArg (W 1) - cutArg (W 2)) (2 * Real.pi) with
      hlt | heq | hgt
  · exact Or.inl (mem_m5D1Domain3_of_ballX_cutArg hW.1.1 ((O_ppm_KW58_mem_ballX_iff hW).mpr hlt))
  · exact Or.inr (Or.inl ⟨hW, heq⟩)
  · exact Or.inr (Or.inr ⟨hW, hgt⟩)

private lemma ppmSweepUnion_eq :
    (⋃ k : ℕ, (ppmSweepSeq k).D) = m5D1Domain3 ∪ O_ppm_KW58 := by
  ext W
  constructor
  · intro hW
    rcases Set.mem_iUnion.mp hW with ⟨k, hk⟩
    exact (ppmSweepSeq k).hD_sub_m5 hk
  · rintro (hD | hkw)
    · exact Set.mem_iUnion.mpr ⟨0, mem_ppmSweepSeq_zero_of_m5_or_eq (Or.inl hD)⟩
    · rcases O_ppm_KW58_subset_parts hkw with hD | heq | hstr
      · exact Set.mem_iUnion.mpr ⟨0, mem_ppmSweepSeq_zero_of_m5_or_eq (Or.inl hD)⟩
      · exact Set.mem_iUnion.mpr ⟨0, mem_ppmSweepSeq_zero_of_m5_or_eq (Or.inr heq)⟩
      · exact O_ppm_strict_subset_ppmSweepUnion hstr

theorem isHolomorphicExtensionDomainC_m5D1Domain3_to_O_ppm_KW58 :
    IsHolomorphicExtensionDomainC m5D1Domain3 (m5D1Domain3 ∪ O_ppm_KW58) := by
  rw [← ppmSweepUnion_eq]
  exact isHolomorphicExtensionDomainC_ppmSweepUnion

private lemma fin3_cases_sweep (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  omega

private lemma permInv3_swap01_apply (W : Fin 3 → ℂ) :
    permInv3 (Equiv.swap (0 : Fin 3) 1) W = ![W 0, W 2, W 1] := by
  ext k
  rcases fin3_cases_sweep k with rfl | rfl | rfl <;>
    simp [permInv3, Equiv.swap_apply_of_ne_of_ne]

private lemma permInv3_swap12_apply (W : Fin 3 → ℂ) :
    permInv3 (Equiv.swap (1 : Fin 3) 2) W = ![W 2, W 1, W 0] := by
  ext k
  rcases fin3_cases_sweep k with rfl | rfl | rfl <;>
    simp [permInv3, Equiv.swap_apply_of_ne_of_ne]

private lemma permInv3_swap01_invol (W : Fin 3 → ℂ) :
    permInv3 (Equiv.swap (0 : Fin 3) 1) (permInv3 (Equiv.swap (0 : Fin 3) 1) W) = W := by
  rw [permInv3_swap01_apply, permInv3_swap01_apply]
  ext k
  rcases fin3_cases_sweep k with rfl | rfl | rfl <;> rfl

private lemma permInv3_swap12_invol (W : Fin 3 → ℂ) :
    permInv3 (Equiv.swap (1 : Fin 3) 2) (permInv3 (Equiv.swap (1 : Fin 3) 2) W) = W := by
  rw [permInv3_swap12_apply, permInv3_swap12_apply]
  ext k
  rcases fin3_cases_sweep k with rfl | rfl | rfl <;> rfl

private lemma permInv3_m5D1Domain3_image (π : Equiv.Perm (Fin 3)) :
    permInv3 π '' m5D1Domain3 = m5D1Domain3 := by
  ext W
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact m5D1Domain3_perm_invariant π hX
  · intro hW
    refine ⟨permInv3 π⁻¹ W, m5D1Domain3_perm_invariant π⁻¹ hW, ?_⟩
    ext k
    dsimp [permInv3]
    have h1 : ∀ x : Fin 3, x + 1 + 2 = x := fun x => by
      rcases fin3_cases_sweep x with rfl | rfl | rfl <;> rfl
    rw [h1, Equiv.symm_apply_apply]
    rcases fin3_cases_sweep k with rfl | rfl | rfl <;> rfl

private lemma mem_m5D1Domain3_of_im_zero_sweep {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3)
    {k₀ : Fin 3} (hk₀ : (W k₀).im = 0) : W ∈ m5D1Domain3 := by
  let Z := invLogMap3 W
  have hZ_strip : Z ∈ TubeDomain logStripBase3 := invLogMap3_mem_tubeDomain_logStripBase3 hW
  have hWZ : invExpMap3 Z = W := invExpMap3_invLogMap3 hW
  have hθ0 : (Z k₀).im = 0 := (invExpMap3_im_eq_zero_iff hZ_strip k₀).mp (by rwa [hWZ])
  have hθ_lt : ∀ k : Fin 3, |(Z k).im| < Real.pi := fun k => hZ_strip k
  have h_ballX : Z ∈ TubeDomain ballXBase3 := by
    refine ⟨hZ_strip, ?_⟩
    change |(Z 0).im| + |(Z 1).im| + |(Z 2).im| < 2 * Real.pi
    rcases fin3_cases_sweep k₀ with rfl | rfl | rfl <;>
      · rw [hθ0, abs_zero]
        linarith [hθ_lt 0, hθ_lt 1, hθ_lt 2]
  rw [← hWZ]
  exact mem_m5D1Domain3_of_ballX h_ballX

theorem isHolomorphicExtensionDomainC_m5D1Domain3_m5MixedExtDomain3 :
    IsHolomorphicExtensionDomainC m5D1Domain3 m5MixedExtDomain3 := by
  let π₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let π₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let W₀ : Set (Fin 3 → ℂ) := O_ppm_KW58
  let W₁ : Set (Fin 3 → ℂ) := permInv3 π₁ '' O_ppm_KW58
  let W₂ : Set (Fin 3 → ℂ) := permInv3 π₂ '' O_ppm_KW58
  have h_ext₀ : IsHolomorphicExtensionDomainC m5D1Domain3 (m5D1Domain3 ∪ W₀) :=
    isHolomorphicExtensionDomainC_m5D1Domain3_to_O_ppm_KW58
  have h_ext₁ : IsHolomorphicExtensionDomainC m5D1Domain3 (m5D1Domain3 ∪ W₁) := by
    have h := isHolomorphicExtensionDomainC_permInv3_image π₁ isOpen_m5D1Domain3
      (fun _ hW => m5D1Domain3_perm_invariant π₁ hW) h_ext₀
    rwa [Set.image_union, permInv3_m5D1Domain3_image π₁] at h
  have h_ext₂ : IsHolomorphicExtensionDomainC m5D1Domain3 (m5D1Domain3 ∪ W₂) := by
    have h := isHolomorphicExtensionDomainC_permInv3_image π₂ isOpen_m5D1Domain3
      (fun _ hW => m5D1Domain3_perm_invariant π₂ hW) h_ext₀
    rwa [Set.image_union, permInv3_m5D1Domain3_image π₂] at h
  have hW₁_iff : ∀ W : Fin 3 → ℂ, W ∈ W₁ ↔
      W ∈ kw58ExplicitSet3 ∧ (W 0).im < 0 ∧ (W 2).im < 0 ∧ 0 < (W 1).im := by
    intro W
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨kw58ExplicitSet3_perm_invariant π₁ hX.1, ?_⟩
      rw [permInv3_swap01_apply]
      simpa using hX.2
    · rintro ⟨hkw, h0, h2, h1⟩
      refine ⟨permInv3 π₁ W, ⟨kw58ExplicitSet3_perm_invariant π₁ hkw, ?_⟩,
        permInv3_swap01_invol W⟩
      rw [permInv3_swap01_apply]
      exact ⟨by simpa using h0, by simpa using h2, by simpa using h1⟩
  have hW₂_iff : ∀ W : Fin 3 → ℂ, W ∈ W₂ ↔
      W ∈ kw58ExplicitSet3 ∧ (W 2).im < 0 ∧ (W 1).im < 0 ∧ 0 < (W 0).im := by
    intro W
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨kw58ExplicitSet3_perm_invariant π₂ hX.1, ?_⟩
      rw [permInv3_swap12_apply]
      simpa using hX.2
    · rintro ⟨hkw, h2, h1, h0⟩
      refine ⟨permInv3 π₂ W, ⟨kw58ExplicitSet3_perm_invariant π₂ hkw, ?_⟩,
        permInv3_swap12_invol W⟩
      rw [permInv3_swap12_apply]
      exact ⟨by simpa using h2, by simpa using h1, by simpa using h0⟩
  have h_disj01 : Disjoint W₀ W₁ := by
    rw [Set.disjoint_left]
    intro W hW0 hW1
    have h1 := (hW₁_iff W).mp hW1
    linarith only [hW0.2.2.2, h1.2.2.1]
  have h_ext01 : IsHolomorphicExtensionDomainC m5D1Domain3 (m5D1Domain3 ∪ (W₀ ∪ W₁)) := by
    rw [← Set.union_assoc]
    exact isHolomorphicExtensionDomainC_union_disjoint_branches isConnected_m5D1Domain3.nonempty
      h_ext₀ h_ext₁ h_disj01
  have h_disj012 : Disjoint (W₀ ∪ W₁) W₂ := by
    rw [Set.disjoint_left]
    rintro W (hW0 | hW1) hW2
    · have h2 := (hW₂_iff W).mp hW2
      linarith only [hW0.2.1, h2.2.2.2]
    · have h1 := (hW₁_iff W).mp hW1
      have h2 := (hW₂_iff W).mp hW2
      linarith only [h1.2.1, h2.2.2.2]
  let W_plus : Set (Fin 3 → ℂ) := W₀ ∪ W₁ ∪ W₂
  have h_ext_plus : IsHolomorphicExtensionDomainC m5D1Domain3 (m5D1Domain3 ∪ W_plus) := by
    have h := isHolomorphicExtensionDomainC_union_disjoint_branches
      isConnected_m5D1Domain3.nonempty h_ext01 h_ext₂ h_disj012
    simpa [W_plus, Set.union_assoc] using h
  have h_disj_conj : Disjoint W_plus (conjInv3 '' W_plus) := by
    rw [Set.disjoint_left]
    rintro W hW ⟨X, hX, rfl⟩
    have him_neg : ∀ k : Fin 3, (conjInv3 X k).im = -(X k).im := fun k => Complex.conj_im (X k)
    have hW_two_neg : ∃ a b : Fin 3, a ≠ b ∧ (conjInv3 X a).im < 0 ∧ (conjInv3 X b).im < 0 := by
      rcases hW with (h0 | h1) | h2
      · exact ⟨0, 1, by simp, h0.2.1, h0.2.2.1⟩
      · have h1' := (hW₁_iff (conjInv3 X)).mp h1
        exact ⟨0, 2, by simp, h1'.2.1, h1'.2.2.1⟩
      · have h2' := (hW₂_iff (conjInv3 X)).mp h2
        exact ⟨2, 1, by simp, h2'.2.1, h2'.2.2.1⟩
    rcases hW_two_neg with ⟨a, b, hab, ha, hb⟩
    have hXa : 0 < (X a).im := by linarith only [him_neg a, ha]
    have hXb : 0 < (X b).im := by linarith only [him_neg b, hb]
    rcases hX with (h0 | h1) | h2
    · rcases fin3_cases_sweep a with rfl | rfl | rfl <;>
        rcases fin3_cases_sweep b with rfl | rfl | rfl <;>
        simp at hab <;>
        linarith only [h0.2.1, h0.2.2.1, h0.2.2.2, hXa, hXb]
    · have h1' := (hW₁_iff X).mp h1
      rcases fin3_cases_sweep a with rfl | rfl | rfl <;>
        rcases fin3_cases_sweep b with rfl | rfl | rfl <;>
        simp at hab <;>
        linarith only [h1'.2.1, h1'.2.2.1, h1'.2.2.2, hXa, hXb]
    · have h2' := (hW₂_iff X).mp h2
      rcases fin3_cases_sweep a with rfl | rfl | rfl <;>
        rcases fin3_cases_sweep b with rfl | rfl | rfl <;>
        simp at hab <;>
        linarith only [h2'.2.1, h2'.2.2.1, h2'.2.2.2, hXa, hXb]
  have h_ext_all := isHolomorphicExtensionDomainC_union_conjInv3_disjoint isOpen_m5D1Domain3
    isConnected_m5D1Domain3.nonempty (fun _ h => m5D1Domain3_conj_invariant h) h_ext_plus
    h_disj_conj
  have h_set_eq : m5D1Domain3 ∪ W_plus ∪ conjInv3 '' W_plus = m5MixedExtDomain3 := by
    ext W
    constructor
    · rintro ((hD | hplus) | ⟨X, hX, rfl⟩)
      · exact m5D1Domain3_subset_m5MixedExtDomain3 hD
      · rcases hplus with (h0 | h1) | h2
        · refine Or.inr ⟨h0.1, ?_, ?_⟩
          · intro hneg; linarith only [h0.2.2.2, hneg 2]
          · intro hpos; linarith only [h0.2.1, hpos 0]
        · have h1' := (hW₁_iff W).mp h1
          refine Or.inr ⟨h1'.1, ?_, ?_⟩
          · intro hneg; linarith only [h1'.2.2.2, hneg 1]
          · intro hpos; linarith only [h1'.2.1, hpos 0]
        · have h2' := (hW₂_iff W).mp h2
          refine Or.inr ⟨h2'.1, ?_, ?_⟩
          · intro hneg; linarith only [h2'.2.2.2, hneg 0]
          · intro hpos; linarith only [h2'.2.1, hpos 2]
      · have hconj_kw : ∀ Y ∈ W_plus, conjInv3 Y ∈ kw58ExplicitSet3 := by
          intro Y hY
          refine kw58ExplicitSet3_conj_invariant ?_
          rcases hY with (h0 | h1) | h2
          · exact h0.1
          · exact ((hW₁_iff Y).mp h1).1
          · exact ((hW₂_iff Y).mp h2).1
        refine Or.inr ⟨hconj_kw X hX, ?_, ?_⟩
        · have him : ∀ k : Fin 3, (conjInv3 X k).im = -(X k).im := fun k => Complex.conj_im (X k)
          rcases hX with (h0 | h1) | h2
          · intro hneg; linarith only [h0.2.1, him 0, hneg 0]
          · have h1' := (hW₁_iff X).mp h1
            intro hneg; linarith only [h1'.2.1, him 0, hneg 0]
          · have h2' := (hW₂_iff X).mp h2
            intro hneg; linarith only [h2'.2.1, him 2, hneg 2]
        · have him : ∀ k : Fin 3, (conjInv3 X k).im = -(X k).im := fun k => Complex.conj_im (X k)
          rcases hX with (h0 | h1) | h2
          · intro hpos; linarith only [h0.2.2.2, him 2, hpos 2]
          · have h1' := (hW₁_iff X).mp h1
            intro hpos; linarith only [h1'.2.2.2, him 1, hpos 1]
          · have h2' := (hW₂_iff X).mp h2
            intro hpos; linarith only [h2'.2.2.2, him 0, hpos 0]
    · rintro (hD | ⟨hkw, hnot_neg, hnot_pos⟩)
      · exact Or.inl (Or.inl hD)
      · by_cases hz0 : (W 0).im = 0
        · exact Or.inl (Or.inl (mem_m5D1Domain3_of_im_zero_sweep hkw.1 hz0))
        · by_cases hz1 : (W 1).im = 0
          · exact Or.inl (Or.inl (mem_m5D1Domain3_of_im_zero_sweep hkw.1 hz1))
          · by_cases hz2 : (W 2).im = 0
            · exact Or.inl (Or.inl (mem_m5D1Domain3_of_im_zero_sweep hkw.1 hz2))
            · have him_conj : ∀ k : Fin 3, (conjInv3 W k).im = -(W k).im :=
                fun k => Complex.conj_im (W k)
              have hcc : conjInv3 (conjInv3 W) = W := by
                ext k; dsimp [conjInv3]; exact Complex.conj_conj (W k)
              rcases lt_or_gt_of_ne hz0 with h0n | h0p <;>
                rcases lt_or_gt_of_ne hz1 with h1n | h1p <;>
                rcases lt_or_gt_of_ne hz2 with h2n | h2p
              · exfalso; apply hnot_neg; intro k; fin_cases k <;> assumption
              · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨hkw, h0n, h1n, h2p⟩)))
              · exact Or.inl (Or.inr (Or.inl (Or.inr ((hW₁_iff W).mpr ⟨hkw, h0n, h2n, h1p⟩))))
              · refine Or.inr ⟨conjInv3 W, Or.inr ((hW₂_iff (conjInv3 W)).mpr ?_), hcc⟩
                refine ⟨kw58ExplicitSet3_conj_invariant hkw, ?_, ?_, ?_⟩ <;>
                  simp only [him_conj] <;> linarith only [h0n, h1p, h2p]
              · exact Or.inl (Or.inr (Or.inr ((hW₂_iff W).mpr ⟨hkw, h2n, h1n, h0p⟩)))
              · refine Or.inr ⟨conjInv3 W, Or.inl (Or.inr ((hW₁_iff (conjInv3 W)).mpr ?_)), hcc⟩
                refine ⟨kw58ExplicitSet3_conj_invariant hkw, ?_, ?_, ?_⟩ <;>
                  simp only [him_conj] <;> linarith only [h0p, h1n, h2p]
              · refine Or.inr ⟨conjInv3 W, Or.inl (Or.inl ⟨kw58ExplicitSet3_conj_invariant hkw,
                    ?_, ?_, ?_⟩), hcc⟩ <;>
                  simp only [him_conj] <;> linarith only [h0p, h1p, h2n]
              · exfalso; apply hnot_pos; intro k; fin_cases k <;> assumption
  rwa [h_set_eq] at h_ext_all

end

end QFT
