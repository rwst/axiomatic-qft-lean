import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars
import QFT.Envelope.ThreePoint.MixedSignSweep.RatioWindows

open scoped Topology BigOperators
open Filter
namespace QFT
noncomputable section

lemma ppmDisc_leftShift3_neg_invariantCutDomain3 {p : PPMDiscParams} (hp : PPMValid p)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) {Δ : ℝ} :
    (leftShift3 (-Δ) (ppmDisc p u) 0).im < 0 ∧
    (leftShift3 (-Δ) (ppmDisc p u) 1).im < 0 ∧
    0 < (leftShift3 (-Δ) (ppmDisc p u) 2).im ∧
    leftShift3 (-Δ) (ppmDisc p u) ∈ invariantCutDomain3 := by
  have hcut := ppmDisc_mem_invariantCutDomain3_closedBall hp hu
  have him0 : (leftShift3 (-Δ) (ppmDisc p u) 0).im < 0 := by
    simpa [leftShift3] using hcut.1
  have him1 : (leftShift3 (-Δ) (ppmDisc p u) 1).im < 0 := by
    simpa [leftShift3] using hcut.2.1
  have him2 : 0 < (leftShift3 (-Δ) (ppmDisc p u) 2).im := by
    simpa [leftShift3] using hcut.2.2.1
  refine ⟨him0, him1, him2, fun k ⟨him, _⟩ => ?_⟩
  fin_cases k <;> dsimp at him <;> linarith

private lemma ppmDisc_eq_cutArg_sum_lt_two_pi {p : PPMDiscParams} (hp : PPMValid p)
    (hR0 : p.R = 0) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hd0_le : Real.pi - (ppmAng0 p u).im ≤ Real.pi / 2)
    (hd1_le : Real.pi - (ppmAng1 p u).im ≤ Real.pi / 2)
    (hdrop : (Real.pi / 2) * (Δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
        (Real.pi - (ppmAng0 p u).im) +
      (Real.pi / 2) * (Δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
        (Real.pi - (ppmAng1 p u).im) < (ppmHv p u).im) :
    leftShift3 (-Δ) (ppmDisc p u) ∈ m5D1Domain3 := by
  have hinv := ppmDisc_leftShift3_neg_invariantCutDomain3 hp hu (Δ := Δ)
  have h0_im := ppmAng0_im_mem_Ioo hp hu
  have h1_im := ppmAng1_im_mem_Ioo hp hu
  have h2_im := ppmAng2_im_mem_Ioo_closedBall hp hu
  have hmin : 0 < min ((p.e₀ + p.e₁) * Real.pi / 80) ((2 * Real.pi - (p.a₀ + p.a₁)) / 4) :=
    lt_min (by positivity [hp.he₀_pos, hp.he₁_pos, Real.pi_pos])
      (by linarith [hp.ha₀_lt, hp.ha₁_lt])
  have hd₀_pos : 0 < Real.pi - (ppmAng0 p u).im := by
    linarith [h0_im.2, ppmAHi0_lt_pi hp]
  have hd₁_pos : 0 < Real.pi - (ppmAng1 p u).im := by
    linarith [h1_im.2, ppmAHi1_lt_pi hp]
  have hd₂_pos : 0 < 2 * Real.pi - (ppmAng2 p u).im := by
    linarith [h2_im.2, hmin]
  have hd₂_lt : 2 * Real.pi - (ppmAng2 p u).im < Real.pi := by
    linarith [hp.ha_sum, h2_im.1]
  have hf := ppmDisc_entry_forms (p := p) u
  let r₀' := p.r₀ * Real.exp (ppmAng0 p u).re
  let r₁' := p.r₁ * Real.exp (ppmAng1 p u).re
  let r₂' := p.r₂ * Real.exp (ppmAng2 p u).re
  let d₀ := Real.pi - (ppmAng0 p u).im
  let d₁ := Real.pi - (ppmAng1 p u).im
  let d₂ := 2 * Real.pi - (ppmAng2 p u).im
  have hr₀'_pos : 0 < r₀' := mul_pos hp.hr₀_pos (Real.exp_pos _)
  have hr₁'_pos : 0 < r₁' := mul_pos hp.hr₁_pos (Real.exp_pos _)
  have hr₂'_pos : 0 < r₂' := mul_pos hp.hr₂_pos (Real.exp_pos _)
  let W := leftShift3 (-Δ) (ppmDisc p u)
  have hW0_neg : -(W 0) = -((Δ : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))) := by
    have h0 : W 0 = ppmDisc p u 0 - ((-Δ : ℝ) : ℂ) := rfl
    rw [h0, hf.1, hR0]
    dsimp [r₀', d₀]
    push_cast; ring
  have hW1_neg : -(W 1) = -((Δ : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))) := by
    have h1 : W 1 = ppmDisc p u 1 - ((-Δ : ℝ) : ℂ) := rfl
    rw [h1, hf.2.1, hR0]
    dsimp [r₁', d₁]
    push_cast; ring
  have hW2_neg : -(W 2) = (r₂' : ℂ) * Complex.exp (((-d₂ : ℝ) : ℂ) * Complex.I) := by
    have h2 : W 2 = ppmDisc p u 2 := rfl
    rw [h2, hf.2.2.1]
    dsimp [r₂', d₂]
    push_cast; ring_nf
  have harg0 := arg_neg_add_cexp_neg_sub_le hr₀'_pos hd₀_pos hd0_le hΔ
  have harg1 := arg_neg_add_cexp_neg_sub_le hr₁'_pos hd₁_pos hd1_le hΔ
  have hcut0 : cutArg (W 0) ≤ (Real.pi - d₀) + (Real.pi / 2) * (Δ / r₀') * d₀ := by
    change (-W 0).arg ≤ _
    rw [hW0_neg]
    linarith [harg0.2]
  have hcut1 : cutArg (W 1) ≤ (Real.pi - d₁) + (Real.pi / 2) * (Δ / r₁') * d₁ := by
    change (-W 1).arg ≤ _
    rw [hW1_neg]
    linarith [harg1.2]
  have hcut2 : cutArg (W 2) = -d₂ := by
    change (-W 2).arg = -d₂
    rw [hW2_neg, Complex.arg_mul (Complex.ofReal_ne_zero.mpr hr₂'_pos.ne')
        (Complex.exp_ne_zero _) (by
          rw [Complex.arg_ofReal_of_nonneg hr₂'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
            Complex.ofReal_cos, Complex.ofReal_sin,
            Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
          exact ⟨by linarith, by linarith⟩),
      Complex.arg_ofReal_of_nonneg hr₂'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
  have hc0_pos : 0 < cutArg (W 0) := (cutArg_pos_of_im_neg hinv.1).1
  have hc1_pos : 0 < cutArg (W 1) := (cutArg_pos_of_im_neg hinv.2.1).1
  have hc2_neg : cutArg (W 2) < 0 := (cutArg_neg_of_im_pos hinv.2.2.1).2
  refine mem_m5D1Domain3_of_ballX_cutArg hinv.2.2.2 ?_
  refine ⟨fun k => abs_lt.mpr (cutArg_mem_Ioo (hinv.2.2.2 k)), ?_⟩
  change |cutArg (W 0)| + |cutArg (W 1)| + |cutArg (W 2)| < 2 * Real.pi
  rw [abs_of_pos hc0_pos, abs_of_pos hc1_pos, abs_of_neg hc2_neg, hcut2]
  have hd_eq : d₂ = d₀ + d₁ - (ppmHv p u).im := hf.2.2.2
  dsimp only [r₀', r₁', d₀, d₁, d₂] at hdrop hcut0 hcut1 hd_eq
  linarith only [hd_eq, hdrop, hcut0, hcut1]

private noncomputable def ppmEqOvLo (c_edge : ℝ) : ℝ :=
  min (1 / 40 : ℝ) ((9 / 40 : ℝ) * c_edge)

private noncomputable def ppmEqBHi (c_edge : ℝ) : ℝ :=
  12 + 2 * |Real.log (ppmEqOvLo c_edge / 10)|

private noncomputable def ppmEqMBHi (M R₂ c_edge : ℝ) : ℝ :=
  1 + 100 * (M ^ 2 * Real.exp (4 * ppmEqBHi c_edge) +
    R₂ * M * Real.exp (6 * ppmEqBHi c_edge)) * M ^ 2

private noncomputable def ppmEqLamFactor (c_edge : ℝ) : ℝ :=
  2 * Real.exp (2 * ppmEqBHi c_edge)

private noncomputable def ppmEqDistFloor (M R₂ c_edge : ℝ) : ℝ :=
  M⁻¹ * Real.exp (-ppmEqBHi c_edge) /
    (2 * Real.pi * (4 * Real.pi * ppmEqMBHi M R₂ c_edge + 2))

private lemma ppmEqLamFactor_pos (c_edge : ℝ) : 0 < ppmEqLamFactor c_edge := by
  dsimp [ppmEqLamFactor]; positivity

private lemma ppmEqDistFloor_pos {M R₂ c_edge : ℝ} (hM : 0 < M) (hR₂ : 0 ≤ R₂) :
    0 < ppmEqDistFloor M R₂ c_edge := by
  have hB : 0 ≤ ppmEqBHi c_edge := by
    dsimp [ppmEqBHi]; positivity
  have hMB : 1 ≤ ppmEqMBHi M R₂ c_edge := by
    dsimp [ppmEqMBHi]
    have hnn : 0 ≤ 100 * (M ^ 2 * Real.exp (4 * ppmEqBHi c_edge) +
        R₂ * M * Real.exp (6 * ppmEqBHi c_edge)) * M ^ 2 := by positivity
    linarith
  dsimp [ppmEqDistFloor]
  positivity

private lemma ppmDisc_eq_window_leftShift3_mem {p : PPMDiscParams} (hvalp : PPMValid p)
    (hpR : p.R = 0) {r₀ r₁ r₂ a₀ a₁ ov B M_B T e₀ e₁ Δ_max : ℝ}
    (hr₀_pos : 0 < r₀) (hr₁_pos : 0 < r₁)
    (hpr0 : p.r₀ = r₀) (hpr1 : p.r₁ = r₁) (hpr2 : p.r₂ = r₂)
    (hpa0 : p.a₀ = a₀) (hpa1 : p.a₁ = a₁) (hpov : p.ov = ov)
    (hpe0 : p.e₀ = e₀) (hpe1 : p.e₁ = e₁)
    (ha₀ : a₀ ∈ Set.Ioo 0 Real.pi) (ha₁ : a₁ ∈ Set.Ioo 0 Real.pi)
    (hsub_pos : 0 < a₀ + a₁ - Real.pi)
    (hov_sum : 4 * ov * Real.pi < (a₀ + a₁ - Real.pi) / 2)
    (hMB_ge : 1 ≤ M_B) (hT_sub : T ≤ (a₀ + a₁ - Real.pi) / (48 * M_B))
    (hT_sub48 : T ≤ (a₀ + a₁ - Real.pi) / 48)
    (he₀_pos : 0 < e₀) (he₁_pos : 0 < e₁) (he_eq : (e₀ + e₁) * Real.pi = T / 2)
    (herr_lt_e : ppmErr p ≤ (e₀ + e₁) * Real.pi / 100) (herr_nn : 0 ≤ ppmErr p)
    (h4e_half : 4 * (e₀ + e₁) * Real.pi ≤ 1 / 2)
    (hMB_prod : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₁ * Real.exp (6 * B) <
      M_B * (r₀ * r₁) / 2)
    (hMB_prod0 : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₀ * Real.exp (6 * B) <
      M_B * (r₀ * r₁) / 2)
    (hΔ_def : Δ_max = min (r₀ * r₁ / (2 * r₂ * Real.exp (2 * B)))
      (min r₀ r₁ * Real.exp (-B) / (2 * Real.pi * (4 * Real.pi * M_B + 2))))
    {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) Δ_max)
    {u : ℂ} {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (hu_eq : u = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))
    (hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1)
    (hB_ang : |(ppmAng0 p u).re| ≤ B ∧ |(ppmAng1 p u).re| ≤ B ∧ |(ppmHv p u).re| ≤ B)
    {g : ℝ} (hg_def : g = r₀ * r₁ / 2) (hg_pos : 0 < g)
    (hg_prod : p.r₂ * Real.exp (ppmHv p u).re * (p.R + Δ) ≤ p.r₀ * p.r₁ - g)
    (hhv_abs : |(ppmHv p u).im| ≤ 2 * (e₀ + e₁) * Real.pi)
    (hδ_le_of : ∀ x, x ≤ max e₀ e₁ * Real.pi + ppmC p * ppmErr p →
      x + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi)
    (hp1 : ¬(6 * p.ov / 5 ≤ t ∧ t ≤ ppmFHi0 p - 6 * p.ov / 5))
    (hp2 : ¬(ppmFHi0 p + p.ov / 5 ≤ t ∧ t ≤ 1 - p.ov / 5)) :
    leftShift3 (-Δ) (ppmDisc p u) ∈ m5D1Domain3 := by
  have hC_lt1 := ppmC_lt_one hvalp
  have hw := ppmDisc_window_bounds hvalp ht hp1 hp2
  change _ at hw
  dsimp only at hw
  rw [← hu_eq] at hw
  have hhv_lo : (1 / 2 : ℝ) * (e₀ + e₁) * Real.pi ≤ (ppmHv p u).im := by
    have hCH_eq : ppmCH p = (39 / 40 : ℝ) * (e₀ + e₁) := by
      dsimp [ppmCH]; rw [hpe0, hpe1]
    have hnn : 0 ≤ (e₀ + e₁) * Real.pi := by positivity
    have hw1 : (3 / 4 : ℝ) * ppmCH p * Real.pi ≤ (ppmHv p u).im := hw.1
    rw [hCH_eq] at hw1
    linarith only [hw1, hnn]
  have h0_cb := ppmAng0_im_mem_Ioo hvalp hu_cb
  have h1_cb := ppmAng1_im_mem_Ioo hvalp hu_cb
  have hALo0_gt : (a₀ + a₁ - Real.pi) / 2 < ppmALo0 p := by
    have hs := ppmASum_ge hvalp
    have heq : ppmALo0 p = ppmASum p - ppmAHi1 p := rfl
    have hA1 : ppmAHi1 p = Real.pi - e₁ * Real.pi := by dsimp [ppmAHi1]; rw [hpe1]; ring
    rw [hpa0, hpa1, hpov] at hs
    linarith only [hs, heq, hA1, hov_sum, mul_pos he₁_pos Real.pi_pos]
  have hALo1_gt : (a₀ + a₁ - Real.pi) / 2 < ppmALo1 p := by
    have hs := ppmASum_ge hvalp
    have heq : ppmALo1 p = ppmASum p - ppmAHi0 p := rfl
    have hA0 : ppmAHi0 p = Real.pi - e₀ * Real.pi := by dsimp [ppmAHi0]; rw [hpe0]; ring
    rw [hpa0, hpa1, hpov] at hs
    linarith only [hs, heq, hA0, hov_sum, mul_pos he₀_pos Real.pi_pos]
  obtain ⟨cut, hcut_def⟩ :
      ∃ cut : ℝ, cut = 4 * Real.pi * M_B * (e₀ + e₁) * Real.pi := ⟨_, rfl⟩
  have hcut_sub : cut ≤ (a₀ + a₁ - Real.pi) / 4 := by
    have h1 : cut = 2 * Real.pi * M_B * T := by
      rw [hcut_def, mul_assoc (4 * Real.pi * M_B), he_eq]; ring
    have h2 : M_B * T ≤ (a₀ + a₁ - Real.pi) / 48 := by
      calc M_B * T ≤ M_B * ((a₀ + a₁ - Real.pi) / (48 * M_B)) := by gcongr
        _ = (a₀ + a₁ - Real.pi) / 48 := by
          field_simp [(by linarith only [hMB_ge] : (0 : ℝ) < M_B).ne']
    rw [h1, show 2 * Real.pi * M_B * T = 2 * Real.pi * (M_B * T) from by ring]
    calc 2 * Real.pi * (M_B * T) ≤ 2 * Real.pi * ((a₀ + a₁ - Real.pi) / 48) := by gcongr
      _ ≤ 2 * 4 * ((a₀ + a₁ - Real.pi) / 48) := by
        gcongr; linarith only [Real.pi_lt_four]
      _ = (a₀ + a₁ - Real.pi) / 6 := by ring
      _ ≤ (a₀ + a₁ - Real.pi) / 4 := by gcongr; norm_num
  have hcut_pi4 : cut ≤ Real.pi / 4 := by
    have hsub_lt : a₀ + a₁ - Real.pi < Real.pi := by linarith only [ha₀.2, ha₁.2]
    linarith only [hcut_sub, hsub_lt]
  rcases hw.2.1 with hd0_sm | hd1_sm
  · have hd₀_4e :
        Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi := by
      rw [hpe0] at hd0_sm
      exact hδ_le_of _ (le_trans hd0_sm (by gcongr; exact le_max_left _ _))
    rcases le_or_gt cut (Real.pi - (ppmAng1 p u).im) with hd1_big | hd1_sm
    · obtain ⟨s_min, hs_def⟩ :
          ∃ s_min : ℝ, s_min = 8 * M_B * (e₀ + e₁) * Real.pi := ⟨_, rfl⟩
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
      have hδ_s_MB : (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) * M_B < s_min := by
        have h1 : 4 * (e₀ + e₁) * Real.pi * M_B = s_min / 2 := by rw [hs_def]; ring
        have h2 : (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) * M_B ≤
            4 * (e₀ + e₁) * Real.pi * M_B := by gcongr
        linarith only [h1, h2, hs_pos]
      have hδ_s : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| ≤ s_min := by
        have h0 : 0 ≤ Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| := by
          linarith only [h0_cb.2, ppmAHi0_lt_pi hvalp, abs_nonneg (ppmHv p u).im]
        calc Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|
            ≤ (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) * M_B :=
              le_mul_of_one_le_right h0 hMB_ge
          _ ≤ s_min := hδ_s_MB.le
      have hcrit : (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) +
            2 * p.r₂ * p.r₁ * Real.exp (6 * B)) *
            (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) < g * s_min := by
        rw [hpr0, hpr1, hpr2]
        have h0 : 0 ≤ Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| := by
          linarith only [h0_cb.2, ppmAHi0_lt_pi hvalp, abs_nonneg (ppmHv p u).im]
        have h1 : (32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₁ * Real.exp (6 * B)) *
              (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) ≤
            (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) :=
          mul_le_mul_of_nonneg_right hMB_prod.le h0
        have h2 : (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) <
            g * s_min := by
          rw [show (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) =
              g * ((Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) * M_B) from by
                rw [hg_def]; ring]
          exact mul_lt_mul_of_pos_left hδ_s_MB hg_pos
        exact lt_of_le_of_lt h1 h2
      have hd₁hv_pos : 0 < Real.pi - (ppmAng1 p u).im - (ppmHv p u).im := by
        have hhv_le : (ppmHv p u).im ≤ 2 * (e₀ + e₁) * Real.pi := (abs_le.mp hhv_abs).2
        have hcut_gt : 2 * (e₀ + e₁) * Real.pi < cut := by
          rw [hcut_def]
          have h2lt : 2 < 4 * Real.pi * M_B := by nlinarith only [Real.pi_gt_three, hMB_ge]
          have hes : 0 < (e₀ + e₁) * Real.pi := by positivity
          nlinarith only [h2lt, hes]
        linarith only [hd1_big, hhv_le, hcut_gt]
      have hd₁hv_lt : Real.pi - (ppmAng1 p u).im - (ppmHv p u).im < Real.pi := by
        have hhv_ge : -(2 * (e₀ + e₁) * Real.pi) ≤ (ppmHv p u).im := (abs_le.mp hhv_abs).1
        have h2e_le : 2 * (e₀ + e₁) * Real.pi ≤ (a₀ + a₁ - Real.pi) / 48 := by
          rw [mul_assoc 2, he_eq]; linarith only [hT_sub48]
        linarith only [h1_cb.1, hALo1_gt, hhv_ge, h2e_le, hsub_pos]
      exact ppm_quadCrit_021_of_ratio hvalp hu_cb hΔ.1 hg_pos hs_pos hB_ang hg_prod
        hd₁hv_pos hd₁hv_lt (le_trans hd₀_4e h4e_half) hδ_s hs_sin hcrit
    · have hd₀_le2 : Real.pi - (ppmAng0 p u).im ≤ 2 * (e₀ + e₁) * Real.pi := by
        have hce : ppmC p * ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
          simpa using mul_le_mul hC_lt1.le herr_lt_e herr_nn (by norm_num)
        have he0le : e₀ * Real.pi ≤ (e₀ + e₁) * Real.pi := by
          nlinarith only [he₁_pos, Real.pi_pos]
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
      have hd₁_pi4 : Real.pi - (ppmAng1 p u).im ≤ Real.pi / 4 := by
        linarith only [hd1_sm, hcut_pi4]
      have hr0'_ge : r₀ * Real.exp (-B) ≤ p.r₀ * Real.exp (ppmAng0 p u).re := by
        rw [hpr0]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hB_ang.1).1)
          hr₀_pos.le
      have hr1'_ge : r₁ * Real.exp (-B) ≤ p.r₁ * Real.exp (ppmAng1 p u).re := by
        rw [hpr1]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hB_ang.2.1).1)
          hr₁_pos.le
      have hrm_ge : min r₀ r₁ * Real.exp (-B) ≤
          min (p.r₀ * Real.exp (ppmAng0 p u).re) (p.r₁ * Real.exp (ppmAng1 p u).re) :=
        le_min (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le)
          hr0'_ge) (le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.exp_pos _).le) hr1'_ge)
      have hΔ_le2 : Δ ≤ min r₀ r₁ * Real.exp (-B) /
          (2 * Real.pi * (4 * Real.pi * M_B + 2)) :=
        le_trans hΔ.2 (by rw [hΔ_def]; exact min_le_right _ _)
      have hdrop : (Real.pi / 2) * (Δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
            (Real.pi - (ppmAng0 p u).im) +
          (Real.pi / 2) * (Δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
            (Real.pi - (ppmAng1 p u).im) < (ppmHv p u).im := by
        have hrm_pos : 0 < min r₀ r₁ * Real.exp (-B) := by
          have : 0 < min r₀ r₁ := lt_min hr₀_pos hr₁_pos
          positivity
        have hq0 : Δ / (p.r₀ * Real.exp (ppmAng0 p u).re) ≤
            Δ / (min r₀ r₁ * Real.exp (-B)) :=
          div_le_div_of_nonneg_left hΔ.1 hrm_pos (le_trans hrm_ge (min_le_left _ _))
        have hq1 : Δ / (p.r₁ * Real.exp (ppmAng1 p u).re) ≤
            Δ / (min r₀ r₁ * Real.exp (-B)) :=
          div_le_div_of_nonneg_left hΔ.1 hrm_pos (le_trans hrm_ge (min_le_right _ _))
        have hd0_nn : 0 ≤ Real.pi - (ppmAng0 p u).im := by
          linarith only [h0_cb.2, ppmAHi0_lt_pi hvalp]
        have hd1_nn : 0 ≤ Real.pi - (ppmAng1 p u).im := by
          linarith only [h1_cb.2, ppmAHi1_lt_pi hvalp]
        have hpi2_nn : 0 ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
        have hsum_d : (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ≤
            (4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi := by
          rw [hcut_def] at hd1_sm; linarith only [hd₀_le2, hd1_sm]
        have hΔ_div : Δ / (min r₀ r₁ * Real.exp (-B)) ≤
            1 / (2 * Real.pi * (4 * Real.pi * M_B + 2)) := by
          rw [div_le_iff₀ hrm_pos]
          calc Δ ≤ min r₀ r₁ * Real.exp (-B) / (2 * Real.pi * (4 * Real.pi * M_B + 2)) :=
                hΔ_le2
            _ = 1 / (2 * Real.pi * (4 * Real.pi * M_B + 2)) *
                  (min r₀ r₁ * Real.exp (-B)) := by ring
        have hlhs_le : (Real.pi / 2) * (Δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
              (Real.pi - (ppmAng0 p u).im) +
            (Real.pi / 2) * (Δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
              (Real.pi - (ppmAng1 p u).im) ≤
            (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
              ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) := by
          calc (Real.pi / 2) * (Δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
                (Real.pi - (ppmAng0 p u).im) +
              (Real.pi / 2) * (Δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
                (Real.pi - (ppmAng1 p u).im)
              ≤ (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
                  (Real.pi - (ppmAng0 p u).im) +
                (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
                  (Real.pi - (ppmAng1 p u).im) :=
                add_le_add
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq0 hpi2_nn) hd0_nn)
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hpi2_nn) hd1_nn)
            _ = (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
                  ((Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im)) := by ring
            _ ≤ (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
                  ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) :=
                mul_le_mul_of_nonneg_left hsum_d
                  (mul_nonneg hpi2_nn (div_nonneg hΔ.1 hrm_pos.le))
        have hfac_lt : (Real.pi / 2) * (1 / (2 * Real.pi * (4 * Real.pi * M_B + 2))) *
              ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) <
            (1 / 2 : ℝ) * (e₀ + e₁) * Real.pi := by
          have hden_ne : (4 * Real.pi * M_B + 2 : ℝ) ≠ 0 := by positivity
          have hsimp : (Real.pi / 2) * (1 / (2 * Real.pi * (4 * Real.pi * M_B + 2))) *
                ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) =
              (1 / 4 : ℝ) * (e₀ + e₁) * Real.pi := by
            field_simp [Real.pi_ne_zero, hden_ne]; ring
          have hes_pos : 0 < (e₀ + e₁) * Real.pi := by positivity
          linarith only [hsimp, hes_pos]
        have hbound : (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
              ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) ≤
            (Real.pi / 2) * (1 / (2 * Real.pi * (4 * Real.pi * M_B + 2))) *
              ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΔ_div hpi2_nn) (by positivity)
        exact lt_of_le_of_lt (le_trans hlhs_le hbound) (lt_of_lt_of_le hfac_lt hhv_lo)
      exact ppmDisc_eq_cutArg_sum_lt_two_pi hvalp hpR hu_cb hΔ.1
        (le_trans hd₀_pi4 (by linarith only [Real.pi_pos]))
        (le_trans hd₁_pi4 (by linarith only [Real.pi_pos])) hdrop
  · have hd₁_4e :
        Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi := by
      rw [hpe1] at hd1_sm
      exact hδ_le_of _ (le_trans hd1_sm (by gcongr; exact le_max_right _ _))
    rcases le_or_gt cut (Real.pi - (ppmAng0 p u).im) with hd0_big | hd0_sm
    · obtain ⟨s_min, hs_def⟩ :
          ∃ s_min : ℝ, s_min = 8 * M_B * (e₀ + e₁) * Real.pi := ⟨_, rfl⟩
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
      have hδ_s_MB : (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) * M_B < s_min := by
        have h1 : 4 * (e₀ + e₁) * Real.pi * M_B = s_min / 2 := by rw [hs_def]; ring
        have h2 : (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) * M_B ≤
            4 * (e₀ + e₁) * Real.pi * M_B :=
          mul_le_mul_of_nonneg_right hd₁_4e (by linarith only [hMB_ge])
        linarith only [h1, h2, hs_pos]
      have hδ_s : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| ≤ s_min := by
        have h1 : 0 ≤ Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| := by
          linarith only [h1_cb.2, ppmAHi1_lt_pi hvalp, abs_nonneg (ppmHv p u).im]
        calc Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|
            ≤ (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) * M_B :=
              le_mul_of_one_le_right h1 hMB_ge
          _ ≤ s_min := hδ_s_MB.le
      have hcrit : (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) +
            2 * p.r₂ * p.r₀ * Real.exp (6 * B)) *
            (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) < g * s_min := by
        rw [hpr0, hpr1, hpr2]
        have h0 : 0 ≤ Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| := by
          linarith only [h1_cb.2, ppmAHi1_lt_pi hvalp, abs_nonneg (ppmHv p u).im]
        have h1 : (32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₀ * Real.exp (6 * B)) *
              (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) ≤
            (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) := by
          gcongr
        have h2 : (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) <
            g * s_min := by
          rw [show (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) =
              g * ((Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) * M_B) from by
                rw [hg_def]; ring]
          exact mul_lt_mul_of_pos_left hδ_s_MB hg_pos
        exact lt_of_le_of_lt h1 h2
      have hd₀hv_pos : 0 < Real.pi - (ppmAng0 p u).im - (ppmHv p u).im := by
        have hhv_le : (ppmHv p u).im ≤ 2 * (e₀ + e₁) * Real.pi := (abs_le.mp hhv_abs).2
        have hcut_gt : 2 * (e₀ + e₁) * Real.pi < cut := by
          rw [hcut_def]
          have h2lt : 2 < 4 * Real.pi * M_B := by nlinarith only [Real.pi_gt_three, hMB_ge]
          have hes : 0 < (e₀ + e₁) * Real.pi := by positivity
          nlinarith only [h2lt, hes]
        linarith only [hd0_big, hhv_le, hcut_gt]
      have hd₀hv_lt : Real.pi - (ppmAng0 p u).im - (ppmHv p u).im < Real.pi := by
        have hhv_ge : -(2 * (e₀ + e₁) * Real.pi) ≤ (ppmHv p u).im := (abs_le.mp hhv_abs).1
        have h2e_le : 2 * (e₀ + e₁) * Real.pi ≤ (a₀ + a₁ - Real.pi) / 48 := by
          rw [mul_assoc 2, he_eq]; linarith only [hT_sub48]
        linarith only [h0_cb.1, hALo0_gt, hhv_ge, h2e_le, hsub_pos]
      exact ppm_quadCrit_120_of_ratio hvalp hu_cb hΔ.1 hg_pos hs_pos hB_ang hg_prod
        hd₀hv_pos hd₀hv_lt (le_trans hd₁_4e h4e_half) hδ_s hs_sin hcrit
    · have hd₁_le2 : Real.pi - (ppmAng1 p u).im ≤ 2 * (e₀ + e₁) * Real.pi := by
        have hce : ppmC p * ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
          simpa using mul_le_mul hC_lt1.le herr_lt_e herr_nn (by norm_num)
        have he1le : e₁ * Real.pi ≤ (e₀ + e₁) * Real.pi := by
          nlinarith only [he₀_pos, Real.pi_pos]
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
      have hd₀_pi4 : Real.pi - (ppmAng0 p u).im ≤ Real.pi / 4 := by
        linarith only [hd0_sm, hcut_pi4]
      have hr0'_ge : r₀ * Real.exp (-B) ≤ p.r₀ * Real.exp (ppmAng0 p u).re := by
        rw [hpr0]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hB_ang.1).1)
          hr₀_pos.le
      have hr1'_ge : r₁ * Real.exp (-B) ≤ p.r₁ * Real.exp (ppmAng1 p u).re := by
        rw [hpr1]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hB_ang.2.1).1)
          hr₁_pos.le
      have hrm_ge : min r₀ r₁ * Real.exp (-B) ≤
          min (p.r₀ * Real.exp (ppmAng0 p u).re) (p.r₁ * Real.exp (ppmAng1 p u).re) :=
        le_min (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le)
          hr0'_ge) (le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.exp_pos _).le) hr1'_ge)
      have hΔ_le2 : Δ ≤ min r₀ r₁ * Real.exp (-B) /
          (2 * Real.pi * (4 * Real.pi * M_B + 2)) :=
        le_trans hΔ.2 (by rw [hΔ_def]; exact min_le_right _ _)
      have hdrop : (Real.pi / 2) * (Δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
            (Real.pi - (ppmAng0 p u).im) +
          (Real.pi / 2) * (Δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
            (Real.pi - (ppmAng1 p u).im) < (ppmHv p u).im := by
        have hrm_pos : 0 < min r₀ r₁ * Real.exp (-B) := by
          have : 0 < min r₀ r₁ := lt_min hr₀_pos hr₁_pos
          positivity
        have hq0 : Δ / (p.r₀ * Real.exp (ppmAng0 p u).re) ≤
            Δ / (min r₀ r₁ * Real.exp (-B)) :=
          div_le_div_of_nonneg_left hΔ.1 hrm_pos (le_trans hrm_ge (min_le_left _ _))
        have hq1 : Δ / (p.r₁ * Real.exp (ppmAng1 p u).re) ≤
            Δ / (min r₀ r₁ * Real.exp (-B)) :=
          div_le_div_of_nonneg_left hΔ.1 hrm_pos (le_trans hrm_ge (min_le_right _ _))
        have hd0_nn : 0 ≤ Real.pi - (ppmAng0 p u).im := by
          linarith only [h0_cb.2, ppmAHi0_lt_pi hvalp]
        have hd1_nn : 0 ≤ Real.pi - (ppmAng1 p u).im := by
          linarith only [h1_cb.2, ppmAHi1_lt_pi hvalp]
        have hpi2_nn : 0 ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
        have hsum_d : (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ≤
            (4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi := by
          rw [hcut_def] at hd0_sm; linarith only [hd₁_le2, hd0_sm]
        have hΔ_div : Δ / (min r₀ r₁ * Real.exp (-B)) ≤
            1 / (2 * Real.pi * (4 * Real.pi * M_B + 2)) := by
          rw [div_le_iff₀ hrm_pos]
          calc Δ ≤ min r₀ r₁ * Real.exp (-B) / (2 * Real.pi * (4 * Real.pi * M_B + 2)) :=
                hΔ_le2
            _ = 1 / (2 * Real.pi * (4 * Real.pi * M_B + 2)) *
                  (min r₀ r₁ * Real.exp (-B)) := by ring
        have hlhs_le : (Real.pi / 2) * (Δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
              (Real.pi - (ppmAng0 p u).im) +
            (Real.pi / 2) * (Δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
              (Real.pi - (ppmAng1 p u).im) ≤
            (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
              ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) := by
          calc (Real.pi / 2) * (Δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
                (Real.pi - (ppmAng0 p u).im) +
              (Real.pi / 2) * (Δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
                (Real.pi - (ppmAng1 p u).im)
              ≤ (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
                  (Real.pi - (ppmAng0 p u).im) +
                (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
                  (Real.pi - (ppmAng1 p u).im) :=
                add_le_add
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq0 hpi2_nn) hd0_nn)
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hpi2_nn) hd1_nn)
            _ = (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
                  ((Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im)) := by ring
            _ ≤ (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
                  ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) :=
                mul_le_mul_of_nonneg_left hsum_d
                  (mul_nonneg hpi2_nn (div_nonneg hΔ.1 hrm_pos.le))
        have hfac_lt : (Real.pi / 2) * (1 / (2 * Real.pi * (4 * Real.pi * M_B + 2))) *
              ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) <
            (1 / 2 : ℝ) * (e₀ + e₁) * Real.pi := by
          have hden_ne : (4 * Real.pi * M_B + 2 : ℝ) ≠ 0 := by positivity
          have hsimp : (Real.pi / 2) * (1 / (2 * Real.pi * (4 * Real.pi * M_B + 2))) *
                ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) =
              (1 / 4 : ℝ) * (e₀ + e₁) * Real.pi := by
            field_simp [Real.pi_ne_zero, hden_ne]; ring
          have hes_pos : 0 < (e₀ + e₁) * Real.pi := by positivity
          linarith only [hsimp, hes_pos]
        have hbound : (Real.pi / 2) * (Δ / (min r₀ r₁ * Real.exp (-B))) *
              ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) ≤
            (Real.pi / 2) * (1 / (2 * Real.pi * (4 * Real.pi * M_B + 2))) *
              ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hΔ_div hpi2_nn) (by positivity)
        exact lt_of_le_of_lt (le_trans hlhs_le hbound) (lt_of_lt_of_le hfac_lt hhv_lo)
      exact ppmDisc_eq_cutArg_sum_lt_two_pi hvalp hpR hu_cb hΔ.1
        (le_trans hd₀_pi4 (by linarith only [Real.pi_pos]))
        (le_trans hd₁_pi4 (by linarith only [Real.pi_pos])) hdrop

private lemma exists_ppmDisc_eq_with_margin {W₀ : Fin 3 → ℂ} (hW : W₀ ∈ O_ppm_eq) :
    ∃ (p : PPMDiscParams) (Δ_max : ℝ),
      PPMValid p ∧ p.R = 0 ∧ p.r₀ = ‖W₀ 0‖ ∧ p.r₁ = ‖W₀ 1‖ ∧ p.r₂ = ‖W₀ 2‖ ∧
      p.a₀ = cutArg (W₀ 0) ∧ p.a₁ = cutArg (W₀ 1) ∧ ppmDisc p 0 = W₀ ∧ 0 < Δ_max ∧
      (∀ Δ ∈ Set.Icc (0 : ℝ) Δ_max, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
        leftShift3 (-Δ) (ppmDisc p u) ∈ m5D1Domain3) ∧
      (∀ c_edge M R₂ : ℝ, 0 < c_edge → 1 ≤ M → 0 ≤ R₂ →
        2 * Real.pi - (cutArg (W₀ 0) + cutArg (W₀ 1)) < 1 / 4 →
        c_edge * (2 * Real.pi - (cutArg (W₀ 0) + cutArg (W₀ 1))) ≤
          min (Real.pi - cutArg (W₀ 0)) (Real.pi - cutArg (W₀ 1)) →
        M⁻¹ ≤ ‖W₀ 0‖ → ‖W₀ 0‖ ≤ M → M⁻¹ ≤ ‖W₀ 1‖ → ‖W₀ 1‖ ≤ M → ‖W₀ 2‖ ≤ R₂ →
        min (‖W₀ 0‖ * ‖W₀ 1‖ / (‖W₀ 2‖ * ppmEqLamFactor c_edge))
          (ppmEqDistFloor M R₂ c_edge) ≤ Δ_max) := by
  obtain ⟨r₀, hr0_def⟩ : ∃ r₀ : ℝ, r₀ = ‖W₀ 0‖ := ⟨_, rfl⟩
  obtain ⟨r₁, hr1_def⟩ : ∃ r₁ : ℝ, r₁ = ‖W₀ 1‖ := ⟨_, rfl⟩
  obtain ⟨r₂, hr2_def⟩ : ∃ r₂ : ℝ, r₂ = ‖W₀ 2‖ := ⟨_, rfl⟩
  obtain ⟨a₀, ha0_def⟩ : ∃ a₀ : ℝ, a₀ = cutArg (W₀ 0) := ⟨_, rfl⟩
  obtain ⟨a₁, ha1_def⟩ : ∃ a₁ : ℝ, a₁ = cutArg (W₀ 1) := ⟨_, rfl⟩
  have h0_ne : W₀ 0 ≠ 0 := fun h => by
    have := hW.1.2.1; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have h1_ne : W₀ 1 ≠ 0 := fun h => by
    have := hW.1.2.2.1; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have h2_ne : W₀ 2 ≠ 0 := fun h => by
    have := hW.1.2.2.2; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hr₀_pos : 0 < r₀ := by rw [hr0_def]; exact norm_pos_iff.mpr h0_ne
  have hr₁_pos : 0 < r₁ := by rw [hr1_def]; exact norm_pos_iff.mpr h1_ne
  have hr₂_pos : 0 < r₂ := by rw [hr2_def]; exact norm_pos_iff.mpr h2_ne
  have ha₀ : a₀ ∈ Set.Ioo 0 Real.pi := by rw [ha0_def]; exact cutArg_pos_of_im_neg hW.1.2.1
  have ha₁ : a₁ ∈ Set.Ioo 0 Real.pi := by rw [ha1_def]; exact cutArg_pos_of_im_neg hW.1.2.2.1
  have ha₂ : cutArg (W₀ 2) ∈ Set.Ioo (-Real.pi) 0 := cutArg_neg_of_im_pos hW.1.2.2.2
  have ha_eq : cutArg (W₀ 2) = a₀ + a₁ - 2 * Real.pi := by
    have := hW.2; rw [← ha0_def, ← ha1_def] at this; linarith only [this]
  have ha_sum : Real.pi < a₀ + a₁ := by linarith only [ha₂.1, ha_eq]
  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, E = 2 * Real.pi - (a₀ + a₁) := ⟨_, rfl⟩
  have hE_pos : 0 < E := by rw [hE_def]; linarith only [ha₀.2, ha₁.2]
  have hE_pos' : 0 < 2 * Real.pi - (a₀ + a₁) := by rw [← hE_def]; exact hE_pos
  have hsub_pos : 0 < a₀ + a₁ - Real.pi := sub_pos.mpr ha_sum
  obtain ⟨ov, hov_def⟩ : ∃ ov : ℝ, ov = min (1 / 40 : ℝ) (min ((a₀ + a₁ - Real.pi) / (16 * Real.pi))
      ((9 / 40 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / E)) := ⟨_, rfl⟩
  have hov_pos : 0 < ov := by
    rw [hov_def]
    refine lt_min (by norm_num) (lt_min (div_pos hsub_pos (by positivity)) ?_)
    exact div_pos (mul_pos (by norm_num)
      (lt_min (by linarith only [ha₀.2]) (by linarith only [ha₁.2]))) hE_pos
  have hov_lt : ov < 1 / 20 := by
    rw [hov_def]; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hov_sum : 4 * ov * Real.pi < (a₀ + a₁ - Real.pi) / 2 := by
    have h1 : ov ≤ (a₀ + a₁ - Real.pi) / (16 * Real.pi) := by
      rw [hov_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : 4 * ov * Real.pi ≤ (a₀ + a₁ - Real.pi) / 4 := by
      calc 4 * ov * Real.pi ≤ 4 * ((a₀ + a₁ - Real.pi) / (16 * Real.pi)) * Real.pi := by gcongr
        _ = (a₀ + a₁ - Real.pi) / 4 := by field_simp [Real.pi_ne_zero]; ring
    linarith only [h2, hsub_pos]
  have hov_gap : 2 * ov ≤ (9 / 20 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / E := by
    have h1 : ov ≤ (9 / 40 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / E := by
      rw [hov_def]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    calc 2 * ov ≤ 2 * ((9 / 40 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / E) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (9 / 20 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / E := by ring
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = 12 + 2 * |Real.log (ov / 10)| := ⟨_, rfl⟩
  have hB_pos : 0 < B := by rw [hB_def]; positivity
  obtain ⟨M_B, hMB_def⟩ : ∃ M_B : ℝ, M_B = 1 + 100 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) +
      r₂ * max r₀ r₁ * Real.exp (6 * B)) / (r₀ * r₁) := ⟨_, rfl⟩
  have hMB_ge : 1 ≤ M_B := by
    have hnn : 0 ≤ 100 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) +
        r₂ * max r₀ r₁ * Real.exp (6 * B)) / (r₀ * r₁) := by positivity
    rw [hMB_def]; linarith only [hnn]
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = min (min (Real.pi - a₀) (Real.pi - a₁))
      (min (1 / 4 : ℝ) (min (E / (48 * M_B)) ((a₀ + a₁ - Real.pi) / (48 * M_B)))) := ⟨_, rfl⟩
  have hT_pos : 0 < T := by
    rw [hT_def]
    exact lt_min (lt_min (by linarith only [ha₀.2]) (by linarith only [ha₁.2]))
      (lt_min (by positivity) (lt_min (div_pos hE_pos (by linarith only [hMB_ge]))
        (div_pos hsub_pos (by linarith only [hMB_ge]))))
  obtain ⟨e₀, he0_def⟩ : ∃ e₀ : ℝ, e₀ = T / (4 * Real.pi) := ⟨_, rfl⟩
  obtain ⟨e₁, he1_def⟩ : ∃ e₁ : ℝ, e₁ = T / (4 * Real.pi) := ⟨_, rfl⟩
  have he₀_pos : 0 < e₀ := by rw [he0_def]; positivity
  have he₁_pos : 0 < e₁ := by rw [he1_def]; positivity
  have he_sum_small : e₀ + e₁ ≤ 1 / 8 := by
    have hT_pi : T ≤ 1 / 4 := by
      rw [hT_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have heq : e₀ + e₁ = T / (2 * Real.pi) := by rw [he0_def, he1_def]; ring
    rw [heq]
    calc T / (2 * Real.pi) ≤ (1 / 4 : ℝ) / (2 * Real.pi) := by gcongr
      _ ≤ (1 / 4 : ℝ) / 2 := by gcongr; linarith only [Real.pi_gt_three]
      _ = 1 / 8 := by norm_num
  have he₀_half : e₀ * Real.pi ≤ (Real.pi - a₀) / 2 := by
    have hT0 : T ≤ Real.pi - a₀ := by
      rw [hT_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
    have heq : e₀ * Real.pi = T / 4 := by rw [he0_def]; field_simp [Real.pi_ne_zero]
    linarith only [hT0, heq, ha₀.2]
  have he₁_half : e₁ * Real.pi ≤ (Real.pi - a₁) / 2 := by
    have hT1 : T ≤ Real.pi - a₁ := by
      rw [hT_def]; exact le_trans (min_le_left _ _) (min_le_right _ _)
    have heq : e₁ * Real.pi = T / 4 := by rw [he1_def]; field_simp [Real.pi_ne_zero]
    linarith only [hT1, heq, ha₁.2]
  have hov_gap' : 2 * ov ≤ (9 / 20 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) /
      (2 * Real.pi - (a₀ + a₁)) := by rwa [← hE_def]
  obtain ⟨ρ, K, hval, herr_tight⟩ := exists_ppmValid_of_e0_e1 (R := 0) le_rfl
    hr₀_pos hr₁_pos hr₂_pos (by rw [mul_zero]; exact (mul_pos hr₀_pos hr₁_pos).le)
    ha₀ ha₁ ha_sum hov_pos hov_lt hov_sum hov_gap'
    he₀_pos he₁_pos he_sum_small he₀_half he₁_half
  obtain ⟨p, hvalp, herr_tightp, hpR, hpr0, hpr1, hpr2, hpa0, hpa1, hpov, hpe0, hpe1, hB_eq⟩ :
      ∃ p : PPMDiscParams, PPMValid p ∧
        ppmErr p ≤ min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100) ∧
        p.R = 0 ∧ p.r₀ = r₀ ∧ p.r₁ = r₁ ∧ p.r₂ = r₂ ∧ p.a₀ = a₀ ∧ p.a₁ = a₁ ∧
        p.ov = ov ∧ p.e₀ = e₀ ∧ p.e₁ = e₁ ∧ ppmBRe p = B :=
    ⟨⟨0, r₀, r₁, r₂, a₀, a₁, ov, e₀, e₁, ρ, ov / 10, K⟩, hval, herr_tight,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp [ppmBRe]; rw [hB_def]⟩
  obtain ⟨Δ_max, hΔ_def⟩ : ∃ Δ_max : ℝ, Δ_max = min (r₀ * r₁ / (2 * r₂ * Real.exp (2 * B)))
      (min r₀ r₁ * Real.exp (-B) / (2 * Real.pi * (4 * Real.pi * M_B + 2))) := ⟨_, rfl⟩
  have hΔ_pos : 0 < Δ_max := by
    rw [hΔ_def]
    refine lt_min ?_ ?_
    · exact div_pos (mul_pos hr₀_pos hr₁_pos) (by positivity)
    · have hmin_pos : 0 < min r₀ r₁ := lt_min hr₀_pos hr₁_pos
      exact div_pos (mul_pos hmin_pos (Real.exp_pos _)) (by positivity)
  have hp_zero : ppmDisc p 0 = W₀ := by
    rw [ppmDisc_zero hvalp]
    ext k
    fin_cases k
    · have hpol := Complex.norm_mul_exp_arg_mul_I (-W₀ 0)
      have h0 : ‖-W₀ 0‖ = r₀ := by rw [hr0_def]; exact norm_neg (W₀ 0)
      have ha : (-W₀ 0).arg = a₀ := by rw [ha0_def]; rfl
      rw [h0, ha] at hpol
      dsimp; rw [hpR, hpr0, hpa0, Complex.ofReal_zero, zero_sub,
        show Complex.I * (a₀ : ℂ) = (a₀ : ℂ) * Complex.I from mul_comm _ _, hpol]
      ring
    · have hpol := Complex.norm_mul_exp_arg_mul_I (-W₀ 1)
      have h1 : ‖-W₀ 1‖ = r₁ := by rw [hr1_def]; exact norm_neg (W₀ 1)
      have ha : (-W₀ 1).arg = a₁ := by rw [ha1_def]; rfl
      rw [h1, ha] at hpol
      dsimp; rw [hpR, hpr1, hpa1, Complex.ofReal_zero, zero_sub,
        show Complex.I * (a₁ : ℂ) = (a₁ : ℂ) * Complex.I from mul_comm _ _, hpol]
      ring
    · have hpol := Complex.norm_mul_exp_arg_mul_I (-W₀ 2)
      have h2 : ‖-W₀ 2‖ = r₂ := by rw [hr2_def]; exact norm_neg (W₀ 2)
      have ha : (-W₀ 2).arg = cutArg (W₀ 2) := rfl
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
      dsimp; rw [hpr2, hpa0, hpa1,
        show Complex.I * ((a₀ : ℂ) + (a₁ : ℂ)) = ((a₀ + a₁ : ℝ) : ℂ) * Complex.I from by
          push_cast; ring]
      calc -(r₂ : ℂ) * Complex.exp (((a₀ + a₁ : ℝ) : ℂ) * Complex.I)
          = -((r₂ : ℂ) * Complex.exp (((a₀ + a₁ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = -(-W₀ 2) := by rw [hpol]
        _ = W₀ 2 := neg_neg _
  refine ⟨p, Δ_max, hvalp, hpR, by rwa [hr0_def] at hpr0, by rwa [hr1_def] at hpr1,
    by rwa [hr2_def] at hpr2, by rwa [ha0_def] at hpa0, by rwa [ha1_def] at hpa1,
    hp_zero, hΔ_pos, ?_, ?_⟩
  · intro Δ hΔ u hu
    obtain ⟨t, ht, hu_eq⟩ := mem_sphere_zero_one_iff_exp hu
    have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, hu_eq, Complex.norm_exp_ofReal_mul_I]
    have hB_ang : |(ppmAng0 p u).re| ≤ B ∧ |(ppmAng1 p u).re| ≤ B ∧ |(ppmHv p u).re| ≤ B := by
      have hre := ppmAng_re_abs_le hvalp hu_cb
      have hC1 : ppmC p < 1 := ppmC_lt_one hvalp
      have hCH1 : 2 * ppmCH p ≤ 1 / 4 := by
        have hch : ppmCH p = (39 / 40 : ℝ) * (e₀ + e₁) := by dsimp [ppmCH]; rw [hpe0, hpe1]
        linarith only [hch, he_sum_small]
      have hB_nn : 0 ≤ B := hB_pos.le
      rw [hB_eq] at hre
      exact ⟨le_trans hre.1 (mul_le_of_le_one_left hB_nn hC1.le),
        le_trans hre.2.1 (mul_le_of_le_one_left hB_nn hC1.le),
        le_trans hre.2.2 (mul_le_of_le_one_left hB_nn (by linarith only [hCH1]))⟩
    obtain ⟨g, hg_def⟩ : ∃ g : ℝ, g = r₀ * r₁ / 2 := ⟨_, rfl⟩
    have hg_pos : 0 < g := by rw [hg_def]; positivity
    have hg_prod : p.r₂ * Real.exp (ppmHv p u).re * (p.R + Δ) ≤ p.r₀ * p.r₁ - g := by
      rw [hpR, zero_add, hpr2, hpr0, hpr1]
      have hexp_hv : Real.exp (ppmHv p u).re ≤ Real.exp (2 * B) :=
        Real.exp_le_exp.mpr (le_trans (abs_le.mp hB_ang.2.2).2 (by linarith only [hB_pos]))
      have hΔ_le1 : Δ ≤ r₀ * r₁ / (2 * r₂ * Real.exp (2 * B)) := by
        have hΔ2 := hΔ.2; rw [hΔ_def] at hΔ2; exact le_trans hΔ2 (min_le_left _ _)
      have h2 : r₂ * Real.exp (ppmHv p u).re * Δ ≤
          r₂ * Real.exp (2 * B) * (r₀ * r₁ / (2 * r₂ * Real.exp (2 * B))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp_hv hr₂_pos.le) hΔ_le1 hΔ.1
          (by positivity)
      have h3 : r₂ * Real.exp (2 * B) * (r₀ * r₁ / (2 * r₂ * Real.exp (2 * B))) = r₀ * r₁ / 2 := by
        field_simp [hr₂_pos.ne', (Real.exp_pos (2 * B)).ne']
      linarith only [h2, h3, hg_def]
    have hT_pi8 : T ≤ 1 / 4 := by
      rw [hT_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hT_E : T ≤ E / (48 * M_B) := by
      rw [hT_def]; exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hT_sub : T ≤ (a₀ + a₁ - Real.pi) / (48 * M_B) := by
      rw [hT_def]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h48_pos : (0 : ℝ) < 48 := by norm_num
    have hT_E48 : T ≤ E / 48 :=
      le_trans hT_E (div_le_div_of_nonneg_left hE_pos.le h48_pos (by linarith only [hMB_ge]))
    have hT_sub48 : T ≤ (a₀ + a₁ - Real.pi) / 48 :=
      le_trans hT_sub (div_le_div_of_nonneg_left hsub_pos.le h48_pos (by linarith only [hMB_ge]))
    have he_eq : (e₀ + e₁) * Real.pi = T / 2 := by
      rw [he0_def, he1_def]; field_simp [Real.pi_ne_zero]; ring
    have herr_lt_e : ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
      have h1 : ppmErr p ≤ e₀ * Real.pi / 100 := le_trans herr_tightp (min_le_left _ _)
      have h2 : e₀ * Real.pi / 100 ≤ (e₀ + e₁) * Real.pi / 100 := by gcongr; linarith only [he₁_pos]
      exact le_trans h1 h2
    have hC_lt1 := ppmC_lt_one hvalp
    have hhv_abs : |(ppmHv p u).im| ≤ 2 * (e₀ + e₁) * Real.pi := by
      have h1 := ppmHv_abs_im_le_closedBall hvalp hu_cb
      rwa [hpe0, hpe1] at h1
    have herr_nn : 0 ≤ ppmErr p := by
      dsimp [ppmErr]
      have hsin : 0 < Real.sin (Real.pi * (p.ov / 10)) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith only [Real.pi_pos, hvalp.hov_pos])
          (by nlinarith only [Real.pi_pos, hvalp.hov_lt])
      have h1ρ : 0 < 1 - p.ρ := by linarith only [hvalp.hρ_hi]
      have h2ρ : 0 < 1 + p.ρ := by linarith only [hvalp.hρ_lo]
      exact div_nonneg (mul_nonneg (by norm_num) (div_nonneg h1ρ.le h2ρ.le)) hsin.le
    have hδ_le_of : ∀ x, x ≤ max e₀ e₁ * Real.pi + ppmC p * ppmErr p →
        x + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi := by
      intro x hx
      have hmax : max e₀ e₁ ≤ e₀ + e₁ :=
        max_le (by linarith only [he₁_pos]) (by linarith only [he₀_pos])
      have hce : ppmC p * ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
        simpa using mul_le_mul hC_lt1.le herr_lt_e herr_nn (by norm_num)
      have h1 : max e₀ e₁ * Real.pi ≤ (e₀ + e₁) * Real.pi :=
        mul_le_mul_of_nonneg_right hmax Real.pi_pos.le
      have hpos : 0 ≤ (e₀ + e₁) * Real.pi := by positivity
      linarith only [hx, hhv_abs, hce, h1, hpos]
    have h4e_half : 4 * (e₀ + e₁) * Real.pi ≤ 1 / 2 := by
      rw [mul_assoc 4, he_eq]
      linarith only [hT_pi8]
    have hMB_prod : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₁ * Real.exp (6 * B) <
        M_B * (r₀ * r₁) / 2 := by
      have hr1_le : r₁ ≤ max r₀ r₁ := le_max_right _ _
      have h1 : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₁ * Real.exp (6 * B) ≤
          32 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B)) := by
        have hle : r₂ * r₁ * Real.exp (6 * B) ≤ r₂ * max r₀ r₁ * Real.exp (6 * B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1_le hr₂_pos.le)
            (Real.exp_pos _).le
        have hnn2 : 0 ≤ r₂ * r₁ * Real.exp (6 * B) := by positivity
        linarith only [hle, hnn2]
      have h2 : M_B * (r₀ * r₁) / 2 = r₀ * r₁ / 2 +
          50 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B)) := by
        rw [hMB_def]; field_simp [(mul_pos hr₀_pos hr₁_pos).ne']; ring
      have hnn : 0 ≤ max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B) := by
        positivity
      linarith only [h1, h2, hnn, mul_pos hr₀_pos hr₁_pos]
    have hMB_prod0 : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₀ * Real.exp (6 * B) <
        M_B * (r₀ * r₁) / 2 := by
      have hr0_le : r₀ ≤ max r₀ r₁ := le_max_left _ _
      have h1 : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₀ * Real.exp (6 * B) ≤
          32 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B)) := by
        have hle : r₂ * r₀ * Real.exp (6 * B) ≤ r₂ * max r₀ r₁ * Real.exp (6 * B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr0_le hr₂_pos.le)
            (Real.exp_pos _).le
        have hnn2 : 0 ≤ r₂ * r₀ * Real.exp (6 * B) := by positivity
        linarith only [hle, hnn2]
      have h2 : M_B * (r₀ * r₁) / 2 = r₀ * r₁ / 2 +
          50 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B)) := by
        rw [hMB_def]; field_simp [(mul_pos hr₀_pos hr₁_pos).ne']; ring
      have hnn : 0 ≤ max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B) := by
        positivity
      linarith only [h1, h2, hnn, mul_pos hr₀_pos hr₁_pos]
    by_cases hp1 : 6 * p.ov / 5 ≤ t ∧ t ≤ ppmFHi0 p - 6 * p.ov / 5
    · have hb := ppmDisc_plateau1_bounds hvalp hp1.1 hp1.2
      change _ at hb
      dsimp only at hb
      rw [← hu_eq] at hb
      have hd₀_small : Real.pi - (ppmAng0 p u).im ≤ max e₀ e₁ * Real.pi + ppmC p * ppmErr p := by
        rw [← hpe0]; exact le_trans hb.1 (by gcongr; exact le_max_left _ _)
      have hδ_4e : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi :=
        hδ_le_of _ hd₀_small
      have hδ_le : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| ≤ 1 / 2 :=
        le_trans hδ_4e h4e_half
      have h1_im := ppmAng1_im_mem_Ioo hvalp hu_cb
      have hd₁_lo : E / 4 ≤ Real.pi - (ppmAng1 p u).im := by
        have hce : ppmC p * ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
          simpa using mul_le_mul hC_lt1.le herr_lt_e herr_nn (by norm_num)
        have he0pi : e₀ * Real.pi ≤ T / 4 := by
          have : e₀ * Real.pi = T / 4 := by rw [he0_def]; field_simp [Real.pi_ne_zero]
          linarith only [this]
        have hT_E1 : T ≤ E / 48 := hT_E48
        have hep_E : (e₀ + e₁) * Real.pi ≤ E / 96 := by rw [he_eq]; linarith only [hT_E1]
        have hb21 : Real.pi - ppmALo1 p - ppmC p * ppmErr p ≤ Real.pi - (ppmAng1 p u).im := hb.2.1
        have hb4 := hb.2.2.2.2
        rw [hpa0, hpa1, ← hE_def, hpe0] at hb4
        linarith only [hb21, hb4, hce, he0pi, hT_E1, hep_E, hE_pos]
      have hd₁_up : Real.pi - (ppmAng1 p u).im < Real.pi - (a₀ + a₁ - Real.pi) / 2 := by
        have h21 := hb.2.2.1; have h22 := hb.2.2.2.1
        rw [hpa0, hpa1] at h22; linarith only [h21, h22]
      have hd₁_nn : 0 ≤ Real.pi - (ppmAng1 p u).im := by linarith only [hd₁_lo, hE_pos]
      have hd₁_pi : Real.pi - (ppmAng1 p u).im ≤ Real.pi := by linarith only [hd₁_up, hsub_pos]
      obtain ⟨s_min, hs_def⟩ :
          ∃ s_min : ℝ, s_min = (2 / Real.pi) * min (E / 4) ((a₀ + a₁ - Real.pi) / 2) := ⟨_, rfl⟩
      have hs_pos : 0 < s_min := by rw [hs_def]; positivity
      have hs_sin : s_min ≤ Real.sin (Real.pi - (ppmAng1 p u).im) := by
        rw [hs_def]
        have hsin_ge := sin_ge_two_div_pi_mul_min hd₁_nn hd₁_pi
        refine le_trans (mul_le_mul_of_nonneg_left
          (le_min (le_trans (min_le_left _ _) hd₁_lo)
            (le_trans (min_le_right _ _) (by linarith only [hd₁_up]))) (by positivity)) hsin_ge
      have hδ_s_MB : (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) * M_B < s_min := by
        have h4e : 4 * (e₀ + e₁) * Real.pi = 2 * T := by rw [mul_assoc 4, he_eq]; ring
        have hs_ge : min E (a₀ + a₁ - Real.pi) / (2 * Real.pi) ≤ s_min := by
          rw [hs_def]
          have hm : min E (a₀ + a₁ - Real.pi) / 4 ≤ min (E / 4) ((a₀ + a₁ - Real.pi) / 2) := by
            refine le_min ?_ ?_
            · linarith only [min_le_left E (a₀ + a₁ - Real.pi)]
            · linarith only [min_le_right E (a₀ + a₁ - Real.pi), hsub_pos]
          calc min E (a₀ + a₁ - Real.pi) / (2 * Real.pi)
              = (2 / Real.pi) * (min E (a₀ + a₁ - Real.pi) / 4) := by
                field_simp [Real.pi_ne_zero]; ring
            _ ≤ (2 / Real.pi) * min (E / 4) ((a₀ + a₁ - Real.pi) / 2) := by gcongr
        have hT_min : 2 * T * M_B ≤ min E (a₀ + a₁ - Real.pi) / 24 := by
          have hm1 : T ≤ min E (a₀ + a₁ - Real.pi) / (48 * M_B) := by
            rcases le_total E (a₀ + a₁ - Real.pi) with h | h
            · simpa [min_eq_left h] using hT_E
            · simpa [min_eq_right h] using hT_sub
          have hm2 : T * M_B ≤ min E (a₀ + a₁ - Real.pi) / 48 := by
            calc T * M_B ≤ (min E (a₀ + a₁ - Real.pi) / (48 * M_B)) * M_B := by gcongr
              _ = min E (a₀ + a₁ - Real.pi) / 48 := by
                field_simp [(by linarith only [hMB_ge] : (0 : ℝ) < M_B).ne']
          linarith only [hm2]
        have h24_lt : min E (a₀ + a₁ - Real.pi) / 24 <
            min E (a₀ + a₁ - Real.pi) / (2 * Real.pi) := by
          have hm_pos : 0 < min E (a₀ + a₁ - Real.pi) := lt_min hE_pos hsub_pos
          exact div_lt_div_of_pos_left hm_pos (by positivity) (by linarith only [Real.pi_lt_four])
        calc (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) * M_B
            ≤ 4 * (e₀ + e₁) * Real.pi * M_B := by gcongr
          _ = 2 * T * M_B := by rw [h4e]
          _ ≤ min E (a₀ + a₁ - Real.pi) / 24 := hT_min
          _ < min E (a₀ + a₁ - Real.pi) / (2 * Real.pi) := h24_lt
          _ ≤ s_min := hs_ge
      have hδ_s : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| ≤ s_min := by
        have h0 : 0 ≤ Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| := by
          have h0_im := ppmAng0_im_mem_Ioo hvalp hu_cb
          linarith only [h0_im.2, ppmAHi0_lt_pi hvalp, abs_nonneg (ppmHv p u).im]
        calc Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|
            ≤ (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) * M_B :=
              le_mul_of_one_le_right h0 hMB_ge
          _ ≤ s_min := hδ_s_MB.le
      have hcrit : (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) +
            2 * p.r₂ * p.r₁ * Real.exp (6 * B)) *
            (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) < g * s_min := by
        rw [hpr0, hpr1, hpr2]
        have h0 : 0 ≤ Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| := by
          have h0_im := ppmAng0_im_mem_Ioo hvalp hu_cb
          linarith only [h0_im.2, ppmAHi0_lt_pi hvalp, abs_nonneg (ppmHv p u).im]
        have h1 : (32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₁ * Real.exp (6 * B)) *
              (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) ≤
            (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) :=
          mul_le_mul_of_nonneg_right hMB_prod.le h0
        have h2 : (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) <
            g * s_min := by
          rw [show (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) =
              g * ((Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) * M_B) from by
                rw [hg_def]; ring]
          exact mul_lt_mul_of_pos_left hδ_s_MB hg_pos
        exact lt_of_le_of_lt h1 h2
      have hd₁hv_pos : 0 < Real.pi - (ppmAng1 p u).im - (ppmHv p u).im := by
        have hhv_le : (ppmHv p u).im ≤ 2 * (e₀ + e₁) * Real.pi := (abs_le.mp hhv_abs).2
        have hep_E : 2 * (e₀ + e₁) * Real.pi ≤ E / 48 := by
          rw [mul_assoc 2, he_eq]; linarith only [hT_E48]
        linarith only [hd₁_lo, hhv_le, hep_E, hE_pos]
      have hd₁hv_lt : Real.pi - (ppmAng1 p u).im - (ppmHv p u).im < Real.pi := by
        have hhv_ge : -(2 * (e₀ + e₁) * Real.pi) ≤ (ppmHv p u).im := (abs_le.mp hhv_abs).1
        have hep_sub : 2 * (e₀ + e₁) * Real.pi ≤ (a₀ + a₁ - Real.pi) / 48 := by
          rw [mul_assoc 2, he_eq]; linarith only [hT_sub48]
        linarith only [hd₁_up, hhv_ge, hep_sub, hsub_pos]
      exact ppm_quadCrit_021_of_ratio hvalp hu_cb hΔ.1 hg_pos hs_pos hB_ang hg_prod
        hd₁hv_pos hd₁hv_lt hδ_le hδ_s hs_sin hcrit
    · by_cases hp2 : ppmFHi0 p + p.ov / 5 ≤ t ∧ t ≤ 1 - p.ov / 5
      · have hb := ppmDisc_plateau2_bounds hvalp hp2.1 hp2.2
        change _ at hb
        dsimp only at hb
        rw [← hu_eq] at hb
        have hd₁_small : Real.pi - (ppmAng1 p u).im ≤ max e₀ e₁ * Real.pi + ppmC p * ppmErr p := by
          rw [← hpe1]; exact le_trans hb.1 (by gcongr; exact le_max_right _ _)
        have hδ_4e : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi :=
          hδ_le_of _ hd₁_small
        have hδ_le : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| ≤ 1 / 2 :=
          le_trans hδ_4e h4e_half
        have hd₀_lo : E / 4 ≤ Real.pi - (ppmAng0 p u).im := by
          have hce : ppmC p * ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
            simpa using mul_le_mul hC_lt1.le herr_lt_e herr_nn (by norm_num)
          have he1pi : e₁ * Real.pi ≤ T / 4 := by
            have : e₁ * Real.pi = T / 4 := by rw [he1_def]; field_simp [Real.pi_ne_zero]
            linarith only [this]
          have hT_E1 : T ≤ E / 48 := hT_E48
          have hep_E : (e₀ + e₁) * Real.pi ≤ E / 96 := by rw [he_eq]; linarith only [hT_E1]
          have hb21 : Real.pi - ppmALo0 p - ppmC p * ppmErr p ≤ Real.pi - (ppmAng0 p u).im := hb.2.1
          have hb4 := hb.2.2.2.2
          rw [hpa0, hpa1, ← hE_def, hpe1] at hb4
          linarith only [hb21, hb4, hce, he1pi, hT_E1, hep_E, hE_pos]
        have hd₀_up : Real.pi - (ppmAng0 p u).im < Real.pi - (a₀ + a₁ - Real.pi) / 2 := by
          have h21 := hb.2.2.1; have h22 := hb.2.2.2.1; rw [hpa0, hpa1] at h22
          linarith only [h21, h22]
        have hd₀_nn : 0 ≤ Real.pi - (ppmAng0 p u).im := by linarith only [hd₀_lo, hE_pos]
        have hd₀_pi : Real.pi - (ppmAng0 p u).im ≤ Real.pi := by linarith only [hd₀_up, hsub_pos]
        obtain ⟨s_min, hs_def⟩ :
            ∃ s_min : ℝ, s_min = (2 / Real.pi) * min (E / 4) ((a₀ + a₁ - Real.pi) / 2) := ⟨_, rfl⟩
        have hs_pos : 0 < s_min := by rw [hs_def]; positivity
        have hs_sin : s_min ≤ Real.sin (Real.pi - (ppmAng0 p u).im) := by
          rw [hs_def]
          have hsin_ge := sin_ge_two_div_pi_mul_min hd₀_nn hd₀_pi
          refine le_trans (mul_le_mul_of_nonneg_left
            (le_min (le_trans (min_le_left _ _) hd₀_lo)
              (le_trans (min_le_right _ _) (by linarith only [hd₀_up]))) (by positivity)) hsin_ge
        have hδ_s_MB : (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) * M_B < s_min := by
          have h4e : 4 * (e₀ + e₁) * Real.pi = 2 * T := by rw [mul_assoc 4, he_eq]; ring
          have hs_ge : min E (a₀ + a₁ - Real.pi) / (2 * Real.pi) ≤ s_min := by
            rw [hs_def]
            have hm : min E (a₀ + a₁ - Real.pi) / 4 ≤ min (E / 4) ((a₀ + a₁ - Real.pi) / 2) := by
              refine le_min ?_ ?_
              · linarith only [min_le_left E (a₀ + a₁ - Real.pi)]
              · linarith only [min_le_right E (a₀ + a₁ - Real.pi), hsub_pos]
            calc min E (a₀ + a₁ - Real.pi) / (2 * Real.pi)
                = (2 / Real.pi) * (min E (a₀ + a₁ - Real.pi) / 4) := by
                  field_simp [Real.pi_ne_zero]; ring
              _ ≤ (2 / Real.pi) * min (E / 4) ((a₀ + a₁ - Real.pi) / 2) := by gcongr
          have hT_min : 2 * T * M_B ≤ min E (a₀ + a₁ - Real.pi) / 24 := by
            have hm1 : T ≤ min E (a₀ + a₁ - Real.pi) / (48 * M_B) := by
              rcases le_total E (a₀ + a₁ - Real.pi) with h | h
              · simpa [min_eq_left h] using hT_E
              · simpa [min_eq_right h] using hT_sub
            have hm2 : T * M_B ≤ min E (a₀ + a₁ - Real.pi) / 48 := by
              calc T * M_B ≤ (min E (a₀ + a₁ - Real.pi) / (48 * M_B)) * M_B := by gcongr
                _ = min E (a₀ + a₁ - Real.pi) / 48 := by
                  field_simp [(by linarith only [hMB_ge] : (0 : ℝ) < M_B).ne']
            linarith only [hm2]
          have h24_lt : min E (a₀ + a₁ - Real.pi) / 24 <
              min E (a₀ + a₁ - Real.pi) / (2 * Real.pi) := by
            have hm_pos : 0 < min E (a₀ + a₁ - Real.pi) := lt_min hE_pos hsub_pos
            exact div_lt_div_of_pos_left hm_pos (by positivity) (by linarith only [Real.pi_lt_four])
          calc (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) * M_B
              ≤ 4 * (e₀ + e₁) * Real.pi * M_B := by gcongr
            _ = 2 * T * M_B := by rw [h4e]
            _ ≤ min E (a₀ + a₁ - Real.pi) / 24 := hT_min
            _ < min E (a₀ + a₁ - Real.pi) / (2 * Real.pi) := h24_lt
            _ ≤ s_min := hs_ge
        have hδ_s : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| ≤ s_min := by
          have h1 : 0 ≤ Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| := by
            have h1_im := ppmAng1_im_mem_Ioo hvalp hu_cb
            linarith only [h1_im.2, ppmAHi1_lt_pi hvalp, abs_nonneg (ppmHv p u).im]
          calc Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|
              ≤ (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) * M_B :=
                le_mul_of_one_le_right h1 hMB_ge
            _ ≤ s_min := hδ_s_MB.le
        have hcrit : (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) +
              2 * p.r₂ * p.r₀ * Real.exp (6 * B)) *
              (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) < g * s_min := by
          rw [hpr0, hpr1, hpr2]
          have h0 : 0 ≤ Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| := by
            have h1_im := ppmAng1_im_mem_Ioo hvalp hu_cb
            linarith only [h1_im.2, ppmAHi1_lt_pi hvalp, abs_nonneg (ppmHv p u).im]
          have h1 : (32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₀ * Real.exp (6 * B)) *
                (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) ≤
              (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) :=
            mul_le_mul_of_nonneg_right hMB_prod0.le h0
          have h2 : (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) <
              g * s_min := by
            rw [show (M_B * (r₀ * r₁) / 2) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) =
                g * ((Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) * M_B) from by
                  rw [hg_def]; ring]
            exact mul_lt_mul_of_pos_left hδ_s_MB hg_pos
          exact lt_of_le_of_lt h1 h2
        have hd₀hv_pos : 0 < Real.pi - (ppmAng0 p u).im - (ppmHv p u).im := by
          have hhv_le : (ppmHv p u).im ≤ 2 * (e₀ + e₁) * Real.pi := (abs_le.mp hhv_abs).2
          have hep_E : 2 * (e₀ + e₁) * Real.pi ≤ E / 48 := by
            rw [mul_assoc 2, he_eq]; linarith only [hT_E48]
          linarith only [hd₀_lo, hhv_le, hep_E, hE_pos]
        have hd₀hv_lt : Real.pi - (ppmAng0 p u).im - (ppmHv p u).im < Real.pi := by
          have hhv_ge : -(2 * (e₀ + e₁) * Real.pi) ≤ (ppmHv p u).im := (abs_le.mp hhv_abs).1
          have hep_sub : 2 * (e₀ + e₁) * Real.pi ≤ (a₀ + a₁ - Real.pi) / 48 := by
            rw [mul_assoc 2, he_eq]; linarith only [hT_sub48]
          linarith only [hd₀_up, hhv_ge, hep_sub, hsub_pos]
        exact ppm_quadCrit_120_of_ratio hvalp hu_cb hΔ.1 hg_pos hs_pos hB_ang hg_prod
          hd₀hv_pos hd₀hv_lt hδ_le hδ_s hs_sin hcrit
      · exact ppmDisc_eq_window_leftShift3_mem hvalp hpR hr₀_pos hr₁_pos hpr0 hpr1 hpr2
          hpa0 hpa1 hpov hpe0 hpe1 ha₀ ha₁ hsub_pos hov_sum hMB_ge hT_sub hT_sub48
          he₀_pos he₁_pos he_eq herr_lt_e herr_nn h4e_half hMB_prod hMB_prod0 hΔ_def
          hΔ ht hu_eq hu_cb hB_ang hg_def hg_pos hg_prod hhv_abs hδ_le_of hp1 hp2
  · intro c_edge M R₂ hc_pos hM1 hR₂0 hE_lt hc_edge hr0_lo hr0_hi hr1_lo hr1_hi hr2_hi
    rw [← hr0_def] at hr0_lo hr0_hi
    rw [← hr1_def] at hr1_lo hr1_hi
    rw [← hr2_def] at hr2_hi
    rw [← ha0_def, ← ha1_def] at hE_lt hc_edge
    have hov_ge_lo : ppmEqOvLo c_edge ≤ ov := by
      have ha_sub : 1 / 40 ≤ (a₀ + a₁ - Real.pi) / (16 * Real.pi) := by
        have h1 : 2 * Real.pi - 1 / 4 < a₀ + a₁ := by linarith only [hE_lt]
        have h2 : 11 / 4 < a₀ + a₁ - Real.pi := by linarith only [h1, Real.pi_gt_three]
        rw [le_div_iff₀ (by positivity)]
        linarith only [h2, Real.pi_lt_four]
      have hc_le : (9 / 40 : ℝ) * c_edge ≤
          (9 / 40 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / E := by
        rw [le_div_iff₀ hE_pos, hE_def]
        calc (9 / 40 : ℝ) * c_edge * (2 * Real.pi - (a₀ + a₁)) =
              (9 / 40 : ℝ) * (c_edge * (2 * Real.pi - (a₀ + a₁))) := by ring
          _ ≤ (9 / 40 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) := by gcongr
      rw [hov_def]
      refine le_min (min_le_left _ _) (le_min (le_trans (min_le_left _ _) ha_sub) ?_)
      exact le_trans (min_le_right _ _) hc_le
    have hov_lo_pos : 0 < ppmEqOvLo c_edge := lt_min (by norm_num) (by positivity)
    have hlog_le : |Real.log (ov / 10)| ≤ |Real.log (ppmEqOvLo c_edge / 10)| := by
      have hov_le1 : ov / 10 ≤ 1 := by linarith only [hov_lt]
      have hov_lo_le1 : ppmEqOvLo c_edge / 10 ≤ 1 := by
        dsimp [ppmEqOvLo]
        linarith only [min_le_left (1 / 40 : ℝ) ((9 / 40 : ℝ) * c_edge)]
      have hl1 : Real.log (ov / 10) ≤ 0 := Real.log_nonpos (by positivity) hov_le1
      have hl2 : Real.log (ppmEqOvLo c_edge / 10) ≤ 0 := Real.log_nonpos (by positivity) hov_lo_le1
      rw [abs_of_nonpos hl1, abs_of_nonpos hl2]
      linarith only [Real.log_le_log (by positivity : 0 < ppmEqOvLo c_edge / 10)
        (by linarith only [hov_ge_lo] : ppmEqOvLo c_edge / 10 ≤ ov / 10)]
    have hB_le : B ≤ ppmEqBHi c_edge := by
      rw [hB_def]; dsimp [ppmEqBHi]; linarith only [hlog_le]
    have hMB_le : M_B ≤ ppmEqMBHi M R₂ c_edge := by
      have hrmax : max r₀ r₁ ≤ M := max_le hr0_hi hr1_hi
      have hr01_div : 1 / (r₀ * r₁) ≤ M ^ 2 := by
        rw [one_div_le (mul_pos hr₀_pos hr₁_pos) (by positivity)]
        calc 1 / M ^ 2 = M⁻¹ * M⁻¹ := by rw [one_div, sq, mul_inv]
          _ ≤ r₀ * r₁ := mul_le_mul hr0_lo hr1_lo (by positivity) (by positivity)
      have hnum_le : max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B) ≤
          M ^ 2 * Real.exp (4 * ppmEqBHi c_edge) +
            R₂ * M * Real.exp (6 * ppmEqBHi c_edge) := by
        gcongr
      rw [hMB_def]; dsimp [ppmEqMBHi]
      have hdiv_eq : 100 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) +
            r₂ * max r₀ r₁ * Real.exp (6 * B)) / (r₀ * r₁) =
          100 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) +
            r₂ * max r₀ r₁ * Real.exp (6 * B)) * (1 / (r₀ * r₁)) := by ring
      rw [hdiv_eq]
      have hm1 : 100 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) +
            r₂ * max r₀ r₁ * Real.exp (6 * B)) * (1 / (r₀ * r₁)) ≤
          100 * (M ^ 2 * Real.exp (4 * ppmEqBHi c_edge) +
            R₂ * M * Real.exp (6 * ppmEqBHi c_edge)) * M ^ 2 := by
        gcongr
      linarith only [hm1]
    rw [hΔ_def, ← hr0_def, ← hr1_def, ← hr2_def]
    refine le_min ?_ ?_
    · refine le_trans (min_le_left _ _) ?_
      dsimp [ppmEqLamFactor]
      rw [show 2 * r₂ * Real.exp (2 * B) = r₂ * (2 * Real.exp (2 * B)) from by ring]
      gcongr
    · refine le_trans (min_le_right _ _) ?_
      dsimp [ppmEqDistFloor]
      have hrmin_ge : M⁻¹ ≤ min r₀ r₁ := le_min hr0_lo hr1_lo
      have hnum_le : M⁻¹ * Real.exp (-ppmEqBHi c_edge) ≤ min r₀ r₁ * Real.exp (-B) :=
        mul_le_mul hrmin_ge (Real.exp_le_exp.mpr (by linarith only [hB_le]))
          (Real.exp_pos _).le (by positivity)
      have hden_le : 2 * Real.pi * (4 * Real.pi * M_B + 2) ≤
          2 * Real.pi * (4 * Real.pi * ppmEqMBHi M R₂ c_edge + 2) := by
        gcongr
      gcongr

noncomputable def ppmEdgeRatio (M R₂ : ℝ) : ℝ :=
  1 / (200 * M ^ 3 * (M ^ 2 + R₂ * M + 1))

lemma ppmEdgeRatio_pos {M R₂ : ℝ} (hM : 0 < M) (hR₂ : 0 ≤ R₂) :
    0 < ppmEdgeRatio M R₂ := by
  dsimp [ppmEdgeRatio]; positivity

lemma mem_m5D1Domain3_of_O_ppm_strict_edge {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict)
    {M R₂ : ℝ} (hM : 1 ≤ M) (hR₂ : 0 ≤ R₂)
    (hr0_lo : M⁻¹ ≤ kw58Rad0 W) (hr0_hi : kw58Rad0 W ≤ M)
    (hr1_lo : M⁻¹ ≤ kw58Rad1 W) (hr1_hi : kw58Rad1 W ≤ M)
    (hr2_hi : ‖W 2‖ ≤ R₂) (hlam_hi : 1 - kw58Lam W ≥ M⁻¹)
    (hE_lt : 2 * Real.pi - (kw58Ang0 W + kw58Ang1 W) < 1 / 4)
    (hedge : min (Real.pi - kw58Ang0 W) (Real.pi - kw58Ang1 W) ≤
      ppmEdgeRatio M R₂ * (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W))) :
    W ∈ m5D1Domain3 := by
  have hspec := kw58R_spec hW
  have hR_pos := hspec.1
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = kw58R W := ⟨_, rfl⟩
  obtain ⟨r₀, hr0_def⟩ : ∃ r₀ : ℝ, r₀ = kw58Rad0 W := ⟨_, rfl⟩
  obtain ⟨r₁, hr1_def⟩ : ∃ r₁ : ℝ, r₁ = kw58Rad1 W := ⟨_, rfl⟩
  obtain ⟨r₂, hr2_def⟩ : ∃ r₂ : ℝ, r₂ = ‖W 2‖ := ⟨_, rfl⟩
  obtain ⟨a₀, ha0_def⟩ : ∃ a₀ : ℝ, a₀ = kw58Ang0 W := ⟨_, rfl⟩
  obtain ⟨a₁, ha1_def⟩ : ∃ a₁ : ℝ, a₁ = kw58Ang1 W := ⟨_, rfl⟩
  obtain ⟨d₀, hd0_def⟩ : ∃ d₀ : ℝ, d₀ = Real.pi - a₀ := ⟨_, rfl⟩
  obtain ⟨d₁, hd1_def⟩ : ∃ d₁ : ℝ, d₁ = Real.pi - a₁ := ⟨_, rfl⟩
  rw [← hR_def] at hR_pos
  rw [← hr0_def] at hr0_lo hr0_hi
  rw [← hr1_def] at hr1_lo hr1_hi
  rw [← hr2_def] at hr2_hi
  rw [← ha0_def, ← ha1_def] at hE_lt hedge
  have ha₀ : a₀ ∈ Set.Ioo 0 Real.pi := by rw [ha0_def]; exact kw58Ang0_mem_Ioo hW
  have ha₁ : a₁ ∈ Set.Ioo 0 Real.pi := by rw [ha1_def]; exact kw58Ang1_mem_Ioo hW
  have hr₀_pos : 0 < r₀ := by rw [hr0_def]; exact kw58Rad0_pos hW
  have hr₁_pos : 0 < r₁ := by rw [hr1_def]; exact kw58Rad1_pos hW
  have h2_ne : W 2 ≠ 0 := fun h => by
    have := hW.1.2.2.2; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hM0 : 0 ≤ M := by linarith only [hM]
  have hr₂_pos : 0 < r₂ := by rw [hr2_def]; exact norm_pos_iff.mpr h2_ne
  have hd₀_pos : 0 < d₀ := by rw [hd0_def]; exact sub_pos.mpr ha₀.2
  have hd₀_lt : d₀ < Real.pi := by rw [hd0_def]; exact sub_lt_self _ ha₀.1
  have hd₁_pos : 0 < d₁ := by rw [hd1_def]; exact sub_pos.mpr ha₁.2
  have hd₁_lt : d₁ < Real.pi := by rw [hd1_def]; exact sub_lt_self _ ha₁.1
  have hE_pos : 0 < d₀ + d₁ := add_pos hd₀_pos hd₁_pos
  have hlam := kw58Lam_mem_Ioo hW
  have hprod : r₂ * R < r₀ * r₁ := by
    have h1 : r₂ * R / (r₀ * r₁) < 1 := by
      rw [hR_def, hr0_def, hr1_def, hr2_def]; exact hlam.2
    exact (div_lt_one (mul_pos hr₀_pos hr₁_pos)).mp h1
  have hca2 : cutArg (W 2) = -(d₀ + d₁) := by
    have him := hspec.2
    rw [kw58MixedSumLog_im 0 1 2 hspec.1 W, ← hR_def] at him
    have ha0_eq : ((R : ℂ) - W 0).arg = a₀ := by rw [hR_def, ha0_def]; rfl
    have ha1_eq : ((R : ℂ) - W 1).arg = a₁ := by rw [hR_def, ha1_def]; rfl
    rw [ha0_eq, ha1_eq] at him
    change a₀ + a₁ - cutArg (W 2) = 2 * Real.pi at him
    rw [hd0_def, hd1_def]; linarith only [him]
  have hW0_eq : W 0 = (R : ℂ) + (r₀ : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := by
    have hpol := Complex.norm_mul_exp_arg_mul_I ((R : ℂ) - W 0)
    have hn : ‖(R : ℂ) - W 0‖ = r₀ := by rw [hR_def, hr0_def]; rfl
    have ha : ((R : ℂ) - W 0).arg = a₀ := by rw [hR_def, ha0_def]; rfl
    rw [hn, ha] at hpol
    have hex : Complex.exp (-((d₀ : ℂ) * Complex.I)) = -Complex.exp ((a₀ : ℂ) * Complex.I) := by
      rw [hd0_def]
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
    have hn : ‖(R : ℂ) - W 1‖ = r₁ := by rw [hR_def, hr1_def]; rfl
    have ha : ((R : ℂ) - W 1).arg = a₁ := by rw [hR_def, ha1_def]; rfl
    rw [hn, ha] at hpol
    have hex : Complex.exp (-((d₁ : ℂ) * Complex.I)) = -Complex.exp ((a₁ : ℂ) * Complex.I) := by
      rw [hd1_def]
      rw [show -(((Real.pi - a₁ : ℝ) : ℂ) * Complex.I) =
          ((a₁ : ℂ) * Complex.I) + (-((Real.pi : ℂ) * Complex.I)) from by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    rw [hex]
    calc W 1 = (R : ℂ) - ((R : ℂ) - W 1) := by ring
      _ = (R : ℂ) - (r₁ : ℂ) * Complex.exp ((a₁ : ℂ) * Complex.I) := by rw [hpol]
      _ = (R : ℂ) + (r₁ : ℂ) * (-Complex.exp ((a₁ : ℂ) * Complex.I)) := by ring
  have hW2_eq : W 2 = -(r₂ : ℂ) * Complex.exp (-(((d₀ + d₁ - 0 : ℝ) : ℂ) * Complex.I)) := by
    have hpol := Complex.norm_mul_exp_arg_mul_I (-W 2)
    have hn : ‖-W 2‖ = r₂ := by rw [hr2_def]; exact norm_neg (W 2)
    have ha : (-W 2).arg = cutArg (W 2) := rfl
    rw [hn, ha, hca2] at hpol
    calc W 2 = -(-W 2) := (neg_neg _).symm
      _ = -((r₂ : ℂ) * Complex.exp (((-(d₀ + d₁) : ℝ) : ℂ) * Complex.I)) := by rw [hpol]
      _ = -(r₂ : ℂ) * Complex.exp (-(((d₀ + d₁ - 0 : ℝ) : ℂ) * Complex.I)) := by
          push_cast; ring_nf
  have hgap : M⁻¹ ^ 3 ≤ r₀ * r₁ - r₂ * R := by
    have heq : r₀ * r₁ - r₂ * R = (1 - kw58Lam W) * (r₀ * r₁) := by
      dsimp [kw58Lam]; rw [← hR_def, ← hr0_def, ← hr1_def, ← hr2_def]
      field_simp [(mul_pos hr₀_pos hr₁_pos).ne']
    rw [heq]
    have h01 : M⁻¹ * M⁻¹ ≤ r₀ * r₁ := mul_le_mul hr0_lo hr1_lo (by positivity) (by positivity)
    have h1l_nn : 0 ≤ 1 - kw58Lam W := le_trans (inv_nonneg.mpr (by linarith only [hM])) hlam_hi
    calc M⁻¹ ^ 3 = M⁻¹ * (M⁻¹ * M⁻¹) := by ring
      _ ≤ (1 - kw58Lam W) * (r₀ * r₁) := mul_le_mul hlam_hi h01 (by positivity) h1l_nn
  have hE_14 : d₀ + d₁ < 1 / 4 := by rw [hd0_def, hd1_def]; linarith only [hE_lt]
  have hedge' : min d₀ d₁ ≤ ppmEdgeRatio M R₂ * (d₀ + d₁) := by
    rw [hd0_def, hd1_def]
    linarith only [hedge, show Real.pi - a₀ + (Real.pi - a₁) =
      2 * Real.pi - (a₀ + a₁) from by ring]
  have hc_lt_14 : ppmEdgeRatio M R₂ < 1 / 4 := by
    have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM
    have hM2 : 1 ≤ M ^ 2 + R₂ * M + 1 := by
      have hMR : 0 ≤ R₂ * M := mul_nonneg hR₂ (by linarith only [hM])
      linarith only [hMR, sq_nonneg M]
    have hden : 200 ≤ 200 * M ^ 3 * (M ^ 2 + R₂ * M + 1) := by
      calc (200 : ℝ) = 200 * 1 * 1 := by ring
        _ ≤ 200 * M ^ 3 * (M ^ 2 + R₂ * M + 1) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hM3 (by norm_num)) hM2
            (by norm_num) (by positivity)
    dsimp [ppmEdgeRatio]
    rw [div_lt_iff₀ (by linarith only [hden])]
    linarith only [hden]
  have hmax_r : max r₀ r₁ ≤ M := max_le hr0_hi hr1_hi
  rcases min_le_iff.mp hedge' with hd0_sm | hd1_sm
  · have hd0_lt14 : d₀ < 1 / 4 := by linarith only [hE_14, hd₁_pos]
    have hd1_ge : (d₀ + d₁) / 2 ≤ d₁ := by
      have h1 : d₀ ≤ (1 / 4 : ℝ) * (d₀ + d₁) := by
        nlinarith only [hd0_sm, hc_lt_14, hE_pos]
      linarith only [h1, hE_pos]
    have hd1_lt14 : d₁ < 1 / 4 := by linarith only [hE_14, hd₀_pos]
    have hsin_d1 : (d₀ + d₁) / Real.pi ≤ Real.sin d₁ := by
      have h1 := sin_ge_two_div_pi_mul_min hd₁_pos.le hd₁_lt.le
      have hmin : (d₀ + d₁) / 2 ≤ min d₁ (Real.pi - d₁) :=
        le_min hd1_ge (by linarith only [hd1_lt14, hE_14, Real.pi_gt_three])
      calc (d₀ + d₁) / Real.pi = 2 / Real.pi * ((d₀ + d₁) / 2) := by
            field_simp [Real.pi_ne_zero]
        _ ≤ 2 / Real.pi * min d₁ (Real.pi - d₁) := by gcongr
        _ ≤ Real.sin d₁ := h1
    have hsin_pos : 0 < Real.sin d₁ := lt_of_lt_of_le (div_pos hE_pos Real.pi_pos) hsin_d1
    have hsin_d0_pos : 0 < Real.sin d₀ :=
      Real.sin_pos_of_pos_of_lt_pi hd₀_pos (by linarith only [hd0_lt14, Real.pi_gt_three])
    have hcore := quadCrit_021_core (hv := 0) hR_pos.le hr₀_pos hr₁_pos hr₂_pos hprod
      hd₀_pos hd₁_pos hd₁_lt
      (by linarith only [hd₀_pos, hd₁_pos])
      (by linarith only [hE_14, Real.pi_gt_three])
      (by linarith only [hd₁_pos]) (by linarith only [hd₁_lt])
      (by rw [abs_zero, add_zero]; linarith only [hd0_lt14]) (by
        have hs_le : Real.sin d₁ + d₀ ≤ 2 * Real.sin d₁ := by
          have : d₀ ≤ Real.sin d₁ := by
            have h1 : d₀ ≤ (1 / 4 : ℝ) * (d₀ + d₁) := by nlinarith only [hc_lt_14, hd0_sm, hE_pos]
            have h2 : (d₀ + d₁) / 4 < (d₀ + d₁) / Real.pi :=
              div_lt_div_of_pos_left hE_pos Real.pi_pos (by linarith only [Real.pi_lt_four])
            linarith only [h1, h2, hsin_d1]
          linarith only [this]
        have hsd0 : Real.sin d₀ ≤ d₀ := Real.sin_le hd₀_pos.le
        have ht1 : 16 * max r₀ r₁ ^ 2 * (d₀ + |0|) * (Real.sin d₁ + (d₀ + |0|)) ≤
            32 * M ^ 2 * d₀ * Real.sin d₁ := by
          rw [abs_zero, add_zero]
          have hsq : max r₀ r₁ ^ 2 ≤ M ^ 2 := by
            have : max r₀ r₁ ≤ M := max_le hr0_hi hr1_hi
            gcongr
          calc 16 * max r₀ r₁ ^ 2 * d₀ * (Real.sin d₁ + d₀)
              ≤ 16 * M ^ 2 * d₀ * (2 * Real.sin d₁) := by gcongr
            _ = 32 * M ^ 2 * d₀ * Real.sin d₁ := by ring
        have ht2 : max 0 (r₂ * (Real.sin d₁ + (d₀ + |0|)) * r₁ * Real.sin (d₀ - 0)) ≤
            2 * R₂ * M * d₀ * Real.sin d₁ := by
          rw [abs_zero, add_zero, sub_zero]
          refine max_le (by positivity) ?_
          have hr21 : r₂ * r₁ ≤ R₂ * M := mul_le_mul hr2_hi hr1_hi hr₁_pos.le hR₂
          have hstep1 : r₂ * (Real.sin d₁ + d₀) * r₁ ≤ 2 * (R₂ * M) * Real.sin d₁ := by
            calc r₂ * (Real.sin d₁ + d₀) * r₁
                = (r₂ * r₁) * (Real.sin d₁ + d₀) := by ring
              _ ≤ (R₂ * M) * (2 * Real.sin d₁) := by
                  exact mul_le_mul hr21 hs_le (by linarith only [hsin_pos, hd₀_pos])
                    (mul_nonneg hR₂ (le_trans (by norm_num) hM))
              _ = 2 * (R₂ * M) * Real.sin d₁ := by ring
          calc r₂ * (Real.sin d₁ + d₀) * r₁ * Real.sin d₀
              ≤ (2 * (R₂ * M) * Real.sin d₁) * d₀ :=
                mul_le_mul hstep1 hsd0 hsin_d0_pos.le (by positivity)
            _ = 2 * R₂ * M * d₀ * Real.sin d₁ := by ring
        have hlhs : 16 * max r₀ r₁ ^ 2 * (d₀ + |0|) * (Real.sin d₁ + (d₀ + |0|)) +
              max 0 (r₂ * (Real.sin d₁ + (d₀ + |0|)) * r₁ * Real.sin (d₀ - 0)) ≤
            (32 * M ^ 2 + 2 * R₂ * M) * d₀ * Real.sin d₁ := by linarith only [ht1, ht2]
        have hstep : (32 * M ^ 2 + 2 * R₂ * M) * d₀ < M⁻¹ ^ 3 * Real.sin d₁ := by
          have hd₀_up : (32 * M ^ 2 + 2 * R₂ * M) * d₀ ≤
              (32 * M ^ 2 + 2 * R₂ * M) * (ppmEdgeRatio M R₂ * (d₀ + d₁)) := by
            have h32_nn : 0 ≤ 32 * M ^ 2 + 2 * R₂ * M := by positivity
            exact mul_le_mul_of_nonneg_left hd0_sm h32_nn
          have hcoef : (32 * M ^ 2 + 2 * R₂ * M) * ppmEdgeRatio M R₂ ≤ M⁻¹ ^ 3 / 4 := by
            dsimp [ppmEdgeRatio]
            have hMne : M ≠ 0 := by linarith only [hM]
            have hden_ne : M ^ 2 + R₂ * M + 1 ≠ 0 := by
              have hMR : 0 ≤ R₂ * M := mul_nonneg hR₂ (by linarith only [hM])
              have : 0 < M ^ 2 + R₂ * M + 1 := by linarith only [hMR, sq_nonneg M]
              exact this.ne'
            rw [show (32 * M ^ 2 + 2 * R₂ * M) *
                  (1 / (200 * M ^ 3 * (M ^ 2 + R₂ * M + 1))) =
                (M⁻¹ ^ 3 / 4) * ((128 * M ^ 2 + 8 * R₂ * M) /
                  (200 * (M ^ 2 + R₂ * M + 1))) from by
                field_simp [hMne, hden_ne]; ring]
            refine mul_le_of_le_one_right (by positivity) ?_
            have hMR : 0 ≤ R₂ * M := mul_nonneg hR₂ (by linarith only [hM])
            have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
            rw [div_le_one (by linarith only [hMR, hMsq])]
            linarith only [hMR, hMsq]
          have hstep2 : (M⁻¹ ^ 3 / 4) * (d₀ + d₁) < M⁻¹ ^ 3 * ((d₀ + d₁) / Real.pi) := by
            have h1 : M⁻¹ ^ 3 / 4 < M⁻¹ ^ 3 / Real.pi :=
              div_lt_div_of_pos_left (by positivity) Real.pi_pos
                (by linarith only [Real.pi_lt_four])
            have h2 := mul_lt_mul_of_pos_right h1 hE_pos
            linarith only [h2, show M⁻¹ ^ 3 * ((d₀ + d₁) / Real.pi) =
              M⁻¹ ^ 3 / Real.pi * (d₀ + d₁) from by ring]
          have hstep3 : M⁻¹ ^ 3 * ((d₀ + d₁) / Real.pi) ≤ M⁻¹ ^ 3 * Real.sin d₁ :=
            mul_le_mul_of_nonneg_left hsin_d1 (by positivity)
          have hstep1 : (32 * M ^ 2 + 2 * R₂ * M) * (ppmEdgeRatio M R₂ * (d₀ + d₁)) ≤
              (M⁻¹ ^ 3 / 4) * (d₀ + d₁) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef hE_pos.le
          linarith only [hd₀_up, hstep1, hstep2, hstep3]
        have hstep' := mul_lt_mul_of_pos_right hstep hsin_pos
        have hrhs : M⁻¹ ^ 3 * Real.sin d₁ ^ 2 ≤ (r₀ * r₁ - r₂ * R) * Real.sin d₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hgap (sq_nonneg _)
        linarith only [hlhs, hstep', hrhs])
    have hperm : permInv3 (Equiv.swap 0 1) W = ![W 0, W 2, W 1] := by
      ext k; fin_cases k <;> rfl
    refine mem_m5D1Domain3_of_invariantPermutedTube3 ?_
    refine mem_invariantPermutedTube3_of_perm_quadCrit (Equiv.swap 0 1) ?_ ?_ ?_ ?_
    · rw [hperm]; exact hW.1.2.1
    · rw [hperm]; exact hW.1.2.2.2
    · rw [hperm]; dsimp; rw [hW0_eq, hW1_eq, hW2_eq]; exact hcore.2.2.1
    · rw [hperm]; dsimp; rw [hW0_eq, hW1_eq, hW2_eq]; exact hcore.2.2.2
  · have hd1_lt14 : d₁ < 1 / 4 := by linarith only [hE_14, hd₀_pos]
    have hd0_ge : (d₀ + d₁) / 2 ≤ d₀ := by
      have h1 : d₁ ≤ (1 / 4 : ℝ) * (d₀ + d₁) := by nlinarith only [hc_lt_14, hd1_sm, hE_pos]
      linarith only [h1, hE_pos]
    have hd0_lt14 : d₀ < 1 / 4 := by linarith only [hE_14, hd₁_pos]
    have hsin_d0 : (d₀ + d₁) / Real.pi ≤ Real.sin d₀ := by
      have h1 := sin_ge_two_div_pi_mul_min hd₀_pos.le hd₀_lt.le
      have hmin : (d₀ + d₁) / 2 ≤ min d₀ (Real.pi - d₀) :=
        le_min hd0_ge (by linarith only [hd0_lt14, hE_14, Real.pi_gt_three])
      calc (d₀ + d₁) / Real.pi = 2 / Real.pi * ((d₀ + d₁) / 2) := by
            field_simp [Real.pi_ne_zero]
        _ ≤ 2 / Real.pi * min d₀ (Real.pi - d₀) := by gcongr
        _ ≤ Real.sin d₀ := h1
    have hsin_pos : 0 < Real.sin d₀ := lt_of_lt_of_le (div_pos hE_pos Real.pi_pos) hsin_d0
    have hsin_d1_pos : 0 < Real.sin d₁ :=
      Real.sin_pos_of_pos_of_lt_pi hd₁_pos (by linarith only [hd1_lt14, Real.pi_gt_three])
    have hprod' : r₂ * R < r₁ * r₀ := by linarith only [hprod]
    have hcore := quadCrit_021_core (hv := 0) hR_pos.le hr₁_pos hr₀_pos hr₂_pos hprod'
      hd₁_pos hd₀_pos hd₀_lt
      (by linarith only [hd₀_pos, hd₁_pos])
      (by linarith only [hE_14, Real.pi_gt_three])
      (by linarith only [hd₀_pos]) (by linarith only [hd₀_lt])
      (by rw [abs_zero, add_zero]; linarith only [hd1_lt14]) (by
        have hs_le : Real.sin d₀ + d₁ ≤ 2 * Real.sin d₀ := by
          have : d₁ ≤ Real.sin d₀ := by
            have h1 : d₁ ≤ (1 / 4 : ℝ) * (d₀ + d₁) := by nlinarith only [hc_lt_14, hd1_sm, hE_pos]
            have h2 : (d₀ + d₁) / 4 < (d₀ + d₁) / Real.pi :=
              div_lt_div_of_pos_left hE_pos Real.pi_pos (by linarith only [Real.pi_lt_four])
            linarith only [h1, h2, hsin_d0]
          linarith only [this]
        have hsd1 : Real.sin d₁ ≤ d₁ := Real.sin_le hd₁_pos.le
        have ht1 : 16 * max r₁ r₀ ^ 2 * (d₁ + |0|) * (Real.sin d₀ + (d₁ + |0|)) ≤
            32 * M ^ 2 * d₁ * Real.sin d₀ := by
          rw [abs_zero, add_zero]
          have hsq : max r₁ r₀ ^ 2 ≤ M ^ 2 := by
            have : max r₁ r₀ ≤ M := max_le hr1_hi hr0_hi
            gcongr
          calc 16 * max r₁ r₀ ^ 2 * d₁ * (Real.sin d₀ + d₁)
              ≤ 16 * M ^ 2 * d₁ * (2 * Real.sin d₀) := by gcongr
            _ = 32 * M ^ 2 * d₁ * Real.sin d₀ := by ring
        have ht2 : max 0 (r₂ * (Real.sin d₀ + (d₁ + |0|)) * r₀ * Real.sin (d₁ - 0)) ≤
            2 * R₂ * M * d₁ * Real.sin d₀ := by
          rw [abs_zero, add_zero, sub_zero]
          refine max_le (by positivity) ?_
          have hr20 : r₂ * r₀ ≤ R₂ * M := mul_le_mul hr2_hi hr0_hi hr₀_pos.le hR₂
          have hstep1 : r₂ * (Real.sin d₀ + d₁) * r₀ ≤ 2 * (R₂ * M) * Real.sin d₀ := by
            calc r₂ * (Real.sin d₀ + d₁) * r₀
                = (r₂ * r₀) * (Real.sin d₀ + d₁) := by ring
              _ ≤ (R₂ * M) * (2 * Real.sin d₀) := by
                  exact mul_le_mul hr20 hs_le (by linarith only [hsin_pos, hd₁_pos])
                    (mul_nonneg hR₂ (le_trans (by norm_num) hM))
              _ = 2 * (R₂ * M) * Real.sin d₀ := by ring
          calc r₂ * (Real.sin d₀ + d₁) * r₀ * Real.sin d₁
              ≤ (2 * (R₂ * M) * Real.sin d₀) * d₁ :=
                mul_le_mul hstep1 hsd1 hsin_d1_pos.le (by positivity)
            _ = 2 * R₂ * M * d₁ * Real.sin d₀ := by ring
        have hlhs : 16 * max r₁ r₀ ^ 2 * (d₁ + |0|) * (Real.sin d₀ + (d₁ + |0|)) +
              max 0 (r₂ * (Real.sin d₀ + (d₁ + |0|)) * r₀ * Real.sin (d₁ - 0)) ≤
            (32 * M ^ 2 + 2 * R₂ * M) * d₁ * Real.sin d₀ := by linarith only [ht1, ht2]
        have hstep : (32 * M ^ 2 + 2 * R₂ * M) * d₁ < M⁻¹ ^ 3 * Real.sin d₀ := by
          have hd₁_up : (32 * M ^ 2 + 2 * R₂ * M) * d₁ ≤
              (32 * M ^ 2 + 2 * R₂ * M) * (ppmEdgeRatio M R₂ * (d₀ + d₁)) := by
            have h32_nn : 0 ≤ 32 * M ^ 2 + 2 * R₂ * M := by positivity
            exact mul_le_mul_of_nonneg_left hd1_sm h32_nn
          have hcoef : (32 * M ^ 2 + 2 * R₂ * M) * ppmEdgeRatio M R₂ ≤ M⁻¹ ^ 3 / 4 := by
            dsimp [ppmEdgeRatio]
            have hMne : M ≠ 0 := by linarith only [hM]
            have hden_ne : M ^ 2 + R₂ * M + 1 ≠ 0 := by
              have hMR : 0 ≤ R₂ * M := mul_nonneg hR₂ (by linarith only [hM])
              have : 0 < M ^ 2 + R₂ * M + 1 := by linarith only [hMR, sq_nonneg M]
              exact this.ne'
            rw [show (32 * M ^ 2 + 2 * R₂ * M) *
                  (1 / (200 * M ^ 3 * (M ^ 2 + R₂ * M + 1))) =
                (M⁻¹ ^ 3 / 4) * ((128 * M ^ 2 + 8 * R₂ * M) /
                  (200 * (M ^ 2 + R₂ * M + 1))) from by
                field_simp [hMne, hden_ne]; ring]
            refine mul_le_of_le_one_right (by positivity) ?_
            have hMR : 0 ≤ R₂ * M := mul_nonneg hR₂ (by linarith only [hM])
            have hMsq : 0 ≤ M ^ 2 := sq_nonneg M
            rw [div_le_one (by linarith only [hMR, hMsq])]
            linarith only [hMR, hMsq]
          have hstep2 : (M⁻¹ ^ 3 / 4) * (d₀ + d₁) < M⁻¹ ^ 3 * ((d₀ + d₁) / Real.pi) := by
            have h1 : M⁻¹ ^ 3 / 4 < M⁻¹ ^ 3 / Real.pi :=
              div_lt_div_of_pos_left (by positivity) Real.pi_pos
                (by linarith only [Real.pi_lt_four])
            have h2 := mul_lt_mul_of_pos_right h1 hE_pos
            linarith only [h2, show M⁻¹ ^ 3 * ((d₀ + d₁) / Real.pi) =
              M⁻¹ ^ 3 / Real.pi * (d₀ + d₁) from by ring]
          have hstep3 : M⁻¹ ^ 3 * ((d₀ + d₁) / Real.pi) ≤ M⁻¹ ^ 3 * Real.sin d₀ :=
            mul_le_mul_of_nonneg_left hsin_d0 (by positivity)
          have hstep1 : (32 * M ^ 2 + 2 * R₂ * M) * (ppmEdgeRatio M R₂ * (d₀ + d₁)) ≤
              (M⁻¹ ^ 3 / 4) * (d₀ + d₁) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef hE_pos.le
          linarith only [hd₁_up, hstep1, hstep2, hstep3]
        have hstep' := mul_lt_mul_of_pos_right hstep hsin_pos
        have hrhs : M⁻¹ ^ 3 * Real.sin d₀ ^ 2 ≤ (r₁ * r₀ - r₂ * R) * Real.sin d₀ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hgap]) (sq_nonneg _)
        linarith only [hlhs, hstep', hrhs])
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hperm : permInv3 τ W = ![W 1, W 2, W 0] := by
      ext k; fin_cases k <;> simp [permInv3, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    refine mem_m5D1Domain3_of_invariantPermutedTube3 ?_
    refine mem_invariantPermutedTube3_of_perm_quadCrit τ ?_ ?_ ?_ ?_
    · rw [hperm]; exact hW.1.2.2.1
    · rw [hperm]; exact hW.1.2.2.2
    · rw [hperm]; dsimp
      rw [hW1_eq, hW0_eq, hW2_eq, show (d₀ + d₁ - 0 : ℝ) = d₁ + d₀ - 0 from by ring]
      exact hcore.2.2.1
    · rw [hperm]; dsimp
      rw [hW1_eq, hW0_eq, hW2_eq, show (d₀ + d₁ - 0 : ℝ) = d₁ + d₀ - 0 from by ring]
      exact hcore.2.2.2

private lemma mem_O_ppm_KW58_of_m5D1Domain3 {W : Fin 3 → ℂ} (hW : W ∈ m5D1Domain3)
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : 0 < (W 2).im) : W ∈ O_ppm_KW58 :=
  ⟨(kw58ExplicitSet3_eq_kw58Domain3 ▸ m5D1Domain3_subset_kw58Domain3 hW), h0, h1, h2⟩

private lemma leftShift3_neg_mem_O_ppm_KW58_of_eq {W₀ : Fin 3 → ℂ} (hW : W₀ ∈ O_ppm_eq)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ_lt : Δ < ‖W₀ 0‖ * ‖W₀ 1‖ / ‖W₀ 2‖) :
    leftShift3 (-Δ) W₀ ∈ O_ppm_KW58 := by
  rcases eq_or_lt_of_le hΔ0 with rfl | hΔ_pos
  · simpa [leftShift3_zero] using hW.1
  · have him0 : (leftShift3 (-Δ) W₀ 0).im < 0 := by simpa [leftShift3] using hW.1.2.1
    have him1 : (leftShift3 (-Δ) W₀ 1).im < 0 := by simpa [leftShift3] using hW.1.2.2.1
    have him2 : 0 < (leftShift3 (-Δ) W₀ 2).im := by simpa [leftShift3] using hW.1.2.2.2
    have hcut : leftShift3 (-Δ) W₀ ∈ invariantCutDomain3 := fun k ⟨him, _⟩ => by
      fin_cases k <;> simp [leftShift3] at him <;> linarith [hW.1.2.1, hW.1.2.2.1, hW.1.2.2.2]
    refine ⟨mem_kw58ExplicitSet3_of_O_ppm hcut him0 him1 him2 (fun R hR him => ?_),
      him0, him1, him2⟩
    have h0_eq : (R : ℂ) - leftShift3 (-Δ) W₀ 0 = ((R - Δ : ℝ) : ℂ) - W₀ 0 := by
      dsimp [leftShift3]; push_cast; ring
    have h1_eq : (R : ℂ) - leftShift3 (-Δ) W₀ 1 = ((R - Δ : ℝ) : ℂ) - W₀ 1 := by
      dsimp [leftShift3]; push_cast; ring
    have h2_eq : leftShift3 (-Δ) W₀ 2 = W₀ 2 := rfl
    have him' : (((R - Δ : ℝ) : ℂ) - W₀ 0).arg + (((R - Δ : ℝ) : ℂ) - W₀ 1).arg -
        cutArg (W₀ 2) = 2 * Real.pi := by
      rw [kw58MixedSumLog_im 0 1 2 hR (leftShift3 (-Δ) W₀), h0_eq, h1_eq, h2_eq] at him
      exact him
    rcases lt_trichotomy R Δ with hlt | rfl | hgt
    · have ha0 := kw58_arg_sub_strictAnti hW.1.2.1 (R₁ := R - Δ) (R₂ := 0) (sub_neg.mpr hlt)
      have ha1 := kw58_arg_sub_strictAnti hW.1.2.2.1 (R₁ := R - Δ) (R₂ := 0) (sub_neg.mpr hlt)
      have hc0 : ((0 : ℝ) : ℂ) - W₀ 0 = -W₀ 0 := by simp
      have hc1 : ((0 : ℝ) : ℂ) - W₀ 1 = -W₀ 1 := by simp
      rw [hc0] at ha0
      rw [hc1] at ha1
      have h0a : cutArg (W₀ 0) < (((R - Δ : ℝ) : ℂ) - W₀ 0).arg := ha0
      have h1a : cutArg (W₀ 1) < (((R - Δ : ℝ) : ℂ) - W₀ 1).arg := ha1
      linarith [hW.2, him', h0a, h1a]
    · have h0' : (R : ℂ) - leftShift3 (-R) W₀ 0 = -W₀ 0 := by
        dsimp [leftShift3]; push_cast; ring
      have h1' : (R : ℂ) - leftShift3 (-R) W₀ 1 = -W₀ 1 := by
        dsimp [leftShift3]; push_cast; ring
      rw [kw58MixedSumLog_re 0 1 2 hR (leftShift3 (-R) W₀), h0', h1', h2_eq, norm_neg, norm_neg]
      have h0_pos : 0 < ‖W₀ 0‖ := norm_pos_iff.mpr fun h => by
        have := hW.1.2.1; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
      have h1_pos : 0 < ‖W₀ 1‖ := norm_pos_iff.mpr fun h => by
        have := hW.1.2.2.1; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
      have h2_pos : 0 < ‖W₀ 2‖ := norm_pos_iff.mpr fun h => by
        have := hW.1.2.2.2; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
      have hprod : ‖W₀ 2‖ * R < ‖W₀ 0‖ * ‖W₀ 1‖ := by
        rw [mul_comm]; exact (lt_div_iff₀ h2_pos).mp hΔ_lt
      have hlog : Real.log (‖W₀ 2‖ * R) < Real.log (‖W₀ 0‖ * ‖W₀ 1‖) :=
        Real.log_lt_log (mul_pos h2_pos hR) hprod
      rw [Real.log_mul h2_pos.ne' hR.ne', Real.log_mul h0_pos.ne' h1_pos.ne'] at hlog
      linarith
    · have ha0 := kw58_arg_sub_strictAnti hW.1.2.1 (R₁ := 0) (R₂ := R - Δ) (sub_pos.mpr hgt)
      have ha1 := kw58_arg_sub_strictAnti hW.1.2.2.1 (R₁ := 0) (R₂ := R - Δ) (sub_pos.mpr hgt)
      have hc0 : ((0 : ℝ) : ℂ) - W₀ 0 = -W₀ 0 := by simp
      have hc1 : ((0 : ℝ) : ℂ) - W₀ 1 = -W₀ 1 := by simp
      rw [hc0] at ha0
      rw [hc1] at ha1
      have h0a : (((R - Δ : ℝ) : ℂ) - W₀ 0).arg < cutArg (W₀ 0) := ha0
      have h1a : (((R - Δ : ℝ) : ℂ) - W₀ 1).arg < cutArg (W₀ 1) := ha1
      linarith [hW.2, him', h0a, h1a]

private lemma dist_leftShift3_eq (c : ℝ) (z w : Fin 3 → ℂ) :
    dist (leftShift3 c z) (leftShift3 c w) = dist z w := by
  have hsub : leftShift3 c z - leftShift3 c w = z - w := by
    ext k
    dsimp [leftShift3]
    split_ifs with hk
    · rw [hk]
    · ring
  rw [dist_eq_norm, dist_eq_norm, hsub]

private lemma exists_ball_subset_of_isCompact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (hKne : K.Nonempty)
    {U : Set (Fin 3 → ℂ)} (hU : IsOpen U) {f : α → Fin 3 → ℂ}
    (hf : ContinuousOn f K) (hfU : ∀ k ∈ K, f k ∈ U) :
    ∃ r > 0, ∀ k ∈ K, Metric.ball (f k) r ⊆ U := by
  classical
  have h_pt : ∀ k : K, ∃ (ε : ℝ) (V : Set α),
      0 < ε ∧ Metric.ball (f k.1) ε ⊆ U ∧ IsOpen V ∧ k.1 ∈ V ∧
      V ∩ K ⊆ f ⁻¹' Metric.ball (f k.1) (ε / 2) := by
    intro k
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU (f k.1) (hfU k.1 k.2)
    obtain ⟨V, hV_open, hkV, hVf⟩ :=
      continuousOn_iff.mp hf k.1 k.2 (Metric.ball (f k.1) (ε / 2)) Metric.isOpen_ball
        (Metric.mem_ball_self (half_pos hε_pos))
    exact ⟨ε, V, hε_pos, hε_sub, hV_open, hkV, hVf⟩
  choose ε V hε_pos hε_sub hV_open hkV hVf using h_pt
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV_open fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hkV ⟨x, hx⟩⟩
  have ht_ne : t.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty] at ht
    obtain ⟨x₀, hx₀⟩ := hKne
    have hmem := ht hx₀
    simp at hmem
  refine ⟨t.inf' ht_ne (fun k => ε k / 2),
    (Finset.lt_inf'_iff ht_ne).mpr fun k _ => half_pos (hε_pos k), ?_⟩
  intro x hx y hy
  obtain ⟨k, hk_t, hkV_x⟩ := Set.mem_iUnion₂.mp (ht hx)
  have hfx_dist : dist (f x) (f k.1) < ε k / 2 := hVf k ⟨hkV_x, hx⟩
  have hy_x : dist y (f x) < t.inf' ht_ne (fun k => ε k / 2) := hy
  have hr_le : t.inf' ht_ne (fun k => ε k / 2) ≤ ε k / 2 := Finset.inf'_le _ hk_t
  have hy_k : dist y (f k.1) < ε k := by
    calc dist y (f k.1) ≤ dist y (f x) + dist (f x) (f k.1) := dist_triangle _ _ _
      _ < ε k / 2 + ε k / 2 := add_lt_add (lt_of_lt_of_le hy_x hr_le) hfx_dist
      _ = ε k := add_halves _
  exact hε_sub k hy_k

noncomputable def ppmDiscOff (p : PPMDiscParams) (ε : ℝ) (u : ℂ) : Fin 3 → ℂ :=
  ![ppmDisc p u 0, ppmDisc p u 1, ppmDisc p u 2 * Complex.exp (-((ε : ℂ) * Complex.I))]

private lemma ppmDiscOff_zero (p : PPMDiscParams) (ε : ℝ) (u : ℂ) :
    ppmDiscOff p ε u 0 = ppmDisc p u 0 :=
  Matrix.cons_val_zero _ _

private lemma ppmDiscOff_one (p : PPMDiscParams) (ε : ℝ) (u : ℂ) :
    ppmDiscOff p ε u 1 = ppmDisc p u 1 :=
  (Matrix.cons_val_one _ _).trans (Matrix.cons_val_zero _ _)

private lemma ppmDiscOff_two (p : PPMDiscParams) (ε : ℝ) (u : ℂ) :
    ppmDiscOff p ε u 2 = ppmDisc p u 2 * Complex.exp (-((ε : ℂ) * Complex.I)) :=
  Matrix.cons_val_two _ _

lemma ppmDiscOff_zero_eps (p : PPMDiscParams) (u : ℂ) :
    ppmDiscOff p 0 u = ppmDisc p u := by
  ext k
  fin_cases k <;> simp [ppmDiscOff]

private lemma contDiffOn_ppmDiscOff {p : PPMDiscParams} (hp : PPMValid p) (ε : ℝ) :
    ContDiffOn ℂ 1 (ppmDiscOff p ε) (Metric.ball (0 : ℂ) p.ρ⁻¹) := by
  rw [contDiffOn_pi]
  intro k
  have hpi := contDiffOn_pi.mp (contDiffOn_ppmDisc hp)
  match k with
  | 0 => exact (hpi 0).congr fun u _ => ppmDiscOff_zero p ε u
  | 1 => exact (hpi 1).congr fun u _ => ppmDiscOff_one p ε u
  | 2 => exact ((hpi 2).mul contDiffOn_const).congr fun u _ => ppmDiscOff_two p ε u

structure ShiftPatchSpec (D : Set (Fin 3 → ℂ)) where
  W₀ : Fin 3 → ℂ
  p : PPMDiscParams
  ε : ℝ
  lo : ℝ
  S_big : ℝ
  r : ℝ
  hvalp : PPMValid p
  hp0 : ppmDiscOff p ε 0 = W₀
  hlo : lo ≤ 0
  hS_pos : 0 < S_big
  hr_pos : 0 < r
  h_ball_kw : ∀ s ∈ Set.Icc lo S_big, Metric.ball (leftShift3 s W₀) r ⊆ O_ppm_KW58
  h_sphere_d : ∀ s ∈ Set.Icc lo S_big, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
    Metric.ball (leftShift3 s (ppmDiscOff p ε u)) r ⊆ D
  h_closed_d : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
    Metric.ball (leftShift3 S_big (ppmDiscOff p ε u)) r ⊆ D

def ShiftPatchSpec.W {D : Set (Fin 3 → ℂ)} (s : ShiftPatchSpec D) : Set (Fin 3 → ℂ) :=
  ⋃ t ∈ Set.Icc s.lo s.S_big, Metric.ball (leftShift3 t s.W₀) s.r

lemma ShiftPatchSpec.W_subset_O_ppm_KW58 {D : Set (Fin 3 → ℂ)} (s : ShiftPatchSpec D) :
    s.W ⊆ O_ppm_KW58 := by
  intro W hW
  rcases Set.mem_iUnion₂.mp hW with ⟨t, ht, hball⟩
  exact s.h_ball_kw t ht hball

lemma ShiftPatchSpec.self_mem_W {D : Set (Fin 3 → ℂ)} (s : ShiftPatchSpec D) :
    s.W₀ ∈ s.W :=
  Set.mem_biUnion ⟨s.hlo, s.hS_pos.le⟩
    (by rw [leftShift3_zero]; exact Metric.mem_ball_self s.hr_pos)

private lemma ShiftPatchSpec.neg_shift_mem_W {D : Set (Fin 3 → ℂ)} (s : ShiftPatchSpec D)
    {t : ℝ} (ht : t ∈ Set.Icc s.lo s.S_big) : leftShift3 t s.W₀ ∈ s.W :=
  Set.mem_biUnion ht (Metric.mem_ball_self s.hr_pos)

private noncomputable def ShiftPatchSpec.toHartogs {D : Set (Fin 3 → ℂ)} (s : ShiftPatchSpec D)
    (hD_shift : ∀ W ∈ D ∩ O_ppm_KW58, ∀ t : ℝ, 0 ≤ t → leftShift3 t W ∈ D) :
    HartogsPatchDataC 3 D :=
  let I : Set ℝ := Set.Icc s.lo s.S_big
  let B₀ : Set (Fin 3 → ℂ) := Metric.ball (leftShift3 s.S_big s.W₀) s.r
  let γ : (Fin 3 → ℂ) → ℂ → Fin 3 → ℂ := fun z u k => z k - s.W₀ k + ppmDiscOff s.p s.ε u k
  have hI_ne : I.Nonempty := ⟨0, ⟨s.hlo, s.hS_pos.le⟩⟩
  have hS_mem : s.S_big ∈ I := ⟨le_trans s.hlo s.hS_pos.le, le_rfl⟩
  have hB₀_sub_W : B₀ ⊆ s.W := fun z hz => Set.mem_biUnion hS_mem hz
  have hB₀_sub_D : B₀ ⊆ D := fun z hz => by
    have hsub := s.h_closed_d 0 (Metric.mem_closedBall_self zero_le_one)
    rw [s.hp0] at hsub
    exact hsub hz
  have hW_path : IsPathConnected s.W := by
    refine ⟨s.W₀, s.self_mem_W, fun y hy => ?_⟩
    rcases Set.mem_iUnion₂.mp hy with ⟨sy, hsy, hy_ball⟩
    have h1 : JoinedIn s.W s.W₀ (leftShift3 sy s.W₀) := by
      have hI_path : IsPathConnected ((fun t => leftShift3 t s.W₀) '' I) :=
        ((convex_Icc s.lo s.S_big).isPathConnected hI_ne).image'
          (continuous_leftShift3_eval s.W₀).continuousOn
      refine (hI_path.joinedIn s.W₀ ⟨0, ⟨s.hlo, s.hS_pos.le⟩, leftShift3_zero s.W₀⟩
        (leftShift3 sy s.W₀) ⟨sy, hsy, rfl⟩).mono ?_
      rintro _ ⟨t, ht, rfl⟩
      exact Set.mem_biUnion ht (Metric.mem_ball_self s.hr_pos)
    have h2 : JoinedIn s.W (leftShift3 sy s.W₀) y :=
      (((convex_ball (leftShift3 sy s.W₀) s.r).isPathConnected
        (Metric.nonempty_ball.mpr s.hr_pos)).joinedIn
        (leftShift3 sy s.W₀) (Metric.mem_ball_self s.hr_pos) y hy_ball).mono
        (fun z hz => Set.mem_biUnion hsy hz)
    exact h1.trans h2
  have h_inter_pre : IsPreconnected (s.W ∩ D) := by
    have hbase : leftShift3 s.S_big s.W₀ ∈ s.W ∩ D :=
      ⟨hB₀_sub_W (Metric.mem_ball_self s.hr_pos), hB₀_sub_D (Metric.mem_ball_self s.hr_pos)⟩
    have hpath : IsPathConnected (s.W ∩ D) := by
      refine ⟨leftShift3 s.S_big s.W₀, hbase, fun y hy => ?_⟩
      rcases Set.mem_iUnion₂.mp hy.1 with ⟨sy, hsy, hy_ball⟩
      have hy_kw : y ∈ O_ppm_KW58 := s.h_ball_kw sy hsy hy_ball
      let len := s.S_big - sy
      have hlen_nn : 0 ≤ len := sub_nonneg.mpr hsy.2
      have h_to_B₀ : JoinedIn (s.W ∩ D) y (leftShift3 len y) := by
        refine ⟨⟨⟨fun t => leftShift3 (t.1 * len) y,
          (continuous_leftShift3_eval y).comp (continuous_subtype_val.mul continuous_const)⟩,
          by simp [leftShift3_zero], by simp⟩, fun t => ?_⟩
        have ht_nn : 0 ≤ t.1 * len := mul_nonneg t.2.1 hlen_nn
        have hst_I : sy + t.1 * len ∈ I := ⟨by linarith [hsy.1, ht_nn], by
          have ht1 : t.1 * len ≤ len := mul_le_of_le_one_left hlen_nn t.2.2
          linarith only [ht1]⟩
        refine ⟨Set.mem_biUnion hst_I ?_, hD_shift y ⟨hy.2, hy_kw⟩ (t.1 * len) ht_nn⟩
        dsimp
        rw [Metric.mem_ball, add_comm sy (t.1 * len),
          ← leftShift3_add (t.1 * len) sy s.W₀, dist_leftShift3_eq]
        exact hy_ball
      have h_end_B₀ : leftShift3 len y ∈ B₀ := by
        rw [Metric.mem_ball]
        have hS_eq : s.S_big = len + sy := by dsimp [len]; ring
        rw [hS_eq, ← leftShift3_add len sy s.W₀, dist_leftShift3_eq]
        exact hy_ball
      have hB₀_join : JoinedIn (s.W ∩ D) (leftShift3 len y) (leftShift3 s.S_big s.W₀) :=
        (((convex_ball (leftShift3 s.S_big s.W₀) s.r).isPathConnected
          (Metric.nonempty_ball.mpr s.hr_pos)).joinedIn
          (leftShift3 len y) h_end_B₀ (leftShift3 s.S_big s.W₀)
          (Metric.mem_ball_self s.hr_pos)).mono (Set.subset_inter hB₀_sub_W hB₀_sub_D)
      exact (h_to_B₀.trans hB₀_join).symm
    exact hpath.isConnected.isPreconnected
  have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) s.p.ρ⁻¹ := fun u hu => by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_zero_right]
    have hρ0 : 0 < s.p.ρ := by linarith [s.hvalp.hρ_lo]
    exact lt_of_le_of_lt hu ((one_lt_inv₀ hρ0).mpr s.hvalp.hρ_hi)
  have hγ_diff : ContDiffOn ℂ 1 (Function.uncurry γ)
      (Set.univ ×ˢ Metric.ball (0 : ℂ) s.p.ρ⁻¹) := by
    rw [contDiffOn_pi]
    intro k
    have hc1 : ContDiffOn ℂ 1 (fun q : (Fin 3 → ℂ) × ℂ => q.1 k)
        (Set.univ ×ˢ Metric.ball (0 : ℂ) s.p.ρ⁻¹) :=
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) k).contDiff.comp
        contDiff_fst).of_le le_top).contDiffOn
    have hc2 : ContDiffOn ℂ 1 (fun q : (Fin 3 → ℂ) × ℂ => ppmDiscOff s.p s.ε q.2 k)
        (Set.univ ×ˢ Metric.ball (0 : ℂ) s.p.ρ⁻¹) :=
      ((contDiffOn_pi.mp (contDiffOn_ppmDiscOff s.hvalp s.ε)) k).comp contDiffOn_snd
        fun _ hq => hq.2
    exact (hc1.sub contDiffOn_const).add hc2
  { W := s.W
    W' := s.W
    B₀ := B₀
    U_z := Set.univ
    U_u := Metric.ball (0 : ℂ) s.p.ρ⁻¹
    γ := γ
    hW_open := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    hW_conn := hW_path.isConnected
    h_inter_pre := h_inter_pre
    hB₀_open := Metric.isOpen_ball
    hB₀_ne := Metric.nonempty_ball.mpr s.hr_pos
    hB₀_sub := Set.subset_inter hB₀_sub_W hB₀_sub_D
    hUz_open := isOpen_univ
    hUu_open := Metric.isOpen_ball
    hW_sub := Set.subset_univ _
    hcb_sub := hcb_sub
    hγ := hγ_diff
    hγ0 := fun z _ => by ext k; dsimp [γ]; rw [s.hp0]; ring
    h_sphere := fun z hz u hu => by
      rcases Set.mem_iUnion₂.mp hz with ⟨t, ht, hz_ball⟩
      refine s.h_sphere_d t ht u hu ?_
      have hdiff : γ z u - leftShift3 t (ppmDiscOff s.p s.ε u) = z - leftShift3 t s.W₀ := by
        ext k; dsimp [γ, leftShift3]; split_ifs with hk
        · rw [hk]; ring
        · ring
      simpa [Metric.mem_ball, dist_eq_norm, hdiff] using hz_ball
    h_closed := fun z hz u hu => by
      refine s.h_closed_d u hu ?_
      change z ∈ Metric.ball (leftShift3 s.S_big s.W₀) s.r at hz
      have hdiff : γ z u - leftShift3 s.S_big (ppmDiscOff s.p s.ε u) =
          z - leftShift3 s.S_big s.W₀ := by
        ext k; dsimp [γ, leftShift3]; split_ifs with hk
        · rw [hk]; ring
        · ring
      simpa [Metric.mem_ball, dist_eq_norm, hdiff] using hz
    hW'_open := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    hW'_sub := Set.Subset.rfl }

lemma isOpen_shiftPatches {ι : Type*} {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (S : ι → ShiftPatchSpec D) :
    IsOpen (D ∪ ⋃ i : ι, (S i).W) :=
  hD_open.union (isOpen_iUnion fun _ => isOpen_biUnion fun _ _ => Metric.isOpen_ball)

lemma isConnected_shiftPatches {ι : Type*}
    {D : Set (Fin 3 → ℂ)} (hD_conn : IsConnected D)
    (hD_shift : ∀ W ∈ D ∩ O_ppm_KW58, ∀ t : ℝ, 0 ≤ t → leftShift3 t W ∈ D)
    (S : ι → ShiftPatchSpec D) :
    IsConnected (D ∪ ⋃ i : ι, (S i).W) := by
  let P : ι → HartogsPatchDataC 3 D := fun i => (S i).toHartogs hD_shift
  have hW'_eq : (⋃ i : ι, (P i).W') = ⋃ i : ι, (S i).W := rfl
  rw [← hW'_eq]
  obtain ⟨w₀, hw₀⟩ := hD_conn.nonempty
  refine ⟨⟨w₀, Or.inl hw₀⟩, ?_⟩
  have h_eq : D ∪ ⋃ i : ι, (P i).W' =
      ⋃ o : Option ι, Option.elim o D (fun i => D ∪ (P i).W') := by
    ext W
    simp only [Set.mem_union, Set.mem_iUnion, Option.exists, Option.elim_none, Option.elim_some]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, Or.inr h⟩
    · rintro (h | ⟨i, h | h⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr ⟨i, h⟩
  rw [h_eq]
  refine isPreconnected_iUnion (s := fun o : Option ι => Option.elim o D (fun i => D ∪ (P i).W'))
    ⟨w₀, Set.mem_iInter.mpr fun o => by
      cases o with
      | none => exact hw₀
      | some i => exact Or.inl hw₀⟩ ?_
  intro o
  cases o with
  | none => exact hD_conn.isPreconnected
  | some i =>
    obtain ⟨b, hb⟩ := (P i).hB₀_ne
    exact hD_conn.isPreconnected.union' ⟨b, by
      have hsub := (P i).hB₀_sub hb
      exact ⟨hsub.2, (P i).hW'_sub hsub.1⟩⟩ (P i).hW_conn.isPreconnected

theorem isHolomorphicExtensionDomainC_shiftPatches {ι : Type*}
    {D : Set (Fin 3 → ℂ)} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hD_shift : ∀ W ∈ D ∩ O_ppm_KW58, ∀ t : ℝ, 0 ≤ t → leftShift3 t W ∈ D)
    (S : ι → ShiftPatchSpec D) :
    IsHolomorphicExtensionDomainC D (D ∪ ⋃ i : ι, (S i).W) := by
  let P : ι → HartogsPatchDataC 3 D := fun i => (S i).toHartogs hD_shift
  have hΩ_conn : IsConnected (D ∪ ⋃ i : ι, (P i).W') :=
    isConnected_shiftPatches hD_conn hD_shift S
  refine isHolomorphicExtensionDomainC_simultaneous_patches hD_open P hΩ_conn ?_
  intro i j x hx
  rcases Set.mem_iUnion₂.mp hx.1 with ⟨si, hsi, hx_i⟩
  rcases Set.mem_iUnion₂.mp hx.2 with ⟨sj, hsj, hx_j⟩
  let len := min ((S i).S_big - si) ((S j).S_big - sj)
  have hlen_nn : 0 ≤ len := le_min (sub_nonneg.mpr hsi.2) (sub_nonneg.mpr hsj.2)
  refine ⟨⟨fun t => leftShift3 (t.1 * len) x,
    (continuous_leftShift3_eval x).comp (continuous_subtype_val.mul continuous_const)⟩,
    fun t => ⟨?_, ?_⟩, by simp [leftShift3_zero], ?_⟩
  · have ht_nn : 0 ≤ t.1 * len := mul_nonneg t.2.1 hlen_nn
    have ht_le : t.1 * len ≤ (S i).S_big - si :=
      le_trans (mul_le_of_le_one_left hlen_nn t.2.2) (min_le_left _ _)
    have hmem_i : si + t.1 * len ∈ Set.Icc (S i).lo (S i).S_big :=
      ⟨by linarith only [hsi.1, ht_nn], by linarith only [ht_le]⟩
    refine Set.mem_biUnion hmem_i ?_
    dsimp
    rw [Metric.mem_ball, add_comm si (t.1 * len),
      ← leftShift3_add (t.1 * len) si (S i).W₀, dist_leftShift3_eq]
    exact hx_i
  · have ht_nn : 0 ≤ t.1 * len := mul_nonneg t.2.1 hlen_nn
    have ht_le : t.1 * len ≤ (S j).S_big - sj :=
      le_trans (mul_le_of_le_one_left hlen_nn t.2.2) (min_le_right _ _)
    have hmem_j : sj + t.1 * len ∈ Set.Icc (S j).lo (S j).S_big :=
      ⟨by linarith only [hsj.1, ht_nn], by linarith only [ht_le]⟩
    refine Set.mem_biUnion hmem_j ?_
    dsimp
    rw [Metric.mem_ball, add_comm sj (t.1 * len),
      ← leftShift3_add (t.1 * len) sj (S j).W₀, dist_leftShift3_eq]
    exact hx_j
  · change leftShift3 ((1 : ℝ) * len) x ∈ D
    rw [one_mul]
    rcases le_total ((S i).S_big - si) ((S j).S_big - sj) with hle | hle
    · have hlen_eq : len = (S i).S_big - si := min_eq_left hle
      have hx' : leftShift3 len x ∈ (P i).B₀ := by
        change leftShift3 len x ∈ Metric.ball (leftShift3 (S i).S_big (S i).W₀) (S i).r
        rw [Metric.mem_ball]
        have hS_eq : (S i).S_big = len + si := by rw [hlen_eq]; ring
        rw [hS_eq, ← leftShift3_add len si (S i).W₀, dist_leftShift3_eq]
        exact hx_i
      exact ((P i).hB₀_sub hx').2
    · have hlen_eq : len = (S j).S_big - sj := min_eq_right hle
      have hx' : leftShift3 len x ∈ (P j).B₀ := by
        change leftShift3 len x ∈ Metric.ball (leftShift3 (S j).S_big (S j).W₀) (S j).r
        rw [Metric.mem_ball]
        have hS_eq : (S j).S_big = len + sj := by rw [hlen_eq]; ring
        rw [hS_eq, ← leftShift3_add len sj (S j).W₀, dist_leftShift3_eq]
        exact hx_j
      exact ((P j).hB₀_sub hx').2

lemma shiftPatches_leftShift3 {ι : Type*} {D : Set (Fin 3 → ℂ)}
    (hD_shift : ∀ W ∈ D ∩ O_ppm_KW58, ∀ t : ℝ, 0 ≤ t → leftShift3 t W ∈ D)
    (S : ι → ShiftPatchSpec D) :
    ∀ W ∈ (D ∪ ⋃ i : ι, (S i).W) ∩ O_ppm_KW58, ∀ t : ℝ, 0 ≤ t →
      leftShift3 t W ∈ D ∪ ⋃ i : ι, (S i).W := by
  rintro W ⟨hWD, hW_kw⟩ t ht
  rcases hWD with hD | hU
  · exact Or.inl (hD_shift W ⟨hD, hW_kw⟩ t ht)
  · rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩
    rcases Set.mem_iUnion₂.mp hi with ⟨s₀, hs₀, hball⟩
    rcases le_or_gt (s₀ + t) (S i).S_big with hle | hgt
    · refine Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_biUnion ⟨by linarith [hs₀.1], hle⟩ ?_⟩)
      rw [Metric.mem_ball, add_comm s₀ t, ← leftShift3_add t s₀ (S i).W₀, dist_leftShift3_eq]
      exact hball
    · let t₁ := (S i).S_big - s₀
      have ht₁_nn : 0 ≤ t₁ := sub_nonneg.mpr hs₀.2
      have ht₂_nn : 0 ≤ t - t₁ := by dsimp [t₁]; linarith
      have hW₁_ball : leftShift3 t₁ W ∈ Metric.ball (leftShift3 (S i).S_big (S i).W₀) (S i).r := by
        rw [Metric.mem_ball]
        have hS_eq : (S i).S_big = t₁ + s₀ := by dsimp [t₁]; ring
        rw [hS_eq, ← leftShift3_add t₁ s₀ (S i).W₀, dist_leftShift3_eq]
        exact hball
      have hW₁_D : leftShift3 t₁ W ∈ D := by
        have hsub := (S i).h_closed_d 0 (Metric.mem_closedBall_self zero_le_one)
        rw [(S i).hp0] at hsub
        exact hsub hW₁_ball
      have hW₁_kw : leftShift3 t₁ W ∈ O_ppm_KW58 := leftShift3_mem_O_ppm_KW58 hW_kw ht₁_nn
      have h_eq : leftShift3 t W = leftShift3 (t - t₁) (leftShift3 t₁ W) := by
        rw [leftShift3_add]; ring_nf
      rw [h_eq]
      exact Or.inl (hD_shift (leftShift3 t₁ W) ⟨hW₁_D, hW₁_kw⟩ (t - t₁) ht₂_nn)

noncomputable def mkShiftPatchSpec {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_sub : m5D1Domain3 ⊆ D) (hD_sub_kw : D ⊆ kw58ExplicitSet3)
    (hD_shift : ∀ W ∈ D ∩ O_ppm_KW58, ∀ t : ℝ, 0 ≤ t → leftShift3 t W ∈ D)
    {W₀ : Fin 3 → ℂ} {p : PPMDiscParams} {ε lo : ℝ}
    (hlo : lo ≤ 0) (hvalp : PPMValid p) (hp0 : ppmDiscOff p ε 0 = W₀)
    (h2_im_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, 0 < (ppmDiscOff p ε u 2).im)
    (h0_kw : W₀ ∈ O_ppm_KW58)
    (hI_kw_neg : ∀ s ∈ Set.Icc lo 0, leftShift3 s W₀ ∈ O_ppm_KW58)
    (h_sphere_neg : ∀ s ∈ Set.Icc lo 0, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      leftShift3 s (ppmDiscOff p ε u) ∈ D) :
    ShiftPatchSpec D :=
  let S_big : ℝ := max 1 (p.R + max p.r₀ p.r₁ * Real.exp (ppmBRe p) + 1)
  have hS_pos : 0 < S_big := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hS_re : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      (ppmDiscOff p ε u 0).re < S_big ∧ (ppmDiscOff p ε u 1).re < S_big := by
    intro u hu
    have hre := ppmAng_re_abs_le hvalp hu
    have hC1 := ppmC_lt_one hvalp
    have hB_nn : 0 ≤ ppmBRe p := by dsimp [ppmBRe]; positivity
    have h0_le : (ppmAng0 p u).re ≤ ppmBRe p :=
      le_trans (abs_le.mp hre.1).2 (mul_le_of_le_one_left hB_nn hC1.le)
    have h1_le : (ppmAng1 p u).re ≤ ppmBRe p :=
      le_trans (abs_le.mp hre.2.1).2 (mul_le_of_le_one_left hB_nn hC1.le)
    have hr0_lt : (ppmDisc p u 0).re < S_big := by
      have hnorm : ‖(p.r₀ : ℂ) * Complex.exp (ppmAng0 p u)‖ = p.r₀ * Real.exp (ppmAng0 p u).re := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hvalp.hr₀_pos.le, Complex.norm_exp]
      have hsub_le : (-((p.r₀ : ℂ) * Complex.exp (ppmAng0 p u))).re ≤
          p.r₀ * Real.exp (ppmAng0 p u).re := by
        rw [← hnorm, ← norm_neg]
        exact Complex.re_le_norm _
      have hre_eq : (ppmDisc p u 0).re =
          p.R + (-((p.r₀ : ℂ) * Complex.exp (ppmAng0 p u))).re := by
        dsimp [ppmDisc]; simp [sub_eq_add_neg]
      rw [hre_eq]
      calc p.R + (-((p.r₀ : ℂ) * Complex.exp (ppmAng0 p u))).re
          ≤ p.R + p.r₀ * Real.exp (ppmAng0 p u).re := by gcongr
        _ ≤ p.R + max p.r₀ p.r₁ * Real.exp (ppmBRe p) := by
          gcongr
          · exact le_max_of_le_left hvalp.hr₀_pos.le
          · exact le_max_left _ _
        _ < p.R + max p.r₀ p.r₁ * Real.exp (ppmBRe p) + 1 := lt_add_one _
        _ ≤ S_big := le_max_right _ _
    have hr1_lt : (ppmDisc p u 1).re < S_big := by
      have hnorm : ‖(p.r₁ : ℂ) * Complex.exp (ppmAng1 p u)‖ = p.r₁ * Real.exp (ppmAng1 p u).re := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hvalp.hr₁_pos.le, Complex.norm_exp]
      have hsub_le : (-((p.r₁ : ℂ) * Complex.exp (ppmAng1 p u))).re ≤
          p.r₁ * Real.exp (ppmAng1 p u).re := by
        rw [← hnorm, ← norm_neg]
        exact Complex.re_le_norm _
      have hre_eq : (ppmDisc p u 1).re =
          p.R + (-((p.r₁ : ℂ) * Complex.exp (ppmAng1 p u))).re := by
        dsimp [ppmDisc]; simp [sub_eq_add_neg]
      rw [hre_eq]
      calc p.R + (-((p.r₁ : ℂ) * Complex.exp (ppmAng1 p u))).re
          ≤ p.R + p.r₁ * Real.exp (ppmAng1 p u).re := by gcongr
        _ ≤ p.R + max p.r₀ p.r₁ * Real.exp (ppmBRe p) := by
          gcongr
          · exact le_max_of_le_left hvalp.hr₀_pos.le
          · exact le_max_right _ _
        _ < p.R + max p.r₀ p.r₁ * Real.exp (ppmBRe p) + 1 := lt_add_one _
        _ ≤ S_big := le_max_right _ _
    rw [ppmDiscOff_zero, ppmDiscOff_one]
    exact ⟨hr0_lt, hr1_lt⟩
  let I : Set ℝ := Set.Icc lo S_big
  have hI_ne : I.Nonempty := ⟨0, ⟨hlo, hS_pos.le⟩⟩
  have hI_kw : ∀ s ∈ I, leftShift3 s W₀ ∈ O_ppm_KW58 := by
    intro s hsI
    rcases le_or_gt 0 s with hs0 | hs_neg
    · exact leftShift3_mem_O_ppm_KW58 h0_kw hs0
    · exact hI_kw_neg s ⟨hsI.1, hs_neg.le⟩
  have hI_d : ∀ q ∈ I ×ˢ Metric.sphere (0 : ℂ) 1,
      leftShift3 q.1 (ppmDiscOff p ε q.2) ∈ D := by
    rintro ⟨s, u⟩ ⟨hsI, hu⟩
    rcases le_or_gt s 0 with hs0 | hs_pos
    · exact h_sphere_neg s ⟨hsI.1, hs0⟩ u hu
    · have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hu
      have h0 : ppmDiscOff p ε u ∈ D := by
        simpa [leftShift3_zero] using h_sphere_neg 0 ⟨hlo, le_rfl⟩ u hu
      have hcut := ppmDisc_mem_invariantCutDomain3_closedBall hvalp hu_cb
      have him0 : (ppmDiscOff p ε u 0).im < 0 := by rw [ppmDiscOff_zero]; exact hcut.1
      have him1 : (ppmDiscOff p ε u 1).im < 0 := by rw [ppmDiscOff_one]; exact hcut.2.1
      have him2 : 0 < (ppmDiscOff p ε u 2).im := h2_im_pos u hu_cb
      have hkw : ppmDiscOff p ε u ∈ O_ppm_KW58 := ⟨hD_sub_kw h0, him0, him1, him2⟩
      exact hD_shift (ppmDiscOff p ε u) ⟨h0, hkw⟩ s hs_pos.le
  have hS_d : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, leftShift3 S_big (ppmDiscOff p ε u) ∈ D := by
    intro u hu
    have hcut := ppmDisc_mem_invariantCutDomain3_closedBall hvalp hu
    have him0 : (ppmDiscOff p ε u 0).im < 0 := by rw [ppmDiscOff_zero]; exact hcut.1
    have him1 : (ppmDiscOff p ε u 1).im < 0 := by rw [ppmDiscOff_one]; exact hcut.2.1
    have h2 : ppmDiscOff p ε u 2 ∉ nonnegRealRay := fun ⟨him, _⟩ => (h2_im_pos u hu).ne' him
    have hre := hS_re u hu
    exact hD_sub (Or.inr (leftShift3_mem_ballX_of_large him0 him1 h2 hre.1 hre.2))
  have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) p.ρ⁻¹ := fun u hu => by
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_zero_right]
    have hρ0 : 0 < p.ρ := by linarith [hvalp.hρ_lo]
    exact lt_of_le_of_lt hu ((one_lt_inv₀ hρ0).mpr hvalp.hρ_hi)
  have hdisc_cont : ContinuousOn (ppmDiscOff p ε) (Metric.closedBall (0 : ℂ) 1) :=
    (contDiffOn_ppmDiscOff hvalp ε).continuousOn.mono hcb_sub
  have hshift_cont : Continuous fun q : ℝ × (Fin 3 → ℂ) => leftShift3 q.1 q.2 := by
    refine continuous_pi fun k => ?_
    dsimp [leftShift3]
    split_ifs
    · exact (continuous_apply 2).comp continuous_snd
    · exact ((continuous_apply k).comp continuous_snd).sub
        (Complex.continuous_ofReal.comp continuous_fst)
  let spec₁ := exists_ball_subset_of_isCompact isCompact_Icc hI_ne
    isOpen_O_ppm_KW58 (continuous_leftShift3_eval W₀).continuousOn hI_kw
  let r₁ := spec₁.choose
  have hr₁_pos : 0 < r₁ := spec₁.choose_spec.1
  have hr₁_sub : ∀ s ∈ I, Metric.ball (leftShift3 s W₀) r₁ ⊆ O_ppm_KW58 := spec₁.choose_spec.2
  let spec₂ := exists_ball_subset_of_isCompact
    (isCompact_Icc.prod (isCompact_sphere 0 1))
    ⟨(0, 1), ⟨⟨hlo, hS_pos.le⟩, by simp⟩⟩
    hD_open
    (hshift_cont.comp_continuousOn (continuousOn_fst.prodMk (hdisc_cont.comp continuousOn_snd
      (fun _ hq => Metric.sphere_subset_closedBall hq.2))))
    hI_d
  let r₂ := spec₂.choose
  have hr₂_pos : 0 < r₂ := spec₂.choose_spec.1
  have hr₂_sub : ∀ q ∈ I ×ˢ Metric.sphere (0 : ℂ) 1,
      Metric.ball (leftShift3 q.1 (ppmDiscOff p ε q.2)) r₂ ⊆ D := spec₂.choose_spec.2
  let spec₃ := exists_ball_subset_of_isCompact (isCompact_closedBall 0 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hD_open
    (hshift_cont.comp_continuousOn (continuousOn_const.prodMk hdisc_cont))
    hS_d
  let r₃ := spec₃.choose
  have hr₃_pos : 0 < r₃ := spec₃.choose_spec.1
  have hr₃_sub : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      Metric.ball (leftShift3 S_big (ppmDiscOff p ε u)) r₃ ⊆ D := spec₃.choose_spec.2
  let r : ℝ := min r₁ (min r₂ r₃)
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
  { W₀ := W₀
    p := p
    ε := ε
    lo := lo
    S_big := S_big
    r := r
    hvalp := hvalp
    hp0 := hp0
    hlo := hlo
    hS_pos := hS_pos
    hr_pos := hr_pos
    h_ball_kw := fun s hs =>
      (Metric.ball_subset_ball (min_le_left _ _)).trans (hr₁_sub s hs)
    h_sphere_d := fun s hs u hu =>
      (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))).trans
        (hr₂_sub (s, u) ⟨hs, hu⟩)
    h_closed_d := fun u hu =>
      (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _))).trans
        (hr₃_sub u hu) }

lemma mkShiftPatchSpec_W₀ {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_sub : m5D1Domain3 ⊆ D) (hD_sub_kw : D ⊆ kw58ExplicitSet3)
    (hD_shift : ∀ W ∈ D ∩ O_ppm_KW58, ∀ t : ℝ, 0 ≤ t → leftShift3 t W ∈ D)
    {W₀ : Fin 3 → ℂ} {p : PPMDiscParams} {ε lo : ℝ}
    (hlo : lo ≤ 0) (hvalp : PPMValid p) (hp0 : ppmDiscOff p ε 0 = W₀)
    (h2_im_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, 0 < (ppmDiscOff p ε u 2).im)
    (h0_kw : W₀ ∈ O_ppm_KW58)
    (hI_kw_neg : ∀ s ∈ Set.Icc lo 0, leftShift3 s W₀ ∈ O_ppm_KW58)
    (h_sphere_neg : ∀ s ∈ Set.Icc lo 0, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      leftShift3 s (ppmDiscOff p ε u) ∈ D) :
    (mkShiftPatchSpec hD_open hD_sub hD_sub_kw hD_shift hlo hvalp hp0 h2_im_pos
      h0_kw hI_kw_neg h_sphere_neg).W₀ = W₀ := rfl

private lemma m5D1Domain3_leftShift3_mem :
    ∀ W ∈ m5D1Domain3 ∩ O_ppm_KW58, ∀ t : ℝ, 0 ≤ t → leftShift3 t W ∈ m5D1Domain3 :=
  fun _ ⟨hD, hkw⟩ _ ht => leftShift3_mem_m5D1Domain3 hkw hD ht

private noncomputable def ppmEqShiftSpec (W₀ : O_ppm_eq) : ShiftPatchSpec m5D1Domain3 :=
  let spec := exists_ppmDisc_eq_with_margin W₀.2
  let p := spec.choose
  let Δ_max := spec.choose_spec.choose
  let hs := spec.choose_spec.choose_spec
  have hvalp : PPMValid p := hs.1
  have hp0 : ppmDisc p 0 = W₀.1 := hs.2.2.2.2.2.2.2.1
  have hΔ_pos : 0 < Δ_max := hs.2.2.2.2.2.2.2.2.1
  have hΔ_mem : ∀ Δ ∈ Set.Icc (0 : ℝ) Δ_max, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      leftShift3 (-Δ) (ppmDisc p u) ∈ m5D1Domain3 := hs.2.2.2.2.2.2.2.2.2.1
  have h2_pos : 0 < ‖W₀.1 2‖ := norm_pos_iff.mpr fun h => by
    have := W₀.2.1.2.2.2; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have h0_pos : 0 < ‖W₀.1 0‖ := norm_pos_iff.mpr fun h => by
    have := W₀.2.1.2.1; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have h1_pos : 0 < ‖W₀.1 1‖ := norm_pos_iff.mpr fun h => by
    have := W₀.2.1.2.2.1; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  let δ₀ : ℝ := min (Δ_max / 2) (‖W₀.1 0‖ * ‖W₀.1 1‖ / (2 * ‖W₀.1 2‖))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hΔ_pos) (by positivity)
  have hδ₀_le_Δ : δ₀ ≤ Δ_max := le_trans (min_le_left _ _) (by linarith only [hΔ_pos])
  have hδ₀_lt_lam : δ₀ < ‖W₀.1 0‖ * ‖W₀.1 1‖ / ‖W₀.1 2‖ := by
    have h1 : δ₀ ≤ ‖W₀.1 0‖ * ‖W₀.1 1‖ / (2 * ‖W₀.1 2‖) := min_le_right _ _
    have h2 : ‖W₀.1 0‖ * ‖W₀.1 1‖ / (2 * ‖W₀.1 2‖) < ‖W₀.1 0‖ * ‖W₀.1 1‖ / ‖W₀.1 2‖ :=
      div_lt_div_of_pos_left (mul_pos h0_pos h1_pos) h2_pos (by linarith only [h2_pos])
    exact lt_of_le_of_lt h1 h2
  mkShiftPatchSpec isOpen_m5D1Domain3 Set.Subset.rfl
    (fun _ hW => kw58ExplicitSet3_eq_kw58Domain3 ▸ m5D1Domain3_subset_kw58Domain3 hW)
    m5D1Domain3_leftShift3_mem (ε := 0) (by linarith only [hδ₀_pos] : -δ₀ ≤ 0) hvalp
    (by rw [ppmDiscOff_zero_eps]; exact hp0)
    (fun u hu => by
      rw [ppmDiscOff_zero_eps]
      exact (ppmDisc_mem_invariantCutDomain3_closedBall hvalp hu).2.2.1)
    W₀.2.1
    (fun s hsI => by
      have hΔ0 : 0 ≤ -s := by linarith [hsI.2]
      have hΔ_lt : -s < ‖W₀.1 0‖ * ‖W₀.1 1‖ / ‖W₀.1 2‖ :=
        lt_of_le_of_lt (by linarith [hsI.1]) hδ₀_lt_lam
      simpa only [neg_neg] using leftShift3_neg_mem_O_ppm_KW58_of_eq W₀.2 hΔ0 hΔ_lt)
    (fun s hsI u hu => by
      rw [ppmDiscOff_zero_eps]
      have hΔ : -s ∈ Set.Icc (0 : ℝ) Δ_max :=
        ⟨by linarith [hsI.2], le_trans (by linarith [hsI.1]) hδ₀_le_Δ⟩
      simpa only [neg_neg] using hΔ_mem (-s) hΔ u hu)

private lemma ppmEqShiftSpec_W₀ (W₀ : O_ppm_eq) : (ppmEqShiftSpec W₀).W₀ = W₀.1 := rfl

private lemma ppmEqShiftSpec_collar_mem_W (W₀ : O_ppm_eq) {Δ c_edge M R₂ : ℝ}
    (hΔ0 : 0 ≤ Δ) (hc_pos : 0 < c_edge) (hM1 : 1 ≤ M) (hR₂0 : 0 ≤ R₂)
    (hE_lt : 2 * Real.pi - (cutArg (W₀.1 0) + cutArg (W₀.1 1)) < 1 / 4)
    (hc_edge : c_edge * (2 * Real.pi - (cutArg (W₀.1 0) + cutArg (W₀.1 1))) ≤
      min (Real.pi - cutArg (W₀.1 0)) (Real.pi - cutArg (W₀.1 1)))
    (hr0_lo : M⁻¹ ≤ ‖W₀.1 0‖) (hr0_hi : ‖W₀.1 0‖ ≤ M)
    (hr1_lo : M⁻¹ ≤ ‖W₀.1 1‖) (hr1_hi : ‖W₀.1 1‖ ≤ M) (hr2_hi : ‖W₀.1 2‖ ≤ R₂)
    (hΔ_le : Δ ≤ min (‖W₀.1 0‖ * ‖W₀.1 1‖ / (‖W₀.1 2‖ * ppmEqLamFactor c_edge))
      (ppmEqDistFloor M R₂ c_edge) / 2) :
    leftShift3 (-Δ) W₀.1 ∈ (ppmEqShiftSpec W₀).W := by
  let spec := exists_ppmDisc_eq_with_margin W₀.2
  let Δ_max := spec.choose_spec.choose
  have hmargin := spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2 c_edge M R₂ hc_pos hM1 hR₂0
    hE_lt hc_edge hr0_lo hr0_hi hr1_lo hr1_hi hr2_hi
  have hΔ_le_half : Δ ≤ Δ_max / 2 :=
    le_trans hΔ_le (div_le_div_of_nonneg_right hmargin (by norm_num))
  have h2_pos : 0 < ‖W₀.1 2‖ := norm_pos_iff.mpr fun h => by
    have := W₀.2.1.2.2.2; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hΔ_le_lam : Δ ≤ ‖W₀.1 0‖ * ‖W₀.1 1‖ / (2 * ‖W₀.1 2‖) := by
    have h1 : Δ ≤ ‖W₀.1 0‖ * ‖W₀.1 1‖ / (‖W₀.1 2‖ * ppmEqLamFactor c_edge) / 2 :=
      le_trans hΔ_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have hB_nn : 0 ≤ ppmEqBHi c_edge := by dsimp [ppmEqBHi]; positivity
    have hexp_ge1 : 1 ≤ Real.exp (2 * ppmEqBHi c_edge) := Real.one_le_exp (by linarith only [hB_nn])
    have hlam_ge : 2 ≤ ppmEqLamFactor c_edge := by dsimp [ppmEqLamFactor]; linarith only [hexp_ge1]
    have h2l : 2 * ‖W₀.1 2‖ ≤ ‖W₀.1 2‖ * ppmEqLamFactor c_edge * 2 := by
      calc 2 * ‖W₀.1 2‖ = ‖W₀.1 2‖ * 2 := by ring
        _ ≤ ‖W₀.1 2‖ * (ppmEqLamFactor c_edge * 2) := by
          gcongr; nlinarith only [hlam_ge]
        _ = ‖W₀.1 2‖ * ppmEqLamFactor c_edge * 2 := by ring
    calc Δ ≤ ‖W₀.1 0‖ * ‖W₀.1 1‖ / (‖W₀.1 2‖ * ppmEqLamFactor c_edge * 2) := by
          rwa [div_div] at h1
      _ ≤ ‖W₀.1 0‖ * ‖W₀.1 1‖ / (2 * ‖W₀.1 2‖) := by gcongr
  have hlo : (ppmEqShiftSpec W₀).lo ≤ -Δ :=
    neg_le_neg (le_min hΔ_le_half hΔ_le_lam)
  have hmem := (ppmEqShiftSpec W₀).neg_shift_mem_W
    ⟨hlo, le_trans (neg_nonpos.mpr hΔ0) (ppmEqShiftSpec W₀).hS_pos.le⟩
  simpa [ppmEqShiftSpec_W₀] using hmem

def ppmEqExtDomain3 : Set (Fin 3 → ℂ) :=
  m5D1Domain3 ∪ ⋃ W₀ : O_ppm_eq, (ppmEqShiftSpec W₀).W

lemma m5D1Domain3_subset_ppmEqExtDomain3 : m5D1Domain3 ⊆ ppmEqExtDomain3 :=
  Set.subset_union_left

lemma O_ppm_eq_subset_ppmEqExtDomain3 : O_ppm_eq ⊆ ppmEqExtDomain3 := fun W₀ hW₀ => by
  refine Or.inr (Set.mem_iUnion.mpr ⟨⟨W₀, hW₀⟩, ?_⟩)
  have h := (ppmEqShiftSpec ⟨W₀, hW₀⟩).self_mem_W
  simpa [ppmEqShiftSpec_W₀] using h

lemma ppmEqExtDomain3_subset : ppmEqExtDomain3 ⊆ m5D1Domain3 ∪ O_ppm_KW58 := by
  rintro W (hD | hU)
  · exact Or.inl hD
  · rcases Set.mem_iUnion.mp hU with ⟨W₀, hW₀⟩
    exact Or.inr ((ppmEqShiftSpec W₀).W_subset_O_ppm_KW58 hW₀)

lemma ppmEqExtDomain3_subset_kw58ExplicitSet3 : ppmEqExtDomain3 ⊆ kw58ExplicitSet3 := by
  intro W hW
  rcases ppmEqExtDomain3_subset hW with hD | hkw
  · exact kw58ExplicitSet3_eq_kw58Domain3 ▸ m5D1Domain3_subset_kw58Domain3 hD
  · exact hkw.1

lemma isHolomorphicExtensionDomainC_m5D1Domain3_ppmEqExtDomain3 :
    IsHolomorphicExtensionDomainC m5D1Domain3 ppmEqExtDomain3 :=
  isHolomorphicExtensionDomainC_shiftPatches isOpen_m5D1Domain3 isConnected_m5D1Domain3
    m5D1Domain3_leftShift3_mem ppmEqShiftSpec

lemma ppmEqExtDomain3_leftShift3_mem :
    ∀ W ∈ ppmEqExtDomain3 ∩ O_ppm_KW58, ∀ t : ℝ, 0 ≤ t →
      leftShift3 t W ∈ ppmEqExtDomain3 :=
  shiftPatches_leftShift3 m5D1Domain3_leftShift3_mem ppmEqShiftSpec

lemma isOpen_ppmEqExtDomain3 : IsOpen ppmEqExtDomain3 :=
  isOpen_shiftPatches isOpen_m5D1Domain3 ppmEqShiftSpec

lemma isConnected_ppmEqExtDomain3 : IsConnected ppmEqExtDomain3 :=
  isConnected_shiftPatches isConnected_m5D1Domain3 m5D1Domain3_leftShift3_mem ppmEqShiftSpec

noncomputable def ppmStrictCollar (M R₂ : ℝ) : ℝ :=
  min (M⁻¹ ^ 2 / ((R₂ + 1) * ppmEqLamFactor (ppmEdgeRatio M R₂)))
    (ppmEqDistFloor M R₂ (ppmEdgeRatio M R₂)) / 2

lemma ppmStrictCollar_pos {M R₂ : ℝ} (hM : 1 ≤ M) (hR₂ : 0 ≤ R₂) :
    0 < ppmStrictCollar M R₂ := by
  have hM_pos : 0 < M := by linarith only [hM]
  have hc_pos := ppmEdgeRatio_pos hM_pos hR₂
  have hlam := ppmEqLamFactor_pos (ppmEdgeRatio M R₂)
  have hfl := ppmEqDistFloor_pos (c_edge := ppmEdgeRatio M R₂) hM_pos hR₂
  dsimp [ppmStrictCollar]
  positivity

lemma mem_ppmEqExtDomain3_of_O_ppm_strict_collar {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict)
    {M R₂ : ℝ} (hM : 1 ≤ M) (hR₂ : 0 ≤ R₂)
    (hr0_lo : M⁻¹ ≤ kw58Rad0 W) (hr0_hi : kw58Rad0 W ≤ M)
    (hr1_lo : M⁻¹ ≤ kw58Rad1 W) (hr1_hi : kw58Rad1 W ≤ M)
    (hr2_hi : ‖W 2‖ ≤ R₂) (hlam_hi : 1 - kw58Lam W ≥ M⁻¹)
    (hE_lt : 2 * Real.pi - (kw58Ang0 W + kw58Ang1 W) < 1 / 4)
    (hR_le : kw58R W ≤ ppmStrictCollar M R₂) :
    W ∈ ppmEqExtDomain3 := by
  by_cases hedge : min (Real.pi - kw58Ang0 W) (Real.pi - kw58Ang1 W) ≤
      ppmEdgeRatio M R₂ * (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W))
  · exact m5D1Domain3_subset_ppmEqExtDomain3
      (mem_m5D1Domain3_of_O_ppm_strict_edge hW hM hR₂ hr0_lo hr0_hi hr1_lo hr1_hi hr2_hi
        hlam_hi hE_lt hedge)
  · push Not at hedge
    have hW₀_eq : leftShift3 (kw58R W) W ∈ O_ppm_eq := leftShift3_at_kw58R_mem_O_ppm_eq hW
    let W₀ : Fin 3 → ℂ := leftShift3 (kw58R W) W
    have hR_pos := (kw58R_spec hW).1
    have hnorm0 : ‖W₀ 0‖ = kw58Rad0 W := by
      dsimp [W₀, leftShift3, kw58Rad0]
      rw [← norm_neg]; congr 1; ring
    have hnorm1 : ‖W₀ 1‖ = kw58Rad1 W := by
      dsimp [W₀, leftShift3, kw58Rad1]
      rw [← norm_neg]; congr 1; ring
    have hnorm2 : ‖W₀ 2‖ = ‖W 2‖ := rfl
    have hcut0 : cutArg (W₀ 0) = kw58Ang0 W := by
      change (-W₀ 0).arg = ((kw58R W : ℂ) - W 0).arg
      congr 1; dsimp [W₀, leftShift3]; ring
    have hcut1 : cutArg (W₀ 1) = kw58Ang1 W := by
      change (-W₀ 1).arg = ((kw58R W : ℂ) - W 1).arg
      congr 1; dsimp [W₀, leftShift3]; ring
    have hM_pos : 0 < M := by linarith only [hM]
    have hc_pos := ppmEdgeRatio_pos hM_pos hR₂
    have hlam_pos := ppmEqLamFactor_pos (ppmEdgeRatio M R₂)
    have h2_pos : 0 < ‖W₀ 2‖ := norm_pos_iff.mpr fun h => by
      have him : 0 < (W₀ 2).im := hW₀_eq.1.2.2.2
      rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
    have hlam_le : M⁻¹ ^ 2 / ((R₂ + 1) * ppmEqLamFactor (ppmEdgeRatio M R₂)) ≤
        ‖W₀ 0‖ * ‖W₀ 1‖ / (‖W₀ 2‖ * ppmEqLamFactor (ppmEdgeRatio M R₂)) := by
      have hM_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr hM_pos.le
      have hnum : M⁻¹ ^ 2 ≤ ‖W₀ 0‖ * ‖W₀ 1‖ := by
        rw [hnorm0, hnorm1, sq]
        exact mul_le_mul hr0_lo hr1_lo hM_nn (norm_nonneg _)
      have hden : ‖W₀ 2‖ * ppmEqLamFactor (ppmEdgeRatio M R₂) ≤
          (R₂ + 1) * ppmEqLamFactor (ppmEdgeRatio M R₂) := by
        rw [hnorm2]; gcongr; linarith only [hr2_hi]
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hR_le' : kw58R W ≤ min
        (‖W₀ 0‖ * ‖W₀ 1‖ / (‖W₀ 2‖ * ppmEqLamFactor (ppmEdgeRatio M R₂)))
        (ppmEqDistFloor M R₂ (ppmEdgeRatio M R₂)) / 2 := by
      refine le_trans hR_le (div_le_div_of_nonneg_right ?_ (by norm_num))
      exact le_min (le_trans (min_le_left _ _) hlam_le) (min_le_right _ _)
    have hmem := ppmEqShiftSpec_collar_mem_W ⟨W₀, hW₀_eq⟩ hR_pos.le hc_pos hM hR₂
      (by rwa [hcut0, hcut1]) (by rw [hcut0, hcut1]; exact hedge.le)
      (by rwa [hnorm0]) (by rwa [hnorm0]) (by rwa [hnorm1]) (by rwa [hnorm1])
      (by rwa [hnorm2]) hR_le'
    have hW_eq : leftShift3 (-kw58R W) W₀ = W := by
      dsimp [W₀]; rw [leftShift3_add, neg_add_cancel, leftShift3_zero]
    rw [hW_eq] at hmem
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨W₀, hW₀_eq⟩, hmem⟩)

noncomputable def ppmEdgeLargeRatio (M R₂ S_min : ℝ) : ℝ :=
  min (S_min / 2) (min (1 / 8 : ℝ)
    (M⁻¹ ^ 3 * (2 / Real.pi * min (1 / 8 : ℝ) S_min) ^ 2 /
      (2 * (32 * M ^ 2 + 2 * R₂ * M + 1))))

private lemma ppmEdgeLargeRatio_pos {M R₂ S_min : ℝ} (hM : 0 < M) (hR₂ : 0 ≤ R₂)
    (hS : 0 < S_min) : 0 < ppmEdgeLargeRatio M R₂ S_min := by
  have h1 : 0 < min (1 / 8 : ℝ) S_min := lt_min (by norm_num) hS
  dsimp [ppmEdgeLargeRatio]
  positivity


end

end QFT
