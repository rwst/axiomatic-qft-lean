import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars
import QFT.Envelope.ThreePoint.SameSignSweep.ArcLogMobius

noncomputable section
namespace QFT
open Complex Real Set Metric Filter Topology

private lemma edgeDisc_case2C_mem_D_dom {R₀ α ε c η : ℝ} (hR : 0 < R₀)
    (hε : ε ∈ Ioo 0 (Real.pi / 4)) (hα_lo : ε ≤ α) (hα_ub : α ≤ 7 * Real.pi / 12)
    (hc : c < 0) (hη_pos : 0 < η) (hη_lt : η < 1 / 100)
    (hη_ub : η ≤ ε * sigmaPole ε * min 1 (Real.exp (-c) - 1) / 10000)
    {ζ : Fin 3 → ℂ} (hζ_im : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi)
    (hζ0_im : (ζ 0).im ∈ Ioo (Real.pi - 2 * η) Real.pi)
    (hζ1_im : (ζ 1).im ∈ Ioo 0 (3 * η))
    (hζ2_im : (ζ 2).im = Real.pi - η)
    (hsum : ∑ k : Fin 3, ζ k = (c : ℂ) + 2 * Real.pi * Complex.I)
    (hζ1_re : sigmaPole ε ≤ (ζ 1).re) :
    mobiusW R₀ α ζ ∈ D_dom := by
  set s₀ := (ζ 0).re
  set s₁ := (ζ 1).re
  set s₂ := (ζ 2).re
  have hs_sum : s₀ + s₁ + s₂ = c := by
    have h := congrArg Complex.re hsum
    simpa [Fin.sum_univ_three, s₀, s₁, s₂] using h
  set σ := sigmaPole ε
  have hσ_pos : 0 < σ := Real.exp_pos _
  have hσ_lt : σ < 1 / 2 := sigmaPole_lt_half hε
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hσ_pos hζ1_re
  set K_c := Real.exp (-c) - 1
  have hKc_pos : 0 < K_c := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith only [hc]))
  set M_c := min 1 K_c
  have hMc_pos : 0 < M_c := lt_min one_pos hKc_pos
  have hMc_le1 : M_c ≤ 1 := min_le_left _ _
  have hMc_leKc : M_c ≤ K_c := min_le_right _ _
  have hε_le1 : ε ≤ 1 := by linarith only [hε.2, Real.pi_lt_four]
  have hη_sig_mc : η / (σ * M_c) ≤ ε / 10000 := by
    rw [div_le_iff₀ (mul_pos hσ_pos hMc_pos)]
    linarith only [hη_ub]
  have hη_eps : η ≤ ε / 10000 := by
    have h1 : σ * M_c ≤ 1 :=
      (mul_le_of_le_one_left hMc_pos.le (by linarith only [hσ_lt])).trans hMc_le1
    have h2 : η ≤ (ε / 10000) * (σ * M_c) := by
      rw [← div_le_iff₀ (mul_pos hσ_pos hMc_pos)]; exact hη_sig_mc
    nlinarith only [h2, h1, hε.1]
  have hη_sig : η / σ ≤ ε / 10000 := by
    rw [div_le_iff₀ hσ_pos]
    have h1 : ε * σ * M_c / 10000 ≤ ε * σ / 10000 := by
      have : 0 ≤ ε * σ := mul_nonneg hε.1.le hσ_pos.le
      nlinarith only [hMc_le1, this]
    linarith only [hη_ub, h1]
  let r₀ := Real.exp s₀ / (Real.exp s₀ + 1)
  let r₁ := Real.exp s₁ / (Real.exp s₁ - 1)
  let r₂ := Real.exp s₂ / (Real.exp s₂ + 1)
  have hd0 : 0 < Real.exp s₀ + 1 := by positivity
  have hd2 : 0 < Real.exp s₂ + 1 := by positivity
  have hes1_gt : 1 < Real.exp s₁ := Real.one_lt_exp_iff.mpr hs₁_pos
  have hd1 : 0 < Real.exp s₁ - 1 := sub_pos.mpr hes1_gt
  have hr₀_pos : 0 < r₀ := div_pos (Real.exp_pos _) hd0
  have hr₀_lt1 : r₀ < 1 := (div_lt_one hd0).mpr (by linarith only [Real.exp_pos s₀])
  have hr₂_pos : 0 < r₂ := div_pos (Real.exp_pos _) hd2
  have hr₂_lt1 : r₂ < 1 := (div_lt_one hd2).mpr (by linarith only [Real.exp_pos s₂])
  have hr₁_gt1 : 1 < r₁ := (one_lt_div hd1).mpr (by linarith only [Real.exp_pos s₁])
  have hr₁_pos : 0 < r₁ := by linarith only [hr₁_gt1]
  have hr₀₂_sum : r₀ + r₂ < 1 := by
    have heq : 1 - r₀ - r₂ =
        (1 - Real.exp (s₀ + s₂)) / ((Real.exp s₀ + 1) * (Real.exp s₂ + 1)) := by
      dsimp [r₀, r₂]; rw [Real.exp_add]; field_simp [hd0.ne', hd2.ne']; ring
    have hexp_lt : Real.exp (s₀ + s₂) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith only [hs_sum, hc, hs₁_pos])
    have hpos : 0 < 1 - r₀ - r₂ := by
      rw [heq]; exact div_pos (by linarith only [hexp_lt]) (mul_pos hd0 hd2)
    linarith only [hpos]
  let D := r₁ - r₀ - r₂
  have hD_pos : 0 < D := by dsimp [D]; linarith only [hr₁_gt1, hr₀₂_sum]
  have hr₁_sub_lt : r₁ - 1 < D := by dsimp [D]; linarith only [hr₀₂_sum]
  have hr₁_sub_le : r₁ - 1 ≤ 1 / σ := by
    have h1 : r₁ - 1 = 1 / (Real.exp s₁ - 1) := by dsimp [r₁]; field_simp [hd1.ne']; ring
    have h2 : σ ≤ Real.exp s₁ - 1 := by linarith only [Real.add_one_le_exp s₁, hζ1_re]
    rw [h1]; exact one_div_le_one_div_of_le hσ_pos h2
  have hr₁_lt_two : r₁ ≤ 2 / σ := by
    have h1 : 1 ≤ 1 / σ := (one_le_div hσ_pos).mpr (by linarith only [hσ_lt])
    have h2 : 1 / σ + 1 / σ = 2 / σ := by ring
    linarith only [hr₁_sub_le, h1, h2]
  let Δ_r := D ^ 2 - 4 * r₀ * r₂
  have hΔ_id : Δ_r = (2 - r₀ - r₁ - r₂) ^ 2 + 4 * K_c * r₀ * r₁ * r₂ :=
    real_quadDisc_mobius_identity hs₁_pos hs_sum
  have hΔ_ge_prod : 4 * M_c * r₀ * r₁ * r₂ ≤ Δ_r := by
    have h1 : 4 * M_c * r₀ * r₁ * r₂ ≤ 4 * K_c * r₀ * r₁ * r₂ := by
      have : 0 ≤ 4 * r₀ * r₁ * r₂ := by positivity
      nlinarith only [hMc_leKc, this]
    have hsq : 0 ≤ (2 - r₀ - r₁ - r₂) ^ 2 := sq_nonneg _
    linarith only [hΔ_id, h1, hsq]
  have hΔ_pos : 0 < Δ_r := lt_of_lt_of_le (by positivity) hΔ_ge_prod
  have hΔ_lt : Δ_r < D ^ 2 := by dsimp [Δ_r]; nlinarith only [hr₀_pos, hr₂_pos]
  have hw₀ : r₀ * (1 - r₀) ≤ 2 * D := by
    rcases le_or_gt r₀ D with h | h
    · have h1 : r₀ * (1 - r₀) ≤ r₀ := mul_le_of_le_one_right hr₀_pos.le (by linarith only [hr₀_pos])
      linarith only [h1, h, hD_pos]
    · have h4 : 4 * r₀ * r₂ < D ^ 2 := by linarith only [hΔ_pos]
      have h4' : 4 * D * r₂ < D ^ 2 := by
        have hlt : D * r₂ < r₀ * r₂ := mul_lt_mul_of_pos_right h hr₂_pos
        linarith only [h4, hlt]
      have hr2_lt : r₂ < D / 4 := by nlinarith only [h4', hD_pos]
      have h1r0 : 1 - r₀ ≤ 2 * D := by dsimp [D] at *; linarith only [hr₁_gt1, hr2_lt, hD_pos]
      exact le_trans (mul_le_of_le_one_left (by linarith only [hr₀_lt1]) hr₀_lt1.le) h1r0
  have hw₂ : r₂ * (1 - r₂) ≤ 2 * D := by
    rcases le_or_gt r₂ D with h | h
    · have h1 : r₂ * (1 - r₂) ≤ r₂ := mul_le_of_le_one_right hr₂_pos.le (by linarith only [hr₂_pos])
      linarith only [h1, h, hD_pos]
    · have h4 : 4 * r₀ * r₂ < D ^ 2 := by linarith only [hΔ_pos]
      have h4' : 4 * r₀ * D < D ^ 2 := by
        have hlt : r₀ * D < r₀ * r₂ := mul_lt_mul_of_pos_left h hr₀_pos
        linarith only [h4, hlt]
      have hr0_lt : r₀ < D / 4 := by nlinarith only [h4', hD_pos]
      have h1r2 : 1 - r₂ ≤ 2 * D := by dsimp [D] at *; linarith only [hr₁_gt1, hr0_lt, hD_pos]
      exact le_trans (mul_le_of_le_one_left (by linarith only [hr₂_lt1]) hr₂_lt1.le) h1r2
  have hw₁ : r₁ * (r₁ - 1) ≤ (2 / σ) * D :=
    mul_le_mul hr₁_lt_two hr₁_sub_lt.le (by linarith only [hr₁_gt1]) (by positivity)
  let U : Fin 3 → ℂ := fun k => mobiusVal (ζ k)
  have hU0_app : ‖U 0 - (r₀ : ℂ)‖ ≤ 8 * η * (r₀ * (1 - r₀)) := by
    set ψ₀ := Real.pi - (ζ 0).im
    have hψ₀ : ψ₀ ∈ Ioo 0 (1 / 20) :=
      ⟨by linarith only [hζ0_im.2], by linarith only [hζ0_im.1, hη_lt]⟩
    have hζ0_eq : ζ 0 = (s₀ : ℂ) + Complex.I * ((Real.pi : ℂ) - (ψ₀ : ℂ)) := by
      apply Complex.ext <;> simp [s₀, ψ₀]
    have h := mobiusVal_neg_pi_approx (s := s₀) hψ₀
    rw [← hζ0_eq] at h
    have h_mul : 4 * ψ₀ * r₀ * (1 - r₀) ≤ 8 * η * (r₀ * (1 - r₀)) := by
      have : 0 ≤ r₀ * (1 - r₀) := mul_nonneg hr₀_pos.le (by linarith only [hr₀_lt1])
      nlinarith only [hζ0_im.1, this]
    exact le_trans h h_mul
  have hU2_app : ‖U 2 - (r₂ : ℂ)‖ ≤ 4 * η * (r₂ * (1 - r₂)) := by
    have hζ2_eq : ζ 2 = (s₂ : ℂ) + Complex.I * ((Real.pi : ℂ) - (η : ℂ)) := by
      apply Complex.ext <;> simp [s₂, hζ2_im]
    have h := mobiusVal_neg_pi_approx (s := s₂) ⟨hη_pos, by linarith only [hη_lt]⟩
    rw [← hζ2_eq] at h
    linarith only [h]
  have hU1_app : ‖U 1 - (r₁ : ℂ)‖ ≤ 6 * η * (r₁ * (r₁ - 1)) := by
    set φ₁ := (ζ 1).im
    have hφ₁ : φ₁ ∈ Ioo 0 (1 / 20) := ⟨hζ1_im.1, by linarith only [hζ1_im.2, hη_lt]⟩
    have hζ1_eq : ζ 1 = (s₁ : ℂ) + Complex.I * (φ₁ : ℂ) := by apply Complex.ext <;> simp [s₁, φ₁]
    have h := mobiusVal_pos_zero_approx hs₁_pos hφ₁
    rw [← hζ1_eq] at h
    have h_mul : 2 * φ₁ * r₁ * (r₁ - 1) ≤ 6 * η * (r₁ * (r₁ - 1)) := by
      have : 0 ≤ r₁ * (r₁ - 1) := mul_nonneg hr₁_pos.le (by linarith only [hr₁_gt1])
      nlinarith only [hζ1_im.2, this]
    exact le_trans h h_mul
  let ε₀ : ℂ := (U 0 - (r₀ : ℂ)) / (r₀ : ℂ)
  let ε₂ : ℂ := (U 2 - (r₂ : ℂ)) / (r₂ : ℂ)
  have hε₀_norm : ‖ε₀‖ ≤ 8 * η := by
    dsimp [ε₀]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
      div_le_iff₀ hr₀_pos]
    calc ‖U 0 - (r₀ : ℂ)‖ ≤ 8 * η * (r₀ * (1 - r₀)) := hU0_app
      _ ≤ 8 * η * (r₀ * 1) := by gcongr; linarith only [hr₀_pos]
      _ = 8 * η * r₀ := by ring
  have hε₂_norm : ‖ε₂‖ ≤ 4 * η := by
    dsimp [ε₂]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le,
      div_le_iff₀ hr₂_pos]
    calc ‖U 2 - (r₂ : ℂ)‖ ≤ 4 * η * (r₂ * (1 - r₂)) := hU2_app
      _ ≤ 4 * η * (r₂ * 1) := by gcongr; linarith only [hr₂_pos]
      _ = 4 * η * r₂ := by ring
  have hε₀_half : ‖ε₀‖ ≤ 1 / 10 := by linarith only [hε₀_norm, hη_eps, hε_le1]
  have h1ε₀_ne : 1 + ε₀ ≠ 0 := by
    intro h
    have := norm_sub_norm_le (1 : ℂ) (-ε₀)
    rw [sub_neg_eq_add, h, norm_zero, norm_neg, norm_one] at this
    linarith only [this, hε₀_half]
  let δD : ℂ := (U 1 - U 0 - U 2) - (D : ℂ)
  have hδD_norm : ‖δD‖ ≤ 24 * (η / σ) * D := by
    have heq : δD = (U 1 - (r₁ : ℂ)) - (U 0 - (r₀ : ℂ)) - (U 2 - (r₂ : ℂ)) := by
      dsimp [δD, D]; push_cast; ring
    have h_tri : ‖δD‖ ≤ ‖U 1 - (r₁ : ℂ)‖ + ‖U 0 - (r₀ : ℂ)‖ + ‖U 2 - (r₂ : ℂ)‖ := by
      rw [heq]
      calc ‖(U 1 - (r₁ : ℂ)) - (U 0 - (r₀ : ℂ)) - (U 2 - (r₂ : ℂ))‖
          ≤ ‖(U 1 - (r₁ : ℂ)) - (U 0 - (r₀ : ℂ))‖ + ‖U 2 - (r₂ : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖U 1 - (r₁ : ℂ)‖ + ‖U 0 - (r₀ : ℂ)‖ + ‖U 2 - (r₂ : ℂ)‖ := by
            linarith only [norm_sub_le (U 1 - (r₁ : ℂ)) (U 0 - (r₀ : ℂ))]
    have h_sum : 6 * η * (r₁ * (r₁ - 1)) + 8 * η * (r₀ * (1 - r₀)) +
        4 * η * (r₂ * (1 - r₂)) ≤ (12 * (η / σ) + 24 * η) * D := by
      have h1 : 6 * η * (r₁ * (r₁ - 1)) ≤ 6 * η * ((2 / σ) * D) := by gcongr
      have h0 : 8 * η * (r₀ * (1 - r₀)) ≤ 8 * η * (2 * D) := by gcongr
      have h2 : 4 * η * (r₂ * (1 - r₂)) ≤ 4 * η * (2 * D) := by gcongr
      linarith only [h1, h0, h2, show 6 * η * ((2 / σ) * D) = 12 * (η / σ) * D by ring]
    have h_comb : (12 * (η / σ) + 24 * η) * D ≤ 24 * (η / σ) * D := by
      have h24 : 24 * η ≤ 12 * (η / σ) := by
        rw [show 12 * (η / σ) = (12 * η) / σ by ring, le_div_iff₀ hσ_pos]
        nlinarith only [hσ_lt, hη_pos]
      nlinarith only [h24, hD_pos]
    linarith only [h_tri, hU1_app, hU0_app, hU2_app, h_sum, h_comb]
  have hδD_div_bd : ‖δD / (D : ℂ)‖ ≤ 24 * ε / 10000 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD_pos.le, div_le_iff₀ hD_pos]
    have h2 : 24 * (η / σ) * D ≤ (24 * ε / 10000) * D := by
      have h24 : 24 * (η / σ) ≤ 24 * ε / 10000 := by linarith only [hη_sig]
      exact mul_le_mul_of_nonneg_right h24 hD_pos.le
    exact le_trans hδD_norm h2
  have hES_le : 24 * (η / σ) ≤ 1 / 400 := by linarith only [hη_sig, hε_le1]
  have hD_δD_div : D * ‖δD‖ / Δ_r ≤ 48 * (η / (σ * M_c)) := by
    rcases le_or_gt (4 * r₀ * r₂) (D ^ 2 / 2) with h_dom | h_bal
    · have hΔ_ge : D ^ 2 / 2 ≤ Δ_r := by dsimp [Δ_r]; linarith only [h_dom]
      calc D * ‖δD‖ / Δ_r ≤ D * (24 * (η / σ) * D) / (D ^ 2 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hδD_norm hD_pos.le)
              (by positivity) hΔ_ge
        _ = 48 * (η / σ) := by field_simp [hD_pos.ne']; ring
        _ ≤ 48 * (η / (σ * M_c)) := by
            have h1 : η / σ ≤ η / (σ * M_c) := by
              rw [div_le_div_iff₀ hσ_pos (mul_pos hσ_pos hMc_pos)]
              calc η * (σ * M_c) = (η * σ) * M_c := by ring
                _ ≤ (η * σ) * 1 :=
                    mul_le_mul_of_nonneg_left hMc_le1 (mul_nonneg hη_pos.le hσ_pos.le)
                _ = η * σ := by ring
            linarith only [h1]
    · have hD2_lt : D ^ 2 ≤ 8 * r₀ * r₂ := by linarith only [h_bal]
      have hΔ_ge : 4 * M_c * r₀ * r₂ ≤ Δ_r := by
        have : 4 * M_c * r₀ * 1 * r₂ ≤ 4 * M_c * r₀ * r₁ * r₂ := by
          have : 0 ≤ 4 * M_c * r₀ * r₂ := by positivity
          nlinarith only [hr₁_gt1, this]
        linarith only [hΔ_ge_prod, this]
      calc D * ‖δD‖ / Δ_r ≤ D * (24 * (η / σ) * D) / (4 * M_c * r₀ * r₂) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hδD_norm hD_pos.le)
              (by positivity) hΔ_ge
        _ = 24 * (η / σ) * D ^ 2 / (4 * M_c * r₀ * r₂) := by ring
        _ ≤ 24 * (η / σ) * (8 * r₀ * r₂) / (4 * M_c * r₀ * r₂) := by gcongr
        _ = 48 * (η / (σ * M_c)) := by
            field_simp [hσ_pos.ne', hMc_pos.ne', hr₀_pos.ne', hr₂_pos.ne']; ring
  have hδD2_div : ‖δD‖ ^ 2 / Δ_r ≤ η / (σ * M_c) := by
    have h1 : ‖δD‖ ^ 2 ≤ (24 * (η / σ) * D) * ‖δD‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hδD_norm (norm_nonneg _)
    calc ‖δD‖ ^ 2 / Δ_r
        ≤ (24 * (η / σ)) * (D * ‖δD‖ / Δ_r) := by
          rw [mul_div_assoc', show 24 * (η / σ) * (D * ‖δD‖) = 24 * (η / σ) * D * ‖δD‖ by ring]
          exact div_le_div_of_nonneg_right h1 hΔ_pos.le
      _ ≤ (1 / 400) * (48 * (η / (σ * M_c))) :=
          mul_le_mul hES_le hD_δD_div (by positivity) (by positivity)
      _ ≤ η / (σ * M_c) := by
          have : 0 ≤ η / (σ * M_c) := by positivity
          linarith only [this]
  have hU0_eq : U 0 = (r₀ : ℂ) * (1 + ε₀) := by
    dsimp [ε₀]; field_simp [Complex.ofReal_ne_zero.mpr hr₀_pos.ne']; ring
  have hU2_eq : U 2 = (r₂ : ℂ) * (1 + ε₂) := by
    dsimp [ε₂]; field_simp [Complex.ofReal_ne_zero.mpr hr₂_pos.ne']; ring
  let Δ_c : ℂ := (U 1 - U 0 - U 2) ^ 2 - 4 * U 0 * U 2
  have hΔ_diff : ‖Δ_c / (Δ_r : ℂ) - 1‖ ≤ 110 * (η / (σ * M_c)) := by
    have h4_eq : 4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ) =
        4 * (r₀ : ℂ) * (r₂ : ℂ) * (ε₀ + ε₂ + ε₀ * ε₂) := by
      rw [hU0_eq, hU2_eq]; ring
    have h4_norm : ‖4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)‖ ≤ 4 * r₀ * r₂ * (13 * η) := by
      rw [h4_eq, norm_mul, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
        Real.norm_of_nonneg hr₂_pos.le]
      have h_eps : ‖ε₀ + ε₂ + ε₀ * ε₂‖ ≤ 13 * η := by
        calc ‖ε₀ + ε₂ + ε₀ * ε₂‖ ≤ ‖ε₀‖ + ‖ε₂‖ + ‖ε₀‖ * ‖ε₂‖ := by
              linarith only [norm_add_le (ε₀ + ε₂) (ε₀ * ε₂), norm_add_le ε₀ ε₂, norm_mul ε₀ ε₂]
          _ ≤ 8 * η + 4 * η + (8 * η) * (1 / 10) := by
              have hε₂_1 : ‖ε₂‖ ≤ 1 / 10 := by linarith only [hε₂_norm, hη_eps, hε_le1]
              gcongr
          _ ≤ 13 * η := by linarith only [hη_pos]
      gcongr
    have h4_div : ‖4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)‖ / Δ_r ≤ 13 * (η / (σ * M_c)) := by
      calc ‖4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)‖ / Δ_r
          ≤ 4 * r₀ * r₂ * (13 * η) / (4 * M_c * r₀ * r₂) := by
            refine div_le_div₀ (by positivity) h4_norm (by positivity) ?_
            have : 4 * M_c * r₀ * 1 * r₂ ≤ 4 * M_c * r₀ * r₁ * r₂ := by
              have : 0 ≤ 4 * M_c * r₀ * r₂ := by positivity
              nlinarith only [hr₁_gt1, this]
            linarith only [hΔ_ge_prod, this]
        _ = 13 * (η / M_c) := by field_simp [hr₀_pos.ne', hr₂_pos.ne', hMc_pos.ne']
        _ ≤ 13 * (η / (σ * M_c)) := by
            have h1 : η / M_c ≤ η / (σ * M_c) := by
              rw [div_le_div_iff₀ hMc_pos (mul_pos hσ_pos hMc_pos)]
              calc η * (σ * M_c) = (η * M_c) * σ := by ring
                _ ≤ (η * M_c) * 1 := mul_le_mul_of_nonneg_left (by linarith only [hσ_lt])
                    (mul_nonneg hη_pos.le hMc_pos.le)
                _ = η * M_c := by ring
            linarith only [h1]
    have h_alg : Δ_c - (Δ_r : ℂ) =
        2 * (D : ℂ) * δD + δD ^ 2 - (4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)) := by
      have hU : U 1 - U 0 - U 2 = (D : ℂ) + δD := by dsimp [δD]; ring
      dsimp [Δ_c, Δ_r]; rw [hU]; push_cast; ring
    rw [div_sub_one (Complex.ofReal_ne_zero.mpr hΔ_pos.ne'), norm_div, Complex.norm_real,
      Real.norm_of_nonneg hΔ_pos.le, h_alg]
    have htri : ‖2 * (D : ℂ) * δD + δD ^ 2 - (4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ))‖ ≤
        2 * D * ‖δD‖ + ‖δD‖ ^ 2 + ‖4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)‖ := by
      calc ‖2 * (D : ℂ) * δD + δD ^ 2 - (4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ))‖
          ≤ ‖2 * (D : ℂ) * δD + δD ^ 2‖ + ‖4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ ‖2 * (D : ℂ) * δD‖ + ‖δD ^ 2‖ + ‖4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)‖ := by
            linarith only [norm_add_le (2 * (D : ℂ) * δD) (δD ^ 2)]
        _ = 2 * D * ‖δD‖ + ‖δD‖ ^ 2 + ‖4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)‖ := by
            rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
              Real.norm_of_nonneg hD_pos.le, norm_pow]
    calc ‖2 * (D : ℂ) * δD + δD ^ 2 - (4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ))‖ / Δ_r
        ≤ 2 * (D * ‖δD‖ / Δ_r) + ‖δD‖ ^ 2 / Δ_r +
            ‖4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)‖ / Δ_r := by
          rw [show 2 * (D * ‖δD‖ / Δ_r) + ‖δD‖ ^ 2 / Δ_r +
              ‖4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)‖ / Δ_r =
              (2 * D * ‖δD‖ + ‖δD‖ ^ 2 + ‖4 * U 0 * U 2 - 4 * (r₀ : ℂ) * (r₂ : ℂ)‖) / Δ_r by ring]
          exact div_le_div_of_nonneg_right htri hΔ_pos.le
      _ ≤ 2 * (48 * (η / (σ * M_c))) + (η / (σ * M_c)) + 13 * (η / (σ * M_c)) := by gcongr
      _ = 110 * (η / (σ * M_c)) := by ring
  let z_disc : ℂ := (Δ_c / (Δ_r : ℂ)) / (1 + ε₀) ^ 2 - 1
  have hz_disc : ‖z_disc‖ ≤ 17 * ε / 1000 := by
    have h1_ge : 9 / 10 ≤ ‖1 + ε₀‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-ε₀)
      rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith only [this, hε₀_half]
    have hinv2_le : ‖((1 + ε₀) ^ 2)⁻¹‖ ≤ 5 / 4 := by
      rw [norm_inv, norm_pow]
      have hsq : 4 / 5 ≤ ‖1 + ε₀‖ ^ 2 := by nlinarith only [h1_ge]
      rw [inv_le_comm₀ (pow_pos (by linarith only [h1_ge]) 2) (by norm_num)]
      linarith only [hsq]
    have hinv2_sub : ‖(1 : ℂ) / (1 + ε₀) ^ 2 - 1‖ ≤ 3 * ε / 1000 := by
      have heq : (1 : ℂ) / (1 + ε₀) ^ 2 - 1 = -(ε₀ * (2 + ε₀)) / (1 + ε₀) ^ 2 := by
        field_simp [h1ε₀_ne]; ring
      rw [heq, norm_div, norm_neg, norm_mul, norm_pow]
      have h2e : ‖2 + ε₀‖ ≤ 21 / 10 := by
        calc ‖2 + ε₀‖ ≤ ‖(2 : ℂ)‖ + ‖ε₀‖ := norm_add_le _ _
          _ ≤ 2 + 1 / 10 := by rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith only [hε₀_half]
          _ = 21 / 10 := by norm_num
      have hsq : 81 / 100 ≤ ‖1 + ε₀‖ ^ 2 := by nlinarith only [h1_ge]
      calc ‖ε₀‖ * ‖2 + ε₀‖ / ‖1 + ε₀‖ ^ 2
          ≤ (8 * η) * (21 / 10) / (81 / 100) :=
            div_le_div₀ (by positivity) (mul_le_mul hε₀_norm h2e (norm_nonneg _) (by positivity))
              (by norm_num) hsq
        _ ≤ 21 * η := by nlinarith only [hη_pos]
        _ ≤ 3 * ε / 1000 := by linarith only [hη_eps, hε.1]
    have hdecomp : z_disc =
        (Δ_c / (Δ_r : ℂ) - 1) * ((1 + ε₀) ^ 2)⁻¹ + ((1 : ℂ) / (1 + ε₀) ^ 2 - 1) := by
      dsimp [z_disc]; ring
    calc ‖z_disc‖ ≤ ‖Δ_c / (Δ_r : ℂ) - 1‖ * ‖((1 + ε₀) ^ 2)⁻¹‖ + ‖(1 : ℂ) / (1 + ε₀) ^ 2 - 1‖ := by
          rw [hdecomp]; exact le_trans (norm_add_le _ _) (by rw [norm_mul])
      _ ≤ (110 * (η / (σ * M_c))) * (5 / 4) + 3 * ε / 1000 := by gcongr
      _ ≤ (110 * (ε / 10000)) * (5 / 4) + 3 * ε / 1000 := by gcongr
      _ ≤ 17 * ε / 1000 := by linarith only [hε.1]
  exact edgeDisc_case2C_quad_core hR hε hα_lo hα_ub hη_eps hζ_im hr₀_pos hr₂_pos hD_pos
    hΔ_pos hΔ_lt hε₀_norm hε₂_norm hδD_div_bd hU0_eq hU2_eq
    (by dsimp [δD]; ring) hz_disc

private lemma edgeDisc_case1_re_ge (S : EdgeDiscSetup) {u : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) 1)
    (hm_re : |((u + S.v_star) / (1 + starRingEnd ℂ S.v_star * u)).im| ≤ S.t_b) :
    (2 / 3) * Real.log (1 / (2 * S.t_b)) ≤ |(edgePsi S u).re| := by
  have hu_cb : u ∈ S.U_u := S.hcb_sub (Metric.sphere_subset_closedBall hu)
  have hu_norm : ‖u‖ = 1 := by simpa using hu
  set m := (u + S.v_star) / (1 + starRingEnd ℂ S.v_star * u)
  have hm_den : 1 + starRingEnd ℂ S.v_star * u ≠ 0 := S.hm_denom_ne u hu_cb
  have hm_norm : ‖m‖ = 1 := by
    have h1 := blaschke_norm_sq_identity S.v_star u
    rw [hu_norm, one_pow, sub_self, mul_zero] at h1
    have hsq : ‖m‖ ^ 2 = 1 := by
      dsimp [m]; rw [norm_div]
      have h1eq : ‖1 + starRingEnd ℂ S.v_star * u‖ ^ 2 = ‖u + S.v_star‖ ^ 2 := by
        linarith only [h1]
      have h_ne : ‖1 + starRingEnd ℂ S.v_star * u‖ ≠ 0 := (norm_pos_iff.mpr hm_den).ne'
      rw [div_pow, ← h1eq, div_self (pow_ne_zero 2 h_ne)]
    nlinarith only [hsq, norm_nonneg m]
  have hm_sq : m.re ^ 2 + m.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hm_norm, one_pow]
  have htb_pos : 0 < S.t_b := S.htb.1
  have htb_lt : S.t_b < 1 / 4 := S.htb.2
  have hm_re2 : 15 / 16 ≤ m.re ^ 2 := by
    have h_sq : m.im ^ 2 ≤ S.t_b ^ 2 := by
      rw [← sq_abs m.im]
      exact sq_le_sq' (by linarith only [hm_re, abs_nonneg m.im]) hm_re
    have htb_sq : S.t_b ^ 2 ≤ 1 / 16 := by nlinarith only [htb_pos, htb_lt]
    linarith only [hm_sq, h_sq, htb_sq]
  have hm_abs_ge : 3 / 4 ≤ |m.re| := by
    nlinarith only [hm_re2, abs_nonneg m.re, sq_abs m.re]
  have h1_sub : 1 - |m.re| ≤ S.t_b ^ 2 := by
    have heq : 1 - |m.re| = m.im ^ 2 / (1 + |m.re|) := by
      rw [eq_div_iff (by positivity : 0 < 1 + |m.re|).ne',
        show (1 - |m.re|) * (1 + |m.re|) = 1 - m.re ^ 2 by rw [← sq_abs m.re]; ring]
      linarith only [hm_sq]
    rw [heq]
    have hm_im2 : m.im ^ 2 ≤ S.t_b ^ 2 := by
      rw [← sq_abs m.im]
      exact sq_le_sq' (by linarith only [hm_re, abs_nonneg m.im]) hm_re
    calc m.im ^ 2 / (1 + |m.re|) ≤ S.t_b ^ 2 / 1 :=
          div_le_div₀ (sq_nonneg _) hm_im2 one_pos (by linarith only [abs_nonneg m.re])
      _ = S.t_b ^ 2 := div_one _
  have hsmall_bd : (1 - S.r * |m.re|) ^ 2 + (S.r * m.im) ^ 2 ≤ (2 * S.t_b) ^ 2 := by
    have h_a : 0 ≤ 1 - S.r * |m.re| := by
      have : |m.re| ≤ 1 := by nlinarith only [hm_sq, sq_nonneg m.im, sq_abs m.re]
      nlinarith only [S.hr_lt, S.hr_pos, this, abs_nonneg m.re]
    have h_a_le : 1 - S.r * |m.re| ≤ 2 * S.t_b ^ 2 := by
      have htb4 : S.t_b ^ 4 ≤ S.t_b ^ 2 := by
        have htb2 : S.t_b ^ 2 ≤ 1 := by nlinarith only [htb_pos, htb_lt]
        have : S.t_b ^ 4 = S.t_b ^ 2 * S.t_b ^ 2 := by ring
        nlinarith only [this, htb2, sq_nonneg S.t_b]
      have hsr : S.r * (1 - |m.re|) ≤ S.t_b ^ 2 := by
        nlinarith only [S.hr_lt, S.hr_pos, h1_sub, sq_nonneg S.t_b]
      calc 1 - S.r * |m.re| = (1 - S.r) + S.r * (1 - |m.re|) := by ring
        _ = S.t_b ^ 4 + S.r * (1 - |m.re|) := by rw [S.hr_eq]; ring
        _ ≤ S.t_b ^ 2 + S.t_b ^ 2 := add_le_add htb4 hsr
        _ = 2 * S.t_b ^ 2 := by ring
    have h_b2 : (S.r * m.im) ^ 2 ≤ S.t_b ^ 2 := by
      have hm_im2 : m.im ^ 2 ≤ S.t_b ^ 2 := by
        rw [← sq_abs m.im]
        exact sq_le_sq' (by linarith only [hm_re, abs_nonneg m.im]) hm_re
      have hsr2 : S.r ^ 2 ≤ 1 := by nlinarith only [S.hr_lt, S.hr_pos]
      calc (S.r * m.im) ^ 2 = S.r ^ 2 * m.im ^ 2 := by ring
        _ ≤ 1 * S.t_b ^ 2 := mul_le_mul hsr2 hm_im2 (sq_nonneg _) (by norm_num)
        _ = S.t_b ^ 2 := one_mul _
    have ha_sq : (1 - S.r * |m.re|) ^ 2 ≤ (2 * S.t_b ^ 2) ^ 2 :=
      sq_le_sq' (by linarith only [h_a, h_a_le, sq_nonneg S.t_b]) h_a_le
    have h4_le : 4 * S.t_b ^ 4 ≤ 3 * S.t_b ^ 2 := by
      have htb2 : S.t_b ^ 2 ≤ 1 / 16 := by nlinarith only [htb_pos, htb_lt]
      have : S.t_b ^ 4 = S.t_b ^ 2 * S.t_b ^ 2 := by ring
      nlinarith only [this, htb2, sq_nonneg S.t_b]
    calc (1 - S.r * |m.re|) ^ 2 + (S.r * m.im) ^ 2
        ≤ (2 * S.t_b ^ 2) ^ 2 + S.t_b ^ 2 := add_le_add ha_sq h_b2
      _ = 4 * S.t_b ^ 4 + S.t_b ^ 2 := by ring
      _ ≤ 3 * S.t_b ^ 2 + S.t_b ^ 2 := by linarith only [h4_le]
      _ = (2 * S.t_b) ^ 2 := by ring
  have hbig_ge : 1 ≤ (1 + S.r * |m.re|) ^ 2 + (S.r * m.im) ^ 2 := by
    have : 0 ≤ S.r * |m.re| := mul_nonneg (by linarith only [S.hr_pos]) (abs_nonneg m.re)
    nlinarith only [this, sq_nonneg (S.r * m.im)]
  set ξ := (1 + (S.r : ℂ) * m) / (1 - (S.r : ℂ) * m)
  have hrm_lt : ‖(S.r : ℂ) * m‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [S.hr_pos]), hm_norm,
      mul_one]
    exact S.hr_lt
  have hξ_ne : ξ ≠ 0 := by
    have h : 0 < ξ.re := cayley_inv_re_pos hrm_lt
    intro heq; rw [heq] at h; simp at h
  have hψ_re : (edgePsi S u).re = (2 * S.φ_max / Real.pi) * Real.log ‖ξ‖ := by
    dsimp [edgePsi]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.log_re]
  have hrm_re : ((S.r : ℂ) * m).re = S.r * m.re := by simp [Complex.mul_re]
  have hrm_im : ((S.r : ℂ) * m).im = S.r * m.im := by simp [Complex.mul_im]
  have hlog_ge : Real.log (1 / (2 * S.t_b)) ≤ |Real.log ‖ξ‖| := by
    rcases le_total 0 m.re with hm_nn | hm_np
    · have habs : |m.re| = m.re := abs_of_nonneg hm_nn
      have hnum : 1 ≤ ‖1 + (S.r : ℂ) * m‖ := by
        rw [← sq_le_sq₀ one_pos.le (norm_nonneg _), one_pow, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hrm_re, hrm_im,
          zero_add]
        have : 1 ≤ (1 + S.r * m.re) ^ 2 + (S.r * m.im) ^ 2 := by rw [← habs]; exact hbig_ge
        linarith only [this, show (1 + S.r * m.re) * (1 + S.r * m.re) +
          S.r * m.im * (S.r * m.im) = (1 + S.r * m.re) ^ 2 + (S.r * m.im) ^ 2 by ring]
      have hden : ‖1 - (S.r : ℂ) * m‖ ≤ 2 * S.t_b := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by linarith only [htb_pos]), Complex.sq_norm,
          Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hrm_re, hrm_im,
          zero_sub]
        have : (1 - S.r * m.re) ^ 2 + (S.r * m.im) ^ 2 ≤ (2 * S.t_b) ^ 2 := by
          rw [← habs]; exact hsmall_bd
        linarith only [this, show (1 - S.r * m.re) * (1 - S.r * m.re) +
          (-(S.r * m.im)) * (-(S.r * m.im)) = (1 - S.r * m.re) ^ 2 + (S.r * m.im) ^ 2 by ring]
      have hden_pos : 0 < ‖1 - (S.r : ℂ) * m‖ := by
        have := norm_sub_norm_le (1 : ℂ) ((S.r : ℂ) * m)
        rw [norm_one] at this; linarith only [this, hrm_lt]
      have hξ_ge : 1 / (2 * S.t_b) ≤ ‖ξ‖ := by
        dsimp [ξ]; rw [norm_div]
        exact div_le_div₀ (norm_nonneg _) hnum hden_pos hden
      have hlog : Real.log (1 / (2 * S.t_b)) ≤ Real.log ‖ξ‖ :=
        Real.log_le_log (by positivity) hξ_ge
      exact le_trans hlog (le_abs_self _)
    · have habs : |m.re| = -m.re := abs_of_nonpos hm_np
      have hnum : ‖1 + (S.r : ℂ) * m‖ ≤ 2 * S.t_b := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by linarith only [htb_pos]), Complex.sq_norm,
          Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hrm_re, hrm_im,
          zero_add]
        have : (1 - S.r * (-m.re)) ^ 2 + (S.r * m.im) ^ 2 ≤ (2 * S.t_b) ^ 2 := by
          rw [← habs]; exact hsmall_bd
        linarith only [this, show (1 + S.r * m.re) * (1 + S.r * m.re) +
          S.r * m.im * (S.r * m.im) = (1 - S.r * (-m.re)) ^ 2 + (S.r * m.im) ^ 2 by ring]
      have hden : 1 ≤ ‖1 - (S.r : ℂ) * m‖ := by
        rw [← sq_le_sq₀ one_pos.le (norm_nonneg _), one_pow, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hrm_re, hrm_im,
          zero_sub]
        have : 1 ≤ (1 + S.r * (-m.re)) ^ 2 + (S.r * m.im) ^ 2 := by rw [← habs]; exact hbig_ge
        linarith only [this, show (1 - S.r * m.re) * (1 - S.r * m.re) +
          (-(S.r * m.im)) * (-(S.r * m.im)) = (1 + S.r * (-m.re)) ^ 2 + (S.r * m.im) ^ 2 by ring]
      have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
      have hξ_le : ‖ξ‖ ≤ 2 * S.t_b := by
        dsimp [ξ]; rw [norm_div]
        exact le_trans (div_le_div_of_nonneg_left (norm_nonneg _) one_pos hden)
          (by simpa using hnum)
      have hlog : Real.log (1 / (2 * S.t_b)) ≤ -Real.log ‖ξ‖ := by
        rw [Real.log_div one_pos.ne' (by linarith only [htb_pos] : 2 * S.t_b ≠ 0), Real.log_one,
          zero_sub]
        exact neg_le_neg (Real.log_le_log hξ_pos hξ_le)
      exact le_trans hlog (neg_le_abs _)
  have hc_ge : 2 / 3 ≤ 2 * S.φ_max / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith only [S.hφ_lo]
  have hlog_pos : 0 ≤ Real.log (1 / (2 * S.t_b)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith only [htb_lt]))
  rw [hψ_re, abs_mul, abs_of_pos (by linarith only [hc_ge] : 0 < 2 * S.φ_max / Real.pi)]
  exact mul_le_mul hc_ge hlog_ge hlog_pos (by linarith only [hc_ge])

private lemma edgeDisc_sphere_mem_D_dom {R₀ ε c M η : ℝ} (hR : 0 < R₀)
    (hε : ε ∈ Ioo 0 (Real.pi / 4)) (hc : c < 0) (hM : 0 ≤ M)
    (hη_pos : 0 < η) (hη_ub : η ≤ eta1 ε c M)
    {ζ_star : Fin 3 → ℂ} (hζ_im : ∀ k : Fin 3, (ζ_star k).im ∈ Ioo 0 Real.pi)
    (hζ2_im : (ζ_star 2).im = Real.pi - η) (hζ2_re : |(ζ_star 2).re| ≤ M)
    (S : EdgeDiscSetup)
    (hxm : S.x_mid = (c - (ζ_star 2).re) / 2)
    (hδη : S.δ ≤ η / 2)
    (hφ_eq : S.φ_max = (Real.pi - η) / 2 - S.δ)
    (hpi_tb3 : Real.pi * S.t_b ^ 3 < S.δ / 2)
    (hKL : (2 / 3) * Real.log (1 / (2 * S.t_b)) ≥
      |S.x_mid| + 3 * M + |Real.log (min S.δ (min η ε))| + 20) :
    ∀ s ∈ Icc (0 : ℝ) (Real.pi / 3), ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      rotShift3 s (mobiusW R₀ ε (edgeZeta S η (ζ_star 2) u)) ∈ D_dom := by
  intro s hs u hu
  rw [mobiusW_rotShift3]
  set α := ε + s
  have hα_lo : ε ≤ α := by linarith only [hs.1]
  have hα_ub : α ≤ 7 * Real.pi / 12 := by linarith only [hs.2, hε.2]
  have hKc_pos : 0 < Real.exp (-c) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith only [hc]))
  have hMc_le1 : min 1 (Real.exp (-c) - 1) ≤ 1 := min_le_left _ _
  have hσ_pos : 0 < sigmaPole ε := Real.exp_pos _
  have hσ_lt : sigmaPole ε < 1 / 2 := sigmaPole_lt_half hε
  have h1eM : 1 ≤ 1 + Real.exp M := by linarith only [Real.exp_pos M]
  have hη_ub' : η ≤ ε * sigmaPole ε * min 1 (Real.exp (-c) - 1) / 10000 := by
    have h1 : eta1 ε c M ≤
        ε * sigmaPole ε * min 1 (Real.exp (-c) - 1) / (10000 * (1 + Real.exp M)) := by
      dsimp [eta1]; exact min_le_right _ _
    have hnum_nn : 0 ≤ ε * sigmaPole ε * min 1 (Real.exp (-c) - 1) :=
      mul_nonneg (mul_nonneg hε.1.le hσ_pos.le) (lt_min one_pos hKc_pos).le
    have h2 : ε * sigmaPole ε * min 1 (Real.exp (-c) - 1) / (10000 * (1 + Real.exp M)) ≤
        ε * sigmaPole ε * min 1 (Real.exp (-c) - 1) / 10000 :=
      div_le_div_of_nonneg_left hnum_nn (by norm_num) (by linarith only [h1eM])
    linarith only [hη_ub, h1, h2]
  have hη_sig : η ≤ ε * sigmaPole ε / 10000 := by
    have h1 : ε * sigmaPole ε * min 1 (Real.exp (-c) - 1) / 10000 ≤ ε * sigmaPole ε / 10000 := by
      have h_nn : 0 ≤ ε * sigmaPole ε := mul_nonneg hε.1.le hσ_pos.le
      nlinarith only [hMc_le1, h_nn]
    linarith only [hη_ub', h1]
  have hη_eps : η ≤ ε / 1000 := by
    have : ε * sigmaPole ε / 10000 ≤ ε / 1000 := by nlinarith only [hσ_lt, hε.1]
    linarith only [hη_sig, this]
  have hη_lt : η < 1 / 100 := by
    have h1 : ε < 1 := by linarith only [hε.2, Real.pi_lt_four]
    linarith only [hη_eps, h1]
  set ζ := edgeZeta S η (ζ_star 2) u
  have hu_cb : u ∈ S.U_u := S.hcb_sub (Metric.sphere_subset_closedBall hu)
  have hζ_im' : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi :=
    edgeZeta_im_mem S hη_pos hφ_eq (hζ_im 2) hu_cb
  have hζ_sum : ∑ k : Fin 3, ζ k = (c : ℂ) + 2 * Real.pi * Complex.I :=
    edgeZeta_sum S hxm hζ2_im u
  have hψ_bd := abs_lt.mp (edgePsi_im_abs_lt S hu_cb)
  have hζ0_im_strip : (ζ 0).im ∈ Ioo (η + S.δ) (Real.pi - S.δ) := by
    have him : (ζ 0).im = (Real.pi + η) / 2 + (edgePsi S u).im := by
      dsimp [ζ, edgeZeta]; simp [Complex.add_im, Complex.mul_im]
    rw [him]
    exact ⟨by linarith only [hψ_bd.1, hφ_eq], by linarith only [hψ_bd.2, hφ_eq]⟩
  have hζ1_im_strip : (ζ 1).im ∈ Ioo (η + S.δ) (Real.pi - S.δ) := by
    have him : (ζ 1).im = (Real.pi + η) / 2 - (edgePsi S u).im := by
      dsimp [ζ, edgeZeta]; simp [Complex.add_im, Complex.mul_im]
    rw [him]
    exact ⟨by linarith only [hψ_bd.2, hφ_eq], by linarith only [hψ_bd.1, hφ_eq]⟩
  have hζ0_re_eq : (ζ 0).re = S.x_mid + (edgePsi S u).re := by
    dsimp [ζ, edgeZeta]; simp [Complex.add_re]
  have hζ1_re_eq : (ζ 1).re = S.x_mid - (edgePsi S u).re := by
    dsimp [ζ, edgeZeta]; simp [Complex.add_re]
  have hζ2_im' : (ζ 2).im = Real.pi - η := hζ2_im
  have hζ2_re' : |(ζ 2).re| ≤ M := hζ2_re
  set m := (u + S.v_star) / (1 + starRingEnd ℂ S.v_star * u)
  by_cases hm_le : |m.im| ≤ S.t_b
  · have hpsi_re : |S.x_mid| + 3 * M + |Real.log (min S.δ (min η ε))| + 20 ≤ |(edgePsi S u).re| :=
      le_trans hKL (edgeDisc_case1_re_ge S hu hm_le)
    set L_x := 3 * M + |Real.log (min S.δ (min η ε))| + 20
    rcases le_total 0 (edgePsi S u).re with h_nn | h_np
    · rw [abs_of_nonneg h_nn] at hpsi_re
      exact edgeDisc_case1_core hR hα_lo hα_ub hε.1 hM hη_pos hη_lt hη_eps S.hδ_pos (le_refl L_x)
        (by rw [hζ0_re_eq]; linarith only [hpsi_re, neg_abs_le S.x_mid])
        (by rw [hζ1_re_eq]; linarith only [hpsi_re, le_abs_self S.x_mid])
        (hζ_im' 0) hζ1_im_strip hζ2_im' hζ2_re'
    · rw [abs_of_nonpos h_np] at hpsi_re
      let σp := Equiv.swap (0 : Fin 3) 1
      let ζ' : Fin 3 → ℂ := fun k => ζ (σp k)
      have h_perm : mobiusW R₀ α ζ = permInv3 (permFor σp) (mobiusW R₀ α ζ') := by
        rw [mobiusW_perm]
        ext k; congr 1
        have hp : permInv3Equiv (permFor σp) = σp := Classical.choose_spec (permInv3Equiv_surj σp)
        rw [hp]; simp [ζ', σp]
      rw [h_perm]
      refine D_dom_perm_invariant (permFor σp) ?_
      have h0' : ζ' 0 = ζ 1 := by simp [ζ', σp]
      have h1' : ζ' 1 = ζ 0 := by simp [ζ', σp]
      have h2' : ζ' 2 = ζ 2 := by
        change ζ (Equiv.swap (0 : Fin 3) 1 2) = ζ 2
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by norm_num))
          (Fin.ne_of_val_ne (by norm_num))]
      exact edgeDisc_case1_core hR hα_lo hα_ub hε.1 hM hη_pos hη_lt hη_eps S.hδ_pos (le_refl L_x)
        (by rw [h0', hζ1_re_eq]; linarith only [hpsi_re, neg_abs_le S.x_mid])
        (by rw [h1', hζ0_re_eq]; linarith only [hpsi_re, le_abs_self S.x_mid])
        (by rw [h0']; exact hζ_im' 1) (by rw [h1']; exact hζ0_im_strip)
        (by rw [h2']; exact hζ2_im') (by rw [h2']; exact hζ2_re')
  · push Not at hm_le
    have him_gt := edgeDisc_case2_im_bound S hu hm_le hpi_tb3
    have h_case_dir : ∀ (ξ : Fin 3 → ℂ),
        (∀ k : Fin 3, (ξ k).im ∈ Ioo 0 Real.pi) →
        (ξ 0).im ∈ Ioo (Real.pi - 2 * η) Real.pi →
        (ξ 1).im ∈ Ioo 0 (3 * η) →
        (ξ 2).im = Real.pi - η →
        (ξ 2).im ∈ Ioo (Real.pi - 2 * η) Real.pi →
        |(ξ 2).re| ≤ M →
        ∑ k : Fin 3, ξ k = (c : ℂ) + 2 * Real.pi * Complex.I →
        mobiusW R₀ α ξ ∈ D_dom := fun ξ hξ_im hξ0 hξ1 hξ2 hξ2_top hξ2_re hξ_sum => by
      by_cases hA : (ξ 1).re < -sigmaPole ε
      · exact edgeDisc_case2A_mem_D_dom hR hε hα_lo hα_ub hη_lt hη_sig hξ_im hξ1.2 hA
      · by_cases hB : |(ξ 1).re| ≤ sigmaPole ε
        · exact edgeDisc_case2B_mem_D_dom hR hε hα_lo hα_ub hη_lt hη_sig hξ_im
            (by linarith only [hξ0.1, hη_lt, Real.pi_gt_three])
            (by linarith only [hξ2_top.1, hη_lt, Real.pi_gt_three]) hξ1.2 hB
        · push Not at hA hB
          have hC : sigmaPole ε ≤ (ξ 1).re := by
            rcases le_or_gt 0 (ξ 1).re with h | h
            · linarith only [abs_of_nonneg h, hB]
            · linarith only [abs_of_neg h, hA, hB]
          exact edgeDisc_case2C_mem_D_dom hR hε hα_lo hα_ub hc hη_pos hη_lt hη_ub' hξ_im hξ0 hξ1
            hξ2 hξ_sum hC
    have hζ2_top : (ζ 2).im ∈ Ioo (Real.pi - 2 * η) Real.pi := by
      rw [hζ2_im']; exact ⟨by linarith only [hη_pos], by linarith only [hη_pos]⟩
    rcases le_total 0 (edgePsi S u).im with him_nn | him_np
    · rw [abs_of_nonneg him_nn] at him_gt
      have h0_top : (ζ 0).im ∈ Ioo (Real.pi - 2 * η) Real.pi := by
        have him : (ζ 0).im = (Real.pi + η) / 2 + (edgePsi S u).im := by
          dsimp [ζ, edgeZeta]; simp [Complex.add_im, Complex.mul_im]
        rw [him]
        exact ⟨by linarith only [him_gt, hφ_eq, hδη, hη_pos],
          by linarith only [hψ_bd.2, hφ_eq, S.hδ_pos]⟩
      have h1_bot : (ζ 1).im ∈ Ioo 0 (3 * η) := by
        have him : (ζ 1).im = (Real.pi + η) / 2 - (edgePsi S u).im := by
          dsimp [ζ, edgeZeta]; simp [Complex.add_im, Complex.mul_im]
        rw [him]
        exact ⟨by linarith only [hψ_bd.2, hφ_eq, hη_pos, S.hδ_pos],
          by linarith only [him_gt, hφ_eq, hδη, hη_pos]⟩
      exact h_case_dir ζ hζ_im' h0_top h1_bot hζ2_im' hζ2_top hζ2_re' hζ_sum
    · rw [abs_of_nonpos him_np] at him_gt
      let σp := Equiv.swap (0 : Fin 3) 1
      let ζ' : Fin 3 → ℂ := fun k => ζ (σp k)
      have h_perm : mobiusW R₀ α ζ = permInv3 (permFor σp) (mobiusW R₀ α ζ') := by
        rw [mobiusW_perm]
        ext k; congr 1
        have hp : permInv3Equiv (permFor σp) = σp := Classical.choose_spec (permInv3Equiv_surj σp)
        rw [hp]; simp [ζ', σp]
      rw [h_perm]
      refine D_dom_perm_invariant (permFor σp) ?_
      have h0' : ζ' 0 = ζ 1 := by simp [ζ', σp]
      have h1' : ζ' 1 = ζ 0 := by simp [ζ', σp]
      have h2' : ζ' 2 = ζ 2 := by
        change ζ (Equiv.swap (0 : Fin 3) 1 2) = ζ 2
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by norm_num))
          (Fin.ne_of_val_ne (by norm_num))]
      have h0_top : (ζ' 0).im ∈ Ioo (Real.pi - 2 * η) Real.pi := by
        rw [h0']
        have him : (ζ 1).im = (Real.pi + η) / 2 - (edgePsi S u).im := by
          dsimp [ζ, edgeZeta]; simp [Complex.add_im, Complex.mul_im]
        rw [him]
        exact ⟨by linarith only [him_gt, hφ_eq, hδη, hη_pos],
          by linarith only [hψ_bd.1, hφ_eq, S.hδ_pos]⟩
      have h1_bot : (ζ' 1).im ∈ Ioo 0 (3 * η) := by
        rw [h1']
        have him : (ζ 0).im = (Real.pi + η) / 2 + (edgePsi S u).im := by
          dsimp [ζ, edgeZeta]; simp [Complex.add_im, Complex.mul_im]
        rw [him]
        exact ⟨by linarith only [hψ_bd.1, hφ_eq, hη_pos, S.hδ_pos],
          by linarith only [him_gt, hφ_eq, hδη, hη_pos]⟩
      have hsum' : ∑ k : Fin 3, ζ' k = (c : ℂ) + 2 * Real.pi * Complex.I := by
        rw [Fin.sum_univ_three, h0', h1', h2']
        rw [Fin.sum_univ_three] at hζ_sum
        linear_combination hζ_sum
      exact h_case_dir ζ'
        (fun k => by fin_cases k <;> [exact h0' ▸ hζ_im' 1; exact h1' ▸ hζ_im' 0;
          exact h2' ▸ hζ_im' 2])
        h0_top h1_bot (by rw [h2']; exact hζ2_im') (by rw [h2']; exact hζ2_top)
        (by rw [h2']; exact hζ2_re') hsum'

private lemma mobiusW_mem_O_ppp_of_sum_cutArg {R₀ ε c : ℝ} (hR : 0 < R₀)
    (hε : ε ∈ Ioo 0 (Real.pi / 4)) (hc : c < 0)
    {ζ : Fin 3 → ℂ} (hζ : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi)
    (hsum : ∑ k : Fin 3, ζ k = (c : ℂ) + 2 * Real.pi * Complex.I)
    (hcut : 2 * Real.pi ≤ ∑ k : Fin 3, cutArg (mobiusW R₀ ε ζ k)) :
    mobiusW R₀ ε ζ ∈ O_ppp_KW58 := by
  have hO0 := (mobiusW_mem_O_ppp_KW58 hR hc hζ hsum).1
  have hca0 := fun k => (mobiusW_cutArg_mem hR hζ k).1
  have hnr0 := fun k => (mobiusW_cutArg_mem hR hζ k).2.2
  have h_gt_eps : ∀ k : Fin 3, ε < cutArg (mobiusW R₀ 0 ζ k) := by
    intro k₀
    by_contra h_le
    push Not at h_le
    have h_rot_eq : mobiusW R₀ ε ζ = rotShift3 ε (mobiusW R₀ 0 ζ) := by
      rw [mobiusW_rotShift3, zero_add]
    have h_ca : ∀ k : Fin 3, cutArg (mobiusW R₀ ε ζ k) = cutArg (mobiusW R₀ 0 ζ k) - ε :=
      fun k => by
        rw [h_rot_eq]
        exact (rotShift3_cutArg (hnr0 k)
          ⟨by linarith only [(hca0 k).1, hε.2, Real.pi_pos],
            by linarith only [(hca0 k).2, hε.1]⟩).2
    have hk0_np : cutArg (mobiusW R₀ ε ζ k₀) ≤ 0 := by rw [h_ca k₀]; linarith only [h_le]
    have h_other : ∀ k : Fin 3, cutArg (mobiusW R₀ ε ζ k) < Real.pi - ε := fun k => by
      rw [h_ca k]; linarith only [(hca0 k).2]
    have hsplit : ∑ k : Fin 3, cutArg (mobiusW R₀ ε ζ k) =
        cutArg (mobiusW R₀ ε ζ k₀) +
          ∑ k ∈ Finset.univ.erase k₀, cutArg (mobiusW R₀ ε ζ k) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)).symm
    have hcard : (Finset.univ.erase k₀ : Finset (Fin 3)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_fin]
    have herase : ∑ k ∈ Finset.univ.erase k₀, cutArg (mobiusW R₀ ε ζ k) < 2 * (Real.pi - ε) := by
      have hne : (Finset.univ.erase k₀ : Finset (Fin 3)).Nonempty := by
        rw [← Finset.card_pos, hcard]; norm_num
      calc ∑ k ∈ Finset.univ.erase k₀, cutArg (mobiusW R₀ ε ζ k)
          < ∑ _k ∈ Finset.univ.erase k₀, (Real.pi - ε) :=
            Finset.sum_lt_sum (fun k _ => (h_other k).le)
              (let ⟨j, hj⟩ := hne; ⟨j, hj, h_other j⟩)
        _ = 2 * (Real.pi - ε) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    linarith only [hcut, hsplit, hk0_np, herase, hε.1]
  have hrot_eq : mobiusW R₀ ε ζ = rotShift3 ε (mobiusW R₀ 0 ζ) := by
    rw [mobiusW_rotShift3, zero_add]
  rw [hrot_eq]
  rcases rotShift3_maps_O_ppp_KW58_strong hε.1.le (by linarith only [hε.2, Real.pi_pos]) hO0 with
    ⟨k, hk, _⟩ | ⟨_, hO⟩
  · exfalso
    have hcut0 : mobiusW R₀ 0 ζ ∈ invariantCutDomain3 := hO0.1.1
    have hstrip : invLogMap3 (mobiusW R₀ 0 ζ) ∈ TubeDomain logStripBase3 := fun i => by
      have hca := cutArg_O_ppp_KW58_mem_Ioo hO0 i
      dsimp [cutArg] at hca
      dsimp [invLogMap3, TubeDomain, logStripBase3]
      rw [Complex.log_im]
      exact abs_lt.mpr ⟨by linarith only [hca.1, Real.pi_pos], hca.2⟩
    have heq : (invLogMap3 (mobiusW R₀ 0 ζ) k).im = cutArg (mobiusW R₀ 0 ζ k) := by
      rw [← cutArg_invExpMap3 hstrip k, invExpMap3_invLogMap3 hcut0]
    linarith only [hk, heq, h_gt_eps k]
  · exact hO

private structure EdgeTarget where
  R₀ : ℝ
  ε : ℝ
  c : ℝ
  M : ℝ
  η : ℝ
  ζ_star : Fin 3 → ℂ
  j_edge : Fin 3
  hR₀ : 0 < R₀
  hε : ε ∈ Ioo 0 (Real.pi / 4)
  hc : c < 0
  hM : 0 ≤ M
  hη_pos : 0 < η
  hη_ub : η ≤ eta1 ε c M
  hζ_im : ∀ k : Fin 3, (ζ_star k).im ∈ Ioo 0 Real.pi
  hζ_j : (ζ_star j_edge).im = Real.pi - η
  hζ_re : |(ζ_star j_edge).re| ≤ M
  hsum : ∑ k : Fin 3, ζ_star k = (c : ℂ) + 2 * Real.pi * Complex.I
  h_sum_cut : 2 * Real.pi ≤ ∑ k : Fin 3, cutArg (mobiusW R₀ ε ζ_star k)

private lemma invExpMap3_ballX_perm_invariant (σ : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ invExpMap3 '' TubeDomain ballXBase3) :
    permInv3 σ W ∈ invExpMap3 '' TubeDomain ballXBase3 := by
  rw [invExpMap3_ballX_eq_cutArg] at hW ⊢
  rcases hW with ⟨hnr, hlt, hsum⟩
  let q := permInv3Equiv σ
  have hperm : ∀ k : Fin 3, permInv3 σ W k = W (q k) := fun k => permInv3_eq_comp σ W k
  refine ⟨fun k => by rw [hperm k]; exact hnr (q k),
    fun k => by dsimp only; rw [hperm k]; exact hlt (q k), ?_⟩
  have h1 : |cutArg (W (q 0))| + |cutArg (W (q 1))| + |cutArg (W (q 2))| =
      ∑ k : Fin 3, |cutArg (W (q k))| := by simp [Fin.sum_univ_three, add_assoc]
  have h2 : |cutArg (W 0)| + |cutArg (W 1)| + |cutArg (W 2)| =
      ∑ k : Fin 3, |cutArg (W k)| := by simp [Fin.sum_univ_three, add_assoc]
  dsimp only
  rw [hperm 0, hperm 1, hperm 2, h1, Equiv.sum_comp q (fun k => |cutArg (W k)|), ← h2]
  exact hsum

private noncomputable def edgeSpec (T : EdgeTarget) : RotShiftDiscSpec D_dom :=
  let πj : Equiv.Perm (Fin 3) := Equiv.swap T.j_edge 2
  let ζ'_star : Fin 3 → ℂ := fun k => T.ζ_star (πj k)
  let hζ'_im : ∀ k : Fin 3, (ζ'_star k).im ∈ Ioo 0 Real.pi := fun k => T.hζ_im (πj k)
  let hζ'2_im : (ζ'_star 2).im = Real.pi - T.η := by
    change (T.ζ_star (Equiv.swap T.j_edge 2 2)).im = Real.pi - T.η
    rw [Equiv.swap_apply_right]; exact T.hζ_j
  let hζ'2_re : |(ζ'_star 2).re| ≤ T.M := by
    change |(T.ζ_star (Equiv.swap T.j_edge 2 2)).re| ≤ T.M
    rw [Equiv.swap_apply_right]; exact T.hζ_re
  let hsum' : ∑ k : Fin 3, ζ'_star k = (T.c : ℂ) + 2 * Real.pi * Complex.I := by
    rw [← T.hsum]
    exact Equiv.sum_comp πj T.ζ_star
  let hη_lt : T.η < 1 / 100 := by
    have h1 : eta1 T.ε T.c T.M ≤
        T.ε * sigmaPole T.ε * min 1 (Real.exp (-T.c) - 1) / (10000 * (1 + Real.exp T.M)) := by
      dsimp [eta1]; exact min_le_right _ _
    have hKc_pos : 0 < Real.exp (-T.c) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith only [T.hc]))
    have hσ_lt : sigmaPole T.ε < 1 / 2 := sigmaPole_lt_half T.hε
    have h2 : T.ε * sigmaPole T.ε * min 1 (Real.exp (-T.c) - 1) / (10000 * (1 + Real.exp T.M)) ≤
        T.ε * sigmaPole T.ε * 1 / 10000 := by
      refine div_le_div₀ (mul_nonneg (mul_nonneg T.hε.1.le (Real.exp_pos _).le) zero_le_one)
        ?_ (by norm_num) ?_
      · have : 0 ≤ T.ε * sigmaPole T.ε := mul_nonneg T.hε.1.le (Real.exp_pos _).le
        nlinarith only [min_le_left (1 : ℝ) (Real.exp (-T.c) - 1), this]
      · have : 0 < Real.exp T.M := Real.exp_pos _
        linarith only [this]
    have h3 : T.ε * sigmaPole T.ε * 1 / 10000 < 1 / 100 := by
      have : T.ε < 1 := by linarith only [T.hε.2, Real.pi_lt_four]
      nlinarith only [this, hσ_lt, T.hε.1]
    linarith only [T.hη_ub, h1, h2, h3]
  let setup := mkEdgeDiscSetup T.hη_pos hη_lt T.ε hζ'_im hζ'2_im hsum'
  let S := setup.1
  let hS := setup.2
  let σ := permFor πj
  have hσ_eq : permInv3Equiv σ = πj := Classical.choose_spec (permInv3Equiv_surj πj)
  {
    W_star := mobiusW T.R₀ T.ε T.ζ_star
    hW_star_O := mobiusW_mem_O_ppp_of_sum_cutArg T.hR₀ T.hε T.hc T.hζ_im T.hsum T.h_sum_cut
    hW_star_sum := T.h_sum_cut
    U_u := S.U_u
    hUu_open := S.hUu_open
    hcb_sub := S.hcb_sub
    W_disc := fun u => permInv3 σ (mobiusW T.R₀ T.ε (edgeZeta S T.η (ζ'_star 2) u))
    hW_disc_cd := by
      have hcd := contDiffOn_edgeDiscW S T.R₀ T.ε T.η T.hη_pos hS.2.2.1 (hζ'_im 2)
      rw [contDiffOn_pi] at hcd ⊢
      intro k
      have hk := hcd (permInv3Equiv σ k)
      simpa only [permInv3_eq_comp] using hk
    hW_disc0 := by
      have hζ0 : edgeZeta S T.η (ζ'_star 2) 0 = ζ'_star := by
        ext k
        fin_cases k
        · change S.x_mid + Complex.I * (((Real.pi + T.η) / 2 : ℝ) : ℂ) + edgePsi S 0 = ζ'_star 0
          simpa [edgePsi] using hS.2.2.2.2.2.2.1
        · change S.x_mid + Complex.I * (((Real.pi + T.η) / 2 : ℝ) : ℂ) - edgePsi S 0 = ζ'_star 1
          simpa [edgePsi] using hS.2.2.2.2.2.2.2
        · rfl
      rw [hζ0, mobiusW_perm]
      ext k; congr 1
      rw [hσ_eq]; simp [ζ'_star, πj]
    h_sphere := fun s hs u hu => by
      have hrot_perm : ∀ W : Fin 3 → ℂ, rotShift3 s (permInv3 σ W) = permInv3 σ (rotShift3 s W) :=
        fun W => by ext k; simp only [rotShift3, permInv3_eq_comp]
      rw [hrot_perm]
      refine D_dom_perm_invariant σ ?_
      exact edgeDisc_sphere_mem_D_dom T.hR₀ T.hε T.hc T.hM T.hη_pos T.hη_ub hζ'_im hζ'2_im
        hζ'2_re S hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1
        (le_trans hS.2.2.2.2.2.1.le (le_refl _)) s hs u hu
    h_closed := fun u hu => by
      have hrot_perm : ∀ W : Fin 3 → ℂ,
          rotShift3 (Real.pi / 3) (permInv3 σ W) = permInv3 σ (rotShift3 (Real.pi / 3) W) :=
        fun W => by ext k; simp only [rotShift3, permInv3_eq_comp]
      rw [hrot_perm, mobiusW_rotShift3]
      refine invExpMap3_ballX_perm_invariant σ ?_
      exact mobiusW_pi_div_three_mem_ballX T.hR₀ T.hε
        (edgeZeta_im_mem S T.hη_pos hS.2.2.1 (hζ'_im 2) (S.hcb_sub hu))
  }

def D_edge : Set (Fin 3 → ℂ) :=
  rotShiftUnion D_dom isOpen_D_dom m5D1Domain3_subset_D_dom
    (fun _ hW _ hs => rotShift3_maps_D_dom_of_O_ppp hW.1 hW.2 hs.1 hs.2) edgeSpec

private lemma isOpen_D_edge : IsOpen D_edge :=
  isOpen_rotShiftUnion isOpen_D_dom m5D1Domain3_subset_D_dom _ edgeSpec

private lemma isConnected_D_edge : IsConnected D_edge :=
  isConnected_rotShiftUnion isOpen_D_dom isConnected_D_dom m5D1Domain3_subset_D_dom _ edgeSpec

private lemma D_dom_subset_D_edge : D_dom ⊆ D_edge :=
  subset_rotShiftUnion isOpen_D_dom m5D1Domain3_subset_D_dom _ edgeSpec

private lemma m5D1Domain3_subset_D_edge : m5D1Domain3 ⊆ D_edge :=
  m5D1Domain3_subset_D_dom.trans D_dom_subset_D_edge

private lemma D_edge_subset_MO : D_edge ⊆ m5D1Domain3 ∪ O_ppp_KW58 :=
  rotShiftUnion_subset_MO isOpen_D_dom m5D1Domain3_subset_D_dom D_dom_subset_m5D1_O_ppp _ edgeSpec

private lemma isHolomorphicExtensionDomainC_D_dom_D_edge :
    IsHolomorphicExtensionDomainC D_dom D_edge :=
  isHolomorphicExtensionDomainC_rotShiftUnion isOpen_D_dom isConnected_D_dom
    m5D1Domain3_subset_D_dom _ edgeSpec

private lemma rotShift3_maps_D_edge_of_O_ppp {W : Fin 3 → ℂ}
    (hW : W ∈ D_edge ∩ O_ppp_KW58) {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi / 2) :
    rotShift3 s W ∈ D_edge :=
  rotShift3_maps_rotShiftUnion isOpen_D_dom m5D1Domain3_subset_D_dom _ edgeSpec hW hs0 hspi

private lemma mobiusW_mem_D_edge_of_edge {R₀ ε c M : ℝ} (hR : 0 < R₀)
    (hε : ε ∈ Ioo 0 (Real.pi / 4)) (hc : c < 0) (hM : 0 ≤ M)
    {ζ : Fin 3 → ℂ} (hζ_im : ∀ k : Fin 3, (ζ k).im ∈ Ioo 0 Real.pi)
    {j : Fin 3} (hζ_j_im : Real.pi - eta1 ε c M ≤ (ζ j).im) (hζ_j_re : |(ζ j).re| ≤ M)
    (hsum : ∑ k : Fin 3, ζ k = (c : ℂ) + 2 * Real.pi * Complex.I) :
    mobiusW R₀ ε ζ ∈ D_edge := by
  by_cases h_some : ∃ k : Fin 3, cutArg (mobiusW R₀ 0 ζ k) ≤ ε
  · obtain ⟨k, hk⟩ := h_some
    rw [show mobiusW R₀ ε ζ = rotShift3 ε (mobiusW R₀ 0 ζ) by rw [mobiusW_rotShift3, zero_add]]
    refine D_dom_subset_D_edge (m5D1Domain3_subset_D_dom (Or.inr ?_))
    exact rotShift3_ballX_of_one_cutArg_le (fun k => (mobiusW_cutArg_mem hR hζ_im k).1)
      (fun k => (mobiusW_cutArg_mem hR hζ_im k).2.2) hε.1
      (by linarith only [hε.2, Real.pi_pos]) (k₀ := k) (by linarith only [hk, hε.1])
  · push Not at h_some
    by_cases h_sum_lt : ∑ k : Fin 3, cutArg (mobiusW R₀ ε ζ k) < 2 * Real.pi
    · have h_rot_eq : mobiusW R₀ ε ζ = rotShift3 ε (mobiusW R₀ 0 ζ) := by
        rw [mobiusW_rotShift3, zero_add]
      have hca0 := fun k => (mobiusW_cutArg_mem hR hζ_im k).1
      have hnr0 := fun k => (mobiusW_cutArg_mem hR hζ_im k).2.2
      have h_ca_rot : ∀ k : Fin 3,
          mobiusW R₀ ε ζ k ∉ nonnegRealRay ∧
            cutArg (mobiusW R₀ ε ζ k) = cutArg (mobiusW R₀ 0 ζ k) - ε := fun k => by
        rw [h_rot_eq]
        exact rotShift3_cutArg (hnr0 k) ⟨by linarith only [(hca0 k).1, hε.2, Real.pi_pos],
          by linarith only [(hca0 k).2, hε.1]⟩
      have h_abs_eq : ∀ k : Fin 3, |cutArg (mobiusW R₀ ε ζ k)| = cutArg (mobiusW R₀ ε ζ k) :=
        fun k => abs_of_pos (by rw [(h_ca_rot k).2]; linarith only [h_some k])
      have h_lt_pi : ∀ k : Fin 3, |cutArg (mobiusW R₀ ε ζ k)| < Real.pi := fun k => by
        rw [h_abs_eq k, (h_ca_rot k).2]; linarith only [(hca0 k).2, hε.1]
      have h_sum_abs : |cutArg (mobiusW R₀ ε ζ 0)| + |cutArg (mobiusW R₀ ε ζ 1)| +
          |cutArg (mobiusW R₀ ε ζ 2)| < 2 * Real.pi := by
        rw [h_abs_eq 0, h_abs_eq 1, h_abs_eq 2]
        rw [Fin.sum_univ_three] at h_sum_lt
        linarith only [h_sum_lt]
      refine D_dom_subset_D_edge (m5D1Domain3_subset_D_dom (Or.inr ?_))
      rw [invExpMap3_ballX_eq_cutArg]
      exact ⟨fun k => (h_ca_rot k).1, h_lt_pi, h_sum_abs⟩
    · push Not at h_sum_lt
      let η := Real.pi - (ζ j).im
      have hη_pos : 0 < η := sub_pos.mpr (hζ_im j).2
      have hη_ub : η ≤ eta1 ε c M := by dsimp [η]; linarith only [hζ_j_im]
      let T : EdgeTarget := {
        R₀ := R₀
        ε := ε
        c := c
        M := M
        η := η
        ζ_star := ζ
        j_edge := j
        hR₀ := hR
        hε := hε
        hc := hc
        hM := hM
        hη_pos := hη_pos
        hη_ub := hη_ub
        hζ_im := hζ_im
        hζ_j := by dsimp [η]; ring
        hζ_re := hζ_j_re
        hsum := hsum
        h_sum_cut := h_sum_lt
      }
      exact target_mem_rotShiftUnion isOpen_D_dom m5D1Domain3_subset_D_dom _ edgeSpec T

private lemma arcLogRot_eq_log_sub (a b ρ : ℝ) (u : ℂ) :
    arcLogRot a b ρ u = Complex.I * (((b - a : ℝ) : ℂ) * Real.pi) -
      (Complex.log (1 - (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I)) -
       Complex.log (1 - (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * b : ℝ) : ℂ) * Complex.I))) := by
  dsimp [arcLogRot, lamArc]
  have h_diff : ((Real.pi * (1 + (b - a)) - Real.pi * (1 - (b - a))) / (2 * Real.pi) : ℝ) =
      b - a := by
    field_simp [Real.pi_ne_zero]
    ring
  have hexp1 : Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((Real.pi * (1 - (b - a)) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp2 : Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-(((Real.pi * (1 + (b - a)) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hr1 : (ρ : ℂ) * (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) * u) *
      Complex.exp (-(((Real.pi * (1 - (b - a)) : ℝ) : ℂ) * Complex.I)) =
      (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by
    calc (ρ : ℂ) * (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) * u) *
          Complex.exp (-(((Real.pi * (1 - (b - a)) : ℝ) : ℂ) * Complex.I))
        = (ρ : ℂ) * u * (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((Real.pi * (1 - (b - a)) : ℝ) : ℂ) * Complex.I))) := by ring
      _ = (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by rw [hexp1]
  have hr2 : (ρ : ℂ) * (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) * u) *
      Complex.exp (-(((Real.pi * (1 + (b - a)) : ℝ) : ℂ) * Complex.I)) =
      (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) := by
    calc (ρ : ℂ) * (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) * u) *
          Complex.exp (-(((Real.pi * (1 + (b - a)) : ℝ) : ℂ) * Complex.I))
        = (ρ : ℂ) * u * (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((Real.pi * (1 + (b - a)) : ℝ) : ℂ) * Complex.I))) := by ring
      _ = (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) := by rw [hexp2]
  have h_pi_inv : (Real.pi : ℂ) * ((1 / Real.pi : ℝ) : ℂ) = 1 := by
    push_cast
    exact mul_one_div_cancel (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [h_diff, mul_sub, ← mul_assoc (Real.pi : ℂ) ((1 / Real.pi : ℝ) : ℂ), h_pi_inv, one_mul,
    hr1, hr2]
  push_cast
  ring

private lemma arcLogRot_add_arcLogRot (a b c ρ : ℝ) (u : ℂ) :
    arcLogRot a b ρ u + arcLogRot b c ρ u = arcLogRot a c ρ u := by
  rw [arcLogRot_eq_log_sub a b ρ u, arcLogRot_eq_log_sub b c ρ u, arcLogRot_eq_log_sub a c ρ u]
  push_cast
  ring

private lemma arcLogRot_period (a ρ : ℝ) (u : ℂ) :
    arcLogRot a (a + 1) ρ u = Complex.I * Real.pi := by
  rw [arcLogRot_eq_log_sub a (a + 1) ρ u]
  have hexp : Complex.exp (-((2 * Real.pi * (a + 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by
    have hsplit : -((2 * Real.pi * (a + 1) : ℝ) : ℂ) * Complex.I =
        -((2 * Real.pi * a : ℝ) : ℂ) * Complex.I + -(2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  rw [hexp, sub_self, sub_zero]
  push_cast
  ring

private lemma arcLogRot_pair_im_sum_lt_pi {a₀ b₀ a₁ b₁ ρ : ℝ}
    (h0 : a₀ < b₀) (h01 : b₀ < a₁) (h1 : a₁ < b₁) (h10 : b₁ < a₀ + 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    (arcLogRot a₀ b₀ ρ u).im + (arcLogRot a₁ b₁ ρ u).im < Real.pi := by
  have hsum_eq : arcLogRot a₀ b₀ ρ u + arcLogRot b₀ a₁ ρ u +
      arcLogRot a₁ b₁ ρ u + arcLogRot b₁ (a₀ + 1) ρ u = Complex.I * Real.pi := by
    rw [arcLogRot_add_arcLogRot a₀ b₀ a₁ ρ u, arcLogRot_add_arcLogRot a₀ a₁ b₁ ρ u,
      arcLogRot_add_arcLogRot a₀ b₁ (a₀ + 1) ρ u, arcLogRot_period a₀ ρ u]
  have him_eq : (arcLogRot a₀ b₀ ρ u).im + (arcLogRot b₀ a₁ ρ u).im +
      (arcLogRot a₁ b₁ ρ u).im + (arcLogRot b₁ (a₀ + 1) ρ u).im = Real.pi := by
    have h := congrArg Complex.im hsum_eq
    simpa [Complex.add_im, Complex.mul_im] using h
  have hm01 := arcLogRot_im_mem_Ioo_closedBall (sub_pos.mpr h01) (by linarith only [h0, h1, h10])
    hρ0 hρ1 hu
  have hm10 := arcLogRot_im_mem_Ioo_closedBall (sub_pos.mpr h10) (by linarith only [h0, h01, h1])
    hρ0 hρ1 hu
  linarith only [him_eq, hm01.1, hm10.1]

private lemma arcLogSafe_pair_im_sum_lt_pi {a₀ b₀ a₁ b₁ ρ w_sm : ℝ} {K : ℕ}
    (hK : 0 < K) (hw0 : 0 < w_sm) (hw_lt0 : w_sm < b₀ - a₀) (hw_lt1 : w_sm < b₁ - a₁)
    (hgap1 : b₀ + w_sm < a₁) (hgap2 : b₁ + w_sm < a₀ + 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    (arcLogSafe a₀ b₀ ρ w_sm K u).im + (arcLogSafe a₁ b₁ ρ w_sm K u).im < Real.pi := by
  dsimp [arcLogSafe]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have him_add : (((K : ℂ)⁻¹) * ∑ j : Fin K,
      arcLogRot (a₀ + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
        (b₀ - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im +
      (((K : ℂ)⁻¹) * ∑ j : Fin K,
        arcLogRot (a₁ + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
          (b₁ - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im =
      (K : ℝ)⁻¹ * ∑ j : Fin K,
        ((arcLogRot (a₀ + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
            (b₀ - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im +
         (arcLogRot (a₁ + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
            (b₁ - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im) := by
    have hinv_re : ((K : ℂ)⁻¹).re = (K : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hinv_im : ((K : ℂ)⁻¹).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
    simp only [Complex.mul_im, hinv_re, hinv_im, zero_mul, add_zero, Complex.im_sum]
    rw [← mul_add, ← Finset.sum_add_distrib]
  rw [him_add]
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hsum_lt : ∑ j : Fin K,
      ((arcLogRot (a₀ + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
          (b₀ - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im +
       (arcLogRot (a₁ + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
          (b₁ - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im) <
      ∑ _j : Fin K, Real.pi := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
    let s := -w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)
    have hs_lo : -w_sm / 2 < s := by
      dsimp [s]
      have hj : 0 < ((j : ℝ) + 1 / 2) := by positivity
      linarith only [div_pos (mul_pos hw0 hj) hK_pos]
    have hs_hi : s < w_sm / 2 := by
      dsimp [s]
      have hj : (j : ℝ) + 1 / 2 < (K : ℝ) := by
        have := j.isLt
        have h1 : ((j : ℝ) + 1) ≤ (K : ℝ) := by exact_mod_cast this
        linarith only [h1]
      have hd : w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ) < w_sm := by
        rw [div_lt_iff₀ hK_pos]
        nlinarith only [hw0, hj]
      linarith only [hd]
    have h1 : a₀ + s < b₀ - s := by
      dsimp only [s] at hs_lo hs_hi ⊢
      linarith only [hw_lt0, hs_lo, hs_hi]
    have h2 : b₀ - s < a₁ + s := by
      dsimp only [s] at hs_lo hs_hi ⊢
      linarith only [hgap1, hs_lo, hs_hi]
    have h3 : a₁ + s < b₁ - s := by
      dsimp only [s] at hs_lo hs_hi ⊢
      linarith only [hw_lt1, hs_lo, hs_hi]
    have h4 : b₁ - s < (a₀ + s) + 1 := by
      dsimp only [s] at hs_lo hs_hi ⊢
      linarith only [hgap2, hs_lo, hs_hi]
    exact arcLogRot_pair_im_sum_lt_pi h1 h2 h3 h4 hρ0 hρ1 hu
  refine (mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hK_pos)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hK_pos.ne']

private lemma step2A_sphere_param {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, u = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  have hn : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hexp_arg : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rwa [hn, Complex.ofReal_one, one_mul] at h
  have harg_gt := Complex.neg_pi_lt_arg u
  have harg_le := Complex.arg_le_pi u
  by_cases h0 : 0 ≤ u.arg
  · refine ⟨u.arg / (2 * Real.pi), ⟨div_nonneg h0 (by positivity), ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith only [harg_le, Real.pi_pos]
    · have h2 : 2 * Real.pi * (u.arg / (2 * Real.pi)) = u.arg := by
        field_simp [Real.pi_ne_zero]
      rw [h2, hexp_arg]
  · push Not at h0
    refine ⟨u.arg / (2 * Real.pi) + 1, ⟨?_, ?_⟩, ?_⟩
    · have hgt : -(1 / 2 : ℝ) < u.arg / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith only [harg_gt]
      linarith only [hgt]
    · linarith only [div_neg_of_neg_of_pos h0 (by positivity : 0 < 2 * Real.pi)]
    · have h2 : 2 * Real.pi * (u.arg / (2 * Real.pi) + 1) = u.arg + 2 * Real.pi := by
        field_simp [Real.pi_ne_zero]
      rw [h2, show ((u.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (u.arg : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_arg]

private structure Step2ATarget where
  W_star : Fin 3 → ℂ
  hW_star_O : W_star ∈ O_ppp_KW58
  hW_star_sum : 2 * Real.pi < ∑ k : Fin 3, cutArg (W_star k)

private lemma exists_step2A_eps (T : Step2ATarget) :
    ∃ ε₀ : ℝ, ε₀ ∈ Ioo 0 (Real.pi / 4) ∧
      rotShift3 (-ε₀) T.W_star ∈ O_ppp_KW58 ∧
      (∀ k : Fin 3, cutArg (T.W_star k) + ε₀ < Real.pi) := by
  have hca : ∀ k : Fin 3, cutArg (T.W_star k) ∈ Ioo 0 Real.pi :=
    cutArg_O_ppp_KW58_mem_Ioo T.hW_star_O
  have hcont : Continuous (fun ε : ℝ => rotShift3 (-ε) T.W_star) := by
    simpa only [Function.comp_def] using
      continuous_rotShift3.comp (continuous_neg.prodMk (continuous_const (y := T.W_star)))
  have hnhds : ∀ᶠ ε in nhds (0 : ℝ), rotShift3 (-ε) T.W_star ∈ O_ppp_KW58 := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    have hz : rotShift3 (-0 : ℝ) T.W_star = T.W_star := by
      ext k
      simp [rotShift3]
    rw [hz]
    exact isOpen_O_ppp_KW58.mem_nhds T.hW_star_O
  obtain ⟨r, hr0, hr_mem⟩ := Metric.mem_nhds_iff.mp hnhds
  let m := min (Real.pi - cutArg (T.W_star 0))
    (min (Real.pi - cutArg (T.W_star 1)) (Real.pi - cutArg (T.W_star 2)))
  have hm0 : 0 < m := lt_min (sub_pos.mpr (hca 0).2)
    (lt_min (sub_pos.mpr (hca 1).2) (sub_pos.mpr (hca 2).2))
  let ε₀ := min (Real.pi / 8) (min (r / 2) (m / 2))
  have hε0 : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hε_lt : ε₀ < Real.pi / 4 := (min_le_left _ _).trans_lt (by linarith only [Real.pi_pos])
  have hε_r : ε₀ < r := (min_le_right _ _).trans_lt
    ((min_le_left _ _).trans_lt (by linarith only [hr0]))
  have hε_m : ε₀ < m := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt (by linarith only [hm0]))
  have h0 : cutArg (T.W_star 0) + ε₀ < Real.pi := by
    have hm_le : m ≤ Real.pi - cutArg (T.W_star 0) := min_le_left _ _
    linarith only [hε_m, hm_le]
  have h1 : cutArg (T.W_star 1) + ε₀ < Real.pi := by
    have hm_le : m ≤ Real.pi - cutArg (T.W_star 1) := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hε_m, hm_le]
  have h2 : cutArg (T.W_star 2) + ε₀ < Real.pi := by
    have hm_le : m ≤ Real.pi - cutArg (T.W_star 2) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hε_m, hm_le]
  refine ⟨ε₀, ?_, hr_mem ?_, fun k => ?_⟩
  · exact ⟨hε0, hε_lt⟩
  · simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε0] using hε_r
  · match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2

private noncomputable def step2ASpec (T : Step2ATarget) : RotShiftDiscSpec D_edge := by
  have hEx := exists_step2A_eps T
  let ε₀ := Classical.choose hEx
  have hP := Classical.choose_spec hEx
  have hε₀ : ε₀ ∈ Ioo 0 (Real.pi / 4) := hP.1
  let W_b := rotShift3 (-ε₀) T.W_star
  have hW_b_O : W_b ∈ O_ppp_KW58 := hP.2.1
  have h_ca_inc : ∀ k : Fin 3, cutArg (T.W_star k) + ε₀ < Real.pi := hP.2.2
  have hW_b_ca : ∀ k : Fin 3, cutArg (W_b k) = cutArg (T.W_star k) + ε₀ := fun k => by
    have hnr : T.W_star k ∉ nonnegRealRay := fun h => by
      have := h.1
      linarith only [T.hW_star_O.2 k, this]
    have hca_k := cutArg_O_ppp_KW58_mem_Ioo T.hW_star_O k
    have h_diff : cutArg (T.W_star k) - (-ε₀) ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith only [hca_k.1, hε₀.1, Real.pi_pos], by linarith only [h_ca_inc k]⟩
    have h_rot := (rotShift3_cutArg hnr h_diff).2
    rw [sub_neg_eq_add] at h_rot
    exact h_rot
  have h_sum_neg_arg : 2 * Real.pi < ∑ k : Fin 3, (-W_b k).arg := by
    have h_eq : ∀ k : Fin 3, (-W_b k).arg = cutArg (W_b k) := fun _ => rfl
    simp_rw [h_eq, hW_b_ca]
    have h_sum_ge : ∑ k : Fin 3, cutArg (T.W_star k) <
        ∑ k : Fin 3, (cutArg (T.W_star k) + ε₀) := by
      refine Finset.sum_lt_sum (fun k _ => by linarith only [hε₀.1])
        ⟨0, Finset.mem_univ 0, by linarith only [hε₀.1]⟩
    exact T.hW_star_sum.trans h_sum_ge
  let R_b := R_star_W W_b
  let ζ_b : Fin 3 → ℂ := fun k => Complex.log ((-W_b k) / ((R_b : ℂ) - W_b k))
  let c_b := F_KW58_W W_b
  have hinv := mobiusW_inv_from_O_ppp hW_b_O h_sum_neg_arg
  have hR_b : 0 < R_b := hinv.1
  have hc_b : c_b < 0 := hinv.2.1
  have hζb_im : ∀ k : Fin 3, (ζ_b k).im ∈ Ioo 0 Real.pi := hinv.2.2.1
  have hζb_sum : ∑ k : Fin 3, ζ_b k = (c_b : ℂ) + 2 * Real.pi * Complex.I := hinv.2.2.2.1
  have hmob_b : mobiusW R_b 0 ζ_b = W_b := hinv.2.2.2.2
  have hmob_star : mobiusW R_b ε₀ ζ_b = T.W_star := by
    rw [show mobiusW R_b ε₀ ζ_b = rotShift3 ε₀ (mobiusW R_b 0 ζ_b) by
      rw [mobiusW_rotShift3, zero_add]]
    rw [hmob_b]
    change rotShift3 ε₀ (rotShift3 (-ε₀) T.W_star) = T.W_star
    rw [rotShift3_comp, neg_add_cancel]
    ext k
    simp [rotShift3]
  let δ₀ := (Real.pi - (ζ_b 0).im) / Real.pi
  let δ₁ := (Real.pi - (ζ_b 1).im) / Real.pi
  let δ₂ := (Real.pi - (ζ_b 2).im) / Real.pi
  have hδ0_pos : 0 < δ₀ := div_pos (sub_pos.mpr (hζb_im 0).2) Real.pi_pos
  have hδ1_pos : 0 < δ₁ := div_pos (sub_pos.mpr (hζb_im 1).2) Real.pi_pos
  have hδ2_pos : 0 < δ₂ := div_pos (sub_pos.mpr (hζb_im 2).2) Real.pi_pos
  have hδ2_lt1 : δ₂ < 1 := by
    rw [div_lt_one Real.pi_pos]
    linarith only [(hζb_im 2).1]
  have him_sum : (ζ_b 0).im + (ζ_b 1).im + (ζ_b 2).im = 2 * Real.pi := by
    have h := congrArg Complex.im hζb_sum
    simpa [Complex.im_sum, Fin.sum_univ_three, add_assoc] using h
  have hδ_sum : δ₀ + δ₁ + δ₂ = 1 := by
    dsimp [δ₀, δ₁, δ₂]
    field_simp [Real.pi_ne_zero]
    linarith only [him_sum]
  let δ_min := min (min δ₀ δ₁) δ₂
  have hδmin_pos : 0 < δ_min := lt_min (lt_min hδ0_pos hδ1_pos) hδ2_pos
  have hδmin_le0 : δ_min ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδmin_le1 : δ_min ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδmin_le2 : δ_min ≤ δ₂ := min_le_right _ _
  have hδmin_le_third : δ_min ≤ 1 / 3 := by linarith only [hδmin_le0, hδmin_le1, hδmin_le2, hδ_sum]
  let w_sm := δ_min / 16
  have hw0 : 0 < w_sm := by positivity
  have hw_half : w_sm ≤ 1 / 2 := by dsimp [w_sm]; linarith only [hδmin_le_third]
  let a₀ := δ₂ / 4
  let b₀ := δ₂ / 4 + δ₀
  let a₁ := δ₂ / 2 + δ₀
  let b₁ := 1 - δ₂ / 2
  have hwb0 : w_sm < b₀ - a₀ := by dsimp [b₀, a₀, w_sm]; linarith only [hδmin_pos, hδmin_le0]
  have hwb1 : w_sm < b₁ - a₁ := by
    have hb1a1 : b₁ - a₁ = δ₁ := by dsimp [b₁, a₁]; linarith only [hδ_sum]
    rw [hb1a1]
    dsimp [w_sm]
    linarith only [hδmin_pos, hδmin_le1]
  have hab1_0 : b₀ - a₀ + w_sm < 1 := by
    dsimp [b₀, a₀, w_sm]
    linarith only [hδ_sum, hδ1_pos, hδ2_pos, hδmin_le1]
  have hab1_1 : b₁ - a₁ + w_sm < 1 := by
    have hb1a1 : b₁ - a₁ = δ₁ := by dsimp [b₁, a₁]; linarith only [hδ_sum]
    rw [hb1a1]
    dsimp [w_sm]
    linarith only [hδ_sum, hδ0_pos, hδ2_pos, hδmin_le0]
  have hgap1 : b₀ + w_sm < a₁ := by dsimp [b₀, a₁, w_sm]; linarith only [hδmin_pos, hδmin_le2]
  have hgap2 : b₁ + w_sm < a₀ + 1 := by dsimp [b₁, a₀, w_sm]; linarith only [hδmin_pos, hδmin_le2]
  let γ := δ₂ / 32
  have hγ0 : 0 < γ := by positivity
  have hpiγ : Real.pi * γ ∈ Ioo 0 Real.pi := by
    dsimp [γ]
    exact ⟨mul_pos Real.pi_pos (by positivity), by nlinarith only [Real.pi_pos, hδ2_lt1, hδ2_pos]⟩
  have hsin_pos : 0 < Real.sin (Real.pi * γ) := Real.sin_pos_of_pos_of_lt_pi hpiγ.1 hpiγ.2
  let M_step2 := max (|(ζ_b 0).re|) (|(ζ_b 1).re|) + 12 + 2 * |Real.log w_sm|
  have hM_step2 : 0 ≤ M_step2 := by positivity
  let η₁ := eta1 ε₀ c_b M_step2
  have hη₁_pos : 0 < η₁ := by
    have hsp : 0 < sigmaPole ε₀ := Real.exp_pos _
    have hexp : 0 < Real.exp (-c_b) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hc_b))
    dsimp [η₁, eta1]
    refine lt_min (by norm_num) ?_
    exact div_pos (mul_pos (mul_pos hε₀.1 hsp) (lt_min one_pos hexp)) (by positivity)
  let t_ρ := min (1 / 4 : ℝ) (η₁ * Real.sin (Real.pi * γ) / 4)
  have htρ_pos : 0 < t_ρ := lt_min (by norm_num) (by positivity)
  let ρ := 1 - t_ρ
  have hρ_half : 1 / 2 < ρ := by
    dsimp [ρ, t_ρ]
    linarith only [min_le_left (1 / 4 : ℝ) (η₁ * Real.sin (Real.pi * γ) / 4)]
  have hρ0 : 0 < ρ := by linarith only [hρ_half]
  have hρ1 : ρ < 1 := sub_lt_self 1 htρ_pos
  have h_out_bnd : 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) ≤ η₁ := by
    have h1r : 1 - ρ ≤ η₁ * Real.sin (Real.pi * γ) / 4 := by
      dsimp [ρ, t_ρ]
      linarith only [min_le_right (1 / 4 : ℝ) (η₁ * Real.sin (Real.pi * γ) / 4)]
    have h1pr : (1 : ℝ) ≤ 1 + ρ := by linarith only [hρ0]
    have hdiv : (1 - ρ) / (1 + ρ) ≤ (1 - ρ) / 1 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hρ1.le) one_pos h1pr
    have hdiv2 : 2 * ((1 - ρ) / (1 + ρ)) ≤ 2 * (η₁ * Real.sin (Real.pi * γ) / 4) := by
      linarith only [hdiv, h1r]
    rw [div_le_iff₀ hsin_pos]
    nlinarith only [hdiv2, hη₁_pos, hsin_pos]
  let K : ℕ := Nat.ceil (3 * |Real.log (1 - ρ)|) + 3
  have hK3 : 3 ≤ K := Nat.le_add_left 3 _
  have hK0 : 0 < K := by omega
  have hK_ge : (3 : ℝ) * |Real.log (1 - ρ)| ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 3)
  let arc₀ := arcLogSafe a₀ b₀ ρ w_sm K
  let arc₁ := arcLogSafe a₁ b₁ ρ w_sm K
  let ζ : Fin 3 → ℂ → ℂ := fun k u => match k with
    | 0 => ((ζ_b 0).re : ℂ) + Complex.I * (Real.pi : ℂ) - arc₀ u
    | 1 => ((ζ_b 1).re : ℂ) + Complex.I * (Real.pi : ℂ) - arc₁ u
    | 2 => ((ζ_b 2).re : ℂ) + (arc₀ u + arc₁ u)
  have hζ0_eq : ∀ k : Fin 3, ζ k 0 = ζ_b k := by
    have ha0 : arc₀ 0 = Complex.I * (((b₀ - a₀ : ℝ) : ℂ) * Real.pi) :=
      arcLogSafe_zero a₀ b₀ ρ w_sm hK0
    have ha1 : arc₁ 0 = Complex.I * (((b₁ - a₁ : ℝ) : ℂ) * Real.pi) :=
      arcLogSafe_zero a₁ b₁ ρ w_sm hK0
    have hb0a0 : b₀ - a₀ = δ₀ := by dsimp [b₀, a₀]; ring
    have hb1a1 : b₁ - a₁ = δ₁ := by dsimp [b₁, a₁]; linarith only [hδ_sum]
    have h0 : ζ 0 0 = ζ_b 0 := by
      apply Complex.ext
      · dsimp [ζ]; rw [ha0]; simp
      · dsimp [ζ]; rw [ha0]
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_add, zero_mul, one_mul, add_zero]
        rw [hb0a0, ← Complex.ofReal_mul, Complex.ofReal_re]
        dsimp [δ₀]
        field_simp [Real.pi_ne_zero]
        ring
    have h1 : ζ 1 0 = ζ_b 1 := by
      apply Complex.ext
      · dsimp [ζ]; rw [ha1]; simp
      · dsimp [ζ]; rw [ha1]
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_add, zero_mul, one_mul, add_zero]
        rw [hb1a1, ← Complex.ofReal_mul, Complex.ofReal_re]
        dsimp [δ₁]
        field_simp [Real.pi_ne_zero]
        ring
    have h2 : ζ 2 0 = ζ_b 2 := by
      apply Complex.ext
      · dsimp [ζ]; rw [ha0, ha1]; simp
      · dsimp [ζ]; rw [ha0, ha1]
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, zero_add, zero_mul, one_mul, add_zero]
        rw [hb0a0, hb1a1, ← Complex.ofReal_mul, Complex.ofReal_re,
          ← Complex.ofReal_mul, Complex.ofReal_re]
        dsimp [δ₀, δ₁]
        field_simp [Real.pi_ne_zero]
        linarith only [him_sum]
    intro k
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  have hζ_sum_eq : ∀ u : ℂ, ∑ k : Fin 3, ζ k u = (c_b : ℂ) + 2 * Real.pi * Complex.I := fun u => by
    have hre_sum : (ζ_b 0).re + (ζ_b 1).re + (ζ_b 2).re = c_b := by
      have h := congrArg Complex.re hζb_sum
      simpa [Complex.re_sum, Fin.sum_univ_three, add_assoc] using h
    rw [Fin.sum_univ_three]
    dsimp [ζ]
    rw [← hre_sum]
    push_cast
    ring
  have hζ_im_cb : ∀ {u : ℂ}, u ∈ Metric.closedBall (0 : ℂ) 1 →
      ∀ k : Fin 3, (ζ k u).im ∈ Ioo 0 Real.pi := fun {u} hu => by
    have h0_im := arcLogSafe_im_mem_Ioo_closedBall hK0 hw0 hwb0 hab1_0 hρ0 hρ1 hu
    have h1_im := arcLogSafe_im_mem_Ioo_closedBall hK0 hw0 hwb1 hab1_1 hρ0 hρ1 hu
    have h0 : (ζ 0 u).im ∈ Ioo 0 Real.pi := by
      have him : (ζ 0 u).im = Real.pi - (arc₀ u).im := by dsimp [ζ]; simp
      rw [him]
      exact ⟨sub_pos.mpr h0_im.2, sub_lt_self Real.pi h0_im.1⟩
    have h1 : (ζ 1 u).im ∈ Ioo 0 Real.pi := by
      have him : (ζ 1 u).im = Real.pi - (arc₁ u).im := by dsimp [ζ]; simp
      rw [him]
      exact ⟨sub_pos.mpr h1_im.2, sub_lt_self Real.pi h1_im.1⟩
    have h2 : (ζ 2 u).im ∈ Ioo 0 Real.pi := by
      have him : (ζ 2 u).im = (arc₀ u).im + (arc₁ u).im := by dsimp [ζ]; simp
      rw [him]
      exact ⟨add_pos h0_im.1 h1_im.1,
        arcLogSafe_pair_im_sum_lt_pi hK0 hw0 hwb0 hwb1 hgap1 hgap2 hρ0 hρ1 hu⟩
    intro k
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  let U_u : Set ℂ := { u ∈ Metric.ball (0 : ℂ) ρ⁻¹ | ∀ k : Fin 3, (ζ k u).im ∈ Ioo 0 Real.pi }
  have hcd_arc0 : ContDiffOn ℂ 1 arc₀ (Metric.ball 0 ρ⁻¹) :=
    contDiffOn_arcLogSafe a₀ b₀ hρ0 w_sm K
  have hcd_arc1 : ContDiffOn ℂ 1 arc₁ (Metric.ball 0 ρ⁻¹) :=
    contDiffOn_arcLogSafe a₁ b₁ hρ0 w_sm K
  have hcd_ζ : ∀ k : Fin 3, ContDiffOn ℂ 1 (ζ k) (Metric.ball 0 ρ⁻¹) := by
    have h0 : ContDiffOn ℂ 1 (ζ 0) (Metric.ball 0 ρ⁻¹) :=
      (contDiffOn_const.add contDiffOn_const).sub hcd_arc0
    have h1 : ContDiffOn ℂ 1 (ζ 1) (Metric.ball 0 ρ⁻¹) :=
      (contDiffOn_const.add contDiffOn_const).sub hcd_arc1
    have h2 : ContDiffOn ℂ 1 (ζ 2) (Metric.ball 0 ρ⁻¹) :=
      contDiffOn_const.add (hcd_arc0.add hcd_arc1)
    intro k
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  have hUu_open : IsOpen U_u := by
    have hinter : U_u =
        (Metric.ball (0 : ℂ) ρ⁻¹ ∩ (fun u => (ζ 0 u).im) ⁻¹' Ioo 0 Real.pi) ∩
        ((Metric.ball (0 : ℂ) ρ⁻¹ ∩ (fun u => (ζ 1 u).im) ⁻¹' Ioo 0 Real.pi) ∩
         (Metric.ball (0 : ℂ) ρ⁻¹ ∩ (fun u => (ζ 2 u).im) ⁻¹' Ioo 0 Real.pi)) := by
      ext u
      simp only [U_u, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h, hall⟩ => ⟨⟨h, hall 0⟩, ⟨h, hall 1⟩, ⟨h, hall 2⟩⟩,
        fun ⟨⟨h, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩⟩ => ⟨h, fun k => ?_⟩⟩
      match k with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
    rw [hinter]
    have hc_im : ∀ k : Fin 3, ContinuousOn (fun u => (ζ k u).im) (Metric.ball 0 ρ⁻¹) := fun k =>
      Complex.continuous_im.comp_continuousOn (hcd_ζ k).continuousOn
    have h0_open := (hc_im 0).isOpen_inter_preimage Metric.isOpen_ball
      (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) Real.pi))
    have h1_open := (hc_im 1).isOpen_inter_preimage Metric.isOpen_ball
      (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) Real.pi))
    have h2_open := (hc_im 2).isOpen_inter_preimage Metric.isOpen_ball
      (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) Real.pi))
    exact h0_open.inter (h1_open.inter h2_open)
  have hcb_ball : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) ρ⁻¹ :=
    Metric.closedBall_subset_ball ((one_lt_inv₀ hρ0).mpr hρ1)
  have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u := fun u hu =>
    ⟨hcb_ball hu, hζ_im_cb hu⟩
  let W_disc : ℂ → Fin 3 → ℂ := fun u => mobiusW R_b ε₀ (fun k => ζ k u)
  have hW_disc_cd : ContDiffOn ℂ 1 W_disc U_u := by
    refine contDiffOn_pi.mpr fun k => ?_
    have hcd_k : ContDiffOn ℂ 1 (ζ k) U_u := (hcd_ζ k).mono (fun _ hu => hu.1)
    have hexp_k := Complex.contDiff_exp.comp_contDiffOn hcd_k
    have hden_k : ContDiffOn ℂ 1 (fun u => Complex.exp (ζ k u) - 1) U_u :=
      hexp_k.sub contDiffOn_const
    have hne : ∀ u ∈ U_u, Complex.exp (ζ k u) - 1 ≠ 0 := fun u hu =>
      mobiusVal_denom_ne (hu.2 k)
    exact (contDiffOn_const.mul (hexp_k.div hden_k hne))
  have hW_disc0 : W_disc 0 = T.W_star := by
    have h_eq : (fun k => ζ k 0) = ζ_b := funext hζ0_eq
    dsimp [W_disc]
    rw [h_eq, hmob_star]
  have h_sphere : ∀ s ∈ Icc (0 : ℝ) (Real.pi / 3),
      ∀ u ∈ Metric.sphere (0 : ℂ) 1, rotShift3 s (W_disc u) ∈ D_edge := by
    intro s hs u hu_sph
    have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hu_sph
    have hζ_u_im := hζ_im_cb hu_cb
    let W₀ := mobiusW R_b 0 (fun k => ζ k u)
    have hW₀_O : W₀ ∈ O_ppp_KW58 := (mobiusW_mem_O_ppp_KW58 hR_b hc_b hζ_u_im (hζ_sum_eq u)).1
    have hrot_eq : rotShift3 s (W_disc u) = rotShift3 (ε₀ + s) W₀ := by
      dsimp [W_disc, W₀]
      rw [show mobiusW R_b ε₀ (fun k => ζ k u) = rotShift3 ε₀ (mobiusW R_b 0 (fun k => ζ k u)) by
        rw [mobiusW_rotShift3, zero_add], rotShift3_comp, add_comm]
    rcases rotShift3_maps_O_ppp_KW58_strong hε₀.1.le (by linarith only [hε₀.2, Real.pi_pos])
        hW₀_O with ⟨k₀, hk₀, _⟩ | ⟨_, hW_disc_O⟩
    · rw [hrot_eq]
      have hcut0 : W₀ ∈ invariantCutDomain3 := hW₀_O.1.1
      have hstrip : invLogMap3 W₀ ∈ TubeDomain logStripBase3 := fun i => by
        have hca := cutArg_O_ppp_KW58_mem_Ioo hW₀_O i
        dsimp [cutArg] at hca
        dsimp [invLogMap3, TubeDomain, logStripBase3]
        rw [Complex.log_im]
        exact abs_lt.mpr ⟨by linarith only [hca.1, Real.pi_pos], hca.2⟩
      have heq : (invLogMap3 W₀ k₀).im = cutArg (W₀ k₀) := by
        rw [← cutArg_invExpMap3 hstrip k₀, invExpMap3_invLogMap3 hcut0]
      have hca_le : cutArg (W₀ k₀) ≤ 3 * (ε₀ + s) / 2 := by
        linarith only [hk₀, heq, hε₀.1, hs.1]
      refine D_dom_subset_D_edge (m5D1Domain3_subset_D_dom (Or.inr ?_))
      exact rotShift3_ballX_of_one_cutArg_le (fun k => (mobiusW_cutArg_mem hR_b hζ_u_im k).1)
        (fun k => (mobiusW_cutArg_mem hR_b hζ_u_im k).2.2)
        (by linarith only [hε₀.1, hs.1]) (by linarith only [hε₀.2, hs.2]) hca_le
    · have hW_disc_eq : W_disc u = rotShift3 ε₀ W₀ := by
        dsimp [W_disc, W₀]
        rw [mobiusW_rotShift3, zero_add]
      have hW_disc_O' : W_disc u ∈ O_ppp_KW58 := by rw [hW_disc_eq]; exact hW_disc_O
      obtain ⟨t, ht_ico, ht_eq⟩ := step2A_sphere_param hu_sph
      have hre0 : |(ζ 0 u).re| ≤ M_step2 := by
        have harc0 := arcLogSafe_re_abs_le (a := a₀) (b := b₀) (K := K) hK3 hw0 hw_half
          hρ_half hρ1 hK_ge hu_cb
        change |(((ζ_b 0).re : ℂ) + Complex.I * (Real.pi : ℂ) - arc₀ u).re| ≤ M_step2
        have hre : (((ζ_b 0).re : ℂ) + Complex.I * (Real.pi : ℂ) - arc₀ u).re =
            (ζ_b 0).re - (arc₀ u).re := by simp
        rw [hre]
        have htri : |(ζ_b 0).re - (arc₀ u).re| ≤ |(ζ_b 0).re| + |(arc₀ u).re| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (ζ_b 0).re (-(arc₀ u).re)
        have hle0 : |(ζ_b 0).re| ≤ max (|(ζ_b 0).re|) (|(ζ_b 1).re|) := le_max_left _ _
        linarith only [htri, harc0, hle0]
      have hre1 : |(ζ 1 u).re| ≤ M_step2 := by
        have harc1 := arcLogSafe_re_abs_le (a := a₁) (b := b₁) (K := K) hK3 hw0 hw_half
          hρ_half hρ1 hK_ge hu_cb
        change |(((ζ_b 1).re : ℂ) + Complex.I * (Real.pi : ℂ) - arc₁ u).re| ≤ M_step2
        have hre : (((ζ_b 1).re : ℂ) + Complex.I * (Real.pi : ℂ) - arc₁ u).re =
            (ζ_b 1).re - (arc₁ u).re := by simp
        rw [hre]
        have htri : |(ζ_b 1).re - (arc₁ u).re| ≤ |(ζ_b 1).re| + |(arc₁ u).re| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (ζ_b 1).re (-(arc₁ u).re)
        have hle1 : |(ζ_b 1).re| ≤ max (|(ζ_b 0).re|) (|(ζ_b 1).re|) := le_max_right _ _
        linarith only [htri, harc1, hle1]
      have hW_disc_edge : W_disc u ∈ D_edge := by
        by_cases ht_le : t ≤ a₁ - δ₂ / 16
        · have h_arc1_im : (arc₁ u).im ≤ η₁ := by
            have hu1 : u = Complex.exp ((2 * Real.pi * (t + 1) : ℝ) * Complex.I) := by
              rw [ht_eq, show ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
                (2 * Real.pi * t : ℝ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
                Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
            rw [hu1]
            have h_lo : b₁ + w_sm / 2 + γ ≤ t + 1 := by
              dsimp [b₁, w_sm, γ]
              linarith only [ht_ico.1, hδmin_le2, hδ2_pos]
            have h_hi : t + 1 ≤ a₁ - w_sm / 2 + 1 - γ := by
              dsimp [w_sm, γ]
              linarith only [ht_le, hδmin_le2, hδ2_pos]
            exact (arcLogSafe_im_le_outside hK0 hw0 hwb1 hρ0 hρ1 hγ0 h_lo h_hi).trans h_out_bnd
          have hζ1_edge : Real.pi - η₁ ≤ (ζ 1 u).im := by
            change Real.pi - η₁ ≤ (((ζ_b 1).re : ℂ) + Complex.I * (Real.pi : ℂ) - arc₁ u).im
            have him : (((ζ_b 1).re : ℂ) + Complex.I * (Real.pi : ℂ) - arc₁ u).im =
                Real.pi - (arc₁ u).im := by simp
            rw [him]
            linarith only [h_arc1_im]
          exact mobiusW_mem_D_edge_of_edge hR_b hε₀ hc_b hM_step2 hζ_u_im (j := 1)
            (by simpa [η₁] using hζ1_edge) hre1 (hζ_sum_eq u)
        · push Not at ht_le
          have h_arc0_im : (arc₀ u).im ≤ η₁ := by
            rw [ht_eq]
            have h_lo : b₀ + w_sm / 2 + γ ≤ t := by
              dsimp [b₀, a₁, w_sm, γ] at ht_le ⊢
              linarith only [ht_le, hδmin_le2, hδ2_pos]
            have h_hi : t ≤ a₀ - w_sm / 2 + 1 - γ := by
              dsimp [a₀, w_sm, γ]
              linarith only [ht_ico.2, hδmin_le2, hδ2_pos]
            exact (arcLogSafe_im_le_outside hK0 hw0 hwb0 hρ0 hρ1 hγ0 h_lo h_hi).trans h_out_bnd
          have hζ0_edge : Real.pi - η₁ ≤ (ζ 0 u).im := by
            change Real.pi - η₁ ≤ (((ζ_b 0).re : ℂ) + Complex.I * (Real.pi : ℂ) - arc₀ u).im
            have him : (((ζ_b 0).re : ℂ) + Complex.I * (Real.pi : ℂ) - arc₀ u).im =
                Real.pi - (arc₀ u).im := by simp
            rw [him]
            linarith only [h_arc0_im]
          exact mobiusW_mem_D_edge_of_edge hR_b hε₀ hc_b hM_step2 hζ_u_im (j := 0)
            (by simpa [η₁] using hζ0_edge) hre0 (hζ_sum_eq u)
      exact rotShift3_maps_D_edge_of_O_ppp ⟨hW_disc_edge, hW_disc_O'⟩ hs.1
        (by linarith only [hs.2, Real.pi_pos])
  have h_closed : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      rotShift3 (Real.pi / 3) (W_disc u) ∈ invExpMap3 '' TubeDomain ballXBase3 := by
    intro u hu
    dsimp [W_disc]
    rw [mobiusW_rotShift3]
    exact mobiusW_pi_div_three_mem_ballX hR_b hε₀ (hζ_im_cb hu)
  exact {
    W_star := T.W_star
    hW_star_O := T.hW_star_O
    hW_star_sum := T.hW_star_sum.le
    U_u := U_u
    hUu_open := hUu_open
    hcb_sub := hcb_sub
    W_disc := W_disc
    hW_disc_cd := hW_disc_cd
    hW_disc0 := hW_disc0
    h_sphere := h_sphere
    h_closed := h_closed
  }

private def D_2gt : Set (Fin 3 → ℂ) :=
  rotShiftUnion D_edge isOpen_D_edge m5D1Domain3_subset_D_edge
    (fun _ hW _ hs => rotShift3_maps_D_edge_of_O_ppp hW hs.1 hs.2) step2ASpec

private lemma isOpen_D_2gt : IsOpen D_2gt :=
  isOpen_rotShiftUnion isOpen_D_edge m5D1Domain3_subset_D_edge _ step2ASpec

private lemma isConnected_D_2gt : IsConnected D_2gt :=
  isConnected_rotShiftUnion isOpen_D_edge isConnected_D_edge m5D1Domain3_subset_D_edge _ step2ASpec

private lemma D_edge_subset_D_2gt : D_edge ⊆ D_2gt :=
  subset_rotShiftUnion isOpen_D_edge m5D1Domain3_subset_D_edge _ step2ASpec

private lemma m5D1Domain3_subset_D_2gt : m5D1Domain3 ⊆ D_2gt :=
  m5D1Domain3_subset_D_edge.trans D_edge_subset_D_2gt

private lemma D_2gt_subset_MO : D_2gt ⊆ m5D1Domain3 ∪ O_ppp_KW58 :=
  rotShiftUnion_subset_MO isOpen_D_edge m5D1Domain3_subset_D_edge D_edge_subset_MO _ step2ASpec

private lemma isHolomorphicExtensionDomainC_D_edge_D_2gt :
    IsHolomorphicExtensionDomainC D_edge D_2gt :=
  isHolomorphicExtensionDomainC_rotShiftUnion isOpen_D_edge isConnected_D_edge
    m5D1Domain3_subset_D_edge _ step2ASpec

private lemma rotShift3_maps_D_2gt_of_O_ppp {W : Fin 3 → ℂ}
    (hW : W ∈ D_2gt ∩ O_ppp_KW58) {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi / 2) :
    rotShift3 s W ∈ D_2gt :=
  rotShift3_maps_rotShiftUnion isOpen_D_edge m5D1Domain3_subset_D_edge _ step2ASpec hW hs0 hspi

private lemma step2ASpec_W_star (T : Step2ATarget) : (step2ASpec T).W_star = T.W_star := by
  dsimp [step2ASpec]

private lemma O_ppp_gt_two_pi_subset_D_2gt {W : Fin 3 → ℂ} (hW : W ∈ O_ppp_KW58)
    (hgt : 2 * Real.pi < ∑ k : Fin 3, cutArg (W k)) : W ∈ D_2gt := by
  have hmem := target_mem_rotShiftUnion isOpen_D_edge m5D1Domain3_subset_D_edge
    (fun _ hW' _ hs => rotShift3_maps_D_edge_of_O_ppp hW' hs.1 hs.2) step2ASpec ⟨W, hW, hgt⟩
  rwa [step2ASpec_W_star ⟨W, hW, hgt⟩] at hmem

private lemma step2B_rotShift3_ballX_of_sum_lt {Z : Fin 3 → ℂ}
    (hZ : ∀ k : Fin 3, (Z k).im ∈ Ioo 0 Real.pi)
    (hsum : ∑ k : Fin 3, (Z k).im < 2 * Real.pi) {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi / 2) :
    rotShift3 s (invExpMap3 Z) ∈ invExpMap3 '' TubeDomain ballXBase3 := by
  have hstrip : Z ∈ TubeDomain logStripBase3 := fun k => by
    dsimp [TubeDomain, logStripBase3]
    exact abs_lt.mpr ⟨by linarith only [(hZ k).1, Real.pi_pos], (hZ k).2⟩
  have hca_eq : ∀ k : Fin 3, cutArg (invExpMap3 Z k) = (Z k).im := fun k =>
    cutArg_invExpMap3 hstrip k
  have hnr : ∀ k : Fin 3, invExpMap3 Z k ∉ nonnegRealRay := fun k h => by
    have him : (invExpMap3 Z k).im = 0 := h.1
    have hneg : (invExpMap3 Z k).im < 0 := by
      dsimp [invExpMap3]
      simp only [Complex.exp_im, neg_lt_zero]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (hZ k).1 (hZ k).2)
    linarith only [him, hneg]
  have hca_shift : ∀ k : Fin 3, cutArg (invExpMap3 Z k) - s ∈ Ioo (-Real.pi) Real.pi := fun k => by
    rw [hca_eq k]
    exact ⟨by linarith only [(hZ k).1, hspi, Real.pi_pos], by linarith only [(hZ k).2, hs0]⟩
  have hrot_nr : ∀ k : Fin 3, rotShift3 s (invExpMap3 Z) k ∉ nonnegRealRay := fun k =>
    (rotShift3_cutArg (hnr k) (hca_shift k)).1
  have hrot_ca : ∀ k : Fin 3, cutArg (rotShift3 s (invExpMap3 Z) k) = (Z k).im - s := fun k => by
    dsimp [rotShift3]
    rw [(rotShift3_cutArg (hnr k) (hca_shift k)).2, hca_eq k]
  have hlt_pi : ∀ k : Fin 3, |cutArg (rotShift3 s (invExpMap3 Z) k)| < Real.pi := fun k => by
    rw [hrot_ca k]
    exact abs_lt.mpr ⟨by linarith only [(hZ k).1, hspi, Real.pi_pos],
      by linarith only [(hZ k).2, hs0]⟩
  have hsum_3 : (Z 0).im + (Z 1).im + (Z 2).im < 2 * Real.pi := by
    rw [Fin.sum_univ_three] at hsum
    linarith only [hsum]
  have hsum_abs : |cutArg (rotShift3 s (invExpMap3 Z) 0)| +
      |cutArg (rotShift3 s (invExpMap3 Z) 1)| +
      |cutArg (rotShift3 s (invExpMap3 Z) 2)| < 2 * Real.pi := by
    rw [hrot_ca 0, hrot_ca 1, hrot_ca 2]
    rcases le_total (Z 0).im s with h0 | h0 <;>
      rcases le_total (Z 1).im s with h1 | h1 <;>
      rcases le_total (Z 2).im s with h2 | h2
    · rw [abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith only [(hZ 0).1, (hZ 1).1, (hZ 2).1, hspi, Real.pi_pos]
    · rw [abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith only [(hZ 0).1, (hZ 1).1, (hZ 2).2, hspi, Real.pi_pos]
    · rw [abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith only [(hZ 0).1, (hZ 1).2, (hZ 2).1, hspi, Real.pi_pos]
    · rw [abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith only [(hZ 0).1, hsum_3, hs0]
    · rw [abs_of_nonneg (sub_nonneg.mpr h0), abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith only [(hZ 0).2, (hZ 1).1, (hZ 2).1, hspi, Real.pi_pos]
    · rw [abs_of_nonneg (sub_nonneg.mpr h0), abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith only [(hZ 1).1, hsum_3, hs0]
    · rw [abs_of_nonneg (sub_nonneg.mpr h0), abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith only [(hZ 2).1, hsum_3, hs0]
    · rw [abs_of_nonneg (sub_nonneg.mpr h0), abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith only [hsum_3, hs0]
  rw [invExpMap3_ballX_eq_cutArg]
  exact ⟨hrot_nr, hlt_pi, hsum_abs⟩

private lemma step2B_rotShift3_pi_div_three_ballX {Z : Fin 3 → ℂ}
    (hZ : ∀ k : Fin 3, (Z k).im ∈ Ioo 0 Real.pi)
    (hsum : ∑ k : Fin 3, (Z k).im ≤ 2 * Real.pi + 1 / 4) :
    rotShift3 (Real.pi / 3) (invExpMap3 Z) ∈ invExpMap3 '' TubeDomain ballXBase3 := by
  have hstrip : Z ∈ TubeDomain logStripBase3 := fun k => by
    dsimp [TubeDomain, logStripBase3]
    exact abs_lt.mpr ⟨by linarith only [(hZ k).1, Real.pi_pos], (hZ k).2⟩
  have hca_eq : ∀ k : Fin 3, cutArg (invExpMap3 Z k) = (Z k).im := fun k =>
    cutArg_invExpMap3 hstrip k
  have hnr : ∀ k : Fin 3, invExpMap3 Z k ∉ nonnegRealRay := fun k h => by
    have him : (invExpMap3 Z k).im = 0 := h.1
    have hneg : (invExpMap3 Z k).im < 0 := by
      dsimp [invExpMap3]
      simp only [Complex.exp_im, neg_lt_zero]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (hZ k).1 (hZ k).2)
    linarith only [him, hneg]
  have hca_shift : ∀ k : Fin 3,
      cutArg (invExpMap3 Z k) - Real.pi / 3 ∈ Ioo (-Real.pi) Real.pi := fun k => by
    rw [hca_eq k]
    exact ⟨by linarith only [(hZ k).1, Real.pi_pos], by linarith only [(hZ k).2, Real.pi_pos]⟩
  have hrot_nr : ∀ k : Fin 3, rotShift3 (Real.pi / 3) (invExpMap3 Z) k ∉ nonnegRealRay := fun k =>
    (rotShift3_cutArg (hnr k) (hca_shift k)).1
  have hrot_ca : ∀ k : Fin 3,
      cutArg (rotShift3 (Real.pi / 3) (invExpMap3 Z) k) = (Z k).im - Real.pi / 3 := fun k => by
    dsimp [rotShift3]
    rw [(rotShift3_cutArg (hnr k) (hca_shift k)).2, hca_eq k]
  have hlt_pi : ∀ k : Fin 3,
      |cutArg (rotShift3 (Real.pi / 3) (invExpMap3 Z) k)| < Real.pi := fun k => by
    rw [hrot_ca k]
    exact abs_lt.mpr ⟨by linarith only [(hZ k).1, Real.pi_pos],
      by linarith only [(hZ k).2, Real.pi_pos]⟩
  have hsum_3 : (Z 0).im + (Z 1).im + (Z 2).im ≤ 2 * Real.pi + 1 / 4 := by
    rw [Fin.sum_univ_three] at hsum
    linarith only [hsum]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsum_abs : |cutArg (rotShift3 (Real.pi / 3) (invExpMap3 Z) 0)| +
      |cutArg (rotShift3 (Real.pi / 3) (invExpMap3 Z) 1)| +
      |cutArg (rotShift3 (Real.pi / 3) (invExpMap3 Z) 2)| < 2 * Real.pi := by
    rw [hrot_ca 0, hrot_ca 1, hrot_ca 2]
    rcases le_total (Z 0).im (Real.pi / 3) with h0 | h0 <;>
      rcases le_total (Z 1).im (Real.pi / 3) with h1 | h1 <;>
      rcases le_total (Z 2).im (Real.pi / 3) with h2 | h2
    · rw [abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith only [(hZ 0).1, (hZ 1).1, (hZ 2).1, Real.pi_pos]
    · rw [abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith only [(hZ 0).1, (hZ 1).1, (hZ 2).2, Real.pi_pos]
    · rw [abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith only [(hZ 0).1, (hZ 1).2, (hZ 2).1, Real.pi_pos]
    · rw [abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith only [(hZ 0).1, (hZ 1).2, (hZ 2).2, Real.pi_pos]
    · rw [abs_of_nonneg (sub_nonneg.mpr h0), abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith only [(hZ 0).2, (hZ 1).1, (hZ 2).1, Real.pi_pos]
    · rw [abs_of_nonneg (sub_nonneg.mpr h0), abs_of_nonpos (sub_nonpos.mpr h1),
        abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith only [(hZ 0).2, (hZ 1).1, (hZ 2).2, Real.pi_pos]
    · rw [abs_of_nonneg (sub_nonneg.mpr h0), abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith only [(hZ 0).2, (hZ 1).2, (hZ 2).1, Real.pi_pos]
    · rw [abs_of_nonneg (sub_nonneg.mpr h0), abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonneg (sub_nonneg.mpr h2)]
      linarith only [hsum_3, hpi3]
  rw [invExpMap3_ballX_eq_cutArg]
  exact ⟨hrot_nr, hlt_pi, hsum_abs⟩

private noncomputable def step2B_zq (r : ℝ) (u : ℂ) : ℂ :=
  (1 + (r : ℂ) * u) / (1 - (r : ℂ) * u)

private noncomputable def step2B_psi (φ_m r : ℝ) (u : ℂ) : ℂ :=
  ((2 * φ_m / Real.pi : ℝ) : ℂ) * Complex.log (step2B_zq r u)

private lemma step2B_zq_denom_ne {r : ℝ} (hr0 : 0 < r) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) r⁻¹) :
    1 - (r : ℂ) * u ≠ 0 := by
  have hru : ‖(r : ℂ) * u‖ < 1 := by
    have hu' : ‖u‖ < r⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_lt_mul_of_pos_left hu' hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
  intro h
  have h1 := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * u)
  rw [h, norm_zero, norm_one] at h1
  linarith only [h1, hru]

private lemma step2B_zq_re_pos {r : ℝ} (hr0 : 0 < r) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) r⁻¹) :
    0 < (step2B_zq r u).re := by
  have hd : 1 - (r : ℂ) * u ≠ 0 := step2B_zq_denom_ne hr0 hu
  have hns : 0 < Complex.normSq (1 - (r : ℂ) * u) := Complex.normSq_pos.mpr hd
  have hru : r * ‖u‖ < 1 := by
    have hu' : ‖u‖ < r⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hu
    exact (mul_lt_mul_of_pos_left hu' hr0).trans_eq (mul_inv_cancel₀ hr0.ne')
  have hre_eq : (step2B_zq r u).re = (1 - (r * ‖u‖) ^ 2) / Complex.normSq (1 - (r : ℂ) * u) := by
    rw [step2B_zq, Complex.div_re]
    have hns_u : u.re * u.re + u.im * u.im = ‖u‖ ^ 2 := by
      rw [← Complex.normSq_apply, Complex.sq_norm]
    have hnum : (1 + (r : ℂ) * u).re * (1 - (r : ℂ) * u).re +
        (1 + (r : ℂ) * u).im * (1 - (r : ℂ) * u).im = 1 - (r * ‖u‖) ^ 2 := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.sub_im, Complex.one_im,
        Complex.mul_im, add_zero, zero_add]
      calc (1 + r * u.re) * (1 - r * u.re) + r * u.im * (0 - r * u.im)
          = 1 - r ^ 2 * (u.re * u.re + u.im * u.im) := by ring
        _ = 1 - r ^ 2 * ‖u‖ ^ 2 := by rw [hns_u]
        _ = 1 - (r * ‖u‖) ^ 2 := by ring
    rw [← add_div, hnum]
  rw [hre_eq]
  have hnum_pos : 0 < 1 - (r * ‖u‖) ^ 2 := by
    have h0 : 0 ≤ r * ‖u‖ := mul_nonneg hr0.le (norm_nonneg u)
    nlinarith only [h0, hru]
  exact div_pos hnum_pos hns

private lemma step2B_zq_im_pos {r : ℝ} (hr0 : 0 < r) {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) r⁻¹)
    (him : 0 < u.im) : 0 < (step2B_zq r u).im := by
  have hd : 1 - (r : ℂ) * u ≠ 0 := step2B_zq_denom_ne hr0 hu
  have hns : 0 < Complex.normSq (1 - (r : ℂ) * u) := Complex.normSq_pos.mpr hd
  have him_eq : (step2B_zq r u).im = (2 * r * u.im) / Complex.normSq (1 - (r : ℂ) * u) := by
    rw [step2B_zq, Complex.div_im]
    have hnum : (1 + (r : ℂ) * u).im * (1 - (r : ℂ) * u).re -
        (1 + (r : ℂ) * u).re * (1 - (r : ℂ) * u).im = 2 * r * u.im := by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.sub_im, Complex.one_im,
        Complex.mul_im, add_zero, zero_add]
      ring
    rw [← sub_div, hnum]
  rw [him_eq]
  exact div_pos (mul_pos (mul_pos (by norm_num) hr0) him) hns

private lemma step2B_psi_contDiffOn {φ_m r : ℝ} (hr0 : 0 < r) :
    ContDiffOn ℂ 1 (step2B_psi φ_m r) (Metric.ball 0 r⁻¹) := by
  have hd_log : DifferentiableOn ℂ (fun u => Complex.log (step2B_zq r u)) (Metric.ball 0 r⁻¹) := by
    intro u hu
    have hnum : DifferentiableAt ℂ (fun z => 1 + (r : ℂ) * z) u :=
      (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
    have hden : DifferentiableAt ℂ (fun z => 1 - (r : ℂ) * z) u :=
      (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
    have hzq : DifferentiableAt ℂ (step2B_zq r) u :=
      hnum.div hden (step2B_zq_denom_ne hr0 hu)
    have hslit : step2B_zq r u ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (step2B_zq_re_pos hr0 hu))
    exact ((Complex.differentiableAt_log hslit).comp u hzq).differentiableWithinAt
  have hd : DifferentiableOn ℂ (step2B_psi φ_m r) (Metric.ball 0 r⁻¹) :=
    (differentiableOn_const _).mul hd_log
  have han : AnalyticOnNhd ℂ (step2B_psi φ_m r) (Metric.ball 0 r⁻¹) :=
    hd.analyticOnNhd Metric.isOpen_ball
  intro u hu
  exact ((han u hu).contDiffAt (n := 1)).contDiffWithinAt

private lemma step2B_psi_zero (φ_m r : ℝ) : step2B_psi φ_m r 0 = 0 := by
  simp [step2B_psi, step2B_zq]

private lemma step2B_psi_abs_im_lt {φ_m r : ℝ} (hφ0 : 0 < φ_m) (hr0 : 0 < r)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) r⁻¹) :
    |(step2B_psi φ_m r u).im| < φ_m := by
  have him_eq : (step2B_psi φ_m r u).im = (2 * φ_m / Real.pi) * (step2B_zq r u).arg := by
    dsimp [step2B_psi]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]
  have harg_lt : |(step2B_zq r u).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (step2B_zq_re_pos hr0 hu))
  have hc_pos : 0 < 2 * φ_m / Real.pi := div_pos (mul_pos (by norm_num) hφ0) Real.pi_pos
  rw [him_eq, abs_mul, abs_of_pos hc_pos]
  calc (2 * φ_m / Real.pi) * |(step2B_zq r u).arg|
      < (2 * φ_m / Real.pi) * (Real.pi / 2) := mul_lt_mul_of_pos_left harg_lt hc_pos
    _ = φ_m := by field_simp [Real.pi_ne_zero]

private lemma step2B_psi_im_pos {φ_m r : ℝ} (hφ0 : 0 < φ_m) (hr0 : 0 < r)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) r⁻¹) (him : 0 < u.im) :
    0 < (step2B_psi φ_m r u).im := by
  have him_eq : (step2B_psi φ_m r u).im = (2 * φ_m / Real.pi) * (step2B_zq r u).arg := by
    dsimp [step2B_psi]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.log_im]
  have harg_pos : 0 < (step2B_zq r u).arg :=
    (arg_mem_Ioo_zero_pi_of_im_pos (step2B_zq_im_pos hr0 hu him)).1
  rw [him_eq]
  exact mul_pos (div_pos (mul_pos (by norm_num) hφ0) Real.pi_pos) harg_pos

private lemma step2B_psi_abs_re_le {φ_m r : ℝ} (hφ0 : 0 < φ_m) (hr0 : 0 < r) (hr1 : r < 1)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    |(step2B_psi φ_m r u).re| ≤ (2 * φ_m / Real.pi) * Real.log (2 / (1 - r)) := by
  have hu_le : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hru_le : ‖(r : ℂ) * u‖ ≤ r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_le_of_le_one_right hr0.le hu_le
  have h1p_ub : ‖1 + (r : ℂ) * u‖ ≤ 2 := by
    calc ‖1 + (r : ℂ) * u‖ ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * u‖ := norm_add_le _ _
      _ ≤ 1 + r := by rw [norm_one]; linarith only [hru_le]
      _ ≤ 2 := by linarith only [hr1]
  have h1p_lb : 1 - r ≤ ‖1 + (r : ℂ) * u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-(r : ℂ) * u)
    rw [show (1 : ℂ) - -(r : ℂ) * u = 1 + (r : ℂ) * u by ring, neg_mul, norm_neg, norm_one] at h
    linarith only [h, hru_le]
  have h1m_ub : ‖1 - (r : ℂ) * u‖ ≤ 2 := by
    calc ‖1 - (r : ℂ) * u‖ ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * u‖ := norm_sub_le _ _
      _ ≤ 1 + r := by rw [norm_one]; linarith only [hru_le]
      _ ≤ 2 := by linarith only [hr1]
  have h1m_lb : 1 - r ≤ ‖1 - (r : ℂ) * u‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * u)
    rw [norm_one] at h
    linarith only [h, hru_le]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h1m_pos : 0 < ‖1 - (r : ℂ) * u‖ := by linarith only [h1m_lb, h1mr]
  have hzq_pos : 0 < ‖step2B_zq r u‖ := by
    rw [step2B_zq, norm_div]
    exact div_pos (by linarith only [h1p_lb, h1mr]) h1m_pos
  have hzq_ub : ‖step2B_zq r u‖ ≤ 2 / (1 - r) := by
    rw [step2B_zq, norm_div]
    exact div_le_div₀ (by positivity) h1p_ub h1mr h1m_lb
  have hzq_lb : (2 / (1 - r))⁻¹ ≤ ‖step2B_zq r u‖ := by
    rw [inv_div, step2B_zq, norm_div]
    exact div_le_div₀ (norm_nonneg _) h1p_lb (by positivity) h1m_ub
  have hlog_le : |Real.log ‖step2B_zq r u‖| ≤ Real.log (2 / (1 - r)) := by
    rw [abs_le, ← Real.log_inv]
    exact ⟨Real.log_le_log (inv_pos.mpr (div_pos (by norm_num) h1mr)) hzq_lb,
      Real.log_le_log hzq_pos hzq_ub⟩
  have hre_eq : (step2B_psi φ_m r u).re = (2 * φ_m / Real.pi) * Real.log ‖step2B_zq r u‖ := by
    dsimp [step2B_psi]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]
  have hc_pos : 0 < 2 * φ_m / Real.pi := div_pos (mul_pos (by norm_num) hφ0) Real.pi_pos
  rw [hre_eq, abs_mul, abs_of_pos hc_pos]
  exact mul_le_mul_of_nonneg_left hlog_le hc_pos.le

private lemma step2B_psi_re_ge_of_small_im {φ_m t_b : ℝ} (hφ0 : 0 < φ_m)
    (htb0 : 0 < t_b) (htb4 : t_b ≤ 1 / 4) {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1)
    (him : |u.im| ≤ t_b) :
    let r := 1 - t_b ^ 2
    (0 ≤ u.re → (φ_m / Real.pi) * Real.log (1 / (3 * t_b ^ 2)) ≤ (step2B_psi φ_m r u).re) ∧
    (u.re < 0 → (φ_m / Real.pi) * Real.log (1 / (3 * t_b ^ 2)) ≤ -(step2B_psi φ_m r u).re) := by
  intro r
  have hr0 : 0 < r := by dsimp [r]; nlinarith only [htb0, htb4]
  have hr1 : r < 1 := by dsimp [r]; nlinarith only [htb0]
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hu_norm, one_pow]
  have hu_re_sq : 15 / 16 ≤ u.re ^ 2 := by
    have him2 : u.im ^ 2 ≤ 1 / 16 := by nlinarith only [abs_le.mp him, htb4]
    linarith only [hu_sq, him2]
  have h1p_sq : ‖1 + (r : ℂ) * u‖ ^ 2 = 1 + 2 * r * u.re + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add, add_zero]
    calc (1 + r * u.re) * (1 + r * u.re) + r * u.im * (r * u.im)
        = 1 + 2 * r * u.re + r ^ 2 * (u.re ^ 2 + u.im ^ 2) := by ring
      _ = 1 + 2 * r * u.re + r ^ 2 := by rw [hu_sq, mul_one]
  have h1m_sq : ‖1 - (r : ℂ) * u‖ ^ 2 = 1 - 2 * r * u.re + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_sub, add_zero]
    calc (1 - r * u.re) * (1 - r * u.re) + -(r * u.im) * -(r * u.im)
        = 1 - 2 * r * u.re + r ^ 2 * (u.re ^ 2 + u.im ^ 2) := by ring
      _ = 1 - 2 * r * u.re + r ^ 2 := by rw [hu_sq, mul_one]
  have hre_eq : (step2B_psi φ_m r u).re = (φ_m / Real.pi) * Real.log (‖step2B_zq r u‖ ^ 2) := by
    dsimp [step2B_psi]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re,
      Real.log_pow]
    push_cast
    ring
  have htb2 : t_b ^ 2 ≤ 1 / 16 := by nlinarith only [htb0, htb4]
  have him_sq : u.im ^ 2 ≤ t_b ^ 2 := by nlinarith only [abs_le.mp him]
  have h_pos_den : ∀ v : ℝ, 0 ≤ v → v ^ 2 + u.im ^ 2 = 1 →
      1 - 2 * r * v + r ^ 2 ≤ 3 * t_b ^ 2 := by
    intro v hv0 hvsq
    have hv_le1 : v ≤ 1 := by nlinarith only [hv0, hvsq]
    have h1mv : 1 - v ≤ t_b ^ 2 := by nlinarith only [hv0, hv_le1, hvsq, him_sq]
    calc 1 - 2 * r * v + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - v) := by ring
      _ ≤ (t_b ^ 2) ^ 2 + 2 * 1 * t_b ^ 2 := by
          have h1 : (1 - r) ^ 2 = (t_b ^ 2) ^ 2 := by dsimp [r]; ring
          have h2 : 2 * r * (1 - v) ≤ 2 * 1 * t_b ^ 2 := by
            nlinarith only [hr0, hr1, h1mv, htb0]
          linarith only [h1, h2]
      _ ≤ 3 * t_b ^ 2 := by nlinarith only [htb2, htb0]
  have hu_cb : u ∈ Metric.ball (0 : ℂ) r⁻¹ := Metric.closedBall_subset_ball
    ((one_lt_inv₀ hr0).mpr hr1) (Metric.sphere_subset_closedBall hu)
  have h1m_pos : 0 < ‖1 - (r : ℂ) * u‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (step2B_zq_denom_ne hr0 hu_cb))
  have h1p_ne : 1 + (r : ℂ) * u ≠ 0 := by
    intro h
    have := step2B_zq_denom_ne hr0 (by simpa [Metric.mem_ball, dist_zero_right] using hu_cb :
      (-u) ∈ Metric.ball (0 : ℂ) r⁻¹)
    rw [mul_neg, sub_neg_eq_add] at this
    exact this h
  have h1p_pos : 0 < ‖1 + (r : ℂ) * u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1p_ne)
  have hzq_sq : ‖step2B_zq r u‖ ^ 2 = ‖1 + (r : ℂ) * u‖ ^ 2 / ‖1 - (r : ℂ) * u‖ ^ 2 := by
    rw [step2B_zq, norm_div, div_pow]
  have hzq_pos : 0 < ‖step2B_zq r u‖ ^ 2 := by rw [hzq_sq]; exact div_pos h1p_pos h1m_pos
  have hc_pos : 0 < φ_m / Real.pi := div_pos hφ0 Real.pi_pos
  refine ⟨fun hu_nonneg => ?_, fun hu_neg => ?_⟩
  · have hnum_ge : 1 ≤ ‖1 + (r : ℂ) * u‖ ^ 2 := by
      rw [h1p_sq]; nlinarith only [hr0, hu_nonneg]
    have hden_le : ‖1 - (r : ℂ) * u‖ ^ 2 ≤ 3 * t_b ^ 2 := by
      rw [h1m_sq]; exact h_pos_den u.re hu_nonneg hu_sq
    have hratio : 1 / (3 * t_b ^ 2) ≤ ‖step2B_zq r u‖ ^ 2 := by
      rw [hzq_sq]
      exact div_le_div₀ h1p_pos.le hnum_ge (by positivity) hden_le
    rw [hre_eq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hratio) hc_pos.le
  · have hneg_re : 0 ≤ -u.re := by linarith only [hu_neg]
    have hneg_sq : (-u.re) ^ 2 + u.im ^ 2 = 1 := by linarith only [hu_sq]
    have hnum_le : ‖1 + (r : ℂ) * u‖ ^ 2 ≤ 3 * t_b ^ 2 := by
      rw [h1p_sq, show 1 + 2 * r * u.re + r ^ 2 = 1 - 2 * r * (-u.re) + r ^ 2 by ring]
      exact h_pos_den (-u.re) hneg_re hneg_sq
    have hden_ge : 1 ≤ ‖1 - (r : ℂ) * u‖ ^ 2 := by
      rw [h1m_sq]; nlinarith only [hr0, hu_neg]
    have hratio : ‖step2B_zq r u‖ ^ 2 ≤ 3 * t_b ^ 2 := by
      rw [hzq_sq]
      exact (div_le_div₀ (by positivity) hnum_le zero_lt_one hden_ge).trans_eq (div_one _)
    have hinv_ratio : 1 / (3 * t_b ^ 2) ≤ (‖step2B_zq r u‖ ^ 2)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hzq_pos hratio
    rw [hre_eq, ← mul_neg, ← Real.log_inv]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hinv_ratio) hc_pos.le

private lemma step2B_F_KW58_neg_of_large_R {W : Fin 3 → ℂ} (hneg : ∀ k : Fin 3, (W k).im < 0)
    {M_W m_im ε_sum : ℝ} (hMW : 0 < M_W) (hm : 0 < m_im)
    (hnorm : ∀ k : Fin 3, ‖W k‖ ≤ M_W) (him : ∀ k : Fin 3, m_im ≤ -(W k).im)
    (hε0 : 0 < ε_sum) (hsum_eq : ∑ k : Fin 3, (-W k).arg = 2 * Real.pi + ε_sum)
    (hε_lt : ε_sum < 3 * (m_im / (5 * M_W))) : W ∈ O_ppp_KW58 := by
  have hgt : 2 * Real.pi < ∑ k : Fin 3, (-W k).arg := by linarith only [hsum_eq, hε0]
  have hsp := R_star_W_spec hneg hgt
  let R₀ := 4 * M_W
  have hR₀_pos : 0 < R₀ := by positivity
  have harg_ge : ∀ k : Fin 3, m_im / (5 * M_W) ≤ ((R₀ : ℂ) - W k).arg := fun k => by
    let z : ℂ := (R₀ : ℂ) - W k
    have hz_re_pos : 0 < z.re := by
      have hre_le : |(W k).re| ≤ M_W := (Complex.abs_re_le_norm (W k)).trans (hnorm k)
      dsimp [z, R₀]
      linarith only [(abs_le.mp hre_le).2, hMW]
    have hz_im_pos : 0 < z.im := by
      dsimp [z]
      rw [zero_sub]
      exact neg_pos.mpr (hneg k)
    have hz_ne : z ≠ 0 := fun h => by rw [h] at hz_re_pos; simp at hz_re_pos
    have hz_norm : ‖z‖ ≤ 5 * M_W := by
      dsimp [z]
      calc ‖(R₀ : ℂ) - W k‖ ≤ ‖(R₀ : ℂ)‖ + ‖W k‖ := norm_sub_le _ _
        _ ≤ R₀ + M_W := by
            rw [Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le]
            exact add_le_add le_rfl (hnorm k)
        _ = 5 * M_W := by dsimp [R₀]; ring
    have hz_arg_nonneg : 0 ≤ z.arg := (arg_mem_Ioo_zero_pi_of_im_pos hz_im_pos).1.le
    have hz_sin_le : Real.sin z.arg ≤ z.arg := Real.sin_le hz_arg_nonneg
    have hsin_eq : Real.sin z.arg = z.im / ‖z‖ := by rw [Complex.sin_arg]
    have him_ge_k : m_im ≤ z.im := by
      dsimp [z]
      rw [zero_sub]
      exact him k
    have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hdiv : m_im / (5 * M_W) ≤ z.im / ‖z‖ :=
      div_le_div₀ (by linarith only [hm, him_ge_k]) him_ge_k hz_norm_pos hz_norm
    exact hdiv.trans (hsin_eq ▸ hz_sin_le)
  have him_R0_lt : (kw58SumLog R₀ W).im < 2 * Real.pi := by
    rw [kw58SumLog_im, Finset.sum_sub_distrib]
    have hsum_arg : 3 * (m_im / (5 * M_W)) ≤ ∑ k : Fin 3, ((R₀ : ℂ) - W k).arg := by
      rw [Fin.sum_univ_three]
      linarith only [harg_ge 0, harg_ge 1, harg_ge 2]
    linarith only [hsum_eq, hsum_arg, hε_lt]
  have hR_gt : 4 * M_W < R_star_W W := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · dsimp [R₀] at him_R0_lt
      rw [← heq, hsp.2] at him_R0_lt
      exact lt_irrefl _ him_R0_lt
    · have hmono := kw58SumLog_im_strictMono hneg hlt
      dsimp only at hmono
      rw [hsp.2] at hmono
      exact lt_irrefl _ (hmono.trans (by dsimp [R₀] at him_R0_lt; exact him_R0_lt))
  have hF_neg : F_KW58_W W < 0 := by
    rw [F_KW58_W]
    have hre_eq : (kw58SumLog (R_star_W W) W).re =
        ∑ k : Fin 3, Real.log (‖-W k‖ / ‖(R_star_W W : ℂ) - W k‖) := by
      rw [kw58SumLog, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hnw_ne : -W k ≠ 0 := fun h => by
        have : (-W k).im = 0 := by rw [h]; simp
        simp at this; linarith only [hneg k, this]
      have hRw_ne : (R_star_W W : ℂ) - W k ≠ 0 := fun h => by
        have : ((R_star_W W : ℂ) - W k).im = 0 := by rw [h]; simp
        simp at this; linarith only [hneg k, this]
      rw [Complex.sub_re, Complex.log_re, Complex.log_re,
        Real.log_div (norm_pos_iff.mpr hnw_ne).ne' (norm_pos_iff.mpr hRw_ne).ne']
    rw [hre_eq]
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      fun k _ => Real.log_neg ?_ ?_).trans_eq (by simp)
    · have hnw_ne : -W k ≠ 0 := fun h => by
        have : (-W k).im = 0 := by rw [h]; simp
        simp at this; linarith only [hneg k, this]
      exact div_pos (norm_pos_iff.mpr hnw_ne) (norm_pos_iff.mpr (fun h => by
        have : ((R_star_W W : ℂ) - W k).im = 0 := by rw [h]; simp
        simp at this; linarith only [hneg k, this]))
    · have hden_gt : 3 * M_W < ‖(R_star_W W : ℂ) - W k‖ := by
        have h1 := norm_sub_norm_le ((R_star_W W : ℂ)) (W k)
        rw [Complex.norm_real, Real.norm_of_nonneg hsp.1.le] at h1
        linarith only [h1, hR_gt, hnorm k]
      have hnum_le : ‖-W k‖ ≤ M_W := by rw [norm_neg]; exact hnorm k
      rw [div_lt_one (by linarith only [hden_gt, hMW])]
      linarith only [hnum_le, hden_gt, hMW]
  exact (F_KW58_W_lt_zero_iff hneg hgt).mpr hF_neg

private structure Step2BTarget where
  W_star : Fin 3 → ℂ
  hW_star_O : W_star ∈ O_ppp_KW58
  hW_star_sum : ∑ k : Fin 3, cutArg (W_star k) = 2 * Real.pi

private noncomputable def step2BSpec (T : Step2BTarget) : RotShiftDiscSpec D_2gt := by
  let Z_star := invLogMap3 T.W_star
  have hcut_star : T.W_star ∈ invariantCutDomain3 := T.hW_star_O.1.1
  have hinv_star : invExpMap3 Z_star = T.W_star := invExpMap3_invLogMap3 hcut_star
  have hZ_im : ∀ k : Fin 3, (Z_star k).im ∈ Ioo 0 Real.pi := fun k => by
    have hca := cutArg_O_ppp_KW58_mem_Ioo T.hW_star_O k
    dsimp [Z_star, invLogMap3]
    rw [Complex.log_im]
    exact hca
  have hZ_sum : ∑ k : Fin 3, (Z_star k).im = 2 * Real.pi := by
    have heq : ∀ k : Fin 3, (Z_star k).im = cutArg (T.W_star k) := fun k => by
      dsimp [Z_star, invLogMap3, cutArg]
      rw [Complex.log_im]
    simp_rw [heq]
    exact T.hW_star_sum
  let m₀ := min (Z_star 0).im (Real.pi - (Z_star 0).im)
  let m₁ := min (Z_star 1).im (Real.pi - (Z_star 1).im)
  let φ_m := (1 / 2) * min m₀ m₁
  have hm0_pos : 0 < m₀ := lt_min (hZ_im 0).1 (sub_pos.mpr (hZ_im 0).2)
  have hm1_pos : 0 < m₁ := lt_min (hZ_im 1).1 (sub_pos.mpr (hZ_im 1).2)
  have hφ0 : 0 < φ_m := mul_pos (by norm_num) (lt_min hm0_pos hm1_pos)
  have hφ_le_m0 : 2 * φ_m ≤ m₀ := by dsimp [φ_m]; linarith only [min_le_left m₀ m₁]
  have hφ_le_m1 : 2 * φ_m ≤ m₁ := by dsimp [φ_m]; linarith only [min_le_right m₀ m₁]
  let α := min (1 / 4 : ℝ) (min φ_m (min ((Z_star 2).im / 2) ((Real.pi - (Z_star 2).im) / 2)))
  have hα0 : 0 < α := lt_min (by norm_num) (lt_min hφ0
    (lt_min (div_pos (hZ_im 2).1 (by norm_num)) (div_pos (sub_pos.mpr (hZ_im 2).2) (by norm_num))))
  have hα4 : α ≤ 1 / 4 := min_le_left _ _
  have hα_φ : α ≤ φ_m := (min_le_right _ _).trans (min_le_left _ _)
  have hα_z2_lo : α ≤ (Z_star 2).im / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_z2_hi : α ≤ (Real.pi - (Z_star 2).im) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let α_dom := α / 4
  have hαdom_mem : α_dom ∈ Ioc (0 : ℝ) (1 / 4) :=
    ⟨by positivity, by dsimp [α_dom]; linarith only [hα4]⟩
  let L_need := |(Z_star 0).re| + |(Z_star 1).re| + |(Z_star 2).re| + domM α_dom + 4
  have hL_pos : 0 < L_need := by
    have hdm := domM_pos hαdom_mem.1 (by linarith only [hαdom_mem.2])
    dsimp [L_need]
    positivity
  let t_b := min (1 / 8 : ℝ) ((1 / 2) * Real.exp (-(Real.pi / φ_m) * L_need))
  have htb0 : 0 < t_b := lt_min (by norm_num) (by positivity)
  have htb8 : t_b ≤ 1 / 8 := min_le_left _ _
  have htb4 : t_b ≤ 1 / 4 := htb8.trans (by norm_num)
  let r := 1 - t_b ^ 2
  have hr_half : 1 / 2 < r := by dsimp [r]; nlinarith only [htb0, htb8]
  have hr0 : 0 < r := by linarith only [hr_half]
  have hr1 : r < 1 := by dsimp [r]; nlinarith only [htb0]
  have h_psi_ge : L_need ≤ (φ_m / Real.pi) * Real.log (1 / (3 * t_b ^ 2)) := by
    have htb_le_exp : t_b ≤ (1 / 2) * Real.exp (-(Real.pi / φ_m) * L_need) := min_le_right _ _
    have h3tb2 : 3 * t_b ^ 2 ≤ Real.exp (-(Real.pi / φ_m) * L_need) := by
      have hsq : t_b ^ 2 ≤ ((1 / 2) * Real.exp (-(Real.pi / φ_m) * L_need)) ^ 2 :=
        sq_le_sq' (by linarith only [htb0, Real.exp_pos (-(Real.pi / φ_m) * L_need)]) htb_le_exp
      have hexp_le1 : Real.exp (-(Real.pi / φ_m) * L_need) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos Real.pi_pos hφ0).le)
          hL_pos.le
      have hhexp :
          Real.exp (-(Real.pi / φ_m) * L_need) ^ 2 ≤ Real.exp (-(Real.pi / φ_m) * L_need) := by
        nlinarith only [Real.exp_pos (-(Real.pi / φ_m) * L_need), hexp_le1]
      calc 3 * t_b ^ 2 ≤ 3 * ((1 / 4) * Real.exp (-(Real.pi / φ_m) * L_need) ^ 2) := by
            linarith only [hsq]
        _ ≤ (3 / 4) * Real.exp (-(Real.pi / φ_m) * L_need) := by linarith only [hhexp]
        _ ≤ Real.exp (-(Real.pi / φ_m) * L_need) := by
            linarith only [Real.exp_pos (-(Real.pi / φ_m) * L_need)]
    have hlog_ge : (Real.pi / φ_m) * L_need ≤ Real.log (1 / (3 * t_b ^ 2)) := by
      have hinv : Real.exp ((Real.pi / φ_m) * L_need) ≤ 1 / (3 * t_b ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        calc Real.exp ((Real.pi / φ_m) * L_need) * (3 * t_b ^ 2)
            ≤ Real.exp ((Real.pi / φ_m) * L_need) * Real.exp (-(Real.pi / φ_m) * L_need) :=
              mul_le_mul_of_nonneg_left h3tb2 (Real.exp_pos _).le
          _ = 1 := by
              rw [← Real.exp_add, show (Real.pi / φ_m) * L_need + -(Real.pi / φ_m) * L_need = 0 by
                ring, Real.exp_zero]
      calc (Real.pi / φ_m) * L_need = Real.log (Real.exp ((Real.pi / φ_m) * L_need)) :=
            (Real.log_exp _).symm
        _ ≤ Real.log (1 / (3 * t_b ^ 2)) := Real.log_le_log (Real.exp_pos _) hinv
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (div_pos hφ0 Real.pi_pos).le
    calc L_need = (φ_m / Real.pi) * ((Real.pi / φ_m) * L_need) := by
          field_simp [hφ0.ne', Real.pi_ne_zero]
      _ ≤ (φ_m / Real.pi) * Real.log (1 / (3 * t_b ^ 2)) := hmul
  let R_re_bnd := (2 * φ_m / Real.pi) * Real.log (2 / (1 - r))
  let M_re_max := |(Z_star 0).re| + |(Z_star 1).re| + |(Z_star 2).re| + R_re_bnd + 1
  let M_W := Real.exp M_re_max
  have hMW_pos : 0 < M_W := Real.exp_pos _
  have hα_lt_pi2 : α < Real.pi / 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith only [hα4, hpi3]
  have hsinα_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith only [hα_lt_pi2, Real.pi_pos])
  let m_im := Real.exp (-M_re_max) * Real.sin α
  have hm_pos : 0 < m_im := mul_pos (Real.exp_pos _) hsinα_pos
  let δ := min (α / 2) (m_im / (5 * M_W))
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_α : δ ≤ α / 2 := min_le_left _ _
  have hδ_le_1 : δ ≤ 1 := hδ_le_α.trans (by linarith only [hα4])
  have hδ_le_4 : δ ≤ 1 / 4 := hδ_le_α.trans (by linarith only [hα4])
  have hδ_le_m : δ ≤ m_im / (5 * M_W) := min_le_right _ _
  let Z : Fin 3 → ℂ → ℂ := fun k u => match k with
    | 0 => Z_star 0 + step2B_psi φ_m r u
    | 1 => Z_star 1 - step2B_psi φ_m r u
    | 2 => Z_star 2 + (δ : ℂ) * u
  let U_u := Metric.ball (0 : ℂ) r⁻¹
  have hUu_open : IsOpen U_u := Metric.isOpen_ball
  have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u :=
    Metric.closedBall_subset_ball ((one_lt_inv₀ hr0).mpr hr1)
  have hZ_im_cb : ∀ {u : ℂ}, u ∈ Metric.closedBall (0 : ℂ) 1 →
      ∀ k : Fin 3, (Z k u).im ∈ Ioo α (Real.pi - α) := fun {u} hu => by
    have hu_ball : u ∈ Metric.ball (0 : ℂ) r⁻¹ := hcb_sub hu
    have hpsi := step2B_psi_abs_im_lt hφ0 hr0 hu_ball
    have hpsi_bnd := abs_lt.mp hpsi
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hu_im : |u.im| ≤ 1 := (Complex.abs_im_le_norm u).trans hu_norm
    have hδu : |δ * u.im| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ0]
      exact mul_le_of_le_one_right hδ0.le hu_im
    have hδu_bnd := abs_le.mp hδu
    have h0 : (Z 0 u).im ∈ Ioo α (Real.pi - α) := by
      have him : (Z 0 u).im = (Z_star 0).im + (step2B_psi φ_m r u).im := rfl
      rw [him]
      have hlo : 2 * φ_m ≤ (Z_star 0).im := hφ_le_m0.trans (min_le_left _ _)
      have hhi : 2 * φ_m ≤ Real.pi - (Z_star 0).im := hφ_le_m0.trans (min_le_right _ _)
      exact ⟨by linarith only [hlo, hα_φ, hpsi_bnd.1], by linarith only [hhi, hα_φ, hpsi_bnd.2]⟩
    have h1 : (Z 1 u).im ∈ Ioo α (Real.pi - α) := by
      have him : (Z 1 u).im = (Z_star 1).im - (step2B_psi φ_m r u).im := rfl
      rw [him]
      have hlo : 2 * φ_m ≤ (Z_star 1).im := hφ_le_m1.trans (min_le_left _ _)
      have hhi : 2 * φ_m ≤ Real.pi - (Z_star 1).im := hφ_le_m1.trans (min_le_right _ _)
      exact ⟨by linarith only [hlo, hα_φ, hpsi_bnd.2], by linarith only [hhi, hα_φ, hpsi_bnd.1]⟩
    have h2 : (Z 2 u).im ∈ Ioo α (Real.pi - α) := by
      have him : (Z 2 u).im = (Z_star 2).im + δ * u.im := by dsimp [Z]; simp
      rw [him]
      exact ⟨by linarith only [hα_z2_lo, hδ_le_α, hδu_bnd.1, hα0],
        by linarith only [hα_z2_hi, hδ_le_α, hδu_bnd.2, hα0]⟩
    intro k
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  have hZ_im_pi : ∀ {u : ℂ}, u ∈ Metric.closedBall (0 : ℂ) 1 →
      ∀ k : Fin 3, (Z k u).im ∈ Ioo 0 Real.pi := fun hu k =>
    ⟨hα0.trans (hZ_im_cb hu k).1, (hZ_im_cb hu k).2.trans (sub_lt_self Real.pi hα0)⟩
  have hZ_sum_eq : ∀ u : ℂ, ∑ k : Fin 3, (Z k u).im = 2 * Real.pi + δ * u.im := fun u => by
    rw [Fin.sum_univ_three]
    have him0 : (Z 0 u).im = (Z_star 0).im + (step2B_psi φ_m r u).im := rfl
    have him1 : (Z 1 u).im = (Z_star 1).im - (step2B_psi φ_m r u).im := rfl
    have him2 : (Z 2 u).im = (Z_star 2).im + δ * u.im := by dsimp [Z]; simp
    rw [Fin.sum_univ_three] at hZ_sum
    linarith only [him0, him1, him2, hZ_sum]
  let W_disc : ℂ → Fin 3 → ℂ := fun u => invExpMap3 (fun k => Z k u)
  have hcd_psi := step2B_psi_contDiffOn (φ_m := φ_m) hr0
  have hW_disc_cd : ContDiffOn ℂ 1 W_disc U_u := by
    refine contDiffOn_pi.mpr fun k => ?_
    have hcd_Zk : ContDiffOn ℂ 1 (Z k) U_u := by
      have h0 : ContDiffOn ℂ 1 (Z 0) U_u := contDiffOn_const.add hcd_psi
      have h1 : ContDiffOn ℂ 1 (Z 1) U_u := contDiffOn_const.sub hcd_psi
      have h2 : ContDiffOn ℂ 1 (Z 2) U_u :=
        contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)
      match k with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
    exact (Complex.contDiff_exp.comp_contDiffOn hcd_Zk).neg
  have hW_disc0 : W_disc 0 = T.W_star := by
    have hZ0 : (fun k => Z k 0) = Z_star := by
      ext k
      fin_cases k <;> simp [Z, step2B_psi_zero]
    dsimp [W_disc]
    rw [hZ0, hinv_star]
  have h_sphere : ∀ s ∈ Icc (0 : ℝ) (Real.pi / 3),
      ∀ u ∈ Metric.sphere (0 : ℂ) 1, rotShift3 s (W_disc u) ∈ D_2gt := by
    intro s hs u hu_sph
    have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hu_sph
    have hZ_u_pi := hZ_im_pi hu_cb
    have hZ_u_cb := hZ_im_cb hu_cb
    by_cases him_neg : u.im < -t_b
    · refine m5D1Domain3_subset_D_2gt (Or.inr ?_)
      refine step2B_rotShift3_ballX_of_sum_lt hZ_u_pi ?_ hs.1 (by linarith only [hs.2, Real.pi_pos])
      rw [hZ_sum_eq u]
      nlinarith only [hδ0, htb0, him_neg]
    · push Not at him_neg
      by_cases him_pos : t_b < u.im
      · have hnorm_u : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb
        have hpsi_re : |(step2B_psi φ_m r u).re| ≤ R_re_bnd :=
          step2B_psi_abs_re_le hφ0 hr0 hr1 hu_cb
        have hre_bnd : ∀ k : Fin 3, |(Z k u).re| ≤ M_re_max := fun k => by
          have hure : |u.re| ≤ 1 := (Complex.abs_re_le_norm u).trans hnorm_u
          have hδu : |δ * u.re| ≤ 1 := by
            rw [abs_mul, abs_of_pos hδ0]
            exact (mul_le_of_le_one_left (abs_nonneg _) hδ_le_1).trans hure
          fin_cases k
          · have hre : (Z 0 u).re = (Z_star 0).re + (step2B_psi φ_m r u).re := rfl
            rw [hre]
            have htri := abs_add_le (Z_star 0).re (step2B_psi φ_m r u).re
            dsimp [M_re_max]
            linarith only [htri, hpsi_re, abs_nonneg (Z_star 1).re, abs_nonneg (Z_star 2).re]
          · have hre : (Z 1 u).re = (Z_star 1).re - (step2B_psi φ_m r u).re := rfl
            rw [hre]
            have htri : |(Z_star 1).re - (step2B_psi φ_m r u).re| ≤
                |(Z_star 1).re| + |(step2B_psi φ_m r u).re| := by
              simpa [sub_eq_add_neg, abs_neg] using
                abs_add_le (Z_star 1).re (-(step2B_psi φ_m r u).re)
            dsimp [M_re_max]
            linarith only [htri, hpsi_re, abs_nonneg (Z_star 0).re, abs_nonneg (Z_star 2).re]
          · have hre : (Z 2 u).re = (Z_star 2).re + δ * u.re := by dsimp [Z]; simp
            rw [hre]
            have htri := abs_add_le (Z_star 2).re (δ * u.re)
            have hrb_nn : 0 ≤ R_re_bnd := by
              have hdiv : 1 ≤ 2 / (1 - r) := by
                rw [one_le_div (sub_pos.mpr hr1)]; linarith only [hr0]
              exact mul_nonneg (div_pos (mul_pos (by norm_num) hφ0) Real.pi_pos).le
                (Real.log_nonneg hdiv)
            dsimp [M_re_max]
            linarith only [htri, hδu, hrb_nn, abs_nonneg (Z_star 0).re, abs_nonneg (Z_star 1).re]
        have hW_neg : ∀ k : Fin 3, (W_disc u k).im < 0 := fun k => by
          dsimp [W_disc, invExpMap3]
          simp only [Complex.exp_im, neg_lt_zero]
          exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (hZ_u_pi k).1 (hZ_u_pi k).2)
        have hW_norm : ∀ k : Fin 3, ‖W_disc u k‖ ≤ M_W := fun k => by
          dsimp [W_disc, invExpMap3, M_W]
          rw [norm_neg, Complex.norm_exp, Real.exp_le_exp]
          exact (le_abs_self _).trans (hre_bnd k)
        have hW_im : ∀ k : Fin 3, m_im ≤ -(W_disc u k).im := fun k => by
          have him_eq : -(W_disc u k).im = Real.exp (Z k u).re * Real.sin (Z k u).im := by
            dsimp [W_disc, invExpMap3]; simp [Complex.exp_im]
          have hexp_ge : Real.exp (-M_re_max) ≤ Real.exp (Z k u).re := by
            rw [Real.exp_le_exp]
            exact (abs_le.mp (hre_bnd k)).1
          have hsin_ge : Real.sin α ≤ Real.sin (Z k u).im := by
            have hk_cb := hZ_u_cb k
            rcases le_total (Z k u).im (Real.pi / 2) with hle | hge
            · exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith only [hα0, Real.pi_pos], hα_lt_pi2.le⟩
                ⟨by linarith only [hk_cb.1, hα0, Real.pi_pos], hle⟩ hk_cb.1.le
            · rw [← Real.sin_pi_sub (Z k u).im]
              exact Real.strictMonoOn_sin.monotoneOn
                ⟨by linarith only [hα0, Real.pi_pos], hα_lt_pi2.le⟩
                ⟨by linarith only [hk_cb.2, hα0, Real.pi_pos], by linarith only [hge]⟩
                (by linarith only [hk_cb.2])
          rw [him_eq]
          exact mul_le_mul hexp_ge hsin_ge hsinα_pos.le (Real.exp_pos _).le
        have hstrip : (fun k => Z k u) ∈ TubeDomain logStripBase3 := fun k => by
          dsimp [TubeDomain, logStripBase3]
          exact abs_lt.mpr ⟨by linarith only [(hZ_u_pi k).1, Real.pi_pos], (hZ_u_pi k).2⟩
        have hsum_arg : ∑ k : Fin 3, (-W_disc u k).arg = 2 * Real.pi + δ * u.im := by
          have hca_eq : ∀ k : Fin 3, (-W_disc u k).arg = (Z k u).im := fun k =>
            cutArg_invExpMap3 hstrip k
          simp_rw [hca_eq]
          exact hZ_sum_eq u
        have hε_pos : 0 < δ * u.im := mul_pos hδ0 (lt_trans htb0 him_pos)
        have hu_im_le : u.im ≤ 1 :=
          (abs_le.mp ((Complex.abs_im_le_norm u).trans hnorm_u)).2
        have hε_lt : δ * u.im < 3 * (m_im / (5 * M_W)) := by
          have h1 : δ * u.im ≤ δ := mul_le_of_le_one_right hδ0.le hu_im_le
          have hdiv_pos : 0 < m_im / (5 * M_W) := div_pos hm_pos (by positivity)
          linarith only [h1, hδ_le_m, hdiv_pos]
        have hW_O : W_disc u ∈ O_ppp_KW58 :=
          step2B_F_KW58_neg_of_large_R hW_neg hMW_pos hm_pos hW_norm hW_im hε_pos hsum_arg hε_lt
        have hW_gt : 2 * Real.pi < ∑ k : Fin 3, cutArg (W_disc u k) := by
          change 2 * Real.pi < ∑ k : Fin 3, (-W_disc u k).arg
          rw [hsum_arg]
          linarith only [hε_pos]
        exact rotShift3_maps_D_2gt_of_O_ppp ⟨O_ppp_gt_two_pi_subset_D_2gt hW_O hW_gt, hW_O⟩ hs.1
          (by linarith only [hs.2, Real.pi_pos])
      · push Not at him_pos
        have him_abs : |u.im| ≤ t_b := abs_le.mpr ⟨him_neg, him_pos⟩
        have h_of_him_s :
            (∀ k : Fin 3, (Z k u).im - s ∈ Ioo α_dom (Real.pi - α_dom)) →
              rotShift3 s (W_disc u) ∈ D_2gt := by
          intro him_s
          have hnorm_u : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb
          have hδu : |δ * u.re| ≤ 1 := by
            rw [abs_mul, abs_of_pos hδ0]
            exact (mul_le_of_le_one_left (abs_nonneg _) hδ_le_1).trans
              ((Complex.abs_re_le_norm u).trans hnorm_u)
          have hψ := step2B_psi_re_ge_of_small_im hφ0 htb0 htb4 hu_sph him_abs
          have h_inv_comm : ∀ (σ : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ),
              permInv3 σ (invExpMap3 W) = invExpMap3 (permInv3 σ W) := fun σ W => by
            ext k
            simp [permInv3_eq_comp, invExpMap3]
          rcases le_or_gt 0 u.re with hu_nn | hu_neg
          · have hψ_ge : L_need ≤ (step2B_psi φ_m r u).re := h_psi_ge.trans (hψ.1 hu_nn)
            let Zs : Fin 3 → ℂ := fun k => Z k u - (s : ℂ) * Complex.I
            let Z' := permInv3 (domQ 0)⁻¹ Zs
            let θc := (Z 0 u).im - s
            have hθc_mem : θc ∈ Ioo (α_dom / 2) (Real.pi - α_dom) :=
              ⟨by linarith only [(him_s 0).1, hαdom_mem.1], (him_s 0).2⟩
            have hZ'_dom : Z' ∈ domW' α_dom θc := by
              have hsw01 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
                Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
              have h0i : (Z' 0).im = (Z 2 u).im - s := by
                dsimp [Z']; rw [domQ_inv_apply 0 Zs 0]; simp [Zs]
              have h1i : (Z' 1).im = (Z 1 u).im - s := by
                dsimp [Z']; rw [domQ_inv_apply 0 Zs 1, hsw01]; simp [Zs]
              have h2i : (Z' 2).im = (Z 0 u).im - s := by
                dsimp [Z']; rw [domQ_inv_apply 0 Zs 2]; simp [Zs]
              have h0r : (Z' 0).re = (Z 2 u).re := by
                dsimp [Z']; rw [domQ_inv_apply 0 Zs 0]; simp [Zs]
              have h1r : (Z' 1).re = (Z 1 u).re := by
                dsimp [Z']; rw [domQ_inv_apply 0 Zs 1, hsw01]; simp [Zs]
              have h2r : (Z' 2).re = (Z 0 u).re := by
                dsimp [Z']; rw [domQ_inv_apply 0 Zs 2]; simp [Zs]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · rw [h0i]; exact ⟨(hαdom_mem.1).trans (him_s 2).1, (him_s 2).2⟩
              · rw [h1i]; exact ⟨(hαdom_mem.1).trans (him_s 1).1, (him_s 1).2⟩
              · rw [h2i]; exact hθc_mem
              · rw [h2i]; simp only [θc, sub_self, abs_zero]; linarith only [hαdom_mem.1]
              · rw [h0r, h1r, h2r]
                have hre0 : (Z 0 u).re = (Z_star 0).re + (step2B_psi φ_m r u).re := rfl
                have hre1 : (Z 1 u).re = (Z_star 1).re - (step2B_psi φ_m r u).re := rfl
                have hre2 : (Z 2 u).re = (Z_star 2).re + δ * u.re := by dsimp [Z]; simp
                have ha0 := abs_le.mp (le_refl |(Z_star 0).re|)
                have ha1 := abs_le.mp (le_refl |(Z_star 1).re|)
                have ha2 := abs_le.mp (le_refl |(Z_star 2).re|)
                have hdu := abs_le.mp hδu
                dsimp [L_need] at hψ_ge
                have hdm : 0 < domM α_dom := domM_pos hαdom_mem.1 (by linarith only [hαdom_mem.2])
                have hmax : max (Z 2 u).re (Z 1 u).re < (Z 0 u).re - domM α_dom - 1 :=
                  max_lt
                    (by linarith only [hre0, hre2, ha0.1, ha2.2, hdu.2, hψ_ge,
                      abs_nonneg (Z_star 1).re])
                    (by linarith only [hre0, hre1, ha0.1, ha1.2, hψ_ge, hdm,
                      abs_nonneg (Z_star 0).re, abs_nonneg (Z_star 1).re,
                      abs_nonneg (Z_star 2).re])
                linarith only [hmax]
            have heq : rotShift3 s (W_disc u) = permInv3 (domQ 0) (invExpMap3 Z') := by
              dsimp [W_disc, Z']
              rw [invExpMap3_rotShift3_comp, h_inv_comm, permInv3_inv_right']
            rw [heq]
            exact D_edge_subset_D_2gt (D_dom_subset_D_edge
              (mem_D_dom_of_domW' hαdom_mem hθc_mem 0 hZ'_dom))
          · have hψ_ge : L_need ≤ -(step2B_psi φ_m r u).re := h_psi_ge.trans (hψ.2 hu_neg)
            let Zs : Fin 3 → ℂ := fun k => Z k u - (s : ℂ) * Complex.I
            let Z' := permInv3 (domQ 1)⁻¹ Zs
            let θc := (Z 1 u).im - s
            have hθc_mem : θc ∈ Ioo (α_dom / 2) (Real.pi - α_dom) :=
              ⟨by linarith only [(him_s 1).1, hαdom_mem.1], (him_s 1).2⟩
            have hZ'_dom : Z' ∈ domW' α_dom θc := by
              have hsw10 : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
                Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
              have h0i : (Z' 0).im = (Z 0 u).im - s := by
                dsimp [Z']; rw [domQ_inv_apply 1 Zs 0, hsw10]; simp [Zs]
              have h1i : (Z' 1).im = (Z 2 u).im - s := by
                dsimp [Z']; rw [domQ_inv_apply 1 Zs 1]; simp [Zs]
              have h2i : (Z' 2).im = (Z 1 u).im - s := by
                dsimp [Z']; rw [domQ_inv_apply 1 Zs 2]; simp [Zs]
              have h0r : (Z' 0).re = (Z 0 u).re := by
                dsimp [Z']; rw [domQ_inv_apply 1 Zs 0, hsw10]; simp [Zs]
              have h1r : (Z' 1).re = (Z 2 u).re := by
                dsimp [Z']; rw [domQ_inv_apply 1 Zs 1]; simp [Zs]
              have h2r : (Z' 2).re = (Z 1 u).re := by
                dsimp [Z']; rw [domQ_inv_apply 1 Zs 2]; simp [Zs]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · rw [h0i]; exact ⟨(hαdom_mem.1).trans (him_s 0).1, (him_s 0).2⟩
              · rw [h1i]; exact ⟨(hαdom_mem.1).trans (him_s 2).1, (him_s 2).2⟩
              · rw [h2i]; exact hθc_mem
              · rw [h2i]; simp only [θc, sub_self, abs_zero]; linarith only [hαdom_mem.1]
              · rw [h0r, h1r, h2r]
                have hre0 : (Z 0 u).re = (Z_star 0).re + (step2B_psi φ_m r u).re := rfl
                have hre1 : (Z 1 u).re = (Z_star 1).re - (step2B_psi φ_m r u).re := rfl
                have hre2 : (Z 2 u).re = (Z_star 2).re + δ * u.re := by dsimp [Z]; simp
                have ha0 := abs_le.mp (le_refl |(Z_star 0).re|)
                have ha1 := abs_le.mp (le_refl |(Z_star 1).re|)
                have ha2 := abs_le.mp (le_refl |(Z_star 2).re|)
                have hdu := abs_le.mp hδu
                dsimp [L_need] at hψ_ge
                have hdm : 0 < domM α_dom := domM_pos hαdom_mem.1 (by linarith only [hαdom_mem.2])
                have hmax : max (Z 0 u).re (Z 2 u).re < (Z 1 u).re - domM α_dom - 1 :=
                  max_lt
                    (by linarith only [hre0, hre1, ha0.2, ha1.1, hψ_ge, hdm,
                      abs_nonneg (Z_star 0).re, abs_nonneg (Z_star 1).re,
                      abs_nonneg (Z_star 2).re])
                    (by linarith only [hre1, hre2, ha1.1, ha2.2, hdu.2, hψ_ge,
                      abs_nonneg (Z_star 0).re])
                linarith only [hmax]
            have heq : rotShift3 s (W_disc u) = permInv3 (domQ 1) (invExpMap3 Z') := by
              dsimp [W_disc, Z']
              rw [invExpMap3_rotShift3_comp, h_inv_comm, permInv3_inv_right']
            rw [heq]
            exact D_edge_subset_D_2gt (D_dom_subset_D_edge
              (mem_D_dom_of_domW' hαdom_mem hθc_mem 1 hZ'_dom))
        rcases le_or_gt s (α / 2) with hs_le | hs_gt
        · exact h_of_him_s fun k =>
            ⟨by dsimp [α_dom]; linarith only [(hZ_u_cb k).1, hs_le, hα0],
             by dsimp [α_dom]; linarith only [(hZ_u_cb k).2, hs.1, hα0]⟩
        · by_cases h_small : ∃ k₀ : Fin 3, (Z k₀ u).im - s ≤ α_dom
          · obtain ⟨k₀, hk₀⟩ := h_small
            have hstrip : (fun k => Z k u) ∈ TubeDomain logStripBase3 := fun k => by
              dsimp [TubeDomain, logStripBase3]
              exact abs_lt.mpr ⟨by linarith only [(hZ_u_pi k).1, Real.pi_pos], (hZ_u_pi k).2⟩
            have hca : ∀ k : Fin 3, cutArg (W_disc u k) ∈ Ioo 0 Real.pi := fun k => by
              dsimp [W_disc]
              rw [cutArg_invExpMap3 hstrip k]
              exact hZ_u_pi k
            have hnr : ∀ k : Fin 3, W_disc u k ∉ nonnegRealRay := fun k h => by
              have him : (W_disc u k).im = 0 := h.1
              have hneg : (W_disc u k).im < 0 := by
                dsimp [W_disc, invExpMap3]
                simp only [Complex.exp_im, neg_lt_zero]
                exact mul_pos (Real.exp_pos _)
                  (Real.sin_pos_of_pos_of_lt_pi (hZ_u_pi k).1 (hZ_u_pi k).2)
              linarith only [him, hneg]
            have hca_le : cutArg (W_disc u k₀) ≤ 3 * s / 2 := by
              have hca_eq : cutArg (W_disc u k₀) = (Z k₀ u).im := by
                dsimp [W_disc]
                exact cutArg_invExpMap3 hstrip k₀
              rw [hca_eq]
              dsimp [α_dom] at hk₀
              linarith only [hk₀, hs_gt]
            exact m5D1Domain3_subset_D_2gt (Or.inr
              (rotShift3_ballX_of_one_cutArg_le hca hnr (lt_trans (by positivity) hs_gt)
                (by linarith only [hs.2, Real.pi_pos]) hca_le))
          · push Not at h_small
            exact h_of_him_s fun k =>
              ⟨h_small k, by dsimp [α_dom]; linarith only [(hZ_u_cb k).2, hs.1, hα0]⟩
  have h_closed : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      rotShift3 (Real.pi / 3) (W_disc u) ∈ invExpMap3 '' TubeDomain ballXBase3 := by
    intro u hu
    refine step2B_rotShift3_pi_div_three_ballX (hZ_im_pi hu) ?_
    rw [hZ_sum_eq u]
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hu_im : u.im ≤ 1 := (abs_le.mp ((Complex.abs_im_le_norm u).trans hu_norm)).2
    have h1 : δ * u.im ≤ δ := mul_le_of_le_one_right hδ0.le hu_im
    linarith only [h1, hδ_le_4]
  exact {
    W_star := T.W_star
    hW_star_O := T.hW_star_O
    hW_star_sum := T.hW_star_sum.ge
    U_u := U_u
    hUu_open := hUu_open
    hcb_sub := hcb_sub
    W_disc := W_disc
    hW_disc_cd := hW_disc_cd
    hW_disc0 := hW_disc0
    h_sphere := h_sphere
    h_closed := h_closed
  }

private lemma step2BSpec_W_star (T : Step2BTarget) : (step2BSpec T).W_star = T.W_star := by
  dsimp [step2BSpec]

private def D_MO : Set (Fin 3 → ℂ) :=
  rotShiftUnion D_2gt isOpen_D_2gt m5D1Domain3_subset_D_2gt
    (fun _ hW _ hs => rotShift3_maps_D_2gt_of_O_ppp hW hs.1 hs.2) step2BSpec

private lemma D_2gt_subset_D_MO : D_2gt ⊆ D_MO :=
  subset_rotShiftUnion isOpen_D_2gt m5D1Domain3_subset_D_2gt _ step2BSpec

private lemma D_MO_subset_MO : D_MO ⊆ m5D1Domain3 ∪ O_ppp_KW58 :=
  rotShiftUnion_subset_MO isOpen_D_2gt m5D1Domain3_subset_D_2gt D_2gt_subset_MO _ step2BSpec

private lemma MO_subset_D_MO : m5D1Domain3 ∪ O_ppp_KW58 ⊆ D_MO := by
  intro W hW
  rcases hW with hD1 | hO
  · exact D_2gt_subset_D_MO (m5D1Domain3_subset_D_2gt hD1)
  · rcases lt_trichotomy (∑ k : Fin 3, cutArg (W k)) (2 * Real.pi) with hlt | heq | hgt
    · refine D_2gt_subset_D_MO (m5D1Domain3_subset_D_2gt (Or.inr ?_))
      have hnr : ∀ k : Fin 3, W k ∉ nonnegRealRay := fun k h => by
        have := h.1
        linarith only [hO.2 k, this]
      have hca : ∀ k : Fin 3, cutArg (W k) ∈ Ioo 0 Real.pi := cutArg_O_ppp_KW58_mem_Ioo hO
      have h_abs : ∀ k : Fin 3, |cutArg (W k)| = cutArg (W k) := fun k =>
        abs_of_pos (hca k).1
      rw [invExpMap3_ballX_eq_cutArg]
      refine ⟨hnr, fun k => by rw [h_abs k]; exact (hca k).2, ?_⟩
      rw [h_abs 0, h_abs 1, h_abs 2]
      rw [Fin.sum_univ_three] at hlt
      exact hlt
    · have hmem := target_mem_rotShiftUnion isOpen_D_2gt m5D1Domain3_subset_D_2gt
        (fun _ hW' _ hs => rotShift3_maps_D_2gt_of_O_ppp hW' hs.1 hs.2) step2BSpec ⟨W, hO, heq⟩
      rwa [step2BSpec_W_star ⟨W, hO, heq⟩] at hmem
    · exact D_2gt_subset_D_MO (O_ppp_gt_two_pi_subset_D_2gt hO hgt)

private lemma D_MO_eq : D_MO = m5D1Domain3 ∪ O_ppp_KW58 :=
  Set.Subset.antisymm D_MO_subset_MO MO_subset_D_MO

private lemma isHolomorphicExtensionDomainC_D_2gt_D_MO :
    IsHolomorphicExtensionDomainC D_2gt D_MO :=
  isHolomorphicExtensionDomainC_rotShiftUnion isOpen_D_2gt isConnected_D_2gt
    m5D1Domain3_subset_D_2gt _ step2BSpec

private lemma isHolomorphicExtensionDomainC_m5D1Domain3_MO :
    IsHolomorphicExtensionDomainC m5D1Domain3 (m5D1Domain3 ∪ O_ppp_KW58) := by
  rw [← D_MO_eq]
  exact isHolomorphicExtensionDomainC_trans
    (isHolomorphicExtensionDomainC_trans isHolomorphicExtensionDomainC_m5D1Domain3_D_dom
      isHolomorphicExtensionDomainC_D_dom_D_edge)
    (isHolomorphicExtensionDomainC_trans isHolomorphicExtensionDomainC_D_edge_D_2gt
      isHolomorphicExtensionDomainC_D_2gt_D_MO)

theorem isHolomorphicExtensionDomainC_m5D1Domain3_m5SameSignExtDomain3 :
    IsHolomorphicExtensionDomainC m5D1Domain3 m5SameSignExtDomain3 := by
  have h := isHolomorphicExtensionDomainC_union_conjInv3_disjoint isOpen_m5D1Domain3
    isConnected_m5D1Domain3.nonempty (fun _ hW => m5D1Domain3_conj_invariant hW)
    isHolomorphicExtensionDomainC_m5D1Domain3_MO disjoint_O_ppp_KW58_conjInv3_image
  have heq : m5SameSignExtDomain3 =
      m5D1Domain3 ∪ O_ppp_KW58 ∪ conjInv3 '' O_ppp_KW58 := by
    rw [m5SameSignExtDomain3, O_mmm_KW58_eq_conjInv3_image]
  rwa [heq]

end QFT

end
