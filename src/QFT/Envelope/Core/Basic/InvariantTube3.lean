import QFT.FreeField.Fock
import QFT.Envelope.Core.Basic.SpinorDescent3

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma mem_invariantTube11D3_of_kwRootCond3 {W : Fin 3 → ℂ}
    (hW : W ∈ invariantAlgSet3) (hcond : kwRootCond3 W) :
    W ∈ invariantTube11D3 := by
  rcases hcond with ⟨r₁, r₂, hsum, hprod, hr₁_not, hr₂_not, harg_eq,
    hd01, hd02, hd11, hd12⟩
  have hW0_ne : W 0 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW.1
  have hW1_ne : W 1 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW.2.1
  have hr₁_ne : r₁ ≠ 0 := ne_zero_of_notMem_nonnegRealRay hr₁_not
  have hr₂_ne : r₂ ≠ 0 := ne_zero_of_notMem_nonnegRealRay hr₂_not
  have hcW0 := cutArg_mem_Ioo hW.1
  have hcW1 := cutArg_mem_Ioo hW.2.1
  have hcr1 := cutArg_mem_Ioo hr₁_not
  have hcr2 := cutArg_mem_Ioo hr₂_not
  let A₀ : ℝ := Real.pi - cutArg (W 0)
  let A₁ : ℝ := Real.pi - cutArg (W 1)
  let R₁ : ℝ := Real.pi - cutArg r₁
  let R₂ : ℝ := Real.pi - cutArg r₂
  have hA₀ : 0 < A₀ ∧ A₀ < 2 * Real.pi := ⟨by linarith [hcW0.2], by linarith [hcW0.1]⟩
  have hA₁ : 0 < A₁ ∧ A₁ < 2 * Real.pi := ⟨by linarith [hcW1.2], by linarith [hcW1.1]⟩
  have hR₁ : 0 < R₁ ∧ R₁ < 2 * Real.pi := ⟨by linarith [hcr1.2], by linarith [hcr1.1]⟩
  have hR₂ : 0 < R₂ ∧ R₂ < 2 * Real.pi := ⟨by linarith [hcr2.2], by linarith [hcr2.1]⟩
  have h_sum_A : A₀ + A₁ = R₁ + R₂ := by dsimp [A₀, A₁, R₁, R₂]; linarith
  have h_d01 : |A₀ - R₁| < Real.pi := by
    have : A₀ - R₁ = -(cutArg (W 0) - cutArg r₁) := by dsimp [A₀, R₁]; ring
    rw [this, abs_neg]
    exact hd01
  have h_d11 : |A₁ - R₁| < Real.pi := by
    have : A₁ - R₁ = -(cutArg (W 1) - cutArg r₁) := by dsimp [A₁, R₁]; ring
    rw [this, abs_neg]
    exact hd11
  let lo : ℝ := max 0 (max (A₀ - Real.pi) (max (R₁ - Real.pi) (R₁ - A₁)))
  let hi : ℝ := min Real.pi (min A₀ (min R₁ (Real.pi + R₁ - A₁)))
  have h_lo_lt_hi : lo < hi := by
    rcases abs_lt.mp h_d01 with ⟨h01_l, h01_r⟩
    rcases abs_lt.mp h_d11 with ⟨h11_l, h11_r⟩
    have hlt_pi : lo < Real.pi := by
      dsimp [lo]
      exact max_lt Real.pi_pos (max_lt (by linarith [hA₀.2])
        (max_lt (by linarith [hR₁.2]) (by linarith)))
    have hlt_A0 : lo < A₀ := by
      dsimp [lo]
      exact max_lt hA₀.1 (max_lt (by linarith [Real.pi_pos])
        (max_lt (by linarith) (by linarith [hR₂.1])))
    have hlt_R1 : lo < R₁ := by
      dsimp [lo]
      exact max_lt hR₁.1 (max_lt (by linarith)
        (max_lt (by linarith [Real.pi_pos]) (by linarith [hA₁.1])))
    have hlt_pRA : lo < Real.pi + R₁ - A₁ := by
      dsimp [lo]
      exact max_lt (by linarith) (max_lt (by linarith [hR₂.2])
        (max_lt (by linarith [hA₁.2]) (by linarith [Real.pi_pos])))
    dsimp [hi]
    exact lt_min hlt_pi (lt_min hlt_A0 (lt_min hlt_R1 hlt_pRA))
  let α₁ : ℝ := (lo + hi) / 2
  have hα₁_lo : lo < α₁ := by dsimp [α₁]; linarith
  have hα₁_hi : α₁ < hi := by dsimp [α₁]; linarith
  let β₁ : ℝ := A₀ - α₁
  let β₂ : ℝ := R₁ - α₁
  let α₂ : ℝ := A₁ - β₂
  have hα₁_Ioo : α₁ ∈ Set.Ioo 0 Real.pi := by
    have h0 : 0 ≤ lo := le_max_left _ _
    have hp : hi ≤ Real.pi := min_le_left _ _
    exact ⟨lt_of_le_of_lt h0 hα₁_lo, lt_of_lt_of_le hα₁_hi hp⟩
  have hβ₁_Ioo : β₁ ∈ Set.Ioo 0 Real.pi := by
    have hlo : A₀ - Real.pi ≤ lo := le_trans (le_max_left _ _) (le_max_right _ _)
    have hhi : hi ≤ A₀ := le_trans (min_le_right _ _) (min_le_left _ _)
    exact ⟨by dsimp [β₁]; linarith, by dsimp [β₁]; linarith⟩
  have hβ₂_Ioo : β₂ ∈ Set.Ioo 0 Real.pi := by
    have hlo : R₁ - Real.pi ≤ lo :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hhi : hi ≤ R₁ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    exact ⟨by dsimp [β₂]; linarith, by dsimp [β₂]; linarith⟩
  have hα₂_Ioo : α₂ ∈ Set.Ioo 0 Real.pi := by
    have hlo : R₁ - A₁ ≤ lo :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hhi : hi ≤ Real.pi + R₁ - A₁ :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hα2_eq : α₂ = A₁ - R₁ + α₁ := by dsimp [α₂, β₂]; ring
    exact ⟨by linarith, by linarith⟩
  let ζ₁ : ℂ := Complex.exp (-(α₁ : ℂ) * Complex.I)
  let ζ₂ : ℂ := (‖W 0‖ : ℂ) * Complex.exp (-(β₁ : ℂ) * Complex.I)
  let ξ₂ : ℂ := (‖r₁‖ : ℂ) * Complex.exp (-(β₂ : ℂ) * Complex.I)
  let ξ₁ : ℂ := ((‖W 1‖ / ‖r₁‖ : ℝ) : ℂ) * Complex.exp (-(α₂ : ℂ) * Complex.I)
  have hW0_norm_pos : 0 < ‖W 0‖ := norm_pos_iff.mpr hW0_ne
  have hW1_norm_pos : 0 < ‖W 1‖ := norm_pos_iff.mpr hW1_ne
  have hr1_norm_pos : 0 < ‖r₁‖ := norm_pos_iff.mpr hr₁_ne
  have hζ₁_im : 0 < -ζ₁.im := exp_real_mul_I_im_pos hα₁_Ioo.1 hα₁_Ioo.2
  have hζ₂_im : 0 < -ζ₂.im := by
    have him : ζ₂.im = ‖W 0‖ * (Complex.exp (-(β₁ : ℂ) * Complex.I)).im := by
      simp [ζ₂, Complex.mul_im]
    rw [him, neg_mul_eq_mul_neg]
    exact mul_pos hW0_norm_pos (exp_real_mul_I_im_pos hβ₁_Ioo.1 hβ₁_Ioo.2)
  have hξ₂_im : 0 < -ξ₂.im := by
    have him : ξ₂.im = ‖r₁‖ * (Complex.exp (-(β₂ : ℂ) * Complex.I)).im := by
      simp [ξ₂, Complex.mul_im]
    rw [him, neg_mul_eq_mul_neg]
    exact mul_pos hr1_norm_pos (exp_real_mul_I_im_pos hβ₂_Ioo.1 hβ₂_Ioo.2)
  have hξ₁_im : 0 < -ξ₁.im := by
    have him : ξ₁.im = (‖W 1‖ / ‖r₁‖) * (Complex.exp (-(α₂ : ℂ) * Complex.I)).im := by
      simp [ξ₁, Complex.mul_im]
    rw [him, neg_mul_eq_mul_neg]
    exact mul_pos (div_pos hW1_norm_pos hr1_norm_pos)
      (exp_real_mul_I_im_pos hα₂_Ioo.1 hα₂_Ioo.2)
  have hζ₁ζ₂ : ζ₁ * ζ₂ = W 0 := by
    have hmul : ζ₁ * ζ₂ = (‖W 0‖ : ℂ) * Complex.exp (-(A₀ : ℂ) * Complex.I) := by
      dsimp [ζ₁, ζ₂]
      have h_ab : α₁ + β₁ = A₀ := by dsimp [β₁]; ring
      calc Complex.exp (-(α₁ : ℂ) * Complex.I) *
            ((‖W 0‖ : ℂ) * Complex.exp (-(β₁ : ℂ) * Complex.I))
          = (‖W 0‖ : ℂ) * (Complex.exp (-(α₁ : ℂ) * Complex.I) *
              Complex.exp (-(β₁ : ℂ) * Complex.I)) := by ring
        _ = (‖W 0‖ : ℂ) * Complex.exp (-((α₁ + β₁ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = _ := by rw [h_ab]
    rw [hmul]
    exact neg_norm_mul_exp_neg_sub_pi (W 0) rfl
  have hξ₁ξ₂ : ξ₁ * ξ₂ = W 1 := by
    have hmul : ξ₁ * ξ₂ = (‖W 1‖ : ℂ) * Complex.exp (-(A₁ : ℂ) * Complex.I) := by
      dsimp [ξ₁, ξ₂]
      have h_ab : α₂ + β₂ = A₁ := by dsimp [α₂]; ring
      have h_nr : ((‖W 1‖ / ‖r₁‖ : ℝ) : ℂ) * (‖r₁‖ : ℂ) = (‖W 1‖ : ℂ) := by
        norm_cast
        exact div_mul_cancel₀ _ hr1_norm_pos.ne'
      calc ((‖W 1‖ / ‖r₁‖ : ℝ) : ℂ) * Complex.exp (-(α₂ : ℂ) * Complex.I) *
            ((‖r₁‖ : ℂ) * Complex.exp (-(β₂ : ℂ) * Complex.I))
          = (((‖W 1‖ / ‖r₁‖ : ℝ) : ℂ) * (‖r₁‖ : ℂ)) *
              (Complex.exp (-(α₂ : ℂ) * Complex.I) *
                Complex.exp (-(β₂ : ℂ) * Complex.I)) := by ring
        _ = (‖W 1‖ : ℂ) * Complex.exp (-((α₂ + β₂ : ℝ) : ℂ) * Complex.I) := by
            rw [h_nr, ← Complex.exp_add]; congr 2; push_cast; ring
        _ = _ := by rw [h_ab]
    rw [hmul]
    exact neg_norm_mul_exp_neg_sub_pi (W 1) rfl
  have hζ₁ξ₂ : ζ₁ * ξ₂ = r₁ := by
    have hmul : ζ₁ * ξ₂ = (‖r₁‖ : ℂ) * Complex.exp (-(R₁ : ℂ) * Complex.I) := by
      dsimp [ζ₁, ξ₂]
      have h_ab : α₁ + β₂ = R₁ := by dsimp [β₂]; ring
      calc Complex.exp (-(α₁ : ℂ) * Complex.I) *
            ((‖r₁‖ : ℂ) * Complex.exp (-(β₂ : ℂ) * Complex.I))
          = (‖r₁‖ : ℂ) * (Complex.exp (-(α₁ : ℂ) * Complex.I) *
              Complex.exp (-(β₂ : ℂ) * Complex.I)) := by ring
        _ = (‖r₁‖ : ℂ) * Complex.exp (-((α₁ + β₂ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
        _ = _ := by rw [h_ab]
    rw [hmul]
    exact neg_norm_mul_exp_neg_sub_pi r₁ rfl
  have hζ₂ξ₁ : ζ₂ * ξ₁ = r₂ := by
    have h_nr : ‖W 0‖ * (‖W 1‖ / ‖r₁‖) = ‖r₂‖ := by
      have hnorm : ‖r₁‖ * ‖r₂‖ = ‖W 0‖ * ‖W 1‖ := by
        rw [← norm_mul, ← norm_mul, hprod]
      field_simp [hr1_norm_pos.ne']
      linarith
    have hmul : ζ₂ * ξ₁ = (‖r₂‖ : ℂ) * Complex.exp (-(R₂ : ℂ) * Complex.I) := by
      dsimp [ζ₂, ξ₁]
      have h_ab : β₁ + α₂ = R₂ := by
        have : β₁ + α₂ = A₀ + A₁ - R₁ := by dsimp [β₁, α₂, β₂]; ring
        linarith [h_sum_A]
      calc ((‖W 0‖ : ℂ) * Complex.exp (-(β₁ : ℂ) * Complex.I)) *
            (((‖W 1‖ / ‖r₁‖ : ℝ) : ℂ) * Complex.exp (-(α₂ : ℂ) * Complex.I))
          = ((‖W 0‖ * (‖W 1‖ / ‖r₁‖) : ℝ) : ℂ) *
              (Complex.exp (-(β₁ : ℂ) * Complex.I) *
                Complex.exp (-(α₂ : ℂ) * Complex.I)) := by push_cast; ring
        _ = (‖r₂‖ : ℂ) * Complex.exp (-((β₁ + α₂ : ℝ) : ℂ) * Complex.I) := by
            rw [h_nr, ← Complex.exp_add]; congr 2; push_cast; ring
        _ = _ := by rw [h_ab]
    rw [hmul]
    exact neg_norm_mul_exp_neg_sub_pi r₂ rfl
  refine ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁_im, hζ₂_im, hξ₁_im, hξ₂_im, hζ₁ζ₂.symm, hξ₁ξ₂.symm, ?_⟩
  calc W 2 = W 0 + W 1 + (W 2 - W 0 - W 1) := by ring
    _ = ζ₁ * ζ₂ + ξ₁ * ξ₂ + (r₁ + r₂) := by rw [hζ₁ζ₂, hξ₁ξ₂, hsum]
    _ = ζ₁ * ζ₂ + ξ₁ * ξ₂ + (ζ₁ * ξ₂ + ζ₂ * ξ₁) := by rw [hζ₁ξ₂, hζ₂ξ₁]
    _ = (ζ₁ + ξ₁) * (ζ₂ + ξ₂) := by ring

private lemma exists_roots_near {W₀ : Fin 3 → ℂ} {r₁₀ r₂₀ : ℂ}
    (hr_sum : r₁₀ + r₂₀ = W₀ 2 - W₀ 0 - W₀ 1) (hr_prod : r₁₀ * r₂₀ = W₀ 0 * W₀ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ W : Fin 3 → ℂ, W ∈ Metric.ball W₀ δ → ∃ r₁ r₂ : ℂ,
      r₁ + r₂ = W 2 - W 0 - W 1 ∧ r₁ * r₂ = W 0 * W 1 ∧ ‖r₁ - r₁₀‖ < ε ∧ ‖r₂ - r₂₀‖ < ε := by
  let B : (Fin 3 → ℂ) → ℂ := fun W => W 2 - W 0 - W 1
  let Δ : (Fin 3 → ℂ) → ℂ := fun W => (W 2 - W 0 - W 1) ^ 2 - 4 * (W 0 * W 1)
  have hB_cont : Continuous B :=
    ((continuous_apply 2).sub (continuous_apply 0)).sub (continuous_apply 1)
  have hΔ_cont : Continuous Δ :=
    (hB_cont.pow 2).sub (continuous_const.mul ((continuous_apply 0).mul (continuous_apply 1)))
  let δ₀ : ℂ := r₁₀ - r₂₀
  have hδ₀_sq : δ₀ ^ 2 = Δ W₀ := by
    dsimp [δ₀, Δ]
    calc (r₁₀ - r₂₀) ^ 2 = (r₁₀ + r₂₀) ^ 2 - 4 * (r₁₀ * r₂₀) := by ring
      _ = (W₀ 2 - W₀ 0 - W₀ 1) ^ 2 - 4 * (W₀ 0 * W₀ 1) := by rw [hr_sum, hr_prod]
  have h_r1_0 : r₁₀ = (B W₀ + δ₀) / 2 := by
    dsimp [δ₀, B]
    linear_combination hr_sum / 2
  have h_r2_0 : r₂₀ = (B W₀ - δ₀) / 2 := by
    dsimp [δ₀, B]
    linear_combination hr_sum / 2
  obtain ⟨ηB, hηB_pos, hηB⟩ := Metric.continuousAt_iff.mp hB_cont.continuousAt ε hε
  by_cases hδ₀_z : δ₀ = 0
  · obtain ⟨ηΔ, hηΔ_pos, hηΔ⟩ :=
      Metric.continuousAt_iff.mp hΔ_cont.continuousAt (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨min ηB ηΔ, lt_min hηB_pos hηΔ_pos, fun W hW => ?_⟩
    have hBW : ‖B W - B W₀‖ < ε :=
      by simpa [dist_eq_norm] using hηB ((min_le_left _ _).trans_lt' hW)
    have hΔW : ‖Δ W - Δ W₀‖ < ε ^ 2 :=
      by simpa [dist_eq_norm] using hηΔ ((min_le_right _ _).trans_lt' hW)
    have hΔ₀_0 : Δ W₀ = 0 := by rw [← hδ₀_sq, hδ₀_z, zero_pow (by decide)]
    rw [hΔ₀_0, sub_zero] at hΔW
    obtain ⟨d, hd_sq⟩ := complex_exists_sq (Δ W)
    have hd_norm : ‖d‖ < ε := by
      have hsq : ‖d‖ ^ 2 < ε ^ 2 := by
        simpa [← norm_pow, hd_sq] using hΔW
      exact (sq_lt_sq₀ (norm_nonneg d) hε.le).mp hsq
    refine ⟨(B W + d) / 2, (B W - d) / 2, by dsimp [B]; ring, ?_, ?_, ?_⟩
    · dsimp [B]
      calc ((B W + d) / 2) * ((B W - d) / 2) = (B W ^ 2 - d ^ 2) / 4 := by ring
        _ = (B W ^ 2 - Δ W) / 4 := by rw [hd_sq]
        _ = W 0 * W 1 := by dsimp [B, Δ]; ring
    · rw [h_r1_0, hδ₀_z, add_zero]
      calc ‖(B W + d) / 2 - B W₀ / 2‖
          = ‖(B W - B W₀) / 2 + d / 2‖ := by congr 1; ring
        _ ≤ ‖(B W - B W₀) / 2‖ + ‖d / 2‖ := norm_add_le _ _
        _ = ‖B W - B W₀‖ / 2 + ‖d‖ / 2 := by rw [norm_div, norm_div, Complex.norm_two]
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
    · rw [h_r2_0, hδ₀_z, sub_zero]
      calc ‖(B W - d) / 2 - B W₀ / 2‖
          = ‖(B W - B W₀) / 2 - d / 2‖ := by congr 1; ring
        _ ≤ ‖(B W - B W₀) / 2‖ + ‖d / 2‖ := norm_sub_le _ _
        _ = ‖B W - B W₀‖ / 2 + ‖d‖ / 2 := by rw [norm_div, norm_div, Complex.norm_two]
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
  · have hδ₀_pos : 0 < ‖δ₀‖ := norm_pos_iff.mpr hδ₀_z
    obtain ⟨ηΔ, hηΔ_pos, hηΔ⟩ :=
      Metric.continuousAt_iff.mp hΔ_cont.continuousAt (‖δ₀‖ * ε) (mul_pos hδ₀_pos hε)
    refine ⟨min ηB ηΔ, lt_min hηB_pos hηΔ_pos, fun W hW => ?_⟩
    have hBW : ‖B W - B W₀‖ < ε :=
      by simpa [dist_eq_norm] using hηB ((min_le_left _ _).trans_lt' hW)
    have hΔW : ‖Δ W - Δ W₀‖ < ‖δ₀‖ * ε :=
      by simpa [dist_eq_norm] using hηΔ ((min_le_right _ _).trans_lt' hW)
    obtain ⟨d, hd_sq⟩ := complex_exists_sq (Δ W)
    have h_diff_prod : (d - δ₀) * (d + δ₀) = Δ W - Δ W₀ := by
      rw [← hδ₀_sq, ← hd_sq]
      ring
    have h_max : ‖δ₀‖ ≤ ‖d + δ₀‖ ∨ ‖δ₀‖ ≤ ‖d - δ₀‖ := by
      have htri : 2 * ‖δ₀‖ ≤ ‖d + δ₀‖ + ‖d - δ₀‖ := by
        have h2 : 2 * ‖δ₀‖ = ‖(d + δ₀) - (d - δ₀)‖ := by
          have : (d + δ₀) - (d - δ₀) = (2 : ℂ) * δ₀ := by ring
          rw [this, norm_mul, Complex.norm_two]
        rw [h2]
        exact norm_sub_le _ _
      by_contra h_both
      push Not at h_both
      linarith
    have h_choice : ∃ d' : ℂ, d' ^ 2 = Δ W ∧ ‖d' - δ₀‖ < ε := by
      rcases h_max with h_plus | h_minus
      · refine ⟨d, hd_sq, ?_⟩
        have hmul_lt : ‖d - δ₀‖ * ‖δ₀‖ < ε * ‖δ₀‖ := by
          calc ‖d - δ₀‖ * ‖δ₀‖ ≤ ‖d - δ₀‖ * ‖d + δ₀‖ :=
                mul_le_mul_of_nonneg_left h_plus (norm_nonneg _)
            _ = ‖(d - δ₀) * (d + δ₀)‖ := (norm_mul _ _).symm
            _ = ‖Δ W - Δ W₀‖ := by rw [h_diff_prod]
            _ < ‖δ₀‖ * ε := hΔW
            _ = ε * ‖δ₀‖ := mul_comm _ _
        exact lt_of_mul_lt_mul_right hmul_lt hδ₀_pos.le
      · refine ⟨-d, by rw [neg_sq]; exact hd_sq, ?_⟩
        have h_eq_neg : ‖-d - δ₀‖ = ‖d + δ₀‖ := by
          rw [← norm_neg (-d - δ₀)]
          congr 1
          ring
        rw [h_eq_neg]
        have hmul_lt : ‖d + δ₀‖ * ‖δ₀‖ < ε * ‖δ₀‖ := by
          calc ‖d + δ₀‖ * ‖δ₀‖ ≤ ‖d + δ₀‖ * ‖d - δ₀‖ :=
                mul_le_mul_of_nonneg_left h_minus (norm_nonneg _)
            _ = ‖(d - δ₀) * (d + δ₀)‖ := by rw [mul_comm, norm_mul]
            _ = ‖Δ W - Δ W₀‖ := by rw [h_diff_prod]
            _ < ‖δ₀‖ * ε := hΔW
            _ = ε * ‖δ₀‖ := mul_comm _ _
        exact lt_of_mul_lt_mul_right hmul_lt hδ₀_pos.le
    rcases h_choice with ⟨d', hd'_sq, hd'_lt⟩
    refine ⟨(B W + d') / 2, (B W - d') / 2, by dsimp [B]; ring, ?_, ?_, ?_⟩
    · dsimp [B]
      calc ((B W + d') / 2) * ((B W - d') / 2) = (B W ^ 2 - d' ^ 2) / 4 := by ring
        _ = (B W ^ 2 - Δ W) / 4 := by rw [hd'_sq]
        _ = W 0 * W 1 := by dsimp [B, Δ]; ring
    · rw [h_r1_0]
      calc ‖(B W + d') / 2 - (B W₀ + δ₀) / 2‖
          = ‖(B W - B W₀) / 2 + (d' - δ₀) / 2‖ := by congr 1; ring
        _ ≤ ‖(B W - B W₀) / 2‖ + ‖(d' - δ₀) / 2‖ := norm_add_le _ _
        _ = ‖B W - B W₀‖ / 2 + ‖d' - δ₀‖ / 2 := by rw [norm_div, norm_div, Complex.norm_two]
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε
    · rw [h_r2_0]
      calc ‖(B W - d') / 2 - (B W₀ - δ₀) / 2‖
          = ‖(B W - B W₀) / 2 - (d' - δ₀) / 2‖ := by congr 1; ring
        _ ≤ ‖(B W - B W₀) / 2‖ + ‖(d' - δ₀) / 2‖ := norm_sub_le _ _
        _ = ‖B W - B W₀‖ / 2 + ‖d' - δ₀‖ / 2 := by rw [norm_div, norm_div, Complex.norm_two]
        _ < ε / 2 + ε / 2 := by linarith
        _ = ε := add_halves ε

private lemma kw_cutArg_sum_int_mul_two_pi {W : Fin 3 → ℂ} (hW : W ∈ invariantAlgSet3)
    {r₁ r₂ : ℂ} (hr_prod : r₁ * r₂ = W 0 * W 1) :
    ∃ k : ℤ, cutArg (W 0) + cutArg (W 1) - (cutArg r₁ + cutArg r₂) = (2 * Real.pi) * (k : ℝ) := by
  have hW0_ne : W 0 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW.1
  have hW1_ne : W 1 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW.2.1
  have hr_ne : r₁ * r₂ ≠ 0 := by rw [hr_prod]; exact mul_ne_zero hW0_ne hW1_ne
  have hr1_ne : r₁ ≠ 0 := left_ne_zero_of_mul hr_ne
  have hr2_ne : r₂ ≠ 0 := right_ne_zero_of_mul hr_ne
  have h_norm_eq : ‖W 0‖ * ‖W 1‖ = ‖r₁‖ * ‖r₂‖ := by
    rw [← norm_mul, ← norm_mul, hr_prod]
  have h_norm_pos : (‖W 0‖ * ‖W 1‖ : ℂ) ≠ 0 := by
    norm_cast
    exact mul_pos (norm_pos_iff.mpr hW0_ne) (norm_pos_iff.mpr hW1_ne) |>.ne'
  have h_prod_exp :
      (‖W 0‖ * ‖W 1‖ : ℂ) * Complex.exp (((cutArg (W 0) + cutArg (W 1) : ℝ) : ℂ) * Complex.I) =
        (‖r₁‖ * ‖r₂‖ : ℂ) * Complex.exp (((cutArg r₁ + cutArg r₂ : ℝ) : ℂ) * Complex.I) := by
    calc (‖W 0‖ * ‖W 1‖ : ℂ) *
          Complex.exp (((cutArg (W 0) + cutArg (W 1) : ℝ) : ℂ) * Complex.I)
        = ((‖W 0‖ : ℂ) * (‖W 1‖ : ℂ)) *
            (Complex.exp ((cutArg (W 0) : ℂ) * Complex.I) *
              Complex.exp ((cutArg (W 1) : ℂ) * Complex.I)) := by
            push_cast
            rw [add_mul, Complex.exp_add]
      _ = ((‖W 0‖ : ℂ) * Complex.exp ((cutArg (W 0) : ℂ) * Complex.I)) *
            ((‖W 1‖ : ℂ) * Complex.exp ((cutArg (W 1) : ℂ) * Complex.I)) := by ring
      _ = (-W 0) * (-W 1) := by rw [norm_mul_exp_cutArg (W 0), norm_mul_exp_cutArg (W 1)]
      _ = (-r₁) * (-r₂) := by linear_combination -hr_prod
      _ = ((‖r₁‖ : ℂ) * Complex.exp ((cutArg r₁ : ℂ) * Complex.I)) *
            ((‖r₂‖ : ℂ) * Complex.exp ((cutArg r₂ : ℂ) * Complex.I)) := by
            rw [norm_mul_exp_cutArg r₁, norm_mul_exp_cutArg r₂]
      _ = ((‖r₁‖ : ℂ) * (‖r₂‖ : ℂ)) *
            (Complex.exp ((cutArg r₁ : ℂ) * Complex.I) *
              Complex.exp ((cutArg r₂ : ℂ) * Complex.I)) := by ring
      _ = (‖r₁‖ * ‖r₂‖ : ℂ) *
            Complex.exp (((cutArg r₁ + cutArg r₂ : ℝ) : ℂ) * Complex.I) := by
            push_cast
            rw [add_mul, Complex.exp_add]
  have h_exp_eq :
      Complex.exp (((cutArg (W 0) + cutArg (W 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((cutArg r₁ + cutArg r₂ : ℝ) : ℂ) * Complex.I) := by
    have h_norm_c : (‖W 0‖ : ℂ) * (‖W 1‖ : ℂ) = (‖r₁‖ : ℂ) * (‖r₂‖ : ℂ) := by
      exact_mod_cast h_norm_eq
    have h_norm_ne : (‖W 0‖ : ℂ) * (‖W 1‖ : ℂ) ≠ 0 := by simpa using h_norm_pos
    rw [← h_norm_c] at h_prod_exp
    have h_exp_mul : (‖W 0‖ : ℂ) * (‖W 1‖ : ℂ) *
          Complex.exp (((cutArg (W 0) + cutArg (W 1) : ℝ) : ℂ) * Complex.I) =
        (‖W 0‖ : ℂ) * (‖W 1‖ : ℂ) *
          Complex.exp (((cutArg r₁ + cutArg r₂ : ℝ) : ℂ) * Complex.I) := by
      simpa [Complex.ofReal_mul] using h_prod_exp
    exact mul_left_cancel₀ h_norm_ne h_exp_mul
  have h_one :
      Complex.exp (((cutArg (W 0) + cutArg (W 1) - (cutArg r₁ + cutArg r₂) : ℝ) : ℂ) * Complex.I) =
        1 := by
    calc Complex.exp
          (((cutArg (W 0) + cutArg (W 1) - (cutArg r₁ + cutArg r₂) : ℝ) : ℂ) * Complex.I)
        = Complex.exp (((cutArg (W 0) + cutArg (W 1) : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((cutArg r₁ + cutArg r₂ : ℝ) : ℂ) * Complex.I))⁻¹ := by
            rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
      _ = 1 := by rw [h_exp_eq, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  rcases Complex.exp_eq_one_iff.mp h_one with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hk_mul := congrArg (fun z : ℂ => z * (-Complex.I)) hk
  have hre : cutArg (W 0) + cutArg (W 1) - (cutArg r₁ + cutArg r₂) =
      (k : ℝ) * (2 * Real.pi) := by
    have h_eq_c : ((cutArg (W 0) + cutArg (W 1) - (cutArg r₁ + cutArg r₂) : ℝ) : ℂ) =
        ((k : ℝ) * (2 * Real.pi) : ℝ) := by
      calc ((cutArg (W 0) + cutArg (W 1) - (cutArg r₁ + cutArg r₂) : ℝ) : ℂ)
          = (((cutArg (W 0) + cutArg (W 1) - (cutArg r₁ + cutArg r₂) : ℝ) : ℂ) * Complex.I) *
              (-Complex.I) := by
              rw [mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one]
        _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) * (-Complex.I) := hk_mul
        _ = ((k : ℂ) * (2 * Real.pi : ℂ)) := by
            calc ((k : ℂ) * (2 * Real.pi * Complex.I)) * (-Complex.I)
                = ((k : ℂ) * (2 * Real.pi : ℂ)) * (-(Complex.I * Complex.I)) := by ring
              _ = (k : ℂ) * (2 * Real.pi : ℂ) := by rw [Complex.I_mul_I, neg_neg, mul_one]
        _ = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
    exact Complex.ofReal_inj.mp h_eq_c
  linarith

private lemma cutArg_diff_ne_pi_of_invariantAlgSet3 {W : Fin 3 → ℂ} (hW : W ∈ invariantAlgSet3)
    {r₁ r₂ : ℂ} (hsum : r₁ + r₂ = W 2 - W 0 - W 1) (hprod : r₁ * r₂ = W 0 * W 1) :
    |cutArg (W 0) - cutArg r₁| ≠ Real.pi ∧ |cutArg (W 0) - cutArg r₂| ≠ Real.pi ∧
      |cutArg (W 1) - cutArg r₁| ≠ Real.pi ∧ |cutArg (W 1) - cutArg r₂| ≠ Real.pi := by
  have hW0_ne : W 0 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW.1
  have hW1_ne : W 1 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW.2.1
  have hr_ne : r₁ * r₂ ≠ 0 := by rw [hprod]; exact mul_ne_zero hW0_ne hW1_ne
  have hr1_ne : r₁ ≠ 0 := left_ne_zero_of_mul hr_ne
  have hr2_ne : r₂ ≠ 0 := right_ne_zero_of_mul hr_ne
  have h_w0_abs : ∀ r s : ℂ, r + s = W 2 - W 0 - W 1 → r * s = W 0 * W 1 →
      r ≠ 0 → |cutArg (W 0) - cutArg r| ≠ Real.pi := by
    intro r s hrs hrp hr0 habs
    have h_exp : Complex.exp (((cutArg r - cutArg (W 0) : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases abs_eq Real.pi_pos.le |>.mp habs with hpos | hneg
      · have : cutArg r - cutArg (W 0) = -Real.pi := by linarith
        rw [this, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
          inv_neg, inv_one]
      · have : cutArg r - cutArg (W 0) = Real.pi := by linarith
        rw [this, Complex.exp_pi_mul_I]
    let s₀ : ℝ := ‖r‖ / ‖W 0‖
    have hs₀_pos : 0 < s₀ := div_pos (norm_pos_iff.mpr hr0) (norm_pos_iff.mpr hW0_ne)
    have hr_rel : r = -(s₀ : ℂ) * W 0 := by
      have hr_e := norm_mul_exp_cutArg r
      have hw_e := norm_mul_exp_cutArg (W 0)
      have h_mul : (s₀ : ℂ) * (-W 0) * (-1) = -r := by
        calc (s₀ : ℂ) * (-W 0) * (-1)
            = ((‖r‖ / ‖W 0‖ : ℝ) : ℂ) *
                ((‖W 0‖ : ℂ) * Complex.exp ((cutArg (W 0) : ℂ) * Complex.I)) *
                Complex.exp (((cutArg r - cutArg (W 0) : ℝ) : ℂ) * Complex.I) := by
                rw [hw_e, h_exp]
          _ = (‖r‖ : ℂ) * Complex.exp ((cutArg r : ℂ) * Complex.I) := by
              have hnr : ((‖r‖ / ‖W 0‖ : ℝ) : ℂ) * (‖W 0‖ : ℂ) = (‖r‖ : ℂ) := by
                norm_cast; exact div_mul_cancel₀ _ (norm_pos_iff.mpr hW0_ne).ne'
              calc _ = (((‖r‖ / ‖W 0‖ : ℝ) : ℂ) * (‖W 0‖ : ℂ)) *
                    (Complex.exp ((cutArg (W 0) : ℂ) * Complex.I) *
                      Complex.exp (((cutArg r - cutArg (W 0) : ℝ) : ℂ) * Complex.I)) := by ring
                _ = (‖r‖ : ℂ) * Complex.exp ((cutArg r : ℂ) * Complex.I) := by
                    rw [hnr, ← Complex.exp_add]; congr 2; push_cast; ring
          _ = -r := hr_e
      linear_combination h_mul
    have h_ray0 : (s₀ : ℂ) ^ 2 * W 0 + (s₀ : ℂ) * (W 2 - W 0 - W 1) + W 1 = 0 := by
      have h_mul_w0 : ((s₀ : ℂ) ^ 2 * W 0 + (s₀ : ℂ) * (W 2 - W 0 - W 1) + W 1) * W 0 = 0 := by
        calc ((s₀ : ℂ) ^ 2 * W 0 + (s₀ : ℂ) * (W 2 - W 0 - W 1) + W 1) * W 0
            = ((s₀ : ℂ) * W 0) ^ 2 + ((s₀ : ℂ) * W 0) * (r + s) + r * s := by
                rw [hrs, hrp]; ring
          _ = ((s₀ : ℂ) * W 0 + r) * ((s₀ : ℂ) * W 0 + s) := by ring
          _ = 0 := by rw [hr_rel]; ring
      exact (mul_eq_zero.mp h_mul_w0).resolve_right hW0_ne
    exact hW.2.2.1 s₀ hs₀_pos ⟨by rw [h_ray0, Complex.zero_im], by rw [h_ray0, Complex.zero_re]⟩
  have h_w1_abs : ∀ r s : ℂ, r + s = W 2 - W 0 - W 1 → r * s = W 0 * W 1 →
      r ≠ 0 → |cutArg (W 1) - cutArg r| ≠ Real.pi := by
    intro r s hrs hrp hr0 habs
    have h_exp : Complex.exp (((cutArg r - cutArg (W 1) : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases abs_eq Real.pi_pos.le |>.mp habs with hpos | hneg
      · have : cutArg r - cutArg (W 1) = -Real.pi := by linarith
        rw [this, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
          inv_neg, inv_one]
      · have : cutArg r - cutArg (W 1) = Real.pi := by linarith
        rw [this, Complex.exp_pi_mul_I]
    let u₀ : ℝ := ‖r‖ / ‖W 1‖
    have hu₀_pos : 0 < u₀ := div_pos (norm_pos_iff.mpr hr0) (norm_pos_iff.mpr hW1_ne)
    have hr_rel : r = -(u₀ : ℂ) * W 1 := by
      have hr_e := norm_mul_exp_cutArg r
      have hw_e := norm_mul_exp_cutArg (W 1)
      have h_mul : (u₀ : ℂ) * (-W 1) * (-1) = -r := by
        calc (u₀ : ℂ) * (-W 1) * (-1)
            = ((‖r‖ / ‖W 1‖ : ℝ) : ℂ) *
                ((‖W 1‖ : ℂ) * Complex.exp ((cutArg (W 1) : ℂ) * Complex.I)) *
                Complex.exp (((cutArg r - cutArg (W 1) : ℝ) : ℂ) * Complex.I) := by
                rw [hw_e, h_exp]
          _ = (‖r‖ : ℂ) * Complex.exp ((cutArg r : ℂ) * Complex.I) := by
              have hnr : ((‖r‖ / ‖W 1‖ : ℝ) : ℂ) * (‖W 1‖ : ℂ) = (‖r‖ : ℂ) := by
                norm_cast; exact div_mul_cancel₀ _ (norm_pos_iff.mpr hW1_ne).ne'
              calc _ = (((‖r‖ / ‖W 1‖ : ℝ) : ℂ) * (‖W 1‖ : ℂ)) *
                    (Complex.exp ((cutArg (W 1) : ℂ) * Complex.I) *
                      Complex.exp (((cutArg r - cutArg (W 1) : ℝ) : ℂ) * Complex.I)) := by ring
                _ = (‖r‖ : ℂ) * Complex.exp ((cutArg r : ℂ) * Complex.I) := by
                    rw [hnr, ← Complex.exp_add]; congr 2; push_cast; ring
          _ = -r := hr_e
      linear_combination h_mul
    let s₀ : ℝ := u₀⁻¹
    have hs₀_pos : 0 < s₀ := inv_pos.mpr hu₀_pos
    have h_ray0 : (s₀ : ℂ) ^ 2 * W 0 + (s₀ : ℂ) * (W 2 - W 0 - W 1) + W 1 = 0 := by
      have hu0_c : (u₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu₀_pos.ne'
      have h_mul_w1 : ((s₀ : ℂ) ^ 2 * W 0 + (s₀ : ℂ) * (W 2 - W 0 - W 1) + W 1) *
          ((u₀ : ℂ) ^ 2 * W 1) = 0 := by
        have hus : (s₀ : ℂ) * (u₀ : ℂ) = 1 := by
          dsimp [s₀]; norm_cast; exact inv_mul_cancel₀ hu₀_pos.ne'
        calc ((s₀ : ℂ) ^ 2 * W 0 + (s₀ : ℂ) * (W 2 - W 0 - W 1) + W 1) * ((u₀ : ℂ) ^ 2 * W 1)
            = ((s₀ : ℂ) * (u₀ : ℂ)) ^ 2 * (W 0 * W 1) +
                ((s₀ : ℂ) * (u₀ : ℂ)) * ((u₀ : ℂ) * W 1) * (r + s) +
                ((u₀ : ℂ) * W 1) ^ 2 := by rw [hrs]; ring
          _ = r * s + ((u₀ : ℂ) * W 1) * (r + s) + ((u₀ : ℂ) * W 1) ^ 2 := by
              rw [hus, hrp]; ring
          _ = ((u₀ : ℂ) * W 1 + r) * ((u₀ : ℂ) * W 1 + s) := by ring
          _ = 0 := by rw [hr_rel]; ring
      exact (mul_eq_zero.mp h_mul_w1).resolve_right (mul_ne_zero (pow_ne_zero 2 hu0_c) hW1_ne)
    exact hW.2.2.1 s₀ hs₀_pos ⟨by rw [h_ray0, Complex.zero_im], by rw [h_ray0, Complex.zero_re]⟩
  refine ⟨h_w0_abs r₁ r₂ hsum hprod hr1_ne,
    h_w0_abs r₂ r₁ (by linear_combination hsum) (by linear_combination hprod) hr2_ne,
    h_w1_abs r₁ r₂ hsum hprod hr1_ne,
    h_w1_abs r₂ r₁ (by linear_combination hsum) (by linear_combination hprod) hr2_ne⟩

private lemma kwRootCond3_isOpen_and_compl_isOpen :
    IsOpen (invariantAlgSet3 ∩ { W | kwRootCond3 W }) ∧
      IsOpen (invariantAlgSet3 ∩ { W | ¬ kwRootCond3 W }) := by
  have h_both : ∀ W₀ ∈ invariantAlgSet3, ∃ δ > 0,
      Metric.ball W₀ δ ⊆ invariantAlgSet3 ∧
      ((kwRootCond3 W₀ → ∀ W ∈ Metric.ball W₀ δ, kwRootCond3 W) ∧
        (¬ kwRootCond3 W₀ → ∀ W ∈ Metric.ball W₀ δ, ¬ kwRootCond3 W)) := by
    intro W₀ hW₀
    obtain ⟨δ_alg, hδ_alg_pos, hδ_alg_sub⟩ :=
      Metric.isOpen_iff.mp isOpen_invariantAlgSet3 W₀ hW₀
    obtain ⟨r₁₀, r₂₀, hr_sum0, hr_prod0⟩ := exists_root_pair_of_poly (W := W₀)
    obtain ⟨hr1_not0, hr2_not0⟩ :=
      root_pair_mem_compl_nonnegRealRay_of_invariantAlgSet3 hW₀ hr_sum0 hr_prod0
    have hcW0 : ContinuousAt cutArg (W₀ 0) := continuousAt_cutArg hW₀.1
    have hcW1 : ContinuousAt cutArg (W₀ 1) := continuousAt_cutArg hW₀.2.1
    have hcr1 : ContinuousAt cutArg r₁₀ := continuousAt_cutArg hr1_not0
    have hcr2 : ContinuousAt cutArg r₂₀ := continuousAt_cutArg hr2_not0
    by_cases hcond0 : kwRootCond3 W₀
    · obtain ⟨s₁₀, s₂₀, hs_sum0, hs_prod0, _, _, harg0, hd01, hd02, hd11, hd12⟩ := id hcond0
      have heq : (cutArg (W₀ 0) + cutArg (W₀ 1) = cutArg r₁₀ + cutArg r₂₀) ∧
          |cutArg (W₀ 0) - cutArg r₁₀| < Real.pi ∧ |cutArg (W₀ 0) - cutArg r₂₀| < Real.pi ∧
          |cutArg (W₀ 1) - cutArg r₁₀| < Real.pi ∧ |cutArg (W₀ 1) - cutArg r₂₀| < Real.pi := by
        rcases root_pair_unordered_eq hr_sum0 hr_prod0 hs_sum0 hs_prod0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨harg0, hd01, hd02, hd11, hd12⟩
        · exact ⟨by linarith, hd02, hd01, hd12, hd11⟩
      let M₀ : ℝ := max (max |cutArg (W₀ 0) - cutArg r₁₀| |cutArg (W₀ 0) - cutArg r₂₀|)
        (max |cutArg (W₀ 1) - cutArg r₁₀| |cutArg (W₀ 1) - cutArg r₂₀|)
      have hM₀_lt : M₀ < Real.pi := by
        dsimp [M₀]
        simp only [max_lt_iff]
        exact ⟨⟨heq.2.1, heq.2.2.1⟩, ⟨heq.2.2.2.1, heq.2.2.2.2⟩⟩
      let η : ℝ := min (Real.pi / 8) ((Real.pi - M₀) / 4)
      have hη_pos : 0 < η := lt_min (by positivity) (by linarith)
      obtain ⟨e₀, he₀_pos, he₀⟩ := Metric.continuousAt_iff.mp hcW0 η hη_pos
      obtain ⟨e₁, he₁_pos, he₁⟩ := Metric.continuousAt_iff.mp hcW1 η hη_pos
      obtain ⟨er1, her1_pos, her1⟩ := Metric.continuousAt_iff.mp hcr1 η hη_pos
      obtain ⟨er2, her2_pos, her2⟩ := Metric.continuousAt_iff.mp hcr2 η hη_pos
      let ε : ℝ := min er1 er2
      have hε_pos : 0 < ε := lt_min her1_pos her2_pos
      obtain ⟨δ_r, hδ_r_pos, hδ_r⟩ := exists_roots_near hr_sum0 hr_prod0 hε_pos
      let δ : ℝ := min δ_alg (min δ_r (min e₀ e₁))
      refine ⟨δ, lt_min hδ_alg_pos (lt_min hδ_r_pos (lt_min he₀_pos he₁_pos)),
        fun W hW => hδ_alg_sub (Metric.ball_subset_ball (min_le_left _ _) hW),
        ⟨fun _ W hW => ?_, fun hn => False.elim (hn hcond0)⟩⟩
      have hW_alg : W ∈ invariantAlgSet3 :=
        hδ_alg_sub (Metric.ball_subset_ball (min_le_left _ _) hW)
      have hW_r : W ∈ Metric.ball W₀ δ_r :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hW
      have hW_lt : ‖W - W₀‖ < min e₀ e₁ := by
        have := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hW
        simpa [Metric.mem_ball, dist_eq_norm] using this
      obtain ⟨r₁, r₂, hr_sum, hr_prod, hr1_near, hr2_near⟩ := hδ_r W hW_r
      obtain ⟨hr1_not, hr2_not⟩ :=
        root_pair_mem_compl_nonnegRealRay_of_invariantAlgSet3 hW_alg hr_sum hr_prod
      have ha0 : |cutArg (W 0) - cutArg (W₀ 0)| < η := by
        simpa [Real.dist_eq] using he₀ (by
          rw [Complex.dist_eq]
          exact (norm_le_pi_norm (W - W₀) 0).trans_lt (hW_lt.trans_le (min_le_left _ _)))
      have ha1 : |cutArg (W 1) - cutArg (W₀ 1)| < η := by
        simpa [Real.dist_eq] using he₁ (by
          rw [Complex.dist_eq]
          exact (norm_le_pi_norm (W - W₀) 1).trans_lt (hW_lt.trans_le (min_le_right _ _)))
      have har1 : |cutArg r₁ - cutArg r₁₀| < η := by
        simpa [Real.dist_eq] using her1 (by
          rw [Complex.dist_eq]
          exact hr1_near.trans_le (min_le_left _ _))
      have har2 : |cutArg r₂ - cutArg r₂₀| < η := by
        simpa [Real.dist_eq] using her2 (by
          rw [Complex.dist_eq]
          exact hr2_near.trans_le (min_le_right _ _))
      have hsum_int : cutArg (W 0) + cutArg (W 1) = cutArg r₁ + cutArg r₂ := by
        obtain ⟨k, hk⟩ := kw_cutArg_sum_int_mul_two_pi hW_alg hr_prod
        have h_small : |cutArg (W 0) + cutArg (W 1) - (cutArg r₁ + cutArg r₂)| < 4 * η := by
          have h_id : cutArg (W 0) + cutArg (W 1) - (cutArg r₁ + cutArg r₂) =
              (cutArg (W 0) - cutArg (W₀ 0)) + (cutArg (W 1) - cutArg (W₀ 1)) +
                (-(cutArg r₁ - cutArg r₁₀) + -(cutArg r₂ - cutArg r₂₀)) := by
            linarith [heq.1]
          rw [h_id]
          calc |(cutArg (W 0) - cutArg (W₀ 0)) + (cutArg (W 1) - cutArg (W₀ 1)) +
                  (-(cutArg r₁ - cutArg r₁₀) + -(cutArg r₂ - cutArg r₂₀))|
              ≤ |(cutArg (W 0) - cutArg (W₀ 0)) + (cutArg (W 1) - cutArg (W₀ 1))| +
                  |-(cutArg r₁ - cutArg r₁₀) + -(cutArg r₂ - cutArg r₂₀)| := abs_add_le _ _
            _ ≤ (|cutArg (W 0) - cutArg (W₀ 0)| + |cutArg (W 1) - cutArg (W₀ 1)|) +
                  (|-(cutArg r₁ - cutArg r₁₀)| + |-(cutArg r₂ - cutArg r₂₀)|) := by
                gcongr <;> exact abs_add_le _ _
            _ < 4 * η := by simp only [abs_neg]; linarith
        have h4η : 4 * η ≤ Real.pi / 2 := by
          have := min_le_left (Real.pi / 8) ((Real.pi - M₀) / 4)
          linarith
        have h_abs_k : |(2 * Real.pi) * (k : ℝ)| < 2 * Real.pi := by
          rw [← hk]
          linarith [h_small, h4η, Real.pi_pos]
        rw [abs_mul, abs_of_pos (by linarith [Real.pi_pos])] at h_abs_k
        have hk_lt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
        have hk_int : |k| < 1 := by exact_mod_cast hk_lt1
        have hk0 : k = 0 := Int.abs_lt_one_iff.mp hk_int
        rw [hk0, Int.cast_zero, mul_zero] at hk
        linarith
      have h_diff_lt : ∀ a a₀ b b₀ : ℝ,
          |a - a₀| < η → |b - b₀| < η → |a₀ - b₀| ≤ M₀ → |a - b| < Real.pi := by
        intro a a₀ b b₀ ha hb hab
        have htri : |a - b| ≤ |a - a₀| + |b - b₀| + |a₀ - b₀| := by
          have : a - b = (a - a₀) + (a₀ - b₀) + (-(b - b₀)) := by ring
          rw [this]
          have t1 := abs_add_le ((a - a₀) + (a₀ - b₀)) (-(b - b₀))
          have t2 := abs_add_le (a - a₀) (a₀ - b₀)
          rw [abs_neg] at t1
          linarith
        have hη_M : 2 * η ≤ (Real.pi - M₀) / 2 := by
          have := min_le_right (Real.pi / 8) ((Real.pi - M₀) / 4)
          linarith
        linarith
      refine ⟨r₁, r₂, hr_sum, hr_prod, hr1_not, hr2_not, hsum_int,
        h_diff_lt _ _ _ _ ha0 har1 (le_trans (le_max_left _ _) (le_max_left _ _)),
        h_diff_lt _ _ _ _ ha0 har2 (le_trans (le_max_right _ _) (le_max_left _ _)),
        h_diff_lt _ _ _ _ ha1 har1 (le_trans (le_max_left _ _) (le_max_right _ _)),
        h_diff_lt _ _ _ _ ha1 har2 (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    · let Φ₀ : ℝ := cutArg (W₀ 0) + cutArg (W₀ 1) - (cutArg r₁₀ + cutArg r₂₀)
      by_cases hΦ₀ : Φ₀ ≠ 0
      · obtain ⟨k, hk⟩ := kw_cutArg_sum_int_mul_two_pi hW₀ hr_prod0
        have hΦ_ge : 2 * Real.pi ≤ |Φ₀| := by
          have hΦ_eq_k : Φ₀ = 2 * Real.pi * (k : ℝ) := hk
          rw [hΦ_eq_k, abs_mul, abs_of_pos (by linarith [Real.pi_pos])]
          have hk_ne : k ≠ 0 := fun hk0 => hΦ₀ (by rw [hΦ_eq_k, hk0]; simp)
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          nlinarith [Real.pi_pos]
        let η : ℝ := Real.pi / 8
        have hη_pos : 0 < η := by positivity
        obtain ⟨e₀, he₀_pos, he₀⟩ := Metric.continuousAt_iff.mp hcW0 η hη_pos
        obtain ⟨e₁, he₁_pos, he₁⟩ := Metric.continuousAt_iff.mp hcW1 η hη_pos
        obtain ⟨er1, her1_pos, her1⟩ := Metric.continuousAt_iff.mp hcr1 η hη_pos
        obtain ⟨er2, her2_pos, her2⟩ := Metric.continuousAt_iff.mp hcr2 η hη_pos
        obtain ⟨δ_r, hδ_r_pos, hδ_r⟩ :=
          exists_roots_near hr_sum0 hr_prod0 (lt_min her1_pos her2_pos)
        refine ⟨min δ_alg (min δ_r (min e₀ e₁)),
          lt_min hδ_alg_pos (lt_min hδ_r_pos (lt_min he₀_pos he₁_pos)),
          fun W hW => hδ_alg_sub (Metric.ball_subset_ball (min_le_left _ _) hW),
          ⟨fun hc => False.elim (hcond0 hc), fun _ W hW => ?_⟩⟩
        have hW_r : W ∈ Metric.ball W₀ δ_r :=
          Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hW
        have hW_lt : ‖W - W₀‖ < min e₀ e₁ := by
          have := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hW
          simpa [Metric.mem_ball, dist_eq_norm] using this
        obtain ⟨r₁, r₂, hr_sum, hr_prod, hr1_near, hr2_near⟩ := hδ_r W hW_r
        have ha0 : |cutArg (W 0) - cutArg (W₀ 0)| < η := by
          simpa [Real.dist_eq] using he₀ (by
            rw [Complex.dist_eq]
            exact (norm_le_pi_norm (W - W₀) 0).trans_lt (hW_lt.trans_le (min_le_left _ _)))
        have ha1 : |cutArg (W 1) - cutArg (W₀ 1)| < η := by
          simpa [Real.dist_eq] using he₁ (by
            rw [Complex.dist_eq]
            exact (norm_le_pi_norm (W - W₀) 1).trans_lt (hW_lt.trans_le (min_le_right _ _)))
        have har1 : |cutArg r₁ - cutArg r₁₀| < η := by
          simpa [Real.dist_eq] using her1 (by
            rw [Complex.dist_eq]
            exact hr1_near.trans_le (min_le_left _ _))
        have har2 : |cutArg r₂ - cutArg r₂₀| < η := by
          simpa [Real.dist_eq] using her2 (by
            rw [Complex.dist_eq]
            exact hr2_near.trans_le (min_le_right _ _))
        have h_ne_sum : cutArg (W 0) + cutArg (W 1) ≠ cutArg r₁ + cutArg r₂ := by
          intro heq_s
          have h_id : Φ₀ = (cutArg (W₀ 0) - cutArg (W 0)) + (cutArg (W₀ 1) - cutArg (W 1)) +
              (-(cutArg r₁₀ - cutArg r₁) + -(cutArg r₂₀ - cutArg r₂)) := by
            dsimp [Φ₀]; linarith
          have hΦ_lt : |Φ₀| < 4 * η := by
            rw [h_id]
            calc |(cutArg (W₀ 0) - cutArg (W 0)) + (cutArg (W₀ 1) - cutArg (W 1)) +
                    (-(cutArg r₁₀ - cutArg r₁) + -(cutArg r₂₀ - cutArg r₂))|
                ≤ |(cutArg (W₀ 0) - cutArg (W 0)) + (cutArg (W₀ 1) - cutArg (W 1))| +
                    |-(cutArg r₁₀ - cutArg r₁) + -(cutArg r₂₀ - cutArg r₂)| := abs_add_le _ _
              _ ≤ (|cutArg (W₀ 0) - cutArg (W 0)| + |cutArg (W₀ 1) - cutArg (W 1)|) +
                    (|-(cutArg r₁₀ - cutArg r₁)| + |-(cutArg r₂₀ - cutArg r₂)|) := by
                  gcongr <;> exact abs_add_le _ _
              _ < 4 * η := by
                  rw [abs_neg, abs_neg, abs_sub_comm (cutArg (W₀ 0)),
                    abs_sub_comm (cutArg (W₀ 1)), abs_sub_comm (cutArg r₁₀),
                    abs_sub_comm (cutArg r₂₀)]
                  linarith
          have : 4 * η < 2 * Real.pi := by dsimp [η]; linarith [Real.pi_pos]
          linarith
        rintro ⟨s₁, s₂, hs_sum, hs_prod, _, _, harg_s, _⟩
        rcases root_pair_unordered_eq hr_sum hr_prod hs_sum hs_prod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h_ne_sum harg_s
        · exact h_ne_sum (by linarith)
      · push Not at hΦ₀
        have hΦ_eq : cutArg (W₀ 0) + cutArg (W₀ 1) = cutArg r₁₀ + cutArg r₂₀ := sub_eq_zero.mp hΦ₀
        let M₀ : ℝ := max (max |cutArg (W₀ 0) - cutArg r₁₀| |cutArg (W₀ 0) - cutArg r₂₀|)
          (max |cutArg (W₀ 1) - cutArg r₁₀| |cutArg (W₀ 1) - cutArg r₂₀|)
        have hM₀_ge : Real.pi ≤ M₀ := by
          by_contra hM_lt
          push Not at hM_lt
          dsimp [M₀] at hM_lt
          simp only [max_lt_iff] at hM_lt
          exact hcond0 ⟨r₁₀, r₂₀, hr_sum0, hr_prod0, hr1_not0, hr2_not0, hΦ_eq,
            hM_lt.1.1, hM_lt.1.2, hM_lt.2.1, hM_lt.2.2⟩
        have h_ne_pi := cutArg_diff_ne_pi_of_invariantAlgSet3 hW₀ hr_sum0 hr_prod0
        have hM₀_ne : M₀ ≠ Real.pi := by
          intro h_eq_pi
          dsimp [M₀] at h_eq_pi
          rcases max_choice (max |cutArg (W₀ 0) - cutArg r₁₀| |cutArg (W₀ 0) - cutArg r₂₀|)
              (max |cutArg (W₀ 1) - cutArg r₁₀| |cutArg (W₀ 1) - cutArg r₂₀|) with
              hL | hR
          · rcases max_choice |cutArg (W₀ 0) - cutArg r₁₀| |cutArg (W₀ 0) - cutArg r₂₀| with
                h01 | h02
            · exact h_ne_pi.1 (h01.symm.trans (hL.symm.trans h_eq_pi))
            · exact h_ne_pi.2.1 (h02.symm.trans (hL.symm.trans h_eq_pi))
          · rcases max_choice |cutArg (W₀ 1) - cutArg r₁₀| |cutArg (W₀ 1) - cutArg r₂₀| with
                h11 | h12
            · exact h_ne_pi.2.2.1 (h11.symm.trans (hR.symm.trans h_eq_pi))
            · exact h_ne_pi.2.2.2 (h12.symm.trans (hR.symm.trans h_eq_pi))
        have hM₀_gt : Real.pi < M₀ := lt_of_le_of_ne hM₀_ge hM₀_ne.symm
        let η : ℝ := (M₀ - Real.pi) / 4
        have hη_pos : 0 < η := by dsimp [η]; linarith
        obtain ⟨e₀, he₀_pos, he₀⟩ := Metric.continuousAt_iff.mp hcW0 η hη_pos
        obtain ⟨e₁, he₁_pos, he₁⟩ := Metric.continuousAt_iff.mp hcW1 η hη_pos
        obtain ⟨er1, her1_pos, her1⟩ := Metric.continuousAt_iff.mp hcr1 η hη_pos
        obtain ⟨er2, her2_pos, her2⟩ := Metric.continuousAt_iff.mp hcr2 η hη_pos
        obtain ⟨δ_r, hδ_r_pos, hδ_r⟩ :=
          exists_roots_near hr_sum0 hr_prod0 (lt_min her1_pos her2_pos)
        refine ⟨min δ_alg (min δ_r (min e₀ e₁)),
          lt_min hδ_alg_pos (lt_min hδ_r_pos (lt_min he₀_pos he₁_pos)),
          fun W hW => hδ_alg_sub (Metric.ball_subset_ball (min_le_left _ _) hW),
          ⟨fun hc => False.elim (hcond0 hc), fun _ W hW => ?_⟩⟩
        have hW_r : W ∈ Metric.ball W₀ δ_r :=
          Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hW
        have hW_lt : ‖W - W₀‖ < min e₀ e₁ := by
          have := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hW
          simpa [Metric.mem_ball, dist_eq_norm] using this
        obtain ⟨r₁, r₂, hr_sum, hr_prod, hr1_near, hr2_near⟩ := hδ_r W hW_r
        have ha0 : |cutArg (W 0) - cutArg (W₀ 0)| < η := by
          simpa [Real.dist_eq] using he₀ (by
            rw [Complex.dist_eq]
            exact (norm_le_pi_norm (W - W₀) 0).trans_lt (hW_lt.trans_le (min_le_left _ _)))
        have ha1 : |cutArg (W 1) - cutArg (W₀ 1)| < η := by
          simpa [Real.dist_eq] using he₁ (by
            rw [Complex.dist_eq]
            exact (norm_le_pi_norm (W - W₀) 1).trans_lt (hW_lt.trans_le (min_le_right _ _)))
        have har1 : |cutArg r₁ - cutArg r₁₀| < η := by
          simpa [Real.dist_eq] using her1 (by
            rw [Complex.dist_eq]
            exact hr1_near.trans_le (min_le_left _ _))
        have har2 : |cutArg r₂ - cutArg r₂₀| < η := by
          simpa [Real.dist_eq] using her2 (by
            rw [Complex.dist_eq]
            exact hr2_near.trans_le (min_le_right _ _))
        have h_gt_pi : Real.pi < max (max |cutArg (W 0) - cutArg r₁| |cutArg (W 0) - cutArg r₂|)
            (max |cutArg (W 1) - cutArg r₁| |cutArg (W 1) - cutArg r₂|) := by
          have h_step : ∀ a a₀ b b₀ : ℝ,
              |a - a₀| < η → |b - b₀| < η → Real.pi + 2 * η < |a₀ - b₀| →
                Real.pi < |a - b| := by
            intro a a₀ b b₀ ha hb hab
            have htri : |a₀ - b₀| ≤ |a - a₀| + |b - b₀| + |a - b| := by
              have : a₀ - b₀ = -(a - a₀) + (a - b) + (b - b₀) := by ring
              rw [this]
              have t1 := abs_add_le (-(a - a₀) + (a - b)) (b - b₀)
              have t2 := abs_add_le (-(a - a₀)) (a - b)
              rw [abs_neg] at t2
              linarith
            linarith
          have hpi2η : Real.pi + 2 * η < M₀ := by dsimp [η]; linarith
          rcases lt_max_iff.mp hpi2η with hleft | hright
          · rcases lt_max_iff.mp hleft with h01 | h02
            · exact lt_max_of_lt_left (lt_max_of_lt_left (h_step _ _ _ _ ha0 har1 h01))
            · exact lt_max_of_lt_left (lt_max_of_lt_right (h_step _ _ _ _ ha0 har2 h02))
          · rcases lt_max_iff.mp hright with h11 | h12
            · exact lt_max_of_lt_right (lt_max_of_lt_left (h_step _ _ _ _ ha1 har1 h11))
            · exact lt_max_of_lt_right (lt_max_of_lt_right (h_step _ _ _ _ ha1 har2 h12))
        rintro ⟨s₁, s₂, hs_sum, hs_prod, _, _, _, hs01, hs02, hs11, hs12⟩
        rcases root_pair_unordered_eq hr_sum hr_prod hs_sum hs_prod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · linarith [max_lt (max_lt hs01 hs02) (max_lt hs11 hs12)]
        · linarith [max_lt (max_lt hs02 hs01) (max_lt hs12 hs11)]
  constructor
  · rw [Metric.isOpen_iff]
    rintro W₀ ⟨hW₀_alg, hW₀_cond⟩
    obtain ⟨δ, hδ_pos, hδ_alg, hδ_cond, _⟩ := h_both W₀ hW₀_alg
    exact ⟨δ, hδ_pos, fun W hW => ⟨hδ_alg hW, hδ_cond hW₀_cond W hW⟩⟩
  · rw [Metric.isOpen_iff]
    rintro W₀ ⟨hW₀_alg, hW₀_cond⟩
    obtain ⟨δ, hδ_pos, hδ_alg, _, hδ_not⟩ := h_both W₀ hW₀_alg
    exact ⟨δ, hδ_pos, fun W hW => ⟨hδ_alg hW, hδ_not hW₀_cond W hW⟩⟩

private lemma invariantTube11D3_subset_invariantAlgSet3 :
    invariantTube11D3 ⊆ invariantAlgSet3 :=
  invariantTube11D3_subset_invariantExtendedTube3.trans
    invariantExtendedTube3_subset_invariantAlgSet3

private lemma invariantTube11D3_eq_invariantAlgSet3_inter :
    invariantTube11D3 = invariantAlgSet3 ∩ { W | kwRootCond3 W } := by
  ext W
  constructor
  · intro hW
    exact ⟨invariantTube11D3_subset_invariantAlgSet3 hW, kwRootCond3_of_mem_invariantTube11D3 hW⟩
  · rintro ⟨hW_alg, hW_cond⟩
    exact mem_invariantTube11D3_of_kwRootCond3 hW_alg hW_cond

private lemma connectedComponentIn_invariantAlgSet3_subset_invariantTube11D3 :
    connectedComponentIn invariantAlgSet3 basePointInv3 ⊆ invariantTube11D3 := by
  rw [invariantTube11D3_eq_invariantAlgSet3_inter]
  refine (isPreconnected_connectedComponentIn : IsPreconnected
    (connectedComponentIn invariantAlgSet3 basePointInv3)).subset_left_of_subset_union
    kwRootCond3_isOpen_and_compl_isOpen.1 kwRootCond3_isOpen_and_compl_isOpen.2
    (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
    (fun W hW => by
      have hW_alg : W ∈ invariantAlgSet3 := connectedComponentIn_subset _ _ hW
      exact (Classical.em (kwRootCond3 W)).elim (fun h => Or.inl ⟨hW_alg, h⟩)
        fun h => Or.inr ⟨hW_alg, h⟩)
    ⟨basePointInv3, mem_connectedComponentIn
        (invariantTube11D3_subset_invariantAlgSet3 basePointInv3_mem_invariantTube11D3),
      ⟨invariantTube11D3_subset_invariantAlgSet3 basePointInv3_mem_invariantTube11D3,
        kwRootCond3_basePointInv3⟩⟩

theorem invariantExtendedTube3_eq_invariantTube11D3 :
    invariantExtendedTube3 = invariantTube11D3 := by
  have h_et_sub : invariantExtendedTube3 ⊆ connectedComponentIn invariantAlgSet3 basePointInv3 :=
    isConnected_invariantExtendedTube3.isPreconnected.subset_connectedComponentIn
      (invariantTube11D3_subset_invariantExtendedTube3 basePointInv3_mem_invariantTube11D3)
      invariantExtendedTube3_subset_invariantAlgSet3
  exact Set.Subset.antisymm
    (h_et_sub.trans connectedComponentIn_invariantAlgSet3_subset_invariantTube11D3)
    invariantTube11D3_subset_invariantExtendedTube3

theorem invariantExtendedTube3_eq_connectedComponentIn :
    invariantExtendedTube3 = connectedComponentIn invariantAlgSet3 basePointInv3 := by
  have h_sub1 : invariantExtendedTube3 ⊆ connectedComponentIn invariantAlgSet3 basePointInv3 :=
    isConnected_invariantExtendedTube3.isPreconnected.subset_connectedComponentIn
      (invariantTube11D3_subset_invariantExtendedTube3 basePointInv3_mem_invariantTube11D3)
      invariantExtendedTube3_subset_invariantAlgSet3
  have h_sub2 : connectedComponentIn invariantAlgSet3 basePointInv3 ⊆ invariantExtendedTube3 := by
    rw [invariantExtendedTube3_eq_invariantTube11D3]
    exact connectedComponentIn_invariantAlgSet3_subset_invariantTube11D3
  exact Set.Subset.antisymm h_sub1 h_sub2

theorem isOpen_invariantExtendedTube3 : IsOpen invariantExtendedTube3 := by
  rw [invariantExtendedTube3_eq_invariantTube11D3, invariantTube11D3_eq_invariantAlgSet3_inter]
  exact kwRootCond3_isOpen_and_compl_isOpen.1

def permInv3 (π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k => W ((((π (k + 2) : Fin 3) + 1 : Fin 3)))

lemma continuous_permInv3 (π : Equiv.Perm (Fin 3)) : Continuous (permInv3 π) :=
  continuous_pi fun _ => continuous_apply _

private lemma fin3_add_one_add_two (x : Fin 3) : x + 1 + 2 = x := by
  fin_cases x <;> decide

private lemma invariantMap3_eq_mink_sq (z : Fin 3 → Fin 4 → ℂ) {a b c : Fin 3}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    complexMinkowskiSq (z a - z b) = invariantMap3 z (c + 1) := by
  fin_cases a
  · fin_cases b
    · exact False.elim (hab rfl)
    · fin_cases c
      · exact False.elim (hac rfl)
      · exact False.elim (hbc rfl)
      · exact (invariantMap3_apply_zero z).symm
    · fin_cases c
      · exact False.elim (hac rfl)
      · exact (invariantMap3_apply_two z).symm
      · exact False.elim (hbc rfl)
  · fin_cases b
    · fin_cases c
      · exact False.elim (hbc rfl)
      · exact False.elim (hac rfl)
      · change complexMinkowskiSq (z 1 - z 0) = invariantMap3 z (2 + 1)
        rw [← neg_sub (z 0) (z 1), complexMinkowskiSq_neg]
        exact (invariantMap3_apply_zero z).symm
    · exact False.elim (hab rfl)
    · fin_cases c
      · exact (invariantMap3_apply_one z).symm
      · exact False.elim (hac rfl)
      · exact False.elim (hbc rfl)
  · fin_cases b
    · fin_cases c
      · exact False.elim (hbc rfl)
      · change complexMinkowskiSq (z 2 - z 0) = invariantMap3 z (1 + 1)
        rw [← neg_sub (z 0) (z 2), complexMinkowskiSq_neg]
        exact (invariantMap3_apply_two z).symm
      · exact False.elim (hac rfl)
    · fin_cases c
      · change complexMinkowskiSq (z 2 - z 1) = invariantMap3 z (0 + 1)
        rw [← neg_sub (z 1) (z 2), complexMinkowskiSq_neg]
        exact (invariantMap3_apply_one z).symm
      · exact False.elim (hbc rfl)
      · exact False.elim (hac rfl)
    · exact False.elim (hab rfl)

lemma invariantMap3_perm (π : Equiv.Perm (Fin 3)) (z : Fin 3 → Fin 4 → ℂ) :
    invariantMap3 (z ∘ π) = permInv3 π (invariantMap3 z) := by
  ext k
  have hne01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have hne02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have hne12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  fin_cases k
  · change complexMinkowskiSq (z (π 0) - z (π 1)) = invariantMap3 z (π (0 + 2) + 1)
    exact invariantMap3_eq_mink_sq z hne01 hne02 hne12
  · change complexMinkowskiSq (z (π 1) - z (π 2)) = invariantMap3 z (π (1 + 2) + 1)
    exact invariantMap3_eq_mink_sq z hne12 hne01.symm hne02.symm
  · change complexMinkowskiSq (z (π 0) - z (π 2)) = invariantMap3 z (π (2 + 2) + 1)
    exact invariantMap3_eq_mink_sq z hne02 hne01 hne12.symm

lemma invariantMap3_perm_eq_permInv3_apply (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → Fin 4 → ℂ) :
    permInv3 σ⁻¹ (invariantMap3 (z ∘ σ)) = invariantMap3 z := by
  rw [invariantMap3_perm]
  ext k
  dsimp [permInv3]
  rw [fin3_add_one_add_two, Equiv.apply_symm_apply]
  congr 1
  have h21 : ∀ x : Fin 3, x + 2 + 1 = x := fun x => by fin_cases x <;> decide
  exact h21 k

theorem invariantPermutedTube3_eq_union_perm :
    invariantPermutedTube3 = ⋃ π : Equiv.Perm (Fin 3), permInv3 π ⁻¹' invariantExtendedTube3 := by
  ext W
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
    refine Set.mem_iUnion.mpr ⟨π, ?_⟩
    rw [Set.mem_preimage, ← invariantMap3_perm]
    exact ⟨z ∘ π, hzπ, rfl⟩
  · intro hW
    rcases Set.mem_iUnion.mp hW with ⟨π, hWπ⟩
    rcases hWπ with ⟨w, hw, hw_eq⟩
    refine ⟨w ∘ (π⁻¹ : Equiv.Perm (Fin 3)), Set.mem_iUnion.mpr ⟨π, ?_⟩, ?_⟩
    · have h_comp : (w ∘ (π⁻¹ : Equiv.Perm (Fin 3))) ∘ π = w := by
        ext i μ
        change w (π.symm (π i)) μ = w i μ
        simp
      change (w ∘ (π⁻¹ : Equiv.Perm (Fin 3))) ∘ π ∈ extended_tube_n 3
      rwa [h_comp]
    · have h1 : invariantMap3 (w ∘ (π⁻¹ : Equiv.Perm (Fin 3))) =
          permInv3 (π⁻¹ : Equiv.Perm (Fin 3)) (invariantMap3 w) := invariantMap3_perm _ _
      rw [h1, hw_eq]
      ext k
      dsimp [permInv3]
      rw [fin3_add_one_add_two, Equiv.apply_symm_apply]
      congr 1
      have h21 : ∀ x : Fin 3, x + 2 + 1 = x := fun x => by fin_cases x <;> decide
      exact h21 k

theorem isOpen_invariantPermutedTube3 : IsOpen invariantPermutedTube3 := by
  rw [invariantPermutedTube3_eq_union_perm]
  exact isOpen_iUnion fun π => isOpen_invariantExtendedTube3.preimage (continuous_permInv3 π)

private lemma exists_givens_null_spatial_target {u : Fin 4 → ℂ}
    (hu_null : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0)
    (hu_ne : ¬ (u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0))
    {ρ : ℂ} (hρ : ρ ≠ 0) :
    ∃ G : Matrix (Fin 4) (Fin 4) ℂ, IsGivens G ∧ PreservesE0 G ∧
      G *ᵥ u = ![u 0, ρ, 0, Complex.I * ρ] := by
  have hstep1 : ∃ Ga : Matrix (Fin 4) (Fin 4) ℂ, IsGivens Ga ∧ PreservesE0 Ga ∧
      let v : Fin 4 → ℂ := Ga *ᵥ u
      v 0 = u 0 ∧ v 1 ^ 2 + v 2 ^ 2 ≠ 0 ∧ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 := by
    by_cases h12 : u 1 ^ 2 + u 2 ^ 2 ≠ 0
    · refine ⟨1, IsGivens.one, ?_, ?_, ?_, ?_⟩
      · dsimp [PreservesE0]
        rw [Matrix.one_mulVec]
      · simp
      · simpa using h12
      · simpa using hu_null
    · push Not at h12
      have hu3_sq : u 3 ^ 2 = 0 := by linear_combination hu_null - h12
      have hu3 : u 3 = 0 := sq_eq_zero_iff.mp hu3_sq
      have hu1_ne : u 1 ≠ 0 := by
        intro hu1
        have hu2_sq : u 2 ^ 2 = 0 := by rw [hu1, zero_pow (by decide), zero_add] at h12; exact h12
        exact hu_ne ⟨hu1, sq_eq_zero_iff.mp hu2_sq, hu3⟩
      have hu2_ne_sq : u 2 ^ 2 ≠ 0 := by
        intro hu2_sq
        have hu1_sq : u 1 ^ 2 = 0 := by rw [hu2_sq, add_zero] at h12; exact h12
        exact hu1_ne (sq_eq_zero_iff.mp hu1_sq)
      refine ⟨givens_zx 0 1, is_givens_zx_swap, givens_zx_PreservesE0 0 1, ?_, ?_, ?_⟩
      · simp [givens_zx_mulVec]
      · simp [givens_zx_mulVec, hu3, hu2_ne_sq]
      · simp [givens_zx_mulVec, hu3]
        linear_combination h12
  obtain ⟨Ga, hGa, hGa_e0, hv0, hv12, hv_null⟩ := hstep1
  let v : Fin 4 → ℂ := Ga *ᵥ u
  obtain ⟨cb, sb, hcsb, hxy_v2, hxy_v1⟩ := reduce_v2_to_zero_xy (v 0) (v 1) (v 2) (v 3) hv12
  let Gb : Matrix (Fin 4) (Fin 4) ℂ := givens_xy cb sb
  have hGb : IsGivens Gb := IsGivens.xy cb sb hcsb
  have hGb_e0 : PreservesE0 Gb := givens_xy_PreservesE0 cb sb
  let q : Fin 4 → ℂ := Gb *ᵥ v
  let γ : ℂ := q 1
  have hq0 : q 0 = u 0 := by
    dsimp [q, Gb]
    rw [givens_xy_mulVec]
    exact hv0
  have hq2 : q 2 = 0 := by
    dsimp [q, Gb]
    rw [givens_xy_mulVec]
    exact hxy_v2
  have hq1_sq : γ ^ 2 = v 1 ^ 2 + v 2 ^ 2 := by
    dsimp [γ, q, Gb]
    rw [givens_xy_mulVec]
    exact hxy_v1
  have hγ_ne : γ ≠ 0 := fun h0 => hv12 (by rw [← hq1_sq, h0, zero_pow (by decide)])
  have hq3 : q 3 = v 3 := by
    dsimp [q, Gb]
    rw [givens_xy_mulVec]
    rfl
  have hq13 : q 3 ^ 2 + γ ^ 2 = 0 := by
    rw [hq3, hq1_sq]
    linear_combination hv_null
  have h_fac : (q 3 - Complex.I * γ) * (q 3 + Complex.I * γ) = 0 := by
    calc (q 3 - Complex.I * γ) * (q 3 + Complex.I * γ)
        = q 3 ^ 2 - Complex.I ^ 2 * γ ^ 2 := by ring
      _ = q 3 ^ 2 + γ ^ 2 := by rw [Complex.I_sq]; ring
      _ = 0 := hq13
  have hstep3 : ∃ Gc : Matrix (Fin 4) (Fin 4) ℂ, IsGivens Gc ∧ PreservesE0 Gc ∧
      Gc *ᵥ q = ![u 0, γ, 0, Complex.I * γ] := by
    rcases mul_eq_zero.mp h_fac with h_pos | h_neg
    · have hq3_eq : q 3 = Complex.I * γ := sub_eq_zero.mp h_pos
      refine ⟨1, IsGivens.one, ?_, ?_⟩
      · dsimp [PreservesE0]
        rw [Matrix.one_mulVec]
      · rw [Matrix.one_mulVec]
        ext k
        fin_cases k
        · exact hq0
        · rfl
        · exact hq2
        · exact hq3_eq
    · have hq3_eq : q 3 = -(Complex.I * γ) := add_eq_zero_iff_eq_neg.mp h_neg
      refine ⟨givens_yz (-1) 0, IsGivens.yz (-1) 0 (by norm_num),
        givens_yz_PreservesE0 (-1) 0, ?_⟩
      rw [givens_yz_mulVec]
      ext k
      fin_cases k
      · exact hq0
      · rfl
      · simp [hq2]
      · simp [hq3_eq]
  obtain ⟨Gc, hGc, hGc_e0, hGc_q⟩ := hstep3
  let cd : ℂ := (ρ / γ + γ / ρ) / 2
  let sd : ℂ := -(Complex.I * (ρ / γ - γ / ρ) / 2)
  have hcsd : cd ^ 2 + sd ^ 2 = 1 := by
    dsimp [cd, sd]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc ((ρ / γ + γ / ρ) / 2) ^ 2 + (-(Complex.I * (ρ / γ - γ / ρ) / 2)) ^ 2
        = ((ρ / γ + γ / ρ) ^ 2 + Complex.I ^ 2 * (ρ / γ - γ / ρ) ^ 2) / 4 := by ring
      _ = ((ρ / γ + γ / ρ) ^ 2 - (ρ / γ - γ / ρ) ^ 2) / 4 := by rw [hI2]; ring
      _ = (ρ / γ) * (γ / ρ) := by ring
      _ = 1 := by field_simp [hγ_ne, hρ]
  let Gd : Matrix (Fin 4) (Fin 4) ℂ := givens_zx cd sd
  have hGd : IsGivens Gd := IsGivens.zx cd sd hcsd
  have hGd_e0 : PreservesE0 Gd := givens_zx_PreservesE0 cd sd
  refine ⟨Gd * (Gc * (Gb * Ga)),
    IsGivens.mul hGd (IsGivens.mul hGc (IsGivens.mul hGb hGa)),
    PreservesE0_mul hGd_e0 (PreservesE0_mul hGc_e0 (PreservesE0_mul hGb_e0 hGa_e0)), ?_⟩
  calc (Gd * (Gc * (Gb * Ga))) *ᵥ u
      = Gd *ᵥ ((Gc * (Gb * Ga)) *ᵥ u) := by rw [← Matrix.mulVec_mulVec]
    _ = Gd *ᵥ (Gc *ᵥ ((Gb * Ga) *ᵥ u)) := by rw [← Matrix.mulVec_mulVec]
    _ = Gd *ᵥ (Gc *ᵥ (Gb *ᵥ (Ga *ᵥ u))) := by rw [← Matrix.mulVec_mulVec]
    _ = Gd *ᵥ ![u 0, γ, 0, Complex.I * γ] := by
          have hGa_u : Ga *ᵥ u = v := rfl
          have hGb_v : Gb *ᵥ v = q := rfl
          rw [hGa_u, hGb_v, hGc_q]
    _ = ![u 0, ρ, 0, Complex.I * ρ] := by
          dsimp [Gd]
          rw [givens_zx_mulVec]
          ext k
          fin_cases k
          · simp
          · dsimp [cd, sd]
            calc ((ρ / γ + γ / ρ) / 2) * γ +
                  -(Complex.I * (ρ / γ - γ / ρ) / 2) * (Complex.I * γ)
                = ((ρ / γ + γ / ρ) / 2) * γ -
                    Complex.I ^ 2 * ((ρ / γ - γ / ρ) / 2) * γ := by ring
              _ = ((ρ / γ + γ / ρ) / 2) * γ + ((ρ / γ - γ / ρ) / 2) * γ := by
                  rw [Complex.I_sq]; ring
              _ = (ρ / γ) * γ := by ring
              _ = ρ := div_mul_cancel₀ ρ hγ_ne
          · simp
          · dsimp [cd, sd]
            calc -(-(Complex.I * (ρ / γ - γ / ρ) / 2)) * γ +
                  ((ρ / γ + γ / ρ) / 2) * (Complex.I * γ)
                = Complex.I * ((ρ / γ) * γ) := by ring
              _ = Complex.I * ρ := by rw [div_mul_cancel₀ ρ hγ_ne]

private lemma mem_extended_tube_three_of_null_witness_degenerate {z : Fin 3 → Fin 4 → ℂ}
    {ζ₁ ζ₂ ξ₁ ξ₂ : ℂ} (hζ₁ : 0 < -ζ₁.im) (hζ₂ : 0 < -ζ₂.im)
    (hξ₁ : 0 < -ξ₁.im) (hξ₂ : 0 < -ξ₂.im)
    (hW₁ : ζ₁ * ζ₂ = complexMinkowskiSq (z 0 - z 1))
    (hW₂ : ξ₁ * ξ₂ = complexMinkowskiSq (z 1 - z 2))
    (hS : ζ₁ * ξ₂ + ζ₂ * ξ₁ =
      complexMinkowskiSq (z 0 - z 2) - complexMinkowskiSq (z 0 - z 1) -
        complexMinkowskiSq (z 1 - z 2))
    (hdet : ζ₁ * ξ₂ = ζ₂ * ξ₁) :
    z ∈ extended_tube_n 3 := by
  let W₀ : Fin 3 → ℂ := fun k =>
    if k = 0 then ζ₁ * ζ₂ else if k = 1 then ξ₁ * ξ₂ else (ζ₁ + ξ₁) * (ζ₂ + ξ₂)
  have hW₀_tube : W₀ ∈ invariantTube11D3 := ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, rfl, rfl, rfl⟩
  have hW₀_alg : W₀ ∈ invariantAlgSet3 := invariantTube11D3_subset_invariantAlgSet3 hW₀_tube
  obtain ⟨α, hα_im, hα_sq⟩ := exists_sq_eq_of_notMem_nonnegRealRay hW₀_alg.1
  obtain ⟨β, hβ_im, hβ_sq⟩ := exists_sq_eq_of_notMem_nonnegRealRay hW₀_alg.2.1
  change α ^ 2 = ζ₁ * ζ₂ at hα_sq
  change β ^ 2 = ξ₁ * ξ₂ at hβ_sq
  have hα_ne : α ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_im, neg_zero] at hα_im
    exact lt_irrefl 0 hα_im
  have hβ_ne : β ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_im, neg_zero] at hβ_im
    exact lt_irrefl 0 hβ_im
  have h_arg_α : Real.pi + Complex.arg α + Complex.arg α =
      Real.pi + Complex.arg ζ₁ + Complex.arg ζ₂ := by
    rw [← cutArg_prod_of_neg_im hα_im hα_im, ← cutArg_prod_of_neg_im hζ₁ hζ₂, ← sq, hα_sq]
  have h_arg_β : Real.pi + Complex.arg β + Complex.arg β =
      Real.pi + Complex.arg ξ₁ + Complex.arg ξ₂ := by
    rw [← cutArg_prod_of_neg_im hβ_im hβ_im, ← cutArg_prod_of_neg_im hξ₁ hξ₂, ← sq, hβ_sq]
  have h_arg_det : Real.pi + Complex.arg ζ₁ + Complex.arg ξ₂ =
      Real.pi + Complex.arg ζ₂ + Complex.arg ξ₁ := by
    rw [← cutArg_prod_of_neg_im hζ₁ hξ₂, ← cutArg_prod_of_neg_im hζ₂ hξ₁, hdet]
  have h_cutArg_eq : cutArg (α * β) = cutArg (ζ₁ * ξ₂) := by
    rw [cutArg_prod_of_neg_im hα_im hβ_im, cutArg_prod_of_neg_im hζ₁ hξ₂]
    linarith
  have h_sq_prod : (α * β) ^ 2 = (ζ₁ * ξ₂) ^ 2 := by
    calc (α * β) ^ 2 = α ^ 2 * β ^ 2 := by ring
      _ = (ζ₁ * ζ₂) * (ξ₁ * ξ₂) := by rw [hα_sq, hβ_sq]
      _ = (ζ₁ * ξ₂) * (ζ₂ * ξ₁) := by ring
      _ = (ζ₁ * ξ₂) ^ 2 := by rw [← hdet]; ring
  have h_norm_sq : ‖α * β‖ ^ 2 = ‖ζ₁ * ξ₂‖ ^ 2 := by
    rw [← norm_pow, h_sq_prod, norm_pow]
  have h_norm_eq : ‖α * β‖ = ‖ζ₁ * ξ₂‖ := by
    nlinarith [norm_nonneg (α * β), norm_nonneg (ζ₁ * ξ₂)]
  have hαβ : α * β = ζ₁ * ξ₂ := by
    calc α * β = -((‖α * β‖ : ℂ) * Complex.exp ((cutArg (α * β) : ℂ) * Complex.I)) :=
          eq_neg_norm_mul_exp_cutArg _
      _ = -((‖ζ₁ * ξ₂‖ : ℂ) * Complex.exp ((cutArg (ζ₁ * ξ₂) : ℂ) * Complex.I)) := by
          rw [h_norm_eq, h_cutArg_eq]
      _ = ζ₁ * ξ₂ := (eq_neg_norm_mul_exp_cutArg _).symm
  have h02_sq : complexMinkowskiSq (z 0 - z 2) = (α + β) ^ 2 := by
    calc complexMinkowskiSq (z 0 - z 2)
        = complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) +
            (complexMinkowskiSq (z 0 - z 2) - complexMinkowskiSq (z 0 - z 1) -
              complexMinkowskiSq (z 1 - z 2)) := by ring
      _ = complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) +
            (ζ₁ * ξ₂ + ζ₂ * ξ₁) := by rw [← hS]
      _ = α ^ 2 + β ^ 2 + (ζ₁ * ξ₂ + ζ₁ * ξ₂) := by rw [← hW₁, ← hW₂, hα_sq, hβ_sq, ← hdet]
      _ = α ^ 2 + β ^ 2 + 2 * (α * β) := by rw [hαβ]; ring
      _ = (α + β) ^ 2 := by ring
  let v₁ : Fin 4 → ℂ := α⁻¹ • (z 0 - z 1)
  have hv₁_sq : complexMinkowskiSq v₁ = 1 := by
    dsimp [v₁]
    rw [complexMinkowskiSq_smul, ← hW₁, ← hα_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hα_ne)]
  have hv₁_eq : v₁ 0 ^ 2 - (v₁ 1 ^ 2 + v₁ 2 ^ 2 + v₁ 3 ^ 2) = 1 := by
    have hex := complexMinkowskiSq_explicit v₁
    rw [hv₁_sq] at hex
    linear_combination -hex
  obtain ⟨G₁, hG₁, hG₁v⟩ := reduce_to_e0 v₁ hv₁_eq
  let Λ₁ : SpecialSpecialComplexLorentzGroup := givensToSpecialComplexLorentz hG₁
  have hG₁_diff01 : G₁ *ᵥ (z 0 - z 1) = ![α, 0, 0, 0] := by
    have h_scale : G₁ *ᵥ (z 0 - z 1) = α • (G₁ *ᵥ v₁) := by
      dsimp [v₁]
      rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
    rw [h_scale, hG₁v]
    ext k
    fin_cases k <;> simp
  let u : Fin 4 → ℂ := G₁ *ᵥ (z 1 - z 2)
  have hu_sq : complexMinkowskiSq u = β ^ 2 := by
    change complexMinkowskiSq (Λ₁ • (z 1 - z 2)) = β ^ 2
    rw [complexMinkowskiSq_lorentz_invariant, ← hW₂, hβ_sq]
  have h_sum_sq : complexMinkowskiSq (![α, 0, 0, 0] + u) = (α + β) ^ 2 := by
    have h_vec : ![α, 0, 0, 0] + u = Λ₁ • (z 0 - z 2) := by
      rw [← hG₁_diff01]
      change G₁ *ᵥ (z 0 - z 1) + G₁ *ᵥ (z 1 - z 2) = G₁ *ᵥ (z 0 - z 2)
      rw [← Matrix.mulVec_add]
      congr 1
      ext k
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [h_vec, complexMinkowskiSq_lorentz_invariant, h02_sq]
  have hu_exp : u 0 ^ 2 - (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) = β ^ 2 := by
    have hex := complexMinkowskiSq_explicit u
    rw [hu_sq] at hex
    linear_combination -hex
  have hsum_exp : (α + u 0) ^ 2 - (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) = (α + β) ^ 2 := by
    have hex := complexMinkowskiSq_explicit (![α, 0, 0, 0] + u)
    rw [h_sum_sq] at hex
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_add] at hex
    linear_combination -hex
  have hu0_eq : 2 * α * (u 0 - β) = 0 := by linear_combination hsum_exp - hu_exp
  have hu0 : u 0 = β := by
    have hmul := mul_eq_zero.mp hu0_eq
    rcases hmul with h2a | hsub
    · exact False.elim (mul_ne_zero (by norm_num) hα_ne h2a)
    · exact sub_eq_zero.mp hsub
  have hu_null : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by
    rw [hu0] at hu_exp
    linear_combination -hu_exp
  have hstep2 : ∃ G₂ : Matrix (Fin 4) (Fin 4) ℂ, IsGivens G₂ ∧ PreservesE0 G₂ ∧
      ∃ ρ : ℝ, ρ ^ 2 < (-β.im) ^ 2 ∧ G₂ *ᵥ u = ![β, (ρ : ℂ), 0, Complex.I * (ρ : ℂ)] := by
    by_cases hu_zero : u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0
    · refine ⟨1, IsGivens.one, ?_, 0, by nlinarith [hβ_im], ?_⟩
      · dsimp [PreservesE0]
        rw [Matrix.one_mulVec]
      · rw [Matrix.one_mulVec]
        ext k
        fin_cases k
        · exact hu0
        · simp [hu_zero.1]
        · exact hu_zero.2.1
        · simp [hu_zero.2.2]
    · let ρ : ℝ := -β.im / 2
      have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [ρ]; linarith)
      obtain ⟨G₂, hG₂, hG₂_e0, hG₂_u⟩ := exists_givens_null_spatial_target hu_null hu_zero hρ_ne
      refine ⟨G₂, hG₂, hG₂_e0, ρ, by dsimp [ρ]; nlinarith [hβ_im], ?_⟩
      rwa [hu0] at hG₂_u
  obtain ⟨G₂, hG₂, hG₂_e0, ρ, hρ_lt, hG₂_u⟩ := hstep2
  let Λ : SpecialSpecialComplexLorentzGroup := givensToSpecialComplexLorentz (IsGivens.mul hG₂ hG₁)
  let w : Fin 3 → Fin 4 → ℂ := Λ • z
  have hw01 : w 0 - w 1 = ![α, 0, 0, 0] := by
    change Λ • z 0 - Λ • z 1 = ![α, 0, 0, 0]
    rw [complexLorentz_smul_sub Λ (z 0) (z 1)]
    change (G₂ * G₁) *ᵥ (z 0 - z 1) = ![α, 0, 0, 0]
    rw [← Matrix.mulVec_mulVec, hG₁_diff01]
    have h_mul_α : G₂ *ᵥ ![α, 0, 0, 0] = α • (G₂ *ᵥ ![1, 0, 0, 0]) := by
      rw [← Matrix.mulVec_smul]
      congr 1
      ext k
      fin_cases k <;> simp
    rw [h_mul_α, hG₂_e0]
    ext k
    fin_cases k <;> simp
  have hw12 : w 1 - w 2 = ![β, (ρ : ℂ), 0, Complex.I * (ρ : ℂ)] := by
    change Λ • z 1 - Λ • z 2 = ![β, (ρ : ℂ), 0, Complex.I * (ρ : ℂ)]
    rw [complexLorentz_smul_sub Λ (z 1) (z 2)]
    change (G₂ * G₁) *ᵥ (z 1 - z 2) = ![β, (ρ : ℂ), 0, Complex.I * (ρ : ℂ)]
    rw [← Matrix.mulVec_mulVec]
    exact hG₂_u
  have hw_fwd : w ∈ forward_tube_n 3 := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · have h_congr : w (0 : Fin 3) - w ⟨(0 : Fin 3).val + 1, hi⟩ = ![α, 0, 0, 0] := hw01
      change (fun k => -((w (0 : Fin 3) - w ⟨(0 : Fin 3).val + 1, hi⟩) k).im) ∈
        forward_light_cone
      rw [h_congr]
      refine ⟨by simp [hα_im], ?_⟩
      rw [minkowskiInner_explicit]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.zero_im, neg_zero]
      nlinarith [sq_pos_of_pos hα_im]
    · have h_congr : w (1 : Fin 3) - w ⟨(1 : Fin 3).val + 1, hi⟩ =
          ![β, (ρ : ℂ), 0, Complex.I * (ρ : ℂ)] := hw12
      change (fun k => -((w (1 : Fin 3) - w ⟨(1 : Fin 3).val + 1, hi⟩) k).im) ∈
        forward_light_cone
      rw [h_congr]
      refine ⟨by simp [hβ_im], ?_⟩
      rw [minkowskiInner_explicit]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        zero_mul, one_mul, Complex.zero_im, neg_zero]
      linarith
  exact Set.mem_iUnion.mpr ⟨Λ⁻¹, w, hw_fwd, inv_smul_smul Λ z⟩

theorem mem_extended_tube_three_iff_invariantMap3 (z : Fin 3 → Fin 4 → ℂ) :
    z ∈ extended_tube_n 3 ↔ invariantMap3 z ∈ invariantExtendedTube3 := by
  constructor
  · intro hz
    exact ⟨z, hz, rfl⟩
  · intro hz
    rw [invariantExtendedTube3_eq_invariantTube11D3] at hz
    rcases hz with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW₀, hW₁, hW₂⟩
    rw [invariantMap3_apply_zero] at hW₀
    rw [invariantMap3_apply_one] at hW₁
    rw [invariantMap3_apply_two] at hW₂
    have hS : ζ₁ * ξ₂ + ζ₂ * ξ₁ =
        complexMinkowskiSq (z 0 - z 2) - complexMinkowskiSq (z 0 - z 1) -
          complexMinkowskiSq (z 1 - z 2) := by
      rw [hW₀, hW₁, hW₂]
      ring
    by_cases hdet : ζ₁ * ξ₂ - ζ₂ * ξ₁ ≠ 0
    · exact mem_extended_tube_three_of_null_witness hζ₁ hζ₂ hξ₁ hξ₂ hW₀.symm hW₁.symm hS hdet
    · push Not at hdet
      exact mem_extended_tube_three_of_null_witness_degenerate hζ₁ hζ₂ hξ₁ hξ₂
        hW₀.symm hW₁.symm hS (sub_eq_zero.mp hdet)

theorem extended_tube_three_eq_preimage_invariantExtendedTube3 :
    extended_tube_n 3 = invariantMap3 ⁻¹' invariantExtendedTube3 := by
  ext z
  exact mem_extended_tube_three_iff_invariantMap3 z

theorem mem_permutedExtendedTube_three_iff_invariantMap3 (z : Fin 3 → Fin 4 → ℂ) :
    z ∈ permutedExtendedTube 3 ↔ invariantMap3 z ∈ invariantPermutedTube3 := by
  constructor
  · intro hz
    exact ⟨z, hz, rfl⟩
  · intro hz
    rw [invariantPermutedTube3_eq_union_perm] at hz
    rcases Set.mem_iUnion.mp hz with ⟨π, hπ⟩
    rw [Set.mem_preimage, ← invariantMap3_perm, ← mem_extended_tube_three_iff_invariantMap3] at hπ
    exact Set.mem_iUnion.mpr ⟨π, hπ⟩

theorem permutedExtendedTube_three_eq_preimage_invariantPermutedTube3 :
    permutedExtendedTube 3 = invariantMap3 ⁻¹' invariantPermutedTube3 := by
  ext z
  exact mem_permutedExtendedTube_three_iff_invariantMap3 z

lemma no_differentiableOnC_extension_of_zero {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    {P : (Fin m → ℂ) → ℂ} (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hsub : D ⊆ Ω)
    (hP_diff : Differentiable ℂ P) (hP_ne : ∀ W ∈ D, P W ≠ 0)
    {W₀ : Fin m → ℂ} (hW₀ : W₀ ∈ Ω) (hPW₀ : P W₀ = 0) :
    ¬ IsHolomorphicExtensionDomainC D Ω := by
  intro hΩ
  let f : (Fin m → ℂ) → ℂ := fun W => (P W)⁻¹
  have hf_diff : DifferentiableOn ℂ f D :=
    hP_diff.differentiableOn.inv fun W hW => hP_ne W hW
  obtain ⟨F, hF_diff, hF_eq⟩ := hΩ.2.2.2 f hf_diff
  let g : (Fin m → ℂ) → ℂ := fun W => F W * P W - 1
  have hg_diff : DifferentiableOn ℂ g Ω :=
    (hF_diff.mul hP_diff.differentiableOn).sub (differentiableOn_const 1)
  have hg_D : Set.EqOn g 0 D := fun W hW => by
    dsimp [g]
    rw [hF_eq hW]
    dsimp [f]
    rw [inv_mul_cancel₀ (hP_ne W hW), sub_self]
  have hg_Ω : Set.EqOn g 0 Ω :=
    differentiableOnC_eqOn_zero_of_isPreconnected hΩ_open hΩ_conn.isPreconnected hg_diff
      hD_open hsub hD_ne hg_D
  have hg0 := hg_Ω hW₀
  dsimp [g] at hg0
  rw [hPW₀, mul_zero, zero_sub] at hg0
  exact neg_ne_zero.mpr one_ne_zero hg0

lemma no_differentiableOn_extension_of_zero {n : ℕ} {D Ω : Set (Fin n → Fin 4 → ℂ)}
    {P : (Fin n → Fin 4 → ℂ) → ℂ} (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hsub : D ⊆ Ω)
    (hP_diff : Differentiable ℂ P) (hP_ne : ∀ z ∈ D, P z ≠ 0)
    {z₀ : Fin n → Fin 4 → ℂ} (hz₀ : z₀ ∈ Ω) (hPz₀ : P z₀ = 0) :
    ¬ IsHolomorphicExtensionDomain D Ω := by
  intro hΩ
  let f : (Fin n → Fin 4 → ℂ) → ℂ := fun z => (P z)⁻¹
  have hf_diff : DifferentiableOn ℂ f D :=
    hP_diff.differentiableOn.inv fun z hz => hP_ne z hz
  obtain ⟨F, hF_diff, hF_eq⟩ := hΩ.2.2.2 f hf_diff
  let g : (Fin n → Fin 4 → ℂ) → ℂ := fun z => F z * P z - 1
  have hg_diff : DifferentiableOn ℂ g Ω :=
    (hF_diff.mul hP_diff.differentiableOn).sub (differentiableOn_const 1)
  have hg_D : Set.EqOn g 0 D := fun z hz => by
    dsimp [g]
    rw [hF_eq hz]
    dsimp [f]
    rw [inv_mul_cancel₀ (hP_ne z hz), sub_self]
  have hg_Ω : Set.EqOn g 0 Ω :=
    differentiableOn_eqOn_zero_of_isPreconnected hΩ_open hΩ_conn.isPreconnected hg_diff
      hD_open hsub hD_ne hg_D
  have hg0 := hg_Ω hz₀
  dsimp [g] at hg0
  rw [hPz₀, mul_zero, zero_sub] at hg0
  exact neg_ne_zero.mpr one_ne_zero hg0

private lemma exists_poly_separator_of_notMem_invariantAlgSet3 {W₀ : Fin 3 → ℂ}
    (hW₀ : W₀ ∉ invariantAlgSet3) :
    ∃ P : (Fin 3 → ℂ) → ℂ, Differentiable ℂ P ∧ P W₀ = 0 ∧
      ∀ W ∈ invariantExtendedTube3, P W ≠ 0 := by
  by_cases h0 : W₀ 0 ∈ nonnegRealRay
  · let c : ℝ := (W₀ 0).re
    have hc_nn : 0 ≤ c := h0.2
    have hW₀0 : W₀ 0 = (c : ℂ) := Complex.ext rfl h0.1
    refine ⟨fun W => W 0 - (c : ℂ), (differentiable_apply 0).sub (differentiable_const _),
      by dsimp only; rw [hW₀0, sub_self], fun W hW hP0 => ?_⟩
    have hW_ray : W 0 ∈ nonnegRealRay := by
      have hWeq : W 0 = (c : ℂ) := sub_eq_zero.mp hP0
      rw [hWeq]
      exact ⟨Complex.ofReal_im c, by simpa using hc_nn⟩
    exact (invariantExtendedTube3_subset_invariantAlgSet3 hW).1 hW_ray
  · by_cases h1 : W₀ 1 ∈ nonnegRealRay
    · let c : ℝ := (W₀ 1).re
      have hc_nn : 0 ≤ c := h1.2
      have hW₀1 : W₀ 1 = (c : ℂ) := Complex.ext rfl h1.1
      refine ⟨fun W => W 1 - (c : ℂ), (differentiable_apply 1).sub (differentiable_const _),
        by dsimp only; rw [hW₀1, sub_self], fun W hW hP0 => ?_⟩
      have hW_ray : W 1 ∈ nonnegRealRay := by
        have hWeq : W 1 = (c : ℂ) := sub_eq_zero.mp hP0
        rw [hWeq]
        exact ⟨Complex.ofReal_im c, by simpa using hc_nn⟩
      exact (invariantExtendedTube3_subset_invariantAlgSet3 hW).2.1 hW_ray
    · by_cases h2 : ∃ s : ℝ, 0 < s ∧
          (s : ℂ) ^ 2 * W₀ 0 + (s : ℂ) * (W₀ 2 - W₀ 0 - W₀ 1) + W₀ 1 ∈ nonnegRealRay
      · obtain ⟨s, hs_pos, hs_ray⟩ := h2
        let val : ℂ := (s : ℂ) ^ 2 * W₀ 0 + (s : ℂ) * (W₀ 2 - W₀ 0 - W₀ 1) + W₀ 1
        let c : ℝ := val.re
        have hc_nn : 0 ≤ c := hs_ray.2
        have hval_eq : val = (c : ℂ) := Complex.ext rfl hs_ray.1
        let P : (Fin 3 → ℂ) → ℂ := fun W =>
          (s : ℂ) ^ 2 * W 0 + (s : ℂ) * (W 2 - W 0 - W 1) + W 1 - (c : ℂ)
        have hP_diff : Differentiable ℂ P :=
          ((((differentiable_const _).mul (differentiable_apply 0)).add
            ((differentiable_const _).mul
              (((differentiable_apply 2).sub (differentiable_apply 0)).sub
                (differentiable_apply 1)))).add
            (differentiable_apply 1)).sub (differentiable_const _)
        refine ⟨P, hP_diff, ?_, fun W hW hP0 => ?_⟩
        · dsimp [P]
          change val - (c : ℂ) = 0
          rw [hval_eq, sub_self]
        · have hW_ray :
              (s : ℂ) ^ 2 * W 0 + (s : ℂ) * (W 2 - W 0 - W 1) + W 1 ∈ nonnegRealRay := by
            have hWeq : (s : ℂ) ^ 2 * W 0 + (s : ℂ) * (W 2 - W 0 - W 1) + W 1 = (c : ℂ) :=
              sub_eq_zero.mp hP0
            rw [hWeq]
            exact ⟨Complex.ofReal_im c, by simpa using hc_nn⟩
          exact (invariantExtendedTube3_subset_invariantAlgSet3 hW).2.2.1 s hs_pos hW_ray
      · have h3 : ∃ r : ℝ, 0 < r ∧ kallenWightmanPoly (W₀ 0) (W₀ 1) (W₀ 2) r = 0 := by
          by_contra h_none
          push Not at h_none
          exact hW₀ ⟨h0, h1, fun s hs hray => h2 ⟨s, hs, hray⟩, h_none⟩
        obtain ⟨r, hr_pos, hr_zero⟩ := h3
        let P : (Fin 3 → ℂ) → ℂ := fun W => kallenWightmanPoly (W 0) (W 1) (W 2) r
        have hP_diff : Differentiable ℂ P := by
          have h_eq : P = fun W => (r : ℂ) ^ 2 + (r : ℂ) * (W 0 + W 1 - W 2) + W 0 * W 1 := rfl
          rw [h_eq]
          exact ((differentiable_const _).add
            ((differentiable_const _).mul
              (((differentiable_apply 0).add (differentiable_apply 1)).sub
                (differentiable_apply 2)))).add
            ((differentiable_apply 0).mul (differentiable_apply 1))
        refine ⟨P, hP_diff, hr_zero, fun W hW => invariantExtendedTube3_kwPoly_ne_zero hW hr_pos.le⟩

theorem isDomainOfHolomorphyC_invariantExtendedTube3 :
    IsDomainOfHolomorphyC invariantExtendedTube3 := by
  refine ⟨isOpen_invariantExtendedTube3, isConnected_invariantExtendedTube3, fun Ω hΩ => ?_⟩
  by_cases h_sub_alg : Ω ⊆ invariantAlgSet3
  · have h_base_Ω : basePointInv3 ∈ Ω :=
      hΩ.2.2.1 (invariantTube11D3_subset_invariantExtendedTube3 basePointInv3_mem_invariantTube11D3)
    have h_sub_cc : Ω ⊆ connectedComponentIn invariantAlgSet3 basePointInv3 :=
      hΩ.2.1.isPreconnected.subset_connectedComponentIn h_base_Ω h_sub_alg
    rw [← invariantExtendedTube3_eq_connectedComponentIn] at h_sub_cc
    exact Set.Subset.antisymm h_sub_cc hΩ.2.2.1
  · obtain ⟨W₀, hW₀_Ω, hW₀_alg⟩ := Set.not_subset.mp h_sub_alg
    obtain ⟨P, hP_diff, hPW₀, hP_ne⟩ := exists_poly_separator_of_notMem_invariantAlgSet3 hW₀_alg
    exact False.elim (no_differentiableOnC_extension_of_zero isOpen_invariantExtendedTube3
      isConnected_invariantExtendedTube3.nonempty hΩ.1 hΩ.2.1 hΩ.2.2.1 hP_diff hP_ne
      hW₀_Ω hPW₀ hΩ)

theorem isDomainOfHolomorphy_extended_tube_three :
    IsDomainOfHolomorphy (extended_tube_n 3) := by
  refine ⟨extended_tube_is_open 3, extended_tube_is_connected 3, fun Ω hΩ => ?_⟩
  by_cases h_sub_alg : ∀ z ∈ Ω, invariantMap3 z ∈ invariantAlgSet3
  · have h_img_pre : IsPreconnected (invariantMap3 '' Ω) :=
      hΩ.2.1.isPreconnected.image invariantMap3 continuous_invariantMap3.continuousOn
    have h_base_img : basePointInv3 ∈ invariantMap3 '' Ω := by
      have h_base_inv : basePointInv3 ∈ invariantExtendedTube3 :=
        invariantTube11D3_subset_invariantExtendedTube3 basePointInv3_mem_invariantTube11D3
      rcases h_base_inv with ⟨z_b, hz_b, hzb_eq⟩
      exact ⟨z_b, hΩ.2.2.1 hz_b, hzb_eq⟩
    have h_img_alg : invariantMap3 '' Ω ⊆ invariantAlgSet3 := by
      rintro _ ⟨z, hz, rfl⟩
      exact h_sub_alg z hz
    have h_sub_cc : invariantMap3 '' Ω ⊆ connectedComponentIn invariantAlgSet3 basePointInv3 :=
      h_img_pre.subset_connectedComponentIn h_base_img h_img_alg
    rw [← invariantExtendedTube3_eq_connectedComponentIn] at h_sub_cc
    have h_sub_et : Ω ⊆ extended_tube_n 3 := by
      intro z hz
      rw [extended_tube_three_eq_preimage_invariantExtendedTube3]
      exact h_sub_cc ⟨z, hz, rfl⟩
    exact Set.Subset.antisymm h_sub_et hΩ.2.2.1
  · push Not at h_sub_alg
    obtain ⟨z₀, hz₀_Ω, hz₀_alg⟩ := h_sub_alg
    obtain ⟨P, hP_diff, hPW₀, hP_ne⟩ := exists_poly_separator_of_notMem_invariantAlgSet3 hz₀_alg
    let Q : (Fin 3 → Fin 4 → ℂ) → ℂ := P ∘ invariantMap3
    have hQ_diff : Differentiable ℂ Q := hP_diff.comp differentiable_invariantMap3
    have hQ_ne : ∀ z ∈ extended_tube_n 3, Q z ≠ 0 := fun z hz =>
      hP_ne (invariantMap3 z) ⟨z, hz, rfl⟩
    exact False.elim (no_differentiableOn_extension_of_zero (extended_tube_is_open 3)
      (extended_tube_is_connected 3).nonempty hΩ.1 hΩ.2.1 hΩ.2.2.1 hQ_diff hQ_ne
      hz₀_Ω hPW₀ hΩ)

lemma extended_tube_eq_univ_of_le_one {n : ℕ} (hn : n ≤ 1) :
    extended_tube_n n = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true]
  refine Set.mem_iUnion.mpr ⟨1, z, ?_, one_smul _ _⟩
  intro i hi
  omega

theorem isDomainOfHolomorphy_extended_tube_of_le_three {n : ℕ} (hn : n ≤ 3) :
    IsDomainOfHolomorphy (extended_tube_n n) := by
  rcases eq_or_lt_of_le hn with rfl | h_lt3
  · exact isDomainOfHolomorphy_extended_tube_three
  · have hn2 : n ≤ 2 := by omega
    rcases eq_or_lt_of_le hn2 with rfl | h_lt2
    · exact isDomainOfHolomorphy_extended_tube_two
    · rw [extended_tube_eq_univ_of_le_one (by omega)]
      exact isDomainOfHolomorphy_univ n

theorem phase4_1_invariant_extended_tube_summary :
    IsOpen invariantExtendedTube3 ∧
    IsConnected invariantExtendedTube3 ∧
    IsOpen invariantPermutedTube3 ∧
    IsConnected invariantPermutedTube3 ∧
    invariantExtendedTube3 = invariantTube11D3 ∧
    invariantExtendedTube3 = connectedComponentIn invariantAlgSet3 basePointInv3 ∧
    extended_tube_n 3 = invariantMap3 ⁻¹' invariantExtendedTube3 ∧
    permutedExtendedTube 3 = invariantMap3 ⁻¹' invariantPermutedTube3 ∧
    IsDomainOfHolomorphyC invariantExtendedTube3 ∧
    IsDomainOfHolomorphy (extended_tube_n 3) ∧
    ¬ IsDomainOfHolomorphy (permutedExtendedTube 3) :=
  ⟨isOpen_invariantExtendedTube3,
   isConnected_invariantExtendedTube3,
   isOpen_invariantPermutedTube3,
   isConnected_invariantPermutedTube3,
   invariantExtendedTube3_eq_invariantTube11D3,
   invariantExtendedTube3_eq_connectedComponentIn,
   extended_tube_three_eq_preimage_invariantExtendedTube3,
   permutedExtendedTube_three_eq_preimage_invariantPermutedTube3,
   isDomainOfHolomorphyC_invariantExtendedTube3,
   isDomainOfHolomorphy_extended_tube_three,
   fun h => (by decide : ¬ (3 ≤ 2)) ((isDomainOfHolomorphy_permutedExtendedTube_iff 3).mp h)⟩

private def projZeroCLM (m : ℕ) : (Fin m → Fin 4 → ℂ) →L[ℂ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ) 0).comp
      (ContinuousLinearMap.proj (R := ℂ) (ι := Fin m) (φ := fun _ => Fin 4 → ℂ) i)

private def embedZeroCLM (m : ℕ) : (Fin m → ℂ) →L[ℂ] (Fin m → Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun μ =>
      if μ = 0 then ContinuousLinearMap.proj (R := ℂ) (ι := Fin m) (φ := fun _ => ℂ) i
      else 0

private lemma projZeroCLM_embedZeroCLM (m : ℕ) (W : Fin m → ℂ) :
    projZeroCLM m (embedZeroCLM m W) = W := by
  ext i
  simp [projZeroCLM, embedZeroCLM]

theorem analyticOnNhd_of_differentiableOnC {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  let P := projZeroCLM m
  let E := embedZeroCLM m
  let U' : Set (Fin m → Fin 4 → ℂ) := P ⁻¹' U
  have hU' : IsOpen U' := hU.preimage P.continuous
  have hg_diff : DifferentiableOn ℂ (f ∘ P) U' :=
    hf.comp P.differentiable.differentiableOn fun _ hz => hz
  have hg_an : AnalyticOnNhd ℂ (f ∘ P) U' :=
    analyticOnNhd_of_differentiableOn_cfg hU' hg_diff
  intro W hW
  have hmem : E W ∈ U' := by
    change P (E W) ∈ U
    rw [projZeroCLM_embedZeroCLM]
    exact hW
  have hcomp : AnalyticAt ℂ ((f ∘ P) ∘ E) W := (hg_an (E W) hmem).comp (E.analyticAt W)
  have h_eq : (f ∘ P) ∘ E = f := by
    ext W'
    exact congrArg f (projZeroCLM_embedZeroCLM m W')
  rwa [h_eq] at hcomp

theorem differentiableOn_iff_analyticOnNhdC {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {f : (Fin m → ℂ) → ℂ} :
    DifferentiableOn ℂ f U ↔ AnalyticOnNhd ℂ f U :=
  ⟨analyticOnNhd_of_differentiableOnC hU, fun h => h.differentiableOn⟩

theorem isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC {m : ℕ}
    {D Ω : Set (Fin m → ℂ)} (hD_open : IsOpen D) :
    IsAnalyticExtensionDomainC D Ω ↔ IsHolomorphicExtensionDomainC D Ω := by
  constructor
  · rintro ⟨hΩ_open, hΩ_conn, hD_sub, h_ext⟩
    refine ⟨hΩ_open, hΩ_conn, hD_sub, fun f hf => ?_⟩
    obtain ⟨F, hF_an, hF_eq⟩ := h_ext f (analyticOnNhd_of_differentiableOnC hD_open hf)
    exact ⟨F, hF_an.differentiableOn, hF_eq⟩
  · rintro ⟨hΩ_open, hΩ_conn, hD_sub, h_ext⟩
    refine ⟨hΩ_open, hΩ_conn, hD_sub, fun f hf => ?_⟩
    obtain ⟨F, hF_diff, hF_eq⟩ := h_ext f hf.differentiableOn
    exact ⟨F, analyticOnNhd_of_differentiableOnC hΩ_open hF_diff, hF_eq⟩

def cutSqrt (w : ℂ) : ℂ :=
  -Complex.I * Complex.exp (Complex.log (-w) / 2)

lemma cutSqrt_sq {w : ℂ} (hw : w ∉ nonnegRealRay) : cutSqrt w ^ 2 = w := by
  have hne : -w ≠ 0 := Complex.slitPlane_ne_zero (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp hw)
  dsimp [cutSqrt]
  calc (-Complex.I * Complex.exp (Complex.log (-w) / 2)) ^ 2
      = Complex.I ^ 2 * (Complex.exp (Complex.log (-w) / 2) *
          Complex.exp (Complex.log (-w) / 2)) := by ring
    _ = -1 * Complex.exp (Complex.log (-w) / 2 + Complex.log (-w) / 2) := by
        rw [Complex.I_sq, ← Complex.exp_add]
    _ = -Complex.exp (Complex.log (-w)) := by
        rw [add_halves]
        ring
    _ = -(-w) := by rw [Complex.exp_log hne]
    _ = w := neg_neg w

lemma cutSqrt_neg_im_pos {w : ℂ} (hw : w ∉ nonnegRealRay) : 0 < -(cutSqrt w).im := by
  have harg := cutArg_mem_Ioo hw
  have h_log : Complex.log (-w) =
      (Real.log ‖-w‖ : ℂ) + (cutArg w : ℂ) * Complex.I := by
    have hre_im := Complex.re_add_im (Complex.log (-w))
    rw [Complex.log_re, Complex.log_im] at hre_im
    exact hre_im.symm
  have h_half : Complex.log (-w) / 2 =
      ((Real.log ‖-w‖ / 2 : ℝ) : ℂ) + ((cutArg w / 2 : ℝ) : ℂ) * Complex.I := by
    rw [h_log]
    push_cast
    ring
  have h_exp : Complex.exp (Complex.log (-w) / 2) =
      ((Real.exp (Real.log ‖-w‖ / 2) : ℝ) : ℂ) *
        (((Real.cos (cutArg w / 2) : ℝ) : ℂ) +
          ((Real.sin (cutArg w / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [h_half, Complex.exp_add, Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  have him_eq : -(cutSqrt w).im = Real.exp (Real.log ‖-w‖ / 2) * Real.cos (cutArg w / 2) := by
    dsimp [cutSqrt]
    rw [h_exp]
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [him_eq]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  constructor <;> linarith [harg.1, harg.2]

lemma cutSqrt_ne_zero {w : ℂ} (hw : w ∉ nonnegRealRay) : cutSqrt w ≠ 0 := fun h0 => by
  have him := cutSqrt_neg_im_pos hw
  rw [h0, Complex.zero_im, neg_zero] at him
  exact lt_irrefl 0 him

lemma differentiableAt_cutSqrt {w : ℂ} (hw : w ∉ nonnegRealRay) : DifferentiableAt ℂ cutSqrt w := by
  have hslit : -w ∈ Complex.slitPlane := notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp hw
  have hlog : DifferentiableAt ℂ (fun u : ℂ => Complex.log (-u)) w :=
    (Complex.differentiableAt_log hslit).comp w differentiable_neg.differentiableAt
  exact (differentiableAt_const (-Complex.I)).mul ((hlog.div_const 2).cexp)

lemma differentiableOn_cutSqrt : DifferentiableOn ℂ cutSqrt { w : ℂ | w ∉ nonnegRealRay } :=
  fun _ hw => (differentiableAt_cutSqrt hw).differentiableWithinAt

lemma analyticOnNhd_cutSqrt : AnalyticOnNhd ℂ cutSqrt { w : ℂ | w ∉ nonnegRealRay } :=
  (Complex.analyticOnNhd_iff_differentiableOn
    (by change IsOpen nonnegRealRayᶜ; exact isOpen_compl_nonnegRealRay)).mpr
    differentiableOn_cutSqrt

def invariantCutDomain2 : Set (Fin 1 → ℂ) :=
  { W | W 0 ∉ nonnegRealRay }

lemma isOpen_invariantCutDomain2 : IsOpen invariantCutDomain2 := by
  change IsOpen ((fun W : Fin 1 → ℂ => W 0) ⁻¹' nonnegRealRayᶜ)
  exact isOpen_compl_nonnegRealRay.preimage (continuous_apply (0 : Fin 1))

def sectionMap2 (W : Fin 1 → ℂ) : Fin 2 → Fin 4 → ℂ :=
  ![![cutSqrt (W 0), 0, 0, 0], 0]

lemma differentiableAt_sectionMap2 {W : Fin 1 → ℂ} (hW : W ∈ invariantCutDomain2) :
    DifferentiableAt ℂ sectionMap2 W := by
  refine differentiableAt_pi.mpr fun i => ?_
  fin_cases i
  · refine differentiableAt_pi.mpr fun μ => ?_
    fin_cases μ
    · have h0 : DifferentiableAt ℂ (fun W' : Fin 1 → ℂ => W' 0) W :=
        (differentiable_apply (0 : Fin 1)).differentiableAt
      exact (differentiableAt_cutSqrt hW).comp W h0
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
  · exact differentiableAt_const 0

lemma differentiableOn_sectionMap2 :
    DifferentiableOn ℂ sectionMap2 invariantCutDomain2 :=
  fun _ hW => (differentiableAt_sectionMap2 hW).differentiableWithinAt

lemma analyticOnNhd_sectionMap2 :
    AnalyticOnNhd ℂ sectionMap2 invariantCutDomain2 := by
  have h_coord : ∀ (i : Fin 2) (μ : Fin 4),
      AnalyticOnNhd ℂ (fun W : Fin 1 → ℂ => sectionMap2 W i μ) invariantCutDomain2 := by
    intro i μ
    refine analyticOnNhd_of_differentiableOnC isOpen_invariantCutDomain2 fun W hW => ?_
    have hd := differentiableAt_sectionMap2 hW
    have hd_i := (differentiableAt_pi.mp hd) i
    exact ((differentiableAt_pi.mp hd_i) μ).differentiableWithinAt
  intro W hW
  exact AnalyticAt.pi fun i => AnalyticAt.pi fun μ => h_coord i μ W hW

theorem invariantMap2_sectionMap2 {W : Fin 1 → ℂ} (hW : W ∈ invariantCutDomain2) :
    invariantMap2 (sectionMap2 W) = W := by
  ext k
  have hk0 : k = 0 := Fin.ext (by omega)
  subst hk0
  dsimp [invariantMap2, sectionMap2]
  have hsub : ![(cutSqrt (W 0)), 0, 0, 0] - (0 : Fin 4 → ℂ) = ![cutSqrt (W 0), 0, 0, 0] := by
    ext μ; simp
  rw [hsub, complexMinkowskiSq_explicit]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [cutSqrt_sq hW]
  ring

lemma sectionMap2_mem_forward_tube {W : Fin 1 → ℂ} (hW : W ∈ invariantCutDomain2) :
    sectionMap2 W ∈ forward_tube_n 2 := by
  intro i hi
  have hi0 : i = 0 := Fin.ext (by omega)
  subst hi0
  have hsub : sectionMap2 W (0 : Fin 2) - sectionMap2 W ⟨(0 : Fin 2).val + 1, hi⟩ =
      ![cutSqrt (W 0), 0, 0, 0] := by
    ext μ
    fin_cases μ <;> simp [sectionMap2]
  change (fun k => -((sectionMap2 W (0 : Fin 2) -
    sectionMap2 W ⟨(0 : Fin 2).val + 1, hi⟩) k).im) ∈ forward_light_cone
  rw [hsub]
  refine ⟨by simp [cutSqrt_neg_im_pos hW], ?_⟩
  rw [minkowskiInner_explicit]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.zero_im, neg_zero]
  nlinarith [sq_pos_of_pos (cutSqrt_neg_im_pos hW)]

lemma invariantMap2_image_extended_tube :
    invariantMap2 '' (extended_tube_n 2) = invariantCutDomain2 := by
  ext W
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact extended_tube_subset_pairwiseCutDomain 2 hz 0 1 (by decide)
  · intro hW
    exact ⟨sectionMap2 W, forward_tube_subset_extended_tube_n 2 (sectionMap2_mem_forward_tube hW),
      invariantMap2_sectionMap2 hW⟩

theorem isConnected_invariantCutDomain2 : IsConnected invariantCutDomain2 := by
  rw [← invariantMap2_image_extended_tube]
  exact (extended_tube_is_connected 2).image invariantMap2 continuous_invariantMap2.continuousOn

theorem extended_tube_two_eq_preimage_invariantCutDomain2 :
    extended_tube_n 2 = invariantMap2 ⁻¹' invariantCutDomain2 := by
  ext z
  rw [mem_extended_tube_two_iff]
  rfl

theorem pairwiseCutDomain_two_eq_preimage_invariantCutDomain2 :
    pairwiseCutDomain 2 = invariantMap2 ⁻¹' invariantCutDomain2 := by
  rw [← extended_tube_two_eq_pairwiseCutDomain]
  exact extended_tube_two_eq_preimage_invariantCutDomain2

theorem isDomainOfHolomorphyC_invariantCutDomain2 :
    IsDomainOfHolomorphyC invariantCutDomain2 := by
  refine ⟨isOpen_invariantCutDomain2, isConnected_invariantCutDomain2, fun Ω hΩ => ?_⟩
  by_cases h_sub : Ω ⊆ invariantCutDomain2
  · exact Set.Subset.antisymm h_sub hΩ.2.2.1
  · obtain ⟨W₀, hW₀_Ω, hW₀_cut⟩ := Set.not_subset.mp h_sub
    have h_ray : W₀ 0 ∈ nonnegRealRay := not_not.mp hW₀_cut
    let c : ℝ := (W₀ 0).re
    have hc_nn : 0 ≤ c := h_ray.2
    have hW₀0 : W₀ 0 = (c : ℂ) := Complex.ext rfl h_ray.1
    let P : (Fin 1 → ℂ) → ℂ := fun W => W 0 - (c : ℂ)
    have hP_diff : Differentiable ℂ P := (differentiable_apply 0).sub (differentiable_const _)
    have hP_zero : P W₀ = 0 := by
      dsimp [P]
      rw [hW₀0, sub_self]
    have hP_ne : ∀ W ∈ invariantCutDomain2, P W ≠ 0 := by
      intro W hW hP0
      have hWeq : W 0 = (c : ℂ) := sub_eq_zero.mp hP0
      exact hW ⟨by rw [hWeq, Complex.ofReal_im], by simpa [hWeq] using hc_nn⟩
    exact False.elim (no_differentiableOnC_extension_of_zero isOpen_invariantCutDomain2
      isConnected_invariantCutDomain2.nonempty hΩ.1 hΩ.2.1 hΩ.2.2.1 hP_diff hP_ne
      hW₀_Ω hP_zero hΩ)

lemma isOpen_invariantCutDomain3 : IsOpen invariantCutDomain3 := by
  have h_eq : invariantCutDomain3 =
      ⋂ k : Fin 3, (fun W : Fin 3 → ℂ => W k) ⁻¹' { w : ℂ | w ∉ nonnegRealRay } := by
    ext W
    simp [invariantCutDomain3]
  rw [h_eq]
  exact isOpen_iInter_of_finite fun k => isOpen_compl_nonnegRealRay.preimage (continuous_apply k)

theorem pairwiseCutDomain_three_eq_preimage_invariantCutDomain3 :
    pairwiseCutDomain 3 = invariantMap3 ⁻¹' invariantCutDomain3 := by
  ext z
  exact mem_pairwiseCutDomain_three_iff z

private lemma isConnected_compl_nonnegRealRay : IsConnected { w : ℂ | w ∉ nonnegRealRay } := by
  have h_img :
      { w : ℂ | w ∉ nonnegRealRay } = (fun W : Fin 1 → ℂ => W 0) '' invariantCutDomain2 := by
    ext w
    constructor
    · intro hw
      exact ⟨fun _ => w, hw, rfl⟩
    · rintro ⟨W, hW, rfl⟩
      exact hW
  rw [h_img]
  exact isConnected_invariantCutDomain2.image (fun W : Fin 1 → ℂ => W 0)
    (continuous_apply 0).continuousOn

theorem isConnected_invariantCutDomain3 : IsConnected invariantCutDomain3 := by
  have h_pi : invariantCutDomain3 =
      Set.univ.pi (fun _ : Fin 3 => { w : ℂ | w ∉ nonnegRealRay }) := by
    ext W
    simp [invariantCutDomain3]
  rw [h_pi]
  exact isConnected_univ_pi.mpr fun _ => isConnected_compl_nonnegRealRay

theorem isDomainOfHolomorphyC_invariantCutDomain3 :
    IsDomainOfHolomorphyC invariantCutDomain3 := by
  refine ⟨isOpen_invariantCutDomain3, isConnected_invariantCutDomain3, fun Ω hΩ => ?_⟩
  by_cases h_sub : Ω ⊆ invariantCutDomain3
  · exact Set.Subset.antisymm h_sub hΩ.2.2.1
  · obtain ⟨W₀, hW₀_Ω, hW₀_cut⟩ := Set.not_subset.mp h_sub
    have h_ex : ∃ k : Fin 3, W₀ k ∈ nonnegRealRay := by
      by_contra h_none
      push Not at h_none
      exact hW₀_cut h_none
    obtain ⟨k, hk_ray⟩ := h_ex
    let c : ℝ := (W₀ k).re
    have hc_nn : 0 ≤ c := hk_ray.2
    have hW₀k : W₀ k = (c : ℂ) := Complex.ext rfl hk_ray.1
    let P : (Fin 3 → ℂ) → ℂ := fun W => W k - (c : ℂ)
    have hP_diff : Differentiable ℂ P := (differentiable_apply k).sub (differentiable_const _)
    have hP_zero : P W₀ = 0 := by
      dsimp [P]
      rw [hW₀k, sub_self]
    have hP_ne : ∀ W ∈ invariantCutDomain3, P W ≠ 0 := by
      intro W hW hP0
      have hWeq : W k = (c : ℂ) := sub_eq_zero.mp hP0
      exact hW k ⟨by rw [hWeq, Complex.ofReal_im], by simpa [hWeq] using hc_nn⟩
    exact False.elim (no_differentiableOnC_extension_of_zero isOpen_invariantCutDomain3
      isConnected_invariantCutDomain3.nonempty hΩ.1 hΩ.2.1 hΩ.2.2.1 hP_diff hP_ne
      hW₀_Ω hP_zero hΩ)

def sectionAlpha3 (W : Fin 3 → ℂ) : ℂ :=
  cutSqrt (W 0)

def sectionBeta3 (W : Fin 3 → ℂ) : ℂ :=
  (W 2 - W 0 - W 1) / (2 * sectionAlpha3 W)

def sectionDelta3 (W : Fin 3 → ℂ) : ℂ :=
  sectionBeta3 W ^ 2 - W 1

def sectionDiff1 (W : Fin 3 → ℂ) : Fin 4 → ℂ :=
  ![sectionAlpha3 W, 0, 0, 0]

def sectionDiff2Param (ε : ℂ) (W : Fin 3 → ℂ) : Fin 4 → ℂ :=
  ![sectionBeta3 W, (ε + ε⁻¹ * sectionDelta3 W) / 2,
    (ε - ε⁻¹ * sectionDelta3 W) / (2 * Complex.I), 0]

def sectionMap3Param (ε : ℂ) (W : Fin 3 → ℂ) : Fin 3 → Fin 4 → ℂ :=
  ![sectionDiff1 W + sectionDiff2Param ε W, sectionDiff2Param ε W, 0]

def sectionMap3 (W : Fin 3 → ℂ) : Fin 3 → Fin 4 → ℂ :=
  sectionMap3Param 1 W

lemma differentiableAt_sectionAlpha3 {W : Fin 3 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ sectionAlpha3 W :=
  (differentiableAt_cutSqrt hW0).comp W (differentiable_apply 0 W)

lemma differentiableAt_sectionBeta3 {W : Fin 3 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ sectionBeta3 W := by
  have hnum : DifferentiableAt ℂ (fun W' : Fin 3 → ℂ => W' 2 - W' 0 - W' 1) W :=
    ((differentiable_apply 2 W).sub (differentiable_apply 0 W)).sub (differentiable_apply 1 W)
  have hden : DifferentiableAt ℂ (fun W' : Fin 3 → ℂ => (2 : ℂ) * sectionAlpha3 W') W :=
    (differentiableAt_sectionAlpha3 hW0).const_mul (2 : ℂ)
  have hden_ne : (2 : ℂ) * sectionAlpha3 W ≠ 0 := mul_ne_zero (by norm_num) (cutSqrt_ne_zero hW0)
  have h_eq : sectionBeta3 = fun W' : Fin 3 → ℂ =>
      (W' 2 - W' 0 - W' 1) * ((2 : ℂ) * sectionAlpha3 W')⁻¹ := by
    ext W'
    exact div_eq_mul_inv _ _
  rw [h_eq]
  have h_inv : DifferentiableAt ℂ (fun x : ℂ => x⁻¹) ((2 : ℂ) * sectionAlpha3 W) :=
    differentiableAt_id.inv hden_ne
  have h_inv_den : DifferentiableAt ℂ (fun W' : Fin 3 → ℂ => ((2 : ℂ) * sectionAlpha3 W')⁻¹) W :=
    h_inv.comp W hden
  exact hnum.mul h_inv_den

lemma differentiableAt_sectionDelta3 {W : Fin 3 → ℂ} (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ sectionDelta3 W :=
  ((differentiableAt_sectionBeta3 hW0).pow 2).sub (differentiable_apply 1 W)

lemma differentiableAt_sectionDiff2Param (ε : ℂ) {W : Fin 3 → ℂ}
    (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ (sectionDiff2Param ε) W := by
  refine differentiableAt_pi.mpr fun μ => ?_
  fin_cases μ
  · exact differentiableAt_sectionBeta3 hW0
  · have h_eq : (fun y : Fin 3 → ℂ => (ε + ε⁻¹ * sectionDelta3 y) / (2 : ℂ)) =
        fun y => (ε + ε⁻¹ * sectionDelta3 y) * (2 : ℂ)⁻¹ := by
      ext y; exact div_eq_mul_inv _ _
    change DifferentiableAt ℂ (fun y : Fin 3 → ℂ => (ε + ε⁻¹ * sectionDelta3 y) / (2 : ℂ)) W
    rw [h_eq]
    exact ((differentiableAt_const ε).add
      ((differentiableAt_const ε⁻¹).mul (differentiableAt_sectionDelta3 hW0))).mul
      (differentiableAt_const _)
  · have h_eq : (fun y : Fin 3 → ℂ => (ε - ε⁻¹ * sectionDelta3 y) / (2 * Complex.I)) =
        fun y => (ε - ε⁻¹ * sectionDelta3 y) * (2 * Complex.I)⁻¹ := by
      ext y; exact div_eq_mul_inv _ _
    change DifferentiableAt ℂ
      (fun y : Fin 3 → ℂ => (ε - ε⁻¹ * sectionDelta3 y) / (2 * Complex.I)) W
    rw [h_eq]
    exact ((differentiableAt_const ε).sub
      ((differentiableAt_const ε⁻¹).mul (differentiableAt_sectionDelta3 hW0))).mul
      (differentiableAt_const _)
  · exact differentiableAt_const 0

lemma differentiableAt_sectionMap3Param (ε : ℂ) {W : Fin 3 → ℂ}
    (hW0 : W 0 ∉ nonnegRealRay) :
    DifferentiableAt ℂ (sectionMap3Param ε) W := by
  have hdiff1 : DifferentiableAt ℂ sectionDiff1 W := by
    refine differentiableAt_pi.mpr fun μ => ?_
    fin_cases μ
    · exact differentiableAt_sectionAlpha3 hW0
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
  have hdiff2 := differentiableAt_sectionDiff2Param ε hW0
  refine differentiableAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hdiff1.add hdiff2
  · exact hdiff2
  · exact differentiableAt_const 0

lemma differentiableOn_sectionMap3Param (ε : ℂ) :
    DifferentiableOn ℂ (sectionMap3Param ε) { W : Fin 3 → ℂ | W 0 ∉ nonnegRealRay } :=
  fun _ hW0 => (differentiableAt_sectionMap3Param ε hW0).differentiableWithinAt

lemma differentiableOn_sectionMap3 :
    DifferentiableOn ℂ sectionMap3 invariantCutDomain3 :=
  fun _ hW => (differentiableAt_sectionMap3Param 1 (hW 0)).differentiableWithinAt

lemma analyticOnNhd_sectionMap3Param (ε : ℂ) :
    AnalyticOnNhd ℂ (sectionMap3Param ε) { W : Fin 3 → ℂ | W 0 ∉ nonnegRealRay } := by
  have h_open : IsOpen { W : Fin 3 → ℂ | W 0 ∉ nonnegRealRay } := by
    change IsOpen ((fun W : Fin 3 → ℂ => W 0) ⁻¹' nonnegRealRayᶜ)
    exact isOpen_compl_nonnegRealRay.preimage (continuous_apply (0 : Fin 3))
  have h_coord : ∀ (i : Fin 3) (μ : Fin 4),
      AnalyticOnNhd ℂ (fun W : Fin 3 → ℂ => sectionMap3Param ε W i μ)
        { W : Fin 3 → ℂ | W 0 ∉ nonnegRealRay } := by
    intro i μ
    refine analyticOnNhd_of_differentiableOnC h_open fun W hW => ?_
    have hd := differentiableAt_sectionMap3Param ε hW
    have hd_i := (differentiableAt_pi.mp hd) i
    exact ((differentiableAt_pi.mp hd_i) μ).differentiableWithinAt
  intro W hW
  exact AnalyticAt.pi fun i => AnalyticAt.pi fun μ => h_coord i μ W hW

lemma analyticOnNhd_sectionMap3 :
    AnalyticOnNhd ℂ sectionMap3 invariantCutDomain3 :=
  (analyticOnNhd_sectionMap3Param 1).mono fun _ hW => hW 0

theorem invariantMap3_sectionMap3Param {ε : ℂ} (hε : ε ≠ 0) {W : Fin 3 → ℂ}
    (hW0 : W 0 ∉ nonnegRealRay) :
    invariantMap3 (sectionMap3Param ε W) = W := by
  have hα_sq : sectionAlpha3 W ^ 2 = W 0 := cutSqrt_sq hW0
  have hα_ne : sectionAlpha3 W ≠ 0 := cutSqrt_ne_zero hW0
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have h01 : sectionMap3Param ε W 0 - sectionMap3Param ε W 1 = sectionDiff1 W := by
    ext μ; simp [sectionMap3Param]
  have h12 : sectionMap3Param ε W 1 - sectionMap3Param ε W 2 = sectionDiff2Param ε W := by
    ext μ; simp [sectionMap3Param]
  have h02 : sectionMap3Param ε W 0 - sectionMap3Param ε W 2 =
      sectionDiff1 W + sectionDiff2Param ε W := by
    ext μ; simp [sectionMap3Param]
  have hd1_sq : complexMinkowskiSq (sectionDiff1 W) = W 0 := by
    rw [complexMinkowskiSq_explicit]
    simp only [sectionDiff1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hα_sq]
    ring
  have hd2_sq : complexMinkowskiSq (sectionDiff2Param ε W) = W 1 := by
    rw [complexMinkowskiSq_explicit]
    simp only [sectionDiff2Param, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [sectionDelta3]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc sectionBeta3 W ^ 2 -
          ((ε + ε⁻¹ * (sectionBeta3 W ^ 2 - W 1)) / 2) ^ 2 -
          ((ε - ε⁻¹ * (sectionBeta3 W ^ 2 - W 1)) / (2 * Complex.I)) ^ 2 - 0 ^ 2
        = sectionBeta3 W ^ 2 -
            (((ε + ε⁻¹ * (sectionBeta3 W ^ 2 - W 1)) ^ 2 * Complex.I ^ 2 +
              (ε - ε⁻¹ * (sectionBeta3 W ^ 2 - W 1)) ^ 2) / (4 * Complex.I ^ 2)) := by
            field_simp [hI_ne]
            ring
      _ = sectionBeta3 W ^ 2 -
            (((-(ε + ε⁻¹ * (sectionBeta3 W ^ 2 - W 1)) ^ 2 +
              (ε - ε⁻¹ * (sectionBeta3 W ^ 2 - W 1)) ^ 2)) / (-4)) := by rw [hI2]; ring
      _ = sectionBeta3 W ^ 2 - (ε * ε⁻¹) * (sectionBeta3 W ^ 2 - W 1) := by ring
      _ = W 1 := by rw [mul_inv_cancel₀ hε]; ring
  have hd12_sq : complexMinkowskiSq (sectionDiff1 W + sectionDiff2Param ε W) = W 2 := by
    rw [complexMinkowskiSq_explicit]
    simp only [Pi.add_apply, sectionDiff1, sectionDiff2Param, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_add]
    have hd2_exp : sectionBeta3 W ^ 2 -
        ((ε + ε⁻¹ * sectionDelta3 W) / 2) ^ 2 -
        ((ε - ε⁻¹ * sectionDelta3 W) / (2 * Complex.I)) ^ 2 - 0 ^ 2 = W 1 := by
      have hex_d2 := complexMinkowskiSq_explicit (sectionDiff2Param ε W)
      simpa [sectionDiff2Param] using hex_d2.symm.trans hd2_sq
    have h_ab : 2 * sectionAlpha3 W * sectionBeta3 W = W 2 - W 0 - W 1 := by
      dsimp [sectionBeta3]
      exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hα_ne)
    calc (sectionAlpha3 W + sectionBeta3 W) ^ 2 -
          ((ε + ε⁻¹ * sectionDelta3 W) / 2) ^ 2 -
          ((ε - ε⁻¹ * sectionDelta3 W) / (2 * Complex.I)) ^ 2 - 0 ^ 2
        = sectionAlpha3 W ^ 2 + 2 * sectionAlpha3 W * sectionBeta3 W +
            (sectionBeta3 W ^ 2 - ((ε + ε⁻¹ * sectionDelta3 W) / 2) ^ 2 -
              ((ε - ε⁻¹ * sectionDelta3 W) / (2 * Complex.I)) ^ 2 - 0 ^ 2) := by ring
      _ = W 0 + (W 2 - W 0 - W 1) + W 1 := by rw [hα_sq, h_ab, hd2_exp]
      _ = W 2 := by ring
  ext k
  fin_cases k
  · change invariantMap3 (sectionMap3Param ε W) 0 = W 0
    rw [invariantMap3_apply_zero, h01, hd1_sq]
  · change invariantMap3 (sectionMap3Param ε W) 1 = W 1
    rw [invariantMap3_apply_one, h12, hd2_sq]
  · change invariantMap3 (sectionMap3Param ε W) 2 = W 2
    rw [invariantMap3_apply_two, h02, hd12_sq]

theorem invariantMap3_sectionMap3 {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    invariantMap3 (sectionMap3 W) = W :=
  invariantMap3_sectionMap3Param one_ne_zero (hW 0)

private lemma continuousOn_poincareAct_comp {α : Type*} [TopologicalSpace α] {n : ℕ}
    {S : Set α} {f₁ : α → SpecialSpecialComplexLorentzGroup} (hf₁ : ContinuousOn f₁ S)
    {f₂ : α → Fin 4 → ℂ} (hf₂ : ContinuousOn f₂ S)
    {f₃ : α → Fin n → Fin 4 → ℂ} (hf₃ : ContinuousOn f₃ S) :
    ContinuousOn (fun a i => f₁ a • f₃ a i + f₂ a) S := by
  have h_mat : ContinuousOn (fun a => (f₁ a).val.val) S :=
    (Units.continuous_val.comp continuous_subtype_val).comp_continuousOn hf₁
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun μ => ?_
  have h_eq : (fun a => (f₁ a • f₃ a i + f₂ a) μ) =
      fun a =>
        ((f₁ a).val.val μ 0 * f₃ a i 0 + (f₁ a).val.val μ 1 * f₃ a i 1 +
          (f₁ a).val.val μ 2 * f₃ a i 2 + (f₁ a).val.val μ 3 * f₃ a i 3) + f₂ a μ := by
    ext a
    change ((f₁ a).val.val.mulVec (f₃ a i)) μ + f₂ a μ = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc]
  rw [h_eq]
  have h_term : ∀ ν : Fin 4, ContinuousOn (fun a => (f₁ a).val.val μ ν * f₃ a i ν) S :=
    fun ν =>
      (((continuous_apply ν).comp (continuous_apply μ)).comp_continuousOn h_mat).mul
        (((continuous_apply ν).comp (continuous_apply i)).comp_continuousOn hf₃)
  exact (((((h_term 0).add (h_term 1)).add (h_term 2)).add (h_term 3))).add
    ((continuous_apply μ).comp_continuousOn hf₂)

private lemma inv_mul_smul_eq_of_diffs {z w : Fin 3 → Fin 4 → ℂ}
    {Λu Λd : SpecialSpecialComplexLorentzGroup} {d₁ d₂ : Fin 4 → ℂ}
    (hw2 : w 2 = 0)
    (hu01 : Λu • (z 0 - z 1) = d₁) (hu12 : Λu • (z 1 - z 2) = d₂)
    (hd01 : Λd • (w 0 - w 1) = d₁) (hd12 : Λd • (w 1 - w 2) = d₂) :
    z = fun i => (Λu⁻¹ * Λd) • w i + z 2 := by
  have h_eq_shifted : Λu • (fun i => z i - z 2) = Λd • w := by
    ext i μ
    fin_cases i
    · have hz0 : z 0 - z 2 = (z 0 - z 1) + (z 1 - z 2) := by ext k; simp
      have hw0 : w 0 = (w 0 - w 1) + (w 1 - w 2) := by
        ext k
        simp [hw2]
      have hL : Λu • (z 0 - z 2) = d₁ + d₂ := by
        rw [hz0]
        change Λu.val.val *ᵥ ((z 0 - z 1) + (z 1 - z 2)) = _
        rw [Matrix.mulVec_add]
        change Λu • (z 0 - z 1) + Λu • (z 1 - z 2) = _
        rw [hu01, hu12]
      have hR : Λd • w 0 = d₁ + d₂ := by
        conv_lhs => rw [hw0]
        change Λd.val.val *ᵥ ((w 0 - w 1) + (w 1 - w 2)) = _
        rw [Matrix.mulVec_add]
        change Λd • (w 0 - w 1) + Λd • (w 1 - w 2) = _
        rw [hd01, hd12]
      change (Λu • (z 0 - z 2)) μ = (Λd • w 0) μ
      rw [hL, hR]
    · have hw1 : w 1 = w 1 - w 2 := by ext k; simp [hw2]
      change (Λu • (z 1 - z 2)) μ = (Λd • w 1) μ
      rw [hu12]
      conv_rhs => rw [hw1]
      rw [hd12]
    · have h0L : Λu • (z 2 - z 2) = 0 := by
        rw [sub_self]
        change Λu.val.val *ᵥ (0 : Fin 4 → ℂ) = 0
        exact Matrix.mulVec_zero _
      have h0R : Λd • w 2 = 0 := by
        rw [hw2]
        change Λd.val.val *ᵥ (0 : Fin 4 → ℂ) = 0
        exact Matrix.mulVec_zero _
      change (Λu • (z 2 - z 2)) μ = (Λd • w 2) μ
      rw [h0L, h0R]
  have h_inv_act : (fun i => z i - z 2) = (Λu⁻¹ * Λd) • w := by
    funext i
    have hi := congrArg (Λu⁻¹ • ·) (congrFun h_eq_shifted i)
    have hL : Λu⁻¹ • (Λu • (z i - z 2)) = z i - z 2 := inv_smul_smul Λu (z i - z 2)
    have hR : Λu⁻¹ • (Λd • w i) = (Λu⁻¹ * Λd) • w i := (mul_smul Λu⁻¹ Λd (w i)).symm
    change Λu⁻¹ • (Λu • (z i - z 2)) = Λu⁻¹ • (Λd • w i) at hi
    rw [hL, hR] at hi
    exact hi
  ext i μ
  have h_pt := congrFun (congrFun h_inv_act i) μ
  change z i μ - z 2 μ = ((Λu⁻¹ * Λd) • w i) μ at h_pt
  change z i μ = ((Λu⁻¹ * Λd) • w i) μ + z 2 μ
  linear_combination h_pt

private lemma invariantMap3_poincare (Λ : SpecialSpecialComplexLorentzGroup)
    (c : Fin 4 → ℂ) (z : Fin 3 → Fin 4 → ℂ) :
    invariantMap3 (fun i => Λ • z i + c) = invariantMap3 z := by
  have h_smul : (fun i => Λ • z i) = Λ • z := rfl
  rw [invariantMap3_add_const, h_smul, invariantMap3_lorentz_invariant]

lemma exists_poincare_eq_sectionMap2 {z : Fin 2 → Fin 4 → ℂ}
    (hz : invariantMap2 z ∈ invariantCutDomain2) :
    ∃ (Λ : SpecialSpecialComplexLorentzGroup) (c : Fin 4 → ℂ),
      z = fun i => Λ • sectionMap2 (invariantMap2 z) i + c := by
  let W := invariantMap2 z
  let α : ℂ := cutSqrt (W 0)
  have hα_ne : α ≠ 0 := cutSqrt_ne_zero hz
  have hα_sq : α ^ 2 = complexMinkowskiSq (z 0 - z 1) := cutSqrt_sq hz
  let v : Fin 4 → ℂ := α⁻¹ • (z 0 - z 1)
  have hv_sq : complexMinkowskiSq v = 1 := by
    dsimp [v]
    rw [complexMinkowskiSq_smul, ← hα_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hα_ne)]
  have hv_eq : v 0 ^ 2 - (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) = 1 := by
    have hex := complexMinkowskiSq_explicit v
    rw [hv_sq] at hex
    linear_combination -hex
  obtain ⟨G, hG, hGv⟩ := reduce_to_e0 v hv_eq
  let Λ₁ : SpecialSpecialComplexLorentzGroup := givensToSpecialComplexLorentz hG
  have hΛ₁_diff : Λ₁ • (z 0 - z 1) = ![α, 0, 0, 0] := by
    change G *ᵥ (z 0 - z 1) = ![α, 0, 0, 0]
    have h_scale : G *ᵥ (z 0 - z 1) = α • (G *ᵥ v) := by
      dsimp [v]
      rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
    rw [h_scale, hGv]
    ext k
    fin_cases k <;> simp
  refine ⟨Λ₁⁻¹, z 1, ?_⟩
  ext i μ
  have h_id : (fun j : Fin 2 => Λ₁ • (z j - z 1)) = sectionMap2 W := by
    ext j k
    fin_cases j
    · change (Λ₁ • (z 0 - z 1)) k = (![α, 0, 0, 0] : Fin 4 → ℂ) k
      rw [hΛ₁_diff]
    · have h0 : Λ₁ • (z 1 - z 1) = 0 := by
        rw [sub_self]
        change G *ᵥ (0 : Fin 4 → ℂ) = 0
        exact Matrix.mulVec_zero G
      change (Λ₁ • (z 1 - z 1)) k = 0
      rw [h0]
      rfl
  have h_pt : (Λ₁⁻¹ • sectionMap2 W i) = z i - z 1 := by
    rw [← h_id]
    exact inv_smul_smul Λ₁ (z i - z 1)
  change z i μ = (Λ₁⁻¹ • sectionMap2 W i) μ + z 1 μ
  rw [h_pt]
  simp

theorem isConnected_preimage_invariantMap2 {Ω : Set (Fin 1 → ℂ)}
    (hΩ_sub : Ω ⊆ invariantCutDomain2) (hΩ_conn : IsConnected Ω) :
    IsConnected (invariantMap2 ⁻¹' Ω) := by
  let P_set : Set (SpecialSpecialComplexLorentzGroup × (Fin 4 → ℂ) × (Fin 1 → ℂ)) :=
    Set.univ ×ˢ (Set.univ ×ˢ Ω)
  let act : SpecialSpecialComplexLorentzGroup × (Fin 4 → ℂ) × (Fin 1 → ℂ) →
      Fin 2 → Fin 4 → ℂ :=
    fun p i => p.1 • sectionMap2 p.2.2 i + p.2.1
  have hP_conn : IsConnected P_set :=
    isConnected_univ.prod (isConnected_univ.prod hΩ_conn)
  have h_cont : ContinuousOn act P_set := by
    have h_sec : ContinuousOn
        (fun p : SpecialSpecialComplexLorentzGroup × (Fin 4 → ℂ) × (Fin 1 → ℂ) =>
          sectionMap2 p.2.2) P_set :=
      differentiableOn_sectionMap2.continuousOn.comp
        (continuous_snd.comp continuous_snd).continuousOn fun _ hp => hΩ_sub hp.2.2
    exact continuousOn_poincareAct_comp continuous_fst.continuousOn
      (continuous_fst.comp continuous_snd).continuousOn h_sec
  have h_img : invariantMap2 ⁻¹' Ω = act '' P_set := by
    ext z
    constructor
    · intro hz
      have h_inv : invariantMap2 z ∈ invariantCutDomain2 := hΩ_sub hz
      obtain ⟨Λ, c, hzc⟩ := exists_poincare_eq_sectionMap2 h_inv
      refine ⟨(Λ, c, invariantMap2 z), ⟨trivial, trivial, hz⟩, ?_⟩
      exact hzc.symm
    · rintro ⟨⟨Λ, c, W⟩, ⟨_, _, hW⟩, rfl⟩
      rw [Set.mem_preimage]
      have h_eq1 : invariantMap2 (fun i => Λ • sectionMap2 W i + c) =
          invariantMap2 (fun i => Λ • sectionMap2 W i) := by
        ext k
        change complexMinkowskiSq ((Λ • sectionMap2 W 0 + c) - (Λ • sectionMap2 W 1 + c)) =
          complexMinkowskiSq (Λ • sectionMap2 W 0 - Λ • sectionMap2 W 1)
        have hsub : (Λ • sectionMap2 W 0 + c) - (Λ • sectionMap2 W 1 + c) =
            Λ • sectionMap2 W 0 - Λ • sectionMap2 W 1 := by
          ext μ; simp only [Pi.sub_apply, Pi.add_apply]; ring
        rw [hsub]
      have h_eq2 : invariantMap2 (fun i => Λ • sectionMap2 W i) =
          invariantMap2 (sectionMap2 W) := by
        ext k
        change complexMinkowskiSq (Λ • sectionMap2 W 0 - Λ • sectionMap2 W 1) =
          complexMinkowskiSq (sectionMap2 W 0 - sectionMap2 W 1)
        rw [complexLorentz_smul_sub, complexMinkowskiSq_lorentz_invariant]
      rw [h_eq1, h_eq2, invariantMap2_sectionMap2 (hΩ_sub hW)]
      exact hW
  rw [h_img]
  exact hP_conn.image act h_cont

private lemma poincare_orbit_or_seq_sectionMap3 {z : Fin 3 → Fin 4 → ℂ}
    (hz : (invariantMap3 z) 0 ∉ nonnegRealRay) :
    (∃ (Λ : SpecialSpecialComplexLorentzGroup) (c : Fin 4 → ℂ),
      z = fun i => Λ • sectionMap3 (invariantMap3 z) i + c) ∨
    (∃ γ : ℝ → Fin 3 → Fin 4 → ℂ, Continuous γ ∧ γ 0 = z ∧
      (∀ t : ℝ, invariantMap3 (γ t) = invariantMap3 z) ∧
      ∀ t : ℝ, 0 < t → ∃ (Λ : SpecialSpecialComplexLorentzGroup) (c : Fin 4 → ℂ),
        γ t = fun i => Λ • sectionMap3 (invariantMap3 z) i + c) := by
  let W := invariantMap3 z
  let α : ℂ := sectionAlpha3 W
  let β : ℂ := sectionBeta3 W
  let Δ : ℂ := sectionDelta3 W
  have hα_ne : α ≠ 0 := cutSqrt_ne_zero hz
  have hα_sq : α ^ 2 = W 0 := cutSqrt_sq hz
  let v₁ : Fin 4 → ℂ := α⁻¹ • (z 0 - z 1)
  have hv₁_sq : complexMinkowskiSq v₁ = 1 := by
    dsimp [v₁]
    rw [complexMinkowskiSq_smul]
    have h0_eq : complexMinkowskiSq (z 0 - z 1) = W 0 := (invariantMap3_apply_zero z).symm
    rw [h0_eq, ← hα_sq, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hα_ne)
  have hv₁_eq : v₁ 0 ^ 2 - (v₁ 1 ^ 2 + v₁ 2 ^ 2 + v₁ 3 ^ 2) = 1 := by
    have hex := complexMinkowskiSq_explicit v₁
    rw [hv₁_sq] at hex
    linear_combination -hex
  obtain ⟨G₁, hG₁, hG₁v⟩ := reduce_to_e0 v₁ hv₁_eq
  let Λ₁ : SpecialSpecialComplexLorentzGroup := givensToSpecialComplexLorentz hG₁
  have hG₁_01 : G₁ *ᵥ (z 0 - z 1) = sectionDiff1 W := by
    have h_scale : G₁ *ᵥ (z 0 - z 1) = α • (G₁ *ᵥ v₁) := by
      dsimp [v₁]
      rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
    rw [h_scale, hG₁v]
    ext k
    fin_cases k <;> simp [sectionDiff1, α]
  let u : Fin 4 → ℂ := G₁ *ᵥ (z 1 - z 2)
  have hu_sq : complexMinkowskiSq u = W 1 := by
    change complexMinkowskiSq (Λ₁ • (z 1 - z 2)) = invariantMap3 z 1
    rw [complexMinkowskiSq_lorentz_invariant, invariantMap3_apply_one]
  have h_sum_sq : complexMinkowskiSq (sectionDiff1 W + u) = W 2 := by
    have h_vec : sectionDiff1 W + u = Λ₁ • (z 0 - z 2) := by
      rw [← hG₁_01]
      change G₁ *ᵥ (z 0 - z 1) + G₁ *ᵥ (z 1 - z 2) = G₁ *ᵥ (z 0 - z 2)
      rw [← Matrix.mulVec_add]
      congr 1
      ext k
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [h_vec, complexMinkowskiSq_lorentz_invariant]
    exact (invariantMap3_apply_two z).symm
  have hu_exp : u 0 ^ 2 - (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) = W 1 := by
    have hex := complexMinkowskiSq_explicit u
    rw [hu_sq] at hex
    linear_combination -hex
  have hsum_exp : (α + u 0) ^ 2 - (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) = W 2 := by
    have hex := complexMinkowskiSq_explicit (sectionDiff1 W + u)
    rw [h_sum_sq] at hex
    simp only [Pi.add_apply, sectionDiff1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_add] at hex
    linear_combination -hex
  have hu0_eq : 2 * α * (u 0 - β) = 0 := by
    have h_ab : 2 * α * β = W 2 - W 0 - W 1 := by
      dsimp [β, sectionBeta3, α]
      exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hα_ne)
    linear_combination hsum_exp - hu_exp - hα_sq - h_ab
  have hu0 : u 0 = β := by
    rcases mul_eq_zero.mp hu0_eq with h2a | hsub
    · exact False.elim (mul_ne_zero (by norm_num) hα_ne h2a)
    · exact sub_eq_zero.mp hsub
  have hu_sp_sq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = Δ := by
    dsimp [Δ, sectionDelta3, β] at *
    rw [hu0] at hu_exp
    linear_combination -hu_exp
  let d₂ : Fin 4 → ℂ := sectionDiff2Param 1 W
  have hd₂_0 : d₂ 0 = β := rfl
  have hd₂_sp : d₂ 1 ^ 2 + d₂ 2 ^ 2 + d₂ 3 ^ 2 = Δ := by
    dsimp [d₂, sectionDiff2Param, Δ]
    rw [inv_one, one_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc ((1 + sectionDelta3 W) / 2) ^ 2 + ((1 - sectionDelta3 W) / (2 * Complex.I)) ^ 2 + 0 ^ 2
        = ((1 + sectionDelta3 W) ^ 2 * Complex.I ^ 2 + (1 - sectionDelta3 W) ^ 2) /
            (4 * Complex.I ^ 2) := by
          field_simp [Complex.I_ne_zero]
          ring
      _ = (-(1 + sectionDelta3 W) ^ 2 + (1 - sectionDelta3 W) ^ 2) / (-4) := by rw [hI2]; ring
      _ = sectionDelta3 W := by ring
  by_cases hΔ : Δ ≠ 0
  · obtain ⟨r_sp, hr_sq, hr_ne⟩ := complex_exists_sq_of_ne_zero hΔ
    let u_sp : Fin 4 → ℂ := r_sp⁻¹ • ![0, u 1, u 2, u 3]
    let d_sp : Fin 4 → ℂ := r_sp⁻¹ • ![0, d₂ 1, d₂ 2, d₂ 3]
    have hu_sp_norm : u_sp 1 ^ 2 + u_sp 2 ^ 2 + u_sp 3 ^ 2 = 1 := by
      dsimp [u_sp]
      calc (r_sp⁻¹ * u 1) ^ 2 + (r_sp⁻¹ * u 2) ^ 2 + (r_sp⁻¹ * u 3) ^ 2
          = (r_sp ^ 2)⁻¹ * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by ring
        _ = Δ⁻¹ * Δ := by rw [hr_sq, hu_sp_sq]
        _ = 1 := inv_mul_cancel₀ hΔ
    have hd_sp_norm : d_sp 1 ^ 2 + d_sp 2 ^ 2 + d_sp 3 ^ 2 = 1 := by
      dsimp [d_sp]
      calc (r_sp⁻¹ * d₂ 1) ^ 2 + (r_sp⁻¹ * d₂ 2) ^ 2 + (r_sp⁻¹ * d₂ 3) ^ 2
          = (r_sp ^ 2)⁻¹ * (d₂ 1 ^ 2 + d₂ 2 ^ 2 + d₂ 3 ^ 2) := by ring
        _ = Δ⁻¹ * Δ := by rw [hr_sq, hd₂_sp]
        _ = 1 := inv_mul_cancel₀ hΔ
    obtain ⟨Gu, hGu, hGu_e0, hGu0, hGu1, hGu2, hGu3⟩ :=
      reduce_spatial_3d_to_e1 u_sp (by simp [u_sp]) hu_sp_norm
    obtain ⟨Gd, hGd, hGd_e0, hGd0, hGd1, hGd2, hGd3⟩ :=
      reduce_spatial_3d_to_e1 d_sp (by simp [d_sp]) hd_sp_norm
    have hGu_u : Gu *ᵥ u = ![β, r_sp, 0, 0] := by
      have h_decomp : u = β • ![1, 0, 0, 0] + r_sp • u_sp := by
        ext k
        fin_cases k
        · simp [u_sp, hu0]
        · simp [u_sp, mul_inv_cancel_left₀ hr_ne]
        · simp [u_sp, mul_inv_cancel_left₀ hr_ne]
        · simp [u_sp, mul_inv_cancel_left₀ hr_ne]
      rw [h_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hGu_e0]
      ext k
      fin_cases k
      · simp [hGu0]
      · simp [hGu1]
      · simp [hGu2]
      · simp [hGu3]
    have hGd_d : Gd *ᵥ d₂ = ![β, r_sp, 0, 0] := by
      have h_decomp : d₂ = β • ![1, 0, 0, 0] + r_sp • d_sp := by
        ext k
        fin_cases k
        · simp [d_sp, hd₂_0]
        · simp [d_sp, mul_inv_cancel_left₀ hr_ne]
        · simp [d_sp, mul_inv_cancel_left₀ hr_ne]
        · simp [d_sp, mul_inv_cancel_left₀ hr_ne]
      rw [h_decomp, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hGd_e0]
      ext k
      fin_cases k
      · simp [hGd0]
      · simp [hGd1]
      · simp [hGd2]
      · simp [hGd3]
    have hGu_diff : Gu *ᵥ sectionDiff1 W = sectionDiff1 W := by
      have h_mul : sectionDiff1 W = α • ![1, 0, 0, 0] := by
        ext k; fin_cases k <;> simp [sectionDiff1, α]
      rw [h_mul, Matrix.mulVec_smul, hGu_e0]
    have hGd_diff : Gd *ᵥ sectionDiff1 W = sectionDiff1 W := by
      have h_mul : sectionDiff1 W = α • ![1, 0, 0, 0] := by
        ext k; fin_cases k <;> simp [sectionDiff1, α]
      rw [h_mul, Matrix.mulVec_smul, hGd_e0]
    let Λu := givensToSpecialComplexLorentz (IsGivens.mul hGu hG₁)
    let Λd := givensToSpecialComplexLorentz hGd
    have h01_u : Λu • (z 0 - z 1) = sectionDiff1 W := by
      change (Gu * G₁) *ᵥ (z 0 - z 1) = sectionDiff1 W
      rw [← Matrix.mulVec_mulVec, hG₁_01, hGu_diff]
    have h12_u : Λu • (z 1 - z 2) = ![β, r_sp, 0, 0] := by
      change (Gu * G₁) *ᵥ (z 1 - z 2) = ![β, r_sp, 0, 0]
      rw [← Matrix.mulVec_mulVec]
      exact hGu_u
    have h01_d : Λd • (sectionMap3 W 0 - sectionMap3 W 1) = sectionDiff1 W := by
      have hsub : sectionMap3 W 0 - sectionMap3 W 1 = sectionDiff1 W := by
        ext μ; simp [sectionMap3, sectionMap3Param]
      rw [hsub]
      exact hGd_diff
    have h12_d : Λd • (sectionMap3 W 1 - sectionMap3 W 2) = ![β, r_sp, 0, 0] := by
      have hsub : sectionMap3 W 1 - sectionMap3 W 2 = d₂ := by
        ext μ; simp [sectionMap3, sectionMap3Param, d₂]
      rw [hsub]
      exact hGd_d
    exact Or.inl ⟨Λu⁻¹ * Λd, z 2,
      inv_mul_smul_eq_of_diffs rfl h01_u h12_u h01_d h12_d⟩
  · push Not at hΔ
    have hu_null : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := hu_sp_sq.trans hΔ
    have hd₂_null : d₂ 1 ^ 2 + d₂ 2 ^ 2 + d₂ 3 ^ 2 = 0 := hd₂_sp.trans hΔ
    have hd₂_ne : ¬ (d₂ 1 = 0 ∧ d₂ 2 = 0 ∧ d₂ 3 = 0) := by
      intro ⟨h1, _⟩
      have h_d3 : sectionDelta3 W = 0 := hΔ
      dsimp [d₂, sectionDiff2Param] at h1
      rw [h_d3, inv_one, mul_zero, add_zero] at h1
      norm_num at h1
    obtain ⟨Gd, hGd, hGd_e0, hGd_d⟩ :=
      exists_givens_null_spatial_target hd₂_null hd₂_ne (one_ne_zero : (1 : ℂ) ≠ 0)
    have hGd_diff : Gd *ᵥ sectionDiff1 W = sectionDiff1 W := by
      have h_mul : sectionDiff1 W = α • ![1, 0, 0, 0] := by
        ext k; fin_cases k <;> simp [sectionDiff1, α]
      rw [h_mul, Matrix.mulVec_smul, hGd_e0]
    let Λd := givensToSpecialComplexLorentz hGd
    by_cases hu_zero : u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0
    · refine Or.inr ?_
      let u_t : ℝ → Fin 4 → ℂ := fun t => ![β, (t : ℂ), Complex.I * (t : ℂ), 0]
      let γ : ℝ → Fin 3 → Fin 4 → ℂ :=
        fun t i => Λ₁⁻¹ • (![sectionDiff1 W + u_t t, u_t t, 0] i) + z 2
      have hγ_cont : Continuous γ := by
        have hut : Continuous u_t := by
          refine continuous_pi fun μ => ?_
          fin_cases μ
          · exact continuous_const
          · exact Complex.continuous_ofReal
          · exact continuous_const.mul Complex.continuous_ofReal
          · exact continuous_const
        have hcfg :
            Continuous (fun t : ℝ => ![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)]) := by
          refine continuous_pi fun i => ?_
          fin_cases i
          · exact continuous_const.add hut
          · exact hut
          · exact continuous_const
        exact continuousOn_univ.mp (continuousOn_poincareAct_comp continuous_const.continuousOn
          continuous_const.continuousOn hcfg.continuousOn)
      have hγ0 : γ 0 = z := by
        have hu_t0 : u_t 0 = u := by
          ext μ
          fin_cases μ
          · simp [u_t, hu0]
          · simp [u_t, hu_zero.1]
          · simp [u_t, hu_zero.2.1]
          · simp [u_t, hu_zero.2.2]
        have h_id_vec : ![sectionDiff1 W + u_t 0, u_t 0, (0 : Fin 4 → ℂ)] =
            fun i => Λ₁ • (z i - z 2) := by
          ext i μ
          fin_cases i
          · rw [← hG₁_01, hu_t0]
            change ((G₁ *ᵥ (z 0 - z 1) + G₁ *ᵥ (z 1 - z 2)) μ) = (G₁ *ᵥ (z 0 - z 2)) μ
            rw [← Matrix.mulVec_add]
            exact congrFun (congrArg (G₁ *ᵥ ·) (by ext k; simp)) μ
          · rw [hu_t0]
            rfl
          · have h0 : Λ₁ • (z 2 - z 2) = 0 := by
              rw [sub_self]; change G₁ *ᵥ 0 = 0; exact Matrix.mulVec_zero _
            change 0 = (Λ₁ • (z 2 - z 2)) μ
            rw [h0]; rfl
        ext i μ
        dsimp [γ]
        rw [h_id_vec]
        have hL : Λ₁⁻¹ • (Λ₁ • (z i - z 2)) = z i - z 2 := inv_smul_smul Λ₁ (z i - z 2)
        have hLμ : (Λ₁⁻¹ • (Λ₁ • (z i - z 2))) μ = z i μ - z 2 μ := congrFun hL μ
        change (Λ₁⁻¹ • (Λ₁ • (z i - z 2))) μ + z 2 μ = z i μ
        rw [hLμ]
        ring
      have hγ_inv : ∀ t : ℝ, invariantMap3 (γ t) = W := by
        intro t
        dsimp [γ]
        rw [invariantMap3_poincare]
        have hut_sq : complexMinkowskiSq (u_t t) = W 1 := by
          rw [complexMinkowskiSq_explicit]
          simp only [u_t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          calc β ^ 2 - (t : ℂ) ^ 2 - (Complex.I * (t : ℂ)) ^ 2 - 0 ^ 2
              = β ^ 2 - (1 + Complex.I ^ 2) * (t : ℂ) ^ 2 := by ring
            _ = β ^ 2 := by rw [hI2]; ring
            _ = W 1 := by
                have h_eq : β ^ 2 - W 1 = 0 := hΔ
                linear_combination h_eq
        have h02_sq : complexMinkowskiSq (sectionDiff1 W + u_t t) = W 2 := by
          rw [complexMinkowskiSq_explicit]
          simp only [Pi.add_apply, sectionDiff1, u_t, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, zero_add]
          have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
          have h_ab : 2 * α * β = W 2 - W 0 - W 1 := by
            dsimp [β, sectionBeta3, α]
            exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hα_ne)
          have hβ_sq : β ^ 2 = W 1 := by
            have h_eq : β ^ 2 - W 1 = 0 := hΔ
            linear_combination h_eq
          calc (α + β) ^ 2 - (t : ℂ) ^ 2 - (Complex.I * (t : ℂ)) ^ 2 - 0 ^ 2
              = α ^ 2 + 2 * α * β + β ^ 2 - (1 + Complex.I ^ 2) * (t : ℂ) ^ 2 := by ring
            _ = W 0 + (W 2 - W 0 - W 1) + W 1 := by rw [hI2, hα_sq, h_ab, hβ_sq]; ring
            _ = W 2 := by ring
        ext k
        fin_cases k
        · change invariantMap3 ![sectionDiff1 W + u_t t, u_t t, 0] 0 = W 0
          rw [invariantMap3_apply_zero]
          have hsub : (![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] :
              Fin 3 → Fin 4 → ℂ) 0 -
              ![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] 1 = sectionDiff1 W := by
            ext μ; simp
          rw [hsub, complexMinkowskiSq_explicit]
          simp only [sectionDiff1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hα_sq]; ring
        · change invariantMap3 ![sectionDiff1 W + u_t t, u_t t, 0] 1 = W 1
          rw [invariantMap3_apply_one]
          have hsub : (![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] :
              Fin 3 → Fin 4 → ℂ) 1 -
              ![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] 2 = u_t t := by
            ext μ; simp
          rw [hsub, hut_sq]
        · change invariantMap3 ![sectionDiff1 W + u_t t, u_t t, 0] 2 = W 2
          rw [invariantMap3_apply_two]
          have hsub : (![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] :
              Fin 3 → Fin 4 → ℂ) 0 -
              ![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] 2 = sectionDiff1 W + u_t t := by
            ext μ; simp
          rw [hsub, h02_sq]
      refine ⟨γ, hγ_cont, hγ0, hγ_inv, fun t ht => ?_⟩
      have hut_null : (u_t t) 1 ^ 2 + (u_t t) 2 ^ 2 + (u_t t) 3 ^ 2 = 0 := by
        simp only [u_t, Matrix.cons_val_one, Matrix.cons_val]
        calc (t : ℂ) ^ 2 + (Complex.I * (t : ℂ)) ^ 2 + 0 ^ 2
            = (1 + Complex.I ^ 2) * (t : ℂ) ^ 2 := by ring
          _ = 0 := by rw [Complex.I_sq]; ring
      have hut_ne : ¬ ((u_t t) 1 = 0 ∧ (u_t t) 2 = 0 ∧ (u_t t) 3 = 0) := by
        intro ⟨h1, _⟩
        exact ht.ne' (Complex.ofReal_eq_zero.mp h1)
      obtain ⟨Gt, hGt, hGt_e0, hGt_u⟩ :=
        exists_givens_null_spatial_target hut_null hut_ne (one_ne_zero : (1 : ℂ) ≠ 0)
      have hGt_diff : Gt *ᵥ sectionDiff1 W = sectionDiff1 W := by
        have h_mul : sectionDiff1 W = α • ![1, 0, 0, 0] := by
          ext k; fin_cases k <;> simp [sectionDiff1, α]
        rw [h_mul, Matrix.mulVec_smul, hGt_e0]
      let Λt := givensToSpecialComplexLorentz hGt
      refine ⟨Λ₁⁻¹ * (Λt⁻¹ * Λd), z 2, ?_⟩
      have h_eq_t : Λt • ![sectionDiff1 W + u_t t, u_t t, 0] = Λd • sectionMap3 W := by
        have hu_d0 : (u_t t) 0 = d₂ 0 := by
          simp only [u_t, d₂, sectionDiff2Param, Matrix.cons_val_zero]
          rfl
        ext i μ
        fin_cases i
        · change (Gt *ᵥ (sectionDiff1 W + u_t t)) μ = (Gd *ᵥ (sectionDiff1 W + d₂)) μ
          rw [Matrix.mulVec_add, Matrix.mulVec_add, hGt_diff, hGd_diff, hGt_u, hGd_d, hu_d0]
        · change (Gt *ᵥ u_t t) μ = (Gd *ᵥ d₂) μ
          rw [hGt_u, hGd_d, hu_d0]
        · change (Gt *ᵥ (0 : Fin 4 → ℂ)) μ = (Gd *ᵥ (0 : Fin 4 → ℂ)) μ
          rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
      have h_inv_t : ![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] =
          (Λt⁻¹ * Λd) • sectionMap3 W := by
        funext i
        have hi := congrArg (Λt⁻¹ • ·) (congrFun h_eq_t i)
        have hL : Λt⁻¹ • (Λt • (![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] :
            Fin 3 → Fin 4 → ℂ) i) =
            (![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] : Fin 3 → Fin 4 → ℂ) i :=
          inv_smul_smul Λt _
        have hR : Λt⁻¹ • (Λd • sectionMap3 W i) = (Λt⁻¹ * Λd) • sectionMap3 W i :=
          (mul_smul Λt⁻¹ Λd (sectionMap3 W i)).symm
        change Λt⁻¹ • (Λt • (![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] :
            Fin 3 → Fin 4 → ℂ) i) = Λt⁻¹ • (Λd • sectionMap3 W i) at hi
        rw [hL, hR] at hi
        exact hi
      ext i μ
      dsimp [γ]
      have hi := congrFun h_inv_t i
      have hM : Λ₁⁻¹ • ((Λt⁻¹ * Λd) • sectionMap3 W i) =
          (Λ₁⁻¹ * (Λt⁻¹ * Λd)) • sectionMap3 W i :=
        (mul_smul Λ₁⁻¹ (Λt⁻¹ * Λd) (sectionMap3 W i)).symm
      change (Λ₁⁻¹ • (![sectionDiff1 W + u_t t, u_t t, (0 : Fin 4 → ℂ)] :
          Fin 3 → Fin 4 → ℂ) i) μ + z 2 μ =
        ((Λ₁⁻¹ * (Λt⁻¹ * Λd)) • sectionMap3 W i) μ + z 2 μ
      rw [congrFun (congrArg (Λ₁⁻¹ • ·) hi) μ]
      exact congrArg (· + z 2 μ) (congrFun hM μ)
    · obtain ⟨Gu, hGu, hGu_e0, hGu_u⟩ :=
        exists_givens_null_spatial_target hu_null hu_zero (one_ne_zero : (1 : ℂ) ≠ 0)
      have hGu_diff : Gu *ᵥ sectionDiff1 W = sectionDiff1 W := by
        have h_mul : sectionDiff1 W = α • ![1, 0, 0, 0] := by
          ext k; fin_cases k <;> simp [sectionDiff1, α]
        rw [h_mul, Matrix.mulVec_smul, hGu_e0]
      let Λu := givensToSpecialComplexLorentz (IsGivens.mul hGu hG₁)
      have h01_u : Λu • (z 0 - z 1) = sectionDiff1 W := by
        change (Gu * G₁) *ᵥ (z 0 - z 1) = sectionDiff1 W
        rw [← Matrix.mulVec_mulVec, hG₁_01, hGu_diff]
      have h12_u : Λu • (z 1 - z 2) = ![β, 1, 0, Complex.I * 1] := by
        change (Gu * G₁) *ᵥ (z 1 - z 2) = ![β, 1, 0, Complex.I * 1]
        rw [← Matrix.mulVec_mulVec, hGu_u, hu0]
      have h01_d : Λd • (sectionMap3 W 0 - sectionMap3 W 1) = sectionDiff1 W := by
        have hsub : sectionMap3 W 0 - sectionMap3 W 1 = sectionDiff1 W := by
          ext μ; simp [sectionMap3, sectionMap3Param]
        rw [hsub]
        exact hGd_diff
      have h12_d : Λd • (sectionMap3 W 1 - sectionMap3 W 2) = ![β, 1, 0, Complex.I * 1] := by
        have hsub : sectionMap3 W 1 - sectionMap3 W 2 = d₂ := by
          ext μ; simp [sectionMap3, sectionMap3Param, d₂]
        rw [hsub]
        change Gd *ᵥ d₂ = ![β, 1, 0, Complex.I * 1]
        rw [hGd_d, hd₂_0]
      exact Or.inl ⟨Λu⁻¹ * Λd, z 2,
        inv_mul_smul_eq_of_diffs rfl h01_u h12_u h01_d h12_d⟩

theorem isConnected_preimage_invariantMap3 {Ω : Set (Fin 3 → ℂ)}
    (hΩ_sub : Ω ⊆ invariantCutDomain3) (hΩ_conn : IsConnected Ω) :
    IsConnected (invariantMap3 ⁻¹' Ω) := by
  let P_set : Set (SpecialSpecialComplexLorentzGroup × (Fin 4 → ℂ) × (Fin 3 → ℂ)) :=
    Set.univ ×ˢ (Set.univ ×ˢ Ω)
  let act : SpecialSpecialComplexLorentzGroup × (Fin 4 → ℂ) × (Fin 3 → ℂ) →
      Fin 3 → Fin 4 → ℂ :=
    fun p i => p.1 • sectionMap3 p.2.2 i + p.2.1
  let O : Set (Fin 3 → Fin 4 → ℂ) := act '' P_set
  have hP_conn : IsConnected P_set :=
    isConnected_univ.prod (isConnected_univ.prod hΩ_conn)
  have h_cont : ContinuousOn act P_set := by
    have h_sec : ContinuousOn
        (fun p : SpecialSpecialComplexLorentzGroup × (Fin 4 → ℂ) × (Fin 3 → ℂ) =>
          sectionMap3 p.2.2) P_set :=
      differentiableOn_sectionMap3.continuousOn.comp
        (continuous_snd.comp continuous_snd).continuousOn fun _ hp => hΩ_sub hp.2.2
    exact continuousOn_poincareAct_comp continuous_fst.continuousOn
      (continuous_fst.comp continuous_snd).continuousOn h_sec
  have hO_conn : IsConnected O := hP_conn.image act h_cont
  have hO_sub : O ⊆ invariantMap3 ⁻¹' Ω := by
    rintro _ ⟨⟨Λ, c, W⟩, ⟨_, _, hW⟩, rfl⟩
    rw [Set.mem_preimage, invariantMap3_poincare, invariantMap3_sectionMap3 (hΩ_sub hW)]
    exact hW
  have h_sub_cl : invariantMap3 ⁻¹' Ω ⊆ closure O := by
    intro z hz
    rcases poincare_orbit_or_seq_sectionMap3 (hΩ_sub hz 0) with
        ⟨Λ, c, hzc⟩ | ⟨γ, hγ_cont, hγ0, _, hγ_orb⟩
    · refine subset_closure ⟨(Λ, c, invariantMap3 z), ⟨trivial, trivial, hz⟩, ?_⟩
      exact hzc.symm
    · have h_tend : Tendsto (fun n : ℕ => γ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 z) := by
        have h_inv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n => by rw [one_div])
        have h_lim : Tendsto (fun n : ℕ => γ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (γ 0)) :=
          hγ_cont.continuousAt.tendsto.comp h_inv0
        rwa [hγ0] at h_lim
      refine mem_closure_of_tendsto h_tend (Eventually.of_forall fun n => ?_)
      have hn_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      obtain ⟨Λ, c, hγn⟩ := hγ_orb (((n : ℝ) + 1)⁻¹) hn_pos
      refine ⟨(Λ, c, invariantMap3 z), ⟨trivial, trivial, hz⟩, ?_⟩
      exact hγn.symm
  exact ⟨hO_conn.nonempty.mono hO_sub, hO_conn.isPreconnected.subset_closure hO_sub h_sub_cl⟩

theorem isConnected_pairwiseCutDomain_three : IsConnected (pairwiseCutDomain 3) := by
  rw [pairwiseCutDomain_three_eq_preimage_invariantCutDomain3]
  exact isConnected_preimage_invariantMap3 Set.Subset.rfl isConnected_invariantCutDomain3

theorem isDomainOfHolomorphy_pairwiseCutDomain_three :
    IsDomainOfHolomorphy (pairwiseCutDomain 3) := by
  refine ⟨isOpen_pairwiseCutDomain 3, isConnected_pairwiseCutDomain_three, fun Ω hΩ => ?_⟩
  by_cases h_sub : Ω ⊆ pairwiseCutDomain 3
  · exact Set.Subset.antisymm h_sub hΩ.2.2.1
  · obtain ⟨z₀, hz₀_Ω, hz₀_cut⟩ := Set.not_subset.mp h_sub
    have hz₀_inv : ¬ invariantMap3 z₀ ∈ invariantCutDomain3 := fun h_in =>
      hz₀_cut ((pairwiseCutDomain_three_eq_preimage_invariantCutDomain3).symm ▸ h_in)
    have h_ex : ∃ i j : Fin 3, i ≠ j ∧ complexMinkowskiSq (z₀ i - z₀ j) ∈ nonnegRealRay := by
      by_contra h_none
      push Not at h_none
      exact hz₀_cut h_none
    obtain ⟨i, j, hij, hray⟩ := h_ex
    let c : ℝ := (complexMinkowskiSq (z₀ i - z₀ j)).re
    have hc_nn : 0 ≤ c := hray.2
    have h_hit : complexMinkowskiSq (z₀ i - z₀ j) = (c : ℂ) := Complex.ext rfl hray.1
    exact False.elim (no_differentiableOn_extension_of_zero (isOpen_pairwiseCutDomain 3)
      isConnected_pairwiseCutDomain_three.nonempty hΩ.1 hΩ.2.1 hΩ.2.2.1
      (differentiable_pairwiseCutPoly 3 i j c)
      (fun z hz => pairwiseCutPoly_ne_zero_of_mem_pairwiseCutDomain hij hc_nn hz)
      hz₀_Ω (sub_eq_zero.mpr h_hit) hΩ)

def IsTranslationInvariantOn (n : ℕ) (U : Set (Fin n → Fin 4 → ℂ))
    (f : (Fin n → Fin 4 → ℂ) → ℂ) : Prop :=
  ∀ z ∈ U, ∀ c : Fin 4 → ℂ, (fun i => z i + c) ∈ U → f (fun i => z i + c) = f z

def IsComplexLorentzInvariantOn (n : ℕ) (U : Set (Fin n → Fin 4 → ℂ))
    (f : (Fin n → Fin 4 → ℂ) → ℂ) : Prop :=
  ∀ z ∈ U, ∀ Λ : SpecialSpecialComplexLorentzGroup, Λ • z ∈ U → f (Λ • z) = f z

def IsComplexPoincareInvariantOn (n : ℕ) (U : Set (Fin n → Fin 4 → ℂ))
    (f : (Fin n → Fin 4 → ℂ) → ℂ) : Prop :=
  IsTranslationInvariantOn n U f ∧ IsComplexLorentzInvariantOn n U f

def IsPermInvariantC3 (Ω : Set (Fin 3 → ℂ)) (η : ℂ) (g : (Fin 3 → ℂ) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin 3)), ∀ W ∈ Ω, permInv3 π W ∈ Ω →
    g (permInv3 π W) = η ^ permInversions π * g W

lemma hall_wightman_twoPoint_fiber_eq {Ω : Set (Fin 1 → ℂ)}
    (hΩ_sub : Ω ⊆ invariantCutDomain2) {f : (Fin 2 → Fin 4 → ℂ) → ℂ}
    (hf_inv : IsComplexPoincareInvariantOn 2 (invariantMap2 ⁻¹' Ω) f)
    {z : Fin 2 → Fin 4 → ℂ} (hz : z ∈ invariantMap2 ⁻¹' Ω) :
    f z = f (sectionMap2 (invariantMap2 z)) := by
  have hz_cut : invariantMap2 z ∈ invariantCutDomain2 := hΩ_sub hz
  obtain ⟨Λ, c, hzc⟩ := exists_poincare_eq_sectionMap2 hz_cut
  have hs_mem : sectionMap2 (invariantMap2 z) ∈ invariantMap2 ⁻¹' Ω := by
    rw [Set.mem_preimage, invariantMap2_sectionMap2 hz_cut]
    exact hz
  have hLs_mem : Λ • sectionMap2 (invariantMap2 z) ∈ invariantMap2 ⁻¹' Ω := by
    rw [Set.mem_preimage]
    have h_inv : invariantMap2 (Λ • sectionMap2 (invariantMap2 z)) =
        invariantMap2 (sectionMap2 (invariantMap2 z)) := by
      ext k
      change complexMinkowskiSq (Λ • sectionMap2 (invariantMap2 z) 0 -
        Λ • sectionMap2 (invariantMap2 z) 1) = _
      rw [complexLorentz_smul_sub, complexMinkowskiSq_lorentz_invariant]
      rfl
    rw [h_inv, invariantMap2_sectionMap2 hz_cut]
    exact hz
  have hz_mem' : (fun i => (Λ • sectionMap2 (invariantMap2 z)) i + c) ∈ invariantMap2 ⁻¹' Ω := by
    simpa [← hzc] using hz
  calc f z = f (fun i => (Λ • sectionMap2 (invariantMap2 z)) i + c) := by
        congr 1
    _ = f (Λ • sectionMap2 (invariantMap2 z)) := hf_inv.1 _ hLs_mem c hz_mem'
    _ = f (sectionMap2 (invariantMap2 z)) := hf_inv.2 _ hs_mem Λ hLs_mem

lemma hall_wightman_twoPoint_descend_unique {Ω : Set (Fin 1 → ℂ)}
    (hΩ_sub : Ω ⊆ invariantCutDomain2) {f : (Fin 2 → Fin 4 → ℂ) → ℂ}
    {g₁ g₂ : (Fin 1 → ℂ) → ℂ}
    (hg₁ : Set.EqOn f (g₁ ∘ invariantMap2) (invariantMap2 ⁻¹' Ω))
    (hg₂ : Set.EqOn f (g₂ ∘ invariantMap2) (invariantMap2 ⁻¹' Ω)) :
    Set.EqOn g₁ g₂ Ω := by
  intro W hW
  have hW_cut : W ∈ invariantCutDomain2 := hΩ_sub hW
  have hs_mem : sectionMap2 W ∈ invariantMap2 ⁻¹' Ω := by
    rw [Set.mem_preimage, invariantMap2_sectionMap2 hW_cut]
    exact hW
  have h1 := hg₁ hs_mem
  have h2 := hg₂ hs_mem
  dsimp [Function.comp] at h1 h2
  rw [invariantMap2_sectionMap2 hW_cut] at h1 h2
  exact h1.symm.trans h2

theorem hall_wightman_twoPoint_iff {Ω : Set (Fin 1 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ invariantCutDomain2)
    (f : (Fin 2 → Fin 4 → ℂ) → ℂ) :
    (DifferentiableOn ℂ f (invariantMap2 ⁻¹' Ω) ∧
      IsComplexPoincareInvariantOn 2 (invariantMap2 ⁻¹' Ω) f) ↔
    ∃ g : (Fin 1 → ℂ) → ℂ, DifferentiableOn ℂ g Ω ∧
      Set.EqOn f (g ∘ invariantMap2) (invariantMap2 ⁻¹' Ω) := by
  constructor
  · rintro ⟨hf_diff, hf_inv⟩
    refine ⟨f ∘ sectionMap2, fun W hW => ?_, fun z hz => ?_⟩
    · have hs_mem : sectionMap2 W ∈ invariantMap2 ⁻¹' Ω := by
        rw [Set.mem_preimage, invariantMap2_sectionMap2 (hΩ_sub hW)]
        exact hW
      have hf_at : DifferentiableAt ℂ f (sectionMap2 W) :=
        (hf_diff (sectionMap2 W) hs_mem).differentiableAt
          ((hΩ_open.preimage continuous_invariantMap2).mem_nhds hs_mem)
      exact (hf_at.comp W (differentiableAt_sectionMap2 (hΩ_sub hW))).differentiableWithinAt
    · exact hall_wightman_twoPoint_fiber_eq hΩ_sub hf_inv hz
  · rintro ⟨g, hg_diff, hfg⟩
    refine ⟨fun z hz => ?_, fun z hz c hzc => ?_, fun z hz Λ hzΛ => ?_⟩
    · have hg_at : DifferentiableAt ℂ g (invariantMap2 z) :=
        (hg_diff (invariantMap2 z) hz).differentiableAt (hΩ_open.mem_nhds hz)
      have h_comp : DifferentiableAt ℂ (g ∘ invariantMap2) z :=
        hg_at.comp z (differentiable_invariantMap2 z)
      have h_open : (invariantMap2 ⁻¹' Ω) ∈ 𝓝 z :=
        (hΩ_open.preimage continuous_invariantMap2).mem_nhds hz
      have h_ev : (g ∘ invariantMap2) =ᶠ[𝓝 z] f :=
        Filter.eventually_of_mem h_open fun w hw => (hfg hw).symm
      exact (h_comp.congr_of_eventuallyEq h_ev.symm).differentiableWithinAt
    · have h1 := hfg hzc
      have h2 := hfg hz
      have h_inv : invariantMap2 (fun i => z i + c) = invariantMap2 z := by
        ext k
        change complexMinkowskiSq ((z 0 + c) - (z 1 + c)) = complexMinkowskiSq (z 0 - z 1)
        have hsub : (z 0 + c) - (z 1 + c) = z 0 - z 1 := by ext μ; simp
        rw [hsub]
      dsimp [Function.comp] at h1 h2
      rw [h1, h2, h_inv]
    · have h1 := hfg hzΛ
      have h2 := hfg hz
      have h_inv : invariantMap2 (Λ • z) = invariantMap2 z := by
        ext k
        change complexMinkowskiSq (Λ • z 0 - Λ • z 1) = complexMinkowskiSq (z 0 - z 1)
        rw [complexLorentz_smul_sub, complexMinkowskiSq_lorentz_invariant]
      dsimp [Function.comp] at h1 h2
      rw [h1, h2, h_inv]

theorem hall_wightman_twoPoint_analytic_iff {Ω : Set (Fin 1 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ invariantCutDomain2)
    (f : (Fin 2 → Fin 4 → ℂ) → ℂ) :
    (AnalyticOnNhd ℂ f (invariantMap2 ⁻¹' Ω) ∧
      IsComplexPoincareInvariantOn 2 (invariantMap2 ⁻¹' Ω) f) ↔
    ∃ g : (Fin 1 → ℂ) → ℂ, AnalyticOnNhd ℂ g Ω ∧
      Set.EqOn f (g ∘ invariantMap2) (invariantMap2 ⁻¹' Ω) := by
  have h_open : IsOpen (invariantMap2 ⁻¹' Ω) := hΩ_open.preimage continuous_invariantMap2
  simp only [← differentiableOn_iff_analyticOnNhd_cfg h_open,
    ← differentiableOn_iff_analyticOnNhdC hΩ_open]
  exact hall_wightman_twoPoint_iff hΩ_open hΩ_sub f

theorem hall_wightman_threePoint_fiber_eq {Ω : Set (Fin 3 → ℂ)}
    (hΩ_sub : Ω ⊆ invariantCutDomain3) {f : (Fin 3 → Fin 4 → ℂ) → ℂ}
    (hf_cont : ContinuousOn f (invariantMap3 ⁻¹' Ω))
    (hf_inv : IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' Ω) f)
    {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ invariantMap3 ⁻¹' Ω) :
    f z = f (sectionMap3 (invariantMap3 z)) := by
  have h_inv : invariantMap3 z ∈ invariantCutDomain3 := hΩ_sub hz
  have hs_mem : sectionMap3 (invariantMap3 z) ∈ invariantMap3 ⁻¹' Ω := by
    rw [Set.mem_preimage, invariantMap3_sectionMap3 h_inv]
    exact hz
  have h_orb_eq : ∀ (w : Fin 3 → Fin 4 → ℂ) (Λ : SpecialSpecialComplexLorentzGroup)
      (c : Fin 4 → ℂ), w = (fun i => Λ • sectionMap3 (invariantMap3 z) i + c) →
      f w = f (sectionMap3 (invariantMap3 z)) := by
    intro w Λ c rfl
    have hLs_mem : Λ • sectionMap3 (invariantMap3 z) ∈ invariantMap3 ⁻¹' Ω := by
      rw [Set.mem_preimage]
      rw [invariantMap3_lorentz_invariant, invariantMap3_sectionMap3 h_inv]
      exact hz
    have hLsc_mem : (fun i => Λ • sectionMap3 (invariantMap3 z) i + c) ∈ invariantMap3 ⁻¹' Ω := by
      rw [Set.mem_preimage, invariantMap3_poincare, invariantMap3_sectionMap3 h_inv]
      exact hz
    exact (hf_inv.1 _ hLs_mem c hLsc_mem).trans (hf_inv.2 _ hs_mem Λ hLs_mem)
  rcases poincare_orbit_or_seq_sectionMap3 (h_inv 0) with
      ⟨Λ, c, hzc⟩ | ⟨γ, hγ_cont, hγ0, hγ_inv, hγ_orb⟩
  · exact h_orb_eq z Λ c hzc
  · have h_tend_γ : Tendsto (fun n : ℕ => γ (((n : ℝ) + 1)⁻¹)) atTop
        (𝓝[invariantMap3 ⁻¹' Ω] z) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h_inv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n => by rw [one_div])
        have h_lim : Tendsto (fun n : ℕ => γ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 (γ 0)) :=
          hγ_cont.continuousAt.tendsto.comp h_inv0
        rwa [hγ0] at h_lim
      · refine Eventually.of_forall fun n => ?_
        rw [Set.mem_preimage, hγ_inv]
        exact hz
    have h_tend_f : Tendsto (fun n : ℕ => f (γ (((n : ℝ) + 1)⁻¹))) atTop (𝓝 (f z)) :=
      (hf_cont z hz).tendsto.comp h_tend_γ
    have h_eq_seq : ∀ n : ℕ, f (γ (((n : ℝ) + 1)⁻¹)) = f (sectionMap3 (invariantMap3 z)) := by
      intro n
      have hn_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      obtain ⟨Λ, c, hγn⟩ := hγ_orb (((n : ℝ) + 1)⁻¹) hn_pos
      exact h_orb_eq (γ (((n : ℝ) + 1)⁻¹)) Λ c hγn
    have h_tend_const : Tendsto (fun n : ℕ => f (γ (((n : ℝ) + 1)⁻¹))) atTop
        (𝓝 (f (sectionMap3 (invariantMap3 z)))) := by
      simp_rw [h_eq_seq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h_tend_f h_tend_const


end

end QFT
