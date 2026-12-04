import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars
import QFT.Envelope.ThreePoint.MixedSignSweep.ShiftPatches

open scoped Topology BigOperators
open Filter
namespace QFT
noncomputable section

private lemma mem_m5D1Domain3_of_O_ppm_strict_edge_large {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict)
    {M R₂ S_min : ℝ} (hM : 1 ≤ M) (hR₂ : 0 ≤ R₂) (hS : 0 < S_min)
    (hr0_lo : M⁻¹ ≤ kw58Rad0 W) (hr0_hi : kw58Rad0 W ≤ M)
    (hr1_lo : M⁻¹ ≤ kw58Rad1 W) (hr1_hi : kw58Rad1 W ≤ M)
    (hr2_hi : ‖W 2‖ ≤ R₂) (hlam_hi : 1 - kw58Lam W ≥ M⁻¹)
    (hE_ge : 1 / 4 ≤ 2 * Real.pi - (kw58Ang0 W + kw58Ang1 W))
    (hS_ge : S_min ≤ kw58Ang0 W + kw58Ang1 W - Real.pi)
    (hedge : min (Real.pi - kw58Ang0 W) (Real.pi - kw58Ang1 W) ≤
      ppmEdgeLargeRatio M R₂ S_min) :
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
  rw [← ha0_def, ← ha1_def] at hE_ge hS_ge hedge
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
  have hsum_ge : 1 / 4 ≤ d₀ + d₁ := by rw [hd0_def, hd1_def]; linarith only [hE_ge]
  have hsum_lt : d₀ + d₁ ≤ Real.pi - S_min := by rw [hd0_def, hd1_def]; linarith only [hS_ge]
  have hd_le_ratio : min d₀ d₁ ≤ ppmEdgeLargeRatio M R₂ S_min := by
    rw [← hd0_def, ← hd1_def] at hedge; exact hedge
  have hrat_18 : ppmEdgeLargeRatio M R₂ S_min ≤ 1 / 8 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hrat_bound : ppmEdgeLargeRatio M R₂ S_min ≤
      M⁻¹ ^ 3 * (2 / Real.pi * min (1 / 8 : ℝ) S_min) ^ 2 /
        (2 * (32 * M ^ 2 + 2 * R₂ * M + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  let s_lo : ℝ := 2 / Real.pi * min (1 / 8 : ℝ) S_min
  have hs_lo_pos : 0 < s_lo := mul_pos (div_pos two_pos Real.pi_pos) (lt_min (by norm_num) hS)
  rcases min_le_iff.mp hd_le_ratio with hd0_sm | hd1_sm
  · have hd0_18 : d₀ ≤ 1 / 8 := le_trans hd0_sm hrat_18
    have hd1_ge18 : 1 / 8 ≤ d₁ := by linarith only [hsum_ge, hd0_18]
    have hd1_pi_S : d₁ ≤ Real.pi - S_min := by linarith only [hsum_lt, hd₀_pos]
    have hsin_d1 : s_lo ≤ Real.sin d₁ := by
      have h1 := sin_ge_two_div_pi_mul_min hd₁_pos.le hd₁_lt.le
      have hm : min (1 / 8 : ℝ) S_min ≤ min d₁ (Real.pi - d₁) :=
        le_min (le_trans (min_le_left _ _) hd1_ge18)
          (le_trans (min_le_right _ _) (by linarith only [hd1_pi_S]))
      calc s_lo = 2 / Real.pi * min (1 / 8 : ℝ) S_min := rfl
        _ ≤ 2 / Real.pi * min d₁ (Real.pi - d₁) := by gcongr
        _ ≤ Real.sin d₁ := h1
    have hsin_pos : 0 < Real.sin d₁ := lt_of_lt_of_le hs_lo_pos hsin_d1
    have hcore := quadCrit_021_core (hv := 0) hR_pos.le hr₀_pos hr₁_pos hr₂_pos hprod
      hd₀_pos hd₁_pos hd₁_lt (by linarith only [hd₀_pos, hd₁_pos])
      (by linarith only [hsum_lt, hS]) (by linarith only [hd₁_pos]) (by linarith only [hd₁_lt])
      (by rw [abs_zero, add_zero]; linarith only [hd0_18]) (by
        have hs_le : Real.sin d₁ + d₀ ≤ 2 := by
          linarith only [Real.sin_le_one d₁, hd0_18]
        have hsd0 : Real.sin d₀ ≤ d₀ := Real.sin_le hd₀_pos.le
        have ht1 : 16 * max r₀ r₁ ^ 2 * (d₀ + |0|) * (Real.sin d₁ + (d₀ + |0|)) ≤
            32 * M ^ 2 * d₀ := by
          rw [abs_zero, add_zero]
          have hsq : max r₀ r₁ ^ 2 ≤ M ^ 2 := by
            have : max r₀ r₁ ≤ M := max_le hr0_hi hr1_hi
            gcongr
          calc 16 * max r₀ r₁ ^ 2 * d₀ * (Real.sin d₁ + d₀)
              ≤ 16 * M ^ 2 * d₀ * 2 := by gcongr
            _ = 32 * M ^ 2 * d₀ := by ring
        have ht2 : max 0 (r₂ * (Real.sin d₁ + (d₀ + |0|)) * r₁ * Real.sin (d₀ - 0)) ≤
            2 * R₂ * M * d₀ := by
          rw [abs_zero, add_zero, sub_zero]
          refine max_le (by positivity) ?_
          have hr21 : r₂ * r₁ ≤ R₂ * M := mul_le_mul hr2_hi hr1_hi hr₁_pos.le hR₂
          have hstep1 : r₂ * (Real.sin d₁ + d₀) * r₁ ≤ 2 * (R₂ * M) := by
            calc r₂ * (Real.sin d₁ + d₀) * r₁ = (r₂ * r₁) * (Real.sin d₁ + d₀) := by ring
              _ ≤ (R₂ * M) * 2 := mul_le_mul hr21 hs_le (by linarith only [hsin_pos, hd₀_pos])
                (mul_nonneg hR₂ (by linarith only [hM]))
              _ = 2 * (R₂ * M) := by ring
          calc r₂ * (Real.sin d₁ + d₀) * r₁ * Real.sin d₀
              ≤ (2 * (R₂ * M)) * d₀ := mul_le_mul hstep1 hsd0
                (Real.sin_nonneg_of_nonneg_of_le_pi hd₀_pos.le hd₀_lt.le) (by positivity)
            _ = 2 * R₂ * M * d₀ := by ring
        have hlhs : 16 * max r₀ r₁ ^ 2 * (d₀ + |0|) * (Real.sin d₁ + (d₀ + |0|)) +
              max 0 (r₂ * (Real.sin d₁ + (d₀ + |0|)) * r₁ * Real.sin (d₀ - 0)) ≤
            (32 * M ^ 2 + 2 * R₂ * M) * d₀ := by linarith only [ht1, ht2]
        have hstep : (32 * M ^ 2 + 2 * R₂ * M) * d₀ < M⁻¹ ^ 3 * Real.sin d₁ ^ 2 := by
          have hden_pos : 0 < 2 * (32 * M ^ 2 + 2 * R₂ * M + 1) := by positivity
          have hcoef : (32 * M ^ 2 + 2 * R₂ * M) * d₀ ≤
              M⁻¹ ^ 3 * s_lo ^ 2 / 2 := by
            have h32_nn : 0 ≤ 32 * M ^ 2 + 2 * R₂ * M := by nlinarith only [hM0, hR₂]
            calc (32 * M ^ 2 + 2 * R₂ * M) * d₀
                ≤ (32 * M ^ 2 + 2 * R₂ * M) *
                    (M⁻¹ ^ 3 * s_lo ^ 2 / (2 * (32 * M ^ 2 + 2 * R₂ * M + 1))) :=
                  mul_le_mul_of_nonneg_left (le_trans hd0_sm hrat_bound) h32_nn
              _ = ((32 * M ^ 2 + 2 * R₂ * M) / (32 * M ^ 2 + 2 * R₂ * M + 1)) *
                    (M⁻¹ ^ 3 * s_lo ^ 2 / 2) :=
                  by field_simp [(by positivity : (0 : ℝ) < 32 * M ^ 2 + 2 * R₂ * M + 1).ne']
              _ ≤ 1 * (M⁻¹ ^ 3 * s_lo ^ 2 / 2) := by
                  gcongr
                  rw [div_le_one (by positivity)]
                  linarith
              _ = M⁻¹ ^ 3 * s_lo ^ 2 / 2 := one_mul _
          have hlo_lt : M⁻¹ ^ 3 * s_lo ^ 2 / 2 < M⁻¹ ^ 3 * s_lo ^ 2 :=
            half_lt_self (mul_pos (by positivity) (sq_pos_of_pos hs_lo_pos))
          have hle_rhs : M⁻¹ ^ 3 * s_lo ^ 2 ≤ M⁻¹ ^ 3 * Real.sin d₁ ^ 2 := by
            gcongr
          linarith only [hcoef, hlo_lt, hle_rhs]
        have hrhs : M⁻¹ ^ 3 * Real.sin d₁ ^ 2 ≤ (r₀ * r₁ - r₂ * R) * Real.sin d₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hgap (sq_nonneg _)
        linarith only [hlhs, hstep, hrhs])
    have hperm : permInv3 (Equiv.swap 0 1) W = ![W 0, W 2, W 1] := by
      ext k; fin_cases k <;> rfl
    refine mem_m5D1Domain3_of_invariantPermutedTube3 ?_
    refine mem_invariantPermutedTube3_of_perm_quadCrit (Equiv.swap 0 1) ?_ ?_ ?_ ?_
    · rw [hperm]; exact hW.1.2.1
    · rw [hperm]; exact hW.1.2.2.2
    · rw [hperm]; dsimp; rw [hW0_eq, hW1_eq, hW2_eq]; exact hcore.2.2.1
    · rw [hperm]; dsimp; rw [hW0_eq, hW1_eq, hW2_eq]; exact hcore.2.2.2
  · have hd1_18 : d₁ ≤ 1 / 8 := le_trans hd1_sm hrat_18
    have hd0_ge18 : 1 / 8 ≤ d₀ := by linarith only [hsum_ge, hd1_18]
    have hd0_pi_S : d₀ ≤ Real.pi - S_min := by linarith only [hsum_lt, hd₁_pos]
    have hsin_d0 : s_lo ≤ Real.sin d₀ := by
      have h1 := sin_ge_two_div_pi_mul_min hd₀_pos.le hd₀_lt.le
      have hm : min (1 / 8 : ℝ) S_min ≤ min d₀ (Real.pi - d₀) :=
        le_min (le_trans (min_le_left _ _) hd0_ge18)
          (le_trans (min_le_right _ _) (by linarith only [hd0_pi_S]))
      calc s_lo = 2 / Real.pi * min (1 / 8 : ℝ) S_min := rfl
        _ ≤ 2 / Real.pi * min d₀ (Real.pi - d₀) := by gcongr
        _ ≤ Real.sin d₀ := h1
    have hsin_pos : 0 < Real.sin d₀ := lt_of_lt_of_le hs_lo_pos hsin_d0
    have hprod' : r₂ * R < r₁ * r₀ := by linarith only [hprod]
    have hcore := quadCrit_021_core (hv := 0) hR_pos.le hr₁_pos hr₀_pos hr₂_pos hprod'
      hd₁_pos hd₀_pos hd₀_lt (by linarith only [hd₀_pos, hd₁_pos])
      (by linarith only [hsum_lt, hS]) (by linarith only [hd₀_pos]) (by linarith only [hd₀_lt])
      (by rw [abs_zero, add_zero]; linarith only [hd1_18]) (by
        have hs_le : Real.sin d₀ + d₁ ≤ 2 := by
          linarith only [Real.sin_le_one d₀, hd1_18]
        have hsd1 : Real.sin d₁ ≤ d₁ := Real.sin_le hd₁_pos.le
        have ht1 : 16 * max r₁ r₀ ^ 2 * (d₁ + |0|) * (Real.sin d₀ + (d₁ + |0|)) ≤
            32 * M ^ 2 * d₁ := by
          rw [abs_zero, add_zero]
          have hsq : max r₁ r₀ ^ 2 ≤ M ^ 2 := by
            have : max r₁ r₀ ≤ M := max_le hr1_hi hr0_hi
            gcongr
          calc 16 * max r₁ r₀ ^ 2 * d₁ * (Real.sin d₀ + d₁)
              ≤ 16 * M ^ 2 * d₁ * 2 := by gcongr
            _ = 32 * M ^ 2 * d₁ := by ring
        have ht2 : max 0 (r₂ * (Real.sin d₀ + (d₁ + |0|)) * r₀ * Real.sin (d₁ - 0)) ≤
            2 * R₂ * M * d₁ := by
          rw [abs_zero, add_zero, sub_zero]
          refine max_le (by positivity) ?_
          have hr20 : r₂ * r₀ ≤ R₂ * M := mul_le_mul hr2_hi hr0_hi hr₀_pos.le hR₂
          have hstep1 : r₂ * (Real.sin d₀ + d₁) * r₀ ≤ 2 * (R₂ * M) := by
            calc r₂ * (Real.sin d₀ + d₁) * r₀ = (r₂ * r₀) * (Real.sin d₀ + d₁) := by ring
              _ ≤ (R₂ * M) * 2 := mul_le_mul hr20 hs_le (by linarith only [hsin_pos, hd₁_pos])
                (mul_nonneg hR₂ (by linarith only [hM]))
              _ = 2 * (R₂ * M) := by ring
          calc r₂ * (Real.sin d₀ + d₁) * r₀ * Real.sin d₁
              ≤ (2 * (R₂ * M)) * d₁ := mul_le_mul hstep1 hsd1
                (Real.sin_nonneg_of_nonneg_of_le_pi hd₁_pos.le hd₁_lt.le) (by positivity)
            _ = 2 * R₂ * M * d₁ := by ring
        have hlhs : 16 * max r₁ r₀ ^ 2 * (d₁ + |0|) * (Real.sin d₀ + (d₁ + |0|)) +
              max 0 (r₂ * (Real.sin d₀ + (d₁ + |0|)) * r₀ * Real.sin (d₁ - 0)) ≤
            (32 * M ^ 2 + 2 * R₂ * M) * d₁ := by linarith only [ht1, ht2]
        have hstep : (32 * M ^ 2 + 2 * R₂ * M) * d₁ < M⁻¹ ^ 3 * Real.sin d₀ ^ 2 := by
          have hden_pos : 0 < 2 * (32 * M ^ 2 + 2 * R₂ * M + 1) := by positivity
          have hcoef : (32 * M ^ 2 + 2 * R₂ * M) * d₁ ≤
              M⁻¹ ^ 3 * s_lo ^ 2 / 2 := by
            have h32_nn : 0 ≤ 32 * M ^ 2 + 2 * R₂ * M := by nlinarith only [hM0, hR₂]
            calc (32 * M ^ 2 + 2 * R₂ * M) * d₁
                ≤ (32 * M ^ 2 + 2 * R₂ * M) *
                    (M⁻¹ ^ 3 * s_lo ^ 2 / (2 * (32 * M ^ 2 + 2 * R₂ * M + 1))) :=
                  mul_le_mul_of_nonneg_left (le_trans hd1_sm hrat_bound) h32_nn
              _ = ((32 * M ^ 2 + 2 * R₂ * M) / (32 * M ^ 2 + 2 * R₂ * M + 1)) *
                    (M⁻¹ ^ 3 * s_lo ^ 2 / 2) :=
                  by field_simp [(by positivity : (0 : ℝ) < 32 * M ^ 2 + 2 * R₂ * M + 1).ne']
              _ ≤ 1 * (M⁻¹ ^ 3 * s_lo ^ 2 / 2) := by
                  gcongr
                  rw [div_le_one (by positivity)]
                  linarith
              _ = M⁻¹ ^ 3 * s_lo ^ 2 / 2 := one_mul _
          have hlo_lt : M⁻¹ ^ 3 * s_lo ^ 2 / 2 < M⁻¹ ^ 3 * s_lo ^ 2 :=
            half_lt_self (mul_pos (by positivity) (sq_pos_of_pos hs_lo_pos))
          have hle_rhs : M⁻¹ ^ 3 * s_lo ^ 2 ≤ M⁻¹ ^ 3 * Real.sin d₀ ^ 2 := by
            gcongr
          linarith only [hcoef, hlo_lt, hle_rhs]
        have hrhs : M⁻¹ ^ 3 * Real.sin d₀ ^ 2 ≤ (r₁ * r₀ - r₂ * R) * Real.sin d₀ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hgap]) (sq_nonneg _)
        linarith only [hlhs, hstep, hrhs])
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

lemma real_exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith only [hx1]
  have hinv : (Real.exp (-x))⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ hpos h1
  rw [Real.exp_neg, inv_inv] at hinv
  have hmul : (1 - x) * (1 + 2 * x) ≥ 1 := by nlinarith only [hx0, hx1]
  have hinv2 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    linarith only [hmul]
  exact le_trans hinv hinv2

lemma norm_neg_add_cexp_neg_ge {r d c : ℝ} (hd0 : 0 < d)
    (hd2 : d ≤ Real.pi / 2) (hc : 0 ≤ c) :
    r ≤ ‖-((c : ℂ) + (r : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)))‖ := by
  have hfac : -((c : ℂ) + (r : ℂ) * Complex.exp (-((d : ℂ) * Complex.I))) =
      -Complex.exp (-((d : ℂ) * Complex.I)) *
        ((r : ℂ) + (c : ℂ) * Complex.exp ((d : ℂ) * Complex.I)) := by
    rw [neg_mul, mul_add, mul_left_comm (Complex.exp _) (c : ℂ) (Complex.exp _), ← Complex.exp_add]
    simp; ring
  rw [hfac, norm_mul, norm_neg, Complex.norm_exp,
    show (-((d : ℂ) * Complex.I)).re = 0 from by simp, Real.exp_zero, one_mul]
  have hre : r ≤ ((r : ℂ) + (c : ℂ) * Complex.exp ((d : ℂ) * Complex.I)).re := by
    have hcos : 0 ≤ Real.cos d :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith only [Real.pi_pos, hd0], hd2⟩
    have hex : ((r : ℂ) + (c : ℂ) * Complex.exp ((d : ℂ) * Complex.I)).re = r + c * Real.cos d := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    rw [hex]
    nlinarith only [hc, hcos]
  exact le_trans hre (Complex.re_le_norm _)

lemma norm_neg_add_cexp_neg_le {r d c : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    ‖-((c : ℂ) + (r : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)))‖ ≤ r + c := by
  rw [norm_neg]
  calc ‖(c : ℂ) + (r : ℂ) * Complex.exp (-((d : ℂ) * Complex.I))‖
      ≤ ‖(c : ℂ)‖ + ‖(r : ℂ) * Complex.exp (-((d : ℂ) * Complex.I))‖ := norm_add_le _ _
    _ = c + r := by
        rw [Complex.norm_real, Real.norm_of_nonneg hc, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr, Complex.norm_exp,
          show (-((d : ℂ) * Complex.I)).re = 0 from by simp, Real.exp_zero, mul_one]
    _ = r + c := by ring

private lemma ppmDisc_strict_window_step {p : PPMDiscParams} (hp : PPMValid p)
    (hR_pos : 0 < p.R) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) {g δ : ℝ}
    (hg_pos : 0 < g) (hg_prod : p.r₂ * Real.exp (ppmHv p u).re * p.R ≤ p.r₀ * p.r₁ - g)
    (hhv_pos : 0 < (ppmHv p u).im)
    (hd0_pi4 : Real.pi - (ppmAng0 p u).im ≤ Real.pi / 4)
    (hd1_pi4 : Real.pi - (ppmAng1 p u).im ≤ Real.pi / 4) (hδ_nn : 0 ≤ δ)
    (hδ_drop : δ < p.R →
      (Real.pi / 2) * (δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
          (Real.pi - (ppmAng0 p u).im) +
        (Real.pi / 2) * (δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
          (Real.pi - (ppmAng1 p u).im) < (ppmHv p u).im) :
    let W' := ppmDisc p u
    W' ∈ m5D1Domain3 ∨ W' ∈ O_ppm_eq ∨
      (W' ∈ O_ppm_strict ∧ kw58R W' < p.R ∧ (δ < p.R → kw58R W' < p.R - δ) ∧
        2 * Real.pi - (kw58Ang0 W' + kw58Ang1 W') <
          (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ∧
        p.r₀ * Real.exp (-ppmC p * ppmBRe p) ≤ kw58Rad0 W' ∧
        p.r₁ * Real.exp (-ppmC p * ppmBRe p) ≤ kw58Rad1 W' ∧
        kw58Rad0 W' + kw58R W' ≤ p.r₀ * Real.exp (ppmC p * ppmBRe p) + p.R ∧
        kw58Rad1 W' + kw58R W' ≤ p.r₁ * Real.exp (ppmC p * ppmBRe p) + p.R ∧
        ‖W' 2‖ ≤ p.r₂ * Real.exp ((2 * ppmC p + 2 * ppmCH p) * ppmBRe p) ∧
        kw58Lam W' ≤ (p.r₂ * p.R / (p.r₀ * p.r₁)) * Real.exp (2 * ppmCH p * ppmBRe p)) := by
  intro W'
  have hinv := ppmDisc_leftShift3_neg_invariantCutDomain3 hp hu (Δ := 0)
  rw [neg_zero, leftShift3_zero] at hinv
  have h0_im := ppmAng0_im_mem_Ioo hp hu
  have h1_im := ppmAng1_im_mem_Ioo hp hu
  have h2_im := ppmAng2_im_mem_Ioo_closedBall hp hu
  have hmin : 0 < min ((p.e₀ + p.e₁) * Real.pi / 80) ((2 * Real.pi - (p.a₀ + p.a₁)) / 4) :=
    lt_min (by positivity [hp.he₀_pos, hp.he₁_pos, Real.pi_pos])
      (by linarith [hp.ha₀_lt, hp.ha₁_lt])
  have ha0_Ioo : (ppmAng0 p u).im ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_trans (ppmALo0_pos hp) h0_im.1, lt_trans h0_im.2 (ppmAHi0_lt_pi hp)⟩
  have ha1_Ioo : (ppmAng1 p u).im ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_trans (ppmALo1_pos hp) h1_im.1, lt_trans h1_im.2 (ppmAHi1_lt_pi hp)⟩
  have hd₀_pos : 0 < Real.pi - (ppmAng0 p u).im := sub_pos.mpr ha0_Ioo.2
  have hd₁_pos : 0 < Real.pi - (ppmAng1 p u).im := sub_pos.mpr ha1_Ioo.2
  have hd₀_pi2 : Real.pi - (ppmAng0 p u).im ≤ Real.pi / 2 :=
    le_trans hd0_pi4 (by linarith only [Real.pi_pos])
  have hd₁_pi2 : Real.pi - (ppmAng1 p u).im ≤ Real.pi / 2 :=
    le_trans hd1_pi4 (by linarith only [Real.pi_pos])
  have hd₂_pos : 0 < 2 * Real.pi - (ppmAng2 p u).im := by linarith [h2_im.2, hmin]
  have hd₂_lt : 2 * Real.pi - (ppmAng2 p u).im < Real.pi := by linarith [hp.ha_sum, h2_im.1]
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
  have hRW0 : (p.R : ℂ) - W' 0 = (r₀' : ℂ) * Complex.exp (((ppmAng0 p u).im : ℂ) * Complex.I) := by
    have h0 : W' 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := hf.1
    rw [h0]
    have hex : -Complex.exp (-((d₀ : ℂ) * Complex.I)) =
        Complex.exp (((ppmAng0 p u).im : ℂ) * Complex.I) := by
      dsimp [d₀]
      rw [show -(((Real.pi - (ppmAng0 p u).im : ℝ) : ℂ) * Complex.I) =
          (((ppmAng0 p u).im : ℂ) * Complex.I) + (-((Real.pi : ℂ) * Complex.I)) from by
            push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    calc (p.R : ℂ) - ((p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)))
        = (r₀' : ℂ) * (-Complex.exp (-((d₀ : ℂ) * Complex.I))) := by ring
      _ = (r₀' : ℂ) * Complex.exp (((ppmAng0 p u).im : ℂ) * Complex.I) := by rw [hex]
  have hRW1 : (p.R : ℂ) - W' 1 = (r₁' : ℂ) * Complex.exp (((ppmAng1 p u).im : ℂ) * Complex.I) := by
    have h1 : W' 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) := hf.2.1
    rw [h1]
    have hex : -Complex.exp (-((d₁ : ℂ) * Complex.I)) =
        Complex.exp (((ppmAng1 p u).im : ℂ) * Complex.I) := by
      dsimp [d₁]
      rw [show -(((Real.pi - (ppmAng1 p u).im : ℝ) : ℂ) * Complex.I) =
          (((ppmAng1 p u).im : ℂ) * Complex.I) + (-((Real.pi : ℂ) * Complex.I)) from by
            push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    calc (p.R : ℂ) - ((p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)))
        = (r₁' : ℂ) * (-Complex.exp (-((d₁ : ℂ) * Complex.I))) := by ring
      _ = (r₁' : ℂ) * Complex.exp (((ppmAng1 p u).im : ℂ) * Complex.I) := by rw [hex]
  have harg0_R : ((p.R : ℂ) - W' 0).arg = (ppmAng0 p u).im := by
    rw [hRW0, Complex.arg_mul (Complex.ofReal_ne_zero.mpr hr₀'_pos.ne') (Complex.exp_ne_zero _)
        (by rw [Complex.arg_ofReal_of_nonneg hr₀'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
              Complex.ofReal_cos, Complex.ofReal_sin,
              Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, ha0_Ioo.1], ha0_Ioo.2.le⟩]
            exact ⟨by linarith [Real.pi_pos, ha0_Ioo.1], ha0_Ioo.2.le⟩),
      Complex.arg_ofReal_of_nonneg hr₀'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, ha0_Ioo.1], ha0_Ioo.2.le⟩]
  have harg1_R : ((p.R : ℂ) - W' 1).arg = (ppmAng1 p u).im := by
    rw [hRW1, Complex.arg_mul (Complex.ofReal_ne_zero.mpr hr₁'_pos.ne') (Complex.exp_ne_zero _)
        (by rw [Complex.arg_ofReal_of_nonneg hr₁'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
              Complex.ofReal_cos, Complex.ofReal_sin,
              Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, ha1_Ioo.1], ha1_Ioo.2.le⟩]
            exact ⟨by linarith [Real.pi_pos, ha1_Ioo.1], ha1_Ioo.2.le⟩),
      Complex.arg_ofReal_of_nonneg hr₁'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, ha1_Ioo.1], ha1_Ioo.2.le⟩]
  have hcut2 : cutArg (W' 2) = -d₂ := by
    change (-W' 2).arg = -d₂
    have hW2 : -(W' 2) = (r₂' : ℂ) * Complex.exp (((-d₂ : ℝ) : ℂ) * Complex.I) := by
      have h2 : W' 2 = -(r₂' : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) := hf.2.2.1
      rw [h2]; push_cast; ring_nf
    rw [hW2, Complex.arg_mul (Complex.ofReal_ne_zero.mpr hr₂'_pos.ne') (Complex.exp_ne_zero _)
      (by rw [Complex.arg_ofReal_of_nonneg hr₂'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
            Complex.ofReal_cos, Complex.ofReal_sin,
            Complex.arg_cos_add_sin_mul_I ⟨by linarith [hd₂_lt],
              by linarith [Real.pi_pos, hd₂_pos]⟩]
          exact ⟨by linarith [hd₂_lt], by linarith [Real.pi_pos, hd₂_pos]⟩),
      Complex.arg_ofReal_of_nonneg hr₂'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [hd₂_lt], by linarith [Real.pi_pos, hd₂_pos]⟩]
  have him_at_R : (kw58MixedSumLog 0 1 2 p.R W').im = 2 * Real.pi - (ppmHv p u).im := by
    rw [kw58MixedSumLog_im 0 1 2 hR_pos W', harg0_R, harg1_R]
    change (ppmAng0 p u).im + (ppmAng1 p u).im - cutArg (W' 2) = _
    rw [hcut2]
    have hd_eq : d₂ = d₀ + d₁ - (ppmHv p u).im := hf.2.2.2
    dsimp [d₀, d₁] at hd_eq
    linarith only [hd_eq]
  have him_at_R_lt : (kw58MixedSumLog 0 1 2 p.R W').im < 2 * Real.pi := by
    rw [him_at_R]; linarith only [hhv_pos]
  have hW'_kw : W' ∈ O_ppm_KW58 := by
    refine ⟨mem_kw58ExplicitSet3_of_O_ppm hinv.2.2.2 hinv.1 hinv.2.1 hinv.2.2.1
      (fun R' hR' him' => ?_), hinv.1, hinv.2.1, hinv.2.2.1⟩
    have hR'_lt : R' < p.R := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · linarith only [him', him_at_R_lt]
      · have hanti := kw58MixedSumLog_im_strictAnti hinv.1 hinv.2.1 hR_pos hgt
        linarith only [him', him_at_R_lt, hanti]
    have hc_pos : 0 ≤ p.R - R' := sub_nonneg.mpr hR'_lt.le
    have hRW'0 : (R' : ℂ) - W' 0 =
        -(((p.R - R' : ℝ) : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))) := by
      have h0 : W' 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := hf.1
      rw [h0]; push_cast; ring
    have hRW'1 : (R' : ℂ) - W' 1 =
        -(((p.R - R' : ℝ) : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))) := by
      have h1 : W' 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) := hf.2.1
      rw [h1]; push_cast; ring
    have hn0 : r₀' ≤ ‖(R' : ℂ) - W' 0‖ := by
      rw [hRW'0]; exact norm_neg_add_cexp_neg_ge hd₀_pos hd₀_pi2 hc_pos
    have hn1 : r₁' ≤ ‖(R' : ℂ) - W' 1‖ := by
      rw [hRW'1]; exact norm_neg_add_cexp_neg_ge hd₁_pos hd₁_pi2 hc_pos
    have hn2 : ‖W' 2‖ = r₂' := by
      have h2 : W' 2 = -(r₂' : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) := hf.2.2.1
      rw [h2, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr₂'_pos.le,
        Complex.norm_exp, show (-((d₂ : ℂ) * Complex.I)).re = 0 from by simp,
        Real.exp_zero, mul_one]
    have hfac := (ppmDisc_re_exp_bounds hp hu 0).2.2.2.2.2.2
    rw [add_zero] at hfac
    have hprod2 : ‖W' 2‖ * R' < r₀' * r₁' := by
      have h1 : r₂' * R' < r₂' * p.R := mul_lt_mul_of_pos_left hR'_lt hr₂'_pos
      have h2 : r₂' * p.R ≤ Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
          (p.r₀ * p.r₁ - g) := by
        dsimp [r₂']
        rw [hfac]
        exact mul_le_mul_of_nonneg_left hg_prod (by positivity)
      have h3 : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re * (p.r₀ * p.r₁ - g) <
          r₀' * r₁' := by
        dsimp [r₀', r₁']
        have he_eq : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re * (p.r₀ * p.r₁) =
            p.r₀ * Real.exp (ppmAng0 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re) := by ring
        have hg_lt : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re * g > 0 := by
          positivity
        nlinarith only [he_eq, hg_lt]
      rw [hn2]; exact lt_of_lt_of_le h1 (le_trans h2 h3.le)
    have hprod_lt : ‖W' 2‖ * R' < ‖(R' : ℂ) - W' 0‖ * ‖(R' : ℂ) - W' 1‖ :=
      lt_of_lt_of_le hprod2 (mul_le_mul hn0 hn1 hr₁'_pos.le (norm_nonneg _))
    have hlog : Real.log (‖W' 2‖ * R') < Real.log (‖(R' : ℂ) - W' 0‖ * ‖(R' : ℂ) - W' 1‖) :=
      Real.log_lt_log (mul_pos (by rw [hn2]; exact hr₂'_pos) hR') hprod_lt
    have hn0_pos : 0 < ‖(R' : ℂ) - W' 0‖ := lt_of_lt_of_le hr₀'_pos hn0
    have hn1_pos : 0 < ‖(R' : ℂ) - W' 1‖ := lt_of_lt_of_le hr₁'_pos hn1
    have hn2_pos : 0 < ‖W' 2‖ := by rw [hn2]; exact hr₂'_pos
    rw [Real.log_mul hn2_pos.ne' hR'.ne', Real.log_mul hn0_pos.ne' hn1_pos.ne'] at hlog
    rw [kw58MixedSumLog_re 0 1 2 hR' W']
    linarith only [hlog]
  rcases lt_trichotomy (cutArg (W' 0) + cutArg (W' 1) - cutArg (W' 2)) (2 * Real.pi) with
      hlt | heq | hgt
  · refine Or.inl (mem_m5D1Domain3_of_ballX_cutArg hinv.2.2.2 ?_)
    exact (O_ppm_KW58_mem_ballX_iff hW'_kw).mpr hlt
  · exact Or.inr (Or.inl ⟨hW'_kw, heq⟩)
  · refine Or.inr (Or.inr ?_)
    have hW'_str : W' ∈ O_ppm_strict := ⟨hW'_kw, hgt⟩
    refine ⟨hW'_str, (kw58R_lt_iff hW'_str hR_pos).mpr him_at_R_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hδR
      have hR₁_pos : 0 < p.R - δ := sub_pos.mpr hδR
      have harg0_R1 : ((p.R - δ : ℂ) - W' 0).arg ≤
          (Real.pi - d₀) + (Real.pi / 2) * (δ / r₀') * d₀ := by
        have hRW'0 : ((p.R - δ : ℝ) : ℂ) - W' 0 =
            -(((δ : ℝ) : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))) := by
          have h0 : W' 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := hf.1
          rw [h0]; push_cast; ring
        rw [← Complex.ofReal_sub, hRW'0]
        linarith only [(arg_neg_add_cexp_neg_sub_le hr₀'_pos hd₀_pos hd₀_pi2 hδ_nn).2]
      have harg1_R1 : ((p.R - δ : ℂ) - W' 1).arg ≤
          (Real.pi - d₁) + (Real.pi / 2) * (δ / r₁') * d₁ := by
        have hRW'1 : ((p.R - δ : ℝ) : ℂ) - W' 1 =
            -(((δ : ℝ) : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))) := by
          have h1 : W' 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) := hf.2.1
          rw [h1]; push_cast; ring
        rw [← Complex.ofReal_sub, hRW'1]
        linarith only [(arg_neg_add_cexp_neg_sub_le hr₁'_pos hd₁_pos hd₁_pi2 hδ_nn).2]
      have him_R1 : (kw58MixedSumLog 0 1 2 (p.R - δ) W').im < 2 * Real.pi := by
        rw [kw58MixedSumLog_im 0 1 2 hR₁_pos W']
        have h1 : (((p.R - δ : ℝ) : ℂ) - W' 0).arg = ((p.R : ℂ) - (δ : ℂ) - W' 0).arg := by
          push_cast; rfl
        have h2 : (((p.R - δ : ℝ) : ℂ) - W' 1).arg = ((p.R : ℂ) - (δ : ℂ) - W' 1).arg := by
          push_cast; rfl
        rw [h1, h2]
        change ((p.R : ℂ) - (δ : ℂ) - W' 0).arg + ((p.R : ℂ) - (δ : ℂ) - W' 1).arg -
            cutArg (W' 2) < 2 * Real.pi
        have hd_eq : d₂ = d₀ + d₁ - (ppmHv p u).im := hf.2.2.2
        have hdrop := hδ_drop hδR
        dsimp only [r₀', r₁', d₀, d₁] at harg0_R1 harg1_R1 hd_eq hdrop
        rw [hcut2]
        linarith only [harg0_R1, harg1_R1, hd_eq, hdrop]
      exact (kw58R_lt_iff hW'_str hR₁_pos).mpr him_R1
    · have hR'_lt : kw58R W' < p.R := (kw58R_lt_iff hW'_str hR_pos).mpr him_at_R_lt
      have ha0_lt := kw58_arg_sub_strictAnti hinv.1 hR'_lt
      have ha1_lt := kw58_arg_sub_strictAnti hinv.2.1 hR'_lt
      rw [harg0_R] at ha0_lt
      rw [harg1_R] at ha1_lt
      have ha0_eq : kw58Ang0 W' = ((kw58R W' : ℂ) - W' 0).arg := rfl
      have ha1_eq : kw58Ang1 W' = ((kw58R W' : ℂ) - W' 1).arg := rfl
      linarith only [ha0_lt, ha1_lt, ha0_eq, ha1_eq]
    · have hR'_lt : kw58R W' < p.R := (kw58R_lt_iff hW'_str hR_pos).mpr him_at_R_lt
      have hRW'0 : (kw58R W' : ℂ) - W' 0 =
          -(((p.R - kw58R W' : ℝ) : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))) := by
        have h0 : W' 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := hf.1
        rw [h0]; push_cast; ring
      have hn0 : r₀' ≤ kw58Rad0 W' := by
        change r₀' ≤ ‖(kw58R W' : ℂ) - W' 0‖
        rw [hRW'0]
        exact norm_neg_add_cexp_neg_ge hd₀_pos hd₀_pi2 (sub_nonneg.mpr hR'_lt.le)
      have hexp := (ppmDisc_re_exp_bounds hp hu 0).1
      calc p.r₀ * Real.exp (-ppmC p * ppmBRe p)
          ≤ p.r₀ * Real.exp (ppmAng0 p u).re :=
            mul_le_mul_of_nonneg_left hexp hp.hr₀_pos.le
        _ = r₀' := rfl
        _ ≤ kw58Rad0 W' := hn0
    · have hR'_lt : kw58R W' < p.R := (kw58R_lt_iff hW'_str hR_pos).mpr him_at_R_lt
      have hRW'1 : (kw58R W' : ℂ) - W' 1 =
          -(((p.R - kw58R W' : ℝ) : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))) := by
        have h1 : W' 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) := hf.2.1
        rw [h1]; push_cast; ring
      have hn1 : r₁' ≤ kw58Rad1 W' := by
        change r₁' ≤ ‖(kw58R W' : ℂ) - W' 1‖
        rw [hRW'1]
        exact norm_neg_add_cexp_neg_ge hd₁_pos hd₁_pi2 (sub_nonneg.mpr hR'_lt.le)
      have hexp := (ppmDisc_re_exp_bounds hp hu 0).2.2.1
      calc p.r₁ * Real.exp (-ppmC p * ppmBRe p)
          ≤ p.r₁ * Real.exp (ppmAng1 p u).re :=
            mul_le_mul_of_nonneg_left hexp hp.hr₁_pos.le
        _ = r₁' := rfl
        _ ≤ kw58Rad1 W' := hn1
    · have hR'_lt : kw58R W' < p.R := (kw58R_lt_iff hW'_str hR_pos).mpr him_at_R_lt
      have hRW'0 : (kw58R W' : ℂ) - W' 0 =
          -(((p.R - kw58R W' : ℝ) : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))) := by
        have h0 : W' 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := hf.1
        rw [h0]; push_cast; ring
      have hn0_le : kw58Rad0 W' ≤ r₀' + (p.R - kw58R W') := by
        change ‖(kw58R W' : ℂ) - W' 0‖ ≤ r₀' + (p.R - kw58R W')
        rw [hRW'0]
        exact norm_neg_add_cexp_neg_le (sub_nonneg.mpr hR'_lt.le) hr₀'_pos.le
      have hexp := (ppmDisc_re_exp_bounds hp hu 0).2.1
      have hr0'_le : r₀' ≤ p.r₀ * Real.exp (ppmC p * ppmBRe p) :=
        mul_le_mul_of_nonneg_left hexp hp.hr₀_pos.le
      linarith only [hn0_le, hr0'_le]
    · have hR'_lt : kw58R W' < p.R := (kw58R_lt_iff hW'_str hR_pos).mpr him_at_R_lt
      have hRW'1 : (kw58R W' : ℂ) - W' 1 =
          -(((p.R - kw58R W' : ℝ) : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))) := by
        have h1 : W' 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) := hf.2.1
        rw [h1]; push_cast; ring
      have hn1_le : kw58Rad1 W' ≤ r₁' + (p.R - kw58R W') := by
        change ‖(kw58R W' : ℂ) - W' 1‖ ≤ r₁' + (p.R - kw58R W')
        rw [hRW'1]
        exact norm_neg_add_cexp_neg_le (sub_nonneg.mpr hR'_lt.le) hr₁'_pos.le
      have hexp := (ppmDisc_re_exp_bounds hp hu 0).2.2.2.1
      have hr1'_le : r₁' ≤ p.r₁ * Real.exp (ppmC p * ppmBRe p) :=
        mul_le_mul_of_nonneg_left hexp hp.hr₁_pos.le
      linarith only [hn1_le, hr1'_le]
    · have hn2 : ‖W' 2‖ = r₂' := by
        have h2 : W' 2 = -(r₂' : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) := hf.2.2.1
        rw [h2, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr₂'_pos.le,
          Complex.norm_exp, show (-((d₂ : ℂ) * Complex.I)).re = 0 from by simp,
          Real.exp_zero, mul_one]
      have heb := ppmDisc_re_exp_bounds hp hu 0
      have hre2 : (ppmAng2 p u).re = (ppmAng0 p u).re + (ppmAng1 p u).re + (ppmHv p u).re := rfl
      rw [hn2]; dsimp [r₂']
      rw [hre2, Real.exp_add, Real.exp_add]
      have hsum_exp : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
            Real.exp (ppmHv p u).re ≤
          Real.exp ((2 * ppmC p + 2 * ppmCH p) * ppmBRe p) := by
        have h1 : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re ≤
            Real.exp (ppmC p * ppmBRe p) * Real.exp (ppmC p * ppmBRe p) :=
          mul_le_mul heb.2.1 heb.2.2.2.1 (Real.exp_pos (ppmAng1 p u).re).le
            (Real.exp_pos (ppmC p * ppmBRe p)).le
        have h2 : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
              Real.exp (ppmHv p u).re ≤
            Real.exp (ppmC p * ppmBRe p) * Real.exp (ppmC p * ppmBRe p) *
              Real.exp (2 * ppmCH p * ppmBRe p) :=
          mul_le_mul h1 heb.2.2.2.2.2.1 (Real.exp_pos (ppmHv p u).re).le
            (mul_pos (Real.exp_pos (ppmC p * ppmBRe p)) (Real.exp_pos (ppmC p * ppmBRe p))).le
        calc Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re * Real.exp (ppmHv p u).re
            ≤ Real.exp (ppmC p * ppmBRe p) * Real.exp (ppmC p * ppmBRe p) *
                Real.exp (2 * ppmCH p * ppmBRe p) := h2
          _ = Real.exp ((2 * ppmC p + 2 * ppmCH p) * ppmBRe p) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      exact mul_le_mul_of_nonneg_left hsum_exp hp.hr₂_pos.le
    · have hR'_lt : kw58R W' < p.R := (kw58R_lt_iff hW'_str hR_pos).mpr him_at_R_lt
      have hRW'0 : (kw58R W' : ℂ) - W' 0 =
          -(((p.R - kw58R W' : ℝ) : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))) := by
        have h0 : W' 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := hf.1
        rw [h0]; push_cast; ring
      have hRW'1 : (kw58R W' : ℂ) - W' 1 =
          -(((p.R - kw58R W' : ℝ) : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))) := by
        have h1 : W' 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) := hf.2.1
        rw [h1]; push_cast; ring
      have hn0 : r₀' ≤ kw58Rad0 W' := by
        change r₀' ≤ ‖(kw58R W' : ℂ) - W' 0‖; rw [hRW'0]
        exact norm_neg_add_cexp_neg_ge hd₀_pos hd₀_pi2 (sub_nonneg.mpr hR'_lt.le)
      have hn1 : r₁' ≤ kw58Rad1 W' := by
        change r₁' ≤ ‖(kw58R W' : ℂ) - W' 1‖; rw [hRW'1]
        exact norm_neg_add_cexp_neg_ge hd₁_pos hd₁_pi2 (sub_nonneg.mpr hR'_lt.le)
      have hn2 : ‖W' 2‖ = r₂' := by
        have h2 : W' 2 = -(r₂' : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) := hf.2.2.1
        rw [h2, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr₂'_pos.le,
          Complex.norm_exp, show (-((d₂ : ℂ) * Complex.I)).re = 0 from by simp,
          Real.exp_zero, mul_one]
      have hfac := (ppmDisc_re_exp_bounds hp hu 0).2.2.2.2.2.2
      rw [add_zero] at hfac
      dsimp [kw58Lam]
      have hden_pos : 0 < r₀' * r₁' := mul_pos hr₀'_pos hr₁'_pos
      have hnum_le : ‖W' 2‖ * kw58R W' ≤ r₂' * p.R := by
        rw [hn2]; exact mul_le_mul_of_nonneg_left hR'_lt.le hr₂'_pos.le
      have hlam_1 : ‖W' 2‖ * kw58R W' / (kw58Rad0 W' * kw58Rad1 W') ≤
          r₂' * p.R / (r₀' * r₁') :=
        div_le_div₀ (by positivity) hnum_le hden_pos
          (mul_le_mul hn0 hn1 hr₁'_pos.le (norm_nonneg _))
      have hlam_eq : r₂' * p.R / (r₀' * r₁') =
          (p.r₂ * p.R / (p.r₀ * p.r₁)) * Real.exp (ppmHv p u).re := by
        dsimp [r₀', r₁', r₂']
        rw [hfac]
        have he0 : Real.exp (ppmAng0 p u).re ≠ 0 := (Real.exp_pos _).ne'
        have he1 : Real.exp (ppmAng1 p u).re ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hp.hr₀_pos.ne', hp.hr₁_pos.ne', he0, he1]
      have hhv_le := (ppmDisc_re_exp_bounds hp hu 0).2.2.2.2.2.1
      rw [hlam_eq] at hlam_1
      exact le_trans hlam_1 (mul_le_mul_of_nonneg_left hhv_le
        (div_nonneg (mul_nonneg hp.hr₂_pos.le hR_pos.le) (mul_pos hp.hr₀_pos hp.hr₁_pos).le))

lemma ppmC_le_two_pi_sub_div_two {p : PPMDiscParams} (hp : PPMValid p) :
    ppmC p ≤ (2 * Real.pi - (p.a₀ + p.a₁)) / 2 := by
  have hov2 : 0 < 1 - 2 * p.ov := by linarith only [hp.hov_lt]
  have hdiff : ppmAHi0 p - ppmALo0 p =
      ((2 * Real.pi - (p.a₀ + p.a₁)) - (p.e₀ + p.e₁) * Real.pi) / (1 - 2 * p.ov) := by
    dsimp [ppmALo0, ppmASum, ppmAHi0, ppmAHi1]
    field_simp [hov2.ne']
    ring
  have hC_eq : ppmC p = (ppmAHi0 p - ppmALo0 p) / Real.pi := rfl
  have hE_pos : 0 < 2 * Real.pi - (p.a₀ + p.a₁) := by linarith [hp.ha₀_lt, hp.ha₁_lt]
  have hnum : (2 * Real.pi - (p.a₀ + p.a₁)) - (p.e₀ + p.e₁) * Real.pi ≤
      2 * Real.pi - (p.a₀ + p.a₁) := by
    nlinarith only [hp.he₀_pos, hp.he₁_pos, Real.pi_pos]
  have hden : 9 / 10 ≤ 1 - 2 * p.ov := by linarith only [hp.hov_lt]
  have hstep : (ppmAHi0 p - ppmALo0 p) / Real.pi ≤
      (2 * Real.pi - (p.a₀ + p.a₁)) / ((9 / 10 : ℝ) * Real.pi) := by
    rw [hdiff, div_div]
    exact div_le_div₀ hE_pos.le hnum (by positivity)
      (mul_le_mul_of_nonneg_right hden Real.pi_pos.le)
  have hden2 : (2 : ℝ) ≤ (9 / 10 : ℝ) * Real.pi := by linarith only [Real.pi_gt_three]
  rw [hC_eq]
  exact le_trans hstep (div_le_div_of_nonneg_left hE_pos.le (by norm_num) hden2)

private noncomputable def ppmStrictOV (W : Fin 3 → ℂ) : ℝ :=
  let a₀ := kw58Ang0 W
  let a₁ := kw58Ang1 W
  min (1 / 40 : ℝ) (min ((a₀ + a₁ - Real.pi) / (16 * Real.pi))
    ((9 / 40 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / (2 * Real.pi - (a₀ + a₁))))

private noncomputable def ppmStrictB (W : Fin 3 → ℂ) : ℝ :=
  12 + 2 * |Real.log (ppmStrictOV W / 10)|

private noncomputable def ppmStrictMB (W : Fin 3 → ℂ) (g_lam : ℝ) : ℝ :=
  1 + 100 * g_lam⁻¹ * (max (kw58Rad0 W) (kw58Rad1 W) ^ 2 * Real.exp (4 * ppmStrictB W) +
    ‖W 2‖ * max (kw58Rad0 W) (kw58Rad1 W) * Real.exp (6 * ppmStrictB W)) /
    (kw58Rad0 W * kw58Rad1 W)

private noncomputable def ppmStrictDelta (W : Fin 3 → ℂ) (g_lam : ℝ) : ℝ :=
  min (kw58Rad0 W) (kw58Rad1 W) * Real.exp (-ppmStrictB W) /
    (2 * Real.pi * (4 * Real.pi * ppmStrictMB W g_lam + 2))

private lemma ppmDisc_strict_window_branch {W : Fin 3 → ℂ}
    {p : PPMDiscParams} {u : ℂ} {t R r₀ r₁ r₂ a₀ a₁ ov B M_B T e₀ e₁ g g_lam δ : ℝ}
    (hvalp : PPMValid p) (hpR : p.R = R) (hR_def : R = kw58R W) (hR_pos : 0 < kw58R W)
    (hpr0 : p.r₀ = r₀) (hpr1 : p.r₁ = r₁) (hpr2 : p.r₂ = r₂)
    (hr0_def : r₀ = kw58Rad0 W) (hr1_def : r₁ = kw58Rad1 W) (hr2_def : r₂ = ‖W 2‖)
    (hr₀_pos : 0 < r₀) (hr₁_pos : 0 < r₁)
    (hpa0 : p.a₀ = a₀) (hpa1 : p.a₁ = a₁) (hpov : p.ov = ov)
    (hpe0 : p.e₀ = e₀) (hpe1 : p.e₁ = e₁) (hBp : ppmBRe p = B) (hB_def : B = ppmStrictB W)
    (hMB_def : M_B = ppmStrictMB W g_lam) (ha₀ : a₀ ∈ Set.Ioo 0 Real.pi)
    (ha₁ : a₁ ∈ Set.Ioo 0 Real.pi) (hsub_pos : 0 < a₀ + a₁ - Real.pi)
    (hov_sum : 4 * ov * Real.pi < (a₀ + a₁ - Real.pi) / 2)
    (hMB_ge : 1 ≤ M_B) (hT_pos : 0 < T) (hT_sub' : T ≤ (a₀ + a₁ - Real.pi) / (48 * M_B))
    (hT_sub48 : T ≤ (a₀ + a₁ - Real.pi) / 48)
    (he₀_pos : 0 < e₀) (he₁_pos : 0 < e₁) (he_eq : (e₀ + e₁) * Real.pi = T / 2)
    (herr_lt_e : ppmErr p ≤ (e₀ + e₁) * Real.pi / 100) (hC_lt1 : ppmC p < 1)
    (herr_nn : 0 ≤ ppmErr p) (hhv_abs : |(ppmHv p u).im| ≤ 2 * (e₀ + e₁) * Real.pi)
    (hδ_le_of : ∀ x, x ≤ max e₀ e₁ * Real.pi + ppmC p * ppmErr p →
      x + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi)
    (h4e_half : 4 * (e₀ + e₁) * Real.pi ≤ 1 / 2)
    (hB_ang : |(ppmAng0 p u).re| ≤ B ∧ |(ppmAng1 p u).re| ≤ B ∧ |(ppmHv p u).re| ≤ B)
    (hg_g_pos : 0 < g) (hg_prod : p.r₂ * Real.exp (ppmHv p u).re * (p.R + 0) ≤ p.r₀ * p.r₁ - g)
    (hMB_prod : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₁ * Real.exp (6 * B) < M_B * g)
    (hMB_prod0 : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₀ * Real.exp (6 * B) < M_B * g)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ ppmStrictDelta W g_lam)
    (ht : t ∈ Set.Ico 0 1) (hu_eq : u = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))
    (hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1)
    (hp1 : ¬(6 * p.ov / 5 ≤ t ∧ t ≤ ppmFHi0 p - 6 * p.ov / 5))
    (hp2 : ¬(ppmFHi0 p + p.ov / 5 ≤ t ∧ t ≤ 1 - p.ov / 5)) :
    let W' := ppmDisc p u
    W' ∈ m5D1Domain3 ∨ W' ∈ O_ppm_eq ∨
      (W' ∈ O_ppm_strict ∧ kw58R W' < kw58R W ∧ (δ < kw58R W → kw58R W' < kw58R W - δ) ∧
        2 * Real.pi - (kw58Ang0 W' + kw58Ang1 W') < 4 * Real.pi * M_B * T ∧
        kw58Rad0 W * Real.exp (-ppmC p * ppmStrictB W) ≤ kw58Rad0 W' ∧
        kw58Rad1 W * Real.exp (-ppmC p * ppmStrictB W) ≤ kw58Rad1 W' ∧
        kw58Rad0 W' + kw58R W' ≤ kw58Rad0 W * Real.exp (ppmC p * ppmStrictB W) + kw58R W ∧
        kw58Rad1 W' + kw58R W' ≤ kw58Rad1 W * Real.exp (ppmC p * ppmStrictB W) + kw58R W ∧
        ‖W' 2‖ ≤ ‖W 2‖ * Real.exp ((2 * ppmC p + 2 * ppmCH p) * ppmStrictB W) ∧
        kw58Lam W' ≤ kw58Lam W * Real.exp (2 * ppmCH p * ppmStrictB W)) := by
  have hw := ppmDisc_window_bounds hvalp ht hp1 hp2
  change _ at hw
  dsimp only at hw
  rw [← hu_eq] at hw
  have hhv_lo : (1 / 2 : ℝ) * (e₀ + e₁) * Real.pi ≤ (ppmHv p u).im := by
    have hCH_eq : ppmCH p = (39 / 40 : ℝ) * (e₀ + e₁) := by dsimp [ppmCH]; rw [hpe0, hpe1]
    have hnn : 0 ≤ (e₀ + e₁) * Real.pi := by positivity
    have hw1 : (3 / 4 : ℝ) * ppmCH p * Real.pi ≤ (ppmHv p u).im := hw.1
    rw [hCH_eq] at hw1
    linarith only [hw1, hnn]
  have hhv_pos : 0 < (ppmHv p u).im := by
    have : 0 < (1 / 2 : ℝ) * (e₀ + e₁) * Real.pi := by positivity
    linarith only [this, hhv_lo]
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
  obtain ⟨cut, hcut_def⟩ : ∃ cut : ℝ, cut = 4 * Real.pi * M_B * (e₀ + e₁) * Real.pi := ⟨_, rfl⟩
  have hcut_eq_T : cut = 2 * Real.pi * M_B * T := by
    rw [hcut_def, mul_assoc (4 * Real.pi * M_B), he_eq]; ring
  have hcut_sub : cut ≤ (a₀ + a₁ - Real.pi) / 4 := by
    have h2 : M_B * T ≤ (a₀ + a₁ - Real.pi) / 48 := by
      calc M_B * T ≤ M_B * ((a₀ + a₁ - Real.pi) / (48 * M_B)) := by gcongr
        _ = (a₀ + a₁ - Real.pi) / 48 := by
          field_simp [(by linarith only [hMB_ge] : (0 : ℝ) < M_B).ne']
    rw [hcut_eq_T, show 2 * Real.pi * M_B * T = 2 * Real.pi * (M_B * T) from by ring]
    calc 2 * Real.pi * (M_B * T) ≤ 2 * Real.pi * ((a₀ + a₁ - Real.pi) / 48) := by gcongr
      _ ≤ 2 * 4 * ((a₀ + a₁ - Real.pi) / 48) := by gcongr; linarith only [Real.pi_lt_four]
      _ = (a₀ + a₁ - Real.pi) / 6 := by ring
      _ ≤ (a₀ + a₁ - Real.pi) / 4 := by gcongr; norm_num
  have hcut_pi4 : cut ≤ Real.pi / 4 := by
    have hsub_lt : a₀ + a₁ - Real.pi < Real.pi := by linarith only [ha₀.2, ha₁.2]
    linarith only [hcut_sub, hsub_lt]
  have hwin_both : ∀ hd0_pi4 : Real.pi - (ppmAng0 p u).im ≤ Real.pi / 4,
      ∀ hd1_pi4 : Real.pi - (ppmAng1 p u).im ≤ Real.pi / 4,
      ∀ hsum_d : (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ≤
        (4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi,
      ppmDisc p u ∈ m5D1Domain3 ∨ ppmDisc p u ∈ O_ppm_eq ∨
        (ppmDisc p u ∈ O_ppm_strict ∧ kw58R (ppmDisc p u) < kw58R W ∧
          (δ < kw58R W → kw58R (ppmDisc p u) < kw58R W - δ) ∧
          2 * Real.pi - (kw58Ang0 (ppmDisc p u) + kw58Ang1 (ppmDisc p u)) <
            4 * Real.pi * M_B * T ∧
          kw58Rad0 W * Real.exp (-ppmC p * ppmStrictB W) ≤ kw58Rad0 (ppmDisc p u) ∧
          kw58Rad1 W * Real.exp (-ppmC p * ppmStrictB W) ≤ kw58Rad1 (ppmDisc p u) ∧
          kw58Rad0 (ppmDisc p u) + kw58R (ppmDisc p u) ≤
            kw58Rad0 W * Real.exp (ppmC p * ppmStrictB W) + kw58R W ∧
          kw58Rad1 (ppmDisc p u) + kw58R (ppmDisc p u) ≤
            kw58Rad1 W * Real.exp (ppmC p * ppmStrictB W) + kw58R W ∧
          ‖ppmDisc p u 2‖ ≤ ‖W 2‖ * Real.exp ((2 * ppmC p + 2 * ppmCH p) * ppmStrictB W) ∧
          kw58Lam (ppmDisc p u) ≤ kw58Lam W * Real.exp (2 * ppmCH p * ppmStrictB W)) := by
    intro hd0_pi4 hd1_pi4 hsum_d
    have hdrop : δ < p.R →
        (Real.pi / 2) * (δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
            (Real.pi - (ppmAng0 p u).im) +
          (Real.pi / 2) * (δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
            (Real.pi - (ppmAng1 p u).im) < (ppmHv p u).im := by
      intro _
      have hr0'_ge : r₀ * Real.exp (-B) ≤ p.r₀ * Real.exp (ppmAng0 p u).re := by
        rw [hpr0]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hB_ang.1).1) hr₀_pos.le
      have hr1'_ge : r₁ * Real.exp (-B) ≤ p.r₁ * Real.exp (ppmAng1 p u).re := by
        rw [hpr1]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp hB_ang.2.1).1) hr₁_pos.le
      have hrm_ge : min r₀ r₁ * Real.exp (-B) ≤
          min (p.r₀ * Real.exp (ppmAng0 p u).re) (p.r₁ * Real.exp (ppmAng1 p u).re) :=
        le_min
          (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le) hr0'_ge)
          (le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le) hr1'_ge)
      have hrm_pos : 0 < min r₀ r₁ * Real.exp (-B) := by
        have : 0 < min r₀ r₁ := lt_min hr₀_pos hr₁_pos
        positivity
      have hδ_le2 : δ ≤ min r₀ r₁ * Real.exp (-B) / (2 * Real.pi * (4 * Real.pi * M_B + 2)) := by
        dsimp [ppmStrictDelta] at hδ_le
        rwa [← hr0_def, ← hr1_def, ← hB_def, ← hMB_def] at hδ_le
      have hq0 : δ / (p.r₀ * Real.exp (ppmAng0 p u).re) ≤ δ / (min r₀ r₁ * Real.exp (-B)) :=
        div_le_div_of_nonneg_left hδ_nn hrm_pos (le_trans hrm_ge (min_le_left _ _))
      have hq1 : δ / (p.r₁ * Real.exp (ppmAng1 p u).re) ≤ δ / (min r₀ r₁ * Real.exp (-B)) :=
        div_le_div_of_nonneg_left hδ_nn hrm_pos (le_trans hrm_ge (min_le_right _ _))
      have hd0_nn : 0 ≤ Real.pi - (ppmAng0 p u).im := by
        linarith only [h0_cb.2, ppmAHi0_lt_pi hvalp]
      have hd1_nn : 0 ≤ Real.pi - (ppmAng1 p u).im := by
        linarith only [h1_cb.2, ppmAHi1_lt_pi hvalp]
      have hpi2_nn : 0 ≤ Real.pi / 2 := (half_pos Real.pi_pos).le
      have hδ_div : δ / (min r₀ r₁ * Real.exp (-B)) ≤
          1 / (2 * Real.pi * (4 * Real.pi * M_B + 2)) := by
        rw [div_le_iff₀ hrm_pos]
        calc δ ≤ min r₀ r₁ * Real.exp (-B) / (2 * Real.pi * (4 * Real.pi * M_B + 2)) := hδ_le2
          _ = 1 / (2 * Real.pi * (4 * Real.pi * M_B + 2)) * (min r₀ r₁ * Real.exp (-B)) := by ring
      have hlhs_le : (Real.pi / 2) * (δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
            (Real.pi - (ppmAng0 p u).im) +
          (Real.pi / 2) * (δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
            (Real.pi - (ppmAng1 p u).im) ≤
          (Real.pi / 2) * (δ / (min r₀ r₁ * Real.exp (-B))) *
            ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) := by
        calc (Real.pi / 2) * (δ / (p.r₀ * Real.exp (ppmAng0 p u).re)) *
              (Real.pi - (ppmAng0 p u).im) +
            (Real.pi / 2) * (δ / (p.r₁ * Real.exp (ppmAng1 p u).re)) *
              (Real.pi - (ppmAng1 p u).im)
            ≤ (Real.pi / 2) * (δ / (min r₀ r₁ * Real.exp (-B))) *
                (Real.pi - (ppmAng0 p u).im) +
              (Real.pi / 2) * (δ / (min r₀ r₁ * Real.exp (-B))) *
                (Real.pi - (ppmAng1 p u).im) :=
              add_le_add
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq0 hpi2_nn) hd0_nn)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hpi2_nn) hd1_nn)
          _ = (Real.pi / 2) * (δ / (min r₀ r₁ * Real.exp (-B))) *
                ((Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im)) := by ring
          _ ≤ (Real.pi / 2) * (δ / (min r₀ r₁ * Real.exp (-B))) *
                ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) :=
              mul_le_mul_of_nonneg_left hsum_d (mul_nonneg hpi2_nn (div_nonneg hδ_nn hrm_pos.le))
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
      have hbound : (Real.pi / 2) * (δ / (min r₀ r₁ * Real.exp (-B))) *
            ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) ≤
          (Real.pi / 2) * (1 / (2 * Real.pi * (4 * Real.pi * M_B + 2))) *
            ((4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_div hpi2_nn) (by positivity)
      exact lt_of_le_of_lt (le_trans hlhs_le hbound) (lt_of_lt_of_le hfac_lt hhv_lo)
    have hstep := ppmDisc_strict_window_step hvalp (by rw [hpR, hR_def]; exact hR_pos) hu_cb
      hg_g_pos (by simpa only [add_zero] using hg_prod) hhv_pos hd0_pi4 hd1_pi4 hδ_nn hdrop
    rcases hstep with h1 | h2 | ⟨h3a, h3b, h3c, h3d, h3e, h3f, h3g, h3h, h3i, h3j⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ⟨h3a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      · rwa [hpR, hR_def] at h3b
      · intro hδR; rw [← hR_def, ← hpR] at hδR ⊢; exact h3c hδR
      · have hsum_lt : (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) <
            4 * Real.pi * M_B * T := by
          have h4T : (4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi =
              (2 * Real.pi * M_B + 1) * T := by
            rw [mul_assoc (4 * Real.pi * M_B + 2), he_eq]; ring
          have hlt : 2 * Real.pi * M_B + 1 < 4 * Real.pi * M_B := by
            nlinarith only [Real.pi_gt_three, hMB_ge]
          nlinarith only [hsum_d, h4T, hlt, hT_pos]
        exact lt_trans h3d hsum_lt
      · rwa [hpr0, hr0_def, hBp, hB_def] at h3e
      · rwa [hpr1, hr1_def, hBp, hB_def] at h3f
      · rwa [hpr0, hr0_def, hBp, hB_def, hpR, hR_def] at h3g
      · rwa [hpr1, hr1_def, hBp, hB_def, hpR, hR_def] at h3h
      · rwa [hpr2, hr2_def, hBp, hB_def] at h3i
      · have hlam_eq : p.r₂ * p.R / (p.r₀ * p.r₁) = kw58Lam W := by
          rw [hpr2, hr2_def, hpR, hR_def, hpr0, hr0_def, hpr1, hr1_def]; rfl
        rwa [hlam_eq, hBp, hB_def] at h3j
  rcases hw.2.1 with hd0_sm | hd1_sm
  · have hd₀_4e :
        Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi := by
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
            (M_B * g) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) :=
          mul_le_mul_of_nonneg_right hMB_prod.le h0
        have h2 : (M_B * g) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) < g * s_min := by
          rw [show (M_B * g) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) =
              g * ((Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) * M_B) from by ring]
          exact mul_lt_mul_of_pos_left hδ_s_MB hg_g_pos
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
      have hd1 := ppm_quadCrit_021_of_ratio hvalp hu_cb (le_refl 0) hg_g_pos hs_pos hB_ang hg_prod
        hd₁hv_pos hd₁hv_lt (le_trans hd₀_4e h4e_half) hδ_s hs_sin hcrit
      rw [neg_zero, leftShift3_zero] at hd1
      exact Or.inl hd1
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
      have hsum_d : (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ≤
          (4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi := by
        rw [hcut_def] at hd1_sm; linarith only [hd₀_le2, hd1_sm]
      exact hwin_both hd₀_pi4 hd₁_pi4 hsum_d
  · have hd₁_4e :
        Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi := by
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
            (M_B * g) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) :=
          mul_le_mul_of_nonneg_right hMB_prod0.le h0
        have h2 : (M_B * g) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) < g * s_min := by
          rw [show (M_B * g) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) =
              g * ((Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) * M_B) from by ring]
          exact mul_lt_mul_of_pos_left hδ_s_MB hg_g_pos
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
      have hd1 := ppm_quadCrit_120_of_ratio hvalp hu_cb (le_refl 0) hg_g_pos hs_pos hB_ang hg_prod
        hd₀hv_pos hd₀hv_lt (le_trans hd₁_4e h4e_half) hδ_s hs_sin hcrit
      rw [neg_zero, leftShift3_zero] at hd1
      exact Or.inl hd1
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
      have hsum_d : (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ≤
          (4 * Real.pi * M_B + 2) * (e₀ + e₁) * Real.pi := by
        rw [hcut_def] at hd0_sm; linarith only [hd₁_le2, hd0_sm]
      exact hwin_both hd₀_pi4 hd₁_pi4 hsum_d

private lemma exists_ppmDisc_strict_with_T {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict)
    {g_lam T δ : ℝ} (hg_pos : 0 < g_lam) (hg_le : g_lam ≤ 1 - kw58Lam W) (hg_le1 : g_lam ≤ 1)
    (hT_pos : 0 < T) (hT_0 : T ≤ Real.pi - kw58Ang0 W) (hT_1 : T ≤ Real.pi - kw58Ang1 W)
    (hT_14 : T ≤ 1 / 4)
    (hT_E : T ≤ (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) / (48 * ppmStrictMB W g_lam))
    (hT_S : T ≤ (kw58Ang0 W + kw58Ang1 W - Real.pi) / (48 * ppmStrictMB W g_lam))
    (hTB_lam : T * ppmStrictB W ≤ g_lam * Real.pi / 4)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ ppmStrictDelta W g_lam) :
    ∃ p : PPMDiscParams, PPMValid p ∧ ppmDisc p 0 = W ∧
      p.R = kw58R W ∧ p.r₀ = kw58Rad0 W ∧ p.r₁ = kw58Rad1 W ∧ p.r₂ = ‖W 2‖ ∧
      p.a₀ = kw58Ang0 W ∧ p.a₁ = kw58Ang1 W ∧
      p.e₀ = T / (4 * Real.pi) ∧ p.e₁ = T / (4 * Real.pi) ∧
      ppmBRe p = ppmStrictB W ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) 1,
        let W' := ppmDisc p u
        W' ∈ m5D1Domain3 ∨ W' ∈ O_ppm_eq ∨
          (W' ∈ O_ppm_strict ∧ kw58R W' < kw58R W ∧ (δ < kw58R W → kw58R W' < kw58R W - δ) ∧
            2 * Real.pi - (kw58Ang0 W' + kw58Ang1 W') <
              4 * Real.pi * ppmStrictMB W g_lam * T ∧
            kw58Rad0 W * Real.exp (-ppmC p * ppmStrictB W) ≤ kw58Rad0 W' ∧
            kw58Rad1 W * Real.exp (-ppmC p * ppmStrictB W) ≤ kw58Rad1 W' ∧
            kw58Rad0 W' + kw58R W' ≤
              kw58Rad0 W * Real.exp (ppmC p * ppmStrictB W) + kw58R W ∧
            kw58Rad1 W' + kw58R W' ≤
              kw58Rad1 W * Real.exp (ppmC p * ppmStrictB W) + kw58R W ∧
            ‖W' 2‖ ≤ ‖W 2‖ * Real.exp ((2 * ppmC p + 2 * ppmCH p) * ppmStrictB W) ∧
            kw58Lam W' ≤ kw58Lam W * Real.exp (2 * ppmCH p * ppmStrictB W))) := by
  have hspec := kw58R_spec hW
  have hR_pos := hspec.1
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = kw58R W := ⟨_, rfl⟩
  obtain ⟨r₀, hr0_def⟩ : ∃ r₀ : ℝ, r₀ = kw58Rad0 W := ⟨_, rfl⟩
  obtain ⟨r₁, hr1_def⟩ : ∃ r₁ : ℝ, r₁ = kw58Rad1 W := ⟨_, rfl⟩
  obtain ⟨r₂, hr2_def⟩ : ∃ r₂ : ℝ, r₂ = ‖W 2‖ := ⟨_, rfl⟩
  obtain ⟨a₀, ha0_def⟩ : ∃ a₀ : ℝ, a₀ = kw58Ang0 W := ⟨_, rfl⟩
  obtain ⟨a₁, ha1_def⟩ : ∃ a₁ : ℝ, a₁ = kw58Ang1 W := ⟨_, rfl⟩
  obtain ⟨ov, hov_def⟩ : ∃ ov : ℝ, ov = ppmStrictOV W := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = ppmStrictB W := ⟨_, rfl⟩
  obtain ⟨M_B, hMB_def⟩ : ∃ M_B : ℝ, M_B = ppmStrictMB W g_lam := ⟨_, rfl⟩
  have h2_ne : W 2 ≠ 0 := fun h => by
    have := hW.1.2.2.2; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hr₀_pos : 0 < r₀ := by rw [hr0_def]; exact kw58Rad0_pos hW
  have hr₁_pos : 0 < r₁ := by rw [hr1_def]; exact kw58Rad1_pos hW
  have hr₂_pos : 0 < r₂ := by rw [hr2_def]; exact norm_pos_iff.mpr h2_ne
  have ha₀ : a₀ ∈ Set.Ioo 0 Real.pi := by rw [ha0_def]; exact kw58Ang0_mem_Ioo hW
  have ha₁ : a₁ ∈ Set.Ioo 0 Real.pi := by rw [ha1_def]; exact kw58Ang1_mem_Ioo hW
  have ha₂ : cutArg (W 2) ∈ Set.Ioo (-Real.pi) 0 := cutArg_neg_of_im_pos hW.1.2.2.2
  have ha_eq : cutArg (W 2) = a₀ + a₁ - 2 * Real.pi := by
    have him := hspec.2
    rw [kw58MixedSumLog_im 0 1 2 hR_pos W] at him
    have ha0_eq : ((kw58R W : ℂ) - W 0).arg = a₀ := by rw [ha0_def]; rfl
    have ha1_eq : ((kw58R W : ℂ) - W 1).arg = a₁ := by rw [ha1_def]; rfl
    rw [ha0_eq, ha1_eq] at him
    change a₀ + a₁ - cutArg (W 2) = 2 * Real.pi at him
    linarith only [him]
  have ha_sum : Real.pi < a₀ + a₁ := by linarith only [ha₂.1, ha_eq]
  have hsub_pos : 0 < a₀ + a₁ - Real.pi := sub_pos.mpr ha_sum
  obtain ⟨E, hE_def⟩ : ∃ E : ℝ, E = 2 * Real.pi - (a₀ + a₁) := ⟨_, rfl⟩
  have hE_pos : 0 < E := by rw [hE_def]; linarith only [ha₀.2, ha₁.2]
  have hlam := kw58Lam_mem_Ioo hW
  have hr2_le : r₂ * R ≤ r₀ * r₁ := by
    have h1 : kw58Lam W ≤ 1 := hlam.2.le
    rw [kw58Lam, ← hR_def, ← hr0_def, ← hr1_def, ← hr2_def] at h1
    exact (div_le_one (mul_pos hr₀_pos hr₁_pos)).mp h1
  have hov_eq : ov = min (1 / 40 : ℝ) (min ((a₀ + a₁ - Real.pi) / (16 * Real.pi))
      ((9 / 40 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / E)) := by
    rw [hov_def]; dsimp [ppmStrictOV]; rw [← ha0_def, ← ha1_def, ← hE_def]
  have hov_pos : 0 < ov := by
    rw [hov_eq]
    refine lt_min (by norm_num) (lt_min (div_pos hsub_pos (by positivity)) ?_)
    exact div_pos (mul_pos (by norm_num)
      (lt_min (by linarith only [ha₀.2]) (by linarith only [ha₁.2]))) hE_pos
  have hov_lt : ov < 1 / 20 := by
    rw [hov_eq]; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hov_sum : 4 * ov * Real.pi < (a₀ + a₁ - Real.pi) / 2 := by
    have h1 : ov ≤ (a₀ + a₁ - Real.pi) / (16 * Real.pi) := by
      rw [hov_eq]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : 4 * ov * Real.pi ≤ (a₀ + a₁ - Real.pi) / 4 := by
      calc 4 * ov * Real.pi ≤ 4 * ((a₀ + a₁ - Real.pi) / (16 * Real.pi)) * Real.pi := by gcongr
        _ = (a₀ + a₁ - Real.pi) / 4 := by field_simp [Real.pi_ne_zero]; ring
    linarith only [h2, hsub_pos]
  have hov_gap : 2 * ov ≤ (9 / 20 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) /
      (2 * Real.pi - (a₀ + a₁)) := by
    have h1 : ov ≤ (9 / 40 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / E := by
      rw [hov_eq]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    rw [← hE_def]
    calc 2 * ov ≤ 2 * ((9 / 40 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / E) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (9 / 20 : ℝ) * min (Real.pi - a₀) (Real.pi - a₁) / E := by ring
  have hB_eq : B = 12 + 2 * |Real.log (ov / 10)| := by
    rw [hB_def]; dsimp [ppmStrictB]; rw [← hov_def]
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  have hMB_eq : M_B = 1 + 100 * g_lam⁻¹ * (max r₀ r₁ ^ 2 * Real.exp (4 * B) +
      r₂ * max r₀ r₁ * Real.exp (6 * B)) / (r₀ * r₁) := by
    rw [hMB_def]; dsimp [ppmStrictMB]; rw [← hr0_def, ← hr1_def, ← hr2_def, ← hB_def]
  have hMB_ge : 1 ≤ M_B := by
    have hnn : 0 ≤ 100 * g_lam⁻¹ * (max r₀ r₁ ^ 2 * Real.exp (4 * B) +
        r₂ * max r₀ r₁ * Real.exp (6 * B)) / (r₀ * r₁) := by positivity
    rw [hMB_eq]; linarith only [hnn]
  obtain ⟨e₀, he0_def⟩ : ∃ e₀ : ℝ, e₀ = T / (4 * Real.pi) := ⟨_, rfl⟩
  obtain ⟨e₁, he1_def⟩ : ∃ e₁ : ℝ, e₁ = T / (4 * Real.pi) := ⟨_, rfl⟩
  have he₀_pos : 0 < e₀ := by rw [he0_def]; positivity
  have he₁_pos : 0 < e₁ := by rw [he1_def]; positivity
  have he_eq : (e₀ + e₁) * Real.pi = T / 2 := by
    rw [he0_def, he1_def]; field_simp [Real.pi_ne_zero]; ring
  have he_sum_small : e₀ + e₁ ≤ 1 / 8 := by
    have heq : e₀ + e₁ = T / (2 * Real.pi) := by rw [he0_def, he1_def]; ring
    rw [heq]
    calc T / (2 * Real.pi) ≤ (1 / 4 : ℝ) / (2 * Real.pi) := by gcongr
      _ ≤ (1 / 4 : ℝ) / 2 := by gcongr; linarith only [Real.pi_gt_three]
      _ = 1 / 8 := by norm_num
  have he₀_half : e₀ * Real.pi ≤ (Real.pi - a₀) / 2 := by
    have heq : e₀ * Real.pi = T / 4 := by rw [he0_def]; field_simp [Real.pi_ne_zero]
    rw [← ha0_def] at hT_0
    linarith only [hT_0, heq, ha₀.2]
  have he₁_half : e₁ * Real.pi ≤ (Real.pi - a₁) / 2 := by
    have heq : e₁ * Real.pi = T / 4 := by rw [he1_def]; field_simp [Real.pi_ne_zero]
    rw [← ha1_def] at hT_1
    linarith only [hT_1, heq, ha₁.2]
  obtain ⟨ρ, K, hval, herr_tight⟩ := exists_ppmValid_of_e0_e1 (R := R)
    (by rw [hR_def]; exact hR_pos.le) hr₀_pos hr₁_pos hr₂_pos hr2_le
    ha₀ ha₁ ha_sum hov_pos hov_lt hov_sum hov_gap
    he₀_pos he₁_pos he_sum_small he₀_half he₁_half
  obtain ⟨p, hvalp, herr_tightp, hpR, hpr0, hpr1, hpr2, hpa0, hpa1, hpov, hpe0, hpe1, hBp⟩ :
      ∃ p : PPMDiscParams, PPMValid p ∧
        ppmErr p ≤ min (e₀ * Real.pi / 100) (e₁ * Real.pi / 100) ∧
        p.R = R ∧ p.r₀ = r₀ ∧ p.r₁ = r₁ ∧ p.r₂ = r₂ ∧ p.a₀ = a₀ ∧ p.a₁ = a₁ ∧
        p.ov = ov ∧ p.e₀ = e₀ ∧ p.e₁ = e₁ ∧ ppmBRe p = B :=
    ⟨⟨R, r₀, r₁, r₂, a₀, a₁, ov, e₀, e₁, ρ, ov / 10, K⟩, hval, herr_tight,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp [ppmBRe]; rw [hB_eq]⟩
  have hp_zero : ppmDisc p 0 = W := by
    rw [ppmDisc_zero hvalp]
    ext k
    fin_cases k
    · have hpol := Complex.norm_mul_exp_arg_mul_I ((R : ℂ) - W 0)
      have h0 : ‖(R : ℂ) - W 0‖ = r₀ := by rw [hR_def, hr0_def]; rfl
      have ha : ((R : ℂ) - W 0).arg = a₀ := by rw [hR_def, ha0_def]; rfl
      rw [h0, ha] at hpol
      dsimp; rw [hpR, hpr0, hpa0, show Complex.I * (a₀ : ℂ) = (a₀ : ℂ) * Complex.I from
        mul_comm _ _, hpol]
      ring
    · have hpol := Complex.norm_mul_exp_arg_mul_I ((R : ℂ) - W 1)
      have h1 : ‖(R : ℂ) - W 1‖ = r₁ := by rw [hR_def, hr1_def]; rfl
      have ha : ((R : ℂ) - W 1).arg = a₁ := by rw [hR_def, ha1_def]; rfl
      rw [h1, ha] at hpol
      dsimp; rw [hpR, hpr1, hpa1, show Complex.I * (a₁ : ℂ) = (a₁ : ℂ) * Complex.I from
        mul_comm _ _, hpol]
      ring
    · have hpol := Complex.norm_mul_exp_arg_mul_I (-W 2)
      have h2 : ‖-W 2‖ = r₂ := by rw [hr2_def]; exact norm_neg (W 2)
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
      dsimp; rw [hpr2, hpa0, hpa1,
        show Complex.I * ((a₀ : ℂ) + (a₁ : ℂ)) = ((a₀ + a₁ : ℝ) : ℂ) * Complex.I from by
          push_cast; ring]
      calc -(r₂ : ℂ) * Complex.exp (((a₀ + a₁ : ℝ) : ℂ) * Complex.I)
          = -((r₂ : ℂ) * Complex.exp (((a₀ + a₁ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = -(-W 2) := by rw [hpol]
        _ = W 2 := neg_neg _
  refine ⟨p, hvalp, hp_zero, hpR.trans hR_def, hpr0.trans hr0_def, hpr1.trans hr1_def,
    hpr2.trans hr2_def, hpa0.trans ha0_def, hpa1.trans ha1_def, hpe0.trans he0_def,
    hpe1.trans he1_def, hBp.trans hB_def, fun u hu => ?_⟩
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
    rw [hBp] at hre
    exact ⟨le_trans hre.1 (mul_le_of_le_one_left hB_nn hC1.le),
      le_trans hre.2.1 (mul_le_of_le_one_left hB_nn hC1.le),
      le_trans hre.2.2 (mul_le_of_le_one_left hB_nn (by linarith only [hCH1]))⟩
  obtain ⟨g, hg_def⟩ : ∃ g : ℝ, g = g_lam / 2 * (r₀ * r₁) := ⟨_, rfl⟩
  have hg_g_pos : 0 < g := by rw [hg_def]; positivity
  have hg_prod : p.r₂ * Real.exp (ppmHv p u).re * (p.R + 0) ≤ p.r₀ * p.r₁ - g := by
    rw [add_zero, hpR, hpr2, hpr0, hpr1]
    have hexp_bound : Real.exp (ppmHv p u).re ≤ 1 + g_lam / 2 := by
      have hre := ppmAng_re_abs_le hvalp hu_cb
      have hhv_le : (ppmHv p u).re ≤ 2 * ppmCH p * B := by
        rw [hBp] at hre; exact (abs_le.mp hre.2.2).2
      have hch_le : 2 * ppmCH p * B ≤ g_lam / 4 := by
        have hch : ppmCH p = (39 / 40 : ℝ) * (e₀ + e₁) := by dsimp [ppmCH]; rw [hpe0, hpe1]
        have heB : (e₀ + e₁) * B ≤ g_lam / 8 := by
          have h2 : T * B ≤ g_lam * Real.pi / 4 := by rwa [hB_def]
          have h3 : 2 * (e₀ + e₁) * B = (T * B) / Real.pi := by
            rw [he0_def, he1_def]; field_simp [Real.pi_ne_zero]; ring
          have h4 : (T * B) / Real.pi ≤ g_lam / 4 := by
            rw [div_le_iff₀ Real.pi_pos]
            linarith only [h2]
          linarith only [h3, h4]
        have hBnn : 0 ≤ B := hB_pos.le
        have he_nn : 0 ≤ e₀ + e₁ := by positivity
        nlinarith only [hch, heB, hBnn, he_nn]
      have hch_12 : 2 * ppmCH p * B ≤ 1 / 2 := by linarith only [hch_le, hg_le1]
      rcases le_or_gt (ppmHv p u).re 0 with hneg | hpos
      · have hexp1 : Real.exp (ppmHv p u).re ≤ 1 := Real.exp_le_one_iff.mpr hneg
        linarith only [hexp1, hg_pos]
      · exact le_trans (real_exp_le_one_add_two_mul hpos.le (le_trans hhv_le hch_12))
          (by linarith only [hhv_le, hch_le])
    have hr2R_le : r₂ * R ≤ (1 - g_lam) * (r₀ * r₁) := by
      have h1 : kw58Lam W ≤ 1 - g_lam := by linarith only [hg_le]
      rw [kw58Lam, ← hR_def, ← hr0_def, ← hr1_def, ← hr2_def] at h1
      exact (div_le_iff₀ (mul_pos hr₀_pos hr₁_pos)).mp h1
    have hlam_prod : (1 - g_lam) * (1 + g_lam / 2) ≤ 1 - g_lam / 2 := by
      nlinarith only [sq_nonneg g_lam]
    have h1g_nn : 0 ≤ 1 - g_lam := by linarith only [hg_le1]
    calc r₂ * Real.exp (ppmHv p u).re * R
        = (r₂ * R) * Real.exp (ppmHv p u).re := by ring
      _ ≤ ((1 - g_lam) * (r₀ * r₁)) * (1 + g_lam / 2) :=
          mul_le_mul hr2R_le hexp_bound (Real.exp_pos _).le
            (mul_nonneg h1g_nn (mul_pos hr₀_pos hr₁_pos).le)
      _ = (1 - g_lam) * (1 + g_lam / 2) * (r₀ * r₁) := by ring
      _ ≤ (1 - g_lam / 2) * (r₀ * r₁) :=
          mul_le_mul_of_nonneg_right hlam_prod (mul_pos hr₀_pos hr₁_pos).le
      _ = r₀ * r₁ - g := by rw [hg_def]; ring
  have hT_E' : T ≤ E / (48 * M_B) := by
    rw [hE_def, hMB_def]
    simpa only [← ha0_def, ← ha1_def] using hT_E
  have hT_sub' : T ≤ (a₀ + a₁ - Real.pi) / (48 * M_B) := by
    rw [hMB_def]
    simpa only [← ha0_def, ← ha1_def] using hT_S
  have h48_pos : (0 : ℝ) < 48 := by norm_num
  have hT_E48 : T ≤ E / 48 :=
    le_trans hT_E' (div_le_div_of_nonneg_left hE_pos.le h48_pos (by linarith only [hMB_ge]))
  have hT_sub48 : T ≤ (a₀ + a₁ - Real.pi) / 48 :=
    le_trans hT_sub' (div_le_div_of_nonneg_left hsub_pos.le h48_pos (by linarith only [hMB_ge]))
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
    rw [mul_assoc 4, he_eq]; linarith only [hT_14]
  have hMB_prod : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₁ * Real.exp (6 * B) <
      M_B * g := by
    have hr1_le : r₁ ≤ max r₀ r₁ := le_max_right _ _
    have h1 : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₁ * Real.exp (6 * B) ≤
        32 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B)) := by
      have hle : r₂ * r₁ * Real.exp (6 * B) ≤ r₂ * max r₀ r₁ * Real.exp (6 * B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1_le hr₂_pos.le)
          (Real.exp_pos _).le
      have hnn2 : 0 ≤ r₂ * r₁ * Real.exp (6 * B) := by positivity
      linarith only [hle, hnn2]
    have h2 : M_B * g = g +
        50 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B)) := by
      rw [hMB_eq, hg_def]
      field_simp [(mul_pos hr₀_pos hr₁_pos).ne', hg_g_pos.ne']
      ring
    have hnn : 0 ≤ max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B) := by
      positivity
    linarith only [h1, h2, hnn, hg_g_pos]
  have hMB_prod0 : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₀ * Real.exp (6 * B) <
      M_B * g := by
    have hr0_le : r₀ ≤ max r₀ r₁ := le_max_left _ _
    have h1 : 32 * max r₀ r₁ ^ 2 * Real.exp (4 * B) + 2 * r₂ * r₀ * Real.exp (6 * B) ≤
        32 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B)) := by
      have hle : r₂ * r₀ * Real.exp (6 * B) ≤ r₂ * max r₀ r₁ * Real.exp (6 * B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr0_le hr₂_pos.le)
          (Real.exp_pos _).le
      have hnn2 : 0 ≤ r₂ * r₀ * Real.exp (6 * B) := by positivity
      linarith only [hle, hnn2]
    have h2 : M_B * g = g +
        50 * (max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B)) := by
      rw [hMB_eq, hg_def]
      field_simp [(mul_pos hr₀_pos hr₁_pos).ne', hg_g_pos.ne']
      ring
    have hnn : 0 ≤ max r₀ r₁ ^ 2 * Real.exp (4 * B) + r₂ * max r₀ r₁ * Real.exp (6 * B) := by
      positivity
    linarith only [h1, h2, hnn, hg_g_pos]
  by_cases hp1 : 6 * p.ov / 5 ≤ t ∧ t ≤ ppmFHi0 p - 6 * p.ov / 5
  · have hb := ppmDisc_plateau1_bounds hvalp hp1.1 hp1.2
    change _ at hb
    dsimp only at hb
    rw [← hu_eq] at hb
    have hd₀_small : Real.pi - (ppmAng0 p u).im ≤ max e₀ e₁ * Real.pi + ppmC p * ppmErr p := by
      rw [← hpe0]; exact le_trans hb.1 (by gcongr; exact le_max_left _ _)
    have hδ_4e : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi :=
      hδ_le_of _ hd₀_small
    have hδ_le' : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im| ≤ 1 / 2 :=
      le_trans hδ_4e h4e_half
    have hd₁_lo : E / 4 ≤ Real.pi - (ppmAng1 p u).im := by
      have hce : ppmC p * ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
        simpa using mul_le_mul hC_lt1.le herr_lt_e herr_nn (by norm_num)
      have he0pi : e₀ * Real.pi ≤ T / 4 := by
        have : e₀ * Real.pi = T / 4 := by rw [he0_def]; field_simp [Real.pi_ne_zero]
        linarith only [this]
      have hep_E : (e₀ + e₁) * Real.pi ≤ E / 96 := by rw [he_eq]; linarith only [hT_E48]
      have hb21 : Real.pi - ppmALo1 p - ppmC p * ppmErr p ≤ Real.pi - (ppmAng1 p u).im := hb.2.1
      have hb4 := hb.2.2.2.2
      rw [hpa0, hpa1, ← hE_def, hpe0] at hb4
      linarith only [hb21, hb4, hce, he0pi, hT_E48, hep_E, hE_pos]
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
          · simpa [min_eq_left h] using hT_E'
          · simpa [min_eq_right h] using hT_sub'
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
          (M_B * g) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) :=
        mul_le_mul_of_nonneg_right hMB_prod.le h0
      have h2 : (M_B * g) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) < g * s_min := by
        rw [show (M_B * g) * (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) =
            g * ((Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im|) * M_B) from by ring]
        exact mul_lt_mul_of_pos_left hδ_s_MB hg_g_pos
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
    have hd1 := ppm_quadCrit_021_of_ratio hvalp hu_cb (le_refl 0) hg_g_pos hs_pos hB_ang hg_prod
      hd₁hv_pos hd₁hv_lt hδ_le' hδ_s hs_sin hcrit
    rw [neg_zero, leftShift3_zero] at hd1
    exact Or.inl hd1
  · by_cases hp2 : ppmFHi0 p + p.ov / 5 ≤ t ∧ t ≤ 1 - p.ov / 5
    · have hb := ppmDisc_plateau2_bounds hvalp hp2.1 hp2.2
      change _ at hb
      dsimp only at hb
      rw [← hu_eq] at hb
      have hd₁_small : Real.pi - (ppmAng1 p u).im ≤ max e₀ e₁ * Real.pi + ppmC p * ppmErr p := by
        rw [← hpe1]; exact le_trans hb.1 (by gcongr; exact le_max_right _ _)
      have hδ_4e : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| ≤ 4 * (e₀ + e₁) * Real.pi :=
        hδ_le_of _ hd₁_small
      have hδ_le' : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im| ≤ 1 / 2 :=
        le_trans hδ_4e h4e_half
      have hd₀_lo : E / 4 ≤ Real.pi - (ppmAng0 p u).im := by
        have hce : ppmC p * ppmErr p ≤ (e₀ + e₁) * Real.pi / 100 := by
          simpa using mul_le_mul hC_lt1.le herr_lt_e herr_nn (by norm_num)
        have he1pi : e₁ * Real.pi ≤ T / 4 := by
          have : e₁ * Real.pi = T / 4 := by rw [he1_def]; field_simp [Real.pi_ne_zero]
          linarith only [this]
        have hep_E : (e₀ + e₁) * Real.pi ≤ E / 96 := by rw [he_eq]; linarith only [hT_E48]
        have hb21 : Real.pi - ppmALo0 p - ppmC p * ppmErr p ≤ Real.pi - (ppmAng0 p u).im := hb.2.1
        have hb4 := hb.2.2.2.2
        rw [hpa0, hpa1, ← hE_def, hpe1] at hb4
        linarith only [hb21, hb4, hce, he1pi, hT_E48, hep_E, hE_pos]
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
            · simpa [min_eq_left h] using hT_E'
            · simpa [min_eq_right h] using hT_sub'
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
            (M_B * g) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) :=
          mul_le_mul_of_nonneg_right hMB_prod0.le h0
        have h2 : (M_B * g) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) < g * s_min := by
          rw [show (M_B * g) * (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) =
              g * ((Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im|) * M_B) from by ring]
          exact mul_lt_mul_of_pos_left hδ_s_MB hg_g_pos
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
      have hd1 := ppm_quadCrit_120_of_ratio hvalp hu_cb (le_refl 0) hg_g_pos hs_pos hB_ang hg_prod
        hd₀hv_pos hd₀hv_lt hδ_le' hδ_s hs_sin hcrit
      rw [neg_zero, leftShift3_zero] at hd1
      exact Or.inl hd1
    · rw [← hMB_def]
      exact ppmDisc_strict_window_branch (g_lam := g_lam) hvalp hpR hR_def hR_pos
        hpr0 hpr1 hpr2 hr0_def hr1_def hr2_def hr₀_pos hr₁_pos hpa0 hpa1 hpov hpe0 hpe1
        hBp hB_def hMB_def ha₀ ha₁ hsub_pos hov_sum hMB_ge hT_pos hT_sub' hT_sub48 he₀_pos
        he₁_pos he_eq herr_lt_e hC_lt1 herr_nn hhv_abs hδ_le_of h4e_half hB_ang hg_g_pos
        hg_prod hMB_prod hMB_prod0 hδ_nn hδ_le ht hu_eq hu_cb hp1 hp2

private noncomputable def ppmP1GLam (W : Fin 3 → ℂ) : ℝ :=
  min (1 / 2 : ℝ) (1 - kw58Lam W)

noncomputable def ppmP1M₀ (W : Fin 3 → ℂ) : ℝ :=
  let B := ppmStrictB W
  let g := ppmP1GLam W
  max 2 (max (1 / (kw58Rad0 W * Real.exp (-B)))
    (max (1 / (kw58Rad1 W * Real.exp (-B)))
      (max (kw58Rad0 W * Real.exp B + kw58R W)
        (max (kw58Rad1 W * Real.exp B + kw58R W) (2 / g)))))

noncomputable def ppmP1R₂₀ (W : Fin 3 → ℂ) : ℝ :=
  let B := ppmStrictB W
  max 1 (max (kw58R W) (‖W 2‖ * Real.exp (3 * B)))

lemma ppmP1M₀_ge_two (W : Fin 3 → ℂ) : 2 ≤ ppmP1M₀ W :=
  le_max_left _ _

lemma ppmP1R₂₀_ge_one (W : Fin 3 → ℂ) : 1 ≤ ppmP1R₂₀ W :=
  le_max_left _ _

lemma exists_ppmDisc_strict_phase1 {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : PPMDiscParams, PPMValid p ∧ ppmDisc p 0 = W ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) 1,
        let W' := ppmDisc p u
        W' ∈ m5D1Domain3 ∨ W' ∈ O_ppm_eq ∨
          (W' ∈ O_ppm_strict ∧ 2 * Real.pi - (kw58Ang0 W' + kw58Ang1 W') < δ ∧
            (ppmP1M₀ W)⁻¹ ≤ kw58Rad0 W' ∧ kw58Rad0 W' + kw58R W' ≤ ppmP1M₀ W ∧
            (ppmP1M₀ W)⁻¹ ≤ kw58Rad1 W' ∧ kw58Rad1 W' + kw58R W' ≤ ppmP1M₀ W ∧
            ‖W' 2‖ ≤ ppmP1R₂₀ W ∧ kw58R W' ≤ ppmP1R₂₀ W ∧
            (ppmP1M₀ W)⁻¹ ≤ 1 - kw58Lam W')) := by
  have hspec := kw58R_spec hW
  have hR_pos := hspec.1
  have hr0_pos := kw58Rad0_pos hW
  have hr1_pos := kw58Rad1_pos hW
  have ha0 := kw58Ang0_mem_Ioo hW
  have ha1 := kw58Ang1_mem_Ioo hW
  have ha2 := cutArg_neg_of_im_pos hW.1.2.2.2
  have ha_eq : cutArg (W 2) = kw58Ang0 W + kw58Ang1 W - 2 * Real.pi := by
    have him := hspec.2
    rw [kw58MixedSumLog_im 0 1 2 hR_pos W] at him
    change kw58Ang0 W + kw58Ang1 W - cutArg (W 2) = 2 * Real.pi at him
    linarith only [him]
  have hsub_pos : 0 < kw58Ang0 W + kw58Ang1 W - Real.pi := by linarith only [ha2.1, ha_eq]
  have hE_pos : 0 < 2 * Real.pi - (kw58Ang0 W + kw58Ang1 W) := by linarith only [ha0.2, ha1.2]
  have hlam := kw58Lam_mem_Ioo hW
  obtain ⟨g_lam, hg_def⟩ : ∃ g_lam : ℝ, g_lam = ppmP1GLam W := ⟨_, rfl⟩
  have hg_pos : 0 < g_lam := by
    rw [hg_def]; exact lt_min (by norm_num) (sub_pos.mpr hlam.2)
  have hg_le : g_lam ≤ 1 - kw58Lam W := by rw [hg_def]; exact min_le_right _ _
  have hg_le1 : g_lam ≤ 1 := by
    rw [hg_def]; exact le_trans (min_le_left _ _) (by norm_num)
  obtain ⟨ov, hov_def⟩ : ∃ ov : ℝ, ov = ppmStrictOV W := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = ppmStrictB W := ⟨_, rfl⟩
  have hB_ge : 12 ≤ B := by
    rw [hB_def]; dsimp [ppmStrictB]
    linarith only [abs_nonneg (Real.log (ppmStrictOV W / 10))]
  have hB_pos : 0 < B := by linarith only [hB_ge]
  obtain ⟨M_B, hMB_def⟩ : ∃ M_B : ℝ, M_B = ppmStrictMB W g_lam := ⟨_, rfl⟩
  have hMB_ge : 1 ≤ M_B := by
    rw [hMB_def]; dsimp [ppmStrictMB]
    have hnn : 0 ≤ 100 * g_lam⁻¹ * (max (kw58Rad0 W) (kw58Rad1 W) ^ 2 *
          Real.exp (4 * ppmStrictB W) +
        ‖W 2‖ * max (kw58Rad0 W) (kw58Rad1 W) * Real.exp (6 * ppmStrictB W)) /
        (kw58Rad0 W * kw58Rad1 W) := by positivity
    linarith only [hnn]
  have hMB_pos : 0 < M_B := by linarith only [hMB_ge]
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = min (min (Real.pi - kw58Ang0 W) (Real.pi - kw58Ang1 W))
      (min (1 / 4 : ℝ) (min ((2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) / (48 * M_B))
        (min ((kw58Ang0 W + kw58Ang1 W - Real.pi) / (48 * M_B))
          (min (g_lam * Real.pi / (4 * B)) (δ / (4 * Real.pi * M_B)))))) := ⟨_, rfl⟩
  have hT_pos : 0 < T := by
    rw [hT_def]
    refine lt_min (lt_min (sub_pos.mpr ha0.2) (sub_pos.mpr ha1.2))
      (lt_min (by norm_num) (lt_min (div_pos hE_pos (by positivity))
        (lt_min (div_pos hsub_pos (by positivity))
          (lt_min (div_pos (mul_pos hg_pos Real.pi_pos) (by positivity))
            (div_pos hδ (by positivity))))))
  have hT_0 : T ≤ Real.pi - kw58Ang0 W := by
    rw [hT_def]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hT_1 : T ≤ Real.pi - kw58Ang1 W := by
    rw [hT_def]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hT_14 : T ≤ 1 / 4 := by
    rw [hT_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hT_E : T ≤ (2 * Real.pi - (kw58Ang0 W + kw58Ang1 W)) / (48 * ppmStrictMB W g_lam) := by
    rw [← hMB_def, hT_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hT_S : T ≤ (kw58Ang0 W + kw58Ang1 W - Real.pi) / (48 * ppmStrictMB W g_lam) := by
    rw [← hMB_def, hT_def]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hTB_lam : T * ppmStrictB W ≤ g_lam * Real.pi / 4 := by
    have hT_le : T ≤ g_lam * Real.pi / (4 * B) := by
      rw [hT_def]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    rw [← hB_def]
    calc T * B ≤ (g_lam * Real.pi / (4 * B)) * B := by gcongr
      _ = g_lam * Real.pi / 4 := by field_simp [hB_pos.ne']
  have hT_δ : 4 * Real.pi * M_B * T ≤ δ := by
    have hT_le : T ≤ δ / (4 * Real.pi * M_B) := by
      rw [hT_def]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    have hden_pos : 0 < 4 * Real.pi * M_B := by positivity
    calc 4 * Real.pi * M_B * T ≤ 4 * Real.pi * M_B * (δ / (4 * Real.pi * M_B)) := by gcongr
      _ = δ := by field_simp [hden_pos.ne']
  obtain ⟨p, hvalp, hp0, hpR, hpr0, hpr1, hpr2, hpa0, hpa1, hpe0, hpe1, hBp, hsph⟩ :=
    exists_ppmDisc_strict_with_T hW hg_pos hg_le hg_le1 hT_pos hT_0 hT_1 hT_14 hT_E hT_S
      hTB_lam le_rfl (by
        dsimp [ppmStrictDelta]; rw [← hMB_def]
        exact div_nonneg (mul_nonneg (le_min hr0_pos.le hr1_pos.le) (Real.exp_pos _).le)
          (by positivity))
  refine ⟨p, hvalp, hp0, fun u hu => ?_⟩
  rcases hsph u hu with
      hD | heq | ⟨hstr, hR_lt, _, hE_lt, h0_lo, h1_lo, h0_hi, h1_hi, h2_hi, hlam_hi⟩
  · exact Or.inl hD
  · exact Or.inr (Or.inl heq)
  · rw [← hB_def] at h0_lo h1_lo h0_hi h1_hi h2_hi hlam_hi
    refine Or.inr (Or.inr ⟨hstr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [← hMB_def] at hE_lt; exact lt_of_lt_of_le hE_lt hT_δ
    · have hC_lt : ppmC p < 1 := ppmC_lt_one hvalp
      have hle_B : -B ≤ -ppmC p * B := by nlinarith only [hC_lt, hB_pos]
      have hexp_ge : Real.exp (-B) ≤ Real.exp (-ppmC p * B) := Real.exp_le_exp.mpr hle_B
      have hrad_ge : kw58Rad0 W * Real.exp (-B) ≤ kw58Rad0 (ppmDisc p u) :=
        le_trans (mul_le_mul_of_nonneg_left hexp_ge hr0_pos.le) h0_lo
      have hM_ge : 1 / (kw58Rad0 W * Real.exp (-B)) ≤ ppmP1M₀ W := by
        dsimp [ppmP1M₀]; rw [← hB_def]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      have hinv : (ppmP1M₀ W)⁻¹ ≤ kw58Rad0 W * Real.exp (-B) := by
        rw [← inv_inv (kw58Rad0 W * Real.exp (-B))]
        exact inv_anti₀ (by positivity) (by rwa [one_div] at hM_ge)
      exact le_trans hinv hrad_ge
    · have hC_lt : ppmC p < 1 := ppmC_lt_one hvalp
      have hCB : ppmC p * B ≤ B := by nlinarith only [hC_lt, hB_pos]
      have hexp_le : Real.exp (ppmC p * B) ≤ Real.exp B := Real.exp_le_exp.mpr hCB
      have hup : kw58Rad0 (ppmDisc p u) + kw58R (ppmDisc p u) ≤
          kw58Rad0 W * Real.exp B + kw58R W :=
        by linarith only [h0_hi, mul_le_mul_of_nonneg_left hexp_le hr0_pos.le]
      have hM_ge : kw58Rad0 W * Real.exp B + kw58R W ≤ ppmP1M₀ W := by
        dsimp [ppmP1M₀]; rw [← hB_def]
        exact le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      exact le_trans hup hM_ge
    · have hC_lt : ppmC p < 1 := ppmC_lt_one hvalp
      have hle_B : -B ≤ -ppmC p * B := by nlinarith only [hC_lt, hB_pos]
      have hexp_ge : Real.exp (-B) ≤ Real.exp (-ppmC p * B) := Real.exp_le_exp.mpr hle_B
      have hrad_ge : kw58Rad1 W * Real.exp (-B) ≤ kw58Rad1 (ppmDisc p u) :=
        le_trans (mul_le_mul_of_nonneg_left hexp_ge hr1_pos.le) h1_lo
      have hM_ge : 1 / (kw58Rad1 W * Real.exp (-B)) ≤ ppmP1M₀ W := by
        dsimp [ppmP1M₀]; rw [← hB_def]
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hinv : (ppmP1M₀ W)⁻¹ ≤ kw58Rad1 W * Real.exp (-B) := by
        rw [← inv_inv (kw58Rad1 W * Real.exp (-B))]
        exact inv_anti₀ (by positivity) (by rwa [one_div] at hM_ge)
      exact le_trans hinv hrad_ge
    · have hC_lt : ppmC p < 1 := ppmC_lt_one hvalp
      have hCB : ppmC p * B ≤ B := by nlinarith only [hC_lt, hB_pos]
      have hexp_le : Real.exp (ppmC p * B) ≤ Real.exp B := Real.exp_le_exp.mpr hCB
      have hup : kw58Rad1 (ppmDisc p u) + kw58R (ppmDisc p u) ≤
          kw58Rad1 W * Real.exp B + kw58R W :=
        by linarith only [h1_hi, mul_le_mul_of_nonneg_left hexp_le hr1_pos.le]
      have hM_ge : kw58Rad1 W * Real.exp B + kw58R W ≤ ppmP1M₀ W := by
        dsimp [ppmP1M₀]; rw [← hB_def]
        exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
          (le_max_of_le_right (le_max_left _ _))))
      exact le_trans hup hM_ge
    · have hC_lt : ppmC p < 1 := ppmC_lt_one hvalp
      have hCH_le : 2 * ppmCH p ≤ 1 := by
        have hch : ppmCH p = (39 / 40 : ℝ) * (T / (2 * Real.pi)) := by
          dsimp [ppmCH]; rw [hpe0, hpe1]; ring
        have hT2 : T / (2 * Real.pi) ≤ 1 / 4 := by
          have : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
          calc T / (2 * Real.pi) ≤ T / 1 := div_le_div_of_nonneg_left hT_pos.le zero_lt_one this
            _ = T := div_one _
            _ ≤ 1 / 4 := hT_14
        linarith only [hch, hT2]
      have h3B : (2 * ppmC p + 2 * ppmCH p) * B ≤ 3 * B := by nlinarith only [hC_lt, hCH_le, hB_pos]
      have hexp_le : Real.exp ((2 * ppmC p + 2 * ppmCH p) * B) ≤ Real.exp (3 * B) :=
        Real.exp_le_exp.mpr h3B
      have hup : ‖ppmDisc p u 2‖ ≤ ‖W 2‖ * Real.exp (3 * B) :=
        le_trans h2_hi (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
      have hR2_ge : ‖W 2‖ * Real.exp (3 * B) ≤ ppmP1R₂₀ W := by
        dsimp [ppmP1R₂₀]; rw [← hB_def]
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      exact le_trans hup hR2_ge
    · have hR2_ge : kw58R W ≤ ppmP1R₂₀ W := by
        dsimp [ppmP1R₂₀]
        exact le_trans (le_max_left _ _) (le_max_right _ _)
      exact le_trans hR_lt.le hR2_ge
    · have hch_le : 2 * ppmCH p * B ≤ g_lam / 4 := by
        have hch : 2 * ppmCH p = (39 / 40 : ℝ) * (T / Real.pi) := by
          dsimp [ppmCH]; rw [hpe0, hpe1]; field_simp [Real.pi_ne_zero]; ring
        have hTB : T * B ≤ g_lam * Real.pi / 4 := by rwa [hB_def]
        have h1 : (T / Real.pi) * B ≤ g_lam / 4 := by
          rw [show (T / Real.pi) * B = (T * B) / Real.pi from by ring, div_le_iff₀ Real.pi_pos]
          linarith only [hTB]
        have hch_eq : 2 * ppmCH p * B = (39 / 40 : ℝ) * ((T / Real.pi) * B) := by
          rw [hch]; ring
        linarith only [hch_eq, h1, hg_pos]
      have hch_nn : 0 ≤ 2 * ppmCH p * B := by
        have : 0 ≤ ppmCH p := by dsimp [ppmCH]; rw [hpe0, hpe1]; positivity
        positivity
      have hexp_le : Real.exp (2 * ppmCH p * B) ≤ 1 + g_lam / 2 :=
        le_trans (real_exp_le_one_add_two_mul hch_nn (by linarith only [hch_le, hg_le1]))
          (by linarith only [hch_le])
      have hlam_prod : (1 - g_lam) * (1 + g_lam / 2) ≤ 1 - g_lam / 2 := by
        nlinarith only [sq_nonneg g_lam]
      have hlam_up : kw58Lam (ppmDisc p u) ≤ 1 - g_lam / 2 := by
        calc kw58Lam (ppmDisc p u) ≤ kw58Lam W * Real.exp (2 * ppmCH p * B) := hlam_hi
          _ ≤ (1 - g_lam) * (1 + g_lam / 2) :=
              mul_le_mul (by linarith only [hg_le]) hexp_le (Real.exp_pos _).le
                (by linarith only [hg_le1])
          _ ≤ 1 - g_lam / 2 := hlam_prod
      have hM_ge : 2 / g_lam ≤ ppmP1M₀ W := by
        dsimp [ppmP1M₀]; rw [← hg_def]
        exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      have hinv : (ppmP1M₀ W)⁻¹ ≤ g_lam / 2 := by
        rw [show g_lam / 2 = (2 / g_lam)⁻¹ from by field_simp [hg_pos.ne']]
        exact inv_anti₀ (by positivity) hM_ge
      linarith only [hinv, hlam_up]

private lemma ppmDiscOff_entry0 (p : PPMDiscParams) (ε : ℝ) (u : ℂ) :
    ppmDiscOff p ε u 0 = ppmDisc p u 0 :=
  Matrix.cons_val_zero _ _

private lemma ppmDiscOff_entry1 (p : PPMDiscParams) (ε : ℝ) (u : ℂ) :
    ppmDiscOff p ε u 1 = ppmDisc p u 1 :=
  (Matrix.cons_val_one _ _).trans (Matrix.cons_val_zero _ _)

private lemma ppmDiscOff_entry2 (p : PPMDiscParams) (ε : ℝ) (u : ℂ) :
    ppmDiscOff p ε u 2 = ppmDisc p u 2 * Complex.exp (-((ε : ℂ) * Complex.I)) :=
  Matrix.cons_val_two _ _

private lemma ppmDiscOff_entry_forms (p : PPMDiscParams) (ε : ℝ) (u : ℂ) :
    let r₀' := p.r₀ * Real.exp (ppmAng0 p u).re
    let r₁' := p.r₁ * Real.exp (ppmAng1 p u).re
    let r₂' := p.r₂ * Real.exp (ppmAng2 p u).re
    let d₀ := Real.pi - (ppmAng0 p u).im
    let d₁ := Real.pi - (ppmAng1 p u).im
    let d₂ := 2 * Real.pi - ((ppmAng2 p u).im - ε)
    ppmDiscOff p ε u 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) ∧
    ppmDiscOff p ε u 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) ∧
    ppmDiscOff p ε u 2 = -(r₂' : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) ∧
    d₂ = d₀ + d₁ - ((ppmHv p u).im - ε) := by
  have hf := ppmDisc_entry_forms (p := p) u
  rw [ppmDiscOff_entry0, ppmDiscOff_entry1, ppmDiscOff_entry2]
  refine ⟨hf.1, hf.2.1, ?_, by linarith only [hf.2.2.2]⟩
  rw [hf.2.2.1, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma ppmDiscOff_im2_pos {p : PPMDiscParams} {ε : ℝ} (hp : PPMValid p)
    {u : ℂ} (h2_lo : Real.pi < (ppmAng2 p u).im - ε)
    (h2_hi : (ppmAng2 p u).im - ε < 2 * Real.pi) :
    0 < (ppmDiscOff p ε u 2).im := by
  have hf := ppmDiscOff_entry_forms p ε u
  set r₂' : ℝ := p.r₂ * Real.exp (ppmAng2 p u).re
  set d₂ : ℝ := 2 * Real.pi - ((ppmAng2 p u).im - ε)
  have hr₂'_pos : 0 < r₂' := mul_pos hp.hr₂_pos (Real.exp_pos _)
  have hd₂_pos : 0 < d₂ := sub_pos.mpr h2_hi
  have hd₂_lt : d₂ < Real.pi := by dsimp [d₂]; linarith only [h2_lo]
  have h2 : ppmDiscOff p ε u 2 = -(r₂' : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) := hf.2.2.1
  have him : (ppmDiscOff p ε u 2).im = r₂' * Real.sin d₂ := by
    rw [h2, cexp_neg_ofReal_mul_I,
      show -(r₂' : ℂ) * ((Real.cos d₂ : ℂ) - (Real.sin d₂ : ℂ) * Complex.I) =
        ((-r₂' * Real.cos d₂ : ℝ) : ℂ) + ((r₂' * Real.sin d₂ : ℝ) : ℂ) * Complex.I from by
          push_cast; ring,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [him]
  exact mul_pos hr₂'_pos (Real.sin_pos_of_pos_of_lt_pi hd₂_pos hd₂_lt)

private lemma quadCrit_021_of_exp_gap {R r₀' r₁' r₂' d₀ d₁ hv r₀_b r₁_b r₂_b B g s_min : ℝ}
    (hR : 0 ≤ R) (hr₀_b : 0 < r₀_b) (hr₁_b : 0 < r₁_b) (hr₂_b : 0 < r₂_b)
    (hr₂'_pos : 0 < r₂') (hg : 0 < g) (hs : 0 < s_min)
    (hr0_lo : r₀_b * Real.exp (-B) ≤ r₀') (hr0_hi : r₀' ≤ r₀_b * Real.exp B)
    (hr1_lo : r₁_b * Real.exp (-B) ≤ r₁') (hr1_hi : r₁' ≤ r₁_b * Real.exp B)
    (hr2_hi : r₂' ≤ r₂_b * Real.exp (3 * B))
    (hgap : Real.exp (-2 * B) * g ≤ r₀' * r₁' - r₂' * R)
    (hd₀_pos : 0 < d₀) (hd₁_pos : 0 < d₁) (hd₁_lt : d₁ < Real.pi)
    (hd₂_pos : 0 < d₀ + d₁ - hv) (hd₂_lt : d₀ + d₁ - hv < Real.pi)
    (hd₁hv_pos : 0 < d₁ - hv) (hd₁hv_lt : d₁ - hv < Real.pi)
    (hδ_le : d₀ + |hv| ≤ 1 / 2) (hδ_s : d₀ + |hv| ≤ s_min) (hs_sin : s_min ≤ Real.sin d₁)
    (hcrit_ratio :
      (32 * max r₀_b r₁_b ^ 2 * Real.exp (4 * B) + 2 * r₂_b * r₁_b * Real.exp (6 * B)) *
        (d₀ + |hv|) < g * s_min) :
    let A : ℂ := (R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))
    let B' : ℂ := -(r₂' : ℂ) * Complex.exp (-(((d₀ + d₁ - hv : ℝ) : ℂ) * Complex.I))
    let C : ℂ := (R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))
    A ≠ 0 ∧ B' ≠ 0 ∧ 0 < ((A + B' - C) / A).im ∧ quadCritVal A B' C < 0 := by
  have hr₀'_pos : 0 < r₀' := lt_of_lt_of_le (mul_pos hr₀_b (Real.exp_pos _)) hr0_lo
  have hr₁'_pos : 0 < r₁' := lt_of_lt_of_le (mul_pos hr₁_b (Real.exp_pos _)) hr1_lo
  have hprod : r₂' * R < r₀' * r₁' := by linarith [mul_pos (Real.exp_pos (-2 * B)) hg]
  let δ : ℝ := d₀ + |hv|
  have hsin_pos : 0 < Real.sin d₁ := lt_of_lt_of_le hs hs_sin
  have hδ_pos : 0 < δ := add_pos_of_pos_of_nonneg hd₀_pos (abs_nonneg _)
  have hsum_le : Real.sin d₁ + δ ≤ 2 * Real.sin d₁ := by linarith
  have hsin_hv_le : Real.sin (d₀ - hv) ≤ δ := by
    have habs : |Real.sin (d₀ - hv) - Real.sin 0| ≤ |d₀ - hv - 0| := abs_sin_sub_le (d₀ - hv) 0
    rw [Real.sin_zero, sub_zero, sub_zero] at habs
    have htr : |d₀ - hv| ≤ δ := by
      calc |d₀ - hv| ≤ |d₀| + |hv| := abs_sub _ _
        _ = δ := by rw [abs_of_pos hd₀_pos]
    exact le_trans (le_abs_self _) (le_trans habs htr)
  refine quadCrit_021_core hR hr₀'_pos hr₁'_pos hr₂'_pos hprod hd₀_pos hd₁_pos hd₁_lt
    hd₂_pos hd₂_lt hd₁hv_pos hd₁hv_lt hδ_le ?_
  have hr0_le : r₀' ≤ max r₀_b r₁_b * Real.exp B :=
    le_trans hr0_hi (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hr1_le : r₁' ≤ max r₀_b r₁_b * Real.exp B :=
    le_trans hr1_hi (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hrmax_sq : max r₀' r₁' ^ 2 ≤ max r₀_b r₁_b ^ 2 * Real.exp (2 * B) := by
    have h1 : max r₀' r₁' ≤ max r₀_b r₁_b * Real.exp B := max_le hr0_le hr1_le
    have hnn : 0 ≤ max r₀' r₁' := le_max_of_le_left hr₀'_pos.le
    have hsq := mul_le_mul h1 h1 hnn (mul_nonneg (le_max_of_le_left hr₀_b.le) (Real.exp_pos _).le)
    rw [← sq] at hsq
    have hrhs : max r₀_b r₁_b * Real.exp B * (max r₀_b r₁_b * Real.exp B) =
        max r₀_b r₁_b ^ 2 * Real.exp (2 * B) := by
      rw [show 2 * B = B + B from by ring, Real.exp_add]; ring
    linarith [hsq, hrhs]
  have ht1 : 16 * max r₀' r₁' ^ 2 * δ * (Real.sin d₁ + δ) ≤
      32 * max r₀_b r₁_b ^ 2 * Real.exp (2 * B) * δ * Real.sin d₁ :=
    calc 16 * max r₀' r₁' ^ 2 * δ * (Real.sin d₁ + δ)
        ≤ 16 * (max r₀_b r₁_b ^ 2 * Real.exp (2 * B)) * δ * (2 * Real.sin d₁) := by gcongr
      _ = 32 * max r₀_b r₁_b ^ 2 * Real.exp (2 * B) * δ * Real.sin d₁ := by ring
  have hr2r1 : r₂' * r₁' ≤ r₂_b * r₁_b * Real.exp (4 * B) := by
    calc r₂' * r₁' ≤ (r₂_b * Real.exp (3 * B)) * (r₁_b * Real.exp B) :=
          mul_le_mul hr2_hi hr1_hi hr₁'_pos.le (by positivity)
      _ = r₂_b * r₁_b * (Real.exp (3 * B) * Real.exp B) := by ring
      _ = r₂_b * r₁_b * Real.exp (4 * B) := by
          rw [← Real.exp_add, show 3 * B + B = 4 * B from by ring]
  have ht2 : max 0 (r₂' * (Real.sin d₁ + δ) * r₁' * Real.sin (d₀ - hv)) ≤
      2 * r₂_b * r₁_b * Real.exp (4 * B) * δ * Real.sin d₁ := by
    have hrhs_nn : 0 ≤ 2 * r₂_b * r₁_b * Real.exp (4 * B) * δ * Real.sin d₁ := by positivity
    refine max_le hrhs_nn ?_
    have hA_nn : 0 ≤ r₂' * (Real.sin d₁ + δ) * r₁' := by positivity
    rcases le_or_gt 0 (Real.sin (d₀ - hv)) with hsn | hsn
    · have h12 : r₂' * (Real.sin d₁ + δ) * r₁' ≤
          2 * (r₂_b * r₁_b * Real.exp (4 * B)) * Real.sin d₁ :=
        calc r₂' * (Real.sin d₁ + δ) * r₁' = (r₂' * r₁') * (Real.sin d₁ + δ) := by ring
          _ ≤ (r₂_b * r₁_b * Real.exp (4 * B)) * (2 * Real.sin d₁) :=
              mul_le_mul hr2r1 hsum_le (by linarith only [hsin_pos, hδ_pos]) (by positivity)
          _ = 2 * (r₂_b * r₁_b * Real.exp (4 * B)) * Real.sin d₁ := by ring
      calc r₂' * (Real.sin d₁ + δ) * r₁' * Real.sin (d₀ - hv)
          ≤ (2 * (r₂_b * r₁_b * Real.exp (4 * B)) * Real.sin d₁) * δ :=
            mul_le_mul h12 hsin_hv_le hsn (by positivity)
        _ = 2 * r₂_b * r₁_b * Real.exp (4 * B) * δ * Real.sin d₁ := by ring
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hA_nn hsn.le) hrhs_nn
  have hlhs_le : 16 * max r₀' r₁' ^ 2 * δ * (Real.sin d₁ + δ) +
        max 0 (r₂' * (Real.sin d₁ + δ) * r₁' * Real.sin (d₀ - hv)) ≤
      Real.exp (-2 * B) *
        ((32 * max r₀_b r₁_b ^ 2 * Real.exp (4 * B) + 2 * r₂_b * r₁_b * Real.exp (6 * B)) * δ) *
        Real.sin d₁ := by
    have he1 : Real.exp (-2 * B) * Real.exp (4 * B) = Real.exp (2 * B) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-2 * B) * Real.exp (6 * B) = Real.exp (4 * B) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq : Real.exp (-2 * B) *
        ((32 * max r₀_b r₁_b ^ 2 * Real.exp (4 * B) + 2 * r₂_b * r₁_b * Real.exp (6 * B)) * δ) *
        Real.sin d₁ =
        32 * max r₀_b r₁_b ^ 2 * (Real.exp (-2 * B) * Real.exp (4 * B)) * δ * Real.sin d₁ +
          2 * r₂_b * r₁_b * (Real.exp (-2 * B) * Real.exp (6 * B)) * δ * Real.sin d₁ := by ring
    rw [heq, he1, he2]
    linarith [ht1, ht2]
  have hstep : Real.exp (-2 * B) *
        ((32 * max r₀_b r₁_b ^ 2 * Real.exp (4 * B) + 2 * r₂_b * r₁_b * Real.exp (6 * B)) * δ) *
        Real.sin d₁ < Real.exp (-2 * B) * g * Real.sin d₁ ^ 2 := by
    have hlt1 : (32 * max r₀_b r₁_b ^ 2 * Real.exp (4 * B) + 2 * r₂_b * r₁_b * Real.exp (6 * B)) *
        δ < g * Real.sin d₁ :=
      lt_of_lt_of_le hcrit_ratio (mul_le_mul_of_nonneg_left hs_sin hg.le)
    have hlt2 := mul_lt_mul_of_pos_left hlt1 (Real.exp_pos (-2 * B))
    have hlt3 := mul_lt_mul_of_pos_right hlt2 hsin_pos
    linarith
  have hrhs_ge : Real.exp (-2 * B) * g * Real.sin d₁ ^ 2 ≤
      (r₀' * r₁' - r₂' * R) * Real.sin d₁ ^ 2 :=
    mul_le_mul_of_nonneg_right hgap (sq_nonneg _)
  exact lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hstep hrhs_ge)

lemma ppmDiscOff_quadCrit_021 {p : PPMDiscParams} {ε : ℝ} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) {B g s_min : ℝ}
    (hg_pos : 0 < g) (hs_pos : 0 < s_min)
    (hB_ang : |(ppmAng0 p u).re| ≤ B ∧ |(ppmAng1 p u).re| ≤ B ∧ |(ppmHv p u).re| ≤ B)
    (hg_prod : p.r₂ * Real.exp (ppmHv p u).re * p.R ≤ p.r₀ * p.r₁ - g)
    (h2_lo : Real.pi < (ppmAng2 p u).im - ε) (h2_hi : (ppmAng2 p u).im - ε < 2 * Real.pi)
    (hd₁hv_pos : 0 < Real.pi - (ppmAng1 p u).im - ((ppmHv p u).im - ε))
    (hd₁hv_lt : Real.pi - (ppmAng1 p u).im - ((ppmHv p u).im - ε) < Real.pi)
    (hδ_le : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε| ≤ 1 / 2)
    (hδ_s : Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε| ≤ s_min)
    (hs_sin : s_min ≤ Real.sin (Real.pi - (ppmAng1 p u).im))
    (hcrit_ratio :
      (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₁ * Real.exp (6 * B)) *
        (Real.pi - (ppmAng0 p u).im + |(ppmHv p u).im - ε|) < g * s_min) :
    ppmDiscOff p ε u ∈ m5D1Domain3 := by
  have hB0 := abs_le.mp hB_ang.1
  have hB1 := abs_le.mp hB_ang.2.1
  have hB2 := abs_le.mp hB_ang.2.2
  have hexp0_ge : p.r₀ * Real.exp (-B) ≤ p.r₀ * Real.exp (ppmAng0 p u).re :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB0.1) hp.hr₀_pos.le
  have hexp0_hi : p.r₀ * Real.exp (ppmAng0 p u).re ≤ p.r₀ * Real.exp B :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB0.2) hp.hr₀_pos.le
  have hexp1_ge : p.r₁ * Real.exp (-B) ≤ p.r₁ * Real.exp (ppmAng1 p u).re :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB1.1) hp.hr₁_pos.le
  have hexp1_hi : p.r₁ * Real.exp (ppmAng1 p u).re ≤ p.r₁ * Real.exp B :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB1.2) hp.hr₁_pos.le
  have hexp2_hi : p.r₂ * Real.exp (ppmAng2 p u).re ≤ p.r₂ * Real.exp (3 * B) := by
    have hre : (ppmAng2 p u).re = (ppmAng0 p u).re + (ppmAng1 p u).re + (ppmHv p u).re := rfl
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [hre]; linarith)) hp.hr₂_pos.le
  have hgap : Real.exp (-2 * B) * g ≤
      p.r₀ * Real.exp (ppmAng0 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re) -
        p.r₂ * Real.exp (ppmAng2 p u).re * p.R := by
    have hfac := (ppmDisc_re_exp_bounds hp hu 0).2.2.2.2.2.2
    rw [add_zero] at hfac
    have heq : p.r₀ * Real.exp (ppmAng0 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re) -
        p.r₂ * Real.exp (ppmAng2 p u).re * p.R =
        Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
          (p.r₀ * p.r₁ - p.r₂ * Real.exp (ppmHv p u).re * p.R) := by
      rw [hfac]; ring
    rw [heq]
    have he_ge : Real.exp (-2 * B) ≤ Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re := by
      rw [show -2 * B = -B + -B from by ring, Real.exp_add]
      exact mul_le_mul (Real.exp_le_exp.mpr hB0.1) (Real.exp_le_exp.mpr hB1.1)
        (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_le_mul he_ge (by linarith) hg_pos.le (by positivity)
  have h0_im := ppmAng0_im_mem_Ioo hp hu
  have h1_im := ppmAng1_im_mem_Ioo hp hu
  have hd₀_pos : 0 < Real.pi - (ppmAng0 p u).im := by linarith [h0_im.2, ppmAHi0_lt_pi hp]
  have hd₁_pos : 0 < Real.pi - (ppmAng1 p u).im := by linarith [h1_im.2, ppmAHi1_lt_pi hp]
  have hd₁_lt : Real.pi - (ppmAng1 p u).im < Real.pi := by linarith [h1_im.1, ppmALo1_pos hp]
  have hf := ppmDiscOff_entry_forms p ε u
  have hd₂_eq : 2 * Real.pi - ((ppmAng2 p u).im - ε) =
      (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) - ((ppmHv p u).im - ε) :=
    hf.2.2.2
  have hd₂_pos : 0 < (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) -
      ((ppmHv p u).im - ε) := by rw [← hd₂_eq]; exact sub_pos.mpr h2_hi
  have hd₂_lt : (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) -
      ((ppmHv p u).im - ε) < Real.pi := by rw [← hd₂_eq]; linarith only [h2_lo]
  have hcore := quadCrit_021_of_exp_gap hp.hR_nonneg hp.hr₀_pos hp.hr₁_pos hp.hr₂_pos
    (mul_pos hp.hr₂_pos (Real.exp_pos _)) hg_pos hs_pos hexp0_ge hexp0_hi hexp1_ge hexp1_hi
    hexp2_hi hgap hd₀_pos hd₁_pos hd₁_lt hd₂_pos hd₂_lt hd₁hv_pos hd₁hv_lt hδ_le hδ_s hs_sin
    hcrit_ratio
  obtain ⟨W, hW_eq⟩ : ∃ W : Fin 3 → ℂ, W = ppmDiscOff p ε u := ⟨_, rfl⟩
  rw [← hW_eq] at hf ⊢
  have hcut := ppmDisc_mem_invariantCutDomain3_closedBall hp hu
  have him0 : (W 0).im < 0 := by rw [hW_eq, ppmDiscOff_entry0]; exact hcut.1
  have him2 : 0 < (W 2).im := by rw [hW_eq]; exact ppmDiscOff_im2_pos hp h2_lo h2_hi
  have hperm0 : permInv3 (Equiv.swap 0 1) W 0 = W 0 := congrArg W (by decide)
  have hperm1 : permInv3 (Equiv.swap 0 1) W 1 = W 2 := congrArg W (by decide)
  have hperm2 : permInv3 (Equiv.swap 0 1) W 2 = W 1 := congrArg W (by decide)
  apply mem_m5D1Domain3_of_invariantPermutedTube3
  apply mem_invariantPermutedTube3_of_perm_quadCrit (Equiv.swap 0 1)
  · rw [hperm0]; exact him0
  · rw [hperm1]; exact him2
  · rw [hperm0, hperm1, hperm2, hf.1, hf.2.1, hf.2.2.1, hd₂_eq]; exact hcore.2.2.1
  · rw [hperm0, hperm1, hperm2, hf.1, hf.2.1, hf.2.2.1, hd₂_eq]; exact hcore.2.2.2

lemma ppmDiscOff_quadCrit_120 {p : PPMDiscParams} {ε : ℝ} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) {B g s_min : ℝ}
    (hg_pos : 0 < g) (hs_pos : 0 < s_min)
    (hB_ang : |(ppmAng0 p u).re| ≤ B ∧ |(ppmAng1 p u).re| ≤ B ∧ |(ppmHv p u).re| ≤ B)
    (hg_prod : p.r₂ * Real.exp (ppmHv p u).re * p.R ≤ p.r₀ * p.r₁ - g)
    (h2_lo : Real.pi < (ppmAng2 p u).im - ε) (h2_hi : (ppmAng2 p u).im - ε < 2 * Real.pi)
    (hd₀hv_pos : 0 < Real.pi - (ppmAng0 p u).im - ((ppmHv p u).im - ε))
    (hd₀hv_lt : Real.pi - (ppmAng0 p u).im - ((ppmHv p u).im - ε) < Real.pi)
    (hδ_le : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε| ≤ 1 / 2)
    (hδ_s : Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε| ≤ s_min)
    (hs_sin : s_min ≤ Real.sin (Real.pi - (ppmAng0 p u).im))
    (hcrit_ratio :
      (32 * max p.r₀ p.r₁ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₀ * Real.exp (6 * B)) *
        (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) < g * s_min) :
    ppmDiscOff p ε u ∈ m5D1Domain3 := by
  have hB0 := abs_le.mp hB_ang.1
  have hB1 := abs_le.mp hB_ang.2.1
  have hB2 := abs_le.mp hB_ang.2.2
  have hexp1_ge : p.r₁ * Real.exp (-B) ≤ p.r₁ * Real.exp (ppmAng1 p u).re :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB1.1) hp.hr₁_pos.le
  have hexp1_hi : p.r₁ * Real.exp (ppmAng1 p u).re ≤ p.r₁ * Real.exp B :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB1.2) hp.hr₁_pos.le
  have hexp0_ge : p.r₀ * Real.exp (-B) ≤ p.r₀ * Real.exp (ppmAng0 p u).re :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB0.1) hp.hr₀_pos.le
  have hexp0_hi : p.r₀ * Real.exp (ppmAng0 p u).re ≤ p.r₀ * Real.exp B :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB0.2) hp.hr₀_pos.le
  have hexp2_hi : p.r₂ * Real.exp (ppmAng2 p u).re ≤ p.r₂ * Real.exp (3 * B) := by
    have hre : (ppmAng2 p u).re = (ppmAng0 p u).re + (ppmAng1 p u).re + (ppmHv p u).re := rfl
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [hre]; linarith)) hp.hr₂_pos.le
  have hgap : Real.exp (-2 * B) * g ≤
      p.r₁ * Real.exp (ppmAng1 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re) -
        p.r₂ * Real.exp (ppmAng2 p u).re * p.R := by
    have hfac := (ppmDisc_re_exp_bounds hp hu 0).2.2.2.2.2.2
    rw [add_zero] at hfac
    have heq : p.r₁ * Real.exp (ppmAng1 p u).re * (p.r₀ * Real.exp (ppmAng0 p u).re) -
        p.r₂ * Real.exp (ppmAng2 p u).re * p.R =
        Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
          (p.r₀ * p.r₁ - p.r₂ * Real.exp (ppmHv p u).re * p.R) := by
      rw [hfac]; ring
    rw [heq]
    have he_ge : Real.exp (-2 * B) ≤ Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re := by
      rw [show -2 * B = -B + -B from by ring, Real.exp_add]
      exact mul_le_mul (Real.exp_le_exp.mpr hB0.1) (Real.exp_le_exp.mpr hB1.1)
        (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_le_mul he_ge (by linarith) hg_pos.le (by positivity)
  have h0_im := ppmAng0_im_mem_Ioo hp hu
  have h1_im := ppmAng1_im_mem_Ioo hp hu
  have hd₁_pos : 0 < Real.pi - (ppmAng1 p u).im := by linarith [h1_im.2, ppmAHi1_lt_pi hp]
  have hd₀_pos : 0 < Real.pi - (ppmAng0 p u).im := by linarith [h0_im.2, ppmAHi0_lt_pi hp]
  have hd₀_lt : Real.pi - (ppmAng0 p u).im < Real.pi := by linarith [h0_im.1, ppmALo0_pos hp]
  have hf := ppmDiscOff_entry_forms p ε u
  have hd₂_eq : 2 * Real.pi - ((ppmAng2 p u).im - ε) =
      (Real.pi - (ppmAng1 p u).im) + (Real.pi - (ppmAng0 p u).im) - ((ppmHv p u).im - ε) := by
    linarith [hf.2.2.2]
  have hd₂_pos : 0 < (Real.pi - (ppmAng1 p u).im) + (Real.pi - (ppmAng0 p u).im) -
      ((ppmHv p u).im - ε) := by rw [← hd₂_eq]; exact sub_pos.mpr h2_hi
  have hd₂_lt : (Real.pi - (ppmAng1 p u).im) + (Real.pi - (ppmAng0 p u).im) -
      ((ppmHv p u).im - ε) < Real.pi := by rw [← hd₂_eq]; linarith only [h2_lo]
  have hcrit' :
      (32 * max p.r₁ p.r₀ ^ 2 * Real.exp (4 * B) + 2 * p.r₂ * p.r₀ * Real.exp (6 * B)) *
        (Real.pi - (ppmAng1 p u).im + |(ppmHv p u).im - ε|) < g * s_min := by
    rwa [max_comm p.r₁ p.r₀]
  have hcore := quadCrit_021_of_exp_gap hp.hR_nonneg hp.hr₁_pos hp.hr₀_pos hp.hr₂_pos
    (mul_pos hp.hr₂_pos (Real.exp_pos _)) hg_pos hs_pos hexp1_ge hexp1_hi hexp0_ge hexp0_hi
    hexp2_hi hgap hd₁_pos hd₀_pos hd₀_lt hd₂_pos hd₂_lt hd₀hv_pos hd₀hv_lt hδ_le hδ_s hs_sin
    hcrit'
  obtain ⟨W, hW_eq⟩ : ∃ W : Fin 3 → ℂ, W = ppmDiscOff p ε u := ⟨_, rfl⟩
  rw [← hW_eq] at hf ⊢
  have hcut := ppmDisc_mem_invariantCutDomain3_closedBall hp hu
  have him1 : (W 1).im < 0 := by rw [hW_eq, ppmDiscOff_entry1]; exact hcut.2.1
  have him2 : 0 < (W 2).im := by rw [hW_eq]; exact ppmDiscOff_im2_pos hp h2_lo h2_hi
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hperm0 : permInv3 τ W 0 = W 1 := congrArg W (by decide)
  have hperm1 : permInv3 τ W 1 = W 2 := congrArg W (by decide)
  have hperm2 : permInv3 τ W 2 = W 0 := congrArg W (by decide)
  apply mem_m5D1Domain3_of_invariantPermutedTube3
  apply mem_invariantPermutedTube3_of_perm_quadCrit τ
  · rw [hperm0]; exact him1
  · rw [hperm1]; exact him2
  · rw [hperm0, hperm1, hperm2, hf.2.1, hf.1, hf.2.2.1, hd₂_eq]; exact hcore.2.2.1
  · rw [hperm0, hperm1, hperm2, hf.2.1, hf.1, hf.2.2.1, hd₂_eq]; exact hcore.2.2.2

lemma ppmDiscOff_strict_window_step {p : PPMDiscParams} {ε : ℝ} (hp : PPMValid p)
    (hR_pos : 0 < p.R) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) {g : ℝ}
    (hg_pos : 0 < g) (hg_prod : p.r₂ * Real.exp (ppmHv p u).re * p.R ≤ p.r₀ * p.r₁ - g)
    (hhv_pos : 0 < (ppmHv p u).im - ε)
    (h2_lo : Real.pi < (ppmAng2 p u).im - ε) (h2_hi : (ppmAng2 p u).im - ε < 2 * Real.pi)
    (hd0_pi4 : Real.pi - (ppmAng0 p u).im ≤ Real.pi / 4)
    (hd1_pi4 : Real.pi - (ppmAng1 p u).im ≤ Real.pi / 4) :
    let W' := ppmDiscOff p ε u
    W' ∈ m5D1Domain3 ∨ W' ∈ O_ppm_eq ∨
      (W' ∈ O_ppm_strict ∧ kw58R W' < p.R ∧
        2 * Real.pi - (kw58Ang0 W' + kw58Ang1 W') <
          (Real.pi - (ppmAng0 p u).im) + (Real.pi - (ppmAng1 p u).im) ∧
        p.r₀ * Real.exp (-ppmC p * ppmBRe p) ≤ kw58Rad0 W' ∧
        p.r₁ * Real.exp (-ppmC p * ppmBRe p) ≤ kw58Rad1 W' ∧
        kw58Rad0 W' + kw58R W' ≤ p.r₀ * Real.exp (ppmC p * ppmBRe p) + p.R ∧
        kw58Rad1 W' + kw58R W' ≤ p.r₁ * Real.exp (ppmC p * ppmBRe p) + p.R ∧
        ‖W' 2‖ ≤ p.r₂ * Real.exp ((2 * ppmC p + 2 * ppmCH p) * ppmBRe p) ∧
        kw58Lam W' ≤ (p.r₂ * p.R / (p.r₀ * p.r₁)) * Real.exp (2 * ppmCH p * ppmBRe p)) := by
  obtain ⟨W', hW'_eq⟩ : ∃ W' : Fin 3 → ℂ, W' = ppmDiscOff p ε u := ⟨_, rfl⟩
  rw [← hW'_eq]
  have hcut := ppmDisc_mem_invariantCutDomain3_closedBall hp hu
  have him0 : (W' 0).im < 0 := by rw [hW'_eq, ppmDiscOff_entry0]; exact hcut.1
  have him1 : (W' 1).im < 0 := by rw [hW'_eq, ppmDiscOff_entry1]; exact hcut.2.1
  have him2 : 0 < (W' 2).im := by rw [hW'_eq]; exact ppmDiscOff_im2_pos hp h2_lo h2_hi
  have hinv : W' ∈ invariantCutDomain3 := fun k ⟨him, _⟩ => by
    fin_cases k
    · exact him0.ne him
    · exact him1.ne him
    · exact him2.ne' him
  have h0_im := ppmAng0_im_mem_Ioo hp hu
  have h1_im := ppmAng1_im_mem_Ioo hp hu
  have ha0_Ioo : (ppmAng0 p u).im ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_trans (ppmALo0_pos hp) h0_im.1, lt_trans h0_im.2 (ppmAHi0_lt_pi hp)⟩
  have ha1_Ioo : (ppmAng1 p u).im ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_trans (ppmALo1_pos hp) h1_im.1, lt_trans h1_im.2 (ppmAHi1_lt_pi hp)⟩
  have hd₀_pos : 0 < Real.pi - (ppmAng0 p u).im := sub_pos.mpr ha0_Ioo.2
  have hd₁_pos : 0 < Real.pi - (ppmAng1 p u).im := sub_pos.mpr ha1_Ioo.2
  have hd₀_pi2 : Real.pi - (ppmAng0 p u).im ≤ Real.pi / 2 :=
    le_trans hd0_pi4 (by linarith only [Real.pi_pos])
  have hd₁_pi2 : Real.pi - (ppmAng1 p u).im ≤ Real.pi / 2 :=
    le_trans hd1_pi4 (by linarith only [Real.pi_pos])
  have hd₂_pos : 0 < 2 * Real.pi - ((ppmAng2 p u).im - ε) := sub_pos.mpr h2_hi
  have hd₂_lt : 2 * Real.pi - ((ppmAng2 p u).im - ε) < Real.pi := by linarith only [h2_lo]
  have hf := ppmDiscOff_entry_forms p ε u
  rw [← hW'_eq] at hf
  let r₀' := p.r₀ * Real.exp (ppmAng0 p u).re
  let r₁' := p.r₁ * Real.exp (ppmAng1 p u).re
  let r₂' := p.r₂ * Real.exp (ppmAng2 p u).re
  let d₀ := Real.pi - (ppmAng0 p u).im
  let d₁ := Real.pi - (ppmAng1 p u).im
  let d₂ := 2 * Real.pi - ((ppmAng2 p u).im - ε)
  have hr₀'_pos : 0 < r₀' := mul_pos hp.hr₀_pos (Real.exp_pos _)
  have hr₁'_pos : 0 < r₁' := mul_pos hp.hr₁_pos (Real.exp_pos _)
  have hr₂'_pos : 0 < r₂' := mul_pos hp.hr₂_pos (Real.exp_pos _)
  have hRW0 : (p.R : ℂ) - W' 0 = (r₀' : ℂ) * Complex.exp (((ppmAng0 p u).im : ℂ) * Complex.I) := by
    have h0 : W' 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := hf.1
    rw [h0]
    have hex : -Complex.exp (-((d₀ : ℂ) * Complex.I)) =
        Complex.exp (((ppmAng0 p u).im : ℂ) * Complex.I) := by
      dsimp [d₀]
      rw [show -(((Real.pi - (ppmAng0 p u).im : ℝ) : ℂ) * Complex.I) =
          (((ppmAng0 p u).im : ℂ) * Complex.I) + (-((Real.pi : ℂ) * Complex.I)) from by
            push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    calc (p.R : ℂ) - ((p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)))
        = (r₀' : ℂ) * (-Complex.exp (-((d₀ : ℂ) * Complex.I))) := by ring
      _ = (r₀' : ℂ) * Complex.exp (((ppmAng0 p u).im : ℂ) * Complex.I) := by rw [hex]
  have hRW1 : (p.R : ℂ) - W' 1 = (r₁' : ℂ) * Complex.exp (((ppmAng1 p u).im : ℂ) * Complex.I) := by
    have h1 : W' 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) := hf.2.1
    rw [h1]
    have hex : -Complex.exp (-((d₁ : ℂ) * Complex.I)) =
        Complex.exp (((ppmAng1 p u).im : ℂ) * Complex.I) := by
      dsimp [d₁]
      rw [show -(((Real.pi - (ppmAng1 p u).im : ℝ) : ℂ) * Complex.I) =
          (((ppmAng1 p u).im : ℂ) * Complex.I) + (-((Real.pi : ℂ) * Complex.I)) from by
            push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    calc (p.R : ℂ) - ((p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)))
        = (r₁' : ℂ) * (-Complex.exp (-((d₁ : ℂ) * Complex.I))) := by ring
      _ = (r₁' : ℂ) * Complex.exp (((ppmAng1 p u).im : ℂ) * Complex.I) := by rw [hex]
  have harg0_R : ((p.R : ℂ) - W' 0).arg = (ppmAng0 p u).im := by
    rw [hRW0, Complex.arg_mul (Complex.ofReal_ne_zero.mpr hr₀'_pos.ne') (Complex.exp_ne_zero _)
        (by rw [Complex.arg_ofReal_of_nonneg hr₀'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
              Complex.ofReal_cos, Complex.ofReal_sin,
              Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, ha0_Ioo.1], ha0_Ioo.2.le⟩]
            exact ⟨by linarith [Real.pi_pos, ha0_Ioo.1], ha0_Ioo.2.le⟩),
      Complex.arg_ofReal_of_nonneg hr₀'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, ha0_Ioo.1], ha0_Ioo.2.le⟩]
  have harg1_R : ((p.R : ℂ) - W' 1).arg = (ppmAng1 p u).im := by
    rw [hRW1, Complex.arg_mul (Complex.ofReal_ne_zero.mpr hr₁'_pos.ne') (Complex.exp_ne_zero _)
        (by rw [Complex.arg_ofReal_of_nonneg hr₁'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
              Complex.ofReal_cos, Complex.ofReal_sin,
              Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, ha1_Ioo.1], ha1_Ioo.2.le⟩]
            exact ⟨by linarith [Real.pi_pos, ha1_Ioo.1], ha1_Ioo.2.le⟩),
      Complex.arg_ofReal_of_nonneg hr₁'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, ha1_Ioo.1], ha1_Ioo.2.le⟩]
  have hcut2 : cutArg (W' 2) = -d₂ := by
    change (-W' 2).arg = -d₂
    have hW2 : -(W' 2) = (r₂' : ℂ) * Complex.exp (((-d₂ : ℝ) : ℂ) * Complex.I) := by
      have h2 : W' 2 = -(r₂' : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) := hf.2.2.1
      rw [h2]; push_cast; ring_nf
    rw [hW2, Complex.arg_mul (Complex.ofReal_ne_zero.mpr hr₂'_pos.ne') (Complex.exp_ne_zero _)
        (by rw [Complex.arg_ofReal_of_nonneg hr₂'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
              Complex.ofReal_cos, Complex.ofReal_sin,
              Complex.arg_cos_add_sin_mul_I
                ⟨by linarith [hd₂_lt], by linarith [Real.pi_pos, hd₂_pos]⟩]
            exact ⟨by linarith [hd₂_lt], by linarith [Real.pi_pos, hd₂_pos]⟩),
      Complex.arg_ofReal_of_nonneg hr₂'_pos.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [hd₂_lt], by linarith [Real.pi_pos, hd₂_pos]⟩]
  have him_at_R : (kw58MixedSumLog 0 1 2 p.R W').im = 2 * Real.pi - ((ppmHv p u).im - ε) := by
    rw [kw58MixedSumLog_im 0 1 2 hR_pos W', harg0_R, harg1_R]
    change (ppmAng0 p u).im + (ppmAng1 p u).im - cutArg (W' 2) = _
    rw [hcut2]
    have hd_eq : d₂ = d₀ + d₁ - ((ppmHv p u).im - ε) := hf.2.2.2
    dsimp [d₀, d₁] at hd_eq
    linarith only [hd_eq]
  have him_at_R_lt : (kw58MixedSumLog 0 1 2 p.R W').im < 2 * Real.pi := by
    rw [him_at_R]; linarith only [hhv_pos]
  have hn2 : ‖W' 2‖ = r₂' := by
    have h2 : W' 2 = -(r₂' : ℂ) * Complex.exp (-((d₂ : ℂ) * Complex.I)) := hf.2.2.1
    rw [h2, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr₂'_pos.le,
      Complex.norm_exp, show (-((d₂ : ℂ) * Complex.I)).re = 0 from by simp,
      Real.exp_zero, mul_one]
  have hW'_kw : W' ∈ O_ppm_KW58 := by
    refine ⟨mem_kw58ExplicitSet3_of_O_ppm hinv him0 him1 him2 (fun R' hR' him' => ?_),
      him0, him1, him2⟩
    have hR'_lt : R' < p.R := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · linarith only [him', him_at_R_lt]
      · have hanti := kw58MixedSumLog_im_strictAnti him0 him1 hR_pos hgt
        linarith only [him', him_at_R_lt, hanti]
    have hc_pos : 0 ≤ p.R - R' := sub_nonneg.mpr hR'_lt.le
    have hRW'0 : (R' : ℂ) - W' 0 =
        -(((p.R - R' : ℝ) : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))) := by
      have h0 : W' 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := hf.1
      rw [h0]; push_cast; ring
    have hRW'1 : (R' : ℂ) - W' 1 =
        -(((p.R - R' : ℝ) : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))) := by
      have h1 : W' 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) := hf.2.1
      rw [h1]; push_cast; ring
    have hn0 : r₀' ≤ ‖(R' : ℂ) - W' 0‖ := by
      rw [hRW'0]; exact norm_neg_add_cexp_neg_ge hd₀_pos hd₀_pi2 hc_pos
    have hn1 : r₁' ≤ ‖(R' : ℂ) - W' 1‖ := by
      rw [hRW'1]; exact norm_neg_add_cexp_neg_ge hd₁_pos hd₁_pi2 hc_pos
    have hfac := (ppmDisc_re_exp_bounds hp hu 0).2.2.2.2.2.2
    rw [add_zero] at hfac
    have hprod2 : ‖W' 2‖ * R' < r₀' * r₁' := by
      have h1 : r₂' * R' < r₂' * p.R := mul_lt_mul_of_pos_left hR'_lt hr₂'_pos
      have h2 : r₂' * p.R ≤ Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re *
          (p.r₀ * p.r₁ - g) := by
        dsimp [r₂']; rw [hfac]; exact mul_le_mul_of_nonneg_left hg_prod (by positivity)
      have h3 : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re * (p.r₀ * p.r₁ - g) <
          r₀' * r₁' := by
        dsimp [r₀', r₁']
        have he_eq : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re * (p.r₀ * p.r₁) =
            p.r₀ * Real.exp (ppmAng0 p u).re * (p.r₁ * Real.exp (ppmAng1 p u).re) := by ring
        have hg_lt : 0 < Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re * g := by
          positivity
        nlinarith only [he_eq, hg_lt]
      rw [hn2]; exact lt_of_lt_of_le h1 (le_trans h2 h3.le)
    have hprod_lt : ‖W' 2‖ * R' < ‖(R' : ℂ) - W' 0‖ * ‖(R' : ℂ) - W' 1‖ :=
      lt_of_lt_of_le hprod2 (mul_le_mul hn0 hn1 hr₁'_pos.le (norm_nonneg _))
    have hlog := Real.log_lt_log (mul_pos (by rw [hn2]; exact hr₂'_pos) hR') hprod_lt
    have hn0_pos : 0 < ‖(R' : ℂ) - W' 0‖ := lt_of_lt_of_le hr₀'_pos hn0
    have hn1_pos : 0 < ‖(R' : ℂ) - W' 1‖ := lt_of_lt_of_le hr₁'_pos hn1
    have hn2_pos : 0 < ‖W' 2‖ := by rw [hn2]; exact hr₂'_pos
    rw [Real.log_mul hn2_pos.ne' hR'.ne', Real.log_mul hn0_pos.ne' hn1_pos.ne'] at hlog
    rw [kw58MixedSumLog_re 0 1 2 hR' W']
    linarith only [hlog]
  rcases lt_trichotomy (cutArg (W' 0) + cutArg (W' 1) - cutArg (W' 2)) (2 * Real.pi) with
      hlt | heq | hgt
  · exact Or.inl (mem_m5D1Domain3_of_ballX_cutArg hinv ((O_ppm_KW58_mem_ballX_iff hW'_kw).mpr hlt))
  · exact Or.inr (Or.inl ⟨hW'_kw, heq⟩)
  · have hW'_str : W' ∈ O_ppm_strict := ⟨hW'_kw, hgt⟩
    have hR'_lt : kw58R W' < p.R := (kw58R_lt_iff hW'_str hR_pos).mpr him_at_R_lt
    have hRW'0 : (kw58R W' : ℂ) - W' 0 =
        -(((p.R - kw58R W' : ℝ) : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I))) := by
      have h0 : W' 0 = (p.R : ℂ) + (r₀' : ℂ) * Complex.exp (-((d₀ : ℂ) * Complex.I)) := hf.1
      rw [h0]; push_cast; ring
    have hRW'1 : (kw58R W' : ℂ) - W' 1 =
        -(((p.R - kw58R W' : ℝ) : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I))) := by
      have h1 : W' 1 = (p.R : ℂ) + (r₁' : ℂ) * Complex.exp (-((d₁ : ℂ) * Complex.I)) := hf.2.1
      rw [h1]; push_cast; ring
    have hn0 : r₀' ≤ kw58Rad0 W' := by
      change r₀' ≤ ‖(kw58R W' : ℂ) - W' 0‖; rw [hRW'0]
      exact norm_neg_add_cexp_neg_ge hd₀_pos hd₀_pi2 (sub_nonneg.mpr hR'_lt.le)
    have hn1 : r₁' ≤ kw58Rad1 W' := by
      change r₁' ≤ ‖(kw58R W' : ℂ) - W' 1‖; rw [hRW'1]
      exact norm_neg_add_cexp_neg_ge hd₁_pos hd₁_pi2 (sub_nonneg.mpr hR'_lt.le)
    have heb := ppmDisc_re_exp_bounds hp hu 0
    right; right
    constructor
    · exact hW'_str
    constructor
    · exact hR'_lt
    constructor
    · have ha0_lt := kw58_arg_sub_strictAnti him0 hR'_lt
      have ha1_lt := kw58_arg_sub_strictAnti him1 hR'_lt
      rw [harg0_R] at ha0_lt; rw [harg1_R] at ha1_lt
      have ha0_eq : kw58Ang0 W' = ((kw58R W' : ℂ) - W' 0).arg := rfl
      have ha1_eq : kw58Ang1 W' = ((kw58R W' : ℂ) - W' 1).arg := rfl
      linarith only [ha0_lt, ha1_lt, ha0_eq, ha1_eq]
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_left heb.1 hp.hr₀_pos.le) hn0
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_left heb.2.2.1 hp.hr₁_pos.le) hn1
    constructor
    · have hn0_le : kw58Rad0 W' ≤ r₀' + (p.R - kw58R W') := by
        change ‖(kw58R W' : ℂ) - W' 0‖ ≤ r₀' + (p.R - kw58R W'); rw [hRW'0]
        exact norm_neg_add_cexp_neg_le (sub_nonneg.mpr hR'_lt.le) hr₀'_pos.le
      have hr0'_le : r₀' ≤ p.r₀ * Real.exp (ppmC p * ppmBRe p) :=
        mul_le_mul_of_nonneg_left heb.2.1 hp.hr₀_pos.le
      linarith only [hn0_le, hr0'_le]
    constructor
    · have hn1_le : kw58Rad1 W' ≤ r₁' + (p.R - kw58R W') := by
        change ‖(kw58R W' : ℂ) - W' 1‖ ≤ r₁' + (p.R - kw58R W'); rw [hRW'1]
        exact norm_neg_add_cexp_neg_le (sub_nonneg.mpr hR'_lt.le) hr₁'_pos.le
      have hr1'_le : r₁' ≤ p.r₁ * Real.exp (ppmC p * ppmBRe p) :=
        mul_le_mul_of_nonneg_left heb.2.2.2.1 hp.hr₁_pos.le
      linarith only [hn1_le, hr1'_le]
    constructor
    · have hre2 : (ppmAng2 p u).re = (ppmAng0 p u).re + (ppmAng1 p u).re + (ppmHv p u).re := rfl
      rw [hn2]; dsimp [r₂']; rw [hre2, Real.exp_add, Real.exp_add]
      have h1 : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re ≤
          Real.exp (ppmC p * ppmBRe p) * Real.exp (ppmC p * ppmBRe p) :=
        mul_le_mul heb.2.1 heb.2.2.2.1 (Real.exp_pos _).le (Real.exp_pos _).le
      have h2 : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re * Real.exp (ppmHv p u).re ≤
          Real.exp (ppmC p * ppmBRe p) * Real.exp (ppmC p * ppmBRe p) *
            Real.exp (2 * ppmCH p * ppmBRe p) :=
        mul_le_mul h1 heb.2.2.2.2.2.1 (Real.exp_pos _).le (by positivity)
      have h3 : Real.exp (ppmC p * ppmBRe p) * Real.exp (ppmC p * ppmBRe p) *
            Real.exp (2 * ppmCH p * ppmBRe p) =
          Real.exp ((2 * ppmC p + 2 * ppmCH p) * ppmBRe p) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2' : Real.exp (ppmAng0 p u).re * Real.exp (ppmAng1 p u).re * Real.exp (ppmHv p u).re ≤
          Real.exp ((2 * ppmC p + 2 * ppmCH p) * ppmBRe p) := by
        rw [← h3]; exact h2
      exact mul_le_mul_of_nonneg_left h2' hp.hr₂_pos.le
    · have hfac := heb.2.2.2.2.2.2; rw [add_zero] at hfac
      dsimp [kw58Lam]
      have hden_pos : 0 < r₀' * r₁' := mul_pos hr₀'_pos hr₁'_pos
      have hnum_le : ‖W' 2‖ * kw58R W' ≤ r₂' * p.R := by
        rw [hn2]; exact mul_le_mul_of_nonneg_left hR'_lt.le hr₂'_pos.le
      have hlam_1 : ‖W' 2‖ * kw58R W' / (kw58Rad0 W' * kw58Rad1 W') ≤ r₂' * p.R / (r₀' * r₁') :=
        div_le_div₀ (by positivity) hnum_le hden_pos
          (mul_le_mul hn0 hn1 hr₁'_pos.le (norm_nonneg _))
      have hlam_eq : r₂' * p.R / (r₀' * r₁') =
          (p.r₂ * p.R / (p.r₀ * p.r₁)) * Real.exp (ppmHv p u).re := by
        dsimp [r₀', r₁', r₂']; rw [hfac]
        have he0 : Real.exp (ppmAng0 p u).re ≠ 0 := (Real.exp_pos _).ne'
        have he1 : Real.exp (ppmAng1 p u).re ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hp.hr₀_pos.ne', hp.hr₁_pos.ne', he0, he1]
      rw [hlam_eq] at hlam_1
      exact le_trans hlam_1 (mul_le_mul_of_nonneg_left heb.2.2.2.2.2.1
        (div_nonneg (mul_nonneg hp.hr₂_pos.le hR_pos.le) (mul_pos hp.hr₀_pos hp.hr₁_pos).le))

noncomputable def ppmP2OvLo (M R₂ : ℝ) : ℝ :=
  min (1 / 40 : ℝ) (min (1 / (8 * Real.pi)) ((9 / 80 : ℝ) * ppmEdgeRatio M R₂))

noncomputable def ppmP2B (M R₂ : ℝ) : ℝ :=
  12 + 2 * |Real.log (ppmP2OvLo M R₂ / 10)|

noncomputable def ppmP2MB (M R₂ : ℝ) : ℝ :=
  1 + 100 * M * ((M + 1) ^ 2 * Real.exp (4 * ppmP2B M R₂) +
    R₂ * (M + 1) * Real.exp (6 * ppmP2B M R₂)) * M ^ 2

noncomputable def ppmP2DRCap (M R₂ : ℝ) : ℝ :=
  min (ppmStrictCollar M R₂ / 2)
    (min 1 (1 / (8 * Real.pi * M * 48 * ppmP2MB M R₂)))

noncomputable def ppmP2ECap (M R₂ : ℝ) : ℝ :=
  min (1 / 4 : ℝ) (min (1 / (4 * ppmP2B M R₂))
    (12 * Real.pi * ppmP2MB M R₂ / (M * ppmP2B M R₂)))

lemma ppmP2OvLo_pos {M R₂ : ℝ} (hM : 0 < M) (hR₂ : 0 ≤ R₂) :
    0 < ppmP2OvLo M R₂ := by
  have hc := ppmEdgeRatio_pos hM hR₂
  dsimp [ppmP2OvLo]
  exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))

lemma ppmP2B_ge_12 (M R₂ : ℝ) : 12 ≤ ppmP2B M R₂ := by
  dsimp [ppmP2B]; linarith only [abs_nonneg (Real.log (ppmP2OvLo M R₂ / 10))]

lemma ppmP2MB_ge_one {M R₂ : ℝ} (hM : 0 ≤ M) (hR₂ : 0 ≤ R₂) :
    1 ≤ ppmP2MB M R₂ := by
  dsimp [ppmP2MB]
  have hnn : 0 ≤ 100 * M * ((M + 1) ^ 2 * Real.exp (4 * ppmP2B M R₂) +
      R₂ * (M + 1) * Real.exp (6 * ppmP2B M R₂)) * M ^ 2 := by positivity
  linarith only [hnn]

lemma ppmP2DRCap_pos {M R₂ : ℝ} (hM : 1 ≤ M) (hR₂ : 0 ≤ R₂) :
    0 < ppmP2DRCap M R₂ := by
  have hM0 : 0 < M := by linarith only [hM]
  have hcol := ppmStrictCollar_pos hM hR₂
  have hMB := ppmP2MB_ge_one hM0.le hR₂
  dsimp [ppmP2DRCap]
  positivity

lemma ppmP2ECap_pos {M R₂ : ℝ} (hM : 1 ≤ M) (hR₂ : 0 ≤ R₂) :
    0 < ppmP2ECap M R₂ := by
  have hM0 : 0 < M := by linarith only [hM]
  have hB : 0 < ppmP2B M R₂ := lt_of_lt_of_le (by norm_num) (ppmP2B_ge_12 M R₂)
  have hMB : 0 < ppmP2MB M R₂ := lt_of_lt_of_le zero_lt_one (ppmP2MB_ge_one hM0.le hR₂)
  dsimp [ppmP2ECap]
  positivity


end

end QFT
