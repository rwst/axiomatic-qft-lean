import QFT.OS.Bridge
import QFT.FreeField.Fock
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Operator.Extend
import QFT.Scattering.HaagRuelle.MassShellDecay

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace FourierTransform
open scoped ContDiff
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section

lemma tendsto_l1_schwartz_shift_inv_scale (χ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (a : Fin 4 → ℝ) :
    Tendsto (fun R : ℝ =>
        ∫ y : Fin 1 → Fin 4 → ℝ, ‖χ (fun _ => y 0 - R⁻¹ • a) - χ y‖)
      atTop (𝓝 0) := by
  let va : Fin 1 → Fin 4 → ℝ := fun _ => a
  let S_χ : ℝ := (Finset.Iic (5, 0)).sup
    (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ) χ
  have hS_nn : 0 ≤ S_χ := apply_nonneg _ _
  let C_bd : ℝ := 2 ^ 5 * S_χ * ((1 + ‖va‖) ^ 5 + 1)
  let bound : (Fin 1 → Fin 4 → ℝ) → ℝ := fun y => C_bd * ((1 + ‖y‖) ^ 5)⁻¹
  have h_int_inv : Integrable (fun y : Fin 1 → Fin 4 → ℝ => ((1 + ‖y‖) ^ 5)⁻¹) volume := by
    have hlt : (Module.finrank ℝ (Fin 1 → Fin 4 → ℝ) : ℝ) < (5 : ℝ) := by
      rw [finrank_fin1_fin4]
      norm_num
    have h := integrable_one_add_norm
      (E := Fin 1 → Fin 4 → ℝ) (μ := volume) (r := (5 : ℝ)) hlt
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hy : 0 < 1 + ‖y‖ := by positivity
    rw [Real.rpow_neg hy.le]
    norm_cast
  have h_bound_int : Integrable bound volume := h_int_inv.const_mul C_bd
  have h_meas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable
      (fun y : Fin 1 → Fin 4 → ℝ => ‖χ (fun _ => y 0 - R⁻¹ • a) - χ y‖) volume := by
    refine Filter.Eventually.of_forall fun R => ?_
    have h_shift : Continuous (fun y : Fin 1 → Fin 4 → ℝ => fun _ : Fin 1 => y 0 - R⁻¹ • a) :=
      continuous_pi fun _ => (continuous_apply 0).sub continuous_const
    exact ((χ.continuous.comp h_shift).sub χ.continuous).norm.aestronglyMeasurable
  have h_bound : ∀ᶠ R : ℝ in atTop, ∀ᵐ y : Fin 1 → Fin 4 → ℝ ∂volume,
      ‖‖χ (fun _ => y 0 - R⁻¹ • a) - χ y‖‖ ≤ bound y := by
    refine Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => ?_
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h_pt_eq : (fun _ : Fin 1 => y 0 - R⁻¹ • a) = y - R⁻¹ • va := by
      ext i μ
      rw [Subsingleton.elim i 0]
      rfl
    have h_inv_le : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have h_inv_nn : 0 ≤ R⁻¹ := by positivity
    have h_sv_le : ‖R⁻¹ • va‖ ≤ ‖va‖ := by
      rw [norm_smul, Real.norm_of_nonneg h_inv_nn]
      exact mul_le_of_le_one_left (norm_nonneg va) h_inv_le
    have h_one_add : 1 + ‖y‖ ≤ (1 + ‖va‖) * (1 + ‖y - R⁻¹ • va‖) := by
      have h_tri : ‖y‖ ≤ ‖y - R⁻¹ • va‖ + ‖R⁻¹ • va‖ := norm_le_norm_sub_add y (R⁻¹ • va)
      nlinarith [norm_nonneg va, norm_nonneg (y - R⁻¹ • va)]
    have h_pow5 : (1 + ‖y‖) ^ 5 ≤ (1 + ‖va‖) ^ 5 * (1 + ‖y - R⁻¹ • va‖) ^ 5 := by
      calc (1 + ‖y‖) ^ 5 ≤ ((1 + ‖va‖) * (1 + ‖y - R⁻¹ • va‖)) ^ 5 :=
            pow_le_pow_left₀ (by positivity) h_one_add 5
        _ = (1 + ‖va‖) ^ 5 * (1 + ‖y - R⁻¹ • va‖) ^ 5 := mul_pow _ _ 5
    have h_sch : ∀ u : Fin 1 → Fin 4 → ℝ, ‖χ u‖ ≤ 2 ^ 5 * S_χ * ((1 + ‖u‖) ^ 5)⁻¹ := by
      intro u
      have h0 := SchwartzMap.one_add_le_sup_seminorm_apply
        (𝕜 := ℝ) (m := (5, 0)) (k := 5) (n := 0) le_rfl le_rfl χ u
      have h_fam :
          (fun m : ℕ × ℕ =>
            SchwartzMap.seminorm (E := Fin 1 → Fin 4 → ℝ) (F := ℂ) ℝ m.1 m.2) =
          schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ := rfl
      have h_prod : (1 + ‖u‖) ^ 5 * ‖χ u‖ ≤ 2 ^ 5 * S_χ := by
        simpa [norm_iteratedFDeriv_zero, h_fam, S_χ] using h0
      have h_pos5 : 0 < (1 + ‖u‖) ^ 5 := by positivity
      exact (le_mul_inv_iff₀' h_pos5).mpr h_prod
    have h_u1 : ‖χ (y - R⁻¹ • va)‖ ≤
        (2 ^ 5 * S_χ * (1 + ‖va‖) ^ 5) * ((1 + ‖y‖) ^ 5)⁻¹ := by
      have h1 := h_sch (y - R⁻¹ • va)
      have h_inv_pow : ((1 + ‖y - R⁻¹ • va‖) ^ 5)⁻¹ ≤ (1 + ‖va‖) ^ 5 * ((1 + ‖y‖) ^ 5)⁻¹ := by
        calc ((1 + ‖y - R⁻¹ • va‖) ^ 5)⁻¹
            = (1 + ‖va‖) ^ 5 * ((1 + ‖va‖) ^ 5 * (1 + ‖y - R⁻¹ • va‖) ^ 5)⁻¹ := by
                have h_va : 0 < (1 + ‖va‖) ^ 5 := by positivity
                field_simp [h_va.ne']
          _ ≤ (1 + ‖va‖) ^ 5 * ((1 + ‖y‖) ^ 5)⁻¹ := by gcongr
      calc ‖χ (y - R⁻¹ • va)‖ ≤ 2 ^ 5 * S_χ * ((1 + ‖y - R⁻¹ • va‖) ^ 5)⁻¹ := h1
        _ ≤ 2 ^ 5 * S_χ * ((1 + ‖va‖) ^ 5 * ((1 + ‖y‖) ^ 5)⁻¹) := by gcongr
        _ = (2 ^ 5 * S_χ * (1 + ‖va‖) ^ 5) * ((1 + ‖y‖) ^ 5)⁻¹ := by ring
    have h_u2 := h_sch y
    rw [h_pt_eq]
    calc ‖χ (y - R⁻¹ • va) - χ y‖ ≤ ‖χ (y - R⁻¹ • va)‖ + ‖χ y‖ := norm_sub_le _ _
      _ ≤ (2 ^ 5 * S_χ * (1 + ‖va‖) ^ 5) * ((1 + ‖y‖) ^ 5)⁻¹ +
            2 ^ 5 * S_χ * ((1 + ‖y‖) ^ 5)⁻¹ := add_le_add h_u1 h_u2
      _ = bound y := by dsimp [bound, C_bd]; ring
  have h_lim : ∀ᵐ y : Fin 1 → Fin 4 → ℝ ∂volume,
      Tendsto (fun R : ℝ => ‖χ (fun _ => y 0 - R⁻¹ • a) - χ y‖) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun y => ?_
    have h_arg : Tendsto (fun R : ℝ => (fun _ : Fin 1 => y 0 - R⁻¹ • a)) atTop (𝓝 y) := by
      have h_sub : Tendsto (fun R : ℝ => y - R⁻¹ • va) atTop (𝓝 (y - (0 : ℝ) • va)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.smul_const va)
      rw [zero_smul, sub_zero] at h_sub
      refine h_sub.congr fun R => ?_
      ext i μ
      rw [Subsingleton.elim i 0]
      rfl
    have h_val := (χ.continuous.tendsto y).comp h_arg
    have h_norm := (h_val.sub (tendsto_const_nhds (x := χ y))).norm
    simpa using h_norm
  have h_tend := tendsto_integral_filter_of_dominated_convergence
    bound h_meas h_bound h_bound_int h_lim
  simpa using h_tend

lemma minkowskiInner_sub_le_half_sq_of_massShellStrip {m M : ℝ} (hm : 0 < m) (hM : m < M)
    {p_g p_f : Fin 4 → ℝ}
    (hg : p_g ∈ tsupport (massShellCutoff m M hm hM))
    (hf : p_f ∈ tsupport (massShellCutoff m M hm hM)) :
    minkowskiInner (p_g - p_f) (p_g - p_f) ≤ m ^ 2 / 2 := by
  have hbg := tsupport_massShellCutoff_bounds hm hM hg
  have hbf := tsupport_massShellCutoff_bounds hm hM hf
  have h_del := massShellGapDelta_four_le_sq (m := m) (M := M)
  let s_g : ℝ := minkowskiInner p_g p_g
  let s_f : ℝ := minkowskiInner p_f p_f
  have hsg_abs := abs_le.mp hbg.2.1
  have hsf_abs := abs_le.mp hbf.2.1
  have hsg_lo : m ^ 2 / 2 ≤ s_g := by dsimp [s_g]; linarith only [hsg_abs.1, h_del]
  have hsg_hi : s_g ≤ 3 * m ^ 2 / 2 := by dsimp [s_g]; linarith only [hsg_abs.2, h_del]
  have hsf_lo : m ^ 2 / 2 ≤ s_f := by dsimp [s_f]; linarith only [hsf_abs.1, h_del]
  have hsf_hi : s_f ≤ 3 * m ^ 2 / 2 := by dsimp [s_f]; linarith only [hsf_abs.2, h_del]
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm
  have hsg_pos : 0 < s_g := by linarith only [hm2_pos, hsg_lo]
  have hpg0_pos : 0 < p_g 0 := by linarith only [hm, hbg.1]
  have hpf0_pos : 0 < p_f 0 := by linarith only [hm, hbf.1]
  let Kg : ℝ := Real.sqrt (p_g 1 ^ 2 + p_g 2 ^ 2 + p_g 3 ^ 2)
  let Kf : ℝ := Real.sqrt (p_f 1 ^ 2 + p_f 2 ^ 2 + p_f 3 ^ 2)
  have hKg_nn : 0 ≤ Kg := Real.sqrt_nonneg _
  have hKf_nn : 0 ≤ Kf := Real.sqrt_nonneg _
  have hKg_sq : Kg ^ 2 = p_g 1 ^ 2 + p_g 2 ^ 2 + p_g 3 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hKf_sq : Kf ^ 2 = p_f 1 ^ 2 + p_f 2 ^ 2 + p_f 3 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hpg0_sq : p_g 0 ^ 2 = s_g + Kg ^ 2 := by
    dsimp [s_g]
    rw [minkowskiInner_explicit, hKg_sq]
    ring
  have hpf0_sq : p_f 0 ^ 2 = s_f + Kf ^ 2 := by
    dsimp [s_f]
    rw [minkowskiInner_explicit, hKf_sq]
    ring
  let S_gf : ℝ := p_g 1 * p_f 1 + p_g 2 * p_f 2 + p_g 3 * p_f 3
  have h_cs : S_gf ^ 2 ≤ (Kg * Kf) ^ 2 := by
    have h1 := cauchy_schwarz_3 (p_g 1) (p_g 2) (p_g 3) (p_f 1) (p_f 2) (p_f 3)
    dsimp [S_gf]
    rw [← hKg_sq, ← hKf_sq] at h1
    exact h1.trans_eq (mul_pow Kg Kf 2).symm
  have hS_gf_le : S_gf ≤ Kg * Kf :=
    (abs_le_of_sq_le_sq' h_cs (mul_nonneg hKg_nn hKf_nn)).2
  let B : ℝ := s_g + s_f - m ^ 2 / 2
  have hu_nn : 0 ≤ s_g - m ^ 2 / 2 := sub_nonneg.mpr hsg_lo
  have hu_le : s_g - m ^ 2 / 2 ≤ m ^ 2 := by linarith only [hsg_hi]
  have hv_nn : 0 ≤ s_f - m ^ 2 / 2 := sub_nonneg.mpr hsf_lo
  have hv_le : s_f - m ^ 2 / 2 ≤ m ^ 2 := by linarith only [hsf_hi]
  let u : ℝ := s_g - m ^ 2 / 2
  let v : ℝ := s_f - m ^ 2 / 2
  let D_disc : ℝ := 4 * s_g * s_f - B ^ 2
  have hD_id : D_disc = 3 / 4 * m ^ 4 + u * (m ^ 2 - u) + v * (m ^ 2 - v) + 2 * u * v := by
    dsimp [D_disc, B, u, v]
    ring
  have hD_nn : 0 ≤ D_disc := by
    rw [hD_id]
    have h1 : 0 ≤ u * (m ^ 2 - u) := mul_nonneg hu_nn (sub_nonneg.mpr hu_le)
    have h2 : 0 ≤ v * (m ^ 2 - v) := mul_nonneg hv_nn (sub_nonneg.mpr hv_le)
    have h3 : 0 ≤ 3 / 4 * m ^ 4 := by positivity
    have h4 : 0 ≤ 2 * u * v := mul_nonneg (mul_nonneg zero_le_two hu_nn) hv_nn
    exact add_nonneg (add_nonneg (add_nonneg h3 h1) h2) h4
  have h_sos : s_g * (4 * (s_g + Kg ^ 2) * (s_f + Kf ^ 2) - (2 * Kg * Kf + B) ^ 2) =
      (2 * s_g * Kf - B * Kg) ^ 2 + D_disc * Kg ^ 2 + s_g * D_disc := by
    dsimp [D_disc]
    ring
  have h_diff_nn : 0 ≤ 4 * (s_g + Kg ^ 2) * (s_f + Kf ^ 2) - (2 * Kg * Kf + B) ^ 2 := by
    have h_rhs_nn : 0 ≤ s_g * (4 * (s_g + Kg ^ 2) * (s_f + Kf ^ 2) - (2 * Kg * Kf + B) ^ 2) := by
      rw [h_sos]
      exact add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hD_nn (sq_nonneg _)))
        (mul_nonneg hsg_pos.le hD_nn)
    exact (mul_nonneg_iff_of_pos_left hsg_pos).mp h_rhs_nn
  have h_sq_le : (2 * Kg * Kf + B) ^ 2 ≤ (2 * p_g 0 * p_f 0) ^ 2 := by
    have h_eq : (2 * p_g 0 * p_f 0) ^ 2 = 4 * (s_g + Kg ^ 2) * (s_f + Kf ^ 2) := by
      calc (2 * p_g 0 * p_f 0) ^ 2 = 4 * p_g 0 ^ 2 * p_f 0 ^ 2 := by ring
        _ = 4 * (s_g + Kg ^ 2) * (s_f + Kf ^ 2) := by rw [hpg0_sq, hpf0_sq]
    linarith only [h_eq, h_diff_nn]
  have h_lin_le : 2 * Kg * Kf + B ≤ 2 * p_g 0 * p_f 0 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h_sq_le
  have h_mink_sub : minkowskiInner (p_g - p_f) (p_g - p_f) =
      s_g + s_f - 2 * (p_g 0 * p_f 0 - S_gf) := by
    dsimp [s_g, s_f, S_gf]
    simp only [minkowskiInner_explicit, Pi.sub_apply]
    ring
  rw [h_mink_sub]
  dsimp [B] at h_lin_le
  linarith only [h_lin_le, hS_gf_le]

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem wightmanTranslate_eq_self_of_fourier_zero_near_excited
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (htrans : WightmanTranslationInvariant WData.W)
    {m M : ℝ} (hm : 0 < m) (hgap : MassGapSpectrumCondition m M WData.W)
    (k : ℕ) (α : Fin k → ι) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (hsupp : ∃ V_exc : Set (Fin k → Fin 4 → ℝ), IsOpen V_exc ∧
      { q : Fin k → Fin 4 → ℝ | -(∑ i : Fin k, q i) ∈ excitedMassSpectrum m M } ⊆ V_exc ∧
      ∀ q ∈ V_exc, minkowskiFourier F q = 0)
    (a : Fin 4 → ℝ) :
    wightmanTranslate WData htrans a (wightmanSchwartzVec WData k α F) =
      wightmanSchwartzVec WData k α F := by
  rcases hsupp with ⟨V_exc, hVexc_open, hVexc_sub, hVexc_zero⟩
  let v : WightmanHilbert WData := wightmanSchwartzVec WData k α F
  let Ψ₀ : WightmanHilbert WData := wightmanTranslate WData htrans a v - v
  suffices h0 : ‖Ψ₀‖ ^ 2 ≤ 0 by
    have h_norm0 : ‖Ψ₀‖ = 0 := by nlinarith [norm_nonneg Ψ₀]
    exact sub_eq_zero.mp (norm_eq_zero.mp h_norm0)
  have h_conv_eq : ∀ (R : ℝ) (hR : 0 < R),
      wightmanSchwartzVec WData k α (diagConvSchwartz k (subGapPosKernelScale m hm R hR) F) =
        v := by
    intro R hR
    refine wightmanSchwartzVec_eq_of_fourier_eq_near_massGapSpectrum WData hgap k α _ F ?_
    let V_zero : Set (Fin k → Fin 4 → ℝ) :=
      { q | ‖(fun _ : Fin 1 => ∑ i : Fin k, q i)‖ < m / (4 * R) }
    have hVzero_open : IsOpen V_zero := by
      refine isOpen_lt ?_ continuous_const
      exact continuous_norm.comp
        (continuous_pi fun _ => continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
    refine ⟨V_zero ∪ V_exc, hVzero_open.union hVexc_open, fun q hq => ?_, fun q hq => ?_⟩
    · rcases hq with h_z | h_ex
      · refine Or.inl ?_
        have h_sum0 : ∑ i : Fin k, q i = 0 := by
          have := Set.mem_singleton_iff.mp h_z
          exact neg_eq_zero.mp this
        dsimp [V_zero]
        have h_z_fn : (fun _ : Fin 1 => ∑ i : Fin k, q i) = 0 := by
          ext i μ
          rw [h_sum0]
          rfl
        rw [h_z_fn, norm_zero]
        positivity
      · exact Or.inr (hVexc_sub h_ex)
    · rw [minkowskiFourier_diagConvSchwartz, minkowskiFourier_subGapPosKernelScale]
      rcases hq with h_z | h_ex
      · dsimp [V_zero] at h_z
        have h_ball : ‖R • (fun _ : Fin 1 => ∑ i : Fin k, q i)‖ ≤ m / 4 := by
          rw [norm_smul, Real.norm_of_nonneg hR.le]
          calc R * ‖(fun _ : Fin 1 => ∑ i : Fin k, q i)‖ ≤ R * (m / (4 * R)) :=
                mul_le_mul_of_nonneg_left h_z.le hR.le
            _ = m / 4 := by field_simp [hR.ne']
        rw [subGapMomBump_eq_one_of_norm_le hm h_ball, one_mul]
      · rw [hVexc_zero q h_ex, mul_zero]
  have h_le_R : ∀ R : ℝ, 0 < R →
      ‖Ψ₀‖ ^ 2 ≤ (‖Ψ₀‖ * ‖v‖) *
        ∫ y : Fin 1 → Fin 4 → ℝ,
          ‖subGapPosKernel m hm (fun _ => y 0 - R⁻¹ • a) - subGapPosKernel m hm y‖ := by
    intro R hR
    let χ_R := subGapPosKernelScale m hm R hR
    have hΨ₀_eq : Ψ₀ = wightmanSchwartzVec WData k α
        (diagConvSchwartz k (schwartzDiagTranslateN 1 a χ_R - χ_R) F) := by
      rw [diagConvSchwartz_sub_left, map_sub, ← schwartzDiagTranslateN_diagConvSchwartz,
        ← wightmanTranslate_wightmanSchwartzVec WData htrans a k α (diagConvSchwartz k χ_R F),
        h_conv_eq R hR]
    let T : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ →L[ℂ] ℂ :=
      (innerSL ℂ Ψ₀).comp (wightmanSchwartzVec WData k α)
    have h_inner_eq : ⟪Ψ₀, Ψ₀⟫_ℂ =
        ∫ z : Fin 1 → Fin 4 → ℝ,
          (schwartzDiagTranslateN 1 a χ_R - χ_R) z *
            ⟪Ψ₀, wightmanTranslate WData htrans (z 0) v⟫_ℂ := by
      have hT := clm_diagConvSchwartz_eq_integral k T (schwartzDiagTranslateN 1 a χ_R - χ_R) F
      have hL : T (diagConvSchwartz k (schwartzDiagTranslateN 1 a χ_R - χ_R) F) = ⟪Ψ₀, Ψ₀⟫_ℂ := by
        dsimp [T]
        rw [← hΨ₀_eq]
      rw [← hL, hT]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp [T]
      rw [← wightmanTranslate_wightmanSchwartzVec WData htrans (z 0) k α F]
    have h_sq_eq : ‖⟪Ψ₀, Ψ₀⟫_ℂ‖ = ‖Ψ₀‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) Ψ₀]
      norm_cast
      rw [abs_of_nonneg (sq_nonneg _)]
    have h_int_dom : Integrable (fun z : Fin 1 → Fin 4 → ℝ =>
        ‖(schwartzDiagTranslateN 1 a χ_R - χ_R) z‖ * (‖Ψ₀‖ * ‖v‖)) volume :=
      (schwartzDiagTranslateN 1 a χ_R - χ_R).integrable.norm.mul_const (‖Ψ₀‖ * ‖v‖)
    have h_norm_int := norm_integral_le_integral_norm
      (μ := volume)
      (fun z : Fin 1 → Fin 4 → ℝ =>
        (schwartzDiagTranslateN 1 a χ_R - χ_R) z * ⟪Ψ₀, wightmanTranslate WData htrans (z 0) v⟫_ℂ)
    have h_mono : (∫ z : Fin 1 → Fin 4 → ℝ,
        ‖(schwartzDiagTranslateN 1 a χ_R - χ_R) z *
          ⟪Ψ₀, wightmanTranslate WData htrans (z 0) v⟫_ℂ‖) ≤
        ∫ z : Fin 1 → Fin 4 → ℝ,
          ‖(schwartzDiagTranslateN 1 a χ_R - χ_R) z‖ * (‖Ψ₀‖ * ‖v‖) := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        h_int_dom (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_wightmanTranslate])
    rw [integral_mul_const] at h_mono
    rw [← h_sq_eq, h_inner_eq]
    refine h_norm_int.trans (h_mono.trans ?_)
    rw [mul_comm _ (‖Ψ₀‖ * ‖v‖), integral_norm_shift_subGapPosKernelScale]
  have h_tend_rhs : Tendsto (fun R : ℝ => (‖Ψ₀‖ * ‖v‖) *
      ∫ y : Fin 1 → Fin 4 → ℝ,
        ‖subGapPosKernel m hm (fun _ => y 0 - R⁻¹ • a) - subGapPosKernel m hm y‖)
      atTop (𝓝 ((‖Ψ₀‖ * ‖v‖) * 0)) :=
    tendsto_const_nhds.mul (tendsto_l1_schwartz_shift_inv_scale (subGapPosKernel m hm) a)
  rw [mul_zero] at h_tend_rhs
  have h_ev_le : ∀ᶠ R : ℝ in atTop,
      ‖Ψ₀‖ ^ 2 ≤ (‖Ψ₀‖ * ‖v‖) *
        ∫ y : Fin 1 → Fin 4 → ℝ,
          ‖subGapPosKernel m hm (fun _ => y 0 - R⁻¹ • a) - subGapPosKernel m hm y‖ :=
    (Filter.eventually_gt_atTop (0 : ℝ)).mono fun R hR => h_le_R R hR
  exact ge_of_tendsto h_tend_rhs h_ev_le

theorem hepp_subgap_vacuum_projection
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (k : ℕ) (α : Fin k → ι) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (hsupp : ∃ V_exc : Set (Fin k → Fin 4 → ℝ), IsOpen V_exc ∧
      { q : Fin k → Fin 4 → ℝ | -(∑ i : Fin k, q i) ∈ excitedMassSpectrum m M } ⊆ V_exc ∧
      ∀ q ∈ V_exc, minkowskiFourier F q = 0) :
    wightmanSchwartzVec D.wightman.WData k α F =
      ⟪D.vacuum, wightmanSchwartzVec D.wightman.WData k α F⟫_ℂ • D.vacuum :=
  D.eq_smul_vacuum_of_translate_fixed fun a =>
    wightmanTranslate_eq_self_of_fourier_zero_near_excited D.wightman.WData
      D.wightman.translationInvariant D.hm D.massGap k α F hsupp a

theorem hepp_subgap_vacuum_projection_indexed
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (k : ℕ) (Φ : IndexedSchwartz ι k)
    (hsupp : ∀ α : Fin k → ι, ∃ V_exc : Set (Fin k → Fin 4 → ℝ), IsOpen V_exc ∧
      { q : Fin k → Fin 4 → ℝ | -(∑ i : Fin k, q i) ∈ excitedMassSpectrum m M } ⊆ V_exc ∧
      ∀ q ∈ V_exc, minkowskiFourier (Φ α) q = 0) :
    wightmanIndexedVec D.wightman.WData k Φ =
      ⟪D.vacuum, wightmanIndexedVec D.wightman.WData k Φ⟫_ℂ • D.vacuum := by
  unfold wightmanIndexedVec
  calc (∑ α : Fin k → ι, wightmanSchwartzVec D.wightman.WData k α (Φ α))
      = ∑ α : Fin k → ι,
          ⟪D.vacuum, wightmanSchwartzVec D.wightman.WData k α (Φ α)⟫_ℂ • D.vacuum := by
        refine Finset.sum_congr rfl fun α _ => ?_
        exact hepp_subgap_vacuum_projection D k α (Φ α) (hsupp α)
    _ = (∑ α : Fin k → ι, ⟪D.vacuum, wightmanSchwartzVec D.wightman.WData k α (Φ α)⟫_ℂ) •
          D.vacuum := by rw [← Finset.sum_smul]
    _ = ⟪D.vacuum, ∑ α : Fin k → ι, wightmanSchwartzVec D.wightman.WData k α (Φ α)⟫_ℂ •
          D.vacuum := by rw [inner_sum]

theorem haagRuelleAdjApply_haagRuelleApply_vacuum_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s₁ s₂ : Fin D.mode.ν) (f g : SmoothWavepacket) (t₁ t₂ : ℝ) :
    wightmanIndexedVec D.wightman.WData 2
        (haagRuelleAdjApply D s₁ f t₁ 1
          (haagRuelleApply D s₂ g t₂ 0 (vacuumIndexedSchwartz ι))) =
      ⟪haagRuelleVacCreate D s₁ f 0, haagRuelleVacCreate D s₂ g 0⟫_ℂ • D.vacuum := by
  let Φ_one : IndexedSchwartz ι 1 := haagRuelleApply D s₂ g t₂ 0 (vacuumIndexedSchwartz ι)
  let Φ_two : IndexedSchwartz ι 2 := haagRuelleAdjApply D s₁ f t₁ 1 Φ_one
  have h_proj : wightmanIndexedVec D.wightman.WData 2 Φ_two =
      ⟪D.vacuum, wightmanIndexedVec D.wightman.WData 2 Φ_two⟫_ℂ • D.vacuum := by
    refine hepp_subgap_vacuum_projection_indexed D 2 Φ_two fun γ => ?_
    let V_exc : Set (Fin 2 → Fin 4 → ℝ) :=
      { q | m ^ 2 * (3 / 4) < minkowskiInner (-(q 0 + q 1)) (-(q 0 + q 1)) }
    have hV_open : IsOpen V_exc := by
      refine isOpen_lt continuous_const ?_
      exact contDiff_minkowskiInner_self.continuous.comp
        ((continuous_apply 0).add (continuous_apply 1)).neg
    have hV_sub : { q : Fin 2 → Fin 4 → ℝ |
        -(∑ i : Fin 2, q i) ∈ excitedMassSpectrum m M } ⊆ V_exc := by
      intro q hq
      rw [Set.mem_ofPred_eq, Fin.sum_univ_two] at hq
      have hb := (mem_excitedMassSpectrum_bounds D.hm D.hM hq).2
      have hm2 : 0 < m ^ 2 := sq_pos_of_pos D.hm
      dsimp [V_exc]
      linarith
    refine ⟨V_exc, hV_open, hV_sub, fun q hq => ?_⟩
    have h_one_eq : Φ_one (Fin.tail γ) = haagRuelleIndexedTest D s₂ g t₂ (γ 1) := by
      dsimp [Φ_one, haagRuelleApply, indexedPrepend]
      have h_vac : vacuumIndexedSchwartz ι (Fin.tail (Fin.tail γ)) =
          momentumWavepacketSchwartz 0 0 := rfl
      rw [h_vac, schwartzPrepend_zero_vac]
      rfl
    have h_two_eq : Φ_two γ =
        schwartzPrepend 1 (haagRuelleAdjIndexedTest D s₁ f t₁ (γ 0))
          (haagRuelleIndexedTest D s₂ g t₂ (γ 1)) := by
      dsimp [Φ_two, haagRuelleAdjApply, indexedPrepend]
      rw [h_one_eq]
    rw [h_two_eq, minkowskiFourier_schwartzPrepend]
    by_cases hq0 : q 0 ∈ tsupport (massShellCutoff m M D.hm D.hM)
    · by_cases hq1 : -q 1 ∈ tsupport (massShellCutoff m M D.hm D.hM)
      · have h_strip := minkowskiInner_sub_le_half_sq_of_massShellStrip D.hm D.hM hq1 hq0
        have h_vec : -q 1 - q 0 = -(q 0 + q 1) := by
          ext μ
          simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
          ring
        rw [h_vec] at h_strip
        dsimp [V_exc] at hq
        have hm2 : 0 < m ^ 2 := sq_pos_of_pos D.hm
        linarith
      · have h_right0 :
            minkowskiFourier (haagRuelleIndexedTest D s₂ g t₂ (γ 1))
              (fun u : Fin 1 => q (Fin.succ u)) = 0 := by
          have h_arg : (fun u : Fin 1 => q (Fin.succ u)) = fun _ => -(-q 1) := by
            ext u μ
            rw [Subsingleton.elim u 0]
            simp
          rw [h_arg]
          exact minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem D.hm D.hM
            (dualModeWavepacket D s₂ (γ 1) g) t₂ hq1
        rw [h_right0, mul_zero]
    · have h_left0 :
          minkowskiFourier (haagRuelleAdjIndexedTest D s₁ f t₁ (γ 0)) (fun _ => q 0) = 0 := by
        unfold haagRuelleAdjIndexedTest starIndexedTest
        rw [← minkowskiFourierCLM_apply, map_sum, schwartzMap_sum_apply]
        refine Finset.sum_eq_zero fun α₀ _ => ?_
        rw [map_smul, _root_.smul_apply, minkowskiFourierCLM_apply,
          minkowskiFourier_schwartzConj_one, smul_eq_mul]
        have h_arg : -(fun _ : Fin 1 => q 0) = fun _ => -q 0 := rfl
        rw [h_arg]
        dsimp [haagRuelleIndexedTest]
        rw [minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem D.hm D.hM
          (dualModeWavepacket D s₁ α₀ f) t₁ hq0, map_zero, mul_zero]
      rw [h_left0, zero_mul]
  change wightmanIndexedVec D.wightman.WData 2 Φ_two = _
  rw [h_proj]
  congr 1
  have h_vac0 : D.vacuum = wightmanIndexedVec D.wightman.WData 0 (vacuumIndexedSchwartz ι) :=
    (wightmanIndexedVec_vacuum D.wightman.WData).symm
  dsimp [Φ_two, Φ_one]
  rw [h_vac0, ← inner_haagRuelleApply_eq_adj]
  change ⟪haagRuelleVacCreate D s₁ f t₁, haagRuelleVacCreate D s₂ g t₂⟫_ℂ =
    ⟪haagRuelleVacCreate D s₁ f 0, haagRuelleVacCreate D s₂ g 0⟫_ℂ
  rw [haagRuelleVacCreate_time_indep D s₁ f t₁, haagRuelleVacCreate_time_indep D s₂ g t₂]

theorem haagRuelleAdjApply_haagRuelleApply_vacuum_eq_fock
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s₁ s₂ : Fin D.mode.ν) (f g : SmoothWavepacket) (t₁ t₂ : ℝ) :
    wightmanIndexedVec D.wightman.WData 2
        (haagRuelleAdjApply D s₁ f t₁ 1
          (haagRuelleApply D s₂ g t₂ 0 (vacuumIndexedSchwartz ι))) =
      ⟪fockOneParticleVec D.mode.ν s₁ f, fockOneParticleVec D.mode.ν s₂ g⟫_ℂ • D.vacuum := by
  rw [haagRuelleAdjApply_haagRuelleApply_vacuum_eq, inner_haagRuelleVacCreate_eq]

lemma wightmanIndexedVec_indexedPrepend_congr
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {m₁ m₂ : ℕ} {c : ℂ}
    (Ψ₀ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (Φ₁ : IndexedSchwartz ι m₁) (Φ₂ : IndexedSchwartz ι m₂)
    (h_eq : wightmanIndexedVec WData m₁ Φ₁ = c • wightmanIndexedVec WData m₂ Φ₂) :
    wightmanIndexedVec WData (m₁ + 1) (indexedPrepend m₁ Ψ₀ Φ₁) =
      c • wightmanIndexedVec WData (m₂ + 1) (indexedPrepend m₂ Ψ₀ Φ₂) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_inner_wightmanBasis_eq_zero WData fun cfg => ?_
  rcases cfg with ⟨j, α, f_c⟩
  let Χ : IndexedSchwartz ι j := fun γ => if γ = α then f_c.val else 0
  have h_basis : wightmanBasis WData ⟨j, (α, f_c)⟩ = wightmanIndexedVec WData j Χ := by
    rw [← wightmanSchwartzVec_compact WData j α f_c]
    unfold wightmanIndexedVec
    rw [Fintype.sum_eq_single α]
    · simp [Χ]
    · intro γ hne
      simp [Χ, hne]
  have h_adj : ∀ (m : ℕ) (Φ : IndexedSchwartz ι m),
      ⟪wightmanIndexedVec WData j Χ,
        wightmanIndexedVec WData (m + 1) (indexedPrepend m Ψ₀ Φ)⟫_ℂ =
      ⟪wightmanIndexedVec WData (j + 1) (indexedPrepend j (starIndexedTest S Ψ₀) Χ),
        wightmanIndexedVec WData m Φ⟫_ℂ := fun m Φ => by
    rw [← inner_conj_symm, inner_wightmanIndexedVec_indexedPrepend, inner_conj_symm]
  rw [h_basis, inner_sub_right, inner_smul_right, h_adj m₁ Φ₁, h_adj m₂ Φ₂,
    ← inner_smul_right, ← inner_sub_right, h_eq, sub_self, inner_zero_right]

lemma wightmanIndexedVec_indexedPrepend_congr_eq
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {m₁ m₂ : ℕ}
    (Ψ₀ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (Φ₁ : IndexedSchwartz ι m₁) (Φ₂ : IndexedSchwartz ι m₂)
    (h_eq : wightmanIndexedVec WData m₁ Φ₁ = wightmanIndexedVec WData m₂ Φ₂) :
    wightmanIndexedVec WData (m₁ + 1) (indexedPrepend m₁ Ψ₀ Φ₁) =
      wightmanIndexedVec WData (m₂ + 1) (indexedPrepend m₂ Ψ₀ Φ₂) := by
  simpa using wightmanIndexedVec_indexedPrepend_congr WData Ψ₀ Φ₁ Φ₂ (c := 1)
    (by simpa using h_eq)

def schwartzChain : (r : ℕ) →
    (Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) → SchwartzMap (Fin r → Fin 4 → ℝ) ℂ
  | 0, _ => momentumWavepacketSchwartz 0 0
  | k + 1, ψ => schwartzPrepend k (ψ 0) (schwartzChain k (ψ ∘ Fin.succ))

def indexedChain (κ : Type*) : (r : ℕ) →
    (Fin r → κ → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) → IndexedSchwartz κ r
  | 0, _ => vacuumIndexedSchwartz κ
  | k + 1, Ψ => indexedPrepend k (Ψ 0) (indexedChain κ k (Ψ ∘ Fin.succ))

lemma indexedChain_apply (κ : Type*) (r : ℕ)
    (Ψ : Fin r → κ → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (γ : Fin r → κ) :
    indexedChain κ r Ψ γ = schwartzChain r (fun i => Ψ i (γ i)) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    dsimp [indexedChain, schwartzChain, indexedPrepend]
    rw [ih]
    rfl

lemma schwartzChain_update_zero (r : ℕ) (j : Fin r)
    (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzChain r (Function.update ψ j 0) = 0 := by
  induction r with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · dsimp [schwartzChain]
      rw [Function.update_self, schwartzPrepend_zero_left]
    · intro j'
      dsimp [schwartzChain]
      have h_upd : Function.update ψ j'.succ 0 ∘ Fin.succ =
          Function.update (ψ ∘ Fin.succ) j' 0 := by
        ext i x
        by_cases hi : i = j'
        · subst hi; simp
        · simp [Function.update_of_ne hi, Fin.succ_inj.ne.mpr hi]
      rw [h_upd, ih j' (ψ ∘ Fin.succ), schwartzPrepend_zero_right]

lemma schwartzChain_update_add (r : ℕ) (j : Fin r)
    (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (φ₁ φ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzChain r (Function.update ψ j (φ₁ + φ₂)) =
      schwartzChain r (Function.update ψ j φ₁) + schwartzChain r (Function.update ψ j φ₂) := by
  induction r with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · dsimp [schwartzChain]
      have h_tl : ∀ φ, Function.update ψ 0 φ ∘ Fin.succ = ψ ∘ Fin.succ := fun φ => by
        ext i x
        simp
      rw [Function.update_self, Function.update_self, Function.update_self,
        h_tl, h_tl, h_tl, schwartzPrepend_add_left]
    · intro j'
      dsimp [schwartzChain]
      have h0 : ∀ φ, Function.update ψ j'.succ φ 0 = ψ 0 := fun φ =>
        Function.update_of_ne (Fin.succ_ne_zero j').symm _ ψ
      have h_tl : ∀ φ, Function.update ψ j'.succ φ ∘ Fin.succ =
          Function.update (ψ ∘ Fin.succ) j' φ := fun φ => by
        ext i x
        by_cases hi : i = j'
        · subst hi; simp
        · simp [Function.update_of_ne hi, Fin.succ_inj.ne.mpr hi]
      rw [h0, h0, h0, h_tl, h_tl, h_tl, ih j' (ψ ∘ Fin.succ), schwartzPrepend_add_right]

lemma schwartzChain_update_sub (r : ℕ) (j : Fin r)
    (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (φ₁ φ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzChain r (Function.update ψ j (φ₁ - φ₂)) =
      schwartzChain r (Function.update ψ j φ₁) - schwartzChain r (Function.update ψ j φ₂) := by
  induction r with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · dsimp [schwartzChain]
      have h_tl : ∀ φ, Function.update ψ 0 φ ∘ Fin.succ = ψ ∘ Fin.succ := fun φ => by
        ext i x
        simp
      rw [Function.update_self, Function.update_self, Function.update_self,
        h_tl, h_tl, h_tl, schwartzPrepend_sub_left]
    · intro j'
      dsimp [schwartzChain]
      have h0 : ∀ φ, Function.update ψ j'.succ φ 0 = ψ 0 := fun φ =>
        Function.update_of_ne (Fin.succ_ne_zero j').symm _ ψ
      have h_tl : ∀ φ, Function.update ψ j'.succ φ ∘ Fin.succ =
          Function.update (ψ ∘ Fin.succ) j' φ := fun φ => by
        ext i x
        by_cases hi : i = j'
        · subst hi; simp
        · simp [Function.update_of_ne hi, Fin.succ_inj.ne.mpr hi]
      rw [h0, h0, h0, h_tl, h_tl, h_tl, ih j' (ψ ∘ Fin.succ), schwartzPrepend_sub_right]

lemma schwartzChain_update_smul (r : ℕ) (j : Fin r)
    (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (c : ℂ) (φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzChain r (Function.update ψ j (c • φ)) =
      c • schwartzChain r (Function.update ψ j φ) := by
  induction r with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · dsimp [schwartzChain]
      have h_tl : ∀ φ', Function.update ψ 0 φ' ∘ Fin.succ = ψ ∘ Fin.succ := fun φ' => by
        ext i x
        simp
      rw [Function.update_self, Function.update_self, h_tl, h_tl, schwartzPrepend_smul_left]
    · intro j'
      dsimp [schwartzChain]
      have h0 : ∀ φ', Function.update ψ j'.succ φ' 0 = ψ 0 := fun φ' =>
        Function.update_of_ne (Fin.succ_ne_zero j').symm _ ψ
      have h_tl : ∀ φ', Function.update ψ j'.succ φ' ∘ Fin.succ =
          Function.update (ψ ∘ Fin.succ) j' φ' := fun φ' => by
        ext i x
        by_cases hi : i = j'
        · subst hi; simp
        · simp [Function.update_of_ne hi, Fin.succ_inj.ne.mpr hi]
      rw [h0, h0, h_tl, h_tl, ih j' (ψ ∘ Fin.succ), schwartzPrepend_smul_right]

lemma schwartzChain_update_sum {κ : Type*} (r : ℕ) (j : Fin r)
    (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (s : Finset κ)
    (φ : κ → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzChain r (Function.update ψ j (∑ a ∈ s, φ a)) =
      ∑ a ∈ s, schwartzChain r (Function.update ψ j (φ a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact schwartzChain_update_zero r j ψ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, schwartzChain_update_add, ih]

omit [Fintype ι] [DecidableEq ι] in
lemma indexedChain_update_eq (r : ℕ) (j : Fin r)
    (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (Θ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (γ : Fin r → ι) :
    indexedChain ι r (Function.update Ψ j Θ) γ =
      schwartzChain r (Function.update (fun i => Ψ i (γ i)) j (Θ (γ j))) := by
  rw [indexedChain_apply]
  congr 1
  ext i x
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi]

lemma wightmanIndexedVec_indexedChain_update_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (r : ℕ) (j : Fin r)
    (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j 0)) = 0 := by
  unfold wightmanIndexedVec
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [indexedChain_update_eq r j Ψ 0 γ]
  change wightmanSchwartzVec WData r γ (schwartzChain r (Function.update _ j 0)) = 0
  rw [schwartzChain_update_zero, map_zero]

lemma wightmanIndexedVec_indexedChain_update_add
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (r : ℕ) (j : Fin r)
    (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (Θ₁ Θ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j (Θ₁ + Θ₂))) =
      wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j Θ₁)) +
        wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j Θ₂)) := by
  unfold wightmanIndexedVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [indexedChain_update_eq r j Ψ (Θ₁ + Θ₂) γ, indexedChain_update_eq r j Ψ Θ₁ γ,
    indexedChain_update_eq r j Ψ Θ₂ γ]
  change wightmanSchwartzVec WData r γ
      (schwartzChain r (Function.update (fun i => Ψ i (γ i)) j (Θ₁ (γ j) + Θ₂ (γ j)))) = _
  rw [schwartzChain_update_add, map_add]

lemma wightmanIndexedVec_indexedChain_update_sub
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (r : ℕ) (j : Fin r)
    (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (Θ₁ Θ₂ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j (Θ₁ - Θ₂))) =
      wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j Θ₁)) -
        wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j Θ₂)) := by
  unfold wightmanIndexedVec
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [indexedChain_update_eq r j Ψ (Θ₁ - Θ₂) γ, indexedChain_update_eq r j Ψ Θ₁ γ,
    indexedChain_update_eq r j Ψ Θ₂ γ]
  change wightmanSchwartzVec WData r γ
      (schwartzChain r (Function.update (fun i => Ψ i (γ i)) j (Θ₁ (γ j) - Θ₂ (γ j)))) = _
  rw [schwartzChain_update_sub, map_sub]

lemma wightmanIndexedVec_indexedChain_update_smul
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (r : ℕ) (j : Fin r)
    (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (c : ℂ) (Θ : ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j (c • Θ))) =
      c • wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j Θ)) := by
  unfold wightmanIndexedVec
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [indexedChain_update_eq r j Ψ (c • Θ) γ, indexedChain_update_eq r j Ψ Θ γ]
  change wightmanSchwartzVec WData r γ
      (schwartzChain r (Function.update (fun i => Ψ i (γ i)) j (c • Θ (γ j)))) = _
  rw [schwartzChain_update_smul, map_smul]

lemma wightmanIndexedVec_indexedChain_update_sum
    {κ : Type*} {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (r : ℕ) (j : Fin r)
    (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (s : Finset κ)
    (Θ : κ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j (∑ a ∈ s, Θ a))) =
      ∑ a ∈ s, wightmanIndexedVec WData r (indexedChain ι r (Function.update Ψ j (Θ a))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact wightmanIndexedVec_indexedChain_update_zero WData r j Ψ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      wightmanIndexedVec_indexedChain_update_add, ih]

lemma wightmanIndexedVec_indexedChain_congr_cast
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (Ψ₁ : Fin n₁ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (Ψ₂ : Fin n₂ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hΨ : ∀ i : Fin n₁, Ψ₁ i = Ψ₂ (Fin.cast h i)) :
    wightmanIndexedVec WData n₁ (indexedChain ι n₁ Ψ₁) =
      wightmanIndexedVec WData n₂ (indexedChain ι n₂ Ψ₂) := by
  subst h
  have heq : Ψ₁ = Ψ₂ := funext hΨ
  subst heq
  rfl

lemma wightmanIndexedVec_indexedChain_contract_right
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (p m₁ : ℕ) {c : ℂ}
    (Ψ : Fin (p + m₁) → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (h_tail : wightmanIndexedVec WData m₁
        (indexedChain ι m₁ (fun u => Ψ (Fin.natAdd p u))) =
      c • wightmanVacuum WData) :
    wightmanIndexedVec WData (p + m₁) (indexedChain ι (p + m₁) Ψ) =
      c • wightmanIndexedVec WData p (indexedChain ι p (fun i => Ψ (Fin.castAdd m₁ i))) := by
  induction p with
  | zero =>
    have h0 : wightmanIndexedVec WData (0 + m₁) (indexedChain ι (0 + m₁) Ψ) =
        wightmanIndexedVec WData m₁ (indexedChain ι m₁ (fun u => Ψ (Fin.natAdd 0 u))) :=
      wightmanIndexedVec_indexedChain_congr_cast WData (Nat.zero_add m₁) Ψ
        (fun u => Ψ (Fin.natAdd 0 u)) fun i => by
          congr 1
          ext
          simp
    rw [h0, h_tail]
    change c • wightmanVacuum WData =
      c • wightmanIndexedVec WData 0 (vacuumIndexedSchwartz ι)
    rw [wightmanIndexedVec_vacuum]
  | succ k ih =>
    have h_len : (k + 1) + m₁ = (k + m₁) + 1 := by omega
    let Ψ_cast : Fin ((k + m₁) + 1) → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
      fun j => Ψ (Fin.cast h_len.symm j)
    have h_lhs_eq :
        wightmanIndexedVec WData ((k + 1) + m₁) (indexedChain ι ((k + 1) + m₁) Ψ) =
          wightmanIndexedVec WData ((k + m₁) + 1) (indexedChain ι ((k + m₁) + 1) Ψ_cast) :=
      wightmanIndexedVec_indexedChain_congr_cast WData h_len Ψ Ψ_cast fun i =>
        congrArg Ψ (by ext; rfl)
    have h_0 : Ψ_cast 0 = Ψ 0 := congrArg Ψ (by ext; rfl)
    have h_tail_fn : (fun u => (Ψ_cast ∘ Fin.succ) (Fin.natAdd k u)) =
        fun u => Ψ (Fin.natAdd (k + 1) u) := funext fun u => by
      dsimp [Ψ_cast]
      exact congrArg Ψ (by ext; dsimp; omega)
    have h_tail' : wightmanIndexedVec WData m₁
        (indexedChain ι m₁ (fun u => (Ψ_cast ∘ Fin.succ) (Fin.natAdd k u))) =
        c • wightmanVacuum WData := by
      rw [h_tail_fn]
      exact h_tail
    have h_ih := ih (Ψ_cast ∘ Fin.succ) h_tail'
    have h_step := wightmanIndexedVec_indexedPrepend_congr WData (Ψ_cast 0)
      (indexedChain ι (k + m₁) (Ψ_cast ∘ Fin.succ))
      (indexedChain ι k (fun i => (Ψ_cast ∘ Fin.succ) (Fin.castAdd m₁ i))) h_ih
    have h_rhs_fn :
        indexedPrepend k (Ψ_cast 0)
          (indexedChain ι k (fun i => (Ψ_cast ∘ Fin.succ) (Fin.castAdd m₁ i))) =
        indexedChain ι (k + 1) (fun i => Ψ (Fin.castAdd m₁ i)) := by
      dsimp [indexedChain]
      rw [h_0]
      congr 2
    rw [h_lhs_eq]
    change wightmanIndexedVec WData (k + m₁ + 1)
        (indexedPrepend (k + m₁) (Ψ_cast 0) (indexedChain ι (k + m₁) (Ψ_cast ∘ Fin.succ))) =
      c • wightmanIndexedVec WData (k + 1) (indexedChain ι (k + 1) fun i => Ψ (Fin.castAdd m₁ i))
    rw [h_step, h_rhs_fn]

lemma wightmanIndexedVec_indexedChain_swap_adj
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {η : ℂ} (hloc : LocalCommutativity η WData.W)
    (r : ℕ) (i : Fin r) (hi : i.val + 1 < r)
    (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hsp : ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
      x₁ ∈ tsupport (Ψ i α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
      x₂ ∈ tsupport (Ψ ⟨i.val + 1, hi⟩ α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
      is_spacelike (x₁ 0 - x₂ 0)) :
    wightmanIndexedVec WData r (indexedChain ι r Ψ) =
      η • wightmanIndexedVec WData r
        (indexedChain ι r (Ψ ∘ Equiv.swap i ⟨i.val + 1, hi⟩)) := by
  induction r with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases (motive := fun j : Fin (k + 1) =>
      ∀ (hj : j.val + 1 < k + 1)
        (Φ : Fin (k + 1) → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ),
      (∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
        x₁ ∈ tsupport (Φ j α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        x₂ ∈ tsupport (Φ ⟨j.val + 1, hj⟩ α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        is_spacelike (x₁ 0 - x₂ 0)) →
      wightmanIndexedVec WData (k + 1) (indexedChain ι (k + 1) Φ) =
        η • wightmanIndexedVec WData (k + 1)
          (indexedChain ι (k + 1) (Φ ∘ Equiv.swap j ⟨j.val + 1, hj⟩))) ?_ ?_ i hi Ψ hsp
    · intro hj Φ hsp0
      rcases k with _ | k'
      · simp at hj
      · have h_sw := wightmanIndexedVec_indexedPrepend_swap_of_spacelike WData hloc
          (Φ 0) (Φ ⟨0 + 1, hj⟩) hsp0 k' (indexedChain ι k' ((Φ ∘ Fin.succ) ∘ Fin.succ))
        have h_rhs_eq :
            indexedPrepend (k' + 1) (Φ ⟨0 + 1, hj⟩)
              (indexedPrepend k' (Φ 0) (indexedChain ι k' ((Φ ∘ Fin.succ) ∘ Fin.succ))) =
            indexedChain ι (k' + 2) (Φ ∘ Equiv.swap 0 ⟨0 + 1, hj⟩) := by
          have h_p0 : Φ ⟨0 + 1, hj⟩ = (Φ ∘ Equiv.swap (0 : Fin (k' + 2)) ⟨0 + 1, hj⟩) 0 := by
            simp [Equiv.swap_apply_left]
          have h_p1 : Φ 0 = (Φ ∘ Equiv.swap (0 : Fin (k' + 2)) ⟨0 + 1, hj⟩) (Fin.succ 0) := by
            have h1 : (Fin.succ 0 : Fin (k' + 2)) = ⟨0 + 1, hj⟩ := rfl
            rw [Function.comp_apply, h1, Equiv.swap_apply_right]
          have h_tl : (Φ ∘ Fin.succ) ∘ Fin.succ =
              ((Φ ∘ Equiv.swap (0 : Fin (k' + 2)) ⟨0 + 1, hj⟩) ∘ Fin.succ) ∘ Fin.succ := by
            funext u α
            ext x
            have hne0 : u.succ.succ ≠ (0 : Fin (k' + 2)) := Fin.succ_ne_zero _
            have hne1 : u.succ.succ ≠ ⟨0 + 1, hj⟩ := fun h => by
              have hv := congrArg Fin.val h
              simp at hv
            change Φ u.succ.succ α x =
              Φ (Equiv.swap (0 : Fin (k' + 2)) ⟨0 + 1, hj⟩ u.succ.succ) α x
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
          change indexedPrepend (k' + 1) (Φ ⟨0 + 1, hj⟩)
              (indexedPrepend k' (Φ 0) (indexedChain ι k' ((Φ ∘ Fin.succ) ∘ Fin.succ))) =
            indexedPrepend (k' + 1) ((Φ ∘ Equiv.swap (0 : Fin (k' + 2)) ⟨0 + 1, hj⟩) 0)
              (indexedPrepend k'
                ((Φ ∘ Equiv.swap (0 : Fin (k' + 2)) ⟨0 + 1, hj⟩) (Fin.succ 0))
                (indexedChain ι k'
                  (((Φ ∘ Equiv.swap (0 : Fin (k' + 2)) ⟨0 + 1, hj⟩) ∘ Fin.succ) ∘ Fin.succ)))
          rw [← h_p0, ← h_p1, ← h_tl]
        exact h_sw.trans (congrArg (fun X => η • wightmanIndexedVec WData (k' + 2) X) h_rhs_eq)
    · intro j' hj' Φ hsp_s
      have hj_k : j'.val + 1 < k := Nat.succ_lt_succ_iff.mp hj'
      have hsp' : ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
          x₁ ∈ tsupport ((Φ ∘ Fin.succ) j' α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
          x₂ ∈ tsupport ((Φ ∘ Fin.succ) ⟨j'.val + 1, hj_k⟩ α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
          is_spacelike (x₁ 0 - x₂ 0) := fun α₁ α₂ x₁ x₂ hx₁ hx₂ =>
        hsp_s α₁ α₂ x₁ x₂ hx₁ hx₂
      have h_ih := ih j' hj_k (Φ ∘ Fin.succ) hsp'
      have h_p := wightmanIndexedVec_indexedPrepend_congr WData (Φ 0)
        (indexedChain ι k (Φ ∘ Fin.succ))
        (indexedChain ι k ((Φ ∘ Fin.succ) ∘ Equiv.swap j' ⟨j'.val + 1, hj_k⟩)) h_ih
      have h_rhs_eq :
          indexedPrepend k (Φ 0)
            (indexedChain ι k ((Φ ∘ Fin.succ) ∘ Equiv.swap j' ⟨j'.val + 1, hj_k⟩)) =
          indexedChain ι (k + 1) (Φ ∘ Equiv.swap j'.succ ⟨j'.succ.val + 1, hj'⟩) := by
        have hne0 : (0 : Fin (k + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
        have hne1 : (0 : Fin (k + 1)) ≠ ⟨j'.succ.val + 1, hj'⟩ := fun h => by
          have hv := congrArg Fin.val h
          simp at hv
        have h0 : Φ 0 = (Φ ∘ Equiv.swap j'.succ ⟨j'.succ.val + 1, hj'⟩) 0 := by
          rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        have h_tl : (Φ ∘ Fin.succ) ∘ Equiv.swap j' ⟨j'.val + 1, hj_k⟩ =
            (Φ ∘ Equiv.swap j'.succ ⟨j'.succ.val + 1, hj'⟩) ∘ Fin.succ := by
          ext u α x
          change Φ (Fin.succ (Equiv.swap j' ⟨j'.val + 1, hj_k⟩ u)) α x =
            Φ (Equiv.swap j'.succ ⟨j'.succ.val + 1, hj'⟩ (Fin.succ u)) α x
          congr 2
          by_cases hu0 : u = j'
          · subst hu0
            rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
            rfl
          · by_cases hu1 : u = ⟨j'.val + 1, hj_k⟩
            · subst hu1
              rw [Equiv.swap_apply_right]
              have hu_eq : (Fin.succ ⟨j'.val + 1, hj_k⟩ : Fin (k + 1)) =
                  ⟨j'.succ.val + 1, hj'⟩ := by
                ext; simp
              rw [hu_eq, Equiv.swap_apply_right]
            · have hsu0 : Fin.succ u ≠ j'.succ := Fin.succ_inj.ne.mpr hu0
              have hsu1 : Fin.succ u ≠ ⟨j'.succ.val + 1, hj'⟩ := fun h => by
                apply hu1
                ext
                have hv := congrArg Fin.val h
                simpa using hv
              rw [Equiv.swap_apply_of_ne_of_ne hu0 hu1, Equiv.swap_apply_of_ne_of_ne hsu0 hsu1]
        change indexedPrepend k (Φ 0)
            (indexedChain ι k ((Φ ∘ Fin.succ) ∘ Equiv.swap j' ⟨j'.val + 1, hj_k⟩)) =
          indexedPrepend k ((Φ ∘ Equiv.swap j'.succ ⟨j'.succ.val + 1, hj'⟩) 0)
            (indexedChain ι k ((Φ ∘ Equiv.swap j'.succ ⟨j'.succ.val + 1, hj'⟩) ∘ Fin.succ))
        rw [h0, h_tl]
      exact h_p.trans (congrArg (fun X => η • wightmanIndexedVec WData (k + 1) X) h_rhs_eq)

lemma wightmanIndexedVec_indexedChain_perm_of_pairwise_spacelike
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {η : ℂ} (hloc : LocalCommutativity η WData.W)
    (r : ℕ) (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hsp : Pairwise fun i j : Fin r => ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
      x₁ ∈ tsupport (Ψ i α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
      x₂ ∈ tsupport (Ψ j α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
      is_spacelike (x₁ 0 - x₂ 0))
    (σ : Equiv.Perm (Fin r)) :
    wightmanIndexedVec WData r (indexedChain ι r Ψ) =
      η ^ permInversions σ • wightmanIndexedVec WData r (indexedChain ι r (Ψ ∘ σ)) := by
  suffices h_ind : ∀ (k : ℕ) (σ : Equiv.Perm (Fin r)), permInversions σ = k →
      ∀ (Φ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ),
        (Pairwise fun i j : Fin r => ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
          x₁ ∈ tsupport (Φ i α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
          x₂ ∈ tsupport (Φ j α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
          is_spacelike (x₁ 0 - x₂ 0)) →
        wightmanIndexedVec WData r (indexedChain ι r Φ) =
          η ^ k • wightmanIndexedVec WData r (indexedChain ι r (Φ ∘ σ)) from
    h_ind (permInversions σ) σ rfl Ψ hsp
  intro k
  induction k with
  | zero =>
    intro σ hk Φ _
    have hσ1 : σ = 1 := perm_eq_one_of_permInversions_zero hk
    subst hσ1
    simp
  | succ m ih =>
    intro σ hk Φ hΦ
    have hpos : 0 < permInversions σ := by omega
    obtain ⟨i, hi, hinv⟩ := exists_adjacent_inversion_of_pos hpos
    let s : Equiv.Perm (Fin r) := Equiv.swap i ⟨i.val + 1, hi⟩
    let τ : Equiv.Perm (Fin r) := σ * s
    have hτ_inv : permInversions τ = m := by
      have h_step := permInversions_mul_adjacent_swap σ i hi hinv
      change permInversions σ = permInversions τ + 1 at h_step
      omega
    have h1 := ih τ hτ_inv Φ hΦ
    have h_ne : τ i ≠ τ ⟨i.val + 1, hi⟩ :=
      τ.injective.ne (fun h => by have hv := congrArg Fin.val h; simp at hv)
    have h_sw := wightmanIndexedVec_indexedChain_swap_adj WData hloc r i hi (Φ ∘ τ)
      (hΦ h_ne)
    rw [h1, h_sw, smul_smul, pow_succ]
    have hτs : (Φ ∘ τ) ∘ Equiv.swap i ⟨i.val + 1, hi⟩ = Φ ∘ σ := by
      ext u α x
      change Φ (τ (s u)) α x = Φ (σ u) α x
      congr 2
      change (σ * (s * s)) u = σ u
      simp [s, Equiv.swap_mul_self]
    rw [hτs]

lemma wightmanIndexedVec_indexedChain_move_right
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {η : ℂ} (hloc : LocalCommutativity η WData.W)
    (r : ℕ) (Ψ : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (j : Fin r) (m : ℕ) (hm : j.val + m < r)
    (hsp : ∀ u : Fin m, ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
      x₁ ∈ tsupport (Ψ j α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
      x₂ ∈ tsupport (Ψ ⟨j.val + 1 + u.val, by omega⟩ α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
      is_spacelike (x₁ 0 - x₂ 0)) :
    ∃ σ : Equiv.Perm (Fin r),
      (σ ⟨j.val + m, hm⟩ = j ∧
        (∀ a : Fin r, a.val < j.val → σ a = a) ∧
        (∀ u : Fin m, σ ⟨j.val + u.val, by omega⟩ = ⟨j.val + 1 + u.val, by omega⟩) ∧
        (∀ a : Fin r, j.val + m < a.val → σ a = a)) ∧
      wightmanIndexedVec WData r (indexedChain ι r Ψ) =
        η ^ m • wightmanIndexedVec WData r (indexedChain ι r (Ψ ∘ σ)) := by
  induction m with
  | zero =>
    refine ⟨1, ⟨rfl, fun _ _ => rfl, fun u => u.elim0, fun _ _ => rfl⟩, by simp⟩
  | succ k ih =>
    have hk : j.val + k < r := by omega
    obtain ⟨σ_k, ⟨hσ_j, hσ_lt, hσ_mid, hσ_gt⟩, hvec_k⟩ :=
      ih hk fun u => hsp ⟨u.val, by omega⟩
    let pos_k : Fin r := ⟨j.val + k, hk⟩
    let pos_next : Fin r := ⟨pos_k.val + 1, by dsimp [pos_k]; omega⟩
    let sw : Equiv.Perm (Fin r) := Equiv.swap pos_k pos_next
    have hsp_adj : ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
        x₁ ∈ tsupport ((Ψ ∘ σ_k) pos_k α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        x₂ ∈ tsupport ((Ψ ∘ σ_k) pos_next α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
        is_spacelike (x₁ 0 - x₂ 0) := by
      have h_lhs : σ_k pos_k = j := hσ_j
      have h_rhs : σ_k pos_next = ⟨j.val + 1 + k, by omega⟩ := by
        rw [hσ_gt pos_next (by dsimp [pos_next, pos_k]; omega)]
        ext
        dsimp [pos_next, pos_k]
        omega
      intro α₁ α₂ x₁ x₂ hx₁ hx₂
      rw [Function.comp_apply, h_lhs] at hx₁
      rw [Function.comp_apply, h_rhs] at hx₂
      exact hsp ⟨k, Nat.lt_succ_self k⟩ α₁ α₂ x₁ x₂ hx₁ hx₂
    have h_step := wightmanIndexedVec_indexedChain_swap_adj WData hloc r pos_k
      (by dsimp [pos_k]; exact hm) (Ψ ∘ σ_k) hsp_adj
    refine ⟨σ_k * sw, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · change σ_k (sw ⟨j.val + (k + 1), hm⟩) = j
      have h_eq : (⟨j.val + (k + 1), hm⟩ : Fin r) = pos_next := by
        ext; simp [pos_next, pos_k]; omega
      rw [h_eq, Equiv.swap_apply_right]
      exact hσ_j
    · intro a ha
      have hne1 : a ≠ pos_k := fun h => by have hv := congrArg Fin.val h; simp [pos_k] at hv; omega
      have hne2 : a ≠ pos_next := fun h => by
        have hv := congrArg Fin.val h; simp [pos_next, pos_k] at hv; omega
      change σ_k (sw a) = a
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact hσ_lt a ha
    · intro u
      by_cases hu : u.val < k
      · have hne1 : (⟨j.val + u.val, by omega⟩ : Fin r) ≠ pos_k := fun h => by
          have hv := congrArg Fin.val h; simp [pos_k] at hv; omega
        have hne2 : (⟨j.val + u.val, by omega⟩ : Fin r) ≠ pos_next := fun h => by
          have hv := congrArg Fin.val h; simp [pos_next, pos_k] at hv; omega
        change σ_k (sw ⟨j.val + u.val, by omega⟩) = ⟨j.val + 1 + u.val, by omega⟩
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact hσ_mid ⟨u.val, hu⟩
      · have huk : u.val = k := by omega
        have h_eq : (⟨j.val + u.val, by omega⟩ : Fin r) = pos_k := by ext; simp [pos_k, huk]
        change σ_k (sw ⟨j.val + u.val, by omega⟩) = ⟨j.val + 1 + u.val, by omega⟩
        rw [h_eq, Equiv.swap_apply_left]
        refine Eq.trans (hσ_gt pos_next (by dsimp [pos_next, pos_k]; omega)) ?_
        ext; simp [pos_next, pos_k, huk]; omega
    · intro a ha
      have hne1 : a ≠ pos_k := fun h => by have hv := congrArg Fin.val h; simp [pos_k] at hv; omega
      have hne2 : a ≠ pos_next := fun h => by
        have hv := congrArg Fin.val h; simp [pos_next, pos_k] at hv; omega
      change σ_k (sw a) = a
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact hσ_gt a (by omega)
    · rw [hvec_k, h_step, smul_smul, pow_succ]
      rfl

def schwartzSeminormBoxSum (l d : ℕ) (φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) : ℝ :=
  ∑ l' ∈ Finset.range (l + 1), ∑ d' ∈ Finset.range (d + 1), SchwartzMap.seminorm ℝ l' d' φ

lemma schwartzSeminormBoxSum_nonneg (l d : ℕ) (φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    0 ≤ schwartzSeminormBoxSum l d φ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _

lemma seminorm_le_schwartzSeminormBoxSum {l d l' d' : ℕ} (hl : l' ≤ l) (hd : d' ≤ d)
    (φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    SchwartzMap.seminorm ℝ l' d' φ ≤ schwartzSeminormBoxSum l d φ := by
  unfold schwartzSeminormBoxSum
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
      Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  exact Finset.single_le_sum (fun _ _ => apply_nonneg _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))

lemma schwartzSeminormBoxSum_mono {l₁ l₂ d₁ d₂ : ℕ} (hl : l₁ ≤ l₂) (hd : d₁ ≤ d₂)
    (φ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzSeminormBoxSum l₁ d₁ φ ≤ schwartzSeminormBoxSum l₂ d₂ φ := by
  unfold schwartzSeminormBoxSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hl))
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) |>.trans ?_
  refine Finset.sum_le_sum fun _ _ => ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hd))
    fun _ _ _ => apply_nonneg _ _

lemma seminorm_schwartzChain_le (r l d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ),
      SchwartzMap.seminorm ℝ l d (schwartzChain r ψ) ≤
        C * ∏ i : Fin r, schwartzSeminormBoxSum l d (ψ i) := by
  induction r generalizing l d with
  | zero =>
    refine ⟨SchwartzMap.seminorm ℝ l d (momentumWavepacketSchwartz 0 0),
      apply_nonneg _ _, fun ψ => ?_⟩
    rw [Fin.prod_univ_zero, mul_one]
    rfl
  | succ k ih =>
    have h_ih0 : ∀ q : Fin (d + 1), ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ ψ : Fin k → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ,
          SchwartzMap.seminorm ℝ 0 (d - q.val) (schwartzChain k ψ) ≤
            C₀ * ∏ i : Fin k, schwartzSeminormBoxSum 0 (d - q.val) (ψ i) :=
      fun q => ih 0 (d - q.val)
    have h_ihl : ∀ q : Fin (d + 1), ∃ Cl : ℝ, 0 ≤ Cl ∧
        ∀ ψ : Fin k → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ,
          SchwartzMap.seminorm ℝ l (d - q.val) (schwartzChain k ψ) ≤
            Cl * ∏ i : Fin k, schwartzSeminormBoxSum l (d - q.val) (ψ i) :=
      fun q => ih l (d - q.val)
    choose C₀ hC₀_nn hC₀_bd using h_ih0
    choose Cl hCl_nn hCl_bd using h_ihl
    let C : ℝ := ∑ q : Fin (d + 1), (d.choose q.val : ℝ) * (C₀ q + Cl q)
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun q _ =>
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hC₀_nn q) (hCl_nn q))
    refine ⟨C, hC_nn, fun ψ => ?_⟩
    dsimp [schwartzChain]
    refine (seminorm_schwartzPrepend_le k l d (ψ 0) (schwartzChain k (ψ ∘ Fin.succ))).trans ?_
    rw [← Fin.sum_univ_eq_sum_range, Fin.prod_univ_succ]
    let P : ℝ := ∏ i : Fin k, schwartzSeminormBoxSum l d (ψ i.succ)
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ => schwartzSeminormBoxSum_nonneg _ _ _
    have hB0_nn : 0 ≤ schwartzSeminormBoxSum l d (ψ 0) := schwartzSeminormBoxSum_nonneg _ _ _
    have h_sum_le :
        (∑ q : Fin (d + 1), (d.choose q.val : ℝ) *
          (SchwartzMap.seminorm ℝ l q.val (ψ 0) *
              SchwartzMap.seminorm ℝ 0 (d - q.val) (schwartzChain k (ψ ∘ Fin.succ)) +
            SchwartzMap.seminorm ℝ 0 q.val (ψ 0) *
              SchwartzMap.seminorm ℝ l (d - q.val) (schwartzChain k (ψ ∘ Fin.succ)))) ≤
        ∑ q : Fin (d + 1), ((d.choose q.val : ℝ) * (C₀ q + Cl q)) *
          (schwartzSeminormBoxSum l d (ψ 0) * P) := by
      refine Finset.sum_le_sum fun q _ => ?_
      have hq_le : q.val ≤ d := Nat.lt_succ_iff.mp q.isLt
      have h_psi_l := seminorm_le_schwartzSeminormBoxSum (l := l) (d := d) le_rfl hq_le (ψ 0)
      have h_psi_0 :=
        seminorm_le_schwartzSeminormBoxSum (l := l) (d := d) (Nat.zero_le l) hq_le (ψ 0)
      have h_p0 : (∏ i : Fin k, schwartzSeminormBoxSum 0 (d - q.val) (ψ i.succ)) ≤ P :=
        Finset.prod_le_prod₀ (fun _ _ => schwartzSeminormBoxSum_nonneg _ _ _)
          fun i _ => schwartzSeminormBoxSum_mono (Nat.zero_le l) (Nat.sub_le d q.val) (ψ i.succ)
      have h_pl : (∏ i : Fin k, schwartzSeminormBoxSum l (d - q.val) (ψ i.succ)) ≤ P :=
        Finset.prod_le_prod₀ (fun _ _ => schwartzSeminormBoxSum_nonneg _ _ _)
          fun i _ => schwartzSeminormBoxSum_mono le_rfl (Nat.sub_le d q.val) (ψ i.succ)
      have h_sc0 := (hC₀_bd q (ψ ∘ Fin.succ)).trans
        (mul_le_mul_of_nonneg_left h_p0 (hC₀_nn q))
      have h_scl := (hCl_bd q (ψ ∘ Fin.succ)).trans
        (mul_le_mul_of_nonneg_left h_pl (hCl_nn q))
      have ht1 := mul_le_mul h_psi_l h_sc0 (apply_nonneg _ _) hB0_nn
      have ht2 := mul_le_mul h_psi_0 h_scl (apply_nonneg _ _) hB0_nn
      have h_add : SchwartzMap.seminorm ℝ l q.val (ψ 0) *
            SchwartzMap.seminorm ℝ 0 (d - q.val) (schwartzChain k (ψ ∘ Fin.succ)) +
          SchwartzMap.seminorm ℝ 0 q.val (ψ 0) *
            SchwartzMap.seminorm ℝ l (d - q.val) (schwartzChain k (ψ ∘ Fin.succ)) ≤
          (C₀ q + Cl q) * (schwartzSeminormBoxSum l d (ψ 0) * P) := by
        linarith
      calc (d.choose q.val : ℝ) *
            (SchwartzMap.seminorm ℝ l q.val (ψ 0) *
                SchwartzMap.seminorm ℝ 0 (d - q.val) (schwartzChain k (ψ ∘ Fin.succ)) +
              SchwartzMap.seminorm ℝ 0 q.val (ψ 0) *
                SchwartzMap.seminorm ℝ l (d - q.val) (schwartzChain k (ψ ∘ Fin.succ)))
          ≤ (d.choose q.val : ℝ) * ((C₀ q + Cl q) * (schwartzSeminormBoxSum l d (ψ 0) * P)) :=
            mul_le_mul_of_nonneg_left h_add (Nat.cast_nonneg _)
        _ = _ := by ring
    exact h_sum_le.trans (le_of_eq (Finset.sum_mul _ _ _).symm)

lemma seminorm_schwartzConj_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l d : ℕ) (φ : SchwartzMap E ℂ) :
    SchwartzMap.seminorm ℝ l d (schwartzConj φ) ≤
      ‖Complex.conjCLE.toContinuousLinearMap‖ * SchwartzMap.seminorm ℝ l d φ := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  refine SchwartzMap.seminorm_le_bound ℝ l d (schwartzConj φ)
    (mul_nonneg (norm_nonneg L) (apply_nonneg _ _)) fun x => ?_
  have h_cd : ContDiffAt ℝ (⊤ : ℕ∞) (φ : E → ℂ) x := φ.smooth'.contDiffAt
  have h_fn : (schwartzConj φ : E → ℂ) = L ∘ (φ : E → ℂ) := rfl
  rw [h_fn, L.iteratedFDeriv_comp_left h_cd (WithTop.coe_le_coe.mpr le_top)]
  have h_op := L.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ d (φ : E → ℂ) x)
  calc ‖x‖ ^ l * ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ d (φ : E → ℂ) x)‖
      ≤ ‖x‖ ^ l * (‖L‖ * ‖iteratedFDeriv ℝ d (φ : E → ℂ) x‖) :=
        mul_le_mul_of_nonneg_left h_op (by positivity)
    _ = ‖L‖ * (‖x‖ ^ l * ‖iteratedFDeriv ℝ d (φ : E → ℂ) x‖) := by ring
    _ ≤ ‖L‖ * SchwartzMap.seminorm ℝ l d φ :=
        mul_le_mul_of_nonneg_left (φ.le_seminorm ℝ l d x) (norm_nonneg L)

lemma norm_wightmanSchwartzVec_le_seminorms
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (r : ℕ) (α : Fin r → ι) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ F : SchwartzMap (Fin r → Fin 4 → ℝ) ℂ,
        ‖wightmanSchwartzVec WData r α F‖ ≤ C * ∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2 F := by
  have h_with := schwartz_withSeminorms ℝ (Fin r → Fin 4 → ℝ) ℂ
  let T := (wightmanSchwartzVec WData r α).toLinearMap.restrictScalars ℝ
  let q_sem : Seminorm ℝ (SchwartzMap (Fin r → Fin 4 → ℝ) ℂ) :=
    (normSeminorm ℝ (WightmanHilbert WData)).comp T
  have hq_cont : Continuous q_sem :=
    continuous_norm.comp (wightmanSchwartzVec WData r α).continuous
  obtain ⟨s, C₀, _, h_bd⟩ := Seminorm.bound_of_continuous h_with q_sem hq_cont
  refine ⟨s, (C₀ : ℝ), NNReal.coe_nonneg C₀, fun F => ?_⟩
  have h1 : ‖wightmanSchwartzVec WData r α F‖ ≤
      (C₀ : ℝ) * (s.sup (schwartzSeminormFamily ℝ (Fin r → Fin 4 → ℝ) ℂ)) F := by
    have h_le := h_bd F
    exact le_trans h_le (le_of_eq (NNReal.smul_def _ _))
  have h2 : (s.sup (schwartzSeminormFamily ℝ (Fin r → Fin 4 → ℝ) ℂ)) F ≤
      ∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2 F := by
    refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun p _ => apply_nonneg _ _)
      fun p hp => ?_
    rw [SchwartzMap.schwartzSeminormFamily_apply]
    exact Finset.single_le_sum (fun p' _ => apply_nonneg (SchwartzMap.seminorm ℝ p'.1 p'.2) F) hp
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg C₀))

lemma seminorm_finset_sum_le {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l d : ℕ) (s : Finset κ) (φ : κ → SchwartzMap E ℂ) :
    SchwartzMap.seminorm ℝ l d (∑ a ∈ s, φ a) ≤ ∑ a ∈ s, SchwartzMap.seminorm ℝ l d (φ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add (SchwartzMap.seminorm ℝ l d) _ _).trans (add_le_add le_rfl ih)

lemma seminorm_complex_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l d : ℕ) (c : ℂ) (φ : SchwartzMap E ℂ) :
    SchwartzMap.seminorm ℝ l d (c • φ) = ‖c‖ * SchwartzMap.seminorm ℝ l d φ :=
  map_smul_eq_mul (SchwartzMap.seminorm ℂ l d) c φ

def IndexedTestPolyGrowth (Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) : Prop :=
  ∀ (α : ι) (l d : ℕ), ∃ (deg : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ t : ℝ, SchwartzMap.seminorm ℝ l d (Ψ t α) ≤ C * (1 + |t|) ^ deg

def IndexedTestRapidDecay (Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) : Prop :=
  ∀ (α : ι) (l d N : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, SchwartzMap.seminorm ℝ l d (Ψ t α) * (1 + |t|) ^ N ≤ C

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestPolyGrowth_of_rapidDecay
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestRapidDecay Ψ) : IndexedTestPolyGrowth Ψ := by
  intro α l d
  obtain ⟨C, hC_nn, hC⟩ := h α l d 0
  refine ⟨0, C, hC_nn, fun t => ?_⟩
  simpa [pow_zero] using hC t

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestPolyGrowth_sub
    {Ψ₁ Ψ₂ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h₁ : IndexedTestPolyGrowth Ψ₁) (h₂ : IndexedTestPolyGrowth Ψ₂) :
    IndexedTestPolyGrowth (fun t α => Ψ₁ t α - Ψ₂ t α) := by
  intro α l d
  obtain ⟨K₁, C₁, hC₁_nn, hC₁⟩ := h₁ α l d
  obtain ⟨K₂, C₂, hC₂_nn, hC₂⟩ := h₂ α l d
  refine ⟨max K₁ K₂, C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun t => ?_⟩
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have h_tri := map_sub_le_add (SchwartzMap.seminorm ℝ l d) (Ψ₁ t α) (Ψ₂ t α)
  have h_1 : SchwartzMap.seminorm ℝ l d (Ψ₁ t α) ≤ C₁ * (1 + |t|) ^ max K₁ K₂ :=
    (hC₁ t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (le_max_left K₁ K₂)) hC₁_nn)
  have h_2 : SchwartzMap.seminorm ℝ l d (Ψ₂ t α) ≤ C₂ * (1 + |t|) ^ max K₁ K₂ :=
    (hC₂ t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (le_max_right K₁ K₂)) hC₂_nn)
  change SchwartzMap.seminorm ℝ l d (Ψ₁ t α - Ψ₂ t α) ≤ (C₁ + C₂) * (1 + |t|) ^ max K₁ K₂
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestPolyGrowth_neg
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestPolyGrowth Ψ) :
    IndexedTestPolyGrowth (fun t α => -Ψ t α) := by
  intro α l d
  obtain ⟨deg, C, hC_nn, hC⟩ := h α l d
  refine ⟨deg, C, hC_nn, fun t => ?_⟩
  rw [map_neg_eq_map]
  exact hC t

omit [Fintype ι] [DecidableEq ι] in
lemma indexedTestRapidDecay_neg
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestRapidDecay Ψ) :
    IndexedTestRapidDecay (fun t α => -Ψ t α) := by
  intro α l d N
  obtain ⟨C, hC_nn, hC⟩ := h α l d N
  refine ⟨C, hC_nn, fun t => ?_⟩
  rw [map_neg_eq_map]
  exact hC t

lemma indexedTestPolyGrowth_starIndexedTest
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestPolyGrowth Ψ) :
    IndexedTestPolyGrowth (fun t => starIndexedTest S (Ψ t)) := by
  intro β l d
  have h_each : ∀ α₀ : ι, ∃ (K_a : ℕ) (C_a : ℝ), 0 ≤ C_a ∧
      ∀ t : ℝ, SchwartzMap.seminorm ℝ l d (Ψ t α₀) ≤ C_a * (1 + |t|) ^ K_a :=
    fun α₀ => h α₀ l d
  choose K_a C_a hCa_nn hCa_bd using h_each
  let K : ℕ := Finset.univ.sup K_a
  let C_L : ℝ := ‖Complex.conjCLE.toContinuousLinearMap‖
  let C : ℝ := ∑ α₀ : ι, ‖S.C α₀ β‖ * C_L * C_a α₀
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun α₀ _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hCa_nn α₀)
  refine ⟨K, C, hC_nn, fun t => ?_⟩
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  unfold starIndexedTest
  calc SchwartzMap.seminorm ℝ l d (∑ α₀ : ι, S.C α₀ β • schwartzConj (Ψ t α₀))
      ≤ ∑ α₀ : ι, SchwartzMap.seminorm ℝ l d (S.C α₀ β • schwartzConj (Ψ t α₀)) :=
        seminorm_finset_sum_le l d Finset.univ _
    _ = ∑ α₀ : ι, ‖S.C α₀ β‖ * SchwartzMap.seminorm ℝ l d (schwartzConj (Ψ t α₀)) := by
        refine Finset.sum_congr rfl fun α₀ _ => ?_
        exact seminorm_complex_smul_eq l d (S.C α₀ β) (schwartzConj (Ψ t α₀))
    _ ≤ ∑ α₀ : ι, ‖S.C α₀ β‖ * (C_L * SchwartzMap.seminorm ℝ l d (Ψ t α₀)) := by
        refine Finset.sum_le_sum fun α₀ _ => mul_le_mul_of_nonneg_left
          (seminorm_schwartzConj_le l d (Ψ t α₀)) (norm_nonneg _)
    _ ≤ ∑ α₀ : ι, (‖S.C α₀ β‖ * C_L * C_a α₀) * (1 + |t|) ^ K := by
        refine Finset.sum_le_sum fun α₀ _ => ?_
        have h1 : SchwartzMap.seminorm ℝ l d (Ψ t α₀) ≤ C_a α₀ * (1 + |t|) ^ K :=
          (hCa_bd α₀ t).trans
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ ht1 (Finset.le_sup (Finset.mem_univ α₀))) (hCa_nn α₀))
        have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (S.C α₀ β))
        calc ‖S.C α₀ β‖ * (C_L * SchwartzMap.seminorm ℝ l d (Ψ t α₀))
            = C_L * (‖S.C α₀ β‖ * SchwartzMap.seminorm ℝ l d (Ψ t α₀)) := by ring
          _ ≤ C_L * (‖S.C α₀ β‖ * (C_a α₀ * (1 + |t|) ^ K)) :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = (‖S.C α₀ β‖ * C_L * C_a α₀) * (1 + |t|) ^ K := by ring
    _ = C * (1 + |t|) ^ K := (Finset.sum_mul _ _ _).symm

lemma indexedTestRapidDecay_starIndexedTest
    {R : HolomorphicLorentzRep ι} (S : StarStructure R)
    {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestRapidDecay Ψ) :
    IndexedTestRapidDecay (fun t => starIndexedTest S (Ψ t)) := by
  intro β l d N
  have h_each : ∀ α₀ : ι, ∃ C_a : ℝ, 0 ≤ C_a ∧
      ∀ t : ℝ, SchwartzMap.seminorm ℝ l d (Ψ t α₀) * (1 + |t|) ^ N ≤ C_a :=
    fun α₀ => h α₀ l d N
  choose C_a hCa_nn hCa_bd using h_each
  let C_L : ℝ := ‖Complex.conjCLE.toContinuousLinearMap‖
  let C : ℝ := ∑ α₀ : ι, ‖S.C α₀ β‖ * C_L * C_a α₀
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun α₀ _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hCa_nn α₀)
  refine ⟨C, hC_nn, fun t => ?_⟩
  unfold starIndexedTest
  have h_sm_le : SchwartzMap.seminorm ℝ l d (∑ α₀ : ι, S.C α₀ β • schwartzConj (Ψ t α₀)) ≤
      ∑ α₀ : ι, ‖S.C α₀ β‖ * (C_L * SchwartzMap.seminorm ℝ l d (Ψ t α₀)) := by
    calc SchwartzMap.seminorm ℝ l d (∑ α₀ : ι, S.C α₀ β • schwartzConj (Ψ t α₀))
        ≤ ∑ α₀ : ι, SchwartzMap.seminorm ℝ l d (S.C α₀ β • schwartzConj (Ψ t α₀)) :=
          seminorm_finset_sum_le l d Finset.univ _
      _ = ∑ α₀ : ι, ‖S.C α₀ β‖ * SchwartzMap.seminorm ℝ l d (schwartzConj (Ψ t α₀)) := by
          refine Finset.sum_congr rfl fun α₀ _ => ?_
          exact seminorm_complex_smul_eq l d (S.C α₀ β) (schwartzConj (Ψ t α₀))
      _ ≤ ∑ α₀ : ι, ‖S.C α₀ β‖ * (C_L * SchwartzMap.seminorm ℝ l d (Ψ t α₀)) :=
          Finset.sum_le_sum fun α₀ _ => mul_le_mul_of_nonneg_left
            (seminorm_schwartzConj_le l d (Ψ t α₀)) (norm_nonneg _)
  calc SchwartzMap.seminorm ℝ l d (∑ α₀ : ι, S.C α₀ β • schwartzConj (Ψ t α₀)) * (1 + |t|) ^ N
      ≤ (∑ α₀ : ι, ‖S.C α₀ β‖ * (C_L * SchwartzMap.seminorm ℝ l d (Ψ t α₀))) * (1 + |t|) ^ N :=
        mul_le_mul_of_nonneg_right h_sm_le (pow_nonneg (by positivity) N)
    _ = ∑ α₀ : ι, ‖S.C α₀ β‖ * C_L * (SchwartzMap.seminorm ℝ l d (Ψ t α₀) * (1 + |t|) ^ N) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α₀ _ => by ring
    _ ≤ C := by
        refine Finset.sum_le_sum fun α₀ _ => mul_le_mul_of_nonneg_left (hCa_bd α₀ t)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))

def haagRuelleDerivCoreIndexedTest {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  fun α => haagRuelleDerivCoreTestFn m M D.hm D.hM (dualModeWavepacket D s α f) r hr t

def haagRuelleDerivTailIndexedTest {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  fun α => haagRuelleDerivTailTestFn m M D.hm D.hM (dualModeWavepacket D s α f) r hr t

def haagRuelleAdjCoreIndexedTest {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  starIndexedTest S (haagRuelleCoreIndexedTest D s f r hr t)

def haagRuelleAdjTailIndexedTest {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  starIndexedTest S (haagRuelleTailIndexedTest D s f r hr t)

lemma haagRuelleIndexedTest_sub_core
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) (α : ι) :
    haagRuelleIndexedTest D s f t α - haagRuelleCoreIndexedTest D s f r hr t α =
      haagRuelleTailIndexedTest D s f r hr t α := by
  dsimp [haagRuelleIndexedTest, haagRuelleCoreIndexedTest, haagRuelleTailIndexedTest]
  rw [haagRuelleTestFn_eq_core_add_tail m M D.hm D.hM (dualModeWavepacket D s α f) r hr t]
  abel

lemma haagRuelleDerivIndexedTest_sub_core
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) (α : ι) :
    haagRuelleDerivIndexedTest D s f t α - haagRuelleDerivCoreIndexedTest D s f r hr t α =
      haagRuelleDerivTailIndexedTest D s f r hr t α := by
  dsimp [haagRuelleDerivIndexedTest, haagRuelleDerivCoreIndexedTest,
    haagRuelleDerivTailIndexedTest]
  rw [haagRuelleDerivTestFn_eq_core_add_tail m M D.hm D.hM (dualModeWavepacket D s α f) r hr t]
  abel

lemma haagRuelleAdjIndexedTest_sub_core
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) (α : ι) :
    haagRuelleAdjIndexedTest D s f t α - haagRuelleAdjCoreIndexedTest D s f r hr t α =
      haagRuelleAdjTailIndexedTest D s f r hr t α := by
  dsimp [haagRuelleAdjIndexedTest, haagRuelleAdjCoreIndexedTest,
    haagRuelleAdjTailIndexedTest, starIndexedTest]
  ext x
  rw [_root_.sub_apply, schwartzMap_sum_apply, schwartzMap_sum_apply, schwartzMap_sum_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α₀ _ => ?_
  rw [_root_.smul_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, schwartzConj_apply, schwartzConj_apply, schwartzConj_apply,
    ← haagRuelleIndexedTest_sub_core D s f r hr t α₀, _root_.sub_apply, star_sub, mul_sub]

lemma indexedTestPolyGrowth_haagRuelle
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) :
    IndexedTestPolyGrowth (fun t => haagRuelleIndexedTest D s f t) := fun α l d => by
  obtain ⟨C, K, hC_nn, hC⟩ :=
    schwartzSeminorm_haagRuelleTestFn_poly_growth m M D.hm D.hM (dualModeWavepacket D s α f) l d
  exact ⟨K, C, hC_nn, hC⟩

lemma indexedTestPolyGrowth_haagRuelleDeriv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) :
    IndexedTestPolyGrowth (fun t => haagRuelleDerivIndexedTest D s f t) := fun α l d => by
  obtain ⟨C, K, hC_nn, hC⟩ :=
    schwartzSeminorm_haagRuelleDerivTestFn_poly_growth m M D.hm D.hM
      (dualModeWavepacket D s α f) l d
  exact ⟨K, C, hC_nn, hC⟩

lemma indexedTestPolyGrowth_haagRuelleCore
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) :
    IndexedTestPolyGrowth (fun t => haagRuelleCoreIndexedTest D s f r hr t) := fun α l d => by
  obtain ⟨C, K, hC_nn, hC⟩ :=
    schwartzSeminorm_haagRuelleCoreTestFn_poly_growth m M D.hm D.hM
      (dualModeWavepacket D s α f) r hr l d
  exact ⟨K, C, hC_nn, hC⟩

lemma indexedTestPolyGrowth_haagRuelleDerivCore
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) :
    IndexedTestPolyGrowth (fun t => haagRuelleDerivCoreIndexedTest D s f r hr t) :=
  fun α l d => by
    obtain ⟨C, K, hC_nn, hC⟩ :=
      schwartzSeminorm_haagRuelleDerivCoreTestFn_poly_growth m M D.hm D.hM
        (dualModeWavepacket D s α f) r hr l d
    exact ⟨K, C, hC_nn, hC⟩

lemma indexedTestPolyGrowth_haagRuelleAdj
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) :
    IndexedTestPolyGrowth (fun t => haagRuelleAdjIndexedTest D s f t) :=
  indexedTestPolyGrowth_starIndexedTest S (indexedTestPolyGrowth_haagRuelle D s f)

lemma indexedTestPolyGrowth_haagRuelleAdjCore
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) :
    IndexedTestPolyGrowth (fun t => haagRuelleAdjCoreIndexedTest D s f r hr t) :=
  indexedTestPolyGrowth_starIndexedTest S (indexedTestPolyGrowth_haagRuelleCore D s f r hr)

lemma indexedTestRapidDecay_haagRuelleTail
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) :
    IndexedTestRapidDecay (fun t => haagRuelleTailIndexedTest D s f r hr t) := fun α l d N =>
  schwartzSeminorm_haagRuelleTailTestFn_rapid_decay m M D.hm D.hM
    (dualModeWavepacket D s α f) r hr l d N

lemma indexedTestRapidDecay_haagRuelleDerivTail
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) :
    IndexedTestRapidDecay (fun t => haagRuelleDerivTailIndexedTest D s f r hr t) :=
  fun α l d N =>
    schwartzSeminorm_haagRuelleDerivTailTestFn_rapid_decay m M D.hm D.hM
      (dualModeWavepacket D s α f) r hr l d N

lemma indexedTestRapidDecay_haagRuelleAdjTail
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) :
    IndexedTestRapidDecay (fun t => haagRuelleAdjTailIndexedTest D s f r hr t) :=
  indexedTestRapidDecay_starIndexedTest S (indexedTestRapidDecay_haagRuelleTail D s f r hr)

omit [Fintype ι] [DecidableEq ι] in
lemma boxSum_poly_growth {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestPolyGrowth Ψ) (α : ι) (l d : ℕ) :
    ∃ (deg : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ t : ℝ, schwartzSeminormBoxSum l d (Ψ t α) ≤ C * (1 + |t|) ^ deg := by
  have h_pt : ∀ p : Fin (l + 1) × Fin (d + 1), ∃ (K_p : ℕ) (C_p : ℝ), 0 ≤ C_p ∧
      ∀ t : ℝ, SchwartzMap.seminorm ℝ p.1.val p.2.val (Ψ t α) ≤ C_p * (1 + |t|) ^ K_p :=
    fun p => h α p.1.val p.2.val
  choose K_p C_p hCp_nn hCp_bd using h_pt
  let deg : ℕ := Finset.univ.sup K_p
  let C : ℝ := ∑ p : Fin (l + 1) × Fin (d + 1), C_p p
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun p _ => hCp_nn p
  refine ⟨deg, C, hC_nn, fun t => ?_⟩
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  unfold schwartzSeminormBoxSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [← Fintype.sum_prod_type']
  calc (∑ p : Fin (l + 1) × Fin (d + 1), SchwartzMap.seminorm ℝ p.1.val p.2.val (Ψ t α))
      ≤ ∑ p : Fin (l + 1) × Fin (d + 1), C_p p * (1 + |t|) ^ deg := by
        refine Finset.sum_le_sum fun p _ => (hCp_bd p t).trans ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ht1 (Finset.le_sup (Finset.mem_univ p))) (hCp_nn p)
    _ = C * (1 + |t|) ^ deg := (Finset.sum_mul _ _ _).symm

omit [Fintype ι] [DecidableEq ι] in
lemma boxSum_rapid_decay {Ψ : ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    (h : IndexedTestRapidDecay Ψ) (α : ι) (l d N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, schwartzSeminormBoxSum l d (Ψ t α) * (1 + |t|) ^ N ≤ C := by
  have h_pt : ∀ p : Fin (l + 1) × Fin (d + 1), ∃ C_p : ℝ, 0 ≤ C_p ∧
      ∀ t : ℝ, SchwartzMap.seminorm ℝ p.1.val p.2.val (Ψ t α) * (1 + |t|) ^ N ≤ C_p :=
    fun p => h α p.1.val p.2.val N
  choose C_p hCp_nn hCp_bd using h_pt
  let C : ℝ := ∑ p : Fin (l + 1) × Fin (d + 1), C_p p
  refine ⟨C, Finset.sum_nonneg fun p _ => hCp_nn p, fun t => ?_⟩
  unfold schwartzSeminormBoxSum
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [← Fintype.sum_prod_type', Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => hCp_bd p t

lemma norm_indexedChain_poly_growth
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (r : ℕ)
    (Ψ : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hpoly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ i)) :
    ∃ (deg : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ t : ℝ, ‖wightmanIndexedVec WData r (indexedChain ι r (fun i => Ψ i t))‖ ≤
        C * (1 + |t|) ^ deg := by
  have h_each : ∀ (γ : Fin r → ι), ∃ (deg_g : ℕ) (C_g : ℝ), 0 ≤ C_g ∧
      ∀ t : ℝ, ‖wightmanSchwartzVec WData r γ
          (indexedChain ι r (fun i => Ψ i t) γ)‖ ≤ C_g * (1 + |t|) ^ deg_g := by
    intro γ
    obtain ⟨s, C₀, hC0_nn, h_bd⟩ := norm_wightmanSchwartzVec_le_seminorms WData r γ
    have h_p : ∀ p : s, ∃ (deg_p : ℕ) (C_p : ℝ), 0 ≤ C_p ∧ ∀ t : ℝ,
        SchwartzMap.seminorm ℝ p.1.1 p.1.2 (schwartzChain r (fun i => Ψ i t (γ i))) ≤
          C_p * (1 + |t|) ^ deg_p := by
      rintro ⟨⟨l, d⟩, _⟩
      obtain ⟨C_sc, hCsc_nn, hCsc⟩ := seminorm_schwartzChain_le r l d
      have h_fac : ∀ i : Fin r, ∃ (deg_i : ℕ) (C_i : ℝ), 0 ≤ C_i ∧ ∀ t : ℝ,
          schwartzSeminormBoxSum l d (Ψ i t (γ i)) ≤ C_i * (1 + |t|) ^ deg_i :=
        fun i => boxSum_poly_growth (hpoly i) (γ i) l d
      choose deg_i C_i hCi_nn hCi_bd using h_fac
      refine ⟨∑ i : Fin r, deg_i i, C_sc * ∏ i : Fin r, C_i i,
        mul_nonneg hCsc_nn (Finset.prod_nonneg fun i _ => hCi_nn i), fun t => ?_⟩
      refine (hCsc (fun i => Ψ i t (γ i))).trans ?_
      have h_prod : (∏ i : Fin r, schwartzSeminormBoxSum l d (Ψ i t (γ i))) ≤
          (∏ i : Fin r, C_i i) * (1 + |t|) ^ (∑ i : Fin r, deg_i i) := by
        calc (∏ i : Fin r, schwartzSeminormBoxSum l d (Ψ i t (γ i)))
            ≤ ∏ i : Fin r, (C_i i * (1 + |t|) ^ deg_i i) :=
              Finset.prod_le_prod₀ (fun i _ => schwartzSeminormBoxSum_nonneg _ _ _)
                fun i _ => hCi_bd i t
          _ = (∏ i : Fin r, C_i i) * ∏ i : Fin r, (1 + |t|) ^ deg_i i := Finset.prod_mul_distrib
          _ = (∏ i : Fin r, C_i i) * (1 + |t|) ^ (∑ i : Fin r, deg_i i) := by
              rw [Finset.prod_pow_eq_pow_sum]
      calc C_sc * ∏ i : Fin r, schwartzSeminormBoxSum l d (Ψ i t (γ i))
          ≤ C_sc * ((∏ i : Fin r, C_i i) * (1 + |t|) ^ (∑ i : Fin r, deg_i i)) :=
            mul_le_mul_of_nonneg_left h_prod hCsc_nn
        _ = (C_sc * ∏ i : Fin r, C_i i) * (1 + |t|) ^ (∑ i : Fin r, deg_i i) := by ring
    choose deg_p C_p hCp_nn hCp_bd using h_p
    let deg_g : ℕ := Finset.univ.sup deg_p
    let C_g : ℝ := C₀ * ∑ p : s, C_p p
    refine ⟨deg_g, C_g, mul_nonneg hC0_nn (Finset.sum_nonneg fun p _ => hCp_nn p), fun t => ?_⟩
    have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    rw [indexedChain_apply]
    refine (h_bd _).trans ?_
    have h_s : (∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2
          (schwartzChain r (fun i => Ψ i t (γ i)))) ≤
        (∑ p : s, C_p p) * (1 + |t|) ^ deg_g := by
      rw [← Finset.sum_attach s fun p => SchwartzMap.seminorm ℝ p.1 p.2
        (schwartzChain r (fun i => Ψ i t (γ i))), Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => (hCp_bd p t).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ht1 (Finset.le_sup (Finset.mem_univ p))) (hCp_nn p)
    calc C₀ * ∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2
          (schwartzChain r (fun i => Ψ i t (γ i)))
        ≤ C₀ * ((∑ p : s, C_p p) * (1 + |t|) ^ deg_g) := mul_le_mul_of_nonneg_left h_s hC0_nn
      _ = C_g * (1 + |t|) ^ deg_g := by ring
  choose deg_g C_g hCg_nn hCg_bd using h_each
  let deg : ℕ := Finset.univ.sup deg_g
  let C : ℝ := ∑ γ : Fin r → ι, C_g γ
  refine ⟨deg, C, Finset.sum_nonneg fun γ _ => hCg_nn γ, fun t => ?_⟩
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  unfold wightmanIndexedVec
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun γ _ => (hCg_bd γ t).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht1 (Finset.le_sup (Finset.mem_univ γ))) (hCg_nn γ)

lemma norm_indexedChain_rapid_decay_of_slot
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (r : ℕ) (j₀ : Fin r)
    (Ψ : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hpoly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ i))
    (hdec : IndexedTestRapidDecay (Ψ j₀)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖wightmanIndexedVec WData r (indexedChain ι r (fun i => Ψ i t))‖ *
        (1 + |t|) ^ N ≤ C := by
  have h_each : ∀ (γ : Fin r → ι), ∃ C_g : ℝ, 0 ≤ C_g ∧
      ∀ t : ℝ, ‖wightmanSchwartzVec WData r γ
          (indexedChain ι r (fun i => Ψ i t) γ)‖ * (1 + |t|) ^ N ≤ C_g := by
    intro γ
    obtain ⟨s, C₀, hC0_nn, h_bd⟩ := norm_wightmanSchwartzVec_le_seminorms WData r γ
    have h_p : ∀ p : s, ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ t : ℝ,
        SchwartzMap.seminorm ℝ p.1.1 p.1.2 (schwartzChain r (fun i => Ψ i t (γ i))) *
          (1 + |t|) ^ N ≤ C_p := by
      rintro ⟨⟨l, d⟩, _⟩
      obtain ⟨C_sc, hCsc_nn, hCsc⟩ := seminorm_schwartzChain_le r l d
      have h_fac : ∀ i : Fin r, ∃ (deg_i : ℕ) (C_i : ℝ), 0 ≤ C_i ∧ ∀ t : ℝ,
          schwartzSeminormBoxSum l d (Ψ i t (γ i)) ≤ C_i * (1 + |t|) ^ deg_i :=
        fun i => boxSum_poly_growth (hpoly i) (γ i) l d
      choose deg_i C_i hCi_nn hCi_bd using h_fac
      let K_rest : ℕ := ∑ i ∈ Finset.univ.erase j₀, deg_i i
      let M_rest : ℝ := ∏ i ∈ Finset.univ.erase j₀, C_i i
      have hM_nn : 0 ≤ M_rest := Finset.prod_nonneg fun i _ => hCi_nn i
      obtain ⟨B_j0, hBj0_nn, hBj0⟩ := boxSum_rapid_decay hdec (γ j₀) l d (N + K_rest)
      refine ⟨C_sc * M_rest * B_j0, mul_nonneg (mul_nonneg hCsc_nn hM_nn) hBj0_nn, fun t => ?_⟩
      have h_split_prod :
          (∏ i : Fin r, schwartzSeminormBoxSum l d (Ψ i t (γ i))) =
            schwartzSeminormBoxSum l d (Ψ j₀ t (γ j₀)) *
              ∏ i ∈ Finset.univ.erase j₀, schwartzSeminormBoxSum l d (Ψ i t (γ i)) :=
        (Finset.mul_prod_erase Finset.univ
          (fun i => schwartzSeminormBoxSum l d (Ψ i t (γ i))) (Finset.mem_univ j₀)).symm
      have h_rest_le :
          (∏ i ∈ Finset.univ.erase j₀, schwartzSeminormBoxSum l d (Ψ i t (γ i))) ≤
            M_rest * (1 + |t|) ^ K_rest := by
        calc (∏ i ∈ Finset.univ.erase j₀, schwartzSeminormBoxSum l d (Ψ i t (γ i)))
            ≤ ∏ i ∈ Finset.univ.erase j₀, (C_i i * (1 + |t|) ^ deg_i i) :=
              Finset.prod_le_prod₀ (fun i _ => schwartzSeminormBoxSum_nonneg _ _ _)
                fun i _ => hCi_bd i t
          _ = M_rest * ∏ i ∈ Finset.univ.erase j₀, (1 + |t|) ^ deg_i i := Finset.prod_mul_distrib
          _ = M_rest * (1 + |t|) ^ K_rest := by rw [Finset.prod_pow_eq_pow_sum]
      have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
      have h_sc := hCsc (fun i => Ψ i t (γ i))
      have h_box := schwartzSeminormBoxSum_nonneg l d (Ψ j₀ t (γ j₀))
      calc SchwartzMap.seminorm ℝ l d (schwartzChain r (fun i => Ψ i t (γ i))) * (1 + |t|) ^ N
          ≤ (C_sc * ∏ i : Fin r, schwartzSeminormBoxSum l d (Ψ i t (γ i))) * (1 + |t|) ^ N :=
            mul_le_mul_of_nonneg_right h_sc ht_nn
        _ = C_sc * ((schwartzSeminormBoxSum l d (Ψ j₀ t (γ j₀)) *
              ∏ i ∈ Finset.univ.erase j₀, schwartzSeminormBoxSum l d (Ψ i t (γ i))) *
              (1 + |t|) ^ N) := by rw [h_split_prod]; ring
        _ ≤ C_sc * ((schwartzSeminormBoxSum l d (Ψ j₀ t (γ j₀)) *
              (M_rest * (1 + |t|) ^ K_rest)) * (1 + |t|) ^ N) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h_rest_le h_box) ht_nn) hCsc_nn
        _ = C_sc * M_rest * (schwartzSeminormBoxSum l d (Ψ j₀ t (γ j₀)) *
              (1 + |t|) ^ (N + K_rest)) := by rw [pow_add]; ring
        _ ≤ C_sc * M_rest * B_j0 :=
            mul_le_mul_of_nonneg_left (hBj0 t) (mul_nonneg hCsc_nn hM_nn)
    choose C_p hCp_nn hCp_bd using h_p
    refine ⟨C₀ * ∑ p : s, C_p p, mul_nonneg hC0_nn (Finset.sum_nonneg fun p _ => hCp_nn p),
      fun t => ?_⟩
    have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
    rw [indexedChain_apply]
    calc ‖wightmanSchwartzVec WData r γ (schwartzChain r (fun i => Ψ i t (γ i)))‖ * (1 + |t|) ^ N
        ≤ (C₀ * ∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2
            (schwartzChain r (fun i => Ψ i t (γ i)))) * (1 + |t|) ^ N :=
          mul_le_mul_of_nonneg_right (h_bd _) ht_nn
      _ = C₀ * ((∑ p ∈ s, SchwartzMap.seminorm ℝ p.1 p.2
            (schwartzChain r (fun i => Ψ i t (γ i)))) * (1 + |t|) ^ N) := by
          rw [mul_assoc]
      _ = C₀ * ∑ p : s, SchwartzMap.seminorm ℝ p.1.1 p.1.2
            (schwartzChain r (fun i => Ψ i t (γ i))) * (1 + |t|) ^ N := by
          congr 1
          rw [Finset.sum_mul, Finset.univ_eq_attach]
          exact (Finset.sum_attach s fun p => SchwartzMap.seminorm ℝ p.1 p.2
            (schwartzChain r (fun i => Ψ i t (γ i))) * (1 + |t|) ^ N).symm
      _ ≤ C₀ * ∑ p : s, C_p p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hCp_bd p t) hC0_nn
  choose C_g hCg_nn hCg_bd using h_each
  refine ⟨∑ γ : Fin r → ι, C_g γ, Finset.sum_nonneg fun γ _ => hCg_nn γ, fun t => ?_⟩
  have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
  unfold wightmanIndexedVec
  calc ‖∑ γ : Fin r → ι, wightmanSchwartzVec WData r γ
          (indexedChain ι r (fun i => Ψ i t) γ)‖ * (1 + |t|) ^ N
      ≤ (∑ γ : Fin r → ι, ‖wightmanSchwartzVec WData r γ
          (indexedChain ι r (fun i => Ψ i t) γ)‖) * (1 + |t|) ^ N :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) ht_nn
    _ = ∑ γ : Fin r → ι, ‖wightmanSchwartzVec WData r γ
          (indexedChain ι r (fun i => Ψ i t) γ)‖ * (1 + |t|) ^ N := Finset.sum_mul _ _ _
    _ ≤ ∑ γ : Fin r → ι, C_g γ := Finset.sum_le_sum fun γ _ => hCg_bd γ t

lemma norm_indexedChain_sub_rapid_decay
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) (r : ℕ)
    (Ψ Φ : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hΨ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ i))
    (hΦ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ i))
    (hdiff_dec : ∀ i : Fin r, IndexedTestRapidDecay (fun t α => Ψ i t α - Φ i t α)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ,
        ‖wightmanIndexedVec WData r (indexedChain ι r (fun i => Ψ i t)) -
          wightmanIndexedVec WData r (indexedChain ι r (fun i => Φ i t))‖ *
          (1 + |t|) ^ N ≤ C := by
  let hyb : ℕ → Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
    fun m i => if i.val < m then Φ i else Ψ i
  have h_hyb_poly : ∀ (m : ℕ) (i : Fin r), IndexedTestPolyGrowth (hyb m i) := fun m i => by
    dsimp [hyb]
    split_ifs
    · exact hΦ_poly i
    · exact hΨ_poly i
  have h_step : ∀ m : Fin r, ∃ C_m : ℝ, 0 ≤ C_m ∧ ∀ t : ℝ,
      ‖wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb m.val i t)) -
        wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb (m.val + 1) i t))‖ *
        (1 + |t|) ^ N ≤ C_m := by
    intro m
    let Θ_t : ℝ → Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun _ => hyb m.val
    let Θ_arg : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
      Function.update (hyb m.val) m (fun t α => Ψ m t α - Φ m t α)
    have h_eq : ∀ t : ℝ,
        wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb m.val i t)) -
          wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb (m.val + 1) i t)) =
        wightmanIndexedVec WData r (indexedChain ι r (fun i => Θ_arg i t)) := by
      intro t
      have h_lhs_upd : (fun i => hyb m.val i t) =
          Function.update (fun i => hyb m.val i t) m (Ψ m t) := by
        ext i α x
        by_cases hi : i = m
        · subst hi
          simp [hyb]
        · simp [Function.update_of_ne hi]
      have h_rhs_upd : (fun i => hyb (m.val + 1) i t) =
          Function.update (fun i => hyb m.val i t) m (Φ m t) := by
        ext i α x
        by_cases hi : i = m
        · subst hi
          simp [hyb]
        · have hne : i.val ≠ m.val := fun h => hi (Fin.ext h)
          have hiff : i.val < m.val + 1 ↔ i.val < m.val := by omega
          simp [hyb, hiff, Function.update_of_ne hi]
      let base_m : Fin r → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun i => hyb m.val i t
      have h_arg_upd : (fun i => Θ_arg i t) =
          Function.update base_m m (Ψ m t - Φ m t) := by
        ext i α x
        by_cases hi : i = m
        · subst hi
          simp [Θ_arg, Function.update_self]
        · simp [Θ_arg, base_m, Function.update_of_ne hi]
      have h_lhs_m : (fun i => hyb m.val i t) = Function.update base_m m (Ψ m t) := h_lhs_upd
      have h_rhs_m : (fun i => hyb (m.val + 1) i t) = Function.update base_m m (Φ m t) := h_rhs_upd
      rw [h_arg_upd, wightmanIndexedVec_indexedChain_update_sub WData r m base_m (Ψ m t) (Φ m t),
        ← h_lhs_m, ← h_rhs_m]
    have h_arg_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Θ_arg i) := fun i => by
      by_cases hi : i = m
      · subst hi
        simpa [Θ_arg] using indexedTestPolyGrowth_sub (hΨ_poly i) (hΦ_poly i)
      · simpa [Θ_arg, Function.update_of_ne hi] using h_hyb_poly m.val i
    have h_arg_dec : IndexedTestRapidDecay (Θ_arg m) := by
      simpa [Θ_arg] using hdiff_dec m
    obtain ⟨C_m, hCm_nn, hCm⟩ := norm_indexedChain_rapid_decay_of_slot WData r m Θ_arg
      h_arg_poly h_arg_dec N
    exact ⟨C_m, hCm_nn, fun t => by rw [h_eq t]; exact hCm t⟩
  choose C_m hCm_nn hCm_bd using h_step
  refine ⟨∑ m : Fin r, C_m m, Finset.sum_nonneg fun m _ => hCm_nn m, fun t => ?_⟩
  have h0 : (fun i => hyb 0 i t) = fun i => Ψ i t := by
    ext i α x
    simp [hyb]
  have hr : (fun i => hyb r i t) = fun i => Φ i t := by
    ext i α x
    simp [hyb, i.isLt]
  have h_tel :
      wightmanIndexedVec WData r (indexedChain ι r (fun i => Ψ i t)) -
        wightmanIndexedVec WData r (indexedChain ι r (fun i => Φ i t)) =
      ∑ m ∈ Finset.range r,
        (wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb m i t)) -
          wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb (m + 1) i t))) := by
    rw [Finset.sum_range_sub']
    rw [h0, hr]
  have ht_nn : 0 ≤ (1 + |t|) ^ N := pow_nonneg (by positivity) N
  rw [h_tel]
  calc ‖∑ m ∈ Finset.range r,
          (wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb m i t)) -
            wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb (m + 1) i t)))‖ *
        (1 + |t|) ^ N
      ≤ (∑ m ∈ Finset.range r,
          ‖wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb m i t)) -
            wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb (m + 1) i t))‖) *
          (1 + |t|) ^ N := mul_le_mul_of_nonneg_right (norm_sum_le _ _) ht_nn
    _ = ∑ m : Fin r,
          ‖wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb m.val i t)) -
            wightmanIndexedVec WData r (indexedChain ι r (fun i => hyb (m.val + 1) i t))‖ *
          (1 + |t|) ^ N := by rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    _ ≤ ∑ m : Fin r, C_m m := Finset.sum_le_sum fun m _ => hCm_bd m t

lemma tendsto_schwartzPrepend {k : ℕ} {l : Filter ℝ}
    {A : ℝ → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ} {A₀ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    {B : ℝ → SchwartzMap (Fin k → Fin 4 → ℝ) ℂ} {B₀ : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) :
    Tendsto (fun h : ℝ => schwartzPrepend k (A h) (B h)) l (𝓝 (schwartzPrepend k A₀ B₀)) := by
  have h_sub : Tendsto (fun h : ℝ => schwartzPrepend k (A h) (B h) - schwartzPrepend k A₀ B₀)
      l (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ (Fin (k + 1) → Fin 4 → ℝ) ℂ).tendsto_nhds _ 0]
    rintro ⟨l₀, d₀⟩ ε hε
    have h_split : ∀ h : ℝ,
        schwartzPrepend k (A h) (B h) - schwartzPrepend k A₀ B₀ =
          schwartzPrepend k (A h - A₀) (B h) + schwartzPrepend k A₀ (B h - B₀) := fun h => by
      rw [schwartzPrepend_sub_left, schwartzPrepend_sub_right]
      abel
    have h_with1 := schwartz_withSeminorms ℝ (Fin 1 → Fin 4 → ℝ) ℂ
    have h_withk := schwartz_withSeminorms ℝ (Fin k → Fin 4 → ℝ) ℂ
    have hB_ev : ∀ᶠ h in l, ∀ q ∈ Finset.range (d₀ + 1),
        SchwartzMap.seminorm ℝ 0 (d₀ - q) (B h) ≤
          SchwartzMap.seminorm ℝ 0 (d₀ - q) B₀ + 1 ∧
        SchwartzMap.seminorm ℝ l₀ (d₀ - q) (B h) ≤
          SchwartzMap.seminorm ℝ l₀ (d₀ - q) B₀ + 1 := by
      have h_each : ∀ q : Fin (d₀ + 1), ∀ᶠ h in l,
          SchwartzMap.seminorm ℝ 0 (d₀ - q.val) (B h) ≤
            SchwartzMap.seminorm ℝ 0 (d₀ - q.val) B₀ + 1 ∧
          SchwartzMap.seminorm ℝ l₀ (d₀ - q.val) (B h) ≤
            SchwartzMap.seminorm ℝ l₀ (d₀ - q.val) B₀ + 1 := fun q => by
        have ht1 := ((h_withk.continuous_seminorm (0, d₀ - q.val)).tendsto B₀).comp hB
        have ht2 := ((h_withk.continuous_seminorm (l₀, d₀ - q.val)).tendsto B₀).comp hB
        rw [SchwartzMap.schwartzSeminormFamily_apply] at ht1 ht2
        exact (ht1.eventually_le_const (lt_add_one _)).and
          (ht2.eventually_le_const (lt_add_one _))
      rw [← Filter.eventually_all] at h_each
      refine h_each.mono fun h hh q hq => hh ⟨q, Finset.mem_range.mp hq⟩
    let M_B : ℝ := (∑ q ∈ Finset.range (d₀ + 1), (d₀.choose q : ℝ) *
      (SchwartzMap.seminorm ℝ 0 (d₀ - q) B₀ + SchwartzMap.seminorm ℝ l₀ (d₀ - q) B₀ + 2)) + 1
    have hMB_pos : 0 < M_B := by
      have h_nn : 0 ≤ ∑ q ∈ Finset.range (d₀ + 1), (d₀.choose q : ℝ) *
          (SchwartzMap.seminorm ℝ 0 (d₀ - q) B₀ + SchwartzMap.seminorm ℝ l₀ (d₀ - q) B₀ + 2) :=
        Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _)
          (by linarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 (d₀ - q)) B₀,
            apply_nonneg (SchwartzMap.seminorm ℝ l₀ (d₀ - q)) B₀])
      dsimp [M_B]
      linarith
    let M_A : ℝ := (∑ q ∈ Finset.range (d₀ + 1), (d₀.choose q : ℝ) *
      (SchwartzMap.seminorm ℝ l₀ q A₀ + SchwartzMap.seminorm ℝ 0 q A₀)) + 1
    have hMA_pos : 0 < M_A := by
      have h_nn : 0 ≤ ∑ q ∈ Finset.range (d₀ + 1), (d₀.choose q : ℝ) *
          (SchwartzMap.seminorm ℝ l₀ q A₀ + SchwartzMap.seminorm ℝ 0 q A₀) :=
        Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
      dsimp [M_A]
      linarith
    let δA : ℝ := ε / (4 * M_B)
    let δB : ℝ := ε / (4 * M_A)
    have hδA : 0 < δA := by positivity
    have hδB : 0 < δB := by positivity
    have hA_ev : ∀ᶠ h in l, ∀ q ∈ Finset.range (d₀ + 1),
        SchwartzMap.seminorm ℝ l₀ q (A h - A₀) < δA ∧
        SchwartzMap.seminorm ℝ 0 q (A h - A₀) < δA := by
      have h_each : ∀ q : Fin (d₀ + 1), ∀ᶠ h in l,
          SchwartzMap.seminorm ℝ l₀ q.val (A h - A₀) < δA ∧
          SchwartzMap.seminorm ℝ 0 q.val (A h - A₀) < δA := fun q => by
        have hA0 : Tendsto (fun h => A h - A₀) l (𝓝 0) := by simpa using hA.sub_const A₀
        have ht1 := ((h_with1.continuous_seminorm (l₀, q.val)).tendsto 0).comp hA0
        have ht2 := ((h_with1.continuous_seminorm (0, q.val)).tendsto 0).comp hA0
        rw [map_zero] at ht1 ht2
        exact (ht1.eventually_lt_const hδA).and (ht2.eventually_lt_const hδA)
      rw [← Filter.eventually_all] at h_each
      refine h_each.mono fun h hh q hq => hh ⟨q, Finset.mem_range.mp hq⟩
    have hB_sub_ev : ∀ᶠ h in l, ∀ q ∈ Finset.range (d₀ + 1),
        SchwartzMap.seminorm ℝ 0 (d₀ - q) (B h - B₀) < δB ∧
        SchwartzMap.seminorm ℝ l₀ (d₀ - q) (B h - B₀) < δB := by
      have h_each : ∀ q : Fin (d₀ + 1), ∀ᶠ h in l,
          SchwartzMap.seminorm ℝ 0 (d₀ - q.val) (B h - B₀) < δB ∧
          SchwartzMap.seminorm ℝ l₀ (d₀ - q.val) (B h - B₀) < δB := fun q => by
        have hB0 : Tendsto (fun h => B h - B₀) l (𝓝 0) := by simpa using hB.sub_const B₀
        have ht1 := ((h_withk.continuous_seminorm (0, d₀ - q.val)).tendsto 0).comp hB0
        have ht2 := ((h_withk.continuous_seminorm (l₀, d₀ - q.val)).tendsto 0).comp hB0
        rw [map_zero] at ht1 ht2
        exact (ht1.eventually_lt_const hδB).and (ht2.eventually_lt_const hδB)
      rw [← Filter.eventually_all] at h_each
      refine h_each.mono fun h hh q hq => hh ⟨q, Finset.mem_range.mp hq⟩
    filter_upwards [hB_ev, hA_ev, hB_sub_ev] with h hBh hAh hBsh
    rw [SchwartzMap.schwartzSeminormFamily_apply, h_split h]
    have h_tri := map_add_le_add (SchwartzMap.seminorm ℝ l₀ d₀)
      (schwartzPrepend k (A h - A₀) (B h)) (schwartzPrepend k A₀ (B h - B₀))
    have h_t1 : SchwartzMap.seminorm ℝ l₀ d₀ (schwartzPrepend k (A h - A₀) (B h)) ≤
        δA * M_B := by
      refine (seminorm_schwartzPrepend_le k l₀ d₀ (A h - A₀) (B h)).trans ?_
      have h_sum_le :
          (∑ q ∈ Finset.range (d₀ + 1), (d₀.choose q : ℝ) *
            (SchwartzMap.seminorm ℝ l₀ q (A h - A₀) * SchwartzMap.seminorm ℝ 0 (d₀ - q) (B h) +
              SchwartzMap.seminorm ℝ 0 q (A h - A₀) *
                SchwartzMap.seminorm ℝ l₀ (d₀ - q) (B h))) ≤
          ∑ q ∈ Finset.range (d₀ + 1), δA * ((d₀.choose q : ℝ) *
            (SchwartzMap.seminorm ℝ 0 (d₀ - q) B₀ +
              SchwartzMap.seminorm ℝ l₀ (d₀ - q) B₀ + 2)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hA1 := (hAh q hq).1.le
        have hA2 := (hAh q hq).2.le
        have hB1 := (hBh q hq).1
        have hB2 := (hBh q hq).2
        have hb0_nn := apply_nonneg (SchwartzMap.seminorm ℝ 0 (d₀ - q)) (B h)
        have hbl_nn := apply_nonneg (SchwartzMap.seminorm ℝ l₀ (d₀ - q)) (B h)
        have h1 := mul_le_mul hA1 hB1 hb0_nn hδA.le
        have h2 := mul_le_mul hA2 hB2 hbl_nn hδA.le
        have h_add : SchwartzMap.seminorm ℝ l₀ q (A h - A₀) *
              SchwartzMap.seminorm ℝ 0 (d₀ - q) (B h) +
            SchwartzMap.seminorm ℝ 0 q (A h - A₀) *
              SchwartzMap.seminorm ℝ l₀ (d₀ - q) (B h) ≤
            δA * (SchwartzMap.seminorm ℝ 0 (d₀ - q) B₀ +
              SchwartzMap.seminorm ℝ l₀ (d₀ - q) B₀ + 2) := by
          linarith
        calc (d₀.choose q : ℝ) *
              (SchwartzMap.seminorm ℝ l₀ q (A h - A₀) *
                  SchwartzMap.seminorm ℝ 0 (d₀ - q) (B h) +
                SchwartzMap.seminorm ℝ 0 q (A h - A₀) *
                  SchwartzMap.seminorm ℝ l₀ (d₀ - q) (B h))
            ≤ (d₀.choose q : ℝ) * (δA * (SchwartzMap.seminorm ℝ 0 (d₀ - q) B₀ +
                SchwartzMap.seminorm ℝ l₀ (d₀ - q) B₀ + 2)) :=
              mul_le_mul_of_nonneg_left h_add (Nat.cast_nonneg _)
          _ = _ := by ring
      refine h_sum_le.trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by dsimp [M_B]; linarith) hδA.le
    have h_t2 : SchwartzMap.seminorm ℝ l₀ d₀ (schwartzPrepend k A₀ (B h - B₀)) ≤ δB * M_A := by
      refine (seminorm_schwartzPrepend_le k l₀ d₀ A₀ (B h - B₀)).trans ?_
      have h_sum_le :
          (∑ q ∈ Finset.range (d₀ + 1), (d₀.choose q : ℝ) *
            (SchwartzMap.seminorm ℝ l₀ q A₀ * SchwartzMap.seminorm ℝ 0 (d₀ - q) (B h - B₀) +
              SchwartzMap.seminorm ℝ 0 q A₀ *
                SchwartzMap.seminorm ℝ l₀ (d₀ - q) (B h - B₀))) ≤
          ∑ q ∈ Finset.range (d₀ + 1), δB * ((d₀.choose q : ℝ) *
            (SchwartzMap.seminorm ℝ l₀ q A₀ + SchwartzMap.seminorm ℝ 0 q A₀)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hB1 := (hBsh q hq).1.le
        have hB2 := (hBsh q hq).2.le
        have ha0_nn := apply_nonneg (SchwartzMap.seminorm ℝ l₀ q) A₀
        have hal_nn := apply_nonneg (SchwartzMap.seminorm ℝ 0 q) A₀
        have h1 := mul_le_mul_of_nonneg_left hB1 ha0_nn
        have h2 := mul_le_mul_of_nonneg_left hB2 hal_nn
        have h_add : SchwartzMap.seminorm ℝ l₀ q A₀ *
              SchwartzMap.seminorm ℝ 0 (d₀ - q) (B h - B₀) +
            SchwartzMap.seminorm ℝ 0 q A₀ *
              SchwartzMap.seminorm ℝ l₀ (d₀ - q) (B h - B₀) ≤
            δB * (SchwartzMap.seminorm ℝ l₀ q A₀ + SchwartzMap.seminorm ℝ 0 q A₀) := by
          linarith
        calc (d₀.choose q : ℝ) *
              (SchwartzMap.seminorm ℝ l₀ q A₀ *
                  SchwartzMap.seminorm ℝ 0 (d₀ - q) (B h - B₀) +
                SchwartzMap.seminorm ℝ 0 q A₀ *
                  SchwartzMap.seminorm ℝ l₀ (d₀ - q) (B h - B₀))
            ≤ (d₀.choose q : ℝ) * (δB * (SchwartzMap.seminorm ℝ l₀ q A₀ +
                SchwartzMap.seminorm ℝ 0 q A₀)) :=
              mul_le_mul_of_nonneg_left h_add (Nat.cast_nonneg _)
          _ = _ := by ring
      refine h_sum_le.trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by dsimp [M_A]; linarith) hδB.le
    have h_bd1 : δA * M_B = ε / 4 := by
      dsimp [δA]
      field_simp [hMB_pos.ne']
    have h_bd2 : δB * M_A = ε / 4 := by
      dsimp [δB]
      field_simp [hMA_pos.ne']
    rw [sub_zero]
    linarith
  simpa using h_sub.add_const (schwartzPrepend k A₀ B₀)

lemma tendsto_schwartzPrepend_slope {k : ℕ} (t : ℝ)
    {ψ : ℝ → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ} {ψ' : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ}
    {F : ℝ → SchwartzMap (Fin k → Fin 4 → ℝ) ℂ} {F' : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ}
    (hψ : Tendsto (fun h : ℝ => h⁻¹ • (ψ (t + h) - ψ t)) (𝓝[≠] 0) (𝓝 ψ'))
    (hF : Tendsto (fun h : ℝ => h⁻¹ • (F (t + h) - F t)) (𝓝[≠] 0) (𝓝 F')) :
    Tendsto
      (fun h : ℝ => h⁻¹ • (schwartzPrepend k (ψ (t + h)) (F (t + h)) -
        schwartzPrepend k (ψ t) (F t)))
      (𝓝[≠] 0)
      (𝓝 (schwartzPrepend k ψ' (F t) + schwartzPrepend k (ψ t) F')) := by
  have hF_shift : Tendsto (fun h : ℝ => F (t + h)) (𝓝[≠] 0) (𝓝 (F t)) := by
    have h_sm : Tendsto (fun h : ℝ => h • (h⁻¹ • (F (t + h) - F t))) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : (0 : ℝ) • F' = 0 := zero_smul ℝ F'
      rw [← h0]
      exact (continuousWithinAt_id.tendsto).smul hF
    have h_ev : (fun h : ℝ => F (t + h) - F t) =ᶠ[𝓝[≠] 0]
        (fun h : ℝ => h • (h⁻¹ • (F (t + h) - F t))) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h ≠ 0 := hh
      rw [smul_smul, mul_inv_cancel₀ hh0, one_smul]
    have h_sub : Tendsto (fun h : ℝ => F (t + h) - F t) (𝓝[≠] 0) (𝓝 0) := h_sm.congr' h_ev.symm
    simpa using h_sub.add_const (F t)
  have h_sum_ev :
      (fun h : ℝ =>
        schwartzPrepend k (h⁻¹ • (ψ (t + h) - ψ t)) (F (t + h)) +
          schwartzPrepend k (ψ t) (h⁻¹ • (F (t + h) - F t))) =ᶠ[𝓝[≠] 0]
      (fun h : ℝ => h⁻¹ • (schwartzPrepend k (ψ (t + h)) (F (t + h)) -
        schwartzPrepend k (ψ t) (F t))) := by
    filter_upwards [self_mem_nhdsWithin] with h _
    ext x
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply,
      schwartzPrepend_apply, Complex.real_smul]
    ring
  exact ((tendsto_schwartzPrepend hψ hF_shift).add
    (tendsto_schwartzPrepend tendsto_const_nhds hF)).congr' h_sum_ev

lemma tendsto_schwartzChain_slope (r : ℕ) (t : ℝ)
    (ψ ψ' : Fin r → ℝ → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (hψ : ∀ i : Fin r,
      Tendsto (fun h : ℝ => h⁻¹ • (ψ i (t + h) - ψ i t)) (𝓝[≠] 0) (𝓝 (ψ' i t))) :
    Tendsto
      (fun h : ℝ =>
        h⁻¹ • (schwartzChain r (fun i => ψ i (t + h)) - schwartzChain r (fun i => ψ i t)))
      (𝓝[≠] 0)
      (𝓝 (∑ j : Fin r, schwartzChain r (Function.update (fun i => ψ i t) j (ψ' j t)))) := by
  induction r with
  | zero =>
    simp [schwartzChain]
  | succ k ih =>
    have h_ih := ih (fun i => ψ i.succ) (fun i => ψ' i.succ) (fun i => hψ i.succ)
    have h_prep := tendsto_schwartzPrepend_slope t
      (ψ := ψ 0) (ψ' := ψ' 0 t) (F := fun τ => schwartzChain k fun i => ψ i.succ τ)
      (F' := ∑ j : Fin k, schwartzChain k (Function.update (fun i => ψ i.succ t) j (ψ' j.succ t)))
      (hψ 0) h_ih
    have h_upd0 : schwartzPrepend k (ψ' 0 t) (schwartzChain k fun i => ψ i.succ t) =
        schwartzPrepend k (Function.update (fun i => ψ i t) 0 (ψ' 0 t) 0)
          (schwartzChain k (Function.update (fun i => ψ i t) 0 (ψ' 0 t) ∘ Fin.succ)) := by
      congr 1
    have h_upd_succ :
        (schwartzPrepend k (ψ 0 t)
          (∑ j : Fin k, schwartzChain k (Function.update (fun i => ψ i.succ t) j (ψ' j.succ t)))) =
        ∑ j : Fin k, schwartzPrepend k (Function.update (fun i => ψ i t) j.succ (ψ' j.succ t) 0)
          (schwartzChain k (Function.update (fun i => ψ i t) j.succ (ψ' j.succ t) ∘ Fin.succ)) := by
      ext x
      simp only [schwartzPrepend_apply, schwartzMap_sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h_head : ψ 0 t = Function.update (fun i => ψ i t) j.succ (ψ' j.succ t) 0 := by
        rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have h_fn : Function.update (fun i => ψ i.succ t) j (ψ' j.succ t) =
          Function.update (fun i => ψ i t) j.succ (ψ' j.succ t) ∘ Fin.succ := by
        ext i y
        by_cases hi : i = j
        · subst hi; simp
        · change Function.update (fun i => ψ i.succ t) j (ψ' j.succ t) i y =
            Function.update (fun i => ψ i t) j.succ (ψ' j.succ t) i.succ y
          rw [Function.update_of_ne hi, Function.update_of_ne (Fin.succ_inj.ne.mpr hi)]
      rw [h_head, h_fn]
    have h_lim_eq :
        schwartzPrepend k (ψ' 0 t) (schwartzChain k fun i => ψ i.succ t) +
          schwartzPrepend k (ψ 0 t)
            (∑ j : Fin k, schwartzChain k (Function.update (fun i => ψ i.succ t) j (ψ' j.succ t))) =
        ∑ j : Fin (k + 1), schwartzChain (k + 1) (Function.update (fun i => ψ i t) j (ψ' j t)) := by
      rw [h_upd0, h_upd_succ, Fin.sum_univ_succ]
      rfl
    rw [h_lim_eq] at h_prep
    exact h_prep

def haagRuelleChain {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket) (t : ℝ) :
    IndexedSchwartz ι r :=
  indexedChain ι r (fun i => haagRuelleIndexedTest D (s i) (f i) t)

def haagRuelleChainVec {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket) (t : ℝ) :
    D.Hilbert :=
  wightmanIndexedVec D.wightman.WData r (haagRuelleChain D r s f t)

def haagRuelleDerivSlotChain {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket) (j : Fin r) (t : ℝ) :
    IndexedSchwartz ι r :=
  indexedChain ι r (fun i => if i = j then haagRuelleDerivIndexedTest D (s i) (f i) t
    else haagRuelleIndexedTest D (s i) (f i) t)

theorem hasDerivAt_haagRuelleChainVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket) (t : ℝ) :
    HasDerivAt (haagRuelleChainVec D r s f)
      (∑ j : Fin r, wightmanIndexedVec D.wightman.WData r
        (haagRuelleDerivSlotChain D r s f j t)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h_each : ∀ γ : Fin r → ι, Tendsto
      (fun h : ℝ => h⁻¹ •
        (wightmanSchwartzVec D.wightman.WData r γ (haagRuelleChain D r s f (t + h) γ) -
          wightmanSchwartzVec D.wightman.WData r γ (haagRuelleChain D r s f t γ)))
      (𝓝[≠] 0)
      (𝓝 (∑ j : Fin r, wightmanSchwartzVec D.wightman.WData r γ
        (haagRuelleDerivSlotChain D r s f j t γ))) := by
    intro γ
    let Wv := wightmanSchwartzVec D.wightman.WData r γ
    have h_sc := tendsto_schwartzChain_slope r t
      (fun i τ => haagRuelleIndexedTest D (s i) (f i) τ (γ i))
      (fun i τ => haagRuelleDerivIndexedTest D (s i) (f i) τ (γ i))
      fun i => tendsto_haagRuelleTestFn_timeDeriv m M D.hm D.hM
        (dualModeWavepacket D (s i) (γ i) (f i)) t
    have h_comp := (Wv.continuous.tendsto _).comp h_sc
    rw [map_sum] at h_comp
    have h_lim :
        (∑ j : Fin r, Wv (schwartzChain r (Function.update
          (fun i => haagRuelleIndexedTest D (s i) (f i) t (γ i)) j
          (haagRuelleDerivIndexedTest D (s j) (f j) t (γ j))))) =
        ∑ j : Fin r, Wv (haagRuelleDerivSlotChain D r s f j t γ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [haagRuelleDerivSlotChain]
      rw [indexedChain_apply]
      congr 2
      ext i x
      by_cases hi : i = j
      · subst hi; simp [Function.update_self]
      · simp [hi]
    rw [h_lim] at h_comp
    refine h_comp.congr' (Eventually.of_forall fun h => ?_)
    dsimp only [Function.comp_def, haagRuelleChain]
    rw [← indexedChain_apply, ← indexedChain_apply]
    change Wv (h⁻¹ • (indexedChain ι r (fun i => haagRuelleIndexedTest D (s i) (f i) (t + h)) γ -
        indexedChain ι r (fun i => haagRuelleIndexedTest D (s i) (f i) t) γ)) =
      h⁻¹ • (Wv (indexedChain ι r (fun i => haagRuelleIndexedTest D (s i) (f i) (t + h)) γ) -
        Wv (indexedChain ι r (fun i => haagRuelleIndexedTest D (s i) (f i) t) γ))
    rw [ContinuousLinearMap.map_smul_of_tower, map_sub]
  have h_sum := tendsto_finsetSum (Finset.univ : Finset (Fin r → ι)) fun γ _ => h_each γ
  have h_comm :
      (∑ γ : Fin r → ι, ∑ j : Fin r,
        wightmanSchwartzVec D.wightman.WData r γ (haagRuelleDerivSlotChain D r s f j t γ)) =
      ∑ j : Fin r, wightmanIndexedVec D.wightman.WData r (haagRuelleDerivSlotChain D r s f j t) :=
    Finset.sum_comm
  rw [h_comm] at h_sum
  refine h_sum.congr' (Eventually.of_forall fun h => ?_)
  dsimp [haagRuelleChainVec, wightmanIndexedVec]
  rw [← Finset.sum_sub_distrib, ← Finset.smul_sum]

theorem norm_deriv_haagRuelleChainVec_rapid_decay
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, ‖deriv (haagRuelleChainVec D r s f) t‖ * (1 + |t|) ^ (N + 2) ≤ C := by
  have h_slot : ∀ j : Fin r, ∃ C_j : ℝ, 0 ≤ C_j ∧ ∀ t : ℝ,
      ‖wightmanIndexedVec D.wightman.WData r (haagRuelleDerivSlotChain D r s f j t)‖ *
        (1 + |t|) ^ (N + 2) ≤ C_j := by
    intro j
    let d_of : Fin r → ℝ := fun u =>
      if hju : j < u then (exists_pos_sep_of_velocityDisjoint D.hm (hf (ne_of_lt hju))).choose
      else 1
    have hd_pos : ∀ u : Fin r, 0 < d_of u := fun u => by
      dsimp [d_of]
      split_ifs with hju
      · exact (exists_pos_sep_of_velocityDisjoint D.hm (hf (ne_of_lt hju))).choose_spec.1
      · exact zero_lt_one
    have : Nonempty (Fin r) := ⟨j⟩
    let d_min : ℝ := Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ d_of
    have hdmin_pos : 0 < d_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ => hd_pos u
    let r_cone : ℝ := d_min / 6
    have hr_cone : 0 < r_cone := by positivity
    let Ψ_j : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun i t =>
      if i = j then haagRuelleDerivIndexedTest D (s i) (f i) t
      else haagRuelleIndexedTest D (s i) (f i) t
    let Φ_j : Fin r → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ := fun i t =>
      if i = j then haagRuelleDerivCoreIndexedTest D (s i) (f i) r_cone hr_cone t
      else if j < i then haagRuelleCoreIndexedTest D (s i) (f i) r_cone hr_cone t
      else haagRuelleIndexedTest D (s i) (f i) t
    have hΨ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Ψ_j i) := fun i => by
      dsimp [Ψ_j]
      split_ifs
      · exact indexedTestPolyGrowth_haagRuelleDeriv D (s i) (f i)
      · exact indexedTestPolyGrowth_haagRuelle D (s i) (f i)
    have hΦ_poly : ∀ i : Fin r, IndexedTestPolyGrowth (Φ_j i) := fun i => by
      dsimp [Φ_j]
      split_ifs
      · exact indexedTestPolyGrowth_haagRuelleDerivCore D (s i) (f i) r_cone hr_cone
      · exact indexedTestPolyGrowth_haagRuelleCore D (s i) (f i) r_cone hr_cone
      · exact indexedTestPolyGrowth_haagRuelle D (s i) (f i)
    have h_diff_dec : ∀ i : Fin r, IndexedTestRapidDecay (fun t α => Ψ_j i t α - Φ_j i t α) :=
      fun i => by
        by_cases hij : i = j
        · subst hij
          have h_sub : (fun t α => Ψ_j i t α - Φ_j i t α) =
              fun t => haagRuelleDerivTailIndexedTest D (s i) (f i) r_cone hr_cone t := by
            ext t α x
            simp only [Ψ_j, Φ_j, ↓reduceIte]
            rw [← haagRuelleDerivIndexedTest_sub_core D (s i) (f i) r_cone hr_cone t α]
          rw [h_sub]
          exact indexedTestRapidDecay_haagRuelleDerivTail D (s i) (f i) r_cone hr_cone
        · by_cases hji : j < i
          · have h_sub : (fun t α => Ψ_j i t α - Φ_j i t α) =
                fun t => haagRuelleTailIndexedTest D (s i) (f i) r_cone hr_cone t := by
              ext t α x
              simp only [Ψ_j, Φ_j, ite_eq_right hij, ite_eq_left hji]
              rw [← haagRuelleIndexedTest_sub_core D (s i) (f i) r_cone hr_cone t α]
            rw [h_sub]
            exact indexedTestRapidDecay_haagRuelleTail D (s i) (f i) r_cone hr_cone
          · intro α l d M_dec
            refine ⟨0, le_rfl, fun t => ?_⟩
            have h0 : Ψ_j i t α - Φ_j i t α = 0 := by
              ext x
              simp [Ψ_j, Φ_j, hij, hji]
            change SchwartzMap.seminorm ℝ l d (Ψ_j i t α - Φ_j i t α) * (1 + |t|) ^ M_dec ≤ 0
            rw [h0, map_zero, zero_mul]
    obtain ⟨deg_poly, C_poly, hCpoly_nn, hCpoly_bd⟩ :=
      norm_indexedChain_poly_growth D.wightman.WData r Ψ_j hΨ_poly
    obtain ⟨C_diff, hCdiff_nn, hCdiff_bd⟩ :=
      norm_indexedChain_sub_rapid_decay D.wightman.WData r Ψ_j Φ_j
        hΨ_poly hΦ_poly h_diff_dec (N + 2)
    have hr_pos : 0 < r := j.pos
    let p : ℕ := r - 1
    have hp_eq : p + 1 = r := Nat.sub_add_cancel hr_pos
    have h_perm_dec : ∀ σ : { σ : Equiv.Perm (Fin r) // σ ⟨p, by omega⟩ = j },
        ∃ C_s : ℝ, 0 ≤ C_s ∧ ∀ t : ℝ,
          ‖wightmanIndexedVec D.wightman.WData (p + 1)
            (indexedChain ι (p + 1) (Function.update
              (fun i : Fin (p + 1) => Φ_j (σ.1 (Fin.cast hp_eq i)) t) (Fin.last p)
              (haagRuelleDerivTailIndexedTest D (s j) (f j) r_cone hr_cone t)))‖ *
            (1 + |t|) ^ (N + 2) ≤ C_s := by
      rintro ⟨σ, hσ_last⟩
      let Θ : Fin (p + 1) → ℝ → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
        Function.update (fun i : Fin (p + 1) => Φ_j (σ (Fin.cast hp_eq i)))
          (Fin.last p) (haagRuelleDerivTailIndexedTest D (s j) (f j) r_cone hr_cone)
      have hΘ_poly : ∀ i : Fin (p + 1), IndexedTestPolyGrowth (Θ i) := fun i => by
        by_cases hi : i = Fin.last p
        · subst hi
          simpa [Θ] using indexedTestPolyGrowth_of_rapidDecay
            (indexedTestRapidDecay_haagRuelleDerivTail D (s j) (f j) r_cone hr_cone)
        · simpa [Θ, Function.update_of_ne hi] using hΦ_poly (σ (Fin.cast hp_eq i))
      have hΘ_dec : IndexedTestRapidDecay (Θ (Fin.last p)) := by
        simpa [Θ] using indexedTestRapidDecay_haagRuelleDerivTail D (s j) (f j) r_cone hr_cone
      obtain ⟨C_s, hCs_nn, hCs⟩ :=
        norm_indexedChain_rapid_decay_of_slot D.wightman.WData (p + 1) (Fin.last p) Θ
          hΘ_poly hΘ_dec (N + 2)
      refine ⟨C_s, hCs_nn, fun t => ?_⟩
      have h_upd_eq : (fun i : Fin (p + 1) => Θ i t) = Function.update
          (fun i : Fin (p + 1) => Φ_j (σ (Fin.cast hp_eq i)) t) (Fin.last p)
          (haagRuelleDerivTailIndexedTest D (s j) (f j) r_cone hr_cone t) := by
        ext i α x
        by_cases hi : i = Fin.last p
        · subst hi; simp [Θ]
        · simp [Θ, Function.update_of_ne hi]
      rw [← h_upd_eq]
      exact hCs t
    choose C_s hCs_nn hCs_bd using h_perm_dec
    let C_tail_perm : ℝ := ∑ σ : { σ : Equiv.Perm (Fin r) // σ ⟨p, by omega⟩ = j }, C_s σ
    have hCtp_nn : 0 ≤ C_tail_perm := Finset.sum_nonneg fun σ _ => hCs_nn σ
    let C_small : ℝ := C_poly * 2 ^ (deg_poly + (N + 2))
    let C_large : ℝ := C_diff + C_tail_perm
    refine ⟨max C_small C_large, le_trans (by positivity) (le_max_left _ _), fun t => ?_⟩
    have h_deriv_eq : haagRuelleDerivSlotChain D r s f j t =
        indexedChain ι r (fun i => Ψ_j i t) := rfl
    rw [h_deriv_eq]
    by_cases ht1 : |t| < 1
    · have ht2 : 1 + |t| ≤ 2 := by linarith
      have ht_nn : 0 ≤ 1 + |t| := by positivity
      calc ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_j i t))‖ *
            (1 + |t|) ^ (N + 2)
          ≤ (C_poly * (1 + |t|) ^ deg_poly) * (1 + |t|) ^ (N + 2) :=
            mul_le_mul_of_nonneg_right (hCpoly_bd t) (pow_nonneg ht_nn _)
        _ ≤ (C_poly * 2 ^ deg_poly) * 2 ^ (N + 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_nn ht2 _) hCpoly_nn)
              (pow_le_pow_left₀ ht_nn ht2 _) (pow_nonneg ht_nn _) (by positivity)
        _ = C_small := by dsimp [C_small]; rw [pow_add]; ring
        _ ≤ max C_small C_large := le_max_left _ _
    · have ht_ge : 1 ≤ |t| := not_lt.mp ht1
      let m_steps : ℕ := p - j.val
      have hm_lt : j.val + m_steps < r := by omega
      have hsp_right : ∀ u : Fin m_steps, ∀ (α₁ α₂ : ι) (x₁ x₂ : Fin 1 → Fin 4 → ℝ),
          x₁ ∈ tsupport (Φ_j j t α₁ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
          x₂ ∈ tsupport (Φ_j ⟨j.val + 1 + u.val, by omega⟩ t α₂ : (Fin 1 → Fin 4 → ℝ) → ℂ) →
          is_spacelike (x₁ 0 - x₂ 0) := by
        intro u α₁ α₂ x₁ x₂ hx₁ hx₂
        have hu_gt : j < ⟨j.val + 1 + u.val, by omega⟩ := by
          change j.val < j.val + 1 + u.val
          omega
        have hu_ne : j ≠ ⟨j.val + 1 + u.val, by omega⟩ := ne_of_lt hu_gt
        have hx₁_c : Φ_j j t α₁ =
            haagRuelleDerivCoreIndexedTest D (s j) (f j) r_cone hr_cone t α₁ := by
          simp [Φ_j]
        have hx₂_c : Φ_j ⟨j.val + 1 + u.val, by omega⟩ t α₂ =
            haagRuelleCoreIndexedTest D (s ⟨j.val + 1 + u.val, by omega⟩)
              (f ⟨j.val + 1 + u.val, by omega⟩) r_cone hr_cone t α₂ := by
          simp [Φ_j, hu_ne.symm, hu_gt]
        rw [hx₁_c] at hx₁
        rw [hx₂_c] at hx₂
        have hx₁' : x₁ ∈ tsupport (velocityConeCutoff m D.hm
            (dualModeWavepacket D (s j) α₁ (f j)) r_cone hr_cone t) :=
          tsupport_timeModCoreTestFn_subset D.hm
            (dualModeWavepacket D (s j) α₁ (f j)) _ _ _ r_cone hr_cone t hx₁
        have hx₂' : x₂ ∈ tsupport (velocityConeCutoff m D.hm
            (dualModeWavepacket D (s ⟨j.val + 1 + u.val, by omega⟩) α₂
              (f ⟨j.val + 1 + u.val, by omega⟩)) r_cone hr_cone t) :=
          tsupport_timeModCoreTestFn_subset D.hm
            (dualModeWavepacket D (s ⟨j.val + 1 + u.val, by omega⟩) α₂
              (f ⟨j.val + 1 + u.val, by omega⟩)) _ _ _ r_cone hr_cone t hx₂
        have hd_le : 5 * r_cone ≤ d_of ⟨j.val + 1 + u.val, by omega⟩ := by
          have h1 : d_min ≤ d_of ⟨j.val + 1 + u.val, by omega⟩ :=
            Finset.inf'_le d_of (Finset.mem_univ _)
          dsimp [r_cone]
          linarith
        have h_sep_orig :=
          (exists_pos_sep_of_velocityDisjoint D.hm (hf hu_ne)).choose_spec.2
        have h_sep_d : ∀ v₁ ∈ velocitySupport m (dualModeWavepacket D (s j) α₁ (f j)),
            ∀ v₂ ∈ velocitySupport m (dualModeWavepacket D (s ⟨j.val + 1 + u.val, by omega⟩) α₂
              (f ⟨j.val + 1 + u.val, by omega⟩)),
            d_of ⟨j.val + 1 + u.val, by omega⟩ ≤ ‖v₁ - v₂‖ := fun v₁ hv₁ v₂ hv₂ => by
          have h_eq_d : d_of ⟨j.val + 1 + u.val, by omega⟩ =
              (exists_pos_sep_of_velocityDisjoint D.hm (hf hu_ne)).choose := by
            dsimp [d_of]
            exact dite_eq_left hu_gt
          rw [h_eq_d]
          exact h_sep_orig v₁ (velocitySupport_dualModeWavepacket_subset D (s j) α₁ (f j) hv₁)
            v₂ (velocitySupport_dualModeWavepacket_subset D
              (s ⟨j.val + 1 + u.val, by omega⟩) α₂ (f ⟨j.val + 1 + u.val, by omega⟩) hv₂)
        exact spacelike_velocityConeCutoffs_of_radius D.hm hr_cone hd_le h_sep_d ht_ge hx₁' hx₂'
      obtain ⟨σ, ⟨hσ_j, _, _, _⟩, h_swap_eq⟩ := wightmanIndexedVec_indexedChain_move_right
        D.wightman.WData D.locality r (fun i => Φ_j i t) j m_steps hm_lt hsp_right
      have hσ_p : σ ⟨p, by omega⟩ = j := by
        refine Eq.trans (congrArg σ ?_) hσ_j
        ext
        simp [m_steps]
        omega
      let σ_sub : { σ : Equiv.Perm (Fin r) // σ ⟨p, by omega⟩ = j } := ⟨σ, hσ_p⟩
      have h_η_norm : ‖η ^ m_steps‖ = 1 := by
        rw [norm_pow]
        rcases D.mode.hη with h1 | h1 <;> simp [h1]
      have h_cast :
          wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j (σ i) t)) =
          wightmanIndexedVec D.wightman.WData (p + 1)
            (indexedChain ι (p + 1) (fun i => Φ_j (σ (Fin.cast hp_eq i)) t)) :=
        wightmanIndexedVec_indexedChain_congr_cast D.wightman.WData hp_eq.symm
          (fun i => Φ_j (σ i) t) (fun i => Φ_j (σ (Fin.cast hp_eq i)) t) fun i => by
            congr 2
      have h_last_val : Φ_j (σ (Fin.cast hp_eq (Fin.last p))) t =
          haagRuelleDerivCoreIndexedTest D (s j) (f j) r_cone hr_cone t := by
        have h_eq_p : (Fin.cast hp_eq (Fin.last p) : Fin r) = ⟨p, by omega⟩ := by
          ext; simp
        rw [h_eq_p, hσ_p]
        simp [Φ_j]
      let base_fn : Fin (p + 1) → ι → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
        fun i => Φ_j (σ (Fin.cast hp_eq i)) t
      have h_split_last : base_fn = Function.update base_fn (Fin.last p)
          (haagRuelleDerivIndexedTest D (s j) (f j) t -
            haagRuelleDerivTailIndexedTest D (s j) (f j) r_cone hr_cone t) := by
        ext i α x
        by_cases hi : i = Fin.last p
        · subst hi
          rw [Function.update_self]
          change Φ_j (σ (Fin.cast hp_eq (Fin.last p))) t α x = _
          rw [h_last_val]
          change haagRuelleDerivCoreIndexedTest D (s j) (f j) r_cone hr_cone t α x =
            (haagRuelleDerivIndexedTest D (s j) (f j) t α -
              haagRuelleDerivTailIndexedTest D (s j) (f j) r_cone hr_cone t α) x
          rw [← haagRuelleDerivIndexedTest_sub_core D (s j) (f j) r_cone hr_cone t α]
          simp
        · rw [Function.update_of_ne hi]
      have h_zero_deriv : wightmanIndexedVec D.wightman.WData (p + 1)
          (indexedChain ι (p + 1) (Function.update base_fn (Fin.last p)
            (haagRuelleDerivIndexedTest D (s j) (f j) t))) = 0 := by
        have h_tail_zero : wightmanIndexedVec D.wightman.WData 1
            (indexedChain ι 1 (fun u =>
              Function.update base_fn (Fin.last p)
                (haagRuelleDerivIndexedTest D (s j) (f j) t) (Fin.natAdd p u))) =
            (0 : ℂ) • D.vacuum := by
          rw [zero_smul]
          have h_eq_d : indexedChain ι 1 (fun u =>
              Function.update base_fn (Fin.last p)
                (haagRuelleDerivIndexedTest D (s j) (f j) t) (Fin.natAdd p u)) =
              haagRuelleDerivApply D (s j) (f j) t 0 (vacuumIndexedSchwartz ι) := by
            dsimp [indexedChain, haagRuelleDerivApply]
            congr 1
            have h_lp : (Fin.natAdd p (0 : Fin 1) : Fin (p + 1)) = Fin.last p := by
              ext; simp
            rw [h_lp, Function.update_self]
          rw [h_eq_d]
          exact haagRuelleDerivVacCreate_eq_zero D (s j) (f j) t
        have h_con := wightmanIndexedVec_indexedChain_contract_right D.wightman.WData p 1
          (Function.update base_fn (Fin.last p) (haagRuelleDerivIndexedTest D (s j) (f j) t))
          h_tail_zero
        rw [zero_smul] at h_con
        exact h_con
      have h_neg_tail : wightmanIndexedVec D.wightman.WData (p + 1)
          (indexedChain ι (p + 1) base_fn) =
          -(wightmanIndexedVec D.wightman.WData (p + 1)
            (indexedChain ι (p + 1) (Function.update base_fn (Fin.last p)
              (haagRuelleDerivTailIndexedTest D (s j) (f j) r_cone hr_cone t)))) := by
        conv_lhs => rw [h_split_last]
        rw [wightmanIndexedVec_indexedChain_update_sub, h_zero_deriv, zero_sub]
      have h_core_norm :
          ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j i t))‖ *
            (1 + |t|) ^ (N + 2) ≤ C_tail_perm := by
        rw [h_swap_eq, norm_smul, h_η_norm, one_mul]
        change ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j (σ i) t))‖ *
            (1 + |t|) ^ (N + 2) ≤ C_tail_perm
        rw [h_cast]
        change ‖wightmanIndexedVec D.wightman.WData (p + 1) (indexedChain ι (p + 1) base_fn)‖ *
            (1 + |t|) ^ (N + 2) ≤ C_tail_perm
        rw [h_neg_tail, norm_neg]
        refine (hCs_bd σ_sub t).trans ?_
        exact Finset.single_le_sum (fun x _ => hCs_nn x) (Finset.mem_univ σ_sub)
      have h_tri : ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_j i t))‖ ≤
          ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_j i t)) -
            wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j i t))‖ +
          ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j i t))‖ := by
        have heq : wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_j i t)) =
            (wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_j i t)) -
              wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j i t))) +
            wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j i t)) := by
          abel
        conv_lhs => rw [heq]
        exact norm_add_le _ _
      have ht_nn : 0 ≤ (1 + |t|) ^ (N + 2) := pow_nonneg (by positivity) _
      calc ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_j i t))‖ *
            (1 + |t|) ^ (N + 2)
          ≤ (‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_j i t)) -
                wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j i t))‖ +
              ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j i t))‖) *
              (1 + |t|) ^ (N + 2) := mul_le_mul_of_nonneg_right h_tri ht_nn
        _ = ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Ψ_j i t)) -
                wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j i t))‖ *
                (1 + |t|) ^ (N + 2) +
              ‖wightmanIndexedVec D.wightman.WData r (indexedChain ι r (fun i => Φ_j i t))‖ *
                (1 + |t|) ^ (N + 2) := by ring
        _ ≤ C_diff + C_tail_perm := add_le_add (hCdiff_bd t) h_core_norm
        _ = C_large := rfl
        _ ≤ max C_small C_large := le_max_right _ _
  choose C_j hCj_nn hCj_bd using h_slot
  refine ⟨∑ j : Fin r, C_j j, Finset.sum_nonneg fun j _ => hCj_nn j, fun t => ?_⟩
  rw [(hasDerivAt_haagRuelleChainVec D r s f t).deriv]
  have ht_nn : 0 ≤ (1 + |t|) ^ (N + 2) := pow_nonneg (by positivity) _
  calc ‖∑ j : Fin r, wightmanIndexedVec D.wightman.WData r
          (haagRuelleDerivSlotChain D r s f j t)‖ * (1 + |t|) ^ (N + 2)
      ≤ (∑ j : Fin r, ‖wightmanIndexedVec D.wightman.WData r
          (haagRuelleDerivSlotChain D r s f j t)‖) * (1 + |t|) ^ (N + 2) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) ht_nn
    _ = ∑ j : Fin r, ‖wightmanIndexedVec D.wightman.WData r
          (haagRuelleDerivSlotChain D r s f j t)‖ * (1 + |t|) ^ (N + 2) := Finset.sum_mul _ _ _
    _ ≤ ∑ j : Fin r, C_j j := Finset.sum_le_sum fun j _ => hCj_bd j t

lemma exists_tendsto_atTop_atBot_of_hasDerivAt_inv_sq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Ψ Ψ' : ℝ → E) (hderiv : ∀ t : ℝ, HasDerivAt Ψ (Ψ' t) t)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ t : ℝ, ‖Ψ' t‖ ≤ C * (1 + |t|)⁻¹ ^ 2) :
    (∃ Φ_out : E, Tendsto Ψ atTop (𝓝 Φ_out) ∧
        ∀ t : ℝ, 0 ≤ t → ‖Ψ t - Φ_out‖ ≤ C * (1 + t)⁻¹) ∧
      (∃ Φ_in : E, Tendsto Ψ atBot (𝓝 Φ_in) ∧
        ∀ t : ℝ, t ≤ 0 → ‖Ψ t - Φ_in‖ ≤ C * (1 - t)⁻¹) := by
  have h_diff_bound : ∀ (Ψ_f Ψ_f' : ℝ → E),
      (∀ t : ℝ, HasDerivAt Ψ_f (Ψ_f' t) t) →
      (∀ t : ℝ, ‖Ψ_f' t‖ ≤ C * (1 + |t|)⁻¹ ^ 2) →
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → ‖Ψ_f b - Ψ_f a‖ ≤ C * ((1 + a)⁻¹ - (1 + b)⁻¹) := by
    intro Ψ_f Ψ_f' hf_deriv hf_bd a b ha hab
    let g : ℝ → E := fun x => Ψ_f x - Ψ_f a
    let B : ℝ → ℝ := fun x => C * ((1 + a)⁻¹ - (1 + x)⁻¹)
    let B' : ℝ → ℝ := fun x => C * (1 + x)⁻¹ ^ 2
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      Continuous.continuousOn (continuous_iff_continuousAt.mpr
        fun x => ((hf_deriv x).continuousAt.sub continuousAt_const))
    have hg_deriv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt g (Ψ_f' x) (Set.Ici x) x :=
      fun x _ => ((hf_deriv x).sub_const (Ψ_f a)).hasDerivWithinAt
    have hB_cont : ContinuousOn B (Set.Icc a b) := by
      refine continuousOn_const.mul (continuousOn_const.sub ?_)
      have h1x : ContinuousOn (fun x : ℝ => 1 + x) (Set.Icc a b) :=
        continuousOn_const.add continuousOn_id
      exact h1x.inv₀ fun x hx => by linarith [hx.1, ha]
    have hB_deriv : ∀ x ∈ Set.Ico a b, HasDerivWithinAt B (B' x) (Set.Ici x) x := by
      intro x hx
      have hx_pos : 0 < 1 + x := by linarith [hx.1, ha]
      have h_lin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have h_inv : HasDerivAt (fun y : ℝ => (1 + y)⁻¹) (-(1 + x)⁻¹ ^ 2) x := by
        refine (h_lin.inv hx_pos.ne').congr_deriv ?_
        field_simp [hx_pos.ne']
      have h_full : HasDerivAt B (B' x) x := by
        refine ((hasDerivAt_const x (1 + a)⁻¹).sub h_inv |>.const_mul C).congr_deriv ?_
        dsimp [B']
        ring
      exact h_full.hasDerivWithinAt
    have h_fenc : ∀ x ∈ Set.Ico a b, ‖Ψ_f' x‖ ≤ B' x := by
      intro x hx
      have hx0 : 0 ≤ x := le_trans ha hx.1
      have h_abs : |x| = x := abs_of_nonneg hx0
      simpa [B', h_abs] using hf_bd x
    have h_ga : ‖g a‖ ≤ B a := by simp [g, B]
    have h_res := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      hg_cont hg_deriv h_ga hB_cont hB_deriv h_fenc (Set.right_mem_Icc.mpr hab)
    exact h_res
  have h_conv : ∀ (Ψ_f Ψ_f' : ℝ → E),
      (∀ t : ℝ, HasDerivAt Ψ_f (Ψ_f' t) t) →
      (∀ t : ℝ, ‖Ψ_f' t‖ ≤ C * (1 + |t|)⁻¹ ^ 2) →
      ∃ Φ : E, Tendsto Ψ_f atTop (𝓝 Φ) ∧ ∀ t : ℝ, 0 ≤ t → ‖Ψ_f t - Φ‖ ≤ C * (1 + t)⁻¹ := by
    intro Ψ_f Ψ_f' hf_deriv hf_bd
    have h_cauchy : Cauchy (Filter.map Ψ_f atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      let M : ℝ := max 0 (2 * (C + 1) / ε)
      refine ⟨Ψ_f '' Set.Ici M,
        Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨M, fun x hx => Set.mem_image_of_mem Ψ_f hx⟩),
        ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hM0 : 0 ≤ M := le_max_left _ _
      have hx' : M ≤ x := Set.mem_Ici.mp hx
      have hy' : M ≤ y := Set.mem_Ici.mp hy
      have ha : 0 ≤ min x y := le_trans hM0 (le_min hx' hy')
      have hb_le : min x y ≤ max x y := min_le_max
      have h_bd_sub := h_diff_bound Ψ_f Ψ_f' hf_deriv hf_bd (min x y) (max x y) ha hb_le
      have h_norm : ‖Ψ_f x - Ψ_f y‖ = ‖Ψ_f (max x y) - Ψ_f (min x y)‖ := by
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy, min_eq_left hxy, norm_sub_rev]
        · rw [max_eq_left hyx, min_eq_right hyx]
      have h_b_nn : 0 ≤ (1 + max x y)⁻¹ := inv_nonneg.mpr (by linarith [le_trans ha hb_le])
      have h_inv_le : (1 + min x y)⁻¹ ≤ (1 + M)⁻¹ :=
        inv_anti₀ (by linarith [hM0]) (by linarith [le_min hx' hy'])
      have h_lt_eps : C * (1 + M)⁻¹ < ε := by
        have hM_pos : 0 < 1 + M := by linarith [le_max_left 0 (2 * (C + 1) / ε)]
        have hM_big : 2 * (C + 1) / ε ≤ M := le_max_right _ _
        rw [← div_eq_mul_inv, div_lt_iff₀ hM_pos]
        have h1 : 2 * (C + 1) ≤ ε * M := by
          simpa [mul_comm] using (div_le_iff₀ hε).mp hM_big
        linarith
      rw [dist_eq_norm, h_norm]
      refine h_bd_sub.trans_lt ?_
      have h1 : C * ((1 + min x y)⁻¹ - (1 + max x y)⁻¹) ≤ C * (1 + min x y)⁻¹ :=
        mul_le_mul_of_nonneg_left (sub_le_self _ h_b_nn) hC
      have h2 : C * (1 + min x y)⁻¹ ≤ C * (1 + M)⁻¹ := mul_le_mul_of_nonneg_left h_inv_le hC
      linarith
    obtain ⟨Φ, hΦ⟩ := cauchy_map_iff_exists_tendsto.mp h_cauchy
    refine ⟨Φ, hΦ, fun t ht => ?_⟩
    have h_lim : Tendsto (fun b : ℝ => ‖Ψ_f b - Ψ_f t‖) atTop (𝓝 ‖Φ - Ψ_f t‖) :=
      (hΦ.sub_const (Ψ_f t)).norm
    have h_ev : ∀ᶠ b : ℝ in atTop, ‖Ψ_f b - Ψ_f t‖ ≤ C * (1 + t)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop t] with b hb
      have hb_nn : 0 ≤ (1 + b)⁻¹ := inv_nonneg.mpr (by linarith)
      exact (h_diff_bound Ψ_f Ψ_f' hf_deriv hf_bd t b ht hb).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ hb_nn) hC)
    rw [norm_sub_rev]
    exact le_of_tendsto h_lim h_ev
  refine ⟨h_conv Ψ Ψ' hderiv hbd, ?_⟩
  let Ψ_neg : ℝ → E := fun s => Ψ (-s)
  let Ψ_neg' : ℝ → E := fun s => -Ψ' (-s)
  have hneg_deriv : ∀ s : ℝ, HasDerivAt Ψ_neg (Ψ_neg' s) s := fun s => by
    have h := (hderiv (-s)).scomp s (hasDerivAt_neg s)
    rw [neg_one_smul] at h
    exact h
  have hneg_bd : ∀ s : ℝ, ‖Ψ_neg' s‖ ≤ C * (1 + |s|)⁻¹ ^ 2 := fun s => by
    dsimp [Ψ_neg']
    rw [norm_neg, ← abs_neg s]
    exact hbd (-s)
  obtain ⟨Φ_in, hΦ_in, hΦ_in_bd⟩ := h_conv Ψ_neg Ψ_neg' hneg_deriv hneg_bd
  refine ⟨Φ_in, ?_, fun t ht => ?_⟩
  · refine (hΦ_in.comp Filter.tendsto_neg_atBot_atTop).congr fun t => ?_
    dsimp [Ψ_neg]
    rw [neg_neg]
  · have h := hΦ_in_bd (-t) (neg_nonneg.mpr ht)
    dsimp [Ψ_neg] at h
    rwa [neg_neg, ← sub_eq_add_neg] at h


end

end

end QFT
