import QFT.Envelope.Core.Basic

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix

namespace QFT

noncomputable section

lemma s61_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma s61_fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

noncomputable def hartogsDiscIntegralC {m : ℕ} (f : (Fin m → ℂ) → ℂ)
    (γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)) (z : Fin m → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ u in C(0, 1), (u - 0)⁻¹ • f (γ z u)

lemma hartogsDiscIntegralC_eq_intervalIntegral {m : ℕ} (f : (Fin m → ℂ) → ℂ)
    (γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)) (z : Fin m → ℂ) :
    hartogsDiscIntegralC f γ z =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (γ z (circleMap 0 1 θ)) := by
  have h_integrand : ∀ θ : ℝ,
      deriv (circleMap (0 : ℂ) 1) θ • ((circleMap 0 1 θ - 0)⁻¹ • f (γ z (circleMap 0 1 θ))) =
        Complex.I * f (γ z (circleMap 0 1 θ)) := by
    intro θ
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul]
    have hne : circleMap 0 1 θ ≠ 0 := by
      rw [circleMap, zero_add, Complex.ofReal_one, one_mul]
      exact Complex.exp_ne_zero _
    calc (circleMap 0 1 θ * Complex.I) * ((circleMap 0 1 θ)⁻¹ * f (γ z (circleMap 0 1 θ)))
        = (circleMap 0 1 θ * (circleMap 0 1 θ)⁻¹) * (Complex.I * f (γ z (circleMap 0 1 θ))) := by
          ring
      _ = Complex.I * f (γ z (circleMap 0 1 θ)) := by rw [mul_inv_cancel₀ hne, one_mul]
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap (0 : ℂ) 1) θ • ((circleMap 0 1 θ - 0)⁻¹ • f (γ z (circleMap 0 1 θ))) = _
  simp_rw [h_integrand]
  rw [intervalIntegral.integral_const_mul, smul_eq_mul]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    norm_num [Real.pi_ne_zero]
  field_simp [hpi, Complex.I_ne_zero]

lemma hartogsDiscIntegralC_eq_self {m : ℕ} {D : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)} {z : Fin m → ℂ}
    (hγ_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1))
    (hγ0 : γ z 0 = z) (h_maps : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D) :
    hartogsDiscIntegralC f γ z = f z := by
  have h_comp : DifferentiableOn ℂ (fun u => f (γ z u)) (Metric.closedBall (0 : ℂ) 1) :=
    hf.comp hγ_diff fun u hu => h_maps u hu
  have h_cauchy := DifferentiableOn.circleIntegral_sub_inv_smul h_comp
    (Metric.mem_ball_self zero_lt_one)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have h_mul : (∮ u in C(0, 1), (u - 0)⁻¹ * f (γ z u)) =
      (2 * Real.pi * Complex.I : ℂ) * f (γ z 0) := by
    simpa only [smul_eq_mul] using h_cauchy
  dsimp [hartogsDiscIntegralC]
  rw [h_mul, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul, hγ0]

lemma differentiableOn_hartogsDiscIntegralC_on {m : ℕ}
    {D W U_z : Set (Fin m → ℂ)} {U_u : Set ℂ}
    (hD_open : IsOpen D) (hW_open : IsOpen W)
    (hUz_open : IsOpen U_z) (hUu_open : IsOpen U_u)
    (hW_sub : W ⊆ U_z) (hS_sub : Metric.sphere (0 : ℂ) 1 ⊆ U_u)
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)}
    (hγ : ContDiffOn ℂ 1 (Function.uncurry γ) (U_z ×ˢ U_u))
    (h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D) :
    DifferentiableOn ℂ (hartogsDiscIntegralC f γ) W := by
  have h_fun_eq : hartogsDiscIntegralC f γ = fun z => (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (γ z (circleMap 0 1 θ)) := by
    ext z
    rw [hartogsDiscIntegralC_eq_intervalIntegral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [h_fun_eq]
  refine DifferentiableOn.const_mul ?_ _
  have hdf_cont : ContinuousOn (fderiv ℂ f) D :=
    Distribution.continuousOn_fderiv_of_differentiableOn hD_open hf
  have hU_open : IsOpen (U_z ×ˢ U_u) := hUz_open.prod hUu_open
  have hγ_diff : DifferentiableOn ℂ (Function.uncurry γ) (U_z ×ˢ U_u) :=
    hγ.differentiableOn one_ne_zero
  have hdγ_cont : ContinuousOn (fderiv ℂ (Function.uncurry γ)) (U_z ×ˢ U_u) :=
    hγ.continuousOn_fderiv_of_isOpen hU_open le_rfl
  intro z₀ hz₀
  rcases Metric.nhds_basis_closedBall.mem_iff.mp (hW_open.mem_nhds hz₀) with ⟨δ, hδ, hδ_sub⟩
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let F : (Fin m → ℂ) → ℝ → ℂ := fun z θ => f (γ z (circleMap 0 1 θ))
  let L₁ : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) × ℂ :=
    (ContinuousLinearMap.id ℂ (Fin m → ℂ)).prod 0
  let F' : (Fin m → ℂ) → ℝ → ((Fin m → ℂ) →L[ℂ] ℂ) :=
    fun z θ => (fderiv ℂ f (γ z (circleMap 0 1 θ))).comp
      ((fderiv ℂ (Function.uncurry γ) (z, circleMap 0 1 θ)).comp L₁)
  have h_circ_mem : ∀ θ : ℝ, circleMap (0 : ℂ) 1 θ ∈ Metric.sphere (0 : ℂ) 1 := by
    intro θ
    rw [Metric.mem_sphere, circleMap, dist_zero_right, zero_add, Complex.ofReal_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  have h_mem_D : ∀ z ∈ Metric.closedBall z₀ δ, ∀ θ : ℝ, γ z (circleMap 0 1 θ) ∈ D :=
    fun z hz θ => h_sphere z (hδ_sub hz) (circleMap 0 1 θ) (h_circ_mem θ)
  have h_mem_U : ∀ z ∈ Metric.closedBall z₀ δ, ∀ θ : ℝ,
      (z, circleMap (0 : ℂ) 1 θ) ∈ U_z ×ˢ U_u :=
    fun z hz θ => ⟨hW_sub (hδ_sub hz), hS_sub (h_circ_mem θ)⟩
  let K : Set ((Fin m → ℂ) × ℝ) :=
    Metric.closedBall z₀ δ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := (isCompact_closedBall z₀ δ).prod isCompact_Icc
  have h_arg_cont : Continuous (fun p : (Fin m → ℂ) × ℝ => (p.1, circleMap (0 : ℂ) 1 p.2)) :=
    continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd)
  have hF'_cont_on : ContinuousOn (fun p : (Fin m → ℂ) × ℝ => F' p.1 p.2) K := by
    let mapG : (Fin m → ℂ) × ℝ → Fin m → ℂ := fun p => γ p.1 (circleMap 0 1 p.2)
    have hmapG_cont : ContinuousOn mapG K :=
      hγ_diff.continuousOn.comp h_arg_cont.continuousOn fun p hp => h_mem_U p.1 hp.1 p.2
    have h_fderiv_f_cont : ContinuousOn (fun p : (Fin m → ℂ) × ℝ =>
        fderiv ℂ f (mapG p)) K :=
      hdf_cont.comp hmapG_cont fun p hp => h_mem_D p.1 hp.1 p.2
    have h_fderiv_g_cont : ContinuousOn (fun p : (Fin m → ℂ) × ℝ =>
        (fderiv ℂ (Function.uncurry γ) (p.1, circleMap 0 1 p.2)).comp L₁) K := by
      have h_pair : ContinuousOn (fun p : (Fin m → ℂ) × ℝ =>
          fderiv ℂ (Function.uncurry γ) (p.1, circleMap 0 1 p.2)) K :=
        hdγ_cont.comp h_arg_cont.continuousOn fun p hp => h_mem_U p.1 hp.1 p.2
      exact ((ContinuousLinearMap.compL ℂ (Fin m → ℂ)
        ((Fin m → ℂ) × ℂ) (Fin m → ℂ)).flip L₁).continuous.comp_continuousOn h_pair
    have h_comp_op : Continuous (fun P : (((Fin m → ℂ) →L[ℂ] ℂ) ×
        ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ))) => P.1.comp P.2) :=
      (ContinuousLinearMap.compL ℂ (Fin m → ℂ) (Fin m → ℂ) ℂ).continuous₂
    exact h_comp_op.comp_continuousOn (h_fderiv_f_cont.prodMk h_fderiv_g_cont)
  rcases hK_comp.exists_bound_of_continuousOn hF'_cont_on with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have h_fin_ioc : MeasureTheory.volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have h_bound_int : MeasureTheory.Integrable (fun _ : ℝ => M) μ :=
    MeasureTheory.integrableOn_const (hs := h_fin_ioc.ne)
  have h_slice_cont : ∀ z ∈ Metric.closedBall z₀ δ,
      Continuous (fun θ : ℝ => γ z (circleMap 0 1 θ)) :=
    fun z hz => hγ_diff.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_circleMap 0 1)) fun θ => h_mem_U z hz θ
  have hF_meas : ∀ z ∈ Metric.ball z₀ δ, MeasureTheory.AEStronglyMeasurable (F z) μ := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall z₀ δ := Metric.ball_subset_closedBall hz
    have h_cont : Continuous (F z) :=
      hf.continuousOn.comp_continuous (h_slice_cont z hz_cb) fun θ => h_mem_D z hz_cb θ
    exact h_cont.aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F z₀) μ := by
    have hz0_cb : z₀ ∈ Metric.closedBall z₀ δ := Metric.mem_closedBall_self hδ.le
    have h_cont : Continuous (F z₀) :=
      hf.continuousOn.comp_continuous (h_slice_cont z₀ hz0_cb) fun θ => h_mem_D z₀ hz0_cb θ
    exact (h_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' z₀) μ := by
    have hz0_cb : z₀ ∈ Metric.closedBall z₀ δ := Metric.mem_closedBall_self hδ.le
    have h_cont : Continuous (F' z₀) := by
      have h_df_cont : Continuous (fun θ : ℝ => fderiv ℂ f (γ z₀ (circleMap 0 1 θ))) :=
        hdf_cont.comp_continuous (h_slice_cont z₀ hz0_cb) fun θ => h_mem_D z₀ hz0_cb θ
      have h_pair_c : Continuous (fun θ : ℝ =>
          fderiv ℂ (Function.uncurry γ) (z₀, circleMap 0 1 θ)) :=
        hdγ_cont.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 1))
          fun θ => h_mem_U z₀ hz0_cb θ
      have h_dg_cont : Continuous (fun θ : ℝ =>
          (fderiv ℂ (Function.uncurry γ) (z₀, circleMap 0 1 θ)).comp L₁) :=
        ((ContinuousLinearMap.compL ℂ (Fin m → ℂ)
          ((Fin m → ℂ) × ℂ) (Fin m → ℂ)).flip L₁).continuous.comp h_pair_c
      exact ((ContinuousLinearMap.compL ℂ (Fin m → ℂ)
        (Fin m → ℂ) ℂ).continuous₂.comp (h_df_cont.prodMk h_dg_cont))
    exact h_cont.aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z θ‖ ≤ M := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun θ hθ z hz => ?_
    exact (hM₀ (z, θ) ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self hθ⟩).trans
      (le_max_left M₀ 0)
  have h_diff : ∀ᵐ θ ∂μ, ∀ z ∈ Metric.ball z₀ δ, HasFDerivAt (fun w => F w θ) (F' z θ) z := by
    refine Filter.Eventually.of_forall fun θ z hz => ?_
    have hz_cb : z ∈ Metric.closedBall z₀ δ := Metric.ball_subset_closedBall hz
    have hz_D : γ z (circleMap 0 1 θ) ∈ D := h_mem_D z hz_cb θ
    have hdf_at : HasFDerivAt f (fderiv ℂ f (γ z (circleMap 0 1 θ))) (γ z (circleMap 0 1 θ)) :=
      (hf (γ z (circleMap 0 1 θ)) hz_D).differentiableAt (hD_open.mem_nhds hz_D) |>.hasFDerivAt
    have hdγ_at : HasFDerivAt (Function.uncurry γ)
        (fderiv ℂ (Function.uncurry γ) (z, circleMap 0 1 θ)) (z, circleMap 0 1 θ) :=
      (hγ_diff (z, circleMap 0 1 θ) (h_mem_U z hz_cb θ)).differentiableAt
        (hU_open.mem_nhds (h_mem_U z hz_cb θ)) |>.hasFDerivAt
    have hpair_at : HasFDerivAt (fun w : Fin m → ℂ => (w, circleMap 0 1 θ)) L₁ z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const (circleMap 0 1 θ) z)
    have h_inner : HasFDerivAt (fun w => γ w (circleMap 0 1 θ))
        ((fderiv ℂ (Function.uncurry γ) (z, circleMap 0 1 θ)).comp L₁) z := by
      change HasFDerivAt (Function.uncurry γ ∘ fun w => (w, circleMap 0 1 θ)) _ z
      exact hdγ_at.comp z hpair_at
    exact hdf_at.comp z h_inner
  have h_res := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) hF_meas) hF_int hF'_meas
    h_bound h_bound_int h_diff
  exact h_res.differentiableAt.differentiableWithinAt

theorem isHolomorphicExtensionDomainC_union_of_hartogsDiscOn {m : ℕ}
    {D W B₀ U_z : Set (Fin m → ℂ)} {U_u : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (h_inter_pre : IsPreconnected (W ∩ D))
    (hB₀_open : IsOpen B₀) (hB₀_ne : B₀.Nonempty) (hB₀_sub : B₀ ⊆ W ∩ D)
    (hUz_open : IsOpen U_z) (hUu_open : IsOpen U_u)
    (hW_sub : W ⊆ U_z) (hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u)
    {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)}
    (hγ : ContDiffOn ℂ 1 (Function.uncurry γ) (U_z ×ˢ U_u))
    (hγ0 : ∀ z ∈ B₀, γ z 0 = z)
    (h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D)
    (h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D) :
    IsHolomorphicExtensionDomainC D (D ∪ W) := by
  have hDW_open : IsOpen (D ∪ W) := hD_open.union hW_open
  have hDW_conn : IsConnected (D ∪ W) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨zD, hzD⟩ := hD_conn.nonempty
      exact ⟨zD, Or.inl hzD⟩
    · obtain ⟨b₀, hb₀⟩ := hB₀_ne
      have hb₀_inter : b₀ ∈ D ∩ W := ⟨(hB₀_sub hb₀).2, (hB₀_sub hb₀).1⟩
      exact hD_conn.isPreconnected.union' ⟨b₀, hb₀_inter⟩ hW_conn.isPreconnected
  refine ⟨hDW_open, hDW_conn, Set.subset_union_left, fun f hf => ?_⟩
  let G : (Fin m → ℂ) → ℂ := hartogsDiscIntegralC f γ
  have hG_diff : DifferentiableOn ℂ G W :=
    differentiableOn_hartogsDiscIntegralC_on hD_open hW_open hUz_open hUu_open hW_sub
      (Metric.sphere_subset_closedBall.trans hcb_sub) hf hγ h_sphere
  have h_agree_B₀ : Set.EqOn G f B₀ := by
    intro z hz
    have hγz_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1) := by
      have h_pair : DifferentiableOn ℂ (fun u => (z, u)) (Metric.closedBall (0 : ℂ) 1) :=
        (differentiable_const z).differentiableOn.prodMk differentiable_id.differentiableOn
      have h_comp := (hγ.differentiableOn one_ne_zero).comp h_pair fun u hu =>
        ⟨hW_sub (hB₀_sub hz).1, hcb_sub hu⟩
      exact h_comp
    exact hartogsDiscIntegralC_eq_self hf hγz_diff (hγ0 z hz) (h_closed z hz)
  have h_agree_inter : Set.EqOn G f (W ∩ D) := by
    have hzero : Set.EqOn (fun z => G z - f z) 0 (W ∩ D) :=
      differentiableOnC_eqOn_zero_of_isPreconnected (hW_open.inter hD_open) h_inter_pre
        ((hG_diff.mono Set.inter_subset_left).sub (hf.mono Set.inter_subset_right))
        hB₀_open hB₀_sub hB₀_ne fun z hz => by
          change G z - f z = 0
          rw [h_agree_B₀ hz, sub_self]
    intro z hz
    exact sub_eq_zero.mp (hzero hz)
  classical
  let F : (Fin m → ℂ) → ℂ := fun z => if z ∈ D then f z else G z
  have hF_eq_D : Set.EqOn F f D := fun z hz => ite_eq_left hz
  have hF_eq_W : Set.EqOn F G W := fun z hz => by
    by_cases hzD : z ∈ D
    · simp only [F, ite_eq_left hzD]
      exact (h_agree_inter ⟨hz, hzD⟩).symm
    · simp [F, ite_eq_right hzD]
  refine ⟨F, fun z hz => ?_, hF_eq_D⟩
  rcases hz with hzD | hzW
  · exact (((hf z hzD).differentiableAt (hD_open.mem_nhds hzD)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hD_open.mem_nhds hzD) fun w hw =>
        hF_eq_D hw)).differentiableWithinAt
  · exact (((hG_diff z hzW).differentiableAt (hW_open.mem_nhds hzW)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hW_open.mem_nhds hzW) fun w hw =>
        hF_eq_W hw)).differentiableWithinAt

lemma differentiableOn_hartogsDiscIntegral_on {n : ℕ}
    {D W U_z : Set (Fin n → Fin 4 → ℂ)} {U_u : Set ℂ}
    (hD_open : IsOpen D) (hW_open : IsOpen W)
    (hUz_open : IsOpen U_z) (hUu_open : IsOpen U_u)
    (hW_sub : W ⊆ U_z) (hS_sub : Metric.sphere (0 : ℂ) 1 ⊆ U_u)
    {f : (Fin n → Fin 4 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    {γ : (Fin n → Fin 4 → ℂ) → ℂ → (Fin n → Fin 4 → ℂ)}
    (hγ : ContDiffOn ℂ 1 (Function.uncurry γ) (U_z ×ˢ U_u))
    (h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D) :
    DifferentiableOn ℂ (hartogsDiscIntegral f γ) W := by
  have h_fun_eq : hartogsDiscIntegral f γ = fun z => (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (γ z (circleMap 0 1 θ)) := by
    ext z
    rw [hartogsDiscIntegral_eq_intervalIntegral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [h_fun_eq]
  refine DifferentiableOn.const_mul ?_ _
  have hdf_cont : ContinuousOn (fderiv ℂ f) D :=
    continuousOn_fderiv_of_differentiableOn_cfg hD_open hf
  have hU_open : IsOpen (U_z ×ˢ U_u) := hUz_open.prod hUu_open
  have hγ_diff : DifferentiableOn ℂ (Function.uncurry γ) (U_z ×ˢ U_u) :=
    hγ.differentiableOn one_ne_zero
  have hdγ_cont : ContinuousOn (fderiv ℂ (Function.uncurry γ)) (U_z ×ˢ U_u) :=
    hγ.continuousOn_fderiv_of_isOpen hU_open le_rfl
  intro z₀ hz₀
  rcases Metric.nhds_basis_closedBall.mem_iff.mp (hW_open.mem_nhds hz₀) with ⟨δ, hδ, hδ_sub⟩
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let F : (Fin n → Fin 4 → ℂ) → ℝ → ℂ := fun z θ => f (γ z (circleMap 0 1 θ))
  let L₁ : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) × ℂ :=
    (ContinuousLinearMap.id ℂ (Fin n → Fin 4 → ℂ)).prod 0
  let F' : (Fin n → Fin 4 → ℂ) → ℝ → ((Fin n → Fin 4 → ℂ) →L[ℂ] ℂ) :=
    fun z θ => (fderiv ℂ f (γ z (circleMap 0 1 θ))).comp
      ((fderiv ℂ (Function.uncurry γ) (z, circleMap 0 1 θ)).comp L₁)
  have h_circ_mem : ∀ θ : ℝ, circleMap (0 : ℂ) 1 θ ∈ Metric.sphere (0 : ℂ) 1 := by
    intro θ
    rw [Metric.mem_sphere, circleMap, dist_zero_right, zero_add, Complex.ofReal_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  have h_mem_D : ∀ z ∈ Metric.closedBall z₀ δ, ∀ θ : ℝ, γ z (circleMap 0 1 θ) ∈ D :=
    fun z hz θ => h_sphere z (hδ_sub hz) (circleMap 0 1 θ) (h_circ_mem θ)
  have h_mem_U : ∀ z ∈ Metric.closedBall z₀ δ, ∀ θ : ℝ,
      (z, circleMap (0 : ℂ) 1 θ) ∈ U_z ×ˢ U_u :=
    fun z hz θ => ⟨hW_sub (hδ_sub hz), hS_sub (h_circ_mem θ)⟩
  let K : Set ((Fin n → Fin 4 → ℂ) × ℝ) :=
    Metric.closedBall z₀ δ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := (isCompact_closedBall z₀ δ).prod isCompact_Icc
  have h_arg_cont : Continuous
      (fun p : (Fin n → Fin 4 → ℂ) × ℝ => (p.1, circleMap (0 : ℂ) 1 p.2)) :=
    continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd)
  have hF'_cont_on : ContinuousOn (fun p : (Fin n → Fin 4 → ℂ) × ℝ => F' p.1 p.2) K := by
    let mapG : (Fin n → Fin 4 → ℂ) × ℝ → Fin n → Fin 4 → ℂ :=
      fun p => γ p.1 (circleMap 0 1 p.2)
    have hmapG_cont : ContinuousOn mapG K :=
      hγ_diff.continuousOn.comp h_arg_cont.continuousOn fun p hp => h_mem_U p.1 hp.1 p.2
    have h_fderiv_f_cont : ContinuousOn (fun p : (Fin n → Fin 4 → ℂ) × ℝ =>
        fderiv ℂ f (mapG p)) K :=
      hdf_cont.comp hmapG_cont fun p hp => h_mem_D p.1 hp.1 p.2
    have h_fderiv_g_cont : ContinuousOn (fun p : (Fin n → Fin 4 → ℂ) × ℝ =>
        (fderiv ℂ (Function.uncurry γ) (p.1, circleMap 0 1 p.2)).comp L₁) K := by
      have h_pair : ContinuousOn (fun p : (Fin n → Fin 4 → ℂ) × ℝ =>
          fderiv ℂ (Function.uncurry γ) (p.1, circleMap 0 1 p.2)) K :=
        hdγ_cont.comp h_arg_cont.continuousOn fun p hp => h_mem_U p.1 hp.1 p.2
      exact ((ContinuousLinearMap.compL ℂ (Fin n → Fin 4 → ℂ)
        ((Fin n → Fin 4 → ℂ) × ℂ) (Fin n → Fin 4 → ℂ)).flip L₁).continuous.comp_continuousOn h_pair
    have h_comp_op : Continuous (fun P : (((Fin n → Fin 4 → ℂ) →L[ℂ] ℂ) ×
        ((Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ))) => P.1.comp P.2) :=
      (ContinuousLinearMap.compL ℂ (Fin n → Fin 4 → ℂ) (Fin n → Fin 4 → ℂ) ℂ).continuous₂
    exact h_comp_op.comp_continuousOn (h_fderiv_f_cont.prodMk h_fderiv_g_cont)
  rcases hK_comp.exists_bound_of_continuousOn hF'_cont_on with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have h_fin_ioc : MeasureTheory.volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have h_bound_int : MeasureTheory.Integrable (fun _ : ℝ => M) μ :=
    MeasureTheory.integrableOn_const (hs := h_fin_ioc.ne)
  have h_slice_cont : ∀ z ∈ Metric.closedBall z₀ δ,
      Continuous (fun θ : ℝ => γ z (circleMap 0 1 θ)) :=
    fun z hz => hγ_diff.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_circleMap 0 1)) fun θ => h_mem_U z hz θ
  have hF_meas : ∀ z ∈ Metric.ball z₀ δ, MeasureTheory.AEStronglyMeasurable (F z) μ := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall z₀ δ := Metric.ball_subset_closedBall hz
    have h_cont : Continuous (F z) :=
      hf.continuousOn.comp_continuous (h_slice_cont z hz_cb) fun θ => h_mem_D z hz_cb θ
    exact h_cont.aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F z₀) μ := by
    have hz0_cb : z₀ ∈ Metric.closedBall z₀ δ := Metric.mem_closedBall_self hδ.le
    have h_cont : Continuous (F z₀) :=
      hf.continuousOn.comp_continuous (h_slice_cont z₀ hz0_cb) fun θ => h_mem_D z₀ hz0_cb θ
    exact (h_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' z₀) μ := by
    have hz0_cb : z₀ ∈ Metric.closedBall z₀ δ := Metric.mem_closedBall_self hδ.le
    have h_cont : Continuous (F' z₀) := by
      have h_df_cont : Continuous (fun θ : ℝ => fderiv ℂ f (γ z₀ (circleMap 0 1 θ))) :=
        hdf_cont.comp_continuous (h_slice_cont z₀ hz0_cb) fun θ => h_mem_D z₀ hz0_cb θ
      have h_pair_c : Continuous (fun θ : ℝ =>
          fderiv ℂ (Function.uncurry γ) (z₀, circleMap 0 1 θ)) :=
        hdγ_cont.comp_continuous (continuous_const.prodMk (continuous_circleMap 0 1))
          fun θ => h_mem_U z₀ hz0_cb θ
      have h_dg_cont : Continuous (fun θ : ℝ =>
          (fderiv ℂ (Function.uncurry γ) (z₀, circleMap 0 1 θ)).comp L₁) :=
        ((ContinuousLinearMap.compL ℂ (Fin n → Fin 4 → ℂ)
          ((Fin n → Fin 4 → ℂ) × ℂ) (Fin n → Fin 4 → ℂ)).flip L₁).continuous.comp h_pair_c
      exact ((ContinuousLinearMap.compL ℂ (Fin n → Fin 4 → ℂ)
        (Fin n → Fin 4 → ℂ) ℂ).continuous₂.comp (h_df_cont.prodMk h_dg_cont))
    exact h_cont.aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z θ‖ ≤ M := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun θ hθ z hz => ?_
    exact (hM₀ (z, θ) ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self hθ⟩).trans
      (le_max_left M₀ 0)
  have h_diff : ∀ᵐ θ ∂μ, ∀ z ∈ Metric.ball z₀ δ, HasFDerivAt (fun w => F w θ) (F' z θ) z := by
    refine Filter.Eventually.of_forall fun θ z hz => ?_
    have hz_cb : z ∈ Metric.closedBall z₀ δ := Metric.ball_subset_closedBall hz
    have hz_D : γ z (circleMap 0 1 θ) ∈ D := h_mem_D z hz_cb θ
    have hdf_at : HasFDerivAt f (fderiv ℂ f (γ z (circleMap 0 1 θ))) (γ z (circleMap 0 1 θ)) :=
      (hf (γ z (circleMap 0 1 θ)) hz_D).differentiableAt (hD_open.mem_nhds hz_D) |>.hasFDerivAt
    have hdγ_at : HasFDerivAt (Function.uncurry γ)
        (fderiv ℂ (Function.uncurry γ) (z, circleMap 0 1 θ)) (z, circleMap 0 1 θ) :=
      (hγ_diff (z, circleMap 0 1 θ) (h_mem_U z hz_cb θ)).differentiableAt
        (hU_open.mem_nhds (h_mem_U z hz_cb θ)) |>.hasFDerivAt
    have hpair_at : HasFDerivAt (fun w : Fin n → Fin 4 → ℂ => (w, circleMap 0 1 θ)) L₁ z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const (circleMap 0 1 θ) z)
    have h_inner : HasFDerivAt (fun w => γ w (circleMap 0 1 θ))
        ((fderiv ℂ (Function.uncurry γ) (z, circleMap 0 1 θ)).comp L₁) z := by
      change HasFDerivAt (Function.uncurry γ ∘ fun w => (w, circleMap 0 1 θ)) _ z
      exact hdγ_at.comp z hpair_at
    exact hdf_at.comp z h_inner
  have h_res := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) hF_meas) hF_int hF'_meas
    h_bound h_bound_int h_diff
  exact h_res.differentiableAt.differentiableWithinAt

theorem isHolomorphicExtensionDomain_union_of_hartogsDiscOn {n : ℕ}
    {D W B₀ U_z : Set (Fin n → Fin 4 → ℂ)} {U_u : Set ℂ}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (h_inter_pre : IsPreconnected (W ∩ D))
    (hB₀_open : IsOpen B₀) (hB₀_ne : B₀.Nonempty) (hB₀_sub : B₀ ⊆ W ∩ D)
    (hUz_open : IsOpen U_z) (hUu_open : IsOpen U_u)
    (hW_sub : W ⊆ U_z) (hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u)
    {γ : (Fin n → Fin 4 → ℂ) → ℂ → (Fin n → Fin 4 → ℂ)}
    (hγ : ContDiffOn ℂ 1 (Function.uncurry γ) (U_z ×ˢ U_u))
    (hγ0 : ∀ z ∈ B₀, γ z 0 = z)
    (h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D)
    (h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D) :
    IsHolomorphicExtensionDomain D (D ∪ W) := by
  have hDW_open : IsOpen (D ∪ W) := hD_open.union hW_open
  have hDW_conn : IsConnected (D ∪ W) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨zD, hzD⟩ := hD_conn.nonempty
      exact ⟨zD, Or.inl hzD⟩
    · obtain ⟨b₀, hb₀⟩ := hB₀_ne
      have hb₀_inter : b₀ ∈ D ∩ W := ⟨(hB₀_sub hb₀).2, (hB₀_sub hb₀).1⟩
      exact hD_conn.isPreconnected.union' ⟨b₀, hb₀_inter⟩ hW_conn.isPreconnected
  refine ⟨hDW_open, hDW_conn, Set.subset_union_left, fun f hf => ?_⟩
  let G : (Fin n → Fin 4 → ℂ) → ℂ := hartogsDiscIntegral f γ
  have hG_diff : DifferentiableOn ℂ G W :=
    differentiableOn_hartogsDiscIntegral_on hD_open hW_open hUz_open hUu_open hW_sub
      (Metric.sphere_subset_closedBall.trans hcb_sub) hf hγ h_sphere
  have h_agree_B₀ : Set.EqOn G f B₀ := by
    intro z hz
    have hγz_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1) := by
      have h_pair : DifferentiableOn ℂ (fun u => (z, u)) (Metric.closedBall (0 : ℂ) 1) :=
        (differentiable_const z).differentiableOn.prodMk differentiable_id.differentiableOn
      have h_comp := (hγ.differentiableOn one_ne_zero).comp h_pair fun u hu =>
        ⟨hW_sub (hB₀_sub hz).1, hcb_sub hu⟩
      exact h_comp
    exact hartogsDiscIntegral_eq_self hf hγz_diff (hγ0 z hz) (h_closed z hz)
  have h_agree_inter : Set.EqOn G f (W ∩ D) :=
    differentiableOn_eqOn_of_isPreconnected (hW_open.inter hD_open) h_inter_pre
      (hG_diff.mono Set.inter_subset_left) (hf.mono Set.inter_subset_right)
      hB₀_open hB₀_sub hB₀_ne h_agree_B₀
  classical
  let F : (Fin n → Fin 4 → ℂ) → ℂ := fun z => if z ∈ D then f z else G z
  have hF_eq_D : Set.EqOn F f D := fun z hz => ite_eq_left hz
  have hF_eq_W : Set.EqOn F G W := fun z hz => by
    by_cases hzD : z ∈ D
    · simp only [F, ite_eq_left hzD]
      exact (h_agree_inter ⟨hz, hzD⟩).symm
    · simp [F, ite_eq_right hzD]
  refine ⟨F, fun z hz => ?_, hF_eq_D⟩
  rcases hz with hzD | hzW
  · exact (((hf z hzD).differentiableAt (hD_open.mem_nhds hzD)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hD_open.mem_nhds hzD) fun w hw =>
        hF_eq_D hw)).differentiableWithinAt
  · exact (((hG_diff z hzW).differentiableAt (hW_open.mem_nhds hzW)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hW_open.mem_nhds hzW) fun w hw =>
        hF_eq_W hw)).differentiableWithinAt

private lemma contDiffOn_cutSqrt_one :
    ContDiffOn ℂ 1 cutSqrt { w : ℂ | w ∉ nonnegRealRay } := by
  have hopen : IsOpen { w : ℂ | w ∉ nonnegRealRay } := by
    have h_eq : { w : ℂ | w ∉ nonnegRealRay } = (fun w : ℂ => -w) ⁻¹' Complex.slitPlane := by
      ext w
      exact notMem_nonnegRealRay_iff_neg_mem_slitPlane
    rw [h_eq]
    exact Complex.isOpen_slitPlane.preimage continuous_neg
  exact (analyticOnNhd_cutSqrt.contDiffOn hopen.uniqueDiffOn).of_le le_top

private lemma isOpen_inter_preimage_continuousOn {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    {U : Set X} {W : Set Y} {f : X → Y}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hW : IsOpen W) :
    IsOpen (U ∩ f ⁻¹' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxU, hxW⟩
  have hca : ContinuousAt f x := hf.continuousAt (hU.mem_nhds hxU)
  exact Filter.inter_mem (hU.mem_nhds hxU) (hca.preimage_mem_nhds (hW.mem_nhds hxW))

private lemma contDiff_complexMinkowskiSq : ContDiff ℂ 1 complexMinkowskiSq := by
  have h_eq : complexMinkowskiSq =
      fun ζ : Fin 4 → ℂ => ζ 0 ^ 2 - ζ 1 ^ 2 - ζ 2 ^ 2 - ζ 3 ^ 2 := by
    ext ζ; exact complexMinkowskiSq_explicit ζ
  rw [h_eq]
  have hc : ∀ μ : Fin 4, ContDiff ℂ 1 (fun ζ : Fin 4 → ℂ => ζ μ) :=
    fun μ => (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ) μ).contDiff
  exact (((((hc 0).pow 2).sub ((hc 1).pow 2)).sub ((hc 2).pow 2)).sub ((hc 3).pow 2))

private lemma contDiff_invariantMap3 : ContDiff ℂ 1 invariantMap3 := by
  refine contDiff_pi.mpr fun k => ?_
  have hz : ∀ i : Fin 3, ContDiff ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => z i) :=
    fun i => (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => Fin 4 → ℂ) i).contDiff
  fin_cases k
  · exact contDiff_complexMinkowskiSq.comp ((hz 0).sub (hz 1))
  · exact contDiff_complexMinkowskiSq.comp ((hz 1).sub (hz 2))
  · exact contDiff_complexMinkowskiSq.comp ((hz 0).sub (hz 2))

abbrev Fiber3 : Type := (Fin 4 → ℂ) × ℂ × ℂ × ℂ × ℂ × ℂ

def fiberBall3 : Set Fiber3 :=
  Set.univ ×ˢ (Metric.ball (1 : ℂ) (1 / 2) ×ˢ Set.univ ×ˢ Set.univ ×ˢ
    Metric.ball (1 : ℂ) (1 / 2) ×ˢ Set.univ)

def fiberCenter3 : Fiber3 := (0, 1, 0, 0, 1, 0)

private lemma isOpen_fiberBall3 : IsOpen fiberBall3 :=
  isOpen_univ.prod (Metric.isOpen_ball.prod (isOpen_univ.prod (isOpen_univ.prod
    (Metric.isOpen_ball.prod isOpen_univ))))

private lemma isConnected_fiberBall3 : IsConnected fiberBall3 := by
  have hb : IsConnected (Metric.ball (1 : ℂ) (1 / 2)) :=
    ⟨⟨(1 : ℂ), Metric.mem_ball_self (by norm_num)⟩, (convex_ball _ _).isPreconnected⟩
  exact isConnected_univ.prod (hb.prod (isConnected_univ.prod (isConnected_univ.prod
    (hb.prod isConnected_univ))))

private lemma fiberCenter3_mem_fiberBall3 : fiberCenter3 ∈ fiberBall3 := by
  refine ⟨trivial, ?_, trivial, trivial, ?_, trivial⟩ <;>
    simp [fiberCenter3, Metric.mem_ball]

private lemma ne_zero_of_mem_ball_one_half {c : ℂ} (hc : c ∈ Metric.ball (1 : ℂ) (1 / 2)) :
    c ≠ 0 := by
  intro h0
  rw [h0, Metric.mem_ball, dist_zero_left, norm_one] at hc
  norm_num at hc

private def vec4 (a b c d : ℂ) : Fin 4 → ℂ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

def vec3 {α : Type*} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

@[simp] private lemma vec4_0 (a b c d : ℂ) : vec4 a b c d 0 = a := rfl
@[simp] private lemma vec4_1 (a b c d : ℂ) : vec4 a b c d 1 = b := rfl
@[simp] private lemma vec4_2 (a b c d : ℂ) : vec4 a b c d 2 = c := rfl
@[simp] private lemma vec4_3 (a b c d : ℂ) : vec4 a b c d 3 = d := rfl
@[simp] private lemma vec3_0 {α : Type*} (a b c : α) : vec3 a b c 0 = a := rfl
@[simp] private lemma vec3_1 {α : Type*} (a b c : α) : vec3 a b c 1 = b := rfl
@[simp] private lemma vec3_2 {α : Type*} (a b c : α) : vec3 a b c 2 = c := rfl

def chart3 (W : Fin 3 → ℂ) (f : Fiber3) : Fin 3 → Fin 4 → ℂ :=
  let z₂ := f.1
  let lam := f.2.1
  let y₁ := f.2.2.1
  let y₂ := f.2.2.2.1
  let cp := f.2.2.2.2.1
  let c₃ := f.2.2.2.2.2
  let r₁ := lam * cutSqrt (W 0)
  let S₁ := (W 0 + y₁ ^ 2 + y₂ ^ 2) / r₁
  let ξ₁ : Fin 4 → ℂ := vec4 ((r₁ + S₁) / 2) y₁ y₂ ((S₁ - r₁) / 2)
  let qp := (y₁ - Complex.I * y₂) / (2 * r₁)
  let qm := (y₁ + Complex.I * y₂) / (2 * r₁)
  let vp : Fin 4 → ℂ := vec4 qp (1 / 2) (-(Complex.I / 2)) qp
  let vm : Fin 4 → ℂ := vec4 qm (1 / 2) (Complex.I / 2) qm
  let T₃ := (y₁ ^ 2 + y₂ ^ 2 - W 0) / r₁
  let w₃ : Fin 4 → ℂ := vec4 ((r₁ + T₃) / 2) y₁ y₂ ((T₃ - r₁) / 2)
  let μ := (W 2 - W 0 - W 1) / (2 * W 0)
  let Qt := W 1 - μ ^ 2 * W 0
  let cm := (-c₃ ^ 2 * W 0 - Qt) / cp
  let η := cp • vp + cm • vm + c₃ • w₃
  let ξ₂ := μ • ξ₁ + η
  vec3 (z₂ + ξ₁ + ξ₂) (z₂ + ξ₂) z₂

private def chartEta3 (z : Fin 3 → Fin 4 → ℂ) : Fin 4 → ℂ :=
  (z 1 - z 2) -
    ((invariantMap3 z 2 - invariantMap3 z 0 - invariantMap3 z 1) /
      (2 * invariantMap3 z 0)) • (z 0 - z 1)

private def chartQm3 (z : Fin 3 → Fin 4 → ℂ) : ℂ :=
  ((z 0 - z 1) 1 + Complex.I * (z 0 - z 1) 2) / (2 * ((z 0 - z 1) 0 - (z 0 - z 1) 3))

private def chartT3 (z : Fin 3 → Fin 4 → ℂ) : ℂ :=
  ((z 0 - z 1) 1 ^ 2 + (z 0 - z 1) 2 ^ 2 - invariantMap3 z 0) /
    ((z 0 - z 1) 0 - (z 0 - z 1) 3)

private def chartVm3 (z : Fin 3 → Fin 4 → ℂ) : Fin 4 → ℂ :=
  vec4 (chartQm3 z) (1 / 2) (Complex.I / 2) (chartQm3 z)

private def chartW3 (z : Fin 3 → Fin 4 → ℂ) : Fin 4 → ℂ :=
  let r₁ := (z 0 - z 1) 0 - (z 0 - z 1) 3
  let y₁ := (z 0 - z 1) 1
  let y₂ := (z 0 - z 1) 2
  let T₃ := chartT3 z
  vec4 ((r₁ + T₃) / 2) y₁ y₂ ((T₃ - r₁) / 2)

def chartInv3 (z : Fin 3 → Fin 4 → ℂ) : (Fin 3 → ℂ) × Fiber3 :=
  let W := invariantMap3 z
  let ξ₁ := z 0 - z 1
  let r₁ := ξ₁ 0 - ξ₁ 3
  let lam := r₁ / cutSqrt (W 0)
  let η := chartEta3 z
  let cp := -2 * complexMinkowskiBilin η (chartVm3 z)
  let c₃ := -complexMinkowskiBilin η (chartW3 z) / W 0
  (W, (z 2, lam, ξ₁ 1, ξ₁ 2, cp, c₃))

def regularLiftOpen3 (U_W : Set (Fin 3 → ℂ)) : Set (Fin 3 → Fin 4 → ℂ) :=
  { z | invariantMap3 z ∈ U_W ∧ (z 0 - z 1) 0 - (z 0 - z 1) 3 ≠ 0 ∧
    (chartInv3 z).2.2.2.2.2.1 ≠ 0 }

private lemma continuousOn_cutSqrt :
    ContinuousOn cutSqrt { w : ℂ | w ∉ nonnegRealRay } :=
  differentiableOn_cutSqrt.continuousOn

private lemma complexMinkowskiBilin_explicit (u v : Fin 4 → ℂ) :
    complexMinkowskiBilin u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  simp [complexMinkowskiBilin, dotProduct, Matrix.mulVec, minkowskiMetric, Fin.sum_univ_four]
  ring

private lemma chart3_section (W : Fin 3 → ℂ) (hW0 : W 0 ∉ nonnegRealRay) :
    chart3 W fiberCenter3 = sectionMap3 W := by
  have hW0_ne : W 0 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW0
  have hα_sq : cutSqrt (W 0) ^ 2 = W 0 := cutSqrt_sq hW0
  have hα_ne : cutSqrt (W 0) ≠ 0 := cutSqrt_ne_zero hW0
  ext i μ
  rcases s61_fin3_cases i with rfl | rfl | rfl <;>
    rcases s61_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp only [chart3, fiberCenter3, sectionMap3, sectionMap3Param, sectionDiff1,
      sectionDiff2Param, sectionAlpha3, sectionBeta3, sectionDelta3,
      vec3_0, vec3_1, vec3_2, vec4_0, vec4_1, vec4_2, vec4_3,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons,
      Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  all_goals
    field_simp [hα_ne, hW0_ne, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq, hα_sq]
    ring

private lemma invariantMap3_chart3 {W : Fin 3 → ℂ} (hW0 : W 0 ∉ nonnegRealRay)
    {f : Fiber3} (hlam : f.2.1 ≠ 0) (hcp : f.2.2.2.2.1 ≠ 0) :
    invariantMap3 (chart3 W f) = W := by
  have hW0_ne : W 0 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW0
  have hα_sq : cutSqrt (W 0) ^ 2 = W 0 := cutSqrt_sq hW0
  have hα_ne : cutSqrt (W 0) ≠ 0 := cutSqrt_ne_zero hW0
  have hr₁_ne : f.2.1 * cutSqrt (W 0) ≠ 0 := mul_ne_zero hlam hα_ne
  ext k
  rcases s61_fin3_cases k with rfl | rfl | rfl
  · rw [invariantMap3_apply_zero]
    have h01 : chart3 W f 0 - chart3 W f 1 =
        vec4 ((f.2.1 * cutSqrt (W 0) +
            (W 0 + f.2.2.1 ^ 2 + f.2.2.2.1 ^ 2) / (f.2.1 * cutSqrt (W 0))) / 2)
          f.2.2.1 f.2.2.2.1
          (((W 0 + f.2.2.1 ^ 2 + f.2.2.2.1 ^ 2) / (f.2.1 * cutSqrt (W 0)) -
            f.2.1 * cutSqrt (W 0)) / 2) := by
      ext μ
      rcases s61_fin4_cases μ with rfl | rfl | rfl | rfl <;>
        (simp only [chart3, vec3_0, vec3_1, vec4_0, vec4_1, vec4_2, vec4_3,
          Pi.add_apply, Pi.sub_apply]; ring)
    rw [h01, complexMinkowskiSq_explicit]
    simp only [vec4_0, vec4_1, vec4_2, vec4_3]
    field_simp
    ring
  · rw [invariantMap3_apply_one]
    simp only [complexMinkowskiSq_explicit, chart3, vec3_1, vec3_2, vec4_0, vec4_1, vec4_2, vec4_3,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring_nf
    simp only [Complex.I_sq, hα_sq]
    ring
  · rw [invariantMap3_apply_two]
    simp only [complexMinkowskiSq_explicit, chart3, vec3_0, vec3_2, vec4_0, vec4_1, vec4_2, vec4_3,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring_nf
    simp only [Complex.I_sq, hα_sq]
    ring

private lemma chartInv3_chart3 {W : Fin 3 → ℂ} (hW0 : W 0 ∉ nonnegRealRay)
    {f : Fiber3} (hlam : f.2.1 ≠ 0) (hcp : f.2.2.2.2.1 ≠ 0) :
    chartInv3 (chart3 W f) = (W, f) := by
  have hinv := invariantMap3_chart3 hW0 hlam hcp
  have hW0_ne : W 0 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW0
  have hα_sq : cutSqrt (W 0) ^ 2 = W 0 := cutSqrt_sq hW0
  have hα_ne : cutSqrt (W 0) ≠ 0 := cutSqrt_ne_zero hW0
  rcases f with ⟨z₂, lam, y₁, y₂, cp, c₃⟩
  dsimp only at hlam hcp
  have hr₁_ne : lam * cutSqrt (W 0) ≠ 0 := mul_ne_zero hlam hα_ne
  have h_pair :
      (chartInv3 (chart3 W (z₂, lam, y₁, y₂, cp, c₃))).1 = W ∧
      (chartInv3 (chart3 W (z₂, lam, y₁, y₂, cp, c₃))).2.1 = z₂ ∧
      (chartInv3 (chart3 W (z₂, lam, y₁, y₂, cp, c₃))).2.2.1 = lam ∧
      (chartInv3 (chart3 W (z₂, lam, y₁, y₂, cp, c₃))).2.2.2.1 = y₁ ∧
      (chartInv3 (chart3 W (z₂, lam, y₁, y₂, cp, c₃))).2.2.2.2.1 = y₂ ∧
      (chartInv3 (chart3 W (z₂, lam, y₁, y₂, cp, c₃))).2.2.2.2.2.1 = cp ∧
      (chartInv3 (chart3 W (z₂, lam, y₁, y₂, cp, c₃))).2.2.2.2.2.2 = c₃ := by
    refine ⟨hinv, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [chartInv3]
      rw [hinv]
      simp only [chart3, vec3_0, vec3_1, vec4_0, vec4_3, Pi.add_apply, Pi.sub_apply]
      field_simp
      ring
    · simp only [chartInv3, chart3, vec3_0, vec3_1, vec4_1, Pi.add_apply, Pi.sub_apply]
      ring
    · simp only [chartInv3, chart3, vec3_0, vec3_1, vec4_2, Pi.add_apply, Pi.sub_apply]
      ring
    · dsimp only [chartInv3, chartEta3, chartVm3, chartQm3]
      rw [hinv]
      simp only [complexMinkowskiBilin_explicit, chart3,
        vec3_0, vec3_1, vec3_2, vec4_0, vec4_1, vec4_2, vec4_3,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring_nf
      simp only [inv_pow, hα_sq, Complex.I_sq]
      field_simp
      ring
    · dsimp only [chartInv3, chartEta3, chartW3, chartT3]
      rw [hinv]
      have hα_pow4 : cutSqrt (W 0) ^ 4 = W 0 ^ 2 := by
        calc cutSqrt (W 0) ^ 4 = (cutSqrt (W 0) ^ 2) ^ 2 := by ring
          _ = W 0 ^ 2 := by rw [hα_sq]
      simp only [complexMinkowskiBilin_explicit, chart3,
        vec3_0, vec3_1, vec3_2, vec4_0, vec4_1, vec4_2, vec4_3,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring_nf
      simp only [inv_pow, hα_sq, hα_pow4]
      field_simp
      ring
  rcases h_pair with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 (Prod.ext h5 (Prod.ext h6 h7)))))

private lemma chart3_chartInv3 {z : Fin 3 → Fin 4 → ℂ}
    (hz0 : (invariantMap3 z) 0 ∉ nonnegRealRay)
    (hr1 : (z 0 - z 1) 0 - (z 0 - z 1) 3 ≠ 0)
    (hcp : (chartInv3 z).2.2.2.2.2.1 ≠ 0) :
    chart3 (chartInv3 z).1 (chartInv3 z).2 = z := by
  let W := invariantMap3 z
  let ξ₁ : Fin 4 → ℂ := z 0 - z 1
  let ξ₂ : Fin 4 → ℂ := z 1 - z 2
  let r₁ : ℂ := ξ₁ 0 - ξ₁ 3
  let y₁ : ℂ := ξ₁ 1
  let y₂ : ℂ := ξ₁ 2
  let α : ℂ := cutSqrt (W 0)
  have hr1' : r₁ ≠ 0 := hr1
  have hr1'' : ξ₁ 0 - ξ₁ 3 ≠ 0 := hr1
  have hW0_ne : W 0 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hz0
  have hα_ne : α ≠ 0 := cutSqrt_ne_zero hz0
  have hW0_sq : ξ₁ 0 ^ 2 - ξ₁ 1 ^ 2 - ξ₁ 2 ^ 2 - ξ₁ 3 ^ 2 = W 0 := by
    have := complexMinkowskiSq_explicit ξ₁
    rw [← this]
    exact (invariantMap3_apply_zero z).symm
  have hW1_sq : ξ₂ 0 ^ 2 - ξ₂ 1 ^ 2 - ξ₂ 2 ^ 2 - ξ₂ 3 ^ 2 = W 1 := by
    have := complexMinkowskiSq_explicit ξ₂
    rw [← this]
    exact (invariantMap3_apply_one z).symm
  have hW2_sq : (ξ₁ 0 + ξ₂ 0) ^ 2 - (ξ₁ 1 + ξ₂ 1) ^ 2 -
      (ξ₁ 2 + ξ₂ 2) ^ 2 - (ξ₁ 3 + ξ₂ 3) ^ 2 = W 2 := by
    have hsum : ξ₁ + ξ₂ = z 0 - z 2 := by ext k; simp [ξ₁, ξ₂]
    calc (ξ₁ 0 + ξ₂ 0) ^ 2 - (ξ₁ 1 + ξ₂ 1) ^ 2 -
          (ξ₁ 2 + ξ₂ 2) ^ 2 - (ξ₁ 3 + ξ₂ 3) ^ 2
        = complexMinkowskiSq (ξ₁ + ξ₂) := (complexMinkowskiSq_explicit (ξ₁ + ξ₂)).symm
      _ = complexMinkowskiSq (z 0 - z 2) := by rw [hsum]
      _ = W 2 := (invariantMap3_apply_two z).symm
  let S₁ : ℂ := (W 0 + y₁ ^ 2 + y₂ ^ 2) / r₁
  let ξ₁_rec : Fin 4 → ℂ := vec4 ((r₁ + S₁) / 2) y₁ y₂ ((S₁ - r₁) / 2)
  have hξ₁_eq : ξ₁_rec = ξ₁ := by
    ext μ
    rcases s61_fin4_cases μ with rfl | rfl | rfl | rfl
    · simp only [ξ₁_rec, vec4_0, S₁]
      dsimp only [r₁, y₁, y₂]
      field_simp [hr1'']
      linear_combination -hW0_sq
    · rfl
    · rfl
    · simp only [ξ₁_rec, vec4_3, S₁]
      dsimp only [r₁, y₁, y₂]
      field_simp [hr1'']
      linear_combination -hW0_sq
  let qm : ℂ := (y₁ + Complex.I * y₂) / (2 * r₁)
  let qp : ℂ := (y₁ - Complex.I * y₂) / (2 * r₁)
  let vp : Fin 4 → ℂ := vec4 qp (1 / 2) (-(Complex.I / 2)) qp
  let vm : Fin 4 → ℂ := vec4 qm (1 / 2) (Complex.I / 2) qm
  let T₃ : ℂ := (y₁ ^ 2 + y₂ ^ 2 - W 0) / r₁
  let w₃ : Fin 4 → ℂ := vec4 ((r₁ + T₃) / 2) y₁ y₂ ((T₃ - r₁) / 2)
  let μ : ℂ := (W 2 - W 0 - W 1) / (2 * W 0)
  let η : Fin 4 → ℂ := ξ₂ - μ • ξ₁
  let cp : ℂ := -2 * complexMinkowskiBilin η vm
  let c₃ : ℂ := -complexMinkowskiBilin η w₃ / W 0
  let Qt : ℂ := W 1 - μ ^ 2 * W 0
  let cm : ℂ := (-c₃ ^ 2 * W 0 - Qt) / cp
  let η_rec : Fin 4 → ℂ := cp • vp + cm • vm + c₃ • w₃
  have hcp' : cp ≠ 0 := hcp
  have h_bilin_ξ₁_η : complexMinkowskiBilin ξ₁ η = 0 := by
    simp only [complexMinkowskiBilin_explicit, η, μ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hW0_ne]
    rw [← hW0_sq, ← hW1_sq, ← hW2_sq]
    ring
  have h_sq_η : complexMinkowskiSq η = Qt := by
    simp only [complexMinkowskiSq_explicit, η, μ, Qt, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hW0_ne]
    rw [← hW0_sq, ← hW1_sq, ← hW2_sq]
    ring
  have h_sq_rec : complexMinkowskiSq η_rec = Qt := by
    simp only [complexMinkowskiSq_explicit, η_rec, vp, vm, w₃, qp, qm, T₃, cm,
      vec4_0, vec4_1, vec4_2, vec4_3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  let d : Fin 4 → ℂ := η - η_rec
  let d' : Fin 4 → ℂ := d - (2 * d 1) • vm
  have hd'_1 : d' 1 = 0 := by
    simp [d', vm]
    ring
  have h_b_ξ₁ : complexMinkowskiBilin ξ₁ d' = 0 := by
    have hvp : complexMinkowskiBilin ξ₁ vp = 0 := by
      simp only [complexMinkowskiBilin_explicit, vp, qp, vec4_0, vec4_1, vec4_2, vec4_3]
      dsimp only [r₁, y₁, y₂]
      field_simp [hr1'']
      ring
    have hvm : complexMinkowskiBilin ξ₁ vm = 0 := by
      simp only [complexMinkowskiBilin_explicit, vm, qm, vec4_0, vec4_1, vec4_2, vec4_3]
      dsimp only [r₁, y₁, y₂]
      field_simp [hr1'']
      ring
    have hw3 : complexMinkowskiBilin ξ₁ w₃ = 0 := by
      simp only [complexMinkowskiBilin_explicit, w₃, T₃, vec4_0, vec4_1, vec4_2, vec4_3]
      dsimp only [r₁, y₁, y₂]
      rw [← hW0_sq]
      field_simp [hr1'']
      ring
    have h1 : complexMinkowskiBilin ξ₁ η_rec = 0 := by
      simp only [complexMinkowskiBilin_explicit, η_rec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [complexMinkowskiBilin_explicit] at hvp hvm hw3
      linear_combination cp * hvp + cm * hvm + c₃ * hw3
    simp only [complexMinkowskiBilin_explicit, d', d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h0' := h_bilin_ξ₁_η
    simp only [complexMinkowskiBilin_explicit] at h0' h1 hvm
    linear_combination h0' - h1 - (2 * (η 1 - η_rec 1)) * hvm
  have h_b_vm : complexMinkowskiBilin vm d' = 0 := by
    have hvm_rec : complexMinkowskiBilin vm η_rec = -(cp / 2) := by
      simp only [complexMinkowskiBilin_explicit, η_rec, vp, vm, w₃, qp, qm, T₃, cm,
        vec4_0, vec4_1, vec4_2, vec4_3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hvm_sq : complexMinkowskiBilin vm vm = 0 := by
      simp only [complexMinkowskiBilin_explicit, vm, qm, vec4_0, vec4_1, vec4_2, vec4_3]
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hvm_η : complexMinkowskiBilin vm η = -(cp / 2) := by
      have heq : complexMinkowskiBilin vm η = complexMinkowskiBilin η vm := by
        simp only [complexMinkowskiBilin_explicit]; ring
      rw [heq]
      dsimp [cp]
      ring
    simp only [complexMinkowskiBilin_explicit, d', d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [complexMinkowskiBilin_explicit] at hvm_rec hvm_sq hvm_η
    linear_combination hvm_η - hvm_rec - (2 * (η 1 - η_rec 1)) * hvm_sq
  have h_b_w3 : complexMinkowskiBilin w₃ d' = 0 := by
    have hw3_rec : complexMinkowskiBilin w₃ η_rec = -c₃ * W 0 := by
      simp only [complexMinkowskiBilin_explicit, η_rec, vp, vm, w₃, qp, qm, T₃, cm,
        vec4_0, vec4_1, vec4_2, vec4_3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring_nf
    have hw3_vm : complexMinkowskiBilin w₃ vm = 0 := by
      simp only [complexMinkowskiBilin_explicit, w₃, vm, T₃, qm, vec4_0, vec4_1, vec4_2, vec4_3]
      field_simp
      ring
    have hw3_η : complexMinkowskiBilin w₃ η = -c₃ * W 0 := by
      have heq : complexMinkowskiBilin w₃ η = complexMinkowskiBilin η w₃ := by
        simp only [complexMinkowskiBilin_explicit]; ring
      rw [heq]
      dsimp [c₃]
      field_simp
    simp only [complexMinkowskiBilin_explicit, d', d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [complexMinkowskiBilin_explicit] at hw3_rec hw3_vm hw3_η
    linear_combination hw3_η - hw3_rec - (2 * (η 1 - η_rec 1)) * hw3_vm
  have hd'_03 : d' 0 = d' 3 := by
    simp only [complexMinkowskiBilin_explicit, w₃, T₃, vec4_0, vec4_1, vec4_2, vec4_3,
      hd'_1, mul_zero, sub_zero] at h_b_ξ₁ h_b_w3
    have hdiff : (2 : ℂ) * (r₁ * (d' 0 - d' 3)) * (W 0 / r₁) = 0 := by
      dsimp only [r₁, y₁, y₂] at h_b_ξ₁ h_b_w3 ⊢
      rw [← hW0_sq] at h_b_w3 ⊢
      field_simp [hr1''] at h_b_w3 ⊢
      linear_combination (2 * (ξ₁ 0 - ξ₁ 3)) * h_b_ξ₁ - h_b_w3
    have hmul : 2 * W 0 * (d' 0 - d' 3) = 0 := by
      have : (2 : ℂ) * (r₁ * (d' 0 - d' 3)) * (W 0 / r₁) = 2 * W 0 * (d' 0 - d' 3) := by
        field_simp
      rwa [this] at hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hW0_ne))
  have hd'_2 : d' 2 = 0 := by
    simp only [complexMinkowskiBilin_explicit, vm, qm, vec4_0, vec4_1, vec4_2, vec4_3,
      hd'_1, hd'_03, mul_zero, sub_zero] at h_b_vm
    have h2 : -(Complex.I / 2) * d' 2 = 0 := by linear_combination h_b_vm
    exact (mul_eq_zero.mp h2).resolve_left
      (neg_ne_zero.mpr (div_ne_zero Complex.I_ne_zero (by norm_num)))
  have hd'_0 : d' 0 = 0 := by
    simp only [complexMinkowskiBilin_explicit, hd'_1, hd'_2, hd'_03, mul_zero, sub_zero] at h_b_ξ₁
    have hmul : r₁ * d' 3 = 0 := by
      dsimp only [r₁]
      linear_combination h_b_ξ₁
    rw [hd'_03]
    exact (mul_eq_zero.mp hmul).resolve_left hr1'
  have hd'_zero : d' = 0 := by
    ext μ
    rcases s61_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact hd'_0
    · exact hd'_1
    · exact hd'_2
    · exact hd'_03.symm.trans hd'_0
  have hd_eq : d = (2 * d 1) • vm := sub_eq_zero.mp hd'_zero
  have hη_eq_add : η = η_rec + (2 * d 1) • vm := by
    calc η = η_rec + d := by dsimp [d]; abel
      _ = η_rec + (2 * d 1) • vm := by conv_lhs => rw [hd_eq]
  have hsq_cross : complexMinkowskiSq (η_rec + (2 * d 1) • vm) =
      complexMinkowskiSq η_rec - cp * (2 * d 1) := by
    simp only [complexMinkowskiSq_explicit, η_rec, vp, vm, w₃, qp, qm, T₃,
      vec4_0, vec4_1, vec4_2, vec4_3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hd1_zero : d 1 = 0 := by
    have hsq' : Qt = Qt - cp * (2 * d 1) := by
      calc Qt = complexMinkowskiSq η := h_sq_η.symm
        _ = complexMinkowskiSq (η_rec + (2 * d 1) • vm) := by rw [hη_eq_add]
        _ = Qt - cp * (2 * d 1) := by rw [hsq_cross, h_sq_rec]
    have hz : cp * (2 * d 1) = 0 := by
      calc cp * (2 * d 1) = Qt - (Qt - cp * (2 * d 1)) := by ring
        _ = Qt - Qt := by rw [← hsq']
        _ = 0 := sub_self Qt
    have hmul : 2 * cp * d 1 = 0 := by
      calc 2 * cp * d 1 = cp * (2 * d 1) := by ring
        _ = 0 := hz
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hcp')
  have hη_eq : η_rec = η := by
    rw [hη_eq_add, hd1_zero, mul_zero, zero_smul, add_zero]
  have hr1_eq : ((z 0 - z 1) 0 - (z 0 - z 1) 3) / cutSqrt (invariantMap3 z 0) *
      cutSqrt (invariantMap3 z 0) = r₁ := div_mul_cancel₀ _ hα_ne
  have hchart_unfold : chart3 (chartInv3 z).1 (chartInv3 z).2 =
      vec3 (z 2 + ξ₁_rec + (μ • ξ₁_rec + η_rec)) (z 2 + (μ • ξ₁_rec + η_rec)) (z 2) := by
    dsimp only [chartInv3, chart3, chartEta3, chartVm3, chartW3, chartQm3, chartT3]
    simp only [hr1_eq]
    rfl
  rw [hchart_unfold, hξ₁_eq, hη_eq]
  have hsum_eq : μ • ξ₁ + η = ξ₂ := by
    dsimp [η]
    abel
  rw [hsum_eq]
  ext i k
  rcases s61_fin3_cases i with rfl | rfl | rfl <;>
    simp only [vec3_0, vec3_1, vec3_2, ξ₁, ξ₂, Pi.add_apply, Pi.sub_apply]
  all_goals ring

private lemma isOpen_regularLiftOpen3 {U_W : Set (Fin 3 → ℂ)} (hU_open : IsOpen U_W)
    (hU_sub : U_W ⊆ { W : Fin 3 → ℂ | W 0 ∉ nonnegRealRay }) :
    IsOpen (regularLiftOpen3 U_W) := by
  have h1 : IsOpen { z : Fin 3 → Fin 4 → ℂ | invariantMap3 z ∈ U_W } :=
    hU_open.preimage continuous_invariantMap3
  have hξ1_cont : Continuous (fun z : Fin 3 → Fin 4 → ℂ => z 0 - z 1) :=
    (continuous_apply (0 : Fin 3)).sub (continuous_apply (1 : Fin 3))
  have hr1_cont : Continuous (fun z : Fin 3 → Fin 4 → ℂ => (z 0 - z 1) 0 - (z 0 - z 1) 3) :=
    ((continuous_apply (0 : Fin 4)).comp hξ1_cont).sub
      ((continuous_apply (3 : Fin 4)).comp hξ1_cont)
  have h2 : IsOpen { z : Fin 3 → Fin 4 → ℂ | (z 0 - z 1) 0 - (z 0 - z 1) 3 ≠ 0 } :=
    isOpen_compl_singleton.preimage hr1_cont
  obtain ⟨S, hS_eq⟩ : ∃ S : Set (Fin 3 → Fin 4 → ℂ),
      S = { z | invariantMap3 z ∈ U_W } ∩ { z | (z 0 - z 1) 0 - (z 0 - z 1) 3 ≠ 0 } := ⟨_, rfl⟩
  have hS_open : IsOpen S := by rw [hS_eq]; exact h1.inter h2
  have h_eq : regularLiftOpen3 U_W = S ∩ { z | (chartInv3 z).2.2.2.2.2.1 ≠ 0 } := by
    rw [hS_eq]; ext z; simp [regularLiftOpen3, and_assoc]
  rw [h_eq]
  have hW_c : ∀ k : Fin 3, ContinuousOn (fun z : Fin 3 → Fin 4 → ℂ => invariantMap3 z k) S :=
    fun k => ((continuous_apply k).comp continuous_invariantMap3).continuousOn
  obtain ⟨μ_fn, hμ_eq⟩ : ∃ μ_fn : (Fin 3 → Fin 4 → ℂ) → ℂ,
      μ_fn = fun z =>
        (invariantMap3 z 2 - invariantMap3 z 0 - invariantMap3 z 1) / (2 * invariantMap3 z 0) :=
    ⟨_, rfl⟩
  have hμ : ContinuousOn μ_fn S := by
    rw [hμ_eq]
    exact ((hW_c 2 |>.sub (hW_c 0)).sub (hW_c 1)).div (continuousOn_const.mul (hW_c 0)) fun z hz =>
      mul_ne_zero (by norm_num) (ne_zero_of_notMem_nonnegRealRay (hU_sub (hS_eq ▸ hz).1))
  have hη : ContinuousOn chartEta3 S := by
    have hη_eq : chartEta3 = fun z => (z 1 - z 2) - μ_fn z • (z 0 - z 1) := by
      rw [hμ_eq]; rfl
    rw [hη_eq]
    exact ((continuous_apply (1 : Fin 3)).sub (continuous_apply (2 : Fin 3))).continuousOn.sub
      (hμ.smul hξ1_cont.continuousOn)
  have hqm : ContinuousOn chartQm3 S := by
    have hqm_eq : chartQm3 = fun z =>
        ((z 0 - z 1) 1 + Complex.I * (z 0 - z 1) 2) /
          (2 * ((z 0 - z 1) 0 - (z 0 - z 1) 3)) := rfl
    rw [hqm_eq]
    exact (((continuous_apply (1 : Fin 4)).comp hξ1_cont).continuousOn.add
      (continuousOn_const.mul ((continuous_apply (2 : Fin 4)).comp hξ1_cont).continuousOn)).div
      (continuousOn_const.mul hr1_cont.continuousOn) fun z hz =>
      mul_ne_zero (by norm_num) (hS_eq ▸ hz).2
  have hcp_cont : ContinuousOn (fun z : Fin 3 → Fin 4 → ℂ => (chartInv3 z).2.2.2.2.2.1) S := by
    obtain ⟨η_fn, hη_fn⟩ : ∃ η_fn : (Fin 3 → Fin 4 → ℂ) → Fin 4 → ℂ, η_fn = chartEta3 := ⟨_, rfl⟩
    obtain ⟨qm_fn, hqm_fn⟩ : ∃ qm_fn : (Fin 3 → Fin 4 → ℂ) → ℂ, qm_fn = chartQm3 := ⟨_, rfl⟩
    have hcp_eq : (fun z : Fin 3 → Fin 4 → ℂ => (chartInv3 z).2.2.2.2.2.1) =
        fun z => -2 * (η_fn z 0 * qm_fn z - η_fn z 1 * (1 / 2) -
          η_fn z 2 * (Complex.I / 2) - η_fn z 3 * qm_fn z) := by
      rw [hη_fn, hqm_fn]
      ext z
      simp only [chartInv3, complexMinkowskiBilin_explicit, chartVm3, vec4_0, vec4_1, vec4_2,
        vec4_3]
    rw [hcp_eq]
    have hη' : ContinuousOn η_fn S := by rw [hη_fn]; exact hη
    have hqm' : ContinuousOn qm_fn S := by rw [hqm_fn]; exact hqm
    have hηc : ∀ μ : Fin 4, ContinuousOn (fun z => η_fn z μ) S :=
      fun μ => (continuous_apply μ).comp_continuousOn hη'
    exact continuousOn_const.mul
      ((((((hηc 0).mul hqm').sub ((hηc 1).mul continuousOn_const)).sub
        ((hηc 2).mul continuousOn_const)).sub ((hηc 3).mul hqm')))
  exact isOpen_inter_preimage_continuousOn hS_open hcp_cont isOpen_compl_singleton

private lemma contDiffOn_chartInv3_fiber {U_W : Set (Fin 3 → ℂ)}
    (hU_sub : U_W ⊆ { W : Fin 3 → ℂ | W 0 ∉ nonnegRealRay }) :
    ContDiffOn ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => (chartInv3 z).2) (regularLiftOpen3 U_W) := by
  obtain ⟨S, hS_eq⟩ : ∃ S : Set (Fin 3 → Fin 4 → ℂ), S = regularLiftOpen3 U_W := ⟨_, rfl⟩
  rw [← hS_eq]
  have hW_cd : ∀ k : Fin 3, ContDiff ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => invariantMap3 z k) :=
    fun k => (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) k).contDiff.comp
      contDiff_invariantMap3
  have hz_cd : ∀ i : Fin 3, ContDiff ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => z i) :=
    fun i => (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => Fin 4 → ℂ) i).contDiff
  have hξ1 : ContDiffOn ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => z 0 - z 1) S :=
    ((hz_cd 0).sub (hz_cd 1)).contDiffOn
  have hξ2 : ContDiffOn ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => z 1 - z 2) S :=
    ((hz_cd 1).sub (hz_cd 2)).contDiffOn
  have hξ1_c : ∀ μ : Fin 4, ContDiffOn ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => (z 0 - z 1) μ) S :=
    fun μ => (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ)
      μ).contDiff.comp_contDiffOn hξ1
  have hr1 : ContDiffOn ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => (z 0 - z 1) 0 - (z 0 - z 1) 3) S :=
    (hξ1_c 0).sub (hξ1_c 3)
  have hcut : ContDiffOn ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => cutSqrt (invariantMap3 z 0)) S :=
    contDiffOn_cutSqrt_one.comp (f := fun z : Fin 3 → Fin 4 → ℂ => invariantMap3 z 0)
      (hW_cd 0).contDiffOn fun z hz => hU_sub (hS_eq ▸ hz).1
  have hlam : ContDiffOn ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ =>
      ((z 0 - z 1) 0 - (z 0 - z 1) 3) / cutSqrt (invariantMap3 z 0)) S :=
    hr1.div hcut fun z hz => cutSqrt_ne_zero (hU_sub (hS_eq ▸ hz).1)
  have hW0_ne : ∀ z ∈ S, invariantMap3 z 0 ≠ 0 :=
    fun z hz => ne_zero_of_notMem_nonnegRealRay (hU_sub (hS_eq ▸ hz).1)
  obtain ⟨μ_fn, hμ_eq⟩ : ∃ μ_fn : (Fin 3 → Fin 4 → ℂ) → ℂ,
      μ_fn = fun z =>
        (invariantMap3 z 2 - invariantMap3 z 0 - invariantMap3 z 1) / (2 * invariantMap3 z 0) :=
    ⟨_, rfl⟩
  have hμ : ContDiffOn ℂ 1 μ_fn S := by
    rw [hμ_eq]
    exact (((hW_cd 2).sub (hW_cd 0)).sub (hW_cd 1)).contDiffOn.div
      (contDiff_const.mul (hW_cd 0)).contDiffOn fun z hz => mul_ne_zero (by norm_num) (hW0_ne z hz)
  have hη : ContDiffOn ℂ 1 chartEta3 S := by
    have hη_eq : chartEta3 = fun z => (z 1 - z 2) - μ_fn z • (z 0 - z 1) := by
      rw [hμ_eq]; rfl
    rw [hη_eq]
    exact hξ2.sub (hμ.smul hξ1)
  have hη_c : ∀ μ : Fin 4, ContDiffOn ℂ 1 (fun z => chartEta3 z μ) S :=
    fun μ => (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ)
      μ).contDiff.comp_contDiffOn hη
  have hqm : ContDiffOn ℂ 1 chartQm3 S := by
    have hqm_eq : chartQm3 = fun z =>
        ((z 0 - z 1) 1 + Complex.I * (z 0 - z 1) 2) /
          (2 * ((z 0 - z 1) 0 - (z 0 - z 1) 3)) := rfl
    rw [hqm_eq]
    exact ((hξ1_c 1).add (contDiffOn_const.mul (hξ1_c 2))).div
      (contDiffOn_const.mul hr1) fun z hz => mul_ne_zero (by norm_num) (hS_eq ▸ hz).2.1
  have hT3 : ContDiffOn ℂ 1 chartT3 S := by
    have hT3_eq : chartT3 = fun z =>
        ((z 0 - z 1) 1 ^ 2 + (z 0 - z 1) 2 ^ 2 - invariantMap3 z 0) /
          ((z 0 - z 1) 0 - (z 0 - z 1) 3) := rfl
    rw [hT3_eq]
    exact ((((hξ1_c 1).pow 2).add ((hξ1_c 2).pow 2)).sub (hW_cd 0).contDiffOn).div hr1
      fun z hz => (hS_eq ▸ hz).2.1
  have hcp : ContDiffOn ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => (chartInv3 z).2.2.2.2.2.1) S := by
    have hcp_eq : (fun z : Fin 3 → Fin 4 → ℂ => (chartInv3 z).2.2.2.2.2.1) =
        fun z => -2 * (chartEta3 z 0 * chartQm3 z - chartEta3 z 1 * (1 / 2) -
          chartEta3 z 2 * (Complex.I / 2) - chartEta3 z 3 * chartQm3 z) := by
      ext z
      simp only [chartInv3, complexMinkowskiBilin_explicit, chartVm3,
        vec4_0, vec4_1, vec4_2, vec4_3]
    rw [hcp_eq]
    exact contDiffOn_const.mul (((((hη_c 0).mul hqm).sub ((hη_c 1).mul contDiffOn_const)).sub
      ((hη_c 2).mul contDiffOn_const)).sub ((hη_c 3).mul hqm))
  have hc3 : ContDiffOn ℂ 1 (fun z : Fin 3 → Fin 4 → ℂ => (chartInv3 z).2.2.2.2.2.2) S := by
    have hc3_eq : (fun z : Fin 3 → Fin 4 → ℂ => (chartInv3 z).2.2.2.2.2.2) =
        fun z => -(chartEta3 z 0 * (((z 0 - z 1) 0 - (z 0 - z 1) 3 + chartT3 z) / 2) -
          chartEta3 z 1 * (z 0 - z 1) 1 - chartEta3 z 2 * (z 0 - z 1) 2 -
          chartEta3 z 3 * ((chartT3 z - ((z 0 - z 1) 0 - (z 0 - z 1) 3)) / 2)) /
          invariantMap3 z 0 := by
      ext z
      simp only [chartInv3, complexMinkowskiBilin_explicit, chartW3,
        vec4_0, vec4_1, vec4_2, vec4_3]
    rw [hc3_eq]
    have hw0 : ContDiffOn ℂ 1 (fun z => (((z 0 - z 1) 0 - (z 0 - z 1) 3) + chartT3 z) / 2) S :=
      (hr1.add hT3).div_const 2
    have hw3 : ContDiffOn ℂ 1 (fun z => (chartT3 z - ((z 0 - z 1) 0 - (z 0 - z 1) 3)) / 2) S :=
      (hT3.sub hr1).div_const 2
    exact (((((hη_c 0).mul hw0).sub ((hη_c 1).mul (hξ1_c 1))).sub
      ((hη_c 2).mul (hξ1_c 2))).sub ((hη_c 3).mul hw3)).neg.div
      (hW_cd 0).contDiffOn hW0_ne
  have h_fib_eq : (fun z : Fin 3 → Fin 4 → ℂ => (chartInv3 z).2) = fun z =>
      (z 2, ((z 0 - z 1) 0 - (z 0 - z 1) 3) / cutSqrt (invariantMap3 z 0),
        (z 0 - z 1) 1, (z 0 - z 1) 2,
        (chartInv3 z).2.2.2.2.2.1, (chartInv3 z).2.2.2.2.2.2) := rfl
  rw [h_fib_eq]
  exact (hz_cd 2).contDiffOn.prodMk (hlam.prodMk ((hξ1_c 1).prodMk ((hξ1_c 2).prodMk
    (hcp.prodMk hc3))))

private lemma contDiffOn_chart3 {U_W : Set (Fin 3 → ℂ)}
    (hU_sub : U_W ⊆ { W : Fin 3 → ℂ | W 0 ∉ nonnegRealRay }) :
    ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 => chart3 p.1 p.2) (U_W ×ˢ fiberBall3) := by
  let S := U_W ×ˢ fiberBall3
  have hW_cd : ∀ k : Fin 3, ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 => p.1 k) S :=
    fun k => ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) k).comp
      (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) Fiber3)).contDiff.contDiffOn
  have hz2_cd : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 => p.2.1) S :=
    ((ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (ℂ × ℂ × ℂ × ℂ × ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) Fiber3)).contDiff.contDiffOn
  have hlam_cd : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 => p.2.2.1) S :=
    ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ × ℂ)).comp
      ((ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) _).comp
        (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) Fiber3))).contDiff.contDiffOn
  have hy1_cd : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 => p.2.2.2.1) S :=
    ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ × ℂ)).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp
        ((ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) _).comp
          (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) Fiber3)))).contDiff.contDiffOn
  have hy2_cd : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 => p.2.2.2.2.1) S :=
    ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp
        ((ContinuousLinearMap.snd ℂ ℂ _).comp
          ((ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) _).comp
            (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) Fiber3))))).contDiff.contDiffOn
  have hcp_cd : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 => p.2.2.2.2.2.1) S :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp
        ((ContinuousLinearMap.snd ℂ ℂ _).comp
          ((ContinuousLinearMap.snd ℂ ℂ _).comp
            ((ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) _).comp
              (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) Fiber3)))))).contDiff.contDiffOn
  have hc3_cd : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 => p.2.2.2.2.2.2) S :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      ((ContinuousLinearMap.snd ℂ ℂ _).comp
        ((ContinuousLinearMap.snd ℂ ℂ _).comp
          ((ContinuousLinearMap.snd ℂ ℂ _).comp
            ((ContinuousLinearMap.snd ℂ (Fin 4 → ℂ) _).comp
              (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) Fiber3)))))).contDiff.contDiffOn
  have hcut : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 => cutSqrt (p.1 0)) S :=
    contDiffOn_cutSqrt_one.comp (f := fun p : (Fin 3 → ℂ) × Fiber3 => p.1 0)
      (hW_cd 0) fun p hp => hU_sub hp.1
  have hr1 : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 => p.2.2.1 * cutSqrt (p.1 0)) S :=
    hlam_cd.mul hcut
  have hr1_ne : ∀ p ∈ S, p.2.2.1 * cutSqrt (p.1 0) ≠ 0 := fun p hp =>
    mul_ne_zero (ne_zero_of_mem_ball_one_half hp.2.2.1) (cutSqrt_ne_zero (hU_sub hp.1))
  have hW0_ne : ∀ p ∈ S, p.1 0 ≠ 0 := fun p hp => ne_zero_of_notMem_nonnegRealRay (hU_sub hp.1)
  have hcp_ne : ∀ p ∈ S, p.2.2.2.2.2.1 ≠ 0 :=
    fun p hp => ne_zero_of_mem_ball_one_half hp.2.2.2.2.2.1
  have hS1 : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 =>
      (p.1 0 + p.2.2.2.1 ^ 2 + p.2.2.2.2.1 ^ 2) / (p.2.2.1 * cutSqrt (p.1 0))) S :=
    (((hW_cd 0).add (hy1_cd.pow 2)).add (hy2_cd.pow 2)).div hr1 hr1_ne
  have hT3 : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 =>
      (p.2.2.2.1 ^ 2 + p.2.2.2.2.1 ^ 2 - p.1 0) / (p.2.2.1 * cutSqrt (p.1 0))) S :=
    (((hy1_cd.pow 2).add (hy2_cd.pow 2)).sub (hW_cd 0)).div hr1 hr1_ne
  have hqp : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 =>
      (p.2.2.2.1 - Complex.I * p.2.2.2.2.1) / (2 * (p.2.2.1 * cutSqrt (p.1 0)))) S :=
    (hy1_cd.sub (contDiffOn_const.mul hy2_cd)).div (contDiffOn_const.mul hr1)
      fun p hp => mul_ne_zero (by norm_num) (hr1_ne p hp)
  have hqm : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 =>
      (p.2.2.2.1 + Complex.I * p.2.2.2.2.1) / (2 * (p.2.2.1 * cutSqrt (p.1 0)))) S :=
    (hy1_cd.add (contDiffOn_const.mul hy2_cd)).div (contDiffOn_const.mul hr1)
      fun p hp => mul_ne_zero (by norm_num) (hr1_ne p hp)
  have hμ : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 =>
      (p.1 2 - p.1 0 - p.1 1) / (2 * p.1 0)) S :=
    (((hW_cd 2).sub (hW_cd 0)).sub (hW_cd 1)).div (contDiffOn_const.mul (hW_cd 0))
      fun p hp => mul_ne_zero (by norm_num) (hW0_ne p hp)
  have hcm : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 =>
      (-p.2.2.2.2.2.2 ^ 2 * p.1 0 - (p.1 1 -
        ((p.1 2 - p.1 0 - p.1 1) / (2 * p.1 0)) ^ 2 * p.1 0)) / p.2.2.2.2.2.1) S :=
    ((((hc3_cd.pow 2).neg.mul (hW_cd 0)).sub
      ((hW_cd 1).sub ((hμ.pow 2).mul (hW_cd 0)))).div hcp_cd hcp_ne)
  have hξ1 : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 =>
      vec4 ((p.2.2.1 * cutSqrt (p.1 0) + (p.1 0 + p.2.2.2.1 ^ 2 + p.2.2.2.2.1 ^ 2) /
        (p.2.2.1 * cutSqrt (p.1 0))) / 2) p.2.2.2.1 p.2.2.2.2.1
        (((p.1 0 + p.2.2.2.1 ^ 2 + p.2.2.2.2.1 ^ 2) / (p.2.2.1 * cutSqrt (p.1 0)) -
          p.2.2.1 * cutSqrt (p.1 0)) / 2)) S := by
    refine contDiffOn_pi.mpr fun μ => ?_
    rcases s61_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (hr1.add hS1).div_const 2
    · exact hy1_cd
    · exact hy2_cd
    · exact (hS1.sub hr1).div_const 2
  have hvp : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 =>
      vec4 ((p.2.2.2.1 - Complex.I * p.2.2.2.2.1) / (2 * (p.2.2.1 * cutSqrt (p.1 0))))
        (1 / 2) (-(Complex.I / 2))
        ((p.2.2.2.1 - Complex.I * p.2.2.2.2.1) / (2 * (p.2.2.1 * cutSqrt (p.1 0))))) S := by
    refine contDiffOn_pi.mpr fun μ => ?_
    rcases s61_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      first | exact hqp | exact contDiffOn_const
  have hvm : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 =>
      vec4 ((p.2.2.2.1 + Complex.I * p.2.2.2.2.1) / (2 * (p.2.2.1 * cutSqrt (p.1 0))))
        (1 / 2) (Complex.I / 2)
        ((p.2.2.2.1 + Complex.I * p.2.2.2.2.1) / (2 * (p.2.2.1 * cutSqrt (p.1 0))))) S := by
    refine contDiffOn_pi.mpr fun μ => ?_
    rcases s61_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      first | exact hqm | exact contDiffOn_const
  have hw3 : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × Fiber3 =>
      vec4 ((p.2.2.1 * cutSqrt (p.1 0) + (p.2.2.2.1 ^ 2 + p.2.2.2.2.1 ^ 2 - p.1 0) /
        (p.2.2.1 * cutSqrt (p.1 0))) / 2) p.2.2.2.1 p.2.2.2.2.1
        (((p.2.2.2.1 ^ 2 + p.2.2.2.2.1 ^ 2 - p.1 0) / (p.2.2.1 * cutSqrt (p.1 0)) -
          p.2.2.1 * cutSqrt (p.1 0)) / 2)) S := by
    refine contDiffOn_pi.mpr fun μ => ?_
    rcases s61_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (hr1.add hT3).div_const 2
    · exact hy1_cd
    · exact hy2_cd
    · exact (hT3.sub hr1).div_const 2
  have hξ2 := (hμ.smul hξ1).add (((hcp_cd.smul hvp).add (hcm.smul hvm)).add (hc3_cd.smul hw3))
  refine contDiffOn_pi.mpr fun i => ?_
  rcases s61_fin3_cases i with rfl | rfl | rfl
  · exact (hz2_cd.add hξ1).add hξ2
  · exact hz2_cd.add hξ2
  · exact hz2_cd

theorem not_isDomainOfHolomorphy_preimage_invariantMap3_of_hartogs
    {D_inv W_inv B₀_inv U_W : Set (Fin 3 → ℂ)} {U_u : Set ℂ} {W_star : Fin 3 → ℂ}
    (hD_open : IsOpen D_inv) (hD_conn : IsConnected D_inv) (hD_cut : D_inv ⊆ invariantCutDomain3)
    (hW_open : IsOpen W_inv) (hW_conn : IsConnected W_inv)
    (h_inter_pre : IsPreconnected (W_inv ∩ D_inv))
    (hB₀_open : IsOpen B₀_inv) (hB₀_ne : B₀_inv.Nonempty) (hB₀_sub : B₀_inv ⊆ W_inv ∩ D_inv)
    (hUz_open : IsOpen U_W) (hUu_open : IsOpen U_u)
    (hW_sub : W_inv ⊆ U_W) (hU_cut : U_W ⊆ invariantCutDomain3)
    (hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u)
    {γ : (Fin 3 → ℂ) → ℂ → (Fin 3 → ℂ)}
    (hγ : ContDiffOn ℂ 1 (Function.uncurry γ) (U_W ×ˢ U_u))
    (hγ_cut : ∀ W ∈ U_W, ∀ u ∈ U_u, γ W u ∈ invariantCutDomain3)
    (hγ0 : ∀ W ∈ U_W, γ W 0 = W)
    (h_sphere : ∀ W ∈ W_inv, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ W u ∈ D_inv)
    (h_closed : ∀ W ∈ B₀_inv, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ W u ∈ D_inv)
    (hW_star : W_star ∈ W_inv \ D_inv) :
    ¬ IsDomainOfHolomorphy (invariantMap3 ⁻¹' D_inv) := by
  let D_cfg : Set (Fin 3 → Fin 4 → ℂ) := invariantMap3 ⁻¹' D_inv
  have hD_cfg_open : IsOpen D_cfg := hD_open.preimage continuous_invariantMap3
  have hD_cfg_conn : IsConnected D_cfg := isConnected_preimage_invariantMap3 hD_cut hD_conn
  have hU_zero : U_W ⊆ { W : Fin 3 → ℂ | W 0 ∉ nonnegRealRay } := fun _ hW => hU_cut hW 0
  have hU_cut_zero : invariantCutDomain3 ⊆ { W : Fin 3 → ℂ | W 0 ∉ nonnegRealRay } :=
    fun _ hW => hW 0
  let U_cfg : Set (Fin 3 → Fin 4 → ℂ) := regularLiftOpen3 U_W
  have hU_cfg_open : IsOpen U_cfg := isOpen_regularLiftOpen3 hUz_open hU_zero
  let chartDom : Set ((Fin 3 → ℂ) × Fiber3) := invariantCutDomain3 ×ˢ fiberBall3
  have h_chart_cont : ContinuousOn (fun p : (Fin 3 → ℂ) × Fiber3 => chart3 p.1 p.2) chartDom :=
    (contDiffOn_chart3 hU_cut_zero).continuousOn
  have h_inv_cont : ContinuousOn chartInv3 U_cfg :=
    continuous_invariantMap3.continuousOn.prodMk
      (contDiffOn_chartInv3_fiber hU_zero).continuousOn
  let W_cfg : Set (Fin 3 → Fin 4 → ℂ) :=
    U_cfg ∩ { z | invariantMap3 z ∈ W_inv ∧ (chartInv3 z).2 ∈ fiberBall3 }
  let B₀_cfg : Set (Fin 3 → Fin 4 → ℂ) :=
    U_cfg ∩ { z | invariantMap3 z ∈ B₀_inv ∧ (chartInv3 z).2 ∈ fiberBall3 }
  have h_mem_Wcfg_iff : ∀ z : Fin 3 → Fin 4 → ℂ,
      z ∈ W_cfg ↔ ∃ p ∈ W_inv ×ˢ fiberBall3, chart3 p.1 p.2 = z := by
    intro z
    constructor
    · rintro ⟨hzU, hzW, hzf⟩
      refine ⟨chartInv3 z, ⟨hzW, hzf⟩, chart3_chartInv3 (hU_zero hzU.1) hzU.2.1 hzU.2.2⟩
    · rintro ⟨⟨W, f⟩, ⟨hW, hf⟩, rfl⟩
      have hW0 := hU_zero (hW_sub hW)
      have hlam : f.2.1 ≠ 0 := ne_zero_of_mem_ball_one_half hf.2.1
      have hcp : f.2.2.2.2.1 ≠ 0 := ne_zero_of_mem_ball_one_half hf.2.2.2.2.1
      have hci := chartInv3_chart3 hW0 hlam hcp
      have him := invariantMap3_chart3 hW0 hlam hcp
      have hξ1_r1 : (chart3 W f 0 - chart3 W f 1) 0 - (chart3 W f 0 - chart3 W f 1) 3 ≠ 0 := by
        simp only [chart3, vec3_0, vec3_1, vec4_0, vec4_3, Pi.add_apply, Pi.sub_apply]
        have : f.2.1 * cutSqrt (W 0) ≠ 0 := mul_ne_zero hlam (cutSqrt_ne_zero hW0)
        convert this using 1
        ring
      refine ⟨⟨by rw [him]; exact hW_sub hW, hξ1_r1, ?_⟩, ?_, ?_⟩
      · rw [hci]; exact hcp
      · rw [him]; exact hW
      · rw [hci]; exact hf
  have hW_cfg_img : W_cfg = (fun p : (Fin 3 → ℂ) × Fiber3 => chart3 p.1 p.2) ''
      (W_inv ×ˢ fiberBall3) := by
    ext z
    rw [h_mem_Wcfg_iff]
    exact ⟨fun ⟨p, hp, hpe⟩ => ⟨p, hp, hpe⟩, fun ⟨p, hp, hpe⟩ => ⟨p, hp, hpe⟩⟩
  have hW_cfg_inter_img : W_cfg ∩ D_cfg =
      (fun p : (Fin 3 → ℂ) × Fiber3 => chart3 p.1 p.2) '' ((W_inv ∩ D_inv) ×ˢ fiberBall3) := by
    ext z
    simp only [Set.mem_inter_iff, h_mem_Wcfg_iff, Set.mem_image, Set.mem_prod, D_cfg,
      Set.mem_preimage]
    constructor
    · rintro ⟨⟨⟨W, f⟩, ⟨hW, hf⟩, rfl⟩, hD⟩
      rw [invariantMap3_chart3 (hU_zero (hW_sub hW)) (ne_zero_of_mem_ball_one_half hf.2.1)
        (ne_zero_of_mem_ball_one_half hf.2.2.2.2.1)] at hD
      exact ⟨(W, f), ⟨⟨hW, hD⟩, hf⟩, rfl⟩
    · rintro ⟨⟨W, f⟩, ⟨⟨hW, hD⟩, hf⟩, rfl⟩
      refine ⟨⟨(W, f), ⟨hW, hf⟩, rfl⟩, ?_⟩
      rwa [invariantMap3_chart3 (hU_zero (hW_sub hW)) (ne_zero_of_mem_ball_one_half hf.2.1)
        (ne_zero_of_mem_ball_one_half hf.2.2.2.2.1)]
  have hW_cfg_open : IsOpen W_cfg := by
    have h_pre : W_cfg = U_cfg ∩ chartInv3 ⁻¹' (W_inv ×ˢ fiberBall3) := by
      ext z; simp [W_cfg, chartInv3]
    rw [h_pre]
    exact isOpen_inter_preimage_continuousOn hU_cfg_open h_inv_cont (hW_open.prod isOpen_fiberBall3)
  have hB₀_cfg_open : IsOpen B₀_cfg := by
    have h_pre : B₀_cfg = U_cfg ∩ chartInv3 ⁻¹' (B₀_inv ×ˢ fiberBall3) := by
      ext z; simp [B₀_cfg, chartInv3]
    rw [h_pre]
    exact isOpen_inter_preimage_continuousOn hU_cfg_open h_inv_cont
      (hB₀_open.prod isOpen_fiberBall3)
  have hW_cfg_conn : IsConnected W_cfg := by
    rw [hW_cfg_img]
    exact (hW_conn.prod isConnected_fiberBall3).image _
      (h_chart_cont.mono (Set.prod_mono (hW_sub.trans hU_cut) Set.Subset.rfl))
  have h_inter_cfg_pre : IsPreconnected (W_cfg ∩ D_cfg) := by
    rw [hW_cfg_inter_img]
    exact (h_inter_pre.prod isConnected_fiberBall3.isPreconnected).image _
      (h_chart_cont.mono (Set.prod_mono ((Set.inter_subset_left.trans hW_sub).trans hU_cut)
        Set.Subset.rfl))
  have hB₀_cfg_ne : B₀_cfg.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hB₀_ne
    have hb0_cut := hU_zero (hW_sub (hB₀_sub hb₀).1)
    have hmem : chart3 b₀ fiberCenter3 ∈ B₀_cfg := by
      have hlam : fiberCenter3.2.1 ≠ 0 := by simp [fiberCenter3]
      have hcp : fiberCenter3.2.2.2.2.1 ≠ 0 := by simp [fiberCenter3]
      have hci := chartInv3_chart3 hb0_cut hlam hcp
      have him := invariantMap3_chart3 hb0_cut hlam hcp
      have hξ1_r1 : (chart3 b₀ fiberCenter3 0 - chart3 b₀ fiberCenter3 1) 0 -
          (chart3 b₀ fiberCenter3 0 - chart3 b₀ fiberCenter3 1) 3 ≠ 0 := by
        simp only [chart3, fiberCenter3, vec3_0, vec3_1, vec4_0, vec4_3, Pi.add_apply, Pi.sub_apply]
        have : cutSqrt (b₀ 0) ≠ 0 := cutSqrt_ne_zero hb0_cut
        convert this using 1
        ring
      refine ⟨⟨by rw [him]; exact hW_sub (hB₀_sub hb₀).1, hξ1_r1, ?_⟩, ?_, ?_⟩
      · rw [hci]; exact hcp
      · rw [him]; exact hb₀
      · rw [hci]; exact fiberCenter3_mem_fiberBall3
    exact ⟨chart3 b₀ fiberCenter3, hmem⟩
  have hB₀_cfg_sub : B₀_cfg ⊆ W_cfg ∩ D_cfg := by
    intro z hz
    exact ⟨⟨hz.1, (hB₀_sub hz.2.1).1, hz.2.2⟩, (hB₀_sub hz.2.1).2⟩
  let Γ : (Fin 3 → Fin 4 → ℂ) → ℂ → (Fin 3 → Fin 4 → ℂ) :=
    fun z u => chart3 (γ (invariantMap3 z) u) (chartInv3 z).2
  let U_cfg_ball : Set (Fin 3 → Fin 4 → ℂ) :=
    U_cfg ∩ { z | (chartInv3 z).2 ∈ fiberBall3 }
  have hU_cfg_ball_open : IsOpen U_cfg_ball :=
    isOpen_inter_preimage_continuousOn hU_cfg_open
      (contDiffOn_chartInv3_fiber hU_zero).continuousOn isOpen_fiberBall3
  have hW_sub_U : W_cfg ⊆ U_cfg_ball := fun _ hz => ⟨hz.1, hz.2.2⟩
  have hΓ_cd : ContDiffOn ℂ 1 (Function.uncurry Γ) (U_cfg_ball ×ˢ U_u) := by
    have h_in1 : ContDiffOn ℂ 1 (fun p : (Fin 3 → Fin 4 → ℂ) × ℂ =>
        (invariantMap3 p.1, p.2)) (U_cfg_ball ×ˢ U_u) :=
      ((contDiff_invariantMap3.comp contDiff_fst).contDiffOn).prodMk
        contDiff_snd.contDiffOn
    have h_γ_comp : ContDiffOn ℂ 1 (fun p : (Fin 3 → Fin 4 → ℂ) × ℂ =>
        γ (invariantMap3 p.1) p.2) (U_cfg_ball ×ˢ U_u) :=
      hγ.comp h_in1 fun p hp => ⟨hp.1.1.1, hp.2⟩
    have h_fib : ContDiffOn ℂ 1 (fun p : (Fin 3 → Fin 4 → ℂ) × ℂ =>
        (chartInv3 p.1).2) (U_cfg_ball ×ˢ U_u) :=
      (contDiffOn_chartInv3_fiber hU_zero).comp contDiff_fst.contDiffOn fun p hp => hp.1.1
    have hΓ_eq : Function.uncurry Γ =
        (fun p : (Fin 3 → ℂ) × Fiber3 => chart3 p.1 p.2) ∘
          (fun p : (Fin 3 → Fin 4 → ℂ) × ℂ =>
            (γ (invariantMap3 p.1) p.2, (chartInv3 p.1).2)) := rfl
    rw [hΓ_eq]
    exact (contDiffOn_chart3 hU_cut_zero).comp (h_γ_comp.prodMk h_fib) fun p hp =>
      ⟨hγ_cut (invariantMap3 p.1) hp.1.1.1 p.2 hp.2, hp.1.2⟩
  have hΓ0 : ∀ z ∈ B₀_cfg, Γ z 0 = z := by
    intro z hz
    dsimp [Γ]
    rw [hγ0 (invariantMap3 z) hz.1.1]
    exact chart3_chartInv3 (hU_zero hz.1.1) hz.1.2.1 hz.1.2.2
  have hΓ_sphere : ∀ z ∈ W_cfg, ∀ u ∈ Metric.sphere (0 : ℂ) 1, Γ z u ∈ D_cfg := by
    intro z hz u hu
    change invariantMap3 (chart3 (γ (invariantMap3 z) u) (chartInv3 z).2) ∈ D_inv
    have h_cut := hγ_cut (invariantMap3 z) hz.1.1 u (hcb_sub (Metric.sphere_subset_closedBall hu))
    rw [invariantMap3_chart3 (h_cut 0) (ne_zero_of_mem_ball_one_half hz.2.2.2.1)
      (ne_zero_of_mem_ball_one_half hz.2.2.2.2.2.2.1)]
    exact h_sphere (invariantMap3 z) hz.2.1 u hu
  have hΓ_closed : ∀ z ∈ B₀_cfg, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, Γ z u ∈ D_cfg := by
    intro z hz u hu
    change invariantMap3 (chart3 (γ (invariantMap3 z) u) (chartInv3 z).2) ∈ D_inv
    have h_cut := hγ_cut (invariantMap3 z) hz.1.1 u (hcb_sub hu)
    rw [invariantMap3_chart3 (h_cut 0) (ne_zero_of_mem_ball_one_half hz.2.2.2.1)
      (ne_zero_of_mem_ball_one_half hz.2.2.2.2.2.2.1)]
    exact h_closed (invariantMap3 z) hz.2.1 u hu
  have h_ext := isHolomorphicExtensionDomain_union_of_hartogsDiscOn hD_cfg_open hD_cfg_conn
    hW_cfg_open hW_cfg_conn h_inter_cfg_pre hB₀_cfg_open hB₀_cfg_ne hB₀_cfg_sub
    hU_cfg_ball_open hUu_open hW_sub_U hcb_sub hΓ_cd hΓ0 hΓ_sphere hΓ_closed
  intro h_hol
  have h_eq := h_hol.2.2 (D_cfg ∪ W_cfg) h_ext
  have hz_star_W : sectionMap3 W_star ∈ W_cfg := by
    rw [← chart3_section W_star (hU_zero (hW_sub hW_star.1))]
    rw [h_mem_Wcfg_iff]
    exact ⟨(W_star, fiberCenter3), ⟨hW_star.1, fiberCenter3_mem_fiberBall3⟩, rfl⟩
  have hz_star_nD : sectionMap3 W_star ∉ D_cfg := by
    intro hD
    change invariantMap3 (sectionMap3 W_star) ∈ D_inv at hD
    rw [invariantMap3_sectionMap3 (hU_cut (hW_sub hW_star.1))] at hD
    exact hW_star.2 hD
  have hz_mem : sectionMap3 W_star ∈ D_cfg := by
    have hz_u : sectionMap3 W_star ∈ D_cfg ∪ W_cfg := Or.inr hz_star_W
    change sectionMap3 W_star ∈ invariantMap3 ⁻¹' D_inv
    rw [← h_eq]
    exact hz_u
  exact hz_star_nD hz_mem

private lemma im_neg_of_cutArg_pos {w : ℂ} (hw : w ∉ nonnegRealRay) (hpos : 0 < cutArg w) :
    w.im < 0 := by
  have hlt := (cutArg_mem_Ioo hw).2
  have hsin : 0 < Real.sin (Complex.arg (-w)) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  have hnorm : 0 < ‖-w‖ := norm_pos_iff.mpr (neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay hw))
  have him : (-w).im = ‖-w‖ * Real.sin (Complex.arg (-w)) := by
    have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I (-w))
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    exact h.symm
  have hneg_im : 0 < (-w).im := by rw [him]; exact mul_pos hnorm hsin
  simpa using hneg_im

private lemma cutArg_pos_of_im_neg {w : ℂ} (him : w.im < 0) :
    cutArg w ∈ Set.Ioo 0 Real.pi := by
  have hw : w ∉ nonnegRealRay := fun ⟨h0, _⟩ => by linarith
  have hlt := (cutArg_mem_Ioo hw).2
  have hneg_im : 0 < (-w).im := by simp only [Complex.neg_im]; linarith
  have hnorm : 0 < ‖-w‖ := norm_pos_iff.mpr (neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay hw))
  have him_eq : (-w).im = ‖-w‖ * Real.sin (Complex.arg (-w)) := by
    have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I (-w))
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    exact h.symm
  have hsin : 0 < Real.sin (Complex.arg (-w)) := by
    have : 0 < ‖-w‖ * Real.sin (Complex.arg (-w)) := by linarith
    exact pos_of_mul_pos_right this hnorm.le
  have harg_nn : 0 ≤ Complex.arg (-w) := by
    by_contra hneg
    push Not at hneg
    have hmem : -Complex.arg (-w) ∈ Set.Ioo 0 Real.pi :=
      ⟨neg_pos.mpr hneg, by linarith [Complex.neg_pi_lt_arg (-w)]⟩
    have hsin_neg : 0 < Real.sin (-Complex.arg (-w)) := Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
    rw [Real.sin_neg] at hsin_neg
    linarith
  have harg_ne0 : Complex.arg (-w) ≠ 0 := by
    intro h0
    rw [h0, Real.sin_zero] at hsin
    linarith
  exact ⟨lt_of_le_of_ne harg_nn harg_ne0.symm, hlt⟩

private lemma cutArg_lt_cutArg_add_real {w : ℂ} (hw : w ∉ nonnegRealRay)
    (hpos : 0 < cutArg w) {r : ℝ} (hr : 0 < r) :
    cutArg w < cutArg (w + (r : ℂ)) := by
  have him : w.im < 0 := im_neg_of_cutArg_pos hw hpos
  have him_r : (w + (r : ℂ)).im < 0 := by simpa using him
  have hwr_not : w + (r : ℂ) ∉ nonnegRealRay := fun ⟨h0, _⟩ => by linarith
  have hθ1 : cutArg w ∈ Set.Ioo 0 Real.pi := ⟨hpos, (cutArg_mem_Ioo hw).2⟩
  have hθ2 : cutArg (w + (r : ℂ)) ∈ Set.Ioo 0 Real.pi := cutArg_pos_of_im_neg him_r
  let a : ℂ := -w
  let b : ℂ := -(w + (r : ℂ))
  have ha_ne : a ≠ 0 := neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay hw)
  have hb_ne : b ≠ 0 := neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay hwr_not)
  have ha_pol : a = (‖a‖ : ℂ) * Complex.exp ((cutArg w : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I a).symm
  have hb_pol : b = (‖b‖ : ℂ) * Complex.exp ((cutArg (w + (r : ℂ)) : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I b).symm
  have hprod_pol : starRingEnd ℂ a * b = ((‖a‖ * ‖b‖ : ℝ) : ℂ) *
      Complex.exp (((cutArg (w + (r : ℂ)) - cutArg w : ℝ) : ℂ) * Complex.I) := by
    have hconj : starRingEnd ℂ a =
        (‖a‖ : ℂ) * Complex.exp ((-((cutArg w : ℝ) : ℂ)) * Complex.I) := by
      conv_lhs => rw [ha_pol]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, neg_mul]
    conv_lhs => rw [hconj, hb_pol]
    calc (‖a‖ : ℂ) * Complex.exp (-(cutArg w : ℂ) * Complex.I) *
          ((‖b‖ : ℂ) * Complex.exp ((cutArg (w + (r : ℂ)) : ℂ) * Complex.I))
        = ((‖a‖ * ‖b‖ : ℝ) : ℂ) *
            (Complex.exp (-(cutArg w : ℂ) * Complex.I) *
              Complex.exp ((cutArg (w + (r : ℂ)) : ℂ) * Complex.I)) := by push_cast; ring
      _ = ((‖a‖ * ‖b‖ : ℝ) : ℂ) *
            Complex.exp (((cutArg (w + (r : ℂ)) - cutArg w : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have him_prod1 : (starRingEnd ℂ a * b).im =
      ‖a‖ * ‖b‖ * Real.sin (cutArg (w + (r : ℂ)) - cutArg w) := by
    rw [hprod_pol]
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
  have him_prod2 : (starRingEnd ℂ a * b).im = r * (-w.im) := by
    simp only [a, b, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero]
    ring
  have hsin_pos : 0 < Real.sin (cutArg (w + (r : ℂ)) - cutArg w) := by
    have hpos_rhs : 0 < ‖a‖ * ‖b‖ * Real.sin (cutArg (w + (r : ℂ)) - cutArg w) := by
      rw [← him_prod1, him_prod2]
      exact mul_pos hr (by linarith)
    exact pos_of_mul_pos_right hpos_rhs
      (mul_pos (norm_pos_iff.mpr ha_ne) (norm_pos_iff.mpr hb_ne)).le
  by_contra hle
  push Not at hle
  have hneg_diff : cutArg w - cutArg (w + (r : ℂ)) ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith, by linarith [hθ1.2, hθ2.1]⟩
  have hsin_nn : 0 ≤ Real.sin (cutArg w - cutArg (w + (r : ℂ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hneg_diff.1 hneg_diff.2
  have hneg_eq : cutArg (w + (r : ℂ)) - cutArg w = -(cutArg w - cutArg (w + (r : ℂ))) := by ring
  rw [hneg_eq, Real.sin_neg] at hsin_pos
  linarith

private lemma kwSurface12_cutArg_pos_case {W : Fin 3 → ℂ} (hW : W ∈ kwSurface12)
    (h0 : 0 < cutArg (W 0) ∨ 0 < cutArg (W 1)) :
    ∀ k : Fin 3, cutArg (W k) ∈ Set.Ioo 0 Real.pi := by
  rcases hW with ⟨hcut, hang, r, hr, hpoly⟩
  have h0_mem := cutArg_mem_Ioo (hcut 0)
  have h1_mem := cutArg_mem_Ioo (hcut 1)
  have h01_pos : 0 < cutArg (W 0) ∧ 0 < cutArg (W 1) := by
    have hsum_pos : Real.pi ≤ cutArg (W 0) + cutArg (W 1) := by
      rcases le_abs.mp hang with hp | hn
      · exact hp
      · exfalso
        have : cutArg (W 0) + cutArg (W 1) ≤ -Real.pi := by linarith
        rcases h0 with h | h <;> linarith [h0_mem.1, h1_mem.1, Real.pi_pos]
    exact ⟨by linarith [h1_mem.2], by linarith [h0_mem.2]⟩
  have h0_im : (W 0).im < 0 := im_neg_of_cutArg_pos (hcut 0) h01_pos.1
  have h1_im : (W 1).im < 0 := im_neg_of_cutArg_pos (hcut 1) h01_pos.2
  have h0r_not : W 0 + (r : ℂ) ∉ nonnegRealRay := fun ⟨h, _⟩ => by simp at h; linarith
  have h1r_not : W 1 + (r : ℂ) ∉ nonnegRealRay := fun ⟨h, _⟩ => by simp at h; linarith
  have hφ0_gt : cutArg (W 0) < cutArg (W 0 + (r : ℂ)) :=
    cutArg_lt_cutArg_add_real (hcut 0) h01_pos.1 hr
  have hφ1_gt : cutArg (W 1) < cutArg (W 1 + (r : ℂ)) :=
    cutArg_lt_cutArg_add_real (hcut 1) h01_pos.2 hr
  have hφ0_lt : cutArg (W 0 + (r : ℂ)) < Real.pi := (cutArg_mem_Ioo h0r_not).2
  have hφ1_lt : cutArg (W 1 + (r : ℂ)) < Real.pi := (cutArg_mem_Ioo h1r_not).2
  have hsum_pos : Real.pi ≤ cutArg (W 0) + cutArg (W 1) := by
    rcases le_abs.mp hang with hp | hn
    · exact hp
    · exfalso; linarith [h01_pos.1, h01_pos.2, Real.pi_pos]
  let φ₀ : ℝ := cutArg (W 0 + (r : ℂ))
  let φ₁ : ℝ := cutArg (W 1 + (r : ℂ))
  have hφ_sum : φ₀ + φ₁ - Real.pi ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith, by linarith⟩
  have hW2_eq : W 2 = (W 0 + (r : ℂ)) * (W 1 + (r : ℂ)) / (r : ℂ) := by
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    dsimp [kallenWightmanPoly] at hpoly
    field_simp [hr_c]
    linear_combination -hpoly
  have hnegW2 : -W 2 = ((‖W 0 + (r : ℂ)‖ * ‖W 1 + (r : ℂ)‖ / r : ℝ) : ℂ) *
      Complex.exp (((φ₀ + φ₁ - Real.pi : ℝ) : ℂ) * Complex.I) := by
    have h0_pol : -(W 0 + (r : ℂ)) =
        (‖W 0 + (r : ℂ)‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) := by
      simpa only [φ₀, cutArg, norm_neg] using
        (Complex.norm_mul_exp_arg_mul_I (-(W 0 + (r : ℂ)))).symm
    have h1_pol : -(W 1 + (r : ℂ)) =
        (‖W 1 + (r : ℂ)‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) := by
      simpa only [φ₁, cutArg, norm_neg] using
        (Complex.norm_mul_exp_arg_mul_I (-(W 1 + (r : ℂ)))).symm
    have hexp_neg_pi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    calc -W 2 = -(((W 0 + (r : ℂ)) * (W 1 + (r : ℂ))) / (r : ℂ)) := by rw [hW2_eq]
      _ = -((-(W 0 + (r : ℂ))) * (-(W 1 + (r : ℂ))) / (r : ℂ)) := by ring
      _ = (((‖W 0 + (r : ℂ)‖ * ‖W 1 + (r : ℂ)‖ / r : ℝ) : ℂ)) *
            (Complex.exp ((φ₀ : ℂ) * Complex.I) * Complex.exp ((φ₁ : ℂ) * Complex.I) *
              Complex.exp (-(Real.pi : ℂ) * Complex.I)) := by
          rw [h0_pol, h1_pol, hexp_neg_pi]
          push_cast
          field_simp [hr_c]
      _ = ((‖W 0 + (r : ℂ)‖ * ‖W 1 + (r : ℂ)‖ / r : ℝ) : ℂ) *
            Complex.exp (((φ₀ + φ₁ - Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hpos_mag : 0 < ‖W 0 + (r : ℂ)‖ * ‖W 1 + (r : ℂ)‖ / r := by
    have h0n : W 0 + (r : ℂ) ≠ 0 := ne_zero_of_notMem_nonnegRealRay h0r_not
    have h1n : W 1 + (r : ℂ) ≠ 0 := ne_zero_of_notMem_nonnegRealRay h1r_not
    exact div_pos (mul_pos (norm_pos_iff.mpr h0n) (norm_pos_iff.mpr h1n)) hr
  have hca2 : cutArg (W 2) = φ₀ + φ₁ - Real.pi := by
    dsimp [cutArg]
    rw [hnegW2, Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hpos_mag
      ⟨by linarith [hφ_sum.1, Real.pi_pos], hφ_sum.2.le⟩
  intro k
  rcases s61_fin3_cases k with rfl | rfl | rfl
  · exact ⟨h01_pos.1, h0_mem.2⟩
  · exact ⟨h01_pos.2, h1_mem.2⟩
  · rw [hca2]; exact hφ_sum

private lemma kwSurface12_pairwise_cutArg_diff_lt_pi {W : Fin 3 → ℂ} (hW : W ∈ kwSurface12) :
    ∀ i j : Fin 3, |cutArg (W i) - cutArg (W j)| < Real.pi := by
  have h0_mem := cutArg_mem_Ioo (hW.1 0)
  have h1_mem := cutArg_mem_Ioo (hW.1 1)
  have hang := hW.2.1
  by_cases hpos : 0 < cutArg (W 0) ∨ 0 < cutArg (W 1)
  · have h_all := kwSurface12_cutArg_pos_case hW hpos
    intro i j
    rw [abs_lt]
    constructor <;> linarith [(h_all i).1, (h_all i).2, (h_all j).1, (h_all j).2]
  · push Not at hpos
    have hneg0 : cutArg (W 0) < 0 := by
      by_contra h0
      have h00 : cutArg (W 0) = 0 := le_antisymm hpos.1 (not_lt.mp h0)
      rw [h00, zero_add] at hang
      linarith [abs_lt.mpr h1_mem]
    have hneg1 : cutArg (W 1) < 0 := by
      by_contra h1
      have h10 : cutArg (W 1) = 0 := le_antisymm hpos.2 (not_lt.mp h1)
      rw [h10, add_zero] at hang
      linarith [abs_lt.mpr h0_mem]
    have hconj : conjInv3 W ∈ kwSurface12 := by
      refine ⟨fun k => notMem_nonnegRealRay_conj.mpr (hW.1 k), ?_, ?_⟩
      · dsimp [conjInv3]
        rw [cutArg_conj (hW.1 0), cutArg_conj (hW.1 1), ← neg_add, abs_neg]
        exact hang
      · rcases hW.2.2 with ⟨r, hr, hpoly⟩
        refine ⟨r, hr, ?_⟩
        dsimp [conjInv3, kallenWightmanPoly] at hpoly ⊢
        have hc : starRingEnd ℂ ((r : ℂ) ^ 2 + (r : ℂ) * (W 0 + W 1 - W 2) + W 0 * W 1) = 0 := by
          rw [hpoly, map_zero]
        simpa only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal] using hc
    have hpos_conj : 0 < cutArg (conjInv3 W 0) ∨ 0 < cutArg (conjInv3 W 1) := by
      left
      dsimp [conjInv3]
      rw [cutArg_conj (hW.1 0)]
      linarith
    have h_all := kwSurface12_cutArg_pos_case hconj hpos_conj
    intro i j
    have hi : cutArg (W i) = -cutArg (conjInv3 W i) := by
      dsimp [conjInv3]; rw [cutArg_conj (hW.1 i), neg_neg]
    have hj : cutArg (W j) = -cutArg (conjInv3 W j) := by
      dsimp [conjInv3]; rw [cutArg_conj (hW.1 j), neg_neg]
    rw [hi, hj, abs_lt]
    constructor <;> linarith [(h_all i).1, (h_all i).2, (h_all j).1, (h_all j).2]

theorem kwBoundaryUnion3_pairwise_cutArg_diff_lt_pi {W : Fin 3 → ℂ} (hW : W ∈ kwBoundaryUnion3) :
    ∀ i j : Fin 3, |cutArg (W i) - cutArg (W j)| < Real.pi := by
  rcases hW with (h12 | h23) | h31
  · exact kwSurface12_pairwise_cutArg_diff_lt_pi h12
  · let W' : Fin 3 → ℂ := vec3 (W 1) (W 2) (W 0)
    have hW' : W' ∈ kwSurface12 := ⟨fun k => by
        rcases s61_fin3_cases k with rfl | rfl | rfl <;> simp [W', h23.1 _],
      h23.2.1, h23.2.2⟩
    have hdiff := kwSurface12_pairwise_cutArg_diff_lt_pi hW'
    intro i j
    rcases s61_fin3_cases i with rfl | rfl | rfl <;>
      rcases s61_fin3_cases j with rfl | rfl | rfl
    · exact hdiff 2 2
    · exact hdiff 2 0
    · exact hdiff 2 1
    · exact hdiff 0 2
    · exact hdiff 0 0
    · exact hdiff 0 1
    · exact hdiff 1 2
    · exact hdiff 1 0
    · exact hdiff 1 1
  · let W' : Fin 3 → ℂ := vec3 (W 2) (W 0) (W 1)
    have hW' : W' ∈ kwSurface12 := ⟨fun k => by
        rcases s61_fin3_cases k with rfl | rfl | rfl <;> simp [W', h31.1 _],
      h31.2.1, h31.2.2⟩
    have hdiff := kwSurface12_pairwise_cutArg_diff_lt_pi hW'
    intro i j
    rcases s61_fin3_cases i with rfl | rfl | rfl <;>
      rcases s61_fin3_cases j with rfl | rfl | rfl
    · exact hdiff 1 1
    · exact hdiff 1 2
    · exact hdiff 1 0
    · exact hdiff 2 1
    · exact hdiff 2 2
    · exact hdiff 2 0
    · exact hdiff 0 1
    · exact hdiff 0 2
    · exact hdiff 0 0

theorem kwBoundaryUnion3_mem_bochnerInvDomain3_iff {W : Fin 3 → ℂ} (hW : W ∈ kwBoundaryUnion3) :
    W ∈ bochnerInvDomain3 ↔ |cutArg (W 0) + cutArg (W 1) + cutArg (W 2)| < 2 * Real.pi := by
  have hcut : W ∈ invariantCutDomain3 := by
    rcases hW with (h12 | h23) | h31
    · exact h12.1
    · exact h23.1
    · exact h31.1
  constructor
  · intro hB
    exact hB.2.2.2
  · intro hsum
    refine ⟨hcut, fun k => abs_lt.mpr (cutArg_mem_Ioo (hcut k)),
      kwBoundaryUnion3_pairwise_cutArg_diff_lt_pi hW, hsum⟩

theorem kwBoundaryUnion3_trimmed_subset_globalInvExtDomain3 :
    { W ∈ kwBoundaryUnion3 | |cutArg (W 0) + cutArg (W 1) + cutArg (W 2)| < 2 * Real.pi } ⊆
      globalInvExtDomain3 := fun _ hW =>
  Or.inr ((kwBoundaryUnion3_mem_bochnerInvDomain3_iff hW.1).mpr hW.2)

def kwEdgeWitness3 : Fin 3 → ℂ :=
  vec3 (-1 - Complex.I) (1 - Complex.I) (-(31 / 4 : ℂ) - 2 * Complex.I)

private lemma cutArg_neg_one_sub_I : cutArg (-1 - Complex.I) = Real.pi / 4 := by
  dsimp [cutArg]
  have heq : -(-1 - Complex.I) = (Real.sqrt 2 : ℂ) *
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp only [Complex.neg_im, Complex.sub_im, Complex.one_im, Complex.I_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_re,
        mul_zero, zero_mul, add_zero, zero_add, mul_one]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq, Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma cutArg_one_sub_I : cutArg (1 - Complex.I) = 3 * Real.pi / 4 := by
  dsimp [cutArg]
  have hcos : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have heq : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [heq, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have heq : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [heq, Real.sin_pi_sub, Real.sin_pi_div_four]
  have heq : -(1 - Complex.I) = (Real.sqrt 2 : ℂ) *
      Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, hcos, hsin]
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp only [Complex.neg_im, Complex.sub_im, Complex.one_im, Complex.I_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.I_re,
        mul_zero, zero_mul, add_zero, zero_add, mul_one]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq, Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma kwEdgeWitness3_mem_kwSurface12 : kwEdgeWitness3 ∈ kwSurface12 := by
  have hcut : kwEdgeWitness3 ∈ invariantCutDomain3 := by
    intro k ⟨him, hre⟩
    rcases s61_fin3_cases k with rfl | rfl | rfl <;> simp [kwEdgeWitness3] at him hre
  refine ⟨hcut, ?_, 1 / 4, by norm_num, ?_⟩
  · simp only [kwEdgeWitness3, vec3_0, vec3_1]
    rw [cutArg_neg_one_sub_I, cutArg_one_sub_I]
    have hsum : Real.pi / 4 + 3 * Real.pi / 4 = Real.pi := by ring
    rw [hsum, abs_of_nonneg Real.pi_pos.le]
  · simp only [kwEdgeWitness3, vec3_0, vec3_1, vec3_2, kallenWightmanPoly]
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring

lemma kwEdgeWitness3_notMem_kallenWightmanDomain3 :
    kwEdgeWitness3 ∉ kallenWightmanDomain3 := by
  intro hmem
  have hsafe := kallenWightmanDomain3_subset_kwSafeOpenSet3 hmem
  exact hsafe.2 (Or.inl (Or.inl kwEdgeWitness3_mem_kwSurface12))

def kwSmallPairSumOpen3 : Set (Fin 3 → ℂ) :=
  { W ∈ invariantCutDomain3 | ∀ a b : Fin 3, a ≠ b → |cutArg (W a) + cutArg (W b)| < Real.pi }

lemma kwSmallPairSumOpen3_subset_kallenWightmanDomain3 :
    kwSmallPairSumOpen3 ⊆ kallenWightmanDomain3 := by
  intro W hW
  let Z : Fin 3 → ℂ := invLogMap3 W
  let γ : ℝ → Fin 3 → ℂ := fun s => invExpMap3 ((s : ℂ) • Z)
  have hγ_cont : Continuous γ := by
    refine continuous_invExpMap3.comp ?_
    exact Continuous.smul Complex.continuous_ofReal continuous_const
  have hstrip : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) • Z ∈ TubeDomain logStripBase3 := by
    intro s hs k
    have hk_im : (((s : ℂ) • Z) k).im = s * cutArg (W k) := by
      simp [Z, invLogMap3, cutArg, Complex.log_im]
    change |(((s : ℂ) • Z) k).im| < Real.pi
    rw [hk_im, abs_mul, abs_of_nonneg hs.1]
    have hca : |cutArg (W k)| < Real.pi := abs_lt.mpr (cutArg_mem_Ioo (hW.1 k))
    nlinarith [hs.2, abs_nonneg (cutArg (W k))]
  have hγ_safe : γ '' Set.Icc (0 : ℝ) 1 ⊆ kwSafeOpenSet3 := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨invExpMap3_mem_invariantCutDomain3 (hstrip s hs), fun h_bd => ?_⟩
    have h_step : ∀ {a b : Fin 3}, a ≠ b →
        Real.pi ≤ |cutArg (γ s a) + cutArg (γ s b)| → False := by
      intro a b hab hang
      have hca_a : cutArg (γ s a) = s * cutArg (W a) := by
        rw [cutArg_invExpMap3 (hstrip s hs) a]
        simp [Z, invLogMap3, cutArg, Complex.log_im]
      have hca_b : cutArg (γ s b) = s * cutArg (W b) := by
        rw [cutArg_invExpMap3 (hstrip s hs) b]
        simp [Z, invLogMap3, cutArg, Complex.log_im]
      rw [hca_a, hca_b, ← mul_add, abs_mul, abs_of_nonneg hs.1] at hang
      have hlt := hW.2 a b hab
      nlinarith [hs.2, abs_nonneg (cutArg (W a) + cutArg (W b))]
    rcases h_bd with ((⟨_, hang, _⟩ | ⟨_, hang, _⟩) | ⟨_, hang, _⟩)
    · exact h_step (by decide) hang
    · exact h_step (by decide) hang
    · exact h_step (by decide) hang
  have hγ0_jost : γ 0 ∈ jostNegOctant3 := by
    intro k
    have heq : γ 0 k = (-1 : ℂ) := by
      simp [γ, invExpMap3]
    rw [heq]
    simp
  have hγ0_KW : γ 0 ∈ kallenWightmanDomain3 :=
    jostNegOctant3_subset_kallenWightmanDomain3 hγ0_jost
  have h_sub := isPreconnected_subset_kallenWightmanDomain3
    ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ hγ_cont.continuousOn)
    hγ_safe ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hγ0_KW
  have hγ1 : γ 1 = W := by
    simpa [γ, Z] using invExpMap3_invLogMap3 hW.1
  rw [← hγ1]
  exact h_sub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

lemma abs_cutArg_add_lt_pi_of_im_neg {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0) :
    |cutArg a + cutArg b| < Real.pi ↔ 0 < (a * b).im := by
  have hca : cutArg a ∈ Set.Ioo 0 Real.pi := cutArg_pos_of_im_neg ha
  have hcb : cutArg b ∈ Set.Ioo 0 Real.pi := cutArg_pos_of_im_neg hb
  have hsum_rng : cutArg a + cutArg b ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨by linarith [hca.1, hcb.1], by linarith [hca.2, hcb.2]⟩
  have ha_ne : -a ≠ 0 := by intro h; simp [Complex.ext_iff] at h; linarith
  have hb_ne : -b ≠ 0 := by intro h; simp [Complex.ext_iff] at h; linarith
  have hpol : a * b = ((‖-a‖ * ‖-b‖ : ℝ) : ℂ) *
      Complex.exp (((cutArg a + cutArg b : ℝ) : ℂ) * Complex.I) := by
    have ha_pol : -a = (‖-a‖ : ℂ) * Complex.exp ((cutArg a : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (-a)).symm
    have hb_pol : -b = (‖-b‖ : ℂ) * Complex.exp ((cutArg b : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (-b)).symm
    calc a * b = (-a) * (-b) := by ring
      _ = ((‖-a‖ * ‖-b‖ : ℝ) : ℂ) *
            (Complex.exp ((cutArg a : ℂ) * Complex.I) *
              Complex.exp ((cutArg b : ℂ) * Complex.I)) := by
          conv_lhs => rw [ha_pol, hb_pol]
          push_cast; ring
      _ = ((‖-a‖ * ‖-b‖ : ℝ) : ℂ) *
            Complex.exp (((cutArg a + cutArg b : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have him : (a * b).im = ‖-a‖ * ‖-b‖ * Real.sin (cutArg a + cutArg b) := by
    rw [hpol]
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
  have hpos_norm : 0 < ‖-a‖ * ‖-b‖ :=
    mul_pos (norm_pos_iff.mpr ha_ne) (norm_pos_iff.mpr hb_ne)
  rw [abs_of_pos hsum_rng.1, him]
  constructor
  · intro hlt
    exact mul_pos hpos_norm (Real.sin_pos_of_pos_of_lt_pi hsum_rng.1 hlt)
  · intro hmul
    have hsin : 0 < Real.sin (cutArg a + cutArg b) := pos_of_mul_pos_right hmul hpos_norm.le
    by_contra hge
    push Not at hge
    have hdiff_mem : cutArg a + cutArg b - Real.pi ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith, by linarith [hsum_rng.2]⟩
    have hsin_nn : 0 ≤ Real.sin (cutArg a + cutArg b - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hdiff_mem.1 hdiff_mem.2
    rw [Real.sin_sub_pi] at hsin_nn
    linarith

private lemma abs_cutArg_lt_pi_div_four {w : ℂ} (hre : w.re < 0) (him : |w.im| < -w.re) :
    w ∉ nonnegRealRay ∧ |cutArg w| < Real.pi / 4 := by
  have hw_cut : w ∉ nonnegRealRay := fun ⟨_, hnn⟩ => by linarith
  refine ⟨hw_cut, ?_⟩
  have hw_ne : -w ≠ 0 := neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay hw_cut)
  have hnorm_pos : 0 < ‖-w‖ := norm_pos_iff.mpr hw_ne
  have hre_eq : (-w).re = ‖-w‖ * Real.cos (cutArg w) := by
    have h := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I (-w))
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero] at h
    exact h.symm
  have him_eq : (-w).im = ‖-w‖ * Real.sin (cutArg w) := by
    have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I (-w))
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    exact h.symm
  have hcos_pos : 0 < Real.cos (cutArg w) := by
    have : 0 < ‖-w‖ * Real.cos (cutArg w) := by rw [← hre_eq]; simp; linarith
    exact pos_of_mul_pos_right this hnorm_pos.le
  have hcos_gt_sin : Real.sin (cutArg w) ^ 2 < Real.cos (cutArg w) ^ 2 := by
    have hsq : (-w).im ^ 2 < (-w).re ^ 2 := by
      have : |(-w).im| < (-w).re := by simp [abs_neg]; linarith
      nlinarith [abs_nonneg (-w).im, sq_abs (-w).im]
    rw [him_eq, hre_eq, mul_pow, mul_pow] at hsq
    exact lt_of_mul_lt_mul_left hsq (sq_nonneg ‖-w‖)
  have hcos2 : 0 < Real.cos (2 * cutArg w) := by
    rw [Real.cos_two_mul']
    linarith
  have hhalf : |cutArg w| < Real.pi / 2 := by
    have hrng := cutArg_mem_Ioo hw_cut
    rw [abs_lt]
    constructor
    · by_contra hle
      push Not at hle
      have hmem : -cutArg w - Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) :=
        ⟨by linarith, by linarith [hrng.1]⟩
      have hnn : 0 ≤ Real.sin (-cutArg w - Real.pi / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 (by linarith [hmem.2, Real.pi_pos])
      have hcos_neg : Real.cos (cutArg w) = -Real.sin (-cutArg w - Real.pi / 2) := by
        rw [← Real.cos_neg (cutArg w), ← Real.sin_pi_div_two_sub]
        have heq : Real.pi / 2 - -cutArg w = -(-cutArg w - Real.pi / 2) := by ring
        rw [heq, Real.sin_neg]
      linarith
    · by_contra hle
      push Not at hle
      have hmem : cutArg w - Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) :=
        ⟨by linarith, by linarith [hrng.2]⟩
      have hnn : 0 ≤ Real.sin (cutArg w - Real.pi / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 (by linarith [hmem.2, Real.pi_pos])
      have hcos_neg : Real.cos (cutArg w) = -Real.sin (cutArg w - Real.pi / 2) := by
        rw [← Real.sin_pi_div_two_sub]
        have heq : Real.pi / 2 - cutArg w = -(cutArg w - Real.pi / 2) := by ring
        rw [heq, Real.sin_neg]
      linarith
  rw [abs_lt] at hhalf ⊢
  constructor
  · by_contra hle
    push Not at hle
    have hmem : -2 * cutArg w - Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨by linarith, by linarith [hhalf.1]⟩
    have hnn : 0 ≤ Real.sin (-2 * cutArg w - Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 (by linarith [hmem.2, Real.pi_pos])
    have hcos_neg : Real.cos (2 * cutArg w) = -Real.sin (-2 * cutArg w - Real.pi / 2) := by
      rw [← Real.cos_neg (2 * cutArg w), ← Real.sin_pi_div_two_sub]
      have heq : Real.pi / 2 - -(2 * cutArg w) = -(-2 * cutArg w - Real.pi / 2) := by ring
      rw [heq, Real.sin_neg]
    linarith
  · by_contra hle
    push Not at hle
    have hmem : 2 * cutArg w - Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨by linarith, by linarith [hhalf.2]⟩
    have hnn : 0 ≤ Real.sin (2 * cutArg w - Real.pi / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 (by linarith [hmem.2, Real.pi_pos])
    have hcos_neg : Real.cos (2 * cutArg w) = -Real.sin (2 * cutArg w - Real.pi / 2) := by
      rw [← Real.sin_pi_div_two_sub]
      have heq : Real.pi / 2 - 2 * cutArg w = -(2 * cutArg w - Real.pi / 2) := by ring
      rw [heq, Real.sin_neg]
    linarith

lemma abs_cutArg_add_lt_pi_of_mul_re_pos {w₀ w₂ : ℂ} (h0 : w₀.im < 0)
    (h2_re : w₂.re < 0) (h2_im : |w₂.im| < -w₂.re) (hmul : 0 < (w₀ * w₂).re) :
    |cutArg w₀ + cutArg w₂| < Real.pi := by
  have hca0 := cutArg_pos_of_im_neg h0
  have hca2 := (abs_cutArg_lt_pi_div_four h2_re h2_im).2
  have hlt2 : -(Real.pi / 4) < cutArg w₂ ∧ cutArg w₂ < Real.pi / 4 := abs_lt.mp hca2
  have h0_ne : -w₀ ≠ 0 := by intro h; simp [Complex.ext_iff] at h; linarith
  have h2_ne : -w₂ ≠ 0 := by intro h; simp [Complex.ext_iff] at h; linarith
  have hpol : w₀ * w₂ = ((‖-w₀‖ * ‖-w₂‖ : ℝ) : ℂ) *
      Complex.exp (((cutArg w₀ + cutArg w₂ : ℝ) : ℂ) * Complex.I) := by
    have h0p : -w₀ = (‖-w₀‖ : ℂ) * Complex.exp ((cutArg w₀ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (-w₀)).symm
    have h2p : -w₂ = (‖-w₂‖ : ℂ) * Complex.exp ((cutArg w₂ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (-w₂)).symm
    calc w₀ * w₂ = (-w₀) * (-w₂) := by ring
      _ = ((‖-w₀‖ * ‖-w₂‖ : ℝ) : ℂ) *
            (Complex.exp ((cutArg w₀ : ℂ) * Complex.I) *
              Complex.exp ((cutArg w₂ : ℂ) * Complex.I)) := by
          conv_lhs => rw [h0p, h2p]
          push_cast
          ring
      _ = ((‖-w₀‖ * ‖-w₂‖ : ℝ) : ℂ) *
            Complex.exp (((cutArg w₀ + cutArg w₂ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  have hre : (w₀ * w₂).re = ‖-w₀‖ * ‖-w₂‖ * Real.cos (cutArg w₀ + cutArg w₂) := by
    have h := congrArg Complex.re hpol
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero] at h
    exact h
  have hnorm_pos : 0 < ‖-w₀‖ * ‖-w₂‖ :=
    mul_pos (norm_pos_iff.mpr h0_ne) (norm_pos_iff.mpr h2_ne)
  have hcos_pos : 0 < Real.cos (cutArg w₀ + cutArg w₂) := by
    have hmul' : 0 < ‖-w₀‖ * ‖-w₂‖ * Real.cos (cutArg w₀ + cutArg w₂) := by linarith
    exact pos_of_mul_pos_right hmul' hnorm_pos.le
  rw [abs_lt]
  refine ⟨by linarith [hca0.1, hlt2.1], ?_⟩
  by_contra hle
  push Not at hle
  have hmem : cutArg w₀ + cutArg w₂ - Real.pi ∈ Set.Icc 0 (Real.pi / 4) :=
    ⟨by linarith, by linarith [hca0.2, hlt2.2]⟩
  have hcos_le : Real.cos (cutArg w₀ + cutArg w₂) ≤ 0 := by
    have hsub : Real.cos (cutArg w₀ + cutArg w₂) =
        -Real.cos (cutArg w₀ + cutArg w₂ - Real.pi) := by
      rw [Real.cos_sub_pi]
      ring
    rw [hsub]
    linarith [Real.cos_nonneg_of_mem_Icc
      (⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2, Real.pi_pos]⟩ :
        cutArg w₀ + cutArg w₂ - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))]
  linarith

lemma s61_mul12_im_pos {a1 b1 a2 b2 : ℝ}
    (ha1 : 89 / 100 < a1 ∧ a1 < 111 / 100) (hb1 : -(111 / 100 : ℝ) < b1 ∧ b1 < -(89 / 100))
    (ha2 : -(98 / 10 : ℝ) < a2 ∧ a2 < -(57 / 10)) (hb2 : -(41 / 10 : ℝ) < b2 ∧ b2 < 0) :
    0 < a1 * b2 + b1 * a2 := by
  nlinarith [ha1.1, ha1.2, hb1.1, hb1.2, ha2.1, ha2.2, hb2.1, hb2.2]

lemma abs_cutArg_add_lt_pi_of_im_neg_and_q4 {w₁ w₂ : ℂ}
    (h1_im : w₁.im < 0) (h2_re : w₂.re < 0) (h2_im : |w₂.im| < -w₂.re)
    (h12_im : w₂.im < 0 → 0 < (w₁ * w₂).im) :
    |cutArg w₁ + cutArg w₂| < Real.pi := by
  by_cases hw2 : w₂.im < 0
  · exact (abs_cutArg_add_lt_pi_of_im_neg h1_im hw2).mpr (h12_im hw2)
  · push Not at hw2
    have hca1 := cutArg_pos_of_im_neg h1_im
    have hca2 := (abs_cutArg_lt_pi_div_four h2_re h2_im).2
    have hle2 : cutArg w₂ ≤ 0 := by
      dsimp [cutArg]
      rcases eq_or_lt_of_le hw2 with h0 | hpos
      · have hneg : -w₂ = ((-w₂.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
        rw [hneg, Complex.arg_ofReal_of_nonneg (by linarith)]
      · have him_neg : (-w₂).im < 0 := by simp [hpos]
        exact (Complex.arg_neg_iff.mpr him_neg).le
    rw [abs_lt] at hca2 ⊢
    constructor <;> linarith [hca1.1, hca1.2, hca2.1, hle2]

def kwHartogsDisc (z : Fin 3 → ℂ) (u : ℂ) : Fin 3 → ℂ :=
  vec3 (z 0 + (1 / 10 : ℂ) * u ^ 2) (z 1 + (1 / 10 : ℂ) * u ^ 2) (z 2 + 2 * Complex.I * u)

def kwSlide (t : ℝ) : Fin 3 → ℂ :=
  vec3 (-1 - ((1 - t : ℝ) : ℂ) * Complex.I) (1 - Complex.I) (-(31 / 4 : ℂ) - 2 * Complex.I)

def kwTubeW : Set (Fin 3 → ℂ) :=
  { W | (∃ t ∈ Set.Ioo (-1 / 2000 : ℝ) (11 / 20 : ℝ),
      dist (W 0) (-1 - ((1 - t : ℝ) : ℂ) * Complex.I) < 1 / 10000) ∧
    dist (W 1) (1 - Complex.I) < 1 / 10000 ∧
    |(W 2).re + 31 / 4| < 1 / 50 ∧ |(W 2).im + 2| < 1 / 50 }

def kwBaseB0 : Set (Fin 3 → ℂ) :=
  { W | dist (W 0) (-1 - (1 / 2 : ℂ) * Complex.I) < 1 / 10000 ∧
    dist (W 1) (1 - Complex.I) < 1 / 10000 ∧
    |(W 2).re + 31 / 4| < 1 / 50 ∧ |(W 2).im + 2| < 1 / 50 }

private def kwDomU : Set (Fin 3 → ℂ) :=
  { W | (W 0).im < -3 / 10 ∧ (W 1).im < -1 / 2 ∧ (W 2).re < -4 }

lemma kw_complex_abs_re_im_le {w z : ℂ} {r : ℝ} (hd : dist w z < r) :
    |w.re - z.re| < r ∧ |w.im - z.im| < r := by
  rw [Complex.dist_eq] at hd
  have h1 := Complex.abs_re_le_norm (w - z)
  have h2 := Complex.abs_im_le_norm (w - z)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  exact ⟨lt_of_le_of_lt h1 hd, lt_of_le_of_lt h2 hd⟩

lemma kwTubeW_open : IsOpen kwTubeW := by
  have h0 : IsOpen { W : Fin 3 → ℂ | ∃ t ∈ Set.Ioo (-1 / 2000 : ℝ) (11 / 20 : ℝ),
      dist (W 0) (-1 - ((1 - t : ℝ) : ℂ) * Complex.I) < 1 / 10000 } := by
    have heq : { W : Fin 3 → ℂ | ∃ t ∈ Set.Ioo (-1 / 2000 : ℝ) (11 / 20 : ℝ),
        dist (W 0) (-1 - ((1 - t : ℝ) : ℂ) * Complex.I) < 1 / 10000 } =
        ⋃ t ∈ Set.Ioo (-1 / 2000 : ℝ) (11 / 20 : ℝ),
          (fun W : Fin 3 → ℂ => W 0) ⁻¹'
            Metric.ball (-1 - ((1 - t : ℝ) : ℂ) * Complex.I) (1 / 10000) := by
      ext W; simp [Metric.mem_ball]
    rw [heq]
    exact isOpen_biUnion fun t _ => Metric.isOpen_ball.preimage (continuous_apply 0)
  have h1 : IsOpen { W : Fin 3 → ℂ | dist (W 1) (1 - Complex.I) < 1 / 10000 } := by
    have heq : { W : Fin 3 → ℂ | dist (W 1) (1 - Complex.I) < 1 / 10000 } =
        (fun W : Fin 3 → ℂ => W 1) ⁻¹' Metric.ball (1 - Complex.I) (1 / 10000) := by
      ext W; simp [Metric.mem_ball]
    rw [heq]
    exact Metric.isOpen_ball.preimage (continuous_apply 1)
  have h2r : IsOpen { W : Fin 3 → ℂ | |(W 2).re + 31 / 4| < 1 / 50 } :=
    isOpen_Iio.preimage (continuous_abs.comp
      ((Complex.continuous_re.comp (continuous_apply 2)).add continuous_const))
  have h2i : IsOpen { W : Fin 3 → ℂ | |(W 2).im + 2| < 1 / 50 } :=
    isOpen_Iio.preimage (continuous_abs.comp
      ((Complex.continuous_im.comp (continuous_apply 2)).add continuous_const))
  exact h0.inter (h1.inter (h2r.inter h2i))

lemma kwTubeW_convex : Convex ℝ kwTubeW := by
  intro W₁ h₁ W₂ h₂ a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases h₁.1 with ⟨t₁, ⟨ht₁l, ht₁r⟩, hd₁⟩
    rcases h₂.1 with ⟨t₂, ⟨ht₂l, ht₂r⟩, hd₂⟩
    have htl : -1 / 2000 < a * t₁ + b * t₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have h1 : a * (-1 / 2000) < a * t₁ := mul_lt_mul_of_pos_left ht₁l ha_pos
        have h2 : b * (-1 / 2000) ≤ b * t₂ := mul_le_mul_of_nonneg_left ht₂l.le hb
        have hc : a * (-1 / 2000) + b * (-1 / 2000) = -1 / 2000 := by
          linear_combination (-1 / 2000) * hab
        linarith
    have htr : a * t₁ + b * t₂ < 11 / 20 := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · have h1 : a * t₁ < a * (11 / 20) := mul_lt_mul_of_pos_left ht₁r ha_pos
        have h2 : b * t₂ ≤ b * (11 / 20) := mul_le_mul_of_nonneg_left ht₂r.le hb
        have hc : a * (11 / 20) + b * (11 / 20) = 11 / 20 := by linear_combination (11 / 20) * hab
        linarith
    refine ⟨a * t₁ + b * t₂, ⟨htl, htr⟩, ?_⟩
    have hdiff : (a • W₁ + b • W₂) 0 - (-1 - ((1 - (a * t₁ + b * t₂) : ℝ) : ℂ) * Complex.I) =
        (a : ℂ) * (W₁ 0 - (-1 - ((1 - t₁ : ℝ) : ℂ) * Complex.I)) +
          (b : ℂ) * (W₂ 0 - (-1 - ((1 - t₂ : ℝ) : ℂ) * Complex.I)) := by
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      push_cast
      have h1c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      calc (a : ℂ) * W₁ 0 + (b : ℂ) * W₂ 0 - (-1 - ((1 : ℂ) - ((a : ℂ) * ↑t₁ + (b : ℂ) * ↑t₂)) *
            Complex.I)
          = (a : ℂ) * (W₁ 0 - (-1 - (1 - ↑t₁) * Complex.I)) +
              (b : ℂ) * (W₂ 0 - (-1 - (1 - ↑t₂) * Complex.I)) -
              (1 + Complex.I) * ((a : ℂ) + (b : ℂ) - 1) := by ring
        _ = (a : ℂ) * (W₁ 0 - (-1 - (1 - ↑t₁) * Complex.I)) +
              (b : ℂ) * (W₂ 0 - (-1 - (1 - ↑t₂) * Complex.I)) := by rw [h1c]; ring
    rw [Complex.dist_eq, hdiff]
    have hle := norm_add_le
      ((a : ℂ) * (W₁ 0 - (-1 - ((1 - t₁ : ℝ) : ℂ) * Complex.I)))
      ((b : ℂ) * (W₂ 0 - (-1 - ((1 - t₂ : ℝ) : ℂ) * Complex.I)))
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb] at hle
    rw [Complex.dist_eq] at hd₁ hd₂
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1] at hle ⊢; linarith
    · have h1 := mul_lt_mul_of_pos_left hd₁ ha_pos
      have h2 := mul_le_mul_of_nonneg_left hd₂.le hb
      have hc : a * (1 / 10000 : ℝ) + b * (1 / 10000 : ℝ) = 1 / 10000 := by
        linear_combination (1 / 10000 : ℝ) * hab
      linarith
  · have hdiff : (a • W₁ + b • W₂) 1 - (1 - Complex.I) =
        (a : ℂ) * (W₁ 1 - (1 - Complex.I)) + (b : ℂ) * (W₂ 1 - (1 - Complex.I)) := by
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      have h1c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination (1 - Complex.I) * h1c
    rw [Complex.dist_eq, hdiff]
    have hle := norm_add_le
      ((a : ℂ) * (W₁ 1 - (1 - Complex.I))) ((b : ℂ) * (W₂ 1 - (1 - Complex.I)))
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb] at hle
    have hd₁ : ‖W₁ 1 - (1 - Complex.I)‖ < 1 / 10000 := by
      rw [← Complex.dist_eq]; exact h₁.2.1
    have hd₂ : ‖W₂ 1 - (1 - Complex.I)‖ < 1 / 10000 := by
      rw [← Complex.dist_eq]; exact h₂.2.1
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1] at hle ⊢; linarith
    · have h1 := mul_lt_mul_of_pos_left hd₁ ha_pos
      have h2 := mul_le_mul_of_nonneg_left hd₂.le hb
      have hc : a * (1 / 10000 : ℝ) + b * (1 / 10000 : ℝ) = 1 / 10000 := by
        linear_combination (1 / 10000 : ℝ) * hab
      linarith
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have ha1 := abs_lt.mp h₁.2.2.1
    have ha2 := abs_lt.mp h₂.2.2.1
    have hcomb : a * (W₁ 2).re + b * (W₂ 2).re + 31 / 4 =
        a * ((W₁ 2).re + 31 / 4) + b * ((W₂ 2).re + 31 / 4) := by
      calc a * (W₁ 2).re + b * (W₂ 2).re + 31 / 4
          = a * (W₁ 2).re + b * (W₂ 2).re + (a + b) * (31 / 4) := by rw [hab, one_mul]
        _ = a * ((W₁ 2).re + 31 / 4) + b * ((W₂ 2).re + 31 / 4) := by ring
    rw [abs_lt, hcomb]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; constructor <;> linarith [ha2.1, ha2.2]
    · have hc : a * (1 / 50 : ℝ) + b * (1 / 50 : ℝ) = 1 / 50 := by
        linear_combination (1 / 50 : ℝ) * hab
      constructor <;> nlinarith [ha1.1, ha1.2, ha2.1, ha2.2, hb, hc]
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have ha1 := abs_lt.mp h₁.2.2.2
    have ha2 := abs_lt.mp h₂.2.2.2
    have hcomb : a * (W₁ 2).im + b * (W₂ 2).im + 2 =
        a * ((W₁ 2).im + 2) + b * ((W₂ 2).im + 2) := by
      calc a * (W₁ 2).im + b * (W₂ 2).im + 2
          = a * (W₁ 2).im + b * (W₂ 2).im + (a + b) * 2 := by rw [hab, one_mul]
        _ = a * ((W₁ 2).im + 2) + b * ((W₂ 2).im + 2) := by ring
    rw [abs_lt, hcomb]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; constructor <;> linarith [ha2.1, ha2.2]
    · have hc : a * (1 / 50 : ℝ) + b * (1 / 50 : ℝ) = 1 / 50 := by
        linear_combination (1 / 50 : ℝ) * hab
      constructor <;> nlinarith [ha1.1, ha1.2, ha2.1, ha2.2, hb, hc]

lemma kwEdgeWitness3_mem_kwTubeW : kwEdgeWitness3 ∈ kwTubeW := by
  refine ⟨⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_, ?_, ?_⟩
  · simp [kwEdgeWitness3]
  · simp [kwEdgeWitness3]
  · simp [kwEdgeWitness3]
  · simp [kwEdgeWitness3]

lemma kwTubeW_connected : IsConnected kwTubeW :=
  ⟨⟨kwEdgeWitness3, kwEdgeWitness3_mem_kwTubeW⟩, kwTubeW_convex.isPreconnected⟩

lemma kwTubeW_bounds {W : Fin 3 → ℂ} (hW : W ∈ kwTubeW) :
    |(W 0).re + 1| < 1 / 10000 ∧
    (∃ t ∈ Set.Ioo (-1 / 2000 : ℝ) (11 / 20 : ℝ), |(W 0).im + (1 - t)| < 1 / 10000) ∧
    |(W 1).re - 1| < 1 / 10000 ∧ |(W 1).im + 1| < 1 / 10000 ∧
    |(W 2).re + 31 / 4| < 1 / 50 ∧ |(W 2).im + 2| < 1 / 50 := by
  rcases hW with ⟨⟨t, ht, h0⟩, h1, h2r, h2i⟩
  have hb0 := kw_complex_abs_re_im_le h0
  have hb1 := kw_complex_abs_re_im_le h1
  simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_sub] at hb0 hb1
  refine ⟨?_, ⟨t, ht, ?_⟩, hb1.1, ?_, h2r, h2i⟩
  · simpa only [sub_neg_eq_add] using hb0.1
  · convert hb0.2 using 2; ring
  · simpa only [sub_neg_eq_add] using hb1.2

lemma kwDomU_open : IsOpen kwDomU := by
  have h0 : IsOpen { W : Fin 3 → ℂ | (W 0).im < -3 / 10 } :=
    isOpen_Iio.preimage (Complex.continuous_im.comp (continuous_apply 0))
  have h1 : IsOpen { W : Fin 3 → ℂ | (W 1).im < -1 / 2 } :=
    isOpen_Iio.preimage (Complex.continuous_im.comp (continuous_apply 1))
  have h2 : IsOpen { W : Fin 3 → ℂ | (W 2).re < -4 } :=
    isOpen_Iio.preimage (Complex.continuous_re.comp (continuous_apply 2))
  exact h0.inter (h1.inter h2)

lemma kwTubeW_sub_kwDomU : kwTubeW ⊆ kwDomU := by
  intro W hW
  rcases kwTubeW_bounds hW with ⟨_, ⟨t, ht, h0i⟩, _, h1i, h2r, _⟩
  rw [abs_lt] at h0i h1i h2r
  refine ⟨by linarith [ht.2], by linarith, by linarith⟩

lemma kwBaseB0_open : IsOpen kwBaseB0 := by
  have h0 : IsOpen { W : Fin 3 → ℂ | dist (W 0) (-1 - (1 / 2 : ℂ) * Complex.I) < 1 / 10000 } := by
    have heq : { W : Fin 3 → ℂ | dist (W 0) (-1 - (1 / 2 : ℂ) * Complex.I) < 1 / 10000 } =
        (fun W : Fin 3 → ℂ => W 0) ⁻¹'
          Metric.ball (-1 - (1 / 2 : ℂ) * Complex.I) (1 / 10000) := by
      ext W; simp [Metric.mem_ball]
    rw [heq]
    exact Metric.isOpen_ball.preimage (continuous_apply 0)
  have h1 : IsOpen { W : Fin 3 → ℂ | dist (W 1) (1 - Complex.I) < 1 / 10000 } := by
    have heq : { W : Fin 3 → ℂ | dist (W 1) (1 - Complex.I) < 1 / 10000 } =
        (fun W : Fin 3 → ℂ => W 1) ⁻¹' Metric.ball (1 - Complex.I) (1 / 10000) := by
      ext W; simp [Metric.mem_ball]
    rw [heq]
    exact Metric.isOpen_ball.preimage (continuous_apply 1)
  have h2r : IsOpen { W : Fin 3 → ℂ | |(W 2).re + 31 / 4| < 1 / 50 } :=
    isOpen_Iio.preimage (continuous_abs.comp
      ((Complex.continuous_re.comp (continuous_apply 2)).add continuous_const))
  have h2i : IsOpen { W : Fin 3 → ℂ | |(W 2).im + 2| < 1 / 50 } :=
    isOpen_Iio.preimage (continuous_abs.comp
      ((Complex.continuous_im.comp (continuous_apply 2)).add continuous_const))
  exact h0.inter (h1.inter (h2r.inter h2i))

lemma kwBaseB0_sub_kwTubeW : kwBaseB0 ⊆ kwTubeW := fun _ hB =>
  ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, by convert hB.1 using 2; push_cast; ring⟩,
    hB.2.1, hB.2.2⟩

lemma kwBaseB0_ne : kwBaseB0.Nonempty := by
  refine ⟨kwSlide (1 / 2), ?_, ?_, ?_, ?_⟩
  · simp [kwSlide, Complex.dist_eq]; ring_nf; simp
  · simp [kwSlide]
  · simp [kwSlide]
  · simp [kwSlide]

lemma kwHartogsDisc_u_ball_cut {z : Fin 3 → ℂ} (hz : z ∈ kwDomU)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (11 / 10)) :
    kwHartogsDisc z u ∈ invariantCutDomain3 := by
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hu_re : |u.re| < 11 / 10 := lt_of_le_of_lt (Complex.abs_re_le_norm u) hu
  have hu_im : |u.im| < 11 / 10 := lt_of_le_of_lt (Complex.abs_im_le_norm u) hu
  have hu2_norm : ‖(1 / 10 : ℂ) * u ^ 2‖ < 121 / 1000 := by
    rw [norm_mul, norm_pow]
    have hnorm : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
    rw [hnorm]
    nlinarith [norm_nonneg u]
  have hu2_im : |((1 / 10 : ℂ) * u ^ 2).im| < 121 / 1000 :=
    lt_of_le_of_lt (Complex.abs_im_le_norm _) hu2_norm
  have h2u_re_eq : (2 * Complex.I * u).re = -2 * u.im := by
    simp [Complex.mul_re]
  have h2u_re : |(2 * Complex.I * u).re| < 11 / 5 := by
    rw [h2u_re_eq, abs_lt]
    rw [abs_lt] at hu_im
    constructor <;> linarith [hu_im.1, hu_im.2]
  rw [abs_lt] at hu2_im h2u_re
  rcases hz with ⟨hz0, hz1, hz2⟩
  intro k ⟨him, hre⟩
  rcases s61_fin3_cases k with rfl | rfl | rfl
  · simp only [kwHartogsDisc, vec3_0, Complex.add_im] at him
    linarith [hu2_im.2]
  · simp only [kwHartogsDisc, vec3_1, Complex.add_im] at him
    linarith [hu2_im.2]
  · simp only [kwHartogsDisc, vec3_2, Complex.add_re] at hre
    linarith [h2u_re.2]

lemma kwDomU_sub_invariantCutDomain3 : kwDomU ⊆ invariantCutDomain3 := fun z hz => by
  have h0 := kwHartogsDisc_u_ball_cut hz (Metric.mem_ball_self (by norm_num))
  have heq : kwHartogsDisc z 0 = z := by
    ext k; rcases s61_fin3_cases k with rfl | rfl | rfl <;> simp [kwHartogsDisc]
  rwa [heq] at h0

lemma kwHartogsDisc_contDiffOn :
    ContDiffOn ℂ 1 (Function.uncurry kwHartogsDisc)
      (kwDomU ×ˢ Metric.ball (0 : ℂ) (11 / 10)) := by
  have hz : ∀ k : Fin 3, ContDiff ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => p.1 k) := fun k =>
    ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) k).comp
      (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) ℂ)).contDiff
  have hu : ContDiff ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => p.2) :=
    (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) ℂ).contDiff
  change ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => kwHartogsDisc p.1 p.2)
    (kwDomU ×ˢ Metric.ball (0 : ℂ) (11 / 10))
  refine (contDiff_pi.mpr fun k => ?_).contDiffOn
  rcases s61_fin3_cases k with rfl | rfl | rfl
  · exact (hz 0).add (contDiff_const.mul (hu.pow 2))
  · exact (hz 1).add (contDiff_const.mul (hu.pow 2))
  · exact (hz 2).add (contDiff_const.mul hu)

lemma s61_add_tenth {x d a b : ℝ} (hx : a < x ∧ x < b) (hd : -1 ≤ d ∧ d ≤ 1) :
    a - 1 / 10 < x + (1 / 10) * d ∧ x + (1 / 10) * d < b + 1 / 10 :=
  ⟨by linarith [hx.1, hd.1], by linarith [hx.2, hd.2]⟩

lemma s61_add_fifth {x xy a b : ℝ} (hx : a < x ∧ x < b)
    (hxy : -(1 / 2 : ℝ) ≤ xy ∧ xy ≤ 1 / 2) :
    a - 1 / 10 < x + (1 / 5) * xy ∧ x + (1 / 5) * xy < b + 1 / 10 :=
  ⟨by linarith [hx.1, hxy.1], by linarith [hx.2, hxy.2]⟩

lemma s61_sub_two {x u a b : ℝ} (hx : a < x ∧ x < b) (hu : -1 ≤ u ∧ u ≤ 1) :
    a - 2 < x - 2 * u ∧ x - 2 * u < b + 2 :=
  ⟨by linarith [hx.1, hu.2], by linarith [hx.2, hu.1]⟩

lemma s61_add_two {x u a b : ℝ} (hx : a < x ∧ x < b) (hu : -1 ≤ u ∧ u ≤ 1) :
    a - 2 < x + 2 * u ∧ x + 2 * u < b + 2 :=
  ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩

private lemma s61_mul_im_pos {a0 b0 a1 b1 : ℝ}
    (ha0 : -(111 / 100 : ℝ) < a0 ∧ a0 < -(89 / 100))
    (hb0 : -(61 / 100 : ℝ) < b0 ∧ b0 < -(39 / 100))
    (ha1 : 89 / 100 < a1 ∧ a1 < 111 / 100)
    (hb1 : -(111 / 100 : ℝ) < b1 ∧ b1 < -(89 / 100)) :
    0 < a0 * b1 + b0 * a1 := by
  nlinarith [ha0.1, ha0.2, hb0.1, hb0.2, ha1.1, ha1.2, hb1.1, hb1.2]

lemma s61_mul_re_pos {a0 b0 a2 b2 : ℝ}
    (ha0 : -(111 / 100 : ℝ) < a0 ∧ a0 < -(89 / 100))
    (hb0 : -(111 / 100 : ℝ) < b0 ∧ b0 < -(34 / 100))
    (ha2 : -(98 / 10 : ℝ) < a2 ∧ a2 < -(57 / 10))
    (hb2 : -(41 / 10 : ℝ) < b2 ∧ b2 < 1 / 10) :
    0 < a0 * a2 - b0 * b2 := by
  nlinarith [ha0.1, ha0.2, hb0.1, hb0.2, ha2.1, ha2.2, hb2.1, hb2.2]

lemma s61_tubeW_Pre_Pim {a0 b0 a1 b1 : ℝ}
    (ha0 : -(10001 / 10000 : ℝ) < a0 ∧ a0 < -(9999 / 10000))
    (hb0 : -(10006 / 10000 : ℝ) < b0 ∧ b0 < -(9988 / 10000))
    (ha1 : 9999 / 10000 < a1 ∧ a1 < 10001 / 10000)
    (hb1 : -(10001 / 10000 : ℝ) < b1 ∧ b1 < -(9999 / 10000)) :
    (-201 / 100 < a0 * a1 - b0 * b1 ∧ a0 * a1 - b0 * b1 < -199 / 100) ∧
      -1 / 1000 < a0 * b1 + b0 * a1 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    nlinarith [ha0.1, ha0.2, hb0.1, hb0.2, ha1.1, ha1.2, hb1.1, hb1.2]

private lemma kwHartogsDisc_0 (z : Fin 3 → ℂ) (u : ℂ) :
    kwHartogsDisc z u 0 = z 0 + (1 / 10 : ℂ) * u ^ 2 := rfl

private lemma kwHartogsDisc_1 (z : Fin 3 → ℂ) (u : ℂ) :
    kwHartogsDisc z u 1 = z 1 + (1 / 10 : ℂ) * u ^ 2 := rfl

private lemma kwHartogsDisc_2 (z : Fin 3 → ℂ) (u : ℂ) :
    kwHartogsDisc z u 2 = z 2 + 2 * Complex.I * u := rfl

lemma kwHartogsDisc_0_re (z : Fin 3 → ℂ) (u : ℂ) :
    (kwHartogsDisc z u 0).re = (z 0).re + (1 / 10) * (u.re ^ 2 - u.im ^ 2) := by
  rw [kwHartogsDisc_0]; simp [sq]

lemma kwHartogsDisc_0_im (z : Fin 3 → ℂ) (u : ℂ) :
    (kwHartogsDisc z u 0).im = (z 0).im + (1 / 5) * (u.re * u.im) := by
  rw [kwHartogsDisc_0]; simp [sq]; ring

lemma kwHartogsDisc_1_re (z : Fin 3 → ℂ) (u : ℂ) :
    (kwHartogsDisc z u 1).re = (z 1).re + (1 / 10) * (u.re ^ 2 - u.im ^ 2) := by
  rw [kwHartogsDisc_1]; simp [sq]

lemma kwHartogsDisc_1_im (z : Fin 3 → ℂ) (u : ℂ) :
    (kwHartogsDisc z u 1).im = (z 1).im + (1 / 5) * (u.re * u.im) := by
  rw [kwHartogsDisc_1]; simp [sq]; ring

lemma kwHartogsDisc_2_re (z : Fin 3 → ℂ) (u : ℂ) :
    (kwHartogsDisc z u 2).re = (z 2).re - 2 * u.im := by
  rw [kwHartogsDisc_2]; simp; ring

lemma kwHartogsDisc_2_im (z : Fin 3 → ℂ) (u : ℂ) :
    (kwHartogsDisc z u 2).im = (z 2).im + 2 * u.re := by
  rw [kwHartogsDisc_2]; simp

lemma kwPoly_re_eq (a b c : ℂ) (r : ℝ) :
    (kallenWightmanPoly a b c r).re =
      r ^ 2 + (a.re + b.re - c.re) * r + (a.re * b.re - a.im * b.im) := by
  simp [kallenWightmanPoly, sq]; ring

lemma kwPoly_im_eq (a b c : ℂ) (r : ℝ) :
    (kallenWightmanPoly a b c r).im =
      (a.im + b.im - c.im) * r + (a.re * b.im + a.im * b.re) := by
  simp [kallenWightmanPoly, sq]; ring

lemma s61_base_bounds_helper (z0r z0i z1r z1i z2r z2i d xy ur ui : ℝ)
    (hz0r : -(10001 / 10000 : ℝ) < z0r ∧ z0r < -(9999 / 10000))
    (hz0i : -(5001 / 10000 : ℝ) < z0i ∧ z0i < -(4999 / 10000))
    (hz1r : 9999 / 10000 < z1r ∧ z1r < 10001 / 10000)
    (hz1i : -(10001 / 10000 : ℝ) < z1i ∧ z1i < -(9999 / 10000))
    (hz2r : -(78 / 10 : ℝ) < z2r ∧ z2r < -(77 / 10))
    (hz2i : -(21 / 10 : ℝ) < z2i ∧ z2i < -(19 / 10))
    (hd : -1 ≤ d ∧ d ≤ 1) (hxy : -(1 / 2 : ℝ) ≤ xy ∧ xy ≤ 1 / 2)
    (hur : -1 ≤ ur ∧ ur ≤ 1) (hui : -1 ≤ ui ∧ ui ≤ 1) :
    let w0r := z0r + (1 / 10) * d
    let w0i := z0i + (1 / 5) * xy
    let w1r := z1r + (1 / 10) * d
    let w1i := z1i + (1 / 5) * xy
    let w2r := z2r - 2 * ui
    let w2i := z2i + 2 * ur
    w0i < 0 ∧ w1i < 0 ∧ 0 < w1r ∧ w2r < 0 ∧ |w2i| < -w2r ∧
      0 < w0r * w1i + w0i * w1r ∧ 0 < w0r * w2r - w0i * w2i ∧
      (w2i < 0 → 0 < w1r * w2i + w1i * w2r) := by
  intro w0r w0i w1r w1i w2r w2i
  have h0r : -(111 / 100 : ℝ) < w0r ∧ w0r < -(89 / 100) := by
    dsimp [w0r]; constructor <;> linarith only [hz0r.1, hz0r.2, hd.1, hd.2]
  have h0i : -(61 / 100 : ℝ) < w0i ∧ w0i < -(39 / 100) := by
    dsimp [w0i]; constructor <;> linarith only [hz0i.1, hz0i.2, hxy.1, hxy.2]
  have h1r : 89 / 100 < w1r ∧ w1r < 111 / 100 := by
    dsimp [w1r]; constructor <;> linarith only [hz1r.1, hz1r.2, hd.1, hd.2]
  have h1i : -(111 / 100 : ℝ) < w1i ∧ w1i < -(89 / 100) := by
    dsimp [w1i]; constructor <;> linarith only [hz1i.1, hz1i.2, hxy.1, hxy.2]
  have h2r : -(98 / 10 : ℝ) < w2r ∧ w2r < -(57 / 10) := by
    dsimp [w2r]; constructor <;> linarith only [hz2r.1, hz2r.2, hui.1, hui.2]
  have h2i : -(41 / 10 : ℝ) < w2i ∧ w2i < 1 / 10 := by
    dsimp [w2i]; constructor <;> linarith only [hz2i.1, hz2i.2, hur.1, hur.2]
  refine ⟨by linarith only [h0i.2], by linarith only [h1i.2], by linarith only [h1r.1],
    by linarith only [h2r.2], ?_, s61_mul_im_pos h0r h0i h1r h1i,
    s61_mul_re_pos h0r ⟨by linarith only [h0i.1], by linarith only [h0i.2]⟩ h2r h2i,
    fun h2n => s61_mul12_im_pos h1r h1i h2r ⟨h2i.1, h2n⟩⟩
  rw [abs_lt]
  constructor <;> linarith only [h2r.2, h2i.1, h2i.2]


end

end QFT
