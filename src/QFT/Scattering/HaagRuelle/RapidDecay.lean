import QFT.OS.Bridge
import QFT.FreeField.Fock
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Operator.Extend
import QFT.Scattering.HaagRuelle.VelocitySupport

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace FourierTransform
open scoped ContDiff
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section

lemma norm_iterated_normIBPOp_step {m : ℝ} (hm : 0 < m)
    {b_K : (Fin 4 → ℝ) → ℝ} (hb_cd : ContDiff ℝ (⊤ : ℕ∞) b_K)
    {c_min K_c : ℝ} (hc_min : 0 < c_min) (hKc : 0 ≤ K_c) (R_b : ℝ) (M : ℕ) (x0 : Fin 4 → ℝ) (t : ℝ)
    (h_ibp_bd : ∀ (μ : Fin 4) (i : ℕ), i ≤ M + 1 → ∀ q ∈ Metric.closedBall (0 : Fin 4 → ℝ) R_b,
      ‖iteratedFDeriv ℝ i (fun q' => (ibpCoeff m x0 t b_K c_min μ q' : ℂ)) q‖ ≤ K_c)
    {v : (Fin 4 → ℝ) → ℂ} (hv_cd : ContDiff ℝ (⊤ : ℕ∞) v) {A : ℝ} (hA : 0 ≤ A)
    (hv_bd : ∀ j ≤ M + 1, ∀ q ∈ Metric.closedBall (0 : Fin 4 → ℝ) R_b,
      ‖iteratedFDeriv ℝ j v q‖ ≤ A) :
    ∀ j ≤ M, ∀ q ∈ Metric.closedBall (0 : Fin 4 → ℝ) R_b,
      ‖iteratedFDeriv ℝ j (normIBPOp m x0 t b_K c_min v) q‖ ≤
        4 * (∑ a ∈ Finset.range (M + 2), ((M + 1).choose a : ℝ) * K_c * A) := by
  intro j hjM q hq
  have h_each : ∀ μ : Fin 4, ‖iteratedFDeriv ℝ j (fun q' =>
      fderiv ℝ (fun q'' => ((ibpCoeff m x0 t b_K c_min μ q'' : ℝ) : ℂ) * v q'') q'
        (Pi.single μ 1)) q‖ ≤
      ∑ a ∈ Finset.range (M + 2), ((M + 1).choose a : ℝ) * K_c * A := by
    intro μ
    let w : (Fin 4 → ℝ) → ℂ := fun q'' => ((ibpCoeff m x0 t b_K c_min μ q'' : ℝ) : ℂ) * v q''
    have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_ibpCoeff hm x0 t hb_cd hc_min μ)).mul hv_cd
    let L_μ : ((Fin 4 → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single μ 1)
    have hL_norm : ‖L_μ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
      change ‖φ (Pi.single μ 1)‖ ≤ 1 * ‖φ‖
      rw [one_mul]
      have h_single_le : ‖(Pi.single μ (1 : ℝ) : Fin 4 → ℝ)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro ν
        by_cases hν : ν = μ <;> simp [hν]
      exact (φ.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg φ) h_single_le)
    have h1 := L_μ.norm_iteratedFDeriv_comp_left
      (hw_cd.fderiv_right top_enat_coe_add_one_le).contDiffAt (natCast_le_top_enat_coe j) (x := q)
    have h2 : ‖iteratedFDeriv ℝ j (fderiv ℝ w) q‖ = ‖iteratedFDeriv ℝ (j + 1) w q‖ :=
      norm_iteratedFDeriv_fderiv
    have h_clm : ‖iteratedFDeriv ℝ j (fun q' => fderiv ℝ w q' (Pi.single μ 1)) q‖ ≤
        ‖iteratedFDeriv ℝ (j + 1) w q‖ := by
      calc ‖iteratedFDeriv ℝ j (fun q' => fderiv ℝ w q' (Pi.single μ 1)) q‖
          ≤ ‖L_μ‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ w) q‖ := h1
        _ ≤ 1 * ‖iteratedFDeriv ℝ (j + 1) w q‖ := by
            rw [h2]
            exact mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ (j + 1) w q‖ := one_mul _
    refine h_clm.trans ?_
    have hm_le := norm_iteratedFDeriv_mul_le
      (Complex.ofRealCLM.contDiff.comp (contDiff_ibpCoeff hm x0 t hb_cd hc_min μ))
      hv_cd q (natCast_le_top_enat_coe (j + 1))
    refine hm_le.trans ?_
    have h_s1 : (∑ a ∈ Finset.range (j + 2), ((j + 1).choose a : ℝ) *
          ‖iteratedFDeriv ℝ a (fun q' => ((ibpCoeff m x0 t b_K c_min μ q' : ℝ) : ℂ)) q‖ *
            ‖iteratedFDeriv ℝ (j + 1 - a) v q‖) ≤
        ∑ a ∈ Finset.range (j + 2), ((j + 1).choose a : ℝ) * K_c * A := by
      refine Finset.sum_le_sum fun a ha => ?_
      have ha_le : a ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have ha_M : a ≤ M + 1 := ha_le.trans (Nat.succ_le_succ hjM)
      have hsub_M : j + 1 - a ≤ M + 1 := (Nat.sub_le (j + 1) a).trans (Nat.succ_le_succ hjM)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h_ibp_bd μ a ha_M q hq) (Nat.cast_nonneg _))
        (hv_bd (j + 1 - a) hsub_M q hq) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hKc)
    refine h_s1.trans ?_
    calc (∑ a ∈ Finset.range (j + 2), ((j + 1).choose a : ℝ) * K_c * A)
        ≤ ∑ a ∈ Finset.range (j + 2), ((M + 1).choose a : ℝ) * K_c * A :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Nat.choose_le_choose a (Nat.succ_le_succ hjM))) hKc) hA
      _ ≤ ∑ a ∈ Finset.range (M + 2), ((M + 1).choose a : ℝ) * K_c * A :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ (Nat.succ_le_succ hjM)))
            (fun _ _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hKc) hA)
  have h_sum_ibp : iteratedFDeriv ℝ j (normIBPOp m x0 t b_K c_min v) q =
      ∑ μ : Fin 4, iteratedFDeriv ℝ j (fun q' =>
        fderiv ℝ (fun q'' => ((ibpCoeff m x0 t b_K c_min μ q'' : ℝ) : ℂ) * v q'') q'
          (Pi.single μ 1)) q := by
    have h_cd_each : ∀ μ : Fin 4, ContDiff ℝ j (fun q' =>
        fderiv ℝ (fun q'' => ((ibpCoeff m x0 t b_K c_min μ q'' : ℝ) : ℂ) * v q'') q'
          (Pi.single μ 1)) := by
      intro μ
      have hw_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q'' =>
          ((ibpCoeff m x0 t b_K c_min μ q'' : ℝ) : ℂ) * v q'') :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_ibpCoeff hm x0 t hb_cd hc_min μ)).mul hv_cd
      exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single μ (1 : ℝ))).contDiff.comp
        (hw_cd.fderiv_right top_enat_coe_add_one_le)).of_le (natCast_le_top_enat_coe j)
    unfold normIBPOp
    rw [iteratedFDeriv_sum (fun μ _ => h_cd_each μ), Finset.sum_apply]
  rw [h_sum_ibp]
  refine (norm_sum_le _ _).trans ?_
  have h4 := Finset.sum_le_sum (fun μ (_ : μ ∈ Finset.univ) => h_each μ)
  simpa [Finset.sum_const, nsmul_eq_mul] using h4

lemma norm_timeModTestFn_mul_spacetimeScale_pow_le {m : ℝ} (hm : 0 < m)
    (u : (Fin 4 → ℝ) → ℂ) (h_sm : ContDiff ℝ (⊤ : ℕ∞) u) (h_supp : HasCompactSupport u)
    {b_K : (Fin 4 → ℝ) → ℝ} (hb_cd : ContDiff ℝ (⊤ : ℕ∞) b_K)
    (hb_bd : ∀ q, 0 ≤ b_K q ∧ b_K q ≤ 1) (hb_one : ∀ q ∈ tsupport u, b_K q = 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (N : ℕ) :
    ∃ C_N : ℝ, 0 ≤ C_N ∧
      ∀ (x : Fin 1 → Fin 4 → ℝ) (t : ℝ),
        (∀ q ∈ tsupport b_K, c₀ ^ 2 ≤ ∑ μ : Fin 4, (normPhaseGrad m (x 0) t μ q) ^ 2) →
        ‖(timeModTestFn m hm u h_sm h_supp t) x‖ * (spacetimeScale (x 0) t) ^ N ≤ C_N := by
  let c_min : ℝ := min (c₀ ^ 2) (1 / 4)
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; positivity
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_ball (0 : Fin 4 → ℝ) |>.mp
    h_supp.isCompact.isBounded
  let R_b : ℝ := max R₀ 1
  have hRb_pos : 0 < R_b := by positivity
  let B : Set (Fin 4 → ℝ) := Metric.closedBall 0 R_b
  have hB_comp : IsCompact B := isCompact_closedBall 0 R_b
  have hB_ne : B.Nonempty := ⟨0, Metric.mem_closedBall_self hRb_pos.le⟩
  have hu_sub_B : tsupport u ⊆ B := fun q hq => by
    have hb := hR₀ hq
    rw [Metric.mem_ball, dist_zero_right] at hb
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hb.le.trans (le_max_left _ _))
  obtain ⟨K_c, hKc_nn, hKc_bd⟩ := exists_uniform_ibpCoeff_deriv_bound hm hb_cd hb_bd hc₀
    (rfl : c_min = min (c₀ ^ 2) (1 / 4)) R_b hRb_pos.le N
  let A_fn : Fin (N + 1) → ℝ := fun j =>
    have hc : Continuous (iteratedFDeriv ℝ j.val u) :=
      h_sm.continuous_iteratedFDeriv (natCast_le_top_enat_coe j.val)
    ‖iteratedFDeriv ℝ j.val u
      ((hB_comp.exists_isMaxOn hB_ne (continuous_norm.comp hc).continuousOn).choose)‖
  let A₀ : ℝ := ∑ j : Fin (N + 1), A_fn j
  have hA₀_nn : 0 ≤ A₀ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu_bd : ∀ j ≤ N, ∀ q ∈ B, ‖iteratedFDeriv ℝ j u q‖ ≤ A₀ := by
    intro j hjN q hq
    have hc : Continuous (iteratedFDeriv ℝ j u) :=
      h_sm.continuous_iteratedFDeriv (natCast_le_top_enat_coe j)
    have h1 : ‖iteratedFDeriv ℝ j u q‖ ≤ A_fn ⟨j, Nat.lt_succ_of_le hjN⟩ :=
      (hB_comp.exists_isMaxOn hB_ne (continuous_norm.comp hc).continuousOn).choose_spec.2 hq
    exact h1.trans (Finset.single_le_sum
      (fun (j' : Fin (N + 1)) _ => (norm_nonneg _ : 0 ≤ A_fn j'))
      (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hjN⟩ : Fin (N + 1))))
  have h_cd_iter : ∀ (n : ℕ) (y0 : Fin 4 → ℝ) (s : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (((normIBPOp m y0 s b_K c_min)^[n]) u) := by
    intro n y0 s
    induction n with
    | zero => exact h_sm
    | succ n' ihn =>
      rw [Function.iterate_succ_apply']
      exact contDiff_normIBPOp hm y0 s hb_cd hc_min_pos ihn
  have h_supp_iter : ∀ (n : ℕ) (y0 : Fin 4 → ℝ) (s : ℝ),
      HasCompactSupport (((normIBPOp m y0 s b_K c_min)^[n]) u) := by
    intro n y0 s
    induction n with
    | zero => exact h_supp
    | succ n' ihn =>
      rw [Function.iterate_succ_apply']
      exact hasCompactSupport_normIBPOp m y0 s b_K c_min ihn
  have h_tsupp_iter : ∀ (n : ℕ) (y0 : Fin 4 → ℝ) (s : ℝ),
      tsupport (((normIBPOp m y0 s b_K c_min)^[n]) u) ⊆ tsupport u := by
    intro n y0 s
    induction n with
    | zero => exact Set.Subset.rfl
    | succ n' ihn =>
      rw [Function.iterate_succ_apply']
      exact (tsupport_normIBPOp_subset m y0 s b_K c_min _).trans ihn
  have h_ind_bd : ∀ k : ℕ, k ≤ N → ∃ A_k : ℝ, 0 ≤ A_k ∧
      ∀ (x0 : Fin 4 → ℝ) (t : ℝ),
        (∀ q ∈ tsupport b_K, c₀ ^ 2 ≤ ∑ μ : Fin 4, (normPhaseGrad m x0 t μ q) ^ 2) →
        ∀ j ≤ N - k, ∀ q ∈ B,
          ‖iteratedFDeriv ℝ j (((normIBPOp m x0 t b_K c_min)^[k]) u) q‖ ≤ A_k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨A₀, hA₀_nn, fun _ _ _ j hj q hq => hu_bd j (by simpa using hj) q hq⟩
    | succ k ih =>
      intro hkN
      obtain ⟨A_k, hAk_nn, hAk_bd⟩ := ih (Nat.le_of_succ_le hkN)
      let M_s : ℕ := N - (k + 1)
      let A_next : ℝ := 4 * (∑ a ∈ Finset.range (M_s + 2), ((M_s + 1).choose a : ℝ) * K_c * A_k)
      refine ⟨A_next, by positivity, fun x0 t h_ns j hj q hq => ?_⟩
      have h_sub_eq : M_s + 1 = N - k := by dsimp [M_s]; omega
      have h_step := norm_iterated_normIBPOp_step hm hb_cd hc_min_pos hKc_nn R_b M_s x0 t
        (fun μ i hi q' hq' => hKc_bd x0 t h_ns μ i
          (by rw [h_sub_eq] at hi; exact hi.trans (Nat.sub_le N k)) q' hq')
        (h_cd_iter k x0 t) hAk_nn
        (fun i hi q' hq' => hAk_bd x0 t h_ns i (by rw [h_sub_eq] at hi; exact hi) q' hq')
      rw [Function.iterate_succ_apply']
      exact h_step j hj q hq
  obtain ⟨A_N, hAN_nn, hAN_bd⟩ := h_ind_bd N le_rfl
  let C_N : ℝ := ((2 * Real.pi)⁻¹ ^ 4) * (A_N * (volume : Measure (Fin 4 → ℝ)).real B)
  refine ⟨C_N, by positivity, fun x t h_ns => ?_⟩
  have h_ibp_iter : ∀ k : ℕ,
      (∫ q : Fin 4 → ℝ, u q * expHrPhase m (x 0) t q) =
        (-Complex.I * ((spacetimeScale (x 0) t)⁻¹ : ℂ)) ^ k *
          ∫ q : Fin 4 → ℝ, (((normIBPOp m (x 0) t b_K c_min)^[k]) u) q *
            expHrPhase m (x 0) t q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, pow_succ]
      have h_one_k : ∀ q ∈ tsupport (((normIBPOp m (x 0) t b_K c_min)^[k]) u), b_K q = 1 :=
        fun q hq => hb_one q (h_tsupp_iter k (x 0) t hq)
      rw [integral_hrPhase_ibp_step hm (x 0) t hb_cd hb_bd hc₀ (c_min := c_min) rfl h_ns
        (h_cd_iter k (x 0) t) (h_supp_iter k (x 0) t) h_one_k]
      rw [Function.iterate_succ_apply']
      ring
  have h_tsupp_N : tsupport (((normIBPOp m (x 0) t b_K c_min)^[N]) u) ⊆ B :=
    (h_tsupp_iter N (x 0) t).trans hu_sub_B
  have h_int_N_le :
      ‖∫ q : Fin 4 → ℝ, (((normIBPOp m (x 0) t b_K c_min)^[N]) u) q *
          expHrPhase m (x 0) t q‖ ≤ A_N * (volume : Measure (Fin 4 → ℝ)).real B := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
      have hnot : q ∉ tsupport (((normIBPOp m (x 0) t b_K c_min)^[N]) u) :=
        fun hm => hq (h_tsupp_N hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]]
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hB_comp.measure_lt_top fun q hq => ?_
    rw [norm_mul, norm_expHrPhase, mul_one]
    simpa [norm_iteratedFDeriv_zero] using hAN_bd (x 0) t h_ns 0 (by simp) q hq
  rw [timeModTestFn_apply, h_ibp_iter N, norm_mul, norm_mul, norm_pow, norm_mul,
    norm_neg, Complex.norm_I, one_mul]
  have hs_pos : 0 < spacetimeScale (x 0) t := spacetimeScale_pos (x 0) t
  have hsc_norm : ‖((spacetimeScale (x 0) t : ℝ) : ℂ)⁻¹‖ = (spacetimeScale (x 0) t)⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
  have hpi_norm : ‖(((2 * Real.pi)⁻¹ ^ 4 : ℝ) : ℂ)‖ = (2 * Real.pi)⁻¹ ^ 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hsc_norm, hpi_norm]
  calc (2 * Real.pi)⁻¹ ^ 4 * (((spacetimeScale (x 0) t)⁻¹) ^ N *
          ‖∫ q : Fin 4 → ℝ, (((normIBPOp m (x 0) t b_K c_min)^[N]) u) q *
            expHrPhase m (x 0) t q‖) *
        spacetimeScale (x 0) t ^ N
      = (2 * Real.pi)⁻¹ ^ 4 *
          ‖∫ q : Fin 4 → ℝ, (((normIBPOp m (x 0) t b_K c_min)^[N]) u) q *
            expHrPhase m (x 0) t q‖ *
          ((spacetimeScale (x 0) t)⁻¹ * spacetimeScale (x 0) t) ^ N := by ring
    _ = (2 * Real.pi)⁻¹ ^ 4 *
          ‖∫ q : Fin 4 → ℝ, (((normIBPOp m (x 0) t b_K c_min)^[N]) u) q *
            expHrPhase m (x 0) t q‖ := by
        rw [inv_mul_cancel₀ hs_pos.ne', one_pow, mul_one]
    _ ≤ (2 * Real.pi)⁻¹ ^ 4 * (A_N * (volume : Measure (Fin 4 → ℝ)).real B) :=
        mul_le_mul_of_nonneg_left h_int_N_le (by positivity)

def velocityFatSet (m : ℝ) (f : SmoothWavepacket) (r : ℝ) : Set (Fin 3 → ℝ) :=
  (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 + p.2) ''
    ((velocitySupport m f) ×ˢ Metric.closedBall (0 : Fin 3 → ℝ) (r / 2))

lemma isCompact_velocityFatSet {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket) (r : ℝ) :
    IsCompact (velocityFatSet m f r) :=
  ((isCompact_velocitySupport hm f).prod (isCompact_closedBall 0 (r / 2))).image
    (continuous_fst.add continuous_snd)

lemma exists_global_iteratedFDeriv_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) (j : ℕ) :
    ∃ B_j : ℝ, 0 ≤ B_j ∧ ∀ x : E, ‖iteratedFDeriv ℝ j g x‖ ≤ B_j := by
  by_cases hne : (tsupport g).Nonempty
  · have hc : Continuous (iteratedFDeriv ℝ j g) :=
      hg_cd.continuous_iteratedFDeriv (natCast_le_top_enat_coe j)
    obtain ⟨x₀, _, hx₀⟩ := hg_supp.isCompact.exists_isMaxOn hne
      (continuous_norm.comp hc).continuousOn
    refine ⟨‖iteratedFDeriv ℝ j g x₀‖, norm_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport g
    · exact hx₀ hx
    · have h_ev : g =ᶠ[𝓝 x] (fun _ => (0 : F)) := notMem_tsupport_iff_eventuallyEq.mp hx
      have h0 : iteratedFDeriv ℝ j g x = 0 := by
        rw [(h_ev.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
        simp
      rw [h0, norm_zero]
      exact norm_nonneg _
  · refine ⟨0, le_rfl, fun x => ?_⟩
    have hx : x ∉ tsupport g := fun h => hne ⟨x, h⟩
    have h_ev : g =ᶠ[𝓝 x] (fun _ => (0 : F)) := notMem_tsupport_iff_eventuallyEq.mp hx
    have h0 : iteratedFDeriv ℝ j g x = 0 := by
      rw [(h_ev.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
      simp
    rw [h0, norm_zero]

lemma exists_uniform_affine_comp_deriv_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g)
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (j : ℕ) :
    ∃ B_j : ℝ, 0 ≤ B_j ∧ ∀ (s : ℝ) (c : F) (x : E),
      |s| ≤ 1 → ‖iteratedFDeriv ℝ j (fun y : E => g ((s • L) y + c)) x‖ ≤ B_j := by
  have h_raw : ∀ i : ℕ, ∃ A_i : ℝ, 0 ≤ A_i ∧ ∀ y : F, ‖iteratedFDeriv ℝ i g y‖ ≤ A_i :=
    fun i => exists_global_iteratedFDeriv_bound hg_cd hg_supp i
  choose A hA_nn hA_le using h_raw
  let C_g : ℝ := ∑ i : Fin (j + 1), A i.val
  have hCg_nn : 0 ≤ C_g := Finset.sum_nonneg fun i _ => hA_nn i.val
  let B_j : ℝ := (Nat.factorial j : ℝ) * C_g
  refine ⟨B_j, mul_nonneg (Nat.cast_nonneg _) hCg_nn, fun s c x hs => ?_⟩
  let T : E →L[ℝ] F := s • L
  let h : E → F := fun y => T y + c
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := T.contDiff.add contDiff_const
  have hh_fderiv : fderiv ℝ h = fun _ => T := by
    ext y v
    have hd0 := (T.hasFDerivAt (x := y)).add (hasFDerivAt_const c y)
    have h_fn : h = (⇑T + fun _ => c) := rfl
    rw [h_fn, (hd0.congr_fderiv (add_zero T)).fderiv]
  have h_comp := norm_iteratedFDeriv_comp_le hg_cd hh_cd (natCast_le_top_enat_coe j) x
    (fun i hi => by
      have hi1 := hA_le i (h x)
      exact hi1.trans (Finset.single_le_sum (fun (r : Fin (j + 1)) _ => hA_nn r.val)
        (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (j + 1)))))
    (fun i hi1 _ => by
      rw [one_pow]
      rcases i with _ | _ | r
      · omega
      · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero, hh_fderiv]
        calc ‖T‖ = |s| * ‖L‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * 1 := mul_le_mul hs hL (norm_nonneg _) zero_le_one
          _ = 1 := mul_one _
      · change ‖iteratedFDeriv ℝ ((r + 1) + 1) h x‖ ≤ 1
        rw [← norm_iteratedFDeriv_fderiv, hh_fderiv, iteratedFDeriv_const_succ, norm_zero]
        exact zero_le_one)
  refine h_comp.trans ?_
  rw [one_pow, mul_one]

def velSetCutoff (m : ℝ) (f : SmoothWavepacket) {hm : 0 < m} (r : ℝ) (hr : 0 < r) :
    (Fin 3 → ℝ) → ℝ :=
  (exists_smoothCutoff_compact_nhd (velocityFatSet m f r) (isCompact_velocityFatSet hm f r)
    (by positivity : 0 < r / 2)).choose

lemma contDiff_velSetCutoff {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (velSetCutoff m f (hm := hm) r hr) :=
  (exists_smoothCutoff_compact_nhd (velocityFatSet m f r) (isCompact_velocityFatSet hm f r)
    (by positivity : 0 < r / 2)).choose_spec.1

lemma hasCompactSupport_velSetCutoff {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (velSetCutoff m f (hm := hm) r hr) :=
  (exists_smoothCutoff_compact_nhd (velocityFatSet m f r) (isCompact_velocityFatSet hm f r)
    (by positivity : 0 < r / 2)).choose_spec.2.1

lemma velSetCutoff_bounds {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) (w : Fin 3 → ℝ) :
    0 ≤ velSetCutoff m f (hm := hm) r hr w ∧ velSetCutoff m f (hm := hm) r hr w ≤ 1 :=
  (exists_smoothCutoff_compact_nhd (velocityFatSet m f r) (isCompact_velocityFatSet hm f r)
    (by positivity : 0 < r / 2)).choose_spec.2.2.1 w

lemma velSetCutoff_eq_one_of_dist {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) {w v : Fin 3 → ℝ} (hv : v ∈ velocitySupport m f)
    (hw : ‖w - v‖ ≤ r / 2) :
    velSetCutoff m f (hm := hm) r hr w = 1 := by
  have hw_fat : w ∈ velocityFatSet m f r := by
    refine ⟨(v, w - v), ⟨hv, ?_⟩, by simp⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw
  exact (exists_smoothCutoff_compact_nhd (velocityFatSet m f r) (isCompact_velocityFatSet hm f r)
    (by positivity : 0 < r / 2)).choose_spec.2.2.2.1 w hw_fat

lemma tsupport_velSetCutoff_subset {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) {w : Fin 3 → ℝ} (hw : w ∈ tsupport (velSetCutoff m f (hm := hm) r hr)) :
    ∃ v ∈ velocitySupport m f, ‖w - v‖ ≤ 5 * r / 6 := by
  have hspec := (exists_smoothCutoff_compact_nhd (velocityFatSet m f r)
    (isCompact_velocityFatSet hm f r) (by positivity : 0 < r / 2)).choose_spec.2.2.2.2 w hw
  rcases hspec with ⟨c, hc_fat, hc_dist⟩
  rcases hc_fat with ⟨⟨v, u⟩, ⟨hv, hu⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  rw [dist_eq_norm] at hc_dist
  refine ⟨v, hv, ?_⟩
  calc ‖w - v‖ = ‖(w - (v + u)) + u‖ := by congr 1; abel
    _ ≤ ‖w - (v + u)‖ + ‖u‖ := norm_add_le _ _
    _ ≤ 2 * (r / 2) / 3 + r / 2 := add_le_add hc_dist hu
    _ = 5 * r / 6 := by ring

def timeWindowBump (r : ℝ) (hr : 0 < r) : ℝ → ℝ :=
  ({ rIn := r / 2, rOut := r, rIn_pos := by positivity, rIn_lt_rOut := by linarith } :
    ContDiffBump (0 : ℝ))

lemma contDiff_timeWindowBump (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (timeWindowBump r hr) :=
  ({ rIn := r / 2, rOut := r, rIn_pos := by positivity, rIn_lt_rOut := by linarith } :
    ContDiffBump (0 : ℝ)).contDiff

lemma hasCompactSupport_timeWindowBump (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (timeWindowBump r hr) :=
  ({ rIn := r / 2, rOut := r, rIn_pos := by positivity, rIn_lt_rOut := by linarith } :
    ContDiffBump (0 : ℝ)).hasCompactSupport

lemma timeWindowBump_eq_one_of_le (r : ℝ) (hr : 0 < r) {s : ℝ} (hs : |s| ≤ r / 2) :
    timeWindowBump r hr s = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hmem : s ∈ Metric.closedBall (0 : ℝ) b.rIn := by
    simpa [b, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hs
  exact b.one_of_mem_closedBall hmem

lemma tsupport_timeWindowBump_subset (r : ℝ) (hr : 0 < r) {s : ℝ}
    (hs : s ∈ tsupport (timeWindowBump r hr)) : |s| ≤ r := by
  by_contra hnot
  rw [not_le] at hnot
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  have h_ev : timeWindowBump r hr =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hnot] with u hu
    refine b.zero_of_le_dist ?_
    simpa [b, dist_zero_right, Real.norm_eq_abs] using hu.le
  exact notMem_tsupport_iff_eventuallyEq.mpr h_ev hs

def signedInvScale (t : ℝ) : ℝ :=
  if |t| < 1 then 1 else t⁻¹

lemma abs_signedInvScale_le_one (t : ℝ) : |signedInvScale t| ≤ 1 := by
  unfold signedInvScale
  split_ifs with h
  · simp
  · have ht1 : 1 ≤ |t| := not_lt.mp h
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ ht1

lemma signedInvScale_ne_zero (t : ℝ) : signedInvScale t ≠ 0 := by
  unfold signedInvScale
  split_ifs with h
  · exact one_ne_zero
  · have ht : |t| ≠ 0 := by linarith [not_lt.mp h]
    exact inv_ne_zero (abs_ne_zero.mp ht)

def invTimeScale (t : ℝ) : ℝ :=
  (max |t| 1)⁻¹

lemma invTimeScale_pos (t : ℝ) : 0 < invTimeScale t := by
  unfold invTimeScale
  have : 1 ≤ max |t| 1 := le_max_right _ _
  positivity

lemma invTimeScale_le_one (t : ℝ) : invTimeScale t ≤ 1 := by
  unfold invTimeScale
  exact inv_le_one_of_one_le₀ (le_max_right _ _)

def timeCoordCLM : (Fin 1 → Fin 4 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => Fin 4 → ℝ) 0)

@[simp]
lemma timeCoordCLM_apply (x : Fin 1 → Fin 4 → ℝ) :
    timeCoordCLM x = x 0 0 := rfl

lemma norm_timeCoordCLM_le_one : ‖timeCoordCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [timeCoordCLM_apply, Real.norm_eq_abs, one_mul]
  exact (Real.norm_eq_abs (x 0 0) ▸ norm_le_pi_norm (x 0) 0).trans (norm_le_pi_norm x 0)

def spatialCoordCLM : (Fin 1 → Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin 3 =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j.succ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => Fin 4 → ℝ) 0)

@[simp]
lemma spatialCoordCLM_apply (x : Fin 1 → Fin 4 → ℝ) :
    spatialCoordCLM x = spatialPart (x 0) := rfl

lemma norm_spatialCoordCLM_le_one : ‖spatialCoordCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, spatialCoordCLM_apply, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro j
  exact (norm_le_pi_norm (x 0) j.succ).trans (norm_le_pi_norm x 0)

def velocityConeCutoff (m : ℝ) (hm : 0 < m) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r)
    (t : ℝ) (x : Fin 1 → Fin 4 → ℝ) : ℝ :=
  timeWindowBump r hr (invTimeScale t * (timeCoordCLM x - t)) *
    velSetCutoff m f (hm := hm) r hr (signedInvScale t • spatialCoordCLM x)

lemma contDiff_velocityConeCutoff {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (velocityConeCutoff m hm f r hr t) := by
  unfold velocityConeCutoff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 1 → Fin 4 → ℝ =>
      timeWindowBump r hr (invTimeScale t * (timeCoordCLM x - t))) :=
    (contDiff_timeWindowBump r hr).comp
      (contDiff_const.mul (timeCoordCLM.contDiff.sub contDiff_const))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 1 → Fin 4 → ℝ =>
      velSetCutoff m f (hm := hm) r hr (signedInvScale t • spatialCoordCLM x)) :=
    (contDiff_velSetCutoff hm f r hr).comp
      (ContDiff.const_smul (signedInvScale t) spatialCoordCLM.contDiff)
  exact h1.mul h2

lemma tsupport_velocityConeCutoff_bounds {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) (t : ℝ) {x : Fin 1 → Fin 4 → ℝ}
    (hx : x ∈ tsupport (velocityConeCutoff m hm f r hr t)) :
    |invTimeScale t * (x 0 0 - t)| ≤ r ∧
      ∃ v ∈ velocitySupport m f, ‖signedInvScale t • spatialPart (x 0) - v‖ ≤ 5 * r / 6 := by
  have h_sub1 : tsupport (velocityConeCutoff m hm f r hr t) ⊆
      tsupport (fun y : Fin 1 → Fin 4 → ℝ =>
        timeWindowBump r hr (invTimeScale t * (timeCoordCLM y - t))) := by
    refine closure_minimal ?_ isClosed_closure
    intro y hy
    rw [Function.mem_support] at hy
    refine subset_tsupport _ (Function.mem_support.mpr ?_)
    intro h0
    exact hy (by unfold velocityConeCutoff; rw [h0, zero_mul])
  have h_sub2 : tsupport (velocityConeCutoff m hm f r hr t) ⊆
      tsupport (fun y : Fin 1 → Fin 4 → ℝ =>
        velSetCutoff m f (hm := hm) r hr (signedInvScale t • spatialCoordCLM y)) := by
    refine closure_minimal ?_ isClosed_closure
    intro y hy
    rw [Function.mem_support] at hy
    refine subset_tsupport _ (Function.mem_support.mpr ?_)
    intro h0
    exact hy (by unfold velocityConeCutoff; rw [h0, mul_zero])
  have h1 : (fun y : Fin 1 → Fin 4 → ℝ => invTimeScale t * (timeCoordCLM y - t)) x ∈
      tsupport (timeWindowBump r hr) :=
    tsupport_comp_subset_preimage (timeWindowBump r hr)
      (continuous_const.mul (timeCoordCLM.continuous.sub continuous_const)) (h_sub1 hx)
  have h2 : (fun y : Fin 1 → Fin 4 → ℝ => signedInvScale t • spatialCoordCLM y) x ∈
      tsupport (velSetCutoff m f (hm := hm) r hr) :=
    tsupport_comp_subset_preimage (velSetCutoff m f (hm := hm) r hr)
      (spatialCoordCLM.continuous.const_smul (signedInvScale t)) (h_sub2 hx)
  exact ⟨tsupport_timeWindowBump_subset r hr h1, tsupport_velSetCutoff_subset hm f r hr h2⟩

lemma hasCompactSupport_velocityConeCutoff {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    HasCompactSupport (velocityConeCutoff m hm f r hr t) := by
  let R_c : ℝ := max (|t| + r * max |t| 1) (max |t| 1 * (1 + r))
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Fin 1 → Fin 4 → ℝ) R_c) fun x hx => ?_
  obtain ⟨ht_bd, v, hv, hv_bd⟩ :=
    tsupport_velocityConeCutoff_bounds hm f r hr t (subset_tsupport _ hx)
  have h_max_pos : 0 < max |t| 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx0_bd : |x 0 0| ≤ |t| + r * max |t| 1 := by
    have hinv : invTimeScale t * |x 0 0 - t| ≤ r := by
      rwa [invTimeScale, abs_mul, abs_inv, abs_of_pos h_max_pos] at ht_bd
    have hdiff : |x 0 0 - t| ≤ r * max |t| 1 := by
      have hm1 := mul_le_mul_of_nonneg_left hinv h_max_pos.le
      dsimp only [invTimeScale] at hm1
      rw [← mul_assoc, mul_inv_cancel₀ h_max_pos.ne', one_mul] at hm1
      linarith
    have htri : |x 0 0| ≤ |x 0 0 - t| + |t| := by
      simpa using abs_add_le (x 0 0 - t) t
    linarith
  have hxsp_bd : ‖spatialPart (x 0)‖ ≤ max |t| 1 * (1 + r) := by
    obtain ⟨vmax, _, hvmax_lt, hv_norm⟩ := exists_velocitySupport_norm_bound hm f
    have hv_le : ‖v‖ ≤ 1 := (hv_norm v hv).trans hvmax_lt.le
    have h_sv : ‖signedInvScale t • spatialPart (x 0)‖ ≤ 1 + r := by
      calc ‖signedInvScale t • spatialPart (x 0)‖
          = ‖(signedInvScale t • spatialPart (x 0) - v) + v‖ := by congr 1; abel
        _ ≤ ‖signedInvScale t • spatialPart (x 0) - v‖ + ‖v‖ := norm_add_le _ _
        _ ≤ 5 * r / 6 + 1 := add_le_add hv_bd hv_le
        _ ≤ 1 + r := by linarith
    have hs_nz := signedInvScale_ne_zero t
    have h_eq : spatialPart (x 0) =
        (signedInvScale t)⁻¹ • (signedInvScale t • spatialPart (x 0)) := by
      rw [smul_smul, inv_mul_cancel₀ hs_nz, one_smul]
    rw [h_eq, norm_smul, Real.norm_eq_abs]
    have h_inv_le : |(signedInvScale t)⁻¹| ≤ max |t| 1 := by
      unfold signedInvScale
      split_ifs with ht
      · simp
      · simp only [inv_inv, le_max_left]
    exact mul_le_mul h_inv_le h_sv (norm_nonneg _) h_max_pos.le
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ R_c)]
  intro i
  rw [Subsingleton.elim i 0, pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ R_c)]
  intro μ
  fin_cases μ
  · exact (Real.norm_eq_abs (x 0 0)).symm ▸ hx0_bd.trans (le_max_left _ _)
  · exact (norm_le_pi_norm (spatialPart (x 0)) 0).trans (hxsp_bd.trans (le_max_right _ _))
  · exact (norm_le_pi_norm (spatialPart (x 0)) 1).trans (hxsp_bd.trans (le_max_right _ _))
  · exact (norm_le_pi_norm (spatialPart (x 0)) 2).trans (hxsp_bd.trans (le_max_right _ _))

lemma tsupport_velocityConeCutoff_large_time {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : 1 ≤ |t|) {x : Fin 1 → Fin 4 → ℝ}
    (hx : x ∈ tsupport (velocityConeCutoff m hm f r hr t)) :
    |x 0 0 - t| ≤ r * |t| ∧
      ∃ v ∈ velocitySupport m f, ‖spatialPart (x 0) - t • v‖ ≤ r * |t| := by
  obtain ⟨ht_bd, v, hv, hv_bd⟩ := tsupport_velocityConeCutoff_bounds hm f r hr t hx
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have hmax_eq : max |t| 1 = |t| := max_eq_left ht
  have ht1 : |x 0 0 - t| ≤ r * |t| := by
    rw [invTimeScale, hmax_eq, abs_mul, abs_inv, abs_of_pos ht_pos] at ht_bd
    have h1 := mul_le_mul_of_nonneg_left ht_bd ht_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at h1
    linarith
  have hs_eq : signedInvScale t = t⁻¹ := ite_eq_right (not_lt.mpr ht)
  have ht_nz : t ≠ 0 := abs_pos.mp ht_pos
  have hsp : ‖spatialPart (x 0) - t • v‖ ≤ r * |t| := by
    have h_id : spatialPart (x 0) - t • v = t • (signedInvScale t • spatialPart (x 0) - v) := by
      rw [smul_sub, smul_smul, hs_eq, mul_inv_cancel₀ ht_nz, one_smul]
    rw [h_id, norm_smul, Real.norm_eq_abs]
    have h2 := mul_le_mul_of_nonneg_left hv_bd ht_pos.le
    calc |t| * ‖signedInvScale t • spatialPart (x 0) - v‖ ≤ |t| * (5 * r / 6) := h2
      _ ≤ r * |t| := by nlinarith [ht_pos]
  exact ⟨ht1, v, hv, hsp⟩

lemma velocityConeCutoff_eventually_one_interior {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : 1 ≤ |t|) {x : Fin 1 → Fin 4 → ℝ}
    (hxt : |x 0 0 - t| < (r / 4) * |t|)
    (hxsp : ∃ v ∈ velocitySupport m f, ‖spatialPart (x 0) - t • v‖ < (r / 4) * |t|) :
    velocityConeCutoff m hm f r hr t =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
  rcases hxsp with ⟨v, hv, hxv⟩
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have ht_nz : t ≠ 0 := abs_pos.mp ht_pos
  have hs_eq : signedInvScale t = t⁻¹ := ite_eq_right (not_lt.mpr ht)
  have hmax_eq : max |t| 1 = |t| := max_eq_left ht
  let U1 : Set (Fin 1 → Fin 4 → ℝ) :=
    { y : Fin 1 → Fin 4 → ℝ | |invTimeScale t * (timeCoordCLM y - t)| < r / 2 }
  let U2 : Set (Fin 1 → Fin 4 → ℝ) :=
    { y : Fin 1 → Fin 4 → ℝ | ‖signedInvScale t • spatialCoordCLM y - v‖ < r / 2 }
  have hf1_open : IsOpen U1 := isOpen_lt
    (continuous_abs.comp (continuous_const.mul (timeCoordCLM.continuous.sub continuous_const)))
    continuous_const
  have hf2_open : IsOpen U2 := isOpen_lt
    (continuous_norm.comp
      ((spatialCoordCLM.continuous.const_smul (signedInvScale t)).sub continuous_const))
    continuous_const
  have hx1 : x ∈ U1 := by
    simp only [U1, Set.mem_ofPred_eq, timeCoordCLM_apply, invTimeScale, hmax_eq, abs_mul, abs_inv,
      abs_of_pos ht_pos]
    calc |t|⁻¹ * |x 0 0 - t| < |t|⁻¹ * ((r / 4) * |t|) :=
          mul_lt_mul_of_pos_left hxt (inv_pos.mpr ht_pos)
      _ = r / 4 := by field_simp [ht_pos.ne']
      _ < r / 2 := by linarith
  have hx2 : x ∈ U2 := by
    simp only [U2, Set.mem_ofPred_eq, spatialCoordCLM_apply]
    have h_id : signedInvScale t • spatialPart (x 0) - v =
        t⁻¹ • (spatialPart (x 0) - t • v) := by
      rw [smul_sub, hs_eq, smul_smul, inv_mul_cancel₀ ht_nz, one_smul]
    rw [h_id, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |t|⁻¹ * ‖spatialPart (x 0) - t • v‖ < |t|⁻¹ * ((r / 4) * |t|) :=
          mul_lt_mul_of_pos_left hxv (inv_pos.mpr ht_pos)
      _ = r / 4 := by field_simp [ht_pos.ne']
      _ < r / 2 := by linarith
  filter_upwards [hf1_open.mem_nhds hx1, hf2_open.mem_nhds hx2] with y hy1 hy2
  have hy1' : |invTimeScale t * (timeCoordCLM y - t)| ≤ r / 2 := le_of_lt hy1
  have hy2' : ‖signedInvScale t • spatialCoordCLM y - v‖ ≤ r / 2 := le_of_lt hy2
  unfold velocityConeCutoff
  rw [timeWindowBump_eq_one_of_le r hr hy1', velSetCutoff_eq_one_of_dist hm f r hr hv hy2',
    mul_one]

lemma exists_uniform_velocityConeCutoff_deriv_bound {m : ℝ} (hm : 0 < m)
    (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (j : ℕ) :
    ∃ B_j : ℝ, 0 ≤ B_j ∧ ∀ (t : ℝ) (x : Fin 1 → Fin 4 → ℝ),
      ‖iteratedFDeriv ℝ j (fun y : Fin 1 → Fin 4 → ℝ =>
        (velocityConeCutoff m hm f r hr t y : ℂ)) x‖ ≤ B_j := by
  have h1_bd : ∀ i : ℕ, ∃ A_i : ℝ, 0 ≤ A_i ∧ ∀ (t : ℝ) (x : Fin 1 → Fin 4 → ℝ),
      ‖iteratedFDeriv ℝ i (fun y : Fin 1 → Fin 4 → ℝ =>
        timeWindowBump r hr (invTimeScale t * (timeCoordCLM y - t))) x‖ ≤ A_i := by
    intro i
    obtain ⟨A_i, hAi_nn, hAi⟩ := exists_uniform_affine_comp_deriv_bound
      (contDiff_timeWindowBump r hr) (hasCompactSupport_timeWindowBump r hr)
      timeCoordCLM norm_timeCoordCLM_le_one i
    refine ⟨A_i, hAi_nn, fun t x => ?_⟩
    have h_abs : |invTimeScale t| ≤ 1 := by
      rw [abs_of_pos (invTimeScale_pos t)]
      exact invTimeScale_le_one t
    have h_eq : (fun y : Fin 1 → Fin 4 → ℝ =>
          timeWindowBump r hr (invTimeScale t * (timeCoordCLM y - t))) =
        fun y => timeWindowBump r hr
          ((invTimeScale t • timeCoordCLM) y + -(invTimeScale t * t)) := by
      ext y
      simp only [_root_.smul_apply, smul_eq_mul]
      ring_nf
    rw [h_eq]
    exact hAi (invTimeScale t) (-(invTimeScale t * t)) x h_abs
  have h2_bd : ∀ i : ℕ, ∃ C_i : ℝ, 0 ≤ C_i ∧ ∀ (t : ℝ) (x : Fin 1 → Fin 4 → ℝ),
      ‖iteratedFDeriv ℝ i (fun y : Fin 1 → Fin 4 → ℝ =>
        velSetCutoff m f (hm := hm) r hr (signedInvScale t • spatialCoordCLM y)) x‖ ≤ C_i := by
    intro i
    obtain ⟨C_i, hCi_nn, hCi⟩ := exists_uniform_affine_comp_deriv_bound
      (contDiff_velSetCutoff hm f r hr) (hasCompactSupport_velSetCutoff hm f r hr)
      spatialCoordCLM norm_spatialCoordCLM_le_one i
    refine ⟨C_i, hCi_nn, fun t x => ?_⟩
    have h_eq : (fun y : Fin 1 → Fin 4 → ℝ =>
          velSetCutoff m f (hm := hm) r hr (signedInvScale t • spatialCoordCLM y)) =
        fun y => velSetCutoff m f (hm := hm) r hr ((signedInvScale t • spatialCoordCLM) y + 0) := by
      ext y
      simp
    rw [h_eq]
    exact hCi (signedInvScale t) 0 x (abs_signedInvScale_le_one t)
  choose A hA_nn hA_le using h1_bd
  choose C hC_nn hC_le using h2_bd
  let B_j : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A i * C (j - i)
  have hBj_nn : 0 ≤ B_j := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA_nn i)) (hC_nn (j - i))
  refine ⟨B_j, hBj_nn, fun t x => ?_⟩
  have h1_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 1 → Fin 4 → ℝ =>
      timeWindowBump r hr (invTimeScale t * (timeCoordCLM y - t))) :=
    (contDiff_timeWindowBump r hr).comp
      (contDiff_const.mul (timeCoordCLM.contDiff.sub contDiff_const))
  have h2_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 1 → Fin 4 → ℝ =>
      velSetCutoff m f (hm := hm) r hr (signedInvScale t • spatialCoordCLM y)) :=
    (contDiff_velSetCutoff hm f r hr).comp
      (ContDiff.const_smul (signedInvScale t) spatialCoordCLM.contDiff)
  have h_re : ‖iteratedFDeriv ℝ j (velocityConeCutoff m hm f r hr t) x‖ ≤ B_j := by
    have h_un : velocityConeCutoff m hm f r hr t = fun y =>
        timeWindowBump r hr (invTimeScale t * (timeCoordCLM y - t)) *
          velSetCutoff m f (hm := hm) r hr (signedInvScale t • spatialCoordCLM y) := rfl
    rw [h_un]
    refine (norm_iteratedFDeriv_mul_le h1_cd h2_cd x (natCast_le_top_enat_coe j)).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA_le i t x) (Nat.cast_nonneg _))
      (hC_le (j - i) t x) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA_nn i))
  have h_ofReal := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
    ((contDiff_velocityConeCutoff hm f r hr t).of_le (natCast_le_top_enat_coe j)).contDiffAt
    le_rfl (x := x)
  have h_clm_le : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simp [Complex.norm_real]
  calc ‖iteratedFDeriv ℝ j (fun y : Fin 1 → Fin 4 → ℝ =>
          (velocityConeCutoff m hm f r hr t y : ℂ)) x‖
      ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ j (velocityConeCutoff m hm f r hr t) x‖ :=
        h_ofReal
    _ ≤ 1 * B_j := mul_le_mul h_clm_le h_re (norm_nonneg _) zero_le_one
    _ = B_j := one_mul _

lemma norm_mulBounded_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : E → ℂ} (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (B : ℕ → ℝ) (hB_nn : ∀ j, 0 ≤ B j) (hB_bd : ∀ j (x : E), ‖iteratedFDeriv ℝ j χ x‖ ≤ B j)
    (g : SchwartzMap E ℂ) (l k : ℕ) (x : E) :
    ‖x‖ ^ l * ‖iteratedFDeriv ℝ k (fun y : E => χ y * g y) x‖ ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j * SchwartzMap.seminorm ℝ l (k - j) g := by
  have hm := norm_iteratedFDeriv_mul_le (hχ_cd.of_le (natCast_le_top_enat_coe k))
    ((g.smooth (⊤ : ℕ∞)).of_le (natCast_le_top_enat_coe k)) x le_rfl
  calc ‖x‖ ^ l * ‖iteratedFDeriv ℝ k (fun y : E => χ y * g y) x‖
      ≤ ‖x‖ ^ l * ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ x‖ *
            ‖iteratedFDeriv ℝ (k - j) (g : E → ℂ) x‖ :=
        mul_le_mul_of_nonneg_left hm (pow_nonneg (norm_nonneg _) l)
    _ = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ x‖ *
          (‖x‖ ^ l * ‖iteratedFDeriv ℝ (k - j) (g : E → ℂ) x‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j *
          SchwartzMap.seminorm ℝ l (k - j) g := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := mul_le_mul_of_nonneg_left (hB_bd j x) (Nat.cast_nonneg (k.choose j))
        have h2 := g.le_seminorm ℝ l (k - j) x
        exact mul_le_mul h1 h2 (mul_nonneg (pow_nonneg (norm_nonneg _) l) (norm_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (hB_nn j))

def mulBoundedCutoffSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → ℂ) (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (B : ℕ → ℝ) (hB_nn : ∀ j, 0 ≤ B j) (hB_bd : ∀ j (x : E), ‖iteratedFDeriv ℝ j χ x‖ ≤ B j)
    (g : SchwartzMap E ℂ) : SchwartzMap E ℂ where
  toFun x := χ x * g x
  smooth' := hχ_cd.mul (g.smooth (⊤ : ℕ∞))
  decay' l k :=
    ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j * SchwartzMap.seminorm ℝ l (k - j) g,
      fun x => norm_mulBounded_le hχ_cd B hB_nn hB_bd g l k x⟩

@[simp]
lemma mulBoundedCutoffSchwartz_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → ℂ) (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (B : ℕ → ℝ) (hB_nn : ∀ j, 0 ≤ B j) (hB_bd : ∀ j (x : E), ‖iteratedFDeriv ℝ j χ x‖ ≤ B j)
    (g : SchwartzMap E ℂ) (x : E) :
    mulBoundedCutoffSchwartz χ hχ_cd B hB_nn hB_bd g x = χ x * g x := rfl

lemma seminorm_mulBoundedCutoffSchwartz_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E → ℂ) (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ)
    (B : ℕ → ℝ) (hB_nn : ∀ j, 0 ≤ B j) (hB_bd : ∀ j (x : E), ‖iteratedFDeriv ℝ j χ x‖ ≤ B j)
    (g : SchwartzMap E ℂ) (l k : ℕ) :
    SchwartzMap.seminorm ℝ l k (mulBoundedCutoffSchwartz χ hχ_cd B hB_nn hB_bd g) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j * SchwartzMap.seminorm ℝ l (k - j) g := by
  refine SchwartzMap.seminorm_le_bound ℝ l k _ ?_ fun x =>
    norm_mulBounded_le hχ_cd B hB_nn hB_bd g l k x
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn j)) (apply_nonneg _ _)

def coneDerivBoundFn (m : ℝ) (hm : 0 < m) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r)
    (j : ℕ) : ℝ :=
  (exists_uniform_velocityConeCutoff_deriv_bound hm f r hr j).choose

lemma coneDerivBoundFn_nonneg {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) (j : ℕ) : 0 ≤ coneDerivBoundFn m hm f r hr j :=
  (exists_uniform_velocityConeCutoff_deriv_bound hm f r hr j).choose_spec.1

lemma coneDerivBoundFn_spec {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) (j : ℕ) (t : ℝ) (x : Fin 1 → Fin 4 → ℝ) :
    ‖iteratedFDeriv ℝ j (fun y : Fin 1 → Fin 4 → ℝ =>
      (velocityConeCutoff m hm f r hr t y : ℂ)) x‖ ≤ coneDerivBoundFn m hm f r hr j :=
  (exists_uniform_velocityConeCutoff_deriv_bound hm f r hr j).choose_spec.2 t x

def timeModCoreTestFn (m : ℝ) (hm : 0 < m) (f : SmoothWavepacket)
    (u : (Fin 4 → ℝ) → ℂ) (h_sm : ContDiff ℝ (⊤ : ℕ∞) u) (h_supp : HasCompactSupport u)
    (r : ℝ) (hr : 0 < r) (t : ℝ) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  mulBoundedCutoffSchwartz
    (fun y => (velocityConeCutoff m hm f r hr t y : ℂ))
    (show ContDiff ℝ (⊤ : ℕ∞) (fun y => (velocityConeCutoff m hm f r hr t y : ℂ)) from
      Complex.ofRealCLM.contDiff.comp (contDiff_velocityConeCutoff hm f r hr t))
    (coneDerivBoundFn m hm f r hr)
    (coneDerivBoundFn_nonneg hm f r hr)
    (fun j x => coneDerivBoundFn_spec hm f r hr j t x)
    (timeModTestFn m hm u h_sm h_supp t)

def timeModTailTestFn (m : ℝ) (hm : 0 < m) (f : SmoothWavepacket)
    (u : (Fin 4 → ℝ) → ℂ) (h_sm : ContDiff ℝ (⊤ : ℕ∞) u) (h_supp : HasCompactSupport u)
    (r : ℝ) (hr : 0 < r) (t : ℝ) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  timeModTestFn m hm u h_sm h_supp t - timeModCoreTestFn m hm f u h_sm h_supp r hr t

def haagRuelleCoreTestFn (m M : ℝ) (hm : 0 < m) (hM : m < M) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) (t : ℝ) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  timeModCoreTestFn m hm f (haagRuelleBaseAmp m M hm hM f)
    (contDiff_haagRuelleBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleBaseAmp m M hm hM f) r hr t

def haagRuelleTailTestFn (m M : ℝ) (hm : 0 < m) (hM : m < M) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) (t : ℝ) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  timeModTailTestFn m hm f (haagRuelleBaseAmp m M hm hM f)
    (contDiff_haagRuelleBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleBaseAmp m M hm hM f) r hr t

def haagRuelleDerivCoreTestFn (m M : ℝ) (hm : 0 < m) (hM : m < M) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) (t : ℝ) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  timeModCoreTestFn m hm f (haagRuelleDerivBaseAmp m M hm hM f)
    (contDiff_haagRuelleDerivBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleDerivBaseAmp m M hm hM f) r hr t

def haagRuelleDerivTailTestFn (m M : ℝ) (hm : 0 < m) (hM : m < M) (f : SmoothWavepacket)
    (r : ℝ) (hr : 0 < r) (t : ℝ) : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ :=
  timeModTailTestFn m hm f (haagRuelleDerivBaseAmp m M hm hM f)
    (contDiff_haagRuelleDerivBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleDerivBaseAmp m M hm hM f) r hr t

lemma haagRuelleTestFn_eq_core_add_tail (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    haagRuelleTestFn m M hm hM f t =
      haagRuelleCoreTestFn m M hm hM f r hr t +
        haagRuelleTailTestFn m M hm hM f r hr t := by
  unfold haagRuelleTailTestFn timeModTailTestFn haagRuelleCoreTestFn haagRuelleTestFn
  abel

lemma haagRuelleDerivTestFn_eq_core_add_tail (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    haagRuelleDerivTestFn m M hm hM f t =
      haagRuelleDerivCoreTestFn m M hm hM f r hr t +
        haagRuelleDerivTailTestFn m M hm hM f r hr t := by
  unfold haagRuelleDerivTailTestFn timeModTailTestFn haagRuelleDerivCoreTestFn haagRuelleDerivTestFn
  abel

lemma tsupport_timeModCoreTestFn_subset {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (u : (Fin 4 → ℝ) → ℂ) (h_sm : ContDiff ℝ (⊤ : ℕ∞) u) (h_supp : HasCompactSupport u)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    tsupport ((timeModCoreTestFn m hm f u h_sm h_supp r hr t : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
        (Fin 1 → Fin 4 → ℝ) → ℂ) ⊆
      tsupport (velocityConeCutoff m hm f r hr t) := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  rw [Function.mem_support] at hx
  refine subset_tsupport _ (Function.mem_support.mpr ?_)
  intro h0
  exact hx (by
    rw [timeModCoreTestFn, mulBoundedCutoffSchwartz_apply, h0, Complex.ofReal_zero, zero_mul])

lemma hasCompactSupport_timeModCoreTestFn {m : ℝ} (hm : 0 < m) (f : SmoothWavepacket)
    (u : (Fin 4 → ℝ) → ℂ) (h_sm : ContDiff ℝ (⊤ : ℕ∞) u) (h_supp : HasCompactSupport u)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    HasCompactSupport (timeModCoreTestFn m hm f u h_sm h_supp r hr t :
      (Fin 1 → Fin 4 → ℝ) → ℂ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hasCompactSupport_velocityConeCutoff hm f r hr t).isCompact ?_
  exact (subset_tsupport _).trans (tsupport_timeModCoreTestFn_subset hm f u h_sm h_supp r hr t)

lemma hasCompactSupport_haagRuelleCoreTestFn (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    HasCompactSupport (haagRuelleCoreTestFn m M hm hM f r hr t : (Fin 1 → Fin 4 → ℝ) → ℂ) :=
  hasCompactSupport_timeModCoreTestFn hm f _ _ _ r hr t

lemma hasCompactSupport_haagRuelleDerivCoreTestFn (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    HasCompactSupport (haagRuelleDerivCoreTestFn m M hm hM f r hr t :
      (Fin 1 → Fin 4 → ℝ) → ℂ) :=
  hasCompactSupport_timeModCoreTestFn hm f _ _ _ r hr t

lemma schwartzSeminorm_timeModMomSchwartz_poly_growth {m : ℝ} (hm : 0 < m)
    (base : (Fin 4 → ℝ) → ℂ) (h_sm : ContDiff ℝ (⊤ : ℕ∞) base) (h_supp : HasCompactSupport base)
    (l k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l k (timeModMomSchwartz m hm base h_sm h_supp t) ≤
        C * (1 + |t|) ^ k := by
  let K_p : Set (Fin 1 → Fin 4 → ℝ) := momNegArgCLE.symm '' tsupport base
  have hK_comp : IsCompact K_p := h_supp.isCompact.image momNegArgCLE.symm.continuous
  obtain ⟨R_m, hRm_sub⟩ := Metric.isBounded_iff_subset_ball (0 : Fin 1 → Fin 4 → ℝ) |>.mp
    hK_comp.isBounded
  let R : ℝ := max R_m 1
  have hR_pos : 0 < R := by positivity
  let B_m : Set (Fin 1 → Fin 4 → ℝ) := Metric.closedBall 0 R
  have hB_comp : IsCompact B_m := isCompact_closedBall 0 R
  have hB_ne : B_m.Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  let base_p : (Fin 1 → Fin 4 → ℝ) → ℂ := fun p => base (-(p 0))
  have hbp_cd : ContDiff ℝ (⊤ : ℕ∞) base_p := h_sm.comp momNegArgCLE.contDiff
  have h_bp_bd : ∀ j : Fin (k + 1), ∃ M_b : ℝ, 0 ≤ M_b ∧ ∀ p ∈ B_m,
      ‖iteratedFDeriv ℝ j.val base_p p‖ ≤ M_b := by
    intro j
    have hc : Continuous (iteratedFDeriv ℝ j.val base_p) :=
      hbp_cd.continuous_iteratedFDeriv (natCast_le_top_enat_coe j.val)
    obtain ⟨p₀, _, hp₀⟩ := hB_comp.exists_isMaxOn hB_ne (continuous_norm.comp hc).continuousOn
    exact ⟨‖iteratedFDeriv ℝ j.val base_p p₀‖, norm_nonneg _, fun p hp => hp₀ hp⟩
  choose M_b hMb_nn hMb_le using h_bp_bd
  let M_b_all : ℝ := ∑ j : Fin (k + 1), M_b j
  have hMb_all_nn : 0 ≤ M_b_all := Finset.sum_nonneg fun j _ => hMb_nn j
  let a_fn : (Fin 1 → Fin 4 → ℝ) → ℝ := fun p => -p 0 0 - massShellEnergy m (spatialPart (-p 0))
  have ha_cd : ContDiff ℝ (⊤ : ℕ∞) a_fn := by
    have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 1 → Fin 4 → ℝ => -p 0 0) :=
      (-((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 1 => Fin 4 → ℝ) 0))).contDiff
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 1 → Fin 4 → ℝ => spatialPart (-p 0)) :=
      contDiff_spatialPart.comp momNegArgCLE.contDiff
    exact h0.sub ((contDiff_massShellEnergy hm).comp h1)
  have h_Da : ∃ D : ℝ, 1 ≤ D ∧ ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ∀ p ∈ B_m, ‖iteratedFDeriv ℝ i a_fn p‖ ≤ D ^ i := by
    have h_each : ∀ i : Fin (k + 1), ∃ D_i : ℝ, 0 ≤ D_i ∧
        ∀ p ∈ B_m, ‖iteratedFDeriv ℝ i.val a_fn p‖ ≤ D_i := by
      intro i
      have hc : Continuous (iteratedFDeriv ℝ i.val a_fn) :=
        ha_cd.continuous_iteratedFDeriv (natCast_le_top_enat_coe i.val)
      obtain ⟨p₀, _, hp₀⟩ := hB_comp.exists_isMaxOn hB_ne (continuous_norm.comp hc).continuousOn
      exact ⟨‖iteratedFDeriv ℝ i.val a_fn p₀‖, norm_nonneg _, fun p hp => hp₀ hp⟩
    choose D_fn hD_nn hD_spec using h_each
    let D : ℝ := 1 + ∑ i : Fin (k + 1), D_fn i
    have hD1 : 1 ≤ D := by
      have : 0 ≤ ∑ i : Fin (k + 1), D_fn i := Finset.sum_nonneg fun i _ => hD_nn i
      dsimp [D]
      linarith
    refine ⟨D, hD1, fun i hi1 hik p hp => ?_⟩
    have hi_lt : i < k + 1 := Nat.lt_succ_of_le hik
    have h_term : D_fn ⟨i, hi_lt⟩ ≤ D := by
      have h_le := Finset.single_le_sum (fun j _ => hD_nn j)
        (Finset.mem_univ (⟨i, hi_lt⟩ : Fin (k + 1)))
      dsimp [D]
      linarith
    have h_pow : D ≤ D ^ i := by
      calc D = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ i := pow_le_pow_right₀ hD1 hi1
    exact (hD_spec ⟨i, hi_lt⟩ p hp).trans (h_term.trans h_pow)
  obtain ⟨D, hD1, hD_le⟩ := h_Da
  let C_e : ℝ := (Nat.factorial k : ℝ) * D ^ k
  have hCe_nn : 0 ≤ C_e := by positivity
  let C : ℝ := R ^ l * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M_b_all * C_e
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M_b_all * C_e :=
      Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hMb_all_nn) hCe_nn
    exact mul_nonneg (pow_nonneg hR_pos.le l) this
  refine ⟨C, hC_nn, fun t => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℝ l k _
    (mul_nonneg hC_nn (pow_nonneg (by positivity) k)) fun p => ?_
  by_cases hp_in : ‖p‖ ≤ R
  · have hpB : p ∈ B_m := by simpa [B_m, Metric.mem_closedBall, dist_zero_right] using hp_in
    let g_t : ℝ → ℂ := fun u => Complex.exp ((u : ℂ) * (Complex.I * (t : ℂ)))
    have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g_t :=
      Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
    have h_mom_eq : (timeModMomSchwartz m hm base h_sm h_supp t :
          (Fin 1 → Fin 4 → ℝ) → ℂ) = fun q => base_p q * (g_t ∘ a_fn) q := by
      ext q
      simp only [timeModMomSchwartz_apply, timeModMomAmp, base_p, Function.comp_def, g_t, a_fn]
      congr 2
      have h0_eq : (-q 0) 0 = -(q 0 0) := rfl
      rw [h0_eq]
      push_cast
      ring
    rw [h_mom_eq]
    have h_mul := norm_iteratedFDeriv_mul_le hbp_cd (hg_cd.comp ha_cd) p (natCast_le_top_enat_coe k)
    have h_exp_bd : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (g_t ∘ a_fn) p‖ ≤ C_e * (1 + |t|) ^ k := by
      intro j hjk
      have hc_gt : ‖iteratedFDeriv ℝ j (g_t ∘ a_fn) p‖ ≤
          (Nat.factorial j : ℝ) * (1 + |t|) ^ j * D ^ j := by
        refine norm_iteratedFDeriv_comp_le hg_cd ha_cd (natCast_le_top_enat_coe j) p ?_ ?_
        · intro i hij
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          have h_id : g_t = fun u : ℝ =>
              (1 : ℂ) * Complex.exp ((u : ℂ) * (Complex.I * (t : ℂ))) := by
            ext u; rw [one_mul]
          rw [h_id, iteratedDeriv_const_mul_exp_mul]
          have h_norm_e : ‖Complex.exp ((a_fn p : ℂ) * (Complex.I * (t : ℂ)))‖ = 1 := by
            have heq : (a_fn p : ℂ) * (Complex.I * (t : ℂ)) =
                (((a_fn p * t : ℝ) : ℂ)) * Complex.I := by
              push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, one_mul, norm_pow, h_norm_e, mul_one, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
          calc |t| ^ i ≤ (1 + |t|) ^ i := pow_le_pow_left₀ (abs_nonneg t) (by linarith) i
            _ ≤ (1 + |t|) ^ j := pow_le_pow_right₀ ht1 hij
        · intro i hi1 hij
          exact hD_le i hi1 (hij.trans hjk) p hpB
      refine hc_gt.trans ?_
      have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
      have h_fac : (Nat.factorial j : ℝ) ≤ (Nat.factorial k : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le hjk)
      have h_pow_D : D ^ j ≤ D ^ k := pow_le_pow_right₀ hD1 hjk
      have h_pow_t : (1 + |t|) ^ j ≤ (1 + |t|) ^ k := pow_le_pow_right₀ ht1 hjk
      calc (Nat.factorial j : ℝ) * (1 + |t|) ^ j * D ^ j
          = ((Nat.factorial j : ℝ) * D ^ j) * (1 + |t|) ^ j := by ring
        _ ≤ ((Nat.factorial k : ℝ) * D ^ k) * (1 + |t|) ^ k :=
            mul_le_mul (mul_le_mul h_fac h_pow_D (by positivity) (Nat.cast_nonneg _))
              h_pow_t (by positivity) (by positivity)
        _ = C_e * (1 + |t|) ^ k := rfl
    have hp_pow : ‖p‖ ^ l ≤ R ^ l := pow_le_pow_left₀ (norm_nonneg _) hp_in l
    calc ‖p‖ ^ l * ‖iteratedFDeriv ℝ k (fun q => base_p q * (g_t ∘ a_fn) q) p‖
        ≤ R ^ l * ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j base_p p‖ *
              ‖iteratedFDeriv ℝ (k - j) (g_t ∘ a_fn) p‖ :=
          mul_le_mul hp_pow h_mul (norm_nonneg _) (pow_nonneg hR_pos.le l)
      _ ≤ R ^ l * ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * M_b_all * (C_e * (1 + |t|) ^ k) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_)
            (pow_nonneg hR_pos.le l)
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hb_le : ‖iteratedFDeriv ℝ j base_p p‖ ≤ M_b_all := by
            refine (hMb_le ⟨j, Nat.lt_succ_of_le hjk⟩ p hpB).trans ?_
            exact Finset.single_le_sum (fun (j' : Fin (k + 1)) _ => hMb_nn j')
              (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hjk⟩ : Fin (k + 1)))
          exact mul_le_mul (mul_le_mul_of_nonneg_left hb_le (Nat.cast_nonneg _))
            (h_exp_bd (k - j) (Nat.sub_le k j)) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hMb_all_nn)
      _ = C * (1 + |t|) ^ k := by
          dsimp [C]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
  · have hp_gt : R < ‖p‖ := lt_of_not_ge hp_in
    have h_ev0 : (timeModMomSchwartz m hm base h_sm h_supp t :
        (Fin 1 → Fin 4 → ℝ) → ℂ) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) := by
      filter_upwards [(isOpen_Ioi.preimage continuous_norm).mem_nhds hp_gt] with q hq
      have hq_not : -(q 0) ∉ tsupport base := by
        intro hmem
        have hqK : q ∈ K_p := ⟨-(q 0), hmem, by
          ext i ν
          rw [Subsingleton.elim i 0]
          change -(-(q 0) ν) = q 0 ν
          ring⟩
        have hq_lt := hRm_sub hqK
        rw [Metric.mem_ball, dist_zero_right] at hq_lt
        have hR_lt : R < ‖q‖ := hq
        have : R_m ≤ R := le_max_left _ _
        linarith only [hq_lt, hR_lt, this]
      simp only [timeModMomSchwartz_apply, timeModMomAmp,
        image_eq_zero_of_notMem_tsupport hq_not, zero_mul]
    have h_id0 : iteratedFDeriv ℝ k
        (timeModMomSchwartz m hm base h_sm h_supp t : (Fin 1 → Fin 4 → ℝ) → ℂ) p = 0 := by
      rw [(h_ev0.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
      simp
    rw [h_id0, norm_zero, mul_zero]
    exact mul_nonneg hC_nn (pow_nonneg (by positivity) k)

lemma schwartzSeminorm_timeModTestFn_poly_growth {m : ℝ} (hm : 0 < m)
    (base : (Fin 4 → ℝ) → ℂ) (h_sm : ContDiff ℝ (⊤ : ℕ∞) base) (h_supp : HasCompactSupport base)
    (l k : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l k (timeModTestFn m hm base h_sm h_supp t) ≤ C * (1 + |t|) ^ K := by
  have h_with := schwartz_withSeminorms ℝ (Fin 1 → Fin 4 → ℝ) ℂ
  let T_real := (invMinkowskiFourierCLM 1).toLinearMap.restrictScalars ℝ
  let q_sem : Seminorm ℝ (SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :=
    (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ (l, k)).comp T_real
  have hq_cont : Continuous q_sem :=
    (h_with.continuous_seminorm (l, k)).comp (invMinkowskiFourierCLM 1).continuous
  obtain ⟨s, C₀, _, hq_le⟩ := Seminorm.bound_of_continuous h_with q_sem hq_cont
  have h_mom : ∀ p : ℕ × ℕ, ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ p.1 p.2 (timeModMomSchwartz m hm base h_sm h_supp t) ≤
        C_p * (1 + |t|) ^ p.2 := fun p =>
    schwartzSeminorm_timeModMomSchwartz_poly_growth hm base h_sm h_supp p.1 p.2
  choose C_p hCp_nn hCp_bd using h_mom
  let K : ℕ := s.sup Prod.snd
  let C_sup : ℝ := ∑ p ∈ s, C_p p
  have hCsup_nn : 0 ≤ C_sup := Finset.sum_nonneg fun p _ => hCp_nn p
  refine ⟨(C₀ : ℝ) * C_sup, K, mul_nonneg (NNReal.coe_nonneg _) hCsup_nn, fun t => ?_⟩
  have h_eval : SchwartzMap.seminorm ℝ l k (timeModTestFn m hm base h_sm h_supp t) ≤
      (C₀ : ℝ) * (s.sup (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ))
        (timeModMomSchwartz m hm base h_sm h_supp t) := by
    have h_le := hq_le (timeModMomSchwartz m hm base h_sm h_supp t)
    exact le_trans h_le (le_of_eq (NNReal.smul_def _ _))
  have h_sup_le : (s.sup (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ))
      (timeModMomSchwartz m hm base h_sm h_supp t) ≤ C_sup * (1 + |t|) ^ K := by
    refine Seminorm.finset_sup_apply_le (mul_nonneg hCsup_nn (pow_nonneg (by positivity) K))
      fun p hp => ?_
    rw [SchwartzMap.schwartzSeminormFamily_apply]
    have hpK : p.2 ≤ K := Finset.le_sup hp
    have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hCp_sum : C_p p ≤ C_sup := Finset.single_le_sum (fun p' _ => hCp_nn p') hp
    exact (hCp_bd p t).trans
      (mul_le_mul hCp_sum (pow_le_pow_right₀ ht1 hpK) (pow_nonneg (by positivity) _) hCsup_nn)
  calc SchwartzMap.seminorm ℝ l k (timeModTestFn m hm base h_sm h_supp t)
      ≤ (C₀ : ℝ) * (s.sup (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ))
          (timeModMomSchwartz m hm base h_sm h_supp t) := h_eval
    _ ≤ (C₀ : ℝ) * (C_sup * (1 + |t|) ^ K) :=
        mul_le_mul_of_nonneg_left h_sup_le (NNReal.coe_nonneg _)
    _ = ((C₀ : ℝ) * C_sup) * (1 + |t|) ^ K := by ring

lemma schwartzSeminorm_timeModCoreTestFn_poly_growth {m : ℝ} (hm : 0 < m)
    (f : SmoothWavepacket) (u : (Fin 4 → ℝ) → ℂ)
    (h_sm : ContDiff ℝ (⊤ : ℕ∞) u) (h_supp : HasCompactSupport u)
    (r : ℝ) (hr : 0 < r) (l k : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l k (timeModCoreTestFn m hm f u h_sm h_supp r hr t) ≤
        C * (1 + |t|) ^ K := by
  have h_full : ∀ j : Fin (k + 1), ∃ (C_j : ℝ) (K_j : ℕ), 0 ≤ C_j ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l (k - j.val) (timeModTestFn m hm u h_sm h_supp t) ≤
        C_j * (1 + |t|) ^ K_j := fun j =>
    schwartzSeminorm_timeModTestFn_poly_growth hm u h_sm h_supp l (k - j.val)
  choose C_j K_j hCj_nn hCj_bd using h_full
  let K : ℕ := Finset.univ.sup K_j
  let C : ℝ := ∑ j : Fin (k + 1),
    (k.choose j.val : ℝ) * coneDerivBoundFn m hm f r hr j.val * C_j j
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (coneDerivBoundFn_nonneg hm f r hr j.val))
      (hCj_nn j)
  refine ⟨C, K, hC_nn, fun t => ?_⟩
  have h_mul := seminorm_mulBoundedCutoffSchwartz_le
    (fun y => (velocityConeCutoff m hm f r hr t y : ℂ))
    (show ContDiff ℝ (⊤ : ℕ∞) (fun y => (velocityConeCutoff m hm f r hr t y : ℂ)) from
      Complex.ofRealCLM.contDiff.comp (contDiff_velocityConeCutoff hm f r hr t))
    (coneDerivBoundFn m hm f r hr)
    (coneDerivBoundFn_nonneg hm f r hr)
    (fun j x => coneDerivBoundFn_spec hm f r hr j t x)
    (timeModTestFn m hm u h_sm h_supp t) l k
  refine h_mul.trans ?_
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  calc (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * coneDerivBoundFn m hm f r hr j *
          SchwartzMap.seminorm ℝ l (k - j) (timeModTestFn m hm u h_sm h_supp t))
      = ∑ j : Fin (k + 1), (k.choose j.val : ℝ) * coneDerivBoundFn m hm f r hr j.val *
          SchwartzMap.seminorm ℝ l (k - j.val) (timeModTestFn m hm u h_sm h_supp t) := by
          rw [← Fin.sum_univ_eq_sum_range]
    _ ≤ ∑ j : Fin (k + 1),
          ((k.choose j.val : ℝ) * coneDerivBoundFn m hm f r hr j.val * C_j j) *
            (1 + |t|) ^ K := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hjK : K_j j ≤ K := Finset.le_sup (Finset.mem_univ j)
          have hbd := (hCj_bd j t).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hjK) (hCj_nn j))
          calc (k.choose j.val : ℝ) * coneDerivBoundFn m hm f r hr j.val *
                SchwartzMap.seminorm ℝ l (k - j.val) (timeModTestFn m hm u h_sm h_supp t)
              ≤ (k.choose j.val : ℝ) * coneDerivBoundFn m hm f r hr j.val *
                  (C_j j * (1 + |t|) ^ K) :=
                mul_le_mul_of_nonneg_left hbd
                  (mul_nonneg (Nat.cast_nonneg _) (coneDerivBoundFn_nonneg hm f r hr j.val))
            _ = _ := by ring
    _ = C * (1 + |t|) ^ K := by rw [← Finset.sum_mul]

lemma schwartzSeminorm_haagRuelleTestFn_poly_growth (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (l k : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l k (haagRuelleTestFn m M hm hM f t) ≤ C * (1 + |t|) ^ K :=
  schwartzSeminorm_timeModTestFn_poly_growth hm (haagRuelleBaseAmp m M hm hM f)
    (contDiff_haagRuelleBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleBaseAmp m M hm hM f) l k

lemma schwartzSeminorm_haagRuelleDerivTestFn_poly_growth (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (l k : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l k (haagRuelleDerivTestFn m M hm hM f t) ≤ C * (1 + |t|) ^ K :=
  schwartzSeminorm_timeModTestFn_poly_growth hm (haagRuelleDerivBaseAmp m M hm hM f)
    (contDiff_haagRuelleDerivBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleDerivBaseAmp m M hm hM f) l k

lemma schwartzSeminorm_haagRuelleCoreTestFn_poly_growth (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (l k : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l k (haagRuelleCoreTestFn m M hm hM f r hr t) ≤
        C * (1 + |t|) ^ K :=
  schwartzSeminorm_timeModCoreTestFn_poly_growth hm f (haagRuelleBaseAmp m M hm hM f)
    (contDiff_haagRuelleBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleBaseAmp m M hm hM f) r hr l k

lemma schwartzSeminorm_haagRuelleDerivCoreTestFn_poly_growth (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (l k : ℕ) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l k (haagRuelleDerivCoreTestFn m M hm hM f r hr t) ≤
        C * (1 + |t|) ^ K :=
  schwartzSeminorm_timeModCoreTestFn_poly_growth hm f (haagRuelleDerivBaseAmp m M hm hM f)
    (contDiff_haagRuelleDerivBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleDerivBaseAmp m M hm hM f) r hr l k

lemma norm_le_spacetimeScale (x : Fin 1 → Fin 4 → ℝ) (t : ℝ) :
    ‖x‖ ≤ spacetimeScale (x 0) t := by
  have hs := (spacetimeScale_pos (x 0) t).le
  rw [pi_norm_le_iff_of_nonneg hs]
  intro i
  rw [Subsingleton.elim i 0, pi_norm_le_iff_of_nonneg hs]
  intro μ
  fin_cases μ
  · change ‖x 0 0‖ ≤ spacetimeScale (x 0) t
    unfold spacetimeScale
    rw [Real.norm_eq_abs]
    linarith [abs_nonneg t, norm_nonneg (spatialPart (x 0))]
  · change ‖x 0 1‖ ≤ spacetimeScale (x 0) t
    unfold spacetimeScale
    have h0 : ‖x 0 1‖ ≤ ‖spatialPart (x 0)‖ := norm_le_pi_norm (spatialPart (x 0)) 0
    linarith [abs_nonneg t, abs_nonneg (x 0 0)]
  · change ‖x 0 2‖ ≤ spacetimeScale (x 0) t
    unfold spacetimeScale
    have h1 : ‖x 0 2‖ ≤ ‖spatialPart (x 0)‖ := norm_le_pi_norm (spatialPart (x 0)) 1
    linarith [abs_nonneg t, abs_nonneg (x 0 0)]
  · change ‖x 0 3‖ ≤ spacetimeScale (x 0) t
    unfold spacetimeScale
    have h2 : ‖x 0 3‖ ≤ ‖spatialPart (x 0)‖ := norm_le_pi_norm (spatialPart (x 0)) 2
    linarith [abs_nonneg t, abs_nonneg (x 0 0)]

lemma one_add_abs_le_spacetimeScale (x : Fin 1 → Fin 4 → ℝ) (t : ℝ) :
    1 + |t| ≤ spacetimeScale (x 0) t := by
  unfold spacetimeScale
  linarith [abs_nonneg (x 0 0), norm_nonneg (spatialPart (x 0))]

lemma sum_sq_fin3_ge_pi_norm_sq (w : Fin 3 → ℝ) :
    ‖w‖ ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  have h_nn : 0 ≤ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by positivity
  have h_le : ‖w‖ ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    fin_cases j
    · change w 0 ^ 2 ≤ _; linarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    · change w 1 ^ 2 ≤ _; linarith [sq_nonneg (w 0), sq_nonneg (w 2)]
    · change w 2 ^ 2 ≤ _; linarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  calc ‖w‖ ^ 2 ≤ (Real.sqrt (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h_le 2
    _ = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt h_nn

theorem schwartzSeminorm_timeModTailTestFn_rapid_decay {m : ℝ} (hm : 0 < m)
    (f : SmoothWavepacket) (u : (Fin 4 → ℝ) → ℂ)
    (h_sm : ContDiff ℝ (⊤ : ℕ∞) u) (h_supp : HasCompactSupport u)
    (hu_vel : ∀ q ∈ tsupport u, spatialPart q ∈ tsupport f.amp)
    (r : ℝ) (hr : 0 < r) (l k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l k (timeModTailTestFn m hm f u h_sm h_supp r hr t) *
        (1 + |t|) ^ N ≤ C := by
  obtain ⟨C1, K1, hC1_nn, hC1_bd⟩ :=
    schwartzSeminorm_timeModTestFn_poly_growth hm u h_sm h_supp l k
  obtain ⟨C2, K2, hC2_nn, hC2_bd⟩ :=
    schwartzSeminorm_timeModCoreTestFn_poly_growth hm f u h_sm h_supp r hr l k
  let C_small : ℝ := (C1 * 2 ^ K1 + C2 * 2 ^ K2) * 2 ^ N
  have hCsmall_nn : 0 ≤ C_small := by positivity
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_ball (0 : Fin 4 → ℝ) |>.mp
    h_supp.isCompact.isBounded
  let R_u : ℝ := max R₀ 1
  let B_u : Set (Fin 4 → ℝ) := Metric.closedBall 0 (R_u + 1)
  have hBu_comp : IsCompact B_u := isCompact_closedBall 0 (R_u + 1)
  have hBu_ne : B_u.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  let v_map : (Fin 4 → ℝ) → (Fin 3 → ℝ) := fun q => velocityVec m (spatialPart q)
  have hv_map_cd : ContDiff ℝ (⊤ : ℕ∞) v_map :=
    (contDiff_velocityVec hm).comp contDiff_spatialPart
  have hv_map_fd_cont : Continuous (fderiv ℝ v_map) :=
    (hv_map_cd.fderiv_right top_enat_coe_add_one_le).continuous
  obtain ⟨q_m, _, hq_m⟩ := hBu_comp.exists_isMaxOn hBu_ne
    (continuous_norm.comp hv_map_fd_cont).continuousOn
  let M_lip : ℝ := 1 + ‖fderiv ℝ v_map q_m‖
  have hMlip_pos : 0 < M_lip := by positivity
  have hMlip_bd : ∀ q ∈ B_u, ‖fderiv ℝ v_map q‖ ≤ M_lip := fun q hq =>
    (hq_m hq).trans (by dsimp [M_lip]; linarith)
  let δ_q : ℝ := min (1 / 2) (r / (8 * M_lip))
  have hδ_pos : 0 < δ_q := by positivity
  obtain ⟨b_K, hb_cd, _, hb_bd, hb_one, hb_tsupp⟩ :=
    exists_smoothCutoff_compact_nhd (tsupport u) h_supp.isCompact hδ_pos
  have h_vel_approx : ∀ q ∈ tsupport b_K, ∃ v ∈ velocitySupport m f,
      ‖velocityVec m (spatialPart q) - v‖ ≤ r / 8 := by
    intro q hq
    obtain ⟨q₀, hq₀_u, h_dist⟩ := hb_tsupp q hq
    have hq₀_Bu : q₀ ∈ B_u := by
      have h1 := hR₀ hq₀_u
      rw [Metric.mem_ball, dist_zero_right] at h1
      exact Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; linarith [le_max_left R₀ 1])
    have hq_Bu : q ∈ B_u := by
      have h1 := hR₀ hq₀_u
      rw [Metric.mem_ball, dist_zero_right] at h1
      rw [dist_eq_norm] at h_dist
      have hd1 : 2 * δ_q / 3 ≤ 1 / 2 := by
        have := min_le_left (1 / 2) (r / (8 * M_lip))
        linarith
      have htri : ‖q‖ ≤ ‖q - q₀‖ + ‖q₀‖ := by simpa using norm_add_le (q - q₀) q₀
      exact Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; linarith [le_max_left R₀ 1])
    have hv_lip := (convex_closedBall (0 : Fin 4 → ℝ) (R_u + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hv_map_cd.differentiable (by simp)) y) hMlip_bd hq₀_Bu hq_Bu
    have h_diff_le : M_lip * ‖q - q₀‖ ≤ r / 8 := by
      rw [dist_eq_norm] at h_dist
      have h2 : 2 * δ_q / 3 ≤ r / (8 * M_lip) := by
        have := min_le_right (1 / 2) (r / (8 * M_lip))
        linarith
      have h3 := mul_le_mul_of_nonneg_left (h_dist.trans h2) hMlip_pos.le
      have h4 : M_lip * (r / (8 * M_lip)) = r / 8 := by field_simp [hMlip_pos.ne']
      linarith
    refine ⟨velocityVec m (spatialPart q₀), ⟨spatialPart q₀, hu_vel q₀ hq₀_u, rfl⟩, ?_⟩
    exact hv_lip.trans h_diff_le
  let c₀ : ℝ := (2 * (32 / r + 1))⁻¹
  have hc₀ : 0 < c₀ := by positivity
  have h_full_deriv_bd : ∀ j : Fin (k + 1), ∃ M_j : ℝ, 0 ≤ M_j ∧
      ∀ (x : Fin 1 → Fin 4 → ℝ) (t : ℝ),
        (∀ q ∈ tsupport b_K, c₀ ^ 2 ≤ ∑ μ : Fin 4, (normPhaseGrad m (x 0) t μ q) ^ 2) →
        ‖iteratedFDeriv ℝ j.val
          (timeModTestFn m hm u h_sm h_supp t : (Fin 1 → Fin 4 → ℝ) → ℂ) x‖ *
          (spacetimeScale (x 0) t) ^ (l + N) ≤ M_j := by
    intro j
    have h_alpha : ∀ α : Fin j.val → Fin 4, ∃ C_α : ℝ, 0 ≤ C_α ∧
        ∀ (x : Fin 1 → Fin 4 → ℝ) (t : ℝ),
          (∀ q ∈ tsupport b_K, c₀ ^ 2 ≤ ∑ μ : Fin 4, (normPhaseGrad m (x 0) t μ q) ^ 2) →
          ‖(iterMinkCoordDeriv (List.ofFn α) (timeModTestFn m hm u h_sm h_supp t)) x‖ *
            (spacetimeScale (x 0) t) ^ (l + N) ≤ C_α := by
      intro α
      let u_α := momCoordBase (List.ofFn α) u
      have hu_cd := contDiff_momCoordBase (List.ofFn α) h_sm
      have hu_supp := hasCompactSupport_momCoordBase (List.ofFn α) h_supp
      have hb_one_α : ∀ q ∈ tsupport u_α, b_K q = 1 :=
        fun q hq => hb_one q (tsupport_momCoordBase_subset (List.ofFn α) u hq)
      obtain ⟨C_α, hCα_nn, hCα⟩ := norm_timeModTestFn_mul_spacetimeScale_pow_le hm u_α hu_cd hu_supp
        hb_cd hb_bd hb_one_α hc₀ (l + N)
      refine ⟨C_α, hCα_nn, fun x t hns => ?_⟩
      rw [iterMinkCoordDeriv_timeModTestFn hm (List.ofFn α) h_sm h_supp t]
      exact hCα x t hns
    choose C_α hCα_nn hCα_bd using h_alpha
    let M_j : ℝ := ∑ α : Fin j.val → Fin 4, C_α α
    have hMj_nn : 0 ≤ M_j := Finset.sum_nonneg fun α _ => hCα_nn α
    refine ⟨M_j, hMj_nn, fun x t hns => ?_⟩
    have h_norm := norm_iteratedFDeriv_le_sum_iterMinkCoordDeriv
      (timeModTestFn m hm u h_sm h_supp t) j.val x
    calc ‖iteratedFDeriv ℝ j.val
            (timeModTestFn m hm u h_sm h_supp t : (Fin 1 → Fin 4 → ℝ) → ℂ) x‖ *
          (spacetimeScale (x 0) t) ^ (l + N)
        ≤ (∑ α : Fin j.val → Fin 4,
            ‖(iterMinkCoordDeriv (List.ofFn α) (timeModTestFn m hm u h_sm h_supp t)) x‖) *
            (spacetimeScale (x 0) t) ^ (l + N) :=
          mul_le_mul_of_nonneg_right h_norm (pow_nonneg (spacetimeScale_pos (x 0) t).le _)
      _ = ∑ α : Fin j.val → Fin 4,
            ‖(iterMinkCoordDeriv (List.ofFn α) (timeModTestFn m hm u h_sm h_supp t)) x‖ *
              (spacetimeScale (x 0) t) ^ (l + N) := Finset.sum_mul _ _ _
      _ ≤ M_j := Finset.sum_le_sum fun α _ => hCα_bd α x t hns
  choose M_j hMj_nn hMj_bd using h_full_deriv_bd
  let C_large : ℝ := ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * (1 + coneDerivBoundFn m hm f r hr (k - j)) *
      (if h : j < k + 1 then M_j ⟨j, h⟩ else 0)
  have hClarge_nn : 0 ≤ C_large := Finset.sum_nonneg fun j _ => by
    have h_m : 0 ≤ (if h : j < k + 1 then M_j ⟨j, h⟩ else 0) := by
      split_ifs with h
      · exact hMj_nn ⟨j, h⟩
      · exact le_rfl
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (by linarith [coneDerivBoundFn_nonneg hm f r hr (k - j)])) h_m
  let C : ℝ := max C_small C_large
  refine ⟨C, le_trans hCsmall_nn (le_max_left _ _), fun t => ?_⟩
  by_cases ht1 : |t| < 1
  · have h_sum_sn : SchwartzMap.seminorm ℝ l k
        (timeModTailTestFn m hm f u h_sm h_supp r hr t) ≤
        C1 * 2 ^ K1 + C2 * 2 ^ K2 := by
      unfold timeModTailTestFn
      have htri := map_sub_le_add (SchwartzMap.seminorm ℝ l k)
        (timeModTestFn m hm u h_sm h_supp t)
        (timeModCoreTestFn m hm f u h_sm h_supp r hr t)
      have ht_le : 1 + |t| ≤ 2 := by linarith
      have h1 : SchwartzMap.seminorm ℝ l k (timeModTestFn m hm u h_sm h_supp t) ≤ C1 * 2 ^ K1 :=
        (hC1_bd t).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht_le K1) hC1_nn)
      have h2 : SchwartzMap.seminorm ℝ l k (timeModCoreTestFn m hm f u h_sm h_supp r hr t) ≤
          C2 * 2 ^ K2 :=
        (hC2_bd t).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht_le K2) hC2_nn)
      linarith
    have ht_pow : (1 + |t|) ^ N ≤ 2 ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    calc SchwartzMap.seminorm ℝ l k (timeModTailTestFn m hm f u h_sm h_supp r hr t) *
          (1 + |t|) ^ N
        ≤ (C1 * 2 ^ K1 + C2 * 2 ^ K2) * 2 ^ N :=
          mul_le_mul h_sum_sn ht_pow (pow_nonneg (by positivity) _) (by positivity)
      _ = C_small := rfl
      _ ≤ C := le_max_left _ _
  · have ht_ge : 1 ≤ |t| := not_lt.mp ht1
    have ht_pos : 0 < 1 + |t| := by positivity
    have hpow_pos : 0 < (1 + |t|) ^ N := pow_pos ht_pos N
    have h_sem_le : SchwartzMap.seminorm ℝ l k
        (timeModTailTestFn m hm f u h_sm h_supp r hr t) ≤ C_large * ((1 + |t|) ^ N)⁻¹ := by
      refine SchwartzMap.seminorm_le_bound ℝ l k _
        (mul_nonneg hClarge_nn (inv_nonneg.mpr hpow_pos.le)) fun x => ?_
      rw [le_mul_inv_iff₀ hpow_pos]
      by_cases h_int : |x 0 0 - t| < (r / 4) * |t| ∧
          ∃ v ∈ velocitySupport m f, ‖spatialPart (x 0) - t • v‖ < (r / 4) * |t|
      · have h_ev_one :=
          velocityConeCutoff_eventually_one_interior hm f r hr ht_ge h_int.1 h_int.2
        have h_ev0 : (timeModTailTestFn m hm f u h_sm h_supp r hr t :
            (Fin 1 → Fin 4 → ℝ) → ℂ) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) := by
          filter_upwards [h_ev_one] with y hy
          unfold timeModTailTestFn
          rw [_root_.sub_apply]
          rw [timeModCoreTestFn, mulBoundedCutoffSchwartz_apply, hy, Complex.ofReal_one, one_mul,
            sub_self]
        have h_id0 : iteratedFDeriv ℝ k
            (timeModTailTestFn m hm f u h_sm h_supp r hr t : (Fin 1 → Fin 4 → ℝ) → ℂ) x = 0 := by
          rw [(h_ev0.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds]
          simp
        rw [h_id0, norm_zero, mul_zero, zero_mul]
        exact hClarge_nn
      · have h_ext : (r / 4) * |t| ≤ |x 0 0 - t| ∨
            ∀ v ∈ velocitySupport m f, (r / 4) * |t| ≤ ‖spatialPart (x 0) - t • v‖ := by
          by_cases h1 : |x 0 0 - t| < (r / 4) * |t|
          · right
            intro v hv
            by_contra hlt
            exact h_int ⟨h1, v, hv, not_le.mp hlt⟩
          · exact Or.inl (not_lt.mp h1)
        have h_ns : ∀ q ∈ tsupport b_K,
            c₀ ^ 2 ≤ ∑ μ : Fin 4, (normPhaseGrad m (x 0) t μ q) ^ 2 := by
          intro q hq
          obtain ⟨v, hv, h_v_app⟩ := h_vel_approx q hq
          have h_grad_ge : (r / 8) * |t| ≤ ∑ μ : Fin 4, |hrPhaseGrad m (x 0) t μ q| := by
            rcases h_ext with h_t | h_sp
            · have h0 : (r / 8) * |t| ≤ |hrPhaseGrad m (x 0) t 0 q| := by
                change (r / 8) * |t| ≤ |x 0 0 - t|
                have h12 : (r / 8) * |t| ≤ (r / 4) * |t| := by nlinarith [abs_nonneg t]
                linarith
              exact h0.trans (Finset.single_le_sum
                (fun (μ : Fin 4) _ => abs_nonneg (hrPhaseGrad m (x 0) t μ q))
                (Finset.mem_univ (0 : Fin 4)))
            · have h_v := h_sp v hv
              let w : Fin 3 → ℝ := fun j => hrPhaseGrad m (x 0) t j.succ q
              have hw_eq : w = t • velocityVec m (spatialPart q) - spatialPart (x 0) := by
                ext j
                fin_cases j <;> simp [w, hrPhaseGrad, spatialPart, smul_eq_mul, mul_comm]
              have h_tri_sp : ‖spatialPart (x 0) - t • v‖ ≤
                  ‖w‖ + |t| * ‖velocityVec m (spatialPart q) - v‖ := by
                have heq : spatialPart (x 0) - t • v =
                    -w + t • (velocityVec m (spatialPart q) - v) := by
                  rw [hw_eq, smul_sub]
                  abel
                rw [heq]
                calc ‖-w + t • (velocityVec m (spatialPart q) - v)‖
                    ≤ ‖-w‖ + ‖t • (velocityVec m (spatialPart q) - v)‖ := norm_add_le _ _
                  _ = ‖w‖ + |t| * ‖velocityVec m (spatialPart q) - v‖ := by
                      rw [norm_neg, norm_smul, Real.norm_eq_abs]
              have h_w_ge : (r / 8) * |t| ≤ ‖w‖ := by
                have h_err : |t| * ‖velocityVec m (spatialPart q) - v‖ ≤ |t| * (r / 8) :=
                  mul_le_mul_of_nonneg_left h_v_app (abs_nonneg t)
                linarith
              have h_w_sum : ‖w‖ ≤ ∑ j : Fin 3, |w j| := by
                rw [pi_norm_le_iff_of_nonneg
                  (Finset.sum_nonneg fun (j' : Fin 3) _ => abs_nonneg (w j'))]
                intro j
                rw [Real.norm_eq_abs]
                exact Finset.single_le_sum (fun (j' : Fin 3) _ => abs_nonneg (w j'))
                  (Finset.mem_univ j)
              have h_sp_sum : (∑ j : Fin 3, |w j|) ≤ ∑ μ : Fin 4, |hrPhaseGrad m (x 0) t μ q| := by
                rw [Fin.sum_univ_succ (f := fun μ : Fin 4 => |hrPhaseGrad m (x 0) t μ q|)]
                linarith [abs_nonneg (hrPhaseGrad m (x 0) t 0 q)]
              exact h_w_ge.trans (h_w_sum.trans h_sp_sum)
          have h_scale_bd : spacetimeScale (x 0) t ≤
              4 * |t| + ∑ μ : Fin 4, |hrPhaseGrad m (x 0) t μ q| := by
            have hx0_bd : |x 0 0| ≤ |hrPhaseGrad m (x 0) t 0 q| + |t| := by
              have h1 : |x 0 0| ≤ |x 0 0 - t| + |t| := by simpa using abs_add_le (x 0 0 - t) t
              exact h1
            have hxsp_bd : ‖spatialPart (x 0)‖ ≤
                (∑ j : Fin 3, |hrPhaseGrad m (x 0) t j.succ q|) + |t| := by
              let w : Fin 3 → ℝ := fun j => hrPhaseGrad m (x 0) t j.succ q
              have hw_eq : w = t • velocityVec m (spatialPart q) - spatialPart (x 0) := by
                ext j
                fin_cases j <;> simp [w, hrPhaseGrad, spatialPart, smul_eq_mul, mul_comm]
              have h_sp_eq : spatialPart (x 0) = t • velocityVec m (spatialPart q) - w := by
                rw [hw_eq]; abel
              have hv_lt : ‖velocityVec m (spatialPart q)‖ < 1 :=
                norm_velocityVec_lt_one hm (spatialPart q)
              have hw_sum : ‖w‖ ≤ ∑ j : Fin 3, |w j| := by
                rw [pi_norm_le_iff_of_nonneg
                  (Finset.sum_nonneg fun (j' : Fin 3) _ => abs_nonneg (w j'))]
                intro j
                rw [Real.norm_eq_abs]
                exact Finset.single_le_sum (fun (j' : Fin 3) _ => abs_nonneg (w j'))
                  (Finset.mem_univ j)
              calc ‖spatialPart (x 0)‖
                  ≤ ‖t • velocityVec m (spatialPart q)‖ + ‖w‖ := by
                    rw [h_sp_eq]; exact norm_sub_le _ _
                _ = |t| * ‖velocityVec m (spatialPart q)‖ + ‖w‖ := by
                    rw [norm_smul, Real.norm_eq_abs]
                _ ≤ |t| * 1 + ∑ j : Fin 3, |w j| :=
                    add_le_add (mul_le_mul_of_nonneg_left hv_lt.le (abs_nonneg t)) hw_sum
                _ = (∑ j : Fin 3, |hrPhaseGrad m (x 0) t j.succ q|) + |t| := by ring
            have h_all : |hrPhaseGrad m (x 0) t 0 q| +
                  (∑ j : Fin 3, |hrPhaseGrad m (x 0) t j.succ q|) =
                ∑ μ : Fin 4, |hrPhaseGrad m (x 0) t μ q| :=
              (Fin.sum_univ_succ (f := fun μ : Fin 4 => |hrPhaseGrad m (x 0) t μ q|)).symm
            unfold spacetimeScale
            linarith
          let S_g : ℝ := ∑ μ : Fin 4, |hrPhaseGrad m (x 0) t μ q|
          have ht_le_sum : |t| ≤ (8 / r) * S_g := by
            have h1 := mul_le_mul_of_nonneg_left h_grad_ge (by positivity : 0 ≤ 8 / r)
            have h2 : (8 / r) * ((r / 8) * |t|) = |t| := by field_simp [hr.ne']
            linarith
          have h_sc_mult : spacetimeScale (x 0) t ≤ (32 / r + 1) * S_g := by
            have h4 : 4 * |t| ≤ (32 / r) * S_g := by
              calc 4 * |t| ≤ 4 * ((8 / r) * S_g) := by linarith
                _ = (32 / r) * S_g := by ring
            linarith [h_scale_bd, h4]
          have hs_pos : 0 < spacetimeScale (x 0) t := spacetimeScale_pos (x 0) t
          have h_norm_sum : (32 / r + 1)⁻¹ ≤ ∑ μ : Fin 4, |normPhaseGrad m (x 0) t μ q| := by
            have h_inv : 1 ≤ (32 / r + 1) * ∑ μ : Fin 4, |normPhaseGrad m (x 0) t μ q| := by
              have h_each : ∀ μ : Fin 4, |normPhaseGrad m (x 0) t μ q| =
                  (spacetimeScale (x 0) t)⁻¹ * |hrPhaseGrad m (x 0) t μ q| := fun μ => by
                unfold normPhaseGrad
                rw [abs_mul, abs_inv, abs_of_pos hs_pos]
              simp only [h_each, ← Finset.mul_sum]
              have h1 := mul_le_mul_of_nonneg_left h_sc_mult (inv_pos.mpr hs_pos).le
              rw [inv_mul_cancel₀ hs_pos.ne'] at h1
              calc 1 ≤ (spacetimeScale (x 0) t)⁻¹ * ((32 / r + 1) * S_g) := h1
                _ = (32 / r + 1) * ((spacetimeScale (x 0) t)⁻¹ * S_g) := by ring
            have h_pos_f : 0 < (32 / r + 1) := by positivity
            have h2 := mul_le_mul_of_nonneg_left h_inv (inv_pos.mpr h_pos_f).le
            rw [← mul_assoc, inv_mul_cancel₀ h_pos_f.ne', one_mul, mul_one] at h2
            exact h2
          have h_cs : (∑ μ : Fin 4, |normPhaseGrad m (x 0) t μ q|) ^ 2 ≤
              4 * ∑ μ : Fin 4, (normPhaseGrad m (x 0) t μ q) ^ 2 := by
            rw [Fin.sum_univ_four, Fin.sum_univ_four]
            have hs0 := sq_abs (normPhaseGrad m (x 0) t 0 q)
            have hs1 := sq_abs (normPhaseGrad m (x 0) t 1 q)
            have hs2 := sq_abs (normPhaseGrad m (x 0) t 2 q)
            have hs3 := sq_abs (normPhaseGrad m (x 0) t 3 q)
            rw [← hs0, ← hs1, ← hs2, ← hs3]
            nlinarith [sq_nonneg (|normPhaseGrad m (x 0) t 0 q| - |normPhaseGrad m (x 0) t 1 q|),
              sq_nonneg (|normPhaseGrad m (x 0) t 0 q| - |normPhaseGrad m (x 0) t 2 q|),
              sq_nonneg (|normPhaseGrad m (x 0) t 0 q| - |normPhaseGrad m (x 0) t 3 q|),
              sq_nonneg (|normPhaseGrad m (x 0) t 1 q| - |normPhaseGrad m (x 0) t 2 q|),
              sq_nonneg (|normPhaseGrad m (x 0) t 1 q| - |normPhaseGrad m (x 0) t 3 q|),
              sq_nonneg (|normPhaseGrad m (x 0) t 2 q| - |normPhaseGrad m (x 0) t 3 q|)]
          have h_sq_inv : ((32 / r + 1)⁻¹) ^ 2 ≤
              (∑ μ : Fin 4, |normPhaseGrad m (x 0) t μ q|) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h_norm_sum 2
          have hc0_eq : c₀ ^ 2 = ((32 / r + 1)⁻¹) ^ 2 / 4 := by
            have h_pos_r : (32 / r + 1 : ℝ) ≠ 0 := by positivity
            dsimp [c₀]
            field_simp [hr.ne', h_pos_r]
            ring
          linarith
        let χ_tail : (Fin 1 → Fin 4 → ℝ) → ℂ := fun y =>
          1 - (velocityConeCutoff m hm f r hr t y : ℂ)
        have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ_tail :=
          contDiff_const.sub (Complex.ofRealCLM.contDiff.comp
            (contDiff_velocityConeCutoff hm f r hr t))
        have hχ_bd : ∀ i : ℕ, ‖iteratedFDeriv ℝ i χ_tail x‖ ≤
            1 + coneDerivBoundFn m hm f r hr i := by
          intro i
          rcases i with _ | i'
          · rw [norm_iteratedFDeriv_zero]
            have h0 := coneDerivBoundFn_spec hm f r hr 0 t x
            rw [norm_iteratedFDeriv_zero] at h0
            calc ‖(1 : ℂ) - (velocityConeCutoff m hm f r hr t x : ℂ)‖
                ≤ ‖(1 : ℂ)‖ + ‖(velocityConeCutoff m hm f r hr t x : ℂ)‖ := norm_sub_le _ _
              _ ≤ 1 + coneDerivBoundFn m hm f r hr 0 := by
                  rw [norm_one]
                  linarith [h0]
          · have h_sub_fn : χ_tail = (fun _ => (1 : ℂ)) -
                (fun y => (velocityConeCutoff m hm f r hr t y : ℂ)) := rfl
            have h_c_cd : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Fin 1 → Fin 4 → ℝ => (1 : ℂ)) :=
              contDiff_const
            have h_v_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin 1 → Fin 4 → ℝ =>
                (velocityConeCutoff m hm f r hr t y : ℂ)) :=
              Complex.ofRealCLM.contDiff.comp (contDiff_velocityConeCutoff hm f r hr t)
            rw [h_sub_fn, iteratedFDeriv_sub_apply
              (h_c_cd.of_le (natCast_le_top_enat_coe (i' + 1))).contDiffAt
              (h_v_cd.of_le (natCast_le_top_enat_coe (i' + 1))).contDiffAt,
              iteratedFDeriv_const_succ, zero_sub, norm_neg]
            exact (coneDerivBoundFn_spec hm f r hr (i' + 1) t x).trans (by linarith)
        have h_tail_eq : (timeModTailTestFn m hm f u h_sm h_supp r hr t :
            (Fin 1 → Fin 4 → ℝ) → ℂ) = fun y =>
              χ_tail y * (timeModTestFn m hm u h_sm h_supp t : (Fin 1 → Fin 4 → ℝ) → ℂ) y := by
          ext y
          unfold timeModTailTestFn
          rw [_root_.sub_apply]
          rw [timeModCoreTestFn, mulBoundedCutoffSchwartz_apply]
          dsimp only [χ_tail]
          ring
        rw [h_tail_eq]
        have hm_le := norm_iteratedFDeriv_mul_le (hχ_cd.of_le (natCast_le_top_enat_coe k))
          (((timeModTestFn m hm u h_sm h_supp t).smooth (⊤ : ℕ∞)).of_le
            (natCast_le_top_enat_coe k)) x le_rfl
        have h_sc_pow : ‖x‖ ^ l * (1 + |t|) ^ N ≤ (spacetimeScale (x 0) t) ^ (l + N) := by
          have h1 := pow_le_pow_left₀ (norm_nonneg x) (norm_le_spacetimeScale x t) l
          have h2 := pow_le_pow_left₀ (by positivity) (one_add_abs_le_spacetimeScale x t) N
          rw [pow_add]
          exact mul_le_mul h1 h2 (pow_nonneg (by positivity) N)
            (pow_nonneg (spacetimeScale_pos (x 0) t).le l)
        calc ‖x‖ ^ l * ‖iteratedFDeriv ℝ k (fun y =>
              χ_tail y * (timeModTestFn m hm u h_sm h_supp t :
                (Fin 1 → Fin 4 → ℝ) → ℂ) y) x‖ * (1 + |t|) ^ N
            = (‖x‖ ^ l * (1 + |t|) ^ N) * ‖iteratedFDeriv ℝ k (fun y =>
                χ_tail y * (timeModTestFn m hm u h_sm h_supp t :
                  (Fin 1 → Fin 4 → ℝ) → ℂ) y) x‖ := by ring
          _ ≤ (spacetimeScale (x 0) t) ^ (l + N) * ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ_tail x‖ *
                  ‖iteratedFDeriv ℝ (k - j)
                    (timeModTestFn m hm u h_sm h_supp t : (Fin 1 → Fin 4 → ℝ) → ℂ) x‖ :=
              mul_le_mul h_sc_pow hm_le (norm_nonneg _)
                (pow_nonneg (spacetimeScale_pos (x 0) t).le (l + N))
          _ = ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j χ_tail x‖ *
                  (‖iteratedFDeriv ℝ (k - j)
                    (timeModTestFn m hm u h_sm h_supp t : (Fin 1 → Fin 4 → ℝ) → ℂ) x‖ *
                    (spacetimeScale (x 0) t) ^ (l + N)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * ‖iteratedFDeriv ℝ (k - j) χ_tail x‖ *
                  (‖iteratedFDeriv ℝ j
                    (timeModTestFn m hm u h_sm h_supp t : (Fin 1 → Fin 4 → ℝ) → ℂ) x‖ *
                    (spacetimeScale (x 0) t) ^ (l + N)) := by
              have h_ref := Finset.sum_range_reflect
                (fun j => (k.choose j : ℝ) * ‖iteratedFDeriv ℝ (k - j) χ_tail x‖ *
                  (‖iteratedFDeriv ℝ j
                    (timeModTestFn m hm u h_sm h_supp t : (Fin 1 → Fin 4 → ℝ) → ℂ) x‖ *
                    (spacetimeScale (x 0) t) ^ (l + N))) (k + 1)
              rw [← h_ref]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hk_sub : k + 1 - 1 - j = k - j := by omega
              rw [hk_sub, Nat.sub_sub_self hj_le, Nat.choose_symm hj_le]
          _ ≤ C_large := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj_lt : j < k + 1 := Finset.mem_range.mp hj
              have h_if : (if h : j < k + 1 then M_j ⟨j, h⟩ else 0) = M_j ⟨j, hj_lt⟩ :=
                dite_eq_left hj_lt
              rw [h_if]
              have h1 := mul_le_mul_of_nonneg_left (hχ_bd (k - j)) (Nat.cast_nonneg (k.choose j))
              have h2 := hMj_bd ⟨j, hj_lt⟩ x t h_ns
              exact mul_le_mul h1 h2
                (mul_nonneg (norm_nonneg _) (pow_nonneg (spacetimeScale_pos (x 0) t).le _))
                (mul_nonneg (Nat.cast_nonneg _)
                  (by linarith [coneDerivBoundFn_nonneg hm f r hr (k - j)]))
    calc SchwartzMap.seminorm ℝ l k (timeModTailTestFn m hm f u h_sm h_supp r hr t) *
          (1 + |t|) ^ N
        ≤ (C_large * ((1 + |t|) ^ N)⁻¹) * (1 + |t|) ^ N :=
          mul_le_mul_of_nonneg_right h_sem_le hpow_pos.le
      _ = C_large := by rw [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one]
      _ ≤ C := le_max_right _ _

theorem schwartzSeminorm_haagRuelleTailTestFn_rapid_decay (m M : ℝ) (hm : 0 < m) (hM : m < M)
    (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (l k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l k (haagRuelleTailTestFn m M hm hM f r hr t) *
        (1 + |t|) ^ N ≤ C :=
  schwartzSeminorm_timeModTailTestFn_rapid_decay hm f (haagRuelleBaseAmp m M hm hM f)
    (contDiff_haagRuelleBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleBaseAmp m M hm hM f)
    (fun q hq => tsupport_haagRuelleBaseAmp_spatialPart_subset m M hm hM f ⟨q, hq, rfl⟩)
    r hr l k N

theorem schwartzSeminorm_haagRuelleDerivTailTestFn_rapid_decay (m M : ℝ) (hm : 0 < m)
    (hM : m < M) (f : SmoothWavepacket) (r : ℝ) (hr : 0 < r) (l k N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      SchwartzMap.seminorm ℝ l k (haagRuelleDerivTailTestFn m M hm hM f r hr t) *
        (1 + |t|) ^ N ≤ C :=
  schwartzSeminorm_timeModTailTestFn_rapid_decay hm f (haagRuelleDerivBaseAmp m M hm hM f)
    (contDiff_haagRuelleDerivBaseAmp m M hm hM f)
    (hasCompactSupport_haagRuelleDerivBaseAmp m M hm hM f)
    (fun q hq => tsupport_haagRuelleBaseAmp_spatialPart_subset m M hm hM f
      ⟨q, tsupport_haagRuelleDerivBaseAmp_subset m M hm hM f hq, rfl⟩)
    r hr l k N

lemma spacelike_velocityConeCutoffs_of_radius {m : ℝ} (hm : 0 < m)
    {f₁ f₂ : SmoothWavepacket} {d_sep r : ℝ} (hr : 0 < r) (hd : 5 * r ≤ d_sep)
    (h_sep : ∀ v₁ ∈ velocitySupport m f₁, ∀ v₂ ∈ velocitySupport m f₂, d_sep ≤ ‖v₁ - v₂‖)
    {t : ℝ} (ht : 1 ≤ |t|) {x y : Fin 1 → Fin 4 → ℝ}
    (hx : x ∈ tsupport (velocityConeCutoff m hm f₁ r hr t))
    (hy : y ∈ tsupport (velocityConeCutoff m hm f₂ r hr t)) :
    minkowskiInner (x 0 - y 0) (x 0 - y 0) < 0 := by
  obtain ⟨hx0, v₁, hv₁, hxsp⟩ := tsupport_velocityConeCutoff_large_time hm f₁ r hr ht hx
  obtain ⟨hy0, v₂, hv₂, hysp⟩ := tsupport_velocityConeCutoff_large_time hm f₂ r hr ht hy
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ht
  have h_time_le : |x 0 0 - y 0 0| ≤ 2 * r * |t| := by
    have htri : |x 0 0 - y 0 0| ≤ |x 0 0 - t| + |y 0 0 - t| := by
      have heq : x 0 0 - y 0 0 = (x 0 0 - t) - (y 0 0 - t) := by ring
      rw [heq]
      exact abs_sub _ _
    linarith
  have h_sp_ge : (d_sep - 2 * r) * |t| ≤ ‖spatialPart (x 0) - spatialPart (y 0)‖ := by
    have hv := h_sep v₁ hv₁ v₂ hv₂
    have htv : d_sep * |t| ≤ ‖t • v₁ - t • v₂‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      calc d_sep * |t| = |t| * d_sep := mul_comm _ _
        _ ≤ |t| * ‖v₁ - v₂‖ := mul_le_mul_of_nonneg_left hv ht_pos.le
    have htri : ‖t • v₁ - t • v₂‖ ≤
        ‖spatialPart (x 0) - t • v₁‖ + ‖spatialPart (x 0) - spatialPart (y 0)‖ +
          ‖spatialPart (y 0) - t • v₂‖ := by
      have heq : t • v₁ - t • v₂ =
          -(spatialPart (x 0) - t • v₁) + (spatialPart (x 0) - spatialPart (y 0)) +
            (spatialPart (y 0) - t • v₂) := by
        abel
      rw [heq]
      calc ‖-(spatialPart (x 0) - t • v₁) + (spatialPart (x 0) - spatialPart (y 0)) +
              (spatialPart (y 0) - t • v₂)‖
          ≤ ‖-(spatialPart (x 0) - t • v₁) + (spatialPart (x 0) - spatialPart (y 0))‖ +
              ‖spatialPart (y 0) - t • v₂‖ := norm_add_le _ _
        _ ≤ (‖-(spatialPart (x 0) - t • v₁)‖ + ‖spatialPart (x 0) - spatialPart (y 0)‖) +
              ‖spatialPart (y 0) - t • v₂‖ := by
            linarith [norm_add_le (-(spatialPart (x 0) - t • v₁))
              (spatialPart (x 0) - spatialPart (y 0))]
        _ = _ := by rw [norm_neg]
    linarith
  have h_gap : 2 * r * |t| < (d_sep - 2 * r) * |t| := by
    have : 2 * r < d_sep - 2 * r := by linarith
    exact mul_lt_mul_of_pos_right this ht_pos
  have h_time_sq : (x 0 0 - y 0 0) ^ 2 ≤ (2 * r * |t|) ^ 2 := by
    rw [← sq_abs (x 0 0 - y 0 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) h_time_le 2
  have h_strict_sq : (2 * r * |t|) ^ 2 < ((d_sep - 2 * r) * |t|) ^ 2 := by
    have h_l_nn : 0 ≤ 2 * r * |t| := by positivity
    nlinarith
  have h_sp_sq : ((d_sep - 2 * r) * |t|) ^ 2 ≤
      ‖spatialPart (x 0 - y 0)‖ ^ 2 := by
    have h_eq : spatialPart (x 0 - y 0) = spatialPart (x 0) - spatialPart (y 0) := by
      ext j; simp [spatialPart]
    rw [h_eq]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) ht_pos.le) h_sp_ge 2
  have h_eucl := sum_sq_fin3_ge_pi_norm_sq (spatialPart (x 0 - y 0))
  have hm_eq : minkowskiInner (x 0 - y 0) (x 0 - y 0) =
      (x 0 0 - y 0 0) ^ 2 -
        (spatialPart (x 0 - y 0) 0 ^ 2 + spatialPart (x 0 - y 0) 1 ^ 2 +
          spatialPart (x 0 - y 0) 2 ^ 2) := by
    rw [minkowskiInner_explicit]
    simp [spatialPart]
    ring
  rw [hm_eq]
  linarith

theorem exists_spacelike_cores_of_velocityDisjoint {m M : ℝ} (hm : 0 < m) (hM : m < M)
    {f₁ f₂ : SmoothWavepacket} (hdisj : VelocityDisjoint m f₁ f₂) :
    ∃ (r : ℝ) (hr : 0 < r) (T₀ : ℝ), 0 < T₀ ∧
      ∀ (t : ℝ), T₀ ≤ |t| →
        ∀ x ∈ tsupport (haagRuelleCoreTestFn m M hm hM f₁ r hr t :
                (Fin 1 → Fin 4 → ℝ) → ℂ) ∪
              tsupport (haagRuelleDerivCoreTestFn m M hm hM f₁ r hr t :
                (Fin 1 → Fin 4 → ℝ) → ℂ),
        ∀ y ∈ tsupport (haagRuelleCoreTestFn m M hm hM f₂ r hr t :
                (Fin 1 → Fin 4 → ℝ) → ℂ) ∪
              tsupport (haagRuelleDerivCoreTestFn m M hm hM f₂ r hr t :
                (Fin 1 → Fin 4 → ℝ) → ℂ),
          minkowskiInner (x 0 - y 0) (x 0 - y 0) < 0 := by
  obtain ⟨d_sep, hd_pos, h_sep⟩ := exists_pos_sep_of_velocityDisjoint hm hdisj
  let r : ℝ := d_sep / 6
  have hr : 0 < r := by positivity
  refine ⟨r, hr, 1, zero_lt_one, fun t ht x hx y hy => ?_⟩
  have hx' : x ∈ tsupport (velocityConeCutoff m hm f₁ r hr t) := by
    rcases hx with hx1 | hx2
    · exact tsupport_timeModCoreTestFn_subset hm f₁ _ _ _ r hr t hx1
    · exact tsupport_timeModCoreTestFn_subset hm f₁ _ _ _ r hr t hx2
  have hy' : y ∈ tsupport (velocityConeCutoff m hm f₂ r hr t) := by
    rcases hy with hy1 | hy2
    · exact tsupport_timeModCoreTestFn_subset hm f₂ _ _ _ r hr t hy1
    · exact tsupport_timeModCoreTestFn_subset hm f₂ _ _ _ r hr t hy2
  exact spacelike_velocityConeCutoffs_of_radius hm hr (by dsimp [r]; linarith) h_sep ht hx' hy'

theorem exists_disjoint_nonvanishing_haagRuelle_wavepackets {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    ∃ f₁ f₂ : SmoothWavepacket,
      VelocityDisjoint m f₁ f₂ ∧
        (∀ t : ℝ, haagRuelleTestFn m M hm hM f₁ t ≠ 0 ∧
          haagRuelleTestFn m M hm hM f₂ t ≠ 0) ∧
        (∀ (r : ℝ) (hr : 0 < r), ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ t : ℝ, T₁ ≤ |t| →
          haagRuelleCoreTestFn m M hm hM f₁ r hr t ≠ 0 ∧
          haagRuelleCoreTestFn m M hm hM f₂ r hr t ≠ 0) := by
  let f₁ : SmoothWavepacket := bumpWavepacket 0 (m / 4) (by positivity)
  let c₂ : Fin 3 → ℝ := Pi.single 0 (2 * m)
  let f₂ : SmoothWavepacket := bumpWavepacket c₂ (m / 4) (by positivity)
  have hdisj : VelocityDisjoint m f₁ f₂ := by
    unfold VelocityDisjoint
    rw [Set.disjoint_left]
    intro v hv1 hv2
    rcases hv1 with ⟨p, hp, rfl⟩
    rcases hv2 with ⟨q, hq, h_eq⟩
    have hp_ball := tsupport_bumpWavepacket_subset 0 (m / 4) (by positivity) hp
    rw [Metric.mem_closedBall, dist_zero_right] at hp_ball
    have hq_ball := tsupport_bumpWavepacket_subset c₂ (m / 4) (by positivity) hq
    rw [Metric.mem_closedBall, dist_eq_norm] at hq_ball
    have hp0 : p 0 ≤ m / 2 := by
      have h1 : ‖p 0‖ ≤ m / 2 := (norm_le_pi_norm p 0).trans (by linarith)
      rw [Real.norm_eq_abs] at h1
      exact le_trans (le_abs_self _) h1
    have hv1_le : velocityVec m p 0 ≤ 1 / 2 := by
      dsimp [velocityVec, Pi.smul_apply, smul_eq_mul]
      have he_ge : m ≤ massShellEnergy m p := massShellEnergy_ge_mass hm p
      have he_pos : 0 < massShellEnergy m p := massShellEnergy_pos hm p
      calc (massShellEnergy m p)⁻¹ * p 0
          ≤ (massShellEnergy m p)⁻¹ * (m / 2) :=
            mul_le_mul_of_nonneg_left hp0 (inv_pos.mpr he_pos).le
        _ ≤ m⁻¹ * (m / 2) :=
            mul_le_mul_of_nonneg_right (inv_anti₀ hm he_ge) (by positivity)
        _ = 1 / 2 := by field_simp [hm.ne']
    have hq0_ge : 3 * m / 2 ≤ q 0 := by
      have h1 : ‖(q - c₂) 0‖ ≤ m / 2 := (norm_le_pi_norm (q - c₂) 0).trans (by linarith)
      simp only [Pi.sub_apply, c₂, Pi.single_eq_same, Real.norm_eq_abs] at h1
      linarith [abs_le.mp h1]
    have hq1_le : |q 1| ≤ m / 2 := by
      have h1 : ‖(q - c₂) 1‖ ≤ m / 2 := (norm_le_pi_norm (q - c₂) 1).trans (by linarith)
      simp only [Pi.sub_apply, c₂, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), sub_zero,
        Real.norm_eq_abs] at h1
      exact h1
    have hq2_le : |q 2| ≤ m / 2 := by
      have h1 : ‖(q - c₂) 2‖ ≤ m / 2 := (norm_le_pi_norm (q - c₂) 2).trans (by linarith)
      simp only [Pi.sub_apply, c₂, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), sub_zero,
        Real.norm_eq_abs] at h1
      exact h1
    have he_lt : massShellEnergy m q < 2 * q 0 := by
      have he_sq : massShellEnergy m q ^ 2 = m ^ 2 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
        rw [massShellEnergy_sq m q, massShellSpatialSq]
        ring
      have h1_sq : q 1 ^ 2 ≤ (m / 2) ^ 2 := by
        rw [← sq_abs (q 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hq1_le 2
      have h2_sq : q 2 ^ 2 ≤ (m / 2) ^ 2 := by
        rw [← sq_abs (q 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hq2_le 2
      have h_sq_lt : massShellEnergy m q ^ 2 < (2 * q 0) ^ 2 := by
        nlinarith [sq_nonneg m, sq_nonneg (q 0)]
      have he_pos : 0 < massShellEnergy m q := massShellEnergy_pos hm q
      nlinarith
    have hv2_gt : 1 / 2 < velocityVec m q 0 := by
      dsimp [velocityVec, Pi.smul_apply, smul_eq_mul]
      have he_pos : 0 < massShellEnergy m q := massShellEnergy_pos hm q
      have h1 : 1 / 2 * massShellEnergy m q < q 0 := by linarith
      calc 1 / 2 = (1 / 2 * massShellEnergy m q) * (massShellEnergy m q)⁻¹ := by
            field_simp [he_pos.ne']
        _ < q 0 * (massShellEnergy m q)⁻¹ :=
            mul_lt_mul_of_pos_right h1 (inv_pos.mpr he_pos)
        _ = (massShellEnergy m q)⁻¹ * q 0 := mul_comm _ _
    have h0_eq : velocityVec m p 0 = velocityVec m q 0 := congrFun h_eq.symm 0
    linarith
  have h_eval : ∀ (f : SmoothWavepacket) (k : Fin 3 → ℝ) (hk : f.amp k = 1),
      (∀ t : ℝ, haagRuelleTestFn m M hm hM f t ≠ 0) ∧
      (∀ (r : ℝ) (hr : 0 < r), ∃ T₁ : ℝ, 0 < T₁ ∧ ∀ t : ℝ, T₁ ≤ |t| →
        haagRuelleCoreTestFn m M hm hM f r hr t ≠ 0) := by
    intro f k hk
    refine ⟨fun t h0 => ?_, fun r hr => ?_⟩
    · have h1 : minkowskiFourier (haagRuelleTestFn m M hm hM f t) (fun _ => -massShellVec m k) =
          1 := by
        rw [minkowskiFourier_haagRuelleTestFn_massShell, hk]
      rw [h0] at h1
      have h2 : minkowskiFourier (0 : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
          (fun _ => -massShellVec m k) = 0 := by
        rw [← minkowskiFourierCLM_apply, map_zero]
        rfl
      rw [h2] at h1
      exact zero_ne_one h1
    · have h_with := schwartz_withSeminorms ℝ (Fin 1 → Fin 4 → ℝ) ℂ
      let T_real := (minkowskiFourierCLM 1).toLinearMap.restrictScalars ℝ
      let q_sem : Seminorm ℝ (SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :=
        (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ (0, 0)).comp T_real
      have hq_cont : Continuous q_sem :=
        (h_with.continuous_seminorm (0, 0)).comp (minkowskiFourierCLM 1).continuous
      obtain ⟨s, C₀, _, hq_le⟩ := Seminorm.bound_of_continuous h_with q_sem hq_cont
      have h_dec : ∀ p : ℕ × ℕ, ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ t : ℝ,
          SchwartzMap.seminorm ℝ p.1 p.2 (haagRuelleTailTestFn m M hm hM f r hr t) *
            (1 + |t|) ≤ C_p := fun p => by
        simpa [pow_one] using schwartzSeminorm_haagRuelleTailTestFn_rapid_decay m M hm hM f r hr
          p.1 p.2 1
      choose C_p hCp_nn hCp_bd using h_dec
      let C_sup : ℝ := ∑ p ∈ s, C_p p
      have hCsup_nn : 0 ≤ C_sup := Finset.sum_nonneg fun p _ => hCp_nn p
      let C_tot : ℝ := (C₀ : ℝ) * C_sup
      have hCtot_nn : 0 ≤ C_tot := mul_nonneg (NNReal.coe_nonneg _) hCsup_nn
      let T₁ : ℝ := max 1 (2 * C_tot)
      have hT1_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨T₁, hT1_pos, fun t ht h0 => ?_⟩
      have ht_big : 2 * C_tot < 1 + |t| := by
        have h1 : 2 * C_tot ≤ T₁ := le_max_right _ _
        linarith
      have h_tail_pt : ‖minkowskiFourier (haagRuelleTailTestFn m M hm hM f r hr t)
          (fun _ => -massShellVec m k)‖ ≤ C_tot * (1 + |t|)⁻¹ := by
        have h_pt : ‖minkowskiFourier (haagRuelleTailTestFn m M hm hM f r hr t)
            (fun _ => -massShellVec m k)‖ ≤
            SchwartzMap.seminorm ℝ 0 0
              (minkowskiFourierCLM 1 (haagRuelleTailTestFn m M hm hM f r hr t)) := by
          rw [← minkowskiFourierCLM_apply]
          have h_s := (minkowskiFourierCLM 1 (haagRuelleTailTestFn m M hm hM f r hr t)).le_seminorm
            ℝ 0 0 (fun _ => -massShellVec m k)
          simpa [norm_iteratedFDeriv_zero, pow_zero, one_mul] using h_s
        have h_q : SchwartzMap.seminorm ℝ 0 0
              (minkowskiFourierCLM 1 (haagRuelleTailTestFn m M hm hM f r hr t)) ≤
            (C₀ : ℝ) * (s.sup (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ))
              (haagRuelleTailTestFn m M hm hM f r hr t) := by
          have h_le := hq_le (haagRuelleTailTestFn m M hm hM f r hr t)
          exact le_trans h_le (le_of_eq (NNReal.smul_def _ _))
        have h_sup : (s.sup (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ))
              (haagRuelleTailTestFn m M hm hM f r hr t) ≤ C_sup * (1 + |t|)⁻¹ := by
          have ht_pos : 0 < 1 + |t| := by positivity
          refine Seminorm.finset_sup_apply_le
            (mul_nonneg hCsup_nn (inv_nonneg.mpr ht_pos.le)) fun p hp => ?_
          rw [SchwartzMap.schwartzSeminormFamily_apply, le_mul_inv_iff₀ ht_pos]
          calc SchwartzMap.seminorm ℝ p.1 p.2 (haagRuelleTailTestFn m M hm hM f r hr t) *
                (1 + |t|)
              ≤ C_p p := hCp_bd p t
            _ ≤ C_sup := Finset.single_le_sum (fun p' _ => hCp_nn p') hp
        calc ‖minkowskiFourier (haagRuelleTailTestFn m M hm hM f r hr t)
              (fun _ => -massShellVec m k)‖
            ≤ (C₀ : ℝ) * (s.sup (schwartzSeminormFamily ℝ (Fin 1 → Fin 4 → ℝ) ℂ))
                (haagRuelleTailTestFn m M hm hM f r hr t) := h_pt.trans h_q
          _ ≤ (C₀ : ℝ) * (C_sup * (1 + |t|)⁻¹) :=
              mul_le_mul_of_nonneg_left h_sup (NNReal.coe_nonneg _)
          _ = C_tot * (1 + |t|)⁻¹ := by ring
      have h_lt_half : ‖minkowskiFourier (haagRuelleTailTestFn m M hm hM f r hr t)
          (fun _ => -massShellVec m k)‖ < 1 / 2 := by
        have ht_pos : 0 < 1 + |t| := by positivity
        have h1 : C_tot * (1 + |t|)⁻¹ < 1 / 2 := by
          rw [mul_comm, inv_mul_lt_iff₀ ht_pos]
          linarith
        exact h_tail_pt.trans_lt h1
      have h_core_eq : minkowskiFourier (haagRuelleCoreTestFn m M hm hM f r hr t)
            (fun _ => -massShellVec m k) =
          1 - minkowskiFourier (haagRuelleTailTestFn m M hm hM f r hr t)
            (fun _ => -massShellVec m k) := by
        have h_add := haagRuelleTestFn_eq_core_add_tail m M hm hM f r hr t
        have h_sub : haagRuelleCoreTestFn m M hm hM f r hr t =
            haagRuelleTestFn m M hm hM f t - haagRuelleTailTestFn m M hm hM f r hr t := by
          rw [h_add]
          abel
        rw [h_sub, ← minkowskiFourierCLM_apply, map_sub, _root_.sub_apply,
          minkowskiFourierCLM_apply, minkowskiFourierCLM_apply,
          minkowskiFourier_haagRuelleTestFn_massShell, hk]
      rw [h0, ← minkowskiFourierCLM_apply, map_zero] at h_core_eq
      change (0 : ℂ) = 1 - minkowskiFourier (haagRuelleTailTestFn m M hm hM f r hr t)
          (fun _ => -massShellVec m k) at h_core_eq
      have h_eq1 : minkowskiFourier (haagRuelleTailTestFn m M hm hM f r hr t)
          (fun _ => -massShellVec m k) = 1 := by
        exact (sub_eq_zero.mp h_core_eq.symm).symm
      rw [h_eq1, norm_one] at h_lt_half
      norm_num at h_lt_half
  obtain ⟨h1_full, h1_core⟩ := h_eval f₁ 0 (bumpWavepacket_apply_center 0 (m / 4) (by positivity))
  obtain ⟨h2_full, h2_core⟩ := h_eval f₂ c₂ (bumpWavepacket_apply_center c₂ (m / 4) (by positivity))
  refine ⟨f₁, f₂, hdisj, fun t => ⟨h1_full t, h2_full t⟩, fun r hr => ?_⟩
  obtain ⟨T₁, hT1_pos, h1⟩ := h1_core r hr
  obtain ⟨T₂, hT2_pos, h2⟩ := h2_core r hr
  refine ⟨max T₁ T₂, lt_of_lt_of_le hT1_pos (le_max_left _ _), fun t ht =>
    ⟨h1 t ((le_max_left _ _).trans ht), h2 t ((le_max_right _ _).trans ht)⟩⟩

def posMassShell (m : ℝ) : Set (Fin 4 → ℝ) :=
  { P | 0 < P 0 ∧ minkowskiInner P P = m ^ 2 }

def continuumCone (M : ℝ) : Set (Fin 4 → ℝ) :=
  { P | 0 < P 0 ∧ M ^ 2 ≤ minkowskiInner P P }

def excitedMassSpectrum (m M : ℝ) : Set (Fin 4 → ℝ) :=
  posMassShell m ∪ continuumCone M

def massGapSpectrum (m M : ℝ) : Set (Fin 4 → ℝ) :=
  ({0} : Set (Fin 4 → ℝ)) ∪ excitedMassSpectrum m M

def massGapSpectralRegion (m M : ℝ) (n : ℕ) : Set (Fin n → Fin 4 → ℝ) :=
  { p | (∑ i, p i = 0) ∧ ∀ k : Fin n, partial_sum_p n p k ∈ massGapSpectrum m M }

lemma zero_mem_massGapSpectrum (m M : ℝ) :
    (0 : Fin 4 → ℝ) ∈ massGapSpectrum m M :=
  Or.inl rfl

lemma zero_mem_massGapSpectralRegion (m M : ℝ) (n : ℕ) :
    (0 : Fin n → Fin 4 → ℝ) ∈ massGapSpectralRegion m M n := by
  refine ⟨by simp, fun k => ?_⟩
  simp only [partial_sum_p, Pi.zero_apply, Finset.sum_const_zero]
  exact zero_mem_massGapSpectrum m M

lemma massShellVec_mem_posMassShell {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    massShellVec m p ∈ posMassShell m :=
  ⟨massShellEnergy_pos hm p, minkowskiInner_massShellVec_self m p⟩

lemma mem_posMassShell_energy_ge {m : ℝ} (hm : 0 < m) {P : Fin 4 → ℝ}
    (hP : P ∈ posMassShell m) :
    m ≤ P 0 := by
  have h0 : 0 < P 0 := hP.1
  have hm_sq : minkowskiInner P P = m ^ 2 := hP.2
  rw [minkowskiInner_explicit] at hm_sq
  have h_sq : m ^ 2 ≤ (P 0) ^ 2 := by
    nlinarith [sq_nonneg (P 1), sq_nonneg (P 2), sq_nonneg (P 3)]
  nlinarith

lemma mem_continuumCone_energy_ge {M : ℝ} (hM0 : 0 < M) {P : Fin 4 → ℝ}
    (hP : P ∈ continuumCone M) :
    M ≤ P 0 := by
  have h0 : 0 < P 0 := hP.1
  have hM_sq : M ^ 2 ≤ minkowskiInner P P := hP.2
  rw [minkowskiInner_explicit] at hM_sq
  have h_sq : M ^ 2 ≤ (P 0) ^ 2 := by
    nlinarith [sq_nonneg (P 1), sq_nonneg (P 2), sq_nonneg (P 3)]
  nlinarith

lemma mem_excitedMassSpectrum_bounds {m M : ℝ} (hm : 0 < m) (hM : m < M)
    {P : Fin 4 → ℝ} (hP : P ∈ excitedMassSpectrum m M) :
    m ≤ P 0 ∧ m ^ 2 ≤ minkowskiInner P P := by
  rcases hP with h1 | h2
  · exact ⟨mem_posMassShell_energy_ge hm h1, le_of_eq h1.2.symm⟩
  · have hM0 : 0 < M := lt_trans hm hM
    have hm_le_M : m ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hm.le hM.le 2
    exact ⟨le_trans hM.le (mem_continuumCone_energy_ge hM0 h2), le_trans hm_le_M h2.2⟩

lemma mem_massGapSpectrum_energy_nonneg {m M : ℝ} (hm : 0 < m) (hM : m < M)
    {P : Fin 4 → ℝ} (hP : P ∈ massGapSpectrum m M) :
    0 ≤ P 0 := by
  rcases hP with h0 | hex
  · rw [Set.mem_singleton_iff.mp h0]
    simp
  · exact le_trans hm.le (mem_excitedMassSpectrum_bounds hm hM hex).1

lemma massGapSpectrum_subset_closure_forward_light_cone {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    massGapSpectrum m M ⊆ closure forward_light_cone := by
  rw [closure_forward_light_cone_eq]
  intro P hP
  rcases hP with h0 | hex
  · rw [Set.mem_singleton_iff.mp h0]
    exact ⟨le_rfl, by simp [minkowskiInner_explicit]⟩
  · have hb := mem_excitedMassSpectrum_bounds hm hM hex
    exact ⟨le_trans hm.le hb.1, le_trans (sq_nonneg m) hb.2⟩

lemma massGapSpectralRegion_subset_spectralRegion {m M : ℝ} (hm : 0 < m) (hM : m < M) (n : ℕ) :
    massGapSpectralRegion m M n ⊆ spectralRegion n := by
  intro p hp
  exact ⟨hp.1, fun k => massGapSpectrum_subset_closure_forward_light_cone hm hM (hp.2 k)⟩

def MassGapSpectrumCondition {ι : Type*} (m M : ℝ) (W : WightmanFamily ι) : Prop :=
  ∀ (n : ℕ) (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
    (∃ U : Set (Fin n → Fin 4 → ℝ), IsOpen U ∧ massGapSpectralRegion m M n ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier f p = 0) → W n α f = 0

theorem MassGapSpectrumCondition.toSpectrumCondition {ι : Type*}
    {m M : ℝ} (hm : 0 < m) (hM : m < M) {W : WightmanFamily ι}
    (hgap : MassGapSpectrumCondition m M W) :
    SpectrumCondition W := by
  intro n α f ⟨U, hU_open, hU_sub, hU_zero⟩
  exact hgap n α f ⟨U, hU_open,
    (massGapSpectralRegion_subset_spectralRegion hm hM n).trans hU_sub, hU_zero⟩

lemma left_castAdd_sum_mem_massGapSpectrum {m M : ℝ} {j k : ℕ} (hj : 0 < j)
    {p : Fin (j + k) → Fin 4 → ℝ} (hp : p ∈ massGapSpectralRegion m M (j + k)) :
    (∑ s : Fin j, p (Fin.castAdd k s)) ∈ massGapSpectrum m M := by
  let m₀ : Fin (j + k) := ⟨j - 1, by omega⟩
  have h_eq : (∑ s : Fin j, p (Fin.castAdd k s)) = partial_sum_p (j + k) p m₀ := by
    dsimp [partial_sum_p]
    rw [Finset.sum_filter, Fin.sum_univ_add]
    have h1 : (∑ s : Fin j, if Fin.castAdd k s ≤ m₀ then p (Fin.castAdd k s) else 0) =
        ∑ s : Fin j, p (Fin.castAdd k s) := by
      refine Finset.sum_congr rfl fun s _ => ite_eq_left ?_
      rw [Fin.le_iff_val_le_val]
      dsimp [m₀]
      omega
    have h2 : (∑ u : Fin k, if Fin.natAdd j u ≤ m₀ then p (Fin.natAdd j u) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ => ite_eq_right ?_
      rw [Fin.le_iff_val_le_val]
      dsimp [m₀]
      omega
    rw [h1, h2, add_zero]
  rw [h_eq]
  exact hp.2 m₀

theorem wightmanSchwartzVec_eq_zero_of_fourier_zero_near_massGapSpectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {m M : ℝ}
    (hgap : MassGapSpectrumCondition m M WData.W) (k : ℕ) (α : Fin k → ι)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (hsupp : ∃ V : Set (Fin k → Fin 4 → ℝ), IsOpen V ∧
      { q : Fin k → Fin 4 → ℝ | -(∑ i : Fin k, q i) ∈ massGapSpectrum m M } ⊆ V ∧
      ∀ q ∈ V, minkowskiFourier F q = 0) :
    wightmanSchwartzVec WData k α F = 0 := by
  rcases hsupp with ⟨V, hV_open, hV_sub, hV_zero⟩
  by_cases hk : k = 0
  · subst hk
    have h0_mem : (0 : Fin 0 → Fin 4 → ℝ) ∈
        { q : Fin 0 → Fin 4 → ℝ | -(∑ i : Fin 0, q i) ∈ massGapSpectrum m M } := by
      simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, neg_zero]
      exact zero_mem_massGapSpectrum m M
    have h0 : minkowskiFourier F 0 = 0 := hV_zero 0 (hV_sub h0_mem)
    have h_all : ∀ q : Fin 0 → Fin 4 → ℝ, minkowskiFourier F q =
        minkowskiFourier (0 : SchwartzMap (Fin 0 → Fin 4 → ℝ) ℂ) q := by
      intro q
      rw [Subsingleton.elim q 0, h0]
      simp [minkowskiFourier]
    have hF0 : F = 0 := minkowskiFourier_injective h_all
    rw [hF0, map_zero]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    rw [← inner_self_eq_zero (𝕜 := ℂ), inner_wightmanSchwartzVec]
    refine Finset.sum_eq_zero fun β _ => ?_
    let π_L : (Fin (k + k) → Fin 4 → ℝ) →L[ℝ] (Fin k → Fin 4 → ℝ) := -(concatProjLeftCLM k k)
    let U : Set (Fin (k + k) → Fin 4 → ℝ) := π_L ⁻¹' V
    have hU_open : IsOpen U := hV_open.preimage π_L.continuous
    have hU_sub : massGapSpectralRegion m M (k + k) ⊆ U := by
      intro p hp
      refine hV_sub ?_
      have h_sum_eq : -(∑ i : Fin k, π_L p i) = ∑ s : Fin k, p (Fin.castAdd k s) := by
        change -(∑ i : Fin k, -(p (Fin.castAdd k (Fin.rev i)))) = _
        simp only [Finset.sum_neg_distrib, neg_neg]
        exact Equiv.sum_comp Fin.revPerm (fun s : Fin k => p (Fin.castAdd k s))
      rw [Set.mem_ofPred_eq, h_sum_eq]
      exact left_castAdd_sum_mem_massGapSpectrum hk_pos hp
    have hW0 : WData.W (k + k) (Fin.append (β ∘ Fin.rev) α)
        (borchersConcatSchwartz k k F F) = 0 := by
      refine hgap (k + k) (Fin.append (β ∘ Fin.rev) α) _ ⟨U, hU_open, hU_sub, fun p hp => ?_⟩
      rw [minkowskiFourier_borchersProduct_eq k k F F _
        (borchersConcatSchwartz_apply k k F F) p]
      have hL0 : minkowskiFourier F (fun i => -p (Fin.castAdd k (Fin.rev i))) = 0 :=
        hV_zero (π_L p) hp
      rw [hL0, star_zero, zero_mul]
    rw [hW0, mul_zero]

theorem wightmanSchwartzVec_eq_of_fourier_eq_near_massGapSpectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) {m M : ℝ}
    (hgap : MassGapSpectrumCondition m M WData.W) (k : ℕ) (α : Fin k → ι)
    (F₁ F₂ : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (h_eq : ∃ V : Set (Fin k → Fin 4 → ℝ), IsOpen V ∧
      { q : Fin k → Fin 4 → ℝ | -(∑ i : Fin k, q i) ∈ massGapSpectrum m M } ⊆ V ∧
      ∀ q ∈ V, minkowskiFourier F₁ q = minkowskiFourier F₂ q) :
    wightmanSchwartzVec WData k α F₁ = wightmanSchwartzVec WData k α F₂ := by
  rw [← sub_eq_zero, ← map_sub]
  rcases h_eq with ⟨V, hV_open, hV_sub, hV_eq⟩
  refine wightmanSchwartzVec_eq_zero_of_fourier_zero_near_massGapSpectrum WData hgap k α
    (F₁ - F₂) ⟨V, hV_open, hV_sub, fun q hq => ?_⟩
  rw [← minkowskiFourierCLM_apply, map_sub, _root_.sub_apply, minkowskiFourierCLM_apply,
    minkowskiFourierCLM_apply, hV_eq q hq, sub_self]

structure IsolatedMassShellData {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (m M : ℝ) (η : ℂ) where
  hm : 0 < m
  hM : m < M
  wightman : GeneralWightmanAxiomsWithUniqueVacuum R S η
  locality : LocalCommutativity η wightman.WData.W
  massGap : MassGapSpectrumCondition m M wightman.WData.W
  C_shell : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ
  hC : MassShellCoeffData m C_shell
  mode : MassShellModeData R S m η C_shell
  dual_w : Fin mode.ν → (Fin 3 → ℝ) → ι → ℂ
  contDiff_dual_w : ∀ (s : Fin mode.ν) (α : ι),
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => dual_w s p α)
  dual_orthonormal : ∀ (s₁ s₂ : Fin mode.ν) (p : Fin 3 → ℝ),
    ∑ α : ι, mode.w s₁ p α * dual_w s₂ p α = if s₁ = s₂ then 1 else 0
  twoPoint_shell : ∀ (β : Fin 2 → ι) (F : SchwartzMap (Fin 2 → Fin 4 → ℝ) ℂ),
    (∃ U : Set (Fin 2 → Fin 4 → ℝ), IsOpen U ∧
      { p : Fin 2 → Fin 4 → ℝ |
          p 0 + p 1 = 0 ∧ (p 0 = 0 ∨ p 0 ∈ continuumCone M) } ⊆ U ∧
      ∀ p ∈ U, minkowskiFourier F p = 0) →
    wightman.WData.W 2 β F = massShellTwoPointW m C_shell hC 2 β F

namespace IsolatedMassShellData

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : HolomorphicLorentzRep ι} {S : StarStructure R}
  {m M : ℝ} {η : ℂ}

abbrev Hilbert (D : IsolatedMassShellData R S m M η) : Type _ :=
  WightmanHilbert D.wightman.WData

def vacuum (D : IsolatedMassShellData R S m M η) : D.Hilbert :=
  wightmanVacuum D.wightman.WData

def translate (D : IsolatedMassShellData R S m M η) (a : Fin 4 → ℝ) :
    D.Hilbert →L[ℂ] D.Hilbert :=
  wightmanTranslate D.wightman.WData D.wightman.translationInvariant a

theorem permLocality (D : IsolatedMassShellData R S m M η) :
    PermSpacelikeLocality η D.wightman.WData.W :=
  PermSpacelikeLocality.of_localCommutativity D.locality

@[simp]
theorem inner_vacuum_self (D : IsolatedMassShellData R S m M η) :
    ⟪D.vacuum, D.vacuum⟫_ℂ = 1 :=
  inner_wightmanVacuum_self_of_normalized D.wightman.WData D.wightman.vacuumNormalized

@[simp]
theorem norm_vacuum (D : IsolatedMassShellData R S m M η) :
    ‖D.vacuum‖ = 1 :=
  norm_wightmanVacuum_of_normalized D.wightman.WData D.wightman.vacuumNormalized

theorem eq_smul_vacuum_of_translate_fixed (D : IsolatedMassShellData R S m M η)
    {Ψ : D.Hilbert} (hfixed : ∀ a : Fin 4 → ℝ, D.translate a Ψ = Ψ) :
    Ψ = ⟪D.vacuum, Ψ⟫_ℂ • D.vacuum :=
  D.wightman.vacuumUnique Ψ hfixed

end IsolatedMassShellData

def prependHeadLM (k : ℕ) :
    (Fin (k + 1) → Fin 4 → ℝ) →ₗ[ℝ] (Fin 1 → Fin 4 → ℝ) where
  toFun x _ := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def prependHeadCLM (k : ℕ) :
    (Fin (k + 1) → Fin 4 → ℝ) →L[ℝ] (Fin 1 → Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (prependHeadLM k)

@[simp]
lemma prependHeadCLM_apply (k : ℕ) (x : Fin (k + 1) → Fin 4 → ℝ) (i : Fin 1) :
    prependHeadCLM k x i = x 0 := rfl

lemma opNorm_prependHeadCLM_le_one (k : ℕ) : ‖prependHeadCLM k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ => ?_
  exact norm_le_pi_norm x 0

def prependTailLM (k : ℕ) :
    (Fin (k + 1) → Fin 4 → ℝ) →ₗ[ℝ] (Fin k → Fin 4 → ℝ) where
  toFun x u := x (Fin.succ u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def prependTailCLM (k : ℕ) :
    (Fin (k + 1) → Fin 4 → ℝ) →L[ℝ] (Fin k → Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap (prependTailLM k)

@[simp]
lemma prependTailCLM_apply (k : ℕ) (x : Fin (k + 1) → Fin 4 → ℝ) (u : Fin k) :
    prependTailCLM k x u = x (Fin.succ u) := rfl

lemma opNorm_prependTailCLM_le_one (k : ℕ) : ‖prependTailCLM k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun u => ?_
  exact norm_le_pi_norm x (Fin.succ u)

lemma norm_le_max_prependCLM (k : ℕ) (x : Fin (k + 1) → Fin 4 → ℝ) :
    ‖x‖ ≤ max ‖prependHeadCLM k x‖ ‖prependTailCLM k x‖ := by
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun i => ?_
  refine Fin.cases ?_ ?_ i
  · exact (norm_le_pi_norm (prependHeadCLM k x) 0).trans (le_max_left _ _)
  · intro u
    exact (norm_le_pi_norm (prependTailCLM k x) u).trans (le_max_right _ _)

lemma norm_pow_le_add_prependCLM (k l : ℕ) (x : Fin (k + 1) → Fin 4 → ℝ) :
    ‖x‖ ^ l ≤ ‖prependHeadCLM k x‖ ^ l + ‖prependTailCLM k x‖ ^ l := by
  have h1 := pow_le_pow_left₀ (norm_nonneg x) (norm_le_max_prependCLM k x) l
  rcases le_total ‖prependHeadCLM k x‖ ‖prependTailCLM k x‖ with hle | hle
  · rw [max_eq_right hle] at h1
    exact h1.trans (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) l))
  · rw [max_eq_left hle] at h1
    exact h1.trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) l))

lemma norm_iteratedFDeriv_comp_prependHead_le (k : ℕ)
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (l q : ℕ) (x : Fin (k + 1) → Fin 4 → ℝ) :
    ‖prependHeadCLM k x‖ ^ l *
      ‖iteratedFDeriv ℝ q
        (fun y : Fin (k + 1) → Fin 4 → ℝ => ψ (prependHeadCLM k y)) x‖ ≤
      SchwartzMap.seminorm ℝ l q ψ := by
  let L := prependHeadCLM k
  have hψ_sm : ContDiff ℝ (q : ℕ∞) (ψ : (Fin 1 → Fin 4 → ℝ) → ℂ) :=
    (ψ.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)
  have h_fn : (fun y : Fin (k + 1) → Fin 4 → ℝ => ψ (L y)) =
      (ψ : (Fin 1 → Fin 4 → ℝ) → ℂ) ∘ L := rfl
  rw [h_fn, L.iteratedFDeriv_comp_right hψ_sm x le_rfl]
  have h_c2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ q (ψ : (Fin 1 → Fin 4 → ℝ) → ℂ) (L x)) (fun _ : Fin q => L)
  have h_prod : (∏ _ : Fin q, ‖L‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg L) (fun _ _ => opNorm_prependHeadCLM_le_one k)
  have h_le : ‖(iteratedFDeriv ℝ q (ψ : (Fin 1 → Fin 4 → ℝ) → ℂ) (L x)).compContinuousLinearMap
      (fun _ : Fin q => L)‖ ≤
      ‖iteratedFDeriv ℝ q (ψ : (Fin 1 → Fin 4 → ℝ) → ℂ) (L x)‖ := by
    have h_pnn : 0 ≤ ∏ _ : Fin q, ‖L‖ := Finset.prod_nonneg fun _ _ => norm_nonneg L
    nlinarith [norm_nonneg (iteratedFDeriv ℝ q (ψ : (Fin 1 → Fin 4 → ℝ) → ℂ) (L x))]
  calc ‖L x‖ ^ l * ‖(iteratedFDeriv ℝ q (ψ : (Fin 1 → Fin 4 → ℝ) → ℂ) (L x)
          ).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖L x‖ ^ l * ‖iteratedFDeriv ℝ q (ψ : (Fin 1 → Fin 4 → ℝ) → ℂ) (L x)‖ :=
        mul_le_mul_of_nonneg_left h_le (pow_nonneg (norm_nonneg _) l)
    _ ≤ SchwartzMap.seminorm ℝ l q ψ := SchwartzMap.le_seminorm ℝ l q ψ (L x)

lemma norm_iteratedFDeriv_comp_prependTail_le (k : ℕ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (l q : ℕ) (x : Fin (k + 1) → Fin 4 → ℝ) :
    ‖prependTailCLM k x‖ ^ l *
      ‖iteratedFDeriv ℝ q
        (fun y : Fin (k + 1) → Fin 4 → ℝ => F (prependTailCLM k y)) x‖ ≤
      SchwartzMap.seminorm ℝ l q F := by
  let L := prependTailCLM k
  have hF_sm : ContDiff ℝ (q : ℕ∞) (F : (Fin k → Fin 4 → ℝ) → ℂ) :=
    (F.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)
  have h_fn : (fun y : Fin (k + 1) → Fin 4 → ℝ => F (L y)) =
      (F : (Fin k → Fin 4 → ℝ) → ℂ) ∘ L := rfl
  rw [h_fn, L.iteratedFDeriv_comp_right hF_sm x le_rfl]
  have h_c2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ q (F : (Fin k → Fin 4 → ℝ) → ℂ) (L x)) (fun _ : Fin q => L)
  have h_prod : (∏ _ : Fin q, ‖L‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg L) (fun _ _ => opNorm_prependTailCLM_le_one k)
  have h_le : ‖(iteratedFDeriv ℝ q (F : (Fin k → Fin 4 → ℝ) → ℂ) (L x)).compContinuousLinearMap
      (fun _ : Fin q => L)‖ ≤
      ‖iteratedFDeriv ℝ q (F : (Fin k → Fin 4 → ℝ) → ℂ) (L x)‖ := by
    have h_pnn : 0 ≤ ∏ _ : Fin q, ‖L‖ := Finset.prod_nonneg fun _ _ => norm_nonneg L
    nlinarith [norm_nonneg (iteratedFDeriv ℝ q (F : (Fin k → Fin 4 → ℝ) → ℂ) (L x))]
  calc ‖L x‖ ^ l * ‖(iteratedFDeriv ℝ q (F : (Fin k → Fin 4 → ℝ) → ℂ) (L x)
          ).compContinuousLinearMap (fun _ => L)‖
      ≤ ‖L x‖ ^ l * ‖iteratedFDeriv ℝ q (F : (Fin k → Fin 4 → ℝ) → ℂ) (L x)‖ :=
        mul_le_mul_of_nonneg_left h_le (pow_nonneg (norm_nonneg _) l)
    _ ≤ SchwartzMap.seminorm ℝ l q F := SchwartzMap.le_seminorm ℝ l q F (L x)

def schwartzPrepend (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    SchwartzMap (Fin (k + 1) → Fin 4 → ℝ) ℂ where
  toFun x := ψ (prependHeadCLM k x) * F (prependTailCLM k x)
  smooth' :=
    ((ψ.smooth ⊤).comp (prependHeadCLM k).contDiff).mul
      ((F.smooth ⊤).comp (prependTailCLM k).contDiff)
  decay' l d := by
    let B_val : ℝ := ∑ q ∈ Finset.range (d + 1), (d.choose q : ℝ) *
      (SchwartzMap.seminorm ℝ l q ψ * SchwartzMap.seminorm ℝ 0 (d - q) F +
        SchwartzMap.seminorm ℝ 0 q ψ * SchwartzMap.seminorm ℝ l (d - q) F)
    refine ⟨B_val, fun x => ?_⟩
    let ψL : (Fin (k + 1) → Fin 4 → ℝ) → ℂ := fun y => ψ (prependHeadCLM k y)
    let FR : (Fin (k + 1) → Fin 4 → ℝ) → ℂ := fun y => F (prependTailCLM k y)
    have hψL_sm : ContDiff ℝ (⊤ : ℕ∞) ψL := (ψ.smooth ⊤).comp (prependHeadCLM k).contDiff
    have hFR_sm : ContDiff ℝ (⊤ : ℕ∞) FR := (F.smooth ⊤).comp (prependTailCLM k).contDiff
    have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := ψL) (g := FR) (n := d)
      (N := (⊤ : ℕ∞)) hψL_sm hFR_sm x (WithTop.coe_le_coe.mpr le_top)
    have h_pow := norm_pow_le_add_prependCLM k l x
    calc ‖x‖ ^ l * ‖iteratedFDeriv ℝ d (fun y => ψL y * FR y) x‖
        ≤ (‖prependHeadCLM k x‖ ^ l + ‖prependTailCLM k x‖ ^ l) *
            ∑ q ∈ Finset.range (d + 1),
              (d.choose q : ℝ) * ‖iteratedFDeriv ℝ q ψL x‖ * ‖iteratedFDeriv ℝ (d - q) FR x‖ :=
          mul_le_mul h_pow h_leib (norm_nonneg _)
            (add_nonneg (pow_nonneg (norm_nonneg _) l) (pow_nonneg (norm_nonneg _) l))
      _ = ∑ q ∈ Finset.range (d + 1), (d.choose q : ℝ) *
            ((‖prependHeadCLM k x‖ ^ l * ‖iteratedFDeriv ℝ q ψL x‖) *
              (‖prependTailCLM k x‖ ^ 0 * ‖iteratedFDeriv ℝ (d - q) FR x‖) +
            (‖prependHeadCLM k x‖ ^ 0 * ‖iteratedFDeriv ℝ q ψL x‖) *
              (‖prependTailCLM k x‖ ^ l * ‖iteratedFDeriv ℝ (d - q) FR x‖)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [pow_zero, one_mul]
          ring
      _ ≤ B_val := by
          refine Finset.sum_le_sum fun q _ => ?_
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
          · exact mul_le_mul
              (norm_iteratedFDeriv_comp_prependHead_le k ψ l q x)
              (norm_iteratedFDeriv_comp_prependTail_le k F 0 (d - q) x)
              (by positivity) (apply_nonneg _ _)
          · exact mul_le_mul
              (norm_iteratedFDeriv_comp_prependHead_le k ψ 0 q x)
              (norm_iteratedFDeriv_comp_prependTail_le k F l (d - q) x)
              (by positivity) (apply_nonneg _ _)

@[simp]
lemma schwartzPrepend_apply (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) (x : Fin (k + 1) → Fin 4 → ℝ) :
    schwartzPrepend k ψ F x = ψ (fun _ => x 0) * F (fun u => x (Fin.succ u)) := rfl

lemma seminorm_schwartzPrepend_le (k l d : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    SchwartzMap.seminorm ℝ l d (schwartzPrepend k ψ F) ≤
      ∑ q ∈ Finset.range (d + 1), (d.choose q : ℝ) *
        (SchwartzMap.seminorm ℝ l q ψ * SchwartzMap.seminorm ℝ 0 (d - q) F +
          SchwartzMap.seminorm ℝ 0 q ψ * SchwartzMap.seminorm ℝ l (d - q) F) := by
  let B_val : ℝ := ∑ q ∈ Finset.range (d + 1), (d.choose q : ℝ) *
    (SchwartzMap.seminorm ℝ l q ψ * SchwartzMap.seminorm ℝ 0 (d - q) F +
      SchwartzMap.seminorm ℝ 0 q ψ * SchwartzMap.seminorm ℝ l (d - q) F)
  have hB_nn : 0 ≤ B_val := Finset.sum_nonneg fun q _ =>
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
        (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  refine SchwartzMap.seminorm_le_bound ℝ l d (schwartzPrepend k ψ F) hB_nn fun x => ?_
  let ψL : (Fin (k + 1) → Fin 4 → ℝ) → ℂ := fun y => ψ (prependHeadCLM k y)
  let FR : (Fin (k + 1) → Fin 4 → ℝ) → ℂ := fun y => F (prependTailCLM k y)
  have hψL_sm : ContDiff ℝ (⊤ : ℕ∞) ψL := (ψ.smooth ⊤).comp (prependHeadCLM k).contDiff
  have hFR_sm : ContDiff ℝ (⊤ : ℕ∞) FR := (F.smooth ⊤).comp (prependTailCLM k).contDiff
  have h_leib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := ψL) (g := FR) (n := d)
    (N := (⊤ : ℕ∞)) hψL_sm hFR_sm x (WithTop.coe_le_coe.mpr le_top)
  have h_pow := norm_pow_le_add_prependCLM k l x
  calc ‖x‖ ^ l * ‖iteratedFDeriv ℝ d (schwartzPrepend k ψ F :
          (Fin (k + 1) → Fin 4 → ℝ) → ℂ) x‖
      ≤ (‖prependHeadCLM k x‖ ^ l + ‖prependTailCLM k x‖ ^ l) *
          ∑ q ∈ Finset.range (d + 1),
            (d.choose q : ℝ) * ‖iteratedFDeriv ℝ q ψL x‖ * ‖iteratedFDeriv ℝ (d - q) FR x‖ :=
        mul_le_mul h_pow h_leib (norm_nonneg _)
          (add_nonneg (pow_nonneg (norm_nonneg _) l) (pow_nonneg (norm_nonneg _) l))
    _ = ∑ q ∈ Finset.range (d + 1), (d.choose q : ℝ) *
          ((‖prependHeadCLM k x‖ ^ l * ‖iteratedFDeriv ℝ q ψL x‖) *
            (‖prependTailCLM k x‖ ^ 0 * ‖iteratedFDeriv ℝ (d - q) FR x‖) +
          (‖prependHeadCLM k x‖ ^ 0 * ‖iteratedFDeriv ℝ q ψL x‖) *
            (‖prependTailCLM k x‖ ^ l * ‖iteratedFDeriv ℝ (d - q) FR x‖)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [pow_zero, one_mul]
        ring
    _ ≤ B_val := by
        refine Finset.sum_le_sum fun q _ => ?_
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul
            (norm_iteratedFDeriv_comp_prependHead_le k ψ l q x)
            (norm_iteratedFDeriv_comp_prependTail_le k F 0 (d - q) x)
            (by positivity) (apply_nonneg _ _)
        · exact mul_le_mul
            (norm_iteratedFDeriv_comp_prependHead_le k ψ 0 q x)
            (norm_iteratedFDeriv_comp_prependTail_le k F l (d - q) x)
            (by positivity) (apply_nonneg _ _)

@[simp]
lemma schwartzPrepend_zero_left (k : ℕ) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzPrepend k 0 F = 0 := by
  ext x
  simp

@[simp]
lemma schwartzPrepend_zero_right (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzPrepend k ψ 0 = 0 := by
  ext x
  simp

lemma schwartzPrepend_add_left (k : ℕ) (ψ₁ ψ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzPrepend k (ψ₁ + ψ₂) F = schwartzPrepend k ψ₁ F + schwartzPrepend k ψ₂ F := by
  ext x
  simp [add_mul]

lemma schwartzPrepend_add_right (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F₁ F₂ : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzPrepend k ψ (F₁ + F₂) = schwartzPrepend k ψ F₁ + schwartzPrepend k ψ F₂ := by
  ext x
  simp [mul_add]

lemma schwartzPrepend_sub_left (k : ℕ) (ψ₁ ψ₂ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzPrepend k (ψ₁ - ψ₂) F = schwartzPrepend k ψ₁ F - schwartzPrepend k ψ₂ F := by
  ext x
  simp [sub_mul]

lemma schwartzPrepend_sub_right (k : ℕ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F₁ F₂ : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzPrepend k ψ (F₁ - F₂) = schwartzPrepend k ψ F₁ - schwartzPrepend k ψ F₂ := by
  ext x
  simp [mul_sub]

lemma schwartzPrepend_smul_left (k : ℕ) (c : ℂ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzPrepend k (c • ψ) F = c • schwartzPrepend k ψ F := by
  ext x
  simp [mul_assoc]

lemma schwartzPrepend_smul_right (k : ℕ) (c : ℂ) (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ)
    (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ) :
    schwartzPrepend k ψ (c • F) = c • schwartzPrepend k ψ F := by
  ext x
  simp [mul_left_comm]

@[simp]
lemma momentumWavepacketSchwartz_zero_zero_apply (x : Fin 0 → Fin 4 → ℝ) :
    momentumWavepacketSchwartz 0 0 x = 1 := by
  have h1 := integral_momentumWavepacketSchwartz_zero 0
  rw [integral_fin0] at h1
  rwa [Subsingleton.elim x 0]

@[simp]
lemma schwartzPrepend_zero_vac (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) :
    schwartzPrepend 0 ψ (momentumWavepacketSchwartz 0 0) = ψ := by
  ext x
  rw [schwartzPrepend_apply, momentumWavepacketSchwartz_zero_zero_apply, mul_one]
  have h_eq : (fun _ : Fin 1 => x 0) = x := by
    ext i
    rw [Subsingleton.elim i 0]
  rw [h_eq]

lemma minkowskiFourier_schwartzPrepend (k : ℕ)
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (F : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (q : Fin (k + 1) → Fin 4 → ℝ) :
    minkowskiFourier (schwartzPrepend k ψ F) q =
      minkowskiFourier ψ (fun _ => q 0) * minkowskiFourier F (fun u => q (Fin.succ u)) := by
  let e_split := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Fin 4 → ℝ) 0).symm
  let mp_split := (volume_preserving_piFinSuccAbove
    (fun _ : Fin (k + 1) => Fin 4 → ℝ) 0).symm
  let eu := (MeasurableEquiv.funUnique (Fin 1) (Fin 4 → ℝ)).symm
  let mp_u := (volume_preserving_funUnique (Fin 1) (Fin 4 → ℝ)).symm
  let G_full : (Fin (k + 1) → Fin 4 → ℝ) → ℂ := fun x =>
    schwartzPrepend k ψ F x *
      Complex.exp (-(Complex.I * ((∑ i : Fin (k + 1), minkowskiInner (q i) (x i) : ℝ) : ℂ)))
  let A_fn : (Fin 4 → ℝ) → ℂ := fun y =>
    ψ (fun _ => y) * Complex.exp (-(Complex.I * ((minkowskiInner (q 0) y : ℝ) : ℂ)))
  let B_fn : (Fin k → Fin 4 → ℝ) → ℂ := fun z =>
    F z * Complex.exp (-(Complex.I *
      ((∑ u : Fin k, minkowskiInner (q (Fin.succ u)) (z u) : ℝ) : ℂ)))
  have h_comp : (fun p : (Fin 4 → ℝ) × (Fin k → Fin 4 → ℝ) => G_full (e_split p)) =
      fun p => A_fn p.1 * B_fn p.2 := by
    ext ⟨y, z⟩
    have hy : e_split (y, z) 0 = y := by
      simp [e_split, MeasurableEquiv.piFinSuccAbove]
    have hz : (fun u : Fin k => e_split (y, z) (Fin.succ u)) = z := by
      ext u
      simp [e_split, MeasurableEquiv.piFinSuccAbove]
    have hz_pt : ∀ u : Fin k, e_split (y, z) (Fin.succ u) = z u := congr_fun hz
    dsimp [G_full, A_fn, B_fn]
    rw [hy, hz, Fin.sum_univ_succ]
    simp only [hy, hz_pt]
    have h_exp :
        -(Complex.I *
            ((minkowskiInner (q 0) y +
              ∑ u : Fin k, minkowskiInner (q (Fin.succ u)) (z u) : ℝ) : ℂ)) =
          (-(Complex.I * ((minkowskiInner (q 0) y : ℝ) : ℂ))) +
            (-(Complex.I *
              ((∑ u : Fin k, minkowskiInner (q (Fin.succ u)) (z u) : ℝ) : ℂ))) := by
      push_cast
      ring
    rw [h_exp, Complex.exp_add]
    ring
  have h_lhs : minkowskiFourier (schwartzPrepend k ψ F) q =
      (∫ y : Fin 4 → ℝ, A_fn y) * (∫ z : Fin k → Fin 4 → ℝ, B_fn z) := by
    change ∫ x : Fin (k + 1) → Fin 4 → ℝ, G_full x = _
    rw [← mp_split.integral_comp e_split.measurableEmbedding, h_comp,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod_mul]
  have h_A : minkowskiFourier ψ (fun _ => q 0) = ∫ y : Fin 4 → ℝ, A_fn y := by
    refine Eq.trans (mp_u.integral_comp eu.measurableEmbedding
      (fun x : Fin 1 → Fin 4 → ℝ =>
        ψ x * Complex.exp (-(Complex.I *
          ((∑ i : Fin 1, minkowskiInner (q 0) (x i) : ℝ) : ℂ))))).symm ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have h_eu_val : eu y = fun _ : Fin 1 => y := by
      ext i μ
      rw [Subsingleton.elim i 0]
      rfl
    dsimp [A_fn]
    rw [h_eu_val, Fin.sum_univ_one]
  rw [h_lhs, h_A]
  rfl

lemma minkowskiFourier_schwartzConj_one
    (ψ : SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (q : Fin 1 → Fin 4 → ℝ) :
    minkowskiFourier (schwartzConj ψ) q = star (minkowskiFourier ψ (-q)) := by
  symm
  rw [minkowskiFourier, minkowskiFourier, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [schwartzConj_apply, Complex.star_def, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [Fin.sum_univ_one, Pi.neg_apply, minkowskiInner_explicit, neg_mul,
    map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring


end

end QFT
