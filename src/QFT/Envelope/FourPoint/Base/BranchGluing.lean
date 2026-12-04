import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import QFT.Envelope.FourPoint.Base.BoundaryPiercing

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

theorem phase5_5_real_spacelike_boundary_piercing_summary :
    (w5Phase4 0 ∈
      (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4) ∧
    (∀ R : ℝ, 0 < R →
      ∃ r_slide : ℝ, 0 < r_slide ∧
        ∀ W ∈ Metric.ball (w5Phase4 0) r_slide ∩ invariantPermutedTube4,
          ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) ∧
            γ 5 = W ∧
            ∀ c ∈ Set.Icc (39 / 10 : ℝ) 5,
              γ c ∈ invariantPermutedTube4 ∧ dist (γ c) (symOppNeg4 c) < R) ∧
    (∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      IsAnalyticExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      w5Phase4 0 ∈ Ω ∧
      w5Phase4 0 ∈
        (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4) ∧
    (∃ Ω : Set (Fin 6 → ℂ),
      IsOpen Ω ∧
      IsConnected Ω ∧
      invariantPermutedTube4 ⊆ Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      w5Phase4 0 ∈ Ω ∧
      w5Phase4 0 ∈
        (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4 ∧
      (∃ z₀ : Fin 4 → Fin 4 → ℂ,
        (∀ i μ, (z₀ i μ).im = 0) ∧
        (∀ i j : Fin 4, i ≠ j →
          (complexMinkowskiSq (z₀ i - z₀ j)).im = 0 ∧
          (complexMinkowskiSq (z₀ i - z₀ j)).re < 0) ∧
        invariantMap4 z₀ = w5Phase4 0 ∧
        z₀ ∈ invariantMap4 ⁻¹' Ω ∧
        z₀ ∈ closure (permutedExtendedTube 4) ∧
        z₀ ∉ permutedExtendedTube 4) ∧
      ∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W), TubeCovariant trivialRep E → TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
              (permutedExtendedTube 4)) ∧
    (∀ {m : ℕ} {D Ω₁ Ω₂ : Set (Fin m → ℂ)},
      IsHolomorphicExtensionDomainC D Ω₁ →
      IsHolomorphicExtensionDomainC Ω₁ Ω₂ →
      IsHolomorphicExtensionDomainC D Ω₂) :=
  ⟨w5Phase4_zero_mem_common_boundary,
   fun R hR => p55_exists_twelve_branch_slide R hR,
   exists_fourPoint_holomorphicExtension_through_w5Phase4_zero,
   exists_fourPoint_wightman_extension_through_w5Phase4_zero,
   fun h₁ h₂ => isHolomorphicExtensionDomainC_trans h₁ h₂⟩


private lemma p56_isOpen_forward_light_cone : IsOpen forward_light_cone := by
  have h1 : IsOpen { v : Fin 4 → ℝ | 0 < v 0 } :=
    isOpen_lt continuous_const (continuous_apply 0)
  have hmink : Continuous fun v : Fin 4 → ℝ => minkowskiInner v v := by
    have h_eq : (fun v : Fin 4 → ℝ => minkowskiInner v v) =
        fun v => v 0 * v 0 - v 1 * v 1 - v 2 * v 2 - v 3 * v 3 := by
      ext v; exact minkowskiInner_explicit v v
    rw [h_eq]
    exact ((((continuous_apply 0).mul (continuous_apply 0)).sub
      ((continuous_apply 1).mul (continuous_apply 1))).sub
      ((continuous_apply 2).mul (continuous_apply 2))).sub
      ((continuous_apply 3).mul (continuous_apply 3))
  have h2 : IsOpen { v : Fin 4 → ℝ | 0 < minkowskiInner v v } :=
    isOpen_lt continuous_const hmink
  exact h1.inter h2

private lemma p56_isOpen_forward_tube_n_four : IsOpen (forward_tube_n 4) := by
  have h_eq : forward_tube_n 4 =
      ⋂ i : {i : Fin 4 // i.val + 1 < 4},
        { z : Fin 4 → Fin 4 → ℂ |
          (fun μ => -((z i.1 - z ⟨i.1.val + 1, i.2⟩) μ).im) ∈ forward_light_cone } := by
    ext z
    simp only [forward_tube_n, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
  rw [h_eq]
  refine isOpen_iInter_of_finite fun i => p56_isOpen_forward_light_cone.preimage ?_
  refine continuous_pi fun μ => (Complex.continuous_im.comp ?_).neg
  exact (continuous_apply μ).comp
    ((continuous_apply i.1).sub (continuous_apply (⟨i.1.val + 1, i.2⟩ : Fin 4)))

private def p56_cBoostX_mat (α : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(Real.cos α : ℂ), -Complex.I * (Real.sin α : ℂ), 0, 0;
     -Complex.I * (Real.sin α : ℂ), (Real.cos α : ℂ), 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

private lemma p56_cBoostX_lorentz (α : ℝ) :
    (p56_cBoostX_mat α)ᵀ * minkowskiMetric * p56_cBoostX_mat α = minkowskiMetric := by
  have hcs : Complex.cos (α : ℂ) ^ 2 + Complex.sin (α : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  ext i j
  rcases p55_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p55_fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [p56_cBoostX_mat, minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four]
  · ring_nf; rw [Complex.I_sq]; linear_combination hcs
  · ring
  · ring
  · ring_nf; rw [Complex.I_sq]; linear_combination -hcs

private lemma p56_cBoostX_det (α : ℝ) : (p56_cBoostX_mat α).det = 1 := by
  have hcs : Complex.cos (α : ℂ) ^ 2 + Complex.sin (α : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, p56_cBoostX_mat, Fin.succAbove]
  ring_nf
  simp only [Complex.I_sq]
  linear_combination hcs

private noncomputable def p56_cBoostX (α : ℝ) : SpecialSpecialComplexLorentzGroup :=
  let M := p56_cBoostX_mat α
  have hL := p56_cBoostX_lorentz α
  have hd := p56_cBoostX_det α
  let Minv := minkowskiMetric * Mᵀ * minkowskiMetric
  ⟨{ val := M,
     inv := Minv,
     val_inv := (complex_lorentz_inv M hL).1,
     inv_val := (complex_lorentz_inv M hL).2 },
   hL, hd⟩

private lemma p56_cBoostX_smul (α : ℝ) (v : Fin 4 → ℂ) :
    p56_cBoostX α • v =
      ![(Real.cos α : ℂ) * v 0 - Complex.I * (Real.sin α : ℂ) * v 1,
        -Complex.I * (Real.sin α : ℂ) * v 0 + (Real.cos α : ℂ) * v 1,
        v 2, v 3] := by
  change (p56_cBoostX_mat α) *ᵥ v = _
  ext μ
  rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [p56_cBoostX_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private noncomputable def p56_cRotXY (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    SpecialSpecialComplexLorentzGroup :=
  real_to_complex_lorentz
    (real_givens_pol (RealGivens.givens_xy c s) (RealGivens.IsRealGivens.xy c s h))

private lemma p56_cRotXY_smul (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (v : Fin 4 → ℂ) :
    p56_cRotXY c s h • v =
      ![v 0, (c : ℂ) * v 1 - (s : ℂ) * v 2, (s : ℂ) * v 1 + (c : ℂ) * v 2, v 3] := by
  change (RingHom.mapMatrix (algebraMap ℝ ℂ) (RealGivens.givens_xy c s)) *ᵥ v = _
  ext μ
  rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [RealGivens.givens_xy, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private noncomputable def p56_cRealBoostX (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) (hpos : 0 < ch) :
    SpecialSpecialComplexLorentzGroup :=
  real_to_complex_lorentz
    (real_givens_pol (RealGivens.givens_t_x ch sh) (RealGivens.IsRealGivens.tx ch sh h hpos))

private lemma p56_cRealBoostX_smul (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) (hpos : 0 < ch)
    (v : Fin 4 → ℂ) :
    p56_cRealBoostX ch sh h hpos • v =
      ![(ch : ℂ) * v 0 - (sh : ℂ) * v 1, -(sh : ℂ) * v 0 + (ch : ℂ) * v 1, v 2, v 3] := by
  change (RingHom.mapMatrix (algebraMap ℝ ℂ) (RealGivens.givens_t_x ch sh)) *ᵥ v = _
  ext μ
  rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [RealGivens.givens_t_x, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private noncomputable def p56_cBoostXY (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (α : ℝ) :
    SpecialSpecialComplexLorentzGroup :=
  p56_cRotXY c s h * p56_cBoostX α * p56_cRotXY c (-s) (by simpa [neg_sq] using h)

private lemma p56_cBoostXY_smul_re_sub_I (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (α : ℝ)
    (reVec : Fin 4 → ℝ) (Δ : ℝ) :
    (fun μ : Fin 4 =>
      -((p56_cBoostXY c s h α •
          (fun k => (reVec k : ℂ) - Complex.I * (Δ : ℂ) * (if k = 0 then 1 else 0))) μ).im) =
      ![Real.cos α * Δ + Real.sin α * (c * reVec 1 + s * reVec 2),
        Real.sin α * c * reVec 0, Real.sin α * s * reVec 0, 0] := by
  let v : Fin 4 → ℂ := fun k => (reVec k : ℂ) - Complex.I * (Δ : ℂ) * (if k = 0 then 1 else 0)
  have hs0 : p56_cRotXY c (-s) (by simpa [neg_sq] using h) • v =
      ![(reVec 0 : ℂ) - Complex.I * (Δ : ℂ),
        (c : ℂ) * (reVec 1 : ℂ) + (s : ℂ) * (reVec 2 : ℂ),
        -(s : ℂ) * (reVec 1 : ℂ) + (c : ℂ) * (reVec 2 : ℂ),
        (reVec 3 : ℂ)] := by
    rw [p56_cRotXY_smul]
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> (dsimp [v]; simp)
  have hs1 : p56_cBoostX α • (p56_cRotXY c (-s) (by simpa [neg_sq] using h) • v) =
      ![(Real.cos α : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) -
          Complex.I * (Real.sin α : ℂ) * ((c : ℂ) * (reVec 1 : ℂ) + (s : ℂ) * (reVec 2 : ℂ)),
        -Complex.I * (Real.sin α : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) +
          (Real.cos α : ℂ) * ((c : ℂ) * (reVec 1 : ℂ) + (s : ℂ) * (reVec 2 : ℂ)),
        -(s : ℂ) * (reVec 1 : ℂ) + (c : ℂ) * (reVec 2 : ℂ),
        (reVec 3 : ℂ)] := by
    rw [hs0, p56_cBoostX_smul]
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> rfl
  have hs2 : p56_cBoostXY c s h α • v =
      p56_cRotXY c s h •
        (p56_cBoostX α • (p56_cRotXY c (-s) (by simpa [neg_sq] using h) • v)) := by
    have h1 := mul_smul (p56_cRotXY c s h * p56_cBoostX α)
      (p56_cRotXY c (-s) (by simpa [neg_sq] using h)) v
    have h2 := mul_smul (p56_cRotXY c s h) (p56_cBoostX α)
      (p56_cRotXY c (-s) (by simpa [neg_sq] using h) • v)
    exact h1.trans h2
  have hfun : (fun μ => -((p56_cBoostXY c s h α • v) μ).im) =
      fun μ => -((p56_cRotXY c s h • (p56_cBoostX α •
        (p56_cRotXY c (-s) (by simpa [neg_sq] using h) • v))) μ).im := by
    ext μ; rw [hs2]
  rw [hfun, hs1, p56_cRotXY_smul]
  ext μ
  rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im, Complex.neg_re]
  all_goals ring

private noncomputable def p56_cBoostY_realBoostX (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1)
    (hpos : 0 < ch) (α : ℝ) : SpecialSpecialComplexLorentzGroup :=
  (p56_cRotXY 0 1 (by norm_num) * p56_cBoostX α * p56_cRotXY 0 (-1) (by norm_num)) *
    p56_cRealBoostX ch sh h hpos

private lemma p56_cBoostY_realBoostX_smul_re_sub_I (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1)
    (hpos : 0 < ch) (α : ℝ) (reVec : Fin 4 → ℝ) (Δ : ℝ) :
    (fun μ : Fin 4 =>
      -((p56_cBoostY_realBoostX ch sh h hpos α •
          (fun k => (reVec k : ℂ) - Complex.I * (Δ : ℂ) * (if k = 0 then 1 else 0))) μ).im) =
      ![Real.cos α * ch * Δ + Real.sin α * reVec 2,
        -sh * Δ,
        Real.sin α * (ch * reVec 0 - sh * reVec 1),
        0] := by
  let R1 := p56_cRotXY 0 1 (by norm_num)
  let R2 := p56_cRotXY 0 (-1) (by norm_num)
  let v : Fin 4 → ℂ := fun k => (reVec k : ℂ) - Complex.I * (Δ : ℂ) * (if k = 0 then 1 else 0)
  have hs0 : p56_cRealBoostX ch sh h hpos • v =
      ![(ch : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) - (sh : ℂ) * (reVec 1 : ℂ),
        -(sh : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) + (ch : ℂ) * (reVec 1 : ℂ),
        (reVec 2 : ℂ), (reVec 3 : ℂ)] := by
    rw [p56_cRealBoostX_smul]
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> (dsimp [v]; simp)
  have hs1 : R2 • (p56_cRealBoostX ch sh h hpos • v) =
      ![(ch : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) - (sh : ℂ) * (reVec 1 : ℂ),
        (reVec 2 : ℂ),
        (sh : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) - (ch : ℂ) * (reVec 1 : ℂ),
        (reVec 3 : ℂ)] := by
    rw [hs0]; dsimp [R2]; rw [p56_cRotXY_smul]
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
    ring
  have hs2 : p56_cBoostX α • (R2 • (p56_cRealBoostX ch sh h hpos • v)) =
      ![(Real.cos α : ℂ) * ((ch : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) -
            (sh : ℂ) * (reVec 1 : ℂ)) - Complex.I * (Real.sin α : ℂ) * (reVec 2 : ℂ),
        -Complex.I * (Real.sin α : ℂ) * ((ch : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) -
            (sh : ℂ) * (reVec 1 : ℂ)) + (Real.cos α : ℂ) * (reVec 2 : ℂ),
        (sh : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) - (ch : ℂ) * (reVec 1 : ℂ),
        (reVec 3 : ℂ)] := by
    rw [hs1, p56_cBoostX_smul]
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> rfl
  have hfull : p56_cBoostY_realBoostX ch sh h hpos α • v =
      R1 • (p56_cBoostX α • (R2 • (p56_cRealBoostX ch sh h hpos • v))) := by
    have h1 := mul_smul (R1 * p56_cBoostX α * R2) (p56_cRealBoostX ch sh h hpos) v
    have h2 := mul_smul (R1 * p56_cBoostX α) R2 (p56_cRealBoostX ch sh h hpos • v)
    have h3 := mul_smul R1 (p56_cBoostX α) (R2 • (p56_cRealBoostX ch sh h hpos • v))
    exact h1.trans (h2.trans h3)
  have hfun : (fun μ => -((p56_cBoostY_realBoostX ch sh h hpos α • v) μ).im) =
      fun μ => -((R1 • (p56_cBoostX α • (R2 • (p56_cRealBoostX ch sh h hpos • v)))) μ).im := by
    ext μ; rw [hfull]
  rw [hfun, hs2]; dsimp [R1]; rw [p56_cRotXY_smul]
  ext μ
  rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im]
  ring

private noncomputable def p56_cBoostX_realBoostY (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1)
    (hpos : 0 < ch) (α : ℝ) : SpecialSpecialComplexLorentzGroup :=
  p56_cBoostX α *
    (p56_cRotXY 0 1 (by norm_num) * p56_cRealBoostX ch sh h hpos * p56_cRotXY 0 (-1) (by norm_num))

private lemma p56_cBoostX_realBoostY_smul_re_sub_I (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1)
    (hpos : 0 < ch) (α : ℝ) (reVec : Fin 4 → ℝ) (Δ : ℝ) :
    (fun μ : Fin 4 =>
      -((p56_cBoostX_realBoostY ch sh h hpos α •
          (fun k => (reVec k : ℂ) - Complex.I * (Δ : ℂ) * (if k = 0 then 1 else 0))) μ).im) =
      ![Real.cos α * ch * Δ + Real.sin α * reVec 1,
        Real.sin α * (ch * reVec 0 - sh * reVec 2),
        -sh * Δ,
        0] := by
  let R1 := p56_cRotXY 0 1 (by norm_num)
  let R2 := p56_cRotXY 0 (-1) (by norm_num)
  let v : Fin 4 → ℂ := fun k => (reVec k : ℂ) - Complex.I * (Δ : ℂ) * (if k = 0 then 1 else 0)
  have hs0 : R2 • v =
      ![(reVec 0 : ℂ) - Complex.I * (Δ : ℂ), (reVec 2 : ℂ), -(reVec 1 : ℂ), (reVec 3 : ℂ)] := by
    dsimp [R2]; rw [p56_cRotXY_smul]
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> (dsimp [v]; simp)
  have hs1 : p56_cRealBoostX ch sh h hpos • (R2 • v) =
      ![(ch : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) - (sh : ℂ) * (reVec 2 : ℂ),
        -(sh : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) + (ch : ℂ) * (reVec 2 : ℂ),
        -(reVec 1 : ℂ), (reVec 3 : ℂ)] := by
    rw [hs0, p56_cRealBoostX_smul]
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> rfl
  have hs2 : (R1 * p56_cRealBoostX ch sh h hpos * R2) • v =
      ![(ch : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) - (sh : ℂ) * (reVec 2 : ℂ),
        (reVec 1 : ℂ),
        -(sh : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) + (ch : ℂ) * (reVec 2 : ℂ),
        (reVec 3 : ℂ)] := by
    have hsm : R1 • (p56_cRealBoostX ch sh h hpos • (R2 • v)) =
        ![(ch : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) - (sh : ℂ) * (reVec 2 : ℂ),
          (reVec 1 : ℂ),
          -(sh : ℂ) * ((reVec 0 : ℂ) - Complex.I * (Δ : ℂ)) + (ch : ℂ) * (reVec 2 : ℂ),
          (reVec 3 : ℂ)] := by
      refine (congrArg (R1 • ·) hs1).trans ?_
      dsimp [R1]; rw [p56_cRotXY_smul]
      ext μ
      rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
    exact (mul_smul _ R2 v).trans ((mul_smul R1 _ (R2 • v)).trans hsm)
  have hfull : p56_cBoostX_realBoostY ch sh h hpos α • v =
      p56_cBoostX α • ((R1 * p56_cRealBoostX ch sh h hpos * R2) • v) :=
    mul_smul (p56_cBoostX α) (R1 * p56_cRealBoostX ch sh h hpos * R2) v
  have hfun : (fun μ => -((p56_cBoostX_realBoostY ch sh h hpos α • v) μ).im) =
      fun μ => -((p56_cBoostX α • ((R1 * p56_cRealBoostX ch sh h hpos * R2) • v)) μ).im := by
    ext μ; rw [hfull]
  rw [hfun, hs2, p56_cBoostX_smul]
  ext μ
  rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_im]
  ring

private def p56_sincFun (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

private lemma p56_continuous_sincFun : Continuous p56_sincFun := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx0 : x₀ = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    have h_deriv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    rw [Real.cos_zero] at h_deriv
    rcases Metric.tendsto_nhdsWithin_nhds.mp h_deriv ε hε with ⟨δ, hδ_pos, hδ_sub⟩
    refine ⟨δ, hδ_pos, fun x hx => ?_⟩
    by_cases hx' : x = 0
    · subst hx'
      simpa [p56_sincFun, Real.dist_eq] using hε
    · have h_mem : x ∈ ({0} : Set ℝ)ᶜ := hx'
      have h_dist := hδ_sub h_mem hx
      have h_eq : p56_sincFun x = x⁻¹ • (Real.sin (0 + x) - Real.sin 0) := by
        dsimp [p56_sincFun]
        rw [ite_eq_right hx', zero_add, Real.sin_zero, sub_zero]
        ring
      have hz : p56_sincFun 0 = 1 := by dsimp [p56_sincFun]; exact ite_eq_left rfl
      rw [hz, h_eq]
      exact h_dist
  · have h_ev : p56_sincFun =ᶠ[𝓝 x₀] fun x => Real.sin x / x :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) fun x hx => by
        dsimp [p56_sincFun]; exact ite_eq_right hx
    exact (Real.continuous_sin.continuousAt.div continuousAt_id hx0).congr h_ev.symm

private lemma p56_mul_sincFun_of_ne {κ r : ℝ} (hr : r ≠ 0) :
    Real.sin (κ * r) = r * (κ * p56_sincFun (κ * r)) := by
  by_cases hκ : κ = 0
  · subst hκ; simp [p56_sincFun]
  · have hκr : κ * r ≠ 0 := mul_ne_zero hκ hr
    dsimp [p56_sincFun]
    rw [ite_eq_right hκr]
    field_simp [hr, hκ]

private def p56_t1 : Fin 4 → ℝ := ![1, -1, -1, 1]

private def p56_t2 : Fin 4 → ℝ := ![1, -2, 1, 0]

private def p56_t3 : Fin 4 → ℝ := ![0, 1, 2, 3]

private def p56_w0 : Fin 4 → Fin 4 → ℂ := fun i μ =>
  if μ = 0 then ((p56_t1 i : ℝ) : ℂ) + Complex.I * ((p56_t2 i : ℝ) : ℂ) else 0

private def p56_v3 : Fin 4 → Fin 4 → ℂ := fun i μ =>
  if μ = 0 then Complex.I * ((p56_t3 i : ℝ) : ℂ) else 0

private def p56_cylT (s φ : ℝ) (i : Fin 4) : ℝ :=
  s * p56_t3 i + Real.sin φ * p56_t1 i + Real.cos φ * p56_t2 i

private def p56_cylReShift (φ : ℝ) (i : Fin 4) : ℝ :=
  Real.cos φ * p56_t1 i - Real.sin φ * p56_t2 i

private noncomputable def p56_cylCfg (c s φ r : ℝ) : Fin 4 → Fin 4 → ℂ := fun i μ =>
  if μ = 0 then
    (p55_xSaddleR c i 0 : ℂ) +
      (r : ℂ) * (p56_cylReShift φ i : ℂ) +
      Complex.I * ((r * p56_cylT s φ i : ℝ) : ℂ)
  else (p55_xSaddleR c i μ : ℂ)

private lemma p56_cylCfg_eq_affine (c s φ r : ℝ) :
    p56_cylCfg c s φ r = fun i μ =>
      p55_coeRealCfg (p55_xSaddleR c) i μ +
        ((r * s : ℝ) : ℂ) * p56_v3 i μ +
        ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * p56_w0 i μ := by
  ext i μ
  rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
  · have hexp : Complex.exp ((φ : ℂ) * Complex.I) =
        (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    change _ = (p55_xSaddleR c i 0 : ℂ) +
      ((r * s : ℝ) : ℂ) * (Complex.I * (p56_t3 i : ℂ)) +
      ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
        ((p56_t1 i : ℂ) + Complex.I * (p56_t2 i : ℂ))
    dsimp [p56_cylCfg, p56_cylReShift, p56_cylT]
    rw [hexp]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [p56_cylCfg, p55_coeRealCfg, p56_v3, p56_w0]
  · simp [p56_cylCfg, p55_coeRealCfg, p56_v3, p56_w0]
  · simp [p56_cylCfg, p55_coeRealCfg, p56_v3, p56_w0]

private lemma p56_cylT_not_const (s φ : ℝ) :
    ¬ (p56_cylT s φ 0 = p56_cylT s φ 1 ∧
       p56_cylT s φ 1 = p56_cylT s φ 2 ∧
       p56_cylT s φ 2 = p56_cylT s φ 3) := by
  rintro ⟨h01, h12, h23⟩
  dsimp [p56_cylT, p56_t1, p56_t2, p56_t3] at h01 h12 h23
  have h1 : Real.cos φ = -s := by linarith
  have h2 : Real.sin φ = -3 / 2 * s := by linarith
  have h3 : s = 0 := by linarith
  have hcs := Real.sin_sq_add_cos_sq φ
  rw [h1, h2, h3] at hcs
  norm_num at hcs

private lemma p56_exists_mono_perm (t : Fin 4 → ℝ) :
    ∃ π : Equiv.Perm (Fin 4), t (π 0) ≤ t (π 1) ∧ t (π 1) ≤ t (π 2) ∧ t (π 2) ≤ t (π 3) := by
  let score : Equiv.Perm (Fin 4) → ℝ := fun σ => ∑ i : Fin 4, (i.val : ℝ) * t (σ i)
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin 4))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨π, _, hmax⟩ := Finset.exists_max_image Finset.univ score hne
  have step : ∀ i : Fin 4, (hi : i.val + 1 < 4) → t (π i) ≤ t (π ⟨i.val + 1, hi⟩) := by
    intro i hi
    by_contra hgt
    push Not at hgt
    let j : Fin 4 := ⟨i.val + 1, hi⟩
    let σ : Equiv.Perm (Fin 4) := π * Equiv.swap i j
    have hij : i ≠ j := fun heq => by
      have hv := congrArg Fin.val heq
      change i.val = i.val + 1 at hv
      omega
    have hscore : score σ = score π + (t (π i) - t (π j)) := by
      have hterm : ∀ k : Fin 4,
          (k.val : ℝ) * t (σ k) - (k.val : ℝ) * t (π k) =
            if k = i then (i.val : ℝ) * (t (π j) - t (π i))
            else if k = j then (j.val : ℝ) * (t (π i) - t (π j))
            else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          have hσ : σ k = π j := by simp [σ]
          rw [hσ, ite_eq_left rfl]; ring
        · by_cases hkj : k = j
          · subst hkj
            have hσ : σ j = π i := by simp [σ]
            rw [hσ, ite_eq_right hki, ite_eq_left rfl]; ring
          · have hσ : σ k = π k := by
              simp [σ, Equiv.swap_apply_of_ne_of_ne hki hkj]
            rw [hσ, ite_eq_right hki, ite_eq_right hkj]; ring
      have hterm2 : ∀ k : Fin 4,
          (if k = i then (i.val : ℝ) * (t (π j) - t (π i))
            else if k = j then (j.val : ℝ) * (t (π i) - t (π j)) else 0) =
          (if k = i then (i.val : ℝ) * (t (π j) - t (π i)) else 0) +
            (if k = j then (j.val : ℝ) * (t (π i) - t (π j)) else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      have hsub : score σ - score π =
          ∑ k : Fin 4, ((k.val : ℝ) * t (σ k) - (k.val : ℝ) * t (π k)) := by
        simp only [score, Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_congr rfl fun k _ => hterm2 k,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq'] at hsub
      simp only [Finset.mem_univ, ↓reduceIte] at hsub
      have hjv : (j.val : ℝ) = (i.val : ℝ) + 1 := by
        change ((i.val + 1 : ℕ) : ℝ) = _; push_cast; ring
      rw [hjv] at hsub
      linarith
    have hlt : score π < score σ := by linarith
    have hle : score σ ≤ score π := hmax σ (Finset.mem_univ _)
    linarith
  exact ⟨π, step 0 (by decide), step 1 (by decide), step 2 (by decide)⟩

private lemma p56_exists_cBoost_spacelike_pair (x₀ : Fin 4 → Fin 4 → ℝ)
    (hx3 : ∀ i, x₀ i 3 = 0)
    (hsp : ∀ i j : Fin 4, i ≠ j → minkowskiInner (x₀ i - x₀ j) (x₀ i - x₀ j) < 0)
    (i₀ i₁ : Fin 4) (hi : i₀ ≠ i₁) :
    ∃ (c s : ℝ), c ^ 2 + s ^ 2 = 1 ∧
      0 < c * (x₀ i₀ 1 - x₀ i₁ 1) + s * (x₀ i₀ 2 - x₀ i₁ 2) ∧
      minkowskiInner ![c * (x₀ i₀ 1 - x₀ i₁ 1) + s * (x₀ i₀ 2 - x₀ i₁ 2),
          c * (x₀ i₀ 0 - x₀ i₁ 0), s * (x₀ i₀ 0 - x₀ i₁ 0), 0]
        ![c * (x₀ i₀ 1 - x₀ i₁ 1) + s * (x₀ i₀ 2 - x₀ i₁ 2),
          c * (x₀ i₀ 0 - x₀ i₁ 0), s * (x₀ i₀ 0 - x₀ i₁ 0), 0] > 0 := by
  let d := x₀ i₀ - x₀ i₁
  have hd_sp := hsp i₀ i₁ hi
  rw [minkowskiInner_explicit] at hd_sp
  have hd3 : (x₀ i₀ - x₀ i₁) 3 = 0 := by simp [hx3]
  rw [hd3] at hd_sp
  let R2 : ℝ := d 1 ^ 2 + d 2 ^ 2
  have hR2_pos : 0 < R2 := by dsimp [R2]; nlinarith [sq_nonneg (d 0)]
  let R : ℝ := Real.sqrt R2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hR_sq : R ^ 2 = d 1 ^ 2 + d 2 ^ 2 := Real.sq_sqrt hR2_pos.le
  have hcs1 : (d 1 / R) ^ 2 + (d 2 / R) ^ 2 = 1 := by
    calc (d 1 / R) ^ 2 + (d 2 / R) ^ 2 = (d 1 ^ 2 + d 2 ^ 2) / R ^ 2 := by ring
      _ = R ^ 2 / R ^ 2 := by rw [hR_sq]
      _ = 1 := div_self (pow_ne_zero 2 hR_pos.ne')
  have hlin : d 1 / R * d 1 + d 2 / R * d 2 = R := by
    calc d 1 / R * d 1 + d 2 / R * d 2 = (d 1 ^ 2 + d 2 ^ 2) / R := by ring
      _ = R ^ 2 / R := by rw [hR_sq]
      _ = R * R / R := by rw [sq]
      _ = R := mul_div_cancel_right₀ R hR_pos.ne'
  refine ⟨d 1 / R, d 2 / R, hcs1, ?_, ?_⟩
  · change 0 < d 1 / R * d 1 + d 2 / R * d 2
    rw [hlin]
    exact hR_pos
  · rw [minkowskiInner_explicit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd0 : x₀ i₀ 0 - x₀ i₁ 0 = d 0 := rfl
    have hd1 : x₀ i₀ 1 - x₀ i₁ 1 = d 1 := rfl
    have hd2 : x₀ i₀ 2 - x₀ i₁ 2 = d 2 := rfl
    rw [hd0, hd1, hd2, hlin]
    have hid : R * R - (d 1 / R * d 0) * (d 1 / R * d 0) -
        (d 2 / R * d 0) * (d 2 / R * d 0) - 0 * 0 =
        R ^ 2 - ((d 1 / R) ^ 2 + (d 2 / R) ^ 2) * d 0 ^ 2 := by ring
    rw [hid, hcs1, hR_sq]
    linarith

private lemma p56_xSaddle_diff_sp {c : ℝ} (hc : 2 < c) (i j : Fin 4) (hij : i ≠ j) :
    minkowskiInner (p55_xSaddleR c i - p55_xSaddleR c j)
      (p55_xSaddleR c i - p55_xSaddleR c j) < 0 := by
  let z₀ : Fin 4 → Fin 4 → ℂ := p55_coeRealCfg (p55_xSaddleR c)
  have hinv := p55_invariantMap4_xSaddleR hc.le
  have hvals : ∀ k : Fin 6, (invariantMap4 z₀ k).re < 0 := fun k => by
    rw [hinv]
    rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [symOppNeg4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.neg_re, Complex.ofReal_re, Complex.one_re]
      linarith
  have hsub_eq : ∀ u v : Fin 4,
      (minkowskiInner (p55_xSaddleR c u - p55_xSaddleR c v)
        (p55_xSaddleR c u - p55_xSaddleR c v) : ℝ) =
      (complexMinkowskiSq (z₀ u - z₀ v)).re := fun u v => by
    have hcoe : z₀ u - z₀ v =
        fun μ => ((p55_xSaddleR c u μ - p55_xSaddleR c v μ : ℝ) : ℂ) := by
      ext μ; simp [z₀, p55_coeRealCfg]
    rw [hcoe, complexMinkowskiSq_coeReal, Complex.ofReal_re]
    rfl
  have hlt : ∀ {u v : Fin 4}, u < v →
      minkowskiInner (p55_xSaddleR c u - p55_xSaddleR c v)
        (p55_xSaddleR c u - p55_xSaddleR c v) < 0 := by
    intro u v huv
    rw [hsub_eq u v]
    rcases p55_fin4_cases u with rfl | rfl | rfl | rfl <;>
      rcases p55_fin4_cases v with rfl | rfl | rfl | rfl
    · exact False.elim (by omega)
    · exact hvals 0
    · exact hvals 3
    · exact hvals 5
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact hvals 1
    · exact hvals 4
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact hvals 2
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · have hneg : p55_xSaddleR c i - p55_xSaddleR c j = -(p55_xSaddleR c j - p55_xSaddleR c i) :=
      (neg_sub _ _).symm
    have hmsq : minkowskiInner (-(p55_xSaddleR c j - p55_xSaddleR c i))
        (-(p55_xSaddleR c j - p55_xSaddleR c i)) =
        minkowskiInner (p55_xSaddleR c j - p55_xSaddleR c i)
          (p55_xSaddleR c j - p55_xSaddleR c i) := by
      simp only [minkowskiInner_explicit, Pi.neg_apply]; ring
    rw [hneg, hmsq]
    exact hlt h

private lemma p56_xSaddleR_z_zero (c : ℝ) (i : Fin 4) : p55_xSaddleR c i 3 = 0 := by
  fin_cases i <;> simp [p55_xSaddleR]

private def p56_cylReDiff (π : Equiv.Perm (Fin 4)) (j : Fin 3) (q : (ℝ × ℝ × ℝ) × ℝ)
    (μ : Fin 4) : ℝ :=
  let d := p55_xSaddleR q.1.1 (π j.castSucc) - p55_xSaddleR q.1.1 (π j.succ)
  d μ + if μ = 0 then q.2 * (p56_cylReShift q.1.2.2 (π j.castSucc) -
    p56_cylReShift q.1.2.2 (π j.succ)) else 0

private def p56_cylΔ (π : Equiv.Perm (Fin 4)) (j : Fin 3) (q : (ℝ × ℝ × ℝ) × ℝ) : ℝ :=
  p56_cylT q.1.2.1 q.1.2.2 (π j.succ) - p56_cylT q.1.2.1 q.1.2.2 (π j.castSucc)

private lemma p56_continuous_cylReDiff (π : Equiv.Perm (Fin 4)) (j : Fin 3) (μ : Fin 4) :
    Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => p56_cylReDiff π j q μ) := by
  have hc_xs : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => p55_xSaddleR q.1.1 :=
    p55_continuous_xSaddleR.comp (continuous_fst.comp continuous_fst)
  have hc_reShift : ∀ i : Fin 4, Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => p56_cylReShift q.1.2.2 i :=
    fun i => ((Real.continuous_cos.comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul continuous_const).sub
      ((Real.continuous_sin.comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul continuous_const)
  have hx : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ =>
      p55_xSaddleR q.1.1 (π j.castSucc) μ - p55_xSaddleR q.1.1 (π j.succ) μ :=
    ((continuous_apply μ).comp ((continuous_apply (π j.castSucc)).comp hc_xs)).sub
      ((continuous_apply μ).comp ((continuous_apply (π j.succ)).comp hc_xs))
  by_cases hμ : μ = 0
  · subst hμ
    refine hx.add (continuous_snd.mul
      ((hc_reShift (π j.castSucc)).sub (hc_reShift (π j.succ))))
  · simpa [p56_cylReDiff, hμ] using hx

private lemma p56_continuous_cylΔ (π : Equiv.Perm (Fin 4)) (j : Fin 3) :
    Continuous (p56_cylΔ π j) := by
  have hc_cylT : ∀ i : Fin 4, Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => p56_cylT q.1.2.1 q.1.2.2 i :=
    fun i => (((continuous_fst.comp (continuous_snd.comp continuous_fst)).mul
      continuous_const).add
      ((Real.continuous_sin.comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul continuous_const)).add
      ((Real.continuous_cos.comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).mul continuous_const)
  exact (hc_cylT (π j.succ)).sub (hc_cylT (π j.castSucc))

private lemma p56_norm_cyl_open_nbhd_core
    (π : Equiv.Perm (Fin 4)) (c₀ s₀ φ₀ κ : ℝ)
    (Λ : ℝ → SpecialSpecialComplexLorentzGroup)
    (F : Fin 3 → ((ℝ × ℝ × ℝ) × ℝ) → (Fin 4 → ℝ))
    (hF_cont : ∀ j : Fin 3, Continuous (F j))
    (hF0 : ∀ j : Fin 3, F j ((c₀, s₀, φ₀), 0) ∈ forward_light_cone)
    (h_im : ∀ (p : ℝ × ℝ × ℝ) (r : ℝ) (_ : 0 < r) (j3 : Fin 3),
      (fun μ : Fin 4 => -((Λ (κ * r) •
        (fun μ => ((p56_cylReDiff π j3 (p, r) μ : ℝ) : ℂ) -
          Complex.I * ((r * p56_cylΔ π j3 (p, r) : ℝ) : ℂ) *
            (if μ = 0 then 1 else 0))) μ).im) = r • F j3 (p, r)) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  let S : Set ((ℝ × ℝ × ℝ) × ℝ) := ⋂ j : Fin 3, (F j) ⁻¹' forward_light_cone
  have hS_open : IsOpen S :=
    isOpen_iInter_of_finite fun j => p56_isOpen_forward_light_cone.preimage (hF_cont j)
  have hS_mem : ((c₀, s₀, φ₀), (0 : ℝ)) ∈ S := Set.mem_iInter.mpr hF0
  rcases isOpen_prod_iff.mp hS_open (c₀, s₀, φ₀) 0 hS_mem with
    ⟨U₁, V₁, hU₁_open, hV₁_open, hU₁_mem, hV₁_mem, hUV⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV₁_open 0 hV₁_mem
  refine ⟨U₁, δ, hU₁_open, hU₁_mem, hδ_pos, fun p hp r hr => ?_⟩
  have hr_ball : r ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hqS : (p, r) ∈ S := hUV (Set.mk_mem_prod hp (hδ_sub hr_ball))
  rw [mem_permutedExtendedTube_iff]
  refine ⟨π, Set.mem_iUnion.mpr ⟨(Λ (κ * r))⁻¹,
    Λ (κ * r) • (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π), ?_, inv_smul_smul _ _⟩⟩
  intro j hj
  have hj_lt3 : j.val < 3 := by omega
  let j3 : Fin 3 := ⟨j.val, hj_lt3⟩
  have hFj : F j3 (p, r) ∈ forward_light_cone := Set.mem_iInter.mp hqS j3
  let reVec : Fin 4 → ℝ := fun μ => p56_cylReDiff π j3 (p, r) μ
  let Δ := p56_cylΔ π j3 (p, r)
  have hdiff_eq : (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π) j -
      (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π) ⟨j.val + 1, hj⟩ =
      fun μ => (reVec μ : ℂ) - Complex.I * ((r * Δ : ℝ) : ℂ) * (if μ = 0 then 1 else 0) := by
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · change p56_cylCfg p.1 p.2.1 p.2.2 r (π j) 0 -
          p56_cylCfg p.1 p.2.1 p.2.2 r (π ⟨j.val + 1, hj⟩) 0 =
        (reVec 0 : ℂ) - Complex.I * ((r * Δ : ℝ) : ℂ) * 1
      dsimp [p56_cylCfg, reVec, p56_cylReDiff, Δ, p56_cylΔ, j3]
      push_cast; ring
    · simp [p56_cylCfg, reVec, p56_cylReDiff, j3]
    · simp [p56_cylCfg, reVec, p56_cylReDiff, j3]
    · simp [p56_cylCfg, reVec, p56_cylReDiff, j3]
  have hsmul_sub : (Λ (κ * r) • (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π)) j -
      (Λ (κ * r) • (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π)) ⟨j.val + 1, hj⟩ =
      Λ (κ * r) •
        (fun μ => (reVec μ : ℂ) - Complex.I * ((r * Δ : ℝ) : ℂ) * (if μ = 0 then 1 else 0)) := by
    change (Λ (κ * r)).val.val *ᵥ (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π) j -
        (Λ (κ * r)).val.val *ᵥ (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π) ⟨j.val + 1, hj⟩ =
      (Λ (κ * r)).val.val *ᵥ
        (fun μ => (reVec μ : ℂ) - Complex.I * ((r * Δ : ℝ) : ℂ) * (if μ = 0 then 1 else 0))
    rw [← Matrix.mulVec_sub, ← hdiff_eq]
  have him_eq : (fun μ => -(((Λ (κ * r) •
        (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π)) j -
      (Λ (κ * r) • (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π)) ⟨j.val + 1, hj⟩) μ).im) =
      r • F j3 (p, r) := by
    have hsm_μ : ∀ μ : Fin 4,
        ((Λ (κ * r) • (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π)) j -
          (Λ (κ * r) • (p56_cylCfg p.1 p.2.1 p.2.2 r ∘ π)) ⟨j.val + 1, hj⟩) μ =
        (Λ (κ * r) • (fun μ => (reVec μ : ℂ) - Complex.I * ((r * Δ : ℝ) : ℂ) *
          (if μ = 0 then 1 else 0))) μ :=
      fun μ => congrFun hsmul_sub μ
    have him := h_im p r hr.1 j3
    ext μ
    rw [hsm_μ μ]
    exact congrFun him μ
  rw [him_eq]
  exact ⟨mul_pos hr.1 hFj.1, by
    have hsm : minkowskiInner (r • F j3 (p, r)) (r • F j3 (p, r)) =
        r ^ 2 * minkowskiInner (F j3 (p, r)) (F j3 (p, r)) := by
      simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsm]
    exact mul_pos (sq_pos_of_pos hr.1) hFj.2⟩

private lemma p56_norm_cyl_XY_open_nbhd
    (π : Equiv.Perm (Fin 4)) (cs ss : ℝ) (hcs : cs ^ 2 + ss ^ 2 = 1) (κ c₀ s₀ φ₀ : ℝ)
    (hcond : ∀ j : Fin 3,
      let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
      let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
      ![Δ0 + κ * (cs * d0 1 + ss * d0 2), κ * cs * d0 0, κ * ss * d0 0, 0] ∈
        forward_light_cone) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  let F : Fin 3 → ((ℝ × ℝ × ℝ) × ℝ) → (Fin 4 → ℝ) := fun j q =>
    let r := q.2
    let sc := κ * p56_sincFun (κ * r)
    let co := Real.cos (κ * r)
    ![co * p56_cylΔ π j q +
        sc * (cs * p56_cylReDiff π j q 1 + ss * p56_cylReDiff π j q 2),
      sc * cs * p56_cylReDiff π j q 0,
      sc * ss * p56_cylReDiff π j q 0,
      0]
  refine p56_norm_cyl_open_nbhd_core π c₀ s₀ φ₀ κ (p56_cBoostXY cs ss hcs) F
    (fun j => ?_) (fun j => ?_) (fun p r hr j3 => ?_)
  · have hc_r : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => q.2 := continuous_snd
    have hc_sc : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => κ * p56_sincFun (κ * q.2) :=
      continuous_const.mul (p56_continuous_sincFun.comp (continuous_const.mul hc_r))
    have hc_co : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => Real.cos (κ * q.2) :=
      Real.continuous_cos.comp (continuous_const.mul hc_r)
    refine continuous_pi fun μ => ?_
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact (hc_co.mul (p56_continuous_cylΔ π j)).add (hc_sc.mul
        ((continuous_const.mul (p56_continuous_cylReDiff π j 1)).add
          (continuous_const.mul (p56_continuous_cylReDiff π j 2))))
    · exact (hc_sc.mul continuous_const).mul (p56_continuous_cylReDiff π j 0)
    · exact (hc_sc.mul continuous_const).mul (p56_continuous_cylReDiff π j 0)
    · exact continuous_const
  · have heq : F j ((c₀, s₀, φ₀), 0) =
        let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
        let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
        ![Δ0 + κ * (cs * d0 1 + ss * d0 2), κ * cs * d0 0, κ * ss * d0 0, 0] := by
      dsimp [F, p56_cylΔ, p56_cylReDiff, p56_sincFun]
      simp
    rw [heq]
    exact hcond j
  · let reVec : Fin 4 → ℝ := fun μ => p56_cylReDiff π j3 (p, r) μ
    let Δ := p56_cylΔ π j3 (p, r)
    change (fun μ : Fin 4 => -((p56_cBoostXY cs ss hcs (κ * r) •
      (fun μ => (reVec μ : ℂ) - Complex.I * ((r * Δ : ℝ) : ℂ) *
        (if μ = 0 then 1 else 0))) μ).im) = r • F j3 (p, r)
    rw [p56_cBoostXY_smul_re_sub_I cs ss hcs (κ * r) reVec (r * Δ)]
    have hsin : Real.sin (κ * r) = r * (κ * p56_sincFun (κ * r)) := p56_mul_sincFun_of_ne hr.ne'
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · change Real.cos (κ * r) * (r * Δ) + Real.sin (κ * r) * (cs * reVec 1 + ss * reVec 2) =
        r * (Real.cos (κ * r) * Δ + (κ * p56_sincFun (κ * r)) * (cs * reVec 1 + ss * reVec 2))
      rw [hsin]; ring
    · change Real.sin (κ * r) * cs * reVec 0 =
        r * ((κ * p56_sincFun (κ * r)) * cs * reVec 0)
      rw [hsin]; ring
    · change Real.sin (κ * r) * ss * reVec 0 =
        r * ((κ * p56_sincFun (κ * r)) * ss * reVec 0)
      rw [hsin]; ring
    · simp [F]

private lemma p56_norm_cyl_BY_RX_open_nbhd
    (π : Equiv.Perm (Fin 4)) (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) (hpos : 0 < ch)
    (κ c₀ s₀ φ₀ : ℝ)
    (hcond : ∀ j : Fin 3,
      let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
      let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
      ![ch * Δ0 + κ * d0 2, -sh * Δ0, κ * (ch * d0 0 - sh * d0 1), 0] ∈
        forward_light_cone) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  let F : Fin 3 → ((ℝ × ℝ × ℝ) × ℝ) → (Fin 4 → ℝ) := fun j q =>
    let r := q.2
    let sc := κ * p56_sincFun (κ * r)
    let co := Real.cos (κ * r)
    ![co * ch * p56_cylΔ π j q + sc * p56_cylReDiff π j q 2,
      -sh * p56_cylΔ π j q,
      sc * (ch * p56_cylReDiff π j q 0 - sh * p56_cylReDiff π j q 1),
      0]
  refine p56_norm_cyl_open_nbhd_core π c₀ s₀ φ₀ κ (p56_cBoostY_realBoostX ch sh h hpos) F
    (fun j => ?_) (fun j => ?_) (fun p r hr j3 => ?_)
  · have hc_r : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => q.2 := continuous_snd
    have hc_sc : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => κ * p56_sincFun (κ * q.2) :=
      continuous_const.mul (p56_continuous_sincFun.comp (continuous_const.mul hc_r))
    have hc_co : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => Real.cos (κ * q.2) :=
      Real.continuous_cos.comp (continuous_const.mul hc_r)
    refine continuous_pi fun μ => ?_
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact ((hc_co.mul continuous_const).mul (p56_continuous_cylΔ π j)).add
        (hc_sc.mul (p56_continuous_cylReDiff π j 2))
    · exact continuous_const.mul (p56_continuous_cylΔ π j)
    · exact hc_sc.mul ((continuous_const.mul (p56_continuous_cylReDiff π j 0)).sub
        (continuous_const.mul (p56_continuous_cylReDiff π j 1)))
    · exact continuous_const
  · have heq : F j ((c₀, s₀, φ₀), 0) =
        let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
        let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
        ![ch * Δ0 + κ * d0 2, -sh * Δ0, κ * (ch * d0 0 - sh * d0 1), 0] := by
      dsimp [F, p56_cylΔ, p56_cylReDiff, p56_sincFun]
      simp
    rw [heq]
    exact hcond j
  · let reVec : Fin 4 → ℝ := fun μ => p56_cylReDiff π j3 (p, r) μ
    let Δ := p56_cylΔ π j3 (p, r)
    change (fun μ : Fin 4 => -((p56_cBoostY_realBoostX ch sh h hpos (κ * r) •
      (fun μ => (reVec μ : ℂ) - Complex.I * ((r * Δ : ℝ) : ℂ) *
        (if μ = 0 then 1 else 0))) μ).im) = r • F j3 (p, r)
    rw [p56_cBoostY_realBoostX_smul_re_sub_I ch sh h hpos (κ * r) reVec (r * Δ)]
    have hsin : Real.sin (κ * r) = r * (κ * p56_sincFun (κ * r)) := p56_mul_sincFun_of_ne hr.ne'
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · change Real.cos (κ * r) * ch * (r * Δ) + Real.sin (κ * r) * reVec 2 =
        r * (Real.cos (κ * r) * ch * Δ + (κ * p56_sincFun (κ * r)) * reVec 2)
      rw [hsin]; ring
    · change -sh * (r * Δ) = r * (-sh * Δ)
      ring
    · change Real.sin (κ * r) * (ch * reVec 0 - sh * reVec 1) =
        r * ((κ * p56_sincFun (κ * r)) * (ch * reVec 0 - sh * reVec 1))
      rw [hsin]; ring
    · simp [F]

private lemma p56_norm_cyl_BX_RY_open_nbhd
    (π : Equiv.Perm (Fin 4)) (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) (hpos : 0 < ch)
    (κ c₀ s₀ φ₀ : ℝ)
    (hcond : ∀ j : Fin 3,
      let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
      let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
      ![ch * Δ0 + κ * d0 1, κ * (ch * d0 0 - sh * d0 2), -sh * Δ0, 0] ∈
        forward_light_cone) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  let F : Fin 3 → ((ℝ × ℝ × ℝ) × ℝ) → (Fin 4 → ℝ) := fun j q =>
    let r := q.2
    let sc := κ * p56_sincFun (κ * r)
    let co := Real.cos (κ * r)
    ![co * ch * p56_cylΔ π j q + sc * p56_cylReDiff π j q 1,
      sc * (ch * p56_cylReDiff π j q 0 - sh * p56_cylReDiff π j q 2),
      -sh * p56_cylΔ π j q,
      0]
  refine p56_norm_cyl_open_nbhd_core π c₀ s₀ φ₀ κ (p56_cBoostX_realBoostY ch sh h hpos) F
    (fun j => ?_) (fun j => ?_) (fun p r hr j3 => ?_)
  · have hc_r : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => q.2 := continuous_snd
    have hc_sc : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => κ * p56_sincFun (κ * q.2) :=
      continuous_const.mul (p56_continuous_sincFun.comp (continuous_const.mul hc_r))
    have hc_co : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => Real.cos (κ * q.2) :=
      Real.continuous_cos.comp (continuous_const.mul hc_r)
    refine continuous_pi fun μ => ?_
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact ((hc_co.mul continuous_const).mul (p56_continuous_cylΔ π j)).add
        (hc_sc.mul (p56_continuous_cylReDiff π j 1))
    · exact hc_sc.mul ((continuous_const.mul (p56_continuous_cylReDiff π j 0)).sub
        (continuous_const.mul (p56_continuous_cylReDiff π j 2)))
    · exact continuous_const.mul (p56_continuous_cylΔ π j)
    · exact continuous_const
  · have heq : F j ((c₀, s₀, φ₀), 0) =
        let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
        let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
        ![ch * Δ0 + κ * d0 1, κ * (ch * d0 0 - sh * d0 2), -sh * Δ0, 0] := by
      dsimp [F, p56_cylΔ, p56_cylReDiff, p56_sincFun]
      simp
    rw [heq]
    exact hcond j
  · let reVec : Fin 4 → ℝ := fun μ => p56_cylReDiff π j3 (p, r) μ
    let Δ := p56_cylΔ π j3 (p, r)
    change (fun μ : Fin 4 => -((p56_cBoostX_realBoostY ch sh h hpos (κ * r) •
      (fun μ => (reVec μ : ℂ) - Complex.I * ((r * Δ : ℝ) : ℂ) *
        (if μ = 0 then 1 else 0))) μ).im) = r • F j3 (p, r)
    rw [p56_cBoostX_realBoostY_smul_re_sub_I ch sh h hpos (κ * r) reVec (r * Δ)]
    have hsin : Real.sin (κ * r) = r * (κ * p56_sincFun (κ * r)) := p56_mul_sincFun_of_ne hr.ne'
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · change Real.cos (κ * r) * ch * (r * Δ) + Real.sin (κ * r) * reVec 1 =
        r * (Real.cos (κ * r) * ch * Δ + (κ * p56_sincFun (κ * r)) * reVec 1)
      rw [hsin]; ring
    · change Real.sin (κ * r) * (ch * reVec 0 - sh * reVec 2) =
        r * ((κ * p56_sincFun (κ * r)) * (ch * reVec 0 - sh * reVec 2))
      rw [hsin]; ring
    · change -sh * (r * Δ) = r * (-sh * Δ)
      ring
    · simp [F]

private lemma p56_exists_kappa_for_cone
    (v : Fin 3 → ℝ → Fin 4 → ℝ) (hv : ∀ j, Continuous (v j))
    (hspec : ∀ j : Fin 3, (v j 0 ∈ forward_light_cone) ∨
      (∃ w : Fin 4 → ℝ, w ∈ forward_light_cone ∧ ∀ κ : ℝ, v j κ = κ • w)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ j : Fin 3, v j κ ∈ forward_light_cone := by
  have hj_ex : ∀ j : Fin 3,
      ∃ δ : ℝ, 0 < δ ∧ ∀ κ ∈ Set.Ioo (0 : ℝ) δ, v j κ ∈ forward_light_cone := by
    intro j
    rcases hspec j with hv0 | ⟨w, hw, hvw⟩
    · have hopen : IsOpen ((v j) ⁻¹' forward_light_cone) :=
        p56_isOpen_forward_light_cone.preimage (hv j)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 hv0
      refine ⟨δ, hδ_pos, fun κ hκ => hδ_sub ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hκ.1.le]
      exact hκ.2
    · refine ⟨1, zero_lt_one, fun κ hκ => ?_⟩
      rw [hvw κ]
      refine ⟨mul_pos hκ.1 hw.1, ?_⟩
      have hsm : minkowskiInner (κ • w) (κ • w) = κ ^ 2 * minkowskiInner w w := by
        simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsm]
      exact mul_pos (sq_pos_of_pos hκ.1) hw.2
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hj_ex 0
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hj_ex 1
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := hj_ex 2
  let κ : ℝ := min δ0 (min δ1 δ2) / 2
  have hκ_pos : 0 < κ := half_pos (lt_min hδ0_pos (lt_min hδ1_pos hδ2_pos))
  refine ⟨κ, hκ_pos, fun j => ?_⟩
  rcases p55_fin3_cases j with rfl | rfl | rfl
  · exact hδ0 κ ⟨hκ_pos, (half_lt_self (lt_min hδ0_pos (lt_min hδ1_pos hδ2_pos))).trans_le
      (min_le_left _ _)⟩
  · exact hδ1 κ ⟨hκ_pos, (half_lt_self (lt_min hδ0_pos (lt_min hδ1_pos hδ2_pos))).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))⟩
  · exact hδ2 κ ⟨hκ_pos, (half_lt_self (lt_min hδ0_pos (lt_min hδ1_pos hδ2_pos))).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))⟩

private def p56_perm4 (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![a, b, c, d] (Finite.injective_iff_bijective.mp fun i j hij => by
    rcases p55_fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases p55_fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij <;>
      first | rfl | exact False.elim (hab hij) | exact False.elim (hac hij) |
        exact False.elim (had hij) | exact False.elim (hbc hij) |
        exact False.elim (hbd hij) | exact False.elim (hcd hij) |
        exact False.elim (hab hij.symm) | exact False.elim (hac hij.symm) |
        exact False.elim (had hij.symm) | exact False.elim (hbc hij.symm) |
        exact False.elim (hbd hij.symm) | exact False.elim (hcd hij.symm))

private lemma p56_perm4_apply (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let π := p56_perm4 a b c d hab hac had hbc hbd hcd
    π 0 = a ∧ π 1 = b ∧ π 2 = c ∧ π 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma p56_xSaddleR_apply (c₀ : ℝ) :
    let a := Real.sqrt ((c₀ - 2) / 8)
    let b := Real.sqrt c₀ / 2
    (p55_xSaddleR c₀ 0 0 = a ∧ p55_xSaddleR c₀ 0 1 = b ∧ p55_xSaddleR c₀ 0 2 = 0) ∧
    (p55_xSaddleR c₀ 1 0 = -a ∧ p55_xSaddleR c₀ 1 1 = 0 ∧ p55_xSaddleR c₀ 1 2 = b) ∧
    (p55_xSaddleR c₀ 2 0 = a ∧ p55_xSaddleR c₀ 2 1 = -b ∧ p55_xSaddleR c₀ 2 2 = 0) ∧
    (p55_xSaddleR c₀ 3 0 = -a ∧ p55_xSaddleR c₀ 3 1 = 0 ∧ p55_xSaddleR c₀ 3 2 = -b) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

private lemma p56_cyl_of_xy_mono (c₀ s₀ φ₀ cs ss : ℝ) (hcs : cs ^ 2 + ss ^ 2 = 1)
    (π : Equiv.Perm (Fin 4))
    (hΔ : ∀ j : Fin 3, 0 ≤ p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc))
    (htie : ∀ j : Fin 3, p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc) = 0 →
      let d := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
      0 < cs * d 1 + ss * d 2 ∧
      minkowskiInner ![cs * d 1 + ss * d 2, cs * d 0, ss * d 0, 0]
        ![cs * d 1 + ss * d 2, cs * d 0, ss * d 0, 0] > 0) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  let v : Fin 3 → ℝ → Fin 4 → ℝ := fun j κ =>
    let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
    let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
    ![Δ0 + κ * (cs * d0 1 + ss * d0 2), κ * cs * d0 0, κ * ss * d0 0, 0]
  have hv_cont : ∀ j, Continuous (v j) := fun j => by
    refine continuous_pi fun μ => ?_
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact continuous_const.add (continuous_id.mul continuous_const)
    · exact (continuous_id.mul continuous_const).mul continuous_const
    · exact (continuous_id.mul continuous_const).mul continuous_const
    · exact continuous_const
  obtain ⟨κ, _, hκ_cond⟩ := p56_exists_kappa_for_cone v hv_cont fun j => by
    have hnn := hΔ j
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · right
      let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
      obtain ⟨ht_pos, hm_pos⟩ := htie j h0.symm
      refine ⟨![cs * d0 1 + ss * d0 2, cs * d0 0, ss * d0 0, 0], ⟨ht_pos, hm_pos⟩, fun κ => ?_⟩
      ext μ
      rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
      · dsimp [v, d0]; rw [← h0]; simp
      · simp [v, d0]; ring
      · simp [v, d0]; ring
      · simp [v]
    · left
      have hv0 : v j 0 = ![p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc), 0, 0, 0] := by
        ext μ; rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [v]
      rw [hv0]
      refine ⟨hpos, ?_⟩
      simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      nlinarith only [hpos]
  exact p56_norm_cyl_XY_open_nbhd π cs ss hcs κ c₀ s₀ φ₀ hκ_cond

private lemma p56_two_two_s2_pair (c₀ s₀ φ₀ : ℝ)
    (π : Equiv.Perm (Fin 4))
    (h0 : p56_cylT s₀ φ₀ (π 0) = p56_cylT s₀ φ₀ (π 1))
    (h1 : p56_cylT s₀ φ₀ (π 1) < p56_cylT s₀ φ₀ (π 2))
    (h2 : p56_cylT s₀ φ₀ (π 2) = p56_cylT s₀ φ₀ (π 3))
    (cs ss : ℝ) (hcs : cs ^ 2 + ss ^ 2 = 1)
    (hpair0 : let d := p55_xSaddleR c₀ (π 0) - p55_xSaddleR c₀ (π 1)
      0 < cs * d 1 + ss * d 2 ∧
      minkowskiInner ![cs * d 1 + ss * d 2, cs * d 0, ss * d 0, 0]
        ![cs * d 1 + ss * d 2, cs * d 0, ss * d 0, 0] > 0)
    (hpair2 : let d := p55_xSaddleR c₀ (π 2) - p55_xSaddleR c₀ (π 3)
      0 < cs * d 1 + ss * d 2 ∧
      minkowskiInner ![cs * d 1 + ss * d 2, cs * d 0, ss * d 0, 0]
        ![cs * d 1 + ss * d 2, cs * d 0, ss * d 0, 0] > 0) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  refine p56_cyl_of_xy_mono c₀ s₀ φ₀ cs ss hcs π (fun j => ?_) (fun j hj => ?_)
  · rcases p55_fin3_cases j with rfl | rfl | rfl
    · change 0 ≤ p56_cylT s₀ φ₀ (π 1) - p56_cylT s₀ φ₀ (π 0); linarith only [h0]
    · change 0 ≤ p56_cylT s₀ φ₀ (π 2) - p56_cylT s₀ φ₀ (π 1); linarith only [h1]
    · change 0 ≤ p56_cylT s₀ φ₀ (π 3) - p56_cylT s₀ φ₀ (π 2); linarith only [h2]
  · rcases p55_fin3_cases j with rfl | rfl | rfl
    · exact hpair0
    · exfalso; change p56_cylT s₀ φ₀ (π 2) - p56_cylT s₀ φ₀ (π 1) = 0 at hj; linarith only [h1, hj]
    · exact hpair2

private lemma p56_three_BX_ok (c₀ s₀ φ₀ a b ch ch' sh' : ℝ)
    (hcs' : ch' ^ 2 - sh' ^ 2 = 1) (hpos' : 0 < ch')
    (hb_pos : 0 < b) (hmink : 0 < b ^ 2 - a ^ 2 * ch ^ 2)
    (π : Equiv.Perm (Fin 4))
    (hΔ : ∀ j : Fin 3, 0 ≤ p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc))
    (htie : ∀ j : Fin 3, p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc) = 0 →
      let d := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
      d 1 = b ∧ (ch' * d 0 - sh' * d 2 = a * ch ∨ ch' * d 0 - sh' * d 2 = -(a * ch))) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  let v : Fin 3 → ℝ → Fin 4 → ℝ := fun j κ =>
    let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
    let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
    ![ch' * Δ0 + κ * d0 1, κ * (ch' * d0 0 - sh' * d0 2), -sh' * Δ0, 0]
  have hv_cont : ∀ j, Continuous (v j) := fun j => by
    refine continuous_pi fun μ => ?_
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact continuous_const.add (continuous_id.mul continuous_const)
    · exact continuous_id.mul continuous_const
    · exact continuous_const
    · exact continuous_const
  obtain ⟨κ, _, hκ_cond⟩ := p56_exists_kappa_for_cone v hv_cont fun j => by
    rcases eq_or_lt_of_le (hΔ j) with h0 | hpos
    · right
      let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
      obtain ⟨hd1, hsp⟩ := htie j h0.symm
      have hd1' : p55_xSaddleR c₀ (π j.castSucc) 1 - p55_xSaddleR c₀ (π j.succ) 1 = b := hd1
      have hsp' : ch' * (p55_xSaddleR c₀ (π j.castSucc) 0 - p55_xSaddleR c₀ (π j.succ) 0) -
          sh' * (p55_xSaddleR c₀ (π j.castSucc) 2 - p55_xSaddleR c₀ (π j.succ) 2) = a * ch ∨
          ch' * (p55_xSaddleR c₀ (π j.castSucc) 0 - p55_xSaddleR c₀ (π j.succ) 0) -
          sh' * (p55_xSaddleR c₀ (π j.castSucc) 2 - p55_xSaddleR c₀ (π j.succ) 2) = -(a * ch) := hsp
      refine ⟨![d0 1, ch' * d0 0 - sh' * d0 2, 0, 0], ⟨?_, ?_⟩, fun κ => ?_⟩
      · simp only [Matrix.cons_val_zero]; exact hb_pos.trans_eq hd1'.symm
      · simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        dsimp [d0]
        rw [hd1']
        rcases hsp' with hsp' | hsp'
        · rw [hsp']
          have hid : b * b - (a * ch) * (a * ch) - 0 * 0 - 0 * 0 =
              b ^ 2 - a ^ 2 * ch ^ 2 := by ring
          linarith only [hid, hmink]
        · rw [hsp']
          have hid : b * b - (-(a * ch)) * (-(a * ch)) - 0 * 0 - 0 * 0 =
              b ^ 2 - a ^ 2 * ch ^ 2 := by ring
          linarith only [hid, hmink]
      · ext μ
        rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
        · dsimp [v, d0]; rw [← h0]; simp
        · simp [v, d0]
        · dsimp [v]; rw [← h0]; simp
        · simp [v]
    · left
      let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
      have hv0 : v j 0 = ![ch' * Δ0, 0, -sh' * Δ0, 0] := by
        ext μ; rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [v, Δ0]
      rw [hv0]
      refine ⟨mul_pos hpos' hpos, ?_⟩
      simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hid : (ch' * Δ0) * (ch' * Δ0) - 0 * 0 - (-sh' * Δ0) * (-sh' * Δ0) - 0 * 0 =
          (ch' ^ 2 - sh' ^ 2) * Δ0 ^ 2 := by ring
      rw [hid, hcs', one_mul]
      exact sq_pos_of_pos hpos
  exact p56_norm_cyl_BX_RY_open_nbhd π ch' sh' hcs' hpos' κ c₀ s₀ φ₀ hκ_cond

private lemma p56_three_BY_ok (c₀ s₀ φ₀ a b ch ch' sh' : ℝ)
    (hcs' : ch' ^ 2 - sh' ^ 2 = 1) (hpos' : 0 < ch')
    (hb_pos : 0 < b) (hmink : 0 < b ^ 2 - a ^ 2 * ch ^ 2)
    (π : Equiv.Perm (Fin 4))
    (hΔ : ∀ j : Fin 3, 0 ≤ p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc))
    (htie : ∀ j : Fin 3, p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc) = 0 →
      let d := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
      d 2 = b ∧ (ch' * d 0 - sh' * d 1 = a * ch ∨ ch' * d 0 - sh' * d 1 = -(a * ch))) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  let v : Fin 3 → ℝ → Fin 4 → ℝ := fun j κ =>
    let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
    let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
    ![ch' * Δ0 + κ * d0 2, -sh' * Δ0, κ * (ch' * d0 0 - sh' * d0 1), 0]
  have hv_cont : ∀ j, Continuous (v j) := fun j => by
    refine continuous_pi fun μ => ?_
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact continuous_const.add (continuous_id.mul continuous_const)
    · exact continuous_const
    · exact continuous_id.mul continuous_const
    · exact continuous_const
  obtain ⟨κ, _, hκ_cond⟩ := p56_exists_kappa_for_cone v hv_cont fun j => by
    rcases eq_or_lt_of_le (hΔ j) with h0 | hpos
    · right
      let d0 := p55_xSaddleR c₀ (π j.castSucc) - p55_xSaddleR c₀ (π j.succ)
      obtain ⟨hd2, hsp⟩ := htie j h0.symm
      have hd2' : p55_xSaddleR c₀ (π j.castSucc) 2 - p55_xSaddleR c₀ (π j.succ) 2 = b := hd2
      have hsp' : ch' * (p55_xSaddleR c₀ (π j.castSucc) 0 - p55_xSaddleR c₀ (π j.succ) 0) -
          sh' * (p55_xSaddleR c₀ (π j.castSucc) 1 - p55_xSaddleR c₀ (π j.succ) 1) = a * ch ∨
          ch' * (p55_xSaddleR c₀ (π j.castSucc) 0 - p55_xSaddleR c₀ (π j.succ) 0) -
          sh' * (p55_xSaddleR c₀ (π j.castSucc) 1 - p55_xSaddleR c₀ (π j.succ) 1) = -(a * ch) := hsp
      refine ⟨![d0 2, 0, ch' * d0 0 - sh' * d0 1, 0], ⟨?_, ?_⟩, fun κ => ?_⟩
      · simp only [Matrix.cons_val_zero]; exact hb_pos.trans_eq hd2'.symm
      · simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        dsimp [d0]
        rw [hd2']
        rcases hsp' with hsp' | hsp'
        · rw [hsp']
          have hid : b * b - 0 * 0 - (a * ch) * (a * ch) - 0 * 0 =
              b ^ 2 - a ^ 2 * ch ^ 2 := by ring
          linarith only [hid, hmink]
        · rw [hsp']
          have hid : b * b - 0 * 0 - (-(a * ch)) * (-(a * ch)) - 0 * 0 =
              b ^ 2 - a ^ 2 * ch ^ 2 := by ring
          linarith only [hid, hmink]
      · ext μ
        rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
        · dsimp [v, d0]; rw [← h0]; simp
        · dsimp [v]; rw [← h0]; simp
        · simp [v, d0]
        · simp [v]
    · left
      let Δ0 := p56_cylT s₀ φ₀ (π j.succ) - p56_cylT s₀ φ₀ (π j.castSucc)
      have hv0 : v j 0 = ![ch' * Δ0, -sh' * Δ0, 0, 0] := by
        ext μ; rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [v, Δ0]
      rw [hv0]
      refine ⟨mul_pos hpos' hpos, ?_⟩
      simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hid : (ch' * Δ0) * (ch' * Δ0) - (-sh' * Δ0) * (-sh' * Δ0) - 0 * 0 - 0 * 0 =
          (ch' ^ 2 - sh' ^ 2) * Δ0 ^ 2 := by ring
      rw [hid, hcs', one_mul]
      exact sq_pos_of_pos hpos
  exact p56_norm_cyl_BY_RX_open_nbhd π ch' sh' hcs' hpos' κ c₀ s₀ φ₀ hκ_cond

private lemma p56_s2_mink_pm (a b s2 : ℝ) (hs2_sq : s2 ^ 2 = 1 / 2)
    (hsb : 0 < s2 * b) (hm1 : 0 < s2 ^ 2 * (4 * b ^ 2) - 4 * a ^ 2)
    {d0 d1 d2 sg : ℝ} (hd0 : d0 = 2 * a ∨ d0 = -(2 * a)) (hsg : sg = 1 ∨ sg = -1)
    (hd1 : d1 = b) (hd2 : d2 = sg * b) :
    0 < s2 * d1 + (sg * s2) * d2 ∧
    minkowskiInner ![s2 * d1 + (sg * s2) * d2, s2 * d0, (sg * s2) * d0, 0]
      ![s2 * d1 + (sg * s2) * d2, s2 * d0, (sg * s2) * d0, 0] > 0 := by
  rw [hd1, hd2]
  rcases hsg with rfl | rfl
  · constructor
    · linarith only [hsb]
    · simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rcases hd0 with rfl | rfl
      · have hid : (s2 * b + 1 * s2 * (1 * b)) * (s2 * b + 1 * s2 * (1 * b)) -
            s2 * (2 * a) * (s2 * (2 * a)) - 1 * s2 * (2 * a) * (1 * s2 * (2 * a)) - 0 * 0 =
            4 * s2 ^ 2 * b ^ 2 - 8 * s2 ^ 2 * a ^ 2 := by ring
        have hid2 : 4 * s2 ^ 2 * b ^ 2 - 8 * s2 ^ 2 * a ^ 2 =
            s2 ^ 2 * (4 * b ^ 2) - 4 * a ^ 2 := by rw [hs2_sq]; ring
        linarith only [hid, hid2, hm1]
      · have hid : (s2 * b + 1 * s2 * (1 * b)) * (s2 * b + 1 * s2 * (1 * b)) -
            s2 * -(2 * a) * (s2 * -(2 * a)) - 1 * s2 * -(2 * a) * (1 * s2 * -(2 * a)) - 0 * 0 =
            4 * s2 ^ 2 * b ^ 2 - 8 * s2 ^ 2 * a ^ 2 := by ring
        have hid2 : 4 * s2 ^ 2 * b ^ 2 - 8 * s2 ^ 2 * a ^ 2 =
            s2 ^ 2 * (4 * b ^ 2) - 4 * a ^ 2 := by rw [hs2_sq]; ring
        linarith only [hid, hid2, hm1]
  · constructor
    · linarith only [hsb]
    · simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rcases hd0 with rfl | rfl
      · have hid : (s2 * b + -1 * s2 * (-1 * b)) * (s2 * b + -1 * s2 * (-1 * b)) -
            s2 * (2 * a) * (s2 * (2 * a)) - -1 * s2 * (2 * a) * (-1 * s2 * (2 * a)) - 0 * 0 =
            4 * s2 ^ 2 * b ^ 2 - 8 * s2 ^ 2 * a ^ 2 := by ring
        have hid2 : 4 * s2 ^ 2 * b ^ 2 - 8 * s2 ^ 2 * a ^ 2 =
            s2 ^ 2 * (4 * b ^ 2) - 4 * a ^ 2 := by rw [hs2_sq]; ring
        linarith only [hid, hid2, hm1]
      · have hid : (s2 * b + -1 * s2 * (-1 * b)) * (s2 * b + -1 * s2 * (-1 * b)) -
            s2 * -(2 * a) * (s2 * -(2 * a)) -
            -1 * s2 * -(2 * a) * (-1 * s2 * -(2 * a)) - 0 * 0 =
            4 * s2 ^ 2 * b ^ 2 - 8 * s2 ^ 2 * a ^ 2 := by ring
        have hid2 : 4 * s2 ^ 2 * b ^ 2 - 8 * s2 ^ 2 * a ^ 2 =
            s2 ^ 2 * (4 * b ^ 2) - 4 * a ^ 2 := by rw [hs2_sq]; ring
        linarith only [hid, hid2, hm1]

private lemma p56_s2_mink_orth (b s2 : ℝ) (hs2_sq : s2 ^ 2 = 1 / 2)
    (hsb : 0 < s2 * b) (hb2_pos : 0 < b ^ 2)
    {d0 d1 d2 : ℝ} (hd0 : d0 = 0)
    (h12 : (d1 = 2 * b ∧ d2 = 0) ∨ (d1 = 0 ∧ d2 = 2 * b)) :
    0 < s2 * d1 + s2 * d2 ∧
    minkowskiInner ![s2 * d1 + s2 * d2, s2 * d0, s2 * d0, 0]
      ![s2 * d1 + s2 * d2, s2 * d0, s2 * d0, 0] > 0 := by
  rw [hd0]
  rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · constructor
    · linarith only [hsb]
    · simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hid : (s2 * (2 * b) + s2 * 0) * (s2 * (2 * b) + s2 * 0) -
          s2 * 0 * (s2 * 0) - s2 * 0 * (s2 * 0) - 0 * 0 = 4 * s2 ^ 2 * b ^ 2 := by ring
      rw [hs2_sq] at hid
      linarith only [hid, hb2_pos]
  · constructor
    · linarith only [hsb]
    · simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have hid : (s2 * 0 + s2 * (2 * b)) * (s2 * 0 + s2 * (2 * b)) -
          s2 * 0 * (s2 * 0) - s2 * 0 * (s2 * 0) - 0 * 0 = 4 * s2 ^ 2 * b ^ 2 := by ring
      rw [hs2_sq] at hid
      linarith only [hid, hb2_pos]

private lemma p56_two_two_open_nbhd (c₀ s₀ φ₀ v1 v2 : ℝ) (hc : 2 < c₀) (hv12 : v1 < v2)
    (ht_dich : ∀ x : Fin 4, p56_cylT s₀ φ₀ x = v1 ∨ p56_cylT s₀ φ₀ x = v2)
    (hcnt : (∑ x : Fin 4, (if p56_cylT s₀ φ₀ x = v1 then (1 : ℕ) else 0)) = 2) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  let t : Fin 4 → ℝ := p56_cylT s₀ φ₀
  let a : ℝ := Real.sqrt ((c₀ - 2) / 8)
  let b : ℝ := Real.sqrt c₀ / 2
  have hb_pos : 0 < b := div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos
  have ha_sq : a ^ 2 = (c₀ - 2) / 8 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = c₀ / 4 := by rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  let s2 : ℝ := 1 / Real.sqrt 2
  have hs2_pos : 0 < s2 := div_pos one_pos (Real.sqrt_pos.mpr two_pos)
  have hs2_sq : s2 ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hcs_p : s2 ^ 2 + s2 ^ 2 = 1 := by rw [hs2_sq]; norm_num
  have hcs_m : s2 ^ 2 + (-s2) ^ 2 = 1 := by rw [neg_sq, hs2_sq]; norm_num
  have hsb : 0 < s2 * b := mul_pos hs2_pos hb_pos
  have hm1 : 0 < s2 ^ 2 * (4 * b ^ 2) - 4 * a ^ 2 := by
    rw [hs2_sq, hb_sq, ha_sq]; ring_nf; linarith only [hc]
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb_pos
  have hv_of_ne : ∀ {x : Fin 4}, t x ≠ v1 → t x = v2 := fun {x} hx =>
    (ht_dich x).resolve_left hx
  have hsum_expand : (if t 0 = v1 then (1 : ℕ) else 0) + (if t 1 = v1 then 1 else 0) +
      (if t 2 = v1 then 1 else 0) + (if t 3 = v1 then 1 else 0) = 2 := by
    simp only [Fin.sum_univ_four, add_assoc] at hcnt
    linarith only [hcnt]
  have hx := p56_xSaddleR_apply c₀
  rcases hx with ⟨⟨hx00, hx01, hx02⟩, ⟨hx10, hx11, hx12⟩,
    ⟨hx20, hx21, hx22⟩, ⟨hx30, hx31, hx32⟩⟩
  have hpm_case : ∀ (π : Equiv.Perm (Fin 4)) (p0 p1 p2 p3 : Fin 4),
      π 0 = p0 → π 1 = p1 → π 2 = p2 → π 3 = p3 →
      t p0 = v1 → t p1 = v1 → t p2 = v2 → t p3 = v2 →
      ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
      (p55_xSaddleR c₀ p0 0 - p55_xSaddleR c₀ p1 0 = 2 * a ∨
        p55_xSaddleR c₀ p0 0 - p55_xSaddleR c₀ p1 0 = -(2 * a)) →
      (p55_xSaddleR c₀ p2 0 - p55_xSaddleR c₀ p3 0 = 2 * a ∨
        p55_xSaddleR c₀ p2 0 - p55_xSaddleR c₀ p3 0 = -(2 * a)) →
      p55_xSaddleR c₀ p0 1 - p55_xSaddleR c₀ p1 1 = b →
      p55_xSaddleR c₀ p0 2 - p55_xSaddleR c₀ p1 2 = sg * b →
      p55_xSaddleR c₀ p2 1 - p55_xSaddleR c₀ p3 1 = b →
      p55_xSaddleR c₀ p2 2 - p55_xSaddleR c₀ p3 2 = sg * b →
      ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
        ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
          p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
    intro π p0 p1 p2 p3 hπ0 hπ1 hπ2 hπ3 ht0 ht1 ht2 ht3 sg hsg hd00 hd20 h01 h02 h21 h22
    have hcs_sg : s2 ^ 2 + (sg * s2) ^ 2 = 1 := by
      rcases hsg with rfl | rfl <;> [simpa using hcs_p; simpa using hcs_m]
    refine p56_two_two_s2_pair c₀ s₀ φ₀ π
      (by change t (π 0) = t (π 1); rw [hπ0, hπ1, ht0, ht1])
      (by change t (π 1) < t (π 2); rw [hπ1, hπ2, ht1, ht2]; exact hv12)
      (by change t (π 2) = t (π 3); rw [hπ2, hπ3, ht2, ht3])
      s2 (sg * s2) hcs_sg ?_ ?_
    · dsimp; simp only [hπ0, hπ1]
      exact p56_s2_mink_pm a b s2 hs2_sq hsb hm1 hd00 hsg h01 h02
    · dsimp; simp only [hπ2, hπ3]
      exact p56_s2_mink_pm a b s2 hs2_sq hsb hm1 hd20 hsg h21 h22
  by_cases h0 : t 0 = v1 <;> by_cases h1 : t 1 = v1 <;>
    by_cases h2 : t 2 = v1 <;> by_cases h3 : t 3 = v1 <;>
    simp only [h0, h1, h2, h3, ↓reduceIte] at hsum_expand
  · norm_num at hsum_expand
  · norm_num at hsum_expand
  · norm_num at hsum_expand
  · obtain ⟨hπ0, hπ1, hπ2, hπ3⟩ := p56_perm4_apply 0 1 3 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hpm_case _ 0 1 3 2 hπ0 hπ1 hπ2 hπ3 h0 h1 (hv_of_ne h3) (hv_of_ne h2) (-1) (Or.inr rfl)
      (Or.inl (by rw [hx00, hx10]; ring)) (Or.inr (by rw [hx30, hx20]; ring))
      (by rw [hx01, hx11]; ring) (by rw [hx02, hx12]; ring)
      (by rw [hx31, hx21]; ring) (by rw [hx32, hx22]; ring)
  · norm_num at hsum_expand
  · obtain ⟨hπ0, hπ1, hπ2, hπ3⟩ := p56_perm4_apply 0 2 1 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine p56_two_two_s2_pair c₀ s₀ φ₀ _
      (by change t _ = t _; rw [hπ0, hπ1, h0, h2])
      (by change t _ < t _; rw [hπ1, hπ2, h2, hv_of_ne h1]; exact hv12)
      (by change t _ = t _; rw [hπ2, hπ3, hv_of_ne h1, hv_of_ne h3]) s2 s2 hcs_p ?_ ?_
    · dsimp; simp only [hπ0, hπ1]
      exact p56_s2_mink_orth b s2 hs2_sq hsb hb2_pos (by rw [hx00, hx20]; ring)
        (Or.inl ⟨by rw [hx01, hx21]; ring, by rw [hx02, hx22]; ring⟩)
    · dsimp; simp only [hπ2, hπ3]
      exact p56_s2_mink_orth b s2 hs2_sq hsb hb2_pos (by rw [hx10, hx30]; ring)
        (Or.inr ⟨by rw [hx11, hx31]; ring, by rw [hx12, hx32]; ring⟩)
  · obtain ⟨hπ0, hπ1, hπ2, hπ3⟩ := p56_perm4_apply 0 3 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hpm_case _ 0 3 1 2 hπ0 hπ1 hπ2 hπ3 h0 h3 (hv_of_ne h1) (hv_of_ne h2) 1 (Or.inl rfl)
      (Or.inl (by rw [hx00, hx30]; ring)) (Or.inr (by rw [hx10, hx20]; ring))
      (by rw [hx01, hx31]; ring) (by rw [hx02, hx32]; ring)
      (by rw [hx11, hx21]; ring) (by rw [hx12, hx22]; ring)
  · norm_num at hsum_expand
  · norm_num at hsum_expand
  · obtain ⟨hπ0, hπ1, hπ2, hπ3⟩ := p56_perm4_apply 1 2 0 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hpm_case _ 1 2 0 3 hπ0 hπ1 hπ2 hπ3 h1 h2 (hv_of_ne h0) (hv_of_ne h3) 1 (Or.inl rfl)
      (Or.inr (by rw [hx10, hx20]; ring)) (Or.inl (by rw [hx00, hx30]; ring))
      (by rw [hx11, hx21]; ring) (by rw [hx12, hx22]; ring)
      (by rw [hx01, hx31]; ring) (by rw [hx02, hx32]; ring)
  · obtain ⟨hπ0, hπ1, hπ2, hπ3⟩ := p56_perm4_apply 1 3 0 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    refine p56_two_two_s2_pair c₀ s₀ φ₀ _
      (by change t _ = t _; rw [hπ0, hπ1, h1, h3])
      (by change t _ < t _; rw [hπ1, hπ2, h3, hv_of_ne h0]; exact hv12)
      (by change t _ = t _; rw [hπ2, hπ3, hv_of_ne h0, hv_of_ne h2]) s2 s2 hcs_p ?_ ?_
    · dsimp; simp only [hπ0, hπ1]
      exact p56_s2_mink_orth b s2 hs2_sq hsb hb2_pos (by rw [hx10, hx30]; ring)
        (Or.inr ⟨by rw [hx11, hx31]; ring, by rw [hx12, hx32]; ring⟩)
    · dsimp; simp only [hπ2, hπ3]
      exact p56_s2_mink_orth b s2 hs2_sq hsb hb2_pos (by rw [hx00, hx20]; ring)
        (Or.inl ⟨by rw [hx01, hx21]; ring, by rw [hx02, hx22]; ring⟩)
  · norm_num at hsum_expand
  · obtain ⟨hπ0, hπ1, hπ2, hπ3⟩ := p56_perm4_apply 3 2 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact hpm_case _ 3 2 0 1 hπ0 hπ1 hπ2 hπ3 h3 h2 (hv_of_ne h0) (hv_of_ne h1) (-1) (Or.inr rfl)
      (Or.inr (by rw [hx30, hx20]; ring)) (Or.inl (by rw [hx00, hx10]; ring))
      (by rw [hx31, hx21]; ring) (by rw [hx32, hx22]; ring)
      (by rw [hx01, hx11]; ring) (by rw [hx02, hx12]; ring)
  · norm_num at hsum_expand
  · norm_num at hsum_expand
  · norm_num at hsum_expand

private lemma p56_three_eq_open_nbhd (c₀ s₀ φ₀ v0 v1 : ℝ) (hc : 2 < c₀) (m : Fin 4)
    (hv01 : v0 < v1)
    (hspec : ((∀ x : Fin 4, x ≠ m → p56_cylT s₀ φ₀ x = v0) ∧ p56_cylT s₀ φ₀ m = v1) ∨
      ((∀ x : Fin 4, x ≠ m → p56_cylT s₀ φ₀ x = v1) ∧ p56_cylT s₀ φ₀ m = v0)) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  let a : ℝ := Real.sqrt ((c₀ - 2) / 8)
  let b : ℝ := Real.sqrt c₀ / 2
  have hb_pos : 0 < b := div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos
  have ha_sq : a ^ 2 = (c₀ - 2) / 8 := Real.sq_sqrt (by linarith)
  have hb_sq : b ^ 2 = c₀ / 4 := by rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
  let u : ℝ := a / b
  have hc_ne : c₀ ≠ 0 := by linarith
  have hu_sq : u ^ 2 = (c₀ - 2) / (2 * c₀) := by
    rw [div_pow, ha_sq, hb_sq]; field_simp [hc_ne]; ring
  have h1mu_pos : 0 < 1 - u ^ 2 := by
    rw [hu_sq]
    have heq : 1 - (c₀ - 2) / (2 * c₀) = (c₀ + 2) / (2 * c₀) := by
      field_simp [hc_ne]; ring
    rw [heq]; positivity
  let denom : ℝ := Real.sqrt (1 - u ^ 2)
  have hdenom_pos : 0 < denom := Real.sqrt_pos.mpr h1mu_pos
  have hdenom_sq : denom ^ 2 = 1 - u ^ 2 := Real.sq_sqrt h1mu_pos.le
  let ch : ℝ := 1 / denom
  let sh : ℝ := u / denom
  have hch_pos : 0 < ch := div_pos one_pos hdenom_pos
  have hchsh : ch ^ 2 - sh ^ 2 = 1 := by
    dsimp [ch, sh]
    rw [div_pow, div_pow, ← sub_div, one_pow, hdenom_sq]
    exact div_self h1mu_pos.ne'
  have hchsh_neg : ch ^ 2 - (-sh) ^ 2 = 1 := by simpa [neg_sq] using hchsh
  have hbsh : b * sh = a * ch := by
    dsimp [ch, sh, u]
    have hne : b ≠ 0 := hb_pos.ne'
    field_simp [hne, hdenom_pos.ne']
  have hch_sq : ch ^ 2 = 1 / (1 - u ^ 2) := by
    dsimp [ch]; rw [one_div, inv_pow, hdenom_sq, one_div]
  have hmink : 0 < b ^ 2 - a ^ 2 * ch ^ 2 := by
    have hid : b ^ 2 - a ^ 2 * ch ^ 2 = (b ^ 2 * (1 - u ^ 2) - a ^ 2) / (1 - u ^ 2) := by
      rw [hch_sq]; field_simp [h1mu_pos.ne']
    have hnum : b ^ 2 * (1 - u ^ 2) - a ^ 2 = 1 / 2 := by
      rw [hb_sq, hu_sq, ha_sq]; field_simp [hc_ne]; ring
    rw [hid, hnum]
    positivity
  have hx := p56_xSaddleR_apply c₀
  rcases hx with ⟨⟨hx00, hx01, hx02⟩, ⟨hx10, hx11, hx12⟩,
    ⟨hx20, hx21, hx22⟩, ⟨hx30, hx31, hx32⟩⟩
  have h12_by : p55_xSaddleR c₀ 1 2 - p55_xSaddleR c₀ 2 2 = b ∧
      ch * (p55_xSaddleR c₀ 1 0 - p55_xSaddleR c₀ 2 0) -
        (-sh) * (p55_xSaddleR c₀ 1 1 - p55_xSaddleR c₀ 2 1) = -(a * ch) := by
    rw [hx12, hx22, hx10, hx20, hx11, hx21]; constructor; · ring
    · calc ch * (-a - a) - -sh * (0 - -b) = -(2 * (a * ch)) + b * sh := by ring
        _ = -(2 * (a * ch)) + a * ch := by rw [hbsh]
        _ = -(a * ch) := by ring
  have h23 : p55_xSaddleR c₀ 2 2 - p55_xSaddleR c₀ 3 2 = b ∧
      ch * (p55_xSaddleR c₀ 2 0 - p55_xSaddleR c₀ 3 0) -
        (-sh) * (p55_xSaddleR c₀ 2 1 - p55_xSaddleR c₀ 3 1) = a * ch := by
    rw [hx22, hx32, hx20, hx30, hx21, hx31]; constructor; · ring
    · calc ch * (a - -a) - -sh * (-b - 0) = 2 * (a * ch) - b * sh := by ring
        _ = 2 * (a * ch) - a * ch := by rw [hbsh]
        _ = a * ch := by ring
  have h03_bx : p55_xSaddleR c₀ 0 1 - p55_xSaddleR c₀ 3 1 = b ∧
      ch * (p55_xSaddleR c₀ 0 0 - p55_xSaddleR c₀ 3 0) -
        sh * (p55_xSaddleR c₀ 0 2 - p55_xSaddleR c₀ 3 2) = a * ch := by
    rw [hx01, hx31, hx00, hx30, hx02, hx32]; constructor; · ring
    · calc ch * (a - -a) - sh * (0 - -b) = 2 * (a * ch) - b * sh := by ring
        _ = 2 * (a * ch) - a * ch := by rw [hbsh]
        _ = a * ch := by ring
  have h32_bx : p55_xSaddleR c₀ 3 1 - p55_xSaddleR c₀ 2 1 = b ∧
      ch * (p55_xSaddleR c₀ 3 0 - p55_xSaddleR c₀ 2 0) -
        sh * (p55_xSaddleR c₀ 3 2 - p55_xSaddleR c₀ 2 2) = -(a * ch) := by
    rw [hx31, hx21, hx30, hx20, hx32, hx22]; constructor; · ring
    · calc ch * (-a - a) - sh * (-b - 0) = -(2 * (a * ch)) + b * sh := by ring
        _ = -(2 * (a * ch)) + a * ch := by rw [hbsh]
        _ = -(a * ch) := by ring
  have h10_by : p55_xSaddleR c₀ 1 2 - p55_xSaddleR c₀ 0 2 = b ∧
      ch * (p55_xSaddleR c₀ 1 0 - p55_xSaddleR c₀ 0 0) -
        sh * (p55_xSaddleR c₀ 1 1 - p55_xSaddleR c₀ 0 1) = -(a * ch) := by
    rw [hx12, hx02, hx10, hx00, hx11, hx01]; constructor; · ring
    · calc ch * (-a - a) - sh * (0 - b) = -(2 * (a * ch)) + b * sh := by ring
        _ = -(2 * (a * ch)) + a * ch := by rw [hbsh]
        _ = -(a * ch) := by ring
  have h03_by : p55_xSaddleR c₀ 0 2 - p55_xSaddleR c₀ 3 2 = b ∧
      ch * (p55_xSaddleR c₀ 0 0 - p55_xSaddleR c₀ 3 0) -
        sh * (p55_xSaddleR c₀ 0 1 - p55_xSaddleR c₀ 3 1) = a * ch := by
    rw [hx02, hx32, hx00, hx30, hx01, hx31]; constructor; · ring
    · calc ch * (a - -a) - sh * (b - 0) = 2 * (a * ch) - b * sh := by ring
        _ = 2 * (a * ch) - a * ch := by rw [hbsh]
        _ = a * ch := by ring
  have h01_bx : p55_xSaddleR c₀ 0 1 - p55_xSaddleR c₀ 1 1 = b ∧
      ch * (p55_xSaddleR c₀ 0 0 - p55_xSaddleR c₀ 1 0) -
        (-sh) * (p55_xSaddleR c₀ 0 2 - p55_xSaddleR c₀ 1 2) = a * ch := by
    rw [hx01, hx11, hx00, hx10, hx02, hx12]; constructor; · ring
    · calc ch * (a - -a) - -sh * (0 - b) = 2 * (a * ch) - b * sh := by ring
        _ = 2 * (a * ch) - a * ch := by rw [hbsh]
        _ = a * ch := by ring
  have h12_bx : p55_xSaddleR c₀ 1 1 - p55_xSaddleR c₀ 2 1 = b ∧
      ch * (p55_xSaddleR c₀ 1 0 - p55_xSaddleR c₀ 2 0) -
        (-sh) * (p55_xSaddleR c₀ 1 2 - p55_xSaddleR c₀ 2 2) = -(a * ch) := by
    rw [hx11, hx21, hx10, hx20, hx12, hx22]; constructor; · ring
    · calc ch * (-a - a) - -sh * (b - 0) = -(2 * (a * ch)) + b * sh := by ring
        _ = -(2 * (a * ch)) + a * ch := by rw [hbsh]
        _ = -(a * ch) := by ring
  rcases hspec with ⟨ht, htm⟩ | ⟨ht, htm⟩ <;>
    rcases p55_fin4_cases m with rfl | rfl | rfl | rfl
  · let π := p56_perm4 1 2 3 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    obtain ⟨h0, h1, h2, h3⟩ :=
      p56_perm4_apply 1 2 3 0 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    refine p56_three_BY_ok c₀ s₀ φ₀ a b ch ch (-sh) hchsh_neg hch_pos hb_pos hmink π
      (fun j => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · change 0 ≤ p56_cylT s₀ φ₀ (π 1) - p56_cylT s₀ φ₀ (π 0)
          rw [h0, h1, ht 1 (by decide), ht 2 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 2) - p56_cylT s₀ φ₀ (π 1)
          rw [h1, h2, ht 2 (by decide), ht 3 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 3) - p56_cylT s₀ φ₀ (π 2)
          rw [h2, h3, ht 3 (by decide), htm]; linarith only [hv01])
      (fun j hj => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · dsimp; rw [h0, h1]; exact ⟨h12_by.1, Or.inr h12_by.2⟩
        · dsimp; rw [h1, h2]; exact ⟨h23.1, Or.inl h23.2⟩
        · exfalso; change p56_cylT s₀ φ₀ (π 3) - p56_cylT s₀ φ₀ (π 2) = 0 at hj
          rw [h2, h3, ht 3 (by decide), htm] at hj; linarith only [hv01, hj])
  · let π := p56_perm4 0 3 2 1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    obtain ⟨h0, h1, h2, h3⟩ :=
      p56_perm4_apply 0 3 2 1 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    refine p56_three_BX_ok c₀ s₀ φ₀ a b ch ch sh hchsh hch_pos hb_pos hmink π
      (fun j => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · change 0 ≤ p56_cylT s₀ φ₀ (π 1) - p56_cylT s₀ φ₀ (π 0)
          rw [h0, h1, ht 0 (by decide), ht 3 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 2) - p56_cylT s₀ φ₀ (π 1)
          rw [h1, h2, ht 3 (by decide), ht 2 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 3) - p56_cylT s₀ φ₀ (π 2)
          rw [h2, h3, ht 2 (by decide), htm]; linarith only [hv01])
      (fun j hj => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · dsimp; rw [h0, h1]; exact ⟨h03_bx.1, Or.inl h03_bx.2⟩
        · dsimp; rw [h1, h2]; exact ⟨h32_bx.1, Or.inr h32_bx.2⟩
        · exfalso; change p56_cylT s₀ φ₀ (π 3) - p56_cylT s₀ φ₀ (π 2) = 0 at hj
          rw [h2, h3, ht 2 (by decide), htm] at hj; linarith only [hv01, hj])
  · let π := p56_perm4 1 0 3 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    obtain ⟨h0, h1, h2, h3⟩ :=
      p56_perm4_apply 1 0 3 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    refine p56_three_BY_ok c₀ s₀ φ₀ a b ch ch sh hchsh hch_pos hb_pos hmink π
      (fun j => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · change 0 ≤ p56_cylT s₀ φ₀ (π 1) - p56_cylT s₀ φ₀ (π 0)
          rw [h0, h1, ht 1 (by decide), ht 0 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 2) - p56_cylT s₀ φ₀ (π 1)
          rw [h1, h2, ht 0 (by decide), ht 3 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 3) - p56_cylT s₀ φ₀ (π 2)
          rw [h2, h3, ht 3 (by decide), htm]; linarith only [hv01])
      (fun j hj => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · dsimp; rw [h0, h1]; exact ⟨h10_by.1, Or.inr h10_by.2⟩
        · dsimp; rw [h1, h2]; exact ⟨h03_by.1, Or.inl h03_by.2⟩
        · exfalso; change p56_cylT s₀ φ₀ (π 3) - p56_cylT s₀ φ₀ (π 2) = 0 at hj
          rw [h2, h3, ht 3 (by decide), htm] at hj; linarith only [hv01, hj])
  · refine p56_three_BX_ok c₀ s₀ φ₀ a b ch ch (-sh) hchsh_neg hch_pos hb_pos hmink
      (1 : Equiv.Perm (Fin 4))
      (fun j => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · change 0 ≤ p56_cylT s₀ φ₀ 1 - p56_cylT s₀ φ₀ 0
          rw [ht 0 (by decide), ht 1 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ 2 - p56_cylT s₀ φ₀ 1
          rw [ht 1 (by decide), ht 2 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ 3 - p56_cylT s₀ φ₀ 2
          rw [ht 2 (by decide), htm]; linarith only [hv01])
      (fun j hj => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · dsimp; exact ⟨h01_bx.1, Or.inl h01_bx.2⟩
        · dsimp; exact ⟨h12_bx.1, Or.inr h12_bx.2⟩
        · exfalso; change p56_cylT s₀ φ₀ 3 - p56_cylT s₀ φ₀ 2 = 0 at hj
          rw [ht 2 (by decide), htm] at hj; linarith only [hv01, hj])
  · refine p56_three_BY_ok c₀ s₀ φ₀ a b ch ch (-sh) hchsh_neg hch_pos hb_pos hmink
      (1 : Equiv.Perm (Fin 4))
      (fun j => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · change 0 ≤ p56_cylT s₀ φ₀ 1 - p56_cylT s₀ φ₀ 0
          rw [htm, ht 1 (by decide)]; linarith only [hv01]
        · change 0 ≤ p56_cylT s₀ φ₀ 2 - p56_cylT s₀ φ₀ 1
          rw [ht 1 (by decide), ht 2 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ 3 - p56_cylT s₀ φ₀ 2
          rw [ht 2 (by decide), ht 3 (by decide), sub_self])
      (fun j hj => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · exfalso; change p56_cylT s₀ φ₀ 1 - p56_cylT s₀ φ₀ 0 = 0 at hj
          rw [htm, ht 1 (by decide)] at hj; linarith only [hv01, hj]
        · dsimp; exact ⟨h12_by.1, Or.inr h12_by.2⟩
        · dsimp; exact ⟨h23.1, Or.inl h23.2⟩)
  · let π := p56_perm4 1 0 3 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    obtain ⟨h0, h1, h2, h3⟩ :=
      p56_perm4_apply 1 0 3 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    refine p56_three_BX_ok c₀ s₀ φ₀ a b ch ch sh hchsh hch_pos hb_pos hmink π
      (fun j => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · change 0 ≤ p56_cylT s₀ φ₀ (π 1) - p56_cylT s₀ φ₀ (π 0)
          rw [h0, h1, htm, ht 0 (by decide)]; linarith only [hv01]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 2) - p56_cylT s₀ φ₀ (π 1)
          rw [h1, h2, ht 0 (by decide), ht 3 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 3) - p56_cylT s₀ φ₀ (π 2)
          rw [h2, h3, ht 3 (by decide), ht 2 (by decide), sub_self])
      (fun j hj => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · exfalso; change p56_cylT s₀ φ₀ (π 1) - p56_cylT s₀ φ₀ (π 0) = 0 at hj
          rw [h0, h1, htm, ht 0 (by decide)] at hj; linarith only [hv01, hj]
        · dsimp; rw [h1, h2]; exact ⟨h03_bx.1, Or.inl h03_bx.2⟩
        · dsimp; rw [h2, h3]; exact ⟨h32_bx.1, Or.inr h32_bx.2⟩)
  · let π := p56_perm4 2 1 0 3 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    obtain ⟨h0, h1, h2, h3⟩ :=
      p56_perm4_apply 2 1 0 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    refine p56_three_BY_ok c₀ s₀ φ₀ a b ch ch sh hchsh hch_pos hb_pos hmink π
      (fun j => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · change 0 ≤ p56_cylT s₀ φ₀ (π 1) - p56_cylT s₀ φ₀ (π 0)
          rw [h0, h1, htm, ht 1 (by decide)]; linarith only [hv01]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 2) - p56_cylT s₀ φ₀ (π 1)
          rw [h1, h2, ht 1 (by decide), ht 0 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 3) - p56_cylT s₀ φ₀ (π 2)
          rw [h2, h3, ht 0 (by decide), ht 3 (by decide), sub_self])
      (fun j hj => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · exfalso; change p56_cylT s₀ φ₀ (π 1) - p56_cylT s₀ φ₀ (π 0) = 0 at hj
          rw [h0, h1, htm, ht 1 (by decide)] at hj; linarith only [hv01, hj]
        · dsimp; rw [h1, h2]; exact ⟨h10_by.1, Or.inr h10_by.2⟩
        · dsimp; rw [h2, h3]; exact ⟨h03_by.1, Or.inl h03_by.2⟩)
  · let π := p56_perm4 3 0 1 2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    obtain ⟨h0, h1, h2, h3⟩ :=
      p56_perm4_apply 3 0 1 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
    refine p56_three_BX_ok c₀ s₀ φ₀ a b ch ch (-sh) hchsh_neg hch_pos hb_pos hmink π
      (fun j => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · change 0 ≤ p56_cylT s₀ φ₀ (π 1) - p56_cylT s₀ φ₀ (π 0)
          rw [h0, h1, htm, ht 0 (by decide)]; linarith only [hv01]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 2) - p56_cylT s₀ φ₀ (π 1)
          rw [h1, h2, ht 0 (by decide), ht 1 (by decide), sub_self]
        · change 0 ≤ p56_cylT s₀ φ₀ (π 3) - p56_cylT s₀ φ₀ (π 2)
          rw [h2, h3, ht 1 (by decide), ht 2 (by decide), sub_self])
      (fun j hj => by
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · exfalso; change p56_cylT s₀ φ₀ (π 1) - p56_cylT s₀ φ₀ (π 0) = 0 at hj
          rw [h0, h1, htm, ht 0 (by decide)] at hj; linarith only [hv01, hj]
        · dsimp; rw [h1, h2]; exact ⟨h01_bx.1, Or.inl h01_bx.2⟩
        · dsimp; rw [h2, h3]; exact ⟨h12_bx.1, Or.inr h12_bx.2⟩)

private lemma p56_xSaddle_cyl_open_nbhd {c₀ s₀ φ₀ : ℝ} (hc : 2 < c₀) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
  let t : Fin 4 → ℝ := p56_cylT s₀ φ₀
  obtain ⟨π₀, hle01, hle12, hle23⟩ := p56_exists_mono_perm t
  have hsp : ∀ i j : Fin 4, i ≠ j →
      minkowskiInner (p55_xSaddleR c₀ i - p55_xSaddleR c₀ j)
        (p55_xSaddleR c₀ i - p55_xSaddleR c₀ j) < 0 :=
    fun i j hij => p56_xSaddle_diff_sp hc i j hij
  have hΔ_mono : ∀ j : Fin 3, 0 ≤ t (π₀ j.succ) - t (π₀ j.castSucc) := fun j => by
    rcases p55_fin3_cases j with rfl | rfl | rfl
    · change 0 ≤ t (π₀ 1) - t (π₀ 0); linarith only [hle01]
    · change 0 ≤ t (π₀ 2) - t (π₀ 1); linarith only [hle12]
    · change 0 ≤ t (π₀ 3) - t (π₀ 2); linarith only [hle23]
  have hone_tie : ∀ (j_tie : Fin 3),
      (∀ j : Fin 3, j ≠ j_tie → t (π₀ j.castSucc) < t (π₀ j.succ)) →
      ∃ (U : Set (ℝ × ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (c₀, s₀, φ₀) ∈ U ∧ 0 < δ ∧
        ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
          p56_cylCfg p.1 p.2.1 p.2.2 r ∈ permutedExtendedTube 4 := by
    intro j_tie hlt
    have hne : π₀ j_tie.castSucc ≠ π₀ j_tie.succ :=
      π₀.injective.ne (by simp [Fin.ext_iff])
    obtain ⟨cs, ss, hcs, ht_pos, hm_pos⟩ :=
      p56_exists_cBoost_spacelike_pair (p55_xSaddleR c₀) (p56_xSaddleR_z_zero c₀) hsp
        (π₀ j_tie.castSucc) (π₀ j_tie.succ) hne
    refine p56_cyl_of_xy_mono c₀ s₀ φ₀ cs ss hcs π₀ hΔ_mono fun j hj => ?_
    have hj_eq : j = j_tie := by
      by_contra hne_j
      linarith [hlt j hne_j]
    subst hj_eq
    exact ⟨ht_pos, hm_pos⟩
  rcases eq_or_lt_of_le hle01 with h01 | h01
  · rcases eq_or_lt_of_le hle12 with h12 | h12
    · rcases eq_or_lt_of_le hle23 with h23 | h23
      · exfalso
        have huniq : ∀ x : Fin 4, t x = t (π₀ 0) := fun x => by
          obtain ⟨k, rfl⟩ := π₀.surjective x
          rcases p55_fin4_cases k with rfl | rfl | rfl | rfl
          · rfl
          · exact h01.symm
          · exact h12.symm.trans h01.symm
          · exact h23.symm.trans (h12.symm.trans h01.symm)
        exact p56_cylT_not_const s₀ φ₀ ⟨(huniq 0).trans (huniq 1).symm,
          (huniq 1).trans (huniq 2).symm, (huniq 2).trans (huniq 3).symm⟩
      · refine p56_three_eq_open_nbhd c₀ s₀ φ₀ (t (π₀ 0)) (t (π₀ 3)) hc (π₀ 3)
          (by linarith only [h01, h12, h23]) (Or.inl ⟨fun x hx => ?_, rfl⟩)
        obtain ⟨k, rfl⟩ := π₀.surjective x
        rcases p55_fin4_cases k with rfl | rfl | rfl | rfl
        · rfl
        · exact h01.symm
        · exact h12.symm.trans h01.symm
        · exact False.elim (hx rfl)
    · rcases eq_or_lt_of_le hle23 with h23 | h23
      · refine p56_two_two_open_nbhd c₀ s₀ φ₀ (t (π₀ 0)) (t (π₀ 2)) hc
          (by linarith only [h01, h12]) (fun x => ?_) ?_
        · obtain ⟨k, rfl⟩ := π₀.surjective x
          rcases p55_fin4_cases k with rfl | rfl | rfl | rfl
          · left; rfl
          · left; exact h01.symm
          · right; rfl
          · right; exact h23.symm
        · change (∑ x : Fin 4, if t x = t (π₀ 0) then (1 : ℕ) else 0) = 2
          rw [← Equiv.sum_comp π₀ (fun x : Fin 4 => if t x = t (π₀ 0) then (1 : ℕ) else 0)]
          have hne2 : t (π₀ 2) ≠ t (π₀ 0) := by linarith only [h01, h12]
          have hne3 : t (π₀ 3) ≠ t (π₀ 0) := by linarith only [h01, h12, h23]
          simp only [Fin.sum_univ_four, ite_true, ite_eq_left h01.symm, ite_eq_right hne2,
            ite_eq_right hne3]
      · refine hone_tie 0 fun j hj => ?_
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · exact False.elim (hj rfl)
        · exact h12
        · exact h23
  · rcases eq_or_lt_of_le hle12 with h12 | h12
    · rcases eq_or_lt_of_le hle23 with h23 | h23
      · refine p56_three_eq_open_nbhd c₀ s₀ φ₀ (t (π₀ 0)) (t (π₀ 1)) hc (π₀ 0) h01
          (Or.inr ⟨fun x hx => ?_, rfl⟩)
        obtain ⟨k, rfl⟩ := π₀.surjective x
        rcases p55_fin4_cases k with rfl | rfl | rfl | rfl
        · exact False.elim (hx rfl)
        · rfl
        · exact h12.symm
        · exact h23.symm.trans h12.symm
      · refine hone_tie 1 fun j hj => ?_
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · exact h01
        · exact False.elim (hj rfl)
        · exact h23
    · rcases eq_or_lt_of_le hle23 with h23 | h23
      · refine hone_tie 2 fun j hj => ?_
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · exact h01
        · exact h12
        · exact False.elim (hj rfl)
      · refine p56_cyl_of_xy_mono c₀ s₀ φ₀ 1 0 (by norm_num) π₀ hΔ_mono fun j hj => ?_
        rcases p55_fin3_cases j with rfl | rfl | rfl
        · exfalso; change t (π₀ 1) - t (π₀ 0) = 0 at hj; linarith only [h01, hj]
        · exfalso; change t (π₀ 2) - t (π₀ 1) = 0 at hj; linarith only [h12, hj]
        · exfalso; change t (π₀ 3) - t (π₀ 2) = 0 at hj; linarith only [h23, hj]

private lemma p56_exists_uniform_cyl_radius {c₀ : ℝ} (hc₀ : 4 ≤ c₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀, ∀ s ∈ Set.Icc (0 : ℝ) 10, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        p56_cylCfg c s φ r₀ ∈ permutedExtendedTube 4 := by
  classical
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (39 / 10 : ℝ) c₀ ×ˢ (Set.Icc (0 : ℝ) 10 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let Ufn : (ℝ × ℝ × ℝ) → Set (ℝ × ℝ × ℝ) := fun p =>
    if hp : 39 / 10 ≤ p.1 then
      (p56_xSaddle_cyl_open_nbhd (s₀ := p.2.1) (φ₀ := p.2.2) (by linarith)).choose
    else ∅
  let δfn : (ℝ × ℝ × ℝ) → ℝ := fun p =>
    if hp : 39 / 10 ≤ p.1 then
      (p56_xSaddle_cyl_open_nbhd (s₀ := p.2.1) (φ₀ := p.2.2) (by linarith)).choose_spec.choose
    else 1
  have hU_open : ∀ p, IsOpen (Ufn p) := fun p => by
    dsimp [Ufn]; split_ifs with hp
    · exact (p56_xSaddle_cyl_open_nbhd (by linarith : 2 < p.1)).choose_spec.choose_spec.1
    · exact isOpen_empty
  have hδ_pos : ∀ p, 0 < δfn p := fun p => by
    dsimp [δfn]; split_ifs with hp
    · exact (p56_xSaddle_cyl_open_nbhd (by linarith : 2 < p.1)).choose_spec.choose_spec.2.2.1
    · exact zero_lt_one
  have hcover : K ⊆ ⋃ p, Ufn p := fun p hp => by
    have hp39 : 39 / 10 ≤ p.1 := hp.1.1
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    dsimp [Ufn]; rw [dite_eq_left hp39]
    exact (p56_xSaddle_cyl_open_nbhd (by linarith : 2 < p.1)).choose_spec.choose_spec.2.1
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Ufn hU_open hcover
  have hmem0 : ((39 / 10 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ K :=
    ⟨⟨le_rfl, by linarith⟩, ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩⟩
  have hne : t.Nonempty := by
    rcases Set.mem_iUnion₂.mp (ht hmem0) with ⟨q, hqt, _⟩
    exact ⟨q, hqt⟩
  let r₀ : ℝ := (t.image δfn).min' (hne.image _) / 2
  have hmin_pos : 0 < (t.image δfn).min' (hne.image _) := by
    rw [Finset.lt_min'_iff]
    rintro _ hq
    rcases Finset.mem_image.mp hq with ⟨q, _, rfl⟩
    exact hδ_pos q
  have hr₀_pos : 0 < r₀ := half_pos hmin_pos
  refine ⟨r₀, hr₀_pos, fun c hc s hs φ hφ => ?_⟩
  have hmemK : (c, s, φ) ∈ K := ⟨hc, ⟨hs, hφ⟩⟩
  rcases Set.mem_iUnion₂.mp (ht hmemK) with ⟨q, hqt, hmem⟩
  have hq39 : 39 / 10 ≤ q.1 := by
    by_contra hnq
    dsimp [Ufn] at hmem
    rw [dite_eq_right hnq] at hmem
    exact hmem
  have hr₀_lt : r₀ < δfn q := by
    have hle : (t.image δfn).min' (hne.image _) ≤ δfn q :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hqt)
    exact (half_lt_self hmin_pos).trans_le hle
  dsimp [Ufn] at hmem
  rw [dite_eq_left hq39] at hmem
  dsimp [δfn] at hr₀_lt
  rw [dite_eq_left hq39] at hr₀_lt
  have hspec :=
    (p56_xSaddle_cyl_open_nbhd (c₀ := q.1) (s₀ := q.2.1) (φ₀ := q.2.2)
      (by linarith only [hq39])).choose_spec.choose_spec
  exact hspec.2.2.2 (c, s, φ) hmem r₀ ⟨hr₀_pos, hr₀_lt⟩

private lemma p56_exists_uniform_ball_of_compact_subset_open {α : Type*} [PseudoMetricSpace α]
    {K O : Set α} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q ∈ K, Metric.ball q ρ ⊆ O := by
  by_cases hKne : K.Nonempty
  · have hpt : ∀ p : K, ∃ r : ℝ, 0 < r ∧ Metric.ball p.1 r ⊆ O := fun p =>
      Metric.isOpen_iff.mp hO p.1 (hKO p.2)
    choose r hr_pos hr_sub using hpt
    have hcov : K ⊆ ⋃ p : K, Metric.ball p.1 (r p / 2) := fun q hq =>
      Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨q, hq⟩))⟩
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun p : K => Metric.ball p.1 (r p / 2))
      (fun _ => Metric.isOpen_ball) hcov
    have hFne : F.Nonempty := by
      rcases hKne with ⟨q₀, hq₀⟩
      have hm := hF hq₀
      simp only [Set.mem_iUnion, exists_prop] at hm
      rcases hm with ⟨p, hpF, _⟩
      exact ⟨p, hpF⟩
    let ρ : ℝ := F.inf' hFne (fun p => r p / 2)
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hFne).mpr fun p _ => half_pos (hr_pos p)
    refine ⟨ρ, hρ_pos, fun q hq x hx => ?_⟩
    have hm := hF hq
    simp only [Set.mem_iUnion, exists_prop] at hm
    rcases hm with ⟨p, hpF, hqp⟩
    have hρ_le : ρ ≤ r p / 2 := Finset.inf'_le (fun p : K => r p / 2) hpF
    have hxp : dist x p.1 < r p := by
      have h1 : dist x q < ρ := Metric.mem_ball.mp hx
      have h2 : dist q p.1 < r p / 2 := Metric.mem_ball.mp hqp
      have h3 := dist_triangle x q p.1
      linarith
    exact hr_sub p (Metric.mem_ball.mpr hxp)
  · refine ⟨1, zero_lt_one, fun q hq => False.elim (hKne ⟨q, hq⟩)⟩

private def p56_hartogsγ (r₀ : ℝ) (z : Fin 4 → Fin 4 → ℂ) (u : ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i μ => z i μ + ((r₀ : ℂ) * u) * p56_w0 i μ

private noncomputable def p56_hartogsSeg (r₀ : ℝ) (q : ℝ × ℝ) : Fin 4 → Fin 4 → ℂ :=
  fun i μ => p55_coeRealCfg (p55_xSaddleR q.1) i μ + ((r₀ * q.2 : ℝ) : ℂ) * p56_v3 i μ

private lemma p56_contDiff_hartogsγ (r₀ : ℝ) :
    ContDiff ℂ 1 (Function.uncurry (p56_hartogsγ r₀)) := by
  have h_eq : Function.uncurry (p56_hartogsγ r₀) =
      fun q : (Fin 4 → Fin 4 → ℂ) × ℂ =>
        q.1 + fun i μ => ((r₀ : ℂ) * q.2) * p56_w0 i μ := rfl
  rw [h_eq]
  refine contDiff_fst.add (contDiff_pi.mpr fun i => contDiff_pi.mpr fun μ => ?_)
  exact (contDiff_const.mul contDiff_snd).mul contDiff_const

private lemma p56_continuous_hartogsSeg (r₀ : ℝ) : Continuous (p56_hartogsSeg r₀) := by
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  exact (Complex.continuous_ofReal.comp
    ((continuous_apply μ).comp ((continuous_apply i).comp
      (p55_continuous_xSaddleR.comp continuous_fst)))).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).mul continuous_const)

private lemma p56_hartogs_sphere_mem {r₀ c s : ℝ} {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1)
    (hcyl : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      p56_cylCfg c s φ r₀ ∈ permutedExtendedTube 4) :
    p56_hartogsγ r₀ (p56_hartogsSeg r₀ (c, s)) u ∈ permutedExtendedTube 4 := by
  let θ : ℝ := Complex.arg u
  let φ : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
  have hφ_mem : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp [φ]
    split_ifs with h0
    · exact ⟨h0, (Complex.arg_le_pi u).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg u], by linarith⟩
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) = u := by
    have hnorm : (‖u‖ : ℂ) = 1 := by simp [mem_sphere_zero_iff_norm.mp hu]
    have harg := Complex.norm_mul_exp_arg_mul_I u
    rw [hnorm, one_mul] at harg
    dsimp [φ]
    split_ifs with h0
    · exact harg
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, harg]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [Complex.exp_mul_I]; simp
      rw [h2pi, mul_one]
  have hcfg : p56_hartogsγ r₀ (p56_hartogsSeg r₀ (c, s)) u = p56_cylCfg c s φ r₀ := by
    rw [p56_cylCfg_eq_affine]
    ext i μ
    dsimp [p56_hartogsγ, p56_hartogsSeg]
    rw [hexp]
  rw [hcfg]
  exact hcyl φ hφ_mem

private lemma p56_hartogs_topDisc_mem {r₀ : ℝ} (hr₀_pos : 0 < r₀) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    p56_hartogsγ r₀ (p56_hartogsSeg r₀ (39 / 10, 10)) u ∈ permutedExtendedTube 4 := by
  refine (forward_tube_subset_extended_tube_n 4).trans
    (extended_tube_subset_permutedExtendedTube 4) ?_
  intro j hj
  have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  have hre_le : |u.re| ≤ 1 := (Complex.abs_re_le_norm u).trans hu_norm
  have him_le : |u.im| ≤ 1 := (Complex.abs_im_le_norm u).trans hu_norm
  let ztop := p56_hartogsγ r₀ (p56_hartogsSeg r₀ (39 / 10, 10)) u
  have hdif_mu : ∀ μ : Fin 4,
      -((ztop j - ztop ⟨j.val + 1, hj⟩) μ).im =
        if μ = 0 then
          10 * r₀ * (p56_t3 ⟨j.val + 1, hj⟩ - p56_t3 j) +
          r₀ * (u.im * (p56_t1 ⟨j.val + 1, hj⟩ - p56_t1 j) +
            u.re * (p56_t2 ⟨j.val + 1, hj⟩ - p56_t2 j))
        else 0 := fun μ => by
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · dsimp [ztop, p56_hartogsγ, p56_hartogsSeg, p55_coeRealCfg, p56_v3, p56_w0]
      simp
      ring
    · dsimp [ztop, p56_hartogsγ, p56_hartogsSeg, p55_coeRealCfg, p56_v3, p56_w0]; simp
    · dsimp [ztop, p56_hartogsγ, p56_hartogsSeg, p55_coeRealCfg, p56_v3, p56_w0]; simp
    · dsimp [ztop, p56_hartogsγ, p56_hartogsSeg, p55_coeRealCfg, p56_v3, p56_w0]; simp
  have hvec : (fun μ => -((ztop j - ztop ⟨j.val + 1, hj⟩) μ).im) =
      ![ -((ztop j - ztop ⟨j.val + 1, hj⟩) 0).im, 0, 0, 0] := by
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · rfl
    · rw [hdif_mu 1]; rfl
    · rw [hdif_mu 2]; rfl
    · rw [hdif_mu 3]; rfl
  rw [hvec]
  have ht0 : 0 < -((ztop j - ztop ⟨j.val + 1, hj⟩) 0).im := by
    rw [hdif_mu 0, ite_eq_left rfl]
    have hfac : 10 * r₀ * (p56_t3 ⟨j.val + 1, hj⟩ - p56_t3 j) +
        r₀ * (u.im * (p56_t1 ⟨j.val + 1, hj⟩ - p56_t1 j) +
          u.re * (p56_t2 ⟨j.val + 1, hj⟩ - p56_t2 j)) =
        r₀ * (10 * (p56_t3 ⟨j.val + 1, hj⟩ - p56_t3 j) +
          (u.im * (p56_t1 ⟨j.val + 1, hj⟩ - p56_t1 j) +
            u.re * (p56_t2 ⟨j.val + 1, hj⟩ - p56_t2 j))) := by ring
    rw [hfac]
    refine mul_pos hr₀_pos ?_
    rcases p55_fin4_cases j with rfl | rfl | rfl | rfl
    · dsimp [p56_t3, p56_t1, p56_t2]
      linarith [abs_le.mp hre_le, abs_le.mp him_le]
    · dsimp [p56_t3, p56_t1, p56_t2]
      linarith [abs_le.mp hre_le]
    · dsimp [p56_t3, p56_t1, p56_t2]
      linarith [abs_le.mp hre_le, abs_le.mp him_le]
    · omega
  refine ⟨ht0, ?_⟩
  rw [minkowskiInner_explicit]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_pos_of_pos ht0]

private lemma p56_hartogs_seg39_mem {r₀ s : ℝ} (hr₀_pos : 0 < r₀) (hs_pos : 0 < s) :
    p56_hartogsSeg r₀ (39 / 10, s) ∈ permutedExtendedTube 4 := by
  refine (forward_tube_subset_extended_tube_n 4).trans
    (extended_tube_subset_permutedExtendedTube 4) ?_
  intro j hj
  have him : (fun μ => -((p56_hartogsSeg r₀ (39 / 10, s) j -
      p56_hartogsSeg r₀ (39 / 10, s) ⟨j.val + 1, hj⟩) μ).im) = ![r₀ * s, 0, 0, 0] := by
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · rcases p55_fin4_cases j with rfl | rfl | rfl | rfl
      · simp [p56_hartogsSeg, p55_coeRealCfg, p56_v3, p56_t3]
      · simp [p56_hartogsSeg, p55_coeRealCfg, p56_v3, p56_t3]; ring
      · simp [p56_hartogsSeg, p55_coeRealCfg, p56_v3, p56_t3]; ring
      · omega
    · simp [p56_hartogsSeg, p55_coeRealCfg, p56_v3]
    · simp [p56_hartogsSeg, p55_coeRealCfg, p56_v3]
    · simp [p56_hartogsSeg, p55_coeRealCfg, p56_v3]
  rw [him]
  refine ⟨mul_pos hr₀_pos hs_pos, ?_⟩
  rw [minkowskiInner_explicit]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_pos_of_pos (mul_pos hr₀_pos hs_pos)]

private lemma p56_exists_hartogs_cfg_extension {c₀ : ℝ} (hc₀ : 4 ≤ c₀) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ W_cfg : Set (Fin 4 → Fin 4 → ℂ),
      IsOpen W_cfg ∧
      (∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀, p55_coeRealCfg (p55_xSaddleR c) ∈ W_cfg) ∧
      Metric.ball (p55_coeRealCfg (p55_xSaddleR (39 / 10))) ρ₀ ⊆ W_cfg ∩ permutedExtendedTube 4 ∧
      ∀ f : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ f invariantPermutedTube4 →
        ∃ G_cfg : (Fin 4 → Fin 4 → ℂ) → ℂ,
          DifferentiableOn ℂ G_cfg W_cfg ∧
          Set.EqOn G_cfg (f ∘ invariantMap4)
            (Metric.ball (p55_coeRealCfg (p55_xSaddleR (39 / 10))) ρ₀) := by
  classical
  obtain ⟨r₀, hr₀_pos, hcyl_r0⟩ := p56_exists_uniform_cyl_radius hc₀
  let γ := p56_hartogsγ r₀
  let p_seg := p56_hartogsSeg r₀
  let B2d : Set (ℝ × ℝ) := Set.Icc (39 / 10 : ℝ) c₀ ×ˢ Set.Icc (0 : ℝ) 10
  let L_seg : Set (Fin 4 → Fin 4 → ℂ) := p_seg '' B2d
  have hL_comp : IsCompact L_seg :=
    (isCompact_Icc.prod isCompact_Icc).image (p56_continuous_hartogsSeg r₀)
  let O_tube : Set ((Fin 4 → Fin 4 → ℂ) × ℂ) := {q | γ q.1 q.2 ∈ permutedExtendedTube 4}
  have hO_open : IsOpen O_tube :=
    (isOpen_permutedExtendedTube 4).preimage (p56_contDiff_hartogsγ r₀).continuous
  let K_prod : Set ((Fin 4 → Fin 4 → ℂ) × ℂ) := L_seg ×ˢ Metric.sphere (0 : ℂ) 1
  have hKO1 : K_prod ⊆ O_tube := by
    rintro ⟨_, u⟩ ⟨⟨⟨c, s⟩, ⟨hc, hs⟩, rfl⟩, hu⟩
    exact p56_hartogs_sphere_mem hu (fun φ hφ => hcyl_r0 c hc s hs φ hφ)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ :=
    p56_exists_uniform_ball_of_compact_subset_open (α := (Fin 4 → Fin 4 → ℂ) × ℂ)
      (hL_comp.prod (isCompact_sphere 0 1)) hO_open hKO1
  let W_cfg : Set (Fin 4 → Fin 4 → ℂ) := ⋃ z₀ ∈ L_seg, Metric.ball z₀ ρ₁
  have hW_open : IsOpen W_cfg := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hW_sphere : ∀ z ∈ W_cfg, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      γ z u ∈ permutedExtendedTube 4 := fun z hz u hu => by
    rcases Set.mem_iUnion₂.mp hz with ⟨z₀, hz₀_L, hz_ball⟩
    have hmem : (z, u) ∈ Metric.ball (z₀, u) ρ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hz_ball) (by rw [dist_self]; exact hρ₁_pos)
    have h_tube : (z, u) ∈ O_tube := hρ₁_sub (z₀, u) ⟨hz₀_L, hu⟩ hmem
    exact h_tube
  let p_top : Fin 4 → Fin 4 → ℂ := p_seg (39 / 10, 10)
  have hp_top_L : p_top ∈ L_seg :=
    ⟨(39 / 10, 10), ⟨⟨le_rfl, by linarith⟩, ⟨by norm_num, le_rfl⟩⟩, rfl⟩
  let K_top : Set ((Fin 4 → Fin 4 → ℂ) × ℂ) := ({p_top} : Set _) ×ˢ Metric.closedBall (0 : ℂ) 1
  have hKO2 : K_top ⊆ O_tube := by
    rintro ⟨z, u⟩ ⟨hz, hu⟩
    change z = p_top at hz
    subst hz
    exact p56_hartogs_topDisc_mem hr₀_pos hu
  obtain ⟨ρ₂₀, hρ₂₀_pos, hρ₂₀_sub⟩ :=
    p56_exists_uniform_ball_of_compact_subset_open (α := (Fin 4 → Fin 4 → ℂ) × ℂ)
      (isCompact_singleton.prod (isCompact_closedBall 0 1)) hO_open hKO2
  let ρ_top : ℝ := min ρ₁ ρ₂₀
  have hρtop_pos : 0 < ρ_top := lt_min hρ₁_pos hρ₂₀_pos
  let B_top : Set (Fin 4 → Fin 4 → ℂ) := Metric.ball p_top ρ_top
  have hBtop_sub_W : B_top ⊆ W_cfg := fun z hz =>
    Set.mem_iUnion₂.mpr ⟨p_top, hp_top_L, Metric.ball_subset_ball (min_le_left _ _) hz⟩
  have hBtop_closed : ∀ z ∈ B_top, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      γ z u ∈ permutedExtendedTube 4 := fun z hz u hu => by
    have hmem : (z, u) ∈ Metric.ball (p_top, u) ρ₂₀ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
        (by rw [dist_self]; exact hρ₂₀_pos)
    have h_tube : (z, u) ∈ O_tube := hρ₂₀_sub (p_top, u) ⟨rfl, hu⟩ hmem
    exact h_tube
  let p39 : Fin 4 → Fin 4 → ℂ := p_seg (39 / 10, 0)
  have hp39_L : p39 ∈ L_seg :=
    ⟨(39 / 10, 0), ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by norm_num⟩⟩, rfl⟩
  have hp39_eq : p39 = p55_coeRealCfg (p55_xSaddleR (39 / 10)) := by
    ext i μ; simp [p39, p_seg, p56_hartogsSeg]
  have hp39_pt : p39 ∈ permutedExtendedTube 4 := by
    rw [mem_permutedExtendedTube_four_iff_invariantMap4, hp39_eq,
      p55_invariantMap4_xSaddleR (by norm_num)]
    exact symOppNeg4_mem_invariantPermutedTube4_of_lt (by norm_num) (by norm_num)
  have hp39_W : p39 ∈ W_cfg := Set.mem_iUnion₂.mpr ⟨p39, hp39_L, Metric.mem_ball_self hρ₁_pos⟩
  have hO_cfg_open : IsOpen (W_cfg ∩ permutedExtendedTube 4) :=
    hW_open.inter (isOpen_permutedExtendedTube 4)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp hO_cfg_open p39 ⟨hp39_W, hp39_pt⟩
  refine ⟨ρ₀, hρ₀_pos, W_cfg, hW_open, fun c hc => ?_, ?_, fun f hf => ?_⟩
  · have hc_seg : p_seg (c, 0) ∈ L_seg := ⟨(c, 0), ⟨hc, ⟨le_rfl, by norm_num⟩⟩, rfl⟩
    have heq_c : p_seg (c, 0) = p55_coeRealCfg (p55_xSaddleR c) := by
      ext i μ; simp [p_seg, p56_hartogsSeg]
    rw [← heq_c]
    exact Set.mem_iUnion₂.mpr ⟨p_seg (c, 0), hc_seg, Metric.mem_ball_self hρ₁_pos⟩
  · rwa [← hp39_eq]
  · let f_cfg : (Fin 4 → Fin 4 → ℂ) → ℂ := f ∘ invariantMap4
    have hf_cfg : DifferentiableOn ℂ f_cfg (permutedExtendedTube 4) :=
      hf.comp differentiable_invariantMap4.differentiableOn fun z hz =>
        (mem_permutedExtendedTube_four_iff_invariantMap4 z).mp hz
    let G_cfg : (Fin 4 → Fin 4 → ℂ) → ℂ := hartogsDiscIntegral f_cfg γ
    have hG_diff : DifferentiableOn ℂ G_cfg W_cfg :=
      differentiableOn_hartogsDiscIntegral (isOpen_permutedExtendedTube 4) hW_open hf_cfg
        (p56_contDiff_hartogsγ r₀) hW_sphere
    have hG_Btop : Set.EqOn G_cfg f_cfg B_top := fun z hz => by
      have hγz_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1) :=
        (((p56_contDiff_hartogsγ r₀).differentiable one_ne_zero).comp
          ((differentiable_const z).prodMk differentiable_id)).differentiableOn
      have hγ0 : γ z 0 = z := by ext i μ; simp [γ, p56_hartogsγ]
      exact hartogsDiscIntegral_eq_self hf_cfg hγz_diff hγ0 (hBtop_closed z hz)
    let O_cfg := W_cfg ∩ permutedExtendedTube 4
    let K_cfg := connectedComponentIn O_cfg p_top
    have hK_open : IsOpen K_cfg := by
      rw [Metric.isOpen_iff]; intro z hz
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
        Metric.isOpen_iff.mp hO_cfg_open z (connectedComponentIn_subset O_cfg _ hz)
      refine ⟨ρ, hρ_pos, ?_⟩
      have hsub := (convex_ball z ρ).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hρ_pos) hρ_sub
      rwa [← connectedComponentIn_eq hz] at hsub
    have hBtop_sub_O : B_top ⊆ O_cfg := fun z hz =>
      ⟨hBtop_sub_W hz, by
        have hγ0 : γ z 0 = z := by ext i μ; simp [γ, p56_hartogsγ]
        rw [← hγ0]
        exact hBtop_closed z hz 0 (by simp)⟩
    have hBtop_sub_K : B_top ⊆ K_cfg :=
      (convex_ball p_top ρ_top).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hρtop_pos) hBtop_sub_O
    let seg39 : ℝ → (Fin 4 → Fin 4 → ℂ) := fun s => p_seg (39 / 10, s)
    have hseg_sub_O : seg39 '' Set.Icc (0 : ℝ) 10 ⊆ O_cfg := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨Set.mem_iUnion₂.mpr ⟨seg39 s, ⟨(39 / 10, s),
        ⟨⟨le_rfl, by linarith⟩, hs⟩, rfl⟩, Metric.mem_ball_self hρ₁_pos⟩, ?_⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · exact hp39_pt
      · exact p56_hartogs_seg39_mem hr₀_pos hs_pos
    have hseg_cont : Continuous seg39 := by
      simpa only [Function.comp_def, id_eq] using
        (p56_continuous_hartogsSeg r₀).comp (continuous_const.prodMk continuous_id)
    have hseg_sub_K : seg39 '' Set.Icc (0 : ℝ) 10 ⊆ K_cfg :=
      (isPreconnected_Icc.image seg39 hseg_cont.continuousOn).subset_connectedComponentIn
        ⟨10, ⟨by norm_num, le_rfl⟩, rfl⟩ hseg_sub_O
    have hp39_K : p39 ∈ K_cfg := hseg_sub_K ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    have hB39_sub_K : Metric.ball p39 ρ₀ ⊆ K_cfg := by
      have h1 := (convex_ball p39 ρ₀).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hρ₀_pos) hρ₀_sub
      rwa [← connectedComponentIn_eq hp39_K] at h1
    have hzero_K : Set.EqOn (fun z => G_cfg z - f_cfg z) 0 K_cfg :=
      differentiableOn_eqOn_zero_of_isPreconnected hK_open isPreconnected_connectedComponentIn
        ((hG_diff.mono (connectedComponentIn_subset O_cfg _ |>.trans Set.inter_subset_left)).sub
          (hf_cfg.mono (connectedComponentIn_subset O_cfg _ |>.trans Set.inter_subset_right)))
        Metric.isOpen_ball hBtop_sub_K (Metric.nonempty_ball.mpr hρtop_pos) fun z hz => by
          change G_cfg z - f_cfg z = 0
          rw [hG_Btop hz, sub_self]
    refine ⟨G_cfg, hG_diff, fun z hz => ?_⟩
    rw [← hp39_eq] at hz
    exact sub_eq_zero.mp (hzero_K (hB39_sub_K hz))

private def p56_Gss (W : Fin 6 → ℂ) : ℂ := (W 0 + W 1 + W 2 + W 5 - W 3 - W 4) / 16
private def p56_Gsu (W : Fin 6 → ℂ) : ℂ := (W 0 - W 1 - W 2 + W 5) / 16
private def p56_Gsv (W : Fin 6 → ℂ) : ℂ := (-W 0 - W 1 + W 2 + W 5) / 16
private def p56_Guu (W : Fin 6 → ℂ) : ℂ := W 3 / 4
private def p56_Guv (W : Fin 6 → ℂ) : ℂ := (-W 0 + W 1 - W 2 + W 5) / 8
private def p56_Gvv (W : Fin 6 → ℂ) : ℂ := W 4 / 4

private lemma p56_diff_coord (k : Fin 6) : Differentiable ℂ (fun W : Fin 6 → ℂ => W k) :=
  differentiable_apply k

private lemma p56_diff_div_const {f : (Fin 6 → ℂ) → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (fun W => f W / c) := by
  have h : (fun W => f W / c) = fun W => f W * c⁻¹ := by ext W; exact div_eq_mul_inv _ _
  rw [h]
  exact hf.mul (differentiable_const c⁻¹)

private lemma p56_diffAt_div {f g : (Fin 6 → ℂ) → ℂ} {W : Fin 6 → ℂ}
    (hf : DifferentiableAt ℂ f W) (hg : DifferentiableAt ℂ g W) (hg_ne : g W ≠ 0) :
    DifferentiableAt ℂ (fun V => f V / g V) W := by
  have h : (fun V => f V / g V) = fun V => f V * (g V)⁻¹ := by ext V; exact div_eq_mul_inv _ _
  rw [h]
  exact hf.mul (hg.inv hg_ne)

private lemma p56_differentiable_Gss : Differentiable ℂ p56_Gss :=
  p56_diff_div_const ((((((p56_diff_coord 0).add (p56_diff_coord 1)).add
    (p56_diff_coord 2)).add (p56_diff_coord 5)).sub (p56_diff_coord 3)).sub
    (p56_diff_coord 4)) 16

private lemma p56_differentiable_Gsu : Differentiable ℂ p56_Gsu :=
  p56_diff_div_const ((((p56_diff_coord 0).sub (p56_diff_coord 1)).sub
    (p56_diff_coord 2)).add (p56_diff_coord 5)) 16

private lemma p56_differentiable_Gsv : Differentiable ℂ p56_Gsv :=
  p56_diff_div_const ((((p56_diff_coord 0).neg.sub (p56_diff_coord 1)).add
    (p56_diff_coord 2)).add (p56_diff_coord 5)) 16

private lemma p56_differentiable_Guu : Differentiable ℂ p56_Guu :=
  p56_diff_div_const (p56_diff_coord 3) 4

private lemma p56_differentiable_Guv : Differentiable ℂ p56_Guv :=
  p56_diff_div_const ((((p56_diff_coord 0).neg.add (p56_diff_coord 1)).sub
    (p56_diff_coord 2)).add (p56_diff_coord 5)) 8

private lemma p56_differentiable_Gvv : Differentiable ℂ p56_Gvv :=
  p56_diff_div_const (p56_diff_coord 4) 4

private noncomputable def p56_s0 (W : Fin 6 → ℂ) : ℂ := p55_sqrt (p56_Gss W)
private noncomputable def p56_u0 (W : Fin 6 → ℂ) : ℂ := p56_Gsu W / p56_s0 W
private noncomputable def p56_D1 (W : Fin 6 → ℂ) : ℂ := p56_u0 W ^ 2 - p56_Guu W
private noncomputable def p56_u1 (W : Fin 6 → ℂ) : ℂ := p55_sqrt (p56_D1 W)
private noncomputable def p56_v0 (W : Fin 6 → ℂ) : ℂ := p56_Gsv W / p56_s0 W
private noncomputable def p56_v1 (W : Fin 6 → ℂ) : ℂ :=
  (p56_u0 W * p56_v0 W - p56_Guv W) / p56_u1 W
private noncomputable def p56_D2 (W : Fin 6 → ℂ) : ℂ :=
  p56_v0 W ^ 2 - p56_v1 W ^ 2 - p56_Gvv W
private noncomputable def p56_v2 (W : Fin 6 → ℂ) : ℂ := p55_sqrt (p56_D2 W)

private noncomputable def p56_sigmaSad (W : Fin 6 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![p56_s0 W + p56_u0 W, p56_u1 W, 0, 0],
    ![-p56_s0 W + p56_v0 W, p56_v1 W, p56_v2 W, 0],
    ![p56_s0 W - p56_u0 W, -p56_u1 W, 0, 0],
    ![-p56_s0 W - p56_v0 W, -p56_v1 W, -p56_v2 W, 0]]

private def p56_sigmaSadDom : Set (Fin 6 → ℂ) :=
  {W | 0 < (p56_Gss W).re ∧ 0 < (p56_D1 W).re ∧ 0 < (p56_D2 W).re}

private lemma p56_sigmaSad_scalars_reg {W : Fin 6 → ℂ} (hW : W ∈ p56_sigmaSadDom) :
    DifferentiableAt ℂ p56_s0 W ∧ DifferentiableAt ℂ p56_u0 W ∧
    DifferentiableAt ℂ p56_D1 W ∧ DifferentiableAt ℂ p56_u1 W ∧
    DifferentiableAt ℂ p56_v0 W ∧ DifferentiableAt ℂ p56_v1 W ∧
    DifferentiableAt ℂ p56_D2 W ∧ DifferentiableAt ℂ p56_v2 W := by
  have hs0_re : 0 < (p56_s0 W).re := p55_sqrt_re_pos hW.1
  have hs0_ne : p56_s0 W ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hs0_re; exact lt_irrefl _ hs0_re
  have hs0 : DifferentiableAt ℂ p56_s0 W :=
    (p55_differentiableAt_sqrt hW.1).comp W (p56_differentiable_Gss W)
  have hu0 : DifferentiableAt ℂ p56_u0 W :=
    p56_diffAt_div (p56_differentiable_Gsu W) hs0 hs0_ne
  have hD1 : DifferentiableAt ℂ p56_D1 W := (hu0.pow 2).sub (p56_differentiable_Guu W)
  have hu1_re : 0 < (p56_u1 W).re := p55_sqrt_re_pos hW.2.1
  have hu1_ne : p56_u1 W ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hu1_re; exact lt_irrefl _ hu1_re
  have hu1 : DifferentiableAt ℂ p56_u1 W := (p55_differentiableAt_sqrt hW.2.1).comp W hD1
  have hv0 : DifferentiableAt ℂ p56_v0 W :=
    p56_diffAt_div (p56_differentiable_Gsv W) hs0 hs0_ne
  have hv1 : DifferentiableAt ℂ p56_v1 W :=
    p56_diffAt_div ((hu0.mul hv0).sub (p56_differentiable_Guv W)) hu1 hu1_ne
  have hD2 : DifferentiableAt ℂ p56_D2 W :=
    ((hv0.pow 2).sub (hv1.pow 2)).sub (p56_differentiable_Gvv W)
  have hv2 : DifferentiableAt ℂ p56_v2 W := (p55_differentiableAt_sqrt hW.2.2).comp W hD2
  exact ⟨hs0, hu0, hD1, hu1, hv0, hv1, hD2, hv2⟩

private lemma p56_isOpen_sigmaSadDom : IsOpen p56_sigmaSadDom := by
  rw [isOpen_iff_mem_nhds]
  intro W hW
  obtain ⟨_, _, hD1, _, _, _, hD2, _⟩ := p56_sigmaSad_scalars_reg hW
  have hcG : ContinuousAt (fun V => (p56_Gss V).re) W :=
    Complex.continuous_re.continuousAt.comp p56_differentiable_Gss.continuous.continuousAt
  have hc1 : ContinuousAt (fun V => (p56_D1 V).re) W :=
    Complex.continuous_re.continuousAt.comp hD1.continuousAt
  have hc2 : ContinuousAt (fun V => (p56_D2 V).re) W :=
    Complex.continuous_re.continuousAt.comp hD2.continuousAt
  have h0 := hcG.preimage_mem_nhds ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hW.1)
  have h1 := hc1.preimage_mem_nhds ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hW.2.1)
  have h2 := hc2.preimage_mem_nhds ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hW.2.2)
  exact Filter.mem_of_superset (Filter.inter_mem h0 (Filter.inter_mem h1 h2)) fun V hV =>
    ⟨hV.1, hV.2.1, hV.2.2⟩

private lemma p56_differentiableAt_sigmaSad {W : Fin 6 → ℂ} (hW : W ∈ p56_sigmaSadDom) :
    DifferentiableAt ℂ p56_sigmaSad W := by
  obtain ⟨hs0, hu0, _, hu1, hv0, hv1, _, hv2⟩ := p56_sigmaSad_scalars_reg hW
  refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun μ => ?_
  rcases p55_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp only [p56_sigmaSad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact hs0.add hu0
  · exact hu1
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact hs0.neg.add hv0
  · exact hv1
  · exact hv2
  · exact differentiableAt_const 0
  · exact hs0.sub hu0
  · exact hu1.neg
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact hs0.neg.sub hv0
  · exact hv1.neg
  · exact hv2.neg
  · exact differentiableAt_const 0

private lemma p56_differentiableOn_sigmaSad :
    DifferentiableOn ℂ p56_sigmaSad p56_sigmaSadDom :=
  fun _ hW => (p56_differentiableAt_sigmaSad hW).differentiableWithinAt

private lemma p56_sigmaSad_scalars_at_symOppNeg4 {c : ℝ} (hc : 2 < c) :
    p56_Gss (symOppNeg4 c) = (((c - 2) / 8 : ℝ) : ℂ) ∧
    p56_s0 (symOppNeg4 c) = ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ∧
    p56_u0 (symOppNeg4 c) = 0 ∧ p56_v0 (symOppNeg4 c) = 0 ∧
    p56_D1 (symOppNeg4 c) = ((c / 4 : ℝ) : ℂ) ∧
    p56_u1 (symOppNeg4 c) = ((Real.sqrt c / 2 : ℝ) : ℂ) ∧
    p56_v1 (symOppNeg4 c) = 0 ∧
    p56_D2 (symOppNeg4 c) = ((c / 4 : ℝ) : ℂ) ∧
    p56_v2 (symOppNeg4 c) = ((Real.sqrt c / 2 : ℝ) : ℂ) := by
  have hGss : p56_Gss (symOppNeg4 c) = (((c - 2) / 8 : ℝ) : ℂ) := by
    dsimp [p56_Gss, symOppNeg4]; push_cast; ring
  have hGsu : p56_Gsu (symOppNeg4 c) = 0 := by
    dsimp [p56_Gsu, symOppNeg4]; ring
  have hGsv : p56_Gsv (symOppNeg4 c) = 0 := by
    dsimp [p56_Gsv, symOppNeg4]; ring
  have hGuu : p56_Guu (symOppNeg4 c) = -((c / 4 : ℝ) : ℂ) := by
    dsimp [p56_Guu, symOppNeg4]; push_cast; ring
  have hGuv : p56_Guv (symOppNeg4 c) = 0 := by
    dsimp [p56_Guv, symOppNeg4]; ring
  have hGvv : p56_Gvv (symOppNeg4 c) = -((c / 4 : ℝ) : ℂ) := by
    dsimp [p56_Gvv, symOppNeg4]; push_cast; ring
  have hs0 : p56_s0 (symOppNeg4 c) = ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) := by
    dsimp [p56_s0]; rw [hGss]; exact p55_sqrt_ofReal (by linarith)
  have hu0 : p56_u0 (symOppNeg4 c) = 0 := by dsimp [p56_u0]; rw [hGsu, zero_div]
  have hv0 : p56_v0 (symOppNeg4 c) = 0 := by dsimp [p56_v0]; rw [hGsv, zero_div]
  have hD1 : p56_D1 (symOppNeg4 c) = ((c / 4 : ℝ) : ℂ) := by
    dsimp [p56_D1]; rw [hu0, hGuu]; ring
  have h4 : Real.sqrt 4 = 2 := by norm_num
  have hu1 : p56_u1 (symOppNeg4 c) = ((Real.sqrt c / 2 : ℝ) : ℂ) := by
    dsimp [p56_u1]; rw [hD1, p55_sqrt_ofReal (by linarith), Real.sqrt_div (by linarith) 4, h4]
  have hv1 : p56_v1 (symOppNeg4 c) = 0 := by
    dsimp [p56_v1]; rw [hu0, hv0, hGuv]; simp
  have hD2 : p56_D2 (symOppNeg4 c) = ((c / 4 : ℝ) : ℂ) := by
    dsimp [p56_D2]; rw [hv0, hv1, hGvv]; ring
  have hv2 : p56_v2 (symOppNeg4 c) = ((Real.sqrt c / 2 : ℝ) : ℂ) := by
    dsimp [p56_v2]; rw [hD2, p55_sqrt_ofReal (by linarith), Real.sqrt_div (by linarith) 4, h4]
  exact ⟨hGss, hs0, hu0, hv0, hD1, hu1, hv1, hD2, hv2⟩

private lemma p56_symOppNeg4_mem_sigmaSadDom {c : ℝ} (hc : 2 < c) :
    symOppNeg4 c ∈ p56_sigmaSadDom := by
  obtain ⟨hGss, _, _, _, hD1, _, _, hD2, _⟩ := p56_sigmaSad_scalars_at_symOppNeg4 hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hGss, Complex.ofReal_re]; linarith
  · rw [hD1, Complex.ofReal_re]; linarith
  · rw [hD2, Complex.ofReal_re]; linarith

private lemma p56_sigmaSad_symOppNeg4 {c : ℝ} (hc : 2 < c) :
    p56_sigmaSad (symOppNeg4 c) = p55_coeRealCfg (p55_xSaddleR c) := by
  obtain ⟨_, hs0, hu0, hv0, _, hu1, hv1, _, hv2⟩ := p56_sigmaSad_scalars_at_symOppNeg4 hc
  ext i μ
  rcases p55_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [p56_sigmaSad, p55_coeRealCfg, p55_xSaddleR, hs0, hu0, hv0, hu1, hv1, hv2]

private lemma p56_invariantMap4_sigmaSad {W : Fin 6 → ℂ} (hW : W ∈ p56_sigmaSadDom) :
    invariantMap4 (p56_sigmaSad W) = W := by
  have hGss_ne : p56_Gss W ≠ 0 := fun h => by
    have h1 := hW.1; rw [h, Complex.zero_re] at h1; exact lt_irrefl _ h1
  have hD1_ne : p56_D1 W ≠ 0 := fun h => by
    have h1 := hW.2.1; rw [h, Complex.zero_re] at h1; exact lt_irrefl _ h1
  have hD2_ne : p56_D2 W ≠ 0 := fun h => by
    have h1 := hW.2.2; rw [h, Complex.zero_re] at h1; exact lt_irrefl _ h1
  have hs0_re : 0 < (p56_s0 W).re := p55_sqrt_re_pos hW.1
  have hs0_ne : p56_s0 W ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hs0_re; exact lt_irrefl _ hs0_re
  have hu1_re : 0 < (p56_u1 W).re := p55_sqrt_re_pos hW.2.1
  have hu1_ne : p56_u1 W ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hu1_re; exact lt_irrefl _ hu1_re
  have hss : p56_s0 W ^ 2 = p56_Gss W := p55_sqrt_sq hGss_ne
  have hsu : p56_s0 W * p56_u0 W = p56_Gsu W := mul_div_cancel₀ _ hs0_ne
  have hsv : p56_s0 W * p56_v0 W = p56_Gsv W := mul_div_cancel₀ _ hs0_ne
  have huu : p56_u1 W ^ 2 = p56_u0 W ^ 2 - p56_Guu W := p55_sqrt_sq hD1_ne
  have huv : p56_u1 W * p56_v1 W = p56_u0 W * p56_v0 W - p56_Guv W := mul_div_cancel₀ _ hu1_ne
  have hvv : p56_v2 W ^ 2 = p56_v0 W ^ 2 - p56_v1 W ^ 2 - p56_Gvv W := p55_sqrt_sq hD2_ne
  dsimp [p56_Gss, p56_Gsu, p56_Gsv, p56_Guu, p56_Guv, p56_Gvv] at hss hsu hsv huu huv hvv
  ext k
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [invariantMap4_apply_zero, complexMinkowskiSq_explicit]
    simp only [p56_sigmaSad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.sub_apply]
    linear_combination 4 * hss + 4 * hsu - 4 * hsv - huu + 2 * huv - hvv
  · rw [invariantMap4_apply_one, complexMinkowskiSq_explicit]
    simp only [p56_sigmaSad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.sub_apply]
    linear_combination 4 * hss - 4 * hsu - 4 * hsv - huu - 2 * huv - hvv
  · rw [invariantMap4_apply_two, complexMinkowskiSq_explicit]
    simp only [p56_sigmaSad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.sub_apply]
    linear_combination 4 * hss - 4 * hsu + 4 * hsv - huu + 2 * huv - hvv
  · rw [invariantMap4_apply_three, complexMinkowskiSq_explicit]
    simp only [p56_sigmaSad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.sub_apply]
    linear_combination -4 * huu
  · rw [invariantMap4_apply_four, complexMinkowskiSq_explicit]
    simp only [p56_sigmaSad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.sub_apply]
    linear_combination -4 * hvv
  · rw [invariantMap4_apply_five, complexMinkowskiSq_explicit]
    simp only [p56_sigmaSad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.sub_apply]
    linear_combination 4 * hss + 4 * hsu + 4 * hsv - huu - 2 * huv - hvv

lemma p56_continuous_symOppNeg4 : Continuous symOppNeg4 := by
  refine continuous_pi fun k => ?_
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [symOppNeg4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_ofReal.neg
  · exact Complex.continuous_ofReal.neg
  · exact continuous_const

lemma p56_exists_sectionVW_package {c₀ : ℝ} (hc₀ : 4 ≤ c₀) :
    ∃ R_seg R_int : ℝ, 0 < R_seg ∧ 0 < R_int ∧ R_int ≤ R_seg ∧
      Metric.ball (symOppNeg4 (39 / 10)) R_int ⊆
        (⋃ c ∈ Set.Icc (39 / 10 : ℝ) c₀, Metric.ball (symOppNeg4 c) R_seg) ∩
          invariantPermutedTube4 ∧
      ∀ f : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ f invariantPermutedTube4 →
        ∃ G_loc : (Fin 6 → ℂ) → ℂ,
          DifferentiableOn ℂ G_loc
            (⋃ c ∈ Set.Icc (39 / 10 : ℝ) c₀, Metric.ball (symOppNeg4 c) R_seg) ∧
          Set.EqOn G_loc f (Metric.ball (symOppNeg4 (39 / 10)) R_int) := by
  obtain ⟨ρ₀, hρ₀_pos, W_cfg, hW_open, hW_sad, _, hExt_cfg⟩ :=
    p56_exists_hartogs_cfg_extension hc₀
  let U_inv : Set (Fin 6 → ℂ) := p56_sigmaSadDom ∩ p56_sigmaSad ⁻¹' W_cfg
  have hU_open : IsOpen U_inv := by
    rw [isOpen_iff_mem_nhds]
    intro W ⟨hWd, hWw⟩
    exact Filter.inter_mem (p56_isOpen_sigmaSadDom.mem_nhds hWd)
      ((p56_differentiableAt_sigmaSad hWd).continuousAt.preimage_mem_nhds
        (hW_open.mem_nhds hWw))
  let K_ray : Set (Fin 6 → ℂ) := symOppNeg4 '' Set.Icc (39 / 10 : ℝ) c₀
  have hK_comp : IsCompact K_ray := isCompact_Icc.image p56_continuous_symOppNeg4
  have hKU : K_ray ⊆ U_inv := by
    rintro _ ⟨c, hc, rfl⟩
    have hc2 : 2 < c := by linarith [hc.1]
    refine ⟨p56_symOppNeg4_mem_sigmaSadDom hc2, ?_⟩
    change p56_sigmaSad (symOppNeg4 c) ∈ W_cfg
    rw [p56_sigmaSad_symOppNeg4 hc2]
    exact hW_sad c hc
  obtain ⟨R_seg, hRseg_pos, hRseg_sub⟩ :=
    p56_exists_uniform_ball_of_compact_subset_open hK_comp hU_open hKU
  have h39_dom : symOppNeg4 (39 / 10) ∈ p56_sigmaSadDom :=
    p56_symOppNeg4_mem_sigmaSadDom (by norm_num)
  have hball39 :
      p56_sigmaSad ⁻¹' Metric.ball (p55_coeRealCfg (p55_xSaddleR (39 / 10))) ρ₀ ∈
        𝓝 (symOppNeg4 (39 / 10)) := by
    refine (p56_differentiableAt_sigmaSad h39_dom).continuousAt.preimage_mem_nhds ?_
    rw [← p56_sigmaSad_symOppNeg4 (by norm_num : (2 : ℝ) < 39 / 10)]
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₀_pos)
  obtain ⟨R₁, hR1_pos, hR1_sub⟩ := Metric.mem_nhds_iff.mp hball39
  have h39_pet : symOppNeg4 (39 / 10) ∈ invariantPermutedTube4 :=
    symOppNeg4_mem_invariantPermutedTube4_of_lt (by norm_num) (by norm_num)
  obtain ⟨R₂, hR2_pos, hR2_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_invariantPermutedTube4 (symOppNeg4 (39 / 10)) h39_pet
  let R_int : ℝ := min R_seg (min R₁ R₂)
  have hRint_pos : 0 < R_int := lt_min hRseg_pos (lt_min hR1_pos hR2_pos)
  refine ⟨R_seg, R_int, hRseg_pos, hRint_pos, min_le_left _ _, fun W hW => ?_, fun f hf => ?_⟩
  · refine ⟨Set.mem_iUnion₂.mpr ⟨39 / 10, ⟨le_rfl, by linarith⟩,
      Metric.ball_subset_ball (min_le_left _ _) hW⟩, ?_⟩
    exact hR2_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hW)
  · obtain ⟨G_cfg, hG_diff, hG_eq⟩ := hExt_cfg f hf
    have hUseg_sub : (⋃ c ∈ Set.Icc (39 / 10 : ℝ) c₀, Metric.ball (symOppNeg4 c) R_seg) ⊆
        U_inv := by
      intro W hW
      rcases Set.mem_iUnion₂.mp hW with ⟨c, hc, hWc⟩
      exact hRseg_sub (symOppNeg4 c) ⟨c, hc, rfl⟩ hWc
    refine ⟨G_cfg ∘ p56_sigmaSad, ?_, fun W hW => ?_⟩
    · exact hG_diff.comp
        (p56_differentiableOn_sigmaSad.mono (hUseg_sub.trans Set.inter_subset_left))
        fun W hW => (hUseg_sub hW).2
    · have hW_U : W ∈ U_inv := hRseg_sub (symOppNeg4 (39 / 10))
        ⟨39 / 10, ⟨le_rfl, by linarith⟩, rfl⟩ (Metric.ball_subset_ball (min_le_left _ _) hW)
      have hW_R1 : p56_sigmaSad W ∈ Metric.ball (p55_coeRealCfg (p55_xSaddleR (39 / 10))) ρ₀ :=
        hR1_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hW)
      change G_cfg (p56_sigmaSad W) = f W
      rw [hG_eq hW_R1]
      dsimp
      rw [p56_invariantMap4_sigmaSad hW_U.1]

lemma p56_dist_symOppNeg4 (c₁ c₂ : ℝ) :
    dist (symOppNeg4 c₁) (symOppNeg4 c₂) = |c₁ - c₂| := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff (abs_nonneg _)]
    intro k
    rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [symOppNeg4]
    · simp [symOppNeg4]
    · simp [symOppNeg4]
    · simp [symOppNeg4, Complex.dist_eq, ← Complex.ofReal_sub]
    · simp [symOppNeg4, Complex.dist_eq, ← Complex.ofReal_sub]
    · simp [symOppNeg4]
  · have h3 := dist_le_pi_dist (symOppNeg4 c₁) (symOppNeg4 c₂) 3
    simpa [symOppNeg4, Complex.dist_eq, ← Complex.ofReal_sub, abs_sub_comm] using h3

lemma p56_minkowskiInner_xSaddleR_perm {c : ℝ} (hc : 2 ≤ c) (π : Equiv.Perm (Fin 4))
    (j k : Fin 3) :
    ((minkowskiInner (p55_realDiffs (p55_xSaddleR c ∘ π) j)
      (p55_realDiffs (p55_xSaddleR c ∘ π) k) : ℝ) : ℂ) =
      gramMatrixOfInv4 (permInv4 π (symOppNeg4 c)) j k := by
  have h1 : p55_coeRealCfg (p55_xSaddleR c ∘ π) = p55_coeRealCfg (p55_xSaddleR c) ∘ π := rfl
  have hd : ∀ a : Fin 3, diffTuple4 (p55_coeRealCfg (p55_xSaddleR c ∘ π)) a =
      p55_coeRealVec (p55_realDiffs (p55_xSaddleR c ∘ π) a) := fun a => by
    ext μ; rcases p55_fin3_cases a with rfl | rfl | rfl <;>
    · simp [diffTuple4, p55_coeRealCfg, p55_coeRealVec, p55_realDiffs]
  have hbil : ((minkowskiInner (p55_realDiffs (p55_xSaddleR c ∘ π) j)
      (p55_realDiffs (p55_xSaddleR c ∘ π) k) : ℝ) : ℂ) =
      complexMinkowskiBilin (diffTuple4 (p55_coeRealCfg (p55_xSaddleR c ∘ π)) j)
        (diffTuple4 (p55_coeRealCfg (p55_xSaddleR c ∘ π)) k) := by
    rw [hd j, hd k]
    exact p55_complexMinkowskiBilin_coeRealVec _ _
  rw [hbil]
  change gramMatrix4 (p55_coeRealCfg (p55_xSaddleR c ∘ π)) j k = _
  rw [← gramMatrixOfInv4_invariantMap4_eq_gramMatrix4, h1, invariantMap4_perm,
    p55_invariantMap4_xSaddleR hc]

private def p56_tau (c₀ s : ℝ) : ℝ :=
  39 / 10 + (s - 39 / 10) * (c₀ - 39 / 10) / (5 - 39 / 10)

private def p56_tauInv (c₀ c : ℝ) : ℝ :=
  39 / 10 + (c - 39 / 10) * (5 - 39 / 10) / (c₀ - 39 / 10)

private lemma p56_continuous_tau (c₀ : ℝ) : Continuous (p56_tau c₀) :=
  continuous_const.add
    (((continuous_id.sub continuous_const).mul continuous_const).div_const _)

private lemma p56_continuous_tauInv (c₀ : ℝ) : Continuous (p56_tauInv c₀) :=
  continuous_const.add
    (((continuous_id.sub continuous_const).mul continuous_const).div_const _)

private lemma p56_tau_five (c₀ : ℝ) : p56_tau c₀ 5 = c₀ := by
  dsimp [p56_tau]; ring

private lemma p56_tauInv_top {c₀ : ℝ} (hc₀ : 4 ≤ c₀) : p56_tauInv c₀ c₀ = 5 := by
  have hne : c₀ - 39 / 10 ≠ 0 := by linarith
  dsimp [p56_tauInv]; rw [mul_comm (c₀ - 39 / 10), mul_div_cancel_right₀ _ hne]; ring

private lemma p56_tau_tauInv {c₀ : ℝ} (hc₀ : 4 ≤ c₀) (c : ℝ) :
    p56_tau c₀ (p56_tauInv c₀ c) = c := by
  have hne : c₀ - 39 / 10 ≠ 0 := by linarith
  have h5 : (5 - 39 / 10 : ℝ) ≠ 0 := by norm_num
  dsimp [p56_tau, p56_tauInv]
  rw [add_sub_cancel_left, div_mul_cancel₀ _ hne, mul_div_cancel_right₀ _ h5]
  ring

private lemma p56_tau_mem_Icc {c₀ s : ℝ} (hc₀ : 4 ≤ c₀) (hs : s ∈ Set.Icc (39 / 10 : ℝ) 5) :
    p56_tau c₀ s ∈ Set.Icc (39 / 10 : ℝ) c₀ := by
  dsimp [p56_tau]
  constructor
  · have hnn : 0 ≤ (s - 39 / 10) * (c₀ - 39 / 10) / (5 - 39 / 10) :=
      div_nonneg (mul_nonneg (by linarith [hs.1]) (by linarith)) (by norm_num)
    linarith
  · have h1 : (s - 39 / 10) * (c₀ - 39 / 10) ≤ (5 - 39 / 10) * (c₀ - 39 / 10) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hs.2 _) (by linarith)
    have h2 : (s - 39 / 10) * (c₀ - 39 / 10) / (5 - 39 / 10) ≤ c₀ - 39 / 10 := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5 - 39 / 10)]
      linarith [h1]
    linarith [h2]

private lemma p56_tauInv_mem_Icc {c₀ c : ℝ} (hc₀ : 4 ≤ c₀) (hc : c ∈ Set.Icc (39 / 10 : ℝ) c₀) :
    p56_tauInv c₀ c ∈ Set.Icc (39 / 10 : ℝ) 5 := by
  dsimp [p56_tauInv]
  have hd : 0 < c₀ - 39 / 10 := by linarith
  constructor
  · have hnn : 0 ≤ (c - 39 / 10) * (5 - 39 / 10) / (c₀ - 39 / 10) :=
      div_nonneg (mul_nonneg (by linarith [hc.1]) (by norm_num)) hd.le
    linarith
  · have h1 : (c - 39 / 10) * (5 - 39 / 10) ≤ (c₀ - 39 / 10) * (5 - 39 / 10) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right hc.2 _) (by norm_num)
    have h2 : (c - 39 / 10) * (5 - 39 / 10) / (c₀ - 39 / 10) ≤ 5 - 39 / 10 := by
      rw [div_le_iff₀ hd]
      linarith [h1]
    linarith [h2]

lemma p56_exists_aligned_slide_of_perm_ge_four
    {c₀ : ℝ} (hc₀ : 4 ≤ c₀) (π : Equiv.Perm (Fin 4))
    (w : Fin 3 → ℝ) (hw_pos : ∀ j, 0 < w j) (σ : Equiv.Perm (Fin 3))
    (G : Fin 3 → Fin 3 → ℝ)
    (hG_eq : ∀ j k : Fin 3, (gramMatrixOfInv4 (permInv4 π (symOppNeg4 c₀)) j k).re = G j k)
    {uSq hA : ℝ}
    (huSq_eq : (∑ j : Fin 3, ∑ k : Fin 3, w j * w k * G j k) = uSq)
    (hA_eq : (∑ k : Fin 3, w k * G (σ 0) k) = hA)
    (h_u_pos : 0 < uSq)
    (h_a_pos : 0 < hA ^ 2 - G (σ 0) (σ 0) * uSq) :
    ∀ R_target : ℝ, 0 < R_target → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ forward_tube_n 4,
        dist (invariantMap4 z) (permInv4 π (symOppNeg4 c₀)) < δ →
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) c₀) ∧
          γ c₀ = invariantMap4 z ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀,
            γ c ∈ invariantExtendedTube4 ∧
            dist (γ c) (permInv4 π (symOppNeg4 c)) < R_target := by
  let xRef : ℝ → Fin 4 → Fin 4 → ℝ := fun s => p55_xSaddleR (p56_tau c₀ s) ∘ π
  have hxCont : ContinuousOn xRef (Set.Icc (39 / 10 : ℝ) 5) :=
    (continuous_pi fun i =>
      (continuous_apply (π i)).comp
        (p55_continuous_xSaddleR.comp (p56_continuous_tau c₀))).continuousOn
  have hx5 : xRef 5 = p55_xSaddleR c₀ ∘ π := by dsimp [xRef]; rw [p56_tau_five]
  have hinv_perm : ∀ s : ℝ, s ∈ Set.Icc (39 / 10 : ℝ) 5 →
      invariantMap4 (p55_coeRealCfg (xRef s)) = permInv4 π (symOppNeg4 (p56_tau c₀ s)) := by
    intro s hs
    have hc2 : 2 ≤ p56_tau c₀ s := by linarith [(p56_tau_mem_Icc hc₀ hs).1]
    have h1 : p55_coeRealCfg (xRef s) = p55_coeRealCfg (p55_xSaddleR (p56_tau c₀ s)) ∘ π := rfl
    rw [h1, invariantMap4_perm, p55_invariantMap4_xSaddleR hc2]
  have hgram_eq : ∀ j k : Fin 3,
      minkowskiInner (p55_realDiffs (xRef 5) j) (p55_realDiffs (xRef 5) k) = G j k := fun j k => by
    rw [hx5]
    have h := congrArg Complex.re (p56_minkowskiInner_xSaddleR_perm (by linarith : 2 ≤ c₀) π j k)
    simpa [hG_eq j k] using h
  let d5 := p55_realDiffs (xRef 5)
  let U5v := ∑ j : Fin 3, w j • d5 j
  have hU_sum : minkowskiInner U5v U5v = uSq := by
    rw [← huSq_eq]
    dsimp [U5v]
    rw [p55_minkowskiInner_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [p55_minkowskiInner_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hgram_eq j k]; ring
  have hdA_sum : minkowskiInner (d5 (σ 0)) U5v = hA := by
    rw [← hA_eq]
    dsimp [U5v]
    rw [p55_minkowskiInner_sum_right]
    refine Finset.sum_congr rfl fun k _ => by rw [hgram_eq (σ 0) k]
  have hU5_pos' : 0 < minkowskiInner U5v U5v := by rw [hU_sum]; exact h_u_pos
  have hA5_pos' : 0 < (minkowskiInner (d5 (σ 0)) U5v) ^ 2 -
      minkowskiInner (d5 (σ 0)) (d5 (σ 0)) * minkowskiInner U5v U5v := by
    rw [hdA_sum, hgram_eq, hU_sum]; exact h_a_pos
  intro R_target hRt
  obtain ⟨δ, hδ_pos, hslide⟩ :=
    p55_exists_aligned_slide xRef hxCont w hw_pos σ hU5_pos' hA5_pos' R_target hRt
  refine ⟨δ, hδ_pos, fun z hz hdist => ?_⟩
  have h5mem : (5 : ℝ) ∈ Set.Icc (39 / 10 : ℝ) 5 := ⟨by norm_num, le_rfl⟩
  rw [← p56_tau_five c₀, ← hinv_perm 5 h5mem] at hdist
  obtain ⟨γ₀, hγ₀_cont, hγ₀_5, hγ₀_s⟩ := hslide z hz hdist
  let γ : ℝ → Fin 6 → ℂ := fun c => γ₀ (p56_tauInv c₀ c)
  refine ⟨γ, hγ₀_cont.comp (p56_continuous_tauInv c₀).continuousOn
    (fun c hc => p56_tauInv_mem_Icc hc₀ hc), ?_, fun c hc => ?_⟩
  · dsimp [γ]; rw [p56_tauInv_top hc₀, hγ₀_5]
  · have hmem := hγ₀_s (p56_tauInv c₀ c) (p56_tauInv_mem_Icc hc₀ hc)
    rw [hinv_perm _ (p56_tauInv_mem_Icc hc₀ hc), p56_tau_tauInv hc₀ c] at hmem
    exact hmem

lemma p56_exists_branchAB_slide_ge_four
    {c₀ : ℝ} (hc₀ : 4 ≤ c₀) (R_target : ℝ) (hRt : 0 < R_target) :
    ∃ δA δB : ℝ, 0 < δA ∧ 0 < δB ∧
      (∀ z ∈ forward_tube_n 4,
        dist (invariantMap4 z) (permInv4 (1 : Equiv.Perm (Fin 4)) (symOppNeg4 c₀)) < δA →
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) c₀) ∧
          γ c₀ = invariantMap4 z ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀,
            γ c ∈ invariantExtendedTube4 ∧
            dist (γ c) (permInv4 (1 : Equiv.Perm (Fin 4)) (symOppNeg4 c)) < R_target) ∧
      (∀ z ∈ forward_tube_n 4,
        dist (invariantMap4 z) (permInv4 (Equiv.swap 1 2 : Equiv.Perm (Fin 4))
          (symOppNeg4 c₀)) < δB →
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) c₀) ∧
          γ c₀ = invariantMap4 z ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀,
            γ c ∈ invariantExtendedTube4 ∧
            dist (γ c) (permInv4 (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (symOppNeg4 c)) <
              R_target) := by
  let UA : Fin 6 → ℂ := ![-1, -1, -1, -(c₀ : ℂ), -(c₀ : ℂ), -1]
  let GA : Fin 3 → Fin 3 → ℝ :=
    ![![-1, (2 - c₀) / 2, c₀ - 1], ![(2 - c₀) / 2, -1, (2 - c₀) / 2],
      ![c₀ - 1, (2 - c₀) / 2, -1]]
  have hσAB0 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 := by decide
  have hUA : permInv4 (1 : Equiv.Perm (Fin 4)) (symOppNeg4 c₀) = UA := by
    ext j; fin_cases j <;> rfl
  have hGA : ∀ j k : Fin 3,
      (gramMatrixOfInv4 (permInv4 (1 : Equiv.Perm (Fin 4)) (symOppNeg4 c₀)) j k).re =
        GA j k := fun j k => by
    rw [hUA]
    rcases p55_fin3_cases j with rfl | rfl | rfl <;>
      rcases p55_fin3_cases k with rfl | rfl | rfl <;>
      simp [gramMatrixOfInv4, GA, UA]
    all_goals ring
  have haA : 0 < ((3 * c₀ - 6) / 2) ^ 2 - GA (Equiv.swap 1 2 0) (Equiv.swap 1 2 0) *
      (4 * c₀ - 9) := by
    rw [hσAB0]; dsimp [GA]; nlinarith [hc₀]
  obtain ⟨δA, hδA_pos, hfnA⟩ := p56_exists_aligned_slide_of_perm_ge_four hc₀
    (1 : Equiv.Perm (Fin 4)) ![2, 1, 2] (fun j => by fin_cases j <;> norm_num)
    (Equiv.swap 1 2) GA hGA (uSq := 4 * c₀ - 9) (hA := (3 * c₀ - 6) / 2)
    (by simp [Fin.sum_univ_three, GA]; ring)
    (by rw [hσAB0]; simp [Fin.sum_univ_three, GA]; ring)
    (by linarith) haA R_target hRt
  let UB : Fin 6 → ℂ := ![-(c₀ : ℂ), -1, -(c₀ : ℂ), -1, -1, -1]
  let GB : Fin 3 → Fin 3 → ℝ :=
    ![![-c₀, c₀ / 2, 0], ![c₀ / 2, -1, c₀ / 2], ![0, c₀ / 2, -c₀]]
  have hUB : permInv4 (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (symOppNeg4 c₀) = UB := by
    ext j; fin_cases j <;> rfl
  have hGB : ∀ j k : Fin 3,
      (gramMatrixOfInv4 (permInv4 (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (symOppNeg4 c₀)) j k).re =
        GB j k := fun j k => by
    rw [hUB]
    rcases p55_fin3_cases j with rfl | rfl | rfl <;>
      rcases p55_fin3_cases k with rfl | rfl | rfl <;>
      · simp [gramMatrixOfInv4, GB, UB]
  have haB : 0 < (0 : ℝ) ^ 2 - GB (Equiv.swap 1 2 0) (Equiv.swap 1 2 0) * (2 * c₀ - 4) := by
    rw [hσAB0]; dsimp [GB]; nlinarith [hc₀]
  obtain ⟨δB, hδB_pos, hfnB⟩ := p56_exists_aligned_slide_of_perm_ge_four hc₀
    (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) ![1, 2, 1] (fun j => by fin_cases j <;> norm_num)
    (Equiv.swap 1 2) GB hGB (uSq := 2 * c₀ - 4) (hA := 0)
    (by simp [Fin.sum_univ_three, GB]; ring)
    (by rw [hσAB0]; simp [Fin.sum_univ_three, GB]; ring)
    (by linarith) haB R_target hRt
  exact ⟨δA, δB, hδA_pos, hδB_pos, hfnA, hfnB⟩


end

end QFT
