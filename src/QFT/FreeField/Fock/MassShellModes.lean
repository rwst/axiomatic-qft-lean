import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import QFT.FreeField.WickConstruction
import QFT.OS.Bridge

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix

namespace QFT

noncomputable section

structure MassShellModeData {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (S : StarStructure R)
    (m : ℝ) (η : ℂ) (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ) where
  ν : ℕ
  hη : η = 1 ∨ η = -1
  w : Fin ν → (Fin 3 → ℝ) → ι → ℂ
  measurable_w : ∀ (s : Fin ν) (α : ι), Measurable (fun p : Fin 3 → ℝ => w s p α)
  M : ℝ
  hM : 0 ≤ M
  norm_w_le : ∀ (s : Fin ν) (p : Fin 3 → ℝ) (α : ι), ‖w s p α‖ ≤ M
  factor_weight : ∀ (p : Fin 3 → ℝ) (α β : ι),
    ∑ γ : ι, S.C α γ * massShellWeight m C ![γ, β] p =
      ∑ s : Fin ν, star (w s p α) * w s p β

noncomputable def kgModeData {m : ℝ} (hm : 0 < m) :
    MassShellModeData trivialRep trivialStarStructure m 1 massiveKGCoeff where
  ν := 1
  hη := Or.inl rfl
  w _ p _ := (((Real.sqrt (2 * massShellEnergy m p))⁻¹ : ℝ) : ℂ)
  measurable_w _ _ :=
    Complex.continuous_ofReal.measurable.comp
      (((continuous_const.mul (continuous_massShellEnergy m)).sqrt).inv₀
        (fun p => by
          change Real.sqrt (2 * massShellEnergy m p) ≠ 0
          exact Real.sqrt_ne_zero'.mpr (by linarith [massShellEnergy_pos hm p]))).measurable
  M := (Real.sqrt (2 * m))⁻¹
  hM := inv_nonneg.mpr (Real.sqrt_nonneg _)
  norm_w_le _ p _ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_sqrt (by linarith [massShellEnergy_ge_mass hm p]))
  factor_weight p α β := by
    cases α
    cases β
    simp only [Fin.sum_univ_one, Fintype.univ_punit, Finset.sum_singleton,
      trivialStarStructure, Matrix.one_apply_eq, one_mul,
      massShellWeight, massiveKGCoeff, mul_one]
    have hpos : 0 ≤ 2 * massShellEnergy m p := by linarith [massShellEnergy_pos hm p]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← mul_inv, Real.mul_self_sqrt hpos]
    push_cast
    rfl

def diracModeRaw (m : ℝ) : Fin 2 → (Fin 3 → ℝ) → (Fin 2 ⊕ Fin 2) → ℂ
  | 0, _, Sum.inl 0 => 0
  | 0, _, Sum.inl 1 => (m : ℂ) * Complex.I
  | 0, p, Sum.inr 0 => ((massShellEnergy m p : ℂ) + (p 2 : ℂ))
  | 0, p, Sum.inr 1 => ((p 0 : ℂ) - (p 1 : ℂ) * Complex.I)
  | 1, p, Sum.inl 0 => -Complex.I * ((massShellEnergy m p : ℂ) + (p 2 : ℂ))
  | 1, p, Sum.inl 1 => -Complex.I * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)
  | 1, _, Sum.inr 0 => 0
  | 1, _, Sum.inr 1 => (m : ℂ)

lemma continuous_diracModeRaw (m : ℝ) (s : Fin 2) (α : Fin 2 ⊕ Fin 2) :
    Continuous (fun p : Fin 3 → ℝ => diracModeRaw m s p α) := by
  fin_cases s <;>
    rcases α with i | i <;>
    fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact (Complex.continuous_ofReal.comp (continuous_massShellEnergy m)).add
      (Complex.continuous_ofReal.comp (continuous_apply 2))
  · exact (Complex.continuous_ofReal.comp (continuous_apply 0)).sub
      ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const)
  · exact continuous_const.mul
      ((Complex.continuous_ofReal.comp (continuous_massShellEnergy m)).add
        (Complex.continuous_ofReal.comp (continuous_apply 2)))
  · exact continuous_const.mul
      ((Complex.continuous_ofReal.comp (continuous_apply 0)).add
        ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const))
  · exact continuous_const
  · exact continuous_const

noncomputable def diracModeScale (m : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  (Real.sqrt (2 * massShellEnergy m p * (massShellEnergy m p + p 2)))⁻¹

lemma diracModeDenom_pos {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    0 < 2 * massShellEnergy m p * (massShellEnergy m p + p 2) :=
  mul_pos (mul_pos zero_lt_two (massShellEnergy_pos hm p))
    (massShellEnergy_add_third_pos hm p)

lemma continuous_diracModeScale {m : ℝ} (hm : 0 < m) :
    Continuous (diracModeScale m) := by
  unfold diracModeScale
  refine Continuous.inv₀ ?_ (fun p => Real.sqrt_ne_zero'.mpr (diracModeDenom_pos hm p))
  exact ((continuous_const.mul (continuous_massShellEnergy m)).mul
    ((continuous_massShellEnergy m).add (continuous_apply 2))).sqrt

lemma normSq_diracModeRaw_le {m : ℝ} (hm : 0 < m) (s : Fin 2)
    (p : Fin 3 → ℝ) (α : Fin 2 ⊕ Fin 2) :
    Complex.normSq (diracModeRaw m s p α) ≤
      2 * massShellEnergy m p * (massShellEnergy m p + p 2) := by
  have he_pos : 0 < massShellEnergy m p := massShellEnergy_pos hm p
  have hp_add_pos : 0 < massShellEnergy m p + p 2 := massShellEnergy_add_third_pos hm p
  have h_msq : m ^ 2 + (p 0) ^ 2 + (p 1) ^ 2 =
      (massShellEnergy m p - p 2) * (massShellEnergy m p + p 2) := by
    have hsq := massShellEnergy_sq m p
    unfold massShellSpatialSq at hsq
    linarith
  have hp2_bounds : -massShellEnergy m p ≤ p 2 ∧ p 2 ≤ massShellEnergy m p := by
    have hsq : (p 2) ^ 2 ≤ (massShellEnergy m p) ^ 2 := by
      have h1 := massShellEnergy_sq m p
      unfold massShellSpatialSq at h1
      nlinarith [sq_nonneg m, sq_nonneg (p 0), sq_nonneg (p 1)]
    exact abs_le_of_sq_le_sq' hsq he_pos.le
  have h_sub_le : massShellEnergy m p - p 2 ≤ 2 * massShellEnergy m p := by
    linarith [hp2_bounds.1]
  have h_add_le : massShellEnergy m p + p 2 ≤ 2 * massShellEnergy m p := by
    linarith [hp2_bounds.2]
  have h_prod1 : (massShellEnergy m p - p 2) * (massShellEnergy m p + p 2) ≤
      2 * massShellEnergy m p * (massShellEnergy m p + p 2) :=
    mul_le_mul_of_nonneg_right h_sub_le hp_add_pos.le
  have h_prod2 : (massShellEnergy m p + p 2) ^ 2 ≤
      2 * massShellEnergy m p * (massShellEnergy m p + p 2) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h_add_le hp_add_pos.le
  fin_cases s <;>
    rcases α with i | i <;>
    fin_cases i
  · simp only [diracModeRaw, map_zero, ge_iff_le]
    exact (diracModeDenom_pos hm p).le
  · simp only [diracModeRaw, map_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), h_msq, h_prod1]
  · have h_eq : ((massShellEnergy m p : ℂ) + (p 2 : ℂ)) =
        ((massShellEnergy m p + p 2 : ℝ) : ℂ) := by push_cast; rfl
    change Complex.normSq ((massShellEnergy m p : ℂ) + (p 2 : ℂ)) ≤ _
    rw [h_eq, Complex.normSq_ofReal]
    nlinarith [h_prod2]
  · have h_re_im : Complex.normSq ((p 0 : ℂ) - (p 1 : ℂ) * Complex.I) =
        (p 0) ^ 2 + (p 1) ^ 2 := by
      have hz : (p 0 : ℂ) - (p 1 : ℂ) * Complex.I = ⟨p 0, -(p 1)⟩ := by
        apply Complex.ext <;> simp
      rw [hz, Complex.normSq_mk]
      ring
    change Complex.normSq ((p 0 : ℂ) - (p 1 : ℂ) * Complex.I) ≤ _
    rw [h_re_im]
    nlinarith [sq_nonneg m, h_msq, h_prod1]
  · have h_eq : ((massShellEnergy m p : ℂ) + (p 2 : ℂ)) =
        ((massShellEnergy m p + p 2 : ℝ) : ℂ) := by push_cast; rfl
    change Complex.normSq (-Complex.I * ((massShellEnergy m p : ℂ) + (p 2 : ℂ))) ≤ _
    rw [map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul, h_eq, Complex.normSq_ofReal]
    nlinarith [h_prod2]
  · have h_re_im : Complex.normSq ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) =
        (p 0) ^ 2 + (p 1) ^ 2 := by
      have hz : (p 0 : ℂ) + (p 1 : ℂ) * Complex.I = ⟨p 0, p 1⟩ := by
        apply Complex.ext <;> simp
      rw [hz, Complex.normSq_mk]
      ring
    change Complex.normSq (-Complex.I * ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) ≤ _
    rw [map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul, h_re_im]
    nlinarith [sq_nonneg m, h_msq, h_prod1]
  · simp only [diracModeRaw, map_zero, ge_iff_le]
    exact (diracModeDenom_pos hm p).le
  · simp only [diracModeRaw, Complex.normSq_ofReal]
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), h_msq, h_prod1]

lemma diracModeRaw_sos (m : ℝ) (p : Fin 3 → ℝ) (α β : Fin 2 ⊕ Fin 2) :
    ((massShellEnergy m p + p 2 : ℝ) : ℂ) *
      diracMassShellCoeff m ![Sum.swap α, β] (massShellVec m p) =
    ∑ s : Fin 2, star (diracModeRaw m s p α) * diracModeRaw m s p β := by
  let q := massShellVec m p
  have h_msq : (m : ℂ) ^ 2 =
      (q 0 : ℂ) ^ 2 - (q 1 : ℂ) ^ 2 - (q 2 : ℂ) ^ 2 - (q 3 : ℂ) ^ 2 := by
    have hr : m ^ 2 = (q 0) ^ 2 - (q 1) ^ 2 - (q 2) ^ 2 - (q 3) ^ 2 := by
      dsimp [q, massShellVec]
      rw [massShellEnergy_sq]
      unfold massShellSpatialSq
      ring
    exact_mod_cast hr
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]
    ring
  have hI4 : Complex.I ^ 4 = 1 := by
    have h4 : (4 : ℕ) = 2 + 2 := rfl
    rw [h4, pow_add, Complex.I_sq]
    ring
  have h_bilin : ∀ (ξ ζ : Fin 2 ⊕ Fin 2 → ℂ),
      ((q 0 : ℂ) + (q 3 : ℂ)) *
        (∑ γ : Fin 2 ⊕ Fin 2, ∑ γ' : Fin 2 ⊕ Fin 2,
          (starRingEnd ℂ) (ξ γ) * diracMassShellCoeff m ![Sum.swap γ, γ'] q * ζ γ') =
      ∑ γ : Fin 2 ⊕ Fin 2, ∑ γ' : Fin 2 ⊕ Fin 2,
        (starRingEnd ℂ) (ξ γ) *
          (∑ s : Fin 2, (starRingEnd ℂ) (diracModeRaw m s p γ) * diracModeRaw m s p γ') *
          ζ γ' := by
    intro ξ ζ
    have hL :
        (∑ γ : Fin 2 ⊕ Fin 2, ∑ γ' : Fin 2 ⊕ Fin 2,
          (starRingEnd ℂ) (ξ γ) * diracMassShellCoeff m ![Sum.swap γ, γ'] q * ζ γ') =
        (starRingEnd ℂ) (ξ (Sum.inl 0)) *
          (((q 0 : ℂ) + (q 3 : ℂ)) * ζ (Sum.inl 0) +
            ((q 1 : ℂ) + (q 2 : ℂ) * Complex.I) * ζ (Sum.inl 1)) +
        (starRingEnd ℂ) (ξ (Sum.inl 1)) *
          (((q 1 : ℂ) - (q 2 : ℂ) * Complex.I) * ζ (Sum.inl 0) +
            ((q 0 : ℂ) - (q 3 : ℂ)) * ζ (Sum.inl 1)) +
        (starRingEnd ℂ) (ξ (Sum.inr 0)) *
          (((q 0 : ℂ) + (q 3 : ℂ)) * ζ (Sum.inr 0) +
            ((q 1 : ℂ) - (q 2 : ℂ) * Complex.I) * ζ (Sum.inr 1)) +
        (starRingEnd ℂ) (ξ (Sum.inr 1)) *
          (((q 1 : ℂ) + (q 2 : ℂ) * Complex.I) * ζ (Sum.inr 0) +
            ((q 0 : ℂ) - (q 3 : ℂ)) * ζ (Sum.inr 1)) +
        (m : ℂ) * Complex.I *
          ((starRingEnd ℂ) (ξ (Sum.inl 0)) * ζ (Sum.inr 1) -
            (starRingEnd ℂ) (ξ (Sum.inl 1)) * ζ (Sum.inr 0) +
            (starRingEnd ℂ) (ξ (Sum.inr 0)) * ζ (Sum.inl 1) -
            (starRingEnd ℂ) (ξ (Sum.inr 1)) * ζ (Sum.inl 0)) := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Sum.swap_inl,
        Sum.swap_inr, diracMassShellCoeff, diracEpsilon_inl_inl, diracEpsilon_inr_inr,
        diracEpsilon_inl_inr, diracEpsilon_inr_inl, diracSlashCoeff_inl_inl,
        diracSlashCoeff_inr_inr, diracSlashCoeff_inl_inr, diracSlashCoeff_inr_inl,
        weylEpsilon_zero_zero, weylEpsilon_zero_one, weylEpsilon_one_zero,
        weylEpsilon_one_one, vec_to_spinor_apply_00, vec_to_spinor_apply_01,
        vec_to_spinor_apply_10, vec_to_spinor_apply_11]
      ring
    have hq0 : massShellEnergy m p = q 0 := rfl
    have hp0 : p 0 = q 1 := rfl
    have hp1 : p 1 = q 2 := rfl
    have hp2 : p 2 = q 3 := rfl
    rw [hL]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, diracModeRaw,
      hq0, hp0, hp1, hp2, map_mul, map_add, map_sub, map_neg, map_zero,
      Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq, hI3, hI4, h_msq]
    ring
  have h_eval := h_bilin (fun γ => if γ = α then 1 else 0) (fun γ' => if γ' = β then 1 else 0)
  simp only [apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h_eval
  have hq03 : ((massShellEnergy m p + p 2 : ℝ) : ℂ) = (q 0 : ℂ) + (q 3 : ℂ) := by
    dsimp [q, massShellVec]
    push_cast
    rfl
  rw [hq03]
  simpa only [Complex.star_def] using h_eval

noncomputable def diracModeData {m : ℝ} (hm : 0 < m) :
    MassShellModeData diracRep diracStarStructure m (-1) (diracMassShellCoeff m) where
  ν := 2
  hη := Or.inr rfl
  w s p α := (diracModeScale m p : ℂ) * diracModeRaw m s p α
  measurable_w s α :=
    (Complex.continuous_ofReal.comp (continuous_diracModeScale hm)).measurable.mul
      (continuous_diracModeRaw m s α).measurable
  M := 1
  hM := zero_le_one
  norm_w_le s p α := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hden : 0 < 2 * massShellEnergy m p * (massShellEnergy m p + p 2) :=
      diracModeDenom_pos hm p
    have hsc_nn : 0 ≤ diracModeScale m p := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [abs_of_nonneg hsc_nn, Complex.norm_def]
    have hle := Real.sqrt_le_sqrt (normSq_diracModeRaw_le hm s p α)
    calc diracModeScale m p * Real.sqrt (Complex.normSq (diracModeRaw m s p α))
        ≤ diracModeScale m p *
            Real.sqrt (2 * massShellEnergy m p * (massShellEnergy m p + p 2)) :=
          mul_le_mul_of_nonneg_left hle hsc_nn
      _ = 1 := inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hden)
  factor_weight p α β := by
    have hC_sum : ∑ γ : Fin 2 ⊕ Fin 2,
        diracStarStructure.C α γ * massShellWeight m (diracMassShellCoeff m) ![γ, β] p =
        massShellWeight m (diracMassShellCoeff m) ![Sum.swap α, β] p := by
      have h_entry : ∀ γ : Fin 2 ⊕ Fin 2, diracStarStructure.C α γ =
          if γ = Sum.swap α then 1 else 0 := by
        intro γ
        rcases α with i | i <;> rcases γ with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [diracStarStructure, chiralDoubleStarStructure, Matrix.fromBlocks]
      simp_rw [h_entry, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [hC_sum]
    have hden_pos : 0 < 2 * massShellEnergy m p * (massShellEnergy m p + p 2) :=
      diracModeDenom_pos hm p
    have hsc_sq : (diracModeScale m p : ℂ) * (diracModeScale m p : ℂ) =
        (((2 * massShellEnergy m p * (massShellEnergy m p + p 2))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      dsimp [diracModeScale]
      rw [← mul_inv, Real.mul_self_sqrt hden_pos.le]
    have hrhs :
        (∑ s : Fin 2,
          star ((diracModeScale m p : ℂ) * diracModeRaw m s p α) *
            ((diracModeScale m p : ℂ) * diracModeRaw m s p β)) =
        (((2 * massShellEnergy m p * (massShellEnergy m p + p 2))⁻¹ : ℝ) : ℂ) *
          ∑ s : Fin 2, star (diracModeRaw m s p α) * diracModeRaw m s p β := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [star_mul']
      have hstar_sc : star (diracModeScale m p : ℂ) = (diracModeScale m p : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hstar_sc]
      calc (diracModeScale m p : ℂ) * star (diracModeRaw m s p α) *
            ((diracModeScale m p : ℂ) * diracModeRaw m s p β)
          = ((diracModeScale m p : ℂ) * (diracModeScale m p : ℂ)) *
              (star (diracModeRaw m s p α) * diracModeRaw m s p β) := by ring
        _ = (((2 * massShellEnergy m p * (massShellEnergy m p + p 2))⁻¹ : ℝ) : ℂ) *
              (star (diracModeRaw m s p α) * diracModeRaw m s p β) := by rw [hsc_sq]
    rw [hrhs, ← diracModeRaw_sos m p α β]
    unfold massShellWeight
    have he_ne : ((massShellEnergy m p : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (massShellEnergy_pos hm p).ne'
    have hp_ne : ((massShellEnergy m p : ℝ) : ℂ) + (p 2 : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (massShellEnergy_add_third_pos hm p).ne'
    push_cast
    field_simp [he_ne, hp_ne]

abbrev FockSectorDom (ν r : ℕ) : Type :=
  (Fin r → Fin 3 → ℝ) × (Fin r → Fin ν)

noncomputable def fockSectorMeasure (ν r : ℕ) : Measure (FockSectorDom ν r) :=
  volume.prod Measure.count

instance instSigmaFiniteFockSectorMeasure (ν r : ℕ) :
    SigmaFinite (fockSectorMeasure ν r) := by
  unfold fockSectorMeasure
  infer_instance

abbrev FockOmega (ν : ℕ) : Type :=
  Σ r : ℕ, FockSectorDom ν r

lemma measurable_fockSigmaMk (ν r : ℕ) :
    Measurable (Sigma.mk r : FockSectorDom ν r → FockOmega ν) := by
  intro U hU
  exact (MeasurableSpace.measurableSet_iInf.mp hU) r

lemma measurableSet_fockOmega_iff (ν : ℕ) (S : Set (FockOmega ν)) :
    MeasurableSet S ↔ ∀ r : ℕ, MeasurableSet (Sigma.mk r ⁻¹' S) :=
  MeasurableSpace.measurableSet_iInf

noncomputable def fockMeasure (ν : ℕ) : Measure (FockOmega ν) :=
  Measure.sum (fun r : ℕ => (fockSectorMeasure ν r).map (Sigma.mk r))

abbrev FockHilbert (ν : ℕ) : Type :=
  MeasureTheory.Lp ℂ 2 (fockMeasure ν)

def sectorToOmega (ν r : ℕ) (g : FockSectorDom ν r → ℂ) : FockOmega ν → ℂ :=
  fun a => if h : a.1 = r then g (h ▸ a.2) else 0

@[simp]
lemma sectorToOmega_sigmaMk_eq (ν r : ℕ) (g : FockSectorDom ν r → ℂ)
    (x : FockSectorDom ν r) :
    sectorToOmega ν r g ⟨r, x⟩ = g x := by
  simp [sectorToOmega]

lemma sectorToOmega_sigmaMk_ne (ν : ℕ) {r r' : ℕ} (hne : r' ≠ r)
    (g : FockSectorDom ν r → ℂ) (x : FockSectorDom ν r') :
    sectorToOmega ν r g ⟨r', x⟩ = 0 := by
  simp [sectorToOmega, hne]

lemma sectorToOmega_mul_ne (ν : ℕ) {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂)
    (g₁ : FockSectorDom ν r₁ → ℂ) (g₂ : FockSectorDom ν r₂ → ℂ) (a : FockOmega ν) :
    star (sectorToOmega ν r₁ g₁ a) * sectorToOmega ν r₂ g₂ a = 0 := by
  rcases a with ⟨r', x⟩
  by_cases h1 : r' = r₁
  · subst h1
    rw [sectorToOmega_sigmaMk_ne ν hne g₂ x, mul_zero]
  · rw [sectorToOmega_sigmaMk_ne ν h1 g₁ x, star_zero, zero_mul]

lemma measurable_sectorToOmega {ν r : ℕ} {g : FockSectorDom ν r → ℂ} (hg : Measurable g) :
    Measurable (sectorToOmega ν r g) := by
  intro U hU
  rw [measurableSet_fockOmega_iff]
  intro r'
  by_cases h : r' = r
  · subst h
    have hpre : Sigma.mk r' ⁻¹' (sectorToOmega ν r' g ⁻¹' U) = g ⁻¹' U := by
      ext x
      simp [sectorToOmega]
    rw [hpre]
    exact hg hU
  · by_cases h0 : (0 : ℂ) ∈ U
    · have hpre : Sigma.mk r' ⁻¹' (sectorToOmega ν r g ⁻¹' U) = Set.univ := by
        ext x
        simp [sectorToOmega, h, h0]
      rw [hpre]
      exact MeasurableSet.univ
    · have hpre : Sigma.mk r' ⁻¹' (sectorToOmega ν r g ⁻¹' U) = ∅ := by
        ext x
        simp [sectorToOmega, h, h0]
      rw [hpre]
      exact MeasurableSet.empty

lemma memLp_sectorToOmega {ν r : ℕ} {g : FockSectorDom ν r → ℂ} (hg_meas : Measurable g)
    (hg : MemLp g 2 (fockSectorMeasure ν r)) :
    MemLp (sectorToOmega ν r g) 2 (fockMeasure ν) := by
  dsimp only [MemLp]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (measurable_sectorToOmega hg_meas).aestronglyMeasurable]
  have h2 : ENNReal.toReal 2 = 2 := by norm_num
  have h_sum :
      ∫⁻ a : FockOmega ν, (‖sectorToOmega ν r g a‖ₑ) ^ (2 : ℝ) ∂(fockMeasure ν) =
      ∫⁻ x : FockSectorDom ν r, (‖g x‖ₑ) ^ (2 : ℝ) ∂(fockSectorMeasure ν r) := by
    unfold fockMeasure
    have h_meas_nn : Measurable (fun a : FockOmega ν =>
        (‖sectorToOmega ν r g a‖ₑ) ^ (2 : ℝ)) :=
      ((measurable_sectorToOmega hg_meas).eNorm).pow_const (2 : ℝ)
    rw [lintegral_sum_measure, tsum_eq_single r]
    · rw [lintegral_map h_meas_nn (measurable_fockSigmaMk ν r)]
      simp [sectorToOmega]
    · intro r' hne
      rw [lintegral_map h_meas_nn (measurable_fockSigmaMk ν r')]
      simp [sectorToOmega, hne]
  have hg_norm := hg.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hg_meas.aestronglyMeasurable] at hg_norm
  rwa [h2, h_sum, ← h2]

noncomputable def liftSectorToFock (ν r : ℕ) (g : FockSectorDom ν r → ℂ)
    (hg_meas : Measurable g) (hg : MemLp g 2 (fockSectorMeasure ν r)) : FockHilbert ν :=
  (memLp_sectorToOmega hg_meas hg).toLp (sectorToOmega ν r g)

lemma integral_fockMeasure_mul_sectorToOmega_eq {ν r : ℕ}
    {g₁ g₂ : FockSectorDom ν r → ℂ}
    (hg₁_meas : Measurable g₁) (hg₁ : MemLp g₁ 2 (fockSectorMeasure ν r))
    (hg₂_meas : Measurable g₂) (hg₂ : MemLp g₂ 2 (fockSectorMeasure ν r)) :
    (∫ a : FockOmega ν,
      star (sectorToOmega ν r g₁ a) * sectorToOmega ν r g₂ a ∂(fockMeasure ν)) =
    ∫ x : FockSectorDom ν r, star (g₁ x) * g₂ x ∂(fockSectorMeasure ν r) := by
  let F : FockOmega ν → ℂ := fun a => star (sectorToOmega ν r g₁ a) * sectorToOmega ν r g₂ a
  have hF_meas : Measurable F :=
    (continuous_star.measurable.comp (measurable_sectorToOmega hg₁_meas)).mul
      (measurable_sectorToOmega hg₂_meas)
  have hF_int : Integrable F (fockMeasure ν) := by
    have h1 := memLp_sectorToOmega hg₁_meas hg₁
    have h2 := memLp_sectorToOmega hg₂_meas hg₂
    have h_inner := L2.integrable_inner (𝕜 := ℂ) (h1.toLp _) (h2.toLp _)
    refine h_inner.congr ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with a ha1 ha2
    simp [F, RCLike.inner_apply, ha1, ha2, mul_comm]
  change ∫ a : FockOmega ν, F a ∂(fockMeasure ν) = _
  unfold fockMeasure
  rw [integral_sum_measure hF_int, tsum_eq_single r]
  · rw [integral_map (measurable_fockSigmaMk ν r).aemeasurable hF_meas.aestronglyMeasurable]
    simp [F, sectorToOmega]
  · intro r' hne
    rw [integral_map (measurable_fockSigmaMk ν r').aemeasurable hF_meas.aestronglyMeasurable]
    simp [F, sectorToOmega, hne]

theorem inner_liftSectorToFock_eq {ν r : ℕ}
    {g₁ g₂ : FockSectorDom ν r → ℂ}
    (hg₁_meas : Measurable g₁) (hg₁ : MemLp g₁ 2 (fockSectorMeasure ν r))
    (hg₂_meas : Measurable g₂) (hg₂ : MemLp g₂ 2 (fockSectorMeasure ν r)) :
    ⟪liftSectorToFock ν r g₁ hg₁_meas hg₁, liftSectorToFock ν r g₂ hg₂_meas hg₂⟫_ℂ =
      ∫ x : FockSectorDom ν r, star (g₁ x) * g₂ x ∂(fockSectorMeasure ν r) := by
  rw [L2.inner_def]
  have h_congr :
      (∫ a : FockOmega ν,
        ⟪(liftSectorToFock ν r g₁ hg₁_meas hg₁ : FockOmega ν → ℂ) a,
          (liftSectorToFock ν r g₂ hg₂_meas hg₂ : FockOmega ν → ℂ) a⟫_ℂ ∂(fockMeasure ν)) =
      ∫ a : FockOmega ν,
        star (sectorToOmega ν r g₁ a) * sectorToOmega ν r g₂ a ∂(fockMeasure ν) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_sectorToOmega hg₁_meas hg₁).coeFn_toLp,
      (memLp_sectorToOmega hg₂_meas hg₂).coeFn_toLp] with a ha1 ha2
    unfold liftSectorToFock
    rw [ha1, ha2]
    simp [RCLike.inner_apply, mul_comm]
  rw [h_congr, integral_fockMeasure_mul_sectorToOmega_eq hg₁_meas hg₁ hg₂_meas hg₂]

theorem inner_liftSectorToFock_ne {ν r₁ r₂ : ℕ} (hne : r₁ ≠ r₂)
    {g₁ : FockSectorDom ν r₁ → ℂ} {g₂ : FockSectorDom ν r₂ → ℂ}
    (hg₁_meas : Measurable g₁) (hg₁ : MemLp g₁ 2 (fockSectorMeasure ν r₁))
    (hg₂_meas : Measurable g₂) (hg₂ : MemLp g₂ 2 (fockSectorMeasure ν r₂)) :
    ⟪liftSectorToFock ν r₁ g₁ hg₁_meas hg₁, liftSectorToFock ν r₂ g₂ hg₂_meas hg₂⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have h_zero :
      (fun a : FockOmega ν =>
        ⟪(liftSectorToFock ν r₁ g₁ hg₁_meas hg₁ : FockOmega ν → ℂ) a,
          (liftSectorToFock ν r₂ g₂ hg₂_meas hg₂ : FockOmega ν → ℂ) a⟫_ℂ) =ᶠ[ae (fockMeasure ν)]
      0 := by
    filter_upwards [(memLp_sectorToOmega hg₁_meas hg₁).coeFn_toLp,
      (memLp_sectorToOmega hg₂_meas hg₂).coeFn_toLp] with a ha1 ha2
    unfold liftSectorToFock
    rw [ha1, ha2]
    have hmul := sectorToOmega_mul_ne ν hne g₁ g₂ a
    simpa [RCLike.inner_apply, mul_comm] using hmul
  rw [integral_congr_ae h_zero]
  simp

def fockSectorPermEquiv (ν r : ℕ) (π : Equiv.Perm (Fin r)) :
    FockSectorDom ν r ≃ᵐ FockSectorDom ν r where
  toFun x := (x.1 ∘ π, x.2 ∘ π)
  invFun x := (x.1 ∘ π.symm, x.2 ∘ π.symm)
  left_inv x := by
    rcases x with ⟨k, s⟩
    apply Prod.ext <;> ext a <;> simp
  right_inv x := by
    rcases x with ⟨k, s⟩
    apply Prod.ext <;> ext a <;> simp
  measurable_toFun :=
    (Measurable.of_eval (fun a => (measurable_pi_apply (π a)).comp measurable_fst)).prodMk
      (Measurable.of_eval (fun a => (measurable_pi_apply (π a)).comp measurable_snd))
  measurable_invFun :=
    (Measurable.of_eval
      (fun a => (measurable_pi_apply (π.symm a)).comp measurable_fst)).prodMk
      (Measurable.of_eval (fun a => (measurable_pi_apply (π.symm a)).comp measurable_snd))

@[simp]
lemma fockSectorPermEquiv_apply (ν r : ℕ) (π : Equiv.Perm (Fin r))
    (x : FockSectorDom ν r) :
    fockSectorPermEquiv ν r π x = (x.1 ∘ π, x.2 ∘ π) := rfl

lemma measurePreserving_fockSectorPermEquiv (ν r : ℕ) (π : Equiv.Perm (Fin r)) :
    MeasurePreserving (fockSectorPermEquiv ν r π)
      (fockSectorMeasure ν r) (fockSectorMeasure ν r) := by
  have h1 : MeasurePreserving (fun k : Fin r → Fin 3 → ℝ => k ∘ π) volume volume := by
    have heq : (fun k : Fin r → Fin 3 → ℝ => k ∘ π) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin r => Fin 3 → ℝ) π.symm) := by
      funext k a
      change k (π a) = Equiv.piCongrLeft (fun _ : Fin r => Fin 3 → ℝ) π.symm k a
      rw [Equiv.piCongrLeft_apply]
      simp
    rw [heq]
    exact volume_measurePreserving_piCongrLeft (fun _ : Fin r => Fin 3 → ℝ) π.symm
  have h2 : MeasurePreserving (fun s : Fin r → Fin ν => s ∘ π)
      Measure.count Measure.count := by
    let e : (Fin r → Fin ν) ≃ (Fin r → Fin ν) :=
      { toFun := fun s => s ∘ π
        invFun := fun s => s ∘ π.symm
        left_inv := fun s => by ext a; simp
        right_inv := fun s => by ext a; simp }
    have hm : Measurable e :=
      Measurable.of_eval (fun a => measurable_pi_apply (π a))
    change MeasurePreserving e Measure.count Measure.count
    refine ⟨hm, ?_⟩
    ext S hS
    rw [Measure.map_apply hm hS, Measure.count_apply (hS.preimage hm), Measure.count_apply hS,
      ← e.injective.encard_image, e.image_preimage]
  exact MeasurePreserving.prod h1 h2

noncomputable def symmSector (ν r : ℕ) (η : ℂ) (F : FockSectorDom ν r → ℂ) :
    FockSectorDom ν r → ℂ :=
  fun x => (((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) *
    ∑ π : Equiv.Perm (Fin r), η ^ permInversions π * F (fockSectorPermEquiv ν r π x)

lemma measurable_symmSector {ν r : ℕ} (η : ℂ) {F : FockSectorDom ν r → ℂ}
    (hF : Measurable F) :
    Measurable (symmSector ν r η F) :=
  measurable_const.mul <|
    Finset.measurable_sum Finset.univ (fun π _ =>
      measurable_const.mul (hF.comp (fockSectorPermEquiv ν r π).measurable))

lemma memLp_symmSector {ν r : ℕ} (η : ℂ) {F : FockSectorDom ν r → ℂ}
    (hF : MemLp F 2 (fockSectorMeasure ν r)) :
    MemLp (symmSector ν r η F) 2 (fockSectorMeasure ν r) := by
  unfold symmSector
  refine MemLp.const_mul ?_ _
  refine memLp_finsetSum Finset.univ (fun π _ => ?_)
  exact (hF.comp_measurePreserving (measurePreserving_fockSectorPermEquiv ν r π)).const_mul _

theorem inner_symmSector_eq {ν r : ℕ} {η : ℂ} (hη : η = 1 ∨ η = -1)
    {F₁ F₂ : FockSectorDom ν r → ℂ}
    (hF₁ : MemLp F₁ 2 (fockSectorMeasure ν r))
    (hF₂ : MemLp F₂ 2 (fockSectorMeasure ν r)) :
    (∫ x : FockSectorDom ν r,
      star (symmSector ν r η F₁ x) * symmSector ν r η F₂ x ∂(fockSectorMeasure ν r)) =
    ∑ σ : Equiv.Perm (Fin r), η ^ permInversions σ *
      ∫ x : FockSectorDom ν r,
        star (F₁ x) * F₂ (x.1 ∘ σ.symm, x.2 ∘ σ.symm) ∂(fockSectorMeasure ν r) := by
  let c : ℝ := ((r.factorial : ℝ).sqrt)⁻¹
  have hc_sq : (c : ℂ) * (c : ℂ) = (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp [c]
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have h_int_pair : ∀ (π₁ π₂ : Equiv.Perm (Fin r)),
      Integrable (fun x : FockSectorDom ν r =>
        star (η ^ permInversions π₁ * F₁ (fockSectorPermEquiv ν r π₁ x)) *
          (η ^ permInversions π₂ * F₂ (fockSectorPermEquiv ν r π₂ x)))
        (fockSectorMeasure ν r) := by
    intro π₁ π₂
    have hm1 := (hF₁.comp_measurePreserving
      (measurePreserving_fockSectorPermEquiv ν r π₁)).const_mul (η ^ permInversions π₁)
    have hm2 := (hF₂.comp_measurePreserving
      (measurePreserving_fockSectorPermEquiv ν r π₂)).const_mul (η ^ permInversions π₂)
    have hi := L2.integrable_inner (𝕜 := ℂ) (hm1.toLp _) (hm2.toLp _)
    refine hi.congr ?_
    filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply, hx1, hx2]
    simp [mul_comm]
  have h_expand :
      (fun x : FockSectorDom ν r =>
        star (symmSector ν r η F₁ x) * symmSector ν r η F₂ x) =
      fun x => (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ π₁ : Equiv.Perm (Fin r), ∑ π₂ : Equiv.Perm (Fin r),
          star (η ^ permInversions π₁ * F₁ (fockSectorPermEquiv ν r π₁ x)) *
            (η ^ permInversions π₂ * F₂ (fockSectorPermEquiv ν r π₂ x)) := by
    ext x
    simp only [symmSector]
    have hstar_c : star (((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) =
        (((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [star_mul', hstar_c, star_sum, Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun π₁ _ => ?_)
    refine Finset.sum_congr rfl (fun π₂ _ => ?_)
    have hmul :
        (((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) * (((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) =
          (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) := hc_sq
    calc (((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) *
            star (η ^ permInversions π₁ * F₁ (fockSectorPermEquiv ν r π₁ x)) *
            ((((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) *
              (η ^ permInversions π₂ * F₂ (fockSectorPermEquiv ν r π₂ x)))
        = ((((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) * (((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ)) *
            (star (η ^ permInversions π₁ * F₁ (fockSectorPermEquiv ν r π₁ x)) *
              (η ^ permInversions π₂ * F₂ (fockSectorPermEquiv ν r π₂ x))) := by ring
      _ = _ := by rw [hmul]
  rw [h_expand, integral_const_mul,
    integral_finsetSum Finset.univ (fun π₁ _ =>
      integrable_finsetSum Finset.univ (fun π₂ _ => h_int_pair π₁ π₂))]
  have h_each : ∀ π₁ : Equiv.Perm (Fin r),
      (∫ x : FockSectorDom ν r,
        ∑ π₂ : Equiv.Perm (Fin r),
          star (η ^ permInversions π₁ * F₁ (fockSectorPermEquiv ν r π₁ x)) *
            (η ^ permInversions π₂ * F₂ (fockSectorPermEquiv ν r π₂ x))
        ∂(fockSectorMeasure ν r)) =
      ∑ σ : Equiv.Perm (Fin r), η ^ permInversions σ *
        ∫ x : FockSectorDom ν r,
          star (F₁ x) * F₂ (x.1 ∘ σ.symm, x.2 ∘ σ.symm) ∂(fockSectorMeasure ν r) := by
    intro π₁
    rw [integral_finsetSum Finset.univ (fun π₂ _ => h_int_pair π₁ π₂)]
    rw [← Fintype.sum_equiv (Equiv.mulLeft π₁) _ _ (fun _ => rfl)]
    rw [← Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin r))) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    change (∫ x : FockSectorDom ν r,
        star (η ^ permInversions π₁ * F₁ (fockSectorPermEquiv ν r π₁ x)) *
          (η ^ permInversions (π₁ * σ⁻¹) *
            F₂ (fockSectorPermEquiv ν r (π₁ * σ⁻¹) x))
        ∂(fockSectorMeasure ν r)) = _
    have h_sign :
        star (η ^ permInversions π₁) * η ^ permInversions (π₁ * σ⁻¹) =
          η ^ permInversions σ := by
      have hp1 : (η ^ permInversions π₁) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, eta_sq_eq_one hη, one_pow]
      rw [star_eta_pow hη, eta_pow_permInversions_mul hη π₁ σ⁻¹,
        eta_pow_permInversions_inv hη σ, ← mul_assoc, ← pow_two, hp1, one_mul]
    have h_pull :
        (∫ x : FockSectorDom ν r,
          star (η ^ permInversions π₁ * F₁ (fockSectorPermEquiv ν r π₁ x)) *
            (η ^ permInversions (π₁ * σ⁻¹) *
              F₂ (fockSectorPermEquiv ν r (π₁ * σ⁻¹) x))
          ∂(fockSectorMeasure ν r)) =
        η ^ permInversions σ *
          ∫ y : FockSectorDom ν r,
            star (F₁ y) * F₂ (fockSectorPermEquiv ν r σ⁻¹ y) ∂(fockSectorMeasure ν r) := by
      have h_alg :
          (fun x : FockSectorDom ν r =>
            star (η ^ permInversions π₁ * F₁ (fockSectorPermEquiv ν r π₁ x)) *
              (η ^ permInversions (π₁ * σ⁻¹) *
                F₂ (fockSectorPermEquiv ν r (π₁ * σ⁻¹) x))) =
          fun x => η ^ permInversions σ *
            ((fun y : FockSectorDom ν r =>
              star (F₁ y) * F₂ (fockSectorPermEquiv ν r σ⁻¹ y))
              (fockSectorPermEquiv ν r π₁ x)) := by
        ext x
        rw [star_mul']
        have hcomp : fockSectorPermEquiv ν r (π₁ * σ⁻¹) x =
            fockSectorPermEquiv ν r σ⁻¹ (fockSectorPermEquiv ν r π₁ x) := by
          rcases x with ⟨k, s⟩
          simp only [fockSectorPermEquiv_apply]
          rfl
        rw [hcomp]
        calc star (η ^ permInversions π₁) * star (F₁ (fockSectorPermEquiv ν r π₁ x)) *
              (η ^ permInversions (π₁ * σ⁻¹) *
                F₂ (fockSectorPermEquiv ν r σ⁻¹ (fockSectorPermEquiv ν r π₁ x)))
            = (star (η ^ permInversions π₁) * η ^ permInversions (π₁ * σ⁻¹)) *
                (star (F₁ (fockSectorPermEquiv ν r π₁ x)) *
                  F₂ (fockSectorPermEquiv ν r σ⁻¹ (fockSectorPermEquiv ν r π₁ x))) := by ring
          _ = _ := by rw [h_sign]
      rw [h_alg, integral_const_mul]
      congr 1
      exact (measurePreserving_fockSectorPermEquiv ν r π₁).integral_comp
        (fockSectorPermEquiv ν r π₁).measurableEmbedding
        (fun y : FockSectorDom ν r => star (F₁ y) * F₂ (fockSectorPermEquiv ν r σ⁻¹ y))
    rw [h_pull]
    rfl
  simp_rw [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [nsmul_eq_mul, ← mul_assoc]
  have hfact_ne : ((r.factorial : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hmul_inv : (((r.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ((r.factorial : ℕ) : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hfact_ne
  rw [hmul_inv, one_mul]

namespace PartialPairing

noncomputable def partialMomentum {n r : ℕ} (m : ℝ) (L : PartialPairing n r)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ) :
    Fin n → Fin 4 → ℝ :=
  fun i => match L.partialSlotEquiv.symm i with
    | Sum.inl a => -massShellVec m (k_ext a)
    | Sum.inr (c, 0) => massShellVec m (p_int c)
    | Sum.inr (c, 1) => -massShellVec m (p_int c)

@[simp]
lemma partialMomentum_unpaired {n r : ℕ} (m : ℝ) (L : PartialPairing n r)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ) (a : Fin r) :
    L.partialMomentum m p_int k_ext (L.unpaired a) = -massShellVec m (k_ext a) := by
  have hsym : L.partialSlotEquiv.symm (L.unpaired a) = Sum.inl a :=
    L.partialSlotEquiv.symm_apply_eq.mpr rfl
  unfold partialMomentum
  rw [hsym]

@[simp]
lemma partialMomentum_fst {n r : ℕ} (m : ℝ) (L : PartialPairing n r)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ) (c : L.InternalChord) :
    L.partialMomentum m p_int k_ext c.1 = massShellVec m (p_int c) := by
  have hsym : L.partialSlotEquiv.symm c.1 = Sum.inr (c, 0) :=
    L.partialSlotEquiv.symm_apply_eq.mpr rfl
  unfold partialMomentum
  rw [hsym]

@[simp]
lemma partialMomentum_mate {n r : ℕ} (m : ℝ) (L : PartialPairing n r)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ) (c : L.InternalChord) :
    L.partialMomentum m p_int k_ext (L.mate c.1) = -massShellVec m (p_int c) := by
  have hsym : L.partialSlotEquiv.symm (L.mate c.1) = Sum.inr (c, 1) :=
    L.partialSlotEquiv.symm_apply_eq.mpr rfl
  unfold partialMomentum
  rw [hsym]

lemma continuous_partialMomentum_uncurry {n r : ℕ} (m : ℝ) (L : PartialPairing n r) :
    Continuous (fun pk : (L.InternalChord → Fin 3 → ℝ) × (Fin r → Fin 3 → ℝ) =>
      L.partialMomentum m pk.1 pk.2) := by
  refine continuous_pi (fun i => ?_)
  unfold partialMomentum
  rcases h : L.partialSlotEquiv.symm i with a | ⟨c, s⟩
  · exact ((continuous_massShellVec m).comp ((continuous_apply a).comp continuous_snd)).neg
  · fin_cases s
    · exact (continuous_massShellVec m).comp ((continuous_apply c).comp continuous_fst)
    · exact ((continuous_massShellVec m).comp ((continuous_apply c).comp continuous_fst)).neg

lemma measurable_partialMomentum_uncurry {n r : ℕ} (m : ℝ) (L : PartialPairing n r) :
    Measurable (fun pk : (L.InternalChord → Fin 3 → ℝ) × (Fin r → Fin 3 → ℝ) =>
      L.partialMomentum m pk.1 pk.2) :=
  (L.continuous_partialMomentum_uncurry m).measurable

lemma one_add_norm_internal_le_momentumToEuclid {n r : ℕ} (m : ℝ) (L : PartialPairing n r)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ) (c : L.InternalChord) :
    1 + ‖p_int c‖ ≤
      (2 * Real.pi) * (1 + ‖momentumToEuclidCLMN n (L.partialMomentum m p_int k_ext)‖) := by
  let u := momentumToEuclidCLMN n (L.partialMomentum m p_int k_ext)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hp_norm : ‖p_int c‖ ≤ (2 * Real.pi) * ‖u‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hpi.le (norm_nonneg u))).mpr (fun j => ?_)
    have hu_coord : u (c.1, j.succ) = (2 * Real.pi)⁻¹ * p_int c j := by
      have hu_app :
          u (c.1, j.succ) = (2 * Real.pi)⁻¹ * L.partialMomentum m p_int k_ext c.1 j.succ := by
        dsimp only [u, momentumToEuclidCLMN, posScaledMomentumCLMN, posScaledMomentumN,
          piSpaceEquiv, finCurryEquiv, finEuclidEquiv]
        simp
      rw [hu_app, L.partialMomentum_fst]
      fin_cases j <;> simp [massShellVec]
    have hpj : p_int c j = (2 * Real.pi) * u (c.1, j.succ) := by
      rw [hu_coord]
      field_simp [hpi.ne']
    calc ‖p_int c j‖ = ‖(2 * Real.pi) * u (c.1, j.succ)‖ := by rw [hpj]
      _ = (2 * Real.pi) * ‖u (c.1, j.succ)‖ := by
          rw [norm_mul, Real.norm_of_nonneg hpi.le]
      _ ≤ (2 * Real.pi) * ‖u‖ :=
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u (c.1, j.succ)) hpi.le
  have hpi1 : 1 ≤ 2 * Real.pi := by
    have := Real.pi_gt_three
    linarith
  linarith

lemma one_add_norm_unpaired_le_momentumToEuclid {n r : ℕ} (m : ℝ) (L : PartialPairing n r)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ) (a : Fin r) :
    1 + ‖k_ext a‖ ≤
      (2 * Real.pi) * (1 + ‖momentumToEuclidCLMN n (L.partialMomentum m p_int k_ext)‖) := by
  let u := momentumToEuclidCLMN n (L.partialMomentum m p_int k_ext)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hp_norm : ‖k_ext a‖ ≤ (2 * Real.pi) * ‖u‖ := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hpi.le (norm_nonneg u))).mpr (fun j => ?_)
    have hu_coord : u (L.unpaired a, j.succ) = -((2 * Real.pi)⁻¹ * k_ext a j) := by
      have hu_app :
          u (L.unpaired a, j.succ) =
            (2 * Real.pi)⁻¹ * L.partialMomentum m p_int k_ext (L.unpaired a) j.succ := by
        dsimp only [u, momentumToEuclidCLMN, posScaledMomentumCLMN, posScaledMomentumN,
          piSpaceEquiv, finCurryEquiv, finEuclidEquiv]
        simp
      rw [hu_app, L.partialMomentum_unpaired]
      fin_cases j <;> simp [massShellVec]
    have hpj : k_ext a j = -((2 * Real.pi) * u (L.unpaired a, j.succ)) := by
      rw [hu_coord]
      field_simp [hpi.ne']
    calc ‖k_ext a j‖ = ‖-((2 * Real.pi) * u (L.unpaired a, j.succ))‖ := by rw [hpj]
      _ = (2 * Real.pi) * ‖u (L.unpaired a, j.succ)‖ := by
          rw [norm_neg, norm_mul, Real.norm_of_nonneg hpi.le]
      _ ≤ (2 * Real.pi) * ‖u‖ :=
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u (L.unpaired a, j.succ)) hpi.le
  have hpi1 : 1 ≤ 2 * Real.pi := by
    have := Real.pi_gt_three
    linarith
  linarith

theorem norm_schwartz_momentumToEuclid_partial_le {n r : ℕ} (m : ℝ) (L : PartialPairing n r)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ) :
    ‖g (momentumToEuclidCLMN n (L.partialMomentum m p_int k_ext))‖ ≤
      ((4 * Real.pi) ^ (4 * (Fintype.card L.InternalChord + r)) *
        ((Finset.Iic (4 * (Fintype.card L.InternalChord + r), 0)).sup
          (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ) g)) *
        (∏ c : L.InternalChord, ((1 + ‖p_int c‖) ^ 4)⁻¹) *
        (∏ a : Fin r, ((1 + ‖k_ext a‖) ^ 4)⁻¹) := by
  let d := Fintype.card L.InternalChord + r
  let u := momentumToEuclidCLMN n (L.partialMomentum m p_int k_ext)
  let S_sem : ℝ := (Finset.Iic (4 * d, 0)).sup
    (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ) g
  have h_sch : (1 + ‖u‖) ^ (4 * d) * ‖g u‖ ≤ 2 ^ (4 * d) * S_sem := by
    have h0 := SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℂ) (m := (4 * d, 0)) (k := 4 * d) (n := 0) le_rfl le_rfl g u
    have h_fam :
        (fun m : ℕ × ℕ =>
          SchwartzMap.seminorm (E := EuclideanSpace ℝ (Fin n × Fin 4)) (F := ℂ) ℂ m.1 m.2) =
        schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n × Fin 4)) ℂ := rfl
    simpa [norm_iteratedFDeriv_zero, h_fam, S_sem] using h0
  have h_prod_c :
      (∏ c : L.InternalChord, (1 + ‖p_int c‖) ^ 4) ≤
        ((2 * Real.pi) * (1 + ‖u‖)) ^ (4 * Fintype.card L.InternalChord) := by
    calc (∏ c : L.InternalChord, (1 + ‖p_int c‖) ^ 4)
        ≤ ∏ _c : L.InternalChord, ((2 * Real.pi) * (1 + ‖u‖)) ^ 4 :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun c _ => pow_le_pow_left₀ (by positivity)
              (L.one_add_norm_internal_le_momentumToEuclid m p_int k_ext c) 4)
      _ = (((2 * Real.pi) * (1 + ‖u‖)) ^ 4) ^ Fintype.card L.InternalChord := by
          rw [Finset.prod_const, Finset.card_univ]
      _ = ((2 * Real.pi) * (1 + ‖u‖)) ^ (4 * Fintype.card L.InternalChord) :=
          (pow_mul _ 4 _).symm
  have h_prod_a :
      (∏ a : Fin r, (1 + ‖k_ext a‖) ^ 4) ≤ ((2 * Real.pi) * (1 + ‖u‖)) ^ (4 * r) := by
    calc (∏ a : Fin r, (1 + ‖k_ext a‖) ^ 4)
        ≤ ∏ _a : Fin r, ((2 * Real.pi) * (1 + ‖u‖)) ^ 4 :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun a _ => pow_le_pow_left₀ (by positivity)
              (L.one_add_norm_unpaired_le_momentumToEuclid m p_int k_ext a) 4)
      _ = (((2 * Real.pi) * (1 + ‖u‖)) ^ 4) ^ r := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ((2 * Real.pi) * (1 + ‖u‖)) ^ (4 * r) := (pow_mul _ 4 r).symm
  have h_prod_both :
      ((∏ c : L.InternalChord, (1 + ‖p_int c‖) ^ 4) * (∏ a : Fin r, (1 + ‖k_ext a‖) ^ 4)) ≤
        (2 * Real.pi) ^ (4 * d) * (1 + ‖u‖) ^ (4 * d) := by
    calc ((∏ c : L.InternalChord, (1 + ‖p_int c‖) ^ 4) * (∏ a : Fin r, (1 + ‖k_ext a‖) ^ 4))
        ≤ ((2 * Real.pi) * (1 + ‖u‖)) ^ (4 * Fintype.card L.InternalChord) *
            ((2 * Real.pi) * (1 + ‖u‖)) ^ (4 * r) :=
          mul_le_mul h_prod_c h_prod_a
            (Finset.prod_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = ((2 * Real.pi) * (1 + ‖u‖)) ^ (4 * d) := by
          rw [← pow_add]
          congr 1
          dsimp [d]
          ring
      _ = (2 * Real.pi) ^ (4 * d) * (1 + ‖u‖) ^ (4 * d) := mul_pow _ _ (4 * d)
  have h_prod :
      ((∏ c : L.InternalChord, (1 + ‖p_int c‖) ^ 4) * (∏ a : Fin r, (1 + ‖k_ext a‖) ^ 4)) *
        ‖g u‖ ≤ (4 * Real.pi) ^ (4 * d) * S_sem := by
    calc ((∏ c : L.InternalChord, (1 + ‖p_int c‖) ^ 4) * (∏ a : Fin r, (1 + ‖k_ext a‖) ^ 4)) *
          ‖g u‖
        ≤ ((2 * Real.pi) ^ (4 * d) * (1 + ‖u‖) ^ (4 * d)) * ‖g u‖ :=
          mul_le_mul_of_nonneg_right h_prod_both (norm_nonneg _)
      _ = (2 * Real.pi) ^ (4 * d) * ((1 + ‖u‖) ^ (4 * d) * ‖g u‖) := by ring
      _ ≤ (2 * Real.pi) ^ (4 * d) * (2 ^ (4 * d) * S_sem) :=
          mul_le_mul_of_nonneg_left h_sch (by positivity)
      _ = ((2 * Real.pi) * 2) ^ (4 * d) * S_sem := by rw [← mul_assoc, ← mul_pow]
      _ = (4 * Real.pi) ^ (4 * d) * S_sem := by congr 2; ring
  have h_pos :
      0 < (∏ c : L.InternalChord, (1 + ‖p_int c‖) ^ 4) * (∏ a : Fin r, (1 + ‖k_ext a‖) ^ 4) :=
    mul_pos (Finset.prod_pos (fun _ _ => by positivity))
      (Finset.prod_pos (fun _ _ => by positivity))
  rw [mul_assoc (_ * S_sem), Finset.prod_inv_distrib, Finset.prod_inv_distrib, ← mul_inv]
  exact (le_mul_inv_iff₀' h_pos).mpr h_prod

def concatRevParamEquiv {j k r : ℕ} (L : PartialPairing j r) (R : PartialPairing k r)
    (σ : Equiv.Perm (Fin r)) :
    (((L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ)) ×
      (Fin r → Fin 3 → ℝ)) ≃ᵐ
      ((concatRev L R σ).Chord → Fin 3 → ℝ) :=
  (((MeasurableEquiv.sumPiEquivProdPi
      (fun _ : L.InternalChord ⊕ R.InternalChord => Fin 3 → ℝ)).symm.prodCongr
      (MeasurableEquiv.refl (Fin r → Fin 3 → ℝ))).trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (L.InternalChord ⊕ R.InternalChord) ⊕ Fin r => Fin 3 → ℝ)).symm).trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : (concatRev L R σ).Chord => Fin 3 → ℝ)
      (concatRevChordEquiv L R σ))

lemma measurePreserving_concatRevParamEquiv {j k r : ℕ}
    (L : PartialPairing j r) (R : PartialPairing k r) (σ : Equiv.Perm (Fin r)) :
    MeasurePreserving (concatRevParamEquiv L R σ) volume volume := by
  unfold concatRevParamEquiv
  exact (((volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : L.InternalChord ⊕ R.InternalChord => Fin 3 → ℝ)).prod
      (MeasurePreserving.id volume)).trans
    (volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : (L.InternalChord ⊕ R.InternalChord) ⊕ Fin r => Fin 3 → ℝ))).trans
    (volume_measurePreserving_piCongrLeft
      (fun _ : (concatRev L R σ).Chord => Fin 3 → ℝ)
      (concatRevChordEquiv L R σ))

@[simp]
lemma concatRevParamEquiv_apply_inl_inl {j k r : ℕ}
    (L : PartialPairing j r) (R : PartialPairing k r) (σ : Equiv.Perm (Fin r))
    (p_L : L.InternalChord → Fin 3 → ℝ) (p_R : R.InternalChord → Fin 3 → ℝ)
    (k_ext : Fin r → Fin 3 → ℝ) (cL : L.InternalChord) :
    concatRevParamEquiv L R σ ((p_L, p_R), k_ext)
      (concatRevChordEquiv L R σ (Sum.inl (Sum.inl cL))) = p_L cL := by
  unfold concatRevParamEquiv
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

@[simp]
lemma concatRevParamEquiv_apply_inl_inr {j k r : ℕ}
    (L : PartialPairing j r) (R : PartialPairing k r) (σ : Equiv.Perm (Fin r))
    (p_L : L.InternalChord → Fin 3 → ℝ) (p_R : R.InternalChord → Fin 3 → ℝ)
    (k_ext : Fin r → Fin 3 → ℝ) (cR : R.InternalChord) :
    concatRevParamEquiv L R σ ((p_L, p_R), k_ext)
      (concatRevChordEquiv L R σ (Sum.inl (Sum.inr cR))) = p_R cR := by
  unfold concatRevParamEquiv
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

@[simp]
lemma concatRevParamEquiv_apply_inr {j k r : ℕ}
    (L : PartialPairing j r) (R : PartialPairing k r) (σ : Equiv.Perm (Fin r))
    (p_L : L.InternalChord → Fin 3 → ℝ) (p_R : R.InternalChord → Fin 3 → ℝ)
    (k_ext : Fin r → Fin 3 → ℝ) (a : Fin r) :
    concatRevParamEquiv L R σ ((p_L, p_R), k_ext)
      (concatRevChordEquiv L R σ (Sum.inr a)) = k_ext a := by
  unfold concatRevParamEquiv
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

lemma concatRev_momentum_left {j k r : ℕ} (m : ℝ)
    (L : PartialPairing j r) (R : PartialPairing k r) (σ : Equiv.Perm (Fin r))
    (p_L : L.InternalChord → Fin 3 → ℝ) (p_R : R.InternalChord → Fin 3 → ℝ)
    (k_ext : Fin r → Fin 3 → ℝ) :
    (fun i : Fin j =>
      -(concatRev L R σ).momentum m (concatRevParamEquiv L R σ ((p_L, p_R), k_ext))
        (Fin.castAdd k (Fin.rev i))) =
      L.partialMomentum m p_L k_ext := by
  funext i
  rcases L.partialSlotEquiv.surjective i with ⟨a | ⟨cL, s⟩, rfl⟩
  · have hslot : L.partialSlotEquiv (Sum.inl a) = L.unpaired a := rfl
    rw [hslot, L.partialMomentum_unpaired]
    have hc : Fin.castAdd k (Fin.rev (L.unpaired a)) =
        (concatRevChordEquiv L R σ (Sum.inr a)).1 := rfl
    rw [hc, ChordPairing.momentum_apply_fst, concatRevParamEquiv_apply_inr]
  · have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs with rfl | rfl
    · have hslot : L.partialSlotEquiv (Sum.inr (cL, 0)) = cL.1 := rfl
      rw [hslot, L.partialMomentum_fst]
      have hmate : (concatRev L R σ).mate
          (concatRevChordEquiv L R σ (Sum.inl (Sum.inl cL))).1 =
          Fin.castAdd k (Fin.rev cL.1) := by
        change (concatRev L R σ).mate (concatSlotEquiv j k (Sum.inl (L.mate cL.1))) =
          concatSlotEquiv j k (Sum.inl cL.1)
        rw [concatRev_mate_slot]
        dsimp [concatSumFun]
        rw [dite_eq_right (L.mate_mate_ne_of_internalChord cL), L.mate_mate]
      rw [← hmate, ChordPairing.momentum_apply_mate, concatRevParamEquiv_apply_inl_inl, neg_neg]
    · have hslot : L.partialSlotEquiv (Sum.inr (cL, 1)) = L.mate cL.1 := rfl
      rw [hslot, L.partialMomentum_mate]
      have hc : Fin.castAdd k (Fin.rev (L.mate cL.1)) =
          (concatRevChordEquiv L R σ (Sum.inl (Sum.inl cL))).1 := rfl
      rw [hc, ChordPairing.momentum_apply_fst, concatRevParamEquiv_apply_inl_inl]

lemma concatRev_momentum_right {j k r : ℕ} (m : ℝ)
    (L : PartialPairing j r) (R : PartialPairing k r) (σ : Equiv.Perm (Fin r))
    (p_L : L.InternalChord → Fin 3 → ℝ) (p_R : R.InternalChord → Fin 3 → ℝ)
    (k_ext : Fin r → Fin 3 → ℝ) :
    (fun t : Fin k =>
      (concatRev L R σ).momentum m (concatRevParamEquiv L R σ ((p_L, p_R), k_ext))
        (Fin.natAdd j t)) =
      R.partialMomentum m p_R (k_ext ∘ σ.symm) := by
  funext t
  rcases R.partialSlotEquiv.surjective t with ⟨b | ⟨cR, s⟩, rfl⟩
  · have hslot : R.partialSlotEquiv (Sum.inl b) = R.unpaired b := rfl
    rw [hslot, R.partialMomentum_unpaired]
    have hmate : (concatRev L R σ).mate
        (concatRevChordEquiv L R σ (Sum.inr (σ.symm b))).1 =
        Fin.natAdd j (R.unpaired b) := by
      change (concatRev L R σ).mate (concatSlotEquiv j k (Sum.inl (L.unpaired (σ.symm b)))) =
        concatSlotEquiv j k (Sum.inr (R.unpaired b))
      rw [concatRev_mate_slot]
      dsimp [concatSumFun]
      rw [dite_eq_left (L.mate_unpaired _), L.unpairedIdx_unpaired, σ.apply_symm_apply]
    rw [← hmate, ChordPairing.momentum_apply_mate, concatRevParamEquiv_apply_inr]
    rfl
  · have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs with rfl | rfl
    · have hslot : R.partialSlotEquiv (Sum.inr (cR, 0)) = cR.1 := rfl
      rw [hslot, R.partialMomentum_fst]
      have hc : Fin.natAdd j cR.1 =
          (concatRevChordEquiv L R σ (Sum.inl (Sum.inr cR))).1 := rfl
      rw [hc, ChordPairing.momentum_apply_fst, concatRevParamEquiv_apply_inl_inr]
    · have hslot : R.partialSlotEquiv (Sum.inr (cR, 1)) = R.mate cR.1 := rfl
      rw [hslot, R.partialMomentum_mate]
      have hmate : (concatRev L R σ).mate
          (concatRevChordEquiv L R σ (Sum.inl (Sum.inr cR))).1 =
          Fin.natAdd j (R.mate cR.1) := by
        change (concatRev L R σ).mate (concatSlotEquiv j k (Sum.inr cR.1)) =
          concatSlotEquiv j k (Sum.inr (R.mate cR.1))
        rw [concatRev_mate_slot]
        dsimp [concatSumFun]
        rw [dite_eq_right (R.mate_ne_self_of_internalChord cR)]
      rw [← hmate, ChordPairing.momentum_apply_mate, concatRevParamEquiv_apply_inl_inr]

lemma wickChordWeight_concatRev_aux {ι : Type*} {j k r : ℕ} (m : ℝ)
    (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ)
    (L : PartialPairing j r) (R : PartialPairing k r) (σ : Equiv.Perm (Fin r))
    (β : Fin j → ι) (α' : Fin k → ι)
    (p : (concatRev L R σ).Chord → Fin 3 → ℝ) :
    wickChordWeight m C (concatRev L R σ) (Fin.append (β ∘ Fin.rev) α') p =
      (∏ cL : L.InternalChord,
        massShellWeight m C (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev)
          (p (concatRevChordEquiv L R σ (Sum.inl (Sum.inl cL))))) *
      (∏ cR : R.InternalChord,
        massShellWeight m C ![α' cR.1, α' (R.mate cR.1)]
          (p (concatRevChordEquiv L R σ (Sum.inl (Sum.inr cR))))) *
      (∏ a : Fin r,
        massShellWeight m C ![β (L.unpaired a), α' (R.unpaired (σ a))]
          (p (concatRevChordEquiv L R σ (Sum.inr a)))) := by
  have h_inl : ∀ i : Fin j,
      Fin.append (β ∘ Fin.rev) α' (concatSlotEquiv j k (Sum.inl i)) = β i := by
    intro i
    change Fin.append (β ∘ Fin.rev) α' (Fin.castAdd k (Fin.rev i)) = β i
    rw [Fin.append_left]
    simp [Fin.rev_rev]
  have h_inr : ∀ t : Fin k,
      Fin.append (β ∘ Fin.rev) α' (concatSlotEquiv j k (Sum.inr t)) = α' t := by
    intro t
    change Fin.append (β ∘ Fin.rev) α' (Fin.natAdd j t) = α' t
    rw [Fin.append_right]
  unfold wickChordWeight
  rw [← (concatRevChordEquiv L R σ).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Finset.prod_congr rfl (fun cL _ => ?_)
    have hc1 : (concatRevChordEquiv L R σ (Sum.inl (Sum.inl cL))).1 =
        concatSlotEquiv j k (Sum.inl (L.mate cL.1)) := rfl
    have hcm : (concatRev L R σ).mate (concatRevChordEquiv L R σ (Sum.inl (Sum.inl cL))).1 =
        concatSlotEquiv j k (Sum.inl cL.1) := by
      rw [hc1, concatRev_mate_slot]
      dsimp [concatSumFun]
      rw [dite_eq_right (L.mate_mate_ne_of_internalChord cL), L.mate_mate]
    have h_vec :
        ![Fin.append (β ∘ Fin.rev) α' (concatRevChordEquiv L R σ (Sum.inl (Sum.inl cL))).1,
          Fin.append (β ∘ Fin.rev) α'
            ((concatRev L R σ).mate (concatRevChordEquiv L R σ (Sum.inl (Sum.inl cL))).1)] =
        ![β cL.1, β (L.mate cL.1)] ∘ Fin.rev := by
      rw [hcm, hc1, h_inl, h_inl]
      ext s
      fin_cases s <;> rfl
    rw [h_vec]
  · refine Finset.prod_congr rfl (fun cR _ => ?_)
    have hc1 : (concatRevChordEquiv L R σ (Sum.inl (Sum.inr cR))).1 =
        concatSlotEquiv j k (Sum.inr cR.1) := rfl
    have hcm : (concatRev L R σ).mate (concatRevChordEquiv L R σ (Sum.inl (Sum.inr cR))).1 =
        concatSlotEquiv j k (Sum.inr (R.mate cR.1)) := by
      rw [hc1, concatRev_mate_slot]
      dsimp [concatSumFun]
      rw [dite_eq_right (R.mate_ne_self_of_internalChord cR)]
    rw [hcm, hc1, h_inr, h_inr]
  · refine Finset.prod_congr rfl (fun a _ => ?_)
    have hc1 : (concatRevChordEquiv L R σ (Sum.inr a)).1 =
        concatSlotEquiv j k (Sum.inl (L.unpaired a)) := rfl
    have hcm : (concatRev L R σ).mate (concatRevChordEquiv L R σ (Sum.inr a)).1 =
        concatSlotEquiv j k (Sum.inr (R.unpaired (σ a))) := by
      rw [hc1, concatRev_mate_slot]
      dsimp [concatSumFun]
      rw [dite_eq_left (L.mate_unpaired a), L.unpairedIdx_unpaired]
    rw [hcm, hc1, h_inl, h_inr]

lemma wickChordWeight_concatRev {ι : Type*} {j k r : ℕ} (m : ℝ)
    (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ)
    (L : PartialPairing j r) (R : PartialPairing k r) (σ : Equiv.Perm (Fin r))
    (β : Fin j → ι) (α' : Fin k → ι)
    (p_L : L.InternalChord → Fin 3 → ℝ) (p_R : R.InternalChord → Fin 3 → ℝ)
    (k_ext : Fin r → Fin 3 → ℝ) :
    wickChordWeight m C (concatRev L R σ) (Fin.append (β ∘ Fin.rev) α')
        (concatRevParamEquiv L R σ ((p_L, p_R), k_ext)) =
      (∏ cL : L.InternalChord,
        massShellWeight m C (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev) (p_L cL)) *
      (∏ cR : R.InternalChord,
        massShellWeight m C ![α' cR.1, α' (R.mate cR.1)] (p_R cR)) *
      (∏ a : Fin r,
        massShellWeight m C ![β (L.unpaired a), α' (R.unpaired (σ a))] (k_ext a)) := by
  rw [wickChordWeight_concatRev_aux]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Finset.prod_congr rfl (fun cL _ => ?_)
    rw [concatRevParamEquiv_apply_inl_inl]
  · refine Finset.prod_congr rfl (fun cR _ => ?_)
    rw [concatRevParamEquiv_apply_inl_inr]
  · refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [concatRevParamEquiv_apply_inr]

end PartialPairing

structure PartialMomentumBound (m : ℝ) (j : ℕ) (φ : (Fin j → Fin 4 → ℝ) → ℂ) : Prop where
  measurable_φ : Measurable φ
  bound : ∀ (r : ℕ) (L : PartialPairing j r),
    ∃ (K : ℝ) (u : L.InternalChord → (Fin 3 → ℝ) → ℝ) (v : Fin r → (Fin 3 → ℝ) → ℝ),
      0 ≤ K ∧
      (∀ c, Integrable (u c) volume) ∧
      (∀ a, Measurable (v a)) ∧
      (∀ a, Integrable (fun q => (v a q) ^ 2) volume) ∧
      (∀ c q, 0 ≤ u c q) ∧
      (∀ a q, 0 ≤ v a q) ∧
      ∀ (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ),
        ‖φ (L.partialMomentum m p_int k_ext)‖ ≤
          K * (∏ c, u c (p_int c)) * (∏ a, v a (k_ext a))

noncomputable def fockPartialIntWeight {ι : Type*} (m : ℝ)
    (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ) {j r : ℕ} (α : Fin j → ι)
    (L : PartialPairing j r) (p_int : L.InternalChord → Fin 3 → ℝ) : ℂ :=
  ∏ c : L.InternalChord, massShellWeight m C ![α c.1, α (L.mate c.1)] (p_int c)

lemma measurable_fockPartialIntWeight {ι : Type*} {m : ℝ}
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    {j r : ℕ} (α : Fin j → ι) (L : PartialPairing j r) :
    Measurable (fockPartialIntWeight m C α L) :=
  Finset.measurable_prod Finset.univ (fun c _ =>
    (measurable_massShellWeight hC ![α c.1, α (L.mate c.1)]).comp (measurable_pi_apply c))

lemma exists_norm_fockPartialIntWeight_le {ι : Type*} {m : ℝ}
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    {j r : ℕ} (α : Fin j → ι) (L : PartialPairing j r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p_int : L.InternalChord → Fin 3 → ℝ,
      ‖fockPartialIntWeight m C α L p_int‖ ≤ B := by
  let Bc : L.InternalChord → ℝ := fun c => Classical.choose (hC.2 ![α c.1, α (L.mate c.1)])
  have hBc : ∀ c : L.InternalChord,
      0 ≤ Bc c ∧ ∀ q : Fin 3 → ℝ, ‖massShellWeight m C ![α c.1, α (L.mate c.1)] q‖ ≤ Bc c :=
    fun c => Classical.choose_spec (hC.2 ![α c.1, α (L.mate c.1)])
  refine ⟨∏ c : L.InternalChord, Bc c, Finset.prod_nonneg (fun c _ => (hBc c).1), fun p_int => ?_⟩
  unfold fockPartialIntWeight
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun c _ => (hBc c).2 (p_int c))

lemma integrable_fockPartialIntegrand {ι : Type*} {m : ℝ}
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    {j r : ℕ} (α : Fin j → ι) {φ : (Fin j → Fin 4 → ℝ) → ℂ}
    (hφ : PartialMomentumBound m j φ) (L : PartialPairing j r)
    (k_ext : Fin r → Fin 3 → ℝ) :
    Integrable (fun p_int : L.InternalChord → Fin 3 → ℝ =>
      fockPartialIntWeight m C α L p_int * φ (L.partialMomentum m p_int k_ext)) volume := by
  rcases exists_norm_fockPartialIntWeight_le hC α L with ⟨B, hB_nn, hB⟩
  rcases hφ.bound r L with ⟨K, u, v, hK_nn, hu_int, _, _, _, hv_nn, hbound⟩
  let Cv : ℝ := B * K * ∏ a : Fin r, v a (k_ext a)
  have h_dom : Integrable
      (fun p_int : L.InternalChord → Fin 3 → ℝ => Cv * ∏ c : L.InternalChord, u c (p_int c))
      volume :=
    (Integrable.fintype_prod (f := u) hu_int).const_mul Cv
  have h_meas_pm : Measurable (fun p_int : L.InternalChord → Fin 3 → ℝ =>
      L.partialMomentum m p_int k_ext) :=
    (L.continuous_partialMomentum_uncurry m |>.comp
      (continuous_id.prodMk continuous_const)).measurable
  have h_meas : Measurable (fun p_int : L.InternalChord → Fin 3 → ℝ =>
      fockPartialIntWeight m C α L p_int * φ (L.partialMomentum m p_int k_ext)) :=
    (measurable_fockPartialIntWeight hC α L).mul (hφ.measurable_φ.comp h_meas_pm)
  refine h_dom.mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall (fun p_int => ?_))
  rw [norm_mul]
  calc ‖fockPartialIntWeight m C α L p_int‖ * ‖φ (L.partialMomentum m p_int k_ext)‖
      ≤ B * (K * (∏ c, u c (p_int c)) * (∏ a, v a (k_ext a))) :=
        mul_le_mul (hB p_int) (hbound p_int k_ext) (norm_nonneg _) hB_nn
    _ = Cv * ∏ c, u c (p_int c) := by dsimp [Cv]; ring

lemma norm_eta_pow {η : ℂ} (hη : η = 1 ∨ η = -1) (n : ℕ) : ‖η ^ n‖ = 1 := by
  rcases hη with rfl | rfl <;> simp

noncomputable def fockPartialTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) {j r : ℕ} (α : Fin j → ι)
    (φ : (Fin j → Fin 4 → ℝ) → ℂ) (L : PartialPairing j r)
    (x : FockSectorDom M_mode.ν r) : ℂ :=
  η ^ L.partialCross *
    (∏ a : Fin r, M_mode.w (x.2 a) (x.1 a) (α (L.unpaired a))) *
    ∫ p_int : L.InternalChord → Fin 3 → ℝ,
      fockPartialIntWeight m C α L p_int * φ (L.partialMomentum m p_int x.1)

lemma measurable_fockPartialTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {j r : ℕ} (α : Fin j → ι) {φ : (Fin j → Fin 4 → ℝ) → ℂ}
    (hφ : PartialMomentumBound m j φ) (L : PartialPairing j r) :
    Measurable (fockPartialTerm M_mode α φ L) := by
  have h_w : Measurable (fun x : FockSectorDom M_mode.ν r =>
      ∏ a : Fin r, M_mode.w (x.2 a) (x.1 a) (α (L.unpaired a))) := by
    refine Finset.measurable_prod Finset.univ (fun a _ => ?_)
    have h_sum : ∀ x : FockSectorDom M_mode.ν r,
        M_mode.w (x.2 a) (x.1 a) (α (L.unpaired a)) =
          ∑ s : Fin M_mode.ν,
            (if x.2 a = s then (1 : ℂ) else 0) * M_mode.w s (x.1 a) (α (L.unpaired a)) := by
      intro x
      simp
    simp_rw [h_sum]
    refine Finset.measurable_sum Finset.univ (fun s _ => ?_)
    have h_ind : Measurable (fun x : FockSectorDom M_mode.ν r =>
        if x.2 a = s then (1 : ℂ) else 0) :=
      Measurable.ite
        ((measurableSet_singleton s).preimage ((measurable_pi_apply a).comp measurable_snd))
        measurable_const measurable_const
    exact h_ind.mul
      ((M_mode.measurable_w s (α (L.unpaired a))).comp
        ((measurable_pi_apply a).comp measurable_fst))
  have h_joint : Measurable
      (fun pk : (L.InternalChord → Fin 3 → ℝ) × (Fin r → Fin 3 → ℝ) =>
        fockPartialIntWeight m C α L pk.1 * φ (L.partialMomentum m pk.1 pk.2)) :=
    ((measurable_fockPartialIntWeight hC α L).comp measurable_fst).mul
      (hφ.measurable_φ.comp (L.measurable_partialMomentum_uncurry m))
  have h_int : Measurable (fun k_ext : Fin r → Fin 3 → ℝ =>
      ∫ p_int : L.InternalChord → Fin 3 → ℝ,
        fockPartialIntWeight m C α L p_int * φ (L.partialMomentum m p_int k_ext)) :=
    (h_joint.stronglyMeasurable.integral_prod_left' (μ := volume)).measurable
  exact (measurable_const.mul h_w).mul (h_int.comp measurable_fst)

lemma memLp_fockPartialTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {j r : ℕ} (α : Fin j → ι) {φ : (Fin j → Fin 4 → ℝ) → ℂ}
    (hφ : PartialMomentumBound m j φ) (L : PartialPairing j r) :
    MemLp (fockPartialTerm M_mode α φ L) 2 (fockSectorMeasure M_mode.ν r) := by
  have hm := measurable_fockPartialTerm M_mode hC α hφ L
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  rcases exists_norm_fockPartialIntWeight_le hC α L with ⟨B, hB_nn, hB⟩
  rcases hφ.bound r L with ⟨K, u, v, hK_nn, hu_int, _, hv_sq_int, hu_nn, hv_nn, hbound⟩
  let Iu : ℝ := ∫ p_int : L.InternalChord → Fin 3 → ℝ, ∏ c, u c (p_int c)
  have hIu_nn : 0 ≤ Iu :=
    integral_nonneg (fun p_int => Finset.prod_nonneg (fun c _ => hu_nn c (p_int c)))
  let CL : ℝ := M_mode.M ^ r * (B * K * Iu)
  have hCL_nn : 0 ≤ CL :=
    mul_nonneg (pow_nonneg M_mode.hM r) (mul_nonneg (mul_nonneg hB_nn hK_nn) hIu_nn)
  have h_pt : ∀ x : FockSectorDom M_mode.ν r,
      ‖fockPartialTerm M_mode α φ L x‖ ≤ CL * ∏ a : Fin r, v a (x.1 a) := by
    intro x
    unfold fockPartialTerm
    rw [norm_mul, norm_mul, norm_eta_pow M_mode.hη, one_mul, norm_prod]
    have hw_le : (∏ a : Fin r, ‖M_mode.w (x.2 a) (x.1 a) (α (L.unpaired a))‖) ≤ M_mode.M ^ r := by
      calc (∏ a : Fin r, ‖M_mode.w (x.2 a) (x.1 a) (α (L.unpaired a))‖)
          ≤ ∏ _a : Fin r, M_mode.M :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              (fun a _ => M_mode.norm_w_le _ _ _)
        _ = M_mode.M ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hint_le :
        ‖∫ p_int : L.InternalChord → Fin 3 → ℝ,
          fockPartialIntWeight m C α L p_int * φ (L.partialMomentum m p_int x.1)‖ ≤
          (B * K * Iu) * ∏ a : Fin r, v a (x.1 a) := by
      have h_dom_int : Integrable (fun p_int : L.InternalChord → Fin 3 → ℝ =>
          (B * K * ∏ a : Fin r, v a (x.1 a)) * ∏ c, u c (p_int c)) volume :=
        (Integrable.fintype_prod (f := u) hu_int).const_mul _
      calc ‖∫ p_int : L.InternalChord → Fin 3 → ℝ,
            fockPartialIntWeight m C α L p_int * φ (L.partialMomentum m p_int x.1)‖
          ≤ ∫ p_int : L.InternalChord → Fin 3 → ℝ,
              ‖fockPartialIntWeight m C α L p_int * φ (L.partialMomentum m p_int x.1)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ p_int : L.InternalChord → Fin 3 → ℝ,
              (B * K * ∏ a : Fin r, v a (x.1 a)) * ∏ c, u c (p_int c) := by
            refine integral_mono_of_nonneg
              (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) h_dom_int
              (Filter.Eventually.of_forall (fun p_int => ?_))
            dsimp only
            rw [norm_mul]
            calc ‖fockPartialIntWeight m C α L p_int‖ * ‖φ (L.partialMomentum m p_int x.1)‖
                ≤ B * (K * (∏ c, u c (p_int c)) * (∏ a, v a (x.1 a))) :=
                  mul_le_mul (hB p_int) (hbound p_int x.1) (norm_nonneg _) hB_nn
              _ = (B * K * ∏ a : Fin r, v a (x.1 a)) * ∏ c, u c (p_int c) := by ring
        _ = (B * K * ∏ a : Fin r, v a (x.1 a)) * Iu := integral_const_mul _ _
        _ = (B * K * Iu) * ∏ a : Fin r, v a (x.1 a) := by ring
    calc (∏ a : Fin r, ‖M_mode.w (x.2 a) (x.1 a) (α (L.unpaired a))‖) *
          ‖∫ p_int : L.InternalChord → Fin 3 → ℝ,
            fockPartialIntWeight m C α L p_int * φ (L.partialMomentum m p_int x.1)‖
        ≤ M_mode.M ^ r * ((B * K * Iu) * ∏ a : Fin r, v a (x.1 a)) :=
          mul_le_mul hw_le hint_le (norm_nonneg _) (pow_nonneg M_mode.hM r)
      _ = CL * ∏ a : Fin r, v a (x.1 a) := by dsimp [CL]; ring
  have h_dom_k : Integrable
      (fun k_ext : Fin r → Fin 3 → ℝ => CL ^ 2 * ∏ a : Fin r, (v a (k_ext a)) ^ 2) volume :=
    (Integrable.fintype_prod (f := fun a q => (v a q) ^ 2) hv_sq_int).const_mul (CL ^ 2)
  have h_dom : Integrable
      (fun x : FockSectorDom M_mode.ν r =>
        (CL ^ 2 * ∏ a : Fin r, (v a (x.1 a)) ^ 2) * (1 : ℝ))
      (fockSectorMeasure M_mode.ν r) :=
    h_dom_k.mul_prod (integrable_const (1 : ℝ))
  refine h_dom.mono' ((hm.norm).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_one, Finset.prod_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h_pt x) 2

noncomputable def fockRawSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) {j : ℕ} (r : ℕ) (α : Fin j → ι)
    (φ : (Fin j → Fin 4 → ℝ) → ℂ) (x : FockSectorDom M_mode.ν r) : ℂ :=
  ∑ L : PartialPairing j r, fockPartialTerm M_mode α φ L x

lemma measurable_fockRawSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {j : ℕ} (r : ℕ) (α : Fin j → ι) {φ : (Fin j → Fin 4 → ℝ) → ℂ}
    (hφ : PartialMomentumBound m j φ) :
    Measurable (fockRawSector M_mode r α φ) :=
  Finset.measurable_sum Finset.univ (fun L _ => measurable_fockPartialTerm M_mode hC α hφ L)

lemma memLp_fockRawSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {j : ℕ} (r : ℕ) (α : Fin j → ι) {φ : (Fin j → Fin 4 → ℝ) → ℂ}
    (hφ : PartialMomentumBound m j φ) :
    MemLp (fockRawSector M_mode r α φ) 2 (fockSectorMeasure M_mode.ν r) :=
  memLp_finsetSum Finset.univ (fun L _ => memLp_fockPartialTerm M_mode hC α hφ L)

noncomputable def fockMomentumVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (j : ℕ) (α : Fin j → ι) (φ : (Fin j → Fin 4 → ℝ) → ℂ)
    (hφ : PartialMomentumBound m j φ) : FockHilbert M_mode.ν :=
  ∑ r ∈ Finset.range (j + 1),
    liftSectorToFock M_mode.ν r
      (symmSector M_mode.ν r η (fockRawSector M_mode r α φ))
      (measurable_symmSector η (measurable_fockRawSector M_mode hC r α hφ))
      (memLp_symmSector η (memLp_fockRawSector M_mode hC r α hφ))

lemma star_massShellWeight_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} (S : StarStructure R_rep) (m : ℝ)
    (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (α₀ α₁ : ι) (q : Fin 3 → ℝ) :
    star (massShellWeight m C ![α₀, α₁] q) =
      ∑ γ : Fin 2 → ι, (S.C α₀ (γ 0) * S.C α₁ (γ 1)) *
        massShellWeight m C (γ ∘ Fin.rev) q := by
  unfold massShellWeight
  rw [Complex.star_def, map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal,
    ← Complex.star_def, hC_herm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma integrable_mul_of_sq {u v : (Fin 3 → ℝ) → ℝ}
    (hu_meas : AEStronglyMeasurable u volume) (hv_meas : AEStronglyMeasurable v volume)
    (hu_sq : Integrable (fun q => (u q) ^ 2) volume)
    (hv_sq : Integrable (fun q => (v q) ^ 2) volume) :
    Integrable (fun q : Fin 3 → ℝ => u q * v q) volume := by
  have h_dom : Integrable (fun q : Fin 3 → ℝ => ((u q) ^ 2 + (v q) ^ 2) / 2) volume :=
    (hu_sq.add hv_sq).div_const 2
  refine h_dom.mono' (hu_meas.mul hv_meas) (Filter.Eventually.of_forall (fun q => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have h_amgm : 2 * (|u q| * |v q|) ≤ |u q| ^ 2 + |v q| ^ 2 := by
    nlinarith [sq_nonneg (|u q| - |v q|)]
  rw [sq_abs, sq_abs] at h_amgm
  linarith

theorem inner_fockPartialTerm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    {j k r : ℕ} (α : Fin j → ι) (α' : Fin k → ι)
    {φ₁ : (Fin j → Fin 4 → ℝ) → ℂ} {φ₂ : (Fin k → Fin 4 → ℝ) → ℂ}
    (hφ₁ : PartialMomentumBound m j φ₁) (hφ₂ : PartialMomentumBound m k φ₂)
    (L : PartialPairing j r) (R : PartialPairing k r) (σ : Equiv.Perm (Fin r)) :
    η ^ permInversions σ *
      (∫ x : FockSectorDom M_mode.ν r,
        star (fockPartialTerm M_mode α φ₁ L x) *
          fockPartialTerm M_mode α' φ₂ R (x.1 ∘ σ.symm, x.2 ∘ σ.symm)
        ∂(fockSectorMeasure M_mode.ν r)) =
    ∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
      ((η ^ (PartialPairing.concatRev L R σ).cross) *
        ∫ p : (PartialPairing.concatRev L R σ).Chord → Fin 3 → ℝ,
          wickChordWeight m C (PartialPairing.concatRev L R σ) (Fin.append (β ∘ Fin.rev) α') p *
            (star (φ₁ (fun i =>
                -(PartialPairing.concatRev L R σ).momentum m p (Fin.castAdd k (Fin.rev i)))) *
              φ₂ (fun t =>
                (PartialPairing.concatRev L R σ).momentum m p (Fin.natAdd j t)))) := by
  let P := PartialPairing.concatRev L R σ
  have hm1 := memLp_fockPartialTerm M_mode hC α hφ₁ L
  have hm2 := (memLp_fockPartialTerm M_mode hC α' hφ₂ R).comp_measurePreserving
    (measurePreserving_fockSectorPermEquiv M_mode.ν r σ.symm)
  have h_x_int : Integrable
      (fun x : FockSectorDom M_mode.ν r =>
        star (fockPartialTerm M_mode α φ₁ L x) *
          fockPartialTerm M_mode α' φ₂ R (x.1 ∘ σ.symm, x.2 ∘ σ.symm))
      (fockSectorMeasure M_mode.ν r) := by
    have hi := L2.integrable_inner (𝕜 := ℂ) (hm1.toLp _) (hm2.toLp _)
    refine hi.congr ?_
    filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply, hx1, hx2]
    simp [mul_comm]
  unfold fockSectorMeasure at h_x_int ⊢
  rw [integral_prod _ h_x_int]
  simp_rw [integral_count]
  let IL : (Fin r → Fin 3 → ℝ) → ℂ := fun k_ext =>
    ∫ p_L : L.InternalChord → Fin 3 → ℝ,
      fockPartialIntWeight m C α L p_L * φ₁ (L.partialMomentum m p_L k_ext)
  let IR : (Fin r → Fin 3 → ℝ) → ℂ := fun k_ext =>
    ∫ p_R : R.InternalChord → Fin 3 → ℝ,
      fockPartialIntWeight m C α' R p_R * φ₂ (R.partialMomentum m p_R (k_ext ∘ σ.symm))
  have h_spin_sum : ∀ k_ext : Fin r → Fin 3 → ℝ,
      (∑ s : Fin r → Fin M_mode.ν,
        star (fockPartialTerm M_mode α φ₁ L (k_ext, s)) *
          fockPartialTerm M_mode α' φ₂ R (k_ext ∘ σ.symm, s ∘ σ.symm)) =
      (η ^ L.partialCross * η ^ R.partialCross) *
        (∏ a : Fin r,
          ∑ δ_a : ι, S.C (α (L.unpaired a)) δ_a *
            massShellWeight m C ![δ_a, α' (R.unpaired (σ a))] (k_ext a)) *
        (star (IL k_ext) * IR k_ext) := by
    intro k_ext
    have h_term : ∀ s : Fin r → Fin M_mode.ν,
        star (fockPartialTerm M_mode α φ₁ L (k_ext, s)) *
          fockPartialTerm M_mode α' φ₂ R (k_ext ∘ σ.symm, s ∘ σ.symm) =
        ((η ^ L.partialCross * η ^ R.partialCross) * (star (IL k_ext) * IR k_ext)) *
          ∏ a : Fin r,
            star (M_mode.w (s a) (k_ext a) (α (L.unpaired a))) *
              M_mode.w (s a) (k_ext a) (α' (R.unpaired (σ a))) := by
      intro s
      unfold fockPartialTerm
      change star (η ^ L.partialCross *
          (∏ a : Fin r, M_mode.w (s a) (k_ext a) (α (L.unpaired a))) * IL k_ext) *
        (η ^ R.partialCross *
          (∏ b : Fin r, M_mode.w (s (σ.symm b)) (k_ext (σ.symm b)) (α' (R.unpaired b))) *
          IR k_ext) = _
      have h_reidx :
          (∏ b : Fin r, M_mode.w (s (σ.symm b)) (k_ext (σ.symm b)) (α' (R.unpaired b))) =
          ∏ a : Fin r, M_mode.w (s a) (k_ext a) (α' (R.unpaired (σ a))) := by
        rw [← Equiv.prod_comp σ]
        simp
      rw [h_reidx, star_mul', star_mul', star_eta_pow M_mode.hη, star_prod]
      have h_pmul :
          (∏ a : Fin r, star (M_mode.w (s a) (k_ext a) (α (L.unpaired a)))) *
            (∏ a : Fin r, M_mode.w (s a) (k_ext a) (α' (R.unpaired (σ a)))) =
          ∏ a : Fin r,
            star (M_mode.w (s a) (k_ext a) (α (L.unpaired a))) *
              M_mode.w (s a) (k_ext a) (α' (R.unpaired (σ a))) :=
        Finset.prod_mul_distrib.symm
      calc η ^ L.partialCross *
            (∏ x : Fin r, star (M_mode.w (s x) (k_ext x) (α (L.unpaired x)))) *
            star (IL k_ext) *
            (η ^ R.partialCross *
              (∏ a : Fin r, M_mode.w (s a) (k_ext a) (α' (R.unpaired (σ a)))) * IR k_ext)
          = ((η ^ L.partialCross * η ^ R.partialCross) * (star (IL k_ext) * IR k_ext)) *
              ((∏ a : Fin r, star (M_mode.w (s a) (k_ext a) (α (L.unpaired a)))) *
                (∏ a : Fin r, M_mode.w (s a) (k_ext a) (α' (R.unpaired (σ a))))) := by ring
        _ = _ := by rw [h_pmul]
    simp_rw [h_term]
    have h_ps :
        (∑ s : Fin r → Fin M_mode.ν,
          ∏ a : Fin r,
            star (M_mode.w (s a) (k_ext a) (α (L.unpaired a))) *
              M_mode.w (s a) (k_ext a) (α' (R.unpaired (σ a)))) =
        ∏ a : Fin r, ∑ s_a : Fin M_mode.ν,
          star (M_mode.w s_a (k_ext a) (α (L.unpaired a))) *
            M_mode.w s_a (k_ext a) (α' (R.unpaired (σ a))) :=
      (Fintype.prod_sum (fun (a : Fin r) (s_a : Fin M_mode.ν) =>
        star (M_mode.w s_a (k_ext a) (α (L.unpaired a))) *
          M_mode.w s_a (k_ext a) (α' (R.unpaired (σ a))))).symm
    have h_fw :
        (∏ a : Fin r, ∑ s_a : Fin M_mode.ν,
          star (M_mode.w s_a (k_ext a) (α (L.unpaired a))) *
            M_mode.w s_a (k_ext a) (α' (R.unpaired (σ a)))) =
        ∏ a : Fin r, ∑ δ_a : ι, S.C (α (L.unpaired a)) δ_a *
          massShellWeight m C ![δ_a, α' (R.unpaired (σ a))] (k_ext a) :=
      Finset.prod_congr rfl (fun a _ => (M_mode.factor_weight _ _ _).symm)
    rw [← Finset.mul_sum, h_ps, h_fw]
    ring
  simp_rw [h_spin_sum]
  have h_joint_int : ∀ β : Fin j → ι,
      Integrable
        (fun q : ((L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ)) ×
            (Fin r → Fin 3 → ℝ) =>
          wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α')
              (PartialPairing.concatRevParamEquiv L R σ q) *
            (star (φ₁ (L.partialMomentum m q.1.1 q.2)) *
              φ₂ (R.partialMomentum m q.1.2 (q.2 ∘ σ.symm)))) volume := by
    intro β
    rcases exists_norm_wickChordWeight_le hC P (Fin.append (β ∘ Fin.rev) α') with ⟨Bw, hBw_nn, hBw⟩
    rcases hφ₁.bound r L with ⟨K₁, u₁, v₁, hK₁_nn, hu₁_int, hv₁_meas, hv₁_sq, hu₁_nn, hv₁_nn, hb₁⟩
    rcases hφ₂.bound r R with ⟨K₂, u₂, v₂, hK₂_nn, hu₂_int, hv₂_meas, hv₂_sq, _, hv₂_nn, hb₂⟩
    let C0 : ℝ := Bw * K₁ * K₂
    have hC0_nn : 0 ≤ C0 := mul_nonneg (mul_nonneg hBw_nn hK₁_nn) hK₂_nn
    have h_dom_L : Integrable
        (fun p_L : L.InternalChord → Fin 3 → ℝ => C0 * ∏ cL, u₁ cL (p_L cL)) volume :=
      (Integrable.fintype_prod (f := u₁) hu₁_int).const_mul C0
    have h_dom_R : Integrable
        (fun p_R : R.InternalChord → Fin 3 → ℝ => ∏ cR, u₂ cR (p_R cR)) volume :=
      Integrable.fintype_prod (f := u₂) hu₂_int
    have h_dom_k : Integrable
        (fun k_ext : Fin r → Fin 3 → ℝ => ∏ a : Fin r, (v₁ a (k_ext a) * v₂ (σ a) (k_ext a)))
        volume := by
      refine Integrable.fintype_prod (f := fun a q => v₁ a q * v₂ (σ a) q) (fun a => ?_)
      exact integrable_mul_of_sq (hv₁_meas a).aestronglyMeasurable
        (hv₂_meas (σ a)).aestronglyMeasurable (hv₁_sq a) (hv₂_sq (σ a))
    have h_dom : Integrable
        (fun q : ((L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ)) ×
            (Fin r → Fin 3 → ℝ) =>
          ((C0 * ∏ cL, u₁ cL (q.1.1 cL)) * (∏ cR, u₂ cR (q.1.2 cR))) *
            (∏ a : Fin r, (v₁ a (q.2 a) * v₂ (σ a) (q.2 a)))) volume :=
      (h_dom_L.mul_prod h_dom_R).mul_prod h_dom_k
    have h_meas_w : Measurable
        (fun q : ((L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ)) ×
            (Fin r → Fin 3 → ℝ) =>
          wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α')
            (PartialPairing.concatRevParamEquiv L R σ q)) :=
      (measurable_wickChordWeight hC P (Fin.append (β ∘ Fin.rev) α')).comp
        (PartialPairing.concatRevParamEquiv L R σ).measurable
    have h_meas_1 : Measurable
        (fun q : ((L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ)) ×
            (Fin r → Fin 3 → ℝ) =>
          star (φ₁ (L.partialMomentum m q.1.1 q.2))) :=
      continuous_star.measurable.comp <| hφ₁.measurable_φ.comp <|
        ((L.continuous_partialMomentum_uncurry m).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).measurable
    have h_cont_kσ : Continuous
        (fun q : ((L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ)) ×
            (Fin r → Fin 3 → ℝ) => q.2 ∘ σ.symm) :=
      continuous_pi (fun b => (continuous_apply (σ.symm b)).comp continuous_snd)
    have h_meas_2 : Measurable
        (fun q : ((L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ)) ×
            (Fin r → Fin 3 → ℝ) =>
          φ₂ (R.partialMomentum m q.1.2 (q.2 ∘ σ.symm))) :=
      hφ₂.measurable_φ.comp <|
        ((R.continuous_partialMomentum_uncurry m).comp
          ((continuous_snd.comp continuous_fst).prodMk h_cont_kσ)).measurable
    refine h_dom.mono' (h_meas_w.mul (h_meas_1.mul h_meas_2)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun q => ?_))
    rw [norm_mul, norm_mul, norm_star]
    have hv_reidx : (∏ b : Fin r, v₂ b (q.2 (σ.symm b))) = ∏ a : Fin r, v₂ (σ a) (q.2 a) := by
      rw [← Equiv.prod_comp σ]
      simp
    have h1 := hb₁ q.1.1 q.2
    have h2 := hb₂ q.1.2 (q.2 ∘ σ.symm)
    dsimp only [Function.comp_apply] at h2
    rw [hv_reidx] at h2
    have h12 : ‖φ₁ (L.partialMomentum m q.1.1 q.2)‖ *
        ‖φ₂ (R.partialMomentum m q.1.2 (q.2 ∘ σ.symm))‖ ≤
        (K₁ * (∏ cL, u₁ cL (q.1.1 cL)) * (∏ a, v₁ a (q.2 a))) *
          (K₂ * (∏ cR, u₂ cR (q.1.2 cR)) * (∏ a, v₂ (σ a) (q.2 a))) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by
        exact mul_nonneg (mul_nonneg hK₁_nn
          (Finset.prod_nonneg (fun c _ => hu₁_nn c (q.1.1 c))))
          (Finset.prod_nonneg (fun a _ => hv₁_nn a (q.2 a))))
    calc ‖wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α')
            (PartialPairing.concatRevParamEquiv L R σ q)‖ *
          (‖φ₁ (L.partialMomentum m q.1.1 q.2)‖ *
            ‖φ₂ (R.partialMomentum m q.1.2 (q.2 ∘ σ.symm))‖)
        ≤ Bw * ((K₁ * (∏ cL, u₁ cL (q.1.1 cL)) * (∏ a, v₁ a (q.2 a))) *
            (K₂ * (∏ cR, u₂ cR (q.1.2 cR)) * (∏ a, v₂ (σ a) (q.2 a)))) :=
          mul_le_mul (hBw _) h12 (by positivity) hBw_nn
      _ = ((C0 * ∏ cL, u₁ cL (q.1.1 cL)) * (∏ cR, u₂ cR (q.1.2 cR))) *
            ((∏ a : Fin r, v₁ a (q.2 a)) * (∏ a : Fin r, v₂ (σ a) (q.2 a))) := by
          dsimp [C0]; ring
      _ = ((C0 * ∏ cL, u₁ cL (q.1.1 cL)) * (∏ cR, u₂ cR (q.1.2 cR))) *
            (∏ a : Fin r, (v₁ a (q.2 a) * v₂ (σ a) (q.2 a))) := by
          rw [Finset.prod_mul_distrib]
  have h_k_eq : ∀ k_ext : Fin r → Fin 3 → ℝ,
      (η ^ L.partialCross * η ^ R.partialCross) *
        (∏ a : Fin r,
          ∑ δ_a : ι, S.C (α (L.unpaired a)) δ_a *
            massShellWeight m C ![δ_a, α' (R.unpaired (σ a))] (k_ext a)) *
        (star (IL k_ext) * IR k_ext) =
      ∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
        ((η ^ L.partialCross * η ^ R.partialCross) *
          ∫ pq : (L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ),
            wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α')
                (PartialPairing.concatRevParamEquiv L R σ (pq, k_ext)) *
              (star (φ₁ (L.partialMomentum m pq.1 k_ext)) *
                φ₂ (R.partialMomentum m pq.2 (k_ext ∘ σ.symm)))) := by
    intro k_ext
    have hIL_star : star (IL k_ext) =
        ∫ p_L : L.InternalChord → Fin 3 → ℝ,
          star (fockPartialIntWeight m C α L p_L) *
            star (φ₁ (L.partialMomentum m p_L k_ext)) := by
      dsimp only [IL]
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun p_L => ?_))
      simp
    rw [hIL_star]
    dsimp only [IR]
    rw [← integral_mul_const]
    simp_rw [← integral_const_mul]
    have h_pLR_int : Integrable
        (fun pq : (L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ) =>
          (η ^ L.partialCross * η ^ R.partialCross) *
            (∏ a : Fin r,
              ∑ δ_a : ι, S.C (α (L.unpaired a)) δ_a *
                massShellWeight m C ![δ_a, α' (R.unpaired (σ a))] (k_ext a)) *
            ((star (fockPartialIntWeight m C α L pq.1) *
                star (φ₁ (L.partialMomentum m pq.1 k_ext))) *
              (fockPartialIntWeight m C α' R pq.2 *
                φ₂ (R.partialMomentum m pq.2 (k_ext ∘ σ.symm))))) volume := by
      have hi0 := integrable_fockPartialIntegrand hC α hφ₁ L k_ext
      have hi1 : Integrable (fun p_L : L.InternalChord → Fin 3 → ℝ =>
          star (fockPartialIntWeight m C α L p_L * φ₁ (L.partialMomentum m p_L k_ext))) volume :=
        hi0.mono hi0.1.star (Filter.Eventually.of_forall (fun _ => (norm_star _).le))
      have hi2 := integrable_fockPartialIntegrand hC α' hφ₂ R (k_ext ∘ σ.symm)
      have hp := (hi1.mul_prod hi2).const_mul
        ((η ^ L.partialCross * η ^ R.partialCross) *
          ∏ a : Fin r,
            ∑ δ_a : ι, S.C (α (L.unpaired a)) δ_a *
              massShellWeight m C ![δ_a, α' (R.unpaired (σ a))] (k_ext a))
      refine hp.congr (Filter.Eventually.of_forall (fun pq => ?_))
      simp [star_mul']
    have h_fub :
        (∫ p_L : L.InternalChord → Fin 3 → ℝ,
          ∫ p_R : R.InternalChord → Fin 3 → ℝ,
            (η ^ L.partialCross * η ^ R.partialCross) *
              (∏ a : Fin r,
                ∑ δ_a : ι, S.C (α (L.unpaired a)) δ_a *
                  massShellWeight m C ![δ_a, α' (R.unpaired (σ a))] (k_ext a)) *
              ((star (fockPartialIntWeight m C α L p_L) *
                  star (φ₁ (L.partialMomentum m p_L k_ext))) *
                (fockPartialIntWeight m C α' R p_R *
                  φ₂ (R.partialMomentum m p_R (k_ext ∘ σ.symm))))) =
        ∫ pq : (L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ),
          (η ^ L.partialCross * η ^ R.partialCross) *
            (∏ a : Fin r,
              ∑ δ_a : ι, S.C (α (L.unpaired a)) δ_a *
                massShellWeight m C ![δ_a, α' (R.unpaired (σ a))] (k_ext a)) *
            ((star (fockPartialIntWeight m C α L pq.1) *
                star (φ₁ (L.partialMomentum m pq.1 k_ext))) *
              (fockPartialIntWeight m C α' R pq.2 *
                φ₂ (R.partialMomentum m pq.2 (k_ext ∘ σ.symm)))) :=
      (integral_prod _ h_pLR_int).symm
    rw [h_fub]
    have h_alg_pq : ∀ pq : (L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ),
        (η ^ L.partialCross * η ^ R.partialCross) *
          (∏ a : Fin r,
            ∑ δ_a : ι, S.C (α (L.unpaired a)) δ_a *
              massShellWeight m C ![δ_a, α' (R.unpaired (σ a))] (k_ext a)) *
          ((star (fockPartialIntWeight m C α L pq.1) *
              star (φ₁ (L.partialMomentum m pq.1 k_ext))) *
            (fockPartialIntWeight m C α' R pq.2 *
              φ₂ (R.partialMomentum m pq.2 (k_ext ∘ σ.symm)))) =
        ∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
          ((η ^ L.partialCross * η ^ R.partialCross) *
            (wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α')
                (PartialPairing.concatRevParamEquiv L R σ (pq, k_ext)) *
              (star (φ₁ (L.partialMomentum m pq.1 k_ext)) *
                φ₂ (R.partialMomentum m pq.2 (k_ext ∘ σ.symm))))) := by
      intro ⟨p_L, p_R⟩
      have h_star_L : star (fockPartialIntWeight m C α L p_L) =
          ∏ cL : L.InternalChord,
            ∑ γ : Fin 2 → ι, (S.C (α cL.1) (γ 0) * S.C (α (L.mate cL.1)) (γ 1)) *
              massShellWeight m C (γ ∘ Fin.rev) (p_L cL) := by
        unfold fockPartialIntWeight
        rw [star_prod]
        refine Finset.prod_congr rfl (fun cL _ => ?_)
        exact star_massShellWeight_eq S m C hC_herm (α cL.1) (α (L.mate cL.1)) (p_L cL)
      have h_cross_sum :
          (∏ a : Fin r,
            ∑ δ_a : ι, S.C (α (L.unpaired a)) δ_a *
              massShellWeight m C ![δ_a, α' (R.unpaired (σ a))] (k_ext a)) =
          ∑ δ : Fin r → ι,
            (∏ a : Fin r, S.C (α (L.unpaired a)) (δ a)) *
              (∏ a : Fin r, massShellWeight m C ![δ a, α' (R.unpaired (σ a))] (k_ext a)) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl (fun δ _ => Finset.prod_mul_distrib)
      have h_factor := (L.sum_prod_partial_factor
        (fun i b => S.C (α i) b)
        (fun δ => ∏ a : Fin r, massShellWeight m C ![δ a, α' (R.unpaired (σ a))] (k_ext a))
        (fun cL γ => massShellWeight m C (γ ∘ Fin.rev) (p_L cL))).symm
      rw [h_star_L, h_cross_sum]
      calc (η ^ L.partialCross * η ^ R.partialCross) *
            (∑ δ : Fin r → ι,
              (∏ a : Fin r, S.C (α (L.unpaired a)) (δ a)) *
                ∏ a : Fin r, massShellWeight m C ![δ a, α' (R.unpaired (σ a))] (k_ext a)) *
            (((∏ cL : L.InternalChord,
                ∑ γ : Fin 2 → ι, (S.C (α cL.1) (γ 0) * S.C (α (L.mate cL.1)) (γ 1)) *
                  massShellWeight m C (γ ∘ Fin.rev) (p_L cL)) *
                star (φ₁ (L.partialMomentum m p_L k_ext))) *
              (fockPartialIntWeight m C α' R p_R *
                φ₂ (R.partialMomentum m p_R (k_ext ∘ σ.symm))))
          = ((∑ δ : Fin r → ι,
              (∏ a : Fin r, S.C (α (L.unpaired a)) (δ a)) *
                ∏ a : Fin r, massShellWeight m C ![δ a, α' (R.unpaired (σ a))] (k_ext a)) *
              (∏ cL : L.InternalChord,
                ∑ γ : Fin 2 → ι, (S.C (α cL.1) (γ 0) * S.C (α (L.mate cL.1)) (γ 1)) *
                  massShellWeight m C (γ ∘ Fin.rev) (p_L cL))) *
            ((η ^ L.partialCross * η ^ R.partialCross) *
              fockPartialIntWeight m C α' R p_R *
              (star (φ₁ (L.partialMomentum m p_L k_ext)) *
                φ₂ (R.partialMomentum m p_R (k_ext ∘ σ.symm)))) := by ring
        _ = (∑ β : Fin j → ι,
              (∏ i : Fin j, S.C (α i) (β i)) *
                (∏ a : Fin r,
                  massShellWeight m C ![β (L.unpaired a), α' (R.unpaired (σ a))] (k_ext a)) *
                (∏ cL : L.InternalChord,
                  massShellWeight m C (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev) (p_L cL))) *
            ((η ^ L.partialCross * η ^ R.partialCross) *
              fockPartialIntWeight m C α' R p_R *
              (star (φ₁ (L.partialMomentum m p_L k_ext)) *
                φ₂ (R.partialMomentum m p_R (k_ext ∘ σ.symm)))) := by
            rw [h_factor]
        _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun β _ => ?_)
            dsimp only [P]
            rw [PartialPairing.wickChordWeight_concatRev]
            unfold fockPartialIntWeight
            ring
    have h_each_pq_int : ∀ β : Fin j → ι,
        Integrable
          (fun pq : (L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ) =>
            (∏ i : Fin j, S.C (α i) (β i)) *
              ((η ^ L.partialCross * η ^ R.partialCross) *
                (wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α')
                    (PartialPairing.concatRevParamEquiv L R σ (pq, k_ext)) *
                  (star (φ₁ (L.partialMomentum m pq.1 k_ext)) *
                    φ₂ (R.partialMomentum m pq.2 (k_ext ∘ σ.symm)))))) volume := by
      intro β
      have hw_eq : ∀ pq : (L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ),
          wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α')
              (PartialPairing.concatRevParamEquiv L R σ (pq, k_ext)) *
            (star (φ₁ (L.partialMomentum m pq.1 k_ext)) *
              φ₂ (R.partialMomentum m pq.2 (k_ext ∘ σ.symm))) =
          (∏ a : Fin r,
            massShellWeight m C ![β (L.unpaired a), α' (R.unpaired (σ a))] (k_ext a)) *
          (((∏ cL : L.InternalChord,
              massShellWeight m C (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev) (pq.1 cL)) *
              star (φ₁ (L.partialMomentum m pq.1 k_ext))) *
            (fockPartialIntWeight m C α' R pq.2 *
              φ₂ (R.partialMomentum m pq.2 (k_ext ∘ σ.symm)))) := by
        intro pq
        dsimp only [P, fockPartialIntWeight]
        rw [PartialPairing.wickChordWeight_concatRev]
        ring
      simp_rw [hw_eq]
      have hL_rev : Integrable (fun p_L : L.InternalChord → Fin 3 → ℝ =>
          (∏ cL : L.InternalChord,
            massShellWeight m C (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev) (p_L cL)) *
            star (φ₁ (L.partialMomentum m p_L k_ext))) volume := by
        rcases hφ₁.bound r L with ⟨K₁, u₁, v₁, hK₁_nn, hu₁_int, _, _, _, hv₁_nn, hb₁⟩
        let Bc : L.InternalChord → ℝ := fun cL =>
          Classical.choose (hC.2 (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev))
        have hBc : ∀ cL : L.InternalChord, 0 ≤ Bc cL ∧ ∀ q : Fin 3 → ℝ,
            ‖massShellWeight m C (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev) q‖ ≤ Bc cL :=
          fun cL => Classical.choose_spec (hC.2 (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev))
        let CL' : ℝ := (∏ cL, Bc cL) * K₁ * (∏ a, v₁ a (k_ext a))
        have h_dom' : Integrable (fun p_L : L.InternalChord → Fin 3 → ℝ =>
            CL' * ∏ cL, u₁ cL (p_L cL)) volume :=
          (Integrable.fintype_prod (f := u₁) hu₁_int).const_mul CL'
        have h_m' : Measurable (fun p_L : L.InternalChord → Fin 3 → ℝ =>
            (∏ cL : L.InternalChord,
              massShellWeight m C (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev) (p_L cL)) *
              star (φ₁ (L.partialMomentum m p_L k_ext))) :=
          (Finset.measurable_prod Finset.univ (fun cL _ =>
            (measurable_massShellWeight hC _).comp (measurable_pi_apply cL))).mul
            (continuous_star.measurable.comp (hφ₁.measurable_φ.comp
              ((L.continuous_partialMomentum_uncurry m |>.comp
                (continuous_id.prodMk continuous_const)).measurable)))
        refine h_dom'.mono' h_m'.aestronglyMeasurable (Filter.Eventually.of_forall (fun p_L => ?_))
        rw [norm_mul, norm_star, norm_prod]
        have hB_le : (∏ cL, ‖massShellWeight m C (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev) (p_L cL)‖) ≤
            ∏ cL, Bc cL :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun cL _ => (hBc cL).2 (p_L cL))
        calc (∏ cL, ‖massShellWeight m C (![β cL.1, β (L.mate cL.1)] ∘ Fin.rev) (p_L cL)‖) *
              ‖φ₁ (L.partialMomentum m p_L k_ext)‖
            ≤ (∏ cL, Bc cL) * (K₁ * (∏ cL, u₁ cL (p_L cL)) * (∏ a, v₁ a (k_ext a))) :=
              mul_le_mul hB_le (hb₁ p_L k_ext) (norm_nonneg _)
                (Finset.prod_nonneg (fun cL _ => (hBc cL).1))
          _ = CL' * ∏ cL, u₁ cL (p_L cL) := by dsimp [CL']; ring
      have hR_int := integrable_fockPartialIntegrand hC α' hφ₂ R (k_ext ∘ σ.symm)
      exact (((hL_rev.mul_prod hR_int).const_mul _).const_mul _).const_mul _
    simp_rw [h_alg_pq]
    rw [integral_finsetSum Finset.univ (fun β _ => h_each_pq_int β)]
  simp_rw [h_k_eq]
  have h_k_int : ∀ β : Fin j → ι,
      Integrable (fun k_ext : Fin r → Fin 3 → ℝ =>
        (∏ i : Fin j, S.C (α i) (β i)) *
          ((η ^ L.partialCross * η ^ R.partialCross) *
            ∫ pq : (L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ),
              wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α')
                  (PartialPairing.concatRevParamEquiv L R σ (pq, k_ext)) *
                (star (φ₁ (L.partialMomentum m pq.1 k_ext)) *
                  φ₂ (R.partialMomentum m pq.2 (k_ext ∘ σ.symm))))) volume :=
    fun β => ((h_joint_int β).integral_prod_right.const_mul _).const_mul _
  rw [integral_finsetSum Finset.univ (fun β _ => h_k_int β), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun β _ => ?_)
  rw [integral_const_mul, integral_const_mul, ← integral_prod_symm _ (h_joint_int β)]
  change η ^ permInversions σ * ((∏ i : Fin j, S.C (α i) (β i)) *
      ((η ^ L.partialCross * η ^ R.partialCross) *
        ∫ q : ((L.InternalChord → Fin 3 → ℝ) × (R.InternalChord → Fin 3 → ℝ)) ×
            (Fin r → Fin 3 → ℝ),
          wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α')
              (PartialPairing.concatRevParamEquiv L R σ q) *
            (star (φ₁ (L.partialMomentum m q.1.1 q.2)) *
              φ₂ (R.partialMomentum m q.1.2 (q.2 ∘ σ.symm))))) = _
  have hp_cross : η ^ L.partialCross * η ^ R.partialCross * η ^ permInversions σ =
      η ^ P.cross := by
    dsimp [P]
    rw [PartialPairing.cross_concatRev, pow_add, pow_add]
  have h_cross_eq : ∀ J : ℂ,
      η ^ permInversions σ * ((∏ i : Fin j, S.C (α i) (β i)) *
        ((η ^ L.partialCross * η ^ R.partialCross) * J)) =
      (∏ i : Fin j, S.C (α i) (β i)) * (η ^ P.cross * J) := by
    intro J
    calc η ^ permInversions σ * ((∏ i : Fin j, S.C (α i) (β i)) *
          ((η ^ L.partialCross * η ^ R.partialCross) * J))
        = (∏ i : Fin j, S.C (α i) (β i)) *
            ((η ^ L.partialCross * η ^ R.partialCross * η ^ permInversions σ) * J) := by ring
      _ = (∏ i : Fin j, S.C (α i) (β i)) * (η ^ P.cross * J) := by rw [hp_cross]
  rw [h_cross_eq]
  congr 2
  have h_mp := PartialPairing.measurePreserving_concatRevParamEquiv L R σ
  have h_push := h_mp.integral_comp (PartialPairing.concatRevParamEquiv L R σ).measurableEmbedding
    (fun p : P.Chord → Fin 3 → ℝ =>
      wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α') p *
        (star (φ₁ (fun i => -P.momentum m p (Fin.castAdd k (Fin.rev i)))) *
          φ₂ (fun t => P.momentum m p (Fin.natAdd j t))))
  rw [← h_push]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun q => ?_))
  dsimp only [P]
  rcases q with ⟨⟨p_L, p_R⟩, k_ext⟩
  rw [PartialPairing.concatRev_momentum_left, PartialPairing.concatRev_momentum_right]

theorem inner_fockMomentumVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
    {φ₁ : (Fin j → Fin 4 → ℝ) → ℂ} {φ₂ : (Fin k → Fin 4 → ℝ) → ℂ}
    (hφ₁ : PartialMomentumBound m j φ₁) (hφ₂ : PartialMomentumBound m k φ₂) :
    ⟪fockMomentumVec M_mode hC j α φ₁ hφ₁, fockMomentumVec M_mode hC k α' φ₂ hφ₂⟫_ℂ =
      ∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
        ∑ P : ChordPairing (j + k), η ^ P.cross *
          ∫ p : P.Chord → Fin 3 → ℝ,
            wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α') p *
              (star (φ₁ (fun i => -P.momentum m p (Fin.castAdd k (Fin.rev i)))) *
                φ₂ (fun t => P.momentum m p (Fin.natAdd j t))) := by
  unfold fockMomentumVec
  rw [sum_inner]
  have h_diag : ∀ r₁ ∈ Finset.range (j + 1),
      ⟪liftSectorToFock M_mode.ν r₁
          (symmSector M_mode.ν r₁ η (fockRawSector M_mode r₁ α φ₁))
          (measurable_symmSector η (measurable_fockRawSector M_mode hC r₁ α hφ₁))
          (memLp_symmSector η (memLp_fockRawSector M_mode hC r₁ α hφ₁)),
        ∑ r₂ ∈ Finset.range (k + 1),
          liftSectorToFock M_mode.ν r₂
            (symmSector M_mode.ν r₂ η (fockRawSector M_mode r₂ α' φ₂))
            (measurable_symmSector η (measurable_fockRawSector M_mode hC r₂ α' hφ₂))
            (memLp_symmSector η (memLp_fockRawSector M_mode hC r₂ α' hφ₂))⟫_ℂ =
      if r₁ < k + 1 then
        ∫ x : FockSectorDom M_mode.ν r₁,
          star (symmSector M_mode.ν r₁ η (fockRawSector M_mode r₁ α φ₁) x) *
            symmSector M_mode.ν r₁ η (fockRawSector M_mode r₁ α' φ₂) x
          ∂(fockSectorMeasure M_mode.ν r₁)
      else 0 := by
    intro r₁ _
    rw [inner_sum]
    by_cases hr₁ : r₁ < k + 1
    · rw [ite_eq_left hr₁, Finset.sum_eq_single r₁]
      · exact inner_liftSectorToFock_eq _ _ _ _
      · intro r₂ _ hne
        exact inner_liftSectorToFock_ne hne.symm _ _ _ _
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hr₁))
    · rw [ite_eq_right hr₁]
      refine Finset.sum_eq_zero (fun r₂ hr₂ => ?_)
      have hne : r₁ ≠ r₂ := by
        have hr₂_lt : r₂ < k + 1 := Finset.mem_range.mp hr₂
        omega
      exact inner_liftSectorToFock_ne hne _ _ _ _
  rw [Finset.sum_congr rfl h_diag, ← Finset.sum_filter]
  have h_filter_eq : (Finset.range (j + 1)).filter (· < k + 1) = Finset.range (min j k + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h_filter_eq, ← Fin.sum_univ_eq_sum_range]
  have h_sec : ∀ r : Fin (min j k + 1),
      (∫ x : FockSectorDom M_mode.ν r.val,
        star (symmSector M_mode.ν r.val η (fockRawSector M_mode r.val α φ₁) x) *
          symmSector M_mode.ν r.val η (fockRawSector M_mode r.val α' φ₂) x
        ∂(fockSectorMeasure M_mode.ν r.val)) =
      ∑ L : PartialPairing j r.val, ∑ R : PartialPairing k r.val, ∑ σ : Equiv.Perm (Fin r.val),
        ∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
          ((η ^ (PartialPairing.concatRev L R σ).cross) *
            ∫ p : (PartialPairing.concatRev L R σ).Chord → Fin 3 → ℝ,
              wickChordWeight m C (PartialPairing.concatRev L R σ)
                  (Fin.append (β ∘ Fin.rev) α') p *
                (star (φ₁ (fun i =>
                    -(PartialPairing.concatRev L R σ).momentum m p
                      (Fin.castAdd k (Fin.rev i)))) *
                  φ₂ (fun t =>
                    (PartialPairing.concatRev L R σ).momentum m p (Fin.natAdd j t)))) := by
    intro r
    rw [inner_symmSector_eq M_mode.hη
      (memLp_fockRawSector M_mode hC r.val α hφ₁)
      (memLp_fockRawSector M_mode hC r.val α' hφ₂)]
    have h_pair_int : ∀ (σ : Equiv.Perm (Fin r.val))
        (L : PartialPairing j r.val) (R : PartialPairing k r.val),
        Integrable
          (fun x : FockSectorDom M_mode.ν r.val =>
            star (fockPartialTerm M_mode α φ₁ L x) *
              fockPartialTerm M_mode α' φ₂ R (x.1 ∘ σ.symm, x.2 ∘ σ.symm))
          (fockSectorMeasure M_mode.ν r.val) := by
      intro σ L R
      have hm1 := memLp_fockPartialTerm M_mode hC α hφ₁ L
      have hm2 := (memLp_fockPartialTerm M_mode hC α' hφ₂ R).comp_measurePreserving
        (measurePreserving_fockSectorPermEquiv M_mode.ν r.val σ.symm)
      have hi := L2.integrable_inner (𝕜 := ℂ) (hm1.toLp _) (hm2.toLp _)
      refine hi.congr ?_
      filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp] with x hx1 hx2
      rw [RCLike.inner_apply, hx1, hx2]
      simp [mul_comm]
    have h_expand_raw : ∀ σ : Equiv.Perm (Fin r.val),
        η ^ permInversions σ *
          (∫ x : FockSectorDom M_mode.ν r.val,
            star (fockRawSector M_mode r.val α φ₁ x) *
              fockRawSector M_mode r.val α' φ₂ (x.1 ∘ σ.symm, x.2 ∘ σ.symm)
            ∂(fockSectorMeasure M_mode.ν r.val)) =
        ∑ L : PartialPairing j r.val, ∑ R : PartialPairing k r.val,
          η ^ permInversions σ *
            (∫ x : FockSectorDom M_mode.ν r.val,
              star (fockPartialTerm M_mode α φ₁ L x) *
                fockPartialTerm M_mode α' φ₂ R (x.1 ∘ σ.symm, x.2 ∘ σ.symm)
              ∂(fockSectorMeasure M_mode.ν r.val)) := by
      intro σ
      have h_fn :
          (fun x : FockSectorDom M_mode.ν r.val =>
            star (fockRawSector M_mode r.val α φ₁ x) *
              fockRawSector M_mode r.val α' φ₂ (x.1 ∘ σ.symm, x.2 ∘ σ.symm)) =
          fun x => ∑ L : PartialPairing j r.val, ∑ R : PartialPairing k r.val,
            star (fockPartialTerm M_mode α φ₁ L x) *
              fockPartialTerm M_mode α' φ₂ R (x.1 ∘ σ.symm, x.2 ∘ σ.symm) := by
        ext x
        unfold fockRawSector
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun L _ => Finset.mul_sum _ _ _)
      rw [h_fn, integral_finsetSum Finset.univ (fun L _ =>
        integrable_finsetSum Finset.univ (fun R _ => h_pair_int σ L R))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun L _ => ?_)
      rw [integral_finsetSum Finset.univ (fun R _ => h_pair_int σ L R), Finset.mul_sum]
    simp_rw [h_expand_raw]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    exact inner_fockPartialTerm_eq M_mode hC hC_herm α α' hφ₁ hφ₂ L R σ
  simp_rw [h_sec]
  have h_rhs_swap :
      (∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
        ∑ P : ChordPairing (j + k), η ^ P.cross *
          ∫ p : P.Chord → Fin 3 → ℝ,
            wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α') p *
              (star (φ₁ (fun i => -P.momentum m p (Fin.castAdd k (Fin.rev i)))) *
                φ₂ (fun t => P.momentum m p (Fin.natAdd j t)))) =
      ∑ r : Fin (min j k + 1), ∑ L : PartialPairing j r.val,
        ∑ R : PartialPairing k r.val, ∑ σ : Equiv.Perm (Fin r.val),
          ∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
            ((η ^ (PartialPairing.concatRev L R σ).cross) *
              ∫ p : (PartialPairing.concatRev L R σ).Chord → Fin 3 → ℝ,
                wickChordWeight m C (PartialPairing.concatRev L R σ)
                    (Fin.append (β ∘ Fin.rev) α') p *
                  (star (φ₁ (fun i =>
                      -(PartialPairing.concatRev L R σ).momentum m p
                        (Fin.castAdd k (Fin.rev i)))) *
                    φ₂ (fun t =>
                      (PartialPairing.concatRev L R σ).momentum m p (Fin.natAdd j t)))) := by
    have h_equiv : ∀ β : Fin j → ι,
        (∑ P : ChordPairing (j + k), η ^ P.cross *
          ∫ p : P.Chord → Fin 3 → ℝ,
            wickChordWeight m C P (Fin.append (β ∘ Fin.rev) α') p *
              (star (φ₁ (fun i => -P.momentum m p (Fin.castAdd k (Fin.rev i)))) *
                φ₂ (fun t => P.momentum m p (Fin.natAdd j t)))) =
        ∑ r : Fin (min j k + 1), ∑ L : PartialPairing j r.val,
          ∑ R : PartialPairing k r.val, ∑ σ : Equiv.Perm (Fin r.val),
            (η ^ (PartialPairing.concatRev L R σ).cross) *
              ∫ p : (PartialPairing.concatRev L R σ).Chord → Fin 3 → ℝ,
                wickChordWeight m C (PartialPairing.concatRev L R σ)
                    (Fin.append (β ∘ Fin.rev) α') p *
                  (star (φ₁ (fun i =>
                      -(PartialPairing.concatRev L R σ).momentum m p
                        (Fin.castAdd k (Fin.rev i)))) *
                    φ₂ (fun t =>
                      (PartialPairing.concatRev L R σ).momentum m p (Fin.natAdd j t))) := by
      intro β
      rw [← (PartialPairing.chordPairingConcatRevEquiv j k).sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun L _ => ?_)
      rw [Fintype.sum_prod_type]
      rfl
    simp_rw [h_equiv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun L _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [Finset.sum_comm]
  rw [h_rhs_swap]

lemma measurable_massShellDecay :
    Measurable (fun q : Fin 3 → ℝ => ((1 + ‖q‖) ^ 4)⁻¹) := by
  have hc : Continuous (fun q : Fin 3 → ℝ => (1 + ‖q‖) ^ 4) :=
    (continuous_const.add continuous_norm).pow 4
  exact (hc.inv₀ (fun q => ne_of_gt (pow_pos (by linarith [norm_nonneg q]) 4))).measurable

lemma integrable_sq_massShellDecay :
    Integrable (fun q : Fin 3 → ℝ => (((1 + ‖q‖) ^ 4)⁻¹) ^ 2) volume := by
  refine integrable_massShellDecay.mono' ?_ (Filter.Eventually.of_forall (fun q => ?_))
  · exact (measurable_massShellDecay.pow_const 2).aestronglyMeasurable
  · have h1 : 1 ≤ (1 + ‖q‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg q])
    have h_inv_le : ((1 + ‖q‖) ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h_nn : 0 ≤ ((1 + ‖q‖) ^ 4)⁻¹ := by positivity
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_right h_nn h_inv_le

lemma partialMomentumBound_minkowskiFourier (m : ℝ) (j : ℕ)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    PartialMomentumBound m j (minkowskiFourier f) := by
  have h_eq : minkowskiFourier f =
      fun q => (minkowskiFourierSchwartzCLM j f) (momentumToEuclidCLMN j q) := by
    ext q
    exact minkowskiFourier_eq_minkowskiFourierSchwartzCLM j f q
  refine ⟨?_, fun r L => ?_⟩
  · rw [h_eq]
    exact ((minkowskiFourierSchwartzCLM j f).continuous.comp
      (momentumToEuclidCLMN j).continuous).measurable
  · let g := minkowskiFourierSchwartzCLM j f
    let d := Fintype.card L.InternalChord + r
    let K : ℝ := (4 * Real.pi) ^ (4 * d) *
      ((Finset.Iic (4 * d, 0)).sup
        (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin j × Fin 4)) ℂ) g)
    have hK_nn : 0 ≤ K :=
      mul_nonneg (by positivity) (apply_nonneg _ g)
    refine ⟨K, fun _ q => ((1 + ‖q‖) ^ 4)⁻¹, fun _ q => ((1 + ‖q‖) ^ 4)⁻¹,
      hK_nn, fun _ => integrable_massShellDecay, fun _ => measurable_massShellDecay,
      fun _ => integrable_sq_massShellDecay,
      fun _ _ => by positivity, fun _ _ => by positivity, fun p_int k_ext => ?_⟩
    rw [h_eq]
    exact L.norm_schwartz_momentumToEuclid_partial_le m g p_int k_ext

noncomputable def fockSchwartzVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (j : ℕ) (α : Fin j → ι) (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    FockHilbert M_mode.ν :=
  fockMomentumVec M_mode hC j α (minkowskiFourier f) (partialMomentumBound_minkowskiFourier m j f)

theorem inner_fockSchwartzVec_eq_wickMassShellW {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (j k : ℕ) (α : Fin j → ι) (α' : Fin k → ι)
    (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ)
    (g : SchwartzMap (Fin k → Fin 4 → ℝ) ℂ)
    (G : SchwartzMap (Fin (j + k) → Fin 4 → ℝ) ℂ)
    (hG : ∀ x : Fin (j + k) → Fin 4 → ℝ,
      G x = (starRingEnd ℂ) (f (fun i => x (Fin.castAdd k (Fin.rev i)))) *
        g (fun t => x (Fin.natAdd j t))) :
    ⟪fockSchwartzVec M_mode hC j α f, fockSchwartzVec M_mode hC k α' g⟫_ℂ =
      ∑ β : Fin j → ι, (∏ i : Fin j, S.C (α i) (β i)) *
        wickMassShellW m η C hC (j + k) (Fin.append (β ∘ Fin.rev) α') G := by
  unfold fockSchwartzVec
  rw [inner_fockMomentumVec M_mode hC hC_herm j k α α']
  refine Finset.sum_congr rfl (fun β _ => congrArg (_ * ·) ?_)
  rw [wickMassShellW_apply]
  refine Finset.sum_congr rfl (fun P _ => congrArg (_ * ·) ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  dsimp only
  rw [minkowskiFourier_borchersProduct_eq j k f g G hG (P.momentum m p)]

noncomputable def fockWightmanMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (A : WightmanConfig ι) : FockHilbert M_mode.ν :=
  fockSchwartzVec M_mode hC A.1 A.2.1 A.2.2.val

theorem inner_fockWightmanMap_eq_wightmanKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (A B : WightmanConfig ι) :
    ⟪fockWightmanMap M_mode hC A, fockWightmanMap M_mode hC B⟫_ℂ =
      wightmanKernel S (wickMassShellW m η C hC) A B := by
  rcases A with ⟨j, α, f⟩
  rcases B with ⟨k, α', g⟩
  unfold fockWightmanMap wightmanKernel osConcatIdx
  exact inner_fockSchwartzVec_eq_wickMassShellW M_mode hC hC_herm j k α α'
    f.val g.val (wightmanConcatSchwartz j k f g) (wightmanConcatSchwartz_apply j k f g)

theorem wickMassShellPositivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q) :
    Positivity S (wickMassShellW m η C hC) :=
  positivity_of_hilbertWavepacketConfig S (wickMassShellW m η C hC)
    (fockWightmanMap M_mode hC)
    (inner_fockWightmanMap_eq_wightmanKernel M_mode hC hC_herm)

lemma norm_euclidLaplace_partialMomentum {j r : ℕ} (m : ℝ)
    (x : Fin j → Fin 4 → ℝ) (L : PartialPairing j r)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k_ext : Fin r → Fin 3 → ℝ) :
    ‖euclidLaplace x (L.partialMomentum m p_int k_ext)‖ =
      (∏ c : L.InternalChord,
        Real.exp (-((x (L.mate c.1) 0 - x c.1 0) * massShellEnergy m (p_int c)))) *
      (∏ a : Fin r,
        Real.exp (-(x (L.unpaired a) 0 * massShellEnergy m (k_ext a)))) := by
  unfold euclidLaplace
  rw [Complex.norm_exp]
  have h_re_term : ∀ i : Fin j,
      (((L.partialMomentum m p_int k_ext i 0 : ℂ) * (x i 0 : ℂ) +
        Complex.I * ((L.partialMomentum m p_int k_ext i 1 : ℂ) * (x i 1 : ℂ) +
          (L.partialMomentum m p_int k_ext i 2 : ℂ) * (x i 2 : ℂ) +
          (L.partialMomentum m p_int k_ext i 3 : ℂ) * (x i 3 : ℂ)))).re =
      L.partialMomentum m p_int k_ext i 0 * x i 0 := by
    intro i
    simp [Complex.add_re, Complex.mul_re]
  rw [Complex.re_sum]
  simp_rw [h_re_term]
  have h_split :
      (∑ i : Fin j, L.partialMomentum m p_int k_ext i 0 * x i 0) =
      (∑ a : Fin r, -(x (L.unpaired a) 0 * massShellEnergy m (k_ext a))) +
      (∑ c : L.InternalChord, -((x (L.mate c.1) 0 - x c.1 0) * massShellEnergy m (p_int c))) := by
    rw [← L.partialSlotEquiv.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      have hs : L.partialSlotEquiv (Sum.inl a) = L.unpaired a := rfl
      rw [hs, L.partialMomentum_unpaired]
      simp [massShellVec]
      ring
    · refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Fin.sum_univ_two]
      have hs0 : L.partialSlotEquiv (Sum.inr (c, 0)) = c.1 := rfl
      have hs1 : L.partialSlotEquiv (Sum.inr (c, 1)) = L.mate c.1 := rfl
      rw [hs0, hs1, L.partialMomentum_fst, L.partialMomentum_mate]
      simp [massShellVec]
      ring
  rw [h_split, Real.exp_add, Real.exp_sum, Real.exp_sum, mul_comm]

lemma partialMomentumBound_euclidLaplace {m : ℝ} (hm : 0 < m) {j : ℕ}
    {x : Fin j → Fin 4 → ℝ} (hx : x ∈ posOrderedEuclidN j) :
    PartialMomentumBound m j (euclidLaplace x) := by
  refine ⟨(continuous_euclidLaplace x).measurable, fun r L => ?_⟩
  refine ⟨1,
    fun c q => Real.exp (-((x (L.mate c.1) 0 - x c.1 0) * massShellEnergy m q)),
    fun a q => Real.exp (-(x (L.unpaired a) 0 * massShellEnergy m q)),
    zero_le_one,
    fun c => integrable_exp_neg_massShellEnergy hm
      (sub_pos.mpr (orderedEuclidN_time_lt_of_lt hx.2 c.2)),
    fun a => (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_massShellEnergy m)).neg)).measurable,
    fun a => ?_,
    fun _ _ => (Real.exp_pos _).le,
    fun _ _ => (Real.exp_pos _).le,
    fun p_int k_ext => ?_⟩
  · have h_sq : (fun q : Fin 3 → ℝ =>
        (Real.exp (-(x (L.unpaired a) 0 * massShellEnergy m q))) ^ 2) =
        fun q => Real.exp (-((2 * x (L.unpaired a) 0) * massShellEnergy m q)) := by
      ext q
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [h_sq]
    exact integrable_exp_neg_massShellEnergy hm (mul_pos two_pos (hx.1 (L.unpaired a)))
  · rw [one_mul, norm_euclidLaplace_partialMomentum]

noncomputable def fockOSMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (A : OSConfig ι) : FockHilbert M_mode.ν :=
  fockMomentumVec M_mode hC A.1 A.2.1 (euclidLaplace A.2.2.val)
    (partialMomentumBound_euclidLaplace hm A.2.2.property)

theorem inner_fockOSMap_eq_osKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (A B : OSConfig ι) :
    ⟪fockOSMap hm M_mode hC A, fockOSMap hm M_mode hC B⟫_ℂ =
      osKernel S (wickMassShellS m hm η C hC) A B := by
  rcases A with ⟨j, α, x, hx⟩
  rcases B with ⟨k, α', y, hy⟩
  unfold fockOSMap osKernel osConcatIdx
  dsimp only
  rw [inner_fockMomentumVec M_mode hC hC_herm j k α α']
  refine Finset.sum_congr rfl (fun β _ => congrArg (_ * ·) ?_)
  change (∑ P : ChordPairing (j + k), η ^ P.cross * _) =
    wickMassShellH m η C (j + k) (Fin.append (β ∘ Fin.rev) α')
      (wickEmbedN (j + k) (osConcatPoint j k x y))
  rw [wickMassShellH_eq_sum_integral]
  refine Finset.sum_congr rfl (fun P _ => congrArg (_ * ·) ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
  dsimp only
  rw [vladimirov_kernel_osConcatPoint_eq j k x y (P.momentum m p)]

theorem wickMassShellOSReflectionPositive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q) :
    OSReflectionPositive S (wickMassShellS m hm η C hC) := by
  intro Ψ
  let v : FockHilbert M_mode.ν := Ψ.sum (fun A c => c • fockOSMap hm M_mode hC A)
  have h_inner : ⟪v, v⟫_ℂ = osPreInner S (wickMassShellS m hm η C hC) Ψ Ψ := by
    dsimp [v]
    unfold osPreInner
    simp only [Finsupp.sum]
    rw [sum_inner (𝕜 := ℂ)]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [inner_smul_left, inner_sum (𝕜 := ℂ), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [inner_smul_right, inner_fockOSMap_eq_osKernel hm M_mode hC hC_herm A B,
      ← Complex.star_def]
    ring
  rw [← h_inner]
  exact inner_self_nonneg (𝕜 := ℂ)

theorem wickMassShellOSAxioms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_rep : HolomorphicLorentzRep ι) (S : StarStructure R_rep)
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R_rep.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q) :
    OSAxioms R_rep S η (wickMassShellS m hm η C hC) :=
  schwingerFromTube_osAxioms R_rep S (wickMassShellW m η C hC)
    (wickMassShellTubeExtension m hm η C hC)
    (wickMassShellTubeTranslationInvariant hm η hC)
    (wickMassShellTubeCovariant R_rep hm η hC hC_cov)
    (wickMassShellTubeWickHermiticity S hm M_mode.hη hC hC_herm)
    (wickMassShellTubePCT R_rep hm M_mode.hη hC hC_pct)
    (wickMassShellOSReflectionPositive hm M_mode hC hC_herm)

theorem freeKGPositivity {m : ℝ} (hm : 0 < m) :
    Positivity trivialStarStructure (freeKGW m hm) :=
  wickMassShellPositivity (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])

theorem freeKGOSReflectionPositive {m : ℝ} (hm : 0 < m) :
    OSReflectionPositive trivialStarStructure (freeKGS m hm) :=
  wickMassShellOSReflectionPositive hm (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])

theorem freeKGOSAxioms {m : ℝ} (hm : 0 < m) :
    OSAxioms trivialRep trivialStarStructure 1 (freeKGS m hm) :=
  wickMassShellOSAxioms trivialRep trivialStarStructure hm (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])

theorem freeDiracPositivity {m : ℝ} (hm : 0 < m) :
    Positivity diracStarStructure (freeDiracW m hm) :=
  wickMassShellPositivity (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_herm m)

theorem freeDiracOSReflectionPositive {m : ℝ} (hm : 0 < m) :
    OSReflectionPositive diracStarStructure (freeDiracS m hm) :=
  wickMassShellOSReflectionPositive hm (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_herm m)

theorem freeDiracOSAxioms {m : ℝ} (hm : 0 < m) :
    OSAxioms diracRep diracStarStructure (-1) (freeDiracS m hm) :=
  wickMassShellOSAxioms diracRep diracStarStructure hm (diracModeData hm)
    (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m) (diracMassShellCoeff_herm m) (diracMassShellCoeff_pct m)

lemma fockSectorMeasure_zero_univ (ν : ℕ) :
    fockSectorMeasure ν 0 Set.univ = 1 := by
  unfold fockSectorMeasure
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  have h1 : (volume : Measure (Fin 0 → Fin 3 → ℝ)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ]
    simp
  have h2 : (Measure.count : Measure (Fin 0 → Fin ν)) Set.univ = 1 := by
    simp
  rw [h1, h2, mul_one]

instance instIsFiniteMeasureFockSectorZero (ν : ℕ) :
    IsFiniteMeasure (fockSectorMeasure ν 0) :=
  ⟨by rw [fockSectorMeasure_zero_univ]; exact ENNReal.one_lt_top⟩

lemma integral_fockSectorMeasure_zero {ν : ℕ} (g : FockSectorDom ν 0 → ℂ) :
    (∫ x : FockSectorDom ν 0, g x ∂(fockSectorMeasure ν 0)) = g default := by
  have hg : g = fun _ => g default :=
    funext (fun x => congrArg g (Subsingleton.elim x default))
  rw [hg, integral_const]
  simp [Measure.real, fockSectorMeasure_zero_univ]

noncomputable def fockVacuum (ν : ℕ) : FockHilbert ν :=
  liftSectorToFock ν 0 (fun _ => 1) measurable_const (memLp_const (1 : ℂ))

@[simp]
theorem inner_fockVacuum_self (ν : ℕ) :
    ⟪fockVacuum ν, fockVacuum ν⟫_ℂ = 1 := by
  unfold fockVacuum
  rw [inner_liftSectorToFock_eq, integral_fockSectorMeasure_zero]
  simp

@[simp]
theorem norm_fockVacuum (ν : ℕ) :
    ‖fockVacuum ν‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fockVacuum_self]
  simp

lemma integral_fockMeasure_sectorZero_mul {ν : ℕ} {h : FockOmega ν → ℂ}
    (hh_int : Integrable (fun a : FockOmega ν =>
      (if a.1 = 0 then (1 : ℂ) else 0) * h a) (fockMeasure ν)) :
    (∫ a : FockOmega ν,
      (if a.1 = 0 then (1 : ℂ) else 0) * h a ∂(fockMeasure ν)) = h ⟨0, default⟩ := by
  let F : FockOmega ν → ℂ := fun a => (if a.1 = 0 then (1 : ℂ) else 0) * h a
  have hF_r : ∀ r : ℕ, AEStronglyMeasurable F ((fockSectorMeasure ν r).map (Sigma.mk r)) :=
    fun r => (hh_int.mono_measure (Measure.le_sum _ r)).aestronglyMeasurable
  change ∫ a : FockOmega ν, F a ∂(fockMeasure ν) = _
  unfold fockMeasure
  rw [integral_sum_measure hh_int, tsum_eq_single 0]
  · rw [integral_map (measurable_fockSigmaMk ν 0).aemeasurable (hF_r 0),
        integral_fockSectorMeasure_zero]
    simp [F]
  · intro r hne
    rw [integral_map (measurable_fockSigmaMk ν r).aemeasurable (hF_r r)]
    simp [F, hne]

lemma integrable_sectorZero_mul_of_integrable {ν : ℕ} {h : FockOmega ν → ℂ}
    (hh : Integrable h (fockMeasure ν)) :
    Integrable (fun a : FockOmega ν =>
      (if a.1 = 0 then (1 : ℂ) else 0) * h a) (fockMeasure ν) := by
  have h_eq : (fun a : FockOmega ν => if a.1 = 0 then (1 : ℂ) else 0) =
      sectorToOmega ν 0 (fun _ => (1 : ℂ)) := by
    ext a
    by_cases h0 : a.1 = 0 <;> simp [sectorToOmega, h0]
  have h_ind : Measurable (fun a : FockOmega ν => if a.1 = 0 then (1 : ℂ) else 0) := by
    rw [h_eq]
    exact measurable_sectorToOmega measurable_const
  refine hh.norm.mono' (h_ind.aestronglyMeasurable.mul hh.1)
    (Filter.Eventually.of_forall (fun a => ?_))
  by_cases h0 : a.1 = 0 <;> simp [h0]

theorem inner_fockVacuum_mul_eq_integral {ν : ℕ} (x y : FockHilbert ν) :
    ⟪x, fockVacuum ν⟫_ℂ * ⟪fockVacuum ν, y⟫_ℂ =
      ∫ a : FockOmega ν,
        (if a.1 = 0 then (1 : ℂ) else 0) *
          (star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a) ∂(fockMeasure ν) := by
  have hvac_ae :=
    (memLp_sectorToOmega (ν := ν) (r := 0) (g := fun _ => (1 : ℂ))
      measurable_const (memLp_const (1 : ℂ))).coeFn_toLp
  have hx_eq : ⟪x, fockVacuum ν⟫_ℂ =
      ∫ a : FockOmega ν,
        (if a.1 = 0 then (1 : ℂ) else 0) * star ((x : FockOmega ν → ℂ) a) ∂(fockMeasure ν) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hvac_ae] with a ha
    unfold fockVacuum liftSectorToFock
    rw [ha]
    by_cases h0 : a.1 = 0 <;> simp [RCLike.inner_apply, sectorToOmega, h0]
  have hy_eq : ⟪fockVacuum ν, y⟫_ℂ =
      ∫ a : FockOmega ν,
        (if a.1 = 0 then (1 : ℂ) else 0) * (y : FockOmega ν → ℂ) a ∂(fockMeasure ν) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hvac_ae] with a ha
    unfold fockVacuum liftSectorToFock
    rw [ha]
    by_cases h0 : a.1 = 0 <;> simp [RCLike.inner_apply, sectorToOmega, h0]
  have hx_int : Integrable (fun a : FockOmega ν =>
      (if a.1 = 0 then (1 : ℂ) else 0) * star ((x : FockOmega ν → ℂ) a)) (fockMeasure ν) := by
    refine (L2.integrable_inner (𝕜 := ℂ) x (fockVacuum ν)).congr ?_
    filter_upwards [hvac_ae] with a ha
    unfold fockVacuum liftSectorToFock
    rw [ha]
    by_cases h0 : a.1 = 0 <;> simp [RCLike.inner_apply, sectorToOmega, h0]
  have hy_int : Integrable (fun a : FockOmega ν =>
      (if a.1 = 0 then (1 : ℂ) else 0) * (y : FockOmega ν → ℂ) a) (fockMeasure ν) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (fockVacuum ν) y).congr ?_
    filter_upwards [hvac_ae] with a ha
    unfold fockVacuum liftSectorToFock
    rw [ha]
    by_cases h0 : a.1 = 0 <;> simp [RCLike.inner_apply, sectorToOmega, h0]
  have hxy_int : Integrable (fun a : FockOmega ν =>
      star ((x : FockOmega ν → ℂ) a) * (y : FockOmega ν → ℂ) a) (fockMeasure ν) := by
    refine (L2.integrable_inner (𝕜 := ℂ) x y).congr (Filter.Eventually.of_forall (fun a => ?_))
    simp [RCLike.inner_apply, mul_comm]
  rw [hx_eq, hy_eq, integral_fockMeasure_sectorZero_mul hx_int,
      integral_fockMeasure_sectorZero_mul hy_int,
      integral_fockMeasure_sectorZero_mul (integrable_sectorZero_mul_of_integrable hxy_int)]

def partialPairingZero : PartialPairing 0 0 where
  unpaired := Fin.elim0
  mate := 1
  strictMono_unpaired a := Fin.elim0 a
  involutive i := Fin.elim0 i
  fixed_iff i := Fin.elim0 i

lemma partialPairing_zero_zero_eq (L : PartialPairing 0 0) :
    L = partialPairingZero :=
  PartialPairing.ext_mate (Subsingleton.elim L.mate 1)

theorem fockMomentumVec_zero_eq_smul_fockVacuum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (α : Fin 0 → ι) (φ : (Fin 0 → Fin 4 → ℝ) → ℂ) (hφ : PartialMomentumBound m 0 φ) :
    fockMomentumVec M_mode hC 0 α φ hφ = φ 0 • fockVacuum M_mode.ν := by
  unfold fockMomentumVec fockVacuum
  rw [Finset.sum_range_one]
  have h_fn : symmSector M_mode.ν 0 η (fockRawSector M_mode 0 α φ) =
      fun _ : FockSectorDom M_mode.ν 0 => φ 0 := by
    ext x
    unfold symmSector fockRawSector
    have h_perm : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext π
      simp [Subsingleton.elim π 1]
    have h_pp : (Finset.univ : Finset (PartialPairing 0 0)) = {partialPairingZero} := by
      ext L
      simp [partialPairing_zero_zero_eq L]
    rw [h_perm, Finset.sum_singleton, permInversions_one, pow_zero, one_mul,
        Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul,
        h_pp, Finset.sum_singleton]
    unfold fockPartialTerm
    have : IsEmpty partialPairingZero.InternalChord := ⟨fun c => Fin.elim0 c.1⟩
    have h_cross : partialPairingZero.partialCross = 0 := by
      unfold PartialPairing.partialCross PartialPairing.internalCross PartialPairing.openCross
      simp
    have h_vol :
        (volume : Measure (partialPairingZero.InternalChord → Fin 3 → ℝ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]
      simp
    have h_ig :
        (fun p_int : partialPairingZero.InternalChord → Fin 3 → ℝ =>
          fockPartialIntWeight m C α partialPairingZero p_int *
            φ (partialPairingZero.partialMomentum m p_int (fockSectorPermEquiv M_mode.ν 0 1 x).1)) =
        fun _ => φ 0 := by
      ext p_int
      have hw : fockPartialIntWeight m C α partialPairingZero p_int = 1 := by
        unfold fockPartialIntWeight
        simp
      have hp :
          partialPairingZero.partialMomentum m p_int (fockSectorPermEquiv M_mode.ν 0 1 x).1 = 0 :=
        Subsingleton.elim _ _
      rw [hw, one_mul, hp]
    rw [h_cross, pow_zero, one_mul, Fin.prod_univ_zero, one_mul, h_ig, integral_const]
    simp [Measure.real, h_vol]
  unfold liftSectorToFock
  have h_smul := (memLp_sectorToOmega (ν := M_mode.ν) (r := 0) (g := fun _ => (1 : ℂ))
    measurable_const (memLp_const (1 : ℂ))).toLp_const_smul (φ 0)
  rw [← h_smul]
  refine MeasureTheory.MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (fun a => ?_))
  by_cases h0 : a.1 = 0 <;> simp [sectorToOmega, h0, h_fn]

@[simp]
theorem fockOSMap_osVacuumConfig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C) :
    fockOSMap hm M_mode hC (osVacuumConfig ι) = fockVacuum M_mode.ν := by
  unfold fockOSMap osVacuumConfig
  dsimp only
  rw [fockMomentumVec_zero_eq_smul_fockVacuum]
  have h1 : euclidLaplace (euclidOrderedBasePoint 0) 0 = 1 := by
    simp [euclidLaplace]
  rw [h1, one_smul]


end

end QFT
