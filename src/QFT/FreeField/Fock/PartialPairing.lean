import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import QFT.FreeField.WickConstruction
import QFT.OS.Bridge
import QFT.FreeField.Fock.SemigroupAndModels

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section

theorem freeKGVacuumUnique {m : ℝ} (hm : 0 < m) :
    WightmanVacuumUnique (freeKGWightmanAxioms hm).WData
      (freeKGWightmanAxioms hm).translationInvariant :=
  (freeKGWightmanAxiomsWithUniqueVacuum hm).vacuumUnique

theorem freeDiracVacuumUnique {m : ℝ} (hm : 0 < m) :
    WightmanVacuumUnique (freeDiracWightmanAxioms hm).WData
      (freeDiracWightmanAxioms hm).translationInvariant :=
  (freeDiracWightmanAxiomsWithUniqueVacuum hm).vacuumUnique

theorem freeKGWightmanVacuumNormalized {m : ℝ} (hm : 0 < m) :
    WightmanVacuumNormalized trivialStarStructure (freeKGW m hm) :=
  (freeKGWightmanAxiomsWithUniqueVacuum hm).vacuumNormalized

theorem freeDiracWightmanVacuumNormalized {m : ℝ} (hm : 0 < m) :
    WightmanVacuumNormalized diracStarStructure (freeDiracW m hm) :=
  (freeDiracWightmanAxiomsWithUniqueVacuum hm).vacuumNormalized

theorem freeKGOSVacuumNormalized {m : ℝ} (hm : 0 < m) :
    OSVacuumNormalized (freeKGS m hm) :=
  wickMassShellS_vacuumNormalized m hm 1 massiveKGCoeff (massiveKGCoeff_data hm)

theorem freeDiracOSVacuumNormalized {m : ℝ} (hm : 0 < m) :
    OSVacuumNormalized (freeDiracS m hm) :=
  wickMassShellS_vacuumNormalized m hm (-1) (diracMassShellCoeff m) (diracMassShellCoeff_data hm)

theorem freeKGOS_exponential_cluster {m : ℝ} (hm : 0 < m) {τ : ℝ} (hτ : 0 ≤ τ)
    (A B : OSConfig Unit) :
    ‖osKernel trivialStarStructure (freeKGS m hm) A (osConfigTimeShift τ hτ B) -
        osKernel trivialStarStructure (freeKGS m hm) A (osVacuumConfig Unit) *
          osKernel trivialStarStructure (freeKGS m hm) (osVacuumConfig Unit) B‖ ≤
      ‖fockOSMap hm (kgModeData hm) (massiveKGCoeff_data hm) A‖ *
        ‖fockOSMap hm (kgModeData hm) (massiveKGCoeff_data hm) B‖ *
          Real.exp (-(m * τ)) :=
  wickMassShellOS_exponential_cluster hm (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure]) hτ A B

theorem freeDiracOS_exponential_cluster {m : ℝ} (hm : 0 < m) {τ : ℝ} (hτ : 0 ≤ τ)
    (A B : OSConfig (Fin 2 ⊕ Fin 2)) :
    ‖osKernel diracStarStructure (freeDiracS m hm) A (osConfigTimeShift τ hτ B) -
        osKernel diracStarStructure (freeDiracS m hm) A (osVacuumConfig (Fin 2 ⊕ Fin 2)) *
          osKernel diracStarStructure (freeDiracS m hm) (osVacuumConfig (Fin 2 ⊕ Fin 2)) B‖ ≤
      ‖fockOSMap hm (diracModeData hm) (diracMassShellCoeff_data hm) A‖ *
        ‖fockOSMap hm (diracModeData hm) (diracMassShellCoeff_data hm) B‖ *
          Real.exp (-(m * τ)) :=
  wickMassShellOS_exponential_cluster hm (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_herm m) hτ A B

theorem wickMassShellFullS_osHermiticity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_rep : HolomorphicLorentzRep ι) (S : StarStructure R_rep)
    {m : ℝ} (hm : 0 < m) {η : ℂ} (hη : η = 1 ∨ η = -1)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q) :
    OSHermiticity S (wickMassShellFullS R_rep m hm η C hC) :=
  (osHermiticity_congr_of_eq_on_orderedEuclidN S
    (fun n α _x hx =>
      wickMassShellFullS_eq_wickMassShellS_on_orderedEuclidN R_rep hm η hC hC_cov n α hx)).mpr
    (wickMassShellOSHermiticity S hm hη hC hC_herm)

theorem wickMassShellFullS_osReflectionPositive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_rep : HolomorphicLorentzRep ι) {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q) :
    OSReflectionPositive S (wickMassShellFullS R_rep m hm η C hC) :=
  (osReflectionPositive_congr_of_eq_on_orderedEuclidN S
    (fun n α _x hx =>
      wickMassShellFullS_eq_wickMassShellS_on_orderedEuclidN R_rep hm η hC hC_cov n α hx)).mpr
    (wickMassShellOSReflectionPositive hm M_mode hC hC_herm)

theorem wickMassShellFullEuclidOSAxioms {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    FullEuclidOSAxioms R_rep S η (wickMassShellFullS R_rep m hm η C hC) where
  os0_smooth := wickMassShellFullS_contDiffOn R_rep hm η hC hC_cov
  os1_translation := wickMassShellFullS_translation_invariant R_rep hm η hC hC_cov
  os1_rotation := wickMassShellFullS_rotCovariant R_rep hm η hC hC_cov
  os2_hermiticity := wickMassShellFullS_osHermiticity R_rep S hm M_mode.hη hC hC_cov hC_herm
  os2_positivity := wickMassShellFullS_osReflectionPositive R_rep hm M_mode hC hC_cov hC_herm
  os3_permutation := wickMassShellFullS_permutation R_rep hm M_mode.hη hC hC_cov hC_pct

theorem freeKGFullEuclidOSAxioms {m : ℝ} (hm : 0 < m) :
    FullEuclidOSAxioms trivialRep trivialStarStructure 1 (freeKGFullS m hm) :=
  wickMassShellFullEuclidOSAxioms trivialRep trivialStarStructure hm
    (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])

theorem freeDiracFullEuclidOSAxioms {m : ℝ} (hm : 0 < m) :
    FullEuclidOSAxioms diracRep diracStarStructure (-1) (freeDiracFullS m hm) :=
  wickMassShellFullEuclidOSAxioms diracRep diracStarStructure hm
    (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m) (diracMassShellCoeff_herm m) (diracMassShellCoeff_pct m)

theorem freeKGFullOSTimeCluster {m : ℝ} (hm : 0 < m) :
    OSTimeClusterDecomposition
      (freeKGFullEuclidOSAxioms hm).toOSAxioms.toReflectionPositiveData :=
  (osTimeClusterDecomposition_congr_of_eq_on_orderedEuclidN
    (D₁ := (freeKGFullEuclidOSAxioms hm).toOSAxioms.toReflectionPositiveData)
    (D₂ := (freeKGOSAxioms hm).toReflectionPositiveData)
    (fun n α _x hx => freeKGFullS_eq_freeKGS_on_orderedEuclidN hm n α hx)).mpr
    (freeKGOSTimeCluster hm)

theorem freeDiracFullOSTimeCluster {m : ℝ} (hm : 0 < m) :
    OSTimeClusterDecomposition
      (freeDiracFullEuclidOSAxioms hm).toOSAxioms.toReflectionPositiveData :=
  (osTimeClusterDecomposition_congr_of_eq_on_orderedEuclidN
    (D₁ := (freeDiracFullEuclidOSAxioms hm).toOSAxioms.toReflectionPositiveData)
    (D₂ := (freeDiracOSAxioms hm).toReflectionPositiveData)
    (fun n α _x hx => freeDiracFullS_eq_freeDiracS_on_orderedEuclidN hm n α hx)).mpr
    (freeDiracOSTimeCluster hm)

noncomputable def wickMassShellFullOSMeasureReconstructionData
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R_rep.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q)
    (hOS : FullEuclidOSAxioms R_rep S η (wickMassShellFullS R_rep m hm η C hC))
    (hcluster : OSTimeClusterDecomposition hOS.toOSAxioms.toReflectionPositiveData) :
    OSMeasureReconstructionData hOS.toOSAxioms hcluster where
  Ω_spec := FockOmega M_mode.ν
  instMeasSpec := inferInstance
  spec := wickMassShellOSContinuousSpectralData hm M_mode hC hC_herm
    hOS.toOSAxioms.toReflectionPositiveData
    (fun n α _x hx =>
      wickMassShellFullS_eq_wickMassShellS_on_orderedEuclidN R_rep hm η hC hC_cov n α hx)
    (osContractionCondition_of_timeCluster hOS.toOSAxioms.toReflectionPositiveData
      hOS.toOSAxioms.os1_translation hcluster)
  F := wickTemperedSpectralMeasureFamily m hm η C hC
  schwinger_eq n α _x hx :=
    (wickMassShellFullS_eq_wickMassShellS_on_orderedEuclidN R_rep hm η hC hC_cov n α hx).trans
      (wickTemperedSpectralMeasureFamily_toSchwingerFamily m hm η C hC n α hx).symm
  tube_covariant := wickTemperedSpectralMeasureFamily_tubeCovariant R_rep hm η hC hC_cov
  tube_pct := wickTemperedSpectralMeasureFamily_tubePCT R_rep hm M_mode.hη hC hC_pct
  poincare := by
    rw [wickTemperedSpectralMeasureFamily_toWightmanFamily]
    exact wickMassShellPoincareCovariant R_rep hm η hC hC_cov
  weakLocality := by
    rw [wickTemperedSpectralMeasureFamily_toWightmanFamily]
    exact wickMassShellWeakLocality R_rep hm M_mode.hη hC hC_cov hC_pct
  positivity := by
    rw [wickTemperedSpectralMeasureFamily_toWightmanFamily]
    exact wickMassShellPositivity M_mode hC hC_herm

noncomputable def freeKGFullOSMeasureReconstructionData {m : ℝ} (hm : 0 < m) :
    OSMeasureReconstructionData (freeKGFullEuclidOSAxioms hm).toOSAxioms
      (freeKGFullOSTimeCluster hm) :=
  wickMassShellFullOSMeasureReconstructionData hm (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])
    (freeKGFullEuclidOSAxioms hm) (freeKGFullOSTimeCluster hm)

noncomputable def freeDiracFullOSMeasureReconstructionData {m : ℝ} (hm : 0 < m) :
    OSMeasureReconstructionData (freeDiracFullEuclidOSAxioms hm).toOSAxioms
      (freeDiracFullOSTimeCluster hm) :=
  wickMassShellFullOSMeasureReconstructionData hm (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m) (diracMassShellCoeff_herm m) (diracMassShellCoeff_pct m)
    (freeDiracFullEuclidOSAxioms hm) (freeDiracFullOSTimeCluster hm)

noncomputable def freeKGFullForwardConeOSReconstructedWightman {m : ℝ} (hm : 0 < m) :
    ForwardConeOSReconstructedWightman trivialRep trivialStarStructure 1 (freeKGFullS m hm) :=
  (freeKGFullOSMeasureReconstructionData hm).toForwardConeOSReconstructedWightman

noncomputable def freeDiracFullForwardConeOSReconstructedWightman {m : ℝ} (hm : 0 < m) :
    ForwardConeOSReconstructedWightman diracRep diracStarStructure (-1) (freeDiracFullS m hm) :=
  (freeDiracFullOSMeasureReconstructionData hm).toForwardConeOSReconstructedWightman

theorem freeKGFullS_spin_statistics {m : ℝ} (hm : 0 < m) {η : ℂ}
    (hOS : FullEuclidOSAxioms trivialRep trivialStarStructure η (freeKGFullS m hm)) :
    η = 1 :=
  fullEuclidOSAxioms_spin_statistics hOS trivialRep_spinParity
    ⟨2, by omega, default, equalTimeTwoPoint 1,
      equalTimeTwoPoint_mem_nonCoincidentEuclidN one_ne_zero,
      freeKGFullS_equalTime_ne_zero hm zero_lt_one⟩

theorem freeDiracFullS_spin_statistics {m : ℝ} (hm : 0 < m) {η : ℂ}
    (hOS : FullEuclidOSAxioms diracRep diracStarStructure η (freeDiracFullS m hm)) :
    η = -1 := by
  rcases freeDiracFullS_equalTime_exists_ne_zero hm (r := 1) zero_lt_one with ⟨α, hne⟩
  exact fullEuclidOSAxioms_spin_statistics hOS diracRep_spinParity
    ⟨2, by omega, α, equalTimeTwoPoint 1,
      equalTimeTwoPoint_mem_nonCoincidentEuclidN one_ne_zero, hne⟩

theorem norm_massShellTwoPointH_two_le {κ : Type*} {m : ℝ} (hm : 0 < m)
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C) (α : Fin 2 → κ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {z : Fin 2 → Fin 4 → ℂ}, z ∈ forward_tube_n 2 →
      ‖massShellTwoPointH m C 2 α z‖ ≤
        C₀ * (coneGap (diff_im 2 z 0 (by decide)))⁻¹ ^ 4 := by
  rcases hC.2 α with ⟨B, hB_nn, hB⟩
  let I_dec : ℝ := ∫ p : Fin 3 → ℝ, ((1 + ‖p‖) ^ 4)⁻¹
  have hI_nn : 0 ≤ I_dec := integral_nonneg (fun _ => by positivity)
  let C₀ : ℝ := B * 24 * (1 / m + 1) ^ 4 * I_dec
  refine ⟨C₀, by positivity, fun {z} hz => ?_⟩
  let c : ℝ := coneGap (diff_im 2 z 0 (by decide))
  have hc : 0 < c := coneGap_pos _ (diff_im_mem_forward_cone 2 z hz 0 (by decide))
  let K : ℝ := (1 / m + 1) / c
  have hK_nn : 0 ≤ K := by
    dsimp [K]
    positivity
  have hK_pow : K ^ 4 = (1 / m + 1) ^ 4 * c⁻¹ ^ 4 := by
    dsimp [K]
    rw [div_eq_mul_inv, mul_pow]
  rw [massShellTwoPointH_two]
  calc ‖∫ p : Fin 3 → ℝ, massShellWeight m C α p *
          vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))‖
      ≤ ∫ p : Fin 3 → ℝ,
          ‖massShellWeight m C α p *
            vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : Fin 3 → ℝ, (B * (24 * K ^ 4)) * ((1 + ‖p‖) ^ 4)⁻¹ := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
          (integrable_massShellDecay.const_mul (B * (24 * K ^ 4)))
          (Filter.Eventually.of_forall (fun p => ?_))
        dsimp only
        have hω_pos : 0 < massShellEnergy m p := massShellEnergy_pos hm p
        have hcω_nn : 0 ≤ c * massShellEnergy m p := mul_nonneg hc.le hω_pos.le
        have h_lin : 1 + ‖p‖ ≤ K * (c * massShellEnergy m p) := by
          have h1 := one_add_norm_le_scale_massShellEnergy hm p
          have hK_eq : K * (c * massShellEnergy m p) =
              (1 / m + 1) * massShellEnergy m p := by
            dsimp [K]
            field_simp [hc.ne']
          linarith
        have h_pow : (1 + ‖p‖) ^ 4 ≤ K ^ 4 * (c * massShellEnergy m p) ^ 4 :=
          (pow_le_pow_left₀ (by positivity) h_lin 4).trans_eq (mul_pow _ _ 4)
        have h_exp_fac :
            (c * massShellEnergy m p) ^ 4 / (24 : ℝ) ≤
              Real.exp (c * massShellEnergy m p) := by
          simpa [Nat.factorial] using
            Real.pow_div_factorial_le_exp (c * massShellEnergy m p) hcω_nn 4
        have h_prod :
            (1 + ‖p‖) ^ 4 * Real.exp (-(c * massShellEnergy m p)) ≤ 24 * K ^ 4 := by
          calc (1 + ‖p‖) ^ 4 * Real.exp (-(c * massShellEnergy m p))
              ≤ (K ^ 4 * (c * massShellEnergy m p) ^ 4) *
                  Real.exp (-(c * massShellEnergy m p)) :=
                mul_le_mul_of_nonneg_right h_pow (Real.exp_pos _).le
            _ = (24 * K ^ 4) * (((c * massShellEnergy m p) ^ 4 / 24) *
                  Real.exp (-(c * massShellEnergy m p))) := by ring
            _ ≤ (24 * K ^ 4) *
                  (Real.exp (c * massShellEnergy m p) *
                    Real.exp (-(c * massShellEnergy m p))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h_exp_fac (Real.exp_pos _).le) (by positivity)
            _ = 24 * K ^ 4 := by
                rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        have h_pos4 : 0 < (1 + ‖p‖) ^ 4 := by positivity
        have h_exp_le :
            Real.exp (-(c * massShellEnergy m p)) ≤
              (24 * K ^ 4) * ((1 + ‖p‖) ^ 4)⁻¹ :=
          (le_mul_inv_iff₀' h_pos4).mpr h_prod
        have h_ker_le :
            ‖vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))‖ ≤
              (24 * K ^ 4) * ((1 + ‖p‖) ^ 4)⁻¹ :=
          (norm_vladimirov_kernel_twoPoint_le_exp hm hz p).trans h_exp_le
        rw [norm_mul]
        calc ‖massShellWeight m C α p‖ *
              ‖vladimirov_kernel 2 z (twoPointMomentum (massShellVec m p))‖
            ≤ B * ((24 * K ^ 4) * ((1 + ‖p‖) ^ 4)⁻¹) :=
              mul_le_mul (hB p) h_ker_le (norm_nonneg _) hB_nn
          _ = (B * (24 * K ^ 4)) * ((1 + ‖p‖) ^ 4)⁻¹ := by ring
    _ = C₀ * c⁻¹ ^ 4 := by
        rw [integral_const_mul, hK_pow]
        dsimp [C₀, I_dec]
        ring

lemma coneGap_im_sub_ge_first_aux {n : ℕ} {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n n) :
    ∀ (d u : ℕ) (hv : u + (d + 1) < n),
      coneGap (diff_im n z ⟨u, by omega⟩ (by dsimp; omega)) ≤
        coneGap (fun μ => (z ⟨u + (d + 1), hv⟩ μ).im - (z ⟨u, by omega⟩ μ).im)
  | 0, u, hv => by
      have h_eq :
          (fun μ => (z ⟨u + (0 + 1), hv⟩ μ).im - (z ⟨u, by omega⟩ μ).im) =
            diff_im n z ⟨u, by omega⟩ (by dsimp; omega) := by
        ext μ
        simp [diff_im, diff_z]
      rw [h_eq]
  | d + 1, u, hv => by
      have h1 := coneGap_im_sub_ge_first_aux hz d u (by omega)
      have h2_pos : 0 < coneGap (diff_im n z ⟨u + (d + 1), by omega⟩ hv) :=
        coneGap_pos _ (diff_im_mem_forward_cone n z hz ⟨u + (d + 1), by omega⟩ hv)
      have h_eq :
          (fun μ => (z ⟨u + (d + 1 + 1), hv⟩ μ).im - (z ⟨u, by omega⟩ μ).im) =
          (fun μ => (z ⟨u + (d + 1), by omega⟩ μ).im - (z ⟨u, by omega⟩ μ).im) +
            diff_im n z ⟨u + (d + 1), by omega⟩ hv := by
        ext μ
        have hidx : (⟨u + (d + 1 + 1), hv⟩ : Fin n) = ⟨u + (d + 1) + 1, hv⟩ := rfl
        rw [hidx]
        dsimp only [diff_im, diff_z, Pi.add_apply]
        rw [Pi.sub_apply, sub_im]
        ring
      have h_add := coneGap_add_ge
        (fun μ => (z ⟨u + (d + 1), by omega⟩ μ).im - (z ⟨u, by omega⟩ μ).im)
        (diff_im n z ⟨u + (d + 1), by omega⟩ hv)
      rw [h_eq]
      linarith

lemma inv_coneGap_pair_le_tubeGapFactor {n : ℕ} {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n n) {u v : Fin n} (huv : u < v) :
    (coneGap (diff_im 2 ![z u, z v] 0 (by decide)))⁻¹ ≤ tubeGapFactor n z := by
  have hu1 : u.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt huv) v.isLt
  have hv_eq : u.val + ((v.val - u.val - 1) + 1) = v.val := by
    have hlt : u.val < v.val := huv
    omega
  have hv_lt : u.val + ((v.val - u.val - 1) + 1) < n := by
    rw [hv_eq]
    exact v.isLt
  have h_ge := coneGap_im_sub_ge_first_aux hz (v.val - u.val - 1) u.val hv_lt
  have h_lhs_eq :
      diff_im n z ⟨u.val, by omega⟩ (by dsimp; omega) = diff_im n z u hu1 := by
    ext μ
    simp [diff_im, diff_z]
  have h_rhs_eq :
      (fun μ =>
        (z ⟨u.val + ((v.val - u.val - 1) + 1), hv_lt⟩ μ).im -
          (z ⟨u.val, by omega⟩ μ).im) =
        diff_im 2 ![z u, z v] 0 (by decide) := by
    have hv_fin : (⟨u.val + ((v.val - u.val - 1) + 1), hv_lt⟩ : Fin n) = v := Fin.ext hv_eq
    have hu_fin : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
    ext μ
    rw [hv_fin, hu_fin]
    simp [diff_im, diff_z]
  rw [h_lhs_eq, h_rhs_eq] at h_ge
  let a := coneGap (diff_im n z u hu1)
  let b := coneGap (diff_im 2 ![z u, z v] 0 (by decide))
  have ha : 0 < a := coneGap_pos _ (diff_im_mem_forward_cone n z hz u hu1)
  have hb : 0 < b := lt_of_lt_of_le ha h_ge
  have h_inv_le : b⁻¹ ≤ a⁻¹ := by
    have ha_mul : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    have hb_mul : b * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
    have h_ab : a * b⁻¹ ≤ b * b⁻¹ := mul_le_mul_of_nonneg_right h_ge (inv_nonneg.mpr hb.le)
    exact le_of_mul_le_mul_left (by linarith : a * b⁻¹ ≤ a * a⁻¹) ha
  exact h_inv_le.trans (inv_coneGap_le_tubeGapFactor hz u hu1)

theorem ostubeGrowthBound_wickMassShellH {κ : Type*} {m : ℝ} (hm : 0 < m) (η : ℂ)
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C) :
    OSTubeGrowthBound (wickMassShellH m η C) := by
  intro n α
  let C_c : ∀ P : ChordPairing n, P.Chord → ℝ := fun P c =>
    Classical.choose (norm_massShellTwoPointH_two_le hm hC ![α c.1, α (P.mate c.1)])
  have hC_c : ∀ (P : ChordPairing n) (c : P.Chord),
      0 ≤ C_c P c ∧ ∀ {w : Fin 2 → Fin 4 → ℂ}, w ∈ forward_tube_n 2 →
        ‖massShellTwoPointH m C 2 ![α c.1, α (P.mate c.1)] w‖ ≤
          C_c P c * (coneGap (diff_im 2 w 0 (by decide)))⁻¹ ^ 4 :=
    fun P c => Classical.choose_spec
      (norm_massShellTwoPointH_two_le hm hC ![α c.1, α (P.mate c.1)])
  let C_tot : ℝ := ∑ P : ChordPairing n, ‖η‖ ^ P.cross * ∏ c : P.Chord, C_c P c
  have hC_tot_nn : 0 ≤ C_tot :=
    Finset.sum_nonneg fun P _ => mul_nonneg (pow_nonneg (norm_nonneg η) _)
      (Finset.prod_nonneg fun c _ => (hC_c P c).1)
  refine ⟨C_tot, 0, 2 * n, hC_tot_nn, fun z hz => ?_⟩
  unfold wickMassShellH
  rw [pow_zero, mul_one]
  refine (norm_sum_le Finset.univ _).trans ?_
  have h_sum_le :
      (∑ P : ChordPairing n,
        ‖η ^ P.cross * ∏ c : P.Chord,
          massShellTwoPointH m C 2 ![α c.1, α (P.mate c.1)] ![z c.1, z (P.mate c.1)]‖) ≤
      ∑ P : ChordPairing n,
        (‖η‖ ^ P.cross * ∏ c : P.Chord, C_c P c) * (tubeGapFactor n z) ^ (2 * n) := by
    refine Finset.sum_le_sum fun P _ => ?_
    rw [norm_mul, norm_pow, norm_prod]
    have h_prod_le :
        (∏ c : P.Chord,
          ‖massShellTwoPointH m C 2 ![α c.1, α (P.mate c.1)] ![z c.1, z (P.mate c.1)]‖) ≤
        ∏ c : P.Chord, (C_c P c * (tubeGapFactor n z) ^ 4) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c _ => ?_
      have hzc : ![z c.1, z (P.mate c.1)] ∈ forward_tube_n 2 :=
        pair_mem_forward_tube_two hz c.2
      have h_inv_nn :
          0 ≤ (coneGap (diff_im 2 ![z c.1, z (P.mate c.1)] 0 (by decide)))⁻¹ :=
        inv_nonneg.mpr (coneGap_pos _
          (diff_im_mem_forward_cone 2 _ hzc 0 (by decide))).le
      have h_pow_le :
          (coneGap (diff_im 2 ![z c.1, z (P.mate c.1)] 0 (by decide)))⁻¹ ^ 4 ≤
            (tubeGapFactor n z) ^ 4 :=
        pow_le_pow_left₀ h_inv_nn (inv_coneGap_pair_le_tubeGapFactor hz c.2) 4
      exact ((hC_c P c).2 hzc).trans
        (mul_le_mul_of_nonneg_left h_pow_le (hC_c P c).1)
    have h_card : 4 * Fintype.card P.Chord = 2 * n := by
      have h2 := P.two_mul_card_chord
      omega
    have h_prod_eq :
        (∏ c : P.Chord, (C_c P c * (tubeGapFactor n z) ^ 4)) =
          (∏ c : P.Chord, C_c P c) * (tubeGapFactor n z) ^ (2 * n) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, h_card]
    calc ‖η‖ ^ P.cross *
          (∏ c : P.Chord,
            ‖massShellTwoPointH m C 2 ![α c.1, α (P.mate c.1)] ![z c.1, z (P.mate c.1)]‖)
        ≤ ‖η‖ ^ P.cross * ∏ c : P.Chord, (C_c P c * (tubeGapFactor n z) ^ 4) :=
          mul_le_mul_of_nonneg_left h_prod_le (pow_nonneg (norm_nonneg η) _)
      _ = (‖η‖ ^ P.cross * ∏ c : P.Chord, C_c P c) * (tubeGapFactor n z) ^ (2 * n) := by
          rw [h_prod_eq, mul_assoc]
  exact h_sum_le.trans_eq (Finset.sum_mul Finset.univ _ _).symm

noncomputable def wickMassShellOSTubeExtensionData {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_rep : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) (η : ℂ)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q) :
    OSTubeExtensionData R_rep (wickMassShellS m hm η C hC) where
  H := wickMassShellH m η C
  analytic n α := analyticOn_wickMassShellH hm η hC n α
  growth := ostubeGrowthBound_wickMassShellH hm η hC
  schwinger_eq _ _ _ _ := rfl
  tube_covariant := wickMassShellTubeCovariant R_rep hm η hC hC_cov

theorem wickMassShellOSTubeExtensionData_W {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_rep : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) (η : ℂ)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q) :
    (wickMassShellOSTubeExtensionData R_rep hm η hC hC_cov).W =
      wickMassShellW m η C hC :=
  wightman_eq_of_tubeExtension_eq
    (wickMassShellOSTubeExtensionData R_rep hm η hC hC_cov).E
    (wickMassShellTubeExtension m hm η C hC)
    (fun _ _ _ _ => rfl)

noncomputable def wickMassShellFullOSTubeExtensionData {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_rep : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) (η : ℂ)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q) :
    OSTubeExtensionData R_rep (wickMassShellFullS R_rep m hm η C hC) where
  H := wickMassShellH m η C
  analytic n α := analyticOn_wickMassShellH hm η hC n α
  growth := ostubeGrowthBound_wickMassShellH hm η hC
  schwinger_eq n α _x hx :=
    wickMassShellFullS_eq_wickMassShellS_on_orderedEuclidN R_rep hm η hC hC_cov n α hx
  tube_covariant := wickMassShellTubeCovariant R_rep hm η hC hC_cov

theorem wickMassShellFullOSTubeExtensionData_W {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_rep : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) (η : ℂ)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q) :
    (wickMassShellFullOSTubeExtensionData R_rep hm η hC hC_cov).W =
      wickMassShellW m η C hC :=
  wightman_eq_of_tubeExtension_eq
    (wickMassShellFullOSTubeExtensionData R_rep hm η hC hC_cov).E
    (wickMassShellTubeExtension m hm η C hC)
    (fun _ _ _ _ => rfl)

noncomputable def freeKGOSTubeExtensionData {m : ℝ} (hm : 0 < m) :
    OSTubeExtensionData trivialRep (freeKGS m hm) :=
  wickMassShellOSTubeExtensionData trivialRep hm 1 (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])

theorem freeKGOSTubeExtensionData_W {m : ℝ} (hm : 0 < m) :
    (freeKGOSTubeExtensionData hm).W = freeKGW m hm :=
  wickMassShellOSTubeExtensionData_W trivialRep hm 1 (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])

noncomputable def freeDiracOSTubeExtensionData {m : ℝ} (hm : 0 < m) :
    OSTubeExtensionData diracRep (freeDiracS m hm) :=
  wickMassShellOSTubeExtensionData diracRep hm (-1) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m)

theorem freeDiracOSTubeExtensionData_W {m : ℝ} (hm : 0 < m) :
    (freeDiracOSTubeExtensionData hm).W = freeDiracW m hm :=
  wickMassShellOSTubeExtensionData_W diracRep hm (-1) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m)

noncomputable def freeKGFullOSTubeExtensionData {m : ℝ} (hm : 0 < m) :
    OSTubeExtensionData trivialRep (freeKGFullS m hm) :=
  wickMassShellFullOSTubeExtensionData trivialRep hm 1 (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])

theorem freeKGFullOSTubeExtensionData_W {m : ℝ} (hm : 0 < m) :
    (freeKGFullOSTubeExtensionData hm).W = freeKGW m hm :=
  wickMassShellFullOSTubeExtensionData_W trivialRep hm 1 (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])

noncomputable def freeDiracFullOSTubeExtensionData {m : ℝ} (hm : 0 < m) :
    OSTubeExtensionData diracRep (freeDiracFullS m hm) :=
  wickMassShellFullOSTubeExtensionData diracRep hm (-1) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m)

theorem freeDiracFullOSTubeExtensionData_W {m : ℝ} (hm : 0 < m) :
    (freeDiracFullOSTubeExtensionData hm).W = freeDiracW m hm :=
  wickMassShellFullOSTubeExtensionData_W diracRep hm (-1) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m)

theorem wickMassShellS_positiveTimeTwoPointPowerBound {ι : Type*} [Finite ι]
    {m : ℝ} (hm : 0 < m) (η : ℂ) {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (hC : MassShellCoeffData m C) :
    OSPositiveTimeTwoPointPowerBound (wickMassShellS m hm η C hC) := by
  let : Fintype ι := Fintype.ofFinite ι
  let C_α : (Fin 2 → ι) → ℝ := fun β =>
    Classical.choose (norm_massShellTwoPointH_two_le hm hC β)
  have hC_α : ∀ β : Fin 2 → ι,
      0 ≤ C_α β ∧ ∀ {z : Fin 2 → Fin 4 → ℂ}, z ∈ forward_tube_n 2 →
        ‖massShellTwoPointH m C 2 β z‖ ≤
          C_α β * (coneGap (diff_im 2 z 0 (by decide)))⁻¹ ^ 4 :=
    fun β => Classical.choose_spec (norm_massShellTwoPointH_two_le hm hC β)
  let C_sum : ℝ := ∑ β : Fin 2 → ι, C_α β
  refine ⟨C_sum, 4, Finset.sum_nonneg (fun β _ => (hC_α β).1), fun α t ht => ?_⟩
  let x_t : Fin 2 → Fin 4 → ℝ := ![0, euclidTimeVec t]
  have hx_t : x_t ∈ orderedEuclidN 2 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [x_t, euclidTimeVec] using ht
  have hz_t : wickEmbedN 2 x_t ∈ forward_tube_n 2 :=
    wickEmbedN_mem_forward_tube_n 2 hx_t
  have h_eq : wickMassShellS m hm η C hC 2 α x_t =
      massShellTwoPointH m C 2 α (wickEmbedN 2 x_t) := by
    change wickMassShellH m η C 2 α (wickEmbedN 2 x_t) = _
    exact wickMassShellH_two m η C α (wickEmbedN 2 x_t)
  have h_diff :
      diff_im 2 (wickEmbedN 2 x_t) 0 (by decide) = euclidTimeVec t := by
    ext μ
    fin_cases μ <;> simp [diff_im, diff_z, wickEmbedN, wickEmbed, x_t, euclidTimeVec]
  have h_gap : coneGap (diff_im 2 (wickEmbedN 2 x_t) 0 (by decide)) = t := by
    rw [h_diff]
    simp [coneGap, euclidTimeVec]
  have h_le_α : C_α α ≤ C_sum :=
    Finset.single_le_sum (fun β _ => (hC_α β).1) (Finset.mem_univ α)
  have h_pow_le : t⁻¹ ^ 4 ≤ (1 + t + t⁻¹) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [h_eq]
  refine ((hC_α α).2 hz_t).trans ?_
  rw [h_gap]
  exact mul_le_mul h_le_α h_pow_le (by positivity)
    (Finset.sum_nonneg (fun β _ => (hC_α β).1))

theorem freeKGS_positiveTimeTwoPointPowerBound {m : ℝ} (hm : 0 < m) :
    OSPositiveTimeTwoPointPowerBound (freeKGS m hm) :=
  wickMassShellS_positiveTimeTwoPointPowerBound hm 1 (massiveKGCoeff_data hm)

theorem freeDiracS_positiveTimeTwoPointPowerBound {m : ℝ} (hm : 0 < m) :
    OSPositiveTimeTwoPointPowerBound (freeDiracS m hm) :=
  wickMassShellS_positiveTimeTwoPointPowerBound hm (-1) (diracMassShellCoeff_data hm)

theorem freeKG_two_point_os_reconstruction {m : ℝ} (hm : 0 < m) :
    let W₂ := osTwoPointWightmanFamily (freeKGOSAxioms hm)
      (freeKGOSTimeCluster hm) (freeKGS_positiveTimeTwoPointPowerBound hm)
    let E₂ := osTwoPointExtension (freeKGOSAxioms hm)
      (freeKGOSTimeCluster hm) (freeKGS_positiveTimeTwoPointPowerBound hm)
    (∀ (n : ℕ), n ≤ 2 → ∀ (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → freeKGS m hm n α x = schwingerFromTube E₂ n α x) ∧
    TubeCovariant trivialRep E₂ ∧
    TubeTranslationInvariant E₂ ∧
    SpectrumCondition W₂ ∧
    PoincareCovariant trivialRep W₂ ∧
    TubePCT 1 trivialRep E₂ ∧
    WeakLocality 1 W₂ ∧
    PositivityUpTo 1 trivialStarStructure W₂ :=
  os_two_point_wightman_reconstruction (freeKGOSAxioms hm)
    (freeKGOSTimeCluster hm) (freeKGS_positiveTimeTwoPointPowerBound hm)

theorem freeKG_two_point_os_eq_freeKGW {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : n ≤ 2) :
    osTwoPointWightmanFamily (freeKGOSAxioms hm) (freeKGOSTimeCluster hm)
      (freeKGS_positiveTimeTwoPointPowerBound hm) n = freeKGW m hm n := by
  rw [osTwoPointWightmanFamily_eq_of_tubeExtensionData (freeKGOSAxioms hm)
    (freeKGOSTimeCluster hm) (freeKGS_positiveTimeTwoPointPowerBound hm)
    (freeKGOSTubeExtensionData hm) hn, freeKGOSTubeExtensionData_W hm]

theorem freeDirac_two_point_os_reconstruction {m : ℝ} (hm : 0 < m) :
    let W₂ := osTwoPointWightmanFamily (freeDiracOSAxioms hm)
      (freeDiracOSTimeCluster hm) (freeDiracS_positiveTimeTwoPointPowerBound hm)
    let E₂ := osTwoPointExtension (freeDiracOSAxioms hm)
      (freeDiracOSTimeCluster hm) (freeDiracS_positiveTimeTwoPointPowerBound hm)
    (∀ (n : ℕ), n ≤ 2 → ∀ (α : Fin n → Fin 2 ⊕ Fin 2) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → freeDiracS m hm n α x = schwingerFromTube E₂ n α x) ∧
    TubeCovariant diracRep E₂ ∧
    TubeTranslationInvariant E₂ ∧
    SpectrumCondition W₂ ∧
    PoincareCovariant diracRep W₂ ∧
    TubePCT (-1) diracRep E₂ ∧
    WeakLocality (-1) W₂ ∧
    PositivityUpTo 1 diracStarStructure W₂ :=
  os_two_point_wightman_reconstruction (freeDiracOSAxioms hm)
    (freeDiracOSTimeCluster hm) (freeDiracS_positiveTimeTwoPointPowerBound hm)

theorem freeDirac_two_point_os_eq_freeDiracW {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : n ≤ 2) :
    osTwoPointWightmanFamily (freeDiracOSAxioms hm) (freeDiracOSTimeCluster hm)
      (freeDiracS_positiveTimeTwoPointPowerBound hm) n = freeDiracW m hm n := by
  rw [osTwoPointWightmanFamily_eq_of_tubeExtensionData (freeDiracOSAxioms hm)
    (freeDiracOSTimeCluster hm) (freeDiracS_positiveTimeTwoPointPowerBound hm)
    (freeDiracOSTubeExtensionData hm) hn, freeDiracOSTubeExtensionData_W hm]

theorem freeKG_os_to_wightman_synthesis {m : ℝ} (hm : 0 < m) :
    let hOS := freeKGOSAxioms hm
    let hcluster := freeKGOSTimeCluster hm
    let hnorm := freeKGOSVacuumNormalized hm
    let T := freeKGOSTubeExtensionData hm
    let P := T.toForwardConeOSReconstructedWightman hOS hcluster
    let G := T.toGeneralWightmanAxiomsWithUniqueVacuum hOS hcluster hnorm
    let U := T.osToWightmanUnitaryEquiv hOS hcluster
    G.WData.W = freeKGW m hm ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → freeKGS m hm n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare trivialRep P.poincare) a (U Ψ)) ∧
    FullEuclidOSAxioms trivialRep trivialStarStructure 1 P.permutedSchwinger ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → P.permutedSchwinger n α x = freeKGS m hm n α x) := by
  have hsyn := os_to_wightman_full_synthesis (freeKGOSAxioms hm)
    (freeKGOSTimeCluster hm) (freeKGOSVacuumNormalized hm) (freeKGOSTubeExtensionData hm)
  have hW : (freeKGOSTubeExtensionData hm).W = freeKGW m hm :=
    freeKGOSTubeExtensionData_W hm
  have hloc : LocalCommutativity 1 (freeKGOSTubeExtensionData hm).W := by
    rw [hW]
    exact freeKG_localCommutativity hm
  rcases hsyn with ⟨hG, hschw, hvac, htr, _, hfull⟩
  rcases hfull (Or.inl rfl) hloc with ⟨hFE, hperm⟩
  exact ⟨hG.trans hW, hschw, hvac, htr, hFE, hperm⟩

theorem freeDirac_os_to_wightman_synthesis {m : ℝ} (hm : 0 < m) :
    let hOS := freeDiracOSAxioms hm
    let hcluster := freeDiracOSTimeCluster hm
    let hnorm := freeDiracOSVacuumNormalized hm
    let T := freeDiracOSTubeExtensionData hm
    let P := T.toForwardConeOSReconstructedWightman hOS hcluster
    let G := T.toGeneralWightmanAxiomsWithUniqueVacuum hOS hcluster hnorm
    let U := T.osToWightmanUnitaryEquiv hOS hcluster
    G.WData.W = freeDiracW m hm ∧
    (∀ (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → freeDiracS m hm n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare diracRep P.poincare) a (U Ψ)) ∧
    FullEuclidOSAxioms diracRep diracStarStructure (-1) P.permutedSchwinger ∧
    (∀ (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → P.permutedSchwinger n α x = freeDiracS m hm n α x) := by
  have hsyn := os_to_wightman_full_synthesis (freeDiracOSAxioms hm)
    (freeDiracOSTimeCluster hm) (freeDiracOSVacuumNormalized hm) (freeDiracOSTubeExtensionData hm)
  have hW : (freeDiracOSTubeExtensionData hm).W = freeDiracW m hm :=
    freeDiracOSTubeExtensionData_W hm
  have hloc : LocalCommutativity (-1) (freeDiracOSTubeExtensionData hm).W := by
    rw [hW]
    exact freeDirac_localCommutativity hm
  rcases hsyn with ⟨hG, hschw, hvac, htr, _, hfull⟩
  rcases hfull (Or.inr rfl) hloc with ⟨hFE, hperm⟩
  exact ⟨hG.trans hW, hschw, hvac, htr, hFE, hperm⟩

def liftTailPerm {r : ℕ} (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

@[simp]
lemma liftTailPerm_zero {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    liftTailPerm σ 0 = 0 := by
  simp [liftTailPerm]

@[simp]
lemma liftTailPerm_succ {r : ℕ} (σ : Equiv.Perm (Fin r)) (j : Fin r) :
    liftTailPerm σ j.succ = (σ j).succ := by
  simp [liftTailPerm]

@[simp]
lemma liftTailPerm_symm {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    (liftTailPerm σ).symm = liftTailPerm σ.symm := by
  apply Equiv.Perm.ext
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · apply (liftTailPerm σ).injective
    simp
  · apply (liftTailPerm σ).injective
    simp

lemma liftTailPerm_decomposeFin_snd {n : ℕ} {q : Equiv.Perm (Fin (n + 1))} (hq : q 0 = 0) :
    liftTailPerm (Equiv.Perm.decomposeFin q).2 = q := by
  dsimp [liftTailPerm]
  have hf : (Equiv.Perm.decomposeFin q).1 = q 0 := by
    conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply q]
    rw [Equiv.Perm.decomposeFin_symm_apply_zero]
  have h_dec : Equiv.Perm.decomposeFin q = (0, (Equiv.Perm.decomposeFin q).2) :=
    Prod.ext (hf.trans hq) rfl
  rw [← h_dec, Equiv.symm_apply_apply]

lemma sign_liftTailPerm {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    Equiv.Perm.sign (liftTailPerm σ) = Equiv.Perm.sign σ := by
  simp [liftTailPerm]

lemma eta_pow_permInversions_liftTailPerm {η : ℂ} (hη : η = 1 ∨ η = -1)
    {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    η ^ permInversions (liftTailPerm σ) = η ^ permInversions σ := by
  rcases hη with rfl | rfl
  · simp
  · rw [eta_pow_permInversions_eq_sign, eta_pow_permInversions_eq_sign, sign_liftTailPerm]

lemma eta_pow_permInversions_cycleRange {η : ℂ} (hη : η = 1 ∨ η = -1)
    {r : ℕ} (p : Fin (r + 1)) :
    η ^ permInversions p.cycleRange = η ^ (p : ℕ) := by
  rcases hη with rfl | rfl
  · simp
  · rw [eta_pow_permInversions_eq_sign, Fin.sign_cycleRange]
    push_cast
    rfl

def createPermEquiv (r : ℕ) :
    Fin (r + 1) × Equiv.Perm (Fin r) ≃ Equiv.Perm (Fin (r + 1)) where
  toFun ps := ps.1.cycleRange.symm * liftTailPerm ps.2
  invFun π := (π 0, (Equiv.Perm.decomposeFin ((π 0).cycleRange * π)).2)
  left_inv := by
    rintro ⟨p, σ⟩
    have h0 : (p.cycleRange.symm * liftTailPerm σ) 0 = p := by simp
    ext1
    · exact h0
    · dsimp only
      rw [h0]
      have h_mul : p.cycleRange * (p.cycleRange.symm * liftTailPerm σ) = liftTailPerm σ := by
        ext x
        simp
      rw [h_mul]
      dsimp [liftTailPerm]
      rw [Equiv.apply_symm_apply]
  right_inv := by
    intro π
    let q := (π 0).cycleRange * π
    have hq0 : q 0 = 0 := by simp [q]
    have h_dec : Equiv.Perm.decomposeFin q = (0, (Equiv.Perm.decomposeFin q).2) := by
      have hf : (Equiv.Perm.decomposeFin q).1 = q 0 := by
        conv_rhs => rw [← Equiv.Perm.decomposeFin.symm_apply_apply q]
        rw [Equiv.Perm.decomposeFin_symm_apply_zero]
      exact Prod.ext (hf.trans hq0) rfl
    have h_lift : liftTailPerm (Equiv.Perm.decomposeFin q).2 = q := by
      dsimp [liftTailPerm]
      rw [← h_dec, Equiv.symm_apply_apply]
    dsimp only
    change (π 0).cycleRange.symm * liftTailPerm (Equiv.Perm.decomposeFin q).2 = π
    rw [h_lift]
    ext x
    simp [q]

@[simp]
lemma createPermEquiv_apply_zero {r : ℕ} (p : Fin (r + 1)) (σ : Equiv.Perm (Fin r)) :
    createPermEquiv r (p, σ) 0 = p := by
  simp [createPermEquiv]

@[simp]
lemma createPermEquiv_apply_succ {r : ℕ} (p : Fin (r + 1)) (σ : Equiv.Perm (Fin r)) (j : Fin r) :
    createPermEquiv r (p, σ) j.succ = p.succAbove (σ j) := by
  simp [createPermEquiv]

lemma eta_pow_permInversions_createPermEquiv {η : ℂ} (hη : η = 1 ∨ η = -1)
    {r : ℕ} (p : Fin (r + 1)) (σ : Equiv.Perm (Fin r)) :
    η ^ permInversions (createPermEquiv r (p, σ)) = η ^ (p : ℕ) * η ^ permInversions σ := by
  dsimp [createPermEquiv]
  change η ^ permInversions ((p.cycleRange)⁻¹ * liftTailPerm σ) = _
  rw [eta_pow_permInversions_mul hη, eta_pow_permInversions_inv hη,
      eta_pow_permInversions_cycleRange hη, eta_pow_permInversions_liftTailPerm hη]

def annihPermEquiv (r : ℕ) :
    Fin (r + 1) × Equiv.Perm (Fin r) ≃ Equiv.Perm (Fin (r + 1)) :=
  ((Equiv.refl (Fin (r + 1))).prodCongr (Equiv.inv (Equiv.Perm (Fin r)))).trans
    ((createPermEquiv r).trans (Equiv.inv (Equiv.Perm (Fin (r + 1)))))

lemma annihPermEquiv_eq {r : ℕ} (p : Fin (r + 1)) (σ : Equiv.Perm (Fin r)) :
    annihPermEquiv r (p, σ) = liftTailPerm σ * p.cycleRange := by
  apply Equiv.Perm.ext
  intro x
  have h_inv : annihPermEquiv r (p, σ) = (p.cycleRange.symm * liftTailPerm σ⁻¹)⁻¹ := rfl
  rw [h_inv, _root_.mul_inv_rev]
  change (liftTailPerm σ⁻¹).symm (p.cycleRange.symm.symm x) = _
  rw [liftTailPerm_symm]
  rfl

lemma cons_comp_annihPermEquiv {α_t : Type*} {r : ℕ} (a : α_t) (f : Fin r → α_t)
    (p : Fin (r + 1)) (σ : Equiv.Perm (Fin r)) :
    (Fin.cons a f : Fin (r + 1) → α_t) ∘ annihPermEquiv r (p, σ) =
      p.insertNth a (f ∘ σ) := by
  rw [annihPermEquiv_eq]
  have h_left : (Fin.cons a f : Fin (r + 1) → α_t) ∘ liftTailPerm σ = Fin.cons a (f ∘ σ) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  change ((Fin.cons a f : Fin (r + 1) → α_t) ∘ liftTailPerm σ) ∘ p.cycleRange = _
  rw [h_left, Fin.cons_comp_cycleRange]

lemma eta_pow_permInversions_annihPermEquiv {η : ℂ} (hη : η = 1 ∨ η = -1)
    {r : ℕ} (p : Fin (r + 1)) (σ : Equiv.Perm (Fin r)) :
    η ^ permInversions (annihPermEquiv r (p, σ)) = η ^ (p : ℕ) * η ^ permInversions σ := by
  rw [annihPermEquiv_eq, eta_pow_permInversions_mul hη,
      eta_pow_permInversions_liftTailPerm hη, eta_pow_permInversions_cycleRange hη, mul_comm]

namespace PartialPairing

def prependUnpaired {j r : ℕ} (L : PartialPairing j r) :
    PartialPairing (j + 1) (r + 1) where
  unpaired := Fin.cons 0 (fun a => (L.unpaired a).succ)
  strictMono_unpaired a b hab := by
    revert hab
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases (fun h => False.elim (lt_irrefl 0 h)) (fun _ _ => Fin.succ_pos _) b
    · refine Fin.cases (fun h => False.elim (Nat.not_lt_zero _ h)) (fun b' h => ?_) b
      exact Fin.succ_lt_succ_iff.mpr (L.strictMono_unpaired (Fin.succ_lt_succ_iff.mp h))
  mate := liftTailPerm L.mate
  involutive u := by
    refine Fin.cases ?_ (fun i => ?_) u <;> simp
  fixed_iff u := by
    refine Fin.cases ?_ (fun i => ?_) u
    · simp only [liftTailPerm_zero, true_iff]
      exact ⟨0, rfl⟩
    · simp only [liftTailPerm_succ, Fin.succ_inj, L.fixed_iff]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a.succ, rfl⟩
      · rintro ⟨a, ha⟩
        refine Fin.cases (fun h0 => False.elim (Fin.succ_ne_zero _ h0.symm))
          (fun b hb => ⟨b, Fin.succ_inj.mp hb⟩) a ha

def unprependUnpaired {j r : ℕ} (L : PartialPairing (j + 1) (r + 1))
    (h0 : L.mate 0 = 0) : PartialPairing j r where
  unpaired b :=
    have hb_pos : L.unpaired b.succ ≠ 0 := by
      have h0_mem := (L.fixed_iff 0).mp h0
      rcases h0_mem with ⟨a₀, ha₀⟩
      have ha₀_eq : a₀ = 0 := by
        by_contra hne
        have hpos : 0 < a₀ := Fin.pos_of_ne_zero hne
        have hlt := L.strictMono_unpaired hpos
        rw [ha₀] at hlt
        exact Nat.not_lt_zero _ hlt
      subst ha₀_eq
      exact ne_of_gt (ha₀ ▸ L.strictMono_unpaired (Fin.succ_pos b))
    (L.unpaired b.succ).pred hb_pos
  strictMono_unpaired b₁ b₂ hb := by
    dsimp only
    rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
    exact L.strictMono_unpaired (Fin.succ_lt_succ_iff.mpr hb)
  mate := (Equiv.Perm.decomposeFin L.mate).2
  involutive i := by
    have h_lift := liftTailPerm_decomposeFin_snd h0
    have h_succ := congrArg (fun p : Equiv.Perm (Fin (j + 1)) => p (p i.succ)) h_lift
    simp only [liftTailPerm_succ, L.mate_mate] at h_succ
    exact Fin.succ_inj.mp h_succ
  fixed_iff i := by
    have h_lift := liftTailPerm_decomposeFin_snd h0
    have h_app : ((Equiv.Perm.decomposeFin L.mate).2 i).succ = L.mate i.succ :=
      (liftTailPerm_succ _ i).symm.trans (congrArg (fun p => p i.succ) h_lift)
    have h0_eq : L.unpaired 0 = 0 := by
      rcases (L.fixed_iff 0).mp h0 with ⟨a₀, ha₀⟩
      have ha₀_z : a₀ = 0 := by
        by_contra hne
        have hlt := L.strictMono_unpaired (Fin.pos_of_ne_zero hne)
        rw [ha₀] at hlt
        exact Nat.not_lt_zero _ hlt
      exact ha₀_z ▸ ha₀
    rw [← Fin.succ_inj, h_app, L.fixed_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine Fin.cases (fun hz => False.elim (Fin.succ_ne_zero i (hz.symm.trans h0_eq)))
        (fun b hb => ⟨b, ?_⟩) a ha
      dsimp only
      rw [← Fin.succ_inj, Fin.succ_pred, hb]
    · rintro ⟨b, rfl⟩
      refine ⟨b.succ, ?_⟩
      dsimp only
      exact (Fin.succ_pred _ _).symm

lemma prependUnpaired_InternalChord_equiv_aux {j r : ℕ} (L : PartialPairing j r)
    (u : Fin (j + 1)) :
    u < (prependUnpaired L).mate u ↔ ∃ i : Fin j, u = i.succ ∧ i < L.mate i := by
  refine Fin.cases ?_ (fun i => ?_) u
  · simp only [prependUnpaired, liftTailPerm_zero, lt_self_iff_false, false_iff]
    rintro ⟨x, hx, _⟩
    exact Fin.succ_ne_zero x hx.symm
  · simp only [prependUnpaired, liftTailPerm_succ, Fin.succ_lt_succ_iff, Fin.succ_inj]
    exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨i', hi', h⟩ => hi' ▸ h⟩

def prependUnpairedChordEquiv {j r : ℕ} (L : PartialPairing j r) :
    L.InternalChord ≃ (prependUnpaired L).InternalChord where
  toFun c := ⟨c.1.succ, by simpa [prependUnpaired] using c.2⟩
  invFun c :=
    have hc0 : c.1 ≠ 0 := by
      intro h0
      have hlt := c.2
      rw [h0] at hlt
      simp [prependUnpaired] at hlt
    ⟨c.1.pred hc0, by
      have hlt := c.2
      have hs : (c.1.pred hc0).succ = c.1 := Fin.succ_pred c.1 hc0
      rw [← hs] at hlt
      change (c.1.pred hc0).succ < (L.mate (c.1.pred hc0)).succ at hlt
      exact Fin.succ_lt_succ_iff.mp hlt⟩
  left_inv c := by ext; simp
  right_inv c := by ext; simp

lemma partialCross_prependUnpaired {j r : ℕ} (L : PartialPairing j r) :
    (prependUnpaired L).partialCross = L.partialCross := by
  have h_int : (prependUnpaired L).internalCross = L.internalCross := by
    dsimp [internalCross]
    refine Finset.card_bij
      (fun uv huv =>
        have hu0 : uv.1 ≠ 0 := by
          intro h0
          rcases Finset.mem_filter.mp huv with ⟨_, _, h2, _⟩
          rw [h0] at h2
          simp [prependUnpaired] at h2
        have hv0 : uv.2 ≠ 0 := by
          intro h0
          rcases Finset.mem_filter.mp huv with ⟨_, h1, _, _⟩
          rw [h0] at h1
          exact Nat.not_lt_zero _ h1
        (uv.1.pred hu0, uv.2.pred hv0))
      (fun uv huv => ?_)
      (fun a ha b hb hab => ?_)
      (fun pq hpq => ⟨(pq.1.succ, pq.2.succ), ?_, by ext <;> simp⟩)
    · rcases Finset.mem_filter.mp huv with ⟨_, h1, h2, h3⟩
      have hu0 : uv.1 ≠ 0 := by
        intro h0; rw [h0] at h2; simp [prependUnpaired] at h2
      have hv0 : uv.2 ≠ 0 := by
        intro h0; rw [h0] at h1; exact Nat.not_lt_zero _ h1
      have hsu : (uv.1.pred hu0).succ = uv.1 := Fin.succ_pred uv.1 hu0
      have hsv : (uv.2.pred hv0).succ = uv.2 := Fin.succ_pred uv.2 hv0
      rw [← hsu, ← hsv] at h1 h2 h3
      simp only [prependUnpaired, liftTailPerm_succ, Fin.succ_lt_succ_iff] at h1 h2 h3
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩
    · have h1 := (Prod.mk.inj hab).1
      have h2 := (Prod.mk.inj hab).2
      ext1
      · exact Fin.succ_inj.mp (by simpa using congrArg Fin.succ h1)
      · exact Fin.succ_inj.mp (by simpa using congrArg Fin.succ h2)
    · rcases Finset.mem_filter.mp hpq with ⟨_, h1, h2, h3⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [prependUnpaired, h1, h2, h3]
  have h_open : (prependUnpaired L).openCross = L.openCross := by
    dsimp [openCross]
    refine Finset.card_bij
      (fun ca hca =>
        have hc0 : ca.1 ≠ 0 := by
          intro h0
          rcases Finset.mem_filter.mp hca with ⟨_, _, h2⟩
          rw [h0] at h2
          simp [prependUnpaired] at h2
        have ha0 : ca.2 ≠ 0 := by
          intro h0
          rcases Finset.mem_filter.mp hca with ⟨_, h1, _⟩
          rw [h0] at h1
          simp [prependUnpaired] at h1
        (ca.1.pred hc0, ca.2.pred ha0))
      (fun ca hca => ?_)
      (fun a ha b hb hab => ?_)
      (fun ia hia => ⟨(ia.1.succ, ia.2.succ), ?_, by ext <;> simp⟩)
    · rcases Finset.mem_filter.mp hca with ⟨_, h1, h2⟩
      have hc0 : ca.1 ≠ 0 := by
        intro h0; rw [h0] at h2; simp [prependUnpaired] at h2
      have ha0 : ca.2 ≠ 0 := by
        intro h0; rw [h0] at h1; simp [prependUnpaired] at h1
      have hsc : (ca.1.pred hc0).succ = ca.1 := Fin.succ_pred ca.1 hc0
      have hsa : (ca.2.pred ha0).succ = ca.2 := Fin.succ_pred ca.2 ha0
      rw [← hsc, ← hsa] at h1 h2
      simp only [prependUnpaired, Fin.cons_succ, liftTailPerm_succ, Fin.succ_lt_succ_iff] at h1 h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    · have h1 := (Prod.mk.inj hab).1
      have h2 := (Prod.mk.inj hab).2
      ext1
      · exact Fin.succ_inj.mp (by simpa using congrArg Fin.succ h1)
      · exact Fin.succ_inj.mp (by simpa using congrArg Fin.succ h2)
    · rcases Finset.mem_filter.mp hia with ⟨_, h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [prependUnpaired, h1, h2]
  dsimp [partialCross]
  rw [h_int, h_open]

def prependPaired {j r : ℕ} (L' : PartialPairing j (r + 1)) (a₀ : Fin (r + 1)) :
    PartialPairing (j + 1) r where
  unpaired b := (L'.unpaired (a₀.succAbove b)).succ
  strictMono_unpaired b₁ b₂ hb :=
    Fin.succ_lt_succ_iff.mpr (L'.strictMono_unpaired (Fin.succAbove_lt_succAbove_iff.mpr hb))
  mate := Equiv.swap 0 (L'.unpaired a₀).succ * liftTailPerm L'.mate
  involutive u := by
    let i₀ := L'.unpaired a₀
    have hi₀_fix : L'.mate i₀ = i₀ := L'.mate_unpaired a₀
    refine Fin.cases ?_ (fun i => ?_) u
    · change (Equiv.swap 0 i₀.succ) (liftTailPerm L'.mate
        ((Equiv.swap 0 i₀.succ) (liftTailPerm L'.mate 0))) = 0
      simp [i₀, hi₀_fix]
    · by_cases hi : i = i₀
      · subst hi
        change (Equiv.swap 0 i₀.succ) (liftTailPerm L'.mate
          ((Equiv.swap 0 i₀.succ) (liftTailPerm L'.mate i₀.succ))) = i₀.succ
        simp [i₀, hi₀_fix]
      · have hmi : L'.mate i ≠ i₀ := fun hc =>
          hi (by rw [← L'.mate_mate i, hc, hi₀_fix])
        have hs1 : (L'.mate i).succ ≠ 0 := Fin.succ_ne_zero _
        have hs2 : (L'.mate i).succ ≠ i₀.succ := Fin.succ_inj.ne.mpr hmi
        have hs3 : i.succ ≠ 0 := Fin.succ_ne_zero _
        have hs4 : i.succ ≠ i₀.succ := Fin.succ_inj.ne.mpr hi
        change (Equiv.swap 0 i₀.succ) (liftTailPerm L'.mate
          ((Equiv.swap 0 i₀.succ) (liftTailPerm L'.mate i.succ))) = i.succ
        rw [liftTailPerm_succ, Equiv.swap_apply_of_ne_of_ne hs1 hs2,
            liftTailPerm_succ, L'.mate_mate, Equiv.swap_apply_of_ne_of_ne hs3 hs4]
  fixed_iff u := by
    let i₀ := L'.unpaired a₀
    have hi₀_fix : L'.mate i₀ = i₀ := L'.mate_unpaired a₀
    refine Fin.cases ?_ (fun i => ?_) u
    · constructor
      · intro h0
        change (Equiv.swap 0 i₀.succ) (liftTailPerm L'.mate 0) = 0 at h0
        simp only [liftTailPerm_zero, Equiv.swap_apply_left] at h0
        exact False.elim (Fin.succ_ne_zero _ h0)
      · rintro ⟨b, hb⟩
        exact False.elim (Fin.succ_ne_zero _ hb)
    · by_cases hi : i = i₀
      · subst hi
        constructor
        · intro hh
          change (Equiv.swap 0 i₀.succ) (liftTailPerm L'.mate i₀.succ) = i₀.succ at hh
          simp only [liftTailPerm_succ, hi₀_fix, Equiv.swap_apply_right] at hh
          exact False.elim (Fin.succ_ne_zero _ hh.symm)
        · rintro ⟨b, hb⟩
          have h_eq := L'.unpaired_injective (Fin.succ_inj.mp hb)
          exact False.elim (Fin.succAbove_ne a₀ b h_eq)
      · have hmi : L'.mate i ≠ i₀ := fun hc =>
          hi (by rw [← L'.mate_mate i, hc, hi₀_fix])
        have hs1 : (L'.mate i).succ ≠ 0 := Fin.succ_ne_zero _
        have hs2 : (L'.mate i).succ ≠ i₀.succ := Fin.succ_inj.ne.mpr hmi
        have h_eval : (Equiv.swap 0 i₀.succ * liftTailPerm L'.mate) i.succ = (L'.mate i).succ := by
          change (Equiv.swap 0 i₀.succ) (liftTailPerm L'.mate i.succ) = _
          rw [liftTailPerm_succ, Equiv.swap_apply_of_ne_of_ne hs1 hs2]
        rw [h_eval, Fin.succ_inj, L'.fixed_iff]
        constructor
        · rintro ⟨a, rfl⟩
          have ha_ne : a ≠ a₀ := fun hc => hi (hc ▸ rfl)
          rcases Fin.exists_succAbove_eq ha_ne with ⟨b, rfl⟩
          exact ⟨b, rfl⟩
        · rintro ⟨b, hb⟩
          exact ⟨a₀.succAbove b, Fin.succ_inj.mp hb⟩

end PartialPairing

namespace PartialPairing

lemma prependPaired_mate_zero {j r : ℕ} (L' : PartialPairing j (r + 1)) (a₀ : Fin (r + 1)) :
    (prependPaired L' a₀).mate 0 = (L'.unpaired a₀).succ := by
  change (Equiv.swap 0 (L'.unpaired a₀).succ) (liftTailPerm L'.mate 0) = _
  simp

lemma prependPaired_mate_unpaired_succ {j r : ℕ} (L' : PartialPairing j (r + 1))
    (a₀ : Fin (r + 1)) :
    (prependPaired L' a₀).mate (L'.unpaired a₀).succ = 0 := by
  change (Equiv.swap 0 (L'.unpaired a₀).succ) (liftTailPerm L'.mate (L'.unpaired a₀).succ) = 0
  simp [L'.mate_unpaired a₀]

lemma prependPaired_mate_succ_of_ne {j r : ℕ} (L' : PartialPairing j (r + 1))
    (a₀ : Fin (r + 1)) {i : Fin j} (hi : i ≠ L'.unpaired a₀) :
    (prependPaired L' a₀).mate i.succ = (L'.mate i).succ := by
  have hmi : L'.mate i ≠ L'.unpaired a₀ := fun hc =>
    hi (by rw [← L'.mate_mate i, hc, L'.mate_unpaired a₀])
  change (Equiv.swap 0 (L'.unpaired a₀).succ) (liftTailPerm L'.mate i.succ) = _
  rw [liftTailPerm_succ,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_inj.ne.mpr hmi)]

def unprependPaired {j r : ℕ} (L : PartialPairing (j + 1) r) (h0 : L.mate 0 ≠ 0) :
    PartialPairing j (r + 1) × Fin (r + 1) :=
  let i₀ : Fin j := (L.mate 0).pred h0
  have hi₀_succ : i₀.succ = L.mate 0 := Fin.succ_pred (L.mate 0) h0
  have hub_ne0 : ∀ b : Fin r, L.unpaired b ≠ 0 := fun b hb =>
    h0 (by rw [← hb, L.mate_unpaired b])
  let u_tail : Fin r → Fin j := fun b => (L.unpaired b).pred (hub_ne0 b)
  have hu_strict : StrictMono u_tail := fun b₁ b₂ hb => by
    dsimp [u_tail]
    rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
    exact L.strictMono_unpaired hb
  have hu_ne_i₀ : ∀ b : Fin r, u_tail b ≠ i₀ := fun b hc => by
    have hs : L.unpaired b = L.mate 0 := by
      rw [← Fin.succ_pred (L.unpaired b) (hub_ne0 b), ← hi₀_succ]
      exact congrArg Fin.succ hc
    have hm := L.mate_unpaired b
    rw [hs, L.mate_mate] at hm
    exact h0 hm.symm
  let S_lt : Finset (Fin r) := Finset.univ.filter (fun b : Fin r => u_tail b < i₀)
  let a₀ : Fin (r + 1) :=
    ⟨S_lt.card, Nat.lt_succ_of_le ((Finset.card_le_univ S_lt).trans_eq (Fintype.card_fin r))⟩
  have h_lt_iff : ∀ b : Fin r, u_tail b < i₀ ↔ (b : ℕ) < (a₀ : ℕ) := by
    intro b
    dsimp [a₀]
    constructor
    · intro hlt
      have h_sub : Finset.Iic b ⊆ S_lt := fun c hc =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (hu_strict.monotone (Finset.mem_Iic.mp hc)) hlt⟩
      have h_card := Finset.card_le_card h_sub
      rw [Fin.card_Iic] at h_card
      omega
    · intro hlt_card
      by_contra h_nlt
      have hgt : i₀ < u_tail b :=
        (lt_or_gt_of_ne (hu_ne_i₀ b)).resolve_left h_nlt
      have h_sub : S_lt ⊆ Finset.Iio b := fun c hc =>
        Finset.mem_Iio.mpr (hu_strict.lt_iff_lt.mp (lt_trans (Finset.mem_filter.mp hc).2 hgt))
      have h_card := Finset.card_le_card h_sub
      rw [Fin.card_Iio] at h_card
      omega
  let m_comb : Equiv.Perm (Fin (j + 1)) := Equiv.swap 0 i₀.succ * L.mate
  have hm_zero : m_comb 0 = 0 := by
    change (Equiv.swap 0 i₀.succ) (L.mate 0) = 0
    rw [← hi₀_succ, Equiv.swap_apply_right]
  have hm_lift : liftTailPerm (Equiv.Perm.decomposeFin m_comb).2 = m_comb :=
    liftTailPerm_decomposeFin_snd hm_zero
  let L' : PartialPairing j (r + 1) :=
    { unpaired := a₀.insertNth i₀ u_tail
      strictMono_unpaired := fun x y hxy => by
        by_cases hx : x = a₀
        · subst hx
          have hy_ne : y ≠ a₀ := ne_of_gt hxy
          rcases Fin.exists_succAbove_eq hy_ne with ⟨b, rfl⟩
          rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have h_nlt : ¬ (b : ℕ) < (a₀ : ℕ) := by
            have h_sa : a₀ < a₀.succAbove b := hxy
            rcases lt_or_ge (Fin.castSucc b) a₀ with hcb | hcb
            · rw [Fin.succAbove_of_castSucc_lt a₀ b hcb] at h_sa
              exact False.elim (lt_asymm hcb h_sa)
            · exact not_lt.mpr (Fin.le_iff_val_le_val.mp hcb)
          exact (lt_or_gt_of_ne (hu_ne_i₀ b)).resolve_left
            (fun hc => h_nlt ((h_lt_iff b).mp hc))
        · rcases Fin.exists_succAbove_eq hx with ⟨b₁, rfl⟩
          by_cases hy : y = a₀
          · subst hy
            rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
            have h_cb : Fin.castSucc b₁ < a₀ := by
              rcases lt_or_ge (Fin.castSucc b₁) a₀ with hcb | hcb
              · exact hcb
              · rw [Fin.succAbove_of_le_castSucc a₀ b₁ hcb] at hxy
                exact False.elim (not_lt_of_ge
                  (le_trans hcb (Fin.castSucc_lt_succ (i := b₁)).le) hxy)
            exact (h_lt_iff b₁).mpr h_cb
          · rcases Fin.exists_succAbove_eq hy with ⟨b₂, rfl⟩
            rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
            exact hu_strict (Fin.succAbove_lt_succAbove_iff.mp hxy)
      mate := (Equiv.Perm.decomposeFin m_comb).2
      involutive := fun i => by
        have h_app : ∀ k : Fin j,
            ((Equiv.Perm.decomposeFin m_comb).2 k).succ = m_comb k.succ := fun k =>
          (liftTailPerm_succ _ k).symm.trans (congrArg (fun p => p k.succ) hm_lift)
        have hm_inv : ∀ u : Fin (j + 1), m_comb (m_comb u) = u := by
          intro u
          by_cases hu0 : u = 0
          · subst hu0; rw [hm_zero, hm_zero]
          · by_cases hui : u = i₀.succ
            · subst hui
              have hmi : m_comb i₀.succ = i₀.succ := by
                change (Equiv.swap 0 i₀.succ) (L.mate i₀.succ) = i₀.succ
                rw [hi₀_succ, L.mate_mate, Equiv.swap_apply_left]
              rw [hmi, hmi]
            · have hlu_ne0 : L.mate u ≠ 0 := fun hc =>
                hui (by rw [← L.mate_mate u, hc, ← hi₀_succ])
              have hlu_nei : L.mate u ≠ i₀.succ := fun hc =>
                hu0 (by rw [← L.mate_mate u, hc, hi₀_succ, L.mate_mate])
              have hmu : m_comb u = L.mate u := by
                change (Equiv.swap 0 i₀.succ) (L.mate u) = L.mate u
                exact Equiv.swap_apply_of_ne_of_ne hlu_ne0 hlu_nei
              rw [hmu]
              change (Equiv.swap 0 i₀.succ) (L.mate (L.mate u)) = u
              rw [L.mate_mate, Equiv.swap_apply_of_ne_of_ne hu0 hui]
        exact Fin.succ_inj.mp ((h_app _).trans ((congrArg m_comb (h_app i)).trans (hm_inv i.succ)))
      fixed_iff := fun i => by
        have h_app : ((Equiv.Perm.decomposeFin m_comb).2 i).succ = m_comb i.succ :=
          (liftTailPerm_succ _ i).symm.trans (congrArg (fun p => p i.succ) hm_lift)
        rw [← Fin.succ_inj, h_app]
        by_cases hi : i = i₀
        · subst hi
          have hmi : m_comb i₀.succ = i₀.succ := by
            change (Equiv.swap 0 i₀.succ) (L.mate i₀.succ) = i₀.succ
            rw [hi₀_succ, L.mate_mate, Equiv.swap_apply_left]
          simp only [hmi, true_iff]
          exact ⟨a₀, by simp⟩
        · have hli_ne0 : L.mate i.succ ≠ 0 := fun hc =>
            hi (Fin.succ_inj.mp (by rw [← L.mate_mate i.succ, hc, ← hi₀_succ]))
          have hli_nei : L.mate i.succ ≠ i₀.succ := fun hc =>
            Fin.succ_ne_zero i (by rw [← L.mate_mate i.succ, hc, hi₀_succ, L.mate_mate])
          have hmi : m_comb i.succ = L.mate i.succ := by
            change (Equiv.swap 0 i₀.succ) (L.mate i.succ) = L.mate i.succ
            exact Equiv.swap_apply_of_ne_of_ne hli_ne0 hli_nei
          rw [hmi, L.fixed_iff]
          constructor
          · rintro ⟨b, hb⟩
            refine ⟨a₀.succAbove b, ?_⟩
            rw [Fin.insertNth_apply_succAbove]
            dsimp [u_tail]
            exact Fin.succ_inj.mp ((Fin.succ_pred _ _).trans hb)
          · rintro ⟨a, ha⟩
            have ha_ne : a ≠ a₀ := fun hc => by
              rw [hc, Fin.insertNth_apply_same] at ha
              exact hi ha.symm
            rcases Fin.exists_succAbove_eq ha_ne with ⟨b, rfl⟩
            rw [Fin.insertNth_apply_succAbove] at ha
            exact ⟨b, (Fin.succ_pred _ _).symm.trans (congrArg Fin.succ ha)⟩ }
  (L', a₀)

end PartialPairing

namespace PartialPairing

lemma prependPaired_unprependPaired {j r : ℕ} (L : PartialPairing (j + 1) r)
    (h0 : L.mate 0 ≠ 0) :
    prependPaired (unprependPaired L h0).1 (unprependPaired L h0).2 = L := by
  let p := unprependPaired L h0
  let i₀ : Fin j := (L.mate 0).pred h0
  have hi₀_succ : i₀.succ = L.mate 0 := Fin.succ_pred (L.mate 0) h0
  have hp_unp : p.1.unpaired p.2 = i₀ := by
    dsimp [p, unprependPaired]
    exact Fin.insertNth_apply_same _ _ _
  let m_comb : Equiv.Perm (Fin (j + 1)) := Equiv.swap 0 i₀.succ * L.mate
  have hm_zero : m_comb 0 = 0 := by
    change (Equiv.swap 0 i₀.succ) (L.mate 0) = 0
    rw [← hi₀_succ, Equiv.swap_apply_right]
  have hm_lift : liftTailPerm (Equiv.Perm.decomposeFin m_comb).2 = m_comb :=
    liftTailPerm_decomposeFin_snd hm_zero
  refine ext_mate ?_
  dsimp [prependPaired]
  rw [hp_unp]
  change Equiv.swap 0 i₀.succ * liftTailPerm (Equiv.Perm.decomposeFin m_comb).2 = L.mate
  rw [hm_lift]
  apply Equiv.Perm.ext
  intro u
  change (Equiv.swap 0 i₀.succ) ((Equiv.swap 0 i₀.succ) (L.mate u)) = L.mate u
  exact Equiv.swap_apply_self _ _ _

lemma unprependPaired_prependPaired {j r : ℕ} (L' : PartialPairing j (r + 1))
    (a₀ : Fin (r + 1)) :
    unprependPaired (prependPaired L' a₀)
      (by rw [prependPaired_mate_zero]; exact Fin.succ_ne_zero _) = (L', a₀) := by
  let L := prependPaired L' a₀
  have h0 : L.mate 0 ≠ 0 := by
    dsimp [L]
    rw [prependPaired_mate_zero]
    exact Fin.succ_ne_zero _
  have h_rec := prependPaired_unprependPaired L h0
  let p := unprependPaired L h0
  have hL_eq : p.1 = L' := by
    refine ext_mate ?_
    apply Equiv.Perm.ext
    intro i
    have h_i₀ : (L.mate 0).pred h0 = L'.unpaired a₀ := by
      dsimp [L]
      simp [prependPaired_mate_zero]
    have hp_unp : p.1.unpaired p.2 = L'.unpaired a₀ := by
      dsimp [p, unprependPaired]
      rw [Fin.insertNth_apply_same, h_i₀]
    by_cases hi : i = L'.unpaired a₀
    · subst hi
      rw [← hp_unp, p.1.mate_unpaired, hp_unp, L'.mate_unpaired]
    · have hi_p : i ≠ p.1.unpaired p.2 := by rwa [hp_unp]
      have hm1 := prependPaired_mate_succ_of_ne p.1 p.2 hi_p
      have hm2 := prependPaired_mate_succ_of_ne L' a₀ hi
      have h_eq_m : (prependPaired p.1 p.2).mate i.succ = L.mate i.succ := by
        rw [h_rec]
      exact Fin.succ_inj.mp (hm1.symm.trans (h_eq_m.trans hm2))
  have ha_eq : p.2 = a₀ := by
    have h_i₀ : (L.mate 0).pred h0 = L'.unpaired a₀ := by
      dsimp [L]
      simp [prependPaired_mate_zero]
    have hp_unp : p.1.unpaired p.2 = L'.unpaired a₀ := by
      dsimp [p, unprependPaired]
      rw [Fin.insertNth_apply_same, h_i₀]
    rw [hL_eq] at hp_unp
    exact L'.unpaired_injective hp_unp
  exact Prod.ext hL_eq ha_eq

def partialPairingSuccZeroEquiv (j : ℕ) :
    (PartialPairing j 1 × Fin 1) ≃ PartialPairing (j + 1) 0 where
  toFun pa := prependPaired pa.1 pa.2
  invFun L := unprependPaired L (fun h0 => by
    rcases (L.fixed_iff 0).mp h0 with ⟨a, _⟩
    exact Fin.elim0 a)
  left_inv pa := unprependPaired_prependPaired pa.1 pa.2
  right_inv L := prependPaired_unprependPaired L _

def partialPairingSuccSuccEquiv (j r : ℕ) :
    PartialPairing j r ⊕ (PartialPairing j (r + 2) × Fin (r + 2)) ≃
      PartialPairing (j + 1) (r + 1) where
  toFun
    | Sum.inl L => prependUnpaired L
    | Sum.inr pa => prependPaired pa.1 pa.2
  invFun L :=
    if h0 : L.mate 0 = 0 then
      Sum.inl (unprependUnpaired L h0)
    else
      Sum.inr (unprependPaired L h0)
  left_inv x := by
    rcases x with L | ⟨L', a₀⟩
    · have h0 : (prependUnpaired L).mate 0 = 0 := by simp [prependUnpaired]
      dsimp only
      rw [dite_eq_left h0]
      refine congrArg Sum.inl (ext_mate ?_)
      dsimp [unprependUnpaired, prependUnpaired, liftTailPerm]
      rw [Equiv.apply_symm_apply]
    · have h0 : (prependPaired L' a₀).mate 0 ≠ 0 := by
        rw [prependPaired_mate_zero]
        exact Fin.succ_ne_zero _
      dsimp only
      rw [dite_eq_right h0, unprependPaired_prependPaired]
  right_inv L := by
    dsimp only
    split_ifs with h0
    · refine ext_mate ?_
      exact liftTailPerm_decomposeFin_snd h0
    · exact prependPaired_unprependPaired L h0

def prependPairedChordEquiv {j r : ℕ} (L' : PartialPairing j (r + 1)) (a₀ : Fin (r + 1)) :
    Unit ⊕ L'.InternalChord ≃ (prependPaired L' a₀).InternalChord where
  toFun
    | Sum.inl () => ⟨0, by rw [prependPaired_mate_zero]; exact Fin.succ_pos _⟩
    | Sum.inr c =>
      have hc_ne : c.1 ≠ L'.unpaired a₀ := fun hc => by
        have hlt := c.2
        rw [hc, L'.mate_unpaired] at hlt
        exact lt_irrefl _ hlt
      ⟨c.1.succ, by
        rw [prependPaired_mate_succ_of_ne L' a₀ hc_ne]
        exact Fin.succ_lt_succ_iff.mpr c.2⟩
  invFun u :=
    if hu0 : u.1 = 0 then
      Sum.inl ()
    else
      Sum.inr ⟨u.1.pred hu0, by
        have hlt := u.2
        have hsu : (u.1.pred hu0).succ = u.1 := Fin.succ_pred u.1 hu0
        have hne : u.1.pred hu0 ≠ L'.unpaired a₀ := fun hc => by
          rw [← hsu, hc, prependPaired_mate_unpaired_succ] at hlt
          exact Nat.not_lt_zero _ hlt
        rw [← hsu, prependPaired_mate_succ_of_ne L' a₀ hne] at hlt
        exact Fin.succ_lt_succ_iff.mp hlt⟩
  left_inv x := by
    rcases x with ⟨⟩ | c
    · simp
    · simp only [Fin.succ_ne_zero, ↓reduceDIte]
      exact congrArg Sum.inr (Subtype.ext (by simp))
  right_inv u := by
    by_cases hu0 : u.1 = 0
    · simp only [hu0, ↓reduceDIte]
      apply Subtype.ext
      exact hu0.symm
    · simp only [hu0, ↓reduceDIte]
      apply Subtype.ext
      exact Fin.succ_pred u.1 hu0

end PartialPairing

namespace PartialPairing

lemma partialCross_prependPaired {j r : ℕ} (L' : PartialPairing j (r + 1)) (a₀ : Fin (r + 1)) :
    (prependPaired L' a₀).partialCross = L'.partialCross + (a₀ : ℕ) := by
  let i₀ := L'.unpaired a₀
  let C_cross : Finset (Fin j) := Finset.univ.filter (fun c : Fin j => c < i₀ ∧ i₀ < L'.mate c)
  let C_rest : Finset (Fin j × Fin r) := Finset.univ.filter (fun cb : Fin j × Fin r =>
    cb.1 < L'.unpaired (a₀.succAbove cb.2) ∧ L'.unpaired (a₀.succAbove cb.2) < L'.mate cb.1)
  have h_int : (prependPaired L' a₀).internalCross = C_cross.card + L'.internalCross := by
    let S_int := Finset.univ.filter (fun uv : Fin (j + 1) × Fin (j + 1) =>
      uv.1 < uv.2 ∧ uv.2 < (prependPaired L' a₀).mate uv.1 ∧
        (prependPaired L' a₀).mate uv.1 < (prependPaired L' a₀).mate uv.2)
    have h_card_split := (Finset.card_filter_add_card_filter_not
      (s := S_int) (p := fun uv : Fin (j + 1) × Fin (j + 1) => uv.1 = 0)).symm
    have h1 : (S_int.filter (fun uv => uv.1 = 0)).card = C_cross.card := by
      refine Finset.card_bij
        (fun uv huv =>
          have hv0 : uv.2 ≠ 0 := by
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp huv).1 with ⟨_, hlt, _, _⟩
            exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt)
          uv.2.pred hv0)
        (fun uv huv => ?_)
        (fun a ha b hb hab => ?_)
        (fun c hc => ⟨(0, c.succ), ?_, by simp⟩)
      · rcases Finset.mem_filter.mp huv with ⟨hS, hu0⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hlt1, hlt2, hlt3⟩
        have hv0 : uv.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt1)
        have hsv : (uv.2.pred hv0).succ = uv.2 := Fin.succ_pred uv.2 hv0
        rw [hu0, prependPaired_mate_zero, ← hsv] at hlt2 hlt3
        have hc_lt : uv.2.pred hv0 < i₀ := Fin.succ_lt_succ_iff.mp hlt2
        have hc_ne : uv.2.pred hv0 ≠ i₀ := ne_of_lt hc_lt
        rw [prependPaired_mate_succ_of_ne L' a₀ hc_ne] at hlt3
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_lt, Fin.succ_lt_succ_iff.mp hlt3⟩
      · have ha0 : a.1 = 0 := (Finset.mem_filter.mp ha).2
        have hb0 : b.1 = 0 := (Finset.mem_filter.mp hb).2
        ext1
        · exact ha0.trans hb0.symm
        · exact Fin.succ_inj.mp (by simpa using congrArg Fin.succ hab)
      · rcases Finset.mem_filter.mp hc with ⟨_, hc1, hc2⟩
        have hc_ne : c ≠ i₀ := ne_of_lt hc1
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_pos c, ?_, ?_⟩, rfl⟩
        · rw [prependPaired_mate_zero]
          exact Fin.succ_lt_succ_iff.mpr hc1
        · rw [prependPaired_mate_zero, prependPaired_mate_succ_of_ne L' a₀ hc_ne]
          exact Fin.succ_lt_succ_iff.mpr hc2
    have h2 : (S_int.filter (fun uv => ¬ uv.1 = 0)).card = L'.internalCross := by
      dsimp [internalCross]
      refine Finset.card_bij
        (fun uv huv =>
          have hu0 : uv.1 ≠ 0 := (Finset.mem_filter.mp huv).2
          have hv0 : uv.2 ≠ 0 := by
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp huv).1 with ⟨_, hlt, _, _⟩
            exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt)
          (uv.1.pred hu0, uv.2.pred hv0))
        (fun uv huv => ?_)
        (fun a ha b hb hab => ?_)
        (fun pq hpq => ⟨(pq.1.succ, pq.2.succ), ?_, by ext <;> simp⟩)
      · rcases Finset.mem_filter.mp huv with ⟨hS, hu0⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hlt1, hlt2, hlt3⟩
        have hv0 : uv.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt1)
        have hsu : (uv.1.pred hu0).succ = uv.1 := Fin.succ_pred uv.1 hu0
        have hsv : (uv.2.pred hv0).succ = uv.2 := Fin.succ_pred uv.2 hv0
        rw [← hsu, ← hsv] at hlt1 hlt2 hlt3
        have hu_ne_i₀ : uv.1.pred hu0 ≠ i₀ := fun hc => by
          rw [hc, prependPaired_mate_unpaired_succ] at hlt2
          exact Nat.not_lt_zero _ hlt2
        have hv_ne_i₀ : uv.2.pred hv0 ≠ i₀ := fun hc => by
          rw [hc, prependPaired_mate_unpaired_succ] at hlt3
          exact Nat.not_lt_zero _ hlt3
        rw [prependPaired_mate_succ_of_ne L' a₀ hu_ne_i₀] at hlt2 hlt3
        rw [prependPaired_mate_succ_of_ne L' a₀ hv_ne_i₀] at hlt3
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_lt_succ_iff.mp hlt1, Fin.succ_lt_succ_iff.mp hlt2,
          Fin.succ_lt_succ_iff.mp hlt3⟩
      · have h1' := (Prod.mk.inj hab).1
        have h2' := (Prod.mk.inj hab).2
        ext1
        · exact Fin.succ_inj.mp (by simpa using congrArg Fin.succ h1')
        · exact Fin.succ_inj.mp (by simpa using congrArg Fin.succ h2')
      · rcases Finset.mem_filter.mp hpq with ⟨_, hlt1, hlt2, hlt3⟩
        have hp_ne : pq.1 ≠ i₀ := fun hc => by
          rw [hc] at hlt1 hlt2
          rw [L'.mate_unpaired] at hlt2
          exact lt_asymm hlt1 hlt2
        have hq_ne : pq.2 ≠ i₀ := fun hc => by
          rw [hc] at hlt2 hlt3
          rw [L'.mate_unpaired] at hlt3
          exact lt_asymm hlt2 hlt3
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_lt_succ_iff.mpr hlt1, ?_, ?_⟩, Fin.succ_ne_zero _⟩
        · rw [prependPaired_mate_succ_of_ne L' a₀ hp_ne]
          exact Fin.succ_lt_succ_iff.mpr hlt2
        · rw [prependPaired_mate_succ_of_ne L' a₀ hp_ne,
              prependPaired_mate_succ_of_ne L' a₀ hq_ne]
          exact Fin.succ_lt_succ_iff.mpr hlt3
    change S_int.card = _
    rw [h_card_split, h1, h2]
  have h_open : (prependPaired L' a₀).openCross = (a₀ : ℕ) + C_rest.card := by
    let S_open := Finset.univ.filter (fun ub : Fin (j + 1) × Fin r =>
      ub.1 < (prependPaired L' a₀).unpaired ub.2 ∧
        (prependPaired L' a₀).unpaired ub.2 < (prependPaired L' a₀).mate ub.1)
    have h_card_split := (Finset.card_filter_add_card_filter_not
      (s := S_open) (p := fun ub : Fin (j + 1) × Fin r => ub.1 = 0)).symm
    have h1 : (S_open.filter (fun ub => ub.1 = 0)).card = (a₀ : ℕ) := by
      have ha₀_le : (a₀ : ℕ) ≤ r := Nat.le_of_lt_succ a₀.isLt
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (a₀ : ℕ))))
        (fun ub hub => ⟨(ub.2 : ℕ), ?_⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => ?_)
        (fun k _ => ⟨(0, ⟨k.val, lt_of_lt_of_le k.isLt ha₀_le⟩), ?_, by ext; rfl⟩)).trans
        (Finset.card_fin (a₀ : ℕ))
      · rcases Finset.mem_filter.mp hub with ⟨hS, hu0⟩
        rcases Finset.mem_filter.mp hS with ⟨_, _, hlt2⟩
        rw [hu0, prependPaired_mate_zero] at hlt2
        have h_sa : a₀.succAbove ub.2 < a₀ :=
          L'.strictMono_unpaired.lt_iff_lt.mp (Fin.succ_lt_succ_iff.mp hlt2)
        rcases lt_or_ge (Fin.castSucc ub.2) a₀ with hcb | hcb
        · exact hcb
        · rw [Fin.succAbove_of_le_castSucc a₀ ub.2 hcb] at h_sa
          exact False.elim (not_lt_of_ge
            (le_trans hcb (Fin.castSucc_lt_succ (i := ub.2)).le) h_sa)
      · have ha0 : a.1 = 0 := (Finset.mem_filter.mp ha).2
        have hb0 : b.1 = 0 := (Finset.mem_filter.mp hb).2
        ext1
        · exact ha0.trans hb0.symm
        · exact Fin.ext (Fin.mk.inj hab)
      · let b_k : Fin r := ⟨k.val, lt_of_lt_of_le k.isLt ha₀_le⟩
        have hcb : Fin.castSucc b_k < a₀ := k.isLt
        have h_sa : a₀.succAbove b_k < a₀ := by
          rw [Fin.succAbove_of_castSucc_lt a₀ b_k hcb]
          exact hcb
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_pos _, ?_⟩, rfl⟩
        rw [prependPaired_mate_zero]
        exact Fin.succ_lt_succ_iff.mpr (L'.strictMono_unpaired h_sa)
    have h2 : (S_open.filter (fun ub => ¬ ub.1 = 0)).card = C_rest.card := by
      refine Finset.card_bij
        (fun ub hub => (ub.1.pred (Finset.mem_filter.mp hub).2, ub.2))
        (fun ub hub => ?_)
        (fun a ha b hb hab => ?_)
        (fun cb hcb => ⟨(cb.1.succ, cb.2), ?_, by ext <;> simp⟩)
      · rcases Finset.mem_filter.mp hub with ⟨hS, hu0⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hlt1, hlt2⟩
        have hsu : (ub.1.pred hu0).succ = ub.1 := Fin.succ_pred ub.1 hu0
        rw [← hsu] at hlt1 hlt2
        have hc_ne : ub.1.pred hu0 ≠ i₀ := fun hc => by
          rw [hc, prependPaired_mate_unpaired_succ] at hlt2
          exact Nat.not_lt_zero _ hlt2
        rw [prependPaired_mate_succ_of_ne L' a₀ hc_ne] at hlt2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_lt_succ_iff.mp hlt1, Fin.succ_lt_succ_iff.mp hlt2⟩
      · ext1
        · exact Fin.succ_inj.mp (by simpa using congrArg Fin.succ (Prod.mk.inj hab).1)
        · exact (Prod.mk.inj hab).2
      · rcases Finset.mem_filter.mp hcb with ⟨_, hlt1, hlt2⟩
        have hc_ne : cb.1 ≠ i₀ := fun hc => by
          rw [hc] at hlt1 hlt2
          rw [L'.mate_unpaired] at hlt2
          exact lt_asymm hlt1 hlt2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_lt_succ_iff.mpr hlt1, ?_⟩, Fin.succ_ne_zero _⟩
        rw [prependPaired_mate_succ_of_ne L' a₀ hc_ne]
        exact Fin.succ_lt_succ_iff.mpr hlt2
    change S_open.card = _
    rw [h_card_split, h1, h2]
  have h_open_L' : L'.openCross = C_cross.card + C_rest.card := by
    let S_L' := Finset.univ.filter (fun ca : Fin j × Fin (r + 1) =>
      ca.1 < L'.unpaired ca.2 ∧ L'.unpaired ca.2 < L'.mate ca.1)
    have h_card_split := (Finset.card_filter_add_card_filter_not
      (s := S_L') (p := fun ca : Fin j × Fin (r + 1) => ca.2 = a₀)).symm
    have h1 : (S_L'.filter (fun ca => ca.2 = a₀)).card = C_cross.card := by
      refine Finset.card_bij
        (fun ca _ => ca.1)
        (fun ca hca => ?_)
        (fun a ha b hb hab => ?_)
        (fun c hc => ⟨(c, a₀), ?_, rfl⟩)
      · rcases Finset.mem_filter.mp hca with ⟨hS, ha_eq⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hlt1, hlt2⟩
        rw [ha_eq] at hlt1 hlt2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hlt2⟩
      · exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      · rcases Finset.mem_filter.mp hc with ⟨_, hc1, hc2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1, hc2⟩, rfl⟩
    have h2 : (S_L'.filter (fun ca => ¬ ca.2 = a₀)).card = C_rest.card := by
      refine Finset.card_bij
        (fun ca hca =>
          have hne : ca.2 ≠ a₀ := (Finset.mem_filter.mp hca).2
          (ca.1, (Fin.exists_succAbove_eq hne).choose))
        (fun ca hca => ?_)
        (fun a ha b hb hab => ?_)
        (fun cb hcb => ⟨(cb.1, a₀.succAbove cb.2), ?_, ?_⟩)
      · rcases Finset.mem_filter.mp hca with ⟨hS, hne⟩
        rcases Finset.mem_filter.mp hS with ⟨_, hlt1, hlt2⟩
        have hb_spec := (Fin.exists_succAbove_eq hne).choose_spec
        rw [← hb_spec] at hlt1 hlt2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hlt2⟩
      · have h1' := (Prod.mk.inj hab).1
        have h2' := (Prod.mk.inj hab).2
        have ha_spec := (Fin.exists_succAbove_eq (Finset.mem_filter.mp ha).2).choose_spec
        have hb_spec := (Fin.exists_succAbove_eq (Finset.mem_filter.mp hb).2).choose_spec
        exact Prod.ext h1' (ha_spec.symm.trans ((congrArg a₀.succAbove h2').trans hb_spec))
      · rcases Finset.mem_filter.mp hcb with ⟨_, hlt1, hlt2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt1, hlt2⟩, Fin.succAbove_ne a₀ cb.2⟩
      · ext1
        · rfl
        · dsimp only
          exact Fin.succAbove_right_injective
            (Fin.exists_succAbove_eq (Fin.succAbove_ne a₀ cb.2)).choose_spec
    change S_L'.card = _
    rw [h_card_split, h1, h2]
  dsimp [partialCross]
  omega

end PartialPairing

namespace PartialPairing

lemma isEmpty_of_lt {j r : ℕ} (h : j < r) : IsEmpty (PartialPairing j r) :=
  ⟨fun L => by
    have hcard := Fintype.card_le_of_injective L.unpaired L.unpaired_injective
    simp only [Fintype.card_fin] at hcard
    omega⟩

def prependUnpairedParamEquiv {j r : ℕ} (L : PartialPairing j r) :
    (L.InternalChord → Fin 3 → ℝ) ≃ᵐ ((prependUnpaired L).InternalChord → Fin 3 → ℝ) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : (prependUnpaired L).InternalChord => Fin 3 → ℝ)
    (prependUnpairedChordEquiv L)

lemma measurePreserving_prependUnpairedParamEquiv {j r : ℕ} (L : PartialPairing j r) :
    MeasurePreserving (prependUnpairedParamEquiv L) volume volume :=
  volume_measurePreserving_piCongrLeft
    (fun _ : (prependUnpaired L).InternalChord => Fin 3 → ℝ)
    (prependUnpairedChordEquiv L)

@[simp]
lemma prependUnpairedParamEquiv_apply {j r : ℕ} (L : PartialPairing j r)
    (p_int : L.InternalChord → Fin 3 → ℝ) (c : L.InternalChord) :
    prependUnpairedParamEquiv L p_int (prependUnpairedChordEquiv L c) = p_int c := by
  unfold prependUnpairedParamEquiv
  simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

def prependPairedParamEquiv {j r : ℕ} (L' : PartialPairing j (r + 1)) (a₀ : Fin (r + 1)) :
    ((Fin 3 → ℝ) × (L'.InternalChord → Fin 3 → ℝ)) ≃ᵐ
      ((prependPaired L' a₀).InternalChord → Fin 3 → ℝ) :=
  (((MeasurableEquiv.funUnique Unit (Fin 3 → ℝ)).symm.prodCongr
      (MeasurableEquiv.refl (L'.InternalChord → Fin 3 → ℝ))).trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Unit ⊕ L'.InternalChord => Fin 3 → ℝ)).symm).trans
    (MeasurableEquiv.piCongrLeft
      (fun _ : (prependPaired L' a₀).InternalChord => Fin 3 → ℝ)
      (prependPairedChordEquiv L' a₀))

lemma measurePreserving_prependPairedParamEquiv {j r : ℕ}
    (L' : PartialPairing j (r + 1)) (a₀ : Fin (r + 1)) :
    MeasurePreserving (prependPairedParamEquiv L' a₀) volume volume := by
  unfold prependPairedParamEquiv
  exact (((volume_preserving_funUnique Unit (Fin 3 → ℝ)).symm.prod
      (MeasurePreserving.id volume)).trans
    (volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Unit ⊕ L'.InternalChord => Fin 3 → ℝ))).trans
    (volume_measurePreserving_piCongrLeft
      (fun _ : (prependPaired L' a₀).InternalChord => Fin 3 → ℝ)
      (prependPairedChordEquiv L' a₀))

@[simp]
lemma prependPairedParamEquiv_apply_inl {j r : ℕ}
    (L' : PartialPairing j (r + 1)) (a₀ : Fin (r + 1))
    (q₀ : Fin 3 → ℝ) (p_int : L'.InternalChord → Fin 3 → ℝ) :
    prependPairedParamEquiv L' a₀ (q₀, p_int)
      (prependPairedChordEquiv L' a₀ (Sum.inl ())) = q₀ := by
  unfold prependPairedParamEquiv
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

@[simp]
lemma prependPairedParamEquiv_apply_inr {j r : ℕ}
    (L' : PartialPairing j (r + 1)) (a₀ : Fin (r + 1))
    (q₀ : Fin 3 → ℝ) (p_int : L'.InternalChord → Fin 3 → ℝ) (c : L'.InternalChord) :
    prependPairedParamEquiv L' a₀ (q₀, p_int)
      (prependPairedChordEquiv L' a₀ (Sum.inr c)) = p_int c := by
  unfold prependPairedParamEquiv
  simp only [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply]
  rfl

lemma partialMomentum_prependUnpaired {j r : ℕ} (m : ℝ) (L : PartialPairing j r)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k' : Fin (r + 1) → Fin 3 → ℝ) :
    (prependUnpaired L).partialMomentum m (prependUnpairedParamEquiv L p_int) k' =
      Fin.cons (-massShellVec m (k' 0)) (L.partialMomentum m p_int (k' ∘ Fin.succ)) := by
  ext u μ
  refine Fin.cases ?_ (fun i => ?_) u
  · rw [Fin.cons_zero]
    have h0 : (0 : Fin (j + 1)) = (prependUnpaired L).unpaired 0 := rfl
    rw [h0, (prependUnpaired L).partialMomentum_unpaired]
  · let s := L.partialSlotEquiv.symm i
    have hi : i = L.partialSlotEquiv s := (L.partialSlotEquiv.apply_symm_apply i).symm
    rw [hi, Fin.cons_succ]
    rcases s with b | ⟨c, idx⟩
    · have hs1 : L.partialSlotEquiv (Sum.inl b) = L.unpaired b := rfl
      have hs2 : (L.unpaired b).succ = (prependUnpaired L).unpaired b.succ := rfl
      rw [hs1, hs2, (prependUnpaired L).partialMomentum_unpaired, L.partialMomentum_unpaired]
      rfl
    · refine Fin.cases ?_ (fun j0 => ?_) idx
      · have hs1 : L.partialSlotEquiv (Sum.inr (c, 0)) = c.1 := rfl
        have hs2 : c.1.succ = (prependUnpairedChordEquiv L c).1 := rfl
        rw [hs1, hs2, (prependUnpaired L).partialMomentum_fst,
            prependUnpairedParamEquiv_apply, L.partialMomentum_fst]
      · have hj0 : j0 = 0 := Subsingleton.elim j0 0
        subst hj0
        have hs1 : L.partialSlotEquiv (Sum.inr (c, (0 : Fin 1).succ)) = L.mate c.1 := rfl
        have hs2 : (L.mate c.1).succ =
            (prependUnpaired L).mate (prependUnpairedChordEquiv L c).1 := rfl
        rw [hs1, hs2, (prependUnpaired L).partialMomentum_mate,
            prependUnpairedParamEquiv_apply, L.partialMomentum_mate]

lemma partialMomentum_prependPaired {j r : ℕ} (m : ℝ) (L' : PartialPairing j (r + 1))
    (a₀ : Fin (r + 1)) (q₀ : Fin 3 → ℝ) (p_int : L'.InternalChord → Fin 3 → ℝ)
    (k_ext : Fin r → Fin 3 → ℝ) :
    (prependPaired L' a₀).partialMomentum m
        (prependPairedParamEquiv L' a₀ (q₀, p_int)) k_ext =
      Fin.cons (massShellVec m q₀)
        (L'.partialMomentum m p_int (a₀.insertNth q₀ k_ext)) := by
  ext u μ
  refine Fin.cases ?_ (fun i => ?_) u
  · rw [Fin.cons_zero]
    have h0 : (0 : Fin (j + 1)) = (prependPairedChordEquiv L' a₀ (Sum.inl ())).1 := rfl
    rw [h0, (prependPaired L' a₀).partialMomentum_fst, prependPairedParamEquiv_apply_inl]
  · let s := L'.partialSlotEquiv.symm i
    have hi : i = L'.partialSlotEquiv s := (L'.partialSlotEquiv.apply_symm_apply i).symm
    rw [hi, Fin.cons_succ]
    rcases s with a | ⟨c, idx⟩
    · have hs1 : L'.partialSlotEquiv (Sum.inl a) = L'.unpaired a := rfl
      rw [hs1]
      by_cases ha : a = a₀
      · subst ha
        have hs2 : (L'.unpaired a).succ =
            (prependPaired L' a).mate (prependPairedChordEquiv L' a (Sum.inl ())).1 := by
          change _ = (prependPaired L' a).mate 0
          exact (prependPaired_mate_zero L' a).symm
        rw [hs2, (prependPaired L' a).partialMomentum_mate, prependPairedParamEquiv_apply_inl,
            L'.partialMomentum_unpaired, Fin.insertNth_apply_same]
      · rcases Fin.exists_succAbove_eq ha with ⟨b, rfl⟩
        have hs2 : (L'.unpaired (a₀.succAbove b)).succ = (prependPaired L' a₀).unpaired b := rfl
        rw [hs2, (prependPaired L' a₀).partialMomentum_unpaired, L'.partialMomentum_unpaired,
            Fin.insertNth_apply_succAbove]
    · refine Fin.cases ?_ (fun j0 => ?_) idx
      · have hs1 : L'.partialSlotEquiv (Sum.inr (c, 0)) = c.1 := rfl
        have hs2 : c.1.succ = (prependPairedChordEquiv L' a₀ (Sum.inr c)).1 := rfl
        rw [hs1, hs2, (prependPaired L' a₀).partialMomentum_fst,
            prependPairedParamEquiv_apply_inr, L'.partialMomentum_fst]
      · have hj0 : j0 = 0 := Subsingleton.elim j0 0
        subst hj0
        have hs1 : L'.partialSlotEquiv (Sum.inr (c, (0 : Fin 1).succ)) = L'.mate c.1 := rfl
        have hc_ne : c.1 ≠ L'.unpaired a₀ := fun hc => by
          have hlt := c.2
          rw [hc, L'.mate_unpaired] at hlt
          exact lt_irrefl _ hlt
        have hs2 : (L'.mate c.1).succ =
            (prependPaired L' a₀).mate (prependPairedChordEquiv L' a₀ (Sum.inr c)).1 :=
          (prependPaired_mate_succ_of_ne L' a₀ hc_ne).symm
        rw [hs1, hs2, (prependPaired L' a₀).partialMomentum_mate,
            prependPairedParamEquiv_apply_inr, L'.partialMomentum_mate]

end PartialPairing

noncomputable def conjMode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C)
    (s : Fin M_mode.ν) (p : Fin 3 → ℝ) (α₀ : ι) : ℂ :=
  ∑ c : ι, star (S.C α₀ c) * star (M_mode.w s p c)

lemma measurable_conjMode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C)
    (s : Fin M_mode.ν) (α₀ : ι) :
    Measurable (fun p : Fin 3 → ℝ => conjMode M_mode s p α₀) :=
  Finset.measurable_sum Finset.univ fun c _ =>
    measurable_const.mul (continuous_star.measurable.comp (M_mode.measurable_w s c))

lemma norm_conjMode_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C)
    (s : Fin M_mode.ν) (p : Fin 3 → ℝ) (α₀ : ι) :
    ‖conjMode M_mode s p α₀‖ ≤ (∑ α₁ : ι, ∑ c : ι, ‖S.C α₁ c‖) * M_mode.M := by
  unfold conjMode
  calc ‖∑ c : ι, star (S.C α₀ c) * star (M_mode.w s p c)‖
      ≤ ∑ c : ι, ‖star (S.C α₀ c) * star (M_mode.w s p c)‖ := norm_sum_le _ _
    _ ≤ ∑ c : ι, ‖S.C α₀ c‖ * M_mode.M := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [norm_mul, norm_star, norm_star]
        exact mul_le_mul_of_nonneg_left (M_mode.norm_w_le s p c) (norm_nonneg _)
    _ = (∑ c : ι, ‖S.C α₀ c‖) * M_mode.M := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ α₁ : ι, ∑ c : ι, ‖S.C α₁ c‖) * M_mode.M :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (Finset.mem_univ α₀))
          M_mode.hM

lemma massShellWeight_eq_sum_conjMode_mul_w {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C)
    (p : Fin 3 → ℝ) (α₀ β : ι) :
    massShellWeight m C ![α₀, β] p =
      ∑ s : Fin M_mode.ν, conjMode M_mode s p α₀ * M_mode.w s p β := by
  unfold conjMode
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h_inner : ∀ c : ι,
      (∑ s : Fin M_mode.ν, star (S.C α₀ c) * star (M_mode.w s p c) * M_mode.w s p β) =
      star (S.C α₀ c) * ∑ δ : ι, S.C c δ * massShellWeight m C ![δ, β] p := by
    intro c
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← M_mode.factor_weight p c β]
  simp_rw [h_inner, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h_orth : ∀ δ : ι,
      (∑ c : ι, star (S.C α₀ c) * S.C c δ) = if α₀ = δ then 1 else 0 := by
    intro δ
    have hm : (∑ c : ι, star (S.C α₀ c) * S.C c δ) = (S.C.map star * S.C) α₀ δ := by
      simp [Matrix.mul_apply]
    rw [hm, starStructure_map_star_mul_self S]
    rfl
  have h_term : ∀ δ : ι,
      (∑ c : ι, star (S.C α₀ c) * S.C c δ * massShellWeight m C ![δ, β] p) =
      (if α₀ = δ then 1 else 0) * massShellWeight m C ![δ, β] p := by
    intro δ
    rw [← Finset.sum_mul, h_orth]
  simp_rw [h_term, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ α₀, ite_eq_left (Finset.mem_univ α₀)]

lemma fockPartialIntWeight_prependUnpaired {ι : Type*} (m : ℝ)
    (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ) {j r : ℕ} (α₀ : ι) (α : Fin j → ι)
    (L : PartialPairing j r) (p_int : L.InternalChord → Fin 3 → ℝ) :
    fockPartialIntWeight m C (Fin.cons α₀ α) (PartialPairing.prependUnpaired L)
        (PartialPairing.prependUnpairedParamEquiv L p_int) =
      fockPartialIntWeight m C α L p_int := by
  unfold fockPartialIntWeight
  rw [← Equiv.prod_comp (PartialPairing.prependUnpairedChordEquiv L)]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [PartialPairing.prependUnpairedParamEquiv_apply]
  have h1 : (PartialPairing.prependUnpairedChordEquiv L c).1 = c.1.succ := rfl
  have h2 : (PartialPairing.prependUnpaired L).mate c.1.succ = (L.mate c.1).succ := rfl
  rw [h1, h2]
  rfl

lemma fockPartialIntWeight_prependPaired {ι : Type*} (m : ℝ)
    (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ) {j r : ℕ} (α₀ : ι) (α : Fin j → ι)
    (L' : PartialPairing j (r + 1)) (a₀ : Fin (r + 1))
    (q₀ : Fin 3 → ℝ) (p_int : L'.InternalChord → Fin 3 → ℝ) :
    fockPartialIntWeight m C (Fin.cons α₀ α) (PartialPairing.prependPaired L' a₀)
        (PartialPairing.prependPairedParamEquiv L' a₀ (q₀, p_int)) =
      massShellWeight m C ![α₀, α (L'.unpaired a₀)] q₀ *
        fockPartialIntWeight m C α L' p_int := by
  unfold fockPartialIntWeight
  rw [← Equiv.prod_comp (PartialPairing.prependPairedChordEquiv L' a₀),
      Fintype.prod_sum_type, Fintype.prod_unique]
  have hu : (default : Unit) = () := rfl
  rw [hu]
  refine congr_arg₂ (· * ·) ?_ ?_
  · rw [PartialPairing.prependPairedParamEquiv_apply_inl]
    have h1 : (PartialPairing.prependPairedChordEquiv L' a₀ (Sum.inl ())).1 = 0 := rfl
    have h2 : (PartialPairing.prependPaired L' a₀).mate
        (PartialPairing.prependPairedChordEquiv L' a₀ (Sum.inl ())).1 =
        (L'.unpaired a₀).succ :=
      PartialPairing.prependPaired_mate_zero L' a₀
    rw [h1] at h2 ⊢
    rw [h2]
    rfl
  · refine Finset.prod_congr rfl fun c _ => ?_
    rw [PartialPairing.prependPairedParamEquiv_apply_inr]
    have hc_ne : c.1 ≠ L'.unpaired a₀ := fun hc => by
      have hlt := c.2
      rw [hc, L'.mate_unpaired] at hlt
      exact lt_irrefl _ hlt
    have h1 : (PartialPairing.prependPairedChordEquiv L' a₀ (Sum.inr c)).1 = c.1.succ := rfl
    have h2 : (PartialPairing.prependPaired L' a₀).mate
        (PartialPairing.prependPairedChordEquiv L' a₀ (Sum.inr c)).1 =
        (L'.mate c.1).succ :=
      PartialPairing.prependPaired_mate_succ_of_ne L' a₀ hc_ne
    rw [h1] at h2 ⊢
    rw [h2]
    rfl

lemma euclidLaplace_cons_timeVec_partialMomentum {j r_t : ℕ} (m ε : ℝ)
    (y : Fin j → Fin 4 → ℝ) (p₀ : Fin 4 → ℝ) (L : PartialPairing j r_t)
    (p_int : L.InternalChord → Fin 3 → ℝ) (k_tail : Fin r_t → Fin 3 → ℝ) :
    euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε)))
        (Fin.cons p₀ (L.partialMomentum m p_int k_tail)) =
      (Real.exp (p₀ 0 * ε) : ℂ) *
        (Real.exp (-(2 * ε * ∑ a : Fin r_t, massShellEnergy m (k_tail a))) : ℂ) *
        euclidLaplace y (L.partialMomentum m p_int k_tail) := by
  have h_cons :
      euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε)))
          (Fin.cons p₀ (L.partialMomentum m p_int k_tail)) =
        (Real.exp (p₀ 0 * ε) : ℂ) *
          euclidLaplace (fun i => y i + euclidTimeVec (2 * ε))
            (L.partialMomentum m p_int k_tail) := by
    unfold euclidLaplace
    rw [Fin.sum_univ_succ, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have h00 : euclidTimeVec ε 0 = ε := rfl
    have h10 : euclidTimeVec ε 1 = 0 := rfl
    have h20 : euclidTimeVec ε 2 = 0 := rfl
    have h30 : euclidTimeVec ε 3 = 0 := rfl
    simp only [Fin.cons_zero, Fin.cons_succ, h00, h10, h20, h30, Complex.ofReal_zero, mul_zero,
      add_zero, Complex.ofReal_mul]
  have h_tail :
      euclidLaplace (fun i => y i + euclidTimeVec (2 * ε)) (L.partialMomentum m p_int k_tail) =
        (Real.exp (-(2 * ε * ∑ a : Fin r_t, massShellEnergy m (k_tail a))) : ℂ) *
          euclidLaplace y (L.partialMomentum m p_int k_tail) := by
    unfold euclidLaplace
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have h_sum0 : (∑ i : Fin j, L.partialMomentum m p_int k_tail i 0) =
        -∑ a : Fin r_t, massShellEnergy m (k_tail a) := by
      have h := congrArg (fun v : Fin 4 → ℝ => v 0)
        (partialMomentum_sum_eq m L p_int k_tail)
      simpa [massShellVec] using h
    have h_term : ∀ i : Fin j,
        (L.partialMomentum m p_int k_tail i 0 : ℂ) * ((y i + euclidTimeVec (2 * ε)) 0 : ℂ) +
          Complex.I * ((L.partialMomentum m p_int k_tail i 1 : ℂ) *
              ((y i + euclidTimeVec (2 * ε)) 1 : ℂ) +
            (L.partialMomentum m p_int k_tail i 2 : ℂ) *
              ((y i + euclidTimeVec (2 * ε)) 2 : ℂ) +
            (L.partialMomentum m p_int k_tail i 3 : ℂ) *
              ((y i + euclidTimeVec (2 * ε)) 3 : ℂ)) =
        (L.partialMomentum m p_int k_tail i 0 : ℂ) * ((2 * ε : ℝ) : ℂ) +
          ((L.partialMomentum m p_int k_tail i 0 : ℂ) * (y i 0 : ℂ) +
            Complex.I * ((L.partialMomentum m p_int k_tail i 1 : ℂ) * (y i 1 : ℂ) +
              (L.partialMomentum m p_int k_tail i 2 : ℂ) * (y i 2 : ℂ) +
              (L.partialMomentum m p_int k_tail i 3 : ℂ) * (y i 3 : ℂ))) := by
      intro i
      simp [euclidTimeVec]
      ring
    simp_rw [h_term]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, h_sum0]
    push_cast
    ring
  rw [h_cons, h_tail]
  ring

lemma norm_fockPartialTerm_euclidLaplace_le_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {j r : ℕ} (α : Fin j → ι) {y : Fin j → Fin 4 → ℝ} (hy : y ∈ posOrderedEuclidN j)
    (L : PartialPairing j r) :
    ∃ B_L : ℝ, 0 ≤ B_L ∧ ∀ x : FockSectorDom M_mode.ν r,
      ‖fockPartialTerm M_mode α (euclidLaplace y) L x‖ ≤ B_L := by
  rcases exists_norm_fockPartialIntWeight_le hC α L with ⟨B, hB_nn, hB⟩
  let u_c : L.InternalChord → (Fin 3 → ℝ) → ℝ :=
    fun c q => Real.exp (-((y (L.mate c.1) 0 - y c.1 0) * massShellEnergy m q))
  have hu_int : ∀ c, Integrable (u_c c) volume :=
    fun c => integrable_exp_neg_massShellEnergy hm
      (sub_pos.mpr (orderedEuclidN_time_lt_of_lt hy.2 c.2))
  let Iu : ℝ := ∫ p_int : L.InternalChord → Fin 3 → ℝ, ∏ c, u_c c (p_int c)
  have hIu_nn : 0 ≤ Iu :=
    integral_nonneg fun p_int => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  refine ⟨M_mode.M ^ r * (B * Iu),
    mul_nonneg (pow_nonneg M_mode.hM r) (mul_nonneg hB_nn hIu_nn), fun x => ?_⟩
  unfold fockPartialTerm
  rw [norm_mul, norm_mul, norm_eta_pow M_mode.hη, one_mul, norm_prod]
  have hw_le : (∏ a : Fin r, ‖M_mode.w (x.2 a) (x.1 a) (α (L.unpaired a))‖) ≤ M_mode.M ^ r := by
    calc (∏ a : Fin r, ‖M_mode.w (x.2 a) (x.1 a) (α (L.unpaired a))‖)
        ≤ ∏ _a : Fin r, M_mode.M :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => M_mode.norm_w_le _ _ _)
      _ = M_mode.M ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hint_le :
      ‖∫ p_int : L.InternalChord → Fin 3 → ℝ,
        fockPartialIntWeight m C α L p_int * euclidLaplace y (L.partialMomentum m p_int x.1)‖ ≤
        B * Iu := by
    have h_dom : Integrable
        (fun p_int : L.InternalChord → Fin 3 → ℝ => B * ∏ c, u_c c (p_int c)) volume :=
      (Integrable.fintype_prod (f := u_c) hu_int).const_mul B
    calc ‖∫ p_int : L.InternalChord → Fin 3 → ℝ,
          fockPartialIntWeight m C α L p_int * euclidLaplace y (L.partialMomentum m p_int x.1)‖
        ≤ ∫ p_int : L.InternalChord → Fin 3 → ℝ,
            ‖fockPartialIntWeight m C α L p_int *
              euclidLaplace y (L.partialMomentum m p_int x.1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ p_int : L.InternalChord → Fin 3 → ℝ, B * ∏ c, u_c c (p_int c) := by
          refine integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ => norm_nonneg _) h_dom
            (Filter.Eventually.of_forall fun p_int => ?_)
          dsimp only
          rw [norm_mul, norm_euclidLaplace_partialMomentum]
          have h_ext_le :
              (∏ a : Fin r, Real.exp (-(y (L.unpaired a) 0 * massShellEnergy m (x.1 a)))) ≤ 1 := by
            calc (∏ a : Fin r, Real.exp (-(y (L.unpaired a) 0 * massShellEnergy m (x.1 a))))
                ≤ ∏ _a : Fin r, (1 : ℝ) := by
                  refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun a _ => ?_
                  exact Real.exp_le_one_iff.mpr
                    (by nlinarith [hy.1 (L.unpaired a), massShellEnergy_pos hm (x.1 a)])
              _ = 1 := Finset.prod_const_one
          have h_lap_le :
              (∏ c : L.InternalChord, u_c c (p_int c)) *
                (∏ a : Fin r, Real.exp (-(y (L.unpaired a) 0 * massShellEnergy m (x.1 a)))) ≤
              ∏ c : L.InternalChord, u_c c (p_int c) := by
            calc _ ≤ (∏ c : L.InternalChord, u_c c (p_int c)) * 1 :=
                  mul_le_mul_of_nonneg_left h_ext_le
                    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
              _ = _ := mul_one _
          exact mul_le_mul (hB p_int) h_lap_le (by positivity) hB_nn
      _ = B * Iu := integral_const_mul B _
  exact mul_le_mul hw_le hint_le (norm_nonneg _) (pow_nonneg M_mode.hM r)

lemma fockPartialTerm_prependUnpaired_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C)
    {j r : ℕ} (α₀ : ι) (α : Fin j → ι) (ε : ℝ) (y : Fin j → Fin 4 → ℝ)
    (L : PartialPairing j r) (x : FockSectorDom M_mode.ν (r + 1)) :
    fockPartialTerm M_mode (Fin.cons α₀ α)
        (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))))
        (PartialPairing.prependUnpaired L) x =
      ((Real.exp (-(ε * massShellEnergy m (x.1 0))) : ℂ) * M_mode.w (x.2 0) (x.1 0) α₀) *
        (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b.succ))) : ℂ) *
        fockPartialTerm M_mode α (euclidLaplace y) L (x.1 ∘ Fin.succ, x.2 ∘ Fin.succ) := by
  unfold fockPartialTerm
  rw [PartialPairing.partialCross_prependUnpaired, Fin.prod_univ_succ,
      ← (PartialPairing.measurePreserving_prependUnpairedParamEquiv L).integral_comp']
  · have h_w0 : M_mode.w (x.2 0) (x.1 0)
        ((Fin.cons α₀ α : Fin (j + 1) → ι) ((PartialPairing.prependUnpaired L).unpaired 0)) =
        M_mode.w (x.2 0) (x.1 0) α₀ := rfl
    have h_ws : (∏ b : Fin r, M_mode.w (x.2 b.succ) (x.1 b.succ)
        ((Fin.cons α₀ α : Fin (j + 1) → ι)
          ((PartialPairing.prependUnpaired L).unpaired b.succ))) =
        ∏ b : Fin r, M_mode.w (x.2 b.succ) (x.1 b.succ) (α (L.unpaired b)) := rfl
    have h_int : (∫ p_int : L.InternalChord → Fin 3 → ℝ,
        fockPartialIntWeight m C (Fin.cons α₀ α) (PartialPairing.prependUnpaired L)
          (PartialPairing.prependUnpairedParamEquiv L p_int) *
          euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε)))
            ((PartialPairing.prependUnpaired L).partialMomentum m
              (PartialPairing.prependUnpairedParamEquiv L p_int) x.1)) =
        ((Real.exp (-(ε * massShellEnergy m (x.1 0))) : ℂ) *
          (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b.succ))) : ℂ)) *
        ∫ p_int : L.InternalChord → Fin 3 → ℝ,
          fockPartialIntWeight m C α L p_int *
            euclidLaplace y (L.partialMomentum m p_int (x.1 ∘ Fin.succ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p_int => ?_)
      dsimp only
      rw [fockPartialIntWeight_prependUnpaired, PartialPairing.partialMomentum_prependUnpaired,
          euclidLaplace_cons_timeVec_partialMomentum]
      have hp0 : (-massShellVec m (x.1 0)) 0 * ε = -(ε * massShellEnergy m (x.1 0)) := by
        simp [massShellVec]
        ring
      rw [hp0]
      dsimp only [Function.comp_apply]
      ring
    rw [h_w0, h_ws, h_int]
    dsimp only [Function.comp_apply]
    ring

lemma fockPartialTerm_prependPaired_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {j r : ℕ} (α₀ : ι) (α : Fin j → ι) {ε : ℝ} (hε : 0 < ε)
    {y : Fin j → Fin 4 → ℝ} (hy : y ∈ posOrderedEuclidN j)
    (L' : PartialPairing j (r + 1)) (a₀ : Fin (r + 1))
    (x : FockSectorDom M_mode.ν r) :
    fockPartialTerm M_mode (Fin.cons α₀ α)
        (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))))
        (PartialPairing.prependPaired L' a₀) x =
      η ^ (a₀ : ℕ) *
        (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ) *
        ∑ s₀ : Fin M_mode.ν,
          ∫ q₀ : Fin 3 → ℝ,
            ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
              fockPartialTerm M_mode α (euclidLaplace y) L'
                (a₀.insertNth q₀ x.1, a₀.insertNth s₀ x.2) := by
  let y' : Fin (j + 1) → Fin 4 → ℝ :=
    Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))
  have hy'_pos : y' ∈ posOrderedEuclidN (j + 1) := by
    have hy_sh := timeShift_mem_posOrderedEuclidN j hy hε.le
    have h_eq : y' = osPrependPoint j (euclidTimeVec ε) (fun i => y i + euclidTimeVec ε) := by
      ext u μ
      refine Fin.cases (by rfl) (fun i => ?_) u
      simp [y', osPrependPoint, euclidTimeVec]
      split_ifs <;> ring
    rw [h_eq]
    exact osPrependPoint_mem_posOrderedEuclidN j (by simpa [euclidTimeVec] using hε) hy_sh
  have h_int_pair : Integrable
      (fun qp : (Fin 3 → ℝ) × (L'.InternalChord → Fin 3 → ℝ) =>
        fockPartialIntWeight m C (Fin.cons α₀ α) (PartialPairing.prependPaired L' a₀)
            (PartialPairing.prependPairedParamEquiv L' a₀ qp) *
          euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε)))
            ((PartialPairing.prependPaired L' a₀).partialMomentum m
              (PartialPairing.prependPairedParamEquiv L' a₀ qp) x.1))
      (volume.prod volume) := by
    rw [← MeasureTheory.Measure.volume_eq_prod]
    exact ((PartialPairing.measurePreserving_prependPairedParamEquiv L' a₀).integrable_comp_emb
      (PartialPairing.prependPairedParamEquiv L' a₀).measurableEmbedding).mpr
      (integrable_fockPartialIntegrand hC (Fin.cons α₀ α)
        (partialMomentumBound_euclidLaplace hm hy'_pos)
        (PartialPairing.prependPaired L' a₀) x.1)
  unfold fockPartialTerm
  rw [PartialPairing.partialCross_prependPaired, pow_add, mul_comm (η ^ L'.partialCross),
      ← (PartialPairing.measurePreserving_prependPairedParamEquiv L' a₀).integral_comp',
      MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.integral_prod _ h_int_pair]
  have h_q_eval : ∀ q₀ : Fin 3 → ℝ,
      (∫ p_int : L'.InternalChord → Fin 3 → ℝ,
        fockPartialIntWeight m C (Fin.cons α₀ α) (PartialPairing.prependPaired L' a₀)
            (PartialPairing.prependPairedParamEquiv L' a₀ (q₀, p_int)) *
          euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε)))
            ((PartialPairing.prependPaired L' a₀).partialMomentum m
              (PartialPairing.prependPairedParamEquiv L' a₀ (q₀, p_int)) x.1)) =
      (massShellWeight m C ![α₀, α (L'.unpaired a₀)] q₀ *
        (Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) *
        (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ)) *
        ∫ p_int : L'.InternalChord → Fin 3 → ℝ,
          fockPartialIntWeight m C α L' p_int *
            euclidLaplace y (L'.partialMomentum m p_int (a₀.insertNth q₀ x.1)) := by
    intro q₀
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p_int => ?_)
    dsimp only
    rw [fockPartialIntWeight_prependPaired, PartialPairing.partialMomentum_prependPaired,
        euclidLaplace_cons_timeVec_partialMomentum]
    have h_sum_e :
        (∑ a : Fin (r + 1),
          massShellEnergy m (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1 a)) =
        massShellEnergy m q₀ + ∑ b : Fin r, massShellEnergy m (x.1 b) := by
      rw [Fin.sum_univ_succAbove
        (fun a => massShellEnergy m (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1 a)) a₀,
        Fin.insertNth_apply_same]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fin.insertNth_apply_succAbove]
    have h_exp : (Real.exp ((massShellVec m q₀) 0 * ε) : ℂ) *
        (Real.exp (-(2 * ε * ∑ a : Fin (r + 1),
          massShellEnergy m (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1 a))) : ℂ) =
        (Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) *
          (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ) := by
      rw [h_sum_e, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2
      simp [massShellVec]
      ring
    calc (massShellWeight m C ![α₀, α (L'.unpaired a₀)] q₀ *
            fockPartialIntWeight m C α L' p_int) *
          ((Real.exp ((massShellVec m q₀) 0 * ε) : ℂ) *
            (Real.exp (-(2 * ε * ∑ a : Fin (r + 1),
              massShellEnergy m (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1 a))) : ℂ) *
            euclidLaplace y (L'.partialMomentum m p_int (a₀.insertNth q₀ x.1)))
        = massShellWeight m C ![α₀, α (L'.unpaired a₀)] q₀ *
            ((Real.exp ((massShellVec m q₀) 0 * ε) : ℂ) *
              (Real.exp (-(2 * ε * ∑ a : Fin (r + 1),
                massShellEnergy m (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1 a))) : ℂ)) *
            (fockPartialIntWeight m C α L' p_int *
              euclidLaplace y (L'.partialMomentum m p_int (a₀.insertNth q₀ x.1))) := by ring
      _ = _ := by rw [h_exp]; ring
  simp_rw [h_q_eval]
  have h_w_prod : ∀ (q₀ : Fin 3 → ℝ) (s₀ : Fin M_mode.ν),
      M_mode.w s₀ q₀ (α (L'.unpaired a₀)) *
        (∏ b : Fin r, M_mode.w (x.2 b) (x.1 b)
          ((Fin.cons (α := fun _ => ι) α₀ α)
            ((PartialPairing.prependPaired L' a₀).unpaired b))) =
      ∏ a : Fin (r + 1),
        M_mode.w (a₀.insertNth (α := fun _ => Fin M_mode.ν) s₀ x.2 a)
          (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1 a) (α (L'.unpaired a)) := by
    intro q₀ s₀
    rw [Fin.prod_univ_succAbove _ a₀, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rfl
  have h_int_s : ∀ s₀ : Fin M_mode.ν, Integrable
      (fun q₀ : Fin 3 → ℝ =>
        ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
          (η ^ L'.partialCross *
            (∏ a : Fin (r + 1),
              M_mode.w (a₀.insertNth (α := fun _ => Fin M_mode.ν) s₀ x.2 a)
                (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1 a) (α (L'.unpaired a))) *
            ∫ p_int : L'.InternalChord → Fin 3 → ℝ,
              fockPartialIntWeight m C α L' p_int *
                euclidLaplace y (L'.partialMomentum m p_int (a₀.insertNth q₀ x.1)))) volume := by
    intro s₀
    obtain ⟨B_L, _, hBL⟩ :=
      norm_fockPartialTerm_euclidLaplace_le_const hm M_mode hC α hy L'
    let C_c : ℝ := (∑ α₁ : ι, ∑ c : ι, ‖S.C α₁ c‖) * M_mode.M * B_L
    have h_dom : Integrable
        (fun q₀ : Fin 3 → ℝ => C_c * Real.exp (-(ε * massShellEnergy m q₀))) volume :=
      (integrable_exp_neg_massShellEnergy hm hε).const_mul C_c
    have h_ins_meas : Measurable (fun q₀ : Fin 3 → ℝ =>
        (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1,
          a₀.insertNth (α := fun _ => Fin M_mode.ν) s₀ x.2)) :=
      (Measurable.of_eval fun a => by
        by_cases ha : a = a₀
        · subst ha
          simpa only [Fin.insertNth_apply_same] using measurable_id'
        · rcases Fin.exists_succAbove_eq ha with ⟨b, rfl⟩
          simpa only [Fin.insertNth_apply_succAbove] using measurable_const).prodMk measurable_const
    have h_meas : Measurable (fun q₀ : Fin 3 → ℝ =>
        ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
          fockPartialTerm M_mode α (euclidLaplace y) L'
            (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1,
              a₀.insertNth (α := fun _ => Fin M_mode.ν) s₀ x.2)) :=
      (((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_massShellEnergy m)).neg))
          ).measurable).mul (measurable_conjMode M_mode s₀ α₀)).mul
        ((measurable_fockPartialTerm M_mode hC α
          (partialMomentumBound_euclidLaplace hm hy) L').comp h_ins_meas)
    refine h_dom.mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun q₀ => ?_)
    change ‖((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
        fockPartialTerm M_mode α (euclidLaplace y) L'
          (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1,
            a₀.insertNth (α := fun _ => Fin M_mode.ν) s₀ x.2)‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h_cm_nn : 0 ≤ (∑ α₁ : ι, ∑ c : ι, ‖S.C α₁ c‖) * M_mode.M :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) M_mode.hM
    calc Real.exp (-(ε * massShellEnergy m q₀)) * ‖conjMode M_mode s₀ q₀ α₀‖ *
          ‖fockPartialTerm M_mode α (euclidLaplace y) L'
            (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1,
              a₀.insertNth (α := fun _ => Fin M_mode.ν) s₀ x.2)‖
        ≤ Real.exp (-(ε * massShellEnergy m q₀)) *
            ((∑ α₁ : ι, ∑ c : ι, ‖S.C α₁ c‖) * M_mode.M) * B_L :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_conjMode_le M_mode s₀ q₀ α₀) (Real.exp_pos _).le)
            (hBL _) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le h_cm_nn)
      _ = C_c * Real.exp (-(ε * massShellEnergy m q₀)) := by dsimp [C_c]; ring
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun s₀ _ => h_int_s s₀]
  have h_pull :
      (η ^ (a₀ : ℕ) * η ^ L'.partialCross *
        (∏ b : Fin r, M_mode.w (x.2 b) (x.1 b)
          ((Fin.cons (α := fun _ => ι) α₀ α)
            ((PartialPairing.prependPaired L' a₀).unpaired b))) *
        ∫ q₀ : Fin 3 → ℝ,
          (massShellWeight m C ![α₀, α (L'.unpaired a₀)] q₀ *
            (Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) *
            (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ)) *
          ∫ p_int : L'.InternalChord → Fin 3 → ℝ,
            fockPartialIntWeight m C α L' p_int *
              euclidLaplace y (L'.partialMomentum m p_int (a₀.insertNth q₀ x.1))) =
      η ^ (a₀ : ℕ) * (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ) *
        ∫ q₀ : Fin 3 → ℝ,
          ∑ s₀ : Fin M_mode.ν,
            ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
              (η ^ L'.partialCross *
                (∏ a : Fin (r + 1),
                  M_mode.w (a₀.insertNth (α := fun _ => Fin M_mode.ν) s₀ x.2 a)
                    (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1 a) (α (L'.unpaired a))) *
                ∫ p_int : L'.InternalChord → Fin 3 → ℝ,
                  fockPartialIntWeight m C α L' p_int *
                    euclidLaplace y (L'.partialMomentum m p_int (a₀.insertNth q₀ x.1))) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q₀ => ?_)
    dsimp only
    calc (η ^ (a₀ : ℕ) * η ^ L'.partialCross *
            (∏ b : Fin r, M_mode.w (x.2 b) (x.1 b)
              ((Fin.cons (α := fun _ => ι) α₀ α)
                ((PartialPairing.prependPaired L' a₀).unpaired b)))) *
          ((massShellWeight m C ![α₀, α (L'.unpaired a₀)] q₀ *
            (Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) *
            (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ)) *
          ∫ p_int : L'.InternalChord → Fin 3 → ℝ,
            fockPartialIntWeight m C α L' p_int *
              euclidLaplace y (L'.partialMomentum m p_int (a₀.insertNth q₀ x.1)))
        = ∑ s₀ : Fin M_mode.ν,
            (η ^ (a₀ : ℕ) *
              (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ)) *
              (((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
                (η ^ L'.partialCross *
                  (∏ a : Fin (r + 1),
                    M_mode.w (a₀.insertNth (α := fun _ => Fin M_mode.ν) s₀ x.2 a)
                      (a₀.insertNth (α := fun _ => Fin 3 → ℝ) q₀ x.1 a) (α (L'.unpaired a))) *
                  ∫ p_int : L'.InternalChord → Fin 3 → ℝ,
                    fockPartialIntWeight m C α L' p_int *
                      euclidLaplace y (L'.partialMomentum m p_int (a₀.insertNth q₀ x.1)))) := by
          rw [massShellWeight_eq_sum_conjMode_mul_w M_mode q₀ α₀ (α (L'.unpaired a₀)),
              Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s₀ _ => ?_
          rw [← h_w_prod q₀ s₀]
          ring
      _ = _ := (Finset.mul_sum _ _ _).symm
  exact h_pull

noncomputable def fockCreateOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (α₀ : ι) (ε : ℝ)
    (G : ∀ r : ℕ, FockSectorDom M_mode.ν r → ℂ)
    (r : ℕ) (x : FockSectorDom M_mode.ν (r + 1)) : ℂ :=
  (((Real.sqrt (r + 1 : ℝ))⁻¹ : ℝ) : ℂ) *
    ∑ p : Fin (r + 1),
      η ^ (p : ℕ) *
        ((Real.exp (-(ε * massShellEnergy m (x.1 p))) : ℂ) * M_mode.w (x.2 p) (x.1 p) α₀) *
        (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 (p.succAbove b)))) : ℂ) *
        G r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)

noncomputable def fockAnnihOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (α₀ : ι) (ε : ℝ)
    (G : ∀ r : ℕ, FockSectorDom M_mode.ν r → ℂ)
    (r : ℕ) (x : FockSectorDom M_mode.ν r) : ℂ :=
  (Real.sqrt (r + 1 : ℝ) : ℂ) *
    (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ) *
    ∑ s₀ : Fin M_mode.ν,
      ∫ q₀ : Fin 3 → ℝ,
        ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
          G (r + 1) (Fin.cons q₀ x.1, Fin.cons s₀ x.2)

lemma sqrt_factorial_succ_inv_eq (r : ℕ) :
    (((r + 1).factorial : ℝ).sqrt⁻¹ : ℝ) =
      (Real.sqrt (r + 1 : ℝ))⁻¹ * ((r.factorial : ℝ).sqrt)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.sqrt_mul (by positivity), mul_inv]

lemma sqrt_factorial_inv_eq_mul_succ (r : ℕ) :
    ((r.factorial : ℝ).sqrt⁻¹ : ℝ) =
      Real.sqrt (r + 1 : ℝ) * (((r + 1).factorial : ℝ).sqrt)⁻¹ := by
  rw [sqrt_factorial_succ_inv_eq, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul]

lemma symmSector_prependUnpaired_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C)
    {j r : ℕ} (α₀ : ι) (α : Fin j → ι) (ε : ℝ) (y : Fin j → Fin 4 → ℝ)
    (x : FockSectorDom M_mode.ν (r + 1)) :
    ((((r + 1).factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) *
      (∑ π : Equiv.Perm (Fin (r + 1)), η ^ permInversions π *
        ∑ L : PartialPairing j r,
          fockPartialTerm M_mode (Fin.cons α₀ α)
            (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))))
            (PartialPairing.prependUnpaired L)
            (fockSectorPermEquiv M_mode.ν (r + 1) π x)) =
    fockCreateOp M_mode α₀ ε
      (fun r' => symmSector M_mode.ν r' η (fockRawSector M_mode r' α (euclidLaplace y)))
      r x := by
  rw [sqrt_factorial_succ_inv_eq r, Complex.ofReal_mul, mul_assoc]
  unfold fockCreateOp
  congr 1
  rw [← Equiv.sum_comp (createPermEquiv r), Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h_each_σ : ∀ σ : Equiv.Perm (Fin r),
      η ^ permInversions (createPermEquiv r (p, σ)) *
        (∑ L : PartialPairing j r,
          fockPartialTerm M_mode (Fin.cons α₀ α)
            (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))))
            (PartialPairing.prependUnpaired L)
            (fockSectorPermEquiv M_mode.ν (r + 1) (createPermEquiv r (p, σ)) x)) =
      (η ^ (p : ℕ) *
        ((Real.exp (-(ε * massShellEnergy m (x.1 p))) : ℂ) * M_mode.w (x.2 p) (x.1 p) α₀) *
        (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 (p.succAbove b)))) : ℂ)) *
        (η ^ permInversions σ *
          fockRawSector M_mode r α (euclidLaplace y)
            (fockSectorPermEquiv M_mode.ν r σ (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove))) := by
    intro σ
    rw [eta_pow_permInversions_createPermEquiv M_mode.hη p σ]
    have h_sum_e :
        (∑ b : Fin r, massShellEnergy m
          ((fockSectorPermEquiv M_mode.ν (r + 1) (createPermEquiv r (p, σ)) x).1 b.succ)) =
        ∑ b : Fin r, massShellEnergy m (x.1 (p.succAbove b)) := by
      have h_comp : ∀ b : Fin r,
          (fockSectorPermEquiv M_mode.ν (r + 1) (createPermEquiv r (p, σ)) x).1 b.succ =
            x.1 (p.succAbove (σ b)) := by
        intro b
        simp
      simp_rw [h_comp]
      exact Equiv.sum_comp σ fun b => massShellEnergy m (x.1 (p.succAbove b))
    have h0_k : (fockSectorPermEquiv M_mode.ν (r + 1) (createPermEquiv r (p, σ)) x).1 0 =
        x.1 p := by simp
    have h0_s : (fockSectorPermEquiv M_mode.ν (r + 1) (createPermEquiv r (p, σ)) x).2 0 =
        x.2 p := by simp
    have h_tail :
        ((fockSectorPermEquiv M_mode.ν (r + 1) (createPermEquiv r (p, σ)) x).1 ∘ Fin.succ,
          (fockSectorPermEquiv M_mode.ν (r + 1) (createPermEquiv r (p, σ)) x).2 ∘ Fin.succ) =
        fockSectorPermEquiv M_mode.ν r σ (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove) := by
      ext b <;> simp
    have h_L : ∀ L : PartialPairing j r,
        fockPartialTerm M_mode (Fin.cons α₀ α)
          (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))))
          (PartialPairing.prependUnpaired L)
          (fockSectorPermEquiv M_mode.ν (r + 1) (createPermEquiv r (p, σ)) x) =
        (((Real.exp (-(ε * massShellEnergy m (x.1 p))) : ℂ) * M_mode.w (x.2 p) (x.1 p) α₀) *
          (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 (p.succAbove b)))) : ℂ)) *
          fockPartialTerm M_mode α (euclidLaplace y) L
            (fockSectorPermEquiv M_mode.ν r σ (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)) := by
      intro L
      rw [fockPartialTerm_prependUnpaired_eq, h0_k, h0_s, h_sum_e, h_tail]
    simp_rw [h_L]
    rw [← Finset.mul_sum]
    unfold fockRawSector
    ring
  simp_rw [h_each_σ, ← Finset.mul_sum]
  unfold symmSector
  ring

lemma measurable_finCons_left {r : ℕ} (v : Fin r → Fin 3 → ℝ) :
    Measurable (fun q₀ : Fin 3 → ℝ => (Fin.cons q₀ v : Fin (r + 1) → Fin 3 → ℝ)) := by
  refine Measurable.of_eval fun a => ?_
  refine Fin.cases ?_ (fun j => ?_) a
  · simpa only [Fin.cons_zero] using measurable_id'
  · simpa only [Fin.cons_succ] using measurable_const


end

end QFT
