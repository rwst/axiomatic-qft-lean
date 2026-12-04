import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import QFT.FreeField.WickConstruction
import QFT.OS.Bridge
import QFT.FreeField.Fock.PartialPairing

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section

lemma symmSector_prependPaired_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {j r : ℕ} (α₀ : ι) (α : Fin j → ι) {ε : ℝ} (hε : 0 < ε)
    {y : Fin j → Fin 4 → ℝ} (hy : y ∈ posOrderedEuclidN j)
    (x : FockSectorDom M_mode.ν r) :
    (((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) *
      (∑ σ : Equiv.Perm (Fin r), η ^ permInversions σ *
        ∑ L' : PartialPairing j (r + 1), ∑ a₀ : Fin (r + 1),
          fockPartialTerm M_mode (Fin.cons α₀ α)
            (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))))
            (PartialPairing.prependPaired L' a₀)
            (fockSectorPermEquiv M_mode.ν r σ x)) =
    fockAnnihOp M_mode α₀ ε
      (fun r' => symmSector M_mode.ν r' η (fockRawSector M_mode r' α (euclidLaplace y)))
      r x := by
  have h_int_πL : ∀ (s₀ : Fin M_mode.ν) (π : Equiv.Perm (Fin (r + 1)))
      (L' : PartialPairing j (r + 1)),
      Integrable (fun q₀ : Fin 3 → ℝ =>
        ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
          (η ^ permInversions π *
            fockPartialTerm M_mode α (euclidLaplace y) L'
              (fockSectorPermEquiv M_mode.ν (r + 1) π
                (Fin.cons q₀ x.1, Fin.cons s₀ x.2)))) volume := by
    intro s₀ π L'
    obtain ⟨B_L, _, hBL⟩ :=
      norm_fockPartialTerm_euclidLaplace_le_const hm M_mode hC α hy L'
    let C_c : ℝ := (∑ α₁ : ι, ∑ c : ι, ‖S.C α₁ c‖) * M_mode.M * B_L
    have h_dom : Integrable
        (fun q₀ : Fin 3 → ℝ => C_c * Real.exp (-(ε * massShellEnergy m q₀))) volume :=
      (integrable_exp_neg_massShellEnergy hm hε).const_mul C_c
    have h_cons_meas : Measurable
        (fun q₀ : Fin 3 → ℝ =>
          ((Fin.cons q₀ x.1 : Fin (r + 1) → Fin 3 → ℝ),
            (Fin.cons s₀ x.2 : Fin (r + 1) → Fin M_mode.ν))) :=
      (measurable_finCons_left x.1).prodMk measurable_const
    have h_meas : Measurable (fun q₀ : Fin 3 → ℝ =>
        ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
          (η ^ permInversions π *
            fockPartialTerm M_mode α (euclidLaplace y) L'
              (fockSectorPermEquiv M_mode.ν (r + 1) π
                (Fin.cons q₀ x.1, Fin.cons s₀ x.2)))) :=
      (((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_massShellEnergy m)).neg))
          ).measurable).mul (measurable_conjMode M_mode s₀ α₀)).mul
        (measurable_const.mul
          ((measurable_fockPartialTerm M_mode hC α
            (partialMomentumBound_euclidLaplace hm hy) L').comp
            ((fockSectorPermEquiv M_mode.ν (r + 1) π).measurable.comp h_cons_meas)))
    refine h_dom.mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun q₀ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_eta_pow M_mode.hη, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h_cm_nn : 0 ≤ (∑ α₁ : ι, ∑ c : ι, ‖S.C α₁ c‖) * M_mode.M :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) M_mode.hM
    calc Real.exp (-(ε * massShellEnergy m q₀)) * ‖conjMode M_mode s₀ q₀ α₀‖ *
          ‖fockPartialTerm M_mode α (euclidLaplace y) L'
            (fockSectorPermEquiv M_mode.ν (r + 1) π (Fin.cons q₀ x.1, Fin.cons s₀ x.2))‖
        ≤ Real.exp (-(ε * massShellEnergy m q₀)) *
            ((∑ α₁ : ι, ∑ c : ι, ‖S.C α₁ c‖) * M_mode.M) * B_L :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_conjMode_le M_mode s₀ q₀ α₀) (Real.exp_pos _).le)
            (hBL _) (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le h_cm_nn)
      _ = C_c * Real.exp (-(ε * massShellEnergy m q₀)) := by dsimp [C_c]; ring
  have h_each : ∀ (σ : Equiv.Perm (Fin r)) (L' : PartialPairing j (r + 1))
      (a₀ : Fin (r + 1)),
      η ^ permInversions σ *
        fockPartialTerm M_mode (Fin.cons α₀ α)
          (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))))
          (PartialPairing.prependPaired L' a₀)
          (fockSectorPermEquiv M_mode.ν r σ x) =
      (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ) *
        ∑ s₀ : Fin M_mode.ν,
          ∫ q₀ : Fin 3 → ℝ,
            ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
              (η ^ permInversions (annihPermEquiv r (a₀, σ)) *
                fockPartialTerm M_mode α (euclidLaplace y) L'
                  (fockSectorPermEquiv M_mode.ν (r + 1) (annihPermEquiv r (a₀, σ))
                    (Fin.cons q₀ x.1, Fin.cons s₀ x.2))) := by
    intro σ L' a₀
    rw [fockPartialTerm_prependPaired_eq hm M_mode hC α₀ α hε hy L' a₀]
    have h_sum_e :
        (∑ b : Fin r, massShellEnergy m ((fockSectorPermEquiv M_mode.ν r σ x).1 b)) =
        ∑ b : Fin r, massShellEnergy m (x.1 b) :=
      Equiv.sum_comp σ fun b => massShellEnergy m (x.1 b)
    rw [h_sum_e]
    dsimp only [fockSectorPermEquiv_apply]
    have h_eta := (eta_pow_permInversions_annihPermEquiv M_mode.hη a₀ σ).symm
    have h_ins : ∀ (q₀ : Fin 3 → ℝ) (s₀ : Fin M_mode.ν),
        (a₀.insertNth q₀ (x.1 ∘ σ), a₀.insertNth s₀ (x.2 ∘ σ)) =
          fockSectorPermEquiv M_mode.ν (r + 1) (annihPermEquiv r (a₀, σ))
            (Fin.cons q₀ x.1, Fin.cons s₀ x.2) := by
      intro q₀ s₀
      exact Prod.ext (cons_comp_annihPermEquiv q₀ x.1 a₀ σ).symm
        (cons_comp_annihPermEquiv s₀ x.2 a₀ σ).symm
    let e_damp : ℂ := (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ)
    have h_s_eq :
        (η ^ permInversions σ *
          (η ^ (a₀ : ℕ) * e_damp *
            ∑ s₀ : Fin M_mode.ν,
              ∫ q₀ : Fin 3 → ℝ,
                ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
                  fockPartialTerm M_mode α (euclidLaplace y) L'
                    (a₀.insertNth q₀ (x.1 ∘ σ), a₀.insertNth s₀ (x.2 ∘ σ)))) =
        e_damp *
          ∑ s₀ : Fin M_mode.ν,
            (η ^ permInversions (annihPermEquiv r (a₀, σ))) *
              ∫ q₀ : Fin 3 → ℝ,
                ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
                  fockPartialTerm M_mode α (euclidLaplace y) L'
                    (fockSectorPermEquiv M_mode.ν (r + 1) (annihPermEquiv r (a₀, σ))
                      (Fin.cons q₀ x.1, Fin.cons s₀ x.2)) := by
      have h_mul_eta : η ^ permInversions σ * η ^ (a₀ : ℕ) =
          η ^ permInversions (annihPermEquiv r (a₀, σ)) := by
        rw [mul_comm, h_eta]
      calc _ = e_damp *
              ((η ^ permInversions σ * η ^ (a₀ : ℕ)) *
                ∑ s₀ : Fin M_mode.ν,
                  ∫ q₀ : Fin 3 → ℝ,
                    ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
                      fockPartialTerm M_mode α (euclidLaplace y) L'
                        (a₀.insertNth q₀ (x.1 ∘ σ), a₀.insertNth s₀ (x.2 ∘ σ))) := by ring
        _ = _ := by
            rw [h_mul_eta, Finset.mul_sum]
            refine congrArg (e_damp * ·) (Finset.sum_congr rfl fun s₀ _ => ?_)
            refine congrArg (η ^ permInversions (annihPermEquiv r (a₀, σ)) * ·) ?_
            refine integral_congr_ae (Filter.Eventually.of_forall fun q₀ => ?_)
            dsimp only
            rw [h_ins q₀ s₀]
    change η ^ permInversions σ *
        (η ^ (a₀ : ℕ) * e_damp *
          ∑ s₀ : Fin M_mode.ν,
            ∫ q₀ : Fin 3 → ℝ,
              ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
                fockPartialTerm M_mode α (euclidLaplace y) L'
                  (a₀.insertNth q₀ (x.1 ∘ σ), a₀.insertNth s₀ (x.2 ∘ σ))) = _
    rw [h_s_eq]
    refine congrArg (e_damp * ·) (Finset.sum_congr rfl fun s₀ _ => ?_)
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q₀ => ?_)
    dsimp only [fockSectorPermEquiv_apply]
    ring
  simp_rw [Finset.mul_sum, h_each, ← Finset.mul_sum]
  rw [sqrt_factorial_inv_eq_mul_succ r, Complex.ofReal_mul]
  unfold fockAnnihOp
  have h_sum_int_π : ∀ (s₀ : Fin M_mode.ν) (π : Equiv.Perm (Fin (r + 1))),
      (∑ L' : PartialPairing j (r + 1),
        ∫ q₀ : Fin 3 → ℝ,
          ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
            (η ^ permInversions π *
              fockPartialTerm M_mode α (euclidLaplace y) L'
                (fockSectorPermEquiv M_mode.ν (r + 1) π
                  (Fin.cons q₀ x.1, Fin.cons s₀ x.2)))) =
      ∫ q₀ : Fin 3 → ℝ,
        ∑ L' : PartialPairing j (r + 1),
          ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
            (η ^ permInversions π *
              fockPartialTerm M_mode α (euclidLaplace y) L'
                (fockSectorPermEquiv M_mode.ν (r + 1) π
                  (Fin.cons q₀ x.1, Fin.cons s₀ x.2))) :=
    fun s₀ π => (MeasureTheory.integral_finsetSum Finset.univ fun L' _ => h_int_πL s₀ π L').symm
  have h_reord :
      (∑ σ : Equiv.Perm (Fin r), ∑ L' : PartialPairing j (r + 1), ∑ a₀ : Fin (r + 1),
        ∑ s₀ : Fin M_mode.ν,
          ∫ q₀ : Fin 3 → ℝ,
            ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
              (η ^ permInversions (annihPermEquiv r (a₀, σ)) *
                fockPartialTerm M_mode α (euclidLaplace y) L'
                  (fockSectorPermEquiv M_mode.ν (r + 1) (annihPermEquiv r (a₀, σ))
                    (Fin.cons q₀ x.1, Fin.cons s₀ x.2)))) =
      ∑ s₀ : Fin M_mode.ν,
        ∫ q₀ : Fin 3 → ℝ,
          ∑ π : Equiv.Perm (Fin (r + 1)), ∑ L' : PartialPairing j (r + 1),
            ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
              (η ^ permInversions π *
                fockPartialTerm M_mode α (euclidLaplace y) L'
                  (fockSectorPermEquiv M_mode.ν (r + 1) π
                    (Fin.cons q₀ x.1, Fin.cons s₀ x.2))) := by
    conv_lhs =>
      arg 2; ext σ; rw [Finset.sum_comm]
      arg 2; ext a₀; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₀; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [← Fintype.sum_prod_type (f := fun ps : Fin (r + 1) × Equiv.Perm (Fin r) =>
      ∑ L' : PartialPairing j (r + 1),
        ∫ q₀ : Fin 3 → ℝ,
          ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
            (η ^ permInversions (annihPermEquiv r ps) *
              fockPartialTerm M_mode α (euclidLaplace y) L'
                (fockSectorPermEquiv M_mode.ν (r + 1) (annihPermEquiv r ps)
                  (Fin.cons q₀ x.1, Fin.cons s₀ x.2)))),
      Equiv.sum_comp (annihPermEquiv r) (fun π =>
        ∑ L' : PartialPairing j (r + 1),
          ∫ q₀ : Fin 3 → ℝ,
            ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
              (η ^ permInversions π *
                fockPartialTerm M_mode α (euclidLaplace y) L'
                  (fockSectorPermEquiv M_mode.ν (r + 1) π
                    (Fin.cons q₀ x.1, Fin.cons s₀ x.2))))]
    simp_rw [h_sum_int_π s₀]
    exact (MeasureTheory.integral_finsetSum Finset.univ fun π _ =>
      integrable_finsetSum Finset.univ fun L' _ => h_int_πL s₀ π L').symm
  rw [h_reord]
  have h_pull_f :
      (((Real.sqrt (r + 1 : ℝ) : ℂ) *
        ((((r + 1).factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ)) *
        ((Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ) *
          ∑ s₀ : Fin M_mode.ν,
            ∫ q₀ : Fin 3 → ℝ,
              ∑ π : Equiv.Perm (Fin (r + 1)), ∑ L' : PartialPairing j (r + 1),
                ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
                  (η ^ permInversions π *
                    fockPartialTerm M_mode α (euclidLaplace y) L'
                      (fockSectorPermEquiv M_mode.ν (r + 1) π
                        (Fin.cons q₀ x.1, Fin.cons s₀ x.2))))) =
      (Real.sqrt (r + 1 : ℝ) : ℂ) *
        (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ) *
        ∑ s₀ : Fin M_mode.ν,
          ∫ q₀ : Fin 3 → ℝ,
            ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
              symmSector M_mode.ν (r + 1) η
                (fockRawSector M_mode (r + 1) α (euclidLaplace y))
                (Fin.cons q₀ x.1, Fin.cons s₀ x.2) := by
    have h_s : ∀ s₀ : Fin M_mode.ν,
        ((((r + 1).factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) *
          (∫ q₀ : Fin 3 → ℝ,
            ∑ π : Equiv.Perm (Fin (r + 1)), ∑ L' : PartialPairing j (r + 1),
              ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
                (η ^ permInversions π *
                  fockPartialTerm M_mode α (euclidLaplace y) L'
                    (fockSectorPermEquiv M_mode.ν (r + 1) π
                      (Fin.cons q₀ x.1, Fin.cons s₀ x.2)))) =
        ∫ q₀ : Fin 3 → ℝ,
          ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
            symmSector M_mode.ν (r + 1) η
              (fockRawSector M_mode (r + 1) α (euclidLaplace y))
              (Fin.cons q₀ x.1, Fin.cons s₀ x.2) := by
      intro s₀
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q₀ => ?_)
      dsimp only [symmSector, fockRawSector]
      simp_rw [← Finset.mul_sum]
      ring
    calc _ = (Real.sqrt (r + 1 : ℝ) : ℂ) *
            (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ) *
            ∑ s₀ : Fin M_mode.ν,
              ((((r + 1).factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) *
                ∫ q₀ : Fin 3 → ℝ,
                  ∑ π : Equiv.Perm (Fin (r + 1)), ∑ L' : PartialPairing j (r + 1),
                    ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
                      (η ^ permInversions π *
                        fockPartialTerm M_mode α (euclidLaplace y) L'
                          (fockSectorPermEquiv M_mode.ν (r + 1) π
                            (Fin.cons q₀ x.1, Fin.cons s₀ x.2))) := by
            rw [← Finset.mul_sum]
            ring
      _ = _ := by
          refine congrArg (_ * ·) (Finset.sum_congr rfl fun s₀ _ => h_s s₀)
  exact h_pull_f

lemma symmSector_prependShift_zero_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {j : ℕ} (α₀ : ι) (α : Fin j → ι) {ε : ℝ} (hε : 0 < ε)
    {y : Fin j → Fin 4 → ℝ} (hy : y ∈ posOrderedEuclidN j)
    (x : FockSectorDom M_mode.ν 0) :
    symmSector M_mode.ν 0 η
        (fockRawSector M_mode 0 (Fin.cons α₀ α)
          (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε)))))
        x =
      fockAnnihOp M_mode α₀ ε
        (fun r' => symmSector M_mode.ν r' η (fockRawSector M_mode r' α (euclidLaplace y)))
        0 x := by
  have h_raw : ∀ z : FockSectorDom M_mode.ν 0,
      fockRawSector M_mode 0 (Fin.cons α₀ α)
          (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε)))) z =
        ∑ L' : PartialPairing j 1, ∑ a₀ : Fin 1,
          fockPartialTerm M_mode (Fin.cons α₀ α)
            (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))))
            (PartialPairing.prependPaired L' a₀) z := by
    intro z
    unfold fockRawSector
    rw [← Equiv.sum_comp (PartialPairing.partialPairingSuccZeroEquiv j), Fintype.sum_prod_type]
    rfl
  rw [← symmSector_prependPaired_sum_eq hm M_mode hC α₀ α hε hy x]
  unfold symmSector
  refine congrArg (_ * ·) ?_
  refine Finset.sum_congr (M := ℂ) rfl fun σ _ => ?_
  rw [h_raw]

lemma symmSector_prependShift_succ_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {j r : ℕ} (α₀ : ι) (α : Fin j → ι) {ε : ℝ} (hε : 0 < ε)
    {y : Fin j → Fin 4 → ℝ} (hy : y ∈ posOrderedEuclidN j)
    (x : FockSectorDom M_mode.ν (r + 1)) :
    symmSector M_mode.ν (r + 1) η
        (fockRawSector M_mode (r + 1) (Fin.cons α₀ α)
          (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε)))))
        x =
      fockCreateOp M_mode α₀ ε
        (fun r' => symmSector M_mode.ν r' η (fockRawSector M_mode r' α (euclidLaplace y)))
        r x +
      fockAnnihOp M_mode α₀ ε
        (fun r' => symmSector M_mode.ν r' η (fockRawSector M_mode r' α (euclidLaplace y)))
        (r + 1) x := by
  have h_raw : ∀ z : FockSectorDom M_mode.ν (r + 1),
      fockRawSector M_mode (r + 1) (Fin.cons α₀ α)
          (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε)))) z =
        (∑ L : PartialPairing j r,
          fockPartialTerm M_mode (Fin.cons α₀ α)
            (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))))
            (PartialPairing.prependUnpaired L) z) +
        (∑ L' : PartialPairing j (r + 2), ∑ a₀ : Fin (r + 2),
          fockPartialTerm M_mode (Fin.cons α₀ α)
            (euclidLaplace (Fin.cons (euclidTimeVec ε) (fun i => y i + euclidTimeVec (2 * ε))))
            (PartialPairing.prependPaired L' a₀) z) := by
    intro z
    unfold fockRawSector
    rw [← Equiv.sum_comp (PartialPairing.partialPairingSuccSuccEquiv j r),
        Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  rw [← symmSector_prependUnpaired_sum_eq M_mode α₀ α ε y x,
      ← symmSector_prependPaired_sum_eq hm M_mode hC α₀ α hε hy x,
      ← mul_add]
  unfold symmSector
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [h_raw, mul_add]

lemma liftSectorToFock_zero (ν r : ℕ) :
    liftSectorToFock ν r 0 measurable_const MemLp.zero = 0 := by
  rw [Lp.ext_iff]
  filter_upwards [(memLp_sectorToOmega (ν := ν) (r := r) measurable_const MemLp.zero).coeFn_toLp,
    Lp.coeFn_zero ℂ 2 (fockMeasure ν)] with a ha h0
  unfold liftSectorToFock
  exact ha.trans (by
    rw [h0]
    rcases a with ⟨r', x⟩
    by_cases hr : r' = r
    · simp [sectorToOmega, hr]; rfl
    · simp [sectorToOmega, hr])

lemma liftSectorToFock_add {ν r : ℕ}
    {g₁ g₂ : FockSectorDom ν r → ℂ}
    (hg₁_m : Measurable g₁) (hg₁ : MemLp g₁ 2 (fockSectorMeasure ν r))
    (hg₂_m : Measurable g₂) (hg₂ : MemLp g₂ 2 (fockSectorMeasure ν r)) :
    liftSectorToFock ν r (g₁ + g₂) (hg₁_m.add hg₂_m) (hg₁.add hg₂) =
      liftSectorToFock ν r g₁ hg₁_m hg₁ + liftSectorToFock ν r g₂ hg₂_m hg₂ := by
  rw [Lp.ext_iff]
  filter_upwards [(memLp_sectorToOmega (hg₁_m.add hg₂_m) (hg₁.add hg₂)).coeFn_toLp,
    Lp.coeFn_add (liftSectorToFock ν r g₁ hg₁_m hg₁) (liftSectorToFock ν r g₂ hg₂_m hg₂),
    (memLp_sectorToOmega hg₁_m hg₁).coeFn_toLp,
    (memLp_sectorToOmega hg₂_m hg₂).coeFn_toLp] with a ha h_add ha₁ ha₂
  unfold liftSectorToFock at h_add ⊢
  rw [ha, h_add, Pi.add_apply, ha₁, ha₂]
  rcases a with ⟨r', x⟩
  by_cases hr : r' = r <;> simp [sectorToOmega, hr]

lemma liftSectorToFock_smul {ν r : ℕ} (c : ℂ)
    {g : FockSectorDom ν r → ℂ}
    (hg_m : Measurable g) (hg : MemLp g 2 (fockSectorMeasure ν r)) :
    liftSectorToFock ν r ((fun _ => c) * g) (measurable_const.mul hg_m) (hg.const_mul c) =
      c • liftSectorToFock ν r g hg_m hg := by
  rw [Lp.ext_iff]
  filter_upwards [(memLp_sectorToOmega (measurable_const.mul hg_m) (hg.const_mul c)).coeFn_toLp,
    Lp.coeFn_smul c (liftSectorToFock ν r g hg_m hg),
    (memLp_sectorToOmega hg_m hg).coeFn_toLp] with a ha h_sm ha₁
  unfold liftSectorToFock at h_sm ⊢
  rw [ha, h_sm, Pi.smul_apply, smul_eq_mul, ha₁]
  rcases a with ⟨r', x⟩
  by_cases hr : r' = r <;> simp [sectorToOmega, hr]

lemma liftSectorToFock_congr {ν r : ℕ}
    {g₁ g₂ : FockSectorDom ν r → ℂ}
    (hg₁_m : Measurable g₁) (hg₁ : MemLp g₁ 2 (fockSectorMeasure ν r))
    (hg₂_m : Measurable g₂) (hg₂ : MemLp g₂ 2 (fockSectorMeasure ν r))
    (h_eq : ∀ x, g₁ x = g₂ x) :
    liftSectorToFock ν r g₁ hg₁_m hg₁ = liftSectorToFock ν r g₂ hg₂_m hg₂ := by
  unfold liftSectorToFock
  refine MeasureTheory.MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun a => ?_)
  rcases a with ⟨r', x⟩
  by_cases hr : r' = r <;> simp [sectorToOmega, hr, h_eq]

lemma norm_sq_sum_liftSectorToFock {ν M : ℕ}
    (G : ∀ r : ℕ, FockSectorDom ν r → ℂ)
    (hG_m : ∀ r, Measurable (G r))
    (hG_lp : ∀ r, MemLp (G r) 2 (fockSectorMeasure ν r)) :
    ‖∑ r ∈ Finset.range M, liftSectorToFock ν r (G r) (hG_m r) (hG_lp r)‖ ^ 2 =
      ∑ r ∈ Finset.range M,
        ∫ x : FockSectorDom ν r, ‖G r x‖ ^ 2 ∂(fockSectorMeasure ν r) := by
  have h_diag : ∀ r₁ ∈ Finset.range M,
      ⟪liftSectorToFock ν r₁ (G r₁) (hG_m r₁) (hG_lp r₁),
        ∑ r₂ ∈ Finset.range M, liftSectorToFock ν r₂ (G r₂) (hG_m r₂) (hG_lp r₂)⟫_ℂ =
      (((∫ x : FockSectorDom ν r₁, ‖G r₁ x‖ ^ 2 ∂(fockSectorMeasure ν r₁) : ℝ) : ℂ)) := by
    intro r₁ hr₁
    rw [inner_sum (𝕜 := ℂ), Finset.sum_eq_single r₁]
    · rw [inner_liftSectorToFock_eq (hG_m r₁) (hG_lp r₁) (hG_m r₁) (hG_lp r₁)]
      have h_int_re : Integrable
          (fun x : FockSectorDom ν r₁ => ‖G r₁ x‖ ^ 2) (fockSectorMeasure ν r₁) :=
        (memLp_two_iff_integrable_sq_norm (hG_m r₁).aestronglyMeasurable).mp (hG_lp r₁)
      have h_ofR :
          (∫ x : FockSectorDom ν r₁, ((‖G r₁ x‖ ^ 2 : ℝ) : ℂ) ∂(fockSectorMeasure ν r₁)) =
            (((∫ x : FockSectorDom ν r₁, ‖G r₁ x‖ ^ 2 ∂(fockSectorMeasure ν r₁) : ℝ) : ℂ)) :=
        integral_ofReal
      rw [← h_ofR]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro r₂ _ hne
      exact inner_liftSectorToFock_ne hne.symm (hG_m r₁) (hG_lp r₁) (hG_m r₂) (hG_lp r₂)
    · intro hnot
      exact False.elim (hnot hr₁)
  apply Complex.ofReal_injective
  have h_self :
      (((‖∑ r ∈ Finset.range M, liftSectorToFock ν r (G r) (hG_m r) (hG_lp r)‖ ^ 2 : ℝ) : ℂ)) =
        ⟪∑ r ∈ Finset.range M, liftSectorToFock ν r (G r) (hG_m r) (hG_lp r),
          ∑ r ∈ Finset.range M, liftSectorToFock ν r (G r) (hG_m r) (hG_lp r)⟫_ℂ := by
    simp
  rw [h_self, sum_inner (𝕜 := ℂ), Finset.sum_congr rfl h_diag, Complex.ofReal_sum]

noncomputable def fockConfigSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (A : OSConfig ι)
    (r : ℕ) (x : FockSectorDom M_mode.ν r) : ℂ :=
  symmSector M_mode.ν r η (fockRawSector M_mode r A.2.1 (euclidLaplace A.2.2.val)) x

lemma fockConfigSector_eq_zero_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (A : OSConfig ι)
    {r : ℕ} (hlt : A.1 < r) (x : FockSectorDom M_mode.ν r) :
    fockConfigSector M_mode A r x = 0 := by
  have : IsEmpty (PartialPairing A.1 r) := PartialPairing.isEmpty_of_lt hlt
  unfold fockConfigSector symmSector fockRawSector
  simp

lemma measurable_fockConfigSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (A : OSConfig ι) (r : ℕ) :
    Measurable (fockConfigSector M_mode A r) :=
  measurable_symmSector η
    (measurable_fockRawSector M_mode hC r A.2.1 (partialMomentumBound_euclidLaplace hm A.2.2.2))

lemma memLp_fockConfigSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (A : OSConfig ι) (r : ℕ) :
    MemLp (fockConfigSector M_mode A r) 2 (fockSectorMeasure M_mode.ν r) :=
  memLp_symmSector η
    (memLp_fockRawSector M_mode hC r A.2.1 (partialMomentumBound_euclidLaplace hm A.2.2.2))

noncomputable def fockSumSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C)
    {κ : Type*} (S_fin : Finset κ) (c : κ → ℂ) (cfg : κ → OSConfig ι)
    (r : ℕ) (x : FockSectorDom M_mode.ν r) : ℂ :=
  ∑ a ∈ S_fin, c a * fockConfigSector M_mode (cfg a) r x

lemma measurable_fockSumSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {κ : Type*} (S_fin : Finset κ) (c : κ → ℂ) (cfg : κ → OSConfig ι) (r : ℕ) :
    Measurable (fockSumSector M_mode S_fin c cfg r) :=
  Finset.measurable_sum S_fin fun a _ =>
    measurable_const.mul (measurable_fockConfigSector hm M_mode hC (cfg a) r)

lemma memLp_fockSumSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {κ : Type*} (S_fin : Finset κ) (c : κ → ℂ) (cfg : κ → OSConfig ι) (r : ℕ) :
    MemLp (fockSumSector M_mode S_fin c cfg r) 2 (fockSectorMeasure M_mode.ν r) :=
  memLp_finsetSum S_fin fun a _ =>
    (memLp_fockConfigSector hm M_mode hC (cfg a) r).const_mul (c a)

lemma fockSumSector_eq_zero_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C)
    {κ : Type*} (S_fin : Finset κ) (c : κ → ℂ) (cfg : κ → OSConfig ι)
    {r : ℕ} (hlt : ∀ a ∈ S_fin, (cfg a).1 < r) (x : FockSectorDom M_mode.ν r) :
    fockSumSector M_mode S_fin c cfg r x = 0 := by
  unfold fockSumSector
  exact Finset.sum_eq_zero fun a ha => by
    rw [fockConfigSector_eq_zero_of_lt M_mode (cfg a) (hlt a ha), mul_zero]

lemma sum_fockOSMap_eq_sum_liftSectorToFock {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    {κ : Type*} (S_fin : Finset κ) (c : κ → ℂ) (cfg : κ → OSConfig ι)
    {N : ℕ} (hN : ∀ a ∈ S_fin, (cfg a).1 ≤ N) :
    (∑ a ∈ S_fin, c a • fockOSMap hm M_mode hC (cfg a)) =
      ∑ r ∈ Finset.range (N + 1),
        liftSectorToFock M_mode.ν r
          (fockSumSector M_mode S_fin c cfg r)
          (measurable_fockSumSector hm M_mode hC S_fin c cfg r)
          (memLp_fockSumSector hm M_mode hC S_fin c cfg r) := by
  classical
  have h_single : ∀ A : OSConfig ι, A.1 ≤ N →
      fockOSMap hm M_mode hC A =
        ∑ r ∈ Finset.range (N + 1),
          liftSectorToFock M_mode.ν r
            (fockConfigSector M_mode A r)
            (measurable_fockConfigSector hm M_mode hC A r)
            (memLp_fockConfigSector hm M_mode hC A r) := by
    intro A hA
    unfold fockOSMap fockMomentumVec
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hA)) fun r _ hr_not => ?_
    have hlt : A.1 < r := by
      rw [Finset.mem_range] at hr_not
      omega
    change liftSectorToFock M_mode.ν r (fockConfigSector M_mode A r)
      (measurable_fockConfigSector hm M_mode hC A r)
      (memLp_fockConfigSector hm M_mode hC A r) = 0
    exact (liftSectorToFock_congr (g₂ := 0) _ _
      measurable_const MemLp.zero
      (fockConfigSector_eq_zero_of_lt M_mode A hlt)).trans
      (liftSectorToFock_zero M_mode.ν r)
  have h_lift_sum : ∀ r : ℕ,
      liftSectorToFock M_mode.ν r
        (fockSumSector M_mode S_fin c cfg r)
        (measurable_fockSumSector hm M_mode hC S_fin c cfg r)
        (memLp_fockSumSector hm M_mode hC S_fin c cfg r) =
      ∑ a ∈ S_fin, c a •
        liftSectorToFock M_mode.ν r
          (fockConfigSector M_mode (cfg a) r)
          (measurable_fockConfigSector hm M_mode hC (cfg a) r)
          (memLp_fockConfigSector hm M_mode hC (cfg a) r) := by
    intro r
    clear h_single hN
    induction S_fin using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact (liftSectorToFock_congr (g₂ := 0) _ _
        measurable_const MemLp.zero
        (fun _ => Finset.sum_empty)).trans (liftSectorToFock_zero M_mode.ν r)
    | @insert a₀ s ha₀ ih =>
      rw [Finset.sum_insert ha₀, ← ih]
      have hm1 : Measurable
          ((fun _ : FockSectorDom M_mode.ν r => c a₀) *
            fockConfigSector M_mode (cfg a₀) r) :=
        measurable_const.mul (measurable_fockConfigSector hm M_mode hC (cfg a₀) r)
      have hlp1 : MemLp
          ((fun _ : FockSectorDom M_mode.ν r => c a₀) *
            fockConfigSector M_mode (cfg a₀) r) 2 (fockSectorMeasure M_mode.ν r) :=
        (memLp_fockConfigSector hm M_mode hC (cfg a₀) r).const_mul (c a₀)
      have h_eq : ∀ x, fockSumSector M_mode (insert a₀ s) c cfg r x =
          (((fun _ : FockSectorDom M_mode.ν r => c a₀) *
            fockConfigSector M_mode (cfg a₀) r) +
            fockSumSector M_mode s c cfg r) x := fun x => Finset.sum_insert ha₀
      rw [liftSectorToFock_congr _ _
          (hm1.add (measurable_fockSumSector hm M_mode hC s c cfg r))
          (hlp1.add (memLp_fockSumSector hm M_mode hC s c cfg r)) h_eq,
          liftSectorToFock_add hm1 hlp1
            (measurable_fockSumSector hm M_mode hC s c cfg r)
            (memLp_fockSumSector hm M_mode hC s c cfg r),
          liftSectorToFock_smul (c a₀)
            (measurable_fockConfigSector hm M_mode hC (cfg a₀) r)
            (memLp_fockConfigSector hm M_mode hC (cfg a₀) r)]
  have h_each : ∀ a ∈ S_fin,
      c a • fockOSMap hm M_mode hC (cfg a) =
        ∑ r ∈ Finset.range (N + 1),
          c a • liftSectorToFock M_mode.ν r
            (fockConfigSector M_mode (cfg a) r)
            (measurable_fockConfigSector hm M_mode hC (cfg a) r)
            (memLp_fockConfigSector hm M_mode hC (cfg a) r) := by
    intro a ha
    rw [h_single (cfg a) (hN a ha), Finset.smul_sum]
  rw [Finset.sum_congr rfl h_each, Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => (h_lift_sum r).symm

lemma finset_sq_sum_le_card_mul_sum_sq {α_t : Type*} (s : Finset α_t) (f : α_t → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h_nn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_exp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h_pt : ∀ i ∈ s, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := by
      intro i _
      have h_ij : ∀ j : α_t, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 :=
        fun _ => by ring
      simp_rw [h_ij]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h_pt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

lemma sq_integral_mul_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℝ} (hu_m : Measurable u) (hv_m : Measurable v)
    (hu_nn : ∀ a, 0 ≤ u a) (hv_nn : ∀ a, 0 ≤ v a)
    (hu_sq : Integrable (fun a => u a ^ 2) μ)
    (hv_sq : Integrable (fun a => v a ^ 2) μ) :
    (∫ a, u a * v a ∂μ) ^ 2 ≤ (∫ a, u a ^ 2 ∂μ) * (∫ a, v a ^ 2 ∂μ) := by
  have hu_lp : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq_norm hu_m.aestronglyMeasurable).mpr
      (hu_sq.congr (Filter.Eventually.of_forall fun a => by
        dsimp only
        rw [Real.norm_of_nonneg (hu_nn a)]))
  have hv_lp : MemLp v 2 μ :=
    (memLp_two_iff_integrable_sq_norm hv_m.aestronglyMeasurable).mpr
      (hv_sq.congr (Filter.Eventually.of_forall fun a => by
        dsimp only
        rw [Real.norm_of_nonneg (hv_nn a)]))
  let x' : Lp ℝ 2 μ := hu_lp.toLp u
  let y' : Lp ℝ 2 μ := hv_lp.toLp v
  have h_xy : (∫ a, u a * v a ∂μ) = ⟪x', y'⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_lp.coeFn_toLp, hv_lp.coeFn_toLp] with a hxa hya
    dsimp [x', y']
    rw [hxa, hya, conj_trivial, mul_comm]
  have h_xx : (∫ a, u a ^ 2 ∂μ) = ‖x'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu_lp.coeFn_toLp] with a hxa
    dsimp [x']
    rw [hxa, conj_trivial, sq]
  have h_yy : (∫ a, v a ^ 2 ∂μ) = ‖y'‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv_lp.coeFn_toLp] with a hya
    dsimp [y']
    rw [hya, conj_trivial, sq]
  have h_int_nn : 0 ≤ ∫ a, u a * v a ∂μ :=
    integral_nonneg fun a => mul_nonneg (hu_nn a) (hv_nn a)
  have h_cs : ∫ a, u a * v a ∂μ ≤ ‖x'‖ * ‖y'‖ := by
    rw [h_xy]
    exact real_inner_le_norm x' y'
  calc (∫ a, u a * v a ∂μ) ^ 2
      ≤ (‖x'‖ * ‖y'‖) ^ 2 := pow_le_pow_left₀ h_int_nn h_cs 2
    _ = ‖x'‖ ^ 2 * ‖y'‖ ^ 2 := mul_pow _ _ 2
    _ = (∫ a, u a ^ 2 ∂μ) * (∫ a, v a ^ 2 ∂μ) := by rw [h_xx, h_yy]

lemma integrable_fockSectorMeasure_iff_forall_spin {ν r : ℕ}
    {h : FockSectorDom ν r → ℝ} (hh_m : Measurable h) :
    Integrable h (fockSectorMeasure ν r) ↔
      ∀ s : Fin r → Fin ν, Integrable (fun k : Fin r → Fin 3 → ℝ => h (k, s)) volume := by
  have h_lint : (∫⁻ x : FockSectorDom ν r, ‖h x‖ₑ ∂(fockSectorMeasure ν r)) =
      ∑ s : Fin r → Fin ν, ∫⁻ k : Fin r → Fin 3 → ℝ, ‖h (k, s)‖ₑ ∂volume := by
    unfold fockSectorMeasure
    rw [lintegral_prod_symm _ hh_m.eNorm.aemeasurable, lintegral_fintype]
    simp
  constructor
  · intro hh s
    refine ⟨(hh_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
    have h_fin := hh.hasFiniteIntegral
    unfold HasFiniteIntegral at h_fin ⊢
    rw [h_lint, ENNReal.sum_lt_top] at h_fin
    exact h_fin s (Finset.mem_univ s)
  · intro hs
    refine ⟨hh_m.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [h_lint, ENNReal.sum_lt_top]
    intro s _
    exact (hs s).hasFiniteIntegral

lemma integral_fockSectorMeasure_eq_sum_spin {ν r : ℕ}
    {h : FockSectorDom ν r → ℝ} (hh : Integrable h (fockSectorMeasure ν r)) :
    (∫ x : FockSectorDom ν r, h x ∂(fockSectorMeasure ν r)) =
      ∑ s : Fin r → Fin ν, ∫ k : Fin r → Fin 3 → ℝ, h (k, s) ∂volume := by
  unfold fockSectorMeasure at hh ⊢
  rw [integral_prod_symm _ hh, integral_fintype_count]

lemma sq_exp_neg_two_mul_sum_massShellEnergy_le {m : ℝ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) {r : ℕ} (k : Fin r → Fin 3 → ℝ) :
    (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (k b)))) ^ 2 ≤
      Real.exp (-(4 * ε * (r : ℝ) * m)) := by
  have h_sum : (r : ℝ) * m ≤ ∑ b : Fin r, massShellEnergy m (k b) := by
    calc (r : ℝ) * m = ∑ _b : Fin r, m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ b : Fin r, massShellEnergy m (k b) :=
          Finset.sum_le_sum fun b _ => massShellEnergy_ge_mass hm (k b)
  rw [sq, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith)

noncomputable def conjModeBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) : ℝ :=
  (∑ α₁ : ι, ∑ c : ι, ‖S.C α₁ c‖) * M_mode.M

lemma conjModeBound_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) :
    0 ≤ conjModeBound M_mode :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) M_mode.hM

noncomputable def uCreate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (ε : ℝ)
    (G : ∀ r : ℕ, FockSectorDom M_mode.ν r → ℂ)
    (r : ℕ) (x : FockSectorDom M_mode.ν (r + 1)) : ℝ :=
  M_mode.M ^ 2 * Real.exp (-(4 * ε * (r : ℝ) * m)) *
    ∑ p : Fin (r + 1),
      Real.exp (-(2 * ε * massShellEnergy m (x.1 p))) *
        ‖G r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)‖ ^ 2

lemma norm_sq_fockCreateOp_le_uCreate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (α₀ : ι) {ε : ℝ} (hε : 0 < ε)
    (G : ∀ r : ℕ, FockSectorDom M_mode.ν r → ℂ)
    (r : ℕ) (x : FockSectorDom M_mode.ν (r + 1)) :
    ‖fockCreateOp M_mode α₀ ε G r x‖ ^ 2 ≤ uCreate M_mode ε G r x := by
  unfold fockCreateOp uCreate
  have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h_pref_sq : ‖(((Real.sqrt (r + 1 : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((r : ℝ) + 1)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt hr_pos.le]
  rw [norm_mul, mul_pow, h_pref_sq]
  let term : Fin (r + 1) → ℂ := fun p =>
    η ^ (p : ℕ) *
      ((Real.exp (-(ε * massShellEnergy m (x.1 p))) : ℂ) * M_mode.w (x.2 p) (x.1 p) α₀) *
      (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 (p.succAbove b)))) : ℂ) *
      G r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)
  have h_sum_sq : ‖∑ p : Fin (r + 1), term p‖ ^ 2 ≤
      ((r : ℝ) + 1) * ∑ p : Fin (r + 1), ‖term p‖ ^ 2 := by
    have h_tri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ term) 2
    have h_cs := finset_sq_sum_le_card_mul_sum_sq Finset.univ (fun p => ‖term p‖)
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h_cs
    exact h_tri.trans h_cs
  have h_each : ∀ p : Fin (r + 1),
      ‖term p‖ ^ 2 ≤
        M_mode.M ^ 2 * Real.exp (-(4 * ε * (r : ℝ) * m)) *
          (Real.exp (-(2 * ε * massShellEnergy m (x.1 p))) *
            ‖G r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)‖ ^ 2) := by
    intro p
    dsimp [term]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_eta_pow M_mode.hη, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hw_sq : ‖M_mode.w (x.2 p) (x.1 p) α₀‖ ^ 2 ≤ M_mode.M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (M_mode.norm_w_le (x.2 p) (x.1 p) α₀) 2
    have he₁_sq : (Real.exp (-(ε * massShellEnergy m (x.1 p)))) ^ 2 =
        Real.exp (-(2 * ε * massShellEnergy m (x.1 p))) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have he₂_sq := sq_exp_neg_two_mul_sum_massShellEnergy_le hm hε (x.1 ∘ p.succAbove)
    calc (Real.exp (-(ε * massShellEnergy m (x.1 p))) * ‖M_mode.w (x.2 p) (x.1 p) α₀‖ *
            Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 (p.succAbove b)))) *
            ‖G r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)‖) ^ 2
        = (Real.exp (-(ε * massShellEnergy m (x.1 p)))) ^ 2 *
            ‖M_mode.w (x.2 p) (x.1 p) α₀‖ ^ 2 *
            (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 (p.succAbove b))))) ^ 2 *
            ‖G r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)‖ ^ 2 := by ring
      _ ≤ Real.exp (-(2 * ε * massShellEnergy m (x.1 p))) * M_mode.M ^ 2 *
            Real.exp (-(4 * ε * (r : ℝ) * m)) *
            ‖G r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)‖ ^ 2 := by
          rw [he₁_sq]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hw_sq (Real.exp_pos _).le)
            he₂_sq (sq_nonneg _) (by positivity)
      _ = M_mode.M ^ 2 * Real.exp (-(4 * ε * (r : ℝ) * m)) *
            (Real.exp (-(2 * ε * massShellEnergy m (x.1 p))) *
              ‖G r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)‖ ^ 2) := by ring
  calc ((r : ℝ) + 1)⁻¹ * ‖∑ p : Fin (r + 1), term p‖ ^ 2
      ≤ ((r : ℝ) + 1)⁻¹ * (((r : ℝ) + 1) * ∑ p : Fin (r + 1), ‖term p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h_sum_sq (by positivity)
    _ = ∑ p : Fin (r + 1), ‖term p‖ ^ 2 := inv_mul_cancel_left₀ hr_pos.ne' _
    _ ≤ ∑ p : Fin (r + 1),
          M_mode.M ^ 2 * Real.exp (-(4 * ε * (r : ℝ) * m)) *
            (Real.exp (-(2 * ε * massShellEnergy m (x.1 p))) *
              ‖G r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)‖ ^ 2) :=
        Finset.sum_le_sum fun p _ => h_each p
    _ = _ := (Finset.mul_sum _ _ _).symm

lemma integrable_and_sum_spin_uCreate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) {ε : ℝ} (hε : 0 < ε)
    (G : ∀ r : ℕ, FockSectorDom M_mode.ν r → ℂ) (r : ℕ)
    (hG_m : Measurable (G r)) (hG_lp : MemLp (G r) 2 (fockSectorMeasure M_mode.ν r)) :
    (∀ s : Fin (r + 1) → Fin M_mode.ν,
      Integrable (fun k : Fin (r + 1) → Fin 3 → ℝ => uCreate M_mode ε G r (k, s)) volume) ∧
    (∑ s : Fin (r + 1) → Fin M_mode.ν,
      ∫ k : Fin (r + 1) → Fin 3 → ℝ, uCreate M_mode ε G r (k, s)) =
      ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) *
        ((M_mode.ν : ℝ) * M_mode.M ^ 2 *
          ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) *
        ∫ y : FockSectorDom M_mode.ν r, ‖G r y‖ ^ 2 ∂(fockSectorMeasure M_mode.ν r) := by
  have hG_sq_int : Integrable
      (fun y : FockSectorDom M_mode.ν r => ‖G r y‖ ^ 2) (fockSectorMeasure M_mode.ν r) :=
    (memLp_two_iff_integrable_sq_norm hG_m.aestronglyMeasurable).mp hG_lp
  have hG_sq_m : Measurable (fun y : FockSectorDom M_mode.ν r => ‖G r y‖ ^ 2) :=
    (hG_m.norm).pow_const 2
  have hG_spin : ∀ s' : Fin r → Fin M_mode.ν,
      Integrable (fun k' : Fin r → Fin 3 → ℝ => ‖G r (k', s')‖ ^ 2) volume :=
    (integrable_fockSectorMeasure_iff_forall_spin hG_sq_m).mp hG_sq_int
  have h_exp_int : Integrable
      (fun q₀ : Fin 3 → ℝ => Real.exp (-(2 * ε * massShellEnergy m q₀))) volume :=
    integrable_exp_neg_massShellEnergy hm (mul_pos two_pos hε)
  have h_p_int : ∀ (p : Fin (r + 1)) (s : Fin (r + 1) → Fin M_mode.ν),
      Integrable (fun k : Fin (r + 1) → Fin 3 → ℝ =>
        Real.exp (-(2 * ε * massShellEnergy m (k p))) *
          ‖G r (k ∘ p.succAbove, s ∘ p.succAbove)‖ ^ 2) volume := by
    intro p s
    let mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => Fin 3 → ℝ) p).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Fin 3 → ℝ) p).symm
    refine (mp.integrable_comp_emb e.measurableEmbedding).mp ?_
    have h_eq : ((fun k : Fin (r + 1) → Fin 3 → ℝ =>
        Real.exp (-(2 * ε * massShellEnergy m (k p))) *
          ‖G r (k ∘ p.succAbove, s ∘ p.succAbove)‖ ^ 2) ∘ ⇑e) =
        fun qk : (Fin 3 → ℝ) × (Fin r → Fin 3 → ℝ) =>
          Real.exp (-(2 * ε * massShellEnergy m qk.1)) *
            ‖G r (qk.2, s ∘ p.succAbove)‖ ^ 2 := by
      ext ⟨q₀, k'⟩
      dsimp only [Function.comp_apply]
      have h1 : e (q₀, k') p = q₀ := by simp [e]
      have h2 : e (q₀, k') ∘ p.succAbove = k' := by ext b; simp [e]
      rw [h1, h2]
    change Integrable (((fun k : Fin (r + 1) → Fin 3 → ℝ =>
      Real.exp (-(2 * ε * massShellEnergy m (k p))) *
        ‖G r (k ∘ p.succAbove, s ∘ p.succAbove)‖ ^ 2) ∘ ⇑e)) (volume.prod volume)
    rw [h_eq]
    exact h_exp_int.smul_prod (hG_spin (s ∘ p.succAbove))
  have h_p_val : ∀ (p : Fin (r + 1)) (s : Fin (r + 1) → Fin M_mode.ν),
      (∫ k : Fin (r + 1) → Fin 3 → ℝ,
        Real.exp (-(2 * ε * massShellEnergy m (k p))) *
          ‖G r (k ∘ p.succAbove, s ∘ p.succAbove)‖ ^ 2) =
      (∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) *
        ∫ k' : Fin r → Fin 3 → ℝ, ‖G r (k', s ∘ p.succAbove)‖ ^ 2 := by
    intro p s
    let mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => Fin 3 → ℝ) p).symm
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Fin 3 → ℝ) p).symm
    rw [← mp.integral_comp']
    have h_eq : (fun qk : (Fin 3 → ℝ) × (Fin r → Fin 3 → ℝ) =>
        Real.exp (-(2 * ε * massShellEnergy m (e qk p))) *
          ‖G r (e qk ∘ p.succAbove, s ∘ p.succAbove)‖ ^ 2) =
        fun qk => Real.exp (-(2 * ε * massShellEnergy m qk.1)) *
          ‖G r (qk.2, s ∘ p.succAbove)‖ ^ 2 := by
      ext ⟨q₀, k'⟩
      have h1 : e (q₀, k') p = q₀ := by simp [e]
      have h2 : e (q₀, k') ∘ p.succAbove = k' := by ext b; simp [e]
      rw [h1, h2]
    rw [h_eq, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.integral_prod
          (fun qk : (Fin 3 → ℝ) × (Fin r → Fin 3 → ℝ) =>
            Real.exp (-(2 * ε * massShellEnergy m qk.1)) *
              ‖G r (qk.2, s ∘ p.succAbove)‖ ^ 2)
          (h_exp_int.smul_prod (hG_spin (s ∘ p.succAbove)))]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
  refine ⟨fun s => ?_, ?_⟩
  · unfold uCreate
    exact (integrable_finsetSum Finset.univ fun p _ => h_p_int p s).const_mul _
  · have h_each_s : ∀ s : Fin (r + 1) → Fin M_mode.ν,
        (∫ k : Fin (r + 1) → Fin 3 → ℝ, uCreate M_mode ε G r (k, s)) =
          M_mode.M ^ 2 * Real.exp (-(4 * ε * (r : ℝ) * m)) *
            ∑ p : Fin (r + 1),
              (∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) *
                ∫ k' : Fin r → Fin 3 → ℝ, ‖G r (k', s ∘ p.succAbove)‖ ^ 2 := by
      intro s
      unfold uCreate
      rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun p _ => h_p_int p s]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun p _ => h_p_val p s)
    simp_rw [h_each_s]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h_each_p : ∀ p : Fin (r + 1),
        (∑ s : Fin (r + 1) → Fin M_mode.ν,
          (∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) *
            ∫ k' : Fin r → Fin 3 → ℝ, ‖G r (k', s ∘ p.succAbove)‖ ^ 2) =
        (M_mode.ν : ℝ) *
          (∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) *
          ∫ y : FockSectorDom M_mode.ν r, ‖G r y‖ ^ 2 ∂(fockSectorMeasure M_mode.ν r) := by
      intro p
      let es := (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (r + 1) => Fin M_mode.ν) p).toEquiv.symm
      rw [← Equiv.sum_comp es, Fintype.sum_prod_type]
      have h_es : ∀ (s₀ : Fin M_mode.ν) (s' : Fin r → Fin M_mode.ν),
          es (s₀, s') ∘ p.succAbove = s' := by
        intro s₀ s'
        ext b
        simp [es]
      simp_rw [h_es]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, ← integral_fockSectorMeasure_eq_sum_spin hG_sq_int]
      ring
    simp_rw [h_each_p]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
    ring

noncomputable def uAnnih {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (ε : ℝ)
    (G : ∀ r : ℕ, FockSectorDom M_mode.ν r → ℂ)
    (r : ℕ) (x : FockSectorDom M_mode.ν r) : ℝ :=
  ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) *
    ((M_mode.ν : ℝ) * conjModeBound M_mode ^ 2 *
      ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) *
    ∑ s₀ : Fin M_mode.ν,
      ∫ q₀ : Fin 3 → ℝ, ‖G (r + 1) (Fin.cons q₀ x.1, Fin.cons s₀ x.2)‖ ^ 2

lemma integrable_and_ae_le_uAnnih {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (α₀ : ι) {ε : ℝ} (hε : 0 < ε)
    (G : ∀ r : ℕ, FockSectorDom M_mode.ν r → ℂ) (r : ℕ)
    (hG_m : Measurable (G (r + 1)))
    (hG_lp : MemLp (G (r + 1)) 2 (fockSectorMeasure M_mode.ν (r + 1))) :
    (∀ s : Fin r → Fin M_mode.ν,
      Integrable (fun k : Fin r → Fin 3 → ℝ => uAnnih M_mode ε G r (k, s)) volume) ∧
    (∀ s : Fin r → Fin M_mode.ν, ∀ᵐ k : Fin r → Fin 3 → ℝ ∂volume,
      ‖fockAnnihOp M_mode α₀ ε G r (k, s)‖ ^ 2 ≤ uAnnih M_mode ε G r (k, s)) ∧
    (∑ s : Fin r → Fin M_mode.ν,
      ∫ k : Fin r → Fin 3 → ℝ, uAnnih M_mode ε G r (k, s)) =
      ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) *
        ((M_mode.ν : ℝ) * conjModeBound M_mode ^ 2 *
          ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) *
        ∫ y : FockSectorDom M_mode.ν (r + 1),
          ‖G (r + 1) y‖ ^ 2 ∂(fockSectorMeasure M_mode.ν (r + 1)) := by
  have hG_sq_int : Integrable
      (fun y : FockSectorDom M_mode.ν (r + 1) => ‖G (r + 1) y‖ ^ 2)
      (fockSectorMeasure M_mode.ν (r + 1)) :=
    (memLp_two_iff_integrable_sq_norm hG_m.aestronglyMeasurable).mp hG_lp
  have hG_sq_m : Measurable (fun y : FockSectorDom M_mode.ν (r + 1) => ‖G (r + 1) y‖ ^ 2) :=
    (hG_m.norm).pow_const 2
  have hG_spin : ∀ s_ext : Fin (r + 1) → Fin M_mode.ν,
      Integrable (fun k_ext : Fin (r + 1) → Fin 3 → ℝ =>
        ‖G (r + 1) (k_ext, s_ext)‖ ^ 2) volume :=
    (integrable_fockSectorMeasure_iff_forall_spin hG_sq_m).mp hG_sq_int
  let mp₀ := (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => Fin 3 → ℝ) 0).symm
  let e₀ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Fin 3 → ℝ) 0).symm
  have he₀ : ∀ (q₀ : Fin 3 → ℝ) (k : Fin r → Fin 3 → ℝ), e₀ (q₀, k) = Fin.cons q₀ k := by
    intro q₀ k
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [e₀]
  have h_prod : ∀ (s₀ : Fin M_mode.ν) (s : Fin r → Fin M_mode.ν),
      Integrable (fun qk : (Fin 3 → ℝ) × (Fin r → Fin 3 → ℝ) =>
        ‖G (r + 1) (Fin.cons qk.1 qk.2, Fin.cons s₀ s)‖ ^ 2) (volume.prod volume) := by
    intro s₀ s
    have hp := (mp₀.integrable_comp_emb e₀.measurableEmbedding).mpr (hG_spin (Fin.cons s₀ s))
    refine hp.congr (Filter.Eventually.of_forall fun ⟨q₀, k⟩ => ?_)
    change ‖G (r + 1) (e₀ (q₀, k), Fin.cons s₀ s)‖ ^ 2 =
      ‖G (r + 1) (Fin.cons q₀ k, Fin.cons s₀ s)‖ ^ 2
    rw [he₀]
  have h_right : ∀ (s₀ : Fin M_mode.ν) (s : Fin r → Fin M_mode.ν),
      Integrable (fun k : Fin r → Fin 3 → ℝ =>
        ∫ q₀ : Fin 3 → ℝ, ‖G (r + 1) (Fin.cons q₀ k, Fin.cons s₀ s)‖ ^ 2) volume :=
    fun s₀ s => (h_prod s₀ s).integral_prod_right
  have h_exp2 : Integrable
      (fun q₀ : Fin 3 → ℝ => Real.exp (-(2 * ε * massShellEnergy m q₀))) volume :=
    integrable_exp_neg_massShellEnergy hm (mul_pos two_pos hε)
  refine ⟨fun s => ?_, fun s => ?_, ?_⟩
  · unfold uAnnih
    exact (integrable_finsetSum Finset.univ fun s₀ _ => h_right s₀ s).const_mul _
  · have h_ae : ∀ᵐ k : Fin r → Fin 3 → ℝ ∂volume, ∀ s₀ : Fin M_mode.ν,
        Integrable (fun q₀ : Fin 3 → ℝ =>
          ‖G (r + 1) (Fin.cons q₀ k, Fin.cons s₀ s)‖ ^ 2) volume :=
      Filter.eventually_all.mpr fun s₀ =>
        ((integrable_prod_iff' (h_prod s₀ s).1).mp (h_prod s₀ s)).1
    filter_upwards [h_ae] with k hk
    unfold fockAnnihOp uAnnih
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    have h_sqrt_sq : ‖(Real.sqrt (r + 1 : ℝ) : ℂ)‖ ^ 2 = (r : ℝ) + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hr_nn]
    have h_damp_sq :
        ‖(Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (k b))) : ℂ)‖ ^ 2 ≤
          Real.exp (-(4 * ε * (r : ℝ) * m)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact sq_exp_neg_two_mul_sum_massShellEnergy_le hm hε k
    let I_s : Fin M_mode.ν → ℂ := fun s₀ =>
      ∫ q₀ : Fin 3 → ℝ,
        ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
          G (r + 1) (Fin.cons q₀ k, Fin.cons s₀ s)
    have h_I_sq : ∀ s₀ : Fin M_mode.ν,
        ‖I_s s₀‖ ^ 2 ≤
          (conjModeBound M_mode ^ 2 *
            ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) *
            ∫ q₀ : Fin 3 → ℝ, ‖G (r + 1) (Fin.cons q₀ k, Fin.cons s₀ s)‖ ^ 2 := by
      intro s₀
      let u : (Fin 3 → ℝ) → ℝ := fun q₀ =>
        conjModeBound M_mode * Real.exp (-(ε * massShellEnergy m q₀))
      let v : (Fin 3 → ℝ) → ℝ := fun q₀ =>
        ‖G (r + 1) (Fin.cons q₀ k, Fin.cons s₀ s)‖
      have hu_m : Measurable u :=
        measurable_const.mul
          (Real.continuous_exp.comp
            ((continuous_const.mul (continuous_massShellEnergy m)).neg)).measurable
      have h_cons_m : Measurable
          (fun q₀ : Fin 3 → ℝ =>
            ((Fin.cons q₀ k : Fin (r + 1) → Fin 3 → ℝ),
              (Fin.cons s₀ s : Fin (r + 1) → Fin M_mode.ν))) :=
        (measurable_finCons_left k).prodMk measurable_const
      have hv_m : Measurable v := (hG_m.comp h_cons_m).norm
      have hu_sq_eq : (fun q₀ : Fin 3 → ℝ => u q₀ ^ 2) =
          fun q₀ => conjModeBound M_mode ^ 2 * Real.exp (-(2 * ε * massShellEnergy m q₀)) := by
        ext q₀
        dsimp [u]
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        ring_nf
      have hu_sq : Integrable (fun q₀ => u q₀ ^ 2) volume := by
        rw [hu_sq_eq]
        exact h_exp2.const_mul _
      have hv_sq : Integrable (fun q₀ => v q₀ ^ 2) volume := hk s₀
      have huv_int : Integrable (fun q₀ => u q₀ * v q₀) volume := by
        refine (hu_sq.add hv_sq).mono' (hu_m.mul hv_m).aestronglyMeasurable
          (Filter.Eventually.of_forall fun q₀ => ?_)
        have hu0 : 0 ≤ u q₀ := mul_nonneg (conjModeBound_nonneg M_mode) (Real.exp_pos _).le
        have hv0 : 0 ≤ v q₀ := norm_nonneg _
        rw [Real.norm_of_nonneg (mul_nonneg hu0 hv0)]
        change u q₀ * v q₀ ≤ u q₀ ^ 2 + v q₀ ^ 2
        nlinarith [sq_nonneg (u q₀ - v q₀), mul_nonneg hu0 hv0]
      have h_norm_le : ‖I_s s₀‖ ≤ ∫ q₀ : Fin 3 → ℝ, u q₀ * v q₀ := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          huv_int (Filter.Eventually.of_forall fun q₀ => ?_)
        dsimp only [u, v]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc Real.exp (-(ε * massShellEnergy m q₀)) * ‖conjMode M_mode s₀ q₀ α₀‖
            ≤ Real.exp (-(ε * massShellEnergy m q₀)) * conjModeBound M_mode :=
              mul_le_mul_of_nonneg_left (norm_conjMode_le M_mode s₀ q₀ α₀) (Real.exp_pos _).le
          _ = conjModeBound M_mode * Real.exp (-(ε * massShellEnergy m q₀)) := mul_comm _ _
      calc ‖I_s s₀‖ ^ 2
          ≤ (∫ q₀ : Fin 3 → ℝ, u q₀ * v q₀) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h_norm_le 2
        _ ≤ (∫ q₀ : Fin 3 → ℝ, u q₀ ^ 2) * ∫ q₀ : Fin 3 → ℝ, v q₀ ^ 2 :=
            sq_integral_mul_le_of_nonneg hu_m hv_m
              (fun _ => mul_nonneg (conjModeBound_nonneg M_mode) (Real.exp_pos _).le)
              (fun _ => norm_nonneg _) hu_sq hv_sq
        _ = (conjModeBound M_mode ^ 2 *
              ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) *
              ∫ q₀ : Fin 3 → ℝ, ‖G (r + 1) (Fin.cons q₀ k, Fin.cons s₀ s)‖ ^ 2 := by
            rw [hu_sq_eq, integral_const_mul]
    have h_sum_I : ‖∑ s₀ : Fin M_mode.ν, I_s s₀‖ ^ 2 ≤
        (M_mode.ν : ℝ) * ∑ s₀ : Fin M_mode.ν, ‖I_s s₀‖ ^ 2 := by
      have h_tri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ I_s) 2
      have h_cs := finset_sq_sum_le_card_mul_sum_sq Finset.univ (fun s₀ => ‖I_s s₀‖)
      rw [Finset.card_univ, Fintype.card_fin] at h_cs
      exact h_tri.trans h_cs
    rw [norm_mul, norm_mul, mul_pow, mul_pow, h_sqrt_sq]
    calc ((r : ℝ) + 1) *
          ‖(Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (k b))) : ℂ)‖ ^ 2 *
          ‖∑ s₀ : Fin M_mode.ν, I_s s₀‖ ^ 2
        ≤ ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) *
            ((M_mode.ν : ℝ) * ∑ s₀ : Fin M_mode.ν, ‖I_s s₀‖ ^ 2) := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left h_damp_sq hr_nn)
            h_sum_I (sq_nonneg _) (by positivity)
      _ ≤ ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) *
            ((M_mode.ν : ℝ) *
              ∑ s₀ : Fin M_mode.ν,
                (conjModeBound M_mode ^ 2 *
                  ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) *
                  ∫ q₀ : Fin 3 → ℝ, ‖G (r + 1) (Fin.cons q₀ k, Fin.cons s₀ s)‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s₀ _ => h_I_sq s₀) (by positivity)
      _ = _ := by
          rw [← Finset.mul_sum]
          ring
  · let pref_a : ℝ := ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) *
      ((M_mode.ν : ℝ) * conjModeBound M_mode ^ 2 *
        ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀)))
    have h_each_s : ∀ s : Fin r → Fin M_mode.ν,
        (∫ k : Fin r → Fin 3 → ℝ, uAnnih M_mode ε G r (k, s)) =
          pref_a *
            ∑ s₀ : Fin M_mode.ν,
              ∫ k_ext : Fin (r + 1) → Fin 3 → ℝ,
                ‖G (r + 1) (k_ext, Fin.cons s₀ s)‖ ^ 2 := by
      intro s
      unfold uAnnih
      change (∫ k : Fin r → Fin 3 → ℝ,
        pref_a * ∑ s₀ : Fin M_mode.ν,
          ∫ q₀ : Fin 3 → ℝ, ‖G (r + 1) (Fin.cons q₀ k, Fin.cons s₀ s)‖ ^ 2) = _
      rw [integral_const_mul,
          MeasureTheory.integral_finsetSum Finset.univ fun s₀ _ => h_right s₀ s]
      refine congrArg (pref_a * ·) (Finset.sum_congr rfl fun s₀ _ => ?_)
      rw [← integral_prod_symm _ (h_prod s₀ s), ← mp₀.integral_comp']
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨q₀, k⟩ => ?_)
      change ‖G (r + 1) (Fin.cons q₀ k, Fin.cons s₀ s)‖ ^ 2 =
        ‖G (r + 1) (e₀ (q₀, k), Fin.cons s₀ s)‖ ^ 2
      rw [he₀]
    simp_rw [h_each_s, ← Finset.mul_sum]
    refine congrArg (pref_a * ·) ?_
    rw [Finset.sum_comm]
    let es₀ := (MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (r + 1) => Fin M_mode.ν) 0).toEquiv.symm
    have h_es₀ : ∀ (s₀ : Fin M_mode.ν) (s : Fin r → Fin M_mode.ν),
        Fin.cons s₀ s = es₀ (s₀, s) := by
      intro s₀ s
      ext i
      refine Fin.cases ?_ ?_ i <;>
        simp [es₀]
    simp_rw [h_es₀]
    rw [← Fintype.sum_prod_type (f := fun ps : Fin M_mode.ν × (Fin r → Fin M_mode.ν) =>
      ∫ k_ext : Fin (r + 1) → Fin 3 → ℝ, ‖G (r + 1) (k_ext, es₀ ps)‖ ^ 2),
      Equiv.sum_comp es₀ (fun s_ext =>
        ∫ k_ext : Fin (r + 1) → Fin 3 → ℝ, ‖G (r + 1) (k_ext, s_ext)‖ ^ 2),
      ← integral_fockSectorMeasure_eq_sum_spin hG_sq_int]

noncomputable def prependShiftConfig {ι : Type*} (α₀ : ι) (ε : ℝ) (hε : 0 < ε)
    (A : OSConfig ι) : OSConfig ι :=
  osFieldPrependConfig α₀ (euclidTimeVec ε + euclidSpatialVec 0)
    (time_pos_euclidTimeVec_add_spatial hε 0) (osConfigTimeShift ε hε.le A)

lemma osPrependShiftLM_zero_osBasisPre {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    (D : OSReflectionPositiveData R_rep S) (α₀ : ι) (ε : ℝ) (hε : 0 < ε)
    (A : OSConfig ι) :
    osPrependShiftLM D α₀ 0 ε hε (osBasisPre D A) =
      osBasisPre D (prependShiftConfig α₀ ε hε A) := by
  unfold osPrependShiftLM osTimeShiftLM osFieldPrependLM prependShiftConfig
  rw [LinearMap.comp_apply, osLiftConfigMap_osBasisPre, osLiftConfigMap_osBasisPre]

lemma prependShiftConfig_val {ι : Type*} (α₀ : ι) (ε : ℝ) (hε : 0 < ε)
    (A : OSConfig ι) :
    (prependShiftConfig α₀ ε hε A).2.2.val =
      Fin.cons (euclidTimeVec ε) (fun i => A.2.2.val i + euclidTimeVec (2 * ε)) := by
  have hx₀ : euclidTimeVec ε + euclidSpatialVec 0 = euclidTimeVec ε := by
    rw [euclidSpatialVec_zero, add_zero]
  change osPrependPoint A.1 (euclidTimeVec ε + euclidSpatialVec 0)
    (fun i => A.2.2.val i + euclidTimeVec ε) = _
  rw [hx₀]
  ext i μ
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [osPrependPoint, Fin.cons_succ, Pi.add_apply, euclidTimeVec]
    split_ifs <;> ring

lemma integrable_annih_fockConfigSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (α₀ : ι) {ε : ℝ} (hε : 0 < ε) (A : OSConfig ι) (r : ℕ)
    (x : FockSectorDom M_mode.ν r) (s₀ : Fin M_mode.ν) :
    Integrable (fun q₀ : Fin 3 → ℝ =>
      ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
        fockConfigSector M_mode A (r + 1) (Fin.cons q₀ x.1, Fin.cons s₀ x.2)) volume := by
  have h_πL : ∀ (π : Equiv.Perm (Fin (r + 1))) (L' : PartialPairing A.1 (r + 1)),
      Integrable (fun q₀ : Fin 3 → ℝ =>
        ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
          (η ^ permInversions π *
            fockPartialTerm M_mode A.2.1 (euclidLaplace A.2.2.val) L'
              (fockSectorPermEquiv M_mode.ν (r + 1) π
                (Fin.cons q₀ x.1, Fin.cons s₀ x.2)))) volume := by
    intro π L'
    obtain ⟨B_L, _, hBL⟩ :=
      norm_fockPartialTerm_euclidLaplace_le_const hm M_mode hC A.2.1 A.2.2.2 L'
    let C_c : ℝ := conjModeBound M_mode * B_L
    have h_dom : Integrable
        (fun q₀ : Fin 3 → ℝ => C_c * Real.exp (-(ε * massShellEnergy m q₀))) volume :=
      (integrable_exp_neg_massShellEnergy hm hε).const_mul C_c
    have h_cons_meas : Measurable
        (fun q₀ : Fin 3 → ℝ =>
          ((Fin.cons q₀ x.1 : Fin (r + 1) → Fin 3 → ℝ),
            (Fin.cons s₀ x.2 : Fin (r + 1) → Fin M_mode.ν))) :=
      (measurable_finCons_left x.1).prodMk measurable_const
    have h_meas : Measurable (fun q₀ : Fin 3 → ℝ =>
        ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
          (η ^ permInversions π *
            fockPartialTerm M_mode A.2.1 (euclidLaplace A.2.2.val) L'
              (fockSectorPermEquiv M_mode.ν (r + 1) π
                (Fin.cons q₀ x.1, Fin.cons s₀ x.2)))) :=
      (((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_massShellEnergy m)).neg))
          ).measurable).mul (measurable_conjMode M_mode s₀ α₀)).mul
        (measurable_const.mul
          ((measurable_fockPartialTerm M_mode hC A.2.1
            (partialMomentumBound_euclidLaplace hm A.2.2.2) L').comp
            ((fockSectorPermEquiv M_mode.ν (r + 1) π).measurable.comp h_cons_meas)))
    refine h_dom.mono' h_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun q₀ => ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_eta_pow M_mode.hη, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-(ε * massShellEnergy m q₀)) * ‖conjMode M_mode s₀ q₀ α₀‖ *
          ‖fockPartialTerm M_mode A.2.1 (euclidLaplace A.2.2.val) L'
            (fockSectorPermEquiv M_mode.ν (r + 1) π (Fin.cons q₀ x.1, Fin.cons s₀ x.2))‖
        ≤ Real.exp (-(ε * massShellEnergy m q₀)) * conjModeBound M_mode * B_L :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_conjMode_le M_mode s₀ q₀ α₀) (Real.exp_pos _).le)
            (hBL _) (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le (conjModeBound_nonneg M_mode))
      _ = C_c * Real.exp (-(ε * massShellEnergy m q₀)) := by dsimp [C_c]; ring
  have h_eq : (fun q₀ : Fin 3 → ℝ =>
      ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
        fockConfigSector M_mode A (r + 1) (Fin.cons q₀ x.1, Fin.cons s₀ x.2)) =
      fun q₀ =>
        ((((r + 1).factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) *
          ∑ π : Equiv.Perm (Fin (r + 1)), ∑ L' : PartialPairing A.1 (r + 1),
            ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
              (η ^ permInversions π *
                fockPartialTerm M_mode A.2.1 (euclidLaplace A.2.2.val) L'
                  (fockSectorPermEquiv M_mode.ν (r + 1) π
                    (Fin.cons q₀ x.1, Fin.cons s₀ x.2))) := by
    ext q₀
    unfold fockConfigSector symmSector fockRawSector
    simp_rw [← Finset.mul_sum]
    ring
  rw [h_eq]
  exact (integrable_finsetSum Finset.univ fun π _ =>
    integrable_finsetSum Finset.univ fun L' _ => h_πL π L').const_mul _

lemma sum_fockCreateOp_fockConfigSector_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (α₀ : ι) (ε : ℝ)
    {κ : Type*} (S_fin : Finset κ) (c : κ → ℂ) (cfg : κ → OSConfig ι)
    (r : ℕ) (x : FockSectorDom M_mode.ν (r + 1)) :
    (∑ a ∈ S_fin, c a *
      fockCreateOp M_mode α₀ ε (fockConfigSector M_mode (cfg a)) r x) =
      fockCreateOp M_mode α₀ ε (fockSumSector M_mode S_fin c cfg) r x := by
  unfold fockCreateOp fockSumSector
  have h_pt : ∀ a ∈ S_fin,
      c a * ((((Real.sqrt (r + 1 : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ p : Fin (r + 1),
          η ^ (p : ℕ) *
            ((Real.exp (-(ε * massShellEnergy m (x.1 p))) : ℂ) * M_mode.w (x.2 p) (x.1 p) α₀) *
            (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 (p.succAbove b)))) : ℂ) *
            fockConfigSector M_mode (cfg a) r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)) =
      (((Real.sqrt (r + 1 : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ p : Fin (r + 1),
          (η ^ (p : ℕ) *
            ((Real.exp (-(ε * massShellEnergy m (x.1 p))) : ℂ) * M_mode.w (x.2 p) (x.1 p) α₀) *
            (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 (p.succAbove b)))) : ℂ)) *
            (c a * fockConfigSector M_mode (cfg a) r (x.1 ∘ p.succAbove, x.2 ∘ p.succAbove)) := by
    intro a _
    rw [← mul_assoc, mul_comm (c a), mul_assoc, Finset.mul_sum]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun p _ => ?_)
    ring
  rw [Finset.sum_congr rfl h_pt, ← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun p _ => ?_)
  rw [← Finset.mul_sum]

lemma sum_fockAnnihOp_fockConfigSector_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (α₀ : ι) {ε : ℝ} (hε : 0 < ε)
    {κ : Type*} (S_fin : Finset κ) (c : κ → ℂ) (cfg : κ → OSConfig ι)
    (r : ℕ) (x : FockSectorDom M_mode.ν r) :
    (∑ a ∈ S_fin, c a *
      fockAnnihOp M_mode α₀ ε (fockConfigSector M_mode (cfg a)) r x) =
      fockAnnihOp M_mode α₀ ε (fockSumSector M_mode S_fin c cfg) r x := by
  unfold fockAnnihOp fockSumSector
  let pref : ℂ :=
    (Real.sqrt (r + 1 : ℝ) : ℂ) *
      (Real.exp (-(2 * ε * ∑ b : Fin r, massShellEnergy m (x.1 b))) : ℂ)
  change (∑ a ∈ S_fin, c a *
    (pref * ∑ s₀ : Fin M_mode.ν,
      ∫ q₀ : Fin 3 → ℝ,
        ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
          fockConfigSector M_mode (cfg a) (r + 1) (Fin.cons q₀ x.1, Fin.cons s₀ x.2))) =
    pref * ∑ s₀ : Fin M_mode.ν,
      ∫ q₀ : Fin 3 → ℝ,
        ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
          ∑ a ∈ S_fin, c a *
            fockConfigSector M_mode (cfg a) (r + 1) (Fin.cons q₀ x.1, Fin.cons s₀ x.2)
  have h_pt : ∀ a ∈ S_fin,
      c a * (pref * ∑ s₀ : Fin M_mode.ν,
        ∫ q₀ : Fin 3 → ℝ,
          ((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
            fockConfigSector M_mode (cfg a) (r + 1) (Fin.cons q₀ x.1, Fin.cons s₀ x.2)) =
      pref * ∑ s₀ : Fin M_mode.ν,
        ∫ q₀ : Fin 3 → ℝ,
          c a * (((Real.exp (-(ε * massShellEnergy m q₀)) : ℂ) * conjMode M_mode s₀ q₀ α₀) *
            fockConfigSector M_mode (cfg a) (r + 1) (Fin.cons q₀ x.1, Fin.cons s₀ x.2)) := by
    intro a _
    rw [← mul_assoc, mul_comm (c a), mul_assoc, Finset.mul_sum]
    refine congrArg (pref * ·) (Finset.sum_congr rfl fun s₀ _ => ?_)
    rw [← integral_const_mul]
  rw [Finset.sum_congr rfl h_pt, ← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (pref * ·) (Finset.sum_congr rfl fun s₀ _ => ?_)
  rw [← MeasureTheory.integral_finsetSum S_fin fun a _ =>
    (integrable_annih_fockConfigSector hm M_mode hC α₀ hε (cfg a) r x s₀).const_mul (c a)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q₀ => ?_)
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma fockSumSector_prependShiftConfig_zero_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (α₀ : ι) {ε : ℝ} (hε : 0 < ε)
    {κ : Type*} (S_fin : Finset κ) (c : κ → ℂ) (cfg : κ → OSConfig ι)
    (x : FockSectorDom M_mode.ν 0) :
    fockSumSector M_mode S_fin c (fun a => prependShiftConfig α₀ ε hε (cfg a)) 0 x =
      fockAnnihOp M_mode α₀ ε (fockSumSector M_mode S_fin c cfg) 0 x := by
  rw [← sum_fockAnnihOp_fockConfigSector_eq hm M_mode hC α₀ hε S_fin c cfg 0 x]
  unfold fockSumSector
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  unfold fockConfigSector
  rw [prependShiftConfig_val α₀ ε hε (cfg a)]
  exact symmSector_prependShift_zero_eq hm M_mode hC α₀ (cfg a).2.1 hε (cfg a).2.2.2 x

lemma fockSumSector_prependShiftConfig_succ_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (α₀ : ι) {ε : ℝ} (hε : 0 < ε)
    {κ : Type*} (S_fin : Finset κ) (c : κ → ℂ) (cfg : κ → OSConfig ι)
    (r : ℕ) (x : FockSectorDom M_mode.ν (r + 1)) :
    fockSumSector M_mode S_fin c (fun a => prependShiftConfig α₀ ε hε (cfg a)) (r + 1) x =
      fockCreateOp M_mode α₀ ε (fockSumSector M_mode S_fin c cfg) r x +
        fockAnnihOp M_mode α₀ ε (fockSumSector M_mode S_fin c cfg) (r + 1) x := by
  rw [← sum_fockCreateOp_fockConfigSector_eq M_mode α₀ ε S_fin c cfg r x,
      ← sum_fockAnnihOp_fockConfigSector_eq hm M_mode hC α₀ hε S_fin c cfg (r + 1) x,
      ← Finset.sum_add_distrib]
  unfold fockSumSector
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_add]
  congr 1
  unfold fockConfigSector
  rw [prependShiftConfig_val α₀ ε hε (cfg a)]
  exact symmSector_prependShift_succ_eq hm M_mode hC α₀ (cfg a).2.1 hε (cfg a).2.2.2 x

lemma integral_exp_neg_two_mul_massShellEnergy_le {m : ℝ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) ≤
      (24 * (1 / m + 1) ^ 4 * ∫ p : Fin 3 → ℝ, ((1 + ‖p‖) ^ 4)⁻¹) *
        (1 + ε⁻¹) ^ 4 := by
  let c : ℝ := 2 * ε
  have hc : 0 < c := by positivity
  let K : ℝ := (1 / m + 1) / c
  have hK_nn : 0 ≤ K := by positivity
  have hc_inv : c⁻¹ ≤ 1 + ε⁻¹ := by
    have h1 : (2 * ε)⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (by linarith)
    have h2 : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
    dsimp [c]
    linarith
  have hK_pow : K ^ 4 ≤ (1 / m + 1) ^ 4 * (1 + ε⁻¹) ^ 4 := by
    dsimp [K]
    rw [div_eq_mul_inv, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hc_inv 4) (by positivity)
  have h_pt : ∀ p : Fin 3 → ℝ,
      Real.exp (-(2 * ε * massShellEnergy m p)) ≤
        (24 * ((1 / m + 1) ^ 4 * (1 + ε⁻¹) ^ 4)) * ((1 + ‖p‖) ^ 4)⁻¹ := by
    intro p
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
    have h_le_K : Real.exp (-(c * massShellEnergy m p)) ≤
        (24 * K ^ 4) * ((1 + ‖p‖) ^ 4)⁻¹ :=
      (le_mul_inv_iff₀' h_pos4).mpr h_prod
    exact h_le_K.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK_pow (by positivity)) (by positivity))
  calc (∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀)))
      ≤ ∫ p : Fin 3 → ℝ,
          (24 * ((1 / m + 1) ^ 4 * (1 + ε⁻¹) ^ 4)) * ((1 + ‖p‖) ^ 4)⁻¹ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (integrable_massShellDecay.const_mul _) (Filter.Eventually.of_forall h_pt)
    _ = (24 * (1 / m + 1) ^ 4 * ∫ p : Fin 3 → ℝ, ((1 + ‖p‖) ^ 4)⁻¹) *
          (1 + ε⁻¹) ^ 4 := by
        rw [integral_const_mul]
        ring

lemma succ_mul_exp_neg_four_le {m : ℝ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) ≤
      (1 + (4 * m)⁻¹) * (1 + ε⁻¹) := by
  let u : ℝ := 4 * ε * (r : ℝ) * m
  have hu_nn : 0 ≤ u := by positivity
  have h_u_le : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h_prod : u * Real.exp (-u) ≤ 1 := by
    calc u * Real.exp (-u)
        ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right h_u_le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4εm : 0 < 4 * m * ε := by positivity
  have hr_le : (r : ℝ) * Real.exp (-u) ≤ (4 * m)⁻¹ * ε⁻¹ := by
    have h_mul : (4 * m * ε) * ((r : ℝ) * Real.exp (-u)) ≤
        (4 * m * ε) * ((4 * m)⁻¹ * ε⁻¹) := by
      have h_rhs : (4 * m * ε) * ((4 * m)⁻¹ * ε⁻¹) = 1 := by
        field_simp [hm.ne', hε.ne']
      have h_lhs : (4 * m * ε) * ((r : ℝ) * Real.exp (-u)) = u * Real.exp (-u) := by
        dsimp [u]
        ring
      rw [h_lhs, h_rhs]
      exact h_prod
    exact le_of_mul_le_mul_left h_mul h4εm
  have h1_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h_inv_m : 0 ≤ (4 * m)⁻¹ := inv_nonneg.mpr (by positivity)
  have h_inv_ε : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  calc ((r : ℝ) + 1) * Real.exp (-u)
      = (r : ℝ) * Real.exp (-u) + Real.exp (-u) := add_one_mul _ _
    _ ≤ (4 * m)⁻¹ * ε⁻¹ + 1 := add_le_add hr_le h1_le
    _ ≤ (1 + (4 * m)⁻¹) * (1 + ε⁻¹) := by nlinarith

lemma sum_range_le_four_mul_of_rec {N : ℕ} {J J' : ℕ → ℝ} {C_op : ℝ}
    (hCop : 0 ≤ C_op) (hJ_nn : ∀ r, 0 ≤ J r)
    (hJ_gt : ∀ s, N < s → J s = 0)
    (hJ'_zero : J' 0 ≤ 2 * C_op * J 1)
    (hJ'_succ : ∀ r, J' (r + 1) ≤ 2 * C_op * J r + 2 * C_op * J (r + 2)) :
    (∑ r ∈ Finset.range (N + 2), J' r) ≤ 4 * C_op * ∑ r ∈ Finset.range (N + 1), J r := by
  have hJ_N1 : J (N + 1) = 0 := hJ_gt (N + 1) (Nat.lt_succ_self N)
  have hJ_N2 : J (N + 2) = 0 := hJ_gt (N + 2) (by omega)
  have h_tail_sum :
      J 1 + (∑ r ∈ Finset.range (N + 1), J (r + 2)) ≤ ∑ r ∈ Finset.range (N + 1), J r := by
    have hs1 : J 1 + (∑ r ∈ Finset.range (N + 1), J (r + 2)) =
        ∑ r ∈ Finset.range (N + 2), J (r + 1) := by
      rw [Finset.sum_range_succ' (fun r => J (r + 1)) (N + 1), add_comm]
    have hs2 : (∑ r ∈ Finset.range (N + 2), J (r + 1)) + J 0 =
        ∑ r ∈ Finset.range (N + 3), J r :=
      (Finset.sum_range_succ' J (N + 2)).symm
    have hs3 : (∑ r ∈ Finset.range (N + 3), J r) = ∑ r ∈ Finset.range (N + 1), J r := by
      rw [Finset.sum_range_succ J (N + 2), Finset.sum_range_succ J (N + 1), hJ_N1, hJ_N2,
          add_zero, add_zero]
    linarith [hJ_nn 0]
  rw [Finset.sum_range_succ' J' (N + 1)]
  have h_rec_sum : (∑ r ∈ Finset.range (N + 1), J' (r + 1)) ≤
      (2 * C_op) * (∑ r ∈ Finset.range (N + 1), J r) +
        (2 * C_op) * ∑ r ∈ Finset.range (N + 1), J (r + 2) := by
    calc (∑ r ∈ Finset.range (N + 1), J' (r + 1))
        ≤ ∑ r ∈ Finset.range (N + 1), (2 * C_op * J r + 2 * C_op * J (r + 2)) :=
          Finset.sum_le_sum fun r _ => hJ'_succ r
      _ = (2 * C_op) * (∑ r ∈ Finset.range (N + 1), J r) +
            (2 * C_op) * ∑ r ∈ Finset.range (N + 1), J (r + 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h_mul_tail :
      (2 * C_op) * (J 1 + ∑ r ∈ Finset.range (N + 1), J (r + 2)) ≤
        (2 * C_op) * ∑ r ∈ Finset.range (N + 1), J r :=
    mul_le_mul_of_nonneg_left h_tail_sum (mul_nonneg zero_le_two hCop)
  linarith

lemma exists_wickMassShell_damped_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ C_op : ℝ, 0 ≤ C_op ∧
          C₀ ^ 2 * ((1 + ε⁻¹) ^ 3) ^ 2 = 4 * C_op ∧
          (∀ r : ℕ,
            ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) *
              ((M_mode.ν : ℝ) * M_mode.M ^ 2 *
                ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) ≤ C_op) ∧
          (∀ r : ℕ,
            ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) *
              ((M_mode.ν : ℝ) * conjModeBound M_mode ^ 2 *
                ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) ≤ C_op) := by
  obtain ⟨B_mode, hB_nn, hM_sq, hconj_sq⟩ :
      ∃ B_mode : ℝ, 0 ≤ B_mode ∧ M_mode.M ^ 2 ≤ B_mode ^ 2 ∧
        conjModeBound M_mode ^ 2 ≤ B_mode ^ 2 :=
    ⟨max M_mode.M (conjModeBound M_mode), le_trans M_mode.hM (le_max_left _ _),
      pow_le_pow_left₀ M_mode.hM (le_max_left _ _) 2,
      pow_le_pow_left₀ (conjModeBound_nonneg M_mode) (le_max_right _ _) 2⟩
  obtain ⟨C_I, hCI_nn, hI_le⟩ :
      ∃ C_I : ℝ, 0 ≤ C_I ∧ ∀ {ε : ℝ}, 0 < ε →
        (∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) ≤
          C_I * (1 + ε⁻¹) ^ 4 :=
    ⟨24 * (1 / m + 1) ^ 4 * ∫ p : Fin 3 → ℝ, ((1 + ‖p‖) ^ 4)⁻¹,
      mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity),
      fun hε => integral_exp_neg_two_mul_massShellEnergy_le hm hε⟩
  obtain ⟨C_r, hCr_nn, hr_le⟩ :
      ∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ {ε : ℝ}, 0 < ε → ∀ r : ℕ,
        ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) ≤ C_r * (1 + ε⁻¹) :=
    ⟨1 + (4 * m)⁻¹, by positivity, fun hε r => succ_mul_exp_neg_four_le hm hε r⟩
  let C_base : ℝ := C_r * ((M_mode.ν : ℝ) * B_mode ^ 2 * C_I)
  have hCb_nn : 0 ≤ C_base := by positivity
  refine ⟨Real.sqrt (4 * C_base), Real.sqrt_nonneg _, fun {ε} hε => ?_⟩
  refine ⟨C_base * (1 + ε⁻¹) ^ 6, by positivity, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt (mul_nonneg (by positivity) hCb_nn), ← pow_mul]
    ring
  · intro r
    have hI_nn : 0 ≤ ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀)) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have h1_ge : 1 ≤ 1 + ε⁻¹ := by linarith [inv_nonneg.mpr hε.le]
    have h_pow56 : (1 + ε⁻¹) ^ 5 ≤ (1 + ε⁻¹) ^ 6 := pow_le_pow_right₀ h1_ge (by decide)
    have h_mid : (M_mode.ν : ℝ) * M_mode.M ^ 2 *
        (∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) ≤
        (M_mode.ν : ℝ) * B_mode ^ 2 * (C_I * (1 + ε⁻¹) ^ 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM_sq (Nat.cast_nonneg _))
        (hI_le hε) hI_nn (by positivity)
    calc ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) *
          ((M_mode.ν : ℝ) * M_mode.M ^ 2 *
            ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀)))
        ≤ (C_r * (1 + ε⁻¹)) *
            ((M_mode.ν : ℝ) * B_mode ^ 2 * (C_I * (1 + ε⁻¹) ^ 4)) :=
          mul_le_mul (hr_le hε r) h_mid (by positivity) (by positivity)
      _ = C_base * (1 + ε⁻¹) ^ 5 := by dsimp [C_base]; ring
      _ ≤ C_base * (1 + ε⁻¹) ^ 6 := mul_le_mul_of_nonneg_left h_pow56 hCb_nn
  · intro r
    have hI_nn : 0 ≤ ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀)) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have h1_ge : 1 ≤ 1 + ε⁻¹ := by linarith [inv_nonneg.mpr hε.le]
    have h_pow56 : (1 + ε⁻¹) ^ 5 ≤ (1 + ε⁻¹) ^ 6 := pow_le_pow_right₀ h1_ge (by decide)
    have h_mid : (M_mode.ν : ℝ) * conjModeBound M_mode ^ 2 *
        (∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀))) ≤
        (M_mode.ν : ℝ) * B_mode ^ 2 * (C_I * (1 + ε⁻¹) ^ 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hconj_sq (Nat.cast_nonneg _))
        (hI_le hε) hI_nn (by positivity)
    calc ((r : ℝ) + 1) * Real.exp (-(4 * ε * (r : ℝ) * m)) *
          ((M_mode.ν : ℝ) * conjModeBound M_mode ^ 2 *
            ∫ q₀ : Fin 3 → ℝ, Real.exp (-(2 * ε * massShellEnergy m q₀)))
        ≤ (C_r * (1 + ε⁻¹)) *
            ((M_mode.ν : ℝ) * B_mode ^ 2 * (C_I * (1 + ε⁻¹) ^ 4)) :=
          mul_le_mul (hr_le hε r) h_mid (by positivity) (by positivity)
      _ = C_base * (1 + ε⁻¹) ^ 5 := by dsimp [C_base]; ring
      _ ≤ C_base * (1 + ε⁻¹) ^ 6 := mul_le_mul_of_nonneg_left h_pow56 hCb_nn

theorem wickMassShellOSDampedFieldBounded_of_eq_on_orderedEuclidN
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (C α q) = ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * C (β ∘ Fin.rev) q)
    (D : OSReflectionPositiveData R_rep S)
    (htrans : OSTranslationInvariant D.𝒮)
    (hD : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → D.𝒮 n α x = wickMassShellS m hm η C hC n α x) :
    OSDampedFieldBounded D := by
  refine osDampedFieldBounded_of_zero D htrans ?_
  obtain ⟨C₀, hC₀_nn, hC₀_spec⟩ := exists_wickMassShell_damped_const hm M_mode
  refine ⟨C₀, 3, hC₀_nn, fun α₀ ε hε Ψ => ?_⟩
  obtain ⟨C_op, hCop_nn, hC₀_sq, h_pref_M, h_pref_conj⟩ := hC₀_spec hε
  have h_ker : ∀ A B : OSConfig ι,
      ⟪fockOSMap hm M_mode hC A, fockOSMap hm M_mode hC B⟫_ℂ = osKernel S D.𝒮 A B := by
    intro A B
    rw [osKernel_congr_of_eq_on_orderedEuclidN S hD A B]
    exact inner_fockOSMap_eq_osKernel hm M_mode hC hC_herm A B
  obtain ⟨S_fin, c, hΨ_exp⟩ :
      ∃ (S_fin : Finset (OSConfig ι)) (c : OSConfig ι → ℂ),
        Ψ = ∑ A ∈ S_fin, c A • osBasisPre D A :=
    ⟨Ψ.toFinsupp.support, Ψ.toFinsupp, by
      conv_lhs => rw [osPreHilbert_eq_finsupp_sum_osBasisPre D Ψ]
      rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ A ∈ S_fin, A.1 ≤ N :=
    ⟨S_fin.sup fun A => A.1, fun A hA => Finset.le_sup (f := fun B => B.1) hA⟩
  have hN' : ∀ A ∈ S_fin, (prependShiftConfig α₀ ε hε A).1 ≤ N + 1 :=
    fun A hA => Nat.succ_le_succ (hN A hA)
  have h_map_Ψ :
      wavepacketOSPreLM D (fockOSMap hm M_mode hC) Ψ =
        ∑ A ∈ S_fin, c A • fockOSMap hm M_mode hC (id A) := by
    conv_lhs => rw [hΨ_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [LinearMap.map_smul, wavepacketOSPreLM_osBasisPre]
    rfl
  have h_map_Ψ' :
      wavepacketOSPreLM D (fockOSMap hm M_mode hC) (osPrependShiftLM D α₀ 0 ε hε Ψ) =
        ∑ A ∈ S_fin, c A • fockOSMap hm M_mode hC (prependShiftConfig α₀ ε hε A) := by
    conv_lhs => rw [hΨ_exp]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul,
        osPrependShiftLM_zero_osBasisPre, wavepacketOSPreLM_osBasisPre]
  let G : ∀ r : ℕ, FockSectorDom M_mode.ν r → ℂ := fockSumSector M_mode S_fin c id
  let G' : ∀ r : ℕ, FockSectorDom M_mode.ν r → ℂ :=
    fockSumSector M_mode S_fin c (prependShiftConfig α₀ ε hε)
  obtain ⟨J, hJ_def⟩ :
      ∃ J : ℕ → ℝ, ∀ r, J r =
        ∫ x : FockSectorDom M_mode.ν r, ‖G r x‖ ^ 2 ∂(fockSectorMeasure M_mode.ν r) :=
    ⟨fun r => ∫ x, ‖G r x‖ ^ 2 ∂(fockSectorMeasure M_mode.ν r), fun _ => rfl⟩
  obtain ⟨J', hJ'_def⟩ :
      ∃ J' : ℕ → ℝ, ∀ r, J' r =
        ∫ x : FockSectorDom M_mode.ν r, ‖G' r x‖ ^ 2 ∂(fockSectorMeasure M_mode.ν r) :=
    ⟨fun r => ∫ x, ‖G' r x‖ ^ 2 ∂(fockSectorMeasure M_mode.ν r), fun _ => rfl⟩
  have hJ_nn : ∀ r : ℕ, 0 ≤ J r := fun r => by
    rw [hJ_def r]
    exact integral_nonneg fun _ => sq_nonneg _
  have hΨ_norm_sq : ‖Ψ‖ ^ 2 = ∑ r ∈ Finset.range (N + 1), J r := by
    rw [← norm_wavepacketOSPreLM D (fockOSMap hm M_mode hC) h_ker Ψ, h_map_Ψ,
        sum_fockOSMap_eq_sum_liftSectorToFock hm M_mode hC S_fin c id hN,
        norm_sq_sum_liftSectorToFock G
          (measurable_fockSumSector hm M_mode hC S_fin c id)
          (memLp_fockSumSector hm M_mode hC S_fin c id)]
    exact Finset.sum_congr rfl fun r _ => (hJ_def r).symm
  have hΨ'_norm_sq :
      ‖osPrependShiftLM D α₀ 0 ε hε Ψ‖ ^ 2 = ∑ r ∈ Finset.range (N + 2), J' r := by
    rw [← norm_wavepacketOSPreLM D (fockOSMap hm M_mode hC) h_ker
          (osPrependShiftLM D α₀ 0 ε hε Ψ), h_map_Ψ',
        sum_fockOSMap_eq_sum_liftSectorToFock hm M_mode hC S_fin c
          (prependShiftConfig α₀ ε hε) hN',
        norm_sq_sum_liftSectorToFock G'
          (measurable_fockSumSector hm M_mode hC S_fin c (prependShiftConfig α₀ ε hε))
          (memLp_fockSumSector hm M_mode hC S_fin c (prependShiftConfig α₀ ε hε))]
    exact Finset.sum_congr rfl fun r _ => (hJ'_def r).symm
  have hG'_int_spin : ∀ (r : ℕ) (s : Fin r → Fin M_mode.ν),
      Integrable (fun k : Fin r → Fin 3 → ℝ => ‖G' r (k, s)‖ ^ 2) volume := by
    intro r
    have h_m := ((measurable_fockSumSector hm M_mode hC S_fin c
      (prependShiftConfig α₀ ε hε) r).norm).pow_const 2
    have h_int := (memLp_two_iff_integrable_sq_norm
      (measurable_fockSumSector hm M_mode hC S_fin c
        (prependShiftConfig α₀ ε hε) r).aestronglyMeasurable).mp
      (memLp_fockSumSector hm M_mode hC S_fin c (prependShiftConfig α₀ ε hε) r)
    exact (integrable_fockSectorMeasure_iff_forall_spin h_m).mp h_int
  have hG'_sum_spin : ∀ r : ℕ,
      J' r = ∑ s : Fin r → Fin M_mode.ν, ∫ k : Fin r → Fin 3 → ℝ, ‖G' r (k, s)‖ ^ 2 := by
    intro r
    rw [hJ'_def r]
    exact integral_fockSectorMeasure_eq_sum_spin
      ((memLp_two_iff_integrable_sq_norm
        (measurable_fockSumSector hm M_mode hC S_fin c
          (prependShiftConfig α₀ ε hε) r).aestronglyMeasurable).mp
        (memLp_fockSumSector hm M_mode hC S_fin c (prependShiftConfig α₀ ε hε) r))
  have hJ'_zero : J' 0 ≤ 2 * C_op * J 1 := by
    obtain ⟨huA_int, huA_ae, huA_sum⟩ := integrable_and_ae_le_uAnnih hm M_mode α₀ hε G 0
      (measurable_fockSumSector hm M_mode hC S_fin c id 1)
      (memLp_fockSumSector hm M_mode hC S_fin c id 1)
    have h_le_sum : J' 0 ≤
        ∑ s : Fin 0 → Fin M_mode.ν, ∫ k : Fin 0 → Fin 3 → ℝ, uAnnih M_mode ε G 0 (k, s) := by
      rw [hG'_sum_spin 0]
      refine Finset.sum_le_sum fun s _ =>
        integral_mono_ae (hG'_int_spin 0 s) (huA_int s) ?_
      filter_upwards [huA_ae s] with k hk
      have h_eq0 := fockSumSector_prependShiftConfig_zero_eq hm M_mode hC α₀ hε S_fin c id (k, s)
      dsimp only [id_eq] at h_eq0
      change ‖fockSumSector M_mode S_fin c (prependShiftConfig α₀ ε hε) 0 (k, s)‖ ^ 2 ≤ _
      rwa [h_eq0]
    rw [huA_sum, ← hJ_def 1] at h_le_sum
    have h1 : J' 0 ≤ C_op * J 1 :=
      h_le_sum.trans (mul_le_mul_of_nonneg_right (h_pref_conj 0) (hJ_nn 1))
    linarith [mul_nonneg hCop_nn (hJ_nn 1)]
  have hJ'_succ : ∀ r : ℕ, J' (r + 1) ≤ 2 * C_op * J r + 2 * C_op * J (r + 2) := by
    intro r
    obtain ⟨huC_int, huC_sum⟩ := integrable_and_sum_spin_uCreate hm M_mode hε G r
      (measurable_fockSumSector hm M_mode hC S_fin c id r)
      (memLp_fockSumSector hm M_mode hC S_fin c id r)
    obtain ⟨huA_int, huA_ae, huA_sum⟩ := integrable_and_ae_le_uAnnih hm M_mode α₀ hε G (r + 1)
      (measurable_fockSumSector hm M_mode hC S_fin c id (r + 2))
      (memLp_fockSumSector hm M_mode hC S_fin c id (r + 2))
    have h_le_sum : J' (r + 1) ≤
        2 * (∑ s : Fin (r + 1) → Fin M_mode.ν,
          ∫ k : Fin (r + 1) → Fin 3 → ℝ, uCreate M_mode ε G r (k, s)) +
        2 * (∑ s : Fin (r + 1) → Fin M_mode.ν,
          ∫ k : Fin (r + 1) → Fin 3 → ℝ, uAnnih M_mode ε G (r + 1) (k, s)) := by
      rw [hG'_sum_spin (r + 1), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add ((huC_int s).const_mul 2) ((huA_int s).const_mul 2)]
      refine integral_mono_ae (hG'_int_spin (r + 1) s)
        (((huC_int s).const_mul 2).add ((huA_int s).const_mul 2)) ?_
      filter_upwards [huA_ae s] with k hk
      have h_eqs := fockSumSector_prependShiftConfig_succ_eq hm M_mode hC α₀ hε S_fin c id r (k, s)
      dsimp only [id_eq] at h_eqs
      change ‖fockSumSector M_mode S_fin c (prependShiftConfig α₀ ε hε) (r + 1) (k, s)‖ ^ 2 ≤ _
      rw [h_eqs]
      have h_tri := norm_add_le
        (fockCreateOp M_mode α₀ ε G r (k, s))
        (fockAnnihOp M_mode α₀ ε G (r + 1) (k, s))
      have h_sq2 : ‖fockCreateOp M_mode α₀ ε G r (k, s) +
          fockAnnihOp M_mode α₀ ε G (r + 1) (k, s)‖ ^ 2 ≤
          2 * ‖fockCreateOp M_mode α₀ ε G r (k, s)‖ ^ 2 +
            2 * ‖fockAnnihOp M_mode α₀ ε G (r + 1) (k, s)‖ ^ 2 := by
        have h_ab := pow_le_pow_left₀ (norm_nonneg _) h_tri 2
        nlinarith [sq_nonneg (‖fockCreateOp M_mode α₀ ε G r (k, s)‖ -
          ‖fockAnnihOp M_mode α₀ ε G (r + 1) (k, s)‖)]
      have hc_le := norm_sq_fockCreateOp_le_uCreate hm M_mode α₀ hε G r (k, s)
      linarith
    rw [huC_sum, huA_sum, ← hJ_def r, ← hJ_def (r + 2)] at h_le_sum
    have h_c_bd := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h_pref_M r) (hJ_nn r)) zero_le_two
    have h_a_bd := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h_pref_conj (r + 1)) (hJ_nn (r + 2))) zero_le_two
    linarith
  have hJ_gt : ∀ s : ℕ, N < s → J s = 0 := by
    intro s hs
    rw [hJ_def s]
    have h_zero : ∀ x : FockSectorDom M_mode.ν s, ‖G s x‖ ^ 2 = 0 := by
      intro x
      dsimp only [G]
      rw [fockSumSector_eq_zero_of_lt M_mode S_fin c id (fun A hA => lt_of_le_of_lt (hN A hA) hs)]
      simp
    simp_rw [h_zero]
    simp
  have h_sum_J' := sum_range_le_four_mul_of_rec hCop_nn hJ_nn hJ_gt hJ'_zero hJ'_succ
  have h_sq_goal :
      ‖osPrependShiftLM D α₀ 0 ε hε Ψ‖ ^ 2 ≤ (C₀ * (1 + ε⁻¹) ^ 3 * ‖Ψ‖) ^ 2 := by
    rw [hΨ'_norm_sq]
    have h_rhs_eq : (C₀ * (1 + ε⁻¹) ^ 3 * ‖Ψ‖) ^ 2 =
        4 * C_op * ∑ r ∈ Finset.range (N + 1), J r := by
      calc (C₀ * (1 + ε⁻¹) ^ 3 * ‖Ψ‖) ^ 2
          = C₀ ^ 2 * ((1 + ε⁻¹) ^ 3) ^ 2 * ‖Ψ‖ ^ 2 := by ring
        _ = 4 * C_op * ∑ r ∈ Finset.range (N + 1), J r := by
            rw [hC₀_sq, hΨ_norm_sq]
    rw [h_rhs_eq]
    exact h_sum_J'
  have h_rhs_nn : 0 ≤ C₀ * (1 + ε⁻¹) ^ 3 * ‖Ψ‖ := by positivity
  have h_lhs_nn : 0 ≤ ‖osPrependShiftLM D α₀ 0 ε hε Ψ‖ := norm_nonneg _
  nlinarith

theorem wickMassShellOSDampedFieldBounded {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    OSDampedFieldBounded
      (wickMassShellOSAxioms R_rep S hm M_mode hC hC_cov hC_herm hC_pct).toReflectionPositiveData :=
  wickMassShellOSDampedFieldBounded_of_eq_on_orderedEuclidN hm M_mode hC hC_herm
    (wickMassShellOSAxioms R_rep S hm M_mode hC hC_cov hC_herm hC_pct).toReflectionPositiveData
    (wickMassShellOSAxioms R_rep S hm M_mode hC hC_cov hC_herm hC_pct).os1_translation
    (fun _ _ _ _ => rfl)

theorem wickMassShellFullOSDampedFieldBounded {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    OSDampedFieldBounded
      (wickMassShellFullEuclidOSAxioms R_rep S hm M_mode hC
        hC_cov hC_herm hC_pct).toOSAxioms.toReflectionPositiveData :=
  wickMassShellOSDampedFieldBounded_of_eq_on_orderedEuclidN hm M_mode hC hC_herm
    (wickMassShellFullEuclidOSAxioms R_rep S hm M_mode hC
      hC_cov hC_herm hC_pct).toOSAxioms.toReflectionPositiveData
    (wickMassShellFullEuclidOSAxioms R_rep S hm M_mode hC
      hC_cov hC_herm hC_pct).toOSAxioms.os1_translation
    (fun n α _x hx =>
      wickMassShellFullS_eq_wickMassShellS_on_orderedEuclidN R_rep hm η hC hC_cov n α hx)

theorem freeKGOSDampedFieldBounded {m : ℝ} (hm : 0 < m) :
    OSDampedFieldBounded (freeKGOSAxioms hm).toReflectionPositiveData :=
  wickMassShellOSDampedFieldBounded trivialRep trivialStarStructure hm
    (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])

theorem freeKGFullOSDampedFieldBounded {m : ℝ} (hm : 0 < m) :
    OSDampedFieldBounded (freeKGFullEuclidOSAxioms hm).toOSAxioms.toReflectionPositiveData :=
  wickMassShellFullOSDampedFieldBounded trivialRep trivialStarStructure hm
    (kgModeData hm) (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (fun _ _ => by simp [massiveKGCoeff, trivialStarStructure])
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])

theorem freeDiracOSDampedFieldBounded {m : ℝ} (hm : 0 < m) :
    OSDampedFieldBounded (freeDiracOSAxioms hm).toReflectionPositiveData :=
  wickMassShellOSDampedFieldBounded diracRep diracStarStructure hm
    (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m) (diracMassShellCoeff_herm m) (diracMassShellCoeff_pct m)

theorem freeDiracFullOSDampedFieldBounded {m : ℝ} (hm : 0 < m) :
    OSDampedFieldBounded (freeDiracFullEuclidOSAxioms hm).toOSAxioms.toReflectionPositiveData :=
  wickMassShellFullOSDampedFieldBounded diracRep diracStarStructure hm
    (diracModeData hm) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m) (diracMassShellCoeff_herm m) (diracMassShellCoeff_pct m)

theorem wickMassShell_osReconstructedWightmanFamily_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q)
    {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R_rep S η 𝒮)
    (hcluster : OSTimeClusterDecomposition hOS.toReflectionPositiveData)
    (hdamped : OSDampedFieldBounded hOS.toReflectionPositiveData)
    (hD : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = wickMassShellS m hm η C hC n α x) :
    osReconstructedWightmanFamily hOS hcluster hdamped = wickMassShellW m η C hC := by
  let T₁ := osReconstructedTubeExtensionData hOS hcluster hdamped
  let T₂ := wickMassShellOSTubeExtensionData R_rep hm η hC hC_cov
  rw [← osReconstructedTubeExtensionData_W_eq hOS hcluster hdamped,
      ← wickMassShellOSTubeExtensionData_W R_rep hm η hC hC_cov]
  refine wightman_eq_of_tubeExtension_eq T₁.E T₂.E fun n α z hz => ?_
  have hx₀ : euclidOrderedBasePoint n ∈ orderedEuclidN n :=
    euclidOrderedBasePoint_mem_orderedEuclidN n
  have h_ev : ∀ᶠ x in 𝓝 (euclidOrderedBasePoint n),
      T₁.E.H n α (wickEmbedN n x) = T₂.E.H n α (wickEmbedN n x) := by
    filter_upwards [(isOpen_orderedEuclidN n).mem_nhds hx₀] with x hx
    rw [OSTubeExtensionData.E_H, OSTubeExtensionData.E_H,
        ← T₁.schwinger_eq n α x hx, hD n α x hx, T₂.schwinger_eq n α x hx]
  exact analyticOn_forward_tube_eq_of_eventuallyEq_wickEmbedN n
    (T₁.E.analytic n α) (T₂.E.analytic n α) hx₀ h_ev hz

theorem freeKG_osReconstructedWightmanFamily_eq {m : ℝ} (hm : 0 < m) :
    osReconstructedWightmanFamily (freeKGOSAxioms hm) (freeKGOSTimeCluster hm)
      (freeKGOSDampedFieldBounded hm) = freeKGW m hm :=
  wickMassShell_osReconstructedWightmanFamily_eq hm (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (freeKGOSAxioms hm) (freeKGOSTimeCluster hm) (freeKGOSDampedFieldBounded hm)
    (fun _ _ _ _ => rfl)

theorem freeKGFull_osReconstructedWightmanFamily_eq {m : ℝ} (hm : 0 < m) :
    osReconstructedWightmanFamily (freeKGFullEuclidOSAxioms hm).toOSAxioms
      (freeKGFullOSTimeCluster hm) (freeKGFullOSDampedFieldBounded hm) = freeKGW m hm :=
  wickMassShell_osReconstructedWightmanFamily_eq hm (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (freeKGFullEuclidOSAxioms hm).toOSAxioms (freeKGFullOSTimeCluster hm)
    (freeKGFullOSDampedFieldBounded hm)
    (fun n α _x hx => freeKGFullS_eq_freeKGS_on_orderedEuclidN hm n α hx)

theorem freeDirac_osReconstructedWightmanFamily_eq {m : ℝ} (hm : 0 < m) :
    osReconstructedWightmanFamily (freeDiracOSAxioms hm) (freeDiracOSTimeCluster hm)
      (freeDiracOSDampedFieldBounded hm) = freeDiracW m hm :=
  wickMassShell_osReconstructedWightmanFamily_eq hm (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m)
    (freeDiracOSAxioms hm) (freeDiracOSTimeCluster hm) (freeDiracOSDampedFieldBounded hm)
    (fun _ _ _ _ => rfl)

theorem freeDiracFull_osReconstructedWightmanFamily_eq {m : ℝ} (hm : 0 < m) :
    osReconstructedWightmanFamily (freeDiracFullEuclidOSAxioms hm).toOSAxioms
      (freeDiracFullOSTimeCluster hm) (freeDiracFullOSDampedFieldBounded hm) =
      freeDiracW m hm :=
  wickMassShell_osReconstructedWightmanFamily_eq hm (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m)
    (freeDiracFullEuclidOSAxioms hm).toOSAxioms (freeDiracFullOSTimeCluster hm)
    (freeDiracFullOSDampedFieldBounded hm)
    (fun n α _x hx => freeDiracFullS_eq_freeDiracS_on_orderedEuclidN hm n α hx)

theorem freeKG_pure_os_full_reconstruction {m : ℝ} (hm : 0 < m) :
    let hOS := freeKGOSAxioms hm
    let hcluster := freeKGOSTimeCluster hm
    let hdamped := freeKGOSDampedFieldBounded hm
    let hnorm := freeKGOSVacuumNormalized hm
    let T := osReconstructedTubeExtensionData hOS hcluster hdamped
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
  have hsyn := os_full_wightman_reconstruction (freeKGOSAxioms hm)
    (freeKGOSTimeCluster hm) (freeKGOSDampedFieldBounded hm) (freeKGOSVacuumNormalized hm)
  have hW : osReconstructedWightmanFamily (freeKGOSAxioms hm)
      (freeKGOSTimeCluster hm) (freeKGOSDampedFieldBounded hm) = freeKGW m hm :=
    freeKG_osReconstructedWightmanFamily_eq hm
  have hloc : LocalCommutativity 1
      (osReconstructedWightmanFamily (freeKGOSAxioms hm)
        (freeKGOSTimeCluster hm) (freeKGOSDampedFieldBounded hm)) := by
    rw [hW]
    exact freeKG_localCommutativity hm
  rcases hsyn with ⟨hG, hschw, hvac, htr, _, hfull⟩
  rcases hfull (Or.inl rfl) hloc with ⟨hFE, hperm⟩
  exact ⟨hG.trans hW, hschw, hvac, htr, hFE, hperm⟩

theorem freeDirac_pure_os_full_reconstruction {m : ℝ} (hm : 0 < m) :
    let hOS := freeDiracOSAxioms hm
    let hcluster := freeDiracOSTimeCluster hm
    let hdamped := freeDiracOSDampedFieldBounded hm
    let hnorm := freeDiracOSVacuumNormalized hm
    let T := osReconstructedTubeExtensionData hOS hcluster hdamped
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
  have hsyn := os_full_wightman_reconstruction (freeDiracOSAxioms hm)
    (freeDiracOSTimeCluster hm) (freeDiracOSDampedFieldBounded hm)
    (freeDiracOSVacuumNormalized hm)
  have hW : osReconstructedWightmanFamily (freeDiracOSAxioms hm)
      (freeDiracOSTimeCluster hm) (freeDiracOSDampedFieldBounded hm) = freeDiracW m hm :=
    freeDirac_osReconstructedWightmanFamily_eq hm
  have hloc : LocalCommutativity (-1)
      (osReconstructedWightmanFamily (freeDiracOSAxioms hm)
        (freeDiracOSTimeCluster hm) (freeDiracOSDampedFieldBounded hm)) := by
    rw [hW]
    exact freeDirac_localCommutativity hm
  rcases hsyn with ⟨hG, hschw, hvac, htr, _, hfull⟩
  rcases hfull (Or.inr rfl) hloc with ⟨hFE, hperm⟩
  exact ⟨hG.trans hW, hschw, hvac, htr, hFE, hperm⟩

lemma card_chordPairing_le_factorial (n : ℕ) :
    Fintype.card (ChordPairing n) ≤ n.factorial := by
  have hinj : Function.Injective (fun P : ChordPairing n => P.mate) := by
    intro P Q h
    exact ChordPairing.ext h
  calc Fintype.card (ChordPairing n)
      ≤ Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_le_of_injective _ hinj
    _ = n.factorial := by simp [Fintype.card_perm]

lemma orderedEuclidN_time_le_of_le {n : ℕ} {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ orderedEuclidN n) {u v : Fin n} (huv : u ≤ v) :
    x u 0 ≤ x v 0 := by
  have haux : ∀ (d i : ℕ) (hid : i + d < n),
      x ⟨i, by omega⟩ 0 ≤ x ⟨i + d, hid⟩ 0 := by
    intro d
    induction d with
    | zero =>
      intro i hid
      exact le_refl _
    | succ d ih =>
      intro i hid
      have h1 : x ⟨i, by omega⟩ 0 ≤ x ⟨i + d, by omega⟩ 0 := ih i (by omega)
      have h2 : x ⟨i + d, by omega⟩ 0 < x ⟨i + d + 1, hid⟩ 0 := hx ⟨i + d, by omega⟩ hid
      exact h1.trans h2.le
  have h_eq : u.val + (v.val - u.val) = v.val := Nat.add_sub_of_le huv
  have h_lt : u.val + (v.val - u.val) < n := by
    rw [h_eq]
    exact v.isLt
  have h_le := haux (v.val - u.val) u.val h_lt
  have hv_fin : (⟨u.val + (v.val - u.val), h_lt⟩ : Fin n) = v := Fin.ext h_eq
  have hu_fin : (⟨u.val, by omega⟩ : Fin n) = u := Fin.ext rfl
  rwa [hv_fin, hu_fin] at h_le

theorem wickMassShellOSLinearGrowthCondition_of_eq_on_orderedEuclidN
    {ι : Type*} [Finite ι]
    {m : ℝ} (hm : 0 < m) {η : ℂ} (hη : ‖η‖ ≤ 1)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    {𝒮 : SchwingerFamily ι}
    (hD : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = wickMassShellS m hm η C hC n α x) :
    OSLinearGrowthCondition 𝒮 := by
  let : Fintype ι := Fintype.ofFinite ι
  let C_α : (Fin 2 → ι) → ℝ := fun β =>
    Classical.choose (norm_massShellTwoPointH_two_le hm hC β)
  have hC_α : ∀ β : Fin 2 → ι,
      0 ≤ C_α β ∧ ∀ {w : Fin 2 → Fin 4 → ℂ}, w ∈ forward_tube_n 2 →
        ‖massShellTwoPointH m C 2 β w‖ ≤
          C_α β * (coneGap (diff_im 2 w 0 (by decide)))⁻¹ ^ 4 :=
    fun β => Classical.choose_spec (norm_massShellTwoPointH_two_le hm hC β)
  let A_lg : ℝ := 1 + ∑ β : Fin 2 → ι, C_α β
  have hsum_nn : 0 ≤ ∑ β : Fin 2 → ι, C_α β :=
    Finset.sum_nonneg fun β _ => (hC_α β).1
  have hA_ge : 1 ≤ A_lg := by
    dsimp only [A_lg]
    linarith
  have hC_le_A : ∀ β : Fin 2 → ι, C_α β ≤ A_lg := fun β => by
    have h1 : C_α β ≤ ∑ β' : Fin 2 → ι, C_α β' :=
      Finset.single_le_sum (fun β' _ => (hC_α β').1) (Finset.mem_univ β)
    dsimp only [A_lg]
    linarith
  refine ⟨1, A_lg, 4, zero_le_one, hA_ge, fun n α x hx => ?_⟩
  rw [hD n α x hx]
  change ‖wickMassShellH m η C n α (wickEmbedN n x)‖ ≤ _
  let z : Fin n → Fin 4 → ℂ := wickEmbedN n x
  have hz : z ∈ forward_tube_n n := wickEmbedN_mem_forward_tube_n n hx
  let f : Fin (n - 1) → ℝ := fun k =>
    (1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹) ^ 4
  have hf_ge_one : ∀ k : Fin (n - 1), 1 ≤ f k := fun k => by
    have hk : k.val < n - 1 := k.isLt
    have hdt : 0 < x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0 :=
      sub_pos.mpr (hx ⟨k.val, by omega⟩ (by dsimp; omega))
    have hbase : 1 ≤ 1 + (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹ := by
      have hinv : 0 ≤ (x ⟨k.val + 1, by omega⟩ 0 - x ⟨k.val, by omega⟩ 0)⁻¹ :=
        inv_nonneg.mpr hdt.le
      linarith
    exact one_le_pow₀ hbase
  have h_term : ∀ P : ChordPairing n,
      ‖η ^ P.cross * ∏ c : P.Chord,
        massShellTwoPointH m C 2 ![α c.1, α (P.mate c.1)] ![z c.1, z (P.mate c.1)]‖ ≤
      A_lg ^ n * ∏ k : Fin (n - 1), f k := fun P => by
    rw [norm_mul, norm_pow, norm_prod]
    have hη_pow : ‖η‖ ^ P.cross ≤ 1 := pow_le_one₀ (norm_nonneg η) hη
    let g : P.Chord → Fin (n - 1) := fun c =>
      ⟨c.1.val, by
        have hlt : c.1.val < (P.mate c.1).val := c.2
        have hlt2 : (P.mate c.1).val < n := (P.mate c.1).isLt
        omega⟩
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ h
      exact Subtype.ext (Fin.ext (congrArg (fun u : Fin (n - 1) => u.val) h))
    have h_prod_le :
        (∏ c : P.Chord,
          ‖massShellTwoPointH m C 2 ![α c.1, α (P.mate c.1)] ![z c.1, z (P.mate c.1)]‖) ≤
        ∏ c : P.Chord, (A_lg * f (g c)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c _ => ?_
      have hzc : ![z c.1, z (P.mate c.1)] ∈ forward_tube_n 2 :=
        pair_mem_forward_tube_two hz c.2
      have h_diff_eq :
          diff_im 2 ![z c.1, z (P.mate c.1)] 0 (by decide) =
            euclidTimeVec (x (P.mate c.1) 0 - x c.1 0) := by
        ext μ
        fin_cases μ <;> simp [diff_im, diff_z, z, wickEmbed, euclidTimeVec]
      have h_gap_eq :
          coneGap (diff_im 2 ![z c.1, z (P.mate c.1)] 0 (by decide)) =
            x (P.mate c.1) 0 - x c.1 0 := by
        rw [h_diff_eq]
        simp [coneGap, euclidTimeVec]
      have hdt_step : 0 < x ⟨c.1.val + 1, by omega⟩ 0 - x ⟨c.1.val, by omega⟩ 0 :=
        sub_pos.mpr (hx c.1 (by
          have hlt : c.1.val < (P.mate c.1).val := c.2
          have hlt2 : (P.mate c.1).val < n := (P.mate c.1).isLt
          omega))
      have h_le_mate :
          x ⟨c.1.val + 1, by
            have hlt : c.1.val < (P.mate c.1).val := c.2
            have hlt2 : (P.mate c.1).val < n := (P.mate c.1).isLt
            omega⟩ 0 ≤ x (P.mate c.1) 0 := by
        refine orderedEuclidN_time_le_of_le hx ?_
        exact Nat.succ_le_of_lt c.2
      have hdt_le :
          x ⟨c.1.val + 1, by
            have hlt : c.1.val < (P.mate c.1).val := c.2
            have hlt2 : (P.mate c.1).val < n := (P.mate c.1).isLt
            omega⟩ 0 - x ⟨c.1.val, c.1.isLt⟩ 0 ≤ x (P.mate c.1) 0 - x c.1 0 := by
        have hc_eq : (⟨c.1.val, c.1.isLt⟩ : Fin n) = c.1 := Fin.ext rfl
        rw [hc_eq]
        linarith
      have hdt_pos : 0 < x (P.mate c.1) 0 - x c.1 0 := lt_of_lt_of_le hdt_step hdt_le
      have h_inv_le :
          (x (P.mate c.1) 0 - x c.1 0)⁻¹ ≤
            1 + (x ⟨(g c).val + 1, by omega⟩ 0 - x ⟨(g c).val, by omega⟩ 0)⁻¹ := by
        have h1 :
            (x (P.mate c.1) 0 - x c.1 0)⁻¹ ≤
              (x ⟨(g c).val + 1, by omega⟩ 0 - x ⟨(g c).val, by omega⟩ 0)⁻¹ :=
          inv_anti₀ hdt_step hdt_le
        linarith
      have h_pow_le :
          (coneGap (diff_im 2 ![z c.1, z (P.mate c.1)] 0 (by decide)))⁻¹ ^ 4 ≤ f (g c) := by
        rw [h_gap_eq]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hdt_pos.le) h_inv_le 4
      exact ((hC_α ![α c.1, α (P.mate c.1)]).2 hzc).trans
        (mul_le_mul (hC_le_A _) h_pow_le (by positivity) (by linarith))
    have h_card_le : Fintype.card P.Chord ≤ n := by
      have h2 := P.two_mul_card_chord
      omega
    have hA_pow_le : A_lg ^ Fintype.card P.Chord ≤ A_lg ^ n :=
      pow_le_pow_right₀ hA_ge h_card_le
    have h_f_prod_le : (∏ c : P.Chord, f (g c)) ≤ ∏ k : Fin (n - 1), f k := by
      have h_img : ∏ k ∈ Finset.univ.image g, f k = ∏ c : P.Chord, f (g c) :=
        Finset.prod_image fun a _ b _ h => hg_inj h
      have h_sdiff : (∏ k ∈ Finset.univ \ Finset.univ.image g, f k) *
          (∏ k ∈ Finset.univ.image g, f k) = ∏ k : Fin (n - 1), f k :=
        Finset.prod_sdiff (Finset.subset_univ _)
      have h_ge1 : 1 ≤ ∏ k ∈ Finset.univ \ Finset.univ.image g, f k := by
        simpa using Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun k _ => hf_ge_one k
      have h_nn : 0 ≤ ∏ k ∈ Finset.univ.image g, f k :=
        Finset.prod_nonneg fun k _ => zero_le_one.trans (hf_ge_one k)
      rw [← h_img, ← h_sdiff]
      nlinarith
    have h_prod_rhs :
        (∏ c : P.Chord, (A_lg * f (g c))) ≤ A_lg ^ n * ∏ k : Fin (n - 1), f k := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      exact mul_le_mul hA_pow_le h_f_prod_le
        (Finset.prod_nonneg fun c _ => (zero_le_one.trans (hf_ge_one (g c))))
        (pow_nonneg (zero_le_one.trans hA_ge) _)
    calc ‖η‖ ^ P.cross *
          (∏ c : P.Chord,
            ‖massShellTwoPointH m C 2 ![α c.1, α (P.mate c.1)] ![z c.1, z (P.mate c.1)]‖)
        ≤ 1 * (A_lg ^ n * ∏ k : Fin (n - 1), f k) :=
          mul_le_mul hη_pow (h_prod_le.trans h_prod_rhs)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
      _ = A_lg ^ n * ∏ k : Fin (n - 1), f k := one_mul _
  have h_sum_le :
      ‖wickMassShellH m η C n α z‖ ≤
        (Fintype.card (ChordPairing n) : ℝ) * (A_lg ^ n * ∏ k : Fin (n - 1), f k) := by
    unfold wickMassShellH
    refine (norm_sum_le Finset.univ _).trans ?_
    calc (∑ P : ChordPairing n,
            ‖η ^ P.cross * ∏ c : P.Chord,
              massShellTwoPointH m C 2 ![α c.1, α (P.mate c.1)] ![z c.1, z (P.mate c.1)]‖)
        ≤ ∑ _P : ChordPairing n, (A_lg ^ n * ∏ k : Fin (n - 1), f k) :=
          Finset.sum_le_sum fun P _ => h_term P
      _ = (Fintype.card (ChordPairing n) : ℝ) * (A_lg ^ n * ∏ k : Fin (n - 1), f k) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_card_real : (Fintype.card (ChordPairing n) : ℝ) ≤ (n.factorial : ℝ) ^ 4 := by
    have h1 : (Fintype.card (ChordPairing n) : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast card_chordPairing_le_factorial n
    have h2 : (1 : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    have h3 : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 4 :=
      le_self_pow₀ h2 (by decide)
    exact h1.trans h3
  have h_rhs_nn : 0 ≤ A_lg ^ n * ∏ k : Fin (n - 1), f k :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hA_ge) _)
      (Finset.prod_nonneg fun k _ => zero_le_one.trans (hf_ge_one k))
  calc ‖wickMassShellH m η C n α z‖
      ≤ (Fintype.card (ChordPairing n) : ℝ) * (A_lg ^ n * ∏ k : Fin (n - 1), f k) := h_sum_le
    _ ≤ (n.factorial : ℝ) ^ 4 * (A_lg ^ n * ∏ k : Fin (n - 1), f k) :=
        mul_le_mul_of_nonneg_right h_card_real h_rhs_nn
    _ = 1 * A_lg ^ n * (n.factorial : ℝ) ^ 4 * ∏ k : Fin (n - 1), f k := by ring

theorem wickMassShellOSLinearGrowthCondition {ι : Type*} [Finite ι]
    {m : ℝ} (hm : 0 < m) {η : ℂ} (hη : ‖η‖ ≤ 1)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C) :
    OSLinearGrowthCondition (wickMassShellS m hm η C hC) :=
  wickMassShellOSLinearGrowthCondition_of_eq_on_orderedEuclidN hm hη hC
    (fun _ _ _ _ => rfl)

theorem wickMassShellFullOSLinearGrowthCondition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R_rep : HolomorphicLorentzRep ι)
    {m : ℝ} (hm : 0 < m) {η : ℂ} (hη : ‖η‖ ≤ 1)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q) :
    OSLinearGrowthCondition (wickMassShellFullS R_rep m hm η C hC) :=
  wickMassShellOSLinearGrowthCondition_of_eq_on_orderedEuclidN hm hη hC
    (fun n α _x hx =>
      wickMassShellFullS_eq_wickMassShellS_on_orderedEuclidN R_rep hm η hC hC_cov n α hx)

theorem freeKGOSLinearGrowthCondition {m : ℝ} (hm : 0 < m) :
    OSLinearGrowthCondition (freeKGS m hm) :=
  wickMassShellOSLinearGrowthCondition hm (by norm_num) (massiveKGCoeff_data hm)

theorem freeKGFullOSLinearGrowthCondition {m : ℝ} (hm : 0 < m) :
    OSLinearGrowthCondition (freeKGFullS m hm) :=
  wickMassShellFullOSLinearGrowthCondition trivialRep hm (by norm_num) (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])

theorem freeDiracOSLinearGrowthCondition {m : ℝ} (hm : 0 < m) :
    OSLinearGrowthCondition (freeDiracS m hm) :=
  wickMassShellOSLinearGrowthCondition hm (by norm_num) (diracMassShellCoeff_data hm)

theorem freeDiracFullOSLinearGrowthCondition {m : ℝ} (hm : 0 < m) :
    OSLinearGrowthCondition (freeDiracFullS m hm) :=
  wickMassShellFullOSLinearGrowthCondition diracRep hm (by norm_num)
    (diracMassShellCoeff_data hm) (diracMassShellCoeff_lorentz m)

theorem wickMassShell_osReconstructedWightmanFamily_of_linearGrowth_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} (hm : 0 < m) {η_os η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R_rep.rep A (α i) (β i)) * C β q)
    {𝒮 : SchwingerFamily ι}
    (hOS : OSAxioms R_rep S η_os 𝒮)
    (hlg : OSLinearGrowthCondition 𝒮)
    (hD : ∀ (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → 𝒮 n α x = wickMassShellS m hm η C hC n α x) :
    osReconstructedWightmanFamily_of_linearGrowth hOS hlg =
      wickMassShellW m η C hC := by
  let T₁ := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
  let T₂ := wickMassShellOSTubeExtensionData R_rep hm η hC hC_cov
  rw [← osReconstructedTubeExtensionData_of_linearGrowth_W_eq hOS hlg,
      ← wickMassShellOSTubeExtensionData_W R_rep hm η hC hC_cov]
  refine wightman_eq_of_tubeExtension_eq T₁.E T₂.E fun n α z hz => ?_
  have hx₀ : euclidOrderedBasePoint n ∈ orderedEuclidN n :=
    euclidOrderedBasePoint_mem_orderedEuclidN n
  have h_ev : ∀ᶠ x in 𝓝 (euclidOrderedBasePoint n),
      T₁.E.H n α (wickEmbedN n x) = T₂.E.H n α (wickEmbedN n x) := by
    filter_upwards [(isOpen_orderedEuclidN n).mem_nhds hx₀] with x hx
    rw [OSTubeExtensionData.E_H, OSTubeExtensionData.E_H,
        ← T₁.schwinger_eq n α x hx, hD n α x hx, T₂.schwinger_eq n α x hx]
  exact analyticOn_forward_tube_eq_of_eventuallyEq_wickEmbedN n
    (T₁.E.analytic n α) (T₂.E.analytic n α) hx₀ h_ev hz

theorem freeKG_osReconstructedWightmanFamily_of_linearGrowth_eq {m : ℝ} (hm : 0 < m) :
    osReconstructedWightmanFamily_of_linearGrowth (freeKGOSAxioms hm)
      (freeKGOSLinearGrowthCondition hm) = freeKGW m hm :=
  wickMassShell_osReconstructedWightmanFamily_of_linearGrowth_eq hm (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (freeKGOSAxioms hm) (freeKGOSLinearGrowthCondition hm)
    (fun _ _ _ _ => rfl)

theorem freeKGFull_osReconstructedWightmanFamily_of_linearGrowth_eq {m : ℝ} (hm : 0 < m) :
    osReconstructedWightmanFamily_of_linearGrowth (freeKGFullEuclidOSAxioms hm).toOSAxioms
      (freeKGFullOSLinearGrowthCondition hm) = freeKGW m hm :=
  wickMassShell_osReconstructedWightmanFamily_of_linearGrowth_eq hm (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (freeKGFullEuclidOSAxioms hm).toOSAxioms
    (freeKGFullOSLinearGrowthCondition hm)
    (fun n α _x hx => freeKGFullS_eq_freeKGS_on_orderedEuclidN hm n α hx)

theorem freeDirac_osReconstructedWightmanFamily_of_linearGrowth_eq {m : ℝ} (hm : 0 < m) :
    osReconstructedWightmanFamily_of_linearGrowth (freeDiracOSAxioms hm)
      (freeDiracOSLinearGrowthCondition hm) = freeDiracW m hm :=
  wickMassShell_osReconstructedWightmanFamily_of_linearGrowth_eq hm (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m)
    (freeDiracOSAxioms hm) (freeDiracOSLinearGrowthCondition hm)
    (fun _ _ _ _ => rfl)

theorem freeDiracFull_osReconstructedWightmanFamily_of_linearGrowth_eq {m : ℝ} (hm : 0 < m) :
    osReconstructedWightmanFamily_of_linearGrowth (freeDiracFullEuclidOSAxioms hm).toOSAxioms
      (freeDiracFullOSLinearGrowthCondition hm) = freeDiracW m hm :=
  wickMassShell_osReconstructedWightmanFamily_of_linearGrowth_eq hm (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m)
    (freeDiracFullEuclidOSAxioms hm).toOSAxioms
    (freeDiracFullOSLinearGrowthCondition hm)
    (fun n α _x hx => freeDiracFullS_eq_freeDiracS_on_orderedEuclidN hm n α hx)

theorem freeKGS_spin_statistics {m : ℝ} (hm : 0 < m) {η : ℂ}
    (hOS : OSAxioms trivialRep trivialStarStructure η (freeKGS m hm)) :
    η = 1 := by
  have hlg : OSLinearGrowthCondition (freeKGS m hm) := freeKGOSLinearGrowthCondition hm
  have hW : osReconstructedWightmanFamily_of_linearGrowth hOS hlg = freeKGW m hm :=
    wickMassShell_osReconstructedWightmanFamily_of_linearGrowth_eq hm (massiveKGCoeff_data hm)
      (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
      hOS hlg (fun _ _ _ _ => rfl)
  have hsyn := os_wightman_reconstruction_of_linearGrowth hOS hlg
  exact hsyn.2.2.2.2.1.1 trivialRep_spinParity ⟨default, by
    rw [hW]
    exact freeKGW_twoPoint_ne_zero hm⟩

theorem freeDiracS_spin_statistics {m : ℝ} (hm : 0 < m) {η : ℂ}
    (hOS : OSAxioms diracRep diracStarStructure η (freeDiracS m hm)) :
    η = -1 := by
  have hlg : OSLinearGrowthCondition (freeDiracS m hm) := freeDiracOSLinearGrowthCondition hm
  have hW : osReconstructedWightmanFamily_of_linearGrowth hOS hlg = freeDiracW m hm :=
    wickMassShell_osReconstructedWightmanFamily_of_linearGrowth_eq hm (diracMassShellCoeff_data hm)
      (diracMassShellCoeff_lorentz m) hOS hlg (fun _ _ _ _ => rfl)
  have hsyn := os_wightman_reconstruction_of_linearGrowth hOS hlg
  rcases freeDiracW_twoPoint_nondegenerate hm with ⟨β, hβ⟩
  exact hsyn.2.2.2.2.1.1 diracRep_spinParity ⟨β, by
    rw [hW]
    exact hβ⟩

theorem freeKG_pure_os_full_reconstruction_of_linearGrowth {m : ℝ} (hm : 0 < m) :
    let hOS := freeKGOSAxioms hm
    let hcluster := freeKGOSTimeCluster hm
    let hlg := freeKGOSLinearGrowthCondition hm
    let hnorm := freeKGOSVacuumNormalized hm
    let T := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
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
      x ∈ orderedEuclidN n → P.permutedSchwinger n α x = freeKGS m hm n α x) ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ nonCoincidentEuclidN n → P.permutedSchwinger n α x = freeKGFullS m hm n α x) := by
  have hsyn := os_full_wightman_reconstruction_of_linearGrowth (freeKGOSAxioms hm)
    (freeKGOSTimeCluster hm) (freeKGOSLinearGrowthCondition hm) (freeKGOSVacuumNormalized hm)
  have hW : osReconstructedWightmanFamily_of_linearGrowth (freeKGOSAxioms hm)
      (freeKGOSLinearGrowthCondition hm) = freeKGW m hm :=
    freeKG_osReconstructedWightmanFamily_of_linearGrowth_eq hm
  have hloc : LocalCommutativity 1
      (osReconstructedWightmanFamily_of_linearGrowth (freeKGOSAxioms hm)
        (freeKGOSLinearGrowthCondition hm)) := by
    rw [hW]
    exact freeKG_localCommutativity hm
  rcases hsyn with ⟨hG, hschw, hvac, htr, _, hfull⟩
  rcases hfull (Or.inl rfl) hloc with ⟨hFE, hperm⟩
  have hFE_kg := freeKGFullEuclidOSAxioms hm
  refine ⟨hG.trans hW, hschw, hvac, htr, hFE, hperm, fun n α x hx => ?_⟩
  exact fullEuclid_eq_of_eq_on_orderedEuclidN hFE.os1_rotation hFE.os3_permutation
    hFE_kg.os1_rotation hFE_kg.os3_permutation
    (fun β y hy => (hperm n β y hy).trans
      (freeKGFullS_eq_freeKGS_on_orderedEuclidN hm n β hy).symm) α hx

theorem freeDirac_pure_os_full_reconstruction_of_linearGrowth {m : ℝ} (hm : 0 < m) :
    let hOS := freeDiracOSAxioms hm
    let hcluster := freeDiracOSTimeCluster hm
    let hlg := freeDiracOSLinearGrowthCondition hm
    let hnorm := freeDiracOSVacuumNormalized hm
    let T := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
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
      x ∈ orderedEuclidN n → P.permutedSchwinger n α x = freeDiracS m hm n α x) ∧
    (∀ (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) (x : Fin n → Fin 4 → ℝ),
      x ∈ nonCoincidentEuclidN n → P.permutedSchwinger n α x = freeDiracFullS m hm n α x) := by
  have hsyn := os_full_wightman_reconstruction_of_linearGrowth (freeDiracOSAxioms hm)
    (freeDiracOSTimeCluster hm) (freeDiracOSLinearGrowthCondition hm)
    (freeDiracOSVacuumNormalized hm)
  have hW : osReconstructedWightmanFamily_of_linearGrowth (freeDiracOSAxioms hm)
      (freeDiracOSLinearGrowthCondition hm) = freeDiracW m hm :=
    freeDirac_osReconstructedWightmanFamily_of_linearGrowth_eq hm
  have hloc : LocalCommutativity (-1)
      (osReconstructedWightmanFamily_of_linearGrowth (freeDiracOSAxioms hm)
        (freeDiracOSLinearGrowthCondition hm)) := by
    rw [hW]
    exact freeDirac_localCommutativity hm
  rcases hsyn with ⟨hG, hschw, hvac, htr, _, hfull⟩
  rcases hfull (Or.inr rfl) hloc with ⟨hFE, hperm⟩
  have hFE_dir := freeDiracFullEuclidOSAxioms hm
  refine ⟨hG.trans hW, hschw, hvac, htr, hFE, hperm, fun n α x hx => ?_⟩
  exact fullEuclid_eq_of_eq_on_orderedEuclidN hFE.os1_rotation hFE.os3_permutation
    hFE_dir.os1_rotation hFE_dir.os3_permutation
    (fun β y hy => (hperm n β y hy).trans
      (freeDiracFullS_eq_freeDiracS_on_orderedEuclidN hm n β hy).symm) α hx

theorem freeKG_euclidean_to_local_wightman_of_linearGrowth {m : ℝ} (hm : 0 < m) :
    let hFull := freeKGFullEuclidOSAxioms hm
    let hOS := hFull.toOSAxioms
    let hcluster := freeKGFullOSTimeCluster hm
    let hlg := freeKGFullOSLinearGrowthCondition hm
    let hnorm := freeKGFullS_vacuumNormalized hm
    let T := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
    let P := T.toForwardConeOSReconstructedWightman hOS hcluster
    let G := T.toGeneralWightmanAxiomsWithUniqueVacuum hOS hcluster hnorm
    let U := T.osToWightmanUnitaryEquiv hOS hcluster
    G.WData.W = freeKGW m hm ∧
    LocalCommutativity 1 (freeKGW m hm) ∧
    PermSpacelikeLocality 1 (freeKGW m hm) ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → freeKGFullS m hm n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare trivialRep P.poincare) a (U Ψ)) ∧
    FullEuclidOSAxioms trivialRep trivialStarStructure 1 P.permutedSchwinger ∧
    (∀ (n : ℕ) (α : Fin n → Unit) (x : Fin n → Fin 4 → ℝ),
      x ∈ nonCoincidentEuclidN n → P.permutedSchwinger n α x = freeKGFullS m hm n α x) := by
  have hsyn := fullEuclid_os_generalWightman_reconstruction_of_linearGrowth
    (freeKGFullEuclidOSAxioms hm) (freeKGFullOSTimeCluster hm)
    (freeKGFullOSLinearGrowthCondition hm) (freeKGFullS_vacuumNormalized hm)
  have hW := freeKGFull_osReconstructedWightmanFamily_of_linearGrowth_eq hm
  rcases hsyn with ⟨hG, hloc, hperm_loc, hschw, hvac, htr, _, hfull⟩
  rcases hfull (Or.inl rfl) with ⟨hFE, hperm⟩
  have hW_eq := hG.trans hW
  rw [hW_eq] at hloc hperm_loc
  exact ⟨hW_eq, hloc, hperm_loc, hschw, hvac, htr, hFE, hperm⟩

theorem freeDirac_euclidean_to_local_wightman_of_linearGrowth {m : ℝ} (hm : 0 < m) :
    let hFull := freeDiracFullEuclidOSAxioms hm
    let hOS := hFull.toOSAxioms
    let hcluster := freeDiracFullOSTimeCluster hm
    let hlg := freeDiracFullOSLinearGrowthCondition hm
    let hnorm := freeDiracFullS_vacuumNormalized hm
    let T := osReconstructedTubeExtensionData_of_linearGrowth hOS hlg
    let P := T.toForwardConeOSReconstructedWightman hOS hcluster
    let G := T.toGeneralWightmanAxiomsWithUniqueVacuum hOS hcluster hnorm
    let U := T.osToWightmanUnitaryEquiv hOS hcluster
    G.WData.W = freeDiracW m hm ∧
    LocalCommutativity (-1) (freeDiracW m hm) ∧
    PermSpacelikeLocality (-1) (freeDiracW m hm) ∧
    (∀ (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) (x : Fin n → Fin 4 → ℝ),
      x ∈ orderedEuclidN n → freeDiracFullS m hm n α x = schwingerFromTube T.E n α x) ∧
    U P.vacuum = P.wightmanVacuumVec ∧
    (∀ (a : Fin 4 → ℝ) (Ψ : P.Hilbert),
      U (P.semigroup.spacetimeTranslate P.osAxioms.os1_translation (euclidTimeReflect a) Ψ) =
        wightmanTranslate P.toWightmanPositiveData
          (wightmanTranslationInvariant_of_poincare diracRep P.poincare) a (U Ψ)) ∧
    FullEuclidOSAxioms diracRep diracStarStructure (-1) P.permutedSchwinger ∧
    (∀ (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2) (x : Fin n → Fin 4 → ℝ),
      x ∈ nonCoincidentEuclidN n → P.permutedSchwinger n α x = freeDiracFullS m hm n α x) := by
  have hsyn := fullEuclid_os_generalWightman_reconstruction_of_linearGrowth
    (freeDiracFullEuclidOSAxioms hm) (freeDiracFullOSTimeCluster hm)
    (freeDiracFullOSLinearGrowthCondition hm) (freeDiracFullS_vacuumNormalized hm)
  have hW := freeDiracFull_osReconstructedWightmanFamily_of_linearGrowth_eq hm
  rcases hsyn with ⟨hG, hloc, hperm_loc, hschw, hvac, htr, _, hfull⟩
  rcases hfull (Or.inr rfl) with ⟨hFE, hperm⟩
  have hW_eq := hG.trans hW
  rw [hW_eq] at hloc hperm_loc
  exact ⟨hW_eq, hloc, hperm_loc, hschw, hvac, htr, hFE, hperm⟩

theorem freeKG_grand_master {m : ℝ} (hm : 0 < m) :
    FullEuclidOSAxioms trivialRep trivialStarStructure 1 (freeKGFullS m hm) ∧
    OSAxioms trivialRep trivialStarStructure 1 (freeKGS m hm) ∧
    OSVacuumNormalized (freeKGFullS m hm) ∧
    OSVacuumNormalized (freeKGS m hm) ∧
    freeKGFullS m hm 2 default (equalTimeTwoPoint 1) ≠ 0 ∧
    (∀ {η : ℂ}, FullEuclidOSAxioms trivialRep trivialStarStructure η (freeKGFullS m hm) →
      η = 1) ∧
    (∀ {η : ℂ}, OSAxioms trivialRep trivialStarStructure η (freeKGS m hm) → η = 1) ∧
    (∀ {τ : ℝ} (hτ : 0 ≤ τ) (A B : OSConfig Unit),
      ‖osKernel trivialStarStructure (freeKGS m hm) A (osConfigTimeShift τ hτ B) -
          osKernel trivialStarStructure (freeKGS m hm) A (osVacuumConfig Unit) *
            osKernel trivialStarStructure (freeKGS m hm) (osVacuumConfig Unit) B‖ ≤
        ‖fockOSMap hm (kgModeData hm) (massiveKGCoeff_data hm) A‖ *
          ‖fockOSMap hm (kgModeData hm) (massiveKGCoeff_data hm) B‖ *
            Real.exp (-(m * τ))) ∧
    (freeKGOSHolomorphicSemigroup hm).IsWeaklyHolomorphic ∧
    (freeKGFullForwardConeOSReconstructedWightman hm).W = freeKGW m hm ∧
    (freeKGForwardConeOSReconstructedWightman hm).W = freeKGW m hm ∧
    (freeKGOSTubeExtensionData hm).W = freeKGW m hm ∧
    (freeKGFullOSTubeExtensionData hm).W = freeKGW m hm ∧
    (∀ {n : ℕ}, n ≤ 2 →
      osTwoPointWightmanFamily (freeKGOSAxioms hm) (freeKGOSTimeCluster hm)
        (freeKGS_positiveTimeTwoPointPowerBound hm) n = freeKGW m hm n) ∧
    OSDampedFieldBounded (freeKGOSAxioms hm).toReflectionPositiveData ∧
    OSDampedFieldBounded
      (freeKGFullEuclidOSAxioms hm).toOSAxioms.toReflectionPositiveData ∧
    osReconstructedWightmanFamily (freeKGOSAxioms hm) (freeKGOSTimeCluster hm)
      (freeKGOSDampedFieldBounded hm) = freeKGW m hm ∧
    osReconstructedWightmanFamily (freeKGFullEuclidOSAxioms hm).toOSAxioms
      (freeKGFullOSTimeCluster hm) (freeKGFullOSDampedFieldBounded hm) = freeKGW m hm ∧
    OSLinearGrowthCondition (freeKGS m hm) ∧
    OSLinearGrowthCondition (freeKGFullS m hm) ∧
    osReconstructedWightmanFamily_of_linearGrowth (freeKGOSAxioms hm)
      (freeKGOSLinearGrowthCondition hm) = freeKGW m hm ∧
    osReconstructedWightmanFamily_of_linearGrowth (freeKGFullEuclidOSAxioms hm).toOSAxioms
      (freeKGFullOSLinearGrowthCondition hm) = freeKGW m hm ∧
    Positivity trivialStarStructure (freeKGW m hm) ∧
    PoincareCovariant trivialRep (freeKGW m hm) ∧
    ForwardConeSpectrumCondition (freeKGW m hm) ∧
    LocalCommutativity 1 (freeKGW m hm) ∧
    PermSpacelikeLocality 1 (freeKGW m hm) ∧
    WeakLocality 1 (freeKGW m hm) ∧
    WightmanPCT 1 trivialRep (freeKGW m hm) ∧
    WightmanVacuumNormalized trivialStarStructure (freeKGW m hm) ∧
    (∀ {a : Fin 4 → ℝ}, a ≠ 0 → WightmanClusterAlong (freeKGWightmanAxioms hm).WData a) ∧
    WightmanVacuumUnique (freeKGWightmanAxioms hm).WData
      (freeKGWightmanAxioms hm).translationInvariant ∧
    (∀ {η : ℂ}, WeakLocality η (freeKGW m hm) → η = 1) ∧
    freeKGW m hm 2 default ≠ 0 ∧
    ¬ ZeroMomentumSpectrumCondition (freeKGW m hm) := by
  have h_rec :
      (wickTemperedSpectralMeasureFamily m hm 1 massiveKGCoeff
        (massiveKGCoeff_data hm)).toWightmanFamily = freeKGW m hm :=
    wickTemperedSpectralMeasureFamily_toWightmanFamily m hm 1 massiveKGCoeff
      (massiveKGCoeff_data hm)
  refine ⟨freeKGFullEuclidOSAxioms hm,
    freeKGOSAxioms hm,
    freeKGFullS_vacuumNormalized hm,
    freeKGOSVacuumNormalized hm,
    freeKGFullS_equalTime_ne_zero hm zero_lt_one,
    fun hOS => freeKGFullS_spin_statistics hm hOS,
    fun hOS => freeKGS_spin_statistics hm hOS,
    fun hτ A B => freeKGOS_exponential_cluster hm hτ A B,
    freeKGOSHolomorphicSemigroup_isWeaklyHolomorphic hm,
    ?_,
    ?_,
    freeKGOSTubeExtensionData_W hm,
    freeKGFullOSTubeExtensionData_W hm,
    fun hn => freeKG_two_point_os_eq_freeKGW hm hn,
    freeKGOSDampedFieldBounded hm,
    freeKGFullOSDampedFieldBounded hm,
    freeKG_osReconstructedWightmanFamily_eq hm,
    freeKGFull_osReconstructedWightmanFamily_eq hm,
    freeKGOSLinearGrowthCondition hm,
    freeKGFullOSLinearGrowthCondition hm,
    freeKG_osReconstructedWightmanFamily_of_linearGrowth_eq hm,
    freeKGFull_osReconstructedWightmanFamily_of_linearGrowth_eq hm,
    freeKGPositivity hm,
    freeKGPoincareCovariant hm,
    freeKG_forwardConeSpectrumCondition hm,
    freeKG_localCommutativity hm,
    freeKG_permSpacelikeLocality hm,
    freeKGWeakLocality hm,
    freeKGWightmanPCT hm,
    freeKGWightmanVacuumNormalized hm,
    fun ha => freeKGClusterAlong hm ha,
    freeKGVacuumUnique hm,
    fun hloc => freeKG_spin_statistics hm hloc,
    freeKGW_twoPoint_ne_zero hm,
    not_zeroMomentumSpectrumCondition_freeKGW hm⟩
  · unfold freeKGFullForwardConeOSReconstructedWightman
    rw [OSMeasureReconstructionData.toForwardConeOSReconstructedWightman_W]
    exact h_rec
  · unfold freeKGForwardConeOSReconstructedWightman
    rw [OSMeasureReconstructionData.toForwardConeOSReconstructedWightman_W]
    exact h_rec

theorem freeDirac_grand_master {m : ℝ} (hm : 0 < m) :
    FullEuclidOSAxioms diracRep diracStarStructure (-1) (freeDiracFullS m hm) ∧
    OSAxioms diracRep diracStarStructure (-1) (freeDiracS m hm) ∧
    OSVacuumNormalized (freeDiracFullS m hm) ∧
    OSVacuumNormalized (freeDiracS m hm) ∧
    (∃ β : Fin 2 → Fin 2 ⊕ Fin 2, freeDiracFullS m hm 2 β (equalTimeTwoPoint 1) ≠ 0) ∧
    (∀ {η : ℂ}, FullEuclidOSAxioms diracRep diracStarStructure η (freeDiracFullS m hm) →
      η = -1) ∧
    (∀ {η : ℂ}, OSAxioms diracRep diracStarStructure η (freeDiracS m hm) → η = -1) ∧
    (∀ {τ : ℝ} (hτ : 0 ≤ τ) (A B : OSConfig (Fin 2 ⊕ Fin 2)),
      ‖osKernel diracStarStructure (freeDiracS m hm) A (osConfigTimeShift τ hτ B) -
          osKernel diracStarStructure (freeDiracS m hm) A (osVacuumConfig (Fin 2 ⊕ Fin 2)) *
            osKernel diracStarStructure (freeDiracS m hm) (osVacuumConfig (Fin 2 ⊕ Fin 2)) B‖ ≤
        ‖fockOSMap hm (diracModeData hm) (diracMassShellCoeff_data hm) A‖ *
          ‖fockOSMap hm (diracModeData hm) (diracMassShellCoeff_data hm) B‖ *
            Real.exp (-(m * τ))) ∧
    (freeDiracOSHolomorphicSemigroup hm).IsWeaklyHolomorphic ∧
    (freeDiracFullForwardConeOSReconstructedWightman hm).W = freeDiracW m hm ∧
    (freeDiracForwardConeOSReconstructedWightman hm).W = freeDiracW m hm ∧
    (freeDiracOSTubeExtensionData hm).W = freeDiracW m hm ∧
    (freeDiracFullOSTubeExtensionData hm).W = freeDiracW m hm ∧
    (∀ {n : ℕ}, n ≤ 2 →
      osTwoPointWightmanFamily (freeDiracOSAxioms hm) (freeDiracOSTimeCluster hm)
        (freeDiracS_positiveTimeTwoPointPowerBound hm) n = freeDiracW m hm n) ∧
    OSDampedFieldBounded (freeDiracOSAxioms hm).toReflectionPositiveData ∧
    OSDampedFieldBounded
      (freeDiracFullEuclidOSAxioms hm).toOSAxioms.toReflectionPositiveData ∧
    osReconstructedWightmanFamily (freeDiracOSAxioms hm) (freeDiracOSTimeCluster hm)
      (freeDiracOSDampedFieldBounded hm) = freeDiracW m hm ∧
    osReconstructedWightmanFamily (freeDiracFullEuclidOSAxioms hm).toOSAxioms
      (freeDiracFullOSTimeCluster hm) (freeDiracFullOSDampedFieldBounded hm) =
      freeDiracW m hm ∧
    OSLinearGrowthCondition (freeDiracS m hm) ∧
    OSLinearGrowthCondition (freeDiracFullS m hm) ∧
    osReconstructedWightmanFamily_of_linearGrowth (freeDiracOSAxioms hm)
      (freeDiracOSLinearGrowthCondition hm) = freeDiracW m hm ∧
    osReconstructedWightmanFamily_of_linearGrowth (freeDiracFullEuclidOSAxioms hm).toOSAxioms
      (freeDiracFullOSLinearGrowthCondition hm) = freeDiracW m hm ∧
    Positivity diracStarStructure (freeDiracW m hm) ∧
    PoincareCovariant diracRep (freeDiracW m hm) ∧
    ForwardConeSpectrumCondition (freeDiracW m hm) ∧
    LocalCommutativity (-1) (freeDiracW m hm) ∧
    PermSpacelikeLocality (-1) (freeDiracW m hm) ∧
    WeakLocality (-1) (freeDiracW m hm) ∧
    WightmanPCT (-1) diracRep (freeDiracW m hm) ∧
    WightmanVacuumNormalized diracStarStructure (freeDiracW m hm) ∧
    (∀ {a : Fin 4 → ℝ}, a ≠ 0 → WightmanClusterAlong (freeDiracWightmanAxioms hm).WData a) ∧
    WightmanVacuumUnique (freeDiracWightmanAxioms hm).WData
      (freeDiracWightmanAxioms hm).translationInvariant ∧
    (∀ {η : ℂ}, WeakLocality η (freeDiracW m hm) → η = -1) ∧
    (∃ β : Fin 2 → Fin 2 ⊕ Fin 2, freeDiracW m hm 2 β ≠ 0) ∧
    ¬ ZeroMomentumSpectrumCondition (freeDiracW m hm) := by
  have h_rec :
      (wickTemperedSpectralMeasureFamily m hm (-1) (diracMassShellCoeff m)
        (diracMassShellCoeff_data hm)).toWightmanFamily = freeDiracW m hm :=
    wickTemperedSpectralMeasureFamily_toWightmanFamily m hm (-1) (diracMassShellCoeff m)
      (diracMassShellCoeff_data hm)
  refine ⟨freeDiracFullEuclidOSAxioms hm,
    freeDiracOSAxioms hm,
    freeDiracFullS_vacuumNormalized hm,
    freeDiracOSVacuumNormalized hm,
    freeDiracFullS_equalTime_exists_ne_zero hm zero_lt_one,
    fun hOS => freeDiracFullS_spin_statistics hm hOS,
    fun hOS => freeDiracS_spin_statistics hm hOS,
    fun hτ A B => freeDiracOS_exponential_cluster hm hτ A B,
    freeDiracOSHolomorphicSemigroup_isWeaklyHolomorphic hm,
    ?_,
    ?_,
    freeDiracOSTubeExtensionData_W hm,
    freeDiracFullOSTubeExtensionData_W hm,
    fun hn => freeDirac_two_point_os_eq_freeDiracW hm hn,
    freeDiracOSDampedFieldBounded hm,
    freeDiracFullOSDampedFieldBounded hm,
    freeDirac_osReconstructedWightmanFamily_eq hm,
    freeDiracFull_osReconstructedWightmanFamily_eq hm,
    freeDiracOSLinearGrowthCondition hm,
    freeDiracFullOSLinearGrowthCondition hm,
    freeDirac_osReconstructedWightmanFamily_of_linearGrowth_eq hm,
    freeDiracFull_osReconstructedWightmanFamily_of_linearGrowth_eq hm,
    freeDiracPositivity hm,
    freeDiracPoincareCovariant hm,
    freeDirac_forwardConeSpectrumCondition hm,
    freeDirac_localCommutativity hm,
    freeDirac_permSpacelikeLocality hm,
    freeDiracWeakLocality hm,
    freeDiracWightmanPCT hm,
    freeDiracWightmanVacuumNormalized hm,
    fun ha => freeDiracClusterAlong hm ha,
    freeDiracVacuumUnique hm,
    fun hloc => freeDirac_spin_statistics hm hloc,
    freeDiracW_twoPoint_nondegenerate hm,
    not_zeroMomentumSpectrumCondition_freeDiracW hm⟩
  · unfold freeDiracFullForwardConeOSReconstructedWightman
    rw [OSMeasureReconstructionData.toForwardConeOSReconstructedWightman_W]
    exact h_rec
  · unfold freeDiracForwardConeOSReconstructedWightman
    rw [OSMeasureReconstructionData.toForwardConeOSReconstructedWightman_W]
    exact h_rec

end

end QFT
