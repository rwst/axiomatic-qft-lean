import QFT.OS.Bridge
import QFT.FreeField.Fock
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Normed.Operator.Extend
import QFT.Scattering.HaagRuelle.FockOperators

open scoped ComplexConjugate Topology BigOperators Matrix InnerProductSpace FourierTransform
open scoped ContDiff
open Geometry Geometry.MatrixAnalysis MeasureTheory Filter Complex Matrix
namespace QFT
noncomputable section

lemma fockSectorPermCLM_coeFn (ν r : ℕ) (π : Equiv.Perm (Fin r)) (x : FockHilbert ν) :
    (fockSectorPermCLM ν r π x : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)]
      fun z => (x : FockOmega ν → ℂ) (fockOmegaSectorPermEquiv ν r π z) :=
  MeasureTheory.Lp.coeFn_compMeasurePreserving x
    (measurePreserving_fockOmegaSectorPermEquiv ν r π)

def SymmFockSubmodule (ν : ℕ) (η : ℂ) : Submodule ℂ (FockHilbert ν) :=
  ⨅ (r : ℕ) (σ : Equiv.Perm (Fin r)),
    LinearMap.ker
      ((fockSectorIndicatorCLM ν r ∘L fockSectorPermCLM ν r σ -
        (η ^ permInversions σ) • fockSectorIndicatorCLM ν r).toLinearMap)

theorem isClosed_symmFockSubmodule (ν : ℕ) (η : ℂ) :
    IsClosed (SymmFockSubmodule ν η : Set (FockHilbert ν)) := by
  have h_coe : (SymmFockSubmodule ν η : Set (FockHilbert ν)) =
      ⋂ r : ℕ, ⋂ σ : Equiv.Perm (Fin r),
        ((LinearMap.ker ((fockSectorIndicatorCLM ν r ∘L fockSectorPermCLM ν r σ -
          (η ^ permInversions σ) • fockSectorIndicatorCLM ν r).toLinearMap) :
          Submodule ℂ (FockHilbert ν)) : Set (FockHilbert ν)) := by
    simp [SymmFockSubmodule, Submodule.coe_iInf]
  rw [h_coe]
  refine isClosed_iInter fun r => isClosed_iInter fun σ => ?_
  let T : FockHilbert ν →L[ℂ] FockHilbert ν :=
    fockSectorIndicatorCLM ν r ∘L fockSectorPermCLM ν r σ -
      (η ^ permInversions σ) • fockSectorIndicatorCLM ν r
  change IsClosed { v : FockHilbert ν | T v = 0 }
  exact isClosed_eq T.continuous continuous_const

instance instCompleteSpaceSymmFockSubmodule (ν : ℕ) (η : ℂ) :
    CompleteSpace (SymmFockSubmodule ν η) :=
  (isClosed_symmFockSubmodule ν η).completeSpace_coe

abbrev SymmFockHilbert (ν : ℕ) (η : ℂ) : Type :=
  ↥(SymmFockSubmodule ν η)

lemma mem_symmFockSubmodule_iff {ν : ℕ} {η : ℂ} {Ψ : FockHilbert ν} :
    Ψ ∈ SymmFockSubmodule ν η ↔
      ∀ (r : ℕ) (σ : Equiv.Perm (Fin r)),
        fockSectorIndicatorCLM ν r (fockSectorPermCLM ν r σ Ψ) =
          (η ^ permInversions σ) • fockSectorIndicatorCLM ν r Ψ := by
  simp [SymmFockSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

lemma symmFockSubmodule_ae_sector {ν : ℕ} {η : ℂ} {Ψ : FockHilbert ν}
    (hΨ : Ψ ∈ SymmFockSubmodule ν η) (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    ∀ᵐ x : FockSectorDom ν r ∂(fockSectorMeasure ν r),
      (Ψ : FockOmega ν → ℂ) ⟨r, fockSectorPermEquiv ν r σ x⟩ =
        η ^ permInversions σ * (Ψ : FockOmega ν → ℂ) ⟨r, x⟩ := by
  have heq := mem_symmFockSubmodule_iff.mp hΨ r σ
  have h_ae : (fockSectorIndicatorCLM ν r (fockSectorPermCLM ν r σ Ψ) : FockOmega ν → ℂ)
      =ᶠ[ae (fockMeasure ν)]
      (((η ^ permInversions σ) • fockSectorIndicatorCLM ν r Ψ : FockHilbert ν) :
        FockOmega ν → ℂ) := by
    rw [heq]
  have h1 := fockSectorIndicatorCLM_coeFn ν r (fockSectorPermCLM ν r σ Ψ)
  have h2 := fockSectorPermCLM_coeFn ν r σ Ψ
  have h3 := (MeasureTheory.Lp.coeFn_smul (η ^ permInversions σ) (fockSectorIndicatorCLM ν r Ψ))
  have h4 := fockSectorIndicatorCLM_coeFn ν r Ψ
  have h_z : ∀ᵐ z : FockOmega ν ∂(fockMeasure ν),
      fockSectorIndicatorFn ν r z * (Ψ : FockOmega ν → ℂ) (fockOmegaSectorPermEquiv ν r σ z) =
        η ^ permInversions σ *
          (fockSectorIndicatorFn ν r z * (Ψ : FockOmega ν → ℂ) z) := by
    have h2_mp :
        (fun z : FockOmega ν =>
          (fockSectorPermCLM ν r σ Ψ : FockOmega ν → ℂ) z)
          =ᶠ[ae (fockMeasure ν)]
        fun z : FockOmega ν => (Ψ : FockOmega ν → ℂ) (fockOmegaSectorPermEquiv ν r σ z) := h2
    filter_upwards [h_ae, h1, h2_mp, h3, h4] with z hza hz1 hz2 hz3 hz4
    have hL : (fockSectorIndicatorCLM ν r (fockSectorPermCLM ν r σ Ψ) : FockOmega ν → ℂ) z =
        fockSectorIndicatorFn ν r z * (Ψ : FockOmega ν → ℂ) (fockOmegaSectorPermEquiv ν r σ z) :=
      by rw [hz1, hz2]
    have hR :
        (((η ^ permInversions σ) • fockSectorIndicatorCLM ν r Ψ : FockHilbert ν) :
          FockOmega ν → ℂ) z =
        η ^ permInversions σ * (fockSectorIndicatorFn ν r z * (Ψ : FockOmega ν → ℂ) z) := by
      rw [hz3, Pi.smul_apply, smul_eq_mul, hz4]
    rw [← hL, ← hR, hza]
  have h_sec := Measure.ae_sum_iff.mp h_z r
  have h_map := ae_of_ae_map (measurable_fockSigmaMk ν r).aemeasurable h_sec
  filter_upwards [h_map] with x hx
  simpa [fockSectorIndicatorFn] using hx

lemma symmSector_perm {ν r : ℕ} {η : ℂ} (hη : η = 1 ∨ η = -1)
    (F : FockSectorDom ν r → ℂ) (σ : Equiv.Perm (Fin r)) (x : FockSectorDom ν r) :
    symmSector ν r η F (fockSectorPermEquiv ν r σ x) =
      η ^ permInversions σ * symmSector ν r η F x := by
  unfold symmSector
  have h_eq :
      (∑ π : Equiv.Perm (Fin r), η ^ permInversions π *
        F (fockSectorPermEquiv ν r π (fockSectorPermEquiv ν r σ x))) =
      η ^ permInversions σ *
        ∑ ρ : Equiv.Perm (Fin r), η ^ permInversions ρ * F (fockSectorPermEquiv ν r ρ x) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft σ.symm), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    have hperm : fockSectorPermEquiv ν r (Equiv.mulLeft σ.symm ρ)
        (fockSectorPermEquiv ν r σ x) = fockSectorPermEquiv ν r ρ x := by
      rcases x with ⟨k, s⟩
      apply Prod.ext <;> ext a <;> simp [fockSectorPermEquiv]
    have hsign : η ^ permInversions (Equiv.mulLeft σ.symm ρ) =
        η ^ permInversions σ * η ^ permInversions ρ := by
      change η ^ permInversions (σ⁻¹ * ρ) = _
      rw [eta_pow_permInversions_mul hη σ⁻¹ ρ, eta_pow_permInversions_inv hη σ]
    rw [hperm, hsign, mul_assoc]
  rw [h_eq]
  ring

lemma fockSectorIndicatorFn_sectorToOmega_perm {ν r₀ r : ℕ} {η : ℂ}
    (g : FockSectorDom ν r₀ → ℂ)
    (hg_perm : ∀ (σ : Equiv.Perm (Fin r₀)) (x : FockSectorDom ν r₀),
      g (fockSectorPermEquiv ν r₀ σ x) = η ^ permInversions σ * g x)
    (σ : Equiv.Perm (Fin r)) (z : FockOmega ν) :
    fockSectorIndicatorFn ν r z *
        sectorToOmega ν r₀ g (fockOmegaSectorPermEquiv ν r σ z) =
      η ^ permInversions σ * (fockSectorIndicatorFn ν r z * sectorToOmega ν r₀ g z) := by
  rcases z with ⟨r', x⟩
  by_cases hr'0 : r' = r₀
  · subst hr'0
    by_cases hrr : r' = r
    · subst hrr
      simp only [fockSectorIndicatorFn, ↓reduceIte, one_mul, fockOmegaSectorPermEquiv_eq,
        sectorToOmega_sigmaMk_eq]
      exact hg_perm σ x
    · have hne : r' ≠ r := hrr
      simp [fockSectorIndicatorFn, hne]
  · by_cases hrr : r' = r
    · subst hrr
      simp [fockSectorIndicatorFn, fockOmegaSectorPermEquiv_eq, sectorToOmega_sigmaMk_ne ν hr'0]
    · simp [fockSectorIndicatorFn, hrr]

lemma liftSectorToFock_coeFn {ν r : ℕ} {g : FockSectorDom ν r → ℂ}
    (hg_meas : Measurable g) (hg : MemLp g 2 (fockSectorMeasure ν r)) :
    (liftSectorToFock ν r g hg_meas hg : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)]
      sectorToOmega ν r g :=
  (memLp_sectorToOmega hg_meas hg).coeFn_toLp

lemma ae_comp_fockOmegaSectorPermEquiv {ν r : ℕ} (σ : Equiv.Perm (Fin r))
    {u v : FockOmega ν → ℂ} (h : u =ᶠ[ae (fockMeasure ν)] v) :
    (fun z => u (fockOmegaSectorPermEquiv ν r σ z)) =ᶠ[ae (fockMeasure ν)]
      fun z => v (fockOmegaSectorPermEquiv ν r σ z) :=
  (measurePreserving_fockOmegaSectorPermEquiv ν r σ).quasiMeasurePreserving.ae_eq_comp h

lemma fockSectorIndicatorCLM_perm_coeFn {ν r : ℕ} (σ : Equiv.Perm (Fin r))
    (Φ : FockHilbert ν) {F : FockOmega ν → ℂ}
    (hΦ : (Φ : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)] F) :
    (fockSectorIndicatorCLM ν r (fockSectorPermCLM ν r σ Φ) : FockOmega ν → ℂ)
      =ᶠ[ae (fockMeasure ν)]
    fun z => fockSectorIndicatorFn ν r z * F (fockOmegaSectorPermEquiv ν r σ z) := by
  have h1 : (fockSectorIndicatorCLM ν r (fockSectorPermCLM ν r σ Φ) : FockOmega ν → ℂ)
      =ᶠ[ae (fockMeasure ν)]
    fun z => fockSectorIndicatorFn ν r z * (fockSectorPermCLM ν r σ Φ : FockOmega ν → ℂ) z :=
    fockSectorIndicatorCLM_coeFn ν r (fockSectorPermCLM ν r σ Φ)
  have h2 : (fun z => fockSectorIndicatorFn ν r z *
        (fockSectorPermCLM ν r σ Φ : FockOmega ν → ℂ) z)
      =ᶠ[ae (fockMeasure ν)]
    fun z => fockSectorIndicatorFn ν r z * F (fockOmegaSectorPermEquiv ν r σ z) := by
    filter_upwards [fockSectorPermCLM_coeFn ν r σ Φ,
      ae_comp_fockOmegaSectorPermEquiv σ hΦ] with z hz1 hz2
    rw [hz1, hz2]
  exact h1.trans h2

lemma smul_fockSectorIndicatorCLM_coeFn {ν r : ℕ} (c : ℂ) (Φ : FockHilbert ν)
    {F : FockOmega ν → ℂ} (hΦ : (Φ : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)] F) :
    ((c • fockSectorIndicatorCLM ν r Φ : FockHilbert ν) : FockOmega ν → ℂ)
      =ᶠ[ae (fockMeasure ν)]
    fun z => c * (fockSectorIndicatorFn ν r z * F z) := by
  have h1 : ((c • fockSectorIndicatorCLM ν r Φ : FockHilbert ν) : FockOmega ν → ℂ)
      =ᶠ[ae (fockMeasure ν)]
    c • (fockSectorIndicatorCLM ν r Φ : FockOmega ν → ℂ) :=
    MeasureTheory.Lp.coeFn_smul c (fockSectorIndicatorCLM ν r Φ)
  have h2 : (c • (fockSectorIndicatorCLM ν r Φ : FockOmega ν → ℂ))
      =ᶠ[ae (fockMeasure ν)]
    fun z => c * (fockSectorIndicatorFn ν r z * F z) := by
    filter_upwards [fockSectorIndicatorCLM_coeFn ν r Φ, hΦ] with z hz1 hz2
    simp [Pi.smul_apply, smul_eq_mul, hz1, hz2]
  exact h1.trans h2

lemma liftSectorToFock_mem_symmFockSubmodule_aux {ν r₀ : ℕ} {η : ℂ}
    (g : FockSectorDom ν r₀ → ℂ) (Φ : FockHilbert ν)
    (hΦ_coe : (Φ : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)] sectorToOmega ν r₀ g)
    (hg_perm : ∀ (σ : Equiv.Perm (Fin r₀)) (x : FockSectorDom ν r₀),
      g (fockSectorPermEquiv ν r₀ σ x) = η ^ permInversions σ * g x) :
    Φ ∈ SymmFockSubmodule ν η := by
  refine mem_symmFockSubmodule_iff.mpr fun r σ => MeasureTheory.Lp.ext ?_
  refine (fockSectorIndicatorCLM_perm_coeFn σ Φ hΦ_coe).trans ?_
  refine Filter.EventuallyEq.trans ?_
    (smul_fockSectorIndicatorCLM_coeFn (η ^ permInversions σ) Φ hΦ_coe).symm
  exact Filter.Eventually.of_forall fun z =>
    fockSectorIndicatorFn_sectorToOmega_perm g hg_perm σ z

lemma liftSectorToFock_mem_symmFockSubmodule {ν r₀ : ℕ} {η : ℂ}
    {g : FockSectorDom ν r₀ → ℂ} (hg_meas : Measurable g)
    (hg_mem : MemLp g 2 (fockSectorMeasure ν r₀))
    (hg_perm : ∀ (σ : Equiv.Perm (Fin r₀)) (x : FockSectorDom ν r₀),
      g (fockSectorPermEquiv ν r₀ σ x) = η ^ permInversions σ * g x) :
    liftSectorToFock ν r₀ g hg_meas hg_mem ∈ SymmFockSubmodule ν η :=
  liftSectorToFock_mem_symmFockSubmodule_aux g (liftSectorToFock ν r₀ g hg_meas hg_mem)
    (liftSectorToFock_coeFn hg_meas hg_mem) hg_perm

lemma liftSectorToFock_symmSector_mem {ν r : ℕ} {η : ℂ} (hη : η = 1 ∨ η = -1)
    {F : FockSectorDom ν r → ℂ} (hF_meas : Measurable F) (hF : MemLp F 2 (fockSectorMeasure ν r)) :
    liftSectorToFock ν r (symmSector ν r η F) (measurable_symmSector η hF_meas)
      (memLp_symmSector η hF) ∈ SymmFockSubmodule ν η :=
  liftSectorToFock_mem_symmFockSubmodule (measurable_symmSector η hF_meas)
    (memLp_symmSector η hF) (fun σ x => symmSector_perm hη F σ x)

def fockProdAmp (ν r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket) :
    FockSectorDom ν r → ℂ :=
  fun x => if x.2 = s then ∏ i : Fin r, (f i).amp (x.1 i) else 0

lemma measurable_fockProdAmp (ν r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket) :
    Measurable (fockProdAmp ν r s f) := by
  unfold fockProdAmp
  have h_pred : MeasurableSet { x : FockSectorDom ν r | x.2 = s } :=
    measurable_snd (measurableSet_singleton s)
  have h_prod : Measurable (fun x : FockSectorDom ν r => ∏ i : Fin r, (f i).amp (x.1 i)) :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (f i).smooth.continuous.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
  exact Measurable.ite h_pred h_prod measurable_const

lemma memLp_fockProdAmp (ν r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket) :
    MemLp (fockProdAmp ν r s f) 2 (fockSectorMeasure ν r) := by
  refine (memLp_two_iff_integrable_sq_norm
    (measurable_fockProdAmp ν r s f).aestronglyMeasurable).mpr ?_
  let g_k : (Fin r → Fin 3 → ℝ) → ℝ := fun k => ∏ i : Fin r, ‖(f i).amp (k i)‖ ^ 2
  have hg_cont : Continuous g_k :=
    continuous_finsetProd Finset.univ fun i _ =>
      ((f i).smooth.continuous.comp (continuous_apply i)).norm.pow 2
  let K : Set (Fin r → Fin 3 → ℝ) := Set.pi Set.univ fun i : Fin r => tsupport (f i).amp
  have hK_cp : IsCompact K := isCompact_univ_pi fun i => (f i).compactSupport.isCompact
  have hg_supp : Function.support g_k ⊆ K := by
    intro k hk i _
    by_contra hnot
    have h0 : (f i).amp (k i) = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hk (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
  have hg_cs : HasCompactSupport g_k := HasCompactSupport.of_support_subset_isCompact hK_cp hg_supp
  have hg_int : Integrable g_k volume := hg_cont.integrable_of_hasCompactSupport hg_cs
  have hg_prod : Integrable (fun x : FockSectorDom ν r => g_k x.1) (fockSectorMeasure ν r) :=
    hg_int.comp_fst Measure.count
  refine hg_prod.mono' ((measurable_fockProdAmp ν r s f).norm.pow_const 2).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ⟨k, s'⟩ => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  dsimp [fockProdAmp, g_k]
  split_ifs
  · rw [norm_prod, Finset.prod_pow]
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.prod_nonneg fun i _ => sq_nonneg _

def symmFockMultiParticleVec (ν : ℕ) (η : ℂ) (hη : η = 1 ∨ η = -1)
    (r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket) : SymmFockHilbert ν η :=
  ⟨liftSectorToFock ν r (symmSector ν r η (fockProdAmp ν r s f))
      (measurable_symmSector η (measurable_fockProdAmp ν r s f))
      (memLp_symmSector η (memLp_fockProdAmp ν r s f)),
    liftSectorToFock_symmSector_mem hη (measurable_fockProdAmp ν r s f)
      (memLp_fockProdAmp ν r s f)⟩

lemma coe_symmFockMultiParticleVec (ν : ℕ) (η : ℂ) (hη : η = 1 ∨ η = -1)
    (r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket) :
    (symmFockMultiParticleVec ν η hη r s f : FockHilbert ν) =
      liftSectorToFock ν r (symmSector ν r η (fockProdAmp ν r s f))
        (measurable_symmSector η (measurable_fockProdAmp ν r s f))
        (memLp_symmSector η (memLp_fockProdAmp ν r s f)) := rfl

lemma symmFockVacuum_mem (ν : ℕ) (η : ℂ) :
    fockVacuum ν ∈ SymmFockSubmodule ν η := by
  unfold fockVacuum
  refine liftSectorToFock_mem_symmFockSubmodule measurable_const (memLp_const (1 : ℂ)) ?_
  intro σ _
  have hσ : σ = 1 := Subsingleton.elim σ 1
  subst hσ
  simp [permInversions_one]

def symmFockVacuum (ν : ℕ) (η : ℂ) : SymmFockHilbert ν η :=
  ⟨fockVacuum ν, symmFockVacuum_mem ν η⟩

lemma symmFockOneParticleVec_mem (ν : ℕ) (η : ℂ) (s : Fin ν) (f : SmoothWavepacket) :
    fockOneParticleVec ν s f ∈ SymmFockSubmodule ν η := by
  unfold fockOneParticleVec
  refine liftSectorToFock_mem_symmFockSubmodule
    (measurable_fockOneParticleFun ν s f) (memLp_fockOneParticleFun ν s f) ?_
  intro σ _
  have hσ : σ = 1 := by
    apply Equiv.ext
    intro i
    exact (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm
  subst hσ
  simp [fockSectorPermEquiv, permInversions_one]

def symmFockOneParticleVec (ν : ℕ) (η : ℂ) (s : Fin ν) (f : SmoothWavepacket) :
    SymmFockHilbert ν η :=
  ⟨fockOneParticleVec ν s f, symmFockOneParticleVec_mem ν η s f⟩

lemma symmFockMultiParticleVec_zero (ν : ℕ) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (s : Fin 0 → Fin ν) (f : Fin 0 → SmoothWavepacket) :
    symmFockMultiParticleVec ν η hη 0 s f = symmFockVacuum ν η := by
  apply Subtype.ext
  rw [coe_symmFockMultiParticleVec]
  unfold symmFockVacuum fockVacuum
  congr 1
  ext x
  have hs : x.2 = s := Subsingleton.elim x.2 s
  simp [symmSector, fockProdAmp, hs, permInversions_one]

lemma symmFockMultiParticleVec_one (ν : ℕ) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (s : Fin 1 → Fin ν) (f : Fin 1 → SmoothWavepacket) :
    symmFockMultiParticleVec ν η hη 1 s f = symmFockOneParticleVec ν η (s 0) (f 0) := by
  apply Subtype.ext
  rw [coe_symmFockMultiParticleVec]
  unfold symmFockOneParticleVec fockOneParticleVec
  congr 1
  ext ⟨k, s'⟩
  have hperm1 : ∀ σ : Equiv.Perm (Fin 1), σ = 1 := fun σ => by
    apply Equiv.ext
    intro i
    exact (Fin.eq_zero (σ i)).trans (Fin.eq_zero i).symm
  have hs_iff : s' = s ↔ s' 0 = s 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
  dsimp [symmSector]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))
    (fun σ _ hne => False.elim (hne (hperm1 σ)))
    (fun hnot => False.elim (hnot (Finset.mem_univ 1)))]
  simp only [permInversions_one, Nat.cast_one, Real.sqrt_one, inv_one, Complex.ofReal_one,
    pow_zero, one_mul, Equiv.Perm.coe_one, Function.comp_id, fockProdAmp, fockOneParticleFun,
    Fin.prod_univ_one]
  by_cases h0 : s' 0 = s 0
  · simp [hs_iff.mpr h0]
  · have hne : s' ≠ s := fun h => h0 (hs_iff.mp h)
    simp [hne, h0]

lemma fockMinkowskiTranslate_coeFn (m : ℝ) (ν : ℕ) (a : Fin 4 → ℝ) (x : FockHilbert ν) :
    (fockMinkowskiTranslate m a x : FockOmega ν → ℂ) =ᶠ[ae (fockMeasure ν)]
      fun z => fockMinkowskiPhase a (fockTotalMomentum m z) * (x : FockOmega ν → ℂ) z := by
  unfold fockMinkowskiTranslate
  exact fockMultCLM_coeFn _ _ zero_le_one _ x

lemma norm_fockMinkowskiTranslate_le (m : ℝ) (ν : ℕ) (a : Fin 4 → ℝ) (x : FockHilbert ν) :
    ‖fockMinkowskiTranslate m a x‖ ≤ ‖x‖ := by
  unfold fockMinkowskiTranslate
  simpa using norm_fockMultCLM_apply_le _ _ zero_le_one _ x

lemma fockMinkowskiTranslate_mem_symmFockSubmodule (m : ℝ) (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ)
    {Ψ : FockHilbert ν} (hΨ : Ψ ∈ SymmFockSubmodule ν η) :
    fockMinkowskiTranslate m a Ψ ∈ SymmFockSubmodule ν η := by
  rw [mem_symmFockSubmodule_iff]
  intro r σ
  have hΨ_eq := mem_symmFockSubmodule_iff.mp hΨ r σ
  have hΨ_ae :
      (fockSectorIndicatorCLM ν r (fockSectorPermCLM ν r σ Ψ) : FockOmega ν → ℂ)
        =ᶠ[ae (fockMeasure ν)]
      ((η ^ permInversions σ) • fockSectorIndicatorCLM ν r Ψ : FockHilbert ν) := by
    rw [hΨ_eq]
  rw [MeasureTheory.Lp.ext_iff]
  have hTΨ := fockMinkowskiTranslate_coeFn m ν a Ψ
  have hTΨ_comp :=
    (measurePreserving_fockOmegaSectorPermEquiv ν r σ).quasiMeasurePreserving.ae_eq_comp hTΨ
  have hL1 := fockSectorIndicatorCLM_coeFn ν r
    (fockSectorPermCLM ν r σ (fockMinkowskiTranslate m a Ψ))
  have hL2 := fockSectorPermCLM_coeFn ν r σ (fockMinkowskiTranslate m a Ψ)
  have hL_in1 := fockSectorIndicatorCLM_coeFn ν r (fockSectorPermCLM ν r σ Ψ)
  have hL_in2 := fockSectorPermCLM_coeFn ν r σ Ψ
  have hR1 := MeasureTheory.Lp.coeFn_smul (η ^ permInversions σ)
    (fockSectorIndicatorCLM ν r (fockMinkowskiTranslate m a Ψ))
  have hR2 := fockSectorIndicatorCLM_coeFn ν r (fockMinkowskiTranslate m a Ψ)
  have hR_in1 := MeasureTheory.Lp.coeFn_smul (η ^ permInversions σ)
    (fockSectorIndicatorCLM ν r Ψ)
  have hR_in2 := fockSectorIndicatorCLM_coeFn ν r Ψ
  filter_upwards [hΨ_ae, hTΨ, hTΨ_comp, hL1, hL2, hL_in1, hL_in2, hR1, hR2, hR_in1, hR_in2] with
    z hzΨ hzT hzTc hzL1 hzL2 hzLi1 hzLi2 hzR1 hzR2 hzRi1 hzRi2
  have hz_pt :
      fockSectorIndicatorFn ν r z * (Ψ : FockOmega ν → ℂ) (fockOmegaSectorPermEquiv ν r σ z) =
        η ^ permInversions σ * (fockSectorIndicatorFn ν r z * (Ψ : FockOmega ν → ℂ) z) := by
    have hA : fockSectorIndicatorFn ν r z *
        (Ψ : FockOmega ν → ℂ) (fockOmegaSectorPermEquiv ν r σ z) =
        (fockSectorIndicatorCLM ν r (fockSectorPermCLM ν r σ Ψ) : FockOmega ν → ℂ) z := by
      rw [hzLi1, hzLi2]
    have hB : η ^ permInversions σ * (fockSectorIndicatorFn ν r z * (Ψ : FockOmega ν → ℂ) z) =
        ((η ^ permInversions σ) • fockSectorIndicatorCLM ν r Ψ : FockHilbert ν) z := by
      rw [hzRi1, Pi.smul_apply, smul_eq_mul, hzRi2]
    rw [hA, hB, hzΨ]
  have hmom : fockSectorIndicatorFn ν r z *
      fockMinkowskiPhase a (fockTotalMomentum m (fockOmegaSectorPermEquiv ν r σ z)) =
      fockSectorIndicatorFn ν r z * fockMinkowskiPhase a (fockTotalMomentum m z) := by
    rcases z with ⟨r', x⟩
    by_cases hr : r' = r
    · subst hr
      simp only [fockSectorIndicatorFn, ↓reduceIte, one_mul, fockOmegaSectorPermEquiv_eq]
      rw [fockTotalMomentum_perm]
    · simp [fockSectorIndicatorFn, hr]
  have hzTc' : (fockMinkowskiTranslate m a Ψ : FockOmega ν → ℂ)
        (fockOmegaSectorPermEquiv ν r σ z) =
      fockMinkowskiPhase a (fockTotalMomentum m (fockOmegaSectorPermEquiv ν r σ z)) *
        (Ψ : FockOmega ν → ℂ) (fockOmegaSectorPermEquiv ν r σ z) := hzTc
  rw [hzL1, hzL2, hzTc', hzR1, Pi.smul_apply, smul_eq_mul, hzR2, hzT]
  calc fockSectorIndicatorFn ν r z *
        (fockMinkowskiPhase a (fockTotalMomentum m (fockOmegaSectorPermEquiv ν r σ z)) *
          (Ψ : FockOmega ν → ℂ) (fockOmegaSectorPermEquiv ν r σ z))
      = (fockSectorIndicatorFn ν r z *
          fockMinkowskiPhase a (fockTotalMomentum m (fockOmegaSectorPermEquiv ν r σ z))) *
          (Ψ : FockOmega ν → ℂ) (fockOmegaSectorPermEquiv ν r σ z) := by ring
    _ = fockMinkowskiPhase a (fockTotalMomentum m z) *
          (fockSectorIndicatorFn ν r z *
            (Ψ : FockOmega ν → ℂ) (fockOmegaSectorPermEquiv ν r σ z)) := by
        rw [hmom]; ring
    _ = fockMinkowskiPhase a (fockTotalMomentum m z) *
          (η ^ permInversions σ * (fockSectorIndicatorFn ν r z * (Ψ : FockOmega ν → ℂ) z)) := by
        rw [hz_pt]
    _ = η ^ permInversions σ *
          (fockSectorIndicatorFn ν r z *
            (fockMinkowskiPhase a (fockTotalMomentum m z) * (Ψ : FockOmega ν → ℂ) z)) := by
        ring

def symmFockMinkowskiTranslate (m : ℝ) (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ) :
    SymmFockHilbert ν η →L[ℂ] SymmFockHilbert ν η :=
  ((LinearMap.codRestrict (SymmFockSubmodule ν η)
      ((fockMinkowskiTranslate m a).toLinearMap.comp (SymmFockSubmodule ν η).subtype)
      (fun Ψ => fockMinkowskiTranslate_mem_symmFockSubmodule m ν η a Ψ.2)).mkContinuous 1
    (fun Ψ => by
      change ‖fockMinkowskiTranslate m a Ψ.1‖ ≤ 1 * ‖Ψ.1‖
      rw [one_mul]
      exact norm_fockMinkowskiTranslate_le m ν a Ψ.1))

@[simp]
lemma coe_symmFockMinkowskiTranslate (m : ℝ) (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ)
    (Ψ : SymmFockHilbert ν η) :
    (symmFockMinkowskiTranslate m ν η a Ψ : FockHilbert ν) =
      fockMinkowskiTranslate m a (Ψ : FockHilbert ν) := rfl

lemma symmFockMinkowskiTranslate_zero (m : ℝ) (ν : ℕ) (η : ℂ) :
    symmFockMinkowskiTranslate m ν η 0 = ContinuousLinearMap.id ℂ (SymmFockHilbert ν η) := by
  ext Ψ : 1
  apply Subtype.ext
  rw [coe_symmFockMinkowskiTranslate, ContinuousLinearMap.id_apply, Lp.ext_iff]
  have h1 := fockMinkowskiTranslate_coeFn m ν 0 Ψ.1
  filter_upwards [h1] with z hz
  have hph : fockMinkowskiPhase 0 (fockTotalMomentum m z) = 1 := by
    simp [fockMinkowskiPhase, minkowskiInner_explicit]
  change (fockMinkowskiTranslate m 0 Ψ.1 : FockOmega ν → ℂ) z = (Ψ.1 : FockOmega ν → ℂ) z
  rw [hz, hph, one_mul]

lemma symmFockMinkowskiTranslate_add (m : ℝ) (ν : ℕ) (η : ℂ) (a b : Fin 4 → ℝ) :
    symmFockMinkowskiTranslate m ν η (a + b) =
      (symmFockMinkowskiTranslate m ν η a).comp (symmFockMinkowskiTranslate m ν η b) := by
  ext Ψ : 1
  apply Subtype.ext
  rw [ContinuousLinearMap.comp_apply, coe_symmFockMinkowskiTranslate,
    coe_symmFockMinkowskiTranslate, coe_symmFockMinkowskiTranslate, Lp.ext_iff]
  have hab := fockMinkowskiTranslate_coeFn m ν (a + b) Ψ.1
  have hb := fockMinkowskiTranslate_coeFn m ν b Ψ.1
  have ha := fockMinkowskiTranslate_coeFn m ν a (fockMinkowskiTranslate m b Ψ.1)
  filter_upwards [hab, hb, ha] with z hz1 hz2 hz3
  have hph : fockMinkowskiPhase (a + b) (fockTotalMomentum m z) =
      fockMinkowskiPhase a (fockTotalMomentum m z) *
        fockMinkowskiPhase b (fockTotalMomentum m z) := by
    simp only [fockMinkowskiPhase, ← Complex.exp_add]
    congr 1
    have hmink : minkowskiInner (fockTotalMomentum m z) (a + b) =
        minkowskiInner (fockTotalMomentum m z) a +
          minkowskiInner (fockTotalMomentum m z) b := by
      simp only [minkowskiInner_explicit, Pi.add_apply]
      ring
    rw [hmink, Complex.ofReal_add]
    ring
  change (fockMinkowskiTranslate m (a + b) Ψ.1 : FockOmega ν → ℂ) z =
    (fockMinkowskiTranslate m a (fockMinkowskiTranslate m b Ψ.1) : FockOmega ν → ℂ) z
  rw [hz1, hz3, hz2, hph, mul_assoc]

lemma norm_symmFockMinkowskiTranslate (m : ℝ) (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ)
    (Ψ : SymmFockHilbert ν η) :
    ‖symmFockMinkowskiTranslate m ν η a Ψ‖ = ‖Ψ‖ := by
  have h1 : ‖symmFockMinkowskiTranslate m ν η a Ψ‖ ≤ ‖Ψ‖ := by
    change ‖fockMinkowskiTranslate m a Ψ.1‖ ≤ ‖Ψ.1‖
    exact norm_fockMinkowskiTranslate_le m ν a Ψ.1
  have h2 : ‖Ψ‖ ≤ ‖symmFockMinkowskiTranslate m ν η a Ψ‖ := by
    have hid : symmFockMinkowskiTranslate m ν η (-a)
        (symmFockMinkowskiTranslate m ν η a Ψ) = Ψ := by
      have hcomp : symmFockMinkowskiTranslate m ν η (-a + a) Ψ = Ψ := by
        rw [neg_add_cancel, symmFockMinkowskiTranslate_zero, ContinuousLinearMap.id_apply]
      rw [← ContinuousLinearMap.comp_apply, ← symmFockMinkowskiTranslate_add]
      exact hcomp
    calc ‖Ψ‖ = ‖symmFockMinkowskiTranslate m ν η (-a)
          (symmFockMinkowskiTranslate m ν η a Ψ)‖ := by rw [hid]
      _ ≤ ‖symmFockMinkowskiTranslate m ν η a Ψ‖ := by
          change ‖fockMinkowskiTranslate m (-a) (symmFockMinkowskiTranslate m ν η a Ψ).1‖ ≤
            ‖(symmFockMinkowskiTranslate m ν η a Ψ).1‖
          exact norm_fockMinkowskiTranslate_le m ν (-a) _
  exact le_antisymm h1 h2

lemma inner_symmFockMinkowskiTranslate (m : ℝ) (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ)
    (Ψ Φ : SymmFockHilbert ν η) :
    ⟪symmFockMinkowskiTranslate m ν η a Ψ, symmFockMinkowskiTranslate m ν η a Φ⟫_ℂ = ⟪Ψ, Φ⟫_ℂ := by
  let U : SymmFockHilbert ν η →ₗᵢ[ℂ] SymmFockHilbert ν η :=
    ⟨(symmFockMinkowskiTranslate m ν η a).toLinearMap, norm_symmFockMinkowskiTranslate m ν η a⟩
  exact U.inner_map_map Ψ Φ

lemma inner_symmFockMinkowskiTranslate_neg_left (m : ℝ) (ν : ℕ) (η : ℂ) (a : Fin 4 → ℝ)
    (Ψ Φ : SymmFockHilbert ν η) :
    ⟪symmFockMinkowskiTranslate m ν η (-a) Ψ, Φ⟫_ℂ =
      ⟪Ψ, symmFockMinkowskiTranslate m ν η a Φ⟫_ℂ := by
  rw [← inner_symmFockMinkowskiTranslate m ν η a (symmFockMinkowskiTranslate m ν η (-a) Ψ) Φ]
  have hid : symmFockMinkowskiTranslate m ν η a
      (symmFockMinkowskiTranslate m ν η (-a) Ψ) = Ψ := by
    rw [← ContinuousLinearMap.comp_apply, ← symmFockMinkowskiTranslate_add, add_neg_cancel,
      symmFockMinkowskiTranslate_zero, ContinuousLinearMap.id_apply]
  rw [hid]

lemma symmFockMinkowskiTranslate_multiParticleVec {m : ℝ} (hm : 0 < m)
    (ν : ℕ) {η : ℂ} (hη : η = 1 ∨ η = -1) (a : Fin 4 → ℝ)
    (r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket) :
    symmFockMinkowskiTranslate m ν η a (symmFockMultiParticleVec ν η hη r s f) =
      symmFockMultiParticleVec ν η hη r s (fun i => translateWavepacket m hm a (f i)) := by
  apply Subtype.ext
  rw [coe_symmFockMinkowskiTranslate, Lp.ext_iff]
  let F := symmSector ν r η (fockProdAmp ν r s f)
  let G := symmSector ν r η (fockProdAmp ν r s (fun i => translateWavepacket m hm a (f i)))
  have h1 := fockMinkowskiTranslate_coeFn m ν a (symmFockMultiParticleVec ν η hη r s f).1
  have h2 := liftSectorToFock_coeFn (measurable_symmSector η (measurable_fockProdAmp ν r s f))
    (memLp_symmSector η (memLp_fockProdAmp ν r s f))
  have h3 := liftSectorToFock_coeFn
    (measurable_symmSector η (measurable_fockProdAmp ν r s
      (fun i => translateWavepacket m hm a (f i))))
    (memLp_symmSector η (memLp_fockProdAmp ν r s
      (fun i => translateWavepacket m hm a (f i))))
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  rw [hz1, coe_symmFockMultiParticleVec, coe_symmFockMultiParticleVec, hz2, hz3]
  rcases z with ⟨r', x⟩
  by_cases hr : r' = r
  · subst hr
    simp only [sectorToOmega_sigmaMk_eq]
    dsimp [F, G, symmSector]
    rw [← mul_assoc, mul_comm (fockMinkowskiPhase a (fockTotalMomentum m ⟨r', x⟩)), mul_assoc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    have hmom : fockTotalMomentum m ⟨r', x⟩ =
        fockTotalMomentum m ⟨r', (x.1 ∘ π, x.2 ∘ π)⟩ :=
      (fockTotalMomentum_perm m π x).symm
    have hamp : fockProdAmp ν r' s (fun i => translateWavepacket m hm a (f i))
          (x.1 ∘ π, x.2 ∘ π) =
        fockMinkowskiPhase a (fockTotalMomentum m ⟨r', (x.1 ∘ π, x.2 ∘ π)⟩) *
          fockProdAmp ν r' s f (x.1 ∘ π, x.2 ∘ π) := by
      rcases x with ⟨k, s'⟩
      simp only [fockProdAmp, translateWavepacket_apply]
      split_ifs with hs
      · rw [Finset.prod_mul_distrib]
        congr 1
        unfold fockMinkowskiPhase fockTotalMomentum
        have h_mink : minkowskiInner (∑ i : Fin r', massShellVec m ((k ∘ π) i)) a =
            ∑ i : Fin r', minkowskiInner (massShellVec m ((k ∘ π) i)) a := by
          simp only [minkowskiInner_explicit, Finset.sum_apply, Finset.sum_mul]
          simp_rw [← Finset.sum_sub_distrib]
        rw [h_mink, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
      · simp
    rw [hmom, hamp]
    ring
  · simp [sectorToOmega_sigmaMk_ne ν hr]

theorem inner_symmFockMultiParticleVec_eq (ν : ℕ) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (r : ℕ) (s₁ : Fin r → Fin ν) (f : Fin r → SmoothWavepacket)
    (s₂ : Fin r → Fin ν) (g : Fin r → SmoothWavepacket) :
    ⟪symmFockMultiParticleVec ν η hη r s₁ f, symmFockMultiParticleVec ν η hη r s₂ g⟫_ℂ =
      ∑ σ : Equiv.Perm (Fin r), η ^ permInversions σ *
        ∏ i : Fin r,
          ⟪fockOneParticleVec ν (s₁ i) (f i),
            fockOneParticleVec ν (s₂ (σ.symm i)) (g (σ.symm i))⟫_ℂ := by
  change ⟪(symmFockMultiParticleVec ν η hη r s₁ f : FockHilbert ν),
    (symmFockMultiParticleVec ν η hη r s₂ g : FockHilbert ν)⟫_ℂ = _
  rw [coe_symmFockMultiParticleVec, coe_symmFockMultiParticleVec, inner_liftSectorToFock_eq,
    inner_symmSector_eq hη (memLp_fockProdAmp ν r s₁ f) (memLp_fockProdAmp ν r s₂ g)]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h_inv_symm : (Equiv.inv (Equiv.Perm (Fin r)) σ).symm = σ := rfl
  have h_inv_perm : permInversions (Equiv.inv (Equiv.Perm (Fin r)) σ) = permInversions σ :=
    permInversions_symm σ
  change η ^ permInversions (Equiv.inv (Equiv.Perm (Fin r)) σ) *
      (∫ x : FockSectorDom ν r, star (fockProdAmp ν r s₁ f x) *
        fockProdAmp ν r s₂ g
          (x.1 ∘ (Equiv.inv (Equiv.Perm (Fin r)) σ).symm,
            x.2 ∘ (Equiv.inv (Equiv.Perm (Fin r)) σ).symm)
        ∂(fockSectorMeasure ν r)) = _
  rw [h_inv_symm, h_inv_perm]
  congr 1
  have h1 := memLp_fockProdAmp ν r s₁ f
  have h2 := (memLp_fockProdAmp ν r s₂ g).comp_measurePreserving
    (measurePreserving_fockSectorPermEquiv ν r σ)
  have h_prod_int : Integrable
      (fun x : FockSectorDom ν r =>
        star (fockProdAmp ν r s₁ f x) * fockProdAmp ν r s₂ g (x.1 ∘ σ, x.2 ∘ σ))
      (fockSectorMeasure ν r) := by
    have hi := L2.integrable_inner (𝕜 := ℂ) (h1.toLp _) (h2.toLp _)
    refine hi.congr ?_
    filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply, hx1, hx2]
    simp [fockSectorPermEquiv, mul_comm]
  rw [integral_fockSectorMeasure_complex h_prod_int, Finset.sum_eq_single s₁]
  · have hs_iff : s₁ ∘ σ = s₂ ↔ ∀ i : Fin r, s₁ i = s₂ (σ.symm i) := by
      constructor
      · intro h i
        calc s₁ i = (s₁ ∘ σ) (σ.symm i) := by simp
          _ = s₂ (σ.symm i) := congrFun h (σ.symm i)
      · intro h
        funext i
        calc (s₁ ∘ σ) i = s₁ (σ i) := rfl
          _ = s₂ (σ.symm (σ i)) := h (σ i)
          _ = s₂ i := by simp
    by_cases hs : s₁ ∘ σ = s₂
    · have hs' := hs_iff.mp hs
      have h_fn : (fun k : Fin r → Fin 3 → ℝ =>
          star (fockProdAmp ν r s₁ f (k, s₁)) * fockProdAmp ν r s₂ g (k ∘ σ, s₁ ∘ σ)) =
          fun k : Fin r → Fin 3 → ℝ =>
            ∏ i : Fin r, star ((f i).amp (k i)) * (g (σ.symm i)).amp (k i) := by
        ext k
        simp only [fockProdAmp, ↓reduceIte, hs, star_prod, Function.comp_apply]
        rw [← Equiv.prod_comp σ.symm (fun j => (g j).amp (k (σ j))), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp
      rw [h_fn, integral_fintype_prod_volume_eq_prod
        (fun i (p : Fin 3 → ℝ) => star ((f i).amp p) * (g (σ.symm i)).amp p)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [inner_fockOneParticleVec_eq, ite_eq_left (hs' i)]
    · have h_not_all : ¬ ∀ i : Fin r, s₁ i = s₂ (σ.symm i) := fun h => hs (hs_iff.mpr h)
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin r, s₁ i ≠ s₂ (σ.symm i) := by
        by_contra hnone
        exact h_not_all fun i => by
          by_contra hne
          exact hnone ⟨i, hne⟩
      have h_z : (fun k : Fin r → Fin 3 → ℝ =>
          star (fockProdAmp ν r s₁ f (k, s₁)) * fockProdAmp ν r s₂ g (k ∘ σ, s₁ ∘ σ)) =
          fun _ => 0 := by
        ext k
        simp [fockProdAmp, hs]
      rw [h_z, integral_zero]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [inner_fockOneParticleVec_eq, ite_eq_right hi₀]
  · intro s' _ hne
    have h_z : (fun k : Fin r → Fin 3 → ℝ =>
        star (fockProdAmp ν r s₁ f (k, s')) * fockProdAmp ν r s₂ g (k ∘ σ, s' ∘ σ)) =
        fun _ => 0 := by
      ext k
      simp [fockProdAmp, hne]
    rw [h_z, integral_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ s₁))

theorem inner_symmFockMultiParticleVec_ne (ν : ℕ) {η : ℂ} (hη : η = 1 ∨ η = -1)
    {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂)
    (s₁ : Fin r₁ → Fin ν) (f : Fin r₁ → SmoothWavepacket)
    (s₂ : Fin r₂ → Fin ν) (g : Fin r₂ → SmoothWavepacket) :
    ⟪symmFockMultiParticleVec ν η hη r₁ s₁ f, symmFockMultiParticleVec ν η hη r₂ s₂ g⟫_ℂ = 0 := by
  change ⟪(symmFockMultiParticleVec ν η hη r₁ s₁ f : FockHilbert ν),
    (symmFockMultiParticleVec ν η hη r₂ s₂ g : FockHilbert ν)⟫_ℂ = 0
  rw [coe_symmFockMultiParticleVec, coe_symmFockMultiParticleVec]
  exact inner_liftSectorToFock_ne hne _ _ _ _

lemma measure_fockMomentumDiag_eq_zero (r : ℕ) :
    (volume : Measure (Fin r → Fin 3 → ℝ))
      { k : Fin r → Fin 3 → ℝ | ¬ Function.Injective k } = 0 := by
  let K_pair : Fin r × Fin r → Submodule ℝ (Fin r → Fin 3 → ℝ) := fun ij =>
    LinearMap.ker
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin 3 → ℝ) ij.1 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => Fin 3 → ℝ) ij.2).toLinearMap)
  have h_sub : { k : Fin r → Fin 3 → ℝ | ¬ Function.Injective k } ⊆
      ⋃ ij ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 ≠ p.2),
        (K_pair ij : Set (Fin r → Fin 3 → ℝ)) := by
    intro k hk
    have h_not : ¬ ∀ i j : Fin r, k i = k j → i = j := hk
    obtain ⟨i, hi⟩ : ∃ i : Fin r, ¬ ∀ j : Fin r, k i = k j → i = j := by
      by_contra hnone
      exact h_not fun i j hij => by
        by_contra hne
        exact hnone ⟨i, fun h => hne (h j hij)⟩
    obtain ⟨j, hij_eq, hij_ne⟩ : ∃ j : Fin r, k i = k j ∧ i ≠ j := by
      by_contra hnone
      exact hi fun j h => by
        by_contra hne
        exact hnone ⟨j, h, hne⟩
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij_ne⟩) ?_
    change k i - k j = 0
    exact sub_eq_zero.mpr hij_eq
  refine measure_mono_null h_sub ?_
  refine (measure_biUnion_null_iff (Set.to_countable _)).mpr fun ij hij => ?_
  have hij_ne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
  have hne_top : K_pair ij ≠ ⊤ := by
    intro htop
    let v : Fin r → Fin 3 → ℝ := Function.update 0 ij.1 (fun _ => 1)
    have hv_mem : v ∈ K_pair ij := htop.symm ▸ Submodule.mem_top
    have hv_eq : v ij.1 = v ij.2 := sub_eq_zero.mp hv_mem
    have hv1 : v ij.1 = fun _ => 1 := Function.update_self _ _ _
    have hv2 : v ij.2 = 0 := Function.update_of_ne hij_ne.symm _ _
    rw [hv1, hv2] at hv_eq
    have h10 : (1 : ℝ) = 0 := congrFun hv_eq 0
    exact one_ne_zero h10
  exact Measure.addHaar_submodule volume (K_pair ij) hne_top

def bump1D (x₀ δ : ℝ) (hδ : 0 < δ) : ContDiffBump x₀ where
  rIn := δ / 2
  rOut := δ
  rIn_pos := half_pos hδ
  rIn_lt_rOut := half_lt_self hδ

def bump1DFn (x₀ δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  (bump1D x₀ δ hδ).normed volume

lemma contDiff_bump1DFn (x₀ δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (bump1DFn x₀ δ hδ) :=
  (bump1D x₀ δ hδ).contDiff_normed

lemma nonneg_bump1DFn (x₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ bump1DFn x₀ δ hδ t :=
  (bump1D x₀ δ hδ).nonneg_normed t

lemma integral_bump1DFn (x₀ δ : ℝ) (hδ : 0 < δ) :
    ∫ t : ℝ, bump1DFn x₀ δ hδ t ∂volume = 1 :=
  (bump1D x₀ δ hδ).integral_normed

lemma tsupport_bump1DFn (x₀ δ : ℝ) (hδ : 0 < δ) :
    tsupport (bump1DFn x₀ δ hδ) = Metric.closedBall x₀ δ :=
  (bump1D x₀ δ hδ).tsupport_normed_eq

lemma support_bump1DFn_subset (x₀ δ : ℝ) (hδ : 0 < δ) :
    Function.support (bump1DFn x₀ δ hδ) ⊆ Metric.closedBall x₀ δ := by
  rw [← tsupport_bump1DFn x₀ δ hδ]
  exact subset_closure

lemma bump1DFn_le (x₀ δ : ℝ) (hδ : 0 < δ) (t : ℝ) :
    bump1DFn x₀ δ hδ t ≤ 1 / δ := by
  have h1 := (bump1D x₀ δ hδ).normed_le_div_measure_closedBall_rIn volume t
  change (bump1D x₀ δ hδ).normed volume t ≤ 1 / volume.real (Metric.closedBall x₀ (δ / 2)) at h1
  have h2 : (volume : Measure ℝ).real (Metric.closedBall x₀ (δ / 2)) = δ := by
    rw [Measure.real, Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)]
    ring
  change (bump1D x₀ δ hδ).normed volume t ≤ _
  rwa [h2] at h1

def bump3DFn (p₀ : Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ) (p : Fin 3 → ℝ) : ℝ :=
  ∏ μ : Fin 3, bump1DFn (p₀ μ) δ hδ (p μ)

lemma contDiff_bump3DFn (p₀ : Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (bump3DFn p₀ δ hδ) := by
  have h_eq : bump3DFn p₀ δ hδ = fun p =>
      bump1DFn (p₀ 0) δ hδ (p 0) * bump1DFn (p₀ 1) δ hδ (p 1) * bump1DFn (p₀ 2) δ hδ (p 2) := by
    ext p
    simp [bump3DFn, Fin.prod_univ_three, mul_assoc]
  rw [h_eq]
  have hf : ∀ μ : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => bump1DFn (p₀ μ) δ hδ (p μ)) :=
    fun μ => (contDiff_bump1DFn (p₀ μ) δ hδ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) μ).contDiff
  exact ((hf 0).mul (hf 1)).mul (hf 2)

lemma nonneg_bump3DFn (p₀ : Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ) (p : Fin 3 → ℝ) :
    0 ≤ bump3DFn p₀ δ hδ p :=
  Finset.prod_nonneg fun μ _ => nonneg_bump1DFn (p₀ μ) δ hδ (p μ)

lemma tsupport_bump3DFn_subset (p₀ : Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    tsupport (bump3DFn p₀ δ hδ) ⊆ Metric.closedBall p₀ δ := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro p hp
  rw [Function.mem_support] at hp
  by_contra hnot
  rw [closedBall_pi p₀ hδ.le, Set.mem_pi] at hnot
  have hex : ∃ μ : Fin 3, p μ ∉ Metric.closedBall (p₀ μ) δ := by
    by_contra h_all
    exact hnot fun μ _ => by
      by_contra h_out
      exact h_all ⟨μ, h_out⟩
  obtain ⟨μ, hμ⟩ := hex
  have h0 : bump1DFn (p₀ μ) δ hδ (p μ) = 0 := by
    by_contra hnz
    exact hμ (support_bump1DFn_subset (p₀ μ) δ hδ (Function.mem_support.mpr hnz))
  exact hp (Finset.prod_eq_zero (Finset.mem_univ μ) h0)

lemma hasCompactSupport_bump3DFn (p₀ : Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (bump3DFn p₀ δ hδ) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall p₀ δ) (isClosed_tsupport _)
    (tsupport_bump3DFn_subset p₀ δ hδ)

lemma integral_bump3DFn (p₀ : Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∫ p : Fin 3 → ℝ, bump3DFn p₀ δ hδ p ∂volume = 1 := by
  unfold bump3DFn
  rw [integral_fintype_prod_volume_eq_prod fun μ (t : ℝ) => bump1DFn (p₀ μ) δ hδ t]
  refine Finset.prod_eq_one fun μ _ => integral_bump1DFn (p₀ μ) δ hδ

lemma bump3DFn_le (p₀ : Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ) (p : Fin 3 → ℝ) :
    bump3DFn p₀ δ hδ p ≤ (1 / δ) ^ 3 := by
  unfold bump3DFn
  calc ∏ μ : Fin 3, bump1DFn (p₀ μ) δ hδ (p μ)
      ≤ ∏ _μ : Fin 3, (1 / δ) :=
        Finset.prod_le_prod₀ (fun μ _ => nonneg_bump1DFn (p₀ μ) δ hδ (p μ))
          (fun μ _ => bump1DFn_le (p₀ μ) δ hδ (p μ))
    _ = (1 / δ) ^ 3 := by simp [Finset.prod_const]

def bump3DWavepacket (p₀ : Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ) : SmoothWavepacket where
  amp p := (bump3DFn p₀ δ hδ p : ℂ)
  smooth := Complex.ofRealCLM.contDiff.comp (contDiff_bump3DFn p₀ δ hδ)
  compactSupport := (hasCompactSupport_bump3DFn p₀ δ hδ).comp_left Complex.ofReal_zero

lemma tsupport_bump3DWavepacket_subset (p₀ : Fin 3 → ℝ) (δ : ℝ) (hδ : 0 < δ) :
    tsupport (bump3DWavepacket p₀ δ hδ).amp ⊆ Metric.closedBall p₀ δ := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro p hp
  rw [Function.mem_support] at hp
  have hp' : bump3DFn p₀ δ hδ p ≠ 0 := fun h => hp (by simp [bump3DWavepacket, h])
  exact tsupport_bump3DFn_subset p₀ δ hδ (subset_closure (Function.mem_support.mpr hp'))

lemma memLp_sector_spin_slice {ν : ℕ} (Ψ : FockHilbert ν) (r : ℕ) (s : Fin r → Fin ν) :
    MemLp (fun k : Fin r → Fin 3 → ℝ => (Ψ : FockOmega ν → ℂ) ⟨r, (k, s)⟩) 2 volume := by
  have hΨ_sec : MemLp (fun x : FockSectorDom ν r => (Ψ : FockOmega ν → ℂ) ⟨r, x⟩) 2
      (fockSectorMeasure ν r) := by
    have h_mono := (MeasureTheory.Lp.memLp Ψ).mono_measure (Measure.le_sum
      (fun r' => (fockSectorMeasure ν r').map (Sigma.mk r')) r)
    exact (memLp_map_measure_iff h_mono.aestronglyMeasurable
      (measurable_fockSigmaMk ν r).aemeasurable).mp h_mono
  have hΨ_meas : Measurable (Ψ : FockOmega ν → ℂ) :=
    (MeasureTheory.Lp.stronglyMeasurable Ψ).measurable
  have hk_meas : Measurable (fun k : Fin r → Fin 3 → ℝ => (Ψ : FockOmega ν → ℂ) ⟨r, (k, s)⟩) :=
    (hΨ_meas.comp (measurable_fockSigmaMk ν r)).comp (measurable_id.prodMk measurable_const)
  dsimp only [MemLp]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hk_meas.aestronglyMeasurable]
  have h2 : ENNReal.toReal 2 = 2 := by norm_num
  rw [h2]
  have h_le :
      (∫⁻ k : Fin r → Fin 3 → ℝ, (‖(Ψ : FockOmega ν → ℂ) ⟨r, (k, s)⟩‖ₑ) ^ (2 : ℝ) ∂volume) ≤
      ∫⁻ x : FockSectorDom ν r, (‖(Ψ : FockOmega ν → ℂ) ⟨r, x⟩‖ₑ) ^ (2 : ℝ)
        ∂(fockSectorMeasure ν r) := by
    unfold fockSectorMeasure
    have hx_meas : Measurable (fun x : FockSectorDom ν r =>
        (‖(Ψ : FockOmega ν → ℂ) ⟨r, x⟩‖ₑ) ^ (2 : ℝ)) :=
      ((hΨ_meas.comp (measurable_fockSigmaMk ν r)).eNorm).pow_const (2 : ℝ)
    rw [lintegral_prod_symm _ hx_meas.aemeasurable, lintegral_count]
    exact le_tsum (fun s' : Fin r → Fin ν =>
      ∫⁻ k : Fin r → Fin 3 → ℝ, (‖(Ψ : FockOmega ν → ℂ) ⟨r, (k, s')⟩‖ₑ) ^ (2 : ℝ) ∂volume) s
  have h_lt := hΨ_sec.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hΨ_sec.aestronglyMeasurable, h2] at h_lt
  have h_int_lt :
      (∫⁻ x : FockSectorDom ν r, (‖(Ψ : FockOmega ν → ℂ) ⟨r, x⟩‖ₑ) ^ (2 : ℝ)
        ∂(fockSectorMeasure ν r)) < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp (by simpa using h_lt)
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lt_of_le_of_lt h_le h_int_lt).ne

lemma inner_symmFockMultiParticleVec_coe_eq {ν : ℕ} {η : ℂ} (hη : η = 1 ∨ η = -1)
    {Ψ : FockHilbert ν} (hΨ : Ψ ∈ SymmFockSubmodule ν η)
    (r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket) :
    ⟪Ψ, (symmFockMultiParticleVec ν η hη r s f : FockHilbert ν)⟫_ℂ =
      ((r.factorial : ℝ).sqrt : ℂ) *
        ∫ k : Fin r → Fin 3 → ℝ,
          star ((Ψ : FockOmega ν → ℂ) ⟨r, (k, s)⟩) * ∏ i : Fin r, (f i).amp (k i) ∂volume := by
  let g := symmSector ν r η (fockProdAmp ν r s f)
  have hg_meas := measurable_symmSector η (measurable_fockProdAmp ν r s f)
  have hg_mem := memLp_symmSector η (memLp_fockProdAmp ν r s f)
  rw [coe_symmFockMultiParticleVec]
  change ⟪Ψ, liftSectorToFock ν r g hg_meas hg_mem⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  have h_inner_int : Integrable
      (fun z : FockOmega ν =>
        ⟪(Ψ : FockOmega ν → ℂ) z, (liftSectorToFock ν r g hg_meas hg_mem : FockOmega ν → ℂ) z⟫_ℂ)
      (fockMeasure ν) :=
    MeasureTheory.L2.integrable_inner (𝕜 := ℂ) Ψ (liftSectorToFock ν r g hg_meas hg_mem)
  have h_g_coe := liftSectorToFock_coeFn hg_meas hg_mem
  have h_ae :
      (fun z : FockOmega ν =>
        ⟪(Ψ : FockOmega ν → ℂ) z, (liftSectorToFock ν r g hg_meas hg_mem : FockOmega ν → ℂ) z⟫_ℂ)
        =ᶠ[ae (fockMeasure ν)]
      fun z : FockOmega ν => star ((Ψ : FockOmega ν → ℂ) z) * sectorToOmega ν r g z := by
    filter_upwards [h_g_coe] with z hz
    rw [hz, RCLike.inner_apply, mul_comm]
    rfl
  rw [integral_congr_ae h_ae]
  have hF_int : Integrable (fun z : FockOmega ν =>
      star ((Ψ : FockOmega ν → ℂ) z) * sectorToOmega ν r g z) (fockMeasure ν) :=
    h_inner_int.congr h_ae
  have h_meas_z : Measurable (fun z : FockOmega ν =>
      star ((Ψ : FockOmega ν → ℂ) z) * sectorToOmega ν r g z) :=
    (continuous_star.measurable.comp (MeasureTheory.Lp.stronglyMeasurable Ψ).measurable).mul
      (measurable_sectorToOmega hg_meas)
  have h_sec_eq :
      (∫ z : FockOmega ν, star ((Ψ : FockOmega ν → ℂ) z) * sectorToOmega ν r g z ∂(fockMeasure ν)) =
      ∫ x : FockSectorDom ν r, star ((Ψ : FockOmega ν → ℂ) ⟨r, x⟩) * g x
        ∂(fockSectorMeasure ν r) := by
    let F_z : FockOmega ν → ℂ := fun z => star ((Ψ : FockOmega ν → ℂ) z) * sectorToOmega ν r g z
    have hF_z_int : Integrable F_z (fockMeasure ν) := hF_int
    change ∫ z : FockOmega ν, F_z z ∂(fockMeasure ν) = _
    unfold fockMeasure
    rw [integral_sum_measure hF_z_int, tsum_eq_single r]
    · rw [integral_map (measurable_fockSigmaMk ν r).aemeasurable h_meas_z.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp [F_z]
      rw [sectorToOmega_sigmaMk_eq]
      rfl
    · intro r' hne
      rw [integral_map (measurable_fockSigmaMk ν r').aemeasurable h_meas_z.aestronglyMeasurable]
      have hz : (fun x : FockSectorDom ν r' => F_z ⟨r', x⟩) = fun _ => 0 := by
        ext x
        dsimp [F_z]
        simp [sectorToOmega, hne]
      rw [hz, integral_zero]
  rw [h_sec_eq]
  have hΨ_sec : MemLp (fun x : FockSectorDom ν r => (Ψ : FockOmega ν → ℂ) ⟨r, x⟩) 2
      (fockSectorMeasure ν r) := by
    have h_mono := (MeasureTheory.Lp.memLp Ψ).mono_measure (Measure.le_sum
      (fun r' => (fockSectorMeasure ν r').map (Sigma.mk r')) r)
    exact (memLp_map_measure_iff h_mono.aestronglyMeasurable
      (measurable_fockSigmaMk ν r).aemeasurable).mp h_mono
  have h_prod_int : ∀ π : Equiv.Perm (Fin r),
      Integrable (fun x : FockSectorDom ν r =>
        η ^ permInversions π *
          (star ((Ψ : FockOmega ν → ℂ) ⟨r, x⟩) *
            fockProdAmp ν r s f (fockSectorPermEquiv ν r π x)))
        (fockSectorMeasure ν r) := fun π => by
    have hfp := (memLp_fockProdAmp ν r s f).comp_measurePreserving
      (measurePreserving_fockSectorPermEquiv ν r π)
    have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hΨ_sec.toLp _) (hfp.toLp _)
    refine (hi.const_mul (η ^ permInversions π)).congr ?_
    filter_upwards [hΨ_sec.coeFn_toLp, hfp.coeFn_toLp] with x hx1 hx2
    rw [RCLike.inner_apply, hx1, hx2]
    simp [mul_comm]
  have h_expand :
      (fun x : FockSectorDom ν r => star ((Ψ : FockOmega ν → ℂ) ⟨r, x⟩) * g x) =
      fun x => (((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) *
        ∑ π : Equiv.Perm (Fin r), η ^ permInversions π *
          (star ((Ψ : FockOmega ν → ℂ) ⟨r, x⟩) *
            fockProdAmp ν r s f (fockSectorPermEquiv ν r π x)) := by
    ext x
    dsimp [g, symmSector]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    ring
  rw [h_expand, integral_const_mul, integral_finsetSum Finset.univ fun π _ => h_prod_int π]
  have h_each : ∀ π : Equiv.Perm (Fin r),
      (∫ x : FockSectorDom ν r, η ^ permInversions π *
        (star ((Ψ : FockOmega ν → ℂ) ⟨r, x⟩) *
          fockProdAmp ν r s f (fockSectorPermEquiv ν r π x)) ∂(fockSectorMeasure ν r)) =
      ∫ y : FockSectorDom ν r, star ((Ψ : FockOmega ν → ℂ) ⟨r, y⟩) * fockProdAmp ν r s f y
        ∂(fockSectorMeasure ν r) := fun π => by
    have mp := measurePreserving_fockSectorPermEquiv ν r π.symm
    have h_comp :
        (∫ x : FockSectorDom ν r, η ^ permInversions π *
          (star ((Ψ : FockOmega ν → ℂ) ⟨r, x⟩) *
            fockProdAmp ν r s f (fockSectorPermEquiv ν r π x)) ∂(fockSectorMeasure ν r)) =
        ∫ y : FockSectorDom ν r, η ^ permInversions π *
          (star ((Ψ : FockOmega ν → ℂ) ⟨r, fockSectorPermEquiv ν r π.symm y⟩) *
            fockProdAmp ν r s f
              (fockSectorPermEquiv ν r π (fockSectorPermEquiv ν r π.symm y)))
          ∂(fockSectorMeasure ν r) :=
      (mp.integral_comp' _).symm
    rw [h_comp]
    refine integral_congr_ae ?_
    filter_upwards [symmFockSubmodule_ae_sector hΨ r π.symm] with y hy
    have hcancel : fockSectorPermEquiv ν r π (fockSectorPermEquiv ν r π.symm y) = y := by
      rcases y with ⟨k, sy⟩
      apply Prod.ext <;> ext a <;> simp [fockSectorPermEquiv]
    rw [hy, hcancel, star_mul', star_eta_pow hη, permInversions_symm π]
    have hp2 : η ^ permInversions π * η ^ permInversions π = 1 := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul, eta_sq_eq_one hη, one_pow]
    calc η ^ permInversions π *
          (η ^ permInversions π * star ((Ψ : FockOmega ν → ℂ) ⟨r, y⟩) *
            fockProdAmp ν r s f y)
        = (η ^ permInversions π * η ^ permInversions π) *
            (star ((Ψ : FockOmega ν → ℂ) ⟨r, y⟩) * fockProdAmp ν r s f y) := by ring
      _ = star ((Ψ : FockOmega ν → ℂ) ⟨r, y⟩) * fockProdAmp ν r s f y := by
          rw [hp2, one_mul]
  simp_rw [h_each, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have h_sqrt_eq : (((r.factorial : ℝ).sqrt⁻¹ : ℝ) : ℂ) * (r.factorial : ℂ) =
      ((r.factorial : ℝ).sqrt : ℂ) := by
    have hpos : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos r)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_ne_zero'.mpr hpos), Real.mul_self_sqrt hpos.le]
  rw [← mul_assoc, h_sqrt_eq]
  congr 1
  have h_y_int : Integrable
      (fun y : FockSectorDom ν r => star ((Ψ : FockOmega ν → ℂ) ⟨r, y⟩) * fockProdAmp ν r s f y)
      (fockSectorMeasure ν r) := by
    have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (hΨ_sec.toLp _)
      ((memLp_fockProdAmp ν r s f).toLp _)
    refine hi.congr ?_
    filter_upwards [hΨ_sec.coeFn_toLp, (memLp_fockProdAmp ν r s f).coeFn_toLp] with y hy1 hy2
    rw [RCLike.inner_apply, hy1, hy2]
    simp [mul_comm]
  rw [integral_fockSectorMeasure_complex h_y_int, Finset.sum_eq_single s]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp [fockProdAmp]
  · intro s' _ hne
    have hz : (fun k : Fin r → Fin 3 → ℝ =>
        star ((Ψ : FockOmega ν → ℂ) ⟨r, (k, s')⟩) * fockProdAmp ν r s f (k, s')) =
        fun _ => 0 := by
      ext k
      simp [fockProdAmp, hne]
    rw [hz, integral_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ s))

lemma exists_pos_sep_of_injective {n : ℕ} (k₀ : Fin n → Fin 3 → ℝ) (hk₀ : Function.Injective k₀) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ i j : Fin n, i ≠ j → d₀ ≤ ‖k₀ i - k₀ j‖ := by
  let offDiag : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  by_cases hne : offDiag.Nonempty
  · refine ⟨offDiag.inf' hne fun p => ‖k₀ p.1 - k₀ p.2‖, ?_, fun i j hij => ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro p hp
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact norm_sub_pos_iff.mpr fun heq => hp_ne (hk₀ heq)
    · rw [Finset.inf'_le_iff]
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩, le_rfl⟩
  · refine ⟨1, zero_lt_one, fun i j hij => ?_⟩
    exact False.elim (hne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩⟩)

lemma ae_eq_zero_of_integral_disjoint_bump_zero {m : ℝ} (hm : 0 < m) (r' : ℕ)
    (ψ : (Fin (r' + 1) → Fin 3 → ℝ) → ℂ) (hψ_mem : MemLp ψ 2 volume)
    (h_zero_int : ∀ (f : Fin (r' + 1) → SmoothWavepacket),
      Pairwise (fun i j : Fin (r' + 1) => VelocityDisjoint m (f i) (f j)) →
      (∫ k : Fin (r' + 1) → Fin 3 → ℝ,
        star (ψ k) * ∏ i : Fin (r' + 1), (f i).amp (k i) ∂volume) = 0) :
    ∀ᵐ k : Fin (r' + 1) → Fin 3 → ℝ ∂volume, ψ k = 0 := by
  have hψ_loc : LocallyIntegrable ψ volume := hψ_mem.locallyIntegrable (by norm_num)
  have h_diff_ae := (Besicovitch.vitaliFamily
    (volume : Measure (Fin (r' + 1) → Fin 3 → ℝ))).ae_tendsto_average_norm_sub hψ_loc
  have h_inj_ae : ∀ᵐ k₀ : Fin (r' + 1) → Fin 3 → ℝ ∂volume, Function.Injective k₀ := by
    rw [ae_iff]
    exact measure_fockMomentumDiag_eq_zero (r' + 1)
  filter_upwards [h_diff_ae, h_inj_ae] with k₀ hk₀_diff hk₀_inj
  have hk₀_tend := hk₀_diff.comp (Besicovitch.tendsto_filterAt volume k₀)
  have hk₀_star : Tendsto
      (fun δ : ℝ => ⨍ k in Metric.closedBall k₀ δ, ‖star (ψ k) - star (ψ k₀)‖ ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    refine hk₀_tend.congr fun δ => setAverage_congr_fun measurableSet_closedBall
      (Filter.Eventually.of_forall fun k _ => ?_)
    rw [← star_sub, norm_star]
  obtain ⟨d₀, hd₀_pos, hd₀_sep⟩ := exists_pos_sep_of_injective k₀ hk₀_inj
  let g_wt : ℝ → (Fin (r' + 1) → Fin 3 → ℝ) → ℝ := fun δ k =>
    if hδ : 0 < δ then ∏ i : Fin (r' + 1), bump3DFn (k₀ i) δ hδ (k i) else 0
  have hg_tend : Tendsto (fun δ : ℝ => ∫ k, g_wt δ k ∂volume) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    have h_eq_fn :
        g_wt δ = fun k : Fin (r' + 1) → Fin 3 → ℝ =>
          ∏ i : Fin (r' + 1), bump3DFn (k₀ i) δ hδ_pos (k i) := by
      ext k
      exact dite_eq_left hδ_pos
    symm
    rw [h_eq_fn, integral_fintype_prod_volume_eq_prod
      fun i (p : Fin 3 → ℝ) => bump3DFn (k₀ i) δ hδ_pos p]
    exact Finset.prod_eq_one fun i _ => integral_bump3DFn (k₀ i) δ hδ_pos
  have hg_supp : ∀ᶠ δ in 𝓝[>] 0, Function.support (g_wt δ) ⊆ Metric.closedBall k₀ δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    intro k hk
    rw [Function.mem_support] at hk
    dsimp [g_wt] at hk
    rw [dite_eq_left hδ_pos] at hk
    rw [closedBall_pi k₀ hδ_pos.le, Set.mem_pi]
    intro i _
    by_contra hnot
    have h0 : bump3DFn (k₀ i) δ hδ_pos (k i) = 0 := by
      by_contra hnz
      exact hnot (tsupport_bump3DFn_subset (k₀ i) δ hδ_pos
        (subset_closure (Function.mem_support.mpr hnz)))
    exact hk (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hg_bd : ∀ᶠ δ in 𝓝[>] 0, ∀ k : Fin (r' + 1) → Fin 3 → ℝ,
      |g_wt δ k| ≤ (2 : ℝ) ^ (3 * (r' + 1)) / volume.real (Metric.closedBall k₀ δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    intro k
    dsimp [g_wt]
    rw [dite_eq_left hδ_pos, abs_of_nonneg (Finset.prod_nonneg fun i _ =>
      nonneg_bump3DFn (k₀ i) δ hδ_pos (k i))]
    have h_vol : volume.real (Metric.closedBall k₀ δ) = (2 * δ) ^ (3 * (r' + 1)) := by
      rw [Measure.real, MeasureTheory.volume_pi_closedBall k₀ hδ_pos.le]
      simp_rw [Real.volume_pi_closedBall _ hδ_pos.le, Fintype.card_fin]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (pow_nonneg (by positivity) 3),
        ENNReal.toReal_ofReal (pow_nonneg (pow_nonneg (by positivity) 3) _),
        ← pow_mul, mul_comm 3 (r' + 1)]
    rw [h_vol]
    calc ∏ i : Fin (r' + 1), bump3DFn (k₀ i) δ hδ_pos (k i)
        ≤ ∏ _i : Fin (r' + 1), (1 / δ) ^ 3 :=
          Finset.prod_le_prod₀ (fun i _ => nonneg_bump3DFn (k₀ i) δ hδ_pos (k i))
            (fun i _ => bump3DFn_le (k₀ i) δ hδ_pos (k i))
      _ = (1 / δ) ^ (3 * (r' + 1)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
            mul_comm 3 (r' + 1)]
      _ = (2 : ℝ) ^ (3 * (r' + 1)) / (2 * δ) ^ (3 * (r' + 1)) := by
          have h2 : ((2 : ℝ) ^ (3 * (r' + 1))) ≠ 0 := pow_ne_zero _ two_ne_zero
          rw [mul_pow, div_pow, one_pow, ← div_div, div_self h2]
  have hf_int : ∀ᶠ δ in 𝓝[>] 0,
      IntegrableOn (fun k => star (ψ k)) (Metric.closedBall k₀ δ) volume :=
    Filter.Eventually.of_forall fun δ =>
      (hψ_mem.star.locallyIntegrable (by norm_num)).integrableOn_isCompact
        (isCompact_closedBall k₀ δ)
  have h_lim_star := tendsto_integral_smul_of_tendsto_average_norm_sub
    ((2 : ℝ) ^ (3 * (r' + 1))) hk₀_star hf_int hg_tend hg_supp hg_bd
  have h_lim_zero :
      Tendsto (fun δ : ℝ => ∫ k, g_wt δ k • star (ψ k) ∂volume) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hd₀_pos)] with δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have h2δ : 2 * δ < d₀ := by linarith [hδ.2]
    let f_δ : Fin (r' + 1) → SmoothWavepacket := fun i => bump3DWavepacket (k₀ i) δ hδ_pos
    have hf_δ_disj : Pairwise fun i j : Fin (r' + 1) =>
        VelocityDisjoint m (f_δ i) (f_δ j) := by
      intro i j hij
      rw [velocityDisjoint_iff_tsupport_disjoint hm, Set.disjoint_left]
      intro p hp1 hp2
      have h1 := tsupport_bump3DWavepacket_subset (k₀ i) δ hδ_pos hp1
      have h2 := tsupport_bump3DWavepacket_subset (k₀ j) δ hδ_pos hp2
      rw [Metric.mem_closedBall] at h1 h2
      have h_tri : dist (k₀ i) (k₀ j) ≤ 2 * δ := by
        calc dist (k₀ i) (k₀ j) ≤ dist (k₀ i) p + dist p (k₀ j) := dist_triangle _ _ _
          _ = dist p (k₀ i) + dist p (k₀ j) := by rw [dist_comm (k₀ i) p]
          _ ≤ δ + δ := add_le_add h1 h2
          _ = 2 * δ := by ring
      rw [dist_eq_norm] at h_tri
      linarith [hd₀_sep i j hij]
    have h_eq_int : (∫ k, g_wt δ k • star (ψ k) ∂volume) =
        ∫ k : Fin (r' + 1) → Fin 3 → ℝ,
          star (ψ k) * ∏ i : Fin (r' + 1), (f_δ i).amp (k i) ∂volume := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      dsimp [g_wt, f_δ, bump3DWavepacket]
      rw [dite_eq_left hδ_pos, Complex.ofReal_prod]
      ring
    rw [h_eq_int, h_zero_int f_δ hf_δ_disj]
  exact star_eq_zero.mp (tendsto_nhds_unique h_lim_star h_lim_zero)

theorem ortho_disjoint_symmFockMultiParticleVec_eq_zero (ν : ℕ) {m : ℝ} (hm : 0 < m)
    {η : ℂ} (hη : η = 1 ∨ η = -1) (Ψ : SymmFockHilbert ν η)
    (hortho : ∀ (r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket),
      Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) →
      ⟪Ψ, symmFockMultiParticleVec ν η hη r s f⟫_ℂ = 0) :
    Ψ = 0 := by
  apply Subtype.ext
  change (Ψ : FockHilbert ν) = 0
  rw [MeasureTheory.Lp.ext_iff]
  have h_sum_ae : ∀ᵐ z : FockOmega ν ∂(fockMeasure ν), (Ψ.1 : FockOmega ν → ℂ) z = 0 := by
    refine Measure.ae_sum_iff.mpr fun r => ?_
    have hΨ_meas : Measurable (Ψ.1 : FockOmega ν → ℂ) :=
      (MeasureTheory.Lp.stronglyMeasurable Ψ.1).measurable
    have hp_meas : MeasurableSet { z : FockOmega ν | (Ψ.1 : FockOmega ν → ℂ) z = 0 } :=
      hΨ_meas (measurableSet_singleton 0)
    rw [ae_map_iff (measurable_fockSigmaMk ν r).aemeasurable hp_meas]
    have h_spin : ∀ s : Fin r → Fin ν, ∀ᵐ k : Fin r → Fin 3 → ℝ ∂volume,
        (Ψ.1 : FockOmega ν → ℂ) ⟨r, (k, s)⟩ = 0 := by
      intro s
      have h_zero_int : ∀ (f : Fin r → SmoothWavepacket),
          Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) →
          (∫ k : Fin r → Fin 3 → ℝ,
            star ((Ψ.1 : FockOmega ν → ℂ) ⟨r, (k, s)⟩) * ∏ i : Fin r, (f i).amp (k i) ∂volume) =
            0 := by
        intro f hf
        have h_eq := hortho r s f hf
        change ⟪Ψ.1, (symmFockMultiParticleVec ν η hη r s f : FockHilbert ν)⟫_ℂ = 0 at h_eq
        rw [inner_symmFockMultiParticleVec_coe_eq hη Ψ.2 r s f] at h_eq
        have hc_ne : ((r.factorial : ℝ).sqrt : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
            (Nat.cast_pos.mpr (Nat.factorial_pos r)))
        exact (mul_eq_zero.mp h_eq).resolve_left hc_ne
      let ψ : (Fin r → Fin 3 → ℝ) → ℂ := fun k => (Ψ.1 : FockOmega ν → ℂ) ⟨r, (k, s)⟩
      change ∀ᵐ k : Fin r → Fin 3 → ℝ ∂volume, ψ k = 0
      cases r with
      | zero =>
        let f0 : Fin 0 → SmoothWavepacket := fun i => Fin.elim0 i
        have hf0 : Pairwise fun i j : Fin 0 => VelocityDisjoint m (f0 i) (f0 j) := fun i =>
          Fin.elim0 i
        have hi0 := h_zero_int f0 hf0
        have h_const : (fun k : Fin 0 → Fin 3 → ℝ =>
            star (ψ k) * ∏ i : Fin 0, (f0 i).amp (k i)) = fun _ => star (ψ default) := by
          ext k
          rw [Subsingleton.elim k default]
          simp
        have huniv : (volume : Measure (Fin 0 → Fin 3 → ℝ)).real Set.univ = 1 := by
          rw [Measure.real]
          have h_set : (Set.univ : Set (Fin 0 → Fin 3 → ℝ)) =
              Set.pi Set.univ fun _ : Fin 0 => (Set.univ : Set (Fin 3 → ℝ)) := by
            ext k
            simp
          have h1 : (volume : Measure (Fin 0 → Fin 3 → ℝ)) Set.univ = 1 := by
            rw [h_set, volume_pi_pi]
            simp
          rw [h1, ENNReal.toReal_one]
        rw [h_const, integral_const, huniv, one_smul] at hi0
        have hdef0 : ψ default = 0 := star_eq_zero.mp hi0
        exact Filter.Eventually.of_forall fun k => by rw [Subsingleton.elim k default, hdef0]
      | succ r' =>
        exact ae_eq_zero_of_integral_disjoint_bump_zero hm r' ψ
          (memLp_sector_spin_slice Ψ.1 (r' + 1) s) h_zero_int
    have h_ae_all : ∀ᵐ k : Fin r → Fin 3 → ℝ ∂volume, ∀ s : Fin r → Fin ν,
        (Ψ.1 : FockOmega ν → ℂ) ⟨r, (k, s)⟩ = 0 :=
      ae_all_iff.mpr h_spin
    have h_ae_prod : ∀ᵐ x : FockSectorDom ν r ∂(volume.prod Measure.count),
        (Ψ.1 : FockOmega ν → ℂ) ⟨r, x⟩ = 0 := by
      have h_m_set : MeasurableSet
          { x : FockSectorDom ν r | (Ψ.1 : FockOmega ν → ℂ) ⟨r, x⟩ = 0 } :=
        (hΨ_meas.comp (measurable_fockSigmaMk ν r)) (measurableSet_singleton 0)
      rw [Measure.ae_prod_iff_ae_ae h_m_set]
      filter_upwards [h_ae_all] with k hk
      exact Measure.ae_count_iff.mpr hk
    exact h_ae_prod
  refine Filter.EventuallyEq.trans ?_ (MeasureTheory.Lp.coeFn_zero ℂ 2 (fockMeasure ν)).symm
  filter_upwards [h_sum_ae] with z hz
  exact hz

theorem dense_span_disjoint_symmFockMultiParticleVec (ν : ℕ) {m : ℝ} (hm : 0 < m)
    {η : ℂ} (hη : η = 1 ∨ η = -1) :
    (Submodule.span ℂ { Ψ : SymmFockHilbert ν η |
      ∃ (r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket),
        Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) ∧
          Ψ = symmFockMultiParticleVec ν η hη r s f }).topologicalClosure = ⊤ := by
  let S : Submodule ℂ (SymmFockHilbert ν η) :=
    Submodule.span ℂ { Ψ : SymmFockHilbert ν η |
      ∃ (r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket),
        Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) ∧
          Ψ = symmFockMultiParticleVec ν η hη r s f }
  change S.topologicalClosure = ⊤
  rw [← S.orthogonal_orthogonal_eq_closure]
  suffices hbot : Sᗮ = ⊥ by
    rw [hbot, Submodule.bot_orthogonal_eq_top]
  rw [eq_bot_iff]
  intro Ψ hΨ
  rw [Submodule.mem_bot]
  refine ortho_disjoint_symmFockMultiParticleVec_eq_zero ν hm hη Ψ fun r s f hf => ?_
  have hmem : symmFockMultiParticleVec ν η hη r s f ∈ S :=
    Submodule.subset_span ⟨r, s, f, hf, rfl⟩
  exact inner_eq_zero_symm.mp (hΨ _ hmem)

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_unique_linearIsometry_of_inner_eq_of_dense
    {E F α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (x : α → E) (y : α → F)
    (hinner : ∀ a b : α, ⟪y a, y b⟫_ℂ = ⟪x a, x b⟫_ℂ)
    (hdense : Dense (Submodule.span ℂ (Set.range x) : Set E)) :
    ∃! W : E →ₗᵢ[ℂ] F, ∀ a : α, W (x a) = y a := by
  let e : (α →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ x
  let f : (α →₀ ℂ) →ₗ[ℂ] F := Finsupp.linearCombination ℂ y
  have hnorm_eq : ∀ c : α →₀ ℂ, ‖f c‖ = ‖e c‖ := by
    intro c
    have h_in : ⟪f c, f c⟫_ℂ = ⟪e c, e c⟫_ℂ := by
      dsimp [f, e]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hinner b a]
    have h_sq : ‖f c‖ ^ 2 = ‖e c‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), h_in]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h_sq
  have h_norm_le : ∀ c : α →₀ ℂ, ‖f c‖ ≤ 1 * ‖e c‖ := fun c => by
    rw [one_mul, hnorm_eq c]
  have h_denseRange : DenseRange e := by
    rw [DenseRange]
    have h_range : Set.range e = (Submodule.span ℂ (Set.range x) : Set E) := by
      ext v
      change v ∈ LinearMap.range e ↔ v ∈ Submodule.span ℂ (Set.range x)
      rw [Finsupp.range_linearCombination]
    rw [h_range]
    exact hdense
  let W_clm : E →L[ℂ] F := f.extendOfNorm e
  have hW_eq : ∀ a : α, W_clm (x a) = y a := fun a => by
    have he_a : e (Finsupp.single a (1 : ℂ)) = x a := by
      simp [e, Finsupp.linearCombination_single]
    have hf_a : f (Finsupp.single a (1 : ℂ)) = y a := by
      simp [f, Finsupp.linearCombination_single]
    rw [← he_a, LinearMap.extendOfNorm_eq h_denseRange ⟨1, h_norm_le⟩, hf_a]
  have hW_norm : ∀ v : E, ‖W_clm v‖ = ‖v‖ := by
    refine h_denseRange.induction ?_
      (isClosed_eq (continuous_norm.comp W_clm.continuous) continuous_norm)
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.extendOfNorm_eq h_denseRange ⟨1, h_norm_le⟩, hnorm_eq c]
  let W : E →ₗᵢ[ℂ] F := ⟨W_clm.toLinearMap, hW_norm⟩
  refine ⟨W, hW_eq, fun W' hW' => ?_⟩
  have hcomp : W'.toContinuousLinearMap.toLinearMap.comp e = f := by
    apply Finsupp.lhom_ext
    intro a c
    have he_s : e (Finsupp.single a c) = c • x a := by
      simp [e, Finsupp.linearCombination_single]
    have hf_s : f (Finsupp.single a c) = c • y a := by
      simp [f, Finsupp.linearCombination_single]
    change W' (e (Finsupp.single a c)) = f (Finsupp.single a c)
    rw [he_s, hf_s, map_smul, hW' a]
  have hclm : W_clm = W'.toContinuousLinearMap :=
    LinearMap.extendOfNorm_unique h_denseRange 1 h_norm_le W'.toContinuousLinearMap hcomp
  ext v
  exact (congrFun (congrArg DFunLike.coe hclm) v).symm

abbrev DisjointWavepacketConfig (ν : ℕ) (m : ℝ) : Type :=
  Σ (r : ℕ), (Fin r → Fin ν) ×
    { f : Fin r → SmoothWavepacket // Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j) }

lemma dense_range_symmFockMultiParticleVec (ν : ℕ) {m : ℝ} (hm : 0 < m)
    {η : ℂ} (hη : η = 1 ∨ η = -1) :
    Dense (Submodule.span ℂ (Set.range (fun cfg : DisjointWavepacketConfig ν m =>
      symmFockMultiParticleVec ν η hη cfg.1 cfg.2.1 cfg.2.2.1)) :
      Set (SymmFockHilbert ν η)) := by
  have h_eq : Set.range (fun cfg : DisjointWavepacketConfig ν m =>
      symmFockMultiParticleVec ν η hη cfg.1 cfg.2.1 cfg.2.2.1) =
      { Ψ : SymmFockHilbert ν η |
        ∃ (r : ℕ) (s : Fin r → Fin ν) (f : Fin r → SmoothWavepacket),
          Pairwise (fun i j : Fin r => VelocityDisjoint m (f i) (f j)) ∧
            Ψ = symmFockMultiParticleVec ν η hη r s f } := by
    ext Ψ
    constructor
    · rintro ⟨⟨r, s, f, hf⟩, rfl⟩
      exact ⟨r, s, f, hf, rfl⟩
    · rintro ⟨r, s, f, hf, rfl⟩
      exact ⟨⟨r, s, f, hf⟩, rfl⟩
  rw [h_eq, Submodule.dense_iff_topologicalClosure_eq_top]
  exact dense_span_disjoint_symmFockMultiParticleVec ν hm hη

def mollerWaveOut
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    SymmFockHilbert D.mode.ν η →ₗᵢ[ℂ] D.Hilbert :=
  (exists_unique_linearIsometry_of_inner_eq_of_dense
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1)
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      haagRuelleOutVec D cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2)
    (fun ⟨r₁, s₁, f₁, hf₁⟩ ⟨r₂, s₂, f₂, hf₂⟩ => by
      by_cases h : r₁ = r₂
      · subst h
        rw [inner_haagRuelleOutVec_eq, inner_symmFockMultiParticleVec_eq]
      · rw [inner_haagRuelleOutVec_ne D h, inner_symmFockMultiParticleVec_ne D.mode.ν D.mode.hη h])
    (dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη)).choose

theorem mollerWaveOut_symmFockMultiParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    mollerWaveOut D (symmFockMultiParticleVec D.mode.ν η D.mode.hη r s f) =
      haagRuelleOutVec D r s f hf :=
  (exists_unique_linearIsometry_of_inner_eq_of_dense
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1)
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      haagRuelleOutVec D cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2)
    (fun ⟨r₁, s₁, f₁, hf₁⟩ ⟨r₂, s₂, f₂, hf₂⟩ => by
      by_cases h : r₁ = r₂
      · subst h
        rw [inner_haagRuelleOutVec_eq, inner_symmFockMultiParticleVec_eq]
      · rw [inner_haagRuelleOutVec_ne D h, inner_symmFockMultiParticleVec_ne D.mode.ν D.mode.hη h])
    (dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη)).choose_spec.1 ⟨r, s, f, hf⟩

theorem mollerWaveOut_unique
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (W : SymmFockHilbert D.mode.ν η →ₗᵢ[ℂ] D.Hilbert)
    (hW : ∀ (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
      (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)),
      W (symmFockMultiParticleVec D.mode.ν η D.mode.hη r s f) = haagRuelleOutVec D r s f hf) :
    W = mollerWaveOut D :=
  (exists_unique_linearIsometry_of_inner_eq_of_dense
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1)
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      haagRuelleOutVec D cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2)
    (fun ⟨r₁, s₁, f₁, hf₁⟩ ⟨r₂, s₂, f₂, hf₂⟩ => by
      by_cases h : r₁ = r₂
      · subst h
        rw [inner_haagRuelleOutVec_eq, inner_symmFockMultiParticleVec_eq]
      · rw [inner_haagRuelleOutVec_ne D h, inner_symmFockMultiParticleVec_ne D.mode.ν D.mode.hη h])
    (dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη)).choose_spec.2 W
    (fun ⟨r, s, f, hf⟩ => hW r s f hf)

def mollerWaveIn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    SymmFockHilbert D.mode.ν η →ₗᵢ[ℂ] D.Hilbert :=
  (exists_unique_linearIsometry_of_inner_eq_of_dense
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1)
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      haagRuelleInVec D cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2)
    (fun ⟨r₁, s₁, f₁, hf₁⟩ ⟨r₂, s₂, f₂, hf₂⟩ => by
      by_cases h : r₁ = r₂
      · subst h
        rw [inner_haagRuelleInVec_eq, inner_symmFockMultiParticleVec_eq]
      · rw [inner_haagRuelleInVec_ne D h, inner_symmFockMultiParticleVec_ne D.mode.ν D.mode.hη h])
    (dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη)).choose

theorem mollerWaveIn_symmFockMultiParticleVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    mollerWaveIn D (symmFockMultiParticleVec D.mode.ν η D.mode.hη r s f) =
      haagRuelleInVec D r s f hf :=
  (exists_unique_linearIsometry_of_inner_eq_of_dense
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1)
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      haagRuelleInVec D cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2)
    (fun ⟨r₁, s₁, f₁, hf₁⟩ ⟨r₂, s₂, f₂, hf₂⟩ => by
      by_cases h : r₁ = r₂
      · subst h
        rw [inner_haagRuelleInVec_eq, inner_symmFockMultiParticleVec_eq]
      · rw [inner_haagRuelleInVec_ne D h, inner_symmFockMultiParticleVec_ne D.mode.ν D.mode.hη h])
    (dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη)).choose_spec.1 ⟨r, s, f, hf⟩

theorem mollerWaveIn_unique
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (W : SymmFockHilbert D.mode.ν η →ₗᵢ[ℂ] D.Hilbert)
    (hW : ∀ (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
      (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)),
      W (symmFockMultiParticleVec D.mode.ν η D.mode.hη r s f) = haagRuelleInVec D r s f hf) :
    W = mollerWaveIn D :=
  (exists_unique_linearIsometry_of_inner_eq_of_dense
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1)
    (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      haagRuelleInVec D cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2)
    (fun ⟨r₁, s₁, f₁, hf₁⟩ ⟨r₂, s₂, f₂, hf₂⟩ => by
      by_cases h : r₁ = r₂
      · subst h
        rw [inner_haagRuelleInVec_eq, inner_symmFockMultiParticleVec_eq]
      · rw [inner_haagRuelleInVec_ne D h, inner_symmFockMultiParticleVec_ne D.mode.ν D.mode.hη h])
    (dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη)).choose_spec.2 W
    (fun ⟨r, s, f, hf⟩ => hW r s f hf)

@[simp]
theorem mollerWaveOut_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    mollerWaveOut D (symmFockVacuum D.mode.ν η) = D.vacuum := by
  let s0 : Fin 0 → Fin D.mode.ν := fun i => Fin.elim0 i
  let f0 : Fin 0 → SmoothWavepacket := fun i => Fin.elim0 i
  have hf0 : Pairwise fun i j : Fin 0 => VelocityDisjoint m (f0 i) (f0 j) := fun i => Fin.elim0 i
  rw [← symmFockMultiParticleVec_zero D.mode.ν D.mode.hη s0 f0,
    mollerWaveOut_symmFockMultiParticleVec D 0 s0 f0 hf0, haagRuelleOutVec_zero]

@[simp]
theorem mollerWaveIn_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    mollerWaveIn D (symmFockVacuum D.mode.ν η) = D.vacuum := by
  let s0 : Fin 0 → Fin D.mode.ν := fun i => Fin.elim0 i
  let f0 : Fin 0 → SmoothWavepacket := fun i => Fin.elim0 i
  have hf0 : Pairwise fun i j : Fin 0 => VelocityDisjoint m (f0 i) (f0 j) := fun i => Fin.elim0 i
  rw [← symmFockMultiParticleVec_zero D.mode.ν D.mode.hη s0 f0,
    mollerWaveIn_symmFockMultiParticleVec D 0 s0 f0 hf0, haagRuelleInVec_zero]

@[simp]
theorem mollerWaveOut_oneParticle
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) :
    mollerWaveOut D (symmFockOneParticleVec D.mode.ν η s f) =
      haagRuelleVacCreate D s f 0 := by
  let s1 : Fin 1 → Fin D.mode.ν := fun _ => s
  let f1 : Fin 1 → SmoothWavepacket := fun _ => f
  have hf1 : Pairwise fun i j : Fin 1 => VelocityDisjoint m (f1 i) (f1 j) := fun i j hij =>
    False.elim (hij (Subsingleton.elim i j))
  rw [← symmFockMultiParticleVec_one D.mode.ν D.mode.hη s1 f1,
    mollerWaveOut_symmFockMultiParticleVec D 1 s1 f1 hf1, haagRuelleOutVec_one]

@[simp]
theorem mollerWaveIn_oneParticle
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) :
    mollerWaveIn D (symmFockOneParticleVec D.mode.ν η s f) =
      haagRuelleVacCreate D s f 0 := by
  let s1 : Fin 1 → Fin D.mode.ν := fun _ => s
  let f1 : Fin 1 → SmoothWavepacket := fun _ => f
  have hf1 : Pairwise fun i j : Fin 1 => VelocityDisjoint m (f1 i) (f1 j) := fun i j hij =>
    False.elim (hij (Subsingleton.elim i j))
  rw [← symmFockMultiParticleVec_one D.mode.ν D.mode.hη s1 f1,
    mollerWaveIn_symmFockMultiParticleVec D 1 s1 f1 hf1, haagRuelleInVec_one]

theorem mollerWaveIn_oneParticle_eq_out
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) :
    mollerWaveIn D (symmFockOneParticleVec D.mode.ν η s f) =
      mollerWaveOut D (symmFockOneParticleVec D.mode.ν η s f) := by
  rw [mollerWaveIn_oneParticle, mollerWaveOut_oneParticle]

theorem translate_mollerWaveOut
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (Ψ : SymmFockHilbert D.mode.ν η) :
    D.translate a (mollerWaveOut D Ψ) =
      mollerWaveOut D (symmFockMinkowskiTranslate m D.mode.ν η a Ψ) := by
  let L : SymmFockHilbert D.mode.ν η →L[ℂ] D.Hilbert :=
    (D.translate a).comp (mollerWaveOut D).toContinuousLinearMap
  let R_op : SymmFockHilbert D.mode.ν η →L[ℂ] D.Hilbert :=
    (mollerWaveOut D).toContinuousLinearMap.comp (symmFockMinkowskiTranslate m D.mode.ν η a)
  change L Ψ = R_op Ψ
  suffices h_eq : L = R_op by rw [h_eq]
  let S_gen : Submodule ℂ (SymmFockHilbert D.mode.ν η) :=
    Submodule.span ℂ (Set.range (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1))
  have h_dense : Dense (S_gen : Set (SymmFockHilbert D.mode.ν η)) :=
    dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη
  have h_on_span : ∀ v ∈ S_gen, L v = R_op v := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨r, s, f, hf⟩, rfl⟩
      dsimp [L, R_op]
      rw [mollerWaveOut_symmFockMultiParticleVec D r s f hf,
        translate_haagRuelleOutVec D a r s f hf,
        symmFockMinkowskiTranslate_multiParticleVec D.hm D.mode.ν D.mode.hη a r s f,
        mollerWaveOut_symmFockMultiParticleVec D r s
          (fun i => translateWavepacket m D.hm a (f i))
          (fun _ _ hij => (velocityDisjoint_translateWavepacket_iff D.hm a).mpr (hf hij))]
    · simp
    · intro u v _ _ hu hv
      rw [map_add, map_add, hu, hv]
    · intro c u _ hu
      rw [map_smul, map_smul, hu]
  have h_all : ∀ v : SymmFockHilbert D.mode.ν η, L v = R_op v :=
    h_dense.induction h_on_span (isClosed_eq L.continuous R_op.continuous)
  exact ContinuousLinearMap.ext h_all

theorem translate_mollerWaveIn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (Ψ : SymmFockHilbert D.mode.ν η) :
    D.translate a (mollerWaveIn D Ψ) =
      mollerWaveIn D (symmFockMinkowskiTranslate m D.mode.ν η a Ψ) := by
  let L : SymmFockHilbert D.mode.ν η →L[ℂ] D.Hilbert :=
    (D.translate a).comp (mollerWaveIn D).toContinuousLinearMap
  let R_op : SymmFockHilbert D.mode.ν η →L[ℂ] D.Hilbert :=
    (mollerWaveIn D).toContinuousLinearMap.comp (symmFockMinkowskiTranslate m D.mode.ν η a)
  change L Ψ = R_op Ψ
  suffices h_eq : L = R_op by rw [h_eq]
  let S_gen : Submodule ℂ (SymmFockHilbert D.mode.ν η) :=
    Submodule.span ℂ (Set.range (fun cfg : DisjointWavepacketConfig D.mode.ν m =>
      symmFockMultiParticleVec D.mode.ν η D.mode.hη cfg.1 cfg.2.1 cfg.2.2.1))
  have h_dense : Dense (S_gen : Set (SymmFockHilbert D.mode.ν η)) :=
    dense_range_symmFockMultiParticleVec D.mode.ν D.hm D.mode.hη
  have h_on_span : ∀ v ∈ S_gen, L v = R_op v := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨⟨r, s, f, hf⟩, rfl⟩
      dsimp [L, R_op]
      rw [mollerWaveIn_symmFockMultiParticleVec D r s f hf, translate_haagRuelleInVec D a r s f hf,
        symmFockMinkowskiTranslate_multiParticleVec D.hm D.mode.ν D.mode.hη a r s f,
        mollerWaveIn_symmFockMultiParticleVec D r s
          (fun i => translateWavepacket m D.hm a (f i))
          (fun _ _ hij => (velocityDisjoint_translateWavepacket_iff D.hm a).mpr (hf hij))]
    · simp
    · intro u v _ _ hu hv
      rw [map_add, map_add, hu, hv]
    · intro c u _ hu
      rw [map_smul, map_smul, hu]
  have h_all : ∀ v : SymmFockHilbert D.mode.ν η, L v = R_op v :=
    h_dense.induction h_on_span (isClosed_eq L.continuous R_op.continuous)
  exact ContinuousLinearMap.ext h_all

theorem IsolatedMassShellData.inner_translate_neg_left
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (x y : D.Hilbert) :
    ⟪D.translate (-a) x, y⟫_ℂ = ⟪x, D.translate a y⟫_ℂ := by
  unfold IsolatedMassShellData.translate
  rw [inner_wightmanTranslate_adjoint D.wightman.WData D.wightman.translationInvariant (-a) x y,
    neg_neg]

def scatteringOperatorCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    SymmFockHilbert D.mode.ν η →L[ℂ] SymmFockHilbert D.mode.ν η :=
  (mollerWaveOut D).toContinuousLinearMap.adjoint.comp (mollerWaveIn D).toContinuousLinearMap

theorem inner_scatteringOperatorCLM
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (Ψ_out Ψ_in : SymmFockHilbert D.mode.ν η) :
    ⟪Ψ_out, scatteringOperatorCLM D Ψ_in⟫_ℂ = ⟪mollerWaveOut D Ψ_out, mollerWaveIn D Ψ_in⟫_ℂ := by
  unfold scatteringOperatorCLM
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

lemma norm_mollerWaveOut_toCLM_le_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    ‖(mollerWaveOut D).toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact le_of_eq ((mollerWaveOut D).norm_map v)

theorem norm_scatteringOperatorCLM_apply_le
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (Ψ : SymmFockHilbert D.mode.ν η) :
    ‖scatteringOperatorCLM D Ψ‖ ≤ ‖Ψ‖ := by
  unfold scatteringOperatorCLM
  rw [ContinuousLinearMap.comp_apply]
  have h1 : ‖(mollerWaveOut D).toContinuousLinearMap.adjoint
        ((mollerWaveIn D).toContinuousLinearMap Ψ)‖ ≤
      ‖(mollerWaveOut D).toContinuousLinearMap.adjoint‖ *
        ‖(mollerWaveIn D).toContinuousLinearMap Ψ‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖(mollerWaveOut D).toContinuousLinearMap.adjoint‖ =
      ‖(mollerWaveOut D).toContinuousLinearMap‖ :=
    LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint _
  have h3 : ‖(mollerWaveIn D).toContinuousLinearMap Ψ‖ = ‖Ψ‖ := by
    rw [LinearIsometry.coe_toContinuousLinearMap]
    exact (mollerWaveIn D).norm_map Ψ
  rw [h2, h3] at h1
  exact h1.trans (mul_le_of_le_one_left (norm_nonneg Ψ) (norm_mollerWaveOut_toCLM_le_one D))

theorem norm_scatteringOperatorCLM_le_one
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    ‖scatteringOperatorCLM D‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Ψ => ?_
  rw [one_mul]
  exact norm_scatteringOperatorCLM_apply_le D Ψ

@[simp]
theorem scatteringOperatorCLM_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    scatteringOperatorCLM D (symmFockVacuum D.mode.ν η) = symmFockVacuum D.mode.ν η := by
  refine ext_inner_left ℂ fun Φ => ?_
  rw [inner_scatteringOperatorCLM, mollerWaveIn_vacuum, ← mollerWaveOut_vacuum D,
    (mollerWaveOut D).inner_map_map]

@[simp]
theorem scatteringOperatorCLM_oneParticle
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) :
    scatteringOperatorCLM D (symmFockOneParticleVec D.mode.ν η s f) =
      symmFockOneParticleVec D.mode.ν η s f := by
  refine ext_inner_left ℂ fun Φ => ?_
  rw [inner_scatteringOperatorCLM, mollerWaveIn_oneParticle_eq_out, (mollerWaveOut D).inner_map_map]

theorem scatteringOperatorCLM_comm_translate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (a : Fin 4 → ℝ) (Ψ : SymmFockHilbert D.mode.ν η) :
    scatteringOperatorCLM D (symmFockMinkowskiTranslate m D.mode.ν η a Ψ) =
      symmFockMinkowskiTranslate m D.mode.ν η a (scatteringOperatorCLM D Ψ) := by
  refine ext_inner_left ℂ fun Φ => ?_
  rw [inner_scatteringOperatorCLM, ← translate_mollerWaveIn D a Ψ, ← D.inner_translate_neg_left a,
    translate_mollerWaveOut D (-a) Φ, ← inner_scatteringOperatorCLM,
    inner_symmFockMinkowskiTranslate_neg_left]

def AsymptoticSubspaceIn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    Submodule ℂ D.Hilbert :=
  LinearMap.range (mollerWaveIn D).toLinearMap

def AsymptoticSubspaceOut
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    Submodule ℂ D.Hilbert :=
  LinearMap.range (mollerWaveOut D).toLinearMap

theorem isClosed_asymptoticSubspaceIn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    IsClosed (AsymptoticSubspaceIn D : Set D.Hilbert) := by
  rw [AsymptoticSubspaceIn, LinearMap.coe_range, LinearIsometry.coe_toLinearMap]
  exact (mollerWaveIn D).isometry.isUniformInducing.isComplete_range.isClosed

theorem isClosed_asymptoticSubspaceOut
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) :
    IsClosed (AsymptoticSubspaceOut D : Set D.Hilbert) := by
  rw [AsymptoticSubspaceOut, LinearMap.coe_range, LinearIsometry.coe_toLinearMap]
  exact (mollerWaveOut D).isometry.isUniformInducing.isComplete_range.isClosed

def WeakAsymptoticCompleteness
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) : Prop :=
  AsymptoticSubspaceIn D = AsymptoticSubspaceOut D

def AsymptoticCompleteness
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η) : Prop :=
  AsymptoticSubspaceIn D = ⊤ ∧ AsymptoticSubspaceOut D = ⊤

theorem AsymptoticCompleteness.toWeak
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} {D : IsolatedMassShellData R S m M η}
    (h : AsymptoticCompleteness D) :
    WeakAsymptoticCompleteness D :=
  h.1.trans h.2.symm

def scatteringWeakUnitary
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hweak : WeakAsymptoticCompleteness D) :
    SymmFockHilbert D.mode.ν η ≃ₗᵢ[ℂ] SymmFockHilbert D.mode.ν η :=
  ((mollerWaveIn D).equivRange.trans
    (LinearIsometryEquiv.ofEq (AsymptoticSubspaceIn D) (AsymptoticSubspaceOut D) hweak)).trans
    (mollerWaveOut D).equivRange.symm

theorem mollerWaveOut_scatteringWeakUnitary
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hweak : WeakAsymptoticCompleteness D) (Ψ : SymmFockHilbert D.mode.ν η) :
    mollerWaveOut D (scatteringWeakUnitary D hweak Ψ) = mollerWaveIn D Ψ := by
  let u : AsymptoticSubspaceOut D :=
    LinearIsometryEquiv.ofEq (AsymptoticSubspaceIn D) (AsymptoticSubspaceOut D) hweak
      ((mollerWaveIn D).equivRange Ψ)
  have happ :
      (((mollerWaveOut D).equivRange ((mollerWaveOut D).equivRange.symm u) :
        AsymptoticSubspaceOut D) : D.Hilbert) = (u : D.Hilbert) :=
    congrArg Subtype.val ((mollerWaveOut D).equivRange.apply_symm_apply u)
  calc mollerWaveOut D (scatteringWeakUnitary D hweak Ψ)
      = (((mollerWaveOut D).equivRange ((mollerWaveOut D).equivRange.symm u) :
          AsymptoticSubspaceOut D) : D.Hilbert) := by
          rw [← LinearIsometry.equivRange_apply_coe (mollerWaveOut D)]
          rfl
    _ = (u : D.Hilbert) := happ
    _ = (((mollerWaveIn D).equivRange Ψ : AsymptoticSubspaceIn D) : D.Hilbert) := rfl
    _ = mollerWaveIn D Ψ := (mollerWaveIn D).equivRange_apply_coe Ψ

theorem scatteringWeakUnitary_toContinuousLinearMap
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hweak : WeakAsymptoticCompleteness D) :
    (scatteringWeakUnitary D hweak :
      SymmFockHilbert D.mode.ν η →L[ℂ] SymmFockHilbert D.mode.ν η) =
      scatteringOperatorCLM D := by
  apply ContinuousLinearMap.ext
  intro Ψ
  refine ext_inner_left ℂ fun Φ => ?_
  change ⟪Φ, scatteringWeakUnitary D hweak Ψ⟫_ℂ = ⟪Φ, scatteringOperatorCLM D Ψ⟫_ℂ
  rw [← (mollerWaveOut D).inner_map_map Φ (scatteringWeakUnitary D hweak Ψ),
    mollerWaveOut_scatteringWeakUnitary D hweak Ψ, ← inner_scatteringOperatorCLM]

theorem scatteringWeakUnitary_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hweak : WeakAsymptoticCompleteness D) (Ψ : SymmFockHilbert D.mode.ν η) :
    scatteringWeakUnitary D hweak Ψ = scatteringOperatorCLM D Ψ :=
  ContinuousLinearMap.ext_iff.mp (scatteringWeakUnitary_toContinuousLinearMap D hweak) Ψ

theorem scatteringOperatorCLM_adjoint_comp_self
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hweak : WeakAsymptoticCompleteness D) :
    (scatteringOperatorCLM D).adjoint.comp (scatteringOperatorCLM D) =
      ContinuousLinearMap.id ℂ (SymmFockHilbert D.mode.ν η) := by
  apply ContinuousLinearMap.ext
  intro Ψ
  refine ext_inner_left ℂ fun Φ => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ← scatteringWeakUnitary_apply D hweak Φ, ← scatteringWeakUnitary_apply D hweak Ψ,
    (scatteringWeakUnitary D hweak).inner_map_map, ContinuousLinearMap.id_apply]

theorem scatteringOperatorCLM_comp_adjoint
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hweak : WeakAsymptoticCompleteness D) :
    (scatteringOperatorCLM D).comp (scatteringOperatorCLM D).adjoint =
      ContinuousLinearMap.id ℂ (SymmFockHilbert D.mode.ν η) := by
  have h_adj : ∀ v : SymmFockHilbert D.mode.ν η,
      (scatteringOperatorCLM D).adjoint v = (scatteringWeakUnitary D hweak).symm v := by
    intro v
    refine ext_inner_left ℂ fun Φ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← scatteringWeakUnitary_apply D hweak Φ,
      LinearIsometryEquiv.inner_map_eq_flip]
  apply ContinuousLinearMap.ext
  intro Ψ
  rw [ContinuousLinearMap.comp_apply, h_adj Ψ, ← scatteringWeakUnitary_apply D hweak,
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.id_apply]

lemma surjective_mollerWaveIn
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) :
    Function.Surjective (mollerWaveIn D) := fun y => by
  have hy : y ∈ AsymptoticSubspaceIn D := hcomp.1.symm ▸ Submodule.mem_top
  exact LinearMap.mem_range.mp hy

lemma surjective_mollerWaveOut
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) :
    Function.Surjective (mollerWaveOut D) := fun y => by
  have hy : y ∈ AsymptoticSubspaceOut D := hcomp.2.symm ▸ Submodule.mem_top
  exact LinearMap.mem_range.mp hy

def mollerWaveInEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) :
    SymmFockHilbert D.mode.ν η ≃ₗᵢ[ℂ] D.Hilbert :=
  LinearIsometryEquiv.ofSurjective (mollerWaveIn D) (surjective_mollerWaveIn D hcomp)

def mollerWaveOutEquiv
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) :
    SymmFockHilbert D.mode.ν η ≃ₗᵢ[ℂ] D.Hilbert :=
  LinearIsometryEquiv.ofSurjective (mollerWaveOut D) (surjective_mollerWaveOut D hcomp)

def scatteringUnitary
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) :
    SymmFockHilbert D.mode.ν η ≃ₗᵢ[ℂ] SymmFockHilbert D.mode.ν η :=
  (mollerWaveInEquiv D hcomp).trans (mollerWaveOutEquiv D hcomp).symm

theorem mollerWaveOut_scatteringUnitary
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) (Ψ : SymmFockHilbert D.mode.ν η) :
    mollerWaveOut D (scatteringUnitary D hcomp Ψ) = mollerWaveIn D Ψ := by
  rw [← LinearIsometryEquiv.coe_ofSurjective (mollerWaveOut D) (surjective_mollerWaveOut D hcomp)]
  change mollerWaveOutEquiv D hcomp
    ((mollerWaveOutEquiv D hcomp).symm (mollerWaveInEquiv D hcomp Ψ)) = mollerWaveIn D Ψ
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem scatteringUnitary_eq_weak
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) :
    scatteringUnitary D hcomp = scatteringWeakUnitary D hcomp.toWeak := by
  apply LinearIsometryEquiv.ext
  intro Ψ
  apply (mollerWaveOut D).injective
  rw [mollerWaveOut_scatteringUnitary, mollerWaveOut_scatteringWeakUnitary]

theorem scatteringUnitary_toContinuousLinearMap
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) :
    (scatteringUnitary D hcomp :
      SymmFockHilbert D.mode.ν η →L[ℂ] SymmFockHilbert D.mode.ν η) =
      scatteringOperatorCLM D := by
  rw [scatteringUnitary_eq_weak D hcomp, scatteringWeakUnitary_toContinuousLinearMap]

theorem scatteringUnitary_apply
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) (Ψ : SymmFockHilbert D.mode.ν η) :
    scatteringUnitary D hcomp Ψ = scatteringOperatorCLM D Ψ :=
  ContinuousLinearMap.ext_iff.mp (scatteringUnitary_toContinuousLinearMap D hcomp) Ψ

@[simp]
theorem scatteringUnitary_vacuum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) :
    scatteringUnitary D hcomp (symmFockVacuum D.mode.ν η) = symmFockVacuum D.mode.ν η := by
  rw [scatteringUnitary_apply, scatteringOperatorCLM_vacuum]

@[simp]
theorem scatteringUnitary_oneParticle
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D)
    (s : Fin D.mode.ν) (f : SmoothWavepacket) :
    scatteringUnitary D hcomp (symmFockOneParticleVec D.mode.ν η s f) =
      symmFockOneParticleVec D.mode.ν η s f := by
  rw [scatteringUnitary_apply, scatteringOperatorCLM_oneParticle]

theorem scatteringUnitary_comm_translate
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hcomp : AsymptoticCompleteness D) (a : Fin 4 → ℝ)
    (Ψ : SymmFockHilbert D.mode.ν η) :
    scatteringUnitary D hcomp (symmFockMinkowskiTranslate m D.mode.ν η a Ψ) =
      symmFockMinkowskiTranslate m D.mode.ν η a (scatteringUnitary D hcomp Ψ) := by
  rw [scatteringUnitary_apply, scatteringUnitary_apply, scatteringOperatorCLM_comm_translate]

end

end

end QFT

namespace QFT

noncomputable section

lemma minkowskiInner_massShellVec_ge_sq (m : ℝ) (q₁ q₂ : Fin 3 → ℝ) :
    m ^ 2 ≤ minkowskiInner (massShellVec m q₁) (massShellVec m q₂) := by
  let E₁ := massShellEnergy m q₁
  let E₂ := massShellEnergy m q₂
  let d := q₁ 0 * q₂ 0 + q₁ 1 * q₂ 1 + q₁ 2 * q₂ 2
  have hE₁_nn : 0 ≤ E₁ := Real.sqrt_nonneg _
  have hE₂_nn : 0 ≤ E₂ := Real.sqrt_nonneg _
  have hE₁ : E₁ ^ 2 = m ^ 2 + (q₁ 0) ^ 2 + (q₁ 1) ^ 2 + (q₁ 2) ^ 2 := by
    simpa [E₁, massShellSpatialSq, add_assoc] using massShellEnergy_sq m q₁
  have hE₂ : E₂ ^ 2 = m ^ 2 + (q₂ 0) ^ 2 + (q₂ 1) ^ 2 + (q₂ 2) ^ 2 := by
    simpa [E₂, massShellSpatialSq, add_assoc] using massShellEnergy_sq m q₂
  have h_mink : minkowskiInner (massShellVec m q₁) (massShellVec m q₂) = E₁ * E₂ - d := by
    rw [minkowskiInner_explicit]
    dsimp [massShellVec, E₁, E₂, d]
    ring
  rw [h_mink]
  by_cases hd : m ^ 2 + d ≤ 0
  · have hprod : 0 ≤ E₁ * E₂ := mul_nonneg hE₁_nn hE₂_nn
    linarith
  · have h_id :
        E₁ ^ 2 * E₂ ^ 2 - (m ^ 2 + d) ^ 2 =
          m ^ 2 * ((q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2 + (q₁ 2 - q₂ 2) ^ 2) +
            ((q₁ 0 * q₂ 1 - q₁ 1 * q₂ 0) ^ 2 +
              (q₁ 1 * q₂ 2 - q₁ 2 * q₂ 1) ^ 2 +
              (q₁ 2 * q₂ 0 - q₁ 0 * q₂ 2) ^ 2) := by
      rw [hE₁, hE₂]
      dsimp [d]
      ring
    have h_diff_nn : 0 ≤ (E₁ * E₂) ^ 2 - (m ^ 2 + d) ^ 2 := by
      have h_pow : (E₁ * E₂) ^ 2 = E₁ ^ 2 * E₂ ^ 2 := by ring
      rw [h_pow, h_id]
      positivity
    have h_le : m ^ 2 + d ≤ E₁ * E₂ := by
      nlinarith [mul_nonneg hE₁_nn hE₂_nn]
    linarith

lemma minkowskiInner_sum_massShellVec_eq {κ : Type*} (m : ℝ) (S : Finset κ)
    (p : κ → Fin 3 → ℝ) :
    minkowskiInner (∑ c ∈ S, massShellVec m (p c)) (∑ c ∈ S, massShellVec m (p c)) =
      ∑ c₁ ∈ S, ∑ c₂ ∈ S, minkowskiInner (massShellVec m (p c₁)) (massShellVec m (p c₂)) := by
  have hcoord : ∀ μ : Fin 4,
      (∑ c ∈ S, massShellVec m (p c)) μ * (∑ c ∈ S, massShellVec m (p c)) μ =
        ∑ c₁ ∈ S, ∑ c₂ ∈ S, massShellVec m (p c₁) μ * massShellVec m (p c₂) μ := by
    intro μ
    simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [minkowskiInner_explicit, hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  simp_rw [minkowskiInner_explicit, ← Finset.sum_sub_distrib]

lemma sum_massShellVec_mem_massGapSpectrum {κ : Type*} {m : ℝ} (hm : 0 < m) (S : Finset κ)
    (p : κ → Fin 3 → ℝ) :
    (∑ c ∈ S, massShellVec m (p c)) ∈ massGapSpectrum m (2 * m) := by
  classical
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    exact zero_mem_massGapSpectrum m (2 * m)
  · by_cases h1 : S.card = 1
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
      rw [hc, Finset.sum_singleton]
      exact Or.inr (Or.inl (massShellVec_mem_posMassShell hm (p c)))
    · have h2 : 2 ≤ S.card := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · rw [Finset.sum_apply]
        exact Finset.sum_pos (fun c _ => massShellEnergy_pos hm (p c)) hne
      · rw [minkowskiInner_sum_massShellVec_eq]
        have h_low :
            (∑ c₁ ∈ S, ∑ c₂ ∈ S, m ^ 2) ≤
              ∑ c₁ ∈ S, ∑ c₂ ∈ S,
                minkowskiInner (massShellVec m (p c₁)) (massShellVec m (p c₂)) :=
          Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ =>
            minkowskiInner_massShellVec_ge_sq m (p c₁) (p c₂)
        have h_card_real : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
        have h_sum_eq :
            (∑ _c₁ ∈ S, ∑ _c₂ ∈ S, m ^ 2) = ((S.card : ℝ) * (S.card : ℝ)) * m ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have h_4m : (2 * m) ^ 2 ≤ ((S.card : ℝ) * (S.card : ℝ)) * m ^ 2 := by
          have h4 : (4 : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by nlinarith
          have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
          nlinarith
        exact h_4m.trans (h_sum_eq ▸ h_low)

theorem wickMassShell_massGapSpectrumCondition {κ : Type*} {m : ℝ} (hm : 0 < m) (η : ℂ)
    {C : (Fin 2 → κ) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C) :
    MassGapSpectrumCondition m (2 * m) (wickMassShellW m η C hC) := by
  intro n α f ⟨U, _hU_open, hU_sub, hU_zero⟩
  rw [wickMassShellW_apply]
  refine Finset.sum_eq_zero fun P _ => ?_
  have h_int0 :
      (∫ p : P.Chord → Fin 3 → ℝ,
        wickChordWeight m C P α p * minkowskiFourier f (P.momentum m p)) = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have h_mem : P.momentum m p ∈ massGapSpectralRegion m (2 * m) n := by
      refine ⟨(P.momentum_mem_forwardConeSpectralRegion hm p).1, fun k => ?_⟩
      have h_psum :
          partial_sum_p n (P.momentum m p) k =
            ∑ c ∈ Finset.univ.filter (fun c : P.Chord => c.1 ≤ k ∧ k < P.mate c.1),
              massShellVec m (p c) := by
        unfold partial_sum_p
        simp_rw [P.momentum_eq_sum m p, Finset.sum_apply]
        rw [Finset.sum_comm]
        have h_each :
            (∑ c : P.Chord, ∑ i ∈ Finset.univ.filter (· ≤ k),
              chordTwoPointMomentum P c (massShellVec m (p c)) i) =
              ∑ c : P.Chord,
                if c.1 ≤ k ∧ k < P.mate c.1 then massShellVec m (p c) else 0 :=
          Finset.sum_congr rfl fun c _ =>
            partial_sum_chordTwoPointMomentum P c (massShellVec m (p c)) k
        rw [h_each, ← Finset.sum_filter]
      rw [h_psum]
      exact sum_massShellVec_mem_massGapSpectrum hm _ (fun c => p c)
    rw [hU_zero _ (hU_sub h_mem), mul_zero]
    rfl
  rw [h_int0, mul_zero]

lemma liftSectorToFock_finsetSum {κ : Type*} (ν r : ℕ) (S : Finset κ)
    (g : κ → FockSectorDom ν r → ℂ)
    (hg_meas : ∀ k : κ, Measurable (g k))
    (hg_mem : ∀ k : κ, MemLp (g k) 2 (fockSectorMeasure ν r))
    (hsum_meas : Measurable (∑ k ∈ S, g k))
    (hsum_mem : MemLp (∑ k ∈ S, g k) 2 (fockSectorMeasure ν r)) :
    liftSectorToFock ν r (∑ k ∈ S, g k) hsum_meas hsum_mem =
      ∑ k ∈ S, liftSectorToFock ν r (g k) (hg_meas k) (hg_mem k) := by
  classical
  revert hsum_meas hsum_mem
  induction S using Finset.induction with
  | empty =>
    intro hm h
    refine (liftSectorToFock_congr hm h measurable_const MemLp.zero
      fun x => congrFun Finset.sum_empty x).trans ?_
    exact liftSectorToFock_zero ν r
  | @insert a S ha ih =>
    intro hm h
    have hs_meas : Measurable (∑ k ∈ S, g k) := by
      have h_eq : (∑ k ∈ S, g k) = fun x => ∑ k ∈ S, g k x := by ext x; simp
      rw [h_eq]
      exact Finset.measurable_fun_sum S fun k _ => hg_meas k
    have hs_mem : MemLp (∑ k ∈ S, g k) 2 (fockSectorMeasure ν r) :=
      MeasureTheory.memLp_finsetSum' S fun k _ => hg_mem k
    have h_eq : ∀ x, (∑ k ∈ insert a S, g k) x = (g a + ∑ k ∈ S, g k) x := fun x => by
      simp [Finset.sum_insert ha]
    rw [liftSectorToFock_congr hm h ((hg_meas a).add hs_meas) ((hg_mem a).add hs_mem) h_eq,
      liftSectorToFock_add (hg_meas a) (hg_mem a) hs_meas hs_mem,
      ih hs_meas hs_mem, Finset.sum_insert ha]

lemma symmSector_finsetSum {κ : Type*} (ν r : ℕ) (η : ℂ) (S : Finset κ)
    (g : κ → FockSectorDom ν r → ℂ) :
    symmSector ν r η (∑ k ∈ S, g k) = ∑ k ∈ S, symmSector ν r η (g k) := by
  ext x
  unfold symmSector
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma fockMomentumVec_mem_symmFockSubmodule {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (j : ℕ) (α : Fin j → ι) (φ : (Fin j → Fin 4 → ℝ) → ℂ)
    (hφ : PartialMomentumBound m j φ) :
    fockMomentumVec M_mode hC j α φ hφ ∈ SymmFockSubmodule M_mode.ν η := by
  unfold fockMomentumVec
  refine Submodule.sum_mem _ fun r _ => ?_
  exact liftSectorToFock_symmSector_mem M_mode.hη
    (measurable_fockRawSector M_mode hC r α hφ)
    (memLp_fockRawSector M_mode hC r α hφ)

def symmFockSchwartzVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R_rep : HolomorphicLorentzRep ι} {S : StarStructure R_rep}
    {m : ℝ} {η : ℂ} {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ}
    (M_mode : MassShellModeData R_rep S m η C) (hC : MassShellCoeffData m C)
    (j : ℕ) (α : Fin j → ι) (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    SymmFockHilbert M_mode.ν η :=
  ⟨fockSchwartzVec M_mode hC j α f,
    fockMomentumVec_mem_symmFockSubmodule M_mode hC j α (minkowskiFourier f)
      (partialMomentumBound_minkowskiFourier m j f)⟩

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SchwartzFieldConfig (κ : Type*) : Type _ :=
  Σ (j : ℕ), (Fin j → κ) × SchwartzMap (Fin j → Fin 4 → ℝ) ℂ

lemma dense_span_wightmanSchwartzVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    (WData : WightmanPositiveData R S) :
    Dense (Submodule.span ℂ (Set.range (fun cfg : SchwartzFieldConfig ι =>
      wightmanSchwartzVec WData cfg.1 cfg.2.1 cfg.2.2)) : Set (WightmanHilbert WData)) := by
  let K : Submodule ℂ (WightmanHilbert WData) :=
    Submodule.span ℂ (Set.range (fun cfg : SchwartzFieldConfig ι =>
      wightmanSchwartzVec WData cfg.1 cfg.2.1 cfg.2.2))
  change Dense (K : Set (WightmanHilbert WData))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← K.orthogonal_orthogonal_eq_closure]
  have hK_bot : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro Φ hΦ
    refine eq_zero_of_inner_wightmanBasis_eq_zero WData fun A => ?_
    have hmem : wightmanBasis WData A ∈ K := by
      rw [← wightmanSchwartzVec_compact WData A.1 A.2.1 A.2.2]
      exact Submodule.subset_span ⟨⟨A.1, A.2.1, A.2.2.val⟩, rfl⟩
    exact (Submodule.mem_orthogonal K Φ).mp hΦ _ hmem
  rw [hK_bot, Submodule.bot_orthogonal_eq_top]

def wickWightmanToSymmFock
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hW : D.wightman.WData.W = wickMassShellW m η D.C_shell D.hC)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (D.C_shell α q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * D.C_shell (β ∘ Fin.rev) q) :
    D.Hilbert →ₗᵢ[ℂ] SymmFockHilbert D.mode.ν η :=
  (exists_unique_linearIsometry_of_inner_eq_of_dense
    (fun cfg : SchwartzFieldConfig ι =>
      wightmanSchwartzVec D.wightman.WData cfg.1 cfg.2.1 cfg.2.2)
    (fun cfg : SchwartzFieldConfig ι =>
      symmFockSchwartzVec D.mode D.hC cfg.1 cfg.2.1 cfg.2.2)
    (fun ⟨j, α, f⟩ ⟨k, α', g⟩ => by
      change ⟪fockSchwartzVec D.mode D.hC j α f, fockSchwartzVec D.mode D.hC k α' g⟫_ℂ =
        ⟪wightmanSchwartzVec D.wightman.WData j α f,
          wightmanSchwartzVec D.wightman.WData k α' g⟫_ℂ
      rw [inner_fockSchwartzVec_eq_wickMassShellW D.mode D.hC hC_herm j k α α' f g
        (borchersConcatSchwartz j k f g) (borchersConcatSchwartz_apply j k f g), ← hW,
        inner_wightmanSchwartzVec])
    (dense_span_wightmanSchwartzVec D.wightman.WData)).choose

theorem wickWightmanToSymmFock_wightmanSchwartzVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hW : D.wightman.WData.W = wickMassShellW m η D.C_shell D.hC)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (D.C_shell α q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * D.C_shell (β ∘ Fin.rev) q)
    (j : ℕ) (α : Fin j → ι) (f : SchwartzMap (Fin j → Fin 4 → ℝ) ℂ) :
    wickWightmanToSymmFock D hW hC_herm (wightmanSchwartzVec D.wightman.WData j α f) =
      symmFockSchwartzVec D.mode D.hC j α f :=
  (exists_unique_linearIsometry_of_inner_eq_of_dense
    (fun cfg : SchwartzFieldConfig ι =>
      wightmanSchwartzVec D.wightman.WData cfg.1 cfg.2.1 cfg.2.2)
    (fun cfg : SchwartzFieldConfig ι =>
      symmFockSchwartzVec D.mode D.hC cfg.1 cfg.2.1 cfg.2.2)
    (fun ⟨j₁, α₁, f₁⟩ ⟨k₁, α'₁, g₁⟩ => by
      change ⟪fockSchwartzVec D.mode D.hC j₁ α₁ f₁,
          fockSchwartzVec D.mode D.hC k₁ α'₁ g₁⟫_ℂ =
        ⟪wightmanSchwartzVec D.wightman.WData j₁ α₁ f₁,
          wightmanSchwartzVec D.wightman.WData k₁ α'₁ g₁⟫_ℂ
      rw [inner_fockSchwartzVec_eq_wickMassShellW D.mode D.hC hC_herm j₁ k₁ α₁ α'₁ f₁ g₁
        (borchersConcatSchwartz j₁ k₁ f₁ g₁) (borchersConcatSchwartz_apply j₁ k₁ f₁ g₁), ← hW,
        inner_wightmanSchwartzVec])
    (dense_span_wightmanSchwartzVec D.wightman.WData)).choose_spec.1 ⟨j, α, f⟩

theorem wickWightmanToSymmFock_wightmanIndexedVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hW : D.wightman.WData.W = wickMassShellW m η D.C_shell D.hC)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (D.C_shell α q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * D.C_shell (β ∘ Fin.rev) q)
    (k : ℕ) (Φ : IndexedSchwartz ι k) :
    wickWightmanToSymmFock D hW hC_herm (wightmanIndexedVec D.wightman.WData k Φ) =
      ∑ α : Fin k → ι, symmFockSchwartzVec D.mode D.hC k α (Φ α) := by
  unfold wightmanIndexedVec
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  exact wickWightmanToSymmFock_wightmanSchwartzVec D hW hC_herm k α (Φ α)

lemma minkowskiFourier_schwartzChain (r : ℕ)
    (ψ : Fin r → SchwartzMap (Fin 1 → Fin 4 → ℝ) ℂ) (q : Fin r → Fin 4 → ℝ) :
    minkowskiFourier (schwartzChain r ψ) q =
      ∏ i : Fin r, minkowskiFourier (ψ i) (fun _ => q i) := by
  induction r with
  | zero =>
    dsimp [schwartzChain]
    rw [minkowskiFourier_fin0, Subsingleton.elim q 0, momentumWavepacketSchwartz_zero_zero_apply,
      Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    dsimp [schwartzChain]
    rw [minkowskiFourier_schwartzPrepend, ih, Fin.prod_univ_succ]
    rfl

lemma minkowskiFourier_haagRuelleIndexedTest_posMassShell_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s₀ : Fin D.mode.ν) (f₀ : SmoothWavepacket) (t : ℝ) (α₀ : ι) (p : Fin 3 → ℝ) :
    minkowskiFourier (haagRuelleIndexedTest D s₀ f₀ t α₀) (fun _ => massShellVec m p) = 0 := by
  have h_eq : (fun _ : Fin 1 => massShellVec m p) = fun _ => -(-massShellVec m p) := by
    ext i μ
    simp
  have h_not : -massShellVec m p ∉ tsupport (massShellCutoff m M D.hm D.hM) := by
    intro h_ts
    have hb := (tsupport_massShellCutoff_bounds D.hm D.hM h_ts).1
    have h0 : (-massShellVec m p) 0 = -massShellEnergy m p := rfl
    have he := massShellEnergy_pos D.hm p
    linarith [D.hm]
  rw [h_eq]
  exact minkowskiFourier_haagRuelleTestFn_eq_zero_of_notMem D.hm D.hM
    (dualModeWavepacket D s₀ α₀ f₀) t h_not

lemma minkowskiFourier_haagRuelleIndexedTest_negMassShell
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (s₀ : Fin D.mode.ν) (f₀ : SmoothWavepacket) (t : ℝ) (α₀ : ι) (k : Fin 3 → ℝ) :
    minkowskiFourier (haagRuelleIndexedTest D s₀ f₀ t α₀) (fun _ => -massShellVec m k) =
      D.dual_w s₀ k α₀ * f₀.amp k := by
  dsimp [haagRuelleIndexedTest]
  rw [minkowskiFourier_haagRuelleTestFn_massShell, dualModeWavepacket_apply]

def idPartialPairing (r : ℕ) : PartialPairing r r where
  unpaired := id
  strictMono_unpaired := strictMono_id
  mate := 1
  involutive _ := rfl
  fixed_iff i := ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩

lemma partialPairing_eq_idPartialPairing {r : ℕ} (L : PartialPairing r r) :
    L = idPartialPairing r := by
  refine PartialPairing.ext_mate ?_
  apply Equiv.ext
  intro i
  change L.mate i = i
  rw [L.fixed_iff i]
  exact Finite.surjective_of_injective L.unpaired_injective i

lemma isEmpty_internalChord_idPartialPairing (r : ℕ) :
    IsEmpty (idPartialPairing r).InternalChord :=
  ⟨fun c => lt_irrefl c.1 c.2⟩

lemma partialCross_idPartialPairing (r : ℕ) :
    (idPartialPairing r).partialCross = 0 := by
  have hint : (idPartialPairing r).internalCross = 0 := by
    unfold PartialPairing.internalCross
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ij _ h
    have hm : (idPartialPairing r).mate ij.1 = ij.1 := rfl
    rw [hm] at h
    exact lt_irrefl _ (lt_trans h.1 h.2.1)
  have hopen : (idPartialPairing r).openCross = 0 := by
    unfold PartialPairing.openCross
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ca _ h
    have hm : (idPartialPairing r).mate ca.1 = ca.1 := rfl
    rw [hm] at h
    exact lt_irrefl _ (lt_trans h.1 h.2)
  unfold PartialPairing.partialCross
  rw [hint, hopen]

lemma fockRawSector_haagRuelleChain_lt_eq_zero
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r r' : ℕ) (hrr : r' < r) (γ : Fin r → ι)
    (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket) (t : ℝ) :
    fockRawSector D.mode r' γ (minkowskiFourier (haagRuelleChain D r s f t γ)) = 0 := by
  ext x
  unfold fockRawSector
  refine Finset.sum_eq_zero fun L _ => ?_
  have h_not_surj : ¬ Function.Surjective L.unpaired := by
    intro hsurj
    have hle := Fintype.card_le_of_surjective L.unpaired hsurj
    simp at hle
    omega
  have hex : ∃ i₀ : Fin r, ¬ ∃ a : Fin r', L.unpaired a = i₀ := by
    by_contra h_all
    refine h_not_surj fun i₀ => ?_
    by_contra h_none
    exact h_all ⟨i₀, h_none⟩
  rcases hex with ⟨i₀, hi₀⟩
  have h_ne : L.mate i₀ ≠ i₀ := fun hm => hi₀ ((L.fixed_iff i₀).mp hm)
  let c₀ : L.InternalChord :=
    if hlt : i₀ < L.mate i₀ then ⟨i₀, hlt⟩
    else ⟨L.mate i₀, by
      have hgt : L.mate i₀ < i₀ := (lt_or_gt_of_ne h_ne.symm).resolve_left hlt
      simpa [L.mate_mate] using hgt⟩
  have h_int0 :
      (∫ p_int : L.InternalChord → Fin 3 → ℝ,
        fockPartialIntWeight m D.C_shell γ L p_int *
          minkowskiFourier (haagRuelleChain D r s f t γ) (L.partialMomentum m p_int x.1)) =
        0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p_int => ?_)
    dsimp only
    have h_four0 :
        minkowskiFourier (haagRuelleChain D r s f t γ) (L.partialMomentum m p_int x.1) = 0 := by
      dsimp [haagRuelleChain]
      rw [indexedChain_apply, minkowskiFourier_schwartzChain]
      refine Finset.prod_eq_zero (Finset.mem_univ c₀.1) ?_
      rw [L.partialMomentum_fst]
      exact minkowskiFourier_haagRuelleIndexedTest_posMassShell_eq_zero D
        (s c₀.1) (f c₀.1) t (γ c₀.1) (p_int c₀)
    rw [h_four0, mul_zero]
    rfl
  unfold fockPartialTerm
  rw [h_int0, mul_zero]

lemma fockRawSector_haagRuelleChain_self_sum
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket) (t : ℝ) :
    (∑ γ : Fin r → ι,
      fockRawSector D.mode r γ (minkowskiFourier (haagRuelleChain D r s f t γ))) =
      fockProdAmp D.mode.ν r s f := by
  ext ⟨k_ext, s_ext⟩
  rw [Finset.sum_apply]
  have : IsEmpty (idPartialPairing r).InternalChord := isEmpty_internalChord_idPartialPairing r
  have h_each :
      ∀ γ : Fin r → ι,
        fockRawSector D.mode r γ (minkowskiFourier (haagRuelleChain D r s f t γ))
          (k_ext, s_ext) =
          ∏ a : Fin r,
            (D.mode.w (s_ext a) (k_ext a) (γ a) * (D.dual_w (s a) (k_ext a) (γ a) *
              (f a).amp (k_ext a))) := by
    intro γ
    unfold fockRawSector
    rw [Finset.sum_eq_single (idPartialPairing r)]
    · unfold fockPartialTerm
      rw [partialCross_idPartialPairing, pow_zero, one_mul]
      have h_int :
          (∫ p_int : (idPartialPairing r).InternalChord → Fin 3 → ℝ,
            fockPartialIntWeight m D.C_shell γ (idPartialPairing r) p_int *
              minkowskiFourier (haagRuelleChain D r s f t γ)
                ((idPartialPairing r).partialMomentum m p_int k_ext)) =
            ∏ a : Fin r, (D.dual_w (s a) (k_ext a) (γ a) * (f a).amp (k_ext a)) := by
        have h_fn :
            (fun p_int : (idPartialPairing r).InternalChord → Fin 3 → ℝ =>
              fockPartialIntWeight m D.C_shell γ (idPartialPairing r) p_int *
                minkowskiFourier (haagRuelleChain D r s f t γ)
                  ((idPartialPairing r).partialMomentum m p_int k_ext)) =
              fun _ => ∏ a : Fin r, (D.dual_w (s a) (k_ext a) (γ a) * (f a).amp (k_ext a)) := by
          ext p_int
          have hwt : fockPartialIntWeight m D.C_shell γ (idPartialPairing r) p_int = 1 := by
            unfold fockPartialIntWeight
            exact Fintype.prod_eq_one _ fun c => isEmptyElim c
          rw [hwt, one_mul]
          dsimp [haagRuelleChain]
          rw [indexedChain_apply, minkowskiFourier_schwartzChain]
          refine Finset.prod_congr rfl fun a _ => ?_
          have hm_id : (idPartialPairing r).partialMomentum m p_int k_ext a =
              -massShellVec m (k_ext a) :=
            (idPartialPairing r).partialMomentum_unpaired m p_int k_ext a
          rw [hm_id]
          exact minkowskiFourier_haagRuelleIndexedTest_negMassShell D
            (s a) (f a) t (γ a) (k_ext a)
        rw [h_fn, integral_const]
        have hvol : (volume : Measure ((idPartialPairing r).InternalChord → Fin 3 → ℝ))
            Set.univ = 1 := by
          rw [volume_pi, Measure.pi_univ]
          simp
        simp [Measure.real, hvol]
      rw [h_int, ← Finset.prod_mul_distrib]
      rfl
    · intro L _ hL
      exact False.elim (hL (partialPairing_eq_idPartialPairing L))
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [h_each]
  rw [← Fintype.prod_sum (fun a α =>
    D.mode.w (s_ext a) (k_ext a) α * (D.dual_w (s a) (k_ext a) α * (f a).amp (k_ext a)))]
  have h_prod :
      (∏ a : Fin r, ∑ α : ι,
        D.mode.w (s_ext a) (k_ext a) α * (D.dual_w (s a) (k_ext a) α * (f a).amp (k_ext a))) =
        ∏ a : Fin r, (if s_ext a = s a then (f a).amp (k_ext a) else 0) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    have h_mul :
        (∑ α : ι, D.mode.w (s_ext a) (k_ext a) α *
          (D.dual_w (s a) (k_ext a) α * (f a).amp (k_ext a))) =
          (∑ α : ι, D.mode.w (s_ext a) (k_ext a) α * D.dual_w (s a) (k_ext a) α) *
            (f a).amp (k_ext a) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    rw [h_mul, D.dual_orthonormal (s_ext a) (s a) (k_ext a)]
    split_ifs <;> simp
  rw [h_prod]
  dsimp [fockProdAmp]
  by_cases hs : s_ext = s
  · rw [ite_eq_left hs]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [ite_eq_left (congrFun hs a)]
  · rw [ite_eq_right hs]
    have hex : ∃ a : Fin r, s_ext a ≠ s a := by
      by_contra h_all
      exact hs (funext fun a => by by_contra hne; exact h_all ⟨a, hne⟩)
    rcases hex with ⟨a, ha⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

theorem wickWightmanToSymmFock_haagRuelleChainVec
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hW : D.wightman.WData.W = wickMassShellW m η D.C_shell D.hC)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (D.C_shell α q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * D.C_shell (β ∘ Fin.rev) q)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket) (t : ℝ) :
    wickWightmanToSymmFock D hW hC_herm (haagRuelleChainVec D r s f t) =
      symmFockMultiParticleVec D.mode.ν η D.mode.hη r s f := by
  apply Subtype.ext
  change (wickWightmanToSymmFock D hW hC_herm
      (wightmanIndexedVec D.wightman.WData r (haagRuelleChain D r s f t)) : FockHilbert D.mode.ν) =
    (symmFockMultiParticleVec D.mode.ν η D.mode.hη r s f : FockHilbert D.mode.ν)
  rw [wickWightmanToSymmFock_wightmanIndexedVec, coe_symmFockMultiParticleVec, Submodule.coe_sum]
  have h_each :
      ∀ γ : Fin r → ι,
        (symmFockSchwartzVec D.mode D.hC r γ (haagRuelleChain D r s f t γ) :
          FockHilbert D.mode.ν) =
          liftSectorToFock D.mode.ν r
            (symmSector D.mode.ν r η
              (fockRawSector D.mode r γ (minkowskiFourier (haagRuelleChain D r s f t γ))))
            (measurable_symmSector η (measurable_fockRawSector D.mode D.hC r γ
              (partialMomentumBound_minkowskiFourier m r _)))
            (memLp_symmSector η (memLp_fockRawSector D.mode D.hC r γ
              (partialMomentumBound_minkowskiFourier m r _))) := by
    intro γ
    change fockMomentumVec D.mode D.hC r γ (minkowskiFourier (haagRuelleChain D r s f t γ))
      (partialMomentumBound_minkowskiFourier m r _) = _
    unfold fockMomentumVec
    rw [Finset.sum_range_succ]
    have h_lt0 :
        (∑ r' ∈ Finset.range r,
          liftSectorToFock D.mode.ν r'
            (symmSector D.mode.ν r' η
              (fockRawSector D.mode r' γ (minkowskiFourier (haagRuelleChain D r s f t γ))))
            (measurable_symmSector η (measurable_fockRawSector D.mode D.hC r' γ
              (partialMomentumBound_minkowskiFourier m r _)))
            (memLp_symmSector η (memLp_fockRawSector D.mode D.hC r' γ
              (partialMomentumBound_minkowskiFourier m r _)))) = 0 := by
      refine Finset.sum_eq_zero fun r' hr' => ?_
      have h_raw0 :
          fockRawSector D.mode r' γ (minkowskiFourier (haagRuelleChain D r s f t γ)) = 0 :=
        fockRawSector_haagRuelleChain_lt_eq_zero D r r' (Finset.mem_range.mp hr') γ s f t
      have h_symm0 :
          symmSector D.mode.ν r' η
            (fockRawSector D.mode r' γ (minkowskiFourier (haagRuelleChain D r s f t γ))) = 0 := by
        rw [h_raw0]
        ext y
        simp [symmSector]
      have h_lift_congr :
          liftSectorToFock D.mode.ν r'
              (symmSector D.mode.ν r' η
                (fockRawSector D.mode r' γ (minkowskiFourier (haagRuelleChain D r s f t γ))))
              (measurable_symmSector η (measurable_fockRawSector D.mode D.hC r' γ
                (partialMomentumBound_minkowskiFourier m r _)))
              (memLp_symmSector η (memLp_fockRawSector D.mode D.hC r' γ
                (partialMomentumBound_minkowskiFourier m r _))) =
            liftSectorToFock D.mode.ν r' 0 measurable_const MemLp.zero :=
        liftSectorToFock_congr _ _ measurable_const MemLp.zero (fun y => congrFun h_symm0 y)
      rw [h_lift_congr, liftSectorToFock_zero]
    rw [h_lt0, zero_add]
  simp_rw [h_each]
  let G : (Fin r → ι) → FockSectorDom D.mode.ν r → ℂ := fun γ =>
    symmSector D.mode.ν r η
      (fockRawSector D.mode r γ (minkowskiFourier (haagRuelleChain D r s f t γ)))
  have hG_meas : ∀ γ, Measurable (G γ) := fun γ =>
    measurable_symmSector η (measurable_fockRawSector D.mode D.hC r γ
      (partialMomentumBound_minkowskiFourier m r _))
  have hG_mem : ∀ γ, MemLp (G γ) 2 (fockSectorMeasure D.mode.ν r) := fun γ =>
    memLp_symmSector η (memLp_fockRawSector D.mode D.hC r γ
      (partialMomentumBound_minkowskiFourier m r _))
  have hsum_meas : Measurable (∑ γ ∈ (Finset.univ : Finset (Fin r → ι)), G γ) := by
    have h_eq : (∑ γ ∈ (Finset.univ : Finset (Fin r → ι)), G γ) =
        fun y => ∑ γ : Fin r → ι, G γ y := by ext y; simp
    rw [h_eq]
    exact Finset.measurable_fun_sum Finset.univ fun γ _ => hG_meas γ
  have hsum_mem : MemLp (∑ γ ∈ (Finset.univ : Finset (Fin r → ι)), G γ) 2
      (fockSectorMeasure D.mode.ν r) :=
    MeasureTheory.memLp_finsetSum' Finset.univ fun γ _ => hG_mem γ
  rw [← liftSectorToFock_finsetSum D.mode.ν r Finset.univ G hG_meas hG_mem hsum_meas hsum_mem]
  have h_sum_eq :
      (∑ γ ∈ (Finset.univ : Finset (Fin r → ι)), G γ) =
        symmSector D.mode.ν r η (fockProdAmp D.mode.ν r s f) := by
    dsimp [G]
    rw [← symmSector_finsetSum, fockRawSector_haagRuelleChain_self_sum]
  exact liftSectorToFock_congr hsum_meas hsum_mem _ _ (fun y => congrFun h_sum_eq y)

theorem haagRuelleChainVec_wick_time_indep
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hW : D.wightman.WData.W = wickMassShellW m η D.C_shell D.hC)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (D.C_shell α q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * D.C_shell (β ∘ Fin.rev) q)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket) (t : ℝ) :
    haagRuelleChainVec D r s f t = haagRuelleChainVec D r s f 0 := by
  apply (wickWightmanToSymmFock D hW hC_herm).injective
  rw [wickWightmanToSymmFock_haagRuelleChainVec, wickWightmanToSymmFock_haagRuelleChainVec]

theorem haagRuelleOutVec_eq_haagRuelleChainVec_of_wickMassShell
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hW : D.wightman.WData.W = wickMassShellW m η D.C_shell D.hC)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (D.C_shell α q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * D.C_shell (β ∘ Fin.rev) q)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    haagRuelleOutVec D r s f hf = haagRuelleChainVec D r s f 0 := by
  have ht := tendsto_haagRuelleChainVec_atTop D r s f hf
  have hconst : haagRuelleChainVec D r s f = fun _ => haagRuelleChainVec D r s f 0 :=
    funext fun t => haagRuelleChainVec_wick_time_indep D hW hC_herm r s f t
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem haagRuelleInVec_eq_haagRuelleChainVec_of_wickMassShell
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hW : D.wightman.WData.W = wickMassShellW m η D.C_shell D.hC)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (D.C_shell α q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * D.C_shell (β ∘ Fin.rev) q)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    haagRuelleInVec D r s f hf = haagRuelleChainVec D r s f 0 := by
  have ht := tendsto_haagRuelleChainVec_atBot D r s f hf
  have hconst : haagRuelleChainVec D r s f = fun _ => haagRuelleChainVec D r s f 0 :=
    funext fun t => haagRuelleChainVec_wick_time_indep D hW hC_herm r s f t
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem haagRuelleOutVec_eq_inVec_of_wickMassShell
    {R : HolomorphicLorentzRep ι} {S : StarStructure R}
    {m M : ℝ} {η : ℂ} (D : IsolatedMassShellData R S m M η)
    (hW : D.wightman.WData.W = wickMassShellW m η D.C_shell D.hC)
    (hC_herm : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      star (D.C_shell α q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, S.C (α i) (β i)) * D.C_shell (β ∘ Fin.rev) q)
    (r : ℕ) (s : Fin r → Fin D.mode.ν) (f : Fin r → SmoothWavepacket)
    (hf : Pairwise fun i j : Fin r => VelocityDisjoint m (f i) (f j)) :
    haagRuelleOutVec D r s f hf = haagRuelleInVec D r s f hf :=
  (haagRuelleOutVec_eq_haagRuelleChainVec_of_wickMassShell D hW hC_herm r s f hf).trans
    (haagRuelleInVec_eq_haagRuelleChainVec_of_wickMassShell D hW hC_herm r s f hf).symm


end

end

end QFT
