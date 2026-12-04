import QFT.Envelope.Core.Statements
import QFT.Envelope.Core.Spacelike
import QFT.Envelope.FourPoint.Base

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.MatrixAnalysis Geometry.PolarDecomposition
open Filter Complex Matrix MeasureTheory

namespace QFT

noncomputable section

def specialRealToComplexLorentz :
    SpecialRealLorentzGroup →* SpecialSpecialComplexLorentzGroup where
  toFun R :=
    ⟨⟨RingHom.mapMatrix (algebraMap ℝ ℂ) R.val.val,
      RingHom.mapMatrix (algebraMap ℝ ℂ) R.val.inv,
      by
        rw [← RingHom.map_mul, R.val.val_inv, RingHom.map_one],
      by
        rw [← RingHom.map_mul, R.val.inv_val, RingHom.map_one]⟩,
      by
        have ht : Matrix.transpose (RingHom.mapMatrix (algebraMap ℝ ℂ) R.val.val) =
            RingHom.mapMatrix (algebraMap ℝ ℂ) (Matrix.transpose R.val.val) := rfl
        have h1 : Matrix.transpose (RingHom.mapMatrix (algebraMap ℝ ℂ) R.val.val) *
            minkowskiMetric * RingHom.mapMatrix (algebraMap ℝ ℂ) R.val.val =
            minkowskiMetric := by
          rw [minkowskiMetric_eq_map, ht, ← RingHom.map_mul, ← RingHom.map_mul, R.property.1]
        have h2 : (RingHom.mapMatrix (algebraMap ℝ ℂ) R.val.val).det = 1 := by
          rw [← RingHom.map_det (algebraMap ℝ ℂ) R.val.val, R.property.2, RingHom.map_one]
        exact ⟨h1, h2⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change RingHom.mapMatrix (algebraMap ℝ ℂ) (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1
    exact RingHom.map_one _
  map_mul' R₁ R₂ := by
    apply Subtype.ext
    apply Units.ext
    change RingHom.mapMatrix (algebraMap ℝ ℂ) (R₁.val.val * R₂.val.val) =
      RingHom.mapMatrix (algebraMap ℝ ℂ) R₁.val.val *
        RingHom.mapMatrix (algebraMap ℝ ℂ) R₂.val.val
    exact RingHom.map_mul _ R₁.val.val R₂.val.val

lemma specialRealToComplexLorentz_val (R : SpecialRealLorentzGroup) :
    (specialRealToComplexLorentz R).val.val = R.val.val.map Complex.ofReal := rfl

lemma specialRealToComplexLorentz_eq_real_to_complex_lorentz
    (R : ProperOrthochronousLorentzGroup) :
    specialRealToComplexLorentz ⟨R.val, R.property.1, R.property.2.1⟩ =
      real_to_complex_lorentz R := rfl

lemma exists_specialRealToComplexLorentz_spinorPhi (A : SL2C) :
    ∃ R : SpecialRealLorentzGroup,
      specialRealToComplexLorentz R = spinorPhi (A, sl2c_conj A) := by
  obtain ⟨R₀, hR₀⟩ := spinorPhi_is_proper_orthochronous A
  exact ⟨⟨R₀.val, R₀.property.1, R₀.property.2.1⟩,
    (specialRealToComplexLorentz_eq_real_to_complex_lorentz R₀).trans hR₀⟩

def negOneSpecialRealLorentz : SpecialRealLorentzGroup :=
  ⟨-(1 : Matrix.GeneralLinearGroup (Fin 4) ℝ), by
    refine ⟨?_, ?_⟩
    · change (-(1 : Matrix (Fin 4) (Fin 4) ℝ))ᵀ * minkowskiMetricReal *
        (-(1 : Matrix (Fin 4) (Fin 4) ℝ)) = minkowskiMetricReal
      simp
    · change (-(1 : Matrix (Fin 4) (Fin 4) ℝ)).det = 1
      rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]
      norm_num⟩

lemma specialRealToComplexLorentz_negOne :
    specialRealToComplexLorentz negOneSpecialRealLorentz = spinorPT := by
  apply Subtype.ext
  apply Units.ext
  rw [specialRealToComplexLorentz_val, spinorPT_val]
  ext i j
  change (((-(1 : Matrix (Fin 4) (Fin 4) ℝ)) i j : ℝ) : ℂ) =
    (-(1 : Matrix (Fin 4) (Fin 4) ℂ)) i j
  by_cases h : i = j <;> simp [h]

lemma specialRealToComplexLorentz_negOne_smul (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    specialRealToComplexLorentz negOneSpecialRealLorentz • z = -z := by
  rw [specialRealToComplexLorentz_negOne]
  exact spinorPT_smul n z

private def complexLorentzLinearEquiv (n : ℕ) (Λ : SpecialSpecialComplexLorentzGroup) :
    (Fin n → Fin 4 → ℂ) ≃ₗ[ℂ] (Fin n → Fin 4 → ℂ) where
  toFun z := Λ • z
  map_add' z₁ z₂ := by
    ext i μ
    change (Λ.val.val *ᵥ (z₁ i + z₂ i)) μ = (Λ.val.val *ᵥ z₁ i) μ + (Λ.val.val *ᵥ z₂ i) μ
    rw [Matrix.mulVec_add, Pi.add_apply]
  map_smul' c z := by
    ext i μ
    change (Λ.val.val *ᵥ (c • z i)) μ = c * (Λ.val.val *ᵥ z i) μ
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  invFun z := Λ⁻¹ • z
  left_inv z := inv_smul_smul Λ z
  right_inv z := smul_inv_smul Λ z

private def complexLorentzCLE (n : ℕ) (Λ : SpecialSpecialComplexLorentzGroup) :
    (Fin n → Fin 4 → ℂ) ≃L[ℂ] (Fin n → Fin 4 → ℂ) :=
  (complexLorentzLinearEquiv n Λ).toContinuousLinearEquiv

private lemma complexLorentzCLE_apply (n : ℕ) (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin n → Fin 4 → ℂ) :
    complexLorentzCLE n Λ z = Λ • z := rfl

private lemma mem_smul_image_iff {n : ℕ} (Λ : SpecialSpecialComplexLorentzGroup)
    {S : Set (Fin n → Fin 4 → ℂ)} {z : Fin n → Fin 4 → ℂ} :
    z ∈ (fun u => Λ • u) '' S ↔ Λ⁻¹ • z ∈ S := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h : Λ⁻¹ • Λ • u = u := inv_smul_smul Λ u
    dsimp only
    rwa [h]
  · intro hz
    exact ⟨Λ⁻¹ • z, hz, smul_inv_smul Λ z⟩

private def realSliceCfg {n : ℕ} (hn : 0 < n) (z : Fin n → Fin 4 → ℂ) :
    Fin n → Fin 4 → ℂ :=
  fun i μ => ((z i μ).re : ℂ) + Complex.I * ((z ⟨0, hn⟩ μ).im : ℂ)

private lemma realSliceCfg_comm_specialReal {n : ℕ} (hn : 0 < n)
    (R : SpecialRealLorentzGroup) (z : Fin n → Fin 4 → ℂ) :
    specialRealToComplexLorentz R • realSliceCfg hn z =
      realSliceCfg hn (specialRealToComplexLorentz R • z) := by
  ext i μ
  have hre : ∀ v : Fin 4 → ℂ,
      (((specialRealToComplexLorentz R).val.val *ᵥ v) μ).re =
        ∑ ν : Fin 4, R.val.val μ ν * (v ν).re := fun v => by
    simp only [specialRealToComplexLorentz_val, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him : ∀ v : Fin 4 → ℂ,
      (((specialRealToComplexLorentz R).val.val *ᵥ v) μ).im =
        ∑ ν : Fin 4, R.val.val μ ν * (v ν).im := fun v => by
    simp only [specialRealToComplexLorentz_val, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  change ((specialRealToComplexLorentz R).val.val *ᵥ (realSliceCfg hn z i)) μ =
    (((specialRealToComplexLorentz R).val.val *ᵥ z i) μ).re +
      Complex.I * (((specialRealToComplexLorentz R).val.val *ᵥ z ⟨0, hn⟩) μ).im
  rw [hre (z i), him (z ⟨0, hn⟩)]
  simp only [specialRealToComplexLorentz_val, Matrix.mulVec, dotProduct, Matrix.map_apply,
    realSliceCfg, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

private lemma realSliceCfg_mem_BoxCfg {n : ℕ} (hn : 0 < n)
    {w : Fin n → Fin 4 → ℂ} {ρ : ℝ}
    (hw : ∀ i j : Fin n, ∀ μ : Fin 4, (w i μ).im = (w j μ).im)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ BoxCfg w ρ) :
    realSliceCfg hn z ∈ BoxCfg w ρ := by
  intro i μ
  have hre : (realSliceCfg hn z i μ - w i μ).re = (z i μ - w i μ).re := by
    simp [realSliceCfg]
  have him : (realSliceCfg hn z i μ - w i μ).im = (z ⟨0, hn⟩ μ - w ⟨0, hn⟩ μ).im := by
    simp [realSliceCfg, hw i ⟨0, hn⟩ μ]
  rw [hre, him]
  exact ⟨(hz i μ).1, (hz ⟨0, hn⟩ μ).2⟩

def realPoincareSpacelikeDomain (n : ℕ) : Set (Fin n → Fin 4 → ℂ) :=
  if hn : 1 < n then
    permutedExtendedTube n ∪
      ⋃ q : SpecialRealLorentzGroup ×
          ({ x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n } × (Fin 4 → ℂ)),
        (fun z => specialRealToComplexLorentz q.1 • z) ''
          BoxCfg (fun i => coeReal n q.2.1.1 i + q.2.2) (symBallRadius hn q.2.1 / 2)
  else
    Set.univ

lemma isHolomorphicExtensionDomain_realPoincareSpacelikeDomain (n : ℕ) :
    IsHolomorphicExtensionDomain (permutedExtendedTube n) (realPoincareSpacelikeDomain n) := by
  by_cases hn : 1 < n
  · dsimp only [realPoincareSpacelikeDomain]
    rw [dite_eq_left hn]
    let TS := { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n }
    let Q := SpecialRealLorentzGroup × (TS × (Fin 4 → ℂ))
    let w : TS × (Fin 4 → ℂ) → Fin n → Fin 4 → ℂ := fun p i => coeReal n p.1.1 i + p.2
    let B : Q → Set (Fin n → Fin 4 → ℂ) := fun q =>
      (fun z => specialRealToComplexLorentz q.1 • z) ''
        BoxCfg (w q.2) (symBallRadius hn q.2.1 / 2)
    have hB_open : ∀ q : Q, IsOpen (B q) := fun q =>
      (complexLorentzCLE n (specialRealToComplexLorentz q.1)).toHomeomorph.isOpenMap _
        (isOpen_BoxCfg (w q.2) (symBallRadius hn q.2.1 / 2))
    have hB_conv : ∀ q : Q, Convex ℝ (B q) := fun q =>
      (convex_BoxCfg (w q.2) (symBallRadius hn q.2.1 / 2)).linear_image
        ((complexLorentzLinearEquiv n (specialRealToComplexLorentz q.1)).toLinearMap.restrictScalars
          ℝ)
    have hB_pre : ∀ q : Q, IsPreconnected (B q) := fun q => (hB_conv q).isPreconnected
    have hB_pre_inter : ∀ q₁ q₂ : Q, IsPreconnected (B q₁ ∩ B q₂) := fun q₁ q₂ =>
      ((hB_conv q₁).inter (hB_conv q₂)).isPreconnected
    have hw_im : ∀ p : TS × (Fin 4 → ℂ), ∀ i j : Fin n, ∀ μ : Fin 4,
        (w p i μ).im = (w p j μ).im := fun p i j μ => by
      simp [w, coeReal]
    have hB_inter : ∀ q₁ q₂ : Q, (B q₁ ∩ B q₂).Nonempty →
        ((B q₁ ∩ B q₂) ∩ permutedExtendedTube n).Nonempty := by
      rintro q₁ q₂ ⟨z, hz1, hz2⟩
      have hn0 : 0 < n := by omega
      have hmem_slice : ∀ q : Q, z ∈ B q → realSliceCfg hn0 z ∈ B q := by
        intro q hzq
        rw [mem_smul_image_iff] at hzq ⊢
        rw [← map_inv, realSliceCfg_comm_specialReal hn0 q.1⁻¹ z, map_inv]
        exact realSliceCfg_mem_BoxCfg hn0 (hw_im q.2) hzq
      have hzr_in : realSliceCfg hn0 z ∈ B q₁ ∩ B q₂ :=
        ⟨hmem_slice q₁ hz1, hmem_slice q₂ hz2⟩
      have hzr_cl : realSliceCfg hn0 z ∈ closure (permutedExtendedTube n) :=
        mem_closure_permutedExtendedTube_of_im_const fun i j μ => by simp [realSliceCfg]
      exact mem_closure_iff_nhds.mp hzr_cl (B q₁ ∩ B q₂)
        (((hB_open q₁).inter (hB_open q₂)).mem_nhds hzr_in)
    have hB_pet : ∀ q : Q, (permutedExtendedTube n ∩ B q).Nonempty := fun q => by
      have hw : specialRealToComplexLorentz q.1 • w q.2 ∈ B q :=
        ⟨w q.2, mem_BoxCfg_self (w q.2) (half_pos (symBallRadius_pos hn q.2.1)), rfl⟩
      obtain ⟨z, hzB, hzpet⟩ := hB_inter q q ⟨_, hw, hw⟩
      exact ⟨z, hzpet, hzB.1⟩
    have hext : ∀ q : Q, ∀ f : (Fin n → Fin 4 → ℂ) → ℂ,
        DifferentiableOn ℂ f (permutedExtendedTube n) →
        ∃ g : (Fin n → Fin 4 → ℂ) → ℂ,
          DifferentiableOn ℂ g (B q) ∧ Set.EqOn g f (B q ∩ permutedExtendedTube n) := by
      intro q f hf
      let Λ := specialRealToComplexLorentz q.1
      have hfΛ : DifferentiableOn ℂ (fun u => f (Λ • u)) (permutedExtendedTube n) :=
        hf.comp (complexLorentzCLE n Λ).differentiable.differentiableOn
          (fun u hu => permutedExtendedTube_lorentz_invariant n Λ hu)
      obtain ⟨g₀, hg₀_diff, hg₀_eq⟩ := box_local_ext hn q.2.1 q.2.2 (fun u => f (Λ • u)) hfΛ
      refine ⟨fun z => g₀ (Λ⁻¹ • z), ?_, ?_⟩
      · exact hg₀_diff.comp (complexLorentzCLE n Λ⁻¹).differentiable.differentiableOn
          (fun z hz => (mem_smul_image_iff Λ).mp hz)
      · intro z ⟨hzB, hzpet⟩
        have hu_box : Λ⁻¹ • z ∈ BoxCfg (w q.2) (symBallRadius hn q.2.1 / 2) :=
          (mem_smul_image_iff Λ).mp hzB
        have hu_pet : Λ⁻¹ • z ∈ permutedExtendedTube n :=
          permutedExtendedTube_lorentz_invariant n Λ⁻¹ hzpet
        have h1 := hg₀_eq ⟨hu_box, hu_pet⟩
        have h2 : Λ • Λ⁻¹ • z = z := smul_inv_smul Λ z
        dsimp only at h1 ⊢
        rwa [h2] at h1
    have : Nonempty Q := ⟨⟨1, ⟨_, spacelike_witness_mem n⟩, 0⟩⟩
    exact glue_boxes_holomorphic B hB_open hB_pre hB_pre_inter hB_inter hB_pet hext
  · dsimp only [realPoincareSpacelikeDomain]
    rw [dite_eq_right hn, permutedExtendedTube_eq_univ_of_le_one (Nat.le_of_not_lt hn)]
    exact isHolomorphicExtensionDomain_self isOpen_univ isConnected_univ

lemma isAnalyticExtensionDomain_realPoincareSpacelikeDomain (n : ℕ) :
    IsAnalyticExtensionDomain (permutedExtendedTube n) (realPoincareSpacelikeDomain n) :=
  (isAnalyticExtensionDomain_iff_isHolomorphicExtensionDomain
    (isOpen_permutedExtendedTube n)).mpr
      (isHolomorphicExtensionDomain_realPoincareSpacelikeDomain n)

lemma isOpen_realPoincareSpacelikeDomain (n : ℕ) :
    IsOpen (realPoincareSpacelikeDomain n) :=
  (isHolomorphicExtensionDomain_realPoincareSpacelikeDomain n).1

lemma isConnected_realPoincareSpacelikeDomain (n : ℕ) :
    IsConnected (realPoincareSpacelikeDomain n) :=
  (isHolomorphicExtensionDomain_realPoincareSpacelikeDomain n).2.1

lemma permutedExtendedTube_subset_realPoincareSpacelikeDomain (n : ℕ) :
    permutedExtendedTube n ⊆ realPoincareSpacelikeDomain n :=
  (isHolomorphicExtensionDomain_realPoincareSpacelikeDomain n).2.2.1

lemma realPoincareSpacelikeDomain_subset_pairwiseCutDomain (n : ℕ) :
    realPoincareSpacelikeDomain n ⊆ pairwiseCutDomain n := by
  by_cases hn : 1 < n
  · dsimp only [realPoincareSpacelikeDomain]
    rw [dite_eq_left hn]
    refine Set.union_subset (permutedExtendedTube_subset_pairwiseCutDomain n)
      (Set.iUnion_subset fun q z hz => ?_)
    rcases hz with ⟨u, hu, rfl⟩
    have hu_shift : (fun i => u i - q.2.2) ∈ pairwiseCutDomain n :=
      (localBallRadius_spec hn q.2.1).2.1
        (box_shift_sub_ball q.2.1.1 q.2.2 (symBallRadius_pos hn q.2.1)
          (symBallRadius_le hn q.2.1) hu)
    have hu_cut : u ∈ pairwiseCutDomain n := by
      simpa [sub_add_cancel] using pairwiseCutDomain_add_const n q.2.2 hu_shift
    exact pairwiseCutDomain_lorentz_invariant n (specialRealToComplexLorentz q.1) hu_cut
  · intro z _ i j hij
    exact False.elim (hij (Fin.ext (by omega)))

lemma coeReal_totallySpacelike_subset_realPoincareSpacelikeDomain (n : ℕ) :
    coeReal n '' totallySpacelike n ⊆ realPoincareSpacelikeDomain n := by
  by_cases hn : 1 < n
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only [realPoincareSpacelikeDomain]
    rw [dite_eq_left hn]
    refine Or.inr (Set.mem_iUnion.mpr ⟨(1, ⟨x, hx⟩, 0), coeReal n x, ?_, ?_⟩)
    · have hweq : (fun i => coeReal n x i + (0 : Fin 4 → ℂ)) = coeReal n x := by
        ext i μ; simp
      rw [hweq]
      exact mem_BoxCfg_self (coeReal n x) (half_pos (symBallRadius_pos hn ⟨x, hx⟩))
    · dsimp only
      rw [map_one]
      exact one_smul _ _
  · dsimp only [realPoincareSpacelikeDomain]
    rw [dite_eq_right hn]
    exact Set.subset_univ _

lemma realPoincareSpacelikeDomain_specialRealLorentz_invariant (n : ℕ)
    (R : SpecialRealLorentzGroup) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ realPoincareSpacelikeDomain n) :
    specialRealToComplexLorentz R • z ∈ realPoincareSpacelikeDomain n := by
  by_cases hn : 1 < n
  · dsimp only [realPoincareSpacelikeDomain] at hz ⊢
    rw [dite_eq_left hn] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl (permutedExtendedTube_lorentz_invariant n (specialRealToComplexLorentz R) hz)
    · obtain ⟨q, u, hu, rfl⟩ := Set.mem_iUnion.mp hz
      refine Or.inr (Set.mem_iUnion.mpr ⟨(R * q.1, q.2), u, hu, ?_⟩)
      dsimp only
      rw [map_mul]
      exact mul_smul _ _ _
  · dsimp only [realPoincareSpacelikeDomain]
    rw [dite_eq_right hn]
    exact Set.mem_univ _

lemma realPoincareSpacelikeDomain_lorentz_invariant (n : ℕ)
    (R : ProperOrthochronousLorentzGroup) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ realPoincareSpacelikeDomain n) :
    real_to_complex_lorentz R • z ∈ realPoincareSpacelikeDomain n := by
  rw [← specialRealToComplexLorentz_eq_real_to_complex_lorentz R]
  exact realPoincareSpacelikeDomain_specialRealLorentz_invariant n
    ⟨R.val, R.property.1, R.property.2.1⟩ hz

lemma realPoincareSpacelikeDomain_sl2c_invariant (n : ℕ) (A : SL2C)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ realPoincareSpacelikeDomain n) :
    spinorPhi (A, sl2c_conj A) • z ∈ realPoincareSpacelikeDomain n := by
  obtain ⟨R, hR⟩ := exists_specialRealToComplexLorentz_spinorPhi A
  rw [← hR]
  exact realPoincareSpacelikeDomain_specialRealLorentz_invariant n R hz

lemma realPoincareSpacelikeDomain_neg_invariant (n : ℕ)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ realPoincareSpacelikeDomain n) :
    (-z) ∈ realPoincareSpacelikeDomain n := by
  rw [← specialRealToComplexLorentz_negOne_smul n z]
  exact realPoincareSpacelikeDomain_specialRealLorentz_invariant n negOneSpecialRealLorentz hz

lemma realPoincareSpacelikeDomain_perm_invariant (n : ℕ) (π : Equiv.Perm (Fin n))
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ realPoincareSpacelikeDomain n) :
    (z ∘ π) ∈ realPoincareSpacelikeDomain n := by
  by_cases hn : 1 < n
  · dsimp only [realPoincareSpacelikeDomain] at hz ⊢
    rw [dite_eq_left hn] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl (permutedExtendedTube_perm_invariant n π hz)
    · obtain ⟨q, u, hu, rfl⟩ := Set.mem_iUnion.mp hz
      refine Or.inr (Set.mem_iUnion.mpr
        ⟨(q.1, ⟨q.2.1.1 ∘ π, totallySpacelike_perm q.2.1.2 π⟩, q.2.2), u ∘ π, ?_, ?_⟩)
      · intro i μ
        rw [symBallRadius_perm hn q.2.1 π]
        have heq : (u ∘ π) i μ - (coeReal n (q.2.1.1 ∘ π) i + q.2.2) μ =
            u (π i) μ - (coeReal n q.2.1.1 (π i) + q.2.2) μ := by
          simp [coeReal, Function.comp_apply]
        rw [heq]
        exact hu (π i) μ
      · ext i μ
        rfl
  · dsimp only [realPoincareSpacelikeDomain]
    rw [dite_eq_right hn]
    exact Set.mem_univ _

lemma realPoincareSpacelikeDomain_add_const (n : ℕ) (c : Fin 4 → ℂ)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ realPoincareSpacelikeDomain n) :
    (fun i => z i + c) ∈ realPoincareSpacelikeDomain n := by
  by_cases hn : 1 < n
  · dsimp only [realPoincareSpacelikeDomain] at hz ⊢
    rw [dite_eq_left hn] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl (permutedExtendedTube_add_const n c hz)
    · obtain ⟨q, u, hu, rfl⟩ := Set.mem_iUnion.mp hz
      let Λ := specialRealToComplexLorentz q.1
      let d : Fin 4 → ℂ := Λ⁻¹ • c
      refine Or.inr (Set.mem_iUnion.mpr
        ⟨(q.1, q.2.1, q.2.2 + d), fun i => u i + d, ?_, ?_⟩)
      · intro i μ
        have heq : (u i + d) μ - (coeReal n q.2.1.1 i + (q.2.2 + d)) μ =
            u i μ - (coeReal n q.2.1.1 i + q.2.2) μ := by
          simp only [Pi.add_apply]
          ring
        rw [heq]
        exact hu i μ
      · ext i μ
        have hlin : (Λ • (u i + d)) = Λ • u i + Λ • d := by
          change Λ.val.val *ᵥ (u i + d) = Λ.val.val *ᵥ u i + Λ.val.val *ᵥ d
          exact Matrix.mulVec_add _ _ _
        have hΛd : Λ • d = c := smul_inv_smul Λ c
        change (Λ • (u i + d)) μ = (Λ • u i) μ + c μ
        rw [hlin, hΛd, Pi.add_apply]
  · dsimp only [realPoincareSpacelikeDomain]
    rw [dite_eq_right hn]
    exact Set.mem_univ _

private lemma exists_padded_w5_spacelike {n : ℕ} (hn : 4 ≤ n) :
    ∃ x : Fin n → Fin 4 → ℝ,
      x ∈ totallySpacelike n ∧
      invariantMap4 (coeReal n x ∘ Fin.castLE hn) = w5Phase4 0 ∧
      coeReal n x ∉ permutedExtendedTube n := by
  obtain ⟨_, _, _, _, _, _, _, ⟨z₀, hz₀_im, hz₀_sp, hz₀_inv, _, _, hz₀_not_pet⟩, _⟩ :=
    exists_fourPoint_wightman_extension_through_w5Phase4_zero
  let x₀ : Fin 4 → Fin 4 → ℝ := fun i μ => (z₀ i μ).re
  have hx₀_coe : coeReal 4 x₀ = z₀ := by
    ext i μ
    apply Complex.ext
    · simp [coeReal, x₀]
    · simp [coeReal, hz₀_im i μ]
  have hx₀_ts : x₀ ∈ totallySpacelike 4 := by
    intro i j hij
    change minkowskiInner (x₀ i - x₀ j) (x₀ i - x₀ j) < 0
    have hdiff : z₀ i - z₀ j = fun μ => ((x₀ i μ - x₀ j μ : ℝ) : ℂ) := by
      rw [← hx₀_coe]
      ext μ
      simp [coeReal]
    have hsq : complexMinkowskiSq (z₀ i - z₀ j) =
        ((minkowskiInner (x₀ i - x₀ j) (x₀ i - x₀ j) : ℝ) : ℂ) := by
      rw [hdiff, complexMinkowskiSq_coeReal]
      rfl
    have hlt := (hz₀_sp i j hij).2
    rw [hsq, Complex.ofReal_re] at hlt
    exact hlt
  let R_pad : ℝ := 1 + ∑ i : Fin 4, ∑ μ : Fin 4, |x₀ i μ|
  have hR_pos : 0 < R_pad := by
    dsimp [R_pad]
    have hsum : 0 ≤ ∑ i : Fin 4, ∑ μ : Fin 4, |x₀ i μ| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => abs_nonneg _
    linarith
  have hx₀_lt : ∀ (i : Fin 4) (μ : Fin 4), |x₀ i μ| < R_pad := fun i μ => by
    have h1 : |x₀ i μ| ≤ ∑ ν : Fin 4, |x₀ i ν| :=
      Finset.single_le_sum (f := fun ν : Fin 4 => |x₀ i ν|)
        (fun ν _ => abs_nonneg _) (Finset.mem_univ μ)
    have h2 : (∑ ν : Fin 4, |x₀ i ν|) ≤ ∑ k : Fin 4, ∑ ν : Fin 4, |x₀ k ν| :=
      Finset.single_le_sum (f := fun k : Fin 4 => ∑ ν : Fin 4, |x₀ k ν|)
        (fun k _ => Finset.sum_nonneg fun ν _ => abs_nonneg _)
        (Finset.mem_univ i)
    dsimp [R_pad]
    linarith
  let x : Fin n → Fin 4 → ℝ := fun i μ =>
    if hi : i.val < 4 then x₀ ⟨i.val, hi⟩ μ
    else if μ = 1 then 4 * R_pad + 10 * (i.val : ℝ) else 0
  have hx_ts : x ∈ totallySpacelike n := by
    have hcross : ∀ (i j : Fin n) (hi : i.val < 4) (hj : ¬ j.val < 4),
        is_spacelike (x i - x j) := by
      intro i j hi hj
      let i' : Fin 4 := ⟨i.val, hi⟩
      change minkowskiInner (x i - x j) (x i - x j) < 0
      rw [minkowskiInner_explicit]
      have hd0 : (x i - x j) 0 = x₀ i' 0 := by simp [x, hi, hj, i']
      have hd1 : (x i - x j) 1 = x₀ i' 1 - (4 * R_pad + 10 * (j.val : ℝ)) := by
        simp [x, hi, hj, i']
      have h0_lt : |x₀ i' 0| < R_pad := hx₀_lt i' 0
      have h1_lt : |x₀ i' 1| < R_pad := hx₀_lt i' 1
      have h0_sq : (x₀ i' 0) ^ 2 < R_pad ^ 2 := by
        nlinarith [abs_lt.mp h0_lt, hR_pos]
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
      have h1_neg : (x i - x j) 1 < -(3 * R_pad) := by
        rw [hd1]
        linarith [(abs_lt.mp h1_lt).2, hj_nn]
      have h1_sq : (3 * R_pad) ^ 2 < ((x i - x j) 1) ^ 2 := by
        nlinarith [h1_neg, hR_pos]
      rw [hd0]
      nlinarith [sq_nonneg ((x i - x j) 2), sq_nonneg ((x i - x j) 3), hR_pos]
    intro i j hij
    by_cases hi : i.val < 4
    · by_cases hj : j.val < 4
      · have hij' : (⟨i.val, hi⟩ : Fin 4) ≠ ⟨j.val, hj⟩ := fun h =>
          hij (Fin.ext (congrArg (fun k : Fin 4 => k.val) h))
        have hxi : x i = x₀ ⟨i.val, hi⟩ := by ext μ; simp [x, hi]
        have hxj : x j = x₀ ⟨j.val, hj⟩ := by ext μ; simp [x, hj]
        rw [hxi, hxj]
        exact hx₀_ts ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij'
      · exact hcross i j hi hj
    · by_cases hj : j.val < 4
      · change minkowskiInner (x i - x j) (x i - x j) < 0
        rw [minkowskiInner_explicit]
        have hc := hcross j i hj hi
        change minkowskiInner (x j - x i) (x j - x i) < 0 at hc
        rw [minkowskiInner_explicit] at hc
        simp only [Pi.sub_apply] at hc ⊢
        have heq : (x i 0 - x j 0) * (x i 0 - x j 0) -
            (x i 1 - x j 1) * (x i 1 - x j 1) -
            (x i 2 - x j 2) * (x i 2 - x j 2) -
            (x i 3 - x j 3) * (x i 3 - x j 3) =
            (x j 0 - x i 0) * (x j 0 - x i 0) -
            (x j 1 - x i 1) * (x j 1 - x i 1) -
            (x j 2 - x i 2) * (x j 2 - x i 2) -
            (x j 3 - x i 3) * (x j 3 - x i 3) := by ring
        linarith only [hc, heq]
      · change minkowskiInner (x i - x j) (x i - x j) < 0
        rw [minkowskiInner_explicit]
        have hne : (i.val : ℝ) ≠ (j.val : ℝ) := by exact_mod_cast Fin.val_ne_of_ne hij
        have hd0 : (x i - x j) 0 = 0 := by simp [x, hi, hj]
        have hd2 : (x i - x j) 2 = 0 := by simp [x, hi, hj]
        have hd3 : (x i - x j) 3 = 0 := by simp [x, hi, hj]
        have hd1 : (x i - x j) 1 = 10 * ((i.val : ℝ) - (j.val : ℝ)) := by
          simp only [Pi.sub_apply, x, dite_eq_right hi, dite_eq_right hj, ↓reduceIte]
          ring
        rw [hd0, hd1, hd2, hd3]
        have hpos : 0 < ((i.val : ℝ) - (j.val : ℝ)) ^ 2 :=
          sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        nlinarith
  have hx_cast : coeReal n x ∘ Fin.castLE hn = z₀ := by
    rw [← hx₀_coe]
    ext i μ
    change ((x ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ μ : ℝ) : ℂ) = ((x₀ i μ : ℝ) : ℂ)
    simp [x, i.isLt]
  refine ⟨x, hx_ts, ?_, ?_⟩
  · rw [hx_cast, hz₀_inv]
  · intro hmem
    have h4 := permutedExtendedTube_comp_injective (Fin.castLE_injective hn) hmem
    rw [hx_cast] at h4
    exact hz₀_not_pet h4

lemma exists_realPoincareSpacelikeDomain_boundary_piercing {n : ℕ} (hn : 4 ≤ n) :
    ∃ x : Fin n → Fin 4 → ℝ,
      x ∈ totallySpacelike n ∧
      coeReal n x ∈ realPoincareSpacelikeDomain n ∧
      coeReal n x ∈ closure (permutedExtendedTube n) ∧
      coeReal n x ∉ permutedExtendedTube n := by
  obtain ⟨x, hx_ts, _, hx_not_pet⟩ := exists_padded_w5_spacelike hn
  refine ⟨x, hx_ts,
    coeReal_totallySpacelike_subset_realPoincareSpacelikeDomain n ⟨x, hx_ts, rfl⟩,
    mem_closure_permutedExtendedTube_of_im_const (fun _ _ _ => by simp [coeReal]),
    hx_not_pet⟩

lemma exists_realPoincareSpacelikeDomain_closure_exit {n : ℕ} (hn : 4 ≤ n) :
    ∃ z : Fin n → Fin 4 → ℂ,
      z ∈ realPoincareSpacelikeDomain n ∧
      z ∉ closure (permutedExtendedTube n) := by
  obtain ⟨x, hx_ts, hx_inv, _⟩ := exists_padded_w5_spacelike hn
  let γ : ℝ → Fin n → Fin 4 → ℂ := fun α =>
    Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) • coeReal n x
  have hγ_cont : Continuous γ := by
    have hexp : Continuous (fun α : ℝ => Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const)
    exact hexp.smul continuous_const
  have hγ0 : γ 0 = coeReal n x := by
    dsimp [γ]
    simp
  have h0_mem : (0 : ℝ) ∈ γ ⁻¹' realPoincareSpacelikeDomain n := by
    change γ 0 ∈ realPoincareSpacelikeDomain n
    rw [hγ0]
    exact coeReal_totallySpacelike_subset_realPoincareSpacelikeDomain n ⟨x, hx_ts, rfl⟩
  have hopen : IsOpen (γ ⁻¹' realPoincareSpacelikeDomain n) :=
    (isOpen_realPoincareSpacelikeDomain n).preimage hγ_cont
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  let α₀ : ℝ := -(min (δ / 2) (Real.pi / 4))
  have hmin_pos : 0 < min (δ / 2) (Real.pi / 4) := lt_min (half_pos hδ_pos) (by positivity)
  have hα₀_lt0 : α₀ < 0 := by dsimp [α₀]; linarith
  have hα₀_gt : -(Real.pi / 2) < α₀ := by
    have hle : min (δ / 2) (Real.pi / 4) ≤ Real.pi / 4 := min_le_right _ _
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [α₀]
    linarith
  have hα₀_ball : α₀ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hmin_pos]
    have hle : min (δ / 2) (Real.pi / 4) ≤ δ / 2 := min_le_left _ _
    linarith
  refine ⟨γ α₀, hδ_sub hα₀_ball, ?_⟩
  intro hcl
  have hcl4 : γ α₀ ∘ Fin.castLE hn ∈ closure (permutedExtendedTube 4) :=
    closure_permutedExtendedTube_comp_injective (Fin.castLE_injective hn) hcl
  have hinv_eq : invariantMap4 (γ α₀ ∘ Fin.castLE hn) = w5Phase4 α₀ := by
    have hcomp : γ α₀ ∘ Fin.castLE hn =
        Complex.exp (((α₀ / 2 : ℝ) : ℂ) * Complex.I) • (coeReal n x ∘ Fin.castLE hn) := rfl
    rw [hcomp, invariantMap4_smul, hx_inv]
    have hsq : Complex.exp (((α₀ / 2 : ℝ) : ℂ) * Complex.I) ^ 2 =
        Complex.exp ((α₀ : ℂ) * Complex.I) := by
      rw [sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsq]
    dsimp [w5Phase4]
    simp
  have hw5_cl : w5Phase4 α₀ ∈ closure invariantPermutedTube4 := by
    rw [← hinv_eq]
    exact image_closure_subset_closure_image continuous_invariantMap4 ⟨_, hcl4, rfl⟩
  exact w5Phase4_notMem_closure_invariantPermutedTube4 hα₀_gt hα₀_lt0 hw5_cl

lemma isOpen_totallySpacelike (n : ℕ) : IsOpen (totallySpacelike n) := by
  have hset : totallySpacelike n =
      ⋂ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
        (fun x : Fin n → Fin 4 → ℝ =>
          minkowskiInner (x p.1.1 - x p.1.2) (x p.1.1 - x p.1.2)) ⁻¹' Set.Iio 0 := by
    ext x
    simp only [totallySpacelike, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iio,
      is_spacelike]
    exact ⟨fun h p => h p.1.1 p.1.2 p.2, fun h i j hij => h ⟨(i, j), hij⟩⟩
  rw [hset]
  refine isOpen_iInter_of_finite fun p => isOpen_Iio.preimage ?_
  have heq : (fun x : Fin n → Fin 4 → ℝ =>
      minkowskiInner (x p.1.1 - x p.1.2) (x p.1.1 - x p.1.2)) =
      fun x => (x p.1.1 0 - x p.1.2 0) * (x p.1.1 0 - x p.1.2 0) -
        (x p.1.1 1 - x p.1.2 1) * (x p.1.1 1 - x p.1.2 1) -
        (x p.1.1 2 - x p.1.2 2) * (x p.1.1 2 - x p.1.2 2) -
        (x p.1.1 3 - x p.1.2 3) * (x p.1.1 3 - x p.1.2 3) := by
    ext x
    simp [minkowskiInner_explicit]
  rw [heq]
  have hc : ∀ (i : Fin n) (μ : Fin 4), Continuous (fun x : Fin n → Fin 4 → ℝ => x i μ) :=
    fun i μ => (continuous_apply μ).comp (continuous_apply i)
  exact ((((hc p.1.1 0).sub (hc p.1.2 0)).mul ((hc p.1.1 0).sub (hc p.1.2 0))).sub
    (((hc p.1.1 1).sub (hc p.1.2 1)).mul ((hc p.1.1 1).sub (hc p.1.2 1)))).sub
    (((hc p.1.1 2).sub (hc p.1.2 2)).mul ((hc p.1.1 2).sub (hc p.1.2 2))) |>.sub
    (((hc p.1.1 3).sub (hc p.1.2 3)).mul ((hc p.1.1 3).sub (hc p.1.2 3)))

private lemma mem_totallySpacelike_of_zero_time {n : ℕ} {y : Fin n → Fin 4 → ℝ}
    (hy0 : ∀ i, y i 0 = 0) (hne : ∀ i j : Fin n, i ≠ j → y i ≠ y j) :
    y ∈ totallySpacelike n := by
  intro i j hij
  change minkowskiInner (y i - y j) (y i - y j) < 0
  rw [minkowskiInner_explicit]
  have hd0 : (y i - y j) 0 = 0 := by simp [hy0]
  rw [hd0]
  have hsp : ¬ ((y i 1 - y j 1) = 0 ∧ (y i 2 - y j 2) = 0 ∧ (y i 3 - y j 3) = 0) := by
    rintro ⟨h1, h2, h3⟩
    apply hne i j hij
    ext μ
    fin_cases μ
    · simp [hy0]
    · exact sub_eq_zero.mp h1
    · exact sub_eq_zero.mp h2
    · exact sub_eq_zero.mp h3
  have hpos : 0 < (y i 1 - y j 1) ^ 2 + (y i 2 - y j 2) ^ 2 + (y i 3 - y j 3) ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : y i 1 - y j 1 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (y i 2 - y j 2), sq_nonneg (y i 3 - y j 3)])
    have h2 : y i 2 - y j 2 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (y i 1 - y j 1), sq_nonneg (y i 3 - y j 3)])
    have h3 : y i 3 - y j 3 = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (y i 1 - y j 1), sq_nonneg (y i 2 - y j 2)])
    exact hsp ⟨h1, h2, h3⟩
  simp only [Pi.sub_apply]
  nlinarith

lemma isPathConnected_totallySpacelike (n : ℕ) : IsPathConnected (totallySpacelike n) := by
  let xRef : Fin n → Fin 4 → ℝ := fun i μ => if μ = 1 then (i.val : ℝ) else 0
  refine ⟨xRef, spacelike_witness_mem n, fun x hx => ?_⟩
  let y : Fin n → Fin 4 → ℝ := xDamp x 0
  have hy_ts : y ∈ totallySpacelike n := xDamp_mem_totallySpacelike hx (by norm_num)
  have hy0 : ∀ i, y i 0 = 0 := fun i => by simp [y, xDamp]
  have hjoin1 : JoinedIn (totallySpacelike n) x y := by
    let f : unitInterval → Fin n → Fin 4 → ℝ := fun t => xDamp x (1 - (t : ℝ))
    have hf_cont : Continuous f :=
      (continuous_xDamp x).comp (continuous_const.sub continuous_subtype_val)
    have hf0 : f 0 = x := by
      ext i μ; by_cases hμ : μ = 0 <;> simp [f, xDamp, hμ]
    have hf1 : f 1 = y := by
      ext i μ; by_cases hμ : μ = 0 <;> simp [f, y, xDamp, hμ]
    refine ⟨⟨⟨f, hf_cont⟩, hf0, hf1⟩, fun t => ?_⟩
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    exact xDamp_mem_totallySpacelike hx (abs_le.mpr ⟨by linarith, by linarith⟩)
  let bad : Fin n × Fin n → ℝ := fun p =>
    (y p.1 2 - y p.2 2) / ((y p.1 1 - y p.2 1) * ((p.1.val : ℝ) + (p.2.val : ℝ)))
  obtain ⟨lam, hlam_not⟩ :=
    Infinite.exists_notMem_finset ((Finset.univ : Finset (Fin n × Fin n)).image bad)
  let m : Fin n → Fin 4 → ℝ := fun i μ =>
    if μ = 1 then (i.val : ℝ) else if μ = 2 then lam * (i.val : ℝ) ^ 2 else 0
  have hjoin2 : JoinedIn (totallySpacelike n) y m := by
    let f : unitInterval → Fin n → Fin 4 → ℝ := fun t => (1 - (t : ℝ)) • y + (t : ℝ) • m
    have hf_cont : Continuous f :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hf0 : f 0 = y := by ext i μ; simp [f]
    have hf1 : f 1 = m := by ext i μ; simp [f]
    refine ⟨⟨⟨f, hf_cont⟩, hf0, hf1⟩, fun t => ?_⟩
    refine mem_totallySpacelike_of_zero_time
      (fun i => by simp [f, hy0, m]) (fun i j hij heq => ?_)
    change f t i = f t j at heq
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rcases eq_or_lt_of_le ht0 with ht0' | ht_pos
    · have h0 : f t = y := by ext k μ; simp [f, ← ht0']
      rw [h0] at heq
      have hsp := hy_ts i j hij
      change minkowskiInner (y i - y j) (y i - y j) < 0 at hsp
      rw [heq, sub_self, minkowskiInner_explicit] at hsp
      norm_num at hsp
    · rcases eq_or_lt_of_le ht1 with ht1' | ht_lt1
      · have h1 : f t = m := by ext k μ; simp [f, ht1']
        rw [h1] at heq
        have hc1 := congrFun heq 1
        simp only [m, ↓reduceIte] at hc1
        exact hij (Fin.ext (by exact_mod_cast hc1))
      · have hc1 : (1 - (t : ℝ)) * (y i 1 - y j 1) +
            (t : ℝ) * ((i.val : ℝ) - (j.val : ℝ)) = 0 := by
          have h := congrFun heq 1
          simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m, ↓reduceIte] at h
          linarith
        have hc2 : (1 - (t : ℝ)) * (y i 2 - y j 2) +
            (t : ℝ) * (lam * ((i.val : ℝ) ^ 2 - (j.val : ℝ) ^ 2)) = 0 := by
          have h := congrFun heq 2
          simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m, Fin.isValue, Fin.reduceEq,
            ↓reduceIte] at h
          linarith
        have hdiff_ne : (i.val : ℝ) - (j.val : ℝ) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)
        by_cases hy1 : y i 1 - y j 1 = 0
        · rw [hy1, mul_zero, zero_add] at hc1
          exact (mul_ne_zero ht_pos.ne' hdiff_ne) hc1
        · have h1mt : 1 - (t : ℝ) ≠ 0 := by linarith
          have hcomb : (1 - (t : ℝ)) * ((i.val : ℝ) - (j.val : ℝ)) *
              ((y i 2 - y j 2) - lam * ((y i 1 - y j 1) * ((i.val : ℝ) + (j.val : ℝ)))) = 0 := by
            linear_combination ((i.val : ℝ) - (j.val : ℝ)) * hc2 -
              (lam * ((i.val : ℝ) ^ 2 - (j.val : ℝ) ^ 2)) * hc1
          have hfac : (y i 2 - y j 2) -
              lam * ((y i 1 - y j 1) * ((i.val : ℝ) + (j.val : ℝ))) = 0 :=
            (mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero h1mt hdiff_ne)
          have hsum_pos : (0 : ℝ) < (i.val : ℝ) + (j.val : ℝ) := by
            have hijv : i.val ≠ j.val := Fin.val_ne_of_ne hij
            have hnat : 0 < i.val + j.val := by omega
            exact_mod_cast hnat
          have hden_ne : (y i 1 - y j 1) * ((i.val : ℝ) + (j.val : ℝ)) ≠ 0 :=
            mul_ne_zero hy1 hsum_pos.ne'
          have hlam_eq : lam = bad (i, j) := by
            dsimp [bad]
            rw [eq_div_iff hden_ne]
            linarith
          exact hlam_not (hlam_eq ▸ Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hjoin3 : JoinedIn (totallySpacelike n) m xRef := by
    let f : unitInterval → Fin n → Fin 4 → ℝ := fun t => (1 - (t : ℝ)) • m + (t : ℝ) • xRef
    have hf_cont : Continuous f :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hf0 : f 0 = m := by ext i μ; simp [f]
    have hf1 : f 1 = xRef := by ext i μ; simp [f]
    refine ⟨⟨⟨f, hf_cont⟩, hf0, hf1⟩, fun t => ?_⟩
    refine mem_totallySpacelike_of_zero_time
      (fun i => by simp [f, m, xRef]) (fun i j hij heq => ?_)
    change f t i = f t j at heq
    have hc1 := congrFun heq 1
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m, xRef, ↓reduceIte] at hc1
    have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact hij (Fin.ext (by exact_mod_cast hval))
  exact (hjoin1.trans (hjoin2.trans hjoin3)).symm

lemma isConnected_totallySpacelike (n : ℕ) : IsConnected (totallySpacelike n) :=
  (isPathConnected_totallySpacelike n).isConnected

lemma exists_compactSupport_schwartz_totallySpacelike (n : ℕ)
    {x₀ : Fin n → Fin 4 → ℝ} (hx₀ : x₀ ∈ totallySpacelike n) :
    ∃ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ∧
      tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike n ∧
      f x₀ ≠ 0 ∧
      (∫ x : Fin n → Fin 4 → ℝ, f x) ≠ 0 := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_totallySpacelike n) x₀ hx₀
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hb_cd : ContDiff ℝ (⊤ : ℕ∞) (b : (Fin n → Fin 4 → ℝ) → ℝ) := b.contDiff
  have hfc_supp : HasCompactSupport (fun x : Fin n → Fin 4 → ℝ => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hfc_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → Fin 4 → ℝ => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hb_cd
  let f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ := hfc_supp.toSchwartzMap hfc_cd
  have hf_apply : ∀ x : Fin n → Fin 4 → ℝ, f x = (b x : ℂ) := fun _ => rfl
  have hf_tsupp : tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike n := by
    refine (closure_minimal ?_ Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hr_sub)
    intro x hx
    have hne : (b x : ℝ) ≠ 0 := fun h0 => hx (by rw [hf_apply, h0, Complex.ofReal_zero])
    have hx_ball : x ∈ Metric.ball x₀ (r / 2) := by
      have hmem : x ∈ Function.support (b : (Fin n → Fin 4 → ℝ) → ℝ) := hne
      rwa [b.support_eq] at hmem
    exact Metric.ball_subset_closedBall hx_ball
  have hf_x0 : f x₀ ≠ 0 := by
    rw [hf_apply, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    simp
  have hb_int_pos : 0 < ∫ x : Fin n → Fin 4 → ℝ, (b x : ℝ) := by
    have hb_int : Integrable (b : (Fin n → Fin 4 → ℝ) → ℝ) volume :=
      hb_cd.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have h_set_le : ∫ x in Metric.ball x₀ (r / 4), (b x : ℝ) ≤ ∫ x, (b x : ℝ) :=
      setIntegral_le_integral hb_int (Filter.Eventually.of_forall fun _ => b.nonneg)
    have h_one : ∀ x ∈ Metric.ball x₀ (r / 4), (b x : ℝ) = 1 :=
      fun x hx => b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    have h_eq_vol : ∫ x in Metric.ball x₀ (r / 4), (b x : ℝ) =
        (volume (Metric.ball x₀ (r / 4))).toReal := by
      rw [setIntegral_congr_fun measurableSet_ball h_one, setIntegral_const, smul_eq_mul, mul_one]
      rfl
    have h_vol_pos : 0 < (volume (Metric.ball x₀ (r / 4))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ (by positivity)).ne'
        measure_ball_lt_top.ne
    linarith
  have hf_int_ne : (∫ x : Fin n → Fin 4 → ℝ, f x) ≠ 0 := by
    have heq : (∫ x : Fin n → Fin 4 → ℝ, f x) =
        ((∫ x : Fin n → Fin 4 → ℝ, (b x : ℝ) : ℝ) : ℂ) := by
      simp_rw [hf_apply]
      exact integral_complex_ofReal
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr hb_int_pos.ne'
  exact ⟨f, hfc_supp, hf_tsupp, hf_x0, hf_int_ne⟩

lemma W_eq_integral_of_continuousOn_ext {ι : Type*}
    {W : WightmanFamily ι} (E : TubeExtension W)
    {n : ℕ} {Ω : Set (Fin n → Fin 4 → ℂ)} (hΩ_open : IsOpen Ω)
    (h_fwd_sub : forward_tube_n n ⊆ Ω)
    {α : Fin n → ι} {F : (Fin n → Fin 4 → ℂ) → ℂ}
    (hF_cont : ContinuousOn F Ω)
    (hF_fwd : ∀ z ∈ forward_tube_n n, F z = E.H n α z)
    (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ)
    (hf_supp : HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ))
    (hf_mem : coeReal n '' tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ Ω) :
    W n α f = ∫ x : Fin n → Fin 4 → ℝ, F (coeReal n x) * f x := by
  let v := unit_time_vector
  have hv : v ∈ forward_light_cone := unit_time_vector_mem_forward_light_cone
  let line : ℝ → (Fin n → Fin 4 → ℝ) → (Fin n → Fin 4 → ℂ) :=
    fun t x i k => (x i k : ℂ) + Complex.I * ((t * (i : ℕ) * v k : ℝ) : ℂ)
  have hline_cont : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) => line p.1 p.2) := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    have h1 : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) => (p.2 i k : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply k).comp
        ((continuous_apply i).comp continuous_snd))
    have h2 : Continuous (fun p : ℝ × (Fin n → Fin 4 → ℝ) =>
        Complex.I * ((p.1 * (i : ℕ) * v k : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_fst.mul continuous_const).mul continuous_const))
    exact h1.add h2
  let K : Set (Fin n → Fin 4 → ℝ) := tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ)
  have h_maps : Set.MapsTo (fun p : ℝ × (Fin n → Fin 4 → ℝ) => line p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ K) Ω := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    dsimp only at ht hx ⊢
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h0 : line 0 x = coeReal n x := by
        ext i k
        simp [line, coeReal]
      rw [h0]
      exact hf_mem ⟨x, hx, rfl⟩
    · exact h_fwd_sub (line_mem_forward_tube n x v hv t ht_pos)
  have h_norm_contOn : ContinuousOn
      (fun p : ℝ × (Fin n → Fin 4 → ℝ) => ‖F (line p.1 p.2)‖)
      (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
    continuous_norm.comp_continuousOn (hF_cont.comp hline_cont.continuousOn h_maps)
  have hS_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hf_supp
  rcases hS_comp.bddAbove_image h_norm_contOn with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K, ‖F (line t x)‖ ≤ M := fun t ht x hx =>
    (hM₀ ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_left M₀ 0)
  have h_dom : Tendsto
      (fun t : ℝ => ∫ x : Fin n → Fin 4 → ℝ, E.H n α (line t x) * f x)
      (𝓝[>] 0)
      (𝓝 (∫ x : Fin n → Fin 4 → ℝ, F (coeReal n x) * f x)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x => M * ‖f x‖) ?_ ?_ (f.integrable.norm.const_mul M) ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have ht_cont : Continuous (fun x => line t x) :=
        hline_cont.comp (continuous_const.prodMk continuous_id)
      have h_cont : Continuous (fun x : Fin n → Fin 4 → ℝ => E.H n α (line t x) * f x) := by
        refine (continuous_iff_continuousAt.mpr fun x => ?_).mul f.continuous
        exact ((E.analytic n α).continuousOn.continuousAt
          ((forward_tube_n_isOpen n).mem_nhds (line_mem_forward_tube n x v hv t ht))).comp
          ht_cont.continuousAt
      exact h_cont.aestronglyMeasurable
    · have h_nhds : Metric.ball (0 : ℝ) 1 ∩ Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        Filter.inter_mem
          (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one))
          self_mem_nhdsWithin
      filter_upwards [h_nhds] with t ⟨ht_ball, ht_pos⟩
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
        have ht_lt : |t| < 1 := by simpa [Real.dist_eq] using ht_ball
        exact ⟨le_of_lt ht_pos, le_of_lt (abs_lt.mp ht_lt).2⟩
      refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · have h_eq_H : E.H n α (line t x) = F (line t x) :=
          (hF_fwd (line t x) (line_mem_forward_tube n x v hv t ht_pos)).symm
        rw [h_eq_H, norm_mul]
        exact mul_le_mul_of_nonneg_right (hM_bound t ht_Icc x hx) (norm_nonneg (f x))
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hfx]
    · refine Filter.Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · have h0_eq : line 0 x = coeReal n x := by
          ext i k
          simp [line, coeReal]
        have h_contAt : ContinuousAt F (line 0 x) := by
          rw [h0_eq]
          exact hF_cont.continuousAt (hΩ_open.mem_nhds (hf_mem ⟨x, hx, rfl⟩))
        have ht_line : Continuous (fun t : ℝ => line t x) :=
          hline_cont.comp (continuous_id.prodMk continuous_const)
        have h_lim0 : Tendsto
            (fun t : ℝ => F (line t x) * f x)
            (𝓝[>] 0)
            (𝓝 (F (coeReal n x) * f x)) := by
          have ht_at : ContinuousAt (fun t : ℝ => line t x) 0 := ht_line.continuousAt
          have h1 := ((h_contAt.tendsto.comp ht_at.tendsto).mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).mul_const (f x)
          rwa [h0_eq] at h1
        refine h_lim0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [hF_fwd (line t x) (line_mem_forward_tube n x v hv t ht)]
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hfx]
  have h_bdy := E.boundary n α f v hv
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique h_bdy h_dom

private def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private lemma card_lt_pairs_fin (n : ℕ) :
    (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2)).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    let S := Finset.univ.filter (fun ij : Fin (m + 1) × Fin (m + 1) => ij.1 < ij.2)
    let S1 := S.filter (fun ij => ij.2 < Fin.last m)
    let S2 := S.filter (fun ij => ¬ ij.2 < Fin.last m)
    have hsplit : S.card = S1.card + S2.card :=
      (Finset.card_filter_add_card_filter_not (s := S)
        (p := fun ij : Fin (m + 1) × Fin (m + 1) => ij.2 < Fin.last m)).symm
    have hS1 : S1.card = (Finset.univ.filter (fun ij : Fin m × Fin m => ij.1 < ij.2)).card := by
      refine Finset.card_bij
        (fun (ij : Fin (m + 1) × Fin (m + 1)) (hij : ij ∈ S1) =>
          (⟨ij.1.val, lt_trans (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2
            (Finset.mem_filter.mp hij).2⟩,
           ⟨ij.2.val, (Finset.mem_filter.mp hij).2⟩))
        (fun ij hij => ?_) (fun ij₁ _ ij₂ _ h => ?_) (fun ab hab => ?_)
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2⟩
      · have h1 := congrArg (fun p : Fin m × Fin m => p.1.val) h
        have h2 := congrArg (fun p : Fin m × Fin m => p.2.val) h
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · refine ⟨(ab.1.castSucc, ab.2.castSucc), ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_filter.mp hab).2
        · exact Fin.castSucc_lt_last ab.2
    have hS2 : S2.card = m := by
      trans (Finset.univ : Finset (Fin m)).card
      · refine Finset.card_bij
          (fun (ij : Fin (m + 1) × Fin (m + 1)) (hij : ij ∈ S2) =>
            (⟨ij.1.val, by
              have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2
              have hle : ij.2.val ≤ m := Nat.le_of_lt_succ ij.2.isLt
              exact lt_of_lt_of_le hlt hle⟩ : Fin m))
          (fun _ _ => Finset.mem_univ _)
          (fun ij₁ h₁ ij₂ h₂ h => ?_)
          (fun a _ => ?_)
        · have h1 : ij₁.1 = ij₂.1 := Fin.ext (congrArg (fun k : Fin m => k.val) h)
          have h2a : ij₁.2 = Fin.last m := by
            have hnot := (Finset.mem_filter.mp h₁).2
            have hge : m ≤ ij₁.2.val := Nat.le_of_not_lt (by
              simpa [Fin.lt_def, Fin.val_last] using hnot)
            have hlt : ij₁.2.val < m + 1 := ij₁.2.isLt
            exact Fin.ext (by rw [Fin.val_last]; omega)
          have h2b : ij₂.2 = Fin.last m := by
            have hnot := (Finset.mem_filter.mp h₂).2
            have hge : m ≤ ij₂.2.val := Nat.le_of_not_lt (by
              simpa [Fin.lt_def, Fin.val_last] using hnot)
            have hlt : ij₂.2.val < m + 1 := ij₂.2.isLt
            exact Fin.ext (by rw [Fin.val_last]; omega)
          exact Prod.ext h1 (h2a.trans h2b.symm)
        · refine ⟨(a.castSucc, Fin.last m), ?_, Fin.ext rfl⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last a⟩, lt_irrefl _⟩
      · exact Fintype.card_fin m
    change S.card = (m + 1) * m / 2
    rw [hsplit, hS1, hS2, ih]
    cases m with
    | zero => simp
    | succ k =>
      have hstep : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
      rw [hstep, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      simp

private lemma permInversions_revPerm (n : ℕ) :
    permInversions (revPerm n) = n * (n - 1) / 2 := by
  rw [← card_lt_pairs_fin n]
  dsimp [permInversions]
  congr 1
  ext ij
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, Fin.rev_lt_rev.mpr h⟩⟩

private def coeRealLinearMap (n : ℕ) : (Fin n → Fin 4 → ℝ) →ₗ[ℝ] (Fin n → Fin 4 → ℂ) where
  toFun := coeReal n
  map_add' x y := by ext i μ; simp [coeReal]
  map_smul' c x := by ext i μ; simp [coeReal]

private def coeRealCLM (n : ℕ) : (Fin n → Fin 4 → ℝ) →L[ℝ] (Fin n → Fin 4 → ℂ) :=
  (coeRealLinearMap n).toContinuousLinearMap

private lemma coeReal_poincareAct (n : ℕ) (a : Fin 4 → ℝ) (A : SL2C)
    (x : Fin n → Fin 4 → ℝ) :
    coeReal n (fun i => poincareAct a A (x i)) =
      fun i => (spinorPhi (A, sl2c_conj A) • coeReal n x) i + fun μ => (a μ : ℂ) := by
  ext i μ
  change (((lorentzOfSL2C A).mulVec (x i) + a) μ : ℂ) =
    ((spinorPhi (A, sl2c_conj A)).val.val *ᵥ coeReal n x i) μ + (a μ : ℂ)
  rw [← lorentzOfSL2C_map A]
  simp only [Pi.add_apply, Complex.ofReal_add, Matrix.mulVec, dotProduct, Matrix.map_apply,
    coeReal, Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

def Target_M2_Track2A_RealPoincareSpacelikeDomain (n : ℕ) : Prop :=
  let Ω := realPoincareSpacelikeDomain n
  IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω ∧
  IsAnalyticExtensionDomain (permutedExtendedTube n) Ω ∧
  Ω ⊆ pairwiseCutDomain n ∧
  coeReal n '' totallySpacelike n ⊆ Ω ∧
  IsOpen (totallySpacelike n) ∧
  IsPathConnected (totallySpacelike n) ∧
  (∀ x₀ ∈ totallySpacelike n,
    ∃ f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ,
      HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ∧
      tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike n ∧
      f x₀ ≠ 0 ∧
      (∫ x : Fin n → Fin 4 → ℝ, f x) ≠ 0) ∧
  (∀ (R : SpecialRealLorentzGroup), ∀ z ∈ Ω, specialRealToComplexLorentz R • z ∈ Ω) ∧
  (∀ (R : ProperOrthochronousLorentzGroup), ∀ z ∈ Ω, real_to_complex_lorentz R • z ∈ Ω) ∧
  (∀ (A : SL2C), ∀ z ∈ Ω, spinorPhi (A, sl2c_conj A) • z ∈ Ω) ∧
  (∀ z ∈ Ω, (-z) ∈ Ω) ∧
  (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
  (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
  (4 ≤ n →
    (∃ x : Fin n → Fin 4 → ℝ,
      x ∈ totallySpacelike n ∧
      coeReal n x ∈ Ω ∧
      coeReal n x ∈ closure (permutedExtendedTube n) ∧
      coeReal n x ∉ permutedExtendedTube n) ∧
    (∃ z : Fin n → Fin 4 → ℂ,
      z ∈ Ω ∧
      z ∉ closure (permutedExtendedTube n)))

def Target_M2_Track2B_WightmanRealPoincareAndBoundary (n : ℕ) : Prop :=
  let Ω := realPoincareSpacelikeDomain n
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι)
    {η : ℂ}, η = 1 ∨ η = -1 →
    ∀ (E : TubeExtension W),
      TubeCovariant R E →
      ExtendedTubePermLocalityAt n η (spinor_H_ext R W E) →
      ∃ F : (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ,
        (∀ α : Fin n → ι,
          AnalyticOnNhd ℂ (F α) Ω ∧
          Set.EqOn (F α) (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) ∧
          (∀ z ∈ forward_tube_n n, F α z = E.H n α z) ∧
          (∀ G : (Fin n → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ G Ω →
            Set.EqOn G (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) →
            Set.EqOn G (F α) Ω)) ∧
        (∀ (A : SL2C) (α : Fin n → ι), ∀ z ∈ Ω,
          F α (spinorPhi (A, sl2c_conj A) • z) =
            ∑ β : Fin n → ι, (∏ i, R.σ (A, sl2c_conj A) (α i) (β i)) * F β z) ∧
        (∀ (α : Fin n → ι), ∀ z ∈ Ω,
          F α (-z) =
            ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * F β z) ∧
        (∀ (α : Fin n → ι), ∀ z ∈ Ω,
          F α (-(z ∘ Fin.rev)) =
            η ^ (n * (n - 1) / 2) *
              ∑ β : Fin n → ι,
                (∏ i, R.σ (-1, 1) (α i) (β i)) * F (β ∘ Fin.rev) z) ∧
        (∀ (π : Equiv.Perm (Fin n)) (α : Fin n → ι), ∀ z ∈ Ω,
          F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z) ∧
        (∀ (α : Fin n → ι) (c : Fin 4 → ℂ),
          (∀ z ∈ forward_tube_n n, E.H n α (fun i => z i + c) = E.H n α z) →
          ∀ z ∈ Ω, F α (fun i => z i + c) = F α z) ∧
        (∀ α : Fin n → ι,
          AnalyticOnNhd ℝ (fun x : Fin n → Fin 4 → ℝ => F α (coeReal n x))
            (totallySpacelike n)) ∧
        (∀ (α : Fin n → ι) (G : (Fin n → Fin 4 → ℝ) → ℂ)
            (U : Set (Fin n → Fin 4 → ℝ)),
          AnalyticOnNhd ℝ G (totallySpacelike n) →
          IsOpen U → U.Nonempty → U ⊆ totallySpacelike n →
          Set.EqOn G (fun x => F α (coeReal n x)) U →
          Set.EqOn G (fun x => F α (coeReal n x)) (totallySpacelike n)) ∧
        (TubeTranslationInvariant E →
          ∀ (a : Fin 4 → ℝ) (A : SL2C) (α : Fin n → ι), ∀ x ∈ totallySpacelike n,
            F α (coeReal n (fun i => poincareAct a A (x i))) =
              ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F β (coeReal n x)) ∧
        (∀ (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
          HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ) →
          tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike n →
          W n α f = ∫ x : Fin n → Fin 4 → ℝ, F α (coeReal n x) * f x) ∧
        (∀ (π : Equiv.Perm (Fin n)) (α : Fin n → ι)
            (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
          HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ) →
          tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike n →
          (∀ x : Fin n → Fin 4 → ℝ, f' (x ∘ π) = f x) →
          W n α f = η ^ permInversions π * W n (α ∘ π) f')

theorem m2_track2A_realPoincareSpacelikeDomain (n : ℕ) :
    Target_M2_Track2A_RealPoincareSpacelikeDomain n :=
  ⟨isHolomorphicExtensionDomain_realPoincareSpacelikeDomain n,
    isAnalyticExtensionDomain_realPoincareSpacelikeDomain n,
    realPoincareSpacelikeDomain_subset_pairwiseCutDomain n,
    coeReal_totallySpacelike_subset_realPoincareSpacelikeDomain n,
    isOpen_totallySpacelike n,
    isPathConnected_totallySpacelike n,
    fun _ hx₀ => exists_compactSupport_schwartz_totallySpacelike n hx₀,
    fun R _ hz => realPoincareSpacelikeDomain_specialRealLorentz_invariant n R hz,
    fun R _ hz => realPoincareSpacelikeDomain_lorentz_invariant n R hz,
    fun A _ hz => realPoincareSpacelikeDomain_sl2c_invariant n A hz,
    fun _ hz => realPoincareSpacelikeDomain_neg_invariant n hz,
    fun π _ hz => realPoincareSpacelikeDomain_perm_invariant n π hz,
    fun c _ hz => realPoincareSpacelikeDomain_add_const n c hz,
    fun hn => ⟨exists_realPoincareSpacelikeDomain_boundary_piercing hn,
      exists_realPoincareSpacelikeDomain_closure_exit hn⟩⟩

theorem m2_track2B_wightmanRealPoincareAndBoundary (n : ℕ) :
    Target_M2_Track2B_WightmanRealPoincareAndBoundary n := by
  intro ι _ _ R W η hη E h_cov hperm
  let Ω := realPoincareSpacelikeDomain n
  have hΩ_open : IsOpen Ω := isOpen_realPoincareSpacelikeDomain n
  have hΩ_conn : IsConnected Ω := isConnected_realPoincareSpacelikeDomain n
  have hΩ_sub : permutedExtendedTube n ⊆ Ω :=
    permutedExtendedTube_subset_realPoincareSpacelikeDomain n
  have hΩ_an : IsAnalyticExtensionDomain (permutedExtendedTube n) Ω :=
    isAnalyticExtensionDomain_realPoincareSpacelikeDomain n
  have h_ext : ∀ α : Fin n → ι, ∃ F : (Fin n → Fin 4 → ℂ) → ℂ,
      AnalyticOnNhd ℂ F Ω ∧
      Set.EqOn F (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) :=
    fun α => hΩ_an.2.2.2 _ (analyticOnNhd_wightmanPermutedTubeExt R W hη E h_cov hperm α)
  choose F hF_an hF_eq using h_ext
  have hF_fwd : ∀ α : Fin n → ι, ∀ z ∈ forward_tube_n n, F α z = E.H n α z := fun α z hz => by
    rw [hF_eq α (forward_tube_subset_permutedExtendedTube n hz)]
    exact wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hz
  have hF_uniq : ∀ α : Fin n → ι, ∀ G : (Fin n → Fin 4 → ℂ) → ℂ,
      DifferentiableOn ℂ G Ω →
      Set.EqOn G (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) →
      Set.EqOn G (F α) Ω := fun α G hG_diff hG_eq =>
    holomorphicExtension_unique hΩ_open hΩ_conn.isPreconnected
      (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n).nonempty
      hΩ_sub hG_diff (hF_an α).differentiableOn hG_eq (hF_eq α)
  have hF_sl2c : ∀ (A : SL2C) (α : Fin n → ι), ∀ z ∈ Ω,
      F α (spinorPhi (A, sl2c_conj A) • z) =
        ∑ β : Fin n → ι, (∏ i, R.σ (A, sl2c_conj A) (α i) (β i)) * F β z := by
    intro A α z hz
    let g : SL2C × SL2C := (A, sl2c_conj A)
    let G₁ : (Fin n → Fin 4 → ℂ) → ℂ := fun w => F α (spinorPhi g • w)
    let G₂ : (Fin n → Fin 4 → ℂ) → ℂ := fun w =>
      ∑ β : Fin n → ι, (∏ i, R.σ g (α i) (β i)) * F β w
    have hG₁_diff : DifferentiableOn ℂ G₁ Ω :=
      (hF_an α).differentiableOn.comp
        (complexLorentzCLE n (spinorPhi g)).differentiable.differentiableOn
        (fun w hw => realPoincareSpacelikeDomain_sl2c_invariant n A hw)
    have hG₂_diff : DifferentiableOn ℂ G₂ Ω :=
      DifferentiableOn.fun_sum fun β _ => (hF_an β).differentiableOn.const_mul _
    have h_on_pet : Set.EqOn G₁ G₂ (permutedExtendedTube n) := by
      intro w hw
      have hwg : spinorPhi g • w ∈ permutedExtendedTube n :=
        permutedExtendedTube_lorentz_invariant n (spinorPhi g) hw
      dsimp [G₁, G₂]
      rw [hF_eq α hwg, wightmanPermutedTubeExt_complexCovariant R W hη E h_cov hperm g α hw]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hF_eq β hw]
    exact holomorphicExtension_unique hΩ_open hΩ_conn.isPreconnected
      (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n).nonempty
      hΩ_sub hG₁_diff hG₂_diff h_on_pet (fun _ _ => rfl) hz
  have hF_neg : ∀ (α : Fin n → ι), ∀ z ∈ Ω,
      F α (-z) = ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * F β z := by
    intro α z hz
    let G₁ : (Fin n → Fin 4 → ℂ) → ℂ := fun w => F α (-w)
    let G₂ : (Fin n → Fin 4 → ℂ) → ℂ := fun w =>
      ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * F β w
    have hG₁_diff : DifferentiableOn ℂ G₁ Ω :=
      (hF_an α).differentiableOn.comp differentiable_id.neg.differentiableOn
        (fun w hw => realPoincareSpacelikeDomain_neg_invariant n hw)
    have hG₂_diff : DifferentiableOn ℂ G₂ Ω :=
      DifferentiableOn.fun_sum fun β _ => (hF_an β).differentiableOn.const_mul _
    have h_on_pet : Set.EqOn G₁ G₂ (permutedExtendedTube n) := by
      intro w hw
      have hw_neg : -w ∈ permutedExtendedTube n := by
        rw [← spinorPhi_neg_one_one_smul n w]
        exact permutedExtendedTube_lorentz_invariant n (spinorPhi (-1, 1)) hw
      dsimp [G₁, G₂]
      rw [hF_eq α hw_neg, ← spinorPhi_neg_one_one_smul n w,
        wightmanPermutedTubeExt_complexCovariant R W hη E h_cov hperm (-1, 1) α hw]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hF_eq β hw]
    exact holomorphicExtension_unique hΩ_open hΩ_conn.isPreconnected
      (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n).nonempty
      hΩ_sub hG₁_diff hG₂_diff h_on_pet (fun _ _ => rfl) hz
  have hF_perm : ∀ (π : Equiv.Perm (Fin n)) (α : Fin n → ι), ∀ z ∈ Ω,
      F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z := by
    intro π α z hz
    let L : (Fin n → Fin 4 → ℂ) → (Fin n → Fin 4 → ℂ) := fun w => w ∘ π
    have hL_diff : Differentiable ℂ L :=
      differentiable_pi.mpr fun i => differentiable_apply (π i)
    let G₁ : (Fin n → Fin 4 → ℂ) → ℂ := fun w => F (α ∘ π) (L w)
    let G₂ : (Fin n → Fin 4 → ℂ) → ℂ := fun w => η ^ permInversions π * F α w
    have hG₁_diff : DifferentiableOn ℂ G₁ Ω :=
      (hF_an (α ∘ π)).differentiableOn.comp hL_diff.differentiableOn
        (fun w hw => realPoincareSpacelikeDomain_perm_invariant n π hw)
    have hG₂_diff : DifferentiableOn ℂ G₂ Ω := (hF_an α).differentiableOn.const_mul _
    have h_on_pet : Set.EqOn G₁ G₂ (permutedExtendedTube n) := by
      intro w hw
      have hwπ : w ∘ π ∈ permutedExtendedTube n := permutedExtendedTube_perm_invariant n π hw
      dsimp [G₁, G₂, L]
      rw [hF_eq (α ∘ π) hwπ, hF_eq α hw]
      exact wightmanPermutedTubeExt_perm R W hη E hperm π α hw
    exact holomorphicExtension_unique hΩ_open hΩ_conn.isPreconnected
      (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n).nonempty
      hΩ_sub hG₁_diff hG₂_diff h_on_pet (fun _ _ => rfl) hz
  have hF_pct : ∀ (α : Fin n → ι), ∀ z ∈ Ω,
      F α (-(z ∘ Fin.rev)) =
        η ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → ι, (∏ i, R.σ (-1, 1) (α i) (β i)) * F (β ∘ Fin.rev) z := by
    intro α z hz
    have hz_rev : z ∘ Fin.rev ∈ Ω :=
      realPoincareSpacelikeDomain_perm_invariant n (revPerm n) hz
    rw [hF_neg α (z ∘ Fin.rev) hz_rev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hβ_eq : (β ∘ Fin.rev) ∘ ⇑(revPerm n) = β := by
      ext i; simp [revPerm, Fin.rev_rev]
    have hperm_rev := hF_perm (revPerm n) (β ∘ Fin.rev) z hz
    rw [hβ_eq, permInversions_revPerm n] at hperm_rev
    change (∏ i, R.σ (-1, 1) (α i) (β i)) * F β (z ∘ ⇑(revPerm n)) = _
    rw [hperm_rev]
    ring
  have hF_trans : ∀ (α : Fin n → ι) (c : Fin 4 → ℂ),
      (∀ z ∈ forward_tube_n n, E.H n α (fun i => z i + c) = E.H n α z) →
      ∀ z ∈ Ω, F α (fun i => z i + c) = F α z := by
    intro α c h_tr z hz
    let T : (Fin n → Fin 4 → ℂ) → (Fin n → Fin 4 → ℂ) := fun w i => w i + c
    have hT_diff : Differentiable ℂ T :=
      differentiable_pi.mpr fun i => (differentiable_apply i).add (differentiable_const c)
    let G₁ : (Fin n → Fin 4 → ℂ) → ℂ := fun w => F α (T w)
    have hG₁_diff : DifferentiableOn ℂ G₁ Ω :=
      (hF_an α).differentiableOn.comp hT_diff.differentiableOn
        (fun w hw => realPoincareSpacelikeDomain_add_const n c hw)
    have h_on_fwd : Set.EqOn G₁ (F α) (forward_tube_n n) := by
      intro w hw
      have hw_add : T w ∈ forward_tube_n n := forwardTube_add_const c hw
      dsimp [G₁]
      rw [hF_fwd α (T w) hw_add, h_tr w hw, hF_fwd α w hw]
    exact differentiableOn_eqOn_of_isPreconnected hΩ_open hΩ_conn.isPreconnected
      hG₁_diff (hF_an α).differentiableOn (forward_tube_n_isOpen n)
      ((forward_tube_subset_permutedExtendedTube n).trans hΩ_sub)
      (forward_tube_n_nonempty n) h_on_fwd hz
  have hF_realAn : ∀ α : Fin n → ι,
      AnalyticOnNhd ℝ (fun x : Fin n → Fin 4 → ℝ => F α (coeReal n x))
        (totallySpacelike n) := fun α x hx => by
    have hC : AnalyticAt ℂ (F α) (coeRealCLM n x) :=
      hF_an α (coeReal n x) (coeReal_totallySpacelike_subset_realPoincareSpacelikeDomain n
        ⟨x, hx, rfl⟩)
    exact hC.restrictScalars.comp ((coeRealCLM n).analyticAt x)
  have hF_realUniq : ∀ (α : Fin n → ι) (G : (Fin n → Fin 4 → ℝ) → ℂ)
      (U : Set (Fin n → Fin 4 → ℝ)),
      AnalyticOnNhd ℝ G (totallySpacelike n) →
      IsOpen U → U.Nonempty → U ⊆ totallySpacelike n →
      Set.EqOn G (fun x => F α (coeReal n x)) U →
      Set.EqOn G (fun x => F α (coeReal n x)) (totallySpacelike n) := by
    intro α G U hG_an hU_open hU_ne hU_sub hG_eq
    obtain ⟨x₀, hx₀⟩ := hU_ne
    have hev : G =ᶠ[𝓝 x₀] fun x => F α (coeReal n x) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx₀) hG_eq
    exact hG_an.eqOn_of_preconnected_of_eventuallyEq (hF_realAn α)
      (isConnected_totallySpacelike n).isPreconnected (hU_sub hx₀) hev
  have hF_poincare : TubeTranslationInvariant E →
      ∀ (a : Fin 4 → ℝ) (A : SL2C) (α : Fin n → ι), ∀ x ∈ totallySpacelike n,
        F α (coeReal n (fun i => poincareAct a A (x i))) =
          ∑ β : Fin n → ι, (∏ i, R.rep A (α i) (β i)) * F β (coeReal n x) := by
    intro h_tr a A α x hx
    have hx_mem : coeReal n x ∈ Ω :=
      coeReal_totallySpacelike_subset_realPoincareSpacelikeDomain n ⟨x, hx, rfl⟩
    have hAx_mem : spinorPhi (A, sl2c_conj A) • coeReal n x ∈ Ω :=
      realPoincareSpacelikeDomain_sl2c_invariant n A hx_mem
    rw [coeReal_poincareAct n a A x,
      hF_trans α (fun μ => (a μ : ℂ)) (fun w hw => h_tr n α w _ hw) _ hAx_mem,
      hF_sl2c A α (coeReal n x) hx_mem]
    rfl
  have hF_bdy : ∀ (α : Fin n → ι) (f : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike n →
      W n α f = ∫ x : Fin n → Fin 4 → ℝ, F α (coeReal n x) * f x := by
    intro α f hf_supp hf_tsupp
    exact W_eq_integral_of_continuousOn_ext E hΩ_open
      ((forward_tube_subset_permutedExtendedTube n).trans hΩ_sub)
      (hF_an α).continuousOn (hF_fwd α) f hf_supp
      ((Set.image_mono hf_tsupp).trans
        (coeReal_totallySpacelike_subset_realPoincareSpacelikeDomain n))
  have hF_micro : ∀ (π : Equiv.Perm (Fin n)) (α : Fin n → ι)
      (f f' : SchwartzMap (Fin n → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin n → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike n →
      (∀ x : Fin n → Fin 4 → ℝ, f' (x ∘ π) = f x) →
      W n α f = η ^ permInversions π * W n (α ∘ π) f' := by
    intro π α f f' hf_supp hf_tsupp hff'
    have hf'_eq : (f' : (Fin n → Fin 4 → ℝ) → ℂ) =
        (f : (Fin n → Fin 4 → ℝ) → ℂ) ∘ ⇑(permCoordCLE n π⁻¹).toHomeomorph := by
      ext y
      have hy : (y ∘ ⇑π⁻¹) ∘ ⇑π = y := by ext i μ; simp
      have h := hff' (y ∘ ⇑π⁻¹)
      rw [hy] at h
      exact h
    have hf'_supp : HasCompactSupport (f' : (Fin n → Fin 4 → ℝ) → ℂ) := by
      rw [hf'_eq]
      exact hf_supp.comp_homeomorph (permCoordCLE n π⁻¹).toHomeomorph
    have hf'_tsupp : tsupport (f' : (Fin n → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike n := by
      intro y hy
      rw [hf'_eq] at hy
      have hy_in : y ∘ ⇑π⁻¹ ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ) :=
        mem_tsupport_of_comp_continuous (permCoordCLE n π⁻¹).continuous hy
      have hts := totallySpacelike_perm (hf_tsupp hy_in) π
      have hy_back : (y ∘ ⇑π⁻¹) ∘ ⇑π = y := by ext i μ; simp
      rwa [hy_back] at hts
    rw [hF_bdy α f hf_supp hf_tsupp, hF_bdy (α ∘ π) f' hf'_supp hf'_tsupp,
      ← integral_comp_perm n π (fun y => F (α ∘ π) (coeReal n y) * f' y),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ tsupport (f : (Fin n → Fin 4 → ℝ) → ℂ)
    · have hx_mem : coeReal n x ∈ Ω :=
        coeReal_totallySpacelike_subset_realPoincareSpacelikeDomain n ⟨x, hf_tsupp hx, rfl⟩
      have hcoe_π : coeReal n (x ∘ π) = coeReal n x ∘ π := rfl
      rw [hcoe_π, hF_perm π α (coeReal n x) hx_mem, hff' x]
      have hη_sq : η ^ permInversions π * η ^ permInversions π = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        rcases hη with rfl | rfl <;> norm_num
      calc F α (coeReal n x) * f x
          = (η ^ permInversions π * η ^ permInversions π) * (F α (coeReal n x) * f x) := by
            rw [hη_sq, one_mul]
        _ = η ^ permInversions π * (η ^ permInversions π * F α (coeReal n x) * f x) := by
            ring
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hff' x, hfx]
      simp
  exact ⟨F, fun α => ⟨hF_an α, hF_eq α, hF_fwd α, hF_uniq α⟩,
    hF_sl2c, hF_neg, hF_pct, hF_perm, hF_trans,
    hF_realAn, hF_realUniq, hF_poincare, hF_bdy, hF_micro⟩

theorem m2_track2_realPoincareSpacelike :
    ∀ n : ℕ,
      Target_M2_Track2A_RealPoincareSpacelikeDomain n ∧
      Target_M2_Track2B_WightmanRealPoincareAndBoundary n :=
  fun n =>
    ⟨m2_track2A_realPoincareSpacelikeDomain n,
      m2_track2B_wightmanRealPoincareAndBoundary n⟩

end

end QFT
