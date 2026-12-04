import QFT.FreeField.Fock

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix

namespace QFT

noncomputable section

def complexMinkowskiBilin (ζ₁ ζ₂ : Fin 4 → ℂ) : ℂ :=
  dotProduct ζ₁ (minkowskiMetric.mulVec ζ₂)

def complexMinkowskiSq (ζ : Fin 4 → ℂ) : ℂ :=
  complexMinkowskiBilin ζ ζ

lemma complexMinkowskiSq_explicit (ζ : Fin 4 → ℂ) :
    complexMinkowskiSq ζ = ζ 0 ^ 2 - ζ 1 ^ 2 - ζ 2 ^ 2 - ζ 3 ^ 2 := by
  simp [complexMinkowskiSq, complexMinkowskiBilin, dotProduct, mulVec, minkowskiMetric,
    Fin.sum_univ_four]
  ring

lemma complexMinkowskiSq_neg (ζ : Fin 4 → ℂ) :
    complexMinkowskiSq (-ζ) = complexMinkowskiSq ζ := by
  simp only [complexMinkowskiSq_explicit, Pi.neg_apply]
  ring

lemma complexMinkowskiSq_smul (c : ℂ) (ζ : Fin 4 → ℂ) :
    complexMinkowskiSq (c • ζ) = c ^ 2 * complexMinkowskiSq ζ := by
  simp only [complexMinkowskiSq_explicit, Pi.smul_apply, smul_eq_mul]
  ring

lemma complexMinkowskiSq_coeReal (x : Fin 4 → ℝ) :
    complexMinkowskiSq (fun k => (x k : ℂ)) = (minkowskiInner x x : ℂ) := by
  rw [complexMinkowskiSq_explicit, minkowskiInner_explicit]
  push_cast
  ring

private lemma vecMul_eq_transpose_mulVec_complex (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    Matrix.vecMul v M = Mᵀ *ᵥ v := by
  ext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

lemma complexMinkowskiBilin_mulVec_eq (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hM : Mᵀ * minkowskiMetric * M = minkowskiMetric) (ζ₁ ζ₂ : Fin 4 → ℂ) :
    complexMinkowskiBilin (M *ᵥ ζ₁) (M *ᵥ ζ₂) = complexMinkowskiBilin ζ₁ ζ₂ := by
  dsimp [complexMinkowskiBilin]
  have h1 : dotProduct (M *ᵥ ζ₁) (minkowskiMetric *ᵥ (M *ᵥ ζ₂)) =
      dotProduct ζ₁ (Mᵀ *ᵥ (minkowskiMetric *ᵥ (M *ᵥ ζ₂))) := by
    rw [dotProduct_comm (M *ᵥ ζ₁), Matrix.dotProduct_mulVec, dotProduct_comm]
    congr 1
    exact vecMul_eq_transpose_mulVec_complex M (minkowskiMetric *ᵥ (M *ᵥ ζ₂))
  rw [h1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]

theorem complexMinkowskiSq_lorentz_invariant (Λ : SpecialSpecialComplexLorentzGroup)
    (ζ : Fin 4 → ℂ) :
    complexMinkowskiSq (Λ • ζ) = complexMinkowskiSq ζ := by
  change complexMinkowskiBilin (Λ.val.val *ᵥ ζ) (Λ.val.val *ᵥ ζ) = complexMinkowskiBilin ζ ζ
  exact complexMinkowskiBilin_mulVec_eq Λ.val.val Λ.property.1 ζ ζ

lemma differentiable_complexMinkowskiSq : Differentiable ℂ complexMinkowskiSq := by
  have h_eq : complexMinkowskiSq = fun ζ : Fin 4 → ℂ =>
      ζ 0 ^ 2 - ζ 1 ^ 2 - ζ 2 ^ 2 - ζ 3 ^ 2 := funext complexMinkowskiSq_explicit
  rw [h_eq]
  exact (((((differentiable_apply 0).pow 2).sub ((differentiable_apply 1).pow 2)).sub
    ((differentiable_apply 2).pow 2)).sub ((differentiable_apply 3).pow 2))

lemma continuous_complexMinkowskiSq : Continuous complexMinkowskiSq :=
  differentiable_complexMinkowskiSq.continuous

def nonnegRealRay : Set ℂ :=
  { w : ℂ | w.im = 0 ∧ 0 ≤ w.re }

lemma isClosed_nonnegRealRay : IsClosed nonnegRealRay :=
  (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)

lemma isOpen_compl_nonnegRealRay : IsOpen nonnegRealRayᶜ :=
  isClosed_nonnegRealRay.isOpen_compl

def pairwiseCutDomain (n : ℕ) : Set (Fin n → Fin 4 → ℂ) :=
  { z | ∀ i j : Fin n, i ≠ j → complexMinkowskiSq (z i - z j) ∉ nonnegRealRay }

theorem isOpen_pairwiseCutDomain (n : ℕ) : IsOpen (pairwiseCutDomain n) := by
  let U : Fin n → Fin n → Set (Fin n → Fin 4 → ℂ) := fun i j =>
    if i = j then Set.univ
    else (fun z : Fin n → Fin 4 → ℂ => complexMinkowskiSq (z i - z j)) ⁻¹' nonnegRealRayᶜ
  have hU_open : ∀ i j : Fin n, IsOpen (U i j) := by
    intro i j
    by_cases hij : i = j
    · simp only [U, ite_eq_left hij]
      exact isOpen_univ
    · simp only [U, ite_eq_right hij]
      refine isOpen_compl_nonnegRealRay.preimage ?_
      exact continuous_complexMinkowskiSq.comp ((continuous_apply i).sub (continuous_apply j))
  have h_eq : pairwiseCutDomain n = ⋂ i : Fin n, ⋂ j : Fin n, U i j := by
    ext z
    simp only [pairwiseCutDomain, Set.mem_ofPred_eq, Set.mem_iInter, U]
    constructor
    · intro hz i j
      by_cases hij : i = j
      · simp [hij]
      · simp only [ite_eq_right hij, Set.mem_preimage, Set.mem_compl_iff]
        exact hz i j hij
    · intro hz i j hij
      have hzj := hz i j
      simp only [ite_eq_right hij, Set.mem_preimage, Set.mem_compl_iff] at hzj
      exact hzj
  rw [h_eq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => hU_open i j

theorem pairwiseCutDomain_add_const (n : ℕ) (a : Fin 4 → ℂ) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ pairwiseCutDomain n) :
    (fun i => z i + a) ∈ pairwiseCutDomain n := by
  intro i j hij
  have hsub : (z i + a) - (z j + a) = z i - z j := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsub]
  exact hz i j hij

lemma complexLorentz_smul_sub (Λ : SpecialSpecialComplexLorentzGroup)
    (u v : Fin 4 → ℂ) :
    Λ • u - Λ • v = Λ • (u - v) := by
  change Λ.val.val *ᵥ u - Λ.val.val *ᵥ v = Λ.val.val *ᵥ (u - v)
  rw [Matrix.mulVec_sub]

theorem pairwiseCutDomain_lorentz_invariant (n : ℕ) (Λ : SpecialSpecialComplexLorentzGroup)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain n) :
    (Λ • z) ∈ pairwiseCutDomain n := by
  intro i j hij
  have hsub : (Λ • z) i - (Λ • z) j = Λ • (z i - z j) :=
    complexLorentz_smul_sub Λ (z i) (z j)
  rw [hsub, complexMinkowskiSq_lorentz_invariant]
  exact hz i j hij

theorem pairwiseCutDomain_perm_invariant (n : ℕ) (π : Equiv.Perm (Fin n))
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain n) :
    (z ∘ π) ∈ pairwiseCutDomain n := by
  intro i j hij
  exact hz (π i) (π j) (π.injective.ne hij)

private lemma forward_tube_n_diff_step {n : ℕ} {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n n) :
    ∀ (d i : ℕ) (hi : i + d + 1 < n),
      (fun k => -((z ⟨i, by omega⟩ - z ⟨i + d + 1, hi⟩) k).im) ∈ forward_light_cone
  | 0, i, hi => by
    have h_congr : (⟨i + 0 + 1, hi⟩ : Fin n) = ⟨(⟨i, by omega⟩ : Fin n).val + 1, by omega⟩ :=
      Fin.ext rfl
    rw [h_congr]
    exact hz ⟨i, by omega⟩ (by omega)
  | d + 1, i, hi => by
    have ih := forward_tube_n_diff_step hz d i (by omega)
    let i₀ : Fin n := ⟨i, by omega⟩
    let j₁ : Fin n := ⟨i + d + 1, by omega⟩
    let j₂ : Fin n := ⟨i + (d + 1) + 1, hi⟩
    have hstep : (fun k => -((z j₁ - z j₂) k).im) ∈ forward_light_cone := by
      have hj₂ : (⟨j₁.val + 1, by dsimp [j₁]; omega⟩ : Fin n) = j₂ :=
        Fin.ext (by dsimp [j₁, j₂]; omega)
      simpa [hj₂] using hz j₁ (by dsimp [j₁]; omega)
    have h_split :
        (fun k => -((z i₀ - z j₂) k).im) =
          (fun k => -((z i₀ - z j₁) k).im) + (fun k => -((z j₁ - z j₂) k).im) := by
      ext k
      simp only [Pi.add_apply, Pi.sub_apply, Complex.sub_im]
      ring
    change (fun k => -((z i₀ - z j₂) k).im) ∈ forward_light_cone
    rw [h_split]
    exact forward_light_cone_add ih hstep

lemma forward_tube_n_diff_mem_cone {n : ℕ} {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n n) {i j : Fin n} (hij : i < j) :
    (fun k => -((z i - z j) k).im) ∈ forward_light_cone := by
  have hij_val : i.val < j.val := hij
  have hi_eq : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
  have hj_eq : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin n) = j := by
    apply Fin.ext
    dsimp
    omega
  have h := forward_tube_n_diff_step hz (j.val - i.val - 1) i.val (by omega)
  rw [hi_eq, hj_eq] at h
  exact h

lemma minkowski_orthog_timelike_nonpos {x y : Fin 4 → ℝ}
    (hy : y ∈ forward_light_cone) (hxy : minkowskiInner x y = 0) :
    minkowskiInner x x ≤ 0 := by
  have hy0 : 0 < y 0 := hy.1
  have hyy : 0 < minkowskiInner y y := hy.2
  rw [minkowskiInner_explicit] at hyy hxy ⊢
  have h_eq : x 0 * y 0 = x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by linarith
  have hcs := cauchy_schwarz_3 (x 1) (x 2) (x 3) (y 1) (y 2) (y 3)
  have h_sq : (x 0) ^ 2 * (y 0) ^ 2 ≤
      ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := by
    calc (x 0) ^ 2 * (y 0) ^ 2 = (x 0 * y 0) ^ 2 := by ring
      _ = (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 := by rw [h_eq]
      _ ≤ ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := hcs
  have hy_lt : (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 ≤ (y 0) ^ 2 := by linarith
  have hx_spatial_nn : 0 ≤ (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by positivity
  have h_mul : (x 0) ^ 2 * (y 0) ^ 2 ≤ ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) * (y 0) ^ 2 :=
    le_trans h_sq (mul_le_mul_of_nonneg_left hy_lt hx_spatial_nn)
  have hy0_sq : 0 < (y 0) ^ 2 := sq_pos_of_pos hy0
  have h_le : (x 0) ^ 2 ≤ (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 :=
    le_of_mul_le_mul_right h_mul hy0_sq
  linarith

theorem complexMinkowskiSq_notMem_nonnegRealRay_of_neg_im_mem_cone {ζ : Fin 4 → ℂ}
    (hζ : (fun k => -(ζ k).im) ∈ forward_light_cone) :
    complexMinkowskiSq ζ ∉ nonnegRealRay := by
  let x : Fin 4 → ℝ := fun k => (ζ k).re
  let y : Fin 4 → ℝ := fun k => -(ζ k).im
  have hre : (complexMinkowskiSq ζ).re = minkowskiInner x x - minkowskiInner y y := by
    rw [complexMinkowskiSq_explicit, minkowskiInner_explicit, minkowskiInner_explicit]
    simp only [x, y, Complex.sub_re, sq, Complex.mul_re]
    ring
  have him : (complexMinkowskiSq ζ).im = -2 * minkowskiInner x y := by
    rw [complexMinkowskiSq_explicit, minkowskiInner_explicit]
    simp only [x, y, Complex.sub_im, sq, Complex.mul_im]
    ring
  rintro ⟨h_im0, h_re_nn⟩
  have hxy : minkowskiInner x y = 0 := by linarith [him]
  have hxx : minkowskiInner x x ≤ 0 := minkowski_orthog_timelike_nonpos hζ hxy
  have hyy : 0 < minkowskiInner y y := hζ.2
  linarith [hre]

theorem forward_tube_subset_pairwiseCutDomain (n : ℕ) :
    forward_tube_n n ⊆ pairwiseCutDomain n := by
  intro z hz i j hij
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · exact complexMinkowskiSq_notMem_nonnegRealRay_of_neg_im_mem_cone
      (forward_tube_n_diff_mem_cone hz hij_lt)
  · have h_neg : z i - z j = -(z j - z i) := (neg_sub (z j) (z i)).symm
    rw [h_neg, complexMinkowskiSq_neg]
    exact complexMinkowskiSq_notMem_nonnegRealRay_of_neg_im_mem_cone
      (forward_tube_n_diff_mem_cone hz hji_lt)

theorem extended_tube_subset_pairwiseCutDomain (n : ℕ) :
    extended_tube_n n ⊆ pairwiseCutDomain n := by
  intro z hz
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, rfl⟩
  exact pairwiseCutDomain_lorentz_invariant n Λ (forward_tube_subset_pairwiseCutDomain n hw)

def permutedExtendedTube (n : ℕ) : Set (Fin n → Fin 4 → ℂ) :=
  ⋃ π : Equiv.Perm (Fin n), { z | (z ∘ π) ∈ extended_tube_n n }

lemma mem_permutedExtendedTube_iff (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    z ∈ permutedExtendedTube n ↔ ∃ π : Equiv.Perm (Fin n), (z ∘ π) ∈ extended_tube_n n :=
  Set.mem_iUnion

lemma extended_tube_subset_permutedExtendedTube (n : ℕ) :
    extended_tube_n n ⊆ permutedExtendedTube n := by
  intro z hz
  exact Set.mem_iUnion.mpr ⟨1, by simpa using hz⟩

lemma permutedExtendedTube_eq_univ_of_le_one {n : ℕ} (hn : n ≤ 1) :
    permutedExtendedTube n = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true]
  refine (extended_tube_subset_permutedExtendedTube n) ?_
  refine Set.mem_iUnion.mpr ⟨1, z, ?_, one_smul _ _⟩
  intro i hi
  omega

theorem isOpen_permutedExtendedTube (n : ℕ) : IsOpen (permutedExtendedTube n) := by
  refine isOpen_iUnion fun π => ?_
  have h_cont : Continuous (fun z : Fin n → Fin 4 → ℂ => z ∘ π) :=
    continuous_pi fun i => continuous_apply (π i)
  exact (extended_tube_is_open n).preimage h_cont

theorem permutedExtendedTube_perm_invariant (n : ℕ) (σ : Equiv.Perm (Fin n))
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ permutedExtendedTube n) :
    (z ∘ σ) ∈ permutedExtendedTube n := by
  rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
  refine Set.mem_iUnion.mpr ⟨σ⁻¹ * π, ?_⟩
  change (z ∘ σ) ∘ (σ⁻¹ * π : Equiv.Perm (Fin n)) ∈ extended_tube_n n
  have h_eq : (z ∘ σ) ∘ (σ⁻¹ * π : Equiv.Perm (Fin n)) = z ∘ π := by
    ext i μ
    change z (σ ((σ⁻¹ * π) i)) μ = z (π i) μ
    simp
  rw [h_eq]
  exact hzπ

theorem permutedExtendedTube_lorentz_invariant (n : ℕ) (Λ : SpecialSpecialComplexLorentzGroup)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ permutedExtendedTube n) :
    (Λ • z) ∈ permutedExtendedTube n := by
  rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
  refine Set.mem_iUnion.mpr ⟨π, ?_⟩
  rcases Set.mem_iUnion.mp hzπ with ⟨Λ', w, hw, h_eq⟩
  refine Set.mem_iUnion.mpr ⟨Λ * Λ', w, hw, ?_⟩
  refine funext fun i => ?_
  have hi : Λ'.val.val *ᵥ w i = z (π i) := congrFun h_eq i
  have hmul : (Λ * Λ').val.val = Λ.val.val * Λ'.val.val := rfl
  change (Λ * Λ').val.val *ᵥ w i = Λ.val.val *ᵥ z (π i)
  rw [hmul, ← Matrix.mulVec_mulVec, hi]

lemma extended_tube_add_const (n : ℕ) (a : Fin 4 → ℂ) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ extended_tube_n n) :
    (fun i => z i + a) ∈ extended_tube_n n := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, rfl⟩
  let w' : Fin n → Fin 4 → ℂ := fun i => w i + Λ⁻¹ • a
  refine Set.mem_iUnion.mpr ⟨Λ, w', ?_, ?_⟩
  · intro i hi
    have hsub : w' i - w' ⟨i.val + 1, hi⟩ = w i - w ⟨i.val + 1, hi⟩ := by
      ext k
      simp only [w', Pi.sub_apply, Pi.add_apply]
      ring
    rw [hsub]
    exact hw i hi
  · ext i k
    have hi_smul : (Λ • w') i = Λ • w i + a := by
      change Λ.val.val *ᵥ (w i + Λ⁻¹ • a) = Λ.val.val *ᵥ w i + a
      rw [Matrix.mulVec_add]
      have h_inv : Λ.val.val *ᵥ (Λ⁻¹ • a) = a := by
        change (Λ • (Λ⁻¹ • a)) = a
        exact smul_inv_smul Λ a
      rw [h_inv]
    exact congrFun hi_smul k

theorem permutedExtendedTube_add_const (n : ℕ) (a : Fin 4 → ℂ) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ permutedExtendedTube n) :
    (fun i => z i + a) ∈ permutedExtendedTube n := by
  rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
  exact Set.mem_iUnion.mpr ⟨π, extended_tube_add_const n a hzπ⟩

theorem permutedExtendedTube_subset_pairwiseCutDomain (n : ℕ) :
    permutedExtendedTube n ⊆ pairwiseCutDomain n := by
  intro z hz
  rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
  have h_perm := extended_tube_subset_pairwiseCutDomain n hzπ
  have h_back := pairwiseCutDomain_perm_invariant n π⁻¹ h_perm
  have h_id : (z ∘ π) ∘ (π⁻¹ : Equiv.Perm (Fin n)) = z := by
    ext i μ
    change z (π (π⁻¹ i)) μ = z i μ
    simp
  rwa [h_id] at h_back

theorem jost_perm_mem_permutedExtendedTube {n : ℕ} (hn : 1 < n) (π : Equiv.Perm (Fin n))
    {x : Fin n → Fin 4 → ℝ} (hx : (x ∘ π) ∈ jost_points_n n) :
    coeReal n x ∈ permutedExtendedTube n := by
  refine Set.mem_iUnion.mpr ⟨π, ?_⟩
  change (coeReal n x) ∘ π ∈ extended_tube_n n
  have h_eq : (coeReal n x) ∘ π = coeReal n (x ∘ π) := rfl
  rw [h_eq]
  exact (jost_theorem n (x ∘ π) hn).mp hx

lemma permutedExtendedTube_eq_permuted_extended_tube_n (n : ℕ) :
    permutedExtendedTube n = permuted_extended_tube_n n := by
  ext z
  simp [permutedExtendedTube, permuted_extended_tube_n]

theorem wickEmbedN_nonCoincident_mem_permutedExtendedTube (n : ℕ)
    {x : Fin n → Fin 4 → ℝ} (hx : x ∈ nonCoincidentEuclidN n) :
    wickEmbedN n x ∈ permutedExtendedTube n := by
  rw [permutedExtendedTube_eq_permuted_extended_tube_n]
  exact wickEmbedN_mem_permuted_extended_tube_n hx

theorem isConnected_permutedExtendedTube (n : ℕ) : IsConnected (permutedExtendedTube n) := by
  refine ⟨?_, ?_⟩
  · rcases (extended_tube_is_connected n).nonempty with ⟨z₀, hz₀⟩
    exact ⟨z₀, extended_tube_subset_permutedExtendedTube n hz₀⟩
  · by_cases hn : n ≤ 1
    · rw [permutedExtendedTube_eq_univ_of_le_one hn]
      exact isPreconnected_univ
    · have hn_gt : 1 < n := by omega
      let S : Equiv.Perm (Fin n) → Set (Fin n → Fin 4 → ℂ) :=
        fun π => { z | (z ∘ π) ∈ extended_tube_n n }
      have hS_pre : ∀ π : Equiv.Perm (Fin n), IsPreconnected (S π) := by
        intro π
        have h_img : S π = (fun w : Fin n → Fin 4 → ℂ => w ∘ π.symm) '' extended_tube_n n := by
          ext z
          simp only [S, Set.mem_ofPred_eq, Set.mem_image]
          constructor
          · intro hz
            refine ⟨z ∘ π, hz, ?_⟩
            ext i μ
            change z (π (π.symm i)) μ = z i μ
            simp
          · rintro ⟨w, hw, rfl⟩
            have h_id : (w ∘ π.symm) ∘ π = w := by
              ext i μ
              change w (π.symm (π i)) μ = w i μ
              simp
            rwa [h_id]
        rw [h_img]
        exact (extended_tube_is_connected n).isPreconnected.image _
          (continuous_pi fun i => continuous_apply (π.symm i)).continuousOn
      have h_inter : ∀ π : Equiv.Perm (Fin n), (S 1 ∩ S π).Nonempty := by
        intro π
        obtain ⟨x, hx₁, hxπ⟩ := jost_inter_perm_nonempty n π
        refine ⟨coeReal n x, ?_, ?_⟩
        · change (coeReal n x) ∘ (1 : Equiv.Perm (Fin n)) ∈ extended_tube_n n
          simpa using (jost_theorem n x hn_gt).mp hx₁
        · change (coeReal n x) ∘ π ∈ extended_tube_n n
          exact (jost_theorem n (x ∘ π) hn_gt).mp hxπ
      intro U V hU hV hUV hDU hDV
      have hS_sub : ∀ π : Equiv.Perm (Fin n), S π ⊆ U ∪ V :=
        fun π z hz => hUV (Set.mem_iUnion.mpr ⟨π, hz⟩)
      by_cases h1U : (S 1 ∩ U).Nonempty
      · by_cases h1V : (S 1 ∩ V).Nonempty
        · obtain ⟨z, hz1, hzUV⟩ := hS_pre 1 U V hU hV (hS_sub 1) h1U h1V
          exact ⟨z, Set.mem_iUnion.mpr ⟨1, hz1⟩, hzUV⟩
        · have hS1_sub_U : S 1 ⊆ U := by
            intro z hz
            rcases hS_sub 1 hz with hzU | hzV
            · exact hzU
            · exact False.elim (h1V ⟨z, hz, hzV⟩)
          rcases hDV with ⟨zV, hzV_mem, hzVV⟩
          rcases Set.mem_iUnion.mp hzV_mem with ⟨π, hzπ⟩
          obtain ⟨z₀, hz₀_1, hz₀_π⟩ := h_inter π
          obtain ⟨z, hz_π, hzUV⟩ := hS_pre π U V hU hV (hS_sub π)
            ⟨z₀, hz₀_π, hS1_sub_U hz₀_1⟩ ⟨zV, hzπ, hzVV⟩
          exact ⟨z, Set.mem_iUnion.mpr ⟨π, hz_π⟩, hzUV⟩
      · have hS1_sub_V : S 1 ⊆ V := by
          intro z hz
          rcases hS_sub 1 hz with hzU | hzV
          · exact False.elim (h1U ⟨z, hz, hzU⟩)
          · exact hzV
        rcases hDU with ⟨zU, hzU_mem, hzUU⟩
        rcases Set.mem_iUnion.mp hzU_mem with ⟨π, hzπ⟩
        obtain ⟨z₀, hz₀_1, hz₀_π⟩ := h_inter π
        obtain ⟨z, hz_π, hzUV⟩ := hS_pre π U V hU hV (hS_sub π)
          ⟨zU, hzπ, hzUU⟩ ⟨z₀, hz₀_π, hS1_sub_V hz₀_1⟩
        exact ⟨z, Set.mem_iUnion.mpr ⟨π, hz_π⟩, hzUV⟩

lemma exists_sq_eq_of_notMem_nonnegRealRay {w : ℂ} (hw : w ∉ nonnegRealRay) :
    ∃ α : ℂ, 0 < -α.im ∧ α ^ 2 = w := by
  let a : ℝ := w.re
  let b : ℝ := w.im
  by_cases hb : b = 0
  · have ha_neg : a < 0 := by
      by_contra h_nn
      push Not at h_nn
      exact hw ⟨hb, h_nn⟩
    let v : ℝ := Real.sqrt (-a)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
    refine ⟨-Complex.I * (v : ℂ), ?_, ?_⟩
    · simp [hv_pos]
    · have hv_sq : v ^ 2 = -a := Real.sq_sqrt (by linarith)
      have hb_im : w.im = 0 := hb
      calc (-Complex.I * (v : ℂ)) ^ 2
          = Complex.I ^ 2 * ((v ^ 2 : ℝ) : ℂ) := by push_cast; ring
        _ = (a : ℂ) := by rw [Complex.I_sq, hv_sq]; push_cast; ring
        _ = w := Complex.ext (by simp [a]) (by simp [hb_im])
  · let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hb_sq : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have h_ra : a < r := by
      by_contra h_le
      push Not at h_le
      cases le_or_gt 0 a with
      | inl ha_nn => nlinarith
      | inr ha_lt => linarith
    let v : ℝ := Real.sqrt ((r - a) / 2)
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (by linarith)
    have hv_sq : v ^ 2 = (r - a) / 2 := Real.sq_sqrt (by linarith)
    let u : ℝ := -b / (2 * v)
    refine ⟨(u : ℂ) - Complex.I * (v : ℂ), ?_, ?_⟩
    · simp [hv_pos]
    · have hv_ne : 4 * v ^ 2 ≠ 0 := by positivity
      have h_mul : (u ^ 2 - v ^ 2) * (4 * v ^ 2) = a * (4 * v ^ 2) := by
        have hu2 : u ^ 2 * (4 * v ^ 2) = b ^ 2 := by
          dsimp [u]
          have hv0 : v ≠ 0 := hv_pos.ne'
          field_simp
          ring
        have h4v4 : v ^ 2 * (4 * v ^ 2) = (r - a) ^ 2 := by
          calc v ^ 2 * (4 * v ^ 2) = ((r - a) / 2) * (4 * ((r - a) / 2)) := by rw [hv_sq]
            _ = (r - a) ^ 2 := by ring
        have h4v2 : 4 * v ^ 2 = 2 * (r - a) := by linarith [hv_sq]
        rw [sub_mul, hu2, h4v4, h4v2]
        calc b ^ 2 - (r - a) ^ 2
            = (a ^ 2 + b ^ 2) - a ^ 2 - (r - a) ^ 2 := by ring
          _ = r ^ 2 - a ^ 2 - (r - a) ^ 2 := by rw [hr_sq]
          _ = a * (2 * (r - a)) := by ring
      have h_re_alg : u ^ 2 - v ^ 2 = a := mul_right_cancel₀ hv_ne h_mul
      have h_im_alg : -(2 * u * v) = b := by
        dsimp [u]
        have hv0 : v ≠ 0 := hv_pos.ne'
        field_simp
      have h_sq_c :
          ((u : ℂ) - Complex.I * (v : ℂ)) ^ 2 =
            ((u ^ 2 - v ^ 2 : ℝ) : ℂ) + Complex.I * ((-(2 * u * v) : ℝ) : ℂ) := by
        calc ((u : ℂ) - Complex.I * (v : ℂ)) ^ 2
            = ((u : ℂ) ^ 2 + Complex.I ^ 2 * (v : ℂ) ^ 2) +
                Complex.I * (-(2 * (u : ℂ) * (v : ℂ))) := by ring
          _ = ((u ^ 2 - v ^ 2 : ℝ) : ℂ) + Complex.I * ((-(2 * u * v) : ℝ) : ℂ) := by
              rw [Complex.I_sq]
              push_cast
              ring
      rw [h_sq_c, h_re_alg, h_im_alg]
      exact Complex.ext (by simp [a]) (by simp [b])

def givensToSpecialComplexLorentz {G : Matrix (Fin 4) (Fin 4) ℂ} (hG : IsGivens G) :
    SpecialSpecialComplexLorentzGroup :=
  let G_inv := Classical.choose (IsGivens_inv hG)
  let h_inv := Classical.choose_spec (IsGivens_inv hG)
  ⟨⟨G, G_inv, h_inv.2.2, h_inv.2.1⟩, ⟨IsGivens_preserves_metric hG, IsGivens_det hG⟩⟩

theorem mem_extended_tube_two_iff (z : Fin 2 → Fin 4 → ℂ) :
    z ∈ extended_tube_n 2 ↔ complexMinkowskiSq (z 0 - z 1) ∉ nonnegRealRay := by
  constructor
  · intro hz
    exact extended_tube_subset_pairwiseCutDomain 2 hz 0 1 (by decide)
  · intro hw
    obtain ⟨α, hα_im, hα_sq⟩ := exists_sq_eq_of_notMem_nonnegRealRay hw
    have hα_ne : α ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_im, neg_zero] at hα_im
      exact lt_irrefl 0 hα_im
    let v : Fin 4 → ℂ := α⁻¹ • (z 0 - z 1)
    have hv_sq : complexMinkowskiSq v = 1 := by
      dsimp [v]
      rw [complexMinkowskiSq_smul, ← hα_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hα_ne)]
    have hv_eq : v 0 ^ 2 - (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) = 1 := by
      have hex := complexMinkowskiSq_explicit v
      rw [hv_sq] at hex
      linear_combination -hex
    obtain ⟨G, hG, hGv⟩ := reduce_to_e0 v hv_eq
    let Λ : SpecialSpecialComplexLorentzGroup := givensToSpecialComplexLorentz hG
    let w : Fin 2 → Fin 4 → ℂ := Λ • z
    have hw_diff : w 0 - w 1 = ![α, 0, 0, 0] := by
      have h_sub : w 0 - w 1 = Λ • (z 0 - z 1) := complexLorentz_smul_sub Λ (z 0) (z 1)
      have h_scale : Λ • (z 0 - z 1) = α • (G *ᵥ v) := by
        change Λ.val.val *ᵥ (z 0 - z 1) = α • (G *ᵥ (α⁻¹ • (z 0 - z 1)))
        dsimp [Λ, givensToSpecialComplexLorentz]
        rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hα_ne, one_smul]
      rw [h_sub, h_scale, hGv]
      ext k
      fin_cases k <;> simp
    have hw_fwd : w ∈ forward_tube_n 2 := by
      intro i hi
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      have h_congr : w (0 : Fin 2) - w ⟨(0 : Fin 2).val + 1, hi⟩ = ![α, 0, 0, 0] := hw_diff
      rw [h_congr]
      refine ⟨by simp [hα_im], ?_⟩
      rw [minkowskiInner_explicit]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.zero_im, neg_zero]
      nlinarith [sq_pos_of_pos hα_im]
    refine Set.mem_iUnion.mpr ⟨Λ⁻¹, w, hw_fwd, ?_⟩
    exact inv_smul_smul Λ z

theorem extended_tube_two_eq_pairwiseCutDomain :
    extended_tube_n 2 = pairwiseCutDomain 2 := by
  ext z
  constructor
  · exact fun hz => extended_tube_subset_pairwiseCutDomain 2 hz
  · intro hz
    exact (mem_extended_tube_two_iff z).mpr (hz 0 1 (by decide))

theorem permutedExtendedTube_two_eq_pairwiseCutDomain :
    permutedExtendedTube 2 = pairwiseCutDomain 2 :=
  Set.Subset.antisymm
    (permutedExtendedTube_subset_pairwiseCutDomain 2)
    (extended_tube_two_eq_pairwiseCutDomain.symm.subset.trans
      (extended_tube_subset_permutedExtendedTube 2))

theorem permutedExtendedTube_two_eq_extended_tube_two :
    permutedExtendedTube 2 = extended_tube_n 2 :=
  permutedExtendedTube_two_eq_pairwiseCutDomain.trans extended_tube_two_eq_pairwiseCutDomain.symm

theorem mem_permutedExtendedTube_two_iff (z : Fin 2 → Fin 4 → ℂ) :
    z ∈ permutedExtendedTube 2 ↔ complexMinkowskiSq (z 0 - z 1) ∉ nonnegRealRay := by
  rw [permutedExtendedTube_two_eq_extended_tube_two]
  exact mem_extended_tube_two_iff z

theorem permutedExtendedTube_two_witnesses :
    coeReal 2 ![![(0 : ℝ), 1, 0, 0], ![0, 0, 0, 0]] ∈ permutedExtendedTube 2 ∧
    coeReal 2 ![![(1 : ℝ), 0, 0, 0], ![0, 0, 0, 0]] ∉ permutedExtendedTube 2 ∧
    coeReal 2 ![![(1 : ℝ), 1, 0, 0], ![0, 0, 0, 0]] ∉ permutedExtendedTube 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_permutedExtendedTube_two_iff]
    have h_diff :
        coeReal 2 ![![(0 : ℝ), 1, 0, 0], ![0, 0, 0, 0]] 0 -
          coeReal 2 ![![(0 : ℝ), 1, 0, 0], ![0, 0, 0, 0]] 1 =
          fun k => (![(0 : ℝ), 1, 0, 0] k : ℂ) := by
      ext k
      fin_cases k <;> simp [coeReal]
    rw [h_diff, complexMinkowskiSq_coeReal]
    rintro ⟨_, hre⟩
    have hm : minkowskiInner ![0, 1, 0, 0] ![0, 1, 0, 0] = (-1 : ℝ) := by
      rw [minkowskiInner_explicit]
      simp
    rw [Complex.ofReal_re, hm] at hre
    linarith
  · rw [mem_permutedExtendedTube_two_iff, not_not]
    have h_diff :
        coeReal 2 ![![(1 : ℝ), 0, 0, 0], ![0, 0, 0, 0]] 0 -
          coeReal 2 ![![(1 : ℝ), 0, 0, 0], ![0, 0, 0, 0]] 1 =
          fun k => (![(1 : ℝ), 0, 0, 0] k : ℂ) := by
      ext k
      fin_cases k <;> simp [coeReal]
    rw [h_diff, complexMinkowskiSq_coeReal]
    have hm : minkowskiInner ![1, 0, 0, 0] ![1, 0, 0, 0] = (1 : ℝ) := by
      rw [minkowskiInner_explicit]
      simp
    rw [hm]
    exact ⟨by simp, by norm_num⟩
  · rw [mem_permutedExtendedTube_two_iff, not_not]
    have h_diff :
        coeReal 2 ![![(1 : ℝ), 1, 0, 0], ![0, 0, 0, 0]] 0 -
          coeReal 2 ![![(1 : ℝ), 1, 0, 0], ![0, 0, 0, 0]] 1 =
          fun k => (![(1 : ℝ), 1, 0, 0] k : ℂ) := by
      ext k
      fin_cases k <;> simp [coeReal]
    rw [h_diff, complexMinkowskiSq_coeReal]
    have hm : minkowskiInner ![1, 1, 0, 0] ![1, 1, 0, 0] = (0 : ℝ) := by
      rw [minkowskiInner_explicit]
      simp
    rw [hm]
    exact ⟨by simp, by norm_num⟩

lemma differentiableOn_eqOn_zero_of_convex {n : ℕ} {S W : Set (Fin n → Fin 4 → ℂ)}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    {g : (Fin n → Fin 4 → ℂ) → ℂ} (hg : DifferentiableOn ℂ g S)
    (hW_open : IsOpen W) (hWS : W ⊆ S) (hW_ne : W.Nonempty)
    (hgW : Set.EqOn g 0 W) : Set.EqOn g 0 S := by
  obtain ⟨w, hw⟩ := hW_ne
  intro p hp
  let φ : ℂ → Fin n → Fin 4 → ℂ := fun t => w + t • (p - w)
  have hφ_diff : Differentiable ℂ φ :=
    (differentiable_const w).add (differentiable_id.smul_const (p - w))
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hφ0 : φ 0 = w := by simp [φ]
  have hφ1 : φ 1 = p := by simp [φ]
  let T : Set ℂ := φ ⁻¹' S
  have hT_open : IsOpen T := hS_open.preimage hφ_cont
  have hT_conv : Convex ℝ T := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    have h_aff : φ (a • t₁ + b • t₂) = a • φ t₁ + b • φ t₂ := by
      ext i μ
      simp only [φ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul, smul_eq_mul]
      calc w i μ + ((a : ℂ) * t₁ + (b : ℂ) * t₂) * (p i μ - w i μ)
          = 1 * w i μ + ((a : ℂ) * t₁ + (b : ℂ) * t₂) * (p i μ - w i μ) := by ring
        _ = ((a : ℂ) + (b : ℂ)) * w i μ +
              ((a : ℂ) * t₁ + (b : ℂ) * t₂) * (p i μ - w i μ) := by rw [habC]
        _ = (a : ℂ) * (w i μ + t₁ * (p i μ - w i μ)) +
              (b : ℂ) * (w i μ + t₂ * (p i μ - w i μ)) := by ring
    change φ (a • t₁ + b • t₂) ∈ S
    rw [h_aff]
    exact hS_conv ht₁ ht₂ ha hb hab
  have h_an : AnalyticOnNhd ℂ (g ∘ φ) T :=
    (hg.comp hφ_diff.differentiableOn (fun _ ht => ht)).analyticOnNhd hT_open
  have h0T : (0 : ℂ) ∈ T := by
    change φ 0 ∈ S
    rw [hφ0]
    exact hWS hw
  have h1T : (1 : ℂ) ∈ T := by
    change φ 1 ∈ S
    rw [hφ1]
    exact hp
  have h_ev : (g ∘ φ) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hWn : W ∈ 𝓝 (φ 0) := by
      rw [hφ0]
      exact hW_open.mem_nhds hw
    filter_upwards [hφ_cont.continuousAt.preimage_mem_nhds hWn] with t ht
    exact hgW ht
  have h_zero := h_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hT_conv.isPreconnected h0T h_ev
  simpa [Function.comp, hφ1] using h_zero h1T

lemma differentiableOn_eqOn_zero_of_isPreconnected {n : ℕ}
    {Ω W : Set (Fin n → Fin 4 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    {g : (Fin n → Fin 4 → ℂ) → ℂ} (hg : DifferentiableOn ℂ g Ω)
    (hW_open : IsOpen W) (hW_sub : W ⊆ Ω) (hW_ne : W.Nonempty)
    (hgW : Set.EqOn g 0 W) : Set.EqOn g 0 Ω := by
  let U : Set (Fin n → Fin 4 → ℂ) :=
    { z | ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ Ω ∧ Set.EqOn g 0 (Metric.ball z r) }
  let V : Set (Fin n → Fin 4 → ℂ) :=
    { z ∈ Ω | z ∉ U }
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro z ⟨r, hr, hsub, hzero⟩
    refine ⟨r, hr, fun y hy => ?_⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hy
    exact ⟨δ, hδ_pos, hδ_sub.trans hsub, hzero.mono hδ_sub⟩
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzΩ, hzU⟩
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open z hzΩ
    refine ⟨r, hr, fun y hy => ⟨hr_sub hy, fun hyU => ?_⟩⟩
    obtain ⟨δ, hδ_pos, _, hy_zero⟩ := hyU
    let B : Set (Fin n → Fin 4 → ℂ) := Metric.ball z r ∩ Metric.ball y δ
    have hB_open : IsOpen B := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hB_ne : B.Nonempty := ⟨y, hy, Metric.mem_ball_self hδ_pos⟩
    have h_ball_zero : Set.EqOn g 0 (Metric.ball z r) :=
      differentiableOn_eqOn_zero_of_convex Metric.isOpen_ball (convex_ball z r)
        (hg.mono hr_sub) hB_open Set.inter_subset_left hB_ne
        (hy_zero.mono Set.inter_subset_right)
    exact hzU ⟨r, hr, hr_sub, h_ball_zero⟩
  have hUV_disj : Disjoint U V := Set.disjoint_left.mpr fun _ hzU hzV => hzV.2 hzU
  have hΩ_sub : Ω ⊆ U ∪ V := fun z hzΩ =>
    (Classical.em (z ∈ U)).elim Or.inl fun hzU => Or.inr ⟨hzΩ, hzU⟩
  have hΩU_ne : (Ω ∩ U).Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hW_ne
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hW_open w₀ hw₀
    refine ⟨w₀, hW_sub hw₀, r₀, hr₀, hr₀_sub.trans hW_sub, hgW.mono hr₀_sub⟩
  have hΩ_U : Ω ⊆ U :=
    hΩ_pre.subset_left_of_subset_union hU_open hV_open hUV_disj hΩ_sub hΩU_ne
  intro z hz
  obtain ⟨r, hr, _, hzero⟩ := hΩ_U hz
  exact hzero (Metric.mem_ball_self hr)

theorem differentiableOn_eqOn_of_isPreconnected {n : ℕ}
    {Ω W : Set (Fin n → Fin 4 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    {f₁ f₂ : (Fin n → Fin 4 → ℂ) → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ Ω) (hf₂ : DifferentiableOn ℂ f₂ Ω)
    (hW_open : IsOpen W) (hW_sub : W ⊆ Ω) (hW_ne : W.Nonempty)
    (hfW : Set.EqOn f₁ f₂ W) : Set.EqOn f₁ f₂ Ω := by
  have h_zero : Set.EqOn (fun z => f₁ z - f₂ z) 0 Ω := by
    refine differentiableOn_eqOn_zero_of_isPreconnected hΩ_open hΩ_pre (hf₁.sub hf₂)
      hW_open hW_sub hW_ne ?_
    intro z hz
    simp [hfW hz]
  intro z hz
  exact sub_eq_zero.mp (h_zero hz)

def IsHolomorphicExtensionDomain {n : ℕ} (D Ω : Set (Fin n → Fin 4 → ℂ)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ D ⊆ Ω ∧
    ∀ f : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ f D →
      ∃ F : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F Ω ∧ Set.EqOn F f D

def IsAnalyticExtensionDomain {n : ℕ} (D Ω : Set (Fin n → Fin 4 → ℂ)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ D ⊆ Ω ∧
    ∀ f : (Fin n → Fin 4 → ℂ) → ℂ, AnalyticOnNhd ℂ f D →
      ∃ F : (Fin n → Fin 4 → ℂ) → ℂ, AnalyticOnNhd ℂ F Ω ∧ Set.EqOn F f D

def IsDomainOfHolomorphy {n : ℕ} (D : Set (Fin n → Fin 4 → ℂ)) : Prop :=
  IsOpen D ∧ IsConnected D ∧ ∀ Ω : Set (Fin n → Fin 4 → ℂ),
    IsHolomorphicExtensionDomain D Ω → Ω = D

lemma isHolomorphicExtensionDomain_self {n : ℕ} {D : Set (Fin n → Fin 4 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) :
    IsHolomorphicExtensionDomain D D :=
  ⟨hD_open, hD_conn, Set.Subset.rfl, fun f hf => ⟨f, hf, fun _ _ => rfl⟩⟩

lemma isAnalyticExtensionDomain_self {n : ℕ} {D : Set (Fin n → Fin 4 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) :
    IsAnalyticExtensionDomain D D :=
  ⟨hD_open, hD_conn, Set.Subset.rfl, fun f hf => ⟨f, hf, fun _ _ => rfl⟩⟩

theorem holomorphicExtension_unique {n : ℕ} {D Ω : Set (Fin n → Fin 4 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_pre : IsPreconnected Ω)
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) (hD_sub : D ⊆ Ω)
    {f F₁ F₂ : (Fin n → Fin 4 → ℂ) → ℂ}
    (hF₁ : DifferentiableOn ℂ F₁ Ω) (hF₂ : DifferentiableOn ℂ F₂ Ω)
    (h₁ : Set.EqOn F₁ f D) (h₂ : Set.EqOn F₂ f D) :
    Set.EqOn F₁ F₂ Ω :=
  differentiableOn_eqOn_of_isPreconnected hΩ_open hΩ_pre hF₁ hF₂ hD_open hD_sub hD_ne
    fun _ hz => (h₁ hz).trans (h₂ hz).symm

theorem isHolomorphicExtensionDomain_trans {n : ℕ} {D Ω₁ Ω₂ : Set (Fin n → Fin 4 → ℂ)}
    (h₁ : IsHolomorphicExtensionDomain D Ω₁)
    (h₂ : IsHolomorphicExtensionDomain Ω₁ Ω₂) :
    IsHolomorphicExtensionDomain D Ω₂ := by
  refine ⟨h₂.1, h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, ?_⟩
  intro f hf
  obtain ⟨F₁, hF₁_diff, hF₁_eq⟩ := h₁.2.2.2 f hf
  obtain ⟨F₂, hF₂_diff, hF₂_eq⟩ := h₂.2.2.2 F₁ hF₁_diff
  exact ⟨F₂, hF₂_diff, fun z hz => (hF₂_eq (h₁.2.2.1 hz)).trans (hF₁_eq hz)⟩

def pairwiseCutPoly (n : ℕ) (i j : Fin n) (c : ℝ) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  complexMinkowskiSq (z i - z j) - (c : ℂ)

def pairwiseCutBarrier (n : ℕ) (i j : Fin n) (c : ℝ) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  (pairwiseCutPoly n i j c z)⁻¹

lemma differentiable_pairwiseCutPoly (n : ℕ) (i j : Fin n) (c : ℝ) :
    Differentiable ℂ (pairwiseCutPoly n i j c) :=
  (differentiable_complexMinkowskiSq.comp
    ((differentiable_apply i).sub (differentiable_apply j))).sub (differentiable_const (c : ℂ))

lemma analyticOnNhd_pairwiseCutPoly (n : ℕ) (i j : Fin n) (c : ℝ) :
    AnalyticOnNhd ℂ (pairwiseCutPoly n i j c) Set.univ := by
  let coord (μ : Fin 4) : (Fin n → Fin 4 → ℂ) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (ι := Fin n) (φ := fun _ => Fin 4 → ℂ) i)) -
    ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (ι := Fin n) (φ := fun _ => Fin 4 → ℂ) j))
  have h_eq : pairwiseCutPoly n i j c =
      (((fun z => (coord 0 z) ^ 2) - (fun z => (coord 1 z) ^ 2)) -
        (fun z => (coord 2 z) ^ 2)) - (fun z => (coord 3 z) ^ 2) -
        (fun _ => (c : ℂ)) := by
    ext z
    dsimp [pairwiseCutPoly, coord]
    rw [complexMinkowskiSq_explicit]
    rfl
  rw [h_eq]
  exact ((((((coord 0).analyticOnNhd Set.univ).pow 2).sub
    (((coord 1).analyticOnNhd Set.univ).pow 2)).sub
    (((coord 2).analyticOnNhd Set.univ).pow 2)).sub
    (((coord 3).analyticOnNhd Set.univ).pow 2)).sub analyticOnNhd_const

lemma pairwiseCutPoly_ne_zero_of_mem_pairwiseCutDomain {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {c : ℝ} (hc : 0 ≤ c) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain n) :
    pairwiseCutPoly n i j c z ≠ 0 := by
  intro h0
  have hsq : complexMinkowskiSq (z i - z j) = (c : ℂ) := sub_eq_zero.mp h0
  have hray : complexMinkowskiSq (z i - z j) ∈ nonnegRealRay := by
    rw [hsq]
    exact ⟨Complex.ofReal_im c, by simpa using hc⟩
  exact hz i j hij hray

theorem differentiableOn_pairwiseCutBarrier (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    {c : ℝ} (hc : 0 ≤ c) :
    DifferentiableOn ℂ (pairwiseCutBarrier n i j c) (pairwiseCutDomain n) :=
  (differentiable_pairwiseCutPoly n i j c).differentiableOn.inv fun _ hz =>
    pairwiseCutPoly_ne_zero_of_mem_pairwiseCutDomain hij hc hz

theorem analyticOnNhd_pairwiseCutBarrier (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    {c : ℝ} (hc : 0 ≤ c) :
    AnalyticOnNhd ℂ (pairwiseCutBarrier n i j c) (pairwiseCutDomain n) :=
  ((analyticOnNhd_pairwiseCutPoly n i j c).mono (Set.subset_univ _)).inv fun _ hz =>
    pairwiseCutPoly_ne_zero_of_mem_pairwiseCutDomain hij hc hz

theorem differentiableOn_pairwiseCutBarrier_permutedExtendedTube (n : ℕ) {i j : Fin n}
    (hij : i ≠ j) {c : ℝ} (hc : 0 ≤ c) :
    DifferentiableOn ℂ (pairwiseCutBarrier n i j c) (permutedExtendedTube n) :=
  (differentiableOn_pairwiseCutBarrier n hij hc).mono
    (permutedExtendedTube_subset_pairwiseCutDomain n)

theorem analyticOnNhd_pairwiseCutBarrier_permutedExtendedTube (n : ℕ) {i j : Fin n}
    (hij : i ≠ j) {c : ℝ} (hc : 0 ≤ c) :
    AnalyticOnNhd ℂ (pairwiseCutBarrier n i j c) (permutedExtendedTube n) :=
  (analyticOnNhd_pairwiseCutBarrier n hij hc).mono (permutedExtendedTube_subset_pairwiseCutDomain n)

theorem no_differentiableOn_extension_pairwiseCutBarrier {n : ℕ}
    {Ω : Set (Fin n → Fin 4 → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hU_sub : permutedExtendedTube n ⊆ Ω)
    {i j : Fin n} (hij : i ≠ j) {c : ℝ} (hc : 0 ≤ c)
    {zStar : Fin n → Fin 4 → ℂ} (hzStar : zStar ∈ Ω)
    (h_hit : complexMinkowskiSq (zStar i - zStar j) = (c : ℂ)) :
    ¬ ∃ F : (Fin n → Fin 4 → ℂ) → ℂ,
      DifferentiableOn ℂ F Ω ∧
        Set.EqOn F (pairwiseCutBarrier n i j c) (permutedExtendedTube n) := by
  rintro ⟨F, hF_diff, hF_eq⟩
  let G : (Fin n → Fin 4 → ℂ) → ℂ := fun z => pairwiseCutPoly n i j c z * F z - 1
  have hG_diff : DifferentiableOn ℂ G Ω :=
    ((differentiable_pairwiseCutPoly n i j c).differentiableOn.mul hF_diff).sub
      (differentiableOn_const 1)
  have hG_U : Set.EqOn G 0 (permutedExtendedTube n) := by
    intro z hz
    have hz_cut : z ∈ pairwiseCutDomain n := permutedExtendedTube_subset_pairwiseCutDomain n hz
    have hne : pairwiseCutPoly n i j c z ≠ 0 :=
      pairwiseCutPoly_ne_zero_of_mem_pairwiseCutDomain hij hc hz_cut
    dsimp [G]
    rw [hF_eq hz]
    change pairwiseCutPoly n i j c z * (pairwiseCutPoly n i j c z)⁻¹ - 1 = 0
    rw [mul_inv_cancel₀ hne, sub_self]
  have hG_zero : Set.EqOn G 0 Ω :=
    differentiableOn_eqOn_zero_of_isPreconnected hΩ_open hΩ_conn.isPreconnected hG_diff
      (isOpen_permutedExtendedTube n) hU_sub (isConnected_permutedExtendedTube n).nonempty hG_U
  have hG_star : G zStar = 0 := hG_zero hzStar
  have h_poly_star : pairwiseCutPoly n i j c zStar = 0 := sub_eq_zero.mpr h_hit
  dsimp [G] at hG_star
  rw [h_poly_star, zero_mul, zero_sub] at hG_star
  exact one_ne_zero (neg_eq_zero.mp hG_star)

theorem holomorphicExtension_subset_pairwiseCutDomain_of_permutedExtendedTube_subset (n : ℕ)
    {D Ω : Set (Fin n → Fin 4 → ℂ)}
    (hUD : permutedExtendedTube n ⊆ D) (hD_cut : D ⊆ pairwiseCutDomain n)
    (hΩ : IsHolomorphicExtensionDomain D Ω) :
    Ω ⊆ pairwiseCutDomain n := by
  intro zStar hzStar
  by_contra hz_not
  dsimp [pairwiseCutDomain] at hz_not
  push Not at hz_not
  obtain ⟨i, j, hij, him, hre⟩ := hz_not
  let c : ℝ := (complexMinkowskiSq (zStar i - zStar j)).re
  have h_hit : complexMinkowskiSq (zStar i - zStar j) = (c : ℂ) :=
    Complex.ext rfl (by simpa using him)
  have h_diff_D : DifferentiableOn ℂ (pairwiseCutBarrier n i j c) D :=
    (differentiableOn_pairwiseCutBarrier n hij hre).mono hD_cut
  obtain ⟨F, hF_diff, hF_eq⟩ := hΩ.2.2.2 (pairwiseCutBarrier n i j c) h_diff_D
  exact no_differentiableOn_extension_pairwiseCutBarrier hΩ.1 hΩ.2.1 (hUD.trans hΩ.2.2.1)
    hij hre hzStar h_hit ⟨F, hF_diff, hF_eq.mono hUD⟩

theorem holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain (n : ℕ)
    {Ω : Set (Fin n → Fin 4 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω) :
    Ω ⊆ pairwiseCutDomain n :=
  holomorphicExtension_subset_pairwiseCutDomain_of_permutedExtendedTube_subset n
    Set.Subset.rfl (permutedExtendedTube_subset_pairwiseCutDomain n) hΩ

theorem analyticExtension_permutedExtendedTube_subset_pairwiseCutDomain (n : ℕ)
    {Ω : Set (Fin n → Fin 4 → ℂ)}
    (hΩ : IsAnalyticExtensionDomain (permutedExtendedTube n) Ω) :
    Ω ⊆ pairwiseCutDomain n := by
  intro zStar hzStar
  by_contra hz_not
  dsimp [pairwiseCutDomain] at hz_not
  push Not at hz_not
  obtain ⟨i, j, hij, him, hre⟩ := hz_not
  let c : ℝ := (complexMinkowskiSq (zStar i - zStar j)).re
  have h_hit : complexMinkowskiSq (zStar i - zStar j) = (c : ℂ) :=
    Complex.ext rfl (by simpa using him)
  have h_an_U : AnalyticOnNhd ℂ (pairwiseCutBarrier n i j c) (permutedExtendedTube n) :=
    analyticOnNhd_pairwiseCutBarrier_permutedExtendedTube n hij hre
  obtain ⟨F, hF_an, hF_eq⟩ := hΩ.2.2.2 (pairwiseCutBarrier n i j c) h_an_U
  exact no_differentiableOn_extension_pairwiseCutBarrier hΩ.1 hΩ.2.1 hΩ.2.2.1
    hij hre hzStar h_hit ⟨F, hF_an.differentiableOn, hF_eq⟩

theorem isHolomorphicExtensionDomain_permutedExtendedTube_two_iff
    (Ω : Set (Fin 2 → Fin 4 → ℂ)) :
    IsHolomorphicExtensionDomain (permutedExtendedTube 2) Ω ↔
      Ω = permutedExtendedTube 2 := by
  constructor
  · intro hΩ
    have h_sub : Ω ⊆ permutedExtendedTube 2 := by
      rw [permutedExtendedTube_two_eq_pairwiseCutDomain]
      exact holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain 2 hΩ
    exact Set.Subset.antisymm h_sub hΩ.2.2.1
  · rintro rfl
    exact isHolomorphicExtensionDomain_self (isOpen_permutedExtendedTube 2)
      (isConnected_permutedExtendedTube 2)

theorem isAnalyticExtensionDomain_permutedExtendedTube_two_iff
    (Ω : Set (Fin 2 → Fin 4 → ℂ)) :
    IsAnalyticExtensionDomain (permutedExtendedTube 2) Ω ↔
      Ω = permutedExtendedTube 2 := by
  constructor
  · intro hΩ
    have h_sub : Ω ⊆ permutedExtendedTube 2 := by
      rw [permutedExtendedTube_two_eq_pairwiseCutDomain]
      exact analyticExtension_permutedExtendedTube_subset_pairwiseCutDomain 2 hΩ
    exact Set.Subset.antisymm h_sub hΩ.2.2.1
  · rintro rfl
    exact isAnalyticExtensionDomain_self (isOpen_permutedExtendedTube 2)
      (isConnected_permutedExtendedTube 2)

theorem isDomainOfHolomorphy_permutedExtendedTube_two :
    IsDomainOfHolomorphy (permutedExtendedTube 2) :=
  ⟨isOpen_permutedExtendedTube 2, isConnected_permutedExtendedTube 2,
    fun Ω hΩ => (isHolomorphicExtensionDomain_permutedExtendedTube_two_iff Ω).mp hΩ⟩

theorem isDomainOfHolomorphy_extended_tube_two :
    IsDomainOfHolomorphy (extended_tube_n 2) := by
  rw [← permutedExtendedTube_two_eq_extended_tube_two]
  exact isDomainOfHolomorphy_permutedExtendedTube_two

theorem permutedExtendedTube_two_barrier_witness :
    DifferentiableOn ℂ (pairwiseCutBarrier 2 0 1 1) (permutedExtendedTube 2) ∧
    AnalyticOnNhd ℂ (pairwiseCutBarrier 2 0 1 1) (permutedExtendedTube 2) ∧
    (¬ ∃ F : (Fin 2 → Fin 4 → ℂ) → ℂ,
      DifferentiableOn ℂ F Set.univ ∧
        Set.EqOn F (pairwiseCutBarrier 2 0 1 1) (permutedExtendedTube 2)) ∧
    ¬ IsHolomorphicExtensionDomain (permutedExtendedTube 2) Set.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact differentiableOn_pairwiseCutBarrier_permutedExtendedTube 2 (by decide) zero_le_one
  · exact analyticOnNhd_pairwiseCutBarrier_permutedExtendedTube 2 (by decide) zero_le_one
  · let zStar : Fin 2 → Fin 4 → ℂ := coeReal 2 ![![(1 : ℝ), 0, 0, 0], ![0, 0, 0, 0]]
    have h_hit : complexMinkowskiSq (zStar 0 - zStar 1) = (1 : ℝ) := by
      have h_diff : zStar 0 - zStar 1 = fun k => (![(1 : ℝ), 0, 0, 0] k : ℂ) := by
        ext k
        fin_cases k <;> simp [zStar, coeReal]
      rw [h_diff, complexMinkowskiSq_coeReal]
      have hm : minkowskiInner ![1, 0, 0, 0] ![1, 0, 0, 0] = (1 : ℝ) := by
        rw [minkowskiInner_explicit]
        simp
      rw [hm]
    exact no_differentiableOn_extension_pairwiseCutBarrier isOpen_univ isConnected_univ
      (Set.subset_univ _) (by decide) zero_le_one (Set.mem_univ zStar) h_hit
  · intro h_ext
    have h_eq := (isHolomorphicExtensionDomain_permutedExtendedTube_two_iff Set.univ).mp h_ext
    have h_mem : coeReal 2 ![![(1 : ℝ), 0, 0, 0], ![0, 0, 0, 0]] ∈ permutedExtendedTube 2 := by
      rw [← h_eq]
      exact Set.mem_univ _
    exact permutedExtendedTube_two_witnesses.2.1 h_mem

lemma extended_tube_lorentz_invariant (n : ℕ) (Λ : SpecialSpecialComplexLorentzGroup)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ extended_tube_n n) :
    (Λ • z) ∈ extended_tube_n n := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ', w, hw, h_eq⟩
  refine Set.mem_iUnion.mpr ⟨Λ * Λ', w, hw, ?_⟩
  refine funext fun i => ?_
  have hi : Λ'.val.val *ᵥ w i = z i := congrFun h_eq i
  have hmul : (Λ * Λ').val.val = Λ.val.val * Λ'.val.val := rfl
  change (Λ * Λ').val.val *ᵥ w i = Λ.val.val *ᵥ z i
  rw [hmul, ← Matrix.mulVec_mulVec, hi]

lemma forward_tube_subset_permutedExtendedTube (n : ℕ) :
    forward_tube_n n ⊆ permutedExtendedTube n :=
  (forward_tube_subset_extended_tube_n n).trans (extended_tube_subset_permutedExtendedTube n)

def permCoordCLM {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℂ) (ι := Fin n) (φ := fun _ => Fin 4 → ℂ) (σ i)

@[simp]
lemma permCoordCLM_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → Fin 4 → ℂ) :
    permCoordCLM σ z = z ∘ σ :=
  rfl

def ExtendedTubePermLocalityAt {ι : Type*} (n : ℕ) (η : ℂ)
    (H_ext : ∀ m : ℕ, (Fin m → ι) → (Fin m → Fin 4 → ℂ) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ),
    z ∈ extended_tube_n n → (z ∘ π) ∈ extended_tube_n n →
    H_ext n (α ∘ π) (z ∘ π) = η ^ permInversions π * H_ext n α z

lemma extendedTubePermLocality_iff_forall {ι : Type*} (η : ℂ)
    (H_ext : ∀ m : ℕ, (Fin m → ι) → (Fin m → Fin 4 → ℂ) → ℂ) :
    ExtendedTubePermLocality η H_ext ↔ ∀ n : ℕ, ExtendedTubePermLocalityAt n η H_ext :=
  ⟨fun h n π α z hz hzπ => h n π α z hz hzπ, fun h n π α z hz hzπ => h n π α z hz hzπ⟩

open Classical in
noncomputable def wightmanPermutedTubeExt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (η : ℂ) (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  if hz : ∃ π : Equiv.Perm (Fin n), (z ∘ π) ∈ extended_tube_n n then
    let π := Classical.choose hz
    η ^ permInversions π * spinor_H_ext R W E n (α ∘ π) (z ∘ π)
  else 0

theorem wightmanPermutedTubeExt_eq_of_perm_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) {n : ℕ}
    (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E))
    (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (σ : Equiv.Perm (Fin n))
    (hσ : (z ∘ σ) ∈ extended_tube_n n) :
    wightmanPermutedTubeExt R W η E n α z =
      η ^ permInversions σ * spinor_H_ext R W E n (α ∘ σ) (z ∘ σ) := by
  have hz : ∃ π : Equiv.Perm (Fin n), (z ∘ π) ∈ extended_tube_n n := ⟨σ, hσ⟩
  simp only [wightmanPermutedTubeExt, dite_eq_left hz]
  let π := Classical.choose hz
  have hπ : (z ∘ π) ∈ extended_tube_n n := Classical.choose_spec hz
  change η ^ permInversions π * spinor_H_ext R W E n (α ∘ π) (z ∘ π) = _
  have h_z_comp : (z ∘ π) ∘ (π⁻¹ * σ) = z ∘ σ := by
    ext i μ
    change z (π (π⁻¹ (σ i))) μ = z (σ i) μ
    simp
  have h_a_comp : (α ∘ π) ∘ (π⁻¹ * σ) = α ∘ σ := by
    ext i
    change α (π (π⁻¹ (σ i))) = α (σ i)
    simp
  have h_loc := hperm (π⁻¹ * σ) (α ∘ π) (z ∘ π) hπ (by rwa [h_z_comp])
  rw [h_a_comp, h_z_comp] at h_loc
  rw [h_loc, ← mul_assoc, eta_pow_permInversions_mul hη π⁻¹ σ, eta_pow_permInversions_inv hη π]
  have h_sq : η ^ permInversions σ * η ^ permInversions σ = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, eta_sq_eq_one hη, one_pow]
  symm
  calc (η ^ permInversions σ * (η ^ permInversions π * η ^ permInversions σ)) *
        spinor_H_ext R W E n (α ∘ π) (z ∘ π)
      = ((η ^ permInversions σ * η ^ permInversions σ) * η ^ permInversions π) *
        spinor_H_ext R W E n (α ∘ π) (z ∘ π) := by ring
    _ = η ^ permInversions π * spinor_H_ext R W E n (α ∘ π) (z ∘ π) := by
      rw [h_sq, one_mul]

theorem wightmanPermutedTubeExt_eq_spinor_H_ext_on_extended_tube
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) {n : ℕ}
    (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E))
    (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ extended_tube_n n) :
    wightmanPermutedTubeExt R W η E n α z = spinor_H_ext R W E n α z := by
  have h_eq := wightmanPermutedTubeExt_eq_of_perm_mem R W hη E hperm α z 1
    (by simpa using hz)
  simpa [permInversions_one] using h_eq

theorem wightmanPermutedTubeExt_eq_on_forward_tube
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) {n : ℕ}
    (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E))
    (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    wightmanPermutedTubeExt R W η E n α z = E.H n α z := by
  rw [wightmanPermutedTubeExt_eq_spinor_H_ext_on_extended_tube R W hη E hperm α
    (forward_tube_subset_extended_tube_n n hz)]
  exact spinor_H_ext_eq_on_forward_tube R W E h_cov n α hz

theorem wightmanPermutedTubeExt_eq_zero_of_notMem
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (η : ℂ) (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∉ permutedExtendedTube n) :
    wightmanPermutedTubeExt R W η E n α z = 0 := by
  have hnot : ¬ ∃ π : Equiv.Perm (Fin n), (z ∘ π) ∈ extended_tube_n n := fun h =>
    hz (Set.mem_iUnion.mpr h)
  simp [wightmanPermutedTubeExt, dite_eq_right hnot]

theorem analyticOnNhd_wightmanPermutedTubeExt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) {n : ℕ}
    (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E))
    (α : Fin n → ι) :
    AnalyticOnNhd ℂ (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) := by
  intro z hz
  rcases Set.mem_iUnion.mp hz with ⟨σ, hσ⟩
  let L : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) := permCoordCLM σ
  let F : (Fin n → Fin 4 → ℂ) → ℂ :=
    fun w => η ^ permInversions σ * spinor_H_ext R W E n (α ∘ σ) (L w)
  have hF_an : AnalyticAt ℂ F z := by
    have h_ext_an : AnalyticAt ℂ (spinor_H_ext R W E n (α ∘ σ)) (L z) :=
      spinor_H_ext_analyticOnNhd R W E h_cov n (α ∘ σ) (L z) hσ
    exact analyticAt_const.mul (h_ext_an.comp (L.analyticAt z))
  have h_open_inv : L ⁻¹' (extended_tube_n n) ∈ 𝓝 z :=
    L.continuous.tendsto z ((extended_tube_is_open n).mem_nhds hσ)
  have h_eq_near : F =ᶠ[𝓝 z] wightmanPermutedTubeExt R W η E n α := by
    filter_upwards [h_open_inv] with w hw
    exact (wightmanPermutedTubeExt_eq_of_perm_mem R W hη E hperm α w σ hw).symm
  exact hF_an.congr h_eq_near

theorem differentiableOn_wightmanPermutedTubeExt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) {n : ℕ}
    (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E))
    (α : Fin n → ι) :
    DifferentiableOn ℂ (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) :=
  (analyticOnNhd_wightmanPermutedTubeExt R W hη E h_cov hperm α).differentiableOn

theorem wightmanPermutedTubeExt_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) {n : ℕ}
    (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E))
    (π : Equiv.Perm (Fin n)) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ permutedExtendedTube n) :
    wightmanPermutedTubeExt R W η E n (α ∘ π) (z ∘ π) =
      η ^ permInversions π * wightmanPermutedTubeExt R W η E n α z := by
  rcases Set.mem_iUnion.mp hz with ⟨σ, hσ⟩
  have h_z_comp : (z ∘ π) ∘ (π⁻¹ * σ) = z ∘ σ := by
    ext i μ
    change z (π (π⁻¹ (σ i))) μ = z (σ i) μ
    simp
  have h_a_comp : (α ∘ π) ∘ (π⁻¹ * σ) = α ∘ σ := by
    ext i
    change α (π (π⁻¹ (σ i))) = α (σ i)
    simp
  have hσ' : ((z ∘ π) ∘ (π⁻¹ * σ)) ∈ extended_tube_n n := by
    rwa [h_z_comp]
  rw [wightmanPermutedTubeExt_eq_of_perm_mem R W hη E hperm (α ∘ π) (z ∘ π) (π⁻¹ * σ) hσ',
      wightmanPermutedTubeExt_eq_of_perm_mem R W hη E hperm α z σ hσ,
      h_a_comp, h_z_comp, eta_pow_permInversions_mul hη π⁻¹ σ,
      eta_pow_permInversions_inv hη π]
  ring

theorem wightmanPermutedTubeExt_complexCovariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) {n : ℕ}
    (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E))
    (g : SL2C × SL2C) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ permutedExtendedTube n) :
    wightmanPermutedTubeExt R W η E n α (spinorPhi g • z) =
      ∑ β : Fin n → ι, (∏ i : Fin n, R.σ g (α i) (β i)) *
        wightmanPermutedTubeExt R W η E n β z := by
  rcases Set.mem_iUnion.mp hz with ⟨σ, hσ⟩
  have h_smul_comp : (spinorPhi g • z) ∘ σ = spinorPhi g • (z ∘ σ) := rfl
  have hgσ : ((spinorPhi g • z) ∘ σ) ∈ extended_tube_n n := by
    rw [h_smul_comp]
    exact extended_tube_lorentz_invariant n (spinorPhi g) hσ
  rw [wightmanPermutedTubeExt_eq_of_perm_mem R W hη E hperm α (spinorPhi g • z) σ hgσ,
      h_smul_comp, spinor_H_ext_complexCovariant R W E h_cov n g (z ∘ σ) (α ∘ σ)]
  let eqv : (Fin n → ι) ≃ (Fin n → ι) :=
    { toFun := fun β => β ∘ σ
      invFun := fun γ => γ ∘ σ.symm
      left_inv := fun β => by ext i; simp
      right_inv := fun γ => by ext i; simp }
  rw [← Fintype.sum_equiv eqv
    (fun β => (∏ i : Fin n, R.σ g ((α ∘ σ) i) ((β ∘ σ) i)) *
      spinor_H_ext R W E n (β ∘ σ) (z ∘ σ))
    (fun γ => (∏ i : Fin n, R.σ g ((α ∘ σ) i) (γ i)) *
      spinor_H_ext R W E n γ (z ∘ σ))
    (fun _ => rfl)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hβ_eq : wightmanPermutedTubeExt R W η E n β z =
      η ^ permInversions σ * spinor_H_ext R W E n (β ∘ σ) (z ∘ σ) :=
    wightmanPermutedTubeExt_eq_of_perm_mem R W hη E hperm β z σ hσ
  have h_prod :
      (∏ i : Fin n, R.σ g ((α ∘ σ) i) ((β ∘ σ) i)) =
        ∏ j : Fin n, R.σ g (α j) (β j) :=
    Fintype.prod_equiv σ
      (fun i => R.σ g ((α ∘ σ) i) ((β ∘ σ) i))
      (fun j => R.σ g (α j) (β j))
      (fun _ => rfl)
  rw [hβ_eq, h_prod]
  ring

theorem wightmanPermutedTubeExt_wickEmbedN_eq_schwingerFromPermutedTube
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) (η : ℂ) (E : TubeExtension W)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) :
    wightmanPermutedTubeExt R W η E n α (wickEmbedN n x) =
      schwingerFromPermutedTube R W η E n α x := by
  dsimp only [wightmanPermutedTubeExt, schwingerFromPermutedTube]
  by_cases h : ∃ π : Equiv.Perm (Fin n), ((wickEmbedN n x) ∘ π) ∈ extended_tube_n n
  · have h' : ∃ π : Equiv.Perm (Fin n), wickEmbedN n (x ∘ π) ∈ extended_tube_n n := h
    rw [dite_eq_left h, dite_eq_left h']
    rfl
  · have h' : ¬ ∃ π : Equiv.Perm (Fin n), wickEmbedN n (x ∘ π) ∈ extended_tube_n n := h
    rw [dite_eq_right h, dite_eq_right h']

theorem wightmanPermutedTubeExt_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) {n : ℕ}
    (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E))
    (α : Fin n → ι) {F : (Fin n → Fin 4 → ℂ) → ℂ}
    (hF_diff : DifferentiableOn ℂ F (permutedExtendedTube n))
    (hF_eq : ∀ z ∈ forward_tube_n n, F z = E.H n α z) :
    Set.EqOn F (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) := by
  refine holomorphicExtension_unique (isOpen_permutedExtendedTube n)
    (isConnected_permutedExtendedTube n).isPreconnected (forward_tube_n_isOpen n)
    (forward_tube_n_nonempty n) (forward_tube_subset_permutedExtendedTube n)
    hF_diff (differentiableOn_wightmanPermutedTubeExt R W hη E h_cov hperm α) hF_eq ?_
  intro z hz
  exact wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hz

theorem extendedTubePermLocalityAt_of_le_one {ι : Type*} {n : ℕ} (hn : n ≤ 1) (η : ℂ)
    (H_ext : ∀ m : ℕ, (Fin m → ι) → (Fin m → Fin 4 → ℂ) → ℂ) :
    ExtendedTubePermLocalityAt n η H_ext := by
  intro π α z _ _
  have hπ : π = 1 := by
    ext i
    have hi : (π i).val = i.val := by omega
    exact hi
  subst hπ
  simp [permInversions_one]

theorem extendedTubePermLocalityAt_two_of_tubePCT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hpct : TubePCT η R E) :
    ExtendedTubePermLocalityAt 2 η (spinor_H_ext R W E) := by
  intro π α z _ hzπ
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  rcases hfin2 (π 0) with h0 | h0
  · have h1 : π 1 = 1 := by
      have hne : π 1 ≠ π 0 := π.injective.ne (by decide)
      rw [h0] at hne
      rcases hfin2 (π 1) with h10 | h11
      · exact False.elim (hne h10)
      · exact h11
    have hπ : π = 1 := by
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h0
      · exact h1
    subst hπ
    simp [permInversions_one]
  · have h1 : π 1 = 0 := by
      have hne : π 1 ≠ π 0 := π.injective.ne (by decide)
      rw [h0] at hne
      rcases hfin2 (π 1) with h10 | h11
      · exact h10
      · exact False.elim (hne h11)
    have hπ : π = Equiv.swap 0 1 := by
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h0
      · exact h1
    subst hπ
    have h_filt : Finset.univ.filter
        (fun ij : Fin 2 × Fin 2 =>
          ij.1 < ij.2 ∧ Equiv.swap (0 : Fin 2) 1 ij.2 < Equiv.swap 0 1 ij.1) = {(0, 1)} := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp
    have h_inv : permInversions (Equiv.swap (0 : Fin 2) 1) = 1 := by
      dsimp [permInversions]
      rw [h_filt, Finset.card_singleton]
    have h_weak := (tubePCT_iff_extendedTubeWeakLocality R W E h_cov).mp hpct
    have h_eval := h_weak 2 (α ∘ Equiv.swap 0 1) (z ∘ Equiv.swap 0 1) hzπ
    have h_alpha : (α ∘ Equiv.swap 0 1) ∘ Fin.rev = α := by
      ext i
      fin_cases i <;> rfl
    have h_z : (z ∘ Equiv.swap 0 1) ∘ Fin.rev = z := by
      ext i μ
      fin_cases i <;> rfl
    have h_pow : η ^ (2 * (2 - 1) / 2) = η := by norm_num
    rw [h_alpha, h_z, h_pow] at h_eval
    rw [h_inv, pow_one]
    exact h_eval

theorem extendedTubePermLocalityAt_of_le_two_of_tubePCT
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (E : TubeExtension W)
    (h_cov : TubeCovariant R E) (hpct : TubePCT η R E) {n : ℕ} (hn : n ≤ 2) :
    ExtendedTubePermLocalityAt n η (spinor_H_ext R W E) := by
  by_cases hn1 : n ≤ 1
  · exact extendedTubePermLocalityAt_of_le_one hn1 η (spinor_H_ext R W E)
  · have hn2 : n = 2 := by omega
    subst hn2
    exact extendedTubePermLocalityAt_two_of_tubePCT R W E h_cov hpct

theorem WightmanAxioms.extendedTubePermLocalityAt_of_le_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ}
    (A : WightmanAxioms R S η) {n : ℕ} (hn : n ≤ 2) :
    ExtendedTubePermLocalityAt n η A.H_ext :=
  extendedTubePermLocalityAt_of_le_two_of_tubePCT R A.WData.W A.E A.tube_covariant A.tube_pct hn

theorem WightmanAxioms.twoPoint_holomorphyEnvelope
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : HolomorphicLorentzRep ι} {S : StarStructure R} {η : ℂ}
    (A : WightmanAxioms R S η) (hη : η = 1 ∨ η = -1) (α : Fin 2 → ι) :
    AnalyticOnNhd ℂ (wightmanPermutedTubeExt R A.WData.W η A.E 2 α) (permutedExtendedTube 2) ∧
    (∀ z ∈ forward_tube_n 2,
      wightmanPermutedTubeExt R A.WData.W η A.E 2 α z = A.E.H 2 α z) ∧
    (∀ (π : Equiv.Perm (Fin 2)), ∀ z ∈ permutedExtendedTube 2,
      wightmanPermutedTubeExt R A.WData.W η A.E 2 (α ∘ π) (z ∘ π) =
        η ^ permInversions π * wightmanPermutedTubeExt R A.WData.W η A.E 2 α z) ∧
    IsDomainOfHolomorphy (permutedExtendedTube 2) ∧
    permutedExtendedTube 2 = pairwiseCutDomain 2 := by
  have hperm := A.extendedTubePermLocalityAt_of_le_two (n := 2) le_rfl
  exact ⟨analyticOnNhd_wightmanPermutedTubeExt R A.WData.W hη A.E A.tube_covariant hperm α,
    fun _ hz => wightmanPermutedTubeExt_eq_on_forward_tube R A.WData.W hη A.E A.tube_covariant
      hperm α hz,
    fun π _ hz => wightmanPermutedTubeExt_perm R A.WData.W hη A.E hperm π α hz,
    isDomainOfHolomorphy_permutedExtendedTube_two,
    permutedExtendedTube_two_eq_pairwiseCutDomain⟩

lemma pair_mem_extended_tube_two_of_mem_pairwiseCutDomain {n : ℕ}
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain n) {u v : Fin n} (huv : u ≠ v) :
    ![z u, z v] ∈ extended_tube_n 2 := by
  rw [mem_extended_tube_two_iff]
  change complexMinkowskiSq (z u - z v) ∉ nonnegRealRay
  exact hz u v huv

noncomputable def wickMassShellCutExt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (m : ℝ) (hm : 0 < m) (η : ℂ)
    (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C)
    (n : ℕ) (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  wickPairingSum η
    (fun p q : ι × (Fin 4 → ℂ) =>
      spinor_H_ext R (massShellTwoPointW m C hC)
        (massShellTwoPointTubeExtension m hm C hC) 2 ![p.1, q.1] ![p.2, q.2])
    n (fun r => (α r, z r))

theorem analyticOnNhd_wickMassShellCutExt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) (η : ℂ)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q)
    (n : ℕ) (α : Fin n → ι) :
    AnalyticOnNhd ℂ (wickMassShellCutExt R m hm η C hC n α) (pairwiseCutDomain n) := by
  intro z hz
  have h_cov2 := massShellTwoPointTubeCovariant R hm hC hC_cov
  unfold wickMassShellCutExt wickPairingSum
  have h_prod_an : ∀ P : ChordPairing n,
      ∀ s : Finset P.Chord, AnalyticAt ℂ
        (fun w : Fin n → Fin 4 → ℂ =>
          ∏ c ∈ s,
            spinor_H_ext R (massShellTwoPointW m C hC)
              (massShellTwoPointTubeExtension m hm C hC)
              2 ![α c.1, α (P.mate c.1)] ![w c.1, w (P.mate c.1)])
        z := by
    intro P s
    induction s using Finset.induction_on with
    | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ => (1 : ℂ)) z)
    | insert c s hc ih =>
        have h_eq :
            (fun w : Fin n → Fin 4 → ℂ =>
              ∏ c' ∈ insert c s,
                spinor_H_ext R (massShellTwoPointW m C hC)
                  (massShellTwoPointTubeExtension m hm C hC)
                  2 ![α c'.1, α (P.mate c'.1)] ![w c'.1, w (P.mate c'.1)]) =
            fun w =>
              spinor_H_ext R (massShellTwoPointW m C hC)
                (massShellTwoPointTubeExtension m hm C hC)
                2 ![α c.1, α (P.mate c.1)] ![w c.1, w (P.mate c.1)] *
                ∏ c' ∈ s,
                  spinor_H_ext R (massShellTwoPointW m C hC)
                    (massShellTwoPointTubeExtension m hm C hC)
                    2 ![α c'.1, α (P.mate c'.1)] ![w c'.1, w (P.mate c'.1)] := by
          ext w
          exact Finset.prod_insert hc
        rw [h_eq]
        have hz_pair : pairProjCLM c.1 (P.mate c.1) z ∈ extended_tube_n 2 := by
          rw [pairProjCLM_apply]
          exact pair_mem_extended_tube_two_of_mem_pairwiseCutDomain hz (ne_of_lt c.2)
        have h_an2 := spinor_H_ext_analyticOnNhd R (massShellTwoPointW m C hC)
          (massShellTwoPointTubeExtension m hm C hC) h_cov2 2 ![α c.1, α (P.mate c.1)]
          (pairProjCLM c.1 (P.mate c.1) z) hz_pair
        have h_term : AnalyticAt ℂ
            (fun w =>
              spinor_H_ext R (massShellTwoPointW m C hC)
                (massShellTwoPointTubeExtension m hm C hC)
                2 ![α c.1, α (P.mate c.1)] ![w c.1, w (P.mate c.1)]) z := by
          have h_eq_fn :
              (fun w : Fin n → Fin 4 → ℂ =>
                spinor_H_ext R (massShellTwoPointW m C hC)
                  (massShellTwoPointTubeExtension m hm C hC)
                  2 ![α c.1, α (P.mate c.1)] (pairProjCLM c.1 (P.mate c.1) w)) =
              (fun w : Fin n → Fin 4 → ℂ =>
                spinor_H_ext R (massShellTwoPointW m C hC)
                  (massShellTwoPointTubeExtension m hm C hC)
                  2 ![α c.1, α (P.mate c.1)] ![w c.1, w (P.mate c.1)]) := by
            ext w
            rw [pairProjCLM_apply]
          rw [← h_eq_fn]
          exact h_an2.comp ((pairProjCLM c.1 (P.mate c.1)).analyticAt z)
        exact h_term.mul ih
  have h_sum_an : ∀ s : Finset (ChordPairing n),
      AnalyticAt ℂ
        (fun w : Fin n → Fin 4 → ℂ =>
          ∑ P ∈ s, η ^ P.cross *
            ∏ c : P.Chord,
              spinor_H_ext R (massShellTwoPointW m C hC)
                (massShellTwoPointTubeExtension m hm C hC)
                2 ![α c.1, α (P.mate c.1)] ![w c.1, w (P.mate c.1)])
        z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ => (0 : ℂ)) z)
    | insert P s hP ih =>
        have h_eq :
            (fun w : Fin n → Fin 4 → ℂ =>
              ∑ Q ∈ insert P s, η ^ Q.cross *
                ∏ c : Q.Chord,
                  spinor_H_ext R (massShellTwoPointW m C hC)
                    (massShellTwoPointTubeExtension m hm C hC)
                    2 ![α c.1, α (Q.mate c.1)] ![w c.1, w (Q.mate c.1)]) =
            fun w =>
              η ^ P.cross *
                (∏ c : P.Chord,
                  spinor_H_ext R (massShellTwoPointW m C hC)
                    (massShellTwoPointTubeExtension m hm C hC)
                    2 ![α c.1, α (P.mate c.1)] ![w c.1, w (P.mate c.1)]) +
              ∑ Q ∈ s, η ^ Q.cross *
                ∏ c : Q.Chord,
                  spinor_H_ext R (massShellTwoPointW m C hC)
                    (massShellTwoPointTubeExtension m hm C hC)
                    2 ![α c.1, α (Q.mate c.1)] ![w c.1, w (Q.mate c.1)] := by
          ext w
          exact Finset.sum_insert hP
        rw [h_eq]
        exact (analyticAt_const.mul (h_prod_an P Finset.univ)).add ih
  exact h_sum_an Finset.univ

theorem wickMassShellCutExt_eq_on_forward_tube {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) (η : ℂ)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    wickMassShellCutExt R m hm η C hC n α z = wickMassShellH m η C n α z := by
  have h_cov2 := massShellTwoPointTubeCovariant R hm hC hC_cov
  unfold wickMassShellCutExt wickPairingSum wickMassShellH
  refine Finset.sum_congr rfl fun P _ => congrArg (η ^ P.cross * ·) ?_
  refine Finset.prod_congr rfl fun c _ => ?_
  exact spinor_H_ext_eq_on_forward_tube R (massShellTwoPointW m C hC)
    (massShellTwoPointTubeExtension m hm C hC) h_cov2 2 ![α c.1, α (P.mate c.1)]
    (pair_mem_forward_tube_two hz c.2)

theorem spinor_H_ext_wickMassShell_eq_cutExt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) (η : ℂ)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q)
    (n : ℕ) (α : Fin n → ι) :
    Set.EqOn
      (spinor_H_ext R (wickMassShellW m η C hC) (wickMassShellTubeExtension m hm η C hC) n α)
      (wickMassShellCutExt R m hm η C hC n α)
      (extended_tube_n n) := by
  have h_cov := wickMassShellTubeCovariant R hm η hC hC_cov
  refine spinor_bhw_uniqueness (wickMassShellW m η C hC)
    (wickMassShellTubeExtension m hm η C hC) n α _ _
    (spinor_H_ext_analytic R (wickMassShellW m η C hC)
      (wickMassShellTubeExtension m hm η C hC) h_cov n α)
    (fun _ hz => spinor_H_ext_eq_on_forward_tube R (wickMassShellW m η C hC)
      (wickMassShellTubeExtension m hm η C hC) h_cov n α hz)
    ((analyticOnNhd_wickMassShellCutExt R hm η hC hC_cov n α).mono
      (extended_tube_subset_pairwiseCutDomain n)).analyticOn
    ?_
  intro z hz
  exact wickMassShellCutExt_eq_on_forward_tube R hm η hC hC_cov n α hz

theorem wickMassShellCutExt_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) {η : ℂ} (hη : η = 1 ∨ η = -1)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q)
    {n : ℕ} (π : Equiv.Perm (Fin n)) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ pairwiseCutDomain n) :
    wickMassShellCutExt R m hm η C hC n (α ∘ π) (z ∘ π) =
      η ^ permInversions π * wickMassShellCutExt R m hm η C hC n α z := by
  have hperm2 := extendedTubePermLocalityAt_two_of_tubePCT R (massShellTwoPointW m C hC)
    (massShellTwoPointTubeExtension m hm C hC)
    (massShellTwoPointTubeCovariant R hm hC hC_cov)
    (massShellTwoPointTubePCT R hm hC hC_pct)
  unfold wickMassShellCutExt
  have h_comp :
      (fun r : Fin n => ((α ∘ π) r, (z ∘ π) r)) =
        (fun r : Fin n => (α r, z r)) ∘ π := rfl
  rw [h_comp]
  refine wickPairingSum_perm hη
    (fun p q : ι × (Fin 4 → ℂ) =>
      spinor_H_ext R (massShellTwoPointW m C hC)
        (massShellTwoPointTubeExtension m hm C hC) 2 ![p.1, q.1] ![p.2, q.2])
    (fun r => (α r, z r))
    (fun r t hrt => ?_)
    π
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hu : ![z t, z r] ∈ extended_tube_n 2 :=
    pair_mem_extended_tube_two_of_mem_pairwiseCutDomain hz hrt.symm
  have hus : (![z t, z r] ∘ s) ∈ extended_tube_n 2 := by
    have h_eq : (![z t, z r] ∘ s) = ![z r, z t] := by
      ext k μ
      fin_cases k <;> rfl
    rw [h_eq]
    exact pair_mem_extended_tube_two_of_mem_pairwiseCutDomain hz hrt
  have h_loc := hperm2 s ![α t, α r] ![z t, z r] hu hus
  have hα_s : (![α t, α r] ∘ s) = ![α r, α t] := by
    ext k
    fin_cases k <;> rfl
  have hz_s : (![z t, z r] ∘ s) = ![z r, z t] := by
    ext k μ
    fin_cases k <;> rfl
  have h_filt : Finset.univ.filter
      (fun ij : Fin 2 × Fin 2 => ij.1 < ij.2 ∧ s ij.2 < s ij.1) = {(0, 1)} := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [s]
  have h_inv : permInversions s = 1 := by
    dsimp [permInversions]
    rw [h_filt, Finset.card_singleton]
  rw [hα_s, hz_s, h_inv, pow_one] at h_loc
  exact h_loc

theorem wickMassShell_extendedTubePermLocality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) {η : ℂ} (hη : η = 1 ∨ η = -1)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q) :
    ExtendedTubePermLocality η
      (spinor_H_ext R (wickMassShellW m η C hC) (wickMassShellTubeExtension m hm η C hC)) := by
  intro n π α z hz hzπ
  rw [spinor_H_ext_wickMassShell_eq_cutExt R hm η hC hC_cov n (α ∘ π) hzπ,
      spinor_H_ext_wickMassShell_eq_cutExt R hm η hC hC_cov n α hz]
  exact wickMassShellCutExt_perm R hm hη hC hC_cov hC_pct π α
    (extended_tube_subset_pairwiseCutDomain n hz)

theorem wickMassShellCutExt_eq_wightmanPermutedTubeExt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) {m : ℝ} (hm : 0 < m) {η : ℂ} (hη : η = 1 ∨ η = -1)
    {C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ} (hC : MassShellCoeffData m C)
    (hC_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → ι, (∏ i : Fin 2, R.rep A (α i) (β i)) * C β q)
    (hC_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → ι),
      C α q = η * ∑ β : Fin 2 → ι,
        (∏ i : Fin 2, R.σ (-1, 1) (α i) (β i)) * C (β ∘ Fin.rev) q)
    (n : ℕ) (α : Fin n → ι) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ permutedExtendedTube n) :
    wickMassShellCutExt R m hm η C hC n α z =
      wightmanPermutedTubeExt R (wickMassShellW m η C hC) η
        (wickMassShellTubeExtension m hm η C hC) n α z := by
  have hperm : ExtendedTubePermLocalityAt n η
      (spinor_H_ext R (wickMassShellW m η C hC) (wickMassShellTubeExtension m hm η C hC)) :=
    (extendedTubePermLocality_iff_forall η _).mp
      (wickMassShell_extendedTubePermLocality R hm hη hC hC_cov hC_pct) n
  rcases Set.mem_iUnion.mp hz with ⟨σ, hσ⟩
  rw [wightmanPermutedTubeExt_eq_of_perm_mem R (wickMassShellW m η C hC) hη
    (wickMassShellTubeExtension m hm η C hC) hperm α z σ hσ]
  rw [spinor_H_ext_wickMassShell_eq_cutExt R hm η hC hC_cov n (α ∘ σ) hσ]
  rw [wickMassShellCutExt_perm R hm hη hC hC_cov hC_pct σ α
    (permutedExtendedTube_subset_pairwiseCutDomain n hz)]
  have h_sq : η ^ permInversions σ * η ^ permInversions σ = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, eta_sq_eq_one hη, one_pow]
  rw [← mul_assoc, h_sq, one_mul]

theorem wickMassShellCutExt_wickEmbedN {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (m : ℝ) (hm : 0 < m) (η : ℂ)
    (C : (Fin 2 → ι) → (Fin 4 → ℝ) → ℂ) (hC : MassShellCoeffData m C)
    (n : ℕ) (α : Fin n → ι) (x : Fin n → Fin 4 → ℝ) :
    wickMassShellCutExt R m hm η C hC n α (wickEmbedN n x) =
      wickMassShellFullS R m hm η C hC n α x := by
  rw [wickMassShellFullS_apply]
  unfold wickMassShellCutExt wickPairingSum
  refine Finset.sum_congr rfl fun P _ => congrArg (η ^ P.cross * ·) ?_
  refine Finset.prod_congr rfl fun c _ => ?_
  have h_emb : ![wickEmbedN n x c.1, wickEmbedN n x (P.mate c.1)] =
      wickEmbedN 2 ![x c.1, x (P.mate c.1)] := by
    ext k μ
    fin_cases k <;> rfl
  dsimp only
  rw [h_emb]
  rfl

noncomputable def freeKGCutExt (m : ℝ) (hm : 0 < m) :
    ∀ n : ℕ, (Fin n → Unit) → (Fin n → Fin 4 → ℂ) → ℂ :=
  wickMassShellCutExt trivialRep m hm 1 massiveKGCoeff (massiveKGCoeff_data hm)

noncomputable def freeDiracCutExt (m : ℝ) (hm : 0 < m) :
    ∀ n : ℕ, (Fin n → Fin 2 ⊕ Fin 2) → (Fin n → Fin 4 → ℂ) → ℂ :=
  wickMassShellCutExt diracRep m hm (-1) (diracMassShellCoeff m) (diracMassShellCoeff_data hm)

theorem freeKG_extendedTubePermLocality {m : ℝ} (hm : 0 < m) :
    ExtendedTubePermLocality 1 (freeKGWightmanAxioms hm).H_ext :=
  wickMassShell_extendedTubePermLocality trivialRep hm (Or.inl rfl) (massiveKGCoeff_data hm)
    (fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply])
    (fun _ _ => by simp [massiveKGCoeff, trivialRep])

theorem freeDirac_extendedTubePermLocality {m : ℝ} (hm : 0 < m) :
    ExtendedTubePermLocality (-1) (freeDiracWightmanAxioms hm).H_ext :=
  wickMassShell_extendedTubePermLocality diracRep hm (Or.inr rfl) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m) (diracMassShellCoeff_pct m)

theorem freeKG_freeDirac_holomorphyEnvelope_summary {m : ℝ} (hm : 0 < m) :
    ExtendedTubePermLocality 1 (freeKGWightmanAxioms hm).H_ext ∧
    ExtendedTubePermLocality (-1) (freeDiracWightmanAxioms hm).H_ext ∧
    (∀ (n : ℕ) (α : Fin n → Unit),
      AnalyticOnNhd ℂ (freeKGCutExt m hm n α) (pairwiseCutDomain n) ∧
      Set.EqOn (freeKGCutExt m hm n α)
        (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) n α)
        (permutedExtendedTube n)) ∧
    (∀ (n : ℕ) (α : Fin n → Fin 2 ⊕ Fin 2),
      AnalyticOnNhd ℂ (freeDiracCutExt m hm n α) (pairwiseCutDomain n) ∧
      Set.EqOn (freeDiracCutExt m hm n α)
        (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
          (freeDiracTubeExtension m hm) n α)
        (permutedExtendedTube n)) ∧
    freeKGCutExt m hm 2 default (wickEmbedN 2 (equalTimeTwoPoint 1)) ≠ 0 ∧
    ∃ β : Fin 2 → Fin 2 ⊕ Fin 2,
      freeDiracCutExt m hm 2 β (wickEmbedN 2 (equalTimeTwoPoint 1)) ≠ 0 := by
  have hkg_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → Unit),
      massiveKGCoeff α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → Unit, (∏ i : Fin 2, trivialRep.rep A (α i) (β i)) * massiveKGCoeff β q :=
    fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply]
  have hkg_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → Unit),
      massiveKGCoeff α q = (1 : ℂ) * ∑ β : Fin 2 → Unit,
        (∏ i : Fin 2, trivialRep.σ (-1, 1) (α i) (β i)) * massiveKGCoeff (β ∘ Fin.rev) q :=
    fun _ _ => by simp [massiveKGCoeff, trivialRep]
  refine ⟨freeKG_extendedTubePermLocality hm, freeDirac_extendedTubePermLocality hm,
    fun n α => ⟨analyticOnNhd_wickMassShellCutExt trivialRep hm 1 (massiveKGCoeff_data hm)
        hkg_cov n α,
      fun _ hz => wickMassShellCutExt_eq_wightmanPermutedTubeExt trivialRep hm (Or.inl rfl)
        (massiveKGCoeff_data hm) hkg_cov hkg_pct n α hz⟩,
    fun n α => ⟨analyticOnNhd_wickMassShellCutExt diracRep hm (-1) (diracMassShellCoeff_data hm)
        (diracMassShellCoeff_lorentz m) n α,
      fun _ hz => wickMassShellCutExt_eq_wightmanPermutedTubeExt diracRep hm (Or.inr rfl)
        (diracMassShellCoeff_data hm) (diracMassShellCoeff_lorentz m)
        (diracMassShellCoeff_pct m) n α hz⟩,
    ?_, ?_⟩
  · change wickMassShellCutExt trivialRep m hm 1 massiveKGCoeff (massiveKGCoeff_data hm)
      2 default (wickEmbedN 2 (equalTimeTwoPoint 1)) ≠ 0
    rw [wickMassShellCutExt_wickEmbedN]
    exact freeKGFullS_equalTime_ne_zero hm zero_lt_one
  · obtain ⟨β, hβ⟩ := freeDiracFullS_equalTime_exists_ne_zero hm zero_lt_one
    refine ⟨β, ?_⟩
    change wickMassShellCutExt diracRep m hm (-1) (diracMassShellCoeff m)
      (diracMassShellCoeff_data hm) 2 β (wickEmbedN 2 (equalTimeTwoPoint 1)) ≠ 0
    rw [wickMassShellCutExt_wickEmbedN]
    exact hβ

def cayleyBallMap (c : ℝ) (u : ℂ) : ℂ :=
  (c : ℂ) * u * (u + 2 * Complex.I)⁻¹

def cayleyBallInv (c : ℝ) (v : ℂ) : ℂ :=
  (2 * Complex.I * v) * ((c : ℂ) - v)⁻¹

lemma cayleyBallMap_denom_ne_zero_of_im_nonneg {u : ℂ} (hu : 0 ≤ u.im) :
    u + 2 * Complex.I ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  simp at him
  linarith

lemma cayleyBallMap_denom_ne_zero_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) :
    u + 2 * Complex.I ≠ 0 := by
  intro h
  have h1 : u = -(2 * Complex.I) := eq_neg_of_add_eq_zero_left h
  rw [h1, norm_neg, norm_mul, Complex.norm_I] at hu
  norm_num at hu

lemma norm_cayleyBallMap_lt_of_im_nonneg {c : ℝ} (hc : 0 < c) {u : ℂ} (hu : 0 ≤ u.im) :
    ‖cayleyBallMap c u‖ < c := by
  have hden_ne : u + 2 * Complex.I ≠ 0 := cayleyBallMap_denom_ne_zero_of_im_nonneg hu
  have hsq_lt : Complex.normSq u < Complex.normSq (u + 2 * Complex.I) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    norm_num
    nlinarith
  have hnorm_sq_lt : ‖u‖ ^ 2 < ‖u + 2 * Complex.I‖ ^ 2 := by
    simpa [Complex.sq_norm] using hsq_lt
  have hnorm_lt : ‖u‖ < ‖u + 2 * Complex.I‖ := by
    nlinarith [norm_nonneg u, norm_nonneg (u + 2 * Complex.I)]
  have hden_pos : 0 < ‖u + 2 * Complex.I‖ := norm_pos_iff.mpr hden_ne
  dsimp [cayleyBallMap]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, norm_inv]
  have h_quot : ‖u‖ * ‖u + 2 * Complex.I‖⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hden_pos]
    exact hnorm_lt
  calc c * ‖u‖ * ‖u + 2 * Complex.I‖⁻¹ = c * (‖u‖ * ‖u + 2 * Complex.I‖⁻¹) := by ring
    _ < c * 1 := mul_lt_mul_of_pos_left h_quot hc
    _ = c := mul_one c

lemma norm_cayleyBallMap_lt_of_norm_lt_one {c : ℝ} (hc : 0 < c) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖cayleyBallMap c u‖ < c := by
  have hden_ne : u + 2 * Complex.I ≠ 0 := cayleyBallMap_denom_ne_zero_of_norm_lt_one hu
  have h_tri : ‖(2 : ℂ) * Complex.I‖ ≤ ‖u + 2 * Complex.I‖ + ‖u‖ := by
    have h_eq : (2 : ℂ) * Complex.I = (u + 2 * Complex.I) - u := by ring
    calc ‖(2 : ℂ) * Complex.I‖ = ‖(u + 2 * Complex.I) - u‖ := congrArg norm h_eq
      _ ≤ ‖u + 2 * Complex.I‖ + ‖u‖ := norm_sub_le (u + 2 * Complex.I) u
  have h2_norm : ‖(2 : ℂ) * Complex.I‖ = 2 := by
    rw [norm_mul, Complex.norm_I, mul_one]
    norm_num
  rw [h2_norm] at h_tri
  have hnorm_lt : ‖u‖ < ‖u + 2 * Complex.I‖ := by linarith
  have hden_pos : 0 < ‖u + 2 * Complex.I‖ := norm_pos_iff.mpr hden_ne
  dsimp [cayleyBallMap]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, norm_inv]
  have h_quot : ‖u‖ * ‖u + 2 * Complex.I‖⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hden_pos]
    exact hnorm_lt
  calc c * ‖u‖ * ‖u + 2 * Complex.I‖⁻¹ = c * (‖u‖ * ‖u + 2 * Complex.I‖⁻¹) := by ring
    _ < c * 1 := mul_lt_mul_of_pos_left h_quot hc
    _ = c := mul_one c

lemma differentiableAt_cayleyBallMap_of_ne (c : ℝ) {u : ℂ} (hden : u + 2 * Complex.I ≠ 0) :
    DifferentiableAt ℂ (cayleyBallMap c) u := by
  have h_num : DifferentiableAt ℂ (fun w : ℂ => (c : ℂ) * w) u :=
    (differentiableAt_const (c : ℂ)).mul differentiableAt_id
  have h_den : DifferentiableAt ℂ (fun w : ℂ => (w + 2 * Complex.I)⁻¹) u :=
    (differentiableAt_id.add (differentiableAt_const (2 * Complex.I))).inv hden
  exact h_num.mul h_den

lemma analyticAt_cayleyBallInv {c : ℝ} (hc : 0 < c) : AnalyticAt ℂ (cayleyBallInv c) 0 := by
  have hc_ne : (c : ℂ) - 0 ≠ 0 := by
    rw [sub_zero]
    exact Complex.ofReal_ne_zero.mpr hc.ne'
  have h_num : AnalyticAt ℂ (fun v : ℂ => 2 * Complex.I * v) 0 :=
    analyticAt_const.mul analyticAt_id
  have h_den : AnalyticAt ℂ (fun v : ℂ => ((c : ℂ) - v)⁻¹) 0 :=
    (analyticAt_const.sub analyticAt_id).inv hc_ne
  exact h_num.mul h_den

lemma cayleyBallInv_zero (c : ℝ) : cayleyBallInv c 0 = 0 := by
  simp [cayleyBallInv]

lemma cayleyBallMap_cayleyBallInv {c : ℝ} (hc : 0 < c) {v : ℂ} (hvc : (c : ℂ) - v ≠ 0) :
    cayleyBallMap c (cayleyBallInv c v) = v := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsum : cayleyBallInv c v + 2 * Complex.I = (2 * Complex.I * (c : ℂ)) * ((c : ℂ) - v)⁻¹ := by
    dsimp [cayleyBallInv]
    field_simp [hvc]
    ring
  have hsum_ne : cayleyBallInv c v + 2 * Complex.I ≠ 0 := by
    rw [hsum]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hc_ne)
      (inv_ne_zero hvc)
  dsimp [cayleyBallMap]
  rw [hsum]
  dsimp [cayleyBallInv]
  field_simp [hvc, hc_ne, Complex.I_ne_zero]

theorem analyticOnNhd_of_differentiableOn_cfg {n : ℕ} {U : Set (Fin n → Fin 4 → ℂ)}
    (hU : IsOpen U) {f : (Fin n → Fin 4 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro z₀ hz₀
  let T := flattenCfgToCLM n
  let F := flattenCfgFromCLM n
  let aff : (Fin (n * 4) → ℂ) → (Fin n → Fin 4 → ℂ) := fun y => z₀ + F y
  have haff_cont : Continuous aff := continuous_const.add F.continuous
  have haff0 : aff 0 ∈ U := by
    simpa [aff] using hz₀
  rcases Metric.isOpen_iff.mp (hU.preimage haff_cont) 0 haff0 with ⟨ρ, hρ, hρ_sub⟩
  let Φ : (Fin (n * 4) → ℂ) → (Fin n → Fin 4 → ℂ) :=
    fun w => z₀ + F (fun k => cayleyBallMap ρ (w k))
  let g : (Fin (n * 4) → ℂ) → ℂ := f ∘ Φ
  have hΦ_ball_mem : ∀ w : Fin (n * 4) → ℂ,
      (∀ k, ‖cayleyBallMap ρ (w k)‖ < ρ) → Φ w ∈ U := by
    intro w hw
    have hw_mem : (fun k => cayleyBallMap ρ (w k)) ∈ Metric.ball (0 : Fin (n * 4) → ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (pi_norm_lt_iff hρ).mpr hw
    exact hρ_sub hw_mem
  have hΦ_diff : ∀ w : Fin (n * 4) → ℂ,
      (∀ k, w k + 2 * Complex.I ≠ 0) → DifferentiableAt ℂ Φ w := by
    intro w hw
    have h_inner : DifferentiableAt ℂ (fun u : Fin (n * 4) → ℂ =>
        fun k => cayleyBallMap ρ (u k)) w := by
      refine differentiableAt_pi.mpr fun k => ?_
      have hk_diff : DifferentiableAt ℂ (fun u : Fin (n * 4) → ℂ => u k) w :=
        (ContinuousLinearMap.proj (R := ℂ) (ι := Fin (n * 4)) (φ := fun _ => ℂ) k).differentiableAt
      exact (differentiableAt_cayleyBallMap_of_ne ρ (hw k)).comp w hk_diff
    exact (differentiableAt_const z₀).add (F.differentiableAt.comp w h_inner)
  have hg_pos : DifferentiableOn ℂ g (TubeDomain (PosOrthant (n * 4))) := by
    intro w hw
    have him : ∀ k : Fin (n * 4), 0 ≤ (w k).im := fun k => (hw k).le
    have hU_w : Φ w ∈ U := hΦ_ball_mem w fun k => norm_cayleyBallMap_lt_of_im_nonneg hρ (him k)
    have hΦ_w : DifferentiableAt ℂ Φ w :=
      hΦ_diff w fun k => cayleyBallMap_denom_ne_zero_of_im_nonneg (him k)
    exact ((hf (Φ w) hU_w).differentiableAt (hU.mem_nhds hU_w)).comp w hΦ_w
      |>.differentiableWithinAt
  have hg_ball1 : DifferentiableOn ℂ g (Metric.ball (0 : Fin (n * 4) → ℂ) 1) := by
    intro w hw
    have hlt : ∀ k : Fin (n * 4), ‖w k‖ < 1 := fun k => by
      have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      exact (norm_le_pi_norm w k).trans_lt hw'
    have hU_w : Φ w ∈ U := hΦ_ball_mem w fun k => norm_cayleyBallMap_lt_of_norm_lt_one hρ (hlt k)
    have hΦ_w : DifferentiableAt ℂ Φ w :=
      hΦ_diff w fun k => cayleyBallMap_denom_ne_zero_of_norm_lt_one (hlt k)
    exact ((hf (Φ w) hU_w).differentiableAt (hU.mem_nhds hU_w)).comp w hΦ_w
      |>.differentiableWithinAt
  have hdata : OrthantEOWData (n * 4) g 1 :=
    ⟨hg_ball1.mono Set.inter_subset_left, hg_ball1.mono Set.inter_subset_left,
      hg_ball1.continuousOn.mono Set.inter_subset_left⟩
  obtain ⟨r₁, hr₁, G, hG_an, ⟨W₁, hW₁_open, hW₁_ne, hW₁_sub, hW₁_eq⟩, _⟩ :=
    orthant_eow_extension (n * 4) g zero_lt_one hdata
  have hG_eq_pos : Set.EqOn G g
      (Metric.ball (0 : Fin (n * 4) → ℂ) r₁ ∩ TubeDomain (PosOrthant (n * 4))) := by
    have hS_open : IsOpen (Metric.ball (0 : Fin (n * 4) → ℂ) r₁ ∩
        TubeDomain (PosOrthant (n * 4))) :=
      Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_PosOrthant (n * 4)))
    have hS_conv : Convex ℝ (Metric.ball (0 : Fin (n * 4) → ℂ) r₁ ∩
        TubeDomain (PosOrthant (n * 4))) :=
      (convex_ball 0 r₁).inter (convex_TubeDomain (convex_PosOrthant (n * 4)))
    have hG_diff : DifferentiableOn ℂ (G - g)
        (Metric.ball (0 : Fin (n * 4) → ℂ) r₁ ∩ TubeDomain (PosOrthant (n * 4))) :=
      (hG_an.differentiableOn.mono Set.inter_subset_left).sub
        (hg_pos.mono Set.inter_subset_right)
    have h_zero := eqOn_zero_of_convex_differentiableOn hS_open hS_conv hG_diff
      hW₁_open hW₁_sub hW₁_ne (fun w hw => by simp [hW₁_eq hw])
    intro w hw
    exact sub_eq_zero.mp (h_zero hw)
  let r₂ : ℝ := min r₁ 1
  have hr₂ : 0 < r₂ := lt_min hr₁ zero_lt_one
  have hG_eq_ball : Set.EqOn G g (Metric.ball (0 : Fin (n * 4) → ℂ) r₂) := by
    let W₂ : Set (Fin (n * 4) → ℂ) :=
      Metric.ball (0 : Fin (n * 4) → ℂ) r₂ ∩ TubeDomain (PosOrthant (n * 4))
    have hW₂_open : IsOpen W₂ :=
      Metric.isOpen_ball.inter (isOpen_TubeDomain (isOpen_PosOrthant (n * 4)))
    have hW₂_ne : W₂.Nonempty := posOrthant_ball_inter_nonempty (n * 4) r₂ hr₂
    have hG_diff2 : DifferentiableOn ℂ (G - g) (Metric.ball (0 : Fin (n * 4) → ℂ) r₂) :=
      (hG_an.differentiableOn.mono (Metric.ball_subset_ball (min_le_left _ _))).sub
        (hg_ball1.mono (Metric.ball_subset_ball (min_le_right _ _)))
    have h_zero := eqOn_zero_of_convex_differentiableOn Metric.isOpen_ball
      (convex_ball 0 r₂) hG_diff2 hW₂_open Set.inter_subset_left hW₂_ne fun w hw => by
        have hw1 : w ∈ Metric.ball (0 : Fin (n * 4) → ℂ) r₁ ∩
            TubeDomain (PosOrthant (n * 4)) :=
          ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
        simp [hG_eq_pos hw1]
    intro w hw
    exact sub_eq_zero.mp (h_zero hw)
  let Ψ : (Fin n → Fin 4 → ℂ) → (Fin (n * 4) → ℂ) :=
    fun z k => cayleyBallInv ρ (T (z - z₀) k)
  have hΨ0 : Ψ z₀ = 0 := by
    ext k
    simp [Ψ, sub_self, cayleyBallInv_zero]
  have hΨ_an : AnalyticAt ℂ Ψ z₀ := by
    refine AnalyticAt.pi fun k => ?_
    have hTk : T (z₀ - z₀) k = 0 := by simp
    have h_lin : AnalyticAt ℂ (fun z => T (z - z₀) k) z₀ := by
      let L : (Fin n → Fin 4 → ℂ) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (ι := Fin (n * 4)) (φ := fun _ => ℂ) k).comp T
      have h_eq : (fun z => T (z - z₀) k) = fun z => L z - L z₀ := by
        ext z
        simp [L, map_sub]
      rw [h_eq]
      exact (L.analyticAt z₀).sub analyticAt_const
    have h_inv_an : AnalyticAt ℂ (cayleyBallInv ρ) (T (z₀ - z₀) k) := by
      rw [hTk]
      exact analyticAt_cayleyBallInv hρ
    exact h_inv_an.comp (f := fun z => T (z - z₀) k) h_lin
  have hGΨ_an : AnalyticAt ℂ (G ∘ Ψ) z₀ := by
    have hG0 : AnalyticAt ℂ G (Ψ z₀) := by
      rw [hΨ0]
      exact hG_an 0 (Metric.mem_ball_self hr₁)
    exact hG0.comp hΨ_an
  have h_ev : (G ∘ Ψ) =ᶠ[𝓝 z₀] f := by
    have h_pre_r2 : Ψ ⁻¹' Metric.ball (0 : Fin (n * 4) → ℂ) r₂ ∈ 𝓝 z₀ := by
      refine hΨ_an.continuousAt.preimage_mem_nhds ?_
      rw [hΨ0]
      exact Metric.ball_mem_nhds 0 hr₂
    have h_pre_rho : (fun z => T (z - z₀)) ⁻¹' Metric.ball (0 : Fin (n * 4) → ℂ) ρ ∈ 𝓝 z₀ := by
      have hT_cont : Continuous (fun z => T (z - z₀)) :=
        T.continuous.comp (continuous_id.sub continuous_const)
      refine hT_cont.continuousAt.preimage_mem_nhds ?_
      have hT0 : T (z₀ - z₀) = 0 := by simp
      rw [hT0]
      exact Metric.ball_mem_nhds 0 hρ
    filter_upwards [h_pre_r2, h_pre_rho] with z hz_r2 hz_rho
    have h_inv_eq : ∀ k : Fin (n * 4), cayleyBallMap ρ (cayleyBallInv ρ (T (z - z₀) k)) =
        T (z - z₀) k := by
      intro k
      have hk_lt : ‖T (z - z₀) k‖ < ρ :=
        (norm_le_pi_norm (T (z - z₀)) k).trans_lt (by simpa [Metric.mem_ball] using hz_rho)
      have hne : (ρ : ℂ) - T (z - z₀) k ≠ 0 := by
        intro h0
        have heq : T (z - z₀) k = (ρ : ℂ) := (sub_eq_zero.mp h0).symm
        rw [heq, Complex.norm_real, Real.norm_of_nonneg hρ.le] at hk_lt
        exact lt_irrefl ρ hk_lt
      exact cayleyBallMap_cayleyBallInv hρ hne
    have hΦΨ : Φ (Ψ z) = z := by
      dsimp [Φ, Ψ]
      have h_vec : (fun k => cayleyBallMap ρ (cayleyBallInv ρ (T (z - z₀) k))) = T (z - z₀) :=
        funext h_inv_eq
      rw [h_vec, flattenCfgFrom_to]
      abel
    change G (Ψ z) = f z
    rw [hG_eq_ball hz_r2]
    dsimp [g, Function.comp]
    rw [hΦΨ]
  exact hGΨ_an.congr h_ev

theorem differentiableOn_iff_analyticOnNhd_cfg {n : ℕ} {U : Set (Fin n → Fin 4 → ℂ)}
    (hU : IsOpen U) {f : (Fin n → Fin 4 → ℂ) → ℂ} :
    DifferentiableOn ℂ f U ↔ AnalyticOnNhd ℂ f U :=
  ⟨analyticOnNhd_of_differentiableOn_cfg hU, fun h => h.differentiableOn⟩

theorem isAnalyticExtensionDomain_iff_isHolomorphicExtensionDomain {n : ℕ}
    {D Ω : Set (Fin n → Fin 4 → ℂ)} (hD_open : IsOpen D) :
    IsAnalyticExtensionDomain D Ω ↔ IsHolomorphicExtensionDomain D Ω := by
  constructor
  · rintro ⟨hΩ_open, hΩ_conn, hD_sub, h_ext⟩
    refine ⟨hΩ_open, hΩ_conn, hD_sub, fun f hf => ?_⟩
    obtain ⟨F, hF_an, hF_eq⟩ := h_ext f (analyticOnNhd_of_differentiableOn_cfg hD_open hf)
    exact ⟨F, hF_an.differentiableOn, hF_eq⟩
  · rintro ⟨hΩ_open, hΩ_conn, hD_sub, h_ext⟩
    refine ⟨hΩ_open, hΩ_conn, hD_sub, fun f hf => ?_⟩
    obtain ⟨F, hF_diff, hF_eq⟩ := h_ext f hf.differentiableOn
    exact ⟨F, analyticOnNhd_of_differentiableOn_cfg hΩ_open hF_diff, hF_eq⟩

lemma continuousOn_fderiv_of_differentiableOn_cfg {n : ℕ} {U : Set (Fin n → Fin 4 → ℂ)}
    (hU : IsOpen U) {f : (Fin n → Fin 4 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fderiv ℂ f) U := by
  let L := flattenCfgToCLM n
  let Linv := flattenCfgFromCLM n
  let U' : Set (Fin (n * 4) → ℂ) := Linv ⁻¹' U
  have hU' : IsOpen U' := hU.preimage Linv.continuous
  let g : (Fin (n * 4) → ℂ) → ℂ := f ∘ Linv
  have hg : DifferentiableOn ℂ g U' := hf.comp Linv.differentiableOn fun _ hw => hw
  have hdg_cont : ContinuousOn (fderiv ℂ g) U' :=
    Distribution.continuousOn_fderiv_of_differentiableOn hU' hg
  have hcomp_cont : ContinuousOn (fun z => (fderiv ℂ g (L z)).comp L) U := by
    have h_map : Continuous (fun A : (Fin (n * 4) → ℂ) →L[ℂ] ℂ => A.comp L) :=
      ((ContinuousLinearMap.compL ℂ (Fin n → Fin 4 → ℂ) (Fin (n * 4) → ℂ) ℂ).flip L).continuous
    refine h_map.comp_continuousOn (hdg_cont.comp L.continuous.continuousOn fun z hz => ?_)
    change Linv (L z) ∈ U
    simpa [Linv, L] using hz
  refine hcomp_cont.congr fun z hz => ?_
  have hz' : L z ∈ U' := by
    change Linv (L z) ∈ U
    simpa [Linv, L] using hz
  have hdg_at : HasFDerivAt g (fderiv ℂ g (L z)) (L z) :=
    (hg (L z) hz').differentiableAt (hU'.mem_nhds hz') |>.hasFDerivAt
  have hfg_eq : f = g ∘ L := by
    ext w
    simp [g, Linv, L]
  rw [hfg_eq]
  exact (hdg_at.comp z L.hasFDerivAt).fderiv

noncomputable def hartogsDiscIntegral {n : ℕ} (f : (Fin n → Fin 4 → ℂ) → ℂ)
    (γ : (Fin n → Fin 4 → ℂ) → ℂ → (Fin n → Fin 4 → ℂ)) (z : Fin n → Fin 4 → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ u in C(0, 1), (u - 0)⁻¹ • f (γ z u)

lemma hartogsDiscIntegral_eq_intervalIntegral {n : ℕ} (f : (Fin n → Fin 4 → ℂ) → ℂ)
    (γ : (Fin n → Fin 4 → ℂ) → ℂ → (Fin n → Fin 4 → ℂ)) (z : Fin n → Fin 4 → ℂ) :
    hartogsDiscIntegral f γ z =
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

lemma hartogsDiscIntegral_eq_self {n : ℕ} {D : Set (Fin n → Fin 4 → ℂ)}
    {f : (Fin n → Fin 4 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    {γ : (Fin n → Fin 4 → ℂ) → ℂ → (Fin n → Fin 4 → ℂ)} {z : Fin n → Fin 4 → ℂ}
    (hγ_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1))
    (hγ0 : γ z 0 = z) (h_maps : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D) :
    hartogsDiscIntegral f γ z = f z := by
  have h_comp : DifferentiableOn ℂ (fun u => f (γ z u)) (Metric.closedBall (0 : ℂ) 1) :=
    hf.comp hγ_diff fun u hu => h_maps u hu
  have h_cauchy := DifferentiableOn.circleIntegral_sub_inv_smul h_comp
    (Metric.mem_ball_self zero_lt_one)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have h_mul : (∮ u in C(0, 1), (u - 0)⁻¹ * f (γ z u)) =
      (2 * Real.pi * Complex.I : ℂ) * f (γ z 0) := by
    simpa only [smul_eq_mul] using h_cauchy
  dsimp [hartogsDiscIntegral]
  rw [h_mul, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul, hγ0]

lemma differentiableOn_hartogsDiscIntegral {n : ℕ} {D W : Set (Fin n → Fin 4 → ℂ)}
    (hD_open : IsOpen D) (hW_open : IsOpen W)
    {f : (Fin n → Fin 4 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    {γ : (Fin n → Fin 4 → ℂ) → ℂ → (Fin n → Fin 4 → ℂ)}
    (hγ : ContDiff ℂ 1 (Function.uncurry γ))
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
  have hγ_diff : Differentiable ℂ (Function.uncurry γ) := hγ.differentiable one_ne_zero
  have hdγ_cont : Continuous (fderiv ℂ (Function.uncurry γ)) := hγ.continuous_fderiv one_ne_zero
  intro z₀ hz₀
  rcases Metric.nhds_basis_closedBall.mem_iff.mp (hW_open.mem_nhds hz₀) with ⟨δ, hδ, hδ_sub⟩
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let F : (Fin n → Fin 4 → ℂ) → ℝ → ℂ := fun z θ => f (γ z (circleMap 0 1 θ))
  let L₁ : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) × ℂ :=
    (ContinuousLinearMap.id ℂ (Fin n → Fin 4 → ℂ)).prod 0
  let F' : (Fin n → Fin 4 → ℂ) → ℝ → ((Fin n → Fin 4 → ℂ) →L[ℂ] ℂ) :=
    fun z θ => (fderiv ℂ f (γ z (circleMap 0 1 θ))).comp
      ((fderiv ℂ (Function.uncurry γ) (z, circleMap 0 1 θ)).comp L₁)
  have h_mem_D : ∀ z ∈ Metric.closedBall z₀ δ, ∀ θ : ℝ, γ z (circleMap 0 1 θ) ∈ D := by
    intro z hz θ
    refine h_sphere z (hδ_sub hz) (circleMap 0 1 θ) ?_
    rw [Metric.mem_sphere, circleMap, dist_zero_right, zero_add, Complex.ofReal_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  let K : Set ((Fin n → Fin 4 → ℂ) × ℝ) :=
    Metric.closedBall z₀ δ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := (isCompact_closedBall z₀ δ).prod isCompact_Icc
  have hF'_cont_on : ContinuousOn (fun p : (Fin n → Fin 4 → ℂ) × ℝ => F' p.1 p.2) K := by
    let mapG : (Fin n → Fin 4 → ℂ) × ℝ → Fin n → Fin 4 → ℂ :=
      fun p => γ p.1 (circleMap 0 1 p.2)
    have hmapG_cont : Continuous mapG :=
      hγ_diff.continuous.comp
        (continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd))
    have h_fderiv_f_cont : ContinuousOn (fun p : (Fin n → Fin 4 → ℂ) × ℝ =>
        fderiv ℂ f (mapG p)) K :=
      hdf_cont.comp hmapG_cont.continuousOn fun p hp => h_mem_D p.1 hp.1 p.2
    have h_fderiv_g_cont : Continuous (fun p : (Fin n → Fin 4 → ℂ) × ℝ =>
        (fderiv ℂ (Function.uncurry γ) (p.1, circleMap 0 1 p.2)).comp L₁) := by
      have h_pair : Continuous (fun p : (Fin n → Fin 4 → ℂ) × ℝ =>
          fderiv ℂ (Function.uncurry γ) (p.1, circleMap 0 1 p.2)) :=
        hdγ_cont.comp (continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd))
      exact ((ContinuousLinearMap.compL ℂ (Fin n → Fin 4 → ℂ)
        ((Fin n → Fin 4 → ℂ) × ℂ) (Fin n → Fin 4 → ℂ)).flip L₁).continuous.comp h_pair
    have h_comp_op : Continuous (fun P : (((Fin n → Fin 4 → ℂ) →L[ℂ] ℂ) ×
        ((Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ))) => P.1.comp P.2) :=
      (ContinuousLinearMap.compL ℂ (Fin n → Fin 4 → ℂ) (Fin n → Fin 4 → ℂ) ℂ).continuous₂
    exact h_comp_op.comp_continuousOn (h_fderiv_f_cont.prodMk h_fderiv_g_cont.continuousOn)
  rcases hK_comp.exists_bound_of_continuousOn hF'_cont_on with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have h_fin_ioc : MeasureTheory.volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) < ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  have h_bound_int : MeasureTheory.Integrable (fun _ : ℝ => M) μ :=
    MeasureTheory.integrableOn_const (hs := h_fin_ioc.ne)
  have hF_meas : ∀ z ∈ Metric.ball z₀ δ, MeasureTheory.AEStronglyMeasurable (F z) μ := by
    intro z hz
    have h_cont : Continuous (F z) :=
      hf.continuousOn.comp_continuous
        (hγ_diff.continuous.comp (continuous_const.prodMk (continuous_circleMap 0 1)))
        fun θ => h_mem_D z (Metric.ball_subset_closedBall hz) θ
    exact h_cont.aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F z₀) μ := by
    have h_cont : Continuous (F z₀) :=
      hf.continuousOn.comp_continuous
        (hγ_diff.continuous.comp (continuous_const.prodMk (continuous_circleMap 0 1)))
        fun θ => h_mem_D z₀ (Metric.mem_closedBall_self hδ.le) θ
    exact (h_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' z₀) μ := by
    have h_cont : Continuous (F' z₀) := by
      have h_pair_map : Continuous (fun θ : ℝ => γ z₀ (circleMap 0 1 θ)) :=
        hγ_diff.continuous.comp (continuous_const.prodMk (continuous_circleMap 0 1))
      have h_df_cont : Continuous (fun θ : ℝ => fderiv ℂ f (γ z₀ (circleMap 0 1 θ))) :=
        hdf_cont.comp_continuous h_pair_map fun θ =>
          h_mem_D z₀ (Metric.mem_closedBall_self hδ.le) θ
      have h_dg_cont : Continuous (fun θ : ℝ =>
          (fderiv ℂ (Function.uncurry γ) (z₀, circleMap 0 1 θ)).comp L₁) :=
        ((ContinuousLinearMap.compL ℂ (Fin n → Fin 4 → ℂ)
          ((Fin n → Fin 4 → ℂ) × ℂ) (Fin n → Fin 4 → ℂ)).flip L₁).continuous.comp
            (hdγ_cont.comp (continuous_const.prodMk (continuous_circleMap 0 1)))
      exact ((ContinuousLinearMap.compL ℂ (Fin n → Fin 4 → ℂ)
        (Fin n → Fin 4 → ℂ) ℂ).continuous₂.comp (h_df_cont.prodMk h_dg_cont))
    exact h_cont.aestronglyMeasurable
  have h_bound : ∀ᵐ θ ∂μ, ∀ z ∈ Metric.ball z₀ δ, ‖F' z θ‖ ≤ M := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun θ hθ z hz => ?_
    exact (hM₀ (z, θ) ⟨Metric.ball_subset_closedBall hz, Set.Ioc_subset_Icc_self hθ⟩).trans
      (le_max_left M₀ 0)
  have h_diff : ∀ᵐ θ ∂μ, ∀ z ∈ Metric.ball z₀ δ, HasFDerivAt (fun w => F w θ) (F' z θ) z := by
    refine Filter.Eventually.of_forall fun θ z hz => ?_
    have hz_D : γ z (circleMap 0 1 θ) ∈ D := h_mem_D z (Metric.ball_subset_closedBall hz) θ
    have hdf_at : HasFDerivAt f (fderiv ℂ f (γ z (circleMap 0 1 θ))) (γ z (circleMap 0 1 θ)) :=
      (hf (γ z (circleMap 0 1 θ)) hz_D).differentiableAt (hD_open.mem_nhds hz_D) |>.hasFDerivAt
    have hdγ_at : HasFDerivAt (Function.uncurry γ)
        (fderiv ℂ (Function.uncurry γ) (z, circleMap 0 1 θ)) (z, circleMap 0 1 θ) :=
      (hγ_diff (z, circleMap 0 1 θ)).hasFDerivAt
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

theorem isHolomorphicExtensionDomain_union_of_hartogsDisc {n : ℕ}
    {D W B₀ : Set (Fin n → Fin 4 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (h_inter_pre : IsPreconnected (W ∩ D))
    (hB₀_open : IsOpen B₀) (hB₀_ne : B₀.Nonempty) (hB₀_sub : B₀ ⊆ W ∩ D)
    {γ : (Fin n → Fin 4 → ℂ) → ℂ → (Fin n → Fin 4 → ℂ)}
    (hγ : ContDiff ℂ 1 (Function.uncurry γ))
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
    differentiableOn_hartogsDiscIntegral hD_open hW_open hf hγ h_sphere
  have h_agree_B₀ : Set.EqOn G f B₀ := by
    intro z hz
    have hγz_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1) := by
      have h_all : Differentiable ℂ (γ z) :=
        (hγ.differentiable one_ne_zero).comp ((differentiable_const z).prodMk differentiable_id)
      exact h_all.differentiableOn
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

theorem isAnalyticExtensionDomain_union_of_hartogsDisc {n : ℕ}
    {D W B₀ : Set (Fin n → Fin 4 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (h_inter_pre : IsPreconnected (W ∩ D))
    (hB₀_open : IsOpen B₀) (hB₀_ne : B₀.Nonempty) (hB₀_sub : B₀ ⊆ W ∩ D)
    {γ : (Fin n → Fin 4 → ℂ) → ℂ → (Fin n → Fin 4 → ℂ)}
    (hγ : ContDiff ℂ 1 (Function.uncurry γ))
    (hγ0 : ∀ z ∈ B₀, γ z 0 = z)
    (h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D)
    (h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D) :
    IsAnalyticExtensionDomain D (D ∪ W) :=
  (isAnalyticExtensionDomain_iff_isHolomorphicExtensionDomain hD_open).mpr
    (isHolomorphicExtensionDomain_union_of_hartogsDisc hD_open hD_conn hW_open hW_conn
      h_inter_pre hB₀_open hB₀_ne hB₀_sub hγ hγ0 h_sphere h_closed)

lemma extended_tube_rev {n : ℕ} {z : Fin n → Fin 4 → ℂ} (hz : z ∈ extended_tube_n n) :
    (z ∘ Fin.rev) ∈ extended_tube_n n := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, h_eq⟩
  have h_smul_rev : z ∘ Fin.rev = Λ • (w ∘ Fin.rev) := by
    ext i μ
    change z (Fin.rev i) μ = (Λ.val.val *ᵥ w (Fin.rev i)) μ
    exact congrFun (congrFun h_eq (Fin.rev i)) μ |>.symm
  rw [h_smul_rev]
  exact extended_tube_lorentz_invariant n Λ (rev_mem_extended_tube_n n w hw)

theorem extended_tube_rev_iff (n : ℕ) (z : Fin n → Fin 4 → ℂ) :
    (z ∘ Fin.rev) ∈ extended_tube_n n ↔ z ∈ extended_tube_n n := by
  constructor
  · intro h
    have h2 := extended_tube_rev h
    have h_eq : (z ∘ Fin.rev) ∘ Fin.rev = z := by
      ext i μ
      simp [Fin.rev_rev]
    rwa [h_eq] at h2
  · exact extended_tube_rev

def permMidThree (k : Fin 3) : Equiv.Perm (Fin 3) :=
  if k = 0 then Equiv.swap 0 1
  else if k = 1 then 1
  else Equiv.swap 1 2

def extendedTubeBranch3 (k : Fin 3) : Set (Fin 3 → Fin 4 → ℂ) :=
  { z | (z ∘ permMidThree k) ∈ extended_tube_n 3 }

lemma extended_tube_three_swap02_iff (z : Fin 3 → Fin 4 → ℂ) :
    (z ∘ Equiv.swap 0 2) ∈ extended_tube_n 3 ↔ z ∈ extended_tube_n 3 := by
  have h_rev : z ∘ Equiv.swap (0 : Fin 3) 2 = z ∘ Fin.rev := by
    ext i μ
    fin_cases i <;> rfl
  rw [h_rev]
  exact extended_tube_rev_iff 3 z

lemma perm_fin3_eq_branch (π : Equiv.Perm (Fin 3)) :
    (∃ k : Fin 3, π = permMidThree k ∨ π = permMidThree k * Equiv.swap 0 2) := by
  have h_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i => by fin_cases i <;> simp
  rcases h_cases (π 1) with h1 | h1 | h1
  · refine ⟨0, ?_⟩
    rcases h_cases (π 0) with h0 | h0 | h0
    · exact False.elim (by have := π.injective (h0.trans h1.symm); contradiction)
    · left
      apply Equiv.ext
      intro x
      fin_cases x
      · change π 0 = _; rw [h0]; rfl
      · change π 1 = _; rw [h1]; rfl
      · rcases h_cases (π 2) with h2 | h2 | h2
        · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
        · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
        · change π 2 = _; rw [h2]; rfl
    · right
      apply Equiv.ext
      intro x
      fin_cases x
      · change π 0 = _; rw [h0]; rfl
      · change π 1 = _; rw [h1]; rfl
      · rcases h_cases (π 2) with h2 | h2 | h2
        · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
        · change π 2 = _; rw [h2]; rfl
        · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
  · refine ⟨1, ?_⟩
    rcases h_cases (π 0) with h0 | h0 | h0
    · left
      apply Equiv.ext
      intro x
      fin_cases x
      · change π 0 = _; rw [h0]; rfl
      · change π 1 = _; rw [h1]; rfl
      · rcases h_cases (π 2) with h2 | h2 | h2
        · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
        · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
        · change π 2 = _; rw [h2]; rfl
    · exact False.elim (by have := π.injective (h0.trans h1.symm); contradiction)
    · right
      apply Equiv.ext
      intro x
      fin_cases x
      · change π 0 = _; rw [h0]; rfl
      · change π 1 = _; rw [h1]; rfl
      · rcases h_cases (π 2) with h2 | h2 | h2
        · change π 2 = _; rw [h2]; rfl
        · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
        · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
  · refine ⟨2, ?_⟩
    rcases h_cases (π 0) with h0 | h0 | h0
    · left
      apply Equiv.ext
      intro x
      fin_cases x
      · change π 0 = _; rw [h0]; rfl
      · change π 1 = _; rw [h1]; rfl
      · rcases h_cases (π 2) with h2 | h2 | h2
        · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
        · change π 2 = _; rw [h2]; rfl
        · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
    · right
      apply Equiv.ext
      intro x
      fin_cases x
      · change π 0 = _; rw [h0]; rfl
      · change π 1 = _; rw [h1]; rfl
      · rcases h_cases (π 2) with h2 | h2 | h2
        · change π 2 = _; rw [h2]; rfl
        · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
        · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
    · exact False.elim (by have := π.injective (h0.trans h1.symm); contradiction)

theorem mem_permutedExtendedTube_three_iff (z : Fin 3 → Fin 4 → ℂ) :
    z ∈ permutedExtendedTube 3 ↔
      z ∈ extendedTubeBranch3 0 ∨ z ∈ extendedTubeBranch3 1 ∨ z ∈ extendedTubeBranch3 2 := by
  constructor
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
    rcases perm_fin3_eq_branch π with ⟨k, rfl | rfl⟩
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · exact Or.inl hzπ
      · exact Or.inr (Or.inl hzπ)
      · exact Or.inr (Or.inr hzπ)
    · have h_comp : z ∘ (permMidThree k * Equiv.swap (0 : Fin 3) 2) =
          (z ∘ permMidThree k) ∘ Equiv.swap (0 : Fin 3) 2 := rfl
      change z ∘ (permMidThree k * Equiv.swap (0 : Fin 3) 2) ∈ extended_tube_n 3 at hzπ
      rw [h_comp, extended_tube_three_swap02_iff] at hzπ
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk with rfl | rfl | rfl
      · exact Or.inl hzπ
      · exact Or.inr (Or.inl hzπ)
      · exact Or.inr (Or.inr hzπ)
  · rintro (h0 | h1 | h2)
    · exact Set.mem_iUnion.mpr ⟨permMidThree 0, h0⟩
    · exact Set.mem_iUnion.mpr ⟨permMidThree 1, h1⟩
    · exact Set.mem_iUnion.mpr ⟨permMidThree 2, h2⟩

theorem permutedExtendedTube_three_eq_union_branches :
    permutedExtendedTube 3 =
      extendedTubeBranch3 0 ∪ extendedTubeBranch3 1 ∪ extendedTubeBranch3 2 := by
  ext z
  rw [mem_permutedExtendedTube_three_iff]
  simp [Set.mem_union, or_assoc]

def particleMixMap (s : ℝ) (z : Fin 3 → Fin 4 → ℂ) : Fin 3 → Fin 4 → ℂ :=
  fun i => if i = 1 then ((1 - s : ℝ) : ℂ) • z 1 + ((s / 2 : ℝ) : ℂ) • (z 0 + z 2) else z i

def particleMixCLM (s : ℝ) : (Fin 3 → Fin 4 → ℂ) →L[ℂ] (Fin 3 → Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    if i = 1 then
      ((1 - s : ℝ) : ℂ) •
        ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => Fin 4 → ℂ) 1 +
      ((s / 2 : ℝ) : ℂ) •
        (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => Fin 4 → ℂ) 0 +
         ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => Fin 4 → ℂ) 2)
    else ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => Fin 4 → ℂ) i

@[simp]
lemma particleMixCLM_apply (s : ℝ) (z : Fin 3 → Fin 4 → ℂ) :
    particleMixCLM s z = particleMixMap s z := by
  ext i μ
  dsimp [particleMixCLM, particleMixMap]
  split_ifs <;> simp

@[simp]
lemma particleMixMap_zero (z : Fin 3 → Fin 4 → ℂ) :
    particleMixMap 0 z = z := by
  ext i μ
  fin_cases i <;> simp [particleMixMap]

lemma particleMixMap_comp (α β : ℝ) (z : Fin 3 → Fin 4 → ℂ) :
    particleMixMap α (particleMixMap β z) = particleMixMap (α + β - α * β) z := by
  ext i μ
  fin_cases i
  · change particleMixMap α (particleMixMap β z) 0 μ = particleMixMap (α + β - α * β) z 0 μ
    simp [particleMixMap]
  · change particleMixMap α (particleMixMap β z) 1 μ = particleMixMap (α + β - α * β) z 1 μ
    simp only [particleMixMap, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ite_eq_right (by decide : (0 : Fin 3) ≠ 1), ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    push_cast
    ring
  · change particleMixMap α (particleMixMap β z) 2 μ = particleMixMap (α + β - α * β) z 2 μ
    simp only [particleMixMap, ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]

lemma particleMixMap_lorentz_smul (s : ℝ) (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin 3 → Fin 4 → ℂ) :
    particleMixMap s (Λ • z) = Λ • particleMixMap s z := by
  ext i μ
  dsimp [particleMixMap]
  split_ifs
  · change (((1 - s : ℝ) : ℂ) • (Λ.val.val *ᵥ z 1) +
        ((s / 2 : ℝ) : ℂ) • (Λ.val.val *ᵥ z 0 + Λ.val.val *ᵥ z 2)) μ =
      (Λ.val.val *ᵥ (((1 - s : ℝ) : ℂ) • z 1 + ((s / 2 : ℝ) : ℂ) • (z 0 + z 2))) μ
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add]
  · rfl

lemma continuous_uncurry_particleMixMap :
    Continuous (fun p : ℝ × (Fin 3 → Fin 4 → ℂ) => particleMixMap p.1 p.2) := by
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  dsimp [particleMixMap]
  split_ifs
  · have hc1 : Continuous (fun p : ℝ × (Fin 3 → Fin 4 → ℂ) => p.2 1 μ) :=
      (continuous_apply μ).comp ((continuous_apply 1).comp continuous_snd)
    have h1 : Continuous (fun p : ℝ × (Fin 3 → Fin 4 → ℂ) =>
        ((1 - p.1 : ℝ) : ℂ) * p.2 1 μ) :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul hc1
    have hc0 : Continuous (fun p : ℝ × (Fin 3 → Fin 4 → ℂ) => p.2 0 μ) :=
      (continuous_apply μ).comp ((continuous_apply 0).comp continuous_snd)
    have hc2 : Continuous (fun p : ℝ × (Fin 3 → Fin 4 → ℂ) => p.2 2 μ) :=
      (continuous_apply μ).comp ((continuous_apply 2).comp continuous_snd)
    have h2 : Continuous (fun p : ℝ × (Fin 3 → Fin 4 → ℂ) =>
        ((p.1 / 2 : ℝ) : ℂ) * (p.2 0 μ + p.2 2 μ)) :=
      (Complex.continuous_ofReal.comp (continuous_fst.div_const 2)).mul (hc0.add hc2)
    exact h1.add h2
  · exact (continuous_apply μ).comp ((continuous_apply i).comp continuous_snd)

lemma isOpenMap_particleMixMap {s : ℝ} (hs : s ≠ 1) : IsOpenMap (particleMixMap s) := by
  let t : ℝ := -s / (1 - s)
  have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hst : s + t - s * t = 0 := by
    dsimp [t]
    field_simp [hs1]
    ring
  have hts : t + s - t * s = 0 := by
    dsimp [t]
    field_simp [hs1]
    ring
  let H : (Fin 3 → Fin 4 → ℂ) ≃ₜ (Fin 3 → Fin 4 → ℂ) :=
    { toFun := particleMixMap s
      invFun := particleMixMap t
      left_inv := fun z => by rw [particleMixMap_comp, hts, particleMixMap_zero]
      right_inv := fun z => by rw [particleMixMap_comp, hst, particleMixMap_zero]
      continuous_toFun := by
        rw [show particleMixMap s = particleMixCLM s from funext fun z =>
          (particleMixCLM_apply s z).symm]
        exact (particleMixCLM s).continuous
      continuous_invFun := by
        rw [show particleMixMap t = particleMixCLM t from funext fun z =>
          (particleMixCLM_apply t z).symm]
        exact (particleMixCLM t).continuous }
  exact H.isOpenMap

lemma particleMixMap_mem_forward_tube_three {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 3) :
    particleMixMap s z ∈ forward_tube_n 3 := by
  have hd01 : (fun k => -((z 0 - z 1) k).im) ∈ forward_light_cone := hz 0 (by decide)
  have hd12 : (fun k => -((z 1 - z 2) k).im) ∈ forward_light_cone := hz 1 (by decide)
  have h_coeff_nn1 : 0 ≤ 1 - s / 2 := by linarith
  have h_coeff_nn2 : 0 ≤ s / 2 := by linarith
  have h_sum_one1 : (1 - s / 2) + s / 2 = 1 := by ring
  have h_sum_one2 : s / 2 + (1 - s / 2) = 1 := by ring
  intro i hi
  have hi_cases : i = 0 ∨ i = 1 := by omega
  rcases hi_cases with rfl | rfl
  · have him : (fun k => -((particleMixMap s z 0 - particleMixMap s z 1) k).im) =
        (1 - s / 2) • (fun k => -((z 0 - z 1) k).im) +
          (s / 2) • (fun k => -((z 1 - z 2) k).im) := by
      ext k
      have h0 : particleMixMap s z 0 = z 0 := by simp [particleMixMap]
      have h1 : particleMixMap s z 1 =
          ((1 - s : ℝ) : ℂ) • z 1 + ((s / 2 : ℝ) : ℂ) • (z 0 + z 2) := by simp [particleMixMap]
      rw [Pi.sub_apply, h0, h1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Complex.sub_im,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    change (fun k => -((particleMixMap s z 0 - particleMixMap s z 1) k).im) ∈ forward_light_cone
    rw [him]
    exact forward_light_cone_convex hd01 hd12 h_coeff_nn1 h_coeff_nn2 h_sum_one1
  · have him : (fun k => -((particleMixMap s z 1 - particleMixMap s z 2) k).im) =
        (s / 2) • (fun k => -((z 0 - z 1) k).im) +
          (1 - s / 2) • (fun k => -((z 1 - z 2) k).im) := by
      ext k
      have h1 : particleMixMap s z 1 =
          ((1 - s : ℝ) : ℂ) • z 1 + ((s / 2 : ℝ) : ℂ) • (z 0 + z 2) := by simp [particleMixMap]
      have h2 : particleMixMap s z 2 = z 2 := by simp [particleMixMap]
      rw [Pi.sub_apply, h1, h2]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Complex.sub_im,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    change (fun k => -((particleMixMap s z 1 - particleMixMap s z 2) k).im) ∈ forward_light_cone
    rw [him]
    exact forward_light_cone_convex hd01 hd12 h_coeff_nn2 h_coeff_nn1 h_sum_one2

theorem particleMixMap_mem_extended_tube_three {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ extended_tube_n 3) :
    particleMixMap s z ∈ extended_tube_n 3 := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, h_eq⟩
  dsimp only at h_eq
  rw [← h_eq, particleMixMap_lorentz_smul]
  exact Set.mem_iUnion.mpr ⟨Λ, particleMixMap s w,
    particleMixMap_mem_forward_tube_three hs0 hs1 hw, rfl⟩

theorem particleMixMap_one_mem_extended_tube_three {z : Fin 3 → Fin 4 → ℂ}
    (hz : z ∈ pairwiseCutDomain 3) :
    particleMixMap 1 z ∈ extended_tube_n 3 := by
  let u₂ : Fin 2 → Fin 4 → ℂ := ![((2 : ℂ)⁻¹) • (z 0 - z 2), 0]
  have hu₂_cut : complexMinkowskiSq (u₂ 0 - u₂ 1) ∉ nonnegRealRay := by
    intro hray
    have h_diff : u₂ 0 - u₂ 1 = ((2 : ℂ)⁻¹) • (z 0 - z 2) := by
      ext k
      simp [u₂]
    rw [h_diff, complexMinkowskiSq_smul] at hray
    have h_scale : (4 : ℂ) * ((2 : ℂ)⁻¹) ^ 2 = 1 := by norm_num
    let wq : ℂ := ((2 : ℂ)⁻¹) ^ 2 * complexMinkowskiSq (z 0 - z 2)
    have h4 : complexMinkowskiSq (z 0 - z 2) = ((4 : ℝ) : ℂ) * wq := by
      dsimp [wq]
      calc complexMinkowskiSq (z 0 - z 2) = 1 * complexMinkowskiSq (z 0 - z 2) :=
            (one_mul _).symm
        _ = ((4 : ℂ) * ((2 : ℂ)⁻¹) ^ 2) * complexMinkowskiSq (z 0 - z 2) := by rw [h_scale]
        _ = ((4 : ℝ) : ℂ) * (((2 : ℂ)⁻¹) ^ 2 * complexMinkowskiSq (z 0 - z 2)) := by
            push_cast; ring
    have hwq_im : wq.im = 0 := hray.1
    have hwq_re : 0 ≤ wq.re := hray.2
    have hray02 : complexMinkowskiSq (z 0 - z 2) ∈ nonnegRealRay := by
      rw [h4]
      refine ⟨?_, ?_⟩
      · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hwq_im]
        ring
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hwq_im, mul_zero, sub_zero]
        exact mul_nonneg (by norm_num) hwq_re
    exact hz 0 2 (by decide) hray02
  have hu₂_ext : u₂ ∈ extended_tube_n 2 := (mem_extended_tube_two_iff u₂).mpr hu₂_cut
  rcases Set.mem_iUnion.mp hu₂_ext with ⟨Λ, w₂, hw₂, h_eq⟩
  let d : Fin 4 → ℂ := w₂ 0 - w₂ 1
  have hd_cone : (fun k => -(d k).im) ∈ forward_light_cone := hw₂ 0 (by decide)
  have hd_smul : Λ • d = ((2 : ℂ)⁻¹) • (z 0 - z 2) := by
    have h0 : Λ • w₂ 0 = u₂ 0 := congrFun h_eq 0
    have h1 : Λ • w₂ 1 = u₂ 1 := congrFun h_eq 1
    calc Λ • d = Λ • (w₂ 0 - w₂ 1) := rfl
      _ = Λ • w₂ 0 - Λ • w₂ 1 := (complexLorentz_smul_sub Λ (w₂ 0) (w₂ 1)).symm
      _ = u₂ 0 - u₂ 1 := by rw [h0, h1]
      _ = ((2 : ℂ)⁻¹) • (z 0 - z 2) := by ext k; simp [u₂]
  let c₂ : Fin 4 → ℂ := Λ⁻¹ • z 2
  let w₃ : Fin 3 → Fin 4 → ℂ := ![d + (d + c₂), d + c₂, c₂]
  have hw₃_fwd : w₃ ∈ forward_tube_n 3 := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · have hsub : w₃ 0 - w₃ 1 = d := by ext k; simp [w₃]
      change (fun k => -((w₃ 0 - w₃ 1) k).im) ∈ forward_light_cone
      rw [hsub]
      exact hd_cone
    · have hsub : w₃ 1 - w₃ 2 = d := by ext k; simp [w₃]
      change (fun k => -((w₃ 1 - w₃ 2) k).im) ∈ forward_light_cone
      rw [hsub]
      exact hd_cone
  refine Set.mem_iUnion.mpr ⟨Λ, w₃, hw₃_fwd, ?_⟩
  have hΛc₂ : Λ • c₂ = z 2 := smul_inv_smul Λ (z 2)
  have hΛd1 : Λ • (d + c₂) = ((2 : ℂ)⁻¹) • (z 0 + z 2) := by
    change Λ.val.val *ᵥ (d + c₂) = ((2 : ℂ)⁻¹) • (z 0 + z 2)
    rw [Matrix.mulVec_add]
    have hd_e : Λ.val.val *ᵥ d = ((2 : ℂ)⁻¹) • (z 0 - z 2) := hd_smul
    have hc_e : Λ.val.val *ᵥ c₂ = z 2 := hΛc₂
    rw [hd_e, hc_e]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hΛd0 : Λ • (d + (d + c₂)) = z 0 := by
    change Λ.val.val *ᵥ (d + (d + c₂)) = z 0
    rw [Matrix.mulVec_add]
    have hd_e : Λ.val.val *ᵥ d = ((2 : ℂ)⁻¹) • (z 0 - z 2) := hd_smul
    have h1_e : Λ.val.val *ᵥ (d + c₂) = ((2 : ℂ)⁻¹) • (z 0 + z 2) := hΛd1
    rw [hd_e, h1_e]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  ext i μ
  fin_cases i
  · exact congrFun hΛd0 μ
  · have h_rhs : particleMixMap 1 z 1 = ((2 : ℂ)⁻¹) • (z 0 + z 2) := by
      ext k
      simp only [particleMixMap, ↓reduceIte, sub_self, Complex.ofReal_zero, zero_smul,
        zero_add, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    change (Λ • w₃) 1 μ = particleMixMap 1 z 1 μ
    rw [h_rhs]
    exact congrFun hΛd1 μ
  · exact congrFun hΛc₂ μ

def particleMixTube (B : Set (Fin 3 → Fin 4 → ℂ)) (s₀ : ℝ) : Set (Fin 3 → Fin 4 → ℂ) :=
  ⋃ s ∈ Set.Icc (0 : ℝ) s₀, particleMixMap s '' B

lemma isOpen_particleMixTube {B : Set (Fin 3 → Fin 4 → ℂ)} (hB : IsOpen B)
    {s₀ : ℝ} (hs₀_lt : s₀ < 1) :
    IsOpen (particleMixTube B s₀) := by
  refine isOpen_iUnion fun s => isOpen_iUnion fun hs => ?_
  have hs_ne : s ≠ 1 := ne_of_lt (lt_of_le_of_lt hs.2 hs₀_lt)
  exact isOpenMap_particleMixMap hs_ne B hB

lemma subset_particleMixTube_self (B : Set (Fin 3 → Fin 4 → ℂ)) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    B ⊆ particleMixTube B s₀ := by
  intro z hz
  refine Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨⟨le_rfl, hs₀⟩, z, hz, ?_⟩⟩
  exact particleMixMap_zero z

lemma isConnected_particleMixTube {B : Set (Fin 3 → Fin 4 → ℂ)} (hB : IsConnected B)
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    IsConnected (particleMixTube B s₀) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ := hB.nonempty
    exact ⟨b, subset_particleMixTube_self B hs₀ hb⟩
  · have h_img_eq : particleMixTube B s₀ =
        (fun p : ℝ × (Fin 3 → Fin 4 → ℂ) => particleMixMap p.1 p.2) '' (Set.Icc 0 s₀ ×ˢ B) := by
      ext z
      simp only [particleMixTube, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨s, hs, b, hb, rfl⟩
        exact ⟨s, b, ⟨hs, hb⟩, rfl⟩
      · rintro ⟨s, b, ⟨hs, hb⟩, rfl⟩
        exact ⟨s, hs, b, hb, rfl⟩
    rw [h_img_eq]
    have h_prod_pre : IsPreconnected (Set.Icc (0 : ℝ) s₀ ×ˢ B) :=
      (convex_Icc 0 s₀).isPreconnected.prod hB.isPreconnected
    exact h_prod_pre.image _ continuous_uncurry_particleMixMap.continuousOn

private lemma continuous_particleMixMap_left (z : Fin 3 → Fin 4 → ℂ) :
    Continuous (fun α : ℝ => particleMixMap α z) := by
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  dsimp [particleMixMap]
  split_ifs
  · exact ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const)
  · exact continuous_const

lemma isPreconnected_particleMixTube_inter_extendedTube
    {B : Set (Fin 3 → Fin 4 → ℂ)} (hB_pre : IsPreconnected B)
    {s₀ : ℝ} (hs₀_nn : 0 ≤ s₀) (hs₀_lt : s₀ < 1)
    (hs₀_mem : particleMixMap s₀ '' B ⊆ extended_tube_n 3) :
    IsPreconnected (particleMixTube B s₀ ∩ extended_tube_n 3) := by
  let T : Set (Fin 3 → Fin 4 → ℂ) := particleMixTube B s₀ ∩ extended_tube_n 3
  let S₀ : Set (Fin 3 → Fin 4 → ℂ) := particleMixMap s₀ '' B
  have hS₀_pre : IsPreconnected S₀ :=
    hB_pre.image _ (by
      rw [show particleMixMap s₀ = particleMixCLM s₀ from funext fun z =>
        (particleMixCLM_apply s₀ z).symm]
      exact (particleMixCLM s₀).continuous.continuousOn)
  have hS₀_sub : S₀ ⊆ T := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨?_, hs₀_mem ⟨b, hb, rfl⟩⟩
    exact Set.mem_iUnion.mpr ⟨s₀, Set.mem_iUnion.mpr ⟨⟨hs₀_nn, le_rfl⟩, b, hb, rfl⟩⟩
  have h_join : ∀ z ∈ T, ∃ P : Set (Fin 3 → Fin 4 → ℂ),
      IsPreconnected P ∧ z ∈ P ∧ P ⊆ T ∧ (P ∩ S₀).Nonempty := by
    intro z ⟨hz_tube, hz_ext⟩
    rcases Set.mem_iUnion.mp hz_tube with ⟨s, hs_mem⟩
    rcases Set.mem_iUnion.mp hs_mem with ⟨⟨hs_nn, hs_le⟩, b, hb, h_eq⟩
    have h_one_sub_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_lt hs_le hs₀_lt)
    let α₀ : ℝ := (s₀ - s) / (1 - s)
    have hα₀_nn : 0 ≤ α₀ := div_nonneg (sub_nonneg.mpr hs_le) h_one_sub_pos.le
    have hα₀_le : α₀ ≤ 1 := (div_le_one h_one_sub_pos).mpr (by linarith)
    let P : Set (Fin 3 → Fin 4 → ℂ) := (fun α : ℝ => particleMixMap α z) '' Set.Icc 0 α₀
    have h_path_cont : Continuous (fun α : ℝ => particleMixMap α z) :=
      continuous_particleMixMap_left z
    have hP_pre : IsPreconnected P :=
      (convex_Icc 0 α₀).isPreconnected.image _ h_path_cont.continuousOn
    have hzP : z ∈ P := ⟨0, ⟨le_rfl, hα₀_nn⟩, particleMixMap_zero z⟩
    have hα₀_mix : particleMixMap α₀ z = particleMixMap s₀ b := by
      rw [← h_eq, particleMixMap_comp]
      have h_param : α₀ + s - α₀ * s = s₀ := by
        dsimp [α₀]
        field_simp [h_one_sub_pos.ne']
        ring
      rw [h_param]
    have hP_S₀ : (P ∩ S₀).Nonempty :=
      ⟨particleMixMap s₀ b, ⟨α₀, ⟨hα₀_nn, le_rfl⟩, hα₀_mix⟩, ⟨b, hb, rfl⟩⟩
    have hP_sub : P ⊆ T := by
      rintro _ ⟨α, ⟨hα_nn, hα_le⟩, rfl⟩
      have hα_le1 : α ≤ 1 := hα_le.trans hα₀_le
      refine ⟨?_, particleMixMap_mem_extended_tube_three hα_nn hα_le1 hz_ext⟩
      let s' : ℝ := α + s - α * s
      have hs'_nn : 0 ≤ s' := by
        have h_prod : 0 ≤ α * (1 - s) := mul_nonneg hα_nn h_one_sub_pos.le
        dsimp [s']
        linarith
      have hs'_le : s' ≤ s₀ := by
        have h_mul : α * (1 - s) ≤ α₀ * (1 - s) :=
          mul_le_mul_of_nonneg_right hα_le h_one_sub_pos.le
        have h_eq' : α₀ * (1 - s) = s₀ - s := by
          dsimp [α₀]
          field_simp [h_one_sub_pos.ne']
        dsimp [s']
        linarith
      refine Set.mem_iUnion.mpr ⟨s', Set.mem_iUnion.mpr ⟨⟨hs'_nn, hs'_le⟩, b, hb, ?_⟩⟩
      dsimp only
      rw [← h_eq, particleMixMap_comp]
    exact ⟨P, hP_pre, hzP, hP_sub, hP_S₀⟩
  intro U V hU hV hT_sub ⟨zU, hzUT, hzUU⟩ ⟨zV, hzVT, hzVV⟩
  have hS₀_cov : S₀ ⊆ U ∪ V := fun w hw => hT_sub (hS₀_sub hw)
  by_cases hSU : (S₀ ∩ U).Nonempty
  · by_cases hSV : (S₀ ∩ V).Nonempty
    · obtain ⟨w, hwS, hwUV⟩ := hS₀_pre U V hU hV hS₀_cov hSU hSV
      exact ⟨w, hS₀_sub hwS, hwUV⟩
    · have hS₀_sub_U : S₀ ⊆ U := by
        intro w hw
        rcases hS₀_cov hw with hwU | hwV
        · exact hwU
        · exact False.elim (hSV ⟨w, hw, hwV⟩)
      obtain ⟨P, hP_pre, hzVP, hP_sub, ⟨w₀, hw₀P, hw₀S⟩⟩ := h_join zV hzVT
      obtain ⟨w, hwP, hwUV⟩ := hP_pre U V hU hV (hP_sub.trans hT_sub)
        ⟨w₀, hw₀P, hS₀_sub_U hw₀S⟩ ⟨zV, hzVP, hzVV⟩
      exact ⟨w, hP_sub hwP, hwUV⟩
  · have hS₀_sub_V : S₀ ⊆ V := by
      intro w hw
      rcases hS₀_cov hw with hwU | hwV
      · exact False.elim (hSU ⟨w, hw, hwU⟩)
      · exact hwV
    obtain ⟨P, hP_pre, hzUP, hP_sub, ⟨w₀, hw₀P, hw₀S⟩⟩ := h_join zU hzUT
    obtain ⟨w, hwP, hwUV⟩ := hP_pre U V hU hV (hP_sub.trans hT_sub)
      ⟨zU, hzUP, hzUU⟩ ⟨w₀, hw₀P, hS₀_sub_V hw₀S⟩
    exact ⟨w, hP_sub hwP, hwUV⟩

def hartogsTestShell : Set (Fin 1 → Fin 4 → ℂ) :=
  { z | (1 / 2 : ℝ) < ‖z 0 0‖ ∨ 0 < (z 0 1).re }

def hartogsTestBall : Set (Fin 1 → Fin 4 → ℂ) :=
  Metric.ball (0 : Fin 1 → Fin 4 → ℂ) (1 / 4)

lemma isOpen_hartogsTestShell : IsOpen hartogsTestShell := by
  have h1 : IsOpen { z : Fin 1 → Fin 4 → ℂ | (1 / 2 : ℝ) < ‖z 0 0‖ } :=
    isOpen_lt continuous_const
      (continuous_norm.comp ((continuous_apply 0).comp (continuous_apply 0)))
  have h2 : IsOpen { z : Fin 1 → Fin 4 → ℂ | 0 < (z 0 1).re } :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply 1).comp (continuous_apply 0)))
  exact h1.union h2


end

end QFT
