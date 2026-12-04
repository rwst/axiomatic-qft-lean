import QFT.Envelope.Core.Statements
import QFT.Envelope.Core.SpacelikeExtension
import QFT.Envelope.ThreePoint.ConfigLift

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix

namespace QFT

noncomputable section

def kw58ConfigDomain3 : Set (Fin 3 → Fin 4 → ℂ) :=
  invariantMap3 ⁻¹' kw58Domain3

private lemma m6_minkowskiInner_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner (c • u) v = c * minkowskiInner u v := by
  dsimp [minkowskiInner]
  rw [smul_dotProduct, smul_eq_mul]

private lemma m6_minkowskiInner_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner u (c • v) = c * minkowskiInner u v := by
  dsimp [minkowskiInner]
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma m6_minkowskiInner_add_left (u₁ u₂ v : Fin 4 → ℝ) :
    minkowskiInner (u₁ + u₂) v = minkowskiInner u₁ v + minkowskiInner u₂ v := by
  dsimp [minkowskiInner]
  rw [add_dotProduct]

private lemma m6_minkowskiInner_add_right (u v₁ v₂ : Fin 4 → ℝ) :
    minkowskiInner u (v₁ + v₂) = minkowskiInner u v₁ + minkowskiInner u v₂ := by
  dsimp [minkowskiInner]
  rw [Matrix.mulVec_add, dotProduct_add]

private lemma m6_minkowskiInner_symm (u v : Fin 4 → ℝ) :
    minkowskiInner u v = minkowskiInner v u := by
  rw [minkowskiInner_explicit, minkowskiInner_explicit]
  ring

private lemma m6_minkowskiInner_neg_neg (u : Fin 4 → ℝ) :
    minkowskiInner (-u) (-u) = minkowskiInner u u := by
  rw [minkowskiInner_explicit, minkowskiInner_explicit]
  simp only [Pi.neg_apply, neg_mul_neg]

theorem coeReal_totallySpacelike_subset_permutedExtendedTube_three :
    coeReal 3 '' totallySpacelike 3 ⊆ permutedExtendedTube 3 := by
  rintro _ ⟨x, hx, rfl⟩
  have hx01 : minkowskiInner (x 0 - x 1) (x 0 - x 1) < 0 :=
    hx (0 : Fin 3) 1 (Fin.ne_of_val_ne (by norm_num))
  have hx12 : minkowskiInner (x 1 - x 2) (x 1 - x 2) < 0 :=
    hx (1 : Fin 3) 2 (Fin.ne_of_val_ne (by norm_num))
  have hx02 : minkowskiInner (x 0 - x 2) (x 0 - x 2) < 0 :=
    hx (0 : Fin 3) 2 (Fin.ne_of_val_ne (by norm_num))
  have hsw01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := Equiv.swap_apply_left 0 1
  have hsw01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := Equiv.swap_apply_right 0 1
  have hsw01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by norm_num)) (Fin.ne_of_val_ne (by norm_num))
  have hsw12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by norm_num)) (Fin.ne_of_val_ne (by norm_num))
  have hsw12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := Equiv.swap_apply_left 1 2
  have hsw12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := Equiv.swap_apply_right 1 2
  have h_perm_case : ∃ π : Equiv.Perm (Fin 3),
      minkowskiInner ((x ∘ π) 0 - (x ∘ π) 1) ((x ∘ π) 0 - (x ∘ π) 1) < 0 ∧
      minkowskiInner ((x ∘ π) 1 - (x ∘ π) 2) ((x ∘ π) 1 - (x ∘ π) 2) < 0 ∧
      minkowskiInner ((x ∘ π) 0 - (x ∘ π) 2) ((x ∘ π) 0 - (x ∘ π) 2) ≤
        minkowskiInner ((x ∘ π) 0 - (x ∘ π) 1) ((x ∘ π) 0 - (x ∘ π) 1) ∧
      minkowskiInner ((x ∘ π) 0 - (x ∘ π) 2) ((x ∘ π) 0 - (x ∘ π) 2) ≤
        minkowskiInner ((x ∘ π) 1 - (x ∘ π) 2) ((x ∘ π) 1 - (x ∘ π) 2) := by
    by_cases h02_01 : minkowskiInner (x 0 - x 2) (x 0 - x 2) ≤
        minkowskiInner (x 0 - x 1) (x 0 - x 1)
    · by_cases h02_12 : minkowskiInner (x 0 - x 2) (x 0 - x 2) ≤
          minkowskiInner (x 1 - x 2) (x 1 - x 2)
      · exact ⟨1, hx01, hx12, h02_01, h02_12⟩
      · have h12_02 : minkowskiInner (x 1 - x 2) (x 1 - x 2) ≤
            minkowskiInner (x 0 - x 2) (x 0 - x 2) := le_of_not_ge h02_12
        refine ⟨Equiv.swap 0 1, ?_, ?_, ?_, ?_⟩
        · have h_neg : (x ∘ Equiv.swap 0 1) 0 - (x ∘ Equiv.swap 0 1) 1 = -(x 0 - x 1) := by
            ext μ; simp [hsw01_0, hsw01_1]
          rw [h_neg, m6_minkowskiInner_neg_neg]
          exact hx01
        · have h12' : (x ∘ Equiv.swap 0 1) 1 - (x ∘ Equiv.swap 0 1) 2 = x 0 - x 2 := by
            ext μ; simp [hsw01_1, hsw01_2]
          rw [h12']
          exact hx02
        · have h02' : (x ∘ Equiv.swap 0 1) 0 - (x ∘ Equiv.swap 0 1) 2 = x 1 - x 2 := by
            ext μ; simp [hsw01_0, hsw01_2]
          have h01' : (x ∘ Equiv.swap 0 1) 0 - (x ∘ Equiv.swap 0 1) 1 = -(x 0 - x 1) := by
            ext μ; simp [hsw01_0, hsw01_1]
          rw [h02', h01', m6_minkowskiInner_neg_neg]
          exact h12_02.trans h02_01
        · have h02' : (x ∘ Equiv.swap 0 1) 0 - (x ∘ Equiv.swap 0 1) 2 = x 1 - x 2 := by
            ext μ; simp [hsw01_0, hsw01_2]
          have h12' : (x ∘ Equiv.swap 0 1) 1 - (x ∘ Equiv.swap 0 1) 2 = x 0 - x 2 := by
            ext μ; simp [hsw01_1, hsw01_2]
          rw [h02', h12']
          exact h12_02
    · have h01_02 : minkowskiInner (x 0 - x 1) (x 0 - x 1) ≤
          minkowskiInner (x 0 - x 2) (x 0 - x 2) := le_of_not_ge h02_01
      by_cases h01_12 : minkowskiInner (x 0 - x 1) (x 0 - x 1) ≤
          minkowskiInner (x 1 - x 2) (x 1 - x 2)
      · refine ⟨Equiv.swap 1 2, ?_, ?_, ?_, ?_⟩
        · have h01' : (x ∘ Equiv.swap 1 2) 0 - (x ∘ Equiv.swap 1 2) 1 = x 0 - x 2 := by
            ext μ; simp [hsw12_0, hsw12_1]
          rw [h01']
          exact hx02
        · have h_neg : (x ∘ Equiv.swap 1 2) 1 - (x ∘ Equiv.swap 1 2) 2 = -(x 1 - x 2) := by
            ext μ; simp [hsw12_1, hsw12_2]
          rw [h_neg, m6_minkowskiInner_neg_neg]
          exact hx12
        · have h02' : (x ∘ Equiv.swap 1 2) 0 - (x ∘ Equiv.swap 1 2) 2 = x 0 - x 1 := by
            ext μ; simp [hsw12_0, hsw12_2]
          have h01' : (x ∘ Equiv.swap 1 2) 0 - (x ∘ Equiv.swap 1 2) 1 = x 0 - x 2 := by
            ext μ; simp [hsw12_0, hsw12_1]
          rw [h02', h01']
          exact h01_02
        · have h02' : (x ∘ Equiv.swap 1 2) 0 - (x ∘ Equiv.swap 1 2) 2 = x 0 - x 1 := by
            ext μ; simp [hsw12_0, hsw12_2]
          have h12' : (x ∘ Equiv.swap 1 2) 1 - (x ∘ Equiv.swap 1 2) 2 = -(x 1 - x 2) := by
            ext μ; simp [hsw12_1, hsw12_2]
          rw [h02', h12', m6_minkowskiInner_neg_neg]
          exact h01_12
      · have h12_01 : minkowskiInner (x 1 - x 2) (x 1 - x 2) ≤
            minkowskiInner (x 0 - x 1) (x 0 - x 1) := le_of_not_ge h01_12
        refine ⟨Equiv.swap 0 1, ?_, ?_, ?_, ?_⟩
        · have h_neg : (x ∘ Equiv.swap 0 1) 0 - (x ∘ Equiv.swap 0 1) 1 = -(x 0 - x 1) := by
            ext μ; simp [hsw01_0, hsw01_1]
          rw [h_neg, m6_minkowskiInner_neg_neg]
          exact hx01
        · have h12' : (x ∘ Equiv.swap 0 1) 1 - (x ∘ Equiv.swap 0 1) 2 = x 0 - x 2 := by
            ext μ; simp [hsw01_1, hsw01_2]
          rw [h12']
          exact hx02
        · have h02' : (x ∘ Equiv.swap 0 1) 0 - (x ∘ Equiv.swap 0 1) 2 = x 1 - x 2 := by
            ext μ; simp [hsw01_0, hsw01_2]
          have h01' : (x ∘ Equiv.swap 0 1) 0 - (x ∘ Equiv.swap 0 1) 1 = -(x 0 - x 1) := by
            ext μ; simp [hsw01_0, hsw01_1]
          rw [h02', h01', m6_minkowskiInner_neg_neg]
          exact h12_01
        · have h02' : (x ∘ Equiv.swap 0 1) 0 - (x ∘ Equiv.swap 0 1) 2 = x 1 - x 2 := by
            ext μ; simp [hsw01_0, hsw01_2]
          have h12' : (x ∘ Equiv.swap 0 1) 1 - (x ∘ Equiv.swap 0 1) 2 = x 0 - x 2 := by
            ext μ; simp [hsw01_1, hsw01_2]
          rw [h02', h12']
          exact h12_01.trans h01_02
  obtain ⟨π, ha, hb, hca, hcb⟩ := h_perm_case
  let y := x ∘ π
  let a := y 0 - y 1
  let b := y 1 - y 2
  have hab_sum : a + b = y 0 - y 2 := by ext μ; simp [a, b]
  have hy_jost : y ∈ jost_points_n 3 := by
    intro v hv
    let K : Set (Fin 4 → ℝ) :=
      { u | ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ 0 ≤ t₂ ∧ t₁ + t₂ = 1 ∧ t₁ • a + t₂ • b = u }
    have hK_conv : Convex ℝ K := by
      rintro u₁ ⟨s₁, s₂, hs₁, hs₂, hs, rfl⟩ u₂ ⟨t₁, t₂, ht₁, ht₂, ht, rfl⟩ α β hα hβ hαβ
      refine ⟨α * s₁ + β * t₁, α * s₂ + β * t₂, by positivity, by positivity,
        by linear_combination α * hs + β * ht + hαβ, ?_⟩
      ext μ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h_sub_K : jost_differences_n 3 y ⊆ K := by
      rintro u ⟨i, hi, rfl⟩
      fin_cases i
      · exact ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by simp [a]⟩
      · exact ⟨0, 1, le_rfl, zero_le_one, zero_add 1, by simp [b]⟩
      · exact False.elim (by simp at hi)
    have hvK : v ∈ K := convexHull_min h_sub_K hK_conv hv
    rcases hvK with ⟨t₁, t₂, ht₁, ht₂, ht, rfl⟩
    change minkowskiInner (t₁ • a + t₂ • b) (t₁ • a + t₂ • b) < 0
    have h_exp : minkowskiInner (t₁ • a + t₂ • b) (t₁ • a + t₂ • b) =
        t₁ ^ 2 * minkowskiInner a a + 2 * t₁ * t₂ * minkowskiInner a b +
          t₂ ^ 2 * minkowskiInner b b := by
      rw [m6_minkowskiInner_add_left, m6_minkowskiInner_add_right, m6_minkowskiInner_add_right,
        m6_minkowskiInner_smul_left, m6_minkowskiInner_smul_right, m6_minkowskiInner_smul_left,
        m6_minkowskiInner_smul_right, m6_minkowskiInner_smul_left, m6_minkowskiInner_smul_right,
        m6_minkowskiInner_smul_left, m6_minkowskiInner_smul_right, m6_minkowskiInner_symm b a]
      ring
    have h_ab_exp : minkowskiInner (y 0 - y 2) (y 0 - y 2) =
        minkowskiInner a a + 2 * minkowskiInner a b + minkowskiInner b b := by
      rw [← hab_sum, m6_minkowskiInner_add_left, m6_minkowskiInner_add_right,
        m6_minkowskiInner_add_right, m6_minkowskiInner_symm b a]
      ring
    let A : ℝ := -minkowskiInner a a
    let B : ℝ := -minkowskiInner b b
    let C : ℝ := -minkowskiInner (y 0 - y 2) (y 0 - y 2)
    have hA : 0 < A := by dsimp [A]; linarith
    have hB : 0 < B := by dsimp [B]; linarith
    have hCA : A ≤ C := by dsimp [A, C]; linarith
    have hCB : B ≤ C := by dsimp [B, C]; linarith
    have h2ab : 2 * minkowskiInner a b = A + B - C := by
      dsimp [A, B, C]
      linarith [h_ab_exp]
    have h_quad : -(minkowskiInner (t₁ • a + t₂ • b) (t₁ • a + t₂ • b)) =
        t₁ ^ 2 * A + t₂ ^ 2 * B - t₁ * t₂ * (A + B - C) := by
      rw [h_exp]
      linear_combination -t₁ * t₂ * h2ab
    have h_pos_t : 0 < t₁ ^ 2 - t₁ * t₂ + t₂ ^ 2 := by
      have h1 : 4 * (t₁ ^ 2 - t₁ * t₂ + t₂ ^ 2) = 3 * (t₁ - t₂) ^ 2 + (t₁ + t₂) ^ 2 := by ring
      rw [ht, one_pow] at h1
      nlinarith [sq_nonneg (t₁ - t₂)]
    have h_pos_q : 0 < t₁ ^ 2 * A + t₂ ^ 2 * B - t₁ * t₂ * (A + B - C) := by
      by_cases hAB : A ≤ B
      · have h_id : t₁ ^ 2 * A + t₂ ^ 2 * B - t₁ * t₂ * (A + B - C) =
            A * (t₁ ^ 2 - t₁ * t₂ + t₂ ^ 2) + t₂ ^ 2 * (B - A) + t₁ * t₂ * (C - B) := by ring
        rw [h_id]
        nlinarith [mul_nonneg ht₁ ht₂, sq_nonneg t₂]
      · have hBA : B ≤ A := le_of_not_ge hAB
        have h_id : t₁ ^ 2 * A + t₂ ^ 2 * B - t₁ * t₂ * (A + B - C) =
            B * (t₁ ^ 2 - t₁ * t₂ + t₂ ^ 2) + t₁ ^ 2 * (A - B) + t₁ * t₂ * (C - A) := by ring
        rw [h_id]
        nlinarith [mul_nonneg ht₁ ht₂, sq_nonneg t₁]
    linarith
  have hy_et : coeReal 3 y ∈ extended_tube_n 3 :=
    (jost_theorem 3 y (by norm_num)).mp hy_jost
  exact Set.mem_iUnion.mpr ⟨π, hy_et⟩

private def revPerm3 : Equiv.Perm (Fin 3) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

private lemma permInversions_revPerm3 : permInversions revPerm3 = 3 := by
  have hS : Finset.univ.filter (fun ij : Fin 3 × Fin 3 =>
      ij.1 < ij.2 ∧ revPerm3 ij.2 < revPerm3 ij.1) = {(0, 1), (0, 2), (1, 2)} := by
    ext ⟨i, j⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, revPerm3, Equiv.coe_fn_mk,
      Fin.rev_lt_rev, and_self, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [Fin.ext_iff]
  dsimp [permInversions]
  rw [hS, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_singleton]

private def coeRealLinearMap3 : (Fin 3 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → Fin 4 → ℂ) where
  toFun := coeReal 3
  map_add' x y := by ext i μ; simp [coeReal]
  map_smul' c x := by ext i μ; simp [coeReal]

private def coeRealCLM3 : (Fin 3 → Fin 4 → ℝ) →L[ℝ] (Fin 3 → Fin 4 → ℂ) :=
  coeRealLinearMap3.toContinuousLinearMap

private lemma coeReal_poincareAct3 (a : Fin 4 → ℝ) (A : SL2C) (x : Fin 3 → Fin 4 → ℝ) :
    coeReal 3 (fun i => poincareAct a A (x i)) =
      fun i => (spinorPhi (A, sl2cConjHom A) • coeReal 3 x) i + fun μ => (a μ : ℂ) := by
  ext i μ
  change (((lorentzOfSL2C A).mulVec (x i) + a) μ : ℂ) =
    ((spinorPhi (A, Geometry.MatrixAnalysis.sl2c_conj A)).val.val *ᵥ coeReal 3 x i) μ + (a μ : ℂ)
  rw [← lorentzOfSL2C_map A]
  simp only [Pi.add_apply, Complex.ofReal_add, Matrix.mulVec, dotProduct, Matrix.map_apply,
    coeReal, Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

theorem kw58ConfigDomain3_properties :
    IsOpen kw58ConfigDomain3 ∧
    IsConnected kw58ConfigDomain3 ∧
    IsDomainOfHolomorphy kw58ConfigDomain3 ∧
    permutedExtendedTube 3 ⊆ kw58ConfigDomain3 ∧
    kw58ConfigDomain3 ⊆ pairwiseCutDomain 3 ∧
    coeReal 3 '' totallySpacelike 3 ⊆ kw58ConfigDomain3 ∧
    (∀ c : Fin 4 → ℂ, ∀ z ∈ kw58ConfigDomain3, (fun i => z i + c) ∈ kw58ConfigDomain3) ∧
    (∀ Λ : SpecialSpecialComplexLorentzGroup, ∀ z ∈ kw58ConfigDomain3,
      (Λ • z) ∈ kw58ConfigDomain3) ∧
    (∀ π : Equiv.Perm (Fin 3), ∀ z ∈ kw58ConfigDomain3, (z ∘ π) ∈ kw58ConfigDomain3) := by
  have h_ext := isHolomorphicExtensionDomain_permutedExtendedTube3_preimage_kw58Domain3
  refine ⟨h_ext.1, h_ext.2.1, isDomainOfHolomorphy_preimage_kw58Domain3, h_ext.2.2.1,
    fun z hz => (mem_pairwiseCutDomain_three_iff z).mpr (kw58Domain3_subset_invariantCutDomain3 hz),
    coeReal_totallySpacelike_subset_permutedExtendedTube_three.trans h_ext.2.2.1,
    fun c z hz => ?_, fun Λ z hz => ?_, fun π z hz => ?_⟩
  · change invariantMap3 (fun i => z i + c) ∈ kw58Domain3
    rwa [invariantMap3_add_const]
  · change invariantMap3 (Λ • z) ∈ kw58Domain3
    rwa [invariantMap3_lorentz_invariant]
  · change invariantMap3 (z ∘ π) ∈ kw58Domain3
    rw [invariantMap3_perm]
    exact kw58Domain3_perm_invariant π hz

theorem wightman_threePoint_spinor_extension_kw58
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 3 η (spinor_H_ext R W E)) :
    ∃ F : (Fin 3 → ι) → (Fin 3 → Fin 4 → ℂ) → ℂ,
      (∀ α : Fin 3 → ι, AnalyticOnNhd ℂ (F α) kw58ConfigDomain3) ∧
      (∀ α : Fin 3 → ι,
        Set.EqOn (F α) (wightmanPermutedTubeExt R W η E 3 α) (permutedExtendedTube 3)) ∧
      (∀ α : Fin 3 → ι, ∀ z ∈ forward_tube_n 3, F α z = E.H 3 α z) ∧
      (∀ (α : Fin 3 → ι) (G : (Fin 3 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G kw58ConfigDomain3 →
        Set.EqOn G (wightmanPermutedTubeExt R W η E 3 α) (permutedExtendedTube 3) →
        Set.EqOn G (F α) kw58ConfigDomain3) ∧
      (∀ (g : SL2C × SL2C) (α : Fin 3 → ι), ∀ z ∈ kw58ConfigDomain3,
        F α (spinorPhi g • z) =
          ∑ β : Fin 3 → ι, (∏ i : Fin 3, R.σ g (α i) (β i)) * F β z) ∧
      (∀ (c : Fin 4 → ℂ) (α : Fin 3 → ι), ∀ z ∈ kw58ConfigDomain3,
        F α (fun i => z i + c) = F α z) ∧
      (∀ (π : Equiv.Perm (Fin 3)) (α : Fin 3 → ι), ∀ z ∈ kw58ConfigDomain3,
        F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z) ∧
      (∀ (α : Fin 3 → ι), ∀ z ∈ kw58ConfigDomain3,
        F α (-(z ∘ Fin.rev)) =
          η ^ 3 * ∑ β : Fin 3 → ι, (∏ i : Fin 3, R.σ (-1, 1) (α i) (β i)) *
            F (β ∘ Fin.rev) z) ∧
      (∀ α : Fin 3 → ι,
        AnalyticOnNhd ℝ (fun x : Fin 3 → Fin 4 → ℝ => F α (coeReal 3 x)) (totallySpacelike 3)) ∧
      (∀ (α : Fin 3 → ι) (G : (Fin 3 → Fin 4 → ℝ) → ℂ) (U : Set (Fin 3 → Fin 4 → ℝ)),
        AnalyticOnNhd ℝ G (totallySpacelike 3) →
        IsOpen U → U.Nonempty → U ⊆ totallySpacelike 3 →
        Set.EqOn G (fun x => F α (coeReal 3 x)) U →
        Set.EqOn G (fun x => F α (coeReal 3 x)) (totallySpacelike 3)) ∧
      (∀ (a : Fin 4 → ℝ) (A : SL2C) (α : Fin 3 → ι), ∀ x ∈ totallySpacelike 3,
        F α (coeReal 3 (fun i => poincareAct a A (x i))) =
          ∑ β : Fin 3 → ι, (∏ i : Fin 3, R.rep A (α i) (β i)) * F β (coeReal 3 x)) ∧
      (∀ (α : Fin 3 → ι) (f : SchwartzMap (Fin 3 → Fin 4 → ℝ) ℂ),
        HasCompactSupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) →
        tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 3 →
        W 3 α f = ∫ x : Fin 3 → Fin 4 → ℝ, F α (coeReal 3 x) * f x) ∧
      (∀ (π : Equiv.Perm (Fin 3)) (α : Fin 3 → ι)
          (f f' : SchwartzMap (Fin 3 → Fin 4 → ℝ) ℂ),
        HasCompactSupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) →
        tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 3 →
        (∀ x : Fin 3 → Fin 4 → ℝ, f' (x ∘ π) = f x) →
        W 3 α f = η ^ permInversions π * W 3 (α ∘ π) f') := by
  have h_ext := isHolomorphicExtensionDomain_permutedExtendedTube3_preimage_kw58Domain3
  obtain ⟨h_open, h_conn, _, h_pet_sub, _, h_ts_sub, h_add, h_lor, h_perm⟩ :=
    kw58ConfigDomain3_properties
  have h_lift : ∀ α : Fin 3 → ι, ∃ F_α : (Fin 3 → Fin 4 → ℂ) → ℂ,
      DifferentiableOn ℂ F_α kw58ConfigDomain3 ∧
      Set.EqOn F_α (wightmanPermutedTubeExt R W η E 3 α) (permutedExtendedTube 3) := fun α =>
    h_ext.2.2.2 (wightmanPermutedTubeExt R W η E 3 α)
      (differentiableOn_wightmanPermutedTubeExt R W hη E h_cov hperm α)
  choose F hF_diff hF_eq_pet using h_lift
  have hF_an : ∀ α : Fin 3 → ι, AnalyticOnNhd ℂ (F α) kw58ConfigDomain3 := fun α =>
    analyticOnNhd_of_differentiableOn_cfg h_open (hF_diff α)
  have hF_fwd : ∀ α : Fin 3 → ι, ∀ z ∈ forward_tube_n 3, F α z = E.H 3 α z := fun α z hz => by
    rw [hF_eq_pet α (forward_tube_subset_permutedExtendedTube 3 hz)]
    exact wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hz
  have hF_uniq : ∀ (α : Fin 3 → ι) (G : (Fin 3 → Fin 4 → ℂ) → ℂ),
      DifferentiableOn ℂ G kw58ConfigDomain3 →
      Set.EqOn G (wightmanPermutedTubeExt R W η E 3 α) (permutedExtendedTube 3) →
      Set.EqOn G (F α) kw58ConfigDomain3 := fun α G hG_diff hG_eq =>
    holomorphicExtension_unique h_open h_conn.isPreconnected
      (isOpen_permutedExtendedTube 3) (isConnected_permutedExtendedTube 3).nonempty
      h_pet_sub hG_diff (hF_diff α) hG_eq (hF_eq_pet α)
  have hF_lor : ∀ (g : SL2C × SL2C) (α : Fin 3 → ι), ∀ z ∈ kw58ConfigDomain3,
      F α (spinorPhi g • z) = ∑ β : Fin 3 → ι, (∏ i : Fin 3, R.σ g (α i) (β i)) * F β z := by
    intro g α z hz
    let L : (Fin 3 → Fin 4 → ℂ) → (Fin 3 → Fin 4 → ℂ) := fun w => spinorPhi g • w
    have hL_diff : Differentiable ℂ L := (lorentzCfgCLM 3 (spinorPhi g)).differentiable
    let G₁ : (Fin 3 → Fin 4 → ℂ) → ℂ := fun w => F α (L w)
    let G₂ : (Fin 3 → Fin 4 → ℂ) → ℂ :=
      fun w => ∑ β : Fin 3 → ι, (∏ i : Fin 3, R.σ g (α i) (β i)) * F β w
    have hG₁_diff : DifferentiableOn ℂ G₁ kw58ConfigDomain3 :=
      (hF_diff α).comp hL_diff.differentiableOn (fun w hw => h_lor (spinorPhi g) w hw)
    have hG₂_diff : DifferentiableOn ℂ G₂ kw58ConfigDomain3 :=
      DifferentiableOn.fun_sum fun β _ => (hF_diff β).const_mul _
    have h_on_pet : Set.EqOn G₁ G₂ (permutedExtendedTube 3) := by
      intro w hw
      have hwg : spinorPhi g • w ∈ permutedExtendedTube 3 :=
        permutedExtendedTube_lorentz_invariant 3 (spinorPhi g) hw
      dsimp [G₁, G₂, L]
      rw [hF_eq_pet α hwg, wightmanPermutedTubeExt_complexCovariant R W hη E h_cov hperm g α hw]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hF_eq_pet β hw]
    exact holomorphicExtension_unique h_open h_conn.isPreconnected
      (isOpen_permutedExtendedTube 3) (isConnected_permutedExtendedTube 3).nonempty
      h_pet_sub hG₁_diff hG₂_diff h_on_pet (fun _ _ => rfl) hz
  have hF_trans : ∀ (c : Fin 4 → ℂ) (α : Fin 3 → ι), ∀ z ∈ kw58ConfigDomain3,
      F α (fun i => z i + c) = F α z := by
    intro c α z hz
    let T : (Fin 3 → Fin 4 → ℂ) → (Fin 3 → Fin 4 → ℂ) := fun w i => w i + c
    have hT_diff : Differentiable ℂ T :=
      differentiable_pi.mpr fun i => (differentiable_apply i).add (differentiable_const c)
    let G₁ : (Fin 3 → Fin 4 → ℂ) → ℂ := fun w => F α (T w)
    have hG₁_diff : DifferentiableOn ℂ G₁ kw58ConfigDomain3 :=
      (hF_diff α).comp hT_diff.differentiableOn (fun w hw => h_add c w hw)
    have h_on_pet : Set.EqOn G₁ (F α) (permutedExtendedTube 3) := by
      intro w hw
      have hwc : T w ∈ permutedExtendedTube 3 := permutedExtendedTube_add_const 3 c hw
      dsimp [G₁, T]
      rw [hF_eq_pet α hwc, wightmanPermutedTubeExt_add_const R W hη E h_cov h_tr hperm α c hw,
        ← hF_eq_pet α hw]
    exact holomorphicExtension_unique h_open h_conn.isPreconnected
      (isOpen_permutedExtendedTube 3) (isConnected_permutedExtendedTube 3).nonempty
      h_pet_sub hG₁_diff (hF_diff α) h_on_pet (fun _ _ => rfl) hz
  have hF_perm : ∀ (π : Equiv.Perm (Fin 3)) (α : Fin 3 → ι), ∀ z ∈ kw58ConfigDomain3,
      F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z := by
    intro π α z hz
    let P : (Fin 3 → Fin 4 → ℂ) → (Fin 3 → Fin 4 → ℂ) := fun w => w ∘ π
    have hP_diff : Differentiable ℂ P :=
      differentiable_pi.mpr fun i => differentiable_apply (π i)
    let G₁ : (Fin 3 → Fin 4 → ℂ) → ℂ := fun w => F (α ∘ π) (P w)
    let G₂ : (Fin 3 → Fin 4 → ℂ) → ℂ := fun w => η ^ permInversions π * F α w
    have hG₁_diff : DifferentiableOn ℂ G₁ kw58ConfigDomain3 :=
      (hF_diff (α ∘ π)).comp hP_diff.differentiableOn (fun w hw => h_perm π w hw)
    have hG₂_diff : DifferentiableOn ℂ G₂ kw58ConfigDomain3 := (hF_diff α).const_mul _
    have h_on_pet : Set.EqOn G₁ G₂ (permutedExtendedTube 3) := by
      intro w hw
      have hwπ : w ∘ π ∈ permutedExtendedTube 3 := permutedExtendedTube_perm_invariant 3 π hw
      dsimp [G₁, G₂, P]
      rw [hF_eq_pet (α ∘ π) hwπ, hF_eq_pet α hw]
      exact wightmanPermutedTubeExt_perm R W hη E hperm π α hw
    exact holomorphicExtension_unique h_open h_conn.isPreconnected
      (isOpen_permutedExtendedTube 3) (isConnected_permutedExtendedTube 3).nonempty
      h_pet_sub hG₁_diff hG₂_diff h_on_pet (fun _ _ => rfl) hz
  have hF_pct : ∀ (α : Fin 3 → ι), ∀ z ∈ kw58ConfigDomain3,
      F α (-(z ∘ Fin.rev)) =
        η ^ 3 * ∑ β : Fin 3 → ι, (∏ i : Fin 3, R.σ (-1, 1) (α i) (β i)) * F (β ∘ Fin.rev) z := by
    intro α z hz
    have hz_rev : z ∘ Fin.rev ∈ kw58ConfigDomain3 := h_perm revPerm3 z hz
    rw [← spinorPhi_neg_one_one_smul 3 (z ∘ Fin.rev), hF_lor (-1, 1) α (z ∘ Fin.rev) hz_rev,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hβ_eq : (β ∘ Fin.rev) ∘ ⇑revPerm3 = β := by ext i; simp [revPerm3, Fin.rev_rev]
    have hperm_rev := hF_perm revPerm3 (β ∘ Fin.rev) z hz
    rw [hβ_eq, permInversions_revPerm3] at hperm_rev
    change (∏ i : Fin 3, R.σ (-1, 1) (α i) (β i)) * F β (z ∘ ⇑revPerm3) = _
    rw [hperm_rev]
    ring
  have hF_realAn : ∀ α : Fin 3 → ι,
      AnalyticOnNhd ℝ (fun x : Fin 3 → Fin 4 → ℝ => F α (coeReal 3 x)) (totallySpacelike 3) :=
    fun α x hx => by
      have hC : AnalyticAt ℂ (F α) (coeRealCLM3 x) :=
        hF_an α (coeReal 3 x) (h_ts_sub ⟨x, hx, rfl⟩)
      exact hC.restrictScalars.comp (coeRealCLM3.analyticAt x)
  have hF_realUniq : ∀ (α : Fin 3 → ι) (G : (Fin 3 → Fin 4 → ℝ) → ℂ)
      (U : Set (Fin 3 → Fin 4 → ℝ)),
      AnalyticOnNhd ℝ G (totallySpacelike 3) →
      IsOpen U → U.Nonempty → U ⊆ totallySpacelike 3 →
      Set.EqOn G (fun x => F α (coeReal 3 x)) U →
      Set.EqOn G (fun x => F α (coeReal 3 x)) (totallySpacelike 3) := by
    intro α G U hG_an hU_open hU_ne hU_sub hG_eq
    obtain ⟨x₀, hx₀⟩ := hU_ne
    have hev : G =ᶠ[𝓝 x₀] fun x => F α (coeReal 3 x) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hx₀) hG_eq
    exact hG_an.eqOn_of_preconnected_of_eventuallyEq (hF_realAn α)
      (isConnected_totallySpacelike 3).isPreconnected (hU_sub hx₀) hev
  have hF_poincare : ∀ (a : Fin 4 → ℝ) (A : SL2C) (α : Fin 3 → ι), ∀ x ∈ totallySpacelike 3,
      F α (coeReal 3 (fun i => poincareAct a A (x i))) =
        ∑ β : Fin 3 → ι, (∏ i : Fin 3, R.rep A (α i) (β i)) * F β (coeReal 3 x) := by
    intro a A α x hx
    have hx_mem : coeReal 3 x ∈ kw58ConfigDomain3 := h_ts_sub ⟨x, hx, rfl⟩
    have hAx_mem : spinorPhi (A, sl2cConjHom A) • coeReal 3 x ∈ kw58ConfigDomain3 :=
      h_lor (spinorPhi (A, sl2cConjHom A)) (coeReal 3 x) hx_mem
    rw [coeReal_poincareAct3 a A x,
      hF_trans (fun μ => (a μ : ℂ)) α _ hAx_mem,
      hF_lor (A, sl2cConjHom A) α (coeReal 3 x) hx_mem]
    rfl
  have hF_bdy : ∀ (α : Fin 3 → ι) (f : SchwartzMap (Fin 3 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 3 →
      W 3 α f = ∫ x : Fin 3 → Fin 4 → ℝ, F α (coeReal 3 x) * f x := by
    intro α f hf_supp hf_tsupp
    exact W_eq_integral_of_continuousOn_ext E h_open
      ((forward_tube_subset_permutedExtendedTube 3).trans h_pet_sub)
      (hF_an α).continuousOn (hF_fwd α) f hf_supp
      ((Set.image_mono hf_tsupp).trans h_ts_sub)
  have hF_micro : ∀ (π : Equiv.Perm (Fin 3)) (α : Fin 3 → ι)
      (f f' : SchwartzMap (Fin 3 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 3 →
      (∀ x : Fin 3 → Fin 4 → ℝ, f' (x ∘ π) = f x) →
      W 3 α f = η ^ permInversions π * W 3 (α ∘ π) f' := by
    intro π α f f' hf_supp hf_tsupp hff'
    have hf'_eq : (f' : (Fin 3 → Fin 4 → ℝ) → ℂ) =
        (f : (Fin 3 → Fin 4 → ℝ) → ℂ) ∘ ⇑(permCoordCLE 3 π⁻¹).toHomeomorph := by
      ext y
      have hy : (y ∘ ⇑π⁻¹) ∘ ⇑π = y := by ext i μ; simp
      have h := hff' (y ∘ ⇑π⁻¹)
      rw [hy] at h
      exact h
    have hf'_supp : HasCompactSupport (f' : (Fin 3 → Fin 4 → ℝ) → ℂ) := by
      rw [hf'_eq]
      exact hf_supp.comp_homeomorph (permCoordCLE 3 π⁻¹).toHomeomorph
    have hf'_tsupp : tsupport (f' : (Fin 3 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 3 := by
      intro y hy
      rw [hf'_eq] at hy
      have hy_in : y ∘ ⇑π⁻¹ ∈ tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) :=
        mem_tsupport_of_comp_continuous (permCoordCLE 3 π⁻¹).continuous hy
      have hts := totallySpacelike_perm (hf_tsupp hy_in) π
      have hy_back : (y ∘ ⇑π⁻¹) ∘ ⇑π = y := by ext i μ; simp
      rwa [hy_back] at hts
    rw [hF_bdy α f hf_supp hf_tsupp, hF_bdy (α ∘ π) f' hf'_supp hf'_tsupp,
      ← integral_comp_perm 3 π (fun y => F (α ∘ π) (coeReal 3 y) * f' y),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ)
    · have hx_mem : coeReal 3 x ∈ kw58ConfigDomain3 := h_ts_sub ⟨x, hf_tsupp hx, rfl⟩
      have hcoe_π : coeReal 3 (x ∘ π) = coeReal 3 x ∘ π := rfl
      rw [hcoe_π, hF_perm π α (coeReal 3 x) hx_mem, hff' x]
      have hη_sq : η ^ permInversions π * η ^ permInversions π = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        rcases hη with rfl | rfl <;> norm_num
      calc F α (coeReal 3 x) * f x
          = (η ^ permInversions π * η ^ permInversions π) * (F α (coeReal 3 x) * f x) := by
            rw [hη_sq, one_mul]
        _ = η ^ permInversions π * (η ^ permInversions π * F α (coeReal 3 x) * f x) := by
            ring
    · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hff' x, hfx]
      simp
  exact ⟨F, hF_an, hF_eq_pet, hF_fwd, hF_uniq, hF_lor, hF_trans, hF_perm, hF_pct,
    hF_realAn, hF_realUniq, hF_poincare, hF_bdy, hF_micro⟩

theorem freeKG_threePoint_kw58_extension {m : ℝ} (hm : 0 < m) :
    (∀ α : Fin 3 → Unit,
      AnalyticOnNhd ℂ (freeKGCutExt m hm 3 α) kw58ConfigDomain3 ∧
      Set.EqOn (freeKGCutExt m hm 3 α)
        (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) 3 α)
        (permutedExtendedTube 3) ∧
      (∀ z ∈ forward_tube_n 3,
        freeKGCutExt m hm 3 α z = (freeKGTubeExtension m hm).H 3 α z) ∧
      (∀ (G : (Fin 3 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G kw58ConfigDomain3 →
        Set.EqOn G
          (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) 3 α)
          (permutedExtendedTube 3) →
        Set.EqOn G (freeKGCutExt m hm 3 α) kw58ConfigDomain3)) ∧
    (∀ (g : SL2C × SL2C) (α : Fin 3 → Unit), ∀ z ∈ kw58ConfigDomain3,
      freeKGCutExt m hm 3 α (spinorPhi g • z) =
        ∑ β : Fin 3 → Unit, (∏ i : Fin 3, trivialRep.σ g (α i) (β i)) *
          freeKGCutExt m hm 3 β z) ∧
    (∀ (c : Fin 4 → ℂ) (α : Fin 3 → Unit), ∀ z ∈ kw58ConfigDomain3,
      freeKGCutExt m hm 3 α (fun i => z i + c) = freeKGCutExt m hm 3 α z) ∧
    (∀ (π : Equiv.Perm (Fin 3)) (α : Fin 3 → Unit), ∀ z ∈ kw58ConfigDomain3,
      freeKGCutExt m hm 3 (α ∘ π) (z ∘ π) =
        (1 : ℂ) ^ permInversions π * freeKGCutExt m hm 3 α z) ∧
    (∀ (α : Fin 3 → Unit), ∀ z ∈ kw58ConfigDomain3,
      freeKGCutExt m hm 3 α (-(z ∘ Fin.rev)) =
        (1 : ℂ) ^ 3 * ∑ β : Fin 3 → Unit,
          (∏ i : Fin 3, trivialRep.σ (-1, 1) (α i) (β i)) *
            freeKGCutExt m hm 3 (β ∘ Fin.rev) z) ∧
    (∀ (α : Fin 3 → Unit) (f : SchwartzMap (Fin 3 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 3 →
      freeKGW m hm 3 α f =
        ∫ x : Fin 3 → Fin 4 → ℝ, freeKGCutExt m hm 3 α (coeReal 3 x) * f x) := by
  have hperm : ExtendedTubePermLocalityAt 3 1
      (spinor_H_ext trivialRep (freeKGW m hm) (freeKGTubeExtension m hm)) :=
    (extendedTubePermLocality_iff_forall 1 _).mp (freeKG_extendedTubePermLocality hm) 3
  obtain ⟨F, _, _, hF_fwd, hF_uniq, hF_lor, hF_trans, hF_perm, hF_pct, _, _, _, hF_bdy, _⟩ :=
    wightman_threePoint_spinor_extension_kw58 trivialRep (freeKGW m hm) (Or.inl rfl)
      (freeKGTubeExtension m hm) (freeKGTubeCovariant hm)
      (freeKGTubeTranslationInvariant hm) hperm
  have hsum := (freeKG_freeDirac_holomorphyEnvelope_summary hm).2.2.1 3
  obtain ⟨_, _, _, hpet_kw, hkw_cut, hts_sub, hkw_add, hkw_lor, hkw_perm⟩ :=
    kw58ConfigDomain3_properties
  have hF_eq : ∀ α : Fin 3 → Unit,
      Set.EqOn (F α) (freeKGCutExt m hm 3 α) kw58ConfigDomain3 := fun α z hz =>
    (hF_uniq α (freeKGCutExt m hm 3 α) ((hsum α).1.mono hkw_cut).differentiableOn
      (hsum α).2 hz).symm
  refine ⟨fun α => ⟨(hsum α).1.mono hkw_cut, (hsum α).2,
      fun z hz => by
        rw [← hF_eq α (hpet_kw (forward_tube_subset_permutedExtendedTube 3 hz))]
        exact hF_fwd α z hz,
      fun G hG_diff hG_eq z hz => (hF_uniq α G hG_diff hG_eq hz).trans (hF_eq α hz)⟩,
    fun g α z hz => by
      have hz' : spinorPhi g • z ∈ kw58ConfigDomain3 := hkw_lor (spinorPhi g) z hz
      rw [← hF_eq α hz', hF_lor g α z hz]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hF_eq β hz],
    fun c α z hz => by
      have hz' : (fun i => z i + c) ∈ kw58ConfigDomain3 := hkw_add c z hz
      rw [← hF_eq α hz', ← hF_eq α hz, hF_trans c α z hz],
    fun π α z hz => by
      have hz' : (z ∘ π) ∈ kw58ConfigDomain3 := hkw_perm π z hz
      rw [← hF_eq (α ∘ π) hz', ← hF_eq α hz, hF_perm π α z hz],
    fun α z hz => by
      have hz_rev : z ∘ Fin.rev ∈ kw58ConfigDomain3 := hkw_perm revPerm3 z hz
      have hneg : -(z ∘ Fin.rev) = spinorPhi (-1, 1) • (z ∘ Fin.rev) :=
        (spinorPhi_neg_one_one_smul 3 (z ∘ Fin.rev)).symm
      have hneg_mem : -(z ∘ Fin.rev) ∈ kw58ConfigDomain3 := by
        rw [hneg]
        exact hkw_lor (spinorPhi (-1, 1)) (z ∘ Fin.rev) hz_rev
      rw [← hF_eq α hneg_mem, hF_pct α z hz]
      refine congrArg ((1 : ℂ) ^ 3 * ·) ?_
      refine Finset.sum_congr rfl fun β _ => ?_
      exact congrArg (fun v => (∏ i : Fin 3, trivialRep.σ (-1, 1) (α i) (β i)) * v)
        (hF_eq (β ∘ Fin.rev) hz),
    fun α f hsupp hts => by
      rw [hF_bdy α f hsupp hts]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ)
      · rw [hF_eq α (hts_sub ⟨x, hts hx, rfl⟩)]
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hfx, mul_zero, mul_zero]⟩

theorem freeDirac_threePoint_kw58_extension {m : ℝ} (hm : 0 < m) :
    (∀ β : Fin 3 → Fin 2 ⊕ Fin 2,
      AnalyticOnNhd ℂ (freeDiracCutExt m hm 3 β) kw58ConfigDomain3 ∧
      Set.EqOn (freeDiracCutExt m hm 3 β)
        (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
          (freeDiracTubeExtension m hm) 3 β)
        (permutedExtendedTube 3) ∧
      (∀ z ∈ forward_tube_n 3,
        freeDiracCutExt m hm 3 β z = (freeDiracTubeExtension m hm).H 3 β z) ∧
      (∀ (G : (Fin 3 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G kw58ConfigDomain3 →
        Set.EqOn G
          (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
            (freeDiracTubeExtension m hm) 3 β)
          (permutedExtendedTube 3) →
        Set.EqOn G (freeDiracCutExt m hm 3 β) kw58ConfigDomain3)) ∧
    (∀ (g : SL2C × SL2C) (α : Fin 3 → Fin 2 ⊕ Fin 2), ∀ z ∈ kw58ConfigDomain3,
      freeDiracCutExt m hm 3 α (spinorPhi g • z) =
        ∑ β : Fin 3 → Fin 2 ⊕ Fin 2, (∏ i : Fin 3, diracRep.σ g (α i) (β i)) *
          freeDiracCutExt m hm 3 β z) ∧
    (∀ (c : Fin 4 → ℂ) (β : Fin 3 → Fin 2 ⊕ Fin 2), ∀ z ∈ kw58ConfigDomain3,
      freeDiracCutExt m hm 3 β (fun i => z i + c) = freeDiracCutExt m hm 3 β z) ∧
    (∀ (π : Equiv.Perm (Fin 3)) (β : Fin 3 → Fin 2 ⊕ Fin 2), ∀ z ∈ kw58ConfigDomain3,
      freeDiracCutExt m hm 3 (β ∘ π) (z ∘ π) =
        (-1 : ℂ) ^ permInversions π * freeDiracCutExt m hm 3 β z) ∧
    (∀ (α : Fin 3 → Fin 2 ⊕ Fin 2), ∀ z ∈ kw58ConfigDomain3,
      freeDiracCutExt m hm 3 α (-(z ∘ Fin.rev)) =
        (-1 : ℂ) ^ 3 * ∑ β : Fin 3 → Fin 2 ⊕ Fin 2,
          (∏ i : Fin 3, diracRep.σ (-1, 1) (α i) (β i)) *
            freeDiracCutExt m hm 3 (β ∘ Fin.rev) z) ∧
    (∀ (β : Fin 3 → Fin 2 ⊕ Fin 2) (f : SchwartzMap (Fin 3 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 3 →
      freeDiracW m hm 3 β f =
        ∫ x : Fin 3 → Fin 4 → ℝ, freeDiracCutExt m hm 3 β (coeReal 3 x) * f x) := by
  have hperm : ExtendedTubePermLocalityAt 3 (-1)
      (spinor_H_ext diracRep (freeDiracW m hm) (freeDiracTubeExtension m hm)) :=
    (extendedTubePermLocality_iff_forall (-1) _).mp (freeDirac_extendedTubePermLocality hm) 3
  obtain ⟨F, _, _, hF_fwd, hF_uniq, hF_lor, hF_trans, hF_perm, hF_pct, _, _, _, hF_bdy, _⟩ :=
    wightman_threePoint_spinor_extension_kw58 diracRep (freeDiracW m hm) (Or.inr rfl)
      (freeDiracTubeExtension m hm) (freeDiracTubeCovariant hm)
      (freeDiracTubeTranslationInvariant hm) hperm
  have hsum := (freeKG_freeDirac_holomorphyEnvelope_summary hm).2.2.2.1 3
  obtain ⟨_, _, _, hpet_kw, hkw_cut, hts_sub, hkw_add, hkw_lor, hkw_perm⟩ :=
    kw58ConfigDomain3_properties
  have hF_eq : ∀ β : Fin 3 → Fin 2 ⊕ Fin 2,
      Set.EqOn (F β) (freeDiracCutExt m hm 3 β) kw58ConfigDomain3 := fun β z hz =>
    (hF_uniq β (freeDiracCutExt m hm 3 β) ((hsum β).1.mono hkw_cut).differentiableOn
      (hsum β).2 hz).symm
  refine ⟨fun β => ⟨(hsum β).1.mono hkw_cut, (hsum β).2,
      fun z hz => by
        rw [← hF_eq β (hpet_kw (forward_tube_subset_permutedExtendedTube 3 hz))]
        exact hF_fwd β z hz,
      fun G hG_diff hG_eq z hz => (hF_uniq β G hG_diff hG_eq hz).trans (hF_eq β hz)⟩,
    fun g α z hz => by
      have hz' : spinorPhi g • z ∈ kw58ConfigDomain3 := hkw_lor (spinorPhi g) z hz
      rw [← hF_eq α hz', hF_lor g α z hz]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hF_eq β hz],
    fun c β z hz => by
      have hz' : (fun i => z i + c) ∈ kw58ConfigDomain3 := hkw_add c z hz
      rw [← hF_eq β hz', ← hF_eq β hz, hF_trans c β z hz],
    fun π β z hz => by
      have hz' : (z ∘ π) ∈ kw58ConfigDomain3 := hkw_perm π z hz
      rw [← hF_eq (β ∘ π) hz', ← hF_eq β hz, hF_perm π β z hz],
    fun α z hz => by
      have hz_rev : z ∘ Fin.rev ∈ kw58ConfigDomain3 := hkw_perm revPerm3 z hz
      have hneg : -(z ∘ Fin.rev) = spinorPhi (-1, 1) • (z ∘ Fin.rev) :=
        (spinorPhi_neg_one_one_smul 3 (z ∘ Fin.rev)).symm
      have hneg_mem : -(z ∘ Fin.rev) ∈ kw58ConfigDomain3 := by
        rw [hneg]
        exact hkw_lor (spinorPhi (-1, 1)) (z ∘ Fin.rev) hz_rev
      rw [← hF_eq α hneg_mem, hF_pct α z hz]
      refine congrArg (fun S : ℂ => (-1 : ℂ) ^ 3 * S) ?_
      refine Finset.sum_congr rfl fun β _ => ?_
      exact congrArg (fun v => (∏ i : Fin 3, diracRep.σ (-1, 1) (α i) (β i)) * v)
        (hF_eq (β ∘ Fin.rev) hz),
    fun β f hsupp hts => by
      rw [hF_bdy β f hsupp hts]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ)
      · rw [hF_eq β (hts_sub ⟨x, hts hx, rfl⟩)]
      · have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hfx, mul_zero, mul_zero]⟩

end

end QFT
