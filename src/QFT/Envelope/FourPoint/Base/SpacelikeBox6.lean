import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import QFT.Envelope.FourPoint.Base.PtMatrixAndSlice

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma p54_exists_spectatorSlice_perm_cover {V₀ : Fin 3 → ℂ}
    (hV0 : V₀ ∈ invariantPermutedTube3) (hdet0 : gramDet3 V₀ ≠ 0) :
    ∃ (π : Equiv.Perm (Fin 3)) (ρ M₀ : ℝ),
      0 < ρ ∧ 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
        ∀ V ∈ (permInv3 π) ⁻¹' Metric.ball (permInv3 π V₀) ρ,
          spectatorEmbed4 V ![-(M : ℂ), -(M : ℂ), -(M : ℂ)] ∈ invariantPermutedTube4 := by
  have hV0_pet := hV0
  rw [invariantPermutedTube3_eq_union_perm] at hV0_pet
  rcases Set.mem_iUnion.mp hV0_pet with ⟨π, hV0_et⟩
  have hdet' : gramDet3 (permInv3 π V₀) ≠ 0 := by
    rw [gramDet3_permInv3]
    exact hdet0
  obtain ⟨ρ, hρ, M₀, hM₀, hloc⟩ := p54_exists_spectatorSlice_local hV0_et hdet'
  refine ⟨π, ρ, M₀, hρ, hM₀, fun M hM V hV => ?_⟩
  obtain ⟨z, hz_et, hz_inv⟩ := hloc M hM (permInv3 π V) hV
  have hsub3 : subtupleInv4 3 (invariantMap4 z) = permInv3 π V := by
    ext k
    rw [hz_inv]
    exact congrFun (subtupleInv4_three_spectatorEmbed4 (permInv3 π V)
      ![-(M : ℂ), -(M : ℂ), -(M : ℂ)]) k
  have hc2 : invariantMap4 z 2 = -(M : ℂ) := by rw [hz_inv]; rfl
  have hc4 : invariantMap4 z 4 = -(M : ℂ) := by rw [hz_inv]; rfl
  have hc5 : invariantMap4 z 5 = -(M : ℂ) := by rw [hz_inv]; rfl
  exact p54_liftPerm34_permutedTube hz_et hsub3 hc2 hc4 hc5

theorem exists_spectatorSlice_subset_invariantPermutedTube4
    {K : Set (Fin 3 → ℂ)} (hK_compact : IsCompact K)
    (hK_sub : K ⊆ invariantPermutedTube3)
    (hK_det : ∀ V ∈ K, gramDet3 V ≠ 0) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ V ∈ K, spectatorEmbed4 V ![-(M : ℂ), -(M : ℂ), -(M : ℂ)] ∈ invariantPermutedTube4 := by
  by_cases hK_empty : K = ∅
  · subst hK_empty
    exact ⟨1, zero_lt_one, fun _ _ _ hV => False.elim hV⟩
  let hcov (V₀ : K) := p54_exists_spectatorSlice_perm_cover (hK_sub V₀.2) (hK_det V₀.1 V₀.2)
  let πfn : K → Equiv.Perm (Fin 3) := fun V₀ => Classical.choose (hcov V₀)
  let ρfn : K → ℝ := fun V₀ => Classical.choose (Classical.choose_spec (hcov V₀))
  let Mfn : K → ℝ := fun V₀ =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hcov V₀)))
  have hspec (V₀ : K) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcov V₀)))
  have hρ_pos : ∀ V₀ : K, 0 < ρfn V₀ := fun V₀ => (hspec V₀).1
  have hM_pos : ∀ V₀ : K, 0 < Mfn V₀ := fun V₀ => (hspec V₀).2.1
  let U : K → Set (Fin 3 → ℂ) := fun V₀ =>
    (permInv3 (πfn V₀)) ⁻¹' Metric.ball (permInv3 (πfn V₀) V₀.1) (ρfn V₀)
  have hU_open : ∀ V₀ : K, IsOpen (U V₀) := by
    intro V₀
    have hcont : Continuous (permInv3 (πfn V₀)) := continuous_pi fun _ => continuous_apply _
    exact Metric.isOpen_ball.preimage hcont
  have hK_cov : K ⊆ ⋃ V₀ : K, U V₀ := by
    intro V hV
    refine Set.mem_iUnion.mpr ⟨⟨V, hV⟩, ?_⟩
    dsimp [U]
    rw [Set.mem_preimage]
    exact Metric.mem_ball_self (hρ_pos ⟨V, hV⟩)
  obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover U hU_open hK_cov
  have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  have hs_ne : s.Nonempty := by
    by_contra hs_empty
    have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs_empty
    rcases hK_ne with ⟨V, hV⟩
    have := hs hV
    simp [hs_eq] at this
  let M₀ : ℝ := s.sup' hs_ne Mfn
  have hM₀_pos : 0 < M₀ := by
    rcases hs_ne with ⟨V₀, hV₀⟩
    exact lt_of_lt_of_le (hM_pos V₀) (Finset.le_sup' Mfn hV₀)
  refine ⟨M₀, hM₀_pos, fun M hM V hV => ?_⟩
  have hV_mem := hs hV
  simp only [Set.mem_iUnion, exists_prop] at hV_mem
  rcases hV_mem with ⟨V₀, hV₀_s, hV_U⟩
  have hM_ge : Mfn V₀ ≤ M := le_trans (Finset.le_sup' Mfn hV₀_s) hM
  exact (hspec V₀).2.2 M hM_ge V hV_U

private lemma p54_forward_light_cone_smul_pos {t : ℝ} (ht : 0 < t) {y : Fin 4 → ℝ}
    (hy : y ∈ forward_light_cone) : (t • y) ∈ forward_light_cone := by
  refine ⟨mul_pos ht hy.1, ?_⟩
  have hin : minkowskiInner (t • y) (t • y) = t ^ 2 * minkowskiInner y y := by
    rw [minkowskiInner_explicit, minkowskiInner_explicit]
    change (t * y 0) * (t * y 0) - (t * y 1) * (t * y 1) - (t * y 2) * (t * y 2) -
        (t * y 3) * (t * y 3) =
      t ^ 2 * (y 0 * y 0 - y 1 * y 1 - y 2 * y 2 - y 3 * y 3)
    ring
  rw [hin]
  exact mul_pos (sq_pos_of_pos ht) hy.2

private lemma p54_forward_light_cone_add {x y : Fin 4 → ℝ}
    (hx : x ∈ forward_light_cone) (hy : y ∈ forward_light_cone) :
    (x + y) ∈ forward_light_cone := by
  have hmid : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ forward_light_cone :=
    forward_light_cone_convex hx hy (by norm_num) (by norm_num) (by norm_num)
  have heq : x + y = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact p54_forward_light_cone_smul_pos (by norm_num : (0 : ℝ) < 2) hmid

private lemma p54_subdivFrac4_one (ε₀ : ℝ) : subdivFrac 4 ε₀ 1 = ε₀ / 2 := by
  dsimp [subdivFrac]
  norm_num
  ring

private lemma p54_subdivEmbed4_zero_pt (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ) (δ : Fin 1 → Fin 4 → ℂ) :
    subdivEmbed 4 ε₀ a δ 0 = a 0 := rfl

private lemma p54_subdivEmbed4_one_pt (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ) (δ : Fin 1 → Fin 4 → ℂ) :
    subdivEmbed 4 ε₀ a δ 1 =
      ((1 - ε₀ / 2 : ℝ) : ℂ) • a 0 + ((ε₀ / 2 : ℝ) : ℂ) • a 1 + δ 0 := by
  change ((1 - subdivFrac 4 ε₀ 1 : ℝ) : ℂ) • a 0 +
      ((subdivFrac 4 ε₀ 1 : ℝ) : ℂ) • a 1 + δ 0 = _
  rw [p54_subdivFrac4_one]

private lemma p54_subdivEmbed4_two_pt (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ) (δ : Fin 1 → Fin 4 → ℂ) :
    subdivEmbed 4 ε₀ a δ 2 = a 1 := rfl

private lemma p54_subdivEmbed4_three_pt (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ) (δ : Fin 1 → Fin 4 → ℂ) :
    subdivEmbed 4 ε₀ a δ 3 = a 2 := rfl

private lemma p54_subdivEmbed4_lorentz_smul (ε₀ : ℝ) (Λ : SpecialSpecialComplexLorentzGroup)
    (a : Fin 3 → Fin 4 → ℂ) (δ : Fin 1 → Fin 4 → ℂ) :
    Λ • subdivEmbed 4 ε₀ a δ = subdivEmbed 4 ε₀ (Λ • a) (Λ • δ) := by
  ext i μ
  rcases p54_fin4_cases i with rfl | rfl | rfl | rfl
  · change (Λ • subdivEmbed 4 ε₀ a δ 0) μ = subdivEmbed 4 ε₀ (Λ • a) (Λ • δ) 0 μ
    rw [p54_subdivEmbed4_zero_pt, p54_subdivEmbed4_zero_pt]; rfl
  · change (Λ • subdivEmbed 4 ε₀ a δ 1) μ = subdivEmbed 4 ε₀ (Λ • a) (Λ • δ) 1 μ
    rw [p54_subdivEmbed4_one_pt, p54_subdivEmbed4_one_pt]
    change (Λ.val.val *ᵥ (((1 - ε₀ / 2 : ℝ) : ℂ) • a 0 + ((ε₀ / 2 : ℝ) : ℂ) • a 1 + δ 0)) μ =
      (((1 - ε₀ / 2 : ℝ) : ℂ) • (Λ.val.val *ᵥ a 0) +
        ((ε₀ / 2 : ℝ) : ℂ) • (Λ.val.val *ᵥ a 1) + Λ.val.val *ᵥ δ 0) μ
    simp [Matrix.mulVec_add, Matrix.mulVec_smul]
  · change (Λ • subdivEmbed 4 ε₀ a δ 2) μ = subdivEmbed 4 ε₀ (Λ • a) (Λ • δ) 2 μ
    rw [p54_subdivEmbed4_two_pt, p54_subdivEmbed4_two_pt]; rfl
  · change (Λ • subdivEmbed 4 ε₀ a δ 3) μ = subdivEmbed 4 ε₀ (Λ • a) (Λ • δ) 3 μ
    rw [p54_subdivEmbed4_three_pt, p54_subdivEmbed4_three_pt]; rfl

private lemma p54_subdiv4_branch0 {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1)
    {b : Fin 3 → Fin 4 → ℂ} (hb : (b ∘ permMidThree 0) ∈ extended_tube_n 3) :
    subdivEmbed 4 ε₀ b 0 ∈ permutedExtendedTube 4 := by
  rcases Set.mem_iUnion.mp hb with ⟨Λ, w, hw, h_eq⟩
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let z : Fin 4 → Fin 4 → ℂ := subdivEmbed 4 ε₀ b 0
  let u : Fin 4 → Fin 4 → ℂ := Λ⁻¹ • (z ∘ σ)
  have hb0 : b 0 = Λ • w 1 := by
    have h := congrFun h_eq 1
    exact h.symm
  have hb1 : b 1 = Λ • w 0 := by
    have h := congrFun h_eq 0
    exact h.symm
  have hb2 : b 2 = Λ • w 2 := by
    have h := congrFun h_eq 2
    exact h.symm
  have hu0 : u 0 = w 0 := by
    change Λ⁻¹ • z 2 = w 0
    dsimp [z]
    rw [p54_subdivEmbed4_two_pt, hb1]
    exact inv_smul_smul Λ (w 0)
  have hu1 : u 1 = ((1 - ε₀ / 2 : ℝ) : ℂ) • w 1 + ((ε₀ / 2 : ℝ) : ℂ) • w 0 := by
    have hl1 : Λ⁻¹ • (Λ • w 1) = w 1 := inv_smul_smul Λ (w 1)
    have hl0 : Λ⁻¹ • (Λ • w 0) = w 0 := inv_smul_smul Λ (w 0)
    change Λ⁻¹.val.val *ᵥ subdivEmbed 4 ε₀ b 0 1 = _
    rw [p54_subdivEmbed4_one_pt, hb0, hb1, Pi.zero_apply, add_zero]
    ext μ
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    change (((1 - ε₀ / 2 : ℝ) : ℂ) • (Λ⁻¹ • (Λ • w 1)) +
        ((ε₀ / 2 : ℝ) : ℂ) • (Λ⁻¹ • (Λ • w 0))) μ = _
    rw [hl1, hl0]
  have hu2 : u 2 = w 1 := by
    change Λ⁻¹ • z 0 = w 1
    dsimp [z]
    rw [p54_subdivEmbed4_zero_pt, hb0]
    exact inv_smul_smul Λ (w 1)
  have hu3 : u 3 = w 2 := by
    change Λ⁻¹ • z 3 = w 2
    dsimp [z]
    rw [p54_subdivEmbed4_three_pt, hb2]
    exact inv_smul_smul Λ (w 2)
  have h1t : 0 < 1 - ε₀ / 2 := by linarith
  have ht : 0 < ε₀ / 2 := by linarith
  have hw01 : (fun k => -((w 0 - w 1) k).im) ∈ forward_light_cone := hw 0 (by decide)
  have hw12 : (fun k => -((w 1 - w 2) k).im) ∈ forward_light_cone := hw 1 (by decide)
  have hu_fwd : u ∈ forward_tube_n 4 := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · have him : (fun k => -((u 0 - u 1) k).im) =
          (1 - ε₀ / 2) • (fun k => -((w 0 - w 1) k).im) := by
        ext k
        rw [hu0, hu1]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero]
        ring
      change (fun k => -((u 0 - u 1) k).im) ∈ forward_light_cone
      rw [him]
      exact p54_forward_light_cone_smul_pos h1t hw01
    · have him : (fun k => -((u 1 - u 2) k).im) =
          (ε₀ / 2) • (fun k => -((w 0 - w 1) k).im) := by
        ext k
        rw [hu1, hu2]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero]
        ring
      change (fun k => -((u 1 - u 2) k).im) ∈ forward_light_cone
      rw [him]
      exact p54_forward_light_cone_smul_pos ht hw01
    · have heq : u 2 - u 3 = w 1 - w 2 := by rw [hu2, hu3]
      change (fun k => -((u 2 - u 3) k).im) ∈ forward_light_cone
      rw [heq]
      exact hw12
  refine Set.mem_iUnion.mpr ⟨σ, Set.mem_iUnion.mpr ⟨Λ, u, hu_fwd, ?_⟩⟩
  ext i μ
  change (Λ • (Λ⁻¹ • (z ∘ σ))) i μ = (z ∘ σ) i μ
  exact congrFun (smul_inv_smul Λ ((z ∘ σ) i)) μ

private lemma p54_subdiv4_branch2 {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {b : Fin 3 → Fin 4 → ℂ} {Λ : SpecialSpecialComplexLorentzGroup} {w : Fin 3 → Fin 4 → ℂ}
    (hb_eq : Λ • w = b ∘ permMidThree 2)
    (hw01 : (fun k => -((w 0 - w 1) k).im) ∈ forward_light_cone)
    (hw12 : (fun k => -((w 1 - w 2) k).im) ∈ forward_light_cone)
    (hmid : (fun k => -((w 0 - w 1) k).im) -
      (ε₀ / 2) • ((fun k => -((w 0 - w 1) k).im) + (fun k => -((w 1 - w 2) k).im)) ∈
        forward_light_cone) :
    subdivEmbed 4 ε₀ b 0 ∈ permutedExtendedTube 4 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let z : Fin 4 → Fin 4 → ℂ := subdivEmbed 4 ε₀ b 0
  let u : Fin 4 → Fin 4 → ℂ := Λ⁻¹ • (z ∘ σ)
  have hb0 : b 0 = Λ • w 0 := (congrFun hb_eq 0).symm
  have hb1 : b 1 = Λ • w 2 := (congrFun hb_eq 2).symm
  have hb2 : b 2 = Λ • w 1 := (congrFun hb_eq 1).symm
  have hu0 : u 0 = w 0 := by
    change Λ⁻¹ • z 0 = w 0
    dsimp [z]
    rw [p54_subdivEmbed4_zero_pt, hb0]
    exact inv_smul_smul Λ (w 0)
  have hu1 : u 1 = ((1 - ε₀ / 2 : ℝ) : ℂ) • w 0 + ((ε₀ / 2 : ℝ) : ℂ) • w 2 := by
    have hl0 : Λ⁻¹ • (Λ • w 0) = w 0 := inv_smul_smul Λ (w 0)
    have hl2 : Λ⁻¹ • (Λ • w 2) = w 2 := inv_smul_smul Λ (w 2)
    change Λ⁻¹.val.val *ᵥ subdivEmbed 4 ε₀ b 0 1 = _
    rw [p54_subdivEmbed4_one_pt, hb0, hb1, Pi.zero_apply, add_zero]
    ext μ
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    change (((1 - ε₀ / 2 : ℝ) : ℂ) • (Λ⁻¹ • (Λ • w 0)) +
        ((ε₀ / 2 : ℝ) : ℂ) • (Λ⁻¹ • (Λ • w 2))) μ = _
    rw [hl0, hl2]
  have hu2 : u 2 = w 1 := by
    change Λ⁻¹ • z 3 = w 1
    dsimp [z]
    rw [p54_subdivEmbed4_three_pt, hb2]
    exact inv_smul_smul Λ (w 1)
  have hu3 : u 3 = w 2 := by
    change Λ⁻¹ • z 2 = w 2
    dsimp [z]
    rw [p54_subdivEmbed4_two_pt, hb1]
    exact inv_smul_smul Λ (w 2)
  have ht : 0 < ε₀ / 2 := half_pos hε₀
  have hu_fwd : u ∈ forward_tube_n 4 := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · have him : (fun k => -((u 0 - u 1) k).im) =
          (ε₀ / 2) • ((fun k => -((w 0 - w 1) k).im) + (fun k => -((w 1 - w 2) k).im)) := by
        ext k
        rw [hu0, hu1]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero]
        ring
      change (fun k => -((u 0 - u 1) k).im) ∈ forward_light_cone
      rw [him]
      exact p54_forward_light_cone_smul_pos ht (p54_forward_light_cone_add hw01 hw12)
    · have him : (fun k => -((u 1 - u 2) k).im) =
          (fun k => -((w 0 - w 1) k).im) -
            (ε₀ / 2) • ((fun k => -((w 0 - w 1) k).im) + (fun k => -((w 1 - w 2) k).im)) := by
        ext k
        rw [hu1, hu2]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero]
        ring
      change (fun k => -((u 1 - u 2) k).im) ∈ forward_light_cone
      rw [him]
      exact hmid
    · have heq : u 2 - u 3 = w 1 - w 2 := by rw [hu2, hu3]
      change (fun k => -((u 2 - u 3) k).im) ∈ forward_light_cone
      rw [heq]
      exact hw12
  refine Set.mem_iUnion.mpr ⟨σ, Set.mem_iUnion.mpr ⟨Λ, u, hu_fwd, ?_⟩⟩
  ext i μ
  change (Λ • (Λ⁻¹ • (z ∘ σ))) i μ = (z ∘ σ) i μ
  exact congrFun (smul_inv_smul Λ ((z ∘ σ) i)) μ

private lemma p54_exists_ball_eps_subdiv4 {b₀ : Fin 3 → Fin 4 → ℂ}
    (hb₀ : b₀ ∈ permutedExtendedTube 3) :
    ∃ r > 0, ∃ δ > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < δ → ∀ b ∈ Metric.ball b₀ r,
      subdivEmbed 4 ε₀ b 0 ∈ permutedExtendedTube 4 := by
  rw [mem_permutedExtendedTube_three_iff] at hb₀
  rcases hb₀ with h0 | h1 | h2
  · have h_open : IsOpen {b : Fin 3 → Fin 4 → ℂ | (b ∘ permMidThree 0) ∈ extended_tube_n 3} :=
      (extended_tube_is_open 3).preimage
        (continuous_pi fun i => continuous_apply (permMidThree 0 i))
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp h_open b₀ h0
    exact ⟨r, hr, 1, zero_lt_one, fun ε₀ hε₀ hε₁ b hb =>
      p54_subdiv4_branch0 hε₀ hε₁ (hr_sub hb)⟩
  · have h_open : IsOpen (extended_tube_n 3) := extended_tube_is_open 3
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp h_open b₀ h1
    exact ⟨r, hr, 1, zero_lt_one, fun ε₀ hε₀ hε₁ b hb =>
      extended_tube_subset_permutedExtendedTube 4
        (subdivEmbed_zero_mem_extended_tube (by decide : 3 ≤ 4) hε₀ hε₁ (hr_sub hb))⟩
  · rcases Set.mem_iUnion.mp h2 with ⟨Λ, w₀, hw₀, h_eq⟩
    dsimp only at h_eq
    let wb : (Fin 3 → Fin 4 → ℂ) → (Fin 3 → Fin 4 → ℂ) := fun b => Λ⁻¹ • (b ∘ permMidThree 2)
    have hwb_cont : Continuous wb := by
      refine continuous_pi fun i => continuous_pi fun k => ?_
      change Continuous (fun b : Fin 3 → Fin 4 → ℂ => (Λ⁻¹.val.val *ᵥ b (permMidThree 2 i)) k)
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp (continuous_apply (permMidThree 2 i)))
    have hwb0 : wb b₀ = w₀ := by
      ext i k
      dsimp [wb]
      have hi : b₀ (permMidThree 2 i) = Λ • w₀ i := (congrFun h_eq i).symm
      rw [hi]
      exact congrFun (inv_smul_smul Λ (w₀ i)) k
    let g_mid : ℝ × (Fin 3 → Fin 4 → ℂ) → Fin 4 → ℝ := fun p k =>
      -((wb p.2 0 - wb p.2 1) k).im -
        p.1 * (-((wb p.2 0 - wb p.2 1) k).im + -((wb p.2 1 - wb p.2 2) k).im)
    have hg_mid_cont : Continuous g_mid := by
      refine continuous_pi fun k => ?_
      have hc01 : Continuous (fun b : Fin 3 → Fin 4 → ℂ => -((wb b 0 - wb b 1) k).im) :=
        (Complex.continuous_im.comp
          (((continuous_apply k).comp ((continuous_apply 0).comp hwb_cont)).sub
            ((continuous_apply k).comp ((continuous_apply 1).comp hwb_cont)))).neg
      have hc12 : Continuous (fun b : Fin 3 → Fin 4 → ℂ => -((wb b 1 - wb b 2) k).im) :=
        (Complex.continuous_im.comp
          (((continuous_apply k).comp ((continuous_apply 1).comp hwb_cont)).sub
            ((continuous_apply k).comp ((continuous_apply 2).comp hwb_cont)))).neg
      exact (hc01.comp continuous_snd).sub
        (continuous_fst.mul ((hc01.comp continuous_snd).add (hc12.comp continuous_snd)))
    let S01 : Set (Fin 3 → Fin 4 → ℂ) :=
      {b | (fun k => -((wb b 0 - wb b 1) k).im) ∈ forward_light_cone}
    let S12 : Set (Fin 3 → Fin 4 → ℂ) :=
      {b | (fun k => -((wb b 1 - wb b 2) k).im) ∈ forward_light_cone}
    have hS01_open : IsOpen S01 := by
      refine p54_isOpen_forward_light_cone.preimage (continuous_pi fun k => ?_)
      exact (Complex.continuous_im.comp
        (((continuous_apply k).comp ((continuous_apply 0).comp hwb_cont)).sub
          ((continuous_apply k).comp ((continuous_apply 1).comp hwb_cont)))).neg
    have hS12_open : IsOpen S12 := by
      refine p54_isOpen_forward_light_cone.preimage (continuous_pi fun k => ?_)
      exact (Complex.continuous_im.comp
        (((continuous_apply k).comp ((continuous_apply 1).comp hwb_cont)).sub
          ((continuous_apply k).comp ((continuous_apply 2).comp hwb_cont)))).neg
    have hS01_mem : b₀ ∈ S01 := by
      change (fun k => -((wb b₀ 0 - wb b₀ 1) k).im) ∈ forward_light_cone
      rw [hwb0]
      exact hw₀ 0 (by decide)
    have hS12_mem : b₀ ∈ S12 := by
      change (fun k => -((wb b₀ 1 - wb b₀ 2) k).im) ∈ forward_light_cone
      rw [hwb0]
      exact hw₀ 1 (by decide)
    have hU_open : IsOpen (g_mid ⁻¹' forward_light_cone) :=
      p54_isOpen_forward_light_cone.preimage hg_mid_cont
    have hU_mem : ((0 : ℝ), b₀) ∈ g_mid ⁻¹' forward_light_cone := by
      have hg0 : g_mid (0, b₀) = fun k => -((w₀ 0 - w₀ 1) k).im := by
        ext k
        simp [g_mid, hwb0]
      change g_mid (0, b₀) ∈ forward_light_cone
      rw [hg0]
      exact hw₀ 0 (by decide)
    obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
      Metric.isOpen_iff.mp (hS01_open.inter hS12_open) b₀ ⟨hS01_mem, hS12_mem⟩
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hU_open (0, b₀) hU_mem
    let r : ℝ := min r₁ r₂
    let δ : ℝ := min (1 / 2) (r₂ / 2)
    have hr_pos : 0 < r := lt_min hr₁ hr₂
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hr₂)
    refine ⟨r, hr_pos, δ, hδ_pos, fun ε₀ hε₀ hε_lt b hb => ?_⟩
    have hb₁ : b ∈ Metric.ball b₀ r₁ := Metric.ball_subset_ball (min_le_left _ _) hb
    have hb₂ : b ∈ Metric.ball b₀ r₂ := Metric.ball_subset_ball (min_le_right _ _) hb
    have hc01_b : (fun k => -((wb b 0 - wb b 1) k).im) ∈ forward_light_cone := (hr₁_sub hb₁).1
    have hc12_b : (fun k => -((wb b 1 - wb b 2) k).im) ∈ forward_light_cone := (hr₁_sub hb₁).2
    have h_pair_δ : (δ, b) ∈ Metric.ball ((0 : ℝ), b₀) r₂ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ (Metric.mem_ball.mp hb₂)
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂)
    have h_mid_g : g_mid (δ, b) ∈ forward_light_cone := hr₂_sub h_pair_δ
    have h_mid_δ : (fun k => -((wb b 0 - wb b 1) k).im) -
        δ • ((fun k => -((wb b 0 - wb b 1) k).im) + (fun k => -((wb b 1 - wb b 2) k).im)) ∈
        forward_light_cone := h_mid_g
    have h_mid_eps : (fun k => -((wb b 0 - wb b 1) k).im) -
        (ε₀ / 2) • ((fun k => -((wb b 0 - wb b 1) k).im) +
          (fun k => -((wb b 1 - wb b 2) k).im)) ∈ forward_light_cone := by
      have hf_nn : 0 ≤ ε₀ / 2 := (half_pos hε₀).le
      have hf_lt : ε₀ / 2 < δ := lt_trans (by linarith) hε_lt
      let θ : ℝ := (ε₀ / 2) / δ
      have hθ_nn : 0 ≤ θ := div_nonneg hf_nn hδ_pos.le
      have hθ_le : θ ≤ 1 := (div_le_one hδ_pos).mpr hf_lt.le
      have h_comb :
          (fun k => -((wb b 0 - wb b 1) k).im) -
            (ε₀ / 2) • ((fun k => -((wb b 0 - wb b 1) k).im) +
              (fun k => -((wb b 1 - wb b 2) k).im)) =
          (1 - θ) • (fun k => -((wb b 0 - wb b 1) k).im) +
            θ • ((fun k => -((wb b 0 - wb b 1) k).im) -
              δ • ((fun k => -((wb b 0 - wb b 1) k).im) +
                (fun k => -((wb b 1 - wb b 2) k).im))) := by
        ext k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hθδ : θ * δ = ε₀ / 2 := div_mul_cancel₀ _ hδ_pos.ne'
        calc -((wb b 0 - wb b 1) k).im -
              (ε₀ / 2) * (-((wb b 0 - wb b 1) k).im + -((wb b 1 - wb b 2) k).im)
            = -((wb b 0 - wb b 1) k).im -
                (θ * δ) * (-((wb b 0 - wb b 1) k).im + -((wb b 1 - wb b 2) k).im) := by rw [hθδ]
          _ = (1 - θ) * -((wb b 0 - wb b 1) k).im +
                θ * (-((wb b 0 - wb b 1) k).im -
                  δ * (-((wb b 0 - wb b 1) k).im + -((wb b 1 - wb b 2) k).im)) := by ring
      rw [h_comb]
      exact forward_light_cone_convex hc01_b h_mid_δ (sub_nonneg.mpr hθ_le) hθ_nn (by ring)
    have hb_eq : Λ • wb b = b ∘ permMidThree 2 := by
      ext i k
      exact congrFun (smul_inv_smul Λ (b (permMidThree 2 i))) k
    exact p54_subdiv4_branch2 hε₀ hb_eq hc01_b hc12_b h_mid_eps

private lemma p54_exists_ball_compact_preimage {M E : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace E]
    {K : Set M} (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    {W : Set (M × E)} (hW_open : IsOpen W) {x₀ : E} (hx₀ : ∀ m ∈ K, (m, x₀) ∈ W) :
    ∃ r > 0, ∀ m ∈ K, ∀ x ∈ Metric.ball x₀ r, (m, x) ∈ W := by
  classical
  have h_pt : ∀ m ∈ K, ∃ δ > 0, Metric.ball (m, x₀) δ ⊆ W := fun m hm =>
    Metric.isOpen_iff.mp hW_open (m, x₀) (hx₀ m hm)
  let δ : M → ℝ := fun m => if h : m ∈ K then Classical.choose (h_pt m h) else 1
  have hδ_pos : ∀ m ∈ K, 0 < δ m := by
    intro m hm
    dsimp [δ]
    rw [dite_eq_left hm]
    exact (Classical.choose_spec (h_pt m hm)).1
  have hδ_sub : ∀ m (hm : m ∈ K), Metric.ball (m, x₀) (δ m) ⊆ W := by
    intro m hm
    dsimp [δ]
    rw [dite_eq_left hm]
    exact (Classical.choose_spec (h_pt m hm)).2
  obtain ⟨t, ht_sub, ht_cover⟩ := hK_comp.elim_nhds_subcover
    (fun m => Metric.ball m (δ m)) (fun m hm => Metric.ball_mem_nhds m (hδ_pos m hm))
  have ht_ne : t.Nonempty := by
    rcases hK_ne with ⟨m₀, hm₀⟩
    have hc := ht_cover hm₀
    rw [Set.mem_iUnion₂] at hc
    rcases hc with ⟨m, hm, _⟩
    exact ⟨m, hm⟩
  refine ⟨t.inf' ht_ne δ,
    (Finset.lt_inf'_iff ht_ne).mpr fun m hm => hδ_pos m (ht_sub m hm), ?_⟩
  intro m hm x hx
  have hc := ht_cover hm
  rw [Set.mem_iUnion₂] at hc
  rcases hc with ⟨m₀, hm₀_t, hm_ball⟩
  have h_pair : (m, x) ∈ Metric.ball (m₀, x₀) (δ m₀) := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hm_ball)
      (lt_of_lt_of_le (Metric.mem_ball.mp hx) (Finset.inf'_le δ hm₀_t))
  exact hδ_sub m₀ (ht_sub m₀ hm₀_t) h_pair

private lemma p54_continuous_subdivEmbed4 (ε₀ : ℝ) :
    Continuous (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ) =>
      subdivEmbed 4 ε₀ p.1 p.2) :=
  (subdivHomeo 4 (by decide : 3 ≤ 4) ε₀).continuous

private lemma p54_continuous_particleMixMap_comp {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {g : X → Fin 3 → Fin 4 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => particleMixMap (f x) (g x)) := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    continuous_uncurry_particleMixMap.comp (hf.prodMk hg)

private lemma p54_continuous_subdivEmbed4_comp {X : Type*} [TopologicalSpace X] (ε₀ : ℝ)
    {f : X → Fin 3 → Fin 4 → ℂ} {g : X → Fin 1 → Fin 4 → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => subdivEmbed 4 ε₀ (f x) (g x)) := by
  simpa only [Function.comp_def] using (p54_continuous_subdivEmbed4 ε₀).comp (hf.prodMk hg)

private lemma p54_continuous_hartogsDiscMap3_comp {X : Type*} [TopologicalSpace X]
    {f : X → Fin 3 → Fin 4 → ℂ} {g : X → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => hartogsDiscMap3 (f x) (g x)) := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    contDiff_uncurry_hartogsDiscMap3.continuous.comp (hf.prodMk hg)

private lemma p54_continuous_hartogsDiscMapN4_comp {X : Type*} [TopologicalSpace X] (ε₀ : ℝ)
    {f : X → Fin 4 → Fin 4 → ℂ} {g : X → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => hartogsDiscMapN 4 ε₀ (f x) (g x)) := by
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    (contDiff_uncurry_hartogsDiscMapN 4 ε₀).continuous.comp (hf.prodMk hg)

private lemma p54_exists_eps_hartogs4 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      (∃ r_sph > 0, ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ b ∈ Metric.ball zStar3 r_sph,
        ∀ δ ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℂ) r_sph,
        ∀ u ∈ Metric.sphere (0 : ℂ) 1,
          hartogsDiscMapN 4 ε₀ (subdivEmbed 4 ε₀ (particleMixMap s b) δ) u ∈
            permutedExtendedTube 4) ∧
      (∃ r_cb > 0, ∀ b ∈ Metric.ball zStar3 r_cb,
        ∀ δ ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℂ) r_cb,
        ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
          hartogsDiscMapN 4 ε₀ (subdivEmbed 4 ε₀ (particleMixMap (1 / 2) b) δ) u ∈
            extended_tube_n 4) := by
  classical
  let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Metric.sphere (0 : ℂ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
  let F₃ : (ℝ × ℂ) → (Fin 3 → Fin 4 → ℂ) :=
    fun su => hartogsDiscMap3 (particleMixMap su.1 zStar3) su.2
  have hF₃_cont : Continuous F₃ :=
    p54_continuous_hartogsDiscMap3_comp
      (p54_continuous_particleMixMap_comp continuous_fst continuous_const) continuous_snd
  have hF₃_mem : ∀ su ∈ K, F₃ su ∈ permutedExtendedTube 3 := fun su hsu =>
    hartogsDiscMap3_center_sphere_mem_permutedExtendedTube hsu.1.1 hsu.1.2 hsu.2
  have h_loc : ∀ su ∈ K, ∃ r > 0, ∃ δ > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < δ →
      ∀ b ∈ Metric.ball (F₃ su) r, subdivEmbed 4 ε₀ b 0 ∈ permutedExtendedTube 4 :=
    fun su hsu => p54_exists_ball_eps_subdiv4 (hF₃_mem su hsu)
  let rad : (ℝ × ℂ) → ℝ := fun su => if h : su ∈ K then Classical.choose (h_loc su h) else 1
  let eps : (ℝ × ℂ) → ℝ := fun su =>
    if h : su ∈ K then Classical.choose (Classical.choose_spec (h_loc su h)).2 else 1
  have hrad_pos : ∀ su ∈ K, 0 < rad su := fun su hsu => by
    dsimp [rad]; rw [dite_eq_left hsu]; exact (Classical.choose_spec (h_loc su hsu)).1
  have heps_pos : ∀ su ∈ K, 0 < eps su := fun su hsu => by
    dsimp [eps]
    rw [dite_eq_left hsu]
    exact (Classical.choose_spec (Classical.choose_spec (h_loc su hsu)).2).1
  have h_open_cov : ∀ su ∈ K, F₃ ⁻¹' Metric.ball (F₃ su) (rad su) ∈ nhds su := fun su hsu =>
    hF₃_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (F₃ su) (hrad_pos su hsu))
  obtain ⟨t, ht_sub, ht_cover⟩ := hK_comp.elim_nhds_subcover
    (fun su => F₃ ⁻¹' Metric.ball (F₃ su) (rad su)) h_open_cov
  have ht_ne : t.Nonempty := by
    have h0 : ((0 : ℝ), (1 : ℂ)) ∈ K := ⟨⟨le_rfl, by norm_num⟩, by simp⟩
    have hc := ht_cover h0
    rw [Set.mem_iUnion₂] at hc
    rcases hc with ⟨su, hsu, _⟩
    exact ⟨su, hsu⟩
  let ε₀ : ℝ := min (1 / 2) ((t.inf' ht_ne eps) / 2)
  have hinf_pos : 0 < t.inf' ht_ne eps :=
    (Finset.lt_inf'_iff ht_ne).mpr fun su hsu => heps_pos su (ht_sub su hsu)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (half_pos hinf_pos)
  have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h_center_sph : ∀ su ∈ K,
      hartogsDiscMapN 4 ε₀ (subdivEmbed 4 ε₀ (particleMixMap su.1 zStar3) 0) su.2 ∈
        permutedExtendedTube 4 := by
    intro su hsu
    rw [hartogsDiscMapN_subdivEmbed]
    have hc := ht_cover hsu
    rw [Set.mem_iUnion₂] at hc
    rcases hc with ⟨su₀, hsu₀_t, hsu_ball⟩
    have hsu₀_K : su₀ ∈ K := ht_sub su₀ hsu₀_t
    have h_ε_lt : ε₀ < eps su₀ := by
      have h_inf_le : t.inf' ht_ne eps ≤ eps su₀ := Finset.inf'_le eps hsu₀_t
      have h_half_lt : t.inf' ht_ne eps / 2 < eps su₀ :=
        lt_of_lt_of_le (half_lt_self hinf_pos) h_inf_le
      exact lt_of_le_of_lt (min_le_right _ _) h_half_lt
    have h_r_eq : rad su₀ = Classical.choose (h_loc su₀ hsu₀_K) := dite_eq_left hsu₀_K
    have h_e_eq : eps su₀ = Classical.choose (Classical.choose_spec (h_loc su₀ hsu₀_K)).2 :=
      dite_eq_left hsu₀_K
    rw [h_r_eq] at hsu_ball
    rw [h_e_eq] at h_ε_lt
    exact (Classical.choose_spec (Classical.choose_spec (h_loc su₀ hsu₀_K)).2).2
      ε₀ hε₀_pos h_ε_lt (F₃ su) hsu_ball
  let G₁ : (ℝ × ℂ) × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) →
      (Fin 4 → Fin 4 → ℂ) :=
    fun p => hartogsDiscMapN 4 ε₀ (subdivEmbed 4 ε₀ (particleMixMap p.1.1 p.2.1) p.2.2) p.1.2
  have hG₁_cont : Continuous G₁ := by
    have h_mix : Continuous (fun p : (ℝ × ℂ) × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) =>
        particleMixMap p.1.1 p.2.1) :=
      p54_continuous_particleMixMap_comp (continuous_fst.comp continuous_fst)
        (continuous_fst.comp continuous_snd)
    have h_emb : Continuous (fun p : (ℝ × ℂ) × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) =>
        subdivEmbed 4 ε₀ (particleMixMap p.1.1 p.2.1) p.2.2) :=
      p54_continuous_subdivEmbed4_comp ε₀ h_mix (continuous_snd.comp continuous_snd)
    exact p54_continuous_hartogsDiscMapN4_comp ε₀ h_emb (continuous_snd.comp continuous_fst)
  have hK_ne : K.Nonempty := ⟨(0, 1), ⟨⟨le_rfl, by norm_num⟩, by simp⟩⟩
  obtain ⟨r_sph, hr_sph, hr_sph_sub⟩ := p54_exists_ball_compact_preimage hK_comp hK_ne
    ((isOpen_permutedExtendedTube 4).preimage hG₁_cont)
    (x₀ := (zStar3, (0 : Fin 1 → Fin 4 → ℂ)))
    (fun su hsu => h_center_sph su hsu)
  let G₂ : ℂ × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) → (Fin 4 → Fin 4 → ℂ) :=
    fun p => hartogsDiscMapN 4 ε₀ (subdivEmbed 4 ε₀ (particleMixMap (1 / 2) p.2.1) p.2.2) p.1
  have hG₂_cont : Continuous G₂ := by
    have h_mix : Continuous (fun p : ℂ × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) =>
        particleMixMap (1 / 2) p.2.1) :=
      p54_continuous_particleMixMap_comp continuous_const (continuous_fst.comp continuous_snd)
    have h_emb : Continuous (fun p : ℂ × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) =>
        subdivEmbed 4 ε₀ (particleMixMap (1 / 2) p.2.1) p.2.2) :=
      p54_continuous_subdivEmbed4_comp ε₀ h_mix (continuous_snd.comp continuous_snd)
    exact p54_continuous_hartogsDiscMapN4_comp ε₀ h_emb continuous_fst
  obtain ⟨r_cb, hr_cb, hr_cb_sub⟩ :=
    p54_exists_ball_compact_preimage (isCompact_closedBall (0 : ℂ) 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    ((extended_tube_is_open 4).preimage hG₂_cont)
    (x₀ := (zStar3, (0 : Fin 1 → Fin 4 → ℂ)))
    (fun u hu => by
      change hartogsDiscMapN 4 ε₀ (subdivEmbed 4 ε₀ (particleMixMap (1 / 2) zStar3) 0) u ∈
        extended_tube_n 4
      rw [hartogsDiscMapN_subdivEmbed]
      exact subdivEmbed_zero_mem_extended_tube (by decide : 3 ≤ 4) hε₀_pos hε₀_lt1
        (hartogsDiscMap3_center_half_closedBall_mem_extendedTube hu))
  refine ⟨ε₀, hε₀_pos, hε₀_lt1, ⟨r_sph, hr_sph, fun s hs b hb δ hδ u hu => ?_⟩,
    ⟨r_cb, hr_cb, fun b hb δ hδ u hu => ?_⟩⟩
  · have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin 1 → Fin 4 → ℂ)) r_sph := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hb hδ
    exact hr_sph_sub (s, u) ⟨hs, hu⟩ (b, δ) h_pair
  · have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin 1 → Fin 4 → ℂ)) r_cb := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hb hδ
    exact hr_cb_sub u hu (b, δ) h_pair

private lemma p54_kwObstructedSet3_rev {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ kwObstructedSet3 1) :
    (z ∘ Fin.rev) ∈ kwObstructedSet3 1 := by
  dsimp [kwObstructedSet3] at hz ⊢
  change 0 < (complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 1))).im ∧
      0 < (complexMinkowskiSq (z (Fin.rev 1) - z (Fin.rev 2))).im ∧
      0 < (complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 1)) +
        complexMinkowskiSq (z (Fin.rev 1) - z (Fin.rev 2)) -
        complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 2))).im ∧
      (complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 1)) *
        complexMinkowskiSq (z (Fin.rev 1) - z (Fin.rev 2))).im < 0 ∧
      (complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 1)) *
        complexMinkowskiSq (z (Fin.rev 1) - z (Fin.rev 2))).im ^ 2 -
        (complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 1)) +
          complexMinkowskiSq (z (Fin.rev 1) - z (Fin.rev 2)) -
          complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 2))).re *
          (complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 1)) +
            complexMinkowskiSq (z (Fin.rev 1) - z (Fin.rev 2)) -
            complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 2))).im *
          (complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 1)) *
            complexMinkowskiSq (z (Fin.rev 1) - z (Fin.rev 2))).im +
        (complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 1)) *
          complexMinkowskiSq (z (Fin.rev 1) - z (Fin.rev 2))).re *
          (complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 1)) +
            complexMinkowskiSq (z (Fin.rev 1) - z (Fin.rev 2)) -
            complexMinkowskiSq (z (Fin.rev 0) - z (Fin.rev 2))).im ^ 2 < 0
  have h1 : z (Fin.rev 0) - z (Fin.rev 1) = -(z 1 - z 2) := by ext k; simp [Fin.rev]
  have h2 : z (Fin.rev 1) - z (Fin.rev 2) = -(z 0 - z 1) := by ext k; simp [Fin.rev]
  have h3 : z (Fin.rev 0) - z (Fin.rev 2) = -(z 0 - z 2) := by ext k; simp [Fin.rev]
  rw [h1, h2, h3, complexMinkowskiSq_neg, complexMinkowskiSq_neg, complexMinkowskiSq_neg]
  change 0 < (complexMinkowskiSq (z 0 - z 1)).im ∧
      0 < (complexMinkowskiSq (z 1 - z 2)).im ∧
      0 < (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
        complexMinkowskiSq (z 0 - z 2)).im ∧
      (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im < 0 ∧
      (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im ^ 2 -
        (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
          complexMinkowskiSq (z 0 - z 2)).re *
          (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
            complexMinkowskiSq (z 0 - z 2)).im *
          (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im +
        (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).re *
          (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
            complexMinkowskiSq (z 0 - z 2)).im ^ 2 < 0 at hz
  rcases hz with ⟨hI₁, hI₂, hSim, hPim, hQ⟩
  have hS : complexMinkowskiSq (z 1 - z 2) + complexMinkowskiSq (z 0 - z 1) -
      complexMinkowskiSq (z 0 - z 2) =
      complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
        complexMinkowskiSq (z 0 - z 2) := by ring
  have hP : complexMinkowskiSq (z 1 - z 2) * complexMinkowskiSq (z 0 - z 1) =
      complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2) :=
    mul_comm _ _
  rw [hS, hP]
  exact ⟨hI₂, hI₁, hSim, hPim, hQ⟩

private lemma p54_collinear_inter_kwObstructed_fst {u v : Fin 4 → ℂ} {t : ℝ} (ht0 : 0 < t)
    (hre : (complexMinkowskiSq (u - v)).re < 0)
    (him : 0 < (complexMinkowskiSq (u - v)).im) :
    ![((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v, u, v] ∈ kwObstructedSet3 1 := by
  let m : Fin 4 → ℂ := ((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v
  let z : Fin 3 → Fin 4 → ℂ := ![m, u, v]
  let W : ℂ := complexMinkowskiSq (u - v)
  let X : ℝ := W.re
  let Y : ℝ := W.im
  have h01_diff : z 0 - z 1 = -(((t : ℝ) : ℂ) • (u - v)) := by
    ext k
    simp only [z, m, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h12_diff : z 1 - z 2 = u - v := by ext k; simp [z]
  have h02_diff : z 0 - z 2 = ((1 - t : ℝ) : ℂ) • (u - v) := by
    ext k
    simp only [z, m, Matrix.cons_val_zero, Matrix.cons_val, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hW₁ : complexMinkowskiSq (z 0 - z 1) = ((t ^ 2 : ℝ) : ℂ) * W := by
    rw [h01_diff, complexMinkowskiSq_neg, complexMinkowskiSq_smul, ← Complex.ofReal_pow]
  have hW₂ : complexMinkowskiSq (z 1 - z 2) = W := by rw [h12_diff]
  have hW₃ : complexMinkowskiSq (z 0 - z 2) = (((1 - t) ^ 2 : ℝ) : ℂ) * W := by
    rw [h02_diff, complexMinkowskiSq_smul, ← Complex.ofReal_pow]
  dsimp [kwObstructedSet3]
  change 0 < (complexMinkowskiSq (z 0 - z 1)).im ∧
      0 < (complexMinkowskiSq (z 1 - z 2)).im ∧
      0 < (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
        complexMinkowskiSq (z 0 - z 2)).im ∧
      (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im < 0 ∧
      (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im ^ 2 -
        (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
          complexMinkowskiSq (z 0 - z 2)).re *
          (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
            complexMinkowskiSq (z 0 - z 2)).im *
          (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im +
        (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).re *
          (complexMinkowskiSq (z 0 - z 1) + complexMinkowskiSq (z 1 - z 2) -
            complexMinkowskiSq (z 0 - z 2)).im ^ 2 < 0
  rw [hW₁, hW₂, hW₃]
  have hS_eq :
      ((t ^ 2 : ℝ) : ℂ) * W + W - (((1 - t) ^ 2 : ℝ) : ℂ) * W = ((2 * t : ℝ) : ℂ) * W := by
    push_cast
    ring
  have hP_eq : (((t ^ 2 : ℝ) : ℂ) * W) * W = ((t ^ 2 : ℝ) : ℂ) * (W * W) := by ring
  rw [hS_eq, hP_eq]
  have hW1_im : (((t ^ 2 : ℝ) : ℂ) * W).im = t ^ 2 * Y := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Y]
  have hS_re : (((2 * t : ℝ) : ℂ) * W).re = 2 * t * X := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, X]
  have hS_im : (((2 * t : ℝ) : ℂ) * W).im = 2 * t * Y := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Y]
  have hP_re : (((t ^ 2 : ℝ) : ℂ) * (W * W)).re = t ^ 2 * (X ^ 2 - Y ^ 2) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, X, Y]
    ring
  have hP_im : (((t ^ 2 : ℝ) : ℂ) * (W * W)).im = 2 * t ^ 2 * X * Y := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, X, Y]
    ring
  rw [hW1_im, hS_re, hS_im, hP_re, hP_im]
  have hX : X < 0 := hre
  have hY : 0 < Y := him
  refine ⟨mul_pos (sq_pos_of_pos ht0) hY, hY, mul_pos (mul_pos two_pos ht0) hY, ?_, ?_⟩
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos two_pos (sq_pos_of_pos ht0)) hX) hY
  · have hQ_id :
        (2 * t ^ 2 * X * Y) ^ 2 - (2 * t * X) * (2 * t * Y) * (2 * t ^ 2 * X * Y) +
          (t ^ 2 * (X ^ 2 - Y ^ 2)) * (2 * t * Y) ^ 2 = -4 * t ^ 4 * Y ^ 4 := by ring
    rw [hQ_id]
    have h4 : 0 < 4 * t ^ 4 * Y ^ 4 := by positivity
    linarith

private lemma p54_collinear_inter_kwObstructed {u v : Fin 4 → ℂ} {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hre : (complexMinkowskiSq (u - v)).re < 0)
    (him : 0 < (complexMinkowskiSq (u - v)).im) :
    let m : Fin 4 → ℂ := ((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v
    ![m, u, v] ∈ kwObstructedSet3 1 ∧ ![u, v, m] ∈ kwObstructedSet3 1 := by
  refine ⟨p54_collinear_inter_kwObstructed_fst ht0 hre him, ?_⟩
  have hvu : v - u = -(u - v) := by abel
  have hre' : (complexMinkowskiSq (v - u)).re < 0 := by
    rw [hvu, complexMinkowskiSq_neg]
    exact hre
  have him' : 0 < (complexMinkowskiSq (v - u)).im := by
    rw [hvu, complexMinkowskiSq_neg]
    exact him
  have hf := p54_collinear_inter_kwObstructed_fst (u := v) (v := u) (t := 1 - t)
    (sub_pos.mpr ht1) hre' him'
  have hrev := p54_kwObstructedSet3_rev hf
  have h_eq : (![((1 - (1 - t) : ℝ) : ℂ) • v + ((1 - t : ℝ) : ℂ) • u, v, u] ∘ Fin.rev) =
      ![u, v, ((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v] := by
    ext k μ
    rcases p54_fin3_cases k with rfl | rfl | rfl
    · rfl
    · rfl
    · change (((1 - (1 - t) : ℝ) : ℂ) • v + ((1 - t : ℝ) : ℂ) • u) μ =
          (((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v) μ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
  rwa [h_eq] at hrev

private def p54_subdiv4ObstructedSet : Set (Fin 4 → Fin 4 → ℂ) :=
  {z | ![z 2, z 0, z 3] ∈ kwObstructedSet3 1 ∧
       ![z 0, z 3, z 2] ∈ kwObstructedSet3 1 ∧
       ![z 1, z 0, z 2] ∈ kwObstructedSet3 1 ∧
       ![z 0, z 2, z 1] ∈ kwObstructedSet3 1}

private lemma p54_isOpen_subdiv4ObstructedSet : IsOpen p54_subdiv4ObstructedSet := by
  have h_trip : ∀ i j k : Fin 4, Continuous (fun z : Fin 4 → Fin 4 → ℂ => ![z i, z j, z k]) := by
    intro i j k
    refine continuous_pi fun r => ?_
    rcases p54_fin3_cases r with rfl | rfl | rfl
    · exact continuous_apply i
    · exact continuous_apply j
    · exact continuous_apply k
  have h1 : IsOpen {z : Fin 4 → Fin 4 → ℂ | ![z 2, z 0, z 3] ∈ kwObstructedSet3 1} :=
    (isOpen_kwObstructedSet3 1).preimage (h_trip 2 0 3)
  have h2 : IsOpen {z : Fin 4 → Fin 4 → ℂ | ![z 0, z 3, z 2] ∈ kwObstructedSet3 1} :=
    (isOpen_kwObstructedSet3 1).preimage (h_trip 0 3 2)
  have h3 : IsOpen {z : Fin 4 → Fin 4 → ℂ | ![z 1, z 0, z 2] ∈ kwObstructedSet3 1} :=
    (isOpen_kwObstructedSet3 1).preimage (h_trip 1 0 2)
  have h4 : IsOpen {z : Fin 4 → Fin 4 → ℂ | ![z 0, z 2, z 1] ∈ kwObstructedSet3 1} :=
    (isOpen_kwObstructedSet3 1).preimage (h_trip 0 2 1)
  exact h1.inter (h2.inter (h3.inter h4))

private lemma p54_subdiv4_spine_obs {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    subdivEmbed 4 ε₀ (particleMixMap s zStar3) 0 ∈ p54_subdiv4ObstructedSet := by
  let a : Fin 3 → Fin 4 → ℂ := particleMixMap s zStar3
  let z : Fin 4 → Fin 4 → ℂ := subdivEmbed 4 ε₀ a 0
  have ha_obs := particleMixMap_zStar3_mem_kwObstructed_branch02 hs
  have hz_anchor0 : ![z 2, z 0, z 3] = a ∘ permMidThree 0 := by
    ext r μ
    rcases p54_fin3_cases r with rfl | rfl | rfl
    · change subdivEmbed 4 ε₀ a 0 2 μ = a 1 μ
      rw [p54_subdivEmbed4_two_pt]
    · change subdivEmbed 4 ε₀ a 0 0 μ = a 0 μ
      rw [p54_subdivEmbed4_zero_pt]
    · change subdivEmbed 4 ε₀ a 0 3 μ = a 2 μ
      rw [p54_subdivEmbed4_three_pt]
  have hz_anchor2 : ![z 0, z 3, z 2] = a ∘ permMidThree 2 := by
    ext r μ
    rcases p54_fin3_cases r with rfl | rfl | rfl
    · change subdivEmbed 4 ε₀ a 0 0 μ = a 0 μ
      rw [p54_subdivEmbed4_zero_pt]
    · change subdivEmbed 4 ε₀ a 0 3 μ = a 2 μ
      rw [p54_subdivEmbed4_three_pt]
    · change subdivEmbed 4 ε₀ a 0 2 μ = a 1 μ
      rw [p54_subdivEmbed4_two_pt]
  let t : ℝ := ε₀ / 2
  have ht0 : 0 < t := half_pos hε₀
  have ht1 : t < 1 := by dsimp [t]; linarith
  have hz1_eq : z 1 = ((1 - t : ℝ) : ℂ) • z 0 + ((t : ℝ) : ℂ) • z 2 := by
    ext k
    dsimp [z, t]
    rw [p54_subdivEmbed4_one_pt, p54_subdivEmbed4_zero_pt, p54_subdivEmbed4_two_pt]
    simp
  let μ : ℝ := 1 - (3 / 2 : ℝ) * s + (3 / 4 : ℝ) * s ^ 2
  have hμ_pos : 0 < μ := by
    have hs0 := hs.1
    have hs1 := hs.2
    dsimp [μ]
    nlinarith [sq_nonneg (s - 1 / 2)]
  have hsq_02 : complexMinkowskiSq (z 0 - z 2) = (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) := by
    have hd : z 0 - z 2 = a 0 - a 1 := by
      dsimp [z]
      rw [p54_subdivEmbed4_zero_pt, p54_subdivEmbed4_two_pt]
    rw [hd, complexMinkowskiSq_explicit]
    have h00 : a 0 0 = 0 := by simp [a, particleMixMap, zStar3, xEq3]
    have h01 : a 0 1 = 5 - 3 * Complex.I := by simp [a, particleMixMap, zStar3, xEq3]
    have h02 : a 0 2 = 0 := by simp [a, particleMixMap, zStar3, xEq3]
    have h03 : a 0 3 = 0 := by simp [a, particleMixMap, zStar3, xEq3]
    have h10 : a 1 0 = 0 := by simp [a, particleMixMap, zStar3, xEq3]
    have h11 : a 1 1 = ((s / 2 : ℝ) : ℂ) * (5 - 3 * Complex.I) := by
      simp [a, particleMixMap, zStar3, xEq3]
    have h12 : a 1 2 = ((1 - s : ℝ) : ℂ) * (5 - 3 * Complex.I) := by
      simp [a, particleMixMap, zStar3, xEq3]
    have h13 : a 1 3 = ((s / 2 : ℝ) : ℂ) * (5 - 3 * Complex.I) := by
      simp [a, particleMixMap, zStar3, xEq3]
    have hs0' : (a 0 - a 1) 0 = 0 := by simp [h00, h10]
    have hs1' : (a 0 - a 1) 1 = (5 - 3 * Complex.I) * (1 - (s : ℂ) / 2) := by
      simp only [Pi.sub_apply, h01, h11, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    have hs2' : (a 0 - a 1) 2 = -(5 - 3 * Complex.I) * (1 - (s : ℂ)) := by
      simp only [Pi.sub_apply, h02, h12, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    have hs3' : (a 0 - a 1) 3 = -(5 - 3 * Complex.I) * ((s : ℂ) / 2) := by
      simp only [Pi.sub_apply, h03, h13, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    have hsq53 : -2 * (5 - 3 * Complex.I) ^ 2 = (-32 : ℂ) + 60 * Complex.I := by
      apply Complex.ext <;> simp [sq] <;> norm_num
    have hpoly :
        0 ^ 2 - ((5 - 3 * Complex.I) * (1 - (s : ℂ) / 2)) ^ 2 -
          (-(5 - 3 * Complex.I) * (1 - (s : ℂ))) ^ 2 -
          (-(5 - 3 * Complex.I) * ((s : ℂ) / 2)) ^ 2 =
        ((1 : ℂ) - (3 / 2 : ℂ) * (s : ℂ) + (3 / 4 : ℂ) * (s : ℂ) ^ 2) *
          (-2 * (5 - 3 * Complex.I) ^ 2) := by ring
    rw [hs0', hs1', hs2', hs3', hpoly, hsq53]
    dsimp [μ]
    push_cast
    ring
  have hre : (complexMinkowskiSq (z 0 - z 2)).re < 0 := by
    rw [hsq_02]
    simp
    linarith [hμ_pos]
  have him : 0 < (complexMinkowskiSq (z 0 - z 2)).im := by
    rw [hsq_02]
    simp
    linarith [hμ_pos]
  have h_coll := p54_collinear_inter_kwObstructed ht0 ht1 hre him
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ![z 2, z 0, z 3] ∈ kwObstructedSet3 1
    rw [hz_anchor0]
    exact ha_obs.1
  · change ![z 0, z 3, z 2] ∈ kwObstructedSet3 1
    rw [hz_anchor2]
    exact ha_obs.2
  · change ![z 1, z 0, z 2] ∈ kwObstructedSet3 1
    rw [hz1_eq]
    exact h_coll.1
  · change ![z 0, z 2, z 1] ∈ kwObstructedSet3 1
    rw [hz1_eq]
    exact h_coll.2

private lemma p54_mem_extendedTube4_of_obstructed {z : Fin 4 → Fin 4 → ℂ}
    (hz_obs : z ∈ p54_subdiv4ObstructedSet) (hz_perm : z ∈ permutedExtendedTube 4) :
    z ∈ extended_tube_n 4 := by
  rcases Set.mem_iUnion.mp hz_perm with ⟨π, hzπ⟩
  let q : Fin 4 → Fin 4 := if π.symm 0 < π.symm 3 then π.symm else Fin.rev ∘ π.symm
  let w : Fin 4 → Fin 4 → ℂ := if π.symm 0 < π.symm 3 then z ∘ π else (z ∘ π) ∘ Fin.rev
  have hw_ext : w ∈ extended_tube_n 4 := by
    dsimp [w]
    split_ifs
    · exact hzπ
    · exact (extended_tube_rev_iff 4 (z ∘ π)).mpr hzπ
  have hwq : w ∘ q = z := by
    dsimp [w, q]
    split_ifs <;> ext i μ
    · change z (π (π.symm i)) μ = z i μ; simp
    · change z (π (Fin.rev (Fin.rev (π.symm i)))) μ = z i μ; simp [Fin.rev_rev]
  have hq_inj : Function.Injective q := by
    dsimp [q]
    split_ifs
    · exact π.symm.injective
    · exact Fin.rev_injective.comp π.symm.injective
  have hq03 : q 0 < q 3 := by
    dsimp [q]
    split_ifs with hlt
    · exact hlt
    · have hne : π.symm 0 ≠ π.symm 3 := π.symm.injective.ne (by decide)
      have hgt : π.symm 3 < π.symm 0 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      exact Fin.rev_lt_rev.mpr hgt
  have h_rule : ∀ a b c : Fin 4, q a < q b → q b < q c →
      ¬ (![z a, z b, z c] ∈ kwObstructedSet3 1) := by
    intro a b c hab hbc hobs
    let ϕ : Fin 3 → Fin 4 := ![q a, q b, q c]
    have hϕ_strict : StrictMono ϕ := by
      intro i j hij
      rcases p54_fin3_cases i with rfl | rfl | rfl <;>
        rcases p54_fin3_cases j with rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ hij)
      · exact hab
      · exact lt_trans hab hbc
      · exact False.elim (by omega)
      · exact False.elim (lt_irrefl _ hij)
      · exact hbc
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (lt_irrefl _ hij)
    have hcomp : ![z a, z b, z c] = w ∘ ϕ := by
      ext r μ
      rcases p54_fin3_cases r with rfl | rfl | rfl <;>
        exact congrFun (congrFun hwq.symm _) μ
    have hex : ![z a, z b, z c] ∈ extended_tube_n 3 := by
      rw [hcomp]
      exact extended_tube_comp_strictMono hϕ_strict hw_ext
    exact not_mem_extendedTube_of_mem_kwObstructedSet3 hobs
      (by simpa [Equiv.Perm.coe_one, Function.comp_id] using hex)
  rcases hz_obs with ⟨h203, h032, h102, h021⟩
  have h02 : q 0 < q 2 := by
    by_contra h
    exact h_rule 2 0 3 (lt_of_le_of_ne (not_lt.mp h) (hq_inj.ne (by decide))) hq03 h203
  have h23 : q 2 < q 3 := by
    by_contra h
    exact h_rule 0 3 2 hq03 (lt_of_le_of_ne (not_lt.mp h) (hq_inj.ne (by decide))) h032
  have h01 : q 0 < q 1 := by
    by_contra h
    exact h_rule 1 0 2 (lt_of_le_of_ne (not_lt.mp h) (hq_inj.ne (by decide))) h02 h102
  have h12 : q 1 < q 2 := by
    by_contra h
    exact h_rule 0 2 1 h02 (lt_of_le_of_ne (not_lt.mp h) (hq_inj.ne (by decide))) h021
  have hq_id : q = id := by
    have hq0_v : (q 0).val < (q 1).val := h01
    have hq1_v : (q 1).val < (q 2).val := h12
    have hq2_v : (q 2).val < (q 3).val := h23
    have hq3_lt : (q 3).val < 4 := (q 3).isLt
    ext i
    rcases p54_fin4_cases i with rfl | rfl | rfl | rfl
    · change (q 0).val = 0; omega
    · change (q 1).val = 1; omega
    · change (q 2).val = 2; omega
    · change (q 3).val = 3; omega
  have hzw : z = w := by rw [← hwq, hq_id]; rfl
  rwa [hzw]

private lemma p54_isPreconnected_subdiv4_inter_extendedTube {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) {B : Set (Fin 3 → Fin 4 → ℂ)}
    (hB_pre : IsPreconnected B) (hr_half : particleMixMap (1 / 2) '' B ⊆ extended_tube_n 3)
    {r : ℝ} (hr : 0 < r) :
    IsPreconnected ((subdivHomeo 4 (by decide : 3 ≤ 4) ε₀ ''
      (particleMixTube B (1 / 2) ×ˢ Metric.ball (0 : Fin 1 → Fin 4 → ℂ) r)) ∩
        extended_tube_n 4) := by
  let Dδ : Set (Fin 1 → Fin 4 → ℂ) := Metric.ball 0 r
  let H := subdivHomeo 4 (by decide : 3 ≤ 4) ε₀
  let W : Set (Fin 4 → Fin 4 → ℂ) := H '' (particleMixTube B (1 / 2) ×ˢ Dδ)
  let T : Set (Fin 4 → Fin 4 → ℂ) := W ∩ extended_tube_n 4
  let S₀ : Set (Fin 4 → Fin 4 → ℂ) :=
    (fun a => subdivEmbed 4 ε₀ a 0) '' (particleMixTube B (1 / 2) ∩ extended_tube_n 3)
  have hS₀_cont : Continuous (fun a : Fin 3 → Fin 4 → ℂ => subdivEmbed 4 ε₀ a 0) :=
    p54_continuous_subdivEmbed4_comp ε₀ continuous_id continuous_const
  have hS₀_pre : IsPreconnected S₀ :=
    (isPreconnected_particleMixTube_inter_extendedTube hB_pre (by norm_num) (by norm_num)
      hr_half).image _ hS₀_cont.continuousOn
  have hS₀_sub : S₀ ⊆ T := by
    rintro _ ⟨a, ⟨ha_mix, ha_et⟩, rfl⟩
    refine ⟨⟨(a, 0), ⟨ha_mix, Metric.mem_ball_self hr⟩, rfl⟩, ?_⟩
    exact subdivEmbed_zero_mem_extended_tube (by decide : 3 ≤ 4) hε₀ hε₁ ha_et
  have h_join : ∀ z ∈ T, ∃ P : Set (Fin 4 → Fin 4 → ℂ),
      IsPreconnected P ∧ z ∈ P ∧ P ⊆ T ∧ (P ∩ S₀).Nonempty := by
    rintro z ⟨⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩, hz_et⟩
    rcases Set.mem_iUnion.mp hz_et with ⟨Λ, w, hw_fwd, hw_eq⟩
    dsimp only at hw_eq
    have hw_eq' : Λ • w = subdivEmbed 4 ε₀ a δ := hw_eq
    let a' : Fin 3 → Fin 4 → ℂ := fun k => Λ⁻¹ • a k
    let δ' : Fin 1 → Fin 4 → ℂ := fun m => Λ⁻¹ • δ m
    have hw_sub : w = subdivEmbed 4 ε₀ a' δ' := by
      have h1 : Λ⁻¹ • (Λ • w) = Λ⁻¹ • subdivEmbed 4 ε₀ a δ := congrArg (Λ⁻¹ • ·) hw_eq'
      have h_inv : Λ⁻¹ • (Λ • w) = w := inv_smul_smul Λ w
      rw [h_inv, p54_subdivEmbed4_lorentz_smul] at h1
      exact h1
    have ha'_eq : w ∘ subdivAnchorIdx 4 (by decide : 3 ≤ 4) = a' := by
      rw [hw_sub]
      exact subdivEmbed_anchorIdx (by decide : 3 ≤ 4) ε₀ a' δ'
    have ha'_fwd : a' ∈ forward_tube_n 3 := by
      rw [← ha'_eq]
      exact forward_tube_comp_strictMono (subdivAnchorIdx_strictMono 4 (by decide : 3 ≤ 4)) hw_fwd
    have ha_et : a ∈ extended_tube_n 3 := by
      refine Set.mem_iUnion.mpr ⟨Λ, a', ha'_fwd, ?_⟩
      ext k μ
      exact congrFun (smul_inv_smul Λ (a k)) μ
    have hw₀_fwd : subdivEmbed 4 ε₀ a' 0 ∈ forward_tube_n 4 :=
      subdivEmbed_zero_mem_forward_tube (by decide : 3 ≤ 4) hε₀ hε₁ ha'_fwd
    let γ : ℝ → (Fin 4 → Fin 4 → ℂ) := fun t => subdivEmbed 4 ε₀ a ((1 - t) • δ)
    have hγ_cont : Continuous γ :=
      p54_continuous_subdivEmbed4_comp ε₀ continuous_const
        ((continuous_const.sub continuous_id).smul continuous_const)
    let P : Set (Fin 4 → Fin 4 → ℂ) := γ '' Set.Icc (0 : ℝ) 1
    have hP_pre : IsPreconnected P :=
      (convex_Icc (0 : ℝ) 1).isPreconnected.image _ hγ_cont.continuousOn
    have hzP : subdivEmbed 4 ε₀ a δ ∈ P :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by dsimp [γ]; rw [sub_zero, one_smul]⟩
    have hγ1 : γ 1 = subdivEmbed 4 ε₀ a 0 := by dsimp [γ]; rw [sub_self, zero_smul]
    have hPS₀ : (P ∩ S₀).Nonempty :=
      ⟨subdivEmbed 4 ε₀ a 0, ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩, ⟨a, ⟨ha_mix, ha_et⟩, rfl⟩⟩
    have hP_sub : P ⊆ T := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hδ_t : (1 - t) • δ ∈ Dδ := by
        dsimp [Dδ]
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht1)]
        have hδ_lt : ‖δ‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hδ
        calc (1 - t) * ‖δ‖ ≤ 1 * ‖δ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ = ‖δ‖ := one_mul _
          _ < r := hδ_lt
      refine ⟨⟨(a, (1 - t) • δ), ⟨ha_mix, hδ_t⟩, rfl⟩, ?_⟩
      let w_t : Fin 4 → Fin 4 → ℂ := fun i =>
        ((1 - t : ℝ) : ℂ) • w i + (t : ℂ) • subdivEmbed 4 ε₀ a' 0 i
      have hw_t_fwd : w_t ∈ forward_tube_n 4 := by
        intro i hi
        have h1 : (fun k => -((w i - w ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone := hw_fwd i hi
        have h2 : (fun k => -((subdivEmbed 4 ε₀ a' 0 i -
            subdivEmbed 4 ε₀ a' 0 ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone :=
          hw₀_fwd i hi
        have him : (fun k => -((w_t i - w_t ⟨i.val + 1, hi⟩) k).im) =
            (1 - t) • (fun k => -((w i - w ⟨i.val + 1, hi⟩) k).im) +
              t • (fun k => -((subdivEmbed 4 ε₀ a' 0 i -
                subdivEmbed 4 ε₀ a' 0 ⟨i.val + 1, hi⟩) k).im) := by
          ext k
          simp only [w_t, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
            Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            add_zero]
          ring
        change (fun k => -((w_t i - w_t ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
        rw [him]
        exact forward_light_cone_convex h1 h2 (sub_nonneg.mpr ht1) ht0 (by ring)
      have hΛw_t : Λ • w_t = γ t := by
        have hw_c : w_t = subdivEmbed 4 ε₀ a' ((1 - t) • δ') := by
          ext i μ
          rcases p54_fin4_cases i with rfl | rfl | rfl | rfl
          · simp only [w_t, hw_sub, p54_subdivEmbed4_zero_pt, Complex.ofReal_sub,
              Complex.ofReal_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · simp only [w_t, hw_sub, p54_subdivEmbed4_one_pt, Pi.zero_apply, Pi.smul_apply,
              smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Pi.add_apply,
              Complex.real_smul]
            ring
          · simp only [w_t, hw_sub, p54_subdivEmbed4_two_pt, Complex.ofReal_sub,
              Complex.ofReal_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · simp only [w_t, hw_sub, p54_subdivEmbed4_three_pt, Complex.ofReal_sub,
              Complex.ofReal_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hΛ_d : (fun m : Fin 1 => Λ • ((1 - t) • δ') m) = (1 - t) • δ := by
          ext m μ
          change (Λ.val.val *ᵥ (((1 - t : ℝ) : ℂ) • (Λ⁻¹.val.val *ᵥ δ m))) μ =
            (((1 - t : ℝ) : ℂ) • δ m) μ
          rw [Matrix.mulVec_smul]
          have hs' : Λ.val.val *ᵥ (Λ⁻¹.val.val *ᵥ δ m) = δ m := smul_inv_smul Λ (δ m)
          rw [hs']
        have hΛ_a : (fun k => Λ • a' k) = a := by
          ext k μ
          exact congrFun (smul_inv_smul Λ (a k)) μ
        rw [hw_c, p54_subdivEmbed4_lorentz_smul]
        change subdivEmbed 4 ε₀ (fun k => Λ • a' k) (fun m => Λ • ((1 - t) • δ') m) = γ t
        rw [hΛ_a, hΛ_d]
      refine Set.mem_iUnion.mpr ⟨Λ, w_t, hw_t_fwd, hΛw_t⟩
    exact ⟨P, hP_pre, hzP, hP_sub, hPS₀⟩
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

private noncomputable def p54_choleskyModel (c1 a1 a2 b1 b2 b0 : ℂ) : Fin 4 → Fin 4 → ℂ :=
  let v1 : Fin 4 → ℂ := ![0, 1, 0, -1]
  let v2 : Fin 4 → ℂ := ![0, -1, 2, -1]
  let z3 : Fin 4 → ℂ := ![0, 0, 0, c1]
  ![z3 + c1 • v1, z3 + ![b0, 0, 0, 0] + b1 • v1 + b2 • v2, z3 + a1 • v1 + a2 • v2, z3]

private lemma p54_choleskyModel_eq (c1 a1 a2 b1 b2 b0 : ℂ) :
    p54_choleskyModel c1 a1 a2 b1 b2 b0 =
      ![![0, c1, 0, 0],
        ![b0, b1 - b2, 2 * b2, c1 - b1 - b2],
        ![0, a1 - a2, 2 * a2, c1 - a1 - a2],
        ![0, 0, 0, c1]] := by
  ext i μ
  rcases p54_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p54_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [p54_choleskyModel] <;> ring

private noncomputable def p54_sigma4_c1 (W : Fin 6 → ℂ) : ℂ := csqrtC (-W 5 / 2)

private noncomputable def p54_sigma4_a1 (W : Fin 6 → ℂ) : ℂ :=
  (W 3 - W 5 - W 2) / (4 * p54_sigma4_c1 W)

private noncomputable def p54_sigma4_rad2 (W : Fin 6 → ℂ) : ℂ :=
  (-W 2 - 2 * p54_sigma4_a1 W ^ 2) / 6

private noncomputable def p54_sigma4_a2 (W : Fin 6 → ℂ) : ℂ := csqrtC (p54_sigma4_rad2 W)

private noncomputable def p54_sigma4_b1 (W : Fin 6 → ℂ) : ℂ :=
  (W 0 - W 5 - W 4) / (4 * p54_sigma4_c1 W)

private noncomputable def p54_sigma4_b2 (W : Fin 6 → ℂ) : ℂ :=
  (W 1 - W 2 - W 4 - 4 * p54_sigma4_a1 W * p54_sigma4_b1 W) / (12 * p54_sigma4_a2 W)

private noncomputable def p54_sigma4_rad0 (W : Fin 6 → ℂ) : ℂ :=
  W 4 + 2 * p54_sigma4_b1 W ^ 2 + 6 * p54_sigma4_b2 W ^ 2

private noncomputable def p54_sigma4_b0 (W : Fin 6 → ℂ) : ℂ := csqrtC (p54_sigma4_rad0 W)

private noncomputable def p54_sigma4 (W : Fin 6 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  p54_choleskyModel (p54_sigma4_c1 W) (p54_sigma4_a1 W) (p54_sigma4_a2 W)
    (p54_sigma4_b1 W) (p54_sigma4_b2 W) (p54_sigma4_b0 W)

private def p54_sigma4Dom : Set (Fin 6 → ℂ) :=
  {W | 0 < (-W 5 / 2).re ∧ 0 < (p54_sigma4_rad2 W).re ∧ 0 < (p54_sigma4_rad0 W).re}

private lemma p54_sigma4_diffAt {W : Fin 6 → ℂ} (hW : W ∈ p54_sigma4Dom) :
    DifferentiableAt ℂ p54_sigma4 W ∧
      DifferentiableAt ℂ p54_sigma4_rad2 W ∧
      DifferentiableAt ℂ p54_sigma4_rad0 W := by
  rcases hW with ⟨hc1_re, ha2_re, hb0_re⟩
  have h5_slit : -W 5 / 2 ∈ Complex.slitPlane := Or.inl hc1_re
  have ha2_slit : p54_sigma4_rad2 W ∈ Complex.slitPlane := Or.inl ha2_re
  have hb0_slit : p54_sigma4_rad0 W ∈ Complex.slitPlane := Or.inl hb0_re
  have hc1_ne : p54_sigma4_c1 W ≠ 0 := csqrtC_ne_zero h5_slit
  have ha2_ne : p54_sigma4_a2 W ≠ 0 := csqrtC_ne_zero ha2_slit
  have dc (k : Fin 6) : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V k) W :=
    differentiable_apply k W
  have h5n : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => -V 5) W := (dc 5).neg
  have hrad1_diff : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => -V 5 / 2) W := by
    have hmul : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => -V 5 * (2 : ℂ)⁻¹) W :=
      h5n.mul_const ((2 : ℂ)⁻¹)
    simpa only [div_eq_mul_inv] using hmul
  have hc1_diff : DifferentiableAt ℂ p54_sigma4_c1 W :=
    (differentiableAt_csqrtC h5_slit).comp W hrad1_diff
  have ha1_diff : DifferentiableAt ℂ p54_sigma4_a1 W := by
    have hnum : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V 3 - V 5 - V 2) W :=
      ((dc 3).sub (dc 5)).sub (dc 2)
    have hden : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (4 * p54_sigma4_c1 V)⁻¹) W :=
      (hc1_diff.const_mul 4).fun_inv (mul_ne_zero (by norm_num) hc1_ne)
    exact (hnum.fun_mul hden).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V => div_eq_mul_inv _ _)
  have hrad2_diff : DifferentiableAt ℂ p54_sigma4_rad2 W := by
    have hnum : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => -V 2 - 2 * p54_sigma4_a1 V ^ 2) W :=
      (dc 2).neg.sub ((ha1_diff.pow 2).const_mul 2)
    exact (hnum.mul_const ((6 : ℂ)⁻¹)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V => div_eq_mul_inv _ _)
  have ha2_diff : DifferentiableAt ℂ p54_sigma4_a2 W :=
    (differentiableAt_csqrtC ha2_slit).comp W hrad2_diff
  have hb1_diff : DifferentiableAt ℂ p54_sigma4_b1 W := by
    have hnum : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V 0 - V 5 - V 4) W :=
      ((dc 0).sub (dc 5)).sub (dc 4)
    have hden : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (4 * p54_sigma4_c1 V)⁻¹) W :=
      (hc1_diff.const_mul 4).fun_inv (mul_ne_zero (by norm_num) hc1_ne)
    exact (hnum.fun_mul hden).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V => div_eq_mul_inv _ _)
  have hb2_diff : DifferentiableAt ℂ p54_sigma4_b2 W := by
    have hnum : DifferentiableAt ℂ
        (fun V : Fin 6 → ℂ => V 1 - V 2 - V 4 - 4 * p54_sigma4_a1 V * p54_sigma4_b1 V) W :=
      (((dc 1).sub (dc 2)).sub (dc 4)).sub ((ha1_diff.const_mul 4).fun_mul hb1_diff)
    have hden : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (12 * p54_sigma4_a2 V)⁻¹) W :=
      (ha2_diff.const_mul 12).fun_inv (mul_ne_zero (by norm_num) ha2_ne)
    exact (hnum.fun_mul hden).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V => div_eq_mul_inv _ _)
  have hrad0_diff : DifferentiableAt ℂ p54_sigma4_rad0 W :=
    ((dc 4).add ((hb1_diff.pow 2).const_mul 2)).add ((hb2_diff.pow 2).const_mul 6)
  have hb0_diff : DifferentiableAt ℂ p54_sigma4_b0 W :=
    (differentiableAt_csqrtC hb0_slit).comp W hrad0_diff
  have hsigma : DifferentiableAt ℂ p54_sigma4 W := by
    have hσ_eq : p54_sigma4 = fun V : Fin 6 → ℂ =>
        ![![0, p54_sigma4_c1 V, 0, 0],
          ![p54_sigma4_b0 V, p54_sigma4_b1 V - p54_sigma4_b2 V, 2 * p54_sigma4_b2 V,
            p54_sigma4_c1 V - p54_sigma4_b1 V - p54_sigma4_b2 V],
          ![0, p54_sigma4_a1 V - p54_sigma4_a2 V, 2 * p54_sigma4_a2 V,
            p54_sigma4_c1 V - p54_sigma4_a1 V - p54_sigma4_a2 V],
          ![0, 0, 0, p54_sigma4_c1 V]] := by
      ext V i μ
      exact congrFun (congrFun (p54_choleskyModel_eq _ _ _ _ _ _) i) μ
    rw [hσ_eq]
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun μ => ?_
    fin_cases i <;> fin_cases μ
    · exact differentiableAt_const (0 : ℂ)
    · exact hc1_diff
    · exact differentiableAt_const (0 : ℂ)
    · exact differentiableAt_const (0 : ℂ)
    · exact hb0_diff
    · exact hb1_diff.sub hb2_diff
    · exact hb2_diff.const_mul 2
    · exact ((hc1_diff.sub hb1_diff).sub hb2_diff)
    · exact differentiableAt_const (0 : ℂ)
    · exact ha1_diff.sub ha2_diff
    · exact ha2_diff.const_mul 2
    · exact ((hc1_diff.sub ha1_diff).sub ha2_diff)
    · exact differentiableAt_const (0 : ℂ)
    · exact differentiableAt_const (0 : ℂ)
    · exact differentiableAt_const (0 : ℂ)
    · exact hc1_diff
  exact ⟨hsigma, hrad2_diff, hrad0_diff⟩

private lemma p54_continuousAt_re_pos_nhds {X : Type*} [TopologicalSpace X] {f : X → ℂ} {W : X}
    (hf : ContinuousAt f W) (hre : 0 < (f W).re) :
    {V : X | 0 < (f V).re} ∈ nhds W := by
  have hmem : Set.Ioi (0 : ℝ) ∈ nhds (f W).re :=
    (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hre
  exact (Complex.continuous_re.continuousAt.comp hf).preimage_mem_nhds hmem

private lemma p54_isOpen_sigma4Dom : IsOpen p54_sigma4Dom := by
  rw [isOpen_iff_mem_nhds]
  intro W hW
  rcases p54_sigma4_diffAt hW with ⟨_, hrad2_diff, hrad0_diff⟩
  rcases hW with ⟨hc1_re, ha2_re, hb0_re⟩
  have h5_at : ContinuousAt (fun V : Fin 6 → ℂ => -V 5 / 2) W :=
    ((continuous_apply (5 : Fin 6) : Continuous fun V : Fin 6 → ℂ =>
      V 5).continuousAt.neg).div_const (2 : ℂ)
  exact Filter.inter_mem (p54_continuousAt_re_pos_nhds h5_at hc1_re)
    (Filter.inter_mem (p54_continuousAt_re_pos_nhds hrad2_diff.continuousAt ha2_re)
      (p54_continuousAt_re_pos_nhds hrad0_diff.continuousAt hb0_re))

private lemma p54_differentiableOn_sigma4 : DifferentiableOn ℂ p54_sigma4 p54_sigma4Dom :=
  fun _ hW => (p54_sigma4_diffAt hW).1.differentiableWithinAt

private lemma p54_invariantMap4_choleskyModel (c1 a1 a2 b1 b2 b0 : ℂ) :
    invariantMap4 (p54_choleskyModel c1 a1 a2 b1 b2 b0) =
      ![b0 ^ 2 - 2 * c1 ^ 2 + 4 * c1 * b1 - 2 * b1 ^ 2 - 6 * b2 ^ 2,
        b0 ^ 2 - 2 * (a1 - b1) ^ 2 - 6 * (a2 - b2) ^ 2,
        -2 * a1 ^ 2 - 6 * a2 ^ 2,
        -2 * c1 ^ 2 + 4 * c1 * a1 - 2 * a1 ^ 2 - 6 * a2 ^ 2,
        b0 ^ 2 - 2 * b1 ^ 2 - 6 * b2 ^ 2,
        -2 * c1 ^ 2] := by
  ext k
  rcases p54_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · first
      | rw [invariantMap4_apply_zero]
      | rw [invariantMap4_apply_one]
      | rw [invariantMap4_apply_two]
      | rw [invariantMap4_apply_three]
      | rw [invariantMap4_apply_four]
      | rw [invariantMap4_apply_five]
    rw [complexMinkowskiSq_explicit]
    simp only [p54_choleskyModel, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma p54_invariantMap4_sigma4 {W : Fin 6 → ℂ} (hW : W ∈ p54_sigma4Dom) :
    invariantMap4 (p54_sigma4 W) = W := by
  rcases hW with ⟨hc1_re, ha2_re, hb0_re⟩
  have h5_slit : -W 5 / 2 ∈ Complex.slitPlane := Or.inl hc1_re
  have ha2_slit : p54_sigma4_rad2 W ∈ Complex.slitPlane := Or.inl ha2_re
  have hb0_slit : p54_sigma4_rad0 W ∈ Complex.slitPlane := Or.inl hb0_re
  have hc1_ne : p54_sigma4_c1 W ≠ 0 := csqrtC_ne_zero h5_slit
  have ha2_ne : p54_sigma4_a2 W ≠ 0 := csqrtC_ne_zero ha2_slit
  have hc1_sq : p54_sigma4_c1 W ^ 2 = -W 5 / 2 :=
    csqrtC_sq (Complex.slitPlane_ne_zero h5_slit)
  have ha2_sq : p54_sigma4_a2 W ^ 2 = p54_sigma4_rad2 W :=
    csqrtC_sq (Complex.slitPlane_ne_zero ha2_slit)
  have hb0_sq : p54_sigma4_b0 W ^ 2 = p54_sigma4_rad0 W :=
    csqrtC_sq (Complex.slitPlane_ne_zero hb0_slit)
  dsimp [p54_sigma4]
  rw [p54_invariantMap4_choleskyModel]
  have ha1_rel : 4 * p54_sigma4_c1 W * p54_sigma4_a1 W = W 3 - W 5 - W 2 := by
    dsimp [p54_sigma4_a1]
    field_simp [hc1_ne]
  have hb1_rel : 4 * p54_sigma4_c1 W * p54_sigma4_b1 W = W 0 - W 5 - W 4 := by
    dsimp [p54_sigma4_b1]
    field_simp [hc1_ne]
  have hb2_rel : 12 * p54_sigma4_a2 W * p54_sigma4_b2 W =
      W 1 - W 2 - W 4 - 4 * p54_sigma4_a1 W * p54_sigma4_b1 W := by
    dsimp [p54_sigma4_b2]
    field_simp [ha2_ne]
  ext k
  rcases p54_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change p54_sigma4_b0 W ^ 2 - 2 * p54_sigma4_c1 W ^ 2 + 4 * p54_sigma4_c1 W * p54_sigma4_b1 W -
        2 * p54_sigma4_b1 W ^ 2 - 6 * p54_sigma4_b2 W ^ 2 = W 0
    rw [hb0_sq, hc1_sq, hb1_rel]
    dsimp [p54_sigma4_rad0]
    ring
  · change p54_sigma4_b0 W ^ 2 - 2 * (p54_sigma4_a1 W - p54_sigma4_b1 W) ^ 2 -
        6 * (p54_sigma4_a2 W - p54_sigma4_b2 W) ^ 2 = W 1
    have ha2_lin : 6 * p54_sigma4_a2 W ^ 2 = -W 2 - 2 * p54_sigma4_a1 W ^ 2 := by
      rw [ha2_sq]
      dsimp [p54_sigma4_rad2]
      ring
    dsimp [p54_sigma4_rad0] at hb0_sq
    linear_combination hb0_sq - ha2_lin + hb2_rel
  · change -2 * p54_sigma4_a1 W ^ 2 - 6 * p54_sigma4_a2 W ^ 2 = W 2
    rw [ha2_sq]
    dsimp [p54_sigma4_rad2]
    ring
  · change -2 * p54_sigma4_c1 W ^ 2 + 4 * p54_sigma4_c1 W * p54_sigma4_a1 W -
        2 * p54_sigma4_a1 W ^ 2 - 6 * p54_sigma4_a2 W ^ 2 = W 3
    rw [hc1_sq, ha2_sq, ha1_rel]
    dsimp [p54_sigma4_rad2]
    ring
  · change p54_sigma4_b0 W ^ 2 - 2 * p54_sigma4_b1 W ^ 2 - 6 * p54_sigma4_b2 W ^ 2 = W 4
    rw [hb0_sq]
    dsimp [p54_sigma4_rad0]
    ring
  · change -2 * p54_sigma4_c1 W ^ 2 = W 5
    rw [hc1_sq]
    ring

private lemma p54_sigma4_cholesky_recover {c1 a1 a2 b1 b2 b0 : ℂ}
    (hc1_sq_re : 0 < (c1 ^ 2).re) (hc1_re : 0 < c1.re)
    (ha2_sq_re : 0 < (a2 ^ 2).re) (ha2_re : 0 < a2.re)
    (hb0_sq_re : 0 < (b0 ^ 2).re) (hb0_re : 0 < b0.re) :
    let W := invariantMap4 (p54_choleskyModel c1 a1 a2 b1 b2 b0)
    W ∈ p54_sigma4Dom ∧ p54_sigma4 W = p54_choleskyModel c1 a1 a2 b1 b2 b0 := by
  let W := invariantMap4 (p54_choleskyModel c1 a1 a2 b1 b2 b0)
  have hc1_ne : c1 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hc1_re; exact lt_irrefl 0 hc1_re
  have ha2_ne : a2 ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha2_re; exact lt_irrefl 0 ha2_re
  have hW_eq : W = ![b0 ^ 2 - 2 * c1 ^ 2 + 4 * c1 * b1 - 2 * b1 ^ 2 - 6 * b2 ^ 2,
      b0 ^ 2 - 2 * (a1 - b1) ^ 2 - 6 * (a2 - b2) ^ 2,
      -2 * a1 ^ 2 - 6 * a2 ^ 2,
      -2 * c1 ^ 2 + 4 * c1 * a1 - 2 * a1 ^ 2 - 6 * a2 ^ 2,
      b0 ^ 2 - 2 * b1 ^ 2 - 6 * b2 ^ 2,
      -2 * c1 ^ 2] := p54_invariantMap4_choleskyModel c1 a1 a2 b1 b2 b0
  have hW0 : W 0 = b0 ^ 2 - 2 * c1 ^ 2 + 4 * c1 * b1 - 2 * b1 ^ 2 - 6 * b2 ^ 2 :=
    congrFun hW_eq 0
  have hW1 : W 1 = b0 ^ 2 - 2 * (a1 - b1) ^ 2 - 6 * (a2 - b2) ^ 2 := congrFun hW_eq 1
  have hW2 : W 2 = -2 * a1 ^ 2 - 6 * a2 ^ 2 := congrFun hW_eq 2
  have hW3 : W 3 = -2 * c1 ^ 2 + 4 * c1 * a1 - 2 * a1 ^ 2 - 6 * a2 ^ 2 := congrFun hW_eq 3
  have hW4 : W 4 = b0 ^ 2 - 2 * b1 ^ 2 - 6 * b2 ^ 2 := congrFun hW_eq 4
  have hW5 : W 5 = -2 * c1 ^ 2 := congrFun hW_eq 5
  have h5_eq : -W 5 / 2 = c1 ^ 2 := by rw [hW5]; ring
  have hc1_val : p54_sigma4_c1 W = c1 := by
    dsimp [p54_sigma4_c1]
    rw [h5_eq]
    exact csqrtC_eq_of_sq_eq (Or.inl hc1_sq_re) hc1_re rfl
  have ha1_val : p54_sigma4_a1 W = a1 := by
    dsimp [p54_sigma4_a1]
    rw [hc1_val, hW3, hW5, hW2]
    field_simp [hc1_ne]
    ring
  have hrad2_eq : p54_sigma4_rad2 W = a2 ^ 2 := by
    dsimp [p54_sigma4_rad2]
    rw [ha1_val, hW2]
    ring
  have ha2_val : p54_sigma4_a2 W = a2 := by
    dsimp [p54_sigma4_a2]
    rw [hrad2_eq]
    exact csqrtC_eq_of_sq_eq (Or.inl ha2_sq_re) ha2_re rfl
  have hb1_val : p54_sigma4_b1 W = b1 := by
    dsimp [p54_sigma4_b1]
    rw [hc1_val, hW0, hW5, hW4]
    field_simp [hc1_ne]
    ring
  have hb2_val : p54_sigma4_b2 W = b2 := by
    dsimp [p54_sigma4_b2]
    rw [ha1_val, ha2_val, hb1_val, hW1, hW2, hW4]
    field_simp [ha2_ne]
    ring
  have hrad0_eq : p54_sigma4_rad0 W = b0 ^ 2 := by
    dsimp [p54_sigma4_rad0]
    rw [hb1_val, hb2_val, hW4]
    ring
  have hb0_val : p54_sigma4_b0 W = b0 := by
    dsimp [p54_sigma4_b0]
    rw [hrad0_eq]
    exact csqrtC_eq_of_sq_eq (Or.inl hb0_sq_re) hb0_re rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rwa [h5_eq]
  · rwa [hrad2_eq]
  · rwa [hrad0_eq]
  · dsimp [p54_sigma4]
    rw [hc1_val, ha1_val, ha2_val, hb1_val, hb2_val, hb0_val]

theorem exists_fourPoint_holomorphicExtension_beyond_closure_threeSubtupleInv4 :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      IsAnalyticExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      ∃ W₀ ∈ Ω, W₀ ∉ closure threeSubtupleInv4 := by
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, ⟨r_sph, hr_sph, h_sph⟩, ⟨r_cb, hr_cb, h_cb⟩⟩ :=
    p54_exists_eps_hartogs4
  have hG_obs_cont : Continuous (fun p : ℝ × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) =>
      subdivEmbed 4 ε₀ (particleMixMap p.1 p.2.1) p.2.2) :=
    p54_continuous_subdivEmbed4_comp ε₀
      (p54_continuous_particleMixMap_comp continuous_fst (continuous_fst.comp continuous_snd))
      (continuous_snd.comp continuous_snd)
  obtain ⟨r_obs, hr_obs, h_obs⟩ := p54_exists_ball_compact_preimage
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 / 2)))
    ⟨0, ⟨le_rfl, by norm_num⟩⟩
    (p54_isOpen_subdiv4ObstructedSet.preimage hG_obs_cont)
    (x₀ := (zStar3, (0 : Fin 1 → Fin 4 → ℂ)))
    (fun s hs => p54_subdiv4_spine_obs hε₀_pos hε₀_lt1 hs)
  let r : ℝ := min r_sph (min r_cb r_obs)
  have hr_pos : 0 < r := lt_min hr_sph (lt_min hr_cb hr_obs)
  let B : Set (Fin 3 → Fin 4 → ℂ) := Metric.ball zStar3 r
  let Dδ : Set (Fin 1 → Fin 4 → ℂ) := Metric.ball 0 r
  let H := subdivHomeo 4 (by decide : 3 ≤ 4) ε₀
  let W_cfg : Set (Fin 4 → Fin 4 → ℂ) := H '' (particleMixTube B (1 / 2) ×ˢ Dδ)
  let B₀ : Set (Fin 4 → Fin 4 → ℂ) := H '' ((particleMixMap (1 / 2) '' B) ×ˢ Dδ)
  let Ω_cfg : Set (Fin 4 → Fin 4 → ℂ) := permutedExtendedTube 4 ∪ W_cfg
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conn : IsConnected B :=
    (convex_ball zStar3 r).isConnected (Metric.nonempty_ball.mpr hr_pos)
  have hDδ_open : IsOpen Dδ := Metric.isOpen_ball
  have hDδ_conn : IsConnected Dδ :=
    (convex_ball (0 : Fin 1 → Fin 4 → ℂ) r).isConnected (Metric.nonempty_ball.mpr hr_pos)
  have hMix_open : IsOpen (particleMixTube B (1 / 2)) :=
    isOpen_particleMixTube hB_open (by norm_num)
  have hMix_conn : IsConnected (particleMixTube B (1 / 2)) :=
    isConnected_particleMixTube hB_conn (by norm_num)
  have hW_open : IsOpen W_cfg := H.isOpenMap _ (hMix_open.prod hDδ_open)
  have hW_conn : IsConnected W_cfg := (hMix_conn.prod hDδ_conn).image H H.continuous.continuousOn
  have hBhalf_open : IsOpen (particleMixMap (1 / 2) '' B) :=
    isOpenMap_particleMixMap (by norm_num : (1 / 2 : ℝ) ≠ 1) B hB_open
  have hBhalf_ne : (particleMixMap (1 / 2) '' B).Nonempty :=
    ⟨particleMixMap (1 / 2) zStar3, zStar3, Metric.mem_ball_self hr_pos, rfl⟩
  have hB₀_open : IsOpen B₀ := H.isOpenMap _ (hBhalf_open.prod hDδ_open)
  have hB₀_ne : B₀.Nonempty := (hBhalf_ne.prod ⟨0, Metric.mem_ball_self hr_pos⟩).image H
  have hB_cb : B ⊆ Metric.ball zStar3 r_cb :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hD_cb : Dδ ⊆ Metric.ball 0 r_cb :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hB_sph : B ⊆ Metric.ball zStar3 r_sph := Metric.ball_subset_ball (min_le_left _ _)
  have hD_sph : Dδ ⊆ Metric.ball 0 r_sph := Metric.ball_subset_ball (min_le_left _ _)
  have hB_obs : B ⊆ Metric.ball zStar3 r_obs :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hD_obs : Dδ ⊆ Metric.ball 0 r_obs :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hB₀_sub_et : B₀ ⊆ extended_tube_n 4 := by
    rintro _ ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩
    dsimp [H, subdivHomeo]
    have h_et := h_cb b (hB_cb hb) δ (hD_cb hδ) 0 (Metric.mem_closedBall_self zero_le_one)
    simpa only [hartogsDiscMapN_zero] using h_et
  have h_half_mem3 : particleMixMap (1 / 2) '' B ⊆ extended_tube_n 3 := by
    rintro _ ⟨b, hb, rfl⟩
    have hz_et : subdivEmbed 4 ε₀ (particleMixMap (1 / 2) b) 0 ∈ extended_tube_n 4 :=
      hB₀_sub_et ⟨(particleMixMap (1 / 2) b, 0),
        ⟨⟨b, hb, rfl⟩, Metric.mem_ball_self hr_pos⟩, rfl⟩
    have h_comp := extended_tube_comp_strictMono (subdivAnchorIdx_strictMono 4 (by decide : 3 ≤ 4))
      hz_et
    rwa [subdivEmbed_anchorIdx (by decide : 3 ≤ 4) ε₀ (particleMixMap (1 / 2) b) 0] at h_comp
  have hW_sub_obs : W_cfg ⊆ p54_subdiv4ObstructedSet := by
    rintro _ ⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩
    rcases Set.mem_iUnion.mp ha_mix with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin 1 → Fin 4 → ℂ)) r_obs := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (hB_obs hb) (hD_obs hδ)
    exact h_obs s hs_Icc (b, δ) h_pair
  have h_inter_eq : W_cfg ∩ permutedExtendedTube 4 = W_cfg ∩ extended_tube_n 4 := by
    ext z
    constructor
    · rintro ⟨hzW, hz_perm⟩
      exact ⟨hzW, p54_mem_extendedTube4_of_obstructed (hW_sub_obs hzW) hz_perm⟩
    · rintro ⟨hzW, hz_et⟩
      exact ⟨hzW, extended_tube_subset_permutedExtendedTube 4 hz_et⟩
  have h_inter_pre : IsPreconnected (W_cfg ∩ permutedExtendedTube 4) := by
    rw [h_inter_eq]
    exact p54_isPreconnected_subdiv4_inter_extendedTube hε₀_pos hε₀_lt1 hB_conn.isPreconnected
      h_half_mem3 hr_pos
  have hB₀_sub : B₀ ⊆ W_cfg ∩ permutedExtendedTube 4 := by
    refine Set.subset_inter ?_ (fun z hz => extended_tube_subset_permutedExtendedTube 4
      (hB₀_sub_et hz))
    rintro _ ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩
    refine ⟨(particleMixMap (1 / 2) b, δ), ⟨?_, hδ⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨1 / 2, Set.mem_iUnion.mpr ⟨⟨by norm_num, le_rfl⟩, b, hb, rfl⟩⟩
  have hγ0 : ∀ z ∈ B₀, hartogsDiscMapN 4 ε₀ z 0 = z := fun z _ => hartogsDiscMapN_zero 4 ε₀ z
  have h_sphere : ∀ z ∈ W_cfg, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      hartogsDiscMapN 4 ε₀ z u ∈ permutedExtendedTube 4 := by
    rintro _ ⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩ u hu
    rcases Set.mem_iUnion.mp ha_mix with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    dsimp [H, subdivHomeo]
    exact h_sph s hs_Icc b (hB_sph hb) δ (hD_sph hδ) u hu
  have h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      hartogsDiscMapN 4 ε₀ z u ∈ permutedExtendedTube 4 := by
    rintro _ ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩ u hu
    dsimp [H, subdivHomeo]
    exact extended_tube_subset_permutedExtendedTube 4 (h_cb b (hB_cb hb) δ (hD_cb hδ) u hu)
  have h_hol_cfg : IsHolomorphicExtensionDomain (permutedExtendedTube 4) Ω_cfg :=
    isHolomorphicExtensionDomain_union_of_hartogsDisc (isOpen_permutedExtendedTube 4)
      (isConnected_permutedExtendedTube 4) hW_open hW_conn h_inter_pre hB₀_open hB₀_ne hB₀_sub
      (contDiff_uncurry_hartogsDiscMapN 4 ε₀) hγ0 h_sphere h_closed
  have hΩ_cfg_cut : Ω_cfg ⊆ pairwiseCutDomain 4 :=
    holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain 4 h_hol_cfg
  have hW_cfg_cut : W_cfg ⊆ pairwiseCutDomain 4 := fun z hz => hΩ_cfg_cut (Or.inr hz)
  let η : ℝ := r / 2
  have hη_pos : 0 < η := half_pos hr_pos
  let δ₀ : Fin 1 → Fin 4 → ℂ := fun _ => ![(η : ℂ), 0, 0, 0]
  have hδ₀_mem : δ₀ ∈ Dδ := by
    dsimp [Dδ]
    rw [Metric.mem_ball, dist_zero_right]
    refine (pi_norm_lt_iff hr_pos).mpr fun m => ?_
    refine (pi_norm_lt_iff hr_pos).mpr fun μ => ?_
    rcases p54_fin4_cases μ with rfl | rfl | rfl | rfl
    · change ‖(η : ℂ)‖ < r
      rw [Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      dsimp [η]
      linarith
    · simpa [δ₀] using hr_pos
    · simpa [δ₀] using hr_pos
    · simpa [δ₀] using hr_pos
  let γ_cfg : ℝ → Fin 4 → Fin 4 → ℂ :=
    fun s => subdivEmbed 4 ε₀ (particleMixMap s zStar3) δ₀
  let γ_inv : ℝ → Fin 6 → ℂ := fun s => invariantMap4 (γ_cfg s)
  have hγ_inv_cont : Continuous γ_inv := by
    have h_mix : Continuous (fun s : ℝ => particleMixMap s zStar3) :=
      p54_continuous_particleMixMap_comp continuous_id continuous_const
    have h1 : Continuous γ_cfg :=
      p54_continuous_subdivEmbed4_comp ε₀ h_mix continuous_const
    exact continuous_invariantMap4.comp h1
  have hγ_Wcfg : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), γ_cfg s ∈ W_cfg := by
    intro s hs
    refine ⟨(particleMixMap s zStar3, δ₀), ⟨?_, hδ₀_mem⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, zStar3, Metric.mem_ball_self hr_pos, rfl⟩⟩
  have hγ_sigma : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      γ_inv s ∈ p54_sigma4Dom ∧ p54_sigma4 (γ_inv s) = γ_cfg s := by
    intro s hs
    let c1₀ : ℂ := 5 - 3 * Complex.I
    let a1₀ : ℂ := c1₀ / 2
    let a2₀ : ℂ := (((1 - s) / 2 : ℝ) : ℂ) * c1₀
    let b1₀ : ℂ := (((1 - ε₀ / 4 : ℝ) : ℂ)) * c1₀
    let b2₀ : ℂ := (((ε₀ / 2 * (1 - s) / 2 : ℝ) : ℂ)) * c1₀
    let b0₀ : ℂ := (η : ℂ)
    have hγ_eq : γ_cfg s = p54_choleskyModel c1₀ a1₀ a2₀ b1₀ b2₀ b0₀ := by
      ext i μ
      unfold γ_cfg
      rcases p54_fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases p54_fin4_cases μ with rfl | rfl | rfl | rfl
      · rw [p54_subdivEmbed4_zero_pt]; simp [p54_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [p54_subdivEmbed4_zero_pt]
        simp [p54_choleskyModel, particleMixMap, zStar3, xEq3, c1₀]
      · rw [p54_subdivEmbed4_zero_pt]; simp [p54_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [p54_subdivEmbed4_zero_pt]
        simp [p54_choleskyModel, particleMixMap, zStar3, xEq3, c1₀]
      · rw [p54_subdivEmbed4_one_pt]
        simp [p54_choleskyModel, particleMixMap, zStar3, xEq3, δ₀, b0₀]
      · rw [p54_subdivEmbed4_one_pt]
        simp [p54_choleskyModel, particleMixMap, zStar3, xEq3, δ₀, c1₀, b1₀, b2₀]
        ring
      · rw [p54_subdivEmbed4_one_pt]
        simp [p54_choleskyModel, particleMixMap, zStar3, xEq3, δ₀, c1₀, b2₀]
        ring
      · rw [p54_subdivEmbed4_one_pt]
        simp [p54_choleskyModel, particleMixMap, zStar3, xEq3, δ₀, c1₀, b1₀, b2₀]
        ring
      · rw [p54_subdivEmbed4_two_pt]; simp [p54_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [p54_subdivEmbed4_two_pt]
        simp [p54_choleskyModel, particleMixMap, zStar3, xEq3, c1₀, a1₀, a2₀]
        ring
      · rw [p54_subdivEmbed4_two_pt]
        simp [p54_choleskyModel, particleMixMap, zStar3, xEq3, c1₀, a2₀]
        ring
      · rw [p54_subdivEmbed4_two_pt]
        simp [p54_choleskyModel, particleMixMap, zStar3, xEq3, c1₀, a1₀, a2₀]
        ring
      · rw [p54_subdivEmbed4_three_pt]; simp [p54_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [p54_subdivEmbed4_three_pt]; simp [p54_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [p54_subdivEmbed4_three_pt]; simp [p54_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [p54_subdivEmbed4_three_pt]
        simp [p54_choleskyModel, particleMixMap, zStar3, xEq3, c1₀]
    have hc1_sq_re : 0 < (c1₀ ^ 2).re := by
      have : (c1₀ ^ 2).re = 16 := by simp [c1₀, sq, Complex.mul_re]; norm_num
      linarith
    have hc1_re : 0 < c1₀.re := by simp [c1₀]
    have hs_ge : 1 / 2 ≤ 1 - s := by linarith [hs.2]
    have ha2_sq_re : 0 < (a2₀ ^ 2).re := by
      have heq : (a2₀ ^ 2).re = ((1 - s) / 2) ^ 2 * 16 := by
        simp [a2₀, c1₀, sq, Complex.mul_re]
        ring
      rw [heq]
      positivity
    have ha2_re : 0 < a2₀.re := by
      have heq : a2₀.re = ((1 - s) / 2) * 5 := by simp [a2₀, c1₀]
      rw [heq]
      linarith
    have hb0_sq_re : 0 < (b0₀ ^ 2).re := by
      have heq : (b0₀ ^ 2).re = η ^ 2 := by simp [b0₀, sq]
      rw [heq]
      exact sq_pos_of_pos hη_pos
    have hb0_re : 0 < b0₀.re := by simpa [b0₀] using hη_pos
    have hrec := p54_sigma4_cholesky_recover (a1 := a1₀) (b1 := b1₀) (b2 := b2₀)
      hc1_sq_re hc1_re ha2_sq_re ha2_re hb0_sq_re hb0_re
    dsimp only at hrec
    change invariantMap4 (γ_cfg s) ∈ p54_sigma4Dom ∧ p54_sigma4 (invariantMap4 (γ_cfg s)) = γ_cfg s
    rw [hγ_eq]
    exact hrec
  let O_sig : Set (Fin 6 → ℂ) := p54_sigma4Dom ∩ (p54_sigma4 ⁻¹' W_cfg)
  have hO_open : IsOpen O_sig := by
    rw [isOpen_iff_mem_nhds]
    intro W hW
    have h_dom : p54_sigma4Dom ∈ nhds W := p54_isOpen_sigma4Dom.mem_nhds hW.1
    have h_cont : ContinuousAt p54_sigma4 W := (p54_sigma4_diffAt hW.1).1.continuousAt
    have h_pre : p54_sigma4 ⁻¹' W_cfg ∈ nhds W :=
      h_cont.preimage_mem_nhds (hW_open.mem_nhds hW.2)
    exact Filter.inter_mem h_dom h_pre
  have hγ_O : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), (s, (0 : Fin 6 → ℂ)) ∈
      {p : ℝ × (Fin 6 → ℂ) | γ_inv p.1 + p.2 ∈ O_sig} := by
    intro s hs
    change γ_inv s + 0 ∈ O_sig
    rw [add_zero]
    refine ⟨(hγ_sigma s hs).1, ?_⟩
    change p54_sigma4 (γ_inv s) ∈ W_cfg
    rw [(hγ_sigma s hs).2]
    exact hγ_Wcfg s hs
  have h_open_shift : IsOpen {p : ℝ × (Fin 6 → ℂ) | γ_inv p.1 + p.2 ∈ O_sig} :=
    hO_open.preimage ((hγ_inv_cont.comp continuous_fst).add continuous_snd)
  obtain ⟨ρ₆, hρ₆_pos, hρ₆⟩ := p54_exists_ball_compact_preimage
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 / 2)))
    ⟨0, ⟨le_rfl, by norm_num⟩⟩ h_open_shift hγ_O
  let U₆ : Set (Fin 6 → ℂ) := ⋃ s ∈ Set.Icc (0 : ℝ) (1 / 2), Metric.ball (γ_inv s) ρ₆
  have hU₆_open : IsOpen U₆ :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hU₆_sub : U₆ ⊆ O_sig := by
    rintro W hW
    rcases Set.mem_iUnion.mp hW with ⟨s, hW⟩
    rcases Set.mem_iUnion.mp hW with ⟨hs, hball⟩
    let v : Fin 6 → ℂ := W - γ_inv s
    have hv_ball : v ∈ Metric.ball (0 : Fin 6 → ℂ) ρ₆ := by
      rwa [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    have h_mem := hρ₆ s hs v hv_ball
    change γ_inv s + (W - γ_inv s) ∈ O_sig at h_mem
    rwa [add_sub_cancel] at h_mem
  have hU₆_conn : IsConnected U₆ := by
    have hne : U₆.Nonempty :=
      ⟨γ_inv 0, Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨⟨le_rfl, by norm_num⟩,
        Metric.mem_ball_self hρ₆_pos⟩⟩⟩
    refine ⟨hne, ?_⟩
    let C : Set (Fin 6 → ℂ) := γ_inv '' Set.Icc (0 : ℝ) (1 / 2)
    have hC_pre : IsPreconnected C :=
      (convex_Icc (0 : ℝ) (1 / 2)).isPreconnected.image γ_inv hγ_inv_cont.continuousOn
    have hC_sub : C ⊆ U₆ := by
      rintro _ ⟨s, hs, rfl⟩
      exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, Metric.mem_ball_self hρ₆_pos⟩⟩
    intro U V hU hV hU_cov ⟨wU, hwUU₆, hwUU⟩ ⟨wV, hwVU₆, hwVV⟩
    have hC_cov : C ⊆ U ∪ V := fun w hw => hU_cov (hC_sub hw)
    by_cases hCU : (C ∩ U).Nonempty
    · by_cases hCV : (C ∩ V).Nonempty
      · obtain ⟨w, hwC, hwUV⟩ := hC_pre U V hU hV hC_cov hCU hCV
        exact ⟨w, hC_sub hwC, hwUV⟩
      · have hC_sub_U : C ⊆ U := fun w hw => (hC_cov hw).elim id fun hwV =>
          False.elim (hCV ⟨w, hw, hwV⟩)
        rcases Set.mem_iUnion.mp hwVU₆ with ⟨s, hsW⟩
        rcases Set.mem_iUnion.mp hsW with ⟨hs, hball⟩
        have hball_pre : IsPreconnected (Metric.ball (γ_inv s) ρ₆) :=
          (convex_ball (γ_inv s) ρ₆).isPreconnected
        have hball_sub : Metric.ball (γ_inv s) ρ₆ ⊆ U₆ := fun x hx =>
          Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hx⟩⟩
        obtain ⟨w, hwB, hwUV⟩ := hball_pre U V hU hV (hball_sub.trans hU_cov)
          ⟨γ_inv s, Metric.mem_ball_self hρ₆_pos, hC_sub_U ⟨s, hs, rfl⟩⟩
          ⟨wV, hball, hwVV⟩
        exact ⟨w, hball_sub hwB, hwUV⟩
    · have hC_sub_V : C ⊆ V := fun w hw => (hC_cov hw).elim (fun hwU =>
          False.elim (hCU ⟨w, hw, hwU⟩)) id
      rcases Set.mem_iUnion.mp hwUU₆ with ⟨s, hsW⟩
      rcases Set.mem_iUnion.mp hsW with ⟨hs, hball⟩
      have hball_pre : IsPreconnected (Metric.ball (γ_inv s) ρ₆) :=
        (convex_ball (γ_inv s) ρ₆).isPreconnected
      have hball_sub : Metric.ball (γ_inv s) ρ₆ ⊆ U₆ := fun x hx =>
        Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hx⟩⟩
      obtain ⟨w, hwB, hwUV⟩ := hball_pre U V hU hV (hball_sub.trans hU_cov)
        ⟨wU, hball, hwUU⟩
        ⟨γ_inv s, Metric.mem_ball_self hρ₆_pos, hC_sub_V ⟨s, hs, rfl⟩⟩
      exact ⟨w, hball_sub hwB, hwUV⟩
  have hU₆_cut : U₆ ⊆ invariantCutDomain4 := by
    intro W hW k
    obtain ⟨hW_dom, hW_cfg⟩ := hU₆_sub hW
    have h_inv_eq : invariantMap4 (p54_sigma4 W) = W := p54_invariantMap4_sigma4 hW_dom
    have h_cut := hW_cfg_cut hW_cfg
    rw [← h_inv_eq]
    rcases p54_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h_cut 0 1 (by decide)
    · exact h_cut 1 2 (by decide)
    · exact h_cut 2 3 (by decide)
    · exact h_cut 0 2 (by decide)
    · exact h_cut 1 3 (by decide)
    · exact h_cut 0 3 (by decide)
  have hγ_half_mem : γ_inv (1 / 2) ∈ invariantPermutedTube4 ∩ U₆ := by
    refine ⟨?_, Set.mem_iUnion.mpr ⟨1 / 2, Set.mem_iUnion.mpr ⟨⟨by norm_num, le_rfl⟩,
      Metric.mem_ball_self hρ₆_pos⟩⟩⟩
    have hcfg : γ_cfg (1 / 2) ∈ B₀ :=
      ⟨(particleMixMap (1 / 2) zStar3, δ₀), ⟨⟨zStar3, Metric.mem_ball_self hr_pos, rfl⟩,
        hδ₀_mem⟩, rfl⟩
    exact ⟨γ_cfg (1 / 2), extended_tube_subset_permutedExtendedTube 4 (hB₀_sub_et hcfg), rfl⟩
  let Ω : Set (Fin 6 → ℂ) := invariantPermutedTube4 ∪ U₆
  have hΩ_open : IsOpen Ω := isOpen_invariantPermutedTube4.union hU₆_open
  have hΩ_conn : IsConnected Ω :=
    IsConnected.union ⟨γ_inv (1 / 2), hγ_half_mem⟩ isConnected_invariantPermutedTube4 hU₆_conn
  have hΩ_cut : Ω ⊆ invariantCutDomain4 :=
    Set.union_subset invariantPermutedTube4_subset_invariantCutDomain4 hU₆_cut
  have hΩ_hol : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω := by
    classical
    refine ⟨hΩ_open, hΩ_conn, Set.subset_union_left, fun f hf => ?_⟩
    have hf_cfg : DifferentiableOn ℂ (f ∘ invariantMap4) (permutedExtendedTube 4) :=
      hf.comp differentiable_invariantMap4.differentiableOn fun z hz => ⟨z, hz, rfl⟩
    obtain ⟨F_cfg, hF_cfg_diff, hF_cfg_eq⟩ := h_hol_cfg.2.2.2 (f ∘ invariantMap4) hf_cfg
    let G : (Fin 6 → ℂ) → ℂ := fun W =>
      if W ∈ invariantPermutedTube4 then f W else F_cfg (p54_sigma4 W)
    refine ⟨G, fun W hW => ?_, fun W hW => by dsimp only [G]; exact ite_eq_left hW⟩
    rcases hW with hW_pt | hW_U6
    · have h_ev : G =ᶠ[nhds W] f :=
        Filter.eventually_of_mem (isOpen_invariantPermutedTube4.mem_nhds hW_pt)
          fun V hV => by dsimp only [G]; exact ite_eq_left hV
      exact ((hf.differentiableAt (isOpen_invariantPermutedTube4.mem_nhds
        hW_pt)).congr_of_eventuallyEq h_ev).differentiableWithinAt
    · obtain ⟨hW_dom, hW_cfg⟩ := hU₆_sub hW_U6
      have h_eq_on_U6 : ∀ V ∈ U₆, G V = F_cfg (p54_sigma4 V) := by
        intro V hV_U6
        by_cases hV_pt : V ∈ invariantPermutedTube4
        · obtain ⟨hV_dom, _⟩ := hU₆_sub hV_U6
          have h_inv_eq : invariantMap4 (p54_sigma4 V) = V := p54_invariantMap4_sigma4 hV_dom
          have hz_pet : p54_sigma4 V ∈ permutedExtendedTube 4 := by
            rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
            change invariantMap4 (p54_sigma4 V) ∈ invariantPermutedTube4
            rwa [h_inv_eq]
          calc G V = f V := by dsimp only [G]; exact ite_eq_left hV_pt
            _ = (f ∘ invariantMap4) (p54_sigma4 V) := by
                change f V = f (invariantMap4 (p54_sigma4 V)); rw [h_inv_eq]
            _ = F_cfg (p54_sigma4 V) := (hF_cfg_eq hz_pet).symm
        · dsimp only [G]
          exact ite_eq_right hV_pt
      have h_ev : G =ᶠ[nhds W] (F_cfg ∘ p54_sigma4) :=
        Filter.eventually_of_mem (hU₆_open.mem_nhds hW_U6) h_eq_on_U6
      have hF_at : DifferentiableAt ℂ F_cfg (p54_sigma4 W) :=
        hF_cfg_diff.differentiableAt (h_hol_cfg.1.mem_nhds (Or.inr hW_cfg))
      exact ((hF_at.comp W (p54_sigma4_diffAt hW_dom).1).congr_of_eventuallyEq
        h_ev).differentiableWithinAt
  have hΩ_an : IsAnalyticExtensionDomainC invariantPermutedTube4 Ω :=
    (isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC
      isOpen_invariantPermutedTube4).mpr hΩ_hol
  have hW0_mem : γ_inv 0 ∈ Ω :=
    Or.inr (Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨⟨le_rfl, by norm_num⟩,
      Metric.mem_ball_self hρ₆_pos⟩⟩)
  have hsub1_eq : subtupleInv4 1 (γ_inv 0) = invariantMap3 zStar3 := by
    have h_cyc : γ_cfg 0 ∘ cycTriple4 1 = ![zStar3 1, zStar3 2, zStar3 0] := by
      ext r μ
      rcases p54_fin3_cases r with rfl | rfl | rfl
      · change subdivEmbed 4 ε₀ (particleMixMap 0 zStar3) δ₀ 2 μ = zStar3 1 μ
        rw [p54_subdivEmbed4_two_pt, particleMixMap_zero]
      · change subdivEmbed 4 ε₀ (particleMixMap 0 zStar3) δ₀ 3 μ = zStar3 2 μ
        rw [p54_subdivEmbed4_three_pt, particleMixMap_zero]
      · change subdivEmbed 4 ε₀ (particleMixMap 0 zStar3) δ₀ 0 μ = zStar3 0 μ
        rw [p54_subdivEmbed4_zero_pt, particleMixMap_zero]
    dsimp [γ_inv]
    rw [← invariantMap3_cycTriple4 1 (γ_cfg 0), h_cyc, invariantMap3_zStar3_eq]
    ext k
    rcases p54_fin3_cases k with rfl | rfl | rfl <;>
    · first
        | rw [invariantMap3_apply_zero]
        | rw [invariantMap3_apply_one]
        | rw [invariantMap3_apply_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact zStar3_diff_sq (by decide)
  have hW0_not_cl : γ_inv 0 ∉ closure threeSubtupleInv4 := by
    intro hcl
    have hcl_sub : closure threeSubtupleInv4 ⊆
        subtupleInv4 1 ⁻¹' closure invariantPermutedTube3 := by
      rw [(isClosed_closure.preimage (continuous_subtupleInv4 1)).closure_subset_iff]
      intro W hW
      exact subset_closure (hW 1)
    have hcl3 := hcl_sub hcl
    rw [Set.mem_preimage, hsub1_eq] at hcl3
    exact invariantMap3_zStar3_mem_kallenWightmanDomain3_diff_closure.2 hcl3
  exact ⟨Ω, hΩ_hol, hΩ_an, hΩ_cut, γ_inv 0, hW0_mem, hW0_not_cl⟩

theorem exists_fourPoint_wightman_extension_beyond_closure_threeSubtupleInv4 :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsOpen Ω ∧
      IsConnected Ω ∧
      invariantPermutedTube4 ⊆ Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      (∃ W₀ ∈ Ω, W₀ ∉ closure threeSubtupleInv4) ∧
      (∃ z₀ ∈ invariantMap4 ⁻¹' Ω,
        z₀ ∉ closure (permutedExtendedTube 4) ∧
        invariantMap4 z₀ ∉ closure threeSubtupleInv4) ∧
      ∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W), TubeCovariant trivialRep E → TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
              (permutedExtendedTube 4) := by
  obtain ⟨Ω, h_hol, _, h_cut, W₀, hW₀_mem, hW₀_nc⟩ :=
    exists_fourPoint_holomorphicExtension_beyond_closure_threeSubtupleInv4
  obtain ⟨z₀, hz₀⟩ := surjective_invariantMap4 W₀
  have hz₀_Ω : z₀ ∈ invariantMap4 ⁻¹' Ω := by
    change invariantMap4 z₀ ∈ Ω
    rwa [hz₀]
  have hz₀_nc : z₀ ∉ closure (permutedExtendedTube 4) := by
    intro hclos
    have hO_open : IsOpen (invariantMap4 ⁻¹' (closure threeSubtupleInv4)ᶜ) :=
      isClosed_closure.isOpen_compl.preimage continuous_invariantMap4
    have hz₀_O : z₀ ∈ invariantMap4 ⁻¹' (closure threeSubtupleInv4)ᶜ := by
      change invariantMap4 z₀ ∉ closure threeSubtupleInv4
      rwa [hz₀]
    obtain ⟨z, hz_O, hz_pet⟩ := (mem_closure_iff.mp hclos) _ hO_open hz₀_O
    exact hz_O (subset_closure (invariantPermutedTube4_subset_threeSubtupleInv4
      ((mem_permutedExtendedTube_four_iff_invariantMap4 z).mp hz_pet)))
  refine ⟨Ω, h_hol.1, h_hol.2.1, h_hol.2.2.1, h_cut, ⟨W₀, hW₀_mem, hW₀_nc⟩,
    ⟨z₀, hz₀_Ω, hz₀_nc, by rwa [hz₀]⟩, ?_⟩
  intro W η hη E h_cov h_tr hperm
  have hd := wightmanInvExt4_descent W hη E h_cov h_tr hperm
  obtain ⟨G, hG_diff, hG_eq⟩ := h_hol.2.2.2 (wightmanInvExt4 W η E) hd.1.differentiableOn
  exact (wightman_fourPoint_invariant_extension_iff W hη E h_cov h_tr hperm h_hol.1 h_hol.2.2.1
    h_cut).mp ⟨G, hG_diff, hG_eq⟩

lemma differentiable_subtupleInv4 (m : Fin 4) : Differentiable ℂ (subtupleInv4 m) := by
  refine differentiable_pi.mpr fun k => ?_
  rcases p54_fin4_cases m with rfl | rfl | rfl | rfl <;>
    rcases p54_fin3_cases k with rfl | rfl | rfl <;>
    exact differentiable_apply _

lemma analyticOnNhd_subtupleInv4 (m : Fin 4) : AnalyticOnNhd ℂ (subtupleInv4 m) Set.univ := by
  refine AnalyticOnNhd.pi fun k => ?_
  rcases p54_fin4_cases m with rfl | rfl | rfl | rfl <;>
    rcases p54_fin3_cases k with rfl | rfl | rfl <;>
    exact fun W _ =>
      (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 6) (φ := fun _ => ℂ) _).analyticAt W

theorem holomorphicExtension_subtuple_pullback {Ω : Set (Fin 6 → ℂ)}
    (hExt : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω)
    (m : Fin 4) {h : (Fin 3 → ℂ) → ℂ}
    (hh_diff : DifferentiableOn ℂ h invariantPermutedTube3) :
    ∃ G : (Fin 6 → ℂ) → ℂ,
      DifferentiableOn ℂ G Ω ∧ Set.EqOn G (h ∘ subtupleInv4 m) invariantPermutedTube4 := by
  have hcomp : DifferentiableOn ℂ (h ∘ subtupleInv4 m) invariantPermutedTube4 :=
    hh_diff.comp (differentiable_subtupleInv4 m).differentiableOn fun W hW =>
      invariantPermutedTube4_subset_threeSubtupleInv4 hW m
  exact hExt.2.2.2 (h ∘ subtupleInv4 m) hcomp

theorem subtuple_unbounded_barrier_notMem_extension {Ω : Set (Fin 6 → ℂ)}
    (hExt : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω)
    (m : Fin 4) {h : (Fin 3 → ℂ) → ℂ}
    (hh_diff : DifferentiableOn ℂ h invariantPermutedTube3)
    {Wstar : Fin 6 → ℂ} {Wn : ℕ → Fin 6 → ℂ}
    (hWn_mem : ∀ n, Wn n ∈ invariantPermutedTube4)
    (hWn_lim : Filter.Tendsto Wn Filter.atTop (nhds Wstar))
    (h_blowup : Filter.Tendsto (fun n => ‖h (subtupleInv4 m (Wn n))‖) Filter.atTop Filter.atTop) :
    Wstar ∉ Ω := by
  intro hWstar
  obtain ⟨G, hG_diff, hG_eq⟩ := holomorphicExtension_subtuple_pullback hExt m hh_diff
  have hG_at : ContinuousAt G Wstar :=
    (hG_diff.differentiableAt (hExt.1.mem_nhds hWstar)).continuousAt
  have hnorm_lim : Filter.Tendsto (fun n => ‖G (Wn n)‖) Filter.atTop (nhds ‖G Wstar‖) :=
    (continuous_norm.continuousAt.comp hG_at).tendsto.comp hWn_lim
  have h_eq : (fun n => ‖h (subtupleInv4 m (Wn n))‖) = fun n => ‖G (Wn n)‖ := by
    ext n
    exact congrArg norm (hG_eq (hWn_mem n)).symm
  rw [h_eq] at h_blowup
  exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim h_blowup

theorem subtupleInv4_zero_coord_notMem_extension {Ω : Set (Fin 6 → ℂ)}
    (hExt : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω)
    (m : Fin 4) (k : Fin 3) {Wstar : Fin 6 → ℂ}
    (hWstar_cl : Wstar ∈ closure invariantPermutedTube4)
    (hzero : subtupleInv4 m Wstar k = 0) :
    Wstar ∉ Ω := by
  obtain ⟨Wn, hWn_mem, hWn_lim⟩ := mem_closure_iff_seq_limit.mp hWstar_cl
  let h : (Fin 3 → ℂ) → ℂ := fun V => (V k)⁻¹
  have hh_diff : DifferentiableOn ℂ h invariantPermutedTube3 := by
    intro V hV
    have hV_cut : V k ∉ nonnegRealRay := invariantPermutedTube3_subset_invariantCutDomain3 hV k
    have hne : V k ≠ 0 := fun h0 => hV_cut (by rw [h0]; exact ⟨Complex.zero_im, le_rfl⟩)
    have hdiff_k : DifferentiableAt ℂ (fun V : Fin 3 → ℂ => V k) V := differentiable_apply k V
    exact (hdiff_k.inv hne).differentiableWithinAt
  have h_tend_zero : Filter.Tendsto (fun n => subtupleInv4 m (Wn n) k) Filter.atTop (nhds 0) := by
    rw [← hzero]
    exact ((continuous_apply k).comp (continuous_subtupleInv4 m)).continuousAt.tendsto.comp hWn_lim
  have h_ne0 : ∀ n, subtupleInv4 m (Wn n) k ≠ 0 := by
    intro n h0
    have hV3 : subtupleInv4 m (Wn n) ∈ invariantPermutedTube3 :=
      invariantPermutedTube4_subset_threeSubtupleInv4 (hWn_mem n) m
    exact invariantPermutedTube3_subset_invariantCutDomain3 hV3 k
      (by rw [h0]; exact ⟨Complex.zero_im, le_rfl⟩)
  have h_norm_zero :
      Filter.Tendsto (fun n => ‖subtupleInv4 m (Wn n) k‖) Filter.atTop (nhds 0) := by
    have h0 : ‖(0 : ℂ)‖ = 0 := norm_zero
    exact h0 ▸ (continuous_norm.continuousAt.tendsto.comp h_tend_zero)
  have h_blowup :
      Filter.Tendsto (fun n => ‖h (subtupleInv4 m (Wn n))‖) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    let M : ℝ := max b 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
    rw [Filter.eventually_atTop]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_norm_zero M⁻¹ (inv_pos.mpr hM_pos)
    refine ⟨N, fun n hn => ?_⟩
    have hlt : ‖subtupleInv4 m (Wn n) k‖ < M⁻¹ := by
      have hdist := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    have hpos : 0 < ‖subtupleInv4 m (Wn n) k‖ := norm_pos_iff.mpr (h_ne0 n)
    have hinv_le : M ≤ (‖subtupleInv4 m (Wn n) k‖)⁻¹ := (le_inv_comm₀ hM_pos hpos).mpr hlt.le
    have hnorm_eq : ‖h (subtupleInv4 m (Wn n))‖ = (‖subtupleInv4 m (Wn n) k‖)⁻¹ := by
      simp [h, norm_inv]
    rw [hnorm_eq]
    exact le_trans (le_max_left b 1) hinv_le
  exact subtuple_unbounded_barrier_notMem_extension hExt m hh_diff hWn_mem hWn_lim h_blowup

theorem phase5_4_slice_boundary_and_breakthrough_summary :
    (∀ {W : Fin 6 → ℂ}, W ∈ invariantPermutedTube4 → conjInv4 W ∈ invariantPermutedTube4) ∧
    (∀ {D Ω : Set (Fin 6 → ℂ)}, IsOpen D → (∀ W ∈ D, conjInv4 W ∈ D) →
      IsHolomorphicExtensionDomainC D Ω → IsHolomorphicExtensionDomainC D (conjInv4 '' Ω)) ∧
    (∀ {c : ℝ}, 0 < c → (symOppNeg4 c ∈ invariantPermutedTube4 ↔ c < 4)) ∧
    (symOppNeg4 3 ∈ invariantPermutedTube4 \ invariantExtendedTube4) ∧
    (∀ {c : ℝ}, 4 ≤ c → symOppNeg4 c ∈
      (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4) ∧
    (![(-1 : ℂ), -1, -1] ∈ jostNegOctant3 ∧
      ![(-1 : ℂ), -1, -1] ∈ invariantPermutedTube3 ∧
      ∃ Wspec ∈ jostNegOctant3,
        spectatorEmbed4 ![-1, -1, -1] Wspec ∈ threeSubtupleInv4 ∧
        spectatorEmbed4 ![-1, -1, -1] Wspec ∉ invariantPermutedTube4) ∧
    (∀ {K : Set (Fin 3 → ℂ)}, IsCompact K → K ⊆ invariantPermutedTube3 →
      (∀ V ∈ K, gramDet3 V ≠ 0) →
      ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
        ∀ V ∈ K, spectatorEmbed4 V ![-(M : ℂ), -(M : ℂ), -(M : ℂ)] ∈ invariantPermutedTube4) ∧
    (∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      IsAnalyticExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      ∃ W₀ ∈ Ω, W₀ ∉ closure threeSubtupleInv4) ∧
    (∃ Ω : Set (Fin 6 → ℂ),
      IsOpen Ω ∧
      IsConnected Ω ∧
      invariantPermutedTube4 ⊆ Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      (∃ W₀ ∈ Ω, W₀ ∉ closure threeSubtupleInv4) ∧
      (∃ z₀ ∈ invariantMap4 ⁻¹' Ω,
        z₀ ∉ closure (permutedExtendedTube 4) ∧
        invariantMap4 z₀ ∉ closure threeSubtupleInv4) ∧
      ∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W), TubeCovariant trivialRep E → TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
              (permutedExtendedTube 4)) ∧
    (∀ {Ω : Set (Fin 6 → ℂ)}, IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω →
      ∀ (m : Fin 4) {h : (Fin 3 → ℂ) → ℂ}, DifferentiableOn ℂ h invariantPermutedTube3 →
      ∀ {Wstar : Fin 6 → ℂ} {Wn : ℕ → Fin 6 → ℂ},
      (∀ n, Wn n ∈ invariantPermutedTube4) → Filter.Tendsto Wn Filter.atTop (nhds Wstar) →
      Filter.Tendsto (fun n => ‖h (subtupleInv4 m (Wn n))‖) Filter.atTop Filter.atTop →
      Wstar ∉ Ω) :=
  ⟨fun hW => invariantPermutedTube4_conj_invariant hW,
   fun hD_open hD_conj hExt => isHolomorphicExtensionDomainC_conjInv4 hD_open hD_conj hExt,
   fun hc => symOppNeg4_mem_invariantPermutedTube4_iff hc,
   symOppNeg4_three_mem_diff_extendedTube,
   fun hc => symOppNeg4_mem_common_boundary_of_four_le hc,
   naive_fixed_slice_nogo,
   fun hK_comp hK_sub hK_det =>
     exists_spectatorSlice_subset_invariantPermutedTube4 hK_comp hK_sub hK_det,
   exists_fourPoint_holomorphicExtension_beyond_closure_threeSubtupleInv4,
   exists_fourPoint_wightman_extension_beyond_closure_threeSubtupleInv4,
   fun {_} hExt m {_} hh_diff {_ _} hWn_mem hWn_lim h_blow =>
     subtuple_unbounded_barrier_notMem_extension hExt m hh_diff hWn_mem hWn_lim h_blow⟩

lemma p55_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

lemma p55_fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

lemma p55_fin6_cases (k : Fin 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

lemma p55_fin12_cases (k : Fin 12) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
  fin_cases k <;> simp

def p55_F (z : ℂ) : ℂ :=
  -((27 / 20 : ℝ) : ℂ) / ((8 / 5 : ℂ) - Complex.cos z) ^ 2

private lemma p55_cosh_one_lt : Real.cosh 1 < 31 / 20 := by
  have h1 : Real.exp 1 < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2_gt : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp (-1) < 38 / 100 := by
    rw [Real.exp_neg]
    calc (Real.exp 1)⁻¹ < ((27 : ℝ) / 10)⁻¹ := inv_strictAnti₀ (by norm_num) h2_gt
      _ < 38 / 100 := by norm_num
  rw [Real.cosh_eq]
  linarith

private lemma p55_cos_ofReal_add_ofReal_mul_I (x y : ℝ) :
    Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.cos x * Real.cosh y : ℝ) : ℂ) -
        ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast
  ring

private lemma p55_denom_re_pos {z : ℂ} (hz : |z.im| ≤ 1) :
    1 / 20 < ((8 / 5 : ℂ) - Complex.cos z).re := by
  have hcos_re : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
    conv_lhs => rw [← Complex.re_add_im z, p55_cos_ofReal_add_ofReal_mul_I]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hcosh_le : Real.cosh z.im ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by simpa using hz)
  have hcosh_lt : Real.cosh z.im < 31 / 20 := hcosh_le.trans_lt p55_cosh_one_lt
  have hcos_le : Real.cos z.re * Real.cosh z.im ≤ 1 * Real.cosh z.im :=
    mul_le_mul_of_nonneg_right (Real.cos_le_one z.re) (Real.cosh_pos z.im).le
  have hsub : ((8 / 5 : ℂ) - Complex.cos z).re = 8 / 5 - (Complex.cos z).re := by
    simp [Complex.sub_re]
  linarith

private lemma p55_denom_ne_zero {z : ℂ} (hz : |z.im| ≤ 1) :
    (8 / 5 : ℂ) - Complex.cos z ≠ 0 := by
  intro h0
  have hre := p55_denom_re_pos hz
  rw [h0] at hre
  norm_num at hre

private lemma p55_differentiableAt_F {z : ℂ} (hz : |z.im| ≤ 1) :
    DifferentiableAt ℂ p55_F z := by
  have h_eq : p55_F = fun u : ℂ =>
      -((27 / 20 : ℝ) : ℂ) * (((8 / 5 : ℂ) - Complex.cos u) ^ 2)⁻¹ := by
    ext u
    dsimp [p55_F]
    exact div_eq_mul_inv _ _
  rw [h_eq]
  have hd : DifferentiableAt ℂ (fun u : ℂ => ((8 / 5 : ℂ) - Complex.cos u) ^ 2) z :=
    ((differentiableAt_const (8 / 5 : ℂ)).sub Complex.differentiable_cos.differentiableAt).pow 2
  have hne : ((8 / 5 : ℂ) - Complex.cos z) ^ 2 ≠ 0 := pow_ne_zero 2 (p55_denom_ne_zero hz)
  exact (differentiableAt_const (-((27 / 20 : ℝ) : ℂ))).fun_mul (hd.fun_inv hne)

private lemma p55_F_notMem_nonnegRealRay {z : ℂ} (hz : |z.im| ≤ 1) :
    p55_F z ∉ nonnegRealRay := by
  intro ⟨him, hre⟩
  let w : ℂ := (8 / 5 : ℂ) - Complex.cos z
  have hw_re : 1 / 20 < w.re := p55_denom_re_pos hz
  have hw_ne : w ≠ 0 := p55_denom_ne_zero hz
  have hmul : p55_F z * w ^ 2 = -((27 / 20 : ℝ) : ℂ) := by
    dsimp [p55_F, w]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hw_ne)
  have hFr : p55_F z = ((p55_F z).re : ℂ) := Complex.ext rfl (by simpa using him)
  rcases eq_or_lt_of_le hre with hr0 | hr_pos
  · have hF0 : p55_F z = 0 := by rw [hFr, ← hr0]; simp
    rw [hF0, zero_mul] at hmul
    norm_num at hmul
  · have hw2 : w ^ 2 = ((-((27 / 20 : ℝ) / (p55_F z).re) : ℝ) : ℂ) := by
      have hF_ne : p55_F z ≠ 0 := by
        intro h0
        have hre0_F : (p55_F z).re = 0 := by rw [h0]; simp
        linarith
      calc w ^ 2 = -((27 / 20 : ℝ) : ℂ) / p55_F z :=
            eq_div_of_mul_eq hF_ne ((mul_comm (p55_F z) (w ^ 2)) ▸ hmul)
        _ = ((-((27 / 20 : ℝ) / (p55_F z).re) : ℝ) : ℂ) := by
            conv_lhs => rw [hFr]
            push_cast
            ring
    have him0 : (w ^ 2).im = 0 := by rw [hw2]; simp
    have hre0 : (w ^ 2).re = -((27 / 20 : ℝ) / (p55_F z).re) := by rw [hw2]; simp
    have hw_sq_im : (w ^ 2).im = 2 * w.re * w.im := by
      rw [sq, Complex.mul_im]; ring
    have hw_sq_re : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
      rw [sq, Complex.mul_re]; ring
    have hw_im0 : w.im = 0 := by
      rw [hw_sq_im] at him0
      nlinarith
    rw [hw_sq_re, hw_im0] at hre0
    have hneg : -((27 / 20 : ℝ) / (p55_F z).re) < 0 :=
      neg_lt_zero.mpr (div_pos (by norm_num) hr_pos)
    nlinarith [sq_nonneg w.re]

private lemma p55_F_real_mem_Ioo (x : ℝ) :
    p55_F (x : ℂ) = (-((27 / 20) / (8 / 5 - Real.cos x) ^ 2 : ℝ) : ℂ) ∧
      0 < (27 / 20) / (8 / 5 - Real.cos x) ^ 2 ∧ (27 / 20) / (8 / 5 - Real.cos x) ^ 2 < 4 := by
  have hden_lo : 3 / 5 ≤ 8 / 5 - Real.cos x := by linarith [Real.cos_le_one x]
  have hden_pos : 0 < 8 / 5 - Real.cos x := by linarith
  have hval_pos : 0 < (27 / 20) / (8 / 5 - Real.cos x) ^ 2 := by positivity
  have hsq_ge : (3 / 5 : ℝ) ^ 2 ≤ (8 / 5 - Real.cos x) ^ 2 := by nlinarith
  have hval_lt : (27 / 20) / (8 / 5 - Real.cos x) ^ 2 < 4 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hden_pos)]
    nlinarith
  refine ⟨?_, hval_pos, hval_lt⟩
  dsimp [p55_F]
  rw [← Complex.ofReal_cos]
  push_cast
  ring

private lemma p55_F_add_two_pi_int (x y : ℝ) (n : ℤ) :
    p55_F (((x + (2 * Real.pi) * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      p55_F ((x : ℂ) + (y : ℂ) * Complex.I) := by
  dsimp [p55_F]
  have heq : (((x + (2 * Real.pi) * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      ((x : ℂ) + (y : ℂ) * Complex.I) + (n : ℤ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [heq, Complex.cos_add_int_mul_two_pi]

private lemma p55_F_strip_norm {x y : ℝ} (hy : |y| ≤ 1) :
    ‖p55_F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 600 := by
  have hzim : |((x : ℂ) + (y : ℂ) * Complex.I).im| ≤ 1 := by
    simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using hy
  have hre : 1 / 20 < ((8 / 5 : ℂ) - Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)).re :=
    p55_denom_re_pos hzim
  have hnorm_ge : 1 / 20 ≤ ‖(8 / 5 : ℂ) - Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)‖ :=
    hre.le.trans (Complex.re_le_norm _)
  dsimp [p55_F]
  rw [norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 20), norm_pow]
  have hsq : (1 / 20 : ℝ) ^ 2 ≤ ‖(8 / 5 : ℂ) - Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 :=
    by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma p55_exists_F_pert {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 5 ∧
      ∀ x y : ℝ, |y| < δ → ‖p55_F ((x : ℂ) + (y : ℂ) * Complex.I) - p55_F (x : ℂ)‖ < ρ := by
  let g : ℝ → ℝ := fun y => |Real.cosh y - 1| + |Real.sinh y|
  have hg_cont : ContinuousAt g 0 :=
    ((Real.continuous_cosh.sub continuous_const).abs.add Real.continuous_sinh.abs).continuousAt
  have hg0 : g 0 = 0 := by simp [g]
  let η : ℝ := min 1 (ρ / 20000)
  have hη_pos : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp hg_cont η hη_pos
  let δ : ℝ := min δ₁ (1 / 6)
  refine ⟨δ, lt_min hδ₁_pos (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun x y hy => ?_⟩
  have hy1 : |y| ≤ 1 := (hy.le.trans (min_le_right _ _)).trans (by norm_num)
  have hy_d1 : dist y 0 < δ₁ := by
    simpa [Real.dist_eq] using hy.trans_le (min_le_left _ _)
  have hg_lt : g y < η := by
    have hdist := hδ₁ hy_d1
    rw [Real.dist_eq, hg0, sub_zero,
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hdist
    exact hdist
  let w₁ : ℂ := (8 / 5 : ℂ) - Complex.cos (x : ℂ)
  let w₂ : ℂ := Complex.cos (x : ℂ) - Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)
  have hw₂_eq : w₂ = ((Real.cos x * (1 - Real.cosh y) : ℝ) : ℂ) +
      ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I := by
    dsimp [w₂]
    rw [p55_cos_ofReal_add_ofReal_mul_I, ← Complex.ofReal_cos]
    push_cast
    ring
  have hw₂_norm : ‖w₂‖ < η := by
    have htri : ‖((Real.cos x * (1 - Real.cosh y) : ℝ) : ℂ) +
        ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I‖ ≤
        ‖((Real.cos x * (1 - Real.cosh y) : ℝ) : ℂ)‖ +
        ‖((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    have h1 : ‖((Real.cos x * (1 - Real.cosh y) : ℝ) : ℂ)‖ ≤ |Real.cosh y - 1| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sub_comm]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x)
    have h2 : ‖((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I‖ ≤ |Real.sinh y| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one x)
    have hsum : ‖w₂‖ ≤ g y := by
      rw [hw₂_eq]
      exact htri.trans (add_le_add h1 h2)
    exact hsum.trans_lt hg_lt
  have hw1_real : w₁ = ((8 / 5 - Real.cos x : ℝ) : ℂ) := by
    dsimp [w₁]
    rw [← Complex.ofReal_cos]
    push_cast
    ring
  have hw1_lo : 3 / 5 ≤ ‖w₁‖ := by
    rw [hw1_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [Real.cos_le_one x])]
    linarith [Real.cos_le_one x]
  have hw1_hi : ‖w₁‖ ≤ 13 / 5 := by
    rw [hw1_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [Real.cos_le_one x])]
    linarith [Real.neg_one_le_cos x]
  have hsum_eq : w₁ + w₂ = (8 / 5 : ℂ) - Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I) := by
    dsimp [w₁, w₂]
    ring
  have hzim : |((x : ℂ) + (y : ℂ) * Complex.I).im| ≤ 1 := by
    simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using hy1
  have hsum_lo : 1 / 20 ≤ ‖w₁ + w₂‖ := by
    rw [hsum_eq]
    exact (p55_denom_re_pos hzim).le.trans (Complex.re_le_norm _)
  have hw1_ne : w₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hw12_ne : w₁ + w₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdiff_eq : p55_F ((x : ℂ) + (y : ℂ) * Complex.I) - p55_F (x : ℂ) =
      ((27 / 20 : ℝ) : ℂ) * w₂ * (2 * w₁ + w₂) / (w₁ ^ 2 * (w₁ + w₂) ^ 2) := by
    dsimp [p55_F]
    rw [← hsum_eq]
    change -((27 / 20 : ℝ) : ℂ) / (w₁ + w₂) ^ 2 - -((27 / 20 : ℝ) : ℂ) / w₁ ^ 2 = _
    field_simp [hw1_ne, hw12_ne]
    ring
  have hnum_two : ‖2 * w₁ + w₂‖ ≤ 7 := by
    calc ‖2 * w₁ + w₂‖ ≤ ‖(2 : ℂ) * w₁‖ + ‖w₂‖ := norm_add_le _ _
      _ = 2 * ‖w₁‖ + ‖w₂‖ := by rw [norm_mul]; norm_num
      _ ≤ 2 * (13 / 5) + 1 := by linarith [le_trans (le_of_lt hw₂_norm) (min_le_left _ _)]
      _ ≤ 7 := by norm_num
  have hden_lo : 9 / 10000 ≤ ‖w₁‖ ^ 2 * ‖w₁ + w₂‖ ^ 2 := by
    have ha : (3 / 5 : ℝ) ^ 2 ≤ ‖w₁‖ ^ 2 := by nlinarith
    have hb : (1 / 20 : ℝ) ^ 2 ≤ ‖w₁ + w₂‖ ^ 2 := by nlinarith
    nlinarith
  rw [hdiff_eq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 27 / 20), norm_pow, norm_pow]
  have hnum_le : 27 / 20 * ‖w₂‖ * ‖2 * w₁ + w₂‖ ≤ 27 / 20 * ‖w₂‖ * 7 :=
    mul_le_mul_of_nonneg_left hnum_two (by positivity)
  have hw2_small : ‖w₂‖ < ρ / 20000 := lt_of_lt_of_le hw₂_norm (min_le_right _ _)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

def p55_psiMap4 (ε : ℝ) (Z : Fin 6 → ℂ) : Fin 6 → ℂ :=
  Complex.exp (Z 0) • ![
    (-1 : ℂ),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 1) - 1),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 2) - 1),
    p55_F (Z 3),
    p55_F (Z 4),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 5) - 1)]

lemma p55_differentiableOn_psiMap4 (ε : ℝ) :
    DifferentiableOn ℂ (p55_psiMap4 ε)
      { Z : Fin 6 → ℂ | |(Z 3).im| < 1 ∧ |(Z 4).im| < 1 } := by
  intro Z hZ
  have hd0 : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => Complex.exp (V 0)) Z :=
    Complex.differentiable_exp.differentiableAt.comp Z
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 0).differentiableAt)
  have h_e : ∀ j : Fin 6, DifferentiableAt ℂ (fun V : Fin 6 → ℂ =>
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * V j) - 1)) Z := fun j =>
    (differentiableAt_const (-1 : ℂ)).add ((differentiableAt_const (ε : ℂ)).fun_mul
      ((Complex.differentiable_exp.differentiableAt.comp Z
        ((differentiableAt_const Complex.I).fun_mul
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) j).differentiableAt))).sub
        (differentiableAt_const 1)))
  have h_F3 : DifferentiableAt ℂ (p55_F ∘ fun V : Fin 6 → ℂ => V 3) Z :=
    (p55_differentiableAt_F hZ.1.le).comp Z
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 3).differentiableAt)
  have h_F4 : DifferentiableAt ℂ (p55_F ∘ fun V : Fin 6 → ℂ => V 4) Z :=
    (p55_differentiableAt_F hZ.2.le).comp Z
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 4).differentiableAt)
  have hvec : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => ![
      (-1 : ℂ),
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * V 1) - 1),
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * V 2) - 1),
      p55_F (V 3),
      p55_F (V 4),
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * V 5) - 1)]) Z := by
    refine differentiableAt_pi.mpr fun k => ?_
    rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact differentiableAt_const (-1 : ℂ)
    · exact h_e 1
    · exact h_e 2
    · exact h_F3
    · exact h_F4
    · exact h_e 5
  exact (hd0.smul hvec).differentiableWithinAt

def p55_box6 (b0 b1 b2 b3 b4 b5 : ℝ) : Set (Fin 6 → ℝ) :=
  { y | |y 0| < b0 ∧ |y 1| < b1 ∧ |y 2| < b2 ∧ |y 3| < b3 ∧ |y 4| < b4 ∧ |y 5| < b5 }

lemma p55_isOpen_box6 (b0 b1 b2 b3 b4 b5 : ℝ) : IsOpen (p55_box6 b0 b1 b2 b3 b4 b5) := by
  have h0 : IsOpen { y : Fin 6 → ℝ | |y 0| < b0 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const
  have h1 : IsOpen { y : Fin 6 → ℝ | |y 1| < b1 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const
  have h2 : IsOpen { y : Fin 6 → ℝ | |y 2| < b2 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const
  have h3 : IsOpen { y : Fin 6 → ℝ | |y 3| < b3 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 3)) continuous_const
  have h4 : IsOpen { y : Fin 6 → ℝ | |y 4| < b4 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 4)) continuous_const
  have h5 : IsOpen { y : Fin 6 → ℝ | |y 5| < b5 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 5)) continuous_const
  have heq : p55_box6 b0 b1 b2 b3 b4 b5 =
      { y | |y 0| < b0 } ∩ ({ y | |y 1| < b1 } ∩ ({ y | |y 2| < b2 } ∩
        ({ y | |y 3| < b3 } ∩ ({ y | |y 4| < b4 } ∩ { y | |y 5| < b5 })))) := by
    ext y; rfl
  rw [heq]
  exact h0.inter (h1.inter (h2.inter (h3.inter (h4.inter h5))))

lemma p55_convex_box6 (b0 b1 b2 b3 b4 b5 : ℝ) :
    Convex ℝ (p55_box6 b0 b1 b2 b3 b4 b5) := by
  have h_one : ∀ (j : Fin 6) (bj : ℝ) {u v : Fin 6 → ℝ} {s t : ℝ},
      |u j| < bj → |v j| < bj → 0 ≤ s → 0 ≤ t → s + t = 1 →
      |(s • u + t • v) j| < bj := by
    intro j bj u v s t hu hv hs ht hst
    have htri : |s * u j + t * v j| ≤ s * |u j| + t * |v j| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
    have hlt : s * |u j| + t * |v j| < bj := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have ht1 : t = 1 := by linarith
        subst ht1; linarith
      · have h1 : s * |u j| < s * bj := mul_lt_mul_of_pos_left hu hs_pos
        have h2 : t * |v j| ≤ t * bj := mul_le_mul_of_nonneg_left hv.le ht
        have hst_bj : s * bj + t * bj = bj := by rw [← add_mul, hst, one_mul]
        linarith
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using htri.trans_lt hlt
  intro u hu v hv s t hs ht hst
  exact ⟨h_one 0 b0 hu.1 hv.1 hs ht hst, h_one 1 b1 hu.2.1 hv.2.1 hs ht hst,
    h_one 2 b2 hu.2.2.1 hv.2.2.1 hs ht hst, h_one 3 b3 hu.2.2.2.1 hv.2.2.2.1 hs ht hst,
    h_one 4 b4 hu.2.2.2.2.1 hv.2.2.2.2.1 hs ht hst, h_one 5 b5 hu.2.2.2.2.2 hv.2.2.2.2.2 hs ht hst⟩

lemma p55_zero_mem_box6 {b0 b1 b2 b3 b4 b5 : ℝ}
    (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3) (h4 : 0 < b4) (h5 : 0 < b5) :
    (0 : Fin 6 → ℝ) ∈ p55_box6 b0 b1 b2 b3 b4 b5 := by
  simp [p55_box6, h0, h1, h2, h3, h4, h5]

lemma p55_compact_coord_ball {S O : Set (Fin 6 → ℂ)}
    (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ S, ∀ W : Fin 6 → ℂ, (∀ j : Fin 6, ‖W j - p j‖ < ρ) → W ∈ O := by
  by_cases hSne : S.Nonempty
  · have h_ex : ∀ p : Fin 6 → ℂ, p ∈ S →
        ∃ r : ℝ, 0 < r ∧ Metric.ball p (2 * r) ⊆ O := fun p hp => by
      obtain ⟨R, hR, hRb⟩ := Metric.isOpen_iff.mp hO p (hSO hp)
      refine ⟨R / 2, half_pos hR, fun W hW => hRb ?_⟩
      rw [Metric.mem_ball] at hW ⊢
      linarith
    choose r hr_pos hr_ball using fun (p : S) => h_ex p.1 p.2
    have hcov : S ⊆ ⋃ p : S, Metric.ball p.1 (r p) := fun p hp =>
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr_pos ⟨p, hp⟩)⟩
    obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun p : S => Metric.ball p.1 (r p))
      (fun p => Metric.isOpen_ball) hcov
    have hT_ne : T.Nonempty := by
      rcases hSne with ⟨p₀, hp₀⟩
      have hm := hT hp₀
      simp only [Set.mem_iUnion, exists_prop] at hm
      rcases hm with ⟨p, hpT, _⟩
      exact ⟨p, hpT⟩
    let ρ : ℝ := T.inf' hT_ne r
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hT_ne).mpr fun p _ => hr_pos p
    refine ⟨ρ, hρ_pos, fun p hp W hW => ?_⟩
    have hm := hT hp
    simp only [Set.mem_iUnion, exists_prop] at hm
    rcases hm with ⟨q, hqT, hqp⟩
    have hdist_Wp : dist W p < ρ :=
      (dist_pi_lt_iff hρ_pos).mpr fun j => by rw [Complex.dist_eq]; exact hW j
    have hρ_le : ρ ≤ r q := Finset.inf'_le r hqT
    have hqp' : dist p q.1 < r q := Metric.mem_ball.mp hqp
    have hdist_Wq : dist W q.1 < 2 * r q := by
      linarith [dist_triangle W p q.1]
    exact hr_ball q (Metric.mem_ball.mpr hdist_Wq)
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    exact ⟨1, one_pos, fun _ hp => False.elim hp⟩

private lemma p55_mod_two_pi_Icc (x : ℝ) :
    ∃ x' : ℝ, ∃ n : ℤ, x' ∈ Set.Icc 0 (2 * Real.pi) ∧ x = x' + (2 * Real.pi) * (n : ℝ) := by
  let n : ℤ := ⌊x / (2 * Real.pi)⌋
  let x' : ℝ := x - (2 * Real.pi) * (n : ℝ)
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hn1 : (n : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
  have hn2 : x / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hx'1 : 0 ≤ x' := by
    have := (le_div_iff₀ hpi2).mp hn1
    dsimp [x']; linarith
  have hx'2 : x' ≤ 2 * Real.pi := by
    have := (div_lt_iff₀ hpi2).mp hn2
    dsimp [x']; linarith
  exact ⟨x', n, ⟨hx'1, hx'2⟩, by dsimp [x']; ring⟩

private lemma p55_psiMap4_pert_box {ρ ε₀ ε : ℝ} (hρ_pos : 0 < ρ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / 16)
    (hexp_close : ∀ y : ℝ, |y| < ε₀ → ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ < ρ / 2400)
    (Z p₀ : Fin 6 → ℂ)
    (hy0 : |(Z 0).im| < ε₀) (hy1 : |(Z 1).im| < 1) (hy2 : |(Z 2).im| < 1) (hy5 : |(Z 5).im| < 1)
    (hp0 : p₀ 0 = -1) (hp1 : p₀ 1 = -1) (hp2 : p₀ 2 = -1) (hp5 : p₀ 5 = -1)
    (h3b : ‖p₀ 3‖ ≤ 600) (h4b : ‖p₀ 4‖ ≤ 600)
    (h3d : ‖p55_F (Z 3) - p₀ 3‖ < ρ / 2) (h4d : ‖p55_F (Z 4) - p₀ 4‖ < ρ / 2) (j : Fin 6) :
    ‖(Complex.exp (((Z 0).im : ℂ) * Complex.I) • ![
      (-1 : ℂ),
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 1) - 1),
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 2) - 1),
      p55_F (Z 3), p55_F (Z 4),
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 5) - 1)]) j - p₀ j‖ < ρ := by
  let u : ℂ := Complex.exp (((Z 0).im : ℂ) * Complex.I)
  let q : Fin 6 → ℂ := ![
    (-1 : ℂ),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 1) - 1),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 2) - 1),
    p55_F (Z 3), p55_F (Z 4),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 5) - 1)]
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu_sub : ‖u - 1‖ < ρ / 2400 := hexp_close (Z 0).im hy0
  have hp_le : ‖p₀ j‖ ≤ 600 := by
    rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hp0]; norm_num
    · rw [hp1]; norm_num
    · rw [hp2]; norm_num
    · exact h3b
    · exact h4b
    · rw [hp5]; norm_num
  have h_e_bound : ∀ k : Fin 6, |(Z k).im| < 1 →
      ‖(-1 + (ε : ℂ) * (Complex.exp (Complex.I * Z k) - 1)) - (-1)‖ < ρ / 2 := by
    intro k hk
    have he_norm : ‖Complex.exp (Complex.I * Z k) - 1‖ ≤ 4 := by
      have h1 : ‖Complex.exp (Complex.I * Z k)‖ = Real.exp (-(Z k).im) := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re]
      have hlt1 : Real.exp (-(Z k).im) ≤ 3 := by
        have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        linarith [Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hk).1] : -(Z k).im ≤ 1)]
      calc ‖Complex.exp (Complex.I * Z k) - 1‖ ≤ ‖Complex.exp (Complex.I * Z k)‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ 3 + 1 := by rw [h1, norm_one]; linarith
        _ = 4 := by norm_num
    calc ‖(-1 + (ε : ℂ) * (Complex.exp (Complex.I * Z k) - 1)) - (-1)‖
        = ‖(ε : ℂ) * (Complex.exp (Complex.I * Z k) - 1)‖ := by ring_nf
      _ = ε * ‖Complex.exp (Complex.I * Z k) - 1‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      _ ≤ ε * 4 := mul_le_mul_of_nonneg_left he_norm hε_pos.le
      _ ≤ (ρ / 16) * 4 := by linarith
      _ < ρ / 2 := by linarith
  have hq_diff : ‖q j - p₀ j‖ < ρ / 2 := by
    rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp [q]; rw [hp0]; simpa using div_pos hρ_pos two_pos
    · dsimp [q]; rw [hp1]; exact h_e_bound 1 hy1
    · dsimp [q]; rw [hp2]; exact h_e_bound 2 hy2
    · exact h3d
    · exact h4d
    · dsimp [q]; rw [hp5]; exact h_e_bound 5 hy5
  have hid : (u • q) j - p₀ j = (u - 1) * p₀ j + u * (q j - p₀ j) := by
    change u * q j - p₀ j = (u - 1) * p₀ j + u * (q j - p₀ j)
    ring
  rw [hid]
  have h1 : ‖(u - 1) * p₀ j‖ < ρ / 4 := by
    rw [norm_mul]
    calc ‖u - 1‖ * ‖p₀ j‖ ≤ ‖u - 1‖ * 600 := mul_le_mul_of_nonneg_left hp_le (norm_nonneg _)
      _ < (ρ / 2400) * 600 := by linarith
      _ = ρ / 4 := by ring
  have h2 : ‖u * (q j - p₀ j)‖ < ρ / 2 := by
    rw [norm_mul, hu_norm, one_mul]
    exact hq_diff
  calc ‖(u - 1) * p₀ j + u * (q j - p₀ j)‖ ≤ ‖(u - 1) * p₀ j‖ + ‖u * (q j - p₀ j)‖ :=
        norm_add_le _ _
    _ < ρ / 4 + ρ / 2 := add_lt_add h1 h2
    _ < ρ := by linarith

private def p55_crossF1 (t : ℝ × ℝ × ℝ) : Fin 6 → ℂ :=
  ![-1, -1, -1, p55_F ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I), -(t.2.2 : ℂ), -1]

private def p55_crossF2 (t : ℝ × ℝ × ℝ) : Fin 6 → ℂ :=
  ![-1, -1, -1, -(t.2.2 : ℂ), p55_F ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I), -1]

private lemma p55_continuousOn_FMid :
    ContinuousOn (fun t : ℝ × ℝ × ℝ => p55_F ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I))
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (135 / 676 : ℝ) (15 / 4)) := by
  intro t ht
  have hz : |((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I).im| ≤ 1 := by
    simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using abs_le.mpr ht.2.1
  have hcont_arg : Continuous (fun s : ℝ × ℝ × ℝ => (s.1 : ℂ) + (s.2.1 : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul continuous_const)
  have hc : ContinuousAt (p55_F ∘ fun s : ℝ × ℝ × ℝ => (s.1 : ℂ) + (s.2.1 : ℂ) * Complex.I) t :=
    ContinuousAt.comp (g := p55_F) (p55_differentiableAt_F hz).continuousAt hcont_arg.continuousAt
  exact hc.continuousWithinAt

private lemma p55_continuousOn_crossF1 :
    ContinuousOn p55_crossF1
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (135 / 676 : ℝ) (15 / 4)) := by
  have h_end : Continuous fun t : ℝ × ℝ × ℝ => -(t.2.2 : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).neg
  refine continuousOn_pi.mpr fun j => ?_
  rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact p55_continuousOn_FMid
  · exact h_end.continuousOn
  · exact continuousOn_const

private lemma p55_continuousOn_crossF2 :
    ContinuousOn p55_crossF2
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (135 / 676 : ℝ) (15 / 4)) := by
  have h_end : Continuous fun t : ℝ × ℝ × ℝ => -(t.2.2 : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).neg
  refine continuousOn_pi.mpr fun j => ?_
  rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact h_end.continuousOn
  · exact p55_continuousOn_FMid
  · exact continuousOn_const

private lemma p55_crossF1_subset_branch6 :
    p55_crossF1 ''
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (135 / 676 : ℝ) (15 / 4)) ⊆
      invariantExtendedTubeBranch4 6 := by
  rintro _ ⟨⟨x₃, y₃, c⟩, ⟨_, hy₃, hc⟩, rfl⟩
  have hy₃_abs : |(↑x₃ + ↑y₃ * Complex.I).im| ≤ 1 := by
    simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using abs_le.mpr hy₃
  exact branch6_cross_mem_invariantExtendedTubeBranch4
    (p55_F_notMem_nonnegRealRay hy₃_abs)
    (lt_of_lt_of_le (by norm_num) hc.1) (hc.2.trans_lt (by norm_num))

private lemma p55_crossF2_subset_branch2 :
    p55_crossF2 ''
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (135 / 676 : ℝ) (15 / 4)) ⊆
      invariantExtendedTubeBranch4 2 := by
  rintro _ ⟨⟨x₄, y₄, c⟩, ⟨_, hy₄, hc⟩, rfl⟩
  have hy₄_abs : |(↑x₄ + ↑y₄ * Complex.I).im| ≤ 1 := by
    simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using abs_le.mpr hy₄
  exact branch2_cross_mem_invariantExtendedTubeBranch4
    (p55_F_notMem_nonnegRealRay hy₄_abs)
    (lt_of_lt_of_le (by norm_num) hc.1) (hc.2.trans_lt (by norm_num))

private lemma p55_cross_ball_radii :
    ∃ (ρ₁ ρ₂ : ℝ), 0 < ρ₁ ∧ 0 < ρ₂ ∧
      (∀ p ∈ p55_crossF1 '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ
          Set.Icc (135 / 676 : ℝ) (15 / 4)),
        ∀ W : Fin 6 → ℂ, (∀ j : Fin 6, ‖W j - p j‖ < ρ₁) →
          W ∈ invariantExtendedTubeBranch4 6) ∧
      (∀ p ∈ p55_crossF2 '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ
          Set.Icc (135 / 676 : ℝ) (15 / 4)),
        ∀ W : Fin 6 → ℂ, (∀ j : Fin 6, ‖W j - p j‖ < ρ₂) →
          W ∈ invariantExtendedTubeBranch4 2) := by
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (135 / 676 : ℝ) (15 / 4)
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hO6 : IsOpen (invariantExtendedTubeBranch4 6) :=
    isOpen_invariantExtendedTube4.preimage (continuous_permInv4 (permChainFour 6))
  have hO2 : IsOpen (invariantExtendedTubeBranch4 2) :=
    isOpen_invariantExtendedTube4.preimage (continuous_permInv4 (permChainFour 2))
  obtain ⟨ρ₁, hρ₁_pos, hball₁⟩ := p55_compact_coord_ball
    (hK_cpt.image_of_continuousOn p55_continuousOn_crossF1) hO6 p55_crossF1_subset_branch6
  obtain ⟨ρ₂, hρ₂_pos, hball₂⟩ := p55_compact_coord_ball
    (hK_cpt.image_of_continuousOn p55_continuousOn_crossF2) hO2 p55_crossF2_subset_branch2
  exact ⟨ρ₁, ρ₂, hρ₁_pos, hρ₂_pos, hball₁, hball₂⟩

lemma p55_exists_psiMap4_tube_params :
    ∃ ε₀ ε δ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < ε ∧ ε < 1 / 4 ∧ 0 < δ ∧ δ < 1 / 5 ∧
      p55_psiMap4 ε '' TubeDomain (p55_box6 ε₀ 1 1 1 δ 1 ∪ p55_box6 ε₀ 1 1 δ 1 1) ⊆
        invariantPermutedTube4 := by
  obtain ⟨ρ₁, ρ₂, hρ₁_pos, hρ₂_pos, hball₁, hball₂⟩ := p55_cross_ball_radii
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  have hc_expI : ContinuousAt (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) 0 :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  obtain ⟨ε₀', hε₀'_pos, hε₀'_ball⟩ :=
    Metric.tendsto_nhds_nhds.mp hc_expI (ρ / 2400) (by positivity)
  let ε₀ : ℝ := min ε₀' (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε₀'_pos (by norm_num)
  have hε₀_lt : ε₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ε : ℝ := min (1 / 5) (ρ / 16)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_pert⟩ := p55_exists_F_pert (div_pos hρ_pos two_pos)
  refine ⟨ε₀, ε, δ, hε₀_pos, hε₀_lt, hε_pos, hε_lt, hδ_pos, hδ_lt, ?_⟩
  have hexp_close : ∀ y : ℝ, |y| < ε₀ → ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ < ρ / 2400 := by
    intro y hy
    have hdist : dist y 0 < ε₀' := by
      simpa [Real.dist_eq] using hy.trans_le (min_le_left _ _)
    simpa [dist_eq_norm] using hε₀'_ball hdist
  have hc_mem : ∀ x : ℝ, ((27 / 20 : ℝ) / (8 / 5 - Real.cos x) ^ 2) ∈
      Set.Icc (135 / 676 : ℝ) (15 / 4) := fun x => by
    have hlo : (3 / 5 : ℝ) ≤ 8 / 5 - Real.cos x := by linarith [Real.cos_le_one x]
    have hhi : 8 / 5 - Real.cos x ≤ 13 / 5 := by linarith [Real.neg_one_le_cos x]
    have hsq_lo : (3 / 5 : ℝ) ^ 2 ≤ (8 / 5 - Real.cos x) ^ 2 := by nlinarith
    have hsq_hi : (8 / 5 - Real.cos x) ^ 2 ≤ (13 / 5 : ℝ) ^ 2 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
  rintro _ ⟨Z, hZ, rfl⟩
  let W' : Fin 6 → ℂ := Complex.exp (((Z 0).im : ℂ) * Complex.I) • ![
    (-1 : ℂ),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 1) - 1),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 2) - 1),
    p55_F (Z 3), p55_F (Z 4),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 5) - 1)]
  have hZ_exp : p55_psiMap4 ε Z = (Real.exp (Z 0).re : ℝ) • W' := by
    have h0 : Complex.exp (Z 0) = ((Real.exp (Z 0).re : ℝ) : ℂ) *
        Complex.exp (((Z 0).im : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.re_add_im (Z 0)]
      rw [Complex.exp_add, Complex.ofReal_exp]
    ext j
    dsimp [p55_psiMap4, W']
    rw [h0]
    exact mul_assoc _ _ _
  rw [hZ_exp]
  refine invariantPermutedTube4_pos_smul (Real.exp_pos _) ?_
  rw [invariantPermutedTube4_eq_union_twelve_branches]
  rcases hZ with hZ1 | hZ2
  · obtain ⟨x₃', n, hx₃'_Icc, hx₃_eq⟩ := p55_mod_two_pi_Icc (Z 3).re
    let c₀ : ℝ := (27 / 20 : ℝ) / (8 / 5 - Real.cos (Z 4).re) ^ 2
    let p₀ : Fin 6 → ℂ := p55_crossF1 (x₃', (Z 3).im, c₀)
    have hp₀_mem : p₀ ∈ p55_crossF1 '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ
        Set.Icc (135 / 676 : ℝ) (15 / 4)) :=
      ⟨(x₃', (Z 3).im, c₀), ⟨hx₃'_Icc, abs_le.mp hZ1.2.2.2.1.le, hc_mem (Z 4).re⟩, rfl⟩
    have hZ3_F : p55_F (Z 3) = p₀ 3 := by
      dsimp [p₀, p55_crossF1]
      have hZ3_eq : Z 3 = ((x₃' + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) + ((Z 3).im : ℂ) * Complex.I := by
        rw [← hx₃_eq]
        exact (Complex.re_add_im (Z 3)).symm
      exact (congrArg p55_F hZ3_eq).trans (p55_F_add_two_pi_int x₃' (Z 3).im n)
    have hZ4_F : ‖p55_F (Z 4) - p₀ 4‖ < ρ / 2 := by
      have hZ4_eq : Z 4 = ((Z 4).re : ℂ) + ((Z 4).im : ℂ) * Complex.I :=
        (Complex.re_add_im (Z 4)).symm
      have hp4 : p₀ 4 = p55_F ((Z 4).re : ℂ) := by
        dsimp [p₀, p55_crossF1, c₀]
        rw [(p55_F_real_mem_Ioo (Z 4).re).1]
      rw [hp4]
      calc ‖p55_F (Z 4) - p55_F ((Z 4).re : ℂ)‖
          = ‖p55_F (((Z 4).re : ℂ) + ((Z 4).im : ℂ) * Complex.I) - p55_F ((Z 4).re : ℂ)‖ := by
              rw [← hZ4_eq]
        _ < ρ / 2 := hδ_pert (Z 4).re (Z 4).im hZ1.2.2.2.2.1
    have hc₀_bound : ‖p₀ 4‖ ≤ 600 := by
      dsimp [p₀, p55_crossF1, c₀]
      rw [norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (le_trans (by norm_num) (hc_mem (Z 4).re).1)]
      linarith [(hc_mem (Z 4).re).2]
    have h_dist := p55_psiMap4_pert_box hρ_pos hε_pos (min_le_right _ _) hexp_close Z p₀
      hZ1.1 hZ1.2.1 hZ1.2.2.1 hZ1.2.2.2.2.2 rfl rfl rfl rfl
      (p55_F_strip_norm hZ1.2.2.2.1.le) hc₀_bound
      (by rw [hZ3_F, sub_self, norm_zero]; exact div_pos hρ_pos two_pos) hZ4_F
    exact Set.mem_iUnion.mpr ⟨6, hball₁ p₀ hp₀_mem W' fun j =>
      (h_dist j).trans_le (min_le_left ρ₁ ρ₂)⟩
  · obtain ⟨x₄', n, hx₄'_Icc, hx₄_eq⟩ := p55_mod_two_pi_Icc (Z 4).re
    let c₀ : ℝ := (27 / 20 : ℝ) / (8 / 5 - Real.cos (Z 3).re) ^ 2
    let p₀ : Fin 6 → ℂ := p55_crossF2 (x₄', (Z 4).im, c₀)
    have hp₀_mem : p₀ ∈ p55_crossF2 '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1 ×ˢ
        Set.Icc (135 / 676 : ℝ) (15 / 4)) :=
      ⟨(x₄', (Z 4).im, c₀), ⟨hx₄'_Icc, abs_le.mp hZ2.2.2.2.2.1.le, hc_mem (Z 3).re⟩, rfl⟩
    have hZ4_F : p55_F (Z 4) = p₀ 4 := by
      dsimp [p₀, p55_crossF2]
      have hZ4_eq : Z 4 = ((x₄' + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) + ((Z 4).im : ℂ) * Complex.I := by
        rw [← hx₄_eq]
        exact (Complex.re_add_im (Z 4)).symm
      exact (congrArg p55_F hZ4_eq).trans (p55_F_add_two_pi_int x₄' (Z 4).im n)
    have hZ3_F : ‖p55_F (Z 3) - p₀ 3‖ < ρ / 2 := by
      have hZ3_eq : Z 3 = ((Z 3).re : ℂ) + ((Z 3).im : ℂ) * Complex.I :=
        (Complex.re_add_im (Z 3)).symm
      have hp3 : p₀ 3 = p55_F ((Z 3).re : ℂ) := by
        dsimp [p₀, p55_crossF2, c₀]
        rw [(p55_F_real_mem_Ioo (Z 3).re).1]
      rw [hp3]
      calc ‖p55_F (Z 3) - p55_F ((Z 3).re : ℂ)‖
          = ‖p55_F (((Z 3).re : ℂ) + ((Z 3).im : ℂ) * Complex.I) - p55_F ((Z 3).re : ℂ)‖ := by
              rw [← hZ3_eq]
        _ < ρ / 2 := hδ_pert (Z 3).re (Z 3).im hZ2.2.2.2.1
    have hc₀_bound : ‖p₀ 3‖ ≤ 600 := by
      dsimp [p₀, p55_crossF2, c₀]
      rw [norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (le_trans (by norm_num) (hc_mem (Z 3).re).1)]
      linarith [(hc_mem (Z 3).re).2]
    have h_dist := p55_psiMap4_pert_box hρ_pos hε_pos (min_le_right _ _) hexp_close Z p₀
      hZ2.1 hZ2.2.1 hZ2.2.2.1 hZ2.2.2.2.2.2 rfl rfl rfl rfl
      hc₀_bound (p55_F_strip_norm hZ2.2.2.2.2.1.le)
      hZ3_F (by rw [hZ4_F, sub_self, norm_zero]; exact div_pos hρ_pos two_pos)
    exact Set.mem_iUnion.mpr ⟨2, hball₂ p₀ hp₀_mem W' fun j =>
      (h_dist j).trans_le (min_le_right ρ₁ ρ₂)⟩


end

end QFT
