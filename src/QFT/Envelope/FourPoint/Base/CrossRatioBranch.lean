import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import QFT.Envelope.FourPoint.Base.GramDetPerturb

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma p52_norm_alt6_le (x1 x2 x3 x4 x5 x6 : ℂ) :
    ‖x1 - x2 - x3 + x4 + x5 - x6‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ := by
  have h1 := norm_sub_le (x1 - x2 - x3 + x4 + x5) x6
  have h2 := norm_add_le (x1 - x2 - x3 + x4) x5
  have h3 := norm_add_le (x1 - x2 - x3) x4
  have h4 := norm_sub_le (x1 - x2) x3
  have h5 := norm_sub_le x1 x2
  linarith

private lemma p52_gramDet4_sub_norm_le {X Y : Fin 6 → ℂ} {B : ℝ}
    (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) :
    ‖gramDet4 X - gramDet4 Y‖ ≤ 144 * B ^ 2 * ‖X - Y‖ := by
  have hB : 0 ≤ B := (norm_nonneg X).trans hX
  have hM : 0 ≤ 2 * B := by linarith
  have hA : ∀ a b : Fin 3, ‖gramMatrixOfInv4 X a b‖ ≤ 2 * B :=
    p52_gramMatrixOfInv4_entry_norm_le hX
  have hC : ∀ a b : Fin 3, ‖gramMatrixOfInv4 Y a b‖ ≤ 2 * B :=
    p52_gramMatrixOfInv4_entry_norm_le hY
  have hD : ∀ a b : Fin 3, ‖gramMatrixOfInv4 X a b - gramMatrixOfInv4 Y a b‖ ≤ 2 * ‖X - Y‖ :=
    fun a b => by
      rw [p52_gramMatrixOfInv4_sub_entry]
      exact p52_gramMatrixOfInv4_entry_norm_le le_rfl a b
  have t : ∀ a1 a2 a3 b1 b2 b3 : Fin 3,
      ‖gramMatrixOfInv4 X a1 a2 * gramMatrixOfInv4 X a3 b1 * gramMatrixOfInv4 X b2 b3 -
        gramMatrixOfInv4 Y a1 a2 * gramMatrixOfInv4 Y a3 b1 * gramMatrixOfInv4 Y b2 b3‖ ≤
        3 * (2 * B) ^ 2 * (2 * ‖X - Y‖) := fun a1 a2 a3 b1 b2 b3 =>
    p52_norm_mul3_sub_le hM (hA a3 b1) (hA b2 b3)
      (hC a1 a2) (hC a3 b1) (hD a1 a2) (hD a3 b1) (hD b2 b3)
  dsimp [gramDet4]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  have hrew : ∀ u1 u2 u3 u4 u5 u6 v1 v2 v3 v4 v5 v6 : ℂ,
      (u1 - u2 - u3 + u4 + u5 - u6) - (v1 - v2 - v3 + v4 + v5 - v6) =
        (u1 - v1) - (u2 - v2) - (u3 - v3) + (u4 - v4) + (u5 - v5) - (u6 - v6) := by
    intros; ring
  rw [hrew]
  have h6 := p52_norm_alt6_le
    (gramMatrixOfInv4 X 0 0 * gramMatrixOfInv4 X 1 1 * gramMatrixOfInv4 X 2 2 -
      gramMatrixOfInv4 Y 0 0 * gramMatrixOfInv4 Y 1 1 * gramMatrixOfInv4 Y 2 2)
    (gramMatrixOfInv4 X 0 0 * gramMatrixOfInv4 X 1 2 * gramMatrixOfInv4 X 2 1 -
      gramMatrixOfInv4 Y 0 0 * gramMatrixOfInv4 Y 1 2 * gramMatrixOfInv4 Y 2 1)
    (gramMatrixOfInv4 X 0 1 * gramMatrixOfInv4 X 1 0 * gramMatrixOfInv4 X 2 2 -
      gramMatrixOfInv4 Y 0 1 * gramMatrixOfInv4 Y 1 0 * gramMatrixOfInv4 Y 2 2)
    (gramMatrixOfInv4 X 0 1 * gramMatrixOfInv4 X 1 2 * gramMatrixOfInv4 X 2 0 -
      gramMatrixOfInv4 Y 0 1 * gramMatrixOfInv4 Y 1 2 * gramMatrixOfInv4 Y 2 0)
    (gramMatrixOfInv4 X 0 2 * gramMatrixOfInv4 X 1 0 * gramMatrixOfInv4 X 2 1 -
      gramMatrixOfInv4 Y 0 2 * gramMatrixOfInv4 Y 1 0 * gramMatrixOfInv4 Y 2 1)
    (gramMatrixOfInv4 X 0 2 * gramMatrixOfInv4 X 1 1 * gramMatrixOfInv4 X 2 0 -
      gramMatrixOfInv4 Y 0 2 * gramMatrixOfInv4 Y 1 1 * gramMatrixOfInv4 Y 2 0)
  linarith [t 0 0 1 1 2 2, t 0 0 1 2 2 1, t 0 1 1 0 2 2,
    t 0 1 1 2 2 0, t 0 2 1 0 2 1, t 0 2 1 1 2 0]

private lemma p52_local_ball_setup {W₀ : Fin 6 → ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r δ : ℝ, 0 < r ∧ r < ρ / 4 ∧ 0 < δ ∧ δ ≤ ρ / 4 ∧
      (∀ W ∈ Metric.ball W₀ δ, W ∈ Metric.ball W₀ ρ) ∧
      (∀ W ∈ Metric.closedBall W₀ δ, ∀ t ∈ Metric.ball (0 : ℂ) (3 * r / 2),
        W + t • p52_diagV4 ∈ Metric.ball W₀ ρ) ∧
      (∀ W ∈ Metric.closedBall W₀ δ, ∀ t ∈ Metric.sphere (0 : ℂ) r,
        W + t • p52_diagV4 ∈ Metric.ball W₀ ρ ∧ gramDet4 (W + t • p52_diagV4) ≠ 0) := by
  obtain ⟨R, hR⟩ := p52_gramDet4_diag_roots W₀
  have hI_inf : (Set.Ioo (0 : ℝ) (ρ / 4)).Infinite := Set.Ioo_infinite (by positivity)
  obtain ⟨r, hr_mem, hrR⟩ := hI_inf.exists_notMem_finset (R.image norm)
  have hcont : Continuous (fun t : ℂ => ‖gramDet4 (W₀ + t • p52_diagV4)‖) :=
    (differentiable_gramDet4.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).norm
  have hsp_ne : (Metric.sphere (0 : ℂ) r).Nonempty := ⟨(r : ℂ), by
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr_mem.1.le]⟩
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMinOn hsp_ne hcont.continuousOn
  have ht₀_norm : ‖t₀‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using ht₀
  have hdet_t₀ : gramDet4 (W₀ + t₀ • p52_diagV4) ≠ 0 := fun hz =>
    hrR (Finset.mem_image.mpr ⟨t₀, (hR t₀).mpr hz, ht₀_norm⟩)
  let c₀ : ℝ := ‖gramDet4 (W₀ + t₀ • p52_diagV4)‖
  have hc₀ : 0 < c₀ := norm_pos_iff.mpr hdet_t₀
  let B : ℝ := ‖W₀‖ + ρ + 1
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := min (ρ / 4) (c₀ / (288 * B ^ 2 + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨r, δ, hr_mem.1, hr_mem.2, hδ, min_le_left _ _, ?_, ?_, ?_⟩
  · intro W hW
    rw [Metric.mem_ball] at hW ⊢
    exact hW.trans_le ((min_le_left _ _).trans (by linarith))
  · intro W hW t ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hWW₀ : ‖W - W₀‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hW
    have ht_norm : ‖t‖ < 3 * r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hrew : W + t • p52_diagV4 - W₀ = (W - W₀) + t • p52_diagV4 := by abel
    rw [hrew]
    calc ‖(W - W₀) + t • p52_diagV4‖ ≤ ‖W - W₀‖ + ‖t • p52_diagV4‖ := norm_add_le _ _
      _ = ‖W - W₀‖ + ‖t‖ * ‖p52_diagV4‖ := by rw [norm_smul]
      _ ≤ δ + ‖t‖ * 1 := add_le_add hWW₀
          (mul_le_mul_of_nonneg_left p52_norm_diagV4_le (norm_nonneg _))
      _ < ρ / 4 + 3 * (ρ / 4) / 2 := by
          have h1 : δ ≤ ρ / 4 := min_le_left _ _
          have h2 : r < ρ / 4 := hr_mem.2
          linarith
      _ < ρ := by linarith
  · intro W hW t ht
    have hWW₀ : ‖W - W₀‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hW
    have hsp_norm : ‖t‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using ht
    have hball_pt : W + t • p52_diagV4 ∈ Metric.ball W₀ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hrew : W + t • p52_diagV4 - W₀ = (W - W₀) + t • p52_diagV4 := by abel
      rw [hrew]
      calc ‖(W - W₀) + t • p52_diagV4‖ ≤ ‖W - W₀‖ + ‖t • p52_diagV4‖ := norm_add_le _ _
        _ = ‖W - W₀‖ + ‖t‖ * ‖p52_diagV4‖ := by rw [norm_smul]
        _ ≤ δ + r * 1 := add_le_add hWW₀ (hsp_norm ▸
            mul_le_mul_of_nonneg_left p52_norm_diagV4_le (norm_nonneg _))
        _ < ρ / 4 + ρ / 4 := add_lt_add_of_le_of_lt (min_le_left _ _)
            (by simpa [mul_one] using hr_mem.2)
        _ < ρ := by linarith
    refine ⟨hball_pt, fun hzero => ?_⟩
    have hX_le : ‖W + t • p52_diagV4‖ ≤ B := by
      have h1 : ‖(W + t • p52_diagV4) - W₀‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hball_pt
      calc ‖W + t • p52_diagV4‖ = ‖W₀ + ((W + t • p52_diagV4) - W₀)‖ := by abel_nf
        _ ≤ ‖W₀‖ + ‖(W + t • p52_diagV4) - W₀‖ := norm_add_le _ _
        _ ≤ ‖W₀‖ + ρ + 1 := by linarith
    have hY_le : ‖W₀ + t • p52_diagV4‖ ≤ B := by
      have ht_le : ‖t • p52_diagV4‖ ≤ ρ / 4 := by
        rw [norm_smul, hsp_norm]
        calc r * ‖p52_diagV4‖ ≤ r * 1 := mul_le_mul_of_nonneg_left p52_norm_diagV4_le hr_mem.1.le
          _ ≤ ρ / 4 := by linarith [hr_mem.2]
      calc ‖W₀ + t • p52_diagV4‖ ≤ ‖W₀‖ + ‖t • p52_diagV4‖ := norm_add_le _ _
        _ ≤ ‖W₀‖ + ρ + 1 := by linarith
    have hsub_le := p52_gramDet4_sub_norm_le hX_le hY_le
    have hdiff_eq : (W + t • p52_diagV4) - (W₀ + t • p52_diagV4) = W - W₀ := by abel
    rw [hzero, zero_sub, norm_neg, hdiff_eq] at hsub_le
    have hmin_t : c₀ ≤ ‖gramDet4 (W₀ + t • p52_diagV4)‖ := hmin ht
    have hδ2 : ‖W - W₀‖ ≤ c₀ / (288 * B ^ 2 + 1) := hWW₀.trans (min_le_right _ _)
    have h144 : 144 * B ^ 2 * ‖W - W₀‖ ≤ 144 * B ^ 2 * (c₀ / (288 * B ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left hδ2 (by positivity)
    have hhalf : 144 * B ^ 2 * (c₀ / (288 * B ^ 2 + 1)) < c₀ := by
      have hden : 0 < 288 * B ^ 2 + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hden]
      nlinarith
    linarith
private lemma p52_local_extension_gramDet4 {Ω : Set (Fin 6 → ℂ)} (hΩ_open : IsOpen Ω)
    {g : (Fin 6 → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g (Ω \ { W | gramDet4 W = 0 }))
    (hg_bdd : ∀ W₀ ∈ Ω, ∃ U, U ∈ 𝓝 W₀ ∧
      BddAbove (norm ∘ g '' (U ∩ (Ω \ { W | gramDet4 W = 0 }))))
    {W₀ : Fin 6 → ℂ} (hW₀ : W₀ ∈ Ω) :
    ∃ G_loc : (Fin 6 → ℂ) → ℂ, ∃ δ : ℝ, 0 < δ ∧ Metric.ball W₀ δ ⊆ Ω ∧
      DifferentiableOn ℂ G_loc (Metric.ball W₀ δ) ∧
      Set.EqOn G_loc g (Metric.ball W₀ δ \ { W | gramDet4 W = 0 }) := by
  have hU_open : IsOpen (Ω \ { W | gramDet4 W = 0 }) :=
    hΩ_open.sdiff (isClosed_eq differentiable_gramDet4.continuous continuous_const)
  obtain ⟨U_bdd, hU_nhds, ⟨M, hM⟩⟩ := hg_bdd W₀ hW₀
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_nhds (hΩ_open.mem_nhds hW₀))
  obtain ⟨r, δ, hr_pos, _, hδ, _, hball_sub_ρ, h_move_ρ, h_sp_ρ⟩ := p52_local_ball_setup hρ
  have h_sphere_U : ∀ W ∈ Metric.closedBall W₀ δ, ∀ t ∈ Metric.sphere (0 : ℂ) r,
      W + t • p52_diagV4 ∈ Ω \ { W | gramDet4 W = 0 } := by
    intro W hW t ht
    have hS := h_sp_ρ W hW t ht
    exact ⟨(hρ_sub hS.1).2, hS.2⟩
  refine ⟨p52_cauchyDiag g r, δ, hδ, fun W hW => (hρ_sub (hball_sub_ρ W hW)).2, ?_, ?_⟩
  · exact p52_cauchyDiag_diff hU_open hg_diff hr_pos.le h_sphere_U
  · intro W hW
    have hW_cb : W ∈ Metric.closedBall W₀ δ := Metric.ball_subset_closedBall hW.1
    have h_move_Ω : ∀ t ∈ Metric.ball (0 : ℂ) (3 * r / 2), W + t • p52_diagV4 ∈ Ω :=
      fun t ht => (hρ_sub (h_move_ρ W hW_cb t ht)).2
    have h_bdd_loc : BddAbove (norm ∘ g '' { X ∈ Ω \ { X | gramDet4 X = 0 } |
        ∃ t ∈ Metric.ball (0 : ℂ) (3 * r / 2), X = W + t • p52_diagV4 }) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨X, ⟨hX_U, t, ht, rfl⟩, rfl⟩
      exact hM ⟨W + t • p52_diagV4, ⟨(hρ_sub (h_move_ρ W hW_cb t ht)).1, hX_U⟩, rfl⟩
    have h_sp_det : ∀ t ∈ Metric.sphere (0 : ℂ) r, gramDet4 (W + t • p52_diagV4) ≠ 0 :=
      fun t ht => (h_sphere_U W hW_cb t ht).2
    exact p52_cauchyDiag_eq hg_diff hr_pos h_move_Ω h_bdd_loc h_sp_det hW.2

open Classical in
theorem removable_singularity_gramDet4 {Ω : Set (Fin 6 → ℂ)} (hΩ_open : IsOpen Ω)
    {g : (Fin 6 → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g (Ω \ { W | gramDet4 W = 0 }))
    (hg_bdd : ∀ W₀ ∈ Ω, ∃ U, U ∈ 𝓝 W₀ ∧
      BddAbove (norm ∘ g '' (U ∩ (Ω \ { W | gramDet4 W = 0 })))) :
    ∃ G : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ G Ω ∧
      Set.EqOn G g (Ω \ { W | gramDet4 W = 0 }) := by
  let locFn : ∀ W : Fin 6 → ℂ, W ∈ Ω → (Fin 6 → ℂ) → ℂ := fun W hW =>
    Classical.choose (p52_local_extension_gramDet4 hΩ_open hg_diff hg_bdd hW)
  let G : (Fin 6 → ℂ) → ℂ := fun W => if hW : W ∈ Ω then locFn W hW W else 0
  refine ⟨G, ?_, ?_⟩
  · intro W₀ hW₀
    obtain ⟨δ₀, hδ₀, hball₀_sub, hG₀_diff, hG₀_eq⟩ :=
      Classical.choose_spec (p52_local_extension_gramDet4 hΩ_open hg_diff hg_bdd hW₀)
    change DifferentiableOn ℂ (locFn W₀ hW₀) (Metric.ball W₀ δ₀) at hG₀_diff
    change Set.EqOn (locFn W₀ hW₀) g (Metric.ball W₀ δ₀ \ { W | gramDet4 W = 0 }) at hG₀_eq
    have heq_ball : Set.EqOn G (locFn W₀ hW₀) (Metric.ball W₀ δ₀) := by
      intro W hW
      have hWΩ : W ∈ Ω := hball₀_sub hW
      obtain ⟨δ₁, hδ₁, _, hG₁_diff, hG₁_eq⟩ :=
        Classical.choose_spec (p52_local_extension_gramDet4 hΩ_open hg_diff hg_bdd hWΩ)
      change DifferentiableOn ℂ (locFn W hWΩ) (Metric.ball W δ₁) at hG₁_diff
      change Set.EqOn (locFn W hWΩ) g (Metric.ball W δ₁ \ { W | gramDet4 W = 0 }) at hG₁_eq
      have hV_open : IsOpen (Metric.ball W₀ δ₀ ∩ Metric.ball W δ₁) :=
        Metric.isOpen_ball.inter Metric.isOpen_ball
      have heq_on : Set.EqOn (locFn W hWΩ) (locFn W₀ hW₀)
          (Metric.ball W₀ δ₀ ∩ Metric.ball W δ₁) := by
        refine p52_eqOn_of_eqOn_diff_gramDet4_zero hV_open
          (hG₁_diff.continuousOn.mono Set.inter_subset_right)
          (hG₀_diff.continuousOn.mono Set.inter_subset_left) ?_
        intro X hX
        exact (hG₁_eq ⟨hX.1.2, hX.2⟩).trans (hG₀_eq ⟨hX.1.1, hX.2⟩).symm
      have hGW : G W = locFn W hWΩ W := dite_eq_left hWΩ
      rw [hGW]
      exact heq_on ⟨hW, Metric.mem_ball_self hδ₁⟩
    have hev : G =ᶠ[𝓝 W₀] locFn W₀ hW₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀)] with W hW
      exact heq_ball hW
    have hG₀_at : DifferentiableAt ℂ (locFn W₀ hW₀) W₀ :=
      (hG₀_diff W₀ (Metric.mem_ball_self hδ₀)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))
    exact (hG₀_at.congr_of_eventuallyEq hev).differentiableWithinAt
  · intro W hW
    obtain ⟨δ, hδ, _, _, hG_eq⟩ :=
      Classical.choose_spec (p52_local_extension_gramDet4 hΩ_open hg_diff hg_bdd hW.1)
    change Set.EqOn (locFn W hW.1) g (Metric.ball W δ \ { W | gramDet4 W = 0 }) at hG_eq
    have hGW : G W = locFn W hW.1 W := dite_eq_left hW.1
    rw [hGW]
    exact hG_eq ⟨Metric.mem_ball_self hδ, hW.2⟩

private lemma p52_rank_ne_zero_of_gramDet4_ne_zero {W : Fin 6 → ℂ} (hW : W ∈ invariantCutDomain4)
    (hdet : gramDet4 W ≠ 0) :
    invDelta1 W ≠ 0 ∨ invDelta2 W ≠ 0 ∨ invDelta1 W + 2 * invSigma4 W + invDelta2 W ≠ 0 := by
  by_cases h1 : invDelta1 W = 0
  · by_cases h2 : invDelta2 W = 0
    · by_cases hs : invDelta1 W + 2 * invSigma4 W + invDelta2 W = 0
      · have h2s : 2 * invSigma4 W = 0 := by
          rw [h1, h2] at hs
          simpa using hs
        have hsig : invSigma4 W = 0 := (mul_eq_zero.mp h2s).resolve_left (by norm_num)
        have hd := gramDet4_eq_mul_delta (hW 0)
        have hd0 : gramDet4 W = 0 := by rw [hd, h1, h2, hsig]; ring
        exact absurd hd0 hdet
      · exact Or.inr (Or.inr hs)
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1

def IsPermInvariantC4 (Ω : Set (Fin 6 → ℂ)) (η : ℂ) (g : (Fin 6 → ℂ) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin 4)), ∀ W ∈ Ω, permInv4 π W ∈ Ω →
    g (permInv4 π W) = η ^ permInversions π * g W

theorem hall_wightman_fourPoint_descend_unique {Ω : Set (Fin 6 → ℂ)}
    {f : (Fin 4 → Fin 4 → ℂ) → ℂ} {g₁ g₂ : (Fin 6 → ℂ) → ℂ}
    (h₁ : Set.EqOn f (g₁ ∘ invariantMap4) (invariantMap4 ⁻¹' Ω))
    (h₂ : Set.EqOn f (g₂ ∘ invariantMap4) (invariantMap4 ⁻¹' Ω)) :
    Set.EqOn g₁ g₂ Ω := by
  intro W hW
  obtain ⟨z, rfl⟩ := surjective_invariantMap4 W
  exact (h₁ hW).symm.trans (h₂ hW)

theorem hall_wightman_fourPoint_iff {Ω : Set (Fin 6 → ℂ)} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Ω ⊆ invariantCutDomain4) (f : (Fin 4 → Fin 4 → ℂ) → ℂ) :
    (DifferentiableOn ℂ f (invariantMap4 ⁻¹' Ω) ∧
      IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) f) ↔
      ∃ g : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ g Ω ∧
        Set.EqOn f (g ∘ invariantMap4) (invariantMap4 ⁻¹' Ω) := by
  constructor
  · rintro ⟨hf_diff, hf_inv⟩
    let Ω₀ : Set (Fin 6 → ℂ) := Ω \ { W | gramDet4 W = 0 }
    have hΩ₀_open : IsOpen Ω₀ :=
      hΩ_open.sdiff (isClosed_eq differentiable_gramDet4.continuous continuous_const)
    let g₀ : (Fin 6 → ℂ) → ℂ := fun W => f (boundedSection4 W)
    have h_fiber : ∀ W ∈ Ω₀, ∀ z : Fin 4 → Fin 4 → ℂ, invariantMap4 z = W → f z = g₀ W := by
      intro W hW z hzw
      have hsec_inv : invariantMap4 (boundedSection4 W) = W :=
        invariantMap4_boundedSection4 (hΩ_sub hW.1)
      have hdet : gramDet4 (invariantMap4 (boundedSection4 W)) ≠ 0 := by
        rw [hsec_inv]; exact hW.2
      obtain ⟨Λ, c, hzc⟩ := exists_poincare_eq_of_invariantMap4_eq_of_gramDet4_ne_zero
        (hsec_inv.trans hzw.symm) hdet
      have hw_mem : boundedSection4 W ∈ invariantMap4 ⁻¹' Ω := by
        change invariantMap4 (boundedSection4 W) ∈ Ω
        rw [hsec_inv]; exact hW.1
      have hΛw_mem : Λ • boundedSection4 W ∈ invariantMap4 ⁻¹' Ω := by
        change invariantMap4 (Λ • boundedSection4 W) ∈ Ω
        rw [invariantMap4_lorentz_invariant, hsec_inv]; exact hW.1
      have hz_mem : (fun i => (Λ • boundedSection4 W) i + c) ∈ invariantMap4 ⁻¹' Ω := by
        change invariantMap4 (fun i => (Λ • boundedSection4 W) i + c) ∈ Ω
        rw [invariantMap4_add_const, invariantMap4_lorentz_invariant, hsec_inv]; exact hW.1
      have h1 := hf_inv.1 (Λ • boundedSection4 W) hΛw_mem c hz_mem
      have h2 := hf_inv.2 (boundedSection4 W) hw_mem Λ hΛw_mem
      change z = fun i => (Λ • boundedSection4 W) i + c at hzc
      rw [hzc, h1, h2]
    have hg₀_diff : DifferentiableOn ℂ g₀ Ω₀ := by
      intro W₀ hW₀
      obtain ⟨V, hV_open, hW₀V, _, s, hs_diff, hs_eq⟩ :=
        exists_local_holo_section_invariantMap4 (hΩ_sub hW₀.1)
          (p52_rank_ne_zero_of_gramDet4_ne_zero (hΩ_sub hW₀.1) hW₀.2)
      have hV'_open : IsOpen (V ∩ Ω₀) := hV_open.inter hΩ₀_open
      have hfs_diff : DifferentiableOn ℂ (f ∘ s) (V ∩ Ω₀) := by
        refine hf_diff.comp (hs_diff.mono Set.inter_subset_left) ?_
        intro W hW
        change invariantMap4 (s W) ∈ Ω
        rw [hs_eq W hW.1]
        exact hW.2.1
      have hfs_at : DifferentiableAt ℂ (f ∘ s) W₀ :=
        (hfs_diff W₀ ⟨hW₀V, hW₀⟩).differentiableAt (hV'_open.mem_nhds ⟨hW₀V, hW₀⟩)
      have hev : g₀ =ᶠ[𝓝 W₀] (f ∘ s) := by
        filter_upwards [hV'_open.mem_nhds ⟨hW₀V, hW₀⟩] with W hW
        exact (h_fiber W hW.2 (s W) (hs_eq W hW.1)).symm
      exact (hfs_at.congr_of_eventuallyEq hev).differentiableWithinAt
    have hg₀_bdd : ∀ W₀ ∈ Ω, ∃ U, U ∈ 𝓝 W₀ ∧
        BddAbove (norm ∘ g₀ '' (U ∩ Ω₀)) := by
      intro W₀ hW₀
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hΩ_open W₀ hW₀
      let r := r₀ / 2
      have hr : 0 < r := by positivity
      have hcb_sub : Metric.closedBall W₀ r ⊆ Ω := fun W hW => hball (by
        rw [Metric.mem_ball]
        calc dist W W₀ ≤ r := hW
          _ < r₀ := by dsimp [r]; linarith)
      obtain ⟨R, hR⟩ := boundedSection4_bddOn_compact (isCompact_closedBall W₀ r)
        (hcb_sub.trans hΩ_sub)
      let C := Metric.closedBall (0 : Fin 4 → Fin 4 → ℂ) R ∩
        invariantMap4 ⁻¹' Metric.closedBall W₀ r
      have hC_comp : IsCompact C := (isCompact_closedBall 0 R).inter_right
        ((isCompact_closedBall W₀ r).isClosed.preimage continuous_invariantMap4)
      have hC_sub : C ⊆ invariantMap4 ⁻¹' Ω :=
        Set.inter_subset_right.trans (Set.preimage_mono hcb_sub)
      obtain ⟨M, hM⟩ := hC_comp.bddAbove_image (hf_diff.continuousOn.mono hC_sub).norm
      refine ⟨Metric.ball W₀ r, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr), M, ?_⟩
      rintro _ ⟨W, hW, rfl⟩
      have hW_cb : W ∈ Metric.closedBall W₀ r := Metric.ball_subset_closedBall hW.1
      have hsec_C : boundedSection4 W ∈ C := by
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_closedBall, dist_zero_right] using hR W hW_cb
        · change invariantMap4 (boundedSection4 W) ∈ Metric.closedBall W₀ r
          rw [invariantMap4_boundedSection4 (hΩ_sub (hcb_sub hW_cb))]
          exact hW_cb
      exact hM ⟨boundedSection4 W, hsec_C, rfl⟩
    obtain ⟨G, hG_diff, hG_eq⟩ := removable_singularity_gramDet4 hΩ_open hg₀_diff hg₀_bdd
    refine ⟨G, hG_diff, ?_⟩
    intro z hz
    have hpre_open : IsOpen (invariantMap4 ⁻¹' Ω) := hΩ_open.preimage continuous_invariantMap4
    let S : Set (Fin 4 → Fin 4 → ℂ) := invariantMap4 ⁻¹' Ω₀
    have hnb : (𝓝[S] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (p52_mem_closure_preimage_diff_gramDet4_zero hΩ_open hz)
    have ht_f : Tendsto f (𝓝[S] z) (𝓝 (f z)) :=
      ((hf_diff.continuousOn).continuousAt (hpre_open.mem_nhds hz)).continuousWithinAt
    have hGo_diff : DifferentiableOn ℂ (G ∘ invariantMap4) (invariantMap4 ⁻¹' Ω) :=
      hG_diff.comp differentiable_invariantMap4.differentiableOn (Set.mapsTo_preimage _ _)
    have ht_G : Tendsto (G ∘ invariantMap4) (𝓝[S] z) (𝓝 (G (invariantMap4 z))) :=
      ((hGo_diff.continuousOn).continuousAt (hpre_open.mem_nhds hz)).continuousWithinAt
    have heq_S : ∀ w ∈ S, f w = G (invariantMap4 w) := fun w hw =>
      (h_fiber (invariantMap4 w) hw w rfl).trans (hG_eq hw).symm
    have ht_G' : Tendsto f (𝓝[S] z) (𝓝 (G (invariantMap4 z))) :=
      ht_G.congr' (eventually_nhdsWithin_of_forall fun w hw => (heq_S w hw).symm)
    exact tendsto_nhds_unique ht_f ht_G'
  · rintro ⟨g, hg_diff, hf_eq⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (hg_diff.comp differentiable_invariantMap4.differentiableOn
        (Set.mapsTo_preimage _ _)).congr (fun z hz => hf_eq hz)
    · intro z hz c hc
      rw [hf_eq hc, hf_eq hz, Function.comp_apply, Function.comp_apply, invariantMap4_add_const]
    · intro z hz Λ hΛ
      rw [hf_eq hΛ, hf_eq hz, Function.comp_apply, Function.comp_apply,
        invariantMap4_lorentz_invariant]

theorem hall_wightman_fourPoint_analytic_iff {Ω : Set (Fin 6 → ℂ)} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Ω ⊆ invariantCutDomain4) (f : (Fin 4 → Fin 4 → ℂ) → ℂ) :
    (AnalyticOnNhd ℂ f (invariantMap4 ⁻¹' Ω) ∧
      IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) f) ↔
      ∃ g : (Fin 6 → ℂ) → ℂ, AnalyticOnNhd ℂ g Ω ∧
        Set.EqOn f (g ∘ invariantMap4) (invariantMap4 ⁻¹' Ω) := by
  have hpre_open : IsOpen (invariantMap4 ⁻¹' Ω) := hΩ_open.preimage continuous_invariantMap4
  rw [← differentiableOn_iff_analyticOnNhd_cfg hpre_open]
  simp only [← differentiableOn_iff_analyticOnNhdC hΩ_open]
  exact hall_wightman_fourPoint_iff hΩ_open hΩ_sub f

theorem hall_wightman_fourPoint_perm_iff {Ω : Set (Fin 6 → ℂ)}
    (hΩ_perm : ∀ (π : Equiv.Perm (Fin 4)), ∀ W ∈ Ω, permInv4 π W ∈ Ω)
    (η : ℂ) (g : (Fin 6 → ℂ) → ℂ) :
    (∀ (π : Equiv.Perm (Fin 4)), ∀ z ∈ invariantMap4 ⁻¹' Ω,
      (g ∘ invariantMap4) (z ∘ π) = η ^ permInversions π * (g ∘ invariantMap4) z) ↔
      IsPermInvariantC4 Ω η g := by
  constructor
  · intro h π W hW _
    obtain ⟨z, rfl⟩ := surjective_invariantMap4 W
    have h0 := h π z hW
    simpa [Function.comp_apply, invariantMap4_perm] using h0
  · intro h π z hz
    have hπ : permInv4 π (invariantMap4 z) ∈ Ω := hΩ_perm π (invariantMap4 z) hz
    have h0 := h π (invariantMap4 z) hz hπ
    simpa [Function.comp_apply, invariantMap4_perm] using h0

theorem invariant_extension_fourPoint_iff {D Ω : Set (Fin 6 → ℂ)}
    (hD_open : IsOpen D) (hD_sub : D ⊆ invariantCutDomain4)
    (hΩ_sub : Ω ⊆ invariantCutDomain4) :
    IsHolomorphicExtensionDomainC D Ω ↔
      IsOpen (invariantMap4 ⁻¹' Ω) ∧
      IsConnected (invariantMap4 ⁻¹' Ω) ∧
      invariantMap4 ⁻¹' D ⊆ invariantMap4 ⁻¹' Ω ∧
      ∀ (f : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ f (invariantMap4 ⁻¹' D) →
        IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' D) f →
        ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
          DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
          IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
          Set.EqOn F f (invariantMap4 ⁻¹' D) := by
  constructor
  · rintro ⟨hΩ_open, hΩ_conn, hD_Ω, h_ext⟩
    refine ⟨hΩ_open.preimage continuous_invariantMap4,
      isConnected_preimage_invariantMap4 hΩ_open hΩ_conn hΩ_sub,
      Set.preimage_mono hD_Ω, ?_⟩
    intro f hf_diff hf_inv
    obtain ⟨g, hg_diff, hfg⟩ :=
      (hall_wightman_fourPoint_iff hD_open hD_sub f).mp ⟨hf_diff, hf_inv⟩
    obtain ⟨G, hG_diff, hGg⟩ := h_ext g hg_diff
    obtain ⟨hF_diff, hF_inv⟩ :=
      (hall_wightman_fourPoint_iff hΩ_open hΩ_sub (G ∘ invariantMap4)).mpr
        ⟨G, hG_diff, fun _ _ => rfl⟩
    refine ⟨G ∘ invariantMap4, hF_diff, hF_inv, fun z hz => ?_⟩
    exact (hGg hz).trans (hfg hz).symm
  · rintro ⟨h_pre_open, h_pre_conn, h_pre_sub, h_ext⟩
    have hΩ_open : IsOpen Ω := (isOpen_iff_preimage_invariantMap4 hΩ_sub).mpr h_pre_open
    have hΩ_conn : IsConnected Ω := by
      rw [← Set.image_preimage_eq Ω surjective_invariantMap4]
      exact h_pre_conn.image invariantMap4 continuous_invariantMap4.continuousOn
    have hD_Ω : D ⊆ Ω := by
      intro W hW
      obtain ⟨z, rfl⟩ := surjective_invariantMap4 W
      exact h_pre_sub hW
    refine ⟨hΩ_open, hΩ_conn, hD_Ω, ?_⟩
    intro g hg_diff
    obtain ⟨hf_diff, hf_inv⟩ :=
      (hall_wightman_fourPoint_iff hD_open hD_sub (g ∘ invariantMap4)).mpr
        ⟨g, hg_diff, fun _ _ => rfl⟩
    obtain ⟨F, hF_diff, hF_inv, hFf⟩ := h_ext (g ∘ invariantMap4) hf_diff hf_inv
    obtain ⟨G, hG_diff, hFG⟩ :=
      (hall_wightman_fourPoint_iff hΩ_open hΩ_sub F).mp ⟨hF_diff, hF_inv⟩
    refine ⟨G, hG_diff, ?_⟩
    exact hall_wightman_fourPoint_descend_unique
      (fun z hz => (hFf hz).symm.trans (hFG (h_pre_sub hz))) (fun _ _ => rfl)

private lemma p52_wightman_fourPoint_exists (W : WightmanFamily Unit) {η : ℂ}
    (hη : η = 1 ∨ η = -1) (E : TubeExtension W) (h_cov : TubeCovariant trivialRep E)
    (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E)) :
    ∃ g : (Fin 6 → ℂ) → ℂ, AnalyticOnNhd ℂ g invariantPermutedTube4 ∧
      Set.EqOn (wightmanPermutedTubeExt trivialRep W η E 4 default) (g ∘ invariantMap4)
        (permutedExtendedTube 4) := by
  rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
  refine (hall_wightman_fourPoint_analytic_iff isOpen_invariantPermutedTube4
    invariantPermutedTube4_subset_invariantCutDomain4
    (wightmanPermutedTubeExt trivialRep W η E 4 default)).mp ⟨?_, ?_⟩
  · rw [← permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
    exact analyticOnNhd_of_differentiableOn_cfg (isOpen_permutedExtendedTube 4)
      (differentiableOn_wightmanPermutedTubeExt trivialRep W hη E h_cov hperm default)
  · rw [← permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
    exact wightmanPermutedTubeExt_trivialRep_poincareInvariant W hη E h_cov h_tr hperm

open Classical in
noncomputable def wightmanInvExt4 (W : WightmanFamily Unit) (η : ℂ) (E : TubeExtension W) :
    (Fin 6 → ℂ) → ℂ :=
  if h : (η = 1 ∨ η = -1) ∧ TubeCovariant trivialRep E ∧ TubeTranslationInvariant E ∧
      ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) then
    Classical.choose (p52_wightman_fourPoint_exists W h.1 E h.2.1 h.2.2.1 h.2.2.2)
  else
    0

open Classical in
theorem wightmanInvExt4_descent (W : WightmanFamily Unit) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant trivialRep E)
    (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E)) :
    AnalyticOnNhd ℂ (wightmanInvExt4 W η E) invariantPermutedTube4 ∧
      IsPermInvariantC4 invariantPermutedTube4 η (wightmanInvExt4 W η E) ∧
      Set.EqOn (wightmanPermutedTubeExt trivialRep W η E 4 default)
        (wightmanInvExt4 W η E ∘ invariantMap4) (permutedExtendedTube 4) ∧
      ∀ g' : (Fin 6 → ℂ) → ℂ,
        Set.EqOn (wightmanPermutedTubeExt trivialRep W η E 4 default)
          (g' ∘ invariantMap4) (permutedExtendedTube 4) →
          Set.EqOn g' (wightmanInvExt4 W η E) invariantPermutedTube4 := by
  have h : (η = 1 ∨ η = -1) ∧ TubeCovariant trivialRep E ∧ TubeTranslationInvariant E ∧
      ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) :=
    ⟨hη, h_cov, h_tr, hperm⟩
  have hdef : wightmanInvExt4 W η E =
      Classical.choose (p52_wightman_fourPoint_exists W h.1 E h.2.1 h.2.2.1 h.2.2.2) :=
    dite_eq_left h
  have hspec := Classical.choose_spec (p52_wightman_fourPoint_exists W h.1 E h.2.1 h.2.2.1 h.2.2.2)
  rw [← hdef] at hspec
  refine ⟨hspec.1, ?_, hspec.2, ?_⟩
  · refine (hall_wightman_fourPoint_perm_iff
      (fun π _ hW => invariantPermutedTube4_perm_invariant π hW) η
      (wightmanInvExt4 W η E)).mp ?_
    intro π z hz
    have hz_pet : z ∈ permutedExtendedTube 4 :=
      permutedExtendedTube_four_eq_preimage_invariantPermutedTube4 ▸ hz
    have hzπ_pet : z ∘ π ∈ permutedExtendedTube 4 := permutedExtendedTube_perm_invariant 4 π hz_pet
    have h_l : (wightmanInvExt4 W η E ∘ invariantMap4) (z ∘ π) =
        wightmanPermutedTubeExt trivialRep W η E 4 default (z ∘ π) := (hspec.2 hzπ_pet).symm
    have h_r : (wightmanInvExt4 W η E ∘ invariantMap4) z =
        wightmanPermutedTubeExt trivialRep W η E 4 default z := (hspec.2 hz_pet).symm
    rw [h_l, h_r]
    have hsub : (default : Fin 4 → Unit) ∘ π = default := Subsingleton.elim _ _
    have hperm_eq := wightmanPermutedTubeExt_perm trivialRep W hη E hperm π default hz_pet
    rwa [hsub] at hperm_eq
  · intro g' hg'
    rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4] at hg'
    have hspec2 := hspec.2
    rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4] at hspec2
    exact hall_wightman_fourPoint_descend_unique hg' hspec2

theorem wightman_fourPoint_invariant_extension_iff (W : WightmanFamily Unit) {η : ℂ}
    (hη : η = 1 ∨ η = -1) (E : TubeExtension W) (h_cov : TubeCovariant trivialRep E)
    (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E))
    {Ω : Set (Fin 6 → ℂ)} (hΩ_open : IsOpen Ω) (h_sub : invariantPermutedTube4 ⊆ Ω)
    (hΩ_sub : Ω ⊆ invariantCutDomain4) :
    (∃ G : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ G Ω ∧
        Set.EqOn G (wightmanInvExt4 W η E) invariantPermutedTube4) ↔
      ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
        DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
        IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
        Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
          (permutedExtendedTube 4) := by
  have hd := wightmanInvExt4_descent W hη E h_cov h_tr hperm
  constructor
  · rintro ⟨G, hG_diff, hG_eq⟩
    obtain ⟨hF_diff, hF_inv⟩ :=
      (hall_wightman_fourPoint_iff hΩ_open hΩ_sub (G ∘ invariantMap4)).mpr
        ⟨G, hG_diff, fun _ _ => rfl⟩
    refine ⟨G ∘ invariantMap4, hF_diff, hF_inv, fun z hz => ?_⟩
    have hz_inv : invariantMap4 z ∈ invariantPermutedTube4 :=
      (mem_permutedExtendedTube_four_iff_invariantMap4 z).mp hz
    exact (hG_eq hz_inv).trans (hd.2.2.1 hz).symm
  · rintro ⟨F, hF_diff, hF_inv, hF_eq⟩
    obtain ⟨G, hG_diff, hFG⟩ :=
      (hall_wightman_fourPoint_iff hΩ_open hΩ_sub F).mp ⟨hF_diff, hF_inv⟩
    refine ⟨G, hG_diff, ?_⟩
    refine hd.2.2.2 G fun z hz => ?_
    have hz_pre : z ∈ invariantMap4 ⁻¹' Ω :=
      Set.preimage_mono h_sub
        (permutedExtendedTube_four_eq_preimage_invariantPermutedTube4 ▸ hz)
    exact (hF_eq hz).symm.trans (hFG hz_pre)

theorem phase5_2_fourPoint_hall_wightman_summary :
    (∀ z : Fin 4 → Fin 4 → ℂ,
      complexMinkowskiSq (hodgeVec4 z) = -gramDet4 (invariantMap4 z)) ∧
    (∀ {z w : Fin 4 → Fin 4 → ℂ}, invariantMap4 z = invariantMap4 w →
      gramDet4 (invariantMap4 z) ≠ 0 →
      ∃ (Λ : SpecialSpecialComplexLorentzGroup) (c : Fin 4 → ℂ),
        w = fun i => Λ • z i + c) ∧
    (invariantMap4 zDegNull4 = invariantMap4 zDegPlanar4 ∧
      ¬ ∃ (Λ : SpecialSpecialComplexLorentzGroup) (c : Fin 4 → ℂ),
        zDegNull4 = fun i => Λ • zDegPlanar4 i + c) ∧
    (∀ {W₀ : Fin 6 → ℂ}, W₀ ∈ invariantCutDomain4 →
      ∃ s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ,
        ContinuousAt s W₀ ∧ ∀ᶠ W in 𝓝 W₀, invariantMap4 (s W) = W) ∧
    (¬ ∃ (s : (Fin 6 → ℂ) → Fin 4 → Fin 4 → ℂ),
      DifferentiableAt ℂ s wCollinear4Inv ∧
        ∀ᶠ W in 𝓝 wCollinear4Inv, invariantMap4 (s W) = W) ∧
    (extended_tube_n 4 = invariantMap4 ⁻¹' invariantExtendedTube4) ∧
    (permutedExtendedTube 4 = invariantMap4 ⁻¹' invariantPermutedTube4) ∧
    IsOpen invariantExtendedTube4 ∧
    IsOpen invariantPermutedTube4 ∧
    IsConnected (pairwiseCutDomain 4) ∧
    IsDomainOfHolomorphy (pairwiseCutDomain 4) ∧
    (∀ {Ω : Set (Fin 6 → ℂ)}, IsOpen Ω → Ω ⊆ invariantCutDomain4 →
      ∀ f : (Fin 4 → Fin 4 → ℂ) → ℂ,
        (DifferentiableOn ℂ f (invariantMap4 ⁻¹' Ω) ∧
          IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) f) ↔
          ∃ g : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ g Ω ∧
            Set.EqOn f (g ∘ invariantMap4) (invariantMap4 ⁻¹' Ω)) ∧
    (∀ {D Ω : Set (Fin 6 → ℂ)}, IsOpen D → D ⊆ invariantCutDomain4 →
      Ω ⊆ invariantCutDomain4 →
      (IsHolomorphicExtensionDomainC D Ω ↔
        IsOpen (invariantMap4 ⁻¹' Ω) ∧
        IsConnected (invariantMap4 ⁻¹' Ω) ∧
        invariantMap4 ⁻¹' D ⊆ invariantMap4 ⁻¹' Ω ∧
        ∀ (f : (Fin 4 → Fin 4 → ℂ) → ℂ),
          DifferentiableOn ℂ f (invariantMap4 ⁻¹' D) →
          IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' D) f →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F f (invariantMap4 ⁻¹' D))) ∧
    (∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
      ∀ (E : TubeExtension W), TubeCovariant trivialRep E → TubeTranslationInvariant E →
      ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
      AnalyticOnNhd ℂ (wightmanInvExt4 W η E) invariantPermutedTube4 ∧
        IsPermInvariantC4 invariantPermutedTube4 η (wightmanInvExt4 W η E) ∧
        Set.EqOn (wightmanPermutedTubeExt trivialRep W η E 4 default)
          (wightmanInvExt4 W η E ∘ invariantMap4) (permutedExtendedTube 4)) :=
  ⟨complexMinkowskiSq_hodgeVec4_eq_neg_gramDet4,
   fun h_eq hdet => exists_poincare_eq_of_invariantMap4_eq_of_gramDet4_ne_zero h_eq hdet,
   ⟨invariantMap4_zDegNull4_eq, not_poincare_equiv_zDegPlanar4_zDegNull4⟩,
   fun hW₀ => exists_continuousAt_section_invariantMap4 hW₀,
   no_local_differentiable_section_invariantMap4_at_zCollinear4,
   extended_tube_four_eq_preimage_invariantExtendedTube4,
   permutedExtendedTube_four_eq_preimage_invariantPermutedTube4,
   isOpen_invariantExtendedTube4,
   isOpen_invariantPermutedTube4,
   isConnected_pairwiseCutDomain_four,
   isDomainOfHolomorphy_pairwiseCutDomain_four,
   fun hΩ_open hΩ_sub f => hall_wightman_fourPoint_iff hΩ_open hΩ_sub f,
   fun hD_open hD_sub hΩ_sub => invariant_extension_fourPoint_iff hD_open hD_sub hΩ_sub,
   fun W _ hη E h_cov h_tr hperm =>
     let hd := wightmanInvExt4_descent W hη E h_cov h_tr hperm
     ⟨hd.1, hd.2.1, hd.2.2.1⟩⟩

def quadFormDomain4 : Set (Fin 6 → ℂ) :=
  { W | ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 < a + b + c →
    gramQuadForm4 W a b c ∉ nonnegRealRay }

def wNoQ4Witness : Fin 6 → ℂ :=
  ![-1 + 2 * Complex.I, -1 + 2 * Complex.I, -1, -2, -2 + 2 * Complex.I, -3]

theorem invariantExtendedTube4_subset_quadFormDomain4 :
    invariantExtendedTube4 ⊆ quadFormDomain4 := by
  intro W hW a b c ha hb hc hs
  exact gramQuadForm4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4 hW ha hb hc hs

lemma gramQuadForm4_wNoQ4Witness (a b c : ℝ) :
    gramQuadForm4 wNoQ4Witness a b c =
      ((-(a ^ 2 + b ^ 2 + c ^ 2) : ℝ) : ℂ) + ((2 * (a - b) ^ 2 : ℝ) : ℂ) * Complex.I := by
  dsimp [gramQuadForm4, wNoQ4Witness]
  push_cast
  ring

theorem wNoQ4Witness_mem_quadFormDomain4 : wNoQ4Witness ∈ quadFormDomain4 := by
  intro a b c ha hb hc hs hray
  rw [gramQuadForm4_wNoQ4Witness] at hray
  have hre := hray.2
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero] at hre
  have hpos : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  linarith

private lemma p53_mink_comm (x y : Fin 4 → ℝ) :
    minkowskiInner x y = minkowskiInner y x := by
  rw [minkowskiInner_explicit, minkowskiInner_explicit]
  ring

private lemma p53_mink_add_left (x y z : Fin 4 → ℝ) :
    minkowskiInner (x + y) z = minkowskiInner x z + minkowskiInner y z := by
  simp only [minkowskiInner_explicit, Pi.add_apply]
  ring

private lemma p53_mink_sub_left (x y z : Fin 4 → ℝ) :
    minkowskiInner (x - y) z = minkowskiInner x z - minkowskiInner y z := by
  simp only [minkowskiInner_explicit, Pi.sub_apply]
  ring

private lemma p53_mink_smul_left (t : ℝ) (x y : Fin 4 → ℝ) :
    minkowskiInner (t • x) y = t * minkowskiInner x y := by
  simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
  ring

private lemma p53_mink_pair_add_smul (v₁ v₂ u : Fin 4 → ℝ) (c₁ c₂ : ℝ) :
    minkowskiInner (v₁ + c₁ • u) (v₂ + c₂ • u) =
      minkowskiInner v₁ v₂ + c₁ * minkowskiInner u v₂ +
        c₂ * minkowskiInner v₁ u + c₁ * c₂ * minkowskiInner u u := by
  simp only [minkowskiInner_explicit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma p53_mink_cone_inner_pos {y₀ y₁ : Fin 4 → ℝ}
    (hy₀ : y₀ ∈ forward_light_cone) (hy₁ : y₁ ∈ forward_light_cone) :
    0 < minkowskiInner y₀ y₁ := by
  have h0_pos : 0 < y₀ 0 := hy₀.1
  have h1_pos : 0 < y₁ 0 := hy₁.1
  have hyy₀ : 0 < minkowskiInner y₀ y₀ := hy₀.2
  have hyy₁ : 0 < minkowskiInner y₁ y₁ := hy₁.2
  rw [minkowskiInner_explicit] at hyy₀ hyy₁ ⊢
  have hcs := cauchy_schwarz_3 (y₀ 1) (y₀ 2) (y₀ 3) (y₁ 1) (y₁ 2) (y₁ 3)
  have hs0 : (y₀ 1) ^ 2 + (y₀ 2) ^ 2 + (y₀ 3) ^ 2 < (y₀ 0) ^ 2 := by linarith
  have hs1 : (y₁ 1) ^ 2 + (y₁ 2) ^ 2 + (y₁ 3) ^ 2 < (y₁ 0) ^ 2 := by linarith
  have hmul : (y₀ 1 * y₁ 1 + y₀ 2 * y₁ 2 + y₀ 3 * y₁ 3) ^ 2 < (y₀ 0 * y₁ 0) ^ 2 := by
    calc (y₀ 1 * y₁ 1 + y₀ 2 * y₁ 2 + y₀ 3 * y₁ 3) ^ 2
        ≤ ((y₀ 1) ^ 2 + (y₀ 2) ^ 2 + (y₀ 3) ^ 2) *
            ((y₁ 1) ^ 2 + (y₁ 2) ^ 2 + (y₁ 3) ^ 2) := hcs
      _ ≤ ((y₀ 1) ^ 2 + (y₀ 2) ^ 2 + (y₀ 3) ^ 2) * (y₁ 0) ^ 2 :=
          mul_le_mul_of_nonneg_left hs1.le (by positivity)
      _ < (y₀ 0) ^ 2 * (y₁ 0) ^ 2 :=
          mul_lt_mul_of_pos_right hs0 (sq_pos_of_pos h1_pos)
      _ = (y₀ 0 * y₁ 0) ^ 2 := by ring
  nlinarith [mul_pos h0_pos h1_pos]

private lemma p53_mink_spatial_cauchy_schwarz {u v w : Fin 4 → ℝ}
    (hu : u ∈ forward_light_cone)
    (huv : minkowskiInner u v = 0) (huw : minkowskiInner u w = 0) :
    (minkowskiInner v w) ^ 2 ≤ (-minkowskiInner v v) * (-minkowskiInner w w) := by
  have hvu : minkowskiInner v u = 0 := by rwa [p53_mink_comm]
  have hwu : minkowskiInner w u = 0 := by rwa [p53_mink_comm]
  have hquad : ∀ t : ℝ,
      t ^ 2 * (-minkowskiInner v v) + 2 * t * (-minkowskiInner v w) +
        (-minkowskiInner w w) ≥ 0 := by
    intro t
    have hut : minkowskiInner (t • v + w) u = 0 := by
      rw [p53_mink_add_left, p53_mink_smul_left, hvu, hwu]; ring
    have hnp := minkowski_orthog_timelike_nonpos hu hut
    have hid : minkowskiInner (t • v + w) (t • v + w) =
        t ^ 2 * minkowskiInner v v + 2 * t * minkowskiInner v w + minkowskiInner w w := by
      simp only [minkowskiInner_explicit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    linarith
  let A : ℝ := -minkowskiInner v v
  let B : ℝ := -minkowskiInner v w
  let C : ℝ := -minkowskiInner w w
  have hA : 0 ≤ A := by
    have := minkowski_orthog_timelike_nonpos hu hvu
    linarith
  have hAC : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have hbad := hquad (-(C + 1) / (2 * B))
        have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hne
        have hid : (-(C + 1) / (2 * B)) ^ 2 * A + 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
          rw [hA0]
          field_simp [h2B]
          ring
        linarith
      rw [hA0, hB0]
      norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hquad (-B / A)
      have hid : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hA_pos.ne']
        ring
      have hfrac : 0 ≤ (A * C - B ^ 2) / A := by linarith
      rcases div_nonneg_iff.mp hfrac with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hB_sq : (minkowskiInner v w) ^ 2 = B ^ 2 := by dsimp [B]; ring
  rw [hB_sq]
  exact hAC

private lemma p53_mink_no_witness_pair {p₀ y₀ y₁ : Fin 4 → ℝ}
    (hy₀ : y₀ ∈ forward_light_cone) (hy₁ : y₁ ∈ forward_light_cone)
    (hu_le : minkowskiInner (y₀ + y₁) (y₀ + y₁) ≤ 2)
    (hp₀_sq : minkowskiInner p₀ p₀ - minkowskiInner y₀ y₀ = -1)
    (hp₀_y₀ : minkowskiInner p₀ y₀ = 1)
    (hp₀_u : minkowskiInner p₀ (y₀ + y₁) ≤ 0) : False := by
  let u : Fin 4 → ℝ := y₀ + y₁
  let U2 : ℝ := minkowskiInner u u
  have hu_cone : u ∈ forward_light_cone := forward_light_cone_add hy₀ hy₁
  have hU2_pos : 0 < U2 := hu_cone.2
  have hy01_pos : 0 < minkowskiInner y₀ y₁ := p53_mink_cone_inner_pos hy₀ hy₁
  have hy0u_pos : 0 < minkowskiInner y₀ u := by
    have heq : minkowskiInner y₀ u = minkowskiInner y₀ y₀ + minkowskiInner y₀ y₁ := by
      rw [p53_mink_comm y₀ u, p53_mink_add_left, p53_mink_comm y₁ y₀]
    linarith [hy₀.2]
  have hy1u_pos : 0 < minkowskiInner y₁ u := by
    have heq : minkowskiInner y₁ u = minkowskiInner y₀ y₁ + minkowskiInner y₁ y₁ := by
      rw [p53_mink_comm y₁ u, p53_mink_add_left]
    linarith [hy₁.2]
  have hU2_sum : minkowskiInner y₀ u + minkowskiInner y₁ u = U2 := by
    dsimp [U2]; rw [← p53_mink_add_left]
  let α : ℝ := minkowskiInner p₀ u / U2
  let β : ℝ := minkowskiInner y₀ u / U2
  have hα_np : α ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp₀_u hU2_pos.le
  have hβ_pos : 0 < β := div_pos hy0u_pos hU2_pos
  have h1mβ_pos : 0 < 1 - β := by
    have heq : 1 - β = minkowskiInner y₁ u / U2 := by
      dsimp [β]; field_simp [hU2_pos.ne']; linarith
    rw [heq]
    exact div_pos hy1u_pos hU2_pos
  let p_perp : Fin 4 → ℝ := p₀ - α • u
  let y_perp : Fin 4 → ℝ := y₀ - β • u
  have hp_perp_orth : minkowskiInner p_perp u = 0 := by
    rw [p53_mink_sub_left, p53_mink_smul_left]
    have hdiv : α * minkowskiInner u u = minkowskiInner p₀ u :=
      div_mul_cancel₀ _ hU2_pos.ne'
    linarith
  have hp_orth : minkowskiInner u p_perp = 0 := by rwa [p53_mink_comm]
  have hy_perp_orth : minkowskiInner y_perp u = 0 := by
    rw [p53_mink_sub_left, p53_mink_smul_left]
    have hdiv : β * minkowskiInner u u = minkowskiInner y₀ u :=
      div_mul_cancel₀ _ hU2_pos.ne'
    linarith
  have hy_orth : minkowskiInner u y_perp = 0 := by rwa [p53_mink_comm]
  let D : ℝ := -minkowskiInner y_perp y_perp
  let P : ℝ := -minkowskiInner p_perp p_perp
  have hD_nn : 0 ≤ D := by
    have := minkowski_orthog_timelike_nonpos hu_cone hy_perp_orth
    linarith
  have hy0_decomp : minkowskiInner y₀ y₀ = β ^ 2 * U2 - D := by
    have hy0_eq : y₀ = y_perp + β • u := by ext μ; simp [y_perp]
    rw [hy0_eq, p53_mink_pair_add_smul, hy_perp_orth, hy_orth]
    dsimp [D, U2]
    ring
  have hD_lt0 : D < β ^ 2 * U2 := by linarith [hy₀.2]
  have hy1_decomp : minkowskiInner y₁ y₁ = (1 - β) ^ 2 * U2 - D := by
    have hy1_eq : y₁ = -y_perp + (1 - β) • u := by
      ext μ
      simp only [y_perp, u, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hm_orth : minkowskiInner (-y_perp) u = 0 := by
      have : (-y_perp) = (-1 : ℝ) • y_perp := by ext μ; simp
      rw [this, p53_mink_smul_left, hy_perp_orth]; ring
    have hum_orth : minkowskiInner u (-y_perp) = 0 := by rwa [p53_mink_comm]
    have hm_sq : minkowskiInner (-y_perp) (-y_perp) = minkowskiInner y_perp y_perp := by
      simp only [minkowskiInner_explicit, Pi.neg_apply]; ring
    rw [hy1_eq, p53_mink_pair_add_smul, hum_orth, hm_orth, hm_sq]
    dsimp [D, U2]
    ring
  have hD_lt1 : D < (1 - β) ^ 2 * U2 := by linarith [hy₁.2]
  have hD_half : D < 1 / 2 := by
    by_cases hhalf : β ≤ 1 / 2
    · have hsq : β ^ 2 ≤ 1 / 4 := by nlinarith [hβ_pos]
      have h1 : β ^ 2 * U2 ≤ (1 / 4) * U2 := mul_le_mul_of_nonneg_right hsq hU2_pos.le
      linarith
    · have hhalf' : 1 - β ≤ 1 / 2 := by linarith
      have hsq : (1 - β) ^ 2 ≤ 1 / 4 := by nlinarith [h1mβ_pos]
      have h1 : (1 - β) ^ 2 * U2 ≤ (1 / 4) * U2 := mul_le_mul_of_nonneg_right hsq hU2_pos.le
      linarith
  have hp0_decomp : minkowskiInner p₀ p₀ = α ^ 2 * U2 - P := by
    have hp0_eq : p₀ = p_perp + α • u := by ext μ; simp [p_perp]
    rw [hp0_eq, p53_mink_pair_add_smul, hp_perp_orth, hp_orth]
    dsimp [P, U2]
    ring
  have hpy_decomp : minkowskiInner p₀ y₀ = α * β * U2 + minkowskiInner p_perp y_perp := by
    have hp0_eq : p₀ = p_perp + α • u := by ext μ; simp [p_perp]
    have hy0_eq : y₀ = y_perp + β • u := by ext μ; simp [y_perp]
    rw [hp0_eq, hy0_eq, p53_mink_pair_add_smul, hy_orth, hp_perp_orth]
    dsimp [U2]
    ring
  let s : ℝ := -α
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith
  have hpy_eq : minkowskiInner p_perp y_perp = 1 + s * β * U2 := by dsimp [s]; linarith
  have hcs := p53_mink_spatial_cauchy_schwarz hu_cone hp_orth hy_orth
  have hcs' : (1 + s * β * U2) ^ 2 ≤ P * D := by rw [← hpy_eq]; exact hcs
  have hP_eq : P = s ^ 2 * U2 + 1 - minkowskiInner y₀ y₀ := by
    have hs_sq : α ^ 2 = s ^ 2 := by dsimp [s]; ring
    linarith
  have h_bound1 : s ^ 2 * U2 * D ≤ s ^ 2 * β ^ 2 * U2 ^ 2 := by
    have hid : s ^ 2 * β ^ 2 * U2 ^ 2 = s ^ 2 * U2 * (β ^ 2 * U2) := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left hD_lt0.le (mul_nonneg (sq_nonneg s) hU2_pos.le)
  have h_bound2 : (1 - minkowskiInner y₀ y₀) * D ≤ D := by
    have hle1 : 1 - minkowskiInner y₀ y₀ ≤ 1 := by linarith [hy₀.2]
    exact mul_le_of_le_one_left hD_nn hle1
  have h_prod : P * D ≤ s ^ 2 * β ^ 2 * U2 ^ 2 + D := by
    have hid : P * D = s ^ 2 * U2 * D + (1 - minkowskiInner y₀ y₀) * D := by rw [hP_eq]; ring
    linarith
  have h_lhs : 1 + 2 * s * β * U2 + s ^ 2 * β ^ 2 * U2 ^ 2 = (1 + s * β * U2) ^ 2 := by ring
  have h2sbU_nn : 0 ≤ 2 * s * β * U2 := by positivity
  linarith

theorem wNoQ4Witness_notMem_invariantExtendedTube4 :
    wNoQ4Witness ∉ invariantExtendedTube4 := by
  intro hw_mem
  rw [invariantExtendedTube4_eq_image_forward_tube] at hw_mem
  rcases hw_mem with ⟨w, hw, hw_eq⟩
  have hW0 : complexMinkowskiSq (w 0 - w 1) = -1 + 2 * Complex.I := by
    have := congrFun hw_eq 0
    rw [invariantMap4_apply_zero] at this
    simpa [wNoQ4Witness] using this
  have hW1 : complexMinkowskiSq (w 1 - w 2) = -1 + 2 * Complex.I := by
    have := congrFun hw_eq 1
    rw [invariantMap4_apply_one] at this
    simpa [wNoQ4Witness] using this
  have hW3 : complexMinkowskiSq (w 0 - w 2) = -2 := by
    have := congrFun hw_eq 3
    rw [invariantMap4_apply_three] at this
    simpa [wNoQ4Witness] using this
  let p₀ : Fin 4 → ℝ := fun μ => -((w 0 - w 1) μ).re
  let y₀ : Fin 4 → ℝ := fun μ => -((w 0 - w 1) μ).im
  let p₁ : Fin 4 → ℝ := fun μ => -((w 1 - w 2) μ).re
  let y₁ : Fin 4 → ℝ := fun μ => -((w 1 - w 2) μ).im
  have hy₀ : y₀ ∈ forward_light_cone := hw 0 (by decide)
  have hy₁ : y₁ ∈ forward_light_cone := hw 1 (by decide)
  have hdecomp : ∀ (ζ : Fin 4 → ℂ),
      (complexMinkowskiSq ζ).re =
        minkowskiInner (fun μ => -(ζ μ).re) (fun μ => -(ζ μ).re) -
          minkowskiInner (fun μ => -(ζ μ).im) (fun μ => -(ζ μ).im) ∧
      (complexMinkowskiSq ζ).im =
        2 * minkowskiInner (fun μ => -(ζ μ).re) (fun μ => -(ζ μ).im) := by
    intro ζ
    rw [complexMinkowskiSq_explicit, minkowskiInner_explicit, minkowskiInner_explicit,
      minkowskiInner_explicit]
    simp only [Complex.sub_re, Complex.sub_im, sq, Complex.mul_re, Complex.mul_im]
    constructor <;> ring
  have hp₀_re_im := hdecomp (w 0 - w 1)
  have hp₀_sq : minkowskiInner p₀ p₀ - minkowskiInner y₀ y₀ = -1 := by
    have hre0 : (complexMinkowskiSq (w 0 - w 1)).re = -1 := by rw [hW0]; simp
    linarith [hp₀_re_im.1]
  have hp₀_y₀ : minkowskiInner p₀ y₀ = 1 := by
    have him0 : (complexMinkowskiSq (w 0 - w 1)).im = 2 := by rw [hW0]; simp
    linarith [hp₀_re_im.2]
  have hp₁_re_im := hdecomp (w 1 - w 2)
  have hp₁_sq : minkowskiInner p₁ p₁ - minkowskiInner y₁ y₁ = -1 := by
    have hre1 : (complexMinkowskiSq (w 1 - w 2)).re = -1 := by rw [hW1]; simp
    linarith [hp₁_re_im.1]
  have hp₁_y₁ : minkowskiInner p₁ y₁ = 1 := by
    have him1 : (complexMinkowskiSq (w 1 - w 2)).im = 2 := by rw [hW1]; simp
    linarith [hp₁_re_im.2]
  have h02_re : (fun μ => -((w 0 - w 2) μ).re) = p₀ + p₁ := by
    ext μ; simp only [p₀, p₁, Pi.add_apply, Pi.sub_apply, Complex.sub_re]; ring
  have h02_im : (fun μ => -((w 0 - w 2) μ).im) = y₀ + y₁ := by
    ext μ; simp only [y₀, y₁, Pi.add_apply, Pi.sub_apply, Complex.sub_im]; ring
  have hpq_re_im := hdecomp (w 0 - w 2)
  rw [h02_re, h02_im] at hpq_re_im
  have hqu : minkowskiInner (p₀ + p₁) (y₀ + y₁) = 0 := by
    have him3 : (complexMinkowskiSq (w 0 - w 2)).im = 0 := by rw [hW3]; simp
    linarith [hpq_re_im.2]
  have hu_cone : y₀ + y₁ ∈ forward_light_cone := forward_light_cone_add hy₀ hy₁
  have hqq : minkowskiInner (p₀ + p₁) (p₀ + p₁) ≤ 0 :=
    minkowski_orthog_timelike_nonpos hu_cone hqu
  have huu_le : minkowskiInner (y₀ + y₁) (y₀ + y₁) ≤ 2 := by
    have hre3 : (complexMinkowskiSq (w 0 - w 2)).re = -2 := by rw [hW3]; simp
    linarith [hpq_re_im.1]
  have hsum : minkowskiInner p₀ (y₀ + y₁) + minkowskiInner p₁ (y₀ + y₁) = 0 := by
    rw [← p53_mink_add_left]; exact hqu
  rcases le_or_gt (minkowskiInner p₀ (y₀ + y₁)) 0 with h0 | h0
  · exact p53_mink_no_witness_pair hy₀ hy₁ huu_le hp₀_sq hp₀_y₀ h0
  · have h1 : minkowskiInner p₁ (y₀ + y₁) ≤ 0 := by linarith
    have h1' : minkowskiInner p₁ (y₁ + y₀) ≤ 0 := by rwa [add_comm y₁ y₀]
    have huu_le' : minkowskiInner (y₁ + y₀) (y₁ + y₀) ≤ 2 := by rwa [add_comm y₁ y₀]
    exact p53_mink_no_witness_pair hy₁ hy₀ huu_le' hp₁_sq hp₁_y₁ h1'

theorem invariantExtendedTube4_ssubset_quadFormDomain4 :
    invariantExtendedTube4 ⊂ quadFormDomain4 :=
  ⟨invariantExtendedTube4_subset_quadFormDomain4, fun hsub =>
    wNoQ4Witness_notMem_invariantExtendedTube4 (hsub wNoQ4Witness_mem_quadFormDomain4)⟩

def invExpMap4 (Z : Fin 6 → ℂ) : Fin 6 → ℂ :=
  fun k => -Complex.exp (Z k)

def logStripBase4 : Set (Fin 6 → ℝ) :=
  { θ | ∀ k : Fin 6, |θ k| < Real.pi }

def unionQuadFormDomain4 : Set (Fin 6 → ℂ) :=
  ⋃ k : Fin 12, permInv4 (permChainFour k) ⁻¹' quadFormDomain4

def bochnerLogMaxBase4 : Set (Fin 6 → ℝ) :=
  { θ | θ ∈ logStripBase4 ∧
    ∀ x : Fin 6 → ℝ,
      invExpMap4 (fun k => (x k : ℂ) + (θ k : ℂ) * Complex.I) ∈ invariantPermutedTube4 }

def genericAngleSet4 : Set (Fin 6 → ℝ) :=
  { θ | θ ∈ logStripBase4 ∧ (∀ k : Fin 6, θ k ≠ 0) ∧
    (∀ i j : Fin 6, i ≠ j → Real.sin (θ i - θ j) ≠ 0) }

def oppPair4 : Fin 3 → Fin 6 × Fin 6 :=
  ![(0, 2), (1, 5), (3, 4)]

private def p53_eAngle (θ : ℝ) : ℂ :=
  -Complex.exp ((θ : ℂ) * Complex.I)

private lemma p53_eAngle_re (θ : ℝ) : (p53_eAngle θ).re = -Real.cos θ := by
  dsimp [p53_eAngle]
  rw [Complex.exp_ofReal_mul_I_re]

private lemma p53_eAngle_im (θ : ℝ) : (p53_eAngle θ).im = -Real.sin θ := by
  dsimp [p53_eAngle]
  rw [Complex.exp_ofReal_mul_I_im]

private lemma p53_norm_eAngle (θ : ℝ) : ‖p53_eAngle θ‖ = 1 := by
  dsimp [p53_eAngle]
  rw [norm_neg, Complex.norm_exp_ofReal_mul_I]

private lemma p53_invExp4_polar (x θ : ℝ) :
    -Complex.exp ((x : ℂ) + (θ : ℂ) * Complex.I) =
      (Real.exp x : ℂ) * p53_eAngle θ := by
  dsimp [p53_eAngle]
  rw [Complex.exp_add, Complex.ofReal_exp]
  ring

lemma gramQuadForm4_coeffs (W : Fin 6 → ℂ) (a b c : ℝ) :
    gramQuadForm4 W a b c =
      ((a * (a - b) : ℝ) : ℂ) * W 0 + (((b - a) * (b - c) : ℝ) : ℂ) * W 1 +
      ((c * (c - b) : ℝ) : ℂ) * W 2 + ((a * (b - c) : ℝ) : ℂ) * W 3 +
      ((c * (b - a) : ℝ) : ℂ) * W 4 + ((a * c : ℝ) : ℂ) * W 5 := by
  dsimp [gramQuadForm4]
  push_cast
  ring

private lemma p53_sin_pos_of_pos_lt_pi {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi ht0 htpi

lemma p53_sin_neg_of_neg_gt_neg_pi {t : ℝ} (htpi : -Real.pi < t) (ht0 : t < 0) :
    Real.sin t < 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht0) (by linarith)
  rw [Real.sin_neg] at h
  linarith

private lemma p53_sin_ne_zero_of_abs_lt_pi {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < Real.pi) :
    Real.sin t ≠ 0 := by
  rcases abs_lt.mp ht with ⟨hl, hr⟩
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · exact (p53_sin_neg_of_neg_gt_neg_pi hl hneg).ne
  · exact (p53_sin_pos_of_pos_lt_pi hpos hr).ne'

lemma p53_sin_eq_zero_of_abs_lt_two_pi {x : ℝ} (hx : |x| < 2 * Real.pi)
    (hs : Real.sin x = 0) : x = -Real.pi ∨ x = 0 ∨ x = Real.pi := by
  rcases Real.sin_eq_zero_iff.mp hs with ⟨k, hk⟩
  have hk_abs : |(k : ℝ)| * Real.pi < 2 * Real.pi := by
    calc |(k : ℝ)| * Real.pi = |(k : ℝ)| * |Real.pi| := by rw [abs_of_pos Real.pi_pos]
      _ = |(k : ℝ) * Real.pi| := (abs_mul _ _).symm
      _ = |x| := by rw [hk]
      _ < 2 * Real.pi := hx
  have hk_real : |(k : ℝ)| < 2 := by
    nlinarith [Real.pi_pos, abs_nonneg (k : ℝ)]
  have hk_int : |k| < 2 := by exact_mod_cast hk_real
  have hk_bd : -2 < k ∧ k < 2 := abs_lt.mp hk_int
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · left; simpa using hk.symm
  · right; left; simpa using hk.symm
  · right; right; simpa using hk.symm

private lemma p53_oppPair4_ne (r : Fin 3) : (oppPair4 r).1 ≠ (oppPair4 r).2 := by
  fin_cases r <;> decide

private lemma p53_permPairIdx4_inj (k : Fin 12) :
    Function.Injective (permPairIdx4 (permChainFour k)) := by
  intro i j hij
  revert i j
  fin_cases k <;> decide

private lemma p53_permPairIdx4_oppPair_cases (r : Fin 3) (k : Fin 12) :
    let α := (oppPair4 r).1
    let β := (oppPair4 r).2
    let f := permPairIdx4 (permChainFour k)
    ((f 0 = α ∧ f 2 = β) ∨ (f 0 = β ∧ f 2 = α)) ∨
    ((f 3 = α ∧ f 4 = β) ∨ (f 3 = β ∧ f 4 = α)) ∨
    ((f 1 = α ∧ f 5 = β) ∨ (f 1 = β ∧ f 5 = α)) := by
  fin_cases r <;> fin_cases k <;> decide

private lemma p53_permPairIdx4_compl_M (k : Fin 12) (w : Fin 6)
    (hw1 : w ≠ permPairIdx4 (permChainFour k) 1)
    (hw5 : w ≠ permPairIdx4 (permChainFour k) 5) :
    w = permPairIdx4 (permChainFour k) 0 ∨ w = permPairIdx4 (permChainFour k) 2 ∨
      w = permPairIdx4 (permChainFour k) 3 ∨ w = permPairIdx4 (permChainFour k) 4 := by
  revert w hw1 hw5
  fin_cases k <;> decide

private lemma p53_pigeonhole_two (m₁ m₂ : Fin 6) :
    ∃ r : Fin 3,
      m₁ ≠ (oppPair4 r).1 ∧ m₁ ≠ (oppPair4 r).2 ∧
      m₂ ≠ (oppPair4 r).1 ∧ m₂ ≠ (oppPair4 r).2 := by
  fin_cases m₁ <;> fin_cases m₂ <;> decide

private lemma p53_exists_nonExtremal_oppPair {θ : Fin 6 → ℝ} (hθ : θ ∈ genericAngleSet4) :
    ∃ r : Fin 3,
      let α := (oppPair4 r).1
      let β := (oppPair4 r).2
      ∀ u, (u = α ∨ u = β) →
        ∃ w : Fin 6, w ≠ α ∧ w ≠ β ∧
          0 < Real.sin (θ w) / Real.sin (θ u) ∧
          0 < Real.sin (θ w - θ u) / Real.sin (θ u) := by
  have hθ_inj : Function.Injective θ := by
    intro i j hij
    by_contra hne
    have hs : Real.sin (θ i - θ j) = 0 := by rw [hij, sub_self, Real.sin_zero]
    exact hθ.2.2 i j hne hs
  obtain ⟨mp, _, hmp⟩ := Finset.exists_max_image Finset.univ θ Finset.univ_nonempty
  obtain ⟨mm, _, hmm⟩ := Finset.exists_min_image Finset.univ θ Finset.univ_nonempty
  obtain ⟨r, h1, h2, h3, h4⟩ := p53_pigeonhole_two mp mm
  refine ⟨r, fun u hu => ?_⟩
  have hu_strip := abs_lt.mp (hθ.1 u)
  have hu_ne : θ u ≠ 0 := hθ.2.1 u
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · refine ⟨mm, h3, h4, ?_, ?_⟩
    · have hu_diff : u ≠ mm := by
        intro heq; subst heq; rcases hu with rfl | rfl <;> contradiction
      have hlt : θ mm < θ u := lt_of_le_of_ne (hmm u (Finset.mem_univ u))
        fun h => hu_diff (hθ_inj h.symm)
      have hm_strip := abs_lt.mp (hθ.1 mm)
      have hsu : Real.sin (θ u) < 0 := p53_sin_neg_of_neg_gt_neg_pi hu_strip.1 hu_neg
      have hsw : Real.sin (θ mm) < 0 :=
        p53_sin_neg_of_neg_gt_neg_pi hm_strip.1 (hlt.trans hu_neg)
      exact div_pos_of_neg_of_neg hsw hsu
    · have hu_diff : u ≠ mm := by
        intro heq; subst heq; rcases hu with rfl | rfl <;> contradiction
      have hlt : θ mm < θ u := lt_of_le_of_ne (hmm u (Finset.mem_univ u))
        fun h => hu_diff (hθ_inj h.symm)
      have hm_strip := abs_lt.mp (hθ.1 mm)
      have hsu : Real.sin (θ u) < 0 := p53_sin_neg_of_neg_gt_neg_pi hu_strip.1 hu_neg
      have hsd : Real.sin (θ mm - θ u) < 0 :=
        p53_sin_neg_of_neg_gt_neg_pi (by linarith) (by linarith)
      exact div_pos_of_neg_of_neg hsd hsu
  · refine ⟨mp, h1, h2, ?_, ?_⟩
    · have hu_diff : u ≠ mp := by
        intro heq; subst heq; rcases hu with rfl | rfl <;> contradiction
      have hlt : θ u < θ mp := lt_of_le_of_ne (hmp u (Finset.mem_univ u))
        fun h => hu_diff (hθ_inj h)
      have hm_strip := abs_lt.mp (hθ.1 mp)
      have hsu : 0 < Real.sin (θ u) := p53_sin_pos_of_pos_lt_pi hu_pos hu_strip.2
      have hsw : 0 < Real.sin (θ mp) :=
        p53_sin_pos_of_pos_lt_pi (hu_pos.trans hlt) hm_strip.2
      exact div_pos hsw hsu
    · have hu_diff : u ≠ mp := by
        intro heq; subst heq; rcases hu with rfl | rfl <;> contradiction
      have hlt : θ u < θ mp := lt_of_le_of_ne (hmp u (Finset.mem_univ u))
        fun h => hu_diff (hθ_inj h)
      have hm_strip := abs_lt.mp (hθ.1 mp)
      have hsu : 0 < Real.sin (θ u) := p53_sin_pos_of_pos_lt_pi hu_pos hu_strip.2
      have hsd : 0 < Real.sin (θ mp - θ u) :=
        p53_sin_pos_of_pos_lt_pi (by linarith) (by linarith)
      exact div_pos hsd hsu

private lemma p53_exists_mem_nonnegRealRay_of_ivt {φ : ℝ → ℂ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hcont : ContinuousOn (fun t => (φ t).im) (Set.Icc t₁ t₂))
    (hre : ∀ t ∈ Set.Icc t₁ t₂, 0 < (φ t).re)
    (him : ((φ t₁).im ≤ 0 ∧ 0 ≤ (φ t₂).im) ∨ (0 ≤ (φ t₁).im ∧ (φ t₂).im ≤ 0)) :
    ∃ t ∈ Set.Icc t₁ t₂, φ t ∈ nonnegRealRay := by
  have ht : ∃ t ∈ Set.Icc t₁ t₂, (φ t).im = 0 := by
    rcases him with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Icc hle hcont ⟨h1, h2⟩
    · exact intermediate_value_Icc' hle hcont ⟨h2, h1⟩
  rcases ht with ⟨t, ht_mem, him0⟩
  exact ⟨t, ht_mem, him0, (hre t ht_mem).le⟩

private lemma p53_eAngle_target_one {θu θv : ℝ} (hsd : Real.sin (θu - θv) ≠ 0) :
    let p := Real.sin θv / Real.sin (θu - θv)
    let q := -Real.sin θu / Real.sin (θu - θv)
    (p : ℂ) * p53_eAngle θu + (q : ℂ) * p53_eAngle θv = 1 := by
  intro p q
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, p53_eAngle_re, Complex.one_re]
    dsimp [p, q]
    field_simp [hsd]
    have hsin : Real.sin (θu - θv) = Real.sin θu * Real.cos θv - Real.cos θu * Real.sin θv :=
      Real.sin_sub θu θv
    linarith
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, p53_eAngle_im, Complex.one_im]
    dsimp [p, q]
    field_simp [hsd]
    ring

private def p53_oppRadW (θ : Fin 6 → ℝ) (α β : Fin 6) (R : ℝ) : Fin 6 → ℂ :=
  fun k => if k = α ∨ k = β then (R : ℂ) * p53_eAngle (θ k) else p53_eAngle (θ k)

private lemma p53_break_of_two_coeff_curve {θ : Fin 6 → ℝ} {α β : Fin 6}
    {k : Fin 12} {i₁ i₂ : Fin 6}
    (hi₁ : permPairIdx4 (permChainFour k) i₁ = α ∨ permPairIdx4 (permChainFour k) i₁ = β)
    (hi₂ : permPairIdx4 (permChainFour k) i₂ = α ∨ permPairIdx4 (permChainFour k) i₂ = β)
    {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    {a b c : ℝ → ℝ}
    (ha_cont : ContinuousOn a (Set.Icc t₁ t₂))
    (hb_cont : ContinuousOn b (Set.Icc t₁ t₂))
    (hc_cont : ContinuousOn c (Set.Icc t₁ t₂))
    (hnonneg : ∀ t ∈ Set.Icc t₁ t₂, 0 ≤ a t ∧ 0 ≤ b t ∧ 0 ≤ c t ∧ 0 < a t + b t + c t)
    {coeff : (ℝ → ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ → ℝ)}
    {rem : (Fin 6 → ℂ) → ℝ → ℂ}
    (hsplit : ∀ (W : Fin 6 → ℂ) (t : ℝ),
      gramQuadForm4 W (a t) (b t) (c t) =
        ((coeff.1 (a t) (b t) (c t) : ℝ) : ℂ) * W i₁ +
        ((coeff.2 (a t) (b t) (c t) : ℝ) : ℂ) * W i₂ + rem W t)
    (hrem_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℝ) (t : ℝ), 1 ≤ R → t ∈ Set.Icc t₁ t₂ →
      ‖rem (permInv4 (permChainFour k) (p53_oppRadW θ α β R)) t‖ ≤ M)
    (hL_re_min : ∃ re₀ : ℝ, 0 < re₀ ∧ ∀ t ∈ Set.Icc t₁ t₂,
      let u := permPairIdx4 (permChainFour k) i₁
      let v := permPairIdx4 (permChainFour k) i₂
      let L := ((coeff.1 (a t) (b t) (c t) : ℝ) : ℂ) * p53_eAngle (θ u) +
        ((coeff.2 (a t) (b t) (c t) : ℝ) : ℂ) * p53_eAngle (θ v)
      re₀ ≤ L.re)
    (hL_im :
      let u := permPairIdx4 (permChainFour k) i₁
      let v := permPairIdx4 (permChainFour k) i₂
      let L := fun t => ((coeff.1 (a t) (b t) (c t) : ℝ) : ℂ) * p53_eAngle (θ u) +
        ((coeff.2 (a t) (b t) (c t) : ℝ) : ℂ) * p53_eAngle (θ v)
      ((L t₁).im < 0 ∧ 0 < (L t₂).im) ∨ (0 < (L t₁).im ∧ (L t₂).im < 0)) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      permInv4 (permChainFour k) (p53_oppRadW θ α β R) ∉ quadFormDomain4 := by
  let u := permPairIdx4 (permChainFour k) i₁
  let v := permPairIdx4 (permChainFour k) i₂
  let L : ℝ → ℂ := fun t =>
    ((coeff.1 (a t) (b t) (c t) : ℝ) : ℂ) * p53_eAngle (θ u) +
    ((coeff.2 (a t) (b t) (c t) : ℝ) : ℂ) * p53_eAngle (θ v)
  obtain ⟨M, hM_nn, hM⟩ := hrem_bound
  obtain ⟨re₀, hre₀_pos, hre₀⟩ := hL_re_min
  let im₀ : ℝ := min |(L t₁).im| |(L t₂).im|
  have him₀_pos : 0 < im₀ := by
    rcases hL_im with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact lt_min (abs_pos.mpr h1.ne) (abs_pos.mpr h2.ne')
    · exact lt_min (abs_pos.mpr h1.ne') (abs_pos.mpr h2.ne)
  let eps0 : ℝ := min re₀ im₀
  have heps0_pos : 0 < eps0 := lt_min hre₀_pos him₀_pos
  let R₀ : ℝ := max 1 (2 * M / eps0 + 1)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left 1 _
  refine ⟨R₀, hR₀_ge1, fun R hR hQ4 => ?_⟩
  have hR_ge1 : 1 ≤ R := hR₀_ge1.trans hR
  have hR_pos : 0 < R := by linarith
  let WR := permInv4 (permChainFour k) (p53_oppRadW θ α β R)
  have hMR_lt : M / R < eps0 := by
    have hgt : 2 * M / eps0 < R :=
      lt_of_lt_of_le (by linarith [le_max_right (1 : ℝ) (2 * M / eps0 + 1)]) hR
    have hM_mul : 2 * M < R * eps0 := (div_lt_iff₀ heps0_pos).mp hgt
    rw [div_lt_iff₀ hR_pos]
    linarith
  have hW1 : WR i₁ = (R : ℂ) * p53_eAngle (θ u) := by
    dsimp [WR, permInv4, p53_oppRadW, u]
    rw [ite_eq_left hi₁]
  have hW2 : WR i₂ = (R : ℂ) * p53_eAngle (θ v) := by
    dsimp [WR, permInv4, p53_oppRadW, v]
    rw [ite_eq_left hi₂]
  let φ : ℝ → ℂ := fun t => ((R⁻¹ : ℝ) : ℂ) * gramQuadForm4 WR (a t) (b t) (c t)
  have hφ_eq : ∀ t : ℝ, φ t = L t + ((R⁻¹ : ℝ) : ℂ) * rem WR t := by
    intro t
    dsimp [φ, L]
    rw [hsplit WR t, hW1, hW2]
    have hRinv : (R⁻¹ : ℝ) * R = 1 := inv_mul_cancel₀ hR_pos.ne'
    have hRinvC : ((R⁻¹ : ℝ) : ℂ) * (R : ℂ) = 1 := by exact_mod_cast hRinv
    calc ((R⁻¹ : ℝ) : ℂ) *
          (((coeff.1 (a t) (b t) (c t) : ℝ) : ℂ) * ((R : ℂ) * p53_eAngle (θ u)) +
            ((coeff.2 (a t) (b t) (c t) : ℝ) : ℂ) * ((R : ℂ) * p53_eAngle (θ v)) + rem WR t)
        = (((coeff.1 (a t) (b t) (c t) : ℝ) : ℂ) * p53_eAngle (θ u) +
            ((coeff.2 (a t) (b t) (c t) : ℝ) : ℂ) * p53_eAngle (θ v)) *
            (((R⁻¹ : ℝ) : ℂ) * (R : ℂ)) + ((R⁻¹ : ℝ) : ℂ) * rem WR t := by ring
      _ = _ := by rw [hRinvC, mul_one]
  have hφ_cont : ContinuousOn (fun t => (φ t).im) (Set.Icc t₁ t₂) := by
    refine Complex.continuous_im.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ContinuousOn.mul continuousOn_const ?_
    have hq_eq : (fun t => gramQuadForm4 WR (a t) (b t) (c t)) =
        fun t => ((a t * (a t - b t) : ℝ) : ℂ) * WR 0 +
          (((b t - a t) * (b t - c t) : ℝ) : ℂ) * WR 1 +
          ((c t * (c t - b t) : ℝ) : ℂ) * WR 2 +
          ((a t * (b t - c t) : ℝ) : ℂ) * WR 3 +
          ((c t * (b t - a t) : ℝ) : ℂ) * WR 4 +
          ((a t * c t : ℝ) : ℂ) * WR 5 := by
      ext t; exact gramQuadForm4_coeffs WR (a t) (b t) (c t)
    rw [hq_eq]
    have hq0 : ContinuousOn (fun t => ((a t * (a t - b t) : ℝ) : ℂ) * WR 0) (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (ha_cont.mul (ha_cont.sub hb_cont)) (Set.mapsTo_univ _ _))).mul continuousOn_const
    have hq1 : ContinuousOn (fun t => (((b t - a t) * (b t - c t) : ℝ) : ℂ) * WR 1)
        (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        ((hb_cont.sub ha_cont).mul (hb_cont.sub hc_cont))
        (Set.mapsTo_univ _ _))).mul continuousOn_const
    have hq2 : ContinuousOn (fun t => ((c t * (c t - b t) : ℝ) : ℂ) * WR 2) (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (hc_cont.mul (hc_cont.sub hb_cont)) (Set.mapsTo_univ _ _))).mul continuousOn_const
    have hq3 : ContinuousOn (fun t => ((a t * (b t - c t) : ℝ) : ℂ) * WR 3) (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (ha_cont.mul (hb_cont.sub hc_cont)) (Set.mapsTo_univ _ _))).mul continuousOn_const
    have hq4 : ContinuousOn (fun t => ((c t * (b t - a t) : ℝ) : ℂ) * WR 4) (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (hc_cont.mul (hb_cont.sub ha_cont)) (Set.mapsTo_univ _ _))).mul continuousOn_const
    have hq5 : ContinuousOn (fun t => ((a t * c t : ℝ) : ℂ) * WR 5) (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (ha_cont.mul hc_cont) (Set.mapsTo_univ _ _))).mul continuousOn_const
    exact ((((hq0.add hq1).add hq2).add hq3).add hq4).add hq5
  have hrem_small : ∀ t ∈ Set.Icc t₁ t₂,
      |(((R⁻¹ : ℝ) : ℂ) * rem WR t).re| < eps0 ∧
      |(((R⁻¹ : ℝ) : ℂ) * rem WR t).im| < eps0 := by
    intro t ht
    have hnorm : ‖((R⁻¹ : ℝ) : ℂ) * rem WR t‖ ≤ M / R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hM R t hR_ge1 ht) hR_pos.le
    exact ⟨(Complex.abs_re_le_norm _).trans_lt (hnorm.trans_lt hMR_lt),
      (Complex.abs_im_le_norm _).trans_lt (hnorm.trans_lt hMR_lt)⟩
  have hφ_re : ∀ t ∈ Set.Icc t₁ t₂, 0 < (φ t).re := by
    intro t ht
    rw [hφ_eq t, Complex.add_re (L t)]
    have hlt := (abs_lt.mp (hrem_small t ht).1).1
    have hmin_le : eps0 ≤ re₀ := min_le_left _ _
    have hL_ge : re₀ ≤ (L t).re := hre₀ t ht
    linarith
  have hφ_im : ((φ t₁).im ≤ 0 ∧ 0 ≤ (φ t₂).im) ∨ (0 ≤ (φ t₁).im ∧ (φ t₂).im ≤ 0) := by
    have ht1 : t₁ ∈ Set.Icc t₁ t₂ := ⟨le_rfl, hlt.le⟩
    have ht2 : t₂ ∈ Set.Icc t₁ t₂ := ⟨hlt.le, le_rfl⟩
    have him_le1 : eps0 ≤ |(L t₁).im| := (min_le_right _ _).trans (min_le_left _ _)
    have him_le2 : eps0 ≤ |(L t₂).im| := (min_le_right _ _).trans (min_le_right _ _)
    have hr1 := abs_lt.mp (hrem_small t₁ ht1).2
    have hr2 := abs_lt.mp (hrem_small t₂ ht2).2
    have hφ1_im : (φ t₁).im = (L t₁).im + (((R⁻¹ : ℝ) : ℂ) * rem WR t₁).im := by
      rw [hφ_eq t₁]; exact Complex.add_im (L t₁) _
    have hφ2_im : (φ t₂).im = (L t₂).im + (((R⁻¹ : ℝ) : ℂ) * rem WR t₂).im := by
      rw [hφ_eq t₂]; exact Complex.add_im (L t₂) _
    rw [hφ1_im, hφ2_im]
    rcases hL_im with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (L t₁).im < 0 := h1
      have h2' : 0 < (L t₂).im := h2
      left
      have h1a : -(L t₁).im = |(L t₁).im| := (abs_of_neg h1').symm
      have h2a : (L t₂).im = |(L t₂).im| := (abs_of_pos h2').symm
      constructor <;> linarith
    · have h1' : 0 < (L t₁).im := h1
      have h2' : (L t₂).im < 0 := h2
      right
      have h1a : (L t₁).im = |(L t₁).im| := (abs_of_pos h1').symm
      have h2a : -(L t₂).im = |(L t₂).im| := (abs_of_neg h2').symm
      constructor <;> linarith
  obtain ⟨t, ht_mem, hray⟩ := p53_exists_mem_nonnegRealRay_of_ivt hlt.le hφ_cont hφ_re hφ_im
  have hnn := hnonneg t ht_mem
  have hq_ray : gramQuadForm4 WR (a t) (b t) (c t) ∈ nonnegRealRay := by
    have h_eq : gramQuadForm4 WR (a t) (b t) (c t) = (R : ℂ) * φ t := by
      dsimp [φ]
      have hR_mul : (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast (mul_inv_cancel₀ hR_pos.ne')
      rw [← mul_assoc, hR_mul, one_mul]
    rw [h_eq]
    refine ⟨?_, ?_⟩
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hray.1,
        mul_zero]
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hR_pos.le hray.2
  exact hQ4 (a t) (b t) (c t) hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2 hq_ray

private lemma p53_oppRadW_other_norm {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    {i₁ i₂ j : Fin 6}
    (h12 : (permPairIdx4 (permChainFour k) i₁ = α ∧
        permPairIdx4 (permChainFour k) i₂ = β) ∨
      (permPairIdx4 (permChainFour k) i₁ = β ∧
        permPairIdx4 (permChainFour k) i₂ = α))
    (hj1 : j ≠ i₁) (hj2 : j ≠ i₂) (R : ℝ) :
    ‖permInv4 (permChainFour k) (p53_oppRadW θ α β R) j‖ = 1 := by
  let f := permPairIdx4 (permChainFour k)
  have hf_inj := p53_permPairIdx4_inj k
  have hne : f j ≠ α ∧ f j ≠ β := by
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun h => hj1 (hf_inj (h.trans h1.symm)),
        fun h => hj2 (hf_inj (h.trans h2.symm))⟩
    · exact ⟨fun h => hj2 (hf_inj (h.trans h2.symm)),
        fun h => hj1 (hf_inj (h.trans h1.symm))⟩
  have hnot : ¬ (f j = α ∨ f j = β) := fun h => h.elim hne.1 hne.2
  change ‖p53_oppRadW θ α β R (f j)‖ = 1
  dsimp [p53_oppRadW]
  rw [ite_eq_right hnot]
  exact p53_norm_eAngle (θ (f j))

private lemma p53_quad_shift_L_params {x₀ κ d₀ θx : ℝ}
    (hx₀ : 0 < x₀) (hκ : 0 < κ) (hd₀ : d₀ ≠ 0) (hsx : Real.sin θx ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ η ≤ x₀ / 2 ∧
      (∀ t ∈ Set.Icc (-η) η,
        κ / 2 ≤ ((κ : ℂ) + ((t * (d₀ + t) : ℝ) : ℂ) * p53_eAngle θx).re) ∧
      (((((κ : ℂ) + (((-η) * (d₀ + (-η)) : ℝ) : ℂ) * p53_eAngle θx).im < 0 ∧
          0 < ((κ : ℂ) + ((η * (d₀ + η) : ℝ) : ℂ) * p53_eAngle θx).im) ∨
        (0 < ((κ : ℂ) + (((-η) * (d₀ + (-η)) : ℝ) : ℂ) * p53_eAngle θx).im ∧
          ((κ : ℂ) + ((η * (d₀ + η) : ℝ) : ℂ) * p53_eAngle θx).im < 0))) := by
  let η : ℝ := min (x₀ / 2) (min (1 / 2) (min (|d₀| / 2) (κ / (4 * (|d₀| + 1)))))
  have hη_pos : 0 < η := lt_min (half_pos hx₀) (lt_min (by norm_num)
    (lt_min (div_pos (abs_pos.mpr hd₀) two_pos) (div_pos hκ (by positivity))))
  have hη_x₀ : η ≤ x₀ / 2 := min_le_left _ _
  have hη_half : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_d : η ≤ |d₀| / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη_κ : η ≤ κ / (4 * (|d₀| + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η, hη_pos, hη_x₀, ?_, ?_⟩
  · intro t ht
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, p53_eAngle_re]
    have ht_abs : |t| ≤ η := abs_le.mpr ⟨ht.1, ht.2⟩
    have hd_abs : |d₀ + t| ≤ |d₀| + 1 :=
      (abs_add_le d₀ t).trans (by linarith [ht_abs.trans hη_half])
    have hprod_le : |t * (d₀ + t) * (-Real.cos θx)| ≤ |t| * (|d₀| + 1) := by
      rw [abs_mul, abs_mul, abs_neg]
      have hcos : |Real.cos θx| ≤ 1 := Real.abs_cos_le_one θx
      have h1 : |t| * |d₀ + t| ≤ |t| * (|d₀| + 1) :=
        mul_le_mul_of_nonneg_left hd_abs (abs_nonneg t)
      have h2 : |t| * |d₀ + t| * |Real.cos θx| ≤ |t| * |d₀ + t| * 1 :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      linarith
    have hmul_lt : η * (|d₀| + 1) ≤ κ / 4 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|d₀| + 1))] at hη_κ
      linarith
    have hbound : |t * (d₀ + t) * (-Real.cos θx)| ≤ κ / 4 := by
      have : |t| * (|d₀| + 1) ≤ η * (|d₀| + 1) :=
        mul_le_mul_of_nonneg_right ht_abs (by positivity)
      linarith
    linarith [(abs_le.mp hbound).1]
  · have him_eq : ∀ t : ℝ,
        ((κ : ℂ) + ((t * (d₀ + t) : ℝ) : ℂ) * p53_eAngle θx).im =
          -t * (d₀ + t) * Real.sin θx := by
      intro t
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, p53_eAngle_im]
      ring
    rw [him_eq (-η), him_eq η]
    have h_op : (-η * (d₀ + -η)) * (η * (d₀ + η)) < 0 := by
      have hη_sq : η ^ 2 ≤ d₀ ^ 2 / 4 := by
        have h1 : η ≤ |d₀| / 2 := hη_d
        have h2 : η ^ 2 ≤ (|d₀| / 2) ^ 2 := sq_le_sq' (by linarith) h1
        have h3 : (|d₀| / 2) ^ 2 = d₀ ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
        linarith
      have hdiff : 0 < d₀ ^ 2 - η ^ 2 := by nlinarith [sq_pos_of_ne_zero hd₀]
      nlinarith [sq_pos_of_pos hη_pos]
    have hprod_neg :
        (-(-η) * (d₀ + -η) * Real.sin θx) * (-η * (d₀ + η) * Real.sin θx) < 0 := by
      have hid : (-(-η) * (d₀ + -η) * Real.sin θx) * (-η * (d₀ + η) * Real.sin θx) =
          ((-η * (d₀ + -η)) * (η * (d₀ + η))) * (Real.sin θx) ^ 2 := by ring
      rw [hid]
      exact mul_neg_of_neg_of_pos h_op (sq_pos_of_ne_zero hsx)
    rcases mul_neg_iff.mp hprod_neg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨h1, h2⟩
    · left; exact ⟨h1, h2⟩

private lemma p53_E_rem_bound {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    (hE : (permPairIdx4 (permChainFour k) 0 = α ∧ permPairIdx4 (permChainFour k) 2 = β) ∨
      (permPairIdx4 (permChainFour k) 0 = β ∧ permPairIdx4 (permChainFour k) 2 = α))
    {t₁ t₂ K : ℝ} {a b c : ℝ → ℝ}
    (hbnd : ∀ t ∈ Set.Icc t₁ t₂, |a t| ≤ K ∧ |b t| ≤ K ∧ |c t| ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R t : ℝ), 1 ≤ R → t ∈ Set.Icc t₁ t₂ →
      ‖(((b t - a t) * (b t - c t) : ℝ) : ℂ) *
          (permInv4 (permChainFour k) (p53_oppRadW θ α β R) 1) +
        ((a t * (b t - c t) : ℝ) : ℂ) *
          (permInv4 (permChainFour k) (p53_oppRadW θ α β R) 3) +
        ((c t * (b t - a t) : ℝ) : ℂ) *
          (permInv4 (permChainFour k) (p53_oppRadW θ α β R) 4) +
        ((a t * c t : ℝ) : ℂ) *
          (permInv4 (permChainFour k) (p53_oppRadW θ α β R) 5)‖ ≤ M := by
  refine ⟨9 * K ^ 2, by positivity, fun R t _ ht => ?_⟩
  let WR := permInv4 (permChainFour k) (p53_oppRadW θ α β R)
  have h1 : ‖WR 1‖ = 1 := p53_oppRadW_other_norm hE (by decide) (by decide) R
  have h3 : ‖WR 3‖ = 1 := p53_oppRadW_other_norm hE (by decide) (by decide) R
  have h4 : ‖WR 4‖ = 1 := p53_oppRadW_other_norm hE (by decide) (by decide) R
  have h5 : ‖WR 5‖ = 1 := p53_oppRadW_other_norm hE (by decide) (by decide) R
  obtain ⟨ha, hb, hc⟩ := hbnd t ht
  have hba : |b t - a t| ≤ 2 * K := (abs_sub (b t) (a t)).trans (by linarith)
  have hbc : |b t - c t| ≤ 2 * K := (abs_sub (b t) (c t)).trans (by linarith)
  have ht1 : ‖(((b t - a t) * (b t - c t) : ℝ) : ℂ) * WR 1‖ ≤ 4 * K ^ 2 := by
    rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (b t - a t), abs_nonneg (b t - c t)]
  have ht3 : ‖((a t * (b t - c t) : ℝ) : ℂ) * WR 3‖ ≤ 2 * K ^ 2 := by
    rw [norm_mul, h3, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (a t), abs_nonneg (b t - c t)]
  have ht4 : ‖((c t * (b t - a t) : ℝ) : ℂ) * WR 4‖ ≤ 2 * K ^ 2 := by
    rw [norm_mul, h4, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (c t), abs_nonneg (b t - a t)]
  have ht5 : ‖((a t * c t : ℝ) : ℂ) * WR 5‖ ≤ K ^ 2 := by
    rw [norm_mul, h5, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (a t), abs_nonneg (c t)]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) ht5).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) ht4) le_rfl).trans ?_
  linarith

private lemma p53_D_rem_bound {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    (hD : (permPairIdx4 (permChainFour k) 3 = α ∧ permPairIdx4 (permChainFour k) 4 = β) ∨
      (permPairIdx4 (permChainFour k) 3 = β ∧ permPairIdx4 (permChainFour k) 4 = α))
    {t₁ t₂ K : ℝ} {a b c : ℝ → ℝ}
    (hbnd : ∀ t ∈ Set.Icc t₁ t₂, |a t| ≤ K ∧ |b t| ≤ K ∧ |c t| ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R t : ℝ), 1 ≤ R → t ∈ Set.Icc t₁ t₂ →
      ‖((a t * (a t - b t) : ℝ) : ℂ) *
          (permInv4 (permChainFour k) (p53_oppRadW θ α β R) 0) +
        (((b t - a t) * (b t - c t) : ℝ) : ℂ) *
          (permInv4 (permChainFour k) (p53_oppRadW θ α β R) 1) +
        ((c t * (c t - b t) : ℝ) : ℂ) *
          (permInv4 (permChainFour k) (p53_oppRadW θ α β R) 2) +
        ((a t * c t : ℝ) : ℂ) *
          (permInv4 (permChainFour k) (p53_oppRadW θ α β R) 5)‖ ≤ M := by
  refine ⟨9 * K ^ 2, by positivity, fun R t _ ht => ?_⟩
  let WR := permInv4 (permChainFour k) (p53_oppRadW θ α β R)
  have h0 : ‖WR 0‖ = 1 := p53_oppRadW_other_norm hD (by decide) (by decide) R
  have h1 : ‖WR 1‖ = 1 := p53_oppRadW_other_norm hD (by decide) (by decide) R
  have h2 : ‖WR 2‖ = 1 := p53_oppRadW_other_norm hD (by decide) (by decide) R
  have h5 : ‖WR 5‖ = 1 := p53_oppRadW_other_norm hD (by decide) (by decide) R
  obtain ⟨ha, hb, hc⟩ := hbnd t ht
  have hab : |a t - b t| ≤ 2 * K := (abs_sub (a t) (b t)).trans (by linarith)
  have hba : |b t - a t| ≤ 2 * K := (abs_sub (b t) (a t)).trans (by linarith)
  have hbc : |b t - c t| ≤ 2 * K := (abs_sub (b t) (c t)).trans (by linarith)
  have hcb : |c t - b t| ≤ 2 * K := (abs_sub (c t) (b t)).trans (by linarith)
  have ht0 : ‖((a t * (a t - b t) : ℝ) : ℂ) * WR 0‖ ≤ 2 * K ^ 2 := by
    rw [norm_mul, h0, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (a t), abs_nonneg (a t - b t)]
  have ht1 : ‖(((b t - a t) * (b t - c t) : ℝ) : ℂ) * WR 1‖ ≤ 4 * K ^ 2 := by
    rw [norm_mul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (b t - a t), abs_nonneg (b t - c t)]
  have ht2 : ‖((c t * (c t - b t) : ℝ) : ℂ) * WR 2‖ ≤ 2 * K ^ 2 := by
    rw [norm_mul, h2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (c t), abs_nonneg (c t - b t)]
  have ht5 : ‖((a t * c t : ℝ) : ℂ) * WR 5‖ ≤ K ^ 2 := by
    rw [norm_mul, h5, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (a t), abs_nonneg (c t)]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) ht5).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) ht2) le_rfl).trans ?_
  linarith [ht0, ht1]

private lemma p53_break_E_shift_a {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    (hE : (permPairIdx4 (permChainFour k) 0 = α ∧ permPairIdx4 (permChainFour k) 2 = β) ∨
      (permPairIdx4 (permChainFour k) 0 = β ∧ permPairIdx4 (permChainFour k) 2 = α))
    (hs0 : Real.sin (θ (permPairIdx4 (permChainFour k) 0)) ≠ 0)
    (hsd : Real.sin (θ (permPairIdx4 (permChainFour k) 0) -
      θ (permPairIdx4 (permChainFour k) 2)) ≠ 0)
    {κ a₀ b₀ c₀ : ℝ} (hκ : 0 < κ) (ha₀ : 0 < a₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 < c₀)
    (hd₀ : 2 * a₀ - b₀ ≠ 0)
    (h1 : a₀ * (a₀ - b₀) = κ * (Real.sin (θ (permPairIdx4 (permChainFour k) 2)) /
      Real.sin (θ (permPairIdx4 (permChainFour k) 0) -
        θ (permPairIdx4 (permChainFour k) 2))))
    (h2 : c₀ * (c₀ - b₀) = κ * (-Real.sin (θ (permPairIdx4 (permChainFour k) 0)) /
      Real.sin (θ (permPairIdx4 (permChainFour k) 0) -
        θ (permPairIdx4 (permChainFour k) 2)))) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      permInv4 (permChainFour k) (p53_oppRadW θ α β R) ∉ quadFormDomain4 := by
  let u := permPairIdx4 (permChainFour k) 0
  let v := permPairIdx4 (permChainFour k) 2
  have h0_ab : u = α ∨ u = β := by
    rcases hE with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have h2_ab : v = α ∨ v = β := by
    rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
  obtain ⟨η, hη_pos, hη_a₀, hre, him⟩ := p53_quad_shift_L_params ha₀ hκ hd₀ hs0
  have ha_pos : ∀ t ∈ Set.Icc (-η) η, 0 < a₀ + t := fun t ht => by
    linarith [ht.1, hη_a₀, ha₀]
  have hL_id : ∀ t : ℝ, (((a₀ + t) * ((a₀ + t) - b₀) : ℝ) : ℂ) * p53_eAngle (θ u) +
        ((c₀ * (c₀ - b₀) : ℝ) : ℂ) * p53_eAngle (θ v) =
      (κ : ℂ) + ((t * ((2 * a₀ - b₀) + t) : ℝ) : ℂ) * p53_eAngle (θ u) := by
    intro t
    have h_targ := p53_eAngle_target_one hsd
    have h_scaled : (κ : ℂ) * (((Real.sin (θ v) / Real.sin (θ u - θ v) : ℝ) : ℂ) *
          p53_eAngle (θ u) + ((-Real.sin (θ u) / Real.sin (θ u - θ v) : ℝ) : ℂ) *
          p53_eAngle (θ v)) = (κ : ℂ) := by
      rw [h_targ, mul_one]
    have heq1 : ((a₀ + t) * ((a₀ + t) - b₀) : ℝ) =
        a₀ * (a₀ - b₀) + t * ((2 * a₀ - b₀) + t) := by ring
    have h1c : ((a₀ * (a₀ - b₀) : ℝ) : ℂ) =
        (κ : ℂ) * ((Real.sin (θ v) / Real.sin (θ u - θ v) : ℝ) : ℂ) := by
      rw [h1, Complex.ofReal_mul]
    have h2c : ((c₀ * (c₀ - b₀) : ℝ) : ℂ) =
        (κ : ℂ) * ((-Real.sin (θ u) / Real.sin (θ u - θ v) : ℝ) : ℂ) := by
      rw [h2, Complex.ofReal_mul]
    rw [heq1, Complex.ofReal_add, h1c, h2c]
    linear_combination h_scaled
  refine p53_break_of_two_coeff_curve h0_ab h2_ab (neg_lt_self hη_pos)
    (a := fun t => a₀ + t) (b := fun _ => b₀) (c := fun _ => c₀)
    (continuousOn_const.add continuousOn_id) continuousOn_const continuousOn_const
    (fun t ht => ⟨(ha_pos t ht).le, hb₀, hc₀.le, by linarith [ha_pos t ht]⟩)
    (coeff := (fun a b _ => a * (a - b), fun _ b c => c * (c - b)))
    (rem := fun W t =>
      (((b₀ - (a₀ + t)) * (b₀ - c₀) : ℝ) : ℂ) * W 1 +
        (((a₀ + t) * (b₀ - c₀) : ℝ) : ℂ) * W 3 +
        ((c₀ * (b₀ - (a₀ + t)) : ℝ) : ℂ) * W 4 +
        (((a₀ + t) * c₀ : ℝ) : ℂ) * W 5)
    (fun W t => by rw [gramQuadForm4_coeffs]; push_cast; ring)
    (p53_E_rem_bound hE (a := fun t => a₀ + t) (b := fun _ => b₀) (c := fun _ => c₀)
      (K := (a₀ + η) + b₀ + c₀) fun t ht =>
      ⟨abs_le.mpr ⟨by linarith [ha_pos t ht], by linarith [ht.2]⟩,
       abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    ⟨κ / 2, by positivity, fun t ht => by
      dsimp only
      rw [hL_id t]
      exact hre t ht⟩ ?_
  dsimp only
  rw [hL_id (-η), hL_id η]
  exact him

private lemma p53_break_E_shift_c {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    (hE : (permPairIdx4 (permChainFour k) 0 = α ∧ permPairIdx4 (permChainFour k) 2 = β) ∨
      (permPairIdx4 (permChainFour k) 0 = β ∧ permPairIdx4 (permChainFour k) 2 = α))
    (hs2 : Real.sin (θ (permPairIdx4 (permChainFour k) 2)) ≠ 0)
    (hsd : Real.sin (θ (permPairIdx4 (permChainFour k) 0) -
      θ (permPairIdx4 (permChainFour k) 2)) ≠ 0)
    {κ a₀ b₀ c₀ : ℝ} (hκ : 0 < κ) (ha₀ : 0 < a₀) (hb₀ : 0 ≤ b₀) (hc₀ : 0 < c₀)
    (hd₀ : 2 * c₀ - b₀ ≠ 0)
    (h1 : a₀ * (a₀ - b₀) = κ * (Real.sin (θ (permPairIdx4 (permChainFour k) 2)) /
      Real.sin (θ (permPairIdx4 (permChainFour k) 0) -
        θ (permPairIdx4 (permChainFour k) 2))))
    (h2 : c₀ * (c₀ - b₀) = κ * (-Real.sin (θ (permPairIdx4 (permChainFour k) 0)) /
      Real.sin (θ (permPairIdx4 (permChainFour k) 0) -
        θ (permPairIdx4 (permChainFour k) 2)))) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      permInv4 (permChainFour k) (p53_oppRadW θ α β R) ∉ quadFormDomain4 := by
  let u := permPairIdx4 (permChainFour k) 0
  let v := permPairIdx4 (permChainFour k) 2
  have h0_ab : u = α ∨ u = β := by
    rcases hE with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have h2_ab : v = α ∨ v = β := by
    rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
  obtain ⟨η, hη_pos, hη_c₀, hre, him⟩ := p53_quad_shift_L_params hc₀ hκ hd₀ hs2
  have hc_pos : ∀ t ∈ Set.Icc (-η) η, 0 < c₀ + t := fun t ht => by
    linarith [ht.1, hη_c₀, hc₀]
  have hL_id : ∀ t : ℝ, ((a₀ * (a₀ - b₀) : ℝ) : ℂ) * p53_eAngle (θ u) +
        (((c₀ + t) * ((c₀ + t) - b₀) : ℝ) : ℂ) * p53_eAngle (θ v) =
      (κ : ℂ) + ((t * ((2 * c₀ - b₀) + t) : ℝ) : ℂ) * p53_eAngle (θ v) := by
    intro t
    have h_targ := p53_eAngle_target_one hsd
    have h_scaled : (κ : ℂ) * (((Real.sin (θ v) / Real.sin (θ u - θ v) : ℝ) : ℂ) *
          p53_eAngle (θ u) + ((-Real.sin (θ u) / Real.sin (θ u - θ v) : ℝ) : ℂ) *
          p53_eAngle (θ v)) = (κ : ℂ) := by
      rw [h_targ, mul_one]
    have heq2 : ((c₀ + t) * ((c₀ + t) - b₀) : ℝ) =
        c₀ * (c₀ - b₀) + t * ((2 * c₀ - b₀) + t) := by ring
    have h1c : ((a₀ * (a₀ - b₀) : ℝ) : ℂ) =
        (κ : ℂ) * ((Real.sin (θ v) / Real.sin (θ u - θ v) : ℝ) : ℂ) := by
      rw [h1, Complex.ofReal_mul]
    have h2c : ((c₀ * (c₀ - b₀) : ℝ) : ℂ) =
        (κ : ℂ) * ((-Real.sin (θ u) / Real.sin (θ u - θ v) : ℝ) : ℂ) := by
      rw [h2, Complex.ofReal_mul]
    rw [heq2, Complex.ofReal_add, h1c, h2c]
    linear_combination h_scaled
  refine p53_break_of_two_coeff_curve h0_ab h2_ab (neg_lt_self hη_pos)
    (a := fun _ => a₀) (b := fun _ => b₀) (c := fun t => c₀ + t)
    continuousOn_const continuousOn_const (continuousOn_const.add continuousOn_id)
    (fun t ht => ⟨ha₀.le, hb₀, (hc_pos t ht).le, by linarith [hc_pos t ht]⟩)
    (coeff := (fun a b _ => a * (a - b), fun _ b c => c * (c - b)))
    (rem := fun W t =>
      (((b₀ - a₀) * (b₀ - (c₀ + t)) : ℝ) : ℂ) * W 1 +
        ((a₀ * (b₀ - (c₀ + t)) : ℝ) : ℂ) * W 3 +
        (((c₀ + t) * (b₀ - a₀) : ℝ) : ℂ) * W 4 +
        ((a₀ * (c₀ + t) : ℝ) : ℂ) * W 5)
    (fun W t => by rw [gramQuadForm4_coeffs]; push_cast; ring)
    (p53_E_rem_bound hE (a := fun _ => a₀) (b := fun _ => b₀) (c := fun t => c₀ + t)
      (K := a₀ + b₀ + (c₀ + η)) fun t ht =>
      ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
       abs_le.mpr ⟨by linarith [hc_pos t ht], by linarith [ht.2]⟩⟩)
    ⟨κ / 2, by positivity, fun t ht => by
      dsimp only
      rw [hL_id t]
      exact hre t ht⟩ ?_
  dsimp only
  rw [hL_id (-η), hL_id η]
  exact him

private lemma p53_break_E {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    (hE : (permPairIdx4 (permChainFour k) 0 = α ∧ permPairIdx4 (permChainFour k) 2 = β) ∨
      (permPairIdx4 (permChainFour k) 0 = β ∧ permPairIdx4 (permChainFour k) 2 = α))
    (hs0 : Real.sin (θ (permPairIdx4 (permChainFour k) 0)) ≠ 0)
    (hs2 : Real.sin (θ (permPairIdx4 (permChainFour k) 2)) ≠ 0)
    (hsd : Real.sin (θ (permPairIdx4 (permChainFour k) 0) -
      θ (permPairIdx4 (permChainFour k) 2)) ≠ 0) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      permInv4 (permChainFour k) (p53_oppRadW θ α β R) ∉ quadFormDomain4 := by
  let u := permPairIdx4 (permChainFour k) 0
  let v := permPairIdx4 (permChainFour k) 2
  let p := Real.sin (θ v) / Real.sin (θ u - θ v)
  let q := -Real.sin (θ u) / Real.sin (θ u - θ v)
  have hp_ne : p ≠ 0 := div_ne_zero hs2 hsd
  have hq_ne : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs0) hsd
  rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos <;>
    rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
  · let m := max (-p) (-q)
    have hm_pos : 0 < m := lt_max_of_lt_left (neg_pos.mpr hp_neg)
    let κ : ℝ := (3 / 16) / m
    have hκ_pos : 0 < κ := div_pos (by norm_num) hm_pos
    let p' : ℝ := -(κ * p)
    let q' : ℝ := -(κ * q)
    have hp'_pos : 0 < p' := by dsimp [p']; nlinarith
    have hq'_pos : 0 < q' := by dsimp [q']; nlinarith
    have hp'_le : p' ≤ 3 / 16 := by
      dsimp [p', κ, m]
      have hm_ge : -p ≤ m := le_max_left _ _
      have : (-p) / m ≤ 1 := (div_le_one hm_pos).mpr hm_ge
      calc -((3 / 16) / m * p) = (3 / 16) * ((-p) / m) := by ring
        _ ≤ (3 / 16) * 1 := by linarith
        _ = 3 / 16 := by norm_num
    have hq'_le : q' ≤ 3 / 16 := by
      dsimp [q', κ, m]
      have hm_ge : -q ≤ m := le_max_right _ _
      have : (-q) / m ≤ 1 := (div_le_one hm_pos).mpr hm_ge
      calc -((3 / 16) / m * q) = (3 / 16) * ((-q) / m) := by ring
        _ ≤ (3 / 16) * 1 := by linarith
        _ = 3 / 16 := by norm_num
    let sp : ℝ := Real.sqrt (1 - 4 * p')
    let sq' : ℝ := Real.sqrt (1 - 4 * q')
    have hsp_pos : 0 < sp := Real.sqrt_pos.mpr (by linarith)
    have hsq'_pos : 0 < sq' := Real.sqrt_pos.mpr (by linarith)
    have hsp_lt1 : sp < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hsq'_lt1 : sq' < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    let a₀ : ℝ := (1 - sp) / 2
    let c₀ : ℝ := (1 - sq') / 2
    have ha₀_pos : 0 < a₀ := by dsimp [a₀]; linarith
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
    have hd₀ : 2 * a₀ - 1 ≠ 0 := by dsimp [a₀]; linarith [hsp_pos]
    have h1 : a₀ * (a₀ - 1) = κ * p := by
      have hs : sp ^ 2 = 1 - 4 * p' := Real.sq_sqrt (by linarith)
      have heq : a₀ * (a₀ - 1) = -(1 - sp ^ 2) / 4 := by dsimp [a₀]; ring
      rw [heq, hs]
      dsimp [p']
      ring
    have h2 : c₀ * (c₀ - 1) = κ * q := by
      have hs : sq' ^ 2 = 1 - 4 * q' := Real.sq_sqrt (by linarith)
      have heq : c₀ * (c₀ - 1) = -(1 - sq' ^ 2) / 4 := by dsimp [c₀]; ring
      rw [heq, hs]
      dsimp [q']
      ring
    exact p53_break_E_shift_a hE hs0 hsd hκ_pos ha₀_pos zero_le_one hc₀_pos hd₀ h1 h2
  · let κ : ℝ := 1 / (-4 * p)
    have hκ_pos : 0 < κ := div_pos one_pos (by linarith)
    let q' : ℝ := κ * q
    have hq'_pos : 0 < q' := mul_pos hκ_pos hq_pos
    let sq' : ℝ := Real.sqrt (1 + 4 * q')
    have hsq'_gt1 : 1 < sq' := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    let c₀ : ℝ := (1 + sq') / 2
    have h1 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) = κ * p := by
      dsimp [κ]
      field_simp [hp_neg.ne]
      ring
    have h2 : c₀ * (c₀ - 1) = κ * q := by
      have hs : sq' ^ 2 = 1 + 4 * q' := Real.sq_sqrt (by linarith)
      have heq : c₀ * (c₀ - 1) = (sq' ^ 2 - 1) / 4 := by dsimp [c₀]; ring
      rw [heq, hs]
      dsimp [q']
      ring
    exact p53_break_E_shift_c hE hs2 hsd hκ_pos (by norm_num) zero_le_one (by dsimp [c₀]; linarith)
      (by dsimp [c₀]; linarith) h1 h2
  · let κ : ℝ := 1 / (-4 * q)
    have hκ_pos : 0 < κ := div_pos one_pos (by linarith)
    let p' : ℝ := κ * p
    have hp'_pos : 0 < p' := mul_pos hκ_pos hp_pos
    let sp : ℝ := Real.sqrt (1 + 4 * p')
    have hsp_gt1 : 1 < sp := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    let a₀ : ℝ := (1 + sp) / 2
    have h1 : a₀ * (a₀ - 1) = κ * p := by
      have hs : sp ^ 2 = 1 + 4 * p' := Real.sq_sqrt (by linarith)
      have heq : a₀ * (a₀ - 1) = (sp ^ 2 - 1) / 4 := by dsimp [a₀]; ring
      rw [heq, hs]
      dsimp [p']
      ring
    have h2 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) = κ * q := by
      dsimp [κ]
      field_simp [hq_neg.ne]
      ring
    exact p53_break_E_shift_a hE hs0 hsd hκ_pos (by dsimp [a₀]; linarith) zero_le_one
      (by norm_num) (by dsimp [a₀]; linarith) h1 h2
  · let a₀ : ℝ := Real.sqrt p
    let c₀ : ℝ := Real.sqrt q
    have ha₀_pos : 0 < a₀ := Real.sqrt_pos.mpr hp_pos
    have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr hq_pos
    have h1 : a₀ * (a₀ - 0) = 1 * p := by
      rw [sub_zero, ← sq, Real.sq_sqrt hp_pos.le, one_mul]
    have h2 : c₀ * (c₀ - 0) = 1 * q := by
      rw [sub_zero, ← sq, Real.sq_sqrt hq_pos.le, one_mul]
    exact p53_break_E_shift_a hE hs0 hsd one_pos ha₀_pos le_rfl hc₀_pos
      (by linarith) h1 h2

private lemma p53_break_D_at_b1 {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    (hD : (permPairIdx4 (permChainFour k) 3 = α ∧ permPairIdx4 (permChainFour k) 4 = β) ∨
      (permPairIdx4 (permChainFour k) 3 = β ∧ permPairIdx4 (permChainFour k) 4 = α))
    (hs3 : Real.sin (θ (permPairIdx4 (permChainFour k) 3)) ≠ 0)
    (hsd : Real.sin (θ (permPairIdx4 (permChainFour k) 3) -
      θ (permPairIdx4 (permChainFour k) 4)) ≠ 0)
    {a₀ c₀ : ℝ} (ha₀ : 1 < a₀) (hc₀ : 0 < c₀)
    (h1 : a₀ * (1 - c₀) = Real.sin (θ (permPairIdx4 (permChainFour k) 4)) /
      Real.sin (θ (permPairIdx4 (permChainFour k) 3) -
        θ (permPairIdx4 (permChainFour k) 4)))
    (h2 : c₀ * (1 - a₀) = -Real.sin (θ (permPairIdx4 (permChainFour k) 3)) /
      Real.sin (θ (permPairIdx4 (permChainFour k) 3) -
        θ (permPairIdx4 (permChainFour k) 4))) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      permInv4 (permChainFour k) (p53_oppRadW θ α β R) ∉ quadFormDomain4 := by
  let u := permPairIdx4 (permChainFour k) 3
  let v := permPairIdx4 (permChainFour k) 4
  have h3_ab : u = α ∨ u = β := by
    rcases hD with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have h4_ab : v = α ∨ v = β := by
    rcases hD with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
  let V₁ : ℂ := ((1 - c₀ : ℝ) : ℂ) * p53_eAngle (θ u) + ((-c₀ : ℝ) : ℂ) * p53_eAngle (θ v)
  let V₂ : ℂ := ((-a₀ : ℝ) : ℂ) * p53_eAngle (θ u) + ((1 - a₀ : ℝ) : ℂ) * p53_eAngle (θ v)
  have hV1_im : V₁.im = (c₀ - 1) * Real.sin (θ u) + c₀ * Real.sin (θ v) := by
    simp only [V₁, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, p53_eAngle_im]
    ring
  have hV2_im : V₂.im = a₀ * Real.sin (θ u) + (a₀ - 1) * Real.sin (θ v) := by
    simp only [V₂, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, p53_eAngle_im]
    ring
  have h_not_both : V₁.im ≠ 0 ∨ V₂.im ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hdet : (a₀ - 1) * V₁.im - c₀ * V₂.im = -(a₀ + c₀ - 1) * Real.sin (θ u) := by
      rw [hV1_im, hV2_im]; ring
    rw [hboth.1, hboth.2, mul_zero, mul_zero, sub_zero] at hdet
    have hpos : 0 < a₀ + c₀ - 1 := by linarith
    rcases mul_eq_zero.mp hdet.symm with h0 | h0
    · linarith
    · exact hs3 h0
  have hL_base : ((a₀ * (1 - c₀) : ℝ) : ℂ) * p53_eAngle (θ u) +
      ((c₀ * (1 - a₀) : ℝ) : ℂ) * p53_eAngle (θ v) = 1 := by
    rw [h1, h2]
    exact p53_eAngle_target_one hsd
  rcases h_not_both with hV1_ne | hV2_ne
  · let η : ℝ := min (1 / 2) (1 / (2 * (‖V₁‖ + 1)))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_v : η * ‖V₁‖ ≤ 1 / 2 := by
      have h1' : η ≤ 1 / (2 * (‖V₁‖ + 1)) := min_le_right _ _
      have h2' : η * (2 * (‖V₁‖ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1'
      nlinarith [norm_nonneg V₁, hη_pos]
    have ha_pos : ∀ t ∈ Set.Icc (-η) η, 0 < a₀ + t := fun t ht => by
      linarith [ht.1, min_le_left (1 / 2 : ℝ) (1 / (2 * (‖V₁‖ + 1))), ha₀]
    have hL_id : ∀ t : ℝ, (((a₀ + t) * (1 - c₀) : ℝ) : ℂ) * p53_eAngle (θ u) +
          ((c₀ * (1 - (a₀ + t)) : ℝ) : ℂ) * p53_eAngle (θ v) = 1 + (t : ℂ) * V₁ := by
      intro t; dsimp [V₁]; rw [← hL_base]; push_cast; ring
    refine p53_break_of_two_coeff_curve h3_ab h4_ab (neg_lt_self hη_pos)
      (a := fun t => a₀ + t) (b := fun _ => 1) (c := fun _ => c₀)
      (continuousOn_const.add continuousOn_id) continuousOn_const continuousOn_const
      (fun t ht => ⟨(ha_pos t ht).le, zero_le_one, hc₀.le, by linarith [ha_pos t ht]⟩)
      (coeff := (fun a b c => a * (b - c), fun a b c => c * (b - a)))
      (rem := fun W t =>
        (((a₀ + t) * ((a₀ + t) - 1) : ℝ) : ℂ) * W 0 +
          (((1 - (a₀ + t)) * (1 - c₀) : ℝ) : ℂ) * W 1 +
          ((c₀ * (c₀ - 1) : ℝ) : ℂ) * W 2 +
          (((a₀ + t) * c₀ : ℝ) : ℂ) * W 5)
      (fun W t => by rw [gramQuadForm4_coeffs]; push_cast; ring)
      (p53_D_rem_bound hD (a := fun t => a₀ + t) (b := fun _ => 1) (c := fun _ => c₀)
        (K := (a₀ + η) + 1 + c₀) fun t ht =>
        ⟨abs_le.mpr ⟨by linarith [ha_pos t ht], by linarith [ht.2]⟩,
         abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      ⟨1 / 2, by norm_num, fun t ht => ?_⟩ ?_
    · dsimp only
      rw [hL_id t, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have ht_abs : |t| ≤ η := abs_le.mpr ⟨ht.1, ht.2⟩
      have hre_le : |t * V₁.re| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |t| * |V₁.re| ≤ η * ‖V₁‖ :=
              mul_le_mul ht_abs (Complex.abs_re_le_norm V₁) (abs_nonneg _) hη_pos.le
          _ ≤ 1 / 2 := hη_v
      linarith [(abs_le.mp hre_le).1]
    · dsimp only
      rw [hL_id (-η), hL_id η]
      have him_eq : ∀ t : ℝ, (1 + (t : ℂ) * V₁).im = t * V₁.im := fun t => by
        rw [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
      rw [him_eq (-η), him_eq η]
      rcases lt_or_gt_of_ne hV1_ne with hn | hp
      · right; exact ⟨by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith⟩
  · let η : ℝ := min (c₀ / 2) (1 / (2 * (‖V₂‖ + 1)))
    have hη_pos : 0 < η := lt_min (half_pos hc₀) (by positivity)
    have hη_v : η * ‖V₂‖ ≤ 1 / 2 := by
      have h1' : η ≤ 1 / (2 * (‖V₂‖ + 1)) := min_le_right _ _
      have h2' : η * (2 * (‖V₂‖ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1'
      nlinarith [norm_nonneg V₂, hη_pos]
    have hc_pos : ∀ t ∈ Set.Icc (-η) η, 0 < c₀ + t := fun t ht => by
      linarith [ht.1, min_le_left (c₀ / 2) (1 / (2 * (‖V₂‖ + 1)))]
    have hL_id : ∀ t : ℝ, ((a₀ * (1 - (c₀ + t)) : ℝ) : ℂ) * p53_eAngle (θ u) +
          (((c₀ + t) * (1 - a₀) : ℝ) : ℂ) * p53_eAngle (θ v) = 1 + (t : ℂ) * V₂ := by
      intro t; dsimp [V₂]; rw [← hL_base]; push_cast; ring
    refine p53_break_of_two_coeff_curve h3_ab h4_ab (neg_lt_self hη_pos)
      (a := fun _ => a₀) (b := fun _ => 1) (c := fun t => c₀ + t)
      continuousOn_const continuousOn_const (continuousOn_const.add continuousOn_id)
      (fun t ht => ⟨by linarith, zero_le_one, (hc_pos t ht).le, by linarith [hc_pos t ht]⟩)
      (coeff := (fun a b c => a * (b - c), fun a b c => c * (b - a)))
      (rem := fun W t =>
        ((a₀ * (a₀ - 1) : ℝ) : ℂ) * W 0 +
          (((1 - a₀) * (1 - (c₀ + t)) : ℝ) : ℂ) * W 1 +
          (((c₀ + t) * ((c₀ + t) - 1) : ℝ) : ℂ) * W 2 +
          ((a₀ * (c₀ + t) : ℝ) : ℂ) * W 5)
      (fun W t => by rw [gramQuadForm4_coeffs]; push_cast; ring)
      (p53_D_rem_bound hD (a := fun _ => a₀) (b := fun _ => 1) (c := fun t => c₀ + t)
        (K := a₀ + 1 + (c₀ + η)) fun t ht =>
        ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
         abs_le.mpr ⟨by linarith [hc_pos t ht], by linarith [ht.2]⟩⟩)
      ⟨1 / 2, by norm_num, fun t ht => ?_⟩ ?_
    · dsimp only
      rw [hL_id t, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have ht_abs : |t| ≤ η := abs_le.mpr ⟨ht.1, ht.2⟩
      have hre_le : |t * V₂.re| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |t| * |V₂.re| ≤ η * ‖V₂‖ :=
              mul_le_mul ht_abs (Complex.abs_re_le_norm V₂) (abs_nonneg _) hη_pos.le
          _ ≤ 1 / 2 := hη_v
      linarith [(abs_le.mp hre_le).1]
    · dsimp only
      rw [hL_id (-η), hL_id η]
      have him_eq : ∀ t : ℝ, (1 + (t : ℂ) * V₂).im = t * V₂.im := fun t => by
        rw [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
      rw [him_eq (-η), him_eq η]
      rcases lt_or_gt_of_ne hV2_ne with hn | hp
      · right; exact ⟨by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith⟩

private lemma p53_break_D_at_b1_swap {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    (hD : (permPairIdx4 (permChainFour k) 3 = α ∧ permPairIdx4 (permChainFour k) 4 = β) ∨
      (permPairIdx4 (permChainFour k) 3 = β ∧ permPairIdx4 (permChainFour k) 4 = α))
    (hs4 : Real.sin (θ (permPairIdx4 (permChainFour k) 4)) ≠ 0)
    (hsd : Real.sin (θ (permPairIdx4 (permChainFour k) 3) -
      θ (permPairIdx4 (permChainFour k) 4)) ≠ 0)
    {a₀ c₀ : ℝ} (ha₀ : 0 < a₀) (hc₀ : 1 < c₀)
    (h1 : a₀ * (1 - c₀) = Real.sin (θ (permPairIdx4 (permChainFour k) 4)) /
      Real.sin (θ (permPairIdx4 (permChainFour k) 3) -
        θ (permPairIdx4 (permChainFour k) 4)))
    (h2 : c₀ * (1 - a₀) = -Real.sin (θ (permPairIdx4 (permChainFour k) 3)) /
      Real.sin (θ (permPairIdx4 (permChainFour k) 3) -
        θ (permPairIdx4 (permChainFour k) 4))) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      permInv4 (permChainFour k) (p53_oppRadW θ α β R) ∉ quadFormDomain4 := by
  let u := permPairIdx4 (permChainFour k) 3
  let v := permPairIdx4 (permChainFour k) 4
  have h3_ab : u = α ∨ u = β := by
    rcases hD with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have h4_ab : v = α ∨ v = β := by
    rcases hD with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
  let V₁ : ℂ := ((1 - c₀ : ℝ) : ℂ) * p53_eAngle (θ u) + ((-c₀ : ℝ) : ℂ) * p53_eAngle (θ v)
  let V₂ : ℂ := ((-a₀ : ℝ) : ℂ) * p53_eAngle (θ u) + ((1 - a₀ : ℝ) : ℂ) * p53_eAngle (θ v)
  have hV1_im : V₁.im = (c₀ - 1) * Real.sin (θ u) + c₀ * Real.sin (θ v) := by
    simp only [V₁, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, p53_eAngle_im]
    ring
  have hV2_im : V₂.im = a₀ * Real.sin (θ u) + (a₀ - 1) * Real.sin (θ v) := by
    simp only [V₂, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, p53_eAngle_im]
    ring
  have h_not_both : V₁.im ≠ 0 ∨ V₂.im ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hdet : a₀ * V₁.im - (c₀ - 1) * V₂.im = (a₀ + c₀ - 1) * Real.sin (θ v) := by
      rw [hV1_im, hV2_im]; ring
    rw [hboth.1, hboth.2, mul_zero, mul_zero, sub_zero] at hdet
    have hpos : 0 < a₀ + c₀ - 1 := by linarith
    rcases mul_eq_zero.mp hdet.symm with h0 | h0
    · linarith
    · exact hs4 h0
  have hL_base : ((a₀ * (1 - c₀) : ℝ) : ℂ) * p53_eAngle (θ u) +
      ((c₀ * (1 - a₀) : ℝ) : ℂ) * p53_eAngle (θ v) = 1 := by
    rw [h1, h2]
    exact p53_eAngle_target_one hsd
  rcases h_not_both with hV1_ne | hV2_ne
  · let η : ℝ := min (a₀ / 2) (1 / (2 * (‖V₁‖ + 1)))
    have hη_pos : 0 < η := lt_min (half_pos ha₀) (by positivity)
    have hη_v : η * ‖V₁‖ ≤ 1 / 2 := by
      have h1' : η ≤ 1 / (2 * (‖V₁‖ + 1)) := min_le_right _ _
      have h2' : η * (2 * (‖V₁‖ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1'
      nlinarith [norm_nonneg V₁, hη_pos]
    have ha_pos : ∀ t ∈ Set.Icc (-η) η, 0 < a₀ + t := fun t ht => by
      linarith [ht.1, min_le_left (a₀ / 2) (1 / (2 * (‖V₁‖ + 1)))]
    have hL_id : ∀ t : ℝ, (((a₀ + t) * (1 - c₀) : ℝ) : ℂ) * p53_eAngle (θ u) +
          ((c₀ * (1 - (a₀ + t)) : ℝ) : ℂ) * p53_eAngle (θ v) = 1 + (t : ℂ) * V₁ := by
      intro t; dsimp [V₁]; rw [← hL_base]; push_cast; ring
    refine p53_break_of_two_coeff_curve h3_ab h4_ab (neg_lt_self hη_pos)
      (a := fun t => a₀ + t) (b := fun _ => 1) (c := fun _ => c₀)
      (continuousOn_const.add continuousOn_id) continuousOn_const continuousOn_const
      (fun t ht => ⟨(ha_pos t ht).le, zero_le_one, by linarith, by linarith [ha_pos t ht]⟩)
      (coeff := (fun a b c => a * (b - c), fun a b c => c * (b - a)))
      (rem := fun W t =>
        (((a₀ + t) * ((a₀ + t) - 1) : ℝ) : ℂ) * W 0 +
          (((1 - (a₀ + t)) * (1 - c₀) : ℝ) : ℂ) * W 1 +
          ((c₀ * (c₀ - 1) : ℝ) : ℂ) * W 2 +
          (((a₀ + t) * c₀ : ℝ) : ℂ) * W 5)
      (fun W t => by rw [gramQuadForm4_coeffs]; push_cast; ring)
      (p53_D_rem_bound hD (a := fun t => a₀ + t) (b := fun _ => 1) (c := fun _ => c₀)
        (K := (a₀ + η) + 1 + c₀) fun t ht =>
        ⟨abs_le.mpr ⟨by linarith [ha_pos t ht], by linarith [ht.2]⟩,
         abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      ⟨1 / 2, by norm_num, fun t ht => ?_⟩ ?_
    · dsimp only
      rw [hL_id t, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have ht_abs : |t| ≤ η := abs_le.mpr ⟨ht.1, ht.2⟩
      have hre_le : |t * V₁.re| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |t| * |V₁.re| ≤ η * ‖V₁‖ :=
              mul_le_mul ht_abs (Complex.abs_re_le_norm V₁) (abs_nonneg _) hη_pos.le
          _ ≤ 1 / 2 := hη_v
      linarith [(abs_le.mp hre_le).1]
    · dsimp only
      rw [hL_id (-η), hL_id η]
      have him_eq : ∀ t : ℝ, (1 + (t : ℂ) * V₁).im = t * V₁.im := fun t => by
        rw [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
      rw [him_eq (-η), him_eq η]
      rcases lt_or_gt_of_ne hV1_ne with hn | hp
      · right; exact ⟨by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith⟩
  · let η : ℝ := min (1 / 2) (1 / (2 * (‖V₂‖ + 1)))
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_v : η * ‖V₂‖ ≤ 1 / 2 := by
      have h1' : η ≤ 1 / (2 * (‖V₂‖ + 1)) := min_le_right _ _
      have h2' : η * (2 * (‖V₂‖ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1'
      nlinarith [norm_nonneg V₂, hη_pos]
    have hc_pos : ∀ t ∈ Set.Icc (-η) η, 0 < c₀ + t := fun t ht => by
      linarith [ht.1, min_le_left (1 / 2 : ℝ) (1 / (2 * (‖V₂‖ + 1))), hc₀]
    have hL_id : ∀ t : ℝ, ((a₀ * (1 - (c₀ + t)) : ℝ) : ℂ) * p53_eAngle (θ u) +
          (((c₀ + t) * (1 - a₀) : ℝ) : ℂ) * p53_eAngle (θ v) = 1 + (t : ℂ) * V₂ := by
      intro t; dsimp [V₂]; rw [← hL_base]; push_cast; ring
    refine p53_break_of_two_coeff_curve h3_ab h4_ab (neg_lt_self hη_pos)
      (a := fun _ => a₀) (b := fun _ => 1) (c := fun t => c₀ + t)
      continuousOn_const continuousOn_const (continuousOn_const.add continuousOn_id)
      (fun t ht => ⟨ha₀.le, zero_le_one, (hc_pos t ht).le, by linarith [hc_pos t ht]⟩)
      (coeff := (fun a b c => a * (b - c), fun a b c => c * (b - a)))
      (rem := fun W t =>
        ((a₀ * (a₀ - 1) : ℝ) : ℂ) * W 0 +
          (((1 - a₀) * (1 - (c₀ + t)) : ℝ) : ℂ) * W 1 +
          (((c₀ + t) * ((c₀ + t) - 1) : ℝ) : ℂ) * W 2 +
          ((a₀ * (c₀ + t) : ℝ) : ℂ) * W 5)
      (fun W t => by rw [gramQuadForm4_coeffs]; push_cast; ring)
      (p53_D_rem_bound hD (a := fun _ => a₀) (b := fun _ => 1) (c := fun t => c₀ + t)
        (K := a₀ + 1 + (c₀ + η)) fun t ht =>
        ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
         abs_le.mpr ⟨by linarith [hc_pos t ht], by linarith [ht.2]⟩⟩)
      ⟨1 / 2, by norm_num, fun t ht => ?_⟩ ?_
    · dsimp only
      rw [hL_id t, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have ht_abs : |t| ≤ η := abs_le.mpr ⟨ht.1, ht.2⟩
      have hre_le : |t * V₂.re| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |t| * |V₂.re| ≤ η * ‖V₂‖ :=
              mul_le_mul ht_abs (Complex.abs_re_le_norm V₂) (abs_nonneg _) hη_pos.le
          _ ≤ 1 / 2 := hη_v
      linarith [(abs_le.mp hre_le).1]
    · dsimp only
      rw [hL_id (-η), hL_id η]
      have him_eq : ∀ t : ℝ, (1 + (t : ℂ) * V₂).im = t * V₂.im := fun t => by
        rw [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
      rw [him_eq (-η), him_eq η]
      rcases lt_or_gt_of_ne hV2_ne with hn | hp
      · right; exact ⟨by nlinarith, by nlinarith⟩
      · left; exact ⟨by nlinarith, by nlinarith⟩

private lemma p53_break_D {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    (hD : (permPairIdx4 (permChainFour k) 3 = α ∧ permPairIdx4 (permChainFour k) 4 = β) ∨
      (permPairIdx4 (permChainFour k) 3 = β ∧ permPairIdx4 (permChainFour k) 4 = α))
    (hs3 : Real.sin (θ (permPairIdx4 (permChainFour k) 3)) ≠ 0)
    (hs4 : Real.sin (θ (permPairIdx4 (permChainFour k) 4)) ≠ 0)
    (hsd : Real.sin (θ (permPairIdx4 (permChainFour k) 3) -
      θ (permPairIdx4 (permChainFour k) 4)) ≠ 0) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      permInv4 (permChainFour k) (p53_oppRadW θ α β R) ∉ quadFormDomain4 := by
  let u := permPairIdx4 (permChainFour k) 3
  let v := permPairIdx4 (permChainFour k) 4
  have h3_ab : u = α ∨ u = β := by
    rcases hD with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
  have h4_ab : v = α ∨ v = β := by
    rcases hD with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inr h; exact Or.inl h]
  let p := Real.sin (θ v) / Real.sin (θ u - θ v)
  let q := -Real.sin (θ u) / Real.sin (θ u - θ v)
  have hp_ne : p ≠ 0 := div_ne_zero hs4 hsd
  have hq_ne : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hs3) hsd
  rcases lt_or_gt_of_ne hp_ne with hp_neg | hp_pos <;>
    rcases lt_or_gt_of_ne hq_ne with hq_neg | hq_pos
  · let P : ℝ := -p
    let Q : ℝ := -q
    have hP_pos : 0 < P := neg_pos.mpr hp_neg
    have hQ_pos : 0 < Q := neg_pos.mpr hq_neg
    rcases le_or_gt Q P with hQP | hPQ
    · let d : ℝ := P - Q
      let S : ℝ := d - 1
      let Δ : ℝ := S ^ 2 + 4 * P
      have hd_nn : 0 ≤ d := by linarith
      have hΔ_pos : 0 < Δ := by positivity
      let a₀ : ℝ := (-S + Real.sqrt Δ) / 2
      let c₀ : ℝ := a₀ + d
      have h2S : 0 < 2 + S := by dsimp [S]; linarith
      have hΔ_gt : (2 + S) ^ 2 < Δ := by dsimp [Δ, S, d]; nlinarith [hQ_pos]
      have hsqrt_gt : 2 + S < Real.sqrt Δ := (Real.lt_sqrt h2S.le).mpr hΔ_gt
      have ha₀_gt1 : 1 < a₀ := by dsimp [a₀]; linarith
      have hsq_Δ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
      have hqa : a₀ ^ 2 + S * a₀ - P = 0 := by
        have heq : a₀ ^ 2 + S * a₀ - P = (Real.sqrt Δ ^ 2 - Δ) / 4 := by
          dsimp [a₀, Δ]; ring
        rw [heq, hsq_Δ, sub_self, zero_div]
      have h1 : a₀ * (1 - c₀) = p := by
        have hid : a₀ * (1 - c₀) = -(a₀ ^ 2 + S * a₀ - P) - P := by dsimp [c₀, S]; ring
        rw [hid, hqa]; dsimp [P]; ring
      have h2 : c₀ * (1 - a₀) = q := by
        have hid : c₀ * (1 - a₀) = -(a₀ ^ 2 + S * a₀ - P) - (P - d) := by dsimp [c₀, S]; ring
        rw [hid, hqa]; dsimp [d, P, Q]; ring
      exact p53_break_D_at_b1 hD hs3 hsd ha₀_gt1 (by linarith) h1 h2
    · let d : ℝ := Q - P
      let S : ℝ := d - 1
      let Δ : ℝ := S ^ 2 + 4 * Q
      have hd_pos : 0 < d := by linarith
      have hΔ_pos : 0 < Δ := by positivity
      let c₀ : ℝ := (-S + Real.sqrt Δ) / 2
      let a₀ : ℝ := c₀ + d
      have h2S : 0 < 2 + S := by dsimp [S]; linarith
      have hΔ_gt : (2 + S) ^ 2 < Δ := by dsimp [Δ, S, d]; nlinarith [hP_pos]
      have hsqrt_gt : 2 + S < Real.sqrt Δ := (Real.lt_sqrt h2S.le).mpr hΔ_gt
      have hc₀_gt1 : 1 < c₀ := by dsimp [c₀]; linarith
      have hsq_Δ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
      have hqc : c₀ ^ 2 + S * c₀ - Q = 0 := by
        have heq : c₀ ^ 2 + S * c₀ - Q = (Real.sqrt Δ ^ 2 - Δ) / 4 := by
          dsimp [c₀, Δ]; ring
        rw [heq, hsq_Δ, sub_self, zero_div]
      have h1 : a₀ * (1 - c₀) = p := by
        have hid : a₀ * (1 - c₀) = -(c₀ ^ 2 + S * c₀ - Q) - (Q - d) := by dsimp [a₀, S]; ring
        rw [hid, hqc]; dsimp [d, P, Q]; ring
      have h2 : c₀ * (1 - a₀) = q := by
        have hid : c₀ * (1 - a₀) = -(c₀ ^ 2 + S * c₀ - Q) - Q := by dsimp [a₀, S]; ring
        rw [hid, hqc]; dsimp [Q]; ring
      exact p53_break_D_at_b1_swap hD hs4 hsd (by linarith) hc₀_gt1 h1 h2
  · let P : ℝ := -p
    have hP_pos : 0 < P := neg_pos.mpr hp_neg
    let S : ℝ := q + P - 1
    let Δ : ℝ := S ^ 2 + 4 * P
    have hΔ_pos : 0 < Δ := by positivity
    let a₀ : ℝ := (-S + Real.sqrt Δ) / 2
    have hΔ_gt_S2 : S ^ 2 < Δ := by dsimp [Δ]; linarith
    have hsqrt_gt_abs : |S| < Real.sqrt Δ :=
      Real.lt_sqrt_of_sq_lt (by simpa [sq_abs] using hΔ_gt_S2)
    have ha₀_pos : 0 < a₀ := by
      have hS_le : S ≤ |S| := le_abs_self S
      dsimp [a₀]; linarith
    have h2S : 0 < 2 + S := by dsimp [S]; linarith
    have hsqrt_lt : Real.sqrt Δ < 2 + S := (Real.sqrt_lt' h2S).mpr (by dsimp [Δ, S]; nlinarith)
    have ha₀_lt1 : a₀ < 1 := by dsimp [a₀]; linarith
    have hsq_Δ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    have hqa : a₀ ^ 2 + S * a₀ - P = 0 := by
      have heq : a₀ ^ 2 + S * a₀ - P = (Real.sqrt Δ ^ 2 - Δ) / 4 := by dsimp [a₀, Δ]; ring
      rw [heq, hsq_Δ, sub_self, zero_div]
    let c₀ : ℝ := 1 + P / a₀
    have hc₀_gt1 : 1 < c₀ := by
      have := div_pos hP_pos ha₀_pos
      dsimp [c₀]; linarith
    have h1 : a₀ * (1 - c₀) = p := by
      dsimp [c₀, P]; field_simp [ha₀_pos.ne']; ring
    have h2 : c₀ * (1 - a₀) = q := by
      dsimp [c₀]; field_simp [ha₀_pos.ne']
      have hid : (a₀ + P) * (1 - a₀) - q * a₀ = -(a₀ ^ 2 + S * a₀ - P) := by dsimp [S]; ring
      linarith
    exact p53_break_D_at_b1_swap hD hs4 hsd ha₀_pos hc₀_gt1 h1 h2
  · let Q : ℝ := -q
    have hQ_pos : 0 < Q := neg_pos.mpr hq_neg
    let S : ℝ := p + Q - 1
    let Δ : ℝ := S ^ 2 + 4 * Q
    have hΔ_pos : 0 < Δ := by positivity
    let c₀ : ℝ := (-S + Real.sqrt Δ) / 2
    have hΔ_gt_S2 : S ^ 2 < Δ := by dsimp [Δ]; linarith
    have hsqrt_gt_abs : |S| < Real.sqrt Δ :=
      Real.lt_sqrt_of_sq_lt (by simpa [sq_abs] using hΔ_gt_S2)
    have hc₀_pos : 0 < c₀ := by
      have hS_le : S ≤ |S| := le_abs_self S
      dsimp [c₀]; linarith
    have h2S : 0 < 2 + S := by dsimp [S]; linarith
    have hsqrt_lt : Real.sqrt Δ < 2 + S := (Real.sqrt_lt' h2S).mpr (by dsimp [Δ, S]; nlinarith)
    have hc₀_lt1 : c₀ < 1 := by dsimp [c₀]; linarith
    have hsq_Δ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    have hqc : c₀ ^ 2 + S * c₀ - Q = 0 := by
      have heq : c₀ ^ 2 + S * c₀ - Q = (Real.sqrt Δ ^ 2 - Δ) / 4 := by dsimp [c₀, Δ]; ring
      rw [heq, hsq_Δ, sub_self, zero_div]
    let a₀ : ℝ := 1 + Q / c₀
    have ha₀_gt1 : 1 < a₀ := by
      have := div_pos hQ_pos hc₀_pos
      dsimp [a₀]; linarith
    have h1 : a₀ * (1 - c₀) = p := by
      dsimp [a₀]; field_simp [hc₀_pos.ne']
      have hid : (c₀ + Q) * (1 - c₀) - p * c₀ = -(c₀ ^ 2 + S * c₀ - Q) := by dsimp [S]; ring
      linarith
    have h2 : c₀ * (1 - a₀) = q := by
      dsimp [a₀, Q]; field_simp [hc₀_pos.ne']; ring
    exact p53_break_D_at_b1 hD hs3 hsd ha₀_gt1 hc₀_pos h1 h2
  · let sp : ℝ := Real.sqrt (1 + 4 * p)
    let sq' : ℝ := Real.sqrt (1 + 4 * q)
    have hsp_gt1 : 1 < sp := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    have hsq'_gt1 : 1 < sq' := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    let a₀ : ℝ := (-1 + sp) / 2
    let c₀ : ℝ := (-1 + sq') / 2
    have ha₀_pos : 0 < a₀ := by dsimp [a₀]; linarith
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
    have h1 : a₀ * (a₀ + 1) = p := by
      have hs : sp ^ 2 = 1 + 4 * p := Real.sq_sqrt (by linarith)
      have heq : a₀ * (a₀ + 1) = (sp ^ 2 - 1) / 4 := by dsimp [a₀]; ring
      rw [heq, hs]; ring
    have h2 : c₀ * (c₀ + 1) = q := by
      have hs : sq' ^ 2 = 1 + 4 * q := Real.sq_sqrt (by linarith)
      have heq : c₀ * (c₀ + 1) = (sq' ^ 2 - 1) / 4 := by dsimp [c₀]; ring
      rw [heq, hs]; ring
    have hd₀ : 2 * a₀ + 1 ≠ 0 := by linarith
    obtain ⟨η, hη_pos, hη_a₀, hre, him⟩ := p53_quad_shift_L_params ha₀_pos one_pos hd₀ hs3
    have ha_pos : ∀ t ∈ Set.Icc (-η) η, 0 < a₀ + t := fun t ht => by
      linarith [ht.1, hη_a₀, ha₀_pos]
    have hb_pos : ∀ t ∈ Set.Icc (-η) η, 0 < a₀ + t + c₀ + 1 := fun t ht => by
      linarith [ha_pos t ht, hc₀_pos]
    have hL_id : ∀ t : ℝ, (((a₀ + t) * ((a₀ + t + c₀ + 1) - c₀) : ℝ) : ℂ) * p53_eAngle (θ u) +
          ((c₀ * ((a₀ + t + c₀ + 1) - (a₀ + t)) : ℝ) : ℂ) * p53_eAngle (θ v) =
        1 + ((t * ((2 * a₀ + 1) + t) : ℝ) : ℂ) * p53_eAngle (θ u) := by
      intro t
      have h_targ := p53_eAngle_target_one hsd
      have heq1 : (a₀ + t) * ((a₀ + t + c₀ + 1) - c₀) =
          a₀ * (a₀ + 1) + t * ((2 * a₀ + 1) + t) := by ring
      have heq2 : c₀ * ((a₀ + t + c₀ + 1) - (a₀ + t)) = c₀ * (c₀ + 1) := by ring
      rw [heq1, heq2, Complex.ofReal_add, h1, h2]
      linear_combination h_targ
    refine p53_break_of_two_coeff_curve h3_ab h4_ab (neg_lt_self hη_pos)
      (a := fun t => a₀ + t) (b := fun t => a₀ + t + c₀ + 1) (c := fun _ => c₀)
      (continuousOn_const.add continuousOn_id)
      (((continuousOn_const.add continuousOn_id).add continuousOn_const).add continuousOn_const)
      continuousOn_const
      (fun t ht => ⟨(ha_pos t ht).le, (hb_pos t ht).le, hc₀_pos.le,
        by linarith [ha_pos t ht, hb_pos t ht, hc₀_pos]⟩)
      (coeff := (fun a b c => a * (b - c), fun a b c => c * (b - a)))
      (rem := fun W t =>
        (((a₀ + t) * ((a₀ + t) - (a₀ + t + c₀ + 1)) : ℝ) : ℂ) * W 0 +
          ((((a₀ + t + c₀ + 1) - (a₀ + t)) * ((a₀ + t + c₀ + 1) - c₀) : ℝ) : ℂ) * W 1 +
          ((c₀ * (c₀ - (a₀ + t + c₀ + 1)) : ℝ) : ℂ) * W 2 +
          (((a₀ + t) * c₀ : ℝ) : ℂ) * W 5)
      (fun W t => by rw [gramQuadForm4_coeffs]; push_cast; ring)
      (p53_D_rem_bound hD (a := fun t => a₀ + t) (b := fun t => a₀ + t + c₀ + 1)
        (c := fun _ => c₀) (K := (a₀ + η) + (a₀ + η + c₀ + 1) + c₀) fun t ht =>
        ⟨abs_le.mpr
           ⟨by linarith [ha_pos t ht, hη_pos, hc₀_pos], by linarith [ht.2, hc₀_pos, hη_pos]⟩,
         abs_le.mpr
           ⟨by linarith [hb_pos t ht, ha₀_pos, hη_pos, hc₀_pos],
            by linarith [ht.2, ha₀_pos, hη_pos, hc₀_pos]⟩,
         abs_le.mpr
           ⟨by linarith [hc₀_pos, ha₀_pos, hη_pos],
            by linarith [hc₀_pos, ha₀_pos, hη_pos]⟩⟩)
      ⟨1 / 2, by norm_num, fun t ht => by
        dsimp only
        rw [hL_id t]
        simpa using hre t ht⟩ ?_
    dsimp only
    rw [hL_id (-η), hL_id η]
    simpa using him

private lemma p53_M_subcase_ivt {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    (hM : (permPairIdx4 (permChainFour k) 1 = α ∧ permPairIdx4 (permChainFour k) 5 = β) ∨
      (permPairIdx4 (permChainFour k) 1 = β ∧ permPairIdx4 (permChainFour k) 5 = α))
    {w jw j₁ j₂ : Fin 6}
    (hw_ne : w ≠ α ∧ w ≠ β)
    (hjw_eq : permPairIdx4 (permChainFour k) jw = w)
    (hj₁ : j₁ ≠ 1 ∧ j₁ ≠ 5) (hj₂ : j₂ ≠ 1 ∧ j₂ ≠ 5)
    (hsu : Real.sin (θ (permPairIdx4 (permChainFour k) 1)) ≠ 0)
    (hsw_pos : 0 < Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1)))
    (hsd_pos : 0 < Real.sin (θ w - θ (permPairIdx4 (permChainFour k) 1)) /
      Real.sin (θ (permPairIdx4 (permChainFour k) 1)))
    {a b c : ℝ → ℝ → ℝ}
    (h_abc_cont : ∀ R : ℝ, 1 ≤ R →
      ContinuousOn (a R) (Set.Icc
          (Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1)) / 2)
          (3 * (Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1))) / 2)) ∧
        ContinuousOn (b R) (Set.Icc
          (Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1)) / 2)
          (3 * (Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1))) / 2)) ∧
        ContinuousOn (c R) (Set.Icc
          (Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1)) / 2)
          (3 * (Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1))) / 2)))
    (h_abc_nonneg : ∀ R t : ℝ,
      2 * (Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1)) + 1) ≤ R →
      t ∈ Set.Icc (Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1)) / 2)
        (3 * (Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1))) / 2) →
      0 ≤ a R t ∧ 0 ≤ b R t ∧ 0 ≤ c R t ∧ 0 < a R t + b R t + c R t)
    (h_q_eq : ∀ (W : Fin 6 → ℂ) (R t : ℝ), 1 ≤ R →
      W 1 = (R : ℂ) * p53_eAngle (θ (permPairIdx4 (permChainFour k) 1)) →
      W jw = p53_eAngle (θ w) →
      gramQuadForm4 W (a R t) (b R t) (c R t) =
        p53_eAngle (θ w) - (t : ℂ) * p53_eAngle (θ (permPairIdx4 (permChainFour k) 1)) +
          ((R⁻¹ : ℝ) : ℂ) *
            (((t ^ 2 : ℝ) : ℂ) * p53_eAngle (θ (permPairIdx4 (permChainFour k) 1)) +
              (t : ℂ) * (W j₁ - W j₂))) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      permInv4 (permChainFour k) (p53_oppRadW θ α β R) ∉ quadFormDomain4 := by
  let u := permPairIdx4 (permChainFour k) 1
  let t₀ : ℝ := Real.sin (θ w) / Real.sin (θ u)
  let re₀ : ℝ := Real.sin (θ w - θ u) / Real.sin (θ u)
  have ht₀_pos : 0 < t₀ := hsw_pos
  have hre₀_pos : 0 < re₀ := hsd_pos
  let η : ℝ := min (t₀ / 2) (re₀ / (2 * (|Real.cos (θ u)| + 1)))
  have hη_pos : 0 < η := lt_min (half_pos ht₀_pos) (by positivity)
  have hη_t₀ : η ≤ t₀ / 2 := min_le_left _ _
  have hη_cos : η * (|Real.cos (θ u)| + 1) ≤ re₀ / 2 := by
    have h1 := min_le_right (t₀ / 2) (re₀ / (2 * (|Real.cos (θ u)| + 1)))
    have h2 : η * (2 * (|Real.cos (θ u)| + 1)) ≤ re₀ := (le_div_iff₀ (by positivity)).mp h1
    linarith
  let t₁ : ℝ := t₀ - η
  let t₂ : ℝ := t₀ + η
  have hsub_Icc : Set.Icc t₁ t₂ ⊆ Set.Icc (t₀ / 2) (3 * t₀ / 2) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht₂_pos : 0 < t₂ := by dsimp [t₂]; linarith
  let M : ℝ := t₂ ^ 2 + 2 * t₂
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  let im₀ : ℝ := η * |Real.sin (θ u)|
  have him₀_pos : 0 < im₀ := mul_pos hη_pos (abs_pos.mpr hsu)
  let eps0 : ℝ := min (re₀ / 2) im₀
  have heps0_pos : 0 < eps0 := lt_min (half_pos hre₀_pos) him₀_pos
  let R₀ : ℝ := max (2 * (t₀ + 1)) (2 * M / eps0 + 1)
  have hR₀_ge1 : 1 ≤ R₀ := by
    have : 2 * M / eps0 + 1 ≥ 1 := by linarith [div_nonneg (by positivity : 0 ≤ 2 * M) heps0_pos.le]
    exact this.trans (le_max_right _ _)
  refine ⟨R₀, hR₀_ge1, fun R hR hQ4 => ?_⟩
  have hR_ge1 : 1 ≤ R := hR₀_ge1.trans hR
  have hR_pos : 0 < R := by linarith
  have hR_big : 2 * (t₀ + 1) ≤ R := (le_max_left _ _).trans hR
  let WR := permInv4 (permChainFour k) (p53_oppRadW θ α β R)
  have hW1 : WR 1 = (R : ℂ) * p53_eAngle (θ u) := by
    have h1_ab : u = α ∨ u = β := by
      rcases hM with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
    dsimp [WR, permInv4, p53_oppRadW, u]
    rw [ite_eq_left h1_ab]
  have hW_w : WR jw = p53_eAngle (θ w) := by
    have hnot : ¬ (w = α ∨ w = β) := fun h => h.elim hw_ne.1 hw_ne.2
    dsimp [WR, permInv4, p53_oppRadW]
    rw [hjw_eq, ite_eq_right hnot]
  have hj1_norm : ‖WR j₁‖ = 1 := p53_oppRadW_other_norm hM hj₁.1 hj₁.2 R
  have hj2_norm : ‖WR j₂‖ = 1 := p53_oppRadW_other_norm hM hj₂.1 hj₂.2 R
  let L : ℝ → ℂ := fun t => p53_eAngle (θ w) - (t : ℂ) * p53_eAngle (θ u)
  have hLt₀ : L t₀ = (re₀ : ℂ) := by
    have hsu' : Real.sin (θ u) ≠ 0 := hsu
    dsimp [L]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, p53_eAngle_re, p53_eAngle_re, Complex.ofReal_re]
      dsimp [t₀, re₀]
      field_simp [hsu']
      rw [Real.sin_sub]
      ring
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, p53_eAngle_im, Complex.ofReal_im]
      dsimp [t₀]
      field_simp [hsu']
      ring
  have hL_shift : ∀ t : ℝ, L t = (re₀ : ℂ) - ((t - t₀ : ℝ) : ℂ) * p53_eAngle (θ u) := by
    intro t
    have hid : L t = L t₀ - ((t - t₀ : ℝ) : ℂ) * p53_eAngle (θ u) := by
      dsimp [L]; push_cast; ring
    rw [hid, hLt₀]
  have hL_re : ∀ t ∈ Set.Icc t₁ t₂, re₀ / 2 ≤ (L t).re := by
    intro t ht
    rw [hL_shift t, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, p53_eAngle_re]
    have hdiff : |t - t₀| ≤ η := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hbound : |(t - t₀) * (-Real.cos (θ u))| ≤ η * |Real.cos (θ u)| := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
    nlinarith [(abs_le.mp hbound).2, hη_cos, hη_pos]
  have hL_im1 : (L t₁).im = -(η * Real.sin (θ u)) := by
    rw [hL_shift t₁, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, p53_eAngle_im]
    dsimp [t₁]
    ring
  have hL_im2 : (L t₂).im = η * Real.sin (θ u) := by
    rw [hL_shift t₂, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, p53_eAngle_im]
    dsimp [t₂]
    ring
  let φ : ℝ → ℂ := fun t => gramQuadForm4 WR (a R t) (b R t) (c R t)
  have hφ_cont : ContinuousOn (fun t => (φ t).im) (Set.Icc t₁ t₂) := by
    refine Complex.continuous_im.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    obtain ⟨haC, hbC, hcC⟩ := h_abc_cont R hR_ge1
    have ha' := haC.mono hsub_Icc
    have hb' := hbC.mono hsub_Icc
    have hc' := hcC.mono hsub_Icc
    have hq_eq : φ = fun t => ((a R t * (a R t - b R t) : ℝ) : ℂ) * WR 0 +
        (((b R t - a R t) * (b R t - c R t) : ℝ) : ℂ) * WR 1 +
        ((c R t * (c R t - b R t) : ℝ) : ℂ) * WR 2 +
        ((a R t * (b R t - c R t) : ℝ) : ℂ) * WR 3 +
        ((c R t * (b R t - a R t) : ℝ) : ℂ) * WR 4 +
        ((a R t * c R t : ℝ) : ℂ) * WR 5 := by
      ext t; exact gramQuadForm4_coeffs WR (a R t) (b R t) (c R t)
    rw [hq_eq]
    have hq0 : ContinuousOn (fun t => ((a R t * (a R t - b R t) : ℝ) : ℂ) * WR 0) (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (ha'.mul (ha'.sub hb')) (Set.mapsTo_univ _ _))).mul continuousOn_const
    have hq1 : ContinuousOn (fun t => (((b R t - a R t) * (b R t - c R t) : ℝ) : ℂ) * WR 1)
        (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        ((hb'.sub ha').mul (hb'.sub hc')) (Set.mapsTo_univ _ _))).mul continuousOn_const
    have hq2 : ContinuousOn (fun t => ((c R t * (c R t - b R t) : ℝ) : ℂ) * WR 2) (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (hc'.mul (hc'.sub hb')) (Set.mapsTo_univ _ _))).mul continuousOn_const
    have hq3 : ContinuousOn (fun t => ((a R t * (b R t - c R t) : ℝ) : ℂ) * WR 3) (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (ha'.mul (hb'.sub hc')) (Set.mapsTo_univ _ _))).mul continuousOn_const
    have hq4 : ContinuousOn (fun t => ((c R t * (b R t - a R t) : ℝ) : ℂ) * WR 4) (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (hc'.mul (hb'.sub ha')) (Set.mapsTo_univ _ _))).mul continuousOn_const
    have hq5 : ContinuousOn (fun t => ((a R t * c R t : ℝ) : ℂ) * WR 5) (Set.Icc t₁ t₂) :=
      ((Complex.continuous_ofReal.continuousOn.comp
        (ha'.mul hc') (Set.mapsTo_univ _ _))).mul continuousOn_const
    exact ((((hq0.add hq1).add hq2).add hq3).add hq4).add hq5
  have hMR_lt : M / R < eps0 := by
    have hgt : 2 * M / eps0 < R :=
      lt_of_lt_of_le (by linarith [le_max_right (2 * (t₀ + 1)) (2 * M / eps0 + 1)]) hR
    have hM_mul : 2 * M < R * eps0 := (div_lt_iff₀ heps0_pos).mp hgt
    rw [div_lt_iff₀ hR_pos]
    linarith
  have herr_small : ∀ t ∈ Set.Icc t₁ t₂,
      |(φ t - L t).re| < eps0 ∧ |(φ t - L t).im| < eps0 := by
    intro t ht
    have ht_pos : 0 < t := by have := (hsub_Icc ht).1; linarith
    have ht_le : t ≤ t₂ := ht.2
    have h_diff : φ t - L t = ((R⁻¹ : ℝ) : ℂ) *
        (((t ^ 2 : ℝ) : ℂ) * p53_eAngle (θ u) + (t : ℂ) * (WR j₁ - WR j₂)) := by
      dsimp [φ, L]
      rw [h_q_eq WR R t hR_ge1 hW1 hW_w]
      ring
    have h_inner_norm :
        ‖((t ^ 2 : ℝ) : ℂ) * p53_eAngle (θ u) + (t : ℂ) * (WR j₁ - WR j₂)‖ ≤ M := by
      have ht1 : ‖((t ^ 2 : ℝ) : ℂ) * p53_eAngle (θ u)‖ ≤ t₂ ^ 2 := by
        rw [norm_mul, p53_norm_eAngle, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg t)]
        nlinarith
      have ht2 : ‖(t : ℂ) * (WR j₁ - WR j₂)‖ ≤ 2 * t₂ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have hsub : ‖WR j₁ - WR j₂‖ ≤ 2 :=
          (norm_sub_le (WR j₁) (WR j₂)).trans (by linarith [hj1_norm, hj2_norm])
        exact (mul_le_mul_of_nonneg_left hsub ht_pos.le).trans (by nlinarith)
      exact (norm_add_le _ _).trans (by dsimp [M]; linarith)
    have hnorm : ‖φ t - L t‖ ≤ M / R := by
      rw [h_diff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le),
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h_inner_norm hR_pos.le
    exact ⟨(Complex.abs_re_le_norm _).trans_lt (hnorm.trans_lt hMR_lt),
      (Complex.abs_im_le_norm _).trans_lt (hnorm.trans_lt hMR_lt)⟩
  have hφ_re : ∀ t ∈ Set.Icc t₁ t₂, 0 < (φ t).re := by
    intro t ht
    have hid : (φ t).re = (L t).re + (φ t - L t).re := by rw [Complex.sub_re (φ t) (L t)]; ring
    rw [hid]
    have hlt := (abs_lt.mp (herr_small t ht).1).1
    have hmin_le : eps0 ≤ re₀ / 2 := min_le_left _ _
    have hL_ge := hL_re t ht
    linarith
  have hφ_im : ((φ t₁).im ≤ 0 ∧ 0 ≤ (φ t₂).im) ∨ (0 ≤ (φ t₁).im ∧ (φ t₂).im ≤ 0) := by
    have ht1 : t₁ ∈ Set.Icc t₁ t₂ := ⟨le_rfl, by dsimp [t₁, t₂]; linarith⟩
    have ht2 : t₂ ∈ Set.Icc t₁ t₂ := ⟨by dsimp [t₁, t₂]; linarith, le_rfl⟩
    have h1 := abs_lt.mp (herr_small t₁ ht1).2
    have h2 := abs_lt.mp (herr_small t₂ ht2).2
    have hid1 : (φ t₁).im = (L t₁).im + (φ t₁ - L t₁).im := by
      rw [Complex.sub_im (φ t₁) (L t₁)]; ring
    have hid2 : (φ t₂).im = (L t₂).im + (φ t₂ - L t₂).im := by
      rw [Complex.sub_im (φ t₂) (L t₂)]; ring
    have heps_im : eps0 ≤ η * |Real.sin (θ u)| := min_le_right _ _
    rw [hid1, hid2, hL_im1, hL_im2]
    rcases lt_or_gt_of_ne hsu with hsn | hsp
    · right
      have habs : |Real.sin (θ u)| = -Real.sin (θ u) := abs_of_neg hsn
      rw [habs, mul_neg] at heps_im
      exact ⟨by linarith, by linarith⟩
    · left
      have habs : |Real.sin (θ u)| = Real.sin (θ u) := abs_of_pos hsp
      rw [habs] at heps_im
      exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht_mem, hray⟩ :=
    p53_exists_mem_nonnegRealRay_of_ivt (by dsimp [t₁, t₂]; linarith) hφ_cont hφ_re hφ_im
  have hnn := h_abc_nonneg R t hR_big (hsub_Icc ht_mem)
  exact hQ4 (a R t) (b R t) (c R t) hnn.1 hnn.2.1 hnn.2.2.1 hnn.2.2.2 hray

private lemma p53_break_M {θ : Fin 6 → ℝ} {α β : Fin 6} {k : Fin 12}
    (hM : (permPairIdx4 (permChainFour k) 1 = α ∧ permPairIdx4 (permChainFour k) 5 = β) ∨
      (permPairIdx4 (permChainFour k) 1 = β ∧ permPairIdx4 (permChainFour k) 5 = α))
    (hw_ex : ∃ w : Fin 6, w ≠ α ∧ w ≠ β ∧
      0 < Real.sin (θ w) / Real.sin (θ (permPairIdx4 (permChainFour k) 1)) ∧
      0 < Real.sin (θ w - θ (permPairIdx4 (permChainFour k) 1)) /
        Real.sin (θ (permPairIdx4 (permChainFour k) 1)))
    (hsu : Real.sin (θ (permPairIdx4 (permChainFour k) 1)) ≠ 0) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      permInv4 (permChainFour k) (p53_oppRadW θ α β R) ∉ quadFormDomain4 := by
  obtain ⟨w, hw_neα, hw_neβ, hsw_pos, hsd_pos⟩ := hw_ex
  let f := permPairIdx4 (permChainFour k)
  have hw1 : w ≠ f 1 := fun heq => by
    rcases hM with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hw_neα (heq.trans h1); exact hw_neβ (heq.trans h1)]
  have hw5 : w ≠ f 5 := fun heq => by
    rcases hM with ⟨_, h5⟩ | ⟨_, h5⟩ <;> [exact hw_neβ (heq.trans h5); exact hw_neα (heq.trans h5)]
  rcases p53_permPairIdx4_compl_M k w hw1 hw5 with h0 | h2 | h3 | h4
  · refine p53_M_subcase_ivt hM ⟨hw_neα, hw_neβ⟩ h0.symm
      (j₁ := (3 : Fin 6)) (j₂ := (0 : Fin 6)) ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ hsu hsw_pos hsd_pos (a := fun _ _ => 1)
      (b := fun R t => t / R) (c := fun _ _ => 0) ?_ ?_ ?_
    · intro R _
      exact ⟨continuousOn_const, continuous_id.continuousOn.div_const R, continuousOn_const⟩
    · intro R t hR ht
      have ht_pos : 0 < t := by have := ht.1; linarith
      have hR_pos : 0 < R := by linarith
      exact ⟨zero_le_one, div_nonneg ht_pos.le hR_pos.le, le_rfl, by
        linarith [div_nonneg ht_pos.le hR_pos.le]⟩
    · intro W R t hR hW1 hW0
      rw [gramQuadForm4_coeffs, hW1, hW0]
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      push_cast
      field_simp [hR_ne]
      ring
  · refine p53_M_subcase_ivt hM ⟨hw_neα, hw_neβ⟩ h2.symm
      (j₁ := (4 : Fin 6)) (j₂ := (2 : Fin 6)) ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ hsu hsw_pos hsd_pos (a := fun _ _ => 0)
      (b := fun R t => t / R) (c := fun _ _ => 1) ?_ ?_ ?_
    · intro R _
      exact ⟨continuousOn_const, continuous_id.continuousOn.div_const R, continuousOn_const⟩
    · intro R t hR ht
      have ht_pos : 0 < t := by have := ht.1; linarith
      have hR_pos : 0 < R := by linarith
      exact ⟨le_rfl, div_nonneg ht_pos.le hR_pos.le, zero_le_one, by
        linarith [div_nonneg ht_pos.le hR_pos.le]⟩
    · intro W R t hR hW1 hW2
      rw [gramQuadForm4_coeffs, hW1, hW2]
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      push_cast
      field_simp [hR_ne]
      ring
  · refine p53_M_subcase_ivt hM ⟨hw_neα, hw_neβ⟩ h3.symm
      (j₁ := (0 : Fin 6)) (j₂ := (3 : Fin 6)) ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ hsu hsw_pos hsd_pos (a := fun _ _ => 1)
      (b := fun R t => 1 - t / R) (c := fun _ _ => 0) ?_ ?_ ?_
    · intro R _
      exact ⟨continuousOn_const, continuousOn_const.sub (continuous_id.continuousOn.div_const R),
        continuousOn_const⟩
    · intro R t hR ht
      have ht_pos : 0 < t := by have := ht.1; linarith
      have hR_pos : 0 < R := by linarith
      have htR_le : t / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith [ht.2, hsw_pos, hR])
      exact ⟨zero_le_one, by linarith, le_rfl, by linarith⟩
    · intro W R t hR hW1 hW3
      rw [gramQuadForm4_coeffs, hW1, hW3]
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      push_cast
      field_simp [hR_ne]
      ring
  · refine p53_M_subcase_ivt hM ⟨hw_neα, hw_neβ⟩ h4.symm
      (j₁ := (2 : Fin 6)) (j₂ := (4 : Fin 6)) ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ hsu hsw_pos hsd_pos (a := fun _ _ => 0)
      (b := fun R t => 1 - t / R) (c := fun _ _ => 1) ?_ ?_ ?_
    · intro R _
      exact ⟨continuousOn_const, continuousOn_const.sub (continuous_id.continuousOn.div_const R),
        continuousOn_const⟩
    · intro R t hR ht
      have ht_pos : 0 < t := by have := ht.1; linarith
      have hR_pos : 0 < R := by linarith
      have htR_le : t / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith [ht.2, hsw_pos, hR])
      exact ⟨le_rfl, by linarith, zero_le_one, by linarith⟩
    · intro W R t hR hW1 hW4
      rw [gramQuadForm4_coeffs, hW1, hW4]
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      push_cast
      field_simp [hR_ne]
      ring

theorem exists_realShift_notMem_unionQuadFormDomain4_of_generic {θ : Fin 6 → ℝ}
    (hθ : θ ∈ genericAngleSet4) :
    ∃ x : Fin 6 → ℝ,
      invExpMap4 (fun k => (x k : ℂ) + (θ k : ℂ) * Complex.I) ∉ unionQuadFormDomain4 := by
  obtain ⟨r, h_nonext⟩ := p53_exists_nonExtremal_oppPair hθ
  let α := (oppPair4 r).1
  let β := (oppPair4 r).2
  have hbranch : ∀ k : Fin 12,
      ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        permInv4 (permChainFour k) (p53_oppRadW θ α β R) ∉ quadFormDomain4 := by
    intro k
    let f := permPairIdx4 (permChainFour k)
    have hf_inj := p53_permPairIdx4_inj k
    have hsin : ∀ j : Fin 6, Real.sin (θ (f j)) ≠ 0 := fun j =>
      p53_sin_ne_zero_of_abs_lt_pi (hθ.2.1 (f j)) (hθ.1 (f j))
    have hsin_diff : ∀ i j : Fin 6, i ≠ j → Real.sin (θ (f i) - θ (f j)) ≠ 0 := fun i j hij =>
      hθ.2.2 (f i) (f j) (hf_inj.ne hij)
    rcases p53_permPairIdx4_oppPair_cases r k with hE | hD | hM
    · exact p53_break_E hE (hsin 0) (hsin 2) (hsin_diff 0 2 (by decide))
    · exact p53_break_D hD (hsin 3) (hsin 4) (hsin_diff 3 4 (by decide))
    · have hf1_ab : f 1 = α ∨ f 1 = β := by
        rcases hM with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      exact p53_break_M hM (h_nonext (f 1) hf1_ab) (hsin 1)
  choose R₀ hR₀_ge1 hR₀ using hbranch
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty R₀
  have hR_ge : ∀ k : Fin 12, R₀ k ≤ R := fun k => Finset.le_sup' R₀ (Finset.mem_univ k)
  have hR_pos : 0 < R := by linarith [hR₀_ge1 0, hR_ge 0]
  let x : Fin 6 → ℝ := fun j => if j = α ∨ j = β then Real.log R else 0
  refine ⟨x, fun hmem => ?_⟩
  have h_eq_opp :
      invExpMap4 (fun j => (x j : ℂ) + (θ j : ℂ) * Complex.I) = p53_oppRadW θ α β R := by
    ext j
    dsimp [invExpMap4, p53_oppRadW, x]
    rw [p53_invExp4_polar]
    by_cases hj : j = α ∨ j = β
    · rw [ite_eq_left hj, ite_eq_left hj, Real.exp_log hR_pos]
    · rw [ite_eq_right hj, ite_eq_right hj, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [h_eq_opp, unionQuadFormDomain4] at hmem
  rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
  exact hR₀ k R (hR_ge k) hk

private lemma p53_exists_genericAngle_mem_open {B : Set (Fin 6 → ℝ)}
    (hB_open : IsOpen B) (hB_ne : B.Nonempty) (hB_sub : B ⊆ logStripBase4) :
    ∃ θ ∈ B, θ ∈ genericAngleSet4 := by
  obtain ⟨θ₀, hθ₀⟩ := hB_ne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hB_open θ₀ hθ₀
  let bad0 : Finset ℝ := Finset.univ.image (fun k : Fin 6 => -θ₀ k / (k.val + 1 : ℝ))
  let badπ : Finset ℝ :=
    (Finset.univ : Finset (Fin 6 × Fin 6 × Fin 3)).image fun p =>
      (Real.pi * ((p.2.2.val : ℝ) - 1) - (θ₀ p.1 - θ₀ p.2.1)) /
        ((p.1.val + 1 : ℝ) - (p.2.1.val + 1 : ℝ))
  have hI_inf : (Set.Ioo (0 : ℝ) (r / 12)).Infinite := Set.Ioo_infinite (by positivity)
  obtain ⟨c, hc_mem, hc_not⟩ := hI_inf.exists_notMem_finset (bad0 ∪ badπ)
  have hc_pos : 0 < c := hc_mem.1
  have hc_lt : c < r / 12 := hc_mem.2
  let θ : Fin 6 → ℝ := fun k => θ₀ k + c * (k.val + 1 : ℝ)
  have hθ_ball : θ ∈ Metric.ball θ₀ r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro k
    have hk_le : (k.val + 1 : ℝ) ≤ 6 := by
      have : k.val < 6 := k.isLt
      exact_mod_cast this
    rw [Real.dist_eq]
    have hsub : θ k - θ₀ k = c * (k.val + 1 : ℝ) := by dsimp [θ]; ring
    rw [hsub, abs_of_pos (mul_pos hc_pos (by positivity))]
    nlinarith
  have hθ_B : θ ∈ B := hr_ball hθ_ball
  have hθ_strip : θ ∈ logStripBase4 := hB_sub hθ_B
  refine ⟨θ, hθ_B, hθ_strip, fun k hk => ?_, fun i j hij hsin => ?_⟩
  · have hEq : c = -θ₀ k / (k.val + 1 : ℝ) := by
      have hk_pos : (0 : ℝ) < (k.val + 1 : ℝ) := by positivity
      dsimp [θ] at hk
      field_simp [hk_pos.ne']
      linarith
    exact hc_not (Finset.mem_union_left badπ (Finset.mem_image.mpr
      ⟨k, Finset.mem_univ k, hEq.symm⟩))
  · have habs : |θ i - θ j| < 2 * Real.pi := by
      have hi := abs_lt.mp (hθ_strip i)
      have hj := abs_lt.mp (hθ_strip j)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    rcases p53_sin_eq_zero_of_abs_lt_two_pi habs hsin with hneg | hzero | hpos
    · have hm : (0 : Fin 3).val = 0 := rfl
      have hden : (i.val + 1 : ℝ) - (j.val + 1 : ℝ) ≠ 0 := by
        intro h0
        have hi_eq : (i.val : ℝ) = (j.val : ℝ) := by linarith
        exact hij (Fin.ext (by exact_mod_cast hi_eq))
      have hEq : c = (Real.pi * (((0 : Fin 3).val : ℝ) - 1) - (θ₀ i - θ₀ j)) /
          ((i.val + 1 : ℝ) - (j.val + 1 : ℝ)) := by
        dsimp [θ] at hneg
        field_simp [hden]
        rw [hm]
        push_cast
        linarith
      exact hc_not (Finset.mem_union_right bad0 (Finset.mem_image.mpr
        ⟨(i, j, 0), Finset.mem_univ _, hEq.symm⟩))
    · have hm : (1 : Fin 3).val = 1 := rfl
      have hden : (i.val + 1 : ℝ) - (j.val + 1 : ℝ) ≠ 0 := by
        intro h0
        have hi_eq : (i.val : ℝ) = (j.val : ℝ) := by linarith
        exact hij (Fin.ext (by exact_mod_cast hi_eq))
      have hEq : c = (Real.pi * (((1 : Fin 3).val : ℝ) - 1) - (θ₀ i - θ₀ j)) /
          ((i.val + 1 : ℝ) - (j.val + 1 : ℝ)) := by
        dsimp [θ] at hzero
        field_simp [hden]
        rw [hm]
        push_cast
        linarith
      exact hc_not (Finset.mem_union_right bad0 (Finset.mem_image.mpr
        ⟨(i, j, 1), Finset.mem_univ _, hEq.symm⟩))
    · have hm : (2 : Fin 3).val = 2 := rfl
      have hden : (i.val + 1 : ℝ) - (j.val + 1 : ℝ) ≠ 0 := by
        intro h0
        have hi_eq : (i.val : ℝ) = (j.val : ℝ) := by linarith
        exact hij (Fin.ext (by exact_mod_cast hi_eq))
      have hEq : c = (Real.pi * (((2 : Fin 3).val : ℝ) - 1) - (θ₀ i - θ₀ j)) /
          ((i.val + 1 : ℝ) - (j.val + 1 : ℝ)) := by
        dsimp [θ] at hpos
        field_simp [hden]
        rw [hm]
        push_cast
        linarith
      exact hc_not (Finset.mem_union_right bad0 (Finset.mem_image.mpr
        ⟨(i, j, 2), Finset.mem_univ _, hEq.symm⟩))

theorem no_open_bochnerLogBase4_subset_unionQuadFormDomain4 {B : Set (Fin 6 → ℝ)}
    (hB_open : IsOpen B) (hB_ne : B.Nonempty) (hB_sub : B ⊆ logStripBase4) :
    ¬ (invExpMap4 '' TubeDomain B ⊆ unionQuadFormDomain4) := by
  intro hsub
  obtain ⟨θ, hθ_B, hθ_gen⟩ := p53_exists_genericAngle_mem_open hB_open hB_ne hB_sub
  obtain ⟨x, hx⟩ := exists_realShift_notMem_unionQuadFormDomain4_of_generic hθ_gen
  have hZ : (fun k => (x k : ℂ) + (θ k : ℂ) * Complex.I) ∈ TubeDomain B := by
    change (fun k => ((x k : ℂ) + (θ k : ℂ) * Complex.I).im) ∈ B
    have him : (fun k => ((x k : ℂ) + (θ k : ℂ) * Complex.I).im) = θ := by
      ext k
      simp [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, Complex.I_re]
    rwa [him]
  exact hx (hsub ⟨_, hZ, rfl⟩)

theorem no_open_bochnerLogBase4_subset_invariantPermutedTube4 {B : Set (Fin 6 → ℝ)}
    (hB_open : IsOpen B) (hB_ne : B.Nonempty) (hB_sub : B ⊆ logStripBase4) :
    ¬ (invExpMap4 '' TubeDomain B ⊆ invariantPermutedTube4) := by
  intro hsub
  refine no_open_bochnerLogBase4_subset_unionQuadFormDomain4 hB_open hB_ne hB_sub ?_
  refine hsub.trans fun W hW => ?_
  rw [invariantPermutedTube4_eq_union_twelve_branches] at hW
  rcases Set.mem_iUnion.mp hW with ⟨k, hk⟩
  exact Set.mem_iUnion.mpr ⟨k, invariantExtendedTube4_subset_quadFormDomain4 hk⟩


end

end QFT
