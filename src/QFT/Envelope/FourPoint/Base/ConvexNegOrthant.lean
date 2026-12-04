import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import QFT.Envelope.FourPoint.Base.BranchGluing

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma p56_exists_twelve_branch_of_three_branches {c₀ : ℝ}
    (hABC : ∀ R_target : ℝ, 0 < R_target → ∃ δA δB δC : ℝ, 0 < δA ∧ 0 < δB ∧ 0 < δC ∧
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
              R_target) ∧
      (∀ z ∈ forward_tube_n 4,
        dist (invariantMap4 z) (permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4))
          (symOppNeg4 c₀)) < δC →
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) c₀) ∧
          γ c₀ = invariantMap4 z ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀,
            γ c ∈ invariantExtendedTube4 ∧
            dist (γ c) (permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 c)) <
              R_target)) :
    ∀ R_target : ℝ, 0 < R_target → ∃ r_slide : ℝ, 0 < r_slide ∧
      ∀ W ∈ Metric.ball (symOppNeg4 c₀) r_slide ∩ invariantPermutedTube4,
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) c₀) ∧
          γ c₀ = W ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀,
            γ c ∈ invariantPermutedTube4 ∧ dist (γ c) (symOppNeg4 c) < R_target := by
  intro R_target hRt
  obtain ⟨δA, δB, δC, hδA_pos, hδB_pos, hδC_pos, hfnA, hfnB, hfnC⟩ := hABC R_target hRt
  let r_slide : ℝ := min δA (min δB δC)
  have hr_pos : 0 < r_slide := lt_min hδA_pos (lt_min hδB_pos hδC_pos)
  refine ⟨r_slide, hr_pos, fun W ⟨hW_ball, hW_pt⟩ => ?_⟩
  rw [invariantPermutedTube4_eq_union_twelve_branches] at hW_pt
  rcases Set.mem_iUnion.mp hW_pt with ⟨k, hk⟩
  have hrun : ∀ (π₀ : Equiv.Perm (Fin 4)) (δ₀ : ℝ)
      (hfn : ∀ z ∈ forward_tube_n 4,
        dist (invariantMap4 z) (permInv4 π₀ (symOppNeg4 c₀)) < δ₀ →
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) c₀) ∧
          γ c₀ = invariantMap4 z ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀,
            γ c ∈ invariantExtendedTube4 ∧ dist (γ c) (permInv4 π₀ (symOppNeg4 c)) < R_target),
      r_slide ≤ δ₀ →
      (∀ c : ℝ, permInv4 (permChainFour k) (symOppNeg4 c) = permInv4 π₀ (symOppNeg4 c)) →
      ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) c₀) ∧ γ c₀ = W ∧
        ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀,
          γ c ∈ invariantPermutedTube4 ∧ dist (γ c) (symOppNeg4 c) < R_target := by
    intro π₀ δ₀ hfn hle hperm_eq
    have hk_et : permInv4 (permChainFour k) W ∈ invariantExtendedTube4 := hk
    rw [invariantExtendedTube4_eq_image_forward_tube] at hk_et
    rcases hk_et with ⟨z, hz_ft, hz_eq⟩
    have hdist_z : dist (invariantMap4 z) (permInv4 π₀ (symOppNeg4 c₀)) < δ₀ := by
      rw [hz_eq, ← hperm_eq c₀, p55_dist_permInv4_eq]
      exact (Metric.mem_ball.mp hW_ball).trans_le hle
    obtain ⟨γ₀, hγ₀_cont, hγ₀_top, hγ₀_c⟩ := hfn z hz_ft hdist_z
    let γ : ℝ → Fin 6 → ℂ := fun c => permInv4 (permChainFour k)⁻¹ (γ₀ c)
    refine ⟨γ, (continuous_permInv4 _).continuousOn.comp hγ₀_cont (Set.mapsTo_univ _ _), ?_,
      fun c hc => ?_⟩
    · dsimp [γ]; rw [hγ₀_top, hz_eq, permInv4_inv_cancel]
    · obtain ⟨h_et, h_dist⟩ := hγ₀_c c hc
      refine ⟨?_, ?_⟩
      · rw [invariantPermutedTube4_eq_union_twelve_branches]
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        change permInv4 (permChainFour k) (permInv4 (permChainFour k)⁻¹ (γ₀ c)) ∈
          invariantExtendedTube4
        rwa [permInv4_cancel_inv]
      · dsimp [γ]
        rw [← permInv4_inv_cancel (permChainFour k) (symOppNeg4 c), p55_dist_permInv4_eq,
          hperm_eq c]
        exact h_dist
  rcases p55_fin12_cases k with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact hrun 1 δA hfnA (min_le_left _ _) (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun (Equiv.swap 1 2) δB hfnB ((min_le_right _ _).trans (min_le_left _ _))
      (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun (Equiv.swap 0 1) δC hfnC ((min_le_right _ _).trans (min_le_right _ _))
      (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun (Equiv.swap 0 1) δC hfnC ((min_le_right _ _).trans (min_le_right _ _))
      (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun (Equiv.swap 1 2) δB hfnB ((min_le_right _ _).trans (min_le_left _ _))
      (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun 1 δA hfnA (min_le_left _ _) (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun (Equiv.swap 0 1) δC hfnC ((min_le_right _ _).trans (min_le_right _ _))
      (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun (Equiv.swap 0 1) δC hfnC ((min_le_right _ _).trans (min_le_right _ _))
      (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun 1 δA hfnA (min_le_left _ _) (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun (Equiv.swap 1 2) δB hfnB ((min_le_right _ _).trans (min_le_left _ _))
      (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun (Equiv.swap 1 2) δB hfnB ((min_le_right _ _).trans (min_le_left _ _))
      (fun c => by ext j; fin_cases j <;> rfl)
  · exact hrun 1 δA hfnA (min_le_left _ _) (fun c => by ext j; fin_cases j <;> rfl)

private lemma p56_exists_twelve_branch_slide_of_four_lt
    {c₀ : ℝ} (hc₀ : 4 < c₀) (R_target : ℝ) (hRt : 0 < R_target) :
    ∃ r_slide : ℝ, 0 < r_slide ∧
      ∀ W ∈ Metric.ball (symOppNeg4 c₀) r_slide ∩ invariantPermutedTube4,
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) c₀) ∧
          γ c₀ = W ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀,
            γ c ∈ invariantPermutedTube4 ∧ dist (γ c) (symOppNeg4 c) < R_target := by
  refine p56_exists_twelve_branch_of_three_branches (fun R hR => ?_) R_target hRt
  obtain ⟨δA, δB, hδA_pos, hδB_pos, hfnA, hfnB⟩ :=
    p56_exists_branchAB_slide_ge_four hc₀.le R hR
  let UC : Fin 6 → ℂ := ![-1, -(c₀ : ℂ), -1, -1, -1, -(c₀ : ℂ)]
  let GC : Fin 3 → Fin 3 → ℝ :=
    ![![-1, c₀ / 2, 1 - c₀], ![c₀ / 2, -c₀, c₀ / 2], ![1 - c₀, c₀ / 2, -1]]
  have hUC : permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 c₀) = UC := by
    ext j; fin_cases j <;> rfl
  have hGC : ∀ j k : Fin 3,
      (gramMatrixOfInv4 (permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 c₀)) j k).re =
        GC j k := fun j k => by
    rw [hUC]
    rcases p55_fin3_cases j with rfl | rfl | rfl <;>
      rcases p55_fin3_cases k with rfl | rfl | rfl <;>
      simp [gramMatrixOfInv4, GC, UC]
    all_goals ring
  let t : ℝ := 4 * (c₀ - 2) / (c₀ - 4) + 1
  have hsub4 : 0 < c₀ - 4 := by linarith
  have ht_gt : 1 < t := by
    have hq : 0 < 4 * (c₀ - 2) / (c₀ - 4) := div_pos (by linarith) hsub4
    dsimp [t]; linarith
  let σC : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσC0 : σC 0 = 1 := by decide
  let uSqC : ℝ := (c₀ - 4) * t + 2 * (c₀ - 2)
  have huC_pos : 0 < uSqC := by
    dsimp [uSqC]
    exact add_pos (mul_pos hsub4 (by linarith)) (by linarith)
  have hA_eqC : (∑ k : Fin 3, ![1, t, 2 * t - 1] k * GC (σC 0) k) = 0 := by
    rw [hσC0]; simp [Fin.sum_univ_three, GC]; ring
  have huSq_eqC : (∑ j : Fin 3, ∑ k : Fin 3,
      ![1, t, 2 * t - 1] j * ![1, t, 2 * t - 1] k * GC j k) = uSqC := by
    simp only [Fin.sum_univ_three, GC, uSqC, t]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hsub4.ne']
    ring
  have haC : 0 < (0 : ℝ) ^ 2 - GC (σC 0) (σC 0) * uSqC := by
    rw [hσC0]; dsimp [GC]
    have h0c : 0 < c₀ * uSqC := mul_pos (by linarith) huC_pos
    linarith
  obtain ⟨δC, hδC_pos, hfnC⟩ := p56_exists_aligned_slide_of_perm_ge_four hc₀.le
    (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) ![1, t, 2 * t - 1]
    (fun j => by fin_cases j <;> dsimp <;> linarith)
    σC GC hGC huSq_eqC hA_eqC huC_pos haC R hR
  exact ⟨δA, δB, δC, hδA_pos, hδB_pos, hδC_pos, hfnA, hfnB, hfnC⟩

private def p56_zLeg1 (α : ℝ) (z : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  let d := diffTuple4 z
  let a := (α : ℂ)
  let D0 := d 0 + a • d 2
  let D1 := d 1
  let D2 := d 2 + a • d 0
  ![D0 + D1 + D2, D1 + D2, D2, 0]

private lemma p56_zLeg1_mem_forward_tube {α : ℝ} (hα : 0 ≤ α) {z : Fin 4 → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n 4) : p56_zLeg1 α z ∈ forward_tube_n 4 := by
  let u : Fin 3 → Fin 4 → ℝ := fun k μ => -((diffTuple4 z k) μ).im
  have hu : ∀ k : Fin 3, u k ∈ forward_light_cone := fun k => by
    rcases p55_fin3_cases k with rfl | rfl | rfl
    · exact hz 0 (by decide)
    · exact hz 1 (by decide)
    · exact hz 2 (by decide)
  have hsum : ∀ {x y : Fin 4 → ℝ}, x ∈ forward_light_cone → y ∈ forward_light_cone →
      x + α • y ∈ forward_light_cone := fun {x y} hx hy => by
    refine ⟨add_pos_of_pos_of_nonneg hx.1 (mul_nonneg hα hy.1.le), ?_⟩
    have hxy := forward_light_cone_inner_pos hx hy
    have hxx := hx.2
    have hyy := hy.2
    have hexp : minkowskiInner (x + α • y) (x + α • y) =
        minkowskiInner x x + 2 * α * minkowskiInner x y + α ^ 2 * minkowskiInner y y := by
      simp only [minkowskiInner_explicit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp]
    have h1 : 0 ≤ 2 * α * minkowskiInner x y := mul_nonneg (by linarith) hxy.le
    have h2 : 0 ≤ α ^ 2 * minkowskiInner y y := mul_nonneg (sq_nonneg α) hyy.le
    linarith
  intro j hj
  rcases p55_fin4_cases j with rfl | rfl | rfl | rfl
  · change (fun k => -((p56_zLeg1 α z 0 - p56_zLeg1 α z 1) k).im) ∈ forward_light_cone
    have hvec : (fun μ => -((p56_zLeg1 α z 0 - p56_zLeg1 α z 1) μ).im) = u 0 + α • u 2 := by
      ext μ; simp [p56_zLeg1, u, diffTuple4]; ring
    rw [hvec]; exact hsum (hu 0) (hu 2)
  · change (fun k => -((p56_zLeg1 α z 1 - p56_zLeg1 α z 2) k).im) ∈ forward_light_cone
    have hvec : (fun μ => -((p56_zLeg1 α z 1 - p56_zLeg1 α z 2) μ).im) = u 1 := by
      ext μ; simp [p56_zLeg1, u, diffTuple4]
    rw [hvec]; exact hu 1
  · change (fun k => -((p56_zLeg1 α z 2 - p56_zLeg1 α z 3) k).im) ∈ forward_light_cone
    have hvec : (fun μ => -((p56_zLeg1 α z 2 - p56_zLeg1 α z 3) μ).im) = u 2 + α • u 0 := by
      ext μ; simp [p56_zLeg1, u, diffTuple4]; ring
    rw [hvec]; exact hsum (hu 2) (hu 0)
  · omega

private def p56_typeC_invPoly (α : ℝ) (W : Fin 6 → ℂ) : Fin 6 → ℂ :=
  let a := (α : ℂ)
  ![W 0 + a ^ 2 * W 2 + a * (W 5 + W 1 - W 3 - W 4),
    W 1,
    W 2 + a ^ 2 * W 0 + a * (W 5 + W 1 - W 3 - W 4),
    W 3 + a ^ 2 * W 2 + a * (W 5 - W 3 - W 2),
    W 4 + a ^ 2 * W 0 + a * (W 5 - W 4 - W 0),
    (1 + a) ^ 2 * W 5 + a ^ 2 * W 1 - a * (1 + a) * (W 3 + W 4 - W 0 - W 2)]

private lemma p56_typeC_invPoly_zero (W : Fin 6 → ℂ) : p56_typeC_invPoly 0 W = W := by
  ext k; rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [p56_typeC_invPoly]

private lemma p56_continuous_typeC_invPoly_param (W : Fin 6 → ℂ) :
    Continuous (fun α : ℝ => p56_typeC_invPoly α W) := by
  refine continuous_pi fun k => ?_
  have hc : Continuous fun α : ℝ => (α : ℂ) := Complex.continuous_ofReal
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [p56_typeC_invPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact (continuous_const.add ((hc.pow 2).mul continuous_const)).add (hc.mul continuous_const)
  · exact continuous_const
  · exact (continuous_const.add ((hc.pow 2).mul continuous_const)).add (hc.mul continuous_const)
  · exact (continuous_const.add ((hc.pow 2).mul continuous_const)).add (hc.mul continuous_const)
  · exact (continuous_const.add ((hc.pow 2).mul continuous_const)).add (hc.mul continuous_const)
  · exact (((continuous_const.add hc).pow 2).mul continuous_const).add
      ((hc.pow 2).mul continuous_const) |>.sub
      ((hc.mul (continuous_const.add hc)).mul continuous_const)

private lemma p56_invariantMap4_zLeg1 (α : ℝ) (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 (p56_zLeg1 α z) = p56_typeC_invPoly α (invariantMap4 z) := by
  ext k
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [invariantMap4, complexMinkowskiSq_explicit, p56_zLeg1, p56_typeC_invPoly,
      diffTuple4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    ring

private lemma p56_typeC_invPoly_lipschitz {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (W W' : Fin 6 → ℂ) :
    dist (p56_typeC_invPoly α W) (p56_typeC_invPoly α W') ≤ 40 * dist W W' := by
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
  intro k
  have ha : ‖(α : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hα0] using hα1
  have h1a : ‖1 + (α : ℂ)‖ ≤ 2 := by
    have hn := norm_add_le (1 : ℂ) (α : ℂ)
    rw [norm_one] at hn
    linarith
  have hd : ∀ j : Fin 6, ‖W j - W' j‖ ≤ dist W W' := fun j => by
    simpa [Complex.dist_eq] using dist_le_pi_dist W W' j
  have hdnn : 0 ≤ dist W W' := dist_nonneg
  have ha2 : ‖(α : ℂ) ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg (α : ℂ)]
  have ha1a : ‖(α : ℂ) * (1 + (α : ℂ))‖ ≤ 2 := by
    rw [norm_mul]; exact (mul_le_mul ha h1a (norm_nonneg _) zero_le_one).trans (by norm_num)
  have h1a2 : ‖(1 + (α : ℂ)) ^ 2‖ ≤ 4 := by
    rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) h1a 2).trans (by norm_num)
  rw [Complex.dist_eq]
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [p56_typeC_invPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · have heq : W 0 + (α : ℂ) ^ 2 * W 2 + (α : ℂ) * (W 5 + W 1 - W 3 - W 4) -
        (W' 0 + (α : ℂ) ^ 2 * W' 2 + (α : ℂ) * (W' 5 + W' 1 - W' 3 - W' 4)) =
        (W 0 - W' 0) + (α : ℂ) ^ 2 * (W 2 - W' 2) + (α : ℂ) *
          ((W 5 - W' 5) + (W 1 - W' 1) - (W 3 - W' 3) - (W 4 - W' 4)) := by ring
    rw [heq]
    have htri := norm_add_le ((W 0 - W' 0) + (α : ℂ) ^ 2 * (W 2 - W' 2))
      ((α : ℂ) * ((W 5 - W' 5) + (W 1 - W' 1) - (W 3 - W' 3) - (W 4 - W' 4)))
    have h1 := norm_add_le (W 0 - W' 0) ((α : ℂ) ^ 2 * (W 2 - W' 2))
    have h2 : ‖(α : ℂ) ^ 2 * (W 2 - W' 2)‖ ≤ dist W W' := by
      rw [norm_mul]; exact (mul_le_mul ha2 (hd 2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 : ‖(α : ℂ) * ((W 5 - W' 5) + (W 1 - W' 1) - (W 3 - W' 3) - (W 4 - W' 4))‖ ≤
        4 * dist W W' := by
      rw [norm_mul]
      have h4 : ‖(W 5 - W' 5) + (W 1 - W' 1) - (W 3 - W' 3) - (W 4 - W' 4)‖ ≤ 4 * dist W W' := by
        calc _ ≤ ‖(W 5 - W' 5) + (W 1 - W' 1) - (W 3 - W' 3)‖ + ‖W 4 - W' 4‖ := norm_sub_le _ _
          _ ≤ ‖(W 5 - W' 5) + (W 1 - W' 1)‖ + ‖W 3 - W' 3‖ + ‖W 4 - W' 4‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ‖W 5 - W' 5‖ + ‖W 1 - W' 1‖ + ‖W 3 - W' 3‖ + ‖W 4 - W' 4‖ := by
            linarith [norm_add_le (W 5 - W' 5) (W 1 - W' 1)]
          _ ≤ 4 * dist W W' := by linarith [hd 5, hd 1, hd 3, hd 4]
      exact (mul_le_mul ha h4 (norm_nonneg _) zero_le_one).trans (by linarith)
    linarith [hd 0, hdnn]
  · exact (hd 1).trans (by linarith [hdnn])
  · have heq : W 2 + (α : ℂ) ^ 2 * W 0 + (α : ℂ) * (W 5 + W 1 - W 3 - W 4) -
        (W' 2 + (α : ℂ) ^ 2 * W' 0 + (α : ℂ) * (W' 5 + W' 1 - W' 3 - W' 4)) =
        (W 2 - W' 2) + (α : ℂ) ^ 2 * (W 0 - W' 0) + (α : ℂ) *
          ((W 5 - W' 5) + (W 1 - W' 1) - (W 3 - W' 3) - (W 4 - W' 4)) := by ring
    rw [heq]
    have htri := norm_add_le ((W 2 - W' 2) + (α : ℂ) ^ 2 * (W 0 - W' 0))
      ((α : ℂ) * ((W 5 - W' 5) + (W 1 - W' 1) - (W 3 - W' 3) - (W 4 - W' 4)))
    have h1 := norm_add_le (W 2 - W' 2) ((α : ℂ) ^ 2 * (W 0 - W' 0))
    have h2 : ‖(α : ℂ) ^ 2 * (W 0 - W' 0)‖ ≤ dist W W' := by
      rw [norm_mul]; exact (mul_le_mul ha2 (hd 0) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 : ‖(α : ℂ) * ((W 5 - W' 5) + (W 1 - W' 1) - (W 3 - W' 3) - (W 4 - W' 4))‖ ≤
        4 * dist W W' := by
      rw [norm_mul]
      have h4 : ‖(W 5 - W' 5) + (W 1 - W' 1) - (W 3 - W' 3) - (W 4 - W' 4)‖ ≤ 4 * dist W W' := by
        calc _ ≤ ‖(W 5 - W' 5) + (W 1 - W' 1) - (W 3 - W' 3)‖ + ‖W 4 - W' 4‖ := norm_sub_le _ _
          _ ≤ ‖(W 5 - W' 5) + (W 1 - W' 1)‖ + ‖W 3 - W' 3‖ + ‖W 4 - W' 4‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ‖W 5 - W' 5‖ + ‖W 1 - W' 1‖ + ‖W 3 - W' 3‖ + ‖W 4 - W' 4‖ := by
            linarith [norm_add_le (W 5 - W' 5) (W 1 - W' 1)]
          _ ≤ 4 * dist W W' := by linarith [hd 5, hd 1, hd 3, hd 4]
      exact (mul_le_mul ha h4 (norm_nonneg _) zero_le_one).trans (by linarith)
    linarith [hd 2, hdnn]
  · have heq : W 3 + (α : ℂ) ^ 2 * W 2 + (α : ℂ) * (W 5 - W 3 - W 2) -
        (W' 3 + (α : ℂ) ^ 2 * W' 2 + (α : ℂ) * (W' 5 - W' 3 - W' 2)) =
        (W 3 - W' 3) + (α : ℂ) ^ 2 * (W 2 - W' 2) + (α : ℂ) *
          ((W 5 - W' 5) - (W 3 - W' 3) - (W 2 - W' 2)) := by ring
    rw [heq]
    have htri := norm_add_le ((W 3 - W' 3) + (α : ℂ) ^ 2 * (W 2 - W' 2))
      ((α : ℂ) * ((W 5 - W' 5) - (W 3 - W' 3) - (W 2 - W' 2)))
    have h1 := norm_add_le (W 3 - W' 3) ((α : ℂ) ^ 2 * (W 2 - W' 2))
    have h2 : ‖(α : ℂ) ^ 2 * (W 2 - W' 2)‖ ≤ dist W W' := by
      rw [norm_mul]; exact (mul_le_mul ha2 (hd 2) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 : ‖(α : ℂ) * ((W 5 - W' 5) - (W 3 - W' 3) - (W 2 - W' 2))‖ ≤ 3 * dist W W' := by
      rw [norm_mul]
      have h4 : ‖(W 5 - W' 5) - (W 3 - W' 3) - (W 2 - W' 2)‖ ≤ 3 * dist W W' := by
        calc _ ≤ ‖(W 5 - W' 5) - (W 3 - W' 3)‖ + ‖W 2 - W' 2‖ := norm_sub_le _ _
          _ ≤ ‖W 5 - W' 5‖ + ‖W 3 - W' 3‖ + ‖W 2 - W' 2‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ 3 * dist W W' := by linarith [hd 5, hd 3, hd 2]
      exact (mul_le_mul ha h4 (norm_nonneg _) zero_le_one).trans (by linarith)
    linarith [hd 3, hdnn]
  · have heq : W 4 + (α : ℂ) ^ 2 * W 0 + (α : ℂ) * (W 5 - W 4 - W 0) -
        (W' 4 + (α : ℂ) ^ 2 * W' 0 + (α : ℂ) * (W' 5 - W' 4 - W' 0)) =
        (W 4 - W' 4) + (α : ℂ) ^ 2 * (W 0 - W' 0) + (α : ℂ) *
          ((W 5 - W' 5) - (W 4 - W' 4) - (W 0 - W' 0)) := by ring
    rw [heq]
    have htri := norm_add_le ((W 4 - W' 4) + (α : ℂ) ^ 2 * (W 0 - W' 0))
      ((α : ℂ) * ((W 5 - W' 5) - (W 4 - W' 4) - (W 0 - W' 0)))
    have h1 := norm_add_le (W 4 - W' 4) ((α : ℂ) ^ 2 * (W 0 - W' 0))
    have h2 : ‖(α : ℂ) ^ 2 * (W 0 - W' 0)‖ ≤ dist W W' := by
      rw [norm_mul]; exact (mul_le_mul ha2 (hd 0) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h3 : ‖(α : ℂ) * ((W 5 - W' 5) - (W 4 - W' 4) - (W 0 - W' 0))‖ ≤ 3 * dist W W' := by
      rw [norm_mul]
      have h4 : ‖(W 5 - W' 5) - (W 4 - W' 4) - (W 0 - W' 0)‖ ≤ 3 * dist W W' := by
        calc _ ≤ ‖(W 5 - W' 5) - (W 4 - W' 4)‖ + ‖W 0 - W' 0‖ := norm_sub_le _ _
          _ ≤ ‖W 5 - W' 5‖ + ‖W 4 - W' 4‖ + ‖W 0 - W' 0‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ 3 * dist W W' := by linarith [hd 5, hd 4, hd 0]
      exact (mul_le_mul ha h4 (norm_nonneg _) zero_le_one).trans (by linarith)
    linarith [hd 4, hdnn]
  · have heq : (1 + (α : ℂ)) ^ 2 * W 5 + (α : ℂ) ^ 2 * W 1 -
          (α : ℂ) * (1 + (α : ℂ)) * (W 3 + W 4 - W 0 - W 2) -
        ((1 + (α : ℂ)) ^ 2 * W' 5 + (α : ℂ) ^ 2 * W' 1 -
          (α : ℂ) * (1 + (α : ℂ)) * (W' 3 + W' 4 - W' 0 - W' 2)) =
        (1 + (α : ℂ)) ^ 2 * (W 5 - W' 5) + (α : ℂ) ^ 2 * (W 1 - W' 1) -
          (α : ℂ) * (1 + (α : ℂ)) *
            ((W 3 - W' 3) + (W 4 - W' 4) - (W 0 - W' 0) - (W 2 - W' 2)) := by ring
    rw [heq]
    have htri := norm_sub_le ((1 + (α : ℂ)) ^ 2 * (W 5 - W' 5) + (α : ℂ) ^ 2 * (W 1 - W' 1))
      ((α : ℂ) * (1 + (α : ℂ)) * ((W 3 - W' 3) + (W 4 - W' 4) - (W 0 - W' 0) - (W 2 - W' 2)))
    have h1 := norm_add_le ((1 + (α : ℂ)) ^ 2 * (W 5 - W' 5)) ((α : ℂ) ^ 2 * (W 1 - W' 1))
    have h2 : ‖(1 + (α : ℂ)) ^ 2 * (W 5 - W' 5)‖ ≤ 4 * dist W W' := by
      rw [norm_mul]; exact (mul_le_mul h1a2 (hd 5) (norm_nonneg _) (by norm_num))
    have h3 : ‖(α : ℂ) ^ 2 * (W 1 - W' 1)‖ ≤ dist W W' := by
      rw [norm_mul]; exact (mul_le_mul ha2 (hd 1) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h4 : ‖(α : ℂ) * (1 + (α : ℂ)) *
        ((W 3 - W' 3) + (W 4 - W' 4) - (W 0 - W' 0) - (W 2 - W' 2))‖ ≤ 8 * dist W W' := by
      rw [norm_mul]
      have h5 : ‖(W 3 - W' 3) + (W 4 - W' 4) - (W 0 - W' 0) - (W 2 - W' 2)‖ ≤ 4 * dist W W' := by
        calc _ ≤ ‖(W 3 - W' 3) + (W 4 - W' 4) - (W 0 - W' 0)‖ + ‖W 2 - W' 2‖ := norm_sub_le _ _
          _ ≤ ‖(W 3 - W' 3) + (W 4 - W' 4)‖ + ‖W 0 - W' 0‖ + ‖W 2 - W' 2‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ‖W 3 - W' 3‖ + ‖W 4 - W' 4‖ + ‖W 0 - W' 0‖ + ‖W 2 - W' 2‖ := by
            linarith [norm_add_le (W 3 - W' 3) (W 4 - W' 4)]
          _ ≤ 4 * dist W W' := by linarith [hd 3, hd 4, hd 0, hd 2]
      exact (mul_le_mul ha1a h5 (norm_nonneg _) (by norm_num)).trans (by linarith)
    linarith [hdnn]

private lemma p56_typeC_invPoly_ray_dist {c α : ℝ} (hc : c ∈ Set.Icc (39 / 10 : ℝ) 4)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    dist (p56_typeC_invPoly α (permInv4 (Equiv.swap 0 1) (symOppNeg4 c)))
      (permInv4 (Equiv.swap 0 1) (symOppNeg4 c)) ≤ 16 * α := by
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) hα0)]
  intro k
  have hUC : permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 c) =
      ![-1, -(c : ℂ), -1, -1, -1, -(c : ℂ)] := by ext j; fin_cases j <;> rfl
  rw [hUC, Complex.dist_eq]
  have hα2 : α ^ 2 ≤ α := by nlinarith [hα0, hα1]
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [p56_typeC_invPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · have heq : (-1 : ℂ) + (α : ℂ) ^ 2 * (-1) +
        (α : ℂ) * (-(c : ℂ) + -(c : ℂ) - (-1) - (-1)) - (-1) =
        -((α ^ 2 + α * (2 * c - 2) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hc.1, hα0])]
    nlinarith [hc.1, hc.2, hα0, hα2]
  · simp [hα0]
  · have heq : (-1 : ℂ) + (α : ℂ) ^ 2 * (-1) +
        (α : ℂ) * (-(c : ℂ) + -(c : ℂ) - (-1) - (-1)) - (-1) =
        -((α ^ 2 + α * (2 * c - 2) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hc.1, hα0])]
    nlinarith [hc.1, hc.2, hα0, hα2]
  · have heq : (-1 : ℂ) + (α : ℂ) ^ 2 * (-1) + (α : ℂ) * (-(c : ℂ) - (-1) - (-1)) - (-1) =
        -((α ^ 2 + α * (c - 2) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hc.1, hα0])]
    nlinarith [hc.1, hc.2, hα0, hα2]
  · have heq : (-1 : ℂ) + (α : ℂ) ^ 2 * (-1) + (α : ℂ) * (-(c : ℂ) - (-1) - (-1)) - (-1) =
        -((α ^ 2 + α * (c - 2) : ℝ) : ℂ) := by push_cast; ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hc.1, hα0])]
    nlinarith [hc.1, hc.2, hα0, hα2]
  · have heq : (1 + (α : ℂ)) ^ 2 * -(c : ℂ) + (α : ℂ) ^ 2 * -(c : ℂ) -
        (α : ℂ) * (1 + (α : ℂ)) * ((-1) + (-1) - (-1) - (-1)) - -(c : ℂ) =
        -((2 * c * α + 2 * c * α ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hc.1, hα0])]
    nlinarith [hc.1, hc.2, hα0, hα2]

private noncomputable def p56_xC4 (c α : ℝ) : Fin 4 → Fin 4 → ℝ :=
  let d := p55_realDiffs (p55_xSaddleR c ∘ Equiv.swap 0 1)
  let D0 := d 0 + α • d 2
  let D1 := d 1
  let D2 := d 2 + α • d 0
  ![D0 + D1 + D2, D1 + D2, D2, 0]

private lemma p56_coeReal_xC4 (c α : ℝ) :
    coeReal 4 (p56_xC4 c α) =
      p56_zLeg1 α (p55_coeRealCfg (p55_xSaddleR c ∘ Equiv.swap 0 1)) := by
  ext i μ
  rcases p55_fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [coeReal, p56_xC4, p56_zLeg1, diffTuple4, p55_coeRealCfg, p55_realDiffs]

private lemma p56_xC4_mem_jost {c α : ℝ} (hc1 : 2 < c) (hc2 : c ≤ 4) (hα : 0 < α) :
    p56_xC4 c α ∈ jost_points_n 4 := by
  let d := p55_realDiffs (p55_xSaddleR c ∘ Equiv.swap 0 1)
  let D0 := d 0 + α • d 2
  let D1 := d 1
  let D2 := d 2 + α • d 0
  let S : Set (Fin 4 → ℝ) := {v | ∃ l0 l1 l2 : ℝ, 0 ≤ l0 ∧ 0 ≤ l1 ∧ 0 ≤ l2 ∧
    l0 + l1 + l2 = 1 ∧ v = l0 • D0 + l1 • D1 + l2 • D2}
  have hS_conv : Convex ℝ S := by
    rintro x ⟨lx0, lx1, lx2, hlx0, hlx1, hlx2, hxs, rfl⟩
      y ⟨ly0, ly1, ly2, hly0, hly1, hly2, hys, rfl⟩ a b ha hb hab
    refine ⟨a * lx0 + b * ly0, a * lx1 + b * ly1, a * lx2 + b * ly2,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    ext μ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsub : jost_differences_n 4 (p56_xC4 c α) ⊆ S := by
    rintro _ ⟨i, hi, rfl⟩
    rcases p55_fin4_cases i with rfl | rfl | rfl | rfl
    · refine ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, ?_⟩
      ext μ; simp [p56_xC4, D0, D1, D2, d]
    · refine ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, ?_⟩
      ext μ; simp [p56_xC4, D0, D1, D2, d]
    · refine ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, ?_⟩
      ext μ; simp [p56_xC4, D0, D1, D2, d]
    · omega
  have h_hull : jost_convex_hull 4 (p56_xC4 c α) ⊆ S := convexHull_min hsub hS_conv
  have hg : ∀ j k : Fin 3,
      minkowskiInner (d j) (d k) =
        ![![-1, c / 2, 1 - c], ![c / 2, -c, c / 2], ![1 - c, c / 2, -1]] j k := by
    intro j k
    have h1 := congrArg Complex.re
      (p56_minkowskiInner_xSaddleR_perm (by linarith : 2 ≤ c) (Equiv.swap 0 1) j k)
    have hUC : permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 c) =
        ![-1, -(c : ℂ), -1, -1, -1, -(c : ℂ)] := by ext m; fin_cases m <;> rfl
    rw [hUC] at h1
    rw [← Complex.ofReal_re (minkowskiInner (d j) (d k)), h1]
    rcases p55_fin3_cases j with rfl | rfl | rfl <;>
      rcases p55_fin3_cases k with rfl | rfl | rfl <;>
      simp [gramMatrixOfInv4]
    all_goals ring
  intro v hv
  obtain ⟨l0, l1, l2, hl0, hl1, hl2, hsum, rfl⟩ := h_hull hv
  let μ0 : ℝ := l0 + α * l2
  let μ1 : ℝ := l1
  let μ2 : ℝ := α * l0 + l2
  have hvec : l0 • D0 + l1 • D1 + l2 • D2 = μ0 • d 0 + μ1 • d 1 + μ2 • d 2 := by
    ext κ; simp only [D0, D1, D2, μ0, μ1, μ2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  change minkowskiInner (l0 • D0 + l1 • D1 + l2 • D2) (l0 • D0 + l1 • D1 + l2 • D2) < 0
  rw [hvec]
  have hbil : minkowskiInner (μ0 • d 0 + μ1 • d 1 + μ2 • d 2) (μ0 • d 0 + μ1 • d 1 + μ2 • d 2) =
      -(μ0 - c / 2 * μ1 + μ2) ^ 2 - c * (4 - c) / 4 * μ1 ^ 2 - 2 * (c - 2) * μ0 * μ2 := by
    let w : Fin 3 → ℝ := ![μ0, μ1, μ2]
    have hw : μ0 • d 0 + μ1 • d 1 + μ2 • d 2 = ∑ j : Fin 3, w j • d j := by
      rw [Fin.sum_univ_three]; rfl
    rw [hw, p55_minkowskiInner_sum_left]
    have hsm : ∑ j : Fin 3, w j * minkowskiInner (d j) (∑ k : Fin 3, w k • d k) =
        ∑ j : Fin 3, ∑ k : Fin 3, w j * w k * minkowskiInner (d j) (d k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [p55_minkowskiInner_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsm, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hg, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  rw [hbil]
  have hμ0 : 0 ≤ μ0 := by dsimp [μ0]; nlinarith
  have hμ2 : 0 ≤ μ2 := by dsimp [μ2]; nlinarith
  have hterm1 : 0 ≤ (μ0 - c / 2 * μ1 + μ2) ^ 2 := sq_nonneg _
  have hterm2 : 0 ≤ c * (4 - c) / 4 * μ1 ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) (sq_nonneg _)
  by_cases h02 : l0 + l2 = 0
  · have hl0' : l0 = 0 := by linarith
    have hl2' : l2 = 0 := by linarith
    have hl1' : l1 = 1 := by linarith
    have hμ0' : μ0 = 0 := by dsimp [μ0]; rw [hl0', hl2']; ring
    have hμ2' : μ2 = 0 := by dsimp [μ2]; rw [hl0', hl2']; ring
    have hμ1' : μ1 = 1 := hl1'
    rw [hμ0', hμ1', hμ2']
    nlinarith [hc1, hterm2]
  · have hpos : 0 < l0 + l2 := lt_of_le_of_ne (add_nonneg hl0 hl2) (Ne.symm h02)
    have hμ0_pos : 0 < μ0 := by
      dsimp [μ0]
      rcases lt_or_eq_of_le hl0 with h0p | rfl
      · linarith [mul_nonneg hα.le hl2]
      · have : 0 < l2 := by linarith
        linarith [mul_pos hα this]
    have hμ2_pos : 0 < μ2 := by
      dsimp [μ2]
      rcases lt_or_eq_of_le hl2 with h2p | rfl
      · linarith [mul_nonneg hα.le hl0]
      · have : 0 < l0 := by linarith
        linarith [mul_pos hα this]
    have hterm3 : 0 < 2 * (c - 2) * μ0 * μ2 :=
      mul_pos (mul_pos (by linarith) hμ0_pos) hμ2_pos
    linarith

private lemma p56_typeC_invPoly_ray_mem_ext {c α : ℝ} (hc1 : 2 < c) (hc2 : c ≤ 4) (hα : 0 < α) :
    p56_typeC_invPoly α (permInv4 (Equiv.swap 0 1) (symOppNeg4 c)) ∈ invariantExtendedTube4 := by
  have hjost : coeReal 4 (p56_xC4 c α) ∈ extended_tube_n 4 :=
    (jost_theorem 4 (p56_xC4 c α) (by norm_num)).mp (p56_xC4_mem_jost hc1 hc2 hα)
  have himg : invariantMap4 (coeReal 4 (p56_xC4 c α)) ∈ invariantExtendedTube4 := ⟨_, hjost, rfl⟩
  have hperm : p55_coeRealCfg (p55_xSaddleR c ∘ Equiv.swap 0 1) =
      p55_coeRealCfg (p55_xSaddleR c) ∘ Equiv.swap 0 1 := rfl
  rw [p56_coeReal_xC4, p56_invariantMap4_zLeg1, hperm, invariantMap4_perm,
    p55_invariantMap4_xSaddleR (by linarith)] at himg
  exact himg

private lemma p56_continuous_typeC_invPoly_comp (α : ℝ) {f : ℝ → Fin 6 → ℂ}
    (hf : Continuous f) : Continuous (fun c => p56_typeC_invPoly α (f c)) := by
  refine continuous_pi fun k => ?_
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [p56_typeC_invPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact (((continuous_apply 0).comp hf).add
      (continuous_const.mul ((continuous_apply 2).comp hf))).add
      (continuous_const.mul ((((continuous_apply 5).comp hf).add
        ((continuous_apply 1).comp hf)).sub ((continuous_apply 3).comp hf) |>.sub
        ((continuous_apply 4).comp hf)))
  · exact (continuous_apply 1).comp hf
  · exact (((continuous_apply 2).comp hf).add
      (continuous_const.mul ((continuous_apply 0).comp hf))).add
      (continuous_const.mul ((((continuous_apply 5).comp hf).add
        ((continuous_apply 1).comp hf)).sub ((continuous_apply 3).comp hf) |>.sub
        ((continuous_apply 4).comp hf)))
  · exact (((continuous_apply 3).comp hf).add
      (continuous_const.mul ((continuous_apply 2).comp hf))).add
      (continuous_const.mul ((((continuous_apply 5).comp hf).sub
        ((continuous_apply 3).comp hf)).sub ((continuous_apply 2).comp hf)))
  · exact (((continuous_apply 4).comp hf).add
      (continuous_const.mul ((continuous_apply 0).comp hf))).add
      (continuous_const.mul ((((continuous_apply 5).comp hf).sub
        ((continuous_apply 4).comp hf)).sub ((continuous_apply 0).comp hf)))
  · exact ((continuous_const.mul ((continuous_apply 5).comp hf)).add
      (continuous_const.mul ((continuous_apply 1).comp hf))).sub
      (continuous_const.mul ((((continuous_apply 3).comp hf).add
        ((continuous_apply 4).comp hf)).sub ((continuous_apply 0).comp hf) |>.sub
        ((continuous_apply 2).comp hf)))

private lemma p56_exists_typeC_slide_four (R_target : ℝ) (hRt : 0 < R_target) :
    ∃ δC : ℝ, 0 < δC ∧
      ∀ z ∈ forward_tube_n 4,
        dist (invariantMap4 z) (permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4))
          (symOppNeg4 4)) < δC →
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 4) ∧
          γ 4 = invariantMap4 z ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) 4,
            γ c ∈ invariantExtendedTube4 ∧
            dist (γ c) (permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 c)) <
              R_target := by
  let WC : ℝ → Fin 6 → ℂ := fun c => permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 c)
  let α₀ : ℝ := min (1 / 2) (R_target / 100)
  have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (by positivity)
  have hα₀_le1 : α₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hα₀_R : α₀ ≤ R_target / 100 := min_le_right _ _
  let η : ℝ := min (1 / 40) (R_target / 8)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 40 := min_le_left _ _
  have hη_R : η ≤ R_target / 8 := min_le_right _ _
  let c₁ : ℝ := 4 - η
  let c₂ : ℝ := 4 - 2 * η
  have hc_ord : 39 / 10 < c₂ := by dsimp [c₂]; linarith
  have hc₂₁ : c₂ < c₁ := by dsimp [c₁, c₂]; linarith
  have hc₁₄ : c₁ < 4 := by dsimp [c₁]; linarith
  let pJ : Fin 6 → ℂ := p56_typeC_invPoly α₀ (WC 4)
  have hpJ : pJ ∈ invariantExtendedTube4 :=
    p56_typeC_invPoly_ray_mem_ext (by norm_num) le_rfl hα₀_pos
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_invariantExtendedTube4 pJ hpJ
  let ρ_J : ℝ := min ρ₀ (R_target / 4)
  have hρJ_pos : 0 < ρ_J := lt_min hρ₀_pos (by positivity)
  have hρJ_sub : Metric.ball pJ ρ_J ⊆ invariantExtendedTube4 :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hρ₀_sub
  let δC : ℝ := min (ρ_J / 40) (R_target / 200)
  have hδC_pos : 0 < δC := lt_min (by positivity) (by positivity)
  refine ⟨δC, hδC_pos, fun z hz hdist => ?_⟩
  let W₀ : Fin 6 → ℂ := invariantMap4 z
  have hW₀_ρ : dist W₀ (WC 4) < ρ_J / 40 := hdist.trans_le (min_le_left _ _)
  have hW₀_R : dist W₀ (WC 4) < R_target / 200 := hdist.trans_le (min_le_right _ _)
  let ψ : ℝ → ℝ := fun c =>
    39 / 10 + (c - 39 / 10) * (4 - 39 / 10) / (c₂ - 39 / 10)
  let s_fun : ℝ → ℝ := fun c => (c₁ - c) / η
  let g₃ : ℝ → Fin 6 → ℂ := fun c => p56_typeC_invPoly α₀ (WC (ψ c))
  let g₂ : ℝ → Fin 6 → ℂ := fun c =>
    (((1 - s_fun c : ℝ) : ℂ) • p56_typeC_invPoly α₀ W₀) +
      (((s_fun c : ℝ) : ℂ) • pJ)
  let g₁ : ℝ → Fin 6 → ℂ := fun c => p56_typeC_invPoly (α₀ * (4 - c) / η) W₀
  let γ : ℝ → Fin 6 → ℂ := fun c => if c ≤ c₂ then g₃ c else if c ≤ c₁ then g₂ c else g₁ c
  have hc2_39 : c₂ - 39 / 10 ≠ 0 := by linarith
  have hψ_c2 : ψ c₂ = 4 := by
    dsimp [ψ]; rw [mul_comm (c₂ - 39 / 10), mul_div_cancel_right₀ _ hc2_39]; ring
  have hg₃_c2 : g₃ c₂ = pJ := by dsimp [g₃]; rw [hψ_c2]
  have hs_c2 : s_fun c₂ = 1 := by
    dsimp [s_fun, c₁, c₂]
    rw [div_eq_one_iff_eq hη_pos.ne']
    ring
  have hs_c1 : s_fun c₁ = 0 := by dsimp [s_fun]; ring
  have hg₂_c2 : g₂ c₂ = pJ := by dsimp [g₂]; rw [hs_c2]; simp
  have hg₂_c1 : g₂ c₁ = g₁ c₁ := by
    have ha : α₀ * (4 - c₁) / η = α₀ := by dsimp [c₁]; field_simp [hη_pos.ne']; ring
    dsimp [g₂, g₁]; rw [hs_c1, ha]; simp
  have hcont_WC : Continuous WC :=
    (continuous_permInv4 _).comp p56_continuous_symOppNeg4
  have hcont_ψ : Continuous ψ :=
    continuous_const.add
      (((continuous_id.sub continuous_const).mul continuous_const).div_const _)
  have hcont_g₃ : Continuous g₃ :=
    p56_continuous_typeC_invPoly_comp α₀ (hcont_WC.comp hcont_ψ)
  have hcont_s : Continuous s_fun := (continuous_const.sub continuous_id).div_const η
  have hcont_g₂ : Continuous g₂ :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub hcont_s)).smul continuous_const).add
      ((Complex.continuous_ofReal.comp hcont_s).smul continuous_const)
  have hcont_g₁ : Continuous g₁ :=
    (p56_continuous_typeC_invPoly_param W₀).comp
      ((continuous_const.mul (continuous_const.sub continuous_id)).div_const η)
  have hcont_right : Continuous (fun c => if c ≤ c₁ then g₂ c else g₁ c) :=
    hcont_g₂.if_le hcont_g₁ continuous_id continuous_const fun c hc => by rw [hc, hg₂_c1]
  have hcont_γ : Continuous γ :=
    hcont_g₃.if_le hcont_right continuous_id continuous_const fun c hc => by
      rw [hc, ite_eq_left hc₂₁.le, hg₃_c2, hg₂_c2]
  refine ⟨γ, hcont_γ.continuousOn, ?_, fun c hc => ?_⟩
  · have hn2 : ¬ ((4 : ℝ) ≤ c₂) := by linarith
    have hn1 : ¬ ((4 : ℝ) ≤ c₁) := by linarith
    dsimp [γ]; rw [ite_eq_right hn2, ite_eq_right hn1]
    dsimp [g₁]; rw [sub_self, mul_zero, zero_div, p56_typeC_invPoly_zero]
  · have h_end : dist pJ (WC 4) ≤ 16 * α₀ :=
      p56_typeC_invPoly_ray_dist ⟨by norm_num, le_rfl⟩ hα₀_pos.le hα₀_le1
    have h_dist_W0_pJ : dist (p56_typeC_invPoly α₀ W₀) pJ < ρ_J := by
      have hlip := p56_typeC_invPoly_lipschitz hα₀_pos.le hα₀_le1 W₀ (WC 4)
      nlinarith
    rcases le_or_gt c c₂ with hle2 | hgt2
    · have hγc : γ c = g₃ c := by dsimp [γ]; rw [ite_eq_left hle2]
      rw [hγc]
      have hψ_mem : ψ c ∈ Set.Icc (39 / 10 : ℝ) 4 := by
        dsimp [ψ]
        have hd : 0 < c₂ - 39 / 10 := by linarith
        refine ⟨?_, ?_⟩
        · have hnn : 0 ≤ (c - 39 / 10) * (4 - 39 / 10) / (c₂ - 39 / 10) :=
            div_nonneg (mul_nonneg (by linarith [hc.1]) (by norm_num)) hd.le
          linarith
        · have hmul : (c - 39 / 10) * (4 - 39 / 10) ≤ (c₂ - 39 / 10) * (4 - 39 / 10) :=
            mul_le_mul_of_nonneg_right (sub_le_sub_right hle2 _) (by norm_num)
          have hdiv : (c - 39 / 10) * (4 - 39 / 10) / (c₂ - 39 / 10) ≤ 4 - 39 / 10 := by
            rw [div_le_iff₀ hd]; linarith
          linarith
      refine ⟨p56_typeC_invPoly_ray_mem_ext (by linarith [hψ_mem.1]) hψ_mem.2 hα₀_pos, ?_⟩
      have h1 : dist (g₃ c) (WC (ψ c)) ≤ 16 * α₀ :=
        p56_typeC_invPoly_ray_dist hψ_mem hα₀_pos.le hα₀_le1
      have h2 : dist (WC (ψ c)) (WC c) = |ψ c - c| := by
        dsimp [WC]; rw [p55_dist_permInv4_eq, p56_dist_symOppNeg4]
      have h3 : |ψ c - c| ≤ 2 * η := by
        have hd : 0 < c₂ - 39 / 10 := by linarith
        have hdiff : ψ c - c = (c - 39 / 10) * (4 - c₂) / (c₂ - 39 / 10) := by
          rw [eq_div_iff hd.ne']
          dsimp [ψ]
          rw [sub_mul, add_mul, div_mul_cancel₀ _ hd.ne']
          ring
        have hnn : 0 ≤ ψ c - c := by
          rw [hdiff]; exact div_nonneg (mul_nonneg (by linarith [hc.1]) (by linarith)) hd.le
        rw [abs_of_nonneg hnn, hdiff, div_le_iff₀ hd]
        have hm : (c - 39 / 10) * (4 - c₂) ≤ (c₂ - 39 / 10) * (4 - c₂) :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right hle2 _) (by linarith)
        have h4c2 : 4 - c₂ = 2 * η := by dsimp [c₂]; ring
        linarith
      linarith [dist_triangle (g₃ c) (WC (ψ c)) (WC c)]
    · rcases le_or_gt c c₁ with hle1 | hgt1
      · have hγc : γ c = g₂ c := by dsimp [γ]; rw [ite_eq_right hgt2.not_ge, ite_eq_left hle1]
        rw [hγc]
        have hs0 : 0 ≤ s_fun c := div_nonneg (by linarith) hη_pos.le
        have hs1 : s_fun c ≤ 1 := by
          dsimp [s_fun]; rw [div_le_one hη_pos]; dsimp [c₁, c₂] at *; linarith
        have hg₂_mem : g₂ c ∈ Metric.ball pJ ρ_J := by
          have hdiff : g₂ c - pJ =
              ((1 - s_fun c : ℝ) : ℂ) • (p56_typeC_invPoly α₀ W₀ - pJ) := by
            ext k; dsimp [g₂]; push_cast; ring
          rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          calc (1 - s_fun c) * ‖p56_typeC_invPoly α₀ W₀ - pJ‖
              = (1 - s_fun c) * dist (p56_typeC_invPoly α₀ W₀) pJ := by rw [dist_eq_norm]
            _ ≤ 1 * dist (p56_typeC_invPoly α₀ W₀) pJ :=
                mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
            _ < ρ_J := by simpa using h_dist_W0_pJ
        refine ⟨hρJ_sub hg₂_mem, ?_⟩
        have hdWC : dist (WC 4) (WC c) = |4 - c| := by
          dsimp [WC]; rw [p55_dist_permInv4_eq, p56_dist_symOppNeg4]
        have h4c : |4 - c| ≤ 2 * η := by
          rw [abs_of_nonneg (by linarith [hc.2])]; dsimp [c₂] at *; linarith
        have htri1 := dist_triangle (g₂ c) pJ (WC 4)
        have htri2 := dist_triangle (g₂ c) (WC 4) (WC c)
        have hg2J : dist (g₂ c) pJ < ρ_J := Metric.mem_ball.mp hg₂_mem
        have hρJ_R : ρ_J ≤ R_target / 4 := min_le_right _ _
        linarith
      · have hγc : γ c = g₁ c := by
          dsimp [γ]; rw [ite_eq_right hgt2.not_ge, ite_eq_right hgt1.not_ge]
        rw [hγc]
        let a := α₀ * (4 - c) / η
        have ha0 : 0 ≤ a := div_nonneg (mul_nonneg hα₀_pos.le (by linarith [hc.2])) hη_pos.le
        have ha1 : a ≤ α₀ := by
          have hm : α₀ * (4 - c) ≤ α₀ * η :=
            mul_le_mul_of_nonneg_left (by dsimp [c₁] at hgt1; linarith) hα₀_pos.le
          dsimp [a]; rw [div_le_iff₀ hη_pos]; linarith
        have ha_le1 : a ≤ 1 := ha1.trans hα₀_le1
        have hmem_ext : g₁ c ∈ invariantExtendedTube4 := by
          rw [invariantExtendedTube4_eq_image_forward_tube]
          exact ⟨p56_zLeg1 a z, p56_zLeg1_mem_forward_tube ha0 hz, p56_invariantMap4_zLeg1 a z⟩
        refine ⟨hmem_ext, ?_⟩
        have h1 : dist (g₁ c) (p56_typeC_invPoly a (WC 4)) ≤ 40 * dist W₀ (WC 4) :=
          p56_typeC_invPoly_lipschitz ha0 ha_le1 W₀ (WC 4)
        have h2 : dist (p56_typeC_invPoly a (WC 4)) (WC 4) ≤ 16 * a :=
          p56_typeC_invPoly_ray_dist ⟨by norm_num, le_rfl⟩ ha0 ha_le1
        have h3 : dist (WC 4) (WC c) = |4 - c| := by
          dsimp [WC]; rw [p55_dist_permInv4_eq, p56_dist_symOppNeg4]
        have h4c : |4 - c| ≤ η := by
          rw [abs_of_nonneg (by linarith [hc.2])]; dsimp [c₁] at hgt1; linarith
        have htri1 := dist_triangle (g₁ c) (p56_typeC_invPoly a (WC 4)) (WC 4)
        have htri2 := dist_triangle (g₁ c) (WC 4) (WC c)
        linarith

private lemma p56_exists_twelve_branch_slide_ge_four
    {c₀ : ℝ} (hc₀ : 4 ≤ c₀) (R_target : ℝ) (hRt : 0 < R_target) :
    ∃ r_slide : ℝ, 0 < r_slide ∧
      ∀ W ∈ Metric.ball (symOppNeg4 c₀) r_slide ∩ invariantPermutedTube4,
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) c₀) ∧
          γ c₀ = W ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀,
            γ c ∈ invariantPermutedTube4 ∧ dist (γ c) (symOppNeg4 c) < R_target := by
  rcases eq_or_lt_of_le hc₀ with rfl | hgt
  · refine p56_exists_twelve_branch_of_three_branches (fun R hR => ?_) R_target hRt
    obtain ⟨δA, δB, hδA_pos, hδB_pos, hfnA, hfnB⟩ :=
      p56_exists_branchAB_slide_ge_four le_rfl R hR
    obtain ⟨δC, hδC_pos, hfnC⟩ := p56_exists_typeC_slide_four R hR
    exact ⟨δA, δB, δC, hδA_pos, hδB_pos, hδC_pos, hfnA, hfnB, hfnC⟩
  · exact p56_exists_twelve_branch_slide_of_four_lt hgt R_target hRt

private lemma p56_ball_symOppNeg4_subset_cut {c₀ r : ℝ} (hc₀ : 1 ≤ c₀) (hr : r ≤ 1 / 2) :
    Metric.ball (symOppNeg4 c₀) r ⊆ invariantCutDomain4 := by
  intro W hW k hk
  have hk_re : 0 ≤ (W k).re := hk.2
  have hdist : dist (W k) (symOppNeg4 c₀ k) < 1 / 2 :=
    (dist_le_pi_dist W (symOppNeg4 c₀) k).trans_lt ((Metric.mem_ball.mp hW).trans_le hr)
  have hre_diff : (W k).re - (symOppNeg4 c₀ k).re < 1 / 2 := by
    have h1 : (W k - symOppNeg4 c₀ k).re < 1 / 2 :=
      (Complex.re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hdist)
    simpa [Complex.sub_re] using h1
  have hsym_le : (symOppNeg4 c₀ k).re ≤ -1 := by
    rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [symOppNeg4] <;> linarith
  linarith

private lemma p56_exists_local_ball_extension
    {c₀ : ℝ} (hc₀ : 4 ≤ c₀) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧
      Metric.ball (symOppNeg4 c₀) r₀ ⊆ invariantCutDomain4 ∧
      ∀ f : (Fin 6 → ℂ) → ℂ, DifferentiableOn ℂ f invariantPermutedTube4 →
        ∃ G_loc : (Fin 6 → ℂ) → ℂ,
          DifferentiableOn ℂ G_loc (Metric.ball (symOppNeg4 c₀) r₀) ∧
          Set.EqOn G_loc f (Metric.ball (symOppNeg4 c₀) r₀ ∩ invariantPermutedTube4) := by
  obtain ⟨R_seg, R_int, hRseg_pos, hRint_pos, hRint_le, hB39_sub, hVW_ext⟩ :=
    p56_exists_sectionVW_package hc₀
  obtain ⟨r_slide, hrslide_pos, hslide_fn⟩ :=
    p56_exists_twelve_branch_slide_ge_four hc₀ R_int hRint_pos
  let r₀ : ℝ := min (1 / 2) (min r_slide R_seg)
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (lt_min hrslide_pos hRseg_pos)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_slide : r₀ ≤ r_slide := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_seg : r₀ ≤ R_seg := (min_le_right _ _).trans (min_le_right _ _)
  let U_seg : Set (Fin 6 → ℂ) :=
    ⋃ c ∈ Set.Icc (39 / 10 : ℝ) c₀, Metric.ball (symOppNeg4 c) R_seg
  have hUseg_open : IsOpen U_seg := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hc0_mem : c₀ ∈ Set.Icc (39 / 10 : ℝ) c₀ := ⟨by linarith only [hc₀], le_rfl⟩
  have hB0_sub_Useg : Metric.ball (symOppNeg4 c₀) r₀ ⊆ U_seg := fun W hW =>
    Set.mem_iUnion₂.mpr ⟨c₀, hc0_mem, Metric.ball_subset_ball hr₀_seg hW⟩
  refine ⟨r₀, hr₀_pos, hr₀_half, p56_ball_symOppNeg4_subset_cut (by linarith only [hc₀]) hr₀_half,
    ?_⟩
  intro f hf
  obtain ⟨G_loc, hG_diff, hG_eq39⟩ := hVW_ext f hf
  refine ⟨G_loc, hG_diff.mono hB0_sub_Useg, fun W hW => ?_⟩
  have hW_slide : W ∈ Metric.ball (symOppNeg4 c₀) r_slide ∩ invariantPermutedTube4 :=
    ⟨Metric.ball_subset_ball hr₀_slide hW.1, hW.2⟩
  obtain ⟨γ, hγ_cont, hγ_top, hγ_prop⟩ := hslide_fn W hW_slide
  let O : Set (Fin 6 → ℂ) := U_seg ∩ invariantPermutedTube4
  have hO_open : IsOpen O := hUseg_open.inter isOpen_invariantPermutedTube4
  let K : Set (Fin 6 → ℂ) := connectedComponentIn O (γ (39 / 10))
  have h39_mem : (39 / 10 : ℝ) ∈ Set.Icc (39 / 10 : ℝ) c₀ := ⟨le_rfl, by linarith only [hc₀]⟩
  have hγ_sub_O : γ '' Set.Icc (39 / 10 : ℝ) c₀ ⊆ O := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨hpet, hdist⟩ := hγ_prop c hc
    exact ⟨Set.mem_iUnion₂.mpr ⟨c, hc, Metric.mem_ball.mpr (hdist.trans_le hRint_le)⟩, hpet⟩
  have hγ_sub_K : γ '' Set.Icc (39 / 10 : ℝ) c₀ ⊆ K :=
    (isPreconnected_Icc.image γ hγ_cont).subset_connectedComponentIn ⟨39 / 10, h39_mem, rfl⟩
      hγ_sub_O
  have hW_K : W ∈ K := by rw [← hγ_top]; exact hγ_sub_K ⟨c₀, hc0_mem, rfl⟩
  have hB39_K : Metric.ball (symOppNeg4 (39 / 10)) R_int ⊆ K :=
    (convex_ball (symOppNeg4 (39 / 10)) R_int).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball.mpr (hγ_prop (39 / 10) h39_mem).2) hB39_sub
  have hK_open : IsOpen K := by
    rw [isOpen_iff_forall_mem_open]
    intro V hV
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
      Metric.isOpen_iff.mp hO_open V (connectedComponentIn_subset O _ hV)
    refine ⟨Metric.ball V ρ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hρ_pos⟩
    have hV_sub : Metric.ball V ρ ⊆ connectedComponentIn O V :=
      (convex_ball V ρ).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hρ_pos) hρ_sub
    rwa [← connectedComponentIn_eq hV] at hV_sub
  have hK_sub_O : K ⊆ O := connectedComponentIn_subset O _
  have hK_pre : IsPreconnected K := isPreconnected_connectedComponentIn
  have hG_K : DifferentiableOn ℂ G_loc K :=
    hG_diff.mono (hK_sub_O.trans Set.inter_subset_left)
  have hf_K : DifferentiableOn ℂ f K :=
    hf.mono (hK_sub_O.trans Set.inter_subset_right)
  exact holomorphicExtensionC_unique hK_open hK_pre Metric.isOpen_ball
    (Metric.nonempty_ball.mpr hRint_pos) hB39_K hG_K hf_K hG_eq39 (fun _ _ => rfl) hW_K

private lemma p56_symOppNeg4_balls_inter_nonempty_pet {c₁ c₂ r₁ r₂ : ℝ}
    (hc₁ : 4 ≤ c₁) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₁_le : r₁ ≤ 1 / 2)
    (hne : (Metric.ball (symOppNeg4 c₁) r₁ ∩ Metric.ball (symOppNeg4 c₂) r₂).Nonempty) :
    (Metric.ball (symOppNeg4 c₁) r₁ ∩ Metric.ball (symOppNeg4 c₂) r₂ ∩
      invariantPermutedTube4).Nonempty := by
  obtain ⟨W₀, hW1, hW2⟩ := hne
  have h12 : |c₁ - c₂| < r₁ + r₂ := by
    rw [← p56_dist_symOppNeg4 c₁ c₂]
    exact (dist_triangle _ W₀ _).trans_lt
      (add_lt_add (Metric.mem_ball'.mp hW1) (Metric.mem_ball.mp hW2))
  let lo : ℝ := max (c₁ - r₁) (c₂ - r₂)
  let hi : ℝ := min (c₁ + r₁) (c₂ + r₂)
  have hlo_lt_hi : lo < hi := by
    obtain ⟨h1, h2⟩ := abs_lt.mp h12
    dsimp [lo, hi]
    exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  let c_mid : ℝ := (lo + hi) / 2
  have h_mid1 : c_mid ∈ Metric.ball c₁ r₁ := by
    have hlo : c₁ - r₁ ≤ lo := le_max_left _ _
    have hhi : hi ≤ c₁ + r₁ := min_le_left _ _
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [c_mid]
    constructor <;> linarith
  have h_mid2 : c_mid ∈ Metric.ball c₂ r₂ := by
    have hlo : c₂ - r₂ ≤ lo := le_max_right _ _
    have hhi : hi ≤ c₂ + r₂ := min_le_right _ _
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [c_mid]
    constructor <;> linarith
  have hsym_mem : symOppNeg4 c_mid ∈
      Metric.ball (symOppNeg4 c₁) r₁ ∩ Metric.ball (symOppNeg4 c₂) r₂ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, p56_dist_symOppNeg4]; simpa [Real.dist_eq] using h_mid1
    · rw [Metric.mem_ball, p56_dist_symOppNeg4]; simpa [Real.dist_eq] using h_mid2
  have hc_mid_ge : 2 ≤ c_mid := by
    have hlo : c₁ - r₁ ≤ lo := le_max_left _ _
    dsimp only [c_mid]
    linarith
  have hcl_br : symOppNeg4 c_mid ∈ closure (invariantExtendedTubeBranch4 0) :=
    Set.mem_iInter.mp (symOppNeg4_mem_iInter_closure_branch hc_mid_ge) 0
  have hbr0_sub : invariantExtendedTubeBranch4 0 ⊆ invariantPermutedTube4 := by
    rw [invariantPermutedTube4_eq_union_twelve_branches]
    exact Set.subset_iUnion _ 0
  have hcl_pet : symOppNeg4 c_mid ∈ closure invariantPermutedTube4 :=
    closure_mono hbr0_sub hcl_br
  exact mem_closure_iff_nhds.mp hcl_pet _
    ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds hsym_mem)

private lemma p56_isConnected_union_iUnion_of_inter {α ι : Type*} [TopologicalSpace α]
    [Nonempty ι] {D : Set α} {A : ι → Set α} (hD : IsConnected D)
    (hA : ∀ i, IsPreconnected (A i)) (h_inter : ∀ i, (D ∩ A i).Nonempty) :
    IsConnected (D ∪ ⋃ i, A i) := by
  obtain ⟨d₀, hd₀⟩ := hD.nonempty
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨⟨d₀, Or.inl hd₀⟩, ?_⟩
  have h_eq : D ∪ ⋃ i, A i = ⋃ i, (D ∪ A i) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact Set.mem_iUnion.mpr ⟨i₀, Or.inl hx⟩
      · rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hi | hi⟩
      · exact Or.inl hi
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi⟩)
  rw [h_eq]
  refine isPreconnected_iUnion ?_ fun i => hD.isPreconnected.union' (h_inter i) (hA i)
  exact ⟨d₀, Set.mem_iInter.mpr fun _ => Or.inl hd₀⟩

private lemma p56_symOppNeg4_ball_inter_nonempty_pet {c : ℝ} (hc : 2 ≤ c) {r : ℝ} (hr : 0 < r) :
    (invariantPermutedTube4 ∩ Metric.ball (symOppNeg4 c) r).Nonempty := by
  have hcl0 : symOppNeg4 c ∈ closure (invariantExtendedTubeBranch4 0) :=
    Set.mem_iInter.mp (symOppNeg4_mem_iInter_closure_branch hc) 0
  have hbr0_sub : invariantExtendedTubeBranch4 0 ⊆ invariantPermutedTube4 := by
    rw [invariantPermutedTube4_eq_union_twelve_branches]
    exact Set.subset_iUnion _ 0
  have hcl : symOppNeg4 c ∈ closure invariantPermutedTube4 := closure_mono hbr0_sub hcl0
  rw [Set.inter_comm]
  exact mem_closure_iff_nhds.mp hcl _ (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))

theorem exists_fourPoint_holomorphicExtension_all_symOppNeg4 :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      IsAnalyticExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      (∀ c : ℝ, 0 < c → symOppNeg4 c ∈ Ω) ∧
      ∀ c : ℝ, 4 ≤ c →
        symOppNeg4 c ∈
          (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4 := by
  let P := { c : ℝ // 4 ≤ c }
  have h_loc := fun p : P => p56_exists_local_ball_extension p.2
  let r : P → ℝ := fun p => (h_loc p).choose
  have hr_pos : ∀ p, 0 < r p := fun p => (h_loc p).choose_spec.1
  have hr_le : ∀ p, r p ≤ 1 / 2 := fun p => (h_loc p).choose_spec.2.1
  have hcut : ∀ p, Metric.ball (symOppNeg4 p.1) (r p) ⊆ invariantCutDomain4 :=
    fun p => (h_loc p).choose_spec.2.2.1
  have hext : ∀ p (f : (Fin 6 → ℂ) → ℂ), DifferentiableOn ℂ f invariantPermutedTube4 →
      ∃ G_loc : (Fin 6 → ℂ) → ℂ,
        DifferentiableOn ℂ G_loc (Metric.ball (symOppNeg4 p.1) (r p)) ∧
        Set.EqOn G_loc f (Metric.ball (symOppNeg4 p.1) (r p) ∩ invariantPermutedTube4) :=
    fun p => (h_loc p).choose_spec.2.2.2
  let B : P → Set (Fin 6 → ℂ) := fun p => Metric.ball (symOppNeg4 p.1) (r p)
  let Ω : Set (Fin 6 → ℂ) := invariantPermutedTube4 ∪ ⋃ p : P, B p
  have hΩ_open : IsOpen Ω :=
    isOpen_invariantPermutedTube4.union (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have : Nonempty P := ⟨⟨4, le_rfl⟩⟩
  have hΩ_conn : IsConnected Ω :=
    p56_isConnected_union_iUnion_of_inter isConnected_invariantPermutedTube4
      (fun p => (convex_ball (symOppNeg4 p.1) (r p)).isPreconnected)
      (fun p => p56_symOppNeg4_ball_inter_nonempty_pet (by linarith [p.2]) (hr_pos p))
  have hΩ_cut : Ω ⊆ invariantCutDomain4 :=
    Set.union_subset invariantPermutedTube4_subset_invariantCutDomain4 (Set.iUnion_subset hcut)
  have hΩ_hol : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω := by
    refine ⟨hΩ_open, hΩ_conn, Set.subset_union_left, fun f hf => ?_⟩
    let hg := fun p : P => hext p f hf
    let g : P → (Fin 6 → ℂ) → ℂ := fun p => (hg p).choose
    have hg_diff : ∀ p, DifferentiableOn ℂ (g p) (B p) := fun p => (hg p).choose_spec.1
    have hg_eq : ∀ p, Set.EqOn (g p) f (B p ∩ invariantPermutedTube4) :=
      fun p => (hg p).choose_spec.2
    have h_ov : ∀ p₁ p₂ : P, ∀ W ∈ B p₁ ∩ B p₂, g p₁ W = g p₂ W := by
      intro p₁ p₂ W hW
      let S : Set (Fin 6 → ℂ) := B p₁ ∩ B p₂
      have hS_open : IsOpen S := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hS_pre : IsPreconnected S :=
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      have hD_ne : (S ∩ invariantPermutedTube4).Nonempty :=
        p56_symOppNeg4_balls_inter_nonempty_pet p₁.2 (hr_pos p₁) (hr_pos p₂) (hr_le p₁) ⟨W, hW⟩
      have h_sub1 : S ∩ invariantPermutedTube4 ⊆ B p₁ ∩ invariantPermutedTube4 :=
        fun _ hV => ⟨hV.1.1, hV.2⟩
      have h_sub2 : S ∩ invariantPermutedTube4 ⊆ B p₂ ∩ invariantPermutedTube4 :=
        fun _ hV => ⟨hV.1.2, hV.2⟩
      have h_eq1 : Set.EqOn (g p₁) f (S ∩ invariantPermutedTube4) := (hg_eq p₁).mono h_sub1
      have h_eq2 : Set.EqOn (g p₂) f (S ∩ invariantPermutedTube4) := (hg_eq p₂).mono h_sub2
      exact holomorphicExtensionC_unique hS_open hS_pre
        (hS_open.inter isOpen_invariantPermutedTube4) hD_ne Set.inter_subset_left
        ((hg_diff p₁).mono Set.inter_subset_left) ((hg_diff p₂).mono Set.inter_subset_right)
        h_eq1 h_eq2 hW
    classical
    let G : (Fin 6 → ℂ) → ℂ := fun W =>
      if W ∈ invariantPermutedTube4 then f W
      else if h : ∃ p : P, W ∈ B p then g h.choose W else 0
    refine ⟨G, fun W hW => ?_, fun W hW => by dsimp [G]; rw [ite_eq_left hW]⟩
    by_cases hW_pet : W ∈ invariantPermutedTube4
    · have hG_nhd : G =ᶠ[𝓝 W] f :=
        Filter.eventually_of_mem (isOpen_invariantPermutedTube4.mem_nhds hW_pet) fun V hV => by
          dsimp [G]; rw [ite_eq_left hV]
      have hf_at : DifferentiableAt ℂ f W :=
        hf.differentiableAt (isOpen_invariantPermutedTube4.mem_nhds hW_pet)
      exact (hf_at.congr_of_eventuallyEq hG_nhd).differentiableWithinAt
    · have hW_U : W ∈ ⋃ p : P, B p := hW.resolve_left hW_pet
      obtain ⟨p₀, hW_p0⟩ := Set.mem_iUnion.mp hW_U
      have hG_nhd : G =ᶠ[𝓝 W] g p₀ :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hW_p0) fun V hV => by
          by_cases hV_pet : V ∈ invariantPermutedTube4
          · dsimp [G]; rw [ite_eq_left hV_pet]; exact (hg_eq p₀ ⟨hV, hV_pet⟩).symm
          · have hV_ex : ∃ p : P, V ∈ B p := ⟨p₀, hV⟩
            dsimp [G]; rw [ite_eq_right hV_pet, dite_eq_left hV_ex]
            exact h_ov hV_ex.choose p₀ V ⟨hV_ex.choose_spec, hV⟩
      have hg_at : DifferentiableAt ℂ (g p₀) W :=
        (hg_diff p₀).differentiableAt (Metric.isOpen_ball.mem_nhds hW_p0)
      exact (hg_at.congr_of_eventuallyEq hG_nhd).differentiableWithinAt
  have hΩ_an : IsAnalyticExtensionDomainC invariantPermutedTube4 Ω :=
    (isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC
      isOpen_invariantPermutedTube4).mpr hΩ_hol
  refine ⟨Ω, hΩ_hol, hΩ_an, hΩ_cut, fun c hc => ?_, fun c hc =>
    symOppNeg4_mem_common_boundary_of_four_le hc⟩
  by_cases hc4 : c < 4
  · exact Or.inl (symOppNeg4_mem_invariantPermutedTube4_of_lt hc hc4)
  · have h4c : 4 ≤ c := not_lt.mp hc4
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨c, h4c⟩, Metric.mem_ball_self (hr_pos ⟨c, h4c⟩)⟩)

private lemma p56_realCfg_mem_closure_permutedExtendedTube (z₀ : Fin 4 → Fin 4 → ℂ)
    (hz0_im : ∀ i μ, (z₀ i μ).im = 0) : z₀ ∈ closure (permutedExtendedTube 4) := by
  let seq : ℕ → Fin 4 → Fin 4 → ℂ := fun n i μ =>
    if μ = 0 then
      z₀ i 0 - Complex.I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) *
        (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ)
    else z₀ i μ
  have hft : ∀ n : ℕ, seq n ∈ forward_tube_n 4 := by
    intro n j hj
    let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let d : Fin 4 → ℂ := seq n j - seq n ⟨j.val + 1, hj⟩
    have him0 : -(d 0).im = ε := by
      change -(seq n j 0 - seq n ⟨j.val + 1, hj⟩ 0).im = ε
      have h1 : seq n j 0 = z₀ j 0 -
          Complex.I * (ε : ℂ) * (((3 : ℝ) - (j.val : ℝ) : ℝ) : ℂ) := rfl
      have h2 : seq n ⟨j.val + 1, hj⟩ 0 = z₀ ⟨j.val + 1, hj⟩ 0 -
          Complex.I * (ε : ℂ) *
            (((3 : ℝ) - ((⟨j.val + 1, hj⟩ : Fin 4).val : ℝ) : ℝ) : ℂ) := rfl
      rw [h1, h2]
      have hx1 : (z₀ j 0).im = 0 := hz0_im j 0
      have hx2 : (z₀ ⟨j.val + 1, hj⟩ 0).im = 0 := hz0_im ⟨j.val + 1, hj⟩ 0
      simp only [Nat.cast_add, Nat.cast_one, Complex.sub_im, Complex.sub_re,
        Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_sub,
        Complex.ofReal_re, Complex.ofReal_im, hx1, hx2]
      ring
    have him1 : -(d 1).im = 0 := by
      change -(z₀ j 1 - z₀ ⟨j.val + 1, hj⟩ 1).im = 0; simp [hz0_im]
    have him2 : -(d 2).im = 0 := by
      change -(z₀ j 2 - z₀ ⟨j.val + 1, hj⟩ 2).im = 0; simp [hz0_im]
    have him3 : -(d 3).im = 0 := by
      change -(z₀ j 3 - z₀ ⟨j.val + 1, hj⟩ 3).im = 0; simp [hz0_im]
    refine ⟨?_, ?_⟩
    · change 0 < -(d 0).im; rw [him0]; exact hε
    · rw [minkowskiInner_explicit]
      change (-(d 0).im) * (-(d 0).im) - (-(d 1).im) * (-(d 1).im) -
          (-(d 2).im) * (-(d 2).im) - (-(d 3).im) * (-(d 3).im) > 0
      rw [him0, him1, him2, him3]
      nlinarith [sq_pos_of_pos hε]
  have hmem : ∀ n : ℕ, seq n ∈ permutedExtendedTube 4 := fun n =>
    extended_tube_subset_permutedExtendedTube 4 (forward_tube_subset_extended_tube_n 4 (hft n))
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 z₀) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h0 : Filter.Tendsto (fun n : ℕ => z₀ i 0 -
          Complex.I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) *
            (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ)) Filter.atTop
          (𝓝 (z₀ i 0 - Complex.I * ((0 : ℝ) : ℂ) * (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ))) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv)).mul tendsto_const_nhds)
      have hlim : z₀ i 0 -
          Complex.I * ((0 : ℝ) : ℂ) * (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ) = z₀ i 0 := by simp
      simpa [seq, hlim] using h0
    · simp [seq]
    · simp [seq]
    · simp [seq]
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

private lemma p56_realSaddle_witness {Ω : Set (Fin 6 → ℂ)} {c : ℝ} (hc : 4 ≤ c)
    (hmem : symOppNeg4 c ∈ Ω)
    (hbd : symOppNeg4 c ∈
      (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4) :
    ∃ z₀ : Fin 4 → Fin 4 → ℂ,
      (∀ i μ, (z₀ i μ).im = 0) ∧
      (∀ i j : Fin 4, i ≠ j →
        (complexMinkowskiSq (z₀ i - z₀ j)).im = 0 ∧
        (complexMinkowskiSq (z₀ i - z₀ j)).re < 0) ∧
      invariantMap4 z₀ = symOppNeg4 c ∧
      z₀ ∈ invariantMap4 ⁻¹' Ω ∧
      z₀ ∈ closure (permutedExtendedTube 4) ∧
      z₀ ∉ permutedExtendedTube 4 := by
  let z₀ : Fin 4 → Fin 4 → ℂ := p55_coeRealCfg (p55_xSaddleR c)
  have hz0_im : ∀ i μ, (z₀ i μ).im = 0 := fun i μ => Complex.ofReal_im _
  have hz0_inv : invariantMap4 z₀ = symOppNeg4 c := p55_invariantMap4_xSaddleR (by linarith)
  have hinv_vals : ∀ k : Fin 6, (invariantMap4 z₀ k).im = 0 ∧ (invariantMap4 z₀ k).re < 0 :=
    fun k => by
      rw [hz0_inv]
      rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [symOppNeg4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.neg_im, Complex.ofReal_im, Complex.one_im, Complex.neg_re, Complex.ofReal_re,
          Complex.one_re, neg_zero]
        exact ⟨trivial, by linarith⟩
  have hz0_sp_lt : ∀ {i j : Fin 4}, i < j →
      (complexMinkowskiSq (z₀ i - z₀ j)).im = 0 ∧ (complexMinkowskiSq (z₀ i - z₀ j)).re < 0 := by
    intro i j hij
    rcases p55_fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases p55_fin4_cases j with rfl | rfl | rfl | rfl
    · exact False.elim (by omega)
    · exact hinv_vals 0
    · exact hinv_vals 3
    · exact hinv_vals 5
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact hinv_vals 1
    · exact hinv_vals 4
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact hinv_vals 2
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
  have hz0_sp : ∀ i j : Fin 4, i ≠ j →
      (complexMinkowskiSq (z₀ i - z₀ j)).im = 0 ∧ (complexMinkowskiSq (z₀ i - z₀ j)).re < 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hz0_sp_lt h
    · have hneg : z₀ i - z₀ j = -(z₀ j - z₀ i) := (neg_sub _ _).symm
      rw [hneg, complexMinkowskiSq_neg]; exact hz0_sp_lt h
  have hz0_pre : z₀ ∈ invariantMap4 ⁻¹' Ω := by
    change invariantMap4 z₀ ∈ Ω; rwa [hz0_inv]
  have hz0_not_pet : z₀ ∉ permutedExtendedTube 4 := by
    rw [mem_permutedExtendedTube_four_iff_invariantMap4, hz0_inv]; exact hbd.2
  exact ⟨z₀, hz0_im, hz0_sp, hz0_inv, hz0_pre,
    p56_realCfg_mem_closure_permutedExtendedTube z₀ hz0_im, hz0_not_pet⟩

theorem exists_fourPoint_wightman_extension_all_symOppNeg4 :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ invariantPermutedTube4 ⊆ Ω ∧ Ω ⊆ invariantCutDomain4 ∧
      (∀ c : ℝ, 0 < c → symOppNeg4 c ∈ Ω) ∧
      (∀ c : ℝ, 4 ≤ c →
        ∃ z₀ : Fin 4 → Fin 4 → ℂ,
          (∀ i μ, (z₀ i μ).im = 0) ∧
          (∀ i j : Fin 4, i ≠ j →
            (complexMinkowskiSq (z₀ i - z₀ j)).im = 0 ∧
            (complexMinkowskiSq (z₀ i - z₀ j)).re < 0) ∧
          invariantMap4 z₀ = symOppNeg4 c ∧
          z₀ ∈ invariantMap4 ⁻¹' Ω ∧
          z₀ ∈ closure (permutedExtendedTube 4) ∧
          z₀ ∉ permutedExtendedTube 4) ∧
      ∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W), TubeCovariant trivialRep E →
          TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
              (permutedExtendedTube 4) := by
  obtain ⟨Ω, hΩ_hol, _, hΩ_cut, h_sym, h_bd⟩ :=
    exists_fourPoint_holomorphicExtension_all_symOppNeg4
  refine ⟨Ω, hΩ_hol.1, hΩ_hol.2.1, hΩ_hol.2.2.1, hΩ_cut, h_sym,
    fun c hc => p56_realSaddle_witness hc (h_sym c (by linarith)) (h_bd c hc), ?_⟩
  intro W η hη E h_cov h_tr hperm
  have hd := wightmanInvExt4_descent W hη E h_cov h_tr hperm
  obtain ⟨G, hG_diff, hG_eq⟩ := hΩ_hol.2.2.2 (wightmanInvExt4 W η E) hd.1.differentiableOn
  exact (wightman_fourPoint_invariant_extension_iff W hη E h_cov h_tr hperm hΩ_hol.1
    hΩ_hol.2.2.1 hΩ_cut).mp ⟨G, hG_diff, hG_eq⟩

theorem phase5_6_all_symOppNeg4_ray_piercing_summary :
    (∀ c : ℝ, 4 ≤ c →
      symOppNeg4 c ∈
        (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4) ∧
    (∀ c₀ : ℝ, 4 ≤ c₀ → ∀ R : ℝ, 0 < R →
      ∃ r_slide : ℝ, 0 < r_slide ∧
        ∀ W ∈ Metric.ball (symOppNeg4 c₀) r_slide ∩ invariantPermutedTube4,
          ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) c₀) ∧
            γ c₀ = W ∧
            ∀ c ∈ Set.Icc (39 / 10 : ℝ) c₀,
              γ c ∈ invariantPermutedTube4 ∧ dist (γ c) (symOppNeg4 c) < R) ∧
    (∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      IsAnalyticExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      (∀ c : ℝ, 0 < c → symOppNeg4 c ∈ Ω) ∧
      ∀ c : ℝ, 4 ≤ c →
        symOppNeg4 c ∈
          (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4) ∧
    (∃ Ω : Set (Fin 6 → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ invariantPermutedTube4 ⊆ Ω ∧ Ω ⊆ invariantCutDomain4 ∧
      (∀ c : ℝ, 0 < c → symOppNeg4 c ∈ Ω) ∧
      (∀ c : ℝ, 4 ≤ c →
        ∃ z₀ : Fin 4 → Fin 4 → ℂ,
          (∀ i μ, (z₀ i μ).im = 0) ∧
          (∀ i j : Fin 4, i ≠ j →
            (complexMinkowskiSq (z₀ i - z₀ j)).im = 0 ∧
            (complexMinkowskiSq (z₀ i - z₀ j)).re < 0) ∧
          invariantMap4 z₀ = symOppNeg4 c ∧
          z₀ ∈ invariantMap4 ⁻¹' Ω ∧
          z₀ ∈ closure (permutedExtendedTube 4) ∧
          z₀ ∉ permutedExtendedTube 4) ∧
      ∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W), TubeCovariant trivialRep E →
          TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
              (permutedExtendedTube 4)) ∧
    (∀ {m : ℕ} {D Ω₁ Ω₂ : Set (Fin m → ℂ)},
      IsHolomorphicExtensionDomainC D Ω₁ → IsHolomorphicExtensionDomainC Ω₁ Ω₂ →
      IsHolomorphicExtensionDomainC D Ω₂) :=
  ⟨fun _ hc => symOppNeg4_mem_common_boundary_of_four_le hc,
   fun _ hc₀ R hR => p56_exists_twelve_branch_slide_ge_four hc₀ R hR,
   exists_fourPoint_holomorphicExtension_all_symOppNeg4,
   exists_fourPoint_wightman_extension_all_symOppNeg4,
   fun h₁ h₂ => isHolomorphicExtensionDomainC_trans h₁ h₂⟩



lemma p57_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

lemma p57_fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

lemma p57_fin6_cases (k : Fin 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

private def p57_coeRealVec (v : Fin 4 → ℝ) : Fin 4 → ℂ := fun μ => (v μ : ℂ)

private def p57_coeRealCfg (x : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℂ :=
  fun i μ => (x i μ : ℂ)

def p57_realDiffs (x : Fin 4 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![x 0 - x 1, x 1 - x 2, x 2 - x 3]

private def p57_reVec (ζ : Fin 4 → ℂ) : Fin 4 → ℝ := fun μ => (ζ μ).re
private def p57_negImVec (ζ : Fin 4 → ℂ) : Fin 4 → ℝ := fun μ => -(ζ μ).im

private lemma p57_complexMinkowskiBilin_re_im (ζ₁ ζ₂ : Fin 4 → ℂ) :
    (complexMinkowskiBilin ζ₁ ζ₂).re =
      minkowskiInner (p57_reVec ζ₁) (p57_reVec ζ₂) -
      minkowskiInner (p57_negImVec ζ₁) (p57_negImVec ζ₂) ∧
    (complexMinkowskiBilin ζ₁ ζ₂).im =
      -(minkowskiInner (p57_reVec ζ₁) (p57_negImVec ζ₂) +
        minkowskiInner (p57_negImVec ζ₁) (p57_reVec ζ₂)) := by
  have hbil : complexMinkowskiBilin ζ₁ ζ₂ =
      ζ₁ 0 * ζ₂ 0 - ζ₁ 1 * ζ₂ 1 - ζ₁ 2 * ζ₂ 2 - ζ₁ 3 * ζ₂ 3 := by
    simp [complexMinkowskiBilin, dotProduct, mulVec, minkowskiMetric, Fin.sum_univ_four]; ring
  constructor
  · rw [hbil, minkowskiInner_explicit, minkowskiInner_explicit]
    simp only [Complex.sub_re, Complex.mul_re, p57_reVec, p57_negImVec]
    ring
  · rw [hbil, minkowskiInner_explicit, minkowskiInner_explicit]
    simp only [Complex.sub_im, Complex.mul_im, p57_reVec, p57_negImVec]
    ring

private lemma p57_complexMinkowskiBilin_coeRealVec (u v : Fin 4 → ℝ) :
    ((minkowskiInner u v : ℝ) : ℂ) =
      complexMinkowskiBilin (p57_coeRealVec u) (p57_coeRealVec v) := by
  have hri := p57_complexMinkowskiBilin_re_im (p57_coeRealVec u) (p57_coeRealVec v)
  have hre1 : p57_reVec (p57_coeRealVec u) = u := by ext μ; simp [p57_reVec, p57_coeRealVec]
  have hre2 : p57_reVec (p57_coeRealVec v) = v := by ext μ; simp [p57_reVec, p57_coeRealVec]
  have him1 : p57_negImVec (p57_coeRealVec u) = 0 := by
    ext μ; simp [p57_negImVec, p57_coeRealVec]
  have him2 : p57_negImVec (p57_coeRealVec v) = 0 := by
    ext μ; simp [p57_negImVec, p57_coeRealVec]
  have hz0 : minkowskiInner (0 : Fin 4 → ℝ) (0 : Fin 4 → ℝ) = 0 := by simp [minkowskiInner_explicit]
  have hz1 : minkowskiInner u (0 : Fin 4 → ℝ) = 0 := by simp [minkowskiInner_explicit]
  have hz2 : minkowskiInner (0 : Fin 4 → ℝ) v = 0 := by simp [minkowskiInner_explicit]
  apply Complex.ext
  · rw [Complex.ofReal_re, hri.1, hre1, hre2, him1, him2, hz0, sub_zero]
  · rw [Complex.ofReal_im, hri.2, hre1, hre2, him1, him2, hz1, hz2, add_zero, neg_zero]

lemma p57_minkowskiInner_symm (x y : Fin 4 → ℝ) :
    minkowskiInner x y = minkowskiInner y x := by
  simp only [minkowskiInner_explicit]; ring

lemma p57_minkowskiInner_add_left (x₁ x₂ y : Fin 4 → ℝ) :
    minkowskiInner (x₁ + x₂) y = minkowskiInner x₁ y + minkowskiInner x₂ y := by
  simp only [minkowskiInner_explicit, Pi.add_apply]; ring

lemma p57_minkowskiInner_add_right (x y₁ y₂ : Fin 4 → ℝ) :
    minkowskiInner x (y₁ + y₂) = minkowskiInner x y₁ + minkowskiInner x y₂ := by
  simp only [minkowskiInner_explicit, Pi.add_apply]; ring

private lemma p57_minkowskiInner_sub_left (x₁ x₂ y : Fin 4 → ℝ) :
    minkowskiInner (x₁ - x₂) y = minkowskiInner x₁ y - minkowskiInner x₂ y := by
  simp only [minkowskiInner_explicit, Pi.sub_apply]; ring

private lemma p57_minkowskiInner_sub_right (x y₁ y₂ : Fin 4 → ℝ) :
    minkowskiInner x (y₁ - y₂) = minkowskiInner x y₁ - minkowskiInner x y₂ := by
  simp only [minkowskiInner_explicit, Pi.sub_apply]; ring

lemma p57_minkowskiInner_smul_left (s : ℝ) (x y : Fin 4 → ℝ) :
    minkowskiInner (s • x) y = s * minkowskiInner x y := by
  simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]; ring

lemma p57_minkowskiInner_smul_right (s : ℝ) (x y : Fin 4 → ℝ) :
    minkowskiInner x (s • y) = s * minkowskiInner x y := by
  simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]; ring

private lemma p57_minkowskiInner_sum_left (w : Fin 3 → ℝ) (r : Fin 3 → Fin 4 → ℝ)
    (y : Fin 4 → ℝ) :
    minkowskiInner (∑ j : Fin 3, w j • r j) y = ∑ j : Fin 3, w j * minkowskiInner (r j) y := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [minkowskiInner_explicit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma p57_minkowskiInner_sum_right (r : Fin 3 → Fin 4 → ℝ) (w : Fin 3 → ℝ)
    (y : Fin 4 → ℝ) :
    minkowskiInner y (∑ k : Fin 3, w k • r k) = ∑ k : Fin 3, w k * minkowskiInner y (r k) := by
  rw [p57_minkowskiInner_symm, p57_minkowskiInner_sum_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [p57_minkowskiInner_symm]

lemma p57_exists_mono_perm (t : Fin 4 → ℝ) :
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
        · subst hki; have hσ : σ k = π j := by simp [σ]
          rw [hσ, ite_eq_left rfl]; ring
        · by_cases hkj : k = j
          · subst hkj; have hσ : σ j = π i := by simp [σ]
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

def totallySpacelike4 : Set (Fin 4 → Fin 4 → ℝ) :=
  { x | ∀ i j : Fin 4, i ≠ j → is_spacelike (x i - x j) }

def realSpacelikeInv4 : Set (Fin 6 → ℂ) :=
  invariantMap4 '' (coeReal 4 '' totallySpacelike4)

def p57_gramRe (W : Fin 6 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => (gramMatrixOfInv4 W a b).re

private lemma p57_gramRe_symm (W : Fin 6 → ℂ) (a b : Fin 3) :
    p57_gramRe W a b = p57_gramRe W b a := by
  have hT := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M a b).re)
    (gramMatrixOfInv4_transpose W)
  simpa [p57_gramRe] using hT.symm

lemma p57_gramMatrixOfInv4_eq_ofReal_gramRe {W : Fin 6 → ℂ}
    (hW : ∀ k : Fin 6, (W k).im = 0) :
    gramMatrixOfInv4 W = (p57_gramRe W).map Complex.ofReal := by
  ext a b
  have him : (gramMatrixOfInv4 W a b).im = 0 := by
    rcases p57_fin3_cases a with rfl | rfl | rfl <;>
      rcases p57_fin3_cases b with rfl | rfl | rfl <;>
      · simp [gramMatrixOfInv4, hW 0, hW 1, hW 2, hW 3, hW 4, hW 5]
  exact Complex.ext rfl (by simp [p57_gramRe, him])

lemma p57_gramDet4_re_eq_det_gramRe {W : Fin 6 → ℂ}
    (hW : ∀ k : Fin 6, (W k).im = 0) :
    (gramDet4 W).re = (p57_gramRe W).det := by
  have hm : gramMatrixOfInv4 W = (p57_gramRe W).map (algebraMap ℝ ℂ) :=
    p57_gramMatrixOfInv4_eq_ofReal_gramRe hW
  have hd : gramDet4 W = (((p57_gramRe W).det : ℝ) : ℂ) := by
    change (gramMatrixOfInv4 W).det = _
    rw [hm]
    exact (RingHom.map_det (algebraMap ℝ ℂ) (p57_gramRe W)).symm
  rw [hd, Complex.ofReal_re]

lemma p57_gramRe_coeRealCfg (x : Fin 4 → Fin 4 → ℝ) (a b : Fin 3) :
    p57_gramRe (invariantMap4 (coeReal 4 x)) a b =
      minkowskiInner (p57_realDiffs x a) (p57_realDiffs x b) := by
  have h1 : coeReal 4 x = p57_coeRealCfg x := rfl
  have hd : ∀ c : Fin 3, diffTuple4 (coeReal 4 x) c = p57_coeRealVec (p57_realDiffs x c) := by
    intro c; ext μ
    rcases p57_fin3_cases c with rfl | rfl | rfl <;>
      simp [diffTuple4, coeReal, p57_coeRealVec, p57_realDiffs]
  have hgr := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M a b).re)
    (gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 (coeReal 4 x))
  change (gramMatrixOfInv4 (invariantMap4 (coeReal 4 x)) a b).re =
    (complexMinkowskiBilin (diffTuple4 (coeReal 4 x) a) (diffTuple4 (coeReal 4 x) b)).re at hgr
  rw [hd a, hd b, ← p57_complexMinkowskiBilin_coeRealVec, Complex.ofReal_re] at hgr
  exact hgr

lemma p57_gramMatrixOfInv4_injective : Function.Injective gramMatrixOfInv4 := by
  intro W₁ W₂ h
  have h00 : W₁ 0 = W₂ 0 := by simpa [gramMatrixOfInv4] using congrFun (congrFun h 0) 0
  have h11 : W₁ 1 = W₂ 1 := by simpa [gramMatrixOfInv4] using congrFun (congrFun h 1) 1
  have h22 : W₁ 2 = W₂ 2 := by simpa [gramMatrixOfInv4] using congrFun (congrFun h 2) 2
  have h01 : (W₁ 3 - W₁ 0 - W₁ 1) / 2 = (W₂ 3 - W₂ 0 - W₂ 1) / 2 := by
    simpa [gramMatrixOfInv4] using congrFun (congrFun h 0) 1
  have h12 : (W₁ 4 - W₁ 1 - W₁ 2) / 2 = (W₂ 4 - W₂ 1 - W₂ 2) / 2 := by
    simpa [gramMatrixOfInv4] using congrFun (congrFun h 1) 2
  have h02 : (W₁ 5 - W₁ 3 - W₁ 4 + W₁ 1) / 2 = (W₂ 5 - W₂ 3 - W₂ 4 + W₂ 1) / 2 := by
    simpa [gramMatrixOfInv4] using congrFun (congrFun h 0) 2
  ext k
  rcases p57_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h00
  · exact h11
  · exact h22
  · linear_combination 2 * h01 + h00 + h11
  · linear_combination 2 * h12 + h11 + h22
  · linear_combination 2 * h02 + 2 * h01 + 2 * h12 + h00 + h11 + h22

private lemma p57_schur_det_eq (g : Matrix (Fin 3) (Fin 3) ℝ)
    (hsym : ∀ a b, g a b = g b a) (hg00 : g 0 0 ≠ 0) :
    g.det = g 0 0 * ((g 1 1 - g 0 1 ^ 2 / g 0 0) * (g 2 2 - g 0 2 ^ 2 / g 0 0) -
      (g 1 2 - g 0 1 * g 0 2 / g 0 0) ^ 2) := by
  have h10 : g 1 0 = g 0 1 := hsym 1 0
  have h20 : g 2 0 = g 0 2 := hsym 2 0
  have h21 : g 2 1 = g 1 2 := hsym 2 1
  rw [Matrix.det_fin_three, h10, h20, h21]
  field_simp [hg00]
  ring

private lemma p57_nonpos_quad_form {m11 m22 m12 : ℝ} (hm11 : m11 ≤ 0) (hm22 : m22 ≤ 0)
    (hdet : 0 ≤ m11 * m22 - m12 ^ 2) (c1 c2 : ℝ) :
    m11 * c1 ^ 2 + 2 * m12 * c1 * c2 + m22 * c2 ^ 2 ≤ 0 := by
  rcases eq_or_lt_of_le hm11 with rfl | hm11_lt
  · have hm12 : m12 = 0 := by nlinarith
    rw [hm12]
    nlinarith [sq_nonneg c2]
  · have hm_pos : 0 < -m11 := by linarith
    have hid : -m11 * -(m11 * c1 ^ 2 + 2 * m12 * c1 * c2 + m22 * c2 ^ 2) =
        (m11 * c1 + m12 * c2) ^ 2 + (m11 * m22 - m12 ^ 2) * c2 ^ 2 := by ring
    have hrhs : 0 ≤ -m11 * -(m11 * c1 ^ 2 + 2 * m12 * c1 * c2 + m22 * c2 ^ 2) := by
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg c2))
    nlinarith

private lemma p57_span_nonpos_of_schur (d : Fin 3 → Fin 4 → ℝ)
    (hg00 : minkowskiInner (d 0) (d 0) < 0)
    (hm11 : minkowskiInner (d 1) (d 1) -
      minkowskiInner (d 0) (d 1) ^ 2 / minkowskiInner (d 0) (d 0) ≤ 0)
    (hm22 : minkowskiInner (d 2) (d 2) -
      minkowskiInner (d 0) (d 2) ^ 2 / minkowskiInner (d 0) (d 0) ≤ 0)
    (hdet : 0 ≤ (minkowskiInner (d 1) (d 1) -
        minkowskiInner (d 0) (d 1) ^ 2 / minkowskiInner (d 0) (d 0)) *
      (minkowskiInner (d 2) (d 2) -
        minkowskiInner (d 0) (d 2) ^ 2 / minkowskiInner (d 0) (d 0)) -
      (minkowskiInner (d 1) (d 2) -
        minkowskiInner (d 0) (d 1) * minkowskiInner (d 0) (d 2) /
          minkowskiInner (d 0) (d 0)) ^ 2)
    (c : Fin 3 → ℝ) :
    minkowskiInner (∑ j : Fin 3, c j • d j) (∑ j : Fin 3, c j • d j) ≤ 0 := by
  let g00 := minkowskiInner (d 0) (d 0)
  let g01 := minkowskiInner (d 0) (d 1)
  let g02 := minkowskiInner (d 0) (d 2)
  let g11 := minkowskiInner (d 1) (d 1)
  let g12 := minkowskiInner (d 1) (d 2)
  let g22 := minkowskiInner (d 2) (d 2)
  have hg_ne : g00 ≠ 0 := hg00.ne
  have hsum : minkowskiInner (∑ j : Fin 3, c j • d j) (∑ j : Fin 3, c j • d j) =
      g00 * (c 0 + g01 / g00 * c 1 + g02 / g00 * c 2) ^ 2 +
      ((g11 - g01 ^ 2 / g00) * c 1 ^ 2 +
        2 * (g12 - g01 * g02 / g00) * c 1 * c 2 +
        (g22 - g02 ^ 2 / g00) * c 2 ^ 2) := by
    rw [p57_minkowskiInner_sum_left, Fin.sum_univ_three]
    simp_rw [p57_minkowskiInner_sum_right, Fin.sum_univ_three]
    have h10 : minkowskiInner (d 1) (d 0) = g01 := p57_minkowskiInner_symm _ _
    have h20 : minkowskiInner (d 2) (d 0) = g02 := p57_minkowskiInner_symm _ _
    have h21 : minkowskiInner (d 2) (d 1) = g12 := p57_minkowskiInner_symm _ _
    rw [h10, h20, h21]
    change c 0 * (c 0 * g00 + c 1 * g01 + c 2 * g02) +
        c 1 * (c 0 * g01 + c 1 * g11 + c 2 * g12) +
        c 2 * (c 0 * g02 + c 1 * g12 + c 2 * g22) = _
    field_simp [hg_ne]
    ring
  have hq := p57_nonpos_quad_form hm11 hm22 hdet (c 1) (c 2)
  have ht1 : g00 * (c 0 + g01 / g00 * c 1 + g02 / g00 * c 2) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hg00.le (sq_nonneg _)
  rw [hsum]
  exact add_nonpos ht1 hq

private lemma p57_quad_roots_card_le_two (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ((Finset.range 13).filter
      (fun n : ℕ => a + b * (n : ℝ) + c * (n : ℝ) ^ 2 = 0)).card ≤ 2 := by
  by_contra hlt
  have h3 : 2 < ((Finset.range 13).filter
      (fun n : ℕ => a + b * (n : ℝ) + c * (n : ℝ) ^ 2 = 0)).card := by omega
  obtain ⟨n1, hn1, n2, hn2, n3, hn3, h12, h13, h23⟩ := Finset.two_lt_card.mp h3
  have e1 : a + b * (n1 : ℝ) + c * (n1 : ℝ) ^ 2 = 0 := (Finset.mem_filter.mp hn1).2
  have e2 : a + b * (n2 : ℝ) + c * (n2 : ℝ) ^ 2 = 0 := (Finset.mem_filter.mp hn2).2
  have e3 : a + b * (n3 : ℝ) + c * (n3 : ℝ) ^ 2 = 0 := (Finset.mem_filter.mp hn3).2
  have d12 : ((n1 : ℝ) - (n2 : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h12)
  have d23 : ((n2 : ℝ) - (n3 : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h23)
  have d31 : ((n3 : ℝ) - (n1 : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h13.symm)
  have hc_prod : c * (((n1 : ℝ) - (n2 : ℝ)) * ((n2 : ℝ) - (n3 : ℝ)) *
      ((n3 : ℝ) - (n1 : ℝ))) = 0 := by
    linear_combination -((n2 : ℝ) - (n3 : ℝ)) * e1 -
      ((n3 : ℝ) - (n1 : ℝ)) * e2 - ((n1 : ℝ) - (n2 : ℝ)) * e3
  have hc0 : c = 0 := (mul_eq_zero.mp hc_prod).resolve_right (mul_ne_zero (mul_ne_zero d12 d23) d31)
  have hb_prod : b * ((n1 : ℝ) - (n2 : ℝ)) = 0 := by
    rw [hc0] at e1 e2; linear_combination e1 - e2
  have hb0 : b = 0 := (mul_eq_zero.mp hb_prod).resolve_right d12
  have ha0 : a = 0 := by rw [hb0, hc0] at e1; linarith
  rcases hne with h | h | h <;> contradiction

lemma p57_diff_in_span (x : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) :
    ∃ c : Fin 3 → ℝ, x i - x j = ∑ k : Fin 3, c k • p57_realDiffs x k := by
  have hstep : ∀ m : Fin 4,
      ∃ c : Fin 3 → ℝ, x m - x 3 = ∑ k : Fin 3, c k • p57_realDiffs x k := by
    intro m
    rcases p57_fin4_cases m with rfl | rfl | rfl | rfl
    · refine ⟨![1, 1, 1], ?_⟩
      rw [Fin.sum_univ_three]; ext μ; simp [p57_realDiffs]
    · refine ⟨![0, 1, 1], ?_⟩
      rw [Fin.sum_univ_three]; ext μ; simp [p57_realDiffs]
    · refine ⟨![0, 0, 1], ?_⟩
      rw [Fin.sum_univ_three]; ext μ; simp [p57_realDiffs]
    · refine ⟨![0, 0, 0], ?_⟩
      rw [Fin.sum_univ_three]; ext μ; simp [p57_realDiffs]
  obtain ⟨ci, hci⟩ := hstep i
  obtain ⟨cj, hcj⟩ := hstep j
  refine ⟨ci - cj, ?_⟩
  have hsub : x i - x j = (x i - x 3) - (x j - x 3) := by abel
  rw [hsub, hci, hcj, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  ext μ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma p57_exists_sep_vec_subcaseA1 {x : Fin 4 → Fin 4 → ℝ}
    (hx : x ∈ totallySpacelike4) :
    ∃ u : Fin 4 → ℝ, (∃ c : Fin 3 → ℝ, u = ∑ j : Fin 3, c j • p57_realDiffs x j) ∧
      ∀ i j : Fin 4, i ≠ j → minkowskiInner u (x i - x j) ≠ 0 := by
  let d := p57_realDiffs x
  let pairs : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3), (0, 2), (1, 3), (0, 3)]
  have hp_ne : ∀ m : Fin 6, (pairs m).1 ≠ (pairs m).2 := fun m => by
    rcases p57_fin6_cases m with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  let bad : Fin 6 → Finset ℕ := fun m =>
    (Finset.range 13).filter (fun n : ℕ =>
      minkowskiInner (d 0) (x (pairs m).1 - x (pairs m).2) +
      minkowskiInner (d 1) (x (pairs m).1 - x (pairs m).2) * (n : ℝ) +
      minkowskiInner (d 2) (x (pairs m).1 - x (pairs m).2) * (n : ℝ) ^ 2 = 0)
  have hcard : ∀ m : Fin 6, (bad m).card ≤ 2 := fun m => by
    refine p57_quad_roots_card_le_two _ _ _ ?_
    by_contra hzero
    push Not at hzero
    obtain ⟨h0, h1, h2⟩ := hzero
    obtain ⟨c, hc⟩ := p57_diff_in_span x (pairs m).1 (pairs m).2
    have hsp := hx (pairs m).1 (pairs m).2 (hp_ne m)
    change minkowskiInner (x (pairs m).1 - x (pairs m).2) (x (pairs m).1 - x (pairs m).2) < 0
      at hsp
    conv_lhs at hsp => lhs; rw [hc]
    rw [p57_minkowskiInner_sum_left, Fin.sum_univ_three] at hsp
    change c 0 * minkowskiInner (d 0) _ + c 1 * minkowskiInner (d 1) _ +
      c 2 * minkowskiInner (d 2) _ < 0 at hsp
    rw [h0, h1, h2] at hsp
    linarith
  let badAll : Finset ℕ := Finset.univ.biUnion bad
  have hle12 : badAll.card ≤ 12 := by
    have h1 : badAll.card ≤ ∑ m : Fin 6, (bad m).card := Finset.card_biUnion_le
    have h2 : (∑ m : Fin 6, (bad m).card) ≤ ∑ _m : Fin 6, 2 :=
      Finset.sum_le_sum fun m _ => hcard m
    have h3 : (∑ _m : Fin 6, 2) = 12 := by norm_num
    linarith
  have hdiff_ne : (Finset.range 13 \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    have hsub : Finset.range 13 ⊆ badAll := Finset.sdiff_eq_empty_iff_subset.mp hem
    have hle := (Finset.card_le_card hsub).trans hle12
    rw [Finset.card_range] at hle
    omega
  obtain ⟨t, ht⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion] at ht
  let u : Fin 4 → ℝ := d 0 + (t : ℝ) • d 1 + ((t : ℝ) ^ 2) • d 2
  have hu_span : u = ∑ j : Fin 3, ![1, (t : ℝ), (t : ℝ) ^ 2] j • d j := by
    rw [Fin.sum_univ_three]; ext μ; simp [u]
  have hp_eval : ∀ m : Fin 6, minkowskiInner u (x (pairs m).1 - x (pairs m).2) ≠ 0 := by
    intro m heq
    have hnot := mt (fun hm => ⟨m, Finset.mem_univ m, hm⟩) ht.2
    apply hnot
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr ht.1, ?_⟩
    have hexp : minkowskiInner u (x (pairs m).1 - x (pairs m).2) =
        minkowskiInner (d 0) (x (pairs m).1 - x (pairs m).2) +
        minkowskiInner (d 1) (x (pairs m).1 - x (pairs m).2) * (t : ℝ) +
        minkowskiInner (d 2) (x (pairs m).1 - x (pairs m).2) * (t : ℝ) ^ 2 := by
      dsimp [u]
      rw [p57_minkowskiInner_add_left, p57_minkowskiInner_add_left,
        p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_left]
      ring
    linarith
  have hflip : ∀ {a b : Fin 4}, minkowskiInner u (x a - x b) ≠ 0 →
      minkowskiInner u (x b - x a) ≠ 0 := fun {a b} h heq => h (by
    have h1 : minkowskiInner u (x a - x b) = -minkowskiInner u (x b - x a) := by
      simp only [minkowskiInner_explicit, Pi.sub_apply]; ring
    linarith)
  refine ⟨u, ⟨![1, (t : ℝ), (t : ℝ) ^ 2], hu_span⟩, fun i j hij => ?_⟩
  rcases p57_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p57_fin4_cases j with rfl | rfl | rfl | rfl
  · exact False.elim (hij rfl)
  · exact hp_eval 0
  · exact hp_eval 3
  · exact hp_eval 5
  · exact hflip (hp_eval 0)
  · exact False.elim (hij rfl)
  · exact hp_eval 1
  · exact hp_eval 4
  · exact hflip (hp_eval 3)
  · exact hflip (hp_eval 1)
  · exact False.elim (hij rfl)
  · exact hp_eval 2
  · exact hflip (hp_eval 5)
  · exact hflip (hp_eval 4)
  · exact hflip (hp_eval 2)
  · exact False.elim (hij rfl)

lemma p57_mem_jost_convex_hull_four {x : Fin 4 → Fin 4 → ℝ} {v : Fin 4 → ℝ}
    (hv : v ∈ jost_convex_hull 4 x) :
    ∃ l : Fin 3 → ℝ, (∀ j, 0 ≤ l j) ∧ (∑ j : Fin 3, l j) = 1 ∧
      v = ∑ j : Fin 3, l j • p57_realDiffs x j := by
  let S : Set (Fin 4 → ℝ) := { w | ∃ l : Fin 3 → ℝ, (∀ j, 0 ≤ l j) ∧
    (∑ j : Fin 3, l j) = 1 ∧ w = ∑ j : Fin 3, l j • p57_realDiffs x j }
  have hS_conv : Convex ℝ S := by
    rintro a ⟨la, hla, hsa, rfl⟩ b ⟨lb, hlb, hsb, rfl⟩ α β hα hβ hαβ
    refine ⟨fun j => α * la j + β * lb j, fun j => add_nonneg (mul_nonneg hα (hla j))
      (mul_nonneg hβ (hlb j)), ?_, ?_⟩
    · simp only [Fin.sum_univ_three] at hsa hsb ⊢; linear_combination α * hsa + β * hsb + hαβ
    · rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      ext μ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsub : jost_differences_n 4 x ⊆ S := by
    rintro _ ⟨i, hi, rfl⟩
    rcases p57_fin4_cases i with rfl | rfl | rfl | rfl
    · refine ⟨![1, 0, 0], fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three], ?_⟩
      rw [Fin.sum_univ_three]; ext μ; simp [p57_realDiffs]
    · refine ⟨![0, 1, 0], fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three], ?_⟩
      rw [Fin.sum_univ_three]; ext μ; simp [p57_realDiffs]
    · refine ⟨![0, 0, 1], fun j => by fin_cases j <;> norm_num, by simp [Fin.sum_univ_three], ?_⟩
      rw [Fin.sum_univ_three]; ext μ; simp [p57_realDiffs]
    · omega
  exact convexHull_min hsub hS_conv hv

private lemma p57_perm_jost_of_sep {x : Fin 4 → Fin 4 → ℝ}
    (hnonpos : ∀ c : Fin 3 → ℝ,
      minkowskiInner (∑ j : Fin 3, c j • p57_realDiffs x j)
        (∑ j : Fin 3, c j • p57_realDiffs x j) ≤ 0)
    (u : Fin 4 → ℝ) (cu : Fin 3 → ℝ) (hu_span : u = ∑ j : Fin 3, cu j • p57_realDiffs x j)
    (hu_sep : ∀ i j : Fin 4, i ≠ j → minkowskiInner u (x i - x j) ≠ 0) :
    coeReal 4 x ∈ permutedExtendedTube 4 := by
  obtain ⟨π, hle01, hle12, hle23⟩ := p57_exists_mono_perm (fun i => -minkowskiInner u (x i))
  have hstep : ∀ j : Fin 3, 0 < minkowskiInner u (p57_realDiffs (x ∘ π) j) := by
    intro j
    have hle : -minkowskiInner u (x (π j.castSucc)) ≤ -minkowskiInner u (x (π j.succ)) := by
      rcases p57_fin3_cases j with rfl | rfl | rfl
      · exact hle01
      · exact hle12
      · exact hle23
    have hnn : 0 ≤ minkowskiInner u (p57_realDiffs (x ∘ π) j) := by
      have heq : p57_realDiffs (x ∘ π) j = x (π j.castSucc) - x (π j.succ) := by
        rcases p57_fin3_cases j with rfl | rfl | rfl <;> rfl
      rw [heq, p57_minkowskiInner_sub_right]; linarith
    have hne_idx : π j.castSucc ≠ π j.succ := π.injective.ne (by fin_cases j <;> decide)
    have heq : p57_realDiffs (x ∘ π) j = x (π j.castSucc) - x (π j.succ) := by
      rcases p57_fin3_cases j with rfl | rfl | rfl <;> rfl
    rw [heq] at hnn ⊢
    exact lt_of_le_of_ne hnn (hu_sep _ _ hne_idx).symm
  have hjost : x ∘ π ∈ jost_points_n 4 := by
    intro v hv
    obtain ⟨l, hl_nn, hl_sum, rfl⟩ := p57_mem_jost_convex_hull_four hv
    have hsub_span : ∀ k : Fin 3, ∃ ck : Fin 3 → ℝ,
        p57_realDiffs (x ∘ π) k = ∑ m : Fin 3, ck m • p57_realDiffs x m := fun k => by
      have heq : p57_realDiffs (x ∘ π) k = x (π k.castSucc) - x (π k.succ) := by
        rcases p57_fin3_cases k with rfl | rfl | rfl <;> rfl
      rw [heq]; exact p57_diff_in_span x (π k.castSucc) (π k.succ)
    choose ck hck using hsub_span
    let cv : Fin 3 → ℝ := fun m => ∑ k : Fin 3, l k * ck k m
    have hcv : ∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k =
        ∑ m : Fin 3, cv m • p57_realDiffs x m := by
      ext μ
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cv]
      have h0 := congrFun (hck 0) μ
      have h1 := congrFun (hck 1) μ
      have h2 := congrFun (hck 2) μ
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2
      rw [h0, h1, h2]; ring
    have hv_nonpos : minkowskiInner (∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k)
        (∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k) ≤ 0 := by
      rw [hcv]; exact hnonpos cv
    have huv_pos : 0 < minkowskiInner u (∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k) := by
      rw [p57_minkowskiInner_sum_right, Fin.sum_univ_three]
      have hpos_one : 0 < l 0 ∨ 0 < l 1 ∨ 0 < l 2 := by
        rw [Fin.sum_univ_three] at hl_sum
        by_contra hle0
        push Not at hle0
        linarith [hl_nn 0, hl_nn 1, hl_nn 2]
      have t0 : 0 ≤ l 0 * minkowskiInner u (p57_realDiffs (x ∘ π) 0) :=
        mul_nonneg (hl_nn 0) (hstep 0).le
      have t1 : 0 ≤ l 1 * minkowskiInner u (p57_realDiffs (x ∘ π) 1) :=
        mul_nonneg (hl_nn 1) (hstep 1).le
      have t2 : 0 ≤ l 2 * minkowskiInner u (p57_realDiffs (x ∘ π) 2) :=
        mul_nonneg (hl_nn 2) (hstep 2).le
      rcases hpos_one with h | h | h
      · linarith [mul_pos h (hstep 0)]
      · linarith [mul_pos h (hstep 1)]
      · linarith [mul_pos h (hstep 2)]
    by_contra hsp
    have hv_nn : 0 ≤ minkowskiInner (∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k)
        (∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k) := by
      dsimp [is_spacelike] at hsp; linarith
    have hv0 : minkowskiInner (∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k)
        (∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k) = 0 := le_antisymm hv_nonpos hv_nn
    let v0 := ∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k
    let M : ℝ := (|minkowskiInner u u| + 1) / minkowskiInner u v0
    have hcomb_eq : M • v0 + u = ∑ m : Fin 3, (M * cv m + cu m) • p57_realDiffs x m := by
      ext μ
      have h1 := congrFun hcv μ
      have h2 := congrFun hu_span μ
      simp only [v0, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]; ring
    have hcomb_le : minkowskiInner (M • v0 + u) (M • v0 + u) ≤ 0 := by
      rw [hcomb_eq]; exact hnonpos _
    have hcomb_exp : minkowskiInner (M • v0 + u) (M • v0 + u) =
        M ^ 2 * minkowskiInner v0 v0 + 2 * M * minkowskiInner u v0 + minkowskiInner u u := by
      rw [p57_minkowskiInner_add_left, p57_minkowskiInner_add_right,
        p57_minkowskiInner_add_right, p57_minkowskiInner_smul_left,
        p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_right,
        p57_minkowskiInner_smul_right, p57_minkowskiInner_symm v0 u]
      ring
    have hMu : M * minkowskiInner u v0 = |minkowskiInner u u| + 1 :=
      div_mul_cancel₀ _ huv_pos.ne'
    rw [hcomb_exp, hv0, mul_zero, zero_add, mul_assoc, hMu] at hcomb_le
    linarith [abs_nonneg (minkowskiInner u u), neg_abs_le (minkowskiInner u u)]
  have hext : coeReal 4 (x ∘ π) ∈ extended_tube_n 4 :=
    (jost_theorem 4 (x ∘ π) (by norm_num)).mp hjost
  rw [mem_permutedExtendedTube_iff]
  refine ⟨π, ?_⟩
  exact hext

private lemma p57_ortho_timelike_self_nonneg_eq_zero {u w : Fin 4 → ℝ}
    (hu : 0 < minkowskiInner u u) (horth : minkowskiInner u w = 0)
    (hw : 0 ≤ minkowskiInner w w) : w = 0 := by
  rw [minkowskiInner_explicit] at hu horth hw
  have hu0_sq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 < u 0 ^ 2 := by nlinarith
  have hu0_ne : u 0 ≠ 0 := by
    intro h0; rw [h0] at hu0_sq; nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  have ho : u 0 * w 0 = u 1 * w 1 + u 2 * w 2 + u 3 * w 3 := by linarith
  have hcs : (u 1 * w 1 + u 2 * w 2 + u 3 * w 3) ^ 2 ≤
      (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by
    have hid : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) -
        (u 1 * w 1 + u 2 * w 2 + u 3 * w 3) ^ 2 =
        (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 1 * w 3 - u 3 * w 1) ^ 2 +
          (u 2 * w 3 - u 3 * w 2) ^ 2 := by ring
    nlinarith [sq_nonneg (u 1 * w 2 - u 2 * w 1), sq_nonneg (u 1 * w 3 - u 3 * w 1),
      sq_nonneg (u 2 * w 3 - u 3 * w 2)]
  have hw_sp0 : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 := by
    by_contra hne
    have hsp_pos : 0 < w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hne)
    have hlt := mul_lt_mul_of_pos_right hu0_sq hsp_pos
    have hw_sq : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 ≤ w 0 ^ 2 := by linarith
    have hu_w0 : u 0 ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) ≤ u 0 ^ 2 * w 0 ^ 2 :=
      mul_le_mul_of_nonneg_left hw_sq (sq_nonneg (u 0))
    have hsq_eq : (u 0 * w 0) ^ 2 = u 0 ^ 2 * w 0 ^ 2 := by ring
    have hlt2 : u 0 ^ 2 * w 0 ^ 2 < u 0 ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by
      rw [← hsq_eq, ho]; exact hcs.trans_lt hlt
    exact absurd hlt2 (not_lt_of_ge hu_w0)
  have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have hw3 : w 3 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have hw0 : w 0 = 0 := by
    rw [hw1, hw2, hw3] at ho
    exact (mul_eq_zero.mp (by linarith)).resolve_left hu0_ne
  ext μ
  rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl <;> assumption

private lemma p57_perm_jost_of_2d_ortho {x : Fin 4 → Fin 4 → ℝ} (hx : x ∈ totallySpacelike4)
    (u d₀ : Fin 4 → ℝ) (hu : 0 < minkowskiInner u u) (hd0 : minkowskiInner d₀ d₀ < 0)
    (horth : minkowskiInner u d₀ = 0)
    (hrep : ∀ i : Fin 4, ∃ α β : ℝ, x i - x 3 = α • u + β • d₀) :
    coeReal 4 x ∈ permutedExtendedTube 4 := by
  choose α β hαβ using hrep
  have hdiff : ∀ i j : Fin 4, x i - x j = (α i - α j) • u + (β i - β j) • d₀ := fun i j => by
    have h1 : x i - x j = (x i - x 3) - (x j - x 3) := by abel
    rw [h1, hαβ i, hαβ j]
    ext μ; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hinner_ab : ∀ a b : ℝ,
      minkowskiInner (a • u + b • d₀) (a • u + b • d₀) =
        a ^ 2 * minkowskiInner u u + b ^ 2 * minkowskiInner d₀ d₀ := fun a b => by
    rw [p57_minkowskiInner_add_left, p57_minkowskiInner_add_right, p57_minkowskiInner_add_right]
    simp only [p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_right]
    rw [p57_minkowskiInner_symm d₀ u, horth]
    ring
  have hsp_pair : ∀ i j : Fin 4, i ≠ j →
      (α i - α j) ^ 2 * minkowskiInner u u < (β i - β j) ^ 2 * (-minkowskiInner d₀ d₀) := by
    intro i j hij
    have hsp := hx i j hij
    change minkowskiInner (x i - x j) (x i - x j) < 0 at hsp
    rw [hdiff i j, hinner_ab] at hsp
    linarith
  obtain ⟨π, hle01, hle12, hle23⟩ := p57_exists_mono_perm (fun i => -β i)
  have hβ_pos : ∀ k : Fin 3, 0 < β (π k.castSucc) - β (π k.succ) := fun k => by
    have hle : -β (π k.castSucc) ≤ -β (π k.succ) := by
      rcases p57_fin3_cases k with rfl | rfl | rfl
      · exact hle01
      · exact hle12
      · exact hle23
    have hne_idx : π k.castSucc ≠ π k.succ := π.injective.ne (by fin_cases k <;> decide)
    have hsq := hsp_pair _ _ hne_idx
    have hnn : 0 ≤ (α (π k.castSucc) - α (π k.succ)) ^ 2 * minkowskiInner u u :=
      mul_nonneg (sq_nonneg _) hu.le
    have hsq_pos : 0 < (β (π k.castSucc) - β (π k.succ)) ^ 2 := by nlinarith [hd0]
    have hne0 : β (π k.castSucc) - β (π k.succ) ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hsq_pos; exact lt_irrefl 0 hsq_pos
    exact lt_of_le_of_ne (by linarith) hne0.symm
  let rU : ℝ := Real.sqrt (minkowskiInner u u)
  let rD : ℝ := Real.sqrt (-minkowskiInner d₀ d₀)
  have hrU : 0 < rU := Real.sqrt_pos.mpr hu
  have hrD : 0 < rD := Real.sqrt_pos.mpr (by linarith)
  have hrU_sq : rU ^ 2 = minkowskiInner u u := Real.sq_sqrt hu.le
  have hrD_sq : rD ^ 2 = -minkowskiInner d₀ d₀ := Real.sq_sqrt (by linarith)
  let dα : Fin 3 → ℝ := fun k => α (π k.castSucc) - α (π k.succ)
  let dβ : Fin 3 → ℝ := fun k => β (π k.castSucc) - β (π k.succ)
  have hstep_lin : ∀ k : Fin 3, |dα k| * rU < dβ k * rD := fun k => by
    have hne_idx : π k.castSucc ≠ π k.succ := π.injective.ne (by fin_cases k <;> decide)
    have hsq := hsp_pair _ _ hne_idx
    have h1 : (|dα k| * rU) ^ 2 < (dβ k * rD) ^ 2 := by
      calc (|dα k| * rU) ^ 2 = dα k ^ 2 * rU ^ 2 := by rw [mul_pow, sq_abs]
        _ = dα k ^ 2 * minkowskiInner u u := by rw [hrU_sq]
        _ < dβ k ^ 2 * (-minkowskiInner d₀ d₀) := hsq
        _ = (dβ k * rD) ^ 2 := by rw [mul_pow, hrD_sq]
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (hβ_pos k).le hrD.le) h1
  have hjost : x ∘ π ∈ jost_points_n 4 := by
    intro v hv
    obtain ⟨l, hl_nn, hl_sum, rfl⟩ := p57_mem_jost_convex_hull_four hv
    have hv_rep : ∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k =
        (∑ k : Fin 3, l k * dα k) • u + (∑ k : Fin 3, l k * dβ k) • d₀ := by
      have hdk : ∀ k : Fin 3, p57_realDiffs (x ∘ π) k = dα k • u + dβ k • d₀ := fun k => by
        have heq : p57_realDiffs (x ∘ π) k = x (π k.castSucc) - x (π k.succ) := by
          rcases p57_fin3_cases k with rfl | rfl | rfl <;> rfl
        rw [heq]; exact hdiff _ _
      ext μ
      simp only [Fin.sum_univ_three, hdk 0, hdk 1, hdk 2, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    change minkowskiInner (∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k)
        (∑ k : Fin 3, l k • p57_realDiffs (x ∘ π) k) < 0
    rw [hv_rep, hinner_ab]
    have htri : |∑ k : Fin 3, l k * dα k| * rU < (∑ k : Fin 3, l k * dβ k) * rD := by
      have h1 : |∑ k : Fin 3, l k * dα k| * rU ≤ (∑ k : Fin 3, l k * |dα k|) * rU := by
        refine mul_le_mul_of_nonneg_right ?_ hrU.le
        calc |∑ k : Fin 3, l k * dα k| ≤ ∑ k : Fin 3, |l k * dα k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin 3, l k * |dα k| := Finset.sum_congr rfl fun k _ => by
            rw [abs_mul, abs_of_nonneg (hl_nn k)]
      have h2 : (∑ k : Fin 3, l k * |dα k|) * rU < (∑ k : Fin 3, l k * dβ k) * rD := by
        simp only [Fin.sum_univ_three]
        have hm0 := mul_le_mul_of_nonneg_left (hstep_lin 0).le (hl_nn 0)
        have hm1 := mul_le_mul_of_nonneg_left (hstep_lin 1).le (hl_nn 1)
        have hm2 := mul_le_mul_of_nonneg_left (hstep_lin 2).le (hl_nn 2)
        have hpos_one : 0 < l 0 ∨ 0 < l 1 ∨ 0 < l 2 := by
          rw [Fin.sum_univ_three] at hl_sum
          by_contra h0; push Not at h0; linarith [hl_nn 0, hl_nn 1, hl_nn 2]
        rcases hpos_one with h | h | h
        · have hs0 := mul_lt_mul_of_pos_left (hstep_lin 0) h; linarith
        · have hs1 := mul_lt_mul_of_pos_left (hstep_lin 1) h; linarith
        · have hs2 := mul_lt_mul_of_pos_left (hstep_lin 2) h; linarith
      exact h1.trans_lt h2
    have hsq_lt : (|∑ k : Fin 3, l k * dα k| * rU) ^ 2 <
        ((∑ k : Fin 3, l k * dβ k) * rD) ^ 2 :=
      pow_lt_pow_left₀ htri (mul_nonneg (abs_nonneg _) hrU.le) two_ne_zero
    have hsq_eq1 : (|∑ k : Fin 3, l k * dα k| * rU) ^ 2 =
        (∑ k : Fin 3, l k * dα k) ^ 2 * minkowskiInner u u := by
      rw [mul_pow, sq_abs, hrU_sq]
    have hsq_eq2 : ((∑ k : Fin 3, l k * dβ k) * rD) ^ 2 =
        (∑ k : Fin 3, l k * dβ k) ^ 2 * (-minkowskiInner d₀ d₀) := by
      rw [mul_pow, hrD_sq]
    linarith
  have hext : coeReal 4 (x ∘ π) ∈ extended_tube_n 4 :=
    (jost_theorem 4 (x ∘ π) (by norm_num)).mp hjost
  rw [mem_permutedExtendedTube_iff]
  refine ⟨π, ?_⟩
  convert hext using 1; ext i μ; rfl

private lemma p57_subcaseA2 {x : Fin 4 → Fin 4 → ℝ} (hx : x ∈ totallySpacelike4)
    (u v' : Fin 4 → ℝ) (hd0 : minkowskiInner (p57_realDiffs x 0) (p57_realDiffs x 0) < 0)
    (hu_orth : minkowskiInner u (p57_realDiffs x 0) = 0)
    (hu_pos : 0 < minkowskiInner u u)
    (hdet : 0 ≤ minkowskiInner u u * minkowskiInner v' v' - minkowskiInner u v' ^ 2)
    (hspan : ∀ i : Fin 4, ∃ c₀ c₁ c₂ : ℝ,
      x i - x 3 = c₀ • p57_realDiffs x 0 + c₁ • u + c₂ • v') :
    coeReal 4 x ∈ permutedExtendedTube 4 := by
  let k : ℝ := minkowskiInner u v' / minkowskiInner u u
  let w : Fin 4 → ℝ := v' - k • u
  have hw_orth : minkowskiInner u w = 0 := by
    dsimp [w]
    rw [p57_minkowskiInner_sub_right, p57_minkowskiInner_smul_right]
    have hkm : k * minkowskiInner u u = minkowskiInner u v' := div_mul_cancel₀ _ hu_pos.ne'
    linarith
  have hw_nn : 0 ≤ minkowskiInner w w := by
    dsimp [w]
    rw [p57_minkowskiInner_sub_left, p57_minkowskiInner_sub_right, p57_minkowskiInner_sub_right,
      p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_right,
      p57_minkowskiInner_smul_right, p57_minkowskiInner_symm v' u]
    have hid : minkowskiInner v' v' - k * minkowskiInner u v' -
        (k * minkowskiInner u v' - k * (k * minkowskiInner u u)) =
        (minkowskiInner u u * minkowskiInner v' v' - minkowskiInner u v' ^ 2) /
          minkowskiInner u u := by
      dsimp [k]; field_simp [hu_pos.ne']; ring
    rw [hid]
    exact div_nonneg hdet hu_pos.le
  have hw0 : w = 0 := p57_ortho_timelike_self_nonneg_eq_zero hu_pos hw_orth hw_nn
  have hv_eq : v' = k • u := sub_eq_zero.mp hw0
  refine p57_perm_jost_of_2d_ortho hx u (p57_realDiffs x 0) hu_pos hd0 hu_orth fun i => ?_
  obtain ⟨c₀, c₁, c₂, hci⟩ := hspan i
  refine ⟨c₁ + c₂ * k, c₀, ?_⟩
  rw [hci, hv_eq]
  ext μ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma p57_invariantMap4_coeReal_im (x : Fin 4 → Fin 4 → ℝ) (k : Fin 6) :
    (invariantMap4 (coeReal 4 x) k).im = 0 := by
  have hsq : ∀ i j : Fin 4, (complexMinkowskiSq (coeReal 4 x i - coeReal 4 x j)).im = 0 :=
    fun i j => by
      have h : coeReal 4 x i - coeReal 4 x j = fun μ => ((x i μ - x j μ : ℝ) : ℂ) := by
        ext μ; simp [coeReal]
      rw [h, complexMinkowskiSq_coeReal, Complex.ofReal_im]
  rcases p57_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsq 0 1
  · exact hsq 1 2
  · exact hsq 2 3
  · exact hsq 0 2
  · exact hsq 1 3
  · exact hsq 0 3

lemma p57_mem_permutedExtendedTube_of_gramDet_le_zero {x : Fin 4 → Fin 4 → ℝ}
    (hx : x ∈ totallySpacelike4)
    (hdet : (gramDet4 (invariantMap4 (coeReal 4 x))).re ≤ 0) :
    coeReal 4 x ∈ permutedExtendedTube 4 := by
  let d := p57_realDiffs x
  let g := p57_gramRe (invariantMap4 (coeReal 4 x))
  have hg_eq : ∀ a b, g a b = minkowskiInner (d a) (d b) := p57_gramRe_coeRealCfg x
  have hg00 : g 0 0 < 0 := by rw [hg_eq]; exact hx 0 1 (by decide)
  have hg10 : g 1 0 = g 0 1 := p57_gramRe_symm _ 1 0
  have hg20 : g 2 0 = g 0 2 := p57_gramRe_symm _ 2 0
  have hdet_eq : (gramDet4 (invariantMap4 (coeReal 4 x))).re = g.det :=
    p57_gramDet4_re_eq_det_gramRe (p57_invariantMap4_coeReal_im x)
  rw [hdet_eq, p57_schur_det_eq g (p57_gramRe_symm _) hg00.ne] at hdet
  let m11 := g 1 1 - g 0 1 ^ 2 / g 0 0
  let m22 := g 2 2 - g 0 2 ^ 2 / g 0 0
  let m12 := g 1 2 - g 0 1 * g 0 2 / g 0 0
  have hschur_nn : 0 ≤ m11 * m22 - m12 ^ 2 := by nlinarith [hg00]
  let u1 : Fin 4 → ℝ := d 1 - (g 0 1 / g 0 0) • d 0
  let u2 : Fin 4 → ℝ := d 2 - (g 0 2 / g 0 0) • d 0
  have hd00 : minkowskiInner (d 0) (d 0) = g 0 0 := (hg_eq 0 0).symm
  have hd01 : minkowskiInner (d 0) (d 1) = g 0 1 := (hg_eq 0 1).symm
  have hd02 : minkowskiInner (d 0) (d 2) = g 0 2 := (hg_eq 0 2).symm
  have hd11 : minkowskiInner (d 1) (d 1) = g 1 1 := (hg_eq 1 1).symm
  have hd12 : minkowskiInner (d 1) (d 2) = g 1 2 := (hg_eq 1 2).symm
  have hd22 : minkowskiInner (d 2) (d 2) = g 2 2 := (hg_eq 2 2).symm
  have hd10 : minkowskiInner (d 1) (d 0) = g 0 1 := (hg_eq 1 0).symm.trans hg10
  have hd20 : minkowskiInner (d 2) (d 0) = g 0 2 := (hg_eq 2 0).symm.trans hg20
  have hu1_orth : minkowskiInner u1 (d 0) = 0 := by
    dsimp [u1]; rw [p57_minkowskiInner_sub_left, p57_minkowskiInner_smul_left, hd10, hd00,
      div_mul_cancel₀ _ hg00.ne, sub_self]
  have hu2_orth : minkowskiInner u2 (d 0) = 0 := by
    dsimp [u2]; rw [p57_minkowskiInner_sub_left, p57_minkowskiInner_smul_left, hd20, hd00,
      div_mul_cancel₀ _ hg00.ne, sub_self]
  have hu1_sq : minkowskiInner u1 u1 = m11 := by
    dsimp [u1, m11]
    rw [p57_minkowskiInner_sub_left, p57_minkowskiInner_sub_right, p57_minkowskiInner_sub_right,
      p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_right,
      p57_minkowskiInner_smul_right, hd11, hd10, hd01, hd00]
    field_simp [hg00.ne]; ring
  have hu2_sq : minkowskiInner u2 u2 = m22 := by
    dsimp [u2, m22]
    rw [p57_minkowskiInner_sub_left, p57_minkowskiInner_sub_right, p57_minkowskiInner_sub_right,
      p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_right,
      p57_minkowskiInner_smul_right, hd22, hd20, hd02, hd00]
    field_simp [hg00.ne]; ring
  have hu12 : minkowskiInner u1 u2 = m12 := by
    dsimp [u1, u2, m12]
    rw [p57_minkowskiInner_sub_left, p57_minkowskiInner_sub_right, p57_minkowskiInner_sub_right,
      p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_right,
      p57_minkowskiInner_smul_right, hd12, hd10, hd02, hd00]
    field_simp [hg00.ne]; ring
  have hspan_u : ∀ i : Fin 4, ∃ c₀ c₁ c₂ : ℝ, x i - x 3 = c₀ • d 0 + c₁ • u1 + c₂ • u2 := by
    intro i
    rcases p57_fin4_cases i with rfl | rfl | rfl | rfl
    · refine ⟨1 + g 0 1 / g 0 0 + g 0 2 / g 0 0, 1, 1, ?_⟩
      ext μ; simp only [u1, u2, d, p57_realDiffs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · refine ⟨g 0 1 / g 0 0 + g 0 2 / g 0 0, 1, 1, ?_⟩
      ext μ; simp only [u1, u2, d, p57_realDiffs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · refine ⟨g 0 2 / g 0 0, 0, 1, ?_⟩
      ext μ; simp only [u1, u2, d, p57_realDiffs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · refine ⟨0, 0, 0, ?_⟩; ext μ; simp
  by_cases hm11 : m11 ≤ 0
  · by_cases hm22 : m22 ≤ 0
    · obtain ⟨u, ⟨cu, hu_span⟩, hu_sep⟩ := p57_exists_sep_vec_subcaseA1 hx
      refine p57_perm_jost_of_sep (fun c => ?_) u cu hu_span hu_sep
      refine p57_span_nonpos_of_schur d (hg_eq 0 0 ▸ hg00) ?_ ?_ ?_ c
      · simpa [m11, hg_eq] using hm11
      · simpa [m22, hg_eq] using hm22
      · simpa [m11, m22, m12, hg_eq] using hschur_nn
    · have hm22_pos : 0 < m22 := not_le.mp hm22
      refine p57_subcaseA2 hx u2 u1 (hg_eq 0 0 ▸ hg00) hu2_orth (hu2_sq ▸ hm22_pos) ?_
        fun i => ?_
      · rw [hu2_sq, hu1_sq, p57_minkowskiInner_symm u2 u1, hu12]; linarith
      · obtain ⟨c₀, c₁, c₂, hci⟩ := hspan_u i
        exact ⟨c₀, c₂, c₁, by rw [hci]; ext μ; simp only [Pi.add_apply]; ring⟩
  · have hm11_pos : 0 < m11 := not_le.mp hm11
    refine p57_subcaseA2 hx u1 u2 (hg_eq 0 0 ▸ hg00) hu1_orth (hu1_sq ▸ hm11_pos) ?_
      hspan_u
    rw [hu1_sq, hu2_sq, hu12]; exact hschur_nn

private lemma p57_realize_U12_diffs {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : ∀ a b, g a b = g b a) (hg00 : g 0 0 < 0)
    (hdet : 0 < g.det) :
    ∃ d : Fin 3 → Fin 4 → ℝ, (∀ a, d a 3 = 0) ∧
      ∀ a b : Fin 3, minkowskiInner (d a) (d b) = g a b := by
  let m11 := g 1 1 - g 0 1 ^ 2 / g 0 0
  let m22 := g 2 2 - g 0 2 ^ 2 / g 0 0
  let m12 := g 1 2 - g 0 1 * g 0 2 / g 0 0
  have hdet_eq := p57_schur_det_eq g hsym hg00.ne
  have hneg : m11 * m22 - m12 ^ 2 < 0 := by rw [hdet_eq] at hdet; nlinarith [hg00]
  let r00 : ℝ := Real.sqrt (-g 0 0)
  have hr00_pos : 0 < r00 := Real.sqrt_pos.mpr (by linarith)
  have hr00_sq : r00 ^ 2 = -g 0 0 := Real.sq_sqrt (by linarith)
  have hbuild : ∀ (v1 v2 : Fin 4 → ℝ), v1 0 = 0 → v2 0 = 0 → v1 3 = 0 → v2 3 = 0 →
      v1 1 ^ 2 - v1 2 ^ 2 = -m11 →
      v2 1 ^ 2 - v2 2 ^ 2 = -m22 →
      v1 1 * v2 1 - v1 2 * v2 2 = -m12 →
      ∃ d : Fin 3 → Fin 4 → ℝ, (∀ a, d a 3 = 0) ∧
        ∀ a b : Fin 3, minkowskiInner (d a) (d b) = g a b := by
    intro v1 v2 h10 h20 h13 h23 hv11 hv22 hv12
    let d0 : Fin 4 → ℝ := ![0, r00, 0, 0]
    let d1 : Fin 4 → ℝ := ![v1 2, -g 0 1 / r00, v1 1, 0]
    let d2 : Fin 4 → ℝ := ![v2 2, -g 0 2 / r00, v2 1, 0]
    refine ⟨![d0, d1, d2], fun a => by fin_cases a <;> rfl, fun a b => ?_⟩
    have hr00_ne : r00 ≠ 0 := hr00_pos.ne'
    rcases p57_fin3_cases a with rfl | rfl | rfl <;>
      rcases p57_fin3_cases b with rfl | rfl | rfl
    · simp only [d0, minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      linarith [hr00_sq]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, d0, d1, minkowskiInner_explicit,
        Matrix.cons_val]
      calc 0 * v1 2 - r00 * (-g 0 1 / r00) - 0 * v1 1 - 0 * 0
          = g 0 1 * (r00 / r00) := by ring
        _ = g 0 1 := by rw [div_self hr00_ne, mul_one]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, d0, d2, minkowskiInner_explicit,
        Matrix.cons_val]
      calc 0 * v2 2 - r00 * (-g 0 2 / r00) - 0 * v2 1 - 0 * 0
          = g 0 2 * (r00 / r00) := by ring
        _ = g 0 2 := by rw [div_self hr00_ne, mul_one]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, d0, d1, minkowskiInner_explicit,
        Matrix.cons_val]
      rw [hsym 1 0]
      calc v1 2 * 0 - -g 0 1 / r00 * r00 - v1 1 * 0 - 0 * 0
          = g 0 1 * (r00 / r00) := by ring
        _ = g 0 1 := by rw [div_self hr00_ne, mul_one]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, d1, minkowskiInner_explicit,
        Matrix.cons_val]
      have hsq : (-g 0 1 / r00) * (-g 0 1 / r00) = -g 0 1 ^ 2 / g 0 0 := by
        calc (-g 0 1 / r00) * (-g 0 1 / r00) = g 0 1 ^ 2 / r00 ^ 2 := by ring
          _ = g 0 1 ^ 2 / (-g 0 0) := by rw [hr00_sq]
          _ = -g 0 1 ^ 2 / g 0 0 := by ring
      rw [hsq]
      linear_combination -hv11
    · simp only [Matrix.cons_val_one, Matrix.cons_val, d1, d2, minkowskiInner_explicit,
        Matrix.cons_val_zero]
      have hpr : (-g 0 1 / r00) * (-g 0 2 / r00) = -(g 0 1 * g 0 2 / g 0 0) := by
        calc (-g 0 1 / r00) * (-g 0 2 / r00) = (g 0 1 * g 0 2) / r00 ^ 2 := by ring
          _ = (g 0 1 * g 0 2) / (-g 0 0) := by rw [hr00_sq]
          _ = -(g 0 1 * g 0 2 / g 0 0) := by ring
      rw [hpr]
      linear_combination -hv12
    · simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, d0, d2,
        minkowskiInner_explicit]
      rw [hsym 2 0]
      calc v2 2 * 0 - -g 0 2 / r00 * r00 - v2 1 * 0 - 0 * 0
          = g 0 2 * (r00 / r00) := by ring
        _ = g 0 2 := by rw [div_self hr00_ne, mul_one]
    · simp only [Matrix.cons_val, Matrix.cons_val_one, d1, d2, minkowskiInner_explicit,
        Matrix.cons_val_zero]
      have hpr : (-g 0 2 / r00) * (-g 0 1 / r00) = -(g 0 1 * g 0 2 / g 0 0) := by
        calc (-g 0 2 / r00) * (-g 0 1 / r00) = (g 0 1 * g 0 2) / r00 ^ 2 := by ring
          _ = (g 0 1 * g 0 2) / (-g 0 0) := by rw [hr00_sq]
          _ = -(g 0 1 * g 0 2 / g 0 0) := by ring
      rw [hsym 2 1, hpr]
      linear_combination -hv12
    · simp only [Matrix.cons_val, d2, minkowskiInner_explicit, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hsq : (-g 0 2 / r00) * (-g 0 2 / r00) = -g 0 2 ^ 2 / g 0 0 := by
        calc (-g 0 2 / r00) * (-g 0 2 / r00) = g 0 2 ^ 2 / r00 ^ 2 := by ring
          _ = g 0 2 ^ 2 / (-g 0 0) := by rw [hr00_sq]
          _ = -g 0 2 ^ 2 / g 0 0 := by ring
      rw [hsq]
      linear_combination -hv22
  rcases lt_trichotomy m11 0 with hm11 | hm11 | hm11
  · let a1 : ℝ := Real.sqrt (-m11)
    let b1 : ℝ := -m12 / a1
    have ha1_pos : 0 < a1 := Real.sqrt_pos.mpr (by linarith)
    have ha1_sq : a1 ^ 2 = -m11 := Real.sq_sqrt (by linarith)
    have hb2_pos : 0 < b1 ^ 2 + m22 := by
      have hid : a1 ^ 2 * (b1 ^ 2 + m22) = -(m11 * m22 - m12 ^ 2) := by
        dsimp [b1]; field_simp [ha1_pos.ne']; rw [ha1_sq]; ring
      nlinarith [sq_pos_of_pos ha1_pos, hneg]
    let b2 : ℝ := Real.sqrt (b1 ^ 2 + m22)
    have hb2_sq : b2 ^ 2 = b1 ^ 2 + m22 := Real.sq_sqrt hb2_pos.le
    refine hbuild ![0, a1, 0, 0] ![0, b1, b2, 0] rfl rfl rfl rfl ?_ ?_ ?_
    · simp [ha1_sq]
    · simp only [Matrix.cons_val_one, Matrix.cons_val]; linarith [hb2_sq]
    · simp [b1, mul_div_cancel₀ _ ha1_pos.ne']
  · have hm12_ne : m12 ≠ 0 := by intro h0; rw [hm11, h0] at hneg; norm_num at hneg
    let v2_1 : ℝ := (-m12 + m22 / m12) / 2
    let v2_2 : ℝ := (m12 + m22 / m12) / 2
    refine hbuild ![0, 1, 1, 0] ![0, v2_1, v2_2, 0] rfl rfl rfl rfl ?_ ?_ ?_
    · simp [hm11]
    · simp only [Matrix.cons_val_one, Matrix.cons_val, v2_1, v2_2]
      field_simp [hm12_ne]; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val, v2_1, v2_2]
      field_simp [hm12_ne]; ring
  · let a2 : ℝ := Real.sqrt m11
    let b2 : ℝ := m12 / a2
    have ha2_pos : 0 < a2 := Real.sqrt_pos.mpr hm11
    have ha2_sq : a2 ^ 2 = m11 := Real.sq_sqrt hm11.le
    have hb1_pos : 0 < b2 ^ 2 - m22 := by
      have hid : a2 ^ 2 * (b2 ^ 2 - m22) = -(m11 * m22 - m12 ^ 2) := by
        dsimp [b2]; field_simp [ha2_pos.ne']; rw [ha2_sq]; ring
      nlinarith [sq_pos_of_pos ha2_pos, hneg]
    let b1 : ℝ := Real.sqrt (b2 ^ 2 - m22)
    have hb1_sq : b1 ^ 2 = b2 ^ 2 - m22 := Real.sq_sqrt hb1_pos.le
    refine hbuild ![0, 0, a2, 0] ![0, b1, b2, 0] rfl rfl rfl rfl ?_ ?_ ?_
    · simp [ha2_sq]
    · simp only [Matrix.cons_val_one, Matrix.cons_val]; linarith [hb1_sq]
    · simp [b2, mul_div_cancel₀ _ ha2_pos.ne']

lemma p57_realize_U12 {W : Fin 6 → ℂ}
    (hW_neg : ∀ k : Fin 6, (W k).im = 0 ∧ (W k).re < 0)
    (hdet : 0 < (gramDet4 W).re) :
    ∃ x₀ ∈ totallySpacelike4,
      (∀ i : Fin 4, x₀ i 3 = 0) ∧ x₀ 3 = 0 ∧ invariantMap4 (coeReal 4 x₀) = W := by
  let g := p57_gramRe W
  have hg00 : g 0 0 < 0 := by simpa [g, p57_gramRe, gramMatrixOfInv4] using (hW_neg 0).2
  have hg_det : 0 < g.det := by
    rw [← p57_gramDet4_re_eq_det_gramRe (fun k => (hW_neg k).1)]
    exact hdet
  obtain ⟨d, hd3, hd_gram⟩ :=
    p57_realize_U12_diffs (p57_gramRe_symm W) hg00 hg_det
  let x₀ : Fin 4 → Fin 4 → ℝ := ![d 0 + d 1 + d 2, d 1 + d 2, d 2, 0]
  have hx_diffs : p57_realDiffs x₀ = d := by
    ext a μ
    rcases p57_fin3_cases a with rfl | rfl | rfl <;>
      simp [x₀, p57_realDiffs]
  have hinv_eq : invariantMap4 (coeReal 4 x₀) = W := by
    refine p57_gramMatrixOfInv4_injective ?_
    rw [p57_gramMatrixOfInv4_eq_ofReal_gramRe (p57_invariantMap4_coeReal_im x₀),
      p57_gramMatrixOfInv4_eq_ofReal_gramRe (fun k => (hW_neg k).1)]
    congr 1
    ext a b
    rw [p57_gramRe_coeRealCfg, hx_diffs, hd_gram]
  have hx_sp : x₀ ∈ totallySpacelike4 := by
    intro i j hij
    have heq : (minkowskiInner (x₀ i - x₀ j) (x₀ i - x₀ j) : ℂ) =
        complexMinkowskiSq (coeReal 4 x₀ i - coeReal 4 x₀ j) := by
      have hcoe : coeReal 4 x₀ i - coeReal 4 x₀ j =
          fun μ => ((x₀ i μ - x₀ j μ : ℝ) : ℂ) := by ext μ; simp [coeReal]
      rw [hcoe, complexMinkowskiSq_coeReal]; rfl
    have hre : minkowskiInner (x₀ i - x₀ j) (x₀ i - x₀ j) =
        (complexMinkowskiSq (coeReal 4 x₀ i - coeReal 4 x₀ j)).re := by
      rw [← Complex.ofReal_re (minkowskiInner (x₀ i - x₀ j) (x₀ i - x₀ j)), heq]
    change minkowskiInner (x₀ i - x₀ j) (x₀ i - x₀ j) < 0
    rw [hre]
    have hlt : ∀ {u v : Fin 4}, u < v →
        (complexMinkowskiSq (coeReal 4 x₀ u - coeReal 4 x₀ v)).re < 0 := fun {u v} huv => by
      have hW_lt : ∀ k : Fin 6, (invariantMap4 (coeReal 4 x₀) k).re < 0 := fun k => by
        rw [hinv_eq]; exact (hW_neg k).2
      rcases p57_fin4_cases u with rfl | rfl | rfl | rfl <;>
        rcases p57_fin4_cases v with rfl | rfl | rfl | rfl
      · exact False.elim (by omega)
      · exact hW_lt 0
      · exact hW_lt 3
      · exact hW_lt 5
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact hW_lt 1
      · exact hW_lt 4
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact hW_lt 2
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · rw [← neg_sub (coeReal 4 x₀ j) (coeReal 4 x₀ i), complexMinkowskiSq_neg]; exact hlt h
  refine ⟨x₀, hx_sp, fun i => ?_, rfl, hinv_eq⟩
  rcases p57_fin4_cases i with rfl | rfl | rfl | rfl <;> simp [x₀, hd3 0, hd3 1, hd3 2]

lemma p57_realCfg_mem_closure_permutedExtendedTube (z₀ : Fin 4 → Fin 4 → ℂ)
    (hz0_im : ∀ i μ, (z₀ i μ).im = 0) : z₀ ∈ closure (permutedExtendedTube 4) := by
  let seq : ℕ → Fin 4 → Fin 4 → ℂ := fun n i μ =>
    if μ = 0 then
      z₀ i 0 - Complex.I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) *
        (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ)
    else z₀ i μ
  have hft : ∀ n : ℕ, seq n ∈ forward_tube_n 4 := by
    intro n j hj
    let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let d : Fin 4 → ℂ := seq n j - seq n ⟨j.val + 1, hj⟩
    have him0 : -(d 0).im = ε := by
      change -(seq n j 0 - seq n ⟨j.val + 1, hj⟩ 0).im = ε
      have h1 : seq n j 0 = z₀ j 0 -
          Complex.I * (ε : ℂ) * (((3 : ℝ) - (j.val : ℝ) : ℝ) : ℂ) := rfl
      have h2 : seq n ⟨j.val + 1, hj⟩ 0 = z₀ ⟨j.val + 1, hj⟩ 0 -
          Complex.I * (ε : ℂ) *
            (((3 : ℝ) - ((⟨j.val + 1, hj⟩ : Fin 4).val : ℝ) : ℝ) : ℂ) := rfl
      rw [h1, h2]
      have hx1 : (z₀ j 0).im = 0 := hz0_im j 0
      have hx2 : (z₀ ⟨j.val + 1, hj⟩ 0).im = 0 := hz0_im ⟨j.val + 1, hj⟩ 0
      simp only [Nat.cast_add, Nat.cast_one, Complex.sub_im, Complex.sub_re,
        Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_sub,
        Complex.ofReal_re, Complex.ofReal_im, hx1, hx2]
      ring
    have him1 : -(d 1).im = 0 := by
      change -(z₀ j 1 - z₀ ⟨j.val + 1, hj⟩ 1).im = 0; simp [hz0_im]
    have him2 : -(d 2).im = 0 := by
      change -(z₀ j 2 - z₀ ⟨j.val + 1, hj⟩ 2).im = 0; simp [hz0_im]
    have him3 : -(d 3).im = 0 := by
      change -(z₀ j 3 - z₀ ⟨j.val + 1, hj⟩ 3).im = 0; simp [hz0_im]
    refine ⟨?_, ?_⟩
    · change 0 < -(d 0).im; rw [him0]; exact hε
    · rw [minkowskiInner_explicit]
      change (-(d 0).im) * (-(d 0).im) - (-(d 1).im) * (-(d 1).im) -
          (-(d 2).im) * (-(d 2).im) - (-(d 3).im) * (-(d 3).im) > 0
      rw [him0, him1, him2, him3]
      nlinarith [sq_pos_of_pos hε]
  have hmem : ∀ n : ℕ, seq n ∈ permutedExtendedTube 4 := fun n =>
    extended_tube_subset_permutedExtendedTube 4 (forward_tube_subset_extended_tube_n 4 (hft n))
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 z₀) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro μ
    rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl
    · have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h0 : Filter.Tendsto (fun n : ℕ => z₀ i 0 -
          Complex.I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) *
            (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ)) Filter.atTop
          (𝓝 (z₀ i 0 - Complex.I * ((0 : ℝ) : ℂ) * (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ))) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv)).mul tendsto_const_nhds)
      have hlim : z₀ i 0 -
          Complex.I * ((0 : ℝ) : ℂ) * (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ) = z₀ i 0 := by simp
      simpa [seq, coeReal, hlim] using h0
    · simp [seq]
    · simp [seq]
    · simp [seq]
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

lemma p57_realCfg_mem_iInter_closure_branch (x : Fin 4 → Fin 4 → ℝ) :
    invariantMap4 (coeReal 4 x) ∈ ⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k) := by
  rw [Set.mem_iInter]
  intro k
  let π : Equiv.Perm (Fin 4) := permChainFour k
  let seq : ℕ → Fin 4 → Fin 4 → ℂ := fun n i μ =>
    if μ = 0 then
      (x i 0 : ℂ) - Complex.I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) *
        (((3 : ℝ) - ((π.symm i).val : ℝ) : ℝ) : ℂ)
    else (x i μ : ℂ)
  have hft : ∀ n : ℕ, seq n ∘ π ∈ forward_tube_n 4 := by
    intro n j hj
    let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let d : Fin 4 → ℂ := seq n (π j) - seq n (π ⟨j.val + 1, hj⟩)
    have him0 : -(d 0).im = ε := by
      have h1 : seq n (π j) 0 = (x (π j) 0 : ℂ) -
          Complex.I * (ε : ℂ) * (((3 : ℝ) - (j.val : ℝ) : ℝ) : ℂ) := by
        dsimp [seq, ε]; rw [Equiv.symm_apply_apply]
      have h2 : seq n (π ⟨j.val + 1, hj⟩) 0 = (x (π ⟨j.val + 1, hj⟩) 0 : ℂ) -
          Complex.I * (ε : ℂ) *
            (((3 : ℝ) - ((⟨j.val + 1, hj⟩ : Fin 4).val : ℝ) : ℝ) : ℂ) := by
        dsimp [seq, ε]; rw [Equiv.symm_apply_apply]
      change -(seq n (π j) 0 - seq n (π ⟨j.val + 1, hj⟩) 0).im = ε
      rw [h1, h2]
      simp only [Nat.cast_add, Nat.cast_one, Complex.sub_im, Complex.sub_re,
        Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_sub,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him1 : -(d 1).im = 0 := by
      change -(seq n (π j) 1 - seq n (π ⟨j.val + 1, hj⟩) 1).im = 0; simp [seq]
    have him2 : -(d 2).im = 0 := by
      change -(seq n (π j) 2 - seq n (π ⟨j.val + 1, hj⟩) 2).im = 0; simp [seq]
    have him3 : -(d 3).im = 0 := by
      change -(seq n (π j) 3 - seq n (π ⟨j.val + 1, hj⟩) 3).im = 0; simp [seq]
    refine ⟨?_, ?_⟩
    · change 0 < -(d 0).im; rw [him0]; exact hε
    · rw [minkowskiInner_explicit]
      change (-(d 0).im) * (-(d 0).im) - (-(d 1).im) * (-(d 1).im) -
          (-(d 2).im) * (-(d 2).im) - (-(d 3).im) * (-(d 3).im) > 0
      rw [him0, him1, him2, him3]
      nlinarith [sq_pos_of_pos hε]
  have hmem : ∀ n : ℕ, invariantMap4 (seq n) ∈ invariantExtendedTubeBranch4 k := fun n => by
    change permInv4 (permChainFour k) (invariantMap4 (seq n)) ∈ invariantExtendedTube4
    rw [← invariantMap4_perm]
    exact ⟨seq n ∘ π, forward_tube_subset_extended_tube_n 4 (hft n), rfl⟩
  have htend : Filter.Tendsto (fun n => invariantMap4 (seq n)) Filter.atTop
      (𝓝 (invariantMap4 (coeReal 4 x))) := by
    refine continuous_invariantMap4.continuousAt.tendsto.comp ?_
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro μ
    rcases p57_fin4_cases μ with rfl | rfl | rfl | rfl
    · have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h0 : Filter.Tendsto (fun n : ℕ => (x i 0 : ℂ) -
          Complex.I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) *
            (((3 : ℝ) - ((π.symm i).val : ℝ) : ℝ) : ℂ)) Filter.atTop
          (𝓝 ((x i 0 : ℂ) - Complex.I * ((0 : ℝ) : ℂ) *
            (((3 : ℝ) - ((π.symm i).val : ℝ) : ℝ) : ℂ))) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv)).mul tendsto_const_nhds)
      have hlim : (x i 0 : ℂ) - Complex.I * ((0 : ℝ) : ℂ) *
          (((3 : ℝ) - ((π.symm i).val : ℝ) : ℝ) : ℂ) = coeReal 4 x i 0 := by simp [coeReal]
      change Filter.Tendsto (fun n : ℕ => seq n i 0) Filter.atTop (𝓝 (coeReal 4 x i 0))
      simpa [seq, coeReal, hlim] using h0
    · simp [seq, coeReal]
    · simp [seq, coeReal]
    · simp [seq, coeReal]
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

theorem totallySpacelike4_gramDet_classification :
    (∀ x ∈ totallySpacelike4,
      (gramDet4 (invariantMap4 (coeReal 4 x))).re ≤ 0 →
        coeReal 4 x ∈ permutedExtendedTube 4 ∧
          invariantMap4 (coeReal 4 x) ∈ invariantPermutedTube4) ∧
    (∀ W : Fin 6 → ℂ,
      (∀ k : Fin 6, (W k).im = 0 ∧ (W k).re < 0) →
      0 < (gramDet4 W).re →
        W ∈ realSpacelikeInv4) ∧
    (∀ x ∈ totallySpacelike4,
      coeReal 4 x ∉ permutedExtendedTube 4 →
        0 < (gramDet4 (invariantMap4 (coeReal 4 x))).re ∧
        invariantMap4 (coeReal 4 x) ∈
          (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4) := by
  refine ⟨fun x hx hdet => ?_, fun W hW hdet => ?_, fun x hx hnot => ?_⟩
  · have hpet := p57_mem_permutedExtendedTube_of_gramDet_le_zero hx hdet
    exact ⟨hpet, (mem_permutedExtendedTube_four_iff_invariantMap4 _).mp hpet⟩
  · obtain ⟨x₀, hx₀, _, _, hinv⟩ := p57_realize_U12 hW hdet
    exact ⟨coeReal 4 x₀, ⟨x₀, hx₀, rfl⟩, hinv⟩
  · constructor
    · by_contra hle
      exact hnot (p57_mem_permutedExtendedTube_of_gramDet_le_zero hx (le_of_not_gt hle))
    · refine ⟨p57_realCfg_mem_iInter_closure_branch x, ?_⟩
      rw [← mem_permutedExtendedTube_four_iff_invariantMap4]
      exact hnot


def p57_sincFun (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

lemma p57_continuous_sincFun : Continuous p57_sincFun := by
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
    · subst hx'; simpa [p57_sincFun, Real.dist_eq] using hε
    · have h_mem : x ∈ ({0} : Set ℝ)ᶜ := hx'
      have h_dist := hδ_sub h_mem hx
      have h_eq : p57_sincFun x = x⁻¹ • (Real.sin (0 + x) - Real.sin 0) := by
        dsimp [p57_sincFun]; rw [ite_eq_right hx', zero_add, Real.sin_zero, sub_zero]; ring
      have hz : p57_sincFun 0 = 1 := by dsimp [p57_sincFun]; exact ite_eq_left rfl
      rw [hz, h_eq]; exact h_dist
  · have h_ev : p57_sincFun =ᶠ[𝓝 x₀] fun x => Real.sin x / x :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) fun x hx => by
        dsimp [p57_sincFun]; exact ite_eq_right hx
    exact (Real.continuous_sin.continuousAt.div continuousAt_id hx0).congr h_ev.symm

lemma p57_mul_sincFun_of_ne {κ r : ℝ} (hr : r ≠ 0) :
    Real.sin (κ * r) = r * (κ * p57_sincFun (κ * r)) := by
  by_cases hκ : κ = 0
  · subst hκ; simp [p57_sincFun]
  · have hκr : κ * r ≠ 0 := mul_ne_zero hκ hr
    dsimp [p57_sincFun]; rw [ite_eq_right hκr]; field_simp [hr, hκ]

private def p57_t1 : Fin 4 → ℝ := ![1, -1, -1, 1]

private def p57_t2 : Fin 4 → ℝ := ![1, -2, 1, 0]

def p57_w0 : Fin 4 → Fin 4 → ℂ := fun i μ =>
  if μ = 0 then ((p57_t1 i : ℝ) : ℂ) + Complex.I * ((p57_t2 i : ℝ) : ℂ) else 0

def p57_cylT (φ : ℝ) (i : Fin 4) : ℝ :=
  Real.sin φ * p57_t1 i + Real.cos φ * p57_t2 i

def p57_cylReShift (φ : ℝ) (i : Fin 4) : ℝ :=
  Real.cos φ * p57_t1 i - Real.sin φ * p57_t2 i

lemma p57_cylT_not_const (φ : ℝ) :
    ¬ (p57_cylT φ 0 = p57_cylT φ 1 ∧
       p57_cylT φ 1 = p57_cylT φ 2 ∧
       p57_cylT φ 2 = p57_cylT φ 3) := by
  rintro ⟨h01, h12, h23⟩
  dsimp [p57_cylT, p57_t1, p57_t2] at h01 h12 h23
  have h1 : Real.cos φ = 0 := by linarith
  have h2 : Real.sin φ = 0 := by linarith
  have hcs := Real.sin_sq_add_cos_sq φ
  rw [h1, h2] at hcs
  norm_num at hcs

noncomputable def p57_xDamp (x₀ : Fin 4 → Fin 4 → ℝ) (lam : ℝ) : Fin 4 → Fin 4 → ℝ :=
  fun i μ => if μ = 0 then lam * x₀ i 0 else x₀ i μ

lemma p57_continuous_xDamp (x₀ : Fin 4 → Fin 4 → ℝ) : Continuous (p57_xDamp x₀) := by
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  by_cases hμ : μ = 0
  · subst hμ; simp only [p57_xDamp, ↓reduceIte]; exact continuous_id.mul continuous_const
  · simp only [p57_xDamp, ite_eq_right hμ]; exact continuous_const

private lemma p57_xDamp_mem_totallySpacelike4 {x₀ : Fin 4 → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike4) {lam : ℝ} (hlam : |lam| ≤ 1) :
    p57_xDamp x₀ lam ∈ totallySpacelike4 := by
  intro i j hij
  have hsp := hx₀ i j hij
  change minkowskiInner (x₀ i - x₀ j) (x₀ i - x₀ j) < 0 at hsp
  change minkowskiInner (p57_xDamp x₀ lam i - p57_xDamp x₀ lam j)
    (p57_xDamp x₀ lam i - p57_xDamp x₀ lam j) < 0
  rw [minkowskiInner_explicit] at hsp ⊢
  have hd0 : (p57_xDamp x₀ lam i - p57_xDamp x₀ lam j) 0 = lam * (x₀ i 0 - x₀ j 0) := by
    simp only [p57_xDamp, Pi.sub_apply, ↓reduceIte]; ring
  have hd1 : (p57_xDamp x₀ lam i - p57_xDamp x₀ lam j) 1 = x₀ i 1 - x₀ j 1 := rfl
  have hd2 : (p57_xDamp x₀ lam i - p57_xDamp x₀ lam j) 2 = x₀ i 2 - x₀ j 2 := rfl
  have hd3 : (p57_xDamp x₀ lam i - p57_xDamp x₀ lam j) 3 = x₀ i 3 - x₀ j 3 := rfl
  rw [hd0, hd1, hd2, hd3]
  have hsq : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
  have hlt : (lam * (x₀ i 0 - x₀ j 0)) * (lam * (x₀ i 0 - x₀ j 0)) ≤
      (x₀ i 0 - x₀ j 0) * (x₀ i 0 - x₀ j 0) := by
    have hdx : 0 ≤ (x₀ i 0 - x₀ j 0) ^ 2 := sq_nonneg _
    nlinarith
  simp only [Pi.sub_apply] at hsp
  linarith

lemma p57_exists_lam0_mem_permutedExtendedTube {x₀ : Fin 4 → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike4) :
    ∃ lam₀ : ℝ, lam₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      coeReal 4 (p57_xDamp x₀ lam₀) ∈ permutedExtendedTube 4 := by
  have hx0_ts : p57_xDamp x₀ 0 ∈ totallySpacelike4 :=
    p57_xDamp_mem_totallySpacelike4 hx₀ (by norm_num)
  have hnonpos : ∀ c : Fin 3 → ℝ,
      minkowskiInner (∑ j : Fin 3, c j • p57_realDiffs (p57_xDamp x₀ 0) j)
        (∑ j : Fin 3, c j • p57_realDiffs (p57_xDamp x₀ 0) j) ≤ 0 := fun c => by
    have hz0 : (∑ j : Fin 3, c j • p57_realDiffs (p57_xDamp x₀ 0) j) 0 = 0 := by
      simp [Fin.sum_univ_three, p57_realDiffs, p57_xDamp]
    rw [minkowskiInner_explicit, hz0]
    nlinarith [sq_nonneg ((∑ j : Fin 3, c j • p57_realDiffs (p57_xDamp x₀ 0) j) 1),
      sq_nonneg ((∑ j : Fin 3, c j • p57_realDiffs (p57_xDamp x₀ 0) j) 2),
      sq_nonneg ((∑ j : Fin 3, c j • p57_realDiffs (p57_xDamp x₀ 0) j) 3)]
  have h0_mem : coeReal 4 (p57_xDamp x₀ 0) ∈ permutedExtendedTube 4 := by
    have hdet : (gramDet4 (invariantMap4 (coeReal 4 (p57_xDamp x₀ 0)))).re ≤ 0 := by
      rw [p57_gramDet4_re_eq_det_gramRe (p57_invariantMap4_coeReal_im _)]
      let g := p57_gramRe (invariantMap4 (coeReal 4 (p57_xDamp x₀ 0)))
      change g.det ≤ 0
      have hg_d : ∀ a b : Fin 3,
          minkowskiInner (p57_realDiffs (p57_xDamp x₀ 0) a)
            (p57_realDiffs (p57_xDamp x₀ 0) b) = g a b := fun a b =>
        (p57_gramRe_coeRealCfg (p57_xDamp x₀ 0) a b).symm
      have hg00 : g 0 0 < 0 := by
        have h := hx0_ts 0 1 (by decide)
        change minkowskiInner (p57_realDiffs (p57_xDamp x₀ 0) 0)
          (p57_realDiffs (p57_xDamp x₀ 0) 0) < 0 at h
        rwa [hg_d 0 0] at h
      have hsym01 : g 0 1 = g 1 0 := p57_gramRe_symm _ 0 1
      have hsym02 : g 0 2 = g 2 0 := p57_gramRe_symm _ 0 2
      have hsym12 : g 1 2 = g 2 1 := p57_gramRe_symm _ 1 2
      let m11 := g 1 1 - g 0 1 ^ 2 / g 0 0
      let m22 := g 2 2 - g 0 2 ^ 2 / g 0 0
      let m12 := g 1 2 - g 0 1 * g 0 2 / g 0 0
      have hschur : ∀ u v : ℝ, m11 * u ^ 2 + 2 * m12 * u * v + m22 * v ^ 2 ≤ 0 := fun u v => by
        have hq := hnonpos ![-(u * g 0 1 + v * g 0 2) / g 0 0, u, v]
        rw [p57_minkowskiInner_sum_left] at hq
        simp_rw [p57_minkowskiInner_sum_right] at hq
        simp only [Fin.sum_univ_three] at hq
        have hsum_eq :
            (-(u * g 0 1 + v * g 0 2) / g 0 0) *
              ((-(u * g 0 1 + v * g 0 2) / g 0 0) * g 0 0 + u * g 0 1 + v * g 0 2) +
            u * ((-(u * g 0 1 + v * g 0 2) / g 0 0) * g 1 0 + u * g 1 1 + v * g 1 2) +
            v * ((-(u * g 0 1 + v * g 0 2) / g 0 0) * g 2 0 + u * g 2 1 + v * g 2 2) =
            m11 * u ^ 2 + 2 * m12 * u * v + m22 * v ^ 2 := by
          dsimp [m11, m22, m12]
          rw [← hsym01, ← hsym02, ← hsym12]
          field_simp [hg00.ne]; ring
        have hq' :
            (-(v * g 0 2) + -(u * g 0 1)) / g 0 0 *
              ((-(v * g 0 2) + -(u * g 0 1)) / g 0 0 * g 0 0 + u * g 0 1 + v * g 0 2) +
            u * ((-(v * g 0 2) + -(u * g 0 1)) / g 0 0 * g 1 0 + u * g 1 1 + v * g 1 2) +
            v * ((-(v * g 0 2) + -(u * g 0 1)) / g 0 0 * g 2 0 + u * g 2 1 + v * g 2 2) ≤ 0 := by
          simpa [p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_right, hg_d] using hq
        have hneg : (-(v * g 0 2) + -(u * g 0 1)) / g 0 0 = -(u * g 0 1 + v * g 0 2) / g 0 0 := by
          ring
        rw [hneg] at hq'
        linarith only [hq', hsum_eq]
      have hm11_le : m11 ≤ 0 := by simpa using hschur 1 0
      have hminor_nn : 0 ≤ m11 * m22 - m12 ^ 2 := by
        rcases eq_or_lt_of_le hm11_le with hm11_z | hm11_neg
        · have hm12_z : m12 = 0 := by
            by_contra hne
            have h1 := hschur ((1 - m22) / (2 * m12)) 1
            have hlin : m11 * ((1 - m22) / (2 * m12)) ^ 2 +
                2 * m12 * ((1 - m22) / (2 * m12)) * 1 + m22 * 1 ^ 2 = 1 := by
              rw [hm11_z]; field_simp [hne]; ring
            linarith only [h1, hlin]
          rw [hm11_z, hm12_z]; norm_num
        · have h1 := hschur m12 (-m11)
          have hlin : m11 * m12 ^ 2 + 2 * m12 * m12 * (-m11) + m22 * (-m11) ^ 2 =
              m11 * (m11 * m22 - m12 ^ 2) := by ring
          rw [hlin] at h1
          nlinarith only [hm11_neg, h1]
      rw [p57_schur_det_eq g (p57_gramRe_symm _) hg00.ne]
      exact mul_nonpos_of_nonpos_of_nonneg hg00.le hminor_nn
    exact p57_mem_permutedExtendedTube_of_gramDet_le_zero hx0_ts hdet
  have hcont : Continuous fun lam : ℝ => coeReal 4 (p57_xDamp x₀ lam) :=
    continuous_pi fun i => continuous_pi fun μ =>
      Complex.continuous_ofReal.comp
        ((continuous_apply μ).comp ((continuous_apply i).comp (p57_continuous_xDamp x₀)))
  have hopen : IsOpen ((fun lam : ℝ => coeReal 4 (p57_xDamp x₀ lam)) ⁻¹' permutedExtendedTube 4) :=
    (isOpen_permutedExtendedTube 4).preimage hcont
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  let lam₀ : ℝ := min (1 / 4) (δ / 2)
  refine ⟨lam₀, ⟨lt_min (by norm_num) (half_pos hδ_pos),
    (min_le_left _ _).trans_lt (by norm_num)⟩, hδ_sub ?_⟩
  rw [Metric.mem_ball, dist_zero_right,
    Real.norm_of_nonneg (le_min (by norm_num) (half_pos hδ_pos).le)]
  exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)

private def p57_PTxy : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private lemma p57_PTxy_lorentz :
    p57_PTxyᵀ * minkowskiMetricReal * p57_PTxy = minkowskiMetricReal := by
  ext i j; rcases p57_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p57_fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [p57_PTxy, minkowskiMetricReal, Matrix.mul_apply, Fin.sum_univ_four]

private lemma p57_PTxy_det : p57_PTxy.det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, p57_PTxy, Fin.succAbove]

private lemma p57_real_lorentz_preserves_inner {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : Mᵀ * minkowskiMetricReal * M = minkowskiMetricReal) (u v : Fin 4 → ℝ) :
    minkowskiInner (M *ᵥ u) (M *ᵥ v) = minkowskiInner u v := by
  dsimp [minkowskiInner]
  have h1 : dotProduct (M *ᵥ u) (minkowskiMetricReal *ᵥ (M *ᵥ v)) =
      dotProduct u (Mᵀ *ᵥ (minkowskiMetricReal *ᵥ (M *ᵥ v))) := by
    dsimp [dotProduct, Matrix.mulVec]; simp [Fin.sum_univ_four]; ring
  rw [h1]
  have h2 : Mᵀ *ᵥ (minkowskiMetricReal *ᵥ (M *ᵥ v)) = (Mᵀ * minkowskiMetricReal * M) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h2, hM]

lemma p57_exists_orthochronous_z_wedge (K : Set (Fin 4 → ℝ)) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_sp : ∀ w ∈ K, is_spacelike w) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      Mᵀ * minkowskiMetricReal * M = minkowskiMetricReal ∧
      M.det = 1 ∧
      0 < M 0 0 ∧
      (M *ᵥ ![1, 0, 0, 0]) ∈ forward_light_cone ∧
      ∀ w ∈ K, |(M *ᵥ w) 0| < (M *ᵥ w) 3 := by
  have h0_nsp : ¬ is_spacelike (0 : Fin 4 → ℝ) := by
    dsimp [is_spacelike]; rw [minkowskiInner_explicit]; norm_num
  have h0_sep : ∀ w ∈ K, minkowskiInner (0 : Fin 4 → ℝ) w ≥ 0 := fun w _ => by
    rw [minkowskiInner_explicit]; norm_num
  obtain ⟨Λ, hΛ_lor, hΛ_det, hΛ_w⟩ :=
    bhw_geometric_lemma K hK_comp hK_conv hK_sp 0 h0_nsp h0_sep
  let M₀ := Λ.val
  have he0 : M₀ *ᵥ ![1, 0, 0, 0] = fun μ => M₀ μ 0 := by
    ext μ; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hnorm0 : minkowskiInner (fun μ => M₀ μ 0) (fun μ => M₀ μ 0) = 1 := by
    rw [← he0, p57_real_lorentz_preserves_inner hΛ_lor, minkowskiInner_explicit]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [minkowskiInner_explicit] at hnorm0
  have h00_ne : M₀ 0 0 ≠ 0 := by
    intro h0; rw [h0] at hnorm0
    nlinarith [sq_nonneg (M₀ 1 0), sq_nonneg (M₀ 2 0), sq_nonneg (M₀ 3 0)]
  let M : Matrix (Fin 4) (Fin 4) ℝ := if 0 < M₀ 0 0 then M₀ else p57_PTxy * M₀
  have hM_lor : Mᵀ * minkowskiMetricReal * M = minkowskiMetricReal := by
    dsimp [M]; split_ifs
    · exact hΛ_lor
    · rw [Matrix.transpose_mul]
      have ha : (M₀ᵀ * p57_PTxyᵀ) * minkowskiMetricReal * (p57_PTxy * M₀) =
          M₀ᵀ * (p57_PTxyᵀ * minkowskiMetricReal * p57_PTxy) * M₀ := by simp [Matrix.mul_assoc]
      rw [ha, p57_PTxy_lorentz, hΛ_lor]
  have hM_det : M.det = 1 := by
    dsimp [M]; split_ifs
    · exact hΛ_det
    · rw [Matrix.det_mul, p57_PTxy_det, hΛ_det, mul_one]
  have hM_00 : 0 < M 0 0 := by
    dsimp [M]; split_ifs with hpos
    · exact hpos
    · have hneg : M₀ 0 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h00_ne
      have h0 : (p57_PTxy * M₀) 0 0 = -M₀ 0 0 := by
        simp [p57_PTxy, Matrix.mul_apply, Fin.sum_univ_four]
      linarith
  have hMe0 : (M *ᵥ ![1, 0, 0, 0]) ∈ forward_light_cone := by
    have h0 : (M *ᵥ ![1, 0, 0, 0]) 0 = M 0 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hmin : minkowskiInner (M *ᵥ ![1, 0, 0, 0]) (M *ᵥ ![1, 0, 0, 0]) = 1 := by
      rw [p57_real_lorentz_preserves_inner hM_lor, minkowskiInner_explicit]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by rw [h0]; exact hM_00, by rw [hmin]; exact zero_lt_one⟩
  refine ⟨M, hM_lor, hM_det, hM_00, hMe0, fun w hw => ?_⟩
  have hbw := hΛ_w w hw
  dsimp [M]; split_ifs
  · exact hbw
  · rw [← Matrix.mulVec_mulVec]
    have hpt0 : (p57_PTxy *ᵥ (M₀ *ᵥ w)) 0 = -(M₀ *ᵥ w) 0 := by
      simp [p57_PTxy, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hpt3 : (p57_PTxy *ᵥ (M₀ *ᵥ w)) 3 = (M₀ *ᵥ w) 3 := by
      simp [p57_PTxy, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hpt0, hpt3, abs_neg]; exact hbw

lemma p57_mem_convexHull_pair {v₁ v₂ w : Fin 4 → ℝ}
    (hw : w ∈ convexHull ℝ ({v₁, v₂} : Set (Fin 4 → ℝ))) :
    ∃ α ∈ Set.Icc (0 : ℝ) 1, w = (1 - α) • v₁ + α • v₂ := by
  let S : Set (Fin 4 → ℝ) := { u | ∃ α ∈ Set.Icc (0 : ℝ) 1, u = (1 - α) • v₁ + α • v₂ }
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ p q hp hq hpq
    refine ⟨p * a + q * b, ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩, ?_⟩
    ext μ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 1 - (p * a + q * b) = p * (1 - a) + q * (1 - b) := by linarith
    rw [h1]; ring
  have hsub : ({v₁, v₂} : Set (Fin 4 → ℝ)) ⊆ S := by
    rintro u (rfl | rfl)
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩; ext μ; simp
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩; ext μ; simp
  exact convexHull_min hsub hS_conv hw

lemma p57_three_tie_convex_neg {d1 d2 : Fin 4 → ℝ}
    (ha : minkowskiInner d1 d1 < 0) (hb : minkowskiInner d2 d2 < 0)
    (hca : minkowskiInner (d1 + d2) (d1 + d2) ≤ minkowskiInner d1 d1)
    (hcb : minkowskiInner (d1 + d2) (d1 + d2) ≤ minkowskiInner d2 d2)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    minkowskiInner ((1 - α) • d1 + α • d2) ((1 - α) • d1 + α • d2) < 0 := by
  let a := minkowskiInner d1 d1
  let b := minkowskiInner d2 d2
  let c := minkowskiInner (d1 + d2) (d1 + d2)
  have hc_lt : c < 0 := hca.trans_lt ha
  have hc_exp : 2 * minkowskiInner d1 d2 = c - a - b := by
    have h1 : c = a + 2 * minkowskiInner d1 d2 + b := by
      dsimp [c, a, b]
      rw [p57_minkowskiInner_add_left, p57_minkowskiInner_add_right,
        p57_minkowskiInner_add_right, p57_minkowskiInner_symm d2 d1]
      ring
    linarith
  have hq_exp : minkowskiInner ((1 - α) • d1 + α • d2) ((1 - α) • d1 + α • d2) =
      (1 - α) ^ 2 * a + α * (1 - α) * (c - a - b) + α ^ 2 * b := by
    rw [p57_minkowskiInner_add_left, p57_minkowskiInner_add_right, p57_minkowskiInner_add_right]
    simp only [p57_minkowskiInner_smul_left, p57_minkowskiInner_smul_right]
    rw [p57_minkowskiInner_symm d2 d1]
    dsimp [a, b] at hc_exp ⊢
    linear_combination α * (1 - α) * hc_exp
  rw [hq_exp]
  by_cases hhalf : α ≤ 1 / 2
  · by_cases h0 : α = 0
    · subst h0; linarith
    · have hpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm h0)
      have hid : (1 - α) ^ 2 * a + α * (1 - α) * (c - a - b) + α ^ 2 * b =
          (1 - α) * (1 - 2 * α) * a + α * (1 - 2 * α) * (c - b) + α ^ 2 * c := by ring
      rw [hid]
      have t1 : (1 - α) * (1 - 2 * α) * a ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) ha.le
      have t2 : α * (1 - 2 * α) * (c - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα0 (by linarith)) (by linarith only [hcb])
      have t3 : α ^ 2 * c < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hpos) hc_lt
      linarith
  · push Not at hhalf
    by_cases h1 : α = 1
    · subst h1; linarith
    · have hpos : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα1 h1)
      have hid : (1 - α) ^ 2 * a + α * (1 - α) * (c - a - b) + α ^ 2 * b =
          α * (2 * α - 1) * b + (1 - α) * (2 * α - 1) * (c - a) + (1 - α) ^ 2 * c := by ring
      rw [hid]
      have t1 : α * (2 * α - 1) * b ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα0 (by linarith)) hb.le
      have t2 : (1 - α) * (2 * α - 1) * (c - a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hpos.le (by linarith)) (by linarith only [hca])
      have t3 : (1 - α) ^ 2 * c < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hpos) hc_lt
      linarith


end

end QFT
