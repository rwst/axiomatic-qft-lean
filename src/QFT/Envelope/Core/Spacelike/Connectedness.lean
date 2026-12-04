import QFT.Envelope.Core.Statements
import QFT.Envelope.Core.Spacelike.CayleyAndOrtho

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Filter Complex Matrix
namespace QFT
noncomputable section

lemma branch_conn_nonpos {n : ℕ} (hn : 1 < n)
    {y₀ : Fin n → Fin 4 → ℝ} (hy₀_ts : y₀ ∈ totallySpacelike n)
    (hy₀_not : coeReal n y₀ ∉ permutedExtendedTube n)
    (hnonpos : ∀ v ∈ jost_convex_hull n y₀, minkowskiInner v v ≤ 0)
    {ρ₁ : ℝ} (hρ₁_pos : 0 < ρ₁) :
    ∃ δ > 0, δ ≤ ρ₁ ∧ ∀ z ∈ Metric.ball (coeReal n y₀) δ ∩ extended_tube_n n,
      JoinedIn
        ((⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp y₀ lam)) ρ₁) ∩
          permutedExtendedTube n)
        z (coeReal n (xDamp y₀ 0)) := by
  let U : Set (Fin n → Fin 4 → ℂ) :=
    (⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp y₀ lam)) ρ₁) ∩
      permutedExtendedTube n
  have hxDamp_one : xDamp y₀ 1 = y₀ := by ext i μ; by_cases hμ : μ = 0 <;> simp [xDamp, hμ]
  have hcont_zBary : Continuous fun p : ℝ × (Fin n → Fin 4 → ℂ) => zBary n p.1 p.2 := by
    refine continuous_pi fun i => continuous_pi fun μ => ?_
    have hp1 : Continuous fun p : ℝ × (Fin n → Fin 4 → ℂ) => p.1 := continuous_fst
    have hp2 : ∀ k : Fin n, Continuous fun p : ℝ × (Fin n → Fin 4 → ℂ) => p.2 k μ := fun k =>
      (continuous_apply μ).comp ((continuous_apply k).comp continuous_snd)
    dsimp [zBary]
    have hc1 : Continuous fun p : ℝ × (Fin n → Fin 4 → ℂ) => ((1 - p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.sub hp1)
    have hc2 : Continuous fun p : ℝ × (Fin n → Fin 4 → ℂ) =>
        ((p.1 / ((n : ℝ) - 1) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hp1.div_const _)
    exact (hc1.mul (hp2 i)).add (hc2.mul ((continuous_const.mul (hp2 ⟨0, Fin.pos i⟩)).add
      (continuous_const.mul (hp2 ⟨n - 1, Nat.sub_lt (Fin.pos i) zero_lt_one⟩))))
  have hcont_xDampC : Continuous fun lam : ℝ => coeReal n (xDamp y₀ lam) :=
    continuous_pi fun i => continuous_pi fun μ =>
      Complex.continuous_ofReal.comp
        ((continuous_apply μ).comp ((continuous_apply i).comp (continuous_xDamp y₀)))
  have hcont_xBary : Continuous fun p : ℝ × ℝ =>
      coeReal n (xBary n p.1 (xDamp y₀ p.2)) := by
    have heq : (fun p : ℝ × ℝ => coeReal n (xBary n p.1 (xDamp y₀ p.2))) =
        (fun p : ℝ × (Fin n → Fin 4 → ℂ) => zBary n p.1 p.2) ∘
          (fun p : ℝ × ℝ => (p.1, coeReal n (xDamp y₀ p.2))) := by
      ext p i μ; exact congrArg (fun f => f i μ) (coeReal_xBary p.1 (xDamp y₀ p.2))
    rw [heq]
    exact hcont_zBary.comp (continuous_fst.prodMk (hcont_xDampC.comp continuous_snd))
  let O1 : Set (ℝ × ℝ) := { p | dist (coeReal n (xBary n p.1 (xDamp y₀ p.2)))
    (coeReal n (xDamp y₀ p.2)) < ρ₁ / 2 }
  have hO1_open : IsOpen O1 :=
    isOpen_lt (continuous_dist.comp (hcont_xBary.prodMk (hcont_xDampC.comp continuous_snd)))
      continuous_const
  have hK1_sub : ({(0 : ℝ)} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ O1 := by
    rintro ⟨t, lam⟩ ⟨ht, _⟩
    change t = 0 at ht
    subst ht
    simp only [O1, Set.mem_ofPred_eq, xBary_zero, dist_self]
    exact half_pos hρ₁_pos
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := exists_uniform_ball_of_compact_subset_open (α := ℝ × ℝ)
    (isCompact_singleton.prod isCompact_Icc) hO1_open hK1_sub
  let α₀ : ℝ := min (1 / 2) (r₁ / 2)
  have hα₀_pos : 0 < α₀ := lt_min (by norm_num) (half_pos hr₁_pos)
  have hα₀_lt_one : α₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hα₀_lt_r1 : α₀ < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁_pos)
  have h_ball_lam : ∀ t ∈ Set.Icc (0 : ℝ) α₀, ∀ lam ∈ Set.Icc (0 : ℝ) 1,
      coeReal n (xBary n t (xDamp y₀ lam)) ∈
        Metric.ball (coeReal n (xDamp y₀ lam)) (ρ₁ / 2) := by
    intro t ht lam hlam
    have hmem : (t, lam) ∈ Metric.ball ((0 : ℝ), lam) r₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ (by rw [dist_self]; exact hr₁_pos)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt hα₀_lt_r1
    have hmem_O1 : (t, lam) ∈ O1 := hr₁_sub (0, lam) ⟨rfl, hlam⟩ hmem
    exact Metric.mem_ball.mpr hmem_O1
  let p_mid : Fin n → Fin 4 → ℂ := coeReal n (xBary n α₀ y₀)
  have hp_mid_et : p_mid ∈ extended_tube_n n := by
    refine (jost_theorem n (xBary n α₀ y₀) hn).mp ?_
    rw [← hxDamp_one]
    exact xBary_xDamp_mem_jost hn hy₀_ts hy₀_not hnonpos hα₀_pos hα₀_lt_one.le (by norm_num)
  have hp_mid_ball : p_mid ∈ Metric.ball (coeReal n y₀) (ρ₁ / 2) := by
    dsimp only [p_mid]
    rw [← hxDamp_one]
    exact h_ball_lam α₀ ⟨hα₀_pos.le, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
  have h_et_open : IsOpen (extended_tube_n n ∩ Metric.ball (coeReal n y₀) ρ₁) :=
    (extended_tube_is_open n).inter Metric.isOpen_ball
  obtain ⟨r_et, hr_et_pos, hr_et_sub⟩ := Metric.isOpen_iff.mp h_et_open p_mid
    ⟨hp_mid_et, Metric.ball_subset_ball (half_le_self hρ₁_pos.le) hp_mid_ball⟩
  let O2 : Set (ℝ × (Fin n → Fin 4 → ℂ)) := { q | zBary n q.1 q.2 ∈ Metric.ball (coeReal n y₀) ρ₁ }
  have hO2_open : IsOpen O2 := Metric.isOpen_ball.preimage hcont_zBary
  have hK2_sub : Set.Icc (0 : ℝ) α₀ ×ˢ ({coeReal n y₀} : Set _) ⊆ O2 := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    change z = coeReal n y₀ at hz
    subst hz
    change zBary n t (coeReal n y₀) ∈ Metric.ball (coeReal n y₀) ρ₁
    rw [← coeReal_xBary, ← hxDamp_one]
    exact Metric.ball_subset_ball (half_le_self hρ₁_pos.le)
      (h_ball_lam t ht 1 ⟨zero_le_one, le_rfl⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := exists_uniform_ball_of_compact_subset_open
    (α := ℝ × (Fin n → Fin 4 → ℂ)) (isCompact_Icc.prod isCompact_singleton) hO2_open hK2_sub
  have hcont_mid : Continuous fun z : Fin n → Fin 4 → ℂ => zBary n α₀ z := by
    simpa only [Function.comp_def, id_eq] using
      hcont_zBary.comp (continuous_const.prodMk continuous_id)
  have hp_mid_eq : zBary n α₀ (coeReal n y₀) = p_mid := (coeReal_xBary α₀ y₀).symm
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.continuousAt_iff.mp hcont_mid.continuousAt r_et hr_et_pos
  let δ : ℝ := min ρ₁ (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min hρ₁_pos (lt_min hδ₁_pos hδ₂_pos)
  refine ⟨δ, hδ_pos, min_le_left _ _, fun z ⟨hz_ball, hz_et⟩ => ?_⟩
  have hz_d1 : dist z (coeReal n y₀) < δ₁ :=
    (Metric.mem_ball.mp hz_ball).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hz_d2 : dist z (coeReal n y₀) < δ₂ :=
    (Metric.mem_ball.mp hz_ball).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h_U_mem : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Metric.ball (coeReal n (xDamp y₀ lam)) ρ₁,
      w ∈ permutedExtendedTube n → w ∈ U := fun lam hlam w hw_b hw_pet =>
    ⟨Set.mem_iUnion₂.mpr ⟨lam, hlam, hw_b⟩, hw_pet⟩
  have hj1 : JoinedIn U z (zBary n α₀ z) := by
    let γ1 : Path z (zBary n α₀ z) :=
      { toFun := fun t => zBary n (α₀ * (t : ℝ)) z
        continuous_toFun := by
          simpa only [Function.comp_def, Pi.mul_apply] using hcont_zBary.comp
            ((continuous_const.mul continuous_subtype_val).prodMk continuous_const)
        source' := by simp [zBary_zero]
        target' := by simp }
    refine ⟨γ1, fun t => ?_⟩
    have ht_icc : α₀ * (t : ℝ) ∈ Set.Icc (0 : ℝ) α₀ :=
      ⟨mul_nonneg hα₀_pos.le t.property.1, mul_le_of_le_one_right hα₀_pos.le t.property.2⟩
    have ht01 : α₀ * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht_icc.1, ht_icc.2.trans hα₀_lt_one.le⟩
    have hball_pt : (α₀ * (t : ℝ), z) ∈ Metric.ball (α₀ * (t : ℝ), coeReal n y₀) δ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (by rw [dist_self]; exact hδ₁_pos) hz_d1
    have hmem_O2 : (α₀ * (t : ℝ), z) ∈ O2 :=
      hδ₁_sub (α₀ * (t : ℝ), coeReal n y₀) ⟨ht_icc, rfl⟩ hball_pt
    have hball1 : γ1 t ∈ Metric.ball (coeReal n (xDamp y₀ 1)) ρ₁ := by
      rw [hxDamp_one]
      exact hmem_O2
    have het1 : γ1 t ∈ permutedExtendedTube n :=
      extended_tube_subset_permutedExtendedTube n
        (zBary_mem_extended_tube hn ht01.1 ht01.2 hz_et)
    exact h_U_mem 1 ⟨zero_le_one, le_rfl⟩ (γ1 t) hball1 het1
  have hj2 : JoinedIn U (zBary n α₀ z) p_mid := by
    have hz_mid_ball : zBary n α₀ z ∈ Metric.ball p_mid r_et := by
      rw [Metric.mem_ball, ← hp_mid_eq]
      exact hδ₂_sub hz_d2
    have hsub_U : Metric.ball p_mid r_et ⊆ U := fun w hw => by
      have h1 := hr_et_sub hw
      exact h_U_mem 1 ⟨zero_le_one, le_rfl⟩ w (by rw [hxDamp_one]; exact h1.2)
        (extended_tube_subset_permutedExtendedTube n h1.1)
    exact ((convex_ball p_mid r_et).isPathConnected
      (Metric.nonempty_ball.mpr hr_et_pos)).joinedIn _ hz_mid_ball _
        (Metric.mem_ball_self hr_et_pos) |>.mono hsub_U
  have hj3 : JoinedIn U p_mid (coeReal n (xBary n α₀ (xDamp y₀ 0))) := by
    let γ3 : Path p_mid (coeReal n (xBary n α₀ (xDamp y₀ 0))) :=
      { toFun := fun t => coeReal n (xBary n α₀ (xDamp y₀ (1 - (t : ℝ))))
        continuous_toFun := by
          simpa only [Function.comp_def, Pi.sub_apply] using hcont_xBary.comp
            (continuous_const.prodMk (continuous_const.sub continuous_subtype_val))
        source' := by simp [p_mid, hxDamp_one]
        target' := by simp }
    refine ⟨γ3, fun t => ?_⟩
    have hlam_icc : 1 - (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr t.property.2, sub_le_self 1 t.property.1⟩
    have hball3 : γ3 t ∈ Metric.ball (coeReal n (xDamp y₀ (1 - (t : ℝ)))) ρ₁ :=
      Metric.ball_subset_ball (half_le_self hρ₁_pos.le)
        (h_ball_lam α₀ ⟨hα₀_pos.le, le_rfl⟩ (1 - (t : ℝ)) hlam_icc)
    have het3 : γ3 t ∈ permutedExtendedTube n :=
      extended_tube_subset_permutedExtendedTube n
        ((jost_theorem n _ hn).mp (xBary_xDamp_mem_jost hn hy₀_ts hy₀_not hnonpos hα₀_pos
          hα₀_lt_one.le (abs_le.mpr ⟨by linarith [hlam_icc.1], by linarith [hlam_icc.2]⟩)))
    exact h_U_mem (1 - (t : ℝ)) hlam_icc (γ3 t) hball3 het3
  have hj4 : JoinedIn U (coeReal n (xBary n α₀ (xDamp y₀ 0))) (coeReal n (xDamp y₀ 0)) := by
    let γ4 : Path (coeReal n (xBary n α₀ (xDamp y₀ 0))) (coeReal n (xDamp y₀ 0)) :=
      { toFun := fun t => coeReal n (xBary n (α₀ * (1 - (t : ℝ))) (xDamp y₀ 0))
        continuous_toFun := by
          simpa only [Function.comp_def, Pi.mul_apply, Pi.sub_apply] using hcont_xBary.comp
            ((continuous_const.mul (continuous_const.sub continuous_subtype_val)).prodMk
              continuous_const)
        source' := by simp
        target' := by simp [xBary_zero] }
    refine ⟨γ4, fun t => ?_⟩
    have ht_icc : α₀ * (1 - (t : ℝ)) ∈ Set.Icc (0 : ℝ) α₀ :=
      ⟨mul_nonneg hα₀_pos.le (sub_nonneg.mpr t.property.2),
        mul_le_of_le_one_right hα₀_pos.le (sub_le_self 1 t.property.1)⟩
    have hball4 : γ4 t ∈ Metric.ball (coeReal n (xDamp y₀ 0)) ρ₁ :=
      Metric.ball_subset_ball (half_le_self hρ₁_pos.le)
        (h_ball_lam (α₀ * (1 - (t : ℝ))) ht_icc 0 ⟨le_rfl, zero_le_one⟩)
    have hpet4 : γ4 t ∈ permutedExtendedTube n := by
      rcases eq_or_lt_of_le ht_icc.1 with h0 | hpos
      · have heq : γ4 t = coeReal n (xDamp y₀ 0) := by
          dsimp [γ4]; rw [← h0, xBary_zero]
        rw [heq]
        exact xDamp_zero_mem_permutedExtendedTube hn hy₀_ts
      · exact extended_tube_subset_permutedExtendedTube n
          ((jost_theorem n _ hn).mp (xBary_xDamp_mem_jost hn hy₀_ts hy₀_not hnonpos hpos
            (ht_icc.2.trans hα₀_lt_one.le) (by norm_num)))
    exact h_U_mem 0 ⟨le_rfl, zero_le_one⟩ (γ4 t) hball4 hpet4
  exact ((hj1.trans hj2).trans hj3).trans hj4

private noncomputable def givens_yz (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  RealGivens.givens_xy 0 (-1) * RealGivens.givens_zx c s * RealGivens.givens_xy 0 1

private lemma isRealGivens_yz {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    RealGivens.IsRealGivens (givens_yz c s) := by
  refine RealGivens.IsRealGivens.mul ?_ (RealGivens.IsRealGivens.xy 0 1 (by ring))
  exact RealGivens.IsRealGivens.mul (RealGivens.IsRealGivens.xy 0 (-1) (by ring))
    (RealGivens.IsRealGivens.zx c s h)

private lemma givens_yz_mulVec (c s : ℝ) (v : Fin 4 → ℝ) :
    givens_yz c s *ᵥ v = ![v 0, v 1, c * v 2 - s * v 3, s * v 2 + c * v 3] := by
  dsimp [givens_yz]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, RealGivens.givens_xy_mulVec,
    RealGivens.givens_zx_mulVec, RealGivens.givens_xy_mulVec]
  ext μ
  fin_cases μ
  · simp
  · simp
  · simp; ring
  · simp

private lemma isRealGivens_flc {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : RealGivens.IsRealGivens G)
    {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) : G *ᵥ v ∈ forward_light_cone := by
  have hP := Geometry.PolarDecomposition.is_real_givens_proper G hG
  have hP_lor : Gᵀ * minkowskiMetricReal * G = minkowskiMetricReal := hP.1
  have hP_det : G.det = 1 := hP.2.1
  have hP_00 : 0 < G 0 0 := hP.2.2
  let GR : Matrix.GeneralLinearGroup (Fin 4) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero G (by rw [hP_det]; exact one_ne_zero)
  have h0 : (G *ᵥ v) 0 > 0 := by
    have hrow := lorentz_row_eq GR hP_lor
    have ha_sq := lorentz_row_00_sq GR hrow
    change G 0 0 ^ 2 = 1 + G 0 1 ^ 2 + G 0 2 ^ 2 + G 0 3 ^ 2 at ha_sq
    have hnorm := hv.2
    rw [minkowskiInner_explicit] at hnorm
    have h1 : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 < v 0 ^ 2 := by linarith
    have hcs : (G 0 1 * v 1 + G 0 2 * v 2 + G 0 3 * v 3) ^ 2 ≤
        (G 0 1 ^ 2 + G 0 2 ^ 2 + G 0 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
      have hid : (G 0 1 ^ 2 + G 0 2 ^ 2 + G 0 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
          (G 0 1 * v 1 + G 0 2 * v 2 + G 0 3 * v 3) ^ 2 =
          (G 0 1 * v 2 - G 0 2 * v 1) ^ 2 + (G 0 1 * v 3 - G 0 3 * v 1) ^ 2 +
          (G 0 2 * v 3 - G 0 3 * v 2) ^ 2 := by ring
      nlinarith [sq_nonneg (G 0 1 * v 2 - G 0 2 * v 1), sq_nonneg (G 0 1 * v 3 - G 0 3 * v 1),
        sq_nonneg (G 0 2 * v 3 - G 0 3 * v 2)]
    have hG0 : 0 < G 0 0 := hP_00
    have hv0 : 0 < v 0 := hv.1
    have hG_sp : G 0 1 ^ 2 + G 0 2 ^ 2 + G 0 3 ^ 2 < G 0 0 ^ 2 := by linarith
    have hprod : (G 0 1 * v 1 + G 0 2 * v 2 + G 0 3 * v 3) ^ 2 < (G 0 0 * v 0) ^ 2 := by
      have h1nn : 0 ≤ G 0 1 ^ 2 + G 0 2 ^ 2 + G 0 3 ^ 2 := by positivity
      have h2nn : 0 ≤ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by positivity
      calc (G 0 1 * v 1 + G 0 2 * v 2 + G 0 3 * v 3) ^ 2
          ≤ (G 0 1 ^ 2 + G 0 2 ^ 2 + G 0 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := hcs
        _ < G 0 0 ^ 2 * v 0 ^ 2 := by nlinarith
        _ = (G 0 0 * v 0) ^ 2 := by ring
    have hexp : (G *ᵥ v) 0 = G 0 0 * v 0 + (G 0 1 * v 1 + G 0 2 * v 2 + G 0 3 * v 3) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    rw [hexp]
    have hGv0 : 0 < G 0 0 * v 0 := mul_pos hG0 hv0
    nlinarith
  refine ⟨h0, ?_⟩
  rw [real_lorentz_preserves_inner hP_lor]
  exact hv.2

lemma real_lorentz_inv_props {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hG : Gᵀ * minkowskiMetricReal * G = minkowskiMetricReal) (hdet : G.det = 1) :
    let Ginv := minkowskiMetricReal * Gᵀ * minkowskiMetricReal
    Ginv * G = 1 ∧ G * Ginv = 1 ∧
      Ginvᵀ * minkowskiMetricReal * Ginv = minkowskiMetricReal ∧ Ginv.det = 1 := by
  intro Ginv
  have hinv_mul : Ginv * G = 1 := by
    calc Ginv * G = minkowskiMetricReal * (Gᵀ * minkowskiMetricReal * G) := by
          simp only [Ginv, Matrix.mul_assoc]
      _ = minkowskiMetricReal * minkowskiMetricReal := by rw [hG]
      _ = 1 := minkowskiMetricReal_sq
  have hmul_inv : G * Ginv = 1 := mul_eq_one_comm.mpr hinv_mul
  have hm_sym : minkowskiMetricRealᵀ = minkowskiMetricReal := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMetricReal]
  have hinv_lor : Ginvᵀ * minkowskiMetricReal * Ginv = minkowskiMetricReal := by
    dsimp [Ginv]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hm_sym]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc minkowskiMetricReal minkowskiMetricReal _, minkowskiMetricReal_sq,
      Matrix.one_mul, ← Matrix.mul_assoc minkowskiMetricReal Gᵀ minkowskiMetricReal]
    have hmul' : G * (minkowskiMetricReal * Gᵀ * minkowskiMetricReal) = 1 := hmul_inv
    rw [hmul', Matrix.mul_one]
  have hinv_det : Ginv.det = 1 := by
    have h1 := congrArg Matrix.det hmul_inv
    rw [Matrix.det_mul, hdet, one_mul, Matrix.det_one] at h1
    exact h1
  exact ⟨hinv_mul, hmul_inv, hinv_lor, hinv_det⟩

private lemma rank1_contradiction {n : ℕ} (hn : 1 < n)
    {y₀ : Fin n → Fin 4 → ℝ} (hy₀_ts : y₀ ∈ totallySpacelike n)
    (hy₀_not : coeReal n y₀ ∉ permutedExtendedTube n)
    {G10 : Matrix (Fin 4) (Fin 4) ℝ} (hG10_ig : RealGivens.IsRealGivens G10)
    {sgn_ref : ℝ} (hsgn_or : sgn_ref = 1 ∨ sgn_ref = -1)
    (hrank1 : ∀ j : Fin (n - 1), (sgn_ref • (G10 *ᵥ dVec y₀ j)) 2 = 0 ∧
      (sgn_ref • (G10 *ᵥ dVec y₀ j)) 3 = 0) : False := by
  have hG10_lor : G10ᵀ * minkowskiMetricReal * G10 = minkowskiMetricReal :=
    (Geometry.PolarDecomposition.is_real_givens_proper G10 hG10_ig).1
  have hG10_det : G10.det = 1 :=
    (Geometry.PolarDecomposition.is_real_givens_proper G10 hG10_ig).2.1
  have hsgn_sq : sgn_ref ^ 2 = 1 := by rcases hsgn_or with h | h <;> simp [h]
  let y₁ : Fin n → Fin 4 → ℝ := fun i => sgn_ref • (G10 *ᵥ y₀ i)
  have hy₁_ts : y₁ ∈ totallySpacelike n := by
    intro i j hij
    have hsub : y₁ i - y₁ j = sgn_ref • (G10 *ᵥ (y₀ i - y₀ j)) := by
      dsimp [y₁]; rw [← smul_sub, ← Matrix.mulVec_sub]
    change minkowskiInner (y₁ i - y₁ j) (y₁ i - y₁ j) < 0
    rw [hsub, mi_smul_left, mi_smul_right, real_lorentz_preserves_inner hG10_lor]
    have hsp := hy₀_ts i j hij
    change minkowskiInner (y₀ i - y₀ j) (y₀ i - y₀ j) < 0 at hsp
    nlinarith only [hsp, hsgn_sq]
  have hy₁_23 : ∀ i j : Fin n, (y₁ i - y₁ j) 2 = 0 ∧ (y₁ i - y₁ j) 3 = 0 := by
    have hd : ∀ k : Fin (n - 1), dVec y₁ k = sgn_ref • (G10 *ᵥ dVec y₀ k) := fun k => by
      dsimp [y₁, dVec]; rw [← smul_sub, ← Matrix.mulVec_sub]
    have h0k : ∀ k : ℕ, (hk : k < n) →
        (y₁ ⟨0, by omega⟩ - y₁ ⟨k, hk⟩) 2 = 0 ∧ (y₁ ⟨0, by omega⟩ - y₁ ⟨k, hk⟩) 3 = 0 := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < n := by omega
        have hstep : y₁ ⟨0, by omega⟩ - y₁ ⟨k + 1, hk⟩ =
            (y₁ ⟨0, by omega⟩ - y₁ ⟨k, hk_lt⟩) + dVec y₁ ⟨k, by omega⟩ := by
          ext μ; simp [dVec]
        have h23 := hrank1 ⟨k, by omega⟩
        rw [← hd ⟨k, by omega⟩] at h23
        rw [hstep, Pi.add_apply, Pi.add_apply, (ih hk_lt).1, (ih hk_lt).2, h23.1, h23.2]
        exact ⟨add_zero 0, add_zero 0⟩
    intro i j
    have hsub : y₁ i - y₁ j = (y₁ ⟨0, by omega⟩ - y₁ j) - (y₁ ⟨0, by omega⟩ - y₁ i) := by
      ext μ; simp
    have hj23 := h0k j.val j.isLt
    have hi23 := h0k i.val i.isLt
    simp only [Fin.eta] at hj23 hi23
    rw [hsub]
    refine ⟨?_, ?_⟩
    · change (y₁ ⟨0, by omega⟩ - y₁ j) 2 - (y₁ ⟨0, by omega⟩ - y₁ i) 2 = 0
      rw [hj23.1, hi23.1, sub_zero]
    · change (y₁ ⟨0, by omega⟩ - y₁ j) 3 - (y₁ ⟨0, by omega⟩ - y₁ i) 3 = 0
      rw [hj23.2, hi23.2, sub_zero]
  let f1 : Fin n → ℝ := fun i => y₁ i 1
  have hf1_inj : Function.Injective f1 := by
    intro i j heq
    by_contra hij
    have hsp := hy₁_ts i j hij
    change minkowskiInner (y₁ i - y₁ j) (y₁ i - y₁ j) < 0 at hsp
    rw [minkowskiInner_explicit, (hy₁_23 i j).1, (hy₁_23 i j).2] at hsp
    have h10 : (y₁ i - y₁ j) 1 = 0 := by simp [f1] at heq; simp [heq]
    rw [h10] at hsp
    nlinarith only [hsp, sq_nonneg ((y₁ i - y₁ j) 0)]
  let π : Equiv.Perm (Fin n) := Tuple.sort f1
  have h_strict : StrictMono (f1 ∘ π) :=
    (Tuple.monotone_sort f1).strictMono_of_injective (hf1_inj.comp π.injective)
  have hy₁_pet : coeReal n y₁ ∈ permutedExtendedTube n := by
    refine jost_perm_mem_permutedExtendedTube hn π ?_
    intro u hu
    have hu_prop : u ∈ { v : Fin 4 → ℝ | v 2 = 0 ∧ v 3 = 0 ∧ |v 0| < -v 1 } := by
      refine convexHull_min ?_ ?_ hu
      · rintro v ⟨i, hi, rfl⟩
        have hlt : i < (⟨i.val + 1, hi⟩ : Fin n) := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
        have hfl := h_strict hlt
        change y₁ (π i) 1 < y₁ (π ⟨i.val + 1, hi⟩) 1 at hfl
        have hne : π i ≠ π ⟨i.val + 1, hi⟩ := fun h => hlt.ne (π.injective h)
        have hsp := hy₁_ts (π i) (π ⟨i.val + 1, hi⟩) hne
        change minkowskiInner (y₁ (π i) - y₁ (π ⟨i.val + 1, hi⟩))
          (y₁ (π i) - y₁ (π ⟨i.val + 1, hi⟩)) < 0 at hsp
        have h23 := hy₁_23 (π i) (π ⟨i.val + 1, hi⟩)
        rw [minkowskiInner_explicit, h23.1, h23.2] at hsp
        refine ⟨h23.1, h23.2, ?_⟩
        let dv := y₁ (π i) - y₁ (π ⟨i.val + 1, hi⟩)
        have h1neg : 0 < -dv 1 := by
          change 0 < -(y₁ (π i) 1 - y₁ (π ⟨i.val + 1, hi⟩) 1)
          linarith only [hfl]
        have hsq : dv 0 ^ 2 < (-dv 1) ^ 2 := by
          have h0m : dv 0 * dv 0 = dv 0 ^ 2 := by ring
          have h1m : dv 1 * dv 1 = (-dv 1) ^ 2 := by ring
          change dv 0 * dv 0 - dv 1 * dv 1 - 0 * 0 - 0 * 0 < 0 at hsp
          linarith only [hsp, h0m, h1m]
        have habs : |dv 0| < |-dv 1| := sq_lt_sq.mp hsq
        rwa [abs_of_pos h1neg] at habs
      · intro a ha b hb x y hx hy hxy
        refine ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], ?_⟩
        have h0 : |(x • a + y • b) 0| ≤ x * |a 0| + y * |b 0| := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc |x * a 0 + y * b 0| ≤ |x * a 0| + |y * b 0| := abs_add_le _ _
            _ = x * |a 0| + y * |b 0| := by rw [abs_mul, abs_mul, abs_of_nonneg hx,
                abs_of_nonneg hy]
        have h1 : -(x • a + y • b) 1 = x * (-a 1) + y * (-b 1) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1]
        rcases eq_or_lt_of_le hx with rfl | hx_pos
        · have hy_pos : 0 < y := by linarith
          have hlt2 : y * |b 0| < y * (-b 1) := mul_lt_mul_of_pos_left hb.2.2 hy_pos
          linarith only [h0, hlt2]
        · have hlt1 : x * |a 0| < x * (-a 1) := mul_lt_mul_of_pos_left ha.2.2 hx_pos
          have hle2 : y * |b 0| ≤ y * (-b 1) := mul_le_mul_of_nonneg_left hb.2.2.le hy
          linarith only [h0, hlt1, hle2]
    change minkowskiInner u u < 0
    rw [minkowskiInner_explicit, hu_prop.1, hu_prop.2.1]
    have h1pos : 0 ≤ -u 1 := (abs_nonneg (u 0)).trans_lt hu_prop.2.2 |>.le
    have habs : |u 0| < |-u 1| := by rw [abs_of_nonneg h1pos]; exact hu_prop.2.2
    have hsq : u 0 ^ 2 < (-u 1) ^ 2 := sq_lt_sq.mpr habs
    linarith only [hsq, show u 0 * u 0 = u 0 ^ 2 by ring, show u 1 * u 1 = (-u 1) ^ 2 by ring]
  let Ginv : Matrix (Fin 4) (Fin 4) ℝ := minkowskiMetricReal * G10ᵀ * minkowskiMetricReal
  have hGinv := real_lorentz_inv_props hG10_lor hG10_det
  let M_inv : Matrix (Fin 4) (Fin 4) ℝ := sgn_ref • Ginv
  have hM_lor : M_invᵀ * minkowskiMetricReal * M_inv = minkowskiMetricReal := by
    rcases hsgn_or with hs1 | hsm1
    · have hM1 : M_inv = Ginv := by simp [M_inv, hs1]
      rw [hM1]; exact hGinv.2.2.1
    · have hM1 : M_inv = -Ginv := by simp [M_inv, hsm1]
      rw [hM1, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      exact hGinv.2.2.1
  have hM_det : M_inv.det = 1 := by
    rcases hsgn_or with hs1 | hsm1
    · have hM1 : M_inv = Ginv := by simp [M_inv, hs1]
      rw [hM1]; exact hGinv.2.2.2
    · have hM1 : M_inv = -Ginv := by simp [M_inv, hsm1]
      rw [hM1, Matrix.det_neg, Fintype.card_fin, hGinv.2.2.2]; norm_num
  let Λ_inv := realLorentzC M_inv hM_lor hM_det
  have hy₀_eq : coeReal n y₀ = Λ_inv • coeReal n y₁ := by
    ext i μ
    change ((y₀ i μ : ℝ) : ℂ) = ((M_inv.map Complex.ofReal) *ᵥ coeReal n y₁ i) μ
    have hreal : y₀ i = M_inv *ᵥ y₁ i := by
      rcases hsgn_or with hs1 | hsm1
      · have hM1 : M_inv = Ginv := by simp [M_inv, hs1]
        have hy1 : y₁ i = G10 *ᵥ y₀ i := by simp [y₁, hs1]
        rw [hM1, hy1, Matrix.mulVec_mulVec, hGinv.1, Matrix.one_mulVec]
      · have hM1 : M_inv = -Ginv := by simp [M_inv, hsm1]
        have hy1 : y₁ i = -(G10 *ᵥ y₀ i) := by simp [y₁, hsm1]
        rw [hM1, hy1, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg,
          Matrix.mulVec_mulVec, hGinv.1, Matrix.one_mulVec]
    rw [hreal]
    simp [coeReal, Matrix.mulVec, dotProduct]
  exact hy₀_not (hy₀_eq ▸ permutedExtendedTube_lorentz_invariant n Λ_inv hy₁_pet)

lemma exists_ref_frame {n : ℕ} (hn : 1 < n)
    {y₀ : Fin n → Fin 4 → ℝ} (hy₀_ts : y₀ ∈ totallySpacelike n)
    (hy₀_not : coeReal n y₀ ∉ permutedExtendedTube n)
    (htype1 : ∃ v₀ ∈ jost_convex_hull n y₀, 0 < minkowskiInner v₀ v₀) :
    ∃ (G_ref : Matrix (Fin 4) (Fin 4) ℝ) (sgn_ref : ℝ) (w : Fin (n - 1) → ℝ)
      (m₀ : ℝ) (j₀ j₁ : Fin (n - 1)),
      RealGivens.IsRealGivens G_ref ∧ (sgn_ref = 1 ∨ sgn_ref = -1) ∧
      (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧ 0 < m₀ ∧
      (let dC := fun j => sgn_ref • (G_ref *ᵥ dVec y₀ j)
       (∑ j, w j • dC j) = ![m₀, 0, 0, 0] ∧
       dC j₀ 2 = 0 ∧ dC j₀ 3 = 0 ∧ 0 < dC j₀ 1 ∧
       dC j₁ 3 = 0 ∧ 0 < dC j₁ 2 ∧
       ((∀ j, dC j 3 = 0) ∨ (∃ j₂ : Fin (n - 1), dC j₂ 3 ≠ 0))) := by
  rcases htype1 with ⟨v₀, hv₀_hull, hv₀_pos⟩
  have hv₀_comb : ∃ c : Fin (n - 1) → ℝ,
      (∀ j, 0 ≤ c j) ∧ (∑ j, c j = 1) ∧ v₀ = ∑ j, c j • dVec y₀ j := by
    let S : Set (Fin 4 → ℝ) := { u | ∃ c : Fin (n - 1) → ℝ,
      (∀ j, 0 ≤ c j) ∧ (∑ j, c j = 1) ∧ u = ∑ j, c j • dVec y₀ j }
    have hS_conv : Convex ℝ S := by
      rintro u₁ ⟨c₁, hc1nn, hc1s, rfl⟩ u₂ ⟨c₂, hc2nn, hc2s, rfl⟩ a b ha hb hab
      refine ⟨fun j => a * c₁ j + b * c₂ j, fun j => add_nonneg (mul_nonneg ha (hc1nn j))
        (mul_nonneg hb (hc2nn j)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1s, hc2s]; linarith
      · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, smul_smul, ← add_smul]
    have h_sub : jost_differences_n n y₀ ⊆ S := by
      rintro v ⟨i, hi, rfl⟩
      let k₀ : Fin (n - 1) := ⟨i.val, by omega⟩
      refine ⟨fun j => if j = k₀ then 1 else 0,
        fun j => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
      · simp
      · simp [dVec, k₀]
    exact convexHull_min h_sub hS_conv hv₀_hull
  rcases hv₀_comb with ⟨c₀, hc0_nn, hc0_sum, rfl⟩
  have hden : 0 < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : 1 ≤ n := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  let blend : ℝ → Fin 4 → ℝ := fun ε =>
    ∑ j : Fin (n - 1), ((1 - ε) * c₀ j + ε / ((n : ℝ) - 1)) • dVec y₀ j
  have hcont_blend : Continuous fun ε : ℝ => minkowskiInner (blend ε) (blend ε) := by
    have hcb : Continuous blend := continuous_finsetSum Finset.univ fun j _ =>
      Continuous.smul
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.div_const _))
        continuous_const
    exact continuous_minkowskiInner_self.comp hcb
  have hbl0 : 0 < minkowskiInner (blend 0) (blend 0) := by simpa [blend] using hv₀_pos
  obtain ⟨r_b, hr_b_pos, hr_b⟩ := Metric.continuousAt_iff.mp hcont_blend.continuousAt
    (minkowskiInner (blend 0) (blend 0) / 2) (half_pos hbl0)
  let ε₀ : ℝ := min (1 / 2) (r_b / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (half_pos hr_b_pos)
  have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let w : Fin (n - 1) → ℝ := fun j => (1 - ε₀) * c₀ j + ε₀ / ((n : ℝ) - 1)
  have hw_pos : ∀ j, 0 < w j := fun j => by
    have h1 : 0 ≤ (1 - ε₀) * c₀ j := mul_nonneg (by linarith) (hc0_nn j)
    linarith [div_pos hε₀_pos hden]
  have hw_sum : ∑ j, w j = 1 := by
    dsimp [w]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hc0_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnm1]
    field_simp [hden.ne']
    ring
  let U : Fin 4 → ℝ := ∑ j, w j • dVec y₀ j
  have hU_pos : 0 < minkowskiInner U U := by
    have hd : dist ε₀ 0 < r_b := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε₀_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hr_b_pos)
    have h1 := (abs_lt.mp (hr_b hd)).1
    have hUeq : blend ε₀ = U := rfl
    rw [hUeq] at h1
    linarith
  let m₀ : ℝ := Real.sqrt (minkowskiInner U U)
  have hm₀_pos : 0 < m₀ := Real.sqrt_pos.mpr hU_pos
  have hm₀_sq : m₀ ^ 2 = minkowskiInner U U := Real.sq_sqrt hU_pos.le
  have hU0_ne : U 0 ≠ 0 := by
    intro h0
    rw [minkowskiInner_explicit, h0] at hU_pos
    nlinarith [sq_nonneg (U 1), sq_nonneg (U 2), sq_nonneg (U 3)]
  let sgn_ref : ℝ := if 0 < U 0 then 1 else -1
  have hsgn_or : sgn_ref = 1 ∨ sgn_ref = -1 := by dsimp [sgn_ref]; split_ifs <;> simp
  have hsgn_sq : sgn_ref ^ 2 = 1 := by rcases hsgn_or with h | h <;> simp [h]
  let Uunit : Fin 4 → ℝ := (sgn_ref / m₀) • U
  have hUunit_0 : 0 < Uunit 0 := by
    dsimp [Uunit, sgn_ref]
    split_ifs with h0
    · exact mul_pos (div_pos one_pos hm₀_pos) h0
    · have h0neg : U 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) hU0_ne
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) hm₀_pos) h0neg
  have hUunit_shell : Uunit 0 ^ 2 - (Uunit 1 ^ 2 + Uunit 2 ^ 2 + Uunit 3 ^ 2) = 1 := by
    have hm : minkowskiInner Uunit Uunit = 1 := by
      dsimp [Uunit]
      rw [mi_smul_left, mi_smul_right, ← hm₀_sq]
      have hne : m₀ ≠ 0 := hm₀_pos.ne'
      calc (sgn_ref / m₀) * ((sgn_ref / m₀) * m₀ ^ 2) = sgn_ref ^ 2 * (m₀ ^ 2 / m₀ ^ 2) := by ring
        _ = 1 := by rw [hsgn_sq, div_self (sq_pos_of_pos hm₀_pos).ne', mul_one]
    rw [minkowskiInner_explicit] at hm
    linarith
  obtain ⟨G_U, hG_U, hG_U_eq⟩ := RealGivens.reduce_to_e0 Uunit hUunit_shell hUunit_0
  have hG_U_lor : G_Uᵀ * minkowskiMetricReal * G_U = minkowskiMetricReal :=
    (Geometry.PolarDecomposition.real_givens_pol G_U hG_U).property.1
  have hG_U_U : G_U *ᵥ U = ![sgn_ref * m₀, 0, 0, 0] := by
    have hU : U = (sgn_ref * m₀) • Uunit := by
      ext μ
      change U μ = (sgn_ref * m₀) * ((sgn_ref / m₀) * U μ)
      have hne : m₀ ≠ 0 := hm₀_pos.ne'
      calc U μ = sgn_ref ^ 2 * (m₀ / m₀) * U μ := by rw [hsgn_sq, div_self hne]; ring
        _ = sgn_ref * m₀ * (sgn_ref / m₀ * U μ) := by ring
    rw [hU, Matrix.mulVec_smul, hG_U_eq]
    ext μ; fin_cases μ <;> simp
  let v0 : Fin (n - 1) → Fin 4 → ℝ := fun j => sgn_ref • (G_U *ᵥ dVec y₀ j)
  have hv0_U : ∑ j, w j • v0 j = ![m₀, 0, 0, 0] := by
    have h1 : ∑ j, w j • v0 j = sgn_ref • (G_U *ᵥ U) := by
      dsimp [v0, U]
      rw [Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, smul_smul, smul_smul, mul_comm]
    rw [h1, hG_U_U]
    ext μ
    fin_cases μ
    · change sgn_ref * (sgn_ref * m₀) = m₀
      calc sgn_ref * (sgn_ref * m₀) = sgn_ref ^ 2 * m₀ := by ring
        _ = m₀ := by rw [hsgn_sq, one_mul]
    · simp
    · simp
    · simp
  let j₀ : Fin (n - 1) := ⟨0, by omega⟩
  have hj₀_sp : 0 < v0 j₀ 1 ^ 2 + v0 j₀ 2 ^ 2 + v0 j₀ 3 ^ 2 := by
    have hsp : minkowskiInner (dVec y₀ j₀) (dVec y₀ j₀) < 0 :=
      hy₀_ts ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have hv_sp : minkowskiInner (v0 j₀) (v0 j₀) < 0 := by
      dsimp [v0]
      rw [mi_smul_left, mi_smul_right, real_lorentz_preserves_inner hG_U_lor]
      nlinarith [hsgn_sq]
    rw [minkowskiInner_explicit] at hv_sp
    nlinarith [sq_nonneg (v0 j₀ 0)]
  let r_A : ℝ := Real.sqrt (v0 j₀ 1 ^ 2 + v0 j₀ 2 ^ 2 + v0 j₀ 3 ^ 2)
  have hrA_pos : 0 < r_A := Real.sqrt_pos.mpr hj₀_sp
  have hG₁_e0 : ∀ c s, c ^ 2 + s ^ 2 = 1 →
      (RealGivens.givens_xy c s) *ᵥ ![m₀, 0, 0, 0] = ![m₀, 0, 0, 0] := fun c s _ => by
    ext μ; fin_cases μ <;> simp [RealGivens.givens_xy, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hG₁_0_eq : ∃ G₁ : Matrix (Fin 4) (Fin 4) ℝ,
      RealGivens.IsRealGivens G₁ ∧ G₁ *ᵥ ![m₀, 0, 0, 0] = ![m₀, 0, 0, 0] ∧
      G₁ *ᵥ v0 j₀ = ![v0 j₀ 0, r_A, 0, 0] := by
    obtain ⟨c1, s1, hc1, hs1, hsq1⟩ := RealGivens.reduce_v3_to_0 0 (v0 j₀ 1) (v0 j₀ 3)
    let w1 := RealGivens.givens_zx c1 s1 *ᵥ v0 j₀
    have hw1_0 : w1 0 = v0 j₀ 0 := by dsimp [w1]; rw [RealGivens.givens_zx_mulVec]; rfl
    have hw1_1 : w1 1 = c1 * v0 j₀ 1 + s1 * v0 j₀ 3 := by
      dsimp [w1]; rw [RealGivens.givens_zx_mulVec]; rfl
    have hw1_2 : w1 2 = v0 j₀ 2 := by dsimp [w1]; rw [RealGivens.givens_zx_mulVec]; rfl
    have hw1_3 : w1 3 = 0 := by dsimp [w1]; rw [RealGivens.givens_zx_mulVec]; exact hs1
    obtain ⟨c2, s2, hc2, hs2, hsq2⟩ := RealGivens.reduce_v2_to_0 0 (w1 1) (w1 2) 0
    let w2 := RealGivens.givens_xy c2 s2 *ᵥ w1
    have hw2_0 : w2 0 = v0 j₀ 0 := by dsimp [w2]; rw [RealGivens.givens_xy_mulVec]; exact hw1_0
    have hw2_1 : w2 1 = c2 * w1 1 - s2 * w1 2 := by
      dsimp [w2]; rw [RealGivens.givens_xy_mulVec]; rfl
    have hw2_2 : w2 2 = 0 := by dsimp [w2]; rw [RealGivens.givens_xy_mulVec]; exact hs2
    have hw2_3 : w2 3 = 0 := by dsimp [w2]; rw [RealGivens.givens_xy_mulVec]; exact hw1_3
    have hw2_1_sq : w2 1 ^ 2 = r_A ^ 2 := by
      rw [hw2_1, hsq2, hw1_1, hw1_2, hsq1, Real.sq_sqrt hj₀_sp.le]
      ring
    have hw2_1_ne : w2 1 ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hw2_1_sq
      have hpos : 0 < r_A ^ 2 := sq_pos_of_pos hrA_pos
      linarith
    let c3 : ℝ := if 0 < w2 1 then 1 else -1
    have hc3_sq : c3 ^ 2 + (0 : ℝ) ^ 2 = 1 := by dsimp [c3]; split_ifs <;> norm_num
    let Gtot := RealGivens.givens_xy c3 0 * RealGivens.givens_xy c2 s2 *
      RealGivens.givens_zx c1 s1
    have hGtot_ig : RealGivens.IsRealGivens Gtot :=
      RealGivens.IsRealGivens.mul
        (RealGivens.IsRealGivens.mul (RealGivens.IsRealGivens.xy c3 0 hc3_sq)
          (RealGivens.IsRealGivens.xy c2 s2 hc2))
        (RealGivens.IsRealGivens.zx c1 s1 hc1)
    refine ⟨Gtot, hGtot_ig, ?_, ?_⟩
    · dsimp [Gtot]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show RealGivens.givens_zx c1 s1 *ᵥ ![m₀, 0, 0, 0] = ![m₀, 0, 0, 0] by
          ext μ; fin_cases μ <;> simp [RealGivens.givens_zx, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four],
        hG₁_e0 c2 s2 hc2, hG₁_e0 c3 0 hc3_sq]
    · dsimp [Gtot]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change RealGivens.givens_xy c3 0 *ᵥ w2 = ![v0 j₀ 0, r_A, 0, 0]
      rw [RealGivens.givens_xy_mulVec, hw2_0, hw2_2, hw2_3]
      ext μ
      fin_cases μ
      · rfl
      · change c3 * w2 1 - 0 * 0 = r_A
        have hpos : c3 * w2 1 = |w2 1| := by
          dsimp [c3]
          split_ifs with h
          · rw [one_mul, abs_of_pos h]
          · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hw2_1_ne)]
        have habs : |w2 1| = r_A := by
          rw [← Real.sqrt_sq_eq_abs, hw2_1_sq, Real.sqrt_sq hrA_pos.le]
        linarith
      · simp
      · simp
  rcases hG₁_0_eq with ⟨G₁, hG₁_ig, hG₁_U, hG₁_j₀⟩
  let v1 : Fin (n - 1) → Fin 4 → ℝ := fun j => G₁ *ᵥ v0 j
  have hv1_U : ∑ j, w j • v1 j = ![m₀, 0, 0, 0] := by
    have h1 : ∑ j, w j • v1 j = G₁ *ᵥ (∑ j, w j • v0 j) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change w j • (G₁ *ᵥ v0 j) = G₁ *ᵥ (w j • v0 j)
      rw [← Matrix.mulVec_smul]
    rw [h1, hv0_U, hG₁_U]
  have hv1_j0_0 : v1 j₀ 0 = v0 j₀ 0 := by dsimp [v1]; rw [hG₁_j₀]; rfl
  have hv1_j0_1 : v1 j₀ 1 = r_A := by dsimp [v1]; rw [hG₁_j₀]; rfl
  have hv1_j0_2 : v1 j₀ 2 = 0 := by dsimp [v1]; rw [hG₁_j₀]; rfl
  have hv1_j0_3 : v1 j₀ 3 = 0 := by dsimp [v1]; rw [hG₁_j₀]; rfl
  by_cases hrank1 : ∀ j : Fin (n - 1), v1 j 2 = 0 ∧ v1 j 3 = 0
  · exfalso
    refine rank1_contradiction hn hy₀_ts hy₀_not
      (RealGivens.IsRealGivens.mul hG₁_ig hG_U) hsgn_or fun j => ?_
    have h1 := hrank1 j
    have heqv : v1 j = sgn_ref • ((G₁ * G_U) *ᵥ dVec y₀ j) := by
      dsimp [v1, v0]; rw [← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    rwa [← heqv]
  · have hex_j1 : ∃ j₁ : Fin (n - 1), v1 j₁ 2 ≠ 0 ∨ v1 j₁ 3 ≠ 0 := by
      by_contra hnone
      apply hrank1
      intro j
      by_contra hj
      apply hnone
      exact ⟨j, not_and_or.mp hj⟩
    rcases hex_j1 with ⟨j₁, hj1_ne⟩
    have hcs_ex : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
        s * v1 j₁ 2 + c * v1 j₁ 3 = 0 ∧ 0 < c * v1 j₁ 2 - s * v1 j₁ 3 := by
      obtain ⟨c₀, s₀, hc0, hs0, hsq0⟩ := RealGivens.reduce_v2_to_0 0 (v1 j₁ 2) (v1 j₁ 3) 0
      have hj1_sq : 0 < v1 j₁ 2 ^ 2 + v1 j₁ 3 ^ 2 := by
        rcases hj1_ne with h2 | h3
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h2) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h3)
      have hdiff_ne : c₀ * v1 j₁ 2 - s₀ * v1 j₁ 3 ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hsq0; linarith only [hsq0, hj1_sq]
      by_cases hp : 0 < c₀ * v1 j₁ 2 - s₀ * v1 j₁ 3
      · exact ⟨c₀, s₀, hc0, hs0, hp⟩
      · refine ⟨-c₀, -s₀, by calc (-c₀)^2 + (-s₀)^2 = c₀^2 + s₀^2 := by ring
            _ = 1 := hc0,
          by rw [neg_mul, neg_mul, ← neg_add, hs0, neg_zero], ?_⟩
        have hlt : c₀ * v1 j₁ 2 - s₀ * v1 j₁ 3 < 0 := lt_of_le_of_ne (not_lt.mp hp) hdiff_ne
        linarith only [hlt]
    rcases hcs_ex with ⟨c, s, hcs_sq, hcs_zero, hcs_pos⟩
    have hG₂_ig : RealGivens.IsRealGivens (givens_yz c s) := isRealGivens_yz hcs_sq
    refine ⟨givens_yz c s * G₁ * G_U, sgn_ref, w, m₀, j₀, j₁,
      RealGivens.IsRealGivens.mul (RealGivens.IsRealGivens.mul hG₂_ig hG₁_ig) hG_U,
      hsgn_or, hw_pos, hw_sum, hm₀_pos, ?_⟩
    dsimp only
    have hdC_eq : ∀ j, sgn_ref • ((givens_yz c s * G₁ * G_U) *ᵥ dVec y₀ j) =
        givens_yz c s *ᵥ v1 j := fun j => by
      dsimp [v1, v0]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp_rw [hdC_eq]
    have hU2 : ∑ j, w j • (givens_yz c s *ᵥ v1 j) = ![m₀, 0, 0, 0] := by
      have h1 : ∑ j, w j • (givens_yz c s *ᵥ v1 j) = givens_yz c s *ᵥ (∑ j, w j • v1 j) := by
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul]
      rw [h1, hv1_U, givens_yz_mulVec]
      ext μ; fin_cases μ <;> simp
    have hj0_2 : (givens_yz c s *ᵥ v1 j₀) 2 = 0 := by
      rw [givens_yz_mulVec]; simp [hv1_j0_2, hv1_j0_3]
    have hj0_3 : (givens_yz c s *ᵥ v1 j₀) 3 = 0 := by
      rw [givens_yz_mulVec]; simp [hv1_j0_2, hv1_j0_3]
    have hj0_1 : 0 < (givens_yz c s *ᵥ v1 j₀) 1 := by
      rw [givens_yz_mulVec]; change 0 < v1 j₀ 1; rw [hv1_j0_1]; exact hrA_pos
    have hj1_3 : (givens_yz c s *ᵥ v1 j₁) 3 = 0 := by
      rw [givens_yz_mulVec]; exact hcs_zero
    have hj1_2 : 0 < (givens_yz c s *ᵥ v1 j₁) 2 := by
      rw [givens_yz_mulVec]; exact hcs_pos
    refine ⟨hU2, hj0_2, hj0_3, hj0_1, hj1_3, hj1_2, ?_⟩
    by_cases hrank2 : ∀ j, (givens_yz c s *ᵥ v1 j) 3 = 0
    · exact Or.inl hrank2
    · exact Or.inr (by push Not at hrank2; exact hrank2)

noncomputable def hodge3 (u₀ u₁ u₂ : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun ν => minkowskiMetric ν ν * Matrix.det (Matrix.of ![u₀, u₁, u₂, Pi.single ν 1])

lemma continuous_hodge3 :
    Continuous fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) × (Fin 4 → ℂ) =>
      hodge3 p.1 p.2.1 p.2.2 := by
  refine continuous_pi fun ν => continuous_const.mul (Continuous.matrix_det ?_)
  refine continuous_matrix fun i j => ?_
  fin_cases i
  · exact (continuous_apply j).comp continuous_fst
  · exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  · exact continuous_const

private lemma det_rows_four (u₀ u₁ u₂ v : Fin 4 → ℂ) :
    Matrix.det (Matrix.of ![u₀, u₁, u₂, v]) =
      ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℂ) * (u₀ (σ 0) * (u₁ (σ 1) * (u₂ (σ 2) * v (σ 3)))) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Fin.prod_univ_four, Matrix.transpose_apply, Matrix.of_apply,
    Units.smul_def, zsmul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h0 : ![u₀, u₁, u₂, v] 0 = u₀ := rfl
  have h1 : ![u₀, u₁, u₂, v] 1 = u₁ := rfl
  have h2 : ![u₀, u₁, u₂, v] 2 = u₂ := rfl
  have h3 : ![u₀, u₁, u₂, v] 3 = v := rfl
  rw [h0, h1, h2, h3]
  push_cast
  ring

private lemma det_row3_expand (u₀ u₁ u₂ x : Fin 4 → ℂ) :
    Matrix.det (Matrix.of ![u₀, u₁, u₂, x]) =
      ∑ ν : Fin 4, x ν *
        Matrix.det (Matrix.of ![u₀, u₁, u₂, (Pi.single ν (1 : ℂ) : Fin 4 → ℂ)]) := by
  rw [det_rows_four]
  simp_rw [det_rows_four]
  have h1 : ∀ ν : Fin 4,
      x ν * ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℂ) *
          (u₀ (σ 0) * (u₁ (σ 1) * (u₂ (σ 2) * (Pi.single ν (1 : ℂ) : Fin 4 → ℂ) (σ 3)))) =
      ∑ σ : Equiv.Perm (Fin 4),
        (Equiv.Perm.sign σ : ℂ) *
          (u₀ (σ 0) * (u₁ (σ 1) * (u₂ (σ 2) *
            (x ν * (Pi.single ν (1 : ℂ) : Fin 4 → ℂ) (σ 3))))) := fun ν => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 4
  have hsum : (∑ ν : Fin 4, x ν * (Pi.single ν (1 : ℂ) : Fin 4 → ℂ) (σ 3)) = x (σ 3) := by
    have hite : ∀ ν : Fin 4, x ν * (Pi.single ν (1 : ℂ) : Fin 4 → ℂ) (σ 3) =
        if ν = σ 3 then x (σ 3) else 0 := fun ν => by
      by_cases hν : ν = σ 3
      · subst hν; simp
      · simp [hν]
    simp_rw [hite, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  exact hsum.symm

private lemma complexMinkowskiBilin_hodge3 (u₀ u₁ u₂ x : Fin 4 → ℂ) :
    complexMinkowskiBilin x (hodge3 u₀ u₁ u₂) = Matrix.det (Matrix.of ![u₀, u₁, u₂, x]) := by
  rw [det_row3_expand]
  have hη : ∀ ν : Fin 4, (minkowskiMetric *ᵥ hodge3 u₀ u₁ u₂) ν =
      minkowskiMetric ν ν * hodge3 u₀ u₁ u₂ ν := fun ν => by
    fin_cases ν <;> simp [minkowskiMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hη2 : ∀ ν : Fin 4, minkowskiMetric ν ν * minkowskiMetric ν ν = 1 := fun ν => by
    fin_cases ν <;> simp [minkowskiMetric]
  change (∑ ν : Fin 4, x ν * (minkowskiMetric *ᵥ hodge3 u₀ u₁ u₂) ν) = _
  refine Finset.sum_congr rfl fun ν _ => ?_
  calc x ν * (minkowskiMetric *ᵥ hodge3 u₀ u₁ u₂) ν
      = x ν * (minkowskiMetric ν ν * (minkowskiMetric ν ν *
          Matrix.det (Matrix.of ![u₀, u₁, u₂, Pi.single ν (1 : ℂ)]))) := by
        rw [hη ν, hodge3]
    _ = x ν * ((minkowskiMetric ν ν * minkowskiMetric ν ν) *
          Matrix.det (Matrix.of ![u₀, u₁, u₂, Pi.single ν (1 : ℂ)])) := by ring
    _ = x ν * Matrix.det (Matrix.of ![u₀, u₁, u₂, Pi.single ν (1 : ℂ)]) := by
        rw [hη2 ν, one_mul]

lemma hodge3_lorentz {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : Mᵀ * minkowskiMetric * M = minkowskiMetric) (hdet : M.det = 1)
    (u₀ u₁ u₂ : Fin 4 → ℂ) :
    M *ᵥ hodge3 u₀ u₁ u₂ = hodge3 (M *ᵥ u₀) (M *ᵥ u₁) (M *ᵥ u₂) := by
  have hinv := complex_lorentz_inv M hM
  let Minv := minkowskiMetric * Mᵀ * minkowskiMetric
  ext μ
  have hbil : complexMinkowskiBilin (Pi.single μ (1 : ℂ)) (M *ᵥ hodge3 u₀ u₁ u₂) =
      complexMinkowskiBilin (Pi.single μ (1 : ℂ)) (hodge3 (M *ᵥ u₀) (M *ᵥ u₁) (M *ᵥ u₂)) := by
    let x := Minv *ᵥ Pi.single μ (1 : ℂ)
    have hMx : M *ᵥ x = Pi.single μ (1 : ℂ) := by
      dsimp [x, Minv]; rw [Matrix.mulVec_mulVec, hinv.1, Matrix.one_mulVec]
    rw [← hMx, complexMinkowskiBilin_mulVec_eq M hM x _, complexMinkowskiBilin_hodge3,
      complexMinkowskiBilin_hodge3]
    have hmat : Matrix.of ![u₀, u₁, u₂, x] * Mᵀ =
        Matrix.of ![M *ᵥ u₀, M *ᵥ u₁, M *ᵥ u₂, M *ᵥ x] := by
      ext i j
      fin_cases i <;>
      · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        ring
    have hdet' := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_transpose, hdet, mul_one] at hdet'
    exact hdet'
  have h1 : ∀ v : Fin 4 → ℂ, complexMinkowskiBilin (Pi.single μ (1 : ℂ)) v =
      minkowskiMetric μ μ * v μ := fun v => by
    change (∑ ν : Fin 4, (Pi.single μ (1 : ℂ) : Fin 4 → ℂ) ν * (minkowskiMetric *ᵥ v) ν) = _
    have hη : (minkowskiMetric *ᵥ v) μ = minkowskiMetric μ μ * v μ := by
      fin_cases μ <;> simp [minkowskiMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hsum : (∑ ν : Fin 4, (Pi.single μ (1 : ℂ) : Fin 4 → ℂ) ν * (minkowskiMetric *ᵥ v) ν) =
        (minkowskiMetric *ᵥ v) μ := by
      have hite : ∀ ν : Fin 4, (Pi.single μ (1 : ℂ) : Fin 4 → ℂ) ν * (minkowskiMetric *ᵥ v) ν =
          if ν = μ then (minkowskiMetric *ᵥ v) μ else 0 := fun ν => by
        by_cases hν : ν = μ
        · subst hν; simp
        · simp [hν]
      simp_rw [hite, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [hsum, hη]
  rw [h1, h1] at hbil
  have hη_sq : minkowskiMetric μ μ * minkowskiMetric μ μ = 1 := by
    fin_cases μ <;> simp [minkowskiMetric]
  calc (M *ᵥ hodge3 u₀ u₁ u₂) μ
      = minkowskiMetric μ μ * (minkowskiMetric μ μ * (M *ᵥ hodge3 u₀ u₁ u₂) μ) := by
        rw [← mul_assoc, hη_sq, one_mul]
    _ = minkowskiMetric μ μ *
          (minkowskiMetric μ μ * hodge3 (M *ᵥ u₀) (M *ᵥ u₁) (M *ᵥ u₂) μ) := by rw [hbil]
    _ = hodge3 (M *ᵥ u₀) (M *ᵥ u₁) (M *ᵥ u₂) μ := by rw [← mul_assoc, hη_sq, one_mul]

lemma hodge3_canon (m₀ a₀ a₁ b₀ b₁ b₂ : ℂ) :
    hodge3 ![m₀, 0, 0, 0] ![a₀, a₁, 0, 0] ![b₀, b₁, b₂, 0] = ![0, 0, 0, -(m₀ * a₁ * b₂)] := by
  ext μ
  fin_cases μ
  · have hcol : ∀ i : Fin 4,
        Matrix.of ![![m₀, 0, 0, 0], ![a₀, a₁, 0, 0], ![b₀, b₁, b₂, 0],
          Pi.single (0 : Fin 4) (1 : ℂ)] i 3 = 0 := fun i => by
      fin_cases i <;> simp
    simp [hodge3, Matrix.det_eq_zero_of_column_eq_zero 3 hcol]
  · have hcol : ∀ i : Fin 4,
        Matrix.of ![![m₀, 0, 0, 0], ![a₀, a₁, 0, 0], ![b₀, b₁, b₂, 0],
          Pi.single (1 : Fin 4) (1 : ℂ)] i 3 = 0 := fun i => by
      fin_cases i <;> simp
    simp [hodge3, Matrix.det_eq_zero_of_column_eq_zero 3 hcol]
  · have hcol : ∀ i : Fin 4,
        Matrix.of ![![m₀, 0, 0, 0], ![a₀, a₁, 0, 0], ![b₀, b₁, b₂, 0],
          Pi.single (2 : Fin 4) (1 : ℂ)] i 3 = 0 := fun i => by
      fin_cases i <;> simp
    simp [hodge3, Matrix.det_eq_zero_of_column_eq_zero 3 hcol]
  · let M3 : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of ![![m₀, 0, 0, 0], ![a₀, a₁, 0, 0], ![b₀, b₁, b₂, 0],
        Pi.single (3 : Fin 4) (1 : ℂ)]
    have htri : M3ᵀ.BlockTriangular id := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [M3]
    have hdet3 : M3.det = m₀ * a₁ * b₂ := by
      rw [← Matrix.det_transpose M3, Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
      simp [M3]
    change minkowskiMetric 3 3 * M3.det = -(m₀ * a₁ * b₂)
    rw [hdet3]
    simp [minkowskiMetric]

private noncomputable def cayleyInv (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (M.det)⁻¹ • M.adjugate

private lemma continuous_cayleyInv : ContinuousOn cayleyInv { M | M.det ≠ 0 } := by
  have hdet : Continuous (Matrix.det : Matrix (Fin 4) (Fin 4) ℂ → ℂ) :=
    continuous_id.matrix_det
  have hadj : Continuous
      (Matrix.adjugate : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ) :=
    continuous_id.matrix_adjugate
  obtain ⟨f, hf_eq⟩ : ∃ f : Matrix (Fin 4) (Fin 4) ℂ → ℂ, f = Matrix.det := ⟨_, rfl⟩
  obtain ⟨g, hg_eq⟩ : ∃ g : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ,
      g = Matrix.adjugate := ⟨_, rfl⟩
  have hfe : cayleyInv = fun M => (f M)⁻¹ • g M := by ext M i j; simp [cayleyInv, hf_eq, hg_eq]
  have hse : ({ M : Matrix (Fin 4) (Fin 4) ℂ | M.det ≠ 0 }) = { M | f M ≠ 0 } := by simp [hf_eq]
  rw [hfe, hse]
  rw [← hf_eq] at hdet
  rw [← hg_eq] at hadj
  exact (hdet.continuousOn.inv₀ fun _ hM => hM).smul hadj.continuousOn

private lemma cayleyInv_eq_inv {M : Matrix (Fin 4) (Fin 4) ℂ} :
    cayleyInv M = M⁻¹ := by
  dsimp [cayleyInv]
  rw [Matrix.inv_def, Ring.inverse_eq_inv]

private noncomputable def cayleyA (M : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 - M) * cayleyInv (1 + M)

private noncomputable def cayleyL (t : ℝ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (1 - (t : ℂ) • cayleyA M) * cayleyInv (1 + (t : ℂ) • cayleyA M)

private lemma cayleyL_props {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hM_lor : Mᵀ * minkowskiMetric * M = minkowskiMetric)
    (h1M_det : (1 + M).det ≠ 0)
    (h1t_det : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + (t : ℂ) • cayleyA M).det ≠ 0) :
    cayleyL 1 M = M ∧ cayleyL 0 M = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (cayleyL t M)ᵀ * minkowskiMetric * cayleyL t M = minkowskiMetric) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (cayleyL t M).det = 1 ∨ (cayleyL t M).det = -1) := by
  let A : Matrix (Fin 4) (Fin 4) ℂ := cayleyA M
  have h1M_inv : (1 + M) * cayleyInv (1 + M) = 1 ∧ cayleyInv (1 + M) * (1 + M) = 1 := by
    rw [cayleyInv_eq_inv]
    exact ⟨Matrix.mul_nonsing_inv (1 + M) (isUnit_iff_ne_zero.mpr h1M_det),
      Matrix.nonsing_inv_mul (1 + M) (isUnit_iff_ne_zero.mpr h1M_det)⟩
  have hA_skew : Aᵀ * minkowskiMetric + minkowskiMetric * A = 0 := by
    have hmid : (1 + M)ᵀ * (Aᵀ * minkowskiMetric + minkowskiMetric * A) * (1 + M) = 0 := by
      have hL1 : A * (1 + M) = 1 - M := by
        dsimp [A, cayleyA]; rw [Matrix.mul_assoc, h1M_inv.2, Matrix.mul_one]
      have hL2 : (1 + M)ᵀ * Aᵀ = (1 - M)ᵀ := by
        rw [← Matrix.transpose_mul, hL1]
      calc (1 + M)ᵀ * (Aᵀ * minkowskiMetric + minkowskiMetric * A) * (1 + M)
          = ((1 + M)ᵀ * Aᵀ) * minkowskiMetric * (1 + M) +
              (1 + M)ᵀ * minkowskiMetric * (A * (1 + M)) := by noncomm_ring
        _ = (1 - M)ᵀ * minkowskiMetric * (1 + M) + (1 + M)ᵀ * minkowskiMetric * (1 - M) := by
            rw [hL1, hL2]
        _ = (1 - Mᵀ) * minkowskiMetric * (1 + M) + (1 + Mᵀ) * minkowskiMetric * (1 - M) := by
            simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one]
        _ = (2 : ℂ) • (minkowskiMetric - Mᵀ * minkowskiMetric * M) := by
            simp only [two_smul]; noncomm_ring
        _ = 0 := by rw [hM_lor, sub_self, smul_zero]
    have hinv_t : (cayleyInv (1 + M))ᵀ * (1 + M)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, h1M_inv.1, Matrix.transpose_one]
    calc Aᵀ * minkowskiMetric + minkowskiMetric * A
        = 1 * (Aᵀ * minkowskiMetric + minkowskiMetric * A) * 1 := by
          rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((cayleyInv (1 + M))ᵀ * (1 + M)ᵀ) * (Aᵀ * minkowskiMetric + minkowskiMetric * A) *
            ((1 + M) * cayleyInv (1 + M)) := by rw [hinv_t, h1M_inv.1]
      _ = (cayleyInv (1 + M))ᵀ * ((1 + M)ᵀ * (Aᵀ * minkowskiMetric + minkowskiMetric * A) *
            (1 + M)) * cayleyInv (1 + M) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul]
  have hcay_L1 : cayleyL 1 M = M := by
    have h1A_add : (1 + (1 : ℂ) • A) * (1 + M) = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [one_smul, Matrix.add_mul, Matrix.one_mul]
      have hL1 : A * (1 + M) = 1 - M := by
        dsimp [A, cayleyA]; rw [Matrix.mul_assoc, h1M_inv.2, Matrix.mul_one]
      rw [hL1]; ext i j; by_cases h : i = j <;> simp [h]
      norm_num
    have h1A_sub : (1 - (1 : ℂ) • A) * (1 + M) = (2 : ℂ) • M := by
      rw [one_smul, Matrix.sub_mul, Matrix.one_mul]
      have hL1 : A * (1 + M) = 1 - M := by
        dsimp [A, cayleyA]; rw [Matrix.mul_assoc, h1M_inv.2, Matrix.mul_one]
      rw [hL1]; ext i j; simp; ring
    have h1p_det : (1 + (1 : ℂ) • A).det ≠ 0 := h1t_det 1 ⟨zero_le_one, le_rfl⟩
    have h_inv_eq : cayleyInv (1 + (1 : ℂ) • A) = (2 : ℂ)⁻¹ • (1 + M) := by
      have h1 : cayleyInv (1 + (1 : ℂ) • A) * ((1 + (1 : ℂ) • A) * (1 + M)) =
          cayleyInv (1 + (1 : ℂ) • A) * ((2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
        rw [h1A_add]
      have hinv2 : cayleyInv (1 + (1 : ℂ) • A) * (1 + (1 : ℂ) • A) = 1 := by
        rw [cayleyInv_eq_inv]
        exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h1p_det)
      rw [← Matrix.mul_assoc, hinv2, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
      have h2 := congrArg ((2 : ℂ)⁻¹ • ·) h1
      simpa [smul_smul] using h2.symm
    dsimp [cayleyL]
    change (1 - (1 : ℂ) • A) * cayleyInv (1 + (1 : ℂ) • A) = M
    rw [h_inv_eq, Matrix.mul_smul, h1A_sub, smul_smul]
    norm_num
  have hcay_L0 : cayleyL 0 M = 1 := by simp [cayleyL, cayleyInv]
  have hcay_lor : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (cayleyL t M)ᵀ * minkowskiMetric * cayleyL t M = minkowskiMetric := fun t ht => by
    let P := 1 + (t : ℂ) • A
    let Q := 1 - (t : ℂ) • A
    have hP_det : P.det ≠ 0 := h1t_det t ht
    have hP_inv : P * cayleyInv P = 1 ∧ cayleyInv P * P = 1 := by
      rw [cayleyInv_eq_inv]
      exact ⟨Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_det),
        Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_det)⟩
    have hQP_eq : Qᵀ * minkowskiMetric * Q = Pᵀ * minkowskiMetric * P := by
      have h1 : (1 - (t : ℂ) • Aᵀ) * minkowskiMetric * (1 - (t : ℂ) • A) =
          minkowskiMetric - (t : ℂ) • (Aᵀ * minkowskiMetric + minkowskiMetric * A) +
            ((t : ℂ) * (t : ℂ)) • (Aᵀ * minkowskiMetric * A) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul]
        simp only [sub_eq_add_neg]
        abel
      have h2 : (1 + (t : ℂ) • Aᵀ) * minkowskiMetric * (1 + (t : ℂ) • A) =
          minkowskiMetric + (t : ℂ) • (Aᵀ * minkowskiMetric + minkowskiMetric * A) +
            ((t : ℂ) * (t : ℂ)) • (Aᵀ * minkowskiMetric * A) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        abel
      have hQt : Qᵀ = 1 - (t : ℂ) • Aᵀ := by
        dsimp [Q]
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
      have hPt : Pᵀ = 1 + (t : ℂ) • Aᵀ := by
        dsimp [P]
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
      rw [hQt, hPt]
      change (1 - (t : ℂ) • Aᵀ) * minkowskiMetric * (1 - (t : ℂ) • A) =
        (1 + (t : ℂ) • Aᵀ) * minkowskiMetric * (1 + (t : ℂ) • A)
      rw [h1, h2, hA_skew, smul_zero, sub_zero, add_zero]
    dsimp [cayleyL]
    change (Q * cayleyInv P)ᵀ * minkowskiMetric * (Q * cayleyInv P) = minkowskiMetric
    rw [Matrix.transpose_mul]
    calc (cayleyInv P)ᵀ * Qᵀ * minkowskiMetric * (Q * cayleyInv P)
        = (cayleyInv P)ᵀ * (Qᵀ * minkowskiMetric * Q) * cayleyInv P := by
          simp only [Matrix.mul_assoc]
      _ = (cayleyInv P)ᵀ * (Pᵀ * minkowskiMetric * P) * cayleyInv P := by rw [hQP_eq]
      _ = ((cayleyInv P)ᵀ * Pᵀ) * minkowskiMetric * (P * cayleyInv P) := by
          simp only [Matrix.mul_assoc]
      _ = minkowskiMetric := by
          rw [← Matrix.transpose_mul, hP_inv.1, Matrix.transpose_one,
            Matrix.one_mul, Matrix.mul_one]
  have hsq1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (cayleyL s M).det = 1 ∨ (cayleyL s M).det = -1 := by
    intro s hs
    have hlor := hcay_lor s hs
    have h1 := congrArg Matrix.det hlor
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h1
    have hη_det : minkowskiMetric.det ≠ 0 := by
      have hsq_η : minkowskiMetric * minkowskiMetric = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMetric, Matrix.mul_apply,
          Fin.sum_univ_four]
      intro h0
      have h1' := congrArg Matrix.det hsq_η
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1'
      norm_num at h1'
    have hsq : ((cayleyL s M).det) ^ 2 = 1 := by
      have hmul : (cayleyL s M).det * minkowskiMetric.det * (cayleyL s M).det =
          minkowskiMetric.det := h1
      have hsub : ((cayleyL s M).det ^ 2 - 1) * minkowskiMetric.det = 0 := by
        calc ((cayleyL s M).det ^ 2 - 1) * minkowskiMetric.det
            = (cayleyL s M).det * minkowskiMetric.det * (cayleyL s M).det -
                minkowskiMetric.det := by ring
          _ = 0 := sub_eq_zero.mpr hmul
      rcases mul_eq_zero.mp hsub with h | h
      · exact sub_eq_zero.mp h
      · exact False.elim (hη_det h)
    exact sq_eq_one_iff.mp hsq
  exact ⟨hcay_L1, hcay_L0, hcay_lor, hsq1⟩

private def cayleyOmatM : Set (Matrix (Fin 4) (Fin 4) ℂ) := { M | (1 + M).det ≠ 0 }

private def cayleyS2M : Set (ℝ × Matrix (Fin 4) (Fin 4) ℂ) :=
  { q | q.2 ∈ cayleyOmatM ∧ (1 + (q.1 : ℂ) • cayleyA q.2).det ≠ 0 }

private def cayleyOTot (ε : ℝ) : Set (ℝ × (Fin 4 → Fin 4 → ℂ)) :=
  { q | (Matrix.of q.2) ∈ cayleyOmatM ∧ (1 + (q.1 : ℂ) • cayleyA (Matrix.of q.2)).det ≠ 0 ∧
    (1 - (q.1 : ℂ) • cayleyA (Matrix.of q.2)).det ≠ 0 ∧
    ∀ μ ν : Fin 4, ‖cayleyL q.1 (Matrix.of q.2) μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε }

private lemma continuous_toMat4 : Continuous (Matrix.of : (Fin 4 → Fin 4 → ℂ) → _) :=
  continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)

private lemma continuousOn_cayleyA : ContinuousOn cayleyA cayleyOmatM := by
  obtain ⟨invF, hinv_eq⟩ : ∃ f : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ,
      f = cayleyInv := ⟨_, rfl⟩
  have hinv_c : ContinuousOn invF { M | M.det ≠ 0 } := hinv_eq ▸ continuous_cayleyInv
  have hfe : cayleyA = fun M => (1 - M) * invF (1 + M) := by
    ext M i j; simp [cayleyA, hinv_eq]
  rw [hfe]
  refine (continuousOn_const.sub continuousOn_id).mul ?_
  exact hinv_c.comp (continuousOn_const.add continuousOn_id) fun _ hf => hf

private lemma continuousOn_cayleyL :
    ContinuousOn (fun q : ℝ × Matrix (Fin 4) (Fin 4) ℂ => cayleyL q.1 q.2) cayleyS2M := by
  obtain ⟨invF, hinv_eq⟩ : ∃ f : Matrix (Fin 4) (Fin 4) ℂ → Matrix (Fin 4) (Fin 4) ℂ,
      f = cayleyInv := ⟨_, rfl⟩
  have hinv_c : ContinuousOn invF { M | M.det ≠ 0 } := hinv_eq ▸ continuous_cayleyInv
  have hO_cont_A : ContinuousOn (fun q : ℝ × Matrix (Fin 4) (Fin 4) ℂ => cayleyA q.2)
      (Set.univ ×ˢ cayleyOmatM) :=
    continuousOn_cayleyA.comp continuousOn_snd fun _ hq => hq.2
  have hA_S : ContinuousOn (fun q : ℝ × Matrix (Fin 4) (Fin 4) ℂ => cayleyA q.2) cayleyS2M :=
    hO_cont_A.mono fun _ hq => ⟨trivial, hq.1⟩
  have hT_S : ContinuousOn (fun q : ℝ × Matrix (Fin 4) (Fin 4) ℂ =>
      (q.1 : ℂ) • cayleyA q.2) cayleyS2M :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.smul hA_S
  have hfe : (fun q : ℝ × Matrix (Fin 4) (Fin 4) ℂ => cayleyL q.1 q.2) =
      fun q => (1 - (q.1 : ℂ) • cayleyA q.2) * invF (1 + (q.1 : ℂ) • cayleyA q.2) := by
    ext q i j; simp [cayleyL, hinv_eq]
  rw [hfe]
  refine (continuousOn_const.sub hT_S).mul ?_
  exact hinv_c.comp (continuousOn_const.add hT_S) fun _ hq => hq.2

private lemma isOpen_cayleyOTot (ε : ℝ) : IsOpen (cayleyOTot ε) := by
  have hid : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℂ => M) := continuous_id
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin 4) (Fin 4) ℂ → ℂ) := hid.matrix_det
  have hOmat_open : IsOpen cayleyOmatM :=
    isOpen_ne.preimage (hdet_cont.comp (continuous_const.add continuous_id))
  let S1 : Set (ℝ × Matrix (Fin 4) (Fin 4) ℂ) := { q | q.2 ∈ cayleyOmatM }
  have hS1 : IsOpen S1 := hOmat_open.preimage continuous_snd
  have hO_cont_A : ContinuousOn (fun q : ℝ × Matrix (Fin 4) (Fin 4) ℂ => cayleyA q.2)
      (Set.univ ×ˢ cayleyOmatM) :=
    continuousOn_cayleyA.comp continuousOn_snd fun _ hq => hq.2
  have hT_S1 : ContinuousOn (fun q : ℝ × Matrix (Fin 4) (Fin 4) ℂ =>
      (q.1 : ℂ) • cayleyA q.2) S1 :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.smul
      (hO_cont_A.mono fun _ hq => ⟨trivial, hq⟩)
  have hS2 : IsOpen cayleyS2M := by
    have hadd : ContinuousOn (fun q : ℝ × Matrix (Fin 4) (Fin 4) ℂ =>
        (1 : Matrix (Fin 4) (Fin 4) ℂ) + (q.1 : ℂ) • cayleyA q.2) S1 :=
      continuousOn_const.add hT_S1
    exact (hdet_cont.comp_continuousOn hadd).isOpen_inter_preimage hS1 isOpen_ne
  have hS3 : IsOpen { q ∈ cayleyS2M | (1 - (q.1 : ℂ) • cayleyA q.2).det ≠ 0 } := by
    have hsub : ContinuousOn (fun q : ℝ × Matrix (Fin 4) (Fin 4) ℂ =>
        (1 : Matrix (Fin 4) (Fin 4) ℂ) - (q.1 : ℂ) • cayleyA q.2) cayleyS2M :=
      continuousOn_const.sub (hT_S1.mono fun _ hq => hq.1)
    exact (hdet_cont.comp_continuousOn hsub).isOpen_inter_preimage hS2 isOpen_ne
  have hS4 : IsOpen { q ∈ cayleyS2M | ∀ μ ν : Fin 4,
      ‖cayleyL q.1 q.2 μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε } := by
    let V : Set (Matrix (Fin 4) (Fin 4) ℂ) :=
      { X | ∀ μ ν : Fin 4, ‖X μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε }
    have hV_open : IsOpen V := by
      dsimp [V]
      simp_rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun μ => isOpen_iInter_of_finite fun ν => ?_
      have hcomp : Continuous fun X : Matrix (Fin 4) (Fin 4) ℂ =>
          ‖X μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ :=
        continuous_norm.comp
          (((continuous_apply (A := fun _ : Fin 4 => ℂ) ν).comp
            (continuous_apply (A := fun _ : Fin 4 => Fin 4 → ℂ) μ)).sub continuous_const)
      exact isOpen_lt hcomp continuous_const
    exact continuousOn_cayleyL.isOpen_inter_preimage hS2 hV_open
  have hM_open : IsOpen { q : ℝ × Matrix (Fin 4) (Fin 4) ℂ |
      q.2 ∈ cayleyOmatM ∧ (1 + (q.1 : ℂ) • cayleyA q.2).det ≠ 0 ∧
      (1 - (q.1 : ℂ) • cayleyA q.2).det ≠ 0 ∧
      ∀ μ ν : Fin 4, ‖cayleyL q.1 q.2 μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε } := by
    have h_eq : { q : ℝ × Matrix (Fin 4) (Fin 4) ℂ |
        q.2 ∈ cayleyOmatM ∧ (1 + (q.1 : ℂ) • cayleyA q.2).det ≠ 0 ∧
        (1 - (q.1 : ℂ) • cayleyA q.2).det ≠ 0 ∧
        ∀ μ ν : Fin 4, ‖cayleyL q.1 q.2 μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε } =
        ({ q ∈ cayleyS2M | (1 - (q.1 : ℂ) • cayleyA q.2).det ≠ 0 } ∩
        { q ∈ cayleyS2M | ∀ μ ν : Fin 4,
          ‖cayleyL q.1 q.2 μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε }) := by
      ext q
      exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩⟩,
        fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.2⟩⟩
    rw [h_eq]
    exact hS3.inter hS4
  exact hM_open.preimage (continuous_fst.prodMk (continuous_toMat4.comp continuous_snd))

private lemma cayleyL_det_one (M : Matrix (Fin 4) (Fin 4) ℂ)
    (h1t : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + (t : ℂ) • cayleyA M).det ≠ 0)
    (hcay_L0 : cayleyL 0 M = 1)
    (hsq1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (cayleyL s M).det = 1 ∨ (cayleyL s M).det = -1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (cayleyL t M).det = 1 := by
  have hid : Continuous (fun X : Matrix (Fin 4) (Fin 4) ℂ => X) := continuous_id
  have hdet_cont : Continuous (Matrix.det : Matrix (Fin 4) (Fin 4) ℂ → ℂ) := hid.matrix_det
  have hT_cont : Continuous (fun s : ℝ => (s : ℂ) • cayleyA M) :=
    Complex.continuous_ofReal.smul continuous_const
  have hcont_L : ContinuousOn (fun s : ℝ => cayleyL s M) (Set.Icc 0 1) := by
    refine (continuousOn_const.sub hT_cont.continuousOn).mul ?_
    exact continuous_cayleyInv.comp (continuousOn_const.add hT_cont.continuousOn) h1t
  have hcont_det : ContinuousOn (fun s : ℝ => ((cayleyL s M).det).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn (hdet_cont.comp_continuousOn hcont_L)
  intro t ht
  rcases hsq1 t ht with h1 | hm1
  · exact h1
  · exfalso
    have h0_re : ((cayleyL 0 M).det).re = 1 := by rw [hcay_L0, Matrix.det_one]; simp
    have ht_re : ((cayleyL t M).det).re = -1 := by rw [hm1]; simp
    have hmem : (0 : ℝ) ∈ Set.Icc (((cayleyL t M).det).re) (((cayleyL 0 M).det).re) := by
      rw [h0_re, ht_re]; norm_num
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1
      (hcont_det.mono (Set.Icc_subset_Icc_right ht.2)) hmem
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    rcases hsq1 s hs_icc with h1s | hm1s
    · have h1s_re : ((cayleyL s M).det).re = 1 := by rw [h1s]; simp
      have : (1 : ℝ) = 0 := h1s_re.symm.trans hs0
      norm_num at this
    · have hm1s_re : ((cayleyL s M).det).re = -1 := by rw [hm1s]; simp
      have : (-1 : ℝ) = 0 := hm1s_re.symm.trans hs0
      norm_num at this

private lemma cayley_one_mem_OTot {ε : ℝ} (hε : 0 < ε) :
    Set.Icc (0 : ℝ) 1 ×ˢ ({fun i j => (1 : Matrix (Fin 4) (Fin 4) ℂ) i j} : Set _) ⊆
      cayleyOTot ε := by
  have hdet1_one : ((1 : Matrix (Fin 4) (Fin 4) ℂ) + 1).det ≠ 0 := by
    have h2 : (1 : Matrix (Fin 4) (Fin 4) ℂ) + 1 = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h]
      norm_num
    rw [h2, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
    norm_num
  have hcayA1 : cayleyA (1 : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
    rw [cayleyA, sub_self, Matrix.zero_mul]
  have hcay1 : cayleyInv (1 : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
    rw [cayleyInv_eq_inv, inv_one]
  rintro ⟨t, f⟩ ⟨_, hf⟩
  change f = (fun i j => (1 : Matrix (Fin 4) (Fin 4) ℂ) i j) at hf
  subst hf
  have hmat1 : Matrix.of (fun i j => (1 : Matrix (Fin 4) (Fin 4) ℂ) i j) = 1 := rfl
  have hL1 : cayleyL t (Matrix.of (fun i j => (1 : Matrix (Fin 4) (Fin 4) ℂ) i j)) = 1 := by
    rw [hmat1, cayleyL, hcayA1, smul_zero, sub_zero, add_zero, hcay1, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, fun μ ν => ?_⟩
  · change (1 + Matrix.of (fun i j => (1 : Matrix (Fin 4) (Fin 4) ℂ) i j)).det ≠ 0
    rw [hmat1]; exact hdet1_one
  · rw [hmat1, hcayA1, smul_zero, add_zero, Matrix.det_one]; exact one_ne_zero
  · rw [hmat1, hcayA1, smul_zero, sub_zero, Matrix.det_one]; exact one_ne_zero
  · rw [hL1, sub_self, norm_zero]; exact hε

private noncomputable def cayleyPathFun (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hcay_lor : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (cayleyL t M)ᵀ * minkowskiMetric * cayleyL t M = minkowskiMetric)
    (hcay_det : ∀ t ∈ Set.Icc (0 : ℝ) 1, (cayleyL t M).det = 1) :
    unitInterval → SpecialSpecialComplexLorentzGroup := fun t =>
  ⟨{ val := cayleyL (1 - (t : ℝ)) M,
     inv := minkowskiMetric * (cayleyL (1 - (t : ℝ)) M)ᵀ * minkowskiMetric,
     val_inv := (complex_lorentz_inv (cayleyL (1 - (t : ℝ)) M)
       (hcay_lor (1 - (t : ℝ))
         ⟨sub_nonneg.mpr t.property.2, sub_le_self 1 t.property.1⟩)).1,
     inv_val := (complex_lorentz_inv (cayleyL (1 - (t : ℝ)) M)
       (hcay_lor (1 - (t : ℝ))
         ⟨sub_nonneg.mpr t.property.2, sub_le_self 1 t.property.1⟩)).2 },
   hcay_lor (1 - (t : ℝ)) ⟨sub_nonneg.mpr t.property.2, sub_le_self 1 t.property.1⟩,
   hcay_det (1 - (t : ℝ)) ⟨sub_nonneg.mpr t.property.2, sub_le_self 1 t.property.1⟩⟩

private lemma continuous_cayleyPathFun (M : Matrix (Fin 4) (Fin 4) ℂ)
    (h1t : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + (t : ℂ) • cayleyA M).det ≠ 0)
    (hcay_lor : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (cayleyL t M)ᵀ * minkowskiMetric * cayleyL t M = minkowskiMetric)
    (hcay_det : ∀ t ∈ Set.Icc (0 : ℝ) 1, (cayleyL t M).det = 1) :
    Continuous (cayleyPathFun M hcay_lor hcay_det) := by
  have hcay_cont : Continuous fun t : unitInterval => cayleyL (1 - (t : ℝ)) M := by
    have hT_cont : Continuous fun t : unitInterval => ((1 - (t : ℝ) : ℝ) : ℂ) • cayleyA M :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
        continuous_const
    refine (continuous_const.sub hT_cont).mul ?_
    exact continuous_cayleyInv.comp_continuous (continuous_const.add hT_cont)
      fun t => h1t _ ⟨sub_nonneg.mpr t.property.2, sub_le_self 1 t.property.1⟩
  refine continuous_induced_rng.mpr (Units.continuous_iff.mpr ⟨?_, ?_⟩)
  · exact hcay_cont
  · exact (continuous_const.mul hcay_cont.matrix_transpose).mul continuous_const

lemma exists_cayley_path {ε : ℝ} (hε : 0 < ε) :
    ∃ r_cay > (0 : ℝ), ∀ (L : SpecialSpecialComplexLorentzGroup),
      (∀ μ ν : Fin 4, ‖L.val.val μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < r_cay) →
      ∃ γ : Path L 1, ∀ (t : unitInterval) (μ ν : Fin 4),
        ‖(γ t).val.val μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε := by
  obtain ⟨r_cay, hr_cay_pos, hr_cay_sub⟩ := exists_uniform_ball_of_compact_subset_open
    (α := ℝ × (Fin 4 → Fin 4 → ℂ)) (isCompact_Icc.prod isCompact_singleton)
    (isOpen_cayleyOTot ε) (cayley_one_mem_OTot hε)
  refine ⟨r_cay, hr_cay_pos, fun L hL_close => ?_⟩
  let oneF : Fin 4 → Fin 4 → ℂ := fun i j => (1 : Matrix (Fin 4) (Fin 4) ℂ) i j
  let fM : Fin 4 → Fin 4 → ℂ := fun i j => L.val.val i j
  have hM_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 + L.val.val).det ≠ 0 ∧ (1 + (t : ℂ) • cayleyA L.val.val).det ≠ 0 ∧
        (1 - (t : ℂ) • cayleyA L.val.val).det ≠ 0 ∧
        ∀ μ ν : Fin 4, ‖cayleyL t L.val.val μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε :=
    fun t ht => by
      have hmem : (t, fM) ∈ Metric.ball (t, oneF) r_cay := by
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt (by rw [dist_self]; exact hr_cay_pos) ?_
        rw [dist_pi_lt_iff hr_cay_pos]; intro μ
        rw [dist_pi_lt_iff hr_cay_pos]; intro ν
        rw [dist_eq_norm]
        exact hL_close μ ν
      have hmemOTot : (t, fM) ∈ cayleyOTot ε := hr_cay_sub (t, oneF) ⟨ht, rfl⟩ hmem
      have hmat : Matrix.of fM = L.val.val := rfl
      change (Matrix.of fM) ∈ cayleyOmatM ∧ (1 + (t : ℂ) • cayleyA (Matrix.of fM)).det ≠ 0 ∧
        (1 - (t : ℂ) • cayleyA (Matrix.of fM)).det ≠ 0 ∧
        ∀ μ ν : Fin 4, ‖cayleyL t (Matrix.of fM) μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε
        at hmemOTot
      rw [hmat] at hmemOTot
      exact hmemOTot
  have hprops := cayleyL_props L.property.1 (hM_ball 0 ⟨le_rfl, zero_le_one⟩).1
    fun t ht => (hM_ball t ht).2.1
  have hcay_L1 : cayleyL 1 L.val.val = L.val.val := hprops.1
  have hcay_L0 : cayleyL 0 L.val.val = 1 := hprops.2.1
  have hcay_lor := hprops.2.2.1
  have hcay_det := cayleyL_det_one L.val.val
    (fun t ht => (hM_ball t ht).2.1) hcay_L0 hprops.2.2.2
  have hsrc : cayleyPathFun L.val.val hcay_lor hcay_det 0 = L := Subtype.ext (Units.ext (by
    change cayleyL (1 - (0 : ℝ)) L.val.val = L.val.val
    rw [sub_zero]
    exact hcay_L1))
  have htgt : cayleyPathFun L.val.val hcay_lor hcay_det 1 = 1 := Subtype.ext (Units.ext (by
    change cayleyL (1 - (1 : ℝ)) L.val.val = (1 : Matrix (Fin 4) (Fin 4) ℂ)
    rw [sub_self]
    exact hcay_L0))
  refine ⟨{ toFun := cayleyPathFun L.val.val hcay_lor hcay_det
            continuous_toFun := continuous_cayleyPathFun L.val.val
              (fun t ht => (hM_ball t ht).2.1) hcay_lor hcay_det
            source' := hsrc
            target' := htgt }, fun t μ ν => ?_⟩
  have hs : 1 - (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr t.property.2, sub_le_self 1 t.property.1⟩
  exact (hM_ball (1 - (t : ℝ)) hs).2.2.2 μ ν

def dVecC {n : ℕ} (z : Fin n → Fin 4 → ℂ) (j : Fin (n - 1)) : Fin 4 → ℂ :=
  z ⟨j.val, by omega⟩ - z ⟨j.val + 1, by omega⟩

private lemma dVecC_coeReal {n : ℕ} (y : Fin n → Fin 4 → ℝ) (j : Fin (n - 1)) :
    dVecC (coeReal n y) j = fun μ => (dVec y j μ : ℂ) := by
  ext μ; simp [dVecC, dVec, coeReal]

lemma dVecC_smul {n : ℕ} (L : SpecialSpecialComplexLorentzGroup) (z : Fin n → Fin 4 → ℂ)
    (j : Fin (n - 1)) :
    dVecC (L • z) j = L.val.val *ᵥ dVecC z j := by
  ext μ
  change (L.val.val *ᵥ z ⟨j.val, _⟩ - L.val.val *ᵥ z ⟨j.val + 1, _⟩) μ = _
  rw [← Matrix.mulVec_sub]
  rfl

private lemma realLorentzC_mulVec_re_im (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG_lor : Gᵀ * minkowskiMetricReal * G = minkowskiMetricReal) (hG_det : G.det = 1)
    (v : Fin 4 → ℂ) :
    (realLorentzC G hG_lor hG_det).val.val *ᵥ v =
      fun μ => ((G *ᵥ (fun ν => (v ν).re)) μ : ℂ) +
        Complex.I * ((G *ᵥ (fun ν => (v ν).im)) μ : ℂ) := by
  ext μ
  simp only [realLorentzC, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_four]
  apply Complex.ext
  · simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
  · simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]

private lemma forward_tube_dVecC_flc {n : ℕ} {u : Fin n → Fin 4 → ℂ} (hu : u ∈ forward_tube_n n)
    (j : Fin (n - 1)) : (fun μ => -(dVecC u j μ).im) ∈ forward_light_cone := by
  have hj := j.isLt
  have h1 := hu ⟨j.val, by omega⟩ (by dsimp; omega)
  have heq : (fun k => -((u ⟨j.val, by omega⟩ - u ⟨j.val + 1, by omega⟩) k).im) =
      fun μ => -(dVecC u j μ).im := rfl
  rwa [heq] at h1

private lemma forward_tube_real_givens_mem {n : ℕ} {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hG : RealGivens.IsRealGivens G) {u : Fin n → Fin 4 → ℂ} (hu : u ∈ forward_tube_n n) :
    let hP := Geometry.PolarDecomposition.is_real_givens_proper G hG
    (realLorentzC G hP.1 hP.2.1) • u ∈ forward_tube_n n := by
  intro hP i hi
  have hflc : (fun μ => -(dVecC u ⟨i.val, by omega⟩ μ).im) ∈ forward_light_cone :=
    forward_tube_dVecC_flc hu ⟨i.val, by omega⟩
  have hsub : (fun k => -(((realLorentzC G hP.1 hP.2.1 • u) i -
      (realLorentzC G hP.1 hP.2.1 • u) ⟨i.val + 1, hi⟩) k).im) =
      G *ᵥ (fun μ => -(dVecC u ⟨i.val, by omega⟩ μ).im) := by
    have hd : (realLorentzC G hP.1 hP.2.1 • u) i -
        (realLorentzC G hP.1 hP.2.1 • u) ⟨i.val + 1, hi⟩ =
        (realLorentzC G hP.1 hP.2.1).val.val *ᵥ dVecC u ⟨i.val, by omega⟩ := by
      change (realLorentzC G hP.1 hP.2.1).val.val *ᵥ u i -
          (realLorentzC G hP.1 hP.2.1).val.val *ᵥ u ⟨i.val + 1, hi⟩ = _
      rw [← Matrix.mulVec_sub]; rfl
    rw [hd, realLorentzC_mulVec_re_im]
    ext k
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_neg]
    ring
  rw [hsub]
  exact isRealGivens_flc hG hflc

lemma forward_tube_add_real {n : ℕ} {u : Fin n → Fin 4 → ℂ} (hu : u ∈ forward_tube_n n)
    (x : Fin n → Fin 4 → ℝ) :
    (fun i => u i + coeReal n x i) ∈ forward_tube_n n := by
  intro i hi
  have h1 := hu i hi
  have heq : (fun k => -(((u i + coeReal n x i) -
      (u ⟨i.val + 1, hi⟩ + coeReal n x ⟨i.val + 1, hi⟩)) k).im) =
      (fun k => -((u i - u ⟨i.val + 1, hi⟩) k).im) := by
    ext k
    simp [coeReal]
  rw [heq]
  exact h1

private def IsSpatialOrth (G : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  RealGivens.IsRealGivens G ∧
    ∀ v : Fin 4 → ℝ, (G *ᵥ v) 0 = v 0 ∧
      (G *ᵥ v) 1 ^ 2 + (G *ᵥ v) 2 ^ 2 + (G *ᵥ v) 3 ^ 2 =
        v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

private lemma isSpatialOrth_mul {G₁ G₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (h1 : IsSpatialOrth G₁) (h2 : IsSpatialOrth G₂) : IsSpatialOrth (G₁ * G₂) := by
  refine ⟨RealGivens.IsRealGivens.mul h1.1 h2.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  exact ⟨(h1.2 (G₂ *ᵥ v)).1.trans (h2.2 v).1,
    (h1.2 (G₂ *ᵥ v)).2.trans (h2.2 v).2⟩

private lemma isSpatialOrth_xy {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    IsSpatialOrth (RealGivens.givens_xy c s) := by
  refine ⟨RealGivens.IsRealGivens.xy c s h, fun v => ?_⟩
  rw [RealGivens.givens_xy_mulVec]
  refine ⟨rfl, ?_⟩
  change (c * v 1 - s * v 2) ^ 2 + (s * v 1 + c * v 2) ^ 2 + v 3 ^ 2 =
    v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
  calc (c * v 1 - s * v 2) ^ 2 + (s * v 1 + c * v 2) ^ 2 + v 3 ^ 2
      = (c ^ 2 + s ^ 2) * (v 1 ^ 2 + v 2 ^ 2) + v 3 ^ 2 := by ring
    _ = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by rw [h, one_mul]

private lemma isSpatialOrth_zx {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    IsSpatialOrth (RealGivens.givens_zx c s) := by
  refine ⟨RealGivens.IsRealGivens.zx c s h, fun v => ?_⟩
  rw [RealGivens.givens_zx_mulVec]
  refine ⟨rfl, ?_⟩
  change (c * v 1 + s * v 3) ^ 2 + v 2 ^ 2 + (-s * v 1 + c * v 3) ^ 2 =
    v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
  calc (c * v 1 + s * v 3) ^ 2 + v 2 ^ 2 + (-s * v 1 + c * v 3) ^ 2
      = (c ^ 2 + s ^ 2) * (v 1 ^ 2 + v 3 ^ 2) + v 2 ^ 2 := by ring
    _ = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by rw [h, one_mul]; ring

private lemma isSpatialOrth_yz {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    IsSpatialOrth (givens_yz c s) := by
  refine ⟨isRealGivens_yz h, fun v => ?_⟩
  rw [givens_yz_mulVec]
  refine ⟨rfl, ?_⟩
  change v 1 ^ 2 + (c * v 2 - s * v 3) ^ 2 + (s * v 2 + c * v 3) ^ 2 =
    v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
  calc v 1 ^ 2 + (c * v 2 - s * v 3) ^ 2 + (s * v 2 + c * v 3) ^ 2
      = v 1 ^ 2 + (c ^ 2 + s ^ 2) * (v 2 ^ 2 + v 3 ^ 2) := by ring
    _ = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by rw [h, one_mul]; ring

private lemma isSpatialOrth_mulVec_e0 {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : IsSpatialOrth G)
    (a : ℝ) : G *ᵥ ![a, 0, 0, 0] = ![a, 0, 0, 0] := by
  have h0 := (hG.2 ![a, 0, 0, 0]).1
  have hsp := (hG.2 ![a, 0, 0, 0]).2
  change (G *ᵥ ![a, 0, 0, 0]) 1 ^ 2 + (G *ᵥ ![a, 0, 0, 0]) 2 ^ 2 +
      (G *ᵥ ![a, 0, 0, 0]) 3 ^ 2 = 0 ^ 2 + 0 ^ 2 + 0 ^ 2 at hsp
  have h1 : (G *ᵥ ![a, 0, 0, 0]) 1 = 0 := by
    nlinarith only [hsp, sq_nonneg ((G *ᵥ ![a, 0, 0, 0]) 1),
      sq_nonneg ((G *ᵥ ![a, 0, 0, 0]) 2), sq_nonneg ((G *ᵥ ![a, 0, 0, 0]) 3)]
  have h2 : (G *ᵥ ![a, 0, 0, 0]) 2 = 0 := by
    nlinarith only [hsp, sq_nonneg ((G *ᵥ ![a, 0, 0, 0]) 1),
      sq_nonneg ((G *ᵥ ![a, 0, 0, 0]) 2), sq_nonneg ((G *ᵥ ![a, 0, 0, 0]) 3)]
  have h3 : (G *ᵥ ![a, 0, 0, 0]) 3 = 0 := by
    nlinarith only [hsp, sq_nonneg ((G *ᵥ ![a, 0, 0, 0]) 1),
      sq_nonneg ((G *ᵥ ![a, 0, 0, 0]) 2), sq_nonneg ((G *ᵥ ![a, 0, 0, 0]) 3)]
  ext μ
  fin_cases μ <;> simp [h0, h1, h2, h3]

private lemma isSpatialOrth_mulVec_bound {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : IsSpatialOrth G)
    (v : Fin 4 → ℝ) (μ : Fin 4) :
    |(G *ᵥ v) μ| ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
  have h0 := (hG.2 v).1
  have hsp := (hG.2 v).2
  have hsum : (G *ᵥ v) 0 ^ 2 + (G *ᵥ v) 1 ^ 2 + (G *ᵥ v) 2 ^ 2 + (G *ᵥ v) 3 ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    rw [h0]; linarith only [hsp]
  have hsq : (G *ᵥ v) μ ^ 2 ≤ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    fin_cases μ <;>
    · dsimp
      nlinarith only [hsum, sq_nonneg ((G *ᵥ v) 0),
        sq_nonneg ((G *ᵥ v) 1), sq_nonneg ((G *ᵥ v) 2), sq_nonneg ((G *ᵥ v) 3)]
  calc |(G *ᵥ v) μ| = Real.sqrt ((G *ᵥ v) μ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := Real.sqrt_le_sqrt hsq

private lemma forward_tube_align_step1 {n : ℕ} {u : Fin n → Fin 4 → ℂ}
    (hu : u ∈ forward_tube_n n)
    {w : Fin (n - 1) → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    (hre_pos : 0 < (complexMinkowskiSq (∑ j, w j • dVecC u j)).re) :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℝ) (hG : RealGivens.IsRealGivens G)
      (sgn r₀ D c s : ℝ), (sgn = 1 ∨ sgn = -1) ∧ 0 < r₀ ∧ 0 < D ∧ 1 ≤ c ∧
      c ^ 2 - s ^ 2 = 1 ∧
      let hP := Geometry.PolarDecomposition.is_real_givens_proper G hG
      let u₁ := (realLorentzC G hP.1 hP.2.1) • u
      ∑ j, w j • dVecC u₁ j =
        ![((sgn * D : ℝ) : ℂ) - Complex.I * ((c * r₀ : ℝ) : ℂ),
          -Complex.I * ((s * r₀ : ℝ) : ℂ), 0, 0] := by
  let U : Fin 4 → ℂ := ∑ j, w j • dVecC u j
  let imU : Fin 4 → ℝ := fun μ => -(U μ).im
  have himU_flc : imU ∈ forward_light_cone := by
    have him_eq : imU = ∑ j : Fin (n - 1), w j • (fun μ => -(dVecC u j μ).im) := by
      ext μ
      simp only [imU, U, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Complex.im_sum,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, smul_eq_mul]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [him_eq]
    exact forward_light_cone_convex.sum_mem (fun j _ => (hw_pos j).le) hw_sum
      fun j _ => forward_tube_dVecC_flc hu j
  let r₀ : ℝ := Real.sqrt (minkowskiInner imU imU)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr himU_flc.2
  have hr₀_sq : r₀ ^ 2 = minkowskiInner imU imU := Real.sq_sqrt himU_flc.2.le
  let imUnit : Fin 4 → ℝ := (1 / r₀) • imU
  have himUnit_0 : 0 < imUnit 0 := mul_pos (div_pos one_pos hr₀_pos) himU_flc.1
  have himUnit_shell : imUnit 0 ^ 2 - (imUnit 1 ^ 2 + imUnit 2 ^ 2 + imUnit 3 ^ 2) = 1 := by
    have hm : minkowskiInner imUnit imUnit = 1 := by
      dsimp [imUnit]; rw [mi_smul_left, mi_smul_right, ← hr₀_sq]
      have hne : r₀ ≠ 0 := hr₀_pos.ne'
      field_simp [hne]
    rw [minkowskiInner_explicit] at hm
    linarith only [hm]
  obtain ⟨G₀, hG₀, hG₀_eq⟩ := RealGivens.reduce_to_e0 imUnit himUnit_shell himUnit_0
  have hP₀ := Geometry.PolarDecomposition.is_real_givens_proper G₀ hG₀
  let G₀C := realLorentzC G₀ hP₀.1 hP₀.2.1
  let U₁ : Fin 4 → ℂ := G₀C.val.val *ᵥ U
  have hU₁_im : (fun μ => -(U₁ μ).im) = ![r₀, 0, 0, 0] := by
    have h1 : (fun μ => -(U₁ μ).im) = G₀ *ᵥ imU := by
      dsimp [U₁, G₀C]; rw [realLorentzC_mulVec_re_im]
      ext μ
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      simp only [imU, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_neg]
      ring
    have himU_eq : imU = r₀ • imUnit := by
      ext μ; change imU μ = r₀ * ((1 / r₀) * imU μ)
      have hne : r₀ ≠ 0 := hr₀_pos.ne'; field_simp [hne]
    rw [h1, himU_eq, Matrix.mulVec_smul, hG₀_eq]
    ext μ; fin_cases μ <;> simp
  let reU₁ : Fin 4 → ℝ := fun μ => (U₁ μ).re
  obtain ⟨c1, s1, hc1, hs1, _⟩ := RealGivens.reduce_v3_to_0 0 (reU₁ 1) (reU₁ 3)
  let w1 := RealGivens.givens_zx c1 s1 *ᵥ reU₁
  obtain ⟨c2, s2, hc2, hs2, _⟩ := RealGivens.reduce_v2_to_0 0 (w1 1) (w1 2) 0
  let Grot : Matrix (Fin 4) (Fin 4) ℝ := RealGivens.givens_xy c2 s2 * RealGivens.givens_zx c1 s1
  have hGrot_orth : IsSpatialOrth Grot :=
    isSpatialOrth_mul (isSpatialOrth_xy hc2) (isSpatialOrth_zx hc1)
  have hProt := Geometry.PolarDecomposition.is_real_givens_proper Grot hGrot_orth.1
  let GrotC := realLorentzC Grot hProt.1 hProt.2.1
  let U₂ : Fin 4 → ℂ := GrotC.val.val *ᵥ U₁
  have hU₂_im : (fun μ => -(U₂ μ).im) = ![r₀, 0, 0, 0] := by
    have h1 : (fun μ => -(U₂ μ).im) = Grot *ᵥ (fun μ => -(U₁ μ).im) := by
      dsimp [U₂, GrotC]; rw [realLorentzC_mulVec_re_im]
      ext μ
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_neg]
      ring
    rw [h1, hU₁_im]
    exact isSpatialOrth_mulVec_e0 hGrot_orth r₀
  have hU₂_re_23 : (U₂ 2).re = 0 ∧ (U₂ 3).re = 0 := by
    have h1 : (fun μ => (U₂ μ).re) = Grot *ᵥ reU₁ := by
      dsimp [U₂, GrotC, reU₁]; rw [realLorentzC_mulVec_re_im]
      ext μ
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    have hw2_2 : (Grot *ᵥ reU₁) 2 = 0 := by
      dsimp [Grot]; rw [← Matrix.mulVec_mulVec]; change (RealGivens.givens_xy c2 s2 *ᵥ w1) 2 = 0
      rw [RealGivens.givens_xy_mulVec]; exact hs2
    have hw2_3 : (Grot *ᵥ reU₁) 3 = 0 := by
      dsimp [Grot]; rw [← Matrix.mulVec_mulVec]; change (RealGivens.givens_xy c2 s2 *ᵥ w1) 3 = 0
      rw [RealGivens.givens_xy_mulVec]
      dsimp [w1]; rw [RealGivens.givens_zx_mulVec]; exact hs1
    exact ⟨(congrFun h1 2).trans hw2_2, (congrFun h1 3).trans hw2_3⟩
  let a₀ : ℝ := (U₂ 0).re
  let a₁ : ℝ := (U₂ 1).re
  have hsq_eq : complexMinkowskiSq U₂ = complexMinkowskiSq U := by
    have hU₂ : U₂ = (GrotC * G₀C).val.val *ᵥ U := by
      dsimp [U₂, U₁]; rw [← Matrix.mulVec_mulVec]
    rw [hU₂, complexMinkowskiSq, complexMinkowskiBilin_mulVec_eq _ (GrotC * G₀C).property.1]
    rfl
  have hU₂_form : U₂ = ![(a₀ : ℂ) - Complex.I * (r₀ : ℂ), (a₁ : ℂ), 0, 0] := by
    have him0 : (U₂ 0).im = -r₀ := by
      have h := congrFun hU₂_im 0; simp at h; linarith
    have him1 : (U₂ 1).im = 0 := by simpa using congrFun hU₂_im 1
    have him2 : (U₂ 2).im = 0 := by simpa using congrFun hU₂_im 2
    have him3 : (U₂ 3).im = 0 := by simpa using congrFun hU₂_im 3
    ext μ
    fin_cases μ
    · apply Complex.ext <;> simp [a₀, him0]
    · apply Complex.ext <;> simp [a₁, him1]
    · apply Complex.ext <;> simp [hU₂_re_23.1, him2]
    · apply Complex.ext <;> simp [hU₂_re_23.2, him3]
  have hre_U₂ : (complexMinkowskiSq U₂).re = a₀ ^ 2 - r₀ ^ 2 - a₁ ^ 2 := by
    rw [hU₂_form, complexMinkowskiSq_explicit]
    simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, pow_two]
  have ha_diff_pos : 0 < a₀ ^ 2 - a₁ ^ 2 := by
    have h1 : 0 < a₀ ^ 2 - r₀ ^ 2 - a₁ ^ 2 := by rw [← hre_U₂, hsq_eq]; exact hre_pos
    nlinarith only [h1, sq_nonneg r₀]
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero, zero_sub] at ha_diff_pos
    nlinarith only [ha_diff_pos, sq_nonneg a₁]
  let D : ℝ := Real.sqrt (a₀ ^ 2 - a₁ ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr ha_diff_pos
  have hD_sq : D ^ 2 = a₀ ^ 2 - a₁ ^ 2 := Real.sq_sqrt ha_diff_pos.le
  let sgn : ℝ := if 0 < a₀ then 1 else -1
  have hsgn_or : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
  have hsgn_a₀ : sgn * a₀ = |a₀| := by
    dsimp [sgn]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) ha₀_ne)]
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn_or with h | h <;> simp [h]
  let c : ℝ := |a₀| / D
  let s : ℝ := (sgn * a₁) / D
  have hcs_sq : c ^ 2 - s ^ 2 = 1 := by
    dsimp [c, s]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    calc (|a₀| / D) ^ 2 - (sgn * a₁ / D) ^ 2
        = (|a₀| ^ 2 - sgn ^ 2 * a₁ ^ 2) / D ^ 2 := by ring
      _ = (a₀ ^ 2 - a₁ ^ 2) / D ^ 2 := by rw [sq_abs, hsgn_sq, one_mul]
      _ = 1 := by rw [← hD_sq, div_self (sq_pos_of_pos hD_pos).ne']
  have hc_ge_one : 1 ≤ c := by
    have h1 : 1 ≤ c ^ 2 := by linarith only [hcs_sq, sq_nonneg s]
    have hc_pos : 0 < c := div_pos (abs_pos.mpr ha₀_ne) hD_pos
    nlinarith only [h1, hc_pos]
  let G_tx := RealGivens.givens_t_x c s
  have hG_tx_ig : RealGivens.IsRealGivens G_tx :=
    RealGivens.IsRealGivens.tx c s hcs_sq (by linarith only [hc_ge_one])
  let Gtot : Matrix (Fin 4) (Fin 4) ℝ := G_tx * Grot * G₀
  have hGtot_ig : RealGivens.IsRealGivens Gtot :=
    RealGivens.IsRealGivens.mul (RealGivens.IsRealGivens.mul hG_tx_ig hGrot_orth.1) hG₀
  refine ⟨Gtot, hGtot_ig, sgn, r₀, D, c, -s, hsgn_or, hr₀_pos, hD_pos, hc_ge_one,
    by linarith only [hcs_sq, show (-s) ^ 2 = s ^ 2 by ring], ?_⟩
  dsimp only
  have hPtot := Geometry.PolarDecomposition.is_real_givens_proper Gtot hGtot_ig
  have hGtotC_mul : (realLorentzC Gtot hPtot.1 hPtot.2.1).val.val =
      (realLorentzC G_tx (Geometry.PolarDecomposition.is_real_givens_proper G_tx hG_tx_ig).1
        (Geometry.PolarDecomposition.is_real_givens_proper G_tx hG_tx_ig).2.1).val.val *
      (GrotC.val.val * G₀C.val.val) := by
    ext μ ν
    simp only [realLorentzC, Gtot, GrotC, G₀C, Matrix.mul_apply, Matrix.map_apply,
      Fin.sum_univ_four]
    push_cast
    ring
  have hsum_eq : ∑ j, w j • dVecC ((realLorentzC Gtot hPtot.1 hPtot.2.1) • u) j =
      (realLorentzC G_tx (Geometry.PolarDecomposition.is_real_givens_proper G_tx hG_tx_ig).1
        (Geometry.PolarDecomposition.is_real_givens_proper G_tx hG_tx_ig).2.1).val.val *ᵥ U₂ := by
    have hL : ∀ j, dVecC ((realLorentzC Gtot hPtot.1 hPtot.2.1) • u) j =
        (realLorentzC Gtot hPtot.1 hPtot.2.1).val.val *ᵥ dVecC u j := fun j =>
      dVecC_smul _ _ j
    simp_rw [hL, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
    change (realLorentzC Gtot hPtot.1 hPtot.2.1).val.val *ᵥ U = _
    rw [hGtotC_mul, ← Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hsum_eq, realLorentzC_mulVec_re_im, hU₂_form]
  have hre : G_tx *ᵥ (fun ν => ((![(a₀ : ℂ) - Complex.I * (r₀ : ℂ), (a₁ : ℂ), 0, 0] ν)).re) =
      ![sgn * D, 0, 0, 0] := by
    have hvec : (fun ν => ((![(a₀ : ℂ) - Complex.I * (r₀ : ℂ), (a₁ : ℂ), 0, 0] ν)).re) =
        ![a₀, a₁, 0, 0] := by
      ext μ; fin_cases μ <;> simp
    rw [hvec, show G_tx = RealGivens.givens_t_x c s from rfl, RealGivens.givens_t_x_mulVec]
    have hD_ne : D ≠ 0 := hD_pos.ne'
    ext μ
    fin_cases μ
    · change c * ![a₀, a₁, 0, 0] 0 - s * ![a₀, a₁, 0, 0] 1 = sgn * D
      calc c * ![a₀, a₁, 0, 0] 0 - s * ![a₀, a₁, 0, 0] 1
          = (|a₀| * a₀ - sgn * a₁ * a₁) / D := by dsimp [c, s]; ring
        _ = sgn * ((a₀ ^ 2 - a₁ ^ 2) / D) := by rw [← hsgn_a₀]; ring
        _ = sgn * (D ^ 2 / D) := by rw [hD_sq]
        _ = sgn * D := by rw [sq, mul_div_cancel_right₀ D hD_ne]
    · change -s * ![a₀, a₁, 0, 0] 0 + c * ![a₀, a₁, 0, 0] 1 = 0
      calc -s * ![a₀, a₁, 0, 0] 0 + c * ![a₀, a₁, 0, 0] 1
          = (-(sgn * a₀) * a₁ + |a₀| * a₁) / D := by dsimp [c, s]; ring
        _ = 0 := by rw [hsgn_a₀]; ring
    · simp
    · simp
  have him : G_tx *ᵥ (fun ν => ((![(a₀ : ℂ) - Complex.I * (r₀ : ℂ), (a₁ : ℂ), 0, 0] ν)).im) =
      ![-(c * r₀), -(-s * r₀), 0, 0] := by
    have hvec : (fun ν => ((![(a₀ : ℂ) - Complex.I * (r₀ : ℂ), (a₁ : ℂ), 0, 0] ν)).im) =
        ![-r₀, 0, 0, 0] := by
      ext μ; fin_cases μ <;> simp
    rw [hvec, show G_tx = RealGivens.givens_t_x c s from rfl, RealGivens.givens_t_x_mulVec]
    ext μ
    fin_cases μ <;> simp
  rw [hre, him]
  ext μ
  fin_cases μ
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

private lemma forward_tube_align_step2 {n : ℕ} (u₁ : Fin n → Fin 4 → ℂ) (j₀ j₁ : Fin (n - 1))
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ (G_rot : Matrix (Fin 4) (Fin 4) ℝ) (hG_rot : IsSpatialOrth G_rot),
      let hP := Geometry.PolarDecomposition.is_real_givens_proper G_rot hG_rot.1
      let u₂ := (realLorentzC G_rot hP.1 hP.2.1) • u₁
      (dVecC u₂ j₀ 2).re = 0 ∧ (dVecC u₂ j₀ 3).re = 0 ∧ 0 ≤ sgn * (dVecC u₂ j₀ 1).re ∧
        (dVecC u₂ j₁ 3).re = 0 ∧ 0 ≤ sgn * (dVecC u₂ j₁ 2).re := by
  let a : Fin 4 → ℝ := fun μ => sgn * (dVecC u₁ j₀ μ).re
  obtain ⟨c1, s1, hc1, hs1, _⟩ := RealGivens.reduce_v3_to_0 0 (a 1) (a 3)
  let w1 := RealGivens.givens_zx c1 s1 *ᵥ a
  obtain ⟨c2, s2, hc2, hs2, _⟩ := RealGivens.reduce_v2_to_0 0 (w1 1) (w1 2) 0
  let w2 := RealGivens.givens_xy c2 s2 *ᵥ w1
  let c3 : ℝ := if 0 ≤ w2 1 then 1 else -1
  have hc3 : c3 ^ 2 + (0 : ℝ) ^ 2 = 1 := by dsimp [c3]; split_ifs <;> norm_num
  let G_j0 : Matrix (Fin 4) (Fin 4) ℝ :=
    RealGivens.givens_xy c3 0 * RealGivens.givens_xy c2 s2 * RealGivens.givens_zx c1 s1
  have hG_j0 : IsSpatialOrth G_j0 :=
    isSpatialOrth_mul (isSpatialOrth_mul (isSpatialOrth_xy hc3) (isSpatialOrth_xy hc2))
      (isSpatialOrth_zx hc1)
  have hGj0_a2 : (G_j0 *ᵥ a) 2 = 0 := by
    dsimp [G_j0]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (RealGivens.givens_xy c3 0 *ᵥ w2) 2 = 0
    rw [RealGivens.givens_xy_mulVec]; dsimp [w2]; rw [RealGivens.givens_xy_mulVec]; simp [hs2]
  have hGj0_a3 : (G_j0 *ᵥ a) 3 = 0 := by
    dsimp [G_j0]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (RealGivens.givens_xy c3 0 *ᵥ w2) 3 = 0
    rw [RealGivens.givens_xy_mulVec]; dsimp [w2]; rw [RealGivens.givens_xy_mulVec]
    dsimp [w1]; rw [RealGivens.givens_zx_mulVec]; exact hs1
  have hGj0_a1 : 0 ≤ (G_j0 *ᵥ a) 1 := by
    dsimp [G_j0]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change 0 ≤ (RealGivens.givens_xy c3 0 *ᵥ w2) 1
    rw [RealGivens.givens_xy_mulVec]
    change 0 ≤ c3 * w2 1 - 0 * w2 2
    rw [zero_mul, sub_zero]
    dsimp [c3]
    split_ifs with h
    · linarith
    · have hlt : w2 1 < 0 := lt_of_not_ge h
      linarith
  let b : Fin 4 → ℝ := G_j0 *ᵥ (fun μ => sgn * (dVecC u₁ j₁ μ).re)
  obtain ⟨c0, s0, hc0, hs0, _⟩ := RealGivens.reduce_v2_to_0 0 (b 2) (b 3) 0
  have hcs_ex : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      s * b 2 + c * b 3 = 0 ∧ 0 ≤ c * b 2 - s * b 3 := by
    by_cases hp : 0 ≤ c0 * b 2 - s0 * b 3
    · exact ⟨c0, s0, hc0, hs0, hp⟩
    · refine ⟨-c0, -s0, by linarith only [hc0, show (-c0)^2 + (-s0)^2 = c0^2 + s0^2 by ring],
        by rw [neg_mul, neg_mul, ← neg_add, hs0, neg_zero], ?_⟩
      linarith only [not_le.mp hp]
  rcases hcs_ex with ⟨c4, s4, hc4, hs4_zero, hs4_nonneg⟩
  let G_j1 := givens_yz c4 s4
  have hG_j1 : IsSpatialOrth G_j1 := isSpatialOrth_yz hc4
  let G_rot := G_j1 * G_j0
  have hG_rot : IsSpatialOrth G_rot := isSpatialOrth_mul hG_j1 hG_j0
  refine ⟨G_rot, hG_rot, ?_⟩
  dsimp only
  have hP := Geometry.PolarDecomposition.is_real_givens_proper G_rot hG_rot.1
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with h | h <;> simp [h]
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with h | h <;> simp [h]
  have hj0_re : (fun μ => sgn * (dVecC ((realLorentzC G_rot hP.1 hP.2.1) • u₁) j₀ μ).re) =
      G_j1 *ᵥ (G_j0 *ᵥ a) := by
    rw [dVecC_smul, realLorentzC_mulVec_re_im]
    ext μ
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    change (sgn • (G_rot *ᵥ (fun ν => (dVecC u₁ j₀ ν).re))) μ = _
    rw [← Matrix.mulVec_smul]
    dsimp [G_rot, a]; rw [← Matrix.mulVec_mulVec]; rfl
  have hj1_re : (fun μ => sgn * (dVecC ((realLorentzC G_rot hP.1 hP.2.1) • u₁) j₁ μ).re) =
      G_j1 *ᵥ b := by
    rw [dVecC_smul, realLorentzC_mulVec_re_im]
    ext μ
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    change (sgn • (G_rot *ᵥ (fun ν => (dVecC u₁ j₁ ν).re))) μ = _
    rw [← Matrix.mulVec_smul]
    dsimp [G_rot, b]; rw [← Matrix.mulVec_mulVec]; rfl
  have hj0_eq2 : (dVecC ((realLorentzC G_rot hP.1 hP.2.1) • u₁) j₀ 2).re = 0 := by
    have h := congrFun hj0_re 2
    have h0 : sgn * (dVecC ((realLorentzC G_rot hP.1 hP.2.1) • u₁) j₀ 2).re = 0 := by
      rw [h]; dsimp [G_j1]; rw [givens_yz_mulVec]; simp [hGj0_a2, hGj0_a3]
    exact (mul_eq_zero.mp h0).resolve_left hsgn_ne
  have hj0_eq3 : (dVecC ((realLorentzC G_rot hP.1 hP.2.1) • u₁) j₀ 3).re = 0 := by
    have h := congrFun hj0_re 3
    have h0 : sgn * (dVecC ((realLorentzC G_rot hP.1 hP.2.1) • u₁) j₀ 3).re = 0 := by
      rw [h]; dsimp [G_j1]; rw [givens_yz_mulVec]; simp [hGj0_a2, hGj0_a3]
    exact (mul_eq_zero.mp h0).resolve_left hsgn_ne
  have hj0_eq1 : 0 ≤ sgn * (dVecC ((realLorentzC G_rot hP.1 hP.2.1) • u₁) j₀ 1).re := by
    have h := congrFun hj0_re 1
    rw [h]; dsimp [G_j1]; rw [givens_yz_mulVec]; exact hGj0_a1
  have hj1_eq3 : (dVecC ((realLorentzC G_rot hP.1 hP.2.1) • u₁) j₁ 3).re = 0 := by
    have h := congrFun hj1_re 3
    have h0 : sgn * (dVecC ((realLorentzC G_rot hP.1 hP.2.1) • u₁) j₁ 3).re = 0 := by
      rw [h]; dsimp [G_j1]; rw [givens_yz_mulVec]; exact hs4_zero
    exact (mul_eq_zero.mp h0).resolve_left hsgn_ne
  have hj1_eq2 : 0 ≤ sgn * (dVecC ((realLorentzC G_rot hP.1 hP.2.1) • u₁) j₁ 2).re := by
    have h := congrFun hj1_re 2
    rw [h]; dsimp [G_j1]; rw [givens_yz_mulVec]; exact hs4_nonneg
  exact ⟨hj0_eq2, hj0_eq3, hj0_eq1, hj1_eq3, hj1_eq2⟩

noncomputable def colMat4 (v₀ v₁ v₂ v₃ : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ![v₀, v₁, v₂, v₃] j i

lemma colMat4_mul (M : Matrix (Fin 4) (Fin 4) ℂ) (v₀ v₁ v₂ v₃ : Fin 4 → ℂ) :
    M * colMat4 v₀ v₁ v₂ v₃ = colMat4 (M *ᵥ v₀) (M *ᵥ v₁) (M *ᵥ v₂) (M *ᵥ v₃) := by
  ext i j
  fin_cases j <;>
  · simp [colMat4, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

lemma colMat4_det_lower (m₀ a₀ a₁ b₀ b₁ b₂ c₀ c₁ c₂ c₃ : ℂ) :
    (colMat4 ![m₀, 0, 0, 0] ![a₀, a₁, 0, 0] ![b₀, b₁, b₂, 0] ![c₀, c₁, c₂, c₃]).det =
      m₀ * a₁ * b₂ * c₃ := by
  have htri : (colMat4 ![m₀, 0, 0, 0] ![a₀, a₁, 0, 0] ![b₀, b₁, b₂, 0]
      ![c₀, c₁, c₂, c₃]).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [colMat4]
  rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_four]
  simp [colMat4]

lemma lorentz_limit_one_of_col_tendsto
    (L_seq : ℕ → SpecialSpecialComplexLorentzGroup)
    (A_seq W_seq : ℕ → Matrix (Fin 4) (Fin 4) ℂ)
    (A_canon : Matrix (Fin 4) (Fin 4) ℂ) (hdet_canon : A_canon.det ≠ 0)
    (hmul : ∀ k, (L_seq k).val.val * A_seq k = W_seq k)
    (hA_lim : ∀ μ ν : Fin 4, Tendsto (fun k => A_seq k μ ν) atTop (𝓝 (A_canon μ ν)))
    (hW_lim : ∀ μ ν : Fin 4, Tendsto (fun k => W_seq k μ ν) atTop (𝓝 (A_canon μ ν))) :
    ∀ μ ν : Fin 4,
      Tendsto (fun k => (L_seq k).val.val μ ν) atTop (𝓝 ((1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν)) := by
  have hA_tend : Tendsto A_seq atTop (𝓝 A_canon) :=
    tendsto_pi_nhds.mpr fun μ => tendsto_pi_nhds.mpr fun ν => hA_lim μ ν
  have hW_tend : Tendsto W_seq atTop (𝓝 A_canon) :=
    tendsto_pi_nhds.mpr fun μ => tendsto_pi_nhds.mpr fun ν => hW_lim μ ν
  have hid : Continuous (fun X : Matrix (Fin 4) (Fin 4) ℂ => X) := continuous_id
  have hdet_tend : Tendsto (fun k => (A_seq k).det) atTop (𝓝 A_canon.det) :=
    hid.matrix_det.continuousAt.tendsto.comp hA_tend
  have hne_ev : ∀ᶠ k in atTop, (A_seq k).det ≠ 0 :=
    hdet_tend.eventually (isOpen_ne.mem_nhds hdet_canon)
  have hcay_tend : Tendsto (fun k => cayleyInv (A_seq k)) atTop (𝓝 (cayleyInv A_canon)) :=
    (continuous_cayleyInv.continuousAt
      ((isOpen_ne.preimage hid.matrix_det).mem_nhds hdet_canon)).tendsto.comp hA_tend
  have hprod_tend :
      Tendsto (fun k => W_seq k * cayleyInv (A_seq k)) atTop (𝓝 (A_canon * cayleyInv A_canon)) :=
    hW_tend.mul hcay_tend
  have hcanon_one : A_canon * cayleyInv A_canon = 1 := by
    rw [cayleyInv_eq_inv]
    exact Matrix.mul_nonsing_inv A_canon (isUnit_iff_ne_zero.mpr hdet_canon)
  rw [hcanon_one] at hprod_tend
  have hL_ev : ∀ᶠ k in atTop, W_seq k * cayleyInv (A_seq k) = (L_seq k).val.val := by
    refine hne_ev.mono fun k hk => ?_
    rw [cayleyInv_eq_inv, ← hmul k, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk), Matrix.mul_one]
  have hL_tend : Tendsto (fun k => (L_seq k).val.val) atTop (𝓝 1) :=
    hprod_tend.congr' hL_ev
  intro μ ν
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL_tend μ) ν

lemma mulVec_real_smul (M : Matrix (Fin 4) (Fin 4) ℂ) (c : ℝ) (v : Fin 4 → ℂ) :
    M *ᵥ (c • v) = c • (M *ᵥ v) := by
  simp only [Matrix.mulVec_smul]

private lemma flc_spatial_abs_le {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone) (μ : Fin 4) :
    |v μ| ≤ v 0 := by
  have h0 : 0 < v 0 := hv.1
  have hsp := hv.2
  rw [minkowskiInner_explicit] at hsp
  fin_cases μ <;> dsimp
  · exact (abs_of_pos h0).le
  · have h1 : v 1 ^ 2 ≤ v 0 ^ 2 := by nlinarith only [hsp, sq_nonneg (v 2), sq_nonneg (v 3)]
    exact abs_le.mpr ⟨by nlinarith only [h1, h0], by nlinarith only [h1, h0]⟩
  · have h2 : v 2 ^ 2 ≤ v 0 ^ 2 := by nlinarith only [hsp, sq_nonneg (v 1), sq_nonneg (v 3)]
    exact abs_le.mpr ⟨by nlinarith only [h2, h0], by nlinarith only [h2, h0]⟩
  · have h3 : v 3 ^ 2 ≤ v 0 ^ 2 := by nlinarith only [hsp, sq_nonneg (v 1), sq_nonneg (v 2)]
    exact abs_le.mpr ⟨by nlinarith only [h3, h0], by nlinarith only [h3, h0]⟩

private lemma continuous_complexMinkowskiBilin :
    Continuous (fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => complexMinkowskiBilin p.1 p.2) := by
  have heq : ∀ p : (Fin 4 → ℂ) × (Fin 4 → ℂ),
      complexMinkowskiBilin p.1 p.2 =
        p.1 0 * p.2 0 - p.1 1 * p.2 1 - p.1 2 * p.2 2 - p.1 3 * p.2 3 := fun p => by
    simp [complexMinkowskiBilin, dotProduct, Matrix.mulVec, minkowskiMetric, Fin.sum_univ_four]
    ring
  refine Continuous.congr ?_ fun p => (heq p).symm
  exact ((((continuous_apply 0).comp continuous_fst).mul
      ((continuous_apply 0).comp continuous_snd)).sub
    (((continuous_apply 1).comp continuous_fst).mul
      ((continuous_apply 1).comp continuous_snd))).sub
    (((continuous_apply 2).comp continuous_fst).mul
      ((continuous_apply 2).comp continuous_snd)) |>.sub
    (((continuous_apply 3).comp continuous_fst).mul
      ((continuous_apply 3).comp continuous_snd))

lemma complexMinkowskiBilin_re_im (u v : Fin 4 → ℂ) :
    (complexMinkowskiBilin u v).re =
      minkowskiInner (fun μ => (u μ).re) (fun μ => (v μ).re) -
        minkowskiInner (fun μ => (u μ).im) (fun μ => (v μ).im) ∧
    (complexMinkowskiBilin u v).im =
      minkowskiInner (fun μ => (u μ).re) (fun μ => (v μ).im) +
        minkowskiInner (fun μ => (u μ).im) (fun μ => (v μ).re) := by
  simp only [complexMinkowskiBilin, minkowskiInner_explicit, dotProduct, Matrix.mulVec,
    minkowskiMetric, Fin.sum_univ_four]
  constructor
  · simp [Complex.add_re, Complex.mul_re, Complex.neg_re]
    ring
  · simp [Complex.add_im, Complex.mul_im, Complex.neg_im]
    ring

lemma colMat4_det_sub_re_tendsto (A : ℕ → Matrix (Fin 4) (Fin 4) ℂ)
    (B : ℝ) (_ : 0 < B) (hB : ∀ k (i j : Fin 4), ‖A k i j‖ ≤ B)
    (him : ∀ i j : Fin 4, Tendsto (fun k => (A k i j).im) atTop (𝓝 0)) :
    Tendsto (fun k => (A k).det -
      (Matrix.of fun i j => ((A k i j).re : ℂ)).det) atTop (𝓝 0) := by
  let R : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun k => Matrix.of fun i j => ((A k i j).re : ℂ)
  have hRB : ∀ k (i j : Fin 4), ‖R k i j‖ ≤ B := fun k i j => by
    dsimp [R]; rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (A k i j)).trans (hB k i j)
  have hdiff_lim : ∀ i j : Fin 4, Tendsto (fun k => A k i j - R k i j) atTop (𝓝 0) := by
    intro i j
    have heq : (fun k => A k i j - R k i j) =
        fun k => Complex.I * ((A k i j).im : ℂ) := by
      ext k; apply Complex.ext <;> simp [R]
    rw [heq]
    have h0 : Complex.I * ((0 : ℝ) : ℂ) = 0 := by simp
    rw [← h0]
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (him i j))
  have hσ_lim : ∀ σ : Equiv.Perm (Fin 4),
      Tendsto (fun k => (Equiv.Perm.sign σ : ℂ) *
        (∏ i : Fin 4, A k (σ i) i - ∏ i : Fin 4, R k (σ i) i)) atTop (𝓝 0) := by
    intro σ
    have hid : ∀ k, (∏ i : Fin 4, A k (σ i) i - ∏ i : Fin 4, R k (σ i) i) =
        (A k (σ 0) 0 - R k (σ 0) 0) * A k (σ 1) 1 * A k (σ 2) 2 * A k (σ 3) 3 +
        R k (σ 0) 0 * (A k (σ 1) 1 - R k (σ 1) 1) * A k (σ 2) 2 * A k (σ 3) 3 +
        R k (σ 0) 0 * R k (σ 1) 1 * (A k (σ 2) 2 - R k (σ 2) 2) * A k (σ 3) 3 +
        R k (σ 0) 0 * R k (σ 1) 1 * R k (σ 2) 2 * (A k (σ 3) 3 - R k (σ 3) 3) := fun k => by
      simp only [Fin.prod_univ_four]; ring
    have ht0 : Tendsto (fun k =>
        (A k (σ 0) 0 - R k (σ 0) 0) * A k (σ 1) 1 * A k (σ 2) 2 * A k (σ 3) 3) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (g := fun k => ‖A k (σ 0) 0 - R k (σ 0) 0‖ * B * B * B) (fun k => ?_) ?_)
      · calc ‖(A k (σ 0) 0 - R k (σ 0) 0) * A k (σ 1) 1 * A k (σ 2) 2 * A k (σ 3) 3‖
            = ‖A k (σ 0) 0 - R k (σ 0) 0‖ * ‖A k (σ 1) 1‖ * ‖A k (σ 2) 2‖ * ‖A k (σ 3) 3‖ := by
              simp only [norm_mul]
          _ ≤ ‖A k (σ 0) 0 - R k (σ 0) 0‖ * B * B * B := by
              gcongr
              · exact hB k (σ 1) 1
              · exact hB k (σ 2) 2
              · exact hB k (σ 3) 3
      · simpa using (((hdiff_lim (σ 0) 0).norm.mul tendsto_const_nhds).mul
          tendsto_const_nhds).mul tendsto_const_nhds
    have ht1 : Tendsto (fun k =>
        R k (σ 0) 0 * (A k (σ 1) 1 - R k (σ 1) 1) * A k (σ 2) 2 * A k (σ 3) 3) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (g := fun k => B * ‖A k (σ 1) 1 - R k (σ 1) 1‖ * B * B) (fun k => ?_) ?_)
      · calc ‖R k (σ 0) 0 * (A k (σ 1) 1 - R k (σ 1) 1) * A k (σ 2) 2 * A k (σ 3) 3‖
            = ‖R k (σ 0) 0‖ * ‖A k (σ 1) 1 - R k (σ 1) 1‖ * ‖A k (σ 2) 2‖ * ‖A k (σ 3) 3‖ := by
              simp only [norm_mul]
          _ ≤ B * ‖A k (σ 1) 1 - R k (σ 1) 1‖ * B * B := by
              gcongr
              · exact hRB k (σ 0) 0
              · exact hB k (σ 2) 2
              · exact hB k (σ 3) 3
      · simpa using ((tendsto_const_nhds.mul (hdiff_lim (σ 1) 1).norm).mul
          tendsto_const_nhds).mul tendsto_const_nhds
    have ht2 : Tendsto (fun k =>
        R k (σ 0) 0 * R k (σ 1) 1 * (A k (σ 2) 2 - R k (σ 2) 2) * A k (σ 3) 3) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (g := fun k => B * B * ‖A k (σ 2) 2 - R k (σ 2) 2‖ * B) (fun k => ?_) ?_)
      · calc ‖R k (σ 0) 0 * R k (σ 1) 1 * (A k (σ 2) 2 - R k (σ 2) 2) * A k (σ 3) 3‖
            = ‖R k (σ 0) 0‖ * ‖R k (σ 1) 1‖ * ‖A k (σ 2) 2 - R k (σ 2) 2‖ * ‖A k (σ 3) 3‖ := by
              simp only [norm_mul]
          _ ≤ B * B * ‖A k (σ 2) 2 - R k (σ 2) 2‖ * B := by
              gcongr
              · exact hRB k (σ 0) 0
              · exact hRB k (σ 1) 1
              · exact hB k (σ 3) 3
      · simpa using ((tendsto_const_nhds.mul tendsto_const_nhds).mul
          (hdiff_lim (σ 2) 2).norm).mul tendsto_const_nhds
    have ht3 : Tendsto (fun k =>
        R k (σ 0) 0 * R k (σ 1) 1 * R k (σ 2) 2 * (A k (σ 3) 3 - R k (σ 3) 3)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (g := fun k => B * B * B * ‖A k (σ 3) 3 - R k (σ 3) 3‖) (fun k => ?_) ?_)
      · calc ‖R k (σ 0) 0 * R k (σ 1) 1 * R k (σ 2) 2 * (A k (σ 3) 3 - R k (σ 3) 3)‖
            = ‖R k (σ 0) 0‖ * ‖R k (σ 1) 1‖ * ‖R k (σ 2) 2‖ * ‖A k (σ 3) 3 - R k (σ 3) 3‖ := by
              simp only [norm_mul]
          _ ≤ B * B * B * ‖A k (σ 3) 3 - R k (σ 3) 3‖ := by
              gcongr
              · exact hRB k (σ 0) 0
              · exact hRB k (σ 1) 1
              · exact hRB k (σ 2) 2
      · simpa using ((tendsto_const_nhds.mul tendsto_const_nhds).mul
          tendsto_const_nhds).mul (hdiff_lim (σ 3) 3).norm
    have hsum : Tendsto (fun k => ∏ i : Fin 4, A k (σ i) i - ∏ i : Fin 4, R k (σ i) i)
        atTop (𝓝 0) := by
      have h00 : (0 : ℂ) + 0 + 0 + 0 = 0 := by ring
      rw [← h00]
      simp_rw [hid]
      exact ((ht0.add ht1).add ht2).add ht3
    simpa using tendsto_const_nhds.mul hsum
  have hdet_eq : ∀ k, (A k).det - (Matrix.of fun i j => ((A k i j).re : ℂ)).det =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
        (∏ i : Fin 4, A k (σ i) i - ∏ i : Fin 4, R k (σ i) i) := fun k => by
    change (A k).det - (R k).det = _
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  simp_rw [hdet_eq]
  have hzero : (∑ _σ : Equiv.Perm (Fin 4), (0 : ℂ)) = 0 := Finset.sum_const_zero
  rw [← hzero]
  exact tendsto_finsetSum _ fun σ _ => hσ_lim σ

lemma branch_conn_type1_step_U4 {n : ℕ} (hn : 1 < n) {y₀ : Fin n → Fin 4 → ℝ}
    {G_ref : Matrix (Fin 4) (Fin 4) ℝ} (hG_ref : RealGivens.IsRealGivens G_ref)
    {sgn_ref : ℝ} (hsgn_ref : sgn_ref = 1 ∨ sgn_ref = -1)
    {w : Fin (n - 1) → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {m₀ : ℝ} (hm₀_pos : 0 < m₀) (j₀ j₁ : Fin (n - 1))
    (hdC_U : ∑ j, w j • (sgn_ref • (G_ref *ᵥ dVec y₀ j)) = ![m₀, 0, 0, 0])
    {z_seq : ℕ → Fin n → Fin 4 → ℂ}
    (hz_lim : ∀ i μ, Tendsto (fun k => z_seq k i μ) atTop (𝓝 (coeReal n y₀ i μ)))
    {M_seq : ℕ → SpecialSpecialComplexLorentzGroup}
    {u_seq : ℕ → Fin n → Fin 4 → ℂ}
    (hu_ft : ∀ k, u_seq k ∈ forward_tube_n n)
    (hMz : ∀ k, M_seq k • u_seq k = z_seq k)
    (hW_re : ∀ k, m₀ ^ 2 / 2 < (complexMinkowskiSq (∑ j, w j • dVecC (z_seq k) j)).re) :
    ∃ (sgn_seq D_seq : ℕ → ℝ) (u4_seq : ℕ → Fin n → Fin 4 → ℂ)
      (M4_seq L_seq : ℕ → SpecialSpecialComplexLorentzGroup),
      (∀ k, sgn_seq k = 1 ∨ sgn_seq k = -1) ∧
      (∀ k, 0 < D_seq k) ∧
      (∀ k, u4_seq k ∈ forward_tube_n n) ∧
      (∀ k, M4_seq k • u4_seq k = z_seq k) ∧
      (∀ k, ∃ hlor hdet, L_seq k =
        realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hlor hdet * M4_seq k) ∧
      (∀ k, (fun μ => ((∑ j, w j • dVecC (u4_seq k) j) μ).re) = ![sgn_seq k * D_seq k, 0, 0, 0]) ∧
      (∀ k, (dVecC (u4_seq k) j₀ 2).re = 0 ∧ (dVecC (u4_seq k) j₀ 3).re = 0 ∧
        0 ≤ sgn_seq k * (dVecC (u4_seq k) j₀ 1).re ∧
        (dVecC (u4_seq k) j₁ 3).re = 0 ∧ 0 ≤ sgn_seq k * (dVecC (u4_seq k) j₁ 2).re) ∧
      Tendsto D_seq atTop (𝓝 m₀) ∧
      (∀ μ : Fin 4, Tendsto (fun k => ((∑ j, w j • dVecC (u4_seq k) j) μ).im) atTop (𝓝 0)) ∧
      (∀ j μ, Tendsto (fun k => (dVecC (u4_seq k) j μ).im) atTop (𝓝 0)) := by
  let dCanon : Fin (n - 1) → Fin 4 → ℝ := fun j => sgn_ref • (G_ref *ᵥ dVec y₀ j)
  have hG_ref_lor := (Geometry.PolarDecomposition.is_real_givens_proper G_ref hG_ref).1
  have hG_ref_det := (Geometry.PolarDecomposition.is_real_givens_proper G_ref hG_ref).2.1
  let W_seq : ℕ → Fin 4 → ℂ := fun k => ∑ j, w j • dVecC (z_seq k) j
  let W₀ : Fin 4 → ℝ := ∑ j, w j • dVec y₀ j
  have hdZ_lim : ∀ j μ, Tendsto (fun k => dVecC (z_seq k) j μ) atTop (𝓝 (dVec y₀ j μ : ℂ)) := by
    intro j μ
    have hj := j.isLt
    have heq : (dVec y₀ j μ : ℂ) =
        coeReal n y₀ ⟨j.val, by omega⟩ μ - coeReal n y₀ ⟨j.val + 1, by omega⟩ μ := by
      simp [dVec, coeReal]
    rw [heq]
    exact (hz_lim ⟨j.val, by omega⟩ μ).sub (hz_lim ⟨j.val + 1, by omega⟩ μ)
  have hW_lim : ∀ μ, Tendsto (fun k => W_seq k μ) atTop (𝓝 (W₀ μ : ℂ)) := fun μ => by
    have heq : (W₀ μ : ℂ) = ∑ j : Fin (n - 1), (w j : ℂ) * (dVec y₀ j μ : ℂ) := by
      simp [W₀, Finset.sum_apply]
    rw [heq]
    dsimp [W_seq]
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hdZ_lim j μ)
  have hW₀_eq : sgn_ref • (G_ref *ᵥ W₀) = ![m₀, 0, 0, 0] := by
    have h1 : sgn_ref • (G_ref *ᵥ W₀) = ∑ j, w j • dCanon j := by
      dsimp [W₀, dCanon]; rw [Matrix.mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, smul_smul, smul_smul, mul_comm]
    rwa [h1]
  have hW₀_sq : minkowskiInner W₀ W₀ = m₀ ^ 2 := by
    have hsq1 : minkowskiInner (sgn_ref • (G_ref *ᵥ W₀)) (sgn_ref • (G_ref *ᵥ W₀)) =
        minkowskiInner W₀ W₀ := by
      have hs : sgn_ref ^ 2 = 1 := by rcases hsgn_ref with h | h <;> simp [h]
      rw [mi_smul_left, mi_smul_right, real_lorentz_preserves_inner hG_ref_lor]
      calc sgn_ref * (sgn_ref * minkowskiInner W₀ W₀) = sgn_ref ^ 2 * minkowskiInner W₀ W₀ := by
            ring
        _ = minkowskiInner W₀ W₀ := by rw [hs, one_mul]
    rw [← hsq1, hW₀_eq, minkowskiInner_explicit]
    simp; ring
  have hstep : ∀ k, ∃ (G₁ : Matrix (Fin 4) (Fin 4) ℝ) (hG₁ : RealGivens.IsRealGivens G₁)
      (sgn r₀ D c s : ℝ) (G₂ : Matrix (Fin 4) (Fin 4) ℝ) (hG₂ : IsSpatialOrth G₂),
      (sgn = 1 ∨ sgn = -1) ∧ 0 < r₀ ∧ 0 < D ∧ 1 ≤ c ∧ c ^ 2 - s ^ 2 = 1 ∧
      let hP := Geometry.PolarDecomposition.is_real_givens_proper (G₂ * G₁)
        (RealGivens.IsRealGivens.mul hG₂.1 hG₁)
      let u₄ := (realLorentzC (G₂ * G₁) hP.1 hP.2.1) • u_seq k
      (∑ j, w j • dVecC u₄ j) = (realLorentzC G₂ (Geometry.PolarDecomposition.is_real_givens_proper
        G₂ hG₂.1).1 (Geometry.PolarDecomposition.is_real_givens_proper G₂ hG₂.1).2.1).val.val *ᵥ
        ![((sgn * D : ℝ) : ℂ) - Complex.I * ((c * r₀ : ℝ) : ℂ),
          -Complex.I * ((s * r₀ : ℝ) : ℂ), 0, 0] ∧
      (dVecC u₄ j₀ 2).re = 0 ∧ (dVecC u₄ j₀ 3).re = 0 ∧ 0 ≤ sgn * (dVecC u₄ j₀ 1).re ∧
      (dVecC u₄ j₁ 3).re = 0 ∧ 0 ≤ sgn * (dVecC u₄ j₁ 2).re := fun k => by
    have hre_k : 0 < (complexMinkowskiSq (∑ j, w j • dVecC (u_seq k) j)).re := by
      have heq : ∑ j, w j • dVecC (u_seq k) j = (M_seq k)⁻¹.val.val *ᵥ W_seq k := by
        have h1 : (M_seq k).val.val *ᵥ (∑ j, w j • dVecC (u_seq k) j) = W_seq k := by
          rw [Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mulVec_real_smul, ← dVecC_smul, hMz k]
        calc ∑ j, w j • dVecC (u_seq k) j
            = ((M_seq k)⁻¹.val.val * (M_seq k).val.val) *ᵥ (∑ j, w j • dVecC (u_seq k) j) := by
              have hminv : (M_seq k)⁻¹.val.val * (M_seq k).val.val = 1 := by
                exact_mod_cast Units.inv_mul (M_seq k).val
              rw [hminv, Matrix.one_mulVec]
          _ = (M_seq k)⁻¹.val.val *ᵥ W_seq k := by rw [← Matrix.mulVec_mulVec, h1]
      rw [heq]
      change 0 < (complexMinkowskiBilin _ _).re
      rw [complexMinkowskiBilin_mulVec_eq _ (M_seq k)⁻¹.property.1]
      exact lt_trans (by positivity) (hW_re k)
    obtain ⟨G₁, hG₁, sgn, r₀, D, c, s, hsgn, hr₀, hD, hc, hcs, hU₁⟩ :=
      forward_tube_align_step1 (hu_ft k) hw_pos hw_sum hre_k
    have hP₁ := Geometry.PolarDecomposition.is_real_givens_proper G₁ hG₁
    let u₁ := (realLorentzC G₁ hP₁.1 hP₁.2.1) • u_seq k
    obtain ⟨G₂, hG₂, halign⟩ := forward_tube_align_step2 u₁ j₀ j₁ sgn hsgn
    refine ⟨G₁, hG₁, sgn, r₀, D, c, s, G₂, hG₂, hsgn, hr₀, hD, hc, hcs, ?_⟩
    dsimp only
    have hP₂ := Geometry.PolarDecomposition.is_real_givens_proper G₂ hG₂.1
    have hP₁₂ := Geometry.PolarDecomposition.is_real_givens_proper (G₂ * G₁)
      (RealGivens.IsRealGivens.mul hG₂.1 hG₁)
    have hmul_C : realLorentzC (G₂ * G₁) hP₁₂.1 hP₁₂.2.1 =
        realLorentzC G₂ hP₂.1 hP₂.2.1 * realLorentzC G₁ hP₁.1 hP₁.2.1 := by
      apply Subtype.ext; apply Units.ext
      change (G₂ * G₁).map Complex.ofReal = G₂.map Complex.ofReal * G₁.map Complex.ofReal
      ext μ ν
      simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_four, Complex.ofReal_mul,
        Complex.ofReal_add]
    have hu₄_eq : (realLorentzC (G₂ * G₁) hP₁₂.1 hP₁₂.2.1) • u_seq k =
        (realLorentzC G₂ hP₂.1 hP₂.2.1) • u₁ := by
      rw [hmul_C]
      funext i
      change ((realLorentzC G₂ hP₂.1 hP₂.2.1).val.val *
        (realLorentzC G₁ hP₁.1 hP₁.2.1).val.val) *ᵥ u_seq k i =
        (realLorentzC G₂ hP₂.1 hP₂.2.1).val.val *ᵥ
          ((realLorentzC G₁ hP₁.1 hP₁.2.1).val.val *ᵥ u_seq k i)
      exact (Matrix.mulVec_mulVec _ _ _).symm
    rw [hu₄_eq]
    refine ⟨?_, halign⟩
    have hsum : ∑ j, w j • dVecC ((realLorentzC G₂ hP₂.1 hP₂.2.1) • u₁) j =
        (realLorentzC G₂ hP₂.1 hP₂.2.1).val.val *ᵥ (∑ j, w j • dVecC u₁ j) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_real_smul, dVecC_smul]
    rw [hsum]
    change (realLorentzC G₂ hP₂.1 hP₂.2.1).val.val *ᵥ (∑ j, w j • dVecC u₁ j) = _
    rw [hU₁]
  choose G₁_seq hG₁_seq sgn_seq r₀_seq D_seq c_seq s_seq G₂_seq hG₂_seq hstep_props using hstep
  let G_seq : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun k => G₂_seq k * G₁_seq k
  have hG_seq : ∀ k, RealGivens.IsRealGivens (G_seq k) := fun k =>
    RealGivens.IsRealGivens.mul (hG₂_seq k).1 (hG₁_seq k)
  let G_seqC : ℕ → SpecialSpecialComplexLorentzGroup := fun k =>
    let hP := Geometry.PolarDecomposition.is_real_givens_proper (G_seq k) (hG_seq k)
    realLorentzC (G_seq k) hP.1 hP.2.1
  let u4_seq : ℕ → Fin n → Fin 4 → ℂ := fun k => G_seqC k • u_seq k
  let M4_seq : ℕ → SpecialSpecialComplexLorentzGroup := fun k => M_seq k * (G_seqC k)⁻¹
  have hlor_sgn_ref : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ((s • G_ref)ᵀ * minkowskiMetricReal * (s • G_ref) = minkowskiMetricReal ∧
        (s • G_ref).det = 1) := fun s hs => by
    have hsq : s ^ 2 = 1 := by rcases hs with h | h <;> simp [h]
    refine ⟨?_, ?_⟩
    · simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG_ref_lor]
      have hss : s * s = 1 := by linarith only [hsq, show s * s = s ^ 2 by ring]
      rw [hss, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, hG_ref_det, mul_one]
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hsq, one_pow]
  let L_seq : ℕ → SpecialSpecialComplexLorentzGroup := fun k =>
    let hls := hlor_sgn_ref (sgn_seq k * sgn_ref) (by
      rcases (hstep_props k).1 with h1 | h1 <;> rcases hsgn_ref with h2 | h2 <;> simp [h1, h2])
    realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hls.1 hls.2 * M4_seq k
  have hu4_ft : ∀ k, u4_seq k ∈ forward_tube_n n := fun k =>
    forward_tube_real_givens_mem (hG_seq k) (hu_ft k)
  have hM4z : ∀ k, M4_seq k • u4_seq k = z_seq k := fun k => by
    funext i
    dsimp [M4_seq, u4_seq]
    change ((M_seq k).val.val * (G_seqC k)⁻¹.val.val) *ᵥ ((G_seqC k).val.val *ᵥ u_seq k i) =
      z_seq k i
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hinv : (G_seqC k)⁻¹.val.val * (G_seqC k).val.val = 1 := by
      exact_mod_cast Units.inv_mul (G_seqC k).val
    rw [hinv, Matrix.mul_one]
    exact congr_fun (hMz k) i
  let U4_seq : ℕ → Fin 4 → ℂ := fun k => ∑ j, w j • dVecC (u4_seq k) j
  have hU4_re : ∀ k, (fun μ => (U4_seq k μ).re) = ![sgn_seq k * D_seq k, 0, 0, 0] := fun k => by
    have h1 := (hstep_props k).2.2.2.2.2.1
    change U4_seq k = _ at h1
    rw [h1, realLorentzC_mulVec_re_im]
    have hvec : (fun ν => ((![((sgn_seq k * D_seq k : ℝ) : ℂ) -
        Complex.I * ((c_seq k * r₀_seq k : ℝ) : ℂ),
        -Complex.I * ((s_seq k * r₀_seq k : ℝ) : ℂ), 0, 0] ν)).re) =
        ![sgn_seq k * D_seq k, 0, 0, 0] := by
      ext μ; fin_cases μ <;> simp
    ext μ
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [hvec, isSpatialOrth_mulVec_e0 (hG₂_seq k)]
  have hU4_im_bound : ∀ k μ, |(U4_seq k μ).im| ≤
      Real.sqrt ((c_seq k * r₀_seq k) ^ 2 + (s_seq k * r₀_seq k) ^ 2) := fun k μ => by
    have h1 := (hstep_props k).2.2.2.2.2.1
    change U4_seq k = _ at h1
    have hvec : (fun ν => ((![((sgn_seq k * D_seq k : ℝ) : ℂ) -
        Complex.I * ((c_seq k * r₀_seq k : ℝ) : ℂ),
        -Complex.I * ((s_seq k * r₀_seq k : ℝ) : ℂ), 0, 0] ν)).im) =
        ![-(c_seq k * r₀_seq k), -(s_seq k * r₀_seq k), 0, 0] := by
      ext ν; fin_cases ν <;> simp
    have him_eq : (U4_seq k μ).im = (G₂_seq k *ᵥ
        ![-(c_seq k * r₀_seq k), -(s_seq k * r₀_seq k), 0, 0]) μ := by
      rw [h1, realLorentzC_mulVec_re_im]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      rw [hvec]
    have hbd := isSpatialOrth_mulVec_bound (hG₂_seq k)
      ![-(c_seq k * r₀_seq k), -(s_seq k * r₀_seq k), 0, 0] μ
    rw [him_eq]
    calc |(G₂_seq k *ᵥ ![-(c_seq k * r₀_seq k), -(s_seq k * r₀_seq k), 0, 0]) μ|
        ≤ Real.sqrt ((-(c_seq k * r₀_seq k)) ^ 2 + (-(s_seq k * r₀_seq k)) ^ 2 + 0 ^ 2 + 0 ^ 2) :=
          hbd
      _ = Real.sqrt ((c_seq k * r₀_seq k) ^ 2 + (s_seq k * r₀_seq k) ^ 2) := by
          congr 1; ring
  have hU4_sq : ∀ k, complexMinkowskiSq (U4_seq k) = complexMinkowskiSq (W_seq k) := fun k => by
    have hW : W_seq k = (M4_seq k).val.val *ᵥ U4_seq k := by
      dsimp [W_seq, U4_seq]; rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_real_smul, ← dVecC_smul, hM4z k]
    change complexMinkowskiBilin (U4_seq k) (U4_seq k) = complexMinkowskiBilin (W_seq k) (W_seq k)
    rw [hW, complexMinkowskiBilin_mulVec_eq _ (M4_seq k).property.1]
  have hU4_sq_val : ∀ k, (complexMinkowskiSq (U4_seq k)).re = D_seq k ^ 2 - r₀_seq k ^ 2 ∧
      (complexMinkowskiSq (U4_seq k)).im =
        -2 * sgn_seq k * D_seq k * (c_seq k * r₀_seq k) := fun k => by
    have h1 := (hstep_props k).2.2.2.2.2.1
    change U4_seq k = _ at h1
    have hG₂_lor := (Geometry.PolarDecomposition.is_real_givens_proper
      (G₂_seq k) (hG₂_seq k).1).1
    have hG₂_det := (Geometry.PolarDecomposition.is_real_givens_proper
      (G₂_seq k) (hG₂_seq k).1).2.1
    have hsq_in : complexMinkowskiSq (U4_seq k) = complexMinkowskiSq
        ![((sgn_seq k * D_seq k : ℝ) : ℂ) - Complex.I * ((c_seq k * r₀_seq k : ℝ) : ℂ),
          -Complex.I * ((s_seq k * r₀_seq k : ℝ) : ℂ), 0, 0] := by
      rw [h1, complexMinkowskiSq, complexMinkowskiBilin_mulVec_eq _
        (realLorentzC (G₂_seq k) hG₂_lor hG₂_det).property.1]
      rfl
    have hcs : c_seq k ^ 2 - s_seq k ^ 2 = 1 := (hstep_props k).2.2.2.2.1
    have hsgn2 : sgn_seq k ^ 2 = 1 := by rcases (hstep_props k).1 with h | h <;> simp [h]
    constructor
    · rw [hsq_in, complexMinkowskiSq, (complexMinkowskiBilin_re_im _ _).1]
      simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      calc _ = D_seq k ^ 2 * sgn_seq k ^ 2 - (c_seq k ^ 2 - s_seq k ^ 2) * r₀_seq k ^ 2 := by ring
        _ = D_seq k ^ 2 - r₀_seq k ^ 2 := by rw [hsgn2, hcs]; ring
    · rw [hsq_in, complexMinkowskiSq, (complexMinkowskiBilin_re_im _ _).2]
      simp only [minkowskiInner_explicit, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hcr₀_lim : Tendsto (fun k => c_seq k * r₀_seq k) atTop (𝓝 0) := by
    have hW_im : Tendsto (fun k => (complexMinkowskiSq (W_seq k)).im) atTop (𝓝 0) := by
      have hcont : Continuous (fun v : Fin 4 → ℂ => (complexMinkowskiSq v).im) :=
        Complex.continuous_im.comp continuous_complexMinkowskiSq
      have hlim0 : (complexMinkowskiSq (fun μ => (W₀ μ : ℂ))).im = 0 := by
        rw [complexMinkowskiSq_coeReal]; simp
      rw [← hlim0]
      exact hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hW_lim)
    have hD_lb : ∀ k, m₀ / Real.sqrt 2 < D_seq k := fun k => by
      have h1 : m₀ ^ 2 / 2 < D_seq k ^ 2 - r₀_seq k ^ 2 := by
        rw [← (hU4_sq_val k).1, hU4_sq k]; exact hW_re k
      have h2 : (m₀ / Real.sqrt 2) ^ 2 < D_seq k ^ 2 := by
        calc (m₀ / Real.sqrt 2) ^ 2 = m₀ ^ 2 / 2 := by
              rw [div_pow, Real.sq_sqrt (by norm_num)]
          _ < D_seq k ^ 2 - r₀_seq k ^ 2 := h1
          _ ≤ D_seq k ^ 2 := sub_le_self _ (sq_nonneg _)
      have hD_pos := (hstep_props k).2.2.1
      nlinarith only [h2, hD_pos, div_pos hm₀_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    refine squeeze_zero
      (g := fun k => |(complexMinkowskiSq (W_seq k)).im| / (2 * (m₀ / Real.sqrt 2)))
      (fun k => mul_nonneg (by linarith only [(hstep_props k).2.2.2.1])
        (hstep_props k).2.1.le) (fun k => ?_) ?_
    · have him_eq : |(complexMinkowskiSq (W_seq k)).im| =
          2 * D_seq k * (c_seq k * r₀_seq k) := by
        rw [← hU4_sq k, (hU4_sq_val k).2]
        have hsgn_abs : |sgn_seq k| = 1 := by
          rcases (hstep_props k).1 with h | h <;> simp [h]
        have hD_pos := (hstep_props k).2.2.1
        have hcr_nn : 0 ≤ c_seq k * r₀_seq k :=
          mul_nonneg (by linarith only [(hstep_props k).2.2.2.1]) (hstep_props k).2.1.le
        rw [show -2 * sgn_seq k * D_seq k * (c_seq k * r₀_seq k) =
            -(2 * sgn_seq k * D_seq k * (c_seq k * r₀_seq k)) by ring,
          abs_neg, abs_mul, abs_mul, abs_mul, hsgn_abs, abs_of_pos two_pos,
          abs_of_pos hD_pos, abs_of_nonneg hcr_nn]
        ring
      have h2m : 0 < 2 * (m₀ / Real.sqrt 2) :=
        mul_pos two_pos (div_pos hm₀_pos (Real.sqrt_pos.mpr (by norm_num)))
      have hle : 2 * (m₀ / Real.sqrt 2) * (c_seq k * r₀_seq k) ≤
          |(complexMinkowskiSq (W_seq k)).im| := by
        rw [him_eq]
        have hcr_nn : 0 ≤ c_seq k * r₀_seq k :=
          mul_nonneg (by linarith only [(hstep_props k).2.2.2.1]) (hstep_props k).2.1.le
        nlinarith only [hD_lb k, hcr_nn]
      exact (le_div_iff₀' h2m).mpr hle
    · simpa using hW_im.abs.div_const (2 * (m₀ / Real.sqrt 2))
  have hr₀_lim : Tendsto r₀_seq atTop (𝓝 0) :=
    squeeze_zero (fun k => (hstep_props k).2.1.le)
      (fun k => le_mul_of_one_le_left (hstep_props k).2.1.le (hstep_props k).2.2.2.1) hcr₀_lim
  have hsr₀_lim : Tendsto (fun k => s_seq k * r₀_seq k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => ?_) hcr₀_lim)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hstep_props k).2.1]
    have hs_le : |s_seq k| ≤ c_seq k := by
      have hcs : s_seq k ^ 2 ≤ c_seq k ^ 2 := by linarith only [(hstep_props k).2.2.2.2]
      have h1 : |s_seq k| ^ 2 ≤ c_seq k ^ 2 := by rwa [sq_abs]
      have hc_nn : 0 ≤ c_seq k := by linarith only [(hstep_props k).2.2.2.1]
      nlinarith only [h1, hc_nn, abs_nonneg (s_seq k)]
    exact mul_le_mul_of_nonneg_right hs_le (hstep_props k).2.1.le
  have hD_lim : Tendsto D_seq atTop (𝓝 m₀) := by
    have hW_re_lim : Tendsto (fun k => (complexMinkowskiSq (W_seq k)).re) atTop (𝓝 (m₀ ^ 2)) := by
      have hcont : Continuous (fun v : Fin 4 → ℂ => (complexMinkowskiSq v).re) :=
        Complex.continuous_re.comp continuous_complexMinkowskiSq
      have hlim_sq : (complexMinkowskiSq (fun μ => (W₀ μ : ℂ))).re = m₀ ^ 2 := by
        rw [complexMinkowskiSq_coeReal, hW₀_sq]; norm_cast
      rw [← hlim_sq]
      exact hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hW_lim)
    have hD2_lim : Tendsto (fun k => D_seq k ^ 2) atTop (𝓝 (m₀ ^ 2)) := by
      have heq : (fun k => D_seq k ^ 2) =
          fun k => (complexMinkowskiSq (W_seq k)).re + r₀_seq k ^ 2 := by
        ext k; rw [← hU4_sq k, (hU4_sq_val k).1]; ring
      rw [heq]
      simpa using hW_re_lim.add (hr₀_lim.pow 2)
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hD2_lim).congr fun k =>
      Real.sqrt_sq (hstep_props k).2.2.1.le
    simpa [Real.sqrt_sq hm₀_pos.le] using hsqrt
  have hU4_im_lim : ∀ μ : Fin 4, Tendsto (fun k => (U4_seq k μ).im) atTop (𝓝 0) := fun μ => by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun k => Real.sqrt ((c_seq k * r₀_seq k) ^ 2 + (s_seq k * r₀_seq k) ^ 2))
      (fun k => by rw [Real.norm_eq_abs]; exact hU4_im_bound k μ) ?_)
    have hsq : Tendsto (fun k => Real.sqrt ((c_seq k * r₀_seq k) ^ 2 + (s_seq k * r₀_seq k) ^ 2))
        atTop (𝓝 (Real.sqrt (0 ^ 2 + 0 ^ 2))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp ((hcr₀_lim.pow 2).add (hsr₀_lim.pow 2))
    simpa using hsq
  have him_dVec_lim : ∀ j μ, Tendsto (fun k => (dVecC (u4_seq k) j μ).im) atTop (𝓝 0) := by
    intro j μ
    have h0_lim : Tendsto (fun k => -(dVecC (u4_seq k) j 0).im) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k => -(U4_seq k 0).im / w j)
        (fun k => (forward_tube_dVecC_flc (hu4_ft k) j).1.le) (fun k => ?_) ?_
      · have hle : w j * -(dVecC (u4_seq k) j 0).im ≤ -(U4_seq k 0).im := by
          have hsum_im : -(U4_seq k 0).im = ∑ l, w l * -(dVecC (u4_seq k) l 0).im := by
            dsimp [U4_seq]
            simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Complex.im_sum,
              Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hsum_im]
          exact Finset.single_le_sum (fun l _ => mul_nonneg (hw_pos l).le
            (forward_tube_dVecC_flc (hu4_ft k) l).1.le) (Finset.mem_univ j)
        exact (le_div_iff₀' (hw_pos j)).mpr hle
      · simpa using (hU4_im_lim 0).neg.div_const (w j)
    have hnorm_lim : Tendsto (fun k => |(dVecC (u4_seq k) j μ).im|) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) h0_lim
      simpa using flc_spatial_abs_le (forward_tube_dVecC_flc (hu4_ft k) j) μ
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm_lim)
  refine ⟨sgn_seq, D_seq, u4_seq, M4_seq, L_seq, fun k => (hstep_props k).1,
    fun k => (hstep_props k).2.2.1, hu4_ft, hM4z, fun k => ?_, hU4_re, fun k => ?_,
    hD_lim, hU4_im_lim, him_dVec_lim⟩
  · have hls := hlor_sgn_ref (sgn_seq k * sgn_ref) (by
      rcases (hstep_props k).1 with h1 | h1 <;> rcases hsgn_ref with h2 | h2 <;> simp [h1, h2])
    exact ⟨hls.1, hls.2, rfl⟩
  · exact (hstep_props k).2.2.2.2.2.2

lemma complexMinkowskiBilin_explicit (u v : Fin 4 → ℂ) :
    complexMinkowskiBilin u v = u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3 := by
  simp [complexMinkowskiBilin, minkowskiMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

lemma bdd_of_tendsto {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
    ∃ C > (0 : ℝ), ∀ k, |f k| ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
  let S := Finset.image (fun k => |f k|) (Finset.range (N + 1))
  have hS_ne : S.Nonempty := ⟨|f 0|, Finset.mem_image_of_mem _ (by simp)⟩
  refine ⟨max (|a| + 1) (S.max' hS_ne + 1), by positivity, fun k => ?_⟩
  by_cases hk : N ≤ k
  · have := hN k hk
    rw [Real.dist_eq] at this
    exact (by linarith only [this, abs_sub_abs_le_abs_sub (f k) a] : |f k| ≤ |a| + 1).trans
      (le_max_left _ _)
  · have hmem := Finset.mem_image_of_mem (fun k => |f k|)
      (Finset.mem_range.mpr (by omega : k < N + 1))
    exact ((Finset.le_max' S _ hmem).trans (by linarith only)).trans (le_max_right _ _)

lemma continuous_minkowskiInner :
    Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => minkowskiInner p.1 p.2) := by
  simp only [minkowskiInner_explicit]
  exact (((continuous_apply 0).comp continuous_fst).mul
      ((continuous_apply 0).comp continuous_snd)).sub
    (((continuous_apply 1).comp continuous_fst).mul
      ((continuous_apply 1).comp continuous_snd)) |>.sub
    (((continuous_apply 2).comp continuous_fst).mul
      ((continuous_apply 2).comp continuous_snd)) |>.sub
    (((continuous_apply 3).comp continuous_fst).mul
      ((continuous_apply 3).comp continuous_snd))

lemma branch_conn_type1_V_im {n : ℕ} {w : Fin (n - 1) → ℝ}
    {sgn_seq D_seq : ℕ → ℝ} {u4_seq : ℕ → Fin n → Fin 4 → ℂ}
    (hsgn_seq : ∀ k, sgn_seq k = 1 ∨ sgn_seq k = -1)
    (hU4_re : ∀ k, (fun μ => ((∑ j, w j • dVecC (u4_seq k) j) μ).re) =
      ![sgn_seq k * D_seq k, 0, 0, 0])
    (hU4_im_lim : ∀ μ : Fin 4,
      Tendsto (fun k => ((∑ j, w j • dVecC (u4_seq k) j) μ).im) atTop (𝓝 0))
    (him_dVec_lim : ∀ j μ, Tendsto (fun k => (dVecC (u4_seq k) j μ).im) atTop (𝓝 0)) :
    (∀ j μ, Tendsto (fun k => ((sgn_seq k • dVecC (u4_seq k) j) μ).im) atTop (𝓝 0)) ∧
    (∀ μ, Tendsto (fun k => ((sgn_seq k • (∑ j, w j • dVecC (u4_seq k) j)) μ).im)
      atTop (𝓝 0)) ∧
    (∀ k, (fun μ => ((sgn_seq k • (∑ j, w j • dVecC (u4_seq k) j)) μ).re) =
      ![D_seq k, 0, 0, 0]) := by
  have hsgn2 : ∀ k, sgn_seq k * sgn_seq k = 1 := fun k => by
    rcases hsgn_seq k with h | h <;> simp [h]
  refine ⟨fun j μ => ?_, fun μ => ?_, fun k => ?_⟩
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun k => |(dVecC (u4_seq k) j μ).im|) (fun k => ?_) ?_)
    · rw [Real.norm_eq_abs]
      have him : ((sgn_seq k • dVecC (u4_seq k) j) μ).im =
          sgn_seq k * (dVecC (u4_seq k) j μ).im := by
        simp [Pi.smul_apply, Complex.real_smul]
      have hsgn_abs : |sgn_seq k| = 1 := by rcases hsgn_seq k with h | h <;> simp [h]
      rw [him, abs_mul, hsgn_abs, one_mul]
    · simpa using (him_dVec_lim j μ).abs
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun k => |((∑ j, w j • dVecC (u4_seq k) j) μ).im|) (fun k => ?_) ?_)
    · rw [Real.norm_eq_abs]
      have him : ((sgn_seq k • (∑ j, w j • dVecC (u4_seq k) j)) μ).im =
          sgn_seq k * ((∑ j, w j • dVecC (u4_seq k) j) μ).im := by
        simp [Pi.smul_apply, Complex.real_smul]
      have hsgn_abs : |sgn_seq k| = 1 := by rcases hsgn_seq k with h | h <;> simp [h]
      rw [him, abs_mul, hsgn_abs, one_mul]
    · simpa using (hU4_im_lim μ).abs
  · ext μ
    have hre_k : ((sgn_seq k • (∑ j, w j • dVecC (u4_seq k) j)) μ).re =
        sgn_seq k * ((∑ j, w j • dVecC (u4_seq k) j) μ).re := by
      simp [Pi.smul_apply, Complex.real_smul]
    have hU := congr_fun (hU4_re k) μ
    rw [hre_k, hU]
    fin_cases μ
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.isValue, cons_val_zero]
      rw [← mul_assoc, hsgn2 k, one_mul]
    · simp
    · simp
    · simp


end

end QFT
