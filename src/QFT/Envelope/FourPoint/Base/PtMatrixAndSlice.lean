import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import QFT.Envelope.FourPoint.Base.MixInvPatches

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma p53_mixInv4_open_nhd {G : Set (Fin 6 → ℂ)} (hG : IsOpen G)
    (W_base : Fin 6 → ℂ) (h_curve : ∀ s ∈ Set.Icc (0 : ℝ) (13 / 200), mixInv4 s W_base ∈ G) :
    ∃ r_raw : ℝ, 0 < r_raw ∧
      ∀ (r_s r t : ℝ) (W₀ : Fin 6 → ℂ),
        0 < r_s → r_s ≤ r_raw → r ≤ r_raw →
        t ∈ Set.Ioo (-r_s) (13 / 200 + r_s) →
        W₀ ∈ p53_coordBall W_base r →
        mixInv4 t W₀ ∈ G := by
  have hpre : IsOpen ((fun p : ℝ × (Fin 6 → ℂ) => mixInv4 p.1 p.2) ⁻¹' G) :=
    hG.preimage continuous_mixInv4_uncurry
  have hex_s : ∀ s : Set.Icc (0 : ℝ) (13 / 200),
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ (t : ℝ) (W₀ : Fin 6 → ℂ),
        dist t s.1 < 2 * ρ → W₀ ∈ p53_coordBall W_base ρ → mixInv4 t W₀ ∈ G := by
    intro ⟨s, hs⟩
    obtain ⟨U₁, V₁, hU₁, hV₁, hsU₁, hWV₁, hsub⟩ :=
      isOpen_prod_iff.mp hpre s W_base (h_curve s hs)
    obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hU₁ s hsU₁
    obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.isOpen_iff.mp hV₁ W_base hWV₁
    refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos),
      fun t W₀ ht hW₀ => ?_⟩
    have ht_ball : t ∈ Metric.ball s δ₁ := by
      have h1 : dist t s < 2 * (δ₁ / 2) :=
        lt_of_lt_of_le ht (by linarith [min_le_left (δ₁ / 2) (δ₂ / 2)])
      rw [Metric.mem_ball]; linarith
    have hW_ball : W₀ ∈ Metric.ball W_base δ₂ := by
      rw [Metric.mem_ball]
      refine (dist_pi_lt_iff hδ₂_pos).mpr fun j => ?_
      rw [Complex.dist_eq]
      exact (hW₀ j).trans_le ((min_le_right _ _).trans (by linarith))
    have h_pre : (t, W₀) ∈ (fun p : ℝ × (Fin 6 → ℂ) => mixInv4 p.1 p.2) ⁻¹' G :=
      hsub (Set.mk_mem_prod (hball₁ ht_ball) (hball₂ hW_ball))
    simpa only [Set.mem_preimage] using h_pre
  choose ρs hρs_pos hρs_ball using hex_s
  have hcov : Set.Icc (0 : ℝ) (13 / 200) ⊆
      ⋃ s : Set.Icc (0 : ℝ) (13 / 200), Metric.ball s.1 (ρs s) := fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hρs_pos ⟨s, hs⟩)⟩
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Set.Icc (0 : ℝ) (13 / 200) => Metric.ball s.1 (ρs s))
    (fun _ => Metric.isOpen_ball) hcov
  have hT_ne : T.Nonempty := by
    have hm := hT ⟨le_rfl, by norm_num⟩
    simp only [Set.mem_iUnion, exists_prop] at hm
    rcases hm with ⟨s, hsT, _⟩
    exact ⟨s, hsT⟩
  let r_raw : ℝ := T.inf' hT_ne ρs
  refine ⟨r_raw, (Finset.lt_inf'_iff hT_ne).mpr fun s _ => hρs_pos s,
    fun r_s r t W₀ hrs_pos hrs hr ht hW₀ => ?_⟩
  let s₀ : ℝ := min (max t 0) (13 / 200)
  have hs₀_Icc : s₀ ∈ Set.Icc (0 : ℝ) (13 / 200) :=
    ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
  have hdist_ts : dist t s₀ < r_s := by
    rw [Real.dist_eq, abs_lt]
    by_cases hneg : t ≤ 0
    · have hs₀' : s₀ = 0 := by dsimp [s₀]; rw [max_eq_right hneg, min_eq_left (by norm_num)]
      rw [hs₀', sub_zero]; constructor <;> linarith [ht.1]
    · by_cases hbig : 13 / 200 ≤ t
      · have hs₀' : s₀ = 13 / 200 := by
          dsimp [s₀]; rw [max_eq_left (by linarith), min_eq_right hbig]
        rw [hs₀']; constructor <;> linarith [ht.2]
      · have hs₀' : s₀ = t := by
          dsimp [s₀]; rw [max_eq_left (by linarith), min_eq_left (by linarith)]
        rw [hs₀', sub_self]; constructor <;> linarith [hrs_pos]
  have hm := hT hs₀_Icc
  simp only [Set.mem_iUnion, exists_prop] at hm
  rcases hm with ⟨q, hqT, hsq⟩
  have hr_le : r_raw ≤ ρs q := Finset.inf'_le ρs hqT
  have hdtq : dist t q.1 < 2 * ρs q := by
    have h1 : dist s₀ q.1 < ρs q := Metric.mem_ball.mp hsq
    have h2 : dist t s₀ < ρs q := hdist_ts.trans_le (hrs.trans hr_le)
    linarith [dist_triangle t s₀ q.1]
  have hW₀_q : W₀ ∈ p53_coordBall W_base (ρs q) := fun j =>
    (hW₀ j).trans_le (hr.trans hr_le)
  exact hρs_ball q t W₀ hdtq hW₀_q

private lemma p53_exists_flowTube_and_segNhd :
    ∃ (ε₀ ε δ α r_s r ρ_box : ℝ),
      0 < ε₀ ∧ 0 < ε ∧ ε < 1 / 4 ∧ 0 < δ ∧
      psiMap4 ε '' TubeDomain (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1) ⊆
        invariantPermutedTube4 ∧
      -(Real.pi / 2) < α ∧ α < 0 ∧ |α| < ε₀ ∧
      0 < r_s ∧ r_s < 1 / 4 ∧ 0 < r ∧ 0 < ρ_box ∧
      (let U : Set (Fin 6 → ℂ) := ⋃ s ∈ Set.Ioo (-r_s) (13 / 200 + r_s),
          mixInv4 s '' p53_coordBall (w5Phase4 α) r
       IsOpen U ∧ IsConnected U ∧ w5Phase4 α ∈ U ∧
       mixInv4 (13 / 200) (w5Phase4 α) ∈ U ∧
       U ⊆ p53_O10 ∧ U ⊆ invariantCutDomain4 ∧ U ⊆ p53_Uphi ε ∧
       U ⊆ phiInv4 ε ⁻¹'
         TubeDomain (convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)) ∧
       mixInv4 (13 / 200) '' p53_coordBall (w5Phase4 α) r ⊆ invariantExtendedTubeBranch4 6 ∧
       p53_segNhd α ρ_box ⊆
         TubeDomain (convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)) ∩
           psiMap4 ε ⁻¹' invariantPermutedTube4) := by
  obtain ⟨ε₀, ε, δ, hε₀_pos, _, hε_pos, hε_lt, hδ_pos, _, hsub_tube⟩ :=
    p53_exists_psiMap4_tube_params
  obtain ⟨α_small, hαs_pos, hαs_lt, hαs_seg⟩ := p53_exists_alpha_small
  let α : ℝ := -(min (min ε₀ α_small) (Real.pi / 4)) / 2
  have hmin_pos : 0 < min (min ε₀ α_small) (Real.pi / 4) :=
    lt_min (lt_min hε₀_pos hαs_pos) (div_pos Real.pi_pos (by norm_num))
  have hα_neg : α < 0 := by dsimp [α]; linarith
  have hα_gt : -(Real.pi / 2) < α := by
    have h1 : min (min ε₀ α_small) (Real.pi / 4) ≤ Real.pi / 4 := min_le_right _ _
    dsimp [α]; linarith [Real.pi_pos]
  have hα_abs : |α| = min (min ε₀ α_small) (Real.pi / 4) / 2 := by
    rw [abs_of_neg hα_neg]; dsimp [α]; ring
  have hα_eps : |α| < ε₀ := by
    have h1 : min (min ε₀ α_small) (Real.pi / 4) ≤ ε₀ := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hα_small : |α| < α_small := by
    have h1 : min (min ε₀ α_small) (Real.pi / 4) ≤ α_small :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith
  let C : Set (Fin 6 → ℝ) :=
    convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)
  have hC_open : IsOpen C :=
    ((p53_isOpen_box6 ε₀ 1 1 (9 / 5) δ 1).union
      (p53_isOpen_box6 ε₀ 1 1 δ (9 / 5) 1)).convexHull
  have hTC_open : IsOpen (TubeDomain C) := isOpen_TubeDomain hC_open
  let G_phi : Set (Fin 6 → ℂ) := p53_Uphi ε ∩ phiInv4 ε ⁻¹' TubeDomain C
  have hGphi_open : IsOpen G_phi := by
    rw [isOpen_iff_mem_nhds]
    intro W hW
    have hcont : ContinuousAt (phiInv4 ε) W :=
      ((p53_differentiableOn_phiInv4 ε W hW.1).differentiableAt
        ((p53_isOpen_Uphi ε).mem_nhds hW.1)).continuousAt
    exact Filter.inter_mem ((p53_isOpen_Uphi ε).mem_nhds hW.1)
      (hcont.preimage_mem_nhds (hTC_open.mem_nhds hW.2))
  let G_good : Set (Fin 6 → ℂ) := p53_O10 ∩ invariantCutDomain4 ∩ G_phi
  have hGgood_open : IsOpen G_good :=
    (p53_isOpen_O10.inter isOpen_invariantCutDomain4).inter hGphi_open
  have h_gamma_good : ∀ s ∈ Set.Icc (0 : ℝ) (13 / 200), mixInv4 s (w5Phase4 α) ∈ G_good := by
    intro s ⟨hs0, hs1⟩
    have hcurve := p53_curve_phiInv4 ε hδ_pos hα_gt hα_neg hα_eps hs0 hs1
    have hcut : mixInv4 s (w5Phase4 α) ∈ invariantCutDomain4 := by
      have hsub := p53_mixInv4_w5Phase4_ratio hs0 α
      have hq_pos : 0 < p53_q s := lt_of_lt_of_le zero_lt_one (p53_q_pos hs0)
      obtain ⟨ha4_lo, ha4_le_a3, _⟩ := p53_a3_a4_bounds hs0 hs1
      let Wc : Fin 6 → ℂ := mixInv4 s (w5Phase4 α)
      have hre_neg : ∀ k : Fin 6, Wc k ∉ nonnegRealRay := by
        have ha3_pos : 0 < p53_a3 s := by linarith
        have ha4_pos : 0 < p53_a4 s := by linarith
        have he_im_neg : (Complex.exp ((α : ℂ) * Complex.I)).im < 0 := by
          rw [Complex.exp_ofReal_mul_I_im]
          exact p53_sin_neg_of_neg_gt_neg_pi (by linarith [Real.pi_pos]) hα_neg
        have hpos_not : ∀ a : ℝ, 0 < a →
            -(a : ℂ) * Complex.exp ((α : ℂ) * Complex.I) ∉ nonnegRealRay := by
          intro a ha ⟨him, _⟩
          have him' : -(a * (Complex.exp ((α : ℂ) * Complex.I)).im) = 0 := by
            simpa [Complex.mul_im] using him
          have hmul_pos : 0 < a * -(Complex.exp ((α : ℂ) * Complex.I)).im :=
            mul_pos ha (neg_pos.mpr he_im_neg)
          linarith
        intro k
        dsimp [Wc]
        rw [hsub]
        rcases p53_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
        · simpa [Complex.real_smul, mul_assoc] using hpos_not (p53_q s) hq_pos
        · simpa [Complex.real_smul, mul_assoc] using hpos_not (p53_q s) hq_pos
        · simpa [Complex.real_smul, mul_assoc] using hpos_not (p53_q s) hq_pos
        · have heq : (p53_q s • (Complex.exp ((α : ℂ) * Complex.I) •
              ![(-1 : ℂ), -1, -1, -(p53_a3 s : ℂ), -(p53_a4 s : ℂ), -1])) 3 =
              -((p53_q s * p53_a3 s : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
            simp [Complex.real_smul]; ring
          rw [heq]; exact hpos_not (p53_q s * p53_a3 s) (mul_pos hq_pos ha3_pos)
        · have heq : (p53_q s • (Complex.exp ((α : ℂ) * Complex.I) •
              ![(-1 : ℂ), -1, -1, -(p53_a3 s : ℂ), -(p53_a4 s : ℂ), -1])) 4 =
              -((p53_q s * p53_a4 s : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
            simp [Complex.real_smul]; ring
          rw [heq]; exact hpos_not (p53_q s * p53_a4 s) (mul_pos hq_pos ha4_pos)
        · simpa [Complex.real_smul, mul_assoc] using hpos_not (p53_q s) hq_pos
      exact hre_neg
    exact ⟨⟨p53_mixInv4_w5Phase4_mem_O10 hs0 hα_gt hα_neg, hcut⟩, ⟨hcurve.1, hcurve.2.2⟩⟩
  obtain ⟨r_raw, hr_raw_pos, hr_raw_good⟩ :=
    p53_mixInv4_open_nhd hGgood_open (w5Phase4 α) h_gamma_good
  have h_end_mem : mixInv4 (13 / 200) (w5Phase4 α) ∈ invariantExtendedTubeBranch4 6 := by
    have hcurve := p53_curve_phiInv4 ε hδ_pos hα_gt hα_neg hα_eps (by norm_num) le_rfl
    have hpsi : psiMap4 ε (phiInv4 ε (mixInv4 (13 / 200) (w5Phase4 α))) =
        mixInv4 (13 / 200) (w5Phase4 α) :=
      p53_phiInv4_right_inv hε_pos.ne' hcurve.1
    have hseg_eq : phiInv4 ε (mixInv4 (13 / 200) (w5Phase4 α)) = p53_segPt α (p53_y4 (13 / 200)) :=
      hcurve.2.1
    rw [← hpsi, hseg_eq, p53_psiMap4_segPt_eq]
    have hq_pos : 0 < p53_q (13 / 200) := lt_of_lt_of_le zero_lt_one (p53_q_pos (by norm_num))
    have hy4_pos : 0 < p53_y4 (13 / 200) :=
      (p53_y3_y4_bounds (by norm_num : (0 : ℝ) ≤ 13 / 200) le_rfl).2.1
    have hbr6 := hαs_seg α (p53_y4 (13 / 200)) hα_small hy4_pos.le le_rfl
    change permInv4 (permChainFour 6) _ ∈ invariantExtendedTube4
    have hperm_smul : permInv4 (permChainFour 6)
        ((p53_q (13 / 200) : ℝ) •
          (Complex.exp ((α : ℂ) * Complex.I) • p53_crossSeg4 (p53_y4 (13 / 200)))) =
        (p53_q (13 / 200) : ℝ) • permInv4 (permChainFour 6)
          (Complex.exp ((α : ℂ) * Complex.I) • p53_crossSeg4 (p53_y4 (13 / 200))) := by
      ext k; simp [permInv4, Complex.real_smul]
    rw [hperm_smul]
    exact invariantExtendedTube4_pos_smul hq_pos hbr6
  have hO6 : IsOpen (invariantExtendedTubeBranch4 6) :=
    isOpen_invariantExtendedTube4.preimage (continuous_permInv4 (permChainFour 6))
  obtain ⟨r_end, hr_end_pos, hr_end_ball⟩ :=
    Metric.isOpen_iff.mp (hO6.preimage (p53_continuous_mixInv4 (13 / 200))) (w5Phase4 α) h_end_mem
  let r_s : ℝ := min r_raw (1 / 8)
  let r : ℝ := min r_raw r_end
  have hrs_pos : 0 < r_s := lt_min hr_raw_pos (by norm_num)
  have hrs_lt : r_s < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hr_pos : 0 < r := lt_min hr_raw_pos hr_end_pos
  have hGseg_open : IsOpen (TubeDomain C ∩ psiMap4 ε ⁻¹' invariantPermutedTube4) :=
    hTC_open.inter (isOpen_invariantPermutedTube4.preimage (differentiable_psiMap4 ε).continuous)
  have hseg_cont : Continuous (p53_segPt α) := by
    refine continuous_pi fun j => ?_
    rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_ofReal.mul continuous_const
    · exact continuous_const
  have hseg_sub : p53_segPt α '' Set.Icc 0 (p53_y4 (13 / 200)) ⊆
      TubeDomain C ∩ psiMap4 ε ⁻¹' invariantPermutedTube4 := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨p53_psiMap4_segPt_mem_tubeDomain hδ_pos hα_eps ht0 ht1, ?_⟩
    change psiMap4 ε (p53_segPt α t) ∈ invariantPermutedTube4
    rw [p53_psiMap4_segPt_eq]
    have hq_pos : 0 < p53_q (13 / 200) := lt_of_lt_of_le zero_lt_one (p53_q_pos (by norm_num))
    refine invariantPermutedTube4_pos_smul hq_pos ?_
    rw [invariantPermutedTube4_eq_union_twelve_branches]
    exact Set.mem_iUnion.mpr ⟨6, hαs_seg α t hα_small ht0 ht1⟩
  obtain ⟨ρ_box, hρ_box_pos, hball_seg⟩ :=
    p53_compact_coord_ball (isCompact_Icc.image hseg_cont) hGseg_open hseg_sub
  refine ⟨ε₀, ε, δ, α, r_s, r, ρ_box, hε₀_pos, hε_pos, hε_lt, hδ_pos, hsub_tube,
    hα_gt, hα_neg, hα_eps, hrs_pos, hrs_lt, hr_pos, hρ_box_pos, ?_⟩
  let U : Set (Fin 6 → ℂ) := ⋃ s ∈ Set.Ioo (-r_s) (13 / 200 + r_s),
    mixInv4 s '' p53_coordBall (w5Phase4 α) r
  have hU_open : IsOpen U := by
    refine isOpen_biUnion fun s hs => ?_
    have hne : 1 + 2 * s ≠ 0 := by linarith [hs.1]
    exact isOpenMap_mixInv4 hne _ (p53_isOpen_coordBall (w5Phase4 α) r)
  have hU_conn : IsConnected U := by
    have hU_img : U = (fun p : ℝ × (Fin 6 → ℂ) => mixInv4 p.1 p.2) ''
        (Set.Ioo (-r_s) (13 / 200 + r_s) ×ˢ p53_coordBall (w5Phase4 α) r) := by
      ext W
      simp [U, Set.mem_iUnion, Set.mem_image]
    rw [hU_img]
    have hIoo_conn : IsConnected (Set.Ioo (-r_s) (13 / 200 + r_s)) :=
      ⟨⟨0, by linarith, by linarith⟩, (convex_Ioo _ _).isPreconnected⟩
    have hV_conn : IsConnected (p53_coordBall (w5Phase4 α) r) :=
      ⟨⟨w5Phase4 α, p53_mem_coordBall_self hr_pos⟩,
       (p53_convex_coordBall (w5Phase4 α) r).isPreconnected⟩
    exact (hIoo_conn.prod hV_conn).image _ continuous_mixInv4_uncurry.continuousOn
  have hw0_U : w5Phase4 α ∈ U := by
    refine Set.mem_iUnion₂.mpr ⟨0, ⟨by linarith, by linarith⟩, w5Phase4 α,
      p53_mem_coordBall_self hr_pos, mixInv4_zero _⟩
  have hwend_U : mixInv4 (13 / 200) (w5Phase4 α) ∈ U :=
    Set.mem_iUnion₂.mpr ⟨13 / 200, ⟨by linarith, by linarith⟩, w5Phase4 α,
      p53_mem_coordBall_self hr_pos, rfl⟩
  have hU_good : U ⊆ G_good := by
    intro W hW
    simp only [U, Set.mem_iUnion, Set.mem_image, exists_prop] at hW
    rcases hW with ⟨t, ht, W₀, hW₀, rfl⟩
    exact hr_raw_good r_s r t W₀ hrs_pos (min_le_left _ _) (min_le_left _ _) ht hW₀
  have h_end_br6 : mixInv4 (13 / 200) '' p53_coordBall (w5Phase4 α) r ⊆
      invariantExtendedTubeBranch4 6 := by
    rintro _ ⟨W₀, hW₀, rfl⟩
    refine hr_end_ball (Metric.mem_ball.mpr ?_)
    exact (dist_pi_lt_iff hr_pos).mpr (fun j => by rw [Complex.dist_eq]; exact hW₀ j) |>.trans_le
      (min_le_right _ _)
  have hN_sub : p53_segNhd α ρ_box ⊆ TubeDomain C ∩ psiMap4 ε ⁻¹' invariantPermutedTube4 := by
    intro Z hZ
    have hd := p53_segNhd_dist_segPt hZ
    exact hball_seg (p53_segPt α (min (max (Z 4).im 0) (p53_y4 (13 / 200))))
      ⟨_, ⟨hd.1, hd.2.1⟩, rfl⟩ Z hd.2.2
  exact ⟨hU_open, hU_conn, hw0_U, hwend_U, fun W hW => (hU_good hW).1.1,
    fun W hW => (hU_good hW).1.2, fun W hW => (hU_good hW).2.1, fun W hW => (hU_good hW).2.2,
    h_end_br6, hN_sub⟩

private lemma p53_exists_omegaGen4_extension :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      ∃ W₀ ∈ Ω, W₀ ∈ threeSubtupleInv4 ∧ W₀ ∉ closure invariantPermutedTube4 := by
  obtain ⟨ε₀, ε, δ, α, r_s, r, ρ_box, hε₀_pos, hε_pos, hε_lt, hδ_pos, hsub_tube,
    hα_gt, hα_neg, hα_eps, hrs_pos, hrs_lt, hr_pos, hρ_box_pos,
    hU_open, hU_conn, hw0_U, hwend_U, hU_O10, hU_cut, hU_phi, hU_tube, h_end_br6, hN_sub⟩ :=
    p53_exists_flowTube_and_segNhd
  let U : Set (Fin 6 → ℂ) := ⋃ s ∈ Set.Ioo (-r_s) (13 / 200 + r_s),
    mixInv4 s '' p53_coordBall (w5Phase4 α) r
  let C : Set (Fin 6 → ℂ) :=
    TubeDomain (convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1))
  let Ω : Set (Fin 6 → ℂ) := invariantPermutedTube4 ∪ U
  have hU_inter_end : (invariantPermutedTube4 ∩ U).Nonempty := by
    refine ⟨mixInv4 (13 / 200) (w5Phase4 α), ?_, hwend_U⟩
    rw [invariantPermutedTube4_eq_union_twelve_branches]
    exact Set.mem_iUnion.mpr ⟨6, h_end_br6 ⟨w5Phase4 α, p53_mem_coordBall_self hr_pos, rfl⟩⟩
  have hΩ_open : IsOpen Ω := isOpen_invariantPermutedTube4.union hU_open
  have hΩ_conn : IsConnected Ω :=
    IsConnected.union hU_inter_end isConnected_invariantPermutedTube4 hU_conn
  have hΩ_cut : Ω ⊆ invariantCutDomain4 :=
    Set.union_subset invariantPermutedTube4_subset_invariantCutDomain4 hU_cut
  have hUP_pre : IsPreconnected (U ∩ invariantPermutedTube4) := by
    let P : Set (Fin 6 → ℂ) := U ∩ invariantPermutedTube4
    let C₀ : Set (Fin 6 → ℂ) := mixInv4 (13 / 200) '' p53_coordBall (w5Phase4 α) r
    have hC₀_sub_P : C₀ ⊆ P := by
      rintro _ ⟨W₀, hW₀, rfl⟩
      refine ⟨Set.mem_iUnion₂.mpr ⟨13 / 200, ⟨by linarith, by linarith⟩, W₀, hW₀, rfl⟩, ?_⟩
      rw [invariantPermutedTube4_eq_union_twelve_branches]
      exact Set.mem_iUnion.mpr ⟨6, h_end_br6 ⟨W₀, hW₀, rfl⟩⟩
    have hC₀_pre : IsPreconnected C₀ :=
      (p53_convex_coordBall (w5Phase4 α) r).isPreconnected.image _
        (p53_continuous_mixInv4 (13 / 200)).continuousOn
    have hw_end_C₀ : mixInv4 (13 / 200) (w5Phase4 α) ∈ C₀ :=
      ⟨w5Phase4 α, p53_mem_coordBall_self hr_pos, rfl⟩
    have h_path : ∀ W ∈ P, ∃ K : Set (Fin 6 → ℂ),
        W ∈ K ∧ K ⊆ P ∧ (K ∩ C₀).Nonempty ∧ IsPreconnected K := by
      rintro W ⟨hWU, hWP⟩
      have hWU' : W ∈ U := hWU
      simp only [U, Set.mem_iUnion, Set.mem_image, exists_prop] at hWU'
      rcases hWU' with ⟨s₀, hs₀_Ioo, W₀, hW₀_V, rfl⟩
      let K : Set (Fin 6 → ℂ) := (fun s : ℝ => mixInv4 s W₀) '' Set.uIcc s₀ (13 / 200)
      have hK_pre : IsPreconnected K :=
        isPreconnected_uIcc.image _ (p53_continuous_mixInv4_left W₀).continuousOn
      have hK_W : mixInv4 s₀ W₀ ∈ K := ⟨s₀, Set.left_mem_uIcc, rfl⟩
      have hK_C₀ : (K ∩ C₀).Nonempty :=
        ⟨mixInv4 (13 / 200) W₀, ⟨13 / 200, Set.right_mem_uIcc, rfl⟩, ⟨W₀, hW₀_V, rfl⟩⟩
      have hK_P : K ⊆ P := by
        rintro _ ⟨s, hs_u, rfl⟩
        have hs_Ioo : s ∈ Set.Ioo (-r_s) (13 / 200 + r_s) := by
          rcases Set.mem_uIcc.mp hs_u with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith [hs₀_Ioo.1], by linarith⟩
          · exact ⟨by linarith, by linarith [hs₀_Ioo.2]⟩
        have h_in_U : mixInv4 s W₀ ∈ U :=
          Set.mem_iUnion₂.mpr ⟨s, hs_Ioo, W₀, hW₀_V, rfl⟩
        refine ⟨h_in_U, ?_⟩
        by_cases hle : s₀ ≤ 13 / 200
        · have hs_ge : s₀ ≤ s := (Set.uIcc_of_le hle ▸ hs_u).1
          have h67 : mixInv4 s₀ W₀ ∈ invariantExtendedTubeBranch4 6 ∪
              invariantExtendedTubeBranch4 7 :=
            (p53_mem_invariantPermutedTube4_iff_of_mem_O10
              (hU_O10 (Set.mem_iUnion₂.mpr ⟨s₀, hs₀_Ioo, W₀, hW₀_V, rfl⟩))).mp hWP
          have hden : 1 + 2 * s₀ ≠ 0 := by linarith [hs₀_Ioo.1]
          have hden_pos : 0 < 1 + 2 * s₀ := by linarith [hs₀_Ioo.1]
          let τ : ℝ := (s - s₀) / (1 + 2 * s₀)
          have hτ_nn : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hs_ge) hden_pos.le
          have hcomp : mixInv4 τ (mixInv4 s₀ W₀) = mixInv4 s W₀ := by
            rw [mixInv4_comp]
            have hid : τ + s₀ + 2 * τ * s₀ = s := by
              calc τ + s₀ + 2 * τ * s₀ = ((s - s₀) / (1 + 2 * s₀)) * (1 + 2 * s₀) + s₀ := by
                    dsimp [τ]; ring
                _ = (s - s₀) + s₀ := by rw [div_mul_cancel₀ _ hden]
                _ = s := by ring
            rw [hid]
          dsimp only
          rw [← hcomp, invariantPermutedTube4_eq_union_twelve_branches]
          rcases h67 with h6 | h7
          · exact Set.mem_iUnion.mpr ⟨6, mixInv4_mapsTo_branch6 hτ_nn h6⟩
          · exact Set.mem_iUnion.mpr ⟨7, mixInv4_mapsTo_branch7 hτ_nn h7⟩
        · have hle' : 13 / 200 ≤ s₀ := le_of_not_ge hle
          have hs_ge : 13 / 200 ≤ s := (Set.uIcc_of_ge hle' ▸ hs_u).1
          have h6 : mixInv4 (13 / 200) W₀ ∈ invariantExtendedTubeBranch4 6 :=
            h_end_br6 ⟨W₀, hW₀_V, rfl⟩
          have hden : 1 + 2 * (13 / 200 : ℝ) ≠ 0 := by norm_num
          let τ : ℝ := (s - 13 / 200) / (1 + 2 * (13 / 200))
          have hτ_nn : 0 ≤ τ := div_nonneg (sub_nonneg.mpr hs_ge) (by norm_num)
          have hcomp : mixInv4 τ (mixInv4 (13 / 200) W₀) = mixInv4 s W₀ := by
            rw [mixInv4_comp]
            have hid : τ + 13 / 200 + 2 * τ * (13 / 200) = s := by
              calc τ + 13 / 200 + 2 * τ * (13 / 200)
                  = ((s - 13 / 200) / (1 + 2 * (13 / 200))) * (1 + 2 * (13 / 200)) + 13 / 200 := by
                    dsimp [τ]; ring
                _ = (s - 13 / 200) + 13 / 200 := by rw [div_mul_cancel₀ _ hden]
                _ = s := by ring
            rw [hid]
          dsimp only
          rw [← hcomp, invariantPermutedTube4_eq_union_twelve_branches]
          exact Set.mem_iUnion.mpr ⟨6, mixInv4_mapsTo_branch6 hτ_nn h6⟩
      exact ⟨K, hK_W, hK_P, hK_C₀, hK_pre⟩
    choose K hK_W hK_P hK_C₀ hK_pre using fun W : P => h_path W.1 W.2
    have hP_eq : P = ⋃ W : P, (C₀ ∪ K W) := by
      apply Set.Subset.antisymm
      · intro W hW
        exact Set.mem_iUnion.mpr ⟨⟨W, hW⟩, Or.inr (hK_W ⟨W, hW⟩)⟩
      · refine Set.iUnion_subset fun W => Set.union_subset hC₀_sub_P (hK_P W)
    change IsPreconnected P
    rw [hP_eq]
    refine isPreconnected_iUnion ?_ fun W =>
      hC₀_pre.union' (Set.inter_comm (K W) C₀ ▸ hK_C₀ W) (hK_pre W)
    exact ⟨mixInv4 (13 / 200) (w5Phase4 α), Set.mem_iInter.mpr fun W => Or.inl hw_end_C₀⟩
  refine ⟨Ω, ⟨hΩ_open, hΩ_conn, Set.subset_union_left, fun f hf => ?_⟩, hΩ_cut,
    w5Phase4 α, Or.inr hw0_U, w5Phase4_mem_threeSubtupleInv4 (by linarith [Real.pi_pos])
      (hα_neg.trans Real.pi_pos), w5Phase4_notMem_closure_invariantPermutedTube4 hα_gt hα_neg⟩
  obtain ⟨g, hg_diff, hg_eq⟩ := p53_bochner_convexHull_psiMap4 ε₀ ε δ hε₀_pos hδ_pos hsub_tube hf
  have hC_open : IsOpen C := isOpen_TubeDomain
    ((p53_isOpen_box6 ε₀ 1 1 (9 / 5) δ 1).union (p53_isOpen_box6 ε₀ 1 1 δ (9 / 5) 1)).convexHull
  have hN_diff : DifferentiableOn ℂ (fun Z => g Z - f (psiMap4 ε Z)) (p53_segNhd α ρ_box) := by
    refine hg_diff.mono (fun Z hZ => (hN_sub hZ).1) |>.sub ?_
    exact hf.comp (differentiable_psiMap4 ε).differentiableOn fun Z hZ => (hN_sub hZ).2
  let W_Z : Set (Fin 6 → ℂ) := p53_segNhd α ρ_box ∩
    TubeDomain (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)
  have hWZ_open : IsOpen W_Z := (p53_isOpen_segNhd α ρ_box).inter
    (isOpen_TubeDomain ((p53_isOpen_box6 ε₀ 1 1 (9 / 5) δ 1).union
      (p53_isOpen_box6 ε₀ 1 1 δ (9 / 5) 1)))
  have hWZ_ne : W_Z.Nonempty := by
    refine ⟨p53_segPt α 0, p53_segPt_mem_segNhd hρ_box_pos le_rfl
        (p53_y3_y4_bounds (by norm_num : (0 : ℝ) ≤ 13 / 200) le_rfl).2.1.le, ?_⟩
    left
    obtain ⟨hy3_pos, hy3_lt⟩ := (p53_y3_y4_bounds (by norm_num : (0 : ℝ) ≤ 13 / 200) le_rfl).1
    refine ⟨by simpa [p53_segPt] using hα_eps, by simp [p53_segPt], by simp [p53_segPt], ?_,
      by simp [p53_segPt, hδ_pos], by simp [p53_segPt]⟩
    change |((p53_segPt α 0 3).im)| < 9 / 5
    have him3 : (p53_segPt α 0 3).im = p53_y3 (13 / 200) := by
      simp [p53_segPt, Complex.mul_im]
    rw [him3, abs_of_pos hy3_pos]
    linarith
  have hN_eq : Set.EqOn g (f ∘ psiMap4 ε) (p53_segNhd α ρ_box) := by
    have hzero := differentiableOnC_eqOn_zero_of_isPreconnected
      (p53_isOpen_segNhd α ρ_box) (p53_convex_segNhd α ρ_box).isPreconnected hN_diff hWZ_open
      Set.inter_subset_left hWZ_ne (fun Z hZ => sub_eq_zero.mpr (hg_eq hZ.2))
    intro Z hZ
    exact sub_eq_zero.mp (hzero hZ)
  let W_nhd : Set (Fin 6 → ℂ) := (U ∩ invariantPermutedTube4) ∩ phiInv4 ε ⁻¹' p53_segNhd α ρ_box
  have hWnhd_open : IsOpen W_nhd := by
    rw [isOpen_iff_mem_nhds]
    intro W hW
    have hopen_UP : IsOpen (U ∩ invariantPermutedTube4) :=
      hU_open.inter isOpen_invariantPermutedTube4
    have hca : ContinuousAt (phiInv4 ε) W :=
      ((p53_differentiableOn_phiInv4 ε W (hU_phi hW.1.1)).differentiableAt
        ((p53_isOpen_Uphi ε).mem_nhds (hU_phi hW.1.1))).continuousAt
    exact Filter.inter_mem (hopen_UP.mem_nhds hW.1)
      (hca.preimage_mem_nhds ((p53_isOpen_segNhd α ρ_box).mem_nhds hW.2))
  have hWnhd_ne : W_nhd.Nonempty := by
    refine ⟨mixInv4 (13 / 200) (w5Phase4 α), ⟨hwend_U, ?_⟩, ?_⟩
    · rw [invariantPermutedTube4_eq_union_twelve_branches]
      exact Set.mem_iUnion.mpr ⟨6, h_end_br6 ⟨w5Phase4 α, p53_mem_coordBall_self hr_pos, rfl⟩⟩
    · have hcurve := p53_curve_phiInv4 ε hδ_pos hα_gt hα_neg hα_eps (by norm_num) le_rfl
      change phiInv4 ε (mixInv4 (13 / 200) (w5Phase4 α)) ∈ p53_segNhd α ρ_box
      rw [hcurve.2.1]
      exact p53_segPt_mem_segNhd hρ_box_pos
        (p53_y3_y4_bounds (by norm_num : (0 : ℝ) ≤ 13 / 200) le_rfl).2.1.le le_rfl
  have hUP_diff : DifferentiableOn ℂ (fun W => g (phiInv4 ε W) - f W)
      (U ∩ invariantPermutedTube4) := by
    have h1 : DifferentiableOn ℂ (fun W => g (phiInv4 ε W)) (U ∩ invariantPermutedTube4) :=
      hg_diff.comp (p53_differentiableOn_phiInv4 ε |>.mono fun W hW => hU_phi hW.1)
        (fun W hW => hU_tube hW.1)
    exact h1.sub (hf.mono Set.inter_subset_right)
  have hUP_eq : Set.EqOn (g ∘ phiInv4 ε) f (U ∩ invariantPermutedTube4) := by
    have hzero := differentiableOnC_eqOn_zero_of_isPreconnected
      (hU_open.inter isOpen_invariantPermutedTube4) hUP_pre hUP_diff hWnhd_open
      Set.inter_subset_left hWnhd_ne fun W hW => by
        change g (phiInv4 ε W) - f W = 0
        rw [hN_eq hW.2, Function.comp_apply, p53_phiInv4_right_inv hε_pos.ne' (hU_phi hW.1.1),
          sub_self]
    intro W hW
    exact sub_eq_zero.mp (hzero hW)
  classical
  let F : (Fin 6 → ℂ) → ℂ := fun W => if W ∈ invariantPermutedTube4 then f W else g (phiInv4 ε W)
  refine ⟨F, fun W hW => ?_, fun W hW => ?_⟩
  · rcases hW with hWp | hWU
    · have h_ev : F =ᶠ[𝓝 W] f :=
        Filter.eventually_of_mem (isOpen_invariantPermutedTube4.mem_nhds hWp) fun V hV =>
          ite_eq_left hV
      exact ((hf.differentiableAt (isOpen_invariantPermutedTube4.mem_nhds
        hWp)).congr_of_eventuallyEq h_ev).differentiableWithinAt
    · have h_ev : F =ᶠ[𝓝 W] (g ∘ phiInv4 ε) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hWU) fun V hVU => by
          by_cases hVp : V ∈ invariantPermutedTube4
          · simp only [F, ite_eq_left hVp]; exact (hUP_eq ⟨hVU, hVp⟩).symm
          · simp only [F, ite_eq_right hVp]; rfl
      have hdg : DifferentiableAt ℂ (g ∘ phiInv4 ε) W :=
        (hg_diff.differentiableAt (hC_open.mem_nhds (hU_tube hWU))).comp W
          ((p53_differentiableOn_phiInv4 ε W (hU_phi hWU)).differentiableAt
            ((p53_isOpen_Uphi ε).mem_nhds (hU_phi hWU)))
      exact (hdg.congr_of_eventuallyEq h_ev).differentiableWithinAt
  · simp [F, hW]

theorem exists_genuine_fourPoint_holomorphicExtension_invariantPermutedTube4 :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      IsAnalyticExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      ∃ W₀ ∈ Ω, W₀ ∈ threeSubtupleInv4 ∧ W₀ ∉ closure invariantPermutedTube4 := by
  obtain ⟨Ω, h_hol, h_cut, W₀, hW₀_Ω, hW₀_sub, hW₀_nc⟩ := p53_exists_omegaGen4_extension
  exact ⟨Ω, h_hol,
    (isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC
      isOpen_invariantPermutedTube4).mpr h_hol,
    h_cut, W₀, hW₀_Ω, hW₀_sub, hW₀_nc⟩

theorem not_isDomainOfHolomorphyC_invariantPermutedTube4 :
    ¬ IsDomainOfHolomorphyC invariantPermutedTube4 := by
  intro hd
  obtain ⟨Ω, h_hol, _, _, W₀, hW₀_Ω, _, hW₀_nc⟩ :=
    exists_genuine_fourPoint_holomorphicExtension_invariantPermutedTube4
  have hΩ_eq : Ω = invariantPermutedTube4 := hd.2.2 Ω h_hol
  rw [hΩ_eq] at hW₀_Ω
  exact hW₀_nc (subset_closure hW₀_Ω)

theorem exists_genuine_fourPoint_wightman_extension :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsOpen Ω ∧
      IsConnected Ω ∧
      invariantPermutedTube4 ⊆ Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      (∃ z₀ ∈ invariantMap4 ⁻¹' Ω, z₀ ∉ closure (permutedExtendedTube 4)) ∧
      ∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W), TubeCovariant trivialRep E → TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
              (permutedExtendedTube 4) := by
  obtain ⟨Ω, h_hol, _, h_cut, W₀, hW₀_Ω, _, hW₀_nc⟩ :=
    exists_genuine_fourPoint_holomorphicExtension_invariantPermutedTube4
  obtain ⟨z₀, hz₀⟩ := surjective_invariantMap4 W₀
  have hz₀_Ω : z₀ ∈ invariantMap4 ⁻¹' Ω := by
    change invariantMap4 z₀ ∈ Ω; rwa [hz₀]
  have hz₀_nc : z₀ ∉ closure (permutedExtendedTube 4) := by
    intro hclos
    have hO_open : IsOpen (invariantMap4 ⁻¹' (closure invariantPermutedTube4)ᶜ) :=
      isClosed_closure.isOpen_compl.preimage continuous_invariantMap4
    have hz₀_O : z₀ ∈ invariantMap4 ⁻¹' (closure invariantPermutedTube4)ᶜ := by
      change invariantMap4 z₀ ∉ closure invariantPermutedTube4; rwa [hz₀]
    obtain ⟨z, hz_O, hz_pet⟩ := (mem_closure_iff.mp hclos) _ hO_open hz₀_O
    exact hz_O (subset_closure ((mem_permutedExtendedTube_four_iff_invariantMap4 z).mp hz_pet))
  refine ⟨Ω, h_hol.1, h_hol.2.1, h_hol.2.2.1, h_cut, ⟨z₀, hz₀_Ω, hz₀_nc⟩, ?_⟩
  intro W η hη E h_cov h_tr hperm
  have hd := wightmanInvExt4_descent W hη E h_cov h_tr hperm
  obtain ⟨G, hG_diff, hG_eq⟩ := h_hol.2.2.2 (wightmanInvExt4 W η E) hd.1.differentiableOn
  exact (wightman_fourPoint_invariant_extension_iff W hη E h_cov h_tr hperm h_hol.1 h_hol.2.2.1
    h_cut).mp ⟨G, hG_diff, hG_eq⟩

theorem phase5_3_fourPoint_nogo_and_genuine_extension_summary :
    (invariantExtendedTube4 ⊂ quadFormDomain4) ∧
    (∀ {θ : Fin 6 → ℝ}, θ ∈ genericAngleSet4 →
      ∃ x : Fin 6 → ℝ,
        invExpMap4 (fun k => (x k : ℂ) + (θ k : ℂ) * Complex.I) ∉ unionQuadFormDomain4) ∧
    (∀ {B : Set (Fin 6 → ℝ)}, IsOpen B → B.Nonempty → B ⊆ logStripBase4 →
      ¬ (invExpMap4 '' TubeDomain B ⊆ unionQuadFormDomain4)) ∧
    (∀ {B : Set (Fin 6 → ℝ)}, IsOpen B → B.Nonempty → B ⊆ logStripBase4 →
      ¬ (invExpMap4 '' TubeDomain B ⊆ invariantPermutedTube4)) ∧
    (interior bochnerLogMaxBase4 = ∅) ∧
    (∀ {w₃ : ℂ}, w₃ ∉ nonnegRealRay → ∀ {c : ℝ}, 0 < c → c < 4 →
      ![-1, -1, -1, w₃, -(c : ℂ), -1] ∈ invariantExtendedTubeBranch4 6) ∧
    (∀ {w₄ : ℂ}, w₄ ∉ nonnegRealRay → ∀ {c : ℝ}, 0 < c → c < 4 →
      ![-1, -1, -1, -(c : ℂ), w₄, -1] ∈ invariantExtendedTubeBranch4 2) ∧
    (∀ {α : ℝ}, -Real.pi < α → α < Real.pi → w5Phase4 α ∈ threeSubtupleInv4) ∧
    (∀ {α : ℝ}, -(Real.pi / 2) < α → α < 0 →
      w5Phase4 α ∉ closure invariantPermutedTube4) ∧
    (∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      IsAnalyticExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      ∃ W₀ ∈ Ω, W₀ ∈ threeSubtupleInv4 ∧ W₀ ∉ closure invariantPermutedTube4) ∧
    (¬ IsDomainOfHolomorphyC invariantPermutedTube4) ∧
    (∃ Ω : Set (Fin 6 → ℂ),
      IsOpen Ω ∧
      IsConnected Ω ∧
      invariantPermutedTube4 ⊆ Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      (∃ z₀ ∈ invariantMap4 ⁻¹' Ω, z₀ ∉ closure (permutedExtendedTube 4)) ∧
      ∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W), TubeCovariant trivialRep E → TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
              (permutedExtendedTube 4)) :=
  ⟨invariantExtendedTube4_ssubset_quadFormDomain4,
   fun hθ => exists_realShift_notMem_unionQuadFormDomain4_of_generic hθ,
   fun hB_open hB_ne hB_sub =>
     no_open_bochnerLogBase4_subset_unionQuadFormDomain4 hB_open hB_ne hB_sub,
   fun hB_open hB_ne hB_sub =>
     no_open_bochnerLogBase4_subset_invariantPermutedTube4 hB_open hB_ne hB_sub,
   interior_bochnerLogMaxBase4_eq_empty,
   fun hw₃ _ hc0 hc4 => branch6_cross_mem_invariantExtendedTubeBranch4 hw₃ hc0 hc4,
   fun hw₄ _ hc0 hc4 => branch2_cross_mem_invariantExtendedTubeBranch4 hw₄ hc0 hc4,
   fun hα1 hα2 => w5Phase4_mem_threeSubtupleInv4 hα1 hα2,
   fun hα1 hα2 => w5Phase4_notMem_closure_invariantPermutedTube4 hα1 hα2,
   exists_genuine_fourPoint_holomorphicExtension_invariantPermutedTube4,
   not_isDomainOfHolomorphyC_invariantPermutedTube4,
   exists_genuine_fourPoint_wightman_extension⟩

lemma p54_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

lemma p54_fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

lemma p54_fin6_cases (k : Fin 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

private lemma p54_fin12_cases (k : Fin 12) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
  fin_cases k <;> simp

def conjVecC {m : ℕ} (W : Fin m → ℂ) : Fin m → ℂ :=
  fun k => starRingEnd ℂ (W k)

def conjInv4 (W : Fin 6 → ℂ) : Fin 6 → ℂ :=
  conjVecC W

lemma conjVecC_conjVecC {m : ℕ} (W : Fin m → ℂ) : conjVecC (conjVecC W) = W := by
  ext k
  simp [conjVecC]

lemma conjInv4_conjInv4 (W : Fin 6 → ℂ) : conjInv4 (conjInv4 W) = W :=
  conjVecC_conjVecC W

lemma continuous_conjVecC {m : ℕ} : Continuous (@conjVecC m) :=
  continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)

lemma continuous_conjInv4 : Continuous conjInv4 :=
  continuous_conjVecC

def conjVecCHomeomorph (m : ℕ) : (Fin m → ℂ) ≃ₜ (Fin m → ℂ) where
  toFun := conjVecC
  invFun := conjVecC
  left_inv := conjVecC_conjVecC
  right_inv := conjVecC_conjVecC
  continuous_toFun := continuous_conjVecC
  continuous_invFun := continuous_conjVecC

def conjInv4Homeomorph : (Fin 6 → ℂ) ≃ₜ (Fin 6 → ℂ) :=
  conjVecCHomeomorph 6

lemma isOpenMap_conjVecC {m : ℕ} : IsOpenMap (@conjVecC m) :=
  (conjVecCHomeomorph m).isOpenMap

lemma isOpenMap_conjInv4 : IsOpenMap conjInv4 :=
  conjInv4Homeomorph.isOpenMap

lemma conjVecC_image_eq_preimage {m : ℕ} (S : Set (Fin m → ℂ)) :
    conjVecC '' S = conjVecC ⁻¹' S := by
  ext W
  constructor
  · rintro ⟨V, hV, rfl⟩
    change conjVecC (conjVecC V) ∈ S
    rwa [conjVecC_conjVecC]
  · intro hW
    exact ⟨conjVecC W, hW, conjVecC_conjVecC W⟩

lemma permInv4_conjInv4 (π : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) :
    permInv4 π (conjInv4 W) = conjInv4 (permInv4 π W) := rfl

lemma subtupleInv4_conjInv4 (m : Fin 4) (W : Fin 6 → ℂ) :
    subtupleInv4 m (conjInv4 W) = conjInv3 (subtupleInv4 m W) := by
  fin_cases m <;>
  · ext k
    rcases p54_fin3_cases k with rfl | rfl | rfl <;> rfl

lemma gramDet4_conjInv4 (W : Fin 6 → ℂ) :
    gramDet4 (conjInv4 W) = starRingEnd ℂ (gramDet4 W) := by
  have he : ∀ k : Fin 6, conjInv4 W k = starRingEnd ℂ (W k) := fun _ => rfl
  dsimp only [gramDet4]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [gramMatrixOfInv4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    he, map_sub, map_add, map_div₀, map_mul, map_ofNat]

private def p54_ptMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![-1, 1, 1, 1]

private lemma p54_ptMatrix_sq : p54_ptMatrix * p54_ptMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [p54_ptMatrix, Matrix.mul_apply, Fin.sum_univ_four]

private lemma p54_ptMatrix_transpose : p54_ptMatrixᵀ = p54_ptMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma p54_ptMatrix_det : p54_ptMatrix.det = -1 := by
  rw [p54_ptMatrix, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

private lemma p54_ptMatrix_comm_minkowski :
    p54_ptMatrix * minkowskiMetric * p54_ptMatrix = minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [p54_ptMatrix, minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four]

private lemma p54_minkowskiMetric_map_conj :
    minkowskiMetric.map (starRingEnd ℂ) = minkowskiMetric := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMetric]

private def p54_conjTimeRevVec (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  p54_ptMatrix.mulVec (fun μ => starRingEnd ℂ (v μ))

private lemma p54_conjTimeRevVec_apply_zero (v : Fin 4 → ℂ) :
    p54_conjTimeRevVec v 0 = -starRingEnd ℂ (v 0) := by
  simp [p54_conjTimeRevVec, p54_ptMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma p54_conjTimeRevVec_apply_one (v : Fin 4 → ℂ) :
    p54_conjTimeRevVec v 1 = starRingEnd ℂ (v 1) := by
  simp [p54_conjTimeRevVec, p54_ptMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma p54_conjTimeRevVec_apply_two (v : Fin 4 → ℂ) :
    p54_conjTimeRevVec v 2 = starRingEnd ℂ (v 2) := by
  simp [p54_conjTimeRevVec, p54_ptMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma p54_conjTimeRevVec_apply_three (v : Fin 4 → ℂ) :
    p54_conjTimeRevVec v 3 = starRingEnd ℂ (v 3) := by
  simp [p54_conjTimeRevVec, p54_ptMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma p54_conjTimeRevVec_sub (u v : Fin 4 → ℂ) :
    p54_conjTimeRevVec (u - v) = p54_conjTimeRevVec u - p54_conjTimeRevVec v := by
  ext μ
  rcases p54_fin4_cases μ with rfl | rfl | rfl | rfl
  · simp [p54_conjTimeRevVec_apply_zero]; ring
  · simp [p54_conjTimeRevVec_apply_one]
  · simp [p54_conjTimeRevVec_apply_two]
  · simp [p54_conjTimeRevVec_apply_three]

private lemma p54_complexMinkowskiSq_conjTimeRevVec (v : Fin 4 → ℂ) :
    complexMinkowskiSq (p54_conjTimeRevVec v) = starRingEnd ℂ (complexMinkowskiSq v) := by
  rw [complexMinkowskiSq_explicit, complexMinkowskiSq_explicit, p54_conjTimeRevVec_apply_zero,
    p54_conjTimeRevVec_apply_one, p54_conjTimeRevVec_apply_two, p54_conjTimeRevVec_apply_three]
  simp only [map_sub, map_pow]
  ring

private noncomputable def p54_conjLorentz (Λ : SpecialSpecialComplexLorentzGroup) :
    SpecialSpecialComplexLorentzGroup := by
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    p54_ptMatrix * (Λ.val.val.map (starRingEnd ℂ)) * p54_ptMatrix
  let B : Matrix (Fin 4) (Fin 4) ℂ :=
    p54_ptMatrix * (Λ.val.inv.map (starRingEnd ℂ)) * p54_ptMatrix
  have hAB : A * B = 1 := by
    have hmap : Λ.val.val.map (starRingEnd ℂ) * Λ.val.inv.map (starRingEnd ℂ) = 1 := by
      rw [← Matrix.map_mul, Λ.val.val_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    calc A * B
        = p54_ptMatrix * Λ.val.val.map (starRingEnd ℂ) * (p54_ptMatrix * p54_ptMatrix) *
            Λ.val.inv.map (starRingEnd ℂ) * p54_ptMatrix := by simp only [A, B, Matrix.mul_assoc]
      _ = p54_ptMatrix * (Λ.val.val.map (starRingEnd ℂ) * Λ.val.inv.map (starRingEnd ℂ)) *
            p54_ptMatrix := by rw [p54_ptMatrix_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = p54_ptMatrix * p54_ptMatrix := by rw [hmap, Matrix.mul_one]
      _ = 1 := p54_ptMatrix_sq
  have hBA : B * A = 1 := by
    have hmap : Λ.val.inv.map (starRingEnd ℂ) * Λ.val.val.map (starRingEnd ℂ) = 1 := by
      rw [← Matrix.map_mul, Λ.val.inv_val]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    calc B * A
        = p54_ptMatrix * Λ.val.inv.map (starRingEnd ℂ) * (p54_ptMatrix * p54_ptMatrix) *
            Λ.val.val.map (starRingEnd ℂ) * p54_ptMatrix := by simp only [A, B, Matrix.mul_assoc]
      _ = p54_ptMatrix * (Λ.val.inv.map (starRingEnd ℂ) * Λ.val.val.map (starRingEnd ℂ)) *
            p54_ptMatrix := by rw [p54_ptMatrix_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = p54_ptMatrix * p54_ptMatrix := by rw [hmap, Matrix.mul_one]
      _ = 1 := p54_ptMatrix_sq
  let G_mat : Matrix.GeneralLinearGroup (Fin 4) ℂ := ⟨A, B, hAB, hBA⟩
  have hLor : G_mat.valᵀ * minkowskiMetric * G_mat.val = minkowskiMetric := by
    have hL : (Λ.val.val)ᵀ * minkowskiMetric * Λ.val.val = minkowskiMetric := Λ.prop.1
    have hLc : (Λ.val.val.map (starRingEnd ℂ))ᵀ * minkowskiMetric *
        Λ.val.val.map (starRingEnd ℂ) = minkowskiMetric := by
      have hm := congrArg (Matrix.map · (starRingEnd ℂ)) hL
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, p54_minkowskiMetric_map_conj]
        at hm
      exact hm
    change Aᵀ * minkowskiMetric * A = minkowskiMetric
    calc Aᵀ * minkowskiMetric * A
        = p54_ptMatrix * (Λ.val.val.map (starRingEnd ℂ))ᵀ *
            (p54_ptMatrix * minkowskiMetric * p54_ptMatrix) *
            Λ.val.val.map (starRingEnd ℂ) * p54_ptMatrix := by
          dsimp [A]
          rw [Matrix.transpose_mul, Matrix.transpose_mul, p54_ptMatrix_transpose]
          simp only [Matrix.mul_assoc]
      _ = p54_ptMatrix * ((Λ.val.val.map (starRingEnd ℂ))ᵀ * minkowskiMetric *
            Λ.val.val.map (starRingEnd ℂ)) * p54_ptMatrix := by
          rw [p54_ptMatrix_comm_minkowski]; simp only [Matrix.mul_assoc]
      _ = p54_ptMatrix * minkowskiMetric * p54_ptMatrix := by rw [hLc]
      _ = minkowskiMetric := p54_ptMatrix_comm_minkowski
  have hDet : G_mat.val.det = 1 := by
    have hmap : (Λ.val.val.map (starRingEnd ℂ)).det = starRingEnd ℂ Λ.val.val.det :=
      (RingHom.map_det (starRingEnd ℂ) Λ.val.val).symm
    change A.det = 1
    dsimp [A]
    rw [Matrix.det_mul, Matrix.det_mul, p54_ptMatrix_det, hmap, Λ.prop.2, map_one]
    ring
  exact ⟨G_mat, hLor, hDet⟩

private lemma p54_conjLorentz_smul (Λ : SpecialSpecialComplexLorentzGroup) (v : Fin 4 → ℂ) :
    p54_conjTimeRevVec (Λ • v) = p54_conjLorentz Λ • p54_conjTimeRevVec v := by
  have hvec : (fun μ => starRingEnd ℂ ((Λ.val.val *ᵥ v) μ)) =
      Λ.val.val.map (starRingEnd ℂ) *ᵥ (fun μ => starRingEnd ℂ (v μ)) := by
    ext μ
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h_pt : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 4 → ℂ),
      (p54_ptMatrix * M * p54_ptMatrix) *ᵥ (p54_ptMatrix *ᵥ x) =
        p54_ptMatrix *ᵥ (M *ᵥ x) := by
    intro M x
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (p54_ptMatrix * M), p54_ptMatrix_sq, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  change p54_ptMatrix *ᵥ (fun μ => starRingEnd ℂ ((Λ.val.val *ᵥ v) μ)) =
    (p54_ptMatrix * Λ.val.val.map (starRingEnd ℂ) * p54_ptMatrix) *ᵥ
      (p54_ptMatrix *ᵥ (fun μ => starRingEnd ℂ (v μ)))
  rw [hvec, h_pt]

theorem invariantExtendedTube4_conj_invariant {W : Fin 6 → ℂ}
    (hW : W ∈ invariantExtendedTube4) : conjInv4 W ∈ invariantExtendedTube4 := by
  rcases hW with ⟨z, hz, rfl⟩
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, hzw⟩
  let w' : Fin 4 → Fin 4 → ℂ := fun i => p54_conjTimeRevVec (w i)
  have hw'_fwd : w' ∈ forward_tube_n 4 := by
    intro i hi
    have hci := hw i hi
    have hsub : w' i - w' ⟨i.val + 1, hi⟩ = p54_conjTimeRevVec (w i - w ⟨i.val + 1, hi⟩) :=
      (p54_conjTimeRevVec_sub (w i) (w ⟨i.val + 1, hi⟩)).symm
    have h0 : -(((w' i - w' ⟨i.val + 1, hi⟩) 0).im) =
        -((w i - w ⟨i.val + 1, hi⟩) 0).im := by
      rw [hsub, p54_conjTimeRevVec_apply_zero]; simp; ring
    have h1 : -(((w' i - w' ⟨i.val + 1, hi⟩) 1).im) =
        ((w i - w ⟨i.val + 1, hi⟩) 1).im := by
      rw [hsub, p54_conjTimeRevVec_apply_one]; simp; ring
    have h2 : -(((w' i - w' ⟨i.val + 1, hi⟩) 2).im) =
        ((w i - w ⟨i.val + 1, hi⟩) 2).im := by
      rw [hsub, p54_conjTimeRevVec_apply_two]; simp; ring
    have h3 : -(((w' i - w' ⟨i.val + 1, hi⟩) 3).im) =
        ((w i - w ⟨i.val + 1, hi⟩) 3).im := by
      rw [hsub, p54_conjTimeRevVec_apply_three]; simp; ring
    refine ⟨?_, ?_⟩
    · change 0 < -((w' i - w' ⟨i.val + 1, hi⟩) 0).im
      rw [h0]
      exact hci.1
    · rw [minkowskiInner_explicit]
      have hc2 := hci.2
      rw [minkowskiInner_explicit] at hc2
      simp only [h0, h1, h2, h3]
      linarith
  let z' : Fin 4 → Fin 4 → ℂ := fun i => p54_conjTimeRevVec (z i)
  have hz'_ext : z' ∈ extended_tube_n 4 := by
    refine Set.mem_iUnion.mpr ⟨p54_conjLorentz Λ, w', hw'_fwd, ?_⟩
    ext i μ
    have hi : Λ • w i = z i := congrFun hzw i
    change (p54_conjLorentz Λ • p54_conjTimeRevVec (w i)) μ = p54_conjTimeRevVec (z i) μ
    rw [← p54_conjLorentz_smul, hi]
  have hinv_eq : invariantMap4 z' = conjInv4 (invariantMap4 z) := by
    ext k
    rcases p54_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · change complexMinkowskiSq (z' 0 - z' 1) = starRingEnd ℂ (complexMinkowskiSq (z 0 - z 1))
      rw [← p54_conjTimeRevVec_sub, p54_complexMinkowskiSq_conjTimeRevVec]
    · change complexMinkowskiSq (z' 1 - z' 2) = starRingEnd ℂ (complexMinkowskiSq (z 1 - z 2))
      rw [← p54_conjTimeRevVec_sub, p54_complexMinkowskiSq_conjTimeRevVec]
    · change complexMinkowskiSq (z' 2 - z' 3) = starRingEnd ℂ (complexMinkowskiSq (z 2 - z 3))
      rw [← p54_conjTimeRevVec_sub, p54_complexMinkowskiSq_conjTimeRevVec]
    · change complexMinkowskiSq (z' 0 - z' 2) = starRingEnd ℂ (complexMinkowskiSq (z 0 - z 2))
      rw [← p54_conjTimeRevVec_sub, p54_complexMinkowskiSq_conjTimeRevVec]
    · change complexMinkowskiSq (z' 1 - z' 3) = starRingEnd ℂ (complexMinkowskiSq (z 1 - z 3))
      rw [← p54_conjTimeRevVec_sub, p54_complexMinkowskiSq_conjTimeRevVec]
    · change complexMinkowskiSq (z' 0 - z' 3) = starRingEnd ℂ (complexMinkowskiSq (z 0 - z 3))
      rw [← p54_conjTimeRevVec_sub, p54_complexMinkowskiSq_conjTimeRevVec]
  rw [← hinv_eq]
  exact ⟨z', hz'_ext, rfl⟩

theorem invariantExtendedTubeBranch4_conj_invariant (k : Fin 12) {W : Fin 6 → ℂ}
    (hW : W ∈ invariantExtendedTubeBranch4 k) :
    conjInv4 W ∈ invariantExtendedTubeBranch4 k := by
  change permInv4 (permChainFour k) (conjInv4 W) ∈ invariantExtendedTube4
  rw [permInv4_conjInv4]
  exact invariantExtendedTube4_conj_invariant hW

theorem invariantPermutedTube4_conj_invariant {W : Fin 6 → ℂ}
    (hW : W ∈ invariantPermutedTube4) : conjInv4 W ∈ invariantPermutedTube4 := by
  rw [invariantPermutedTube4_eq_union_twelve_branches] at hW ⊢
  rcases Set.mem_iUnion.mp hW with ⟨k, hk⟩
  exact Set.mem_iUnion.mpr ⟨k, invariantExtendedTubeBranch4_conj_invariant k hk⟩

theorem threeSubtupleInv4_conj_invariant {W : Fin 6 → ℂ}
    (hW : W ∈ threeSubtupleInv4) : conjInv4 W ∈ threeSubtupleInv4 := by
  intro m
  rw [subtupleInv4_conjInv4]
  exact invariantPermutedTube3_conj_invariant (hW m)

theorem invariantCutDomain4_conj_invariant {W : Fin 6 → ℂ}
    (hW : W ∈ invariantCutDomain4) : conjInv4 W ∈ invariantCutDomain4 := by
  intro k hray
  apply hW k
  rcases hray with ⟨him, hre⟩
  refine ⟨?_, ?_⟩
  · have h' : -(W k).im = 0 := by simpa [conjInv4, conjVecC] using him
    linarith
  · simpa [conjInv4, conjVecC] using hre

private lemma p54_permInv4_mem_of_inv_mem {π : Equiv.Perm (Fin 4)} {D : Set (Fin 6 → ℂ)}
    (hD : ∀ W ∈ D, permInv4 π⁻¹ W ∈ D) {W : Fin 6 → ℂ} (hW : W ∈ D) :
    permInv4 π W ∈ D := by
  have hmem : ∀ (k : ℕ) {V : Fin 6 → ℂ}, V ∈ D → permInv4 ((π⁻¹) ^ k) V ∈ D := by
    intro k
    induction k with
    | zero =>
      intro V hV
      simpa [permInv4_one] using hV
    | succ k ih =>
      intro V hV
      have hpow : (π⁻¹) ^ (k + 1) = π⁻¹ * (π⁻¹) ^ k := pow_succ' (π⁻¹) k
      rw [hpow, permInv4_mul]
      exact ih (hD V hV)
  have hpos : 0 < orderOf (π⁻¹) := orderOf_pos (π⁻¹)
  have hpow1 : (π⁻¹) ^ orderOf (π⁻¹) = 1 := pow_orderOf_eq_one (π⁻¹)
  have hpi : π = (π⁻¹) ^ (orderOf (π⁻¹) - 1) := by
    have hmul : (π⁻¹) ^ (orderOf (π⁻¹) - 1) * π⁻¹ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, hpow1]
    exact (inv_inv π).symm.trans (eq_inv_of_mul_eq_one_left hmul).symm
  rw [hpi]
  exact hmem (orderOf (π⁻¹) - 1) hW

theorem isHolomorphicExtensionDomainC_permInv4 (π : Equiv.Perm (Fin 4))
    {D Ω : Set (Fin 6 → ℂ)} (hD_perm : ∀ W ∈ D, permInv4 π⁻¹ W ∈ D)
    (h : IsHolomorphicExtensionDomainC D Ω) :
    IsHolomorphicExtensionDomainC D (permInv4 π '' Ω) := by
  let H : (Fin 6 → ℂ) ≃ₜ (Fin 6 → ℂ) :=
    { toFun := permInv4 π
      invFun := permInv4 π⁻¹
      left_inv := permInv4_inv_cancel π
      right_inv := permInv4_cancel_inv π
      continuous_toFun := continuous_permInv4 π
      continuous_invFun := continuous_permInv4 π⁻¹ }
  have hΩ_open : IsOpen (permInv4 π '' Ω) := H.isOpenMap Ω h.1
  have hΩ_conn : IsConnected (permInv4 π '' Ω) :=
    h.2.1.image (permInv4 π) (continuous_permInv4 π).continuousOn
  have hD_sub : D ⊆ permInv4 π '' Ω := by
    intro W hW
    exact ⟨permInv4 π⁻¹ W, h.2.2.1 (hD_perm W hW), permInv4_cancel_inv π W⟩
  refine ⟨hΩ_open, hΩ_conn, hD_sub, fun f hf => ?_⟩
  let g : (Fin 6 → ℂ) → ℂ := f ∘ permInv4 π
  have hg : DifferentiableOn ℂ g D :=
    hf.comp (differentiable_permInv4 π).differentiableOn fun W hW =>
      p54_permInv4_mem_of_inv_mem hD_perm hW
  obtain ⟨G, hG_diff, hG_eq⟩ := h.2.2.2 g hg
  let F : (Fin 6 → ℂ) → ℂ := G ∘ permInv4 π⁻¹
  refine ⟨F, ?_, fun W hW => ?_⟩
  · refine hG_diff.comp (differentiable_permInv4 π⁻¹).differentiableOn ?_
    rintro _ ⟨V, hV, rfl⟩
    rw [permInv4_inv_cancel]
    exact hV
  · change G (permInv4 π⁻¹ W) = f W
    rw [hG_eq (hD_perm W hW)]
    change f (permInv4 π (permInv4 π⁻¹ W)) = f W
    rw [permInv4_cancel_inv]

theorem isHolomorphicExtensionDomainC_permInv4_invariantPermutedTube4
    (π : Equiv.Perm (Fin 4)) {Ω : Set (Fin 6 → ℂ)}
    (h : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω) :
    IsHolomorphicExtensionDomainC invariantPermutedTube4 (permInv4 π '' Ω) :=
  isHolomorphicExtensionDomainC_permInv4 π
    (fun _ hW => invariantPermutedTube4_perm_invariant π⁻¹ hW) h

theorem isHolomorphicExtensionDomainC_pos_smul {m : ℕ} {c : ℝ} (hc : 0 < c)
    {D Ω : Set (Fin m → ℂ)}
    (hD_mul : ∀ W ∈ D, (c : ℂ) • W ∈ D)
    (hD_inv : ∀ W ∈ D, ((c⁻¹ : ℝ) : ℂ) • W ∈ D)
    (h : IsHolomorphicExtensionDomainC D Ω) :
    IsHolomorphicExtensionDomainC D ((fun W : Fin m → ℂ => (c : ℂ) • W) '' Ω) := by
  let mulC : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) := (c : ℂ) • ContinuousLinearMap.id ℂ (Fin m → ℂ)
  let invC : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ((c⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (Fin m → ℂ)
  have hmul_inv : ∀ W : Fin m → ℂ, mulC (invC W) = W := fun W => by
    change (c : ℂ) • (((c⁻¹ : ℝ) : ℂ) • W) = W
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  have hinv_mul : ∀ W : Fin m → ℂ, invC (mulC W) = W := fun W => by
    change ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • W) = W
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  let H : (Fin m → ℂ) ≃ₜ (Fin m → ℂ) :=
    { toFun := mulC
      invFun := invC
      left_inv := hinv_mul
      right_inv := hmul_inv
      continuous_toFun := mulC.continuous
      continuous_invFun := invC.continuous }
  have h_img_eq : (fun W : Fin m → ℂ => (c : ℂ) • W) '' Ω = mulC '' Ω := rfl
  rw [h_img_eq]
  have hΩ_open : IsOpen (mulC '' Ω) := H.isOpenMap Ω h.1
  have hΩ_conn : IsConnected (mulC '' Ω) := h.2.1.image mulC mulC.continuous.continuousOn
  have hD_sub : D ⊆ mulC '' Ω := fun W hW => ⟨invC W, h.2.2.1 (hD_inv W hW), hmul_inv W⟩
  refine ⟨hΩ_open, hΩ_conn, hD_sub, fun f hf => ?_⟩
  let g : (Fin m → ℂ) → ℂ := f ∘ mulC
  have hg : DifferentiableOn ℂ g D :=
    hf.comp mulC.differentiable.differentiableOn fun W hW => hD_mul W hW
  obtain ⟨G, hG_diff, hG_eq⟩ := h.2.2.2 g hg
  refine ⟨G ∘ invC, ?_, fun W hW => ?_⟩
  · refine hG_diff.comp invC.differentiable.differentiableOn ?_
    rintro _ ⟨V, hV, rfl⟩
    rw [hinv_mul]
    exact hV
  · change G (invC W) = f W
    have hmem : invC W ∈ D := hD_inv W hW
    rw [hG_eq hmem]
    change f (mulC (invC W)) = f W
    rw [hmul_inv]

private def p54_conjCLM {m : ℕ} (L : (Fin m → ℂ) →L[ℂ] ℂ) : (Fin m → ℂ) →L[ℂ] ℂ where
  toFun v := starRingEnd ℂ (L (conjVecC v))
  map_add' u v := by
    have hadd : conjVecC (u + v) = conjVecC u + conjVecC v := by
      ext k; simp [conjVecC]
    rw [hadd, L.map_add, map_add]
  map_smul' a v := by
    have hsm : conjVecC (a • v) = starRingEnd ℂ a • conjVecC v := by
      ext k; simp [conjVecC]
    rw [hsm, L.map_smul, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_mul,
      starRingEnd_self_apply]
  cont := Complex.continuous_conj.comp (L.continuous.comp continuous_conjVecC)

private lemma p54_norm_conjVecC {m : ℕ} (v : Fin m → ℂ) : ‖conjVecC v‖ = ‖v‖ := by
  have hle : ∀ u : Fin m → ℂ, ‖conjVecC u‖ ≤ ‖u‖ := fun u =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun k => by
      simpa [conjVecC] using norm_le_pi_norm u k
  exact le_antisymm (hle v) (by simpa [conjVecC_conjVecC] using hle (conjVecC v))

lemma differentiableOnC_conjVecC_comp {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {g : (Fin m → ℂ) → ℂ} (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fun W => starRingEnd ℂ (g (conjVecC W))) (conjVecC '' U) := by
  rintro W₀ ⟨V₀, hV₀, rfl⟩
  have hV₀_eq : conjVecC (conjVecC V₀) = V₀ := conjVecC_conjVecC V₀
  have hdat : HasFDerivAt g (fderiv ℂ g V₀) V₀ :=
    ((hg V₀ hV₀).differentiableAt (hU.mem_nhds hV₀)).hasFDerivAt
  have ho := hasFDerivAt_iff_isLittleO_nhds_zero.mp hdat
  have hderiv : HasFDerivAt (fun W => starRingEnd ℂ (g (conjVecC W)))
      (p54_conjCLM (fderiv ℂ g V₀)) (conjVecC V₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff] at ho ⊢
    intro c hc
    have hlim := ho hc
    rw [Metric.eventually_nhds_iff] at hlim ⊢
    rcases hlim with ⟨ε, hε, hε_sub⟩
    refine ⟨ε, hε, fun h hh => ?_⟩
    have hch : dist (conjVecC h) 0 < ε := by
      rw [dist_zero_right, p54_norm_conjVecC]
      simpa only [dist_zero_right] using hh
    have hbound := hε_sub hch
    have heq_in : V₀ + conjVecC h = conjVecC (conjVecC V₀ + h) := by
      ext k; simp [conjVecC]
    have hdiff_eq : starRingEnd ℂ (g (conjVecC (conjVecC V₀ + h))) -
          starRingEnd ℂ (g (conjVecC (conjVecC V₀))) - p54_conjCLM (fderiv ℂ g V₀) h =
        starRingEnd ℂ (g (V₀ + conjVecC h) - g V₀ - fderiv ℂ g V₀ (conjVecC h)) := by
      rw [hV₀_eq, heq_in]
      dsimp [p54_conjCLM]
      simp only [map_sub]
    rw [hdiff_eq, Complex.norm_conj]
    simpa only [p54_norm_conjVecC] using hbound
  exact hderiv.differentiableAt.differentiableWithinAt

theorem isHolomorphicExtensionDomainC_conjInv4 {D Ω : Set (Fin 6 → ℂ)}
    (hD_open : IsOpen D) (hD_conj : ∀ W ∈ D, conjInv4 W ∈ D)
    (h : IsHolomorphicExtensionDomainC D Ω) :
    IsHolomorphicExtensionDomainC D (conjInv4 '' Ω) := by
  have hΩ_open : IsOpen (conjInv4 '' Ω) := isOpenMap_conjInv4 Ω h.1
  have hΩ_conn : IsConnected (conjInv4 '' Ω) :=
    h.2.1.image conjInv4 continuous_conjInv4.continuousOn
  have hD_sub : D ⊆ conjInv4 '' Ω := fun W hW =>
    ⟨conjInv4 W, h.2.2.1 (hD_conj W hW), conjInv4_conjInv4 W⟩
  refine ⟨hΩ_open, hΩ_conn, hD_sub, fun f hf => ?_⟩
  let g : (Fin 6 → ℂ) → ℂ := fun W => starRingEnd ℂ (f (conjInv4 W))
  have hg : DifferentiableOn ℂ g D := by
    have h1 := differentiableOnC_conjVecC_comp hD_open hf
    refine h1.mono fun W hW => ⟨conjInv4 W, hD_conj W hW, conjInv4_conjInv4 W⟩
  obtain ⟨G, hG_diff, hG_eq⟩ := h.2.2.2 g hg
  let F : (Fin 6 → ℂ) → ℂ := fun W => starRingEnd ℂ (G (conjInv4 W))
  refine ⟨F, differentiableOnC_conjVecC_comp h.1 hG_diff, fun W hW => ?_⟩
  dsimp [F]
  rw [hG_eq (hD_conj W hW)]
  dsimp [g]
  rw [conjInv4_conjInv4, starRingEnd_self_apply]

theorem isAnalyticExtensionDomainC_conjInv4 {D Ω : Set (Fin 6 → ℂ)}
    (hD_open : IsOpen D) (hD_conj : ∀ W ∈ D, conjInv4 W ∈ D)
    (h : IsAnalyticExtensionDomainC D Ω) :
    IsAnalyticExtensionDomainC D (conjInv4 '' Ω) :=
  (isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC hD_open).mpr
    (isHolomorphicExtensionDomainC_conjInv4 hD_open hD_conj
      ((isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC hD_open).mp h))

private noncomputable def hartogsDiscIntegralC {m : ℕ} (f : (Fin m → ℂ) → ℂ)
    (γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)) (z : Fin m → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ u in C(0, 1), (u - 0)⁻¹ • f (γ z u)

private lemma hartogsDiscIntegralC_eq_intervalIntegral {m : ℕ} (f : (Fin m → ℂ) → ℂ)
    (γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)) (z : Fin m → ℂ) :
    hartogsDiscIntegralC f γ z =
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

private lemma hartogsDiscIntegralC_eq_self {m : ℕ} {D : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)} {z : Fin m → ℂ}
    (hγ_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1))
    (hγ0 : γ z 0 = z) (h_maps : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D) :
    hartogsDiscIntegralC f γ z = f z := by
  have h_comp : DifferentiableOn ℂ (fun u => f (γ z u)) (Metric.closedBall (0 : ℂ) 1) :=
    hf.comp hγ_diff fun u hu => h_maps u hu
  have h_cauchy := DifferentiableOn.circleIntegral_sub_inv_smul h_comp
    (Metric.mem_ball_self zero_lt_one)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have h_mul : (∮ u in C(0, 1), (u - 0)⁻¹ * f (γ z u)) =
      (2 * Real.pi * Complex.I : ℂ) * f (γ z 0) := by
    simpa only [smul_eq_mul] using h_cauchy
  dsimp [hartogsDiscIntegralC]
  rw [h_mul, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul, hγ0]

private lemma differentiableOn_hartogsDiscIntegralC {m : ℕ} {D W : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hW_open : IsOpen W)
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)}
    (hγ : ContDiff ℂ 1 (Function.uncurry γ))
    (h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D) :
    DifferentiableOn ℂ (hartogsDiscIntegralC f γ) W := by
  have h_fun_eq : hartogsDiscIntegralC f γ = fun z => (2 * Real.pi : ℂ)⁻¹ *
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (γ z (circleMap 0 1 θ)) := by
    ext z
    rw [hartogsDiscIntegralC_eq_intervalIntegral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [h_fun_eq]
  refine DifferentiableOn.const_mul ?_ _
  have hdf_cont : ContinuousOn (fderiv ℂ f) D :=
    Distribution.continuousOn_fderiv_of_differentiableOn hD_open hf
  have hγ_diff : Differentiable ℂ (Function.uncurry γ) := hγ.differentiable one_ne_zero
  have hdγ_cont : Continuous (fderiv ℂ (Function.uncurry γ)) := hγ.continuous_fderiv one_ne_zero
  intro z₀ hz₀
  rcases Metric.nhds_basis_closedBall.mem_iff.mp (hW_open.mem_nhds hz₀) with ⟨δ, hδ, hδ_sub⟩
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let F : (Fin m → ℂ) → ℝ → ℂ := fun z θ => f (γ z (circleMap 0 1 θ))
  let L₁ : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ) × ℂ :=
    (ContinuousLinearMap.id ℂ (Fin m → ℂ)).prod 0
  let F' : (Fin m → ℂ) → ℝ → ((Fin m → ℂ) →L[ℂ] ℂ) :=
    fun z θ => (fderiv ℂ f (γ z (circleMap 0 1 θ))).comp
      ((fderiv ℂ (Function.uncurry γ) (z, circleMap 0 1 θ)).comp L₁)
  have h_mem_D : ∀ z ∈ Metric.closedBall z₀ δ, ∀ θ : ℝ, γ z (circleMap 0 1 θ) ∈ D := by
    intro z hz θ
    refine h_sphere z (hδ_sub hz) (circleMap 0 1 θ) ?_
    rw [Metric.mem_sphere, circleMap, dist_zero_right, zero_add, Complex.ofReal_one, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  let K : Set ((Fin m → ℂ) × ℝ) :=
    Metric.closedBall z₀ δ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := (isCompact_closedBall z₀ δ).prod isCompact_Icc
  have hF'_cont_on : ContinuousOn (fun p : (Fin m → ℂ) × ℝ => F' p.1 p.2) K := by
    let mapG : (Fin m → ℂ) × ℝ → Fin m → ℂ :=
      fun p => γ p.1 (circleMap 0 1 p.2)
    have hmapG_cont : Continuous mapG :=
      hγ_diff.continuous.comp
        (continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd))
    have h_fderiv_f_cont : ContinuousOn (fun p : (Fin m → ℂ) × ℝ =>
        fderiv ℂ f (mapG p)) K :=
      hdf_cont.comp hmapG_cont.continuousOn fun p hp => h_mem_D p.1 hp.1 p.2
    have h_fderiv_g_cont : Continuous (fun p : (Fin m → ℂ) × ℝ =>
        (fderiv ℂ (Function.uncurry γ) (p.1, circleMap 0 1 p.2)).comp L₁) := by
      have h_pair : Continuous (fun p : (Fin m → ℂ) × ℝ =>
          fderiv ℂ (Function.uncurry γ) (p.1, circleMap 0 1 p.2)) :=
        hdγ_cont.comp (continuous_fst.prodMk ((continuous_circleMap 0 1).comp continuous_snd))
      exact ((ContinuousLinearMap.compL ℂ (Fin m → ℂ)
        ((Fin m → ℂ) × ℂ) (Fin m → ℂ)).flip L₁).continuous.comp h_pair
    have h_comp_op : Continuous (fun P : (((Fin m → ℂ) →L[ℂ] ℂ) ×
        ((Fin m → ℂ) →L[ℂ] (Fin m → ℂ))) => P.1.comp P.2) :=
      (ContinuousLinearMap.compL ℂ (Fin m → ℂ) (Fin m → ℂ) ℂ).continuous₂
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
        ((ContinuousLinearMap.compL ℂ (Fin m → ℂ)
          ((Fin m → ℂ) × ℂ) (Fin m → ℂ)).flip L₁).continuous.comp
            (hdγ_cont.comp (continuous_const.prodMk (continuous_circleMap 0 1)))
      exact ((ContinuousLinearMap.compL ℂ (Fin m → ℂ)
        (Fin m → ℂ) ℂ).continuous₂.comp (h_df_cont.prodMk h_dg_cont))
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
    have hpair_at : HasFDerivAt (fun w : Fin m → ℂ => (w, circleMap 0 1 θ)) L₁ z :=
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

theorem isHolomorphicExtensionDomainC_union_of_hartogsDisc {m : ℕ}
    {D W B₀ : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (h_inter_pre : IsPreconnected (W ∩ D))
    (hB₀_open : IsOpen B₀) (hB₀_ne : B₀.Nonempty) (hB₀_sub : B₀ ⊆ W ∩ D)
    {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)}
    (hγ : ContDiff ℂ 1 (Function.uncurry γ))
    (hγ0 : ∀ z ∈ B₀, γ z 0 = z)
    (h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D)
    (h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D) :
    IsHolomorphicExtensionDomainC D (D ∪ W) := by
  have hDW_open : IsOpen (D ∪ W) := hD_open.union hW_open
  have hDW_conn : IsConnected (D ∪ W) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨zD, hzD⟩ := hD_conn.nonempty
      exact ⟨zD, Or.inl hzD⟩
    · obtain ⟨b₀, hb₀⟩ := hB₀_ne
      have hb₀_inter : b₀ ∈ D ∩ W := ⟨(hB₀_sub hb₀).2, (hB₀_sub hb₀).1⟩
      exact hD_conn.isPreconnected.union' ⟨b₀, hb₀_inter⟩ hW_conn.isPreconnected
  refine ⟨hDW_open, hDW_conn, Set.subset_union_left, fun f hf => ?_⟩
  let G : (Fin m → ℂ) → ℂ := hartogsDiscIntegralC f γ
  have hG_diff : DifferentiableOn ℂ G W :=
    differentiableOn_hartogsDiscIntegralC hD_open hW_open hf hγ h_sphere
  have h_agree_B₀ : Set.EqOn G f B₀ := by
    intro z hz
    have hγz_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1) := by
      have h_all : Differentiable ℂ (γ z) :=
        (hγ.differentiable one_ne_zero).comp ((differentiable_const z).prodMk differentiable_id)
      exact h_all.differentiableOn
    exact hartogsDiscIntegralC_eq_self hf hγz_diff (hγ0 z hz) (h_closed z hz)
  have h_agree_inter : Set.EqOn G f (W ∩ D) := by
    have hzero : Set.EqOn (fun z => G z - f z) 0 (W ∩ D) :=
      differentiableOnC_eqOn_zero_of_isPreconnected (hW_open.inter hD_open) h_inter_pre
        ((hG_diff.mono Set.inter_subset_left).sub (hf.mono Set.inter_subset_right))
        hB₀_open hB₀_sub hB₀_ne fun z hz => by
          change G z - f z = 0
          rw [h_agree_B₀ hz, sub_self]
    intro z hz
    exact sub_eq_zero.mp (hzero hz)
  classical
  let F : (Fin m → ℂ) → ℂ := fun z => if z ∈ D then f z else G z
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

theorem isAnalyticExtensionDomainC_union_of_hartogsDisc {m : ℕ}
    {D W B₀ : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (h_inter_pre : IsPreconnected (W ∩ D))
    (hB₀_open : IsOpen B₀) (hB₀_ne : B₀.Nonempty) (hB₀_sub : B₀ ⊆ W ∩ D)
    {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)}
    (hγ : ContDiff ℂ 1 (Function.uncurry γ))
    (hγ0 : ∀ z ∈ B₀, γ z 0 = z)
    (h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D)
    (h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D) :
    IsAnalyticExtensionDomainC D (D ∪ W) :=
  (isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC hD_open).mpr
    (isHolomorphicExtensionDomainC_union_of_hartogsDisc hD_open hD_conn hW_open hW_conn
      h_inter_pre hB₀_open hB₀_ne hB₀_sub hγ hγ0 h_sphere h_closed)

def symOppNeg4 (c : ℝ) : Fin 6 → ℂ :=
  ![-1, -1, -1, -(c : ℂ), -(c : ℂ), -1]

lemma symOppNeg4_five_eq_w5Phase4_zero : symOppNeg4 5 = w5Phase4 0 := by
  ext k
  rcases p54_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [symOppNeg4, w5Phase4]

lemma symOppNeg4_hundred_eq_negRealBadWitness4 : symOppNeg4 100 = negRealBadWitness4 := by
  ext k
  rcases p54_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [symOppNeg4, negRealBadWitness4]

theorem symOppNeg4_mem_threeSubtupleInv4 {c : ℝ} (hc : 0 < c) :
    symOppNeg4 c ∈ threeSubtupleInv4 := by
  intro m
  have hsub : subtupleInv4 m (symOppNeg4 c) =
      ![((-1 : ℝ) : ℂ), ((-1 : ℝ) : ℂ), ((-c : ℝ) : ℂ)] := by
    fin_cases m <;>
    · ext k
      rcases p54_fin3_cases k with rfl | rfl | rfl <;> simp [subtupleInv4, symOppNeg4]
  rw [hsub]
  exact negReal_triple_mem_invariantPermutedTube3 (by norm_num) (by norm_num) (neg_lt_zero.mpr hc)

lemma gramDet4_symOppNeg4 (c : ℝ) :
    gramDet4 (symOppNeg4 c) = ((c ^ 2 * (c - 2) / 2 : ℝ) : ℂ) := by
  dsimp [gramDet4]
  rw [Matrix.det_fin_three]
  simp only [gramMatrixOfInv4, symOppNeg4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  push_cast
  ring

theorem symOppNeg4_mem_invariantPermutedTube4_of_lt {c : ℝ} (hc0 : 0 < c) (hc4 : c < 4) :
    symOppNeg4 c ∈ invariantPermutedTube4 := by
  rw [invariantPermutedTube4_eq_union_twelve_branches]
  refine Set.mem_iUnion.mpr ⟨6, ?_⟩
  have hwcut : (-(c : ℂ)) ∉ nonnegRealRay := by
    rintro ⟨_, hre⟩
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith
  have h_eq : symOppNeg4 c = ![-1, -1, -1, -(c : ℂ), -(c : ℂ), -1] := rfl
  rw [h_eq]
  exact branch6_cross_mem_invariantExtendedTubeBranch4 hwcut hc0 hc4

theorem symOppNeg4_three_mem_diff_extendedTube :
    symOppNeg4 3 ∈ invariantPermutedTube4 \ invariantExtendedTube4 := by
  refine ⟨symOppNeg4_mem_invariantPermutedTube4_of_lt (by norm_num) (by norm_num), fun h_ext => ?_⟩
  have hnot := oppPairSum4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4 h_ext
  have hval : oppPairSum4 (symOppNeg4 3) = (2 : ℂ) := by
    dsimp [oppPairSum4, symOppNeg4]
    norm_num
  rw [hval] at hnot
  exact hnot ⟨by norm_num, by norm_num⟩

private lemma p54_symOppNeg4_branch_typeA {c : ℝ} (hc : 4 ≤ c) {W : Fin 6 → ℂ}
    (hW : W = ![-1, -1, -1, -(c : ℂ), -(c : ℂ), -1]) :
    W ∉ invariantExtendedTube4 := by
  intro h_ext
  have hnot := gramQuadForm4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4 h_ext
    zero_le_one le_rfl zero_le_one (by norm_num)
  have hval : gramQuadForm4 W 1 0 1 = ((2 * c - 4 : ℝ) : ℂ) := by
    rw [hW]
    dsimp [gramQuadForm4]
    push_cast
    ring
  rw [hval] at hnot
  exact hnot ⟨Complex.ofReal_im _, by simpa using (by linarith : 0 ≤ 2 * c - 4)⟩

private lemma p54_symOppNeg4_branch_typeB {c : ℝ} (hc : 4 ≤ c) {W : Fin 6 → ℂ}
    (hW : W = ![-(c : ℂ), -1, -(c : ℂ), -1, -1, -1]) :
    W ∉ invariantExtendedTube4 := by
  intro h_ext
  have hnot := gramQuadForm4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4 h_ext
    zero_le_one (by norm_num : (0 : ℝ) ≤ 2) le_rfl (by norm_num)
  have hval : gramQuadForm4 W 1 2 0 = ((c - 4 : ℝ) : ℂ) := by
    rw [hW]
    dsimp [gramQuadForm4]
    push_cast
    ring
  rw [hval] at hnot
  exact hnot ⟨Complex.ofReal_im _, by simpa using (by linarith : 0 ≤ c - 4)⟩

private lemma p54_symOppNeg4_branch_typeC {c : ℝ} (hc : 4 ≤ c) {W : Fin 6 → ℂ}
    (hW : W = ![-1, -(c : ℂ), -1, -1, -1, -(c : ℂ)]) :
    W ∉ invariantExtendedTube4 := by
  intro h_ext
  have hnot := gramQuadForm4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4 h_ext
    (by norm_num : (0 : ℝ) ≤ 2) zero_le_one le_rfl (by norm_num)
  have hval : gramQuadForm4 W 2 1 0 = ((c - 4 : ℝ) : ℂ) := by
    rw [hW]
    dsimp [gramQuadForm4]
    push_cast
    ring
  rw [hval] at hnot
  exact hnot ⟨Complex.ofReal_im _, by simpa using (by linarith : 0 ≤ c - 4)⟩

theorem symOppNeg4_notMem_invariantPermutedTube4_of_four_le {c : ℝ} (hc : 4 ≤ c) :
    symOppNeg4 c ∉ invariantPermutedTube4 := by
  rw [invariantPermutedTube4_eq_union_twelve_branches]
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
  have hbr : permInv4 (permChainFour k) (symOppNeg4 c) ∈ invariantExtendedTube4 := hk
  rcases p54_fin12_cases k with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact p54_symOppNeg4_branch_typeA hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeB hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeC hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeC hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeB hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeA hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeC hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeC hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeA hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeB hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeB hc (by ext j; fin_cases j <;> rfl) hbr
  · exact p54_symOppNeg4_branch_typeA hc (by ext j; fin_cases j <;> rfl) hbr

theorem symOppNeg4_mem_invariantPermutedTube4_iff {c : ℝ} (hc : 0 < c) :
    symOppNeg4 c ∈ invariantPermutedTube4 ↔ c < 4 := by
  constructor
  · intro hmem
    by_contra hge
    push Not at hge
    exact symOppNeg4_notMem_invariantPermutedTube4_of_four_le hge hmem
  · exact symOppNeg4_mem_invariantPermutedTube4_of_lt hc

private def p54_xSaddle (c : ℝ) : Fin 4 → Fin 4 → ℂ :=
  let a : ℂ := ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt c / 2 : ℝ) : ℂ)
  ![![a, b, 0, 0], ![-a, 0, b, 0], ![a, -b, 0, 0], ![-a, 0, -b, 0]]

private lemma p54_invariantMap4_xSaddle {c : ℝ} (hc : 2 ≤ c) :
    invariantMap4 (p54_xSaddle c) = symOppNeg4 c := by
  have ha_sq : ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ^ 2 = ((c - 2 : ℝ) : ℂ) / 8 := by
    have h0 : Real.sqrt ((c - 2) / 8) ^ 2 = (c - 2) / 8 := Real.sq_sqrt (by linarith)
    exact_mod_cast h0
  have hb_sq : ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 = (c : ℂ) / 4 := by
    have h0 : (Real.sqrt c / 2) ^ 2 = c / 4 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
      norm_num
    exact_mod_cast h0
  ext k
  rcases p54_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [invariantMap4_apply_zero]
    simp only [p54_xSaddle, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - -((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (((Real.sqrt c / 2 : ℝ) : ℂ) - 0) ^ 2 - (0 - ((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2
        = 4 * ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ^ 2 - 2 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by
          ring
      _ = 4 * (((c - 2 : ℝ) : ℂ) / 8) - 2 * ((c : ℂ) / 4) := by rw [ha_sq, hb_sq]
      _ = -1 := by push_cast; ring
  · rw [invariantMap4_apply_one]
    simp only [p54_xSaddle, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (-((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (0 - -((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 - (((Real.sqrt c / 2 : ℝ) : ℂ) - 0) ^ 2 -
          (0 - 0) ^ 2
        = 4 * ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ^ 2 - 2 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by
          ring
      _ = 4 * (((c - 2 : ℝ) : ℂ) / 8) - 2 * ((c : ℂ) / 4) := by rw [ha_sq, hb_sq]
      _ = -1 := by push_cast; ring
  · rw [invariantMap4_apply_two]
    simp only [p54_xSaddle, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - -((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (-((Real.sqrt c / 2 : ℝ) : ℂ) - 0) ^ 2 - (0 - -((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2
        = 4 * ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ^ 2 - 2 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by
          ring
      _ = 4 * (((c - 2 : ℝ) : ℂ) / 8) - 2 * ((c : ℂ) / 4) := by rw [ha_sq, hb_sq]
      _ = -1 := by push_cast; ring
  · rw [invariantMap4_apply_three]
    simp only [p54_xSaddle, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (((Real.sqrt c / 2 : ℝ) : ℂ) - -((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2 - (0 - 0) ^ 2
        = -4 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by ring
      _ = -4 * ((c : ℂ) / 4) := by rw [hb_sq]
      _ = -(c : ℂ) := by ring
  · rw [invariantMap4_apply_four]
    simp only [p54_xSaddle, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (-((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - -((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2 -
          (((Real.sqrt c / 2 : ℝ) : ℂ) - -((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2
        = -4 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by ring
      _ = -4 * ((c : ℂ) / 4) := by rw [hb_sq]
      _ = -(c : ℂ) := by ring
  · rw [invariantMap4_apply_five]
    simp only [p54_xSaddle, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - -((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (((Real.sqrt c / 2 : ℝ) : ℂ) - 0) ^ 2 - (0 - -((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2
        = 4 * ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ^ 2 - 2 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by
          ring
      _ = 4 * (((c - 2 : ℝ) : ℂ) / 8) - 2 * ((c : ℂ) / 4) := by rw [ha_sq, hb_sq]
      _ = -1 := by push_cast; ring

private def p54_zSaddlePert (c : ℝ) (π : Equiv.Perm (Fin 4)) (ε : ℝ) :
    Fin 4 → Fin 4 → ℂ :=
  fun i =>
    p54_xSaddle c i +
      ![-Complex.I * (ε : ℂ) * (((3 : ℝ) - ((π.symm i).val : ℝ) : ℝ) : ℂ), 0, 0, 0]

private lemma p54_xSaddle_im_zero (c : ℝ) (i μ : Fin 4) :
    (p54_xSaddle c i μ).im = 0 := by
  fin_cases i <;> fin_cases μ <;> simp [p54_xSaddle]

private lemma p54_zSaddlePert_mem_perm_forwardTube {c : ℝ} (π : Equiv.Perm (Fin 4))
    {ε : ℝ} (hε : 0 < ε) :
    (p54_zSaddlePert c π ε ∘ π) ∈ forward_tube_n 4 := by
  intro j hj
  let d : Fin 4 → ℂ := p54_zSaddlePert c π ε (π j) - p54_zSaddlePert c π ε (π ⟨j.val + 1, hj⟩)
  have him0 : -(d 0).im = ε := by
    dsimp [d, p54_zSaddlePert]
    have hx1 : (p54_xSaddle c (π j) 0).im = 0 := p54_xSaddle_im_zero c (π j) 0
    have hx2 : (p54_xSaddle c (π ⟨j.val + 1, hj⟩) 0).im = 0 :=
      p54_xSaddle_im_zero c (π ⟨j.val + 1, hj⟩) 0
    change -((p54_xSaddle c (π j) 0 +
          -Complex.I * (ε : ℂ) * (((3 : ℝ) - ((π.symm (π j)).val : ℝ) : ℝ) : ℂ)) -
        (p54_xSaddle c (π ⟨j.val + 1, hj⟩) 0 +
          -Complex.I * (ε : ℂ) * (((3 : ℝ) - ((π.symm (π ⟨j.val + 1, hj⟩)).val : ℝ) : ℝ) : ℂ))).im =
      ε
    rw [π.symm_apply_apply, π.symm_apply_apply]
    simp only [Complex.sub_im, Complex.add_im, hx1, hx2, zero_add]
    simp only [Nat.cast_add, Nat.cast_one, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_one]
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have him1 : -(d 1).im = 0 := by
    dsimp [d, p54_zSaddlePert]
    simp [p54_xSaddle_im_zero c (π j) 1, p54_xSaddle_im_zero c (π ⟨j.val + 1, hj⟩) 1]
  have him2 : -(d 2).im = 0 := by
    dsimp [d, p54_zSaddlePert]
    simp [p54_xSaddle_im_zero c (π j) 2, p54_xSaddle_im_zero c (π ⟨j.val + 1, hj⟩) 2]
  have him3 : -(d 3).im = 0 := by
    dsimp [d, p54_zSaddlePert]
    simp [p54_xSaddle_im_zero c (π j) 3, p54_xSaddle_im_zero c (π ⟨j.val + 1, hj⟩) 3]
  refine ⟨?_, ?_⟩
  · change 0 < -(d 0).im
    rw [him0]
    exact hε
  · rw [minkowskiInner_explicit]
    change (-(d 0).im) * (-(d 0).im) - (-(d 1).im) * (-(d 1).im) -
        (-(d 2).im) * (-(d 2).im) - (-(d 3).im) * (-(d 3).im) > 0
    rw [him0, him1, him2, him3]
    nlinarith [sq_pos_of_pos hε]

theorem symOppNeg4_mem_closure_perm_extendedTube {c : ℝ} (hc : 2 ≤ c)
    (π : Equiv.Perm (Fin 4)) :
    symOppNeg4 c ∈ closure (permInv4 π ⁻¹' invariantExtendedTube4) := by
  let seq : ℕ → Fin 6 → ℂ := fun n => invariantMap4 (p54_zSaddlePert c π (1 / ((n : ℝ) + 1)))
  have hmem : ∀ n : ℕ, seq n ∈ permInv4 π ⁻¹' invariantExtendedTube4 := by
    intro n
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hfwd := p54_zSaddlePert_mem_perm_forwardTube (c := c) π hε
    have hext := forward_tube_subset_extended_tube_n 4 hfwd
    change permInv4 π (invariantMap4 (p54_zSaddlePert c π (1 / ((n : ℝ) + 1)))) ∈
      invariantExtendedTube4
    rw [← invariantMap4_perm]
    exact ⟨_, hext, rfl⟩
  have htend_cfg : Filter.Tendsto (fun n : ℕ => p54_zSaddlePert c π (1 / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 (p54_xSaddle c)) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro μ
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rcases p54_fin4_cases μ with rfl | rfl | rfl | rfl
    · have h0 : Filter.Tendsto (fun n : ℕ => p54_xSaddle c i 0 +
          (-Complex.I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) *
            (((3 : ℝ) - ((π.symm i).val : ℝ) : ℝ) : ℂ)))
          Filter.atTop (𝓝 (p54_xSaddle c i 0 +
            (-Complex.I * ((0 : ℝ) : ℂ) * (((3 : ℝ) - ((π.symm i).val : ℝ) : ℝ) : ℂ)))) :=
        tendsto_const_nhds.add ((tendsto_const_nhds.mul
          (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv)).mul tendsto_const_nhds)
      simpa [p54_zSaddlePert] using h0
    · simp only [p54_zSaddlePert, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        add_zero]
      exact tendsto_const_nhds
    · simp only [p54_zSaddlePert, Pi.add_apply, Matrix.cons_val, add_zero]
      exact tendsto_const_nhds
    · simp only [p54_zSaddlePert, Pi.add_apply, Matrix.cons_val, add_zero]
      exact tendsto_const_nhds
  have htend : Filter.Tendsto seq Filter.atTop (𝓝 (symOppNeg4 c)) := by
    rw [← p54_invariantMap4_xSaddle hc]
    exact continuous_invariantMap4.continuousAt.tendsto.comp htend_cfg
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

theorem symOppNeg4_mem_iInter_closure_branch {c : ℝ} (hc : 2 ≤ c) :
    symOppNeg4 c ∈ ⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k) :=
  Set.mem_iInter.mpr fun k => symOppNeg4_mem_closure_perm_extendedTube hc (permChainFour k)

theorem symOppNeg4_mem_common_boundary_of_four_le {c : ℝ} (hc : 4 ≤ c) :
    symOppNeg4 c ∈
      (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4 :=
  ⟨symOppNeg4_mem_iInter_closure_branch (by linarith),
    symOppNeg4_notMem_invariantPermutedTube4_of_four_le hc⟩

theorem w5Phase4_zero_mem_common_boundary :
    w5Phase4 0 ∈
      (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4 := by
  rw [← symOppNeg4_five_eq_w5Phase4_zero]
  exact symOppNeg4_mem_common_boundary_of_four_le (by norm_num)

theorem negRealBadWitness4_mem_common_boundary :
    negRealBadWitness4 ∈
      (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4 := by
  rw [← symOppNeg4_hundred_eq_negRealBadWitness4]
  exact symOppNeg4_mem_common_boundary_of_four_le (by norm_num)

def spectatorEmbed4 (V Wspec : Fin 3 → ℂ) : Fin 6 → ℂ :=
  ![V 0, V 1, Wspec 0, V 2, Wspec 1, Wspec 2]

lemma continuous_spectatorEmbed4 : Continuous (Function.uncurry spectatorEmbed4) := by
  refine continuous_pi fun k => ?_
  rcases p54_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 0
    exact (continuous_apply 0).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 1
    exact (continuous_apply 1).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.2 0
    exact (continuous_apply 0).comp continuous_snd
  · change Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.1 2
    exact (continuous_apply 2).comp continuous_fst
  · change Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.2 1
    exact (continuous_apply 1).comp continuous_snd
  · change Continuous fun p : (Fin 3 → ℂ) × (Fin 3 → ℂ) => p.2 2
    exact (continuous_apply 2).comp continuous_snd

lemma subtupleInv4_three_spectatorEmbed4 (V Wspec : Fin 3 → ℂ) :
    subtupleInv4 3 (spectatorEmbed4 V Wspec) = V := by
  ext k
  rcases p54_fin3_cases k with rfl | rfl | rfl <;> rfl

private def p54_naiveSliceInt : Fin 6 → ℤ := ![-5, -5, -1, -5, -25, -1]

private def p54_naiveGramQuadInt (f : Fin 6 → ℤ) (a b c : ℤ) : ℤ :=
  a ^ 2 * f 0 + b ^ 2 * f 1 + c ^ 2 * f 2 +
    a * b * (f 3 - f 0 - f 1) +
    b * c * (f 4 - f 1 - f 2) +
    a * c * (f 5 - f 3 - f 4 + f 1)

private lemma p54_naive_all12 (k : Fin 12) :
    0 ≤ p54_naiveGramQuadInt
      (fun j => p54_naiveSliceInt (permPairIdx4 (permChainFour k) j)) 1 0 1 ∨
    0 ≤ p54_naiveGramQuadInt
      (fun j => p54_naiveSliceInt (permPairIdx4 (permChainFour k) j)) 0 2 1 ∨
    0 ≤ p54_naiveGramQuadInt
      (fun j => p54_naiveSliceInt (permPairIdx4 (permChainFour k) j)) 0 1 2 ∨
    0 ≤ p54_naiveGramQuadInt
      (fun j => p54_naiveSliceInt (permPairIdx4 (permChainFour k) j)) 2 1 0 := by
  fin_cases k <;> decide

private lemma p54_naive_branch {W : Fin 6 → ℂ} (h_eq : (5 : ℝ) • W =
      ![((p54_naiveSliceInt 0 : ℤ) : ℂ), ((p54_naiveSliceInt 1 : ℤ) : ℂ),
        ((p54_naiveSliceInt 2 : ℤ) : ℂ), ((p54_naiveSliceInt 3 : ℤ) : ℂ),
        ((p54_naiveSliceInt 4 : ℤ) : ℂ), ((p54_naiveSliceInt 5 : ℤ) : ℂ)])
    {k : Fin 12} (hbr : permInv4 (permChainFour k) W ∈ invariantExtendedTube4) : False := by
  have h5 : (5 : ℝ) • permInv4 (permChainFour k) W =
      fun j => ((p54_naiveSliceInt (permPairIdx4 (permChainFour k) j) : ℤ) : ℂ) := by
    ext j
    have hj := congrFun h_eq (permPairIdx4 (permChainFour k) j)
    change (5 : ℂ) * W (permPairIdx4 (permChainFour k) j) = _
    change (5 : ℂ) * W (permPairIdx4 (permChainFour k) j) = _ at hj
    rw [hj]
    rcases p54_fin6_cases (permPairIdx4 (permChainFour k) j) with h | h | h | h | h | h <;>
      rw [h] <;> rfl
  have hbr5 : ((5 : ℝ) • permInv4 (permChainFour k) W) ∈ invariantExtendedTube4 :=
    invariantExtendedTube4_pos_smul (by norm_num) hbr
  have hq : ∀ (a b c : ℤ), 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 < a + b + c →
      0 ≤ p54_naiveGramQuadInt
        (fun j => p54_naiveSliceInt (permPairIdx4 (permChainFour k) j)) a b c →
      False := by
    intro a b c ha hb hc hs hge
    have hnot := gramQuadForm4_notMem_nonnegRealRay_of_mem_invariantExtendedTube4 hbr5
      (by exact_mod_cast ha : (0 : ℝ) ≤ (a : ℝ))
      (by exact_mod_cast hb : (0 : ℝ) ≤ (b : ℝ))
      (by exact_mod_cast hc : (0 : ℝ) ≤ (c : ℝ))
      (by exact_mod_cast hs : (0 : ℝ) < (a : ℝ) + (b : ℝ) + (c : ℝ))
    have hval : gramQuadForm4 ((5 : ℝ) • permInv4 (permChainFour k) W) (a : ℝ) (b : ℝ) (c : ℝ) =
        ((p54_naiveGramQuadInt (fun j => p54_naiveSliceInt (permPairIdx4 (permChainFour k) j))
          a b c : ℤ) : ℂ) := by
      rw [h5]
      dsimp [gramQuadForm4, p54_naiveGramQuadInt]
      push_cast
      ring
    rw [hval] at hnot
    exact hnot ⟨Complex.ofReal_im _, by exact_mod_cast hge⟩
  rcases p54_naive_all12 k with h1 | h2 | h3 | h4
  · exact hq 1 0 1 zero_le_one le_rfl zero_le_one (by norm_num) h1
  · exact hq 0 2 1 le_rfl (by norm_num) zero_le_one (by norm_num) h2
  · exact hq 0 1 2 le_rfl zero_le_one (by norm_num) (by norm_num) h3
  · exact hq 2 1 0 (by norm_num) zero_le_one le_rfl (by norm_num) h4

theorem naive_fixed_slice_nogo :
    ![(-1 : ℂ), -1, -1] ∈ jostNegOctant3 ∧
    ![(-1 : ℂ), -1, -1] ∈ invariantPermutedTube3 ∧
    ∃ Wspec ∈ jostNegOctant3,
      spectatorEmbed4 ![-1, -1, -1] Wspec ∈ threeSubtupleInv4 ∧
      spectatorEmbed4 ![-1, -1, -1] Wspec ∉ invariantPermutedTube4 := by
  have hj1 : ![-1, -1, -1] ∈ jostNegOctant3 := by
    intro k
    fin_cases k <;> simp
  have hp1 : ![-1, -1, -1] ∈ invariantPermutedTube3 := by
    simpa using negReal_triple_mem_invariantPermutedTube3 (a := -1) (b := -1) (c := -1)
      (by norm_num) (by norm_num) (by norm_num)
  let Wspec : Fin 3 → ℂ := ![(-(1 / 5 : ℝ) : ℂ), (-5 : ℂ), (-(1 / 5 : ℝ) : ℂ)]
  have hWs_jost : Wspec ∈ jostNegOctant3 := by
    intro k
    rcases p54_fin3_cases k with rfl | rfl | rfl
    · simp only [Wspec, Matrix.cons_val_zero]; norm_num
    · simp only [Wspec, Matrix.cons_val_one]; norm_num
    · simp only [Wspec, Matrix.cons_val]; norm_num
  have h_sub : spectatorEmbed4 ![-1, -1, -1] Wspec ∈ threeSubtupleInv4 := by
    intro m
    rcases p54_fin4_cases m with rfl | rfl | rfl | rfl
    · have heq : subtupleInv4 0 (spectatorEmbed4 ![-1, -1, -1] Wspec) =
          ![((-1 : ℝ) : ℂ), ((-(1 / 5 : ℝ) : ℝ) : ℂ), ((-5 : ℝ) : ℂ)] := by
        ext k
        rcases p54_fin3_cases k with rfl | rfl | rfl <;>
          simp [subtupleInv4, spectatorEmbed4, Wspec]
      rw [heq]
      exact negReal_triple_mem_invariantPermutedTube3 (a := -1) (b := -(1 / 5 : ℝ)) (c := -5)
        (by norm_num) (by norm_num) (by norm_num)
    · have heq : subtupleInv4 1 (spectatorEmbed4 ![-1, -1, -1] Wspec) =
          ![((-(1 / 5 : ℝ) : ℝ) : ℂ), ((-(1 / 5 : ℝ) : ℝ) : ℂ), ((-1 : ℝ) : ℂ)] := by
        ext k
        rcases p54_fin3_cases k with rfl | rfl | rfl <;>
          simp [subtupleInv4, spectatorEmbed4, Wspec]
      rw [heq]
      exact negReal_triple_mem_invariantPermutedTube3 (a := -(1 / 5 : ℝ)) (b := -(1 / 5 : ℝ))
        (c := -1) (by norm_num) (by norm_num) (by norm_num)
    · have heq : subtupleInv4 2 (spectatorEmbed4 ![-1, -1, -1] Wspec) =
          ![((-(1 / 5 : ℝ) : ℝ) : ℂ), ((-1 : ℝ) : ℂ), ((-5 : ℝ) : ℂ)] := by
        ext k
        rcases p54_fin3_cases k with rfl | rfl | rfl <;>
          simp [subtupleInv4, spectatorEmbed4, Wspec]
      rw [heq]
      exact negReal_triple_mem_invariantPermutedTube3 (a := -(1 / 5 : ℝ)) (b := -1) (c := -5)
        (by norm_num) (by norm_num) (by norm_num)
    · rw [subtupleInv4_three_spectatorEmbed4]
      exact hp1
  have h_not : spectatorEmbed4 ![-1, -1, -1] Wspec ∉ invariantPermutedTube4 := by
    rw [invariantPermutedTube4_eq_union_twelve_branches]
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨k, hk⟩
    have h5 : (5 : ℝ) • spectatorEmbed4 ![-1, -1, -1] Wspec =
        ![((p54_naiveSliceInt 0 : ℤ) : ℂ), ((p54_naiveSliceInt 1 : ℤ) : ℂ),
          ((p54_naiveSliceInt 2 : ℤ) : ℂ), ((p54_naiveSliceInt 3 : ℤ) : ℂ),
          ((p54_naiveSliceInt 4 : ℤ) : ℂ), ((p54_naiveSliceInt 5 : ℤ) : ℂ)] := by
      ext j
      rcases p54_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [spectatorEmbed4, Wspec, p54_naiveSliceInt, Complex.real_smul]
      · simp [spectatorEmbed4, Wspec, p54_naiveSliceInt, Complex.real_smul]
      · simp [spectatorEmbed4, Wspec, p54_naiveSliceInt, Complex.real_smul]
      · simp [spectatorEmbed4, Wspec, p54_naiveSliceInt, Complex.real_smul]
      · simp [spectatorEmbed4, Wspec, p54_naiveSliceInt, Complex.real_smul]; norm_num
      · simp [spectatorEmbed4, Wspec, p54_naiveSliceInt, Complex.real_smul]
    exact p54_naive_branch h5 hk
  exact ⟨hj1, hp1, Wspec, hWs_jost, h_sub, h_not⟩

noncomputable def csqrtC (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log z)

lemma csqrtC_eq_I_mul_cutSqrt_neg (z : ℂ) : csqrtC z = Complex.I * cutSqrt (-z) := by
  dsimp [csqrtC, cutSqrt]
  have h1 : (1 / 2 : ℂ) * Complex.log z = Complex.log (-(-z)) / 2 := by
    rw [neg_neg]
    ring
  rw [h1]
  calc Complex.exp (Complex.log (-(-z)) / 2)
      = -(Complex.I * Complex.I) * Complex.exp (Complex.log (-(-z)) / 2) := by
        rw [Complex.I_mul_I]
        ring
    _ = Complex.I * (-Complex.I * Complex.exp (Complex.log (-(-z)) / 2)) := by ring

lemma csqrtC_sq {z : ℂ} (hz : z ≠ 0) : csqrtC z ^ 2 = z := by
  dsimp [csqrtC]
  rw [sq, ← Complex.exp_add]
  have h1 : (1 / 2 : ℂ) * Complex.log z + (1 / 2 : ℂ) * Complex.log z = Complex.log z := by ring
  rw [h1, Complex.exp_log hz]

lemma csqrtC_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (csqrtC z).re := by
  rw [csqrtC_eq_I_mul_cutSqrt_neg]
  have hre : (Complex.I * cutSqrt (-z)).re = -(cutSqrt (-z)).im := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  rw [hre]
  have hnot : -z ∉ nonnegRealRay := by
    rw [notMem_nonnegRealRay_iff_neg_mem_slitPlane, neg_neg]
    exact hz
  exact cutSqrt_neg_im_pos hnot

lemma csqrtC_ne_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) : csqrtC z ≠ 0 := by
  intro h0
  have hre := csqrtC_re_pos hz
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

lemma csqrtC_eq_of_sq_eq {z r : ℂ} (hz : z ∈ Complex.slitPlane) (hr : 0 < r.re)
    (hsq : r ^ 2 = z) : csqrtC z = r := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hprod : (csqrtC z - r) * (csqrtC z + r) = 0 := by
    calc (csqrtC z - r) * (csqrtC z + r) = csqrtC z ^ 2 - r ^ 2 := by ring
      _ = z - z := by rw [csqrtC_sq hz0, hsq]
      _ = 0 := sub_self z
  rcases mul_eq_zero.mp hprod with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · have hpos : 0 < (csqrtC z + r).re := by
      rw [Complex.add_re]
      exact add_pos (csqrtC_re_pos hz) hr
    rw [hadd, Complex.zero_re] at hpos
    exact False.elim (lt_irrefl 0 hpos)

lemma csqrtC_one : csqrtC 1 = 1 :=
  csqrtC_eq_of_sq_eq (Or.inl (by simp)) (by simp) (by norm_num)

lemma differentiableAt_csqrtC {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ csqrtC z :=
  ((Complex.differentiableAt_log hz).const_mul (1 / 2 : ℂ)).cexp

lemma continuousAt_csqrtC {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt csqrtC z :=
  (differentiableAt_csqrtC hz).continuousAt

lemma csqrtC_re_ge_sqrt_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Real.sqrt z.re ≤ (csqrtC z).re := by
  have hz_slit : z ∈ Complex.slitPlane := Or.inl hz
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have hr_pos : 0 < (csqrtC z).re := csqrtC_re_pos hz_slit
  have hsq : csqrtC z ^ 2 = z := csqrtC_sq hz0
  have hre : (csqrtC z).re ^ 2 - (csqrtC z).im ^ 2 = z.re := by
    have h := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using h
  have hle : z.re ≤ (csqrtC z).re ^ 2 := by linarith [sq_nonneg (csqrtC z).im]
  calc Real.sqrt z.re ≤ Real.sqrt ((csqrtC z).re ^ 2) := Real.sqrt_le_sqrt hle
    _ = (csqrtC z).re := Real.sqrt_sq hr_pos.le

lemma abs_csqrtC_im_le_of_one_le_re {z : ℂ} (hz : 1 ≤ z.re) :
    |(csqrtC z).im| ≤ |z.im| := by
  have hz_pos : 0 < z.re := lt_of_lt_of_le zero_lt_one hz
  have hz_slit : z ∈ Complex.slitPlane := Or.inl hz_pos
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have hge1 : 1 ≤ (csqrtC z).re := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt z.re := Real.sqrt_le_sqrt hz
      _ ≤ (csqrtC z).re := csqrtC_re_ge_sqrt_of_re_pos hz_pos
  have him : 2 * (csqrtC z).re * (csqrtC z).im = z.im := by
    have h := congrArg Complex.im (csqrtC_sq hz0)
    simp only [sq, Complex.mul_im] at h
    linarith
  have h2re : 2 ≤ 2 * (csqrtC z).re := by linarith
  have hmul : 2 * |(csqrtC z).im| ≤ (2 * (csqrtC z).re) * |(csqrtC z).im| :=
    mul_le_mul_of_nonneg_right h2re (abs_nonneg _)
  have habs_eq : (2 * (csqrtC z).re) * |(csqrtC z).im| = |z.im| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ 2 * (csqrtC z).re), ← abs_mul, him]
  linarith [hmul, habs_eq, abs_nonneg (csqrtC z).im]

def gramDet3 (V : Fin 3 → ℂ) : ℂ :=
  V 0 * V 1 - ((V 2 - V 0 - V 1) / 2) ^ 2

lemma differentiable_gramDet3 : Differentiable ℂ gramDet3 := by
  have hd0 : Differentiable ℂ (fun V : Fin 3 → ℂ => V 0) := differentiable_apply 0
  have hd1 : Differentiable ℂ (fun V : Fin 3 → ℂ => V 1) := differentiable_apply 1
  have hd2 : Differentiable ℂ (fun V : Fin 3 → ℂ => V 2) := differentiable_apply 2
  have heq : gramDet3 =
      fun V : Fin 3 → ℂ => V 0 * V 1 - ((V 2 - V 0 - V 1) * (2 : ℂ)⁻¹) ^ 2 := by
    ext V
    dsimp [gramDet3]
    ring
  rw [heq]
  exact (hd0.mul hd1).sub (((hd2.sub hd0).sub hd1).mul (differentiable_const ((2 : ℂ)⁻¹)) |>.pow 2)

lemma continuous_gramDet3 : Continuous gramDet3 :=
  differentiable_gramDet3.continuous

private lemma p54_gramDet3_perm_triple (V : Fin 3 → ℂ) {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    gramDet3 ![V a, V b, V c] = gramDet3 V := by
  dsimp [gramDet3]
  rcases p54_fin3_cases a with rfl | rfl | rfl <;>
    rcases p54_fin3_cases b with rfl | rfl | rfl <;>
      rcases p54_fin3_cases c with rfl | rfl | rfl <;>
        first | exact False.elim (hab rfl) | exact False.elim (hbc rfl) |
          exact False.elim (hac rfl) | ring

lemma gramDet3_permInv3 (π : Equiv.Perm (Fin 3)) (V : Fin 3 → ℂ) :
    gramDet3 (permInv3 π V) = gramDet3 V := by
  let a : Fin 3 := π (0 + 2) + 1
  let b : Fin 3 := π (1 + 2) + 1
  let c : Fin 3 := π (2 + 2) + 1
  have hab : a ≠ b := by
    intro h
    have hpi : π (0 + 2) = π (1 + 2) := by
      calc π (0 + 2) = a - 1 := by simp [a]
        _ = b - 1 := by rw [h]
        _ = π (1 + 2) := by simp [b]
    exact absurd (π.injective hpi) (by decide)
  have hbc : b ≠ c := by
    intro h
    have hpi : π (1 + 2) = π (2 + 2) := by
      calc π (1 + 2) = b - 1 := by simp [b]
        _ = c - 1 := by rw [h]
        _ = π (2 + 2) := by simp [c]
    exact absurd (π.injective hpi) (by decide)
  have hac : a ≠ c := by
    intro h
    have hpi : π (0 + 2) = π (2 + 2) := by
      calc π (0 + 2) = a - 1 := by simp [a]
        _ = c - 1 := by rw [h]
        _ = π (2 + 2) := by simp [c]
    exact absurd (π.injective hpi) (by decide)
  have h_eq : permInv3 π V = ![V a, V b, V c] := by
    ext k
    rcases p54_fin3_cases k with rfl | rfl | rfl <;> rfl
  rw [h_eq]
  exact p54_gramDet3_perm_triple V hab hbc hac

private def p54_liftPerm34 (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun i := if h : i.val < 3 then ⟨(π ⟨i.val, h⟩).val, by omega⟩ else 3
  invFun i := if h : i.val < 3 then ⟨(π.symm ⟨i.val, h⟩).val, by omega⟩ else 3
  left_inv i := by
    by_cases h : i.val < 3
    · have hpi : (⟨(π ⟨i.val, h⟩).val, by omega⟩ : Fin 4).val < 3 := (π ⟨i.val, h⟩).isLt
      simp only [dite_eq_left h, dite_eq_left hpi, Fin.eta, Equiv.symm_apply_apply]
    · have hi3 : i = 3 := Fin.ext (by omega)
      subst hi3
      have hnot : ¬ (3 : Fin 4).val < 3 := by decide
      dsimp only
      rw [dite_eq_right hnot, dite_eq_right hnot]
  right_inv i := by
    by_cases h : i.val < 3
    · have hpi : (⟨(π.symm ⟨i.val, h⟩).val, by omega⟩ : Fin 4).val < 3 :=
        (π.symm ⟨i.val, h⟩).isLt
      simp only [dite_eq_left h, dite_eq_left hpi, Fin.eta, Equiv.apply_symm_apply]
    · have hi3 : i = 3 := Fin.ext (by omega)
      subst hi3
      have hnot : ¬ (3 : Fin 4).val < 3 := by decide
      dsimp only
      rw [dite_eq_right hnot, dite_eq_right hnot]

private lemma p54_liftPerm34_three (π : Equiv.Perm (Fin 3)) :
    p54_liftPerm34 π 3 = 3 := by
  dsimp [p54_liftPerm34]

private lemma p54_liftPerm34_symm_three (π : Equiv.Perm (Fin 3)) :
    (p54_liftPerm34 π).symm 3 = 3 := by
  change (p54_liftPerm34 π).invFun 3 = 3
  dsimp [p54_liftPerm34]

private lemma p54_liftPerm34_symm_apply_lt (π : Equiv.Perm (Fin 3)) {i : Fin 4}
    (hi : i.val < 3) :
    (p54_liftPerm34 π).symm i = (⟨(π.symm ⟨i.val, hi⟩).val, by omega⟩ : Fin 4) := by
  change (p54_liftPerm34 π).invFun i = _
  dsimp [p54_liftPerm34]
  exact dite_eq_left hi

private lemma p54_liftPerm34_symm_cycTriple4 (π : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (p54_liftPerm34 π).symm (cycTriple4 3 k) = cycTriple4 3 (π⁻¹ k) := by
  rcases p54_fin3_cases k with rfl | rfl | rfl
  · rw [p54_liftPerm34_symm_apply_lt π (by decide : (cycTriple4 3 0).val < 3)]
    change (⟨(π.symm 0).val, _⟩ : Fin 4) = cycTriple4 3 (π.symm 0)
    rcases p54_fin3_cases (π.symm 0) with h0 | h0 | h0 <;> simp [h0, cycTriple4]
  · rw [p54_liftPerm34_symm_apply_lt π (by decide : (cycTriple4 3 1).val < 3)]
    change (⟨(π.symm 1).val, _⟩ : Fin 4) = cycTriple4 3 (π.symm 1)
    rcases p54_fin3_cases (π.symm 1) with h0 | h0 | h0 <;> simp [h0, cycTriple4]
  · rw [p54_liftPerm34_symm_apply_lt π (by decide : (cycTriple4 3 2).val < 3)]
    change (⟨(π.symm 2).val, _⟩ : Fin 4) = cycTriple4 3 (π.symm 2)
    rcases p54_fin3_cases (π.symm 2) with h0 | h0 | h0 <;> simp [h0, cycTriple4]

private lemma p54_permInv3_inv_cancel (π : Equiv.Perm (Fin 3)) (V : Fin 3 → ℂ) :
    permInv3 π⁻¹ (permInv3 π V) = V := by
  ext k
  dsimp [permInv3]
  have h12 : ∀ x : Fin 3, x + 1 + 2 = x := fun x => by
    rcases p54_fin3_cases x with rfl | rfl | rfl <;> decide
  have h21 : ∀ x : Fin 3, x + 2 + 1 = x := fun x => by
    rcases p54_fin3_cases x with rfl | rfl | rfl <;> decide
  rw [h12, Equiv.apply_symm_apply, h21]

lemma p54_liftPerm34_permutedTube {π : Equiv.Perm (Fin 3)} {V : Fin 3 → ℂ} {C : ℂ}
    {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ extended_tube_n 4)
    (hsub : subtupleInv4 3 (invariantMap4 z) = permInv3 π V)
    (hc2 : invariantMap4 z 2 = C) (hc4 : invariantMap4 z 4 = C) (hc5 : invariantMap4 z 5 = C) :
    spectatorEmbed4 V ![C, C, C] ∈ invariantPermutedTube4 := by
  let σ : Equiv.Perm (Fin 4) := p54_liftPerm34 π
  let w : Fin 4 → Fin 4 → ℂ := z ∘ σ.symm
  have hw_pet : w ∈ permutedExtendedTube 4 := by
    refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
    have hcomp : w ∘ σ = z := by
      ext i μ
      simp [w]
    change w ∘ σ ∈ extended_tube_n 4
    rwa [hcomp]
  have hw_inv : invariantMap4 w = spectatorEmbed4 V ![C, C, C] := by
    have h3 : subtupleInv4 3 (invariantMap4 w) = V := by
      rw [← invariantMap3_cycTriple4 3 w]
      have hcomp3 : w ∘ cycTriple4 3 = (z ∘ cycTriple4 3) ∘ (π⁻¹ : Equiv.Perm (Fin 3)) := by
        ext k μ
        change z (σ.symm (cycTriple4 3 k)) μ = z (cycTriple4 3 (π⁻¹ k)) μ
        rw [p54_liftPerm34_symm_cycTriple4]
      rw [hcomp3, invariantMap3_perm, invariantMap3_cycTriple4, hsub, p54_permInv3_inv_cancel]
    have h_edge : ∀ j : Fin 4, j ≠ 3 → complexMinkowskiSq (w j - w 3) = C := by
      intro j hj
      change complexMinkowskiSq (z (σ.symm j) - z (σ.symm 3)) = C
      rw [p54_liftPerm34_symm_three]
      have hne3 : σ.symm j ≠ 3 := by
        intro h
        apply hj
        calc j = σ (σ.symm j) := (σ.apply_symm_apply j).symm
          _ = σ 3 := by rw [h]
          _ = 3 := p54_liftPerm34_three π
      rcases p54_fin4_cases (σ.symm j) with h0 | h0 | h0 | h0
      · rw [h0]; exact hc5
      · rw [h0]; exact hc4
      · rw [h0]; exact hc2
      · exact False.elim (hne3 h0)
    ext k
    rcases p54_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact congrFun h3 0
    · exact congrFun h3 1
    · exact h_edge 2 (by decide)
    · exact congrFun h3 2
    · exact h_edge 1 (by decide)
    · exact h_edge 0 (by decide)
  rw [← hw_inv]
  exact ⟨w, hw_pet, rfl⟩

lemma p54_isOpen_forward_light_cone : IsOpen forward_light_cone := by
  have h1 : IsOpen {x : Fin 4 → ℝ | x 0 > 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen {x : Fin 4 → ℝ | minkowskiInner x x > 0} := by
    have hcont : Continuous (fun x : Fin 4 → ℝ => minkowskiInner x x) := by
      have heq : (fun x : Fin 4 → ℝ => minkowskiInner x x) =
          fun x => x 0 * x 0 - x 1 * x 1 - x 2 * x 2 - x 3 * x 3 := funext fun x =>
        minkowskiInner_explicit x x
      rw [heq]
      have hc (k : Fin 4) : Continuous (fun x : Fin 4 → ℝ => x k * x k) :=
        (continuous_apply k).mul (continuous_apply k)
      exact (((hc 0).sub (hc 1)).sub (hc 2)).sub (hc 3)
    exact isOpen_lt continuous_const hcont
  exact h1.inter h2

private lemma p54_complexLorentz_smul_sub (Λ : SpecialSpecialComplexLorentzGroup)
    (u v : Fin 4 → ℂ) : Λ • (u - v) = Λ • u - Λ • v := by
  change Λ.val.val *ᵥ (u - v) = Λ.val.val *ᵥ u - Λ.val.val *ᵥ v
  exact Matrix.mulVec_sub Λ.val.val u v

private lemma p54_complex_boost_z_smul (θ : ℝ) (v : Fin 4 → ℂ) :
    complex_boost_z_sscl θ • v = complex_boost_z θ *ᵥ v := rfl

private lemma p54_complex_boost_z_mulVec (θ : ℝ) (v : Fin 4 → ℂ) :
    complex_boost_z θ *ᵥ v =
      ![(Real.cos θ : ℂ) * v 0 + (-Complex.I * Real.sin θ) * v 3,
        v 1, v 2,
        (-Complex.I * Real.sin θ) * v 0 + (Real.cos θ : ℂ) * v 3] := by
  ext μ
  rcases p54_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [Matrix.mulVec, dotProduct, complex_boost_z, Fin.sum_univ_four, add_comm, mul_comm]

private lemma p54_minkowski_cone_bound {y₀ y₁ y₃ b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hy₀ : b₁ + b₂ + 2 < y₀) (hy₁ : |y₁| ≤ b₁) (hy₃ : |y₃| ≤ b₂) :
    0 < y₀ ∧ y₀ * y₀ - y₁ * y₁ - 0 * 0 - y₃ * y₃ > 0 := by
  have hb12 : 0 ≤ b₁ + b₂ + 2 := by linarith [hb₁, hb₂]
  have hy0_pos : 0 < y₀ := by linarith
  have hy1_sq : y₁ * y₁ ≤ b₁ ^ 2 := by
    have := abs_le.mp hy₁
    nlinarith
  have hy3_sq : y₃ * y₃ ≤ b₂ ^ 2 := by
    have := abs_le.mp hy₃
    nlinarith
  have hy0_sq : (b₁ + b₂ + 2) ^ 2 < y₀ * y₀ := by nlinarith
  refine ⟨hy0_pos, ?_⟩
  nlinarith

private lemma p54_exists_boost3_flc {α B M : ℝ} {p0 p1 : ℂ}
    (hB_ge1 : 1 ≤ B) (hsin_pos : 0 < Real.sin α)
    (hM1 : 4 * B ^ 2 + 2 ≤ M)
    (hM2 : 2 * ((3 * B + 2 * B ^ 2 + 2) / Real.sin α) ^ 2 + 2 ≤ M)
    (hp0_leB : ‖p0‖ ≤ B) (hp1_leB : ‖p1‖ ≤ B) :
    ∃ r : ℂ, r ^ 2 = (M : ℂ) + (p0 ^ 2 - p1 ^ 2) ∧
      (fun k => -((complex_boost_z_sscl α • (0 - ![p0, p1, 0, -r])) k).im) ∈
        forward_light_cone := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  let cM : ℂ := (M : ℂ) + (p0 ^ 2 - p1 ^ 2)
  have hp_sq_norm : ‖p0 ^ 2 - p1 ^ 2‖ ≤ 2 * B ^ 2 := by
    calc ‖p0 ^ 2 - p1 ^ 2‖ ≤ ‖p0 ^ 2‖ + ‖p1 ^ 2‖ := norm_sub_le _ _
      _ = ‖p0‖ ^ 2 + ‖p1‖ ^ 2 := by rw [norm_pow, norm_pow]
      _ ≤ B ^ 2 + B ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hp0_leB 2)
          (pow_le_pow_left₀ (norm_nonneg _) hp1_leB 2)
      _ = 2 * B ^ 2 := by ring
  have hcM_re : M / 2 ≤ cM.re := by
    have hre0 : |(p0 ^ 2 - p1 ^ 2).re| ≤ ‖p0 ^ 2 - p1 ^ 2‖ := Complex.abs_re_le_norm _
    have hre1 : -‖p0 ^ 2 - p1 ^ 2‖ ≤ (p0 ^ 2 - p1 ^ 2).re := by
      linarith [(abs_le.mp hre0).1]
    have heq_re : cM.re = M + (p0 ^ 2 - p1 ^ 2).re := by simp [cM]
    linarith [heq_re, hp_sq_norm, hre1, hM1]
  have hcM_re_ge1 : 1 ≤ cM.re := by
    have hB0 : 0 ≤ B ^ 2 := sq_nonneg B
    linarith [hcM_re, hM1, hB0]
  have hcM_re_pos : 0 < cM.re := lt_of_lt_of_le zero_lt_one hcM_re_ge1
  have hcM_im : |cM.im| ≤ 2 * B ^ 2 := by
    have heq : cM.im = (p0 ^ 2 - p1 ^ 2).im := by simp [cM]
    rw [heq]
    exact (Complex.abs_im_le_norm _).trans hp_sq_norm
  let r : ℂ := csqrtC cM
  have hr_sq : r ^ 2 = cM := csqrtC_sq (Complex.slitPlane_ne_zero (Or.inl hcM_re_pos))
  have hr_re : Real.sqrt (M / 2) ≤ r.re :=
    le_trans (Real.sqrt_le_sqrt hcM_re) (csqrtC_re_ge_sqrt_of_re_pos hcM_re_pos)
  have hr_im : |r.im| ≤ 2 * B ^ 2 :=
    (abs_csqrtC_im_le_of_one_le_re hcM_re_ge1).trans hcM_im
  refine ⟨r, hr_sq, ?_⟩
  let w₃ : Fin 4 → ℂ := ![p0, p1, 0, -r]
  let Λ : SpecialSpecialComplexLorentzGroup := complex_boost_z_sscl α
  have hnegw₃ : (0 - w₃) = ![-p0, -p1, 0, r] := by
    ext μ
    rcases p54_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [w₃]
  have hmv : Λ • (0 - w₃) =
      ![(Real.cos α : ℂ) * (-p0) + (-Complex.I * Real.sin α) * r,
        -p1, 0,
        (-Complex.I * Real.sin α) * (-p0) + (Real.cos α : ℂ) * r] := by
    rw [p54_complex_boost_z_smul, hnegw₃, p54_complex_boost_z_mulVec]
    ext μ
    rcases p54_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  let y : Fin 4 → ℝ := fun k => -((Λ • (0 - w₃)) k).im
  have hy0_eq : y 0 = Real.cos α * p0.im + Real.sin α * r.re := by
    change -((Λ • (0 - w₃)) 0).im = _
    rw [hmv]
    simp only [Matrix.cons_val_zero, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    ring
  have hy1_eq : y 1 = p1.im := by
    change -((Λ • (0 - w₃)) 1).im = _
    rw [hmv]
    simp
  have hy2_eq : y 2 = 0 := by
    change -((Λ • (0 - w₃)) 2).im = _
    rw [hmv]
    simp
  have hy3_eq : y 3 = -Real.sin α * p0.re - Real.cos α * r.im := by
    change -((Λ • (0 - w₃)) 3).im = _
    rw [hmv]
    simp only [Matrix.cons_val, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    ring
  have hcos_abs : |Real.cos α| ≤ 1 := Real.abs_cos_le_one α
  have hsin_abs : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
  have hp0re_abs : |p0.re| ≤ B := (Complex.abs_re_le_norm _).trans hp0_leB
  have hp0im_abs : |p0.im| ≤ B := (Complex.abs_im_le_norm _).trans hp0_leB
  have hp1im_abs : |p1.im| ≤ B := (Complex.abs_im_le_norm _).trans hp1_leB
  have h_sqrt_gt : (3 * B + 2 * B ^ 2 + 2) / Real.sin α < Real.sqrt (M / 2) := by
    have hdiv_nonneg : 0 ≤ (3 * B + 2 * B ^ 2 + 2) / Real.sin α := by positivity
    have hsq_lt : ((3 * B + 2 * B ^ 2 + 2) / Real.sin α) ^ 2 < M / 2 := by linarith
    calc (3 * B + 2 * B ^ 2 + 2) / Real.sin α
        = Real.sqrt (((3 * B + 2 * B ^ 2 + 2) / Real.sin α) ^ 2) :=
          (Real.sqrt_sq hdiv_nonneg).symm
      _ < Real.sqrt (M / 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have h_sin_sqrt : 3 * B + 2 * B ^ 2 + 2 < Real.sin α * r.re := by
    have h1 : 3 * B + 2 * B ^ 2 + 2 < Real.sin α * Real.sqrt (M / 2) := by
      have h1' := (div_lt_iff₀ hsin_pos).mp h_sqrt_gt
      linarith [h1', mul_comm (Real.sqrt (M / 2)) (Real.sin α)]
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hr_re hsin_pos.le)
  have hcos_im_abs : |Real.cos α * p0.im| ≤ B := by
    rw [abs_mul]
    calc |Real.cos α| * |p0.im|
        ≤ 1 * B := mul_le_mul hcos_abs hp0im_abs (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  have hy0_gt : 2 * B + 2 * B ^ 2 + 2 < y 0 := by
    have hlb : -B ≤ Real.cos α * p0.im := (abs_le.mp hcos_im_abs).1
    linarith [hy0_eq, hlb, h_sin_sqrt]
  have hy1_abs : |y 1| ≤ B := by rw [hy1_eq]; exact hp1im_abs
  have hy3_abs : |y 3| ≤ B + 2 * B ^ 2 := by
    rw [hy3_eq]
    have h_t1 : |-Real.sin α * p0.re| ≤ B := by
      rw [neg_mul, abs_neg, abs_mul]
      calc |Real.sin α| * |p0.re| ≤ 1 * B :=
            mul_le_mul hsin_abs hp0re_abs (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    have h_t2 : |Real.cos α * r.im| ≤ 2 * B ^ 2 := by
      rw [abs_mul]
      calc |Real.cos α| * |r.im| ≤ 1 * (2 * B ^ 2) :=
            mul_le_mul hcos_abs hr_im (abs_nonneg _) zero_le_one
        _ = 2 * B ^ 2 := one_mul _
    exact (abs_sub _ _).trans (add_le_add h_t1 h_t2)
  have hy0_gt' : B + (B + 2 * B ^ 2) + 2 < y 0 := by linarith [hy0_gt]
  have hcone := @p54_minkowski_cone_bound (y 0) (y 1) (y 3) B (B + 2 * B ^ 2)
    hB_pos.le (by positivity : 0 ≤ B + 2 * B ^ 2) hy0_gt' hy1_abs hy3_abs
  refine ⟨hcone.1, ?_⟩
  rw [minkowskiInner_explicit]
  change y 0 * y 0 - y 1 * y 1 - y 2 * y 2 - y 3 * y 3 > 0
  rw [hy2_eq]
  exact hcone.2

lemma p54_exists_spectatorSlice_local {V₀ : Fin 3 → ℂ}
    (hV0 : V₀ ∈ invariantExtendedTube3) (hdet0 : gramDet3 V₀ ≠ 0) :
    ∃ ρ > 0, ∃ M₀ > 0, ∀ M : ℝ, M₀ ≤ M → ∀ V ∈ Metric.ball V₀ ρ,
      spectatorEmbed4 V ![-(M : ℂ), -(M : ℂ), -(M : ℂ)] ∈ invariantExtendedTube4 := by
  have h11 : V₀ ∈ invariantTube11D3 := invariantExtendedTube3_eq_invariantTube11D3 ▸ hV0
  rcases h11 with ⟨ζ₁₀, ζ₂₀, ξ₁₀, ξ₂₀, hζ₁₀, hζ₂₀, hξ₁₀, hξ₂₀, hW0, hW1, hW2⟩
  have hζ₁₀_ne : ζ₁₀ ≠ 0 := fun h => by
    rw [h, Complex.zero_im, neg_zero] at hζ₁₀
    exact lt_irrefl 0 hζ₁₀
  have hζ₂₀_ne : ζ₂₀ ≠ 0 := fun h => by
    rw [h, Complex.zero_im, neg_zero] at hζ₂₀
    exact lt_irrefl 0 hζ₂₀
  let u₀ : ℂ := ζ₁₀ * ξ₂₀ - ζ₂₀ * ξ₁₀
  have hu0_sq : u₀ ^ 2 = -4 * gramDet3 V₀ := by
    dsimp [u₀, gramDet3]
    rw [hW0, hW1, hW2]
    ring
  have hu0_ne : u₀ ≠ 0 := by
    intro h
    rw [h, sq, zero_mul] at hu0_sq
    apply hdet0
    calc gramDet3 V₀ = -(-4 * gramDet3 V₀) / 4 := by ring
      _ = -(0) / 4 := by rw [← hu0_sq]
      _ = 0 := by ring
  let S : (Fin 3 → ℂ) → ℂ := fun V => V 2 - V 0 - V 1
  let q : (Fin 3 → ℂ) → ℂ := fun V => (S V ^ 2 - 4 * V 0 * V 1) / u₀ ^ 2
  let u : (Fin 3 → ℂ) → ℂ := fun V => u₀ * csqrtC (q V)
  let ζ₂ : (Fin 3 → ℂ) → ℂ := fun V => V 0 / ζ₁₀
  let ξ₂ : (Fin 3 → ℂ) → ℂ := fun V => (S V + u V) / (2 * ζ₁₀)
  let ξ₁ : (Fin 3 → ℂ) → ℂ := fun V => (S V - u V) / (2 * ζ₂ V)
  let d₁ : (Fin 3 → ℂ) → Fin 4 → ℂ :=
    fun V => ![(ζ₁₀ + ζ₂ V) / 2, (ζ₁₀ - ζ₂ V) / 2, 0, 0]
  let d₂ : (Fin 3 → ℂ) → Fin 4 → ℂ :=
    fun V => ![(ξ₁ V + ξ₂ V) / 2, (ξ₁ V - ξ₂ V) / 2, 0, 0]
  let Δ : (Fin 3 → ℂ) → ℂ := fun V => d₁ V 0 * d₂ V 1 - d₁ V 1 * d₂ V 0
  let p₀ : (Fin 3 → ℂ) → ℂ :=
    fun V => (d₂ V 1 * (V 2 - V 1) - d₁ V 1 * V 1) / (2 * Δ V)
  let p₁ : (Fin 3 → ℂ) → ℂ :=
    fun V => (d₂ V 0 * (V 2 - V 1) - d₁ V 0 * V 1) / (2 * Δ V)
  have hS0 : S V₀ = ζ₁₀ * ξ₂₀ + ζ₂₀ * ξ₁₀ := by
    dsimp [S]
    rw [hW0, hW1, hW2]
    ring
  have hq0 : q V₀ = 1 := by
    dsimp [q]
    have hnum : S V₀ ^ 2 - 4 * V₀ 0 * V₀ 1 = u₀ ^ 2 := by
      dsimp [u₀]
      rw [hS0, hW0, hW1]
      ring
    rw [hnum, div_self (pow_ne_zero 2 hu0_ne)]
  have hu0_val : u V₀ = u₀ := by
    dsimp [u]
    rw [hq0, csqrtC_one, mul_one]
  have hζ₂0 : ζ₂ V₀ = ζ₂₀ := by
    dsimp [ζ₂]
    rw [hW0]
    field_simp [hζ₁₀_ne]
  have hξ₂0 : ξ₂ V₀ = ξ₂₀ := by
    dsimp [ξ₂]
    rw [hS0, hu0_val]
    dsimp [u₀]
    field_simp [hζ₁₀_ne]
    ring
  have hξ₁0 : ξ₁ V₀ = ξ₁₀ := by
    dsimp [ξ₁]
    rw [hS0, hu0_val, hζ₂0]
    dsimp [u₀]
    field_simp [hζ₂₀_ne]
    ring
  have hΔ0 : Δ V₀ = -u₀ / 2 := by
    dsimp [Δ, d₁, d₂]
    rw [hζ₂0, hξ₁0, hξ₂0]
    dsimp [u₀]
    ring
  have hΔ0_ne : Δ V₀ ≠ 0 := by
    rw [hΔ0]
    exact div_ne_zero (neg_ne_zero.mpr hu0_ne) (by norm_num)
  have hS_cont : Continuous S :=
    ((continuous_apply 2).sub (continuous_apply 0)).sub (continuous_apply 1)
  have hq_cont : Continuous q :=
    (((hS_cont.pow 2).sub ((continuous_const.mul (continuous_apply 0)).mul
      (continuous_apply 1))).div_const _)
  have hu_cont : ContinuousAt u V₀ :=
    continuousAt_const.mul ((continuousAt_csqrtC (by rw [hq0]; exact Or.inl zero_lt_one)).comp
      hq_cont.continuousAt)
  have hζ₂_cont : Continuous ζ₂ :=
    (continuous_apply (0 : Fin 3) : Continuous (fun V : Fin 3 → ℂ => V 0)).div_const ζ₁₀
  have hξ₂_cont : ContinuousAt ξ₂ V₀ :=
    (hS_cont.continuousAt.add hu_cont).div_const (2 * ζ₁₀)
  have hξ₁_cont : ContinuousAt ξ₁ V₀ :=
    (hS_cont.continuousAt.sub hu_cont).div
      (hζ₂_cont.continuousAt.const_mul 2)
      (mul_ne_zero (by norm_num) (by rw [hζ₂0]; exact hζ₂₀_ne))
  have hd₁_cont : Continuous d₁ := by
    refine continuous_pi fun k => ?_
    rcases p54_fin4_cases k with rfl | rfl | rfl | rfl
    · exact (continuous_const.add hζ₂_cont).div_const 2
    · exact (continuous_const.sub hζ₂_cont).div_const 2
    · exact continuous_const
    · exact continuous_const
  have hd₂_cont : ContinuousAt d₂ V₀ := by
    refine continuousAt_pi.mpr fun k => ?_
    rcases p54_fin4_cases k with rfl | rfl | rfl | rfl
    · exact (hξ₁_cont.add hξ₂_cont).div_const 2
    · exact (hξ₁_cont.sub hξ₂_cont).div_const 2
    · exact continuousAt_const
    · exact continuousAt_const
  have hΔ_cont : ContinuousAt Δ V₀ := by
    have hd₁_at : ContinuousAt d₁ V₀ := hd₁_cont.continuousAt
    have h0 : ContinuousAt (fun v : Fin 4 → ℂ => v 0) (d₁ V₀) :=
      (continuous_apply (0 : Fin 4) : Continuous (fun v : Fin 4 → ℂ => v 0)).continuousAt
    have h1 : ContinuousAt (fun v : Fin 4 → ℂ => v 1) (d₁ V₀) :=
      (continuous_apply (1 : Fin 4) : Continuous (fun v : Fin 4 → ℂ => v 1)).continuousAt
    have h0' : ContinuousAt (fun v : Fin 4 → ℂ => v 0) (d₂ V₀) :=
      (continuous_apply (0 : Fin 4) : Continuous (fun v : Fin 4 → ℂ => v 0)).continuousAt
    have h1' : ContinuousAt (fun v : Fin 4 → ℂ => v 1) (d₂ V₀) :=
      (continuous_apply (1 : Fin 4) : Continuous (fun v : Fin 4 → ℂ => v 1)).continuousAt
    exact ((h0.comp hd₁_at).mul (h1'.comp hd₂_cont)).sub ((h1.comp hd₁_at).mul (h0'.comp hd₂_cont))
  have hp₀_cont : ContinuousAt p₀ V₀ := by
    have hnum : ContinuousAt (fun V => d₂ V 1 * (V 2 - V 1) - d₁ V 1 * V 1) V₀ :=
      (((continuous_apply (1 : Fin 4) : Continuous (fun v : Fin 4 → ℂ => v 1)).continuousAt.comp
          hd₂_cont).mul
        ((continuous_apply (2 : Fin 3) : Continuous (fun V : Fin 3 → ℂ => V 2)).continuousAt.sub
          (continuous_apply (1 : Fin 3) : Continuous (fun V : Fin 3 → ℂ => V 1)).continuousAt)).sub
        (((continuous_apply (1 : Fin 4) : Continuous (fun v : Fin 4 → ℂ => v 1)).continuousAt.comp
            hd₁_cont.continuousAt).mul
          (continuous_apply (1 : Fin 3) : Continuous (fun V : Fin 3 → ℂ => V 1)).continuousAt)
    exact hnum.div (hΔ_cont.const_mul 2) (mul_ne_zero (by norm_num) hΔ0_ne)
  have hp₁_cont : ContinuousAt p₁ V₀ := by
    have hnum : ContinuousAt (fun V => d₂ V 0 * (V 2 - V 1) - d₁ V 0 * V 1) V₀ :=
      (((continuous_apply (0 : Fin 4) : Continuous (fun v : Fin 4 → ℂ => v 0)).continuousAt.comp
          hd₂_cont).mul
        ((continuous_apply (2 : Fin 3) : Continuous (fun V : Fin 3 → ℂ => V 2)).continuousAt.sub
          (continuous_apply (1 : Fin 3) : Continuous (fun V : Fin 3 → ℂ => V 1)).continuousAt)).sub
        (((continuous_apply (0 : Fin 4) : Continuous (fun v : Fin 4 → ℂ => v 0)).continuousAt.comp
            hd₁_cont.continuousAt).mul
          (continuous_apply (1 : Fin 3) : Continuous (fun V : Fin 3 → ℂ => V 1)).continuousAt)
    exact hnum.div (hΔ_cont.const_mul 2) (mul_ne_zero (by norm_num) hΔ0_ne)
  let b₁ : ℝ × (Fin 3 → ℂ) → Fin 4 → ℝ :=
    fun pr k => -((complex_boost_z pr.1 *ᵥ d₁ pr.2) k).im
  let b₂ : ℝ × (Fin 3 → ℂ) → Fin 4 → ℝ :=
    fun pr k => -((complex_boost_z pr.1 *ᵥ d₂ pr.2) k).im
  have hb_cont : ∀ {g : (Fin 3 → ℂ) → Fin 4 → ℂ}, ContinuousAt g V₀ →
      ContinuousAt (fun pr : ℝ × (Fin 3 → ℂ) =>
        fun k => -((complex_boost_z pr.1 *ᵥ g pr.2) k).im) (0, V₀) := by
    intro g hg
    refine continuousAt_pi.mpr fun k => ?_
    have heq : (fun pr : ℝ × (Fin 3 → ℂ) =>
        -((complex_boost_z pr.1 *ᵥ g pr.2) k).im) =
        fun pr => -(![
          (Real.cos pr.1 : ℂ) * g pr.2 0 + (-Complex.I * Real.sin pr.1) * g pr.2 3,
          g pr.2 1, g pr.2 2,
          (-Complex.I * Real.sin pr.1) * g pr.2 0 + (Real.cos pr.1 : ℂ) * g pr.2 3] k).im := by
      ext pr
      rw [p54_complex_boost_z_mulVec]
    rw [heq]
    have hcos : ContinuousAt (fun pr : ℝ × (Fin 3 → ℂ) => (Real.cos pr.1 : ℂ)) (0, V₀) :=
      (Complex.continuous_ofReal.comp Real.continuous_cos).continuousAt.comp
        continuousAt_fst
    have hsin : ContinuousAt (fun pr : ℝ × (Fin 3 → ℂ) =>
        (-Complex.I * (Real.sin pr.1 : ℂ))) (0, V₀) :=
      (continuousAt_const.mul ((Complex.continuous_ofReal.comp
        Real.continuous_sin).continuousAt.comp continuousAt_fst))
    let hg_at : ContinuousAt (fun pr : ℝ × (Fin 3 → ℂ) => g pr.2) ((0 : ℝ), V₀) :=
      hg.comp (continuousAt_snd : ContinuousAt (@Prod.snd ℝ (Fin 3 → ℂ)) ((0 : ℝ), V₀))
    have hg_snd : ∀ j : Fin 4, ContinuousAt (fun pr : ℝ × (Fin 3 → ℂ) => g pr.2 j) (0, V₀) :=
      fun j => (continuous_apply j : Continuous (fun v : Fin 4 → ℂ => v j)).continuousAt.comp hg_at
    rcases p54_fin4_cases k with rfl | rfl | rfl | rfl
    · exact Complex.continuous_im.continuousAt.comp
        ((hcos.mul (hg_snd 0)).add (hsin.mul (hg_snd 3))) |>.neg
    · exact Complex.continuous_im.continuousAt.comp (hg_snd 1) |>.neg
    · exact Complex.continuous_im.continuousAt.comp (hg_snd 2) |>.neg
    · exact Complex.continuous_im.continuousAt.comp
        ((hsin.mul (hg_snd 0)).add (hcos.mul (hg_snd 3))) |>.neg
  have hb₁_0 : b₁ (0, V₀) ∈ forward_light_cone := by
    have hcb : complex_boost_z 0 = 1 := by
      ext i j
      rcases p54_fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases p54_fin4_cases j with rfl | rfl | rfl | rfl <;>
          simp [complex_boost_z]
    have heq : b₁ (0, V₀) = fun k => -(d₁ V₀ k).im := by
      ext k
      dsimp [b₁]
      rw [hcb, Matrix.one_mulVec]
    rw [heq]
    have him0 : -((d₁ V₀ 0).im) = (-ζ₁₀.im + -ζ₂₀.im) / 2 := by
      simp [d₁, hζ₂0, Complex.add_im]
      ring
    have him1 : -((d₁ V₀ 1).im) = (-ζ₁₀.im - -ζ₂₀.im) / 2 := by
      simp [d₁, hζ₂0, Complex.sub_im]
      ring
    refine ⟨?_, ?_⟩
    · linarith [him0, hζ₁₀, hζ₂₀]
    · rw [minkowskiInner_explicit]
      have h2 : -(d₁ V₀ 2).im = 0 := by simp [d₁]
      have h3 : -(d₁ V₀ 3).im = 0 := by simp [d₁]
      rw [h2, h3, him0, him1]
      nlinarith [hζ₁₀, hζ₂₀]
  have hb₂_0 : b₂ (0, V₀) ∈ forward_light_cone := by
    have hcb : complex_boost_z 0 = 1 := by
      ext i j
      rcases p54_fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases p54_fin4_cases j with rfl | rfl | rfl | rfl <;>
          simp [complex_boost_z]
    have heq : b₂ (0, V₀) = fun k => -(d₂ V₀ k).im := by
      ext k
      dsimp [b₂]
      rw [hcb, Matrix.one_mulVec]
    rw [heq]
    have him0 : -((d₂ V₀ 0).im) = (-ξ₁₀.im + -ξ₂₀.im) / 2 := by
      simp [d₂, hξ₁0, hξ₂0, Complex.add_im]
      ring
    have him1 : -((d₂ V₀ 1).im) = (-ξ₁₀.im - -ξ₂₀.im) / 2 := by
      simp [d₂, hξ₁0, hξ₂0, Complex.sub_im]
      ring
    refine ⟨?_, ?_⟩
    · linarith [him0, hξ₁₀, hξ₂₀]
    · rw [minkowskiInner_explicit]
      have h2 : -(d₂ V₀ 2).im = 0 := by simp [d₂]
      have h3 : -(d₂ V₀ 3).im = 0 := by simp [d₂]
      rw [h2, h3, him0, him1]
      nlinarith [hξ₁₀, hξ₂₀]
  have hnb₁ : {pr : ℝ × (Fin 3 → ℂ) | b₁ pr ∈ forward_light_cone ∧
      b₂ pr ∈ forward_light_cone} ∈ nhds (0, V₀) := by
    have h1 := (hb_cont hd₁_cont.continuousAt).preimage_mem_nhds
      (p54_isOpen_forward_light_cone.mem_nhds hb₁_0)
    have h2 := (hb_cont hd₂_cont).preimage_mem_nhds
      (p54_isOpen_forward_light_cone.mem_nhds hb₂_0)
    exact Filter.inter_mem h1 h2
  obtain ⟨δb, hδb_pos, hδb⟩ := Metric.mem_nhds_iff.mp hnb₁
  have hnq : {V : Fin 3 → ℂ | 0 < (q V).re} ∈ nhds V₀ :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (Complex.continuous_re.comp hq_cont)).mem_nhds
      (by change (0 : ℝ) < (q V₀).re; rw [hq0]; simp)
  have hnv0 : {V : Fin 3 → ℂ | V 0 ≠ 0} ∈ nhds V₀ :=
    (continuous_apply 0).continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds (by rw [hW0]; exact mul_ne_zero hζ₁₀_ne hζ₂₀_ne))
  have hnbd0 : {V : Fin 3 → ℂ | ‖p₀ V‖ < ‖p₀ V₀‖ + 1} ∈ nhds V₀ :=
    (continuous_norm.continuousAt.comp hp₀_cont).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (lt_add_one _))
  have hnbd1 : {V : Fin 3 → ℂ | ‖p₁ V‖ < ‖p₁ V₀‖ + 1} ∈ nhds V₀ :=
    (continuous_norm.continuousAt.comp hp₁_cont).preimage_mem_nhds
      (isOpen_Iio.mem_nhds (lt_add_one _))
  have hn_all := Filter.inter_mem hnq (Filter.inter_mem hnv0 (Filter.inter_mem hnbd0 hnbd1))
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.mem_nhds_iff.mp hn_all
  let ρ : ℝ := min δb ρ₀
  have hρ_pos : 0 < ρ := lt_min hδb_pos hρ₀_pos
  let α : ℝ := min (δb / 2) (Real.pi / 4)
  have hα_pos : 0 < α := lt_min (half_pos hδb_pos) (by positivity)
  have hα_lt_δ : α < δb := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδb_pos)
  have hα_le_pi4 : α ≤ Real.pi / 4 := min_le_right _ _
  have hα_lt_pi : α < Real.pi := lt_of_le_of_lt hα_le_pi4 (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  let B : ℝ := max 1 (max (‖p₀ V₀‖ + 1) (‖p₁ V₀‖ + 1))
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  let M₀ : ℝ := max (4 * B ^ 2 + 2) (2 * ((3 * B + 2 * B ^ 2 + 2) / Real.sin α) ^ 2 + 2)
  have hM₀_pos : 0 < M₀ := by
    have : 0 < 4 * B ^ 2 + 2 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨ρ, hρ_pos, M₀, hM₀_pos, fun M hM V hV => ?_⟩
  have hV_δb : dist V V₀ < δb := lt_of_lt_of_le (Metric.mem_ball.mp hV) (min_le_left _ _)
  have hV_ρ₀ : V ∈ Metric.ball V₀ ρ₀ := lt_of_lt_of_le (Metric.mem_ball.mp hV) (min_le_right _ _)
  obtain ⟨hq_re, hV0_ne, hp0_bd, hp1_bd⟩ := hρ₀ hV_ρ₀
  have hp0_leB : ‖p₀ V‖ ≤ B :=
    le_trans hp0_bd.le (le_trans (le_max_left _ _) (le_max_right _ _))
  have hp1_leB : ‖p₁ V‖ ≤ B :=
    le_trans hp1_bd.le (le_trans (le_max_right _ _) (le_max_right _ _))
  have hαV_mem : (α, V) ∈ Metric.ball ((0 : ℝ), V₀) δb := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact max_lt hα_lt_δ hV_δb
  obtain ⟨hb1_cone, hb2_cone⟩ := hδb hαV_mem
  have hq_slit : q V ∈ Complex.slitPlane := Or.inl hq_re
  have hu_sq : u V ^ 2 = S V ^ 2 - 4 * V 0 * V 1 := by
    dsimp [u]
    rw [mul_pow, csqrtC_sq (Complex.slitPlane_ne_zero hq_slit)]
    dsimp [q]
    field_simp [hu0_ne]
  have hu_ne : u V ≠ 0 := mul_ne_zero hu0_ne (csqrtC_ne_zero hq_slit)
  have hζ₂_ne : ζ₂ V ≠ 0 := div_ne_zero hV0_ne hζ₁₀_ne
  have hζ₁₂ : ζ₁₀ * ζ₂ V = V 0 := by
    dsimp [ζ₂]
    field_simp [hζ₁₀_ne]
  have hξ₁₂ : ξ₁ V * ξ₂ V = V 1 := by
    dsimp [ξ₁, ξ₂]
    have hnum : (S V - u V) * (S V + u V) = 4 * V 0 * V 1 := by
      calc (S V - u V) * (S V + u V) = S V ^ 2 - u V ^ 2 := by ring
        _ = S V ^ 2 - (S V ^ 2 - 4 * V 0 * V 1) := by rw [hu_sq]
        _ = 4 * V 0 * V 1 := by ring
    have h4ne : (4 : ℂ) * V 0 ≠ 0 := mul_ne_zero (by norm_num) hV0_ne
    calc ((S V - u V) / (2 * ζ₂ V)) * ((S V + u V) / (2 * ζ₁₀))
        = ((S V - u V) * (S V + u V)) / (4 * (ζ₁₀ * ζ₂ V)) := by ring
      _ = ((4 * V 0) * V 1) / (4 * V 0) := by rw [hnum, hζ₁₂]
      _ = V 1 := mul_div_cancel_left₀ _ h4ne
  have hsum12 : (ζ₁₀ + ξ₁ V) * (ζ₂ V + ξ₂ V) = V 2 := by
    have hcross : ζ₁₀ * ξ₂ V + ζ₂ V * ξ₁ V = S V := by
      dsimp [ξ₂, ξ₁]
      field_simp [hζ₁₀_ne, hζ₂_ne]
      ring
    calc (ζ₁₀ + ξ₁ V) * (ζ₂ V + ξ₂ V)
        = ζ₁₀ * ζ₂ V + ξ₁ V * ξ₂ V + (ζ₁₀ * ξ₂ V + ζ₂ V * ξ₁ V) := by ring
      _ = V 0 + V 1 + S V := by rw [hζ₁₂, hξ₁₂, hcross]
      _ = V 2 := by dsimp [S]; ring
  have hΔ_eq : Δ V = -u V / 2 := by
    have hdiff_cross : ζ₂ V * ξ₁ V - ζ₁₀ * ξ₂ V = -u V := by
      dsimp [ξ₁, ξ₂]
      field_simp [hζ₁₀_ne, hζ₂_ne]
      ring
    calc Δ V = d₁ V 0 * d₂ V 1 - d₁ V 1 * d₂ V 0 := rfl
      _ = ((ζ₁₀ + ζ₂ V) / 2) * ((ξ₁ V - ξ₂ V) / 2) -
            ((ζ₁₀ - ζ₂ V) / 2) * ((ξ₁ V + ξ₂ V) / 2) := rfl
      _ = (ζ₂ V * ξ₁ V - ζ₁₀ * ξ₂ V) / 2 := by ring
      _ = -u V / 2 := by rw [hdiff_cross]
  have hΔ_ne : Δ V ≠ 0 := by
    rw [hΔ_eq]
    exact div_ne_zero (neg_ne_zero.mpr hu_ne) (by norm_num)
  obtain ⟨r, hr_sq, hboost3⟩ := p54_exists_boost3_flc hB_ge1 hsin_pos
    (le_trans (le_max_left _ _) hM) (le_trans (le_max_right _ _) hM) hp0_leB hp1_leB
  let w₃ : Fin 4 → ℂ := ![p₀ V, p₁ V, 0, -r]
  let Λ : SpecialSpecialComplexLorentzGroup := complex_boost_z_sscl α
  let w₀ : Fin 4 → Fin 4 → ℂ := ![d₁ V + d₂ V, d₂ V, 0, w₃]
  let z : Fin 4 → Fin 4 → ℂ := Λ • w₀
  have hz_fwd : z ∈ forward_tube_n 4 := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · have hsub : z 0 - z 1 = Λ • d₁ V := by
        dsimp [z]
        rw [← p54_complexLorentz_smul_sub]
        have hd : w₀ 0 - w₀ 1 = d₁ V := by ext μ; simp [w₀]
        rw [hd]
      change (fun k => -((z 0 - z 1) k).im) ∈ forward_light_cone
      rw [hsub]
      exact hb1_cone
    · have hsub : z 1 - z 2 = Λ • d₂ V := by
        dsimp [z]
        rw [← p54_complexLorentz_smul_sub]
        have hd : w₀ 1 - w₀ 2 = d₂ V := by ext μ; simp [w₀]
        rw [hd]
      change (fun k => -((z 1 - z 2) k).im) ∈ forward_light_cone
      rw [hsub]
      exact hb2_cone
    · have hsub : z 2 - z 3 = Λ • (0 - w₃) := by
        dsimp [z]
        rw [← p54_complexLorentz_smul_sub]
        have hd : w₀ 2 - w₀ 3 = 0 - w₃ := by ext μ; simp [w₀]
        rw [hd]
      change (fun k => -((z 2 - z 3) k).im) ∈ forward_light_cone
      rw [hsub]
      exact hboost3
  have hz_et : z ∈ extended_tube_n 4 := forward_tube_subset_extended_tube_n 4 hz_fwd
  have hw0_inv : invariantMap4 w₀ = spectatorEmbed4 V ![-(M : ℂ), -(M : ℂ), -(M : ℂ)] := by
    have hd1_sq : complexMinkowskiSq (d₁ V) = V 0 := by
      rw [complexMinkowskiSq_explicit]
      simp only [d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hζ₁₂]
      ring
    have hd2_sq : complexMinkowskiSq (d₂ V) = V 1 := by
      rw [complexMinkowskiSq_explicit]
      simp only [d₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hξ₁₂]
      ring
    have hd12_sq : complexMinkowskiSq (d₁ V + d₂ V) = V 2 := by
      rw [complexMinkowskiSq_explicit]
      simp only [d₁, d₂, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← hsum12]
      ring
    have hp_lin1 : 2 * (d₁ V 0 * p₀ V - d₁ V 1 * p₁ V) = V 2 - V 1 := by
      dsimp [p₀, p₁]
      field_simp [hΔ_ne]
      dsimp [Δ]
      ring
    have hp_lin2 : 2 * (d₂ V 0 * p₀ V - d₂ V 1 * p₁ V) = V 1 := by
      dsimp [p₀, p₁]
      field_simp [hΔ_ne]
      dsimp [Δ]
      ring
    have hw3_sq : p₀ V ^ 2 - p₁ V ^ 2 - r ^ 2 = -(M : ℂ) := by
      rw [hr_sq]
      ring
    ext k
    rcases p54_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [invariantMap4_apply_zero]
      have hd : w₀ 0 - w₀ 1 = d₁ V := by ext μ; simp [w₀]
      rw [hd, hd1_sq]
      simp [spectatorEmbed4]
    · rw [invariantMap4_apply_one]
      have hd : w₀ 1 - w₀ 2 = d₂ V := by ext μ; simp [w₀]
      rw [hd, hd2_sq]
      simp [spectatorEmbed4]
    · rw [invariantMap4_apply_two]
      have hd : w₀ 2 - w₀ 3 = -w₃ := by ext μ; simp [w₀]
      rw [hd, complexMinkowskiSq_neg, complexMinkowskiSq_explicit]
      simp only [w₃, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq]
      change p₀ V ^ 2 - p₁ V ^ 2 - 0 ^ 2 - r ^ 2 = -(M : ℂ)
      linear_combination hw3_sq
    · rw [invariantMap4_apply_three]
      have hd : w₀ 0 - w₀ 2 = d₁ V + d₂ V := by ext μ; simp [w₀]
      rw [hd, hd12_sq]
      simp [spectatorEmbed4]
    · rw [invariantMap4_apply_four]
      have hd : w₀ 1 - w₀ 3 = d₂ V - w₃ := by ext μ; simp [w₀]
      rw [hd, complexMinkowskiSq_explicit]
      have hz2 : d₂ V 2 = 0 := rfl
      have hz3 : d₂ V 3 = 0 := rfl
      have hw30 : w₃ 0 = p₀ V := rfl
      have hw31 : w₃ 1 = p₁ V := rfl
      have hw32 : w₃ 2 = 0 := rfl
      have hw33 : w₃ 3 = -r := rfl
      have hsub0 : (d₂ V - w₃) 0 = d₂ V 0 - p₀ V := by simp [hw30]
      have hsub1 : (d₂ V - w₃) 1 = d₂ V 1 - p₁ V := by simp [hw31]
      have hsub2 : (d₂ V - w₃) 2 = 0 := by simp [hz2, hw32]
      have hsub3 : (d₂ V - w₃) 3 = r := by simp [hz3, hw33]
      rw [hsub0, hsub1, hsub2, hsub3]
      have hd2_exp : d₂ V 0 ^ 2 - d₂ V 1 ^ 2 = V 1 := by
        have h := hd2_sq
        rw [complexMinkowskiSq_explicit] at h
        rw [hz2, hz3] at h
        linear_combination h
      change (d₂ V 0 - p₀ V) ^ 2 - (d₂ V 1 - p₁ V) ^ 2 - 0 ^ 2 - r ^ 2 = -(M : ℂ)
      linear_combination hd2_exp - hp_lin2 + hw3_sq
    · rw [invariantMap4_apply_five]
      have hd : w₀ 0 - w₀ 3 = d₁ V + d₂ V - w₃ := by ext μ; simp [w₀]
      rw [hd, complexMinkowskiSq_explicit]
      have hz12_2 : d₁ V 2 = 0 := rfl
      have hz12_3 : d₁ V 3 = 0 := rfl
      have hdz2_2 : d₂ V 2 = 0 := rfl
      have hdz2_3 : d₂ V 3 = 0 := rfl
      have hw30 : w₃ 0 = p₀ V := rfl
      have hw31 : w₃ 1 = p₁ V := rfl
      have hw32 : w₃ 2 = 0 := rfl
      have hw33 : w₃ 3 = -r := rfl
      have hsub0 : (d₁ V + d₂ V - w₃) 0 = d₁ V 0 + d₂ V 0 - p₀ V := by simp [hw30]
      have hsub1 : (d₁ V + d₂ V - w₃) 1 = d₁ V 1 + d₂ V 1 - p₁ V := by simp [hw31]
      have hsub2 : (d₁ V + d₂ V - w₃) 2 = 0 := by simp [hz12_2, hdz2_2, hw32]
      have hsub3 : (d₁ V + d₂ V - w₃) 3 = r := by simp [hz12_3, hdz2_3, hw33]
      rw [hsub0, hsub1, hsub2, hsub3]
      have hd12_exp : (d₁ V 0 + d₂ V 0) ^ 2 - (d₁ V 1 + d₂ V 1) ^ 2 = V 2 := by
        have h := hd12_sq
        rw [complexMinkowskiSq_explicit] at h
        have h2p : (d₁ V + d₂ V) 2 = 0 := by simp [hz12_2, hdz2_2]
        have h3p : (d₁ V + d₂ V) 3 = 0 := by simp [hz12_3, hdz2_3]
        have h0p : (d₁ V + d₂ V) 0 = d₁ V 0 + d₂ V 0 := rfl
        have h1p : (d₁ V + d₂ V) 1 = d₁ V 1 + d₂ V 1 := rfl
        rw [h0p, h1p, h2p, h3p] at h
        linear_combination h
      change (d₁ V 0 + d₂ V 0 - p₀ V) ^ 2 - (d₁ V 1 + d₂ V 1 - p₁ V) ^ 2 -
          0 ^ 2 - r ^ 2 = -(M : ℂ)
      linear_combination hd12_exp - hp_lin1 - hp_lin2 + hw3_sq
  have hz_inv : invariantMap4 z = spectatorEmbed4 V ![-(M : ℂ), -(M : ℂ), -(M : ℂ)] := by
    dsimp [z]
    rw [invariantMap4_lorentz_invariant, hw0_inv]
  exact ⟨z, hz_et, hz_inv⟩


end

end QFT
