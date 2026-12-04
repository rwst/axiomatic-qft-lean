import QFT.FreeField.Fock
import QFT.Envelope.Core.Basic.KWNecessary

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

theorem hartogsDiscMap3_center_sphere_mem_permutedExtendedTube {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    hartogsDiscMap3 (particleMixMap s zStar3) u ∈ permutedExtendedTube 3 := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
  have hcirc : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq u
    rw [hu_norm, one_pow, Complex.normSq_apply] at hns
    linarith [hns]
  have hx : |u.re| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg u.im], by nlinarith [sq_nonneg u.im]⟩
  have hy : |u.im| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg u.re], by nlinarith [sq_nonneg u.re]⟩
  by_cases hs_cut : 1 / 5 ≤ s
  · exact hartogs_sphere_branch1 hs1 hx hy (kw_Q_pos_R1 hcirc hs_cut hs1)
  · push Not at hs_cut
    have hs_le : s ≤ 1 / 5 := le_of_lt hs_cut
    by_cases hR2 : 0 ≤ 2 * u.im + u.re ∧ 1 ≤ 4 * u.im + 11 * s
    · exact hartogs_sphere_branch1 hs1 hx hy (kw_Q_pos_R2 hcirc hs0 hs_le hR2.1 hR2.2)
    · by_cases hR3 : 2 * u.im + u.re ≤ 0 ∧ 0 ≤ 5 * u.im - 9 * u.re
      · exact hartogs_sphere_branch0 hcirc hs0 hs_le hR3.1 hR3.2
      · obtain ⟨h5y9x, h4ys⟩ := circle_partition_complement hcirc hs0 hs_le hR2 hR3
        exact hartogs_sphere_branch2 hcirc hs0 hs_le h5y9x h4ys

theorem hartogsDiscMap3_center_half_closedBall_mem_extendedTube {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    hartogsDiscMap3 (particleMixMap (1 / 2) zStar3) u ∈ extended_tube_n 3 := by
  have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hu
  have hdisk : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    have hns := Complex.normSq_eq_norm_sq u
    have h_sq_le : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    rw [Complex.normSq_apply] at hns
    linarith [hns, h_sq_le]
  have hx : |u.re| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg u.im], by nlinarith [sq_nonneg u.im]⟩
  have hy : |u.im| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg u.re], by nlinarith [sq_nonneg u.re]⟩
  have hb01 := hartogs_W01_bounds le_rfl hx hy
  have hb12 := hartogs_W12_bounds le_rfl hx hy
  have hQ := kw_Q_pos_disc hdisk
  have hsq01 := hartogsDiscMap3_zStar3_sq01 (1 / 2) u
  have hsq12 := hartogsDiscMap3_zStar3_sq12 (1 / 2) u
  have hsq02 := hartogsDiscMap3_zStar3_sq02 (1 / 2) u
  have h1 := mem_extendedTube_of_mem_kwPositiveSet3 (π := 1) (z :=
      hartogsDiscMap3 (particleMixMap (1 / 2) zStar3) u) ?_
  · simpa using h1
  · dsimp [kwPositiveSet3]
    rw [hsq01, hsq12, hsq02]
    have hs01_re :
        -32 + 48 * (1 / 2 : ℝ) - 24 * (1 / 2 : ℝ) ^ 2 + (-7 + 13 * (1 / 2 : ℝ)) * u.re -
          (11 - 18 * (1 / 2 : ℝ)) * u.im = (-14 : ℝ) - u.re / 2 - 2 * u.im := by ring
    have hs01_im :
        60 - 90 * (1 / 2 : ℝ) + 45 * (1 / 2 : ℝ) ^ 2 + (11 - 18 * (1 / 2 : ℝ)) * u.re +
          (-7 + 13 * (1 / 2 : ℝ)) * u.im = (105 / 4 : ℝ) + 2 * u.re - u.im / 2 := by ring
    have hs12_re :
        -32 + 48 * (1 / 2 : ℝ) - 24 * (1 / 2 : ℝ) ^ 2 + (4 - 2 * (1 / 2 : ℝ)) * u.re -
          (-16 + 25 * (1 / 2 : ℝ)) * u.im = (-14 : ℝ) + 3 * u.re + 7 / 2 * u.im := by ring
    have hs12_im :
        60 - 90 * (1 / 2 : ℝ) + 45 * (1 / 2 : ℝ) ^ 2 + (-16 + 25 * (1 / 2 : ℝ)) * u.re +
          (4 - 2 * (1 / 2 : ℝ)) * u.im = (105 / 4 : ℝ) - 7 / 2 * u.re + 3 * u.im := by ring
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    rw [hs01_re, hs01_im, hs12_re, hs12_im]
    have hs_re :
        ((-14 : ℝ) - u.re / 2 - 2 * u.im) + (-14 + 3 * u.re + 7 / 2 * u.im) -
          (-32 + 16 * u.re - 4 * u.im) = (4 : ℝ) - 27 / 2 * u.re + 11 / 2 * u.im := by ring
    have hs_im :
        ((105 / 4 : ℝ) + 2 * u.re - u.im / 2) + (105 / 4 - 7 / 2 * u.re + 3 * u.im) -
          (60 + 4 * u.re + 16 * u.im) = (-15 / 2 : ℝ) - 11 / 2 * u.re - 27 / 2 * u.im := by ring
    have hb01' : (-14 : ℝ) - u.re / 2 - 2 * u.im < 0 ∧
        0 < (105 / 4 : ℝ) + 2 * u.re - u.im / 2 := by
      rw [← hs01_re, ← hs01_im]
      exact hb01
    have hb12' : (-14 : ℝ) + 3 * u.re + 7 / 2 * u.im < 0 ∧
        0 < (105 / 4 : ℝ) - 7 / 2 * u.re + 3 * u.im := by
      rw [← hs12_re, ← hs12_im]
      exact hb12
    refine ⟨hb01'.2, hb12'.2, ?_, ?_⟩
    · exact add_neg (mul_neg_of_neg_of_pos hb01'.1 hb12'.2) (mul_neg_of_pos_of_neg hb01'.2 hb12'.1)
    · rw [hs_re, hs_im]
      exact hQ

private lemma continuous_particleMixMap_comp {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {g : X → Fin 3 → Fin 4 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => particleMixMap (f x) (g x)) := by
  have h : Continuous (Function.uncurry particleMixMap ∘ fun x => (f x, g x)) :=
    continuous_uncurry_particleMixMap.comp (hf.prodMk hg)
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using h

private lemma exists_ball_hartogs_sphere_subset :
    ∃ r > 0, ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ b ∈ Metric.ball zStar3 r,
      ∀ u ∈ Metric.sphere (0 : ℂ) 1,
        hartogsDiscMap3 (particleMixMap s b) u ∈ permutedExtendedTube 3 := by
  classical
  let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Metric.sphere (0 : ℂ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
  obtain ⟨F, hF_eq⟩ : ∃ F : (ℝ × ℂ) → (Fin 3 → Fin 4 → ℂ) → (Fin 3 → Fin 4 → ℂ),
      F = fun su b => hartogsDiscMap3 (particleMixMap su.1 b) su.2 := ⟨_, rfl⟩
  have hF_cont : Continuous (Function.uncurry F) := by
    rw [hF_eq]
    have h_mix : Continuous (fun p : (ℝ × ℂ) × (Fin 3 → Fin 4 → ℂ) =>
        particleMixMap p.1.1 p.2) :=
      continuous_particleMixMap_comp (continuous_fst.comp continuous_fst) continuous_snd
    have h_disc : Continuous (fun q : (Fin 3 → Fin 4 → ℂ) × ℂ => hartogsDiscMap3 q.1 q.2) :=
      contDiff_uncurry_hartogsDiscMap3.continuous
    exact h_disc.comp (h_mix.prodMk (continuous_snd.comp continuous_fst))
  obtain ⟨W, hW_eq⟩ : ∃ W : Set ((ℝ × ℂ) × (Fin 3 → Fin 4 → ℂ)),
      W = (Function.uncurry F) ⁻¹' permutedExtendedTube 3 := ⟨_, rfl⟩
  have hW_open : IsOpen W := by
    rw [hW_eq]
    exact (isOpen_permutedExtendedTube 3).preimage hF_cont
  have h_pt : ∀ su ∈ K, ∃ δ > 0, Metric.ball (su, zStar3) δ ⊆ W := by
    intro su hsu
    refine Metric.isOpen_iff.mp hW_open (su, zStar3) ?_
    rw [hW_eq, Set.mem_preimage, Function.uncurry_apply_pair, hF_eq]
    exact hartogsDiscMap3_center_sphere_mem_permutedExtendedTube hsu.1.1 hsu.1.2 hsu.2
  obtain ⟨δ, hδ⟩ : ∃ δ : (ℝ × ℂ) → ℝ,
      ∀ su ∈ K, 0 < δ su ∧ Metric.ball (su, zStar3) (δ su) ⊆ W :=
    ⟨fun su => if h : su ∈ K then Classical.choose (h_pt su h) else 1,
      fun su hsu => by
        simp only [hsu, ↓reduceDIte]
        exact Classical.choose_spec (h_pt su hsu)⟩
  obtain ⟨t, ht_sub, ht_cover⟩ := hK_compact.elim_nhds_subcover
    (fun su => Metric.ball su (δ su)) (fun su hsu => Metric.ball_mem_nhds su (hδ su hsu).1)
  have ht_ne : t.Nonempty := by
    have h0_mem : ((0 : ℝ), (1 : ℂ)) ∈ K := ⟨⟨le_rfl, by norm_num⟩, by simp⟩
    have hc := ht_cover h0_mem
    rw [Set.mem_iUnion₂] at hc
    rcases hc with ⟨su, hsu, _⟩
    exact ⟨su, hsu⟩
  refine ⟨t.inf' ht_ne δ,
    (Finset.lt_inf'_iff ht_ne).mpr fun su hsu => (hδ su (ht_sub su hsu)).1, ?_⟩
  intro s hs b hb u hu
  have hsu_K : (s, u) ∈ K := ⟨hs, hu⟩
  have hc := ht_cover hsu_K
  rw [Set.mem_iUnion₂] at hc
  rcases hc with ⟨su₀, hsu₀_t, hsu_ball⟩
  have h_pair : ((s, u), b) ∈ Metric.ball (su₀, zStar3) (δ su₀) := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hsu_ball)
      (lt_of_lt_of_le (Metric.mem_ball.mp hb) (Finset.inf'_le δ hsu₀_t))
  have h_mem := (hδ su₀ (ht_sub su₀ hsu₀_t)).2 h_pair
  rwa [hW_eq, Set.mem_preimage, Function.uncurry_apply_pair, hF_eq] at h_mem

private lemma exists_ball_hartogs_closedBall_subset :
    ∃ r > 0, ∀ b ∈ Metric.ball zStar3 r, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      hartogsDiscMap3 (particleMixMap (1 / 2) b) u ∈ extended_tube_n 3 := by
  classical
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hK_compact : IsCompact K := isCompact_closedBall 0 1
  obtain ⟨F, hF_eq⟩ : ∃ F : ℂ × (Fin 3 → Fin 4 → ℂ) → (Fin 3 → Fin 4 → ℂ),
      F = fun ub => hartogsDiscMap3 (particleMixMap (1 / 2) ub.2) ub.1 := ⟨_, rfl⟩
  have hF_cont : Continuous F := by
    rw [hF_eq]
    have h_mix : Continuous (fun ub : ℂ × (Fin 3 → Fin 4 → ℂ) => particleMixMap (1 / 2) ub.2) :=
      continuous_particleMixMap_comp continuous_const continuous_snd
    exact contDiff_uncurry_hartogsDiscMap3.continuous.comp (h_mix.prodMk continuous_fst)
  obtain ⟨W, hW_eq⟩ : ∃ W : Set (ℂ × (Fin 3 → Fin 4 → ℂ)),
      W = F ⁻¹' extended_tube_n 3 := ⟨_, rfl⟩
  have hW_open : IsOpen W := by
    rw [hW_eq]
    exact (extended_tube_is_open 3).preimage hF_cont
  have h_pt : ∀ u ∈ K, ∃ δ > 0, Metric.ball (u, zStar3) δ ⊆ W := by
    intro u hu
    refine Metric.isOpen_iff.mp hW_open (u, zStar3) ?_
    rw [hW_eq, Set.mem_preimage, hF_eq]
    exact hartogsDiscMap3_center_half_closedBall_mem_extendedTube hu
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ → ℝ, ∀ u ∈ K, 0 < δ u ∧ Metric.ball (u, zStar3) (δ u) ⊆ W :=
    ⟨fun u => if h : u ∈ K then Classical.choose (h_pt u h) else 1,
      fun u hu => by
        simp only [hu, ↓reduceDIte]
        exact Classical.choose_spec (h_pt u hu)⟩
  obtain ⟨t, ht_sub, ht_cover⟩ := hK_compact.elim_nhds_subcover
    (fun u => Metric.ball u (δ u)) (fun u hu => Metric.ball_mem_nhds u (hδ u hu).1)
  have ht_ne : t.Nonempty := by
    have h0_mem : (0 : ℂ) ∈ K := Metric.mem_closedBall_self zero_le_one
    have hc := ht_cover h0_mem
    rw [Set.mem_iUnion₂] at hc
    rcases hc with ⟨u, hu, _⟩
    exact ⟨u, hu⟩
  refine ⟨t.inf' ht_ne δ,
    (Finset.lt_inf'_iff ht_ne).mpr fun u hu => (hδ u (ht_sub u hu)).1, ?_⟩
  intro b hb u hu
  have hc := ht_cover hu
  rw [Set.mem_iUnion₂] at hc
  rcases hc with ⟨u₀, hu₀_t, hu_ball⟩
  have h_pair : (u, b) ∈ Metric.ball (u₀, zStar3) (δ u₀) := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hu_ball)
      (lt_of_lt_of_le (Metric.mem_ball.mp hb) (Finset.inf'_le δ hu₀_t))
  have h_mem := (hδ u₀ (ht_sub u₀ hu₀_t)).2 h_pair
  rwa [hW_eq, Set.mem_preimage, hF_eq] at h_mem

theorem exists_proper_holomorphicExtension_permutedExtendedTube_three :
    ∃ Ω : Set (Fin 3 → Fin 4 → ℂ),
      zStar3 ∈ Ω \ closure (permutedExtendedTube 3) ∧
        Ω ⊆ pairwiseCutDomain 3 ∧
        IsHolomorphicExtensionDomain (permutedExtendedTube 3) Ω ∧
        IsAnalyticExtensionDomain (permutedExtendedTube 3) Ω := by
  obtain ⟨r₁, hr₁, _, h_disj02⟩ := exists_ball_zStar3_particleMixTube_disjoint_branch02
  obtain ⟨r₂, hr₂, h_sph⟩ := exists_ball_hartogs_sphere_subset
  obtain ⟨r₃, hr₃, h_cb⟩ := exists_ball_hartogs_closedBall_subset
  let r : ℝ := min r₁ (min r₂ r₃)
  have hr_pos : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  let B : Set (Fin 3 → Fin 4 → ℂ) := Metric.ball zStar3 r
  let W : Set (Fin 3 → Fin 4 → ℂ) := particleMixTube B (1 / 2)
  let B₀ : Set (Fin 3 → Fin 4 → ℂ) := particleMixMap (1 / 2) '' B
  let Ω : Set (Fin 3 → Fin 4 → ℂ) := permutedExtendedTube 3 ∪ W
  have hB_sub1 : B ⊆ Metric.ball zStar3 r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hB_sub2 : B ⊆ Metric.ball zStar3 r₂ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hB_sub3 : B ⊆ Metric.ball zStar3 r₃ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conn : IsConnected B :=
    (convex_ball zStar3 r).isConnected (Metric.nonempty_ball.mpr hr_pos)
  have hW_open : IsOpen W := isOpen_particleMixTube hB_open (by norm_num)
  have hW_conn : IsConnected W := isConnected_particleMixTube hB_conn (by norm_num)
  have hW_disj02 : Disjoint W (extendedTubeBranch3 0 ∪ extendedTubeBranch3 2) := by
    refine Set.disjoint_left.mpr fun z hz hbr => ?_
    rcases Set.mem_iUnion.mp hz with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    have hz₁ : particleMixMap s b ∈ particleMixTube (Metric.ball zStar3 r₁) (1 / 2) :=
      Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs_Icc, b, hB_sub1 hb, rfl⟩⟩
    exact Set.disjoint_left.mp h_disj02 hz₁ hbr
  have h_inter_eq : W ∩ permutedExtendedTube 3 = W ∩ extended_tube_n 3 := by
    ext z
    constructor
    · rintro ⟨hzW, hz_perm⟩
      rw [mem_permutedExtendedTube_three_iff] at hz_perm
      rcases hz_perm with h0 | h1 | h2
      · exact False.elim (Set.disjoint_left.mp hW_disj02 hzW (Or.inl h0))
      · exact ⟨hzW, h1⟩
      · exact False.elim (Set.disjoint_left.mp hW_disj02 hzW (Or.inr h2))
    · rintro ⟨hzW, hz_et⟩
      exact ⟨hzW, extended_tube_subset_permutedExtendedTube 3 hz_et⟩
  have hB₀_open : IsOpen B₀ := isOpenMap_particleMixMap (by norm_num : (1 / 2 : ℝ) ≠ 1) B hB_open
  have hB₀_ne : B₀.Nonempty := ⟨particleMixMap (1 / 2) zStar3, zStar3,
    Metric.mem_ball_self hr_pos, rfl⟩
  have hB₀_sub_et : B₀ ⊆ extended_tube_n 3 := by
    rintro _ ⟨b, hb, rfl⟩
    have h0_mem := h_cb b (hB_sub3 hb) 0 (Metric.mem_closedBall_self zero_le_one)
    simpa only [hartogsDiscMap3_zero] using h0_mem
  have hB₀_sub : B₀ ⊆ W ∩ permutedExtendedTube 3 := by
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨?_, extended_tube_subset_permutedExtendedTube 3 (hB₀_sub_et ⟨b, hb, rfl⟩)⟩
    exact Set.mem_iUnion.mpr ⟨1 / 2, Set.mem_iUnion.mpr
      ⟨⟨by norm_num, le_rfl⟩, b, hb, rfl⟩⟩
  have h_inter_pre : IsPreconnected (W ∩ permutedExtendedTube 3) := by
    rw [h_inter_eq]
    exact isPreconnected_particleMixTube_inter_extendedTube hB_conn.isPreconnected
      (by norm_num) (by norm_num) hB₀_sub_et
  have hγ0 : ∀ z ∈ B₀, hartogsDiscMap3 z 0 = z := fun z _ => hartogsDiscMap3_zero z
  have h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      hartogsDiscMap3 z u ∈ permutedExtendedTube 3 := by
    intro z hz u hu
    rcases Set.mem_iUnion.mp hz with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    exact h_sph s hs_Icc b (hB_sub2 hb) u hu
  have h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      hartogsDiscMap3 z u ∈ permutedExtendedTube 3 := by
    rintro _ ⟨b, hb, rfl⟩ u hu
    exact extended_tube_subset_permutedExtendedTube 3 (h_cb b (hB_sub3 hb) u hu)
  have h_hol : IsHolomorphicExtensionDomain (permutedExtendedTube 3) Ω :=
    isHolomorphicExtensionDomain_union_of_hartogsDisc (isOpen_permutedExtendedTube 3)
      (isConnected_permutedExtendedTube 3) hW_open hW_conn h_inter_pre hB₀_open hB₀_ne hB₀_sub
      contDiff_uncurry_hartogsDiscMap3 hγ0 h_sphere h_closed
  have h_an : IsAnalyticExtensionDomain (permutedExtendedTube 3) Ω :=
    isAnalyticExtensionDomain_union_of_hartogsDisc (isOpen_permutedExtendedTube 3)
      (isConnected_permutedExtendedTube 3) hW_open hW_conn h_inter_pre hB₀_open hB₀_ne hB₀_sub
      contDiff_uncurry_hartogsDiscMap3 hγ0 h_sphere h_closed
  have hz_mem_W : zStar3 ∈ W :=
    subset_particleMixTube_self B (by norm_num) (Metric.mem_ball_self hr_pos)
  exact ⟨Ω, ⟨Or.inr hz_mem_W, zStar3_not_mem_closure_permutedExtendedTube⟩,
    holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain 3 h_hol, h_hol, h_an⟩

theorem not_isDomainOfHolomorphy_permutedExtendedTube_three :
    ¬ IsDomainOfHolomorphy (permutedExtendedTube 3) := by
  intro h_dom
  obtain ⟨Ω, hz_diff, _, h_hol, _⟩ :=
    exists_proper_holomorphicExtension_permutedExtendedTube_three
  have h_eq : Ω = permutedExtendedTube 3 := h_dom.2.2 Ω h_hol
  rw [h_eq] at hz_diff
  exact hz_diff.2 (subset_closure hz_diff.1)

theorem wightmanPermutedTubeExt_three_extends_past_closure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ}
    (hη : η = 1 ∨ η = -1) (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hperm : ExtendedTubePermLocalityAt 3 η (spinor_H_ext R W E)) :
    ∃ Ω : Set (Fin 3 → Fin 4 → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ permutedExtendedTube 3 ⊆ Ω ∧
        Ω ⊆ pairwiseCutDomain 3 ∧ zStar3 ∈ Ω \ closure (permutedExtendedTube 3) ∧
        ∀ α : Fin 3 → ι, ∃ F : (Fin 3 → Fin 4 → ℂ) → ℂ,
          AnalyticOnNhd ℂ F Ω ∧
            Set.EqOn F (wightmanPermutedTubeExt R W η E 3 α) (permutedExtendedTube 3) ∧
            ∀ G : (Fin 3 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ G Ω →
              Set.EqOn G (wightmanPermutedTubeExt R W η E 3 α) (permutedExtendedTube 3) →
              Set.EqOn G F Ω := by
  obtain ⟨Ω, hz_diff, hΩ_cut, _, h_an⟩ :=
    exists_proper_holomorphicExtension_permutedExtendedTube_three
  refine ⟨Ω, h_an.1, h_an.2.1, h_an.2.2.1, hΩ_cut, hz_diff, fun α => ?_⟩
  obtain ⟨F, hF_an, hF_eq⟩ :=
    h_an.2.2.2 (wightmanPermutedTubeExt R W η E 3 α)
      (analyticOnNhd_wightmanPermutedTubeExt R W hη E h_cov hperm α)
  refine ⟨F, hF_an, hF_eq, fun G hG_diff hG_eq => ?_⟩
  exact holomorphicExtension_unique h_an.1 h_an.2.1.isPreconnected (isOpen_permutedExtendedTube 3)
    (isConnected_permutedExtendedTube 3).nonempty h_an.2.2.1 hG_diff hF_an.differentiableOn
    hG_eq hF_eq

theorem freeKG_freeDirac_threePoint_extension_past_closure {m : ℝ} (hm : 0 < m) :
    ∃ Ω : Set (Fin 3 → Fin 4 → ℂ),
      zStar3 ∈ Ω \ closure (permutedExtendedTube 3) ∧
        Ω ⊆ pairwiseCutDomain 3 ∧
        IsHolomorphicExtensionDomain (permutedExtendedTube 3) Ω ∧
        IsAnalyticExtensionDomain (permutedExtendedTube 3) Ω ∧
        (∀ (α : Fin 3 → Unit) (F : (Fin 3 → Fin 4 → ℂ) → ℂ),
          DifferentiableOn ℂ F Ω →
            Set.EqOn F (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1
              (freeKGTubeExtension m hm) 3 α) (permutedExtendedTube 3) →
            Set.EqOn F (freeKGCutExt m hm 3 α) Ω) ∧
        (∀ (β : Fin 3 → Fin 2 ⊕ Fin 2) (F : (Fin 3 → Fin 4 → ℂ) → ℂ),
          DifferentiableOn ℂ F Ω →
            Set.EqOn F (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
              (freeDiracTubeExtension m hm) 3 β) (permutedExtendedTube 3) →
            Set.EqOn F (freeDiracCutExt m hm 3 β) Ω) := by
  obtain ⟨Ω, hz_diff, hΩ_cut, h_hol, h_an⟩ :=
    exists_proper_holomorphicExtension_permutedExtendedTube_three
  have hsum := freeKG_freeDirac_holomorphyEnvelope_summary hm
  refine ⟨Ω, hz_diff, hΩ_cut, h_hol, h_an, ?_, ?_⟩
  · intro α F hF_diff hF_eq
    have hkg := hsum.2.2.1 3 α
    have hcut_diff : DifferentiableOn ℂ (freeKGCutExt m hm 3 α) Ω :=
      (hkg.1.mono hΩ_cut).differentiableOn
    have hcut_eq : Set.EqOn (freeKGCutExt m hm 3 α)
        (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) 3 α)
        (permutedExtendedTube 3) := hkg.2
    exact holomorphicExtension_unique h_hol.1 h_hol.2.1.isPreconnected
      (isOpen_permutedExtendedTube 3) (isConnected_permutedExtendedTube 3).nonempty
      h_hol.2.2.1 hF_diff hcut_diff hF_eq hcut_eq
  · intro β F hF_diff hF_eq
    have hdir := hsum.2.2.2.1 3 β
    have hcut_diff : DifferentiableOn ℂ (freeDiracCutExt m hm 3 β) Ω :=
      (hdir.1.mono hΩ_cut).differentiableOn
    have hcut_eq : Set.EqOn (freeDiracCutExt m hm 3 β)
        (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
          (freeDiracTubeExtension m hm) 3 β) (permutedExtendedTube 3) := hdir.2
    exact holomorphicExtension_unique h_hol.1 h_hol.2.1.isPreconnected
      (isOpen_permutedExtendedTube 3) (isConnected_permutedExtendedTube 3).nonempty
      h_hol.2.2.1 hF_diff hcut_diff hF_eq hcut_eq

theorem step2_threePoint_holomorphyEnvelope_summary {m : ℝ} (hm : 0 < m) :
    IsDomainOfHolomorphy (permutedExtendedTube 2) ∧
      ¬ IsDomainOfHolomorphy (permutedExtendedTube 3) ∧
      zStar3 ∈ pairwiseCutDomain 3 \ closure (permutedExtendedTube 3) ∧
      (∃ Ω : Set (Fin 3 → Fin 4 → ℂ),
        zStar3 ∈ Ω \ closure (permutedExtendedTube 3) ∧
          Ω ⊆ pairwiseCutDomain 3 ∧
          IsHolomorphicExtensionDomain (permutedExtendedTube 3) Ω ∧
          IsAnalyticExtensionDomain (permutedExtendedTube 3) Ω ∧
          (∀ (α : Fin 3 → Unit) (F : (Fin 3 → Fin 4 → ℂ) → ℂ),
            DifferentiableOn ℂ F Ω →
              Set.EqOn F (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1
                (freeKGTubeExtension m hm) 3 α) (permutedExtendedTube 3) →
              Set.EqOn F (freeKGCutExt m hm 3 α) Ω) ∧
          (∀ (β : Fin 3 → Fin 2 ⊕ Fin 2) (F : (Fin 3 → Fin 4 → ℂ) → ℂ),
            DifferentiableOn ℂ F Ω →
              Set.EqOn F (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
                (freeDiracTubeExtension m hm) 3 β) (permutedExtendedTube 3) →
              Set.EqOn F (freeDiracCutExt m hm 3 β) Ω)) :=
  ⟨isDomainOfHolomorphy_permutedExtendedTube_two,
    not_isDomainOfHolomorphy_permutedExtendedTube_three,
    ⟨zStar3_mem_pairwiseCutDomain, zStar3_not_mem_closure_permutedExtendedTube⟩,
    freeKG_freeDirac_threePoint_extension_past_closure hm⟩


theorem forward_tube_comp_strictMono {m n : ℕ} {ϕ : Fin m → Fin n} (hϕ : StrictMono ϕ)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    (z ∘ ϕ) ∈ forward_tube_n m := by
  intro i hi
  have hlt : ϕ i < ϕ ⟨i.val + 1, hi⟩ := hϕ (Fin.lt_def.mpr (by dsimp; omega))
  exact forward_tube_n_diff_mem_cone hz hlt

theorem extended_tube_comp_strictMono {m n : ℕ} {ϕ : Fin m → Fin n} (hϕ : StrictMono ϕ)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ extended_tube_n n) :
    (z ∘ ϕ) ∈ extended_tube_n m := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, h_eq⟩
  refine Set.mem_iUnion.mpr ⟨Λ, w ∘ ϕ, forward_tube_comp_strictMono hϕ hw, ?_⟩
  ext i μ
  exact congrFun (congrFun h_eq (ϕ i)) μ

theorem pairwiseCutDomain_comp_injective {m n : ℕ} {ψ : Fin m → Fin n}
    (hψ : Function.Injective ψ) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain n) :
    (z ∘ ψ) ∈ pairwiseCutDomain m := by
  intro i j hij
  exact hz (ψ i) (ψ j) (hψ.ne hij)

theorem permutedExtendedTube_comp_injective {m n : ℕ} {ψ : Fin m → Fin n}
    (hψ : Function.Injective ψ) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ permutedExtendedTube n) :
    (z ∘ ψ) ∈ permutedExtendedTube m := by
  rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
  let πs : Equiv.Perm (Fin n) := π.symm
  let τ : Fin m → Fin n := πs ∘ ψ
  let σ : Equiv.Perm (Fin m) := Tuple.sort τ
  have hτ_inj : Function.Injective τ := πs.injective.comp hψ
  have h_strict : StrictMono (τ ∘ σ) :=
    (Tuple.monotone_sort τ).strictMono_of_injective (hτ_inj.comp σ.injective)
  refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
  change (z ∘ ψ) ∘ σ ∈ extended_tube_n m
  have h_comp : (z ∘ ψ) ∘ σ = (z ∘ π) ∘ (τ ∘ σ) := by
    ext i μ
    change z (ψ (σ i)) μ = z (π (π.symm (ψ (σ i)))) μ
    simp
  rw [h_comp]
  exact extended_tube_comp_strictMono h_strict hzπ

theorem closure_permutedExtendedTube_comp_injective {m n : ℕ} {ψ : Fin m → Fin n}
    (hψ : Function.Injective ψ) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ closure (permutedExtendedTube n)) :
    (z ∘ ψ) ∈ closure (permutedExtendedTube m) := by
  let L : (Fin n → Fin 4 → ℂ) → (Fin m → Fin 4 → ℂ) := fun w => w ∘ ψ
  have hL : Continuous L := continuous_pi fun i => continuous_apply (ψ i)
  have h_sub : permutedExtendedTube n ⊆ L ⁻¹' closure (permutedExtendedTube m) :=
    fun _ hw => subset_closure (permutedExtendedTube_comp_injective hψ hw)
  exact closure_minimal h_sub (isClosed_closure.preimage hL) hz

def permChainFour : Fin 12 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 4 => Equiv.swap 1 2 * Equiv.swap 0 1
  | 5 => Equiv.swap 0 2
  | 6 => Equiv.swap 2 3
  | 7 => Equiv.swap 2 3 * Equiv.swap 1 2
  | 8 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 9 => Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2
  | 10 => Equiv.swap 1 3 * Equiv.swap 1 2
  | 11 => Equiv.swap 1 3

def extendedTubeBranch4 (k : Fin 12) : Set (Fin 4 → Fin 4 → ℂ) :=
  { z | (z ∘ permChainFour k) ∈ extended_tube_n 4 }

lemma permChainFour_injective : Function.Injective permChainFour := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact False.elim (by
        have h0 := Equiv.congr_fun hij 0
        have h1 := Equiv.congr_fun hij 1
        have h2 := Equiv.congr_fun hij 2
        revert h0 h1 h2
        decide)

lemma extended_tube_four_revPerm_iff (z : Fin 4 → Fin 4 → ℂ) :
    (z ∘ (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∈ extended_tube_n 4 ↔
      z ∈ extended_tube_n 4 := by
  have h0 : (Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2) 0 = Fin.rev 0 := by decide
  have h1 : (Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2) 1 = Fin.rev 1 := by decide
  have h2 : (Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2) 2 = Fin.rev 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2) 3 = Fin.rev 3 := by decide
  have h_rev : z ∘ (Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2) = z ∘ Fin.rev := by
    ext i μ
    fin_cases i
    · exact congrFun (congrArg z h0) μ
    · exact congrFun (congrArg z h1) μ
    · exact congrFun (congrArg z h2) μ
    · exact congrFun (congrArg z h3) μ
  rw [h_rev]
  exact extended_tube_rev_iff 4 z

private lemma perm_eq_of_vals {π₁ π₂ : Equiv.Perm (Fin 4)}
    (h0 : π₁ 0 = π₂ 0) (h1 : π₁ 1 = π₂ 1) (h2 : π₁ 2 = π₂ 2) (h3 : π₁ 3 = π₂ 3) :
    π₁ = π₂ := by
  apply Equiv.ext
  intro x
  fin_cases x <;> assumption

private lemma fin4_elem_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private lemma perm_fin4_chain_d1 (π : Equiv.Perm (Fin 4)) (hlt : π 0 < 1) (h3 : π 3 = 1) :
    ∃ k : Fin 12, π = permChainFour k := by
  have h0 : π 0 = 0 := by
    have : (π 0).val < 1 := hlt
    exact Fin.ext (by omega)
  rcases fin4_elem_cases (π 1) with h1 | h1 | h1 | h1
  · exact False.elim (by have := π.injective (h1.trans h0.symm); contradiction)
  · exact False.elim (by have := π.injective (h1.trans h3.symm); contradiction)
  · refine ⟨10, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
    rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
    · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
    · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
    · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
    · rw [h2]; decide
  · refine ⟨11, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
    rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
    · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
    · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
    · rw [h2]; decide
    · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)

private lemma perm_fin4_chain_d2 (π : Equiv.Perm (Fin 4)) (hlt : π 0 < 2) (h3 : π 3 = 2) :
    ∃ k : Fin 12, π = permChainFour k := by
  have hc0 : π 0 = 0 ∨ π 0 = 1 := by
    rcases fin4_elem_cases (π 0) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have : (π 0).val < 2 := hlt; rw [h] at this; omega
    · have : (π 0).val < 2 := hlt; rw [h] at this; omega
  rcases hc0 with h0 | h0
  · rcases fin4_elem_cases (π 1) with h1 | h1 | h1 | h1
    · exact False.elim (by have := π.injective (h1.trans h0.symm); contradiction)
    · refine ⟨6, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
      rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
      · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
      · rw [h2]; decide
    · exact False.elim (by have := π.injective (h1.trans h3.symm); contradiction)
    · refine ⟨7, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
      rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
      · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
      · rw [h2]; decide
      · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
  · rcases fin4_elem_cases (π 1) with h1 | h1 | h1 | h1
    · refine ⟨8, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
      rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
      · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
      · rw [h2]; decide
    · exact False.elim (by have := π.injective (h1.trans h0.symm); contradiction)
    · exact False.elim (by have := π.injective (h1.trans h3.symm); contradiction)
    · refine ⟨9, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
      rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
      · rw [h2]; decide
      · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)

private lemma perm_fin4_chain_d3 (π : Equiv.Perm (Fin 4)) (hlt : π 0 < 3) (h3 : π 3 = 3) :
    ∃ k : Fin 12, π = permChainFour k := by
  have hc0 : π 0 = 0 ∨ π 0 = 1 ∨ π 0 = 2 := by
    rcases fin4_elem_cases (π 0) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · have : (π 0).val < 3 := hlt; rw [h] at this; omega
  rcases hc0 with h0 | h0 | h0
  · rcases fin4_elem_cases (π 1) with h1 | h1 | h1 | h1
    · exact False.elim (by have := π.injective (h1.trans h0.symm); contradiction)
    · refine ⟨0, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
      rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
      · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
      · rw [h2]; decide
      · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
    · refine ⟨1, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
      rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
      · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
      · rw [h2]; decide
      · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
    · exact False.elim (by have := π.injective (h1.trans h3.symm); contradiction)
  · rcases fin4_elem_cases (π 1) with h1 | h1 | h1 | h1
    · refine ⟨2, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
      rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
      · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
      · rw [h2]; decide
      · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
    · exact False.elim (by have := π.injective (h1.trans h0.symm); contradiction)
    · refine ⟨3, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
      rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
      · rw [h2]; decide
      · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
    · exact False.elim (by have := π.injective (h1.trans h3.symm); contradiction)
  · rcases fin4_elem_cases (π 1) with h1 | h1 | h1 | h1
    · refine ⟨4, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
      rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
      · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
      · rw [h2]; decide
      · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
    · refine ⟨5, perm_eq_of_vals (by rw [h0]; decide) (by rw [h1]; decide) ?_ (by rw [h3]; decide)⟩
      rcases fin4_elem_cases (π 2) with h2 | h2 | h2 | h2
      · rw [h2]; decide
      · exact False.elim (by have := π.injective (h2.trans h1.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h0.symm); contradiction)
      · exact False.elim (by have := π.injective (h2.trans h3.symm); contradiction)
    · exact False.elim (by have := π.injective (h1.trans h0.symm); contradiction)
    · exact False.elim (by have := π.injective (h1.trans h3.symm); contradiction)

private lemma perm_fin4_lt_eq (π : Equiv.Perm (Fin 4)) (hlt : π 0 < π 3) :
    ∃ k : Fin 12, π = permChainFour k := by
  rcases fin4_elem_cases (π 3) with h3 | h3 | h3 | h3
  · have : (π 0).val < (π 3).val := hlt
    rw [h3] at this
    omega
  · exact perm_fin4_chain_d1 π (by rwa [← h3]) h3
  · exact perm_fin4_chain_d2 π (by rwa [← h3]) h3
  · exact perm_fin4_chain_d3 π (by rwa [← h3]) h3

lemma perm_fin4_eq_chain (π : Equiv.Perm (Fin 4)) :
    ∃ k : Fin 12, π = permChainFour k ∨
      π = permChainFour k * (Equiv.swap 0 3 * Equiv.swap 1 2) := by
  by_cases hlt : π 0 < π 3
  · obtain ⟨k, hk⟩ := perm_fin4_lt_eq π hlt
    exact ⟨k, Or.inl hk⟩
  · have h_ne : π 0 ≠ π 3 := π.injective.ne (by decide)
    have hgt : π 3 < π 0 := lt_of_le_of_ne (le_of_not_gt hlt) h_ne.symm
    let rev : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    have hlt_rev : (π * rev) 0 < (π * rev) 3 := by
      have h0 : (π * rev) 0 = π 3 := rfl
      have h3 : (π * rev) 3 = π 0 := rfl
      rw [h0, h3]
      exact hgt
    obtain ⟨k, hk⟩ := perm_fin4_lt_eq (π * rev) hlt_rev
    refine ⟨k, Or.inr ?_⟩
    have hrev_sq : rev * rev = 1 := by
      apply Equiv.ext
      intro x
      fin_cases x <;> rfl
    calc π = π * 1 := (mul_one π).symm
      _ = π * (rev * rev) := by rw [hrev_sq]
      _ = (π * rev) * rev := (mul_assoc π rev rev).symm
      _ = permChainFour k * rev := by rw [hk]

theorem mem_permutedExtendedTube_four_iff (z : Fin 4 → Fin 4 → ℂ) :
    z ∈ permutedExtendedTube 4 ↔ ∃ k : Fin 12, z ∈ extendedTubeBranch4 k := by
  constructor
  · intro hz
    rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
    rcases perm_fin4_eq_chain π with ⟨k, rfl | rfl⟩
    · exact ⟨k, hzπ⟩
    · refine ⟨k, ?_⟩
      change (z ∘ permChainFour k) ∈ extended_tube_n 4
      rw [← extended_tube_four_revPerm_iff]
      exact hzπ
  · rintro ⟨k, hk⟩
    exact Set.mem_iUnion.mpr ⟨permChainFour k, hk⟩

theorem permutedExtendedTube_four_eq_union_twelve_branches :
    permutedExtendedTube 4 = ⋃ k : Fin 12, extendedTubeBranch4 k := by
  ext z
  rw [mem_permutedExtendedTube_four_iff, Set.mem_iUnion]

def conformalCrossRatioU (z : Fin 4 → Fin 4 → ℂ) : ℂ :=
  (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 2 - z 3)) /
    (complexMinkowskiSq (z 0 - z 2) * complexMinkowskiSq (z 1 - z 3))

def conformalCrossRatioV (z : Fin 4 → Fin 4 → ℂ) : ℂ :=
  (complexMinkowskiSq (z 0 - z 3) * complexMinkowskiSq (z 1 - z 2)) /
    (complexMinkowskiSq (z 0 - z 2) * complexMinkowskiSq (z 1 - z 3))

lemma complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain n) :
    complexMinkowskiSq (z i - z j) ≠ 0 := by
  have hpoly := pairwiseCutPoly_ne_zero_of_mem_pairwiseCutDomain hij le_rfl hz
  simpa [pairwiseCutPoly] using hpoly

theorem conformalCrossRatioU_ne_zero {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain 4) :
    conformalCrossRatioU z ≠ 0 :=
  div_ne_zero
    (mul_ne_zero
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz)
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz))
    (mul_ne_zero
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz)
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz))

theorem conformalCrossRatioV_ne_zero {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain 4) :
    conformalCrossRatioV z ≠ 0 :=
  div_ne_zero
    (mul_ne_zero
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz)
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz))
    (mul_ne_zero
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz)
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz))

private lemma analyticOnNhd_diff_sq (n : ℕ) (i j : Fin n) :
    AnalyticOnNhd ℂ (fun z : Fin n → Fin 4 → ℂ => complexMinkowskiSq (z i - z j)) Set.univ := by
  have h_eq : (fun z : Fin n → Fin 4 → ℂ => complexMinkowskiSq (z i - z j)) =
      pairwiseCutPoly n i j 0 := by
    ext z
    simp [pairwiseCutPoly]
  rw [h_eq]
  exact analyticOnNhd_pairwiseCutPoly n i j 0

theorem analyticOnNhd_conformalCrossRatioU :
    AnalyticOnNhd ℂ conformalCrossRatioU (pairwiseCutDomain 4) := by
  have hnum : AnalyticOnNhd ℂ (fun z =>
      complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 2 - z 3)) (pairwiseCutDomain 4) :=
    ((analyticOnNhd_diff_sq 4 0 1).mono (Set.subset_univ _)).mul
      ((analyticOnNhd_diff_sq 4 2 3).mono (Set.subset_univ _))
  have hden : AnalyticOnNhd ℂ (fun z =>
      complexMinkowskiSq (z 0 - z 2) * complexMinkowskiSq (z 1 - z 3)) (pairwiseCutDomain 4) :=
    ((analyticOnNhd_diff_sq 4 0 2).mono (Set.subset_univ _)).mul
      ((analyticOnNhd_diff_sq 4 1 3).mono (Set.subset_univ _))
  have hdiv : AnalyticOnNhd ℂ (fun z =>
      (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 2 - z 3)) *
        (complexMinkowskiSq (z 0 - z 2) * complexMinkowskiSq (z 1 - z 3))⁻¹)
      (pairwiseCutDomain 4) :=
    hnum.mul (hden.inv fun z hz => mul_ne_zero
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz)
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz))
  have heq : conformalCrossRatioU = fun z =>
      (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 2 - z 3)) *
        (complexMinkowskiSq (z 0 - z 2) * complexMinkowskiSq (z 1 - z 3))⁻¹ := by
    ext z
    exact div_eq_mul_inv _ _
  rw [heq]
  exact hdiv

theorem differentiableOn_conformalCrossRatioU :
    DifferentiableOn ℂ conformalCrossRatioU (pairwiseCutDomain 4) :=
  analyticOnNhd_conformalCrossRatioU.differentiableOn

theorem analyticOnNhd_conformalCrossRatioV :
    AnalyticOnNhd ℂ conformalCrossRatioV (pairwiseCutDomain 4) := by
  have hnum : AnalyticOnNhd ℂ (fun z =>
      complexMinkowskiSq (z 0 - z 3) * complexMinkowskiSq (z 1 - z 2)) (pairwiseCutDomain 4) :=
    ((analyticOnNhd_diff_sq 4 0 3).mono (Set.subset_univ _)).mul
      ((analyticOnNhd_diff_sq 4 1 2).mono (Set.subset_univ _))
  have hden : AnalyticOnNhd ℂ (fun z =>
      complexMinkowskiSq (z 0 - z 2) * complexMinkowskiSq (z 1 - z 3)) (pairwiseCutDomain 4) :=
    ((analyticOnNhd_diff_sq 4 0 2).mono (Set.subset_univ _)).mul
      ((analyticOnNhd_diff_sq 4 1 3).mono (Set.subset_univ _))
  have hdiv : AnalyticOnNhd ℂ (fun z =>
      (complexMinkowskiSq (z 0 - z 3) * complexMinkowskiSq (z 1 - z 2)) *
        (complexMinkowskiSq (z 0 - z 2) * complexMinkowskiSq (z 1 - z 3))⁻¹)
      (pairwiseCutDomain 4) :=
    hnum.mul (hden.inv fun z hz => mul_ne_zero
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz)
      (complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz))
  have heq : conformalCrossRatioV = fun z =>
      (complexMinkowskiSq (z 0 - z 3) * complexMinkowskiSq (z 1 - z 2)) *
        (complexMinkowskiSq (z 0 - z 2) * complexMinkowskiSq (z 1 - z 3))⁻¹ := by
    ext z
    exact div_eq_mul_inv _ _
  rw [heq]
  exact hdiv

theorem differentiableOn_conformalCrossRatioV :
    DifferentiableOn ℂ conformalCrossRatioV (pairwiseCutDomain 4) :=
  analyticOnNhd_conformalCrossRatioV.differentiableOn

theorem analyticOnNhd_conformalCrossRatios_of_holomorphicExtension
    {Ω : Set (Fin 4 → Fin 4 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomain (permutedExtendedTube 4) Ω) :
    AnalyticOnNhd ℂ conformalCrossRatioU Ω ∧
      AnalyticOnNhd ℂ conformalCrossRatioV Ω ∧
      ∀ z ∈ Ω, conformalCrossRatioU z ≠ 0 ∧ conformalCrossRatioV z ≠ 0 := by
  have hsub : Ω ⊆ pairwiseCutDomain 4 :=
    holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain 4 hΩ
  exact ⟨analyticOnNhd_conformalCrossRatioU.mono hsub,
    analyticOnNhd_conformalCrossRatioV.mono hsub,
    fun z hz => ⟨conformalCrossRatioU_ne_zero (hsub hz), conformalCrossRatioV_ne_zero (hsub hz)⟩⟩

lemma conformalCrossRatioU_add_const (a : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ) :
    conformalCrossRatioU (fun i => z i + a) = conformalCrossRatioU z := by
  simp only [conformalCrossRatioU, add_sub_add_right_eq_sub]

lemma conformalCrossRatioV_add_const (a : Fin 4 → ℂ) (z : Fin 4 → Fin 4 → ℂ) :
    conformalCrossRatioV (fun i => z i + a) = conformalCrossRatioV z := by
  simp only [conformalCrossRatioV, add_sub_add_right_eq_sub]

lemma conformalCrossRatioU_lorentz_invariant (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin 4 → Fin 4 → ℂ) :
    conformalCrossRatioU (Λ • z) = conformalCrossRatioU z := by
  dsimp [conformalCrossRatioU]
  rw [complexLorentz_smul_sub Λ (z 0) (z 1), complexMinkowskiSq_lorentz_invariant,
    complexLorentz_smul_sub Λ (z 2) (z 3), complexMinkowskiSq_lorentz_invariant,
    complexLorentz_smul_sub Λ (z 0) (z 2), complexMinkowskiSq_lorentz_invariant,
    complexLorentz_smul_sub Λ (z 1) (z 3), complexMinkowskiSq_lorentz_invariant]

lemma conformalCrossRatioV_lorentz_invariant (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin 4 → Fin 4 → ℂ) :
    conformalCrossRatioV (Λ • z) = conformalCrossRatioV z := by
  dsimp [conformalCrossRatioV]
  rw [complexLorentz_smul_sub Λ (z 0) (z 3), complexMinkowskiSq_lorentz_invariant,
    complexLorentz_smul_sub Λ (z 1) (z 2), complexMinkowskiSq_lorentz_invariant,
    complexLorentz_smul_sub Λ (z 0) (z 2), complexMinkowskiSq_lorentz_invariant,
    complexLorentz_smul_sub Λ (z 1) (z 3), complexMinkowskiSq_lorentz_invariant]

lemma conformalCrossRatioU_smul {c : ℂ} (hc : c ≠ 0) (z : Fin 4 → Fin 4 → ℂ) :
    conformalCrossRatioU (c • z) = conformalCrossRatioU z := by
  dsimp [conformalCrossRatioU]
  have hsub : ∀ i j : Fin 4, c • z i - c • z j = c • (z i - z j) := fun i j =>
    (smul_sub c (z i) (z j)).symm
  rw [hsub 0 1, hsub 2 3, hsub 0 2, hsub 1 3, complexMinkowskiSq_smul, complexMinkowskiSq_smul,
    complexMinkowskiSq_smul, complexMinkowskiSq_smul]
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  calc (c ^ 2 * complexMinkowskiSq (z 0 - z 1) * (c ^ 2 * complexMinkowskiSq (z 2 - z 3))) /
        (c ^ 2 * complexMinkowskiSq (z 0 - z 2) * (c ^ 2 * complexMinkowskiSq (z 1 - z 3)))
      = (c ^ 4 * (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 2 - z 3))) /
          (c ^ 4 * (complexMinkowskiSq (z 0 - z 2) * complexMinkowskiSq (z 1 - z 3))) := by
        ring
    _ = conformalCrossRatioU z := mul_div_mul_left _ _ hc4

lemma conformalCrossRatioV_smul {c : ℂ} (hc : c ≠ 0) (z : Fin 4 → Fin 4 → ℂ) :
    conformalCrossRatioV (c • z) = conformalCrossRatioV z := by
  dsimp [conformalCrossRatioV]
  have hsub : ∀ i j : Fin 4, c • z i - c • z j = c • (z i - z j) := fun i j =>
    (smul_sub c (z i) (z j)).symm
  rw [hsub 0 3, hsub 1 2, hsub 0 2, hsub 1 3, complexMinkowskiSq_smul, complexMinkowskiSq_smul,
    complexMinkowskiSq_smul, complexMinkowskiSq_smul]
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  calc (c ^ 2 * complexMinkowskiSq (z 0 - z 3) * (c ^ 2 * complexMinkowskiSq (z 1 - z 2))) /
        (c ^ 2 * complexMinkowskiSq (z 0 - z 2) * (c ^ 2 * complexMinkowskiSq (z 1 - z 3)))
      = (c ^ 4 * (complexMinkowskiSq (z 0 - z 3) * complexMinkowskiSq (z 1 - z 2))) /
          (c ^ 4 * (complexMinkowskiSq (z 0 - z 2) * complexMinkowskiSq (z 1 - z 3))) := by
        ring
    _ = conformalCrossRatioV z := mul_div_mul_left _ _ hc4

private lemma complexMinkowskiSq_sub_comm (z : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) :
    complexMinkowskiSq (z i - z j) = complexMinkowskiSq (z j - z i) := by
  rw [← neg_sub (z j), complexMinkowskiSq_neg]

theorem conformalCrossRatios_kleinFour_invariant (z : Fin 4 → Fin 4 → ℂ) :
    (conformalCrossRatioU (z ∘ (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) =
        conformalCrossRatioU z ∧
      conformalCrossRatioV (z ∘ (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) =
        conformalCrossRatioV z) ∧
    (conformalCrossRatioU (z ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) =
        conformalCrossRatioU z ∧
      conformalCrossRatioV (z ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) =
        conformalCrossRatioV z) ∧
    (conformalCrossRatioU (z ∘ (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) =
        conformalCrossRatioU z ∧
      conformalCrossRatioV (z ∘ (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) =
        conformalCrossRatioV z) := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let τ₃ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  change (conformalCrossRatioU (z ∘ τ₁) = conformalCrossRatioU z ∧
      conformalCrossRatioV (z ∘ τ₁) = conformalCrossRatioV z) ∧
    (conformalCrossRatioU (z ∘ τ₂) = conformalCrossRatioU z ∧
      conformalCrossRatioV (z ∘ τ₂) = conformalCrossRatioV z) ∧
    (conformalCrossRatioU (z ∘ τ₃) = conformalCrossRatioU z ∧
      conformalCrossRatioV (z ∘ τ₃) = conformalCrossRatioV z)
  have h10 : τ₁ 0 = 1 := by decide
  have h11 : τ₁ 1 = 0 := by decide
  have h12 : τ₁ 2 = 3 := by decide
  have h13 : τ₁ 3 = 2 := by decide
  have h20 : τ₂ 0 = 2 := by decide
  have h21 : τ₂ 1 = 3 := by decide
  have h22 : τ₂ 2 = 0 := by decide
  have h23 : τ₂ 3 = 1 := by decide
  have h30 : τ₃ 0 = 3 := by decide
  have h31 : τ₃ 1 = 2 := by decide
  have h32 : τ₃ 2 = 1 := by decide
  have h33 : τ₃ 3 = 0 := by decide
  dsimp [conformalCrossRatioU, conformalCrossRatioV]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [h10, h11, h12, h13]
    rw [complexMinkowskiSq_sub_comm z 1 0, complexMinkowskiSq_sub_comm z 3 2,
      mul_comm (complexMinkowskiSq (z 1 - z 3))]
  · simp only [h10, h11, h12, h13]
    rw [mul_comm (complexMinkowskiSq (z 1 - z 2)), mul_comm (complexMinkowskiSq (z 1 - z 3))]
  · simp only [h20, h21, h22, h23]
    rw [complexMinkowskiSq_sub_comm z 2 0, complexMinkowskiSq_sub_comm z 3 1,
      mul_comm (complexMinkowskiSq (z 2 - z 3))]
  · simp only [h20, h21, h22, h23]
    rw [complexMinkowskiSq_sub_comm z 2 1, complexMinkowskiSq_sub_comm z 3 0,
      complexMinkowskiSq_sub_comm z 2 0, complexMinkowskiSq_sub_comm z 3 1,
      mul_comm (complexMinkowskiSq (z 1 - z 2))]
  · simp only [h30, h31, h32, h33]
    rw [complexMinkowskiSq_sub_comm z 3 2, complexMinkowskiSq_sub_comm z 1 0,
      complexMinkowskiSq_sub_comm z 3 1, complexMinkowskiSq_sub_comm z 2 0,
      mul_comm (complexMinkowskiSq (z 2 - z 3)), mul_comm (complexMinkowskiSq (z 1 - z 3))]
  · simp only [h30, h31, h32, h33]
    rw [complexMinkowskiSq_sub_comm z 3 0, complexMinkowskiSq_sub_comm z 2 1,
      complexMinkowskiSq_sub_comm z 3 1, complexMinkowskiSq_sub_comm z 2 0,
      mul_comm (complexMinkowskiSq (z 1 - z 3))]

theorem conformalCrossRatios_swap13 (z : Fin 4 → Fin 4 → ℂ) :
    conformalCrossRatioU (z ∘ Equiv.swap 1 3) = conformalCrossRatioV z ∧
      conformalCrossRatioV (z ∘ Equiv.swap 1 3) = conformalCrossRatioU z := by
  have hp0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
  have hp1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
  have hp2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
  have hp3 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
  dsimp [conformalCrossRatioU, conformalCrossRatioV]
  simp only [hp0, hp1, hp2, hp3]
  constructor
  · rw [complexMinkowskiSq_sub_comm z 2 1, complexMinkowskiSq_sub_comm z 3 1]
  · rw [complexMinkowskiSq_sub_comm z 3 2, complexMinkowskiSq_sub_comm z 3 1]

theorem conformalCrossRatios_swap01 {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain 4) :
    conformalCrossRatioU (z ∘ Equiv.swap 0 1) = conformalCrossRatioU z / conformalCrossRatioV z ∧
      conformalCrossRatioV (z ∘ Equiv.swap 0 1) = (conformalCrossRatioV z)⁻¹ := by
  have hp0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have hp1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have hp2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have hp3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  have h01 : complexMinkowskiSq (z 0 - z 1) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  have h23 : complexMinkowskiSq (z 2 - z 3) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  have h02 : complexMinkowskiSq (z 0 - z 2) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  have h13 : complexMinkowskiSq (z 1 - z 3) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  have h03 : complexMinkowskiSq (z 0 - z 3) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  have h12 : complexMinkowskiSq (z 1 - z 2) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  dsimp [conformalCrossRatioU, conformalCrossRatioV]
  simp only [hp0, hp1, hp2, hp3]
  rw [complexMinkowskiSq_sub_comm z 1 0]
  constructor <;> · field_simp [h01, h23, h02, h13, h03, h12]

theorem conformalCrossRatios_swap12 {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain 4) :
    conformalCrossRatioU (z ∘ Equiv.swap 1 2) = (conformalCrossRatioU z)⁻¹ ∧
      conformalCrossRatioV (z ∘ Equiv.swap 1 2) =
        conformalCrossRatioV z / conformalCrossRatioU z := by
  have hp0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have hp1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have hp2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have hp3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have h01 : complexMinkowskiSq (z 0 - z 1) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  have h23 : complexMinkowskiSq (z 2 - z 3) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  have h02 : complexMinkowskiSq (z 0 - z 2) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  have h13 : complexMinkowskiSq (z 1 - z 3) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  have h03 : complexMinkowskiSq (z 0 - z 3) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  have h12 : complexMinkowskiSq (z 1 - z 2) ≠ 0 :=
    complexMinkowskiSq_diff_ne_zero_of_mem_pairwiseCutDomain (by decide) hz
  dsimp [conformalCrossRatioU, conformalCrossRatioV]
  simp only [hp0, hp1, hp2, hp3]
  rw [complexMinkowskiSq_sub_comm z 2 1]
  constructor <;> · field_simp [h01, h23, h02, h13, h03, h12]

def zDiamond4 : Fin 4 → Fin 4 → ℂ :=
  ![![0, 2 - Complex.I, 0, 0],
    ![0, 0, 2 - Complex.I, 0],
    ![0, -2 + Complex.I, 0, 0],
    ![0, 0, -2 + Complex.I, 0]]

def cycTriple4 (m : Fin 4) (k : Fin 3) : Fin 4 :=
  m + ⟨k.val + 1, by omega⟩

private lemma zDiamond4_adj_sq (i : Fin 4) :
    complexMinkowskiSq (zDiamond4 i - zDiamond4 (i + 1)) = (-6 : ℂ) + 8 * Complex.I := by
  fin_cases i <;>
  · apply Complex.ext <;>
      simp [complexMinkowskiSq_explicit, zDiamond4, sq] <;> norm_num

private lemma zDiamond4_opp_sq (i : Fin 4) :
    complexMinkowskiSq (zDiamond4 i - zDiamond4 (i + 2)) = (-12 : ℂ) + 16 * Complex.I := by
  fin_cases i <;>
  · apply Complex.ext <;>
      simp [complexMinkowskiSq_explicit, zDiamond4, sq] <;> norm_num

private lemma zDiamond4_prev_sq (i : Fin 4) :
    complexMinkowskiSq (zDiamond4 i - zDiamond4 (i + 3)) = (-6 : ℂ) + 8 * Complex.I := by
  fin_cases i <;>
  · apply Complex.ext <;>
      simp [complexMinkowskiSq_explicit, zDiamond4, sq] <;> norm_num

private lemma zDiamond4_adj3_opp_sq (i : Fin 4) :
    complexMinkowskiSq (zDiamond4 (i + 1) - zDiamond4 (i + 3)) = (-12 : ℂ) + 16 * Complex.I := by
  fin_cases i <;>
  · apply Complex.ext <;>
      simp [complexMinkowskiSq_explicit, zDiamond4, sq] <;> norm_num

theorem zDiamond4_mem_pairwiseCutDomain : zDiamond4 ∈ pairwiseCutDomain 4 := by
  intro i j hij hray
  have him : (complexMinkowskiSq (zDiamond4 i - zDiamond4 j)).im ≠ 0 := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact False.elim (hij rfl)
      | (simp [complexMinkowskiSq_explicit, zDiamond4, sq]; norm_num)
  exact him hray.1

private lemma cycTriple4_diff01 (m : Fin 4) : cycTriple4 m 1 = cycTriple4 m 0 + 1 := by
  fin_cases m <;> decide

private lemma cycTriple4_diff12 (m : Fin 4) : cycTriple4 m 2 = cycTriple4 m 1 + 1 := by
  fin_cases m <;> decide

private lemma cycTriple4_diff02 (m : Fin 4) : cycTriple4 m 2 = cycTriple4 m 0 + 2 := by
  fin_cases m <;> decide

private lemma zDiamond4_cycTriple_mem_extendedTube (m : Fin 4) :
    (zDiamond4 ∘ cycTriple4 m) ∈ extended_tube_n 3 := by
  have h1 := mem_extendedTube_of_mem_kwPositiveSet3 (π := 1) (z := zDiamond4 ∘ cycTriple4 m) ?_
  · simpa using h1
  · dsimp [kwPositiveSet3]
    have h01 : complexMinkowskiSq
        (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 1)) =
        (-6 : ℂ) + 8 * Complex.I := by
      rw [cycTriple4_diff01 m]
      exact zDiamond4_adj_sq (cycTriple4 m 0)
    have h12 : complexMinkowskiSq
        (zDiamond4 (cycTriple4 m 1) - zDiamond4 (cycTriple4 m 2)) =
        (-6 : ℂ) + 8 * Complex.I := by
      rw [cycTriple4_diff12 m]
      exact zDiamond4_adj_sq (cycTriple4 m 1)
    have h02 : complexMinkowskiSq
        (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 2)) =
        (-12 : ℂ) + 16 * Complex.I := by
      rw [cycTriple4_diff02 m]
      exact zDiamond4_opp_sq (cycTriple4 m 0)
    change
      0 < (complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 1))).im ∧
        0 < (complexMinkowskiSq (zDiamond4 (cycTriple4 m 1) - zDiamond4 (cycTriple4 m 2))).im ∧
        (complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 1)) *
          complexMinkowskiSq (zDiamond4 (cycTriple4 m 1) - zDiamond4 (cycTriple4 m 2))).im < 0 ∧
        0 < (complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 1)) *
          complexMinkowskiSq (zDiamond4 (cycTriple4 m 1) - zDiamond4 (cycTriple4 m 2))).im ^ 2 -
          (complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 1)) +
            complexMinkowskiSq (zDiamond4 (cycTriple4 m 1) - zDiamond4 (cycTriple4 m 2)) -
            complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 2))).re *
            (complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 1)) +
              complexMinkowskiSq (zDiamond4 (cycTriple4 m 1) - zDiamond4 (cycTriple4 m 2)) -
              complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 2))).im *
            (complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 1)) *
              complexMinkowskiSq (zDiamond4 (cycTriple4 m 1) - zDiamond4 (cycTriple4 m 2))).im +
          (complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 1)) *
            complexMinkowskiSq (zDiamond4 (cycTriple4 m 1) - zDiamond4 (cycTriple4 m 2))).re *
            (complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 1)) +
              complexMinkowskiSq (zDiamond4 (cycTriple4 m 1) - zDiamond4 (cycTriple4 m 2)) -
              complexMinkowskiSq (zDiamond4 (cycTriple4 m 0) - zDiamond4 (cycTriple4 m 2))).im ^ 2
    rw [h01, h12, h02]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    norm_num

private def offsetFin4 : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2

private lemma cycTriple4_offsetFin4 :
    ∀ p : Fin 4 × Fin 4, p.2 ≠ p.1 → cycTriple4 p.1 (offsetFin4 (p.2 - p.1)) = p.2 := by
  decide

theorem zDiamond4_three_subtuple_mem_permutedExtendedTube {ψ : Fin 3 → Fin 4}
    (hψ : Function.Injective ψ) :
    (zDiamond4 ∘ ψ) ∈ permutedExtendedTube 3 := by
  have hm_ex : ∃ m : Fin 4, ∀ k : Fin 3, ψ k ≠ m := by
    by_contra h_none
    push Not at h_none
    have hle := Fintype.card_le_of_surjective ψ h_none
    simp at hle
  rcases hm_ex with ⟨m, hm⟩
  let f : Fin 3 → Fin 3 := fun k => offsetFin4 (ψ k - m)
  have h_comp : cycTriple4 m ∘ f = ψ :=
    funext fun k => cycTriple4_offsetFin4 (m, ψ k) (hm k)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hf
    apply hψ
    have hc : cycTriple4 m (f k₁) = cycTriple4 m (f k₂) := congrArg (cycTriple4 m) hf
    exact (congrFun h_comp k₁).symm.trans (hc.trans (congrFun h_comp k₂))
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have h_perm : zDiamond4 ∘ ψ = (zDiamond4 ∘ cycTriple4 m) ∘ σ := by
    ext k μ
    have hk : ψ k = cycTriple4 m (σ k) := (congrFun h_comp k).symm
    rw [Function.comp_apply, hk]
    rfl
  rw [h_perm]
  exact permutedExtendedTube_perm_invariant 3 σ
    (extended_tube_subset_permutedExtendedTube 3 (zDiamond4_cycTriple_mem_extendedTube m))

theorem exists_ball_zDiamond4_disjoint_permutedExtendedTube :
    ∃ r > 0, Disjoint (Metric.ball zDiamond4 r) (permutedExtendedTube 4) := by
  let ϕ : Equiv.Perm (Fin 4) → Fin 3 → Fin 4 := fun π =>
    let pa : Fin 4 := π.symm (π 0 + 1)
    let pc : Fin 4 := π.symm (π 0 + 3)
    if pa < pc then ![0, pa, pc] else ![0, pc, pa]
  have h1 : ∀ a : Fin 4, a + 1 ≠ a := by decide
  have h3 : ∀ a : Fin 4, a + 3 ≠ a := by decide
  have h13 : ∀ a : Fin 4, a + 1 ≠ a + 3 := by decide
  have hϕ_strict : ∀ π : Equiv.Perm (Fin 4), StrictMono (ϕ π) := by
    intro π
    let pa : Fin 4 := π.symm (π 0 + 1)
    let pc : Fin 4 := π.symm (π 0 + 3)
    have hpa0 : pa ≠ 0 := fun h => h1 (π 0) ((π.apply_symm_apply _).symm.trans (congrArg π h))
    have hpc0 : pc ≠ 0 := fun h => h3 (π 0) ((π.apply_symm_apply _).symm.trans (congrArg π h))
    have hpac : pa ≠ pc := fun h =>
      h13 (π 0) (((π.apply_symm_apply _).symm.trans (congrArg π h)).trans (π.apply_symm_apply _))
    have hpa_pos : (0 : Fin 4) < pa := Fin.pos_iff_ne_zero.mpr hpa0
    have hpc_pos : (0 : Fin 4) < pc := Fin.pos_iff_ne_zero.mpr hpc0
    by_cases hlt : pa < pc
    · have hdef : ϕ π = ![0, pa, pc] := ite_eq_left hlt
      rw [hdef]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · have hgt : pc < pa := lt_of_le_of_ne (le_of_not_gt hlt) hpac.symm
      have hdef : ϕ π = ![0, pc, pa] := ite_eq_right hlt
      rw [hdef]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  have hz_obs : ∀ π : Equiv.Perm (Fin 4),
      ((zDiamond4 ∘ π) ∘ ϕ π) ∈ kwObstructedSet3 1 := by
    intro π
    let pa : Fin 4 := π.symm (π 0 + 1)
    let pc : Fin 4 := π.symm (π 0 + 3)
    have h0 : π (ϕ π 0) = π 0 := by
      dsimp [ϕ, pa, pc]
      split_ifs <;> rfl
    have h12_cases : (π (ϕ π 1) = π 0 + 1 ∧ π (ϕ π 2) = π 0 + 3) ∨
        (π (ϕ π 1) = π 0 + 3 ∧ π (ϕ π 2) = π 0 + 1) := by
      dsimp [ϕ, pa, pc]
      split_ifs
      · exact Or.inl ⟨π.apply_symm_apply _, π.apply_symm_apply _⟩
      · exact Or.inr ⟨π.apply_symm_apply _, π.apply_symm_apply _⟩
    have hw1 : complexMinkowskiSq
        (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 1))) = (-6 : ℂ) + 8 * Complex.I := by
      rw [h0]
      rcases h12_cases with ⟨ha, _⟩ | ⟨hc, _⟩
      · rw [ha]; exact zDiamond4_adj_sq (π 0)
      · rw [hc]; exact zDiamond4_prev_sq (π 0)
    have hw3 : complexMinkowskiSq
        (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 2))) = (-6 : ℂ) + 8 * Complex.I := by
      rw [h0]
      rcases h12_cases with ⟨_, hc⟩ | ⟨_, ha⟩
      · rw [hc]; exact zDiamond4_prev_sq (π 0)
      · rw [ha]; exact zDiamond4_adj_sq (π 0)
    have hw2 : complexMinkowskiSq
        (zDiamond4 (π (ϕ π 1)) - zDiamond4 (π (ϕ π 2))) = (-12 : ℂ) + 16 * Complex.I := by
      rcases h12_cases with ⟨ha, hc⟩ | ⟨hc, ha⟩
      · rw [ha, hc]; exact zDiamond4_adj3_opp_sq (π 0)
      · rw [ha, hc, ← neg_sub (zDiamond4 (π 0 + 1)), complexMinkowskiSq_neg]
        exact zDiamond4_adj3_opp_sq (π 0)
    dsimp [kwObstructedSet3]
    change
      0 < (complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 1)))).im ∧
        0 < (complexMinkowskiSq (zDiamond4 (π (ϕ π 1)) - zDiamond4 (π (ϕ π 2)))).im ∧
        0 < (complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 1))) +
          complexMinkowskiSq (zDiamond4 (π (ϕ π 1)) - zDiamond4 (π (ϕ π 2))) -
          complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 2)))).im ∧
        (complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 1))) *
          complexMinkowskiSq (zDiamond4 (π (ϕ π 1)) - zDiamond4 (π (ϕ π 2)))).im < 0 ∧
        (complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 1))) *
          complexMinkowskiSq (zDiamond4 (π (ϕ π 1)) - zDiamond4 (π (ϕ π 2)))).im ^ 2 -
          (complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 1))) +
            complexMinkowskiSq (zDiamond4 (π (ϕ π 1)) - zDiamond4 (π (ϕ π 2))) -
            complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 2)))).re *
            (complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 1))) +
              complexMinkowskiSq (zDiamond4 (π (ϕ π 1)) - zDiamond4 (π (ϕ π 2))) -
              complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 2)))).im *
            (complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 1))) *
              complexMinkowskiSq (zDiamond4 (π (ϕ π 1)) - zDiamond4 (π (ϕ π 2)))).im +
          (complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 1))) *
            complexMinkowskiSq (zDiamond4 (π (ϕ π 1)) - zDiamond4 (π (ϕ π 2)))).re *
            (complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 1))) +
              complexMinkowskiSq (zDiamond4 (π (ϕ π 1)) - zDiamond4 (π (ϕ π 2))) -
              complexMinkowskiSq (zDiamond4 (π (ϕ π 0)) - zDiamond4 (π (ϕ π 2)))).im ^ 2 < 0
    rw [hw1, hw2, hw3]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    norm_num
  let U : Set (Fin 4 → Fin 4 → ℂ) :=
    ⋂ π : Equiv.Perm (Fin 4), (fun z : Fin 4 → Fin 4 → ℂ => (z ∘ π) ∘ ϕ π) ⁻¹' kwObstructedSet3 1
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun π =>
    (isOpen_kwObstructedSet3 1).preimage
      (continuous_pi fun i => continuous_apply (π (ϕ π i)))
  have hU_mem : zDiamond4 ∈ U := Set.mem_iInter.mpr hz_obs
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open zDiamond4 hU_mem
  refine ⟨r, hr, Set.disjoint_left.mpr fun z hz_ball hz_perm => ?_⟩
  rcases Set.mem_iUnion.mp hz_perm with ⟨π, hzπ⟩
  have hz_obs_z : ((z ∘ π) ∘ ϕ π) ∈ kwObstructedSet3 1 := Set.mem_iInter.mp (hr_sub hz_ball) π
  have h_not3 : ((z ∘ π) ∘ ϕ π) ∉ extended_tube_n 3 := by
    have h_res := not_mem_extendedTube_of_mem_kwObstructedSet3 hz_obs_z
    simpa using h_res
  exact h_not3 (extended_tube_comp_strictMono (hϕ_strict π) hzπ)

theorem zDiamond4_not_mem_closure_permutedExtendedTube_four :
    zDiamond4 ∉ closure (permutedExtendedTube 4) := by
  obtain ⟨r, hr, h_disj⟩ := exists_ball_zDiamond4_disjoint_permutedExtendedTube
  intro h_cl
  obtain ⟨y, hy_perm, hy_dist⟩ := Metric.mem_closure_iff.mp h_cl r hr
  have hy_ball : y ∈ Metric.ball zDiamond4 r := by
    rw [Metric.mem_ball, dist_comm]
    exact hy_dist
  exact Set.disjoint_left.mp h_disj hy_ball hy_perm

theorem zDiamond4_not_mem_permutedExtendedTube_four :
    zDiamond4 ∉ permutedExtendedTube 4 :=
  fun h => zDiamond4_not_mem_closure_permutedExtendedTube_four (subset_closure h)

def threeSubtupleTube4 : Set (Fin 4 → Fin 4 → ℂ) :=
  { z | ∀ ψ : Fin 3 → Fin 4, Function.Injective ψ → (z ∘ ψ) ∈ permutedExtendedTube 3 }

theorem isOpen_threeSubtupleTube4 : IsOpen threeSubtupleTube4 := by
  classical
  have h_eq : threeSubtupleTube4 =
      ⋂ ψ : Fin 3 → Fin 4, if Function.Injective ψ then
        (fun z : Fin 4 → Fin 4 → ℂ => z ∘ ψ) ⁻¹' permutedExtendedTube 3 else Set.univ := by
    ext z
    simp [threeSubtupleTube4]
  rw [h_eq]
  refine isOpen_iInter_of_finite fun ψ => ?_
  by_cases hψ : Function.Injective ψ
  · rw [ite_eq_left hψ]
    exact (isOpen_permutedExtendedTube 3).preimage (continuous_pi fun i => continuous_apply (ψ i))
  · rw [ite_eq_right hψ]
    exact isOpen_univ

theorem permutedExtendedTube_four_ssubset_threeSubtupleTube4 :
    permutedExtendedTube 4 ⊂ threeSubtupleTube4 := by
  refine ⟨fun _ hz _ hψ => permutedExtendedTube_comp_injective hψ hz, ?_⟩
  intro h_sub
  exact zDiamond4_not_mem_permutedExtendedTube_four
    (h_sub fun _ hψ => zDiamond4_three_subtuple_mem_permutedExtendedTube hψ)

private lemma exists_third_fin4 (i j : Fin 4) : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

def zStar4Cut : Fin 4 → Fin 4 → ℂ :=
  ![zStar3 0, zStar3 1, zStar3 2, 0]

theorem threeSubtupleTube4_ssubset_pairwiseCutDomain_four :
    threeSubtupleTube4 ⊂ pairwiseCutDomain 4 := by
  refine ⟨?_, ?_⟩
  · intro z hz i j hij
    obtain ⟨k, hki, hkj⟩ := exists_third_fin4 i j
    let ψ : Fin 3 → Fin 4 := ![i, j, k]
    have hψ : Function.Injective ψ := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [ψ, hij.symm, hki.symm, hkj.symm]
    have h3 : (z ∘ ψ) ∈ pairwiseCutDomain 3 :=
      permutedExtendedTube_subset_pairwiseCutDomain 3 (hz ψ hψ)
    exact h3 0 1 (by decide)
  · intro h_sub
    have hzStar4_cut : zStar4Cut ∈ pairwiseCutDomain 4 := by
      intro i j hij hray
      have him : (complexMinkowskiSq (zStar4Cut i - zStar4Cut j)).im ≠ 0 := by
        fin_cases i <;> fin_cases j <;>
          first
          | exact False.elim (hij rfl)
          | (simp [complexMinkowskiSq_explicit, zStar4Cut, zStar3, xEq3, sq]; norm_num)
      exact him hray.1
    have h3 : (zStar4Cut ∘ Fin.castSucc) ∈ permutedExtendedTube 3 :=
      h_sub hzStar4_cut Fin.castSucc (Fin.castSucc_injective 3)
    have h_eq : zStar4Cut ∘ Fin.castSucc = zStar3 := by
      ext i μ
      fin_cases i <;> rfl
    rw [h_eq] at h3
    exact zStar3_not_mem_permutedExtendedTube h3

theorem phase3_1_fourPoint_structure_and_obstruction_summary :
    permutedExtendedTube 4 = (⋃ k : Fin 12, extendedTubeBranch4 k) ∧
      permutedExtendedTube 4 ⊂ threeSubtupleTube4 ∧
      threeSubtupleTube4 ⊂ pairwiseCutDomain 4 ∧
      zDiamond4 ∈ pairwiseCutDomain 4 ∧
      (∀ ψ : Fin 3 → Fin 4, Function.Injective ψ → (zDiamond4 ∘ ψ) ∈ permutedExtendedTube 3) ∧
      zDiamond4 ∉ closure (permutedExtendedTube 4) ∧
      AnalyticOnNhd ℂ conformalCrossRatioU (pairwiseCutDomain 4) ∧
      AnalyticOnNhd ℂ conformalCrossRatioV (pairwiseCutDomain 4) ∧
      (∀ Ω : Set (Fin 4 → Fin 4 → ℂ),
        IsHolomorphicExtensionDomain (permutedExtendedTube 4) Ω →
          AnalyticOnNhd ℂ conformalCrossRatioU Ω ∧
            AnalyticOnNhd ℂ conformalCrossRatioV Ω ∧
            ∀ z ∈ Ω, conformalCrossRatioU z ≠ 0 ∧ conformalCrossRatioV z ≠ 0) ∧
      (∀ z : Fin 4 → Fin 4 → ℂ,
        conformalCrossRatioU (z ∘ Equiv.swap 1 3) = conformalCrossRatioV z ∧
          conformalCrossRatioV (z ∘ Equiv.swap 1 3) = conformalCrossRatioU z) ∧
      (∀ z ∈ pairwiseCutDomain 4,
        (conformalCrossRatioU (z ∘ Equiv.swap 0 1) =
            conformalCrossRatioU z / conformalCrossRatioV z ∧
          conformalCrossRatioV (z ∘ Equiv.swap 0 1) = (conformalCrossRatioV z)⁻¹) ∧
        (conformalCrossRatioU (z ∘ Equiv.swap 1 2) = (conformalCrossRatioU z)⁻¹ ∧
          conformalCrossRatioV (z ∘ Equiv.swap 1 2) =
            conformalCrossRatioV z / conformalCrossRatioU z)) :=
  ⟨permutedExtendedTube_four_eq_union_twelve_branches,
    permutedExtendedTube_four_ssubset_threeSubtupleTube4,
    threeSubtupleTube4_ssubset_pairwiseCutDomain_four,
    zDiamond4_mem_pairwiseCutDomain,
    fun _ hψ => zDiamond4_three_subtuple_mem_permutedExtendedTube hψ,
    zDiamond4_not_mem_closure_permutedExtendedTube_four,
    analyticOnNhd_conformalCrossRatioU,
    analyticOnNhd_conformalCrossRatioV,
    fun _ hΩ => analyticOnNhd_conformalCrossRatios_of_holomorphicExtension hΩ,
    conformalCrossRatios_swap13,
    fun _ hz => ⟨conformalCrossRatios_swap01 hz, conformalCrossRatios_swap12 hz⟩⟩


def subdivFrac (n : ℕ) (ε₀ : ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then 0
  else if i.val < n - 2 then ((i.val : ℝ) / ((n - 2 : ℕ) : ℝ)) * ε₀
  else 1

lemma subdivFrac_zero {n : ℕ} (ε₀ : ℝ) {i : Fin n} (hi : i.val = 0) :
    subdivFrac n ε₀ i = 0 := by
  simp [subdivFrac, hi]

lemma subdivFrac_penult {n : ℕ} (hn : 3 ≤ n) (ε₀ : ℝ) :
    subdivFrac n ε₀ ⟨n - 2, by omega⟩ = 1 := by
  have h0 : n - 2 ≠ 0 := by omega
  simp [subdivFrac, h0]

lemma subdivFrac_nonneg {n : ℕ} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (i : Fin n) :
    0 ≤ subdivFrac n ε₀ i := by
  dsimp [subdivFrac]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hε₀
  · exact zero_le_one

lemma subdivFrac_lt_eps {n : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {i : Fin n} (hi : i.val < n - 2) :
    subdivFrac n ε₀ i < ε₀ := by
  dsimp [subdivFrac]
  split_ifs with h0
  · exact hε₀
  · have hlt : (i.val : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hi
    have hpos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : (i.val : ℝ) / ((n - 2 : ℕ) : ℝ) < 1 := (div_lt_one hpos).mpr hlt
    calc ((i.val : ℝ) / ((n - 2 : ℕ) : ℝ)) * ε₀ < 1 * ε₀ := mul_lt_mul_of_pos_right hdiv hε₀
      _ = ε₀ := one_mul ε₀

lemma subdivFrac_strictMono_prefix {n : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1)
    {i j : Fin n} (hij : i < j) (hj : j.val ≤ n - 2) :
    subdivFrac n ε₀ i < subdivFrac n ε₀ j := by
  have hijv : i.val < j.val := hij
  have hi_lt : i.val < n - 2 := lt_of_lt_of_le hijv hj
  have hj0 : j.val ≠ 0 := by omega
  by_cases hi0 : i.val = 0
  · rw [subdivFrac_zero ε₀ hi0]
    dsimp [subdivFrac]
    rw [ite_eq_right hj0]
    split_ifs with hj_lt
    · have hpos_j : (0 : ℝ) < (j.val : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos_n : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_pos (div_pos hpos_j hpos_n) hε₀
    · exact zero_lt_one
  · by_cases hj_lt : j.val < n - 2
    · dsimp [subdivFrac]
      rw [ite_eq_right hi0, ite_eq_left hi_lt, ite_eq_right hj0, ite_eq_left hj_lt]
      have hpos_n : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt_num : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hijv
      exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt_num hpos_n) hε₀
    · dsimp [subdivFrac]
      rw [ite_eq_right hj0, ite_eq_right hj_lt]
      have hi_lt' : subdivFrac n ε₀ i < ε₀ := subdivFrac_lt_eps hε₀ hi_lt
      have h_eq : (if i.val = 0 then 0
          else if i.val < n - 2 then ((i.val : ℝ) / ((n - 2 : ℕ) : ℝ)) * ε₀ else 1) =
          subdivFrac n ε₀ i := rfl
      rw [h_eq]
      exact lt_trans hi_lt' hε₁

def subdivEmbed (n : ℕ) (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ)
    (δ : Fin (n - 3) → Fin 4 → ℂ) (i : Fin n) : Fin 4 → ℂ :=
  if i.val = 0 then a 0
  else if h2 : i.val - 1 < n - 3 then
    ((1 - subdivFrac n ε₀ i : ℝ) : ℂ) • a 0 + ((subdivFrac n ε₀ i : ℝ) : ℂ) • a 1 +
      δ ⟨i.val - 1, h2⟩
  else if i.val = n - 2 then a 1
  else a 2

def subdivAnchorIdx (n : ℕ) (hn : 3 ≤ n) : Fin 3 → Fin n :=
  ![⟨0, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩]

lemma subdivAnchorIdx_strictMono (n : ℕ) (hn : 3 ≤ n) : StrictMono (subdivAnchorIdx n hn) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [subdivAnchorIdx, Fin.lt_def] at hij ⊢ <;> omega

lemma subdivAnchorIdx_injective (n : ℕ) (hn : 3 ≤ n) : Function.Injective (subdivAnchorIdx n hn) :=
  (subdivAnchorIdx_strictMono n hn).injective

lemma subdivEmbed_anchorIdx {n : ℕ} (hn : 3 ≤ n) (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ)
    (δ : Fin (n - 3) → Fin 4 → ℂ) :
    (subdivEmbed n ε₀ a δ) ∘ subdivAnchorIdx n hn = a := by
  ext k μ
  fin_cases k
  · change subdivEmbed n ε₀ a δ ⟨0, by omega⟩ μ = a 0 μ
    simp [subdivEmbed]
  · change subdivEmbed n ε₀ a δ ⟨n - 2, by omega⟩ μ = a 1 μ
    have h0 : n - 2 ≠ 0 := by omega
    have hlt : ¬ (n - 2 - 1 < n - 3) := by omega
    simp [subdivEmbed, h0, hlt]
  · change subdivEmbed n ε₀ a δ ⟨n - 1, by omega⟩ μ = a 2 μ
    have h0 : n - 1 ≠ 0 := by omega
    have hlt : ¬ (n - 1 - 1 < n - 3) := by omega
    have hne : n - 1 ≠ n - 2 := by omega
    simp [subdivEmbed, h0, hlt, hne]

lemma subdivEmbed_zero_at_zero {n : ℕ} (hn : 3 ≤ n) (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ)
    (δ : Fin (n - 3) → Fin 4 → ℂ) :
    subdivEmbed n ε₀ a δ ⟨0, by omega⟩ = a 0 := by
  simp [subdivEmbed]

lemma subdivEmbed_zero_at_penult {n : ℕ} (hn : 3 ≤ n) (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ)
    (δ : Fin (n - 3) → Fin 4 → ℂ) :
    subdivEmbed n ε₀ a δ ⟨n - 2, by omega⟩ = a 1 := by
  have h0 : n - 2 ≠ 0 := by omega
  have hlt : ¬ (n - 2 - 1 < n - 3) := by omega
  simp [subdivEmbed, h0, hlt]

lemma subdivEmbed_zero_at_last {n : ℕ} (hn : 3 ≤ n) (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ)
    (δ : Fin (n - 3) → Fin 4 → ℂ) :
    subdivEmbed n ε₀ a δ ⟨n - 1, by omega⟩ = a 2 := by
  have h0 : n - 1 ≠ 0 := by omega
  have hlt : ¬ (n - 1 - 1 < n - 3) := by omega
  have hne : n - 1 ≠ n - 2 := by omega
  simp [subdivEmbed, h0, hlt, hne]

lemma subdivEmbed_zero_of_le_penult {n : ℕ} (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ)
    {i : Fin n} (hi : i.val ≤ n - 2) :
    subdivEmbed n ε₀ a 0 i =
      ((1 - subdivFrac n ε₀ i : ℝ) : ℂ) • a 0 +
        ((subdivFrac n ε₀ i : ℝ) : ℂ) • a 1 := by
  dsimp [subdivEmbed]
  split_ifs with h0 hlt heq
  · rw [subdivFrac_zero ε₀ h0]
    ext μ
    simp
  · ext μ
    simp
  · have h3n : 3 ≤ n := by omega
    have hidx : i = ⟨n - 2, by omega⟩ := Fin.ext heq
    rw [hidx, subdivFrac_penult h3n ε₀]
    ext μ
    simp
  · exfalso
    omega

lemma subdivEmbed_zero_diff_of_le_penult {n : ℕ} (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ)
    {i j : Fin n} (hi : i.val ≤ n - 2) (hj : j.val ≤ n - 2) :
    subdivEmbed n ε₀ a 0 i - subdivEmbed n ε₀ a 0 j =
      ((subdivFrac n ε₀ j - subdivFrac n ε₀ i : ℝ) : ℂ) • (a 0 - a 1) := by
  rw [subdivEmbed_zero_of_le_penult ε₀ a hi, subdivEmbed_zero_of_le_penult ε₀ a hj]
  ext μ
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma subdivEmbed_lorentz_smul (n : ℕ) (ε₀ : ℝ) (Λ : SpecialSpecialComplexLorentzGroup)
    (a : Fin 3 → Fin 4 → ℂ) (δ : Fin (n - 3) → Fin 4 → ℂ) :
    subdivEmbed n ε₀ (Λ • a) (Λ • δ) = Λ • subdivEmbed n ε₀ a δ := by
  ext i μ
  change subdivEmbed n ε₀ (Λ • a) (Λ • δ) i μ = (Λ.val.val *ᵥ subdivEmbed n ε₀ a δ i) μ
  dsimp [subdivEmbed]
  split_ifs
  · rfl
  · change (((1 - subdivFrac n ε₀ i : ℝ) : ℂ) • (Λ.val.val *ᵥ a 0) +
        ((subdivFrac n ε₀ i : ℝ) : ℂ) • (Λ.val.val *ᵥ a 1) +
        Λ.val.val *ᵥ δ ⟨i.val - 1, _⟩) μ =
      (Λ.val.val *ᵥ (((1 - subdivFrac n ε₀ i : ℝ) : ℂ) • a 0 +
        ((subdivFrac n ε₀ i : ℝ) : ℂ) • a 1 + δ ⟨i.val - 1, _⟩)) μ
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  · rfl
  · rfl

private lemma subdivEmbed_succ {n : ℕ} (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ)
    (δ : Fin (n - 3) → Fin 4 → ℂ) (k : Fin (n - 3)) :
    subdivEmbed n ε₀ a δ ⟨k.val + 1, by have := k.isLt; omega⟩ =
      ((1 - subdivFrac n ε₀ ⟨k.val + 1, by have := k.isLt; omega⟩ : ℝ) : ℂ) • a 0 +
        ((subdivFrac n ε₀ ⟨k.val + 1, by have := k.isLt; omega⟩ : ℝ) : ℂ) • a 1 + δ k := by
  let idx : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  have hlt : k.val < n - 3 := k.isLt
  have hlt1 : idx.val - 1 < n - 3 := by dsimp [idx]; omega
  have h0 : idx.val ≠ 0 := by dsimp [idx]; omega
  change subdivEmbed n ε₀ a δ idx =
    ((1 - subdivFrac n ε₀ idx : ℝ) : ℂ) • a 0 + ((subdivFrac n ε₀ idx : ℝ) : ℂ) • a 1 + δ k
  unfold subdivEmbed
  rw [ite_eq_right h0, dite_eq_left hlt1]
  have hidx : (⟨idx.val - 1, hlt1⟩ : Fin (n - 3)) = k := Fin.ext (by dsimp [idx])
  rw [hidx]

lemma subdivEmbed_convex_comb (n : ℕ) (ε₀ t : ℝ)
    (a₁ a₂ : Fin 3 → Fin 4 → ℂ) (δ₁ δ₂ : Fin (n - 3) → Fin 4 → ℂ) :
    ((1 - t : ℝ) : ℂ) • subdivEmbed n ε₀ a₁ δ₁ + ((t : ℝ) : ℂ) • subdivEmbed n ε₀ a₂ δ₂ =
      subdivEmbed n ε₀ (((1 - t : ℝ) : ℂ) • a₁ + ((t : ℝ) : ℂ) • a₂)
        (((1 - t : ℝ) : ℂ) • δ₁ + ((t : ℝ) : ℂ) • δ₂) := by
  ext i μ
  dsimp [subdivEmbed]
  split_ifs <;> simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  ring

def subdivAnchorProj (n : ℕ) (hn : 3 ≤ n) (z : Fin n → Fin 4 → ℂ) : Fin 3 → Fin 4 → ℂ :=
  z ∘ subdivAnchorIdx n hn

def subdivResidProj (n : ℕ) (ε₀ : ℝ) (z : Fin n → Fin 4 → ℂ) (m : Fin (n - 3)) : Fin 4 → ℂ :=
  let i : Fin n := ⟨m.val + 1, by have := m.isLt; omega⟩
  z i - (((1 - subdivFrac n ε₀ i : ℝ) : ℂ) • z ⟨0, by have := m.isLt; omega⟩ +
    ((subdivFrac n ε₀ i : ℝ) : ℂ) • z ⟨n - 2, by have := m.isLt; omega⟩)

lemma continuous_subdivEmbed_of_continuous {X : Type*} [TopologicalSpace X]
    (n : ℕ) (ε₀ : ℝ) {fa : X → Fin 3 → Fin 4 → ℂ} {fδ : X → Fin (n - 3) → Fin 4 → ℂ}
    (hfa : Continuous fa) (hfδ : Continuous fδ) :
    Continuous (fun x => subdivEmbed n ε₀ (fa x) (fδ x)) := by
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  dsimp [subdivEmbed]
  split_ifs with h0 hlt heq
  · exact (continuous_apply μ).comp ((continuous_apply 0).comp hfa)
  · refine (Continuous.add ?_ ?_).add
      ((continuous_apply μ).comp ((continuous_apply (⟨i.val - 1, hlt⟩ : Fin (n - 3))).comp hfδ))
    · exact continuous_const.mul ((continuous_apply μ).comp ((continuous_apply 0).comp hfa))
    · exact continuous_const.mul ((continuous_apply μ).comp ((continuous_apply 1).comp hfa))
  · exact (continuous_apply μ).comp ((continuous_apply 1).comp hfa)
  · exact (continuous_apply μ).comp ((continuous_apply 2).comp hfa)

def subdivHomeo (n : ℕ) (hn : 3 ≤ n) (ε₀ : ℝ) :
    ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) ≃ₜ (Fin n → Fin 4 → ℂ) where
  toFun p := subdivEmbed n ε₀ p.1 p.2
  invFun z := (subdivAnchorProj n hn z, subdivResidProj n ε₀ z)
  left_inv p := by
    ext k μ
    · have ha := subdivEmbed_anchorIdx hn ε₀ p.1 p.2
      exact congrFun (congrFun ha k) μ
    · dsimp [subdivResidProj]
      have hz0 : subdivEmbed n ε₀ p.1 p.2 ⟨0, by omega⟩ = p.1 0 :=
        subdivEmbed_zero_at_zero hn ε₀ p.1 p.2
      have hzp : subdivEmbed n ε₀ p.1 p.2 ⟨n - 2, by omega⟩ = p.1 1 :=
        subdivEmbed_zero_at_penult hn ε₀ p.1 p.2
      change (subdivEmbed n ε₀ p.1 p.2 ⟨k.val + 1, by have := k.isLt; omega⟩ -
          (((1 - subdivFrac n ε₀ ⟨k.val + 1, by have := k.isLt; omega⟩ : ℝ) : ℂ) •
              subdivEmbed n ε₀ p.1 p.2 ⟨0, by have := k.isLt; omega⟩ +
            ((subdivFrac n ε₀ ⟨k.val + 1, by have := k.isLt; omega⟩ : ℝ) : ℂ) •
              subdivEmbed n ε₀ p.1 p.2 ⟨n - 2, by have := k.isLt; omega⟩)) μ = p.2 k μ
      rw [hz0, hzp, subdivEmbed_succ]
      simp
  right_inv z := by
    ext i μ
    dsimp [subdivEmbed]
    split_ifs with h0 hlt heq
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]
      rfl
    · dsimp [subdivResidProj, subdivAnchorProj, subdivAnchorIdx]
      have hi_eq : (⟨(⟨i.val - 1, hlt⟩ : Fin (n - 3)).val + 1, by dsimp; omega⟩ : Fin n) = i := by
        ext; dsimp; omega
      simp [hi_eq]
    · have hip : i = ⟨n - 2, by omega⟩ := Fin.ext heq
      rw [hip]
      rfl
    · have hil : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hil]
      rfl
  continuous_toFun := continuous_subdivEmbed_of_continuous n ε₀ continuous_fst continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun k => continuous_pi fun μ => ?_
      change Continuous (fun z : Fin n → Fin 4 → ℂ => z (subdivAnchorIdx n hn k) μ)
      exact (continuous_apply μ).comp (continuous_apply (subdivAnchorIdx n hn k))
    · refine continuous_pi fun m => continuous_pi fun μ => ?_
      let i : Fin n := ⟨m.val + 1, by have := m.isLt; omega⟩
      let i0 : Fin n := ⟨0, by have := m.isLt; omega⟩
      let ip : Fin n := ⟨n - 2, by have := m.isLt; omega⟩
      change Continuous (fun z : Fin n → Fin 4 → ℂ =>
        z i μ - (((1 - subdivFrac n ε₀ i : ℝ) : ℂ) * z i0 μ +
          ((subdivFrac n ε₀ i : ℝ) : ℂ) * z ip μ))
      have hi_c : Continuous (fun z : Fin n → Fin 4 → ℂ => z i μ) :=
        (continuous_apply μ).comp (continuous_apply i)
      have h1 : Continuous (fun z : Fin n → Fin 4 → ℂ =>
          ((1 - subdivFrac n ε₀ i : ℝ) : ℂ) * z i0 μ) :=
        continuous_const.mul ((continuous_apply μ).comp (continuous_apply i0))
      have h2 : Continuous (fun z : Fin n → Fin 4 → ℂ =>
          ((subdivFrac n ε₀ i : ℝ) : ℂ) * z ip μ) :=
        continuous_const.mul ((continuous_apply μ).comp (continuous_apply ip))
      exact hi_c.sub (h1.add h2)

def hartogsDiscMapN (n : ℕ) (ε₀ : ℝ) (z : Fin n → Fin 4 → ℂ) (u : ℂ) : Fin n → Fin 4 → ℂ :=
  z + u • subdivEmbed n ε₀ vHartogs3 0

lemma contDiff_uncurry_hartogsDiscMapN (n : ℕ) (ε₀ : ℝ) :
    ContDiff ℂ 1 (Function.uncurry (hartogsDiscMapN n ε₀)) := by
  let L : (Fin n → Fin 4 → ℂ) × ℂ →L[ℂ] (Fin n → Fin 4 → ℂ) :=
    (ContinuousLinearMap.fst ℂ (Fin n → Fin 4 → ℂ) ℂ) +
      (ContinuousLinearMap.snd ℂ (Fin n → Fin 4 → ℂ) ℂ).smulRight (subdivEmbed n ε₀ vHartogs3 0)
  have h_eq : Function.uncurry (hartogsDiscMapN n ε₀) = L := by
    ext ⟨z, u⟩ i μ
    rfl
  rw [h_eq]
  exact L.contDiff

lemma hartogsDiscMapN_zero (n : ℕ) (ε₀ : ℝ) (z : Fin n → Fin 4 → ℂ) :
    hartogsDiscMapN n ε₀ z 0 = z := by
  ext i μ
  simp [hartogsDiscMapN]

lemma hartogsDiscMapN_subdivEmbed (n : ℕ) (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ) (u : ℂ) :
    hartogsDiscMapN n ε₀ (subdivEmbed n ε₀ a 0) u =
      subdivEmbed n ε₀ (hartogsDiscMap3 a u) 0 := by
  ext i μ
  dsimp [hartogsDiscMapN, hartogsDiscMap3, subdivEmbed]
  split_ifs with h0 hlt heq
  · simp
  · simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      add_zero]
    ring
  · simp
  · simp

private lemma isOpen_forward_light_cone_aux : IsOpen forward_light_cone := by
  change IsOpen { x : Fin 4 → ℝ | (0 : ℝ) < x 0 ∧ (0 : ℝ) < minkowskiInner x x }
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_apply 0)).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_minkowskiInner_diag)

private lemma complexLorentz_inv_smul_smul (Λ : SpecialSpecialComplexLorentzGroup)
    (v : Fin 4 → ℂ) : Λ⁻¹ • (Λ • v) = v := by
  change (Λ⁻¹.val.val) *ᵥ (Λ.val.val *ᵥ v) = v
  rw [Matrix.mulVec_mulVec]
  have hmul : Λ⁻¹.val.val * Λ.val.val = 1 := congrArg (fun g => g.val.val) (inv_mul_cancel Λ)
  rw [hmul, Matrix.one_mulVec]

private lemma complexLorentz_smul_inv_smul (Λ : SpecialSpecialComplexLorentzGroup)
    (v : Fin 4 → ℂ) : Λ • (Λ⁻¹ • v) = v := by
  change (Λ.val.val) *ᵥ (Λ⁻¹.val.val *ᵥ v) = v
  rw [Matrix.mulVec_mulVec]
  have hmul : Λ.val.val * Λ⁻¹.val.val = 1 := congrArg (fun g => g.val.val) (mul_inv_cancel Λ)
  rw [hmul, Matrix.one_mulVec]

lemma subdivEmbed_zero_mem_forward_tube {n : ℕ} (hn : 3 ≤ n) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hε₁ : ε₀ < 1) {w : Fin 3 → Fin 4 → ℂ} (hw : w ∈ forward_tube_n 3) :
    subdivEmbed n ε₀ w 0 ∈ forward_tube_n n := by
  have hc01 : (fun k => -((w 0 - w 1) k).im) ∈ forward_light_cone := hw 0 (by decide)
  have hc12 : (fun k => -((w 1 - w 2) k).im) ∈ forward_light_cone := hw 1 (by decide)
  intro i hi
  by_cases hi1 : i.val + 1 ≤ n - 2
  · have hi0 : i.val ≤ n - 2 := by omega
    have hi1' : (⟨i.val + 1, hi⟩ : Fin n).val ≤ n - 2 := hi1
    have hlt : i < ⟨i.val + 1, hi⟩ := Fin.lt_def.mpr (by dsimp; omega)
    have hdiff_frac : 0 < subdivFrac n ε₀ ⟨i.val + 1, hi⟩ - subdivFrac n ε₀ i :=
      sub_pos.mpr (subdivFrac_strictMono_prefix hε₀ hε₁ hlt hi1')
    have hdiff := subdivEmbed_zero_diff_of_le_penult ε₀ w hi0 hi1'
    have him :
        (fun k => -((subdivEmbed n ε₀ w 0 i - subdivEmbed n ε₀ w 0 ⟨i.val + 1, hi⟩) k).im) =
          (subdivFrac n ε₀ ⟨i.val + 1, hi⟩ - subdivFrac n ε₀ i) •
            (fun k => -((w 0 - w 1) k).im) := by
      ext k
      have hk := congrFun hdiff k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
      rw [hk, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    change (fun k => -((subdivEmbed n ε₀ w 0 i -
        subdivEmbed n ε₀ w 0 ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
    rw [him]
    exact forward_light_cone_smul_pos hdiff_frac hc01
  · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    have hi1_eq : (⟨i.val + 1, hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have h1 : subdivEmbed n ε₀ w 0 i = w 1 := by
      rw [hi_eq, subdivEmbed_zero_at_penult hn]
    have h2 : subdivEmbed n ε₀ w 0 ⟨i.val + 1, hi⟩ = w 2 := by
      rw [hi1_eq, subdivEmbed_zero_at_last hn]
    change (fun k => -((subdivEmbed n ε₀ w 0 i -
        subdivEmbed n ε₀ w 0 ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
    rw [h1, h2]
    exact hc12

lemma subdivEmbed_zero_mem_extended_tube {n : ℕ} (hn : 3 ≤ n) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hε₁ : ε₀ < 1) {a : Fin 3 → Fin 4 → ℂ} (ha : a ∈ extended_tube_n 3) :
    subdivEmbed n ε₀ a 0 ∈ extended_tube_n n := by
  rcases Set.mem_iUnion.mp ha with ⟨Λ, w, hw, h_eq⟩
  dsimp only at h_eq
  refine Set.mem_iUnion.mpr ⟨Λ, subdivEmbed n ε₀ w 0,
    subdivEmbed_zero_mem_forward_tube hn hε₀ hε₁ hw, ?_⟩
  have hΛ0 : (Λ • (0 : Fin (n - 3) → Fin 4 → ℂ)) = 0 := by
    ext k μ
    change (Λ.val.val *ᵥ (0 : Fin 4 → ℂ)) μ = 0
    simp
  calc Λ • subdivEmbed n ε₀ w 0 = subdivEmbed n ε₀ (Λ • w) (Λ • 0) :=
        (subdivEmbed_lorentz_smul n ε₀ Λ w 0).symm
    _ = subdivEmbed n ε₀ a 0 := by rw [hΛ0, h_eq]

private def revPrefixFun (n : ℕ) (i : Fin n) : Fin n :=
  if i.val ≤ n - 2 then ⟨n - 2 - i.val, by omega⟩ else i

private lemma revPrefixFun_involutive (n : ℕ) : Function.Involutive (revPrefixFun n) := by
  intro i
  dsimp [revPrefixFun]
  split_ifs with h1 h2
  · apply Fin.ext
    dsimp
    omega
  · exfalso
    dsimp at h2
    omega
  · rfl

private def permRevPrefix (n : ℕ) : Equiv.Perm (Fin n) :=
  (revPrefixFun_involutive n).toPerm (revPrefixFun n)

private lemma permRevPrefix_apply (n : ℕ) (i : Fin n) :
    permRevPrefix n i = if i.val ≤ n - 2 then ⟨n - 2 - i.val, by omega⟩ else i := rfl

private lemma subdivEmbed_zero_branch0_mem_permutedExtendedTube {n : ℕ} (hn : 3 ≤ n) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) {a : Fin 3 → Fin 4 → ℂ} (ha : a ∈ extendedTubeBranch3 0) :
    subdivEmbed n ε₀ a 0 ∈ permutedExtendedTube n := by
  rcases Set.mem_iUnion.mp ha with ⟨Λ, w, hw, h_eq⟩
  dsimp only at h_eq
  have hc01 : (fun k => -((w 0 - w 1) k).im) ∈ forward_light_cone := hw 0 (by decide)
  have hc12 : (fun k => -((w 1 - w 2) k).im) ∈ forward_light_cone := hw 1 (by decide)
  let wa : Fin 3 → Fin 4 → ℂ := ![w 1, w 0, w 2]
  have hwa : Λ • wa = a := by
    have hp0 : permMidThree 0 0 = 1 := rfl
    have hp1 : permMidThree 0 1 = 0 := rfl
    have hp2 : permMidThree 0 2 = 2 := rfl
    ext k μ
    fin_cases k
    · have h1 : (Λ • w 1) μ = a 0 μ := by
        have h := congrFun (congrFun h_eq 1) μ
        change (Λ • w 1) μ = a (permMidThree 0 1) μ at h
        rwa [hp1] at h
      exact h1
    · have h0 : (Λ • w 0) μ = a 1 μ := by
        have h := congrFun (congrFun h_eq 0) μ
        change (Λ • w 0) μ = a (permMidThree 0 0) μ at h
        rwa [hp0] at h
      exact h0
    · have h2 : (Λ • w 2) μ = a 2 μ := by
        have h := congrFun (congrFun h_eq 2) μ
        change (Λ • w 2) μ = a (permMidThree 0 2) μ at h
        rwa [hp2] at h
      exact h2
  have h_fwd : ((subdivEmbed n ε₀ wa 0) ∘ permRevPrefix n) ∈ forward_tube_n n := by
    intro i hi
    by_cases hi1 : i.val + 1 ≤ n - 2
    · let j₁ : Fin n := permRevPrefix n i
      let j₂ : Fin n := permRevPrefix n ⟨i.val + 1, hi⟩
      have hj₁_eq : j₁ = ⟨n - 2 - i.val, by omega⟩ := by
        change revPrefixFun n i = _
        dsimp [revPrefixFun]
        rw [ite_eq_left (by omega)]
      have hj₂_eq : j₂ = ⟨n - 2 - (i.val + 1), by omega⟩ := by
        change revPrefixFun n ⟨i.val + 1, hi⟩ = _
        dsimp [revPrefixFun]
        rw [ite_eq_left hi1]
      have hj₁_le : j₁.val ≤ n - 2 := by rw [hj₁_eq]; dsimp; omega
      have hj₂_le : j₂.val ≤ n - 2 := by rw [hj₂_eq]; dsimp; omega
      have hj_lt : j₂ < j₁ := by
        rw [hj₁_eq, hj₂_eq]
        exact Fin.lt_def.mpr (by dsimp; omega)
      have hdiff_frac : 0 < subdivFrac n ε₀ j₁ - subdivFrac n ε₀ j₂ :=
        sub_pos.mpr (subdivFrac_strictMono_prefix hε₀ hε₁ hj_lt hj₁_le)
      have hdiff := subdivEmbed_zero_diff_of_le_penult ε₀ wa hj₁_le hj₂_le
      have hwa01 : wa 0 - wa 1 = -(w 0 - w 1) := by
        ext k
        simp [wa]
      rw [hwa01] at hdiff
      have him :
          (fun k => -(((subdivEmbed n ε₀ wa 0 ∘ permRevPrefix n) i -
              (subdivEmbed n ε₀ wa 0 ∘ permRevPrefix n) ⟨i.val + 1, hi⟩) k).im) =
            (subdivFrac n ε₀ j₁ - subdivFrac n ε₀ j₂) • (fun k => -((w 0 - w 1) k).im) := by
        ext k
        rw [Pi.smul_apply, smul_eq_mul]
        have hk := congrFun hdiff k
        change (subdivEmbed n ε₀ wa 0 j₁ k - subdivEmbed n ε₀ wa 0 j₂ k) =
            ((subdivFrac n ε₀ j₂ - subdivFrac n ε₀ j₁ : ℝ) : ℂ) * (-(w 0 - w 1) k) at hk
        change -((subdivEmbed n ε₀ wa 0 j₁ k - subdivEmbed n ε₀ wa 0 j₂ k).im) = _
        rw [hk, mul_neg, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        ring
      change (fun k => -(((subdivEmbed n ε₀ wa 0 ∘ permRevPrefix n) i -
          (subdivEmbed n ε₀ wa 0 ∘ permRevPrefix n) ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
      rw [him]
      exact forward_light_cone_smul_pos hdiff_frac hc01
    · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hi1_eq : (⟨i.val + 1, hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hp0 : permRevPrefix n ⟨n - 2, by omega⟩ = ⟨0, by omega⟩ := by
        have h := permRevPrefix_apply n ⟨n - 2, by omega⟩
        rw [ite_eq_left (by dsimp; omega)] at h
        rw [h]
        apply Fin.ext
        dsimp
        omega
      have hp1 : permRevPrefix n ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
        have h := permRevPrefix_apply n ⟨n - 1, by omega⟩
        rw [ite_eq_right (by dsimp; omega)] at h
        exact h
      have h1 : (subdivEmbed n ε₀ wa 0 ∘ permRevPrefix n) i = wa 0 := by
        change subdivEmbed n ε₀ wa 0 (permRevPrefix n i) = wa 0
        rw [hi_eq, hp0, subdivEmbed_zero_at_zero hn]
      have h2 : (subdivEmbed n ε₀ wa 0 ∘ permRevPrefix n) ⟨i.val + 1, hi⟩ = wa 2 := by
        change subdivEmbed n ε₀ wa 0 (permRevPrefix n ⟨i.val + 1, hi⟩) = wa 2
        rw [hi1_eq, hp1, subdivEmbed_zero_at_last hn]
      change (fun k => -(((subdivEmbed n ε₀ wa 0 ∘ permRevPrefix n) i -
          (subdivEmbed n ε₀ wa 0 ∘ permRevPrefix n) ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
      rw [h1, h2]
      have hwa12 : wa 0 - wa 2 = w 1 - w 2 := by ext k; simp [wa]
      rw [hwa12]
      exact hc12
  refine Set.mem_iUnion.mpr ⟨permRevPrefix n, Set.mem_iUnion.mpr ⟨Λ, _, h_fwd, ?_⟩⟩
  have hΛ0 : (Λ • (0 : Fin (n - 3) → Fin 4 → ℂ)) = 0 := by
    ext k μ
    change (Λ.val.val *ᵥ (0 : Fin 4 → ℂ)) μ = 0
    simp
  ext i μ
  change (Λ • (subdivEmbed n ε₀ wa 0 ∘ permRevPrefix n)) i μ =
    (subdivEmbed n ε₀ a 0 ∘ permRevPrefix n) i μ
  have h_lsmul : (Λ • (subdivEmbed n ε₀ wa 0 ∘ permRevPrefix n)) =
      (Λ • subdivEmbed n ε₀ wa 0) ∘ permRevPrefix n := rfl
  rw [h_lsmul, ← subdivEmbed_lorentz_smul n ε₀ Λ wa 0, hΛ0, hwa]

private lemma subdivEmbed_zero_branch2_mem_permutedExtendedTube {n : ℕ} (hn : 3 ≤ n) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) {b : Fin 3 → Fin 4 → ℂ}
    {Λ : SpecialSpecialComplexLorentzGroup}
    {wb : Fin 3 → Fin 4 → ℂ} (h_eq : Λ • wb = b ∘ permMidThree 2)
    (hc01 : (fun k => -((wb 0 - wb 1) k).im) ∈ forward_light_cone)
    (hc12 : (fun k => -((wb 1 - wb 2) k).im) ∈ forward_light_cone)
    (hc_mid : (fun k => -((wb 0 - wb 1) k).im) -
      subdivFrac n ε₀ ⟨n - 3, by omega⟩ •
        ((fun k => -((wb 0 - wb 1) k).im) + (fun k => -((wb 1 - wb 2) k).im)) ∈
      forward_light_cone) :
    subdivEmbed n ε₀ b 0 ∈ permutedExtendedTube n := by
  let π₂ : Equiv.Perm (Fin n) := Equiv.swap ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
  let wa : Fin 3 → Fin 4 → ℂ := ![wb 0, wb 2, wb 1]
  have hwa : Λ • wa = b := by
    have hp0 : permMidThree 2 0 = 0 := rfl
    have hp1 : permMidThree 2 1 = 2 := rfl
    have hp2 : permMidThree 2 2 = 1 := rfl
    ext k μ
    fin_cases k
    · have h0 : (Λ • wb 0) μ = b 0 μ := by
        have h := congrFun (congrFun h_eq 0) μ
        change (Λ • wb 0) μ = b (permMidThree 2 0) μ at h
        rwa [hp0] at h
      exact h0
    · have h2 : (Λ • wb 2) μ = b 1 μ := by
        have h := congrFun (congrFun h_eq 2) μ
        change (Λ • wb 2) μ = b (permMidThree 2 2) μ at h
        rwa [hp2] at h
      exact h2
    · have h1 : (Λ • wb 1) μ = b 2 μ := by
        have h := congrFun (congrFun h_eq 1) μ
        change (Λ • wb 1) μ = b (permMidThree 2 1) μ at h
        rwa [hp1] at h
      exact h1
  have h_fwd : ((subdivEmbed n ε₀ wa 0) ∘ π₂) ∈ forward_tube_n n := by
    intro i hi
    by_cases hi1 : i.val + 1 ≤ n - 3
    · have hp_i : π₂ i = i := by
        dsimp [π₂]
        exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega))
      have hp_i1 : π₂ ⟨i.val + 1, hi⟩ = ⟨i.val + 1, hi⟩ := by
        dsimp [π₂]
        exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega))
      have hlt : i < ⟨i.val + 1, hi⟩ := Fin.lt_def.mpr (by dsimp; omega)
      have hj_le : (⟨i.val + 1, hi⟩ : Fin n).val ≤ n - 2 := by dsimp; omega
      have hdiff_frac : 0 < subdivFrac n ε₀ ⟨i.val + 1, hi⟩ - subdivFrac n ε₀ i :=
        sub_pos.mpr (subdivFrac_strictMono_prefix hε₀ hε₁ hlt hj_le)
      have hdiff := subdivEmbed_zero_diff_of_le_penult ε₀ wa (by omega : i.val ≤ n - 2) hj_le
      have hwa01 : wa 0 - wa 1 = (wb 0 - wb 1) + (wb 1 - wb 2) := by
        ext k
        simp only [wa, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.add_apply]
        ring
      rw [hwa01] at hdiff
      have him :
          (fun k => -(((subdivEmbed n ε₀ wa 0 ∘ π₂) i -
              (subdivEmbed n ε₀ wa 0 ∘ π₂) ⟨i.val + 1, hi⟩) k).im) =
            (subdivFrac n ε₀ ⟨i.val + 1, hi⟩ - subdivFrac n ε₀ i) •
              ((fun k => -((wb 0 - wb 1) k).im) + (fun k => -((wb 1 - wb 2) k).im)) := by
        ext k
        have hk := congrFun hdiff k
        change -((subdivEmbed n ε₀ wa 0 (π₂ i) -
            subdivEmbed n ε₀ wa 0 (π₂ ⟨i.val + 1, hi⟩)) k).im = _
        rw [hp_i, hp_i1]
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hk ⊢
        rw [hk, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im]
        ring
      change (fun k => -(((subdivEmbed n ε₀ wa 0 ∘ π₂) i -
          (subdivEmbed n ε₀ wa 0 ∘ π₂) ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
      rw [him]
      exact forward_light_cone_smul_pos hdiff_frac (forward_light_cone_add hc01 hc12)
    · by_cases hi2 : i.val = n - 3
      · have hi_eq : i = ⟨n - 3, by omega⟩ := Fin.ext hi2
        have hi1_eq : (⟨i.val + 1, hi⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hp0 : π₂ ⟨n - 3, by omega⟩ = ⟨n - 3, by omega⟩ := by
          dsimp [π₂]
          exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega))
        have hp1 : π₂ ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ := by
          dsimp [π₂]
          exact Equiv.swap_apply_left _ _
        have h1 : (subdivEmbed n ε₀ wa 0 ∘ π₂) i =
            ((1 - subdivFrac n ε₀ ⟨n - 3, by omega⟩ : ℝ) : ℂ) • wa 0 +
              ((subdivFrac n ε₀ ⟨n - 3, by omega⟩ : ℝ) : ℂ) • wa 1 :=
          (congrArg (subdivEmbed n ε₀ wa 0 ∘ π₂) hi_eq).trans
            ((congrArg (subdivEmbed n ε₀ wa 0) hp0).trans
              (subdivEmbed_zero_of_le_penult ε₀ wa (by dsimp; omega)))
        have h2 : (subdivEmbed n ε₀ wa 0 ∘ π₂) ⟨i.val + 1, hi⟩ = wa 2 :=
          (congrArg (subdivEmbed n ε₀ wa 0 ∘ π₂) hi1_eq).trans
            ((congrArg (subdivEmbed n ε₀ wa 0) hp1).trans
              (subdivEmbed_zero_at_last hn ε₀ wa 0))
        change (fun k => -(((subdivEmbed n ε₀ wa 0 ∘ π₂) i -
            (subdivEmbed n ε₀ wa 0 ∘ π₂) ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
        rw [h1, h2]
        have h_id : (fun k => -((((1 - subdivFrac n ε₀ ⟨n - 3, by omega⟩ : ℝ) : ℂ) • wa 0 +
            ((subdivFrac n ε₀ ⟨n - 3, by omega⟩ : ℝ) : ℂ) • wa 1 - wa 2) k).im) =
            (fun k => -((wb 0 - wb 1) k).im) -
              subdivFrac n ε₀ ⟨n - 3, by omega⟩ •
                ((fun k => -((wb 0 - wb 1) k).im) + (fun k => -((wb 1 - wb 2) k).im)) := by
          ext k
          simp only [wa, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im, Complex.add_im,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          ring
        rw [h_id]
        exact hc_mid
      · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hi1_eq : (⟨i.val + 1, hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hp0 : π₂ ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ := Equiv.swap_apply_left _ _
        have hp1 : π₂ ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ := Equiv.swap_apply_right _ _
        have h1 : (subdivEmbed n ε₀ wa 0 ∘ π₂) i = wa 2 := by
          change subdivEmbed n ε₀ wa 0 (π₂ i) = _
          rw [hi_eq, hp0, subdivEmbed_zero_at_last hn]
        have h2 : (subdivEmbed n ε₀ wa 0 ∘ π₂) ⟨i.val + 1, hi⟩ = wa 1 := by
          change subdivEmbed n ε₀ wa 0 (π₂ ⟨i.val + 1, hi⟩) = _
          rw [hi1_eq, hp1, subdivEmbed_zero_at_penult hn]
        change (fun k => -(((subdivEmbed n ε₀ wa 0 ∘ π₂) i -
            (subdivEmbed n ε₀ wa 0 ∘ π₂) ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
        rw [h1, h2]
        have hwa21 : wa 2 - wa 1 = wb 1 - wb 2 := by ext k; simp [wa]
        rw [hwa21]
        exact hc12
  refine Set.mem_iUnion.mpr ⟨π₂, Set.mem_iUnion.mpr ⟨Λ, _, h_fwd, ?_⟩⟩
  have hΛ0 : (Λ • (0 : Fin (n - 3) → Fin 4 → ℂ)) = 0 := by
    ext k μ
    change (Λ.val.val *ᵥ (0 : Fin 4 → ℂ)) μ = 0
    simp
  ext i μ
  change (Λ • (subdivEmbed n ε₀ wa 0 ∘ π₂)) i μ = (subdivEmbed n ε₀ b 0 ∘ π₂) i μ
  have h_lsmul : (Λ • (subdivEmbed n ε₀ wa 0 ∘ π₂)) = (Λ • subdivEmbed n ε₀ wa 0) ∘ π₂ := rfl
  rw [h_lsmul, ← subdivEmbed_lorentz_smul n ε₀ Λ wa 0, hΛ0, hwa]

private lemma exists_ball_eps_subdivEmbed_mem_permutedExtendedTube {n : ℕ} (hn : 3 ≤ n)
    {b₀ : Fin 3 → Fin 4 → ℂ} (hb₀ : b₀ ∈ permutedExtendedTube 3) :
    ∃ r > 0, ∃ δ > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < δ → ∀ b ∈ Metric.ball b₀ r,
      subdivEmbed n ε₀ b 0 ∈ permutedExtendedTube n := by
  rw [mem_permutedExtendedTube_three_iff] at hb₀
  rcases hb₀ with h0 | h1 | h2
  · have h_open : IsOpen { b : Fin 3 → Fin 4 → ℂ | b ∈ extendedTubeBranch3 0 } :=
      (extended_tube_is_open 3).preimage
        (continuous_pi fun i => continuous_apply (permMidThree 0 i) :
          Continuous (fun b : Fin 3 → Fin 4 → ℂ => b ∘ permMidThree 0))
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp h_open b₀ h0
    refine ⟨r, hr, 1, zero_lt_one, fun ε₀ hε₀ hε₁ b hb => ?_⟩
    exact subdivEmbed_zero_branch0_mem_permutedExtendedTube hn hε₀ hε₁ (hr_sub hb)
  · have h_open : IsOpen (extended_tube_n 3) := extended_tube_is_open 3
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp h_open b₀ h1
    refine ⟨r, hr, 1, zero_lt_one, fun ε₀ hε₀ hε₁ b hb => ?_⟩
    exact extended_tube_subset_permutedExtendedTube n
      (subdivEmbed_zero_mem_extended_tube hn hε₀ hε₁ (hr_sub hb))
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
      have hi : b₀ (permMidThree 2 i) = Λ • w₀ i := by
        have h := congrFun h_eq i
        exact h.symm
      rw [hi]
      exact congrFun (complexLorentz_inv_smul_smul Λ (w₀ i)) k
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
      { b | (fun k => -((wb b 0 - wb b 1) k).im) ∈ forward_light_cone }
    let S12 : Set (Fin 3 → Fin 4 → ℂ) :=
      { b | (fun k => -((wb b 1 - wb b 2) k).im) ∈ forward_light_cone }
    have hS01_open : IsOpen S01 := by
      refine isOpen_forward_light_cone_aux.preimage (continuous_pi fun k => ?_)
      exact (Complex.continuous_im.comp
        (((continuous_apply k).comp ((continuous_apply 0).comp hwb_cont)).sub
          ((continuous_apply k).comp ((continuous_apply 1).comp hwb_cont)))).neg
    have hS12_open : IsOpen S12 := by
      refine isOpen_forward_light_cone_aux.preimage (continuous_pi fun k => ?_)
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
      isOpen_forward_light_cone_aux.preimage hg_mid_cont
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
    have hε₁ : ε₀ < 1 := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (by norm_num))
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
        subdivFrac n ε₀ ⟨n - 3, by omega⟩ •
          ((fun k => -((wb b 0 - wb b 1) k).im) + (fun k => -((wb b 1 - wb b 2) k).im)) ∈
        forward_light_cone := by
      have hf_nn : 0 ≤ subdivFrac n ε₀ ⟨n - 3, by omega⟩ :=
        subdivFrac_nonneg hε₀.le ⟨n - 3, by omega⟩
      have hf_lt : subdivFrac n ε₀ ⟨n - 3, by omega⟩ < ε₀ :=
        subdivFrac_lt_eps hε₀ (by dsimp; omega)
      have hf_lt_δ : subdivFrac n ε₀ ⟨n - 3, by omega⟩ < δ := lt_trans hf_lt hε_lt
      let θ : ℝ := subdivFrac n ε₀ ⟨n - 3, by omega⟩ / δ
      have hθ_nn : 0 ≤ θ := div_nonneg hf_nn hδ_pos.le
      have hθ_le : θ ≤ 1 := (div_le_one hδ_pos).mpr hf_lt_δ.le
      have h_comb :
          (fun k => -((wb b 0 - wb b 1) k).im) -
            subdivFrac n ε₀ ⟨n - 3, by omega⟩ •
              ((fun k => -((wb b 0 - wb b 1) k).im) + (fun k => -((wb b 1 - wb b 2) k).im)) =
          (1 - θ) • (fun k => -((wb b 0 - wb b 1) k).im) +
            θ • ((fun k => -((wb b 0 - wb b 1) k).im) -
              δ • ((fun k => -((wb b 0 - wb b 1) k).im) +
                (fun k => -((wb b 1 - wb b 2) k).im))) := by
        ext k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hθδ : θ * δ = subdivFrac n ε₀ ⟨n - 3, by omega⟩ :=
          div_mul_cancel₀ _ hδ_pos.ne'
        calc -((wb b 0 - wb b 1) k).im -
              subdivFrac n ε₀ ⟨n - 3, by omega⟩ *
                (-((wb b 0 - wb b 1) k).im + -((wb b 1 - wb b 2) k).im)
            = -((wb b 0 - wb b 1) k).im -
                (θ * δ) * (-((wb b 0 - wb b 1) k).im + -((wb b 1 - wb b 2) k).im) := by rw [hθδ]
          _ = (1 - θ) * -((wb b 0 - wb b 1) k).im +
                θ * (-((wb b 0 - wb b 1) k).im -
                  δ * (-((wb b 0 - wb b 1) k).im + -((wb b 1 - wb b 2) k).im)) := by ring
      rw [h_comb]
      exact forward_light_cone_convex hc01_b h_mid_δ (sub_nonneg.mpr hθ_le) hθ_nn (by ring)
    have hb_eq : Λ • wb b = b ∘ permMidThree 2 := by
      ext i k
      exact congrFun (complexLorentz_smul_inv_smul Λ (b (permMidThree 2 i))) k
    exact subdivEmbed_zero_branch2_mem_permutedExtendedTube hn hε₀ hε₁ hb_eq hc01_b hc12_b h_mid_eps

lemma exists_ball_compact_preimage {M E : Type*}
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

lemma exists_eps_hartogs_sphere_and_closedBall {n : ℕ} (hn : 3 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      (∃ r_sph > 0, ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ b ∈ Metric.ball zStar3 r_sph,
        ∀ δ ∈ Metric.ball (0 : Fin (n - 3) → Fin 4 → ℂ) r_sph,
        ∀ u ∈ Metric.sphere (0 : ℂ) 1,
          hartogsDiscMapN n ε₀ (subdivEmbed n ε₀ (particleMixMap s b) δ) u ∈
            permutedExtendedTube n) ∧
      (∃ r_cb > 0, ∀ b ∈ Metric.ball zStar3 r_cb,
        ∀ δ ∈ Metric.ball (0 : Fin (n - 3) → Fin 4 → ℂ) r_cb,
        ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
          hartogsDiscMapN n ε₀ (subdivEmbed n ε₀ (particleMixMap (1 / 2) b) δ) u ∈
            extended_tube_n n) := by
  classical
  let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Metric.sphere (0 : ℂ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
  let F₃ : (ℝ × ℂ) → (Fin 3 → Fin 4 → ℂ) :=
    fun su => hartogsDiscMap3 (particleMixMap su.1 zStar3) su.2
  have hF₃_cont : Continuous F₃ := by
    have h_mix : Continuous (fun su : ℝ × ℂ => particleMixMap su.1 zStar3) :=
      continuous_particleMixMap_comp continuous_fst continuous_const
    exact contDiff_uncurry_hartogsDiscMap3.continuous.comp (h_mix.prodMk continuous_snd)
  have hF₃_mem : ∀ su ∈ K, F₃ su ∈ permutedExtendedTube 3 := fun su hsu =>
    hartogsDiscMap3_center_sphere_mem_permutedExtendedTube hsu.1.1 hsu.1.2 hsu.2
  have h_loc : ∀ su ∈ K, ∃ r > 0, ∃ δ > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < δ →
      ∀ b ∈ Metric.ball (F₃ su) r, subdivEmbed n ε₀ b 0 ∈ permutedExtendedTube n :=
    fun su hsu => exists_ball_eps_subdivEmbed_mem_permutedExtendedTube hn (hF₃_mem su hsu)
  let rad : (ℝ × ℂ) → ℝ := fun su => if h : su ∈ K then Classical.choose (h_loc su h) else 1
  let eps : (ℝ × ℂ) → ℝ := fun su =>
    if h : su ∈ K then Classical.choose (Classical.choose_spec (h_loc su h)).2 else 1
  have hrad_pos : ∀ su ∈ K, 0 < rad su := by
    intro su hsu; dsimp [rad]; rw [dite_eq_left hsu]
    exact (Classical.choose_spec (h_loc su hsu)).1
  have heps_pos : ∀ su ∈ K, 0 < eps su := by
    intro su hsu; dsimp [eps]; rw [dite_eq_left hsu]
    exact (Classical.choose_spec (Classical.choose_spec (h_loc su hsu)).2).1
  have h_open_cov : ∀ su ∈ K, F₃ ⁻¹' Metric.ball (F₃ su) (rad su) ∈ 𝓝 su := fun su hsu =>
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
      hartogsDiscMapN n ε₀ (subdivEmbed n ε₀ (particleMixMap su.1 zStar3) 0) su.2 ∈
        permutedExtendedTube n := by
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
  let G₁ : (ℝ × ℂ) × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) →
      (Fin n → Fin 4 → ℂ) :=
    fun p => hartogsDiscMapN n ε₀ (subdivEmbed n ε₀ (particleMixMap p.1.1 p.2.1) p.2.2) p.1.2
  have hG₁_cont : Continuous G₁ := by
    have h_mix : Continuous (fun p : (ℝ × ℂ) × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) =>
        particleMixMap p.1.1 p.2.1) :=
      continuous_particleMixMap_comp (continuous_fst.comp continuous_fst)
        (continuous_fst.comp continuous_snd)
    have h_emb : Continuous (fun p : (ℝ × ℂ) × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) =>
        subdivEmbed n ε₀ (particleMixMap p.1.1 p.2.1) p.2.2) :=
      continuous_subdivEmbed_of_continuous n ε₀ h_mix (continuous_snd.comp continuous_snd)
    exact (contDiff_uncurry_hartogsDiscMapN n ε₀).continuous.comp
      (h_emb.prodMk (continuous_snd.comp continuous_fst))
  have hK_ne : K.Nonempty := ⟨(0, 1), ⟨⟨le_rfl, by norm_num⟩, by simp⟩⟩
  obtain ⟨r_sph, hr_sph, hr_sph_sub⟩ := exists_ball_compact_preimage hK_comp hK_ne
    ((isOpen_permutedExtendedTube n).preimage hG₁_cont)
    (x₀ := (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)))
    (fun su hsu => h_center_sph su hsu)
  let G₂ : ℂ × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) → (Fin n → Fin 4 → ℂ) :=
    fun p => hartogsDiscMapN n ε₀ (subdivEmbed n ε₀ (particleMixMap (1 / 2) p.2.1) p.2.2) p.1
  have hG₂_cont : Continuous G₂ := by
    have h_mix : Continuous (fun p : ℂ × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) =>
        particleMixMap (1 / 2) p.2.1) :=
      continuous_particleMixMap_comp continuous_const (continuous_fst.comp continuous_snd)
    have h_emb : Continuous (fun p : ℂ × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) =>
        subdivEmbed n ε₀ (particleMixMap (1 / 2) p.2.1) p.2.2) :=
      continuous_subdivEmbed_of_continuous n ε₀ h_mix (continuous_snd.comp continuous_snd)
    exact (contDiff_uncurry_hartogsDiscMapN n ε₀).continuous.comp (h_emb.prodMk continuous_fst)
  obtain ⟨r_cb, hr_cb, hr_cb_sub⟩ := exists_ball_compact_preimage (isCompact_closedBall (0 : ℂ) 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    ((extended_tube_is_open n).preimage hG₂_cont)
    (x₀ := (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)))
    (fun u hu => by
      change hartogsDiscMapN n ε₀ (subdivEmbed n ε₀ (particleMixMap (1 / 2) zStar3) 0) u ∈
        extended_tube_n n
      rw [hartogsDiscMapN_subdivEmbed]
      exact subdivEmbed_zero_mem_extended_tube hn hε₀_pos hε₀_lt1
        (hartogsDiscMap3_center_half_closedBall_mem_extendedTube hu))
  refine ⟨ε₀, hε₀_pos, hε₀_lt1, ⟨r_sph, hr_sph, fun s hs b hb δ hδ u hu => ?_⟩,
    ⟨r_cb, hr_cb, fun b hb δ hδ u hu => ?_⟩⟩
  · have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)) r_sph := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hb hδ
    exact hr_sph_sub (s, u) ⟨hs, hu⟩ (b, δ) h_pair
  · have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)) r_cb := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hb hδ
    exact hr_cb_sub u hu (b, δ) h_pair

private lemma kwObstructedSet3_rev {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ kwObstructedSet3 1) :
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

private lemma collinear_inter_kwObstructed_fst {u v : Fin 4 → ℂ} {t : ℝ} (ht0 : 0 < t)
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
  have h12_diff : z 1 - z 2 = u - v := by
    ext k
    simp [z]
  have h02_diff : z 0 - z 2 = ((1 - t : ℝ) : ℂ) • (u - v) := by
    ext k
    simp only [z, m, Matrix.cons_val_zero, Matrix.cons_val, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hW₁ : complexMinkowskiSq (z 0 - z 1) = ((t ^ 2 : ℝ) : ℂ) * W := by
    rw [h01_diff, complexMinkowskiSq_neg, complexMinkowskiSq_smul, ← Complex.ofReal_pow]
  have hW₂ : complexMinkowskiSq (z 1 - z 2) = W := by
    rw [h12_diff]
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

private lemma collinear_inter_kwObstructed {u v : Fin 4 → ℂ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hre : (complexMinkowskiSq (u - v)).re < 0)
    (him : 0 < (complexMinkowskiSq (u - v)).im) :
    let m : Fin 4 → ℂ := ((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v
    ![m, u, v] ∈ kwObstructedSet3 1 ∧ ![u, v, m] ∈ kwObstructedSet3 1 := by
  refine ⟨collinear_inter_kwObstructed_fst ht0 hre him, ?_⟩
  have hvu : v - u = -(u - v) := by abel
  have hre' : (complexMinkowskiSq (v - u)).re < 0 := by
    rw [hvu, complexMinkowskiSq_neg]
    exact hre
  have him' : 0 < (complexMinkowskiSq (v - u)).im := by
    rw [hvu, complexMinkowskiSq_neg]
    exact him
  have hf := collinear_inter_kwObstructed_fst (u := v) (v := u) (t := 1 - t)
    (sub_pos.mpr ht1) hre' him'
  have hrev := kwObstructedSet3_rev hf
  have h_eq : (![((1 - (1 - t) : ℝ) : ℂ) • v + ((1 - t : ℝ) : ℂ) • u, v, u] ∘ Fin.rev) =
      ![u, v, ((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v] := by
    ext k μ
    fin_cases k
    · rfl
    · rfl
    · change (((1 - (1 - t) : ℝ) : ℂ) • v + ((1 - t : ℝ) : ℂ) • u) μ =
          (((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v) μ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
  rwa [h_eq] at hrev

private def subdivTripleSet (n : ℕ) (i j k : Fin n) : Set (Fin n → Fin 4 → ℂ) :=
  if i < j ∧ j < k ∧ k.val ≤ n - 2 then
    { z | ![z j, z i, z k] ∈ kwObstructedSet3 1 ∧ ![z i, z k, z j] ∈ kwObstructedSet3 1 }
  else Set.univ

def subdivObstructedOpenSet (n : ℕ) (hn : 3 ≤ n) : Set (Fin n → Fin 4 → ℂ) :=
  { z | ![z ⟨n - 2, by omega⟩, z ⟨0, by omega⟩, z ⟨n - 1, by omega⟩] ∈ kwObstructedSet3 1 ∧
      ![z ⟨0, by omega⟩, z ⟨n - 1, by omega⟩, z ⟨n - 2, by omega⟩] ∈ kwObstructedSet3 1 } ∩
    ⋂ i : Fin n, ⋂ j : Fin n, ⋂ k : Fin n, subdivTripleSet n i j k

lemma isOpen_subdivObstructedOpenSet (n : ℕ) (hn : 3 ≤ n) :
    IsOpen (subdivObstructedOpenSet n hn) := by
  have h_trip : ∀ i j k : Fin n, Continuous (fun z : Fin n → Fin 4 → ℂ => ![z i, z j, z k]) := by
    intro i j k
    refine continuous_pi fun r => ?_
    fin_cases r
    · exact continuous_apply i
    · exact continuous_apply j
    · exact continuous_apply k
  have h1 : IsOpen { z : Fin n → Fin 4 → ℂ |
      ![z ⟨n - 2, by omega⟩, z ⟨0, by omega⟩, z ⟨n - 1, by omega⟩] ∈ kwObstructedSet3 1 } :=
    (isOpen_kwObstructedSet3 1).preimage (h_trip _ _ _)
  have h2 : IsOpen { z : Fin n → Fin 4 → ℂ |
      ![z ⟨0, by omega⟩, z ⟨n - 1, by omega⟩, z ⟨n - 2, by omega⟩] ∈ kwObstructedSet3 1 } :=
    (isOpen_kwObstructedSet3 1).preimage (h_trip _ _ _)
  refine (h1.inter h2).inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k => ?_)
  dsimp [subdivTripleSet]
  split_ifs
  · exact ((isOpen_kwObstructedSet3 1).preimage (h_trip _ _ _)).inter
      ((isOpen_kwObstructedSet3 1).preimage (h_trip _ _ _))
  · exact isOpen_univ

lemma subdivEmbed_spine_mem_subdivObstructedOpenSet {n : ℕ} (hn : 3 ≤ n) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    subdivEmbed n ε₀ (particleMixMap s zStar3) 0 ∈ subdivObstructedOpenSet n hn := by
  let a : Fin 3 → Fin 4 → ℂ := particleMixMap s zStar3
  let z : Fin n → Fin 4 → ℂ := subdivEmbed n ε₀ a 0
  have ha_obs := particleMixMap_zStar3_mem_kwObstructed_branch02 hs
  have hz_anchor0 :
      ![z ⟨n - 2, by omega⟩, z ⟨0, by omega⟩, z ⟨n - 1, by omega⟩] = a ∘ permMidThree 0 := by
    ext r μ
    fin_cases r
    · change z ⟨n - 2, by omega⟩ μ = a 1 μ
      exact congrFun (subdivEmbed_zero_at_penult hn ε₀ a 0) μ
    · change z ⟨0, by omega⟩ μ = a 0 μ
      exact congrFun (subdivEmbed_zero_at_zero hn ε₀ a 0) μ
    · change z ⟨n - 1, by omega⟩ μ = a 2 μ
      exact congrFun (subdivEmbed_zero_at_last hn ε₀ a 0) μ
  have hz_anchor2 :
      ![z ⟨0, by omega⟩, z ⟨n - 1, by omega⟩, z ⟨n - 2, by omega⟩] = a ∘ permMidThree 2 := by
    ext r μ
    fin_cases r
    · change z ⟨0, by omega⟩ μ = a 0 μ
      exact congrFun (subdivEmbed_zero_at_zero hn ε₀ a 0) μ
    · change z ⟨n - 1, by omega⟩ μ = a 2 μ
      exact congrFun (subdivEmbed_zero_at_last hn ε₀ a 0) μ
    · change z ⟨n - 2, by omega⟩ μ = a 1 μ
      exact congrFun (subdivEmbed_zero_at_penult hn ε₀ a 0) μ
  refine ⟨⟨?_, ?_⟩, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun j =>
      Set.mem_iInter.mpr fun k => ?_⟩
  · change ![z ⟨n - 2, by omega⟩, z ⟨0, by omega⟩, z ⟨n - 1, by omega⟩] ∈ kwObstructedSet3 1
    rw [hz_anchor0]
    exact ha_obs.1
  · change ![z ⟨0, by omega⟩, z ⟨n - 1, by omega⟩, z ⟨n - 2, by omega⟩] ∈ kwObstructedSet3 1
    rw [hz_anchor2]
    exact ha_obs.2
  · dsimp [subdivTripleSet]
    split_ifs with hijk
    · rcases hijk with ⟨hij, hjk, hk_le⟩
      have hi_le : i.val ≤ n - 2 := le_trans (le_of_lt hij) (le_trans (le_of_lt hjk) hk_le)
      have hj_le : j.val ≤ n - 2 := le_trans (le_of_lt hjk) hk_le
      have hf_ij : subdivFrac n ε₀ i < subdivFrac n ε₀ j :=
        subdivFrac_strictMono_prefix hε₀ hε₁ hij hj_le
      have hf_jk : subdivFrac n ε₀ j < subdivFrac n ε₀ k :=
        subdivFrac_strictMono_prefix hε₀ hε₁ hjk hk_le
      have hf_ik : subdivFrac n ε₀ i < subdivFrac n ε₀ k := lt_trans hf_ij hf_jk
      have hden_pos : 0 < subdivFrac n ε₀ k - subdivFrac n ε₀ i := sub_pos.mpr hf_ik
      let t : ℝ := (subdivFrac n ε₀ j - subdivFrac n ε₀ i) /
        (subdivFrac n ε₀ k - subdivFrac n ε₀ i)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hf_ij) hden_pos
      have ht1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
      let μ : ℝ := 1 - (3 / 2 : ℝ) * s + (3 / 4 : ℝ) * s ^ 2
      have hμ_lo : (7 / 16 : ℝ) ≤ μ := by
        have hs0 : 0 ≤ s := hs.1
        have hs1 : s ≤ 1 / 2 := hs.2
        dsimp [μ]
        nlinarith [sq_nonneg (s - 1 / 2)]
      have hμ_pos : 0 < μ := by linarith [hμ_lo]
      have h_diff_ik := subdivEmbed_zero_diff_of_le_penult ε₀ a hi_le hk_le
      have h_sq_ik : complexMinkowskiSq (z i - z k) =
          (((subdivFrac n ε₀ k - subdivFrac n ε₀ i) ^ 2 * μ : ℝ) : ℂ) *
            ((-32 : ℂ) + 60 * Complex.I) := by
        change complexMinkowskiSq (subdivEmbed n ε₀ a 0 i - subdivEmbed n ε₀ a 0 k) = _
        rw [h_diff_ik, complexMinkowskiSq_smul, particleMixMap_zStar3_diff01_sq s,
          ← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul]
      have hC_re : ((-32 : ℂ) + 60 * Complex.I).re = -32 := by norm_num
      have hC_im : ((-32 : ℂ) + 60 * Complex.I).im = 60 := by norm_num
      have hpos_coeff : 0 < (subdivFrac n ε₀ k - subdivFrac n ε₀ i) ^ 2 * μ :=
        mul_pos (sq_pos_of_pos hden_pos) hμ_pos
      have hre : (complexMinkowskiSq (z i - z k)).re < 0 := by
        rw [h_sq_ik, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hC_re]
        linarith
      have him : 0 < (complexMinkowskiSq (z i - z k)).im := by
        rw [h_sq_ik, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, hC_im]
        linarith
      have hz_j_eq : ((1 - t : ℝ) : ℂ) • z i + ((t : ℝ) : ℂ) • z k = z j := by
        have hzi := subdivEmbed_zero_of_le_penult ε₀ a hi_le
        have hzj := subdivEmbed_zero_of_le_penult ε₀ a hj_le
        have hzk := subdivEmbed_zero_of_le_penult ε₀ a hk_le
        change ((1 - t : ℝ) : ℂ) • subdivEmbed n ε₀ a 0 i +
            ((t : ℝ) : ℂ) • subdivEmbed n ε₀ a 0 k = subdivEmbed n ε₀ a 0 j
        rw [hzi, hzk, hzj]
        have ht_mul : t * (subdivFrac n ε₀ k - subdivFrac n ε₀ i) =
            subdivFrac n ε₀ j - subdivFrac n ε₀ i :=
          div_mul_cancel₀ _ hden_pos.ne'
        ext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : (1 - t) * (1 - subdivFrac n ε₀ i) + t * (1 - subdivFrac n ε₀ k) =
            1 - subdivFrac n ε₀ j := by linarith only [ht_mul]
        have h2 : (1 - t) * subdivFrac n ε₀ i + t * subdivFrac n ε₀ k = subdivFrac n ε₀ j := by
          linarith only [ht_mul]
        have h1C : ((1 - t : ℝ) : ℂ) * ((1 - subdivFrac n ε₀ i : ℝ) : ℂ) +
            ((t : ℝ) : ℂ) * ((1 - subdivFrac n ε₀ k : ℝ) : ℂ) =
            ((1 - subdivFrac n ε₀ j : ℝ) : ℂ) := by exact_mod_cast h1
        have h2C : ((1 - t : ℝ) : ℂ) * ((subdivFrac n ε₀ i : ℝ) : ℂ) +
            ((t : ℝ) : ℂ) * ((subdivFrac n ε₀ k : ℝ) : ℂ) =
            ((subdivFrac n ε₀ j : ℝ) : ℂ) := by exact_mod_cast h2
        calc ((1 - t : ℝ) : ℂ) * (((1 - subdivFrac n ε₀ i : ℝ) : ℂ) * a 0 r +
                ((subdivFrac n ε₀ i : ℝ) : ℂ) * a 1 r) +
              ((t : ℝ) : ℂ) * (((1 - subdivFrac n ε₀ k : ℝ) : ℂ) * a 0 r +
                ((subdivFrac n ε₀ k : ℝ) : ℂ) * a 1 r)
            = (((1 - t : ℝ) : ℂ) * ((1 - subdivFrac n ε₀ i : ℝ) : ℂ) +
                ((t : ℝ) : ℂ) * ((1 - subdivFrac n ε₀ k : ℝ) : ℂ)) * a 0 r +
              (((1 - t : ℝ) : ℂ) * ((subdivFrac n ε₀ i : ℝ) : ℂ) +
                ((t : ℝ) : ℂ) * ((subdivFrac n ε₀ k : ℝ) : ℂ)) * a 1 r := by ring
          _ = ((1 - subdivFrac n ε₀ j : ℝ) : ℂ) * a 0 r +
                ((subdivFrac n ε₀ j : ℝ) : ℂ) * a 1 r := by rw [h1C, h2C]
      have h_obs := collinear_inter_kwObstructed ht0 ht1 hre him
      dsimp only at h_obs
      rw [hz_j_eq] at h_obs
      exact h_obs
    · trivial

lemma mem_extended_tube_of_mem_subdivObstructedOpenSet {n : ℕ} (hn : 3 ≤ n)
    {z : Fin n → Fin 4 → ℂ} (hz_obs : z ∈ subdivObstructedOpenSet n hn)
    (hz_perm : z ∈ permutedExtendedTube n) :
    z ∈ extended_tube_n n := by
  rcases Set.mem_iUnion.mp hz_perm with ⟨π, hzπ⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let p₀ : Fin n := ⟨n - 2, by omega⟩
  let l₀ : Fin n := ⟨n - 1, by omega⟩
  let q : Fin n → Fin n :=
    if π.symm i₀ < π.symm l₀ then π.symm else Fin.rev ∘ π.symm
  let w : Fin n → Fin 4 → ℂ :=
    if π.symm i₀ < π.symm l₀ then z ∘ π else (z ∘ π) ∘ Fin.rev
  have hw_ext : w ∈ extended_tube_n n := by
    dsimp [w]
    split_ifs
    · exact hzπ
    · exact (extended_tube_rev_iff n (z ∘ π)).mpr hzπ
  have hwq : w ∘ q = z := by
    dsimp [w, q]
    split_ifs <;> ext i μ
    · change z (π (π.symm i)) μ = z i μ
      simp
    · change z (π (Fin.rev (Fin.rev (π.symm i)))) μ = z i μ
      simp [Fin.rev_rev]
  have hq_inj : Function.Injective q := by
    dsimp [q]
    split_ifs
    · exact π.symm.injective
    · exact Fin.rev_injective.comp π.symm.injective
  have hq0l : q i₀ < q l₀ := by
    dsimp [q]
    split_ifs with hlt
    · exact hlt
    · have hne : π.symm i₀ ≠ π.symm l₀ :=
        π.symm.injective.ne (Fin.ne_of_val_ne (by dsimp [i₀, l₀]; omega))
      have hgt : π.symm l₀ < π.symm i₀ := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      change Fin.rev (π.symm i₀) < Fin.rev (π.symm l₀)
      rw [Fin.rev_lt_rev]
      exact hgt
  have h_not_triple : ∀ a b c : Fin n,
      ![z a, z b, z c] ∈ kwObstructedSet3 1 → ¬ (q a < q b ∧ q b < q c) := by
    intro a b c h_kw ⟨hab, hbc⟩
    let ϕ : Fin 3 → Fin n := ![q a, q b, q c]
    have hϕ : StrictMono ϕ := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      all_goals first
        | exact False.elim (by revert hxy; decide)
        | exact hab
        | exact hbc
        | exact lt_trans hab hbc
    have h_et3 : (w ∘ ϕ) ∈ extended_tube_n 3 := extended_tube_comp_strictMono hϕ hw_ext
    have h_eq3 : w ∘ ϕ = ![z a, z b, z c] := by
      ext r μ
      fin_cases r <;>
        exact congrFun (congrFun hwq _) μ
    rw [h_eq3] at h_et3
    exact not_mem_extendedTube_of_mem_kwObstructedSet3 (π := 1) h_kw h_et3
  have hp0_ne_i0 : p₀ ≠ i₀ := Fin.ne_of_val_ne (by dsimp [p₀, i₀]; omega)
  have hp0_ne_l0 : p₀ ≠ l₀ := Fin.ne_of_val_ne (by dsimp [p₀, l₀]; omega)
  have hq_i0_p0 : q i₀ < q p₀ := by
    rcases lt_or_gt_of_ne (hq_inj.ne hp0_ne_i0) with hlt | hgt
    · exfalso
      exact h_not_triple p₀ i₀ l₀ hz_obs.1.1 ⟨hlt, hq0l⟩
    · exact hgt
  have hq_p0_l0 : q p₀ < q l₀ := by
    rcases lt_or_gt_of_ne (hq_inj.ne hp0_ne_l0) with hlt | hgt
    · exact hlt
    · exfalso
      exact h_not_triple i₀ l₀ p₀ hz_obs.1.2 ⟨hq0l, hgt⟩
  have hq_mid : ∀ k : Fin n, 0 < k.val → k.val < n - 2 → q i₀ < q k ∧ q k < q p₀ := by
    intro k hk0 hkp
    have hik : i₀ < k := Fin.lt_def.mpr hk0
    have hkp' : k < p₀ := Fin.lt_def.mpr hkp
    have h_tr := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hz_obs.2 i₀) k) p₀
    dsimp [subdivTripleSet] at h_tr
    rw [ite_eq_left ⟨hik, hkp', by dsimp [p₀]; exact le_rfl⟩] at h_tr
    have hk_ne_i0 : k ≠ i₀ := hik.ne'
    have hk_ne_p0 : k ≠ p₀ := hkp'.ne
    constructor
    · rcases lt_or_gt_of_ne (hq_inj.ne hk_ne_i0) with hlt | hgt
      · exfalso
        exact h_not_triple k i₀ p₀ h_tr.1 ⟨hlt, hq_i0_p0⟩
      · exact hgt
    · rcases lt_or_gt_of_ne (hq_inj.ne hk_ne_p0) with hlt | hgt
      · exact hlt
      · exfalso
        exact h_not_triple i₀ p₀ k h_tr.2 ⟨hq_i0_p0, hgt⟩
  have hq_strict : StrictMono q := by
    intro a b hab
    have habv : a.val < b.val := hab
    by_cases ha0 : a.val = 0
    · have ha_eq : a = i₀ := Fin.ext ha0
      subst ha_eq
      by_cases hbp : b.val = n - 2
      · have hb_eq : b = p₀ := Fin.ext hbp
        subst hb_eq
        exact hq_i0_p0
      · by_cases hbl : b.val = n - 1
        · have hb_eq : b = l₀ := Fin.ext hbl
          subst hb_eq
          exact hq0l
        · exact (hq_mid b (by omega) (by omega)).1
    · by_cases hbl : b.val = n - 1
      · have hb_eq : b = l₀ := Fin.ext hbl
        subst hb_eq
        by_cases hap : a.val = n - 2
        · have ha_eq : a = p₀ := Fin.ext hap
          subst ha_eq
          exact hq_p0_l0
        · exact lt_trans (hq_mid a (by omega) (by omega)).2 hq_p0_l0
      · by_cases hbp : b.val = n - 2
        · have hb_eq : b = p₀ := Fin.ext hbp
          subst hb_eq
          exact (hq_mid a (by omega) (by omega)).2
        · have hia : i₀ < a := Fin.lt_def.mpr (by dsimp [i₀]; omega)
          have h_tr := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hz_obs.2 i₀) a) b
          dsimp [subdivTripleSet] at h_tr
          rw [ite_eq_left ⟨hia, hab, by omega⟩] at h_tr
          have hib_q := (hq_mid b (by omega) (by omega)).1
          rcases lt_or_gt_of_ne (hq_inj.ne hab.ne) with hlt | hgt
          · exact hlt
          · exfalso
            exact h_not_triple i₀ b a h_tr.2 ⟨hib_q, hgt⟩
  rw [← hwq]
  exact extended_tube_comp_strictMono hq_strict hw_ext


end

end QFT
