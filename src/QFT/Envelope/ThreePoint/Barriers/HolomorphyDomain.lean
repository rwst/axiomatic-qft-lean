import QFT.Envelope.ThreePoint.Barriers

open scoped Topology
open Filter

namespace QFT

noncomputable section

theorem holomorphicExtensionC_ne_zero_of_ne_zero {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    {P : (Fin m → ℂ) → ℂ}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hΩ : IsHolomorphicExtensionDomainC D Ω)
    (hP_diff : DifferentiableOn ℂ P Ω)
    (hP_ne : ∀ W ∈ D, P W ≠ 0) :
    ∀ W ∈ Ω, P W ≠ 0 := by
  let f : (Fin m → ℂ) → ℂ := fun W => (P W)⁻¹
  have hf_diff : DifferentiableOn ℂ f D :=
    (hP_diff.mono hΩ.2.2.1).inv fun W hW => hP_ne W hW
  obtain ⟨F, hF_diff, hF_eq⟩ := hΩ.2.2.2 f hf_diff
  let g : (Fin m → ℂ) → ℂ := fun W => F W * P W - 1
  have hg_diff : DifferentiableOn ℂ g Ω :=
    (hF_diff.mul hP_diff).sub (differentiableOn_const 1)
  have hg_D : Set.EqOn g 0 D := fun W hW => by
    dsimp [g]
    rw [hF_eq hW]
    dsimp [f]
    rw [inv_mul_cancel₀ (hP_ne W hW), sub_self]
  have hg_Ω : Set.EqOn g 0 Ω :=
    differentiableOnC_eqOn_zero_of_isPreconnected hΩ.1 hΩ.2.1.isPreconnected hg_diff
      hD_open hΩ.2.2.1 hD_ne hg_D
  intro W hW hPW0
  have hgW := hg_Ω hW
  dsimp [g] at hgW
  rw [hPW0, mul_zero, zero_sub] at hgW
  exact neg_ne_zero.mpr one_ne_zero hgW

theorem holomorphicExtensionC_image_subset {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    {P : (Fin m → ℂ) → ℂ}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hΩ : IsHolomorphicExtensionDomainC D Ω)
    (hP_diff : DifferentiableOn ℂ P Ω) :
    P '' Ω ⊆ P '' D := by
  rintro c ⟨W₀, hW₀, rfl⟩
  by_contra hnot
  let Q : (Fin m → ℂ) → ℂ := fun W => P W - P W₀
  have hQ_diff : DifferentiableOn ℂ Q Ω :=
    hP_diff.sub (differentiableOn_const (P W₀))
  have hQ_ne : ∀ W ∈ D, Q W ≠ 0 := by
    intro W hW hQ0
    exact hnot ⟨W, hW, sub_eq_zero.mp hQ0⟩
  have hQ_W₀ := holomorphicExtensionC_ne_zero_of_ne_zero hD_open hD_ne hΩ hQ_diff hQ_ne W₀ hW₀
  dsimp [Q] at hQ_W₀
  exact hQ_W₀ (sub_self (P W₀))

theorem holomorphicExtensionC_ne_val_of_ne_val {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    {P : (Fin m → ℂ) → ℂ} {c : ℂ}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hΩ : IsHolomorphicExtensionDomainC D Ω)
    (hP_diff : DifferentiableOn ℂ P Ω)
    (hP_ne : ∀ W ∈ D, P W ≠ c) :
    ∀ W ∈ Ω, P W ≠ c := by
  intro W hW hPW
  have hmem : c ∈ P '' D :=
    holomorphicExtensionC_image_subset hD_open hD_ne hΩ hP_diff ⟨W, hW, hPW⟩
  rcases hmem with ⟨W', hW', hPW'⟩
  exact hP_ne W' hW' hPW'

theorem holomorphicExtensionC_notMem_of_nhds_unbounded {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℂ} {W₀ : Fin m → ℂ}
    (hΩ : IsHolomorphicExtensionDomainC D Ω)
    (hf : DifferentiableOn ℂ f D)
    (hunb : ∀ r : ℝ, 0 < r → ∀ M : ℝ, ∃ W ∈ D ∩ Metric.ball W₀ r, M < ‖f W‖) :
    W₀ ∉ Ω := by
  intro hW₀
  obtain ⟨F, hF_diff, hF_eq⟩ := hΩ.2.2.2 f hf
  have hF_cont : ContinuousAt F W₀ :=
    (hF_diff W₀ hW₀).continuousWithinAt.continuousAt (hΩ.1.mem_nhds hW₀)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hF_cont 1 one_pos
  obtain ⟨W, ⟨hWD, hW_ball⟩, hgt⟩ := hunb r hr_pos (‖F W₀‖ + 1)
  have h_dist : dist (F W) (F W₀) < 1 := hr_ball (Metric.mem_ball.mp hW_ball)
  have h_norm_sub : ‖F W - F W₀‖ < 1 := by
    rwa [dist_eq_norm] at h_dist
  have h_norm_le : ‖F W‖ < ‖F W₀‖ + 1 := by
    have htri : ‖F W‖ ≤ ‖F W - F W₀‖ + ‖F W₀‖ := by
      calc ‖F W‖ = ‖(F W - F W₀) + F W₀‖ := by simp
        _ ≤ ‖F W - F W₀‖ + ‖F W₀‖ := norm_add_le _ _
    linarith
  rw [hF_eq hWD] at h_norm_le
  linarith

theorem holomorphicExtensionC_notMem_of_tendsto_norm_atTop {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℂ} {u : ℕ → Fin m → ℂ} {W₀ : Fin m → ℂ}
    (hΩ : IsHolomorphicExtensionDomainC D Ω)
    (hf : DifferentiableOn ℂ f D)
    (huD : ∀ n, u n ∈ D)
    (hu_lim : Tendsto u atTop (𝓝 W₀))
    (hu_blow : Tendsto (fun n => ‖f (u n)‖) atTop atTop) :
    W₀ ∉ Ω := by
  refine holomorphicExtensionC_notMem_of_nhds_unbounded hΩ hf fun r hr M => ?_
  have h1 : ∀ᶠ n in atTop, u n ∈ Metric.ball W₀ r :=
    hu_lim.eventually (Metric.ball_mem_nhds W₀ hr)
  have h2 : ∀ᶠ n in atTop, M < ‖f (u n)‖ :=
    hu_blow.eventually (Filter.eventually_gt_atTop M)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact ⟨u n, ⟨huD n, hn1⟩, hn2⟩

theorem analyticExtensionC_ne_zero_of_ne_zero {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    {P : (Fin m → ℂ) → ℂ}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hΩ : IsAnalyticExtensionDomainC D Ω)
    (hP_an : AnalyticOnNhd ℂ P Ω)
    (hP_ne : ∀ W ∈ D, P W ≠ 0) :
    ∀ W ∈ Ω, P W ≠ 0 :=
  holomorphicExtensionC_ne_zero_of_ne_zero hD_open hD_ne
    ((isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC hD_open).mp hΩ)
    hP_an.differentiableOn hP_ne

theorem analyticExtensionC_notMem_of_nhds_unbounded {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℂ} {W₀ : Fin m → ℂ}
    (hΩ : IsAnalyticExtensionDomainC D Ω)
    (hf : AnalyticOnNhd ℂ f D)
    (hunb : ∀ r : ℝ, 0 < r → ∀ M : ℝ, ∃ W ∈ D ∩ Metric.ball W₀ r, M < ‖f W‖) :
    W₀ ∉ Ω := by
  intro hW₀
  obtain ⟨F, hF_an, hF_eq⟩ := hΩ.2.2.2 f hf
  have hF_cont : ContinuousAt F W₀ := (hF_an W₀ hW₀).continuousAt
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hF_cont 1 one_pos
  obtain ⟨W, ⟨hWD, hW_ball⟩, hgt⟩ := hunb r hr_pos (‖F W₀‖ + 1)
  have h_dist : dist (F W) (F W₀) < 1 := hr_ball (Metric.mem_ball.mp hW_ball)
  have h_norm_sub : ‖F W - F W₀‖ < 1 := by
    rwa [dist_eq_norm] at h_dist
  have h_norm_le : ‖F W‖ < ‖F W₀‖ + 1 := by
    have htri : ‖F W‖ ≤ ‖F W - F W₀‖ + ‖F W₀‖ := by
      calc ‖F W‖ = ‖(F W - F W₀) + F W₀‖ := by simp
        _ ≤ ‖F W - F W₀‖ + ‖F W₀‖ := norm_add_le _ _
    linarith
  rw [hF_eq hWD] at h_norm_le
  linarith

theorem analyticExtensionC_notMem_of_tendsto_norm_atTop {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    {f : (Fin m → ℂ) → ℂ} {u : ℕ → Fin m → ℂ} {W₀ : Fin m → ℂ}
    (hΩ : IsAnalyticExtensionDomainC D Ω)
    (hf : AnalyticOnNhd ℂ f D)
    (huD : ∀ n, u n ∈ D)
    (hu_lim : Tendsto u atTop (𝓝 W₀))
    (hu_blow : Tendsto (fun n => ‖f (u n)‖) atTop atTop) :
    W₀ ∉ Ω := by
  refine analyticExtensionC_notMem_of_nhds_unbounded hΩ hf fun r hr M => ?_
  have h1 : ∀ᶠ n in atTop, u n ∈ Metric.ball W₀ r :=
    hu_lim.eventually (Metric.ball_mem_nhds W₀ hr)
  have h2 : ∀ᶠ n in atTop, M < ‖f (u n)‖ :=
    hu_blow.eventually (Filter.eventually_gt_atTop M)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  exact ⟨u n, ⟨huD n, hn1⟩, hn2⟩

theorem holomorphicExtensionC_subset_invariantCutDomain3_of_subset
    {D Ω : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hD_cut : D ⊆ invariantCutDomain3)
    (hΩ : IsHolomorphicExtensionDomainC D Ω) :
    Ω ⊆ invariantCutDomain3 := by
  intro W₀ hW₀ k hk_ray
  let c : ℝ := (W₀ k).re
  have hc_nn : 0 ≤ c := hk_ray.2
  have hW₀k : W₀ k = (c : ℂ) := Complex.ext rfl hk_ray.1
  let P : (Fin 3 → ℂ) → ℂ := fun W => W k - (c : ℂ)
  have hP_diff : DifferentiableOn ℂ P Ω :=
    ((differentiable_apply k).sub (differentiable_const (c : ℂ))).differentiableOn
  have hP_ne : ∀ W ∈ D, P W ≠ 0 := by
    intro W hW hP0
    have hWk : W k = (c : ℂ) := sub_eq_zero.mp hP0
    exact hD_cut hW k ⟨by rw [hWk, Complex.ofReal_im], by simpa [hWk] using hc_nn⟩
  have hP_W₀ := holomorphicExtensionC_ne_zero_of_ne_zero hD_open hD_ne hΩ hP_diff hP_ne W₀ hW₀
  dsimp [P] at hP_W₀
  exact hP_W₀ (sub_eq_zero.mpr hW₀k)

theorem holomorphicExtensionC_invariantPermutedTube3_subset_invariantCutDomain3
    {Ω : Set (Fin 3 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω) :
    Ω ⊆ invariantCutDomain3 :=
  holomorphicExtensionC_subset_invariantCutDomain3_of_subset
    isOpen_invariantPermutedTube3
    isConnected_invariantPermutedTube3.nonempty
    invariantPermutedTube3_subset_invariantCutDomain3
    hΩ

theorem analyticExtensionC_invariantPermutedTube3_subset_invariantCutDomain3
    {Ω : Set (Fin 3 → ℂ)}
    (hΩ : IsAnalyticExtensionDomainC invariantPermutedTube3 Ω) :
    Ω ⊆ invariantCutDomain3 :=
  holomorphicExtensionC_invariantPermutedTube3_subset_invariantCutDomain3
    ((isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC
      isOpen_invariantPermutedTube3).mp hΩ)

theorem holomorphicExtensionC_stage62_subset_invariantCutDomain3
    {Ω : Set (Fin 3 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC stage62InvExtDomain3 Ω) :
    Ω ⊆ invariantCutDomain3 :=
  holomorphicExtensionC_subset_invariantCutDomain3_of_subset
    isOpen_stage62InvExtDomain3
    isConnected_stage62InvExtDomain3.nonempty
    stage62InvExtDomain3_subset_invariantCutDomain3
    hΩ

theorem stage62_sandwich_of_isHolomorphicExtensionDomainC
    {Ω : Set (Fin 3 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC stage62InvExtDomain3 Ω) :
    stage62InvExtDomain3 ⊆ Ω ∧ Ω ⊆ invariantCutDomain3 :=
  ⟨hΩ.2.2.1, holomorphicExtensionC_stage62_subset_invariantCutDomain3 hΩ⟩

theorem preimage_invariantMap3_subset_pairwiseCutDomain_of_isHolomorphicExtensionDomainC
    {Ω : Set (Fin 3 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω) :
    invariantMap3 ⁻¹' Ω ⊆ pairwiseCutDomain 3 ∧
      IsOpen (invariantMap3 ⁻¹' Ω) ∧
      IsConnected (invariantMap3 ⁻¹' Ω) := by
  have hsub := holomorphicExtensionC_invariantPermutedTube3_subset_invariantCutDomain3 hΩ
  refine ⟨?_, hΩ.1.preimage continuous_invariantMap3,
    isConnected_preimage_invariantMap3 hsub hΩ.2.1⟩
  rw [pairwiseCutDomain_three_eq_preimage_invariantCutDomain3]
  exact Set.preimage_mono hsub

theorem holomorphicExtensionC_invariantPermutedTube3_avoid_nonnegRealRay_coord
    {Ω : Set (Fin 3 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω) :
    ∀ W ∈ Ω, ∀ k : Fin 3, W k ∉ nonnegRealRay ∧ W k ≠ 0 := by
  intro W hW k
  have hk : W k ∉ nonnegRealRay :=
    holomorphicExtensionC_invariantPermutedTube3_subset_invariantCutDomain3 hΩ hW k
  exact ⟨hk, ne_zero_of_notMem_nonnegRealRay hk⟩

theorem holomorphicExtensionC_invariantPermutedTube3_ne_zero_of_differentiableOn_cut
    {Ω : Set (Fin 3 → ℂ)} {P : (Fin 3 → ℂ) → ℂ}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω)
    (hP_diff : DifferentiableOn ℂ P invariantCutDomain3)
    (hP_ne : ∀ W ∈ invariantPermutedTube3, P W ≠ 0) :
    ∀ W ∈ Ω, P W ≠ 0 :=
  holomorphicExtensionC_ne_zero_of_ne_zero
    isOpen_invariantPermutedTube3
    isConnected_invariantPermutedTube3.nonempty
    hΩ
    (hP_diff.mono (holomorphicExtensionC_invariantPermutedTube3_subset_invariantCutDomain3 hΩ))
    hP_ne

theorem holomorphicExtensionC_invariantPermutedTube3_image_subset_of_differentiableOn_cut
    {Ω : Set (Fin 3 → ℂ)} {P : (Fin 3 → ℂ) → ℂ}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω)
    (hP_diff : DifferentiableOn ℂ P invariantCutDomain3) :
    P '' Ω ⊆ P '' invariantPermutedTube3 :=
  holomorphicExtensionC_image_subset
    isOpen_invariantPermutedTube3
    isConnected_invariantPermutedTube3.nonempty
    hΩ
    (hP_diff.mono (holomorphicExtensionC_invariantPermutedTube3_subset_invariantCutDomain3 hΩ))

theorem stage6_3a_global_upper_bound_and_barrier_summary :
    (∀ {m : ℕ} {D Ω : Set (Fin m → ℂ)} {P : (Fin m → ℂ) → ℂ},
        IsOpen D → D.Nonempty → IsHolomorphicExtensionDomainC D Ω →
        DifferentiableOn ℂ P Ω → (∀ W ∈ D, P W ≠ 0) → ∀ W ∈ Ω, P W ≠ 0) ∧
      (∀ {m : ℕ} {D Ω : Set (Fin m → ℂ)} {P : (Fin m → ℂ) → ℂ},
        IsOpen D → D.Nonempty → IsHolomorphicExtensionDomainC D Ω →
        DifferentiableOn ℂ P Ω → P '' Ω ⊆ P '' D) ∧
      (∀ {m : ℕ} {D Ω : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
        {u : ℕ → Fin m → ℂ} {W₀ : Fin m → ℂ},
        IsHolomorphicExtensionDomainC D Ω → DifferentiableOn ℂ f D →
        (∀ n, u n ∈ D) → Tendsto u atTop (𝓝 W₀) →
        Tendsto (fun n => ‖f (u n)‖) atTop atTop → W₀ ∉ Ω) ∧
      (∀ {Ω : Set (Fin 3 → ℂ)},
        IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω → Ω ⊆ invariantCutDomain3) ∧
      (∀ {Ω : Set (Fin 3 → ℂ)},
        IsAnalyticExtensionDomainC invariantPermutedTube3 Ω → Ω ⊆ invariantCutDomain3) ∧
      (∀ {Ω : Set (Fin 3 → ℂ)},
        IsHolomorphicExtensionDomainC stage62InvExtDomain3 Ω →
        stage62InvExtDomain3 ⊆ Ω ∧ Ω ⊆ invariantCutDomain3) ∧
      (∀ {Ω : Set (Fin 3 → ℂ)},
        IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
        invariantMap3 ⁻¹' Ω ⊆ pairwiseCutDomain 3 ∧
          IsOpen (invariantMap3 ⁻¹' Ω) ∧
          IsConnected (invariantMap3 ⁻¹' Ω)) ∧
      (∀ {Ω : Set (Fin 3 → ℂ)} {P : (Fin 3 → ℂ) → ℂ},
        IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
        DifferentiableOn ℂ P invariantCutDomain3 →
        P '' Ω ⊆ P '' invariantPermutedTube3) ∧
      IsDomainOfHolomorphyC invariantCutDomain3 ∧
      IsHolomorphicExtensionDomainC invariantPermutedTube3 stage62InvExtDomain3 :=
  ⟨fun hDo hDne hΩ hP hne => holomorphicExtensionC_ne_zero_of_ne_zero hDo hDne hΩ hP hne,
    fun hDo hDne hΩ hP => holomorphicExtensionC_image_subset hDo hDne hΩ hP,
    fun hΩ hf huD hulim hublow =>
      holomorphicExtensionC_notMem_of_tendsto_norm_atTop hΩ hf huD hulim hublow,
    fun hΩ => holomorphicExtensionC_invariantPermutedTube3_subset_invariantCutDomain3 hΩ,
    fun hΩ => analyticExtensionC_invariantPermutedTube3_subset_invariantCutDomain3 hΩ,
    fun hΩ => stage62_sandwich_of_isHolomorphicExtensionDomainC hΩ,
    fun hΩ => preimage_invariantMap3_subset_pairwiseCutDomain_of_isHolomorphicExtensionDomainC hΩ,
    fun hΩ hP => holomorphicExtensionC_invariantPermutedTube3_image_subset_of_differentiableOn_cut
      hΩ hP,
    isDomainOfHolomorphyC_invariantCutDomain3,
    isHolomorphicExtensionDomainC_invariantPermutedTube3_stage62InvExtDomain3⟩

end

end QFT
