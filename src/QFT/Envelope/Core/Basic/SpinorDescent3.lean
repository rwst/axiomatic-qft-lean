import QFT.FreeField.Fock
import QFT.Envelope.Core.Basic.SubdivAndExtended

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma continuous_particleMixMap_comp {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {g : X → Fin 3 → Fin 4 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => particleMixMap (f x) (g x)) := by
  have h : Continuous (Function.uncurry particleMixMap ∘ fun x => (f x, g x)) :=
    continuous_uncurry_particleMixMap.comp (hf.prodMk hg)
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using h

private lemma isPreconnected_subdiv_inter_extendedTube {n : ℕ} (hn : 3 ≤ n) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) {B : Set (Fin 3 → Fin 4 → ℂ)}
    (hB_pre : IsPreconnected B) (h_half_mem : particleMixMap (1 / 2) '' B ⊆ extended_tube_n 3)
    {r : ℝ} (hr_pos : 0 < r) :
    let W : Set (Fin n → Fin 4 → ℂ) :=
      (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ) => subdivEmbed n ε₀ p.1 p.2) ''
        (particleMixTube B (1 / 2) ×ˢ Metric.ball 0 r)
    IsPreconnected (W ∩ extended_tube_n n) := by
  intro W
  let M : Set (Fin 3 → Fin 4 → ℂ) := particleMixTube B (1 / 2) ∩ extended_tube_n 3
  let S₀ : Set (Fin n → Fin 4 → ℂ) := (fun a => subdivEmbed n ε₀ a 0) '' M
  have hM_pre : IsPreconnected M :=
    isPreconnected_particleMixTube_inter_extendedTube hB_pre (by norm_num) (by norm_num) h_half_mem
  have hS₀_cont : Continuous (fun a : Fin 3 → Fin 4 → ℂ => subdivEmbed n ε₀ a 0) :=
    continuous_subdivEmbed_of_continuous n ε₀ continuous_id continuous_const
  have hS₀_pre : IsPreconnected S₀ := hM_pre.image _ hS₀_cont.continuousOn
  have hS₀_sub : S₀ ⊆ W ∩ extended_tube_n n := by
    rintro _ ⟨a, ⟨ha_mix, ha_et⟩, rfl⟩
    refine ⟨⟨(a, 0), ⟨ha_mix, Metric.mem_ball_self hr_pos⟩, rfl⟩,
      subdivEmbed_zero_mem_extended_tube hn hε₀ hε₁ ha_et⟩
  have h_join : ∀ z ∈ W ∩ extended_tube_n n, ∃ P : Set (Fin n → Fin 4 → ℂ),
      IsPreconnected P ∧ z ∈ P ∧ P ⊆ W ∩ extended_tube_n n ∧ (P ∩ S₀).Nonempty := by
    rintro z ⟨⟨⟨a, δ⟩, ⟨ha_mix, hδ_ball⟩, rfl⟩, hz_et⟩
    rcases Set.mem_iUnion.mp hz_et with ⟨Λ, w, hw, h_eq⟩
    dsimp only at h_eq
    let wa : Fin 3 → Fin 4 → ℂ := w ∘ subdivAnchorIdx n hn
    have hwa_fwd : wa ∈ forward_tube_n 3 :=
      forward_tube_comp_strictMono (subdivAnchorIdx_strictMono n hn) hw
    have hΛwa : Λ • wa = a := by
      ext k μ
      have hk := congrFun (congrFun h_eq (subdivAnchorIdx n hn k)) μ
      have h_emb := congrFun (congrFun (subdivEmbed_anchorIdx hn ε₀ a δ) k) μ
      exact hk.trans h_emb
    have ha_et : a ∈ extended_tube_n 3 := Set.mem_iUnion.mpr ⟨Λ, wa, hwa_fwd, hΛwa⟩
    let w₀ : Fin n → Fin 4 → ℂ := subdivEmbed n ε₀ wa 0
    have hw₀_fwd : w₀ ∈ forward_tube_n n := subdivEmbed_zero_mem_forward_tube hn hε₀ hε₁ hwa_fwd
    have hΛw₀ : Λ • w₀ = subdivEmbed n ε₀ a 0 := by
      have hΛ0 : (Λ • (0 : Fin (n - 3) → Fin 4 → ℂ)) = 0 := by
        ext k μ
        change (Λ.val.val *ᵥ (0 : Fin 4 → ℂ)) μ = 0
        simp
      calc Λ • w₀ = subdivEmbed n ε₀ (Λ • wa) (Λ • 0) :=
            (subdivEmbed_lorentz_smul n ε₀ Λ wa 0).symm
        _ = subdivEmbed n ε₀ a 0 := by rw [hΛwa, hΛ0]
    let γ : ℝ → Fin n → Fin 4 → ℂ := fun t => subdivEmbed n ε₀ a (((1 - t : ℝ) : ℂ) • δ)
    have hγ_cont : Continuous γ :=
      continuous_subdivEmbed_of_continuous n ε₀ continuous_const
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
          continuous_const)
    let P : Set (Fin n → Fin 4 → ℂ) := γ '' Set.Icc (0 : ℝ) 1
    have hP_pre : IsPreconnected P :=
      (convex_Icc (0 : ℝ) 1).isPreconnected.image _ hγ_cont.continuousOn
    have hγ0 : γ 0 = subdivEmbed n ε₀ a δ := by simp [γ]
    have hγ1 : γ 1 = subdivEmbed n ε₀ a 0 := by simp [γ]
    refine ⟨P, hP_pre, ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩, ?_,
      ⟨subdivEmbed n ε₀ a 0, ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩, a, ⟨ha_mix, ha_et⟩, rfl⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨(a, ((1 - t : ℝ) : ℂ) • δ), ⟨ha_mix, ?_⟩, rfl⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (sub_nonneg.mpr ht.2)]
      have hδ_lt : ‖δ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hδ_ball
      have h_le : (1 - t) * ‖δ‖ ≤ 1 * ‖δ‖ :=
        mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg δ)
      linarith
    · let w_t : Fin n → Fin 4 → ℂ := ((1 - t : ℝ) : ℂ) • w + ((t : ℝ) : ℂ) • w₀
      have hw_t_fwd : w_t ∈ forward_tube_n n := by
        intro i hi
        have h_im_eq : (fun k => -((w_t i - w_t ⟨i.val + 1, hi⟩) k).im) =
            (1 - t) • (fun k => -((w i - w ⟨i.val + 1, hi⟩) k).im) +
              t • (fun k => -((w₀ i - w₀ ⟨i.val + 1, hi⟩) k).im) := by
          ext k
          simp only [w_t, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          ring
        change (fun k => -((w_t i - w_t ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
        rw [h_im_eq]
        exact forward_light_cone_convex (hw i hi) (hw₀_fwd i hi) (sub_nonneg.mpr ht.2) ht.1
          (by ring)
      refine Set.mem_iUnion.mpr ⟨Λ, w_t, hw_t_fwd, ?_⟩
      have h_lin : Λ • w_t =
          ((1 - t : ℝ) : ℂ) • subdivEmbed n ε₀ a δ + ((t : ℝ) : ℂ) • subdivEmbed n ε₀ a 0 := by
        ext i μ
        change (Λ.val.val *ᵥ (((1 - t : ℝ) : ℂ) • w i + ((t : ℝ) : ℂ) • w₀ i)) μ = _
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        have hwi : Λ.val.val *ᵥ w i = subdivEmbed n ε₀ a δ i := congrFun h_eq i
        have hw0i : Λ.val.val *ᵥ w₀ i = subdivEmbed n ε₀ a 0 i := congrFun hΛw₀ i
        rw [hwi, hw0i]
        rfl
      dsimp only
      rw [h_lin, subdivEmbed_convex_comb]
      have ha_comb : ((1 - t : ℝ) : ℂ) • a + ((t : ℝ) : ℂ) • a = a := by
        ext k μ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      have hδ_comb : ((1 - t : ℝ) : ℂ) • δ + ((t : ℝ) : ℂ) • 0 = ((1 - t : ℝ) : ℂ) • δ := by
        rw [smul_zero, add_zero]
      rw [ha_comb, hδ_comb]
  intro U V hU hV h_cov ⟨zU, hzUT, hzUU⟩ ⟨zV, hzVT, hzVV⟩
  have hS₀_cov : S₀ ⊆ U ∪ V := fun w hw => h_cov (hS₀_sub hw)
  by_cases hSU : (S₀ ∩ U).Nonempty
  · by_cases hSV : (S₀ ∩ V).Nonempty
    · obtain ⟨w, hwS, hwUV⟩ := hS₀_pre U V hU hV hS₀_cov hSU hSV
      exact ⟨w, hS₀_sub hwS, hwUV⟩
    · have hS₀_sub_U : S₀ ⊆ U := fun w hw =>
        (hS₀_cov hw).elim id fun hwV => False.elim (hSV ⟨w, hw, hwV⟩)
      obtain ⟨P, hP_pre, hzVP, hP_sub, ⟨w₀, hw₀P, hw₀S⟩⟩ := h_join zV hzVT
      obtain ⟨w, hwP, hwUV⟩ := hP_pre U V hU hV (hP_sub.trans h_cov)
        ⟨w₀, hw₀P, hS₀_sub_U hw₀S⟩ ⟨zV, hzVP, hzVV⟩
      exact ⟨w, hP_sub hwP, hwUV⟩
  · have hS₀_sub_V : S₀ ⊆ V := fun w hw =>
      (hS₀_cov hw).elim (fun hwU => False.elim (hSU ⟨w, hw, hwU⟩)) id
    obtain ⟨P, hP_pre, hzUP, hP_sub, ⟨w₀, hw₀P, hw₀S⟩⟩ := h_join zU hzUT
    obtain ⟨w, hwP, hwUV⟩ := hP_pre U V hU hV (hP_sub.trans h_cov)
      ⟨zU, hzUP, hzUU⟩ ⟨w₀, hw₀P, hS₀_sub_V hw₀S⟩
    exact ⟨w, hP_sub hwP, hwUV⟩

theorem exists_proper_holomorphicExtension_permutedExtendedTube_of_ge_three {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ (Ω : Set (Fin n → Fin 4 → ℂ)) (zStar : Fin n → Fin 4 → ℂ),
      zStar ∈ Ω \ closure (permutedExtendedTube n) ∧
        Ω ⊆ pairwiseCutDomain n ∧
        IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω ∧
        IsAnalyticExtensionDomain (permutedExtendedTube n) Ω := by
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, ⟨r_sph, hr_sph, h_sph⟩, ⟨r_cb, hr_cb, h_cb⟩⟩ :=
    exists_eps_hartogs_sphere_and_closedBall hn
  let G_obs : ℝ × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) → (Fin n → Fin 4 → ℂ) :=
    fun p => subdivEmbed n ε₀ (particleMixMap p.1 p.2.1) p.2.2
  have hG_obs_cont : Continuous G_obs := by
    have h_mix : Continuous (fun p : ℝ × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) =>
        particleMixMap p.1 p.2.1) :=
      continuous_particleMixMap_comp continuous_fst (continuous_fst.comp continuous_snd)
    exact continuous_subdivEmbed_of_continuous n ε₀ h_mix (continuous_snd.comp continuous_snd)
  obtain ⟨r_obs, hr_obs, h_obs⟩ := exists_ball_compact_preimage
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 / 2)))
    ⟨0, ⟨le_rfl, by norm_num⟩⟩
    ((isOpen_subdivObstructedOpenSet n hn).preimage hG_obs_cont)
    (x₀ := (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)))
    (fun s hs => subdivEmbed_spine_mem_subdivObstructedOpenSet hn hε₀_pos hε₀_lt1 hs)
  let r : ℝ := min r_sph (min r_cb r_obs)
  have hr_pos : 0 < r := lt_min hr_sph (lt_min hr_cb hr_obs)
  let B : Set (Fin 3 → Fin 4 → ℂ) := Metric.ball zStar3 r
  let Dδ : Set (Fin (n - 3) → Fin 4 → ℂ) := Metric.ball 0 r
  let H := subdivHomeo n hn ε₀
  let W : Set (Fin n → Fin 4 → ℂ) := H '' (particleMixTube B (1 / 2) ×ˢ Dδ)
  let B₀ : Set (Fin n → Fin 4 → ℂ) := H '' ((particleMixMap (1 / 2) '' B) ×ˢ Dδ)
  let Ω : Set (Fin n → Fin 4 → ℂ) := permutedExtendedTube n ∪ W
  let zStar : Fin n → Fin 4 → ℂ := subdivEmbed n ε₀ zStar3 0
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conn : IsConnected B :=
    (convex_ball zStar3 r).isConnected (Metric.nonempty_ball.mpr hr_pos)
  have hDδ_open : IsOpen Dδ := Metric.isOpen_ball
  have hDδ_conn : IsConnected Dδ :=
    (convex_ball (0 : Fin (n - 3) → Fin 4 → ℂ) r).isConnected (Metric.nonempty_ball.mpr hr_pos)
  have hMix_open : IsOpen (particleMixTube B (1 / 2)) :=
    isOpen_particleMixTube hB_open (by norm_num)
  have hMix_conn : IsConnected (particleMixTube B (1 / 2)) :=
    isConnected_particleMixTube hB_conn (by norm_num)
  have hW_open : IsOpen W := H.isOpenMap _ (hMix_open.prod hDδ_open)
  have hW_conn : IsConnected W := (hMix_conn.prod hDδ_conn).image H H.continuous.continuousOn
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
  have hB₀_sub_et : B₀ ⊆ extended_tube_n n := by
    rintro _ ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩
    dsimp [H, subdivHomeo]
    have h_et := h_cb b (hB_cb hb) δ (hD_cb hδ) 0 (Metric.mem_closedBall_self zero_le_one)
    simpa only [hartogsDiscMapN_zero] using h_et
  have h_half_mem3 : particleMixMap (1 / 2) '' B ⊆ extended_tube_n 3 := by
    rintro _ ⟨b, hb, rfl⟩
    have hz_et : subdivEmbed n ε₀ (particleMixMap (1 / 2) b) 0 ∈ extended_tube_n n :=
      hB₀_sub_et ⟨(particleMixMap (1 / 2) b, 0),
        ⟨⟨b, hb, rfl⟩, Metric.mem_ball_self hr_pos⟩, rfl⟩
    have h_comp := extended_tube_comp_strictMono (subdivAnchorIdx_strictMono n hn) hz_et
    rwa [subdivEmbed_anchorIdx hn ε₀ (particleMixMap (1 / 2) b) 0] at h_comp
  have hW_sub_obs : W ⊆ subdivObstructedOpenSet n hn := by
    rintro _ ⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩
    rcases Set.mem_iUnion.mp ha_mix with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)) r_obs := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (hB_obs hb) (hD_obs hδ)
    exact h_obs s hs_Icc (b, δ) h_pair
  have h_inter_eq : W ∩ permutedExtendedTube n = W ∩ extended_tube_n n := by
    ext z
    constructor
    · rintro ⟨hzW, hz_perm⟩
      exact ⟨hzW, mem_extended_tube_of_mem_subdivObstructedOpenSet hn (hW_sub_obs hzW) hz_perm⟩
    · rintro ⟨hzW, hz_et⟩
      exact ⟨hzW, extended_tube_subset_permutedExtendedTube n hz_et⟩
  have h_inter_pre : IsPreconnected (W ∩ permutedExtendedTube n) := by
    rw [h_inter_eq]
    have hW_eq : W = (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ) =>
        subdivEmbed n ε₀ p.1 p.2) '' (particleMixTube B (1 / 2) ×ˢ Metric.ball 0 r) := rfl
    rw [hW_eq]
    exact isPreconnected_subdiv_inter_extendedTube hn hε₀_pos hε₀_lt1 hB_conn.isPreconnected
      h_half_mem3 hr_pos
  have hB₀_sub : B₀ ⊆ W ∩ permutedExtendedTube n := by
    refine Set.subset_inter ?_ (fun z hz => extended_tube_subset_permutedExtendedTube n
      (hB₀_sub_et hz))
    rintro _ ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩
    refine ⟨(particleMixMap (1 / 2) b, δ), ⟨?_, hδ⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨1 / 2, Set.mem_iUnion.mpr ⟨⟨by norm_num, le_rfl⟩, b, hb, rfl⟩⟩
  have hγ0 : ∀ z ∈ B₀, hartogsDiscMapN n ε₀ z 0 = z := fun z _ => hartogsDiscMapN_zero n ε₀ z
  have h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      hartogsDiscMapN n ε₀ z u ∈ permutedExtendedTube n := by
    rintro _ ⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩ u hu
    rcases Set.mem_iUnion.mp ha_mix with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    dsimp [H, subdivHomeo]
    exact h_sph s hs_Icc b (hB_sph hb) δ (hD_sph hδ) u hu
  have h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      hartogsDiscMapN n ε₀ z u ∈ permutedExtendedTube n := by
    rintro _ ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩ u hu
    dsimp [H, subdivHomeo]
    exact extended_tube_subset_permutedExtendedTube n (h_cb b (hB_cb hb) δ (hD_cb hδ) u hu)
  have h_hol : IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω :=
    isHolomorphicExtensionDomain_union_of_hartogsDisc (isOpen_permutedExtendedTube n)
      (isConnected_permutedExtendedTube n) hW_open hW_conn h_inter_pre hB₀_open hB₀_ne hB₀_sub
      (contDiff_uncurry_hartogsDiscMapN n ε₀) hγ0 h_sphere h_closed
  have h_an : IsAnalyticExtensionDomain (permutedExtendedTube n) Ω :=
    isAnalyticExtensionDomain_union_of_hartogsDisc (isOpen_permutedExtendedTube n)
      (isConnected_permutedExtendedTube n) hW_open hW_conn h_inter_pre hB₀_open hB₀_ne hB₀_sub
      (contDiff_uncurry_hartogsDiscMapN n ε₀) hγ0 h_sphere h_closed
  have hz_mem_W : zStar ∈ W :=
    ⟨(zStar3, 0), ⟨subset_particleMixTube_self B (by norm_num) (Metric.mem_ball_self hr_pos),
      Metric.mem_ball_self hr_pos⟩, rfl⟩
  have hz_not_cl : zStar ∉ closure (permutedExtendedTube n) := by
    intro hcl
    have hcl3 := closure_permutedExtendedTube_comp_injective (subdivAnchorIdx_injective n hn) hcl
    rw [subdivEmbed_anchorIdx hn ε₀ zStar3 0] at hcl3
    exact zStar3_not_mem_closure_permutedExtendedTube hcl3
  exact ⟨Ω, zStar, ⟨Or.inr hz_mem_W, hz_not_cl⟩,
    holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain n h_hol, h_hol, h_an⟩

theorem exists_proper_holomorphicExtension_permutedExtendedTube_four :
    ∃ (Ω : Set (Fin 4 → Fin 4 → ℂ)) (zStar : Fin 4 → Fin 4 → ℂ),
      zStar ∈ Ω \ closure (permutedExtendedTube 4) ∧
        Ω ⊆ pairwiseCutDomain 4 ∧
        IsHolomorphicExtensionDomain (permutedExtendedTube 4) Ω ∧
        IsAnalyticExtensionDomain (permutedExtendedTube 4) Ω :=
  exists_proper_holomorphicExtension_permutedExtendedTube_of_ge_three (by decide : 3 ≤ 4)

theorem not_isDomainOfHolomorphy_permutedExtendedTube_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsDomainOfHolomorphy (permutedExtendedTube n) := by
  intro h_dom
  obtain ⟨Ω, zStar, hz_diff, _, h_hol, _⟩ :=
    exists_proper_holomorphicExtension_permutedExtendedTube_of_ge_three hn
  have h_eq : Ω = permutedExtendedTube n := h_dom.2.2 Ω h_hol
  rw [h_eq] at hz_diff
  exact hz_diff.2 (subset_closure hz_diff.1)

theorem not_isDomainOfHolomorphy_permutedExtendedTube_four :
    ¬ IsDomainOfHolomorphy (permutedExtendedTube 4) :=
  not_isDomainOfHolomorphy_permutedExtendedTube_of_ge_three (by decide : 3 ≤ 4)

theorem isDomainOfHolomorphy_univ (n : ℕ) :
    IsDomainOfHolomorphy (Set.univ : Set (Fin n → Fin 4 → ℂ)) :=
  ⟨isOpen_univ, isConnected_univ, fun _ hΩ => Set.eq_univ_of_univ_subset hΩ.2.2.1⟩

theorem isDomainOfHolomorphy_permutedExtendedTube_of_le_one {n : ℕ} (hn : n ≤ 1) :
    IsDomainOfHolomorphy (permutedExtendedTube n) := by
  rw [permutedExtendedTube_eq_univ_of_le_one hn]
  exact isDomainOfHolomorphy_univ n

theorem isDomainOfHolomorphy_permutedExtendedTube_of_le_two {n : ℕ} (hn : n ≤ 2) :
    IsDomainOfHolomorphy (permutedExtendedTube n) := by
  by_cases h2 : n = 2
  · subst h2
    exact isDomainOfHolomorphy_permutedExtendedTube_two
  · exact isDomainOfHolomorphy_permutedExtendedTube_of_le_one (by omega)

theorem isDomainOfHolomorphy_permutedExtendedTube_iff (n : ℕ) :
    IsDomainOfHolomorphy (permutedExtendedTube n) ↔ n ≤ 2 := by
  constructor
  · intro h_dom
    by_contra hn2
    exact not_isDomainOfHolomorphy_permutedExtendedTube_of_ge_three (by omega) h_dom
  · exact isDomainOfHolomorphy_permutedExtendedTube_of_le_two

theorem wightmanPermutedTubeExt_extends_past_closure_of_ge_three {ι : Type*} [Fintype ι]
    [DecidableEq ι] (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ}
    (hη : η = 1 ∨ η = -1) (E : TubeExtension W) (h_cov : TubeCovariant R E)
    {n : ℕ} (hn : 3 ≤ n) (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E)) :
    ∃ (Ω : Set (Fin n → Fin 4 → ℂ)) (zStar : Fin n → Fin 4 → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ permutedExtendedTube n ⊆ Ω ∧
        Ω ⊆ pairwiseCutDomain n ∧ zStar ∈ Ω \ closure (permutedExtendedTube n) ∧
        ∀ α : Fin n → ι, ∃ F : (Fin n → Fin 4 → ℂ) → ℂ,
          AnalyticOnNhd ℂ F Ω ∧
            Set.EqOn F (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) ∧
            ∀ G : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ G Ω →
              Set.EqOn G (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) →
              Set.EqOn G F Ω := by
  obtain ⟨Ω, zStar, hz_diff, hΩ_cut, _, h_an⟩ :=
    exists_proper_holomorphicExtension_permutedExtendedTube_of_ge_three hn
  refine ⟨Ω, zStar, h_an.1, h_an.2.1, h_an.2.2.1, hΩ_cut, hz_diff, fun α => ?_⟩
  obtain ⟨F, hF_an, hF_eq⟩ :=
    h_an.2.2.2 (wightmanPermutedTubeExt R W η E n α)
      (analyticOnNhd_wightmanPermutedTubeExt R W hη E h_cov hperm α)
  refine ⟨F, hF_an, hF_eq, fun G hG_diff hG_eq => ?_⟩
  exact holomorphicExtension_unique h_an.1 h_an.2.1.isPreconnected (isOpen_permutedExtendedTube n)
    (isConnected_permutedExtendedTube n).nonempty h_an.2.2.1 hG_diff hF_an.differentiableOn
    hG_eq hF_eq

theorem freeKG_freeDirac_extension_past_closure_of_ge_three {m : ℝ} (hm : 0 < m)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ (Ω : Set (Fin n → Fin 4 → ℂ)) (zStar : Fin n → Fin 4 → ℂ),
      zStar ∈ Ω \ closure (permutedExtendedTube n) ∧
        Ω ⊆ pairwiseCutDomain n ∧
        IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω ∧
        IsAnalyticExtensionDomain (permutedExtendedTube n) Ω ∧
        (∀ (α : Fin n → Unit) (F : (Fin n → Fin 4 → ℂ) → ℂ),
          DifferentiableOn ℂ F Ω →
            Set.EqOn F (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1
              (freeKGTubeExtension m hm) n α) (permutedExtendedTube n) →
            Set.EqOn F (freeKGCutExt m hm n α) Ω) ∧
        (∀ (β : Fin n → Fin 2 ⊕ Fin 2) (F : (Fin n → Fin 4 → ℂ) → ℂ),
          DifferentiableOn ℂ F Ω →
            Set.EqOn F (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
              (freeDiracTubeExtension m hm) n β) (permutedExtendedTube n) →
            Set.EqOn F (freeDiracCutExt m hm n β) Ω) := by
  obtain ⟨Ω, zStar, hz_diff, hΩ_cut, h_hol, h_an⟩ :=
    exists_proper_holomorphicExtension_permutedExtendedTube_of_ge_three hn
  have hsum := freeKG_freeDirac_holomorphyEnvelope_summary hm
  refine ⟨Ω, zStar, hz_diff, hΩ_cut, h_hol, h_an, ?_, ?_⟩
  · intro α F hF_diff hF_eq
    have hkg := hsum.2.2.1 n α
    have hcut_diff : DifferentiableOn ℂ (freeKGCutExt m hm n α) Ω :=
      (hkg.1.mono hΩ_cut).differentiableOn
    have hcut_eq : Set.EqOn (freeKGCutExt m hm n α)
        (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) n α)
        (permutedExtendedTube n) := hkg.2
    exact holomorphicExtension_unique h_hol.1 h_hol.2.1.isPreconnected
      (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n).nonempty
      h_hol.2.2.1 hF_diff hcut_diff hF_eq hcut_eq
  · intro β F hF_diff hF_eq
    have hdir := hsum.2.2.2.1 n β
    have hcut_diff : DifferentiableOn ℂ (freeDiracCutExt m hm n β) Ω :=
      (hdir.1.mono hΩ_cut).differentiableOn
    have hcut_eq : Set.EqOn (freeDiracCutExt m hm n β)
        (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
          (freeDiracTubeExtension m hm) n β) (permutedExtendedTube n) := hdir.2
    exact holomorphicExtension_unique h_hol.1 h_hol.2.1.isPreconnected
      (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n).nonempty
      h_hol.2.2.1 hF_diff hcut_diff hF_eq hcut_eq

theorem phase3_2_universal_pointSplitting_and_dichotomy_summary {m : ℝ} (hm : 0 < m) :
    (∀ n : ℕ, IsDomainOfHolomorphy (permutedExtendedTube n) ↔ n ≤ 2) ∧
      ¬ IsDomainOfHolomorphy (permutedExtendedTube 4) ∧
      (∀ {n : ℕ}, 3 ≤ n →
        ∃ (Ω : Set (Fin n → Fin 4 → ℂ)) (zStar : Fin n → Fin 4 → ℂ),
          zStar ∈ Ω \ closure (permutedExtendedTube n) ∧
            Ω ⊆ pairwiseCutDomain n ∧
            IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω ∧
            IsAnalyticExtensionDomain (permutedExtendedTube n) Ω ∧
            (∀ (α : Fin n → Unit) (F : (Fin n → Fin 4 → ℂ) → ℂ),
              DifferentiableOn ℂ F Ω →
                Set.EqOn F (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1
                  (freeKGTubeExtension m hm) n α) (permutedExtendedTube n) →
                Set.EqOn F (freeKGCutExt m hm n α) Ω) ∧
            (∀ (β : Fin n → Fin 2 ⊕ Fin 2) (F : (Fin n → Fin 4 → ℂ) → ℂ),
              DifferentiableOn ℂ F Ω →
                Set.EqOn F (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
                  (freeDiracTubeExtension m hm) n β) (permutedExtendedTube n) →
                Set.EqOn F (freeDiracCutExt m hm n β) Ω)) :=
  ⟨isDomainOfHolomorphy_permutedExtendedTube_iff,
    not_isDomainOfHolomorphy_permutedExtendedTube_four,
    fun {_} hn => freeKG_freeDirac_extension_past_closure_of_ge_three hm hn⟩

theorem isHolomorphicExtensionDomain_union_iUnion_of_pairwise_disjoint {ι : Type*} {n : ℕ}
    {D : Set (Fin n → Fin 4 → ℂ)} {W : ι → Set (Fin n → Fin 4 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hW_open : ∀ b, IsOpen (W b))
    (hW_disj : Pairwise fun b₁ b₂ => Disjoint (W b₁) (W b₂))
    (h_ext : ∀ b, IsHolomorphicExtensionDomain D (D ∪ W b)) :
    IsHolomorphicExtensionDomain D (D ∪ ⋃ b, W b) := by
  let Ω : Set (Fin n → Fin 4 → ℂ) := D ∪ ⋃ b, W b
  have hΩ_open : IsOpen Ω := hD_open.union (isOpen_iUnion hW_open)
  have hΩ_ne : Ω.Nonempty := hD_conn.nonempty.mono Set.subset_union_left
  have hΩ_pre : IsPreconnected Ω := by
    intro U V hU hV h_cov ⟨zU, hzU_Ω, hzUU⟩ ⟨zV, hzV_Ω, hzVV⟩
    by_cases hDU : (D ∩ U).Nonempty
    · by_cases hDV : (D ∩ V).Nonempty
      · obtain ⟨w, hwD, hwUV⟩ := hD_conn.isPreconnected U V hU hV
          (Set.subset_union_left.trans h_cov) hDU hDV
        exact ⟨w, Or.inl hwD, hwUV⟩
      · have hD_sub_U : D ⊆ U := fun w hw =>
          (h_cov (Or.inl hw)).elim id fun hwV => False.elim (hDV ⟨w, hw, hwV⟩)
        rcases hzV_Ω with hzV_D | hzV_W
        · exact ⟨zV, Or.inl hzV_D, hD_sub_U hzV_D, hzVV⟩
        · rcases Set.mem_iUnion.mp hzV_W with ⟨b, hzV_Wb⟩
          have hb_sub : D ∪ W b ⊆ U ∪ V := fun w hw => by
            rcases hw with hwD | hwW
            · exact h_cov (Or.inl hwD)
            · exact h_cov (Or.inr (Set.mem_iUnion.mpr ⟨b, hwW⟩))
          obtain ⟨zD, hzD⟩ := hD_conn.nonempty
          obtain ⟨w, hw_b, hwUV⟩ := (h_ext b).2.1.isPreconnected U V hU hV hb_sub
            ⟨zD, Or.inl hzD, hD_sub_U hzD⟩ ⟨zV, Or.inr hzV_Wb, hzVV⟩
          rcases hw_b with hwD | hwW
          · exact ⟨w, Or.inl hwD, hwUV⟩
          · exact ⟨w, Or.inr (Set.mem_iUnion.mpr ⟨b, hwW⟩), hwUV⟩
    · have hD_sub_V : D ⊆ V := fun w hw =>
        (h_cov (Or.inl hw)).elim (fun hwU => False.elim (hDU ⟨w, hw, hwU⟩)) id
      rcases hzU_Ω with hzU_D | hzU_W
      · exact ⟨zU, Or.inl hzU_D, hzUU, hD_sub_V hzU_D⟩
      · rcases Set.mem_iUnion.mp hzU_W with ⟨b, hzU_Wb⟩
        have hb_sub : D ∪ W b ⊆ U ∪ V := fun w hw => by
          rcases hw with hwD | hwW
          · exact h_cov (Or.inl hwD)
          · exact h_cov (Or.inr (Set.mem_iUnion.mpr ⟨b, hwW⟩))
        obtain ⟨zD, hzD⟩ := hD_conn.nonempty
        obtain ⟨w, hw_b, hwUV⟩ := (h_ext b).2.1.isPreconnected U V hU hV hb_sub
          ⟨zU, Or.inr hzU_Wb, hzUU⟩ ⟨zD, Or.inl hzD, hD_sub_V hzD⟩
        rcases hw_b with hwD | hwW
        · exact ⟨w, Or.inl hwD, hwUV⟩
        · exact ⟨w, Or.inr (Set.mem_iUnion.mpr ⟨b, hwW⟩), hwUV⟩
  refine ⟨hΩ_open, ⟨hΩ_ne, hΩ_pre⟩, Set.subset_union_left, fun f hf => ?_⟩
  classical
  let Fb : ι → (Fin n → Fin 4 → ℂ) → ℂ := fun b => Classical.choose ((h_ext b).2.2.2 f hf)
  have hFb_diff : ∀ b, DifferentiableOn ℂ (Fb b) (D ∪ W b) := fun b =>
    (Classical.choose_spec ((h_ext b).2.2.2 f hf)).1
  have hFb_eq : ∀ b, Set.EqOn (Fb b) f D := fun b =>
    (Classical.choose_spec ((h_ext b).2.2.2 f hf)).2
  let F : (Fin n → Fin 4 → ℂ) → ℂ := fun z =>
    if z ∈ D then f z else if h : ∃ b, z ∈ W b then Fb (Classical.choose h) z else 0
  have hF_D : Set.EqOn F f D := fun z hz => ite_eq_left hz
  have hF_W : ∀ b, Set.EqOn F (Fb b) (W b) := by
    intro b w hw
    by_cases hwD : w ∈ D
    · simp only [F, ite_eq_left hwD]
      exact (hFb_eq b hwD).symm
    · have h_ex : ∃ b', w ∈ W b' := ⟨b, hw⟩
      simp only [F, ite_eq_right hwD, dite_eq_left h_ex]
      let b' : ι := Classical.choose h_ex
      have hb' : w ∈ W b' := Classical.choose_spec h_ex
      have h_eq_b : b' = b := by
        by_contra hne
        exact Set.disjoint_left.mp (hW_disj hne) hb' hw
      change Fb b' w = Fb b w
      rw [h_eq_b]
  refine ⟨F, fun z hz => ?_, hF_D⟩
  rcases hz with hzD | hzW
  · exact (((hf z hzD).differentiableAt (hD_open.mem_nhds hzD)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hD_open.mem_nhds hzD) fun w hw => hF_D hw)).differentiableWithinAt
  · rcases Set.mem_iUnion.mp hzW with ⟨b, hzb⟩
    have hFb_W : DifferentiableOn ℂ (Fb b) (W b) := (hFb_diff b).mono Set.subset_union_right
    exact (((hFb_W z hzb).differentiableAt ((hW_open b).mem_nhds hzb)).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((hW_open b).mem_nhds hzb) fun w hw =>
        hF_W b hw)).differentiableWithinAt

theorem isAnalyticExtensionDomain_union_iUnion_of_pairwise_disjoint {ι : Type*} {n : ℕ}
    {D : Set (Fin n → Fin 4 → ℂ)} {W : ι → Set (Fin n → Fin 4 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hW_open : ∀ b, IsOpen (W b))
    (hW_disj : Pairwise fun b₁ b₂ => Disjoint (W b₁) (W b₂))
    (h_ext : ∀ b, IsAnalyticExtensionDomain D (D ∪ W b)) :
    IsAnalyticExtensionDomain D (D ∪ ⋃ b, W b) := by
  refine (isAnalyticExtensionDomain_iff_isHolomorphicExtensionDomain hD_open).mpr ?_
  refine isHolomorphicExtensionDomain_union_iUnion_of_pairwise_disjoint hD_open hD_conn hW_open
    hW_disj fun b => ?_
  exact (isAnalyticExtensionDomain_iff_isHolomorphicExtensionDomain hD_open).mp (h_ext b)

def subdivOrderFunc (v : Fin 4 → ℂ) : ℝ :=
  (v 1 - v 3).re

def subdivOrderChamber (n : ℕ) : Set (Fin n → Fin 4 → ℂ) :=
  { z | ∀ i j : Fin n, i < j → subdivOrderFunc (z j) < subdivOrderFunc (z i) }

lemma continuous_subdivOrderFunc : Continuous subdivOrderFunc :=
  Complex.continuous_re.comp ((continuous_apply 1).sub (continuous_apply 3))

lemma isOpen_subdivOrderChamber (n : ℕ) : IsOpen (subdivOrderChamber n) := by
  have h_eq : subdivOrderChamber n =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j),
        { z : Fin n → Fin 4 → ℂ | subdivOrderFunc (z j) < subdivOrderFunc (z i) } := by
    ext z
    simp [subdivOrderChamber]
  rw [h_eq]
  refine isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt (continuous_subdivOrderFunc.comp (continuous_apply j))
    (continuous_subdivOrderFunc.comp (continuous_apply i))

lemma subdivOrderChamber_add_const (n : ℕ) (c : Fin 4 → ℂ) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ subdivOrderChamber n) :
    (fun i => z i + c) ∈ subdivOrderChamber n := by
  intro i j hij
  have h_eq : ∀ v : Fin 4 → ℂ, subdivOrderFunc (v + c) = subdivOrderFunc v + subdivOrderFunc c := by
    intro v
    change ((v 1 + c 1) - (v 3 + c 3)).re = (v 1 - v 3).re + (c 1 - c 3).re
    rw [Complex.sub_re, Complex.add_re, Complex.add_re, Complex.sub_re, Complex.sub_re]
    ring
  change subdivOrderFunc (z j + c) < subdivOrderFunc (z i + c)
  rw [h_eq (z j), h_eq (z i)]
  linarith [hz i j hij]

private lemma strictMono_fin_le {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ i : Fin n, i.val ≤ (f i).val := by
  have h_nat : ∀ (k : ℕ) (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have ih_k := ih (by omega)
      have hlt : (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ := Fin.lt_def.mpr (by dsimp; omega)
      have hlt_val : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val := hf hlt
      omega
  intro i
  exact h_nat i.val i.isLt

private lemma strictMono_perm_eq_one {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : StrictMono τ) :
    τ = 1 := by
  have hτ_symm : StrictMono τ.symm := by
    intro a b hab
    by_contra h_not
    have h_le : τ.symm b ≤ τ.symm a := le_of_not_gt h_not
    have h_ba : τ (τ.symm b) ≤ τ (τ.symm a) := hτ.monotone h_le
    simp only [Equiv.apply_symm_apply] at h_ba
    exact not_le_of_gt hab h_ba
  apply Equiv.ext
  intro i
  have h1 : i.val ≤ (τ i).val := strictMono_fin_le hτ i
  have h2 : (τ i).val ≤ (τ.symm (τ i)).val := strictMono_fin_le hτ_symm (τ i)
  rw [Equiv.symm_apply_apply] at h2
  apply Fin.ext
  change (τ i).val = ((1 : Equiv.Perm (Fin n)) i).val
  simp only [Equiv.Perm.coe_one, id_eq]
  omega

lemma eq_of_mem_subdivOrderChamber_perm {n : ℕ} {z : Fin n → Fin 4 → ℂ}
    {π₁ π₂ : Equiv.Perm (Fin n)}
    (h₁ : (z ∘ π₁) ∈ subdivOrderChamber n)
    (h₂ : (z ∘ π₂) ∈ subdivOrderChamber n) :
    π₁ = π₂ := by
  let τ : Equiv.Perm (Fin n) := π₂.symm * π₁
  have hτ_strict : StrictMono τ := by
    intro i j hij
    have h1 := h₁ i j hij
    have hp₁ : ∀ k, π₁ k = π₂ (τ k) := fun k => by
      change π₁ k = π₂ (π₂.symm (π₁ k))
      simp
    change subdivOrderFunc (z (π₁ j)) < subdivOrderFunc (z (π₁ i)) at h1
    rw [hp₁ j, hp₁ i] at h1
    rcases lt_trichotomy (τ i) (τ j) with hlt | heq | hgt
    · exact hlt
    · exact False.elim (hij.ne (τ.injective heq))
    · have h2 := h₂ (τ j) (τ i) hgt
      change subdivOrderFunc (z (π₂ (τ i))) < subdivOrderFunc (z (π₂ (τ j))) at h2
      exact False.elim (lt_asymm h1 h2)
  have hτ_one : τ = 1 := strictMono_perm_eq_one hτ_strict
  have h_mul : π₂ * τ = π₁ := by
    dsimp [τ]
    change π₂ * (π₂⁻¹ * π₁) = π₁
    exact mul_inv_cancel_left π₂ π₁
  rw [hτ_one, mul_one] at h_mul
  exact h_mul.symm

theorem disjoint_perm_subdivOrderChamber (n : ℕ) :
    Pairwise fun π₁ π₂ : Equiv.Perm (Fin n) =>
      Disjoint { z : Fin n → Fin 4 → ℂ | (z ∘ π₁) ∈ subdivOrderChamber n }
        { z : Fin n → Fin 4 → ℂ | (z ∘ π₂) ∈ subdivOrderChamber n } := by
  intro π₁ π₂ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  exact hne (eq_of_mem_subdivOrderChamber_perm hz₁ hz₂)

lemma subdivEmbed_particleMixMap_mem_subdivOrderChamber {n : ℕ} (hn : 3 ≤ n) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) (s : ℝ) :
    subdivEmbed n ε₀ (particleMixMap s zStar3) 0 ∈ subdivOrderChamber n := by
  let a : Fin 3 → Fin 4 → ℂ := particleMixMap s zStar3
  let z : Fin n → Fin 4 → ℂ := subdivEmbed n ε₀ a 0
  have ha0 : subdivOrderFunc (a 0) = 5 := by
    have h01 : zStar3 0 1 = 5 - 3 * Complex.I := by simp [zStar3, xEq3]
    have h03 : zStar3 0 3 = 0 := by simp [zStar3, xEq3]
    change ((a 0) 1 - (a 0) 3).re = 5
    have ha0_eq : a 0 = zStar3 0 := by simp [a, particleMixMap]
    rw [ha0_eq, h01, h03, sub_zero, Complex.sub_re, Complex.mul_re]
    norm_num
  have ha1 : subdivOrderFunc (a 1) = 0 := by
    have h11 : zStar3 1 1 = 0 := by simp [zStar3, xEq3]
    have h13 : zStar3 1 3 = 0 := by simp [zStar3, xEq3]
    have h01 : zStar3 0 1 = 5 - 3 * Complex.I := by simp [zStar3, xEq3]
    have h03 : zStar3 0 3 = 0 := by simp [zStar3, xEq3]
    have h21 : zStar3 2 1 = 0 := by simp [zStar3, xEq3]
    have h23 : zStar3 2 3 = 5 - 3 * Complex.I := by simp [zStar3, xEq3]
    change ((a 1) 1 - (a 1) 3).re = 0
    have h_eq1 : (a 1) 1 = ((s / 2 : ℝ) : ℂ) * (5 - 3 * Complex.I) := by
      change (((1 - s : ℝ) : ℂ) * zStar3 1 1 +
        ((s / 2 : ℝ) : ℂ) * (zStar3 0 1 + zStar3 2 1)) = _
      rw [h11, h01, h21]
      ring
    have h_eq3 : (a 1) 3 = ((s / 2 : ℝ) : ℂ) * (5 - 3 * Complex.I) := by
      change (((1 - s : ℝ) : ℂ) * zStar3 1 3 +
        ((s / 2 : ℝ) : ℂ) * (zStar3 0 3 + zStar3 2 3)) = _
      rw [h13, h03, h23]
      ring
    rw [h_eq1, h_eq3, sub_self, Complex.zero_re]
  have ha2 : subdivOrderFunc (a 2) = -5 := by
    have h21 : zStar3 2 1 = 0 := by simp [zStar3, xEq3]
    have h23 : zStar3 2 3 = 5 - 3 * Complex.I := by simp [zStar3, xEq3]
    change ((a 2) 1 - (a 2) 3).re = -5
    have ha2_eq : a 2 = zStar3 2 := by simp [a, particleMixMap]
    rw [ha2_eq, h21, h23, zero_sub, Complex.neg_re, Complex.sub_re, Complex.mul_re]
    norm_num
  have h_le_penult : ∀ k : Fin n, k.val ≤ n - 2 →
      subdivOrderFunc (z k) = 5 * (1 - subdivFrac n ε₀ k) := by
    intro k hk
    change subdivOrderFunc (subdivEmbed n ε₀ a 0 k) = _
    rw [subdivEmbed_zero_of_le_penult ε₀ a hk]
    have h_lin :
        subdivOrderFunc (((1 - subdivFrac n ε₀ k : ℝ) : ℂ) • a 0 +
          ((subdivFrac n ε₀ k : ℝ) : ℂ) • a 1) =
          (1 - subdivFrac n ε₀ k) * subdivOrderFunc (a 0) +
            subdivFrac n ε₀ k * subdivOrderFunc (a 1) := by
      change ((((1 - subdivFrac n ε₀ k : ℝ) : ℂ) * a 0 1 +
          ((subdivFrac n ε₀ k : ℝ) : ℂ) * a 1 1) -
        (((1 - subdivFrac n ε₀ k : ℝ) : ℂ) * a 0 3 +
          ((subdivFrac n ε₀ k : ℝ) : ℂ) * a 1 3)).re =
        (1 - subdivFrac n ε₀ k) * (a 0 1 - a 0 3).re +
          subdivFrac n ε₀ k * (a 1 1 - a 1 3).re
      rw [Complex.sub_re, Complex.add_re, Complex.add_re,
        Complex.mul_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_re]
      ring
    rw [h_lin, ha0, ha1]
    ring
  have h_last : subdivOrderFunc (z ⟨n - 1, by omega⟩) = -5 := by
    change subdivOrderFunc (subdivEmbed n ε₀ a 0 ⟨n - 1, by omega⟩) = -5
    rw [subdivEmbed_zero_at_last hn ε₀ a 0, ha2]
  intro i j hij
  have hjv : j.val < n := j.isLt
  have hijv : i.val < j.val := hij
  by_cases hj : j.val ≤ n - 2
  · have hi : i.val ≤ n - 2 := le_trans (le_of_lt hijv) hj
    change subdivOrderFunc (z j) < subdivOrderFunc (z i)
    rw [h_le_penult j hj, h_le_penult i hi]
    have hf : subdivFrac n ε₀ i < subdivFrac n ε₀ j :=
      subdivFrac_strictMono_prefix hε₀ hε₁ hij hj
    linarith
  · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hi : i.val ≤ n - 2 := by omega
    have hf_le : subdivFrac n ε₀ i ≤ 1 := by
      by_cases hi_lt : i.val < n - 2
      · exact (subdivFrac_lt_eps hε₀ hi_lt).le.trans hε₁.le
      · have hi_eq : i = ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, subdivFrac_penult hn ε₀]
    change subdivOrderFunc (z j) < subdivOrderFunc (z i)
    rw [hj_eq, h_last, h_le_penult i hi]
    linarith

def addConstCfg (n : ℕ) (c : Fin 4 → ℂ) (z : Fin n → Fin 4 → ℂ) : Fin n → Fin 4 → ℂ :=
  fun i => z i + c

lemma continuous_addConstCfg (n : ℕ) (c : Fin 4 → ℂ) : Continuous (addConstCfg n c) :=
  continuous_pi fun i => (continuous_apply i).add continuous_const

lemma continuous_uncurry_addConstCfg (n : ℕ) :
    Continuous (fun p : (Fin n → Fin 4 → ℂ) × (Fin 4 → ℂ) => addConstCfg n p.2 p.1) :=
  continuous_pi fun i => ((continuous_apply i).comp continuous_fst).add continuous_snd

lemma differentiable_addConstCfg (n : ℕ) (c : Fin 4 → ℂ) :
    Differentiable ℂ (addConstCfg n c) := by
  have h_eq : addConstCfg n c = fun z => z + fun _ => c := rfl
  rw [h_eq]
  exact differentiable_id.add (differentiable_const _)

lemma hartogsDiscMapN_addConstCfg (n : ℕ) (ε₀ : ℝ) (c : Fin 4 → ℂ)
    (z : Fin n → Fin 4 → ℂ) (u : ℂ) :
    hartogsDiscMapN n ε₀ (addConstCfg n c z) u =
      addConstCfg n c (hartogsDiscMapN n ε₀ z u) := by
  ext i μ
  simp only [hartogsDiscMapN, addConstCfg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma permutedExtendedTube_perm_iff {n : ℕ} (π : Equiv.Perm (Fin n))
    (z : Fin n → Fin 4 → ℂ) :
    (z ∘ π) ∈ permutedExtendedTube n ↔ z ∈ permutedExtendedTube n := by
  constructor
  · intro h
    have h_inv := permutedExtendedTube_perm_invariant n π⁻¹ h
    have h_eq : (z ∘ π) ∘ (π⁻¹ : Equiv.Perm (Fin n)) = z := by
      ext i μ
      change z (π (π⁻¹ i)) μ = z i μ
      simp
    rwa [h_eq] at h_inv
  · exact permutedExtendedTube_perm_invariant n π

private lemma isHolomorphicExtensionDomain_perm_preimage {n : ℕ} {U : Set (Fin n → Fin 4 → ℂ)}
    (h : IsHolomorphicExtensionDomain (permutedExtendedTube n) (permutedExtendedTube n ∪ U))
    (π : Equiv.Perm (Fin n)) :
    IsHolomorphicExtensionDomain (permutedExtendedTube n)
      (permutedExtendedTube n ∪ { z | (z ∘ π) ∈ U }) := by
  let L : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) := permCoordCLM π
  let Linv : (Fin n → Fin 4 → ℂ) →L[ℂ] (Fin n → Fin 4 → ℂ) := permCoordCLM π.symm
  let Ω₀ : Set (Fin n → Fin 4 → ℂ) := permutedExtendedTube n ∪ U
  let Ωπ : Set (Fin n → Fin 4 → ℂ) := permutedExtendedTube n ∪ { z | (z ∘ π) ∈ U }
  have h_pre : Ωπ = L ⁻¹' Ω₀ := by
    ext z
    simp only [Set.mem_preimage, Ωπ, Ω₀, Set.mem_union, Set.mem_ofPred_eq, L, permCoordCLM_apply]
    exact (permutedExtendedTube_perm_iff π z).symm.or Iff.rfl
  have h_img : Ωπ = Linv '' Ω₀ := by
    ext z
    constructor
    · intro hz
      refine ⟨L z, ?_, ?_⟩
      · rwa [h_pre] at hz
      · ext i μ
        change z (π (π.symm i)) μ = z i μ
        simp
    · rintro ⟨w, hw, rfl⟩
      rw [h_pre]
      have h_id : L (Linv w) = w := by
        ext i μ
        change w (π.symm (π i)) μ = w i μ
        simp
      rwa [Set.mem_preimage, h_id]
  have hΩπ_open : IsOpen Ωπ := by
    rw [h_pre]
    exact h.1.preimage L.continuous
  have hΩπ_conn : IsConnected Ωπ := by
    rw [h_img]
    exact h.2.1.image Linv Linv.continuous.continuousOn
  refine ⟨hΩπ_open, hΩπ_conn, Set.subset_union_left, fun f hf => ?_⟩
  let g : (Fin n → Fin 4 → ℂ) → ℂ := f ∘ Linv
  have hg_diff : DifferentiableOn ℂ g (permutedExtendedTube n) := by
    refine hf.comp Linv.differentiable.differentiableOn fun z hz => ?_
    exact permutedExtendedTube_perm_invariant n π.symm hz
  obtain ⟨G, hG_diff, hG_eq⟩ := h.2.2.2 g hg_diff
  let F : (Fin n → Fin 4 → ℂ) → ℂ := G ∘ L
  have hF_diff : DifferentiableOn ℂ F Ωπ := by
    refine hG_diff.comp L.differentiable.differentiableOn fun z hz => ?_
    rwa [h_pre] at hz
  have hF_eq : Set.EqOn F f (permutedExtendedTube n) := by
    intro z hz
    dsimp [F, Function.comp, L]
    rw [hG_eq ((permutedExtendedTube_perm_iff π z).mpr hz)]
    dsimp [g, Function.comp, Linv, permCoordCLM]
    have h_id : (fun i => z (π (π.symm i))) = z := by
      ext i μ
      simp
    change f (fun i => z (π (π.symm i))) = f z
    rw [h_id]
  exact ⟨F, hF_diff, hF_eq⟩

private lemma exists_ball_spine_subdivOrderChamber {n : ℕ} (hn : 3 ≤ n) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) :
    ∃ r_ord > 0, ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∀ p ∈ Metric.ball (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)) r_ord,
        subdivEmbed n ε₀ (particleMixMap s p.1) p.2 ∈ subdivOrderChamber n := by
  let G : ℝ × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) → (Fin n → Fin 4 → ℂ) :=
    fun q => subdivEmbed n ε₀ (particleMixMap q.1 q.2.1) q.2.2
  have hG_cont : Continuous G := by
    have h_mix : Continuous (fun q : ℝ × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) =>
        particleMixMap q.1 q.2.1) :=
      continuous_particleMixMap_comp continuous_fst (continuous_fst.comp continuous_snd)
    exact continuous_subdivEmbed_of_continuous n ε₀ h_mix (continuous_snd.comp continuous_snd)
  exact exists_ball_compact_preimage
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 / 2)))
    ⟨0, ⟨le_rfl, by norm_num⟩⟩
    ((isOpen_subdivOrderChamber n).preimage hG_cont)
    (x₀ := (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)))
    (fun s _ => subdivEmbed_particleMixMap_mem_subdivOrderChamber hn hε₀ hε₁ s)

private lemma ordered_hartogs_collar_sym_extension {n : ℕ} {ε₀ : ℝ}
    {W B₀ : Set (Fin n → Fin 4 → ℂ)} {zStar : Fin n → Fin 4 → ℂ}
    (hW_open : IsOpen W) (hW_conn : IsConnected W)
    (h_inter_pre : IsPreconnected (W ∩ permutedExtendedTube n))
    (hB₀_open : IsOpen B₀) (hB₀_ne : B₀.Nonempty)
    (hB₀_sub : B₀ ⊆ W ∩ permutedExtendedTube n)
    (h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      hartogsDiscMapN n ε₀ z u ∈ permutedExtendedTube n)
    (h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      hartogsDiscMapN n ε₀ z u ∈ permutedExtendedTube n)
    (hW_ord : W ⊆ subdivOrderChamber n)
    (hzStar_W : zStar ∈ W)
    (hzStar_not_cl : zStar ∉ closure (permutedExtendedTube n)) :
    ∃ Ω : Set (Fin n → Fin 4 → ℂ),
      Ω ⊆ pairwiseCutDomain n ∧
        IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω ∧
        IsAnalyticExtensionDomain (permutedExtendedTube n) Ω ∧
        (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
        (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
        (∀ π : Equiv.Perm (Fin n),
          (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube n)) ∧
        Function.Injective (fun π : Equiv.Perm (Fin n) => zStar ∘ π.symm) := by
  let W_tr : Set (Fin n → Fin 4 → ℂ) := ⋃ c : Fin 4 → ℂ, addConstCfg n c '' W
  have h_img_eq : ∀ c : Fin 4 → ℂ, addConstCfg n c '' W = (addConstCfg n (-c)) ⁻¹' W := by
    intro c
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h_id : addConstCfg n (-c) (addConstCfg n c w) = w := by
        ext i μ; simp [addConstCfg]
      rwa [Set.mem_preimage, h_id]
    · intro hy
      refine ⟨addConstCfg n (-c) y, hy, ?_⟩
      ext i μ; simp [addConstCfg]
  have hW_tr_open : IsOpen W_tr := by
    refine isOpen_iUnion fun c => ?_
    rw [h_img_eq c]
    exact hW_open.preimage (continuous_addConstCfg n (-c))
  have hW_tr_img : W_tr =
      (fun p : (Fin n → Fin 4 → ℂ) × (Fin 4 → ℂ) => addConstCfg n p.2 p.1) '' (W ×ˢ Set.univ) := by
    ext y
    constructor
    · intro hy
      rcases Set.mem_iUnion.mp hy with ⟨c, w, hw, rfl⟩
      exact ⟨(w, c), ⟨hw, trivial⟩, rfl⟩
    · rintro ⟨⟨w, c⟩, ⟨hw, _⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨c, w, hw, rfl⟩
  have hW_tr_conn : IsConnected W_tr := by
    rw [hW_tr_img]
    exact (hW_conn.prod isConnected_univ).image _ (continuous_uncurry_addConstCfg n).continuousOn
  have h_inter_tr_img : W_tr ∩ permutedExtendedTube n =
      (fun p : (Fin n → Fin 4 → ℂ) × (Fin 4 → ℂ) => addConstCfg n p.2 p.1) ''
        ((W ∩ permutedExtendedTube n) ×ˢ Set.univ) := by
    ext y
    constructor
    · rintro ⟨hy_tr, hy_perm⟩
      rcases Set.mem_iUnion.mp hy_tr with ⟨c, w, hwW, rfl⟩
      have hw_perm : w ∈ permutedExtendedTube n := by
        have h_add := permutedExtendedTube_add_const n (-c) hy_perm
        have h_eq : (fun i => addConstCfg n c w i + (-c)) = w := by
          ext i μ; simp [addConstCfg]
        rwa [h_eq] at h_add
      exact ⟨(w, c), ⟨⟨hwW, hw_perm⟩, trivial⟩, rfl⟩
    · rintro ⟨⟨w, c⟩, ⟨⟨hwW, hw_perm⟩, _⟩, rfl⟩
      exact ⟨Set.mem_iUnion.mpr ⟨c, w, hwW, rfl⟩, permutedExtendedTube_add_const n c hw_perm⟩
  have h_inter_tr_pre : IsPreconnected (W_tr ∩ permutedExtendedTube n) := by
    rw [h_inter_tr_img]
    exact (h_inter_pre.prod isConnected_univ.isPreconnected).image _
      (continuous_uncurry_addConstCfg n).continuousOn
  have hW_sub_W_tr : W ⊆ W_tr := fun w hw => by
    refine Set.mem_iUnion.mpr ⟨0, w, hw, ?_⟩
    ext i μ; simp [addConstCfg]
  have hB₀_sub_tr : B₀ ⊆ W_tr ∩ permutedExtendedTube n := fun z hz =>
    ⟨hW_sub_W_tr (hB₀_sub hz).1, (hB₀_sub hz).2⟩
  have hγ0 : ∀ z ∈ B₀, hartogsDiscMapN n ε₀ z 0 = z := fun z _ => hartogsDiscMapN_zero n ε₀ z
  have h_sphere_tr : ∀ z ∈ W_tr, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      hartogsDiscMapN n ε₀ z u ∈ permutedExtendedTube n := by
    intro z hz u hu
    rcases Set.mem_iUnion.mp hz with ⟨c, w, hwW, rfl⟩
    rw [hartogsDiscMapN_addConstCfg]
    exact permutedExtendedTube_add_const n c (h_sphere w hwW u hu)
  have h_base_hol :
      IsHolomorphicExtensionDomain (permutedExtendedTube n) (permutedExtendedTube n ∪ W_tr) :=
    isHolomorphicExtensionDomain_union_of_hartogsDisc (isOpen_permutedExtendedTube n)
      (isConnected_permutedExtendedTube n) hW_tr_open hW_tr_conn h_inter_tr_pre hB₀_open hB₀_ne
      hB₀_sub_tr (contDiff_uncurry_hartogsDiscMapN n ε₀) hγ0 h_sphere_tr h_closed
  have hW_tr_ord : W_tr ⊆ subdivOrderChamber n := by
    intro _ hz
    rcases Set.mem_iUnion.mp hz with ⟨c, w, hwW, rfl⟩
    exact subdivOrderChamber_add_const n c (hW_ord hwW)
  let W_perm : Equiv.Perm (Fin n) → Set (Fin n → Fin 4 → ℂ) := fun π => { z | (z ∘ π) ∈ W_tr }
  let Ω : Set (Fin n → Fin 4 → ℂ) := permutedExtendedTube n ∪ ⋃ π : Equiv.Perm (Fin n), W_perm π
  have hW_perm_open : ∀ π : Equiv.Perm (Fin n), IsOpen (W_perm π) := fun π =>
    hW_tr_open.preimage (permCoordCLM π).continuous
  have hW_perm_sub_ord : ∀ π : Equiv.Perm (Fin n),
      W_perm π ⊆ { z : Fin n → Fin 4 → ℂ | (z ∘ π) ∈ subdivOrderChamber n } :=
    fun _ _ hz => hW_tr_ord hz
  have hW_perm_disj : Pairwise fun π₁ π₂ : Equiv.Perm (Fin n) => Disjoint (W_perm π₁) (W_perm π₂) :=
    fun π₁ π₂ hne =>
      (disjoint_perm_subdivOrderChamber n hne).mono (hW_perm_sub_ord π₁) (hW_perm_sub_ord π₂)
  have h_hol : IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω :=
    isHolomorphicExtensionDomain_union_iUnion_of_pairwise_disjoint (isOpen_permutedExtendedTube n)
      (isConnected_permutedExtendedTube n) hW_perm_open hW_perm_disj
      (fun π => isHolomorphicExtensionDomain_perm_preimage h_base_hol π)
  have h_an : IsAnalyticExtensionDomain (permutedExtendedTube n) Ω :=
    (isAnalyticExtensionDomain_iff_isHolomorphicExtensionDomain (isOpen_permutedExtendedTube n)).mpr
      h_hol
  have hΩ_cut : Ω ⊆ pairwiseCutDomain n :=
    holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain n h_hol
  have hΩ_perm : ∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω := by
    intro π z hz
    rcases hz with hz_perm | hzW
    · exact Or.inl (permutedExtendedTube_perm_invariant n π hz_perm)
    · rcases Set.mem_iUnion.mp hzW with ⟨σ, hzσ⟩
      refine Or.inr (Set.mem_iUnion.mpr ⟨π⁻¹ * σ, ?_⟩)
      change ((z ∘ π) ∘ (π⁻¹ * σ)) ∈ W_tr
      have h_eq : ((z ∘ π) ∘ (π⁻¹ * σ)) = z ∘ σ := by
        ext i μ
        change z (π ((π⁻¹ * σ) i)) μ = z (σ i) μ
        simp
      rwa [h_eq]
  have hW_tr_add : ∀ (c : Fin 4 → ℂ), ∀ y ∈ W_tr, addConstCfg n c y ∈ W_tr := by
    intro c y hy
    rcases Set.mem_iUnion.mp hy with ⟨c₀, w, hwW, rfl⟩
    refine Set.mem_iUnion.mpr ⟨c + c₀, w, hwW, ?_⟩
    ext i μ
    simp only [addConstCfg, Pi.add_apply]
    ring
  have hΩ_add : ∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω := by
    intro c z hz
    rcases hz with hz_perm | hzW
    · exact Or.inl (permutedExtendedTube_add_const n c hz_perm)
    · rcases Set.mem_iUnion.mp hzW with ⟨σ, hzσ⟩
      refine Or.inr (Set.mem_iUnion.mpr ⟨σ, ?_⟩)
      change (fun i => z (σ i) + c) ∈ W_tr
      exact hW_tr_add c (z ∘ σ) hzσ
  have hzStar_mem : ∀ π : Equiv.Perm (Fin n),
      (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube n) := by
    intro π
    refine ⟨Or.inr (Set.mem_iUnion.mpr ⟨π, ?_⟩), fun hcl => ?_⟩
    · change ((zStar ∘ π.symm) ∘ π) ∈ W_tr
      have h_eq : (zStar ∘ π.symm) ∘ π = zStar := by
        ext i μ
        change zStar (π.symm (π i)) μ = zStar i μ
        simp
      rw [h_eq]
      exact hW_sub_W_tr hzStar_W
    · have hcl' := closure_permutedExtendedTube_comp_injective π.injective hcl
      have h_eq : (zStar ∘ π.symm) ∘ π = zStar := by
        ext i μ
        change zStar (π.symm (π i)) μ = zStar i μ
        simp
      rw [h_eq] at hcl'
      exact hzStar_not_cl hcl'
  have hzStar_inj : Function.Injective (fun π : Equiv.Perm (Fin n) => zStar ∘ π.symm) := by
    intro π₁ π₂ h_eq
    dsimp only at h_eq
    have hz1 : ((zStar ∘ π₁.symm) ∘ π₁) ∈ subdivOrderChamber n := by
      have h_id : (zStar ∘ π₁.symm) ∘ π₁ = zStar := by
        ext i μ; change zStar (π₁.symm (π₁ i)) μ = zStar i μ; simp
      rw [h_id]
      exact hW_ord hzStar_W
    have hz2 : ((zStar ∘ π₁.symm) ∘ π₂) ∈ subdivOrderChamber n := by
      rw [h_eq]
      have h_id : (zStar ∘ π₂.symm) ∘ π₂ = zStar := by
        ext i μ; change zStar (π₂.symm (π₂ i)) μ = zStar i μ; simp
      rw [h_id]
      exact hW_ord hzStar_W
    exact eq_of_mem_subdivOrderChamber_perm hz1 hz2
  exact ⟨Ω, hΩ_cut, h_hol, h_an, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj⟩

theorem exists_sym_proper_holomorphicExtension_permutedExtendedTube_of_ge_three {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ (Ω : Set (Fin n → Fin 4 → ℂ)) (zStar : Fin n → Fin 4 → ℂ),
      Ω ⊆ pairwiseCutDomain n ∧
        IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω ∧
        IsAnalyticExtensionDomain (permutedExtendedTube n) Ω ∧
        (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
        (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
        (∀ π : Equiv.Perm (Fin n),
          (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube n)) ∧
        Function.Injective (fun π : Equiv.Perm (Fin n) => zStar ∘ π.symm) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, ⟨r_sph, hr_sph, h_sph⟩, ⟨r_cb, hr_cb, h_cb⟩⟩ :=
    exists_eps_hartogs_sphere_and_closedBall hn
  let G_obs : ℝ × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) → (Fin n → Fin 4 → ℂ) :=
    fun p => subdivEmbed n ε₀ (particleMixMap p.1 p.2.1) p.2.2
  have hG_obs_cont : Continuous G_obs := by
    have h_mix : Continuous (fun p : ℝ × ((Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ)) =>
        particleMixMap p.1 p.2.1) :=
      continuous_particleMixMap_comp continuous_fst (continuous_fst.comp continuous_snd)
    exact continuous_subdivEmbed_of_continuous n ε₀ h_mix (continuous_snd.comp continuous_snd)
  obtain ⟨r_obs, hr_obs, h_obs⟩ := exists_ball_compact_preimage
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 / 2)))
    ⟨0, ⟨le_rfl, by norm_num⟩⟩
    ((isOpen_subdivObstructedOpenSet n hn).preimage hG_obs_cont)
    (x₀ := (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)))
    (fun s hs => subdivEmbed_spine_mem_subdivObstructedOpenSet hn hε₀_pos hε₀_lt1 hs)
  obtain ⟨r_ord, hr_ord, h_ord⟩ := exists_ball_spine_subdivOrderChamber hn hε₀_pos hε₀_lt1
  let r : ℝ := min r_ord (min r_sph (min r_cb r_obs))
  have hr_pos : 0 < r := lt_min hr_ord (lt_min hr_sph (lt_min hr_cb hr_obs))
  let B : Set (Fin 3 → Fin 4 → ℂ) := Metric.ball zStar3 r
  let Dδ : Set (Fin (n - 3) → Fin 4 → ℂ) := Metric.ball 0 r
  let H := subdivHomeo n hn ε₀
  let W : Set (Fin n → Fin 4 → ℂ) := H '' (particleMixTube B (1 / 2) ×ˢ Dδ)
  let B₀ : Set (Fin n → Fin 4 → ℂ) := H '' ((particleMixMap (1 / 2) '' B) ×ˢ Dδ)
  let zStar : Fin n → Fin 4 → ℂ := subdivEmbed n ε₀ zStar3 0
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conn : IsConnected B :=
    (convex_ball zStar3 r).isConnected (Metric.nonempty_ball.mpr hr_pos)
  have hDδ_open : IsOpen Dδ := Metric.isOpen_ball
  have hDδ_conn : IsConnected Dδ :=
    (convex_ball (0 : Fin (n - 3) → Fin 4 → ℂ) r).isConnected (Metric.nonempty_ball.mpr hr_pos)
  have hMix_open : IsOpen (particleMixTube B (1 / 2)) :=
    isOpen_particleMixTube hB_open (by norm_num)
  have hMix_conn : IsConnected (particleMixTube B (1 / 2)) :=
    isConnected_particleMixTube hB_conn (by norm_num)
  have hW_open : IsOpen W := H.isOpenMap _ (hMix_open.prod hDδ_open)
  have hW_conn : IsConnected W := (hMix_conn.prod hDδ_conn).image H H.continuous.continuousOn
  have hBhalf_open : IsOpen (particleMixMap (1 / 2) '' B) :=
    isOpenMap_particleMixMap (by norm_num : (1 / 2 : ℝ) ≠ 1) B hB_open
  have hBhalf_ne : (particleMixMap (1 / 2) '' B).Nonempty :=
    ⟨particleMixMap (1 / 2) zStar3, zStar3, Metric.mem_ball_self hr_pos, rfl⟩
  have hB₀_open : IsOpen B₀ := H.isOpenMap _ (hBhalf_open.prod hDδ_open)
  have hB₀_ne : B₀.Nonempty := (hBhalf_ne.prod ⟨0, Metric.mem_ball_self hr_pos⟩).image H
  have hB_ord : B ⊆ Metric.ball zStar3 r_ord := Metric.ball_subset_ball (min_le_left _ _)
  have hD_ord : Dδ ⊆ Metric.ball 0 r_ord := Metric.ball_subset_ball (min_le_left _ _)
  have hB_sph : B ⊆ Metric.ball zStar3 r_sph :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hD_sph : Dδ ⊆ Metric.ball 0 r_sph :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  have hB_cb : B ⊆ Metric.ball zStar3 r_cb :=
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hD_cb : Dδ ⊆ Metric.ball 0 r_cb :=
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hB_obs : B ⊆ Metric.ball zStar3 r_obs :=
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hD_obs : Dδ ⊆ Metric.ball 0 r_obs :=
    Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hB₀_sub_et : B₀ ⊆ extended_tube_n n := by
    rintro _ ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩
    dsimp [H, subdivHomeo]
    have h_et := h_cb b (hB_cb hb) δ (hD_cb hδ) 0 (Metric.mem_closedBall_self zero_le_one)
    simpa only [hartogsDiscMapN_zero] using h_et
  have h_half_mem3 : particleMixMap (1 / 2) '' B ⊆ extended_tube_n 3 := by
    rintro _ ⟨b, hb, rfl⟩
    have hz_et : subdivEmbed n ε₀ (particleMixMap (1 / 2) b) 0 ∈ extended_tube_n n :=
      hB₀_sub_et ⟨(particleMixMap (1 / 2) b, 0),
        ⟨⟨b, hb, rfl⟩, Metric.mem_ball_self hr_pos⟩, rfl⟩
    have h_comp := extended_tube_comp_strictMono (subdivAnchorIdx_strictMono n hn) hz_et
    rwa [subdivEmbed_anchorIdx hn ε₀ (particleMixMap (1 / 2) b) 0] at h_comp
  have hW_sub_obs : W ⊆ subdivObstructedOpenSet n hn := by
    rintro _ ⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩
    rcases Set.mem_iUnion.mp ha_mix with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)) r_obs := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (hB_obs hb) (hD_obs hδ)
    exact h_obs s hs_Icc (b, δ) h_pair
  have hW_ord : W ⊆ subdivOrderChamber n := by
    rintro _ ⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩
    rcases Set.mem_iUnion.mp ha_mix with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin (n - 3) → Fin 4 → ℂ)) r_ord := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (hB_ord hb) (hD_ord hδ)
    exact h_ord s hs_Icc (b, δ) h_pair
  have h_inter_eq : W ∩ permutedExtendedTube n = W ∩ extended_tube_n n := by
    ext z
    constructor
    · rintro ⟨hzW, hz_perm⟩
      exact ⟨hzW, mem_extended_tube_of_mem_subdivObstructedOpenSet hn (hW_sub_obs hzW) hz_perm⟩
    · rintro ⟨hzW, hz_et⟩
      exact ⟨hzW, extended_tube_subset_permutedExtendedTube n hz_et⟩
  have h_inter_pre : IsPreconnected (W ∩ permutedExtendedTube n) := by
    rw [h_inter_eq]
    have hW_eq : W = (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin (n - 3) → Fin 4 → ℂ) =>
        subdivEmbed n ε₀ p.1 p.2) '' (particleMixTube B (1 / 2) ×ˢ Metric.ball 0 r) := rfl
    rw [hW_eq]
    exact isPreconnected_subdiv_inter_extendedTube hn hε₀_pos hε₀_lt1 hB_conn.isPreconnected
      h_half_mem3 hr_pos
  have hB₀_sub : B₀ ⊆ W ∩ permutedExtendedTube n := by
    refine Set.subset_inter ?_ (fun z hz => extended_tube_subset_permutedExtendedTube n
      (hB₀_sub_et hz))
    rintro _ ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩
    refine ⟨(particleMixMap (1 / 2) b, δ), ⟨?_, hδ⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨1 / 2, Set.mem_iUnion.mpr ⟨⟨by norm_num, le_rfl⟩, b, hb, rfl⟩⟩
  have h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      hartogsDiscMapN n ε₀ z u ∈ permutedExtendedTube n := by
    rintro _ ⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩ u hu
    rcases Set.mem_iUnion.mp ha_mix with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    dsimp [H, subdivHomeo]
    exact h_sph s hs_Icc b (hB_sph hb) δ (hD_sph hδ) u hu
  have h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      hartogsDiscMapN n ε₀ z u ∈ permutedExtendedTube n := by
    rintro _ ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩ u hu
    dsimp [H, subdivHomeo]
    exact extended_tube_subset_permutedExtendedTube n (h_cb b (hB_cb hb) δ (hD_cb hδ) u hu)
  have hzStar_W : zStar ∈ W :=
    ⟨(zStar3, 0), ⟨subset_particleMixTube_self B (by norm_num) (Metric.mem_ball_self hr_pos),
      Metric.mem_ball_self hr_pos⟩, rfl⟩
  have hzStar_not_cl : zStar ∉ closure (permutedExtendedTube n) := by
    intro hcl
    have hcl3 := closure_permutedExtendedTube_comp_injective (subdivAnchorIdx_injective n hn) hcl
    rw [subdivEmbed_anchorIdx hn ε₀ zStar3 0] at hcl3
    exact zStar3_not_mem_closure_permutedExtendedTube hcl3
  obtain ⟨Ω, hΩ_cut, h_hol, h_an, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj⟩ :=
    ordered_hartogs_collar_sym_extension hW_open hW_conn h_inter_pre hB₀_open hB₀_ne hB₀_sub
      h_sphere h_closed hW_ord hzStar_W hzStar_not_cl
  exact ⟨Ω, zStar, hΩ_cut, h_hol, h_an, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj⟩

private lemma fourPoint_witness_card {zStar : Fin 4 → Fin 4 → ℂ}
    (hinj : Function.Injective (fun π : Equiv.Perm (Fin 4) => zStar ∘ π.symm)) :
    Nat.card (Set.range (fun π : Equiv.Perm (Fin 4) => zStar ∘ π.symm)) = 24 := by
  rw [Nat.card_congr (Equiv.ofInjective _ hinj).symm, Nat.card_eq_fintype_card]
  decide

theorem exists_sym_proper_holomorphicExtension_permutedExtendedTube_four :
    ∃ (Ω : Set (Fin 4 → Fin 4 → ℂ)) (zStar : Fin 4 → Fin 4 → ℂ),
      Ω ⊆ pairwiseCutDomain 4 ∧
        IsHolomorphicExtensionDomain (permutedExtendedTube 4) Ω ∧
        IsAnalyticExtensionDomain (permutedExtendedTube 4) Ω ∧
        (∀ (π : Equiv.Perm (Fin 4)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
        (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
        (∀ π : Equiv.Perm (Fin 4),
          (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube 4)) ∧
        Function.Injective (fun π : Equiv.Perm (Fin 4) => zStar ∘ π.symm) ∧
        Nat.card (Set.range (fun π : Equiv.Perm (Fin 4) => zStar ∘ π.symm)) = 24 := by
  obtain ⟨Ω, zStar, hΩ_cut, h_hol, h_an, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj⟩ :=
    exists_sym_proper_holomorphicExtension_permutedExtendedTube_of_ge_three (by decide : 3 ≤ 4)
  exact ⟨Ω, zStar, hΩ_cut, h_hol, h_an, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj,
    fourPoint_witness_card hzStar_inj⟩

lemma forward_tube_add_const {n : ℕ} (c : Fin 4 → ℂ) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n n) :
    (fun i => z i + c) ∈ forward_tube_n n := by
  intro i hi
  have hsub : (fun k => -(((z i + c) - (z ⟨i.val + 1, hi⟩ + c)) k).im) =
      (fun k => -((z i - z ⟨i.val + 1, hi⟩) k).im) := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Complex.sub_im, Complex.add_im]
    ring
  change (fun k => -(((z i + c) - (z ⟨i.val + 1, hi⟩ + c)) k).im) ∈ forward_light_cone
  rw [hsub]
  exact hz i hi

theorem wightmanPermutedTubeExt_crossing_extension_of_ge_three {ι : Type*} [Fintype ι]
    [DecidableEq ι] (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ}
    (hη : η = 1 ∨ η = -1) (E : TubeExtension W) (h_cov : TubeCovariant R E)
    {n : ℕ} (hn : 3 ≤ n) (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E)) :
    ∃ (Ω : Set (Fin n → Fin 4 → ℂ)) (zStar : Fin n → Fin 4 → ℂ)
      (F : (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ permutedExtendedTube n ⊆ Ω ∧
        Ω ⊆ pairwiseCutDomain n ∧
        (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
        (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
        (∀ π : Equiv.Perm (Fin n),
          (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube n)) ∧
        Function.Injective (fun π : Equiv.Perm (Fin n) => zStar ∘ π.symm) ∧
        (∀ α : Fin n → ι,
          AnalyticOnNhd ℂ (F α) Ω ∧
            Set.EqOn (F α) (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) ∧
            (∀ z ∈ forward_tube_n n, F α z = E.H n α z) ∧
            ∀ G : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ G Ω →
              Set.EqOn G (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) →
              Set.EqOn G (F α) Ω) ∧
        (∀ (π : Equiv.Perm (Fin n)) (α : Fin n → ι), ∀ z ∈ Ω,
          F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z) ∧
        (∀ (α : Fin n → ι) (c : Fin 4 → ℂ),
          (∀ z ∈ forward_tube_n n, E.H n α (fun i => z i + c) = E.H n α z) →
          ∀ z ∈ Ω, F α (fun i => z i + c) = F α z) := by
  classical
  obtain ⟨Ω, zStar, hΩ_cut, h_hol, h_an, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj⟩ :=
    exists_sym_proper_holomorphicExtension_permutedExtendedTube_of_ge_three hn
  have h_ex : ∀ α : Fin n → ι, ∃ Fα : (Fin n → Fin 4 → ℂ) → ℂ,
      AnalyticOnNhd ℂ Fα Ω ∧
        Set.EqOn Fα (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) :=
    fun α => h_an.2.2.2 (wightmanPermutedTubeExt R W η E n α)
      (analyticOnNhd_wightmanPermutedTubeExt R W hη E h_cov hperm α)
  let F : (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ := fun α => Classical.choose (h_ex α)
  have hF_an : ∀ α, AnalyticOnNhd ℂ (F α) Ω := fun α => (Classical.choose_spec (h_ex α)).1
  have hF_eq : ∀ α, Set.EqOn (F α) (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) :=
    fun α => (Classical.choose_spec (h_ex α)).2
  refine ⟨Ω, zStar, F, h_hol.1, h_hol.2.1, h_hol.2.2.1, hΩ_cut, hΩ_perm, hΩ_add, hzStar_mem,
    hzStar_inj, fun α => ⟨hF_an α, hF_eq α, ?_, ?_⟩, ?_, ?_⟩
  · intro z hz
    rw [hF_eq α (forward_tube_subset_permutedExtendedTube n hz)]
    exact wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hz
  · intro G hG_diff hG_eq
    exact holomorphicExtension_unique h_hol.1 h_hol.2.1.isPreconnected
      (isOpen_permutedExtendedTube n)
      (isConnected_permutedExtendedTube n).nonempty h_hol.2.2.1 hG_diff (hF_an α).differentiableOn
      hG_eq (hF_eq α)
  · intro π α z hz
    let L : (Fin n → Fin 4 → ℂ) → ℂ := fun w => F (α ∘ π) (permCoordCLM π w)
    let R_fn : (Fin n → Fin 4 → ℂ) → ℂ := fun w => η ^ permInversions π * F α w
    have hL_diff : DifferentiableOn ℂ L Ω :=
      (hF_an (α ∘ π)).differentiableOn.comp (permCoordCLM π).differentiable.differentiableOn
        fun w hw => hΩ_perm π w hw
    have hR_diff : DifferentiableOn ℂ R_fn Ω :=
      (differentiableOn_const _).mul (hF_an α).differentiableOn
    have h_eq_perm : Set.EqOn L R_fn (permutedExtendedTube n) := by
      intro w hw
      have hwπ : (w ∘ π) ∈ permutedExtendedTube n := permutedExtendedTube_perm_invariant n π hw
      dsimp [L, R_fn]
      rw [hF_eq (α ∘ π) hwπ, hF_eq α hw]
      exact wightmanPermutedTubeExt_perm R W hη E hperm π α hw
    have h_eq_Ω : Set.EqOn L R_fn Ω :=
      differentiableOn_eqOn_of_isPreconnected h_hol.1 h_hol.2.1.isPreconnected hL_diff hR_diff
        (isOpen_permutedExtendedTube n) h_hol.2.2.1 (isConnected_permutedExtendedTube n).nonempty
        h_eq_perm
    exact h_eq_Ω hz
  · intro α c h_tr z hz
    let L : (Fin n → Fin 4 → ℂ) → ℂ := fun w => F α (addConstCfg n c w)
    have hL_diff : DifferentiableOn ℂ L Ω :=
      (hF_an α).differentiableOn.comp (differentiable_addConstCfg n c).differentiableOn
        fun w hw => hΩ_add c w hw
    have h_fwd_sub : forward_tube_n n ⊆ Ω :=
      (forward_tube_subset_permutedExtendedTube n).trans h_hol.2.2.1
    have h_eq_fwd : Set.EqOn L (F α) (forward_tube_n n) := by
      intro w hw
      have hw_add : (fun i => w i + c) ∈ forward_tube_n n := forward_tube_add_const c hw
      dsimp [L]
      change F α (fun i => w i + c) = F α w
      rw [hF_eq α (forward_tube_subset_permutedExtendedTube n hw_add),
        wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hw_add,
        h_tr w hw,
        ← wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hw,
        ← hF_eq α (forward_tube_subset_permutedExtendedTube n hw)]
    have h_eq_Ω : Set.EqOn L (F α) Ω :=
      differentiableOn_eqOn_of_isPreconnected h_hol.1 h_hol.2.1.isPreconnected hL_diff
        (hF_an α).differentiableOn (forward_tube_n_isOpen n) h_fwd_sub (forward_tube_n_nonempty n)
        h_eq_fwd
    exact h_eq_Ω hz

theorem wightmanPermutedTubeExt_four_crossing_extension {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E)
    (hperm : ExtendedTubePermLocalityAt 4 η (spinor_H_ext R W E)) :
    ∃ (Ω : Set (Fin 4 → Fin 4 → ℂ)) (zStar : Fin 4 → Fin 4 → ℂ)
      (F : (Fin 4 → ι) → (Fin 4 → Fin 4 → ℂ) → ℂ),
      IsOpen Ω ∧ IsConnected Ω ∧ permutedExtendedTube 4 ⊆ Ω ∧
        Ω ⊆ pairwiseCutDomain 4 ∧
        (∀ (π : Equiv.Perm (Fin 4)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
        (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
        (∀ π : Equiv.Perm (Fin 4),
          (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube 4)) ∧
        Function.Injective (fun π : Equiv.Perm (Fin 4) => zStar ∘ π.symm) ∧
        Nat.card (Set.range (fun π : Equiv.Perm (Fin 4) => zStar ∘ π.symm)) = 24 ∧
        (∀ α : Fin 4 → ι,
          AnalyticOnNhd ℂ (F α) Ω ∧
            Set.EqOn (F α) (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4) ∧
            (∀ z ∈ forward_tube_n 4, F α z = E.H 4 α z) ∧
            ∀ G : (Fin 4 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ G Ω →
              Set.EqOn G (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4) →
              Set.EqOn G (F α) Ω) ∧
        (∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → ι), ∀ z ∈ Ω,
          F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z) ∧
        (∀ (α : Fin 4 → ι) (c : Fin 4 → ℂ),
          (∀ z ∈ forward_tube_n 4, E.H 4 α (fun i => z i + c) = E.H 4 α z) →
          ∀ z ∈ Ω, F α (fun i => z i + c) = F α z) ∧
        AnalyticOnNhd ℂ conformalCrossRatioU Ω ∧
        AnalyticOnNhd ℂ conformalCrossRatioV Ω ∧
        (∀ z ∈ Ω, conformalCrossRatioU z ≠ 0 ∧ conformalCrossRatioV z ≠ 0) ∧
        (∀ z : Fin 4 → Fin 4 → ℂ,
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
              conformalCrossRatioV z)) ∧
        (∀ z : Fin 4 → Fin 4 → ℂ,
          conformalCrossRatioU (z ∘ Equiv.swap 1 3) = conformalCrossRatioV z ∧
            conformalCrossRatioV (z ∘ Equiv.swap 1 3) = conformalCrossRatioU z) ∧
        (∀ z ∈ Ω,
          (conformalCrossRatioU (z ∘ Equiv.swap 0 1) =
              conformalCrossRatioU z / conformalCrossRatioV z ∧
            conformalCrossRatioV (z ∘ Equiv.swap 0 1) = (conformalCrossRatioV z)⁻¹) ∧
          (conformalCrossRatioU (z ∘ Equiv.swap 1 2) = (conformalCrossRatioU z)⁻¹ ∧
            conformalCrossRatioV (z ∘ Equiv.swap 1 2) =
              conformalCrossRatioV z / conformalCrossRatioU z)) := by
  obtain ⟨Ω, zStar, F, hΩ_open, hΩ_conn, h_sub, hΩ_cut, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj,
      hF_an, hF_perm, hF_tr⟩ :=
    wightmanPermutedTubeExt_crossing_extension_of_ge_three R W hη E h_cov (by decide : 3 ≤ 4) hperm
  refine ⟨Ω, zStar, F, hΩ_open, hΩ_conn, h_sub, hΩ_cut, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj,
    fourPoint_witness_card hzStar_inj, hF_an, hF_perm, hF_tr,
    analyticOnNhd_conformalCrossRatioU.mono hΩ_cut,
    analyticOnNhd_conformalCrossRatioV.mono hΩ_cut,
    fun z hz =>
      ⟨conformalCrossRatioU_ne_zero (hΩ_cut hz), conformalCrossRatioV_ne_zero (hΩ_cut hz)⟩,
    conformalCrossRatios_kleinFour_invariant, conformalCrossRatios_swap13,
    fun _ hz => ⟨conformalCrossRatios_swap01 (hΩ_cut hz), conformalCrossRatios_swap12 (hΩ_cut hz)⟩⟩

theorem freeKGCutExt_perm {m : ℝ} (hm : 0 < m) {n : ℕ} (π : Equiv.Perm (Fin n))
    (α : Fin n → Unit) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain n) :
    freeKGCutExt m hm n (α ∘ π) (z ∘ π) = freeKGCutExt m hm n α z := by
  have hkg_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (β : Fin 2 → Unit),
      massiveKGCoeff β ((lorentzOfSL2C A).mulVec q) =
        ∑ γ : Fin 2 → Unit, (∏ i : Fin 2, trivialRep.rep A (β i) (γ i)) * massiveKGCoeff γ q :=
    fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply]
  have hkg_pct : ∀ (q : Fin 4 → ℝ) (β : Fin 2 → Unit),
      massiveKGCoeff β q = (1 : ℂ) * ∑ γ : Fin 2 → Unit,
        (∏ i : Fin 2, trivialRep.σ (-1, 1) (β i) (γ i)) * massiveKGCoeff (γ ∘ Fin.rev) q :=
    fun _ _ => by simp [massiveKGCoeff, trivialRep]
  have h_eq := wickMassShellCutExt_perm trivialRep hm (Or.inl rfl) (massiveKGCoeff_data hm)
    hkg_cov hkg_pct π α hz
  rw [one_pow, one_mul] at h_eq
  exact h_eq

theorem freeDiracCutExt_perm {m : ℝ} (hm : 0 < m) {n : ℕ} (π : Equiv.Perm (Fin n))
    (α : Fin n → Fin 2 ⊕ Fin 2) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain n) :
    freeDiracCutExt m hm n (α ∘ π) (z ∘ π) =
      (-1 : ℂ) ^ permInversions π * freeDiracCutExt m hm n α z :=
  wickMassShellCutExt_perm diracRep hm (Or.inr rfl) (diracMassShellCoeff_data hm)
    (diracMassShellCoeff_lorentz m) (diracMassShellCoeff_pct m) π α hz

theorem freeKG_freeDirac_crossing_extension_of_ge_three {m : ℝ} (hm : 0 < m) {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ (Ω : Set (Fin n → Fin 4 → ℂ)) (zStar : Fin n → Fin 4 → ℂ),
      Ω ⊆ pairwiseCutDomain n ∧
        IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω ∧
        IsAnalyticExtensionDomain (permutedExtendedTube n) Ω ∧
        (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
        (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
        (∀ π : Equiv.Perm (Fin n),
          (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube n)) ∧
        Function.Injective (fun π : Equiv.Perm (Fin n) => zStar ∘ π.symm) ∧
        (∀ (α : Fin n → Unit),
          AnalyticOnNhd ℂ (freeKGCutExt m hm n α) Ω ∧
            (∀ z ∈ forward_tube_n n,
              freeKGCutExt m hm n α z = (freeKGTubeExtension m hm).H n α z) ∧
            (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω,
              freeKGCutExt m hm n (α ∘ π) (z ∘ π) = freeKGCutExt m hm n α z) ∧
            (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω,
              freeKGCutExt m hm n α (fun i => z i + c) = freeKGCutExt m hm n α z) ∧
            ∀ F : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F Ω →
              Set.EqOn F (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1
                (freeKGTubeExtension m hm) n α) (permutedExtendedTube n) →
              Set.EqOn F (freeKGCutExt m hm n α) Ω) ∧
        (∀ (β : Fin n → Fin 2 ⊕ Fin 2),
          AnalyticOnNhd ℂ (freeDiracCutExt m hm n β) Ω ∧
            (∀ z ∈ forward_tube_n n,
              freeDiracCutExt m hm n β z = (freeDiracTubeExtension m hm).H n β z) ∧
            (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω,
              freeDiracCutExt m hm n (β ∘ π) (z ∘ π) =
                (-1 : ℂ) ^ permInversions π * freeDiracCutExt m hm n β z) ∧
            (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω,
              freeDiracCutExt m hm n β (fun i => z i + c) = freeDiracCutExt m hm n β z) ∧
            ∀ F : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F Ω →
              Set.EqOn F (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
                (freeDiracTubeExtension m hm) n β) (permutedExtendedTube n) →
              Set.EqOn F (freeDiracCutExt m hm n β) Ω) := by
  obtain ⟨Ω, zStar, hΩ_cut, h_hol, h_an, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj⟩ :=
    exists_sym_proper_holomorphicExtension_permutedExtendedTube_of_ge_three hn
  have hsum := freeKG_freeDirac_holomorphyEnvelope_summary hm
  have hkg_perm : ExtendedTubePermLocalityAt n 1
      (spinor_H_ext trivialRep (freeKGW m hm) (freeKGTubeExtension m hm)) :=
    (extendedTubePermLocality_iff_forall 1 _).mp (freeKG_extendedTubePermLocality hm) n
  have hdir_perm : ExtendedTubePermLocalityAt n (-1)
      (spinor_H_ext diracRep (freeDiracW m hm) (freeDiracTubeExtension m hm)) :=
    (extendedTubePermLocality_iff_forall (-1) _).mp (freeDirac_extendedTubePermLocality hm) n
  have h_fwd_sub : forward_tube_n n ⊆ Ω :=
    (forward_tube_subset_permutedExtendedTube n).trans h_hol.2.2.1
  refine ⟨Ω, zStar, hΩ_cut, h_hol, h_an, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj, ?_, ?_⟩
  · intro α
    have hkg := hsum.2.2.1 n α
    have hkg_an : AnalyticOnNhd ℂ (freeKGCutExt m hm n α) Ω := hkg.1.mono hΩ_cut
    have hkg_fwd : ∀ z ∈ forward_tube_n n,
        freeKGCutExt m hm n α z = (freeKGTubeExtension m hm).H n α z := by
      intro z hz
      rw [hkg.2 (forward_tube_subset_permutedExtendedTube n hz)]
      exact wightmanPermutedTubeExt_eq_on_forward_tube trivialRep (freeKGW m hm) (Or.inl rfl)
        (freeKGTubeExtension m hm) (freeKGTubeCovariant hm) hkg_perm α hz
    refine ⟨hkg_an, hkg_fwd, fun π _ hz => freeKGCutExt_perm hm π α (hΩ_cut hz), fun c z hz => ?_,
      fun F hF_diff hF_eq => ?_⟩
    · let L : (Fin n → Fin 4 → ℂ) → ℂ := fun w => freeKGCutExt m hm n α (addConstCfg n c w)
      have hL_diff : DifferentiableOn ℂ L Ω :=
        hkg_an.differentiableOn.comp (differentiable_addConstCfg n c).differentiableOn
          fun w hw => hΩ_add c w hw
      have h_eq_fwd : Set.EqOn L (freeKGCutExt m hm n α) (forward_tube_n n) := by
        intro w hw
        have hw_add : (fun i => w i + c) ∈ forward_tube_n n := forward_tube_add_const c hw
        dsimp [L]
        change freeKGCutExt m hm n α (fun i => w i + c) = freeKGCutExt m hm n α w
        rw [hkg_fwd _ hw_add, freeKGTubeTranslationInvariant hm n α w c hw, hkg_fwd _ hw]
      exact differentiableOn_eqOn_of_isPreconnected h_hol.1 h_hol.2.1.isPreconnected hL_diff
        hkg_an.differentiableOn (forward_tube_n_isOpen n) h_fwd_sub (forward_tube_n_nonempty n)
        h_eq_fwd hz
    · exact holomorphicExtension_unique h_hol.1 h_hol.2.1.isPreconnected
        (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n).nonempty
        h_hol.2.2.1 hF_diff hkg_an.differentiableOn hF_eq hkg.2
  · intro β
    have hdir := hsum.2.2.2.1 n β
    have hdir_an : AnalyticOnNhd ℂ (freeDiracCutExt m hm n β) Ω := hdir.1.mono hΩ_cut
    have hdir_fwd : ∀ z ∈ forward_tube_n n,
        freeDiracCutExt m hm n β z = (freeDiracTubeExtension m hm).H n β z := by
      intro z hz
      rw [hdir.2 (forward_tube_subset_permutedExtendedTube n hz)]
      exact wightmanPermutedTubeExt_eq_on_forward_tube diracRep (freeDiracW m hm) (Or.inr rfl)
        (freeDiracTubeExtension m hm) (freeDiracTubeCovariant hm) hdir_perm β hz
    refine ⟨hdir_an, hdir_fwd, fun π _ hz => freeDiracCutExt_perm hm π β (hΩ_cut hz),
      fun c z hz => ?_, fun F hF_diff hF_eq => ?_⟩
    · let L : (Fin n → Fin 4 → ℂ) → ℂ := fun w => freeDiracCutExt m hm n β (addConstCfg n c w)
      have hL_diff : DifferentiableOn ℂ L Ω :=
        hdir_an.differentiableOn.comp (differentiable_addConstCfg n c).differentiableOn
          fun w hw => hΩ_add c w hw
      have h_eq_fwd : Set.EqOn L (freeDiracCutExt m hm n β) (forward_tube_n n) := by
        intro w hw
        have hw_add : (fun i => w i + c) ∈ forward_tube_n n := forward_tube_add_const c hw
        dsimp [L]
        change freeDiracCutExt m hm n β (fun i => w i + c) = freeDiracCutExt m hm n β w
        rw [hdir_fwd _ hw_add, freeDiracTubeTranslationInvariant hm n β w c hw, hdir_fwd _ hw]
      exact differentiableOn_eqOn_of_isPreconnected h_hol.1 h_hol.2.1.isPreconnected hL_diff
        hdir_an.differentiableOn (forward_tube_n_isOpen n) h_fwd_sub (forward_tube_n_nonempty n)
        h_eq_fwd hz
    · exact holomorphicExtension_unique h_hol.1 h_hol.2.1.isPreconnected
        (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n).nonempty
        h_hol.2.2.1 hF_diff hdir_an.differentiableOn hF_eq hdir.2

theorem freeKG_freeDirac_fourPoint_crossing_extension {m : ℝ} (hm : 0 < m) :
    ∃ (Ω : Set (Fin 4 → Fin 4 → ℂ)) (zStar : Fin 4 → Fin 4 → ℂ),
      Ω ⊆ pairwiseCutDomain 4 ∧
        IsHolomorphicExtensionDomain (permutedExtendedTube 4) Ω ∧
        IsAnalyticExtensionDomain (permutedExtendedTube 4) Ω ∧
        (∀ (π : Equiv.Perm (Fin 4)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
        (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
        (∀ π : Equiv.Perm (Fin 4),
          (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube 4)) ∧
        Function.Injective (fun π : Equiv.Perm (Fin 4) => zStar ∘ π.symm) ∧
        Nat.card (Set.range (fun π : Equiv.Perm (Fin 4) => zStar ∘ π.symm)) = 24 ∧
        AnalyticOnNhd ℂ conformalCrossRatioU Ω ∧
        AnalyticOnNhd ℂ conformalCrossRatioV Ω ∧
        (∀ z ∈ Ω, conformalCrossRatioU z ≠ 0 ∧ conformalCrossRatioV z ≠ 0) ∧
        (∀ (α : Fin 4 → Unit),
          AnalyticOnNhd ℂ (freeKGCutExt m hm 4 α) Ω ∧
            (∀ z ∈ forward_tube_n 4,
              freeKGCutExt m hm 4 α z = (freeKGTubeExtension m hm).H 4 α z) ∧
            (∀ (π : Equiv.Perm (Fin 4)), ∀ z ∈ Ω,
              freeKGCutExt m hm 4 (α ∘ π) (z ∘ π) = freeKGCutExt m hm 4 α z) ∧
            (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω,
              freeKGCutExt m hm 4 α (fun i => z i + c) = freeKGCutExt m hm 4 α z) ∧
            ∀ F : (Fin 4 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F Ω →
              Set.EqOn F (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1
                (freeKGTubeExtension m hm) 4 α) (permutedExtendedTube 4) →
              Set.EqOn F (freeKGCutExt m hm 4 α) Ω) ∧
        (∀ (β : Fin 4 → Fin 2 ⊕ Fin 2),
          AnalyticOnNhd ℂ (freeDiracCutExt m hm 4 β) Ω ∧
            (∀ z ∈ forward_tube_n 4,
              freeDiracCutExt m hm 4 β z = (freeDiracTubeExtension m hm).H 4 β z) ∧
            (∀ (π : Equiv.Perm (Fin 4)), ∀ z ∈ Ω,
              freeDiracCutExt m hm 4 (β ∘ π) (z ∘ π) =
                (-1 : ℂ) ^ permInversions π * freeDiracCutExt m hm 4 β z) ∧
            (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω,
              freeDiracCutExt m hm 4 β (fun i => z i + c) = freeDiracCutExt m hm 4 β z) ∧
            ∀ F : (Fin 4 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F Ω →
              Set.EqOn F (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
                (freeDiracTubeExtension m hm) 4 β) (permutedExtendedTube 4) →
              Set.EqOn F (freeDiracCutExt m hm 4 β) Ω) := by
  obtain ⟨Ω, zStar, hΩ_cut, h_hol, h_an, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj, hkg, hdir⟩ :=
    freeKG_freeDirac_crossing_extension_of_ge_three hm (by decide : 3 ≤ 4)
  exact ⟨Ω, zStar, hΩ_cut, h_hol, h_an, hΩ_perm, hΩ_add, hzStar_mem, hzStar_inj,
    fourPoint_witness_card hzStar_inj,
    analyticOnNhd_conformalCrossRatioU.mono hΩ_cut,
    analyticOnNhd_conformalCrossRatioV.mono hΩ_cut,
    fun z hz =>
      ⟨conformalCrossRatioU_ne_zero (hΩ_cut hz), conformalCrossRatioV_ne_zero (hΩ_cut hz)⟩,
    hkg, hdir⟩

theorem holomorphyEnvelope_complete_summary {m : ℝ} (hm : 0 < m) :
    (∀ n : ℕ, IsDomainOfHolomorphy (permutedExtendedTube n) ↔ n ≤ 2) ∧
      permutedExtendedTube 2 = pairwiseCutDomain 2 ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (R : HolomorphicLorentzRep ι) (S : StarStructure R) {η : ℂ},
        (η = 1 ∨ η = -1) → ∀ (A : WightmanAxioms R S η) (α : Fin 2 → ι),
          AnalyticOnNhd ℂ (wightmanPermutedTubeExt R A.WData.W η A.E 2 α)
            (permutedExtendedTube 2) ∧
          (∀ z ∈ forward_tube_n 2,
            wightmanPermutedTubeExt R A.WData.W η A.E 2 α z = A.E.H 2 α z) ∧
          (∀ (π : Equiv.Perm (Fin 2)), ∀ z ∈ permutedExtendedTube 2,
            wightmanPermutedTubeExt R A.WData.W η A.E 2 (α ∘ π) (z ∘ π) =
              η ^ permInversions π * wightmanPermutedTubeExt R A.WData.W η A.E 2 α z)) ∧
      zStar3 ∈ pairwiseCutDomain 3 \ closure (permutedExtendedTube 3) ∧
      permutedExtendedTube 4 = (⋃ k : Fin 12, extendedTubeBranch4 k) ∧
      permutedExtendedTube 4 ⊂ threeSubtupleTube4 ∧
      threeSubtupleTube4 ⊂ pairwiseCutDomain 4 ∧
      zDiamond4 ∈ threeSubtupleTube4 \ closure (permutedExtendedTube 4) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ},
        (η = 1 ∨ η = -1) → ∀ (E : TubeExtension W), TubeCovariant R E →
          ∀ {n : ℕ}, 3 ≤ n → ExtendedTubePermLocalityAt n η (spinor_H_ext R W E) →
            ∃ (Ω : Set (Fin n → Fin 4 → ℂ)) (zStar : Fin n → Fin 4 → ℂ)
              (F : (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ),
              IsOpen Ω ∧ IsConnected Ω ∧ permutedExtendedTube n ⊆ Ω ∧
                Ω ⊆ pairwiseCutDomain n ∧
                (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
                (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
                (∀ π : Equiv.Perm (Fin n),
                  (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube n)) ∧
                Function.Injective (fun π : Equiv.Perm (Fin n) => zStar ∘ π.symm) ∧
                (∀ α : Fin n → ι,
                  AnalyticOnNhd ℂ (F α) Ω ∧
                    Set.EqOn (F α) (wightmanPermutedTubeExt R W η E n α)
                      (permutedExtendedTube n) ∧
                    (∀ z ∈ forward_tube_n n, F α z = E.H n α z) ∧
                    ∀ G : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ G Ω →
                      Set.EqOn G (wightmanPermutedTubeExt R W η E n α)
                        (permutedExtendedTube n) →
                      Set.EqOn G (F α) Ω) ∧
                (∀ (π : Equiv.Perm (Fin n)) (α : Fin n → ι), ∀ z ∈ Ω,
                  F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z) ∧
                (∀ (α : Fin n → ι) (c : Fin 4 → ℂ),
                  (∀ z ∈ forward_tube_n n, E.H n α (fun i => z i + c) = E.H n α z) →
                  ∀ z ∈ Ω, F α (fun i => z i + c) = F α z)) ∧
      (∀ {n : ℕ}, 3 ≤ n →
        ∃ (Ω : Set (Fin n → Fin 4 → ℂ)) (zStar : Fin n → Fin 4 → ℂ),
          Ω ⊆ pairwiseCutDomain n ∧
            IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω ∧
            IsAnalyticExtensionDomain (permutedExtendedTube n) Ω ∧
            (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
            (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
            (∀ π : Equiv.Perm (Fin n),
              (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube n)) ∧
            Function.Injective (fun π : Equiv.Perm (Fin n) => zStar ∘ π.symm) ∧
            (∀ (α : Fin n → Unit),
              AnalyticOnNhd ℂ (freeKGCutExt m hm n α) Ω ∧
                (∀ z ∈ forward_tube_n n,
                  freeKGCutExt m hm n α z = (freeKGTubeExtension m hm).H n α z) ∧
                (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω,
                  freeKGCutExt m hm n (α ∘ π) (z ∘ π) = freeKGCutExt m hm n α z) ∧
                (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω,
                  freeKGCutExt m hm n α (fun i => z i + c) = freeKGCutExt m hm n α z) ∧
                ∀ F : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F Ω →
                  Set.EqOn F (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1
                    (freeKGTubeExtension m hm) n α) (permutedExtendedTube n) →
                  Set.EqOn F (freeKGCutExt m hm n α) Ω) ∧
            (∀ (β : Fin n → Fin 2 ⊕ Fin 2),
              AnalyticOnNhd ℂ (freeDiracCutExt m hm n β) Ω ∧
                (∀ z ∈ forward_tube_n n,
                  freeDiracCutExt m hm n β z = (freeDiracTubeExtension m hm).H n β z) ∧
                (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω,
                  freeDiracCutExt m hm n (β ∘ π) (z ∘ π) =
                    (-1 : ℂ) ^ permInversions π * freeDiracCutExt m hm n β z) ∧
                (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω,
                  freeDiracCutExt m hm n β (fun i => z i + c) = freeDiracCutExt m hm n β z) ∧
                ∀ F : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F Ω →
                  Set.EqOn F (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
                    (freeDiracTubeExtension m hm) n β) (permutedExtendedTube n) →
                  Set.EqOn F (freeDiracCutExt m hm n β) Ω)) ∧
      (∃ (Ω : Set (Fin 4 → Fin 4 → ℂ)) (zStar : Fin 4 → Fin 4 → ℂ),
        Ω ⊆ pairwiseCutDomain 4 ∧
          IsHolomorphicExtensionDomain (permutedExtendedTube 4) Ω ∧
          IsAnalyticExtensionDomain (permutedExtendedTube 4) Ω ∧
          (∀ (π : Equiv.Perm (Fin 4)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
          (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
          (∀ π : Equiv.Perm (Fin 4),
            (zStar ∘ π.symm) ∈ Ω \ closure (permutedExtendedTube 4)) ∧
          Function.Injective (fun π : Equiv.Perm (Fin 4) => zStar ∘ π.symm) ∧
          Nat.card (Set.range (fun π : Equiv.Perm (Fin 4) => zStar ∘ π.symm)) = 24 ∧
          AnalyticOnNhd ℂ conformalCrossRatioU Ω ∧
          AnalyticOnNhd ℂ conformalCrossRatioV Ω ∧
          (∀ z ∈ Ω, conformalCrossRatioU z ≠ 0 ∧ conformalCrossRatioV z ≠ 0) ∧
          (∀ (α : Fin 4 → Unit),
            AnalyticOnNhd ℂ (freeKGCutExt m hm 4 α) Ω ∧
              (∀ z ∈ forward_tube_n 4,
                freeKGCutExt m hm 4 α z = (freeKGTubeExtension m hm).H 4 α z) ∧
              (∀ (π : Equiv.Perm (Fin 4)), ∀ z ∈ Ω,
                freeKGCutExt m hm 4 (α ∘ π) (z ∘ π) = freeKGCutExt m hm 4 α z) ∧
              (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω,
                freeKGCutExt m hm 4 α (fun i => z i + c) = freeKGCutExt m hm 4 α z) ∧
              ∀ F : (Fin 4 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F Ω →
                Set.EqOn F (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1
                  (freeKGTubeExtension m hm) 4 α) (permutedExtendedTube 4) →
                Set.EqOn F (freeKGCutExt m hm 4 α) Ω) ∧
          (∀ (β : Fin 4 → Fin 2 ⊕ Fin 2),
            AnalyticOnNhd ℂ (freeDiracCutExt m hm 4 β) Ω ∧
              (∀ z ∈ forward_tube_n 4,
                freeDiracCutExt m hm 4 β z = (freeDiracTubeExtension m hm).H 4 β z) ∧
              (∀ (π : Equiv.Perm (Fin 4)), ∀ z ∈ Ω,
                freeDiracCutExt m hm 4 (β ∘ π) (z ∘ π) =
                  (-1 : ℂ) ^ permInversions π * freeDiracCutExt m hm 4 β z) ∧
              (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω,
                freeDiracCutExt m hm 4 β (fun i => z i + c) = freeDiracCutExt m hm 4 β z) ∧
              ∀ F : (Fin 4 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F Ω →
                Set.EqOn F (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
                  (freeDiracTubeExtension m hm) 4 β) (permutedExtendedTube 4) →
                Set.EqOn F (freeDiracCutExt m hm 4 β) Ω)) := by
  refine ⟨isDomainOfHolomorphy_permutedExtendedTube_iff,
    permutedExtendedTube_two_eq_pairwiseCutDomain, ?_,
    ⟨zStar3_mem_pairwiseCutDomain, zStar3_not_mem_closure_permutedExtendedTube⟩,
    permutedExtendedTube_four_eq_union_twelve_branches,
    permutedExtendedTube_four_ssubset_threeSubtupleTube4,
    threeSubtupleTube4_ssubset_pairwiseCutDomain_four,
    ⟨fun _ hψ => zDiamond4_three_subtuple_mem_permutedExtendedTube hψ,
      zDiamond4_not_mem_closure_permutedExtendedTube_four⟩,
    ?_, ?_,
    freeKG_freeDirac_fourPoint_crossing_extension hm⟩
  · intro ι _ _ R S η hη A α
    have h2 := A.twoPoint_holomorphyEnvelope hη α
    exact ⟨h2.1, h2.2.1, h2.2.2.1⟩
  · intro ι _ _ R W η hη E h_cov n hn hperm
    exact wightmanPermutedTubeExt_crossing_extension_of_ge_three R W hη E h_cov hn hperm
  · intro n hn
    exact freeKG_freeDirac_crossing_extension_of_ge_three hm hn

def invariantMap2 (z : Fin 2 → Fin 4 → ℂ) : Fin 1 → ℂ :=
  fun _ => complexMinkowskiSq (z 0 - z 1)

lemma invariantMap2_apply (z : Fin 2 → Fin 4 → ℂ) (k : Fin 1) :
    invariantMap2 z k = complexMinkowskiSq (z 0 - z 1) :=
  rfl

lemma differentiable_invariantMap2 : Differentiable ℂ invariantMap2 := by
  refine differentiable_pi.mpr fun _ => ?_
  exact differentiable_complexMinkowskiSq.comp
    ((differentiable_apply 0).sub (differentiable_apply 1))

lemma continuous_invariantMap2 : Continuous invariantMap2 :=
  differentiable_invariantMap2.continuous

private lemma analyticOnNhd_complexMinkowskiSq_diff {n : ℕ} (i j : Fin n) :
    AnalyticOnNhd ℂ (fun z : Fin n → Fin 4 → ℂ => complexMinkowskiSq (z i - z j)) Set.univ := by
  let coord (μ : Fin 4) : (Fin n → Fin 4 → ℂ) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (ι := Fin n) (φ := fun _ => Fin 4 → ℂ) i)) -
    ((ContinuousLinearMap.proj (R := ℂ) (ι := Fin 4) (φ := fun _ => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (ι := Fin n) (φ := fun _ => Fin 4 → ℂ) j))
  have h_eq : (fun z : Fin n → Fin 4 → ℂ => complexMinkowskiSq (z i - z j)) =
      (((fun z => (coord 0 z) ^ 2) - (fun z => (coord 1 z) ^ 2)) -
        (fun z => (coord 2 z) ^ 2)) - (fun z => (coord 3 z) ^ 2) := by
    ext z
    dsimp [coord]
    exact complexMinkowskiSq_explicit (z i - z j)
  rw [h_eq]
  exact (((((coord 0).analyticOnNhd Set.univ).pow 2).sub
    (((coord 1).analyticOnNhd Set.univ).pow 2)).sub
    (((coord 2).analyticOnNhd Set.univ).pow 2)).sub
    (((coord 3).analyticOnNhd Set.univ).pow 2)

lemma analyticOnNhd_invariantMap2 : AnalyticOnNhd ℂ invariantMap2 Set.univ :=
  AnalyticOnNhd.pi fun _ => analyticOnNhd_complexMinkowskiSq_diff 0 1

def invariantMap3 (z : Fin 3 → Fin 4 → ℂ) : Fin 3 → ℂ :=
  fun k =>
    if k = 0 then complexMinkowskiSq (z 0 - z 1)
    else if k = 1 then complexMinkowskiSq (z 1 - z 2)
    else complexMinkowskiSq (z 0 - z 2)

lemma invariantMap3_apply_zero (z : Fin 3 → Fin 4 → ℂ) :
    invariantMap3 z 0 = complexMinkowskiSq (z 0 - z 1) :=
  rfl

lemma invariantMap3_apply_one (z : Fin 3 → Fin 4 → ℂ) :
    invariantMap3 z 1 = complexMinkowskiSq (z 1 - z 2) :=
  rfl

lemma invariantMap3_apply_two (z : Fin 3 → Fin 4 → ℂ) :
    invariantMap3 z 2 = complexMinkowskiSq (z 0 - z 2) :=
  rfl

lemma differentiable_invariantMap3 : Differentiable ℂ invariantMap3 := by
  refine differentiable_pi.mpr fun k => ?_
  fin_cases k
  · exact differentiable_complexMinkowskiSq.comp
      ((differentiable_apply 0).sub (differentiable_apply 1))
  · exact differentiable_complexMinkowskiSq.comp
      ((differentiable_apply 1).sub (differentiable_apply 2))
  · exact differentiable_complexMinkowskiSq.comp
      ((differentiable_apply 0).sub (differentiable_apply 2))

lemma continuous_invariantMap3 : Continuous invariantMap3 :=
  differentiable_invariantMap3.continuous

lemma analyticOnNhd_invariantMap3 : AnalyticOnNhd ℂ invariantMap3 Set.univ := by
  refine AnalyticOnNhd.pi fun k => ?_
  fin_cases k
  · exact analyticOnNhd_complexMinkowskiSq_diff 0 1
  · exact analyticOnNhd_complexMinkowskiSq_diff 1 2
  · exact analyticOnNhd_complexMinkowskiSq_diff 0 2

lemma invariantMap3_add_const (c : Fin 4 → ℂ) (z : Fin 3 → Fin 4 → ℂ) :
    invariantMap3 (fun i => z i + c) = invariantMap3 z := by
  have hsub : ∀ i j : Fin 3, (z i + c) - (z j + c) = z i - z j := fun i j => by
    ext μ
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  ext k
  fin_cases k
  · change complexMinkowskiSq ((z 0 + c) - (z 1 + c)) = complexMinkowskiSq (z 0 - z 1)
    rw [hsub 0 1]
  · change complexMinkowskiSq ((z 1 + c) - (z 2 + c)) = complexMinkowskiSq (z 1 - z 2)
    rw [hsub 1 2]
  · change complexMinkowskiSq ((z 0 + c) - (z 2 + c)) = complexMinkowskiSq (z 0 - z 2)
    rw [hsub 0 2]

lemma invariantMap3_lorentz_invariant (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin 3 → Fin 4 → ℂ) :
    invariantMap3 (Λ • z) = invariantMap3 z := by
  ext k
  fin_cases k
  · change complexMinkowskiSq (Λ • z 0 - Λ • z 1) = complexMinkowskiSq (z 0 - z 1)
    rw [complexLorentz_smul_sub Λ (z 0) (z 1), complexMinkowskiSq_lorentz_invariant]
  · change complexMinkowskiSq (Λ • z 1 - Λ • z 2) = complexMinkowskiSq (z 1 - z 2)
    rw [complexLorentz_smul_sub Λ (z 1) (z 2), complexMinkowskiSq_lorentz_invariant]
  · change complexMinkowskiSq (Λ • z 0 - Λ • z 2) = complexMinkowskiSq (z 0 - z 2)
    rw [complexLorentz_smul_sub Λ (z 0) (z 2), complexMinkowskiSq_lorentz_invariant]

def invariantCutDomain3 : Set (Fin 3 → ℂ) :=
  { W | ∀ k : Fin 3, W k ∉ nonnegRealRay }

def invariantExtendedTube3 : Set (Fin 3 → ℂ) :=
  invariantMap3 '' (extended_tube_n 3)

def invariantPermutedTube3 : Set (Fin 3 → ℂ) :=
  invariantMap3 '' (permutedExtendedTube 3)

lemma mem_pairwiseCutDomain_three_iff (z : Fin 3 → Fin 4 → ℂ) :
    z ∈ pairwiseCutDomain 3 ↔ invariantMap3 z ∈ invariantCutDomain3 := by
  constructor
  · intro hz k
    fin_cases k
    · exact hz 0 1 (by decide)
    · exact hz 1 2 (by decide)
    · exact hz 0 2 (by decide)
  · intro hz i j hij
    have h01 : complexMinkowskiSq (z 0 - z 1) ∉ nonnegRealRay := hz 0
    have h12 : complexMinkowskiSq (z 1 - z 2) ∉ nonnegRealRay := hz 1
    have h02 : complexMinkowskiSq (z 0 - z 2) ∉ nonnegRealRay := hz 2
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact h01
    · exact h02
    · change complexMinkowskiSq (z 1 - z 0) ∉ nonnegRealRay
      rw [← neg_sub (z 0) (z 1), complexMinkowskiSq_neg]
      exact h01
    · exact False.elim (hij rfl)
    · exact h12
    · change complexMinkowskiSq (z 2 - z 0) ∉ nonnegRealRay
      rw [← neg_sub (z 0) (z 2), complexMinkowskiSq_neg]
      exact h02
    · change complexMinkowskiSq (z 2 - z 1) ∉ nonnegRealRay
      rw [← neg_sub (z 1) (z 2), complexMinkowskiSq_neg]
      exact h12
    · exact False.elim (hij rfl)

lemma invariantExtendedTube3_eq_image_forward_tube :
    invariantExtendedTube3 = invariantMap3 '' (forward_tube_n 3) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, hzw⟩
    refine ⟨w, hw, ?_⟩
    rw [← hzw, invariantMap3_lorentz_invariant]
  · exact Set.image_mono (forward_tube_subset_extended_tube_n 3)

lemma isConnected_invariantExtendedTube3 : IsConnected invariantExtendedTube3 :=
  (extended_tube_is_connected 3).image invariantMap3 continuous_invariantMap3.continuousOn

lemma isConnected_invariantPermutedTube3 : IsConnected invariantPermutedTube3 :=
  (isConnected_permutedExtendedTube 3).image invariantMap3 continuous_invariantMap3.continuousOn

private def pauliEntry00 (d : Fin 4 → ℂ) : ℂ :=
  Complex.I * (d 0 + d 3)

private def pauliEntry01 (d : Fin 4 → ℂ) : ℂ :=
  Complex.I * (d 1 - Complex.I * d 2)

private def pauliEntry10 (d : Fin 4 → ℂ) : ℂ :=
  Complex.I * (d 1 + Complex.I * d 2)

private def pauliEntry11 (d : Fin 4 → ℂ) : ℂ :=
  Complex.I * (d 0 - d 3)

private def spatialParityVec (d : Fin 4 → ℂ) : Fin 4 → ℂ :=
  fun k => if k = 0 then d 0 else -d k

private lemma spatialParityVec_0 (d : Fin 4 → ℂ) : spatialParityVec d 0 = d 0 := rfl

private lemma spatialParityVec_1 (d : Fin 4 → ℂ) : spatialParityVec d 1 = -d 1 := rfl

private lemma spatialParityVec_2 (d : Fin 4 → ℂ) : spatialParityVec d 2 = -d 2 := rfl

private lemma spatialParityVec_3 (d : Fin 4 → ℂ) : spatialParityVec d 3 = -d 3 := rfl

private lemma pauli_det_id (d : Fin 4 → ℂ) :
    pauliEntry00 d * pauliEntry11 d - pauliEntry01 d * pauliEntry10 d =
      -complexMinkowskiSq d := by
  dsimp [pauliEntry00, pauliEntry01, pauliEntry10, pauliEntry11]
  rw [complexMinkowskiSq_explicit]
  calc (Complex.I * (d 0 + d 3)) * (Complex.I * (d 0 - d 3)) -
        (Complex.I * (d 1 - Complex.I * d 2)) * (Complex.I * (d 1 + Complex.I * d 2))
      = Complex.I ^ 2 * (d 0 ^ 2 - d 3 ^ 2 - (d 1 ^ 2 - Complex.I ^ 2 * d 2 ^ 2)) := by ring
    _ = -(d 0 ^ 2 - d 1 ^ 2 - d 2 ^ 2 - d 3 ^ 2) := by rw [Complex.I_sq]; ring

private lemma pauli_prod_kw_id (d₁ d₂ : Fin 4 → ℂ) (r : ℝ) :
    let d₂' : Fin 4 → ℂ := spatialParityVec d₂
    let p₀₀ : ℂ := pauliEntry00 d₁ * pauliEntry00 d₂' + pauliEntry01 d₁ * pauliEntry10 d₂'
    let p₀₁ : ℂ := pauliEntry00 d₁ * pauliEntry01 d₂' + pauliEntry01 d₁ * pauliEntry11 d₂'
    let p₁₀ : ℂ := pauliEntry10 d₁ * pauliEntry00 d₂' + pauliEntry11 d₁ * pauliEntry10 d₂'
    let p₁₁ : ℂ := pauliEntry10 d₁ * pauliEntry01 d₂' + pauliEntry11 d₁ * pauliEntry11 d₂'
    ((r : ℂ) + p₀₀) * ((r : ℂ) + p₁₁) - p₀₁ * p₁₀ =
      kallenWightmanPoly (complexMinkowskiSq d₁) (complexMinkowskiSq d₂)
        (complexMinkowskiSq (d₁ + d₂)) r := by
  dsimp [pauliEntry00, pauliEntry01, pauliEntry10, pauliEntry11, kallenWightmanPoly]
  rw [spatialParityVec_0, spatialParityVec_1, spatialParityVec_2, spatialParityVec_3,
    complexMinkowskiSq_explicit d₁, complexMinkowskiSq_explicit d₂,
    complexMinkowskiSq_explicit (d₁ + d₂)]
  simp only [Pi.add_apply]
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = Complex.I ^ 2 * Complex.I ^ 2 := by ring
      _ = (-1) * (-1) := by rw [Complex.I_sq]
      _ = 1 := by ring
  have hI6 : Complex.I ^ 6 = -1 := by
    calc Complex.I ^ 6 = Complex.I ^ 4 * Complex.I ^ 2 := by ring
      _ = 1 * (-1) := by rw [hI4, Complex.I_sq]
      _ = -1 := by ring
  have hI8 : Complex.I ^ 8 = 1 := by
    calc Complex.I ^ 8 = (Complex.I ^ 4) ^ 2 := by ring
      _ = 1 := by rw [hI4, one_pow]
  ring_nf
  rw [Complex.I_sq, hI4, hI6, hI8]
  ring

private lemma spatialParityVec_neg_im_cone {d : Fin 4 → ℂ}
    (hd : (fun k => -(d k).im) ∈ forward_light_cone) :
    (fun k => -(spatialParityVec d k).im) ∈ forward_light_cone := by
  refine ⟨hd.1, ?_⟩
  have h_sq := hd.2
  rw [minkowskiInner_explicit] at h_sq ⊢
  simpa [spatialParityVec] using h_sq

private lemma pauli_strict_accretive {d : Fin 4 → ℂ}
    (hd : (fun k => -(d k).im) ∈ forward_light_cone) {u₀ u₁ : ℂ} (hu : u₀ ≠ 0 ∨ u₁ ≠ 0) :
    0 < (star u₀ * (pauliEntry00 d * u₀ + pauliEntry01 d * u₁) +
      star u₁ * (pauliEntry10 d * u₀ + pauliEntry11 d * u₁)).re := by
  let x : Fin 4 → ℝ := fun k => (d k).re
  let y : Fin 4 → ℝ := fun k => -(d k).im
  have hy0 : 0 < y 0 := hd.1
  have hyy : 0 < y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by
    have h := hd.2
    rw [minkowskiInner_explicit] at h
    dsimp [y]
    linarith
  have hy03_pos : 0 < y 0 + y 3 := by
    have hy3_sq : y 3 ^ 2 < y 0 ^ 2 := by
      have hy12 : 0 ≤ y 1 ^ 2 + y 2 ^ 2 := by positivity
      linarith
    nlinarith [hy0]
  have hd_eq : ∀ k : Fin 4, d k = (x k : ℂ) - Complex.I * (y k : ℂ) := fun k => by
    apply Complex.ext
    · simp [x, y]
    · simp [x, y]
  have h_id :
      (y 0 + y 3) * (star u₀ * (pauliEntry00 d * u₀ + pauliEntry01 d * u₁) +
        star u₁ * (pauliEntry10 d * u₀ + pauliEntry11 d * u₁)).re =
        Complex.normSq (((y 0 + y 3 : ℝ) : ℂ) * u₀ + ((y 1 : ℂ) - Complex.I * (y 2 : ℂ)) * u₁) +
          (y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) * Complex.normSq u₁ := by
    dsimp [pauliEntry00, pauliEntry01, pauliEntry10, pauliEntry11]
    rw [hd_eq 0, hd_eq 1, hd_eq 2, hd_eq 3]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h_rhs_pos :
      0 < Complex.normSq (((y 0 + y 3 : ℝ) : ℂ) * u₀ +
          ((y 1 : ℂ) - Complex.I * (y 2 : ℂ)) * u₁) +
        (y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) * Complex.normSq u₁ := by
    by_cases hu1 : u₁ = 0
    · have hu0 : u₀ ≠ 0 := hu.elim id fun h => False.elim (h hu1)
      have hterm : ((y 0 + y 3 : ℝ) : ℂ) * u₀ ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hy03_pos.ne') hu0
      rw [hu1, mul_zero, add_zero, Complex.normSq_zero, mul_zero, add_zero]
      exact Complex.normSq_pos.mpr hterm
    · have hns_nn : 0 ≤ Complex.normSq (((y 0 + y 3 : ℝ) : ℂ) * u₀ +
          ((y 1 : ℂ) - Complex.I * (y 2 : ℂ)) * u₁) := Complex.normSq_nonneg _
      have hns2 : 0 < (y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) * Complex.normSq u₁ :=
        mul_pos hyy (Complex.normSq_pos.mpr hu1)
      linarith
  have h_mul_pos :
      0 < (y 0 + y 3) * (star u₀ * (pauliEntry00 d * u₀ + pauliEntry01 d * u₁) +
        star u₁ * (pauliEntry10 d * u₀ + pauliEntry11 d * u₁)).re := by
    linarith [h_id, h_rhs_pos]
  exact pos_of_mul_pos_right h_mul_pos hy03_pos.le

private lemma star_quad_swap_re (u₀ u₁ v₀ v₁ : ℂ) :
    (star v₀ * u₀ + star v₁ * u₁).re = (star u₀ * v₀ + star u₁ * v₁).re := by
  simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem forward_tube_three_kwPoly_ne_zero {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ forward_tube_n 3)
    {r : ℝ} (hr : 0 ≤ r) :
    kallenWightmanPoly (complexMinkowskiSq (z 0 - z 1)) (complexMinkowskiSq (z 1 - z 2))
      (complexMinkowskiSq (z 0 - z 2)) r ≠ 0 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hcut := forward_tube_subset_pairwiseCutDomain 3 hz
    have hw1 : complexMinkowskiSq (z 0 - z 1) ≠ 0 := fun h =>
      hcut 0 1 (by decide) ⟨by rw [h, Complex.zero_im], by rw [h, Complex.zero_re]⟩
    have hw2 : complexMinkowskiSq (z 1 - z 2) ≠ 0 := fun h =>
      hcut 1 2 (by decide) ⟨by rw [h, Complex.zero_im], by rw [h, Complex.zero_re]⟩
    simpa [kallenWightmanPoly] using mul_ne_zero hw1 hw2
  · let d₁ : Fin 4 → ℂ := z 0 - z 1
    let d₂ : Fin 4 → ℂ := z 1 - z 2
    let d₂' : Fin 4 → ℂ := spatialParityVec d₂
    have hd₁_cone : (fun k => -(d₁ k).im) ∈ forward_light_cone := hz 0 (by decide)
    have hd₂_cone : (fun k => -(d₂' k).im) ∈ forward_light_cone :=
      spatialParityVec_neg_im_cone (hz 1 (by decide))
    have h02 : d₁ + d₂ = z 0 - z 2 := by
      ext k
      simp only [d₁, d₂, Pi.add_apply, Pi.sub_apply]
      ring
    intro h_zero
    rw [← h02, ← pauli_prod_kw_id d₁ d₂ r] at h_zero
    let a₁ := pauliEntry00 d₁
    let b₁ := pauliEntry01 d₁
    let c₁ := pauliEntry10 d₁
    let e₁ := pauliEntry11 d₁
    let a₂ := pauliEntry00 d₂'
    let b₂ := pauliEntry01 d₂'
    let c₂ := pauliEntry10 d₂'
    let e₂ := pauliEntry11 d₂'
    let p₀₀ : ℂ := a₁ * a₂ + b₁ * c₂
    let p₀₁ : ℂ := a₁ * b₂ + b₁ * e₂
    let p₁₀ : ℂ := c₁ * a₂ + e₁ * c₂
    let p₁₁ : ℂ := c₁ * b₂ + e₁ * e₂
    have h_ker : ∃ u₀ u₁ : ℂ, (u₀ ≠ 0 ∨ u₁ ≠ 0) ∧
        ((r : ℂ) + p₀₀) * u₀ + p₀₁ * u₁ = 0 ∧ p₁₀ * u₀ + ((r : ℂ) + p₁₁) * u₁ = 0 := by
      by_cases hrow1 : (r : ℂ) + p₀₀ ≠ 0 ∨ p₀₁ ≠ 0
      · refine ⟨-p₀₁, (r : ℂ) + p₀₀, ?_, by ring, by linear_combination h_zero⟩
        rcases hrow1 with h | h
        · exact Or.inr h
        · exact Or.inl (neg_ne_zero.mpr h)
      · push Not at hrow1
        by_cases hrow2 : p₁₀ ≠ 0 ∨ (r : ℂ) + p₁₁ ≠ 0
        · refine ⟨-((r : ℂ) + p₁₁), p₁₀, ?_, ?_, by ring⟩
          · rcases hrow2 with h | h
            · exact Or.inr h
            · exact Or.inl (neg_ne_zero.mpr h)
          · rw [hrow1.1, hrow1.2]
            ring
        · push Not at hrow2
          refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
          · rw [hrow1.1, hrow1.2]; ring
          · rw [hrow2.1, hrow2.2]; ring
    rcases h_ker with ⟨u₀, u₁, hu_ne, hk₀, hk₁⟩
    let v₀ : ℂ := a₂ * u₀ + b₂ * u₁
    let v₁ : ℂ := c₂ * u₀ + e₂ * u₁
    have hv_eq₀ : a₁ * v₀ + b₁ * v₁ = -(r : ℂ) * u₀ := by
      dsimp [v₀, v₁]
      linear_combination hk₀
    have hv_eq₁ : c₁ * v₀ + e₁ * v₁ = -(r : ℂ) * u₁ := by
      dsimp [v₀, v₁]
      linear_combination hk₁
    have hq2 := pauli_strict_accretive hd₂_cone hu_ne
    have hv_ne : v₀ ≠ 0 ∨ v₁ ≠ 0 := by
      by_contra hv0
      push Not at hv0
      have hv0' : v₀ = 0 := hv0.1
      have hv1' : v₁ = 0 := hv0.2
      change 0 < (star u₀ * v₀ + star u₁ * v₁).re at hq2
      rw [hv0', hv1', mul_zero, mul_zero, add_zero, Complex.zero_re] at hq2
      exact lt_irrefl 0 hq2
    have hq1 := pauli_strict_accretive hd₁_cone hv_ne
    have hq1_rw :
        (star v₀ * (a₁ * v₀ + b₁ * v₁) + star v₁ * (c₁ * v₀ + e₁ * v₁)).re =
          -r * (star u₀ * v₀ + star u₁ * v₁).re := by
      rw [hv_eq₀, hv_eq₁]
      have h_mul :
          star v₀ * (-(r : ℂ) * u₀) + star v₁ * (-(r : ℂ) * u₁) =
            (-(r : ℂ)) * (star v₀ * u₀ + star v₁ * u₁) := by ring
      rw [h_mul, Complex.mul_re]
      simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, zero_mul, sub_zero, star_quad_swap_re]
    change 0 < (star v₀ * (a₁ * v₀ + b₁ * v₁) + star v₁ * (c₁ * v₀ + e₁ * v₁)).re at hq1
    have hq2' : 0 < (star u₀ * v₀ + star u₁ * v₁).re := hq2
    have h_neg : -r * (star u₀ * v₀ + star u₁ * v₁).re < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr_pos) hq2'
    linarith [hq1, hq1_rw, h_neg]

theorem extended_tube_three_kwPoly_ne_zero {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ extended_tube_n 3)
    {r : ℝ} (hr : 0 ≤ r) :
    kallenWightmanPoly (complexMinkowskiSq (z 0 - z 1)) (complexMinkowskiSq (z 1 - z 2))
      (complexMinkowskiSq (z 0 - z 2)) r ≠ 0 := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, hzw⟩
  have h01 : z 0 - z 1 = Λ • (w 0 - w 1) := by
    rw [← hzw]
    exact complexLorentz_smul_sub Λ (w 0) (w 1)
  have h12 : z 1 - z 2 = Λ • (w 1 - w 2) := by
    rw [← hzw]
    exact complexLorentz_smul_sub Λ (w 1) (w 2)
  have h02 : z 0 - z 2 = Λ • (w 0 - w 2) := by
    rw [← hzw]
    exact complexLorentz_smul_sub Λ (w 0) (w 2)
  rw [h01, h12, h02, complexMinkowskiSq_lorentz_invariant,
    complexMinkowskiSq_lorentz_invariant, complexMinkowskiSq_lorentz_invariant]
  exact forward_tube_three_kwPoly_ne_zero hw hr

theorem invariantExtendedTube3_kwPoly_ne_zero {W : Fin 3 → ℂ} (hW : W ∈ invariantExtendedTube3)
    {r : ℝ} (hr : 0 ≤ r) :
    kallenWightmanPoly (W 0) (W 1) (W 2) r ≠ 0 := by
  rcases hW with ⟨z, hz, rfl⟩
  exact extended_tube_three_kwPoly_ne_zero hz hr

def invariantTube11D3 : Set (Fin 3 → ℂ) :=
  { W | ∃ ζ₁ ζ₂ ξ₁ ξ₂ : ℂ,
    0 < -ζ₁.im ∧ 0 < -ζ₂.im ∧ 0 < -ξ₁.im ∧ 0 < -ξ₂.im ∧
    W 0 = ζ₁ * ζ₂ ∧ W 1 = ξ₁ * ξ₂ ∧ W 2 = (ζ₁ + ξ₁) * (ζ₂ + ξ₂) }

def invariantAlgSet3 : Set (Fin 3 → ℂ) :=
  { W | W 0 ∉ nonnegRealRay ∧ W 1 ∉ nonnegRealRay ∧
    (∀ s : ℝ, 0 < s →
      (s : ℂ) ^ 2 * W 0 + (s : ℂ) * (W 2 - W 0 - W 1) + W 1 ∉ nonnegRealRay) ∧
    (∀ r : ℝ, 0 < r → kallenWightmanPoly (W 0) (W 1) (W 2) r ≠ 0) }

def basePointInv3 : Fin 3 → ℂ :=
  fun k => if k = 2 then (-4 : ℂ) else (-1 : ℂ)

lemma basePointInv3_apply_zero : basePointInv3 0 = (-1 : ℂ) := rfl

lemma basePointInv3_apply_one : basePointInv3 1 = (-1 : ℂ) := rfl

lemma basePointInv3_apply_two : basePointInv3 2 = (-4 : ℂ) := rfl

lemma basePointInv3_mem_invariantTube11D3 : basePointInv3 ∈ invariantTube11D3 := by
  refine ⟨-Complex.I, -Complex.I, -Complex.I, -Complex.I, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · rw [basePointInv3_apply_zero, neg_mul_neg, ← sq, Complex.I_sq]
  · rw [basePointInv3_apply_one, neg_mul_neg, ← sq, Complex.I_sq]
  · rw [basePointInv3_apply_two]
    calc (-4 : ℂ) = 4 * (-1) := by ring
      _ = 4 * Complex.I ^ 2 := by rw [Complex.I_sq]
      _ = (-Complex.I + -Complex.I) * (-Complex.I + -Complex.I) := by ring

lemma invariantTube11D3_subset_invariantExtendedTube3 :
    invariantTube11D3 ⊆ invariantExtendedTube3 := by
  rintro W ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  let d₁ : Fin 4 → ℂ := ![(ζ₁ + ζ₂) / 2, (ζ₁ - ζ₂) / 2, 0, 0]
  let d₂ : Fin 4 → ℂ := ![(ξ₁ + ξ₂) / 2, (ξ₁ - ξ₂) / 2, 0, 0]
  let w₀ : Fin 3 → Fin 4 → ℂ := ![d₁ + d₂, d₂, 0]
  have hd₁_cone : (fun k => -(d₁ k).im) ∈ forward_light_cone := by
    have h0 : -(((ζ₁ + ζ₂) / 2).im) = (-ζ₁.im + -ζ₂.im) / 2 := by simp [Complex.add_im]; ring
    have h1 : -(((ζ₁ - ζ₂) / 2).im) = (-ζ₁.im - -ζ₂.im) / 2 := by simp [Complex.sub_im]; ring
    refine ⟨?_, ?_⟩
    · simp only [d₁, Matrix.cons_val_zero]
      linarith [h0, hζ₁, hζ₂]
    · rw [minkowskiInner_explicit]
      simp only [d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.zero_im, neg_zero]
      rw [h0, h1]
      nlinarith [hζ₁, hζ₂]
  have hd₂_cone : (fun k => -(d₂ k).im) ∈ forward_light_cone := by
    have h0 : -(((ξ₁ + ξ₂) / 2).im) = (-ξ₁.im + -ξ₂.im) / 2 := by simp [Complex.add_im]; ring
    have h1 : -(((ξ₁ - ξ₂) / 2).im) = (-ξ₁.im - -ξ₂.im) / 2 := by simp [Complex.sub_im]; ring
    refine ⟨?_, ?_⟩
    · simp only [d₂, Matrix.cons_val_zero]
      linarith [h0, hξ₁, hξ₂]
    · rw [minkowskiInner_explicit]
      simp only [d₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.zero_im, neg_zero]
      rw [h0, h1]
      nlinarith [hξ₁, hξ₂]
  have hw₀_fwd : w₀ ∈ forward_tube_n 3 := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · have hsub : w₀ 0 - w₀ 1 = d₁ := by ext k; simp [w₀]
      change (fun k => -((w₀ 0 - w₀ 1) k).im) ∈ forward_light_cone
      rw [hsub]
      exact hd₁_cone
    · have hsub : w₀ 1 - w₀ 2 = d₂ := by ext k; simp [w₀]
      change (fun k => -((w₀ 1 - w₀ 2) k).im) ∈ forward_light_cone
      rw [hsub]
      exact hd₂_cone
  refine ⟨w₀, forward_tube_subset_extended_tube_n 3 hw₀_fwd, ?_⟩
  ext k
  fin_cases k
  · change invariantMap3 w₀ 0 = W 0
    rw [invariantMap3_apply_zero, hW0]
    have hsub : w₀ 0 - w₀ 1 = d₁ := by ext m; simp [w₀]
    rw [hsub, complexMinkowskiSq_explicit]
    simp only [d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · change invariantMap3 w₀ 1 = W 1
    rw [invariantMap3_apply_one, hW1]
    have hsub : w₀ 1 - w₀ 2 = d₂ := by ext m; simp [w₀]
    rw [hsub, complexMinkowskiSq_explicit]
    simp only [d₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · change invariantMap3 w₀ 2 = W 2
    rw [invariantMap3_apply_two, hW2]
    have hsub : w₀ 0 - w₀ 2 = d₁ + d₂ := by ext m; simp [w₀]
    rw [hsub, complexMinkowskiSq_explicit]
    simp only [d₁, d₂, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

lemma invariantExtendedTube3_subset_invariantAlgSet3 :
    invariantExtendedTube3 ⊆ invariantAlgSet3 := by
  rintro W ⟨z, hz, rfl⟩
  have hcut := extended_tube_subset_pairwiseCutDomain 3 hz
  refine ⟨hcut 0 1 (by decide), hcut 1 2 (by decide), ?_, fun r hr => ?_⟩
  · intro s hs
    have hray := extended_tube_three_ray_obstruction hz hs
    have h_eq :
        complexMinkowskiSq ((s : ℂ) • (z 0 - z 1) + (z 1 - z 2)) =
          (s : ℂ) ^ 2 * invariantMap3 z 0 +
            (s : ℂ) * (invariantMap3 z 2 - invariantMap3 z 0 - invariantMap3 z 1) +
            invariantMap3 z 1 := by
      rw [invariantMap3_apply_zero, invariantMap3_apply_one, invariantMap3_apply_two,
        complexMinkowskiSq_add ((s : ℂ) • (z 0 - z 1)) (z 1 - z 2), complexMinkowskiSq_smul]
      have hadd := complexMinkowskiSq_add (z 0 - z 1) (z 1 - z 2)
      have h02 : (z 0 - z 1) + (z 1 - z 2) = z 0 - z 2 := by
        ext μ; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [h02] at hadd
      have hbil : complexMinkowskiBilin ((s : ℂ) • (z 0 - z 1)) (z 1 - z 2) =
          (s : ℂ) * complexMinkowskiBilin (z 0 - z 1) (z 1 - z 2) := by
        simp only [complexMinkowskiBilin, dotProduct, mulVec, minkowskiMetric, Fin.sum_univ_four,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hbil]
      linear_combination -(s : ℂ) * hadd
    rwa [← h_eq]
  · exact extended_tube_three_kwPoly_ne_zero hz hr.le

lemma isConnected_invariantTube11D3 : IsConnected invariantTube11D3 := by
  let S : Set (Fin 4 → ℂ) := { q | ∀ i : Fin 4, 0 < -(q i).im }
  let φ : (Fin 4 → ℂ) → (Fin 3 → ℂ) := fun q k =>
    if k = 0 then q 0 * q 1
    else if k = 1 then q 2 * q 3
    else (q 0 + q 2) * (q 1 + q 3)
  have hS_conv : Convex ℝ S := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab i
    change 0 < -((a • q₁ + b • q₂) i).im
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hi1 : 0 < -(q₁ i).im := hq₁ i
    have hi2 : 0 < -(q₂ i).im := hq₂ i
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith
    · have h1 : 0 < a * -(q₁ i).im := mul_pos ha_pos hi1
      have h2 : 0 ≤ b * -(q₂ i).im := mul_nonneg hb hi2.le
      linarith
  have hS_ne : S.Nonempty := ⟨fun _ => -Complex.I, fun _ => by simp⟩
  have hS_conn : IsConnected S := hS_conv.isConnected hS_ne
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact (continuous_apply 0).mul (continuous_apply 1)
    · exact (continuous_apply 2).mul (continuous_apply 3)
    · exact ((continuous_apply 0).add (continuous_apply 2)).mul
        ((continuous_apply 1).add (continuous_apply 3))
  have h_img : invariantTube11D3 = φ '' S := by
    ext W
    constructor
    · rintro ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
      let q : Fin 4 → ℂ := fun i =>
        if i = 0 then ζ₁ else if i = 1 then ζ₂ else if i = 2 then ξ₁ else ξ₂
      refine ⟨q, fun i => ?_, ?_⟩
      · fin_cases i <;> simp [q, hζ₁, hζ₂, hξ₁, hξ₂]
      · ext k
        fin_cases k <;> simp [φ, q, hW0, hW1, hW2]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨q 0, q 1, q 2, q 3, hq 0, hq 1, hq 2, hq 3, rfl, rfl, rfl⟩
  rw [h_img]
  exact hS_conn.image φ hφ_cont.continuousOn

lemma exists_ball_Icc_mem_open {α : Type*} [PseudoMetricSpace α]
    {F : ℝ → α → ℂ} {V : Set ℂ} {a b : ℝ} (hab : a ≤ b) {x₀ : α}
    (hF : Continuous (fun p : ℝ × α => F p.1 p.2)) (hV : IsOpen V)
    (hsub : ∀ t ∈ Set.Icc a b, F t x₀ ∈ V) :
    ∃ δ > 0, ∀ t ∈ Set.Icc a b, ∀ x ∈ Metric.ball x₀ δ, F t x ∈ V := by
  classical
  let W : Set (ℝ × α) := (fun p : ℝ × α => F p.1 p.2) ⁻¹' V
  have hW : IsOpen W := hV.preimage hF
  have h_pt : ∀ t ∈ Set.Icc a b, ∃ δ > 0, Metric.ball (t, x₀) δ ⊆ W :=
    fun t ht => Metric.isOpen_iff.mp hW (t, x₀) (hsub t ht)
  let δ : ℝ → ℝ := fun t =>
    if ht : t ∈ Set.Icc a b then Classical.choose (h_pt t ht) else 1
  have hδ_pos : ∀ t ∈ Set.Icc a b, 0 < δ t := fun t ht => by
    dsimp [δ]
    rw [dite_eq_left ht]
    exact (Classical.choose_spec (h_pt t ht)).1
  have hδ_sub : ∀ t (ht : t ∈ Set.Icc a b), Metric.ball (t, x₀) (δ t) ⊆ W := fun t ht => by
    dsimp [δ]
    rw [dite_eq_left ht]
    exact (Classical.choose_spec (h_pt t ht)).2
  obtain ⟨u, hu_sub, hu_cover⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc a b)).elim_nhds_subcover
      (fun t => Metric.ball t (δ t)) (fun t ht => Metric.ball_mem_nhds t (hδ_pos t ht))
  have hu_ne : u.Nonempty := by
    have hc := hu_cover ⟨le_rfl, hab⟩
    rw [Set.mem_iUnion₂] at hc
    rcases hc with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  refine ⟨u.inf' hu_ne δ, (Finset.lt_inf'_iff hu_ne).mpr fun t ht => hδ_pos t (hu_sub t ht), ?_⟩
  intro t ht x hx
  have hc := hu_cover ht
  rw [Set.mem_iUnion₂] at hc
  rcases hc with ⟨t₀, ht₀_u, ht_ball⟩
  have h_pair : (t, x) ∈ Metric.ball (t₀, x₀) (δ t₀) := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp ht_ball)
      (lt_of_lt_of_le (Metric.mem_ball.mp hx) (Finset.inf'_le δ ht₀_u))
  exact hδ_sub t₀ (hu_sub t₀ ht₀_u) h_pair

private lemma exists_ball_dist_nonnegRealRay {w₀ : ℂ} (hw₀ : w₀ ∉ nonnegRealRay) :
    ∃ η > 0, ∀ w ∈ Metric.ball w₀ η, ∀ c : ℝ, 0 ≤ c → η ≤ ‖w - (c : ℂ)‖ := by
  by_cases him : w₀.im = 0
  · have hre : w₀.re < 0 := by
      by_contra h_nn
      push Not at h_nn
      exact hw₀ ⟨him, h_nn⟩
    let η : ℝ := (-w₀.re) / 3
    have hη_pos : 0 < η := by dsimp [η]; linarith
    refine ⟨η, hη_pos, fun w hw c hc => ?_⟩
    have hdiff : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
    have hnorm_lt : ‖w - w₀‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw_re_lt : w.re < -2 * η := by
      have h1 := abs_lt.mp (lt_of_le_of_lt hdiff hnorm_lt)
      dsimp [η] at h1 ⊢
      linarith
    have hle : η ≤ |(w - (c : ℂ)).re| := by
      rw [Complex.sub_re, Complex.ofReal_re]
      have hneg : w.re - c < -2 * η := by linarith
      rw [abs_of_neg (by linarith)]
      linarith
    exact hle.trans (Complex.abs_re_le_norm (w - (c : ℂ)))
  · let η : ℝ := |w₀.im| / 3
    have hη_pos : 0 < η := div_pos (abs_pos.mpr him) (by norm_num)
    refine ⟨η, hη_pos, fun w hw c hc => ?_⟩
    have hdiff : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
    have hnorm_lt : ‖w - w₀‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have h_abs_im : 2 * η < |w.im| := by
      have h1 := abs_sub_abs_le_abs_sub w₀.im w.im
      have h2 := abs_lt.mp (lt_of_le_of_lt hdiff hnorm_lt)
      have h3 : |w₀.im| - |w.im| < η := by
        have : |w₀.im - w.im| = |w.im - w₀.im| := abs_sub_comm w₀.im w.im
        linarith [h1, hdiff, hnorm_lt]
      dsimp [η] at h3 ⊢
      linarith
    have hle : η ≤ |(w - (c : ℂ)).im| := by
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      linarith
    exact hle.trans (Complex.abs_im_le_norm (w - (c : ℂ)))

theorem isOpen_invariantAlgSet3 : IsOpen invariantAlgSet3 := by
  rw [Metric.isOpen_iff]
  intro W₀ hW₀
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_ball_dist_nonnegRealRay hW₀.1
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := exists_ball_dist_nonnegRealRay hW₀.2.1
  let η : ℝ := min η₀ η₁
  have hη_pos : 0 < η := lt_min hη₀_pos hη₁_pos
  let δ₀ : ℝ := min 1 η
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one hη_pos
  have hball_ray : ∀ W ∈ Metric.ball W₀ δ₀, ∀ c : ℝ, 0 ≤ c →
      η ≤ ‖W 0 - (c : ℂ)‖ ∧ η ≤ ‖W 1 - (c : ℂ)‖ := by
    intro W hW c hc
    have hW_lt : ‖W - W₀‖ < δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hW
    have hW0_ball : W 0 ∈ Metric.ball (W₀ 0) η₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_pi_norm (W - W₀) 0)
        (hW_lt.trans_le ((min_le_right 1 η).trans (min_le_left η₀ η₁)))
    have hW1_ball : W 1 ∈ Metric.ball (W₀ 1) η₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_le_of_lt (norm_le_pi_norm (W - W₀) 1)
        (hW_lt.trans_le ((min_le_right 1 η).trans (min_le_right η₀ η₁)))
    exact ⟨(min_le_left η₀ η₁).trans (hη₀ (W 0) hW0_ball c hc),
      (min_le_right η₀ η₁).trans (hη₁ (W 1) hW1_ball c hc)⟩
  let M₀ : ℝ := ‖W₀ 0‖ + 1
  let M₁ : ℝ := ‖W₀ 1‖ + 1
  let M_B : ℝ := ‖W₀ 2 - W₀ 0 - W₀ 1‖ + 3
  have hM₀_nn : 0 ≤ M₀ := by positivity
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hMB_nn : 0 ≤ M_B := by positivity
  have h_bounds : ∀ W ∈ Metric.ball W₀ δ₀,
      η ≤ ‖W 0‖ ∧ η ≤ ‖W 1‖ ∧ ‖W 0‖ ≤ M₀ ∧ ‖W 1‖ ≤ M₁ ∧ ‖W 2 - W 0 - W 1‖ ≤ M_B := by
    intro W hW
    have hW_lt : ‖W - W₀‖ < δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hW
    have h_lt1 : ‖W - W₀‖ < 1 := hW_lt.trans_le (min_le_left 1 η)
    have hray0 := hball_ray W hW 0 le_rfl
    have h0 : ‖W 0‖ ≤ M₀ := by
      have htri := norm_le_norm_add_norm_sub' (W 0) (W₀ 0)
      have h0d : ‖W 0 - W₀ 0‖ < 1 := (norm_le_pi_norm (W - W₀) 0).trans_lt h_lt1
      linarith
    have h1 : ‖W 1‖ ≤ M₁ := by
      have htri := norm_le_norm_add_norm_sub' (W 1) (W₀ 1)
      have h1d : ‖W 1 - W₀ 1‖ < 1 := (norm_le_pi_norm (W - W₀) 1).trans_lt h_lt1
      linarith
    have hB : ‖W 2 - W 0 - W 1‖ ≤ M_B := by
      have h_eq : W 2 - W 0 - W 1 =
          (W₀ 2 - W₀ 0 - W₀ 1) + ((W 2 - W₀ 2) - (W 0 - W₀ 0) - (W 1 - W₀ 1)) := by ring
      rw [h_eq]
      have h2d : ‖W 2 - W₀ 2‖ < 1 := (norm_le_pi_norm (W - W₀) 2).trans_lt h_lt1
      have h0d : ‖W 0 - W₀ 0‖ < 1 := (norm_le_pi_norm (W - W₀) 0).trans_lt h_lt1
      have h1d : ‖W 1 - W₀ 1‖ < 1 := (norm_le_pi_norm (W - W₀) 1).trans_lt h_lt1
      calc ‖(W₀ 2 - W₀ 0 - W₀ 1) + ((W 2 - W₀ 2) - (W 0 - W₀ 0) - (W 1 - W₀ 1))‖
          ≤ ‖W₀ 2 - W₀ 0 - W₀ 1‖ + ‖(W 2 - W₀ 2) - (W 0 - W₀ 0) - (W 1 - W₀ 1)‖ :=
            norm_add_le _ _
        _ ≤ ‖W₀ 2 - W₀ 0 - W₀ 1‖ +
              (‖(W 2 - W₀ 2) - (W 0 - W₀ 0)‖ + ‖W 1 - W₀ 1‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖W₀ 2 - W₀ 0 - W₀ 1‖ +
              ((‖W 2 - W₀ 2‖ + ‖W 0 - W₀ 0‖) + ‖W 1 - W₀ 1‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ M_B := by dsimp [M_B]; linarith
    refine ⟨by simpa using hray0.1, by simpa using hray0.2, h0, h1, hB⟩
  let R_hi : ℝ := M_B + M₀ * M₁ + 1
  let R_lo : ℝ := η ^ 2 / (R_hi + M_B + 1)
  have hR_hi_pos : 0 < R_hi := by dsimp [R_hi]; positivity
  have hR_lo_pos : 0 < R_lo := div_pos (sq_pos_of_pos hη_pos) (by positivity)
  have hR_le : R_lo ≤ R_hi := by
    have h01 : η ^ 2 ≤ M₀ * M₁ := by
      have h0 := (h_bounds W₀ (Metric.mem_ball_self hδ₀_pos)).1
      have h1 := (h_bounds W₀ (Metric.mem_ball_self hδ₀_pos)).2.1
      have h2 := (h_bounds W₀ (Metric.mem_ball_self hδ₀_pos)).2.2.1
      have h3 := (h_bounds W₀ (Metric.mem_ball_self hδ₀_pos)).2.2.2.1
      nlinarith [hη_pos]
    dsimp [R_lo]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hR_hi_pos, hMB_nn]
  let F_kw : ℝ → (Fin 3 → ℂ) → ℂ := fun r W => kallenWightmanPoly (W 0) (W 1) (W 2) r
  have hF_kw_cont : Continuous (fun p : ℝ × (Fin 3 → ℂ) => F_kw p.1 p.2) := by
    refine (((Complex.continuous_ofReal.comp continuous_fst).pow 2).add ?_).add ?_
    · exact (Complex.continuous_ofReal.comp continuous_fst).mul
        (((continuous_apply 0).comp continuous_snd).add
          ((continuous_apply 1).comp continuous_snd) |>.sub
          ((continuous_apply 2).comp continuous_snd))
    · exact ((continuous_apply 0).comp continuous_snd).mul
        ((continuous_apply 1).comp continuous_snd)
  obtain ⟨δ_r, hδ_r_pos, hδ_r_sub⟩ := exists_ball_Icc_mem_open hR_le hF_kw_cont
    isOpen_compl_singleton (fun r hr => hW₀.2.2.2 r (lt_of_lt_of_le hR_lo_pos hr.1))
  let s_lo : ℝ := min 1 (η / (2 * (M₀ + M_B + 1)))
  let s_hi : ℝ := max 1 (2 * (M_B + M₁ + 1) / η)
  have hs_lo_pos : 0 < s_lo := lt_min zero_lt_one (div_pos hη_pos (by positivity))
  have hs_hi_ge1 : 1 ≤ s_hi := le_max_left _ _
  have hs_le : s_lo ≤ s_hi := (min_le_left _ _).trans hs_hi_ge1
  let F_ray : ℝ → (Fin 3 → ℂ) → ℂ :=
    fun s W => (s : ℂ) ^ 2 * W 0 + (s : ℂ) * (W 2 - W 0 - W 1) + W 1
  have hF_ray_cont : Continuous (fun p : ℝ × (Fin 3 → ℂ) => F_ray p.1 p.2) := by
    refine ((((Complex.continuous_ofReal.comp continuous_fst).pow 2).mul
      ((continuous_apply 0).comp continuous_snd)).add ?_).add
      ((continuous_apply 1).comp continuous_snd)
    exact (Complex.continuous_ofReal.comp continuous_fst).mul
      ((((continuous_apply 2).comp continuous_snd).sub
        ((continuous_apply 0).comp continuous_snd)).sub
        ((continuous_apply 1).comp continuous_snd))
  obtain ⟨δ_s, hδ_s_pos, hδ_s_sub⟩ := exists_ball_Icc_mem_open hs_le hF_ray_cont
    isOpen_compl_nonnegRealRay (fun s hs => hW₀.2.2.1 s (lt_of_lt_of_le hs_lo_pos hs.1))
  refine ⟨min δ₀ (min δ_r δ_s), lt_min hδ₀_pos (lt_min hδ_r_pos hδ_s_pos), fun W hW => ?_⟩
  have hW_0 : W ∈ Metric.ball W₀ δ₀ := Metric.ball_subset_ball (min_le_left _ _) hW
  have hW_r : W ∈ Metric.ball W₀ δ_r :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hW
  have hW_s : W ∈ Metric.ball W₀ δ_s :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hW
  obtain ⟨hW_0_lb, hW_1_lb, hW_0_ub, hW_1_ub, hW_B_ub⟩ := h_bounds W hW_0
  refine ⟨?_, ?_, fun s hs => ?_, fun r hr => ?_⟩
  · intro h0
    have := (hball_ray W hW_0 (W 0).re h0.2).1
    have hnorm0 : ‖W 0 - ((W 0).re : ℂ)‖ = 0 := by
      have : W 0 = ((W 0).re : ℂ) := Complex.ext rfl (by simp [h0.1])
      rw [← this, sub_self, norm_zero]
    linarith
  · intro h0
    have := (hball_ray W hW_0 (W 1).re h0.2).2
    have hnorm0 : ‖W 1 - ((W 1).re : ℂ)‖ = 0 := by
      have : W 1 = ((W 1).re : ℂ) := Complex.ext rfl (by simp [h0.1])
      rw [← this, sub_self, norm_zero]
    linarith
  · rcases lt_or_ge s s_lo with hs_small | hs_ge
    · intro hray
      let c : ℝ := (F_ray s W).re
      have hc_nn : 0 ≤ c := hray.2
      have hFc : F_ray s W = (c : ℂ) := Complex.ext rfl (by simpa [F_ray] using hray.1)
      have h_sub : W 1 - (c : ℂ) = -((s : ℂ) ^ 2 * W 0 + (s : ℂ) * (W 2 - W 0 - W 1)) := by
        dsimp [F_ray] at hFc
        linear_combination hFc
      have hs1 : s ≤ 1 := hs_small.le.trans (min_le_left _ _)
      have hs_sq_le : s ^ 2 ≤ s := by nlinarith [hs]
      have h_bound : ‖W 1 - (c : ℂ)‖ ≤ s * (M₀ + M_B) := by
        rw [h_sub, norm_neg]
        calc ‖(s : ℂ) ^ 2 * W 0 + (s : ℂ) * (W 2 - W 0 - W 1)‖
            ≤ ‖(s : ℂ) ^ 2 * W 0‖ + ‖(s : ℂ) * (W 2 - W 0 - W 1)‖ := norm_add_le _ _
          _ = s ^ 2 * ‖W 0‖ + s * ‖W 2 - W 0 - W 1‖ := by
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
          _ ≤ s * M₀ + s * M_B := by
              have h1 : s ^ 2 * ‖W 0‖ ≤ s * M₀ :=
                mul_le_mul hs_sq_le hW_0_ub (norm_nonneg _) hs.le
              have h2 : s * ‖W 2 - W 0 - W 1‖ ≤ s * M_B :=
                mul_le_mul_of_nonneg_left hW_B_ub hs.le
              linarith
          _ = s * (M₀ + M_B) := by ring
      have h_lt_half : s * (M₀ + M_B) < η / 2 := by
        have hs_lt_div : s < η / (2 * (M₀ + M_B + 1)) :=
          hs_small.trans_le (min_le_right _ _)
        have hm_lt : s * (M₀ + M_B) ≤ s * (M₀ + M_B + 1) := by nlinarith [hs]
        have hm_pos : 0 < M₀ + M_B + 1 := by positivity
        have hmul : s * (M₀ + M_B + 1) < η / 2 := by
          have := (lt_div_iff₀ (by positivity : 0 < 2 * (M₀ + M_B + 1))).mp hs_lt_div
          linarith
        linarith
      have h_eta := (hball_ray W hW_0 c hc_nn).2
      linarith
    · rcases le_or_gt s s_hi with hs_le_hi | hs_large
      · exact hδ_s_sub s ⟨hs_ge, hs_le_hi⟩ W hW_s
      · intro hray
        let c : ℝ := (F_ray s W).re
        have hc_nn : 0 ≤ c := hray.2
        have hFc : F_ray s W = (c : ℂ) := Complex.ext rfl (by simpa [F_ray] using hray.1)
        have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
        have h_sub : W 0 - ((c / s ^ 2 : ℝ) : ℂ) =
            -((s : ℂ)⁻¹ * (W 2 - W 0 - W 1) + ((s : ℂ) ^ 2)⁻¹ * W 1) := by
          dsimp [F_ray] at hFc
          have hc_eq : ((c / s ^ 2 : ℝ) : ℂ) = (c : ℂ) / (s : ℂ) ^ 2 := by push_cast; rfl
          rw [hc_eq]
          field_simp [hs_ne]
          linear_combination hFc
        have hs_ge1 : 1 ≤ s := hs_hi_ge1.trans hs_large.le
        have h_inv_sq : (s ^ 2)⁻¹ ≤ s⁻¹ := by
          rw [inv_le_inv₀ (sq_pos_of_pos hs) hs]
          nlinarith
        have h_bound : ‖W 0 - ((c / s ^ 2 : ℝ) : ℂ)‖ ≤ s⁻¹ * (M_B + M₁) := by
          rw [h_sub, norm_neg]
          calc ‖(s : ℂ)⁻¹ * (W 2 - W 0 - W 1) + ((s : ℂ) ^ 2)⁻¹ * W 1‖
              ≤ ‖(s : ℂ)⁻¹ * (W 2 - W 0 - W 1)‖ + ‖((s : ℂ) ^ 2)⁻¹ * W 1‖ := norm_add_le _ _
            _ = s⁻¹ * ‖W 2 - W 0 - W 1‖ + (s ^ 2)⁻¹ * ‖W 1‖ := by
                rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow,
                  Complex.norm_real, Real.norm_of_nonneg hs.le]
            _ ≤ s⁻¹ * M_B + s⁻¹ * M₁ := by
                have h1 : s⁻¹ * ‖W 2 - W 0 - W 1‖ ≤ s⁻¹ * M_B :=
                  mul_le_mul_of_nonneg_left hW_B_ub (inv_nonneg.mpr hs.le)
                have h2 : (s ^ 2)⁻¹ * ‖W 1‖ ≤ s⁻¹ * M₁ :=
                  mul_le_mul h_inv_sq hW_1_ub (norm_nonneg _) (inv_nonneg.mpr hs.le)
                linarith
            _ = s⁻¹ * (M_B + M₁) := by ring
        have hs_gt_div : 2 * (M_B + M₁ + 1) / η < s := (le_max_right _ _).trans_lt hs_large
        have h_inv_lt : s⁻¹ * (M_B + M₁) < η / 2 := by
          have h1 : 2 * (M_B + M₁ + 1) < s * η := (div_lt_iff₀ hη_pos).mp hs_gt_div
          have h2 : M_B + M₁ < s * (η / 2) := by linarith
          have h3 := (div_lt_iff₀' hs).mpr h2
          simpa [div_eq_inv_mul] using h3
        have h_eta := (hball_ray W hW_0 (c / s ^ 2) (div_nonneg hc_nn (sq_nonneg s))).1
        linarith
  · intro h_kw0
    have hr_le_hi : r ≤ R_hi := by
      by_contra h_gt
      push Not at h_gt
      have h_sq_eq : (r : ℂ) ^ 2 = -(r : ℂ) * (W 0 + W 1 - W 2) - W 0 * W 1 := by
        dsimp [kallenWightmanPoly] at h_kw0
        linear_combination h_kw0
      have hr2_le : r ^ 2 ≤ r * M_B + M₀ * M₁ := by
        have hnorm : ‖(r : ℂ) ^ 2‖ = r ^ 2 := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
        calc r ^ 2 = ‖-(r : ℂ) * (W 0 + W 1 - W 2) - W 0 * W 1‖ := by rw [← hnorm, h_sq_eq]
          _ ≤ ‖-(r : ℂ) * (W 0 + W 1 - W 2)‖ + ‖W 0 * W 1‖ := norm_sub_le _ _
          _ = r * ‖W 2 - W 0 - W 1‖ + ‖W 0‖ * ‖W 1‖ := by
              rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_mul]
              have : ‖W 0 + W 1 - W 2‖ = ‖W 2 - W 0 - W 1‖ := by
                rw [← norm_neg (W 2 - W 0 - W 1)]
                congr 1
                ring
              rw [this]
          _ ≤ r * M_B + M₀ * M₁ := by
              gcongr
      have hr_gt1 : 1 < r := by
        have h_one : 1 ≤ R_hi := by
          dsimp [R_hi]
          nlinarith [hMB_nn, hM₀_nn, hM₁_nn]
        exact lt_of_le_of_lt h_one h_gt
      have h_mul : r * M_B + M₀ * M₁ < r ^ 2 := by
        have h1 : M_B + M₀ * M₁ + 1 < r := h_gt
        have h2 : r * M_B + M₀ * M₁ ≤ r * (M_B + M₀ * M₁) :=
          by nlinarith [hr_gt1, mul_nonneg hM₀_nn hM₁_nn]
        have h3 : r * (M_B + M₀ * M₁) < r * r := by nlinarith [hr, h1]
        nlinarith
      linarith
    have hr_ge_lo : R_lo ≤ r := by
      have h_eq : W 0 * W 1 = -(r : ℂ) * ((r : ℂ) - (W 2 - W 0 - W 1)) := by
        dsimp [kallenWightmanPoly] at h_kw0
        linear_combination h_kw0
      have hη2_le : η ^ 2 ≤ r * (R_hi + M_B) := by
        have h01 : η ^ 2 ≤ ‖W 0‖ * ‖W 1‖ := by
          rw [sq]
          exact mul_le_mul hW_0_lb hW_1_lb hη_pos.le (norm_nonneg _)
        calc η ^ 2 ≤ ‖W 0 * W 1‖ := by rw [norm_mul]; exact h01
          _ = ‖-(r : ℂ) * ((r : ℂ) - (W 2 - W 0 - W 1))‖ := by rw [h_eq]
          _ = r * ‖(r : ℂ) - (W 2 - W 0 - W 1)‖ := by
              rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
          _ ≤ r * (r + M_B) := by
              refine mul_le_mul_of_nonneg_left ?_ hr.le
              calc ‖(r : ℂ) - (W 2 - W 0 - W 1)‖
                  ≤ ‖(r : ℂ)‖ + ‖W 2 - W 0 - W 1‖ := norm_sub_le _ _
                _ ≤ r + M_B := by
                    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
                    linarith [hW_B_ub]
          _ ≤ r * (R_hi + M_B) := by nlinarith [hr]
      dsimp [R_lo]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hr, hη_pos]
    exact hδ_r_sub r ⟨hr_ge_lo, hr_le_hi⟩ W hW_r h_kw0

def cutArg (w : ℂ) : ℝ :=
  Complex.arg (-w)

lemma ne_zero_of_notMem_nonnegRealRay {w : ℂ} (hw : w ∉ nonnegRealRay) : w ≠ 0 :=
  fun h => hw ⟨by rw [h, Complex.zero_im], by rw [h, Complex.zero_re]⟩

lemma notMem_nonnegRealRay_iff_neg_mem_slitPlane {w : ℂ} :
    w ∉ nonnegRealRay ↔ -w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  constructor
  · intro hw
    by_cases him : w.im = 0
    · left
      by_contra h_le
      push Not at h_le
      exact hw ⟨him, by simpa using h_le⟩
    · right
      simpa using him
  · intro hslit hray
    rcases hslit with hre | him
    · have : (-w).re ≤ 0 := by simpa using hray.2
      linarith
    · exact him (by simpa using hray.1)

lemma cutArg_mem_Ioo {w : ℂ} (hw : w ∉ nonnegRealRay) :
    cutArg w ∈ Set.Ioo (-Real.pi) Real.pi := by
  have hslit := notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp hw
  refine ⟨Complex.neg_pi_lt_arg (-w), ?_⟩
  exact lt_of_le_of_ne (Complex.arg_le_pi (-w)) (Complex.slitPlane_arg_ne_pi hslit)

lemma continuousAt_cutArg {w : ℂ} (hw : w ∉ nonnegRealRay) :
    ContinuousAt cutArg w :=
  (Complex.continuousAt_arg (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp hw)).comp
    continuous_neg.continuousAt

lemma norm_mul_exp_cutArg (w : ℂ) :
    (‖w‖ : ℂ) * Complex.exp ((cutArg w : ℂ) * Complex.I) = -w := by
  have h := Complex.norm_mul_exp_arg_mul_I (-w)
  simpa [cutArg, norm_neg] using h

lemma eq_neg_norm_mul_exp_cutArg (w : ℂ) :
    w = -((‖w‖ : ℂ) * Complex.exp ((cutArg w : ℂ) * Complex.I)) := by
  rw [norm_mul_exp_cutArg w, neg_neg]

lemma arg_of_neg_im_pos {ζ : ℂ} (hζ : 0 < -ζ.im) :
    Complex.arg ζ ∈ Set.Ioo (-Real.pi) 0 := by
  refine ⟨Complex.neg_pi_lt_arg ζ, ?_⟩
  by_contra h_nn
  push Not at h_nn
  have h_le_pi : Complex.arg ζ ≤ Real.pi := Complex.arg_le_pi ζ
  have h_eq := Complex.norm_mul_exp_arg_mul_I ζ
  have him : ζ.im = ‖ζ‖ * Real.sin (Complex.arg ζ) := by
    have hi := congrArg Complex.im h_eq
    simp only [Complex.exp_ofReal_mul_I, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, add_zero, mul_zero,
      zero_add, mul_one] at hi
    exact hi.symm
  have hsin_nn : 0 ≤ Real.sin (Complex.arg ζ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h_nn h_le_pi
  have him_nn : 0 ≤ ζ.im := by rw [him]; exact mul_nonneg (norm_nonneg _) hsin_nn
  linarith

lemma cutArg_neg_mul_of_Ioo {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    cutArg (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = θ := by
  have hneg : -(-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := neg_neg _
  dsimp [cutArg]
  rw [hneg]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hcexp_arg : (Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
    rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
  have hmul_mem : ((r : ℂ).arg + (Complex.exp ((θ : ℂ) * Complex.I)).arg) ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add, hcexp_arg]
    exact ⟨hθ.1, hθ.2.le⟩
  rw [Complex.arg_mul hr_ne (Complex.exp_ne_zero _) hmul_mem,
    Complex.arg_ofReal_of_nonneg hr.le, zero_add, hcexp_arg]

lemma cutArg_prod_of_neg_im {ζ₁ ζ₂ : ℂ} (hζ₁ : 0 < -ζ₁.im) (hζ₂ : 0 < -ζ₂.im) :
    cutArg (ζ₁ * ζ₂) = Real.pi + Complex.arg ζ₁ + Complex.arg ζ₂ := by
  have h1 := arg_of_neg_im_pos hζ₁
  have h2 := arg_of_neg_im_pos hζ₂
  have hζ₁_ne : ζ₁ ≠ 0 := fun h => by
    rw [h, Complex.zero_im, neg_zero] at hζ₁
    exact lt_irrefl 0 hζ₁
  have hζ₂_ne : ζ₂ ≠ 0 := fun h => by
    rw [h, Complex.zero_im, neg_zero] at hζ₂
    exact lt_irrefl 0 hζ₂
  have h_e1 : (‖ζ₁‖ : ℂ) * Complex.exp ((Complex.arg ζ₁ : ℂ) * Complex.I) = ζ₁ :=
    Complex.norm_mul_exp_arg_mul_I ζ₁
  have h_e2 : (‖ζ₂‖ : ℂ) * Complex.exp ((Complex.arg ζ₂ : ℂ) * Complex.I) = ζ₂ :=
    Complex.norm_mul_exp_arg_mul_I ζ₂
  have h_pi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have h_prod : ζ₁ * ζ₂ =
      -(((‖ζ₁‖ * ‖ζ₂‖ : ℝ) : ℂ) *
        Complex.exp (((Real.pi + Complex.arg ζ₁ + Complex.arg ζ₂ : ℝ) : ℂ) * Complex.I)) := by
    calc ζ₁ * ζ₂
        = ((‖ζ₁‖ : ℂ) * Complex.exp ((Complex.arg ζ₁ : ℂ) * Complex.I)) *
            ((‖ζ₂‖ : ℂ) * Complex.exp ((Complex.arg ζ₂ : ℂ) * Complex.I)) := by rw [h_e1, h_e2]
      _ = -(-1 * ((‖ζ₁‖ * ‖ζ₂‖ : ℝ) : ℂ) *
            (Complex.exp ((Complex.arg ζ₁ : ℂ) * Complex.I) *
              Complex.exp ((Complex.arg ζ₂ : ℂ) * Complex.I))) := by push_cast; ring
      _ = -(((‖ζ₁‖ * ‖ζ₂‖ : ℝ) : ℂ) *
            (Complex.exp ((Real.pi : ℂ) * Complex.I) *
              (Complex.exp ((Complex.arg ζ₁ : ℂ) * Complex.I) *
                Complex.exp ((Complex.arg ζ₂ : ℂ) * Complex.I)))) := by rw [h_pi]; ring
      _ = -(((‖ζ₁‖ * ‖ζ₂‖ : ℝ) : ℂ) *
            Complex.exp (((Real.pi + Complex.arg ζ₁ + Complex.arg ζ₂ : ℝ) : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          have h_exp : (Real.pi : ℂ) * Complex.I + ((Complex.arg ζ₁ : ℂ) * Complex.I +
              (Complex.arg ζ₂ : ℂ) * Complex.I) =
              ((Real.pi + Complex.arg ζ₁ + Complex.arg ζ₂ : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [h_exp]
  rw [h_prod]
  refine cutArg_neg_mul_of_Ioo (mul_pos (norm_pos_iff.mpr hζ₁_ne) (norm_pos_iff.mpr hζ₂_ne)) ?_
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

def kwRootCond3 (W : Fin 3 → ℂ) : Prop :=
  ∃ r₁ r₂ : ℂ,
    r₁ + r₂ = W 2 - W 0 - W 1 ∧ r₁ * r₂ = W 0 * W 1 ∧
    r₁ ∉ nonnegRealRay ∧ r₂ ∉ nonnegRealRay ∧
    cutArg (W 0) + cutArg (W 1) = cutArg r₁ + cutArg r₂ ∧
    |cutArg (W 0) - cutArg r₁| < Real.pi ∧ |cutArg (W 0) - cutArg r₂| < Real.pi ∧
    |cutArg (W 1) - cutArg r₁| < Real.pi ∧ |cutArg (W 1) - cutArg r₂| < Real.pi

lemma kwRootCond3_basePointInv3 : kwRootCond3 basePointInv3 := by
  refine ⟨-1, -1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [basePointInv3_apply_zero, basePointInv3_apply_one, basePointInv3_apply_two]; ring
  · rw [basePointInv3_apply_zero, basePointInv3_apply_one]
  · rintro ⟨_, hre⟩; norm_num at hre
  · rintro ⟨_, hre⟩; norm_num at hre
  · rw [basePointInv3_apply_zero, basePointInv3_apply_one]
  · rw [basePointInv3_apply_zero, sub_self, abs_zero]; exact Real.pi_pos
  · rw [basePointInv3_apply_zero, sub_self, abs_zero]; exact Real.pi_pos
  · rw [basePointInv3_apply_one, sub_self, abs_zero]; exact Real.pi_pos
  · rw [basePointInv3_apply_one, sub_self, abs_zero]; exact Real.pi_pos

lemma kwRootCond3_of_mem_invariantTube11D3 {W : Fin 3 → ℂ} (hW : W ∈ invariantTube11D3) :
    kwRootCond3 W := by
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  let r₁ : ℂ := ζ₁ * ξ₂
  let r₂ : ℂ := ζ₂ * ξ₁
  have h_not_ray : ∀ a b : ℂ, 0 < -a.im → 0 < -b.im → a * b ∉ nonnegRealRay := by
    intro a b ha hb hray
    have hy₁ : 0 < -a.im := ha
    have hy₂ : 0 < -b.im := hb
    have him : (a * b).im = a.re * b.im + a.im * b.re := Complex.mul_im a b
    have hre : (a * b).re = a.re * b.re - a.im * b.im := Complex.mul_re a b
    have h_eq0 : a.re * b.im + a.im * b.re = 0 := by linarith [him, hray.1]
    have h_neg : a.im * b.im * (a.re * b.re - a.im * b.im) < 0 := by
      have hsq1 : 0 ≤ (a.im * b.re) ^ 2 := sq_nonneg _
      have hsq2 : 0 < (a.im * b.im) ^ 2 := by
        have him2_eq : (a.im * b.im) ^ 2 = ((-a.im) * (-b.im)) ^ 2 := by ring
        rw [him2_eq]
        exact sq_pos_of_pos (mul_pos hy₁ hy₂)
      have h_id : a.im * b.im * (a.re * b.re - a.im * b.im) =
          (a.re * b.im) * (a.im * b.re) - (a.im * b.im) ^ 2 := by ring
      have h_mul : (a.re * b.im) * (a.im * b.re) = -(a.im * b.re) ^ 2 := by
        linear_combination (a.im * b.re) * h_eq0
      linarith [h_id, h_mul, hsq1, hsq2]
    have h_pos_im : 0 < a.im * b.im := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    nlinarith [hre, hray.2, h_pos_im, h_neg]
  refine ⟨r₁, r₂, ?_, ?_, h_not_ray ζ₁ ξ₂ hζ₁ hξ₂, h_not_ray ζ₂ ξ₁ hζ₂ hξ₁, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [r₁, r₂]; rw [hW0, hW1, hW2]; ring
  · dsimp [r₁, r₂]; rw [hW0, hW1]; ring
  · rw [hW0, hW1]
    dsimp [r₁, r₂]
    rw [cutArg_prod_of_neg_im hζ₁ hζ₂, cutArg_prod_of_neg_im hξ₁ hξ₂,
      cutArg_prod_of_neg_im hζ₁ hξ₂, cutArg_prod_of_neg_im hζ₂ hξ₁]
    ring
  · rw [hW0]
    dsimp [r₁]
    rw [cutArg_prod_of_neg_im hζ₁ hζ₂, cutArg_prod_of_neg_im hζ₁ hξ₂]
    have hb2 := arg_of_neg_im_pos hζ₂
    have hx2 := arg_of_neg_im_pos hξ₂
    rw [abs_lt]
    constructor <;> linarith [hb2.1, hb2.2, hx2.1, hx2.2]
  · rw [hW0]
    dsimp [r₂]
    rw [cutArg_prod_of_neg_im hζ₁ hζ₂, cutArg_prod_of_neg_im hζ₂ hξ₁]
    have ha1 := arg_of_neg_im_pos hζ₁
    have hx1 := arg_of_neg_im_pos hξ₁
    rw [abs_lt]
    constructor <;> linarith [ha1.1, ha1.2, hx1.1, hx1.2]
  · rw [hW1]
    dsimp [r₁]
    rw [cutArg_prod_of_neg_im hξ₁ hξ₂, cutArg_prod_of_neg_im hζ₁ hξ₂]
    have ha1 := arg_of_neg_im_pos hζ₁
    have hx1 := arg_of_neg_im_pos hξ₁
    rw [abs_lt]
    constructor <;> linarith [ha1.1, ha1.2, hx1.1, hx1.2]
  · rw [hW1]
    dsimp [r₂]
    rw [cutArg_prod_of_neg_im hξ₁ hξ₂, cutArg_prod_of_neg_im hζ₂ hξ₁]
    have hb2 := arg_of_neg_im_pos hζ₂
    have hx2 := arg_of_neg_im_pos hξ₂
    rw [abs_lt]
    constructor <;> linarith [hb2.1, hb2.2, hx2.1, hx2.2]

lemma root_pair_mem_compl_nonnegRealRay_of_invariantAlgSet3 {W : Fin 3 → ℂ}
    (hW : W ∈ invariantAlgSet3) {r₁ r₂ : ℂ}
    (hsum : r₁ + r₂ = W 2 - W 0 - W 1) (hprod : r₁ * r₂ = W 0 * W 1) :
    r₁ ∉ nonnegRealRay ∧ r₂ ∉ nonnegRealRay := by
  have hne0 : W 0 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW.1
  have hne1 : W 1 ≠ 0 := ne_zero_of_notMem_nonnegRealRay hW.2.1
  have h_one : ∀ r s : ℂ, r + s = W 2 - W 0 - W 1 → r * s = W 0 * W 1 →
      r ∉ nonnegRealRay := by
    intro r s hrs hrp ⟨him, hre⟩
    have hr_eq : r = (r.re : ℂ) := Complex.ext rfl (by simpa using him)
    rcases eq_or_lt_of_le hre with h0 | hr_pos
    · have hr0 : r = 0 := by rw [hr_eq, ← h0]; simp
      have hmul0 : W 0 * W 1 = 0 := by rw [← hrp, hr0, zero_mul]
      exact mul_ne_zero hne0 hne1 hmul0
    · have hkw' : kallenWightmanPoly (W 0) (W 1) (W 2) r.re =
          ((r.re : ℂ) - r) * ((r.re : ℂ) - s) := by
        dsimp [kallenWightmanPoly]
        linear_combination (r.re : ℂ) * hrs - hrp
      have h0 : ((r.re : ℂ) - r) * ((r.re : ℂ) - s) = 0 := by rw [← hr_eq, sub_self, zero_mul]
      exact hW.2.2.2 r.re hr_pos (hkw'.trans h0)
  exact ⟨h_one r₁ r₂ hsum hprod,
    h_one r₂ r₁ (by linear_combination hsum) (by linear_combination hprod)⟩

lemma exists_root_pair_of_poly {W : Fin 3 → ℂ} :
    ∃ r₁ r₂ : ℂ, r₁ + r₂ = W 2 - W 0 - W 1 ∧ r₁ * r₂ = W 0 * W 1 := by
  let B : ℂ := W 2 - W 0 - W 1
  let C : ℂ := W 0 * W 1
  obtain ⟨δ, hδ⟩ := complex_exists_sq (B ^ 2 - 4 * C)
  refine ⟨(B + δ) / 2, (B - δ) / 2, by ring, ?_⟩
  calc ((B + δ) / 2) * ((B - δ) / 2) = (B ^ 2 - δ ^ 2) / 4 := by ring
    _ = (B ^ 2 - (B ^ 2 - 4 * C)) / 4 := by rw [hδ]
    _ = C := by ring

lemma root_pair_unordered_eq {B C r₁ r₂ s₁ s₂ : ℂ}
    (hr_sum : r₁ + r₂ = B) (hr_prod : r₁ * r₂ = C)
    (hs_sum : s₁ + s₂ = B) (hs_prod : s₁ * s₂ = C) :
    (s₁ = r₁ ∧ s₂ = r₂) ∨ (s₁ = r₂ ∧ s₂ = r₁) := by
  have hmul : (s₁ - r₁) * (s₁ - r₂) = 0 := by
    calc (s₁ - r₁) * (s₁ - r₂) = s₁ ^ 2 - (r₁ + r₂) * s₁ + r₁ * r₂ := by ring
      _ = s₁ ^ 2 - (s₁ + s₂) * s₁ + s₁ * s₂ := by rw [hr_sum, hr_prod, hs_sum, hs_prod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hmul with h1 | h2
  · have hs1 : s₁ = r₁ := sub_eq_zero.mp h1
    exact Or.inl ⟨hs1, by linear_combination hs_sum - hr_sum - hs1⟩
  · have hs1 : s₁ = r₂ := sub_eq_zero.mp h2
    exact Or.inr ⟨hs1, by linear_combination hs_sum - hr_sum - hs1⟩

lemma exp_real_mul_I_im_pos {θ : ℝ} (hθ0 : 0 < θ) (hθpi : θ < Real.pi) :
    0 < -(Complex.exp (-(θ : ℂ) * Complex.I)).im := by
  have him : (Complex.exp (-(θ : ℂ) * Complex.I)).im = Real.sin (-θ) := by
    have h := congrArg Complex.im (Complex.exp_ofReal_mul_I (-θ))
    simp only [Complex.ofReal_neg, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one] at h
    simpa [neg_mul] using h
  rw [him, Real.sin_neg, neg_neg]
  exact Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi

lemma neg_norm_mul_exp_neg_sub_pi (w : ℂ) {t : ℝ}
    (ht : t = Real.pi - cutArg w) :
    (‖w‖ : ℂ) * Complex.exp (-(t : ℂ) * Complex.I) = w := by
  rw [ht]
  have hexp : Complex.exp (-((Real.pi - cutArg w : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((cutArg w : ℂ) * Complex.I) * Complex.exp (-(Real.pi : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h_neg_pi : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [hexp, h_neg_pi, mul_neg_one, mul_neg, norm_mul_exp_cutArg w, neg_neg]


end

end QFT
