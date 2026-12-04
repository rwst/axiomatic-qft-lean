import Math.SCV.HolomorphicExtension
import Math.SCV.DistributionEOW
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Complex.Liouville
import Math.SCV.Frechet.Basic

open scoped Topology BigOperators
open Filter
namespace QFT
noncomputable section

private lemma dist_sub_zero_eq {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (a b : HoloSpace U) : dist (a - b) 0 = dist a b := by
  change holoDist U (a - b) 0 = holoDist U a b
  have hsub : (a - b) - 0 = a - b := sub_zero (a - b)
  dsimp [holoDist]
  rw [hsub]

private structure BanachStep {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hExt : IsHolomorphicExtensionDomainC D Ω)
    (n₀ : ℕ) (δ_fn : ℕ → ℝ) (g₀ : HoloSpace ⟨D, hD_open⟩) (k : ℕ) where
  inc : HoloSpace ⟨Ω, hExt.1⟩
  sum : HoloSpace ⟨Ω, hExt.1⟩
  rem : HoloSpace ⟨D, hD_open⟩
  h_inc : seminormK ⟨Ω, hExt.1⟩ (n₀ + 1 + k) inc ≤ (1 / 2 : ℝ) ^ (n₀ + 1 + k)
  h_rem : rem ∈ Metric.ball (0 : HoloSpace ⟨D, hD_open⟩) (δ_fn (n₀ + 1 + (k + 1)))
  h_eq : rem = g₀ - resHolo hD_open hExt.1 hExt.2.2.1 sum

private lemma banach_iterative_preimage {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hExt : IsHolomorphicExtensionDomainC D Ω)
    (n₀ : ℕ) (δ_fn : ℕ → ℝ)
    (hδ : ∀ k : ℕ, 0 < δ_fn k ∧ δ_fn k ≤ (1 / 2 : ℝ) ^ k ∧
      Metric.ball (0 : HoloSpace ⟨D, hD_open⟩) (δ_fn k) ⊆
        closure (resHolo hD_open hExt.1 hExt.2.2.1 ''
          { F : HoloSpace ⟨Ω, hExt.1⟩ | seminormK ⟨Ω, hExt.1⟩ k F ≤ (1 / 2 : ℝ) ^ k }))
    (g₀ : HoloSpace ⟨D, hD_open⟩)
    (hg₀ : g₀ ∈ Metric.ball (0 : HoloSpace ⟨D, hD_open⟩) (δ_fn (n₀ + 1))) :
    ∃ F_lim : HoloSpace ⟨Ω, hExt.1⟩,
      seminormK ⟨Ω, hExt.1⟩ n₀ F_lim ≤ (1 / 2 : ℝ) ^ n₀ ∧
      resHolo hD_open hExt.1 hExt.2.2.1 F_lim = g₀ := by
  let UΩ := (⟨Ω, hExt.1⟩ : TopologicalSpace.Opens (Fin m → ℂ))
  let UD := (⟨D, hD_open⟩ : TopologicalSpace.Opens (Fin m → ℂ))
  let R := resHolo hD_open hExt.1 hExt.2.2.1
  have h_next : ∀ (k : ℕ) (g : HoloSpace UD),
      g ∈ Metric.ball (0 : HoloSpace UD) (δ_fn (n₀ + 1 + k)) →
      ∃ F : HoloSpace UΩ,
        seminormK UΩ (n₀ + 1 + k) F ≤ (1 / 2 : ℝ) ^ (n₀ + 1 + k) ∧
        (g - R F) ∈ Metric.ball (0 : HoloSpace UD) (δ_fn (n₀ + 1 + (k + 1))) := by
    intro k g hg
    have hg_cl := (hδ (n₀ + 1 + k)).2.2 hg
    obtain ⟨y, hy_im, hy_dist⟩ := Metric.mem_closure_iff.mp hg_cl
      (δ_fn (n₀ + 1 + (k + 1))) (hδ (n₀ + 1 + (k + 1))).1
    rcases hy_im with ⟨F, hF_sn, rfl⟩
    refine ⟨F, hF_sn, ?_⟩
    rw [Metric.mem_ball, dist_sub_zero_eq UD g (R F)]
    exact hy_dist
  let stepFn : ∀ k : ℕ, BanachStep hD_open hExt n₀ δ_fn g₀ k := fun k => by
    induction k with
    | zero =>
      let F0 := Classical.choose (h_next 0 g₀ hg₀)
      have hF0 := Classical.choose_spec (h_next 0 g₀ hg₀)
      exact ⟨F0, F0, g₀ - R F0, hF0.1, hF0.2, rfl⟩
    | succ k prev =>
      have hk1 := h_next (k + 1) prev.rem prev.h_rem
      let Fk1 := Classical.choose hk1
      have hFk1 := Classical.choose_spec hk1
      refine ⟨Fk1, prev.sum + Fk1, prev.rem - R Fk1, hFk1.1, hFk1.2, ?_⟩
      rw [prev.h_eq, resHolo_add]
      abel
  let S : ℕ → HoloSpace UΩ := fun k => (stepFn k).sum
  have hS_succ : ∀ k : ℕ, S (k + 1) = S k + (stepFn (k + 1)).inc := fun k => rfl
  have hS_sn_0 : ∀ k : ℕ, seminormK UΩ n₀ (S k) ≤
      ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (n₀ + 1 + i) := by
    intro k
    induction k with
    | zero =>
      have h0 : S 0 = (stepFn 0).inc := rfl
      rw [h0, Finset.sum_range_one, add_zero]
      exact (seminormK_mono UΩ (Nat.le_succ n₀) _).trans (stepFn 0).h_inc
    | succ k ih =>
      rw [hS_succ k]
      have hk_sn : seminormK UΩ n₀ (stepFn (k + 1)).inc ≤ (1 / 2 : ℝ) ^ (n₀ + 1 + (k + 1)) :=
        (seminormK_mono UΩ (by omega) _).trans (stepFn (k + 1)).h_inc
      calc seminormK UΩ n₀ (S k + (stepFn (k + 1)).inc)
          ≤ seminormK UΩ n₀ (S k) + seminormK UΩ n₀ (stepFn (k + 1)).inc :=
            seminormK_add_le UΩ n₀ _ _
        _ ≤ (∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (n₀ + 1 + i)) +
              (1 / 2 : ℝ) ^ (n₀ + 1 + (k + 1)) := add_le_add ih hk_sn
        _ = ∑ i ∈ Finset.range (k + 2), (1 / 2 : ℝ) ^ (n₀ + 1 + i) :=
            (Finset.sum_range_succ (fun i => (1 / 2 : ℝ) ^ (n₀ + 1 + i)) (k + 1)).symm
  have hS_n0_le : ∀ k : ℕ, seminormK UΩ n₀ (S k) ≤ (1 / 2 : ℝ) ^ n₀ := by
    intro k
    refine (hS_sn_0 k).trans ?_
    have hsum : ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ (n₀ + 1 + i) =
        (1 / 2 : ℝ) ^ (n₀ + 1) * ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]
    rw [hsum]
    have hle2 : ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
      have h := summable_geometric_two.sum_le_tsum (Finset.range (k + 1))
        (fun _ _ => by positivity)
      rwa [tsum_geometric_two] at h
    calc (1 / 2 : ℝ) ^ (n₀ + 1) * ∑ i ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ i
        ≤ (1 / 2 : ℝ) ^ (n₀ + 1) * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = (1 / 2 : ℝ) ^ n₀ := by rw [pow_succ]; ring
  have hS_diff_le : ∀ r p q : ℕ, p ≤ q → p ≥ r →
      seminormK UΩ r (S q - S p) ≤ (1 / 2 : ℝ) ^ p := by
    intro r p q hpq hpr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    induction d with
    | zero =>
      rw [add_zero, sub_self, seminormK_zero]
      positivity
    | succ d _ =>
      have h_ind_step : ∀ m : ℕ, seminormK UΩ r (S (p + m) - S p) ≤
          ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (p + 1 + j) := by
        intro m
        induction m with
        | zero => simp [(seminormK_zero UΩ r).le]
        | succ m ihm =>
          have hs' : S (p + (m + 1)) - S p =
              (S (p + m) - S p) + (stepFn (p + (m + 1))).inc := by
            rw [← add_assoc, hS_succ (p + m)]; abel
          rw [hs', Finset.sum_range_succ]
          refine (seminormK_add_le UΩ r _ _).trans (add_le_add ihm ?_)
          have h1 := (seminormK_mono UΩ (by omega : r ≤ n₀ + 1 + (p + (m + 1))) _).trans
            (stepFn (p + (m + 1))).h_inc
          exact h1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      refine (h_ind_step (d + 1)).trans ?_
      have h_fac : ∑ j ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ (p + 1 + j) =
          (1 / 2 : ℝ) ^ (p + 1) * ∑ j ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
      rw [h_fac]
      have hle2 : ∑ j ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
        have h := summable_geometric_two.sum_le_tsum (Finset.range (d + 1))
          (fun _ _ => by positivity)
        rwa [tsum_geometric_two] at h
      calc (1 / 2 : ℝ) ^ (p + 1) * ∑ j ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ j
          ≤ (1 / 2 : ℝ) ^ (p + 1) * 2 := mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = (1 / 2 : ℝ) ^ p := by rw [pow_succ]; ring
  have hS_cauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN_pow⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 8)
      (by norm_num : (1 / 2 : ℝ) < 1)
    let M : ℕ := max N 3
    have hM_pow : (1 / 2 : ℝ) ^ M < ε / 8 :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)) hN_pow
    refine ⟨M, fun p hp q hq => ?_⟩
    rcases le_total p q with hpq | hqp
    · rw [dist_comm]
      have hsn := hS_diff_le M p q hpq hp
      have hd := holoDist_le_of_seminormK_le UΩ (N := M) (δ := (1 / 2 : ℝ) ^ M) (by positivity)
        (hsn.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hp))
      linarith
    · have hsn := hS_diff_le M q p hqp hq
      have hd := holoDist_le_of_seminormK_le UΩ (N := M) (δ := (1 / 2 : ℝ) ^ M) (by positivity)
        (hsn.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq))
      linarith
  obtain ⟨F_lim, hF_lim_tend⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  refine ⟨F_lim, ?_, ?_⟩
  · refine (seminormK_le_iff (by positivity)).mpr fun z hz => ?_
    have h_ev : Tendsto (fun k => (S k).toFun z) Filter.atTop (𝓝 (F_lim.toFun z)) := by
      obtain ⟨r, hr⟩ := exists_subset_exhaustK UΩ.isOpen isCompact_singleton
        (Set.singleton_subset_iff.mpr z.2)
      rw [Metric.tendsto_atTop] at hF_lim_tend ⊢
      intro ε hε
      let ε' : ℝ := min (1 / 2) ε
      have hε' : 0 < ε' := lt_min (by norm_num) hε
      have hε'1 : ε' < 1 := (min_le_left _ _).trans_lt (by norm_num)
      obtain ⟨K, hK⟩ := hF_lim_tend ((1 / 2 : ℝ) ^ r * ε') (by positivity)
      refine ⟨K, fun k hk => ?_⟩
      have hsn := seminormK_lt_of_dist_lt UΩ r hε' hε'1 (hK k hk)
      change dist ((S k).toFun z) (F_lim.toFun z) < ε
      rw [dist_eq_norm]
      exact ((norm_le_seminormK (S k - F_lim) (hr (Set.mem_singleton z.1))).trans_lt hsn).trans_le
        (min_le_right _ _)
    have h_norm_t : Tendsto (fun k => ‖(S k).toFun z‖) Filter.atTop (𝓝 ‖F_lim.toFun z‖) :=
      h_ev.norm
    exact le_of_tendsto h_norm_t (Filter.Eventually.of_forall fun k =>
      (norm_le_seminormK (S k) hz).trans (hS_n0_le k))
  · have hR_tend : Tendsto (fun k => R (S k)) Filter.atTop (𝓝 (R F_lim)) :=
      (resHolo_continuous hD_open hExt.1 hExt.2.2.1).continuousAt.tendsto.comp hF_lim_tend
    have h_rem_tend : Tendsto (fun k => R (S k)) Filter.atTop (𝓝 g₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun k hk => ?_⟩
      have h_eq : R (S k) = g₀ - (stepFn k).rem := by
        rw [(stepFn k).h_eq]
        abel
      rw [h_eq, dist_sub_left_holo UD g₀ (stepFn k).rem]
      have hlt := (stepFn k).h_rem
      rw [Metric.mem_ball] at hlt
      have hpow1 : dist (stepFn k).rem 0 < (1 / 2 : ℝ) ^ (n₀ + 1 + (k + 1)) :=
        lt_of_lt_of_le hlt (hδ (n₀ + 1 + (k + 1))).2.1
      have hpow2 : (1 / 2 : ℝ) ^ (n₀ + 1 + (k + 1)) ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact lt_trans (lt_of_lt_of_le hpow1 hpow2) hN
    exact tendsto_nhds_unique hR_tend h_rem_tend

theorem exists_compact_norm_bound_of_isHolomorphicExtensionDomainC
    {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hExt : IsHolomorphicExtensionDomainC D Ω)
    {L : Set (Fin m → ℂ)} (hL_comp : IsCompact L) (hL_sub : L ⊆ Ω) :
    ∃ (K : Set (Fin m → ℂ)) (C : ℝ),
      IsCompact K ∧ K ⊆ D ∧ 0 < C ∧
      ∀ (f F : (Fin m → ℂ) → ℂ),
        DifferentiableOn ℂ f D → DifferentiableOn ℂ F Ω → Set.EqOn F f D →
        ∀ W ∈ L, ‖F W‖ ≤ C * sSup (insert 0 ((fun X => ‖f X‖) '' K)) := by
  let UΩ := (⟨Ω, hExt.1⟩ : TopologicalSpace.Opens (Fin m → ℂ))
  let UD := (⟨D, hD_open⟩ : TopologicalSpace.Opens (Fin m → ℂ))
  obtain ⟨n₀, hn₀⟩ := exists_subset_exhaustK hExt.1 hL_comp hL_sub
  let δ_fn : ℕ → ℝ := fun k => Classical.choose (baire_open_ball_subset_closure hD_open hExt k)
  have hδ_spec : ∀ k : ℕ, 0 < δ_fn k ∧ δ_fn k ≤ (1 / 2 : ℝ) ^ k ∧
      Metric.ball (0 : HoloSpace UD) (δ_fn k) ⊆
        closure (resHolo hD_open hExt.1 hExt.2.2.1 ''
          { F : HoloSpace UΩ | seminormK UΩ k F ≤ (1 / 2 : ℝ) ^ k }) :=
    fun k => Classical.choose_spec (baire_open_ball_subset_closure hD_open hExt k)
  let r₀ : ℝ := δ_fn (n₀ + 1)
  have hr₀_pos : 0 < r₀ := (hδ_spec (n₀ + 1)).1
  have ⟨zD, hzD⟩ := hD_ne
  obtain ⟨rD, hrD_pos, hrD_sub⟩ := Metric.isOpen_iff.mp hD_open zD hzD
  obtain ⟨J₀, hJ₀⟩ := exists_subset_exhaustK hD_open (isCompact_closedBall zD (rD / 2))
    ((Metric.closedBall_subset_ball (by linarith)).trans hrD_sub)
  obtain ⟨J₁, hJ₁⟩ := exists_pow_lt_of_lt_one (half_pos hr₀_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  let J : ℕ := max J₀ J₁
  let K : Set (Fin m → ℂ) := exhaustK D J
  let C : ℝ := 8 * (1 / 2 : ℝ) ^ n₀ / r₀
  refine ⟨K, C, isCompact_exhaustK D J, exhaustK_subset D J, by dsimp [C]; positivity,
    fun f F hf_diff hF_diff hF_eq W hW => ?_⟩
  let M : ℝ := sSup (insert 0 ((fun X => ‖f X‖) '' K))
  have hM_bdd : BddAbove (insert 0 ((fun X => ‖f X‖) '' K)) := by
    obtain ⟨M₀, hM₀⟩ := ((isCompact_exhaustK D J).image_of_continuousOn
      (hf_diff.continuousOn.mono (exhaustK_subset D J)).norm).bddAbove
    refine ⟨max M₀ 0, ?_⟩
    rintro y (rfl | ⟨X, hX, rfl⟩)
    · exact le_max_right _ _
    · exact (hM₀ ⟨X, hX, rfl⟩).trans (le_max_left _ _)
  have hM_nn : 0 ≤ M := le_csSup hM_bdd (Set.mem_insert 0 _)
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hf_ball_0 : ∀ z ∈ Metric.ball zD (rD / 2), f z = 0 := fun z hz => by
      have hzK : z ∈ K :=
        (hJ₀.trans (exhaustK_mono D (le_max_left J₀ J₁))) (Metric.ball_subset_closedBall hz)
      have hnorm : ‖f z‖ ≤ M := le_csSup hM_bdd (Set.mem_insert_of_mem _ ⟨z, hzK, rfl⟩)
      rw [← hM0] at hnorm
      exact norm_le_zero_iff.mp hnorm
    have hF_0 : Set.EqOn F 0 Ω := by
      refine holomorphicExtensionC_unique hExt.1 hExt.2.1.isPreconnected
        Metric.isOpen_ball (Metric.nonempty_ball.mpr (by linarith))
        (((Metric.ball_subset_ball (by linarith)).trans hrD_sub).trans hExt.2.2.1)
        hF_diff (differentiableOn_const 0)
        (fun z hz => (hF_eq ((Metric.ball_subset_ball (by linarith)).trans hrD_sub hz)).trans
          (hf_ball_0 z hz))
        (fun _ _ => rfl)
    rw [hF_0 (hL_sub hW)]
    simp only [Pi.zero_apply, norm_zero]
    positivity
  · let t : ℝ := r₀ / (8 * M)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    let g_holo : HoloSpace UD := (t : ℂ) • toHolo hD_open hf_diff
    have hg_sn : seminormK UD J g_holo ≤ r₀ / 8 := by
      rw [seminormK_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      calc t * seminormK UD J (toHolo hD_open hf_diff)
          ≤ t * M := mul_le_mul_of_nonneg_left
            ((seminormK_le_iff hM_nn).mpr fun z hz =>
              le_csSup hM_bdd (Set.mem_insert_of_mem _ ⟨z.1, hz, rfl⟩)) ht_pos.le
        _ = r₀ / 8 := by dsimp [t]; field_simp [hM_pos.ne']
    have hg_ball : g_holo ∈ Metric.ball (0 : HoloSpace UD) r₀ := by
      rw [Metric.mem_ball]
      have h_sub0 : g_holo - 0 = g_holo := sub_zero g_holo
      have hd_le := holoDist_le_of_seminormK_le UD (N := J) (δ := r₀ / 8)
        (by positivity) (by rwa [h_sub0])
      have hJ_pow : (1 / 2 : ℝ) ^ J < r₀ / 2 :=
        lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right J₀ J₁)) hJ₁
      linarith
    obtain ⟨F_lim, hF_lim_sn, hF_lim_res⟩ :=
      banach_iterative_preimage hD_open hExt n₀ δ_fn hδ_spec g_holo hg_ball
    let F_scaled : HoloSpace UΩ := (t : ℂ) • toHolo hExt.1 hF_diff
    have h_res_eq : resHolo hD_open hExt.1 hExt.2.2.1 F_scaled = g_holo := by
      refine HoloSpace.ext fun z => ?_
      change (t : ℂ) * F z.1 = (t : ℂ) * f z.1
      rw [hF_eq z.2]
    have hF_eq_lim : F_lim = F_scaled :=
      resHolo_unique hD_open hD_ne hExt (hF_lim_res.trans h_res_eq.symm)
    rw [hF_eq_lim] at hF_lim_sn
    have hW_mem : (⟨W, hL_sub hW⟩ : UΩ).1 ∈ exhaustK Ω n₀ := hn₀ hW
    have hW_norm := (norm_le_seminormK F_scaled hW_mem).trans hF_lim_sn
    change ‖(t : ℂ) * F W‖ ≤ (1 / 2 : ℝ) ^ n₀ at hW_norm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at hW_norm
    calc ‖F W‖ = t⁻¹ * (t * ‖F W‖) := by field_simp [ht_pos.ne']
      _ ≤ t⁻¹ * (1 / 2 : ℝ) ^ n₀ := mul_le_mul_of_nonneg_left hW_norm (inv_nonneg.mpr ht_pos.le)
      _ = C * M := by dsimp [t, C]; field_simp [r₀, hr₀_pos.ne']

open Classical in
def extendHolomorphicC {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hExt : IsHolomorphicExtensionDomainC D Ω)
    (f : (Fin m → ℂ) → ℂ) : (Fin m → ℂ) → ℂ :=
  if h : DifferentiableOn ℂ f D then Classical.choose (hExt.2.2.2 f h) else 0

open Classical in
lemma extendHolomorphicC_differentiableOn {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hExt : IsHolomorphicExtensionDomainC D Ω) {f : (Fin m → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f D) :
    DifferentiableOn ℂ (extendHolomorphicC hExt f) Ω := by
  dsimp [extendHolomorphicC]
  simp only [hf, ↓reduceDIte]
  exact (Classical.choose_spec (hExt.2.2.2 f hf)).1

open Classical in
lemma extendHolomorphicC_eqOn {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hExt : IsHolomorphicExtensionDomainC D Ω) {f : (Fin m → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f D) :
    Set.EqOn (extendHolomorphicC hExt f) f D := by
  dsimp [extendHolomorphicC]
  simp only [hf, ↓reduceDIte]
  exact (Classical.choose_spec (hExt.2.2.2 f hf)).2

lemma extendHolomorphicC_unique {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hExt : IsHolomorphicExtensionDomainC D Ω)
    {f F : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D)
    (hF : DifferentiableOn ℂ F Ω) (h_eq : Set.EqOn F f D) :
    Set.EqOn F (extendHolomorphicC hExt f) Ω :=
  holomorphicExtensionC_unique hExt.1 hExt.2.1.isPreconnected hD_open hD_ne hExt.2.2.1
    hF (extendHolomorphicC_differentiableOn hExt hf) h_eq (extendHolomorphicC_eqOn hExt hf)

lemma extendHolomorphicC_sub {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hExt : IsHolomorphicExtensionDomainC D Ω)
    {f₁ f₂ : (Fin m → ℂ) → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ D) (hf₂ : DifferentiableOn ℂ f₂ D) :
    Set.EqOn (extendHolomorphicC hExt (f₁ - f₂))
      (extendHolomorphicC hExt f₁ - extendHolomorphicC hExt f₂) Ω := by
  refine (extendHolomorphicC_unique hD_open hD_ne hExt (hf₁.sub hf₂)
    ((extendHolomorphicC_differentiableOn hExt hf₁).sub
      (extendHolomorphicC_differentiableOn hExt hf₂)) fun X hX => ?_).symm
  dsimp [Pi.sub_apply]
  rw [extendHolomorphicC_eqOn hExt hf₁ hX, extendHolomorphicC_eqOn hExt hf₂ hX]

lemma extendHolomorphicC_add {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hExt : IsHolomorphicExtensionDomainC D Ω)
    {f₁ f₂ : (Fin m → ℂ) → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ D) (hf₂ : DifferentiableOn ℂ f₂ D) :
    Set.EqOn (extendHolomorphicC hExt (f₁ + f₂))
      (extendHolomorphicC hExt f₁ + extendHolomorphicC hExt f₂) Ω := by
  refine (extendHolomorphicC_unique hD_open hD_ne hExt (hf₁.add hf₂)
    ((extendHolomorphicC_differentiableOn hExt hf₁).add
      (extendHolomorphicC_differentiableOn hExt hf₂)) fun X hX => ?_).symm
  dsimp [Pi.add_apply]
  rw [extendHolomorphicC_eqOn hExt hf₁ hX, extendHolomorphicC_eqOn hExt hf₂ hX]

lemma extendHolomorphicC_smul {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hExt : IsHolomorphicExtensionDomainC D Ω) (c : ℂ)
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f D) :
    Set.EqOn (extendHolomorphicC hExt (fun X => c * f X))
      (fun W => c * extendHolomorphicC hExt f W) Ω := by
  refine (extendHolomorphicC_unique hD_open hD_ne hExt (hf.const_mul c)
    ((extendHolomorphicC_differentiableOn hExt hf).const_mul c) fun X hX => ?_).symm
  rw [extendHolomorphicC_eqOn hExt hf hX]

private lemma norm_dir_comp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (A : E × (Fin m → ℂ) →L[ℂ] ℂ) (h : E) :
    ‖A (h, 0)‖ ≤ ‖A‖ * ‖h‖ := by
  calc ‖A (h, 0)‖ ≤ ‖A‖ * ‖(h, (0 : Fin m → ℂ))‖ := A.le_opNorm _
    _ = ‖A‖ * ‖h‖ := by simp [Prod.norm_def]

theorem differentiableOn_parameterized_extensionC
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {m : ℕ} {P : Set E} {D Ω : Set (Fin m → ℂ)}
    (hP_open : IsOpen P) (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hExt : IsHolomorphicExtensionDomainC D Ω)
    {ψ : E → (Fin m → ℂ) → ℂ}
    (hψ_diff : DifferentiableOn ℂ (Function.uncurry ψ) (P ×ˢ D))
    (hψ_fderiv : ContinuousOn (fderiv ℂ (Function.uncurry ψ)) (P ×ˢ D)) :
    DifferentiableOn ℂ
      (Function.uncurry fun p W => extendHolomorphicC hExt (ψ p) W) (P ×ˢ Ω) := by
  let Φ : E → (Fin m → ℂ) → ℂ := fun p W => extendHolomorphicC hExt (ψ p) W
  have hψ_p_diff : ∀ p ∈ P, DifferentiableOn ℂ (ψ p) D := fun p hp X hX =>
    (((hψ_diff (p, X) ⟨hp, hX⟩).differentiableAt
      ((hP_open.prod hD_open).mem_nhds ⟨hp, hX⟩)).comp X
      ((differentiableAt_const p).prodMk
        (differentiableAt_id : DifferentiableAt ℂ (fun Y : Fin m → ℂ => Y) X))
    ).differentiableWithinAt
  rintro ⟨p₀, W₀⟩ ⟨hp₀, hW₀⟩
  rcases Metric.isOpen_iff.mp hExt.1 W₀ hW₀ with ⟨r₀, hr₀_pos, hr₀_sub⟩
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hL_sub : Metric.closedBall W₀ r ⊆ Ω :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hr₀_sub
  obtain ⟨K, C, hK_comp, hK_sub, hC_pos, hC_bd⟩ :=
    exists_compact_norm_bound_of_isHolomorphicExtensionDomainC hD_open hD_ne hExt
      (isCompact_closedBall W₀ r) hL_sub
  rcases Metric.isOpen_iff.mp hP_open p₀ hp₀ with ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩
  let ρ : ℝ := ρ₀ / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hP_cb : Metric.closedBall p₀ ρ ⊆ P :=
    (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hρ₀_sub
  let d1Ψ : E → (Fin m → ℂ) → ℂ := fun h X =>
    fderiv ℂ (Function.uncurry ψ) (p₀, X) (h, 0)
  have hd1_diff : ∀ h : E, DifferentiableOn ℂ (d1Ψ h) D := by
    intro h
    by_cases hh : h = 0
    · subst hh
      have h0 : d1Ψ 0 = 0 := by
        ext X
        dsimp [d1Ψ]
        rw [show ((0 : E), (0 : Fin m → ℂ)) = 0 from rfl, map_zero]
      rw [h0]
      exact differentiableOn_const 0
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      obtain ⟨k₀, hk₀⟩ := exists_nat_ge (‖h‖ / ρ)
      let s : ℕ → ℂ := fun k => (((k + k₀ + 1 : ℕ) : ℝ)⁻¹ : ℂ)
      have hs_pos : ∀ k : ℕ, 0 < (((k + k₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) := fun k => by positivity
      have hs_norm : ∀ k : ℕ, ‖s k‖ = (((k + k₀ + 1 : ℕ) : ℝ)⁻¹ : ℝ) := fun k => by
        dsimp [s]
        rw [norm_inv, Complex.norm_natCast]
      have hs_ball : ∀ k : ℕ, ∀ u ∈ Metric.closedBall (0 : ℂ) (((k + k₀ + 1 : ℕ) : ℝ)⁻¹),
          p₀ + u • h ∈ Metric.closedBall p₀ ρ := by
        intro k u hu
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        have hk1 : ‖h‖ / ρ ≤ ((k + k₀ + 1 : ℕ) : ℝ) := by
          have : (k₀ : ℝ) ≤ (k + k₀ + 1 : ℕ) := by
            exact_mod_cast Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 1)
          linarith
        calc ‖u‖ * ‖h‖ ≤ (((k + k₀ + 1 : ℕ) : ℝ)⁻¹) * ‖h‖ :=
              mul_le_mul_of_nonneg_right hu (norm_nonneg h)
          _ ≤ ρ := by
              rw [inv_mul_le_iff₀ (by positivity), ← div_le_iff₀ hρ_pos]
              exact hk1
      let Q : ℕ → (Fin m → ℂ) → ℂ := fun k X =>
        (s k)⁻¹ * (ψ (p₀ + s k • h) X - ψ p₀ X)
      have hQ_diff : ∀ k : ℕ, DifferentiableOn ℂ (Q k) D := fun k => by
        have hp_in : p₀ + s k • h ∈ P :=
          hP_cb (hs_ball k (s k) (by rw [Metric.mem_closedBall, dist_zero_right, hs_norm k]))
        exact ((hψ_p_diff _ hp_in).sub (hψ_p_diff p₀ hp₀)).const_mul (s k)⁻¹
      refine differentiableOn_of_tendstoUniformlyOn_compact hD_open hQ_diff
        fun K' hK'_comp hK'_sub => ?_
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let K_prod : Set (E × (Fin m → ℂ)) := Metric.closedBall p₀ ρ ×ˢ K'
      have hKp_comp : IsCompact K_prod := (isCompact_closedBall p₀ ρ).prod hK'_comp
      have hKp_sub : K_prod ⊆ P ×ˢ D := Set.prod_mono hP_cb hK'_sub
      have h_uc : UniformContinuousOn (fderiv ℂ (Function.uncurry ψ)) K_prod :=
        hKp_comp.uniformContinuousOn_of_continuous (hψ_fderiv.mono hKp_sub)
      rw [Metric.uniformContinuousOn_iff] at h_uc
      obtain ⟨η, hη_pos, hη⟩ := h_uc ((ε / 2) / ‖h‖) (div_pos (half_pos hε) hh_pos)
      obtain ⟨k₁, hk₁⟩ := exists_nat_ge (‖h‖ / η)
      refine Filter.eventually_atTop.mpr ⟨k₁, fun k hk X hX => ?_⟩
      let sk_r : ℝ := ((k + k₀ + 1 : ℕ) : ℝ)⁻¹
      have hsk_pos : 0 < sk_r := hs_pos k
      have h_mvt : ∀ u ∈ Metric.closedBall (0 : ℂ) sk_r,
          DifferentiableAt ℂ (fun z : ℂ => ψ (p₀ + z • h) X) u := fun u hu => by
        have hp_u : (p₀ + u • h, X) ∈ P ×ˢ D := ⟨hP_cb (hs_ball k u hu), hK'_sub hX⟩
        have hf_at := (hψ_diff _ hp_u).differentiableAt ((hP_open.prod hD_open).mem_nhds hp_u)
        exact hf_at.comp u
          ((((differentiableAt_id : DifferentiableAt ℂ (fun z : ℂ => z) u).smul_const h).const_add
            p₀).prodMk (differentiableAt_const X))
      let φ : ℂ →L[ℂ] ℂ := (1 : ℂ →L[ℂ] ℂ).smulRight (d1Ψ h X)
      have h_bd : ∀ u ∈ Metric.closedBall (0 : ℂ) sk_r,
          ‖fderiv ℂ (fun z : ℂ => ψ (p₀ + z • h) X) u - φ‖ ≤ ((ε / 2) / ‖h‖) * ‖h‖ := fun u hu => by
        have hp_u : (p₀ + u • h, X) ∈ K_prod := ⟨hs_ball k u hu, hX⟩
        have hp_0 : (p₀, X) ∈ K_prod := ⟨Metric.mem_closedBall_self hρ_pos.le, hX⟩
        have h_dist : dist (p₀ + u • h, X) (p₀, X) < η := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, by simpa using hη_pos⟩
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
          rw [Metric.mem_closedBall, dist_zero_right] at hu
          have h_inv_lt : sk_r < η / ‖h‖ := by
            dsimp [sk_r]
            rw [inv_lt_comm₀ (by positivity) (div_pos hη_pos hh_pos), inv_div]
            have : (k₁ : ℝ) < ((k + k₀ + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.lt_of_le_of_lt hk (by omega)
            linarith
          calc ‖u‖ * ‖h‖ ≤ sk_r * ‖h‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg h)
            _ < (η / ‖h‖) * ‖h‖ := mul_lt_mul_of_pos_right h_inv_lt hh_pos
            _ = η := div_mul_cancel₀ _ hh_pos.ne'
        have hfd_lt := hη _ hp_u _ hp_0 h_dist
        have h_eq_fd : fderiv ℂ (fun z : ℂ => ψ (p₀ + z • h) X) u =
            (1 : ℂ →L[ℂ] ℂ).smulRight (fderiv ℂ (Function.uncurry ψ) (p₀ + u • h, X) (h, 0)) := by
          have hp_u' : (p₀ + u • h, X) ∈ P ×ˢ D := ⟨hP_cb (hs_ball k u hu), hK'_sub hX⟩
          have hf_at := (hψ_diff _ hp_u').differentiableAt ((hP_open.prod hD_open).mem_nhds hp_u')
          have hlin : HasDerivAt (fun z : ℂ => (p₀ + z • h, X)) (h, (0 : Fin m → ℂ)) u := by
            simpa using ((hasDerivAt_id u).smul_const h |>.const_add p₀).prodMk
              (hasDerivAt_const u X)
          have hc := hf_at.hasFDerivAt.comp_hasDerivAt u hlin
          ext
          rw [show fderiv ℂ (fun z => ψ (p₀ + z • h) X) u 1 =
              fderiv ℂ (Function.uncurry ψ ∘ fun z : ℂ => (p₀ + z • h, X)) u 1 from rfl,
            hc.hasFDerivAt.fderiv]
          rfl
        rw [h_eq_fd]
        have h_sub_eq : (1 : ℂ →L[ℂ] ℂ).smulRight
              (fderiv ℂ (Function.uncurry ψ) (p₀ + u • h, X) (h, 0)) - φ =
            (1 : ℂ →L[ℂ] ℂ).smulRight
              ((fderiv ℂ (Function.uncurry ψ) (p₀ + u • h, X) -
                fderiv ℂ (Function.uncurry ψ) (p₀, X)) (h, 0)) := by
          ext; dsimp [φ, d1Ψ]; simp
        rw [h_sub_eq, ContinuousLinearMap.opNorm_le_iff (by positivity)]
        intro w
        rw [ContinuousLinearMap.smulRight_apply, show (1 : ℂ →L[ℂ] ℂ) w = w from rfl, smul_eq_mul,
          norm_mul]
        have hn := norm_dir_comp_le
          (fderiv ℂ (Function.uncurry ψ) (p₀ + u • h, X) -
            fderiv ℂ (Function.uncurry ψ) (p₀, X)) h
        rw [dist_eq_norm] at hfd_lt
        calc ‖w‖ * ‖(fderiv ℂ (Function.uncurry ψ) (p₀ + u • h, X) -
                fderiv ℂ (Function.uncurry ψ) (p₀, X)) (h, 0)‖
            ≤ ‖w‖ * (‖fderiv ℂ (Function.uncurry ψ) (p₀ + u • h, X) -
                fderiv ℂ (Function.uncurry ψ) (p₀, X)‖ * ‖h‖) :=
              mul_le_mul_of_nonneg_left hn (norm_nonneg w)
          _ ≤ ‖w‖ * (((ε / 2) / ‖h‖) * ‖h‖) := by gcongr
          _ = (((ε / 2) / ‖h‖) * ‖h‖) * ‖w‖ := by ring
      have h_mvt_est := (convex_closedBall (0 : ℂ) sk_r).norm_image_sub_le_of_norm_fderiv_le'
        h_mvt h_bd (Metric.mem_closedBall_self hsk_pos.le)
        (by rw [Metric.mem_closedBall, dist_zero_right, hs_norm k])
      simp only [zero_smul, add_zero, sub_zero, φ, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul] at h_mvt_est
      rw [show (1 : ℂ →L[ℂ] ℂ) (s k) = s k from rfl] at h_mvt_est
      have h_mul_eq : ((ε / 2) / ‖h‖ * ‖h‖) * ‖s k‖ = (ε / 2) * sk_r := by
        rw [hs_norm k, div_mul_cancel₀ _ hh_pos.ne']
      rw [h_mul_eq] at h_mvt_est
      rw [dist_comm, dist_eq_norm]
      have hq_sub : Q k X - d1Ψ h X =
          (s k)⁻¹ * (ψ (p₀ + s k • h) X - ψ p₀ X - s k * d1Ψ h X) := by
        dsimp [Q]
        have hs_ne : s k ≠ 0 := norm_pos_iff.mp (by rw [hs_norm k]; positivity)
        field_simp [hs_ne]
      rw [hq_sub, norm_mul, norm_inv, hs_norm k]
      have hle_half : sk_r⁻¹ * ‖ψ (p₀ + s k • h) X - ψ p₀ X - s k * d1Ψ h X‖ ≤
          sk_r⁻¹ * ((ε / 2) * sk_r) :=
        mul_le_mul_of_nonneg_left h_mvt_est (inv_nonneg.mpr hsk_pos.le)
      have h1 : sk_r⁻¹ * ((ε / 2) * sk_r) = ε / 2 := by field_simp [hsk_pos.ne']
      linarith
  obtain ⟨M₀, hM₀⟩ := ((isCompact_singleton.prod hK_comp).image_of_continuousOn
    ((hψ_fderiv.mono (Set.prod_mono (Set.singleton_subset_iff.mpr hp₀) hK_sub))).norm).bddAbove
  let M_fd : ℝ := max M₀ 0
  have hM_fd_nn : 0 ≤ M_fd := le_max_right _ _
  have hM_fd_bd : ∀ X ∈ K, ‖fderiv ℂ (Function.uncurry ψ) (p₀, X)‖ ≤ M_fd := fun X hX =>
    (hM₀ ⟨(p₀, X), ⟨Set.mem_singleton _, hX⟩, rfl⟩).trans (le_max_left _ _)
  have hd1_K_bd : ∀ h : E, ∀ W ∈ Metric.closedBall W₀ r,
      ‖extendHolomorphicC hExt (d1Ψ h) W‖ ≤ C * M_fd * ‖h‖ := by
    intro h W hW
    have h_sup : sSup (insert 0 ((fun X => ‖d1Ψ h X‖) '' K)) ≤ M_fd * ‖h‖ := by
      refine csSup_le (Set.insert_nonempty 0 _) ?_
      rintro y (rfl | ⟨X, hX, rfl⟩)
      · exact mul_nonneg hM_fd_nn (norm_nonneg h)
      · exact (norm_dir_comp_le _ h).trans
          (mul_le_mul_of_nonneg_right (hM_fd_bd X hX) (norm_nonneg h))
    have h_bd := hC_bd (d1Ψ h) (extendHolomorphicC hExt (d1Ψ h)) (hd1_diff h)
      (extendHolomorphicC_differentiableOn hExt (hd1_diff h))
      (extendHolomorphicC_eqOn hExt (hd1_diff h)) W hW
    calc ‖extendHolomorphicC hExt (d1Ψ h) W‖
        ≤ C * sSup (insert 0 ((fun X => ‖d1Ψ h X‖) '' K)) := h_bd
      _ ≤ C * (M_fd * ‖h‖) := mul_le_mul_of_nonneg_left h_sup hC_pos.le
      _ = C * M_fd * ‖h‖ := by ring
  let L₁_lm : E →ₗ[ℂ] ℂ :=
    { toFun := fun h => extendHolomorphicC hExt (d1Ψ h) W₀
      map_add' := fun h₁ h₂ => by
        have h_add_d : d1Ψ (h₁ + h₂) = d1Ψ h₁ + d1Ψ h₂ := by
          ext X; dsimp [d1Ψ]
          rw [show (h₁ + h₂, (0 : Fin m → ℂ)) = (h₁, 0) + (h₂, 0) by simp, map_add]
        rw [h_add_d]
        exact extendHolomorphicC_add hD_open hD_ne hExt (hd1_diff h₁) (hd1_diff h₂) hW₀
      map_smul' := fun c h => by
        have h_sm_d : d1Ψ (c • h) = fun X => c * d1Ψ h X := by
          ext X; dsimp [d1Ψ]
          rw [show (c • h, (0 : Fin m → ℂ)) = c • (h, (0 : Fin m → ℂ)) by simp, map_smul,
            smul_eq_mul]
        rw [h_sm_d, RingHom.id_apply, smul_eq_mul]
        exact extendHolomorphicC_smul hD_open hD_ne hExt c (hd1_diff h) hW₀ }
  let L₁ : E →L[ℂ] ℂ := L₁_lm.mkContinuous (C * M_fd) fun h =>
    hd1_K_bd h W₀ (Metric.mem_closedBall_self hr_pos.le)
  let L₂ : (Fin m → ℂ) →L[ℂ] ℂ := fderiv ℂ (Φ p₀) W₀
  let L : E × (Fin m → ℂ) →L[ℂ] ℂ := L₁.coprod L₂
  have hΦ_p₀_at : HasFDerivAt (Φ p₀) L₂ W₀ :=
    ((extendHolomorphicC_differentiableOn hExt (hψ_p_diff p₀ hp₀) W₀ hW₀).differentiableAt
      (hExt.1.mem_nhds hW₀)).hasFDerivAt
  have h_has : HasFDerivAt (Function.uncurry Φ) L (p₀, W₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hK_prod_comp : IsCompact (Metric.closedBall p₀ ρ ×ˢ K) :=
      (isCompact_closedBall p₀ ρ).prod hK_comp
    have h_uc_K : UniformContinuousOn (fderiv ℂ (Function.uncurry ψ))
        (Metric.closedBall p₀ ρ ×ˢ K) :=
      hK_prod_comp.uniformContinuousOn_of_continuous
        (hψ_fderiv.mono (Set.prod_mono hP_cb hK_sub))
    rw [Metric.uniformContinuousOn_iff] at h_uc_K
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h_uc_K (ε / (3 * C)) (by positivity)
    have h_ev₃ := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hΦ_p₀_at).bound
      (by positivity : 0 < ε / 3)
    rcases Metric.mem_nhds_iff.mp h_ev₃ with ⟨δ₃, hδ₃_pos, hδ₃_sub⟩
    let c₂ : ℝ := 2 * C * M_fd / r + 1
    have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
    let δ : ℝ := min (min δ₁ ρ) (min (min (r / 2) ((ε / 3) / c₂)) δ₃)
    have hδ_pos : 0 < δ :=
      lt_min (lt_min hδ₁_pos hρ_pos) (lt_min (lt_min (half_pos hr_pos) (by positivity)) hδ₃_pos)
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ_pos, ?_⟩
    rintro ⟨h, v⟩ hhv
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hhv
    rcases hhv with ⟨hh_lt, hv_lt⟩
    have hh_δ₁ : ‖h‖ < δ₁ := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hh_ρ : ‖h‖ ≤ ρ := (hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have hv_r2 : ‖v‖ ≤ r / 2 :=
      (hv_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _ |>.trans (min_le_left _ _)))).le
    have hv_c2 : ‖v‖ ≤ (ε / 3) / c₂ :=
      (hv_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _ |>.trans (min_le_right _ _)))).le
    have hv_δ₃ : ‖v‖ < δ₃ := hv_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hp_h : p₀ + h ∈ P := hP_cb (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh_ρ)
    have hW_v : W₀ + v ∈ Metric.closedBall W₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; linarith
    have hT1 : ‖Φ (p₀ + h) (W₀ + v) - Φ p₀ (W₀ + v) - extendHolomorphicC hExt (d1Ψ h) (W₀ + v)‖ ≤
        (ε / 3) * ‖h‖ := by
      let remD : (Fin m → ℂ) → ℂ := fun X => ψ (p₀ + h) X - ψ p₀ X - d1Ψ h X
      have hrem_diff : DifferentiableOn ℂ remD D :=
        ((hψ_p_diff (p₀ + h) hp_h).sub (hψ_p_diff p₀ hp₀)).sub (hd1_diff h)
      have h_sub_ext : ∀ W ∈ Ω, Φ (p₀ + h) W - Φ p₀ W - extendHolomorphicC hExt (d1Ψ h) W =
          extendHolomorphicC hExt remD W := fun W hW => by
        have h1 := extendHolomorphicC_sub hD_open hD_ne hExt
          (hψ_p_diff (p₀ + h) hp_h) (hψ_p_diff p₀ hp₀) hW
        have h2 := extendHolomorphicC_sub hD_open hD_ne hExt
          ((hψ_p_diff (p₀ + h) hp_h).sub (hψ_p_diff p₀ hp₀)) (hd1_diff h) hW
        dsimp [Φ, Pi.sub_apply] at h1 h2 ⊢
        rw [h1] at h2
        exact h2.symm
      rw [h_sub_ext (W₀ + v) (hL_sub hW_v)]
      have hrem_K : ∀ X ∈ K, ‖remD X‖ ≤ (ε / (3 * C)) * ‖h‖ := fun X hX => by
        let φ_X : E →L[ℂ] ℂ :=
          (fderiv ℂ (Function.uncurry ψ) (p₀, X)).comp (ContinuousLinearMap.inl ℂ E (Fin m → ℂ))
        have h_diff_ball : ∀ p ∈ Metric.closedBall p₀ ‖h‖,
            DifferentiableAt ℂ (fun q : E => ψ q X) p := fun p hp => by
          have hp_cb : p ∈ Metric.closedBall p₀ ρ :=
            Metric.closedBall_subset_closedBall hh_ρ hp
          have hpD : (p, X) ∈ P ×ˢ D := ⟨hP_cb hp_cb, hK_sub hX⟩
          have hf_at := (hψ_diff _ hpD).differentiableAt ((hP_open.prod hD_open).mem_nhds hpD)
          exact hf_at.comp p
            ((differentiableAt_id : DifferentiableAt ℂ (fun q : E => q) p).prodMk
              (differentiableAt_const X))
        have h_bd_ball : ∀ p ∈ Metric.closedBall p₀ ‖h‖,
            ‖fderiv ℂ (fun q : E => ψ q X) p - φ_X‖ ≤ ε / (3 * C) := fun p hp => by
          have hp_cb : p ∈ Metric.closedBall p₀ ρ :=
            Metric.closedBall_subset_closedBall hh_ρ hp
          have hdist : dist (p, X) (p₀, X) < δ₁ := by
            rw [Prod.dist_eq, max_lt_iff]
            refine ⟨?_, by simpa using hδ₁_pos⟩
            rw [Metric.mem_closedBall] at hp
            exact hp.trans_lt hh_δ₁
          have hfd_lt := hδ₁ (p, X) ⟨hp_cb, hX⟩ (p₀, X)
            ⟨Metric.mem_closedBall_self hρ_pos.le, hX⟩ hdist
          have h_eq_p : fderiv ℂ (fun q : E => ψ q X) p =
              (fderiv ℂ (Function.uncurry ψ) (p, X)).comp
                (ContinuousLinearMap.inl ℂ E (Fin m → ℂ)) := by
            have hpD : (p, X) ∈ P ×ˢ D := ⟨hP_cb hp_cb, hK_sub hX⟩
            have hf_at := (hψ_diff _ hpD).differentiableAt ((hP_open.prod hD_open).mem_nhds hpD)
            have hinl : HasFDerivAt (fun q : E => (q, X))
                (ContinuousLinearMap.inl ℂ E (Fin m → ℂ)) p :=
              (hasFDerivAt_id p).prodMk (hasFDerivAt_const X p)
            exact (hf_at.hasFDerivAt.comp p hinl).fderiv
          rw [h_eq_p]
          have h_comp : ((fderiv ℂ (Function.uncurry ψ) (p, X)).comp
                (ContinuousLinearMap.inl ℂ E (Fin m → ℂ))) - φ_X =
              (fderiv ℂ (Function.uncurry ψ) (p, X) -
                fderiv ℂ (Function.uncurry ψ) (p₀, X)).comp
                (ContinuousLinearMap.inl ℂ E (Fin m → ℂ)) := by
            ext q; simp [φ_X]
          rw [h_comp, ContinuousLinearMap.opNorm_le_iff (by positivity)]
          intro q
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
          rw [dist_eq_norm] at hfd_lt
          exact (norm_dir_comp_le _ q).trans (mul_le_mul_of_nonneg_right hfd_lt.le (norm_nonneg q))
        have h_est := (convex_closedBall p₀ ‖h‖).norm_image_sub_le_of_norm_fderiv_le'
          h_diff_ball h_bd_ball (Metric.mem_closedBall_self (norm_nonneg h))
          (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
        simpa [remD, φ_X, d1Ψ, add_sub_cancel_left] using h_est
      have h_sup_rem : sSup (insert 0 ((fun X => ‖remD X‖) '' K)) ≤ (ε / (3 * C)) * ‖h‖ := by
        refine csSup_le (Set.insert_nonempty 0 _) ?_
        rintro y (rfl | ⟨X, hX, rfl⟩)
        · positivity
        · exact hrem_K X hX
      have h_bd := hC_bd remD (extendHolomorphicC hExt remD) hrem_diff
        (extendHolomorphicC_differentiableOn hExt hrem_diff)
        (extendHolomorphicC_eqOn hExt hrem_diff) (W₀ + v) hW_v
      calc ‖extendHolomorphicC hExt remD (W₀ + v)‖
          ≤ C * sSup (insert 0 ((fun X => ‖remD X‖) '' K)) := h_bd
        _ ≤ C * ((ε / (3 * C)) * ‖h‖) := mul_le_mul_of_nonneg_left h_sup_rem hC_pos.le
        _ = (ε / 3) * ‖h‖ := by field_simp [hC_pos.ne']
    have hT2 : ‖extendHolomorphicC hExt (d1Ψ h) (W₀ + v) - L₁ h‖ ≤ (ε / 3) * ‖h‖ := by
      dsimp [L₁, L₁_lm]
      by_cases hv0 : v = 0
      · subst hv0; simp only [add_zero, sub_self, norm_zero]; positivity
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let R : ℝ := r / (2 * ‖v‖)
        have hR_pos : 0 < R := by dsimp [R]; positivity
        let g : ℂ → ℂ := fun u => extendHolomorphicC hExt (d1Ψ h) (W₀ + u • v)
        have hg_diff : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
            DifferentiableAt ℂ g u := fun u hu => by
          rw [Metric.mem_closedBall, dist_zero_right] at hu
          have hu_v : W₀ + u • v ∈ Ω := by
            apply hL_sub
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
            calc ‖u‖ * ‖v‖ ≤ 1 * (r / 2) := mul_le_mul hu hv_r2 (norm_nonneg _) zero_le_one
              _ ≤ r := by linarith
          have hg_at := ((extendHolomorphicC_differentiableOn hExt (hd1_diff h) _
            hu_v).differentiableAt (hExt.1.mem_nhds hu_v))
          exact hg_at.comp u ((hasDerivAt_id u |>.smul_const v |>.const_add W₀).differentiableAt)
        have hg_deriv_bd : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
            ‖fderiv ℂ g u‖ ≤ (2 * C * M_fd / r) * ‖h‖ * ‖v‖ := fun u hu => by
          rw [Metric.mem_closedBall, dist_zero_right] at hu
          have hball_sub : Metric.closedBall u R ⊆ (fun w : ℂ => W₀ + w • v) ⁻¹' Ω := by
            intro w hw
            rw [Metric.mem_closedBall, dist_eq_norm] at hw
            apply hL_sub
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
            have hw_le : ‖w‖ ≤ 1 + R := by
              have hwu : w = u + (w - u) := (add_sub_cancel u w).symm
              rw [hwu]
              linarith [norm_add_le u (w - u), hu, hw]
            calc ‖w‖ * ‖v‖ ≤ (1 + R) * ‖v‖ := mul_le_mul_of_nonneg_right hw_le hv_pos.le
              _ = ‖v‖ + r / 2 := by dsimp [R]; field_simp [hv_pos.ne']
              _ ≤ r := by linarith
          have hdiff_on_R : DifferentiableOn ℂ g (Metric.closedBall u R) := by
            refine (extendHolomorphicC_differentiableOn hExt (hd1_diff h)).comp ?_ hball_sub
            exact ((differentiable_const W₀).add (differentiable_id.smul_const v)).differentiableOn
          have hdiffCl : DiffContOnCl ℂ g (Metric.ball u R) :=
            (hdiff_on_R.mono Metric.closure_ball_subset_closedBall).diffContOnCl
          have h_sph_bd : ∀ w ∈ Metric.sphere u R, ‖g w‖ ≤ C * M_fd * ‖h‖ := fun w hw => by
            apply hd1_K_bd h (W₀ + w • v)
            have hw_sub := hball_sub (Metric.sphere_subset_closedBall hw)
            rw [Set.mem_preimage] at hw_sub
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
            rw [Metric.mem_sphere, dist_eq_norm] at hw
            have hw_le : ‖w‖ ≤ 1 + R := by
              have hwu : w = u + (w - u) := (add_sub_cancel u w).symm
              rw [hwu]
              linarith [norm_add_le u (w - u), hu, hw]
            calc ‖w‖ * ‖v‖ ≤ (1 + R) * ‖v‖ := mul_le_mul_of_nonneg_right hw_le hv_pos.le
              _ = ‖v‖ + r / 2 := by dsimp [R]; field_simp [hv_pos.ne']
              _ ≤ r := by linarith
          have h_nd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hdiffCl h_sph_bd
          have hfd_norm : ‖fderiv ℂ g u‖ = ‖deriv g u‖ := by
            have hd := (hg_diff u (by
              simpa [Metric.mem_closedBall, dist_zero_right] using hu)).hasDerivAt
            have hfd_eq : fderiv ℂ g u = (1 : ℂ →L[ℂ] ℂ).smulRight (deriv g u) := by
              ext; simp [hd.hasFDerivAt.fderiv]
            rw [hfd_eq, ContinuousLinearMap.norm_smulRight_apply,
              show ‖(1 : ℂ →L[ℂ] ℂ)‖ = 1 from ContinuousLinearMap.norm_id, one_mul]
          rw [hfd_norm]
          refine h_nd.trans_eq ?_
          dsimp [R]; field_simp [hv_pos.ne', hr_pos.ne']
        have h_est := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
          hg_diff hg_deriv_bd (Metric.mem_closedBall_self zero_le_one)
          (by rw [Metric.mem_closedBall, dist_zero_right, norm_one])
        simp only [g, one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one] at h_est
        calc ‖extendHolomorphicC hExt (d1Ψ h) (W₀ + v) - extendHolomorphicC hExt (d1Ψ h) W₀‖
            ≤ (2 * C * M_fd / r) * ‖h‖ * ‖v‖ := h_est
          _ ≤ c₂ * ‖h‖ * ‖v‖ := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by dsimp [c₂]; linarith) (norm_nonneg h)) hv_pos.le
          _ ≤ c₂ * ‖h‖ * ((ε / 3) / c₂) :=
              mul_le_mul_of_nonneg_left hv_c2 (mul_nonneg hc₂_pos.le (norm_nonneg h))
          _ = (ε / 3) * ‖h‖ := by field_simp [hc₂_pos.ne']
    have hT3 : ‖Φ p₀ (W₀ + v) - Φ p₀ W₀ - L₂ v‖ ≤ (ε / 3) * ‖v‖ :=
      hδ₃_sub (by rw [Metric.mem_ball, dist_zero_right]; exact hv_δ₃)
    have h_split : Function.uncurry Φ ((p₀, W₀) + (h, v)) - Function.uncurry Φ (p₀, W₀) - L (h, v) =
        (Φ (p₀ + h) (W₀ + v) - Φ p₀ (W₀ + v) - extendHolomorphicC hExt (d1Ψ h) (W₀ + v)) +
        (extendHolomorphicC hExt (d1Ψ h) (W₀ + v) - L₁ h) +
        (Φ p₀ (W₀ + v) - Φ p₀ W₀ - L₂ v) := by
      simp only [Prod.mk_add_mk, Function.uncurry_apply_pair, L, ContinuousLinearMap.coprod_apply]
      ring
    change ‖Function.uncurry Φ ((p₀, W₀) + (h, v)) - Function.uncurry Φ (p₀, W₀) - L (h, v)‖ ≤
      ε * ‖(h, v)‖
    rw [h_split]
    have hmax1 : ‖h‖ ≤ ‖(h, v)‖ := le_max_left _ _
    have hmax2 : ‖v‖ ≤ ‖(h, v)‖ := le_max_right _ _
    calc ‖(Φ (p₀ + h) (W₀ + v) - Φ p₀ (W₀ + v) - extendHolomorphicC hExt (d1Ψ h) (W₀ + v)) +
            (extendHolomorphicC hExt (d1Ψ h) (W₀ + v) - L₁ h) +
            (Φ p₀ (W₀ + v) - Φ p₀ W₀ - L₂ v)‖
        ≤ ‖Φ (p₀ + h) (W₀ + v) - Φ p₀ (W₀ + v) - extendHolomorphicC hExt (d1Ψ h) (W₀ + v)‖ +
            ‖extendHolomorphicC hExt (d1Ψ h) (W₀ + v) - L₁ h‖ +
            ‖Φ p₀ (W₀ + v) - Φ p₀ W₀ - L₂ v‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (ε / 3) * ‖h‖ + (ε / 3) * ‖h‖ + (ε / 3) * ‖v‖ :=
          add_le_add (add_le_add hT1 hT2) hT3
      _ ≤ (ε / 3) * ‖(h, v)‖ + (ε / 3) * ‖(h, v)‖ + (ε / 3) * ‖(h, v)‖ := by gcongr
      _ = ε * ‖(h, v)‖ := by ring
  exact (h_has.differentiableAt).differentiableWithinAt

private def prodFinAddCLE (d m : ℕ) :
    ((Fin d → ℂ) × (Fin m → ℂ)) ≃L[ℂ] (Fin (d + m) → ℂ) :=
  let lin : ((Fin d → ℂ) × (Fin m → ℂ)) ≃ₗ[ℂ] (Fin (d + m) → ℂ) :=
    { toFun := fun p k => Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
      map_add' := fun p q => by
        ext k
        simp only [Pi.add_apply]
        rcases finSumFinEquiv.symm k with i | j <;> rfl
      map_smul' := fun c p => by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rcases finSumFinEquiv.symm k with i | j <;> rfl
      invFun := fun w =>
        (fun i => w (finSumFinEquiv (Sum.inl i)), fun j => w (finSumFinEquiv (Sum.inr j)))
      left_inv := fun p => by
        ext i
        · simp
        · simp
      right_inv := fun w => by
        ext k
        dsimp only
        rcases hk : finSumFinEquiv.symm k with i | j
        · change w (finSumFinEquiv (Sum.inl i)) = w k
          rw [← hk, Equiv.apply_symm_apply]
        · change w (finSumFinEquiv (Sum.inr j)) = w k
          rw [← hk, Equiv.apply_symm_apply] }
  lin.toContinuousLinearEquiv

lemma continuousOn_fderiv_of_differentiableOn_fin_prod {d m : ℕ}
    {U : Set ((Fin d → ℂ) × (Fin m → ℂ))} (hU : IsOpen U)
    {f : (Fin d → ℂ) × (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fderiv ℂ f) U := by
  let L := prodFinAddCLE d m
  let U' : Set (Fin (d + m) → ℂ) := L.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage L.symm.continuous
  let g : (Fin (d + m) → ℂ) → ℂ := f ∘ L.symm
  have hg : DifferentiableOn ℂ g U' := hf.comp L.symm.differentiableOn fun _ hw => hw
  have hdg : ContinuousOn (fderiv ℂ g) U' :=
    Distribution.continuousOn_fderiv_of_differentiableOn hU' hg
  have hcomp : ContinuousOn (fun p => (fderiv ℂ g (L p)).comp L.toContinuousLinearMap) U := by
    have hmap : Continuous
        (fun A : (Fin (d + m) → ℂ) →L[ℂ] ℂ => A.comp L.toContinuousLinearMap) :=
      ((ContinuousLinearMap.compL ℂ ((Fin d → ℂ) × (Fin m → ℂ))
        (Fin (d + m) → ℂ) ℂ).flip L.toContinuousLinearMap).continuous
    refine hmap.comp_continuousOn (hdg.comp L.continuous.continuousOn fun p hp => ?_)
    change L.symm (L p) ∈ U
    simpa using hp
  refine hcomp.congr fun p hp => ?_
  have hg_at : HasFDerivAt g (fderiv ℂ g (L p)) (L p) :=
    ((hg (L p) (by change L.symm (L p) ∈ U; simpa using hp)).differentiableAt
      (hU'.mem_nhds (by change L.symm (L p) ∈ U; simpa using hp))).hasFDerivAt
  have hfg_eq : f = g ∘ L := by
    ext q; simp [g]
  rw [hfg_eq]
  exact (hg_at.comp p L.toContinuousLinearMap.hasFDerivAt).fderiv

lemma continuousOn_fderiv_of_differentiableOn_cfg_prod {n m : ℕ}
    {U : Set ((Fin n → Fin 4 → ℂ) × (Fin m → ℂ))} (hU : IsOpen U)
    {f : (Fin n → Fin 4 → ℂ) × (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fderiv ℂ f) U := by
  let Lcfg := flattenCfgToCLM n
  let Linv := flattenCfgFromCLM n
  let e_lin : ((Fin n → Fin 4 → ℂ) × (Fin m → ℂ)) ≃ₗ[ℂ]
      ((Fin (n * 4) → ℂ) × (Fin m → ℂ)) :=
    { toFun := fun p => (Lcfg p.1, p.2)
      map_add' := fun p q => by simp [Lcfg]
      map_smul' := fun c p => by simp [Lcfg]
      invFun := fun q => (Linv q.1, q.2)
      left_inv := fun p => by ext <;> simp [Lcfg, Linv]
      right_inv := fun q => by ext <;> simp [Lcfg, Linv] }
  let L := e_lin.toContinuousLinearEquiv
  let U' : Set ((Fin (n * 4) → ℂ) × (Fin m → ℂ)) := L.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage L.symm.continuous
  let g : (Fin (n * 4) → ℂ) × (Fin m → ℂ) → ℂ := f ∘ L.symm
  have hg : DifferentiableOn ℂ g U' := hf.comp L.symm.differentiableOn fun _ hw => hw
  have hdg : ContinuousOn (fderiv ℂ g) U' :=
    continuousOn_fderiv_of_differentiableOn_fin_prod hU' hg
  have hcomp : ContinuousOn (fun p => (fderiv ℂ g (L p)).comp L.toContinuousLinearMap) U := by
    have hmap : Continuous (fun A : ((Fin (n * 4) → ℂ) × (Fin m → ℂ)) →L[ℂ] ℂ =>
        A.comp L.toContinuousLinearMap) :=
      ((ContinuousLinearMap.compL ℂ ((Fin n → Fin 4 → ℂ) × (Fin m → ℂ))
        ((Fin (n * 4) → ℂ) × (Fin m → ℂ)) ℂ).flip L.toContinuousLinearMap).continuous
    refine hmap.comp_continuousOn (hdg.comp L.continuous.continuousOn fun p hp => ?_)
    change L.symm (L p) ∈ U
    simpa using hp
  refine hcomp.congr fun p hp => ?_
  have hg_at : HasFDerivAt g (fderiv ℂ g (L p)) (L p) :=
    ((hg (L p) (by change L.symm (L p) ∈ U; simpa using hp)).differentiableAt
      (hU'.mem_nhds (by change L.symm (L p) ∈ U; simpa using hp))).hasFDerivAt
  have hfg_eq : f = g ∘ L := by
    ext q; simp [g]
  rw [hfg_eq]
  exact (hg_at.comp p L.toContinuousLinearMap.hasFDerivAt).fderiv

end

end QFT
