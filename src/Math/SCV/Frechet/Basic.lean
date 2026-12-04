import Math.SCV.HolomorphicExtension
import Math.SCV.DistributionEOW
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Complex.Liouville

open scoped Topology BigOperators
open Filter

namespace QFT

noncomputable section

def exhaustK {m : ℕ} (U : Set (Fin m → ℂ)) (n : ℕ) : Set (Fin m → ℂ) :=
  if U = Set.univ then Metric.closedBall 0 ((n : ℝ) + 1)
  else Metric.closedBall 0 ((n : ℝ) + 1) ∩ { z | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist z Uᶜ }

lemma isCompact_exhaustK {m : ℕ} (U : Set (Fin m → ℂ)) (n : ℕ) : IsCompact (exhaustK U n) := by
  dsimp [exhaustK]
  split_ifs
  · exact isCompact_closedBall 0 _
  · exact (isCompact_closedBall 0 _).inter_right
      (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ))

lemma exhaustK_subset {m : ℕ} (U : Set (Fin m → ℂ)) (n : ℕ) :
    exhaustK U n ⊆ U := by
  dsimp [exhaustK]
  split_ifs with hu
  · intro _ _; rw [hu]; exact Set.mem_univ _
  · rintro z ⟨_, hz⟩
    by_contra hzU
    have h0 : Metric.infDist z Uᶜ = 0 := Metric.infDist_zero_of_mem hzU
    have hz' : ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist z Uᶜ := hz
    rw [h0] at hz'
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith

lemma exhaustK_mono {m : ℕ} (U : Set (Fin m → ℂ)) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    exhaustK U n₁ ⊆ exhaustK U n₂ := by
  have hle : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  have hpos₁ : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
  have hinv : ((n₂ : ℝ) + 1)⁻¹ ≤ ((n₁ : ℝ) + 1)⁻¹ := inv_anti₀ hpos₁ hle
  dsimp [exhaustK]
  split_ifs
  · exact Metric.closedBall_subset_closedBall hle
  · rintro z ⟨hz1, hz2⟩
    exact ⟨Metric.closedBall_subset_closedBall hle hz1, hinv.trans hz2⟩

lemma exists_subset_exhaustK {m : ℕ} {U K : Set (Fin m → ℂ)}
    (hU : IsOpen U) (hK_comp : IsCompact K) (hK_sub : K ⊆ U) :
    ∃ n : ℕ, K ⊆ exhaustK U n := by
  rcases Set.eq_empty_or_nonempty K with rfl | hK_ne
  · exact ⟨0, Set.empty_subset _⟩
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge R
  by_cases hu : U = Set.univ
  · refine ⟨n₁, fun z hz => ?_⟩
    dsimp [exhaustK]
    simp only [hu, ↓reduceIte]
    exact Metric.closedBall_subset_closedBall (by linarith) (hR hz)
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_compl.mpr hu
    obtain ⟨z₀, hz₀_K, hz₀_min⟩ :=
      hK_comp.exists_isMinOn hK_ne (Metric.continuous_infDist_pt Uᶜ).continuousOn
    have h_ne0 : Metric.infDist z₀ Uᶜ ≠ 0 := by
      have hz₀_Uc : z₀ ∉ Uᶜ := fun h => h (hK_sub hz₀_K)
      exact fun h0 => hz₀_Uc ((hU.isClosed_compl.mem_iff_infDist_zero hUc_ne).mpr h0)
    have h_pos : 0 < Metric.infDist z₀ Uᶜ :=
      lt_of_le_of_ne Metric.infDist_nonneg h_ne0.symm
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge (Metric.infDist z₀ Uᶜ)⁻¹
    let N : ℕ := max n₁ n₂
    refine ⟨N, fun z hz => ?_⟩
    dsimp [exhaustK]
    simp only [hu, ↓reduceIte]
    have hmax1 : (n₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left n₁ n₂
    have hmax2 : (n₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right n₁ n₂
    refine ⟨Metric.closedBall_subset_closedBall (by linarith) (hR hz), ?_⟩
    have hinv : (Metric.infDist z₀ Uᶜ)⁻¹ ≤ (N : ℝ) + 1 := by linarith
    have hle : ((N : ℝ) + 1)⁻¹ ≤ Metric.infDist z₀ Uᶜ :=
      (inv_le_comm₀ (by positivity) h_pos).mpr hinv
    exact hle.trans (hz₀_min hz)

private lemma pi_single_norm_le_one {m : ℕ} (j : Fin m) :
    ‖(Pi.single j (1 : ℂ) : Fin m → ℂ)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma proj_opNorm_le_one {m : ℕ} (j : Fin m) :
    ‖ContinuousLinearMap.proj (R := ℂ) (ι := Fin m) (φ := fun _ => ℂ) j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [ContinuousLinearMap.proj_apply, one_mul]
  exact norm_le_pi_norm w j

theorem differentiableOn_of_tendstoUniformlyOn_compact
    {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {F : ℕ → (Fin m → ℂ) → ℂ} {f : (Fin m → ℂ) → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) U)
    (h_unif : ∀ K : Set (Fin m → ℂ), IsCompact K → K ⊆ U →
      TendstoUniformlyOn F f Filter.atTop K) :
    DifferentiableOn ℂ f U := by
  intro z₀ hz₀
  rcases Metric.isOpen_iff.mp hU z₀ hz₀ with ⟨r₀, hr₀_pos, hr₀_sub⟩
  let r : ℝ := r₀ / 3
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let K₂ : Set (Fin m → ℂ) := Metric.closedBall z₀ (2 * r)
  have hK₂_comp : IsCompact K₂ := isCompact_closedBall z₀ _
  have hK₂_sub : K₂ ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hr₀_sub
  have hf_cont_K₂ : ContinuousOn f K₂ :=
    (h_unif K₂ hK₂_comp hK₂_sub).continuousOn
      (Filter.Eventually.of_forall fun k => (hF k).continuousOn.mono hK₂_sub).frequently
  have h_in_K₂ : ∀ z ∈ Metric.ball z₀ r, ∀ ζ ∈ Metric.closedBall (0 : ℂ) r,
      ∀ j : Fin m, z + ζ • (Pi.single j (1 : ℂ) : Fin m → ℂ) ∈ K₂ := by
    intro z hz ζ hζ j
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖z + ζ • Pi.single j 1 - z₀‖
        = ‖(z - z₀) + ζ • Pi.single j 1‖ := by abel_nf
      _ ≤ ‖z - z₀‖ + ‖ζ • (Pi.single j 1 : Fin m → ℂ)‖ := norm_add_le _ _
      _ = ‖z - z₀‖ + ‖ζ‖ * ‖(Pi.single j 1 : Fin m → ℂ)‖ := by rw [norm_smul]
      _ ≤ r + r * 1 := by
          refine add_le_add hz.le ?_
          exact mul_le_mul hζ (pi_single_norm_le_one j) (norm_nonneg _) hr_pos.le
      _ = 2 * r := by ring
  have h_in_U_ball : ∀ z ∈ Metric.ball z₀ r, ∀ ζ ∈ Metric.ball (0 : ℂ) (3 * r / 2),
      ∀ j : Fin m, z + ζ • (Pi.single j (1 : ℂ) : Fin m → ℂ) ∈ U := by
    intro z hz ζ hζ j
    apply hr₀_sub
    rw [Metric.mem_ball, dist_eq_norm] at hz hζ ⊢
    rw [sub_zero] at hζ
    calc ‖z + ζ • Pi.single j 1 - z₀‖
        = ‖(z - z₀) + ζ • Pi.single j 1‖ := by abel_nf
      _ ≤ ‖z - z₀‖ + ‖ζ‖ * ‖(Pi.single j 1 : Fin m → ℂ)‖ := by
          rw [← norm_smul]; exact norm_add_le _ _
      _ < r + (3 * r / 2) * 1 := by
          have hmul : ‖ζ‖ * ‖(Pi.single j 1 : Fin m → ℂ)‖ ≤ (3 * r / 2) * 1 :=
            mul_le_mul hζ.le (pi_single_norm_le_one j) (norm_nonneg _) (by positivity)
          linarith
      _ < r₀ := by dsimp [r]; linarith
  let cderivSlice : ℕ → Fin m → (Fin m → ℂ) → ℂ := fun k j z =>
    Complex.cderiv r (fun ζ : ℂ => F k (z + ζ • Pi.single j 1)) 0
  let cderivLim : Fin m → (Fin m → ℂ) → ℂ := fun j z =>
    Complex.cderiv r (fun ζ : ℂ => f (z + ζ • Pi.single j 1)) 0
  have hcderiv_eq : ∀ k : ℕ, ∀ z ∈ Metric.ball z₀ r, ∀ j : Fin m,
      cderivSlice k j z = fderiv ℂ (F k) z (Pi.single j 1) := by
    intro k z hz j
    have hz_U : z ∈ U := hr₀_sub (Metric.ball_subset_ball (by dsimp [r]; linarith) hz)
    have hdiff_line : DifferentiableOn ℂ
        (fun ζ : ℂ => F k (z + ζ • Pi.single j 1)) (Metric.ball (0 : ℂ) (3 * r / 2)) := by
      refine (hF k).comp ?_ fun ζ hζ => h_in_U_ball z hz ζ hζ j
      exact ((differentiable_const z).add
        (differentiable_id.smul_const _)).differentiableOn
    have hcd := Complex.cderiv_eq_deriv Metric.isOpen_ball hdiff_line hr_pos
      (Metric.closedBall_subset_ball (by linarith))
    dsimp [cderivSlice]
    rw [hcd]
    have hdf : HasFDerivAt (F k) (fderiv ℂ (F k) z) z :=
      ((hF k z hz_U).differentiableAt (hU.mem_nhds hz_U)).hasFDerivAt
    have hlin : HasDerivAt (fun ζ : ℂ => z + ζ • (Pi.single j 1 : Fin m → ℂ))
        (Pi.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const _).const_add z
    have hcomp : HasDerivAt (fun ζ : ℂ => F k (z + ζ • Pi.single j 1))
        (fderiv ℂ (F k) z (Pi.single j 1)) 0 := by
      have hdf' : HasFDerivAt (F k) (fderiv ℂ (F k) z) (z + (0 : ℂ) • Pi.single j 1) := by
        simpa using hdf
      exact hdf'.comp_hasDerivAt 0 hlin
    exact hcomp.deriv
  let L : (Fin m → ℂ) → ((Fin m → ℂ) →L[ℂ] ℂ) := fun z =>
    ∑ j : Fin m, (cderivLim j z) • ContinuousLinearMap.proj (R := ℂ) j
  have h_unif_fderiv : TendstoUniformlyOn (fun k => fderiv ℂ (F k)) L Filter.atTop
      (Metric.ball z₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let ε' : ℝ := (ε / ((m : ℝ) + 1)) * r
    have hε' : 0 < ε' := by dsimp [ε']; positivity
    have h_ev := (Metric.tendstoUniformlyOn_iff.mp (h_unif K₂ hK₂_comp hK₂_sub)) ε' hε'
    filter_upwards [h_ev] with k hk z hz
    rw [dist_eq_norm, norm_sub_rev]
    have h_eqL : fderiv ℂ (F k) z =
        ∑ j : Fin m, (cderivSlice k j z) • ContinuousLinearMap.proj (R := ℂ) j := by
      conv_lhs => rw [Distribution.clm_pi_eq_sum_proj (fderiv ℂ (F k) z)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hcderiv_eq k z hz j]
    rw [h_eqL, ← Finset.sum_sub_distrib]
    have h_term : ∀ j : Fin m,
        ‖(cderivSlice k j z) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j -
          (cderivLim j z) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j‖ ≤
          ε / ((m : ℝ) + 1) := by
      intro j
      rw [← sub_smul, norm_smul]
      have hsph_K₂ : ∀ ζ ∈ Metric.sphere (0 : ℂ) r,
          z + ζ • (Pi.single j 1 : Fin m → ℂ) ∈ K₂ := fun ζ hζ =>
        h_in_K₂ z hz ζ (Metric.sphere_subset_closedBall hζ) j
      have h_line_diff : ContinuousOn
          (fun ζ : ℂ => F k (z + ζ • Pi.single j 1)) (Metric.sphere (0 : ℂ) r) := by
        refine (hF k).continuousOn.comp ?_ fun ζ hζ => hK₂_sub (hsph_K₂ ζ hζ)
        exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have h_lim_cont : ContinuousOn
          (fun ζ : ℂ => f (z + ζ • Pi.single j 1)) (Metric.sphere (0 : ℂ) r) := by
        refine hf_cont_K₂.comp ?_ hsph_K₂
        exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have h_diff_lt : ∀ ζ ∈ Metric.sphere (0 : ℂ) r,
          ‖F k (z + ζ • Pi.single j 1) - f (z + ζ • Pi.single j 1)‖ < ε' := by
        intro ζ hζ
        rw [← dist_eq_norm, dist_comm]
        exact hk _ (hsph_K₂ ζ hζ)
      have hcd_lt : ‖cderivSlice k j z - cderivLim j z‖ < ε' / r :=
        Complex.norm_cderiv_sub_lt hr_pos h_diff_lt h_line_diff h_lim_cont
      have hcd_eq : ‖cderivSlice k j z - cderivLim j z‖ < ε / ((m : ℝ) + 1) := by
        have hdiv : ε' / r = ε / ((m : ℝ) + 1) := by
          dsimp [ε']; exact mul_div_cancel_right₀ _ hr_pos.ne'
        rwa [hdiv] at hcd_lt
      calc ‖cderivSlice k j z - cderivLim j z‖ *
              ‖ContinuousLinearMap.proj (R := ℂ) (ι := Fin m) (φ := fun _ => ℂ) j‖
          ≤ ‖cderivSlice k j z - cderivLim j z‖ * 1 :=
            mul_le_mul_of_nonneg_left (proj_opNorm_le_one j) (norm_nonneg _)
        _ ≤ ε / ((m : ℝ) + 1) := by rw [mul_one]; exact hcd_eq.le
    calc ‖∑ j : Fin m, ((cderivSlice k j z) • ContinuousLinearMap.proj (R := ℂ) j -
            (cderivLim j z) • ContinuousLinearMap.proj (R := ℂ) j)‖
        ≤ ∑ j : Fin m, ‖(cderivSlice k j z) • ContinuousLinearMap.proj (R := ℂ) j -
            (cderivLim j z) • ContinuousLinearMap.proj (R := ℂ) j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin m, ε / ((m : ℝ) + 1) := Finset.sum_le_sum fun j _ => h_term j
      _ = (m : ℝ) * (ε / ((m : ℝ) + 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ < ε := by
          have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hlt : (m : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm1).mpr (by linarith)
          calc (m : ℝ) * (ε / ((m : ℝ) + 1)) = ((m : ℝ) / ((m : ℝ) + 1)) * ε := by ring
            _ < 1 * ε := mul_lt_mul_of_pos_right hlt hε
            _ = ε := one_mul ε
  have h_pt : ∀ z ∈ Metric.ball z₀ r, Tendsto (fun k => F k z) Filter.atTop (𝓝 (f z)) := by
    intro z hz
    have hK_tend : TendstoUniformlyOn F f Filter.atTop K₂ := h_unif K₂ hK₂_comp hK₂_sub
    exact hK_tend.tendsto_at (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hz))
  have h_hasFDeriv : ∀ k : ℕ, ∀ z ∈ Metric.ball z₀ r,
      HasFDerivAt (F k) (fderiv ℂ (F k) z) z := by
    intro k z hz
    have hz_U : z ∈ U := hK₂_sub (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith) hz))
    exact ((hF k z hz_U).differentiableAt (hU.mem_nhds hz_U)).hasFDerivAt
  exact (hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball h_unif_fderiv
    h_hasFDeriv h_pt (Metric.mem_ball_self hr_pos)).differentiableAt.differentiableWithinAt

private def extendZero {m : ℕ} (U : Set (Fin m → ℂ)) (f : U → ℂ) : (Fin m → ℂ) → ℂ := by
  classical
  exact fun z => if h : z ∈ U then f ⟨z, h⟩ else 0

private lemma extendZero_apply {m : ℕ} {U : Set (Fin m → ℂ)} (f : U → ℂ) {z : Fin m → ℂ}
    (hz : z ∈ U) : extendZero U f z = f ⟨z, hz⟩ := by
  classical
  dsimp [extendZero]
  simp only [hz, ↓reduceDIte]

structure HoloSpace {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) where
  toFun : U → ℂ
  diff : DifferentiableOn ℂ (extendZero (U : Set (Fin m → ℂ)) toFun) (U : Set (Fin m → ℂ))

lemma HoloSpace.ext {m : ℕ} {U : TopologicalSpace.Opens (Fin m → ℂ)}
    {f g : HoloSpace U} (h : ∀ z : U, f.toFun z = g.toFun z) : f = g := by
  cases f; cases g; congr 1; exact funext h

private lemma extendZero_add {m : ℕ} (U : Set (Fin m → ℂ)) (f g : U → ℂ) :
    extendZero U (fun z => f z + g z) = extendZero U f + extendZero U g := by
  classical
  ext z
  dsimp [extendZero]
  split_ifs <;> simp

private lemma extendZero_neg {m : ℕ} (U : Set (Fin m → ℂ)) (f : U → ℂ) :
    extendZero U (fun z => -f z) = -extendZero U f := by
  classical
  ext z
  dsimp [extendZero]
  split_ifs <;> simp

private lemma extendZero_smul {m : ℕ} (U : Set (Fin m → ℂ)) (c : ℂ) (f : U → ℂ) :
    extendZero U (fun z => c * f z) = fun z => c * extendZero U f z := by
  classical
  ext z
  dsimp [extendZero]
  split_ifs <;> simp

private lemma extendZero_zero {m : ℕ} (U : Set (Fin m → ℂ)) :
    extendZero U (fun _ => (0 : ℂ)) = 0 := by
  classical
  ext z
  dsimp [extendZero]
  split_ifs <;> rfl

private instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) : Zero (HoloSpace U) where
  zero := ⟨fun _ => 0, by
    change DifferentiableOn ℂ (extendZero (U : Set (Fin m → ℂ)) fun _ => (0 : ℂ))
      (U : Set (Fin m → ℂ))
    rw [extendZero_zero]
    exact differentiableOn_const 0⟩

private instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) : Add (HoloSpace U) where
  add f g := ⟨fun z => f.toFun z + g.toFun z, by
    change DifferentiableOn ℂ (extendZero (U : Set (Fin m → ℂ)) (fun z => f.toFun z + g.toFun z))
      (U : Set (Fin m → ℂ))
    rw [extendZero_add]; exact f.diff.add g.diff⟩

private instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) : Neg (HoloSpace U) where
  neg f := ⟨fun z => -f.toFun z, by
    change DifferentiableOn ℂ (extendZero (U : Set (Fin m → ℂ)) (fun z => -f.toFun z))
      (U : Set (Fin m → ℂ))
    rw [extendZero_neg]; exact f.diff.neg⟩

private instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) : Sub (HoloSpace U) where
  sub f g := f + (-g)

private instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) : SMul ℂ (HoloSpace U) where
  smul c f := ⟨fun z => c * f.toFun z, by
    change DifferentiableOn ℂ (extendZero (U : Set (Fin m → ℂ)) (fun z => c * f.toFun z))
      (U : Set (Fin m → ℂ))
    rw [extendZero_smul]; exact f.diff.const_mul c⟩

private instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) : SMul ℕ (HoloSpace U) where
  smul n f := nsmulRec n f

private instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) : SMul ℤ (HoloSpace U) where
  smul n f := zsmulRec (nsmulRec) n f

private instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) :
    AddCommGroup (HoloSpace U) where
  add_assoc _ _ _ := HoloSpace.ext fun _ => add_assoc _ _ _
  zero_add _ := HoloSpace.ext fun _ => zero_add _
  add_zero _ := HoloSpace.ext fun _ => add_zero _
  add_comm _ _ := HoloSpace.ext fun _ => add_comm _ _
  neg_add_cancel _ := HoloSpace.ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul n f := nsmulRec n f
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul n f := zsmulRec nsmulRec n f
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) :
    Module ℂ (HoloSpace U) where
  one_smul _ := HoloSpace.ext fun _ => one_mul _
  mul_smul _ _ _ := HoloSpace.ext fun _ => mul_assoc _ _ _
  smul_zero _ := HoloSpace.ext fun _ => mul_zero _
  smul_add _ _ _ := HoloSpace.ext fun _ => mul_add _ _ _
  add_smul _ _ _ := HoloSpace.ext fun _ => add_mul _ _ _
  zero_smul _ := HoloSpace.ext fun _ => zero_mul _

def seminormK {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (n : ℕ) (f : HoloSpace U) : ℝ :=
  sSup (insert 0 ((fun z : U => ‖f.toFun z‖) '' (Subtype.val ⁻¹' exhaustK (U : Set _) n)))

private lemma seminormK_bddAbove {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (n : ℕ) (f : HoloSpace U) :
    BddAbove (insert 0 ((fun z : U => ‖f.toFun z‖) ''
      (Subtype.val ⁻¹' exhaustK (U : Set _) n))) := by
  have hK_sub : exhaustK (U : Set (Fin m → ℂ)) n ⊆ (U : Set (Fin m → ℂ)) :=
    exhaustK_subset (U : Set (Fin m → ℂ)) n
  have hcont : ContinuousOn (fun z => ‖extendZero (U : Set (Fin m → ℂ)) f.toFun z‖)
      (exhaustK (U : Set (Fin m → ℂ)) n) :=
    (f.diff.continuousOn.mono hK_sub).norm
  obtain ⟨M, hM⟩ := ((isCompact_exhaustK (U : Set (Fin m → ℂ)) n).image_of_continuousOn
    hcont).bddAbove
  refine ⟨max M 0, ?_⟩
  rintro y (rfl | ⟨z, hz, rfl⟩)
  · exact le_max_right _ _
  · have hmem : extendZero (U : Set (Fin m → ℂ)) f.toFun z.1 = f.toFun z :=
      extendZero_apply f.toFun z.2
    dsimp only
    rw [← hmem]
    exact (hM ⟨z.1, hz, rfl⟩).trans (le_max_left _ _)

private lemma seminormK_nonneg {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (n : ℕ) (f : HoloSpace U) : 0 ≤ seminormK U n f :=
  le_csSup (seminormK_bddAbove U n f) (Set.mem_insert 0 _)

lemma norm_le_seminormK {m : ℕ} {U : TopologicalSpace.Opens (Fin m → ℂ)}
    {n : ℕ} (f : HoloSpace U) {z : U} (hz : z.1 ∈ exhaustK (U : Set (Fin m → ℂ)) n) :
    ‖f.toFun z‖ ≤ seminormK U n f :=
  le_csSup (seminormK_bddAbove U n f) (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩)

lemma seminormK_le_iff {m : ℕ} {U : TopologicalSpace.Opens (Fin m → ℂ)}
    {n : ℕ} {f : HoloSpace U} {M : ℝ} (hM : 0 ≤ M) :
    seminormK U n f ≤ M ↔ ∀ z : U, z.1 ∈ exhaustK (U : Set (Fin m → ℂ)) n → ‖f.toFun z‖ ≤ M := by
  constructor
  · intro h z hz
    exact (norm_le_seminormK f hz).trans h
  · intro h
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro y (rfl | ⟨z, hz, rfl⟩)
    · exact hM
    · exact h z hz

lemma seminormK_zero {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) (n : ℕ) :
    seminormK U n 0 = 0 := by
  refine le_antisymm ((seminormK_le_iff le_rfl).mpr fun _ _ => ?_) (seminormK_nonneg U n 0)
  change ‖(0 : ℂ)‖ ≤ 0; simp

private lemma seminormK_neg {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) (n : ℕ)
    (f : HoloSpace U) : seminormK U n (-f) = seminormK U n f := by
  have heq : ∀ z : U, ‖(-f).toFun z‖ = ‖f.toFun z‖ := fun z => norm_neg _
  dsimp [seminormK]
  congr 2; ext y; simp [heq]

lemma seminormK_add_le {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) (n : ℕ)
    (f g : HoloSpace U) : seminormK U n (f + g) ≤ seminormK U n f + seminormK U n g := by
  refine (seminormK_le_iff (add_nonneg (seminormK_nonneg U n f)
    (seminormK_nonneg U n g))).mpr fun z hz => ?_
  change ‖f.toFun z + g.toFun z‖ ≤ seminormK U n f + seminormK U n g
  exact (norm_add_le _ _).trans (add_le_add (norm_le_seminormK f hz) (norm_le_seminormK g hz))

private lemma seminormK_sub_le {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) (n : ℕ)
    (f g : HoloSpace U) : seminormK U n (f - g) ≤ seminormK U n f + seminormK U n g := by
  change seminormK U n (f + (-g)) ≤ _
  exact (seminormK_add_le U n f (-g)).trans_eq (by rw [seminormK_neg])

lemma seminormK_smul {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) (n : ℕ)
    (c : ℂ) (f : HoloSpace U) : seminormK U n (c • f) = ‖c‖ * seminormK U n f := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (0 : ℂ) • f = 0 := zero_smul ℂ f
    rw [h0, seminormK_zero, norm_zero, zero_mul]
  · refine le_antisymm ?_ ?_
    · refine (seminormK_le_iff (mul_nonneg (norm_nonneg c) (seminormK_nonneg U n f))).mpr
        fun z hz => ?_
      change ‖c * f.toFun z‖ ≤ ‖c‖ * seminormK U n f
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_seminormK f hz) (norm_nonneg c)
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have h_le : seminormK U n f ≤ seminormK U n (c • f) / ‖c‖ := by
        refine (seminormK_le_iff (div_nonneg (seminormK_nonneg U n (c • f)) hc_pos.le)).mpr
          fun z hz => ?_
        rw [le_div_iff₀' hc_pos, ← norm_mul]
        exact norm_le_seminormK (c • f) hz
      exact (mul_le_mul_of_nonneg_left h_le hc_pos.le).trans_eq (mul_div_cancel₀ _ hc_pos.ne')

lemma seminormK_mono {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (f : HoloSpace U) : seminormK U n₁ f ≤ seminormK U n₂ f :=
  (seminormK_le_iff (seminormK_nonneg U n₂ f)).mpr fun _ hz =>
    norm_le_seminormK f (exhaustK_mono (U : Set (Fin m → ℂ)) h hz)

def holoDist {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (f g : HoloSpace U) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ n * min 1 (seminormK U n (f - g))

private lemma holoDist_summable {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (f : HoloSpace U) :
    Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * min 1 (seminormK U n f) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) summable_geometric_two
  · exact mul_nonneg (by positivity) (le_min zero_le_one (seminormK_nonneg U n f))
  · calc (1 / 2 : ℝ) ^ n * min 1 (seminormK U n f)
        ≤ (1 / 2 : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = (1 / 2 : ℝ) ^ n := mul_one _

private lemma holoDist_self {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (f : HoloSpace U) : holoDist U f f = 0 := by
  have hsub : f - f = 0 := sub_self f
  dsimp [holoDist]
  rw [hsub]
  simp [seminormK_zero]

private lemma holoDist_comm {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (f g : HoloSpace U) : holoDist U f g = holoDist U g f := by
  have hneg : g - f = -(f - g) := by abel
  dsimp [holoDist]
  simp only [hneg, seminormK_neg]

private lemma holoDist_triangle {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (f g h : HoloSpace U) : holoDist U f h ≤ holoDist U f g + holoDist U g h := by
  have hs1 := holoDist_summable U (f - g)
  have hs2 := holoDist_summable U (g - h)
  have hs3 := holoDist_summable U (f - h)
  rw [holoDist, holoDist, holoDist, ← hs1.tsum_add hs2]
  refine hs3.tsum_le_tsum (fun n => ?_) (hs1.add hs2)
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hadd : f - h = (f - g) + (g - h) := by abel
  rw [hadd]
  have h01 : 0 ≤ min 1 (seminormK U n (f - g)) :=
    le_min zero_le_one (seminormK_nonneg U n _)
  have h02 : 0 ≤ min 1 (seminormK U n (g - h)) :=
    le_min zero_le_one (seminormK_nonneg U n _)
  rcases le_total 1 (seminormK U n (f - g)) with h1 | h1
  · rw [min_eq_left h1]
    exact (min_le_left _ _).trans (by linarith)
  · rcases le_total 1 (seminormK U n (g - h)) with h2 | h2
    · rw [min_eq_left h2]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h1, min_eq_right h2]
      exact (min_le_right _ _).trans (seminormK_add_le U n (f - g) (g - h))

private lemma eq_of_holoDist_eq_zero {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    {f g : HoloSpace U} (h : holoDist U f g = 0) : f = g := by
  have hs := holoDist_summable U (f - g)
  have h0 : ∀ n : ℕ, (1 / 2 : ℝ) ^ n * min 1 (seminormK U n (f - g)) = 0 := fun n => by
    have hle : (1 / 2 : ℝ) ^ n * min 1 (seminormK U n (f - g)) ≤ holoDist U f g :=
      hs.le_tsum n fun k _ =>
        mul_nonneg (by positivity) (le_min zero_le_one (seminormK_nonneg U k _))
    have hge : 0 ≤ (1 / 2 : ℝ) ^ n * min 1 (seminormK U n (f - g)) :=
      mul_nonneg (by positivity) (le_min zero_le_one (seminormK_nonneg U n _))
    linarith
  have hsn : ∀ n : ℕ, seminormK U n (f - g) = 0 := fun n => by
    have hm : min 1 (seminormK U n (f - g)) = 0 :=
      (mul_eq_zero.mp (h0 n)).resolve_left (by positivity)
    rcases min_cases 1 (seminormK U n (f - g)) with ⟨h_eq, _⟩ | ⟨h_eq, _⟩
    · exfalso; linarith
    · exact h_eq.symm.trans hm
  refine HoloSpace.ext fun z => ?_
  obtain ⟨n, hn⟩ := exists_subset_exhaustK U.isOpen isCompact_singleton
    (Set.singleton_subset_iff.mpr z.2)
  have hnorm : ‖(f - g).toFun z‖ ≤ seminormK U n (f - g) :=
    norm_le_seminormK (f - g) (hn (Set.mem_singleton z.1))
  rw [hsn n] at hnorm
  have hz0 : (f - g).toFun z = 0 := norm_le_zero_iff.mp hnorm
  exact sub_eq_zero.mp hz0

private noncomputable instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) :
    MetricSpace (HoloSpace U) where
  dist := holoDist U
  dist_self := holoDist_self U
  dist_comm := holoDist_comm U
  dist_triangle := holoDist_triangle U
  eq_of_dist_eq_zero := fun {_ _} h => eq_of_holoDist_eq_zero U h

private lemma holoDist_term_le {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (n : ℕ) (f g : HoloSpace U) :
    (1 / 2 : ℝ) ^ n * min 1 (seminormK U n (f - g)) ≤ dist f g :=
  (holoDist_summable U (f - g)).le_tsum n fun k _ =>
    mul_nonneg (by positivity) (le_min zero_le_one (seminormK_nonneg U k _))

lemma seminormK_lt_of_dist_lt {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (n : ℕ) {ε : ℝ} (_hε : 0 < ε) (hε1 : ε < 1) {f g : HoloSpace U}
    (hd : dist f g < (1 / 2 : ℝ) ^ n * ε) :
    seminormK U n (f - g) < ε := by
  have h1 := (holoDist_term_le U n f g).trans_lt hd
  have hm : min 1 (seminormK U n (f - g)) < ε :=
    lt_of_mul_lt_mul_left h1 (by positivity)
  exact (min_lt_iff.mp hm).elim (fun h1 => absurd hε1 (not_lt.mpr h1.le)) id

lemma holoDist_le_of_seminormK_le {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    {N : ℕ} {f g : HoloSpace U} {δ : ℝ} (hδ : 0 ≤ δ) (hN : seminormK U N (f - g) ≤ δ) :
    dist f g ≤ 2 * δ + (1 / 2 : ℝ) ^ N := by
  let g_seq : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n * min 1 (seminormK U n (f - g))
  have hs : Summable g_seq := holoDist_summable U (f - g)
  have hsplit : ∑' n : ℕ, g_seq n =
      (∑ n ∈ Finset.range (N + 1), g_seq n) + ∑' k : ℕ, g_seq (k + (N + 1)) :=
    (hs.sum_add_tsum_nat_add (N + 1)).symm
  change holoDist U f g ≤ 2 * δ + (1 / 2 : ℝ) ^ N
  dsimp [holoDist]
  change (∑' n : ℕ, g_seq n) ≤ 2 * δ + (1 / 2 : ℝ) ^ N
  rw [hsplit]
  have hhead : ∑ n ∈ Finset.range (N + 1), g_seq n ≤ 2 * δ := by
    have hterm : ∀ n ∈ Finset.range (N + 1), g_seq n ≤ (1 / 2 : ℝ) ^ n * δ := fun n hn => by
      dsimp [g_seq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (min_le_right _ _).trans
        ((seminormK_mono U (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) (f - g)).trans hN)
    calc ∑ n ∈ Finset.range (N + 1), g_seq n
        ≤ ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n * δ := Finset.sum_le_sum hterm
      _ = (∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ n) * δ := by rw [Finset.sum_mul]
      _ ≤ 2 * δ := by
          refine mul_le_mul_of_nonneg_right ?_ hδ
          have hle := summable_geometric_two.sum_le_tsum (Finset.range (N + 1))
            (fun _ _ => by positivity)
          rwa [tsum_geometric_two] at hle
  have htail : ∑' k : ℕ, g_seq (k + (N + 1)) ≤ (1 / 2 : ℝ) ^ N := by
    have hs_tail : Summable (fun k : ℕ => g_seq (k + (N + 1))) :=
      (summable_nat_add_iff (N + 1)).mpr hs
    have hs_ub : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k) :=
      summable_geometric_two.const_smul ((1 / 2 : ℝ) ^ (N + 1))
    have h_le : ∀ k : ℕ, g_seq (k + (N + 1)) ≤ (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k :=
      fun k => by
        dsimp [g_seq]
        calc (1 / 2 : ℝ) ^ (k + (N + 1)) * min 1 (seminormK U (k + (N + 1)) (f - g))
            ≤ (1 / 2 : ℝ) ^ (k + (N + 1)) * 1 :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ = (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := by
              rw [mul_one, pow_add, mul_comm]
    calc ∑' k : ℕ, g_seq (k + (N + 1))
        ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ k := hs_tail.tsum_le_tsum h_le hs_ub
      _ = (1 / 2 : ℝ) ^ (N + 1) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
      _ = (1 / 2 : ℝ) ^ (N + 1) * 2 := by rw [tsum_geometric_two]
      _ = (1 / 2 : ℝ) ^ N := by rw [pow_succ]; ring
  linarith

private instance {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) :
    CompleteSpace (HoloSpace U) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h_pt_cauchy : ∀ z : U, CauchySeq (fun k => (u k).toFun z) := by
    intro z
    obtain ⟨n, hn⟩ := exists_subset_exhaustK U.isOpen isCompact_singleton
      (Set.singleton_subset_iff.mpr z.2)
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    let ε' : ℝ := min (1 / 2) ε
    have hε' : 0 < ε' := lt_min (by norm_num) hε
    have hε'1 : ε' < 1 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨N, hN⟩ := hu ((1 / 2 : ℝ) ^ n * ε') (by positivity)
    refine ⟨N, fun p hp q hq => ?_⟩
    have hsn := seminormK_lt_of_dist_lt U n hε' hε'1 (hN p hp q hq)
    have hnorm := (norm_le_seminormK (u p - u q) (hn (Set.mem_singleton z.1))).trans_lt hsn
    change dist ((u p).toFun z) ((u q).toFun z) < ε
    rw [dist_eq_norm]
    exact hnorm.trans_le (min_le_right _ _)
  let limVal : U → ℂ := fun z => limUnder Filter.atTop (fun k => (u k).toFun z)
  have h_lim_pt : ∀ z : U, Tendsto (fun k => (u k).toFun z) Filter.atTop (𝓝 (limVal z)) :=
    fun z => (cauchySeq_tendsto_of_complete (h_pt_cauchy z)).choose_spec |> fun _ =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h_pt_cauchy z))
  have h_unif_exhaust : ∀ n : ℕ, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N,
      ∀ z : U, z.1 ∈ exhaustK (U : Set (Fin m → ℂ)) n → ‖(u k).toFun z - limVal z‖ ≤ ε := by
    intro n ε hε
    rw [Metric.cauchySeq_iff] at hu
    let ε' : ℝ := min (1 / 2) ε
    have hε' : 0 < ε' := lt_min (by norm_num) hε
    have hε'1 : ε' < 1 := (min_le_left _ _).trans_lt (by norm_num)
    obtain ⟨N, hN⟩ := hu ((1 / 2 : ℝ) ^ n * ε') (by positivity)
    refine ⟨N, fun k hk z hz => ?_⟩
    have h_ev : ∀ᶠ q in Filter.atTop, ‖(u k).toFun z - (u q).toFun z‖ ≤ ε' := by
      filter_upwards [Filter.eventually_ge_atTop N] with q hq
      have hsn := seminormK_lt_of_dist_lt U n hε' hε'1 (hN k hk q hq)
      exact (norm_le_seminormK (u k - u q) hz).trans hsn.le
    have h_t : Tendsto (fun q => ‖(u k).toFun z - (u q).toFun z‖) Filter.atTop
        (𝓝 ‖(u k).toFun z - limVal z‖) :=
      ((tendsto_const_nhds.sub (h_lim_pt z)).norm)
    exact (le_of_tendsto h_t h_ev).trans (min_le_right _ _)
  have h_diff_lim : DifferentiableOn ℂ (extendZero (U : Set (Fin m → ℂ)) limVal)
      (U : Set (Fin m → ℂ)) := by
    refine differentiableOn_of_tendstoUniformlyOn_compact U.isOpen
      (fun k => (u k).diff) fun K hK_comp hK_sub => ?_
    obtain ⟨n, hn⟩ := exists_subset_exhaustK U.isOpen hK_comp hK_sub
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := h_unif_exhaust n (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop N] with k hk z hz
    have hzU : z ∈ (U : Set (Fin m → ℂ)) := hK_sub hz
    rw [dist_eq_norm, extendZero_apply _ hzU, extendZero_apply _ hzU, norm_sub_rev]
    exact (hN k hk ⟨z, hzU⟩ (hn hz)).trans_lt (half_lt_self hε)
  let uLim : HoloSpace U := ⟨limVal, h_diff_lim⟩
  refine ⟨uLim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN_pow⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨M, hM⟩ := h_unif_exhaust N (ε / 4) (by positivity)
  refine ⟨M, fun k hk => ?_⟩
  have hsn : seminormK U N (u k - uLim) ≤ ε / 4 :=
    (seminormK_le_iff (by positivity)).mpr fun z hz => hM k hk z hz
  have hd := holoDist_le_of_seminormK_le U (by positivity) hsn
  linarith

private lemma holo_continuous_sub {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) :
    Continuous (fun p : HoloSpace U × HoloSpace U => p.1 - p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨a, b⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨a', b'⟩ hab => ?_⟩
  have ha : dist a' a < ε / 2 := (max_lt_iff.mp hab).1
  have hb : dist b' b < ε / 2 := (max_lt_iff.mp hab).2
  have hle : dist (a' - b') (a - b) ≤ dist a' a + dist b' b := by
    have hdiff : (a' - b') - (a - b) = (a' - a) - (b' - b) := by abel
    have hs1 := holoDist_summable U (a' - a)
    have hs2 := holoDist_summable U (b' - b)
    have hs3 := holoDist_summable U ((a' - a) - (b' - b))
    change holoDist U (a' - b') (a - b) ≤ holoDist U a' a + holoDist U b' b
    rw [holoDist, holoDist, holoDist, hdiff, ← hs1.tsum_add hs2]
    refine hs3.tsum_le_tsum (fun n => ?_) (hs1.add hs2)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total 1 (seminormK U n (a' - a)) with h1 | h1
    · rw [min_eq_left h1]
      exact (min_le_left _ _).trans (by
        linarith [le_min zero_le_one (seminormK_nonneg U n (b' - b))])
    · rcases le_total 1 (seminormK U n (b' - b)) with h2 | h2
      · rw [min_eq_left h2]
        exact (min_le_left _ _).trans (by
          linarith [le_min zero_le_one (seminormK_nonneg U n (a' - a))])
      · rw [min_eq_right h1, min_eq_right h2]
        exact (min_le_right _ _).trans (seminormK_sub_le U n (a' - a) (b' - b))
  linarith

private lemma holo_continuous_smul {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ)) (c : ℂ) :
    Continuous (fun f : HoloSpace U => c • f) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  let t : ℝ := min (1 / 2) (ε / (4 * (‖c‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨(1 / 2 : ℝ) ^ N * t, by positivity, fun g hg => ?_⟩
  have hsn : seminormK U N (g - f) < t := seminormK_lt_of_dist_lt U N ht_pos ht1 hg
  have hsm : seminormK U N (c • g - c • f) ≤ ε / 4 := by
    rw [← smul_sub, seminormK_smul]
    calc ‖c‖ * seminormK U N (g - f)
        ≤ (‖c‖ + 1) * t := mul_le_mul (by linarith) hsn.le (seminormK_nonneg U N _) (by positivity)
      _ ≤ (‖c‖ + 1) * (ε / (4 * (‖c‖ + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 4 := by
          have hc1 : ‖c‖ + 1 ≠ 0 := by positivity
          field_simp [hc1]
  have hd := holoDist_le_of_seminormK_le U (by positivity) hsm
  linarith

def toHolo {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U) {f : (Fin m → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f U) : HoloSpace ⟨U, hU⟩ where
  toFun z := f z.1
  diff := hf.congr fun _ hz =>
    extendZero_apply (fun w : (⟨U, hU⟩ : TopologicalSpace.Opens _) => f w.1) hz

private lemma extendZero_toHolo_eqOn {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
    Set.EqOn (extendZero U (toHolo hU hf).toFun) f U := fun _ hz =>
  extendZero_apply _ hz

def resHolo {m : ℕ} {D Ω : Set (Fin m → ℂ)} (hD : IsOpen D) (hΩ : IsOpen Ω)
    (hD_sub : D ⊆ Ω) (F : HoloSpace ⟨Ω, hΩ⟩) : HoloSpace ⟨D, hD⟩ where
  toFun z := F.toFun ⟨z.1, hD_sub z.2⟩
  diff := by
    intro z hz
    have h_sub_diff : DifferentiableOn ℂ
        (extendZero Ω F.toFun) D := F.diff.mono hD_sub
    exact (h_sub_diff.congr fun w hw =>
      (extendZero_apply _ hw).trans (extendZero_apply F.toFun (hD_sub hw)).symm) z hz

private lemma resHolo_sub {m : ℕ} {D Ω : Set (Fin m → ℂ)} (hD : IsOpen D) (hΩ : IsOpen Ω)
    (hD_sub : D ⊆ Ω) (F₁ F₂ : HoloSpace ⟨Ω, hΩ⟩) :
    resHolo hD hΩ hD_sub (F₁ - F₂) = resHolo hD hΩ hD_sub F₁ - resHolo hD hΩ hD_sub F₂ :=
  HoloSpace.ext fun _ => rfl

private lemma resHolo_smul {m : ℕ} {D Ω : Set (Fin m → ℂ)} (hD : IsOpen D) (hΩ : IsOpen Ω)
    (hD_sub : D ⊆ Ω) (c : ℂ) (F : HoloSpace ⟨Ω, hΩ⟩) :
    resHolo hD hΩ hD_sub (c • F) = c • resHolo hD hΩ hD_sub F :=
  HoloSpace.ext fun _ => rfl

lemma resHolo_add {m : ℕ} {D Ω : Set (Fin m → ℂ)} (hD : IsOpen D) (hΩ : IsOpen Ω)
    (hD_sub : D ⊆ Ω) (F₁ F₂ : HoloSpace ⟨Ω, hΩ⟩) :
    resHolo hD hΩ hD_sub (F₁ + F₂) = resHolo hD hΩ hD_sub F₁ + resHolo hD hΩ hD_sub F₂ :=
  HoloSpace.ext fun _ => rfl

private lemma resHolo_zero {m : ℕ} {D Ω : Set (Fin m → ℂ)} (hD : IsOpen D) (hΩ : IsOpen Ω)
    (hD_sub : D ⊆ Ω) : resHolo hD hΩ hD_sub 0 = 0 :=
  HoloSpace.ext fun _ => rfl

lemma resHolo_continuous {m : ℕ} {D Ω : Set (Fin m → ℂ)} (hD : IsOpen D) (hΩ : IsOpen Ω)
    (hD_sub : D ⊆ Ω) : Continuous (resHolo hD hΩ hD_sub) := by
  rw [Metric.continuous_iff]
  intro F ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨M, hM⟩ := exists_subset_exhaustK hΩ (isCompact_exhaustK D N)
    ((exhaustK_subset D N).trans hD_sub)
  let t : ℝ := min (1 / 2) (ε / 4)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨(1 / 2 : ℝ) ^ M * t, by positivity, fun G hG => ?_⟩
  have hsn_M : seminormK ⟨Ω, hΩ⟩ M (G - F) < t := seminormK_lt_of_dist_lt ⟨Ω, hΩ⟩ M ht_pos ht1 hG
  have hsn_N : seminormK ⟨D, hD⟩ N (resHolo hD hΩ hD_sub G - resHolo hD hΩ hD_sub F) ≤ ε / 4 := by
    rw [← resHolo_sub]
    refine (seminormK_le_iff (by positivity)).mpr fun z hz => ?_
    exact (norm_le_seminormK (G - F) (hM hz)).trans (hsn_M.le.trans (min_le_right _ _))
  have hd := holoDist_le_of_seminormK_le ⟨D, hD⟩ (by positivity) hsn_N
  linarith

private lemma resHolo_surjective {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hExt : IsHolomorphicExtensionDomainC D Ω) :
    Function.Surjective (resHolo hD_open hExt.1 hExt.2.2.1) := by
  intro g
  obtain ⟨F, hF_diff, hF_eq⟩ := hExt.2.2.2 (extendZero D g.toFun) g.diff
  refine ⟨toHolo hExt.1 hF_diff, HoloSpace.ext fun z => ?_⟩
  exact (hF_eq z.2).trans (extendZero_apply g.toFun z.2)

lemma resHolo_unique {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) (hExt : IsHolomorphicExtensionDomainC D Ω)
    {F₁ F₂ : HoloSpace ⟨Ω, hExt.1⟩}
    (h : resHolo hD_open hExt.1 hExt.2.2.1 F₁ = resHolo hD_open hExt.1 hExt.2.2.1 F₂) :
    F₁ = F₂ := by
  have heq : Set.EqOn (extendZero Ω F₁.toFun) (extendZero Ω F₂.toFun) Ω := by
    refine holomorphicExtensionC_unique hExt.1 hExt.2.1.isPreconnected hD_open hD_ne hExt.2.2.1
      F₁.diff F₂.diff ?_ (fun _ _ => rfl)
    intro z hz
    rw [extendZero_apply _ (hExt.2.2.1 hz), extendZero_apply _ (hExt.2.2.1 hz)]
    have hz_eq := congrArg (fun x : HoloSpace ⟨D, hD_open⟩ => x.toFun ⟨z, hz⟩) h
    exact hz_eq
  refine HoloSpace.ext fun z => ?_
  have heq' := heq z.2
  exact (extendZero_apply F₁.toFun z.2).symm.trans (heq'.trans (extendZero_apply F₂.toFun z.2))

private lemma dist_add_left_holo {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (a b : HoloSpace U) : dist (a + b) a = dist b 0 := by
  change holoDist U (a + b) a = holoDist U b 0
  have h1 : (a + b) - a = b := by abel
  have h2 : b - 0 = b := sub_zero b
  dsimp [holoDist]
  rw [h1, h2]

lemma dist_sub_left_holo {m : ℕ} (U : TopologicalSpace.Opens (Fin m → ℂ))
    (a b : HoloSpace U) : dist (a - b) a = dist b 0 := by
  change holoDist U (a - b) a = holoDist U b 0
  have h1 : (a - b) - a = -b := by abel
  have h2 : b - 0 = b := sub_zero b
  dsimp [holoDist]
  rw [h1, h2]
  simp only [seminormK_neg]

lemma baire_open_ball_subset_closure {m : ℕ} {D Ω : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hExt : IsHolomorphicExtensionDomainC D Ω) (k : ℕ) :
    ∃ δ > 0, δ ≤ (1 / 2 : ℝ) ^ k ∧
      Metric.ball (0 : HoloSpace ⟨D, hD_open⟩) δ ⊆
        closure (resHolo hD_open hExt.1 hExt.2.2.1 ''
          { F : HoloSpace ⟨Ω, hExt.1⟩ | seminormK ⟨Ω, hExt.1⟩ k F ≤ (1 / 2 : ℝ) ^ k }) := by
  let UΩ := (⟨Ω, hExt.1⟩ : TopologicalSpace.Opens (Fin m → ℂ))
  let UD := (⟨D, hD_open⟩ : TopologicalSpace.Opens (Fin m → ℂ))
  let R := resHolo hD_open hExt.1 hExt.2.2.1
  let Wk : Set (HoloSpace UΩ) := { F | seminormK UΩ k F ≤ (1 / 2 : ℝ) ^ k }
  let S : ℕ → Set (HoloSpace UD) := fun M =>
    closure (R '' ((fun F : HoloSpace UΩ => ((M + 1 : ℝ) : ℂ) • F) '' Wk))
  have hcov : ⋃ M : ℕ, S M = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) fun g _ => ?_
    obtain ⟨F, rfl⟩ := resHolo_surjective hD_open hExt g
    obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ k * seminormK UΩ k F)
    refine Set.mem_iUnion.mpr ⟨M, subset_closure ⟨F, ?_, rfl⟩⟩
    have hMp : (0 : ℝ) < M + 1 := by positivity
    refine ⟨((M + 1 : ℝ)⁻¹ : ℂ) • F, ?_, ?_⟩
    · change seminormK UΩ k (((M + 1 : ℝ)⁻¹ : ℂ) • F) ≤ (1 / 2 : ℝ) ^ k
      rw [seminormK_smul, norm_inv,
        show ‖((M + 1 : ℝ) : ℂ)‖ = (M : ℝ) + 1 by rw [Complex.norm_real,
          Real.norm_of_nonneg hMp.le]]
      have h_pow : ((2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow]
      rw [inv_mul_le_iff₀ hMp]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      calc seminormK UΩ k F = ((2 : ℝ) ^ k * seminormK UΩ k F) * (1 / 2 : ℝ) ^ k := by
            rw [← h_pow]; field_simp [h2k.ne']
        _ ≤ (M : ℝ) * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hM (by positivity)
        _ ≤ ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
            refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · dsimp only
      rw [smul_smul]
      have hmul : ((M + 1 : ℝ) : ℂ) * ((M + 1 : ℝ)⁻¹ : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ hMp.ne'
      rw [hmul, one_smul]
  have : BaireSpace (HoloSpace UD) := BaireSpace.of_completelyPseudoMetrizable
  have h_int : ∃ M : ℕ, (interior (S M)).Nonempty :=
    nonempty_interior_of_iUnion_of_closed (fun M => isClosed_closure) hcov
  rcases h_int with ⟨M, a, ha⟩
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha) with ⟨ε, hε, haε⟩
  let c : ℂ := ((2 * ((M : ℝ) + 1) : ℝ) : ℂ)
  have hcont_c : Continuous (fun g : HoloSpace UD => c • g) := holo_continuous_smul UD c
  have h0_pre : (fun g : HoloSpace UD => c • g) ⁻¹' Metric.ball (0 : HoloSpace UD) ε ∈
      𝓝 (0 : HoloSpace UD) :=
    hcont_c.continuousAt.preimage_mem_nhds (by simpa [c] using Metric.ball_mem_nhds 0 hε)
  rcases Metric.mem_nhds_iff.mp h0_pre with ⟨δ₀, hδ₀, hδ₀_sub⟩
  let δ : ℝ := min δ₀ ((1 / 2 : ℝ) ^ k)
  refine ⟨δ, lt_min hδ₀ (by positivity), min_le_right _ _, fun g hg => ?_⟩
  have hcg_ball : c • g ∈ Metric.ball (0 : HoloSpace UD) ε :=
    hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hg)
  have h_a_cg : a + c • g ∈ S M := by
    refine haε ?_
    rw [Metric.mem_ball, dist_add_left_holo]
    exact Metric.mem_ball.mp hcg_ball
  have h_a : a ∈ S M := haε (Metric.mem_ball_self hε)
  have h_diff_cl : c • g ∈ closure (R '' ((fun F : HoloSpace UΩ =>
      (2 : ℂ) • F) ''
        { F : HoloSpace UΩ | seminormK UΩ k F ≤ ((M + 1 : ℝ)) * (1 / 2 : ℝ) ^ k })) := by
    let T_im := R '' ((fun F : HoloSpace UΩ => ((M + 1 : ℝ) : ℂ) • F) '' Wk)
    have hsub_eq : c • g = (a + c • g) - a := by abel
    rw [hsub_eq]
    have hcont_sub : Continuous (fun p : HoloSpace UD × HoloSpace UD => p.1 - p.2) :=
      holo_continuous_sub UD
    have hmem_prod : (a + c • g, a) ∈ closure (T_im ×ˢ T_im) := by
      rw [closure_prod_eq]
      exact ⟨h_a_cg, h_a⟩
    have himg := hcont_sub.continuousOn.image_closure
      (Set.mem_image_of_mem (fun p : HoloSpace UD × HoloSpace UD => p.1 - p.2) hmem_prod)
    have hT_sub : (fun p : HoloSpace UD × HoloSpace UD => p.1 - p.2) '' (T_im ×ˢ T_im) ⊆
        R '' ((fun F : HoloSpace UΩ => (2 : ℂ) • F) ''
          { F : HoloSpace UΩ | seminormK UΩ k F ≤ ((M + 1 : ℝ)) * (1 / 2 : ℝ) ^ k }) := by
      rintro _ ⟨⟨y₁, y₂⟩, ⟨⟨F₁, ⟨G₁, hG₁, rfl⟩, rfl⟩, ⟨F₂, ⟨G₂, hG₂, rfl⟩, rfl⟩⟩, rfl⟩
      refine ⟨((M + 1 : ℝ) : ℂ) • (G₁ - G₂), ⟨((M + 1 : ℝ) / 2 : ℂ) • (G₁ - G₂), ?_, ?_⟩, ?_⟩
      · have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        change seminormK UΩ k (((M + 1 : ℝ) / 2 : ℂ) • (G₁ - G₂)) ≤ _
        rw [seminormK_smul, Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg hM1.le,
          Complex.norm_ofNat]
        calc ((M : ℝ) + 1) / 2 * seminormK UΩ k (G₁ - G₂)
            ≤ ((M : ℝ) + 1) / 2 * (seminormK UΩ k G₁ + seminormK UΩ k G₂) :=
              mul_le_mul_of_nonneg_left (seminormK_sub_le UΩ k G₁ G₂) (by positivity)
          _ ≤ ((M : ℝ) + 1) / 2 * ((1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left (add_le_add hG₁ hG₂) (by positivity)
          _ = ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by ring
      · dsimp only
        rw [smul_smul]
        congr 1
        push_cast
        ring
      · exact HoloSpace.ext fun _ => mul_sub _ _ _
    exact closure_mono hT_sub himg
  have hMp : (0 : ℝ) < M + 1 := by positivity
  have hc_inv : c⁻¹ • (c • g) = g := by
    have hc_ne : c ≠ 0 := by dsimp [c]; exact_mod_cast (by positivity : 2 * ((M : ℝ) + 1) ≠ 0)
    rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  rw [← hc_inv]
  have himg2 := (holo_continuous_smul UD c⁻¹).continuousOn.image_closure
    (Set.mem_image_of_mem (fun x : HoloSpace UD => c⁻¹ • x) h_diff_cl)
  have himg_sub : (fun x : HoloSpace UD => c⁻¹ • x) ''
      (R '' ((fun F : HoloSpace UΩ => (2 : ℂ) • F) ''
        { F : HoloSpace UΩ | seminormK UΩ k F ≤ ((M + 1 : ℝ)) * (1 / 2 : ℝ) ^ k })) ⊆
      R '' Wk := by
    rintro _ ⟨_, ⟨F, ⟨G, hG, rfl⟩, rfl⟩, rfl⟩
    refine ⟨c⁻¹ • ((2 : ℂ) • G), ?_, ?_⟩
    · change seminormK UΩ k (c⁻¹ • ((2 : ℂ) • G)) ≤ (1 / 2 : ℝ) ^ k
      rw [smul_smul, seminormK_smul, norm_mul, norm_inv, Complex.norm_ofNat,
        show c = ((2 * ((M : ℝ) + 1) : ℝ) : ℂ) from rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      calc (2 * ((M : ℝ) + 1))⁻¹ * 2 * seminormK UΩ k G
          ≤ (2 * ((M : ℝ) + 1))⁻¹ * 2 * (((M : ℝ) + 1) * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hG (by positivity)
        _ = (1 / 2 : ℝ) ^ k := by field_simp [hMp.ne']
    · exact HoloSpace.ext fun _ => rfl
  exact closure_mono himg_sub himg2


end

end QFT
