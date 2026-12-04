import QFT.Envelope.Core.Statements

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Filter Complex Matrix

namespace QFT

noncomputable section

private lemma fin4_cases (μ : Fin 4) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by
  fin_cases μ <;> simp

private lemma mi_add_left (u v w : Fin 4 → ℝ) :
    minkowskiInner (u + v) w = minkowskiInner u w + minkowskiInner v w := by
  simp only [minkowskiInner_explicit, Pi.add_apply]
  ring

private lemma mi_add_right (u v w : Fin 4 → ℝ) :
    minkowskiInner u (v + w) = minkowskiInner u v + minkowskiInner u w := by
  simp only [minkowskiInner_explicit, Pi.add_apply]
  ring

lemma mi_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner (c • u) v = c * minkowskiInner u v := by
  simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
  ring

lemma mi_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner u (c • v) = c * minkowskiInner u v := by
  simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
  ring

private lemma mi_symm (u v : Fin 4 → ℝ) :
    minkowskiInner u v = minkowskiInner v u := by
  simp only [minkowskiInner_explicit]
  ring

private lemma mi_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    minkowskiInner (∑ i ∈ s, f i) v = ∑ i ∈ s, minkowskiInner (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minkowskiInner_explicit]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mi_add_left, ih]

private lemma mi_sum_right {ι : Type*} (s : Finset ι) (u : Fin 4 → ℝ) (f : ι → Fin 4 → ℝ) :
    minkowskiInner u (∑ i ∈ s, f i) = ∑ i ∈ s, minkowskiInner u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minkowskiInner_explicit]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mi_add_right, ih]

lemma forwardTube_add_const {n : ℕ} (c : Fin 4 → ℂ) {z : Fin n → Fin 4 → ℂ}
    (hz : z ∈ forward_tube_n n) :
    (fun i => z i + c) ∈ forward_tube_n n := by
  intro i hi
  have hsub : (z i + c) - (z ⟨i.val + 1, hi⟩ + c) = z i - z ⟨i.val + 1, hi⟩ := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hsub]
  exact hz i hi

lemma track2A_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Target_Track2A_UnivalentSpacelikeDomain n := by
  refine ⟨Set.univ, ?_, ?_, ?_, Set.subset_univ _,
    fun _ _ _ => Set.mem_univ _, fun _ _ _ => Set.mem_univ _⟩
  · rw [permutedExtendedTube_eq_univ_of_le_one hn]
    exact isHolomorphicExtensionDomain_self isOpen_univ isConnected_univ
  · rw [permutedExtendedTube_eq_univ_of_le_one hn]
    exact isAnalyticExtensionDomain_self isOpen_univ isConnected_univ
  · intro z _ i j hij
    exact False.elim (hij (Fin.ext (by omega)))

lemma track2B_of_track2A {n : ℕ}
    (hA : Target_Track2A_UnivalentSpacelikeDomain n) :
    Target_Track2B_WightmanSpacelikeExtension n := by
  obtain ⟨Ω, h_hol, h_an, hΩ_cut, hΩ_ts, hΩ_perm, hΩ_trans⟩ := hA
  refine ⟨Ω, h_hol.1, h_hol.2.1, h_hol.2.2.1, hΩ_cut, hΩ_ts, hΩ_perm, hΩ_trans, ?_⟩
  intro ι _ _ R W η hη E h_cov hperm
  have h_ext : ∀ α : Fin n → ι, ∃ F : (Fin n → Fin 4 → ℂ) → ℂ,
      AnalyticOnNhd ℂ F Ω ∧
      Set.EqOn F (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) :=
    fun α => h_an.2.2.2 _ (analyticOnNhd_wightmanPermutedTubeExt R W hη E h_cov hperm α)
  choose F hF_an hF_eq using h_ext
  refine ⟨F, fun α => ⟨hF_an α, hF_eq α, fun z hz => ?_, fun G hG_diff hG_eq => ?_⟩, ?_, ?_⟩
  · rw [hF_eq α (forward_tube_subset_permutedExtendedTube n hz)]
    exact wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hz
  · exact holomorphicExtension_unique h_hol.1 h_hol.2.1.isPreconnected
      (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n).nonempty
      h_hol.2.2.1 hG_diff (hF_an α).differentiableOn hG_eq (hF_eq α)
  · intro π α z hz
    let L : (Fin n → Fin 4 → ℂ) → (Fin n → Fin 4 → ℂ) := fun w => w ∘ π
    have hL_diff : Differentiable ℂ L :=
      differentiable_pi.mpr fun i => differentiable_apply (π i)
    let G₁ : (Fin n → Fin 4 → ℂ) → ℂ := fun w => F (α ∘ π) (L w)
    let G₂ : (Fin n → Fin 4 → ℂ) → ℂ := fun w => η ^ permInversions π * F α w
    have hG₁_diff : DifferentiableOn ℂ G₁ Ω :=
      (hF_an (α ∘ π)).differentiableOn.comp hL_diff.differentiableOn fun w hw => hΩ_perm π w hw
    have hG₂_diff : DifferentiableOn ℂ G₂ Ω := (hF_an α).differentiableOn.const_mul _
    have h_on_pet : Set.EqOn G₁ G₂ (permutedExtendedTube n) := by
      intro w hw
      have hwπ : w ∘ π ∈ permutedExtendedTube n := permutedExtendedTube_perm_invariant n π hw
      dsimp [G₁, G₂, L]
      rw [hF_eq (α ∘ π) hwπ, hF_eq α hw]
      exact wightmanPermutedTubeExt_perm R W hη E hperm π α hw
    exact holomorphicExtension_unique h_hol.1 h_hol.2.1.isPreconnected
      (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n).nonempty
      h_hol.2.2.1 hG₁_diff hG₂_diff h_on_pet (fun _ _ => rfl) hz
  · intro α c h_tr z hz
    let T : (Fin n → Fin 4 → ℂ) → (Fin n → Fin 4 → ℂ) := fun w => fun i => w i + c
    have hT_diff : Differentiable ℂ T :=
      differentiable_pi.mpr fun i => (differentiable_apply i).add (differentiable_const c)
    let G₁ : (Fin n → Fin 4 → ℂ) → ℂ := fun w => F α (T w)
    have hG₁_diff : DifferentiableOn ℂ G₁ Ω :=
      (hF_an α).differentiableOn.comp hT_diff.differentiableOn fun w hw => hΩ_trans c w hw
    have h_on_fwd : Set.EqOn G₁ (F α) (forward_tube_n n) := by
      intro w hw
      have hw_add : T w ∈ forward_tube_n n := forwardTube_add_const c hw
      dsimp [G₁]
      rw [hF_eq α (forward_tube_subset_permutedExtendedTube n hw_add),
        wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hw_add,
        h_tr w hw,
        hF_eq α (forward_tube_subset_permutedExtendedTube n hw),
        wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hw]
    exact differentiableOn_eqOn_of_isPreconnected h_hol.1 h_hol.2.1.isPreconnected
      hG₁_diff (hF_an α).differentiableOn (forward_tube_n_isOpen n)
      ((forward_tube_subset_permutedExtendedTube n).trans h_hol.2.2.1)
      (forward_tube_n_nonempty n) h_on_fwd hz

lemma coeReal_totallySpacelike_subset_pairwiseCutDomain (n : ℕ) :
    coeReal n '' totallySpacelike n ⊆ pairwiseCutDomain n := by
  rintro _ ⟨x, hx, rfl⟩ i j hij
  have hdiff : coeReal n x i - coeReal n x j = fun μ => ((x i μ - x j μ : ℝ) : ℂ) := by
    ext μ
    simp [coeReal]
  have hsq : complexMinkowskiSq (coeReal n x i - coeReal n x j) =
      ((minkowskiInner (x i - x j) (x i - x j) : ℝ) : ℂ) := by
    rw [hdiff, complexMinkowskiSq_coeReal]
    rfl
  rw [hsq]
  intro ⟨_, hre⟩
  have hlt : minkowskiInner (x i - x j) (x i - x j) < 0 := hx i j hij
  simp only [Complex.ofReal_re] at hre
  linarith

lemma mem_closure_permutedExtendedTube_of_im_const {n : ℕ} {z₀ : Fin n → Fin 4 → ℂ}
    (him : ∀ i j : Fin n, ∀ μ : Fin 4, (z₀ i μ).im = (z₀ j μ).im) :
    z₀ ∈ closure (permutedExtendedTube n) := by
  let seq : ℕ → Fin n → Fin 4 → ℂ := fun m i μ =>
    if μ = 0 then z₀ i 0 - Complex.I * (((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) *
        (((n : ℝ) - (i.val : ℝ) : ℝ) : ℂ)
    else z₀ i μ
  have h_mem : ∀ m : ℕ, seq m ∈ permutedExtendedTube n := fun m => by
    apply forward_tube_subset_permutedExtendedTube n
    intro i hi
    let j : Fin n := ⟨i.val + 1, hi⟩
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h0 : -((seq m i - seq m j) 0).im = 1 / ((m : ℝ) + 1) := by
      simp only [seq, Pi.sub_apply, ↓reduceIte, Complex.sub_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      have hij_im : (z₀ i 0).im = (z₀ j 0).im := him i j 0
      have hjv : (j.val : ℝ) = (i.val : ℝ) + 1 := by
        dsimp [j]
        exact_mod_cast rfl
      rw [hij_im, hjv]
      ring
    have hsp : ∀ μ : Fin 4, μ ≠ 0 → -((seq m i - seq m j) μ).im = 0 := fun μ hμ => by
      simp only [seq, Pi.sub_apply, ite_eq_right hμ, Complex.sub_im]
      rw [him i j μ]
      ring
    refine ⟨by change -((seq m i - seq m j) 0).im > 0; rw [h0]; exact hm_pos, ?_⟩
    rw [minkowskiInner_explicit, h0, hsp 1 (by decide), hsp 2 (by decide), hsp 3 (by decide)]
    nlinarith [sq_pos_of_pos hm_pos]
  have h_tend : Tendsto seq atTop (𝓝 z₀) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      simp only [seq, ↓reduceIte]
      have h_inv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h_c : Tendsto (fun m : ℕ =>
          z₀ i 0 - Complex.I * (((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) *
            (((n : ℝ) - (i.val : ℝ) : ℝ) : ℂ))
          atTop (𝓝 (z₀ i 0 - Complex.I * ((0 : ℝ) : ℂ) *
            (((n : ℝ) - (i.val : ℝ) : ℝ) : ℂ))) :=
        tendsto_const_nhds.sub
          ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp h_inv)).mul
            tendsto_const_nhds)
      simpa using h_c
    · simp only [seq, ite_eq_right hμ]
      exact tendsto_const_nhds
  exact mem_closure_of_tendsto h_tend (Eventually.of_forall h_mem)

noncomputable def xDamp {n : ℕ} (x₀ : Fin n → Fin 4 → ℝ) (lam : ℝ) :
    Fin n → Fin 4 → ℝ :=
  fun i μ => if μ = 0 then lam * x₀ i 0 else x₀ i μ

lemma continuous_xDamp {n : ℕ} (x₀ : Fin n → Fin 4 → ℝ) :
    Continuous (xDamp x₀) := by
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  by_cases hμ : μ = 0
  · subst hμ
    simp only [xDamp, ↓reduceIte]
    exact continuous_id.mul continuous_const
  · simp only [xDamp, ite_eq_right hμ]
    exact continuous_const

lemma xDamp_mem_totallySpacelike {n : ℕ} {x₀ : Fin n → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike n) {lam : ℝ} (hlam : |lam| ≤ 1) :
    xDamp x₀ lam ∈ totallySpacelike n := by
  intro i j hij
  have hsp := hx₀ i j hij
  change minkowskiInner (x₀ i - x₀ j) (x₀ i - x₀ j) < 0 at hsp
  change minkowskiInner (xDamp x₀ lam i - xDamp x₀ lam j)
    (xDamp x₀ lam i - xDamp x₀ lam j) < 0
  rw [minkowskiInner_explicit] at hsp ⊢
  have hd0 : (xDamp x₀ lam i - xDamp x₀ lam j) 0 = lam * (x₀ i 0 - x₀ j 0) := by
    simp only [xDamp, Pi.sub_apply, ↓reduceIte]
    ring
  have hd1 : (xDamp x₀ lam i - xDamp x₀ lam j) 1 = x₀ i 1 - x₀ j 1 := rfl
  have hd2 : (xDamp x₀ lam i - xDamp x₀ lam j) 2 = x₀ i 2 - x₀ j 2 := rfl
  have hd3 : (xDamp x₀ lam i - xDamp x₀ lam j) 3 = x₀ i 3 - x₀ j 3 := rfl
  rw [hd0, hd1, hd2, hd3]
  have hsq : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
  have hlt : (lam * (x₀ i 0 - x₀ j 0)) * (lam * (x₀ i 0 - x₀ j 0)) ≤
      (x₀ i 0 - x₀ j 0) * (x₀ i 0 - x₀ j 0) := by
    have hdx : 0 ≤ (x₀ i 0 - x₀ j 0) ^ 2 := sq_nonneg _
    nlinarith
  simp only [Pi.sub_apply] at hsp
  linarith

private lemma exists_spatial_dir_injective {n : ℕ} (y : Fin n → Fin 4 → ℝ)
    (hy_sp : y ∈ totallySpacelike n) (hy0 : ∀ i, y i 0 = 0) :
    ∃ e : Fin 3 → ℝ, Function.Injective fun i : Fin n => ∑ a : Fin 3, y i (Fin.succ a) * e a := by
  let polyOf : Fin n → Fin n → Polynomial ℝ := fun i j =>
    Polynomial.C (y i 1 - y j 1) + Polynomial.C (y i 2 - y j 2) * Polynomial.X +
      Polynomial.C (y i 3 - y j 3) * Polynomial.X ^ 2
  have hpoly_ne : ∀ {i j : Fin n}, i ≠ j → polyOf i j ≠ 0 := by
    intro i j hij hzero
    have hsp := hy_sp i j hij
    change minkowskiInner (y i - y j) (y i - y j) < 0 at hsp
    rw [minkowskiInner_explicit] at hsp
    have hc0 : (polyOf i j).eval 0 = 0 := by rw [hzero, Polynomial.eval_zero]
    have hc1 : (polyOf i j).eval 1 = 0 := by rw [hzero, Polynomial.eval_zero]
    have hcm1 : (polyOf i j).eval (-1) = 0 := by rw [hzero, Polynomial.eval_zero]
    simp only [polyOf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow] at hc0 hc1 hcm1
    have h1 : y i 1 - y j 1 = 0 := by linarith
    have h2 : y i 2 - y j 2 = 0 := by linarith
    have h3 : y i 3 - y j 3 = 0 := by linarith
    simp only [Pi.sub_apply, hy0 i, hy0 j, h1, h2, h3] at hsp
    norm_num at hsp
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let P : Polynomial ℝ := ∏ p ∈ pairs, polyOf p.1 p.2
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact hpoly_ne (Finset.mem_filter.mp hp).2.ne
  obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  have ht_eval : P.eval t ≠ 0 := by
    intro hev
    apply ht_not
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP_ne).mpr hev
  have hpair_eval : ∀ {i j : Fin n}, i < j → (polyOf i j).eval t ≠ 0 := by
    intro i j hij hev
    apply ht_eval
    dsimp only [P]
    rw [Polynomial.eval_prod]
    have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hzero' : (fun p : Fin n × Fin n => (polyOf p.1 p.2).eval t) (i, j) = 0 := hev
    exact Finset.prod_eq_zero hp hzero'
  let e : Fin 3 → ℝ := ![1, t, t ^ 2]
  refine ⟨e, fun i j heq => ?_⟩
  by_contra hij
  have hdiff0 : (∑ a : Fin 3, (y i (Fin.succ a) - y j (Fin.succ a)) * e a) = 0 := by
    have h1 : (∑ a : Fin 3, y i (Fin.succ a) * e a) -
        (∑ a : Fin 3, y j (Fin.succ a) * e a) = 0 := sub_eq_zero.mpr heq
    rw [← Finset.sum_sub_distrib] at h1
    convert h1 using 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have heval_eq : ∀ u v : Fin n,
      (polyOf u v).eval t = ∑ a : Fin 3, (y u (Fin.succ a) - y v (Fin.succ a)) * e a := by
    intro u v
    simp [polyOf, e, Fin.sum_univ_three]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hpair_eval hlt (by rw [heval_eq i j, hdiff0])
  · apply hpair_eval hgt
    rw [heval_eq j i]
    have hneg : (∑ a : Fin 3, (y j (Fin.succ a) - y i (Fin.succ a)) * e a) =
        -(∑ a : Fin 3, (y i (Fin.succ a) - y j (Fin.succ a)) * e a) := by
      simp [Fin.sum_univ_three]
      ring
    rw [hneg, hdiff0, neg_zero]

lemma xDamp_zero_mem_permutedExtendedTube {n : ℕ} (hn : 1 < n)
    {x₀ : Fin n → Fin 4 → ℝ} (hx₀ : x₀ ∈ totallySpacelike n) :
    coeReal n (xDamp x₀ 0) ∈ permutedExtendedTube n := by
  let y : Fin n → Fin 4 → ℝ := xDamp x₀ 0
  have hy_ts : y ∈ totallySpacelike n := xDamp_mem_totallySpacelike hx₀ (by norm_num)
  have hy0 : ∀ i, y i 0 = 0 := fun i => by simp [y, xDamp]
  obtain ⟨e, he_inj⟩ := exists_spatial_dir_injective y hy_ts hy0
  let f : Fin n → ℝ := fun i => ∑ a : Fin 3, y i (Fin.succ a) * e a
  let π : Equiv.Perm (Fin n) := Tuple.sort f
  have h_strict : StrictMono (f ∘ π) :=
    (Tuple.monotone_sort f).strictMono_of_injective (he_inj.comp π.injective)
  refine jost_perm_mem_permutedExtendedTube hn π ?_
  intro v hv
  let S : Set (Fin 4 → ℝ) := { u | u 0 = 0 ∧ (∑ a : Fin 3, u (Fin.succ a) * e a) < 0 }
  have hS_conv : Convex ℝ S := by
    rintro u₁ hu₁ u₂ hu₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu₁.1, hu₂.1]
    · have hsum : (∑ k : Fin 3, (a • u₁ + b • u₂) (Fin.succ k) * e k) =
          a * (∑ k : Fin 3, u₁ (Fin.succ k) * e k) +
          b * (∑ k : Fin 3, u₂ (Fin.succ k) * e k) := by
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsum]
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · subst ha0
        have hb1 : b = 1 := by linarith
        subst hb1
        linarith [hu₂.2]
      · have t1 : a * (∑ k : Fin 3, u₁ (Fin.succ k) * e k) < 0 :=
          mul_neg_of_pos_of_neg ha_pos hu₁.2
        have t2 : b * (∑ k : Fin 3, u₂ (Fin.succ k) * e k) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hb hu₂.2.le
        linarith
  have h_diff_sub : jost_differences_n n (y ∘ π) ⊆ S := by
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨?_, ?_⟩
    · simp [hy0]
    · have hlt : f (π i) < f (π ⟨i.val + 1, hi⟩) :=
        h_strict (Fin.lt_def.mpr (by dsimp; omega))
      have hsum : (∑ a : Fin 3, ((y ∘ π) i - (y ∘ π) ⟨i.val + 1, hi⟩) (Fin.succ a) * e a) =
          f (π i) - f (π ⟨i.val + 1, hi⟩) := by
        simp only [f, Function.comp_apply, Pi.sub_apply, Fin.sum_univ_three]
        ring
      rw [hsum]
      linarith
  have hvS : v ∈ S := convexHull_min h_diff_sub hS_conv hv
  change minkowskiInner v v < 0
  rw [minkowskiInner_explicit, hvS.1]
  have hne : ¬ (v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0) := by
    rintro ⟨h1, h2, h3⟩
    have hz : (∑ a : Fin 3, v (Fin.succ a) * e a) = 0 := by
      simp [Fin.sum_univ_three, h1, h2, h3]
    linarith [hvS.2]
  have hpos : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    by_contra hle
    push Not at hle
    have h1 : v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)])
    have h2 : v 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)])
    have h3 : v 3 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)])
    exact hne ⟨h1, h2, h3⟩
  nlinarith

private def cylB (n : ℕ) : ℝ := 2 * (n : ℝ) + 3

private noncomputable def cylT1 (n : ℕ) (i : Fin n) : ℝ := (cylB n) ^ i.val

private def cylT2 (n : ℕ) (i : Fin n) : ℝ := (i.val : ℝ)

private noncomputable def cylW0 (n : ℕ) (i : Fin n) (μ : Fin 4) : ℂ :=
  if μ = 0 then ((cylT1 n i : ℝ) : ℂ) + Complex.I * ((cylT2 n i : ℝ) : ℂ) else 0

private noncomputable def cylT (n : ℕ) (φ : ℝ) (i : Fin n) : ℝ :=
  Real.sin φ * cylT1 n i + Real.cos φ * cylT2 n i

private noncomputable def cylReShift (n : ℕ) (φ : ℝ) (i : Fin n) : ℝ :=
  Real.cos φ * cylT1 n i - Real.sin φ * cylT2 n i

private noncomputable def cylCfg (n : ℕ) (x₀ : Fin n → Fin 4 → ℝ) (lam φ r : ℝ) :
    Fin n → Fin 4 → ℂ :=
  fun i μ =>
    if μ = 0 then
      (lam * x₀ i 0 : ℂ) + (r : ℂ) * (cylReShift n φ i : ℂ) +
        Complex.I * ((r * cylT n φ i : ℝ) : ℂ)
    else (x₀ i μ : ℂ)

private lemma cylCfg_eq_affine (n : ℕ) (x₀ : Fin n → Fin 4 → ℝ) (lam φ r : ℝ) :
    cylCfg n x₀ lam φ r = fun i μ =>
      coeReal n (xDamp x₀ lam) i μ +
        ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * cylW0 n i μ := by
  ext i μ
  rcases fin4_cases μ with rfl | rfl | rfl | rfl
  · have hexp : Complex.exp ((φ : ℂ) * Complex.I) =
        (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp [cylCfg, cylReShift, cylT, coeReal, xDamp, cylW0]
    simp only [hexp]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [cylCfg, coeReal, xDamp, cylW0]
  · simp [cylCfg, coeReal, xDamp, cylW0]
  · simp [cylCfg, coeReal, xDamp, cylW0]

private lemma cyl_slope_upper {n : ℕ} {a c : ℕ} (hca : c < a) :
    (cylB n) ^ a - (cylB n) ^ c < ((a : ℝ) - (c : ℝ)) * (cylB n) ^ a := by
  have hB_pos : 0 < cylB n := by dsimp [cylB]; positivity
  have h1 : (1 : ℝ) ≤ (a : ℝ) - (c : ℝ) := by
    have : c + 1 ≤ a := hca
    have h_cast : (c : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
    linarith
  have hpow_pos : 0 < (cylB n) ^ c := pow_pos hB_pos c
  have ha_pos : 0 < (cylB n) ^ a := pow_pos hB_pos a
  nlinarith

private lemma cyl_slope_lower {n : ℕ} {a c : ℕ} (hca : c < a) (han : a < n) :
    ((a : ℝ) - (c : ℝ)) * (cylB n) ^ (a - 1) < (cylB n) ^ a - (cylB n) ^ c := by
  have hB_ge : 3 ≤ cylB n := by dsimp [cylB]; linarith
  have hB1_le : 1 ≤ cylB n := by linarith
  have hca_le : c ≤ a - 1 := Nat.le_pred_of_lt hca
  have hpow_le : (cylB n) ^ c ≤ (cylB n) ^ (a - 1) := pow_le_pow_right₀ hB1_le hca_le
  have hpow_pos : 0 < (cylB n) ^ (a - 1) := pow_pos (by linarith) (a - 1)
  have ha_eq : (cylB n) ^ a = cylB n * (cylB n) ^ (a - 1) := by
    have : a = (a - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hgap : ((2 * (n : ℝ) + 2)) * (cylB n) ^ (a - 1) ≤ (cylB n) ^ a - (cylB n) ^ c := by
    rw [ha_eq]
    have hB_sub : cylB n - 1 = 2 * (n : ℝ) + 2 := by dsimp [cylB]; ring
    nlinarith
  have hac_lt : (a : ℝ) - (c : ℝ) < 2 * (n : ℝ) + 2 := by
    have ha_lt : (a : ℝ) < (n : ℝ) := by exact_mod_cast han
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    linarith
  nlinarith

private lemma distinct_slopes {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : j₁ < i₁) (h₂ : j₂ < i₂) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    (cylT1 n i₁ - cylT1 n j₁) * (cylT2 n i₂ - cylT2 n j₂) ≠
      (cylT1 n i₂ - cylT1 n j₂) * (cylT2 n i₁ - cylT2 n j₁) := by
  dsimp [cylT1, cylT2]
  have h_asym : ∀ {a₁ c₁ a₂ c₂ : ℕ}, c₁ < a₁ → c₂ < a₂ → a₁ < n → a₂ < n → a₂ < a₁ →
      ((cylB n) ^ a₂ - (cylB n) ^ c₂) * ((a₁ : ℝ) - (c₁ : ℝ)) <
        ((cylB n) ^ a₁ - (cylB n) ^ c₁) * ((a₂ : ℝ) - (c₂ : ℝ)) := by
    intro a₁ c₁ a₂ c₂ hc₁ hc₂ ha₁ ha₂ hlt
    have hB_ge1 : 1 ≤ cylB n := by dsimp [cylB]; linarith
    have hd1_pos : (0 : ℝ) < (a₁ : ℝ) - (c₁ : ℝ) := by
      have : (c₁ : ℝ) < (a₁ : ℝ) := by exact_mod_cast hc₁
      linarith
    have hd2_pos : (0 : ℝ) < (a₂ : ℝ) - (c₂ : ℝ) := by
      have : (c₂ : ℝ) < (a₂ : ℝ) := by exact_mod_cast hc₂
      linarith
    have hup : (cylB n) ^ a₂ - (cylB n) ^ c₂ < ((a₂ : ℝ) - (c₂ : ℝ)) * (cylB n) ^ a₂ :=
      cyl_slope_upper hc₂
    have hlow : ((a₁ : ℝ) - (c₁ : ℝ)) * (cylB n) ^ (a₁ - 1) < (cylB n) ^ a₁ - (cylB n) ^ c₁ :=
      cyl_slope_lower hc₁ ha₁
    have hpow : (cylB n) ^ a₂ ≤ (cylB n) ^ (a₁ - 1) :=
      pow_le_pow_right₀ hB_ge1 (Nat.le_pred_of_lt hlt)
    have step1 : ((cylB n) ^ a₂ - (cylB n) ^ c₂) * ((a₁ : ℝ) - (c₁ : ℝ)) <
        ((a₂ : ℝ) - (c₂ : ℝ)) * (cylB n) ^ a₂ * ((a₁ : ℝ) - (c₁ : ℝ)) :=
      mul_lt_mul_of_pos_right hup hd1_pos
    have step2 : ((a₂ : ℝ) - (c₂ : ℝ)) * (cylB n) ^ a₂ * ((a₁ : ℝ) - (c₁ : ℝ)) ≤
        ((a₂ : ℝ) - (c₂ : ℝ)) * (cylB n) ^ (a₁ - 1) * ((a₁ : ℝ) - (c₁ : ℝ)) := by
      gcongr
    have step3 : ((a₂ : ℝ) - (c₂ : ℝ)) * ((a₁ : ℝ) - (c₁ : ℝ)) * (cylB n) ^ (a₁ - 1) <
        ((a₂ : ℝ) - (c₂ : ℝ)) * ((cylB n) ^ a₁ - (cylB n) ^ c₁) :=
      by simpa only [mul_assoc] using mul_lt_mul_of_pos_left hlow hd2_pos
    linarith
  rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
  · exact (h_asym h₂ h₁ i₂.isLt i₁.isLt hlt).ne
  · have hi_eq : i₁ = i₂ := Fin.ext heq
    subst hi_eq
    have hj_ne : j₁ ≠ j₂ := fun h => hne (by rw [h])
    have h_same_i : ∀ {a c₁ c₂ : ℕ}, c₁ < c₂ → c₂ < a → a < n →
        ((cylB n) ^ a - (cylB n) ^ c₁) * ((a : ℝ) - (c₂ : ℝ)) ≠
          ((cylB n) ^ a - (cylB n) ^ c₂) * ((a : ℝ) - (c₁ : ℝ)) := by
      intro a c₁ c₂ hc₁₂ hc₂a han heq_prod
      have hc₁a : c₁ < a := hc₁₂.trans hc₂a
      have h_id : ((cylB n) ^ a - (cylB n) ^ c₁) * ((a : ℝ) - (c₂ : ℝ)) -
            ((cylB n) ^ a - (cylB n) ^ c₂) * ((a : ℝ) - (c₁ : ℝ)) =
          ((cylB n) ^ c₂ - (cylB n) ^ c₁) * ((a : ℝ) - (c₂ : ℝ)) -
            ((cylB n) ^ a - (cylB n) ^ c₂) * ((c₂ : ℝ) - (c₁ : ℝ)) := by ring
      have h_eq' : ((cylB n) ^ c₂ - (cylB n) ^ c₁) * ((a : ℝ) - (c₂ : ℝ)) =
          ((cylB n) ^ a - (cylB n) ^ c₂) * ((c₂ : ℝ) - (c₁ : ℝ)) := by
        linarith
      have h_lt := h_asym hc₂a hc₁₂ han (hc₂a.trans han) hc₂a
      linarith
    rcases lt_or_gt_of_ne hj_ne with hjlt | hjgt
    · exact h_same_i hjlt h₂ i₁.isLt
    · exact (h_same_i hjgt h₁ i₁.isLt).symm
  · exact (h_asym h₁ h₂ i₁.isLt i₂.isLt hgt).ne'

private lemma cylT_at_most_one_tie {n : ℕ} (φ₀ : ℝ) {i₁ j₁ i₂ j₂ : Fin n}
    (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂)
    (hneq : ¬ (i₁ = i₂ ∧ j₁ = j₂) ∧ ¬ (i₁ = j₂ ∧ j₁ = i₂))
    (ht₁ : cylT n φ₀ i₁ = cylT n φ₀ j₁) (ht₂ : cylT n φ₀ i₂ = cylT n φ₀ j₂) :
    False := by
  have h_ordered : ∀ {a₁ b₁ a₂ b₂ : Fin n}, b₁ < a₁ → b₂ < a₂ → (a₁, b₁) ≠ (a₂, b₂) →
      cylT n φ₀ a₁ = cylT n φ₀ b₁ → cylT n φ₀ a₂ = cylT n φ₀ b₂ → False := by
    intro a₁ b₁ a₂ b₂ h₁ h₂ hne hq₁ hq₂
    have hdet : (cylT1 n a₁ - cylT1 n b₁) * (cylT2 n a₂ - cylT2 n b₂) -
        (cylT1 n a₂ - cylT1 n b₂) * (cylT2 n a₁ - cylT2 n b₁) ≠ 0 :=
      sub_ne_zero.mpr (distinct_slopes h₁ h₂ hne)
    have hlin1 : Real.sin φ₀ * (cylT1 n a₁ - cylT1 n b₁) +
        Real.cos φ₀ * (cylT2 n a₁ - cylT2 n b₁) = 0 := by
      dsimp [cylT] at hq₁
      linarith
    have hlin2 : Real.sin φ₀ * (cylT1 n a₂ - cylT1 n b₂) +
        Real.cos φ₀ * (cylT2 n a₂ - cylT2 n b₂) = 0 := by
      dsimp [cylT] at hq₂
      linarith
    have hsin0 : Real.sin φ₀ * ((cylT1 n a₁ - cylT1 n b₁) * (cylT2 n a₂ - cylT2 n b₂) -
        (cylT1 n a₂ - cylT1 n b₂) * (cylT2 n a₁ - cylT2 n b₁)) = 0 := by
      linear_combination (cylT2 n a₂ - cylT2 n b₂) * hlin1 - (cylT2 n a₁ - cylT2 n b₁) * hlin2
    have hcos0 : Real.cos φ₀ * ((cylT1 n a₁ - cylT1 n b₁) * (cylT2 n a₂ - cylT2 n b₂) -
        (cylT1 n a₂ - cylT1 n b₂) * (cylT2 n a₁ - cylT2 n b₁)) = 0 := by
      linear_combination (cylT1 n a₁ - cylT1 n b₁) * hlin2 - (cylT1 n a₂ - cylT1 n b₂) * hlin1
    have hs : Real.sin φ₀ = 0 := (mul_eq_zero.mp hsin0).resolve_right hdet
    have hc : Real.cos φ₀ = 0 := (mul_eq_zero.mp hcos0).resolve_right hdet
    have hcs := Real.sin_sq_add_cos_sq φ₀
    rw [hs, hc] at hcs
    norm_num at hcs
  rcases lt_or_gt_of_ne hij₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hij₂ with h2 | h2
  · exact h_ordered h1 h2 (fun h => hneq.1 (by rw [Prod.ext_iff] at h; exact ⟨h.2, h.1⟩))
      ht₁.symm ht₂.symm
  · exact h_ordered h1 h2 (fun h => hneq.2 (by rw [Prod.ext_iff] at h; exact ⟨h.2, h.1⟩))
      ht₁.symm ht₂
  · exact h_ordered h1 h2 (fun h => hneq.2 (by rw [Prod.ext_iff] at h; exact ⟨h.1, h.2⟩))
      ht₁ ht₂.symm
  · exact h_ordered h1 h2 (fun h => hneq.1 (by rw [Prod.ext_iff] at h; exact ⟨h.1, h.2⟩))
      ht₁ ht₂

private lemma exists_perm_spacelike_tied_hull {n : ℕ} {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ totallySpacelike n) (φ₀ : ℝ) :
    ∃ π : Equiv.Perm (Fin n),
      (∀ j : Fin (n - 1), 0 ≤ cylT n φ₀ (π ⟨j.val + 1, by omega⟩) -
        cylT n φ₀ (π ⟨j.val, by omega⟩)) ∧
      ∀ w ∈ convexHull ℝ
          { v : Fin 4 → ℝ | ∃ j : Fin (n - 1),
            cylT n φ₀ (π ⟨j.val + 1, by omega⟩) -
              cylT n φ₀ (π ⟨j.val, by omega⟩) = 0 ∧
            v = x (π ⟨j.val, by omega⟩) - x (π ⟨j.val + 1, by omega⟩) },
        is_spacelike w := by
  let t : Fin n → ℝ := cylT n φ₀
  let π : Equiv.Perm (Fin n) := Tuple.sort t
  have hmono : ∀ j : Fin (n - 1),
      0 ≤ t (π ⟨j.val + 1, by omega⟩) - t (π ⟨j.val, by omega⟩) := fun j =>
    sub_nonneg.mpr ((Tuple.monotone_sort t) (Fin.le_def.mpr (by dsimp; omega)))
  refine ⟨π, hmono, fun w hw => ?_⟩
  let S : Set (Fin 4 → ℝ) := { v | ∃ j : Fin (n - 1),
    t (π ⟨j.val + 1, by omega⟩) - t (π ⟨j.val, by omega⟩) = 0 ∧
    v = x (π ⟨j.val, by omega⟩) - x (π ⟨j.val + 1, by omega⟩) }
  have hS_sub : S.Subsingleton := by
    rintro v₁ ⟨j₁, hj₁, rfl⟩ v₂ ⟨j₂, hj₂, rfl⟩
    have hj_eq : j₁ = j₂ := by
      by_contra hjne
      have h1 : t (π ⟨j₁.val + 1, by omega⟩) = t (π ⟨j₁.val, by omega⟩) := sub_eq_zero.mp hj₁
      have h2 : t (π ⟨j₂.val + 1, by omega⟩) = t (π ⟨j₂.val, by omega⟩) := sub_eq_zero.mp hj₂
      have hij1 : π ⟨j₁.val + 1, by omega⟩ ≠ π ⟨j₁.val, by omega⟩ :=
        π.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
      have hij2 : π ⟨j₂.val + 1, by omega⟩ ≠ π ⟨j₂.val, by omega⟩ :=
        π.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
      have hneq1 : ¬ (π ⟨j₁.val + 1, by omega⟩ = π ⟨j₂.val + 1, by omega⟩ ∧
          π ⟨j₁.val, by omega⟩ = π ⟨j₂.val, by omega⟩) := by
        rintro ⟨ha, hb⟩
        have hb' := Fin.ext_iff.mp (π.injective hb)
        exact hjne (Fin.ext (by simpa using hb'))
      have hneq2 : ¬ (π ⟨j₁.val + 1, by omega⟩ = π ⟨j₂.val, by omega⟩ ∧
          π ⟨j₁.val, by omega⟩ = π ⟨j₂.val + 1, by omega⟩) := by
        rintro ⟨ha, hb⟩
        have ha' := Fin.ext_iff.mp (π.injective ha)
        have hb' := Fin.ext_iff.mp (π.injective hb)
        dsimp at ha' hb'
        omega
      exact cylT_at_most_one_tie φ₀ hij1 hij2 ⟨hneq1, hneq2⟩ h1 h2
    subst hj_eq
    rfl
  by_cases hS_ne : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hS_ne
    have hS_eq : S = {v₀} := hS_sub.eq_singleton_of_mem hv₀
    change w ∈ convexHull ℝ S at hw
    rw [hS_eq, convexHull_singleton, Set.mem_singleton_iff] at hw
    rw [hw]
    rcases hv₀ with ⟨j, _, rfl⟩
    exact hx _ _ (π.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
  · have hS_eq : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS_ne
    change w ∈ convexHull ℝ S at hw
    rw [hS_eq, convexHull_empty] at hw
    exact False.elim hw

private def sincFun (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

private lemma continuous_sincFun : Continuous sincFun := by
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
    · subst hx'
      simpa [sincFun, Real.dist_eq] using hε
    · have h_mem : x ∈ ({0} : Set ℝ)ᶜ := hx'
      have h_dist := hδ_sub h_mem hx
      have h_eq : sincFun x = x⁻¹ • (Real.sin (0 + x) - Real.sin 0) := by
        dsimp [sincFun]
        rw [ite_eq_right hx', zero_add, Real.sin_zero, sub_zero]
        ring
      have hz : sincFun 0 = 1 := by dsimp [sincFun]; exact ite_eq_left rfl
      rw [hz, h_eq]
      exact h_dist
  · have h_ev : sincFun =ᶠ[𝓝 x₀] fun x => Real.sin x / x :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) fun x hx => by
        dsimp [sincFun]
        exact ite_eq_right hx
    exact (Real.continuous_sin.continuousAt.div continuousAt_id hx0).congr h_ev.symm

private lemma mul_sincFun_of_ne {κ r : ℝ} (hr : r ≠ 0) :
    Real.sin (κ * r) = r * (κ * sincFun (κ * r)) := by
  by_cases hκ : κ = 0
  · subst hκ; simp [sincFun]
  · have hκr : κ * r ≠ 0 := mul_ne_zero hκ hr
    dsimp [sincFun]
    rw [ite_eq_right hκr]
    field_simp [hr, hκ]

private def ptXY : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

private lemma ptXY_lorentz :
    ptXYᵀ * minkowskiMetricReal * ptXY = minkowskiMetricReal := by
  ext i j
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp [ptXY, minkowskiMetricReal, Matrix.mul_apply, Fin.sum_univ_four]

private lemma ptXY_det : ptXY.det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, ptXY, Fin.succAbove]

lemma real_lorentz_preserves_inner {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : Mᵀ * minkowskiMetricReal * M = minkowskiMetricReal) (u v : Fin 4 → ℝ) :
    minkowskiInner (M *ᵥ u) (M *ᵥ v) = minkowskiInner u v := by
  dsimp [minkowskiInner]
  have h1 : dotProduct (M *ᵥ u) (minkowskiMetricReal *ᵥ (M *ᵥ v)) =
      dotProduct u (Mᵀ *ᵥ (minkowskiMetricReal *ᵥ (M *ᵥ v))) := by
    dsimp [dotProduct, Matrix.mulVec]
    simp [Fin.sum_univ_four]
    ring
  rw [h1]
  have h2 : Mᵀ *ᵥ (minkowskiMetricReal *ᵥ (M *ᵥ v)) = (Mᵀ * minkowskiMetricReal * M) *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h2, hM]

private lemma exists_orthochronous_z_wedge (K : Set (Fin 4 → ℝ)) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hK_sp : ∀ w ∈ K, is_spacelike w) :
    ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
      Mᵀ * minkowskiMetricReal * M = minkowskiMetricReal ∧
      M.det = 1 ∧
      0 < M 0 0 ∧
      (M *ᵥ ![1, 0, 0, 0]) ∈ forward_light_cone ∧
      ∀ w ∈ K, |(M *ᵥ w) 0| < (M *ᵥ w) 3 := by
  have h0_nsp : ¬ is_spacelike (0 : Fin 4 → ℝ) := by
    dsimp [is_spacelike]
    rw [minkowskiInner_explicit]
    norm_num
  have h0_sep : ∀ w ∈ K, minkowskiInner (0 : Fin 4 → ℝ) w ≥ 0 := fun w _ => by
    rw [minkowskiInner_explicit]
    norm_num
  obtain ⟨Λ, hΛ_lor, hΛ_det, hΛ_w⟩ :=
    bhw_geometric_lemma K hK_comp hK_conv hK_sp 0 h0_nsp h0_sep
  let M₀ := Λ.val
  have he0 : M₀ *ᵥ ![1, 0, 0, 0] = fun μ => M₀ μ 0 := by
    ext μ
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hnorm0 : minkowskiInner (fun μ => M₀ μ 0) (fun μ => M₀ μ 0) = 1 := by
    rw [← he0, real_lorentz_preserves_inner hΛ_lor, minkowskiInner_explicit]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [minkowskiInner_explicit] at hnorm0
  have h00_ne : M₀ 0 0 ≠ 0 := by
    intro h0
    rw [h0] at hnorm0
    nlinarith [sq_nonneg (M₀ 1 0), sq_nonneg (M₀ 2 0), sq_nonneg (M₀ 3 0)]
  let M : Matrix (Fin 4) (Fin 4) ℝ := if 0 < M₀ 0 0 then M₀ else ptXY * M₀
  have hM_lor : Mᵀ * minkowskiMetricReal * M = minkowskiMetricReal := by
    dsimp [M]
    split_ifs
    · exact hΛ_lor
    · rw [Matrix.transpose_mul]
      have ha : (M₀ᵀ * ptXYᵀ) * minkowskiMetricReal * (ptXY * M₀) =
          M₀ᵀ * (ptXYᵀ * minkowskiMetricReal * ptXY) * M₀ := by simp [Matrix.mul_assoc]
      rw [ha, ptXY_lorentz, hΛ_lor]
  have hM_det : M.det = 1 := by
    dsimp [M]
    split_ifs
    · exact hΛ_det
    · rw [Matrix.det_mul, ptXY_det, hΛ_det, mul_one]
  have hM_00 : 0 < M 0 0 := by
    dsimp [M]
    split_ifs with hpos
    · exact hpos
    · have hneg : M₀ 0 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h00_ne
      have h0 : (ptXY * M₀) 0 0 = -M₀ 0 0 := by
        simp [ptXY, Matrix.mul_apply, Fin.sum_univ_four]
      linarith
  have hMe0 : (M *ᵥ ![1, 0, 0, 0]) ∈ forward_light_cone := by
    have h0 : (M *ᵥ ![1, 0, 0, 0]) 0 = M 0 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hmin : minkowskiInner (M *ᵥ ![1, 0, 0, 0]) (M *ᵥ ![1, 0, 0, 0]) = 1 := by
      rw [real_lorentz_preserves_inner hM_lor, minkowskiInner_explicit]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by rw [h0]; exact hM_00, by rw [hmin]; exact zero_lt_one⟩
  refine ⟨M, hM_lor, hM_det, hM_00, hMe0, fun w hw => ?_⟩
  have hbw := hΛ_w w hw
  dsimp [M]
  split_ifs
  · exact hbw
  · rw [← Matrix.mulVec_mulVec]
    have hpt0 : (ptXY *ᵥ (M₀ *ᵥ w)) 0 = -(M₀ *ᵥ w) 0 := by
      simp [ptXY, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hpt3 : (ptXY *ᵥ (M₀ *ᵥ w)) 3 = (M₀ *ᵥ w) 3 := by
      simp [ptXY, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hpt0, hpt3, abs_neg]
    exact hbw

lemma complex_lorentz_inv (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hA : Aᵀ * minkowskiMetric * A = minkowskiMetric) :
    A * (minkowskiMetric * Aᵀ * minkowskiMetric) = 1 ∧
    (minkowskiMetric * Aᵀ * minkowskiMetric) * A = 1 := by
  have hsq : minkowskiMetric * minkowskiMetric = 1 := by
    ext i j
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      simp [minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four]
  have hL : (minkowskiMetric * Aᵀ * minkowskiMetric) * A = 1 := by
    have h1 : (minkowskiMetric * Aᵀ * minkowskiMetric) * A =
        minkowskiMetric * (Aᵀ * minkowskiMetric * A) := by simp [Matrix.mul_assoc]
    rw [h1, hA, hsq]
  exact ⟨mul_eq_one_comm.mpr hL, hL⟩

private noncomputable def cBoostZ (θ : ℝ) : SpecialSpecialComplexLorentzGroup :=
  let M := complex_boost_z θ
  have hL := complex_boost_z_is_lorentz θ
  ⟨{ val := M, inv := minkowskiMetric * Mᵀ * minkowskiMetric,
     val_inv := (complex_lorentz_inv M hL).1,
     inv_val := (complex_lorentz_inv M hL).2 }, hL, complex_boost_z_det θ⟩

noncomputable def realLorentzC (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM_lor : Mᵀ * minkowskiMetricReal * M = minkowskiMetricReal)
    (hM_det : M.det = 1) : SpecialSpecialComplexLorentzGroup :=
  let MC : Matrix (Fin 4) (Fin 4) ℂ := M.map Complex.ofReal
  have hMC_lor : MCᵀ * minkowskiMetric * MC = minkowskiMetric := by
    have hm : minkowskiMetricReal.map Complex.ofReal = minkowskiMetric := by
      ext i j
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        simp [minkowskiMetricReal, minkowskiMetric]
    have h1 := congrArg (fun X => X.map Complex.ofReal) hM_lor
    have hmt : (Mᵀ).map Complex.ofReal = MCᵀ := rfl
    have hmul : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
        (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B => by
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_four]
    rw [hmul, hmul, hmt, hm] at h1
    exact h1
  have hMC_det : MC.det = 1 := by
    have h1 : MC = (algebraMap ℝ ℂ).mapMatrix M := rfl
    rw [h1, ← RingHom.map_det (algebraMap ℝ ℂ) M, hM_det]
    simp
  ⟨{ val := MC, inv := minkowskiMetric * MCᵀ * minkowskiMetric,
     val_inv := (complex_lorentz_inv MC hMC_lor).1,
     inv_val := (complex_lorentz_inv MC hMC_lor).2 }, hMC_lor, hMC_det⟩

private lemma realLorentzC_mulVec_sub (M : Matrix (Fin 4) (Fin 4) ℝ)
    (reV : Fin 4 → ℝ) (c : ℝ) :
    (M.map Complex.ofReal) *ᵥ
        (fun μ => (reV μ : ℂ) - Complex.I * (c : ℂ) * (if μ = 0 then 1 else 0)) =
      fun μ => (((M *ᵥ reV) μ : ℝ) : ℂ) -
        Complex.I * ((c * (M *ᵥ ![1, 0, 0, 0]) μ : ℝ) : ℂ) := by
  ext μ
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_four]
  ring

private lemma cBoostZ_neg_im (θ : ℝ) (reV imV : Fin 4 → ℝ) :
    (fun μ => -((complex_boost_z θ *ᵥ
        fun ν => (reV ν : ℂ) - Complex.I * (imV ν : ℂ)) μ).im) =
      fun μ => match μ with
        | 0 => Real.sin θ * reV 3 + Real.cos θ * imV 0
        | 1 => imV 1
        | 2 => imV 2
        | 3 => Real.sin θ * reV 0 + Real.cos θ * imV 3 := by
  ext μ
  rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [complex_boost_z, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Complex.sin_ofReal_re, Complex.cos_ofReal_re]
  ring

private lemma xDamp_cyl_open_nbhd {n : ℕ} (hn : 1 < n) {x₀ : Fin n → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike n) {lam₀ φ₀ : ℝ} (hlam₀ : |lam₀| ≤ 1) :
    ∃ (U : Set (ℝ × ℝ)) (δ : ℝ), IsOpen U ∧ (lam₀, φ₀) ∈ U ∧ 0 < δ ∧
      ∀ p ∈ U, ∀ r ∈ Set.Ioo (0 : ℝ) δ,
        cylCfg n x₀ p.1 p.2 r ∈ permutedExtendedTube n := by
  obtain ⟨π, hΔ_nn, hK_sp⟩ := exists_perm_spacelike_tied_hull hx₀ φ₀
  let xd₀ := xDamp x₀ lam₀
  let S : Set (Fin 4 → ℝ) := { v | ∃ j : Fin (n - 1),
    cylT n φ₀ (π ⟨j.val + 1, by omega⟩) - cylT n φ₀ (π ⟨j.val, by omega⟩) = 0 ∧
    v = xd₀ (π ⟨j.val, by omega⟩) - xd₀ (π ⟨j.val + 1, by omega⟩) }
  have hS_fin : S.Finite :=
    (Set.finite_range fun j : Fin (n - 1) =>
        xd₀ (π ⟨j.val, by omega⟩) - xd₀ (π ⟨j.val + 1, by omega⟩)).subset
      fun v hv => by
        rcases hv with ⟨j, _, rfl⟩
        exact ⟨j, rfl⟩
  let K : Set (Fin 4 → ℝ) := convexHull ℝ S
  have hK_comp : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) hS_fin
  have hK_conv : Convex ℝ K := convex_convexHull ℝ S
  have hK_sp_xd : ∀ w ∈ K, is_spacelike w := by
    let S₀ : Set (Fin 4 → ℝ) := { v | ∃ j : Fin (n - 1),
      cylT n φ₀ (π ⟨j.val + 1, by omega⟩) - cylT n φ₀ (π ⟨j.val, by omega⟩) = 0 ∧
      v = x₀ (π ⟨j.val, by omega⟩) - x₀ (π ⟨j.val + 1, by omega⟩) }
    let dampMap : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := fun v μ => if μ = 0 then lam₀ * v 0 else v μ
        map_add' := fun u v => by ext μ; by_cases hμ : μ = 0 <;> simp [hμ]; ring
        map_smul' := fun c u => by ext μ; by_cases hμ : μ = 0 <;> simp [hμ]; ring }
    have hS_im : S = dampMap '' S₀ := by
      ext w
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨x₀ (π ⟨j.val, by omega⟩) - x₀ (π ⟨j.val + 1, by omega⟩), ⟨j, hj, rfl⟩, ?_⟩
        ext μ
        by_cases hμ : μ = 0
        · subst hμ; simp [dampMap, xd₀, xDamp]; ring
        · simp [dampMap, xd₀, xDamp, hμ]
      · rintro ⟨v, ⟨j, hj, rfl⟩, rfl⟩
        refine ⟨j, hj, ?_⟩
        ext μ
        by_cases hμ : μ = 0
        · subst hμ; simp [dampMap, xd₀, xDamp]; ring
        · simp [dampMap, xd₀, xDamp, hμ]
    intro w hw
    have hKeq : K = convexHull ℝ (dampMap '' S₀) := by dsimp [K]; rw [hS_im]
    rw [hKeq, ← dampMap.image_convexHull] at hw
    rcases hw with ⟨u, hu, rfl⟩
    have hu_sp := hK_sp u hu
    change minkowskiInner u u < 0 at hu_sp
    change minkowskiInner (dampMap u) (dampMap u) < 0
    rw [minkowskiInner_explicit] at hu_sp ⊢
    simp only [dampMap, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Fin.reduceEq]
    have hsq : lam₀ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam₀]
    have hle : (lam₀ * u 0) * (lam₀ * u 0) ≤ u 0 * u 0 := by
      have := sq_nonneg (u 0)
      nlinarith
    linarith
  obtain ⟨M, hM_lor, hM_det, _, hMe0, hM_wedge⟩ :=
    exists_orthochronous_z_wedge K hK_comp hK_conv hK_sp_xd
  let uM : Fin 4 → ℝ := M *ᵥ ![1, 0, 0, 0]
  let wVec : Fin (n - 1) → Fin 4 → ℝ := fun j =>
    M *ᵥ (xd₀ (π ⟨j.val, by omega⟩) - xd₀ (π ⟨j.val + 1, by omega⟩))
  let Δ₀ : Fin (n - 1) → ℝ := fun j =>
    cylT n φ₀ (π ⟨j.val + 1, by omega⟩) - cylT n φ₀ (π ⟨j.val, by omega⟩)
  have hκ_step : ∀ j : Fin (n - 1), ∃ κj : ℝ, 0 < κj ∧ ∀ κ : ℝ, 0 < κ → κ < κj →
      (fun μ => match μ with
        | 0 => κ * wVec j 3 + Δ₀ j * uM 0
        | 1 => Δ₀ j * uM 1
        | 2 => Δ₀ j * uM 2
        | 3 => κ * wVec j 0 + Δ₀ j * uM 3) ∈ forward_light_cone := fun j => by
    rcases eq_or_lt_of_le (hΔ_nn j) with hj0 | hjpos
    · have hjS : xd₀ (π ⟨j.val, by omega⟩) - xd₀ (π ⟨j.val + 1, by omega⟩) ∈ K :=
        subset_convexHull ℝ S ⟨j, hj0.symm, rfl⟩
      have hwj := hM_wedge _ hjS
      change |(wVec j) 0| < (wVec j) 3 at hwj
      refine ⟨1, zero_lt_one, fun κ hκ _ => ?_⟩
      have hΔz : Δ₀ j = 0 := hj0.symm
      have hw3 : 0 < wVec j 3 := (abs_nonneg _).trans_lt hwj
      have hw_sq : wVec j 0 ^ 2 < wVec j 3 ^ 2 := by
        rw [← sq_abs (wVec j 0)]
        exact sq_lt_sq' (by linarith [abs_nonneg (wVec j 0)]) hwj
      refine ⟨by simp [hΔz, mul_pos hκ hw3], ?_⟩
      rw [minkowskiInner_explicit]
      dsimp only
      rw [hΔz]
      simp only [zero_mul, add_zero, sub_zero]
      have hid : κ * wVec j 3 * (κ * wVec j 3) - κ * wVec j 0 * (κ * wVec j 0) =
          κ ^ 2 * (wVec j 3 ^ 2 - wVec j 0 ^ 2) := by ring
      rw [hid]
      exact mul_pos (sq_pos_of_pos hκ) (sub_pos.mpr hw_sq)
    · let g : ℝ → (Fin 4 → ℝ) := fun κ μ => match μ with
        | 0 => κ * wVec j 3 + Δ₀ j * uM 0
        | 1 => Δ₀ j * uM 1
        | 2 => Δ₀ j * uM 2
        | 3 => κ * wVec j 0 + Δ₀ j * uM 3
      have hg_cont : Continuous g := by
        refine continuous_pi fun μ => ?_
        rcases fin4_cases μ with rfl | rfl | rfl | rfl
        · exact (continuous_id.mul continuous_const).add continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact (continuous_id.mul continuous_const).add continuous_const
      have hg0 : g 0 ∈ forward_light_cone := by
        have hgeq : g 0 = Δ₀ j • uM := by
          ext μ
          rcases fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [g]
        rw [hgeq]
        refine ⟨mul_pos hjpos hMe0.1, ?_⟩
        have hsm : minkowskiInner (Δ₀ j • uM) (Δ₀ j • uM) =
            Δ₀ j ^ 2 * minkowskiInner uM uM := by
          simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsm]
        exact mul_pos (sq_pos_of_pos hjpos) hMe0.2
      obtain ⟨κj, hκj_pos, hκj_sub⟩ :=
        Metric.isOpen_iff.mp (forward_light_cone_isOpen.preimage hg_cont) 0 hg0
      refine ⟨κj, hκj_pos, fun κ hκ hlt => hκj_sub ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hκ.le]
      exact hlt
  choose κf hκf_pos hκf_mem using hκ_step
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  let κ_min : ℝ := (Finset.univ : Finset (Fin (n - 1))).inf' Finset.univ_nonempty κf
  have hκ_min_pos : 0 < κ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hκf_pos j
  let κ : ℝ := κ_min / 2
  have hκ_pos : 0 < κ := half_pos hκ_min_pos
  have hκ_lt : ∀ j : Fin (n - 1), κ < κf j := fun j =>
    (half_lt_self hκ_min_pos).trans_le (Finset.inf'_le κf (Finset.mem_univ j))
  let cylReDiff : Fin (n - 1) → ((ℝ × ℝ) × ℝ) → Fin 4 → ℝ := fun j q μ =>
    if μ = 0 then
      q.1.1 * (x₀ (π ⟨j.val, by omega⟩) 0 - x₀ (π ⟨j.val + 1, by omega⟩) 0) +
        q.2 * (cylReShift n q.1.2 (π ⟨j.val, by omega⟩) -
          cylReShift n q.1.2 (π ⟨j.val + 1, by omega⟩))
    else x₀ (π ⟨j.val, by omega⟩) μ - x₀ (π ⟨j.val + 1, by omega⟩) μ
  let cylΔ : Fin (n - 1) → (ℝ × ℝ) → ℝ := fun j p =>
    cylT n p.2 (π ⟨j.val + 1, by omega⟩) - cylT n p.2 (π ⟨j.val, by omega⟩)
  let F : Fin (n - 1) → ((ℝ × ℝ) × ℝ) → Fin 4 → ℝ := fun j q μ =>
    let mv := M *ᵥ cylReDiff j q
    let Δ := cylΔ j q.1
    match μ with
    | 0 => κ * sincFun (κ * q.2) * mv 3 + Real.cos (κ * q.2) * Δ * uM 0
    | 1 => Δ * uM 1
    | 2 => Δ * uM 2
    | 3 => κ * sincFun (κ * q.2) * mv 0 + Real.cos (κ * q.2) * Δ * uM 3
  have h_re_cont : ∀ j : Fin (n - 1), Continuous (cylReDiff j) := fun j => by
    refine continuous_pi fun μ => ?_
    by_cases hμ : μ = 0
    · subst hμ
      simp only [cylReDiff, ↓reduceIte]
      have hc1 : Continuous fun q : (ℝ × ℝ) × ℝ =>
          q.1.1 * (x₀ (π ⟨j.val, by omega⟩) 0 - x₀ (π ⟨j.val + 1, by omega⟩) 0) :=
        (continuous_fst.comp continuous_fst).mul continuous_const
      have hsh : ∀ i : Fin n, Continuous fun q : (ℝ × ℝ) × ℝ => cylReShift n q.1.2 i :=
        fun i =>
          ((Real.continuous_cos.comp (continuous_snd.comp continuous_fst)).mul continuous_const).sub
            ((Real.continuous_sin.comp (continuous_snd.comp continuous_fst)).mul continuous_const)
      exact hc1.add (continuous_snd.mul ((hsh _).sub (hsh _)))
    · simp only [cylReDiff, ite_eq_right hμ]
      exact continuous_const
  have hΔ_cont : ∀ j : Fin (n - 1), Continuous (cylΔ j) := fun j => by
    have ht : ∀ i : Fin n, Continuous fun p : ℝ × ℝ => cylT n p.2 i := fun i =>
      ((Real.continuous_sin.comp continuous_snd).mul continuous_const).add
        ((Real.continuous_cos.comp continuous_snd).mul continuous_const)
    exact (ht _).sub (ht _)
  have hF_cont : ∀ j : Fin (n - 1), Continuous (F j) := fun j => by
    have hmv : ∀ μ : Fin 4, Continuous fun q : (ℝ × ℝ) × ℝ => (M *ᵥ cylReDiff j q) μ :=
      fun μ => by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        exact (((continuous_const.mul ((continuous_apply 0).comp (h_re_cont j))).add
          (continuous_const.mul ((continuous_apply 1).comp (h_re_cont j)))).add
          (continuous_const.mul ((continuous_apply 2).comp (h_re_cont j)))).add
          (continuous_const.mul ((continuous_apply 3).comp (h_re_cont j)))
    have hΔq : Continuous fun q : (ℝ × ℝ) × ℝ => cylΔ j q.1 :=
      (hΔ_cont j).comp continuous_fst
    have hsinc : Continuous fun q : (ℝ × ℝ) × ℝ => sincFun (κ * q.2) :=
      continuous_sincFun.comp (continuous_const.mul continuous_snd)
    have hcos : Continuous fun q : (ℝ × ℝ) × ℝ => Real.cos (κ * q.2) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_snd)
    refine continuous_pi fun μ => ?_
    rcases fin4_cases μ with rfl | rfl | rfl | rfl
    · exact ((continuous_const.mul hsinc).mul (hmv 3)).add ((hcos.mul hΔq).mul continuous_const)
    · exact hΔq.mul continuous_const
    · exact hΔq.mul continuous_const
    · exact ((continuous_const.mul hsinc).mul (hmv 0)).add ((hcos.mul hΔq).mul continuous_const)
  have hF0 : ∀ j : Fin (n - 1), F j ((lam₀, φ₀), 0) ∈ forward_light_cone := fun j => by
    have hre0 : cylReDiff j ((lam₀, φ₀), 0) =
        xd₀ (π ⟨j.val, by omega⟩) - xd₀ (π ⟨j.val + 1, by omega⟩) := by
      ext μ
      by_cases hμ : μ = 0
      · subst hμ; simp [cylReDiff, xd₀, xDamp]; ring
      · simp [cylReDiff, xd₀, xDamp, hμ]
    have hΔ0' : cylΔ j (lam₀, φ₀) = Δ₀ j := rfl
    have h0eq : F j ((lam₀, φ₀), 0) = fun μ => match μ with
        | 0 => κ * wVec j 3 + Δ₀ j * uM 0
        | 1 => Δ₀ j * uM 1
        | 2 => Δ₀ j * uM 2
        | 3 => κ * wVec j 0 + Δ₀ j * uM 3 := by
      ext μ
      rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
        simp [F, hre0, hΔ0', wVec, sincFun]
    rw [h0eq]
    exact hκf_mem j κ hκ_pos (hκ_lt j)
  let S_open : Set ((ℝ × ℝ) × ℝ) := ⋂ j : Fin (n - 1), (F j) ⁻¹' forward_light_cone
  have hS_open : IsOpen S_open :=
    isOpen_iInter_of_finite fun j => forward_light_cone_isOpen.preimage (hF_cont j)
  rcases isOpen_prod_iff.mp hS_open (lam₀, φ₀) 0 (Set.mem_iInter.mpr hF0) with
    ⟨U₁, V₁, hU₁_open, hV₁_open, hU₁_mem, hV₁_mem, hUV⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV₁_open 0 hV₁_mem
  refine ⟨U₁, δ, hU₁_open, hU₁_mem, hδ_pos, fun p hp r hr => ?_⟩
  have hqS : (p, r) ∈ S_open := hUV (Set.mk_mem_prod hp (hδ_sub (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr.1.le]
    exact hr.2)))
  let MC := realLorentzC M hM_lor hM_det
  let Λ := cBoostZ (κ * r) * MC
  rw [mem_permutedExtendedTube_iff]
  refine ⟨π, Set.mem_iUnion.mpr ⟨Λ⁻¹, Λ • (cylCfg n x₀ p.1 p.2 r ∘ π), ?_, inv_smul_smul _ _⟩⟩
  intro j hj
  let j_sub : Fin (n - 1) := ⟨j.val, by omega⟩
  have hFj : F j_sub (p, r) ∈ forward_light_cone := Set.mem_iInter.mp hqS j_sub
  have hj0_eq : (⟨j_sub.val, by omega⟩ : Fin n) = j := Fin.ext rfl
  have hj1_eq : (⟨j_sub.val + 1, by omega⟩ : Fin n) = ⟨j.val + 1, hj⟩ := Fin.ext rfl
  have hdiff_eq : (cylCfg n x₀ p.1 p.2 r ∘ π) j -
      (cylCfg n x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩ =
      fun μ => (cylReDiff j_sub (p, r) μ : ℂ) -
        Complex.I * ((r * cylΔ j_sub p : ℝ) : ℂ) * (if μ = 0 then 1 else 0) := by
    ext μ
    rcases fin4_cases μ with rfl | rfl | rfl | rfl
    · change cylCfg n x₀ p.1 p.2 r (π j) 0 -
          cylCfg n x₀ p.1 p.2 r (π ⟨j.val + 1, hj⟩) 0 =
        (cylReDiff j_sub (p, r) 0 : ℂ) - Complex.I * ((r * cylΔ j_sub p : ℝ) : ℂ) * 1
      dsimp [cylCfg, cylReDiff, cylΔ, j_sub]
      push_cast
      ring
    · simp [cylCfg, cylReDiff, j_sub]
    · simp [cylCfg, cylReDiff, j_sub]
    · simp [cylCfg, cylReDiff, j_sub]
  have hMC_diff : MC.val.val *ᵥ (fun μ => (cylReDiff j_sub (p, r) μ : ℂ) -
        Complex.I * ((r * cylΔ j_sub p : ℝ) : ℂ) * (if μ = 0 then 1 else 0)) =
      fun μ => (((M *ᵥ cylReDiff j_sub (p, r)) μ : ℝ) : ℂ) -
        Complex.I * (((r * cylΔ j_sub p) * uM μ : ℝ) : ℂ) := by
    simpa [MC, realLorentzC, uM, Complex.ofReal_mul] using
      realLorentzC_mulVec_sub M (cylReDiff j_sub (p, r)) (r * cylΔ j_sub p)
  have him_eq : (fun μ => -((Λ • (cylCfg n x₀ p.1 p.2 r ∘ π) j -
      Λ • (cylCfg n x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩) μ).im) = r • F j_sub (p, r) := by
    have hmv : Λ • (cylCfg n x₀ p.1 p.2 r ∘ π) j -
        Λ • (cylCfg n x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩ =
        complex_boost_z (κ * r) *ᵥ (MC.val.val *ᵥ
          ((cylCfg n x₀ p.1 p.2 r ∘ π) j -
            (cylCfg n x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩)) := by
      change (cBoostZ (κ * r) * MC).val.val *ᵥ (cylCfg n x₀ p.1 p.2 r ∘ π) j -
          (cBoostZ (κ * r) * MC).val.val *ᵥ
            (cylCfg n x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩ = _
      rw [← Matrix.mulVec_sub]
      change (complex_boost_z (κ * r) * MC.val.val) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec]
    rw [hmv, hdiff_eq, hMC_diff,
      cBoostZ_neg_im (κ * r) (M *ᵥ cylReDiff j_sub (p, r)) (fun ν => (r * cylΔ j_sub p) * uM ν)]
    have hsin : Real.sin (κ * r) = r * (κ * sincFun (κ * r)) :=
      mul_sincFun_of_ne hr.1.ne'
    ext μ
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
      simp only [Pi.smul_apply, smul_eq_mul, F]
    · linear_combination ((M *ᵥ cylReDiff j_sub (p, r)) 3) * hsin
    · ring
    · ring
    · linear_combination ((M *ᵥ cylReDiff j_sub (p, r)) 0) * hsin
  change (fun μ => -((Λ • (cylCfg n x₀ p.1 p.2 r ∘ π) j -
      Λ • (cylCfg n x₀ p.1 p.2 r ∘ π) ⟨j.val + 1, hj⟩) μ).im) ∈ forward_light_cone
  rw [him_eq]
  refine ⟨mul_pos hr.1 hFj.1, ?_⟩
  have hsm : minkowskiInner (r • F j_sub (p, r)) (r • F j_sub (p, r)) =
      r ^ 2 * minkowskiInner (F j_sub (p, r)) (F j_sub (p, r)) := by
    simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsm]
  exact mul_pos (sq_pos_of_pos hr.1) hFj.2

private lemma exists_uniform_cyl_radius {n : ℕ} (hn : 1 < n) {x₀ : Fin n → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike n) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r ∈ Set.Ioo (0 : ℝ) r₁,
      ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        cylCfg n x₀ lam φ r ∈ permutedExtendedTube n := by
  classical
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let hnb := fun (p : ℝ × ℝ) (hp : |p.1| ≤ 1) =>
    xDamp_cyl_open_nbhd hn hx₀ (lam₀ := p.1) (φ₀ := p.2) hp
  let Ufn : (ℝ × ℝ) → Set (ℝ × ℝ) := fun p =>
    if hp : |p.1| ≤ 1 then (hnb p hp).choose else ∅
  let δfn : (ℝ × ℝ) → ℝ := fun p =>
    if hp : |p.1| ≤ 1 then (hnb p hp).choose_spec.choose else 1
  have hU_open : ∀ p, IsOpen (Ufn p) := fun p => by
    dsimp [Ufn]
    split_ifs with hp
    · exact (hnb p hp).choose_spec.choose_spec.1
    · exact isOpen_empty
  have hδ_pos : ∀ p, 0 < δfn p := fun p => by
    dsimp [δfn]
    split_ifs with hp
    · exact (hnb p hp).choose_spec.choose_spec.2.2.1
    · exact zero_lt_one
  have hcover : K ⊆ ⋃ p, Ufn p := fun p hp => by
    have hlab : |p.1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1], hp.1.2⟩
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    dsimp [Ufn]
    rw [dite_eq_left hlab]
    exact (hnb p hlab).choose_spec.choose_spec.2.1
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Ufn hU_open hcover
  have hmem0 : ((0 : ℝ), (0 : ℝ)) ∈ K :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩
  have hne : t.Nonempty := by
    rcases Set.mem_iUnion₂.mp (ht hmem0) with ⟨q, hqt, _⟩
    exact ⟨q, hqt⟩
  let r₁ : ℝ := (t.image δfn).min' (hne.image _)
  have hr₁_pos : 0 < r₁ := by
    rw [Finset.lt_min'_iff]
    rintro _ hq
    rcases Finset.mem_image.mp hq with ⟨q, _, rfl⟩
    exact hδ_pos q
  refine ⟨r₁, hr₁_pos, fun r hr lam hlam φ hφ => ?_⟩
  have hmemK : ((lam, φ) : ℝ × ℝ) ∈ K := ⟨hlam, hφ⟩
  rcases Set.mem_iUnion₂.mp (ht hmemK) with ⟨q, hqt, hmem⟩
  have hqab : |q.1| ≤ 1 := by
    by_contra hnq
    dsimp [Ufn] at hmem
    rw [dite_eq_right hnq] at hmem
    exact hmem
  have hr_lt : r < δfn q :=
    hr.2.trans_le (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hqt))
  dsimp [Ufn] at hmem
  rw [dite_eq_left hqab] at hmem
  dsimp [δfn] at hr_lt
  rw [dite_eq_left hqab] at hr_lt
  exact (hnb q hqab).choose_spec.choose_spec.2.2.2 (lam, φ) hmem r ⟨hr.1, hr_lt⟩

lemma exists_uniform_ball_of_compact_subset_open {α : Type*} [PseudoMetricSpace α]
    {K O : Set α} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q ∈ K, Metric.ball q ρ ⊆ O := by
  by_cases hKne : K.Nonempty
  · have hpt : ∀ p : K, ∃ r : ℝ, 0 < r ∧ Metric.ball p.1 r ⊆ O := fun p =>
      Metric.isOpen_iff.mp hO p.1 (hKO p.2)
    choose r hr_pos hr_sub using hpt
    have hcov : K ⊆ ⋃ p : K, Metric.ball p.1 (r p / 2) := fun q hq =>
      Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨q, hq⟩))⟩
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun p : K => Metric.ball p.1 (r p / 2))
      (fun _ => Metric.isOpen_ball) hcov
    have hFne : F.Nonempty := by
      rcases hKne with ⟨q₀, hq₀⟩
      rcases Set.mem_iUnion₂.mp (hF hq₀) with ⟨p, hpF, _⟩
      exact ⟨p, hpF⟩
    let ρ : ℝ := F.inf' hFne (fun p => r p / 2)
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hFne).mpr fun p _ => half_pos (hr_pos p)
    refine ⟨ρ, hρ_pos, fun q hq x hx => ?_⟩
    rcases Set.mem_iUnion₂.mp (hF hq) with ⟨p, hpF, hqp⟩
    have hρ_le : ρ ≤ r p / 2 := Finset.inf'_le (fun p : K => r p / 2) hpF
    have hxp : dist x p.1 < r p := by
      have h1 : dist x q < ρ := Metric.mem_ball.mp hx
      have h2 : dist q p.1 < r p / 2 := Metric.mem_ball.mp hqp
      linarith [dist_triangle x q p.1]
    exact hr_sub p (Metric.mem_ball.mpr hxp)
  · refine ⟨1, zero_lt_one, fun q hq => False.elim (hKne ⟨q, hq⟩)⟩

private lemma exists_uniform_ball_prod {E₁ E₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} {U : Set (E₁ × E₂)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hU : IsOpen U) (hKU : K₁ ×ˢ K₂ ⊆ U) :
    ∃ ρ > 0, ∀ q ∈ K₁ ×ˢ K₂, Metric.ball q ρ ⊆ U :=
  exists_uniform_ball_of_compact_subset_open (α := E₁ × E₂) (hK₁.prod hK₂) hU hKU

private def hartogsCylγ (n : ℕ) (r₀ : ℝ) (z : Fin n → Fin 4 → ℂ) (u : ℂ) :
    Fin n → Fin 4 → ℂ :=
  fun i μ => z i μ + ((r₀ : ℂ) * u) * cylW0 n i μ

private lemma contDiff_hartogsCylγ (n : ℕ) (r₀ : ℝ) :
    ContDiff ℂ 1 (Function.uncurry (hartogsCylγ n r₀)) := by
  have h_eq : Function.uncurry (hartogsCylγ n r₀) =
      fun q : (Fin n → Fin 4 → ℂ) × ℂ =>
        q.1 + fun i μ => ((r₀ : ℂ) * q.2) * cylW0 n i μ := rfl
  rw [h_eq]
  refine contDiff_fst.add (contDiff_pi.mpr fun i => contDiff_pi.mpr fun μ => ?_)
  exact (contDiff_const.mul contDiff_snd).mul contDiff_const

private lemma hartogsCyl_sphere_mem {n : ℕ} {x₀ : Fin n → Fin 4 → ℝ} {r₀ lam : ℝ} {u : ℂ}
    (hu : u ∈ Metric.sphere (0 : ℂ) 1)
    (hcyl : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      cylCfg n x₀ lam φ r₀ ∈ permutedExtendedTube n) :
    hartogsCylγ n r₀ (coeReal n (xDamp x₀ lam)) u ∈ permutedExtendedTube n := by
  let θ : ℝ := Complex.arg u
  let φ : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
  have hφ_mem : φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp [φ]
    split_ifs with h0
    · exact ⟨h0, (Complex.arg_le_pi u).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg u], by linarith⟩
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) = u := by
    have hnorm : (‖u‖ : ℂ) = 1 := by simp [mem_sphere_zero_iff_norm.mp hu]
    have harg := Complex.norm_mul_exp_arg_mul_I u
    rw [hnorm, one_mul] at harg
    dsimp [φ]
    split_ifs with h0
    · exact harg
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, harg]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [Complex.exp_mul_I]
        simp
      rw [h2pi, mul_one]
  have hcfg : hartogsCylγ n r₀ (coeReal n (xDamp x₀ lam)) u = cylCfg n x₀ lam φ r₀ := by
    rw [cylCfg_eq_affine]
    ext i μ
    dsimp [hartogsCylγ]
    rw [hexp]
  rw [hcfg]
  exact hcyl φ hφ_mem

lemma exists_hartogs_cfg_extension {n : ℕ} (hn : 1 < n) {x₀ : Fin n → Fin 4 → ℝ}
    (hx₀ : x₀ ∈ totallySpacelike n) :
    ∃ ρ₀ ρ₁ : ℝ, 0 < ρ₀ ∧ 0 < ρ₁ ∧ ρ₀ ≤ ρ₁ ∧
      (Metric.ball (coeReal n (xDamp x₀ 0)) ρ₀ ⊆
        (⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp x₀ lam)) ρ₁) ∩
          permutedExtendedTube n) ∧
      ∀ f : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ f (permutedExtendedTube n) →
        ∃ G_cfg : (Fin n → Fin 4 → ℂ) → ℂ,
          DifferentiableOn ℂ G_cfg
            (⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp x₀ lam)) ρ₁) ∧
          Set.EqOn G_cfg f (Metric.ball (coeReal n (xDamp x₀ 0)) ρ₀) := by
  classical
  have hbase_pet : coeReal n (xDamp x₀ 0) ∈ permutedExtendedTube n :=
    xDamp_zero_mem_permutedExtendedTube hn hx₀
  obtain ⟨r₁, hr₁_pos, hcyl_r1⟩ := exists_uniform_cyl_radius hn hx₀
  obtain ⟨p_base, hp_base_eq⟩ : ∃ p_base : Fin n → Fin 4 → ℂ,
      p_base = coeReal n (xDamp x₀ 0) := ⟨_, rfl⟩
  let Φ : (ℝ × ℂ) → Fin n → Fin 4 → ℂ := fun q i μ =>
    p_base i μ + ((q.1 : ℂ) * q.2) * cylW0 n i μ
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun i => continuous_pi fun μ => continuous_const.add ?_
    exact ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).mul continuous_const
  have hK0_sub : ({0} : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 ⊆
      Φ ⁻¹' permutedExtendedTube n := by
    rintro ⟨r, u⟩ ⟨hr0, _⟩
    change r = 0 at hr0
    subst hr0
    have heq : Φ (0, u) = p_base := by ext i μ; simp [Φ]
    change Φ (0, u) ∈ permutedExtendedTube n
    rw [heq, hp_base_eq]
    exact hbase_pet
  obtain ⟨ρ₂r, hρ₂r_pos, hρ₂r_sub⟩ := exists_uniform_ball_prod
    isCompact_singleton (isCompact_closedBall 0 1)
    ((isOpen_permutedExtendedTube n).preimage hΦ_cont) hK0_sub
  let r₀ : ℝ := min (r₁ / 2) (ρ₂r / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁_pos) (half_pos hρ₂r_pos)
  have hr₀_r1 : r₀ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
  have hr₀_r2 : r₀ < ρ₂r := (min_le_right _ _).trans_lt (half_lt_self hρ₂r_pos)
  have hcyl_r0 : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      cylCfg n x₀ lam φ r₀ ∈ permutedExtendedTube n :=
    hcyl_r1 r₀ ⟨hr₀_pos, hr₀_r1⟩
  let γ := hartogsCylγ n r₀
  let p_seg : ℝ → Fin n → Fin 4 → ℂ := fun lam => coeReal n (xDamp x₀ lam)
  let L_seg : Set (Fin n → Fin 4 → ℂ) := p_seg '' Set.Icc (0 : ℝ) 1
  have hp_seg_cont : Continuous p_seg := continuous_pi fun i => continuous_pi fun μ =>
    Complex.continuous_ofReal.comp
      ((continuous_apply μ).comp ((continuous_apply i).comp (continuous_xDamp x₀)))
  have hL_comp : IsCompact L_seg := isCompact_Icc.image hp_seg_cont
  obtain ⟨O_tube, hO_tube_eq⟩ : ∃ O_tube : Set ((Fin n → Fin 4 → ℂ) × ℂ),
      O_tube = {q | γ q.1 q.2 ∈ permutedExtendedTube n} := ⟨_, rfl⟩
  have hO_open : IsOpen O_tube := by
    rw [hO_tube_eq]
    exact (isOpen_permutedExtendedTube n).preimage (contDiff_hartogsCylγ n r₀).continuous
  have hKO1 : L_seg ×ˢ Metric.sphere (0 : ℂ) 1 ⊆ O_tube := by
    rintro ⟨_, u⟩ ⟨⟨lam, hlam, rfl⟩, hu⟩
    rw [hO_tube_eq]
    exact hartogsCyl_sphere_mem hu (hcyl_r0 lam hlam)
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ :=
    exists_uniform_ball_prod hL_comp (isCompact_sphere 0 1) hO_open hKO1
  obtain ⟨W_cfg, hW_cfg_eq⟩ : ∃ W_cfg : Set (Fin n → Fin 4 → ℂ),
      W_cfg = ⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp x₀ lam)) ρ₁ := ⟨_, rfl⟩
  have hW_open : IsOpen W_cfg := by
    rw [hW_cfg_eq]
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hW_sphere : ∀ z ∈ W_cfg, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      γ z u ∈ permutedExtendedTube n := fun z hz u hu => by
    rw [hW_cfg_eq] at hz
    rcases Set.mem_iUnion₂.mp hz with ⟨lam, hlam, hz_ball⟩
    have hmem : (z, u) ∈ Metric.ball (p_seg lam, u) ρ₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hz_ball) (by rw [dist_self]; exact hρ₁_pos)
    have h_mem_O := hρ₁_sub (p_seg lam, u) (⟨⟨lam, hlam, rfl⟩, hu⟩) hmem
    rwa [hO_tube_eq] at h_mem_O
  have hKO2 : ({p_base} : Set _) ×ˢ Metric.closedBall (0 : ℂ) 1 ⊆ O_tube := by
    rintro ⟨z, u⟩ ⟨hz, hu⟩
    change z = p_base at hz
    have hmem : (r₀, u) ∈ Metric.ball ((0 : ℝ), u) ρ₂r := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ (by rw [dist_self]; exact hρ₂r_pos)
      rw [dist_zero_right, Real.norm_of_nonneg hr₀_pos.le]
      exact hr₀_r2
    have hpet := hρ₂r_sub (0, u) ⟨rfl, hu⟩ hmem
    have hgam : γ z u = Φ (r₀, u) := by
      rw [hz]; ext i μ; simp [γ, hartogsCylγ, Φ]
    rw [hO_tube_eq]
    change γ z u ∈ permutedExtendedTube n
    rw [hgam]
    exact hpet
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ :=
    exists_uniform_ball_prod isCompact_singleton (isCompact_closedBall 0 1) hO_open hKO2
  let ρ₀ : ℝ := min ρ₁ ρ₂
  have hρ₀_pos : 0 < ρ₀ := lt_min hρ₁_pos hρ₂_pos
  have hBtop_sub_W : Metric.ball p_base ρ₀ ⊆ W_cfg := fun z hz => by
    rw [hW_cfg_eq]
    refine Set.mem_iUnion₂.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [← hp_base_eq]
    exact Metric.ball_subset_ball (min_le_left _ _) hz
  have hBtop_closed : ∀ z ∈ Metric.ball p_base ρ₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      γ z u ∈ permutedExtendedTube n := fun z hz u hu => by
    have hmem : (z, u) ∈ Metric.ball (p_base, u) ρ₂ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
        (by rw [dist_self]; exact hρ₂_pos)
    have h_mem_O := hρ₂_sub (p_base, u) ⟨rfl, hu⟩ hmem
    rwa [hO_tube_eq] at h_mem_O
  have hBtop_sub_pet : Metric.ball p_base ρ₀ ⊆ permutedExtendedTube n := fun z hz => by
    have hγ0 : γ z 0 = z := by ext i μ; simp [γ, hartogsCylγ]
    rw [← hγ0]
    exact hBtop_closed z hz 0 (by simp)
  refine ⟨ρ₀, ρ₁, hρ₀_pos, hρ₁_pos, min_le_left _ _,
    fun z hz => by
      rw [← hp_base_eq] at hz
      have hW := hBtop_sub_W hz
      rw [hW_cfg_eq] at hW
      exact ⟨hW, hBtop_sub_pet hz⟩,
    fun f hf => ?_⟩
  let G_cfg : (Fin n → Fin 4 → ℂ) → ℂ := hartogsDiscIntegral f γ
  have hG_diff : DifferentiableOn ℂ G_cfg W_cfg :=
    differentiableOn_hartogsDiscIntegral (isOpen_permutedExtendedTube n) hW_open hf
      (contDiff_hartogsCylγ n r₀) hW_sphere
  have hG_Btop : Set.EqOn G_cfg f (Metric.ball p_base ρ₀) := fun z hz => by
    have hγz_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1) :=
      (differentiable_pi.mpr fun i => differentiable_pi.mpr fun μ =>
        (differentiable_const (z i μ)).add
          (((differentiable_const (r₀ : ℂ)).mul differentiable_id).mul
            (differentiable_const _))).differentiableOn
    have hγ0 : γ z 0 = z := by ext i μ; simp [γ, hartogsCylγ]
    exact hartogsDiscIntegral_eq_self hf hγz_diff hγ0 (hBtop_closed z hz)
  refine ⟨G_cfg, ?_, ?_⟩
  · rwa [← hW_cfg_eq]
  · rwa [← hp_base_eq]

def dVec {n : ℕ} (y : Fin n → Fin 4 → ℝ) (j : Fin (n - 1)) : Fin 4 → ℝ :=
  y ⟨j.val, by omega⟩ - y ⟨j.val + 1, by omega⟩

private def dampMap (lam : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => if μ = 0 then lam * v 0 else v μ

private lemma dampMap_add (lam : ℝ) (u v : Fin 4 → ℝ) :
    dampMap lam (u + v) = dampMap lam u + dampMap lam v := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ; simp only [dampMap, Pi.add_apply, ↓reduceIte]; ring
  · simp only [dampMap, Pi.add_apply, ite_eq_right hμ]

private lemma dampMap_smul (lam c : ℝ) (v : Fin 4 → ℝ) :
    dampMap lam (c • v) = c • dampMap lam v := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ; simp only [dampMap, Pi.smul_apply, smul_eq_mul, ↓reduceIte]; ring
  · simp only [dampMap, Pi.smul_apply, smul_eq_mul, ite_eq_right hμ]

private lemma dampMap_sum {ι : Type*} (lam : ℝ) (s : Finset ι) (f : ι → Fin 4 → ℝ) :
    dampMap lam (∑ i ∈ s, f i) = ∑ i ∈ s, dampMap lam (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext μ; by_cases hμ : μ = 0 <;> simp [dampMap, hμ]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dampMap_add, ih]

private lemma xDamp_sub_eq_dampMap {n : ℕ} (y : Fin n → Fin 4 → ℝ) (lam : ℝ)
    (i j : Fin n) : xDamp y lam i - xDamp y lam j = dampMap lam (y i - y j) := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ; simp only [xDamp, dampMap, Pi.sub_apply, ↓reduceIte]; ring
  · simp only [xDamp, dampMap, Pi.sub_apply, ite_eq_right hμ]

private lemma minkowskiInner_dampMap_le {lam : ℝ} (hlam : |lam| ≤ 1) (v : Fin 4 → ℝ) :
    minkowskiInner (dampMap lam v) (dampMap lam v) ≤ minkowskiInner v v := by
  rw [minkowskiInner_explicit, minkowskiInner_explicit]
  have h0 : dampMap lam v 0 = lam * v 0 := rfl
  have h1 : dampMap lam v 1 = v 1 := rfl
  have h2 : dampMap lam v 2 = v 2 := rfl
  have h3 : dampMap lam v 3 = v 3 := rfl
  rw [h0, h1, h2, h3]
  have hsq : lam ^ 2 ≤ 1 := by nlinarith [abs_le.mp hlam]
  have hv0 : 0 ≤ (v 0) ^ 2 := sq_nonneg _
  nlinarith

private lemma mi_sub_left (u v w : Fin 4 → ℝ) :
    minkowskiInner (u - v) w = minkowskiInner u w - minkowskiInner v w := by
  simp only [minkowskiInner_explicit, Pi.sub_apply]; ring

private lemma mi_sub_right (u v w : Fin 4 → ℝ) :
    minkowskiInner u (v - w) = minkowskiInner u v - minkowskiInner u w := by
  simp only [minkowskiInner_explicit, Pi.sub_apply]; ring

private lemma dVec_mem_jost_differences {n : ℕ} (y : Fin n → Fin 4 → ℝ) (j : Fin (n - 1)) :
    dVec y j ∈ jost_differences_n n y :=
  ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩, Nat.add_lt_of_lt_sub j.isLt, rfl⟩

private lemma centerMass_dVec_mem_jost_convex_hull {n : ℕ} (hn : 1 < n)
    (y : Fin n → Fin 4 → ℝ) (l : Fin (n - 1) → ℝ)
    (hl_nonneg : ∀ j, 0 ≤ l j) (hl_sum : ∑ j, l j = 1) :
    ∑ j, l j • dVec y j ∈ jost_convex_hull n y := by
  have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := by
    have : 0 < n - 1 := by omega
    exact ⟨⟨0, this⟩, Finset.mem_univ _⟩
  have hcm := (Finset.univ : Finset (Fin (n - 1))).centerMass_mem_convexHull
    (fun j _ => hl_nonneg j) (by rw [hl_sum]; exact zero_lt_one)
    (fun j _ => Set.mem_of_eq_of_mem rfl (dVec_mem_jost_differences y j))
  rwa [Finset.centerMass, hl_sum, inv_one, one_smul] at hcm

private lemma mem_permutedExtendedTube_of_null_orth {n : ℕ} (hn : 1 < n)
    {y : Fin n → Fin 4 → ℝ} (hy_ts : y ∈ totallySpacelike n)
    {u : Fin 4 → ℝ} (hu_ne : u ≠ 0) (hu_null : minkowskiInner u u = 0)
    (hu_orth : ∀ j : Fin (n - 1), minkowskiInner u (dVec y j) = 0) :
    coeReal n y ∈ permutedExtendedTube n := by
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    rw [minkowskiInner_explicit, h0] at hu_null
    have h1 : u 1 = 0 := by nlinarith
    have h2 : u 2 = 0 := by nlinarith
    have h3 : u 3 = 0 := by nlinarith
    exact hu_ne (funext fun μ => by fin_cases μ <;> assumption)
  have horth_diff : ∀ i j : Fin n, minkowskiInner u (y i - y j) = 0 := by
    have h0k : ∀ k : ℕ, (hk : k < n) →
        minkowskiInner u (y ⟨0, by omega⟩ - y ⟨k, hk⟩) = 0 := by
      intro k hk
      induction k with
      | zero => simp [minkowskiInner_explicit]
      | succ k ih =>
        have hk_lt : k < n := by omega
        have hstep : y ⟨0, by omega⟩ - y ⟨k + 1, hk⟩ =
            (y ⟨0, by omega⟩ - y ⟨k, hk_lt⟩) + dVec y ⟨k, by omega⟩ := by
          ext μ; simp [dVec]
        rw [hstep, mi_add_right, ih hk_lt, hu_orth ⟨k, by omega⟩, add_zero]
    intro i j
    have hsub : y i - y j = (y ⟨0, by omega⟩ - y j) - (y ⟨0, by omega⟩ - y i) := by
      ext μ; simp
    rw [hsub, mi_sub_right, h0k j.val j.isLt, h0k i.val i.isLt, sub_zero]
  let polyOf : Fin n → Fin n → Polynomial ℝ := fun i j =>
    let v := y i - y j
    Polynomial.C (u 1 * v 0 / u 0 - v 1) +
      Polynomial.C (u 2 * v 0 / u 0 - v 2) * Polynomial.X +
      Polynomial.C (u 3 * v 0 / u 0 - v 3) * Polynomial.X ^ 2
  have hpoly_ne : ∀ {i j : Fin n}, i ≠ j → polyOf i j ≠ 0 := by
    intro i j hij hzero
    let v := y i - y j
    have hc0 : (polyOf i j).eval 0 = 0 := by rw [hzero, Polynomial.eval_zero]
    have hc1 : (polyOf i j).eval 1 = 0 := by rw [hzero, Polynomial.eval_zero]
    have hcm1 : (polyOf i j).eval (-1) = 0 := by rw [hzero, Polynomial.eval_zero]
    simp only [polyOf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow] at hc0 hc1 hcm1
    have hv1 : v 1 = (v 0 / u 0) * u 1 := by
      have : u 1 * v 0 / u 0 - v 1 = 0 := by linarith
      linarith [show u 1 * v 0 / u 0 = (v 0 / u 0) * u 1 by ring]
    have hv2 : v 2 = (v 0 / u 0) * u 2 := by
      have : u 2 * v 0 / u 0 - v 2 = 0 := by linarith
      linarith [show u 2 * v 0 / u 0 = (v 0 / u 0) * u 2 by ring]
    have hv3 : v 3 = (v 0 / u 0) * u 3 := by
      have : u 3 * v 0 / u 0 - v 3 = 0 := by linarith
      linarith [show u 3 * v 0 / u 0 = (v 0 / u 0) * u 3 by ring]
    have hv_smul : v = (v 0 / u 0) • u := by
      ext μ
      fin_cases μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        change v 0 = v 0 / u 0 * u 0
        field_simp [hu0_ne]
      · simp only [Pi.smul_apply, smul_eq_mul]
        change v 1 = v 0 / u 0 * u 1
        exact hv1
      · simp only [Pi.smul_apply, smul_eq_mul]
        change v 2 = v 0 / u 0 * u 2
        exact hv2
      · simp only [Pi.smul_apply, smul_eq_mul]
        change v 3 = v 0 / u 0 * u 3
        exact hv3
    have hsp := hy_ts i j hij
    change minkowskiInner v v < 0 at hsp
    rw [hv_smul, mi_smul_left, mi_smul_right, hu_null, mul_zero, mul_zero] at hsp
    exact lt_irrefl 0 hsp
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let P : Polynomial ℝ := ∏ p ∈ pairs, polyOf p.1 p.2
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact hpoly_ne (Finset.mem_filter.mp hp).2.ne
  obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  have ht_eval : P.eval t ≠ 0 := by
    intro hev
    apply ht_not
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP_ne).mpr hev
  let e : Fin 4 → ℝ := ![(u 1 + u 2 * t + u 3 * t ^ 2) / u 0, 1, t, t ^ 2]
  have he0 : e 0 = (u 1 + u 2 * t + u 3 * t ^ 2) / u 0 := rfl
  have he1 : e 1 = 1 := rfl
  have he2 : e 2 = t := rfl
  have he3 : e 3 = t ^ 2 := rfl
  have heu : minkowskiInner e u = 0 := by
    rw [minkowskiInner_explicit, he0, he1, he2, he3]
    field_simp [hu0_ne]
    ring
  have he_eval : ∀ u₁ u₂ : Fin n,
      minkowskiInner e (y u₁ - y u₂) = (polyOf u₁ u₂).eval t := by
    intro u₁ u₂
    rw [minkowskiInner_explicit, he0, he1, he2, he3]
    simp only [polyOf, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  let f : Fin n → ℝ := fun i => -minkowskiInner e (y i)
  have hf_inj : Function.Injective f := by
    intro i j heq
    by_contra hij
    have hdiff0 : minkowskiInner e (y i - y j) = 0 := by
      rw [mi_sub_right]
      have : minkowskiInner e (y i) = minkowskiInner e (y j) := by linarith
      linarith
    have heval0 : (polyOf i j).eval t = 0 := by rw [← he_eval i j, hdiff0]
    have hjeval0 : (polyOf j i).eval t = 0 := by
      rw [← he_eval j i]
      have hneg : y j - y i = -(y i - y j) := by ext μ; simp
      rw [hneg, show minkowskiInner e (-(y i - y j)) = -minkowskiInner e (y i - y j) by
        simp [minkowskiInner_explicit]; ring, hdiff0, neg_zero]
    apply ht_eval
    dsimp only [P]
    rw [Polynomial.eval_prod]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hzero' : (fun p : Fin n × Fin n => (polyOf p.1 p.2).eval t) (i, j) = 0 := heval0
      exact Finset.prod_eq_zero hp hzero'
    · have hp : (j, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hzero' : (fun p : Fin n × Fin n => (polyOf p.1 p.2).eval t) (j, i) = 0 := hjeval0
      exact Finset.prod_eq_zero hp hzero'
  let π : Equiv.Perm (Fin n) := Tuple.sort f
  have h_strict : StrictMono (f ∘ π) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf_inj.comp π.injective)
  refine jost_perm_mem_permutedExtendedTube hn π ?_
  intro w hw
  have hw_prop : w ∈ { v : Fin 4 → ℝ |
      minkowskiInner u v = 0 ∧ 0 < minkowskiInner e v } := by
    refine convexHull_min ?_ ?_ hw
    · rintro v ⟨i, hi, rfl⟩
      refine ⟨horth_diff (π i) (π ⟨i.val + 1, hi⟩), ?_⟩
      rw [mi_sub_right]
      have hlt : i < (⟨i.val + 1, hi⟩ : Fin n) := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
      have hfl := h_strict hlt
      change -minkowskiInner e (y (π i)) < -minkowskiInner e (y (π ⟨i.val + 1, hi⟩)) at hfl
      dsimp only [Function.comp_apply]
      linarith
    · intro a ha b hb x y hx hy hxy
      exact ⟨by rw [mi_add_right, mi_smul_right, mi_smul_right, ha.1, hb.1]; ring,
        by rw [mi_add_right, mi_smul_right, mi_smul_right]
           rcases lt_or_eq_of_le hx with hx_pos | hx_zero
           · have hy_nn : 0 ≤ y * minkowskiInner e b := mul_nonneg hy hb.2.le
             linarith [mul_pos hx_pos ha.2]
           · have hy_pos : 0 < y := by linarith
             rw [← hx_zero, zero_mul, zero_add]
             exact mul_pos hy_pos hb.2⟩
  have hnull_nonpos : minkowskiInner w w ≤ 0 := by
    have hpos : 0 ≤ u 0 ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 - w 0 ^ 2) := by
      have hid : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) -
          (u 1 * w 1 + u 2 * w 2 + u 3 * w 3) ^ 2 =
          (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 1 * w 3 - u 3 * w 1) ^ 2 +
          (u 2 * w 3 - u 3 * w 2) ^ 2 := by ring
      have hu_eq : u 0 ^ 2 = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
        rw [minkowskiInner_explicit] at hu_null; linarith
      have huw_eq : u 0 * w 0 = u 1 * w 1 + u 2 * w 2 + u 3 * w 3 := by
        have := hw_prop.1
        rw [minkowskiInner_explicit] at this; linarith
      have h_eq : u 0 ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 - w 0 ^ 2) =
          (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 1 * w 3 - u 3 * w 1) ^ 2 +
            (u 2 * w 3 - u 3 * w 2) ^ 2 := by
        calc u 0 ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 - w 0 ^ 2)
            = u 0 ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) - (u 0 * w 0) ^ 2 := by ring
          _ = (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) -
                (u 1 * w 1 + u 2 * w 2 + u 3 * w 3) ^ 2 := by rw [hu_eq, huw_eq]
          _ = _ := hid
      rw [h_eq]
      positivity
    have hdiv : 0 ≤ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 - w 0 ^ 2 := by
      have hu0_sq : 0 < u 0 ^ 2 := sq_pos_of_ne_zero hu0_ne
      nlinarith
    rw [minkowskiInner_explicit]; linarith
  change minkowskiInner w w < 0
  rcases lt_or_eq_of_le hnull_nonpos with hlt | heq
  · exact hlt
  · exfalso
    have hu_eq : u 0 ^ 2 = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
      rw [minkowskiInner_explicit] at hu_null; linarith
    have huw_eq : u 0 * w 0 = u 1 * w 1 + u 2 * w 2 + u 3 * w 3 := by
      have := hw_prop.1
      rw [minkowskiInner_explicit] at this; linarith
    have hw_eq : w 0 ^ 2 = w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
      rw [minkowskiInner_explicit] at heq; linarith
    have hsum_sq : (u 1 * w 0 - u 0 * w 1) ^ 2 + (u 2 * w 0 - u 0 * w 2) ^ 2 +
        (u 3 * w 0 - u 0 * w 3) ^ 2 = 0 := by
      calc (u 1 * w 0 - u 0 * w 1) ^ 2 + (u 2 * w 0 - u 0 * w 2) ^ 2 +
            (u 3 * w 0 - u 0 * w 3) ^ 2
          = (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * w 0 ^ 2 -
              2 * w 0 * (u 0 * (u 1 * w 1 + u 2 * w 2 + u 3 * w 3)) +
              u 0 ^ 2 * (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by ring
        _ = u 0 ^ 2 * w 0 ^ 2 - 2 * w 0 * (u 0 * (u 0 * w 0)) + u 0 ^ 2 * w 0 ^ 2 := by
            rw [hu_eq, huw_eq, hw_eq]
        _ = 0 := by ring
    have h1_sq : (u 1 * w 0 - u 0 * w 1) ^ 2 = 0 := by
      have h2n := sq_nonneg (u 2 * w 0 - u 0 * w 2)
      have h3n := sq_nonneg (u 3 * w 0 - u 0 * w 3)
      have h1n := sq_nonneg (u 1 * w 0 - u 0 * w 1)
      linarith
    have h2_sq : (u 2 * w 0 - u 0 * w 2) ^ 2 = 0 := by
      have h1n := sq_nonneg (u 1 * w 0 - u 0 * w 1)
      have h2n := sq_nonneg (u 2 * w 0 - u 0 * w 2)
      have h3n := sq_nonneg (u 3 * w 0 - u 0 * w 3)
      linarith
    have h3_sq : (u 3 * w 0 - u 0 * w 3) ^ 2 = 0 := by
      have h1n := sq_nonneg (u 1 * w 0 - u 0 * w 1)
      have h2n := sq_nonneg (u 2 * w 0 - u 0 * w 2)
      have h3n := sq_nonneg (u 3 * w 0 - u 0 * w 3)
      linarith
    have h1 : u 1 * w 0 - u 0 * w 1 = 0 := sq_eq_zero_iff.mp h1_sq
    have h2 : u 2 * w 0 - u 0 * w 2 = 0 := sq_eq_zero_iff.mp h2_sq
    have h3 : u 3 * w 0 - u 0 * w 3 = 0 := sq_eq_zero_iff.mp h3_sq
    have hw_smul : w = (w 0 / u 0) • u := by
      ext μ
      fin_cases μ
      · simp only [Pi.smul_apply, smul_eq_mul]
        change w 0 = (w 0 / u 0) * u 0
        field_simp [hu0_ne]
      · simp only [Pi.smul_apply, smul_eq_mul]
        change w 1 = (w 0 / u 0) * u 1
        field_simp [hu0_ne]; linarith
      · simp only [Pi.smul_apply, smul_eq_mul]
        change w 2 = (w 0 / u 0) * u 2
        field_simp [hu0_ne]; linarith
      · simp only [Pi.smul_apply, smul_eq_mul]
        change w 3 = (w 0 / u 0) * u 3
        field_simp [hu0_ne]; linarith
    have hcontra := hw_prop.2
    rw [hw_smul, mi_smul_right, heu, mul_zero] at hcontra
    exact lt_irrefl 0 hcontra

private lemma mem_permutedExtendedTube_of_span_negdef {n : ℕ} (hn : 1 < n)
    {y : Fin n → Fin 4 → ℝ} (hy_ts : y ∈ totallySpacelike n)
    (hneg : ∀ w ∈ Submodule.span ℝ (Set.range (dVec y)), w ≠ 0 → minkowskiInner w w < 0) :
    coeReal n y ∈ permutedExtendedTube n := by
  let W : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ (Set.range (dVec y))
  have hdiff_W : ∀ i j : Fin n, y i - y j ∈ W := by
    have h0k : ∀ k : ℕ, (hk : k < n) → y ⟨0, by omega⟩ - y ⟨k, hk⟩ ∈ W := by
      intro k hk
      induction k with
      | zero => simp [W.zero_mem]
      | succ k ih =>
        have hk_lt : k < n := by omega
        have hstep : y ⟨0, by omega⟩ - y ⟨k + 1, hk⟩ =
            (y ⟨0, by omega⟩ - y ⟨k, hk_lt⟩) + dVec y ⟨k, by omega⟩ := by
          ext μ; simp [dVec]
        rw [hstep]
        exact W.add_mem (ih hk_lt) (Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩)
    intro i j
    have hsub : y i - y j = (y ⟨0, by omega⟩ - y j) - (y ⟨0, by omega⟩ - y i) := by
      ext μ; simp
    rw [hsub]
    exact W.sub_mem (h0k j.val j.isLt) (h0k i.val i.isLt)
  let polyOf : Fin n → Fin n → Polynomial ℝ := fun i j =>
    let v := y i - y j
    Polynomial.C (v 0) - Polynomial.C (v 1) * Polynomial.X -
      Polynomial.C (v 2) * Polynomial.X ^ 2 - Polynomial.C (v 3) * Polynomial.X ^ 3
  have hpoly_ne : ∀ {i j : Fin n}, i ≠ j → polyOf i j ≠ 0 := by
    intro i j hij hzero
    let v := y i - y j
    have h_ev0 : (polyOf i j).eval 0 = 0 := by rw [hzero, Polynomial.eval_zero]
    have h_ev1 : (polyOf i j).eval 1 = 0 := by rw [hzero, Polynomial.eval_zero]
    have h_evm1 : (polyOf i j).eval (-1) = 0 := by rw [hzero, Polynomial.eval_zero]
    have h_ev2 : (polyOf i j).eval 2 = 0 := by rw [hzero, Polynomial.eval_zero]
    simp only [polyOf, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow] at h_ev0 h_ev1 h_evm1 h_ev2
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    have hv3 : v 3 = 0 := by linarith
    have hsp := hy_ts i j hij
    change minkowskiInner v v < 0 at hsp
    rw [minkowskiInner_explicit, hv0, hv1, hv2, hv3] at hsp
    norm_num at hsp
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let P : Polynomial ℝ := ∏ p ∈ pairs, polyOf p.1 p.2
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact hpoly_ne (Finset.mem_filter.mp hp).2.ne
  obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  have ht_eval : P.eval t ≠ 0 := by
    intro hev
    apply ht_not
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP_ne).mpr hev
  let e : Fin 4 → ℝ := ![1, t, t ^ 2, t ^ 3]
  have he0 : e 0 = 1 := rfl
  have he1 : e 1 = t := rfl
  have he2 : e 2 = t ^ 2 := rfl
  have he3 : e 3 = t ^ 3 := rfl
  have he_eval : ∀ u₁ u₂ : Fin n,
      minkowskiInner e (y u₁ - y u₂) = (polyOf u₁ u₂).eval t := by
    intro u₁ u₂
    rw [minkowskiInner_explicit, he0, he1, he2, he3]
    simp only [polyOf, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    ring
  let f : Fin n → ℝ := fun i => -minkowskiInner e (y i)
  have hf_inj : Function.Injective f := by
    intro i j heq
    by_contra hij
    have hdiff0 : minkowskiInner e (y i - y j) = 0 := by
      rw [mi_sub_right]
      have : minkowskiInner e (y i) = minkowskiInner e (y j) := by linarith
      linarith
    have heval0 : (polyOf i j).eval t = 0 := by rw [← he_eval i j, hdiff0]
    have hjeval0 : (polyOf j i).eval t = 0 := by
      rw [← he_eval j i]
      have hneg : y j - y i = -(y i - y j) := by ext μ; simp
      rw [hneg, show minkowskiInner e (-(y i - y j)) = -minkowskiInner e (y i - y j) by
        simp [minkowskiInner_explicit]; ring, hdiff0, neg_zero]
    apply ht_eval
    dsimp only [P]
    rw [Polynomial.eval_prod]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hzero' : (fun p : Fin n × Fin n => (polyOf p.1 p.2).eval t) (i, j) = 0 := heval0
      exact Finset.prod_eq_zero hp hzero'
    · have hp : (j, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      have hzero' : (fun p : Fin n × Fin n => (polyOf p.1 p.2).eval t) (j, i) = 0 := hjeval0
      exact Finset.prod_eq_zero hp hzero'
  let π : Equiv.Perm (Fin n) := Tuple.sort f
  have h_strict : StrictMono (f ∘ π) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf_inj.comp π.injective)
  refine jost_perm_mem_permutedExtendedTube hn π ?_
  intro w hw
  have hw_prop : w ∈ { v : Fin 4 → ℝ | v ∈ W ∧ 0 < minkowskiInner e v } := by
    refine convexHull_min ?_ ?_ hw
    · rintro v ⟨i, hi, rfl⟩
      refine ⟨hdiff_W (π i) (π ⟨i.val + 1, hi⟩), ?_⟩
      rw [mi_sub_right]
      have hlt : i < (⟨i.val + 1, hi⟩ : Fin n) := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
      have hfl := h_strict hlt
      change -minkowskiInner e (y (π i)) < -minkowskiInner e (y (π ⟨i.val + 1, hi⟩)) at hfl
      dsimp only [Function.comp_apply]
      linarith
    · intro a ha b hb x y hx hy hxy
      exact ⟨W.add_mem (W.smul_mem x ha.1) (W.smul_mem y hb.1),
        by rw [mi_add_right, mi_smul_right, mi_smul_right]
           rcases lt_or_eq_of_le hx with hx_pos | hx_zero
           · have hy_nn : 0 ≤ y * minkowskiInner e b := mul_nonneg hy hb.2.le
             linarith [mul_pos hx_pos ha.2]
           · have hy_pos : 0 < y := by linarith
             rw [← hx_zero, zero_mul, zero_add]
             exact mul_pos hy_pos hb.2⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    have hlt := hw_prop.2
    rw [h0, show minkowskiInner e 0 = 0 by simp [minkowskiInner_explicit]] at hlt
    exact lt_irrefl 0 hlt
  exact hneg w hw_prop.1 hw_ne

private lemma nonpos_hull_strict_spacelike_interior {n : ℕ} (hn : 1 < n)
    {y₀ : Fin n → Fin 4 → ℝ} (hy₀_ts : y₀ ∈ totallySpacelike n)
    (hy₀_not : coeReal n y₀ ∉ permutedExtendedTube n)
    (hnonpos : ∀ v ∈ jost_convex_hull n y₀, minkowskiInner v v ≤ 0) :
    ∀ l : Fin (n - 1) → ℝ, (∀ j, 0 < l j) → (∑ j, l j = 1) →
      minkowskiInner (∑ j, l j • dVec y₀ j) (∑ j, l j • dVec y₀ j) < 0 := by
  intro l hl_pos hl_sum
  let v₀ : Fin 4 → ℝ := ∑ j, l j • dVec y₀ j
  have hv₀_hull : v₀ ∈ jost_convex_hull n y₀ :=
    centerMass_dVec_mem_jost_convex_hull hn y₀ l (fun j => (hl_pos j).le) hl_sum
  have hv₀_le : minkowskiInner v₀ v₀ ≤ 0 := hnonpos v₀ hv₀_hull
  rcases lt_or_eq_of_le hv₀_le with hlt | heq
  · exact hlt
  · exfalso
    have hv₀_orth : ∀ k : Fin (n - 1), minkowskiInner v₀ (dVec y₀ k) = 0 := by
      intro k
      have hm_ne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let lmin : ℝ := Finset.univ.inf' hm_ne l
      have hlmin_pos : 0 < lmin := (Finset.lt_inf'_iff hm_ne).mpr fun j _ => hl_pos j
      let ε : ℝ := min (1 / 2) (lmin / 2)
      have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hlmin_pos)
      have hpert : ∀ t : ℝ, |t| ≤ ε →
          minkowskiInner (v₀ + t • (dVec y₀ k - v₀)) (v₀ + t • (dVec y₀ k - v₀)) ≤ 0 := by
        intro t ht
        let w : Fin (n - 1) → ℝ := fun j => (1 - t) * l j + if j = k then t else 0
        have hw_nn : ∀ j, 0 ≤ w j := by
          intro j
          have ht_le : |t| ≤ 1 / 2 := ht.trans (min_le_left _ _)
          have h1mt : 0 ≤ 1 - t := by linarith [(abs_le.mp ht_le).2]
          by_cases hjk : j = k
          · subst hjk
            have hlj_ge : lmin ≤ l j := Finset.inf'_le l (Finset.mem_univ j)
            have hlj_le : l j ≤ 1 := by
              calc l j ≤ ∑ i, l i :=
                    Finset.single_le_sum (fun i _ => (hl_pos i).le) (Finset.mem_univ j)
                _ = 1 := hl_sum
            have ht_lj : |t| ≤ lmin / 2 := ht.trans (min_le_right _ _)
            have ht_neg : -(l j) / 2 ≤ t := by linarith [(abs_le.mp ht_lj).1]
            dsimp [w]
            rw [ite_eq_left rfl]
            nlinarith
          · dsimp [w]
            rw [ite_eq_right hjk, add_zero]
            exact mul_nonneg h1mt (hl_pos j).le
        have hw_sum : ∑ j, w j = 1 := by
          dsimp [w]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hl_sum, Finset.sum_ite_eq']
          simp [Finset.mem_univ]
        have hw_eq : v₀ + t • (dVec y₀ k - v₀) = ∑ j, w j • dVec y₀ j := by
          have hsub : v₀ + t • (dVec y₀ k - v₀) = (1 - t) • v₀ + t • dVec y₀ k := by
            ext μ; simp; ring
          rw [hsub, Finset.smul_sum]
          have hsum_w : ∑ j, w j • dVec y₀ j =
              ∑ j, ((1 - t) * l j) • dVec y₀ j + ∑ j, (if j = k then t else 0) • dVec y₀ j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            exact add_smul _ _ _
          rw [hsum_w]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul]
          · simp
        rw [hw_eq]
        exact hnonpos _ (centerMass_dVec_mem_jost_convex_hull hn y₀ w hw_nn hw_sum)
      let c : ℝ := minkowskiInner v₀ (dVec y₀ k - v₀)
      let q : ℝ := minkowskiInner (dVec y₀ k - v₀) (dVec y₀ k - v₀)
      have hc0 : c = 0 := by
        by_contra hc_ne
        let δ : ℝ := min ε (|c| / (|q| + 1))
        have hδ_pos : 0 < δ := lt_min hε_pos (div_pos (abs_pos.mpr hc_ne) (by positivity))
        let t : ℝ := if 0 < c then δ else -δ
        have ht_abs : |t| ≤ ε := by
          dsimp [t]
          split_ifs
          · rw [abs_of_pos hδ_pos]; exact min_le_left _ _
          · rw [abs_neg, abs_of_pos hδ_pos]; exact min_le_left _ _
        have hle := hpert t ht_abs
        have hexp : minkowskiInner (v₀ + t • (dVec y₀ k - v₀)) (v₀ + t • (dVec y₀ k - v₀)) =
            2 * t * c + t ^ 2 * q := by
          rw [mi_add_left, mi_add_right, mi_add_right, heq, mi_smul_left, mi_smul_right,
            mi_smul_left, mi_smul_right, mi_symm (dVec y₀ k - v₀) v₀]
          dsimp [c, q]
          ring
        rw [hexp] at hle
        have htc : t * c = δ * |c| := by
          dsimp [t]
          split_ifs with hc_pos
          · rw [abs_of_pos hc_pos]
          · have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc_ne
            rw [abs_of_neg hc_neg]; ring
        have ht2 : t ^ 2 = δ ^ 2 := by
          dsimp [t]
          split_ifs <;> ring
        have hδq : δ * |q| < |c| := by
          have h1 : δ ≤ |c| / (|q| + 1) := min_le_right _ _
          have h2 : δ * (|q| + 1) ≤ |c| := (le_div_iff₀ (by positivity)).mp h1
          linarith
        have hbound : -(δ ^ 2 * |q|) ≤ t ^ 2 * q := by
          rw [ht2]
          have : -|q| ≤ q := neg_abs_le q
          nlinarith [sq_nonneg δ]
        have hstrict : 0 < 2 * t * c + t ^ 2 * q := by
          have h2tc : 2 * t * c = 2 * (δ * |c|) := by rw [← htc]; ring
          have hδ_sq_lt : δ ^ 2 * |q| < δ * |c| := by
            calc δ ^ 2 * |q| = δ * (δ * |q|) := by ring
              _ < δ * |c| := mul_lt_mul_of_pos_left hδq hδ_pos
          have hδc_pos : 0 < δ * |c| := mul_pos hδ_pos (abs_pos.mpr hc_ne)
          linarith
        linarith
      have hc_eq : minkowskiInner v₀ (dVec y₀ k) = minkowskiInner v₀ v₀ := by
        dsimp [c] at hc0
        rw [mi_sub_right] at hc0
        linarith
      rw [hc_eq, heq]
    by_cases hv₀_ne : v₀ = 0
    · let W : Submodule ℝ (Fin 4 → ℝ) := Submodule.span ℝ (Set.range (dVec y₀))
      have hW_nonpos : ∀ w ∈ W, minkowskiInner w w ≤ 0 := by
        intro w hw
        have hw_comb : ∃ c : Fin (n - 1) → ℝ, w = ∑ j, c j • dVec y₀ j := by
          obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
          exact ⟨c, rfl⟩
        rcases hw_comb with ⟨c, rfl⟩
        have hm_ne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        let lmin : ℝ := Finset.univ.inf' hm_ne l
        have hlmin_pos : 0 < lmin := (Finset.lt_inf'_iff hm_ne).mpr fun j _ => hl_pos j
        let C : ℝ := 1 + ∑ j, |c j|
        have hC_pos : 0 < C := by positivity
        let ε : ℝ := lmin / (2 * C)
        have hε_pos : 0 < ε := div_pos hlmin_pos (by positivity)
        let w' : Fin (n - 1) → ℝ := fun j => l j + ε * c j
        have hw'_pos : ∀ j, 0 < w' j := fun j => by
          have hlj : lmin ≤ l j := Finset.inf'_le l (Finset.mem_univ j)
          have hcj_le : |c j| ≤ C := by
            have h1 : |c j| ≤ ∑ i, |c i| :=
              Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ j)
            linarith
          have hneg : -lmin / 2 ≤ ε * c j := by
            have h1 : -|c j| ≤ c j := neg_abs_le (c j)
            have h2 : -C ≤ c j := by linarith
            calc -lmin / 2 = ε * (-C) := by dsimp [ε]; field_simp [hC_pos.ne']
              _ ≤ ε * c j := mul_le_mul_of_nonneg_left h2 hε_pos.le
          dsimp [w']
          linarith
        let S : ℝ := ∑ j, w' j
        have hS_pos : 0 < S :=
          Finset.sum_pos (fun j _ => hw'_pos j) hm_ne
        let l' : Fin (n - 1) → ℝ := fun j => w' j / S
        have hl'_nn : ∀ j, 0 ≤ l' j := fun j => div_nonneg (hw'_pos j).le hS_pos.le
        have hl'_sum : ∑ j, l' j = 1 := by
          dsimp [l']
          rw [← Finset.sum_div, div_self hS_pos.ne']
        have hmem := centerMass_dVec_mem_jost_convex_hull hn y₀ l' hl'_nn hl'_sum
        have hlin : ∑ j, l' j • dVec y₀ j = (ε / S) • (∑ j, c j • dVec y₀ j) := by
          have h1 : ∑ j, w' j • dVec y₀ j =
              v₀ + ε • (∑ j, c j • dVec y₀ j) := by
            dsimp [w', v₀]
            rw [Finset.smul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [smul_smul, ← add_smul]
          have hv0' : v₀ = 0 := hv₀_ne
          rw [hv0', zero_add] at h1
          calc ∑ j, l' j • dVec y₀ j = (1 / S) • ∑ j, w' j • dVec y₀ j := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                dsimp [l']; rw [smul_smul]; ring_nf
            _ = (1 / S) • (ε • ∑ j, c j • dVec y₀ j) := by rw [h1]
            _ = (ε / S) • ∑ j, c j • dVec y₀ j := by rw [smul_smul]; ring_nf
        have hq := hnonpos _ hmem
        rw [hlin, mi_smul_left, mi_smul_right] at hq
        have hcoeff_pos : 0 < (ε / S) * (ε / S) := mul_pos (div_pos hε_pos hS_pos)
          (div_pos hε_pos hS_pos)
        nlinarith
      by_cases hex : ∃ u ∈ W, u ≠ 0 ∧ minkowskiInner u u = 0
      · rcases hex with ⟨u, huW, hu_ne, hu_null⟩
        have hu_orth : ∀ k : Fin (n - 1), minkowskiInner u (dVec y₀ k) = 0 := by
          intro k
          have hpert : ∀ t : ℝ,
              minkowskiInner (u + t • dVec y₀ k) (u + t • dVec y₀ k) ≤ 0 := fun t =>
            hW_nonpos _ (W.add_mem huW (W.smul_mem t (Submodule.subset_span ⟨k, rfl⟩)))
          let c : ℝ := minkowskiInner u (dVec y₀ k)
          let q : ℝ := minkowskiInner (dVec y₀ k) (dVec y₀ k)
          have hquad : ∀ t : ℝ, 2 * c * t + q * t ^ 2 ≤ 0 := fun t => by
            have := hpert t
            rw [mi_add_left, mi_add_right, mi_add_right, hu_null, mi_smul_left, mi_smul_right,
              mi_smul_left, mi_smul_right, mi_symm (dVec y₀ k) u] at this
            dsimp [c, q]
            linarith
          by_contra hc_ne
          let δ : ℝ := |c| / (|q| + 1)
          have hδ_pos : 0 < δ := div_pos (abs_pos.mpr hc_ne) (by positivity)
          let t : ℝ := if 0 < c then δ else -δ
          have htc : c * t = |c| * δ := by
            dsimp [t]
            split_ifs with hcp
            · rw [abs_of_pos hcp]
            · have hcn : c < 0 := lt_of_le_of_ne (not_lt.mp hcp) hc_ne
              rw [abs_of_neg hcn]; ring
          have ht2 : t ^ 2 = δ ^ 2 := by
            dsimp [t]; split_ifs <;> ring
          have hδq : δ * |q| < |c| := by
            have h1 : δ * (|q| + 1) = |c| := by dsimp [δ]; field_simp
            linarith
          have hle := hquad t
          have hq_lb : -(δ ^ 2 * |q|) ≤ q * t ^ 2 := by
            rw [ht2]
            have : -|q| ≤ q := neg_abs_le q
            nlinarith [sq_nonneg δ]
          have hstrict : 0 < 2 * c * t + q * t ^ 2 := by
            have h2ct : 2 * c * t = 2 * (|c| * δ) := by rw [← htc]; ring
            have hδ2 : δ ^ 2 * |q| < |c| * δ := by
              calc δ ^ 2 * |q| = (δ * |q|) * δ := by ring
                _ < |c| * δ := mul_lt_mul_of_pos_right hδq hδ_pos
            have hδc_pos : 0 < |c| * δ := mul_pos (abs_pos.mpr hc_ne) hδ_pos
            linarith
          linarith
        exact hy₀_not (mem_permutedExtendedTube_of_null_orth hn hy₀_ts hu_ne hu_null hu_orth)
      · have hneg : ∀ w ∈ W, w ≠ 0 → minkowskiInner w w < 0 := by
          intro w hw hw_ne
          rcases lt_or_eq_of_le (hW_nonpos w hw) with hlt | heq'
          · exact hlt
          · exfalso; exact hex ⟨w, hw, hw_ne, heq'⟩
        exact hy₀_not (mem_permutedExtendedTube_of_span_negdef hn hy₀_ts hneg)
    · exact hy₀_not (mem_permutedExtendedTube_of_null_orth hn hy₀_ts hv₀_ne heq hv₀_orth)

def xBary (n : ℕ) (α : ℝ) (x : Fin n → Fin 4 → ℝ) : Fin n → Fin 4 → ℝ :=
  fun i =>
    (1 - α) • x i +
      (α / ((n : ℝ) - 1)) •
        ((((n - 1 : ℕ) : ℝ) - (i.val : ℝ)) • x ⟨0, Fin.pos i⟩ +
          (i.val : ℝ) • x ⟨n - 1, Nat.sub_lt (Fin.pos i) zero_lt_one⟩)

def zBary (n : ℕ) (α : ℝ) (z : Fin n → Fin 4 → ℂ) : Fin n → Fin 4 → ℂ :=
  fun i =>
    ((1 - α : ℝ) : ℂ) • z i +
      ((α / ((n : ℝ) - 1) : ℝ) : ℂ) •
        (((((n - 1 : ℕ) : ℝ) - (i.val : ℝ) : ℝ) : ℂ) • z ⟨0, Fin.pos i⟩ +
          (((i.val : ℝ) : ℝ) : ℂ) • z ⟨n - 1, Nat.sub_lt (Fin.pos i) zero_lt_one⟩)

lemma coeReal_xBary {n : ℕ} (α : ℝ) (x : Fin n → Fin 4 → ℝ) :
    coeReal n (xBary n α x) = zBary n α (coeReal n x) := by
  ext i μ
  simp [coeReal, xBary, zBary]

lemma zBary_zero {n : ℕ} (z : Fin n → Fin 4 → ℂ) :
    zBary n 0 z = z := by
  ext i μ
  simp [zBary]

lemma xBary_zero {n : ℕ} (x : Fin n → Fin 4 → ℝ) :
    xBary n 0 x = x := by
  ext i μ
  simp [xBary]

private lemma zBary_smul {n : ℕ} (α : ℝ) (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Fin n → Fin 4 → ℂ) : zBary n α (Λ • z) = Λ • zBary n α z := by
  funext i
  change (zBary n α (fun k => (Λ.val.val).mulVec (z k))) i =
    (Λ.val.val).mulVec (zBary n α z i)
  dsimp [zBary]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]

private lemma flc_add {u v : Fin 4 → ℝ}
    (hu : u ∈ forward_light_cone) (hv : v ∈ forward_light_cone) :
    u + v ∈ forward_light_cone := by
  have hu0 : 0 < u 0 := hu.1
  have hv0 : 0 < v 0 := hv.1
  have hu2 : minkowskiInner u u > 0 := hu.2
  have hv2 : minkowskiInner v v > 0 := hv.2
  refine ⟨by simp only [Pi.add_apply]; linarith, ?_⟩
  rw [minkowskiInner_explicit] at hu2 hv2 ⊢
  simp only [Pi.add_apply]
  have hu_sp : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 < u 0 ^ 2 := by linarith
  have hv_sp : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 < v 0 ^ 2 := by linarith
  have hcs : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤
      (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    have : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
        (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 =
        (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 1 * v 3 - u 3 * v 1) ^ 2 +
        (u 2 * v 3 - u 3 * v 2) ^ 2 := by ring
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1), sq_nonneg (u 1 * v 3 - u 3 * v 1),
      sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hprod : (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) <
      u 0 ^ 2 * v 0 ^ 2 := by
    have hsp_nn : 0 ≤ u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by positivity
    have hvp_nn : 0 ≤ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by positivity
    nlinarith
  have hdot : u 1 * v 1 + u 2 * v 2 + u 3 * v 3 < u 0 * v 0 := by
    have h0_pos : 0 < u 0 * v 0 := mul_pos hu0 hv0
    nlinarith
  nlinarith

private lemma flc_smul {c : ℝ} (hc : 0 < c) {u : Fin 4 → ℝ}
    (hu : u ∈ forward_light_cone) : c • u ∈ forward_light_cone := by
  refine ⟨by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos hc hu.1, ?_⟩
  rw [mi_smul_left, mi_smul_right]
  exact mul_pos hc (mul_pos hc hu.2)

private lemma zBary_mem_forward_tube {n : ℕ} (hn : 1 < n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ forward_tube_n n) :
    zBary n α z ∈ forward_tube_n n := by
  intro i hi
  have hdiff : zBary n α z i - zBary n α z ⟨i.val + 1, hi⟩ =
      ((1 - α : ℝ) : ℂ) • (z i - z ⟨i.val + 1, hi⟩) +
        ((α / ((n : ℝ) - 1) : ℝ) : ℂ) • (z ⟨0, by omega⟩ - z ⟨n - 1, by omega⟩) := by
    ext μ
    simp only [zBary, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have him_eq : (fun k => -((zBary n α z i - zBary n α z ⟨i.val + 1, hi⟩) k).im) =
      (1 - α) • (fun k => -((z i - z ⟨i.val + 1, hi⟩) k).im) +
        (α / ((n : ℝ) - 1)) • (fun k => -((z ⟨0, by omega⟩ - z ⟨n - 1, by omega⟩) k).im) := by
    ext k
    rw [hdiff]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  rw [him_eq]
  have hsum_flc : (fun k => -((z ⟨0, by omega⟩ - z ⟨n - 1, by omega⟩) k).im) ∈
      forward_light_cone := by
    have htele : ∀ m : ℕ, (hm : 0 < m) → (hmn : m < n) →
        (fun k => -((z ⟨0, by omega⟩ - z ⟨m, hmn⟩) k).im) ∈ forward_light_cone := by
      intro m hm hmn
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          exact hz ⟨0, by omega⟩ hmn
        · have hstep : (fun k => -((z ⟨0, by omega⟩ - z ⟨m + 1, hmn⟩) k).im) =
              (fun k => -((z ⟨0, by omega⟩ - z ⟨m, by omega⟩) k).im) +
                (fun k => -((z ⟨m, by omega⟩ - z ⟨m + 1, hmn⟩) k).im) := by
            ext k; simp
          rw [hstep]
          exact flc_add (ih (by omega) (by omega)) (hz ⟨m, by omega⟩ hmn)
    exact htele (n - 1) (by omega) (by omega)
  have hi_flc : (fun k => -((z i - z ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone :=
    hz i hi
  have hden : 0 < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp only [sub_zero, one_smul, zero_div, zero_smul, add_zero]
    exact hi_flc
  · rcases eq_or_lt_of_le hα1 with rfl | hα_lt
    · simp only [sub_self, zero_smul, zero_add]
      exact flc_smul (div_pos hα_pos hden) hsum_flc
    · exact flc_add
        (flc_smul (sub_pos.mpr hα_lt) hi_flc)
        (flc_smul (div_pos hα_pos hden) hsum_flc)

lemma zBary_mem_extended_tube {n : ℕ} (hn : 1 < n) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ extended_tube_n n) :
    zBary n α z ∈ extended_tube_n n := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, rfl⟩
  dsimp only
  rw [zBary_smul]
  exact Set.mem_iUnion.mpr ⟨Λ, zBary n α w, zBary_mem_forward_tube hn hα0 hα1 hw, rfl⟩

lemma xBary_xDamp_mem_jost {n : ℕ} (hn : 1 < n)
    {y₀ : Fin n → Fin 4 → ℝ} (hy₀_ts : y₀ ∈ totallySpacelike n)
    (hy₀_not : coeReal n y₀ ∉ permutedExtendedTube n)
    (hnonpos : ∀ v ∈ jost_convex_hull n y₀, minkowskiInner v v ≤ 0)
    {α lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hlam : |lam| ≤ 1) :
    xBary n α (xDamp y₀ lam) ∈ jost_points_n n := by
  have hstrict := nonpos_hull_strict_spacelike_interior hn hy₀_ts hy₀_not hnonpos
  let S : Set (Fin 4 → ℝ) := { w | ∃ l : Fin (n - 1) → ℝ,
    (∀ j, 0 < l j) ∧ (∑ j, l j = 1) ∧ w = dampMap lam (∑ j, l j • dVec y₀ j) }
  have hS_conv : Convex ℝ S := by
    rintro w₁ ⟨l₁, hl1p, hl1s, rfl⟩ w₂ ⟨l₂, hl2p, hl2s, rfl⟩ a b ha hb hab
    refine ⟨fun j => a * l₁ j + b * l₂ j, fun j => ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb_pos : 0 < b := by linarith
        simpa using mul_pos hb_pos (hl2p j)
      · have hb_nn : 0 ≤ b * l₂ j := mul_nonneg hb (hl2p j).le
        linarith [mul_pos ha_pos (hl1p j)]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hl1s, hl2s]
      linarith
    · rw [← dampMap_smul, ← dampMap_smul, ← dampMap_add]
      congr 1
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, smul_smul, ← add_smul]
  have hden : 0 < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast hn
    linarith
  have h_end : ∀ m : ℕ, (hm : m < n) →
      xDamp y₀ lam ⟨0, by omega⟩ - xDamp y₀ lam ⟨m, hm⟩ =
        dampMap lam (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.val < m), dVec y₀ j) := by
    intro m hm
    rw [xDamp_sub_eq_dampMap]
    congr 1
    induction m with
    | zero =>
      have : Finset.univ.filter (fun j : Fin (n - 1) => j.val < 0) = ∅ := by
        ext j; simp
      rw [this, Finset.sum_empty]
      ext μ; simp
    | succ m ih =>
      have hm_lt : m < n := by omega
      have hsub : y₀ ⟨0, by omega⟩ - y₀ ⟨m + 1, hm⟩ =
          (y₀ ⟨0, by omega⟩ - y₀ ⟨m, hm_lt⟩) + dVec y₀ ⟨m, by omega⟩ := by
        ext μ; simp [dVec]
      have hfil : Finset.univ.filter (fun j : Fin (n - 1) => j.val < m + 1) =
          insert ⟨m, by omega⟩ (Finset.univ.filter (fun j : Fin (n - 1) => j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨m, by omega⟩ : Fin (n - 1)) ∉
          Finset.univ.filter (fun j : Fin (n - 1) => j.val < m) := by simp
      rw [hsub, ih hm_lt, hfil, Finset.sum_insert hnot, add_comm]
  have h_sub : jost_differences_n n (xBary n α (xDamp y₀ lam)) ⊆ S := by
    rintro v ⟨i, hi, rfl⟩
    let k₀ : Fin (n - 1) := ⟨i.val, by omega⟩
    let l : Fin (n - 1) → ℝ := fun j => (if j = k₀ then 1 - α else 0) + α / ((n : ℝ) - 1)
    refine ⟨l, fun j => ?_, ?_, ?_⟩
    · have h1 : 0 ≤ (if j = k₀ then 1 - α else 0) := by split_ifs <;> linarith
      linarith [div_pos hα0 hden]
    · dsimp [l]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        have : 1 ≤ n := by omega
        rw [Nat.cast_sub this, Nat.cast_one]
      rw [hnm1]
      field_simp [hden.ne']
      ring
    · have hfull : Finset.univ.filter (fun j : Fin (n - 1) => j.val < n - 1) = Finset.univ := by
        ext j; simp
      have h_all : xDamp y₀ lam ⟨0, by omega⟩ - xDamp y₀ lam ⟨n - 1, by omega⟩ =
          dampMap lam (∑ j : Fin (n - 1), dVec y₀ j) := by
        rw [h_end (n - 1) (by omega), hfull]
      have hdiff_eq : xBary n α (xDamp y₀ lam) i - xBary n α (xDamp y₀ lam) ⟨i.val + 1, hi⟩ =
          (1 - α) • (xDamp y₀ lam i - xDamp y₀ lam ⟨i.val + 1, hi⟩) +
            (α / ((n : ℝ) - 1)) •
              (xDamp y₀ lam ⟨0, by omega⟩ - xDamp y₀ lam ⟨n - 1, by omega⟩) := by
        ext μ
        dsimp [xBary]
        push_cast
        ring
      have h_sum_l : ∑ j, l j • dVec y₀ j =
          (1 - α) • dVec y₀ k₀ + (α / ((n : ℝ) - 1)) • ∑ j, dVec y₀ j := by
        dsimp [l]
        have : ∑ j, ((if j = k₀ then 1 - α else 0) + α / ((n : ℝ) - 1)) • dVec y₀ j =
            ∑ j, (if j = k₀ then 1 - α else 0) • dVec y₀ j +
              ∑ j, (α / ((n : ℝ) - 1)) • dVec y₀ j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_smul]
        rw [this, ← Finset.smul_sum]
        congr 1
        simp
      rw [hdiff_eq, xDamp_sub_eq_dampMap, h_all, h_sum_l, dampMap_add, dampMap_smul, dampMap_smul]
      rfl
  intro v hv
  rcases convexHull_min h_sub hS_conv hv with ⟨l, hl_pos, hl_sum, rfl⟩
  change minkowskiInner (dampMap lam (∑ j, l j • dVec y₀ j))
    (dampMap lam (∑ j, l j • dVec y₀ j)) < 0
  exact (minkowskiInner_dampMap_le hlam _).trans_lt (hstrict l hl_pos hl_sum)


end

end QFT
