import QFT.Envelope.FourPoint.Base

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix

namespace QFT

noncomputable section

private lemma m4_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma m4_fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma m4_fin6_cases (k : Fin 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

theorem m4_union_iUnion_disjoint_branches {ι : Type*} {m : ℕ}
    {D : Set (Fin m → ℂ)} {W : ι → Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (hW_open : ∀ b, IsOpen (W b))
    (hW_disj : Pairwise fun b₁ b₂ => Disjoint (W b₁) (W b₂))
    (h_ext : ∀ b, IsHolomorphicExtensionDomainC D (D ∪ W b)) :
    IsHolomorphicExtensionDomainC D (D ∪ ⋃ b, W b) := by
  let Ω : Set (Fin m → ℂ) := D ∪ ⋃ b, W b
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
  let Fb : ι → (Fin m → ℂ) → ℂ := fun b => Classical.choose ((h_ext b).2.2.2 f hf)
  have hFb_diff : ∀ b, DifferentiableOn ℂ (Fb b) (D ∪ W b) := fun b =>
    (Classical.choose_spec ((h_ext b).2.2.2 f hf)).1
  have hFb_eq : ∀ b, Set.EqOn (Fb b) f D := fun b =>
    (Classical.choose_spec ((h_ext b).2.2.2 f hf)).2
  let F : (Fin m → ℂ) → ℂ := fun z =>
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

theorem m4_lift_superset {m : ℕ} {D D' W : Set (Fin m → ℂ)}
    (hD_ne : D.Nonempty) (hD'_open : IsOpen D') (hD'_conn : IsConnected D')
    (h_sub : D ⊆ D') (h_disj : Disjoint W (D' \ D))
    (h_ext : IsHolomorphicExtensionDomainC D (D ∪ W)) :
    IsHolomorphicExtensionDomainC D' (D' ∪ W) := by
  have h_eq : D' ∪ W = D' ∪ (D ∪ W) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inr hx)
    · rintro (hx | hx | hx)
      · exact Or.inl hx
      · exact Or.inl (h_sub hx)
      · exact Or.inr hx
  have hΩ_open : IsOpen (D' ∪ W) := by
    rw [h_eq]
    exact hD'_open.union h_ext.1
  have hΩ_conn : IsConnected (D' ∪ W) := by
    rw [h_eq]
    obtain ⟨d₀, hd₀⟩ := hD_ne
    refine ⟨⟨d₀, Or.inl (h_sub hd₀)⟩, ?_⟩
    exact hD'_conn.isPreconnected.union' ⟨d₀, h_sub hd₀, Or.inl hd₀⟩ h_ext.2.1.isPreconnected
  refine ⟨hΩ_open, hΩ_conn, Set.subset_union_left, fun f hf => ?_⟩
  obtain ⟨G, hG_diff, hG_eq⟩ := h_ext.2.2.2 f (hf.mono h_sub)
  classical
  let F : (Fin m → ℂ) → ℂ := fun x => if x ∈ D' then f x else G x
  have hF_eq_D' : Set.EqOn F f D' := fun x hx => ite_eq_left hx
  have hF_eq_DW : Set.EqOn F G (D ∪ W) := by
    intro x hx
    by_cases hxD' : x ∈ D'
    · dsimp only [F]
      rw [ite_eq_left hxD']
      rcases hx with hxD | hxW
      · exact (hG_eq hxD).symm
      · have hxD : x ∈ D := by
          by_contra hx_notD
          exact Set.disjoint_left.mp h_disj hxW ⟨hxD', hx_notD⟩
        exact (hG_eq hxD).symm
    · dsimp only [F]
      exact ite_eq_right hxD'
  refine ⟨F, fun x hx => ?_, hF_eq_D'⟩
  rcases h_eq ▸ hx with hxD' | hxDW
  · exact (((hf x hxD').differentiableAt (hD'_open.mem_nhds hxD')).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hD'_open.mem_nhds hxD') fun y hy =>
        hF_eq_D' hy)).differentiableWithinAt
  · exact (((hG_diff x hxDW).differentiableAt (h_ext.1.mem_nhds hxDW)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (h_ext.1.mem_nhds hxDW) fun y hy =>
        hF_eq_DW hy)).differentiableWithinAt

private lemma m4_dist_permInv4_le (π : Equiv.Perm (Fin 4)) (W₁ W₂ : Fin 6 → ℂ) :
    dist (permInv4 π W₁) (permInv4 π W₂) ≤ dist W₁ W₂ := by
  rw [dist_pi_le_iff dist_nonneg]
  intro k
  exact dist_le_pi_dist W₁ W₂ (permPairIdx4 π k)

private lemma m4_dist_permInv4_eq (π : Equiv.Perm (Fin 4)) (W₁ W₂ : Fin 6 → ℂ) :
    dist (permInv4 π W₁) (permInv4 π W₂) = dist W₁ W₂ := by
  refine le_antisymm (m4_dist_permInv4_le π W₁ W₂) ?_
  have h1 := m4_dist_permInv4_le π⁻¹ (permInv4 π W₁) (permInv4 π W₂)
  rwa [permInv4_inv_cancel, permInv4_inv_cancel] at h1

private lemma m4_norm_permInv4 (π : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) :
    ‖permInv4 π W‖ = ‖W‖ := by
  have h0 : permInv4 π (0 : Fin 6 → ℂ) = 0 := rfl
  simpa only [dist_zero_right, h0] using m4_dist_permInv4_eq π W 0

private lemma m4_permInv4_smul (π : Equiv.Perm (Fin 4)) (a : ℂ) (W : Fin 6 → ℂ) :
    permInv4 π (a • W) = a • permInv4 π W := rfl

private lemma m4_dist_conjInv4 (W₁ W₂ : Fin 6 → ℂ) :
    dist (conjInv4 W₁) (conjInv4 W₂) = dist W₁ W₂ := by
  have hle : ∀ X Y : Fin 6 → ℂ, dist (conjInv4 X) (conjInv4 Y) ≤ dist X Y := fun X Y => by
    rw [dist_pi_le_iff dist_nonneg]
    intro k
    rw [dist_eq_norm]
    simp only [conjInv4, conjVecC, ← map_sub, Complex.norm_conj]
    rw [← dist_eq_norm]
    exact dist_le_pi_dist X Y k
  refine le_antisymm (hle W₁ W₂) ?_
  have h1 := hle (conjInv4 W₁) (conjInv4 W₂)
  rwa [conjInv4_conjInv4, conjInv4_conjInv4] at h1

private lemma m4_conjInv4_real_smul (c : ℝ) (W : Fin 6 → ℂ) :
    conjInv4 ((c : ℂ) • W) = (c : ℂ) • conjInv4 W := by
  ext k
  simp [conjInv4, conjVecC]

private lemma m4_conjInv4_eq_self {W : Fin 6 → ℂ} (hW : ∀ k : Fin 6, (W k).im = 0) :
    conjInv4 W = W := by
  ext k
  exact Complex.conj_eq_iff_im.mpr (hW k)

private lemma m4_smul_permInv4_cancel {c : ℝ} (hc : 0 < c) (π : Equiv.Perm (Fin 4))
    (W : Fin 6 → ℂ) :
    (c : ℂ) • permInv4 π (((c⁻¹ : ℝ) : ℂ) • permInv4 π⁻¹ W) = W := by
  ext k
  have hk_id : permInv4 π (permInv4 π⁻¹ W) k = W k := by
    rw [permInv4_cancel_inv]
  change (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * permInv4 π⁻¹ W (permPairIdx4 π k)) = W k
  change permInv4 π⁻¹ W (permPairIdx4 π k) = W k at hk_id
  rw [hk_id, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',
    Complex.ofReal_one, one_mul]

private lemma m4_forward_light_cone_smul_pos {t : ℝ} (ht : 0 < t) {y : Fin 4 → ℝ}
    (hy : y ∈ forward_light_cone) : (t • y) ∈ forward_light_cone := by
  refine ⟨mul_pos ht hy.1, ?_⟩
  have hin : minkowskiInner (t • y) (t • y) = t ^ 2 * minkowskiInner y y := by
    rw [minkowskiInner_explicit, minkowskiInner_explicit]
    change (t * y 0) * (t * y 0) - (t * y 1) * (t * y 1) - (t * y 2) * (t * y 2) -
        (t * y 3) * (t * y 3) =
      t ^ 2 * (y 0 * y 0 - y 1 * y 1 - y 2 * y 2 - y 3 * y 3)
    ring
  rw [hin]
  exact mul_pos (sq_pos_of_pos ht) hy.2

private lemma m4_extendedTube4_scale_invariant {c : ℝ} (hc : 0 < c) {z : Fin 4 → Fin 4 → ℂ}
    (hz : z ∈ extended_tube_n 4) : (c : ℂ) • z ∈ extended_tube_n 4 := by
  rcases Set.mem_iUnion.mp hz with ⟨Λ, w, hw, hzw⟩
  refine Set.mem_iUnion.mpr ⟨Λ, (c : ℂ) • w, ?_, ?_⟩
  · intro i hi
    have hfl := hw i hi
    have him : (fun k => -((((c : ℂ) • w) i - ((c : ℂ) • w) ⟨i.val + 1, hi⟩) k).im) =
        c • (fun k => -((w i - w ⟨i.val + 1, hi⟩) k).im) := by
      ext k
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.sub_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    change (fun k => -((((c : ℂ) • w) i - ((c : ℂ) • w) ⟨i.val + 1, hi⟩) k).im) ∈
      forward_light_cone
    rw [him]
    exact m4_forward_light_cone_smul_pos hc hfl
  · ext i μ
    change (Λ.val.val *ᵥ ((c : ℂ) • w i)) μ = ((c : ℂ) • z i) μ
    rw [Matrix.mulVec_smul]
    have hzi : Λ.val.val *ᵥ w i = z i := congrFun hzw i
    simp [hzi]

private lemma m4_permutedExtendedTube4_scale_invariant {c : ℝ} (hc : 0 < c)
    {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ permutedExtendedTube 4) :
    (c : ℂ) • z ∈ permutedExtendedTube 4 := by
  rcases Set.mem_iUnion.mp hz with ⟨π, hzπ⟩
  exact Set.mem_iUnion.mpr ⟨π, m4_extendedTube4_scale_invariant hc hzπ⟩

private lemma m4_invariantPermutedTube4_scale_invariant {c : ℝ} (hc : 0 < c)
    {W : Fin 6 → ℂ} (hW : W ∈ invariantPermutedTube4) :
    (c : ℂ) • W ∈ invariantPermutedTube4 := by
  rcases hW with ⟨z, hz, rfl⟩
  let s : ℝ := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
  refine ⟨(s : ℂ) • z, m4_permutedExtendedTube4_scale_invariant hs_pos hz, ?_⟩
  have hsq : ∀ i j : Fin 4,
      complexMinkowskiSq (((s : ℂ) • z) i - ((s : ℂ) • z) j) =
        (c : ℂ) * complexMinkowskiSq (z i - z j) := fun i j => by
    have hdiff : ((s : ℂ) • z) i - ((s : ℂ) • z) j = (s : ℂ) • (z i - z j) := by
      ext μ
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, complexMinkowskiSq_smul, ← Complex.ofReal_pow, Real.sq_sqrt hc.le]
  ext k
  rcases m4_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsq 0 1
  · exact hsq 1 2
  · exact hsq 2 3
  · exact hsq 0 2
  · exact hsq 1 3
  · exact hsq 0 3

private lemma m4_invariantCutDomain4_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ invariantCutDomain4) : permInv4 π W ∈ invariantCutDomain4 :=
  fun k => hW (permPairIdx4 π k)

private lemma m4_invariantCutDomain4_pos_smul {c : ℝ} (hc : 0 < c) {W : Fin 6 → ℂ}
    (hW : W ∈ invariantCutDomain4) : (c : ℂ) • W ∈ invariantCutDomain4 := by
  intro k hray
  apply hW k
  rcases hray with ⟨him, hre⟩
  refine ⟨?_, ?_⟩
  · have h1 : c * (W k).im = 0 := by simpa using him
    exact (mul_eq_zero.mp h1).resolve_left hc.ne'
  · have h1 : 0 ≤ c * (W k).re := by simpa using hre
    exact nonneg_of_mul_nonneg_right h1 hc

private lemma m4_gramDet4_swap (i j : Fin 4) (W : Fin 6 → ℂ) :
    gramDet4 (permInv4 (Equiv.swap i j) W) = gramDet4 W := by
  by_cases hij : i = j
  · subst hij
    rw [Equiv.swap_self]
    change gramDet4 (permInv4 1 W) = gramDet4 W
    rw [permInv4_one]
  · rcases m4_fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases m4_fin4_cases j with rfl | rfl | rfl | rfl <;>
      try exact absurd rfl hij
    all_goals
      dsimp [gramDet4]
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp only [gramMatrixOfInv4, permInv4, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, permPairIdx4, pairIdx4, Equiv.swap_apply_def,
        Fin.reduceEq, and_true, and_false, or_true, or_false, ↓reduceIte]
      ring

lemma gramDet4_permInv4 (π : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) :
    gramDet4 (permInv4 π W) = gramDet4 W := by
  induction π using Equiv.Perm.swap_induction_on generalizing W with
  | one => rw [permInv4_one]
  | swap_mul σ i j _ ih =>
    rw [permInv4_mul, ih, m4_gramDet4_swap]

lemma gramDet4_smul (a : ℂ) (W : Fin 6 → ℂ) :
    gramDet4 (a • W) = a ^ 3 * gramDet4 W := by
  have hm : gramMatrixOfInv4 (a • W) = a • gramMatrixOfInv4 W := by
    ext i j
    rcases m4_fin3_cases i with rfl | rfl | rfl <;>
      rcases m4_fin3_cases j with rfl | rfl | rfl <;>
      · rw [Matrix.smul_apply]
        simp only [gramMatrixOfInv4, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
        first | done | ring
  dsimp [gramDet4]
  rw [hm, Matrix.det_smul, Fintype.card_fin]

private def m4_U12_R_Prop (W : Fin 6 → ℂ) : Prop :=
  (∀ k : Fin 6, (W k).im = 0 ∧ (W k).re < 0) ∧ 0 < (gramDet4 W).re

private lemma m4_U12_R_Prop_permInv4 (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : m4_U12_R_Prop W) : m4_U12_R_Prop (permInv4 π W) := by
  refine ⟨fun k => hW.1 (permPairIdx4 π k), ?_⟩
  rw [gramDet4_permInv4]
  exact hW.2

private lemma m4_U12_R_Prop_pos_smul {c : ℝ} (hc : 0 < c) {W : Fin 6 → ℂ}
    (hW : m4_U12_R_Prop W) : m4_U12_R_Prop ((c : ℂ) • W) := by
  refine ⟨fun k => ?_, ?_⟩
  · have hk := hW.1 k
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.mul_re, sub_zero, hk.1, mul_zero, true_and]
    exact mul_neg_of_pos_of_neg hc hk.2
  · rw [gramDet4_smul, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (pow_pos hc 3) hW.2

private lemma m4_symOppNeg4_U12 {c : ℝ} (hc : 2 < c) : m4_U12_R_Prop (symOppNeg4 c) := by
  refine ⟨fun k => ?_, ?_⟩
  · rcases m4_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [symOppNeg4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.neg_im, Complex.one_im, neg_zero, Complex.ofReal_im, Complex.neg_re,
          Complex.one_re, Complex.ofReal_re, true_and]
        linarith
  · rw [gramDet4_symOppNeg4, Complex.ofReal_re]
    have h1 : 0 < c ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 < c - 2 := by linarith
    positivity

private noncomputable def m4_omega_ts : Set (Fin 6 → ℂ) :=
  Classical.choose exists_fourPoint_holomorphicExtension_all_totallySpacelike4

private lemma m4_omega_ts_spec :
    IsHolomorphicExtensionDomainC invariantPermutedTube4 m4_omega_ts ∧
    IsAnalyticExtensionDomainC invariantPermutedTube4 m4_omega_ts ∧
    m4_omega_ts ⊆ invariantCutDomain4 ∧
    realSpacelikeInv4 ⊆ m4_omega_ts ∧
    (∀ x ∈ totallySpacelike4,
      coeReal 4 x ∈ invariantMap4 ⁻¹' m4_omega_ts ∧
      invariantMap4 (coeReal 4 x) ∈ m4_omega_ts) ∧
    ∀ x ∈ totallySpacelike4,
      coeReal 4 x ∉ permutedExtendedTube 4 →
        0 < (gramDet4 (invariantMap4 (coeReal 4 x))).re ∧
        invariantMap4 (coeReal 4 x) ∈
          (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4 :=
  Classical.choose_spec exists_fourPoint_holomorphicExtension_all_totallySpacelike4

private lemma m4_U12_mem_realSpacelikeInv4 {W : Fin 6 → ℂ} (hW : m4_U12_R_Prop W) :
    W ∈ realSpacelikeInv4 :=
  totallySpacelike4_gramDet_classification.2.1 W hW.1 hW.2

private lemma m4_U12_mem_omega_ts {W : Fin 6 → ℂ} (hW : m4_U12_R_Prop W) :
    W ∈ m4_omega_ts :=
  m4_omega_ts_spec.2.2.2.1 (m4_U12_mem_realSpacelikeInv4 hW)

private lemma m4_U12_mem_closure_pet {W : Fin 6 → ℂ} (hW : m4_U12_R_Prop W) :
    W ∈ closure invariantPermutedTube4 := by
  have hW_rs := m4_U12_mem_realSpacelikeInv4 hW
  rcases hW_rs with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have h_wight := Classical.choose_spec exists_fourPoint_wightman_extension_all_totallySpacelike4
  have hx_cl : coeReal 4 x ∈ closure (permutedExtendedTube 4) := (h_wight.2.2.2.2.2.1 x hx).2
  have himg : invariantMap4 '' closure (permutedExtendedTube 4) ⊆
      closure invariantPermutedTube4 := by
    refine (image_closure_subset_closure_image continuous_invariantMap4).trans ?_
    refine closure_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_permutedExtendedTube_four_iff_invariantMap4 z).mp hz
  exact himg ⟨coeReal 4 x, hx_cl, rfl⟩

private def m4_P_real : Type :=
  { W : Fin 6 → ℂ // m4_U12_R_Prop W ∧ ‖W‖ = 1 }

private lemma m4_symOppNeg4_five_norm : ‖symOppNeg4 5‖ = 5 := by
  have hle : ‖symOppNeg4 5‖ ≤ 5 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k => by
    rcases m4_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [symOppNeg4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          norm_neg, norm_one, Complex.norm_real]
        norm_num
  have hge : 5 ≤ ‖symOppNeg4 5‖ := by
    have h3 := norm_le_pi_norm (symOppNeg4 5) 3
    have hv : ‖symOppNeg4 5 3‖ = 5 := by simp [symOppNeg4]
    linarith
  exact le_antisymm hle hge

private instance : Nonempty m4_P_real := by
  refine ⟨⟨((1 / 5 : ℝ) : ℂ) • symOppNeg4 5,
    m4_U12_R_Prop_pos_smul (by norm_num) (m4_symOppNeg4_U12 (by norm_num)), ?_⟩⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), m4_symOppNeg4_five_norm]
  norm_num

private def m4_reProj (W : Fin 6 → ℂ) : Fin 6 → ℂ := fun k => ((W k).re : ℂ)

private lemma m4_continuous_reProj : Continuous m4_reProj :=
  continuous_pi fun k =>
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply k))

private lemma m4_reProj_eq_self {W : Fin 6 → ℂ} (hW : ∀ k : Fin 6, (W k).im = 0) :
    m4_reProj W = W := by
  ext k
  exact Complex.ext rfl (hW k).symm

private lemma m4_dist_reProj_le {W W₀ : Fin 6 → ℂ} (hW₀ : ∀ k : Fin 6, (W₀ k).im = 0) :
    dist (m4_reProj W) W₀ ≤ dist W W₀ := by
  rw [dist_pi_le_iff dist_nonneg]
  intro k
  have hk0 : W₀ k = ((W₀ k).re : ℂ) := Complex.ext rfl (hW₀ k)
  have hdiff : m4_reProj W k - W₀ k = (((W k).re - (W₀ k).re : ℝ) : ℂ) := by
    dsimp [m4_reProj]
    conv_lhs => rhs; rw [hk0]
    simp
  have hle : dist (m4_reProj W k) (W₀ k) ≤ dist (W k) (W₀ k) := by
    rw [dist_eq_norm, dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : (-(W k - W₀ k)).re ≤ ‖-(W k - W₀ k)‖ := Complex.re_le_norm _
      rw [Complex.neg_re, Complex.sub_re, norm_neg] at h1
      linarith
    · have h1 : (W k - W₀ k).re ≤ ‖W k - W₀ k‖ := Complex.re_le_norm _
      rw [Complex.sub_re] at h1
      linarith
  exact hle.trans (dist_le_pi_dist W W₀ k)

private lemma m4_reProj_pos_smul {c : ℝ} (W : Fin 6 → ℂ) :
    m4_reProj ((c : ℂ) • W) = (c : ℂ) • m4_reProj W := by
  ext k
  simp [m4_reProj]

private lemma m4_reProj_permInv4 (π : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) :
    m4_reProj (permInv4 π W) = permInv4 π (m4_reProj W) := rfl

private lemma m4_exists_real_ball_props (p : m4_P_real) :
    ∃ r : ℝ, 0 < r ∧
      Metric.ball p.1 r ⊆ m4_omega_ts ∧
      ∀ W ∈ Metric.ball p.1 r,
        (∀ k : Fin 6, (W k).re < 0 ∧ |(W k).im| < (1 / 8 : ℝ) * |(W k).re|) ∧
        0 < (gramDet4 W).re ∧
        m4_U12_R_Prop (m4_reProj W) := by
  have hp_omega : p.1 ∈ m4_omega_ts := m4_U12_mem_omega_ts p.2.1
  have h1 : IsOpen m4_omega_ts := m4_omega_ts_spec.1.1
  have h2 : IsOpen { W : Fin 6 → ℂ |
      ∀ k : Fin 6, (W k).re < 0 ∧ |(W k).im| < (1 / 8 : ℝ) * |(W k).re| } := by
    have heq : { W : Fin 6 → ℂ |
        ∀ k : Fin 6, (W k).re < 0 ∧ |(W k).im| < (1 / 8 : ℝ) * |(W k).re| } =
        ⋂ k : Fin 6,
          { W | (W k).re < 0 } ∩ { W | |(W k).im| < (1 / 8 : ℝ) * |(W k).re| } := by
      ext W; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun k => ?_
    have hre : Continuous fun W : Fin 6 → ℂ => (W k).re :=
      Complex.continuous_re.comp (continuous_apply k)
    have him : Continuous fun W : Fin 6 → ℂ => (W k).im :=
      Complex.continuous_im.comp (continuous_apply k)
    exact (isOpen_lt hre continuous_const).inter
      (isOpen_lt him.abs (continuous_const.mul hre.abs))
  have hdet_cont : Continuous fun W : Fin 6 → ℂ => (gramDet4 W).re :=
    Complex.continuous_re.comp differentiable_gramDet4.continuous
  have h3 : IsOpen { W : Fin 6 → ℂ | 0 < (gramDet4 W).re } :=
    isOpen_lt continuous_const hdet_cont
  have h4 : IsOpen { W : Fin 6 → ℂ | 0 < (gramDet4 (m4_reProj W)).re } :=
    isOpen_lt continuous_const (hdet_cont.comp m4_continuous_reProj)
  have hp2 : ∀ k : Fin 6, (p.1 k).re < 0 ∧ |(p.1 k).im| < (1 / 8 : ℝ) * |(p.1 k).re| := by
    intro k
    have hk := p.2.1.1 k
    refine ⟨hk.2, ?_⟩
    rw [hk.1, abs_zero]
    have hneg : 0 < -(p.1 k).re := neg_pos.mpr hk.2
    rw [abs_of_neg hk.2]
    positivity
  have hp4 : 0 < (gramDet4 (m4_reProj p.1)).re := by
    rw [m4_reProj_eq_self fun k => (p.2.1.1 k).1]
    exact p.2.1.2
  have hU_open : IsOpen (m4_omega_ts ∩
      ({ W : Fin 6 → ℂ | ∀ k : Fin 6, (W k).re < 0 ∧ |(W k).im| < (1 / 8 : ℝ) * |(W k).re| } ∩
      ({ W : Fin 6 → ℂ | 0 < (gramDet4 W).re } ∩
      { W : Fin 6 → ℂ | 0 < (gramDet4 (m4_reProj W)).re }))) :=
    h1.inter (h2.inter (h3.inter h4))
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open p.1 ⟨hp_omega, hp2, p.2.1.2, hp4⟩
  refine ⟨r, hr, hr_sub.trans Set.inter_subset_left, fun W hW => ?_⟩
  have hmem := hr_sub hW
  constructor
  · exact hmem.2.1
  constructor
  · exact hmem.2.2.1
  refine ⟨fun k => ⟨Complex.ofReal_im _, ?_⟩, hmem.2.2.2⟩
  simpa [m4_reProj] using (hmem.2.1 k).1

private noncomputable def m4_realRadius (p : m4_P_real) : ℝ :=
  Classical.choose (m4_exists_real_ball_props p)

private lemma m4_realRadius_pos (p : m4_P_real) : 0 < m4_realRadius p :=
  (Classical.choose_spec (m4_exists_real_ball_props p)).1

private lemma m4_realRadius_sub_omega_ts (p : m4_P_real) :
    Metric.ball p.1 (m4_realRadius p) ⊆ m4_omega_ts :=
  (Classical.choose_spec (m4_exists_real_ball_props p)).2.1

private lemma m4_realRadius_props (p : m4_P_real) {W : Fin 6 → ℂ}
    (hW : W ∈ Metric.ball p.1 (m4_realRadius p)) :
    (∀ k : Fin 6, (W k).re < 0 ∧ |(W k).im| < (1 / 8 : ℝ) * |(W k).re|) ∧
      0 < (gramDet4 W).re ∧ m4_U12_R_Prop (m4_reProj W) :=
  (Classical.choose_spec (m4_exists_real_ball_props p)).2.2 W hW

private abbrev m4_realIdx : Type :=
  m4_P_real × Equiv.Perm (Fin 4) × { c : ℝ // 0 < c }

private def m4_realBall (b : m4_realIdx) : Set (Fin 6 → ℂ) :=
  Metric.ball ((b.2.2.1 : ℂ) • permInv4 b.2.1 b.1.1) (b.2.2.1 * m4_realRadius b.1)

def m4RealSpacelikeDomain4 : Set (Fin 6 → ℂ) :=
  invariantPermutedTube4 ∪ ⋃ b : m4_realIdx, m4_realBall b

private lemma m4_mem_realBall_iff (b : m4_realIdx) (W : Fin 6 → ℂ) :
    W ∈ m4_realBall b ↔
      ((b.2.2.1⁻¹ : ℝ) : ℂ) • permInv4 b.2.1⁻¹ W ∈ Metric.ball b.1.1 (m4_realRadius b.1) := by
  have hc : 0 < b.2.2.1 := b.2.2.2
  have hinv_c : ((b.2.2.1⁻¹ : ℝ) : ℂ) • ((b.2.2.1 : ℂ) • permInv4 b.2.1 b.1.1) =
      permInv4 b.2.1 b.1.1 := by
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  have hperm_inv : permInv4 b.2.1⁻¹ ((b.2.2.1 : ℂ) • permInv4 b.2.1 b.1.1) =
      (b.2.2.1 : ℂ) • b.1.1 := by
    rw [m4_permInv4_smul, permInv4_inv_cancel]
  have heq : dist (((b.2.2.1⁻¹ : ℝ) : ℂ) • permInv4 b.2.1⁻¹ W) b.1.1 =
      b.2.2.1⁻¹ * dist W ((b.2.2.1 : ℂ) • permInv4 b.2.1 b.1.1) := by
    have hback : b.1.1 = ((b.2.2.1⁻¹ : ℝ) : ℂ) • permInv4 b.2.1⁻¹
        ((b.2.2.1 : ℂ) • permInv4 b.2.1 b.1.1) := by
      rw [hperm_inv, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne',
        Complex.ofReal_one, one_smul]
    conv_lhs => rhs; rw [hback]
    rw [dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hc).le, ← dist_eq_norm, m4_dist_permInv4_eq]
  rw [m4_realBall, Metric.mem_ball, Metric.mem_ball, heq]
  constructor
  · intro h
    calc b.2.2.1⁻¹ * dist W ((b.2.2.1 : ℂ) • permInv4 b.2.1 b.1.1)
        < b.2.2.1⁻¹ * (b.2.2.1 * m4_realRadius b.1) := mul_lt_mul_of_pos_left h (inv_pos.mpr hc)
      _ = m4_realRadius b.1 := by field_simp [hc.ne']
  · intro h
    have hmul := mul_lt_mul_of_pos_left h hc
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
    exact hmul

private lemma m4_realBall_center_U12 (b : m4_realIdx) :
    m4_U12_R_Prop ((b.2.2.1 : ℂ) • permInv4 b.2.1 b.1.1) :=
  m4_U12_R_Prop_pos_smul b.2.2.2 (m4_U12_R_Prop_permInv4 b.2.1 b.1.2.1)

private lemma m4_realBall_reProj_U12 (b : m4_realIdx) {W : Fin 6 → ℂ} (hW : W ∈ m4_realBall b) :
    m4_U12_R_Prop (m4_reProj W) := by
  have hW0 := (m4_realRadius_props b.1 ((m4_mem_realBall_iff b W).mp hW)).2.2
  have hre : m4_reProj W = (b.2.2.1 : ℂ) • permInv4 b.2.1
      (m4_reProj (((b.2.2.1⁻¹ : ℝ) : ℂ) • permInv4 b.2.1⁻¹ W)) := by
    rw [m4_reProj_pos_smul, m4_reProj_permInv4]
    exact (m4_smul_permInv4_cancel b.2.2.2 b.2.1 (m4_reProj W)).symm
  rw [hre]
  exact m4_U12_R_Prop_pos_smul b.2.2.2 (m4_U12_R_Prop_permInv4 b.2.1 hW0)

private lemma m4_realBall_props (b : m4_realIdx) {W : Fin 6 → ℂ} (hW : W ∈ m4_realBall b) :
    (∀ k : Fin 6, (W k).re < 0 ∧ |(W k).im| < (1 / 8 : ℝ) * |(W k).re|) ∧
      0 < (gramDet4 W).re := by
  let V : Fin 6 → ℂ := ((b.2.2.1⁻¹ : ℝ) : ℂ) • permInv4 b.2.1⁻¹ W
  have hV := m4_realRadius_props b.1 ((m4_mem_realBall_iff b W).mp hW)
  have hW_eq : W = (b.2.2.1 : ℂ) • permInv4 b.2.1 V :=
    (m4_smul_permInv4_cancel b.2.2.2 b.2.1 W).symm
  have hc : 0 < b.2.2.1 := b.2.2.2
  refine ⟨fun k => ?_, ?_⟩
  · have hVk := hV.1 (permPairIdx4 b.2.1 k)
    have hk_eq : W k = (b.2.2.1 : ℂ) * V (permPairIdx4 b.2.1 k) := by
      conv_lhs => rw [hW_eq]
      rfl
    have hre_eq : (W k).re = b.2.2.1 * (V (permPairIdx4 b.2.1 k)).re := by
      rw [hk_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have him_eq : (W k).im = b.2.2.1 * (V (permPairIdx4 b.2.1 k)).im := by
      rw [hk_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hre_eq, him_eq]
    refine ⟨mul_neg_of_pos_of_neg hc hVk.1, ?_⟩
    rw [abs_mul, abs_mul, abs_of_pos hc]
    calc b.2.2.1 * |(V (permPairIdx4 b.2.1 k)).im|
        < b.2.2.1 * ((1 / 8 : ℝ) * |(V (permPairIdx4 b.2.1 k)).re|) :=
          mul_lt_mul_of_pos_left hVk.2 hc
      _ = (1 / 8 : ℝ) * (b.2.2.1 * |(V (permPairIdx4 b.2.1 k)).re|) := by ring
  · rw [hW_eq, gramDet4_smul, gramDet4_permInv4, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (pow_pos hc 3) hV.2.1

private lemma m4_isConnected_union_iUnion_of_inter {α ι : Type*} [TopologicalSpace α]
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

lemma isOpen_m4RealSpacelikeDomain4 : IsOpen m4RealSpacelikeDomain4 :=
  isOpen_invariantPermutedTube4.union (isOpen_iUnion fun _ => Metric.isOpen_ball)

lemma isConnected_m4RealSpacelikeDomain4 : IsConnected m4RealSpacelikeDomain4 := by
  have : Nonempty m4_realIdx := ⟨⟨Classical.arbitrary m4_P_real, 1, ⟨1, zero_lt_one⟩⟩⟩
  refine m4_isConnected_union_iUnion_of_inter isConnected_invariantPermutedTube4
    (fun b => (convex_ball _ _).isPreconnected) fun b => ?_
  have hcl : (b.2.2.1 : ℂ) • permInv4 b.2.1 b.1.1 ∈ closure invariantPermutedTube4 :=
    m4_U12_mem_closure_pet (m4_realBall_center_U12 b)
  rw [Set.inter_comm]
  exact mem_closure_iff_nhds.mp hcl _
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (mul_pos b.2.2.2 (m4_realRadius_pos b.1))))

lemma m4RealSpacelikeDomain4_subset_invariantCutDomain4 :
    m4RealSpacelikeDomain4 ⊆ invariantCutDomain4 := by
  refine Set.union_subset invariantPermutedTube4_subset_invariantCutDomain4 (Set.iUnion_subset ?_)
  intro b W hW
  have hW_eq : W = (b.2.2.1 : ℂ) • permInv4 b.2.1
      (((b.2.2.1⁻¹ : ℝ) : ℂ) • permInv4 b.2.1⁻¹ W) := by
    rw [m4_permInv4_smul, permInv4_cancel_inv, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ b.2.2.2.ne', Complex.ofReal_one, one_smul]
  rw [hW_eq]
  exact m4_invariantCutDomain4_pos_smul b.2.2.2
    (m4_invariantCutDomain4_perm_invariant b.2.1
      (m4_omega_ts_spec.2.2.1 (m4_realRadius_sub_omega_ts b.1 ((m4_mem_realBall_iff b W).mp hW))))

lemma isHolomorphicExtensionDomainC_PET4_m4RealSpacelikeDomain4 :
    IsHolomorphicExtensionDomainC invariantPermutedTube4 m4RealSpacelikeDomain4 := by
  refine ⟨isOpen_m4RealSpacelikeDomain4, isConnected_m4RealSpacelikeDomain4,
    Set.subset_union_left, fun f hf => ?_⟩
  let g_fn : m4_realIdx → (Fin 6 → ℂ) → ℂ := fun b =>
    let f' : (Fin 6 → ℂ) → ℂ := fun V => f ((b.2.2.1 : ℂ) • permInv4 b.2.1 V)
    have hf' : DifferentiableOn ℂ f' invariantPermutedTube4 := by
      refine hf.comp ?_ fun V hV => ?_
      · exact (((differentiable_permInv4 b.2.1).differentiableOn).const_smul
          (b.2.2.1 : ℂ)).mono (Set.subset_univ _)
      · exact m4_invariantPermutedTube4_scale_invariant b.2.2.2
          (invariantPermutedTube4_perm_invariant b.2.1 hV)
    let G := Classical.choose (m4_omega_ts_spec.1.2.2.2 f' hf')
    fun W => G (((b.2.2.1⁻¹ : ℝ) : ℂ) • permInv4 b.2.1⁻¹ W)
  have hg_diff : ∀ b : m4_realIdx, DifferentiableOn ℂ (g_fn b) (m4_realBall b) := by
    intro b
    let f' : (Fin 6 → ℂ) → ℂ := fun V => f ((b.2.2.1 : ℂ) • permInv4 b.2.1 V)
    have hf' : DifferentiableOn ℂ f' invariantPermutedTube4 :=
      hf.comp ((((differentiable_permInv4 b.2.1).differentiableOn).const_smul
        (b.2.2.1 : ℂ)).mono (Set.subset_univ _))
        fun V hV => m4_invariantPermutedTube4_scale_invariant b.2.2.2
          (invariantPermutedTube4_perm_invariant b.2.1 hV)
    have hG := (Classical.choose_spec (m4_omega_ts_spec.1.2.2.2 f' hf')).1
    refine hG.comp ((((differentiable_permInv4 b.2.1⁻¹).differentiableOn).const_smul
      ((b.2.2.1⁻¹ : ℝ) : ℂ)).mono (Set.subset_univ _)) fun W hW => ?_
    exact m4_realRadius_sub_omega_ts b.1 ((m4_mem_realBall_iff b W).mp hW)
  have hg_eq : ∀ b : m4_realIdx, Set.EqOn (g_fn b) f (m4_realBall b ∩ invariantPermutedTube4) := by
    intro b W hW
    let f' : (Fin 6 → ℂ) → ℂ := fun V => f ((b.2.2.1 : ℂ) • permInv4 b.2.1 V)
    have hf' : DifferentiableOn ℂ f' invariantPermutedTube4 :=
      hf.comp ((((differentiable_permInv4 b.2.1).differentiableOn).const_smul
        (b.2.2.1 : ℂ)).mono (Set.subset_univ _))
        fun V hV => m4_invariantPermutedTube4_scale_invariant b.2.2.2
          (invariantPermutedTube4_perm_invariant b.2.1 hV)
    have hG_eq := (Classical.choose_spec (m4_omega_ts_spec.1.2.2.2 f' hf')).2
    have hV_pet : ((b.2.2.1⁻¹ : ℝ) : ℂ) • permInv4 b.2.1⁻¹ W ∈ invariantPermutedTube4 :=
      m4_invariantPermutedTube4_scale_invariant (inv_pos.mpr b.2.2.2)
        (invariantPermutedTube4_perm_invariant b.2.1⁻¹ hW.2)
    change Classical.choose (m4_omega_ts_spec.1.2.2.2 f' hf')
        (((b.2.2.1⁻¹ : ℝ) : ℂ) • permInv4 b.2.1⁻¹ W) = f W
    rw [hG_eq hV_pet]
    exact congrArg f (m4_smul_permInv4_cancel b.2.2.2 b.2.1 W)
  have h_ov : ∀ b₁ b₂ : m4_realIdx, ∀ W ∈ m4_realBall b₁ ∩ m4_realBall b₂,
      g_fn b₁ W = g_fn b₂ W := by
    intro b₁ b₂ W hW
    let S : Set (Fin 6 → ℂ) := m4_realBall b₁ ∩ m4_realBall b₂
    have hS_open : IsOpen S := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hS_pre : IsPreconnected S := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hWr1 : m4_reProj W ∈ m4_realBall b₁ :=
      (m4_dist_reProj_le fun k => ((m4_realBall_center_U12 b₁).1 k).1).trans_lt
        (Metric.mem_ball.mp hW.1)
    have hWr2 : m4_reProj W ∈ m4_realBall b₂ :=
      (m4_dist_reProj_le fun k => ((m4_realBall_center_U12 b₂).1 k).1).trans_lt
        (Metric.mem_ball.mp hW.2)
    have hcl : m4_reProj W ∈ closure invariantPermutedTube4 :=
      m4_U12_mem_closure_pet (m4_realBall_reProj_U12 b₁ hW.1)
    have hD_ne : (S ∩ invariantPermutedTube4).Nonempty :=
      mem_closure_iff_nhds.mp hcl _ (hS_open.mem_nhds ⟨hWr1, hWr2⟩)
    have hsub1 : S ∩ invariantPermutedTube4 ⊆ m4_realBall b₁ ∩ invariantPermutedTube4 :=
      fun _ hV => ⟨hV.1.1, hV.2⟩
    have hsub2 : S ∩ invariantPermutedTube4 ⊆ m4_realBall b₂ ∩ invariantPermutedTube4 :=
      fun _ hV => ⟨hV.1.2, hV.2⟩
    exact holomorphicExtensionC_unique hS_open hS_pre (hS_open.inter isOpen_invariantPermutedTube4)
      hD_ne Set.inter_subset_left ((hg_diff b₁).mono Set.inter_subset_left)
      ((hg_diff b₂).mono Set.inter_subset_right)
      ((hg_eq b₁).mono hsub1) ((hg_eq b₂).mono hsub2) hW
  classical
  let G : (Fin 6 → ℂ) → ℂ := fun W =>
    if W ∈ invariantPermutedTube4 then f W
    else if h : ∃ b : m4_realIdx, W ∈ m4_realBall b then g_fn h.choose W else 0
  refine ⟨G, fun W hW => ?_, fun W hW => by dsimp [G]; rw [ite_eq_left hW]⟩
  by_cases hW_pet : W ∈ invariantPermutedTube4
  · have hG_nhd : G =ᶠ[𝓝 W] f :=
      Filter.eventually_of_mem (isOpen_invariantPermutedTube4.mem_nhds hW_pet) fun V hV => by
        dsimp [G]; rw [ite_eq_left hV]
    exact ((hf.differentiableAt
      (isOpen_invariantPermutedTube4.mem_nhds hW_pet)).congr_of_eventuallyEq
      hG_nhd).differentiableWithinAt
  · obtain ⟨b₀, hW_b0⟩ := Set.mem_iUnion.mp (hW.resolve_left hW_pet)
    have hG_nhd : G =ᶠ[𝓝 W] g_fn b₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hW_b0) fun V hV => by
        by_cases hV_pet : V ∈ invariantPermutedTube4
        · dsimp [G]; rw [ite_eq_left hV_pet]; exact (hg_eq b₀ ⟨hV, hV_pet⟩).symm
        · have hV_ex : ∃ b : m4_realIdx, V ∈ m4_realBall b := ⟨b₀, hV⟩
          dsimp [G]; rw [ite_eq_right hV_pet, dite_eq_left hV_ex]
          exact h_ov hV_ex.choose b₀ V ⟨hV_ex.choose_spec, hV⟩
    exact (((hg_diff b₀).differentiableAt (Metric.isOpen_ball.mem_nhds hW_b0)).congr_of_eventuallyEq
      hG_nhd).differentiableWithinAt

lemma m4RealSpacelikeDomain4_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m4RealSpacelikeDomain4) : permInv4 π W ∈ m4RealSpacelikeDomain4 := by
  rcases hW with hpet | hball
  · exact Or.inl (invariantPermutedTube4_perm_invariant π hpet)
  · rcases Set.mem_iUnion.mp hball with ⟨⟨p, σ, c⟩, hW_b⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨p, σ * π, c⟩, ?_⟩)
    rw [m4_realBall, Metric.mem_ball] at hW_b ⊢
    change dist (permInv4 π W) ((c.1 : ℂ) • permInv4 (σ * π) p.1) < c.1 * m4_realRadius p
    rw [permInv4_mul, ← m4_permInv4_smul, m4_dist_permInv4_eq]
    exact hW_b

lemma m4RealSpacelikeDomain4_conj_invariant {W : Fin 6 → ℂ}
    (hW : W ∈ m4RealSpacelikeDomain4) : conjInv4 W ∈ m4RealSpacelikeDomain4 := by
  rcases hW with hpet | hball
  · exact Or.inl (invariantPermutedTube4_conj_invariant hpet)
  · rcases Set.mem_iUnion.mp hball with ⟨b, hW_b⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨b, ?_⟩)
    rw [m4_realBall, Metric.mem_ball] at hW_b ⊢
    have hc_conj : conjInv4 ((b.2.2.1 : ℂ) • permInv4 b.2.1 b.1.1) =
        (b.2.2.1 : ℂ) • permInv4 b.2.1 b.1.1 :=
      m4_conjInv4_eq_self fun k => ((m4_realBall_center_U12 b).1 k).1
    conv_lhs => rhs; rw [← hc_conj]
    rw [m4_dist_conjInv4]
    exact hW_b

lemma m4RealSpacelikeDomain4_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 6 → ℂ}
    (hW : W ∈ m4RealSpacelikeDomain4) : (c : ℂ) • W ∈ m4RealSpacelikeDomain4 := by
  rcases hW with hpet | hball
  · exact Or.inl (m4_invariantPermutedTube4_scale_invariant hc hpet)
  · rcases Set.mem_iUnion.mp hball with ⟨⟨p, σ, d⟩, hW_b⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨p, σ, ⟨c * d.1, mul_pos hc d.2⟩⟩, ?_⟩)
    rw [m4_realBall, Metric.mem_ball] at hW_b ⊢
    change dist ((c : ℂ) • W) (((c * d.1 : ℝ) : ℂ) • permInv4 σ p.1) <
      (c * d.1) * m4_realRadius p
    have hctr : (((c * d.1 : ℝ) : ℂ) • permInv4 σ p.1) =
        (c : ℂ) • ((d.1 : ℂ) • permInv4 σ p.1) := by
      rw [smul_smul, Complex.ofReal_mul]
    rw [hctr, dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le,
      ← dist_eq_norm, mul_assoc]
    exact mul_lt_mul_of_pos_left hW_b hc

private lemma m4_U12_mem_m4RealSpacelikeDomain4 {W : Fin 6 → ℂ} (hW : m4_U12_R_Prop W) :
    W ∈ m4RealSpacelikeDomain4 := by
  have hne : W ≠ 0 := fun h0 => by
    have hre := (hW.1 0).2
    rw [h0] at hre
    simp at hre
  have hnorm_pos : 0 < ‖W‖ := norm_pos_iff.mpr hne
  let p : m4_P_real := ⟨((‖W‖⁻¹ : ℝ) : ℂ) • W,
    m4_U12_R_Prop_pos_smul (inv_pos.mpr hnorm_pos) hW, by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hnorm_pos).le,
        inv_mul_cancel₀ hnorm_pos.ne']⟩
  refine Or.inr (Set.mem_iUnion.mpr ⟨⟨p, 1, ⟨‖W‖, hnorm_pos⟩⟩, ?_⟩)
  have hctr : (‖W‖ : ℂ) • permInv4 1 p.1 = W := by
    ext k
    simp only [permInv4_one, Pi.smul_apply, smul_eq_mul, p]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm_pos.ne',
      Complex.ofReal_one, one_mul]
  rw [m4_realBall, hctr]
  exact Metric.mem_ball_self (mul_pos hnorm_pos (m4_realRadius_pos p))

lemma realSpacelikeInv4_subset_m4RealSpacelikeDomain4 :
    realSpacelikeInv4 ⊆ m4RealSpacelikeDomain4 := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨Wx, hWx⟩ : ∃ Wx : Fin 6 → ℂ, Wx = invariantMap4 (coeReal 4 x) := ⟨_, rfl⟩
  obtain ⟨gre, hgre⟩ : ∃ gre : ℝ, gre = (gramDet4 Wx).re := ⟨_, rfl⟩
  by_cases hdet : 0 < gre
  · have hsp : ∀ {i j : Fin 4}, i ≠ j →
        (complexMinkowskiSq (coeReal 4 x i - coeReal 4 x j)).im = 0 ∧
        (complexMinkowskiSq (coeReal 4 x i - coeReal 4 x j)).re < 0 := fun {i j} hij => by
      have hcoe : coeReal 4 x i - coeReal 4 x j = fun μ => ((x i μ - x j μ : ℝ) : ℂ) := by
        ext μ; simp [coeReal]
      have hsq : complexMinkowskiSq (coeReal 4 x i - coeReal 4 x j) =
          ((minkowskiInner (x i - x j) (x i - x j) : ℝ) : ℂ) := by
        rw [hcoe, complexMinkowskiSq_coeReal]; rfl
      rw [hsq, Complex.ofReal_im, Complex.ofReal_re]
      exact ⟨rfl, hx i j hij⟩
    have h_all : ∀ k : Fin 6, (Wx k).im = 0 ∧ (Wx k).re < 0 := fun k => by
      rw [hWx]
      match k with
      | 0 => rw [invariantMap4_apply_zero]; exact hsp (by decide)
      | 1 => rw [invariantMap4_apply_one]; exact hsp (by decide)
      | 2 => rw [invariantMap4_apply_two]; exact hsp (by decide)
      | 3 => rw [invariantMap4_apply_three]; exact hsp (by decide)
      | 4 => rw [invariantMap4_apply_four]; exact hsp (by decide)
      | 5 => rw [invariantMap4_apply_five]; exact hsp (by decide)
    have hdet_w : 0 < (gramDet4 Wx).re := by rw [← hgre]; exact hdet
    have hmem : Wx ∈ m4RealSpacelikeDomain4 := m4_U12_mem_m4RealSpacelikeDomain4 ⟨h_all, hdet_w⟩
    rwa [hWx] at hmem
  · have hdet_le : (gramDet4 (invariantMap4 (coeReal 4 x))).re ≤ 0 := by
      rw [← hWx, ← hgre]; exact not_lt.mp hdet
    have hpet := totallySpacelike4_gramDet_classification.1 x hx hdet_le
    exact Or.inl hpet.2

lemma symOppNeg4_mem_m4RealSpacelikeDomain4 {c : ℝ} (hc : 0 < c) :
    symOppNeg4 c ∈ m4RealSpacelikeDomain4 := by
  by_cases hc4 : c < 4
  · exact Or.inl (symOppNeg4_mem_invariantPermutedTube4_of_lt hc hc4)
  · exact m4_U12_mem_m4RealSpacelikeDomain4 (m4_symOppNeg4_U12 (by linarith))

lemma m4RealSpacelikeDomain4_diff_PET4_props {W : Fin 6 → ℂ}
    (hW : W ∈ m4RealSpacelikeDomain4 \ invariantPermutedTube4) :
    (∀ k : Fin 6, (W k).re < 0 ∧ |(W k).im| < (1 / 8 : ℝ) * |(W k).re|) ∧
      0 < (gramDet4 W).re := by
  rcases hW with ⟨h_mem, h_not⟩
  rcases h_mem with hpet | hball
  · exact False.elim (h_not hpet)
  · rcases Set.mem_iUnion.mp hball with ⟨b, hWb⟩
    exact m4_realBall_props b hWb

private lemma m4_forward_light_cone_add {x y : Fin 4 → ℝ}
    (hx : x ∈ forward_light_cone) (hy : y ∈ forward_light_cone) :
    (x + y) ∈ forward_light_cone := by
  have hmid : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ forward_light_cone :=
    forward_light_cone_convex hx hy (by norm_num) (by norm_num) (by norm_num)
  have heq : x + y = (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact m4_forward_light_cone_smul_pos (by norm_num : (0 : ℝ) < 2) hmid

private lemma m4_subdivFrac4_one (ε₀ : ℝ) : subdivFrac 4 ε₀ 1 = ε₀ / 2 := by
  dsimp [subdivFrac]
  norm_num
  ring

private lemma m4_subdivEmbed4_zero_pt (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ) (δ : Fin 1 → Fin 4 → ℂ) :
    subdivEmbed 4 ε₀ a δ 0 = a 0 := rfl

private lemma m4_subdivEmbed4_one_pt (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ) (δ : Fin 1 → Fin 4 → ℂ) :
    subdivEmbed 4 ε₀ a δ 1 =
      ((1 - ε₀ / 2 : ℝ) : ℂ) • a 0 + ((ε₀ / 2 : ℝ) : ℂ) • a 1 + δ 0 := by
  change ((1 - subdivFrac 4 ε₀ 1 : ℝ) : ℂ) • a 0 +
      ((subdivFrac 4 ε₀ 1 : ℝ) : ℂ) • a 1 + δ 0 = _
  rw [m4_subdivFrac4_one]

private lemma m4_subdivEmbed4_two_pt (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ) (δ : Fin 1 → Fin 4 → ℂ) :
    subdivEmbed 4 ε₀ a δ 2 = a 1 := rfl

private lemma m4_subdivEmbed4_three_pt (ε₀ : ℝ) (a : Fin 3 → Fin 4 → ℂ) (δ : Fin 1 → Fin 4 → ℂ) :
    subdivEmbed 4 ε₀ a δ 3 = a 2 := rfl

private lemma m4_subdivEmbed4_lorentz_smul (ε₀ : ℝ) (Λ : SpecialSpecialComplexLorentzGroup)
    (a : Fin 3 → Fin 4 → ℂ) (δ : Fin 1 → Fin 4 → ℂ) :
    Λ • subdivEmbed 4 ε₀ a δ = subdivEmbed 4 ε₀ (Λ • a) (Λ • δ) := by
  ext i μ
  rcases m4_fin4_cases i with rfl | rfl | rfl | rfl
  · change (Λ • subdivEmbed 4 ε₀ a δ 0) μ = subdivEmbed 4 ε₀ (Λ • a) (Λ • δ) 0 μ
    rw [m4_subdivEmbed4_zero_pt, m4_subdivEmbed4_zero_pt]; rfl
  · change (Λ • subdivEmbed 4 ε₀ a δ 1) μ = subdivEmbed 4 ε₀ (Λ • a) (Λ • δ) 1 μ
    rw [m4_subdivEmbed4_one_pt, m4_subdivEmbed4_one_pt]
    change (Λ.val.val *ᵥ (((1 - ε₀ / 2 : ℝ) : ℂ) • a 0 + ((ε₀ / 2 : ℝ) : ℂ) • a 1 + δ 0)) μ =
      (((1 - ε₀ / 2 : ℝ) : ℂ) • (Λ.val.val *ᵥ a 0) +
        ((ε₀ / 2 : ℝ) : ℂ) • (Λ.val.val *ᵥ a 1) + Λ.val.val *ᵥ δ 0) μ
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply]
  · change (Λ • subdivEmbed 4 ε₀ a δ 2) μ = subdivEmbed 4 ε₀ (Λ • a) (Λ • δ) 2 μ
    rw [m4_subdivEmbed4_two_pt, m4_subdivEmbed4_two_pt]; rfl
  · change (Λ • subdivEmbed 4 ε₀ a δ 3) μ = subdivEmbed 4 ε₀ (Λ • a) (Λ • δ) 3 μ
    rw [m4_subdivEmbed4_three_pt, m4_subdivEmbed4_three_pt]; rfl

private lemma m4_subdiv4_branch0 {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1)
    {b : Fin 3 → Fin 4 → ℂ} (hb : (b ∘ permMidThree 0) ∈ extended_tube_n 3) :
    subdivEmbed 4 ε₀ b 0 ∈ permutedExtendedTube 4 := by
  rcases Set.mem_iUnion.mp hb with ⟨Λ, w, hw, h_eq⟩
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let z : Fin 4 → Fin 4 → ℂ := subdivEmbed 4 ε₀ b 0
  let u : Fin 4 → Fin 4 → ℂ := Λ⁻¹ • (z ∘ σ)
  have hb0 : b 0 = Λ • w 1 := (congrFun h_eq 1).symm
  have hb1 : b 1 = Λ • w 0 := (congrFun h_eq 0).symm
  have hb2 : b 2 = Λ • w 2 := (congrFun h_eq 2).symm
  have hu0 : u 0 = w 0 := by
    change Λ⁻¹ • z 2 = w 0
    dsimp [z]
    rw [m4_subdivEmbed4_two_pt, hb1]
    exact inv_smul_smul Λ (w 0)
  have hu1 : u 1 = ((1 - ε₀ / 2 : ℝ) : ℂ) • w 1 + ((ε₀ / 2 : ℝ) : ℂ) • w 0 := by
    have hl1 : Λ⁻¹ • (Λ • w 1) = w 1 := inv_smul_smul Λ (w 1)
    have hl0 : Λ⁻¹ • (Λ • w 0) = w 0 := inv_smul_smul Λ (w 0)
    change Λ⁻¹.val.val *ᵥ subdivEmbed 4 ε₀ b 0 1 = _
    rw [m4_subdivEmbed4_one_pt, hb0, hb1, Pi.zero_apply, add_zero]
    ext μ
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    change (((1 - ε₀ / 2 : ℝ) : ℂ) • (Λ⁻¹ • (Λ • w 1)) +
        ((ε₀ / 2 : ℝ) : ℂ) • (Λ⁻¹ • (Λ • w 0))) μ = _
    rw [hl1, hl0]
  have hu2 : u 2 = w 1 := by
    change Λ⁻¹ • z 0 = w 1
    dsimp [z]
    rw [m4_subdivEmbed4_zero_pt, hb0]
    exact inv_smul_smul Λ (w 1)
  have hu3 : u 3 = w 2 := by
    change Λ⁻¹ • z 3 = w 2
    dsimp [z]
    rw [m4_subdivEmbed4_three_pt, hb2]
    exact inv_smul_smul Λ (w 2)
  have h1t : 0 < 1 - ε₀ / 2 := by linarith
  have ht : 0 < ε₀ / 2 := by linarith
  have hw01 : (fun k => -((w 0 - w 1) k).im) ∈ forward_light_cone := hw 0 (by decide)
  have hw12 : (fun k => -((w 1 - w 2) k).im) ∈ forward_light_cone := hw 1 (by decide)
  have hu_fwd : u ∈ forward_tube_n 4 := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · have him : (fun k => -((u 0 - u 1) k).im) =
          (1 - ε₀ / 2) • (fun k => -((w 0 - w 1) k).im) := by
        ext k
        rw [hu0, hu1]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero]
        ring
      change (fun k => -((u 0 - u 1) k).im) ∈ forward_light_cone
      rw [him]
      exact m4_forward_light_cone_smul_pos h1t hw01
    · have him : (fun k => -((u 1 - u 2) k).im) =
          (ε₀ / 2) • (fun k => -((w 0 - w 1) k).im) := by
        ext k
        rw [hu1, hu2]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero]
        ring
      change (fun k => -((u 1 - u 2) k).im) ∈ forward_light_cone
      rw [him]
      exact m4_forward_light_cone_smul_pos ht hw01
    · have heq : u 2 - u 3 = w 1 - w 2 := by rw [hu2, hu3]
      change (fun k => -((u 2 - u 3) k).im) ∈ forward_light_cone
      rw [heq]
      exact hw12
  refine Set.mem_iUnion.mpr ⟨σ, Set.mem_iUnion.mpr ⟨Λ, u, hu_fwd, ?_⟩⟩
  ext i μ
  change (Λ • (Λ⁻¹ • (z ∘ σ))) i μ = (z ∘ σ) i μ
  exact congrFun (smul_inv_smul Λ ((z ∘ σ) i)) μ

private lemma m4_subdiv4_branch2 {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {b : Fin 3 → Fin 4 → ℂ} {Λ : SpecialSpecialComplexLorentzGroup} {w : Fin 3 → Fin 4 → ℂ}
    (hb_eq : Λ • w = b ∘ permMidThree 2)
    (hw01 : (fun k => -((w 0 - w 1) k).im) ∈ forward_light_cone)
    (hw12 : (fun k => -((w 1 - w 2) k).im) ∈ forward_light_cone)
    (hmid : (fun k => -((w 0 - w 1) k).im) -
      (ε₀ / 2) • ((fun k => -((w 0 - w 1) k).im) + (fun k => -((w 1 - w 2) k).im)) ∈
        forward_light_cone) :
    subdivEmbed 4 ε₀ b 0 ∈ permutedExtendedTube 4 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let z : Fin 4 → Fin 4 → ℂ := subdivEmbed 4 ε₀ b 0
  let u : Fin 4 → Fin 4 → ℂ := Λ⁻¹ • (z ∘ σ)
  have hb0 : b 0 = Λ • w 0 := (congrFun hb_eq 0).symm
  have hb1 : b 1 = Λ • w 2 := (congrFun hb_eq 2).symm
  have hb2 : b 2 = Λ • w 1 := (congrFun hb_eq 1).symm
  have hu0 : u 0 = w 0 := by
    change Λ⁻¹ • z 0 = w 0
    dsimp [z]
    rw [m4_subdivEmbed4_zero_pt, hb0]
    exact inv_smul_smul Λ (w 0)
  have hu1 : u 1 = ((1 - ε₀ / 2 : ℝ) : ℂ) • w 0 + ((ε₀ / 2 : ℝ) : ℂ) • w 2 := by
    have hl0 : Λ⁻¹ • (Λ • w 0) = w 0 := inv_smul_smul Λ (w 0)
    have hl2 : Λ⁻¹ • (Λ • w 2) = w 2 := inv_smul_smul Λ (w 2)
    change Λ⁻¹.val.val *ᵥ subdivEmbed 4 ε₀ b 0 1 = _
    rw [m4_subdivEmbed4_one_pt, hb0, hb1, Pi.zero_apply, add_zero]
    ext μ
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
    change (((1 - ε₀ / 2 : ℝ) : ℂ) • (Λ⁻¹ • (Λ • w 0)) +
        ((ε₀ / 2 : ℝ) : ℂ) • (Λ⁻¹ • (Λ • w 2))) μ = _
    rw [hl0, hl2]
  have hu2 : u 2 = w 1 := by
    change Λ⁻¹ • z 3 = w 1
    dsimp [z]
    rw [m4_subdivEmbed4_three_pt, hb2]
    exact inv_smul_smul Λ (w 1)
  have hu3 : u 3 = w 2 := by
    change Λ⁻¹ • z 2 = w 2
    dsimp [z]
    rw [m4_subdivEmbed4_two_pt, hb1]
    exact inv_smul_smul Λ (w 2)
  have hu_fwd : u ∈ forward_tube_n 4 := by
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · have him : (fun k => -((u 0 - u 1) k).im) =
          (ε₀ / 2) • ((fun k => -((w 0 - w 1) k).im) + (fun k => -((w 1 - w 2) k).im)) := by
        ext k
        rw [hu0, hu1]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero]
        ring
      change (fun k => -((u 0 - u 1) k).im) ∈ forward_light_cone
      rw [him]
      have ht : 0 < ε₀ / 2 := half_pos hε₀
      exact m4_forward_light_cone_smul_pos ht (m4_forward_light_cone_add hw01 hw12)
    · have him : (fun k => -((u 1 - u 2) k).im) =
          (fun k => -((w 0 - w 1) k).im) -
            (ε₀ / 2) • ((fun k => -((w 0 - w 1) k).im) + (fun k => -((w 1 - w 2) k).im)) := by
        ext k
        rw [hu1, hu2]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, add_zero]
        ring
      change (fun k => -((u 1 - u 2) k).im) ∈ forward_light_cone
      rw [him]
      exact hmid
    · have heq : u 2 - u 3 = w 1 - w 2 := by rw [hu2, hu3]
      change (fun k => -((u 2 - u 3) k).im) ∈ forward_light_cone
      rw [heq]
      exact hw12
  refine Set.mem_iUnion.mpr ⟨σ, Set.mem_iUnion.mpr ⟨Λ, u, hu_fwd, ?_⟩⟩
  ext i μ
  change (Λ • (Λ⁻¹ • (z ∘ σ))) i μ = (z ∘ σ) i μ
  exact congrFun (smul_inv_smul Λ ((z ∘ σ) i)) μ

private lemma m4_exists_ball_eps_subdiv4 {b₀ : Fin 3 → Fin 4 → ℂ}
    (hb₀ : b₀ ∈ permutedExtendedTube 3) :
    ∃ r > 0, ∃ δ > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < δ → ∀ b ∈ Metric.ball b₀ r,
      subdivEmbed 4 ε₀ b 0 ∈ permutedExtendedTube 4 := by
  rw [mem_permutedExtendedTube_three_iff] at hb₀
  rcases hb₀ with h0 | h1 | h2
  · have h_open : IsOpen {b : Fin 3 → Fin 4 → ℂ | (b ∘ permMidThree 0) ∈ extended_tube_n 3} :=
      (extended_tube_is_open 3).preimage
        (continuous_pi fun i => continuous_apply (permMidThree 0 i))
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp h_open b₀ h0
    exact ⟨r, hr, 1, zero_lt_one, fun ε₀ hε₀ hε₁ b hb =>
      m4_subdiv4_branch0 hε₀ hε₁ (hr_sub hb)⟩
  · have h_open : IsOpen (extended_tube_n 3) := extended_tube_is_open 3
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp h_open b₀ h1
    exact ⟨r, hr, 1, zero_lt_one, fun ε₀ hε₀ hε₁ b hb =>
      extended_tube_subset_permutedExtendedTube 4
        (subdivEmbed_zero_mem_extended_tube (by decide : 3 ≤ 4) hε₀ hε₁ (hr_sub hb))⟩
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
      have hi : b₀ (permMidThree 2 i) = Λ • w₀ i := (congrFun h_eq i).symm
      rw [hi]
      exact congrFun (inv_smul_smul Λ (w₀ i)) k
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
      {b | (fun k => -((wb b 0 - wb b 1) k).im) ∈ forward_light_cone}
    let S12 : Set (Fin 3 → Fin 4 → ℂ) :=
      {b | (fun k => -((wb b 1 - wb b 2) k).im) ∈ forward_light_cone}
    have hfl_open : IsOpen forward_light_cone :=
      ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage
        (continuous_apply 0 : Continuous fun v : Fin 4 → ℝ => v 0)).inter
        ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage continuous_minkowskiInner_diag)
    have hS01_open : IsOpen S01 := by
      refine hfl_open.preimage (continuous_pi fun k => ?_)
      exact (Complex.continuous_im.comp
        (((continuous_apply k).comp ((continuous_apply 0).comp hwb_cont)).sub
          ((continuous_apply k).comp ((continuous_apply 1).comp hwb_cont)))).neg
    have hS12_open : IsOpen S12 := by
      refine hfl_open.preimage (continuous_pi fun k => ?_)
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
      hfl_open.preimage hg_mid_cont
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
        (ε₀ / 2) • ((fun k => -((wb b 0 - wb b 1) k).im) +
          (fun k => -((wb b 1 - wb b 2) k).im)) ∈ forward_light_cone := by
      have hf_nn : 0 ≤ ε₀ / 2 := (half_pos hε₀).le
      have hf_lt : ε₀ / 2 < δ := lt_trans (by linarith) hε_lt
      let θ : ℝ := (ε₀ / 2) / δ
      have hθ_nn : 0 ≤ θ := div_nonneg hf_nn hδ_pos.le
      have hθ_le : θ ≤ 1 := (div_le_one hδ_pos).mpr hf_lt.le
      have h_comb :
          (fun k => -((wb b 0 - wb b 1) k).im) -
            (ε₀ / 2) • ((fun k => -((wb b 0 - wb b 1) k).im) +
              (fun k => -((wb b 1 - wb b 2) k).im)) =
          (1 - θ) • (fun k => -((wb b 0 - wb b 1) k).im) +
            θ • ((fun k => -((wb b 0 - wb b 1) k).im) -
              δ • ((fun k => -((wb b 0 - wb b 1) k).im) +
                (fun k => -((wb b 1 - wb b 2) k).im))) := by
        ext k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hθδ : θ * δ = ε₀ / 2 := div_mul_cancel₀ _ hδ_pos.ne'
        calc -((wb b 0 - wb b 1) k).im -
              (ε₀ / 2) * (-((wb b 0 - wb b 1) k).im + -((wb b 1 - wb b 2) k).im)
            = -((wb b 0 - wb b 1) k).im -
                (θ * δ) * (-((wb b 0 - wb b 1) k).im + -((wb b 1 - wb b 2) k).im) := by rw [hθδ]
          _ = (1 - θ) * -((wb b 0 - wb b 1) k).im +
                θ * (-((wb b 0 - wb b 1) k).im -
                  δ * (-((wb b 0 - wb b 1) k).im + -((wb b 1 - wb b 2) k).im)) := by ring
      rw [h_comb]
      exact forward_light_cone_convex hc01_b h_mid_δ (sub_nonneg.mpr hθ_le) hθ_nn (by ring)
    have hb_eq : Λ • wb b = b ∘ permMidThree 2 := by
      ext i k
      exact congrFun (smul_inv_smul Λ (b (permMidThree 2 i))) k
    exact m4_subdiv4_branch2 hε₀ hb_eq hc01_b hc12_b h_mid_eps

private lemma m4_exists_ball_compact_preimage {M E : Type*}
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

private lemma m4_continuous_subdivEmbed4 (ε₀ : ℝ) :
    Continuous (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ) =>
      subdivEmbed 4 ε₀ p.1 p.2) :=
  (subdivHomeo 4 (by decide : 3 ≤ 4) ε₀).continuous

private def m4_L_zStar : (Fin 4 → Fin 4 → ℂ) →L[ℂ] ℂ :=
  ((5 - 3 * Complex.I : ℂ)⁻¹) •
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fin 4 → ℂ) 0) -
     (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fin 4 → ℂ) 3))

private lemma m4_L_zStar_apply (z : Fin 4 → Fin 4 → ℂ) :
    m4_L_zStar z = (z 0 1 - z 3 1) / (5 - 3 * Complex.I) := by
  dsimp [m4_L_zStar]
  rw [div_eq_inv_mul]
  rfl

private lemma m4_L_zStar_spine (ε₀ s : ℝ) (δ : Fin 1 → Fin 4 → ℂ) :
    m4_L_zStar (subdivEmbed 4 ε₀ (particleMixMap s zStar3) δ) = 1 := by
  rw [m4_L_zStar_apply, m4_subdivEmbed4_zero_pt, m4_subdivEmbed4_three_pt]
  have h0 : particleMixMap s zStar3 0 1 = 5 - 3 * Complex.I := by
    simp [particleMixMap, zStar3, xEq3]
  have h2 : particleMixMap s zStar3 2 1 = 0 := by
    simp [particleMixMap, zStar3, xEq3]
  rw [h0, h2, sub_zero]
  have hne : (5 - 3 * Complex.I : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  exact div_self hne

private def m4_gammaCone (ε₀ : ℝ) (z : Fin 4 → Fin 4 → ℂ) (u : ℂ) : Fin 4 → Fin 4 → ℂ :=
  z + (m4_L_zStar z * u) • subdivEmbed 4 ε₀ vHartogs3 0

private lemma m4_contDiff_gammaCone (ε₀ : ℝ) :
    ContDiff ℂ 1 (Function.uncurry (m4_gammaCone ε₀)) := by
  have h_un : Function.uncurry (m4_gammaCone ε₀) =
      fun p : (Fin 4 → Fin 4 → ℂ) × ℂ =>
        p.1 + (m4_L_zStar p.1 * p.2) • subdivEmbed 4 ε₀ vHartogs3 0 := rfl
  rw [h_un]
  refine contDiff_fst.add ?_
  have hL : ContDiff ℂ 1 (fun p : (Fin 4 → Fin 4 → ℂ) × ℂ => m4_L_zStar p.1) :=
    (m4_L_zStar.comp (ContinuousLinearMap.fst ℂ (Fin 4 → Fin 4 → ℂ) ℂ)).contDiff
  exact (hL.mul contDiff_snd).smul contDiff_const

private lemma m4_gammaCone_zero (ε₀ : ℝ) (z : Fin 4 → Fin 4 → ℂ) :
    m4_gammaCone ε₀ z 0 = z := by
  ext i μ
  simp [m4_gammaCone]

private lemma m4_gammaCone_smul (ε₀ : ℝ) (c : ℂ) (z : Fin 4 → Fin 4 → ℂ) (u : ℂ) :
    m4_gammaCone ε₀ (c • z) u = c • m4_gammaCone ε₀ z u := by
  ext i μ
  simp only [m4_gammaCone, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m4_L_zStar.map_smul]
  ring

private lemma m4_gammaCone_spine (ε₀ s : ℝ) (u : ℂ) :
    m4_gammaCone ε₀ (subdivEmbed 4 ε₀ (particleMixMap s zStar3) 0) u =
      hartogsDiscMapN 4 ε₀ (subdivEmbed 4 ε₀ (particleMixMap s zStar3) 0) u := by
  dsimp [m4_gammaCone, hartogsDiscMapN]
  rw [m4_L_zStar_spine, one_mul]

private lemma m4_exists_eps_hartogs4 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      (∃ r_sph > 0, ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ b ∈ Metric.ball zStar3 r_sph,
        ∀ δ ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℂ) r_sph,
        ∀ u ∈ Metric.sphere (0 : ℂ) 1,
          m4_gammaCone ε₀ (subdivEmbed 4 ε₀ (particleMixMap s b) δ) u ∈
            permutedExtendedTube 4) ∧
      (∃ r_cb > 0, ∀ b ∈ Metric.ball zStar3 r_cb,
        ∀ δ ∈ Metric.ball (0 : Fin 1 → Fin 4 → ℂ) r_cb,
        ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
          m4_gammaCone ε₀ (subdivEmbed 4 ε₀ (particleMixMap (1 / 2) b) δ) u ∈
            extended_tube_n 4) := by
  classical
  let K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Metric.sphere (0 : ℂ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
  let F₃ : (ℝ × ℂ) → (Fin 3 → Fin 4 → ℂ) :=
    fun su => hartogsDiscMap3 (particleMixMap su.1 zStar3) su.2
  have hF₃_cont : Continuous F₃ := by
    have h_mix : Continuous (fun su : ℝ × ℂ => particleMixMap su.1 zStar3) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        continuous_uncurry_particleMixMap.comp
          (continuous_fst.prodMk (continuous_const (y := zStar3)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      contDiff_uncurry_hartogsDiscMap3.continuous.comp (h_mix.prodMk continuous_snd)
  have hF₃_mem : ∀ su ∈ K, F₃ su ∈ permutedExtendedTube 3 := fun su hsu =>
    hartogsDiscMap3_center_sphere_mem_permutedExtendedTube hsu.1.1 hsu.1.2 hsu.2
  have h_loc : ∀ su ∈ K, ∃ r > 0, ∃ δ > 0, ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < δ →
      ∀ b ∈ Metric.ball (F₃ su) r, subdivEmbed 4 ε₀ b 0 ∈ permutedExtendedTube 4 :=
    fun su hsu => m4_exists_ball_eps_subdiv4 (hF₃_mem su hsu)
  let rad : (ℝ × ℂ) → ℝ := fun su => if h : su ∈ K then Classical.choose (h_loc su h) else 1
  let eps : (ℝ × ℂ) → ℝ := fun su =>
    if h : su ∈ K then Classical.choose (Classical.choose_spec (h_loc su h)).2 else 1
  have hrad_pos : ∀ su ∈ K, 0 < rad su := fun su hsu => by
    dsimp [rad]; rw [dite_eq_left hsu]; exact (Classical.choose_spec (h_loc su hsu)).1
  have heps_pos : ∀ su ∈ K, 0 < eps su := fun su hsu => by
    dsimp [eps]
    rw [dite_eq_left hsu]
    exact (Classical.choose_spec (Classical.choose_spec (h_loc su hsu)).2).1
  have h_open_cov : ∀ su ∈ K, F₃ ⁻¹' Metric.ball (F₃ su) (rad su) ∈ nhds su := fun su hsu =>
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
  have hε₀_le : ε₀ ≤ 1 / 2 := min_le_left _ _
  have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt hε₀_le (by norm_num)
  have h_center_sph : ∀ su ∈ K,
      m4_gammaCone ε₀ (subdivEmbed 4 ε₀ (particleMixMap su.1 zStar3) 0) su.2 ∈
        permutedExtendedTube 4 := by
    intro su hsu
    rw [m4_gammaCone_spine, hartogsDiscMapN_subdivEmbed]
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
  let G₁ : (ℝ × ℂ) × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) →
      (Fin 4 → Fin 4 → ℂ) :=
    fun p => m4_gammaCone ε₀ (subdivEmbed 4 ε₀ (particleMixMap p.1.1 p.2.1) p.2.2) p.1.2
  have hG₁_cont : Continuous G₁ := by
    have h_mix : Continuous (fun p : (ℝ × ℂ) × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) =>
        particleMixMap p.1.1 p.2.1) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        continuous_uncurry_particleMixMap.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_fst.comp continuous_snd))
    have h_emb : Continuous (fun p : (ℝ × ℂ) × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) =>
        subdivEmbed 4 ε₀ (particleMixMap p.1.1 p.2.1) p.2.2) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (m4_continuous_subdivEmbed4 ε₀).comp (h_mix.prodMk (continuous_snd.comp continuous_snd))
    simpa only [G₁, Function.comp_def, Function.uncurry_apply_pair] using
      (m4_contDiff_gammaCone ε₀).continuous.comp
        (h_emb.prodMk (continuous_snd.comp continuous_fst))
  have hK_ne : K.Nonempty := ⟨(0, 1), ⟨⟨le_rfl, by norm_num⟩, by simp⟩⟩
  obtain ⟨r_sph, hr_sph, hr_sph_sub⟩ := m4_exists_ball_compact_preimage hK_comp hK_ne
    ((isOpen_permutedExtendedTube 4).preimage hG₁_cont)
    (x₀ := (zStar3, (0 : Fin 1 → Fin 4 → ℂ)))
    (fun su hsu => h_center_sph su hsu)
  let G₂ : ℂ × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) → (Fin 4 → Fin 4 → ℂ) :=
    fun p => m4_gammaCone ε₀ (subdivEmbed 4 ε₀ (particleMixMap (1 / 2) p.2.1) p.2.2) p.1
  have hG₂_cont : Continuous G₂ := by
    have h_mix : Continuous (fun p : ℂ × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) =>
        particleMixMap (1 / 2) p.2.1) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        continuous_uncurry_particleMixMap.comp
          ((continuous_const (y := (1 / 2 : ℝ))).prodMk (continuous_fst.comp continuous_snd))
    have h_emb : Continuous (fun p : ℂ × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) =>
        subdivEmbed 4 ε₀ (particleMixMap (1 / 2) p.2.1) p.2.2) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        (m4_continuous_subdivEmbed4 ε₀).comp (h_mix.prodMk (continuous_snd.comp continuous_snd))
    simpa only [G₂, Function.comp_def, Function.uncurry_apply_pair] using
      (m4_contDiff_gammaCone ε₀).continuous.comp (h_emb.prodMk continuous_fst)
  obtain ⟨r_cb, hr_cb, hr_cb_sub⟩ :=
    m4_exists_ball_compact_preimage (isCompact_closedBall (0 : ℂ) 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    ((extended_tube_is_open 4).preimage hG₂_cont)
    (x₀ := (zStar3, (0 : Fin 1 → Fin 4 → ℂ)))
    (fun u hu => by
      change m4_gammaCone ε₀ (subdivEmbed 4 ε₀ (particleMixMap (1 / 2) zStar3) 0) u ∈
        extended_tube_n 4
      rw [m4_gammaCone_spine, hartogsDiscMapN_subdivEmbed]
      exact subdivEmbed_zero_mem_extended_tube (by decide : 3 ≤ 4) hε₀_pos hε₀_lt1
        (hartogsDiscMap3_center_half_closedBall_mem_extendedTube hu))
  refine ⟨ε₀, hε₀_pos, hε₀_le, ⟨r_sph, hr_sph, fun s hs b hb δ hδ u hu => ?_⟩,
    ⟨r_cb, hr_cb, fun b hb δ hδ u hu => ?_⟩⟩
  · have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin 1 → Fin 4 → ℂ)) r_sph := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hb hδ
    exact hr_sph_sub (s, u) ⟨hs, hu⟩ (b, δ) h_pair
  · have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin 1 → Fin 4 → ℂ)) r_cb := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hb hδ
    exact hr_cb_sub u hu (b, δ) h_pair

private lemma m4_kwObstructedSet3_rev {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ kwObstructedSet3 1) :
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
      complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2) := mul_comm _ _
  rw [hS, hP]
  exact ⟨hI₂, hI₁, hSim, hPim, hQ⟩

private lemma m4_collinear_inter_kwObstructed_fst {u v : Fin 4 → ℂ} {t : ℝ} (ht0 : 0 < t)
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
  have h12_diff : z 1 - z 2 = u - v := by ext k; simp [z]
  have h02_diff : z 0 - z 2 = ((1 - t : ℝ) : ℂ) • (u - v) := by
    ext k
    simp only [z, m, Matrix.cons_val_zero, Matrix.cons_val, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hW₁ : complexMinkowskiSq (z 0 - z 1) = ((t ^ 2 : ℝ) : ℂ) * W := by
    rw [h01_diff, complexMinkowskiSq_neg, complexMinkowskiSq_smul, ← Complex.ofReal_pow]
  have hW₂ : complexMinkowskiSq (z 1 - z 2) = W := by rw [h12_diff]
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
    push_cast; ring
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

private lemma m4_collinear_inter_kwObstructed {u v : Fin 4 → ℂ} {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hre : (complexMinkowskiSq (u - v)).re < 0)
    (him : 0 < (complexMinkowskiSq (u - v)).im) :
    let m : Fin 4 → ℂ := ((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v
    ![m, u, v] ∈ kwObstructedSet3 1 ∧ ![u, v, m] ∈ kwObstructedSet3 1 := by
  refine ⟨m4_collinear_inter_kwObstructed_fst ht0 hre him, ?_⟩
  have hvu : v - u = -(u - v) := by abel
  have hre' : (complexMinkowskiSq (v - u)).re < 0 := by rw [hvu, complexMinkowskiSq_neg]; exact hre
  have him' : 0 < (complexMinkowskiSq (v - u)).im := by rw [hvu, complexMinkowskiSq_neg]; exact him
  have hf := m4_collinear_inter_kwObstructed_fst (u := v) (v := u) (t := 1 - t)
    (sub_pos.mpr ht1) hre' him'
  have hrev := m4_kwObstructedSet3_rev hf
  have h_eq : (![((1 - (1 - t) : ℝ) : ℂ) • v + ((1 - t : ℝ) : ℂ) • u, v, u] ∘ Fin.rev) =
      ![u, v, ((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v] := by
    ext k μ
    rcases m4_fin3_cases k with rfl | rfl | rfl
    · rfl
    · rfl
    · change (((1 - (1 - t) : ℝ) : ℂ) • v + ((1 - t : ℝ) : ℂ) • u) μ =
          (((1 - t : ℝ) : ℂ) • u + ((t : ℝ) : ℂ) • v) μ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
  rwa [h_eq] at hrev

private def m4_subdiv4ObstructedSet : Set (Fin 4 → Fin 4 → ℂ) :=
  {z | ![z 2, z 0, z 3] ∈ kwObstructedSet3 1 ∧
       ![z 0, z 3, z 2] ∈ kwObstructedSet3 1 ∧
       ![z 1, z 0, z 2] ∈ kwObstructedSet3 1 ∧
       ![z 0, z 2, z 1] ∈ kwObstructedSet3 1}

private lemma m4_isOpen_subdiv4ObstructedSet : IsOpen m4_subdiv4ObstructedSet := by
  have h_trip : ∀ i j k : Fin 4, Continuous (fun z : Fin 4 → Fin 4 → ℂ => ![z i, z j, z k]) := by
    intro i j k
    refine continuous_pi fun r => ?_
    rcases m4_fin3_cases r with rfl | rfl | rfl
    · exact continuous_apply i
    · exact continuous_apply j
    · exact continuous_apply k
  exact ((isOpen_kwObstructedSet3 1).preimage (h_trip 2 0 3)).inter
    (((isOpen_kwObstructedSet3 1).preimage (h_trip 0 3 2)).inter
      (((isOpen_kwObstructedSet3 1).preimage (h_trip 1 0 2)).inter
        ((isOpen_kwObstructedSet3 1).preimage (h_trip 0 2 1))))

private lemma m4_kwObstructedSet3_pos_smul {c : ℝ} (hc : 0 < c) {z : Fin 3 → Fin 4 → ℂ}
    (hz : z ∈ kwObstructedSet3 1) : ((c : ℂ) • z) ∈ kwObstructedSet3 1 := by
  dsimp [kwObstructedSet3] at hz ⊢
  have hsq : ∀ i j : Fin 3,
      complexMinkowskiSq (c • z i - c • z j) =
        ((c ^ 2 : ℝ) : ℂ) * complexMinkowskiSq (z i - z j) := fun i j => by
    have hdiff : c • z i - c • z j = (c : ℂ) • (z i - z j) := by
      ext μ
      simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [hdiff, complexMinkowskiSq_smul, ← Complex.ofReal_pow]
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rw [hsq 0 1, hsq 1 2, hsq 0 2]
  rcases hz with ⟨hI₁, hI₂, hSim, hPim, hQ⟩
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero] at hPim hQ ⊢
  refine ⟨mul_pos hc2 hI₁, mul_pos hc2 hI₂, ?_, ?_, ?_⟩
  · have h3_eq : c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).im +
        c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).im -
        c ^ 2 * (complexMinkowskiSq (z 0 - z 2)).im =
        c ^ 2 * ((complexMinkowskiSq (z 0 - z 1)).im +
          (complexMinkowskiSq (z 1 - z 2)).im -
          (complexMinkowskiSq (z 0 - z 2)).im) := by ring
    rw [h3_eq]
    exact mul_pos hc2 hSim
  · have h4_eq : c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).re *
          (c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).im) +
        c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).im *
          (c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).re) =
        c ^ 4 * (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im := by
      simp only [Complex.mul_im]
      ring
    rw [h4_eq]
    exact mul_neg_of_pos_of_neg (pow_pos hc 4) hPim
  · have hQ_eq :
        (c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).re *
            (c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).im) +
          c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).im *
            (c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).re)) ^ 2 -
          (c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).re +
            c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).re -
            c ^ 2 * (complexMinkowskiSq (z 0 - z 2)).re) *
            (c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).im +
              c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).im -
              c ^ 2 * (complexMinkowskiSq (z 0 - z 2)).im) *
            (c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).re *
              (c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).im) +
            c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).im *
              (c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).re)) +
          (c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).re *
              (c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).re) -
            c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).im *
              (c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).im)) *
            (c ^ 2 * (complexMinkowskiSq (z 0 - z 1)).im +
              c ^ 2 * (complexMinkowskiSq (z 1 - z 2)).im -
              c ^ 2 * (complexMinkowskiSq (z 0 - z 2)).im) ^ 2 =
        c ^ 8 * ((complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im ^ 2 -
          ((complexMinkowskiSq (z 0 - z 1)).re + (complexMinkowskiSq (z 1 - z 2)).re -
            (complexMinkowskiSq (z 0 - z 2)).re) *
            ((complexMinkowskiSq (z 0 - z 1)).im + (complexMinkowskiSq (z 1 - z 2)).im -
              (complexMinkowskiSq (z 0 - z 2)).im) *
            (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).im +
          (complexMinkowskiSq (z 0 - z 1) * complexMinkowskiSq (z 1 - z 2)).re *
            ((complexMinkowskiSq (z 0 - z 1)).im + (complexMinkowskiSq (z 1 - z 2)).im -
              (complexMinkowskiSq (z 0 - z 2)).im) ^ 2) := by
      simp only [Complex.mul_re, Complex.mul_im]
      ring
    rw [hQ_eq]
    exact mul_neg_of_pos_of_neg (pow_pos hc 8) hQ

private lemma m4_subdiv4ObstructedSet_pos_smul {c : ℝ} (hc : 0 < c) {z : Fin 4 → Fin 4 → ℂ}
    (hz : z ∈ m4_subdiv4ObstructedSet) : ((c : ℂ) • z) ∈ m4_subdiv4ObstructedSet := by
  have htrip : ∀ i j k : Fin 4,
      ![c • z i, c • z j, c • z k] = (c : ℂ) • ![z i, z j, z k] := by
    intro i j k; ext r μ; rcases m4_fin3_cases r with rfl | rfl | rfl <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [m4_subdiv4ObstructedSet] at hz ⊢
    rw [htrip]; exact m4_kwObstructedSet3_pos_smul hc hz.1
  · dsimp [m4_subdiv4ObstructedSet] at hz ⊢
    rw [htrip]; exact m4_kwObstructedSet3_pos_smul hc hz.2.1
  · dsimp [m4_subdiv4ObstructedSet] at hz ⊢
    rw [htrip]; exact m4_kwObstructedSet3_pos_smul hc hz.2.2.1
  · dsimp [m4_subdiv4ObstructedSet] at hz ⊢
    rw [htrip]; exact m4_kwObstructedSet3_pos_smul hc hz.2.2.2

private lemma m4_subdiv4_spine_obs {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    subdivEmbed 4 ε₀ (particleMixMap s zStar3) 0 ∈ m4_subdiv4ObstructedSet := by
  let a : Fin 3 → Fin 4 → ℂ := particleMixMap s zStar3
  let z : Fin 4 → Fin 4 → ℂ := subdivEmbed 4 ε₀ a 0
  have ha_obs := particleMixMap_zStar3_mem_kwObstructed_branch02 hs
  have hz_anchor0 : ![z 2, z 0, z 3] = a ∘ permMidThree 0 := by
    ext r μ
    rcases m4_fin3_cases r with rfl | rfl | rfl
    · change subdivEmbed 4 ε₀ a 0 2 μ = a 1 μ; rw [m4_subdivEmbed4_two_pt]
    · change subdivEmbed 4 ε₀ a 0 0 μ = a 0 μ; rw [m4_subdivEmbed4_zero_pt]
    · change subdivEmbed 4 ε₀ a 0 3 μ = a 2 μ; rw [m4_subdivEmbed4_three_pt]
  have hz_anchor2 : ![z 0, z 3, z 2] = a ∘ permMidThree 2 := by
    ext r μ
    rcases m4_fin3_cases r with rfl | rfl | rfl
    · change subdivEmbed 4 ε₀ a 0 0 μ = a 0 μ; rw [m4_subdivEmbed4_zero_pt]
    · change subdivEmbed 4 ε₀ a 0 3 μ = a 2 μ; rw [m4_subdivEmbed4_three_pt]
    · change subdivEmbed 4 ε₀ a 0 2 μ = a 1 μ; rw [m4_subdivEmbed4_two_pt]
  let t : ℝ := ε₀ / 2
  have ht0 : 0 < t := half_pos hε₀
  have ht1 : t < 1 := by dsimp [t]; linarith
  have hz1_eq : z 1 = ((1 - t : ℝ) : ℂ) • z 0 + ((t : ℝ) : ℂ) • z 2 := by
    ext k; dsimp [z, t]
    rw [m4_subdivEmbed4_one_pt, m4_subdivEmbed4_zero_pt, m4_subdivEmbed4_two_pt]; simp
  let μ : ℝ := 1 - (3 / 2 : ℝ) * s + (3 / 4 : ℝ) * s ^ 2
  have hμ_pos : 0 < μ := by
    have hs0 := hs.1
    have hs1 := hs.2
    dsimp [μ]
    nlinarith [sq_nonneg (s - 1 / 2)]
  have hsq_02 : complexMinkowskiSq (z 0 - z 2) = (μ : ℂ) * ((-32 : ℂ) + 60 * Complex.I) := by
    have hd : z 0 - z 2 = a 0 - a 1 := by
      dsimp [z]; rw [m4_subdivEmbed4_zero_pt, m4_subdivEmbed4_two_pt]
    rw [hd, complexMinkowskiSq_explicit]
    have h00 : a 0 0 = 0 := by simp [a, particleMixMap, zStar3, xEq3]
    have h01 : a 0 1 = 5 - 3 * Complex.I := by simp [a, particleMixMap, zStar3, xEq3]
    have h02 : a 0 2 = 0 := by simp [a, particleMixMap, zStar3, xEq3]
    have h03 : a 0 3 = 0 := by simp [a, particleMixMap, zStar3, xEq3]
    have h10 : a 1 0 = 0 := by simp [a, particleMixMap, zStar3, xEq3]
    have h11 : a 1 1 = ((s / 2 : ℝ) : ℂ) * (5 - 3 * Complex.I) := by
      simp [a, particleMixMap, zStar3, xEq3]
    have h12 : a 1 2 = ((1 - s : ℝ) : ℂ) * (5 - 3 * Complex.I) := by
      simp [a, particleMixMap, zStar3, xEq3]
    have h13 : a 1 3 = ((s / 2 : ℝ) : ℂ) * (5 - 3 * Complex.I) := by
      simp [a, particleMixMap, zStar3, xEq3]
    have hs0' : (a 0 - a 1) 0 = 0 := by simp [h00, h10]
    have hs1' : (a 0 - a 1) 1 = (5 - 3 * Complex.I) * (1 - (s : ℂ) / 2) := by
      simp only [Pi.sub_apply, h01, h11, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
    have hs2' : (a 0 - a 1) 2 = -(5 - 3 * Complex.I) * (1 - (s : ℂ)) := by
      simp only [Pi.sub_apply, h02, h12, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hs3' : (a 0 - a 1) 3 = -(5 - 3 * Complex.I) * ((s : ℂ) / 2) := by
      simp only [Pi.sub_apply, h03, h13, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
    have hsq53 : -2 * (5 - 3 * Complex.I) ^ 2 = (-32 : ℂ) + 60 * Complex.I := by
      apply Complex.ext <;> simp [sq] <;> norm_num
    have hpoly :
        0 ^ 2 - ((5 - 3 * Complex.I) * (1 - (s : ℂ) / 2)) ^ 2 -
          (-(5 - 3 * Complex.I) * (1 - (s : ℂ))) ^ 2 -
          (-(5 - 3 * Complex.I) * ((s : ℂ) / 2)) ^ 2 =
        ((1 : ℂ) - (3 / 2 : ℂ) * (s : ℂ) + (3 / 4 : ℂ) * (s : ℂ) ^ 2) *
          (-2 * (5 - 3 * Complex.I) ^ 2) := by ring
    rw [hs0', hs1', hs2', hs3', hpoly, hsq53]
    dsimp [μ]; push_cast; ring
  have hre : (complexMinkowskiSq (z 0 - z 2)).re < 0 := by rw [hsq_02]; simp; linarith [hμ_pos]
  have him : 0 < (complexMinkowskiSq (z 0 - z 2)).im := by rw [hsq_02]; simp; linarith [hμ_pos]
  have h_coll := m4_collinear_inter_kwObstructed ht0 ht1 hre him
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ![z 2, z 0, z 3] ∈ kwObstructedSet3 1; rw [hz_anchor0]; exact ha_obs.1
  · change ![z 0, z 3, z 2] ∈ kwObstructedSet3 1; rw [hz_anchor2]; exact ha_obs.2
  · change ![z 1, z 0, z 2] ∈ kwObstructedSet3 1; rw [hz1_eq]; exact h_coll.1
  · change ![z 0, z 2, z 1] ∈ kwObstructedSet3 1; rw [hz1_eq]; exact h_coll.2

private lemma m4_mem_extendedTube4_of_obstructed {z : Fin 4 → Fin 4 → ℂ}
    (hz_obs : z ∈ m4_subdiv4ObstructedSet) (hz_perm : z ∈ permutedExtendedTube 4) :
    z ∈ extended_tube_n 4 := by
  rcases Set.mem_iUnion.mp hz_perm with ⟨π, hzπ⟩
  let q : Fin 4 → Fin 4 := if π.symm 0 < π.symm 3 then π.symm else Fin.rev ∘ π.symm
  let w : Fin 4 → Fin 4 → ℂ := if π.symm 0 < π.symm 3 then z ∘ π else (z ∘ π) ∘ Fin.rev
  have hw_ext : w ∈ extended_tube_n 4 := by
    dsimp [w]
    split_ifs
    · exact hzπ
    · exact (extended_tube_rev_iff 4 (z ∘ π)).mpr hzπ
  have hwq : w ∘ q = z := by
    dsimp [w, q]
    split_ifs <;> ext i μ
    · change z (π (π.symm i)) μ = z i μ; simp
    · change z (π (Fin.rev (Fin.rev (π.symm i)))) μ = z i μ; simp [Fin.rev_rev]
  have hq_inj : Function.Injective q := by
    dsimp [q]
    split_ifs
    · exact π.symm.injective
    · exact Fin.rev_injective.comp π.symm.injective
  have hq03 : q 0 < q 3 := by
    dsimp [q]
    split_ifs with hlt
    · exact hlt
    · have hne : π.symm 0 ≠ π.symm 3 := π.symm.injective.ne (by decide)
      exact Fin.rev_lt_rev.mpr (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have h_rule : ∀ a b c : Fin 4, q a < q b → q b < q c →
      ¬ (![z a, z b, z c] ∈ kwObstructedSet3 1) := by
    intro a b c hab hbc hobs
    let ϕ : Fin 3 → Fin 4 := ![q a, q b, q c]
    have hϕ_strict : StrictMono ϕ := by
      intro i j hij
      rcases m4_fin3_cases i with rfl | rfl | rfl <;>
        rcases m4_fin3_cases j with rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ hij)
      · exact hab
      · exact lt_trans hab hbc
      · exact False.elim (by omega)
      · exact False.elim (lt_irrefl _ hij)
      · exact hbc
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (lt_irrefl _ hij)
    have hcomp : ![z a, z b, z c] = w ∘ ϕ := by
      ext r μ
      rcases m4_fin3_cases r with rfl | rfl | rfl <;> exact congrFun (congrFun hwq.symm _) μ
    have hex : ![z a, z b, z c] ∈ extended_tube_n 3 := by
      rw [hcomp]
      exact extended_tube_comp_strictMono hϕ_strict hw_ext
    exact not_mem_extendedTube_of_mem_kwObstructedSet3 hobs
      (by simpa [Equiv.Perm.coe_one, Function.comp_id] using hex)
  rcases hz_obs with ⟨h203, h032, h102, h021⟩
  have h02 : q 0 < q 2 := by
    by_contra h
    exact h_rule 2 0 3 (lt_of_le_of_ne (not_lt.mp h) (hq_inj.ne (by decide))) hq03 h203
  have h23 : q 2 < q 3 := by
    by_contra h
    exact h_rule 0 3 2 hq03 (lt_of_le_of_ne (not_lt.mp h) (hq_inj.ne (by decide))) h032
  have h01 : q 0 < q 1 := by
    by_contra h
    exact h_rule 1 0 2 (lt_of_le_of_ne (not_lt.mp h) (hq_inj.ne (by decide))) h02 h102
  have h12 : q 1 < q 2 := by
    by_contra h
    exact h_rule 0 2 1 h02 (lt_of_le_of_ne (not_lt.mp h) (hq_inj.ne (by decide))) h021
  have hq_id : q = id := by
    have hq0_v : (q 0).val < (q 1).val := h01
    have hq1_v : (q 1).val < (q 2).val := h12
    have hq2_v : (q 2).val < (q 3).val := h23
    have hq3_lt : (q 3).val < 4 := (q 3).isLt
    ext i
    rcases m4_fin4_cases i with rfl | rfl | rfl | rfl
    · change (q 0).val = 0; omega
    · change (q 1).val = 1; omega
    · change (q 2).val = 2; omega
    · change (q 3).val = 3; omega
  have hzw : z = w := by rw [← hwq, hq_id]; rfl
  rwa [hzw]

private lemma m4_isPreconnected_subdiv4_inter_extendedTube {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ < 1) {B : Set (Fin 3 → Fin 4 → ℂ)}
    (hB_pre : IsPreconnected B) (hr_half : particleMixMap (1 / 2) '' B ⊆ extended_tube_n 3)
    {r : ℝ} (hr : 0 < r) :
    IsPreconnected ((subdivHomeo 4 (by decide : 3 ≤ 4) ε₀ ''
      (particleMixTube B (1 / 2) ×ˢ Metric.ball (0 : Fin 1 → Fin 4 → ℂ) r)) ∩
        extended_tube_n 4) := by
  let Dδ : Set (Fin 1 → Fin 4 → ℂ) := Metric.ball 0 r
  let H := subdivHomeo 4 (by decide : 3 ≤ 4) ε₀
  let W : Set (Fin 4 → Fin 4 → ℂ) := H '' (particleMixTube B (1 / 2) ×ˢ Dδ)
  let T : Set (Fin 4 → Fin 4 → ℂ) := W ∩ extended_tube_n 4
  let S₀ : Set (Fin 4 → Fin 4 → ℂ) :=
    (fun a => subdivEmbed 4 ε₀ a 0) '' (particleMixTube B (1 / 2) ∩ extended_tube_n 3)
  have hS₀_cont : Continuous (fun a : Fin 3 → Fin 4 → ℂ => subdivEmbed 4 ε₀ a 0) :=
    (m4_continuous_subdivEmbed4 ε₀).comp (continuous_id.prodMk continuous_const)
  have hS₀_pre : IsPreconnected S₀ :=
    (isPreconnected_particleMixTube_inter_extendedTube hB_pre (by norm_num) (by norm_num)
      hr_half).image _ hS₀_cont.continuousOn
  have hS₀_sub : S₀ ⊆ T := by
    rintro _ ⟨a, ⟨ha_mix, ha_et⟩, rfl⟩
    refine ⟨⟨(a, 0), ⟨ha_mix, Metric.mem_ball_self hr⟩, rfl⟩, ?_⟩
    exact subdivEmbed_zero_mem_extended_tube (by decide : 3 ≤ 4) hε₀ hε₁ ha_et
  have h_join : ∀ z ∈ T, ∃ P : Set (Fin 4 → Fin 4 → ℂ),
      IsPreconnected P ∧ z ∈ P ∧ P ⊆ T ∧ (P ∩ S₀).Nonempty := by
    rintro z ⟨⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩, hz_et⟩
    rcases Set.mem_iUnion.mp hz_et with ⟨Λ, w, hw_fwd, hw_eq⟩
    dsimp only at hw_eq
    have hw_eq' : Λ • w = subdivEmbed 4 ε₀ a δ := hw_eq
    let a' : Fin 3 → Fin 4 → ℂ := fun k => Λ⁻¹ • a k
    let δ' : Fin 1 → Fin 4 → ℂ := fun m => Λ⁻¹ • δ m
    have hw_sub : w = subdivEmbed 4 ε₀ a' δ' := by
      have h1 : Λ⁻¹ • (Λ • w) = Λ⁻¹ • subdivEmbed 4 ε₀ a δ := congrArg (Λ⁻¹ • ·) hw_eq'
      have h_inv : Λ⁻¹ • (Λ • w) = w := inv_smul_smul Λ w
      rw [h_inv, m4_subdivEmbed4_lorentz_smul] at h1
      exact h1
    have ha'_eq : w ∘ subdivAnchorIdx 4 (by decide : 3 ≤ 4) = a' := by
      rw [hw_sub]
      exact subdivEmbed_anchorIdx (by decide : 3 ≤ 4) ε₀ a' δ'
    have ha'_fwd : a' ∈ forward_tube_n 3 := by
      rw [← ha'_eq]
      exact forward_tube_comp_strictMono (subdivAnchorIdx_strictMono 4 (by decide : 3 ≤ 4)) hw_fwd
    have ha_et : a ∈ extended_tube_n 3 := by
      refine Set.mem_iUnion.mpr ⟨Λ, a', ha'_fwd, ?_⟩
      ext k μ
      exact congrFun (smul_inv_smul Λ (a k)) μ
    have hw₀_fwd : subdivEmbed 4 ε₀ a' 0 ∈ forward_tube_n 4 :=
      subdivEmbed_zero_mem_forward_tube (by decide : 3 ≤ 4) hε₀ hε₁ ha'_fwd
    let γ : ℝ → (Fin 4 → Fin 4 → ℂ) := fun t => subdivEmbed 4 ε₀ a ((1 - t) • δ)
    have hγ_cont : Continuous γ := by
      have h_scale : Continuous (fun t : ℝ => (1 - t) • δ) := by fun_prop
      simpa only [γ, Function.comp_def, Function.uncurry_apply_pair] using
        (m4_continuous_subdivEmbed4 ε₀).comp ((continuous_const (y := a)).prodMk h_scale)
    let P : Set (Fin 4 → Fin 4 → ℂ) := γ '' Set.Icc (0 : ℝ) 1
    have hP_pre : IsPreconnected P :=
      (convex_Icc (0 : ℝ) 1).isPreconnected.image _ hγ_cont.continuousOn
    have hzP : subdivEmbed 4 ε₀ a δ ∈ P :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by dsimp [γ]; rw [sub_zero, one_smul]⟩
    have hγ1 : γ 1 = subdivEmbed 4 ε₀ a 0 := by dsimp [γ]; rw [sub_self, zero_smul]
    have hPS₀ : (P ∩ S₀).Nonempty :=
      ⟨subdivEmbed 4 ε₀ a 0, ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩, ⟨a, ⟨ha_mix, ha_et⟩, rfl⟩⟩
    have hP_sub : P ⊆ T := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hδ_t : (1 - t) • δ ∈ Dδ := by
        dsimp [Dδ]
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht1)]
        have hδ_lt : ‖δ‖ < r := by rwa [Metric.mem_ball, dist_zero_right] at hδ
        calc (1 - t) * ‖δ‖ ≤ 1 * ‖δ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ = ‖δ‖ := one_mul _
          _ < r := hδ_lt
      refine ⟨⟨(a, (1 - t) • δ), ⟨ha_mix, hδ_t⟩, rfl⟩, ?_⟩
      let w_t : Fin 4 → Fin 4 → ℂ := fun i =>
        ((1 - t : ℝ) : ℂ) • w i + (t : ℂ) • subdivEmbed 4 ε₀ a' 0 i
      have hw_t_fwd : w_t ∈ forward_tube_n 4 := by
        intro i hi
        have h1 : (fun k => -((w i - w ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone := hw_fwd i hi
        have h2 : (fun k => -((subdivEmbed 4 ε₀ a' 0 i -
            subdivEmbed 4 ε₀ a' 0 ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone :=
          hw₀_fwd i hi
        have him : (fun k => -((w_t i - w_t ⟨i.val + 1, hi⟩) k).im) =
            (1 - t) • (fun k => -((w i - w ⟨i.val + 1, hi⟩) k).im) +
              t • (fun k => -((subdivEmbed 4 ε₀ a' 0 i -
                subdivEmbed 4 ε₀ a' 0 ⟨i.val + 1, hi⟩) k).im) := by
          ext k
          simp only [w_t, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im,
            Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            add_zero]
          ring
        change (fun k => -((w_t i - w_t ⟨i.val + 1, hi⟩) k).im) ∈ forward_light_cone
        rw [him]
        exact forward_light_cone_convex h1 h2 (sub_nonneg.mpr ht1) ht0 (by ring)
      have hΛw_t : Λ • w_t = γ t := by
        have hw_c : w_t = subdivEmbed 4 ε₀ a' ((1 - t) • δ') := by
          ext i μ
          rcases m4_fin4_cases i with rfl | rfl | rfl | rfl
          · simp only [w_t, hw_sub, m4_subdivEmbed4_zero_pt, Complex.ofReal_sub,
              Complex.ofReal_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · simp only [w_t, hw_sub, m4_subdivEmbed4_one_pt, Pi.zero_apply, Pi.smul_apply,
              smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, Pi.add_apply, Complex.real_smul]
            ring
          · simp only [w_t, hw_sub, m4_subdivEmbed4_two_pt, Complex.ofReal_sub,
              Complex.ofReal_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · simp only [w_t, hw_sub, m4_subdivEmbed4_three_pt, Complex.ofReal_sub,
              Complex.ofReal_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hΛ_d : (fun m : Fin 1 => Λ • ((1 - t) • δ') m) = (1 - t) • δ := by
          ext m μ
          change (Λ.val.val *ᵥ (((1 - t : ℝ) : ℂ) • (Λ⁻¹.val.val *ᵥ δ m))) μ =
            (((1 - t : ℝ) : ℂ) • δ m) μ
          rw [Matrix.mulVec_smul]
          have hs' : Λ.val.val *ᵥ (Λ⁻¹.val.val *ᵥ δ m) = δ m := smul_inv_smul Λ (δ m)
          rw [hs']
        have hΛ_a : (fun k => Λ • a' k) = a := by
          ext k μ
          exact congrFun (smul_inv_smul Λ (a k)) μ
        rw [hw_c, m4_subdivEmbed4_lorentz_smul]
        change subdivEmbed 4 ε₀ (fun k => Λ • a' k) (fun m => Λ • ((1 - t) • δ') m) = γ t
        rw [hΛ_a, hΛ_d]
      refine Set.mem_iUnion.mpr ⟨Λ, w_t, hw_t_fwd, hΛw_t⟩
    exact ⟨P, hP_pre, hzP, hP_sub, hPS₀⟩
  intro U V hU hV hT_sub ⟨zU, hzUT, hzUU⟩ ⟨zV, hzVT, hzVV⟩
  have hS₀_cov : S₀ ⊆ U ∪ V := fun w hw => hT_sub (hS₀_sub hw)
  by_cases hSU : (S₀ ∩ U).Nonempty
  · by_cases hSV : (S₀ ∩ V).Nonempty
    · obtain ⟨w, hwS, hwUV⟩ := hS₀_pre U V hU hV hS₀_cov hSU hSV
      exact ⟨w, hS₀_sub hwS, hwUV⟩
    · have hS₀_sub_U : S₀ ⊆ U := fun w hw =>
        (hS₀_cov hw).elim id fun hwV => False.elim (hSV ⟨w, hw, hwV⟩)
      obtain ⟨P, hP_pre, hzVP, hP_sub, ⟨w₀, hw₀P, hw₀S⟩⟩ := h_join zV hzVT
      obtain ⟨w, hwP, hwUV⟩ := hP_pre U V hU hV (hP_sub.trans hT_sub)
        ⟨w₀, hw₀P, hS₀_sub_U hw₀S⟩ ⟨zV, hzVP, hzVV⟩
      exact ⟨w, hP_sub hwP, hwUV⟩
  · have hS₀_sub_V : S₀ ⊆ V := fun w hw =>
      (hS₀_cov hw).elim (fun hwU => False.elim (hSU ⟨w, hw, hwU⟩)) id
    obtain ⟨P, hP_pre, hzUP, hP_sub, ⟨w₀, hw₀P, hw₀S⟩⟩ := h_join zU hzUT
    obtain ⟨w, hwP, hwUV⟩ := hP_pre U V hU hV (hP_sub.trans hT_sub)
      ⟨zU, hzUP, hzUU⟩ ⟨w₀, hw₀P, hS₀_sub_V hw₀S⟩
    exact ⟨w, hP_sub hwP, hwUV⟩

private def m4_choleskyModel (c1 a1 a2 b1 b2 b0 : ℂ) : Fin 4 → Fin 4 → ℂ :=
  let v1 : Fin 4 → ℂ := ![0, 1, 0, -1]
  let v2 : Fin 4 → ℂ := ![0, -1, 2, -1]
  let z3 : Fin 4 → ℂ := ![0, 0, 0, c1]
  ![z3 + c1 • v1, z3 + ![b0, 0, 0, 0] + b1 • v1 + b2 • v2, z3 + a1 • v1 + a2 • v2, z3]

private lemma m4_choleskyModel_eq (c1 a1 a2 b1 b2 b0 : ℂ) :
    m4_choleskyModel c1 a1 a2 b1 b2 b0 =
      ![![0, c1, 0, 0],
        ![b0, b1 - b2, 2 * b2, c1 - b1 - b2],
        ![0, a1 - a2, 2 * a2, c1 - a1 - a2],
        ![0, 0, 0, c1]] := by
  ext i μ
  rcases m4_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases m4_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [m4_choleskyModel] <;> ring

private def m4_sigma4_c1 (W : Fin 6 → ℂ) : ℂ := csqrtC (-W 5 / 2)

private def m4_sigma4_a1 (W : Fin 6 → ℂ) : ℂ :=
  (W 3 - W 5 - W 2) / (4 * m4_sigma4_c1 W)

private def m4_sigma4_rad2 (W : Fin 6 → ℂ) : ℂ :=
  (-W 2 - 2 * m4_sigma4_a1 W ^ 2) / 6

private def m4_sigma4_a2 (W : Fin 6 → ℂ) : ℂ := csqrtC (m4_sigma4_rad2 W)

private def m4_sigma4_b1 (W : Fin 6 → ℂ) : ℂ :=
  (W 0 - W 5 - W 4) / (4 * m4_sigma4_c1 W)

private def m4_sigma4_b2 (W : Fin 6 → ℂ) : ℂ :=
  (W 1 - W 2 - W 4 - 4 * m4_sigma4_a1 W * m4_sigma4_b1 W) / (12 * m4_sigma4_a2 W)

private def m4_sigma4_rad0 (W : Fin 6 → ℂ) : ℂ :=
  W 4 + 2 * m4_sigma4_b1 W ^ 2 + 6 * m4_sigma4_b2 W ^ 2

private def m4_sigma4_b0 (W : Fin 6 → ℂ) : ℂ := csqrtC (m4_sigma4_rad0 W)

private def m4_sigma4 (W : Fin 6 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  m4_choleskyModel (m4_sigma4_c1 W) (m4_sigma4_a1 W) (m4_sigma4_a2 W)
    (m4_sigma4_b1 W) (m4_sigma4_b2 W) (m4_sigma4_b0 W)

private def m4_sigma4Dom : Set (Fin 6 → ℂ) :=
  {W | 0 < (-W 5 / 2).re ∧ 0 < (m4_sigma4_rad2 W).re ∧ 0 < (m4_sigma4_rad0 W).re}

private lemma m4_sigma4_diffAt {W : Fin 6 → ℂ} (hW : W ∈ m4_sigma4Dom) :
    DifferentiableAt ℂ m4_sigma4 W ∧
      DifferentiableAt ℂ m4_sigma4_rad2 W ∧
      DifferentiableAt ℂ m4_sigma4_rad0 W := by
  rcases hW with ⟨hc1_re, ha2_re, hb0_re⟩
  have h5_slit : -W 5 / 2 ∈ Complex.slitPlane := Or.inl hc1_re
  have ha2_slit : m4_sigma4_rad2 W ∈ Complex.slitPlane := Or.inl ha2_re
  have hb0_slit : m4_sigma4_rad0 W ∈ Complex.slitPlane := Or.inl hb0_re
  have hc1_ne : m4_sigma4_c1 W ≠ 0 := csqrtC_ne_zero h5_slit
  have ha2_ne : m4_sigma4_a2 W ≠ 0 := csqrtC_ne_zero ha2_slit
  have dc (k : Fin 6) : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V k) W :=
    differentiable_apply k W
  have hrad1_diff : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => -V 5 / 2) W :=
    (((dc 5).neg).mul_const ((2 : ℂ)⁻¹)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V => div_eq_mul_inv _ _)
  have hc1_diff : DifferentiableAt ℂ m4_sigma4_c1 W :=
    (differentiableAt_csqrtC h5_slit).comp W hrad1_diff
  have ha1_diff : DifferentiableAt ℂ m4_sigma4_a1 W := by
    have hnum : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V 3 - V 5 - V 2) W :=
      ((dc 3).sub (dc 5)).sub (dc 2)
    have hden : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (4 * m4_sigma4_c1 V)⁻¹) W :=
      (hc1_diff.const_mul 4).fun_inv (mul_ne_zero (by norm_num) hc1_ne)
    exact (hnum.fun_mul hden).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V => div_eq_mul_inv _ _)
  have hrad2_diff : DifferentiableAt ℂ m4_sigma4_rad2 W :=
    ((((dc 2).neg.sub ((ha1_diff.pow 2).const_mul 2)).mul_const ((6 : ℂ)⁻¹))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V => div_eq_mul_inv _ _)
  have ha2_diff : DifferentiableAt ℂ m4_sigma4_a2 W :=
    (differentiableAt_csqrtC ha2_slit).comp W hrad2_diff
  have hb1_diff : DifferentiableAt ℂ m4_sigma4_b1 W := by
    have hnum : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V 0 - V 5 - V 4) W :=
      ((dc 0).sub (dc 5)).sub (dc 4)
    have hden : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (4 * m4_sigma4_c1 V)⁻¹) W :=
      (hc1_diff.const_mul 4).fun_inv (mul_ne_zero (by norm_num) hc1_ne)
    exact (hnum.fun_mul hden).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V => div_eq_mul_inv _ _)
  have hb2_diff : DifferentiableAt ℂ m4_sigma4_b2 W := by
    have hnum : DifferentiableAt ℂ
        (fun V : Fin 6 → ℂ => V 1 - V 2 - V 4 - 4 * m4_sigma4_a1 V * m4_sigma4_b1 V) W :=
      (((dc 1).sub (dc 2)).sub (dc 4)).sub ((ha1_diff.const_mul 4).fun_mul hb1_diff)
    have hden : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (12 * m4_sigma4_a2 V)⁻¹) W :=
      (ha2_diff.const_mul 12).fun_inv (mul_ne_zero (by norm_num) ha2_ne)
    exact (hnum.fun_mul hden).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V => div_eq_mul_inv _ _)
  have hrad0_diff : DifferentiableAt ℂ m4_sigma4_rad0 W :=
    ((dc 4).add ((hb1_diff.pow 2).const_mul 2)).add ((hb2_diff.pow 2).const_mul 6)
  have hb0_diff : DifferentiableAt ℂ m4_sigma4_b0 W :=
    (differentiableAt_csqrtC hb0_slit).comp W hrad0_diff
  have hsigma : DifferentiableAt ℂ m4_sigma4 W := by
    have hσ_eq : m4_sigma4 = fun V : Fin 6 → ℂ =>
        ![![0, m4_sigma4_c1 V, 0, 0],
          ![m4_sigma4_b0 V, m4_sigma4_b1 V - m4_sigma4_b2 V, 2 * m4_sigma4_b2 V,
            m4_sigma4_c1 V - m4_sigma4_b1 V - m4_sigma4_b2 V],
          ![0, m4_sigma4_a1 V - m4_sigma4_a2 V, 2 * m4_sigma4_a2 V,
            m4_sigma4_c1 V - m4_sigma4_a1 V - m4_sigma4_a2 V],
          ![0, 0, 0, m4_sigma4_c1 V]] := by
      ext V i μ
      exact congrFun (congrFun (m4_choleskyModel_eq _ _ _ _ _ _) i) μ
    rw [hσ_eq]
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun μ => ?_
    fin_cases i <;> fin_cases μ
    · exact differentiableAt_const (0 : ℂ)
    · exact hc1_diff
    · exact differentiableAt_const (0 : ℂ)
    · exact differentiableAt_const (0 : ℂ)
    · exact hb0_diff
    · exact hb1_diff.sub hb2_diff
    · exact hb2_diff.const_mul 2
    · exact ((hc1_diff.sub hb1_diff).sub hb2_diff)
    · exact differentiableAt_const (0 : ℂ)
    · exact ha1_diff.sub ha2_diff
    · exact ha2_diff.const_mul 2
    · exact ((hc1_diff.sub ha1_diff).sub ha2_diff)
    · exact differentiableAt_const (0 : ℂ)
    · exact differentiableAt_const (0 : ℂ)
    · exact differentiableAt_const (0 : ℂ)
    · exact hc1_diff
  exact ⟨hsigma, hrad2_diff, hrad0_diff⟩

private lemma m4_nhds_re_pos {E : Type*} [TopologicalSpace E] {f : E → ℂ} {W : E}
    (hf : ContinuousAt f W) (hpos : 0 < (f W).re) :
    {V : E | 0 < (f V).re} ∈ nhds W := by
  have h : ContinuousAt (fun V => (f V).re) W := Complex.continuous_re.continuousAt.comp hf
  exact h.preimage_mem_nhds (Ioi_mem_nhds hpos)

private lemma m4_isOpen_sigma4Dom : IsOpen m4_sigma4Dom := by
  rw [isOpen_iff_mem_nhds]
  intro W hW
  rcases m4_sigma4_diffAt hW with ⟨_, hrad2_diff, hrad0_diff⟩
  rcases hW with ⟨hc1_re, ha2_re, hb0_re⟩
  have h1 : {V : Fin 6 → ℂ | 0 < (-V 5 / 2).re} ∈ nhds W :=
    m4_nhds_re_pos
      (((continuous_apply 5 : Continuous fun V : Fin 6 → ℂ => V 5).neg.div_const
        (2 : ℂ)).continuousAt) hc1_re
  have h2 : {V : Fin 6 → ℂ | 0 < (m4_sigma4_rad2 V).re} ∈ nhds W :=
    m4_nhds_re_pos hrad2_diff.continuousAt ha2_re
  have h3 : {V : Fin 6 → ℂ | 0 < (m4_sigma4_rad0 V).re} ∈ nhds W :=
    m4_nhds_re_pos hrad0_diff.continuousAt hb0_re
  exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)

private lemma m4_invariantMap4_choleskyModel (c1 a1 a2 b1 b2 b0 : ℂ) :
    invariantMap4 (m4_choleskyModel c1 a1 a2 b1 b2 b0) =
      ![b0 ^ 2 - 2 * c1 ^ 2 + 4 * c1 * b1 - 2 * b1 ^ 2 - 6 * b2 ^ 2,
        b0 ^ 2 - 2 * (a1 - b1) ^ 2 - 6 * (a2 - b2) ^ 2,
        -2 * a1 ^ 2 - 6 * a2 ^ 2,
        -2 * c1 ^ 2 + 4 * c1 * a1 - 2 * a1 ^ 2 - 6 * a2 ^ 2,
        b0 ^ 2 - 2 * b1 ^ 2 - 6 * b2 ^ 2,
        -2 * c1 ^ 2] := by
  ext k
  rcases m4_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · first
      | rw [invariantMap4_apply_zero]
      | rw [invariantMap4_apply_one]
      | rw [invariantMap4_apply_two]
      | rw [invariantMap4_apply_three]
      | rw [invariantMap4_apply_four]
      | rw [invariantMap4_apply_five]
    rw [complexMinkowskiSq_explicit]
    simp only [m4_choleskyModel, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma m4_invariantMap4_sigma4 {W : Fin 6 → ℂ} (hW : W ∈ m4_sigma4Dom) :
    invariantMap4 (m4_sigma4 W) = W := by
  rcases hW with ⟨hc1_re, ha2_re, hb0_re⟩
  have h5_slit : -W 5 / 2 ∈ Complex.slitPlane := Or.inl hc1_re
  have ha2_slit : m4_sigma4_rad2 W ∈ Complex.slitPlane := Or.inl ha2_re
  have hb0_slit : m4_sigma4_rad0 W ∈ Complex.slitPlane := Or.inl hb0_re
  have hc1_ne : m4_sigma4_c1 W ≠ 0 := csqrtC_ne_zero h5_slit
  have ha2_ne : m4_sigma4_a2 W ≠ 0 := csqrtC_ne_zero ha2_slit
  have hc1_sq : m4_sigma4_c1 W ^ 2 = -W 5 / 2 := csqrtC_sq (Complex.slitPlane_ne_zero h5_slit)
  have ha2_sq : m4_sigma4_a2 W ^ 2 = m4_sigma4_rad2 W :=
    csqrtC_sq (Complex.slitPlane_ne_zero ha2_slit)
  have hb0_sq : m4_sigma4_b0 W ^ 2 = m4_sigma4_rad0 W :=
    csqrtC_sq (Complex.slitPlane_ne_zero hb0_slit)
  dsimp [m4_sigma4]
  rw [m4_invariantMap4_choleskyModel]
  have ha1_rel : 4 * m4_sigma4_c1 W * m4_sigma4_a1 W = W 3 - W 5 - W 2 := by
    dsimp [m4_sigma4_a1]; field_simp [hc1_ne]
  have hb1_rel : 4 * m4_sigma4_c1 W * m4_sigma4_b1 W = W 0 - W 5 - W 4 := by
    dsimp [m4_sigma4_b1]; field_simp [hc1_ne]
  have hb2_rel : 12 * m4_sigma4_a2 W * m4_sigma4_b2 W =
      W 1 - W 2 - W 4 - 4 * m4_sigma4_a1 W * m4_sigma4_b1 W := by
    dsimp [m4_sigma4_b2]; field_simp [ha2_ne]
  ext k
  rcases m4_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change m4_sigma4_b0 W ^ 2 - 2 * m4_sigma4_c1 W ^ 2 + 4 * m4_sigma4_c1 W * m4_sigma4_b1 W -
        2 * m4_sigma4_b1 W ^ 2 - 6 * m4_sigma4_b2 W ^ 2 = W 0
    rw [hb0_sq, hc1_sq, hb1_rel]; dsimp [m4_sigma4_rad0]; ring
  · change m4_sigma4_b0 W ^ 2 - 2 * (m4_sigma4_a1 W - m4_sigma4_b1 W) ^ 2 -
        6 * (m4_sigma4_a2 W - m4_sigma4_b2 W) ^ 2 = W 1
    have ha2_lin : 6 * m4_sigma4_a2 W ^ 2 = -W 2 - 2 * m4_sigma4_a1 W ^ 2 := by
      rw [ha2_sq]; dsimp [m4_sigma4_rad2]; ring
    dsimp [m4_sigma4_rad0] at hb0_sq
    linear_combination hb0_sq - ha2_lin + hb2_rel
  · change -2 * m4_sigma4_a1 W ^ 2 - 6 * m4_sigma4_a2 W ^ 2 = W 2
    rw [ha2_sq]; dsimp [m4_sigma4_rad2]; ring
  · change -2 * m4_sigma4_c1 W ^ 2 + 4 * m4_sigma4_c1 W * m4_sigma4_a1 W -
        2 * m4_sigma4_a1 W ^ 2 - 6 * m4_sigma4_a2 W ^ 2 = W 3
    rw [hc1_sq, ha2_sq, ha1_rel]; dsimp [m4_sigma4_rad2]; ring
  · change m4_sigma4_b0 W ^ 2 - 2 * m4_sigma4_b1 W ^ 2 - 6 * m4_sigma4_b2 W ^ 2 = W 4
    rw [hb0_sq]; dsimp [m4_sigma4_rad0]; ring
  · change -2 * m4_sigma4_c1 W ^ 2 = W 5
    rw [hc1_sq]; ring

private lemma m4_sigma4_cholesky_recover {c1 a1 a2 b1 b2 b0 : ℂ}
    (hc1_sq_re : 0 < (c1 ^ 2).re) (hc1_re : 0 < c1.re)
    (ha2_sq_re : 0 < (a2 ^ 2).re) (ha2_re : 0 < a2.re)
    (hb0_sq_re : 0 < (b0 ^ 2).re) (hb0_re : 0 < b0.re) :
    let W := invariantMap4 (m4_choleskyModel c1 a1 a2 b1 b2 b0)
    W ∈ m4_sigma4Dom ∧ m4_sigma4 W = m4_choleskyModel c1 a1 a2 b1 b2 b0 := by
  let W := invariantMap4 (m4_choleskyModel c1 a1 a2 b1 b2 b0)
  have hc1_ne : c1 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hc1_re; exact lt_irrefl 0 hc1_re
  have ha2_ne : a2 ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha2_re; exact lt_irrefl 0 ha2_re
  have hW_eq := m4_invariantMap4_choleskyModel c1 a1 a2 b1 b2 b0
  have hW0 : W 0 = b0 ^ 2 - 2 * c1 ^ 2 + 4 * c1 * b1 - 2 * b1 ^ 2 - 6 * b2 ^ 2 :=
    congrFun hW_eq 0
  have hW1 : W 1 = b0 ^ 2 - 2 * (a1 - b1) ^ 2 - 6 * (a2 - b2) ^ 2 := congrFun hW_eq 1
  have hW2 : W 2 = -2 * a1 ^ 2 - 6 * a2 ^ 2 := congrFun hW_eq 2
  have hW3 : W 3 = -2 * c1 ^ 2 + 4 * c1 * a1 - 2 * a1 ^ 2 - 6 * a2 ^ 2 := congrFun hW_eq 3
  have hW4 : W 4 = b0 ^ 2 - 2 * b1 ^ 2 - 6 * b2 ^ 2 := congrFun hW_eq 4
  have hW5 : W 5 = -2 * c1 ^ 2 := congrFun hW_eq 5
  have h5_eq : -W 5 / 2 = c1 ^ 2 := by rw [hW5]; ring
  have hc1_val : m4_sigma4_c1 W = c1 := by
    dsimp [m4_sigma4_c1]; rw [h5_eq]; exact csqrtC_eq_of_sq_eq (Or.inl hc1_sq_re) hc1_re rfl
  have ha1_val : m4_sigma4_a1 W = a1 := by
    dsimp [m4_sigma4_a1]; rw [hc1_val, hW3, hW5, hW2]; field_simp [hc1_ne]; ring
  have hrad2_eq : m4_sigma4_rad2 W = a2 ^ 2 := by
    dsimp [m4_sigma4_rad2]; rw [ha1_val, hW2]; ring
  have ha2_val : m4_sigma4_a2 W = a2 := by
    dsimp [m4_sigma4_a2]; rw [hrad2_eq]; exact csqrtC_eq_of_sq_eq (Or.inl ha2_sq_re) ha2_re rfl
  have hb1_val : m4_sigma4_b1 W = b1 := by
    dsimp [m4_sigma4_b1]; rw [hc1_val, hW0, hW5, hW4]; field_simp [hc1_ne]; ring
  have hb2_val : m4_sigma4_b2 W = b2 := by
    dsimp [m4_sigma4_b2]; rw [ha1_val, ha2_val, hb1_val, hW1, hW2, hW4]; field_simp [ha2_ne]; ring
  have hrad0_eq : m4_sigma4_rad0 W = b0 ^ 2 := by
    dsimp [m4_sigma4_rad0]; rw [hb1_val, hb2_val, hW4]; ring
  have hb0_val : m4_sigma4_b0 W = b0 := by
    dsimp [m4_sigma4_b0]; rw [hrad0_eq]; exact csqrtC_eq_of_sq_eq (Or.inl hb0_sq_re) hb0_re rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rwa [h5_eq]
  · rwa [hrad2_eq]
  · rwa [hrad0_eq]
  · dsimp [m4_sigma4]; rw [hc1_val, ha1_val, ha2_val, hb1_val, hb2_val, hb0_val]

private lemma m4_gramDet4_choleskyModel (c1 a1 a2 b1 b2 b0 : ℂ) :
    gramDet4 (invariantMap4 (m4_choleskyModel c1 a1 a2 b1 b2 b0)) =
      12 * c1 ^ 2 * a2 ^ 2 * b0 ^ 2 := by
  rw [m4_invariantMap4_choleskyModel]
  dsimp [gramDet4]
  rw [Matrix.det_fin_three]
  simp only [gramMatrixOfInv4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma m4_gramDet4_ne_zero_of_sigma4Dom {W : Fin 6 → ℂ} (hW : W ∈ m4_sigma4Dom) :
    gramDet4 W ≠ 0 := by
  rw [← m4_invariantMap4_sigma4 hW]
  dsimp [m4_sigma4]
  rw [m4_gramDet4_choleskyModel]
  have hc1_sq : m4_sigma4_c1 W ^ 2 = -W 5 / 2 := csqrtC_sq (Complex.slitPlane_ne_zero (Or.inl hW.1))
  have ha2_sq : m4_sigma4_a2 W ^ 2 = m4_sigma4_rad2 W :=
    csqrtC_sq (Complex.slitPlane_ne_zero (Or.inl hW.2.1))
  have hb0_sq : m4_sigma4_b0 W ^ 2 = m4_sigma4_rad0 W :=
    csqrtC_sq (Complex.slitPlane_ne_zero (Or.inl hW.2.2))
  rw [hc1_sq, ha2_sq, hb0_sq]
  have h1 : (-W 5 / 2 : ℂ) ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hW.1)
  have h2 : m4_sigma4_rad2 W ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hW.2.1)
  have h3 : m4_sigma4_rad0 W ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hW.2.2)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) h3

private lemma m4_csqrtC_pos_real_mul {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    csqrtC ((c : ℂ) * z) = ((Real.sqrt c : ℝ) : ℂ) * csqrtC z := by
  have hz_slit : (c : ℂ) * z ∈ Complex.slitPlane := by
    rcases hz with hre | him
    · left
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hc hre
    · right
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_ne_zero hc.ne' him
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hre : 0 < (((Real.sqrt c : ℝ) : ℂ) * csqrtC z).re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hsqrt_pos (csqrtC_re_pos hz)
  have hsq : (((Real.sqrt c : ℝ) : ℂ) * csqrtC z) ^ 2 = (c : ℂ) * z := by
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hc.le,
      csqrtC_sq (Complex.slitPlane_ne_zero hz)]
  exact csqrtC_eq_of_sq_eq hz_slit hre hsq

private lemma m4_sigma4_pos_smul {c : ℝ} (hc : 0 < c) {W : Fin 6 → ℂ} (hW : W ∈ m4_sigma4Dom) :
    ((c : ℂ) • W) ∈ m4_sigma4Dom ∧
      m4_sigma4 ((c : ℂ) • W) = ((Real.sqrt c : ℝ) : ℂ) • m4_sigma4 W := by
  let s : ℂ := ((Real.sqrt c : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
  have hs_sq : s ^ 2 = (c : ℂ) := by
    dsimp [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt hc.le]
  have hc1_eq : m4_sigma4_c1 ((c : ℂ) • W) = s * m4_sigma4_c1 W := by
    unfold m4_sigma4_c1
    have heq : -((c : ℂ) • W) 5 / 2 = (c : ℂ) * (-W 5 / 2) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact m4_csqrtC_pos_real_mul hc (Or.inl hW.1)
  have ha1_eq : m4_sigma4_a1 ((c : ℂ) • W) = s * m4_sigma4_a1 W := by
    have hc1_ne : m4_sigma4_c1 W ≠ 0 := csqrtC_ne_zero (Or.inl hW.1)
    unfold m4_sigma4_a1
    rw [hc1_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hs_sq]
    field_simp [hs_ne, hc1_ne]
  have hrad2_eq : m4_sigma4_rad2 ((c : ℂ) • W) = (c : ℂ) * m4_sigma4_rad2 W := by
    unfold m4_sigma4_rad2
    rw [ha1_eq, mul_pow, hs_sq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ha2_eq : m4_sigma4_a2 ((c : ℂ) • W) = s * m4_sigma4_a2 W := by
    unfold m4_sigma4_a2
    rw [hrad2_eq]
    exact m4_csqrtC_pos_real_mul hc (Or.inl hW.2.1)
  have hb1_eq : m4_sigma4_b1 ((c : ℂ) • W) = s * m4_sigma4_b1 W := by
    have hc1_ne : m4_sigma4_c1 W ≠ 0 := csqrtC_ne_zero (Or.inl hW.1)
    unfold m4_sigma4_b1
    rw [hc1_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hs_sq]
    field_simp [hs_ne, hc1_ne]
  have hb2_eq : m4_sigma4_b2 ((c : ℂ) • W) = s * m4_sigma4_b2 W := by
    have ha2_ne : m4_sigma4_a2 W ≠ 0 := csqrtC_ne_zero (Or.inl hW.2.1)
    unfold m4_sigma4_b2
    rw [ha1_eq, hb1_eq, ha2_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hs_sq]
    field_simp [hs_ne, ha2_ne]
  have hrad0_eq : m4_sigma4_rad0 ((c : ℂ) • W) = (c : ℂ) * m4_sigma4_rad0 W := by
    unfold m4_sigma4_rad0
    rw [hb1_eq, hb2_eq, mul_pow, mul_pow, hs_sq]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hb0_eq : m4_sigma4_b0 ((c : ℂ) • W) = s * m4_sigma4_b0 W := by
    unfold m4_sigma4_b0
    rw [hrad0_eq]
    exact m4_csqrtC_pos_real_mul hc (Or.inl hW.2.2)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have h5 : -((c : ℂ) • W) 5 / 2 = (c : ℂ) * (-W 5 / 2) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h5]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hc hW.1
  · rw [hrad2_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hc hW.2.1
  · rw [hrad0_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hc hW.2.2
  · unfold m4_sigma4
    rw [hc1_eq, ha1_eq, ha2_eq, hb1_eq, hb2_eq, hb0_eq]
    ext i μ
    rw [m4_choleskyModel_eq, m4_choleskyModel_eq]
    rcases m4_fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases m4_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        ring

private def m4_S_norm : Set (Fin 6 → ℂ) :=
  { W | 2 * ‖W 0‖ < ‖W 1‖ ∧ (∀ k : Fin 6, k ≠ 0 → k ≠ 1 → ‖W 1‖ < ‖W k‖) ∧
    (W 5).re < 0 ∧ 0 < (W 5).im ∧ |(W 5).re| < (W 5).im }

private lemma m4_isOpen_S_norm : IsOpen m4_S_norm := by
  have hnorm : ∀ k : Fin 6, Continuous fun W : Fin 6 → ℂ => ‖W k‖ := fun k =>
    continuous_norm.comp (continuous_apply k)
  have hre5 : Continuous fun W : Fin 6 → ℂ => (W 5).re :=
    Complex.continuous_re.comp (continuous_apply 5)
  have him5 : Continuous fun W : Fin 6 → ℂ => (W 5).im :=
    Complex.continuous_im.comp (continuous_apply 5)
  have h_eq : m4_S_norm =
      { W : Fin 6 → ℂ | 2 * ‖W 0‖ < ‖W 1‖ } ∩
      ((⋂ k : { k : Fin 6 // k ≠ 0 ∧ k ≠ 1 }, { W : Fin 6 → ℂ | ‖W 1‖ < ‖W k.1‖ }) ∩
      ({ W : Fin 6 → ℂ | (W 5).re < 0 } ∩
      ({ W : Fin 6 → ℂ | 0 < (W 5).im } ∩
      { W : Fin 6 → ℂ | |(W 5).re| < (W 5).im }))) := by
    ext W
    simp [m4_S_norm]
  rw [h_eq]
  exact (isOpen_lt (continuous_const.mul (hnorm 0)) (hnorm 1)).inter
    ((isOpen_iInter_of_finite
      fun k : { k : Fin 6 // k ≠ 0 ∧ k ≠ 1 } => isOpen_lt (hnorm 1) (hnorm k.1)).inter
      ((isOpen_lt hre5 continuous_const).inter
        ((isOpen_lt continuous_const him5).inter (isOpen_lt hre5.abs him5))))

private lemma m4_S_norm_pos_smul {c : ℝ} (hc : 0 < c) {W : Fin 6 → ℂ} (hW : W ∈ m4_S_norm) :
    (c : ℂ) • W ∈ m4_S_norm := by
  rcases hW with ⟨h01, hk, hre5, him5, habs5⟩
  have hnc : ∀ k : Fin 6, ‖((c : ℂ) • W) k‖ = c * ‖W k‖ := fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hre_c : (((c : ℂ) • W) 5).re = c * (W 5).re := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have him_c : (((c : ℂ) • W) 5).im = c * (W 5).im := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  refine ⟨?_, fun k hk0 hk1 => ?_, ?_, ?_, ?_⟩
  · rw [hnc 0, hnc 1]; nlinarith
  · rw [hnc 1, hnc k]; exact mul_lt_mul_of_pos_left (hk k hk0 hk1) hc
  · rw [hre_c]; exact mul_neg_of_pos_of_neg hc hre5
  · rw [him_c]; exact mul_pos hc him5
  · rw [hre_c, him_c, abs_mul, abs_of_pos hc]; exact mul_lt_mul_of_pos_left habs5 hc

private lemma m4_permPairIdx4_cancel_inv (π : Equiv.Perm (Fin 4)) (k : Fin 6) :
    permPairIdx4 π⁻¹ (permPairIdx4 π k) = k := by
  have h0 : permInv4 π (permInv4 π⁻¹ (fun i : Fin 6 => ((i : ℕ) : ℂ))) k = ((k : ℕ) : ℂ) := by
    rw [permInv4_cancel_inv]
  change (((permPairIdx4 π⁻¹ (permPairIdx4 π k) : Fin 6) : ℕ) : ℂ) = ((k : ℕ) : ℂ) at h0
  exact Fin.ext (Nat.cast_injective (Complex.ofReal_injective (by simpa using h0)))

private lemma m4_permPairIdx4_eq_one_of {π : Equiv.Perm (Fin 4)}
    (h0 : permPairIdx4 π 0 = 0) (h1 : permPairIdx4 π 1 = 1) : π = 1 := by
  have hp0 : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
    change pairIdx4 (π 0) (π 1) = 0 at h0
    have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
    have h0' := π 0
    have h1' := π 1
    rcases m4_fin4_cases (π 0) with ha | ha | ha | ha <;>
      rcases m4_fin4_cases (π 1) with hb | hb | hb | hb <;>
      simp_all [pairIdx4]
  have hp1 : (π 1 = 1 ∧ π 2 = 2) ∨ (π 1 = 2 ∧ π 2 = 1) := by
    change pairIdx4 (π 1) (π 2) = 1 at h1
    have hne : π 1 ≠ π 2 := π.injective.ne (by decide)
    rcases m4_fin4_cases (π 1) with ha | ha | ha | ha <;>
      rcases m4_fin4_cases (π 2) with hb | hb | hb | hb <;>
      simp_all [pairIdx4]
  have hpi1 : π 1 = 1 := by
    rcases hp0 with ⟨_, h01⟩ | ⟨_, h01⟩ <;> rcases hp1 with ⟨h11, _⟩ | ⟨h11, _⟩
    · exact h01
    · exact h01
    · exact h11
    · rw [h01] at h11; exact absurd h11 (by decide)
  have hpi0 : π 0 = 0 := by
    rcases hp0 with ⟨h00, _⟩ | ⟨_, h01⟩
    · exact h00
    · rw [h01] at hpi1; exact absurd hpi1 (by decide)
  have hpi2 : π 2 = 2 := by
    rcases hp1 with ⟨_, h12⟩ | ⟨h11, _⟩
    · exact h12
    · rw [hpi1] at h11; exact absurd h11 (by decide)
  have hpi3 : π 3 = 3 := by
    have hne0 : π 3 ≠ 0 := hpi0 ▸ π.injective.ne (by decide)
    have hne1 : π 3 ≠ 1 := hpi1 ▸ π.injective.ne (by decide)
    have hne2 : π 3 ≠ 2 := hpi2 ▸ π.injective.ne (by decide)
    rcases m4_fin4_cases (π 3) with h | h | h | h
    · exact absurd h hne0
    · exact absurd h hne1
    · exact absurd h hne2
    · exact h
  ext x
  rcases m4_fin4_cases x with rfl | rfl | rfl | rfl
  · rw [hpi0]; rfl
  · rw [hpi1]; rfl
  · rw [hpi2]; rfl
  · rw [hpi3]; rfl

private def m4_act42 (g : Equiv.Perm (Fin 4) × Bool) (W : Fin 6 → ℂ) : Fin 6 → ℂ :=
  if g.2 then conjInv4 (permInv4 g.1 W) else permInv4 g.1 W

private lemma m4_act42_norm (g : Equiv.Perm (Fin 4) × Bool) (W : Fin 6 → ℂ) (k : Fin 6) :
    ‖m4_act42 g W k‖ = ‖W (permPairIdx4 g.1 k)‖ := by
  dsimp [m4_act42]
  split_ifs
  · change ‖starRingEnd ℂ (W (permPairIdx4 g.1 k))‖ = ‖W (permPairIdx4 g.1 k)‖
    exact Complex.norm_conj _
  · rfl

private lemma m4_permPairIdx4_inv_cancel (π : Equiv.Perm (Fin 4)) (k : Fin 6) :
    permPairIdx4 π (permPairIdx4 π⁻¹ k) = k := by
  simpa using m4_permPairIdx4_cancel_inv π⁻¹ k

private lemma m4_act42_eq_of_S_norm {π : Equiv.Perm (Fin 4)} {b : Bool} {W : Fin 6 → ℂ}
    (hW : W ∈ m4_S_norm) (hact : m4_act42 (π, b) W ∈ m4_S_norm) :
    π = 1 ∧ b = false := by
  have hp0 : permPairIdx4 π 0 = 0 := by
    by_contra hne
    have hlt_0 : ‖m4_act42 (π, b) W 0‖ < ‖m4_act42 (π, b) W (permPairIdx4 π⁻¹ 0)‖ := by
      have h01 : ‖m4_act42 (π, b) W 0‖ < ‖m4_act42 (π, b) W 1‖ := by
        linarith [hact.1, norm_nonneg (m4_act42 (π, b) W 0)]
      have hne_idx : permPairIdx4 π⁻¹ 0 ≠ 0 := by
        intro h_eq
        have := congrArg (permPairIdx4 π) h_eq
        rw [m4_permPairIdx4_inv_cancel] at this
        exact hne this.symm
      by_cases h1 : permPairIdx4 π⁻¹ 0 = 1
      · rwa [h1]
      · exact h01.trans (hact.2.1 _ hne_idx h1)
    rw [m4_act42_norm, m4_act42_norm] at hlt_0
    dsimp only at hlt_0
    rw [m4_permPairIdx4_inv_cancel] at hlt_0
    have hW01 : ‖W 0‖ < ‖W 1‖ := by linarith [hW.1, norm_nonneg (W 0)]
    rcases m4_fin6_cases (permPairIdx4 π 0) with h | h | h | h | h | h
    · exact hne h
    · rw [h] at hlt_0; exact absurd hlt_0 (not_lt.mpr hW01.le)
    · rw [h] at hlt_0
      exact absurd hlt_0 (not_lt.mpr (hW01.trans (hW.2.1 2 (by decide) (by decide))).le)
    · rw [h] at hlt_0
      exact absurd hlt_0 (not_lt.mpr (hW01.trans (hW.2.1 3 (by decide) (by decide))).le)
    · rw [h] at hlt_0
      exact absurd hlt_0 (not_lt.mpr (hW01.trans (hW.2.1 4 (by decide) (by decide))).le)
    · rw [h] at hlt_0
      exact absurd hlt_0 (not_lt.mpr (hW01.trans (hW.2.1 5 (by decide) (by decide))).le)
  have hp1 : permPairIdx4 π 1 = 1 := by
    by_contra hne1
    have hne0 : permPairIdx4 π 1 ≠ 0 := by
      intro h0
      have h_inj : (1 : Fin 6) = 0 := by
        have h_c1 := m4_permPairIdx4_cancel_inv π 1
        have h_c0 := m4_permPairIdx4_cancel_inv π 0
        rw [h0] at h_c1
        rw [hp0] at h_c0
        exact h_c1.symm.trans h_c0
      exact absurd h_inj (by decide)
    have hlt_1 : ‖m4_act42 (π, b) W 1‖ < ‖m4_act42 (π, b) W (permPairIdx4 π⁻¹ 1)‖ := by
      have hne_idx0 : permPairIdx4 π⁻¹ 1 ≠ 0 := by
        intro h_eq
        have := congrArg (permPairIdx4 π) h_eq
        rw [m4_permPairIdx4_inv_cancel, hp0] at this
        exact absurd this (by decide)
      have hne_idx1 : permPairIdx4 π⁻¹ 1 ≠ 1 := by
        intro h_eq
        have := congrArg (permPairIdx4 π) h_eq
        rw [m4_permPairIdx4_inv_cancel] at this
        exact hne1 this.symm
      exact hact.2.1 _ hne_idx0 hne_idx1
    rw [m4_act42_norm, m4_act42_norm] at hlt_1
    dsimp only at hlt_1
    rw [m4_permPairIdx4_inv_cancel] at hlt_1
    have hle := (hW.2.1 (permPairIdx4 π 1) hne0 hne1).le
    exact absurd hlt_1 (not_lt.mpr hle)
  have hpi : π = 1 := m4_permPairIdx4_eq_one_of hp0 hp1
  refine ⟨hpi, ?_⟩
  cases hb : b
  · rfl
  · exfalso
    have him1 : 0 < (W 5).im := hW.2.2.2.1
    have him2 : 0 < (m4_act42 (π, b) W 5).im := hact.2.2.2.1
    rw [hpi, hb] at him2
    have heq : m4_act42 (1, true) W 5 = starRingEnd ℂ (W 5) := by
      dsimp [m4_act42]; rw [permInv4_one]; rfl
    rw [heq, Complex.conj_im] at him2
    linarith

private lemma m4_gamma_spine_eq (ε₀ s : ℝ) :
    subdivEmbed 4 ε₀ (particleMixMap s zStar3) 0 =
      m4_choleskyModel (5 - 3 * Complex.I) ((5 - 3 * Complex.I) / 2)
        ((((1 - s) / 2 : ℝ) : ℂ) * (5 - 3 * Complex.I))
        ((((1 - ε₀ / 4 : ℝ) : ℂ)) * (5 - 3 * Complex.I))
        ((((ε₀ / 2 * (1 - s) / 2 : ℝ) : ℂ)) * (5 - 3 * Complex.I)) 0 := by
  ext i μ
  rcases m4_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases m4_fin4_cases μ with rfl | rfl | rfl | rfl
  · rw [m4_subdivEmbed4_zero_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
  · rw [m4_subdivEmbed4_zero_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
  · rw [m4_subdivEmbed4_zero_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
  · rw [m4_subdivEmbed4_zero_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
  · rw [m4_subdivEmbed4_one_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
  · rw [m4_subdivEmbed4_one_pt]
    simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]; ring
  · rw [m4_subdivEmbed4_one_pt]
    simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]; ring
  · rw [m4_subdivEmbed4_one_pt]
    simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]; ring
  · rw [m4_subdivEmbed4_two_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
  · rw [m4_subdivEmbed4_two_pt]
    simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]; ring
  · rw [m4_subdivEmbed4_two_pt]
    simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]; ring
  · rw [m4_subdivEmbed4_two_pt]
    simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]; ring
  · rw [m4_subdivEmbed4_three_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
  · rw [m4_subdivEmbed4_three_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
  · rw [m4_subdivEmbed4_three_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
  · rw [m4_subdivEmbed4_three_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]

private lemma m4_invariantMap4_choleskyModel_spine (c1 : ℂ) (ε₀ s : ℝ) :
    let μs : ℝ := 1 - (3 / 2 : ℝ) * s + (3 / 4 : ℝ) * s ^ 2
    let r0 : ℝ := (ε₀ / 2) ^ 2 * μs
    let r1 : ℝ := (1 - ε₀ / 2) ^ 2 * μs
    let r4 : ℝ := (1 - ε₀ / 4) ^ 2 + 3 * (ε₀ / 4 * (1 - s)) ^ 2
    invariantMap4 (m4_choleskyModel c1 (c1 / 2) ((((1 - s) / 2 : ℝ) : ℂ) * c1)
        ((((1 - ε₀ / 4 : ℝ) : ℂ)) * c1) ((((ε₀ / 2 * (1 - s) / 2 : ℝ) : ℂ)) * c1) 0) =
      ![(r0 : ℂ) * (-2 * c1 ^ 2), (r1 : ℂ) * (-2 * c1 ^ 2), (μs : ℂ) * (-2 * c1 ^ 2),
        (μs : ℂ) * (-2 * c1 ^ 2), (r4 : ℂ) * (-2 * c1 ^ 2), -2 * c1 ^ 2] := by
  intro μs r0 r1 r4
  rw [m4_invariantMap4_choleskyModel]
  ext k
  rcases m4_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Matrix.cons_val_zero]; dsimp [μs, r0]; push_cast; ring
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; dsimp [μs, r1]; push_cast; ring
  · simp [μs]; ring
  · simp [μs]; ring
  · simp [r4]; ring
  · rfl

private lemma m4_S_norm_spine_mem {r0 r1 μs r4 : ℝ} {w : ℂ}
    (hw_norm : 0 < ‖w‖) (hr0_nn : 0 ≤ r0) (hr1_nn : 0 ≤ r1) (hμ_pos : 0 < μs) (hr4_nn : 0 ≤ r4)
    (hr0_lt_r1 : 2 * r0 < r1) (hr1_lt_μ : r1 < μs) (hr1_lt_r4 : r1 < r4) (hr1_lt_1 : r1 < 1)
    (hw_re : w.re < 0) (hw_im : 0 < w.im) (hw_ang : |w.re| < w.im) :
    ![(r0 : ℂ) * w, (r1 : ℂ) * w, (μs : ℂ) * w, (μs : ℂ) * w, (r4 : ℂ) * w, w] ∈
      m4_S_norm := by
  refine ⟨?_, fun k hk0 hk1 => ?_, hw_re, hw_im, hw_ang⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0_nn, Real.norm_of_nonneg hr1_nn]
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hr0_lt_r1 hw_norm
  · rcases m4_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hk0
    · exact absurd rfl hk1
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr1_nn, Real.norm_of_nonneg hμ_pos.le]
      exact mul_lt_mul_of_pos_right hr1_lt_μ hw_norm
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr1_nn, Real.norm_of_nonneg hμ_pos.le]
      exact mul_lt_mul_of_pos_right hr1_lt_μ hw_norm
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr1_nn, Real.norm_of_nonneg hr4_nn]
      exact mul_lt_mul_of_pos_right hr1_lt_r4 hw_norm
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr1_nn]
      calc r1 * ‖w‖ < 1 * ‖w‖ := mul_lt_mul_of_pos_right hr1_lt_1 hw_norm
        _ = ‖w‖ := one_mul _

private lemma m4_gamma_spine_S_norm {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    invariantMap4 (subdivEmbed 4 ε₀ (particleMixMap s zStar3) 0) ∈ m4_S_norm := by
  rw [m4_gamma_spine_eq, m4_invariantMap4_choleskyModel_spine]
  let c1₀ : ℂ := 5 - 3 * Complex.I
  let w : ℂ := -2 * c1₀ ^ 2
  have hw_eq : w = (-32 : ℂ) + 60 * Complex.I := by
    dsimp [w, c1₀]; apply Complex.ext <;> simp [sq] <;> norm_num
  have hw_norm : 0 < ‖w‖ := by
    rw [hw_eq, norm_pos_iff]
    intro h0
    have him := congrArg Complex.im h0
    norm_num at him
  let μs : ℝ := 1 - (3 / 2 : ℝ) * s + (3 / 4 : ℝ) * s ^ 2
  let r0 : ℝ := (ε₀ / 2) ^ 2 * μs
  let r1 : ℝ := (1 - ε₀ / 2) ^ 2 * μs
  let r4 : ℝ := (1 - ε₀ / 4) ^ 2 + 3 * (ε₀ / 4 * (1 - s)) ^ 2
  have hs0 := hs.1
  have hs1 := hs.2
  have hμ_pos : 0 < μs := by dsimp [μs]; nlinarith [sq_nonneg (s - 1 / 2)]
  have hμ_le1 : μs ≤ 1 := by dsimp [μs]; nlinarith
  have hr0_nn : 0 ≤ r0 := mul_nonneg (sq_nonneg _) hμ_pos.le
  have hr1_nn : 0 ≤ r1 := mul_nonneg (sq_nonneg _) hμ_pos.le
  have hr4_nn : 0 ≤ r4 := by dsimp [r4]; positivity
  have hr0_lt_r1 : 2 * r0 < r1 := by
    dsimp [r0, r1]
    rw [← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ hμ_pos
    nlinarith
  have hr1_lt_μ : r1 < μs := by
    dsimp [r1]
    have hlt : (1 - ε₀ / 2) ^ 2 < 1 := by nlinarith
    nlinarith
  have hr1_lt_r4 : r1 < r4 := by
    dsimp [r1, r4]
    have h1 : (1 - ε₀ / 2) ^ 2 * μs ≤ (1 - ε₀ / 2) ^ 2 := by nlinarith [sq_nonneg (1 - ε₀ / 2)]
    have h2 : (1 - ε₀ / 2) ^ 2 < (1 - ε₀ / 4) ^ 2 := by nlinarith
    have h3 : 0 ≤ 3 * (ε₀ / 4 * (1 - s)) ^ 2 := by positivity
    linarith
  have hr1_lt_1 : r1 < 1 := lt_of_lt_of_le hr1_lt_μ hμ_le1
  have hw_re : w.re < 0 := by rw [hw_eq]; norm_num
  have hw_im : 0 < w.im := by rw [hw_eq]; norm_num
  have hw_ang : |w.re| < w.im := by rw [hw_eq]; norm_num
  exact m4_S_norm_spine_mem hw_norm hr0_nn hr1_nn hμ_pos hr4_nn hr0_lt_r1 hr1_lt_μ hr1_lt_r4
    hr1_lt_1 hw_re hw_im hw_ang

private lemma m4_exists_U_zStar_data :
    ∃ (U_zStar : Set (Fin 6 → ℂ)) (WStar : Fin 6 → ℂ),
      IsOpen U_zStar ∧
      IsConnected U_zStar ∧
      U_zStar ⊆ m4_S_norm ∧
      U_zStar ⊆ invariantCutDomain4 ∧
      (∀ W ∈ U_zStar, gramDet4 W ≠ 0) ∧
      (∀ {c : ℝ}, 0 < c → ∀ W ∈ U_zStar, (c : ℂ) • W ∈ U_zStar) ∧
      IsHolomorphicExtensionDomainC invariantPermutedTube4 (invariantPermutedTube4 ∪ U_zStar) ∧
      WStar ∈ U_zStar ∧
      WStar 2 = -32 + 60 * Complex.I ∧
      WStar 3 = -32 + 60 * Complex.I ∧
      WStar 5 = -32 + 60 * Complex.I ∧
      subtupleInv4 1 WStar = invariantMap3 zStar3 := by
  obtain ⟨ε₀, hε₀_pos, hε₀_le, ⟨r_sph, hr_sph, h_sph⟩, ⟨r_cb, hr_cb, h_cb⟩⟩ :=
    m4_exists_eps_hartogs4
  have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt hε₀_le (by norm_num)
  have hG_obs_cont : Continuous (fun p : ℝ × ((Fin 3 → Fin 4 → ℂ) × (Fin 1 → Fin 4 → ℂ)) =>
      subdivEmbed 4 ε₀ (particleMixMap p.1 p.2.1) p.2.2) := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (m4_continuous_subdivEmbed4 ε₀).comp
        ((continuous_uncurry_particleMixMap.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
  obtain ⟨r_obs, hr_obs, h_obs⟩ := m4_exists_ball_compact_preimage
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 / 2)))
    ⟨0, ⟨le_rfl, by norm_num⟩⟩
    (m4_isOpen_subdiv4ObstructedSet.preimage hG_obs_cont)
    (x₀ := (zStar3, (0 : Fin 1 → Fin 4 → ℂ)))
    (fun s hs => m4_subdiv4_spine_obs hε₀_pos hε₀_lt1 hs)
  let r : ℝ := min r_sph (min r_cb r_obs)
  have hr_pos : 0 < r := lt_min hr_sph (lt_min hr_cb hr_obs)
  let γ_eta : ℝ × ℝ → Fin 6 → ℂ := fun p =>
    invariantMap4 (subdivEmbed 4 ε₀ (particleMixMap p.1 zStar3) (fun _ => ![(p.2 : ℂ), 0, 0, 0]))
  have hγ_eta_cont : Continuous γ_eta := by
    have h_mix : Continuous (fun p : ℝ × ℝ => particleMixMap p.1 zStar3) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        continuous_uncurry_particleMixMap.comp
          (continuous_fst.prodMk (continuous_const (y := zStar3)))
    have h_del : Continuous (fun p : ℝ × ℝ => (fun _ : Fin 1 => ![(p.2 : ℂ), 0, 0, 0])) :=
      continuous_pi fun _ => continuous_pi fun μ => by
        rcases m4_fin4_cases μ with rfl | rfl | rfl | rfl
        · exact Complex.continuous_ofReal.comp continuous_snd
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
    simpa only [γ_eta, Function.comp_def, Function.uncurry_apply_pair] using
      continuous_invariantMap4.comp ((m4_continuous_subdivEmbed4 ε₀).comp (h_mix.prodMk h_del))
  obtain ⟨r_norm, hr_norm, h_norm⟩ := m4_exists_ball_compact_preimage
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 / 2)))
    ⟨0, ⟨le_rfl, by norm_num⟩⟩
    (m4_isOpen_S_norm.preimage hγ_eta_cont)
    (x₀ := (0 : ℝ))
    (fun s hs => by
      change γ_eta (s, 0) ∈ m4_S_norm
      have h0 : (fun _ : Fin 1 => ![((0 : ℝ) : ℂ), 0, 0, 0]) = 0 := by
        ext _ μ; rcases m4_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
      change invariantMap4 (subdivEmbed 4 ε₀ (particleMixMap s zStar3)
        (fun _ : Fin 1 => ![((0 : ℝ) : ℂ), 0, 0, 0])) ∈ m4_S_norm
      rw [h0]
      exact m4_gamma_spine_S_norm hε₀_pos hε₀_le hs)
  let B : Set (Fin 3 → Fin 4 → ℂ) := Metric.ball zStar3 r
  let Dδ : Set (Fin 1 → Fin 4 → ℂ) := Metric.ball 0 r
  let H := subdivHomeo 4 (by decide : 3 ≤ 4) ε₀
  let W_cfg : Set (Fin 4 → Fin 4 → ℂ) := H '' (particleMixTube B (1 / 2) ×ˢ Dδ)
  let B₀ : Set (Fin 4 → Fin 4 → ℂ) := H '' ((particleMixMap (1 / 2) '' B) ×ˢ Dδ)
  let W_cone : Set (Fin 4 → Fin 4 → ℂ) :=
    ⋃ c : { c : ℝ // 0 < c }, (fun z : Fin 4 → Fin 4 → ℂ => (c.1 : ℂ) • z) '' W_cfg
  let B₀_cone : Set (Fin 4 → Fin 4 → ℂ) :=
    ⋃ c : { c : ℝ // 0 < c }, (fun z : Fin 4 → Fin 4 → ℂ => (c.1 : ℂ) • z) '' B₀
  let Ω_cfg : Set (Fin 4 → Fin 4 → ℂ) := permutedExtendedTube 4 ∪ W_cone
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conn : IsConnected B :=
    (convex_ball zStar3 r).isConnected (Metric.nonempty_ball.mpr hr_pos)
  have hDδ_open : IsOpen Dδ := Metric.isOpen_ball
  have hDδ_conn : IsConnected Dδ :=
    (convex_ball (0 : Fin 1 → Fin 4 → ℂ) r).isConnected (Metric.nonempty_ball.mpr hr_pos)
  have hMix_open : IsOpen (particleMixTube B (1 / 2)) :=
    isOpen_particleMixTube hB_open (by norm_num)
  have hMix_conn : IsConnected (particleMixTube B (1 / 2)) :=
    isConnected_particleMixTube hB_conn (by norm_num)
  have hW_open : IsOpen W_cfg := H.isOpenMap _ (hMix_open.prod hDδ_open)
  have hW_conn : IsConnected W_cfg := (hMix_conn.prod hDδ_conn).image H H.continuous.continuousOn
  have hBhalf_open : IsOpen (particleMixMap (1 / 2) '' B) :=
    isOpenMap_particleMixMap (by norm_num : (1 / 2 : ℝ) ≠ 1) B hB_open
  have hBhalf_ne : (particleMixMap (1 / 2) '' B).Nonempty :=
    ⟨particleMixMap (1 / 2) zStar3, zStar3, Metric.mem_ball_self hr_pos, rfl⟩
  have hB₀_open : IsOpen B₀ := H.isOpenMap _ (hBhalf_open.prod hDδ_open)
  have hB₀_ne : B₀.Nonempty := (hBhalf_ne.prod ⟨0, Metric.mem_ball_self hr_pos⟩).image H
  let h_scale_homeo : ∀ c : ℝ, 0 < c →
      (Fin 4 → Fin 4 → ℂ) ≃ₜ (Fin 4 → Fin 4 → ℂ) := fun c hc =>
    { toFun := fun z => (c : ℂ) • z
      invFun := fun z => ((c⁻¹ : ℝ) : ℂ) • z
      left_inv := fun z => by
        dsimp only
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
      right_inv := fun z => by
        dsimp only
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
      continuous_toFun := continuous_id.const_smul (c : ℂ)
      continuous_invFun := continuous_id.const_smul ((c⁻¹ : ℝ) : ℂ) }
  have hW_cone_open : IsOpen W_cone := isOpen_iUnion fun c =>
    (h_scale_homeo c.1 c.2).isOpenMap W_cfg hW_open
  have hB₀_cone_open : IsOpen B₀_cone := isOpen_iUnion fun c =>
    (h_scale_homeo c.1 c.2).isOpenMap B₀ hB₀_open
  let z_spine0 : Fin 4 → Fin 4 → ℂ := subdivEmbed 4 ε₀ (particleMixMap (1 / 2) zStar3) 0
  have hz_spine0_W : z_spine0 ∈ W_cfg := by
    refine ⟨(particleMixMap (1 / 2) zStar3, 0), ⟨?_, Metric.mem_ball_self hr_pos⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨1 / 2, Set.mem_iUnion.mpr ⟨⟨by norm_num, le_rfl⟩,
      zStar3, Metric.mem_ball_self hr_pos, rfl⟩⟩
  have hz_spine0_B0 : z_spine0 ∈ B₀ :=
    ⟨(particleMixMap (1 / 2) zStar3, 0),
      ⟨⟨zStar3, Metric.mem_ball_self hr_pos, rfl⟩, Metric.mem_ball_self hr_pos⟩, rfl⟩
  have hW_cone_conn : IsConnected W_cone := by
    let spine : Set (Fin 4 → Fin 4 → ℂ) :=
      (fun c : ℝ => (c : ℂ) • z_spine0) '' Set.Ioi (0 : ℝ)
    have h_spine_pre : IsPreconnected spine :=
      (convex_Ioi (0 : ℝ)).isPreconnected.image _
        ((Complex.continuous_ofReal.comp continuous_id).smul
          (continuous_const (y := z_spine0))).continuousOn
    have h_spine_sub : spine ⊆ W_cone := by
      rintro _ ⟨c, hc, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, z_spine0, hz_spine0_W, rfl⟩
    refine ⟨⟨z_spine0, Set.mem_iUnion.mpr ⟨⟨1, zero_lt_one⟩, z_spine0, hz_spine0_W, one_smul _ _⟩⟩,
      ?_⟩
    intro U V hU hV hcov ⟨zU, hzUW, hzUU⟩ ⟨zV, hzVW, hzVV⟩
    have hsp_cov : spine ⊆ U ∪ V := fun z hz => hcov (h_spine_sub hz)
    by_cases hSU : (spine ∩ U).Nonempty
    · by_cases hSV : (spine ∩ V).Nonempty
      · obtain ⟨w, hwS, hwUV⟩ := h_spine_pre U V hU hV hsp_cov hSU hSV
        exact ⟨w, h_spine_sub hwS, hwUV⟩
      · have h_sub_U : spine ⊆ U := fun z hz =>
          (hsp_cov hz).elim id fun hzV => False.elim (hSV ⟨z, hz, hzV⟩)
        rcases Set.mem_iUnion.mp hzVW with ⟨c, hzV_c⟩
        have hc_pre : IsPreconnected ((fun z => (c.1 : ℂ) • z) '' W_cfg) :=
          hW_conn.isPreconnected.image _ (continuous_id.const_smul (c.1 : ℂ)).continuousOn
        have hc_sub : (fun z => (c.1 : ℂ) • z) '' W_cfg ⊆ W_cone := fun z hz =>
          Set.mem_iUnion.mpr ⟨c, hz⟩
        obtain ⟨w, hw_c, hwUV⟩ := hc_pre U V hU hV (hc_sub.trans hcov)
          ⟨(c.1 : ℂ) • z_spine0, ⟨z_spine0, hz_spine0_W, rfl⟩,
            h_sub_U ⟨c.1, c.2, rfl⟩⟩
          ⟨zV, hzV_c, hzVV⟩
        exact ⟨w, hc_sub hw_c, hwUV⟩
    · have h_sub_V : spine ⊆ V := fun z hz =>
        (hsp_cov hz).elim (fun hzU => False.elim (hSU ⟨z, hz, hzU⟩)) id
      rcases Set.mem_iUnion.mp hzUW with ⟨c, hzU_c⟩
      have hc_pre : IsPreconnected ((fun z => (c.1 : ℂ) • z) '' W_cfg) :=
        hW_conn.isPreconnected.image _ (continuous_id.const_smul (c.1 : ℂ)).continuousOn
      have hc_sub : (fun z => (c.1 : ℂ) • z) '' W_cfg ⊆ W_cone := fun z hz =>
        Set.mem_iUnion.mpr ⟨c, hz⟩
      obtain ⟨w, hw_c, hwUV⟩ := hc_pre U V hU hV (hc_sub.trans hcov)
        ⟨zU, hzU_c, hzUU⟩
        ⟨(c.1 : ℂ) • z_spine0, ⟨z_spine0, hz_spine0_W, rfl⟩,
          h_sub_V ⟨c.1, c.2, rfl⟩⟩
      exact ⟨w, hc_sub hw_c, hwUV⟩
  have hB₀_cone_ne : B₀_cone.Nonempty :=
    ⟨z_spine0, Set.mem_iUnion.mpr ⟨⟨1, zero_lt_one⟩, z_spine0, hz_spine0_B0, one_smul _ _⟩⟩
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
  have hB₀_sub_et : B₀ ⊆ extended_tube_n 4 := by
    rintro _ ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩
    dsimp [H, subdivHomeo]
    have h_et := h_cb b (hB_cb hb) δ (hD_cb hδ) 0 (Metric.mem_closedBall_self zero_le_one)
    simpa only [m4_gammaCone_zero] using h_et
  have h_half_mem3 : particleMixMap (1 / 2) '' B ⊆ extended_tube_n 3 := by
    rintro _ ⟨b, hb, rfl⟩
    have hz_et : subdivEmbed 4 ε₀ (particleMixMap (1 / 2) b) 0 ∈ extended_tube_n 4 :=
      hB₀_sub_et ⟨(particleMixMap (1 / 2) b, 0),
        ⟨⟨b, hb, rfl⟩, Metric.mem_ball_self hr_pos⟩, rfl⟩
    have h_comp := extended_tube_comp_strictMono (subdivAnchorIdx_strictMono 4 (by decide : 3 ≤ 4))
      hz_et
    rwa [subdivEmbed_anchorIdx (by decide : 3 ≤ 4) ε₀ (particleMixMap (1 / 2) b) 0] at h_comp
  have hW_sub_obs : W_cfg ⊆ m4_subdiv4ObstructedSet := by
    rintro _ ⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩
    rcases Set.mem_iUnion.mp ha_mix with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    have h_pair : (b, δ) ∈ Metric.ball (zStar3, (0 : Fin 1 → Fin 4 → ℂ)) r_obs := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (hB_obs hb) (hD_obs hδ)
    exact h_obs s hs_Icc (b, δ) h_pair
  have hW_cone_obs : W_cone ⊆ m4_subdiv4ObstructedSet := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨c, z, hz, rfl⟩
    exact m4_subdiv4ObstructedSet_pos_smul c.2 (hW_sub_obs hz)
  have h_et_smul : ∀ (c : ℝ), 0 < c → ∀ z : Fin 4 → Fin 4 → ℂ,
      z ∈ extended_tube_n 4 → (c : ℂ) • z ∈ extended_tube_n 4 := fun c hc _ hz =>
    m4_extendedTube4_scale_invariant hc hz
  have h_pet_smul : ∀ (c : ℝ), 0 < c → ∀ z : Fin 4 → Fin 4 → ℂ,
      z ∈ permutedExtendedTube 4 → (c : ℂ) • z ∈ permutedExtendedTube 4 := fun c hc _ hz =>
    m4_permutedExtendedTube4_scale_invariant hc hz
  have h_inter_eq : W_cone ∩ permutedExtendedTube 4 = W_cone ∩ extended_tube_n 4 := by
    ext z
    constructor
    · rintro ⟨hzW, hz_perm⟩
      exact ⟨hzW, m4_mem_extendedTube4_of_obstructed (hW_cone_obs hzW) hz_perm⟩
    · rintro ⟨hzW, hz_et⟩
      exact ⟨hzW, extended_tube_subset_permutedExtendedTube 4 hz_et⟩
  have h_inter_pre : IsPreconnected (W_cone ∩ permutedExtendedTube 4) := by
    rw [h_inter_eq]
    have hW_et_pre : IsPreconnected (W_cfg ∩ extended_tube_n 4) :=
      m4_isPreconnected_subdiv4_inter_extendedTube hε₀_pos hε₀_lt1 hB_conn.isPreconnected
        h_half_mem3 hr_pos
    have h_eq_cone : W_cone ∩ extended_tube_n 4 =
        ⋃ c : { c : ℝ // 0 < c },
          (fun z : Fin 4 → Fin 4 → ℂ => (c.1 : ℂ) • z) '' (W_cfg ∩ extended_tube_n 4) := by
      ext z
      constructor
      · rintro ⟨hzW, hz_et⟩
        rcases Set.mem_iUnion.mp hzW with ⟨c, w, hw, rfl⟩
        refine Set.mem_iUnion.mpr ⟨c, w, ⟨hw, ?_⟩, rfl⟩
        have hback := h_et_smul c.1⁻¹ (inv_pos.mpr c.2) ((c.1 : ℂ) • w) hz_et
        rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ c.2.ne',
          Complex.ofReal_one, one_smul] at hback
      · rintro hz
        rcases Set.mem_iUnion.mp hz with ⟨c, w, ⟨hw, hw_et⟩, rfl⟩
        exact ⟨Set.mem_iUnion.mpr ⟨c, w, hw, rfl⟩, h_et_smul c.1 c.2 w hw_et⟩
    rw [h_eq_cone]
    let spine_et : Set (Fin 4 → Fin 4 → ℂ) :=
      (fun c : ℝ => (c : ℂ) • z_spine0) '' Set.Ioi (0 : ℝ)
    have hz_spine0_et : z_spine0 ∈ extended_tube_n 4 := hB₀_sub_et hz_spine0_B0
    have hsp_pre : IsPreconnected spine_et :=
      (convex_Ioi (0 : ℝ)).isPreconnected.image _
        ((Complex.continuous_ofReal.comp continuous_id).smul
          (continuous_const (y := z_spine0))).continuousOn
    have hsp_sub : spine_et ⊆
        ⋃ c : { c : ℝ // 0 < c },
          (fun z : Fin 4 → Fin 4 → ℂ => (c.1 : ℂ) • z) '' (W_cfg ∩ extended_tube_n 4) := by
      rintro _ ⟨c, hc, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, z_spine0, ⟨hz_spine0_W, hz_spine0_et⟩, rfl⟩
    intro U V hU hV hcov ⟨zU, hzUW, hzUU⟩ ⟨zV, hzVW, hzVV⟩
    have hsp_cov : spine_et ⊆ U ∪ V := fun z hz => hcov (hsp_sub hz)
    by_cases hSU : (spine_et ∩ U).Nonempty
    · by_cases hSV : (spine_et ∩ V).Nonempty
      · obtain ⟨w, hwS, hwUV⟩ := hsp_pre U V hU hV hsp_cov hSU hSV
        exact ⟨w, hsp_sub hwS, hwUV⟩
      · have h_sub_U : spine_et ⊆ U := fun z hz =>
          (hsp_cov hz).elim id fun hzV => False.elim (hSV ⟨z, hz, hzV⟩)
        rcases Set.mem_iUnion.mp hzVW with ⟨c, hzV_c⟩
        have hc_pre : IsPreconnected
            ((fun z => (c.1 : ℂ) • z) '' (W_cfg ∩ extended_tube_n 4)) :=
          hW_et_pre.image _ (continuous_id.const_smul (c.1 : ℂ)).continuousOn
        have hc_sub := Set.subset_iUnion (fun c : { c : ℝ // 0 < c } =>
          (fun z : Fin 4 → Fin 4 → ℂ => (c.1 : ℂ) • z) '' (W_cfg ∩ extended_tube_n 4)) c
        obtain ⟨w, hw_c, hwUV⟩ := hc_pre U V hU hV (hc_sub.trans hcov)
          ⟨(c.1 : ℂ) • z_spine0, ⟨z_spine0, ⟨hz_spine0_W, hz_spine0_et⟩, rfl⟩,
            h_sub_U ⟨c.1, c.2, rfl⟩⟩
          ⟨zV, hzV_c, hzVV⟩
        exact ⟨w, hc_sub hw_c, hwUV⟩
    · have h_sub_V : spine_et ⊆ V := fun z hz =>
        (hsp_cov hz).elim (fun hzU => False.elim (hSU ⟨z, hz, hzU⟩)) id
      rcases Set.mem_iUnion.mp hzUW with ⟨c, hzU_c⟩
      have hc_pre : IsPreconnected
          ((fun z => (c.1 : ℂ) • z) '' (W_cfg ∩ extended_tube_n 4)) :=
        hW_et_pre.image _ (continuous_id.const_smul (c.1 : ℂ)).continuousOn
      have hc_sub := Set.subset_iUnion (fun c : { c : ℝ // 0 < c } =>
        (fun z : Fin 4 → Fin 4 → ℂ => (c.1 : ℂ) • z) '' (W_cfg ∩ extended_tube_n 4)) c
      obtain ⟨w, hw_c, hwUV⟩ := hc_pre U V hU hV (hc_sub.trans hcov)
        ⟨zU, hzU_c, hzUU⟩
        ⟨(c.1 : ℂ) • z_spine0, ⟨z_spine0, ⟨hz_spine0_W, hz_spine0_et⟩, rfl⟩,
          h_sub_V ⟨c.1, c.2, rfl⟩⟩
      exact ⟨w, hc_sub hw_c, hwUV⟩
  have hB₀_sub : B₀_cone ⊆ W_cone ∩ permutedExtendedTube 4 := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨c, _, ⟨⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩, rfl⟩⟩
    refine ⟨Set.mem_iUnion.mpr ⟨c, _, ⟨(particleMixMap (1 / 2) b, δ), ⟨?_, hδ⟩, rfl⟩, rfl⟩, ?_⟩
    · exact Set.mem_iUnion.mpr ⟨1 / 2, Set.mem_iUnion.mpr ⟨⟨by norm_num, le_rfl⟩, b, hb, rfl⟩⟩
    · refine h_pet_smul c.1 c.2 _ (extended_tube_subset_permutedExtendedTube 4 ?_)
      exact hB₀_sub_et ⟨(particleMixMap (1 / 2) b, δ), ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩
  have hγ0 : ∀ z ∈ B₀_cone, m4_gammaCone ε₀ z 0 = z := fun z _ => m4_gammaCone_zero ε₀ z
  have h_sphere : ∀ z ∈ W_cone, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      m4_gammaCone ε₀ z u ∈ permutedExtendedTube 4 := by
    intro x hx u hu
    rcases Set.mem_iUnion.mp hx with ⟨c, _, ⟨⟨a, δ⟩, ⟨ha_mix, hδ⟩, rfl⟩, rfl⟩
    rcases Set.mem_iUnion.mp ha_mix with ⟨s, hs⟩
    rcases Set.mem_iUnion.mp hs with ⟨hs_Icc, b, hb, rfl⟩
    rw [m4_gammaCone_smul]
    exact h_pet_smul c.1 c.2 _ (h_sph s hs_Icc b (hB_sph hb) δ (hD_sph hδ) u hu)
  have h_closed : ∀ z ∈ B₀_cone, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      m4_gammaCone ε₀ z u ∈ permutedExtendedTube 4 := by
    intro x hx u hu
    rcases Set.mem_iUnion.mp hx with ⟨c, _, ⟨⟨_, δ⟩, ⟨⟨b, hb, rfl⟩, hδ⟩, rfl⟩, rfl⟩
    rw [m4_gammaCone_smul]
    exact h_pet_smul c.1 c.2 _ (extended_tube_subset_permutedExtendedTube 4
      (h_cb b (hB_cb hb) δ (hD_cb hδ) u hu))
  have h_hol_cfg : IsHolomorphicExtensionDomain (permutedExtendedTube 4) Ω_cfg :=
    isHolomorphicExtensionDomain_union_of_hartogsDisc (isOpen_permutedExtendedTube 4)
      (isConnected_permutedExtendedTube 4) hW_cone_open hW_cone_conn h_inter_pre hB₀_cone_open
      hB₀_cone_ne hB₀_sub (m4_contDiff_gammaCone ε₀) hγ0 h_sphere h_closed
  have hW_cone_cut : W_cone ⊆ pairwiseCutDomain 4 := fun z hz =>
    holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain 4 h_hol_cfg (Or.inr hz)
  let η : ℝ := (min r r_norm) / 2
  have hη_pos : 0 < η := half_pos (lt_min hr_pos hr_norm)
  have hη_lt_r : η < r := lt_of_lt_of_le (half_lt_self (lt_min hr_pos hr_norm)) (min_le_left _ _)
  have hη_lt_norm : η < r_norm :=
    lt_of_lt_of_le (half_lt_self (lt_min hr_pos hr_norm)) (min_le_right _ _)
  let δ₀ : Fin 1 → Fin 4 → ℂ := fun _ => ![(η : ℂ), 0, 0, 0]
  have hδ₀_mem : δ₀ ∈ Dδ := by
    dsimp [Dδ]
    rw [Metric.mem_ball, dist_zero_right]
    refine (pi_norm_lt_iff hr_pos).mpr fun _ => (pi_norm_lt_iff hr_pos).mpr fun μ => ?_
    rcases m4_fin4_cases μ with rfl | rfl | rfl | rfl
    · change ‖(η : ℂ)‖ < r
      rw [Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      exact hη_lt_r
    · simpa [δ₀] using hr_pos
    · simpa [δ₀] using hr_pos
    · simpa [δ₀] using hr_pos
  let γ_cfg : ℝ → Fin 4 → Fin 4 → ℂ :=
    fun s => subdivEmbed 4 ε₀ (particleMixMap s zStar3) δ₀
  let γ_inv : ℝ → Fin 6 → ℂ := fun s => invariantMap4 (γ_cfg s)
  have hγ_inv_cont : Continuous γ_inv := by
    have h_mix : Continuous (fun s : ℝ => particleMixMap s zStar3) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
        continuous_uncurry_particleMixMap.comp
          (continuous_id.prodMk (continuous_const (y := zStar3)))
    simpa only [γ_inv, γ_cfg, Function.comp_def, Function.uncurry_apply_pair] using
      continuous_invariantMap4.comp
        ((m4_continuous_subdivEmbed4 ε₀).comp
          (h_mix.prodMk (continuous_const : Continuous fun _ : ℝ => δ₀)))
  have hγ_Wcfg : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), γ_cfg s ∈ W_cfg := fun s hs =>
    ⟨(particleMixMap s zStar3, δ₀), ⟨Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs,
      zStar3, Metric.mem_ball_self hr_pos, rfl⟩⟩, hδ₀_mem⟩, rfl⟩
  have hγ_sigma : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      γ_inv s ∈ m4_sigma4Dom ∧ m4_sigma4 (γ_inv s) = γ_cfg s := by
    intro s hs
    let c1₀ : ℂ := 5 - 3 * Complex.I
    let a1₀ : ℂ := c1₀ / 2
    let a2₀ : ℂ := (((1 - s) / 2 : ℝ) : ℂ) * c1₀
    let b1₀ : ℂ := (((1 - ε₀ / 4 : ℝ) : ℂ)) * c1₀
    let b2₀ : ℂ := (((ε₀ / 2 * (1 - s) / 2 : ℝ) : ℂ)) * c1₀
    let b0₀ : ℂ := (η : ℂ)
    have hγ_eq : γ_cfg s = m4_choleskyModel c1₀ a1₀ a2₀ b1₀ b2₀ b0₀ := by
      ext i μ
      unfold γ_cfg
      rcases m4_fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases m4_fin4_cases μ with rfl | rfl | rfl | rfl
      · rw [m4_subdivEmbed4_zero_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [m4_subdivEmbed4_zero_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3, c1₀]
      · rw [m4_subdivEmbed4_zero_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [m4_subdivEmbed4_zero_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3, c1₀]
      · rw [m4_subdivEmbed4_one_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3, δ₀, b0₀]
      · rw [m4_subdivEmbed4_one_pt]
        simp [m4_choleskyModel, particleMixMap, zStar3, xEq3, δ₀, c1₀, b1₀, b2₀]; ring
      · rw [m4_subdivEmbed4_one_pt]
        simp [m4_choleskyModel, particleMixMap, zStar3, xEq3, δ₀, c1₀, b2₀]; ring
      · rw [m4_subdivEmbed4_one_pt]
        simp [m4_choleskyModel, particleMixMap, zStar3, xEq3, δ₀, c1₀, b1₀, b2₀]; ring
      · rw [m4_subdivEmbed4_two_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [m4_subdivEmbed4_two_pt]
        simp [m4_choleskyModel, particleMixMap, zStar3, xEq3, c1₀, a1₀, a2₀]; ring
      · rw [m4_subdivEmbed4_two_pt]
        simp [m4_choleskyModel, particleMixMap, zStar3, xEq3, c1₀, a2₀]; ring
      · rw [m4_subdivEmbed4_two_pt]
        simp [m4_choleskyModel, particleMixMap, zStar3, xEq3, c1₀, a1₀, a2₀]; ring
      · rw [m4_subdivEmbed4_three_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [m4_subdivEmbed4_three_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [m4_subdivEmbed4_three_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3]
      · rw [m4_subdivEmbed4_three_pt]; simp [m4_choleskyModel, particleMixMap, zStar3, xEq3, c1₀]
    have hc1_sq_re : 0 < (c1₀ ^ 2).re := by
      have : (c1₀ ^ 2).re = 16 := by simp [c1₀, sq, Complex.mul_re]; norm_num
      linarith
    have hc1_re : 0 < c1₀.re := by simp [c1₀]
    have hs_ge : 1 / 2 ≤ 1 - s := by linarith [hs.2]
    have ha2_sq_re : 0 < (a2₀ ^ 2).re := by
      have heq : (a2₀ ^ 2).re = ((1 - s) / 2) ^ 2 * 16 := by
        simp [a2₀, c1₀, sq, Complex.mul_re]; ring
      rw [heq]; positivity
    have ha2_re : 0 < a2₀.re := by
      have heq : a2₀.re = ((1 - s) / 2) * 5 := by simp [a2₀, c1₀]
      rw [heq]; linarith
    have hb0_sq_re : 0 < (b0₀ ^ 2).re := by
      have heq : (b0₀ ^ 2).re = η ^ 2 := by simp [b0₀, sq]
      rw [heq]; exact sq_pos_of_pos hη_pos
    have hb0_re : 0 < b0₀.re := by simpa [b0₀] using hη_pos
    have hrec := m4_sigma4_cholesky_recover (a1 := a1₀) (b1 := b1₀) (b2 := b2₀)
      hc1_sq_re hc1_re ha2_sq_re ha2_re hb0_sq_re hb0_re
    dsimp only at hrec
    change invariantMap4 (γ_cfg s) ∈ m4_sigma4Dom ∧ m4_sigma4 (invariantMap4 (γ_cfg s)) = γ_cfg s
    rw [hγ_eq]
    exact hrec
  have hγ_Snorm : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), γ_inv s ∈ m4_S_norm := fun s hs => by
    have hball : η ∈ Metric.ball (0 : ℝ) r_norm := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact hη_lt_norm
    exact h_norm s hs η hball
  let O_sig : Set (Fin 6 → ℂ) := m4_sigma4Dom ∩ (m4_sigma4 ⁻¹' W_cfg) ∩ m4_S_norm
  have hO_open : IsOpen O_sig := by
    refine IsOpen.inter ?_ m4_isOpen_S_norm
    rw [isOpen_iff_mem_nhds]
    intro W hW
    exact Filter.inter_mem (m4_isOpen_sigma4Dom.mem_nhds hW.1)
      (((m4_sigma4_diffAt hW.1).1.continuousAt).preimage_mem_nhds (hW_open.mem_nhds hW.2))
  have hγ_O : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), (s, (0 : Fin 6 → ℂ)) ∈
      {p : ℝ × (Fin 6 → ℂ) | γ_inv p.1 + p.2 ∈ O_sig} := by
    intro s hs
    change γ_inv s + 0 ∈ O_sig
    rw [add_zero]
    refine ⟨⟨(hγ_sigma s hs).1, ?_⟩, hγ_Snorm s hs⟩
    change m4_sigma4 (γ_inv s) ∈ W_cfg
    rw [(hγ_sigma s hs).2]
    exact hγ_Wcfg s hs
  have h_open_shift : IsOpen {p : ℝ × (Fin 6 → ℂ) | γ_inv p.1 + p.2 ∈ O_sig} :=
    hO_open.preimage ((hγ_inv_cont.comp continuous_fst).add continuous_snd)
  obtain ⟨ρ₆, hρ₆_pos, hρ₆⟩ := m4_exists_ball_compact_preimage
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (1 / 2)))
    ⟨0, ⟨le_rfl, by norm_num⟩⟩ h_open_shift hγ_O
  let U₆ : Set (Fin 6 → ℂ) := ⋃ s ∈ Set.Icc (0 : ℝ) (1 / 2), Metric.ball (γ_inv s) ρ₆
  have hU₆_open : IsOpen U₆ :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hU₆_sub : U₆ ⊆ O_sig := by
    rintro W hW
    rcases Set.mem_iUnion.mp hW with ⟨s, hW⟩
    rcases Set.mem_iUnion.mp hW with ⟨hs, hball⟩
    have hv_ball : W - γ_inv s ∈ Metric.ball (0 : Fin 6 → ℂ) ρ₆ := by
      rwa [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
    have h_mem := hρ₆ s hs (W - γ_inv s) hv_ball
    change γ_inv s + (W - γ_inv s) ∈ O_sig at h_mem
    rwa [add_sub_cancel] at h_mem
  have hU₆_conn : IsConnected U₆ := by
    have hne : U₆.Nonempty :=
      ⟨γ_inv 0, Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨⟨le_rfl, by norm_num⟩,
        Metric.mem_ball_self hρ₆_pos⟩⟩⟩
    refine ⟨hne, ?_⟩
    let C : Set (Fin 6 → ℂ) := γ_inv '' Set.Icc (0 : ℝ) (1 / 2)
    have hC_pre : IsPreconnected C :=
      (convex_Icc (0 : ℝ) (1 / 2)).isPreconnected.image γ_inv hγ_inv_cont.continuousOn
    have hC_sub : C ⊆ U₆ := by
      intro x hx
      rcases hx with ⟨s, hs, rfl⟩
      exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, Metric.mem_ball_self hρ₆_pos⟩⟩
    intro U V hU hV hU_cov ⟨wU, hwUU₆, hwUU⟩ ⟨wV, hwVU₆, hwVV⟩
    have hC_cov : C ⊆ U ∪ V := fun w hw => hU_cov (hC_sub hw)
    by_cases hCU : (C ∩ U).Nonempty
    · by_cases hCV : (C ∩ V).Nonempty
      · obtain ⟨w, hwC, hwUV⟩ := hC_pre U V hU hV hC_cov hCU hCV
        exact ⟨w, hC_sub hwC, hwUV⟩
      · have hC_sub_U : C ⊆ U := fun w hw =>
          (hC_cov hw).elim id fun hwV => False.elim (hCV ⟨w, hw, hwV⟩)
        rcases Set.mem_iUnion.mp hwVU₆ with ⟨s, hsW⟩
        rcases Set.mem_iUnion.mp hsW with ⟨hs, hball⟩
        have hball_sub : Metric.ball (γ_inv s) ρ₆ ⊆ U₆ := fun x hx =>
          Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hx⟩⟩
        obtain ⟨w, hwB, hwUV⟩ := (convex_ball (γ_inv s) ρ₆).isPreconnected U V hU hV
          (hball_sub.trans hU_cov)
          ⟨γ_inv s, Metric.mem_ball_self hρ₆_pos, hC_sub_U ⟨s, hs, rfl⟩⟩ ⟨wV, hball, hwVV⟩
        exact ⟨w, hball_sub hwB, hwUV⟩
    · have hC_sub_V : C ⊆ V := fun w hw =>
        (hC_cov hw).elim (fun hwU => False.elim (hCU ⟨w, hw, hwU⟩)) id
      rcases Set.mem_iUnion.mp hwUU₆ with ⟨s, hsW⟩
      rcases Set.mem_iUnion.mp hsW with ⟨hs, hball⟩
      have hball_sub : Metric.ball (γ_inv s) ρ₆ ⊆ U₆ := fun x hx =>
        Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hx⟩⟩
      obtain ⟨w, hwB, hwUV⟩ := (convex_ball (γ_inv s) ρ₆).isPreconnected U V hU hV
        (hball_sub.trans hU_cov)
        ⟨wU, hball, hwUU⟩ ⟨γ_inv s, Metric.mem_ball_self hρ₆_pos, hC_sub_V ⟨s, hs, rfl⟩⟩
      exact ⟨w, hball_sub hwB, hwUV⟩
  let U_zStar : Set (Fin 6 → ℂ) :=
    ⋃ c : { c : ℝ // 0 < c }, (fun W : Fin 6 → ℂ => (c.1 : ℂ) • W) '' U₆
  let h_inv_scale_homeo : ∀ c : ℝ, 0 < c → (Fin 6 → ℂ) ≃ₜ (Fin 6 → ℂ) := fun c hc =>
    { toFun := fun W => (c : ℂ) • W
      invFun := fun W => ((c⁻¹ : ℝ) : ℂ) • W
      left_inv := fun W => by
        dsimp only
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
      right_inv := fun W => by
        dsimp only
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
      continuous_toFun := continuous_id.const_smul (c : ℂ)
      continuous_invFun := continuous_id.const_smul ((c⁻¹ : ℝ) : ℂ) }
  have hUz_open : IsOpen U_zStar := isOpen_iUnion fun c =>
    (h_inv_scale_homeo c.1 c.2).isOpenMap U₆ hU₆_open
  have hUz_conn : IsConnected U_zStar := by
    let spine_inv : Set (Fin 6 → ℂ) := (fun c : ℝ => (c : ℂ) • γ_inv (1 / 2)) '' Set.Ioi (0 : ℝ)
    have hγ_half_U6 : γ_inv (1 / 2) ∈ U₆ :=
      Set.mem_iUnion.mpr ⟨1 / 2, Set.mem_iUnion.mpr ⟨⟨by norm_num, le_rfl⟩,
        Metric.mem_ball_self hρ₆_pos⟩⟩
    have hsp_pre : IsPreconnected spine_inv :=
      (convex_Ioi (0 : ℝ)).isPreconnected.image _
        ((Complex.continuous_ofReal.comp continuous_id).smul
          (continuous_const (y := γ_inv (1 / 2)))).continuousOn
    have hsp_sub : spine_inv ⊆ U_zStar := by
      rintro _ ⟨c, hc, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, γ_inv (1 / 2), hγ_half_U6, rfl⟩
    refine ⟨⟨γ_inv (1 / 2), Set.mem_iUnion.mpr ⟨⟨1, zero_lt_one⟩, γ_inv (1 / 2), hγ_half_U6,
      one_smul _ _⟩⟩, ?_⟩
    intro U V hU hV hcov ⟨wU, hwUUz, hwUU⟩ ⟨wV, hwVUz, hwVV⟩
    have hsp_cov : spine_inv ⊆ U ∪ V := fun w hw => hcov (hsp_sub hw)
    by_cases hSU : (spine_inv ∩ U).Nonempty
    · by_cases hSV : (spine_inv ∩ V).Nonempty
      · obtain ⟨w, hwS, hwUV⟩ := hsp_pre U V hU hV hsp_cov hSU hSV
        exact ⟨w, hsp_sub hwS, hwUV⟩
      · have h_sub_U : spine_inv ⊆ U := fun w hw =>
          (hsp_cov hw).elim id fun hwV => False.elim (hSV ⟨w, hw, hwV⟩)
        rcases Set.mem_iUnion.mp hwVUz with ⟨c, hwV_c⟩
        have hc_pre : IsPreconnected ((fun W => (c.1 : ℂ) • W) '' U₆) :=
          hU₆_conn.isPreconnected.image _ (continuous_id.const_smul (c.1 : ℂ)).continuousOn
        have hc_sub : (fun W => (c.1 : ℂ) • W) '' U₆ ⊆ U_zStar := fun W hW =>
          Set.mem_iUnion.mpr ⟨c, hW⟩
        obtain ⟨w, hw_c, hwUV⟩ := hc_pre U V hU hV (hc_sub.trans hcov)
          ⟨(c.1 : ℂ) • γ_inv (1 / 2), ⟨γ_inv (1 / 2), hγ_half_U6, rfl⟩, h_sub_U ⟨c.1, c.2, rfl⟩⟩
          ⟨wV, hwV_c, hwVV⟩
        exact ⟨w, hc_sub hw_c, hwUV⟩
    · have h_sub_V : spine_inv ⊆ V := fun w hw =>
        (hsp_cov hw).elim (fun hwU => False.elim (hSU ⟨w, hw, hwU⟩)) id
      rcases Set.mem_iUnion.mp hwUUz with ⟨c, hwU_c⟩
      have hc_pre : IsPreconnected ((fun W => (c.1 : ℂ) • W) '' U₆) :=
        hU₆_conn.isPreconnected.image _ (continuous_id.const_smul (c.1 : ℂ)).continuousOn
      have hc_sub : (fun W => (c.1 : ℂ) • W) '' U₆ ⊆ U_zStar := fun W hW =>
        Set.mem_iUnion.mpr ⟨c, hW⟩
      obtain ⟨w, hw_c, hwUV⟩ := hc_pre U V hU hV (hc_sub.trans hcov)
        ⟨wU, hwU_c, hwUU⟩
        ⟨(c.1 : ℂ) • γ_inv (1 / 2), ⟨γ_inv (1 / 2), hγ_half_U6, rfl⟩, h_sub_V ⟨c.1, c.2, rfl⟩⟩
      exact ⟨w, hc_sub hw_c, hwUV⟩
  have hUz_sub_sig : U_zStar ⊆ m4_sigma4Dom ∩ (m4_sigma4 ⁻¹' W_cone) := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨c, W, hW, rfl⟩
    obtain ⟨⟨hW_dom, hW_cfg⟩, _⟩ := hU₆_sub hW
    obtain ⟨h_c_dom, h_c_sig⟩ := m4_sigma4_pos_smul c.2 hW_dom
    refine ⟨h_c_dom, ?_⟩
    change m4_sigma4 ((c.1 : ℂ) • W) ∈ W_cone
    rw [h_c_sig]
    exact Set.mem_iUnion.mpr ⟨⟨Real.sqrt c.1, Real.sqrt_pos.mpr c.2⟩, m4_sigma4 W, hW_cfg, rfl⟩
  have hUz_S_norm : U_zStar ⊆ m4_S_norm := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨c, W, hW, rfl⟩
    exact m4_S_norm_pos_smul c.2 (hU₆_sub hW).2
  have hUz_cut : U_zStar ⊆ invariantCutDomain4 := by
    intro W hW k
    obtain ⟨hW_dom, hW_cfg⟩ := hUz_sub_sig hW
    have h_inv_eq : invariantMap4 (m4_sigma4 W) = W := m4_invariantMap4_sigma4 hW_dom
    have h_cut := hW_cone_cut hW_cfg
    rw [← h_inv_eq]
    rcases m4_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h_cut 0 1 (by decide)
    · exact h_cut 1 2 (by decide)
    · exact h_cut 2 3 (by decide)
    · exact h_cut 0 2 (by decide)
    · exact h_cut 1 3 (by decide)
    · exact h_cut 0 3 (by decide)
  have hUz_det : ∀ W ∈ U_zStar, gramDet4 W ≠ 0 := fun W hW =>
    m4_gramDet4_ne_zero_of_sigma4Dom (hUz_sub_sig hW).1
  have hUz_scale : ∀ {c : ℝ}, 0 < c → ∀ W ∈ U_zStar, (c : ℂ) • W ∈ U_zStar := by
    intro c hc x hx
    rcases Set.mem_iUnion.mp hx with ⟨d, W, hW, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨c * d.1, mul_pos hc d.2⟩, W, hW, ?_⟩
    rw [smul_smul, Complex.ofReal_mul]
  have hγ_half_mem : γ_inv (1 / 2) ∈ invariantPermutedTube4 ∩ U_zStar := by
    refine ⟨?_, Set.mem_iUnion.mpr ⟨⟨1, zero_lt_one⟩, γ_inv (1 / 2),
      Set.mem_iUnion.mpr ⟨1 / 2, Set.mem_iUnion.mpr ⟨⟨by norm_num, le_rfl⟩,
        Metric.mem_ball_self hρ₆_pos⟩⟩, one_smul _ _⟩⟩
    have hcfg : γ_cfg (1 / 2) ∈ B₀ :=
      ⟨(particleMixMap (1 / 2) zStar3, δ₀), ⟨⟨zStar3, Metric.mem_ball_self hr_pos, rfl⟩,
        hδ₀_mem⟩, rfl⟩
    exact ⟨γ_cfg (1 / 2), extended_tube_subset_permutedExtendedTube 4 (hB₀_sub_et hcfg), rfl⟩
  have hUz_hol : IsHolomorphicExtensionDomainC invariantPermutedTube4
      (invariantPermutedTube4 ∪ U_zStar) := by
    classical
    have hΩ_open : IsOpen (invariantPermutedTube4 ∪ U_zStar) :=
      isOpen_invariantPermutedTube4.union hUz_open
    have hΩ_conn : IsConnected (invariantPermutedTube4 ∪ U_zStar) :=
      IsConnected.union ⟨γ_inv (1 / 2), hγ_half_mem⟩ isConnected_invariantPermutedTube4 hUz_conn
    refine ⟨hΩ_open, hΩ_conn, Set.subset_union_left, fun f hf => ?_⟩
    have hf_cfg : DifferentiableOn ℂ (f ∘ invariantMap4) (permutedExtendedTube 4) :=
      hf.comp differentiable_invariantMap4.differentiableOn fun z hz => ⟨z, hz, rfl⟩
    obtain ⟨F_cfg, hF_cfg_diff, hF_cfg_eq⟩ := h_hol_cfg.2.2.2 (f ∘ invariantMap4) hf_cfg
    let G : (Fin 6 → ℂ) → ℂ := fun W =>
      if W ∈ invariantPermutedTube4 then f W else F_cfg (m4_sigma4 W)
    refine ⟨G, fun W hW => ?_, fun W hW => by dsimp only [G]; exact ite_eq_left hW⟩
    rcases hW with hW_pt | hW_Uz
    · have h_ev : G =ᶠ[𝓝 W] f :=
        Filter.eventually_of_mem (isOpen_invariantPermutedTube4.mem_nhds hW_pt)
          fun V hV => by dsimp only [G]; exact ite_eq_left hV
      exact ((hf.differentiableAt (isOpen_invariantPermutedTube4.mem_nhds
        hW_pt)).congr_of_eventuallyEq h_ev).differentiableWithinAt
    · obtain ⟨hW_dom, hW_cfg⟩ := hUz_sub_sig hW_Uz
      have h_eq_on_Uz : ∀ V ∈ U_zStar, G V = F_cfg (m4_sigma4 V) := by
        intro V hV_Uz
        by_cases hV_pt : V ∈ invariantPermutedTube4
        · obtain ⟨hV_dom, _⟩ := hUz_sub_sig hV_Uz
          have h_inv_eq : invariantMap4 (m4_sigma4 V) = V := m4_invariantMap4_sigma4 hV_dom
          have hz_pet : m4_sigma4 V ∈ permutedExtendedTube 4 := by
            rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
            change invariantMap4 (m4_sigma4 V) ∈ invariantPermutedTube4
            rwa [h_inv_eq]
          calc G V = f V := by dsimp only [G]; exact ite_eq_left hV_pt
            _ = (f ∘ invariantMap4) (m4_sigma4 V) := by
                change f V = f (invariantMap4 (m4_sigma4 V)); rw [h_inv_eq]
            _ = F_cfg (m4_sigma4 V) := (hF_cfg_eq hz_pet).symm
        · dsimp only [G]
          exact ite_eq_right hV_pt
      have h_ev : G =ᶠ[𝓝 W] (F_cfg ∘ m4_sigma4) :=
        Filter.eventually_of_mem (hUz_open.mem_nhds hW_Uz) h_eq_on_Uz
      have hF_at : DifferentiableAt ℂ F_cfg (m4_sigma4 W) :=
        hF_cfg_diff.differentiableAt (h_hol_cfg.1.mem_nhds (Or.inr hW_cfg))
      exact ((hF_at.comp W (m4_sigma4_diffAt hW_dom).1).congr_of_eventuallyEq
        h_ev).differentiableWithinAt
  have hWStar_mem : γ_inv 0 ∈ U_zStar :=
    Set.mem_iUnion.mpr ⟨⟨1, zero_lt_one⟩, γ_inv 0,
      Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨⟨le_rfl, by norm_num⟩,
        Metric.mem_ball_self hρ₆_pos⟩⟩, one_smul _ _⟩
  have hsub1_eq : subtupleInv4 1 (γ_inv 0) = invariantMap3 zStar3 := by
    have h_cyc : γ_cfg 0 ∘ cycTriple4 1 = ![zStar3 1, zStar3 2, zStar3 0] := by
      ext r μ
      rcases m4_fin3_cases r with rfl | rfl | rfl
      · change subdivEmbed 4 ε₀ (particleMixMap 0 zStar3) δ₀ 2 μ = zStar3 1 μ
        rw [m4_subdivEmbed4_two_pt, particleMixMap_zero]
      · change subdivEmbed 4 ε₀ (particleMixMap 0 zStar3) δ₀ 3 μ = zStar3 2 μ
        rw [m4_subdivEmbed4_three_pt, particleMixMap_zero]
      · change subdivEmbed 4 ε₀ (particleMixMap 0 zStar3) δ₀ 0 μ = zStar3 0 μ
        rw [m4_subdivEmbed4_zero_pt, particleMixMap_zero]
    dsimp [γ_inv]
    rw [← invariantMap3_cycTriple4 1 (γ_cfg 0), h_cyc, invariantMap3_zStar3_eq]
    ext k
    rcases m4_fin3_cases k with rfl | rfl | rfl <;>
    · first
        | rw [invariantMap3_apply_zero]
        | rw [invariantMap3_apply_one]
        | rw [invariantMap3_apply_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact zStar3_diff_sq (by decide)
  have h_w2 : γ_inv 0 2 = -32 + 60 * Complex.I := by
    have h := congrFun hsub1_eq 0
    rw [invariantMap3_zStar3_eq] at h
    exact h
  have h_w5 : γ_inv 0 5 = -32 + 60 * Complex.I := by
    have h := congrFun hsub1_eq 1
    rw [invariantMap3_zStar3_eq] at h
    exact h
  have h_w3 : γ_inv 0 3 = -32 + 60 * Complex.I := by
    have h := congrFun hsub1_eq 2
    rw [invariantMap3_zStar3_eq] at h
    exact h
  exact ⟨U_zStar, γ_inv 0, hUz_open, hUz_conn, hUz_S_norm, hUz_cut, hUz_det,
    hUz_scale, hUz_hol, hWStar_mem, h_w2, h_w3, h_w5, hsub1_eq⟩

private noncomputable def m4_U_zStar : Set (Fin 6 → ℂ) :=
  Classical.choose m4_exists_U_zStar_data

private noncomputable def m4_WStar : Fin 6 → ℂ :=
  Classical.choose (Classical.choose_spec m4_exists_U_zStar_data)

private lemma m4_U_zStar_spec :
    IsOpen m4_U_zStar ∧
    IsConnected m4_U_zStar ∧
    m4_U_zStar ⊆ m4_S_norm ∧
    m4_U_zStar ⊆ invariantCutDomain4 ∧
    (∀ W ∈ m4_U_zStar, gramDet4 W ≠ 0) ∧
    (∀ {c : ℝ}, 0 < c → ∀ W ∈ m4_U_zStar, (c : ℂ) • W ∈ m4_U_zStar) ∧
    IsHolomorphicExtensionDomainC invariantPermutedTube4 (invariantPermutedTube4 ∪ m4_U_zStar) ∧
    m4_WStar ∈ m4_U_zStar ∧
    m4_WStar 2 = -32 + 60 * Complex.I ∧
    m4_WStar 3 = -32 + 60 * Complex.I ∧
    m4_WStar 5 = -32 + 60 * Complex.I ∧
    subtupleInv4 1 m4_WStar = invariantMap3 zStar3 :=
  Classical.choose_spec (Classical.choose_spec m4_exists_U_zStar_data)

private lemma m4_act42_image_eq (g : Equiv.Perm (Fin 4) × Bool) (S : Set (Fin 6 → ℂ)) :
    m4_act42 g '' S =
      if g.2 then conjInv4 '' (permInv4 g.1 '' S) else permInv4 g.1 '' S := by
  ext W
  cases hb : g.2 <;> simp [m4_act42, hb, Set.mem_image]

private lemma m4_isOpen_act42_U (g : Equiv.Perm (Fin 4) × Bool) :
    IsOpen (m4_act42 g '' m4_U_zStar) := by
  have h1 : IsOpen (permInv4 g.1 '' m4_U_zStar) := by
    let H : (Fin 6 → ℂ) ≃ₜ (Fin 6 → ℂ) :=
      { toFun := permInv4 g.1
        invFun := permInv4 g.1⁻¹
        left_inv := permInv4_inv_cancel g.1
        right_inv := permInv4_cancel_inv g.1
        continuous_toFun := continuous_permInv4 g.1
        continuous_invFun := continuous_permInv4 g.1⁻¹ }
    exact H.isOpenMap m4_U_zStar m4_U_zStar_spec.1
  rw [m4_act42_image_eq]
  cases g.2
  · exact h1
  · exact isOpenMap_conjInv4 _ h1

private lemma m4_act42_image_hol (g : Equiv.Perm (Fin 4) × Bool) :
    IsHolomorphicExtensionDomainC invariantPermutedTube4
      (invariantPermutedTube4 ∪ m4_act42 g '' m4_U_zStar) := by
  have h1 := isHolomorphicExtensionDomainC_permInv4_invariantPermutedTube4 g.1
    m4_U_zStar_spec.2.2.2.2.2.2.1
  have himg1 : permInv4 g.1 '' (invariantPermutedTube4 ∪ m4_U_zStar) =
      invariantPermutedTube4 ∪ permInv4 g.1 '' m4_U_zStar := by
    rw [Set.image_union]
    congr 1
    ext W
    constructor
    · rintro ⟨V, hV, rfl⟩; exact invariantPermutedTube4_perm_invariant g.1 hV
    · intro hW; exact ⟨permInv4 g.1⁻¹ W, invariantPermutedTube4_perm_invariant g.1⁻¹ hW,
        permInv4_cancel_inv g.1 W⟩
  rw [himg1] at h1
  rw [m4_act42_image_eq]
  cases g.2
  · exact h1
  · have h2 := isHolomorphicExtensionDomainC_conjInv4 isOpen_invariantPermutedTube4
      (fun _ hW => invariantPermutedTube4_conj_invariant hW) h1
    have himg2 : conjInv4 '' (invariantPermutedTube4 ∪ permInv4 g.1 '' m4_U_zStar) =
        invariantPermutedTube4 ∪ conjInv4 '' (permInv4 g.1 '' m4_U_zStar) := by
      rw [Set.image_union]
      congr 1
      ext W
      constructor
      · rintro ⟨V, hV, rfl⟩; exact invariantPermutedTube4_conj_invariant hV
      · intro hW; exact ⟨conjInv4 W, invariantPermutedTube4_conj_invariant hW,
          conjInv4_conjInv4 W⟩
    rwa [himg2] at h2

private lemma m4_act42_branches_pairwise_disjoint :
    Pairwise fun g₁ g₂ : Equiv.Perm (Fin 4) × Bool =>
      Disjoint (m4_act42 g₁ '' m4_U_zStar) (m4_act42 g₂ '' m4_U_zStar) := by
  intro ⟨π₁, b₁⟩ ⟨π₂, b₂⟩ hne
  rw [Set.disjoint_left]
  rintro W ⟨V₁, hV₁, hW₁⟩ ⟨V₂, hV₂, hW₂⟩
  let π : Equiv.Perm (Fin 4) := π₁ * π₂⁻¹
  let b : Bool := xor b₁ b₂
  have hact_eq : m4_act42 (π, b) V₁ = V₂ := by
    have heq_raw : m4_act42 (π₁, b₁) V₁ = m4_act42 (π₂, b₂) V₂ := hW₁.trans hW₂.symm
    have hperm_part : permInv4 π₂⁻¹ (permInv4 π₁ V₁) = permInv4 π V₁ := by
      dsimp [π]; rw [permInv4_mul]
    have hV2_inv : V₂ = (if b₂ then conjInv4 (permInv4 π₂⁻¹ (m4_act42 (π₂, b₂) V₂))
        else permInv4 π₂⁻¹ (m4_act42 (π₂, b₂) V₂)) := by
      dsimp [m4_act42]
      cases b₂
      · simp [permInv4_inv_cancel]
      · simp [permInv4_conjInv4, conjInv4_conjInv4, permInv4_inv_cancel]
    rw [hV2_inv, ← heq_raw]
    dsimp [m4_act42]
    cases b₁ <;> cases b₂
    · have hb : b = false := rfl
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ← hperm_part]
    · have hb : b = true := rfl
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ← hperm_part]
    · have hb : b = true := rfl
      simp only [hb, ↓reduceIte, Bool.false_eq_true, ↓reduceIte, permInv4_conjInv4, hperm_part]
    · have hb : b = false := rfl
      simp only [hb, ↓reduceIte, Bool.false_eq_true, permInv4_conjInv4, conjInv4_conjInv4,
        hperm_part]
  have h12 := m4_act42_eq_of_S_norm (m4_U_zStar_spec.2.2.1 hV₁)
    (hact_eq ▸ m4_U_zStar_spec.2.2.1 hV₂)
  have hπ_eq : π₁ = π₂ := mul_inv_eq_one.mp h12.1
  have hb_eq : b₁ = b₂ := by
    have hxor := h12.2
    cases b₁ <;> cases b₂ <;> simp_all [b]
  exact hne (Prod.ext hπ_eq hb_eq)

private lemma m4_act42_disjoint_realDiff (g : Equiv.Perm (Fin 4) × Bool) :
    Disjoint (m4_act42 g '' m4_U_zStar) (m4RealSpacelikeDomain4 \ invariantPermutedTube4) := by
  rw [Set.disjoint_left]
  rintro W ⟨V, hV, rfl⟩ hreal
  have hS := m4_U_zStar_spec.2.2.1 hV
  have hcone := (m4RealSpacelikeDomain4_diff_PET4_props hreal).1 (permPairIdx4 g.1⁻¹ 5)
  have hidx : permPairIdx4 g.1 (permPairIdx4 g.1⁻¹ 5) = 5 := by
    simpa using m4_permPairIdx4_cancel_inv g.1⁻¹ 5
  have hval : m4_act42 g V (permPairIdx4 g.1⁻¹ 5) =
      if g.2 then starRingEnd ℂ (V 5) else V 5 := by
    dsimp [m4_act42]
    cases g.2
    · simp only [Bool.false_eq_true, ↓reduceIte, permInv4, hidx]
    · simp only [↓reduceIte, permInv4, conjInv4, conjVecC, hidx]
  have habs5 : |(V 5).re| < (V 5).im := hS.2.2.2.2
  have him5 : 0 < (V 5).im := hS.2.2.2.1
  have h_abs_eq : |(m4_act42 g V (permPairIdx4 g.1⁻¹ 5)).re| <
      |(m4_act42 g V (permPairIdx4 g.1⁻¹ 5)).im| := by
    rw [hval]
    cases g.2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rwa [abs_of_pos him5]
    · simp only [↓reduceIte, Complex.conj_re, Complex.conj_im, abs_neg]
      rwa [abs_of_pos him5]
  linarith [hcone.2, abs_nonneg (m4_act42 g V (permPairIdx4 g.1⁻¹ 5)).re]

def m4InvExtDomain4 : Set (Fin 6 → ℂ) :=
  m4RealSpacelikeDomain4 ∪ ⋃ g : Equiv.Perm (Fin 4) × Bool, m4_act42 g '' m4_U_zStar

def m4ConfigExtDomain4 : Set (Fin 4 → Fin 4 → ℂ) :=
  invariantMap4 ⁻¹' m4InvExtDomain4

theorem isHolomorphicExtensionDomainC_m4InvExtDomain4 :
    IsHolomorphicExtensionDomainC invariantPermutedTube4 m4InvExtDomain4 := by
  have h_real_hol := isHolomorphicExtensionDomainC_PET4_m4RealSpacelikeDomain4
  have h_lift : ∀ g : Equiv.Perm (Fin 4) × Bool,
      IsHolomorphicExtensionDomainC m4RealSpacelikeDomain4
        (m4RealSpacelikeDomain4 ∪ m4_act42 g '' m4_U_zStar) := fun g =>
    m4_lift_superset isConnected_invariantPermutedTube4.nonempty
      isOpen_m4RealSpacelikeDomain4 isConnected_m4RealSpacelikeDomain4
      h_real_hol.2.2.1 (m4_act42_disjoint_realDiff g) (m4_act42_image_hol g)
  have h_ext_real := m4_union_iUnion_disjoint_branches isOpen_m4RealSpacelikeDomain4
    isConnected_m4RealSpacelikeDomain4 m4_isOpen_act42_U m4_act42_branches_pairwise_disjoint h_lift
  exact isHolomorphicExtensionDomainC_trans h_real_hol h_ext_real

theorem isAnalyticExtensionDomainC_m4InvExtDomain4 :
    IsAnalyticExtensionDomainC invariantPermutedTube4 m4InvExtDomain4 :=
  (isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC
    isOpen_invariantPermutedTube4).mpr isHolomorphicExtensionDomainC_m4InvExtDomain4

theorem isOpen_m4InvExtDomain4 : IsOpen m4InvExtDomain4 :=
  isHolomorphicExtensionDomainC_m4InvExtDomain4.1

theorem isConnected_m4InvExtDomain4 : IsConnected m4InvExtDomain4 :=
  isHolomorphicExtensionDomainC_m4InvExtDomain4.2.1

theorem m4InvExtDomain4_subset_invariantCutDomain4 :
    m4InvExtDomain4 ⊆ invariantCutDomain4 := by
  refine Set.union_subset m4RealSpacelikeDomain4_subset_invariantCutDomain4
    (Set.iUnion_subset fun g => ?_)
  rintro _ ⟨V, hV, rfl⟩
  have hV_cut := m4_U_zStar_spec.2.2.2.1 hV
  have hp_cut := m4_invariantCutDomain4_perm_invariant g.1 hV_cut
  dsimp [m4_act42]
  cases g.2
  · exact hp_cut
  · exact invariantCutDomain4_conj_invariant hp_cut

theorem m4InvExtDomain4_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m4InvExtDomain4) : permInv4 π W ∈ m4InvExtDomain4 := by
  rcases hW with hreal | hcone
  · exact Or.inl (m4RealSpacelikeDomain4_perm_invariant π hreal)
  · rcases Set.mem_iUnion.mp hcone with ⟨⟨σ, b⟩, V, hV, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨(σ * π, b), V, hV, ?_⟩)
    dsimp [m4_act42]
    cases b
    · simp [permInv4_mul]
    · simp [permInv4_conjInv4, permInv4_mul]

theorem m4InvExtDomain4_conj_invariant {W : Fin 6 → ℂ}
    (hW : W ∈ m4InvExtDomain4) : conjInv4 W ∈ m4InvExtDomain4 := by
  rcases hW with hreal | hcone
  · exact Or.inl (m4RealSpacelikeDomain4_conj_invariant hreal)
  · rcases Set.mem_iUnion.mp hcone with ⟨⟨σ, b⟩, V, hV, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨(σ, !b), V, hV, ?_⟩)
    dsimp [m4_act42]
    cases b
    · simp
    · simp [conjInv4_conjInv4]

theorem m4InvExtDomain4_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 6 → ℂ}
    (hW : W ∈ m4InvExtDomain4) : (c : ℂ) • W ∈ m4InvExtDomain4 := by
  rcases hW with hreal | hcone
  · exact Or.inl (m4RealSpacelikeDomain4_scale_invariant hc hreal)
  · rcases Set.mem_iUnion.mp hcone with ⟨⟨σ, b⟩, V, hV, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨(σ, b), (c : ℂ) • V, m4_U_zStar_spec.2.2.2.2.2.1 hc V hV,
      ?_⟩)
    cases b
    · simp only [m4_act42, Bool.false_eq_true, ↓reduceIte]
      ext k; rfl
    · simp only [m4_act42, ↓reduceIte]
      have h_eq : permInv4 σ ((c : ℂ) • V) = (c : ℂ) • permInv4 σ V := rfl
      rw [h_eq, m4_conjInv4_real_smul]

theorem realSpacelikeInv4_subset_m4InvExtDomain4 :
    realSpacelikeInv4 ⊆ m4InvExtDomain4 :=
  realSpacelikeInv4_subset_m4RealSpacelikeDomain4.trans Set.subset_union_left

theorem symOppNeg4_mem_m4InvExtDomain4 {c : ℝ} (hc : 0 < c) :
    symOppNeg4 c ∈ m4InvExtDomain4 :=
  Or.inl (symOppNeg4_mem_m4RealSpacelikeDomain4 hc)

theorem exists_w5Phase4_mem_m4InvExtDomain4_diff_closure :
    ∃ δ > 0, ∀ α ∈ Set.Ioo (-δ) 0,
      w5Phase4 α ∈ m4InvExtDomain4 ∩ (threeSubtupleInv4 \ closure invariantPermutedTube4) := by
  have h0_mem : w5Phase4 0 ∈ m4RealSpacelikeDomain4 := by
    rw [← symOppNeg4_five_eq_w5Phase4_zero]
    exact symOppNeg4_mem_m4RealSpacelikeDomain4 (by norm_num)
  have hcont : Continuous w5Phase4 := by
    unfold w5Phase4
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const))).smul
      continuous_const
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_m4RealSpacelikeDomain4.preimage hcont) 0 h0_mem
  let δ : ℝ := min δ₁ (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (half_pos Real.pi_pos)
  refine ⟨δ, hδ_pos, fun α hα => ?_⟩
  have hα_ball : α ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hα.1,
      hα.2.trans hδ₁_pos⟩
  have hα_neg_pi_half : -(Real.pi / 2) < α :=
    lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hα.1
  have hα_neg_pi : -Real.pi < α := lt_trans (by linarith [Real.pi_pos]) hα_neg_pi_half
  have hα_lt_pi : α < Real.pi := hα.2.trans Real.pi_pos
  exact ⟨Or.inl (hδ₁_sub hα_ball),
    w5Phase4_mem_threeSubtupleInv4 hα_neg_pi hα_lt_pi,
    w5Phase4_notMem_closure_invariantPermutedTube4 hα_neg_pi_half hα.2⟩

private lemma m4_WStar_mem_m4InvExtDomain4 : m4_WStar ∈ m4InvExtDomain4 :=
  Or.inr (Set.mem_iUnion.mpr ⟨(1, false), m4_WStar, m4_U_zStar_spec.2.2.2.2.2.2.2.1, by
    simp [m4_act42, permInv4_one]⟩)

private lemma m4_notMem_closure_threeSubtuple_of_subtuple {m : Fin 4} {W : Fin 6 → ℂ}
    (hm : subtupleInv4 m W ∉ closure invariantPermutedTube3) :
    W ∉ closure threeSubtupleInv4 := by
  intro hcl
  have hcl_sub : closure threeSubtupleInv4 ⊆ subtupleInv4 m ⁻¹' closure invariantPermutedTube3 :=
    (isClosed_closure.preimage (continuous_subtupleInv4 m)).closure_subset_iff.mpr
      fun V hV => subset_closure (hV m)
  exact hm (hcl_sub hcl)

theorem exists_m4_beyond_closure_threeSubtuple_all_subtuples :
    ∀ m : Fin 4, ∃ W ∈ m4InvExtDomain4,
      W ∉ closure threeSubtupleInv4 ∧ subtupleInv4 m W ∉ closure invariantPermutedTube3 := by
  intro m
  let π : Equiv.Perm (Fin 4) := Equiv.swap 1 m
  let W : Fin 6 → ℂ := permInv4 π m4_WStar
  have hW_mem : W ∈ m4InvExtDomain4 := m4InvExtDomain4_perm_invariant π m4_WStar_mem_m4InvExtDomain4
  have h2 := m4_U_zStar_spec.2.2.2.2.2.2.2.2.1
  have h3 := m4_U_zStar_spec.2.2.2.2.2.2.2.2.2.1
  have h5 := m4_U_zStar_spec.2.2.2.2.2.2.2.2.2.2.1
  have hsub : subtupleInv4 m W = invariantMap3 zStar3 := by
    rw [invariantMap3_zStar3_eq]
    dsimp [W, π]
    fin_cases m
    · ext k
      rcases m4_fin3_cases k with rfl | rfl | rfl
      · change m4_WStar (permPairIdx4 (Equiv.swap 1 0) 1) = _
        rw [show permPairIdx4 (Equiv.swap 1 0) 1 = 3 by decide]; exact h3
      · change m4_WStar (permPairIdx4 (Equiv.swap 1 0) 2) = _
        rw [show permPairIdx4 (Equiv.swap 1 0) 2 = 2 by decide]; exact h2
      · change m4_WStar (permPairIdx4 (Equiv.swap 1 0) 4) = _
        rw [show permPairIdx4 (Equiv.swap 1 0) 4 = 5 by decide]; exact h5
    · change subtupleInv4 1 (permInv4 (Equiv.swap 1 1) m4_WStar) = _
      rw [Equiv.swap_self]
      change subtupleInv4 1 (permInv4 1 m4_WStar) = _
      rw [permInv4_one, ← invariantMap3_zStar3_eq]
      exact m4_U_zStar_spec.2.2.2.2.2.2.2.2.2.2.2
    · ext k
      rcases m4_fin3_cases k with rfl | rfl | rfl
      · change m4_WStar (permPairIdx4 (Equiv.swap 1 2) 5) = _
        rw [show permPairIdx4 (Equiv.swap 1 2) 5 = 5 by decide]; exact h5
      · change m4_WStar (permPairIdx4 (Equiv.swap 1 2) 0) = _
        rw [show permPairIdx4 (Equiv.swap 1 2) 0 = 3 by decide]; exact h3
      · change m4_WStar (permPairIdx4 (Equiv.swap 1 2) 4) = _
        rw [show permPairIdx4 (Equiv.swap 1 2) 4 = 2 by decide]; exact h2
    · ext k
      rcases m4_fin3_cases k with rfl | rfl | rfl
      · change m4_WStar (permPairIdx4 (Equiv.swap 1 3) 0) = _
        rw [show permPairIdx4 (Equiv.swap 1 3) 0 = 5 by decide]; exact h5
      · change m4_WStar (permPairIdx4 (Equiv.swap 1 3) 1) = _
        rw [show permPairIdx4 (Equiv.swap 1 3) 1 = 2 by decide]; exact h2
      · change m4_WStar (permPairIdx4 (Equiv.swap 1 3) 3) = _
        rw [show permPairIdx4 (Equiv.swap 1 3) 3 = 3 by decide]; exact h3
  have h_not3 : subtupleInv4 m W ∉ closure invariantPermutedTube3 := by
    rw [hsub]
    exact invariantMap3_zStar3_mem_kallenWightmanDomain3_diff_closure.2
  exact ⟨W, hW_mem, m4_notMem_closure_threeSubtuple_of_subtuple h_not3, h_not3⟩

theorem m4InvExtDomain4_gramDet4_ne_zero_of_notMem_pet {W : Fin 6 → ℂ}
    (hW : W ∈ m4InvExtDomain4) (hnot : W ∉ invariantPermutedTube4) : gramDet4 W ≠ 0 := by
  rcases hW with hreal | hcone
  · have hpos := (m4RealSpacelikeDomain4_diff_PET4_props ⟨hreal, hnot⟩).2
    intro h0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · rcases Set.mem_iUnion.mp hcone with ⟨⟨π, b⟩, V, hV, rfl⟩
    have hV_ne := m4_U_zStar_spec.2.2.2.2.1 V hV
    dsimp [m4_act42]
    cases b
    · simpa [gramDet4_permInv4] using hV_ne
    · simp only [↓reduceIte, gramDet4_conjInv4, gramDet4_permInv4]
      exact (map_ne_zero (starRingEnd ℂ)).mpr hV_ne

theorem tetThreeQuarterPi4_notMem_m4InvExtDomain4 :
    (fun _ : Fin 6 => -Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)) ∉
      m4InvExtDomain4 := by
  let W_tet : Fin 6 → ℂ :=
    fun _ => -Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  have h_re_pos : ∀ k : Fin 6, 0 < (W_tet k).re := fun k => by
    have harg : ((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + -((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hexp : W_tet k = Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
      dsimp [W_tet]
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, neg_neg]
      congr 1
    rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnorm1 : ∀ k : Fin 6, ‖W_tet k‖ = 1 := fun k => by
    dsimp [W_tet]; rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
  have h_not_pet : W_tet ∉ invariantPermutedTube4 := by
    intro hpet
    have h3 : subtupleInv4 0 W_tet ∈ invariantPermutedTube3 :=
      invariantPermutedTube4_subset_threeSubtupleInv4 hpet 0
    have h_eq : subtupleInv4 0 W_tet =
        fun _ : Fin 3 => -Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
      ext j; rcases m4_fin3_cases j with rfl | rfl | rfl <;> rfl
    rw [h_eq, mem_invariantPermutedTube3_equilateral_iff] at h3
    have hca : cutArg (-Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
        3 * Real.pi / 4 := by
      dsimp [cutArg]
      rw [neg_neg, Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hca] at h3
    have hlt := h3.2
    rw [abs_of_pos (by linarith [Real.pi_pos])] at hlt
    linarith [Real.pi_pos]
  rintro (hreal | hcone)
  · have hneg := (m4RealSpacelikeDomain4_diff_PET4_props ⟨hreal, h_not_pet⟩).1 0
    linarith [h_re_pos 0, hneg.1]
  · rcases Set.mem_iUnion.mp hcone with ⟨g, V, hV, hV_eq⟩
    have hS := m4_U_zStar_spec.2.2.1 hV
    have hlt : ‖V 0‖ < ‖V 1‖ := by linarith [hS.1, norm_nonneg (V 0)]
    have hn0 : ‖m4_act42 g V (permPairIdx4 g.1⁻¹ 0)‖ = ‖V 0‖ := by
      rw [m4_act42_norm]
      rw [show permPairIdx4 g.1 (permPairIdx4 g.1⁻¹ 0) = 0 by
        simpa using m4_permPairIdx4_cancel_inv g.1⁻¹ 0]
    have hn1 : ‖m4_act42 g V (permPairIdx4 g.1⁻¹ 1)‖ = ‖V 1‖ := by
      rw [m4_act42_norm]
      rw [show permPairIdx4 g.1 (permPairIdx4 g.1⁻¹ 1) = 1 by
        simpa using m4_permPairIdx4_cancel_inv g.1⁻¹ 1]
    have hn0_eq : m4_act42 g V (permPairIdx4 g.1⁻¹ 0) = W_tet (permPairIdx4 g.1⁻¹ 0) :=
      congrFun hV_eq _
    have hn1_eq : m4_act42 g V (permPairIdx4 g.1⁻¹ 1) = W_tet (permPairIdx4 g.1⁻¹ 1) :=
      congrFun hV_eq _
    rw [hn0_eq, hnorm1 (permPairIdx4 g.1⁻¹ 0)] at hn0
    rw [hn1_eq, hnorm1 (permPairIdx4 g.1⁻¹ 1)] at hn1
    linarith

theorem m4InvExtDomain4_diff_PET4_cone_or_gtIm {W : Fin 6 → ℂ}
    (hW : W ∈ m4InvExtDomain4 \ invariantPermutedTube4) :
    ((∀ k : Fin 6, (W k).re < 0 ∧ |(W k).im| < (1 / 8 : ℝ) * |(W k).re|) ∧
      0 < (gramDet4 W).re) ∨
    (∃ k : Fin 6, |(W k).re| < |(W k).im|) := by
  rcases hW.1 with hreal | hcone
  · exact Or.inl (m4RealSpacelikeDomain4_diff_PET4_props ⟨hreal, hW.2⟩)
  · rcases Set.mem_iUnion.mp hcone with ⟨g, V, hV, rfl⟩
    have hS := m4_U_zStar_spec.2.2.1 hV
    refine Or.inr ⟨permPairIdx4 g.1⁻¹ 5, ?_⟩
    have hidx : permPairIdx4 g.1 (permPairIdx4 g.1⁻¹ 5) = 5 := by
      simpa using m4_permPairIdx4_cancel_inv g.1⁻¹ 5
    have hval : m4_act42 g V (permPairIdx4 g.1⁻¹ 5) =
        if g.2 then starRingEnd ℂ (V 5) else V 5 := by
      dsimp [m4_act42]
      cases g.2 <;> simp [permInv4, conjInv4, conjVecC, hidx]
    rw [hval]
    cases g.2
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_of_pos hS.2.2.2.1]
      exact hS.2.2.2.2
    · simp only [↓reduceIte, Complex.conj_re, Complex.conj_im, abs_neg, abs_of_pos hS.2.2.2.1]
      exact hS.2.2.2.2

theorem m4InvExtDomain4_diff_PET4_cone_or_normGap {W : Fin 6 → ℂ}
    (hW : W ∈ m4InvExtDomain4 \ invariantPermutedTube4) :
    ((∀ k : Fin 6, (W k).re < 0 ∧ |(W k).im| < (1 / 8 : ℝ) * |(W k).re|) ∧
      0 < (gramDet4 W).re) ∨
    (∃ i j : Fin 6, 2 * ‖W i‖ < ‖W j‖) := by
  rcases hW.1 with hreal | hcone
  · exact Or.inl (m4RealSpacelikeDomain4_diff_PET4_props ⟨hreal, hW.2⟩)
  · rcases Set.mem_iUnion.mp hcone with ⟨g, V, hV, hV_eq⟩
    have hS := m4_U_zStar_spec.2.2.1 hV
    refine Or.inr ⟨permPairIdx4 g.1⁻¹ 0, permPairIdx4 g.1⁻¹ 1, ?_⟩
    have hn0 : ‖m4_act42 g V (permPairIdx4 g.1⁻¹ 0)‖ = ‖V 0‖ := by
      rw [m4_act42_norm]
      rw [show permPairIdx4 g.1 (permPairIdx4 g.1⁻¹ 0) = 0 by
        simpa using m4_permPairIdx4_cancel_inv g.1⁻¹ 0]
    have hn1 : ‖m4_act42 g V (permPairIdx4 g.1⁻¹ 1)‖ = ‖V 1‖ := by
      rw [m4_act42_norm]
      rw [show permPairIdx4 g.1 (permPairIdx4 g.1⁻¹ 1) = 1 by
        simpa using m4_permPairIdx4_cancel_inv g.1⁻¹ 1]
    have h0_eq : m4_act42 g V (permPairIdx4 g.1⁻¹ 0) = W (permPairIdx4 g.1⁻¹ 0) := congrFun hV_eq _
    have h1_eq : m4_act42 g V (permPairIdx4 g.1⁻¹ 1) = W (permPairIdx4 g.1⁻¹ 1) := congrFun hV_eq _
    rw [← h0_eq, ← h1_eq, hn0, hn1]
    exact hS.1

theorem exists_m4_crossing_orbit24 :
    ∃ W : Fin 6 → ℂ,
      W ∈ m4InvExtDomain4 ∧
      W ∉ closure threeSubtupleInv4 ∧
      (∀ π : Equiv.Perm (Fin 4),
        permInv4 π W ∈ m4InvExtDomain4 ∧ permInv4 π W ∉ closure threeSubtupleInv4) ∧
      Function.Injective (fun π : Equiv.Perm (Fin 4) => permInv4 π W) := by
  have hW_mem := m4_WStar_mem_m4InvExtDomain4
  have hsub1_not : subtupleInv4 1 m4_WStar ∉ closure invariantPermutedTube3 := by
    rw [m4_U_zStar_spec.2.2.2.2.2.2.2.2.2.2.2]
    exact invariantMap3_zStar3_mem_kallenWightmanDomain3_diff_closure.2
  have hW_not_cl : m4_WStar ∉ closure threeSubtupleInv4 :=
    m4_notMem_closure_threeSubtuple_of_subtuple hsub1_not
  have h_all_perm : ∀ π : Equiv.Perm (Fin 4),
      permInv4 π m4_WStar ∈ m4InvExtDomain4 ∧ permInv4 π m4_WStar ∉ closure threeSubtupleInv4 := by
    intro π
    refine ⟨m4InvExtDomain4_perm_invariant π hW_mem, fun hcl => ?_⟩
    have hcont : Continuous (permInv4 π⁻¹) := continuous_permInv4 π⁻¹
    have himg : permInv4 π⁻¹ '' threeSubtupleInv4 ⊆ threeSubtupleInv4 := by
      rintro _ ⟨V, hV, rfl⟩
      obtain ⟨z, hz⟩ := surjective_invariantMap4 V
      have hts : z ∈ threeSubtupleTube4 := by
        rw [threeSubtupleTube4_eq_preimage_threeSubtupleInv4]
        simpa [hz] using hV
      let σ : Equiv.Perm (Fin 4) := π⁻¹
      have hts_perm : (z ∘ σ) ∈ threeSubtupleTube4 := by
        intro ψ hψ
        have hcomp : (z ∘ σ) ∘ ψ = z ∘ (σ ∘ ψ) := rfl
        rw [hcomp]
        exact hts (σ ∘ ψ) (σ.injective.comp hψ)
      rw [threeSubtupleTube4_eq_preimage_threeSubtupleInv4, Set.mem_preimage, invariantMap4_perm,
        hz] at hts_perm
      exact hts_perm
    have hcl_sub : permInv4 π⁻¹ '' closure threeSubtupleInv4 ⊆ closure threeSubtupleInv4 :=
      (image_closure_subset_closure_image hcont).trans
        (closure_minimal (himg.trans subset_closure) isClosed_closure)
    have hmem := hcl_sub ⟨permInv4 π m4_WStar, hcl, rfl⟩
    rw [permInv4_inv_cancel] at hmem
    exact hW_not_cl hmem
  have h_inj : Function.Injective (fun π : Equiv.Perm (Fin 4) => permInv4 π m4_WStar) := by
    intro π₁ π₂ heq
    have h_act : m4_act42 (π₁ * π₂⁻¹, false) m4_WStar = m4_WStar := by
      dsimp [m4_act42]
      rw [permInv4_mul]
      have h2 := congrArg (permInv4 π₂⁻¹) heq
      simpa [permInv4_inv_cancel] using h2
    have hS := m4_U_zStar_spec.2.2.1 m4_U_zStar_spec.2.2.2.2.2.2.2.1
    have h1 := (m4_act42_eq_of_S_norm hS (h_act ▸ hS)).1
    exact mul_inv_eq_one.mp h1
  exact ⟨m4_WStar, hW_mem, hW_not_cl, h_all_perm, h_inj⟩

theorem isOpen_m4ConfigExtDomain4 : IsOpen m4ConfigExtDomain4 :=
  isOpen_m4InvExtDomain4.preimage continuous_invariantMap4

theorem isConnected_m4ConfigExtDomain4 : IsConnected m4ConfigExtDomain4 :=
  isConnected_preimage_invariantMap4 isOpen_m4InvExtDomain4 isConnected_m4InvExtDomain4
    m4InvExtDomain4_subset_invariantCutDomain4

theorem totallySpacelike4_subset_m4ConfigExtDomain4 :
    coeReal 4 '' totallySpacelike4 ⊆ m4ConfigExtDomain4 := by
  rintro _ ⟨x, hx, rfl⟩
  exact realSpacelikeInv4_subset_m4InvExtDomain4 ⟨coeReal 4 x, ⟨x, hx, rfl⟩, rfl⟩

theorem m4ConfigExtDomain4_add_const (c : Fin 4 → ℂ) {z : Fin 4 → Fin 4 → ℂ}
    (hz : z ∈ m4ConfigExtDomain4) : (fun i => z i + c) ∈ m4ConfigExtDomain4 := by
  change invariantMap4 (fun i => z i + c) ∈ m4InvExtDomain4
  rwa [invariantMap4_add_const]

theorem m4ConfigExtDomain4_lorentz_invariant (Λ : SpecialSpecialComplexLorentzGroup)
    {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ m4ConfigExtDomain4) :
    (Λ • z) ∈ m4ConfigExtDomain4 := by
  change invariantMap4 (Λ • z) ∈ m4InvExtDomain4
  rwa [invariantMap4_lorentz_invariant]

theorem m4ConfigExtDomain4_perm_invariant (π : Equiv.Perm (Fin 4))
    {z : Fin 4 → Fin 4 → ℂ} (hz : z ∈ m4ConfigExtDomain4) :
    (z ∘ π) ∈ m4ConfigExtDomain4 := by
  change invariantMap4 (z ∘ π) ∈ m4InvExtDomain4
  rw [invariantMap4_perm]
  exact m4InvExtDomain4_perm_invariant π hz

theorem m4_track4B_symmetricDomain :
    IsOpen m4InvExtDomain4 ∧
    IsConnected m4InvExtDomain4 ∧
    IsHolomorphicExtensionDomainC invariantPermutedTube4 m4InvExtDomain4 ∧
    IsAnalyticExtensionDomainC invariantPermutedTube4 m4InvExtDomain4 ∧
    m4InvExtDomain4 ⊆ invariantCutDomain4 ∧
    (∀ (π : Equiv.Perm (Fin 4)), ∀ W ∈ m4InvExtDomain4, permInv4 π W ∈ m4InvExtDomain4) ∧
    (∀ W ∈ m4InvExtDomain4, conjInv4 W ∈ m4InvExtDomain4) ∧
    (∀ {c : ℝ}, 0 < c → ∀ W ∈ m4InvExtDomain4, (c : ℂ) • W ∈ m4InvExtDomain4) ∧
    realSpacelikeInv4 ⊆ m4InvExtDomain4 ∧
    (∀ {c : ℝ}, 0 < c → symOppNeg4 c ∈ m4InvExtDomain4) ∧
    (∃ δ > 0, ∀ α ∈ Set.Ioo (-δ) 0,
      w5Phase4 α ∈ m4InvExtDomain4 ∩ (threeSubtupleInv4 \ closure invariantPermutedTube4)) ∧
    (∀ m : Fin 4, ∃ W ∈ m4InvExtDomain4,
      W ∉ closure threeSubtupleInv4 ∧ subtupleInv4 m W ∉ closure invariantPermutedTube3) ∧
    (∀ W ∈ m4InvExtDomain4, W ∉ invariantPermutedTube4 → gramDet4 W ≠ 0) ∧
    ((fun _ : Fin 6 => -Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)) ∉
      m4InvExtDomain4) ∧
    (∃ W : Fin 6 → ℂ,
      W ∈ m4InvExtDomain4 ∧
      W ∉ closure threeSubtupleInv4 ∧
      (∀ π : Equiv.Perm (Fin 4),
        permInv4 π W ∈ m4InvExtDomain4 ∧ permInv4 π W ∉ closure threeSubtupleInv4) ∧
      Function.Injective (fun π : Equiv.Perm (Fin 4) => permInv4 π W)) ∧
    IsOpen m4ConfigExtDomain4 ∧
    IsConnected m4ConfigExtDomain4 ∧
    coeReal 4 '' totallySpacelike4 ⊆ m4ConfigExtDomain4 ∧
    (∀ (c : Fin 4 → ℂ), ∀ z ∈ m4ConfigExtDomain4, (fun i => z i + c) ∈ m4ConfigExtDomain4) ∧
    (∀ (Λ : SpecialSpecialComplexLorentzGroup), ∀ z ∈ m4ConfigExtDomain4,
      (Λ • z) ∈ m4ConfigExtDomain4) ∧
    (∀ (π : Equiv.Perm (Fin 4)), ∀ z ∈ m4ConfigExtDomain4, (z ∘ π) ∈ m4ConfigExtDomain4) ∧
    (∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
      ∀ (E : TubeExtension W), TubeCovariant trivialRep E → TubeTranslationInvariant E →
        ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
        ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
          DifferentiableOn ℂ F m4ConfigExtDomain4 ∧
          AnalyticOnNhd ℂ F m4ConfigExtDomain4 ∧
          IsComplexPoincareInvariantOn 4 m4ConfigExtDomain4 F ∧
          Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
            (permutedExtendedTube 4)) := by
  refine ⟨isOpen_m4InvExtDomain4, isConnected_m4InvExtDomain4,
    isHolomorphicExtensionDomainC_m4InvExtDomain4, isAnalyticExtensionDomainC_m4InvExtDomain4,
    m4InvExtDomain4_subset_invariantCutDomain4,
    fun π _ hW => m4InvExtDomain4_perm_invariant π hW,
    fun _ hW => m4InvExtDomain4_conj_invariant hW,
    fun hc _ hW => m4InvExtDomain4_scale_invariant hc hW,
    realSpacelikeInv4_subset_m4InvExtDomain4,
    fun hc => symOppNeg4_mem_m4InvExtDomain4 hc,
    exists_w5Phase4_mem_m4InvExtDomain4_diff_closure,
    exists_m4_beyond_closure_threeSubtuple_all_subtuples,
    fun _ hW hnot => m4InvExtDomain4_gramDet4_ne_zero_of_notMem_pet hW hnot,
    tetThreeQuarterPi4_notMem_m4InvExtDomain4,
    exists_m4_crossing_orbit24,
    isOpen_m4ConfigExtDomain4, isConnected_m4ConfigExtDomain4,
    totallySpacelike4_subset_m4ConfigExtDomain4,
    fun c _ hz => m4ConfigExtDomain4_add_const c hz,
    fun Λ _ hz => m4ConfigExtDomain4_lorentz_invariant Λ hz,
    fun π _ hz => m4ConfigExtDomain4_perm_invariant π hz,
    fun W {η} hη E h_cov h_tr hperm => ?_⟩
  have hd := wightmanInvExt4_descent W hη E h_cov h_tr hperm
  obtain ⟨G, hG_diff, hG_eq⟩ := isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.2
    (wightmanInvExt4 W η E) hd.1.differentiableOn
  obtain ⟨F, hF_diff, hF_inv, hF_eq⟩ :=
    (wightman_fourPoint_invariant_extension_iff W hη E h_cov h_tr hperm
      isOpen_m4InvExtDomain4 isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1
      m4InvExtDomain4_subset_invariantCutDomain4).mp ⟨G, hG_diff, hG_eq⟩
  have hF_an : AnalyticOnNhd ℂ F m4ConfigExtDomain4 :=
    (differentiableOn_iff_analyticOnNhd_cfg isOpen_m4ConfigExtDomain4).mp hF_diff
  exact ⟨F, hF_diff, hF_an, hF_inv, hF_eq⟩

end
end QFT
