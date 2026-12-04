import QFT.Envelope.ThreePoint.Trimming
import QFT.Envelope.ThreePoint.Kontinuitat

open scoped Topology BigOperators
open Filter

namespace QFT

noncomputable section

structure HartogsPatchDataC (m : ℕ) (D : Set (Fin m → ℂ)) where
  W : Set (Fin m → ℂ)
  W' : Set (Fin m → ℂ)
  B₀ : Set (Fin m → ℂ)
  U_z : Set (Fin m → ℂ)
  U_u : Set ℂ
  γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)
  hW_open : IsOpen W
  hW_conn : IsConnected W
  h_inter_pre : IsPreconnected (W ∩ D)
  hB₀_open : IsOpen B₀
  hB₀_ne : B₀.Nonempty
  hB₀_sub : B₀ ⊆ W ∩ D
  hUz_open : IsOpen U_z
  hUu_open : IsOpen U_u
  hW_sub : W ⊆ U_z
  hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u
  hγ : ContDiffOn ℂ 1 (Function.uncurry γ) (U_z ×ˢ U_u)
  hγ0 : ∀ z ∈ B₀, γ z 0 = z
  h_sphere : ∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D
  h_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ D
  hW'_open : IsOpen W'
  hW'_sub : W' ⊆ W

theorem isHolomorphicExtensionDomainC_simultaneous_patches {m : ℕ} {ι : Type*}
    {D : Set (Fin m → ℂ)} (hD_open : IsOpen D)
    (P : ι → HartogsPatchDataC m D)
    (hΩ_conn : IsConnected (D ∪ ⋃ i : ι, (P i).W'))
    (h_glue : ∀ i j : ι, ∀ x ∈ (P i).W' ∩ (P j).W',
      ∃ σ : C(Set.Icc (0 : ℝ) 1, Fin m → ℂ),
        (∀ t, σ t ∈ (P i).W ∩ (P j).W) ∧ σ 0 = x ∧ σ 1 ∈ D) :
    IsHolomorphicExtensionDomainC D (D ∪ ⋃ i : ι, (P i).W') := by
  classical
  let Ω : Set (Fin m → ℂ) := D ∪ ⋃ i : ι, (P i).W'
  have hΩ_open : IsOpen Ω := hD_open.union (isOpen_iUnion fun i => (P i).hW'_open)
  refine ⟨hΩ_open, hΩ_conn, Set.subset_union_left, fun f hf => ?_⟩
  let G : ι → (Fin m → ℂ) → ℂ := fun i => hartogsDiscIntegralC f (P i).γ
  have hG_diff : ∀ i : ι, DifferentiableOn ℂ (G i) (P i).W := fun i =>
    differentiableOn_hartogsDiscIntegralC_on hD_open (P i).hW_open (P i).hUz_open (P i).hUu_open
      (P i).hW_sub (Metric.sphere_subset_closedBall.trans (P i).hcb_sub) hf (P i).hγ (P i).h_sphere
  have hG_eq_B₀ : ∀ i : ι, Set.EqOn (G i) f (P i).B₀ := by
    intro i z hz
    have hγz_diff : DifferentiableOn ℂ ((P i).γ z) (Metric.closedBall (0 : ℂ) 1) := by
      have h_pair : DifferentiableOn ℂ (fun u => (z, u)) (Metric.closedBall (0 : ℂ) 1) :=
        (differentiable_const z).differentiableOn.prodMk differentiable_id.differentiableOn
      exact ((P i).hγ.differentiableOn one_ne_zero).comp h_pair fun u hu =>
        ⟨(P i).hW_sub ((P i).hB₀_sub hz).1, (P i).hcb_sub hu⟩
    exact hartogsDiscIntegralC_eq_self hf hγz_diff ((P i).hγ0 z hz) ((P i).h_closed z hz)
  have hG_eq_inter : ∀ i : ι, Set.EqOn (G i) f ((P i).W ∩ D) := by
    intro i
    have hzero : Set.EqOn (fun z => G i z - f z) 0 ((P i).W ∩ D) :=
      differentiableOnC_eqOn_zero_of_isPreconnected ((P i).hW_open.inter hD_open) (P i).h_inter_pre
        (((hG_diff i).mono Set.inter_subset_left).sub (hf.mono Set.inter_subset_right))
        (P i).hB₀_open (P i).hB₀_sub (P i).hB₀_ne fun z hz => by
          change G i z - f z = 0
          rw [hG_eq_B₀ i hz, sub_self]
    intro z hz
    exact sub_eq_zero.mp (hzero hz)
  have h_overlap : ∀ i j : ι, ∀ x ∈ (P i).W' ∩ (P j).W', G i x = G j x := by
    intro i j x hx
    obtain ⟨σ, hσ_mem, hσ0, hσ1⟩ := h_glue i j x hx
    let U : Set (Fin m → ℂ) := (P i).W ∩ (P j).W
    have hU_open : IsOpen U := (P i).hW_open.inter (P j).hW_open
    let C : Set (Fin m → ℂ) := connectedComponentIn U (σ 1)
    have hC_open : IsOpen C := hU_open.connectedComponentIn
    have hC_pre : IsPreconnected C := isPreconnected_connectedComponentIn
    have hC_sub : C ⊆ U := connectedComponentIn_subset U (σ 1)
    have h_range_pre : IsPreconnected (Set.range σ) := by
      have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
        Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
      rw [← Set.image_univ]
      exact isPreconnected_univ.image σ σ.continuous.continuousOn
    have h_range_sub_U : Set.range σ ⊆ U := by
      rintro _ ⟨t, rfl⟩
      exact hσ_mem t
    have h_range_sub_C : Set.range σ ⊆ C :=
      h_range_pre.subset_connectedComponentIn ⟨1, rfl⟩ h_range_sub_U
    have hx_C : x ∈ C := by
      rw [← hσ0]
      exact h_range_sub_C ⟨0, rfl⟩
    have h1_C : σ 1 ∈ C := mem_connectedComponentIn (hσ_mem 1)
    have hzero : Set.EqOn (fun z => G i z - G j z) 0 C := by
      refine differentiableOnC_eqOn_zero_of_isPreconnected hC_open hC_pre
        (((hG_diff i).mono (hC_sub.trans Set.inter_subset_left)).sub
          ((hG_diff j).mono (hC_sub.trans Set.inter_subset_right)))
        (hC_open.inter hD_open) Set.inter_subset_left ⟨σ 1, h1_C, hσ1⟩ fun z hz => ?_
      change G i z - G j z = 0
      have hzU : z ∈ U := hC_sub hz.1
      rw [hG_eq_inter i ⟨hzU.1, hz.2⟩, hG_eq_inter j ⟨hzU.2, hz.2⟩, sub_self]
    exact sub_eq_zero.mp (hzero hx_C)
  let F : (Fin m → ℂ) → ℂ := fun z =>
    if z ∈ D then f z
    else if h : ∃ i : ι, z ∈ (P i).W' then G (Classical.choose h) z
    else 0
  have hF_eq_D : Set.EqOn F f D := fun z hz => ite_eq_left hz
  have hF_eq_W' : ∀ i : ι, Set.EqOn F (G i) (P i).W' := by
    intro i z hz
    by_cases hzD : z ∈ D
    · simp only [F, ite_eq_left hzD]
      exact (hG_eq_inter i ⟨(P i).hW'_sub hz, hzD⟩).symm
    · have hex : ∃ j : ι, z ∈ (P j).W' := ⟨i, hz⟩
      simp only [F, ite_eq_right hzD, dite_eq_left hex]
      exact h_overlap (Classical.choose hex) i z ⟨Classical.choose_spec hex, hz⟩
  refine ⟨F, fun z hz => ?_, hF_eq_D⟩
  rcases hz with hzD | hzU
  · exact (((hf z hzD).differentiableAt (hD_open.mem_nhds hzD)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hD_open.mem_nhds hzD) fun w hw =>
        hF_eq_D hw)).differentiableWithinAt
  · rcases Set.mem_iUnion.mp hzU with ⟨i, hzi⟩
    have hW'_nhds : (P i).W' ∈ 𝓝 z := (P i).hW'_open.mem_nhds hzi
    exact (((hG_diff i z ((P i).hW'_sub hzi)).differentiableAt
      ((P i).hW_open.mem_nhds ((P i).hW'_sub hzi))).congr_of_eventuallyEq
      (Filter.eventually_of_mem hW'_nhds fun w hw =>
        hF_eq_W' i hw)).differentiableWithinAt

private lemma fin3_add_one_add_two (x : Fin 3) : x + 1 + 2 = x := by
  fin_cases x <;> rfl

private lemma fin3_add_two_add_one (x : Fin 3) : x + 2 + 1 = x := by
  fin_cases x <;> rfl

private lemma permInv3_one (W : Fin 3 → ℂ) : permInv3 (1 : Equiv.Perm (Fin 3)) W = W := by
  ext k
  dsimp [permInv3]
  simp only [fin3_add_two_add_one]

private lemma permInv3_mul (π σ : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 (π * σ) W = permInv3 σ (permInv3 π W) := by
  ext k
  dsimp [permInv3]
  simp only [fin3_add_one_add_two]

private lemma permInv3_pow (π : Equiv.Perm (Fin 3)) (n : ℕ) (W : Fin 3 → ℂ) :
    permInv3 (π ^ n) W = (permInv3 π)^[n] W := by
  induction n with
  | zero =>
    rw [pow_zero, permInv3_one, Function.iterate_zero, id_eq]
  | succ n ih =>
    rw [pow_succ, permInv3_mul, ih, Function.iterate_succ_apply']

private lemma permInv3_inv_left (π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 π⁻¹ (permInv3 π W) = W := by
  rw [← permInv3_mul, mul_inv_cancel, permInv3_one]

private lemma permInv3_inv_right (π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 π (permInv3 π⁻¹ W) = W := by
  rw [← permInv3_mul, inv_mul_cancel, permInv3_one]

private lemma permInv3_image_eq_preimage (π : Equiv.Perm (Fin 3)) (S : Set (Fin 3 → ℂ)) :
    permInv3 π '' S = permInv3 π⁻¹ ⁻¹' S := by
  ext W
  constructor
  · rintro ⟨W', hW', rfl⟩
    simpa only [Set.mem_preimage, permInv3_inv_left] using hW'
  · intro hW
    exact ⟨permInv3 π⁻¹ W, hW, permInv3_inv_right π W⟩

theorem isHolomorphicExtensionDomainC_permInv3_image (π : Equiv.Perm (Fin 3))
    {D Ω : Set (Fin 3 → ℂ)} (hD_open : IsOpen D) (hD_perm : ∀ W ∈ D, permInv3 π W ∈ D)
    (h_ext : IsHolomorphicExtensionDomainC D Ω) :
    IsHolomorphicExtensionDomainC D (permInv3 π '' Ω) := by
  have hD_iter : ∀ n : ℕ, ∀ W ∈ D, (permInv3 π)^[n] W ∈ D := by
    intro n
    induction n with
    | zero => intro W hW; simpa using hW
    | succ n ih =>
      intro W hW
      rw [Function.iterate_succ_apply']
      exact hD_perm _ (ih W hW)
  have hD_inv : ∀ W ∈ D, permInv3 π⁻¹ W ∈ D := by
    intro W hW
    have h_ord_pos : 0 < orderOf π := orderOf_pos π
    have h_inv_eq : π⁻¹ = π ^ (orderOf π - 1) := by
      refine inv_eq_of_mul_eq_one_left ?_
      have h_pow : π ^ (orderOf π - 1) * π = π ^ orderOf π := by
        rw [← pow_succ, Nat.sub_add_cancel h_ord_pos]
      rw [h_pow, pow_orderOf_eq_one]
    rw [h_inv_eq, permInv3_pow]
    exact hD_iter (orderOf π - 1) W hW
  have hΩ_open : IsOpen (permInv3 π '' Ω) := by
    rw [permInv3_image_eq_preimage]
    exact h_ext.1.preimage (continuous_permInv3 π⁻¹)
  have hΩ_conn : IsConnected (permInv3 π '' Ω) :=
    h_ext.2.1.image (permInv3 π) (continuous_permInv3 π).continuousOn
  have hD_sub : D ⊆ permInv3 π '' Ω := fun W hW =>
    ⟨permInv3 π⁻¹ W, h_ext.2.2.1 (hD_inv W hW), permInv3_inv_right π W⟩
  refine ⟨hΩ_open, hΩ_conn, hD_sub, fun f hf => ?_⟩
  let f_pull : (Fin 3 → ℂ) → ℂ := fun W => f (permInv3 π W)
  have hf_pull : DifferentiableOn ℂ f_pull D := by
    intro W hW
    exact ((hf (permInv3 π W) (hD_perm W hW)).differentiableAt
      (hD_open.mem_nhds (hD_perm W hW))).comp W
      (differentiable_permInv3 π W) |>.differentiableWithinAt
  obtain ⟨F_pull, hF_pull_diff, hF_pull_eq⟩ := h_ext.2.2.2 f_pull hf_pull
  let F : (Fin 3 → ℂ) → ℂ := fun W => F_pull (permInv3 π⁻¹ W)
  refine ⟨F, fun W hW => ?_, fun W hW => ?_⟩
  · have hWp : permInv3 π⁻¹ W ∈ Ω := by
      rw [permInv3_image_eq_preimage] at hW
      exact hW
    exact ((hF_pull_diff (permInv3 π⁻¹ W) hWp).differentiableAt
      (h_ext.1.mem_nhds hWp)).comp W (differentiable_permInv3 π⁻¹ W) |>.differentiableWithinAt
  · dsimp [F]
    rw [hF_pull_eq (hD_inv W hW)]
    dsimp [f_pull]
    rw [permInv3_inv_right]

lemma contDiff_invExpMap3 : ContDiff ℂ 1 invExpMap3 :=
  contDiff_pi.mpr fun k =>
    (Complex.contDiff_exp.comp (contDiff_apply ℂ (fun _ => ℂ) k)).neg

lemma contDiffOn_quadLogDisc (v₁ v₂ : Fin 3 → ℂ) (U_z : Set (Fin 3 → ℂ)) (U_u : Set ℂ) :
    ContDiffOn ℂ 1
      (Function.uncurry fun Z u => invExpMap3 (fun k => Z k + u * v₁ k + u ^ 2 * v₂ k))
      (U_z ×ˢ U_u) := by
  have h_arg : ContDiff ℂ 1
      (fun p : (Fin 3 → ℂ) × ℂ => fun k => p.1 k + p.2 * v₁ k + p.2 ^ 2 * v₂ k) := by
    refine contDiff_pi.mpr fun k => ?_
    have h1 : ContDiff ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => p.1 k) :=
      (contDiff_apply ℂ (fun _ => ℂ) k).comp contDiff_fst
    have h2 : ContDiff ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => p.2 * v₁ k) :=
      contDiff_snd.mul contDiff_const
    have h3 : ContDiff ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => p.2 ^ 2 * v₂ k) :=
      (contDiff_snd.pow 2).mul contDiff_const
    exact (h1.add h2).add h3
  exact (contDiff_invExpMap3.comp h_arg).contDiffOn

lemma contDiffOn_invLogMap3 : ContDiffOn ℂ 1 invLogMap3 invariantCutDomain3 := by
  refine contDiffOn_pi.mpr fun k W hW => ?_
  have h_diff_k : DifferentiableOn ℂ (fun W' : Fin 3 → ℂ => invLogMap3 W' k)
      invariantCutDomain3 := fun W' hW' =>
    (differentiableWithinAt_pi.mp (differentiableOn_invLogMap3 W' hW')) k
  have h_an_k : AnalyticOnNhd ℂ (fun W' : Fin 3 → ℂ => invLogMap3 W' k)
      invariantCutDomain3 :=
    analyticOnNhd_of_differentiableOnC isOpen_invariantCutDomain3 h_diff_k
  exact ((h_an_k W hW).contDiffAt (n := 1)).contDiffWithinAt

lemma invExpMap3_image_eq {S : Set (Fin 3 → ℂ)} (hS : S ⊆ TubeDomain logStripBase3) :
    invExpMap3 '' S = {W ∈ invariantCutDomain3 | invLogMap3 W ∈ S} := by
  ext W
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    refine ⟨invExpMap3_mem_invariantCutDomain3 (hS hZ), ?_⟩
    rw [invLogMap3_invExpMap3 (hS hZ)]
    exact hZ
  · rintro ⟨hW_cut, hW_S⟩
    exact ⟨invLogMap3 W, hW_S, invExpMap3_invLogMap3 hW_cut⟩

lemma isOpen_invExpMap3_image {S : Set (Fin 3 → ℂ)} (hS_open : IsOpen S)
    (hS_sub : S ⊆ TubeDomain logStripBase3) :
    IsOpen (invExpMap3 '' S) := by
  rw [invExpMap3_image_eq hS_sub]
  exact continuousOn_invLogMap3.isOpen_inter_preimage isOpen_invariantCutDomain3 hS_open

def pushforwardHartogsPatchC {D_Z D_W : Set (Fin 3 → ℂ)} (P : HartogsPatchDataC 3 D_Z)
    (hUz_strip : P.U_z ⊆ TubeDomain logStripBase3)
    (hDZ_sub_DW : invExpMap3 '' D_Z ⊆ D_W)
    (hDW_pull : ∀ Z ∈ P.W, invExpMap3 Z ∈ D_W → Z ∈ D_Z) :
    HartogsPatchDataC 3 D_W where
  W := invExpMap3 '' P.W
  W' := invExpMap3 '' P.W'
  B₀ := invExpMap3 '' P.B₀
  U_z := invExpMap3 '' P.U_z
  U_u := P.U_u
  γ := fun W u => invExpMap3 (P.γ (invLogMap3 W) u)
  hW_open := isOpen_invExpMap3_image P.hW_open (P.hW_sub.trans hUz_strip)
  hW_conn := P.hW_conn.image invExpMap3 continuous_invExpMap3.continuousOn
  h_inter_pre := by
    have h_eq : (invExpMap3 '' P.W) ∩ D_W = invExpMap3 '' (P.W ∩ D_Z) := by
      ext W
      constructor
      · rintro ⟨⟨Z, hZ_W, rfl⟩, hW_D⟩
        exact ⟨Z, ⟨hZ_W, hDW_pull Z hZ_W hW_D⟩, rfl⟩
      · rintro ⟨Z, ⟨hZ_W, hZ_D⟩, rfl⟩
        exact ⟨⟨Z, hZ_W, rfl⟩, hDZ_sub_DW ⟨Z, hZ_D, rfl⟩⟩
    rw [h_eq]
    exact P.h_inter_pre.image invExpMap3 continuous_invExpMap3.continuousOn
  hB₀_open :=
    isOpen_invExpMap3_image P.hB₀_open
      (P.hB₀_sub.trans (Set.inter_subset_left.trans (P.hW_sub.trans hUz_strip)))
  hB₀_ne := P.hB₀_ne.image invExpMap3
  hB₀_sub := by
    rintro _ ⟨Z, hZ, rfl⟩
    have hZ_WD := P.hB₀_sub hZ
    exact ⟨⟨Z, hZ_WD.1, rfl⟩, hDZ_sub_DW ⟨Z, hZ_WD.2, rfl⟩⟩
  hUz_open := isOpen_invExpMap3_image P.hUz_open hUz_strip
  hUu_open := P.hUu_open
  hW_sub := Set.image_mono P.hW_sub
  hcb_sub := P.hcb_sub
  hγ := by
    have h_log_pair : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => (invLogMap3 p.1, p.2))
        ((invExpMap3 '' P.U_z) ×ˢ P.U_u) := by
      refine (contDiffOn_invLogMap3.comp contDiff_fst.contDiffOn fun p hp => ?_).prodMk
        contDiff_snd.contDiffOn
      rcases hp.1 with ⟨Z, hZ, hp1⟩
      rw [← hp1]
      exact invExpMap3_mem_invariantCutDomain3 (hUz_strip hZ)
    have h_inner : ContDiffOn ℂ 1
        (fun p : (Fin 3 → ℂ) × ℂ => P.γ (invLogMap3 p.1) p.2)
        ((invExpMap3 '' P.U_z) ×ˢ P.U_u) := by
      refine P.hγ.comp h_log_pair fun p hp => ?_
      rcases hp.1 with ⟨Z, hZ, hp1⟩
      dsimp only
      refine ⟨?_, hp.2⟩
      rw [← hp1, invLogMap3_invExpMap3 (hUz_strip hZ)]
      exact hZ
    exact contDiff_invExpMap3.comp_contDiffOn h_inner
  hγ0 := by
    rintro _ ⟨Z, hZ, rfl⟩
    have hZ_strip : Z ∈ TubeDomain logStripBase3 :=
      hUz_strip (P.hW_sub (P.hB₀_sub hZ).1)
    rw [invLogMap3_invExpMap3 hZ_strip, P.hγ0 Z hZ]
  h_sphere := by
    rintro _ ⟨Z, hZ, rfl⟩ u hu
    have hZ_strip : Z ∈ TubeDomain logStripBase3 := hUz_strip (P.hW_sub hZ)
    rw [invLogMap3_invExpMap3 hZ_strip]
    exact hDZ_sub_DW ⟨P.γ Z u, P.h_sphere Z hZ u hu, rfl⟩
  h_closed := by
    rintro _ ⟨Z, hZ, rfl⟩ u hu
    have hZ_strip : Z ∈ TubeDomain logStripBase3 :=
      hUz_strip (P.hW_sub (P.hB₀_sub hZ).1)
    rw [invLogMap3_invExpMap3 hZ_strip]
    exact hDZ_sub_DW ⟨P.γ Z u, P.h_closed Z hZ u hu, rfl⟩
  hW'_open := isOpen_invExpMap3_image P.hW'_open (P.hW'_sub.trans (P.hW_sub.trans hUz_strip))
  hW'_sub := Set.image_mono P.hW'_sub

lemma sum_im_sq_sub_eq_re {m : ℕ} (Z Z₀ : Fin m → ℂ) (c : Fin m → ℝ) :
    - ∑ k : Fin m, ((Z k).im - c k) ^ 2 + ∑ k : Fin m, ((Z₀ k).im - c k) ^ 2 =
      (∑ k : Fin m, (2 * (((Z₀ k).im - c k : ℝ) : ℂ) * Complex.I * (Z k - Z₀ k) +
        (Z k - Z₀ k) ^ 2)).re - ∑ k : Fin m, (Z k - Z₀ k).re ^ 2 := by
  have h_term : ∀ k : Fin m,
      (2 * (((Z₀ k).im - c k : ℝ) : ℂ) * Complex.I * (Z k - Z₀ k) + (Z k - Z₀ k) ^ 2).re -
        (Z k - Z₀ k).re ^ 2 =
      -(((Z k).im - c k) ^ 2) + ((Z₀ k).im - c k) ^ 2 := by
    intro k
    have h_sq : ((Z k - Z₀ k) ^ 2).re = (Z k - Z₀ k).re ^ 2 - (Z k - Z₀ k).im ^ 2 := by
      rw [sq, Complex.mul_re, ← sq, ← sq]
    have h_lin : (2 * (((Z₀ k).im - c k : ℝ) : ℂ) * Complex.I * (Z k - Z₀ k)).re =
        -2 * ((Z₀ k).im - c k) * (Z k - Z₀ k).im := by
      have h1 : 2 * (((Z₀ k).im - c k : ℝ) : ℂ) * Complex.I =
          ((2 * ((Z₀ k).im - c k) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h1, Complex.mul_re, Complex.mul_I_re, Complex.mul_I_im]
      simp [Complex.ofReal_re, Complex.ofReal_im]
    rw [Complex.add_re, h_sq, h_lin]
    have him : (Z k).im - c k = ((Z₀ k).im - c k) + (Z k - Z₀ k).im := by
      rw [Complex.sub_im]
      ring
    rw [him]
    ring
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Complex.re_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => (h_term k).symm

lemma sum_im_sq_sub_le_re {m : ℕ} (Z Z₀ : Fin m → ℂ) (c : Fin m → ℝ) :
    - ∑ k : Fin m, ((Z k).im - c k) ^ 2 + ∑ k : Fin m, ((Z₀ k).im - c k) ^ 2 ≤
      (∑ k : Fin m, (2 * (((Z₀ k).im - c k : ℝ) : ℂ) * Complex.I * (Z k - Z₀ k) +
        (Z k - Z₀ k) ^ 2)).re := by
  rw [sum_im_sq_sub_eq_re]
  have h_nn : 0 ≤ ∑ k : Fin m, (Z k - Z₀ k).re ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  linarith

private lemma quadDisc_taylor_hasSum {φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) (2 * r)))
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) r) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * u ^ n * iteratedDeriv n φ 0) (φ u) := by
  have h2r : r + r = 2 * r := by ring
  have h_sub : Metric.ball (0 : ℂ) (r + r) = Metric.ball (0 : ℂ) (2 * r) := by rw [h2r]
  simpa only [sub_zero] using complex_taylor_hasSum hr hr (h_sub ▸ hφ) hu

theorem quadDisc_holomorphic_drop_bound_norm {φ : ℂ → ℂ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) R))
    (hφ0 : φ 0 = 0) (hφ1 : deriv φ 0 = 0) (hφ2 : deriv (deriv φ) 0 = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧
      ∀ u ∈ Metric.closedBall (0 : ℂ) ρ, ‖φ u‖ ≤ ε * ‖u‖ ^ 2 := by
  obtain ⟨r, hr, hr_lt_R, h2r_lt⟩ : ∃ r : ℝ, 0 < r ∧ r < R ∧ 2 * r < R :=
    ⟨R / 4, by positivity, by linarith, by linarith⟩
  have h_ball2r_sub : Metric.ball (0 : ℂ) (2 * r) ⊆ Metric.ball (0 : ℂ) R :=
    Metric.ball_subset_ball h2r_lt.le
  have h_cb_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) R :=
    Metric.closedBall_subset_ball hr_lt_R
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (hφ.continuousOn.mono h_cb_sub)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bnd : ∀ w ∈ Metric.sphere (0 : ℂ) r, ‖φ w‖ ≤ M := fun w hw =>
    (hM₀ w (Metric.sphere_subset_closedBall hw)).trans (le_max_left M₀ 1)
  have h_cl : DiffContOnCl ℂ φ (Metric.ball (0 : ℂ) r) :=
    (hφ.mono (Metric.closure_ball_subset_closedBall.trans h_cb_sub)).diffContOnCl
  have h_iter_bnd : ∀ n : ℕ, ‖iteratedDeriv n φ 0‖ ≤ (n.factorial : ℝ) * M / r ^ n := fun n =>
    Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr h_cl hM_bnd
  let C : ℝ := 2 * M / r ^ 3
  have hC_pos : 0 < C := by positivity
  let ρ : ℝ := min (r / 2) (ε / C)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (div_pos hε hC_pos)
  have hρ_le_half : ρ ≤ r / 2 := min_le_left _ _
  have hρ_le_eps : ρ ≤ ε / C := min_le_right _ _
  have hρ_lt_r : ρ < r := by linarith
  have hρ_lt_R : ρ < R := hρ_lt_r.trans hr_lt_R
  refine ⟨ρ, hρ_pos, hρ_lt_R, fun u hu => ?_⟩
  have hu_norm : ‖u‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  have hu_ball : u ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hu_norm.trans_lt hρ_lt_r
  have h_hs := quadDisc_taylor_hasSum hr (hφ.mono h_ball2r_sub) hu_ball
  let g : ℕ → ℂ := fun n => ((n.factorial : ℂ)⁻¹) * u ^ n * iteratedDeriv n φ 0
  have hg0 : g 0 = 0 := by simp [g, hφ0]
  have hg1 : g 1 = 0 := by simp [g, iteratedDeriv_one, hφ1]
  have hg2 : g 2 = 0 := by
    have h2 : iteratedDeriv 2 φ 0 = deriv (deriv φ) 0 := by
      simp [iteratedDeriv_succ]
    simp [g, h2, hφ2]
  have h_hs_shift : HasSum (fun k : ℕ => g (k + 3)) (φ u) := by
    have h3 : (Finset.range 3).sum g = 0 := by
      simp [Finset.sum_range_succ, hg0, hg1, hg2]
    rw [hasSum_nat_add_iff 3, h3, add_zero]
    exact h_hs
  let b : ℕ → ℝ := fun k => M * (‖u‖ / r) ^ (k + 3)
  have h_term_le : ∀ k : ℕ, ‖g (k + 3)‖ ≤ b k := by
    intro k
    have h_fact_pos : (0 : ℝ) < ((k + 3).factorial : ℝ) := by positivity
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    calc (((k + 3).factorial : ℝ)⁻¹) * ‖u‖ ^ (k + 3) * ‖iteratedDeriv (k + 3) φ 0‖
        ≤ (((k + 3).factorial : ℝ)⁻¹) * ‖u‖ ^ (k + 3) *
            (((k + 3).factorial : ℝ) * M / r ^ (k + 3)) := by
          gcongr
          exact h_iter_bnd (k + 3)
      _ = M * (‖u‖ / r) ^ (k + 3) := by
          rw [div_pow]
          field_simp [h_fact_pos.ne', hr.ne']
  have h_ur_lt : ‖u‖ / r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hr zero_lt_two]
    linarith [hu_norm, hρ_le_half]
  have h_geom_sum : HasSum (fun k : ℕ => (‖u‖ / r) ^ k) (1 - ‖u‖ / r)⁻¹ :=
    hasSum_geometric_of_lt_one (div_nonneg (norm_nonneg u) hr.le) (by linarith)
  have h_b_sum : HasSum b (M * (‖u‖ / r) ^ 3 * (1 - ‖u‖ / r)⁻¹) := by
    have h_eq : b = fun k : ℕ => (M * (‖u‖ / r) ^ 3) * (‖u‖ / r) ^ k := by
      ext k
      dsimp [b]
      rw [pow_add]
      ring
    rw [h_eq]
    exact h_geom_sum.mul_left _
  have h_summable_g : Summable (fun k : ℕ => ‖g (k + 3)‖) :=
    h_b_sum.summable.of_nonneg_of_le (fun _ => norm_nonneg _) h_term_le
  have h_norm_sum : ‖φ u‖ ≤ M * (‖u‖ / r) ^ 3 * (1 - ‖u‖ / r)⁻¹ := by
    rw [← h_hs_shift.tsum_eq]
    calc ‖∑' k : ℕ, g (k + 3)‖ ≤ ∑' k : ℕ, ‖g (k + 3)‖ :=
          norm_tsum_le_tsum_norm h_summable_g
      _ ≤ ∑' k : ℕ, b k := h_summable_g.tsum_le_tsum h_term_le h_b_sum.summable
      _ = M * (‖u‖ / r) ^ 3 * (1 - ‖u‖ / r)⁻¹ := h_b_sum.tsum_eq
  have h_one_sub : (1 / 2 : ℝ) ≤ 1 - ‖u‖ / r := by linarith
  have h_inv_le : (1 - ‖u‖ / r)⁻¹ ≤ 2 := by
    have hpos : 0 < 1 - ‖u‖ / r := by linarith
    rw [inv_le_comm₀ hpos zero_lt_two]
    linarith
  calc ‖φ u‖ ≤ M * (‖u‖ / r) ^ 3 * (1 - ‖u‖ / r)⁻¹ := h_norm_sum
    _ ≤ M * (‖u‖ / r) ^ 3 * 2 := by gcongr
    _ = C * ‖u‖ ^ 3 := by
        dsimp [C]
        rw [div_pow]
        ring
    _ = (C * ‖u‖) * ‖u‖ ^ 2 := by ring
    _ ≤ (C * ρ) * ‖u‖ ^ 2 := by gcongr
    _ ≤ ε * ‖u‖ ^ 2 := by
        have hCρ : C * ρ ≤ ε := by
          rw [mul_comm]
          exact (le_div_iff₀ hC_pos).mp hρ_le_eps
        gcongr

theorem quadDisc_holomorphic_drop_bound {φ : ℂ → ℂ} {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε)
    (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) R))
    (hφ0 : φ 0 = 0) (hφ1 : deriv φ 0 = 0) (hφ2 : deriv (deriv φ) 0 = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧
      ∀ u ∈ Metric.closedBall (0 : ℂ) ρ, ‖φ u‖ ≤ ε * ρ ^ 2 := by
  obtain ⟨ρ, hρ_pos, hρ_lt, h_bnd⟩ :=
    quadDisc_holomorphic_drop_bound_norm hR hε hφ hφ0 hφ1 hφ2
  refine ⟨ρ, hρ_pos, hρ_lt, fun u hu => ?_⟩
  have hu_le : ‖u‖ ≤ ρ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  exact (h_bnd u hu).trans (by gcongr)

theorem quadDisc_holomorphic_drop_bound_of_fderiv {m : ℕ} {𝓗 : (Fin m → ℂ) → ℂ}
    {U : Set (Fin m → ℂ)} (hU_open : IsOpen U) {Z₀ : Fin m → ℂ} (hZ₀ : Z₀ ∈ U)
    (h𝓗 : DifferentiableOn ℂ 𝓗 U)
    (v₁ v₂ : Fin m → ℂ)
    (hv₁ : fderiv ℂ 𝓗 Z₀ v₁ = 0)
    (hv₂ : fderiv ℂ 𝓗 Z₀ v₂ =
      -(1 / 2 : ℂ) * deriv (fun w : ℂ => deriv (fun z : ℂ => 𝓗 (Z₀ + z • v₁)) w) 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ u ∈ Metric.closedBall (0 : ℂ) ρ,
        Z₀ + u • v₁ + u ^ 2 • v₂ ∈ U ∧ ‖𝓗 (Z₀ + u • v₁ + u ^ 2 • v₂) - 𝓗 Z₀‖ ≤ ε * ρ ^ 2 := by
  let γ : ℂ → Fin m → ℂ := fun u => Z₀ + u • v₁ + u ^ 2 • v₂
  let γ' : ℂ → Fin m → ℂ := fun u => v₁ + (2 * u) • v₂
  let ψ_map : ℂ → Fin m → ℂ := fun z => Z₀ + z • v₁
  have hγ_cont : Continuous γ :=
    ((continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_pow 2).smul continuous_const))
  have hψ_cont : Continuous ψ_map := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_nhds : γ ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
    refine hγ_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds ?_)
    simpa [γ] using hZ₀
  have hψ_nhds : ψ_map ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
    refine hψ_cont.continuousAt.preimage_mem_nhds (hU_open.mem_nhds ?_)
    simpa [ψ_map] using hZ₀
  obtain ⟨R₁, hR₁, hR₁_sub⟩ := Metric.mem_nhds_iff.mp hγ_nhds
  obtain ⟨R₂, hR₂, hR₂_sub⟩ := Metric.mem_nhds_iff.mp hψ_nhds
  let R : ℝ := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  let φ : ℂ → ℂ := fun u => 𝓗 (γ u) - 𝓗 Z₀
  have hγ_deriv : ∀ u : ℂ, HasDerivAt γ (γ' u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℂ => Z₀ + t • v₁) v₁ u := by
      have hd := (hasDerivAt_id u).smul_const v₁
      rw [one_smul] at hd
      exact hd.const_add Z₀
    have h2 : HasDerivAt (fun t : ℂ => t ^ 2 • v₂) ((2 * u) • v₂) u := by
      have hp : HasDerivAt (fun t : ℂ => t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      exact hp.smul_const v₂
    exact h1.add h2
  have hγ'_deriv : HasDerivAt γ' ((2 : ℂ) • v₂) 0 := by
    have hm : HasDerivAt (fun t : ℂ => 2 * t) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
    exact (hm.smul_const v₂).const_add v₁
  have hψ_deriv : ∀ z : ℂ, HasDerivAt ψ_map v₁ z := fun z => by
    have hd := (hasDerivAt_id z).smul_const v₁
    rw [one_smul] at hd
    exact hd.const_add Z₀
  have h𝓗_an : AnalyticOnNhd ℂ 𝓗 U := analyticOnNhd_of_differentiableOnC hU_open h𝓗
  have hDH_at : DifferentiableAt ℂ (fderiv ℂ 𝓗) Z₀ := (h𝓗_an Z₀ hZ₀).fderiv.differentiableAt
  have hφ_ball : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) R) := by
    intro u hu
    have huU : γ u ∈ U := hR₁_sub (Metric.ball_subset_ball (min_le_left R₁ R₂) hu)
    have h𝓗_at : DifferentiableAt ℂ 𝓗 (γ u) :=
      (h𝓗 (γ u) huU).differentiableAt (hU_open.mem_nhds huU)
    exact ((h𝓗_at.hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)).sub_const
      (𝓗 Z₀)).differentiableAt.differentiableWithinAt
  have hφ0 : φ 0 = 0 := by simp [φ, γ]
  have hφ_ev : deriv φ =ᶠ[𝓝 (0 : ℂ)] fun u => fderiv ℂ 𝓗 (γ u) (γ' u) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with u hu
    have huU : γ u ∈ U := hR₁_sub (Metric.ball_subset_ball (min_le_left R₁ R₂) hu)
    have h𝓗_at : DifferentiableAt ℂ 𝓗 (γ u) :=
      (h𝓗 (γ u) huU).differentiableAt (hU_open.mem_nhds huU)
    have hd : HasDerivAt φ (fderiv ℂ 𝓗 (γ u) (γ' u)) u := by
      simpa [φ] using (h𝓗_at.hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)).sub_const (𝓗 Z₀)
    exact hd.deriv
  have hφ1 : deriv φ 0 = 0 := by
    rw [hφ_ev.eq_of_nhds]
    simp [γ, γ', hv₁]
  have hψ_ev : deriv (fun z => 𝓗 (ψ_map z)) =ᶠ[𝓝 (0 : ℂ)] fun z => fderiv ℂ 𝓗 (ψ_map z) v₁ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
    have hzU : ψ_map z ∈ U := hR₂_sub (Metric.ball_subset_ball (min_le_right R₁ R₂) hz)
    have h𝓗_at : DifferentiableAt ℂ 𝓗 (ψ_map z) :=
      (h𝓗 (ψ_map z) hzU).differentiableAt (hU_open.mem_nhds hzU)
    exact (h𝓗_at.hasFDerivAt.comp_hasDerivAt z (hψ_deriv z)).deriv
  have hD_γ : HasDerivAt (fun u => fderiv ℂ 𝓗 (γ u) (γ' u))
      (fderiv ℂ (fderiv ℂ 𝓗) Z₀ v₁ v₁ + fderiv ℂ 𝓗 Z₀ ((2 : ℂ) • v₂)) 0 := by
    have h1 : HasDerivAt (fun u => fderiv ℂ 𝓗 (γ u))
        (fderiv ℂ (fderiv ℂ 𝓗) Z₀ v₁) 0 := by
      have h0 : γ 0 = Z₀ := by simp [γ]
      have h0' : γ' 0 = v₁ := by simp [γ']
      rw [← h0, ← h0']
      exact (h0 ▸ hDH_at.hasFDerivAt).comp_hasDerivAt 0 (hγ_deriv 0)
    have h0 : γ 0 = Z₀ := by simp [γ]
    have h0' : γ' 0 = v₁ := by simp [γ']
    simpa [h0, h0'] using h1.clm_apply hγ'_deriv
  have hD_ψ : HasDerivAt (fun z => fderiv ℂ 𝓗 (ψ_map z) v₁)
      (fderiv ℂ (fderiv ℂ 𝓗) Z₀ v₁ v₁) 0 := by
    have h1 : HasDerivAt (fun z => fderiv ℂ 𝓗 (ψ_map z))
        (fderiv ℂ (fderiv ℂ 𝓗) Z₀ v₁) 0 := by
      have h0 : ψ_map 0 = Z₀ := by simp [ψ_map]
      rw [← h0]
      exact (h0 ▸ hDH_at.hasFDerivAt).comp_hasDerivAt 0 (hψ_deriv 0)
    simpa using h1.clm_apply (hasDerivAt_const (0 : ℂ) v₁)
  have hφ2 : deriv (deriv φ) 0 = 0 := by
    rw [hφ_ev.deriv_eq, hD_γ.deriv]
    have hψ2 : deriv (fun w => deriv (fun z => 𝓗 (ψ_map z)) w) 0 =
        fderiv ℂ (fderiv ℂ 𝓗) Z₀ v₁ v₁ := by
      rw [hψ_ev.deriv_eq, hD_ψ.deriv]
    change fderiv ℂ (fderiv ℂ 𝓗) Z₀ v₁ v₁ + fderiv ℂ 𝓗 Z₀ ((2 : ℂ) • v₂) = 0
    rw [map_smul, smul_eq_mul, hv₂, ← hψ2]
    ring
  obtain ⟨ρ, hρ_pos, hρ_lt, h_bnd⟩ :=
    quadDisc_holomorphic_drop_bound hR hε hφ_ball hφ0 hφ1 hφ2
  refine ⟨ρ, hρ_pos, fun u hu => ?_⟩
  have hu_ball : u ∈ Metric.ball (0 : ℂ) R :=
    (Metric.closedBall_subset_ball hρ_lt) hu
  exact ⟨hR₁_sub (Metric.ball_subset_ball (min_le_left R₁ R₂) hu_ball), h_bnd u hu⟩

end

end QFT
