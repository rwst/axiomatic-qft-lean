import QFT.FreeField.Fock
import QFT.Envelope.Core.Basic.InvariantTube3

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

lemma hall_wightman_threePoint_descend_unique {Ω : Set (Fin 3 → ℂ)}
    (hΩ_sub : Ω ⊆ invariantCutDomain3) {f : (Fin 3 → Fin 4 → ℂ) → ℂ}
    {g₁ g₂ : (Fin 3 → ℂ) → ℂ}
    (hg₁ : Set.EqOn f (g₁ ∘ invariantMap3) (invariantMap3 ⁻¹' Ω))
    (hg₂ : Set.EqOn f (g₂ ∘ invariantMap3) (invariantMap3 ⁻¹' Ω)) :
    Set.EqOn g₁ g₂ Ω := by
  intro W hW
  have hW_cut : W ∈ invariantCutDomain3 := hΩ_sub hW
  have hs_mem : sectionMap3 W ∈ invariantMap3 ⁻¹' Ω := by
    rw [Set.mem_preimage, invariantMap3_sectionMap3 hW_cut]
    exact hW
  have h1 := hg₁ hs_mem
  have h2 := hg₂ hs_mem
  dsimp [Function.comp] at h1 h2
  rw [invariantMap3_sectionMap3 hW_cut] at h1 h2
  exact h1.symm.trans h2

theorem hall_wightman_threePoint_iff {Ω : Set (Fin 3 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ invariantCutDomain3)
    (f : (Fin 3 → Fin 4 → ℂ) → ℂ) :
    (DifferentiableOn ℂ f (invariantMap3 ⁻¹' Ω) ∧
      IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' Ω) f) ↔
    ∃ g : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ g Ω ∧
      Set.EqOn f (g ∘ invariantMap3) (invariantMap3 ⁻¹' Ω) := by
  constructor
  · rintro ⟨hf_diff, hf_inv⟩
    refine ⟨f ∘ sectionMap3, fun W hW => ?_, fun z hz => ?_⟩
    · have h_inv := hΩ_sub hW
      have hs_mem : sectionMap3 W ∈ invariantMap3 ⁻¹' Ω := by
        rw [Set.mem_preimage, invariantMap3_sectionMap3 h_inv]
        exact hW
      have hf_at : DifferentiableAt ℂ f (sectionMap3 W) :=
        (hf_diff (sectionMap3 W) hs_mem).differentiableAt
          ((hΩ_open.preimage continuous_invariantMap3).mem_nhds hs_mem)
      exact (hf_at.comp W
        (differentiableAt_sectionMap3Param 1 (h_inv 0))).differentiableWithinAt
    · exact hall_wightman_threePoint_fiber_eq hΩ_sub hf_diff.continuousOn hf_inv hz
  · rintro ⟨g, hg_diff, hfg⟩
    refine ⟨fun z hz => ?_, fun z hz c hzc => ?_, fun z hz Λ hzΛ => ?_⟩
    · have hg_at : DifferentiableAt ℂ g (invariantMap3 z) :=
        (hg_diff (invariantMap3 z) hz).differentiableAt (hΩ_open.mem_nhds hz)
      have h_comp : DifferentiableAt ℂ (g ∘ invariantMap3) z :=
        hg_at.comp z (differentiable_invariantMap3 z)
      have h_open : (invariantMap3 ⁻¹' Ω) ∈ 𝓝 z :=
        (hΩ_open.preimage continuous_invariantMap3).mem_nhds hz
      have h_ev : (g ∘ invariantMap3) =ᶠ[𝓝 z] f :=
        Filter.eventually_of_mem h_open fun w hw => (hfg hw).symm
      exact (h_comp.congr_of_eventuallyEq h_ev.symm).differentiableWithinAt
    · have h1 := hfg hzc
      have h2 := hfg hz
      dsimp [Function.comp] at h1 h2
      rw [h1, h2, invariantMap3_add_const]
    · have h1 := hfg hzΛ
      have h2 := hfg hz
      dsimp [Function.comp] at h1 h2
      rw [h1, h2, invariantMap3_lorentz_invariant]

theorem hall_wightman_threePoint_analytic_iff {Ω : Set (Fin 3 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_sub : Ω ⊆ invariantCutDomain3)
    (f : (Fin 3 → Fin 4 → ℂ) → ℂ) :
    (AnalyticOnNhd ℂ f (invariantMap3 ⁻¹' Ω) ∧
      IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' Ω) f) ↔
    ∃ g : (Fin 3 → ℂ) → ℂ, AnalyticOnNhd ℂ g Ω ∧
      Set.EqOn f (g ∘ invariantMap3) (invariantMap3 ⁻¹' Ω) := by
  have h_open : IsOpen (invariantMap3 ⁻¹' Ω) := hΩ_open.preimage continuous_invariantMap3
  simp only [← differentiableOn_iff_analyticOnNhd_cfg h_open,
    ← differentiableOn_iff_analyticOnNhdC hΩ_open]
  exact hall_wightman_threePoint_iff hΩ_open hΩ_sub f

theorem hall_wightman_threePoint_perm_iff {Ω : Set (Fin 3 → ℂ)}
    (hΩ_sub : Ω ⊆ invariantCutDomain3)
    (hΩ_perm : ∀ (π : Equiv.Perm (Fin 3)), ∀ W ∈ Ω, permInv3 π W ∈ Ω)
    (η : ℂ) (g : (Fin 3 → ℂ) → ℂ) :
    (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ invariantMap3 ⁻¹' Ω,
      (g ∘ invariantMap3) (z ∘ π) = η ^ permInversions π * (g ∘ invariantMap3) z) ↔
    IsPermInvariantC3 Ω η g := by
  constructor
  · intro h π W hW _
    have hW_cut : W ∈ invariantCutDomain3 := hΩ_sub hW
    have hs_mem : sectionMap3 W ∈ invariantMap3 ⁻¹' Ω := by
      rw [Set.mem_preimage, invariantMap3_sectionMap3 hW_cut]
      exact hW
    have h_ev := h π (sectionMap3 W) hs_mem
    dsimp [Function.comp] at h_ev
    rw [invariantMap3_perm, invariantMap3_sectionMap3 hW_cut] at h_ev
    exact h_ev
  · intro h π z hz
    dsimp [Function.comp]
    rw [invariantMap3_perm]
    exact h π (invariantMap3 z) hz (hΩ_perm π (invariantMap3 z) hz)

lemma differentiable_permInv3 (π : Equiv.Perm (Fin 3)) :
    Differentiable ℂ (permInv3 π) :=
  differentiable_pi.mpr fun _ => differentiable_apply _

theorem invariant_extension_threePoint_iff {D Ω : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_sub : D ⊆ invariantCutDomain3) (hΩ_sub : Ω ⊆ invariantCutDomain3) :
    IsHolomorphicExtensionDomainC D Ω ↔
    (IsOpen (invariantMap3 ⁻¹' Ω) ∧ IsConnected (invariantMap3 ⁻¹' Ω) ∧
      invariantMap3 ⁻¹' D ⊆ invariantMap3 ⁻¹' Ω ∧
      ∀ f : (Fin 3 → Fin 4 → ℂ) → ℂ,
        DifferentiableOn ℂ f (invariantMap3 ⁻¹' D) →
        IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' D) f →
        ∃ F : (Fin 3 → Fin 4 → ℂ) → ℂ,
          DifferentiableOn ℂ F (invariantMap3 ⁻¹' Ω) ∧
          IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' Ω) F ∧
          Set.EqOn F f (invariantMap3 ⁻¹' D)) := by
  constructor
  · rintro ⟨hΩ_open, hΩ_conn, h_sub, h_ext⟩
    refine ⟨hΩ_open.preimage continuous_invariantMap3,
      isConnected_preimage_invariantMap3 hΩ_sub hΩ_conn, Set.preimage_mono h_sub,
      fun f hf_diff hf_poin => ?_⟩
    obtain ⟨g, hg_diff, hfg⟩ :=
      (hall_wightman_threePoint_iff hD_open hD_sub f).mp ⟨hf_diff, hf_poin⟩
    obtain ⟨G, hG_diff, hGg⟩ := h_ext g hg_diff
    obtain ⟨hF_diff, hF_poin⟩ :=
      (hall_wightman_threePoint_iff hΩ_open hΩ_sub (G ∘ invariantMap3)).mpr
        ⟨G, hG_diff, fun _ _ => rfl⟩
    refine ⟨G ∘ invariantMap3, hF_diff, hF_poin, fun z hz => ?_⟩
    dsimp [Function.comp]
    exact (hGg hz).trans (hfg hz).symm
  · rintro ⟨h_pre_open, h_pre_conn, h_pre_sub, h_ext_inv⟩
    have hΩ_open : IsOpen Ω := by
      rw [isOpen_iff_mem_nhds]
      intro W hW
      have hW_cut : W ∈ invariantCutDomain3 := hΩ_sub hW
      have hs_mem : sectionMap3 W ∈ invariantMap3 ⁻¹' Ω := by
        rw [Set.mem_preimage, invariantMap3_sectionMap3 hW_cut]
        exact hW
      have hs_cont : ContinuousAt sectionMap3 W :=
        (differentiableAt_sectionMap3Param 1 (hW_cut 0)).continuousAt
      have h_nhds1 : sectionMap3 ⁻¹' (invariantMap3 ⁻¹' Ω) ∈ 𝓝 W :=
        hs_cont.preimage_mem_nhds (h_pre_open.mem_nhds hs_mem)
      have h_nhds2 : invariantCutDomain3 ∈ 𝓝 W := isOpen_invariantCutDomain3.mem_nhds hW_cut
      refine Filter.mem_of_superset (Filter.inter_mem h_nhds1 h_nhds2) ?_
      intro W' ⟨hW'_pre, hW'_cut⟩
      change invariantMap3 (sectionMap3 W') ∈ Ω at hW'_pre
      rwa [invariantMap3_sectionMap3 hW'_cut] at hW'_pre
    have hΩ_img : Ω = invariantMap3 '' (invariantMap3 ⁻¹' Ω) := by
      apply Set.Subset.antisymm
      · intro W hW
        refine ⟨sectionMap3 W, ?_, invariantMap3_sectionMap3 (hΩ_sub hW)⟩
        rw [Set.mem_preimage, invariantMap3_sectionMap3 (hΩ_sub hW)]
        exact hW
      · rintro _ ⟨z, hz, rfl⟩
        exact hz
    have hΩ_conn : IsConnected Ω := by
      rw [hΩ_img]
      exact h_pre_conn.image invariantMap3 continuous_invariantMap3.continuousOn
    have hD_sub_Ω : D ⊆ Ω := by
      intro W hW
      have hW_cut : W ∈ invariantCutDomain3 := hD_sub hW
      have hs_mem : sectionMap3 W ∈ invariantMap3 ⁻¹' D := by
        rw [Set.mem_preimage, invariantMap3_sectionMap3 hW_cut]
        exact hW
      have hs_Ω := h_pre_sub hs_mem
      rwa [Set.mem_preimage, invariantMap3_sectionMap3 hW_cut] at hs_Ω
    refine ⟨hΩ_open, hΩ_conn, hD_sub_Ω, fun g hg_diff => ?_⟩
    obtain ⟨hf_diff, hf_poin⟩ :=
      (hall_wightman_threePoint_iff hD_open hD_sub (g ∘ invariantMap3)).mpr
        ⟨g, hg_diff, fun _ _ => rfl⟩
    obtain ⟨F, hF_diff, hF_poin, hF_eq⟩ := h_ext_inv (g ∘ invariantMap3) hf_diff hf_poin
    obtain ⟨G, hG_diff, hFG⟩ :=
      (hall_wightman_threePoint_iff hΩ_open hΩ_sub F).mp ⟨hF_diff, hF_poin⟩
    refine ⟨G, hG_diff, fun W hW => ?_⟩
    have hW_cut : W ∈ invariantCutDomain3 := hD_sub hW
    have hsD : sectionMap3 W ∈ invariantMap3 ⁻¹' D := by
      rw [Set.mem_preimage, invariantMap3_sectionMap3 hW_cut]
      exact hW
    have hsΩ : sectionMap3 W ∈ invariantMap3 ⁻¹' Ω := h_pre_sub hsD
    have h1 := hFG hsΩ
    have h2 := hF_eq hsD
    dsimp [Function.comp] at h1 h2
    rw [invariantMap3_sectionMap3 hW_cut] at h1 h2
    exact h1.symm.trans h2

theorem invariant_extension_threePoint_symmetries {D Ω : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) (hD_sub : D ⊆ Ω)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_cut : Ω ⊆ invariantCutDomain3)
    (hD_perm : ∀ (π : Equiv.Perm (Fin 3)), ∀ W ∈ D, permInv3 π W ∈ D)
    (hΩ_perm : ∀ (π : Equiv.Perm (Fin 3)), ∀ W ∈ Ω, permInv3 π W ∈ Ω)
    {η : ℂ} {g G : (Fin 3 → ℂ) → ℂ}
    (hG_diff : DifferentiableOn ℂ G Ω) (hG_eq : Set.EqOn G g D)
    (hg_perm : IsPermInvariantC3 D η g) :
    IsPermInvariantC3 Ω η G ∧
    IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' Ω) (G ∘ invariantMap3) ∧
    (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ invariantMap3 ⁻¹' Ω,
      (G ∘ invariantMap3) (z ∘ π) = η ^ permInversions π * (G ∘ invariantMap3) z) := by
  have hG_perm : IsPermInvariantC3 Ω η G := by
    intro π W hW _
    let H : (Fin 3 → ℂ) → ℂ := fun W' => G (permInv3 π W') - η ^ permInversions π * G W'
    have hH_diff : DifferentiableOn ℂ H Ω :=
      (hG_diff.comp (differentiable_permInv3 π).differentiableOn fun W' hW' => hΩ_perm π W' hW').sub
        ((differentiableOn_const _).mul hG_diff)
    have hH_zero : Set.EqOn H 0 D := by
      intro W' hW'
      dsimp [H, Pi.zero_apply]
      rw [hG_eq (hD_perm π W' hW'), hG_eq hW', hg_perm π W' hW' (hD_perm π W' hW'), sub_self]
    have hH_Ω := differentiableOnC_eqOn_zero_of_isPreconnected hΩ_open hΩ_conn.isPreconnected
      hH_diff hD_open hD_sub hD_ne hH_zero hW
    dsimp [H, Pi.zero_apply] at hH_Ω
    exact sub_eq_zero.mp hH_Ω
  have h_poin : IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' Ω) (G ∘ invariantMap3) :=
    ((hall_wightman_threePoint_iff hΩ_open hΩ_cut (G ∘ invariantMap3)).mpr
      ⟨G, hG_diff, fun _ _ => rfl⟩).2
  exact ⟨hG_perm, h_poin, (hall_wightman_threePoint_perm_iff hΩ_cut hΩ_perm η G).mpr hG_perm⟩

theorem wightmanPermutedTubeExt_trivialRep_lorentz_invariant (W : WightmanFamily Unit)
    {η : ℂ} (hη : η = 1 ∨ η = -1) (E : TubeExtension W) (h_cov : TubeCovariant trivialRep E)
    {n : ℕ} (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext trivialRep W E)) :
    IsComplexLorentzInvariantOn n (permutedExtendedTube n)
      (wightmanPermutedTubeExt trivialRep W η E n default) := by
  intro z hz Λ _
  obtain ⟨g, rfl⟩ := spinorPhi_surjective Λ
  rw [wightmanPermutedTubeExt_complexCovariant trivialRep W hη E h_cov hperm g default hz]
  rw [Fintype.sum_unique]
  have h_prod : (∏ i : Fin n, trivialRep.σ g ((default : Fin n → Unit) i)
      ((default : Fin n → Unit) i)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    simp [trivialRep]
  rw [h_prod, one_mul]

theorem wightmanPermutedTubeExt_add_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (h_tr : TubeTranslationInvariant E)
    {n : ℕ} (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext R W E)) (α : Fin n → ι)
    (c : Fin 4 → ℂ) {z : Fin n → Fin 4 → ℂ} (hz : z ∈ permutedExtendedTube n) :
    wightmanPermutedTubeExt R W η E n α (fun i => z i + c) =
      wightmanPermutedTubeExt R W η E n α z := by
  let f := wightmanPermutedTubeExt R W η E n α
  let L : (Fin n → Fin 4 → ℂ) → ℂ := fun w => f (fun i => w i + c)
  have hf_diff : DifferentiableOn ℂ f (permutedExtendedTube n) :=
    differentiableOn_wightmanPermutedTubeExt R W hη E h_cov hperm α
  have h_shift_diff : Differentiable ℂ (fun w : Fin n → Fin 4 → ℂ => fun i => w i + c) :=
    differentiable_pi.mpr fun i => (differentiable_apply i).add (differentiable_const c)
  have hL_diff : DifferentiableOn ℂ L (permutedExtendedTube n) :=
    hf_diff.comp h_shift_diff.differentiableOn fun w hw => permutedExtendedTube_add_const n c hw
  have h_eq_fwd : Set.EqOn L f (forward_tube_n n) := by
    intro w hw
    have hw_add : (fun i => w i + c) ∈ forward_tube_n n := forward_tube_add_const c hw
    dsimp [L, f]
    rw [wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hw_add,
      h_tr n α w c hw,
      ← wightmanPermutedTubeExt_eq_on_forward_tube R W hη E h_cov hperm α hw]
  exact differentiableOn_eqOn_of_isPreconnected (isOpen_permutedExtendedTube n)
    (isConnected_permutedExtendedTube n).isPreconnected hL_diff hf_diff
    (forward_tube_n_isOpen n) (forward_tube_subset_permutedExtendedTube n)
    (forward_tube_n_nonempty n) h_eq_fwd hz

theorem wightmanPermutedTubeExt_trivialRep_poincareInvariant (W : WightmanFamily Unit)
    {η : ℂ} (hη : η = 1 ∨ η = -1) (E : TubeExtension W) (h_cov : TubeCovariant trivialRep E)
    (h_tr : TubeTranslationInvariant E) {n : ℕ}
    (hperm : ExtendedTubePermLocalityAt n η (spinor_H_ext trivialRep W E)) :
    IsComplexPoincareInvariantOn n (permutedExtendedTube n)
      (wightmanPermutedTubeExt trivialRep W η E n default) :=
  ⟨fun _ hz c _ =>
    wightmanPermutedTubeExt_add_const trivialRep W hη E h_cov h_tr hperm default c hz,
   wightmanPermutedTubeExt_trivialRep_lorentz_invariant W hη E h_cov hperm⟩

lemma permutedExtendedTube_two_eq_preimage_invariantCutDomain2 :
    permutedExtendedTube 2 = invariantMap2 ⁻¹' invariantCutDomain2 := by
  ext z
  rw [mem_permutedExtendedTube_two_iff]
  rfl

lemma invariantPermutedTube3_subset_invariantCutDomain3 :
    invariantPermutedTube3 ⊆ invariantCutDomain3 := by
  rintro _ ⟨z, hz, rfl⟩
  exact (mem_pairwiseCutDomain_three_iff z).mp (permutedExtendedTube_subset_pairwiseCutDomain 3 hz)

lemma invariantPermutedTube3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantPermutedTube3) :
    permInv3 π W ∈ invariantPermutedTube3 := by
  rcases hW with ⟨z, hz, rfl⟩
  rw [← invariantMap3_perm]
  exact ⟨z ∘ π, permutedExtendedTube_perm_invariant 3 π hz, rfl⟩

noncomputable def wightmanInvExt2 (W : WightmanFamily Unit) (η : ℂ) (E : TubeExtension W)
    (w : Fin 1 → ℂ) : ℂ :=
  wightmanPermutedTubeExt trivialRep W η E 2 default (sectionMap2 w)

noncomputable def wightmanInvExt3 (W : WightmanFamily Unit) (η : ℂ) (E : TubeExtension W)
    (w : Fin 3 → ℂ) : ℂ :=
  wightmanPermutedTubeExt trivialRep W η E 3 default (sectionMap3 w)

theorem wightmanInvExt2_descent (W : WightmanFamily Unit) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant trivialRep E)
    (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 2 η (spinor_H_ext trivialRep W E)) :
    AnalyticOnNhd ℂ (wightmanInvExt2 W η E) invariantCutDomain2 ∧
    Set.EqOn (wightmanPermutedTubeExt trivialRep W η E 2 default)
      (wightmanInvExt2 W η E ∘ invariantMap2) (permutedExtendedTube 2) ∧
    ∀ g' : (Fin 1 → ℂ) → ℂ,
      Set.EqOn (wightmanPermutedTubeExt trivialRep W η E 2 default)
        (g' ∘ invariantMap2) (permutedExtendedTube 2) →
      Set.EqOn g' (wightmanInvExt2 W η E) invariantCutDomain2 := by
  let f₂ := wightmanPermutedTubeExt trivialRep W η E 2 default
  have hf₂_diff : DifferentiableOn ℂ f₂ (permutedExtendedTube 2) :=
    differentiableOn_wightmanPermutedTubeExt trivialRep W hη E h_cov hperm default
  have hf₂_poin :
      IsComplexPoincareInvariantOn 2 (invariantMap2 ⁻¹' invariantCutDomain2) f₂ := by
    rw [← permutedExtendedTube_two_eq_preimage_invariantCutDomain2]
    exact wightmanPermutedTubeExt_trivialRep_poincareInvariant W hη E h_cov h_tr hperm
  have hg_diff : DifferentiableOn ℂ (wightmanInvExt2 W η E) invariantCutDomain2 := by
    intro w hw
    have hs_mem : sectionMap2 w ∈ permutedExtendedTube 2 :=
      extended_tube_subset_permutedExtendedTube 2
        (forward_tube_subset_extended_tube_n 2 (sectionMap2_mem_forward_tube hw))
    have hf_at : DifferentiableAt ℂ f₂ (sectionMap2 w) :=
      (hf₂_diff (sectionMap2 w) hs_mem).differentiableAt
        ((isOpen_permutedExtendedTube 2).mem_nhds hs_mem)
    exact (hf_at.comp w (differentiableAt_sectionMap2 hw)).differentiableWithinAt
  have h_desc : Set.EqOn f₂ (wightmanInvExt2 W η E ∘ invariantMap2) (permutedExtendedTube 2) := by
    intro z hz
    have hz' : z ∈ invariantMap2 ⁻¹' invariantCutDomain2 := by
      rwa [← permutedExtendedTube_two_eq_preimage_invariantCutDomain2]
    exact hall_wightman_twoPoint_fiber_eq Set.Subset.rfl hf₂_poin hz'
  refine ⟨analyticOnNhd_of_differentiableOnC isOpen_invariantCutDomain2 hg_diff, h_desc,
    fun g' hg' => ?_⟩
  have hg'_pre : Set.EqOn f₂ (g' ∘ invariantMap2) (invariantMap2 ⁻¹' invariantCutDomain2) := by
    rwa [← permutedExtendedTube_two_eq_preimage_invariantCutDomain2]
  have h_desc_pre : Set.EqOn f₂ (wightmanInvExt2 W η E ∘ invariantMap2)
      (invariantMap2 ⁻¹' invariantCutDomain2) := by
    rwa [← permutedExtendedTube_two_eq_preimage_invariantCutDomain2]
  exact hall_wightman_twoPoint_descend_unique Set.Subset.rfl hg'_pre h_desc_pre

theorem wightmanInvExt3_descent (W : WightmanFamily Unit) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant trivialRep E)
    (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 3 η (spinor_H_ext trivialRep W E)) :
    AnalyticOnNhd ℂ (wightmanInvExt3 W η E) invariantPermutedTube3 ∧
    IsPermInvariantC3 invariantPermutedTube3 η (wightmanInvExt3 W η E) ∧
    Set.EqOn (wightmanPermutedTubeExt trivialRep W η E 3 default)
      (wightmanInvExt3 W η E ∘ invariantMap3) (permutedExtendedTube 3) ∧
    ∀ g' : (Fin 3 → ℂ) → ℂ,
      Set.EqOn (wightmanPermutedTubeExt trivialRep W η E 3 default)
        (g' ∘ invariantMap3) (permutedExtendedTube 3) →
      Set.EqOn g' (wightmanInvExt3 W η E) invariantPermutedTube3 := by
  let f₃ := wightmanPermutedTubeExt trivialRep W η E 3 default
  have hf₃_diff : DifferentiableOn ℂ f₃ (invariantMap3 ⁻¹' invariantPermutedTube3) := by
    rw [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    exact differentiableOn_wightmanPermutedTubeExt trivialRep W hη E h_cov hperm default
  have hf₃_poin :
      IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' invariantPermutedTube3) f₃ := by
    rw [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    exact wightmanPermutedTubeExt_trivialRep_poincareInvariant W hη E h_cov h_tr hperm
  have h_sub : invariantPermutedTube3 ⊆ invariantCutDomain3 :=
    invariantPermutedTube3_subset_invariantCutDomain3
  have hg_diff : DifferentiableOn ℂ (wightmanInvExt3 W η E) invariantPermutedTube3 := by
    intro w hw
    have h_inv := h_sub hw
    have hs_mem : sectionMap3 w ∈ invariantMap3 ⁻¹' invariantPermutedTube3 := by
      rw [Set.mem_preimage, invariantMap3_sectionMap3 h_inv]
      exact hw
    have hf_at : DifferentiableAt ℂ f₃ (sectionMap3 w) :=
      (hf₃_diff (sectionMap3 w) hs_mem).differentiableAt
        ((isOpen_invariantPermutedTube3.preimage continuous_invariantMap3).mem_nhds hs_mem)
    exact (hf_at.comp w (differentiableAt_sectionMap3Param 1 (h_inv 0))).differentiableWithinAt
  have h_desc_pre : Set.EqOn f₃ (wightmanInvExt3 W η E ∘ invariantMap3)
      (invariantMap3 ⁻¹' invariantPermutedTube3) :=
    fun _ hz => hall_wightman_threePoint_fiber_eq h_sub hf₃_diff.continuousOn hf₃_poin hz
  have h_desc : Set.EqOn f₃ (wightmanInvExt3 W η E ∘ invariantMap3)
      (permutedExtendedTube 3) := by
    rwa [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
  have h_perm_inv : IsPermInvariantC3 invariantPermutedTube3 η (wightmanInvExt3 W η E) := by
    refine (hall_wightman_threePoint_perm_iff h_sub
      (fun π _ hW => invariantPermutedTube3_perm_invariant π hW) η
      (wightmanInvExt3 W η E)).mp fun π z hz => ?_
    have hz_pet : z ∈ permutedExtendedTube 3 := by
      rwa [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    have hzπ_pet : (z ∘ π) ∈ permutedExtendedTube 3 :=
      permutedExtendedTube_perm_invariant 3 π hz_pet
    have h_def : (default : Fin 3 → Unit) ∘ π = default := by ext i
    rw [← h_desc hzπ_pet, ← h_desc hz_pet]
    have hp := wightmanPermutedTubeExt_perm trivialRep W hη E hperm π default hz_pet
    rwa [h_def] at hp
  refine ⟨analyticOnNhd_of_differentiableOnC isOpen_invariantPermutedTube3 hg_diff,
    h_perm_inv, h_desc, fun g' hg' => ?_⟩
  have hg'_pre : Set.EqOn f₃ (g' ∘ invariantMap3)
      (invariantMap3 ⁻¹' invariantPermutedTube3) := by
    rwa [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
  exact hall_wightman_threePoint_descend_unique h_sub hg'_pre h_desc_pre

theorem wightman_threePoint_invariant_extension_iff (W : WightmanFamily Unit)
    {η : ℂ} (hη : η = 1 ∨ η = -1) (E : TubeExtension W)
    (h_cov : TubeCovariant trivialRep E) (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 3 η (spinor_H_ext trivialRep W E))
    {Ω : Set (Fin 3 → ℂ)} (hΩ_open : IsOpen Ω)
    (hΩ_sub : invariantPermutedTube3 ⊆ Ω) (hΩ_cut : Ω ⊆ invariantCutDomain3) :
    (∃ G : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G Ω ∧
      Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3) ↔
    (∃ F : (Fin 3 → Fin 4 → ℂ) → ℂ,
      DifferentiableOn ℂ F (invariantMap3 ⁻¹' Ω) ∧
      IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' Ω) F ∧
      Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 3 default)
        (permutedExtendedTube 3)) := by
  let f₃ := wightmanPermutedTubeExt trivialRep W η E 3 default
  have h_desc := (wightmanInvExt3_descent W hη E h_cov h_tr hperm).2.2.1
  constructor
  · rintro ⟨G, hG_diff, hG_eq⟩
    obtain ⟨hF_diff, hF_poin⟩ :=
      (hall_wightman_threePoint_iff hΩ_open hΩ_cut (G ∘ invariantMap3)).mpr
        ⟨G, hG_diff, fun _ _ => rfl⟩
    refine ⟨G ∘ invariantMap3, hF_diff, hF_poin, fun z hz => ?_⟩
    have hz_inv : invariantMap3 z ∈ invariantPermutedTube3 := by
      rw [← Set.mem_preimage, ← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
      exact hz
    exact (hG_eq hz_inv).trans (h_desc hz).symm
  · rintro ⟨F, hF_diff, hF_poin, hF_eq⟩
    obtain ⟨G, hG_diff, hFG⟩ :=
      (hall_wightman_threePoint_iff hΩ_open hΩ_cut F).mp ⟨hF_diff, hF_poin⟩
    refine ⟨G, hG_diff, fun w hw => ?_⟩
    have hw_cut : w ∈ invariantCutDomain3 := invariantPermutedTube3_subset_invariantCutDomain3 hw
    have hs_pet : sectionMap3 w ∈ permutedExtendedTube 3 := by
      rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3, Set.mem_preimage,
        invariantMap3_sectionMap3 hw_cut]
      exact hw
    have hs_Ω : sectionMap3 w ∈ invariantMap3 ⁻¹' Ω :=
      Set.preimage_mono hΩ_sub
        (permutedExtendedTube_three_eq_preimage_invariantPermutedTube3 ▸ hs_pet)
    have h1 := hFG hs_Ω
    have h2 := hF_eq hs_pet
    dsimp [Function.comp] at h1 h2
    rw [invariantMap3_sectionMap3 hw_cut] at h1
    have h3 : f₃ (sectionMap3 w) = wightmanInvExt3 W η E w := rfl
    exact h1.symm.trans (h2.trans h3)

private def pairProjCLM3 (a b : Fin 3) : (Fin 3 → Fin 4 → ℂ) →L[ℂ] (Fin 2 → Fin 4 → ℂ) :=
  ContinuousLinearMap.pi fun k =>
    if k = 0 then ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => Fin 4 → ℂ) a
    else ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => Fin 4 → ℂ) b

private lemma pairProjCLM3_apply (a b : Fin 3) (z : Fin 3 → Fin 4 → ℂ) :
    pairProjCLM3 a b z = ![z a, z b] := by
  ext k μ
  fin_cases k <;> simp [pairProjCLM3]

private lemma pair_mem_pairwiseCutDomain_two (a b : Fin 3) (hab : a ≠ b)
    {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ pairwiseCutDomain 3) :
    ![z a, z b] ∈ pairwiseCutDomain 2 := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hz a b hab
  · exact hz b a hab.symm
  · exact False.elim (hij rfl)

noncomputable def freeKGTriangle3 (m : ℝ) (hm : 0 < m) (z : Fin 3 → Fin 4 → ℂ) : ℂ :=
  freeKGCutExt m hm 2 default ![z 0, z 1] *
    freeKGCutExt m hm 2 default ![z 1, z 2] *
    freeKGCutExt m hm 2 default ![z 0, z 2]

private lemma freeKGCutExt_two_poincareInvariant {m : ℝ} (hm : 0 < m) :
    IsComplexPoincareInvariantOn 2 (pairwiseCutDomain 2) (freeKGCutExt m hm 2 default) := by
  have hkg_cov : ∀ (A : SL2C) (q : Fin 4 → ℝ) (α : Fin 2 → Unit),
      massiveKGCoeff α ((lorentzOfSL2C A).mulVec q) =
        ∑ β : Fin 2 → Unit, (∏ i : Fin 2, trivialRep.rep A (α i) (β i)) *
          massiveKGCoeff β q :=
    fun _ _ _ => by simp [massiveKGCoeff, trivialRep, HolomorphicLorentzRep.rep_apply]
  have hkg_pct : ∀ (q : Fin 4 → ℝ) (α : Fin 2 → Unit),
      massiveKGCoeff α q = (1 : ℂ) * ∑ β : Fin 2 → Unit,
        (∏ i : Fin 2, trivialRep.σ (-1, 1) (α i) (β i)) * massiveKGCoeff (β ∘ Fin.rev) q :=
    fun _ _ => by simp [massiveKGCoeff, trivialRep]
  have h_cov := wickMassShellTubeCovariant trivialRep hm 1 (massiveKGCoeff_data hm) hkg_cov
  have h_perm_all := wickMassShell_extendedTubePermLocality trivialRep hm (Or.inl rfl)
    (massiveKGCoeff_data hm) hkg_cov hkg_pct
  have h_perm2 : ExtendedTubePermLocalityAt 2 1
      (spinor_H_ext trivialRep (freeKGW m hm) (freeKGTubeExtension m hm)) :=
    (extendedTubePermLocality_iff_forall 1 _).mp h_perm_all 2
  have h_poin_pet := wightmanPermutedTubeExt_trivialRep_poincareInvariant (freeKGW m hm)
    (Or.inl rfl) (freeKGTubeExtension m hm) h_cov (freeKGTubeTranslationInvariant hm) h_perm2
  have h_eq : Set.EqOn (freeKGCutExt m hm 2 default)
      (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) 2 default)
      (permutedExtendedTube 2) :=
    ((freeKG_freeDirac_holomorphyEnvelope_summary hm).2.2.1 2 default).2
  rw [← permutedExtendedTube_two_eq_pairwiseCutDomain]
  constructor
  · intro z hz c hzc
    rw [h_eq hz, h_eq hzc]
    exact h_poin_pet.1 z hz c hzc
  · intro z hz Λ hzΛ
    rw [h_eq hz, h_eq hzΛ]
    exact h_poin_pet.2 z hz Λ hzΛ

private lemma freeKGCutExt_two_add {m : ℝ} (hm : 0 < m) (u v c : Fin 4 → ℂ)
    (huv : ![u, v] ∈ pairwiseCutDomain 2) :
    freeKGCutExt m hm 2 default ![u + c, v + c] = freeKGCutExt m hm 2 default ![u, v] := by
  have huv_c : (fun i : Fin 2 => ![u, v] i + c) = ![u + c, v + c] := by
    ext k; fin_cases k <;> rfl
  have h_pet : ![u, v] ∈ permutedExtendedTube 2 := by
    rwa [permutedExtendedTube_two_eq_pairwiseCutDomain]
  have hmem_c : ![u + c, v + c] ∈ pairwiseCutDomain 2 := by
    rw [← huv_c, ← permutedExtendedTube_two_eq_pairwiseCutDomain]
    exact permutedExtendedTube_add_const 2 c h_pet
  rw [← huv_c]
  exact (freeKGCutExt_two_poincareInvariant hm).1 ![u, v] huv c (by rwa [huv_c])

private lemma freeKGCutExt_two_smul {m : ℝ} (hm : 0 < m)
    (Λ : SpecialSpecialComplexLorentzGroup) (u v : Fin 4 → ℂ)
    (huv : ![u, v] ∈ pairwiseCutDomain 2) :
    freeKGCutExt m hm 2 default ![Λ • u, Λ • v] = freeKGCutExt m hm 2 default ![u, v] := by
  have huv_L : (Λ • ![u, v]) = ![Λ • u, Λ • v] := by ext k; fin_cases k <;> rfl
  have h_pet : ![u, v] ∈ permutedExtendedTube 2 := by
    rwa [permutedExtendedTube_two_eq_pairwiseCutDomain]
  have hmem_L : ![Λ • u, Λ • v] ∈ pairwiseCutDomain 2 := by
    rw [← huv_L, ← permutedExtendedTube_two_eq_pairwiseCutDomain]
    exact permutedExtendedTube_lorentz_invariant 2 Λ h_pet
  rw [← huv_L]
  exact (freeKGCutExt_two_poincareInvariant hm).2 ![u, v] huv Λ (by rwa [huv_L])

theorem freeKGTriangle3_hall_wightman_witness {m : ℝ} (hm : 0 < m) :
    AnalyticOnNhd ℂ (freeKGTriangle3 m hm) (pairwiseCutDomain 3) ∧
    IsComplexPoincareInvariantOn 3 (pairwiseCutDomain 3) (freeKGTriangle3 m hm) ∧
    (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ pairwiseCutDomain 3,
      freeKGTriangle3 m hm (z ∘ π) = freeKGTriangle3 m hm z) ∧
    (∃ g : (Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ g invariantCutDomain3 ∧
      IsPermInvariantC3 invariantCutDomain3 1 g ∧
      Set.EqOn (freeKGTriangle3 m hm) (g ∘ invariantMap3) (pairwiseCutDomain 3) ∧
      ∀ g' : (Fin 3 → ℂ) → ℂ,
        Set.EqOn (freeKGTriangle3 m hm) (g' ∘ invariantMap3) (pairwiseCutDomain 3) →
        Set.EqOn g' g invariantCutDomain3) ∧
    (∃ z₀ ∈ permutedExtendedTube 3, freeKGTriangle3 m hm z₀ ≠ 0) := by
  have hkg_an2 : AnalyticOnNhd ℂ (freeKGCutExt m hm 2 default) (pairwiseCutDomain 2) :=
    ((freeKG_freeDirac_holomorphyEnvelope_summary hm).2.2.1 2 default).1
  have h_pair_an : ∀ (a b : Fin 3), a ≠ b →
      AnalyticOnNhd ℂ (fun z : Fin 3 → Fin 4 → ℂ => freeKGCutExt m hm 2 default ![z a, z b])
        (pairwiseCutDomain 3) := by
    intro a b hab z hz
    have h_eq : (fun w => freeKGCutExt m hm 2 default ![w a, w b]) =
        freeKGCutExt m hm 2 default ∘ pairProjCLM3 a b := by
      ext w
      simp [pairProjCLM3_apply]
    rw [h_eq]
    have h_mem : pairProjCLM3 a b z ∈ pairwiseCutDomain 2 := by
      rw [pairProjCLM3_apply]
      exact pair_mem_pairwiseCutDomain_two a b hab hz
    exact (hkg_an2 (pairProjCLM3 a b z) h_mem).comp ((pairProjCLM3 a b).analyticAt z)
  have h_an : AnalyticOnNhd ℂ (freeKGTriangle3 m hm) (pairwiseCutDomain 3) := by
    intro z hz
    exact ((h_pair_an 0 1 (by decide) z hz).mul (h_pair_an 1 2 (by decide) z hz)).mul
      (h_pair_an 0 2 (by decide) z hz)
  have h_poin : IsComplexPoincareInvariantOn 3 (pairwiseCutDomain 3) (freeKGTriangle3 m hm) := by
    constructor
    · intro z hz c _
      dsimp [freeKGTriangle3]
      rw [freeKGCutExt_two_add hm (z 0) (z 1) c
          (pair_mem_pairwiseCutDomain_two 0 1 (by decide) hz),
        freeKGCutExt_two_add hm (z 1) (z 2) c
          (pair_mem_pairwiseCutDomain_two 1 2 (by decide) hz),
        freeKGCutExt_two_add hm (z 0) (z 2) c
          (pair_mem_pairwiseCutDomain_two 0 2 (by decide) hz)]
    · intro z hz Λ _
      dsimp [freeKGTriangle3]
      change freeKGCutExt m hm 2 default ![Λ • z 0, Λ • z 1] *
          freeKGCutExt m hm 2 default ![Λ • z 1, Λ • z 2] *
          freeKGCutExt m hm 2 default ![Λ • z 0, Λ • z 2] = _
      rw [freeKGCutExt_two_smul hm Λ (z 0) (z 1)
          (pair_mem_pairwiseCutDomain_two 0 1 (by decide) hz),
        freeKGCutExt_two_smul hm Λ (z 1) (z 2)
          (pair_mem_pairwiseCutDomain_two 1 2 (by decide) hz),
        freeKGCutExt_two_smul hm Λ (z 0) (z 2)
          (pair_mem_pairwiseCutDomain_two 0 2 (by decide) hz)]
  have h_swap : ∀ (z : Fin 3 → Fin 4 → ℂ) (a b : Fin 3), a ≠ b → z ∈ pairwiseCutDomain 3 →
      freeKGCutExt m hm 2 default ![z b, z a] = freeKGCutExt m hm 2 default ![z a, z b] := by
    intro z a b hab hz
    have h_comp : ![z b, z a] = ![z a, z b] ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext k μ
      fin_cases k <;> rfl
    have h_def : (default : Fin 2 → Unit) ∘ Equiv.swap (0 : Fin 2) 1 = default := by ext i
    rw [h_comp, ← h_def]
    exact freeKGCutExt_perm hm (Equiv.swap (0 : Fin 2) 1) default
      (pair_mem_pairwiseCutDomain_two a b hab hz)
  have h_perm : ∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ pairwiseCutDomain 3,
      freeKGTriangle3 m hm (z ∘ π) = freeKGTriangle3 m hm z := by
    intro π z hz
    have h_fin3 : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := fun y => by fin_cases y <;> simp
    have hne01 : π 0 ≠ π 1 := π.injective.ne (by decide)
    have hne02 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have hne12 : π 1 ≠ π 2 := π.injective.ne (by decide)
    dsimp [freeKGTriangle3, Function.comp]
    rcases h_fin3 (π 0) with h0 | h0 | h0 <;>
      rcases h_fin3 (π 1) with h1 | h1 | h1 <;>
      rcases h_fin3 (π 2) with h2 | h2 | h2
    all_goals
      try exact False.elim (hne01 (h0.trans h1.symm))
      try exact False.elim (hne02 (h0.trans h2.symm))
      try exact False.elim (hne12 (h1.trans h2.symm))
    · rw [h0, h1, h2]
    · rw [h0, h1, h2, h_swap z 1 2 (by decide) hz]; ring
    · rw [h0, h1, h2, h_swap z 0 1 (by decide) hz]; ring
    · rw [h0, h1, h2, h_swap z 0 1 (by decide) hz, h_swap z 0 2 (by decide) hz]; ring
    · rw [h0, h1, h2, h_swap z 0 2 (by decide) hz, h_swap z 1 2 (by decide) hz]; ring
    · rw [h0, h1, h2, h_swap z 0 2 (by decide) hz, h_swap z 1 2 (by decide) hz,
        h_swap z 0 1 (by decide) hz]; ring
  have h_desc : ∃ g : (Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ g invariantCutDomain3 ∧
      IsPermInvariantC3 invariantCutDomain3 1 g ∧
      Set.EqOn (freeKGTriangle3 m hm) (g ∘ invariantMap3) (pairwiseCutDomain 3) ∧
      ∀ g' : (Fin 3 → ℂ) → ℂ,
        Set.EqOn (freeKGTriangle3 m hm) (g' ∘ invariantMap3) (pairwiseCutDomain 3) →
        Set.EqOn g' g invariantCutDomain3 := by
    have h_an' : AnalyticOnNhd ℂ (freeKGTriangle3 m hm)
        (invariantMap3 ⁻¹' invariantCutDomain3) := by
      rwa [← pairwiseCutDomain_three_eq_preimage_invariantCutDomain3]
    have h_poin' : IsComplexPoincareInvariantOn 3
        (invariantMap3 ⁻¹' invariantCutDomain3) (freeKGTriangle3 m hm) := by
      rwa [← pairwiseCutDomain_three_eq_preimage_invariantCutDomain3]
    obtain ⟨g, hg_an, hfg⟩ :=
      (hall_wightman_threePoint_analytic_iff isOpen_invariantCutDomain3 Set.Subset.rfl
        (freeKGTriangle3 m hm)).mp ⟨h_an', h_poin'⟩
    have hfg_pw : Set.EqOn (freeKGTriangle3 m hm) (g ∘ invariantMap3) (pairwiseCutDomain 3) := by
      rwa [pairwiseCutDomain_three_eq_preimage_invariantCutDomain3]
    have hg_perm : IsPermInvariantC3 invariantCutDomain3 1 g := by
      refine (hall_wightman_threePoint_perm_iff Set.Subset.rfl
        (fun π W hW k => by
          dsimp [permInv3]
          exact hW (((π (k + 2) : Fin 3) + 1 : Fin 3)))
        1 g).mp fun π z hz => ?_
      have hz_pw : z ∈ pairwiseCutDomain 3 := by
        rwa [pairwiseCutDomain_three_eq_preimage_invariantCutDomain3]
      have hzπ_pw : (z ∘ π) ∈ pairwiseCutDomain 3 :=
        pairwiseCutDomain_perm_invariant 3 π hz_pw
      rw [← hfg_pw hzπ_pw, ← hfg_pw hz_pw, one_pow, one_mul]
      exact h_perm π z hz_pw
    refine ⟨g, hg_an, hg_perm, hfg_pw, fun g' hg' => ?_⟩
    have hg'_pre : Set.EqOn (freeKGTriangle3 m hm) (g' ∘ invariantMap3)
        (invariantMap3 ⁻¹' invariantCutDomain3) := by
      rwa [← pairwiseCutDomain_three_eq_preimage_invariantCutDomain3]
    exact hall_wightman_threePoint_descend_unique Set.Subset.rfl hg'_pre hfg
  have h_wit : ∃ z₀ ∈ permutedExtendedTube 3, freeKGTriangle3 m hm z₀ ≠ 0 := by
    let x : Fin 3 → Fin 4 → ℝ :=
      ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 1 / 2, Real.sqrt 3 / 2, 0]]
    have hx_nc : x ∈ nonCoincidentEuclidN 3 := by
      intro i j hij heq
      have h1 := congrFun heq 1
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · simp [x] at h1
      · simp [x] at h1
      · simp [x] at h1
      · exact hij rfl
      · simp [x] at h1
      · simp [x] at h1
      · simp [x] at h1
      · exact hij rfl
    let z₀ : Fin 3 → Fin 4 → ℂ := wickEmbedN 3 x
    have hz₀_pet : z₀ ∈ permutedExtendedTube 3 :=
      wickEmbedN_nonCoincident_mem_permutedExtendedTube 3 hx_nc
    have hz₀_pw : z₀ ∈ pairwiseCutDomain 3 :=
      permutedExtendedTube_subset_pairwiseCutDomain 3 hz₀_pet
    let e2 : Fin 2 → Fin 4 → ℂ := wickEmbedN 2 (equalTimeTwoPoint 1)
    have he2_pet : e2 ∈ permutedExtendedTube 2 :=
      wickEmbedN_nonCoincident_mem_permutedExtendedTube 2
        (equalTimeTwoPoint_mem_nonCoincidentEuclidN one_ne_zero)
    have he2_ne : freeKGCutExt m hm 2 default e2 ≠ 0 :=
      (freeKG_freeDirac_holomorphyEnvelope_summary hm).2.2.2.2.1
    have h_inv_e2 : invariantMap2 e2 = fun _ => (-1 : ℂ) := by
      ext k
      have hk0 : k = 0 := Fin.ext (by omega)
      subst hk0
      change complexMinkowskiSq (wickEmbed (equalTimeTwoPoint 1 0) -
        wickEmbed (equalTimeTwoPoint 1 1)) = -1
      rw [complexMinkowskiSq_explicit]
      simp [wickEmbed, equalTimeTwoPoint]
    have h_sq3_r : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2
          = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
        _ = 1 / 4 + 3 / 4 := by rw [h3]
        _ = 1 := by norm_num
    have h_sq3 : (1 / 2 : ℂ) ^ 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) ^ 2 = 1 := by
      have h_half : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
      rw [← h_half, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        h_sq3_r, Complex.ofReal_one]
    have hx0 : wickEmbed (x 0) = ![0, 0, 0, 0] := by
      ext μ
      fin_cases μ <;> simp [wickEmbed, x]
    have hx1 : wickEmbed (x 1) = ![0, 1, 0, 0] := by
      ext μ
      fin_cases μ <;> simp [wickEmbed, x]
    have hx2 : wickEmbed (x 2) = ![0, 1 / 2, ((Real.sqrt 3 / 2 : ℝ) : ℂ), 0] := by
      ext μ
      fin_cases μ <;> simp [wickEmbed, x]
    have h_fin3 : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := fun y => by fin_cases y <;> simp
    have h_inv_pair : ∀ (a b : Fin 3), a ≠ b →
        invariantMap2 ![z₀ a, z₀ b] = invariantMap2 e2 := by
      intro a b hab
      rw [h_inv_e2]
      ext k
      have hk0 : k = 0 := Fin.ext (by omega)
      subst hk0
      change complexMinkowskiSq (wickEmbed (x a) - wickEmbed (x b)) = -1
      rcases h_fin3 a with rfl | rfl | rfl <;> rcases h_fin3 b with rfl | rfl | rfl
      · exact False.elim (hab rfl)
      · rw [hx0, hx1, complexMinkowskiSq_explicit]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      · rw [hx0, hx2, complexMinkowskiSq_explicit]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
        linear_combination -h_sq3
      · rw [hx1, hx0, complexMinkowskiSq_explicit]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact False.elim (hab rfl)
      · rw [hx1, hx2, complexMinkowskiSq_explicit]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
        linear_combination -h_sq3
      · rw [hx2, hx0, complexMinkowskiSq_explicit]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
        linear_combination -h_sq3
      · rw [hx2, hx1, complexMinkowskiSq_explicit]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]
        linear_combination -h_sq3
      · exact False.elim (hab rfl)
    have h_eq_e2 : ∀ (a b : Fin 3), a ≠ b →
        freeKGCutExt m hm 2 default ![z₀ a, z₀ b] = freeKGCutExt m hm 2 default e2 := by
      intro a b hab
      have hpair_pre : ![z₀ a, z₀ b] ∈ invariantMap2 ⁻¹' invariantCutDomain2 := by
        rw [← permutedExtendedTube_two_eq_preimage_invariantCutDomain2,
          permutedExtendedTube_two_eq_pairwiseCutDomain]
        exact pair_mem_pairwiseCutDomain_two a b hab hz₀_pw
      have he2_pre : e2 ∈ invariantMap2 ⁻¹' invariantCutDomain2 := by
        rwa [← permutedExtendedTube_two_eq_preimage_invariantCutDomain2]
      have hpoin_pre : IsComplexPoincareInvariantOn 2
          (invariantMap2 ⁻¹' invariantCutDomain2) (freeKGCutExt m hm 2 default) := by
        rw [← permutedExtendedTube_two_eq_preimage_invariantCutDomain2,
          permutedExtendedTube_two_eq_pairwiseCutDomain]
        exact freeKGCutExt_two_poincareInvariant hm
      rw [hall_wightman_twoPoint_fiber_eq Set.Subset.rfl hpoin_pre hpair_pre,
        hall_wightman_twoPoint_fiber_eq Set.Subset.rfl hpoin_pre he2_pre,
        h_inv_pair a b hab]
    refine ⟨z₀, hz₀_pet, ?_⟩
    dsimp [freeKGTriangle3]
    rw [h_eq_e2 0 1 (by decide), h_eq_e2 1 2 (by decide), h_eq_e2 0 2 (by decide)]
    exact mul_ne_zero (mul_ne_zero he2_ne he2_ne) he2_ne
  exact ⟨h_an, h_poin, h_perm, h_desc, h_wit⟩

theorem phase4_2_hall_wightman_reduction_summary :
    IsDomainOfHolomorphyC invariantCutDomain2 ∧
    IsDomainOfHolomorphyC invariantCutDomain3 ∧
    IsDomainOfHolomorphy (pairwiseCutDomain 3) ∧
    IsConnected (pairwiseCutDomain 3) ∧
    pairwiseCutDomain 3 = invariantMap3 ⁻¹' invariantCutDomain3 ∧
    (∀ {Ω : Set (Fin 1 → ℂ)}, IsOpen Ω → Ω ⊆ invariantCutDomain2 →
      ∀ f : (Fin 2 → Fin 4 → ℂ) → ℂ,
        (DifferentiableOn ℂ f (invariantMap2 ⁻¹' Ω) ∧
          IsComplexPoincareInvariantOn 2 (invariantMap2 ⁻¹' Ω) f) ↔
        ∃ g : (Fin 1 → ℂ) → ℂ, DifferentiableOn ℂ g Ω ∧
          Set.EqOn f (g ∘ invariantMap2) (invariantMap2 ⁻¹' Ω)) ∧
    (∀ {Ω : Set (Fin 3 → ℂ)}, IsOpen Ω → Ω ⊆ invariantCutDomain3 →
      ∀ f : (Fin 3 → Fin 4 → ℂ) → ℂ,
        (DifferentiableOn ℂ f (invariantMap3 ⁻¹' Ω) ∧
          IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' Ω) f) ↔
        ∃ g : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ g Ω ∧
          Set.EqOn f (g ∘ invariantMap3) (invariantMap3 ⁻¹' Ω)) ∧
    (∀ {D Ω : Set (Fin 3 → ℂ)}, IsOpen D → D ⊆ invariantCutDomain3 →
      Ω ⊆ invariantCutDomain3 →
      (IsHolomorphicExtensionDomainC D Ω ↔
      (IsOpen (invariantMap3 ⁻¹' Ω) ∧ IsConnected (invariantMap3 ⁻¹' Ω) ∧
        invariantMap3 ⁻¹' D ⊆ invariantMap3 ⁻¹' Ω ∧
        ∀ f : (Fin 3 → Fin 4 → ℂ) → ℂ,
          DifferentiableOn ℂ f (invariantMap3 ⁻¹' D) →
          IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' D) f →
          ∃ F : (Fin 3 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap3 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' Ω) F ∧
            Set.EqOn F f (invariantMap3 ⁻¹' D)))) ∧
    (∀ (W : WightmanFamily Unit) {η : ℂ}, (η = 1 ∨ η = -1) →
      ∀ (E : TubeExtension W), TubeCovariant trivialRep E →
        TubeTranslationInvariant E →
        ExtendedTubePermLocalityAt 3 η (spinor_H_ext trivialRep W E) →
        ∀ {Ω : Set (Fin 3 → ℂ)}, IsOpen Ω → invariantPermutedTube3 ⊆ Ω →
          Ω ⊆ invariantCutDomain3 →
          ((∃ G : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G Ω ∧
              Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3) ↔
           (∃ F : (Fin 3 → Fin 4 → ℂ) → ℂ,
              DifferentiableOn ℂ F (invariantMap3 ⁻¹' Ω) ∧
              IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' Ω) F ∧
              Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 3 default)
                (permutedExtendedTube 3)))) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      AnalyticOnNhd ℂ (freeKGTriangle3 m hm) (pairwiseCutDomain 3) ∧
      IsComplexPoincareInvariantOn 3 (pairwiseCutDomain 3) (freeKGTriangle3 m hm) ∧
      (∃ z₀ ∈ permutedExtendedTube 3, freeKGTriangle3 m hm z₀ ≠ 0)) :=
  ⟨isDomainOfHolomorphyC_invariantCutDomain2,
   isDomainOfHolomorphyC_invariantCutDomain3,
   isDomainOfHolomorphy_pairwiseCutDomain_three,
   isConnected_pairwiseCutDomain_three,
   pairwiseCutDomain_three_eq_preimage_invariantCutDomain3,
   fun {Ω} h1 h2 => @hall_wightman_twoPoint_iff Ω h1 h2,
   fun {Ω} h1 h2 => @hall_wightman_threePoint_iff Ω h1 h2,
   fun {D Ω} h1 h2 h3 => @invariant_extension_threePoint_iff D Ω h1 h2 h3,
   fun W {η} hη E hcov htr hperm {Ω} hO hs hc =>
     @wightman_threePoint_invariant_extension_iff W η hη E hcov htr hperm Ω hO hs hc,
   fun {_} hm =>
     ⟨(freeKGTriangle3_hall_wightman_witness hm).1,
      (freeKGTriangle3_hall_wightman_witness hm).2.1,
      (freeKGTriangle3_hall_wightman_witness hm).2.2.2.2⟩⟩

def kwSurface12 : Set (Fin 3 → ℂ) :=
  { W | W ∈ invariantCutDomain3 ∧
    Real.pi ≤ |cutArg (W 0) + cutArg (W 1)| ∧
    ∃ r : ℝ, 0 < r ∧ kallenWightmanPoly (W 0) (W 1) (W 2) r = 0 }

def kwSurface23 : Set (Fin 3 → ℂ) :=
  { W | W ∈ invariantCutDomain3 ∧
    Real.pi ≤ |cutArg (W 1) + cutArg (W 2)| ∧
    ∃ r : ℝ, 0 < r ∧ kallenWightmanPoly (W 1) (W 2) (W 0) r = 0 }

def kwSurface31 : Set (Fin 3 → ℂ) :=
  { W | W ∈ invariantCutDomain3 ∧
    Real.pi ≤ |cutArg (W 2) + cutArg (W 0)| ∧
    ∃ r : ℝ, 0 < r ∧ kallenWightmanPoly (W 2) (W 0) (W 1) r = 0 }

def kwBoundaryUnion3 : Set (Fin 3 → ℂ) :=
  kwSurface12 ∪ kwSurface23 ∪ kwSurface31

def kwSafeOpenSet3 : Set (Fin 3 → ℂ) :=
  invariantCutDomain3 \ kwBoundaryUnion3

def conjInv3 (W : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k => starRingEnd ℂ (W k)

lemma continuous_conjInv3 : Continuous conjInv3 :=
  continuous_pi fun k => Complex.continuous_conj.comp (continuous_apply k)

private def rotInv3 (W : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![W 1, W 2, W 0]

private lemma continuous_rotInv3 : Continuous rotInv3 := by
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact continuous_apply 0

private lemma rotInv3_mem_invariantCutDomain3_iff (W : Fin 3 → ℂ) :
    rotInv3 W ∈ invariantCutDomain3 ↔ W ∈ invariantCutDomain3 := by
  constructor
  · intro h k
    fin_cases k
    · exact h 2
    · exact h 0
    · exact h 1
  · intro h k
    fin_cases k
    · exact h 1
    · exact h 2
    · exact h 0

lemma isOpen_invariantCutDomain3_diff_kwSurface12 :
    IsOpen (invariantCutDomain3 \ kwSurface12) := by
  let U₁ : Set (Fin 3 → ℂ) :=
    { W | W ∈ invariantCutDomain3 ∧ |cutArg (W 0) + cutArg (W 1)| < Real.pi }
  let U₂ : Set (Fin 3 → ℂ) :=
    { W | W ∈ invariantCutDomain3 ∧
      ∀ r : ℝ, 0 < r → kallenWightmanPoly (W 0) (W 1) (W 2) r ≠ 0 }
  have h_eq : invariantCutDomain3 \ kwSurface12 = U₁ ∪ U₂ := by
    ext W
    constructor
    · intro ⟨hW, h_not⟩
      by_cases h_ang : |cutArg (W 0) + cutArg (W 1)| < Real.pi
      · exact Or.inl ⟨hW, h_ang⟩
      · refine Or.inr ⟨hW, fun r hr hpoly => h_not ⟨hW, le_of_not_gt h_ang, r, hr, hpoly⟩⟩
    · rintro (⟨hW, h_ang⟩ | ⟨hW, h_ne⟩)
      · exact ⟨hW, fun ⟨_, h_ge, _⟩ => not_lt_of_ge h_ge h_ang⟩
      · exact ⟨hW, fun ⟨_, _, r, hr, hpoly⟩ => h_ne r hr hpoly⟩
  have hU₁ : IsOpen U₁ := by
    rw [isOpen_iff_mem_nhds]
    intro W ⟨hW, h_ang⟩
    have hc0 : ContinuousAt (fun W' : Fin 3 → ℂ => cutArg (W' 0)) W :=
      ContinuousAt.comp (f := fun W' : Fin 3 → ℂ => W' 0) (continuousAt_cutArg (hW 0))
        ((continuous_apply (0 : Fin 3)).continuousAt)
    have hc1 : ContinuousAt (fun W' : Fin 3 → ℂ => cutArg (W' 1)) W :=
      ContinuousAt.comp (f := fun W' : Fin 3 → ℂ => W' 1) (continuousAt_cutArg (hW 1))
        ((continuous_apply (1 : Fin 3)).continuousAt)
    have h_abs : ContinuousAt (fun W' : Fin 3 → ℂ => |cutArg (W' 0) + cutArg (W' 1)|) W :=
      continuous_abs.continuousAt.comp (hc0.add hc1)
    have h_lt_nhds : { W' : Fin 3 → ℂ | |cutArg (W' 0) + cutArg (W' 1)| < Real.pi } ∈ 𝓝 W :=
      h_abs.preimage_mem_nhds (Iio_mem_nhds h_ang)
    exact Filter.mem_of_superset
      (Filter.inter_mem (isOpen_invariantCutDomain3.mem_nhds hW) h_lt_nhds) fun _ h => h
  have hU₂ : IsOpen U₂ := by
    rw [Metric.isOpen_iff]
    intro W₀ ⟨hW₀, h_no_root⟩
    obtain ⟨δ_cut, hδ_cut_pos, hδ_cut⟩ :=
      Metric.isOpen_iff.mp isOpen_invariantCutDomain3 W₀ hW₀
    have h0_ne : W₀ 0 ≠ 0 := ne_zero_of_notMem_nonnegRealRay (hW₀ 0)
    have h1_ne : W₀ 1 ≠ 0 := ne_zero_of_notMem_nonnegRealRay (hW₀ 1)
    let η : ℝ := min (‖W₀ 0‖ / 2) (‖W₀ 1‖ / 2)
    have hη_pos : 0 < η := lt_min (half_pos (norm_pos_iff.mpr h0_ne))
      (half_pos (norm_pos_iff.mpr h1_ne))
    let δ₀ : ℝ := min δ_cut (min 1 η)
    have hδ₀_pos : 0 < δ₀ := lt_min hδ_cut_pos (lt_min zero_lt_one hη_pos)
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
      have h_lt1 : ‖W - W₀‖ < 1 := hW_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h_ltη : ‖W - W₀‖ < η := hW_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h0d : ‖W 0 - W₀ 0‖ < 1 := (norm_le_pi_norm (W - W₀) 0).trans_lt h_lt1
      have h1d : ‖W 1 - W₀ 1‖ < 1 := (norm_le_pi_norm (W - W₀) 1).trans_lt h_lt1
      have h2d : ‖W 2 - W₀ 2‖ < 1 := (norm_le_pi_norm (W - W₀) 2).trans_lt h_lt1
      have h0dη : ‖W 0 - W₀ 0‖ < η := (norm_le_pi_norm (W - W₀) 0).trans_lt h_ltη
      have h1dη : ‖W 1 - W₀ 1‖ < η := (norm_le_pi_norm (W - W₀) 1).trans_lt h_ltη
      have h0_lb : η ≤ ‖W 0‖ := by
        have htri : ‖W₀ 0‖ ≤ ‖W 0‖ + ‖W₀ 0 - W 0‖ := norm_le_norm_add_norm_sub' (W₀ 0) (W 0)
        have hsym : ‖W₀ 0 - W 0‖ = ‖W 0 - W₀ 0‖ := norm_sub_rev _ _
        have hη0 : η ≤ ‖W₀ 0‖ / 2 := min_le_left _ _
        linarith
      have h1_lb : η ≤ ‖W 1‖ := by
        have htri : ‖W₀ 1‖ ≤ ‖W 1‖ + ‖W₀ 1 - W 1‖ := norm_le_norm_add_norm_sub' (W₀ 1) (W 1)
        have hsym : ‖W₀ 1 - W 1‖ = ‖W 1 - W₀ 1‖ := norm_sub_rev _ _
        have hη1 : η ≤ ‖W₀ 1‖ / 2 := min_le_right _ _
        linarith
      have h0_ub : ‖W 0‖ ≤ M₀ := by
        have htri := norm_le_norm_add_norm_sub' (W 0) (W₀ 0)
        linarith
      have h1_ub : ‖W 1‖ ≤ M₁ := by
        have htri := norm_le_norm_add_norm_sub' (W 1) (W₀ 1)
        linarith
      have hB_ub : ‖W 2 - W 0 - W 1‖ ≤ M_B := by
        have heq : W 2 - W 0 - W 1 =
            (W₀ 2 - W₀ 0 - W₀ 1) + ((W 2 - W₀ 2) - (W 0 - W₀ 0) - (W 1 - W₀ 1)) := by ring
        rw [heq]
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
      exact ⟨h0_lb, h1_lb, h0_ub, h1_ub, hB_ub⟩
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
          ((((continuous_apply 0).comp continuous_snd).add
            ((continuous_apply 1).comp continuous_snd)).sub
            ((continuous_apply 2).comp continuous_snd))
      · exact ((continuous_apply 0).comp continuous_snd).mul
          ((continuous_apply 1).comp continuous_snd)
    obtain ⟨δ_r, hδ_r_pos, hδ_r_sub⟩ := exists_ball_Icc_mem_open hR_le hF_kw_cont
      isOpen_compl_singleton (fun r hr => h_no_root r (lt_of_lt_of_le hR_lo_pos hr.1))
    refine ⟨min δ₀ δ_r, lt_min hδ₀_pos hδ_r_pos, fun W hW => ?_⟩
    have hW_0 : W ∈ Metric.ball W₀ δ₀ := Metric.ball_subset_ball (min_le_left _ _) hW
    have hW_r : W ∈ Metric.ball W₀ δ_r := Metric.ball_subset_ball (min_le_right _ _) hW
    have hW_cut : W ∈ invariantCutDomain3 :=
      hδ_cut (Metric.ball_subset_ball (min_le_left _ _) hW_0)
    obtain ⟨hW_0_lb, hW_1_lb, hW_0_ub, hW_1_ub, hW_B_ub⟩ := h_bounds W hW_0
    refine ⟨hW_cut, fun r hr h_kw0 => ?_⟩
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
          _ ≤ r * M_B + M₀ * M₁ := by gcongr
      have hr_gt1 : 1 < r := by
        have h_one : 1 ≤ R_hi := by dsimp [R_hi]; nlinarith [hMB_nn, hM₀_nn, hM₁_nn]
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
  rw [h_eq]
  exact hU₁.union hU₂

theorem isOpen_kwSafeOpenSet3 : IsOpen kwSafeOpenSet3 := by
  have h_eq23 : invariantCutDomain3 \ kwSurface23 =
      rotInv3 ⁻¹' (invariantCutDomain3 \ kwSurface12) := by
    ext W
    simp only [Set.mem_sdiff, Set.mem_preimage, kwSurface23, kwSurface12, Set.mem_ofPred_eq,
      rotInv3_mem_invariantCutDomain3_iff]
    constructor
    · rintro ⟨hW, h_not⟩
      refine ⟨hW, fun ⟨_, h_ang, r, hr, hpoly⟩ => h_not ⟨hW, ?_⟩⟩
      exact ⟨h_ang, r, hr, hpoly⟩
    · rintro ⟨hW, h_not⟩
      refine ⟨hW, fun ⟨_, h_ang, r, hr, hpoly⟩ => h_not ⟨hW, ?_⟩⟩
      exact ⟨h_ang, r, hr, hpoly⟩
  have h_eq31 : invariantCutDomain3 \ kwSurface31 =
      (rotInv3 ∘ rotInv3) ⁻¹' (invariantCutDomain3 \ kwSurface12) := by
    ext W
    simp only [Set.mem_sdiff, Set.mem_preimage, Function.comp_apply, kwSurface31, kwSurface12,
      Set.mem_ofPred_eq, rotInv3_mem_invariantCutDomain3_iff]
    have h0 : (rotInv3 (rotInv3 W)) 0 = W 2 := rfl
    have h1 : (rotInv3 (rotInv3 W)) 1 = W 0 := rfl
    have h2 : (rotInv3 (rotInv3 W)) 2 = W 1 := rfl
    rw [h0, h1, h2]
  have h_safe : kwSafeOpenSet3 = (invariantCutDomain3 \ kwSurface12) ∩
      ((invariantCutDomain3 \ kwSurface23) ∩ (invariantCutDomain3 \ kwSurface31)) := by
    ext W
    simp only [kwSafeOpenSet3, kwBoundaryUnion3, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
    tauto
  rw [h_safe, h_eq23, h_eq31]
  have h12 := isOpen_invariantCutDomain3_diff_kwSurface12
  exact h12.inter ((h12.preimage continuous_rotInv3).inter
    (h12.preimage (continuous_rotInv3.comp continuous_rotInv3)))

private lemma kallenWightmanPoly_swap (a b c : ℂ) (r : ℝ) :
    kallenWightmanPoly a b c r = kallenWightmanPoly b a c r := by
  dsimp [kallenWightmanPoly]
  ring

private lemma permInv3_triple (π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      permInv3 π W 0 = W a ∧ permInv3 π W 1 = W b ∧ permInv3 π W 2 = W c := by
  refine ⟨π 2 + 1, π 0 + 1, π 1 + 1, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · exact fun h => absurd (π.injective (add_right_cancel h)) (by decide)
  · exact fun h => absurd (π.injective (add_right_cancel h)) (by decide)
  · exact fun h => absurd (π.injective (add_right_cancel h)) (by decide)

lemma permInv3_mem_invariantCutDomain3 (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    permInv3 π W ∈ invariantCutDomain3 :=
  fun k => hW (((π (k + 2) : Fin 3) + 1 : Fin 3))

private lemma permInv3_comp_index (π : Equiv.Perm (Fin 3)) (k : Fin 3) :
    ((π (k + 2) : Fin 3) + 1 : Fin 3) = π (k + 2) + 1 := rfl

private lemma permInv3_triple_inj (π : Equiv.Perm (Fin 3)) :
    Function.Injective (fun k : Fin 3 => (π (k + 2) : Fin 3) + 1) := by
  intro i j hij
  have hij' : π (i + 2) = π (j + 2) := add_right_cancel hij
  exact add_right_cancel (π.injective hij')

private lemma kwBoundaryUnion3_iff_exists_distinct (W : Fin 3 → ℂ) :
    W ∈ kwBoundaryUnion3 ↔
    W ∈ invariantCutDomain3 ∧
      ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        Real.pi ≤ |cutArg (W a) + cutArg (W b)| ∧
        ∃ r : ℝ, 0 < r ∧ kallenWightmanPoly (W a) (W b) (W c) r = 0 := by
  constructor
  · intro hW
    rcases hW with (⟨hcut, hang, hr⟩ | ⟨hcut, hang, hr⟩) | ⟨hcut, hang, hr⟩
    · exact ⟨hcut, 0, 1, 2, by decide, by decide, by decide, hang, hr⟩
    · exact ⟨hcut, 1, 2, 0, by decide, by decide, by decide, hang, hr⟩
    · exact ⟨hcut, 2, 0, 1, by decide, by decide, by decide, hang, hr⟩
  · rintro ⟨hcut, a, b, c, hab, hac, hbc, hang, hr⟩
    have h_fin3 : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := fun y => by fin_cases y <;> simp
    rcases h_fin3 a with rfl | rfl | rfl <;>
      rcases h_fin3 b with rfl | rfl | rfl <;>
      rcases h_fin3 c with rfl | rfl | rfl
    all_goals
      try exact False.elim (hab rfl)
      try exact False.elim (hac rfl)
      try exact False.elim (hbc rfl)
    · exact Or.inl (Or.inl ⟨hcut, hang, hr⟩)
    · exact Or.inr ⟨hcut, by rwa [add_comm], by
        rcases hr with ⟨r, hr_pos, hpoly⟩
        exact ⟨r, hr_pos, by rwa [kallenWightmanPoly_swap]⟩⟩
    · exact Or.inl (Or.inl ⟨hcut, by rwa [add_comm], by
        rcases hr with ⟨r, hr_pos, hpoly⟩
        exact ⟨r, hr_pos, by rwa [kallenWightmanPoly_swap]⟩⟩)
    · exact Or.inl (Or.inr ⟨hcut, hang, hr⟩)
    · exact Or.inr ⟨hcut, hang, hr⟩
    · exact Or.inl (Or.inr ⟨hcut, by rwa [add_comm], by
        rcases hr with ⟨r, hr_pos, hpoly⟩
        exact ⟨r, hr_pos, by rwa [kallenWightmanPoly_swap]⟩⟩)

lemma kwBoundaryUnion3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ kwBoundaryUnion3) :
    permInv3 π W ∈ kwBoundaryUnion3 := by
  rw [kwBoundaryUnion3_iff_exists_distinct] at hW ⊢
  rcases hW with ⟨hcut, a, b, c, hab, hac, hbc, hang, hr⟩
  refine ⟨permInv3_mem_invariantCutDomain3 π hcut, ?_⟩
  let g : Fin 3 → Fin 3 := fun x => π⁻¹ (x + 2) + 1
  have hg_inj : Function.Injective g := fun x y hxy =>
    add_right_cancel (π⁻¹.injective (add_right_cancel hxy))
  have hg_eq : ∀ x : Fin 3, permInv3 π W (g x) = W x := fun x => by
    dsimp [permInv3, g]
    have h1 : ∀ y : Fin 3, y + 1 + 2 = y := fun y => by fin_cases y <;> decide
    have h2 : ∀ y : Fin 3, y + 2 + 1 = y := fun y => by fin_cases y <;> decide
    rw [h1]
    change W (π (π.symm (x + 2)) + 1) = W x
    rw [π.apply_symm_apply, h2]
  refine ⟨g a, g b, g c, hg_inj.ne hab, hg_inj.ne hac, hg_inj.ne hbc, ?_, ?_⟩
  · rwa [hg_eq a, hg_eq b]
  · rwa [hg_eq a, hg_eq b, hg_eq c]

lemma kwSafeOpenSet3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ kwSafeOpenSet3) :
    permInv3 π W ∈ kwSafeOpenSet3 := by
  refine ⟨permInv3_mem_invariantCutDomain3 π hW.1, fun h_bd => hW.2 ?_⟩
  have h_back := kwBoundaryUnion3_perm_invariant π⁻¹ h_bd
  have h_id : permInv3 π⁻¹ (permInv3 π W) = W := by
    ext k
    dsimp [permInv3]
    have h1 : ∀ y : Fin 3, y + 1 + 2 = y := fun y => by fin_cases y <;> decide
    have h2 : ∀ y : Fin 3, y + 2 + 1 = y := fun y => by fin_cases y <;> decide
    rw [h1]
    change W (π (π.symm (k + 2)) + 1) = W k
    rw [π.apply_symm_apply, h2]
  rwa [h_id] at h_back

lemma notMem_nonnegRealRay_real_mul {c : ℝ} (hc : 0 < c) {w : ℂ} :
    ((c : ℂ) * w) ∉ nonnegRealRay ↔ w ∉ nonnegRealRay := by
  constructor
  · intro h hray
    refine h ⟨?_, ?_⟩
    · simp [hray.1]
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hc.le hray.2
  · intro h ⟨him, hre⟩
    have him' : c * w.im = 0 := by simpa using him
    have hre' : 0 ≤ c * w.re := by simpa using hre
    exact h ⟨(mul_eq_zero.mp him').resolve_left hc.ne', nonneg_of_mul_nonneg_right hre' hc⟩

lemma cutArg_real_mul {c : ℝ} (hc : 0 < c) (w : ℂ) :
    cutArg ((c : ℂ) * w) = cutArg w := by
  dsimp [cutArg]
  have heq : -((c : ℂ) * w) = (c : ℂ) * (-w) := by ring
  rw [heq]
  exact Complex.arg_real_mul (-w) hc

lemma kwBoundaryUnion3_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ}
    (hW : W ∈ kwBoundaryUnion3) :
    ((c : ℂ) • W) ∈ kwBoundaryUnion3 := by
  rw [kwBoundaryUnion3_iff_exists_distinct] at hW ⊢
  rcases hW with ⟨hcut, a, b, i, hab, hai, hbi, hang, r, hr_pos, hpoly⟩
  refine ⟨fun k => (notMem_nonnegRealRay_real_mul hc).mpr (hcut k),
    a, b, i, hab, hai, hbi, ?_, c * r, mul_pos hc hr_pos, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, cutArg_real_mul hc] using hang
  · have hpoly' : kallenWightmanPoly ((c : ℂ) * W a) ((c : ℂ) * W b) ((c : ℂ) * W i) (c * r) =
        (c : ℂ) ^ 2 * kallenWightmanPoly (W a) (W b) (W i) r := by
      dsimp [kallenWightmanPoly]
      push_cast
      ring
    simpa [Pi.smul_apply, smul_eq_mul, hpoly] using hpoly'

lemma kwSafeOpenSet3_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ}
    (hW : W ∈ kwSafeOpenSet3) :
    ((c : ℂ) • W) ∈ kwSafeOpenSet3 := by
  refine ⟨fun k => (notMem_nonnegRealRay_real_mul hc).mpr (hW.1 k), fun h_bd => hW.2 ?_⟩
  have h_inv := kwBoundaryUnion3_scale_invariant (inv_pos.mpr hc) h_bd
  have h_eq : ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • W) = W := by
    ext k
    simp [Pi.smul_apply, smul_eq_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne']
  rwa [h_eq] at h_inv

lemma notMem_nonnegRealRay_conj {w : ℂ} :
    starRingEnd ℂ w ∉ nonnegRealRay ↔ w ∉ nonnegRealRay := by
  constructor
  · intro h ⟨him, hre⟩
    exact h ⟨by simpa using him, by simpa using hre⟩
  · intro h ⟨him, hre⟩
    have him' : -w.im = 0 := by simpa using him
    exact h ⟨by linarith, by simpa using hre⟩

lemma cutArg_conj {w : ℂ} (hw : w ∉ nonnegRealRay) :
    cutArg (starRingEnd ℂ w) = -cutArg w := by
  dsimp [cutArg]
  have hneg : -(starRingEnd ℂ w) = starRingEnd ℂ (-w) := (map_neg (starRingEnd ℂ) w).symm
  rw [hneg, Complex.arg_conj]
  exact ite_eq_right
    (Complex.slitPlane_arg_ne_pi (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp hw))

lemma kwBoundaryUnion3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ kwBoundaryUnion3) :
    conjInv3 W ∈ kwBoundaryUnion3 := by
  rw [kwBoundaryUnion3_iff_exists_distinct] at hW ⊢
  rcases hW with ⟨hcut, a, b, c, hab, hac, hbc, hang, r, hr_pos, hpoly⟩
  refine ⟨fun k => notMem_nonnegRealRay_conj.mpr (hcut k), a, b, c, hab, hac, hbc, ?_,
    r, hr_pos, ?_⟩
  · dsimp [conjInv3]
    rw [cutArg_conj (hcut a), cutArg_conj (hcut b), ← neg_add, abs_neg]
    exact hang
  · dsimp [conjInv3, kallenWightmanPoly] at hpoly ⊢
    have hc : starRingEnd ℂ ((r : ℂ) ^ 2 + (r : ℂ) * (W a + W b - W c) + W a * W b) = 0 := by
      rw [hpoly, map_zero]
    simpa only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal] using hc

lemma kwSafeOpenSet3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ kwSafeOpenSet3) :
    conjInv3 W ∈ kwSafeOpenSet3 := by
  refine ⟨fun k => notMem_nonnegRealRay_conj.mpr (hW.1 k), fun h_bd => hW.2 ?_⟩
  have h_back := kwBoundaryUnion3_conj_invariant h_bd
  have h_id : conjInv3 (conjInv3 W) = W := by
    ext k
    simp [conjInv3]
  rwa [h_id] at h_back

def jostNegOctant3 : Set (Fin 3 → ℂ) :=
  { W | ∀ k : Fin 3, (W k).im = 0 ∧ (W k).re < 0 }

lemma basePointInv3_mem_jostNegOctant3 : basePointInv3 ∈ jostNegOctant3 := by
  intro k
  fin_cases k
  · simp [basePointInv3]
  · simp [basePointInv3]
  · simp [basePointInv3]

lemma convex_jostNegOctant3 : Convex ℝ jostNegOctant3 := by
  intro W₁ h₁ W₂ h₂ a b ha hb hab k
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.add_re, Complex.mul_re,
    sub_zero]
  refine ⟨by rw [(h₁ k).1, (h₂ k).1]; ring, ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp [(h₂ k).2]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1_neg : a * (W₁ k).re < 0 := mul_neg_of_pos_of_neg ha_pos (h₁ k).2
    have h2_np : b * (W₂ k).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (h₂ k).2.le
    linarith

lemma cutArg_of_neg_real {w : ℂ} (him : w.im = 0) (hre : w.re < 0) :
    cutArg w = 0 := by
  dsimp [cutArg]
  have heq : -w = ((-w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  rw [heq]
  exact Complex.arg_ofReal_of_nonneg (by linarith)

lemma jostNegOctant3_subset_kwSafeOpenSet3 : jostNegOctant3 ⊆ kwSafeOpenSet3 := by
  intro W hW
  have hcut : W ∈ invariantCutDomain3 := fun k ⟨_, hre⟩ => by linarith [(hW k).2]
  refine ⟨hcut, fun h_bd => ?_⟩
  rw [kwBoundaryUnion3_iff_exists_distinct] at h_bd
  rcases h_bd with ⟨_, a, b, _, _, _, _, hang, _⟩
  rw [cutArg_of_neg_real (hW a).1 (hW a).2, cutArg_of_neg_real (hW b).1 (hW b).2,
    add_zero, abs_zero] at hang
  exact not_lt_of_ge hang Real.pi_pos

def kallenWightmanDomain3 : Set (Fin 3 → ℂ) :=
  connectedComponentIn kwSafeOpenSet3 basePointInv3

def kallenWightmanLift3 : Set (Fin 3 → Fin 4 → ℂ) :=
  invariantMap3 ⁻¹' kallenWightmanDomain3

lemma kallenWightmanDomain3_subset_kwSafeOpenSet3 :
    kallenWightmanDomain3 ⊆ kwSafeOpenSet3 :=
  fun _ hW => connectedComponentIn_subset _ _ hW

lemma kallenWightmanDomain3_subset_invariantCutDomain3 :
    kallenWightmanDomain3 ⊆ invariantCutDomain3 :=
  kallenWightmanDomain3_subset_kwSafeOpenSet3.trans fun _ hW => hW.1

lemma basePointInv3_mem_kallenWightmanDomain3 :
    basePointInv3 ∈ kallenWightmanDomain3 :=
  mem_connectedComponentIn (jostNegOctant3_subset_kwSafeOpenSet3 basePointInv3_mem_jostNegOctant3)

lemma isConnected_kallenWightmanDomain3 : IsConnected kallenWightmanDomain3 :=
  ⟨⟨basePointInv3, basePointInv3_mem_kallenWightmanDomain3⟩,
    (isPreconnected_connectedComponentIn : IsPreconnected kallenWightmanDomain3)⟩

lemma isPreconnected_subset_kallenWightmanDomain3 {S : Set (Fin 3 → ℂ)}
    (hS_pre : IsPreconnected S) (hS_sub : S ⊆ kwSafeOpenSet3)
    {W₀ : Fin 3 → ℂ} (hW₀_S : W₀ ∈ S) (hW₀_KW : W₀ ∈ kallenWightmanDomain3) :
    S ⊆ kallenWightmanDomain3 := by
  have h1 : S ⊆ connectedComponentIn kwSafeOpenSet3 W₀ :=
    hS_pre.subset_connectedComponentIn hW₀_S hS_sub
  have h_eq : connectedComponentIn kwSafeOpenSet3 basePointInv3 =
      connectedComponentIn kwSafeOpenSet3 W₀ :=
    connectedComponentIn_eq hW₀_KW
  intro W hW
  change W ∈ connectedComponentIn kwSafeOpenSet3 basePointInv3
  rw [h_eq]
  exact h1 hW

theorem isOpen_kallenWightmanDomain3 : IsOpen kallenWightmanDomain3 := by
  rw [Metric.isOpen_iff]
  intro W hW
  obtain ⟨r, hr, hr_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_kwSafeOpenSet3 W (kallenWightmanDomain3_subset_kwSafeOpenSet3 hW)
  exact ⟨r, hr, isPreconnected_subset_kallenWightmanDomain3 (convex_ball W r).isPreconnected
    hr_sub (Metric.mem_ball_self hr) hW⟩

theorem jostNegOctant3_subset_kallenWightmanDomain3 :
    jostNegOctant3 ⊆ kallenWightmanDomain3 :=
  isPreconnected_subset_kallenWightmanDomain3 convex_jostNegOctant3.isPreconnected
    jostNegOctant3_subset_kwSafeOpenSet3 basePointInv3_mem_jostNegOctant3
    basePointInv3_mem_kallenWightmanDomain3

theorem kallenWightmanDomain3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ kallenWightmanDomain3) :
    permInv3 π W ∈ kallenWightmanDomain3 := by
  have h_img_pre : IsPreconnected (permInv3 π '' kallenWightmanDomain3) :=
    isConnected_kallenWightmanDomain3.isPreconnected.image (permInv3 π)
      (continuous_permInv3 π).continuousOn
  have h_img_sub : permInv3 π '' kallenWightmanDomain3 ⊆ kwSafeOpenSet3 := by
    rintro _ ⟨W', hW', rfl⟩
    exact kwSafeOpenSet3_perm_invariant π (kallenWightmanDomain3_subset_kwSafeOpenSet3 hW')
  have h_base : permInv3 π basePointInv3 ∈ permInv3 π '' kallenWightmanDomain3 :=
    ⟨basePointInv3, basePointInv3_mem_kallenWightmanDomain3, rfl⟩
  have h_base_kw : permInv3 π basePointInv3 ∈ kallenWightmanDomain3 :=
    jostNegOctant3_subset_kallenWightmanDomain3
      (fun k => basePointInv3_mem_jostNegOctant3 (((π (k + 2) : Fin 3) + 1 : Fin 3)))
  exact isPreconnected_subset_kallenWightmanDomain3 h_img_pre h_img_sub h_base h_base_kw
    ⟨W, hW, rfl⟩

theorem kallenWightmanDomain3_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ}
    (hW : W ∈ kallenWightmanDomain3) :
    ((c : ℂ) • W) ∈ kallenWightmanDomain3 := by
  let S_map : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun W' => (c : ℂ) • W'
  have h_cont : Continuous S_map :=
    (continuous_const : Continuous (fun _ : Fin 3 → ℂ => (c : ℂ))).smul continuous_id
  have h_img_pre : IsPreconnected (S_map '' kallenWightmanDomain3) :=
    isConnected_kallenWightmanDomain3.isPreconnected.image S_map h_cont.continuousOn
  have h_img_sub : S_map '' kallenWightmanDomain3 ⊆ kwSafeOpenSet3 := by
    rintro _ ⟨W', hW', rfl⟩
    exact kwSafeOpenSet3_scale_invariant hc (kallenWightmanDomain3_subset_kwSafeOpenSet3 hW')
  have h_base : S_map basePointInv3 ∈ S_map '' kallenWightmanDomain3 :=
    ⟨basePointInv3, basePointInv3_mem_kallenWightmanDomain3, rfl⟩
  have h_base_kw : S_map basePointInv3 ∈ kallenWightmanDomain3 := by
    refine jostNegOctant3_subset_kallenWightmanDomain3 fun k => ?_
    have hk := basePointInv3_mem_jostNegOctant3 k
    refine ⟨by simp [S_map, hk.1], ?_⟩
    simp only [S_map, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg hc hk.2
  exact isPreconnected_subset_kallenWightmanDomain3 h_img_pre h_img_sub h_base h_base_kw
    ⟨W, hW, rfl⟩

theorem kallenWightmanDomain3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ kallenWightmanDomain3) :
    conjInv3 W ∈ kallenWightmanDomain3 := by
  have h_img_pre : IsPreconnected (conjInv3 '' kallenWightmanDomain3) :=
    isConnected_kallenWightmanDomain3.isPreconnected.image conjInv3 continuous_conjInv3.continuousOn
  have h_img_sub : conjInv3 '' kallenWightmanDomain3 ⊆ kwSafeOpenSet3 := by
    rintro _ ⟨W', hW', rfl⟩
    exact kwSafeOpenSet3_conj_invariant (kallenWightmanDomain3_subset_kwSafeOpenSet3 hW')
  have h_base : conjInv3 basePointInv3 ∈ conjInv3 '' kallenWightmanDomain3 :=
    ⟨basePointInv3, basePointInv3_mem_kallenWightmanDomain3, rfl⟩
  have h_base_eq : conjInv3 basePointInv3 = basePointInv3 := by
    ext k
    fin_cases k
    · simp [conjInv3, basePointInv3]
    · simp [conjInv3, basePointInv3]
    · change starRingEnd ℂ (-((4 : ℝ) : ℂ)) = -((4 : ℝ) : ℂ)
      rw [map_neg, Complex.conj_ofReal]
  have h_base_kw : conjInv3 basePointInv3 ∈ kallenWightmanDomain3 := by
    rw [h_base_eq]
    exact basePointInv3_mem_kallenWightmanDomain3
  exact isPreconnected_subset_kallenWightmanDomain3 h_img_pre h_img_sub h_base h_base_kw
    ⟨W, hW, rfl⟩

theorem isOpen_kallenWightmanLift3 : IsOpen kallenWightmanLift3 :=
  isOpen_kallenWightmanDomain3.preimage continuous_invariantMap3

theorem isConnected_kallenWightmanLift3 : IsConnected kallenWightmanLift3 :=
  isConnected_preimage_invariantMap3 kallenWightmanDomain3_subset_invariantCutDomain3
    isConnected_kallenWightmanDomain3

theorem kallenWightmanLift3_subset_pairwiseCutDomain :
    kallenWightmanLift3 ⊆ pairwiseCutDomain 3 := by
  intro z hz
  rw [pairwiseCutDomain_three_eq_preimage_invariantCutDomain3]
  exact kallenWightmanDomain3_subset_invariantCutDomain3 hz

lemma kallenWightmanLift3_add_const (c : Fin 4 → ℂ) {z : Fin 3 → Fin 4 → ℂ}
    (hz : z ∈ kallenWightmanLift3) :
    (fun i => z i + c) ∈ kallenWightmanLift3 := by
  change invariantMap3 (fun i => z i + c) ∈ kallenWightmanDomain3
  rw [invariantMap3_add_const]
  exact hz

lemma kallenWightmanLift3_lorentz_invariant (Λ : SpecialSpecialComplexLorentzGroup)
    {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ kallenWightmanLift3) :
    (Λ • z) ∈ kallenWightmanLift3 := by
  change invariantMap3 (Λ • z) ∈ kallenWightmanDomain3
  rw [invariantMap3_lorentz_invariant]
  exact hz

lemma kallenWightmanLift3_perm_invariant (π : Equiv.Perm (Fin 3)) {z : Fin 3 → Fin 4 → ℂ}
    (hz : z ∈ kallenWightmanLift3) :
    (z ∘ π) ∈ kallenWightmanLift3 := by
  change invariantMap3 (z ∘ π) ∈ kallenWightmanDomain3
  rw [invariantMap3_perm]
  exact kallenWightmanDomain3_perm_invariant π hz

lemma kallenWightmanLift3_scale_invariant {c : ℝ} (hc : 0 < c) {z : Fin 3 → Fin 4 → ℂ}
    (hz : z ∈ kallenWightmanLift3) :
    ((c : ℂ) • z) ∈ kallenWightmanLift3 := by
  change invariantMap3 ((c : ℂ) • z) ∈ kallenWightmanDomain3
  have h_inv : invariantMap3 ((c : ℂ) • z) = ((c ^ 2 : ℝ) : ℂ) • invariantMap3 z := by
    ext k
    fin_cases k
    · change complexMinkowskiSq ((c : ℂ) • z 0 - (c : ℂ) • z 1) =
          ((c ^ 2 : ℝ) : ℂ) * complexMinkowskiSq (z 0 - z 1)
      rw [← smul_sub, complexMinkowskiSq_smul]
      push_cast
      ring
    · change complexMinkowskiSq ((c : ℂ) • z 1 - (c : ℂ) • z 2) =
          ((c ^ 2 : ℝ) : ℂ) * complexMinkowskiSq (z 1 - z 2)
      rw [← smul_sub, complexMinkowskiSq_smul]
      push_cast
      ring
    · change complexMinkowskiSq ((c : ℂ) • z 0 - (c : ℂ) • z 2) =
          ((c ^ 2 : ℝ) : ℂ) * complexMinkowskiSq (z 0 - z 2)
      rw [← smul_sub, complexMinkowskiSq_smul]
      push_cast
      ring
  rw [h_inv]
  exact kallenWightmanDomain3_scale_invariant (sq_pos_of_pos hc) hz

private lemma not_kwSurface_of_prod_zero {b₁ b₂ c₁ c₂ W_a W_b : ℂ}
    (hb₁ : 0 < -b₁.im) (hb₂ : 0 < -b₂.im)
    (hc₁ : 0 < -c₁.im) (hc₂ : 0 < -c₂.im)
    (hWa : W_a = b₁ * b₂) (hWb : W_b = c₁ * c₂)
    {r : ℝ} (hr : 0 < r)
    (h_or : (r : ℂ) + c₁ * b₂ = 0 ∨ (r : ℂ) + b₁ * c₂ = 0) :
    |cutArg W_a + cutArg W_b| < Real.pi := by
  rcases h_or with h1 | h2
  · have hmul : c₁ * b₂ = -(r : ℂ) := eq_neg_of_add_eq_zero_right h1
    have h0 : Real.pi + Complex.arg c₁ + Complex.arg b₂ = 0 := by
      have hc0 := cutArg_prod_of_neg_im hc₁ hb₂
      rw [hmul, cutArg_of_neg_real (by simp) (by simpa using neg_lt_zero.mpr hr)] at hc0
      exact hc0.symm
    have hsum : cutArg W_a + cutArg W_b =
        Real.pi + Complex.arg b₁ + Complex.arg c₂ := by
      rw [hWa, hWb, cutArg_prod_of_neg_im hb₁ hb₂, cutArg_prod_of_neg_im hc₁ hc₂]
      linarith
    have hb1_lt := arg_of_neg_im_pos hb₁
    have hc2_lt := arg_of_neg_im_pos hc₂
    rw [hsum, abs_lt]
    constructor <;> linarith [hb1_lt.1, hb1_lt.2, hc2_lt.1, hc2_lt.2]
  · have hmul : b₁ * c₂ = -(r : ℂ) := eq_neg_of_add_eq_zero_right h2
    have h0 : Real.pi + Complex.arg b₁ + Complex.arg c₂ = 0 := by
      have hc0 := cutArg_prod_of_neg_im hb₁ hc₂
      rw [hmul, cutArg_of_neg_real (by simp) (by simpa using neg_lt_zero.mpr hr)] at hc0
      exact hc0.symm
    have hsum : cutArg W_a + cutArg W_b =
        Real.pi + Complex.arg c₁ + Complex.arg b₂ := by
      rw [hWa, hWb, cutArg_prod_of_neg_im hb₁ hb₂, cutArg_prod_of_neg_im hc₁ hc₂]
      linarith
    have hc1_lt := arg_of_neg_im_pos hc₁
    have hb2_lt := arg_of_neg_im_pos hb₂
    rw [hsum, abs_lt]
    constructor <;> linarith [hc1_lt.1, hc1_lt.2, hb2_lt.1, hb2_lt.2]

lemma invariantExtendedTube3_subset_kwSafeOpenSet3 :
    invariantExtendedTube3 ⊆ kwSafeOpenSet3 := by
  intro W hW
  have h_cut : W ∈ invariantCutDomain3 := fun k => by
    rcases hW with ⟨z, hz, rfl⟩
    exact (mem_pairwiseCutDomain_three_iff z).mp
      (extended_tube_subset_pairwiseCutDomain 3 hz) k
  refine ⟨h_cut, ?_⟩
  rintro ((⟨_, _, r, hr, hpoly⟩ | ⟨_, h_ang, r, hr, hpoly⟩) | ⟨_, h_ang, r, hr, hpoly⟩)
  · exact invariantExtendedTube3_kwPoly_ne_zero hW hr.le hpoly
  · have h11 : W ∈ invariantTube11D3 := by rwa [← invariantExtendedTube3_eq_invariantTube11D3]
    rcases h11 with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
    let u₁ : ℂ := ζ₁ + ξ₁
    let u₂ : ℂ := ζ₂ + ξ₂
    have hu₁ : 0 < -u₁.im := by simp [u₁]; linarith
    have hu₂ : 0 < -u₂.im := by simp [u₂]; linarith
    have h_fac : ((r : ℂ) + u₁ * ξ₂) * ((r : ℂ) + ξ₁ * u₂) =
        kallenWightmanPoly (W 1) (W 2) (W 0) r := by
      dsimp [kallenWightmanPoly, u₁, u₂]
      rw [hW0, hW1, hW2]
      ring
    have h_lt := not_kwSurface_of_prod_zero hξ₁ hξ₂ hu₁ hu₂ hW1 hW2 hr
      (mul_eq_zero.mp (h_fac.trans hpoly))
    exact not_lt_of_ge h_ang h_lt
  · have h11 : W ∈ invariantTube11D3 := by rwa [← invariantExtendedTube3_eq_invariantTube11D3]
    rcases h11 with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
    let u₁ : ℂ := ζ₁ + ξ₁
    let u₂ : ℂ := ζ₂ + ξ₂
    have hu₁ : 0 < -u₁.im := by simp [u₁]; linarith
    have hu₂ : 0 < -u₂.im := by simp [u₂]; linarith
    have h_fac : ((r : ℂ) + ζ₁ * u₂) * ((r : ℂ) + u₁ * ζ₂) =
        kallenWightmanPoly (W 2) (W 0) (W 1) r := by
      dsimp [kallenWightmanPoly, u₁, u₂]
      rw [hW0, hW1, hW2]
      ring
    have h_lt := not_kwSurface_of_prod_zero hu₁ hu₂ hζ₁ hζ₂ hW2 hW0 hr
      (mul_eq_zero.mp (h_fac.trans hpoly))
    exact not_lt_of_ge h_ang h_lt

lemma invariantPermutedTube3_subset_kwSafeOpenSet3 :
    invariantPermutedTube3 ⊆ kwSafeOpenSet3 := by
  intro W hW
  rw [invariantPermutedTube3_eq_union_perm] at hW
  rcases Set.mem_iUnion.mp hW with ⟨π, hπ⟩
  have h_safe := invariantExtendedTube3_subset_kwSafeOpenSet3 hπ
  have h_back := kwSafeOpenSet3_perm_invariant π⁻¹ h_safe
  have h_id : permInv3 π⁻¹ (permInv3 π W) = W := by
    ext k
    dsimp [permInv3]
    have h1 : ∀ y : Fin 3, y + 1 + 2 = y := fun y => by fin_cases y <;> decide
    have h2 : ∀ y : Fin 3, y + 2 + 1 = y := fun y => by fin_cases y <;> decide
    rw [h1]
    change W (π (π.symm (k + 2)) + 1) = W k
    rw [π.apply_symm_apply, h2]
  rwa [h_id] at h_back

theorem invariantPermutedTube3_subset_kallenWightmanDomain3 :
    invariantPermutedTube3 ⊆ kallenWightmanDomain3 := by
  have h_base1 : permInv3 (1 : Equiv.Perm (Fin 3)) basePointInv3 = basePointInv3 := by
    ext k; fin_cases k <;> rfl
  have h_base : basePointInv3 ∈ invariantPermutedTube3 := by
    rw [invariantPermutedTube3_eq_union_perm]
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [Set.mem_preimage, h_base1]
    exact invariantTube11D3_subset_invariantExtendedTube3 basePointInv3_mem_invariantTube11D3
  exact isPreconnected_subset_kallenWightmanDomain3
    isConnected_invariantPermutedTube3.isPreconnected
    invariantPermutedTube3_subset_kwSafeOpenSet3 h_base basePointInv3_mem_kallenWightmanDomain3

theorem permutedExtendedTube_three_subset_kallenWightmanLift3 :
    permutedExtendedTube 3 ⊆ kallenWightmanLift3 := by
  intro z hz
  rw [kallenWightmanLift3, Set.mem_preimage]
  exact invariantPermutedTube3_subset_kallenWightmanDomain3 ⟨z, hz, rfl⟩

private lemma neg_sq_ordered_mem_invariantTube11D3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbc : b ≤ c) :
    ![-((a ^ 2 : ℝ) : ℂ), -((b ^ 2 : ℝ) : ℂ), -((c ^ 2 : ℝ) : ℂ)] ∈ invariantTube11D3 := by
  by_cases htri : c ≤ a + b
  · have hpos1 : 0 < c - (a - b) := by linarith
    have hpos2 : 0 < c + (a - b) := by linarith
    have hdiff_pos : 0 < c ^ 2 - (a - b) ^ 2 := by
      have heq : c ^ 2 - (a - b) ^ 2 = (c - (a - b)) * (c + (a - b)) := by ring
      rw [heq]
      exact mul_pos hpos1 hpos2
    have hsum_nn : 0 ≤ (a + b) ^ 2 - c ^ 2 := by
      have heq : (a + b) ^ 2 - c ^ 2 = (a + b - c) * (a + b + c) := by ring
      rw [heq]
      exact mul_nonneg (by linarith) (by linarith)
    let p : ℝ := Real.sqrt ((c ^ 2 - (a - b) ^ 2) / (4 * a * b))
    let q : ℝ := Real.sqrt (((a + b) ^ 2 - c ^ 2) / (4 * a * b))
    have hp_pos : 0 < p := Real.sqrt_pos.mpr (div_pos hdiff_pos (by positivity))
    have hp_sq : p ^ 2 = (c ^ 2 - (a - b) ^ 2) / (4 * a * b) :=
      Real.sq_sqrt (div_nonneg hdiff_pos.le (by positivity))
    have hq_sq : q ^ 2 = ((a + b) ^ 2 - c ^ 2) / (4 * a * b) :=
      Real.sq_sqrt (div_nonneg hsum_nn (by positivity))
    have hpq_one : p ^ 2 + q ^ 2 = 1 := by
      rw [hp_sq, hq_sq]
      field_simp [ha.ne', hb.ne']
      ring
    have hcpq : (a - b) ^ 2 * q ^ 2 + (a + b) ^ 2 * p ^ 2 = c ^ 2 := by
      rw [hp_sq, hq_sq]
      field_simp [ha.ne', hb.ne']
      ring
    let ζ₁ : ℂ := (a : ℂ) * ((q : ℂ) - Complex.I * (p : ℂ))
    let ζ₂ : ℂ := (a : ℂ) * (-(q : ℂ) - Complex.I * (p : ℂ))
    let ξ₁ : ℂ := (b : ℂ) * (-(q : ℂ) - Complex.I * (p : ℂ))
    let ξ₂ : ℂ := (b : ℂ) * ((q : ℂ) - Complex.I * (p : ℂ))
    refine ⟨ζ₁, ζ₂, ξ₁, ξ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ζ₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
        one_mul, mul_zero, add_zero]
      nlinarith [ha, hp_pos]
    · simp only [ζ₂, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re,
        Complex.I_im, zero_mul, sub_zero, one_mul, mul_zero, add_zero]
      nlinarith [ha, hp_pos]
    · simp only [ξ₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re,
        Complex.I_im, zero_mul, sub_zero, one_mul, mul_zero, add_zero]
      nlinarith [hb, hp_pos]
    · simp only [ξ₂, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
        one_mul, mul_zero, add_zero]
      nlinarith [hb, hp_pos]
    · have hpqC : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast hpq_one
      dsimp [ζ₁, ζ₂]
      symm
      push_cast
      calc (a : ℂ) * ((q : ℂ) - Complex.I * (p : ℂ)) *
            ((a : ℂ) * (-(q : ℂ) - Complex.I * (p : ℂ)))
          = -(a : ℂ) ^ 2 * ((q : ℂ) ^ 2 - Complex.I ^ 2 * (p : ℂ) ^ 2) := by ring
        _ = -(a : ℂ) ^ 2 * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
        _ = -(a : ℂ) ^ 2 := by rw [hpqC, mul_one]
    · have hpqC : (p : ℂ) ^ 2 + (q : ℂ) ^ 2 = 1 := by exact_mod_cast hpq_one
      dsimp [ξ₁, ξ₂]
      symm
      push_cast
      calc (b : ℂ) * (-(q : ℂ) - Complex.I * (p : ℂ)) *
            ((b : ℂ) * ((q : ℂ) - Complex.I * (p : ℂ)))
          = -(b : ℂ) ^ 2 * ((q : ℂ) ^ 2 - Complex.I ^ 2 * (p : ℂ) ^ 2) := by ring
        _ = -(b : ℂ) ^ 2 * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
        _ = -(b : ℂ) ^ 2 := by rw [hpqC, mul_one]
    · have hcpqC : ((a - b : ℝ) : ℂ) ^ 2 * (q : ℂ) ^ 2 + ((a + b : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ 2 =
          (c : ℂ) ^ 2 := by exact_mod_cast hcpq
      dsimp [ζ₁, ζ₂, ξ₁, ξ₂]
      symm
      push_cast at hcpqC ⊢
      calc ((a : ℂ) * ((q : ℂ) - Complex.I * (p : ℂ)) +
            (b : ℂ) * (-(q : ℂ) - Complex.I * (p : ℂ))) *
            ((a : ℂ) * (-(q : ℂ) - Complex.I * (p : ℂ)) +
            (b : ℂ) * ((q : ℂ) - Complex.I * (p : ℂ)))
          = -(((a : ℂ) - (b : ℂ)) ^ 2 * (q : ℂ) ^ 2 -
              Complex.I ^ 2 * ((a : ℂ) + (b : ℂ)) ^ 2 * (p : ℂ) ^ 2) := by ring
        _ = -(((a : ℂ) - (b : ℂ)) ^ 2 * (q : ℂ) ^ 2 + ((a : ℂ) + (b : ℂ)) ^ 2 * (p : ℂ) ^ 2) := by
            rw [Complex.I_sq]; ring
        _ = -(c : ℂ) ^ 2 := by rw [hcpqC]
  · push Not at htri
    let d : ℝ := c ^ 2 - a ^ 2 - b ^ 2
    have hd_gt : 2 * a * b < d := by dsimp [d]; nlinarith
    have hdisc_pos : 0 < d ^ 2 - 4 * a ^ 2 * b ^ 2 := by
      have heq : d ^ 2 - 4 * a ^ 2 * b ^ 2 = (d - 2 * a * b) * (d + 2 * a * b) := by ring
      rw [heq]
      exact mul_pos (by linarith) (by linarith [mul_pos ha hb])
    let s : ℝ := Real.sqrt (d ^ 2 - 4 * a ^ 2 * b ^ 2)
    have hs_sq : s ^ 2 = d ^ 2 - 4 * a ^ 2 * b ^ 2 := Real.sq_sqrt hdisc_pos.le
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    let lam : ℝ := (d + s) / (2 * a * b)
    have hlam_pos : 0 < lam := div_pos (by linarith [mul_pos ha hb]) (by positivity)
    have hds_ne : d + s ≠ 0 := by linarith [mul_pos ha hb]
    have h_quad : (d + s) ^ 2 + 4 * a ^ 2 * b ^ 2 = 2 * d * (d + s) := by
      linear_combination hs_sq
    have hlam_sum : a * b * (lam + lam⁻¹) = d := by
      dsimp [lam]
      calc a * b * ((d + s) / (2 * a * b) + ((d + s) / (2 * a * b))⁻¹)
          = ((d + s) ^ 2 + 4 * a ^ 2 * b ^ 2) / (2 * (d + s)) := by
              field_simp [ha.ne', hb.ne', hds_ne]
              ring
        _ = (2 * d * (d + s)) / (2 * (d + s)) := by rw [h_quad]
        _ = d := by field_simp [hds_ne]
    let ζ₁ : ℂ := -Complex.I * ((a * lam : ℝ) : ℂ)
    let ζ₂ : ℂ := -Complex.I * ((a * lam⁻¹ : ℝ) : ℂ)
    let ξ₁ : ℂ := -Complex.I * (b : ℂ)
    let ξ₂ : ℂ := -Complex.I * (b : ℂ)
    refine ⟨ζ₁, ζ₂, ξ₁, ξ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [ζ₁]
      rw [neg_mul, Complex.neg_im, Complex.mul_im]
      simp [mul_pos ha hlam_pos]
    · dsimp [ζ₂]
      rw [neg_mul, Complex.neg_im, Complex.mul_im]
      simp [mul_pos ha (inv_pos.mpr hlam_pos)]
    · simp [ξ₁, hb]
    · simp [ξ₂, hb]
    · dsimp [ζ₁, ζ₂]
      symm
      push_cast
      calc (-Complex.I * ((a : ℂ) * (lam : ℂ))) * (-Complex.I * ((a : ℂ) * (lam : ℂ)⁻¹))
          = Complex.I ^ 2 * (a : ℂ) ^ 2 * ((lam : ℂ) * (lam : ℂ)⁻¹) := by ring
        _ = -1 * (a : ℂ) ^ 2 * 1 := by
            rw [Complex.I_sq, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlam_pos.ne')]
        _ = -(a : ℂ) ^ 2 := by ring
    · dsimp [ξ₁, ξ₂]
      symm
      push_cast
      calc (-Complex.I * (b : ℂ)) * (-Complex.I * (b : ℂ)) = Complex.I ^ 2 * (b : ℂ) ^ 2 := by ring
        _ = -(b : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    · have hlam_sumC : (a : ℂ) * (b : ℂ) * ((lam : ℂ) + (lam : ℂ)⁻¹) = (c : ℂ) ^ 2 -
          (a : ℂ) ^ 2 - (b : ℂ) ^ 2 := by
        have hc' := congrArg Complex.ofReal hlam_sum
        dsimp [d] at hc'
        push_cast at hc'
        exact hc'
      have hlam_invC : (lam : ℂ) * (lam : ℂ)⁻¹ = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
      dsimp [ζ₁, ζ₂, ξ₁, ξ₂]
      symm
      push_cast
      calc (-Complex.I * ((a : ℂ) * (lam : ℂ)) + -Complex.I * (b : ℂ)) *
            (-Complex.I * ((a : ℂ) * (lam : ℂ)⁻¹) + -Complex.I * (b : ℂ))
          = Complex.I ^ 2 * ((a : ℂ) ^ 2 * ((lam : ℂ) * (lam : ℂ)⁻¹) + (b : ℂ) ^ 2 +
              (a : ℂ) * (b : ℂ) * ((lam : ℂ) + (lam : ℂ)⁻¹)) := by ring
        _ = -((a : ℂ) ^ 2 * 1 + (b : ℂ) ^ 2 + ((c : ℂ) ^ 2 - (a : ℂ) ^ 2 - (b : ℂ) ^ 2)) := by
            rw [Complex.I_sq, hlam_invC, hlam_sumC]; ring
        _ = -(c : ℂ) ^ 2 := by ring

theorem jostNegOctant3_subset_invariantPermutedTube3 :
    jostNegOctant3 ⊆ invariantPermutedTube3 := by
  intro W hW
  let a0 : ℝ := Real.sqrt (-(W 0).re)
  let a1 : ℝ := Real.sqrt (-(W 1).re)
  let a2 : ℝ := Real.sqrt (-(W 2).re)
  have ha0 : 0 < a0 := Real.sqrt_pos.mpr (by linarith [(hW 0).2])
  have ha1 : 0 < a1 := Real.sqrt_pos.mpr (by linarith [(hW 1).2])
  have ha2 : 0 < a2 := Real.sqrt_pos.mpr (by linarith [(hW 2).2])
  have hsq : ∀ k : Fin 3, W k = -(((Real.sqrt (-(W k).re) ^ 2 : ℝ) : ℂ)) := fun k => by
    have hre : Real.sqrt (-(W k).re) ^ 2 = -(W k).re := Real.sq_sqrt (by linarith [(hW k).2])
    apply Complex.ext
    · rw [Complex.neg_re, Complex.ofReal_re, hre, neg_neg]
    · rw [Complex.neg_im, Complex.ofReal_im, neg_zero]
      exact (hW k).1
  rw [invariantPermutedTube3_eq_union_perm]
  have h_mem_perm : ∀ π : Equiv.Perm (Fin 3),
      permInv3 π W ∈ invariantTube11D3 →
      W ∈ ⋃ π' : Equiv.Perm (Fin 3), permInv3 π' ⁻¹' invariantExtendedTube3 := fun π h =>
    Set.mem_iUnion.mpr ⟨π, by
      rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3]
      exact h⟩
  rcases le_total a0 a2 with h02 | h20
  · rcases le_total a1 a2 with h12 | h21
    · refine h_mem_perm 1 ?_
      have h_eq : permInv3 1 W = ![W 0, W 1, W 2] := by ext k; fin_cases k <;> rfl
      rw [h_eq, hsq 0, hsq 1, hsq 2]
      exact neg_sq_ordered_mem_invariantTube11D3 ha0 ha1 h02 h12
    · refine h_mem_perm (Equiv.swap 0 1) ?_
      have h_eq : permInv3 (Equiv.swap 0 1) W = ![W 0, W 2, W 1] := by ext k; fin_cases k <;> rfl
      rw [h_eq, hsq 0, hsq 2, hsq 1]
      exact neg_sq_ordered_mem_invariantTube11D3 ha0 ha2 (h02.trans h21) h21
  · rcases le_total a1 a0 with h10 | h01
    · refine h_mem_perm (Equiv.swap 1 2) ?_
      have h_eq : permInv3 (Equiv.swap 1 2) W = ![W 2, W 1, W 0] := by ext k; fin_cases k <;> rfl
      rw [h_eq, hsq 2, hsq 1, hsq 0]
      exact neg_sq_ordered_mem_invariantTube11D3 ha2 ha1 h20 h10
    · refine h_mem_perm (Equiv.swap 0 1) ?_
      have h_eq : permInv3 (Equiv.swap 0 1) W = ![W 0, W 2, W 1] := by ext k; fin_cases k <;> rfl
      rw [h_eq, hsq 0, hsq 2, hsq 1]
      exact neg_sq_ordered_mem_invariantTube11D3 ha0 ha2 h01 (h20.trans h01)

def negReCone3 : Set (Fin 3 → ℂ) :=
  { W | ∀ k : Fin 3, (W k).re < 0 }

lemma convex_negReCone3 : Convex ℝ negReCone3 := by
  intro W₁ h₁ W₂ h₂ a b ha hb hab k
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp [h₂ k]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1_neg : a * (W₁ k).re < 0 := mul_neg_of_pos_of_neg ha_pos (h₁ k)
    have h2_np : b * (W₂ k).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (h₂ k).le
    linarith

lemma negReCone3_subset_kwSafeOpenSet3 : negReCone3 ⊆ kwSafeOpenSet3 := by
  intro W hW
  have hcut : W ∈ invariantCutDomain3 := fun k ⟨_, hre⟩ => by linarith [hW k]
  refine ⟨hcut, fun h_bd => ?_⟩
  rw [kwBoundaryUnion3_iff_exists_distinct] at h_bd
  rcases h_bd with ⟨_, a, b, _, _, _, _, hang, _⟩
  have h_abs_a : |cutArg (W a)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa using neg_pos.mpr (hW a)))
  have h_abs_b : |cutArg (W b)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa using neg_pos.mpr (hW b)))
  have h_lt : |cutArg (W a) + cutArg (W b)| < Real.pi := by
    calc |cutArg (W a) + cutArg (W b)|
        ≤ |cutArg (W a)| + |cutArg (W b)| := abs_add_le _ _
      _ < Real.pi / 2 + Real.pi / 2 := add_lt_add h_abs_a h_abs_b
      _ = Real.pi := add_halves _
  exact not_lt_of_ge hang h_lt

theorem negReCone3_subset_kallenWightmanDomain3 :
    negReCone3 ⊆ kallenWightmanDomain3 := by
  have h_base : basePointInv3 ∈ negReCone3 := fun k => by fin_cases k <;> simp [basePointInv3]
  exact isPreconnected_subset_kallenWightmanDomain3 convex_negReCone3.isPreconnected
    negReCone3_subset_kwSafeOpenSet3 h_base basePointInv3_mem_kallenWightmanDomain3

def acuteEqualPhaseSlice3 : Set (Fin 3 → ℂ) :=
  { W | ∃ (θ : ℝ) (R : Fin 3 → ℝ),
    θ ∈ Set.Ioo (-Real.pi) Real.pi ∧ (∀ k : Fin 3, 0 < R k) ∧
    R 2 < R 0 + R 1 ∧ R 0 < R 1 + R 2 ∧ R 1 < R 2 + R 0 ∧
    ∀ k : Fin 3, W k = -((R k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) }

def equilateralCutDiag3 : Set (Fin 3 → ℂ) :=
  { W | ∃ w : ℂ, w ∉ nonnegRealRay ∧ W = fun _ => w }

private lemma acute_phase_pair_not_kwSurface {Ra Rb Rc t : ℝ} (hRa : 0 < Ra) (hRb : 0 < Rb)
    (htri : Rc < Ra + Rb) (ht : t ∈ Set.Ioo (-Real.pi) Real.pi)
    (h_ge : Real.pi ≤ |2 * t|) {r : ℝ} (hr : 0 < r)
    (hpoly : kallenWightmanPoly
      (-((Ra : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
      (-((Rb : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
      (-((Rc : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) r = 0) :
    False := by
  let e : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  let en : ℂ := Complex.exp (((-t : ℝ) : ℂ) * Complex.I)
  have he_en : e * en = 1 := by
    dsimp [e, en]
    rw [← Complex.exp_add]
    have h0 : (t : ℂ) * Complex.I + ((-t : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero]
  have hmul : kallenWightmanPoly (-(Ra : ℂ) * e) (-(Rb : ℂ) * e) (-(Rc : ℂ) * e) r * en =
      (r : ℂ) ^ 2 * en - (r : ℂ) * ((Ra + Rb - Rc : ℝ) : ℂ) +
        ((Ra * Rb : ℝ) : ℂ) * e := by
    dsimp [kallenWightmanPoly]
    push_cast
    calc ((r : ℂ) ^ 2 + (r : ℂ) * (-(Ra : ℂ) * e + -(Rb : ℂ) * e - -(Rc : ℂ) * e) +
          (-(Ra : ℂ) * e) * (-(Rb : ℂ) * e)) * en
        = (r : ℂ) ^ 2 * en - (r : ℂ) * ((Ra : ℂ) + (Rb : ℂ) - (Rc : ℂ)) * (e * en) +
            ((Ra : ℂ) * (Rb : ℂ)) * (e * (e * en)) := by ring
      _ = (r : ℂ) ^ 2 * en - (r : ℂ) * ((Ra : ℂ) + (Rb : ℂ) - (Rc : ℂ)) +
            ((Ra : ℂ) * (Rb : ℂ)) * e := by rw [he_en, mul_one, mul_one]
  have hz_eq : (r : ℂ) ^ 2 * en - (r : ℂ) * ((Ra + Rb - Rc : ℝ) : ℂ) +
      ((Ra * Rb : ℝ) : ℂ) * e = 0 := by
    have hpoly' : kallenWightmanPoly (-(Ra : ℂ) * e) (-(Rb : ℂ) * e) (-(Rc : ℂ) * e) r = 0 := by
      simpa only [neg_mul] using hpoly
    rw [← hmul, hpoly', zero_mul]
  have he_re : e.re = Real.cos t := by
    dsimp [e]
    rw [Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have he_im : e.im = Real.sin t := by
    dsimp [e]
    rw [Complex.exp_ofReal_mul_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hen_re : en.re = Real.cos t := by
    dsimp [en]
    rw [Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg]
    ring
  have hen_im : en.im = -Real.sin t := by
    dsimp [en]
    rw [Complex.exp_ofReal_mul_I, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.sin_neg]
    ring
  have him : (Ra * Rb - r ^ 2) * Real.sin t = 0 := by
    have hi := congrArg Complex.im hz_eq
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero, hen_im, he_im] at hi
    have hip : ((r : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    have hre_sq : ((r : ℂ) ^ 2).re = r ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hip, hre_sq] at hi
    linarith
  have ht_ne : t ≠ 0 := fun h0 => by
    rw [h0, mul_zero, abs_zero] at h_ge
    exact not_lt_of_ge h_ge Real.pi_pos
  have hsin_ne : Real.sin t ≠ 0 :=
    fun h => ht_ne ((Real.sin_eq_zero_iff_of_lt_of_lt ht.1 ht.2).mp h)
  have hr2 : r ^ 2 = Ra * Rb := by
    have hsub : Ra * Rb - r ^ 2 = 0 := (mul_eq_zero.mp him).resolve_right hsin_ne
    linarith
  have hre : (r ^ 2 + Ra * Rb) * Real.cos t - r * (Ra + Rb - Rc) = 0 := by
    have hrr := congrArg Complex.re hz_eq
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero, hen_re, he_re] at hrr
    have hip : ((r : ℂ) ^ 2).im = 0 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_im]
    have hre_sq : ((r : ℂ) ^ 2).re = r ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hip, hre_sq] at hrr
    linarith
  have hcos_np : Real.cos t ≤ 0 := by
    have h_abs : Real.pi / 2 ≤ |t| := by
      have : |2 * t| = 2 * |t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h_abs_le : |t| ≤ Real.pi + Real.pi / 2 := by
      have h1 : |t| < Real.pi := abs_lt.mpr ht
      linarith [Real.pi_pos]
    rcases le_or_gt 0 t with ht_nn | ht_neg
    · rw [abs_of_nonneg ht_nn] at h_abs h_abs_le
      exact Real.cos_nonpos_of_pi_div_two_le_of_le h_abs h_abs_le
    · rw [abs_of_neg ht_neg] at h_abs h_abs_le
      rw [← Real.cos_neg t]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le h_abs h_abs_le
  have h_le : (r ^ 2 + Ra * Rb) * Real.cos t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (add_nonneg (sq_nonneg r) (mul_pos hRa hRb).le) hcos_np
  have h_pos : 0 < r * (Ra + Rb - Rc) := mul_pos hr (sub_pos.mpr htri)
  linarith

theorem acuteEqualPhaseSlice3_subset_kallenWightmanDomain3 :
    acuteEqualPhaseSlice3 ⊆ kallenWightmanDomain3 := by
  rintro W ⟨θ, R, hθ, hR, htri2, htri0, htri1, hW⟩
  let γ : ℝ → Fin 3 → ℂ := fun t k => -((R k : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
  have hγ_cont : Continuous γ := continuous_pi fun k =>
    (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).neg
  have h_pre : IsPreconnected (γ '' Set.Ioo (-Real.pi) Real.pi) :=
    isPreconnected_Ioo.image γ hγ_cont.continuousOn
  have h_sub : γ '' Set.Ioo (-Real.pi) Real.pi ⊆ kwSafeOpenSet3 := by
    rintro _ ⟨t, ht, rfl⟩
    have hcut : γ t ∈ invariantCutDomain3 := by
      intro k ⟨him, hre⟩
      have him' : -(R k * Real.sin t) = 0 := by
        dsimp [γ] at him
        simp only [Complex.mul_im, Complex.exp_ofReal_mul_I, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
        linarith
      have hsin0 : Real.sin t = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp him')).resolve_left (hR k).ne'
      have ht0 : t = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt ht.1 ht.2).mp hsin0
      have hre' : 0 ≤ -(R k * Real.cos 0) := by
        dsimp [γ] at hre
        rw [ht0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
          Complex.ofReal_re] at hre
        simpa [Real.cos_zero] using hre
      rw [Real.cos_zero, mul_one] at hre'
      linarith [hR k]
    refine ⟨hcut, ?_⟩
    have h_arg : ∀ k : Fin 3, cutArg (γ t k) = t := fun k => cutArg_neg_mul_of_Ioo (hR k) ht
    rintro ((⟨_, h_ang, r, hr, hpoly⟩ | ⟨_, h_ang, r, hr, hpoly⟩) |
        ⟨_, h_ang, r, hr, hpoly⟩)
    · rw [h_arg 0, h_arg 1, ← two_mul] at h_ang
      exact acute_phase_pair_not_kwSurface (hR 0) (hR 1) htri2 ht h_ang hr hpoly
    · rw [h_arg 1, h_arg 2, ← two_mul] at h_ang
      exact acute_phase_pair_not_kwSurface (hR 1) (hR 2) htri0 ht h_ang hr hpoly
    · rw [h_arg 2, h_arg 0, ← two_mul] at h_ang
      exact acute_phase_pair_not_kwSurface (hR 2) (hR 0) htri1 ht h_ang hr hpoly
  have h0_mem : γ 0 ∈ γ '' Set.Ioo (-Real.pi) Real.pi :=
    ⟨0, ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩, rfl⟩
  have h0_kw : γ 0 ∈ kallenWightmanDomain3 := by
    refine jostNegOctant3_subset_kallenWightmanDomain3 fun k => ?_
    simp [γ, hR k]
  have hW_eq : γ θ = W := by
    ext k
    exact (hW k).symm
  rw [← hW_eq]
  exact isPreconnected_subset_kallenWightmanDomain3 h_pre h_sub h0_mem h0_kw ⟨θ, hθ, rfl⟩

theorem equilateralCutDiag3_subset_kallenWightmanDomain3 :
    equilateralCutDiag3 ⊆ kallenWightmanDomain3 := by
  rintro W ⟨w, hw, rfl⟩
  refine acuteEqualPhaseSlice3_subset_kallenWightmanDomain3
    ⟨cutArg w, fun _ => ‖w‖, cutArg_mem_Ioo hw, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hw)
  · linarith [norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hw)]
  · linarith [norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hw)]
  · linarith [norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hw)]
  · intro _
    exact eq_neg_norm_mul_exp_cutArg w

theorem mem_kallenWightmanDomain3_equilateral_iff (w : ℂ) :
    (fun _ : Fin 3 => w) ∈ kallenWightmanDomain3 ↔ w ∉ nonnegRealRay :=
  ⟨fun h => kallenWightmanDomain3_subset_invariantCutDomain3 h 0,
   fun hw => equilateralCutDiag3_subset_kallenWightmanDomain3 ⟨w, hw, rfl⟩⟩

private lemma cexp_neg_ofReal_mul_I_im (α : ℝ) :
    (Complex.exp (-(α : ℂ) * Complex.I)).im = -Real.sin α := by
  have heq : -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one, add_zero, Real.sin_neg]

private lemma exp_pi_div_three_sum_eq_one :
    Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) +
      Complex.exp (-((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 1 := by
  have he1 : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) + ((Real.sin (Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_three]
    push_cast
    ring
  have he2 : Complex.exp (-((Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (1 / 2 : ℂ) - ((Real.sin (Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    have hneg : -((Real.pi / 3 : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hneg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_three, Real.sin_neg]
    push_cast
    ring
  rw [he1, he2]
  ring

private lemma exp_two_pi_div_three_sum_eq_neg_one :
    Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) +
      Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = -1 := by
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h_eq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h_eq, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have he1 : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (-1 / 2 : ℂ) + ((Real.sin (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I, hcos]
    push_cast
    ring
  have he2 : Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
      (-1 / 2 : ℂ) - ((Real.sin (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    have hneg : -((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I =
        ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hneg, Complex.exp_ofReal_mul_I, Real.cos_neg, hcos, Real.sin_neg]
    push_cast
    ring
  rw [he1, he2]
  ring

private lemma equilateral_root_sum_match {R θ φ₁ φ₂ : ℝ} {w z₁ z₂ : ℂ}
    (hR : 0 < R) (hφ₁ : φ₁ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hφ₂ : φ₂ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hw_eq : w = -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    (hsum : z₁ + z₂ = w - w - w) (hprod : z₁ * z₂ = w * w)
    (he1 : Complex.exp ((φ₁ : ℂ) * Complex.I) + Complex.exp ((φ₂ : ℂ) * Complex.I) =
      -Complex.exp ((θ : ℂ) * Complex.I))
    (he2 : Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((φ₂ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) ^ 2) :
    cutArg z₁ + cutArg z₂ = φ₁ + φ₂ := by
  let q₁ : ℂ := -((R : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
  let q₂ : ℂ := -((R : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I))
  have hq_sum : q₁ + q₂ = z₁ + z₂ := by
    rw [hsum, hw_eq]
    dsimp [q₁, q₂]
    calc -((R : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) +
          -((R : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I))
        = -((R : ℂ) * (Complex.exp ((φ₁ : ℂ) * Complex.I) +
            Complex.exp ((φ₂ : ℂ) * Complex.I))) := by ring
      _ = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rw [he1]; ring
      _ = -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
            -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
            -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
  have hq_prod : q₁ * q₂ = z₁ * z₂ := by
    rw [hprod, hw_eq]
    dsimp [q₁, q₂]
    calc (-((R : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))) *
          (-((R : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)))
        = (R : ℂ) ^ 2 * (Complex.exp ((φ₁ : ℂ) * Complex.I) *
            Complex.exp ((φ₂ : ℂ) * Complex.I)) := by ring
      _ = (-((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (-((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by rw [he2]; ring
  have hfac : (z₁ - q₁) * (z₁ - q₂) = 0 := by
    calc (z₁ - q₁) * (z₁ - q₂) = z₁ ^ 2 - (q₁ + q₂) * z₁ + q₁ * q₂ := by ring
      _ = z₁ ^ 2 - (z₁ + z₂) * z₁ + z₁ * z₂ := by rw [hq_sum, hq_prod]
      _ = 0 := by ring
  have hq1_arg : cutArg q₁ = φ₁ := cutArg_neg_mul_of_Ioo hR hφ₁
  have hq2_arg : cutArg q₂ = φ₂ := cutArg_neg_mul_of_Ioo hR hφ₂
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hz1 : z₁ = q₁ := sub_eq_zero.mp h1
    have hz2 : z₂ = q₂ := by linear_combination -hq_sum - hz1
    rw [hz1, hz2, hq1_arg, hq2_arg]
  · have hz1 : z₁ = q₂ := sub_eq_zero.mp h2
    have hz2 : z₂ = q₁ := by linear_combination -hq_sum - hz1
    rw [hz1, hz2, hq1_arg, hq2_arg]
    ring

theorem mem_invariantPermutedTube3_equilateral_iff (w : ℂ) :
    (fun _ : Fin 3 => w) ∈ invariantPermutedTube3 ↔
      w ∉ nonnegRealRay ∧ |cutArg w| < Real.pi / 3 := by
  let W : Fin 3 → ℂ := fun _ => w
  have h_perm_eq : ∀ π : Equiv.Perm (Fin 3), permInv3 π W = W := fun π => by
    ext k
    rfl
  constructor
  · intro hW
    have hw : w ∉ nonnegRealRay := invariantPermutedTube3_subset_invariantCutDomain3 hW 0
    have hW_ext : W ∈ invariantExtendedTube3 := by
      rw [invariantPermutedTube3_eq_union_perm] at hW
      rcases Set.mem_iUnion.mp hW with ⟨π, hπ⟩
      rw [Set.mem_preimage, h_perm_eq π] at hπ
      exact hπ
    have hW11 : W ∈ invariantTube11D3 := by
      rwa [← invariantExtendedTube3_eq_invariantTube11D3]
    obtain ⟨z₁, z₂, hsum, hprod, _, _, harg_sum, _⟩ :=
      kwRootCond3_of_mem_invariantTube11D3 hW11
    have hw_ne : w ≠ 0 := ne_zero_of_notMem_nonnegRealRay hw
    let R : ℝ := ‖w‖
    have hR : 0 < R := norm_pos_iff.mpr hw_ne
    let θ : ℝ := cutArg w
    have hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi := cutArg_mem_Ioo hw
    have hw_eq : w = -((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      eq_neg_norm_mul_exp_cutArg w
    refine ⟨hw, ?_⟩
    by_contra h_not
    push Not at h_not
    have h_pi_three : ∀ (s : ℝ), s = 1 ∨ s = -1 → θ = s * (Real.pi / 3) → False := by
      rintro s (rfl | rfl) hθ_eq
      · have he3 : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) ^ 3 = -1 := by
          rw [pow_three, ← Complex.exp_add, ← Complex.exp_add]
          have h_ex : ((Real.pi / 3 : ℝ) : ℂ) * Complex.I +
              (((Real.pi / 3 : ℝ) : ℂ) * Complex.I +
                ((Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
              (Real.pi : ℂ) * Complex.I := by
            push_cast
            ring
          rw [h_ex, Complex.exp_pi_mul_I]
        let e : ℂ := Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)
        have he_ne : e + 1 ≠ 0 := fun h0 => by
          have hre := congrArg Complex.re h0
          have he_re : e.re = 1 / 2 := by
            dsimp [e]
            rw [Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Real.cos_pi_div_three]
            ring
          rw [Complex.add_re, Complex.one_re, Complex.zero_re, he_re] at hre
          norm_num at hre
        have he_poly : e ^ 2 - e + 1 = 0 := by
          have hmul0 : (e + 1) * (e ^ 2 - e + 1) = 0 := by
            calc (e + 1) * (e ^ 2 - e + 1) = e ^ 3 + 1 := by ring
              _ = 0 := by rw [he3]; ring
          exact (mul_eq_zero.mp hmul0).resolve_left he_ne
        have hw_e : w = -(R : ℂ) * e := by
          rw [hw_eq, hθ_eq, one_mul]
          dsimp [e]
          ring
        have hkw0 : kallenWightmanPoly (W 0) (W 1) (W 2) R = 0 := by
          change (R : ℂ) ^ 2 + (R : ℂ) * (w + w - w) + w * w = 0
          rw [hw_e]
          calc (R : ℂ) ^ 2 + (R : ℂ) * (-(R : ℂ) * e + -(R : ℂ) * e - -(R : ℂ) * e) +
                (-(R : ℂ) * e) * (-(R : ℂ) * e)
              = (R : ℂ) ^ 2 * (e ^ 2 - e + 1) := by ring
            _ = 0 := by rw [he_poly, mul_zero]
        exact invariantExtendedTube3_kwPoly_ne_zero hW_ext hR.le hkw0
      · have he3 : Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) ^ 3 = -1 := by
          rw [pow_three, ← Complex.exp_add, ← Complex.exp_add]
          have h_ex : ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I +
              (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I +
                ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
              -(Real.pi : ℂ) * Complex.I := by
            push_cast
            ring
          rw [h_ex, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        let e : ℂ := Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I)
        have he_ne : e + 1 ≠ 0 := fun h0 => by
          have hre := congrArg Complex.re h0
          have he_re : e.re = 1 / 2 := by
            dsimp [e]
            rw [Complex.exp_ofReal_mul_I, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              Real.cos_neg, Real.cos_pi_div_three]
            ring
          rw [Complex.add_re, Complex.one_re, Complex.zero_re, he_re] at hre
          norm_num at hre
        have he_poly : e ^ 2 - e + 1 = 0 := by
          have hmul0 : (e + 1) * (e ^ 2 - e + 1) = 0 := by
            calc (e + 1) * (e ^ 2 - e + 1) = e ^ 3 + 1 := by ring
              _ = 0 := by rw [he3]; ring
          exact (mul_eq_zero.mp hmul0).resolve_left he_ne
        have hw_e : w = -(R : ℂ) * e := by
          have hθ_eq' : θ = -(Real.pi / 3) := by rw [hθ_eq]; ring
          rw [hw_eq, hθ_eq']
          dsimp [e]
          ring
        have hkw0 : kallenWightmanPoly (W 0) (W 1) (W 2) R = 0 := by
          change (R : ℂ) ^ 2 + (R : ℂ) * (w + w - w) + w * w = 0
          rw [hw_e]
          calc (R : ℂ) ^ 2 + (R : ℂ) * (-(R : ℂ) * e + -(R : ℂ) * e - -(R : ℂ) * e) +
                (-(R : ℂ) * e) * (-(R : ℂ) * e)
              = (R : ℂ) ^ 2 * (e ^ 2 - e + 1) := by ring
            _ = 0 := by rw [he_poly, mul_zero]
        exact invariantExtendedTube3_kwPoly_ne_zero hW_ext hR.le hkw0
    rcases le_or_gt 0 θ with hθ_nn | hθ_neg
    · rw [abs_of_nonneg hθ_nn] at h_not
      rcases eq_or_lt_of_le h_not with h_eq | h_gt
      · exact h_pi_three 1 (Or.inl rfl) (by linarith)
      · let φ₁ : ℝ := θ - 2 * Real.pi / 3
        let φ₂ : ℝ := θ - 4 * Real.pi / 3
        have hφ₁ : φ₁ ∈ Set.Ioo (-Real.pi) Real.pi := by
          dsimp [φ₁]
          exact ⟨by linarith [hθ.1, h_gt], by linarith [hθ.2, Real.pi_pos]⟩
        have hφ₂ : φ₂ ∈ Set.Ioo (-Real.pi) Real.pi := by
          dsimp [φ₂]
          exact ⟨by linarith [h_gt, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        have h2pi : Complex.exp ((φ₂ : ℂ) * Complex.I) =
            Complex.exp (((θ + 2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
          have hex : ((θ + 2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I =
              (φ₂ : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
            dsimp [φ₂]
            push_cast
            ring
          rw [hex, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have he1 : Complex.exp ((φ₁ : ℂ) * Complex.I) + Complex.exp ((φ₂ : ℂ) * Complex.I) =
            -Complex.exp ((θ : ℂ) * Complex.I) := by
          have hex1 : Complex.exp ((φ₁ : ℂ) * Complex.I) =
              Complex.exp ((θ : ℂ) * Complex.I) *
                Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            dsimp [φ₁]
            push_cast
            ring
          have hex2 : Complex.exp ((φ₂ : ℂ) * Complex.I) =
              Complex.exp ((θ : ℂ) * Complex.I) *
                Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
            rw [h2pi, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [hex1, hex2, ← mul_add,
            add_comm (Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)),
            exp_two_pi_div_three_sum_eq_neg_one, mul_neg_one]
        have he2 : Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((φ₂ : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) ^ 2 := by
          rw [h2pi, ← Complex.exp_add, pow_two, ← Complex.exp_add]
          congr 1
          dsimp [φ₁]
          push_cast
          ring
        have h_cut_sum := equilateral_root_sum_match hR hφ₁ hφ₂ hw_eq hsum hprod he1 he2
        dsimp [φ₁, φ₂] at h_cut_sum
        change θ + θ = cutArg z₁ + cutArg z₂ at harg_sum
        linarith [Real.pi_pos, harg_sum, h_cut_sum]
    · rw [abs_of_neg hθ_neg] at h_not
      have h_neg_le : Real.pi / 3 ≤ -θ := h_not
      rcases eq_or_lt_of_le h_neg_le with h_eq | h_gt
      · exact h_pi_three (-1) (Or.inr rfl) (by linarith)
      · let φ₁ : ℝ := θ + 2 * Real.pi / 3
        let φ₂ : ℝ := θ + 4 * Real.pi / 3
        have hφ₁ : φ₁ ∈ Set.Ioo (-Real.pi) Real.pi := by
          dsimp [φ₁]
          exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, h_gt]⟩
        have hφ₂ : φ₂ ∈ Set.Ioo (-Real.pi) Real.pi := by
          dsimp [φ₂]
          exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [h_gt, Real.pi_pos]⟩
        have h2pi : Complex.exp ((φ₂ : ℂ) * Complex.I) =
            Complex.exp (((θ - 2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
          have hex : (φ₂ : ℂ) * Complex.I =
              ((θ - 2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
            dsimp [φ₂]
            push_cast
            ring
          rw [hex, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have he1 : Complex.exp ((φ₁ : ℂ) * Complex.I) + Complex.exp ((φ₂ : ℂ) * Complex.I) =
            -Complex.exp ((θ : ℂ) * Complex.I) := by
          have hex1 : Complex.exp ((φ₁ : ℂ) * Complex.I) =
              Complex.exp ((θ : ℂ) * Complex.I) *
                Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            dsimp [φ₁]
            push_cast
            ring
          have hex2 : Complex.exp ((φ₂ : ℂ) * Complex.I) =
              Complex.exp ((θ : ℂ) * Complex.I) *
                Complex.exp (-((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
            rw [h2pi, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          rw [hex1, hex2, ← mul_add, exp_two_pi_div_three_sum_eq_neg_one, mul_neg_one]
        have he2 : Complex.exp ((φ₁ : ℂ) * Complex.I) * Complex.exp ((φ₂ : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) ^ 2 := by
          rw [h2pi, ← Complex.exp_add, pow_two, ← Complex.exp_add]
          congr 1
          dsimp [φ₁]
          push_cast
          ring
        have h_cut_sum := equilateral_root_sum_match hR hφ₁ hφ₂ hw_eq hsum hprod he1 he2
        dsimp [φ₁, φ₂] at h_cut_sum
        change θ + θ = cutArg z₁ + cutArg z₂ at harg_sum
        linarith [Real.pi_pos, harg_sum, h_cut_sum]
  · rintro ⟨hw, h_abs⟩
    rcases abs_lt.mp h_abs with ⟨hθ_lo, hθ_hi⟩
    let R : ℝ := ‖w‖
    have hR : 0 < R := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hw)
    let r : ℝ := Real.sqrt R
    have hr : 0 < r := Real.sqrt_pos.mpr hR
    have hr2 : (r : ℂ) ^ 2 = (R : ℂ) := by
      have hsr : r ^ 2 = R := Real.sq_sqrt hR.le
      exact_mod_cast hsr
    let θ : ℝ := cutArg w
    let α₁ : ℝ := 5 * Real.pi / 6 - θ / 2
    let α₂ : ℝ := Real.pi / 6 - θ / 2
    have hα₁ : α₁ ∈ Set.Ioo 0 Real.pi := by
      dsimp [α₁]
      constructor <;> linarith
    have hα₂ : α₂ ∈ Set.Ioo 0 Real.pi := by
      dsimp [α₂]
      constructor <;> linarith
    let ζ₁ : ℂ := (r : ℂ) * Complex.exp (-(α₁ : ℂ) * Complex.I)
    let ζ₂ : ℂ := (r : ℂ) * Complex.exp (-(α₂ : ℂ) * Complex.I)
    have hζ₁_im : 0 < -ζ₁.im := by
      have him : -ζ₁.im = r * Real.sin α₁ := by
        dsimp [ζ₁]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, cexp_neg_ofReal_mul_I_im α₁]
        ring
      rw [him]
      exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hα₁.1 hα₁.2)
    have hζ₂_im : 0 < -ζ₂.im := by
      have him : -ζ₂.im = r * Real.sin α₂ := by
        dsimp [ζ₂]
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, cexp_neg_ofReal_mul_I_im α₂]
        ring
      rw [him]
      exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hα₂.1 hα₂.2)
    let u : ℂ := Complex.exp (-((Real.pi / 2 - θ / 2 : ℝ) : ℂ) * Complex.I)
    let ωp : ℂ := Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    let ωm : ℂ := Complex.exp (-((Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    have h_e1 : Complex.exp (-(α₁ : ℂ) * Complex.I) = u * ωm := by
      dsimp [u, ωm, α₁]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h_e2 : Complex.exp (-(α₂ : ℂ) * Complex.I) = u * ωp := by
      dsimp [u, ωp, α₂]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hω_prod : ωm * ωp = 1 := by
      dsimp [ωm, ωp]
      rw [← Complex.exp_add]
      have h0 : -((Real.pi / 3 : ℝ) : ℂ) * Complex.I +
          ((Real.pi / 3 : ℝ) : ℂ) * Complex.I = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hω_sum : ωm + ωp = 1 := by
      rw [add_comm]
      exact exp_pi_div_three_sum_eq_one
    have hu_sq : (r : ℂ) ^ 2 * u ^ 2 = w := by
      have hu2 : u ^ 2 = -Complex.exp ((θ : ℂ) * Complex.I) := by
        dsimp [u]
        rw [pow_two, ← Complex.exp_add]
        have hex : -((Real.pi / 2 - θ / 2 : ℝ) : ℂ) * Complex.I +
            -((Real.pi / 2 - θ / 2 : ℝ) : ℂ) * Complex.I =
            -(Real.pi : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hex, Complex.exp_add, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        ring
      rw [hr2, hu2, eq_neg_norm_mul_exp_cutArg w]
      dsimp [R, θ]
      ring
    have hζ_prod : ζ₁ * ζ₂ = w := by
      dsimp [ζ₁, ζ₂]
      rw [h_e1, h_e2]
      calc (r : ℂ) * (u * ωm) * ((r : ℂ) * (u * ωp))
          = ((r : ℂ) ^ 2 * u ^ 2) * (ωm * ωp) := by ring
        _ = w * 1 := by rw [hu_sq, hω_prod]
        _ = w := mul_one w
    have hζ_sum_sq : (ζ₁ + ζ₂) * (ζ₂ + ζ₁) = w := by
      dsimp [ζ₁, ζ₂]
      rw [h_e1, h_e2]
      calc ((r : ℂ) * (u * ωm) + (r : ℂ) * (u * ωp)) *
            ((r : ℂ) * (u * ωp) + (r : ℂ) * (u * ωm))
          = ((r : ℂ) ^ 2 * u ^ 2) * (ωm + ωp) ^ 2 := by ring
        _ = w * 1 ^ 2 := by rw [hu_sq, hω_sum]
        _ = w := by ring
    have hW11 : W ∈ invariantTube11D3 :=
      ⟨ζ₁, ζ₂, ζ₂, ζ₁, hζ₁_im, hζ₂_im, hζ₂_im, hζ₁_im, hζ_prod.symm,
        (mul_comm ζ₂ ζ₁).trans hζ_prod |>.symm, hζ_sum_sq.symm⟩
    have hW_ext : W ∈ invariantExtendedTube3 := invariantTube11D3_subset_invariantExtendedTube3 hW11
    rw [invariantPermutedTube3_eq_union_perm]
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [Set.mem_preimage, h_perm_eq 1]
    exact hW_ext

def witnessPermMinusExt3 : Fin 3 → ℂ :=
  ![-1, -4, -1]

lemma witnessPermMinusExt3_mem_invariantPermutedTube3 :
    witnessPermMinusExt3 ∈ invariantPermutedTube3 := by
  refine jostNegOctant3_subset_invariantPermutedTube3 fun k => ?_
  fin_cases k <;> simp [witnessPermMinusExt3]

lemma witnessPermMinusExt3_notMem_invariantExtendedTube3 :
    witnessPermMinusExt3 ∉ invariantExtendedTube3 := by
  intro h
  refine invariantExtendedTube3_kwPoly_ne_zero h (by norm_num : (0 : ℝ) ≤ 2) ?_
  dsimp [kallenWightmanPoly, witnessPermMinusExt3]
  norm_num

lemma sectionMap3_witnessPermMinusExt3_mem_diff :
    sectionMap3 witnessPermMinusExt3 ∈ permutedExtendedTube 3 \ extended_tube_n 3 := by
  have hcut : witnessPermMinusExt3 ∈ invariantCutDomain3 := by
    intro k ⟨_, hre⟩
    fin_cases k <;> simp [witnessPermMinusExt3] at hre <;> linarith
  have hinv : invariantMap3 (sectionMap3 witnessPermMinusExt3) = witnessPermMinusExt3 :=
    invariantMap3_sectionMap3 hcut
  refine ⟨?_, ?_⟩
  · rw [mem_permutedExtendedTube_three_iff_invariantMap3, hinv]
    exact witnessPermMinusExt3_mem_invariantPermutedTube3
  · rw [mem_extended_tube_three_iff_invariantMap3, hinv]
    exact witnessPermMinusExt3_notMem_invariantExtendedTube3

lemma invariantMap3_zStar3_eq :
    invariantMap3 zStar3 = fun _ : Fin 3 => (-32 : ℂ) + 60 * Complex.I := by
  ext k
  fin_cases k <;> exact zStar3_diff_sq (by decide)

private def kwObstructedInvBase3 : Set (Fin 3 → ℂ) :=
  { W |
    let S := W 0 + W 1 - W 2
    let P := W 0 * W 1
    0 < (W 0).im ∧ 0 < (W 1).im ∧ 0 < S.im ∧ P.im < 0 ∧
      P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2 < 0 }

private lemma isOpen_kwObstructedInvBase3 : IsOpen kwObstructedInvBase3 := by
  let W0f : (Fin 3 → ℂ) → ℂ := fun W => W 0
  let W1f : (Fin 3 → ℂ) → ℂ := fun W => W 1
  let W2f : (Fin 3 → ℂ) → ℂ := fun W => W 2
  let Sf : (Fin 3 → ℂ) → ℂ := fun W => W0f W + W1f W - W2f W
  let Pf : (Fin 3 → ℂ) → ℂ := fun W => W0f W * W1f W
  have hW0 : Continuous W0f := continuous_apply 0
  have hW1 : Continuous W1f := continuous_apply 1
  have hW2 : Continuous W2f := continuous_apply 2
  have hS : Continuous Sf := (hW0.add hW1).sub hW2
  have hP : Continuous Pf := hW0.mul hW1
  have h1 : IsOpen { W : Fin 3 → ℂ | 0 < (W0f W).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hW0)
  have h2 : IsOpen { W : Fin 3 → ℂ | 0 < (W1f W).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hW1)
  have h3 : IsOpen { W : Fin 3 → ℂ | 0 < (Sf W).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp hS)
  have h4 : IsOpen { W : Fin 3 → ℂ | (Pf W).im < 0 } :=
    isOpen_lt (Complex.continuous_im.comp hP) continuous_const
  have h5 : IsOpen { W : Fin 3 → ℂ |
      (Pf W).im ^ 2 - (Sf W).re * (Sf W).im * (Pf W).im + (Pf W).re * (Sf W).im ^ 2 < 0 } := by
    refine isOpen_lt ?_ continuous_const
    have hc1 : Continuous (fun W => (Pf W).im ^ 2) :=
      (Complex.continuous_im.comp hP).pow 2
    have hc2 : Continuous (fun W => (Sf W).re * (Sf W).im * (Pf W).im) :=
      ((Complex.continuous_re.comp hS).mul (Complex.continuous_im.comp hS)).mul
        (Complex.continuous_im.comp hP)
    have hc3 : Continuous (fun W => (Pf W).re * (Sf W).im ^ 2) :=
      (Complex.continuous_re.comp hP).mul ((Complex.continuous_im.comp hS).pow 2)
    exact (hc1.sub hc2).add hc3
  have h_eq : kwObstructedInvBase3 =
      { W | 0 < (W0f W).im } ∩ ({ W | 0 < (W1f W).im } ∩ ({ W | 0 < (Sf W).im } ∩
        ({ W | (Pf W).im < 0 } ∩ { W |
          (Pf W).im ^ 2 - (Sf W).re * (Sf W).im * (Pf W).im +
            (Pf W).re * (Sf W).im ^ 2 < 0 }))) := by
    ext W
    simp only [kwObstructedInvBase3, Set.mem_ofPred_eq, Set.mem_inter_iff, W0f, W1f, W2f, Sf, Pf]
  rw [h_eq]
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

theorem invariantMap3_zStar3_mem_kallenWightmanDomain3_diff_closure :
    invariantMap3 zStar3 ∈ kallenWightmanDomain3 \ closure invariantPermutedTube3 := by
  refine ⟨?_, ?_⟩
  · rw [invariantMap3_zStar3_eq, mem_kallenWightmanDomain3_equilateral_iff]
    rintro ⟨him, _⟩
    simp at him
  · let U : Set (Fin 3 → ℂ) := ⋂ k : Fin 3, permInv3 (permMidThree k) ⁻¹' kwObstructedInvBase3
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun k =>
        isOpen_kwObstructedInvBase3.preimage (continuous_permInv3 (permMidThree k))
    have hz_obs : ∀ (π : Equiv.Perm (Fin 3)) (z : Fin 3 → Fin 4 → ℂ),
        z ∈ kwObstructedSet3 π ↔ permInv3 π (invariantMap3 z) ∈ kwObstructedInvBase3 := by
      intro π z
      rw [← invariantMap3_perm]
      simp [kwObstructedSet3, kwObstructedInvBase3, invariantMap3]
    have hU_mem : invariantMap3 zStar3 ∈ U := by
      refine Set.mem_iInter.mpr fun k => ?_
      rw [Set.mem_preimage, ← hz_obs]
      exact zStar3_mem_kwObstructedSet3 (permMidThree k)
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open (invariantMap3 zStar3) hU_mem
    intro h_cl
    obtain ⟨W, hW_perm, hW_dist⟩ := Metric.mem_closure_iff.mp h_cl r hr
    have hW_ball : W ∈ Metric.ball (invariantMap3 zStar3) r := by
      rw [Metric.mem_ball, dist_comm]
      exact hW_dist
    have hW_U := hr_sub hW_ball
    rcases hW_perm with ⟨z, hz_perm, rfl⟩
    have hz_obs_k : ∀ k : Fin 3, z ∈ kwObstructedSet3 (permMidThree k) := fun k => by
      have hk := Set.mem_iInter.mp hW_U k
      rw [Set.mem_preimage, ← hz_obs] at hk
      exact hk
    rw [mem_permutedExtendedTube_three_iff] at hz_perm
    rcases hz_perm with h0 | h1 | h2
    · exact not_mem_extendedTube_of_mem_kwObstructedSet3 (hz_obs_k 0) h0
    · exact not_mem_extendedTube_of_mem_kwObstructedSet3 (hz_obs_k 1) h1
    · exact not_mem_extendedTube_of_mem_kwObstructedSet3 (hz_obs_k 2) h2

theorem zStar3_mem_kallenWightmanLift3_diff_closure :
    zStar3 ∈ kallenWightmanLift3 \ closure (permutedExtendedTube 3) :=
  ⟨invariantMap3_zStar3_mem_kallenWightmanDomain3_diff_closure.1,
   zStar3_not_mem_closure_permutedExtendedTube⟩

def witnessCutMinusKW3 : Fin 3 → ℂ :=
  ![3 - 4 * Complex.I, 3 - 4 * Complex.I, -32 * Complex.I]

lemma witnessCutMinusKW3_mem_invariantCutDomain3 :
    witnessCutMinusKW3 ∈ invariantCutDomain3 := by
  intro k ⟨him, _⟩
  fin_cases k <;> simp [witnessCutMinusKW3] at him

lemma witnessCutMinusKW3_mem_kwSurface12 :
    witnessCutMinusKW3 ∈ kwSurface12 := by
  have hcut : witnessCutMinusKW3 ∈ invariantCutDomain3 := witnessCutMinusKW3_mem_invariantCutDomain3
  let z₀ : ℂ := 3 - 4 * Complex.I
  let u : ℂ := -z₀
  have hu_eq : u = -3 + 4 * Complex.I := by dsimp [u, z₀]; ring
  have hu_ne : u ≠ 0 := fun h => by
    have hre := congrArg Complex.re h
    rw [hu_eq, Complex.zero_re] at hre
    simp at hre
  have hu_re : u.re = ‖u‖ * Real.cos u.arg := by
    have h_re := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I u)
    simp only [Complex.exp_ofReal_mul_I, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      mul_one] at h_re
    exact h_re.symm
  have hcos_neg : Real.cos u.arg < 0 := by
    have hure_eq : u.re = -3 := by rw [hu_eq]; simp
    rw [hure_eq] at hu_re
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    nlinarith
  have h_pi_half : Real.pi / 2 ≤ |cutArg z₀| := by
    by_contra h_lt
    push Not at h_lt
    have hcos_pos : 0 < Real.cos u.arg := by
      have harg_lt : |u.arg| < Real.pi / 2 := h_lt
      exact Real.cos_pos_of_mem_Ioo (abs_lt.mp harg_lt)
    linarith
  have h_ang : Real.pi ≤ |cutArg (witnessCutMinusKW3 0) + cutArg (witnessCutMinusKW3 1)| := by
    change Real.pi ≤ |cutArg z₀ + cutArg z₀|
    rw [← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have h_poly : kallenWightmanPoly (witnessCutMinusKW3 0) (witnessCutMinusKW3 1)
      (witnessCutMinusKW3 2) 1 = 0 := by
    dsimp [kallenWightmanPoly, witnessCutMinusKW3]
    linear_combination 16 * Complex.I_sq
  exact ⟨hcut, h_ang, 1, zero_lt_one, h_poly⟩

lemma witnessCutMinusKW3_mem_diff :
    witnessCutMinusKW3 ∈ invariantCutDomain3 \ kallenWightmanDomain3 :=
  ⟨witnessCutMinusKW3_mem_invariantCutDomain3, fun hkw =>
    (kallenWightmanDomain3_subset_kwSafeOpenSet3 hkw).2
      (Or.inl (Or.inl witnessCutMinusKW3_mem_kwSurface12))⟩

lemma sectionMap3_witnessCutMinusKW3_mem_diff :
    sectionMap3 witnessCutMinusKW3 ∈ pairwiseCutDomain 3 \ kallenWightmanLift3 := by
  have hinv : invariantMap3 (sectionMap3 witnessCutMinusKW3) = witnessCutMinusKW3 :=
    invariantMap3_sectionMap3 witnessCutMinusKW3_mem_invariantCutDomain3
  refine ⟨?_, ?_⟩
  · rw [mem_pairwiseCutDomain_three_iff, hinv]
    exact witnessCutMinusKW3_mem_invariantCutDomain3
  · intro hkw
    change invariantMap3 (sectionMap3 witnessCutMinusKW3) ∈ kallenWightmanDomain3 at hkw
    rw [hinv] at hkw
    exact witnessCutMinusKW3_mem_diff.2 hkw

lemma invariantExtendedTube3_subset_invariantPermutedTube3 :
    invariantExtendedTube3 ⊆ invariantPermutedTube3 := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, extended_tube_subset_permutedExtendedTube 3 hz, rfl⟩

theorem invariant_threePoint_strict_hierarchy :
    invariantExtendedTube3 ⊂ invariantPermutedTube3 ∧
    invariantPermutedTube3 ⊂ kallenWightmanDomain3 ∧
    kallenWightmanDomain3 ⊂ invariantCutDomain3 := by
  refine ⟨⟨invariantExtendedTube3_subset_invariantPermutedTube3, fun h => ?_⟩,
    ⟨invariantPermutedTube3_subset_kallenWightmanDomain3, fun h => ?_⟩,
    ⟨kallenWightmanDomain3_subset_invariantCutDomain3, fun h => ?_⟩⟩
  · exact witnessPermMinusExt3_notMem_invariantExtendedTube3
      (h witnessPermMinusExt3_mem_invariantPermutedTube3)
  · exact invariantMap3_zStar3_mem_kallenWightmanDomain3_diff_closure.2
      (subset_closure (h invariantMap3_zStar3_mem_kallenWightmanDomain3_diff_closure.1))
  · exact witnessCutMinusKW3_mem_diff.2 (h witnessCutMinusKW3_mem_invariantCutDomain3)

theorem config_threePoint_strict_hierarchy :
    extended_tube_n 3 ⊂ permutedExtendedTube 3 ∧
    permutedExtendedTube 3 ⊂ kallenWightmanLift3 ∧
    kallenWightmanLift3 ⊂ pairwiseCutDomain 3 := by
  refine ⟨⟨extended_tube_subset_permutedExtendedTube 3, fun h => ?_⟩,
    ⟨permutedExtendedTube_three_subset_kallenWightmanLift3, fun h => ?_⟩,
    ⟨kallenWightmanLift3_subset_pairwiseCutDomain, fun h => ?_⟩⟩
  · exact sectionMap3_witnessPermMinusExt3_mem_diff.2
      (h sectionMap3_witnessPermMinusExt3_mem_diff.1)
  · exact zStar3_mem_kallenWightmanLift3_diff_closure.2
      (subset_closure (h zStar3_mem_kallenWightmanLift3_diff_closure.1))
  · exact sectionMap3_witnessCutMinusKW3_mem_diff.2
      (h sectionMap3_witnessCutMinusKW3_mem_diff.1)

theorem wightman_kallenWightmanDomain3_extension_iff (W : WightmanFamily Unit)
    {η : ℂ} (hη : η = 1 ∨ η = -1) (E : TubeExtension W)
    (h_cov : TubeCovariant trivialRep E) (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 3 η (spinor_H_ext trivialRep W E)) :
    ((∃ G : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G kallenWightmanDomain3 ∧
        Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3) ↔
     (∃ F : (Fin 3 → Fin 4 → ℂ) → ℂ,
        DifferentiableOn ℂ F kallenWightmanLift3 ∧
        IsComplexPoincareInvariantOn 3 kallenWightmanLift3 F ∧
        Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 3 default)
          (permutedExtendedTube 3))) ∧
    ((∃ G : (Fin 3 → ℂ) → ℂ, AnalyticOnNhd ℂ G kallenWightmanDomain3 ∧
        IsPermInvariantC3 kallenWightmanDomain3 η G ∧
        Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3 ∧
        ∀ G' : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G' kallenWightmanDomain3 →
          Set.EqOn G' (wightmanInvExt3 W η E) invariantPermutedTube3 →
          Set.EqOn G' G kallenWightmanDomain3) ↔
     (∃ F : (Fin 3 → Fin 4 → ℂ) → ℂ,
        AnalyticOnNhd ℂ F kallenWightmanLift3 ∧
        IsComplexPoincareInvariantOn 3 kallenWightmanLift3 F ∧
        (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ kallenWightmanLift3,
          F (z ∘ π) = η ^ permInversions π * F z) ∧
        Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 3 default)
          (permutedExtendedTube 3) ∧
        ∀ F' : (Fin 3 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F' kallenWightmanLift3 →
          Set.EqOn F' (wightmanPermutedTubeExt trivialRep W η E 3 default)
            (permutedExtendedTube 3) →
          Set.EqOn F' F kallenWightmanLift3)) := by
  have h_iff1 := wightman_threePoint_invariant_extension_iff W hη E h_cov h_tr hperm
    isOpen_kallenWightmanDomain3 invariantPermutedTube3_subset_kallenWightmanDomain3
    kallenWightmanDomain3_subset_invariantCutDomain3
  have h_desc := wightmanInvExt3_descent W hη E h_cov h_tr hperm
  refine ⟨h_iff1, ?_⟩
  constructor
  · rintro ⟨G, hG_an, _, hG_eq, _⟩
    have hG_diff : DifferentiableOn ℂ G kallenWightmanDomain3 := hG_an.differentiableOn
    have h_sym := invariant_extension_threePoint_symmetries isOpen_invariantPermutedTube3
      isConnected_invariantPermutedTube3.nonempty
      invariantPermutedTube3_subset_kallenWightmanDomain3 isOpen_kallenWightmanDomain3
      isConnected_kallenWightmanDomain3 kallenWightmanDomain3_subset_invariantCutDomain3
      (fun π _ hW => invariantPermutedTube3_perm_invariant π hW)
      (fun π _ hW => kallenWightmanDomain3_perm_invariant π hW) hG_diff hG_eq h_desc.2.1
    have hF_an : AnalyticOnNhd ℂ (G ∘ invariantMap3) kallenWightmanLift3 :=
      (hall_wightman_threePoint_analytic_iff isOpen_kallenWightmanDomain3
        kallenWightmanDomain3_subset_invariantCutDomain3 (G ∘ invariantMap3)).mpr
        ⟨G, hG_an, fun _ _ => rfl⟩ |>.1
    have hF_eq : Set.EqOn (G ∘ invariantMap3)
        (wightmanPermutedTubeExt trivialRep W η E 3 default) (permutedExtendedTube 3) := by
      intro z hz
      have hz_inv : invariantMap3 z ∈ invariantPermutedTube3 := ⟨z, hz, rfl⟩
      dsimp [Function.comp]
      exact (hG_eq hz_inv).trans (h_desc.2.2.1 hz).symm
    refine ⟨G ∘ invariantMap3, hF_an, h_sym.2.1, h_sym.2.2, hF_eq, fun F' hF'_diff hF'_eq => ?_⟩
    exact holomorphicExtension_unique isOpen_kallenWightmanLift3
      isConnected_kallenWightmanLift3.isPreconnected (isOpen_permutedExtendedTube 3)
      (isConnected_permutedExtendedTube 3).nonempty
      permutedExtendedTube_three_subset_kallenWightmanLift3 hF'_diff hF_an.differentiableOn
      hF'_eq hF_eq
  · rintro ⟨F, hF_an, hF_poin, _, hF_eq, _⟩
    obtain ⟨G, hG_an, hFG⟩ :=
      (hall_wightman_threePoint_analytic_iff isOpen_kallenWightmanDomain3
        kallenWightmanDomain3_subset_invariantCutDomain3 F).mp ⟨hF_an, hF_poin⟩
    have hG_eq : Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3 := by
      intro w hw
      have hw_cut : w ∈ invariantCutDomain3 :=
        invariantPermutedTube3_subset_invariantCutDomain3 hw
      have hs_pet : sectionMap3 w ∈ permutedExtendedTube 3 := by
        rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3, Set.mem_preimage,
          invariantMap3_sectionMap3 hw_cut]
        exact hw
      have hs_kw : sectionMap3 w ∈ kallenWightmanLift3 :=
        permutedExtendedTube_three_subset_kallenWightmanLift3 hs_pet
      have h1 := hFG hs_kw
      have h2 := hF_eq hs_pet
      dsimp [Function.comp] at h1 h2
      rw [invariantMap3_sectionMap3 hw_cut] at h1
      have h3 : wightmanPermutedTubeExt trivialRep W η E 3 default (sectionMap3 w) =
          wightmanInvExt3 W η E w := rfl
      exact h1.symm.trans (h2.trans h3)
    have h_sym := invariant_extension_threePoint_symmetries isOpen_invariantPermutedTube3
      isConnected_invariantPermutedTube3.nonempty
      invariantPermutedTube3_subset_kallenWightmanDomain3 isOpen_kallenWightmanDomain3
      isConnected_kallenWightmanDomain3 kallenWightmanDomain3_subset_invariantCutDomain3
      (fun π _ hW => invariantPermutedTube3_perm_invariant π hW)
      (fun π _ hW => kallenWightmanDomain3_perm_invariant π hW)
      hG_an.differentiableOn hG_eq h_desc.2.1
    refine ⟨G, hG_an, h_sym.1, hG_eq, fun G' hG'_diff hG'_eq => ?_⟩
    exact holomorphicExtensionC_unique isOpen_kallenWightmanDomain3
      isConnected_kallenWightmanDomain3.isPreconnected isOpen_invariantPermutedTube3
      isConnected_invariantPermutedTube3.nonempty
      invariantPermutedTube3_subset_kallenWightmanDomain3 hG'_diff hG_an.differentiableOn
      hG'_eq hG_eq

theorem freeKGTriangle3_kallenWightman_witness {m : ℝ} (hm : 0 < m) :
    AnalyticOnNhd ℂ (freeKGTriangle3 m hm) kallenWightmanLift3 ∧
    IsComplexPoincareInvariantOn 3 kallenWightmanLift3 (freeKGTriangle3 m hm) ∧
    (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ kallenWightmanLift3,
      freeKGTriangle3 m hm (z ∘ π) = freeKGTriangle3 m hm z) ∧
    (∃ g : (Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ g kallenWightmanDomain3 ∧
      IsPermInvariantC3 kallenWightmanDomain3 1 g ∧
      Set.EqOn (freeKGTriangle3 m hm) (g ∘ invariantMap3) kallenWightmanLift3 ∧
      ∀ g' : (Fin 3 → ℂ) → ℂ,
        Set.EqOn (freeKGTriangle3 m hm) (g' ∘ invariantMap3) kallenWightmanLift3 →
        Set.EqOn g' g kallenWightmanDomain3) ∧
    (∃ z₀ ∈ permutedExtendedTube 3, freeKGTriangle3 m hm z₀ ≠ 0) := by
  obtain ⟨h_an, h_poin, h_perm, ⟨g, hg_an, hg_perm, hg_eq, _⟩, h_wit⟩ :=
    freeKGTriangle3_hall_wightman_witness hm
  have hsub := kallenWightmanLift3_subset_pairwiseCutDomain
  have hcsub := kallenWightmanDomain3_subset_invariantCutDomain3
  refine ⟨h_an.mono hsub, ⟨fun z hz c hzc => h_poin.1 z (hsub hz) c (hsub hzc),
      fun z hz Λ hzΛ => h_poin.2 z (hsub hz) Λ (hsub hzΛ)⟩,
    fun π z hz => h_perm π z (hsub hz),
    ⟨g, hg_an.mono hcsub, fun π W hW hWπ => hg_perm π W (hcsub hW) (hcsub hWπ),
      hg_eq.mono hsub, fun g' hg' => ?_⟩,
    h_wit⟩
  exact hall_wightman_threePoint_descend_unique hcsub hg' (hg_eq.mono hsub)


end

end QFT
