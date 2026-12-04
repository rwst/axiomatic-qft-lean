import QFT.Envelope.FourPoint.PatchB
import QFT.Envelope.FourPoint.SpinorDescent
import QFT.Envelope.FourPoint.OuterDomain
import QFT.Envelope.ThreePoint.KW58Outer

open scoped Topology BigOperators
open Geometry

namespace QFT

noncomputable section

private lemma m7_subtuple_kw58_subset_invariantCutDomain4 :
    (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ⊆ invariantCutDomain4 := by
  intro W hW k
  have hmem : ∀ m : Fin 4, subtupleInv4 m W ∈ kw58Domain3 := fun m => Set.mem_iInter.mp hW m
  have h3 := kw58Domain3_subset_invariantCutDomain3 (hmem 3)
  have h0 := kw58Domain3_subset_invariantCutDomain3 (hmem 0)
  have h1 := kw58Domain3_subset_invariantCutDomain3 (hmem 1)
  fin_cases k
  · exact h3 0
  · exact h3 1
  · exact h0 1
  · exact h3 2
  · exact h0 2
  · exact h1 1

private lemma m7_witness56_in_cut_not_subtuple_kw58 :
    let w56 : Fin 6 → ℂ := fun _ => -Complex.exp (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I)
    w56 ∈ invariantCutDomain4 ∧ w56 ∉ (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) := by
  let z56 : ℂ := -Complex.exp (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I)
  let w56 : Fin 6 → ℂ := fun _ => z56
  have hz56_im : z56.im < 0 := by
    dsimp [z56]
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  refine ⟨fun _ hray => hz56_im.ne hray.1, fun hmem => ?_⟩
  have hm0 : subtupleInv4 0 w56 ∈ kw58Domain3 := Set.mem_iInter.mp hmem 0
  have hsub0 : subtupleInv4 0 w56 =
      fun _ : Fin 3 =>
        -(((1 : ℝ) : ℂ) * Complex.exp (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I)) := by
    ext j
    fin_cases j <;> simp [subtupleInv4, w56, z56]
  rw [hsub0, m2_track4_exactKW58Outer.2.2.2.2.2.2.1 1 one_pos (5 * Real.pi / 6)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at hm0
  exact lt_irrefl _ hm0

private lemma m7_ssubset_preimage_of_ssubset {A B : Set (Fin 6 → ℂ)}
    (hAB : A ⊂ B) : invariantMap4 ⁻¹' A ⊂ invariantMap4 ⁻¹' B := by
  refine ⟨Set.preimage_mono hAB.1, fun hsup => hAB.2 fun W hW => ?_⟩
  obtain ⟨z, rfl⟩ := surjective_invariantMap4 W
  exact hsup hW

theorem fourPoint_six_level_strict_hierarchy :
    invariantPermutedTube4 ⊂ m4InvExtDomain4 ∧
    m4InvExtDomain4 ⊂ m7InvExtDomain4 ∧
    m7InvExtDomain4 ⊂ kw4OuterDomain4 ∧
    kw4OuterDomain4 ⊂ (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ∧
    (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ⊂ invariantCutDomain4 ∧
    permutedExtendedTube 4 ⊂ m4ConfigExtDomain4 ∧
    m4ConfigExtDomain4 ⊂ m7ConfigExtDomain4 ∧
    m7ConfigExtDomain4 ⊂ invariantMap4 ⁻¹' kw4OuterDomain4 ∧
    invariantMap4 ⁻¹' kw4OuterDomain4 ⊂
      invariantMap4 ⁻¹' (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ∧
    invariantMap4 ⁻¹' (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ⊂ pairwiseCutDomain 4 := by
  have h1 : invariantPermutedTube4 ⊂ m4InvExtDomain4 := by
    refine ⟨isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1, fun hsup => ?_⟩
    obtain ⟨δ, hδ, hw⟩ := exists_w5Phase4_mem_m4InvExtDomain4_diff_closure
    have hα : -δ / 2 ∈ Set.Ioo (-δ) 0 := ⟨by linarith, by linarith⟩
    have hmem := hw (-δ / 2) hα
    exact hmem.2.2 (subset_closure (hsup hmem.1))
  have h2 : m4InvExtDomain4 ⊂ m7InvExtDomain4 := m4InvExtDomain4_ssubset_m7InvExtDomain4
  have h3 : m7InvExtDomain4 ⊂ kw4OuterDomain4 :=
    ⟨m7InvExtDomain4_subset_kw4OuterDomain4, fun hsup =>
      tetThreeQuarterPi4_notMem_m7InvExtDomain4 (hsup tetThreeQuarterPi4_mem_kw4OuterDomain4)⟩
  have h4 : kw4OuterDomain4 ⊂ (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) :=
    kw4OuterDomain4_ssubset_subtuple_kw58
  have h5 : (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ⊂ invariantCutDomain4 :=
    ⟨m7_subtuple_kw58_subset_invariantCutDomain4, fun hsup =>
      m7_witness56_in_cut_not_subtuple_kw58.2 (hsup m7_witness56_in_cut_not_subtuple_kw58.1)⟩
  have h6 : permutedExtendedTube 4 ⊂ m4ConfigExtDomain4 := by
    rw [permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
    exact m7_ssubset_preimage_of_ssubset h1
  have h7 : m4ConfigExtDomain4 ⊂ m7ConfigExtDomain4 :=
    m7_ssubset_preimage_of_ssubset h2
  have h8 : m7ConfigExtDomain4 ⊂ invariantMap4 ⁻¹' kw4OuterDomain4 :=
    m7_ssubset_preimage_of_ssubset h3
  have h9 : invariantMap4 ⁻¹' kw4OuterDomain4 ⊂
      invariantMap4 ⁻¹' (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) :=
    m7_ssubset_preimage_of_ssubset h4
  have h10 : invariantMap4 ⁻¹' (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ⊂
      pairwiseCutDomain 4 := by
    rw [pairwiseCutDomain_four_eq_preimage_invariantCutDomain4]
    exact m7_ssubset_preimage_of_ssubset h5
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem m7ConfigExtDomain4_properties :
    IsOpen m7ConfigExtDomain4 ∧
    IsConnected m7ConfigExtDomain4 ∧
    permutedExtendedTube 4 ⊆ m7ConfigExtDomain4 ∧
    m7ConfigExtDomain4 ⊆ pairwiseCutDomain 4 ∧
    coeReal 4 '' totallySpacelike 4 ⊆ m7ConfigExtDomain4 ∧
    (∀ c : Fin 4 → ℂ, ∀ z ∈ m7ConfigExtDomain4, (fun i => z i + c) ∈ m7ConfigExtDomain4) ∧
    (∀ Λ : SpecialSpecialComplexLorentzGroup, ∀ z ∈ m7ConfigExtDomain4,
      (Λ • z) ∈ m7ConfigExtDomain4) ∧
    (∀ π : Equiv.Perm (Fin 4), ∀ z ∈ m7ConfigExtDomain4, (z ∘ π) ∈ m7ConfigExtDomain4) :=
  fourPoint_configExtDomain_of_invDomain
    m7InvExtDomain4
    isHolomorphicExtensionDomainC_m7InvExtDomain4
    m7InvExtDomain4_subset_invariantCutDomain4
    (fun π _ hW => m7InvExtDomain4_perm_invariant π hW)
    realSpacelikeInv4_subset_m7InvExtDomain4

theorem wightman_fourPoint_spinor_extension_m7
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W) (h_cov : TubeCovariant R E) (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 4 η (spinor_H_ext R W E)) :
    ∃ F : (Fin 4 → ι) → (Fin 4 → Fin 4 → ℂ) → ℂ,
      (∀ α : Fin 4 → ι, AnalyticOnNhd ℂ (F α) m7ConfigExtDomain4) ∧
      (∀ α : Fin 4 → ι,
        Set.EqOn (F α) (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4)) ∧
      (∀ α : Fin 4 → ι, ∀ z ∈ forward_tube_n 4, F α z = E.H 4 α z) ∧
      (∀ (α : Fin 4 → ι) (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G m7ConfigExtDomain4 →
        Set.EqOn G (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4) →
        Set.EqOn G (F α) m7ConfigExtDomain4) ∧
      (∀ (g : SL2C × SL2C) (α : Fin 4 → ι), ∀ z ∈ m7ConfigExtDomain4,
        F α (spinorPhi g • z) =
          ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.σ g (α i) (β i)) * F β z) ∧
      (∀ (c : Fin 4 → ℂ) (α : Fin 4 → ι), ∀ z ∈ m7ConfigExtDomain4,
        F α (fun i => z i + c) = F α z) ∧
      (∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → ι), ∀ z ∈ m7ConfigExtDomain4,
        F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z) ∧
      (∀ (α : Fin 4 → ι), ∀ z ∈ m7ConfigExtDomain4,
        F α (-(z ∘ Fin.rev)) =
          η ^ 6 * ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.σ (-1, 1) (α i) (β i)) * F (β ∘ Fin.rev) z) ∧
      (∀ α : Fin 4 → ι,
        AnalyticOnNhd ℝ (fun x : Fin 4 → Fin 4 → ℝ => F α (coeReal 4 x))
          (totallySpacelike 4)) ∧
      (∀ (α : Fin 4 → ι) (G : (Fin 4 → Fin 4 → ℝ) → ℂ) (U : Set (Fin 4 → Fin 4 → ℝ)),
        AnalyticOnNhd ℝ G (totallySpacelike 4) →
        IsOpen U → U.Nonempty → U ⊆ totallySpacelike 4 →
        Set.EqOn G (fun x => F α (coeReal 4 x)) U →
        Set.EqOn G (fun x => F α (coeReal 4 x)) (totallySpacelike 4)) ∧
      (∀ (a : Fin 4 → ℝ) (A : SL2C) (α : Fin 4 → ι), ∀ x ∈ totallySpacelike 4,
        F α (coeReal 4 (fun i => poincareAct a A (x i))) =
          ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.rep A (α i) (β i)) * F β (coeReal 4 x)) ∧
      (∀ (α : Fin 4 → ι) (f : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
        HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
        tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
        W 4 α f = ∫ x : Fin 4 → Fin 4 → ℝ, F α (coeReal 4 x) * f x) ∧
      (∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → ι)
          (f f' : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
        HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
        tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
        (∀ x : Fin 4 → Fin 4 → ℝ, f' (x ∘ π) = f x) →
        W 4 α f = η ^ permInversions π * W 4 (α ∘ π) f') :=
  wightman_fourPoint_spinor_extension_of_invDomain
    m7InvExtDomain4
    isHolomorphicExtensionDomainC_m7InvExtDomain4
    m7InvExtDomain4_subset_invariantCutDomain4
    (fun π _ hW => m7InvExtDomain4_perm_invariant π hW)
    (fun _ hW hnot => m7InvExtDomain4_gramDet4_ne_zero_of_notMem_pet hW hnot)
    realSpacelikeInv4_subset_m7InvExtDomain4
    R W hη E h_cov h_tr hperm

theorem freeKG_fourPoint_m7_extension {m : ℝ} (hm : 0 < m) :
    (∀ α : Fin 4 → Unit,
      AnalyticOnNhd ℂ (freeKGCutExt m hm 4 α) m7ConfigExtDomain4 ∧
      Set.EqOn (freeKGCutExt m hm 4 α)
        (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) 4 α)
        (permutedExtendedTube 4) ∧
      (∀ z ∈ forward_tube_n 4,
        freeKGCutExt m hm 4 α z = (freeKGTubeExtension m hm).H 4 α z) ∧
      (∀ (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G m7ConfigExtDomain4 →
        Set.EqOn G
          (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) 4 α)
          (permutedExtendedTube 4) →
        Set.EqOn G (freeKGCutExt m hm 4 α) m7ConfigExtDomain4)) ∧
    (∀ (g : SL2C × SL2C) (α : Fin 4 → Unit), ∀ z ∈ m7ConfigExtDomain4,
      freeKGCutExt m hm 4 α (spinorPhi g • z) =
        ∑ β : Fin 4 → Unit, (∏ i : Fin 4, trivialRep.σ g (α i) (β i)) *
          freeKGCutExt m hm 4 β z) ∧
    (∀ (c : Fin 4 → ℂ) (α : Fin 4 → Unit), ∀ z ∈ m7ConfigExtDomain4,
      freeKGCutExt m hm 4 α (fun i => z i + c) = freeKGCutExt m hm 4 α z) ∧
    (∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → Unit), ∀ z ∈ m7ConfigExtDomain4,
      freeKGCutExt m hm 4 (α ∘ π) (z ∘ π) =
        (1 : ℂ) ^ permInversions π * freeKGCutExt m hm 4 α z) ∧
    (∀ (α : Fin 4 → Unit), ∀ z ∈ m7ConfigExtDomain4,
      freeKGCutExt m hm 4 α (-(z ∘ Fin.rev)) =
        (1 : ℂ) ^ 6 * ∑ β : Fin 4 → Unit,
          (∏ i : Fin 4, trivialRep.σ (-1, 1) (α i) (β i)) *
            freeKGCutExt m hm 4 (β ∘ Fin.rev) z) ∧
    (∀ (α : Fin 4 → Unit) (f : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
      freeKGW m hm 4 α f =
        ∫ x : Fin 4 → Fin 4 → ℝ, freeKGCutExt m hm 4 α (coeReal 4 x) * f x) :=
  freeKG_fourPoint_extension_of_invDomain
    m7InvExtDomain4
    isHolomorphicExtensionDomainC_m7InvExtDomain4
    m7InvExtDomain4_subset_invariantCutDomain4
    (fun π _ hW => m7InvExtDomain4_perm_invariant π hW)
    (fun _ hW hnot => m7InvExtDomain4_gramDet4_ne_zero_of_notMem_pet hW hnot)
    realSpacelikeInv4_subset_m7InvExtDomain4
    hm

theorem freeDirac_fourPoint_m7_extension {m : ℝ} (hm : 0 < m) :
    (∀ β : Fin 4 → Fin 2 ⊕ Fin 2,
      AnalyticOnNhd ℂ (freeDiracCutExt m hm 4 β) m7ConfigExtDomain4 ∧
      Set.EqOn (freeDiracCutExt m hm 4 β)
        (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
          (freeDiracTubeExtension m hm) 4 β)
        (permutedExtendedTube 4) ∧
      (∀ z ∈ forward_tube_n 4,
        freeDiracCutExt m hm 4 β z = (freeDiracTubeExtension m hm).H 4 β z) ∧
      (∀ (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G m7ConfigExtDomain4 →
        Set.EqOn G
          (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
            (freeDiracTubeExtension m hm) 4 β)
          (permutedExtendedTube 4) →
        Set.EqOn G (freeDiracCutExt m hm 4 β) m7ConfigExtDomain4)) ∧
    (∀ (g : SL2C × SL2C) (α : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ m7ConfigExtDomain4,
      freeDiracCutExt m hm 4 α (spinorPhi g • z) =
        ∑ β : Fin 4 → Fin 2 ⊕ Fin 2, (∏ i : Fin 4, diracRep.σ g (α i) (β i)) *
          freeDiracCutExt m hm 4 β z) ∧
    (∀ (c : Fin 4 → ℂ) (β : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ m7ConfigExtDomain4,
      freeDiracCutExt m hm 4 β (fun i => z i + c) = freeDiracCutExt m hm 4 β z) ∧
    (∀ (π : Equiv.Perm (Fin 4)) (β : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ m7ConfigExtDomain4,
      freeDiracCutExt m hm 4 (β ∘ π) (z ∘ π) =
        (-1 : ℂ) ^ permInversions π * freeDiracCutExt m hm 4 β z) ∧
    (∀ (α : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ m7ConfigExtDomain4,
      freeDiracCutExt m hm 4 α (-(z ∘ Fin.rev)) =
        (-1 : ℂ) ^ 6 * ∑ β : Fin 4 → Fin 2 ⊕ Fin 2,
          (∏ i : Fin 4, diracRep.σ (-1, 1) (α i) (β i)) *
            freeDiracCutExt m hm 4 (β ∘ Fin.rev) z) ∧
    (∀ (β : Fin 4 → Fin 2 ⊕ Fin 2) (f : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
      freeDiracW m hm 4 β f =
        ∫ x : Fin 4 → Fin 4 → ℝ, freeDiracCutExt m hm 4 β (coeReal 4 x) * f x) :=
  freeDirac_fourPoint_extension_of_invDomain
    m7InvExtDomain4
    isHolomorphicExtensionDomainC_m7InvExtDomain4
    m7InvExtDomain4_subset_invariantCutDomain4
    (fun π _ hW => m7InvExtDomain4_perm_invariant π hW)
    (fun _ hW hnot => m7InvExtDomain4_gramDet4_ne_zero_of_notMem_pet hW hnot)
    realSpacelikeInv4_subset_m7InvExtDomain4
    hm

theorem fourPoint_m7_crossing_and_tetrahedral_witness :
    (negRealOrthant4 ⊆ m4InvExtDomain4 ∧ negRealOrthant4 ⊆ m7InvExtDomain4) ∧
    (s1Phase4 (21 * Real.pi / 100) ∈ m7InvExtDomain4 ∧
      s1Phase4 (21 * Real.pi / 100) ∉ m4InvExtDomain4 ∧
      s1Phase4 (21 * Real.pi / 100) ∉ closure invariantPermutedTube4) ∧
    (s1Phase4 (-(21 * Real.pi / 100)) ∈ m7InvExtDomain4 ∧
      s1Phase4 (-(21 * Real.pi / 100)) ∉ m4InvExtDomain4) ∧
    (tetThreeQuarterPi4 ∈ kw4OuterDomain4 ∧ tetThreeQuarterPi4 ∉ m7InvExtDomain4) ∧
    (∃ W : Fin 6 → ℂ,
      W ∈ m7InvExtDomain4 ∧
      W ∉ closure threeSubtupleInv4 ∧
      (∀ π : Equiv.Perm (Fin 4),
        permInv4 π W ∈ m7InvExtDomain4 ∧ permInv4 π W ∉ closure threeSubtupleInv4) ∧
      Function.Injective (fun π : Equiv.Perm (Fin 4) => permInv4 π W)) := by
  obtain ⟨W₀, hW₀_mem, hW₀_not3, hW₀_perm, hW₀_inj⟩ := exists_m4_crossing_orbit24
  exact ⟨⟨negRealOrthant4_subset_m4InvExtDomain4, negRealOrthant4_subset_m7InvExtDomain4⟩,
    ⟨s1Phase4_21pi100_mem_m7InvExtDomain4, s1Phase4_21pi100_notMem_m4InvExtDomain4,
      s1Phase4_21pi100_notMem_closure_PET4⟩,
    ⟨s1Phase4_neg_21pi100_mem_m7InvExtDomain4, s1Phase4_neg_21pi100_notMem_m4InvExtDomain4⟩,
    ⟨tetThreeQuarterPi4_mem_kw4OuterDomain4, tetThreeQuarterPi4_notMem_m7InvExtDomain4⟩,
    ⟨W₀, m4InvExtDomain4_subset_m7InvExtDomain4 hW₀_mem, hW₀_not3,
      fun π => ⟨m4InvExtDomain4_subset_m7InvExtDomain4 (hW₀_perm π).1, (hW₀_perm π).2⟩,
      hW₀_inj⟩⟩

end

end QFT
