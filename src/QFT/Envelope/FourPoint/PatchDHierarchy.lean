import QFT.Envelope.FourPoint.PatchD
import QFT.Envelope.FourPoint.PatchCHierarchy

open scoped Topology BigOperators
open Geometry

namespace QFT

noncomputable section

theorem m9ConfigExtDomain4_properties :
    IsOpen m9ConfigExtDomain4 ∧
    IsConnected m9ConfigExtDomain4 ∧
    permutedExtendedTube 4 ⊆ m9ConfigExtDomain4 ∧
    m9ConfigExtDomain4 ⊆ pairwiseCutDomain 4 ∧
    coeReal 4 '' totallySpacelike 4 ⊆ m9ConfigExtDomain4 ∧
    (∀ c : Fin 4 → ℂ, ∀ z ∈ m9ConfigExtDomain4,
      (fun i => z i + c) ∈ m9ConfigExtDomain4) ∧
    (∀ Λ : SpecialSpecialComplexLorentzGroup, ∀ z ∈ m9ConfigExtDomain4,
      (Λ • z) ∈ m9ConfigExtDomain4) ∧
    (∀ π : Equiv.Perm (Fin 4), ∀ z ∈ m9ConfigExtDomain4,
      (z ∘ π) ∈ m9ConfigExtDomain4) :=
  fourPoint_configExtDomain_of_invDomain
    m9InvExtDomain4
    isHolomorphicExtensionDomainC_m9InvExtDomain4
    m9InvExtDomain4_subset_invariantCutDomain4
    (fun π _ hW => m9InvExtDomain4_perm_invariant π hW)
    realSpacelikeInv4_subset_m9InvExtDomain4

theorem m4InvExtDomain4_subset_m9InvExtDomain4 : m4InvExtDomain4 ⊆ m9InvExtDomain4 :=
  m4InvExtDomain4_subset_m8InvExtDomain4.trans m8InvExtDomain4_subset_m9InvExtDomain4

private lemma m9_ssubset_preimage_of_ssubset {A B : Set (Fin 6 → ℂ)} (h : A ⊂ B) :
    invariantMap4 ⁻¹' A ⊂ invariantMap4 ⁻¹' B := by
  refine ⟨fun _ hz => h.1 hz, fun hsub => h.2 (fun W hW => ?_)⟩
  obtain ⟨z, rfl⟩ := surjective_invariantMap4 W
  exact hsub hW

theorem fourPoint_eight_level_strict_hierarchy :
    invariantPermutedTube4 ⊂ m4InvExtDomain4 ∧
    m4InvExtDomain4 ⊂ m7InvExtDomain4 ∧
    m7InvExtDomain4 ⊂ m8InvExtDomain4 ∧
    m8InvExtDomain4 ⊂ m9InvExtDomain4 ∧
    m9InvExtDomain4 ⊂ kw4OuterDomain4 ∧
    kw4OuterDomain4 ⊂ (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ∧
    (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ⊂ invariantCutDomain4 ∧
    permutedExtendedTube 4 ⊂ m4ConfigExtDomain4 ∧
    m4ConfigExtDomain4 ⊂ m7ConfigExtDomain4 ∧
    m7ConfigExtDomain4 ⊂ m8ConfigExtDomain4 ∧
    m8ConfigExtDomain4 ⊂ m9ConfigExtDomain4 ∧
    m9ConfigExtDomain4 ⊂ invariantMap4 ⁻¹' kw4OuterDomain4 ∧
    invariantMap4 ⁻¹' kw4OuterDomain4 ⊂
      invariantMap4 ⁻¹' (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ∧
    invariantMap4 ⁻¹' (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ⊂
      pairwiseCutDomain 4 := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, -, h11, h12⟩ :=
    fourPoint_seven_level_strict_hierarchy
  have h4a := m8InvExtDomain4_ssubset_m9InvExtDomain4
  have h4b := m9InvExtDomain4_ssubset_kw4OuterDomain4
  have h10a := m9_ssubset_preimage_of_ssubset h4a
  have h10b := m9_ssubset_preimage_of_ssubset h4b
  exact ⟨h1, h2, h3, h4a, h4b, h5, h6, h7, h8, h9, h10a, h10b, h11, h12⟩

theorem wightman_fourPoint_spinor_extension_m9
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (E : TubeExtension W)
    (h_cov : TubeCovariant R E)
    (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 4 η (spinor_H_ext R W E)) :
    ∃ F : (Fin 4 → ι) → (Fin 4 → Fin 4 → ℂ) → ℂ,
      (∀ α : Fin 4 → ι, AnalyticOnNhd ℂ (F α) m9ConfigExtDomain4) ∧
      (∀ α : Fin 4 → ι,
        Set.EqOn (F α) (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4)) ∧
      (∀ α : Fin 4 → ι, ∀ z ∈ forward_tube_n 4, F α z = E.H 4 α z) ∧
      (∀ (α : Fin 4 → ι) (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G m9ConfigExtDomain4 →
        Set.EqOn G (wightmanPermutedTubeExt R W η E 4 α) (permutedExtendedTube 4) →
        Set.EqOn G (F α) m9ConfigExtDomain4) ∧
      (∀ (g : SL2C × SL2C) (α : Fin 4 → ι), ∀ z ∈ m9ConfigExtDomain4,
        F α (spinorPhi g • z) =
          ∑ β : Fin 4 → ι, (∏ i : Fin 4, R.σ g (α i) (β i)) * F β z) ∧
      (∀ (c : Fin 4 → ℂ) (α : Fin 4 → ι), ∀ z ∈ m9ConfigExtDomain4,
        F α (fun i => z i + c) = F α z) ∧
      (∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → ι), ∀ z ∈ m9ConfigExtDomain4,
        F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z) ∧
      (∀ (α : Fin 4 → ι), ∀ z ∈ m9ConfigExtDomain4,
        F α (-(z ∘ Fin.rev)) =
          η ^ 6 * ∑ β : Fin 4 → ι,
            (∏ i : Fin 4, R.σ (-1, 1) (α i) (β i)) * F (β ∘ Fin.rev) z) ∧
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
    m9InvExtDomain4
    isHolomorphicExtensionDomainC_m9InvExtDomain4
    m9InvExtDomain4_subset_invariantCutDomain4
    (fun π _ hW => m9InvExtDomain4_perm_invariant π hW)
    (fun _ hW hnot => m9InvExtDomain4_gramDet4_ne_zero_of_notMem_pet hW hnot)
    realSpacelikeInv4_subset_m9InvExtDomain4
    R W hη E h_cov h_tr hperm

theorem freeKG_fourPoint_m9_extension {m : ℝ} (hm : 0 < m) :
    (∀ α : Fin 4 → Unit,
      AnalyticOnNhd ℂ (freeKGCutExt m hm 4 α) m9ConfigExtDomain4 ∧
      Set.EqOn (freeKGCutExt m hm 4 α)
        (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) 4 α)
        (permutedExtendedTube 4) ∧
      (∀ z ∈ forward_tube_n 4, freeKGCutExt m hm 4 α z = (freeKGTubeExtension m hm).H 4 α z) ∧
      (∀ (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G m9ConfigExtDomain4 →
        Set.EqOn G
          (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1 (freeKGTubeExtension m hm) 4 α)
          (permutedExtendedTube 4) →
        Set.EqOn G (freeKGCutExt m hm 4 α) m9ConfigExtDomain4)) ∧
    (∀ (g : SL2C × SL2C) (α : Fin 4 → Unit), ∀ z ∈ m9ConfigExtDomain4,
      freeKGCutExt m hm 4 α (spinorPhi g • z) =
        ∑ β : Fin 4 → Unit, (∏ i : Fin 4, trivialRep.σ g (α i) (β i)) * freeKGCutExt m hm 4 β z) ∧
    (∀ (c : Fin 4 → ℂ) (α : Fin 4 → Unit), ∀ z ∈ m9ConfigExtDomain4,
      freeKGCutExt m hm 4 α (fun i => z i + c) = freeKGCutExt m hm 4 α z) ∧
    (∀ (π : Equiv.Perm (Fin 4)) (α : Fin 4 → Unit), ∀ z ∈ m9ConfigExtDomain4,
      freeKGCutExt m hm 4 (α ∘ π) (z ∘ π) = (1 : ℂ) ^ permInversions π * freeKGCutExt m hm 4 α z) ∧
    (∀ (α : Fin 4 → Unit), ∀ z ∈ m9ConfigExtDomain4,
      freeKGCutExt m hm 4 α (-(z ∘ Fin.rev)) =
        (1 : ℂ) ^ 6 * ∑ β : Fin 4 → Unit,
          (∏ i : Fin 4, trivialRep.σ (-1, 1) (α i) (β i)) * freeKGCutExt m hm 4 (β ∘ Fin.rev) z) ∧
    (∀ (α : Fin 4 → Unit) (f : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
      freeKGW m hm 4 α f = ∫ x : Fin 4 → Fin 4 → ℝ, freeKGCutExt m hm 4 α (coeReal 4 x) * f x) :=
  freeKG_fourPoint_extension_of_invDomain
    m9InvExtDomain4
    isHolomorphicExtensionDomainC_m9InvExtDomain4
    m9InvExtDomain4_subset_invariantCutDomain4
    (fun π _ hW => m9InvExtDomain4_perm_invariant π hW)
    (fun _ hW hnot => m9InvExtDomain4_gramDet4_ne_zero_of_notMem_pet hW hnot)
    realSpacelikeInv4_subset_m9InvExtDomain4
    hm

theorem freeDirac_fourPoint_m9_extension {m : ℝ} (hm : 0 < m) :
    (∀ β : Fin 4 → Fin 2 ⊕ Fin 2,
      AnalyticOnNhd ℂ (freeDiracCutExt m hm 4 β) m9ConfigExtDomain4 ∧
      Set.EqOn (freeDiracCutExt m hm 4 β)
        (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
          (freeDiracTubeExtension m hm) 4 β)
        (permutedExtendedTube 4) ∧
      (∀ z ∈ forward_tube_n 4,
        freeDiracCutExt m hm 4 β z = (freeDiracTubeExtension m hm).H 4 β z) ∧
      (∀ (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
        DifferentiableOn ℂ G m9ConfigExtDomain4 →
        Set.EqOn G
          (wightmanPermutedTubeExt diracRep (freeDiracW m hm) (-1)
            (freeDiracTubeExtension m hm) 4 β)
          (permutedExtendedTube 4) →
        Set.EqOn G (freeDiracCutExt m hm 4 β) m9ConfigExtDomain4)) ∧
    (∀ (g : SL2C × SL2C) (α : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ m9ConfigExtDomain4,
      freeDiracCutExt m hm 4 α (spinorPhi g • z) =
        ∑ β : Fin 4 → Fin 2 ⊕ Fin 2,
          (∏ i : Fin 4, diracRep.σ g (α i) (β i)) * freeDiracCutExt m hm 4 β z) ∧
    (∀ (c : Fin 4 → ℂ) (β : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ m9ConfigExtDomain4,
      freeDiracCutExt m hm 4 β (fun i => z i + c) = freeDiracCutExt m hm 4 β z) ∧
    (∀ (π : Equiv.Perm (Fin 4)) (β : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ m9ConfigExtDomain4,
      freeDiracCutExt m hm 4 (β ∘ π) (z ∘ π) =
        (-1 : ℂ) ^ permInversions π * freeDiracCutExt m hm 4 β z) ∧
    (∀ (α : Fin 4 → Fin 2 ⊕ Fin 2), ∀ z ∈ m9ConfigExtDomain4,
      freeDiracCutExt m hm 4 α (-(z ∘ Fin.rev)) =
        (-1 : ℂ) ^ 6 * ∑ β : Fin 4 → Fin 2 ⊕ Fin 2,
          (∏ i : Fin 4, diracRep.σ (-1, 1) (α i) (β i)) * freeDiracCutExt m hm 4 (β ∘ Fin.rev) z) ∧
    (∀ (β : Fin 4 → Fin 2 ⊕ Fin 2) (f : SchwartzMap (Fin 4 → Fin 4 → ℝ) ℂ),
      HasCompactSupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) →
      tsupport (f : (Fin 4 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 4 →
      freeDiracW m hm 4 β f =
        ∫ x : Fin 4 → Fin 4 → ℝ, freeDiracCutExt m hm 4 β (coeReal 4 x) * f x) :=
  freeDirac_fourPoint_extension_of_invDomain
    m9InvExtDomain4
    isHolomorphicExtensionDomainC_m9InvExtDomain4
    m9InvExtDomain4_subset_invariantCutDomain4
    (fun π _ hW => m9InvExtDomain4_perm_invariant π hW)
    (fun _ hW hnot => m9InvExtDomain4_gramDet4_ne_zero_of_notMem_pet hW hnot)
    realSpacelikeInv4_subset_m9InvExtDomain4
    hm

theorem fourPoint_m9_crossing_and_tetrahedral_witness :
    (negRealOrthant4 ⊆ m4InvExtDomain4 ∧
      negRealOrthant4 ⊆ m7InvExtDomain4 ∧
      negRealOrthant4 ⊆ m8InvExtDomain4 ∧
      negRealOrthant4 ⊆ m9InvExtDomain4) ∧
    (s1Phase4 (29 * Real.pi / 100) ∈ m9InvExtDomain4 ∧
      s1Phase4 (29 * Real.pi / 100) ∉ m8InvExtDomain4 ∧
      s1Phase4 (29 * Real.pi / 100) ∉ closure invariantPermutedTube4) ∧
    (s1Phase4 (-(29 * Real.pi / 100)) ∈ m9InvExtDomain4 ∧
      s1Phase4 (-(29 * Real.pi / 100)) ∉ m8InvExtDomain4) ∧
    (tetThreeQuarterPi4 ∈ kw4OuterDomain4 ∧ tetThreeQuarterPi4 ∉ m9InvExtDomain4) ∧
    (∃ W : Fin 6 → ℂ,
      W ∈ m9InvExtDomain4 ∧
      W ∉ closure threeSubtupleInv4 ∧
      (∀ π : Equiv.Perm (Fin 4),
        permInv4 π W ∈ m9InvExtDomain4 ∧ permInv4 π W ∉ closure threeSubtupleInv4) ∧
      Function.Injective (fun π : Equiv.Perm (Fin 4) => permInv4 π W)) := by
  obtain ⟨W₀, hW₀_mem, hW₀_not3, hW₀_perm, hW₀_inj⟩ := exists_m4_crossing_orbit24
  exact ⟨⟨negRealOrthant4_subset_m4InvExtDomain4,
      negRealOrthant4_subset_m7InvExtDomain4,
      negRealOrthant4_subset_m8InvExtDomain4,
      negRealOrthant4_subset_m9InvExtDomain4⟩,
    ⟨s1Phase4_29pi100_mem_m9InvExtDomain4,
      s1Phase4_29pi100_notMem_m8InvExtDomain4,
      s1Phase4_29pi100_notMem_closure_PET4⟩,
    ⟨s1Phase4_neg_29pi100_mem_m9InvExtDomain4,
      s1Phase4_neg_29pi100_notMem_m8InvExtDomain4⟩,
    ⟨tetThreeQuarterPi4_mem_kw4OuterDomain4,
      tetThreeQuarterPi4_notMem_m9InvExtDomain4⟩,
    ⟨W₀, m4InvExtDomain4_subset_m9InvExtDomain4 hW₀_mem, hW₀_not3,
      fun π => ⟨m4InvExtDomain4_subset_m9InvExtDomain4 (hW₀_perm π).1, (hW₀_perm π).2⟩,
      hW₀_inj⟩⟩

end

end QFT
