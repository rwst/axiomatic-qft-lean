import QFT.Envelope.ThreePoint.Main
import QFT.Envelope.FourPoint.PatchDHierarchy

open scoped Topology BigOperators
open Geometry

namespace QFT

noncomputable section

theorem nPoint_wightman_envelope_milestone9 :
    ((IsHolomorphicExtensionDomainC invariantPermutedTube3 kw58Domain3 ∧
        kw58ExplicitSet3 = kw58Domain3 ∧
        Provisional_Track3C_ThreePointUnivalentEnvelope ∧
        (∀ Ω : Set (Fin 3 → ℂ),
          IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
          IsDomainOfHolomorphyC Ω → Ω = kw58Domain3)) ∧
      (IsHolomorphicExtensionDomain (permutedExtendedTube 3) kw58ConfigDomain3 ∧
        IsDomainOfHolomorphy kw58ConfigDomain3 ∧
        (∀ Ω : Set (Fin 3 → Fin 4 → ℂ),
          IsHolomorphicExtensionDomain (permutedExtendedTube 3) Ω →
          IsDomainOfHolomorphy Ω → Ω = kw58ConfigDomain3)) ∧
      (IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube 3) (sheafEnvelope 3) ∧
        (∀ (H : RiemannHolomorphicExtension (permutedExtendedTube 3)),
          IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube 3) H →
          Function.Injective H.domain.proj ∧
            Set.range H.domain.proj = kw58ConfigDomain3 ∧
            Nonempty (@Homeomorph H.domain.carrier kw58ConfigDomain3 H.domain.top _)))) ∧
    IsHolomorphicExtensionDomainC invariantPermutedTube4 m9InvExtDomain4 ∧
    ((∀ π : Equiv.Perm (Fin 4), ∀ W ∈ m9InvExtDomain4, permInv4 π W ∈ m9InvExtDomain4) ∧
      (∀ W ∈ m9InvExtDomain4, conjInv4 W ∈ m9InvExtDomain4) ∧
      (∀ {c : ℝ}, 0 < c → ∀ W ∈ m9InvExtDomain4, (c : ℂ) • W ∈ m9InvExtDomain4)) ∧
    (invariantPermutedTube4 ⊂ m4InvExtDomain4 ∧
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
        pairwiseCutDomain 4) ∧
    (IsOpen m9ConfigExtDomain4 ∧
      IsConnected m9ConfigExtDomain4 ∧
      permutedExtendedTube 4 ⊆ m9ConfigExtDomain4 ∧
      m9ConfigExtDomain4 ⊆ pairwiseCutDomain 4 ∧
      coeReal 4 '' totallySpacelike 4 ⊆ m9ConfigExtDomain4 ∧
      (∀ c : Fin 4 → ℂ, ∀ z ∈ m9ConfigExtDomain4,
        (fun i => z i + c) ∈ m9ConfigExtDomain4) ∧
      (∀ Λ : SpecialSpecialComplexLorentzGroup, ∀ z ∈ m9ConfigExtDomain4,
        (Λ • z) ∈ m9ConfigExtDomain4) ∧
      (∀ π : Equiv.Perm (Fin 4), ∀ z ∈ m9ConfigExtDomain4,
        (z ∘ π) ∈ m9ConfigExtDomain4)) ∧
    ((negRealOrthant4 ⊆ m4InvExtDomain4 ∧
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
        Function.Injective (fun π : Equiv.Perm (Fin 4) => permInv4 π W))) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      (∀ α : Fin 4 → Unit,
        AnalyticOnNhd ℂ (freeKGCutExt m hm 4 α) m9ConfigExtDomain4 ∧
        Set.EqOn (freeKGCutExt m hm 4 α)
          (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1
            (freeKGTubeExtension m hm) 4 α)
          (permutedExtendedTube 4) ∧
        (∀ z ∈ forward_tube_n 4,
          freeKGCutExt m hm 4 α z = (freeKGTubeExtension m hm).H 4 α z) ∧
        (∀ (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
          DifferentiableOn ℂ G m9ConfigExtDomain4 →
          Set.EqOn G
            (wightmanPermutedTubeExt trivialRep (freeKGW m hm) 1
              (freeKGTubeExtension m hm) 4 α)
            (permutedExtendedTube 4) →
          Set.EqOn G (freeKGCutExt m hm 4 α) m9ConfigExtDomain4)) ∧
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
          Set.EqOn G (freeDiracCutExt m hm 4 β) m9ConfigExtDomain4))) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ},
        η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W),
          TubeCovariant R E → TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext R W E) →
          ∃ F : (Fin 4 → ι) → (Fin 4 → Fin 4 → ℂ) → ℂ,
            (∀ α : Fin 4 → ι, AnalyticOnNhd ℂ (F α) m9ConfigExtDomain4) ∧
            (∀ α : Fin 4 → ι,
              Set.EqOn (F α) (wightmanPermutedTubeExt R W η E 4 α)
                (permutedExtendedTube 4)) ∧
            (∀ α : Fin 4 → ι, ∀ z ∈ forward_tube_n 4, F α z = E.H 4 α z) ∧
            (∀ (α : Fin 4 → ι) (G : (Fin 4 → Fin 4 → ℂ) → ℂ),
              DifferentiableOn ℂ G m9ConfigExtDomain4 →
              Set.EqOn G (wightmanPermutedTubeExt R W η E 4 α)
                (permutedExtendedTube 4) →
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
            (∀ (α : Fin 4 → ι) (G : (Fin 4 → Fin 4 → ℝ) → ℂ)
                (U : Set (Fin 4 → Fin 4 → ℝ)),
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
              W 4 α f = η ^ permInversions π * W 4 (α ∘ π) f')) := by
  exact ⟨⟨m6_threePoint_kw58_full_resolution.1,
      m6_threePoint_kw58_full_resolution.2.1,
      m6_threePoint_kw58_full_resolution.2.2.1⟩,
    isHolomorphicExtensionDomainC_m9InvExtDomain4,
    ⟨fun π _ hW => m9InvExtDomain4_perm_invariant π hW,
      fun _ hW => m9InvExtDomain4_conj_invariant hW,
      fun hc _ hW => m9InvExtDomain4_scale_invariant hc hW⟩,
    fourPoint_eight_level_strict_hierarchy,
    m9ConfigExtDomain4_properties,
    fourPoint_m9_crossing_and_tetrahedral_witness,
    fun hm => ⟨(freeKG_fourPoint_m9_extension hm).1, (freeDirac_fourPoint_m9_extension hm).1⟩,
    fun {_} _ _ R W {_} hη E h_cov h_tr hperm =>
      wightman_fourPoint_spinor_extension_m9 R W hη E h_cov h_tr hperm⟩

end

end QFT
