import QFT.Envelope.Core.Statements
import QFT.Envelope.Core.RiemannUnivalence
import QFT.Envelope.ThreePoint.KW58Gluing
import Math.SCV.Frechet
import QFT.Envelope.ThreePoint.ConfigLift
import QFT.Envelope.ThreePoint.SpinorKW58

open scoped Topology BigOperators
open Geometry

namespace QFT

noncomputable section

theorem m6_threePoint_kw58_full_resolution :
    (IsHolomorphicExtensionDomainC invariantPermutedTube3 kw58Domain3 ∧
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
          Nonempty (@Homeomorph H.domain.carrier kw58ConfigDomain3 H.domain.top _))) ∧
    (coeReal 3 '' totallySpacelike 3 ⊆ kw58ConfigDomain3 ∧
      (∀ α : Fin 3 → Unit,
        AnalyticOnNhd ℂ (freeKGCutExt 1 zero_lt_one 3 α) kw58ConfigDomain3 ∧
        Set.EqOn (freeKGCutExt 1 zero_lt_one 3 α)
          (wightmanPermutedTubeExt trivialRep (freeKGW 1 zero_lt_one) 1
            (freeKGTubeExtension 1 zero_lt_one) 3 α)
          (permutedExtendedTube 3)) ∧
      (∀ β : Fin 3 → Fin 2 ⊕ Fin 2,
        AnalyticOnNhd ℂ (freeDiracCutExt 1 zero_lt_one 3 β) kw58ConfigDomain3 ∧
        Set.EqOn (freeDiracCutExt 1 zero_lt_one 3 β)
          (wightmanPermutedTubeExt diracRep (freeDiracW 1 zero_lt_one) (-1)
            (freeDiracTubeExtension 1 zero_lt_one) 3 β)
          (permutedExtendedTube 3)) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι]
          (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ},
          η = 1 ∨ η = -1 →
          ∀ (E : TubeExtension W),
            TubeCovariant R E → TubeTranslationInvariant E →
            ExtendedTubePermLocalityAt 3 η (spinor_H_ext R W E) →
            ∃ F : (Fin 3 → ι) → (Fin 3 → Fin 4 → ℂ) → ℂ,
              (∀ α : Fin 3 → ι, AnalyticOnNhd ℂ (F α) kw58ConfigDomain3) ∧
              (∀ α : Fin 3 → ι,
                Set.EqOn (F α) (wightmanPermutedTubeExt R W η E 3 α) (permutedExtendedTube 3)) ∧
              (∀ α : Fin 3 → ι, ∀ z ∈ forward_tube_n 3, F α z = E.H 3 α z) ∧
              (∀ (α : Fin 3 → ι) (G : (Fin 3 → Fin 4 → ℂ) → ℂ),
                DifferentiableOn ℂ G kw58ConfigDomain3 →
                Set.EqOn G (wightmanPermutedTubeExt R W η E 3 α) (permutedExtendedTube 3) →
                Set.EqOn G (F α) kw58ConfigDomain3) ∧
              (∀ α : Fin 3 → ι,
                AnalyticOnNhd ℝ (fun x : Fin 3 → Fin 4 → ℝ => F α (coeReal 3 x))
                  (totallySpacelike 3)) ∧
              (∀ (α : Fin 3 → ι) (f : SchwartzMap (Fin 3 → Fin 4 → ℝ) ℂ),
                HasCompactSupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) →
                tsupport (f : (Fin 3 → Fin 4 → ℝ) → ℂ) ⊆ totallySpacelike 3 →
                W 3 α f = ∫ x : Fin 3 → Fin 4 → ℝ, F α (coeReal 3 x) * f x))) ∧
    (∀ (m : ℕ) (D Ω : Set (Fin m → ℂ)),
      IsOpen D → D.Nonempty → IsHolomorphicExtensionDomainC D Ω →
      ∀ (L : Set (Fin m → ℂ)), IsCompact L → L ⊆ Ω →
        ∃ (K : Set (Fin m → ℂ)) (C : ℝ),
          IsCompact K ∧ K ⊆ D ∧ 0 < C ∧
          ∀ (f F : (Fin m → ℂ) → ℂ),
            DifferentiableOn ℂ f D → DifferentiableOn ℂ F Ω → Set.EqOn F f D →
            ∀ W ∈ L, ‖F W‖ ≤ C * sSup (insert 0 ((fun X => ‖f X‖) '' K))) := by
  refine ⟨m5_track3C_threePoint_kw58_complete,
    ⟨isHolomorphicExtensionDomain_permutedExtendedTube3_preimage_kw58Domain3,
      isDomainOfHolomorphy_preimage_kw58Domain3,
      m6_threePoint_configEnvelope_unique_maximal⟩,
    ⟨sheafEnvelope_isUniversal 3,
      fun H hUniv => riemannEnvelope_three_univalent_eq_preimage_kw58Domain3 H hUniv⟩,
    ⟨kw58ConfigDomain3_properties.2.2.2.2.2.1,
      fun α => ⟨(freeKG_threePoint_kw58_extension zero_lt_one).1 α |>.1,
        (freeKG_threePoint_kw58_extension zero_lt_one).1 α |>.2.1⟩,
      fun β => ⟨(freeDirac_threePoint_kw58_extension zero_lt_one).1 β |>.1,
        (freeDirac_threePoint_kw58_extension zero_lt_one).1 β |>.2.1⟩,
      fun {_} _ _ R W {_} hη E h_cov h_tr hperm => ?_⟩,
    fun _ _ _ hD_open hD_ne hExt _ hL_comp hL_sub =>
      exists_compact_norm_bound_of_isHolomorphicExtensionDomainC hD_open hD_ne hExt hL_comp hL_sub⟩
  obtain ⟨F, h1, h2, h3, h4, _, _, _, _, h9, _, _, h12, _⟩ :=
    wightman_threePoint_spinor_extension_kw58 R W hη E h_cov h_tr hperm
  exact ⟨F, h1, h2, h3, h4, h9, h12⟩

end

end QFT
