import QFT.Envelope.Core.Statements
import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars
import QFT.Envelope.ThreePoint.MixedSignSweep
import QFT.Envelope.ThreePoint.SameSignSweep

namespace QFT

noncomputable section

theorem m5MixedExtDomain3_inter_m5SameSignExtDomain3 :
    m5MixedExtDomain3 ∩ m5SameSignExtDomain3 = m5D1Domain3 := by
  ext W
  constructor
  · rintro ⟨hM, hS⟩
    rcases hM with hD1 | ⟨_, hn_neg, hn_pos⟩
    · exact hD1
    · rcases hS with (hD1 | ⟨_, hneg⟩) | ⟨_, hpos⟩
      · exact hD1
      · exact absurd hneg hn_neg
      · exact absurd hpos hn_pos
  · intro hD1
    exact ⟨m5D1Domain3_subset_m5MixedExtDomain3 hD1,
      m5D1Domain3_subset_m5SameSignExtDomain3 hD1⟩

theorem m5MixedExtDomain3_union_m5SameSignExtDomain3 :
    m5MixedExtDomain3 ∪ m5SameSignExtDomain3 = kw58ExplicitSet3 := by
  ext W
  constructor
  · rintro (hM | hS)
    · exact m5MixedExtDomain3_subset_kw58ExplicitSet3 hM
    · exact m5SameSignExtDomain3_subset_kw58ExplicitSet3 hS
  · intro hW
    by_cases hneg : ∀ k : Fin 3, (W k).im < 0
    · exact Or.inr (Or.inl (Or.inr ⟨hW, hneg⟩))
    · by_cases hpos : ∀ k : Fin 3, 0 < (W k).im
      · exact Or.inr (Or.inr ⟨hW, hpos⟩)
      · exact Or.inl (Or.inr ⟨hW, hneg, hpos⟩)

theorem isHolomorphicExtensionDomainC_m5D1Domain3_kw58Domain3 :
    IsHolomorphicExtensionDomainC m5D1Domain3 kw58Domain3 := by
  let W₁ : Set (Fin 3 → ℂ) :=
    { W ∈ kw58ExplicitSet3 | ¬(∀ k : Fin 3, (W k).im < 0) ∧ ¬(∀ k : Fin 3, 0 < (W k).im) }
  let W₂ : Set (Fin 3 → ℂ) := O_ppp_KW58 ∪ O_mmm_KW58
  have h_ext₁ : IsHolomorphicExtensionDomainC m5D1Domain3 (m5D1Domain3 ∪ W₁) :=
    isHolomorphicExtensionDomainC_m5D1Domain3_m5MixedExtDomain3
  have h_eq₂ : m5SameSignExtDomain3 = m5D1Domain3 ∪ W₂ :=
    Set.union_assoc m5D1Domain3 O_ppp_KW58 O_mmm_KW58
  have h_ext₂ : IsHolomorphicExtensionDomainC m5D1Domain3 (m5D1Domain3 ∪ W₂) := by
    rw [← h_eq₂]
    exact isHolomorphicExtensionDomainC_m5D1Domain3_m5SameSignExtDomain3
  have h_disj : Disjoint W₁ W₂ := by
    rw [Set.disjoint_left]
    rintro W ⟨_, hn_neg, hn_pos⟩ (⟨_, hneg⟩ | ⟨_, hpos⟩)
    · exact hn_neg hneg
    · exact hn_pos hpos
  have h_union : m5D1Domain3 ∪ W₁ ∪ W₂ = kw58Domain3 := by
    rw [← kw58ExplicitSet3_eq_kw58Domain3, ← m5MixedExtDomain3_union_m5SameSignExtDomain3]
    ext W
    constructor
    · rintro ((hD1 | hW1) | (hP | hM))
      · exact Or.inl (Or.inl hD1)
      · exact Or.inl (Or.inr hW1)
      · exact Or.inr (Or.inl (Or.inr hP))
      · exact Or.inr (Or.inr hM)
    · rintro ((hD1 | hW1) | ((hD1 | hP) | hM))
      · exact Or.inl (Or.inl hD1)
      · exact Or.inl (Or.inr hW1)
      · exact Or.inl (Or.inl hD1)
      · exact Or.inr (Or.inl hP)
      · exact Or.inr (Or.inr hM)
  rw [← h_union]
  exact isHolomorphicExtensionDomainC_union_disjoint_branches
    isConnected_m5D1Domain3.nonempty h_ext₁ h_ext₂ h_disj

theorem isHolomorphicExtensionDomainC_invariantPermutedTube3_kw58Domain3 :
    IsHolomorphicExtensionDomainC invariantPermutedTube3 kw58Domain3 :=
  isHolomorphicExtensionDomainC_trans
    (isHolomorphicExtensionDomainC_trans
      isHolomorphicExtensionDomainC_invariantPermutedTube3_globalInvExtDomain3
      isHolomorphicExtensionDomainC_globalInvExtDomain3_m5D1Domain3)
    isHolomorphicExtensionDomainC_m5D1Domain3_kw58Domain3

theorem m5_provisional_track3C_threePointUnivalentEnvelope :
    Provisional_Track3C_ThreePointUnivalentEnvelope :=
  (isHolomorphicExtensionDomainC_kw58Domain3_iff_maximal.mp
    isHolomorphicExtensionDomainC_invariantPermutedTube3_kw58Domain3).1

theorem m5_kw58Domain3_unique_maximal :
    ∀ Ω : Set (Fin 3 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
      IsDomainOfHolomorphyC Ω → Ω = kw58Domain3 :=
  (isHolomorphicExtensionDomainC_kw58Domain3_iff_maximal.mp
    isHolomorphicExtensionDomainC_invariantPermutedTube3_kw58Domain3).2

theorem m5_track3C_threePoint_kw58_complete :
    IsHolomorphicExtensionDomainC invariantPermutedTube3 kw58Domain3 ∧
      kw58ExplicitSet3 = kw58Domain3 ∧
      Provisional_Track3C_ThreePointUnivalentEnvelope ∧
      (∀ Ω : Set (Fin 3 → ℂ),
        IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
        IsDomainOfHolomorphyC Ω → Ω = kw58Domain3) :=
  ⟨isHolomorphicExtensionDomainC_invariantPermutedTube3_kw58Domain3,
    kw58ExplicitSet3_eq_kw58Domain3,
    m5_provisional_track3C_threePointUnivalentEnvelope,
    m5_kw58Domain3_unique_maximal⟩

end

end QFT
