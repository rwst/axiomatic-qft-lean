import QFT.Envelope.Core.Basic
import Mathlib.Topology.IsLocalHomeomorph

open scoped Topology BigOperators
open Geometry Filter

namespace QFT

noncomputable section

def totallySpacelike (n : ℕ) : Set (Fin n → Fin 4 → ℝ) :=
  { x | ∀ i j : Fin n, i ≠ j → is_spacelike (x i - x j) }

structure RiemannDomainCfg (n : ℕ) where
  carrier : Type
  top : TopologicalSpace carrier
  t2 : @T2Space carrier top
  conn : @ConnectedSpace carrier top
  proj : carrier → (Fin n → Fin 4 → ℂ)
  isLocalHomeomorph : @IsLocalHomeomorph carrier (Fin n → Fin 4 → ℂ) top _ proj

def IsHolomorphicOnRiemannDomain {n : ℕ} (E : RiemannDomainCfg n)
    (F : E.carrier → ℂ) : Prop :=
  letI := E.top
  ∀ p : E.carrier, ∃ U : Set E.carrier, IsOpen U ∧ p ∈ U ∧
    ∃ g : (Fin n → Fin 4 → ℂ) → ℂ,
      AnalyticAt ℂ g (E.proj p) ∧ Set.EqOn F (g ∘ E.proj) U

structure RiemannDomainMorphism {n : ℕ} (E₁ E₂ : RiemannDomainCfg n) where
  toFun : E₁.carrier → E₂.carrier
  continuous_toFun : @Continuous E₁.carrier E₂.carrier E₁.top E₂.top toFun
  proj_comp : ∀ p : E₁.carrier, E₂.proj (toFun p) = E₁.proj p

structure RiemannHolomorphicExtension {n : ℕ} (D : Set (Fin n → Fin 4 → ℂ)) where
  domain : RiemannDomainCfg n
  embed : D → domain.carrier
  continuous_embed : @Continuous D domain.carrier _ domain.top embed
  proj_embed : ∀ z : D, domain.proj (embed z) = z.1
  extends_all : ∀ f : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ f D →
    ∃ F : domain.carrier → ℂ,
      IsHolomorphicOnRiemannDomain domain F ∧ ∀ z : D, F (embed z) = f z.1

def IsRiemannEnvelopeOfHolomorphy {n : ℕ} (D : Set (Fin n → Fin 4 → ℂ))
    (H : RiemannHolomorphicExtension D) : Prop :=
  ∀ E : RiemannHolomorphicExtension D,
    ∃ φ : RiemannDomainMorphism E.domain H.domain,
      (∀ z : D, φ.toFun (E.embed z) = H.embed z) ∧
      (∀ ψ : RiemannDomainMorphism E.domain H.domain,
        (∀ z : D, ψ.toFun (E.embed z) = H.embed z) →
        ∀ p : E.domain.carrier, ψ.toFun p = φ.toFun p)

def Baseline_NPointFoundations : Prop :=
  (∀ n : ℕ, IsDomainOfHolomorphy (permutedExtendedTube n) ↔ n ≤ 2) ∧
    permutedExtendedTube 2 = pairwiseCutDomain 2 ∧
    (∀ (n : ℕ) (Ω : Set (Fin n → Fin 4 → ℂ)),
      IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω →
      Ω ⊆ pairwiseCutDomain n) ∧
    (∀ n : ℕ, 3 ≤ n →
      ∃ Ω : Set (Fin n → Fin 4 → ℂ),
        IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω ∧
        Ω ⊆ pairwiseCutDomain n ∧
        (Ω \ closure (permutedExtendedTube n)).Nonempty)

theorem baseline_nPointFoundations : Baseline_NPointFoundations := by
  refine ⟨isDomainOfHolomorphy_permutedExtendedTube_iff,
    permutedExtendedTube_two_eq_pairwiseCutDomain,
    fun n _ hΩ => holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain n hΩ,
    fun _ hn => ?_⟩
  obtain ⟨Ω, zStar, hz_diff, hΩ_cut, h_hol, _⟩ :=
    exists_proper_holomorphicExtension_permutedExtendedTube_of_ge_three hn
  exact ⟨Ω, h_hol, hΩ_cut, ⟨zStar, hz_diff⟩⟩

def Target_Track1A_RiemannEnvelopeExists (n : ℕ) : Prop :=
  ∃ H : RiemannHolomorphicExtension (permutedExtendedTube n),
    IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H

def Target_Track1B_RiemannEnvelopeGlobalProperties (n : ℕ)
    (H : RiemannHolomorphicExtension (permutedExtendedTube n)) : Prop :=
  letI := H.domain.top
  (∀ p : H.domain.carrier, H.domain.proj p ∈ pairwiseCutDomain n) ∧
    (∀ F₁ F₂ : H.domain.carrier → ℂ,
      IsHolomorphicOnRiemannDomain H.domain F₁ →
      IsHolomorphicOnRiemannDomain H.domain F₂ →
      (∀ z : permutedExtendedTube n, F₁ (H.embed z) = F₂ (H.embed z)) →
      ∀ p : H.domain.carrier, F₁ p = F₂ p) ∧
    (∀ Ω : Set (Fin n → Fin 4 → ℂ),
      IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω →
      ∃ ι : Ω → H.domain.carrier,
        Continuous ι ∧
        (∀ z : Ω, H.domain.proj (ι z) = z.1) ∧
        (∀ (z : permutedExtendedTube n) (hz : z.1 ∈ Ω), ι ⟨z.1, hz⟩ = H.embed z)) ∧
    (∀ c : Fin 4 → ℂ,
      ∃ τ : H.domain.carrier → H.domain.carrier,
        Continuous τ ∧
        (∀ p : H.domain.carrier, H.domain.proj (τ p) = fun i => H.domain.proj p i + c) ∧
        (∀ z : permutedExtendedTube n,
          τ (H.embed z) =
            H.embed ⟨fun i => z.1 i + c, permutedExtendedTube_add_const n c z.2⟩)) ∧
    (∀ Λ : SpecialSpecialComplexLorentzGroup,
      ∃ ℓ : H.domain.carrier → H.domain.carrier,
        Continuous ℓ ∧
        (∀ p : H.domain.carrier, H.domain.proj (ℓ p) = Λ • H.domain.proj p) ∧
        (∀ z : permutedExtendedTube n,
          ℓ (H.embed z) =
            H.embed ⟨Λ • z.1, permutedExtendedTube_lorentz_invariant n Λ z.2⟩)) ∧
    (∀ π : Equiv.Perm (Fin n),
      ∃ σ : H.domain.carrier → H.domain.carrier,
        Continuous σ ∧
        (∀ p : H.domain.carrier, H.domain.proj (σ p) = H.domain.proj p ∘ π) ∧
        (∀ z : permutedExtendedTube n,
          σ (H.embed z) =
            H.embed ⟨z.1 ∘ π, permutedExtendedTube_perm_invariant n π z.2⟩))

def Target_Track1C_WightmanRiemannEnvelopeExtension (n : ℕ)
    (H : RiemannHolomorphicExtension (permutedExtendedTube n)) : Prop :=
  letI := H.domain.top
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ},
    (η = 1 ∨ η = -1) → ∀ (E : TubeExtension W), TubeCovariant R E →
    ExtendedTubePermLocalityAt n η (spinor_H_ext R W E) →
    ∃ F : (Fin n → ι) → H.domain.carrier → ℂ,
      (∀ α : Fin n → ι, IsHolomorphicOnRiemannDomain H.domain (F α)) ∧
      (∀ (α : Fin n → ι) (z : permutedExtendedTube n),
        F α (H.embed z) = wightmanPermutedTubeExt R W η E n α z.1) ∧
      (∀ (α : Fin n → ι) (z : Fin n → Fin 4 → ℂ) (hz : z ∈ forward_tube_n n),
        F α (H.embed ⟨z, forward_tube_subset_permutedExtendedTube n hz⟩) = E.H n α z) ∧
      (∀ (α : Fin n → ι) (G : H.domain.carrier → ℂ),
        IsHolomorphicOnRiemannDomain H.domain G →
        (∀ z : permutedExtendedTube n,
          G (H.embed z) = wightmanPermutedTubeExt R W η E n α z.1) →
        ∀ p : H.domain.carrier, G p = F α p) ∧
      (∀ (π : Equiv.Perm (Fin n)) (σ : H.domain.carrier → H.domain.carrier),
        Continuous σ →
        (∀ p : H.domain.carrier, H.domain.proj (σ p) = H.domain.proj p ∘ π) →
        (∀ z : permutedExtendedTube n,
          σ (H.embed z) =
            H.embed ⟨z.1 ∘ π, permutedExtendedTube_perm_invariant n π z.2⟩) →
        ∀ (α : Fin n → ι) (p : H.domain.carrier),
          F (α ∘ π) (σ p) = η ^ permInversions π * F α p) ∧
      (∀ (c : Fin 4 → ℂ) (τ : H.domain.carrier → H.domain.carrier),
        Continuous τ →
        (∀ p : H.domain.carrier, H.domain.proj (τ p) = fun i => H.domain.proj p i + c) →
        (∀ z : permutedExtendedTube n,
          τ (H.embed z) =
            H.embed ⟨fun i => z.1 i + c, permutedExtendedTube_add_const n c z.2⟩) →
        ∀ α : Fin n → ι,
          (∀ z ∈ forward_tube_n n, E.H n α (fun i => z i + c) = E.H n α z) →
          ∀ p : H.domain.carrier, F α (τ p) = F α p) ∧
      (∀ (g : SL2C × SL2C) (ℓ : H.domain.carrier → H.domain.carrier),
        Continuous ℓ →
        (∀ p : H.domain.carrier, H.domain.proj (ℓ p) = spinorPhi g • H.domain.proj p) →
        (∀ z : permutedExtendedTube n,
          ℓ (H.embed z) =
            H.embed ⟨spinorPhi g • z.1,
              permutedExtendedTube_lorentz_invariant n (spinorPhi g) z.2⟩) →
        ∀ (α : Fin n → ι) (p : H.domain.carrier),
          F α (ℓ p) = ∑ β : Fin n → ι, (∏ i : Fin n, R.σ g (α i) (β i)) * F β p)

def Target_Track1_GeneralNEnvelope : Prop :=
  ∀ n : ℕ, ∃ H : RiemannHolomorphicExtension (permutedExtendedTube n),
    IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H ∧
    Target_Track1B_RiemannEnvelopeGlobalProperties n H ∧
    Target_Track1C_WightmanRiemannEnvelopeExtension n H

def Target_Track2A_UnivalentSpacelikeDomain (n : ℕ) : Prop :=
  ∃ Ω : Set (Fin n → Fin 4 → ℂ),
    IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω ∧
    IsAnalyticExtensionDomain (permutedExtendedTube n) Ω ∧
    Ω ⊆ pairwiseCutDomain n ∧
    coeReal n '' totallySpacelike n ⊆ Ω ∧
    (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
    (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω)

def Target_Track2B_WightmanSpacelikeExtension (n : ℕ) : Prop :=
  ∃ Ω : Set (Fin n → Fin 4 → ℂ),
    IsOpen Ω ∧ IsConnected Ω ∧ permutedExtendedTube n ⊆ Ω ∧
    Ω ⊆ pairwiseCutDomain n ∧ coeReal n '' totallySpacelike n ⊆ Ω ∧
    (∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω) ∧
    (∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω) ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (R : HolomorphicLorentzRep ι) (W : WightmanFamily ι) {η : ℂ},
      (η = 1 ∨ η = -1) → ∀ (E : TubeExtension W), TubeCovariant R E →
      ExtendedTubePermLocalityAt n η (spinor_H_ext R W E) →
      ∃ F : (Fin n → ι) → (Fin n → Fin 4 → ℂ) → ℂ,
        (∀ α : Fin n → ι,
          AnalyticOnNhd ℂ (F α) Ω ∧
          Set.EqOn (F α) (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) ∧
          (∀ z ∈ forward_tube_n n, F α z = E.H n α z) ∧
          ∀ G : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ G Ω →
            Set.EqOn G (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) →
            Set.EqOn G (F α) Ω) ∧
        (∀ (π : Equiv.Perm (Fin n)) (α : Fin n → ι), ∀ z ∈ Ω,
          F (α ∘ π) (z ∘ π) = η ^ permInversions π * F α z) ∧
        (∀ (α : Fin n → ι) (c : Fin 4 → ℂ),
          (∀ z ∈ forward_tube_n n, E.H n α (fun i => z i + c) = E.H n α z) →
          ∀ z ∈ Ω, F α (fun i => z i + c) = F α z)

def Target_Track2_GeneralNSpacelike : Prop :=
  ∀ n : ℕ, Target_Track2A_UnivalentSpacelikeDomain n ∧
    Target_Track2B_WightmanSpacelikeExtension n

def Target_Track3A_ThreePointStrictUpperBound : Prop :=
  (∃ WStar ∈ invariantCutDomain3, ∀ Ω : Set (Fin 3 → ℂ),
    IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω → WStar ∉ Ω) ∧
  (∃ zStar ∈ pairwiseCutDomain 3, ∀ Ω : Set (Fin 3 → Fin 4 → ℂ),
    IsHolomorphicExtensionDomain (permutedExtendedTube 3) Ω → zStar ∉ Ω)

def Target_Track3B_ThreePointDeepBoundaryPiercing : Prop :=
  ∃ Ω : Set (Fin 3 → ℂ),
    IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω ∧
    ∃ W ∈ Ω ∩ kwSurface12, 3 * Real.pi / 4 < cutArg (W 0) ∧ 3 * Real.pi / 4 < cutArg (W 1)

def Target_Track3_ThreePointSharpBounds : Prop :=
  Target_Track3A_ThreePointStrictUpperBound ∧
    Target_Track3B_ThreePointDeepBoundaryPiercing

def Provisional_Track3C_ThreePointUnivalentEnvelope : Prop :=
  ∃ Ω : Set (Fin 3 → ℂ),
    IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω ∧
    IsDomainOfHolomorphyC Ω ∧
    Ω ⊂ invariantCutDomain3 ∧
    (∀ (π : Equiv.Perm (Fin 3)), ∀ W ∈ Ω, permInv3 π W ∈ Ω)

def Target_NPointWightmanEnvelopeProblem : Prop :=
  Baseline_NPointFoundations ∧
    Target_Track1_GeneralNEnvelope ∧
    Target_Track2_GeneralNSpacelike ∧
    Target_Track3_ThreePointSharpBounds

theorem assemble_nPointWightmanEnvelopeProblem
    (h1 : Target_Track1_GeneralNEnvelope)
    (h2 : Target_Track2_GeneralNSpacelike)
    (h3 : Target_Track3_ThreePointSharpBounds) :
    Target_NPointWightmanEnvelopeProblem :=
  ⟨baseline_nPointFoundations, h1, h2, h3⟩

end

end QFT
