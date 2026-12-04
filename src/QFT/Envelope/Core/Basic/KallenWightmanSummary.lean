import QFT.FreeField.Fock
import QFT.Envelope.Core.Basic.BochnerSeed3

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma isOpen_octWedge (i j k : Fin 3) : IsOpen (octWedge i j k) := by
  have h1 : IsOpen { θ : Fin 3 → ℝ | θ i < 0 } := isOpen_Iio.preimage (continuous_apply i)
  have h2 : IsOpen { θ : Fin 3 → ℝ | 0 < θ j } :=
    isOpen_lt continuous_const (continuous_apply j)
  have h3 : IsOpen { θ : Fin 3 → ℝ | θ j - θ i < Real.pi } :=
    isOpen_Iio.preimage ((continuous_apply j).sub (continuous_apply i))
  have h4 : IsOpen { θ : Fin 3 → ℝ | θ i < θ k } :=
    isOpen_lt (continuous_apply i) (continuous_apply k)
  have h5 : IsOpen { θ : Fin 3 → ℝ | θ k < θ j } :=
    isOpen_lt (continuous_apply k) (continuous_apply j)
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

private lemma convex_octUp (k a b : Fin 3) : Convex ℝ (octUp k a b) :=
    fun x hx y hy c d hc hd hcd => by
  simp only [octUp, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨p44_convex_lt hc hd hcd hx.1 hy.1, ?_, ?_, ?_, ?_⟩
  · have hn := p44_convex_lt hc hd hcd (neg_lt_zero.mpr hx.2.1) (neg_lt_zero.mpr hy.2.1)
    linarith
  · have hn := p44_convex_lt hc hd hcd (neg_lt_zero.mpr hx.2.2.1) (neg_lt_zero.mpr hy.2.2.1)
    linarith
  · have heq : (c * x a + d * y a) - (c * x k + d * y k) = c * (x a - x k) + d * (y a - y k) := by
      ring
    rw [heq]
    exact p44_convex_lt hc hd hcd hx.2.2.2.1 hy.2.2.2.1
  · have heq : (c * x b + d * y b) - (c * x k + d * y k) = c * (x b - x k) + d * (y b - y k) := by
      ring
    rw [heq]
    exact p44_convex_lt hc hd hcd hx.2.2.2.2 hy.2.2.2.2

private lemma convex_octDown (k a b : Fin 3) : Convex ℝ (octDown k a b) :=
    fun x hx y hy c d hc hd hcd => by
  simp only [octDown, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, p44_convex_lt hc hd hcd hx.2.1 hy.2.1, p44_convex_lt hc hd hcd hx.2.2.1 hy.2.2.1,
    ?_, ?_⟩
  · have hn := p44_convex_lt hc hd hcd (neg_lt_zero.mpr hx.1) (neg_lt_zero.mpr hy.1)
    linarith
  · have heq : (c * x k + d * y k) - (c * x a + d * y a) = c * (x k - x a) + d * (y k - y a) := by
      ring
    rw [heq]
    exact p44_convex_lt hc hd hcd hx.2.2.2.1 hy.2.2.2.1
  · have heq : (c * x k + d * y k) - (c * x b + d * y b) = c * (x k - x b) + d * (y k - y b) := by
      ring
    rw [heq]
    exact p44_convex_lt hc hd hcd hx.2.2.2.2 hy.2.2.2.2

private lemma convex_octWedge (i j k : Fin 3) : Convex ℝ (octWedge i j k) :=
    fun x hx y hy c d hc hd hcd => by
  simp only [octWedge, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨p44_convex_lt hc hd hcd hx.1 hy.1, ?_, ?_, ?_, ?_⟩
  · have hn := p44_convex_lt hc hd hcd (neg_lt_zero.mpr hx.2.1) (neg_lt_zero.mpr hy.2.1)
    linarith
  · have heq : (c * x j + d * y j) - (c * x i + d * y i) = c * (x j - x i) + d * (y j - y i) := by
      ring
    rw [heq]
    exact p44_convex_lt hc hd hcd hx.2.2.1 hy.2.2.1
  · have hn := p44_convex_lt hc hd hcd (sub_lt_zero.mpr hx.2.2.2.1) (sub_lt_zero.mpr hy.2.2.2.1)
    linarith
  · have hn := p44_convex_lt hc hd hcd (sub_lt_zero.mpr hx.2.2.2.2) (sub_lt_zero.mpr hy.2.2.2.2)
    linarith

lemma isOpen_bochnerSeedChain3 (i : Fin 12) : IsOpen (bochnerSeedChain3 i) := by
  fin_cases i <;>
    first | exact isOpen_octUp _ _ _ | exact isOpen_octDown _ _ _ | exact isOpen_octWedge _ _ _

lemma convex_bochnerSeedChain3 (i : Fin 12) : Convex ℝ (bochnerSeedChain3 i) := by
  fin_cases i <;>
    first | exact convex_octUp _ _ _ | exact convex_octDown _ _ _ | exact convex_octWedge _ _ _

lemma bochnerSeedChain3_adj_nonempty (i : Fin 11) :
    (bochnerSeedChain3 i.castSucc ∩ bochnerSeedChain3 i.succ).Nonempty := by
  fin_cases i
  · exact ⟨![-(Real.pi / 4), Real.pi / 2, Real.pi / 4],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  · exact ⟨![-(Real.pi / 2), Real.pi / 4, -(Real.pi / 4)],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  · exact ⟨![-(Real.pi / 4), Real.pi / 4, -(Real.pi / 2)],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  · exact ⟨![Real.pi / 4, Real.pi / 2, -(Real.pi / 4)],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  · exact ⟨![Real.pi / 2, Real.pi / 4, -(Real.pi / 4)],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  · exact ⟨![Real.pi / 4, -(Real.pi / 4), -(Real.pi / 2)],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  · exact ⟨![Real.pi / 4, -(Real.pi / 2), -(Real.pi / 4)],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  · exact ⟨![Real.pi / 2, -(Real.pi / 4), Real.pi / 4],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  · exact ⟨![Real.pi / 4, -(Real.pi / 4), Real.pi / 2],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  · exact ⟨![-(Real.pi / 4), -(Real.pi / 2), Real.pi / 4],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  · exact ⟨![-(Real.pi / 2), -(Real.pi / 4), Real.pi / 4],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos],
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩

lemma isOpen_bochnerTubeSeed3 : IsOpen bochnerTubeSeed3 :=
  isOpen_iUnion isOpen_bochnerSeedChain3

lemma isOpen_bochnerLogBase3 : IsOpen bochnerLogBase3 := by
  have h1 : IsOpen { θ : Fin 3 → ℝ | ∀ k : Fin 3, |θ k| < Real.pi } := by
    have heq1 : { θ : Fin 3 → ℝ | ∀ k : Fin 3, |θ k| < Real.pi } =
        ⋂ k : Fin 3, { θ : Fin 3 → ℝ | |θ k| < Real.pi } := by ext; simp
    rw [heq1]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_Iio.preimage (continuous_abs.comp (continuous_apply k))
  have h2 : IsOpen { θ : Fin 3 → ℝ | ∀ i j : Fin 3, |θ i - θ j| < Real.pi } := by
    have heq2 : { θ : Fin 3 → ℝ | ∀ i j : Fin 3, |θ i - θ j| < Real.pi } =
        ⋂ i : Fin 3, ⋂ j : Fin 3, { θ : Fin 3 → ℝ | |θ i - θ j| < Real.pi } := by ext; simp
    rw [heq2]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply i).sub (continuous_apply j)))
  have h3 : IsOpen { θ : Fin 3 → ℝ | |θ 0 + θ 1 + θ 2| < 2 * Real.pi } :=
    isOpen_Iio.preimage (continuous_abs.comp
      (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)))
  exact h1.inter (h2.inter h3)

lemma convex_bochnerLogBase3 : Convex ℝ bochnerLogBase3 := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  refine ⟨fun k => ?_, fun i j => ?_, ?_⟩
  · have htri : |(a • θ₁ + b • θ₂) k| ≤ a * |θ₁ k| + b * |θ₂ k| := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * θ₁ k + b * θ₂ k| ≤ |a * θ₁ k| + |b * θ₂ k| := abs_add_le _ _
        _ = a * |θ₁ k| + b * |θ₂ k| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hm := convex_Ioo (-Real.pi) Real.pi (abs_lt.mp (h₁.1 k)) (abs_lt.mp (h₂.1 k)) ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using h₂.1 k
    · have : a * |θ₁ k| + b * |θ₂ k| < a * Real.pi + b * Real.pi :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h₁.1 k) ha_pos)
          (mul_le_mul_of_nonneg_left (h₂.1 k).le hb)
      have hpi : a * Real.pi + b * Real.pi = Real.pi := by linear_combination Real.pi * hab
      linarith
  · have htri : |(a • θ₁ + b • θ₂) i - (a • θ₁ + b • θ₂) j| ≤
        a * |θ₁ i - θ₁ j| + b * |θ₂ i - θ₂ j| := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : (a * θ₁ i + b * θ₂ i) - (a * θ₁ j + b * θ₂ j) =
          a * (θ₁ i - θ₁ j) + b * (θ₂ i - θ₂ j) := by ring
      rw [this]
      calc |a * (θ₁ i - θ₁ j) + b * (θ₂ i - θ₂ j)|
          ≤ |a * (θ₁ i - θ₁ j)| + |b * (θ₂ i - θ₂ j)| := abs_add_le _ _
        _ = a * |θ₁ i - θ₁ j| + b * |θ₂ i - θ₂ j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using h₂.2.1 i j
    · have : a * |θ₁ i - θ₁ j| + b * |θ₂ i - θ₂ j| < a * Real.pi + b * Real.pi :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (h₁.2.1 i j) ha_pos)
          (mul_le_mul_of_nonneg_left (h₂.2.1 i j).le hb)
      have hpi : a * Real.pi + b * Real.pi = Real.pi := by linear_combination Real.pi * hab
      linarith
  · have htri : |(a • θ₁ + b • θ₂) 0 + (a • θ₁ + b • θ₂) 1 + (a • θ₁ + b • θ₂) 2| ≤
        a * |θ₁ 0 + θ₁ 1 + θ₁ 2| + b * |θ₂ 0 + θ₂ 1 + θ₂ 2| := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : (a * θ₁ 0 + b * θ₂ 0) + (a * θ₁ 1 + b * θ₂ 1) + (a * θ₁ 2 + b * θ₂ 2) =
          a * (θ₁ 0 + θ₁ 1 + θ₁ 2) + b * (θ₂ 0 + θ₂ 1 + θ₂ 2) := by ring
      rw [this]
      calc |a * (θ₁ 0 + θ₁ 1 + θ₁ 2) + b * (θ₂ 0 + θ₂ 1 + θ₂ 2)|
          ≤ |a * (θ₁ 0 + θ₁ 1 + θ₁ 2)| + |b * (θ₂ 0 + θ₂ 1 + θ₂ 2)| := abs_add_le _ _
        _ = a * |θ₁ 0 + θ₁ 1 + θ₁ 2| + b * |θ₂ 0 + θ₂ 1 + θ₂ 2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using h₂.2.2
    · have : a * |θ₁ 0 + θ₁ 1 + θ₁ 2| + b * |θ₂ 0 + θ₂ 1 + θ₂ 2| <
          a * (2 * Real.pi) + b * (2 * Real.pi) :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁.2.2 ha_pos)
          (mul_le_mul_of_nonneg_left h₂.2.2.le hb)
      have hpi : a * (2 * Real.pi) + b * (2 * Real.pi) = 2 * Real.pi := by
        linear_combination 2 * Real.pi * hab
      linarith

private lemma perm_invExpMap3_tube_mem {σ : Equiv.Perm (Fin 3)} {S : Set (Fin 3 → ℝ)}
    (hS : invExpMap3 '' TubeDomain S ⊆ invariantExtendedTube3)
    {Z : Fin 3 → ℂ} (hZ : (fun k => Z (σ k)) ∈ TubeDomain S) :
    invExpMap3 Z ∈ invariantPermutedTube3 := by
  have h1 : invExpMap3 (fun k => Z (σ k)) ∈ invariantExtendedTube3 := hS ⟨fun k => Z (σ k), hZ, rfl⟩
  have h2 : permInv3 (permInvDual σ) (invExpMap3 Z) = invExpMap3 (fun k => Z (σ k)) := by
    rw [permInv3_permInvDual]
    rfl
  rw [invariantPermutedTube3_eq_union_perm]
  refine Set.mem_iUnion.mpr ⟨permInvDual σ, ?_⟩
  rw [Set.mem_preimage, h2]
  exact h1

private lemma p44_fin3_vec_inj {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective (![i, j, k] : Fin 3 → Fin 3) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    (first | rfl | exact False.elim (hij hab) | exact False.elim (hik hab) |
      exact False.elim (hjk hab) | exact False.elim (hij hab.symm) |
      exact False.elim (hik hab.symm) | exact False.elim (hjk hab.symm))

private lemma invExpMap3_octWedge_subset_invariantPermutedTube3 (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    invExpMap3 '' TubeDomain (octWedge i j k) ⊆ invariantPermutedTube3 := by
  rintro _ ⟨Z, hZ, rfl⟩
  let σ₀ : Fin 3 → Fin 3 := ![i, j, k]
  have hσ₀_inj : Function.Injective σ₀ := p44_fin3_vec_inj hij hik hjk
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σ₀ ((Finite.injective_iff_bijective).mp hσ₀_inj)
  have hZ_half : (fun t => Z (σ t)) ∈ TubeDomain bochnerHalfBox12 := by
    have h0 : σ 0 = i := rfl
    have h1 : σ 1 = j := rfl
    have h2 : σ 2 = k := rfl
    change (fun t => (Z (σ t)).im) ∈ bochnerHalfBox12
    simp only [bochnerHalfBox12, Set.mem_ofPred_eq, h0, h1, h2]
    exact ⟨hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2.le⟩
  exact perm_invExpMap3_tube_mem invExpMap3_bochnerHalfBox12_subset_invariantExtendedTube3 hZ_half

private lemma invExpMap3_octUp_subset_invariantPermutedTube3 (k a b : Fin 3)
    (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) :
    invExpMap3 '' TubeDomain (octUp k a b) ⊆ invariantPermutedTube3 := by
  rintro _ ⟨Z, hZ, rfl⟩
  rcases le_or_gt (Z b).im (Z a).im with hba | hab_im
  · let σ₀ : Fin 3 → Fin 3 := ![k, a, b]
    have hσ₀_inj : Function.Injective σ₀ := p44_fin3_vec_inj hka hkb hab
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σ₀ ((Finite.injective_iff_bijective).mp hσ₀_inj)
    have hZ_half : (fun t => Z (σ t)) ∈ TubeDomain bochnerHalfBox12 := by
      have h0 : σ 0 = k := rfl
      have h1 : σ 1 = a := rfl
      have h2 : σ 2 = b := rfl
      change (fun t => (Z (σ t)).im) ∈ bochnerHalfBox12
      simp only [bochnerHalfBox12, Set.mem_ofPred_eq, h0, h1, h2]
      exact ⟨hZ.1, hZ.2.1, hZ.2.2.2.1, hZ.1.trans hZ.2.2.1, hba⟩
    exact perm_invExpMap3_tube_mem invExpMap3_bochnerHalfBox12_subset_invariantExtendedTube3 hZ_half
  · let σ₀ : Fin 3 → Fin 3 := ![k, b, a]
    have hσ₀_inj : Function.Injective σ₀ := p44_fin3_vec_inj hkb hka hab.symm
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective σ₀ ((Finite.injective_iff_bijective).mp hσ₀_inj)
    have hZ_half : (fun t => Z (σ t)) ∈ TubeDomain bochnerHalfBox12 := by
      have h0 : σ 0 = k := rfl
      have h1 : σ 1 = b := rfl
      have h2 : σ 2 = a := rfl
      change (fun t => (Z (σ t)).im) ∈ bochnerHalfBox12
      simp only [bochnerHalfBox12, Set.mem_ofPred_eq, h0, h1, h2]
      exact ⟨hZ.1, hZ.2.2.1, hZ.2.2.2.2, hZ.1.trans hZ.2.1, hab_im.le⟩
    exact perm_invExpMap3_tube_mem invExpMap3_bochnerHalfBox12_subset_invariantExtendedTube3 hZ_half

private lemma invExpMap3_octDown_subset_invariantPermutedTube3 (k a b : Fin 3)
    (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) :
    invExpMap3 '' TubeDomain (octDown k a b) ⊆ invariantPermutedTube3 := by
  rintro _ ⟨Z, hZ, rfl⟩
  let Z' : Fin 3 → ℂ := fun t => starRingEnd ℂ (Z t)
  have hZ'_up : Z' ∈ TubeDomain (octUp k a b) := by
    change (fun t => -(Z t).im) ∈ octUp k a b
    refine ⟨by linarith [hZ.1], by linarith [hZ.2.1], by linarith [hZ.2.2.1],
      by linarith [hZ.2.2.2.1], by linarith [hZ.2.2.2.2]⟩
  have h_in : invExpMap3 Z' ∈ invariantPermutedTube3 :=
    invExpMap3_octUp_subset_invariantPermutedTube3 k a b hka hkb hab ⟨Z', hZ'_up, rfl⟩
  have hc := invariantPermutedTube3_conj_invariant h_in
  have heq : conjInv3 (invExpMap3 Z') = invExpMap3 Z := by
    rw [conjInv3_invExpMap3]
    ext t
    simp [Z', invExpMap3]
  rwa [heq] at hc

lemma invExpMap3_bochnerTubeSeed3_subset_invariantPermutedTube3 :
    invExpMap3 '' TubeDomain bochnerTubeSeed3 ⊆ invariantPermutedTube3 := by
  rintro _ ⟨Z, hZ, rfl⟩
  have h_exists : ∃ i : Fin 12, Z ∈ TubeDomain (bochnerSeedChain3 i) := by
    change (fun k => (Z k).im) ∈ ⋃ i : Fin 12, bochnerSeedChain3 i at hZ
    simpa [TubeDomain] using Set.mem_iUnion.mp hZ
  rcases h_exists with ⟨i, hi⟩
  fin_cases i
  · exact invExpMap3_octUp_subset_invariantPermutedTube3 0 1 2
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octWedge_subset_invariantPermutedTube3 0 1 2
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octDown_subset_invariantPermutedTube3 1 0 2
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octWedge_subset_invariantPermutedTube3 2 1 0
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octUp_subset_invariantPermutedTube3 2 0 1
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octWedge_subset_invariantPermutedTube3 2 0 1
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octDown_subset_invariantPermutedTube3 0 1 2
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octWedge_subset_invariantPermutedTube3 1 0 2
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octUp_subset_invariantPermutedTube3 1 0 2
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octWedge_subset_invariantPermutedTube3 1 2 0
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octDown_subset_invariantPermutedTube3 2 0 1
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩
  · exact invExpMap3_octWedge_subset_invariantPermutedTube3 0 2 1
      (by decide) (by decide) (by decide) ⟨Z, hi, rfl⟩

private lemma p44_fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  fin_cases t <;> simp

private lemma p44_fin3_exhaustive {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (t : Fin 3) : t = x ∨ t = y ∨ t = z := by
  rcases p44_fin3_cases x with rfl | rfl | rfl <;>
    rcases p44_fin3_cases y with rfl | rfl | rfl <;>
    rcases p44_fin3_cases z with rfl | rfl | rfl <;>
    (try exact False.elim (hxy rfl)) <;>
    (try exact False.elim (hxz rfl)) <;>
    (try exact False.elim (hyz rfl)) <;>
    (rcases p44_fin3_cases t with rfl | rfl | rfl <;> simp)

private lemma p44_fin3_sum {x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (θ : Fin 3 → ℝ) : θ 0 + θ 1 + θ 2 = θ x + θ y + θ z := by
  rcases p44_fin3_cases x with rfl | rfl | rfl <;>
    rcases p44_fin3_cases y with rfl | rfl | rfl <;>
    rcases p44_fin3_cases z with rfl | rfl | rfl <;>
    (try exact False.elim (hxy rfl)) <;>
    (try exact False.elim (hxz rfl)) <;>
    (try exact False.elim (hyz rfl)) <;>
    ring

private lemma bochnerSeedChain3_subset_bochnerLogBase3 (i : Fin 12) :
    bochnerSeedChain3 i ⊆ bochnerLogBase3 := by
  have hUp : ∀ {k a b : Fin 3}, k ≠ a → k ≠ b → a ≠ b → octUp k a b ⊆ bochnerLogBase3 := by
    intro k a b hka hkb hab θ hθ
    have hfa := p44_fin3_exhaustive hka hkb hab
    have h0k : |θ k| < Real.pi := abs_lt.mpr ⟨by linarith [hθ.1, hθ.2.1, hθ.2.2.2.1],
      by linarith [hθ.1, Real.pi_pos]⟩
    have h0a : |θ a| < Real.pi := abs_lt.mpr ⟨by linarith [hθ.2.1, Real.pi_pos],
      by linarith [hθ.1, hθ.2.2.2.1]⟩
    have h0b : |θ b| < Real.pi := abs_lt.mpr ⟨by linarith [hθ.2.2.1, Real.pi_pos],
      by linarith [hθ.1, hθ.2.2.2.2]⟩
    have h_abs_k : ∀ t : Fin 3, |θ t| < Real.pi := fun t => by
      rcases hfa t with rfl | rfl | rfl <;> assumption
    have h_abs_diff : ∀ u v : Fin 3, |θ u - θ v| < Real.pi := fun u v => by
      rcases hfa u with rfl | rfl | rfl <;> rcases hfa v with rfl | rfl | rfl <;>
        rw [abs_lt] <;> constructor <;>
        (first | linarith [Real.pi_pos] | linarith [hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, hθ.2.2.2.2])
    have h_sum : |θ 0 + θ 1 + θ 2| < 2 * Real.pi := by
      rw [p44_fin3_sum hka hkb hab θ, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, hθ.2.2.2.2, Real.pi_pos]
    exact ⟨h_abs_k, h_abs_diff, h_sum⟩
  have hW : ∀ {p q r : Fin 3}, p ≠ q → p ≠ r → q ≠ r → octWedge p q r ⊆ bochnerLogBase3 := by
    intro p q r hpq hpr hqr θ hθ
    have hfa := p44_fin3_exhaustive hpq hpr hqr
    have h_abs_k : ∀ t : Fin 3, |θ t| < Real.pi := fun t => by
      rcases hfa t with rfl | rfl | rfl <;> rw [abs_lt] <;> constructor <;>
        linarith [hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, hθ.2.2.2.2, Real.pi_pos]
    have h_abs_diff : ∀ u v : Fin 3, |θ u - θ v| < Real.pi := fun u v => by
      rcases hfa u with rfl | rfl | rfl <;> rcases hfa v with rfl | rfl | rfl <;>
        rw [abs_lt] <;> constructor <;>
        (first | linarith [Real.pi_pos] |
          linarith [hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, hθ.2.2.2.2])
    have h_sum : |θ 0 + θ 1 + θ 2| < 2 * Real.pi := by
      rw [p44_fin3_sum hpq hpr hqr θ, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2.1, hθ.2.2.1, hθ.2.2.2.1, hθ.2.2.2.2, Real.pi_pos]
    exact ⟨h_abs_k, h_abs_diff, h_sum⟩
  have hDown : ∀ {k a b : Fin 3}, k ≠ a → k ≠ b → a ≠ b → octDown k a b ⊆ bochnerLogBase3 := by
    intro k a b hka hkb hab θ hθ
    have hneg : (-θ) ∈ bochnerLogBase3 := hUp hka hkb hab (by
      simp only [octUp, Set.mem_ofPred_eq, Pi.neg_apply]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2.1], by linarith [hθ.2.2.1],
        by linarith [hθ.2.2.2.1], by linarith [hθ.2.2.2.2]⟩)
    refine ⟨fun t => by simpa using hneg.1 t, fun u v => ?_, ?_⟩
    · have h1 := hneg.2.1 v u
      simpa [sub_eq_add_neg, add_comm] using h1
    · have h2 := hneg.2.2
      have h_id : (-θ) 0 + (-θ) 1 + (-θ) 2 = -(θ 0 + θ 1 + θ 2) := by simp [Pi.neg_apply]; ring
      rw [h_id, abs_neg] at h2
      exact h2
  fin_cases i
  · exact hUp (by decide) (by decide) (by decide)
  · exact hW (by decide) (by decide) (by decide)
  · exact hDown (by decide) (by decide) (by decide)
  · exact hW (by decide) (by decide) (by decide)
  · exact hUp (by decide) (by decide) (by decide)
  · exact hW (by decide) (by decide) (by decide)
  · exact hDown (by decide) (by decide) (by decide)
  · exact hW (by decide) (by decide) (by decide)
  · exact hUp (by decide) (by decide) (by decide)
  · exact hW (by decide) (by decide) (by decide)
  · exact hDown (by decide) (by decide) (by decide)
  · exact hW (by decide) (by decide) (by decide)

private lemma mem_bochnerTubeSeed3_iff (θ : Fin 3 → ℝ) :
    θ ∈ bochnerTubeSeed3 ↔
      ∃ k a b : Fin 3, k ≠ a ∧ k ≠ b ∧ a ≠ b ∧
        (θ ∈ octUp k a b ∨ θ ∈ octDown k a b ∨ θ ∈ octWedge k a b) := by
  constructor
  · intro hθ
    rcases Set.mem_iUnion.mp (by simpa [bochnerTubeSeed3] using hθ) with ⟨i, hi⟩
    fin_cases i
    · exact ⟨0, 1, 2, by decide, by decide, by decide, Or.inl hi⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, Or.inr (Or.inr hi)⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, Or.inr (Or.inl hi)⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, Or.inr (Or.inr hi)⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, Or.inl hi⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, Or.inr (Or.inr hi)⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, Or.inr (Or.inl hi)⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, Or.inr (Or.inr hi)⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, Or.inl hi⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, Or.inr (Or.inr hi)⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, Or.inr (Or.inl hi)⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, Or.inr (Or.inr hi)⟩
  · rintro ⟨k, a, b, hka, hkb, hab, h⟩
    have h_mem : ∀ {p q r : Fin 3}, p ≠ q → p ≠ r → q ≠ r →
        (θ ∈ octUp p q r ∨ θ ∈ octDown p q r ∨ θ ∈ octWedge p q r) →
        θ ∈ bochnerTubeSeed3 := by
      intro p q r hpq hpr hqr hp
      rw [bochnerTubeSeed3, Set.mem_iUnion]
      rcases hp with h1 | h2 | h3
      · fin_cases p <;> fin_cases q <;> fin_cases r
        all_goals
          try exact False.elim (hpq rfl)
          try exact False.elim (hpr rfl)
          try exact False.elim (hqr rfl)
        · exact ⟨0, h1⟩
        · exact ⟨0, ⟨h1.1, h1.2.2.1, h1.2.1, h1.2.2.2.2, h1.2.2.2.1⟩⟩
        · exact ⟨8, h1⟩
        · exact ⟨8, ⟨h1.1, h1.2.2.1, h1.2.1, h1.2.2.2.2, h1.2.2.2.1⟩⟩
        · exact ⟨4, h1⟩
        · exact ⟨4, ⟨h1.1, h1.2.2.1, h1.2.1, h1.2.2.2.2, h1.2.2.2.1⟩⟩
      · fin_cases p <;> fin_cases q <;> fin_cases r
        all_goals
          try exact False.elim (hpq rfl)
          try exact False.elim (hpr rfl)
          try exact False.elim (hqr rfl)
        · exact ⟨6, h2⟩
        · exact ⟨6, ⟨h2.1, h2.2.2.1, h2.2.1, h2.2.2.2.2, h2.2.2.2.1⟩⟩
        · exact ⟨2, h2⟩
        · exact ⟨2, ⟨h2.1, h2.2.2.1, h2.2.1, h2.2.2.2.2, h2.2.2.2.1⟩⟩
        · exact ⟨10, h2⟩
        · exact ⟨10, ⟨h2.1, h2.2.2.1, h2.2.1, h2.2.2.2.2, h2.2.2.2.1⟩⟩
      · fin_cases p <;> fin_cases q <;> fin_cases r
        all_goals
          try exact False.elim (hpq rfl)
          try exact False.elim (hpr rfl)
          try exact False.elim (hqr rfl)
        · exact ⟨1, h3⟩
        · exact ⟨11, h3⟩
        · exact ⟨7, h3⟩
        · exact ⟨9, h3⟩
        · exact ⟨5, h3⟩
        · exact ⟨3, h3⟩
    exact h_mem hka hkb hab h

private lemma neg_mem_bochnerTubeSeed3 {θ : Fin 3 → ℝ} (hθ : θ ∈ bochnerTubeSeed3) :
    (-θ) ∈ bochnerTubeSeed3 := by
  rw [mem_bochnerTubeSeed3_iff] at hθ ⊢
  rcases hθ with ⟨k, a, b, hka, hkb, hab, h⟩
  rcases h with h1 | h2 | h3
  · refine ⟨k, a, b, hka, hkb, hab, Or.inr (Or.inl ?_)⟩
    simp only [octDown, Set.mem_ofPred_eq, Pi.neg_apply]
    exact ⟨by linarith [h1.1], by linarith [h1.2.1], by linarith [h1.2.2.1],
      by linarith [h1.2.2.2.1], by linarith [h1.2.2.2.2]⟩
  · refine ⟨k, a, b, hka, hkb, hab, Or.inl ?_⟩
    simp only [octUp, Set.mem_ofPred_eq, Pi.neg_apply]
    exact ⟨by linarith [h2.1], by linarith [h2.2.1], by linarith [h2.2.2.1],
      by linarith [h2.2.2.2.1], by linarith [h2.2.2.2.2]⟩
  · refine ⟨a, k, b, hka.symm, hab, hkb, Or.inr (Or.inr ?_)⟩
    simp only [octWedge, Set.mem_ofPred_eq, Pi.neg_apply]
    exact ⟨by linarith [h3.2.1], by linarith [h3.1], by linarith [h3.2.2.1],
      by linarith [h3.2.2.2.2], by linarith [h3.2.2.2.1]⟩

private lemma comp_perm_mem_bochnerTubeSeed3 (σ : Equiv.Perm (Fin 3)) {θ : Fin 3 → ℝ}
    (hθ : θ ∈ bochnerTubeSeed3) : (fun t => θ (σ t)) ∈ bochnerTubeSeed3 := by
  rw [mem_bochnerTubeSeed3_iff] at hθ ⊢
  rcases hθ with ⟨k, a, b, hka, hkb, hab, h⟩
  refine ⟨σ⁻¹ k, σ⁻¹ a, σ⁻¹ b, fun e => hka (σ⁻¹.injective e), fun e => hkb (σ⁻¹.injective e),
    fun e => hab (σ⁻¹.injective e), ?_⟩
  rcases h with h1 | h2 | h3
  · exact Or.inl (by simpa [octUp, σ.apply_symm_apply] using h1)
  · exact Or.inr (Or.inl (by simpa [octDown, σ.apply_symm_apply] using h2))
  · exact Or.inr (Or.inr (by simpa [octWedge, σ.apply_symm_apply] using h3))

private lemma neg_mem_convexHull_bochnerTubeSeed3 {θ : Fin 3 → ℝ}
    (hθ : θ ∈ convexHull ℝ bochnerTubeSeed3) : (-θ) ∈ convexHull ℝ bochnerTubeSeed3 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := -LinearMap.id
  have h_pre : bochnerTubeSeed3 ⊆ L ⁻¹' convexHull ℝ bochnerTubeSeed3 := fun v hv =>
    subset_convexHull ℝ bochnerTubeSeed3 (neg_mem_bochnerTubeSeed3 hv)
  have h_conv : Convex ℝ (L ⁻¹' convexHull ℝ bochnerTubeSeed3) :=
    (convex_convexHull ℝ bochnerTubeSeed3).linear_preimage L
  exact convexHull_min h_pre h_conv hθ

private lemma comp_perm_mem_convexHull_bochnerTubeSeed3 (σ : Equiv.Perm (Fin 3)) {θ : Fin 3 → ℝ}
    (hθ : θ ∈ convexHull ℝ bochnerTubeSeed3) :
    (fun k => θ (σ k)) ∈ convexHull ℝ bochnerTubeSeed3 := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v k => v (σ k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h_pre : bochnerTubeSeed3 ⊆ L ⁻¹' convexHull ℝ bochnerTubeSeed3 := fun v hv =>
    subset_convexHull ℝ bochnerTubeSeed3 (comp_perm_mem_bochnerTubeSeed3 σ hv)
  have h_conv : Convex ℝ (L ⁻¹' convexHull ℝ bochnerTubeSeed3) :=
    (convex_convexHull ℝ bochnerTubeSeed3).linear_preimage L
  exact convexHull_min h_pre h_conv hθ

private lemma bochner_zero_mem_convexHull :
    (0 : Fin 3 → ℝ) ∈ convexHull ℝ bochnerTubeSeed3 := by
  let p₁ : Fin 3 → ℝ := ![-(Real.pi / 4), Real.pi / 2, Real.pi / 4]
  have hp₁ : p₁ ∈ bochnerTubeSeed3 :=
    Set.mem_iUnion.mpr ⟨(0 : Fin 12),
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [p₁] <;> linarith [Real.pi_pos]⟩
  have hp₂' : -p₁ ∈ bochnerTubeSeed3 := neg_mem_bochnerTubeSeed3 hp₁
  have hconv : (0 : Fin 3 → ℝ) = (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • (-p₁) := by
    ext k; simp
  rw [hconv]
  exact (convex_convexHull ℝ bochnerTubeSeed3)
    (subset_convexHull ℝ _ hp₁) (subset_convexHull ℝ _ hp₂')
    (by norm_num) (by norm_num) (by norm_num)

private lemma bochner_half_pi_e0_mem_convexHull :
    ![Real.pi / 2, 0, 0] ∈ convexHull ℝ bochnerTubeSeed3 := by
  let p₁ : Fin 3 → ℝ := ![Real.pi / 2, -(Real.pi / 4), Real.pi / 8]
  let p₂ : Fin 3 → ℝ := ![Real.pi / 2, Real.pi / 4, -(Real.pi / 8)]
  have hp₁ : p₁ ∈ bochnerTubeSeed3 :=
    Set.mem_iUnion.mpr ⟨(7 : Fin 12),
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [p₁] <;> linarith [Real.pi_pos]⟩
  have hp₂ : p₂ ∈ bochnerTubeSeed3 :=
    Set.mem_iUnion.mpr ⟨(5 : Fin 12),
      by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [p₂] <;> linarith [Real.pi_pos]⟩
  have heq : ![Real.pi / 2, 0, 0] = (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ := by
    ext k; fin_cases k <;> simp [p₁, p₂]
    ring
  rw [heq]
  exact (convex_convexHull ℝ bochnerTubeSeed3)
    (subset_convexHull ℝ _ hp₁) (subset_convexHull ℝ _ hp₂)
    (by norm_num) (by norm_num) (by norm_num)

private lemma bochner_ray00s_mem_convexHull {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ![0, 0, s * Real.pi] ∈ convexHull ℝ bochnerTubeSeed3 := by
  let δ : ℝ := min (s * Real.pi / 2) ((1 - s) * Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (div_pos (mul_pos hs0 Real.pi_pos) (by norm_num))
    (div_pos (mul_pos (by linarith) Real.pi_pos) (by norm_num))
  have hδ_lt_spi : s * Real.pi + δ < Real.pi := by
    have hle : δ ≤ (1 - s) * Real.pi / 4 := min_le_right _ _
    nlinarith [Real.pi_pos]
  have hδ_lt_pi : 2 * δ < Real.pi := by
    have hle : δ ≤ (1 - s) * Real.pi / 4 := min_le_right _ _
    nlinarith [Real.pi_pos]
  let p₁ : Fin 3 → ℝ := ![-δ, δ, s * Real.pi]
  let p₂ : Fin 3 → ℝ := ![δ, -δ, s * Real.pi]
  have hp₁ : p₁ ∈ bochnerTubeSeed3 :=
    Set.mem_iUnion.mpr ⟨(0 : Fin 12), by
      change -δ < 0 ∧ 0 < δ ∧ 0 < s * Real.pi ∧ δ - -δ < Real.pi ∧ s * Real.pi - -δ < Real.pi
      exact ⟨by linarith, hδ_pos, mul_pos hs0 Real.pi_pos, by linarith, by linarith⟩⟩
  have hp₂ : p₂ ∈ bochnerTubeSeed3 :=
    Set.mem_iUnion.mpr ⟨(8 : Fin 12), by
      change -δ < 0 ∧ 0 < δ ∧ 0 < s * Real.pi ∧ δ - -δ < Real.pi ∧ s * Real.pi - -δ < Real.pi
      exact ⟨by linarith, hδ_pos, mul_pos hs0 Real.pi_pos, by linarith, by linarith⟩⟩
  have heq : ![0, 0, s * Real.pi] = (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ := by
    ext k; fin_cases k <;> simp [p₁, p₂]
    ring
  rw [heq]
  exact (convex_convexHull ℝ bochnerTubeSeed3)
    (subset_convexHull ℝ _ hp₁) (subset_convexHull ℝ _ hp₂)
    (by norm_num) (by norm_num) (by norm_num)

private lemma bochner_ray0ss_mem_convexHull {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ![0, s * Real.pi, s * Real.pi] ∈ convexHull ℝ bochnerTubeSeed3 := by
  let t : ℝ := (1 - s) / 2
  let a : ℝ := 2 * s * Real.pi / (1 + s)
  let δ : ℝ := (1 - s) * Real.pi / (2 * (1 + s))
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
  have htt : (1 - t) + t = 1 := by ring
  have h1s_pos : 0 < 1 + s := by linarith
  have ha_pos : 0 < a := div_pos (by positivity) h1s_pos
  have hδ_pos : 0 < δ := div_pos (mul_pos (by linarith) Real.pi_pos) (by positivity)
  have haδ_lt : a + δ < Real.pi := by
    calc a + δ = (3 * s + 1) * Real.pi / (2 * (1 + s)) := by
          dsimp [a, δ]
          field_simp [h1s_pos.ne']
          ring
      _ < Real.pi := (div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos])
  let p₁ : Fin 3 → ℝ := ![-δ, a, a]
  let p₂ : Fin 3 → ℝ := ![Real.pi / 2, 0, 0]
  have hp₁ : p₁ ∈ bochnerTubeSeed3 :=
    Set.mem_iUnion.mpr ⟨(0 : Fin 12), by
      change -δ < 0 ∧ 0 < a ∧ 0 < a ∧ a - -δ < Real.pi ∧ a - -δ < Real.pi
      exact ⟨by linarith, ha_pos, ha_pos, by linarith, by linarith⟩⟩
  have heq : ![0, s * Real.pi, s * Real.pi] = (1 - t) • p₁ + t • p₂ := by
    ext k
    fin_cases k
    · simp [p₁, p₂]; dsimp [t, δ]; field_simp [h1s_pos.ne']; ring
    · simp [p₁, p₂]; dsimp [t, a]; field_simp [h1s_pos.ne']; ring
    · simp [p₁, p₂]; dsimp [t, a]; field_simp [h1s_pos.ne']; ring
  rw [heq]
  exact (convex_convexHull ℝ bochnerTubeSeed3)
    (subset_convexHull ℝ _ hp₁) bochner_half_pi_e0_mem_convexHull ht1 ht0 htt

private lemma convexHull_sorted_pos_decomp {θ : Fin 3 → ℝ}
    (hθ : θ ∈ bochnerLogBase3) (h0 : 0 ≤ θ 0) (h01 : θ 0 ≤ θ 1) (h12 : θ 1 ≤ θ 2) :
    θ ∈ convexHull ℝ bochnerTubeSeed3 := by
  have hpi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  let x₀ : ℝ := θ 0 / Real.pi
  let x₁ : ℝ := θ 1 / Real.pi
  let x₂ : ℝ := θ 2 / Real.pi
  have hx0_nn : 0 ≤ x₀ := div_nonneg h0 hpi.le
  have hx01 : x₀ ≤ x₁ := div_le_div_of_nonneg_right h01 hpi.le
  have hx12 : x₁ ≤ x₂ := div_le_div_of_nonneg_right h12 hpi.le
  have hx2_lt1 : x₂ < 1 := (div_lt_one hpi).mpr (abs_lt.mp (hθ.1 2)).2
  have hsum_lt2 : x₀ + x₁ + x₂ < 2 := by
    have hsum := (abs_lt.mp hθ.2.2).2
    rw [← add_div, ← add_div, div_lt_iff₀ hpi]
    linarith
  let y₄ : ℝ := max 0 ((x₀ + x₁ - x₂) / 2)
  let y₃ : ℝ := x₀ - y₄
  let y₂ : ℝ := x₁ - y₄
  let y₁ : ℝ := x₂ - x₀ - x₁ + 2 * y₄
  let Y : ℝ := y₁ + y₂ + y₃ + y₄
  have hy4_nn : 0 ≤ y₄ := le_max_left _ _
  have hy3_nn : 0 ≤ y₃ := by
    dsimp [y₃, y₄]
    rcases le_or_gt (x₀ + x₁ - x₂) 0 with h | h
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have hy2_nn : 0 ≤ y₂ := by linarith
  have hy1_nn : 0 ≤ y₁ := by
    dsimp [y₁, y₄]
    rcases le_or_gt (x₀ + x₁ - x₂) 0 with h | h
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; linarith
  have hY_eq : Y = x₂ + y₄ := by dsimp [Y, y₁, y₂, y₃]; ring
  have hY_nn : 0 ≤ Y := by dsimp [Y]; linarith
  have hY_lt1 : Y < 1 := by
    rw [hY_eq]
    dsimp [y₄]
    rcases le_or_gt (x₀ + x₁ - x₂) 0 with h | h
    · rw [max_eq_left (by linarith), add_zero]; exact hx2_lt1
    · rw [max_eq_right (by linarith)]; linarith
  let s : ℝ := (1 + Y) / 2
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hY_lt_s : Y < s := by dsimp [s]; linarith
  let w₁ : ℝ := y₁ / s
  let w₂ : ℝ := y₂ / s
  let w₃ : ℝ := y₃ / s
  let w₄ : ℝ := y₄ / s
  let w₀ : ℝ := 1 - (w₁ + w₂ + w₃ + w₄)
  have hw1 : 0 ≤ w₁ := div_nonneg hy1_nn hs0.le
  have hw2 : 0 ≤ w₂ := div_nonneg hy2_nn hs0.le
  have hw3 : 0 ≤ w₃ := div_nonneg hy3_nn hs0.le
  have hw4 : 0 ≤ w₄ := div_nonneg hy4_nn hs0.le
  have hw_sum_lt : w₁ + w₂ + w₃ + w₄ < 1 := by
    dsimp [w₁, w₂, w₃, w₄]
    rw [← add_div, ← add_div, ← add_div, div_lt_one hs0]
    exact hY_lt_s
  have hw0 : 0 ≤ w₀ := by dsimp [w₀]; linarith
  let v₀ : Fin 3 → ℝ := 0
  let v₁ : Fin 3 → ℝ := ![0, 0, s * Real.pi]
  let v₂ : Fin 3 → ℝ := ![0, s * Real.pi, s * Real.pi]
  let v₃ : Fin 3 → ℝ := ![s * Real.pi, 0, s * Real.pi]
  let v₄ : Fin 3 → ℝ := ![s * Real.pi, s * Real.pi, 0]
  have hv₀ : v₀ ∈ convexHull ℝ bochnerTubeSeed3 := bochner_zero_mem_convexHull
  have hv₁ : v₁ ∈ convexHull ℝ bochnerTubeSeed3 := bochner_ray00s_mem_convexHull hs0 hs1
  have hv₂ : v₂ ∈ convexHull ℝ bochnerTubeSeed3 := bochner_ray0ss_mem_convexHull hs0 hs1
  have hv₃ : v₃ ∈ convexHull ℝ bochnerTubeSeed3 := by
    have h_eq : v₃ = fun k => v₂ (Equiv.swap 0 1 k) := by
      ext k; fin_cases k <;> rfl
    rw [h_eq]
    exact comp_perm_mem_convexHull_bochnerTubeSeed3 (Equiv.swap 0 1) hv₂
  have hv₄ : v₄ ∈ convexHull ℝ bochnerTubeSeed3 := by
    have h_eq : v₄ = fun k => v₂ (Equiv.swap 0 2 k) := by
      ext k; fin_cases k <;> rfl
    rw [h_eq]
    exact comp_perm_mem_convexHull_bochnerTubeSeed3 (Equiv.swap 0 2) hv₂
  have hθ_eq : θ = w₀ • v₀ + w₁ • v₁ + w₂ • v₂ + w₃ • v₃ + w₄ • v₄ := by
    ext k
    fin_cases k
    · simp [v₀, v₁, v₂, v₃, v₄]; dsimp [w₁, w₂, w₃, w₄, y₃, y₄, x₀]
      field_simp [hs0.ne', hpi_ne]
      ring
    · simp [v₀, v₁, v₂, v₃, v₄]; dsimp [w₁, w₂, w₃, w₄, y₂, y₄, x₁]
      field_simp [hs0.ne', hpi_ne]
      ring
    · simp [v₀, v₁, v₂, v₃, v₄]; dsimp [w₁, w₂, w₃, w₄, y₁, y₂, y₃, y₄, x₀, x₁, x₂]
      field_simp [hs0.ne', hpi_ne]
      ring
  have hC := convex_convexHull ℝ bochnerTubeSeed3
  let q₀ := v₀
  have hq0 : q₀ ∈ convexHull ℝ bochnerTubeSeed3 := hv₀
  have hcomb : ∀ (a₁ a₂ a₃ a₄ a₀ : ℝ), 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ →
      a₀ + a₁ + a₂ + a₃ + a₄ = 1 →
      a₀ • v₀ + a₁ • v₁ + a₂ • v₂ + a₃ • v₃ + a₄ • v₄ ∈ convexHull ℝ bochnerTubeSeed3 := by
    intro a₁ a₂ a₃ a₄ a₀ ha0 ha1 ha2 ha3 ha4 ha_sum
    have hS4 : a₀ + a₁ + a₂ + a₃ + a₄ = 1 := ha_sum
    have step1 : (a₀ + a₁ + a₂ + a₃ + a₄) = 1 := ha_sum
    by_cases h14 : a₁ + a₂ + a₃ + a₄ = 0
    · have ha1_0 : a₁ = 0 := by linarith
      have ha2_0 : a₂ = 0 := by linarith
      have ha3_0 : a₃ = 0 := by linarith
      have ha4_0 : a₄ = 0 := by linarith
      have ha0_1 : a₀ = 1 := by linarith
      rw [ha1_0, ha2_0, ha3_0, ha4_0, ha0_1, one_smul, zero_smul, zero_smul, zero_smul,
        zero_smul, add_zero, add_zero, add_zero, add_zero]
      exact hv₀
    · have h14_pos : 0 < a₁ + a₂ + a₃ + a₄ :=
        lt_of_le_of_ne (by linarith) (Ne.symm h14)
      have step4 : ∀ (c₁ c₂ c₃ c₄ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → 0 ≤ c₄ →
          c₁ + c₂ + c₃ + c₄ = 1 →
          c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • v₄ ∈ convexHull ℝ bochnerTubeSeed3 := by
        intro c₁ c₂ c₃ c₄ hc1 hc2 hc3 hc4 hc_sum
        by_cases h234 : c₂ + c₃ + c₄ = 0
        · have hc2_0 : c₂ = 0 := by linarith
          have hc3_0 : c₃ = 0 := by linarith
          have hc4_0 : c₄ = 0 := by linarith
          have hc1_1 : c₁ = 1 := by linarith
          rw [hc2_0, hc3_0, hc4_0, hc1_1, one_smul, zero_smul, zero_smul, zero_smul, add_zero,
            add_zero, add_zero]
          exact hv₁
        · have h234_pos : 0 < c₂ + c₃ + c₄ :=
            lt_of_le_of_ne (by linarith) (Ne.symm h234)
          by_cases h34 : c₃ + c₄ = 0
          · have hc3_0 : c₃ = 0 := by linarith
            have hc4_0 : c₄ = 0 := by linarith
            rw [hc3_0, hc4_0, zero_smul, zero_smul, add_zero, add_zero]
            exact hC hv₁ hv₂ hc1 hc2 (by linarith)
          · have h34_pos : 0 < c₃ + c₄ := lt_of_le_of_ne (by linarith) (Ne.symm h34)
            let p34 := (c₃ / (c₃ + c₄)) • v₃ + (c₄ / (c₃ + c₄)) • v₄
            have hp34 : p34 ∈ convexHull ℝ bochnerTubeSeed3 :=
              hC hv₃ hv₄ (div_nonneg hc3 h34_pos.le) (div_nonneg hc4 h34_pos.le)
                (by rw [← add_div, div_self h34_pos.ne'])
            let p234 := (c₂ / (c₂ + c₃ + c₄)) • v₂ + ((c₃ + c₄) / (c₂ + c₃ + c₄)) • p34
            have hp234 : p234 ∈ convexHull ℝ bochnerTubeSeed3 :=
              hC hv₂ hp34 (div_nonneg hc2 h234_pos.le) (div_nonneg h34_pos.le h234_pos.le)
                (by rw [← add_div, ← add_assoc, div_self h234_pos.ne'])
            have hfull :
                c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • v₄ = c₁ • v₁ + (c₂ + c₃ + c₄) • p234 := by
              dsimp [p234, p34]
              rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
              have h1' : (c₂ + c₃ + c₄) * (c₂ / (c₂ + c₃ + c₄)) = c₂ :=
                mul_div_cancel₀ _ h234_pos.ne'
              have h2' : (c₂ + c₃ + c₄) * ((c₃ + c₄) / (c₂ + c₃ + c₄)) = c₃ + c₄ :=
                mul_div_cancel₀ _ h234_pos.ne'
              have h3' : (c₃ + c₄) * (c₃ / (c₃ + c₄)) = c₃ := mul_div_cancel₀ _ h34_pos.ne'
              have h4' : (c₃ + c₄) * (c₄ / (c₃ + c₄)) = c₄ := mul_div_cancel₀ _ h34_pos.ne'
              rw [h1', h2', h3', smul_smul, h4']
              abel
            rw [hfull]
            exact hC hv₁ hp234 hc1 h234_pos.le (by linarith)
      let c₁ := a₁ / (a₁ + a₂ + a₃ + a₄)
      let c₂ := a₂ / (a₁ + a₂ + a₃ + a₄)
      let c₃ := a₃ / (a₁ + a₂ + a₃ + a₄)
      let c₄ := a₄ / (a₁ + a₂ + a₃ + a₄)
      have hp1234 := step4 c₁ c₂ c₃ c₄
        (div_nonneg ha1 h14_pos.le) (div_nonneg ha2 h14_pos.le)
        (div_nonneg ha3 h14_pos.le) (div_nonneg ha4 h14_pos.le)
        (by dsimp [c₁, c₂, c₃, c₄]; rw [← add_div, ← add_div, ← add_div, div_self h14_pos.ne'])
      have hfull : a₀ • v₀ + a₁ • v₁ + a₂ • v₂ + a₃ • v₃ + a₄ • v₄ =
          a₀ • v₀ + (a₁ + a₂ + a₃ + a₄) • (c₁ • v₁ + c₂ • v₂ + c₃ • v₃ + c₄ • v₄) := by
        dsimp [c₁, c₂, c₃, c₄]
        rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ h14_pos.ne', mul_div_cancel₀ _ h14_pos.ne',
          mul_div_cancel₀ _ h14_pos.ne', mul_div_cancel₀ _ h14_pos.ne']
        abel
      rw [hfull]
      exact hC hv₀ hp1234 ha0 h14_pos.le (by linarith)
  rw [hθ_eq]
  exact hcomb w₁ w₂ w₃ w₄ w₀ hw0 hw1 hw2 hw3 hw4 (by dsimp [w₀]; ring)

private lemma convexHull_sorted_half_mem {θ : Fin 3 → ℝ}
    (hθ : θ ∈ bochnerLogBase3) (h01 : θ 0 ≤ θ 1) (h12 : θ 1 ≤ θ 2) (h02 : 0 ≤ θ 0 + θ 2) :
    θ ∈ convexHull ℝ bochnerTubeSeed3 := by
  by_cases h0_nn : 0 ≤ θ 0
  · exact convexHull_sorted_pos_decomp hθ h0_nn h01 h12
  · push Not at h0_nn
    have h2_pos : 0 < θ 2 := by linarith
    have h20_lt : θ 2 - θ 0 < Real.pi := (abs_lt.mp (hθ.2.1 2 0)).2
    by_cases h1_pos : 0 < θ 1
    · have h10_lt : θ 1 - θ 0 < Real.pi := by linarith
      exact subset_convexHull ℝ bochnerTubeSeed3
        (Set.mem_iUnion.mpr ⟨(0 : Fin 12), ⟨h0_nn, h1_pos, h2_pos, h10_lt, h20_lt⟩⟩)
    · push Not at h1_pos
      rcases lt_or_eq_of_le h01 with h01_lt | h01_eq
      · exact subset_convexHull ℝ bochnerTubeSeed3
          (Set.mem_iUnion.mpr ⟨(11 : Fin 12), ⟨h0_nn, h2_pos, h20_lt, h01_lt,
            h1_pos.trans_lt h2_pos⟩⟩)
      · let δ : ℝ := min ((Real.pi - (θ 2 - θ 0)) / 2) ((-θ 0) / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ1 : θ 2 - (θ 0 - δ) < Real.pi := by
          have : δ ≤ (Real.pi - (θ 2 - θ 0)) / 2 := min_le_left _ _
          linarith
        have hδ2 : θ 0 + δ < 0 := by
          have : δ ≤ (-θ 0) / 2 := min_le_right _ _
          linarith
        let p₁ : Fin 3 → ℝ := ![θ 0 - δ, θ 0 + δ, θ 2]
        let p₂ : Fin 3 → ℝ := ![θ 0 + δ, θ 0 - δ, θ 2]
        have hp₁ : p₁ ∈ bochnerTubeSeed3 :=
          Set.mem_iUnion.mpr ⟨(11 : Fin 12), by
            change θ 0 - δ < 0 ∧ 0 < θ 2 ∧ θ 2 - (θ 0 - δ) < Real.pi ∧
              θ 0 - δ < θ 0 + δ ∧ θ 0 + δ < θ 2
            exact ⟨by linarith, h2_pos, hδ1, by linarith, by linarith⟩⟩
        have hp₂ : p₂ ∈ bochnerTubeSeed3 :=
          Set.mem_iUnion.mpr ⟨(9 : Fin 12), by
            change θ 0 - δ < 0 ∧ 0 < θ 2 ∧ θ 2 - (θ 0 - δ) < Real.pi ∧
              θ 0 - δ < θ 0 + δ ∧ θ 0 + δ < θ 2
            exact ⟨by linarith, h2_pos, hδ1, by linarith, by linarith⟩⟩
        have heq : θ = (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ := by
          ext k; fin_cases k <;> simp [p₁, p₂, h01_eq] <;> ring
        rw [heq]
        exact (convex_convexHull ℝ bochnerTubeSeed3)
          (subset_convexHull ℝ _ hp₁) (subset_convexHull ℝ _ hp₂)
          (by norm_num) (by norm_num) (by norm_num)

lemma convexHull_bochnerTubeSeed3_eq :
    convexHull ℝ bochnerTubeSeed3 = bochnerLogBase3 := by
  apply Set.Subset.antisymm
  · exact convexHull_min (fun _ hθ => by
      rcases Set.mem_iUnion.mp (by simpa [bochnerTubeSeed3] using hθ) with ⟨i, hi⟩
      exact bochnerSeedChain3_subset_bochnerLogBase3 i hi) convex_bochnerLogBase3
  · intro θ hθ
    have h_sorted : ∀ (σ : Equiv.Perm (Fin 3)),
        θ (σ 0) ≤ θ (σ 1) → θ (σ 1) ≤ θ (σ 2) → θ ∈ convexHull ℝ bochnerTubeSeed3 := by
      intro σ h01 h12
      let θ' : Fin 3 → ℝ := fun k => θ (σ k)
      have hθ' : θ' ∈ bochnerLogBase3 := by
        refine ⟨fun k => hθ.1 (σ k), fun i j => hθ.2.1 (σ i) (σ j), ?_⟩
        have h_sum_eq : θ' 0 + θ' 1 + θ' 2 = θ 0 + θ 1 + θ 2 := by
          have hfin : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := fun y => by fin_cases y <;> simp
          have h01' : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
          have h02' : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
          have h12' : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
          dsimp [θ']
          rcases hfin (σ 0) with a | a | a <;> rcases hfin (σ 1) with b | b | b <;>
            rcases hfin (σ 2) with c | c | c <;>
            first | exact False.elim (h01' (a.trans b.symm)) |
              exact False.elim (h02' (a.trans c.symm)) |
              exact False.elim (h12' (b.trans c.symm)) |
              (rw [a, b, c]; done) | (rw [a, b, c]; ring)
        rw [h_sum_eq]
        exact hθ.2.2
      have h_mem' : θ' ∈ convexHull ℝ bochnerTubeSeed3 := by
        rcases le_or_gt 0 (θ' 0 + θ' 2) with hpos | hneg
        · exact convexHull_sorted_half_mem hθ' h01 h12 hpos
        · have h_neg_base : (-θ') ∈ bochnerLogBase3 := by
            refine ⟨fun k => by simpa using hθ'.1 k, fun i j => by
              have h1 := hθ'.2.1 j i
              simpa [sub_eq_add_neg, add_comm] using h1, ?_⟩
            have hsum_neg : (-θ') 0 + (-θ') 1 + (-θ') 2 = -(θ' 0 + θ' 1 + θ' 2) := by
              simp only [Pi.neg_apply]; ring
            rw [hsum_neg, abs_neg]
            exact hθ'.2.2
          let θ'' : Fin 3 → ℝ := fun k => (-θ') (Equiv.swap 0 2 k)
          have hsw0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
          have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          have hsw2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
          have h_neg_sort : θ'' 0 ≤ θ'' 1 ∧ θ'' 1 ≤ θ'' 2 := by
            dsimp [θ'']
            simp only [hsw0, hsw1, hsw2]
            exact ⟨by linarith, by linarith⟩
          have hθ'' : θ'' ∈ bochnerLogBase3 := by
            refine ⟨fun k => h_neg_base.1 _, fun i j => h_neg_base.2.1 _ _, ?_⟩
            have h_eq : θ'' 0 + θ'' 1 + θ'' 2 = (-θ') 0 + (-θ') 1 + (-θ') 2 := by
              dsimp [θ'']
              simp only [hsw0, hsw1, hsw2]
              ring
            rw [h_eq]; exact h_neg_base.2.2
          have h_pos'' : 0 ≤ θ'' 0 + θ'' 2 := by
            dsimp [θ'']
            simp only [hsw0, hsw2]
            linarith
          have hm := convexHull_sorted_half_mem hθ'' h_neg_sort.1 h_neg_sort.2 h_pos''
          have h_sw := comp_perm_mem_convexHull_bochnerTubeSeed3 (Equiv.swap 0 2) hm
          have h_id : (fun k => θ'' (Equiv.swap 0 2 k)) = -θ' := by
            ext k; fin_cases k <;> rfl
          rw [h_id] at h_sw
          have h_back := neg_mem_convexHull_bochnerTubeSeed3 h_sw
          rwa [neg_neg] at h_back
      have h_un := comp_perm_mem_convexHull_bochnerTubeSeed3 σ⁻¹ h_mem'
      have h_id : (fun k => θ' (σ⁻¹ k)) = θ := by
        ext k; dsimp [θ']; simp
      rwa [h_id] at h_un
    rcases le_total (θ 0) (θ 1) with h01 | h10
    · rcases le_total (θ 1) (θ 2) with h12 | h21
      · exact h_sorted 1 h01 h12
      · rcases le_total (θ 0) (θ 2) with h02 | h20
        · exact h_sorted (Equiv.swap 1 2) h02 h21
        · let πa : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
          have hp0 : πa 0 = 2 := by decide
          have hp1 : πa 1 = 0 := by decide
          have hp2 : πa 2 = 1 := by decide
          exact h_sorted πa (by rw [hp0, hp1]; exact h20) (by rw [hp1, hp2]; exact h01)
    · rcases le_total (θ 0) (θ 2) with h02 | h20
      · exact h_sorted (Equiv.swap 0 1) h10 h02
      · rcases le_total (θ 1) (θ 2) with h12 | h21
        · let πb : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
          have hp0 : πb 0 = 1 := by decide
          have hp1 : πb 1 = 2 := by decide
          have hp2 : πb 2 = 0 := by decide
          exact h_sorted πb (by rw [hp0, hp1]; exact h12) (by rw [hp1, hp2]; exact h20)
        · exact h_sorted (Equiv.swap 0 2) h21 h10

def bochnerInvDomain3 : Set (Fin 3 → ℂ) :=
  { W ∈ invariantCutDomain3 | (fun k => cutArg (W k)) ∈ bochnerLogBase3 }

def globalInvExtDomain3 : Set (Fin 3 → ℂ) :=
  invariantPermutedTube3 ∪ bochnerInvDomain3

lemma bochnerInvDomain3_eq_image_invExpMap3 :
    bochnerInvDomain3 = invExpMap3 '' TubeDomain bochnerLogBase3 := by
  ext W
  constructor
  · rintro ⟨hW_cut, hW_log⟩
    refine ⟨invLogMap3 W, ?_, invExpMap3_invLogMap3 hW_cut⟩
    change (fun k => (Complex.log (-W k)).im) ∈ bochnerLogBase3
    have h_im : (fun k => (Complex.log (-W k)).im) = fun k => cutArg (W k) := by
      ext k
      exact Complex.log_im (-W k)
    rw [h_im]
    exact hW_log
  · rintro ⟨Z, hZ, rfl⟩
    have hZ_strip : Z ∈ TubeDomain logStripBase3 := fun k => hZ.1 k
    refine ⟨invExpMap3_mem_invariantCutDomain3 hZ_strip, ?_⟩
    have h_eq : (fun k => cutArg (invExpMap3 Z k)) = fun k => (Z k).im := by
      ext k; exact cutArg_invExpMap3 hZ_strip k
    rw [h_eq]
    exact hZ

theorem isOpen_bochnerInvDomain3 : IsOpen bochnerInvDomain3 := by
  rw [Metric.isOpen_iff]
  rintro W ⟨hW_cut, hW_log⟩
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.isOpen_iff.mp isOpen_invariantCutDomain3 W hW_cut
  obtain ⟨η, hη, hη_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_bochnerLogBase3 (fun k => cutArg (W k)) hW_log
  have h_ca : ∀ k : Fin 3, ∃ δk > 0, ∀ w ∈ Metric.ball (W k) δk, |cutArg w - cutArg (W k)| < η :=
    fun k => Metric.continuousAt_iff.mp (continuousAt_cutArg (hW_cut k)) η hη
  let δ0 := Classical.choose (h_ca 0)
  let δ1 := Classical.choose (h_ca 1)
  let δ2 := Classical.choose (h_ca 2)
  have hδ0 : 0 < δ0 := (Classical.choose_spec (h_ca 0)).1
  have hδ1 : 0 < δ1 := (Classical.choose_spec (h_ca 1)).1
  have hδ2 : 0 < δ2 := (Classical.choose_spec (h_ca 2)).1
  let δ := min δ₀ (min δ0 (min δ1 δ2))
  refine ⟨δ, lt_min hδ₀ (lt_min hδ0 (lt_min hδ1 hδ2)), fun W' hW' => ?_⟩
  have hW'_lt : ‖W' - W‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hW'
  have hW'_cut : W' ∈ invariantCutDomain3 :=
    hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hW')
  refine ⟨hW'_cut, hη_sub ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hη]
  intro k
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases k
  · exact (Classical.choose_spec (h_ca 0)).2 (W' 0)
      (by rw [Metric.mem_ball, Complex.dist_eq]
          exact (norm_le_pi_norm (W' - W) 0).trans_lt
            (hW'_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  · exact (Classical.choose_spec (h_ca 1)).2 (W' 1)
      (by rw [Metric.mem_ball, Complex.dist_eq]
          exact (norm_le_pi_norm (W' - W) 1).trans_lt
            (hW'_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_left _ _)))))
  · exact (Classical.choose_spec (h_ca 2)).2 (W' 2)
      (by rw [Metric.mem_ball, Complex.dist_eq]
          exact (norm_le_pi_norm (W' - W) 2).trans_lt
            (hW'_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_right _ _)))))

theorem isConnected_bochnerInvDomain3 : IsConnected bochnerInvDomain3 := by
  rw [bochnerInvDomain3_eq_image_invExpMap3]
  have h0_mem : (0 : Fin 3 → ℝ) ∈ bochnerLogBase3 := by
    refine ⟨fun _ => by simpa using Real.pi_pos, fun _ _ => by simpa using Real.pi_pos,
      by simpa using Real.pi_pos⟩
  have hT_conn : IsConnected (TubeDomain bochnerLogBase3) :=
    ⟨⟨0, h0_mem⟩, (convex_TubeDomain convex_bochnerLogBase3).isPreconnected⟩
  exact hT_conn.image invExpMap3 continuous_invExpMap3.continuousOn

lemma basePointInv3_mem_bochnerInvDomain3 : basePointInv3 ∈ bochnerInvDomain3 := by
  refine ⟨fun k ⟨_, hre⟩ => by fin_cases k <;> simp [basePointInv3] at hre <;> linarith, ?_⟩
  have h_eq : (fun k => cutArg (basePointInv3 k)) = 0 := by
    ext k
    fin_cases k <;> simp [cutArg, basePointInv3]
  rw [h_eq]
  exact ⟨fun _ => by simpa using Real.pi_pos, fun _ _ => by simpa using Real.pi_pos,
    by simpa using Real.pi_pos⟩

theorem isOpen_globalInvExtDomain3 : IsOpen globalInvExtDomain3 :=
  isOpen_invariantPermutedTube3.union isOpen_bochnerInvDomain3

theorem isConnected_globalInvExtDomain3 : IsConnected globalInvExtDomain3 := by
  have h_base_perm : basePointInv3 ∈ invariantPermutedTube3 :=
    jostNegOctant3_subset_invariantPermutedTube3 basePointInv3_mem_jostNegOctant3
  exact ⟨⟨basePointInv3, Or.inl h_base_perm⟩,
    isConnected_invariantPermutedTube3.isPreconnected.union'
      ⟨basePointInv3, h_base_perm, basePointInv3_mem_bochnerInvDomain3⟩
      isConnected_bochnerInvDomain3.isPreconnected⟩

theorem globalInvExtDomain3_subset_invariantCutDomain3 :
    globalInvExtDomain3 ⊆ invariantCutDomain3 := by
  rintro W (hW | hW)
  · exact invariantPermutedTube3_subset_invariantCutDomain3 hW
  · exact hW.1

lemma bochnerInvDomain3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ bochnerInvDomain3) : permInv3 π W ∈ bochnerInvDomain3 := by
  have hcut : permInv3 π W ∈ invariantCutDomain3 := fun k => hW.1 _
  refine ⟨hcut, fun k => ?_, fun i j => ?_, ?_⟩
  · exact hW.2.1 _
  · exact hW.2.2.1 _ _
  · have h_sum : cutArg (permInv3 π W 0) + cutArg (permInv3 π W 1) + cutArg (permInv3 π W 2) =
        cutArg (W 0) + cutArg (W 1) + cutArg (W 2) := by
      have h20 : π 2 + 1 ≠ π 0 + 1 :=
        fun h => absurd (π.injective (add_right_cancel h)) (by decide)
      have h21 : π 2 + 1 ≠ π 1 + 1 :=
        fun h => absurd (π.injective (add_right_cancel h)) (by decide)
      have h01 : π 0 + 1 ≠ π 1 + 1 :=
        fun h => absurd (π.injective (add_right_cancel h)) (by decide)
      have hfin : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := fun y => by fin_cases y <;> simp
      dsimp [permInv3]
      rcases hfin (π 2 + 1) with a | a | a <;>
        rcases hfin (π 0 + 1) with b | b | b <;>
        rcases hfin (π 1 + 1) with c | c | c <;>
        first | exact False.elim (h20 (a.trans b.symm)) |
          exact False.elim (h21 (a.trans c.symm)) |
          exact False.elim (h01 (b.trans c.symm)) |
          (rw [a, b, c]; done) | (rw [a, b, c]; ring)
    rw [h_sum]
    exact hW.2.2.2

lemma bochnerInvDomain3_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ}
    (hW : W ∈ bochnerInvDomain3) : ((c : ℂ) • W) ∈ bochnerInvDomain3 := by
  refine ⟨fun k => (notMem_nonnegRealRay_real_mul hc).mpr (hW.1 k), ?_⟩
  have h_eq : (fun k => cutArg (((c : ℂ) • W) k)) = fun k => cutArg (W k) := by
    ext k; exact cutArg_real_mul hc (W k)
  rw [h_eq]
  exact hW.2

lemma bochnerInvDomain3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ bochnerInvDomain3) :
    conjInv3 W ∈ bochnerInvDomain3 := by
  refine ⟨fun k => notMem_nonnegRealRay_conj.mpr (hW.1 k), fun k => ?_, fun i j => ?_, ?_⟩
  · simp [conjInv3, cutArg_conj (hW.1 k), hW.2.1 k]
  · simp only [conjInv3, cutArg_conj (hW.1 _)]
    have h1 := hW.2.2.1 j i
    simpa [sub_eq_add_neg, add_comm] using h1
  · simp only [conjInv3, cutArg_conj (hW.1 _)]
    have h_id : -(cutArg (W 0)) + -(cutArg (W 1)) + -(cutArg (W 2)) =
        -(cutArg (W 0) + cutArg (W 1) + cutArg (W 2)) := by ring
    rw [h_id, abs_neg]
    exact hW.2.2.2

theorem globalInvExtDomain3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ globalInvExtDomain3) : permInv3 π W ∈ globalInvExtDomain3 := by
  rcases hW with h1 | h2
  · exact Or.inl (invariantPermutedTube3_perm_invariant π h1)
  · exact Or.inr (bochnerInvDomain3_perm_invariant π h2)

theorem globalInvExtDomain3_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ}
    (hW : W ∈ globalInvExtDomain3) : ((c : ℂ) • W) ∈ globalInvExtDomain3 := by
  rcases hW with h1 | h2
  · exact Or.inl (invariantPermutedTube3_scale_invariant hc h1)
  · exact Or.inr (bochnerInvDomain3_scale_invariant hc h2)

theorem globalInvExtDomain3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ globalInvExtDomain3) :
    conjInv3 W ∈ globalInvExtDomain3 := by
  rcases hW with h1 | h2
  · exact Or.inl (invariantPermutedTube3_conj_invariant h1)
  · exact Or.inr (bochnerInvDomain3_conj_invariant h2)

private noncomputable def sincFun (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

private lemma sincFun_zero : sincFun 0 = 1 := ite_eq_left rfl

private lemma sincFun_neg (x : ℝ) : sincFun (-x) = sincFun x := by
  by_cases hx : x = 0
  · subst hx; simp [sincFun]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    dsimp [sincFun]
    rw [ite_eq_right hnx, ite_eq_right hx, Real.sin_neg, neg_div_neg_eq]

private lemma mul_sincFun (x : ℝ) : x * sincFun x = Real.sin x := by
  dsimp [sincFun]
  split_ifs with hx
  · simp [hx]
  · exact mul_div_cancel₀ _ hx

private lemma sincFun_pos_of_abs_lt_pi {x : ℝ} (hx : |x| < Real.pi) : 0 < sincFun x := by
  dsimp [sincFun]
  split_ifs with h0
  · exact zero_lt_one
  · rcases lt_or_gt_of_ne h0 with hn | hp
    · have hpos : 0 < -x := neg_pos.mpr hn
      have hlt : -x < Real.pi := (abs_lt.mp hx).1 |> fun h => by linarith
      have hsin : 0 < Real.sin (-x) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      rw [Real.sin_neg] at hsin
      exact div_pos_of_neg_of_neg (by linarith) hn
    · exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (abs_lt.mp hx).2) hp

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
      simpa [sincFun_zero, Real.dist_eq] using hε
    · have h_mem : x ∈ ({0} : Set ℝ)ᶜ := hx'
      have h_dist := hδ_sub h_mem hx
      have h_eq : sincFun x = x⁻¹ • (Real.sin (0 + x) - Real.sin 0) := by
        dsimp [sincFun]
        rw [ite_eq_right hx', zero_add, Real.sin_zero, sub_zero]
        ring
      rw [sincFun_zero, h_eq]
      exact h_dist
  · have h_ev : sincFun =ᶠ[𝓝 x₀] fun x => Real.sin x / x :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) fun x hx =>
        by dsimp [sincFun]; exact ite_eq_right hx
    have h_ca : ContinuousAt (fun x : ℝ => Real.sin x / x) x₀ :=
      Real.continuous_sin.continuousAt.div continuousAt_id hx0
    exact h_ca.congr h_ev.symm

private lemma p44_halfPlane_homotopy {ζ ξ : ℂ} (hζ : 0 < -ζ.im) (hξ : 0 < -ξ.im) :
    ∃ (ζLam ξLam : ℝ → ℂ) (a b g : ℝ) (rLam sLam tLam : ℝ → ℝ),
      Continuous ζLam ∧ Continuous ξLam ∧
      ζLam 1 = ζ ∧ ξLam 1 = ξ ∧
      (ζLam 0).re = 0 ∧ (ξLam 0).re = 0 ∧
      a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      g ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        0 < rLam u ∧ 0 < sLam u ∧ 0 < tLam u ∧
        0 < -(ζLam u).im ∧ 0 < -(ξLam u).im ∧
        ζLam u = -Complex.I * ((rLam u : ℝ) : ℂ) * Complex.exp (((u * a : ℝ) : ℂ) * Complex.I) ∧
        ξLam u = -Complex.I * ((sLam u : ℝ) : ℂ) * Complex.exp (((u * b : ℝ) : ℂ) * Complex.I) ∧
        ζLam u + ξLam u = -Complex.I * ((tLam u : ℝ) : ℂ) *
          Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) := by
  let w₁ : ℂ := Complex.I * ζ
  let w₂ : ℂ := Complex.I * ξ
  let w₃ : ℂ := Complex.I * (ζ + ξ)
  have hw1_re : 0 < w₁.re := by simp [w₁, hζ]
  have hw2_re : 0 < w₂.re := by simp [w₂, hξ]
  have hw3_re : 0 < w₃.re := by simp [w₃]; linarith
  let r : ℝ := ‖w₁‖
  let s : ℝ := ‖w₂‖
  let t : ℝ := ‖w₃‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_re] at hw1_re; linarith)
  have hs_pos : 0 < s := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_re] at hw2_re; linarith)
  have ht_pos : 0 < t := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_re] at hw3_re; linarith)
  let a : ℝ := w₁.arg
  let b : ℝ := w₂.arg
  let g : ℝ := w₃.arg
  have ha : a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw1_re))
  have hb : b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw2_re))
  have hg : g ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw3_re))
  have hw1_pol : w₁ = (r : ℂ) * Complex.exp ((a : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w₁).symm
  have hw2_pol : w₂ = (s : ℂ) * Complex.exp ((b : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w₂).symm
  have hw3_pol : w₃ = (t : ℂ) * Complex.exp ((g : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w₃).symm
  have hbg_pos : 0 < sincFun (b - g) := sincFun_pos_of_abs_lt_pi (abs_lt.mpr
    ⟨by linarith [hb.1, hg.2], by linarith [hb.2, hg.1]⟩)
  have hga_pos : 0 < sincFun (g - a) := sincFun_pos_of_abs_lt_pi (abs_lt.mpr
    ⟨by linarith [hg.1, ha.2], by linarith [hg.2, ha.1]⟩)
  have h_sin_bal : r * Real.sin (a - g) + s * Real.sin (b - g) = 0 := by
    let eg : ℂ := Complex.exp (((-g : ℝ) : ℂ) * Complex.I)
    have h_eq : (w₁ + w₂) * eg = (t : ℂ) := by
      have h12 : w₁ + w₂ = w₃ := by dsimp [w₁, w₂, w₃]; ring
      rw [h12, hw3_pol]
      have heg : Complex.exp ((g : ℂ) * Complex.I) * eg = 1 := by
        dsimp [eg]; rw [← Complex.exp_add]
        have : (g : ℂ) * Complex.I + ((-g : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      rw [mul_assoc, heg, mul_one]
    have hi := congrArg Complex.im h_eq
    have he1 : w₁ * eg = (r : ℂ) * Complex.exp (((a - g : ℝ) : ℂ) * Complex.I) := by
      rw [hw1_pol, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have he2 : w₂ * eg = (s : ℂ) * Complex.exp (((b - g : ℝ) : ℂ) * Complex.I) := by
      rw [hw2_pol, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [add_mul, he1, he2, Complex.add_im] at hi
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at hi
    exact hi
  let rLam : ℝ → ℝ := fun u => r * sincFun (u * (b - g)) / sincFun (b - g)
  let sLam : ℝ → ℝ := fun u => s * sincFun (u * (g - a)) / sincFun (g - a)
  let ζLam : ℝ → ℂ := fun u =>
    -Complex.I * ((rLam u : ℝ) : ℂ) * Complex.exp (((u * a : ℝ) : ℂ) * Complex.I)
  let ξLam : ℝ → ℂ := fun u =>
    -Complex.I * ((sLam u : ℝ) : ℂ) * Complex.exp (((u * b : ℝ) : ℂ) * Complex.I)
  let tLam : ℝ → ℝ := fun u =>
    ((((rLam u : ℝ) : ℂ) * Complex.exp (((u * a : ℝ) : ℂ) * Complex.I) +
      ((sLam u : ℝ) : ℂ) * Complex.exp (((u * b : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((-(u * g) : ℝ) : ℂ) * Complex.I)).re
  refine ⟨ζLam, ξLam, a, b, g, rLam, sLam, tLam, ?_, ?_, ?_, ?_, ?_, ?_, ha, hb, hg, fun u hu => ?_⟩
  · have hr_cont : Continuous rLam :=
      (continuous_const.mul
        (continuous_sincFun.comp (continuous_id.mul continuous_const))).div_const _
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hr_cont)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)).mul continuous_const))
  · have hs_cont : Continuous sLam :=
      (continuous_const.mul
        (continuous_sincFun.comp (continuous_id.mul continuous_const))).div_const _
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hs_cont)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)).mul continuous_const))
  · dsimp [ζLam, rLam]
    rw [one_mul, one_mul, mul_div_cancel_right₀ _ hbg_pos.ne', mul_assoc, ← hw1_pol]
    dsimp [w₁]
    calc -Complex.I * (Complex.I * ζ) = (-Complex.I ^ 2) * ζ := by ring
      _ = ζ := by rw [Complex.I_sq]; ring
  · dsimp [ξLam, sLam]
    rw [one_mul, one_mul, mul_div_cancel_right₀ _ hga_pos.ne', mul_assoc, ← hw2_pol]
    dsimp [w₂]
    calc -Complex.I * (Complex.I * ξ) = (-Complex.I ^ 2) * ξ := by ring
      _ = ξ := by rw [Complex.I_sq]; ring
  · simp [ζLam]
  · simp [ξLam]
  · have hlam_bg : |u * (b - g)| < Real.pi := by
      rw [abs_mul, abs_of_nonneg hu.1]
      have h1 : |b - g| < Real.pi := abs_lt.mpr ⟨by linarith [hb.1, hg.2], by linarith [hb.2, hg.1]⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt h1
    have hlam_ga : |u * (g - a)| < Real.pi := by
      rw [abs_mul, abs_of_nonneg hu.1]
      have h1 : |g - a| < Real.pi := abs_lt.mpr ⟨by linarith [hg.1, ha.2], by linarith [hg.2, ha.1]⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt h1
    have hrL : 0 < rLam u :=
      div_pos (mul_pos hr_pos (sincFun_pos_of_abs_lt_pi hlam_bg)) hbg_pos
    have hsL : 0 < sLam u :=
      div_pos (mul_pos hs_pos (sincFun_pos_of_abs_lt_pi hlam_ga)) hga_pos
    have h_la : u * a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp (by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt (abs_lt.mpr ha))
    have h_lb : u * b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp (by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt (abs_lt.mpr hb))
    have h_lg : u * g ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp (by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt (abs_lt.mpr hg))
    have hcos_a : 0 < Real.cos (u * a) := Real.cos_pos_of_mem_Ioo h_la
    have hcos_b : 0 < Real.cos (u * b) := Real.cos_pos_of_mem_Ioo h_lb
    have hcos_g : 0 < Real.cos (u * g) := Real.cos_pos_of_mem_Ioo h_lg
    have hζ_im : 0 < -(ζLam u).im := by
      have him : -(ζLam u).im = rLam u * Real.cos (u * a) := by
        dsimp [ζLam]
        rw [Complex.exp_ofReal_mul_I]
        simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
          zero_mul, sub_zero, mul_zero, one_mul, add_zero]
        ring
      rw [him]
      exact mul_pos hrL hcos_a
    have hξ_im : 0 < -(ξLam u).im := by
      have him : -(ξLam u).im = sLam u * Real.cos (u * b) := by
        dsimp [ξLam]
        rw [Complex.exp_ofReal_mul_I]
        simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
          zero_mul, sub_zero, mul_zero, one_mul, add_zero]
        ring
      rw [him]
      exact mul_pos hsL hcos_b
    let uL : ℂ := ((rLam u : ℝ) : ℂ) * Complex.exp (((u * a : ℝ) : ℂ) * Complex.I) +
      ((sLam u : ℝ) : ℂ) * Complex.exp (((u * b : ℝ) : ℂ) * Complex.I)
    let egL : ℂ := Complex.exp (((-(u * g) : ℝ) : ℂ) * Complex.I)
    have huL_im : (uL * egL).im = 0 := by
      have he1 : ((rLam u : ℝ) : ℂ) * Complex.exp (((u * a : ℝ) : ℂ) * Complex.I) * egL =
          ((rLam u : ℝ) : ℂ) * Complex.exp (((u * (a - g) : ℝ) : ℂ) * Complex.I) := by
        dsimp [egL]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have he2 : ((sLam u : ℝ) : ℂ) * Complex.exp (((u * b : ℝ) : ℂ) * Complex.I) * egL =
          ((sLam u : ℝ) : ℂ) * Complex.exp (((u * (b - g) : ℝ) : ℂ) * Complex.I) := by
        dsimp [egL]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have him : (uL * egL).im =
          rLam u * Real.sin (u * (a - g)) + sLam u * Real.sin (u * (b - g)) := by
        dsimp [uL]
        rw [add_mul, he1, he2, Complex.add_im]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I,
          Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, add_zero, zero_add, mul_one]
      rw [him, ← mul_sincFun (u * (a - g)), ← mul_sincFun (u * (b - g))]
      have hsinc_ag : sincFun (u * (g - a)) = sincFun (u * (a - g)) := by
        rw [← sincFun_neg (u * (g - a))]
        congr 1; ring
      have hsinc_ga : sincFun (g - a) = sincFun (a - g) := by
        rw [← sincFun_neg (g - a)]
        congr 1; ring
      dsimp [rLam, sLam]
      rw [hsinc_ag, hsinc_ga]
      have hbal2 : r * ((a - g) * sincFun (a - g)) + s * ((b - g) * sincFun (b - g)) = 0 := by
        rw [mul_sincFun, mul_sincFun]
        exact h_sin_bal
      have hga_ne : sincFun (a - g) ≠ 0 := by
        rw [← hsinc_ga]; exact hga_pos.ne'
      calc r * sincFun (u * (b - g)) / sincFun (b - g) * (u * (a - g) * sincFun (u * (a - g))) +
            s * sincFun (u * (a - g)) / sincFun (a - g) * (u * (b - g) * sincFun (u * (b - g)))
          = u * sincFun (u * (b - g)) * sincFun (u * (a - g)) /
              (sincFun (b - g) * sincFun (a - g)) *
              (r * ((a - g) * sincFun (a - g)) + s * ((b - g) * sincFun (b - g))) := by
            field_simp [hbg_pos.ne', hga_ne]
        _ = 0 := by rw [hbal2, mul_zero]
    have huL_re : 0 < uL.re := by
      dsimp [uL]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero,
        add_zero]
      exact add_pos (mul_pos hrL hcos_a) (mul_pos hsL hcos_b)
    have huL_eq : uL = (tLam u : ℂ) * Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) := by
      have h1 : uL * egL = (tLam u : ℂ) := Complex.ext rfl huL_im
      have h2 : egL * Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) = 1 := by
        dsimp [egL]; rw [← Complex.exp_add]
        have : ((-(u * g) : ℝ) : ℂ) * Complex.I + ((u * g : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast; ring
        rw [this, Complex.exp_zero]
      calc uL = (uL * egL) * Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) := by
            rw [mul_assoc, h2, mul_one]
        _ = (tLam u : ℂ) * Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) := by rw [h1]
    have htL : 0 < tLam u := by
      have hre := congrArg Complex.re huL_eq
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero,
        add_zero] at hre
      nlinarith [huL_re, hcos_g]
    have hsum_eq : ζLam u + ξLam u = -Complex.I * ((tLam u : ℝ) : ℂ) *
        Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) := by
      have hL : ζLam u + ξLam u = -Complex.I * uL := by
        dsimp [ζLam, ξLam, uL]; ring
      rw [hL, huL_eq]
      ring
    exact ⟨hrL, hsL, htL, hζ_im, hξ_im, rfl, rfl, hsum_eq⟩

private lemma p44_cutArg_neg_mul_Ioo {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    cutArg (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = θ := by
  dsimp [cutArg]
  rw [neg_neg, Complex.arg_mul (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)]
  · rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
  · rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩]
    exact ⟨hθ.1, hθ.2.le⟩

private lemma p44_negI_prod {r₁ r₂ θ₁ θ₂ : ℝ} :
    (-Complex.I * (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) *
      (-Complex.I * (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) =
      -(((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) := by
  calc (-Complex.I * (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) *
        (-Complex.I * (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))
      = Complex.I ^ 2 * (((r₁ * r₂ : ℝ) : ℂ) * (Complex.exp ((θ₁ : ℂ) * Complex.I) *
          Complex.exp ((θ₂ : ℂ) * Complex.I))) := by push_cast; ring
    _ = -(((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.I_sq, ← Complex.exp_add]
        have he : (θ₁ : ℂ) * Complex.I + (θ₂ : ℂ) * Complex.I =
            ((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [he]
        ring

private lemma bochner_inter_tube11_to_jost {W : Fin 3 → ℂ}
    (hW_boch : W ∈ bochnerInvDomain3) (hW_11 : W ∈ invariantTube11D3) :
    ∃ γ : ℝ → Fin 3 → ℂ, Continuous γ ∧ γ 1 = W ∧ γ 0 ∈ jostNegOctant3 ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ bochnerInvDomain3 ∩ invariantTube11D3 := by
  rcases hW_11 with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  obtain ⟨zL₁, xL₁, a₁, b₁, g₁, rL₁, sL₁, tL₁, hz₁_c, hx₁_c, hz₁_1, hx₁_1, hz₁_0, hx₁_0,
      ha₁, hb₁, hg₁, hH₁⟩ := p44_halfPlane_homotopy hζ₁ hξ₁
  obtain ⟨zL₂, xL₂, a₂, b₂, g₂, rL₂, sL₂, tL₂, hz₂_c, hx₂_c, hz₂_1, hx₂_1, hz₂_0, hx₂_0,
      ha₂, hb₂, hg₂, hH₂⟩ := p44_halfPlane_homotopy hζ₂ hξ₂
  let γ : ℝ → Fin 3 → ℂ := fun u k =>
    if k = 0 then zL₁ u * zL₂ u
    else if k = 1 then xL₁ u * xL₂ u
    else (zL₁ u + xL₁ u) * (zL₂ u + xL₂ u)
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact hz₁_c.mul hz₂_c
    · exact hx₁_c.mul hx₂_c
    · exact (hz₁_c.add hx₁_c).mul (hz₂_c.add hx₂_c)
  have hγ1 : γ 1 = W := by
    ext k
    fin_cases k
    · change zL₁ 1 * zL₂ 1 = W 0; rw [hz₁_1, hz₂_1, hW0]
    · change xL₁ 1 * xL₂ 1 = W 1; rw [hx₁_1, hx₂_1, hW1]
    · change (zL₁ 1 + xL₁ 1) * (zL₂ 1 + xL₂ 1) = W 2; rw [hz₁_1, hx₁_1, hz₂_1, hx₂_1, hW2]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγ_all : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      γ u ∈ invariantTube11D3 ∧ (∀ k : Fin 3, cutArg (γ u k) = u * cutArg (W k)) := by
    intro u hu
    obtain ⟨hr1, hs1, ht1, hz1_im, hx1_im, hzp1, hxp1, hsum1⟩ := hH₁ u hu
    obtain ⟨hr2, hs2, ht2, hz2_im, hx2_im, hzp2, hxp2, hsum2⟩ := hH₂ u hu
    have h11 : γ u ∈ invariantTube11D3 :=
      ⟨zL₁ u, zL₂ u, xL₁ u, xL₂ u, hz1_im, hz2_im, hx1_im, hx2_im, rfl, rfl, rfl⟩
    have hγW0 : γ u 0 = -(((rL₁ u * rL₂ u : ℝ) : ℂ) *
        Complex.exp (((u * (a₁ + a₂) : ℝ) : ℂ) * Complex.I)) := by
      change zL₁ u * zL₂ u = _
      rw [hzp1, hzp2, p44_negI_prod]
      congr 2; congr 1; push_cast; ring
    have hγW1 : γ u 1 = -(((sL₁ u * sL₂ u : ℝ) : ℂ) *
        Complex.exp (((u * (b₁ + b₂) : ℝ) : ℂ) * Complex.I)) := by
      change xL₁ u * xL₂ u = _
      rw [hxp1, hxp2, p44_negI_prod]
      congr 2; congr 1; push_cast; ring
    have hγW2 : γ u 2 = -(((tL₁ u * tL₂ u : ℝ) : ℂ) *
        Complex.exp (((u * (g₁ + g₂) : ℝ) : ℂ) * Complex.I)) := by
      change (zL₁ u + xL₁ u) * (zL₂ u + xL₂ u) = _
      rw [hsum1, hsum2, p44_negI_prod]
      congr 2; congr 1; push_cast; ring
    have ha12 : a₁ + a₂ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [ha₁.1, ha₂.1], by linarith [ha₁.2, ha₂.2]⟩
    have hb12 : b₁ + b₂ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hb₁.1, hb₂.1], by linarith [hb₁.2, hb₂.2]⟩
    have hg12 : g₁ + g₂ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hg₁.1, hg₂.1], by linarith [hg₁.2, hg₂.2]⟩
    have hla12 : u * (a₁ + a₂) ∈ Set.Ioo (-Real.pi) Real.pi := by
      rcases eq_or_lt_of_le hu.1 with rfl | hp
      · simp [Real.pi_pos]
      · exact ⟨by nlinarith [ha12.1, hu.2, Real.pi_pos], by nlinarith [ha12.2, hu.2, Real.pi_pos]⟩
    have hlb12 : u * (b₁ + b₂) ∈ Set.Ioo (-Real.pi) Real.pi := by
      rcases eq_or_lt_of_le hu.1 with rfl | hp
      · simp [Real.pi_pos]
      · exact ⟨by nlinarith [hb12.1, hu.2, Real.pi_pos], by nlinarith [hb12.2, hu.2, Real.pi_pos]⟩
    have hlg12 : u * (g₁ + g₂) ∈ Set.Ioo (-Real.pi) Real.pi := by
      rcases eq_or_lt_of_le hu.1 with rfl | hp
      · simp [Real.pi_pos]
      · exact ⟨by nlinarith [hg12.1, hu.2, Real.pi_pos], by nlinarith [hg12.2, hu.2, Real.pi_pos]⟩
    have hca0 : cutArg (γ u 0) = u * (a₁ + a₂) := by
      rw [hγW0]; exact p44_cutArg_neg_mul_Ioo (mul_pos hr1 hr2) hla12
    have hca1 : cutArg (γ u 1) = u * (b₁ + b₂) := by
      rw [hγW1]; exact p44_cutArg_neg_mul_Ioo (mul_pos hs1 hs2) hlb12
    have hca2 : cutArg (γ u 2) = u * (g₁ + g₂) := by
      rw [hγW2]; exact p44_cutArg_neg_mul_Ioo (mul_pos ht1 ht2) hlg12
    refine ⟨h11, fun k => ?_⟩
    rcases p44_fin3_cases k with rfl | rfl | rfl
    · rw [hca0]
      have hW0_arg : cutArg (W 0) = a₁ + a₂ := by
        have := congrFun hγ1 0
        rw [← this]
        obtain ⟨hr1', _, _, _, _, hzp1', _, _⟩ := hH₁ 1 h1_mem
        obtain ⟨hr2', _, _, _, _, hzp2', _, _⟩ := hH₂ 1 h1_mem
        change cutArg (zL₁ 1 * zL₂ 1) = a₁ + a₂
        rw [hzp1', hzp2', p44_negI_prod]
        simp only [one_mul]
        exact p44_cutArg_neg_mul_Ioo (mul_pos hr1' hr2') ha12
      rw [hW0_arg]
    · rw [hca1]
      have hW1_arg : cutArg (W 1) = b₁ + b₂ := by
        have := congrFun hγ1 1
        rw [← this]
        obtain ⟨_, hs1', _, _, _, _, hxp1', _⟩ := hH₁ 1 h1_mem
        obtain ⟨_, hs2', _, _, _, _, hxp2', _⟩ := hH₂ 1 h1_mem
        change cutArg (xL₁ 1 * xL₂ 1) = b₁ + b₂
        rw [hxp1', hxp2', p44_negI_prod]
        simp only [one_mul]
        exact p44_cutArg_neg_mul_Ioo (mul_pos hs1' hs2') hb12
      rw [hW1_arg]
    · rw [hca2]
      have hW2_arg : cutArg (W 2) = g₁ + g₂ := by
        have := congrFun hγ1 2
        rw [← this]
        obtain ⟨_, _, ht1', _, _, _, _, hsum1'⟩ := hH₁ 1 h1_mem
        obtain ⟨_, _, ht2', _, _, _, _, hsum2'⟩ := hH₂ 1 h1_mem
        change cutArg ((zL₁ 1 + xL₁ 1) * (zL₂ 1 + xL₂ 1)) = g₁ + g₂
        rw [hsum1', hsum2', p44_negI_prod]
        simp only [one_mul]
        exact p44_cutArg_neg_mul_Ioo (mul_pos ht1' ht2') hg12
      rw [hW2_arg]
  have hγ0_jost : γ 0 ∈ jostNegOctant3 := by
    obtain ⟨h11_0, hca⟩ := hγ_all 0 h0_mem
    intro k
    have hca0 : cutArg (γ 0 k) = 0 := by rw [hca k, zero_mul]
    have hcut : γ 0 k ∉ nonnegRealRay :=
      invariantPermutedTube3_subset_invariantCutDomain3
        (by rw [invariantPermutedTube3_eq_union_perm]
            exact Set.mem_iUnion.mpr ⟨1, by
              have he : permInv3 1 (γ 0) = γ 0 := by ext t; fin_cases t <;> rfl
              rw [Set.mem_preimage, he, invariantExtendedTube3_eq_invariantTube11D3]
              exact h11_0⟩) k
    have hnorm : 0 < ‖γ 0 k‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hcut)
    have hpol := eq_neg_norm_mul_exp_cutArg (γ 0 k)
    rw [hca0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hpol
    rw [hpol]
    exact ⟨by simp, by simpa using neg_lt_zero.mpr hnorm⟩
  refine ⟨γ, hγ_cont, hγ1, hγ0_jost, fun u hu => ⟨?_, (hγ_all u hu).1⟩⟩
  have h_log : (fun k => cutArg (γ u k)) ∈ bochnerLogBase3 := by
    have h0_log : (0 : Fin 3 → ℝ) ∈ bochnerLogBase3 :=
      ⟨fun _ => by simpa using Real.pi_pos, fun _ _ => by simpa using Real.pi_pos,
        by simpa using Real.pi_pos⟩
    have h_eq : (fun k => cutArg (γ u k)) =
        (1 - u) • (0 : Fin 3 → ℝ) + u • (fun k => cutArg (W k)) := by
      ext k; simp [(hγ_all u hu).2 k]
    rw [h_eq]
    exact convex_bochnerLogBase3 h0_log hW_boch.2 (by linarith [hu.2]) hu.1 (by ring)
  have hcut : γ u ∈ invariantCutDomain3 :=
    invariantPermutedTube3_subset_invariantCutDomain3
      (by rw [invariantPermutedTube3_eq_union_perm]
          exact Set.mem_iUnion.mpr ⟨1, by
            have he : permInv3 1 (γ u) = γ u := by ext t; fin_cases t <;> rfl
            rw [Set.mem_preimage, he, invariantExtendedTube3_eq_invariantTube11D3]
            exact (hγ_all u hu).1⟩)
  exact ⟨hcut, h_log⟩

theorem isConnected_bochnerInvDomain3_inter_invariantPermutedTube3 :
    IsConnected (bochnerInvDomain3 ∩ invariantPermutedTube3) := by
  let S : Set (Fin 3 → ℂ) := bochnerInvDomain3 ∩ invariantPermutedTube3
  have hjost_sub : jostNegOctant3 ⊆ S := fun W hW =>
    ⟨⟨fun k ⟨_, hre⟩ => by linarith [(hW k).2], by
        have h_eq : (fun k => cutArg (W k)) = 0 := by
          ext k
          dsimp [cutArg]
          have : -W k = ((- (W k).re : ℝ) : ℂ) := Complex.ext rfl (by simp [(hW k).1])
          rw [this]
          exact Complex.arg_ofReal_of_nonneg (by linarith [(hW k).2])
        rw [h_eq]
        exact ⟨fun _ => by simpa using Real.pi_pos, fun _ _ => by simpa using Real.pi_pos,
          by simpa using Real.pi_pos⟩⟩,
     jostNegOctant3_subset_invariantPermutedTube3 hW⟩
  have hbase_S : basePointInv3 ∈ S := hjost_sub basePointInv3_mem_jostNegOctant3
  have hjost_cc : jostNegOctant3 ⊆ connectedComponentIn S basePointInv3 :=
    convex_jostNegOctant3.isPreconnected.subset_connectedComponentIn
      basePointInv3_mem_jostNegOctant3 hjost_sub
  have hS_sub_cc : S ⊆ connectedComponentIn S basePointInv3 := by
    rintro W ⟨hW_boch, hW_perm⟩
    rw [invariantPermutedTube3_eq_union_perm] at hW_perm
    rcases Set.mem_iUnion.mp hW_perm with ⟨π, hπ_ext⟩
    change permInv3 π W ∈ invariantExtendedTube3 at hπ_ext
    rw [invariantExtendedTube3_eq_invariantTube11D3] at hπ_ext
    obtain ⟨γ, hγ_cont, hγ1, hγ0, hγ_in⟩ :=
      bochner_inter_tube11_to_jost (bochnerInvDomain3_perm_invariant π hW_boch) hπ_ext
    let γ' : ℝ → Fin 3 → ℂ := fun u => permInv3 π⁻¹ (γ u)
    have hγ'_cont : Continuous γ' := (continuous_permInv3 π⁻¹).comp hγ_cont
    have h_id : ∀ W' : Fin 3 → ℂ, permInv3 π⁻¹ (permInv3 π W') = W' := fun W' => by
      ext k
      dsimp [permInv3]
      have h1 : ∀ y : Fin 3, y + 1 + 2 = y := fun y => by fin_cases y <;> decide
      have h2 : ∀ y : Fin 3, y + 2 + 1 = y := fun y => by fin_cases y <;> decide
      simp only [h1, π.apply_symm_apply, h2]
    have hγ'1 : γ' 1 = W := by dsimp [γ']; rw [hγ1, h_id]
    have hγ'0_jost : γ' 0 ∈ jostNegOctant3 := fun k => hγ0 _
    have hγ'_sub : γ' '' Set.Icc (0 : ℝ) 1 ⊆ S := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨h_b, h_11⟩ := hγ_in u hu
      refine ⟨bochnerInvDomain3_perm_invariant π⁻¹ h_b, ?_⟩
      rw [invariantPermutedTube3_eq_union_perm]
      refine Set.mem_iUnion.mpr ⟨π, ?_⟩
      change permInv3 π (permInv3 π⁻¹ (γ u)) ∈ invariantExtendedTube3
      have h_id2 : permInv3 π (permInv3 π⁻¹ (γ u)) = γ u := by
        ext k
        dsimp [permInv3]
        have h1 : ∀ y : Fin 3, y + 1 + 2 = y := fun y => by fin_cases y <;> decide
        have h2 : ∀ y : Fin 3, y + 2 + 1 = y := fun y => by fin_cases y <;> decide
        simp only [h1, π.symm_apply_apply, h2]
      rw [h_id2, invariantExtendedTube3_eq_invariantTube11D3]
      exact h_11
    have h_pre : IsPreconnected (γ' '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ' hγ'_cont.continuousOn
    have h_cc_eq : connectedComponentIn S (γ' 0) = connectedComponentIn S basePointInv3 :=
      (connectedComponentIn_eq (hjost_cc hγ'0_jost)).symm
    have h_mem_cc := h_pre.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hγ'_sub
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [hγ'1, h_cc_eq] at h_mem_cc
    exact h_mem_cc
  have hS_eq : S = connectedComponentIn S basePointInv3 :=
    Set.Subset.antisymm hS_sub_cc (connectedComponentIn_subset S basePointInv3)
  change IsConnected S
  rw [hS_eq]
  exact ⟨⟨basePointInv3, mem_connectedComponentIn hbase_S⟩, isPreconnected_connectedComponentIn⟩

theorem isHolomorphicExtensionDomainC_invariantPermutedTube3_globalInvExtDomain3 :
    IsHolomorphicExtensionDomainC invariantPermutedTube3 globalInvExtDomain3 := by
  refine ⟨isOpen_globalInvExtDomain3, isConnected_globalInvExtDomain3, Set.subset_union_left, ?_⟩
  intro f hf
  have hS0_ne : (bochnerSeedChain3 0).Nonempty :=
    ⟨![-(Real.pi / 4), Real.pi / 4, Real.pi / 4], by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [Real.pi_pos]⟩
  have h_chain := isHolomorphicExtensionDomainC_tubeDomain_convexHull_fin_chain bochnerSeedChain3
    isOpen_bochnerSeedChain3 convex_bochnerSeedChain3 bochnerSeedChain3_adj_nonempty hS0_ne
  have h_seed_eq : (⋃ i : Fin 12, bochnerSeedChain3 i) = bochnerTubeSeed3 := rfl
  rw [h_seed_eq, convexHull_bochnerTubeSeed3_eq] at h_chain
  let g : (Fin 3 → ℂ) → ℂ := f ∘ invExpMap3
  have hg_diff : DifferentiableOn ℂ g (TubeDomain bochnerTubeSeed3) := by
    refine hf.comp differentiable_invExpMap3.differentiableOn fun Z hZ => ?_
    exact invExpMap3_bochnerTubeSeed3_subset_invariantPermutedTube3 ⟨Z, hZ, rfl⟩
  obtain ⟨G_log, hG_log_diff, hG_log_eq⟩ := h_chain.2.2.2 g hg_diff
  let G_B : (Fin 3 → ℂ) → ℂ := G_log ∘ invLogMap3
  have hGB_diff : DifferentiableOn ℂ G_B bochnerInvDomain3 := by
    refine hG_log_diff.comp (differentiableOn_invLogMap3.mono fun W hW => hW.1) fun W hW => ?_
    change (fun k => (Complex.log (-W k)).im) ∈ bochnerLogBase3
    have h_im : (fun k => (Complex.log (-W k)).im) = fun k => cutArg (W k) := by
      ext k; exact Complex.log_im (-W k)
    rw [h_im]
    exact hW.2
  let U_seed : Set (Fin 3 → ℂ) := invExpMap3 '' TubeDomain bochnerTubeSeed3
  have hU_seed_open : IsOpen U_seed := by
    have h_eq : U_seed =
        { W ∈ invariantCutDomain3 | (fun k => cutArg (W k)) ∈ bochnerTubeSeed3 } := by
      ext W
      constructor
      · rintro ⟨Z, hZ, rfl⟩
        have hZ_log : Z ∈ TubeDomain bochnerLogBase3 := by
          change (fun k => (Z k).im) ∈ bochnerLogBase3
          change (fun k => (Z k).im) ∈ ⋃ i : Fin 12, bochnerSeedChain3 i at hZ
          rcases Set.mem_iUnion.mp hZ with ⟨i, hi⟩
          exact bochnerSeedChain3_subset_bochnerLogBase3 i hi
        have hZ_strip : Z ∈ TubeDomain logStripBase3 := fun k => hZ_log.1 k
        refine ⟨invExpMap3_mem_invariantCutDomain3 hZ_strip, ?_⟩
        have h_ca : (fun k => cutArg (invExpMap3 Z k)) = fun k => (Z k).im := by
          ext k; exact cutArg_invExpMap3 hZ_strip k
        rw [h_ca]
        exact hZ
      · rintro ⟨hW_cut, hW_seed⟩
        refine ⟨invLogMap3 W, ?_, invExpMap3_invLogMap3 hW_cut⟩
        change (fun k => (Complex.log (-W k)).im) ∈ bochnerTubeSeed3
        have h_im : (fun k => (Complex.log (-W k)).im) = fun k => cutArg (W k) := by
          ext k; exact Complex.log_im (-W k)
        rw [h_im]
        exact hW_seed
    rw [h_eq, Metric.isOpen_iff]
    rintro W ⟨hW_cut, hW_seed⟩
    obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.isOpen_iff.mp isOpen_invariantCutDomain3 W hW_cut
    obtain ⟨η, hη, hη_sub⟩ :=
      Metric.isOpen_iff.mp isOpen_bochnerTubeSeed3 (fun k => cutArg (W k)) hW_seed
    have h_ca : ∀ k : Fin 3, ∃ δk > 0, ∀ w ∈ Metric.ball (W k) δk, |cutArg w - cutArg (W k)| < η :=
      fun k => Metric.continuousAt_iff.mp (continuousAt_cutArg (hW_cut k)) η hη
    let δ0 := Classical.choose (h_ca 0)
    let δ1 := Classical.choose (h_ca 1)
    let δ2 := Classical.choose (h_ca 2)
    have hδ0 : 0 < δ0 := (Classical.choose_spec (h_ca 0)).1
    have hδ1 : 0 < δ1 := (Classical.choose_spec (h_ca 1)).1
    have hδ2 : 0 < δ2 := (Classical.choose_spec (h_ca 2)).1
    let δ := min δ₀ (min δ0 (min δ1 δ2))
    refine ⟨δ, lt_min hδ₀ (lt_min hδ0 (lt_min hδ1 hδ2)), fun W' hW' => ?_⟩
    have hW'_lt : ‖W' - W‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hW'
    have hW'_cut : W' ∈ invariantCutDomain3 :=
      hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hW')
    refine ⟨hW'_cut, hη_sub ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hη]
    intro k
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    fin_cases k
    · exact (Classical.choose_spec (h_ca 0)).2 (W' 0)
        (by rw [Metric.mem_ball, Complex.dist_eq]
            exact (norm_le_pi_norm (W' - W) 0).trans_lt
              (hW'_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    · exact (Classical.choose_spec (h_ca 1)).2 (W' 1)
        (by rw [Metric.mem_ball, Complex.dist_eq]
            exact (norm_le_pi_norm (W' - W) 1).trans_lt
              (hW'_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
                (min_le_left _ _)))))
    · exact (Classical.choose_spec (h_ca 2)).2 (W' 2)
        (by rw [Metric.mem_ball, Complex.dist_eq]
            exact (norm_le_pi_norm (W' - W) 2).trans_lt
              (hW'_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
                (min_le_right _ _)))))
  have hU_seed_ne : U_seed.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := hS0_ne
    refine ⟨invExpMap3 (Complex.I • fun k => (θ₀ k : ℂ)),
      Complex.I • fun k => (θ₀ k : ℂ), ?_, rfl⟩
    change (fun k => (Complex.I * (θ₀ k : ℂ)).im) ∈ bochnerTubeSeed3
    have h_eq : (fun k => (Complex.I * (θ₀ k : ℂ)).im) = θ₀ := by ext k; simp
    rw [h_eq]
    exact Set.mem_iUnion.mpr ⟨(0 : Fin 12), hθ₀⟩
  have hU_seed_sub : U_seed ⊆ bochnerInvDomain3 ∩ invariantPermutedTube3 := by
    rintro _ ⟨Z, hZ, rfl⟩
    refine ⟨?_, invExpMap3_bochnerTubeSeed3_subset_invariantPermutedTube3 ⟨Z, hZ, rfl⟩⟩
    rw [bochnerInvDomain3_eq_image_invExpMap3]
    refine ⟨Z, ?_, rfl⟩
    rw [← convexHull_bochnerTubeSeed3_eq]
    exact subset_convexHull ℝ _ hZ
  have hGB_seed : Set.EqOn G_B f U_seed := by
    rintro _ ⟨Z, hZ, rfl⟩
    change (fun k => (Z k).im) ∈ bochnerTubeSeed3 at hZ
    have hZ_log : Z ∈ TubeDomain bochnerLogBase3 := by
      change (fun k => (Z k).im) ∈ bochnerLogBase3
      rw [← convexHull_bochnerTubeSeed3_eq]
      exact subset_convexHull ℝ bochnerTubeSeed3 hZ
    have hZ_strip : Z ∈ TubeDomain logStripBase3 := fun k => hZ_log.1 k
    dsimp [G_B, Function.comp]
    rw [invLogMap3_invExpMap3 hZ_strip]
    exact hG_log_eq hZ
  have h_inter_eq : Set.EqOn G_B f (bochnerInvDomain3 ∩ invariantPermutedTube3) := by
    have hGB_sub : DifferentiableOn ℂ G_B (bochnerInvDomain3 ∩ invariantPermutedTube3) :=
      hGB_diff.mono fun _ h => h.1
    have hf_sub : DifferentiableOn ℂ f (bochnerInvDomain3 ∩ invariantPermutedTube3) :=
      hf.mono fun _ h => h.2
    have h_zero : Set.EqOn (fun W => G_B W - f W) 0 (bochnerInvDomain3 ∩ invariantPermutedTube3) :=
      differentiableOnC_eqOn_zero_of_isPreconnected
        (isOpen_bochnerInvDomain3.inter isOpen_invariantPermutedTube3)
        isConnected_bochnerInvDomain3_inter_invariantPermutedTube3.isPreconnected
        (hGB_sub.sub hf_sub)
        hU_seed_open hU_seed_sub hU_seed_ne (fun W hW => by simp [hGB_seed hW])
    intro W hW
    exact sub_eq_zero.mp (h_zero hW)
  classical
  let G : (Fin 3 → ℂ) → ℂ := fun W => if W ∈ invariantPermutedTube3 then f W else G_B W
  have hG_diff : DifferentiableOn ℂ G globalInvExtDomain3 := by
    intro W hW
    rcases hW with hW_perm | hW_boch
    · have h_da := (hf W hW_perm).differentiableAt (isOpen_invariantPermutedTube3.mem_nhds hW_perm)
      have h_ev : G =ᶠ[𝓝 W] f :=
        Filter.eventually_of_mem (isOpen_invariantPermutedTube3.mem_nhds hW_perm) fun W' hW' =>
          ite_eq_left hW'
      exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
    · have h_da := (hGB_diff W hW_boch).differentiableAt (isOpen_bochnerInvDomain3.mem_nhds hW_boch)
      have h_ev : G =ᶠ[𝓝 W] G_B := by
        filter_upwards [isOpen_bochnerInvDomain3.mem_nhds hW_boch] with W' hW'
        dsimp [G]
        split_ifs with hW'_perm
        · exact (h_inter_eq ⟨hW', hW'_perm⟩).symm
        · rfl
      exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
  exact ⟨G, hG_diff, fun W hW => ite_eq_left hW⟩

theorem isAnalyticExtensionDomainC_invariantPermutedTube3_globalInvExtDomain3 :
    IsAnalyticExtensionDomainC invariantPermutedTube3 globalInvExtDomain3 :=
  (isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC isOpen_invariantPermutedTube3).mpr
    isHolomorphicExtensionDomainC_invariantPermutedTube3_globalInvExtDomain3

theorem negReCone3_subset_bochnerInvDomain3 : negReCone3 ⊆ bochnerInvDomain3 := by
  intro W hW
  have hcut : W ∈ invariantCutDomain3 := by
    intro k ⟨_, hre⟩
    have hk : (W k).re < 0 := hW k
    linarith
  refine ⟨hcut, fun k => ?_, fun i j => ?_, ?_⟩
  · have hpos : 0 < (-W k).re := by simp [hW k]
    have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
    exact lt_trans hlt (by linarith [Real.pi_pos])
  · have hi : |cutArg (W i)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hW i]))
    have hj : |cutArg (W j)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hW j]))
    exact (abs_sub_le (cutArg (W i)) 0 (cutArg (W j))).trans_lt (by
      simpa using add_lt_add hi hj)
  · have h0 : |cutArg (W 0)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hW 0]))
    have h1 : |cutArg (W 1)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hW 1]))
    have h2 : |cutArg (W 2)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [hW 2]))
    calc |cutArg (W 0) + cutArg (W 1) + cutArg (W 2)|
        ≤ |cutArg (W 0) + cutArg (W 1)| + |cutArg (W 2)| := abs_add_le _ _
      _ ≤ (|cutArg (W 0)| + |cutArg (W 1)|) + |cutArg (W 2)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ < Real.pi / 2 + Real.pi / 2 + Real.pi / 2 :=
          add_lt_add (add_lt_add h0 h1) h2
      _ < 2 * Real.pi := by linarith [Real.pi_pos]

def equalPhaseTwoThirdsPiSlice3 : Set (Fin 3 → ℂ) :=
  { W | W ∈ invariantCutDomain3 ∧ (∀ i j : Fin 3, cutArg (W i) = cutArg (W j)) ∧
    |cutArg (W 0)| < 2 * Real.pi / 3 }

theorem equalPhaseTwoThirdsPiSlice3_subset_bochnerInvDomain3 :
    equalPhaseTwoThirdsPiSlice3 ⊆ bochnerInvDomain3 := by
  rintro W ⟨hW_cut, h_eq, h_lt⟩
  refine ⟨hW_cut, fun k => ?_, fun i j => ?_, ?_⟩
  · dsimp only
    rw [h_eq k 0]
    exact h_lt.trans (by linarith [Real.pi_pos])
  · dsimp only
    rw [h_eq i j, sub_self, abs_zero]
    exact Real.pi_pos
  · dsimp only
    rw [h_eq 1 0, h_eq 2 0]
    have he : cutArg (W 0) + cutArg (W 0) + cutArg (W 0) = 3 * cutArg (W 0) := by ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith

private lemma p44_lt_of_cos_lt {a b : ℝ} (ha : a ∈ Set.Icc 0 Real.pi)
    (hb : b ∈ Set.Icc 0 Real.pi) (hcos : Real.cos b < Real.cos a) : a < b := by
  by_contra hba
  push Not at hba
  rcases eq_or_lt_of_le hba with rfl | hlt
  · exact lt_irrefl _ hcos
  · exact lt_asymm hcos (Real.strictAntiOn_cos hb ha hlt)

private lemma p44_norm_mul_cos_cutArg (w : ℂ) : ‖w‖ * Real.cos (cutArg w) = (-w).re := by
  have hre := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I (-w))
  simp only [norm_neg, Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, add_zero] at hre
  exact hre

theorem equilateral_notMem_closure_invariantPermutedTube3_of_pi_div_three_lt {w : ℂ}
    (hw_cut : w ∉ nonnegRealRay) (hw_ang : Real.pi / 3 < |cutArg w|) :
    (fun _ : Fin 3 => w) ∉ closure invariantPermutedTube3 := by
  let W₀ : Fin 3 → ℂ := fun _ => w
  have hw_ne : w ≠ 0 := ne_zero_of_notMem_nonnegRealRay hw_cut
  have hR_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hθ_rng : cutArg w ∈ Set.Ioo (-Real.pi) Real.pi := cutArg_mem_Ioo hw_cut
  have hW₀_alg : W₀ ∈ invariantAlgSet3 := by
    refine ⟨hw_cut, hw_cut, fun s hs => ?_, fun r hr hkw => ?_⟩
    · have hq : (s : ℂ) ^ 2 * W₀ 0 + (s : ℂ) * (W₀ 2 - W₀ 0 - W₀ 1) + W₀ 1 =
          ((s ^ 2 - s + 1 : ℝ) : ℂ) * w := by
        dsimp [W₀]; push_cast; ring
      have hc : 0 < s ^ 2 - s + 1 := by nlinarith [sq_nonneg (s - 1 / 2)]
      rw [hq]
      exact (notMem_nonnegRealRay_real_mul hc).mpr hw_cut
    · have hdiff : (r : ℂ) ^ 3 - w ^ 3 = ((r : ℂ) - w) * kallenWightmanPoly w w w r := by
        dsimp [kallenWightmanPoly]; ring
      have hw3 : w ^ 3 = (r : ℂ) ^ 3 := by
        have hz : (r : ℂ) ^ 3 - w ^ 3 = 0 := by rw [hdiff, hkw, mul_zero]
        exact (sub_eq_zero.mp hz).symm
      have hpol := eq_neg_norm_mul_exp_cutArg w
      have hw3_pol : w ^ 3 =
          -(((‖w‖ ^ 3 : ℝ) : ℂ) * Complex.exp (((3 * cutArg w : ℝ) : ℂ) * Complex.I)) := by
        conv_lhs => rw [hpol]
        calc (-(↑‖w‖ * Complex.exp ((cutArg w : ℂ) * Complex.I))) ^ 3
            = -(((‖w‖ ^ 3 : ℝ) : ℂ) * (Complex.exp ((cutArg w : ℂ) * Complex.I)) ^ 3) := by
                push_cast; ring
          _ = -(((‖w‖ ^ 3 : ℝ) : ℂ) *
                Complex.exp (((3 * cutArg w : ℝ) : ℂ) * Complex.I)) := by
                rw [← Complex.exp_nat_mul]
                congr 3
                push_cast
                ring
      have heq_r : -(((‖w‖ ^ 3 : ℝ) : ℂ) *
          Complex.exp (((3 * cutArg w : ℝ) : ℂ) * Complex.I)) = ((r ^ 3 : ℝ) : ℂ) := by
        rw [← hw3_pol, hw3]
        push_cast
        ring
      have him := congrArg Complex.im heq_r
      simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I, Complex.add_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, add_zero, zero_add, mul_one] at him
      have hsin0 : Real.sin (3 * cutArg w) = 0 := by
        have hpos3 : ‖w‖ ^ 3 ≠ 0 := (pow_pos hR_pos 3).ne'
        rw [neg_eq_zero] at him
        exact (mul_eq_zero.mp him).resolve_left hpos3
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hre := congrArg Complex.re heq_r
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
      have hcos_neg : Real.cos ((n : ℝ) * Real.pi) < 0 := by
        rw [hn]
        have hR3 : 0 < ‖w‖ ^ 3 := pow_pos hR_pos 3
        have hr3 : 0 < r ^ 3 := pow_pos hr 3
        nlinarith
      rw [Real.cos_int_mul_pi] at hcos_neg
      have hn_lt3 : n < 3 := by
        by_contra hge
        push Not at hge
        have hle : (3 : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi := by
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
          exact mul_le_mul_of_nonneg_right this Real.pi_pos.le
        rw [hn] at hle
        linarith [hθ_rng.2]
      have hn_gt_n3 : -3 < n := by
        by_contra hle
        push Not at hle
        have hle' : (n : ℝ) * Real.pi ≤ (-3 : ℝ) * Real.pi := by
          have : (n : ℝ) ≤ (-3 : ℝ) := by exact_mod_cast hle
          exact mul_le_mul_of_nonneg_right this Real.pi_pos.le
        rw [hn] at hle'
        linarith [hθ_rng.1]
      have hn_abs_gt1 : 1 < |n| := by
        by_contra hle
        push Not at hle
        have h1 : |(n : ℝ)| ≤ 1 := by exact_mod_cast hle
        have h2 : |(n : ℝ) * Real.pi| ≤ Real.pi := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          nlinarith [Real.pi_pos]
        rw [hn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
        linarith
      interval_cases n <;> first | (norm_num at hcos_neg; done) | norm_num at hn_abs_gt1
  intro h_clos
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp isOpen_invariantAlgSet3 W₀ hW₀_alg
  obtain ⟨W, hW_perm, hW_ball⟩ := Metric.mem_closure_iff.mp h_clos ε hε_pos
  have hW_ball' : W ∈ Metric.ball W₀ ε := by
    rw [Metric.mem_ball, dist_comm]
    exact hW_ball
  rw [invariantPermutedTube3_eq_union_perm] at hW_perm
  rcases Set.mem_iUnion.mp hW_perm with ⟨π, hπ_ext⟩
  change permInv3 π W ∈ invariantExtendedTube3 at hπ_ext
  have hπ_ball : permInv3 π W ∈ Metric.ball W₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hW_ball' ⊢
    rw [pi_norm_lt_iff hε_pos]
    intro k
    have hk_eq : (permInv3 π W - W₀) k = (W - W₀) (π (k + 2) + 1) := rfl
    rw [hk_eq]
    exact (norm_le_pi_norm (W - W₀) _).trans_lt hW_ball'
  have h_ball_pre : IsPreconnected (Metric.ball W₀ ε) := (convex_ball W₀ ε).isPreconnected
  rw [invariantExtendedTube3_eq_connectedComponentIn] at hπ_ext
  have h_sub_cc := h_ball_pre.subset_connectedComponentIn hπ_ball hε_sub
  have h_cc_eq : connectedComponentIn invariantAlgSet3 (permInv3 π W) =
      connectedComponentIn invariantAlgSet3 basePointInv3 :=
    (connectedComponentIn_eq hπ_ext).symm
  have hW₀_mem_cc : W₀ ∈ connectedComponentIn invariantAlgSet3 basePointInv3 := by
    rw [← h_cc_eq]
    exact h_sub_cc (Metric.mem_ball_self hε_pos)
  rw [← invariantExtendedTube3_eq_connectedComponentIn] at hW₀_mem_cc
  have hW₀_perm : W₀ ∈ invariantPermutedTube3 := by
    rw [invariantPermutedTube3_eq_union_perm]
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    have he : permInv3 1 W₀ = W₀ := rfl
    rw [Set.mem_preimage, he]
    exact hW₀_mem_cc
  have h_abs_lt := ((mem_invariantPermutedTube3_equilateral_iff w).mp hW₀_perm).2
  linarith

theorem invariantMap3_zStar3_mem_globalInvExtDomain3_diff_closure :
    invariantMap3 zStar3 ∈ globalInvExtDomain3 \ closure invariantPermutedTube3 := by
  refine ⟨Or.inr (negReCone3_subset_bochnerInvDomain3 fun k => ?_),
    invariantMap3_zStar3_mem_kallenWightmanDomain3_diff_closure.2⟩
  rw [invariantMap3_zStar3_eq]
  simp

private lemma p44_cutArg_three_sub_four_I :
    cutArg (3 - 4 * Complex.I) ∈ Set.Ioo (2 * Real.pi / 3) (3 * Real.pi / 4) := by
  let w : ℂ := 3 - 4 * Complex.I
  have him : 0 < (-w).im := by simp [w]
  have hθ : cutArg w ∈ Set.Ioo 0 Real.pi := p44_arg_pos_of_im_pos him
  have hR2 : ‖w‖ ^ 2 = 25 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [w, Complex.normSq_apply]
    norm_num
  have hR : ‖w‖ = 5 := by
    nlinarith [norm_nonneg w, hR2]
  have hcos_eq : Real.cos (cutArg w) = -(3 / 5) := by
    have h1 := p44_norm_mul_cos_cutArg w
    have hre : (-w).re = -3 := by simp [w]
    rw [hR, hre] at h1
    linarith
  have h2pi3_mem : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h3pi4_mem : 3 * Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hθ_mem : cutArg w ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.le⟩
  have hcos_23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have h2 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h2, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hcos_34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have h3 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [h3, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hlo : 2 * Real.pi / 3 < cutArg w := by
    refine p44_lt_of_cos_lt h2pi3_mem hθ_mem ?_
    rw [hcos_eq, hcos_23]
    norm_num
  have hhi : cutArg w < 3 * Real.pi / 4 := by
    refine p44_lt_of_cos_lt hθ_mem h3pi4_mem ?_
    rw [hcos_eq, hcos_34]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos_s2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  exact ⟨hlo, hhi⟩

private lemma p44_cutArg_neg32_I : cutArg (-32 * Complex.I) = Real.pi / 2 := by
  dsimp [cutArg]
  have heq : -(-32 * Complex.I) = ((32 : ℝ) : ℂ) *
      Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring
  rw [heq, Complex.arg_mul (by norm_num) (Complex.exp_ne_zero _),
    Complex.arg_ofReal_of_nonneg (by norm_num), zero_add]
  · rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · rw [Complex.arg_ofReal_of_nonneg (by norm_num), zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

def timelikeWitnessInv3 : Fin 3 → ℂ := fun _ => (1 : ℂ) + 2 * Complex.I

theorem timelikeWitnessInv3_mem_diff :
    timelikeWitnessInv3 ∈ (globalInvExtDomain3 ∩ kallenWightmanDomain3) \
      closure invariantPermutedTube3 := by
  let w : ℂ := (1 : ℂ) + 2 * Complex.I
  have hw_cut : w ∉ nonnegRealRay := by
    intro ⟨h0, _⟩
    simp [w] at h0
  have him : (-w).im < 0 := by simp [w]
  have hθ : cutArg w ∈ Set.Ioo (-Real.pi) 0 := p44_arg_neg_of_im_neg him
  have hcos_eq : ‖w‖ * Real.cos (-cutArg w) = -1 := by
    rw [Real.cos_neg]
    have h1 := p44_norm_mul_cos_cutArg w
    have hre : (-w).re = -1 := by simp [w]
    linarith
  have hR2 : ‖w‖ ^ 2 = 5 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [w, Complex.normSq_apply]
    norm_num
  have hR_pos : 0 < ‖w‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hw_cut)
  have hcos_neg : Real.cos (-cutArg w) < 0 := by nlinarith
  have hpi2_mem : Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnθ_mem : -cutArg w ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have h2pi3_mem : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlo : Real.pi / 2 < -cutArg w := by
    refine p44_lt_of_cos_lt hpi2_mem hnθ_mem ?_
    rw [Real.cos_pi_div_two]
    exact hcos_neg
  have hhi : -cutArg w < 2 * Real.pi / 3 := by
    refine p44_lt_of_cos_lt hnθ_mem h2pi3_mem ?_
    have hcos_23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have h2 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h2, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [hcos_23]
    have hsq_cos : Real.cos (-cutArg w) ^ 2 = 1 / 5 := by
      have h1 : (‖w‖ * Real.cos (-cutArg w)) ^ 2 = (-1) ^ 2 := by rw [hcos_eq]
      have h2 : ‖w‖ ^ 2 * Real.cos (-cutArg w) ^ 2 = 1 := by linear_combination h1
      rw [hR2] at h2
      linarith
    nlinarith [hcos_neg, hsq_cos]
  have habs_val : |cutArg w| = -cutArg w := abs_of_neg hθ.2
  have hslice : timelikeWitnessInv3 ∈ equalPhaseTwoThirdsPiSlice3 :=
    ⟨fun _ => hw_cut, fun _ _ => rfl, by dsimp [timelikeWitnessInv3]; rw [habs_val]; exact hhi⟩
  have h_kw : timelikeWitnessInv3 ∈ kallenWightmanDomain3 :=
    (mem_kallenWightmanDomain3_equilateral_iff w).mpr hw_cut
  have h_not_cl : timelikeWitnessInv3 ∉ closure invariantPermutedTube3 := by
    have hgt' : Real.pi / 3 < |cutArg w| := by
      rw [habs_val]
      linarith [hlo, Real.pi_pos]
    exact equilateral_notMem_closure_invariantPermutedTube3_of_pi_div_three_lt hw_cut hgt'
  exact ⟨⟨Or.inr (equalPhaseTwoThirdsPiSlice3_subset_bochnerInvDomain3 hslice), h_kw⟩, h_not_cl⟩

theorem witnessCutMinusKW3_mem_globalInvExtDomain3_diff_kw :
    witnessCutMinusKW3 ∈ globalInvExtDomain3 \ kallenWightmanDomain3 := by
  refine ⟨Or.inr ⟨witnessCutMinusKW3_mem_diff.1, ?_⟩, witnessCutMinusKW3_mem_diff.2⟩
  have hca0 : cutArg (witnessCutMinusKW3 0) = cutArg (3 - 4 * Complex.I) := rfl
  have hca1 : cutArg (witnessCutMinusKW3 1) = cutArg (3 - 4 * Complex.I) := rfl
  have hca2 : cutArg (witnessCutMinusKW3 2) = Real.pi / 2 := p44_cutArg_neg32_I
  obtain ⟨hlo, hhi⟩ := p44_cutArg_three_sub_four_I
  have h_rng : cutArg (3 - 4 * Complex.I) ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 4) :=
    ⟨lt_trans (by linarith [Real.pi_pos]) hlo, hhi⟩
  refine ⟨fun k => ?_, fun i j => ?_, ?_⟩
  · dsimp only
    rcases p44_fin3_cases k with rfl | rfl | rfl
    · rw [hca0, abs_lt]; constructor <;> linarith [h_rng.1, h_rng.2, Real.pi_pos]
    · rw [hca1, abs_lt]; constructor <;> linarith [h_rng.1, h_rng.2, Real.pi_pos]
    · rw [hca2, abs_lt]; constructor <;> linarith [Real.pi_pos]
  · dsimp only
    rcases p44_fin3_cases i with rfl | rfl | rfl <;>
      rcases p44_fin3_cases j with rfl | rfl | rfl <;>
      simp only [hca0, hca1, hca2, sub_self, abs_zero] <;>
      first | exact Real.pi_pos |
        (rw [abs_lt]; constructor <;> linarith [h_rng.1, h_rng.2, Real.pi_pos])
  · dsimp only
    rw [hca0, hca1, hca2, abs_lt]
    constructor <;> linarith [h_rng.1, h_rng.2, Real.pi_pos]

def equilateralOuterWitness3 : Fin 3 → ℂ := fun _ => (1 : ℂ) + Complex.I

theorem equilateralOuterWitness3_mem_kw_diff_global :
    equilateralOuterWitness3 ∈ kallenWightmanDomain3 \ globalInvExtDomain3 := by
  let w : ℂ := (1 : ℂ) + Complex.I
  have hw_cut : w ∉ nonnegRealRay := by
    intro ⟨h0, _⟩
    simp [w] at h0
  have him : (-w).im < 0 := by simp [w]
  have hθ : cutArg w ∈ Set.Ioo (-Real.pi) 0 := p44_arg_neg_of_im_neg him
  have hcos_eq : ‖w‖ * Real.cos (-cutArg w) = -1 := by
    rw [Real.cos_neg]
    have h1 := p44_norm_mul_cos_cutArg w
    have hre : (-w).re = -1 := by simp [w]
    linarith
  have hR2 : ‖w‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [w, Complex.normSq_apply]
    norm_num
  have hR_pos : 0 < ‖w‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hw_cut)
  have hcos_neg : Real.cos (-cutArg w) < 0 := by nlinarith
  have h2pi3_mem : 2 * Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnθ_mem : -cutArg w ∈ Set.Icc 0 Real.pi := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hgt : 2 * Real.pi / 3 < -cutArg w := by
    refine p44_lt_of_cos_lt h2pi3_mem hnθ_mem ?_
    have hcos_23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have h2 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h2, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [hcos_23]
    have hsq_cos : Real.cos (-cutArg w) ^ 2 = 1 / 2 := by
      have h1 : (‖w‖ * Real.cos (-cutArg w)) ^ 2 = (-1) ^ 2 := by rw [hcos_eq]
      have h2 : ‖w‖ ^ 2 * Real.cos (-cutArg w) ^ 2 = 1 := by linear_combination h1
      rw [hR2] at h2
      linarith
    nlinarith [hcos_neg, hsq_cos]
  have habs_val : |cutArg w| = -cutArg w := abs_of_neg hθ.2
  have h_kw : equilateralOuterWitness3 ∈ kallenWightmanDomain3 :=
    (mem_kallenWightmanDomain3_equilateral_iff w).mpr hw_cut
  have h_not_perm : equilateralOuterWitness3 ∉ invariantPermutedTube3 := by
    intro hmem
    have hlt := ((mem_invariantPermutedTube3_equilateral_iff w).mp hmem).2
    rw [habs_val] at hlt
    linarith [hgt, Real.pi_pos]
  have h_not_boch : equilateralOuterWitness3 ∉ bochnerInvDomain3 := by
    intro hmem
    have hsum := hmem.2.2.2
    dsimp [equilateralOuterWitness3] at hsum
    have he : cutArg w + cutArg w + cutArg w = 3 * cutArg w := by ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), habs_val] at hsum
    linarith
  exact ⟨h_kw, fun h => h.elim h_not_perm h_not_boch⟩

def witnessCutMinusGlobal3 : Fin 3 → ℂ :=
  ![3 - 4 * Complex.I, 3 - 4 * Complex.I, (16 / 5 : ℂ) * (3 - 4 * Complex.I)]

theorem witnessCutMinusGlobal3_mem_cut_diff_union :
    witnessCutMinusGlobal3 ∈ invariantCutDomain3 \
      (globalInvExtDomain3 ∪ kallenWightmanDomain3) := by
  let w : ℂ := 3 - 4 * Complex.I
  have hw_cut : w ∉ nonnegRealRay := by
    intro ⟨h0, _⟩
    simp [w] at h0
  have hc_cut : ((16 / 5 : ℝ) : ℂ) * w ∉ nonnegRealRay :=
    (notMem_nonnegRealRay_real_mul (by norm_num : (0 : ℝ) < 16 / 5)).mpr hw_cut
  have hW_cut : witnessCutMinusGlobal3 ∈ invariantCutDomain3 := by
    intro k
    fin_cases k
    · exact hw_cut
    · exact hw_cut
    · simpa [witnessCutMinusGlobal3, w] using hc_cut
  have hca2 : cutArg (witnessCutMinusGlobal3 2) = cutArg w := by
    simpa [witnessCutMinusGlobal3, w] using cutArg_real_mul (by norm_num : (0 : ℝ) < 16 / 5) w
  have hca0 : cutArg (witnessCutMinusGlobal3 0) = cutArg w := rfl
  have hca1 : cutArg (witnessCutMinusGlobal3 1) = cutArg w := rfl
  obtain ⟨hlo, _⟩ := p44_cutArg_three_sub_four_I
  have h_not_kw : witnessCutMinusGlobal3 ∉ kallenWightmanDomain3 := by
    have h_surf : witnessCutMinusGlobal3 ∈ kwSurface12 := by
      refine ⟨hW_cut, ?_, 5, by norm_num, ?_⟩
      · rw [hca0, hca1]
        have hpos : 0 < cutArg w := lt_trans (by linarith [Real.pi_pos]) hlo
        rw [abs_of_pos (add_pos hpos hpos)]
        linarith
      · dsimp [kallenWightmanPoly, witnessCutMinusGlobal3]
        linear_combination 16 * Complex.I_sq
    exact fun hmem => (kallenWightmanDomain3_subset_kwSafeOpenSet3 hmem).2 (Or.inl (Or.inl h_surf))
  have h_not_perm : witnessCutMinusGlobal3 ∉ invariantPermutedTube3 :=
    fun h => h_not_kw (invariantPermutedTube3_subset_kallenWightmanDomain3 h)
  have h_not_boch : witnessCutMinusGlobal3 ∉ bochnerInvDomain3 := by
    intro hmem
    have hsum := hmem.2.2.2
    dsimp only at hsum
    rw [hca0, hca1, hca2] at hsum
    have he : cutArg w + cutArg w + cutArg w = 3 * cutArg w := by ring
    have hpos : 0 < cutArg w := lt_trans (by linarith [Real.pi_pos]) hlo
    rw [he, abs_of_pos (by linarith)] at hsum
    linarith
  exact ⟨hW_cut, fun h => h.elim (fun h2 => h2.elim h_not_perm h_not_boch) h_not_kw⟩

theorem invariant_threePoint_global_strict_hierarchy :
    invariantExtendedTube3 ⊂ invariantPermutedTube3 ∧
    invariantPermutedTube3 ⊂ globalInvExtDomain3 ∧
    globalInvExtDomain3 ⊂ invariantCutDomain3 ∧
    ¬ (globalInvExtDomain3 ⊆ kallenWightmanDomain3) ∧
    ¬ (kallenWightmanDomain3 ⊆ globalInvExtDomain3) ∧
    ¬ ((globalInvExtDomain3 ∩ kallenWightmanDomain3) ⊆ closure invariantPermutedTube3) ∧
    (globalInvExtDomain3 ∪ kallenWightmanDomain3) ⊂ invariantCutDomain3 := by
  refine ⟨invariant_threePoint_strict_hierarchy.1, ⟨Set.subset_union_left, ?_⟩,
    ⟨globalInvExtDomain3_subset_invariantCutDomain3, ?_⟩, ?_, ?_, ?_,
    ⟨Set.union_subset globalInvExtDomain3_subset_invariantCutDomain3
      kallenWightmanDomain3_subset_invariantCutDomain3, ?_⟩⟩
  · intro hsub
    exact timelikeWitnessInv3_mem_diff.2
      (subset_closure (hsub timelikeWitnessInv3_mem_diff.1.1))
  · intro hsub
    exact witnessCutMinusGlobal3_mem_cut_diff_union.2
      (Or.inl (hsub witnessCutMinusGlobal3_mem_cut_diff_union.1))
  · intro hsub
    exact witnessCutMinusKW3_mem_globalInvExtDomain3_diff_kw.2
      (hsub witnessCutMinusKW3_mem_globalInvExtDomain3_diff_kw.1)
  · intro hsub
    exact equilateralOuterWitness3_mem_kw_diff_global.2
      (hsub equilateralOuterWitness3_mem_kw_diff_global.1)
  · intro hsub
    exact timelikeWitnessInv3_mem_diff.2 (hsub timelikeWitnessInv3_mem_diff.1)
  · intro hsub
    exact witnessCutMinusGlobal3_mem_cut_diff_union.2
      (hsub witnessCutMinusGlobal3_mem_cut_diff_union.1)

def globalConfigExtDomain3 : Set (Fin 3 → Fin 4 → ℂ) :=
  invariantMap3 ⁻¹' globalInvExtDomain3

theorem isOpen_globalConfigExtDomain3 : IsOpen globalConfigExtDomain3 :=
  isOpen_globalInvExtDomain3.preimage continuous_invariantMap3

theorem isConnected_globalConfigExtDomain3 : IsConnected globalConfigExtDomain3 :=
  isConnected_preimage_invariantMap3 globalInvExtDomain3_subset_invariantCutDomain3
    isConnected_globalInvExtDomain3

theorem permutedExtendedTube_three_subset_globalConfigExtDomain3 :
    permutedExtendedTube 3 ⊆ globalConfigExtDomain3 := by
  rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
  exact Set.preimage_mono Set.subset_union_left

theorem globalConfigExtDomain3_subset_pairwiseCutDomain :
    globalConfigExtDomain3 ⊆ pairwiseCutDomain 3 := by
  rw [phase4_2_hall_wightman_reduction_summary.2.2.2.2.1]
  exact Set.preimage_mono globalInvExtDomain3_subset_invariantCutDomain3

theorem globalConfigExtDomain3_add_const (c : Fin 4 → ℂ) {z : Fin 3 → Fin 4 → ℂ}
    (hz : z ∈ globalConfigExtDomain3) : (fun i => z i + c) ∈ globalConfigExtDomain3 := by
  change invariantMap3 (fun i => z i + c) ∈ globalInvExtDomain3
  rwa [invariantMap3_add_const]

theorem globalConfigExtDomain3_lorentz_invariant
    (Λ : Geometry.SpecialSpecialComplexLorentzGroup) {z : Fin 3 → Fin 4 → ℂ}
    (hz : z ∈ globalConfigExtDomain3) : (Λ • z) ∈ globalConfigExtDomain3 := by
  change invariantMap3 (Λ • z) ∈ globalInvExtDomain3
  rwa [invariantMap3_lorentz_invariant]

theorem globalConfigExtDomain3_perm_invariant (π : Equiv.Perm (Fin 3))
    {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ globalConfigExtDomain3) :
    (z ∘ π) ∈ globalConfigExtDomain3 := by
  change invariantMap3 (z ∘ π) ∈ globalInvExtDomain3
  rw [invariantMap3_perm]
  exact globalInvExtDomain3_perm_invariant π hz

theorem globalConfigExtDomain3_scale_invariant {c : ℝ} (hc : 0 < c) {z : Fin 3 → Fin 4 → ℂ}
    (hz : z ∈ globalConfigExtDomain3) : ((c : ℂ) • z) ∈ globalConfigExtDomain3 := by
  have h_sq : ∀ i j : Fin 3,
      complexMinkowskiSq (((c : ℂ) • z) i - ((c : ℂ) • z) j) =
        ((c ^ 2 : ℝ) : ℂ) * complexMinkowskiSq (z i - z j) := by
    intro i j
    have heq : ((c : ℂ) • z) i - ((c : ℂ) • z) j = (c : ℂ) • (z i - z j) :=
      (smul_sub (c : ℂ) (z i) (z j)).symm
    rw [heq, complexMinkowskiSq_smul]
    push_cast
    ring
  have heq : invariantMap3 ((c : ℂ) • z) = ((c ^ 2 : ℝ) : ℂ) • invariantMap3 z := by
    ext k
    rcases p44_fin3_cases k with rfl | rfl | rfl
    · exact h_sq 0 1
    · exact h_sq 1 2
    · exact h_sq 0 2
  change invariantMap3 ((c : ℂ) • z) ∈ globalInvExtDomain3
  rw [heq]
  exact globalInvExtDomain3_scale_invariant (sq_pos_of_pos hc) hz

theorem globalConfigExtDomain3_conj_invariant {z : Fin 3 → Fin 4 → ℂ}
    (hz : z ∈ globalConfigExtDomain3) :
    (fun i μ => starRingEnd ℂ (z i μ)) ∈ globalConfigExtDomain3 := by
  have hsq : ∀ ζ : Fin 4 → ℂ,
      complexMinkowskiSq (fun μ => starRingEnd ℂ (ζ μ)) =
        starRingEnd ℂ (complexMinkowskiSq ζ) := fun ζ => by
    simp only [complexMinkowskiSq_explicit, map_sub, map_pow]
  have hsub : ∀ i j : Fin 3,
      ((fun μ => starRingEnd ℂ (z i μ)) - fun μ => starRingEnd ℂ (z j μ)) =
        fun μ => starRingEnd ℂ ((z i - z j) μ) := fun i j => by
    ext μ; simp [map_sub]
  have heq : invariantMap3 (fun i μ => starRingEnd ℂ (z i μ)) =
      conjInv3 (invariantMap3 z) := by
    ext k
    rcases p44_fin3_cases k with rfl | rfl | rfl <;>
      (dsimp [invariantMap3, conjInv3]; rw [hsub, hsq])
  change invariantMap3 (fun i μ => starRingEnd ℂ (z i μ)) ∈ globalInvExtDomain3
  rw [heq]
  exact globalInvExtDomain3_conj_invariant hz

private lemma p44_notMem_closure_preimage_invariantMap3 {A : Set (Fin 3 → ℂ)}
    {z : Fin 3 → Fin 4 → ℂ} (h : invariantMap3 z ∉ closure A) :
    z ∉ closure (invariantMap3 ⁻¹' A) := by
  intro hz
  have him : invariantMap3 z ∈ invariantMap3 '' closure (invariantMap3 ⁻¹' A) := ⟨z, hz, rfl⟩
  have hsub := image_closure_subset_closure_image continuous_invariantMap3
    (s := invariantMap3 ⁻¹' A)
  exact h (closure_mono (Set.image_preimage_subset invariantMap3 A) (hsub him))

theorem zStar3_mem_globalConfigExtDomain3_diff_closure :
    zStar3 ∈ globalConfigExtDomain3 \ closure (permutedExtendedTube 3) := by
  refine ⟨invariantMap3_zStar3_mem_globalInvExtDomain3_diff_closure.1, ?_⟩
  rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
  exact p44_notMem_closure_preimage_invariantMap3
    invariantMap3_zStar3_mem_globalInvExtDomain3_diff_closure.2

theorem config_threePoint_global_strict_hierarchy :
    Geometry.extended_tube_n 3 ⊂ permutedExtendedTube 3 ∧
    permutedExtendedTube 3 ⊂ globalConfigExtDomain3 ∧
    globalConfigExtDomain3 ⊂ pairwiseCutDomain 3 ∧
    ¬ (globalConfigExtDomain3 ⊆ kallenWightmanLift3) ∧
    ¬ (kallenWightmanLift3 ⊆ globalConfigExtDomain3) ∧
    ¬ ((globalConfigExtDomain3 ∩ kallenWightmanLift3) ⊆ closure (permutedExtendedTube 3)) ∧
    (globalConfigExtDomain3 ∪ kallenWightmanLift3) ⊂ pairwiseCutDomain 3 := by
  have h_pw : pairwiseCutDomain 3 = invariantMap3 ⁻¹' invariantCutDomain3 :=
    phase4_2_hall_wightman_reduction_summary.2.2.2.2.1
  have h1 := timelikeWitnessInv3_mem_diff
  have h1_cut : timelikeWitnessInv3 ∈ invariantCutDomain3 :=
    globalInvExtDomain3_subset_invariantCutDomain3 h1.1.1
  have h2 := witnessCutMinusKW3_mem_globalInvExtDomain3_diff_kw
  have h2_cut : witnessCutMinusKW3 ∈ invariantCutDomain3 :=
    globalInvExtDomain3_subset_invariantCutDomain3 h2.1
  have h3 := equilateralOuterWitness3_mem_kw_diff_global
  have h3_cut : equilateralOuterWitness3 ∈ invariantCutDomain3 :=
    kallenWightmanDomain3_subset_invariantCutDomain3 h3.1
  have h4 := witnessCutMinusGlobal3_mem_cut_diff_union
  refine ⟨config_threePoint_strict_hierarchy.1,
    ⟨permutedExtendedTube_three_subset_globalConfigExtDomain3, ?_⟩,
    ⟨globalConfigExtDomain3_subset_pairwiseCutDomain, ?_⟩, ?_, ?_, ?_,
    ⟨Set.union_subset globalConfigExtDomain3_subset_pairwiseCutDomain
      kallenWightmanLift3_subset_pairwiseCutDomain, ?_⟩⟩
  · intro hsub
    have hz : sectionMap3 timelikeWitnessInv3 ∈ globalConfigExtDomain3 := by
      change invariantMap3 (sectionMap3 timelikeWitnessInv3) ∈ globalInvExtDomain3
      rw [invariantMap3_sectionMap3 h1_cut]
      exact h1.1.1
    have hcl := subset_closure (hsub hz)
    rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3] at hcl
    exact p44_notMem_closure_preimage_invariantMap3
      (by rw [invariantMap3_sectionMap3 h1_cut]; exact h1.2) hcl
  · intro hsub
    have hz : sectionMap3 witnessCutMinusGlobal3 ∈ pairwiseCutDomain 3 := by
      rw [h_pw]
      change invariantMap3 (sectionMap3 witnessCutMinusGlobal3) ∈ invariantCutDomain3
      rw [invariantMap3_sectionMap3 h4.1]
      exact h4.1
    have hg : sectionMap3 witnessCutMinusGlobal3 ∈ globalConfigExtDomain3 := hsub hz
    change invariantMap3 (sectionMap3 witnessCutMinusGlobal3) ∈ globalInvExtDomain3 at hg
    rw [invariantMap3_sectionMap3 h4.1] at hg
    exact h4.2 (Or.inl hg)
  · intro hsub
    have hz : sectionMap3 witnessCutMinusKW3 ∈ globalConfigExtDomain3 := by
      change invariantMap3 (sectionMap3 witnessCutMinusKW3) ∈ globalInvExtDomain3
      rw [invariantMap3_sectionMap3 h2_cut]
      exact h2.1
    have hk : sectionMap3 witnessCutMinusKW3 ∈ kallenWightmanLift3 := hsub hz
    change invariantMap3 (sectionMap3 witnessCutMinusKW3) ∈ kallenWightmanDomain3 at hk
    rw [invariantMap3_sectionMap3 h2_cut] at hk
    exact h2.2 hk
  · intro hsub
    have hz : sectionMap3 equilateralOuterWitness3 ∈ kallenWightmanLift3 := by
      change invariantMap3 (sectionMap3 equilateralOuterWitness3) ∈ kallenWightmanDomain3
      rw [invariantMap3_sectionMap3 h3_cut]
      exact h3.1
    have hg : sectionMap3 equilateralOuterWitness3 ∈ globalConfigExtDomain3 := hsub hz
    change invariantMap3 (sectionMap3 equilateralOuterWitness3) ∈ globalInvExtDomain3 at hg
    rw [invariantMap3_sectionMap3 h3_cut] at hg
    exact h3.2 hg
  · intro hsub
    have hz_g : sectionMap3 timelikeWitnessInv3 ∈ globalConfigExtDomain3 := by
      change invariantMap3 (sectionMap3 timelikeWitnessInv3) ∈ globalInvExtDomain3
      rw [invariantMap3_sectionMap3 h1_cut]
      exact h1.1.1
    have hz_k : sectionMap3 timelikeWitnessInv3 ∈ kallenWightmanLift3 := by
      change invariantMap3 (sectionMap3 timelikeWitnessInv3) ∈ kallenWightmanDomain3
      rw [invariantMap3_sectionMap3 h1_cut]
      exact h1.1.2
    have hcl := hsub ⟨hz_g, hz_k⟩
    rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3] at hcl
    exact p44_notMem_closure_preimage_invariantMap3
      (by rw [invariantMap3_sectionMap3 h1_cut]; exact h1.2) hcl
  · intro hsub
    have hz : sectionMap3 witnessCutMinusGlobal3 ∈ pairwiseCutDomain 3 := by
      rw [h_pw]
      change invariantMap3 (sectionMap3 witnessCutMinusGlobal3) ∈ invariantCutDomain3
      rw [invariantMap3_sectionMap3 h4.1]
      exact h4.1
    rcases hsub hz with hg | hk
    · change invariantMap3 (sectionMap3 witnessCutMinusGlobal3) ∈ globalInvExtDomain3 at hg
      rw [invariantMap3_sectionMap3 h4.1] at hg
      exact h4.2 (Or.inl hg)
    · change invariantMap3 (sectionMap3 witnessCutMinusGlobal3) ∈ kallenWightmanDomain3 at hk
      rw [invariantMap3_sectionMap3 h4.1] at hk
      exact h4.2 (Or.inr hk)

theorem invariant_threePoint_global_poincare_extension {η : ℂ}
    {f : (Fin 3 → Fin 4 → ℂ) → ℂ}
    (hf_diff : DifferentiableOn ℂ f (permutedExtendedTube 3))
    (hf_poin : IsComplexPoincareInvariantOn 3 (permutedExtendedTube 3) f)
    (hf_perm : ∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ permutedExtendedTube 3,
      f (z ∘ π) = η ^ permInversions π * f z) :
    ∃ (G : (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ G globalInvExtDomain3 ∧
      IsPermInvariantC3 globalInvExtDomain3 η G ∧
      AnalyticOnNhd ℂ (G ∘ invariantMap3) globalConfigExtDomain3 ∧
      IsComplexPoincareInvariantOn 3 globalConfigExtDomain3 (G ∘ invariantMap3) ∧
      (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ globalConfigExtDomain3,
        (G ∘ invariantMap3) (z ∘ π) = η ^ permInversions π * (G ∘ invariantMap3) z) ∧
      Set.EqOn (G ∘ invariantMap3) f (permutedExtendedTube 3) ∧
      (∀ G' : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G' globalInvExtDomain3 →
        Set.EqOn (G' ∘ invariantMap3) f (permutedExtendedTube 3) →
        Set.EqOn G' G globalInvExtDomain3) ∧
      (∀ F' : (Fin 3 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F' globalConfigExtDomain3 →
        Set.EqOn F' f (permutedExtendedTube 3) →
        Set.EqOn F' (G ∘ invariantMap3) globalConfigExtDomain3) := by
  have hf_diff' : DifferentiableOn ℂ f (invariantMap3 ⁻¹' invariantPermutedTube3) := by
    rwa [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
  have hf_poin' : IsComplexPoincareInvariantOn 3 (invariantMap3 ⁻¹' invariantPermutedTube3) f := by
    rwa [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
  obtain ⟨g, hg_diff, hg_eq⟩ := (hall_wightman_threePoint_iff isOpen_invariantPermutedTube3
    invariantPermutedTube3_subset_invariantCutDomain3 f).mp ⟨hf_diff', hf_poin'⟩
  have hg_perm : IsPermInvariantC3 invariantPermutedTube3 η g := by
    refine (hall_wightman_threePoint_perm_iff invariantPermutedTube3_subset_invariantCutDomain3
      (fun π _ hW => invariantPermutedTube3_perm_invariant π hW) η g).mp fun π z hz => ?_
    have hz_pet : z ∈ permutedExtendedTube 3 := by
      rwa [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    have hzπ_pet : z ∘ π ∈ permutedExtendedTube 3 := by
      rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
      change invariantMap3 (z ∘ π) ∈ invariantPermutedTube3
      rw [invariantMap3_perm]
      exact invariantPermutedTube3_perm_invariant π hz
    have hzπ : z ∘ π ∈ invariantMap3 ⁻¹' invariantPermutedTube3 := by
      rwa [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    rw [← hg_eq hz, ← hg_eq hzπ]
    exact hf_perm π z hz_pet
  obtain ⟨G, hG_diff, hG_eq⟩ :=
    isHolomorphicExtensionDomainC_invariantPermutedTube3_globalInvExtDomain3.2.2.2 g hg_diff
  have hG_an : AnalyticOnNhd ℂ G globalInvExtDomain3 :=
    analyticOnNhd_of_differentiableOnC isOpen_globalInvExtDomain3 hG_diff
  have h_sym := invariant_extension_threePoint_symmetries isOpen_invariantPermutedTube3
    isConnected_invariantPermutedTube3.nonempty Set.subset_union_left
    isOpen_globalInvExtDomain3 isConnected_globalInvExtDomain3
    globalInvExtDomain3_subset_invariantCutDomain3
    (fun π _ hW => invariantPermutedTube3_perm_invariant π hW)
    (fun π _ hW => globalInvExtDomain3_perm_invariant π hW)
    hG_diff hG_eq hg_perm
  have hF_an : AnalyticOnNhd ℂ (G ∘ invariantMap3) globalConfigExtDomain3 :=
    hG_an.comp (analyticOnNhd_invariantMap3.mono (Set.subset_univ _))
      (fun _ hz => hz)
  have hF_eq : Set.EqOn (G ∘ invariantMap3) f (permutedExtendedTube 3) := fun z hz => by
    have hz' : z ∈ invariantMap3 ⁻¹' invariantPermutedTube3 := by
      rwa [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    have h1 := hG_eq hz'
    have h2 := hg_eq hz'
    dsimp [Function.comp] at h2 ⊢
    rw [h1, ← h2]
  refine ⟨G, hG_an, h_sym.1, hF_an, h_sym.2.1, h_sym.2.2, hF_eq, fun G' hG'_diff hG'_eq => ?_,
    fun F' hF'_diff hF'_eq => ?_⟩
  · have hG'_eq_g : Set.EqOn G' g invariantPermutedTube3 := fun W hW => by
      have hw_cut : W ∈ invariantCutDomain3 := invariantPermutedTube3_subset_invariantCutDomain3 hW
      have hs_pet : sectionMap3 W ∈ permutedExtendedTube 3 := by
        rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
        change invariantMap3 (sectionMap3 W) ∈ invariantPermutedTube3
        rwa [invariantMap3_sectionMap3 hw_cut]
      have h1 := hG'_eq hs_pet
      have h2 := hg_eq (by rwa [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3])
      dsimp [Function.comp] at h1 h2
      rw [invariantMap3_sectionMap3 hw_cut] at h1 h2
      exact h1.trans h2
    exact holomorphicExtensionC_unique isOpen_globalInvExtDomain3
      isConnected_globalInvExtDomain3.isPreconnected isOpen_invariantPermutedTube3
      isConnected_invariantPermutedTube3.nonempty Set.subset_union_left
      hG'_diff hG_diff hG'_eq_g hG_eq
  · exact holomorphicExtension_unique isOpen_globalConfigExtDomain3
      isConnected_globalConfigExtDomain3.isPreconnected (isOpen_permutedExtendedTube 3)
      (isConnected_permutedExtendedTube 3).nonempty
      permutedExtendedTube_three_subset_globalConfigExtDomain3
      hF'_diff hF_an.differentiableOn hF'_eq hF_eq

theorem wightman_threePoint_global_poincare_extension (W : WightmanFamily Unit) {η : ℂ}
    (hη : η = 1 ∨ η = -1) (E : TubeExtension W) (h_cov : TubeCovariant trivialRep E)
    (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 3 η (spinor_H_ext trivialRep W E)) :
    ∃ (G : (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ G globalInvExtDomain3 ∧
      IsPermInvariantC3 globalInvExtDomain3 η G ∧
      Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3 ∧
      AnalyticOnNhd ℂ (G ∘ invariantMap3) globalConfigExtDomain3 ∧
      IsComplexPoincareInvariantOn 3 globalConfigExtDomain3 (G ∘ invariantMap3) ∧
      (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ globalConfigExtDomain3,
        (G ∘ invariantMap3) (z ∘ π) = η ^ permInversions π * (G ∘ invariantMap3) z) ∧
      Set.EqOn (G ∘ invariantMap3)
        (wightmanPermutedTubeExt trivialRep W η E 3 default) (permutedExtendedTube 3) ∧
      (∀ G' : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G' globalInvExtDomain3 →
        Set.EqOn G' (wightmanInvExt3 W η E) invariantPermutedTube3 →
        Set.EqOn G' G globalInvExtDomain3) ∧
      (∀ F' : (Fin 3 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F' globalConfigExtDomain3 →
        Set.EqOn F' (wightmanPermutedTubeExt trivialRep W η E 3 default)
          (permutedExtendedTube 3) →
        Set.EqOn F' (G ∘ invariantMap3) globalConfigExtDomain3) := by
  have h_desc := wightmanInvExt3_descent W hη E h_cov h_tr hperm
  let f := wightmanPermutedTubeExt trivialRep W η E 3 default
  have hf_diff : DifferentiableOn ℂ f (permutedExtendedTube 3) :=
    (analyticOnNhd_wightmanPermutedTubeExt trivialRep W hη E h_cov hperm default).differentiableOn
  have hf_poin : IsComplexPoincareInvariantOn 3 (permutedExtendedTube 3) f :=
    wightmanPermutedTubeExt_trivialRep_poincareInvariant W hη E h_cov h_tr hperm
  have hf_perm : ∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ permutedExtendedTube 3,
      f (z ∘ π) = η ^ permInversions π * f z := by
    intro π z hz
    have h1 : ∀ z' ∈ invariantMap3 ⁻¹' invariantPermutedTube3,
        (wightmanInvExt3 W η E ∘ invariantMap3) (z' ∘ π) =
          η ^ permInversions π * (wightmanInvExt3 W η E ∘ invariantMap3) z' :=
      (hall_wightman_threePoint_perm_iff invariantPermutedTube3_subset_invariantCutDomain3
        (fun π' _ hW => invariantPermutedTube3_perm_invariant π' hW)
        η (wightmanInvExt3 W η E)).mpr h_desc.2.1 π
    have hz' : z ∈ invariantMap3 ⁻¹' invariantPermutedTube3 := by
      rwa [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    have hzπ : z ∘ π ∈ permutedExtendedTube 3 := by
      rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
      change invariantMap3 (z ∘ π) ∈ invariantPermutedTube3
      rw [invariantMap3_perm]
      exact invariantPermutedTube3_perm_invariant π hz'
    dsimp [f]
    rw [h_desc.2.2.1 hz, h_desc.2.2.1 hzπ]
    exact h1 z hz'
  obtain ⟨G, hG_an, hG_perm, hF_an, hF_poin, hF_perm, hF_eq, hG_uniq, hF_uniq⟩ :=
    invariant_threePoint_global_poincare_extension hf_diff hf_poin hf_perm
  have hG_eq : Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3 := fun W' hW' => by
    have h_wcut : W' ∈ invariantCutDomain3 := invariantPermutedTube3_subset_invariantCutDomain3 hW'
    have hs_pet : sectionMap3 W' ∈ permutedExtendedTube 3 := by
      rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
      change invariantMap3 (sectionMap3 W') ∈ invariantPermutedTube3
      rwa [invariantMap3_sectionMap3 h_wcut]
    have h1 := hF_eq hs_pet
    have h2 := h_desc.2.2.1 hs_pet
    dsimp [Function.comp] at h1 h2
    rw [invariantMap3_sectionMap3 h_wcut] at h1 h2
    exact h1.trans h2
  refine ⟨G, hG_an, hG_perm, hG_eq, hF_an, hF_poin, hF_perm, hF_eq, fun G' hG'_diff hG'_eq => ?_,
    hF_uniq⟩
  exact holomorphicExtensionC_unique isOpen_globalInvExtDomain3
    isConnected_globalInvExtDomain3.isPreconnected isOpen_invariantPermutedTube3
    isConnected_invariantPermutedTube3.nonempty Set.subset_union_left
    hG'_diff hG_an.differentiableOn hG'_eq hG_eq

theorem freeKGTriangle3_global_extension_witness {m : ℝ} (hm : 0 < m) :
    AnalyticOnNhd ℂ (freeKGTriangle3 m hm) globalConfigExtDomain3 ∧
    IsComplexPoincareInvariantOn 3 globalConfigExtDomain3 (freeKGTriangle3 m hm) ∧
    (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ globalConfigExtDomain3,
      freeKGTriangle3 m hm (z ∘ π) = freeKGTriangle3 m hm z) ∧
    (∃ g : (Fin 3 → ℂ) → ℂ,
      AnalyticOnNhd ℂ g globalInvExtDomain3 ∧
      IsPermInvariantC3 globalInvExtDomain3 1 g ∧
      Set.EqOn (freeKGTriangle3 m hm) (g ∘ invariantMap3) globalConfigExtDomain3 ∧
      ∀ g' : (Fin 3 → ℂ) → ℂ,
        Set.EqOn (freeKGTriangle3 m hm) (g' ∘ invariantMap3) globalConfigExtDomain3 →
        Set.EqOn g' g globalInvExtDomain3) ∧
    (∃ z₀ ∈ permutedExtendedTube 3, freeKGTriangle3 m hm z₀ ≠ 0) := by
  obtain ⟨h_an, h_poin, h_perm, ⟨g, hg_an, hg_perm, hg_eq, _⟩, h_wit⟩ :=
    freeKGTriangle3_hall_wightman_witness hm
  have hsub := globalConfigExtDomain3_subset_pairwiseCutDomain
  have hcsub := globalInvExtDomain3_subset_invariantCutDomain3
  refine ⟨h_an.mono hsub, ⟨fun z hz c hzc => h_poin.1 z (hsub hz) c (hsub hzc),
      fun z hz Λ hzΛ => h_poin.2 z (hsub hz) Λ (hsub hzΛ)⟩,
    fun π z hz => h_perm π z (hsub hz),
    ⟨g, hg_an.mono hcsub, fun π W hW hWπ => hg_perm π W (hcsub hW) (hcsub hWπ),
      hg_eq.mono hsub, fun g' hg' => ?_⟩,
    h_wit⟩
  exact hall_wightman_threePoint_descend_unique hcsub hg' (hg_eq.mono hsub)

theorem phase4_4_global_bochner_extension_summary :
    IsOpen bochnerInvDomain3 ∧
    IsConnected bochnerInvDomain3 ∧
    IsOpen globalInvExtDomain3 ∧
    IsConnected globalInvExtDomain3 ∧
    IsOpen globalConfigExtDomain3 ∧
    IsConnected globalConfigExtDomain3 ∧
    (∀ (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ},
      W ∈ globalInvExtDomain3 → permInv3 π W ∈ globalInvExtDomain3) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {W : Fin 3 → ℂ},
      W ∈ globalInvExtDomain3 → ((c : ℂ) • W) ∈ globalInvExtDomain3) ∧
    (∀ {W : Fin 3 → ℂ}, W ∈ globalInvExtDomain3 → conjInv3 W ∈ globalInvExtDomain3) ∧
    IsConnected (bochnerInvDomain3 ∩ invariantPermutedTube3) ∧
    IsHolomorphicExtensionDomainC invariantPermutedTube3 globalInvExtDomain3 ∧
    IsAnalyticExtensionDomainC invariantPermutedTube3 globalInvExtDomain3 ∧
    negReCone3 ⊆ bochnerInvDomain3 ∧
    equalPhaseTwoThirdsPiSlice3 ⊆ bochnerInvDomain3 ∧
    invariantMap3 zStar3 ∈ globalInvExtDomain3 \ closure invariantPermutedTube3 ∧
    zStar3 ∈ globalConfigExtDomain3 \ closure (permutedExtendedTube 3) ∧
    (invariantExtendedTube3 ⊂ invariantPermutedTube3 ∧
      invariantPermutedTube3 ⊂ globalInvExtDomain3 ∧
      globalInvExtDomain3 ⊂ invariantCutDomain3 ∧
      ¬ (globalInvExtDomain3 ⊆ kallenWightmanDomain3) ∧
      ¬ (kallenWightmanDomain3 ⊆ globalInvExtDomain3) ∧
      ¬ ((globalInvExtDomain3 ∩ kallenWightmanDomain3) ⊆ closure invariantPermutedTube3) ∧
      (globalInvExtDomain3 ∪ kallenWightmanDomain3) ⊂ invariantCutDomain3) ∧
    (Geometry.extended_tube_n 3 ⊂ permutedExtendedTube 3 ∧
      permutedExtendedTube 3 ⊂ globalConfigExtDomain3 ∧
      globalConfigExtDomain3 ⊂ pairwiseCutDomain 3 ∧
      ¬ (globalConfigExtDomain3 ⊆ kallenWightmanLift3) ∧
      ¬ (kallenWightmanLift3 ⊆ globalConfigExtDomain3) ∧
      ¬ ((globalConfigExtDomain3 ∩ kallenWightmanLift3) ⊆ closure (permutedExtendedTube 3)) ∧
      (globalConfigExtDomain3 ∪ kallenWightmanLift3) ⊂ pairwiseCutDomain 3) ∧
    (∀ (W : WightmanFamily Unit) {η : ℂ}, (η = 1 ∨ η = -1) →
      ∀ (E : TubeExtension W), TubeCovariant trivialRep E →
        TubeTranslationInvariant E →
        ExtendedTubePermLocalityAt 3 η (spinor_H_ext trivialRep W E) →
        ∃ (G : (Fin 3 → ℂ) → ℂ),
          AnalyticOnNhd ℂ G globalInvExtDomain3 ∧
          IsPermInvariantC3 globalInvExtDomain3 η G ∧
          Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3 ∧
          AnalyticOnNhd ℂ (G ∘ invariantMap3) globalConfigExtDomain3 ∧
          IsComplexPoincareInvariantOn 3 globalConfigExtDomain3 (G ∘ invariantMap3) ∧
          (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ globalConfigExtDomain3,
            (G ∘ invariantMap3) (z ∘ π) = η ^ permInversions π * (G ∘ invariantMap3) z) ∧
          Set.EqOn (G ∘ invariantMap3)
            (wightmanPermutedTubeExt trivialRep W η E 3 default) (permutedExtendedTube 3)) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      AnalyticOnNhd ℂ (freeKGTriangle3 m hm) globalConfigExtDomain3 ∧
      IsComplexPoincareInvariantOn 3 globalConfigExtDomain3 (freeKGTriangle3 m hm) ∧
      (∃ z₀ ∈ permutedExtendedTube 3, freeKGTriangle3 m hm z₀ ≠ 0)) :=
  ⟨isOpen_bochnerInvDomain3,
   isConnected_bochnerInvDomain3,
   isOpen_globalInvExtDomain3,
   isConnected_globalInvExtDomain3,
   isOpen_globalConfigExtDomain3,
   isConnected_globalConfigExtDomain3,
   fun π {_} hW => globalInvExtDomain3_perm_invariant π hW,
   fun {_} hc {_} hW => globalInvExtDomain3_scale_invariant hc hW,
   fun {_} hW => globalInvExtDomain3_conj_invariant hW,
   isConnected_bochnerInvDomain3_inter_invariantPermutedTube3,
   isHolomorphicExtensionDomainC_invariantPermutedTube3_globalInvExtDomain3,
   isAnalyticExtensionDomainC_invariantPermutedTube3_globalInvExtDomain3,
   negReCone3_subset_bochnerInvDomain3,
   equalPhaseTwoThirdsPiSlice3_subset_bochnerInvDomain3,
   invariantMap3_zStar3_mem_globalInvExtDomain3_diff_closure,
   zStar3_mem_globalConfigExtDomain3_diff_closure,
   invariant_threePoint_global_strict_hierarchy,
   config_threePoint_global_strict_hierarchy,
   fun W {_} hη E hcov htr hperm => by
     obtain ⟨G, hG_an, hG_perm, hG_eq, hF_an, hF_poin, hF_perm, hF_eq, _⟩ :=
       wightman_threePoint_global_poincare_extension W hη E hcov htr hperm
     exact ⟨G, hG_an, hG_perm, hG_eq, hF_an, hF_poin, hF_perm, hF_eq⟩,
   fun {_} hm =>
     ⟨(freeKGTriangle3_global_extension_witness hm).1,
      (freeKGTriangle3_global_extension_witness hm).2.1,
      (freeKGTriangle3_global_extension_witness hm).2.2.2.2⟩⟩

theorem step4_threePoint_kallenWightman_holomorphy_summary :
    (invariantExtendedTube3 = invariantTube11D3 ∧
      IsDomainOfHolomorphyC invariantExtendedTube3 ∧
      IsDomainOfHolomorphy (Geometry.extended_tube_n 3) ∧
      ¬ IsDomainOfHolomorphy (permutedExtendedTube 3)) ∧
    (IsDomainOfHolomorphyC invariantCutDomain3 ∧
      IsDomainOfHolomorphy (pairwiseCutDomain 3) ∧
      IsConnected (pairwiseCutDomain 3) ∧
      pairwiseCutDomain 3 = invariantMap3 ⁻¹' invariantCutDomain3) ∧
    (invariantExtendedTube3 ⊂ invariantPermutedTube3 ∧
      invariantPermutedTube3 ⊂ globalInvExtDomain3 ∧
      globalInvExtDomain3 ⊂ invariantCutDomain3 ∧
      invariantPermutedTube3 ⊂ kallenWightmanDomain3 ∧
      kallenWightmanDomain3 ⊂ invariantCutDomain3 ∧
      ¬ (globalInvExtDomain3 ⊆ kallenWightmanDomain3) ∧
      ¬ (kallenWightmanDomain3 ⊆ globalInvExtDomain3)) ∧
    (Geometry.extended_tube_n 3 ⊂ permutedExtendedTube 3 ∧
      permutedExtendedTube 3 ⊂ globalConfigExtDomain3 ∧
      globalConfigExtDomain3 ⊂ pairwiseCutDomain 3 ∧
      permutedExtendedTube 3 ⊂ kallenWightmanLift3 ∧
      kallenWightmanLift3 ⊂ pairwiseCutDomain 3 ∧
      ¬ (globalConfigExtDomain3 ⊆ kallenWightmanLift3) ∧
      ¬ (kallenWightmanLift3 ⊆ globalConfigExtDomain3)) ∧
    IsHolomorphicExtensionDomainC invariantPermutedTube3 globalInvExtDomain3 ∧
    (∀ (W : WightmanFamily Unit) {η : ℂ}, (η = 1 ∨ η = -1) →
      ∀ (E : TubeExtension W), TubeCovariant trivialRep E →
        TubeTranslationInvariant E →
        ExtendedTubePermLocalityAt 3 η (spinor_H_ext trivialRep W E) →
        ∃ (G : (Fin 3 → ℂ) → ℂ),
          AnalyticOnNhd ℂ G globalInvExtDomain3 ∧
          IsPermInvariantC3 globalInvExtDomain3 η G ∧
          Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3 ∧
          AnalyticOnNhd ℂ (G ∘ invariantMap3) globalConfigExtDomain3 ∧
          IsComplexPoincareInvariantOn 3 globalConfigExtDomain3 (G ∘ invariantMap3) ∧
          (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ globalConfigExtDomain3,
            (G ∘ invariantMap3) (z ∘ π) = η ^ permInversions π * (G ∘ invariantMap3) z) ∧
          Set.EqOn (G ∘ invariantMap3)
            (wightmanPermutedTubeExt trivialRep W η E 3 default) (permutedExtendedTube 3)) ∧
    (∀ {m : ℝ} (hm : 0 < m),
      AnalyticOnNhd ℂ (freeKGTriangle3 m hm) (pairwiseCutDomain 3) ∧
      IsComplexPoincareInvariantOn 3 (pairwiseCutDomain 3) (freeKGTriangle3 m hm) ∧
      AnalyticOnNhd ℂ (freeKGTriangle3 m hm) globalConfigExtDomain3 ∧
      AnalyticOnNhd ℂ (freeKGTriangle3 m hm) kallenWightmanLift3 ∧
      (∃ z₀ ∈ permutedExtendedTube 3, freeKGTriangle3 m hm z₀ ≠ 0)) := by
  obtain ⟨_, _, _, _, h1_eq, _, _, _, h1_cut, h1_ext, h1_nperm⟩ :=
    phase4_1_invariant_extended_tube_summary
  obtain ⟨_, h2_cutC, h2_pw, h2_pw_conn, h2_pw_eq, _, _, _, _, h2_kg⟩ :=
    phase4_2_hall_wightman_reduction_summary
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h3_inv_hier, h3_cfg_hier, _, h3_kg⟩ :=
    phase4_3_kallen_wightman_domain_summary
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h4_hol, _, _, _, _, _, h4_inv_hier, h4_cfg_hier,
      h4_wight, h4_kg⟩ := phase4_4_global_bochner_extension_summary
  refine ⟨⟨h1_eq, h1_cut, h1_ext, h1_nperm⟩,
    ⟨h2_cutC, h2_pw, h2_pw_conn, h2_pw_eq⟩,
    ⟨h4_inv_hier.1, h4_inv_hier.2.1, h4_inv_hier.2.2.1,
      h3_inv_hier.2.1, h3_inv_hier.2.2,
      h4_inv_hier.2.2.2.1, h4_inv_hier.2.2.2.2.1⟩,
    ⟨h4_cfg_hier.1, h4_cfg_hier.2.1, h4_cfg_hier.2.2.1,
      h3_cfg_hier.2.1, h3_cfg_hier.2.2,
      h4_cfg_hier.2.2.2.1, h4_cfg_hier.2.2.2.2.1⟩,
    h4_hol, h4_wight,
    fun {_} hm => ⟨(h2_kg hm).1, (h2_kg hm).2.1, (h4_kg hm).1, (h3_kg hm).1, (h4_kg hm).2.2⟩⟩

end

end QFT
