import QFT.Envelope.Core.Statements
import QFT.Envelope.Core.RiemannSheaf
import QFT.Envelope.Core.SpacelikeExtension
import QFT.Envelope.ThreePoint.KW58Outer

open scoped Topology BigOperators
open Geometry Filter

namespace QFT

noncomputable section

private def subtupleCLM {n : ℕ} (hn : 3 ≤ n) : Cfg n →L[ℂ] Cfg 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => z ∘ Fin.castLE hn
      map_add' := fun x y => by ext i μ; rfl
      map_smul' := fun c x => by ext i μ; rfl }

private lemma riemannExtension_ge_three_proj_mem_pairwiseCutDomain (n : ℕ)
    (E : RiemannHolomorphicExtension (permutedExtendedTube n)) (p : E.domain.carrier) :
    E.domain.proj p ∈ pairwiseCutDomain n := by
  obtain ⟨φ, _, _⟩ := sheafEnvelope_isUniversal n E
  have h := (track1B_of_universal n (sheafEnvelope n) (sheafEnvelope_isUniversal n)).1 (φ.toFun p)
  rwa [φ.proj_comp p] at h

private lemma riemannExtension_ge_three_pullback_ne_zero {n : ℕ} (hn : 3 ≤ n)
    (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    {P : (Fin 3 → ℂ) → ℂ} (hP_diff : DifferentiableOn ℂ P invariantCutDomain3)
    (hP_ne : ∀ W ∈ invariantPermutedTube3, P W ≠ 0) :
    ∀ p : E.domain.carrier, P (invariantMap3 (E.domain.proj p ∘ Fin.castLE hn)) ≠ 0 := by
  let Q : Cfg n → ℂ := fun z => P (invariantMap3 (z ∘ Fin.castLE hn))
  have hQ_eq : Q = fun z => P (invariantMap3 (subtupleCLM hn z)) := rfl
  have hQ_diff : DifferentiableOn ℂ Q (pairwiseCutDomain n) := by
    rw [hQ_eq]
    refine hP_diff.comp
      (differentiable_invariantMap3.comp (subtupleCLM hn).differentiable).differentiableOn ?_
    intro z hz
    change invariantMap3 (z ∘ Fin.castLE hn) ∈ invariantCutDomain3
    exact (mem_pairwiseCutDomain_three_iff _).mp
      (pairwiseCutDomain_comp_injective (Fin.castLE_injective hn) hz)
  have hQ_an : AnalyticOnNhd ℂ Q (pairwiseCutDomain n) :=
    analyticOnNhd_of_differentiableOn_cfg (isOpen_pairwiseCutDomain n) hQ_diff
  have hQ_ne : ∀ z ∈ permutedExtendedTube n, Q z ≠ 0 := by
    intro z hz
    exact hP_ne _ ⟨z ∘ Fin.castLE hn,
      permutedExtendedTube_comp_injective (Fin.castLE_injective hn) hz, rfl⟩
  let f : Cfg n → ℂ := fun z => (Q z)⁻¹
  have hf_diff : DifferentiableOn ℂ f (permutedExtendedTube n) :=
    (hQ_diff.mono (permutedExtendedTube_subset_pairwiseCutDomain n)).inv hQ_ne
  obtain ⟨F, hF_hol, hF_eq⟩ := E.extends_all f hf_diff
  let G : E.domain.carrier → ℂ := fun q => Q (E.domain.proj q) * F q - 1
  have hG_hol : IsHolomorphicOnRiemannDomain E.domain G := by
    refine isHolomorphicOnRiemannDomain_sub ?_ (isHolomorphicOnRiemannDomain_const E.domain 1)
    let := E.domain.top
    intro q
    obtain ⟨U, hU, hqU, g, hg, heq⟩ := hF_hol q
    have hQ_at : AnalyticAt ℂ Q (E.domain.proj q) :=
      hQ_an (E.domain.proj q) (riemannExtension_ge_three_proj_mem_pairwiseCutDomain n E q)
    refine ⟨U, hU, hqU, fun z => Q z * g z, hQ_at.mul hg, fun r hr => ?_⟩
    exact congrArg (Q (E.domain.proj r) * ·) (heq hr)
  have hG_zero : ∀ z : permutedExtendedTube n,
      G (E.embed z) = (fun _ => (0 : ℂ)) (E.embed z) := fun z => by
    dsimp [G]
    rw [E.proj_embed z, hF_eq z]
    change Q z.1 * (Q z.1)⁻¹ - 1 = 0
    rw [mul_inv_cancel₀ (hQ_ne z.1 z.2), sub_self]
  intro p hQp
  have hGp := riemannDomain_identity_of_embed E hG_hol
    (isHolomorphicOnRiemannDomain_const E.domain 0) hG_zero p
  dsimp [G, Q] at hGp
  rw [hQp, zero_mul, zero_sub] at hGp
  exact one_ne_zero (neg_eq_zero.mp hGp)

theorem riemannHolomorphicExtension_ge_three_subtuple_mem_kw58Domain3
    {n : ℕ} (hn : 3 ≤ n)
    (E : RiemannHolomorphicExtension (permutedExtendedTube n))
    (p : E.domain.carrier) :
    invariantMap3 (E.domain.proj p ∘ Fin.castLE hn) ∈ kw58Domain3 := by
  let := E.domain.top
  let := E.domain.conn
  let ψ : E.domain.carrier → Fin 3 → ℂ :=
    fun q => invariantMap3 (E.domain.proj q ∘ Fin.castLE hn)
  have hψ_cont : Continuous ψ :=
    continuous_invariantMap3.comp
      ((subtupleCLM hn).continuous.comp E.domain.isLocalHomeomorph.continuous)
  have hψ_safe : ψ '' Set.univ ⊆ kw58SafeOpenSet3 := by
    rintro _ ⟨q, _, rfl⟩
    refine ⟨(mem_pairwiseCutDomain_three_iff _).mp
        (pairwiseCutDomain_comp_injective (Fin.castLE_injective hn)
          (riemannExtension_ge_three_proj_mem_pairwiseCutDomain n E q)),
      fun R hR => ?_⟩
    exact ⟨riemannExtension_ge_three_pullback_ne_zero hn E (kw58FPrimePlus_differentiableOn hR)
        (fun W hW => kw58FPrimePlus_ne_zero_of_mem_invariantPermutedTube3 hR hW) q,
      riemannExtension_ge_three_pullback_ne_zero hn E (kw58FPrimeMinus_differentiableOn hR)
        (fun W hW => kw58FPrimeMinus_ne_zero_of_mem_invariantPermutedTube3 hR hW) q,
      riemannExtension_ge_three_pullback_ne_zero hn E
        (kw58MixedPlus_differentiableOn 0 1 2 hR)
        (fun W hW => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q,
      riemannExtension_ge_three_pullback_ne_zero hn E
        (kw58MixedMinus_differentiableOn 0 1 2 hR)
        (fun W hW => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q,
      riemannExtension_ge_three_pullback_ne_zero hn E
        (kw58MixedPlus_differentiableOn 1 2 0 hR)
        (fun W hW => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q,
      riemannExtension_ge_three_pullback_ne_zero hn E
        (kw58MixedMinus_differentiableOn 1 2 0 hR)
        (fun W hW => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q,
      riemannExtension_ge_three_pullback_ne_zero hn E
        (kw58MixedPlus_differentiableOn 2 0 1 hR)
        (fun W hW => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q,
      riemannExtension_ge_three_pullback_ne_zero hn E
        (kw58MixedMinus_differentiableOn 2 0 1 hR)
        (fun W hW => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q⟩
  obtain ⟨z₀, hz₀⟩ := (isConnected_permutedExtendedTube n).nonempty
  have hbase_kw : ψ (E.embed ⟨z₀, hz₀⟩) ∈ kw58Domain3 := by
    dsimp [ψ]
    rw [E.proj_embed ⟨z₀, hz₀⟩]
    exact invariantPermutedTube3_subset_kw58Domain3
      ⟨z₀ ∘ Fin.castLE hn, permutedExtendedTube_comp_injective (Fin.castLE_injective hn) hz₀, rfl⟩
  have hcc : kw58Domain3 = connectedComponentIn kw58SafeOpenSet3 (ψ (E.embed ⟨z₀, hz₀⟩)) :=
    connectedComponentIn_eq hbase_kw
  rw [hcc]
  exact (isPreconnected_univ.image ψ hψ_cont.continuousOn).subset_connectedComponentIn
    ⟨E.embed ⟨z₀, hz₀⟩, Set.mem_univ _, rfl⟩ hψ_safe ⟨p, Set.mem_univ p, rfl⟩

private def excludedW0 : Fin 3 → ℂ :=
  fun _ => -Complex.exp (((11 * Real.pi / 12 : ℝ) : ℂ) * Complex.I)

private lemma arg_pos_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < z.arg ∧ z.arg < Real.pi := by
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
  have hlt : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hslit)
  have hpos : 0 < z.arg := by
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hneg | hzero
    · exact not_lt_of_gt hz (Complex.arg_neg_iff.mp hneg)
    · exact hz.ne' (Complex.arg_eq_zero_iff.mp hzero).2
  exact ⟨hpos, hlt⟩

private lemma excludedW0_notMem_kw58Domain3 : excludedW0 ∉ kw58Domain3 := by
  have h_iff := m2_track4_exactKW58Outer.2.2.2.2.2.2.1 1 one_pos (11 * Real.pi / 12)
    (by positivity) (by linarith [Real.pi_pos])
  have h_eq : (fun _ : Fin 3 => -(((1 : ℝ) : ℂ) * Complex.exp (((11 * Real.pi / 12 : ℝ) : ℂ) *
      Complex.I))) = excludedW0 := by
    ext k; simp [excludedW0]
  rw [h_eq] at h_iff
  rw [h_iff]
  linarith [Real.pi_pos]

private lemma excludedW0_mem_kw58SafeOpenSet3 : excludedW0 ∈ kw58SafeOpenSet3 := by
  let θ : ℝ := 11 * Real.pi / 12
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by dsimp [θ]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_eq : u = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I :=
    Complex.exp_ofReal_mul_I θ
  have hu_im : u.im = Real.sin θ := by
    rw [hu_eq]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hu_arg : u.arg = θ := by
    dsimp [u]
    rw [Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  have hW_eq : ∀ k : Fin 3, excludedW0 k = -u := fun _ => rfl
  have hcut : excludedW0 ∈ invariantCutDomain3 := fun k => by
    rw [hW_eq k, notMem_nonnegRealRay_iff_neg_mem_slitPlane, neg_neg]
    exact Complex.mem_slitPlane_iff.mpr (Or.inr (by rw [hu_im]; exact hsin_pos.ne'))
  refine ⟨hcut, fun R hR => ?_⟩
  have hR_im : ∀ k : Fin 3, 0 < ((R : ℂ) - excludedW0 k).im := fun k => by
    rw [hW_eq k]
    simp only [sub_neg_eq_add, Complex.add_im, Complex.ofReal_im, zero_add, hu_im]
    exact hsin_pos
  have hR_ne : ∀ k : Fin 3, (R : ℂ) - excludedW0 k ≠ 0 := fun k h => by
    have hi := hR_im k
    rw [h, Complex.zero_im] at hi
    exact lt_irrefl 0 hi
  have hR_arg : ∀ k : Fin 3,
      0 < ((R : ℂ) - excludedW0 k).arg ∧ ((R : ℂ) - excludedW0 k).arg < Real.pi :=
    fun k => arg_pos_lt_pi_of_im_pos (hR_im k)
  have hlog_negW : ∀ k : Fin 3, (Complex.log (-excludedW0 k)).im = θ := fun k => by
    rw [hW_eq k, neg_neg, Complex.log_im]
    exact hu_arg
  have hlog_Rsub : ∀ k : Fin 3,
      0 < (Complex.log ((R : ℂ) - excludedW0 k)).im ∧
      (Complex.log ((R : ℂ) - excludedW0 k)).im < Real.pi := fun k => by
    rw [Complex.log_im]
    exact hR_arg k
  have hlog_R : (Complex.log (R : ℂ)).im = 0 := by
    rw [Complex.log_im]
    exact Complex.arg_ofReal_of_nonneg hR.le
  have hplus : kw58FPrimePlus R excludedW0 ≠ 0 := by
    intro h0
    have hexp := congrArg Complex.exp h0
    rw [Complex.exp_zero, kw58FPrimePlus, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one,
      Fin.sum_univ_three, Complex.exp_add, Complex.exp_add] at hexp
    have hterm : ∀ k : Fin 3,
        Complex.exp (Complex.log (-excludedW0 k) - Complex.log ((R : ℂ) - excludedW0 k)) =
          u / ((R : ℂ) + u) := fun k => by
      rw [Complex.exp_sub, Complex.exp_log (by rw [hW_eq k, neg_neg]; exact hu_ne),
        Complex.exp_log (hR_ne k), hW_eq k, neg_neg, sub_neg_eq_add]
    rw [hterm 0, hterm 1, hterm 2] at hexp
    have hRu_ne : (R : ℂ) + u ≠ 0 := by
      have h := hR_ne 0
      rwa [hW_eq 0, sub_neg_eq_add] at h
    have hcube : u ^ 3 = ((R : ℂ) + u) ^ 3 := by
      have h1 : (u / ((R : ℂ) + u)) ^ 3 = 1 := by
        calc (u / ((R : ℂ) + u)) ^ 3 =
              (u / ((R : ℂ) + u)) * ((u / ((R : ℂ) + u)) * (u / ((R : ℂ) + u))) := by ring
          _ = 1 := by rw [← hexp]; ring
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 hRu_ne)] at h1
      exact h1
    have halg : (R : ℂ) * u * (3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * u⁻¹) = 0 := by
      have hid : ((R : ℂ) + u) ^ 3 - u ^ 3 =
          (R : ℂ) * u * (3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * u⁻¹) := by
        field_simp [hu_ne]
        ring
      rw [← hid, ← hcube, sub_self]
    have hlin : 3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * u⁻¹ = 0 :=
      (mul_eq_zero.mp halg).resolve_left (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') hu_ne)
    have hu_inv : u⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      rw [← Complex.exp_neg]
      have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hneg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    have him0 : (3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * u⁻¹).im = 0 := by rw [hlin, Complex.zero_im]
    have him_eq : (3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * u⁻¹).im = (3 - R ^ 2) * Real.sin θ := by
      rw [hu_inv, hu_eq]
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him_eq] at him0
    have hR2 : R ^ 2 = 3 := by
      have h0 : 3 - R ^ 2 = 0 := (mul_eq_zero.mp him0).resolve_right hsin_pos.ne'
      linarith
    have hR_eq : R = Real.sqrt 3 := by rw [← hR2, Real.sqrt_sq hR.le]
    have hre0 : (3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * u⁻¹).re = 0 := by rw [hlin, Complex.zero_re]
    have hre_eq : (3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * u⁻¹).re =
        (3 + R ^ 2) * Real.cos θ + 3 * R := by
      rw [hu_inv, hu_eq]
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hre_eq, hR2, hR_eq] at hre0
    have hcos56 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
      have h56 : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
      rw [h56, Real.cos_pi_sub, Real.cos_pi_div_six]
    have hcos_eq : Real.cos θ = Real.cos (5 * Real.pi / 6) := by
      rw [hcos56]
      linarith
    have hθ_eq : θ = 5 * Real.pi / 6 :=
      Real.injOn_cos ⟨hθ_pos.le, hθ_lt.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_eq
    dsimp [θ] at hθ_eq
    linarith [Real.pi_pos]
  have hminus : kw58FPrimeMinus R excludedW0 ≠ 0 := by
    intro h0
    have him : (kw58FPrimeMinus R excludedW0).im = 0 := by rw [h0, Complex.zero_im]
    dsimp [kw58FPrimeMinus] at him
    rw [Fin.sum_univ_three] at him
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, Complex.re_ofNat, Complex.im_ofNat, zero_mul] at him
    have h0b := hlog_Rsub 0
    have h1b := hlog_Rsub 1
    have h2b := hlog_Rsub 2
    rw [hlog_negW 0, hlog_negW 1, hlog_negW 2] at him
    dsimp [θ] at him
    linarith [Real.pi_pos]
  have hmixPlus : ∀ i j k : Fin 3, kw58MixedPlus i j k R excludedW0 ≠ 0 := by
    intro i j k h0
    have him : (kw58MixedPlus i j k R excludedW0).im = 0 := by rw [h0, Complex.zero_im]
    dsimp [kw58MixedPlus] at him
    simp only [Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, Complex.re_ofNat, Complex.im_ofNat, zero_mul] at him
    rw [hlog_negW k, hlog_R] at him
    have hib := hlog_Rsub i
    have hjb := hlog_Rsub j
    dsimp [θ] at him
    linarith [Real.pi_pos]
  have hmixMinus : ∀ i j k : Fin 3, kw58MixedMinus i j k R excludedW0 ≠ 0 := by
    intro i j k h0
    have him : (kw58MixedMinus i j k R excludedW0).im = 0 := by rw [h0, Complex.zero_im]
    dsimp [kw58MixedMinus] at him
    simp only [Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      add_zero, Complex.re_ofNat, Complex.im_ofNat, zero_mul] at him
    rw [hlog_negW k, hlog_R] at him
    have hib := hlog_Rsub i
    have hjb := hlog_Rsub j
    dsimp [θ] at him
    linarith [Real.pi_pos]
  exact ⟨hplus, hminus, hmixPlus 0 1 2, hmixMinus 0 1 2,
    hmixPlus 1 2 0, hmixMinus 1 2 0, hmixPlus 2 0 1, hmixMinus 2 0 1⟩

private lemma exists_padded_excluded_point {n : ℕ} (hn : 3 ≤ n) :
    ∃ z₀ : Cfg n, z₀ ∈ pairwiseCutDomain n ∧
      invariantMap3 (z₀ ∘ Fin.castLE hn) = excludedW0 := by
  have hW0_cut : excludedW0 ∈ invariantCutDomain3 := excludedW0_mem_kw58SafeOpenSet3.1
  let z₃ : Cfg 3 := sectionMap3 excludedW0
  have hz₃_inv : invariantMap3 z₃ = excludedW0 := invariantMap3_sectionMap3 hW0_cut
  have hz₃_cut : z₃ ∈ pairwiseCutDomain 3 :=
    (mem_pairwiseCutDomain_three_iff z₃).mpr (by rw [hz₃_inv]; exact hW0_cut)
  let M : ℝ := 1 + ∑ i : Fin 3, ∑ μ : Fin 4, ‖z₃ i μ‖
  have hM_pos : 0 < M := by
    dsimp [M]
    have hsum : 0 ≤ ∑ i : Fin 3, ∑ μ : Fin 4, ‖z₃ i μ‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => norm_nonneg _
    linarith
  have hz₃_lt : ∀ (i : Fin 3) (μ : Fin 4), ‖z₃ i μ‖ < M := fun i μ => by
    have h1 : ‖z₃ i μ‖ ≤ ∑ ν : Fin 4, ‖z₃ i ν‖ :=
      Finset.single_le_sum (f := fun ν : Fin 4 => ‖z₃ i ν‖)
        (fun ν _ => norm_nonneg _) (Finset.mem_univ μ)
    have h2 : (∑ ν : Fin 4, ‖z₃ i ν‖) ≤ ∑ k : Fin 3, ∑ ν : Fin 4, ‖z₃ k ν‖ :=
      Finset.single_le_sum (f := fun k : Fin 3 => ∑ ν : Fin 4, ‖z₃ k ν‖)
        (fun k _ => Finset.sum_nonneg fun ν _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp [M]
    linarith
  let z₀ : Cfg n := fun i μ =>
    if hi : i.val < 3 then z₃ ⟨i.val, hi⟩ μ
    else if μ = 1 then ((4 * M + 10 * (i.val : ℝ) : ℝ) : ℂ) else 0
  have hcross : ∀ (i j : Fin n) (hi : i.val < 3) (hj : ¬ j.val < 3),
      (complexMinkowskiSq (z₀ i - z₀ j)).re < 0 := by
    intro i j hi hj
    let i' : Fin 3 := ⟨i.val, hi⟩
    let Rj : ℝ := 4 * M + 10 * (j.val : ℝ)
    have hRj_ge : 4 * M ≤ Rj := by
      have hj_nn : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg j.val
      dsimp [Rj]
      linarith
    have h0_lt : ‖z₃ i' 0‖ < M := hz₃_lt i' 0
    have h1_lt : ‖z₃ i' 1‖ < M := hz₃_lt i' 1
    have h2_lt : ‖z₃ i' 2‖ < M := hz₃_lt i' 2
    have h3_lt : ‖z₃ i' 3‖ < M := hz₃_lt i' 3
    have hre0 : |(z₃ i' 0).re| < M := (Complex.abs_re_le_norm _).trans_lt h0_lt
    have him2 : |(z₃ i' 2).im| < M := (Complex.abs_im_le_norm _).trans_lt h2_lt
    have him3 : |(z₃ i' 3).im| < M := (Complex.abs_im_le_norm _).trans_lt h3_lt
    have hre1 : |(z₃ i' 1).re| < M := (Complex.abs_re_le_norm _).trans_lt h1_lt
    have him1 : |(z₃ i' 1).im| < M := (Complex.abs_im_le_norm _).trans_lt h1_lt
    have hd0 : (z₀ i - z₀ j) 0 = z₃ i' 0 := by simp [z₀, hi, hj, i']
    have hd1 : (z₀ i - z₀ j) 1 = z₃ i' 1 - (Rj : ℂ) := by simp [z₀, hi, hj, i', Rj]
    have hd2 : (z₀ i - z₀ j) 2 = z₃ i' 2 := by simp [z₀, hi, hj, i']
    have hd3 : (z₀ i - z₀ j) 3 = z₃ i' 3 := by simp [z₀, hi, hj, i']
    rw [complexMinkowskiSq_explicit, hd0, hd1, hd2, hd3]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
      sq, Complex.mul_re]
    have hre1_neg : (z₃ i' 1).re - Rj < -(3 * M) := by
      linarith [(abs_lt.mp hre1).2, hRj_ge]
    have hsq0 : (z₃ i' 0).re * (z₃ i' 0).re < M * M := by nlinarith [abs_lt.mp hre0, hM_pos]
    have hsq2 : (z₃ i' 2).im * (z₃ i' 2).im < M * M := by nlinarith [abs_lt.mp him2, hM_pos]
    have hsq3 : (z₃ i' 3).im * (z₃ i' 3).im < M * M := by nlinarith [abs_lt.mp him3, hM_pos]
    have hsq1_re : 9 * (M * M) < ((z₃ i' 1).re - Rj) * ((z₃ i' 1).re - Rj) := by
      nlinarith [hre1_neg, hM_pos]
    have hsq1_im : (z₃ i' 1).im * (z₃ i' 1).im < M * M := by nlinarith [abs_lt.mp him1, hM_pos]
    nlinarith [sq_nonneg (z₃ i' 0).im, sq_nonneg (z₃ i' 2).re, sq_nonneg (z₃ i' 3).re]
  have hz₀_cut : z₀ ∈ pairwiseCutDomain n := by
    intro i j hij
    by_cases hi : i.val < 3
    · by_cases hj : j.val < 3
      · have hij' : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := fun h =>
          hij (Fin.ext (congrArg (fun k : Fin 3 => k.val) h))
        have hzi : z₀ i = z₃ ⟨i.val, hi⟩ := by ext μ; simp [z₀, hi]
        have hzj : z₀ j = z₃ ⟨j.val, hj⟩ := by ext μ; simp [z₀, hj]
        rw [hzi, hzj]
        exact hz₃_cut ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij'
      · intro hmem
        have hlt := hcross i j hi hj
        linarith [hmem.2]
    · by_cases hj : j.val < 3
      · intro hmem
        have hlt := hcross j i hj hi
        have h_eq : complexMinkowskiSq (z₀ i - z₀ j) = complexMinkowskiSq (z₀ j - z₀ i) := by
          rw [← neg_sub (z₀ j) (z₀ i), complexMinkowskiSq_neg]
        rw [h_eq] at hmem
        linarith [hmem.2]
      · intro hmem
        have hne : (i.val : ℝ) ≠ (j.val : ℝ) := by exact_mod_cast Fin.val_ne_of_ne hij
        have hd0 : (z₀ i - z₀ j) 0 = 0 := by simp [z₀, hi, hj]
        have hd2 : (z₀ i - z₀ j) 2 = 0 := by simp [z₀, hi, hj]
        have hd3 : (z₀ i - z₀ j) 3 = 0 := by simp [z₀, hi, hj]
        have hd1 : (z₀ i - z₀ j) 1 = ((10 * ((i.val : ℝ) - (j.val : ℝ)) : ℝ) : ℂ) := by
          simp only [Pi.sub_apply, z₀, dite_eq_right hi, dite_eq_right hj, ↓reduceIte]
          push_cast
          ring
        have hsq : complexMinkowskiSq (z₀ i - z₀ j) =
            ((-(10 * ((i.val : ℝ) - (j.val : ℝ))) ^ 2 : ℝ) : ℂ) := by
          rw [complexMinkowskiSq_explicit, hd0, hd1, hd2, hd3]
          push_cast
          ring
        have hre : (complexMinkowskiSq (z₀ i - z₀ j)).re < 0 := by
          rw [hsq, Complex.ofReal_re]
          have hpos : 0 < ((i.val : ℝ) - (j.val : ℝ)) ^ 2 :=
            sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
          nlinarith
        linarith [hmem.2]
  have hz₀_cast : z₀ ∘ Fin.castLE hn = z₃ := by
    ext i μ
    change z₀ ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ μ = z₃ i μ
    simp [z₀, i.isLt]
  exact ⟨z₀, hz₀_cut, by rw [hz₀_cast, hz₃_inv]⟩

theorem exists_open_excluded_region_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ U : Set (Cfg n), IsOpen U ∧ U.Nonempty ∧ U ⊆ pairwiseCutDomain n ∧
      ∀ E : RiemannHolomorphicExtension (permutedExtendedTube n),
        Disjoint (E.domain.proj '' Set.univ) U := by
  obtain ⟨r, hr, hr_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_kw58SafeOpenSet3 excludedW0 excludedW0_mem_kw58SafeOpenSet3
  have hdisj : Disjoint kw58Domain3 (Metric.ball excludedW0 r) := by
    rw [Set.disjoint_iff]
    intro W ⟨hW_kw, hW_ball⟩
    have hcc : kw58Domain3 = connectedComponentIn kw58SafeOpenSet3 W :=
      connectedComponentIn_eq hW_kw
    have hW0_in : excludedW0 ∈ kw58Domain3 := by
      rw [hcc]
      exact (convex_ball excludedW0 r).isPreconnected.subset_connectedComponentIn
        hW_ball hr_sub (Metric.mem_ball_self hr)
    exact excludedW0_notMem_kw58Domain3 hW0_in
  obtain ⟨z₀, hz₀_cut, hz₀_inv⟩ := exists_padded_excluded_point hn
  let U : Set (Cfg n) :=
    pairwiseCutDomain n ∩
      (fun z : Cfg n => invariantMap3 (z ∘ Fin.castLE hn)) ⁻¹' Metric.ball excludedW0 r
  have hU_open : IsOpen U :=
    (isOpen_pairwiseCutDomain n).inter
      (Metric.isOpen_ball.preimage (continuous_invariantMap3.comp (subtupleCLM hn).continuous))
  have hz₀_U : z₀ ∈ U := ⟨hz₀_cut, by simp [hz₀_inv, Metric.mem_ball_self hr]⟩
  refine ⟨U, hU_open, ⟨z₀, hz₀_U⟩, Set.inter_subset_left, fun E => ?_⟩
  rw [Set.disjoint_iff]
  rintro _ ⟨⟨p, _, rfl⟩, _, hp_ball⟩
  exact Set.disjoint_iff.mp hdisj
    ⟨riemannHolomorphicExtension_ge_three_subtuple_mem_kw58Domain3 hn E p, hp_ball⟩

theorem riemannEnvelope_strictly_larger_than_closure_tube_of_ge_three
    {n : ℕ} (hn : 3 ≤ n)
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    ∃ p : H.domain.carrier, H.domain.proj p ∉ closure (permutedExtendedTube n) := by
  obtain ⟨Ω, zStar, hzStar_diff, _, hΩ_hol, _⟩ :=
    exists_proper_holomorphicExtension_permutedExtendedTube_of_ge_three hn
  obtain ⟨ι, _, hι_proj, _⟩ := (track1B_of_universal n H hUniv).2.2.1 Ω hΩ_hol
  refine ⟨ι ⟨zStar, hzStar_diff.1⟩, ?_⟩
  rw [hι_proj ⟨zStar, hzStar_diff.1⟩]
  exact hzStar_diff.2

theorem riemannEnvelope_proj_strictly_smaller_than_pairwiseCutDomain_of_ge_three
    {n : ℕ} (hn : 3 ≤ n)
    (E : RiemannHolomorphicExtension (permutedExtendedTube n)) :
    ∃ z ∈ pairwiseCutDomain n, z ∉ closure (E.domain.proj '' Set.univ) := by
  obtain ⟨U, hU_open, ⟨z₀, hz₀_U⟩, hU_cut, hU_disj⟩ :=
    exists_open_excluded_region_ge_three hn
  refine ⟨z₀, hU_cut hz₀_U, fun hcl => ?_⟩
  obtain ⟨w, hw_U, hw_img⟩ := mem_closure_iff_nhds.mp hcl U (hU_open.mem_nhds hz₀_U)
  exact Set.disjoint_iff.mp (hU_disj E) ⟨hw_img, hw_U⟩

private lemma connected_map_to_riemannDomain_eq_of_point {n : ℕ}
    {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (D : RiemannDomainCfg n) {φ ψ : X → D.carrier}
    (hφ_cont : @Continuous X D.carrier _ D.top φ)
    (hψ_cont : @Continuous X D.carrier _ D.top ψ)
    (h_proj : ∀ x : X, D.proj (φ x) = D.proj (ψ x))
    (h_pt : ∃ x₀ : X, φ x₀ = ψ x₀) :
    ∀ x : X, φ x = ψ x := by
  let := D.top
  let := D.t2
  let K : Set X := { x | φ x = ψ x }
  have hK_closed : IsClosed K := isClosed_eq hφ_cont hψ_cont
  have hK_open : IsOpen K := by
    rw [isOpen_iff_forall_mem_open]
    intro x hxK
    obtain ⟨e, hxe, he_eq⟩ := D.isLocalHomeomorph (φ x)
    have h_proj_eq : ∀ q, D.proj q = e q := fun q => congrFun he_eq q
    let U : Set X := φ ⁻¹' e.source ∩ ψ ⁻¹' e.source
    have hU_open : IsOpen U :=
      (e.open_source.preimage hφ_cont).inter (e.open_source.preimage hψ_cont)
    have hxU : x ∈ U := ⟨hxe, by change ψ x ∈ e.source; rw [← hxK]; exact hxe⟩
    refine ⟨U, fun y hyU => ?_, hU_open, hxU⟩
    have he_eq_y : e (φ y) = e (ψ y) := by
      rw [← h_proj_eq (φ y), ← h_proj_eq (ψ y), h_proj y]
    calc φ y = e.symm (e (φ y)) := (e.left_inv hyU.1).symm
      _ = e.symm (e (ψ y)) := by rw [he_eq_y]
      _ = ψ y := e.left_inv hyU.2
  have hK_univ : K = Set.univ := IsClopen.eq_univ ⟨hK_closed, hK_open⟩ h_pt
  intro x
  change x ∈ K
  rw [hK_univ]
  exact Set.mem_univ x

def riemannLiftTrans {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (c : Fin 4 → ℂ) : H.domain.carrier → H.domain.carrier :=
  Classical.choose ((track1B_of_universal n H hUniv).2.2.2.1 c)

def riemannLiftLorentz {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (Λ : SpecialSpecialComplexLorentzGroup) : H.domain.carrier → H.domain.carrier :=
  Classical.choose ((track1B_of_universal n H hUniv).2.2.2.2.1 Λ)

def riemannLiftPerm {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π : Equiv.Perm (Fin n)) : H.domain.carrier → H.domain.carrier :=
  Classical.choose ((track1B_of_universal n H hUniv).2.2.2.2.2 π)

lemma riemannLiftTrans_continuous {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) (c : Fin 4 → ℂ) :
    @Continuous _ _ H.domain.top H.domain.top (riemannLiftTrans H hUniv c) :=
  (Classical.choose_spec ((track1B_of_universal n H hUniv).2.2.2.1 c)).1

lemma riemannLiftTrans_proj {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) (c : Fin 4 → ℂ)
    (p : H.domain.carrier) :
    H.domain.proj (riemannLiftTrans H hUniv c p) = fun i => H.domain.proj p i + c :=
  (Classical.choose_spec ((track1B_of_universal n H hUniv).2.2.2.1 c)).2.1 p

lemma riemannLiftTrans_embed {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) (c : Fin 4 → ℂ)
    (z : permutedExtendedTube n) :
    riemannLiftTrans H hUniv c (H.embed z) =
      H.embed ⟨fun i => z.1 i + c, permutedExtendedTube_add_const n c z.2⟩ :=
  (Classical.choose_spec ((track1B_of_universal n H hUniv).2.2.2.1 c)).2.2 z

lemma riemannLiftLorentz_continuous {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (Λ : SpecialSpecialComplexLorentzGroup) :
    @Continuous _ _ H.domain.top H.domain.top (riemannLiftLorentz H hUniv Λ) :=
  (Classical.choose_spec ((track1B_of_universal n H hUniv).2.2.2.2.1 Λ)).1

lemma riemannLiftLorentz_proj {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (Λ : SpecialSpecialComplexLorentzGroup) (p : H.domain.carrier) :
    H.domain.proj (riemannLiftLorentz H hUniv Λ p) = Λ • H.domain.proj p :=
  (Classical.choose_spec ((track1B_of_universal n H hUniv).2.2.2.2.1 Λ)).2.1 p

lemma riemannLiftLorentz_embed {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (Λ : SpecialSpecialComplexLorentzGroup) (z : permutedExtendedTube n) :
    riemannLiftLorentz H hUniv Λ (H.embed z) =
      H.embed ⟨Λ • z.1, permutedExtendedTube_lorentz_invariant n Λ z.2⟩ :=
  (Classical.choose_spec ((track1B_of_universal n H hUniv).2.2.2.2.1 Λ)).2.2 z

lemma riemannLiftPerm_continuous {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π : Equiv.Perm (Fin n)) :
    @Continuous _ _ H.domain.top H.domain.top (riemannLiftPerm H hUniv π) :=
  (Classical.choose_spec ((track1B_of_universal n H hUniv).2.2.2.2.2 π)).1

lemma riemannLiftPerm_proj {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π : Equiv.Perm (Fin n)) (p : H.domain.carrier) :
    H.domain.proj (riemannLiftPerm H hUniv π p) = H.domain.proj p ∘ π :=
  (Classical.choose_spec ((track1B_of_universal n H hUniv).2.2.2.2.2 π)).2.1 p

lemma riemannLiftPerm_embed {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π : Equiv.Perm (Fin n)) (z : permutedExtendedTube n) :
    riemannLiftPerm H hUniv π (H.embed z) =
      H.embed ⟨z.1 ∘ π, permutedExtendedTube_perm_invariant n π z.2⟩ :=
  (Classical.choose_spec ((track1B_of_universal n H hUniv).2.2.2.2.2 π)).2.2 z

theorem riemannLiftTrans_unique {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (c : Fin 4 → ℂ) (τ : H.domain.carrier → H.domain.carrier)
    (hτ_cont : @Continuous _ _ H.domain.top H.domain.top τ)
    (hτ_proj : ∀ p : H.domain.carrier, H.domain.proj (τ p) = fun i => H.domain.proj p i + c)
    (hτ_pt : τ (H.embed (sheafBasePt n)) =
      H.embed ⟨fun i => (sheafBasePt n).1 i + c,
        permutedExtendedTube_add_const n c (sheafBasePt n).2⟩) :
    ∀ p : H.domain.carrier, τ p = riemannLiftTrans H hUniv c p := by
  let := H.domain.top
  let := H.domain.conn
  exact connected_map_to_riemannDomain_eq_of_point H.domain hτ_cont
    (riemannLiftTrans_continuous H hUniv c)
    (fun p => (hτ_proj p).trans (riemannLiftTrans_proj H hUniv c p).symm)
    ⟨H.embed (sheafBasePt n), hτ_pt.trans (riemannLiftTrans_embed H hUniv c (sheafBasePt n)).symm⟩

theorem riemannLiftLorentz_unique {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (Λ : SpecialSpecialComplexLorentzGroup) (ℓ : H.domain.carrier → H.domain.carrier)
    (hℓ_cont : @Continuous _ _ H.domain.top H.domain.top ℓ)
    (hℓ_proj : ∀ p : H.domain.carrier, H.domain.proj (ℓ p) = Λ • H.domain.proj p)
    (hℓ_pt : ℓ (H.embed (sheafBasePt n)) =
      H.embed ⟨Λ • (sheafBasePt n).1,
        permutedExtendedTube_lorentz_invariant n Λ (sheafBasePt n).2⟩) :
    ∀ p : H.domain.carrier, ℓ p = riemannLiftLorentz H hUniv Λ p := by
  let := H.domain.top
  let := H.domain.conn
  exact connected_map_to_riemannDomain_eq_of_point H.domain hℓ_cont
    (riemannLiftLorentz_continuous H hUniv Λ)
    (fun p => (hℓ_proj p).trans (riemannLiftLorentz_proj H hUniv Λ p).symm)
    ⟨H.embed (sheafBasePt n),
      hℓ_pt.trans (riemannLiftLorentz_embed H hUniv Λ (sheafBasePt n)).symm⟩

theorem riemannLiftPerm_unique {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π : Equiv.Perm (Fin n)) (σ : H.domain.carrier → H.domain.carrier)
    (hσ_cont : @Continuous _ _ H.domain.top H.domain.top σ)
    (hσ_proj : ∀ p : H.domain.carrier, H.domain.proj (σ p) = H.domain.proj p ∘ π)
    (hσ_pt : σ (H.embed (sheafBasePt n)) =
      H.embed ⟨(sheafBasePt n).1 ∘ π,
        permutedExtendedTube_perm_invariant n π (sheafBasePt n).2⟩) :
    ∀ p : H.domain.carrier, σ p = riemannLiftPerm H hUniv π p := by
  let := H.domain.top
  let := H.domain.conn
  exact connected_map_to_riemannDomain_eq_of_point H.domain hσ_cont
    (riemannLiftPerm_continuous H hUniv π)
    (fun p => (hσ_proj p).trans (riemannLiftPerm_proj H hUniv π p).symm)
    ⟨H.embed (sheafBasePt n), hσ_pt.trans (riemannLiftPerm_embed H hUniv π (sheafBasePt n)).symm⟩

theorem riemannLiftTrans_zero {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (p : H.domain.carrier) :
    riemannLiftTrans H hUniv 0 p = p := by
  let := H.domain.top
  symm
  refine riemannLiftTrans_unique H hUniv 0 id continuous_id (fun q => by ext i μ; simp) ?_ p
  exact congrArg H.embed (Subtype.ext (by ext i μ; simp))

theorem riemannLiftLorentz_one {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (p : H.domain.carrier) :
    riemannLiftLorentz H hUniv 1 p = p := by
  let := H.domain.top
  symm
  refine riemannLiftLorentz_unique H hUniv 1 id continuous_id (fun q => (one_smul _ _).symm) ?_ p
  exact congrArg H.embed (Subtype.ext (one_smul _ _).symm)

theorem riemannLiftPerm_one {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (p : H.domain.carrier) :
    riemannLiftPerm H hUniv 1 p = p := by
  let := H.domain.top
  symm
  refine riemannLiftPerm_unique H hUniv 1 id continuous_id (fun q => rfl) rfl p

theorem riemannLiftTrans_add {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (c₁ c₂ : Fin 4 → ℂ) (p : H.domain.carrier) :
    riemannLiftTrans H hUniv c₁ (riemannLiftTrans H hUniv c₂ p) =
      riemannLiftTrans H hUniv (c₁ + c₂) p := by
  let := H.domain.top
  refine riemannLiftTrans_unique H hUniv (c₁ + c₂)
    (fun q => riemannLiftTrans H hUniv c₁ (riemannLiftTrans H hUniv c₂ q))
    ((riemannLiftTrans_continuous H hUniv c₁).comp (riemannLiftTrans_continuous H hUniv c₂))
    (fun q => by
      rw [riemannLiftTrans_proj, riemannLiftTrans_proj]
      ext i μ
      simp only [Pi.add_apply]
      ring)
    ?_ p
  rw [riemannLiftTrans_embed, riemannLiftTrans_embed]
  exact congrArg H.embed (Subtype.ext (by ext i μ; simp only [Pi.add_apply]; ring))

theorem riemannLiftLorentz_mul {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (Λ₁ Λ₂ : SpecialSpecialComplexLorentzGroup) (p : H.domain.carrier) :
    riemannLiftLorentz H hUniv Λ₁ (riemannLiftLorentz H hUniv Λ₂ p) =
      riemannLiftLorentz H hUniv (Λ₁ * Λ₂) p := by
  let := H.domain.top
  refine riemannLiftLorentz_unique H hUniv (Λ₁ * Λ₂)
    (fun q => riemannLiftLorentz H hUniv Λ₁ (riemannLiftLorentz H hUniv Λ₂ q))
    ((riemannLiftLorentz_continuous H hUniv Λ₁).comp (riemannLiftLorentz_continuous H hUniv Λ₂))
    (fun q => by
      rw [riemannLiftLorentz_proj, riemannLiftLorentz_proj]
      exact (mul_smul Λ₁ Λ₂ (H.domain.proj q)).symm)
    ?_ p
  rw [riemannLiftLorentz_embed, riemannLiftLorentz_embed]
  exact congrArg H.embed (Subtype.ext (mul_smul Λ₁ Λ₂ (sheafBasePt n).1).symm)

theorem riemannLiftPerm_mul {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π₁ π₂ : Equiv.Perm (Fin n)) (p : H.domain.carrier) :
    riemannLiftPerm H hUniv π₂ (riemannLiftPerm H hUniv π₁ p) =
      riemannLiftPerm H hUniv (π₁ * π₂) p := by
  let := H.domain.top
  refine riemannLiftPerm_unique H hUniv (π₁ * π₂)
    (fun q => riemannLiftPerm H hUniv π₂ (riemannLiftPerm H hUniv π₁ q))
    ((riemannLiftPerm_continuous H hUniv π₂).comp (riemannLiftPerm_continuous H hUniv π₁))
    (fun q => by
      rw [riemannLiftPerm_proj, riemannLiftPerm_proj]
      ext i μ
      rfl)
    ?_ p
  rw [riemannLiftPerm_embed, riemannLiftPerm_embed]
  rfl

private lemma lorentz_smul_add_const {n : ℕ} (Λ : SpecialSpecialComplexLorentzGroup)
    (z : Cfg n) (c : Fin 4 → ℂ) :
    (Λ • fun i => z i + c) = fun i => (Λ • z) i + (Λ • c) := by
  ext i μ
  change (Λ.val.val.mulVec (z i + c)) μ = (Λ.val.val.mulVec (z i)) μ + (Λ.val.val.mulVec c) μ
  rw [Matrix.mulVec_add, Pi.add_apply]

theorem riemannLiftLorentz_trans_semidirect {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (Λ : SpecialSpecialComplexLorentzGroup) (c : Fin 4 → ℂ) (p : H.domain.carrier) :
    riemannLiftLorentz H hUniv Λ (riemannLiftTrans H hUniv c p) =
      riemannLiftTrans H hUniv (Λ • c) (riemannLiftLorentz H hUniv Λ p) := by
  let := H.domain.top
  let := H.domain.conn
  refine connected_map_to_riemannDomain_eq_of_point H.domain
    (φ := fun q => riemannLiftLorentz H hUniv Λ (riemannLiftTrans H hUniv c q))
    (ψ := fun q => riemannLiftTrans H hUniv (Λ • c) (riemannLiftLorentz H hUniv Λ q))
    ((riemannLiftLorentz_continuous H hUniv Λ).comp (riemannLiftTrans_continuous H hUniv c))
    ((riemannLiftTrans_continuous H hUniv (Λ • c)).comp (riemannLiftLorentz_continuous H hUniv Λ))
    (fun q => by
      rw [riemannLiftLorentz_proj, riemannLiftTrans_proj, riemannLiftTrans_proj,
        riemannLiftLorentz_proj, lorentz_smul_add_const])
    ⟨H.embed (sheafBasePt n), ?_⟩ p
  rw [riemannLiftTrans_embed, riemannLiftLorentz_embed,
    riemannLiftLorentz_embed, riemannLiftTrans_embed]
  exact congrArg H.embed (Subtype.ext (lorentz_smul_add_const Λ (sheafBasePt n).1 c))

theorem riemannLiftPerm_trans_comm {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π : Equiv.Perm (Fin n)) (c : Fin 4 → ℂ) (p : H.domain.carrier) :
    riemannLiftPerm H hUniv π (riemannLiftTrans H hUniv c p) =
      riemannLiftTrans H hUniv c (riemannLiftPerm H hUniv π p) := by
  let := H.domain.top
  let := H.domain.conn
  refine connected_map_to_riemannDomain_eq_of_point H.domain
    (φ := fun q => riemannLiftPerm H hUniv π (riemannLiftTrans H hUniv c q))
    (ψ := fun q => riemannLiftTrans H hUniv c (riemannLiftPerm H hUniv π q))
    ((riemannLiftPerm_continuous H hUniv π).comp (riemannLiftTrans_continuous H hUniv c))
    ((riemannLiftTrans_continuous H hUniv c).comp (riemannLiftPerm_continuous H hUniv π))
    (fun q => by
      rw [riemannLiftPerm_proj, riemannLiftTrans_proj, riemannLiftTrans_proj, riemannLiftPerm_proj]
      ext i μ
      rfl)
    ⟨H.embed (sheafBasePt n), ?_⟩ p
  rw [riemannLiftTrans_embed, riemannLiftPerm_embed,
    riemannLiftPerm_embed, riemannLiftTrans_embed]
  rfl

theorem riemannLiftPerm_lorentz_comm {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π : Equiv.Perm (Fin n)) (Λ : SpecialSpecialComplexLorentzGroup) (p : H.domain.carrier) :
    riemannLiftPerm H hUniv π (riemannLiftLorentz H hUniv Λ p) =
      riemannLiftLorentz H hUniv Λ (riemannLiftPerm H hUniv π p) := by
  let := H.domain.top
  let := H.domain.conn
  refine connected_map_to_riemannDomain_eq_of_point H.domain
    (φ := fun q => riemannLiftPerm H hUniv π (riemannLiftLorentz H hUniv Λ q))
    (ψ := fun q => riemannLiftLorentz H hUniv Λ (riemannLiftPerm H hUniv π q))
    ((riemannLiftPerm_continuous H hUniv π).comp (riemannLiftLorentz_continuous H hUniv Λ))
    ((riemannLiftLorentz_continuous H hUniv Λ).comp (riemannLiftPerm_continuous H hUniv π))
    (fun q => by
      rw [riemannLiftPerm_proj, riemannLiftLorentz_proj,
        riemannLiftLorentz_proj, riemannLiftPerm_proj]
      ext i μ
      rfl)
    ⟨H.embed (sheafBasePt n), ?_⟩ p
  rw [riemannLiftLorentz_embed, riemannLiftPerm_embed,
    riemannLiftPerm_embed, riemannLiftLorentz_embed]
  rfl

def riemannLiftTransHomeo {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (c : Fin 4 → ℂ) : @Homeomorph H.domain.carrier H.domain.carrier H.domain.top H.domain.top :=
  letI := H.domain.top
  { toFun := riemannLiftTrans H hUniv c
    invFun := riemannLiftTrans H hUniv (-c)
    left_inv := fun p => by
      rw [riemannLiftTrans_add, neg_add_cancel, riemannLiftTrans_zero]
    right_inv := fun p => by
      rw [riemannLiftTrans_add, add_neg_cancel, riemannLiftTrans_zero]
    continuous_toFun := riemannLiftTrans_continuous H hUniv c
    continuous_invFun := riemannLiftTrans_continuous H hUniv (-c) }

def riemannLiftLorentzHomeo {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (Λ : SpecialSpecialComplexLorentzGroup) :
    @Homeomorph H.domain.carrier H.domain.carrier H.domain.top H.domain.top :=
  letI := H.domain.top
  { toFun := riemannLiftLorentz H hUniv Λ
    invFun := riemannLiftLorentz H hUniv Λ⁻¹
    left_inv := fun p => by
      rw [riemannLiftLorentz_mul, inv_mul_cancel, riemannLiftLorentz_one]
    right_inv := fun p => by
      rw [riemannLiftLorentz_mul, mul_inv_cancel, riemannLiftLorentz_one]
    continuous_toFun := riemannLiftLorentz_continuous H hUniv Λ
    continuous_invFun := riemannLiftLorentz_continuous H hUniv Λ⁻¹ }

def riemannLiftPermHomeo {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π : Equiv.Perm (Fin n)) :
    @Homeomorph H.domain.carrier H.domain.carrier H.domain.top H.domain.top :=
  letI := H.domain.top
  { toFun := riemannLiftPerm H hUniv π
    invFun := riemannLiftPerm H hUniv π⁻¹
    left_inv := fun p => by
      rw [riemannLiftPerm_mul, mul_inv_cancel, riemannLiftPerm_one]
    right_inv := fun p => by
      rw [riemannLiftPerm_mul, inv_mul_cancel, riemannLiftPerm_one]
    continuous_toFun := riemannLiftPerm_continuous H hUniv π
    continuous_invFun := riemannLiftPerm_continuous H hUniv π⁻¹ }

def univalentRiemannDomain {n : ℕ} (D : Set (Cfg n))
    (hOpen : IsOpen D) (hConn : IsConnected D) : RiemannDomainCfg n where
  carrier := D
  top := inferInstance
  t2 := inferInstance
  conn := Subtype.connectedSpace hConn
  proj := Subtype.val
  isLocalHomeomorph := hOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph

def IsRiemannDomainOfHolomorphy {n : ℕ} (X : RiemannDomainCfg n) : Prop :=
  ∀ (Y : RiemannDomainCfg n) (φ : RiemannDomainMorphism X Y),
    (∀ f : X.carrier → ℂ, IsHolomorphicOnRiemannDomain X f →
      ∃ F : Y.carrier → ℂ, IsHolomorphicOnRiemannDomain Y F ∧
        ∀ p : X.carrier, F (φ.toFun p) = f p) →
    Function.Bijective φ.toFun

theorem isOpenMap_riemannDomainMorphism {n : ℕ} {X Y : RiemannDomainCfg n}
    (φ : RiemannDomainMorphism X Y) :
    @IsOpenMap _ _ X.top Y.top φ.toFun := by
  let := X.top
  let := Y.top
  intro U hU_open
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hxU, rfl⟩
  obtain ⟨eX, hx_src, heX_eq⟩ := X.isLocalHomeomorph x
  obtain ⟨eY, hy_src, heY_eq⟩ := Y.isLocalHomeomorph (φ.toFun x)
  have hX_eq : ∀ q, X.proj q = eX q := fun q => congrFun heX_eq q
  have hY_eq : ∀ q, Y.proj q = eY q := fun q => congrFun heY_eq q
  let V : Set X.carrier := U ∩ eX.source ∩ φ.toFun ⁻¹' eY.source
  have hV_open : IsOpen V :=
    (hU_open.inter eX.open_source).inter (eY.open_source.preimage φ.continuous_toFun)
  have hxV : x ∈ V := ⟨⟨hxU, hx_src⟩, hy_src⟩
  have hV_sub_src : V ⊆ eX.source := fun p hp => hp.1.2
  have heXV_open : IsOpen (eX '' V) := eX.isOpen_image_of_subset_source hV_open hV_sub_src
  have heXV_sub_tgt : eX '' V ⊆ eY.target := by
    rintro _ ⟨p, hpV, rfl⟩
    rw [← hX_eq p, ← φ.proj_comp p, hY_eq (φ.toFun p)]
    exact eY.map_source hpV.2
  have himg_open : IsOpen (eY.symm '' (eX '' V)) :=
    eY.isOpen_image_symm_of_subset_target heXV_open heXV_sub_tgt
  have himg_eq : eY.symm '' (eX '' V) = φ.toFun '' V := by
    ext q
    constructor
    · rintro ⟨_, ⟨p, hpV, rfl⟩, rfl⟩
      refine ⟨p, hpV, ?_⟩
      rw [← hX_eq p, ← φ.proj_comp p, hY_eq (φ.toFun p), eY.left_inv hpV.2]
    · rintro ⟨p, hpV, rfl⟩
      refine ⟨eX p, ⟨p, hpV, rfl⟩, ?_⟩
      rw [← hX_eq p, ← φ.proj_comp p, hY_eq (φ.toFun p), eY.left_inv hpV.2]
  rw [himg_eq] at himg_open
  exact ⟨φ.toFun '' V, Set.image_mono (fun p hp => hp.1.1), himg_open, ⟨x, hxV, rfl⟩⟩

private noncomputable def homeomorphOfBijectiveMorphism {n : ℕ} {X Y : RiemannDomainCfg n}
    (φ : RiemannDomainMorphism X Y) (hbij : Function.Bijective φ.toFun) :
    @Homeomorph X.carrier Y.carrier X.top Y.top :=
  letI := X.top
  letI := Y.top
  let e := Equiv.ofBijective φ.toFun hbij
  { toEquiv := e
    continuous_toFun := φ.continuous_toFun
    continuous_invFun := continuous_def.mpr fun U hU => by
      have himg : e.symm ⁻¹' U = φ.toFun '' U := by
        ext y
        constructor
        · intro hy
          exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
        · rintro ⟨x, hx, rfl⟩
          change e.symm (e x) ∈ U
          rwa [e.symm_apply_apply x]
      change IsOpen (e.symm ⁻¹' U)
      rw [himg]
      exact isOpenMap_riemannDomainMorphism φ U hU }

theorem riemannEnvelope_unique_iso {n : ℕ}
    (H₁ H₂ : RiemannHolomorphicExtension (permutedExtendedTube n))
    (h₁ : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H₁)
    (h₂ : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H₂) :
    ∃ (φ : RiemannDomainMorphism H₁.domain H₂.domain)
      (ψ : RiemannDomainMorphism H₂.domain H₁.domain),
      (∀ z : permutedExtendedTube n, φ.toFun (H₁.embed z) = H₂.embed z) ∧
      (∀ z : permutedExtendedTube n, ψ.toFun (H₂.embed z) = H₁.embed z) ∧
      (∀ φ' : RiemannDomainMorphism H₁.domain H₂.domain,
        (∀ z : permutedExtendedTube n, φ'.toFun (H₁.embed z) = H₂.embed z) →
        ∀ p : H₁.domain.carrier, φ'.toFun p = φ.toFun p) ∧
      (∀ ψ' : RiemannDomainMorphism H₂.domain H₁.domain,
        (∀ z : permutedExtendedTube n, ψ'.toFun (H₂.embed z) = H₁.embed z) →
        ∀ q : H₂.domain.carrier, ψ'.toFun q = ψ.toFun q) ∧
      (∀ p : H₁.domain.carrier, ψ.toFun (φ.toFun p) = p) ∧
      (∀ q : H₂.domain.carrier, φ.toFun (ψ.toFun q) = q) ∧
      Nonempty (@Homeomorph H₁.domain.carrier H₂.domain.carrier H₁.domain.top H₂.domain.top) := by
  let := H₁.domain.top
  let := H₂.domain.top
  obtain ⟨φ, hφ_emb, hφ_uniq⟩ := h₂ H₁
  obtain ⟨ψ, hψ_emb, hψ_uniq⟩ := h₁ H₂
  let ψφ : RiemannDomainMorphism H₁.domain H₁.domain :=
    { toFun := fun p => ψ.toFun (φ.toFun p)
      continuous_toFun := ψ.continuous_toFun.comp φ.continuous_toFun
      proj_comp := fun p => (ψ.proj_comp (φ.toFun p)).trans (φ.proj_comp p) }
  let id₁ : RiemannDomainMorphism H₁.domain H₁.domain :=
    { toFun := id
      continuous_toFun := continuous_id
      proj_comp := fun _ => rfl }
  have hleft : ∀ p : H₁.domain.carrier, ψ.toFun (φ.toFun p) = p :=
    riemannDomainMorphism_eq_of_point ψφ id₁
      ⟨H₁.embed (sheafBasePt n), by
        change ψ.toFun (φ.toFun (H₁.embed (sheafBasePt n))) = H₁.embed (sheafBasePt n)
        rw [hφ_emb, hψ_emb]⟩
  let φψ : RiemannDomainMorphism H₂.domain H₂.domain :=
    { toFun := fun q => φ.toFun (ψ.toFun q)
      continuous_toFun := φ.continuous_toFun.comp ψ.continuous_toFun
      proj_comp := fun q => (φ.proj_comp (ψ.toFun q)).trans (ψ.proj_comp q) }
  let id₂ : RiemannDomainMorphism H₂.domain H₂.domain :=
    { toFun := id
      continuous_toFun := continuous_id
      proj_comp := fun _ => rfl }
  have hright : ∀ q : H₂.domain.carrier, φ.toFun (ψ.toFun q) = q :=
    riemannDomainMorphism_eq_of_point φψ id₂
      ⟨H₂.embed (sheafBasePt n), by
        change φ.toFun (ψ.toFun (H₂.embed (sheafBasePt n))) = H₂.embed (sheafBasePt n)
        rw [hψ_emb, hφ_emb]⟩
  refine ⟨φ, ψ, hφ_emb, hψ_emb, hφ_uniq, hψ_uniq, hleft, hright, ⟨?_⟩⟩
  exact
    { toFun := φ.toFun
      invFun := ψ.toFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := φ.continuous_toFun
      continuous_invFun := ψ.continuous_toFun }

theorem isRiemannDomainOfHolomorphy_of_universal {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    IsRiemannDomainOfHolomorphy H.domain := by
  intro Y φ h_ext
  let := H.domain.top
  let := Y.top
  let EY : RiemannHolomorphicExtension (permutedExtendedTube n) :=
    { domain := Y
      embed := fun z => φ.toFun (H.embed z)
      continuous_embed := φ.continuous_toFun.comp H.continuous_embed
      proj_embed := fun z => (φ.proj_comp (H.embed z)).trans (H.proj_embed z)
      extends_all := fun f hf => by
        obtain ⟨F₀, hF₀_hol, hF₀_eq⟩ := H.extends_all f hf
        obtain ⟨F, hF_hol, hF_eq⟩ := h_ext F₀ hF₀_hol
        refine ⟨F, hF_hol, fun z => ?_⟩
        exact (hF_eq (H.embed z)).trans (hF₀_eq z) }
  obtain ⟨ψ, hψ_emb, _⟩ := hUniv EY
  let ψφ : RiemannDomainMorphism H.domain H.domain :=
    { toFun := fun p => ψ.toFun (φ.toFun p)
      continuous_toFun := ψ.continuous_toFun.comp φ.continuous_toFun
      proj_comp := fun p => (ψ.proj_comp (φ.toFun p)).trans (φ.proj_comp p) }
  let idH : RiemannDomainMorphism H.domain H.domain :=
    { toFun := id
      continuous_toFun := continuous_id
      proj_comp := fun _ => rfl }
  have hleft : ∀ p : H.domain.carrier, ψ.toFun (φ.toFun p) = p :=
    riemannDomainMorphism_eq_of_point ψφ idH
      ⟨H.embed (sheafBasePt n), hψ_emb (sheafBasePt n)⟩
  let φψ : RiemannDomainMorphism Y Y :=
    { toFun := fun q => φ.toFun (ψ.toFun q)
      continuous_toFun := φ.continuous_toFun.comp ψ.continuous_toFun
      proj_comp := fun q => (φ.proj_comp (ψ.toFun q)).trans (ψ.proj_comp q) }
  let idY : RiemannDomainMorphism Y Y :=
    { toFun := id
      continuous_toFun := continuous_id
      proj_comp := fun _ => rfl }
  have hright : ∀ q : Y.carrier, φ.toFun (ψ.toFun q) = q :=
    riemannDomainMorphism_eq_of_point φψ idY
      ⟨φ.toFun (H.embed (sheafBasePt n)), by
        change φ.toFun (ψ.toFun (φ.toFun (H.embed (sheafBasePt n)))) =
          φ.toFun (H.embed (sheafBasePt n))
        rw [hleft]⟩
  exact Function.bijective_iff_has_inverse.mpr ⟨ψ.toFun, hleft, hright⟩

theorem riemannEnvelope_univalent_of_le_two {n : ℕ} (hn : n ≤ 2)
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    (∀ p : H.domain.carrier, H.domain.proj p ∈ permutedExtendedTube n) ∧
    Function.Bijective H.embed ∧
    H.domain.proj '' Set.univ = permutedExtendedTube n ∧
    Nonempty (@Homeomorph (permutedExtendedTube n) H.domain.carrier _ H.domain.top) := by
  let := H.domain.top
  have hproj_mem : ∀ p : H.domain.carrier, H.domain.proj p ∈ permutedExtendedTube n := by
    intro p
    rcases Nat.lt_or_eq_of_le hn with hn1 | rfl
    · exact Set.eq_univ_iff_forall.mp
        (permutedExtendedTube_eq_univ_of_le_one (Nat.lt_succ_iff.mp hn1)) (H.domain.proj p)
    · exact permutedExtendedTube_two_eq_pairwiseCutDomain.symm.subset
        ((track1B_of_universal 2 H hUniv).1 p)
  let U := univalentRiemannDomain (permutedExtendedTube n)
    (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n)
  let := U.top
  let emb : RiemannDomainMorphism U H.domain :=
    { toFun := H.embed
      continuous_toFun := H.continuous_embed
      proj_comp := H.proj_embed }
  let inv : RiemannDomainMorphism H.domain U :=
    { toFun := fun p => ⟨H.domain.proj p, hproj_mem p⟩
      continuous_toFun := H.domain.isLocalHomeomorph.continuous.subtype_mk _
      proj_comp := fun _ => rfl }
  let emb_inv : RiemannDomainMorphism H.domain H.domain :=
    { toFun := fun p => emb.toFun (inv.toFun p)
      continuous_toFun := emb.continuous_toFun.comp inv.continuous_toFun
      proj_comp := fun p => (emb.proj_comp (inv.toFun p)).trans (inv.proj_comp p) }
  let idH : RiemannDomainMorphism H.domain H.domain :=
    { toFun := id
      continuous_toFun := continuous_id
      proj_comp := fun _ => rfl }
  have hright : ∀ p : H.domain.carrier, H.embed ⟨H.domain.proj p, hproj_mem p⟩ = p :=
    riemannDomainMorphism_eq_of_point emb_inv idH
      ⟨H.embed (sheafBasePt n), by
        change H.embed ⟨H.domain.proj (H.embed (sheafBasePt n)), _⟩ = H.embed (sheafBasePt n)
        exact congrArg H.embed (Subtype.ext (H.proj_embed (sheafBasePt n)))⟩
  have hleft : ∀ z : permutedExtendedTube n,
      (⟨H.domain.proj (H.embed z), hproj_mem (H.embed z)⟩ : permutedExtendedTube n) = z :=
    fun z => Subtype.ext (H.proj_embed z)
  have hbij : Function.Bijective H.embed :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun p => ⟨H.domain.proj p, hproj_mem p⟩, hleft, hright⟩
  have himg : H.domain.proj '' Set.univ = permutedExtendedTube n := by
    ext z
    constructor
    · rintro ⟨p, _, rfl⟩
      exact hproj_mem p
    · intro hz
      exact ⟨H.embed ⟨z, hz⟩, Set.mem_univ _, H.proj_embed ⟨z, hz⟩⟩
  refine ⟨hproj_mem, hbij, himg, ⟨?_⟩⟩
  exact homeomorphOfBijectiveMorphism emb hbij

theorem riemannEnvelope_embed_bijective_iff {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    Function.Bijective H.embed ↔ n ≤ 2 := by
  constructor
  · intro hbij
    by_contra hgt
    have hn : 3 ≤ n := Nat.lt_of_not_ge hgt
    obtain ⟨p, hp⟩ := riemannEnvelope_strictly_larger_than_closure_tube_of_ge_three hn H hUniv
    obtain ⟨z, hz⟩ := hbij.surjective p
    have hmem : H.domain.proj p ∈ closure (permutedExtendedTube n) := by
      rw [← hz, H.proj_embed z]
      exact subset_closure z.2
    exact hp hmem
  · intro hn
    exact (riemannEnvelope_univalent_of_le_two hn H hUniv).2.1

theorem riemannEnvelope_proj_image_eq_iff {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    H.domain.proj '' Set.univ = permutedExtendedTube n ↔ n ≤ 2 := by
  constructor
  · intro himg
    by_contra hgt
    have hn : 3 ≤ n := Nat.lt_of_not_ge hgt
    obtain ⟨p, hp⟩ := riemannEnvelope_strictly_larger_than_closure_tube_of_ge_three hn H hUniv
    have hmem : H.domain.proj p ∈ permutedExtendedTube n :=
      (Set.ext_iff.mp himg (H.domain.proj p)).mp ⟨p, Set.mem_univ p, rfl⟩
    exact hp (subset_closure hmem)
  · intro hn
    exact (riemannEnvelope_univalent_of_le_two hn H hUniv).2.2.1

theorem isRiemannDomainOfHolomorphy_univalent_permutedExtendedTube_iff (n : ℕ) :
    IsRiemannDomainOfHolomorphy
      (univalentRiemannDomain (permutedExtendedTube n)
        (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n)) ↔
    n ≤ 2 := by
  classical
  let D := univalentRiemannDomain (permutedExtendedTube n)
    (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n)
  let := D.top
  let := (sheafEnvelope n).domain.top
  constructor
  · intro hHol
    let φ : RiemannDomainMorphism D (sheafEnvelope n).domain :=
      { toFun := (sheafEnvelope n).embed
        continuous_toFun := (sheafEnvelope n).continuous_embed
        proj_comp := (sheafEnvelope n).proj_embed }
    have hbij : Function.Bijective (sheafEnvelope n).embed := by
      refine hHol (sheafEnvelope n).domain φ fun f hf => ?_
      let g : Cfg n → ℂ := fun z => if hz : z ∈ permutedExtendedTube n then f ⟨z, hz⟩ else 0
      have hg_diff : DifferentiableOn ℂ g (permutedExtendedTube n) := by
        intro z hz
        obtain ⟨U, hU_open, hzU, h, hh_an, hU_eq⟩ := hf ⟨z, hz⟩
        obtain ⟨V, hV_open, h_pre⟩ := isOpen_induced_iff.mp hU_open
        let W : Set (Cfg n) := V ∩ permutedExtendedTube n
        have hW_open : IsOpen W := hV_open.inter (isOpen_permutedExtendedTube n)
        have hzW : z ∈ W := ⟨by
          have : (⟨z, hz⟩ : permutedExtendedTube n) ∈ U := hzU
          rwa [← h_pre] at this, hz⟩
        have h_ev : g =ᶠ[𝓝 z] h := by
          refine Filter.eventually_of_mem (hW_open.mem_nhds hzW) ?_
          intro w ⟨hwV, hw_pet⟩
          have hwU : (⟨w, hw_pet⟩ : permutedExtendedTube n) ∈ U := by
            rw [← h_pre]
            exact hwV
          dsimp [g]
          rw [dite_eq_left hw_pet]
          exact hU_eq hwU
        exact (hh_an.differentiableAt.congr_of_eventuallyEq h_ev).differentiableWithinAt
      obtain ⟨F, hF_hol, hF_eq⟩ := (sheafEnvelope n).extends_all g hg_diff
      refine ⟨F, hF_hol, fun z => ?_⟩
      change F ((sheafEnvelope n).embed z) = f z
      rw [hF_eq z]
      dsimp [g]
      rw [dite_eq_left z.2]
      rfl
    exact (riemannEnvelope_embed_bijective_iff (sheafEnvelope n)
      (sheafEnvelope_isUniversal n)).mp hbij
  · intro hn
    obtain ⟨hproj, hbij, _, _⟩ :=
      riemannEnvelope_univalent_of_le_two hn (sheafEnvelope n) (sheafEnvelope_isUniversal n)
    let emb : RiemannDomainMorphism D (sheafEnvelope n).domain :=
      { toFun := (sheafEnvelope n).embed
        continuous_toFun := (sheafEnvelope n).continuous_embed
        proj_comp := (sheafEnvelope n).proj_embed }
    let inv : RiemannDomainMorphism (sheafEnvelope n).domain D :=
      { toFun := fun p => ⟨(sheafEnvelope n).domain.proj p, hproj p⟩
        continuous_toFun :=
          (sheafEnvelope n).domain.isLocalHomeomorph.continuous.subtype_mk _
        proj_comp := fun _ => rfl }
    have h_inv_emb : ∀ z : D.carrier, inv.toFun (emb.toFun z) = z :=
      fun z => Subtype.ext ((sheafEnvelope n).proj_embed z)
    have h_emb_inv : ∀ p : (sheafEnvelope n).domain.carrier, emb.toFun (inv.toFun p) = p := by
      let ψφ : RiemannDomainMorphism (sheafEnvelope n).domain (sheafEnvelope n).domain :=
        { toFun := fun p => emb.toFun (inv.toFun p)
          continuous_toFun := emb.continuous_toFun.comp inv.continuous_toFun
          proj_comp := fun p => (emb.proj_comp (inv.toFun p)).trans (inv.proj_comp p) }
      let idS : RiemannDomainMorphism (sheafEnvelope n).domain (sheafEnvelope n).domain :=
        { toFun := id
          continuous_toFun := continuous_id
          proj_comp := fun _ => rfl }
      exact riemannDomainMorphism_eq_of_point ψφ idS
        ⟨(sheafEnvelope n).embed (sheafBasePt n), by
          change (sheafEnvelope n).embed
            ⟨(sheafEnvelope n).domain.proj ((sheafEnvelope n).embed (sheafBasePt n)), _⟩ =
            (sheafEnvelope n).embed (sheafBasePt n)
          exact congrArg (sheafEnvelope n).embed
            (Subtype.ext ((sheafEnvelope n).proj_embed (sheafBasePt n)))⟩
    intro Y φ h_ext
    let := Y.top
    let φ' : RiemannDomainMorphism (sheafEnvelope n).domain Y :=
      { toFun := fun p => φ.toFun (inv.toFun p)
        continuous_toFun := φ.continuous_toFun.comp inv.continuous_toFun
        proj_comp := fun p => (φ.proj_comp (inv.toFun p)).trans (inv.proj_comp p) }
    have hφ'_bij : Function.Bijective φ'.toFun := by
      refine isRiemannDomainOfHolomorphy_of_universal (sheafEnvelope n)
        (sheafEnvelope_isUniversal n) Y φ' fun f hf => ?_
      let fD : D.carrier → ℂ := fun z => f (emb.toFun z)
      have hfD : IsHolomorphicOnRiemannDomain D fD := by
        intro z
        obtain ⟨U, hU_open, hzU, g, hg_an, hU_eq⟩ := hf (emb.toFun z)
        refine ⟨emb.toFun ⁻¹' U, hU_open.preimage emb.continuous_toFun, hzU, g, ?_, ?_⟩
        · rwa [← emb.proj_comp z]
        · intro w hw
          change f (emb.toFun w) = g (D.proj w)
          rw [← emb.proj_comp w]
          exact hU_eq hw
      obtain ⟨F, hF_hol, hF_eq⟩ := h_ext fD hfD
      refine ⟨F, hF_hol, fun p => ?_⟩
      change F (φ.toFun (inv.toFun p)) = f p
      rw [hF_eq (inv.toFun p)]
      dsimp [fD]
      rw [h_emb_inv p]
    have hφ_eq : φ.toFun = φ'.toFun ∘ emb.toFun := by
      ext z
      change φ.toFun z = φ.toFun (inv.toFun (emb.toFun z))
      rw [h_inv_emb z]
    rw [hφ_eq]
    exact hφ'_bij.comp hbij

def riemannSpacelikeEmbed {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    realPoincareSpacelikeDomain n → H.domain.carrier :=
  Classical.choose
    ((track1B_of_universal n H hUniv).2.2.1 (realPoincareSpacelikeDomain n)
      (isHolomorphicExtensionDomain_realPoincareSpacelikeDomain n))

lemma continuous_riemannSpacelikeEmbed {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    @Continuous _ _ _ H.domain.top (riemannSpacelikeEmbed H hUniv) :=
  (Classical.choose_spec
    ((track1B_of_universal n H hUniv).2.2.1 (realPoincareSpacelikeDomain n)
      (isHolomorphicExtensionDomain_realPoincareSpacelikeDomain n))).1

lemma riemannSpacelikeEmbed_proj {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (z : realPoincareSpacelikeDomain n) :
    H.domain.proj (riemannSpacelikeEmbed H hUniv z) = z.1 :=
  (Classical.choose_spec
    ((track1B_of_universal n H hUniv).2.2.1 (realPoincareSpacelikeDomain n)
      (isHolomorphicExtensionDomain_realPoincareSpacelikeDomain n))).2.1 z

lemma riemannSpacelikeEmbed_eq_embed {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (z : permutedExtendedTube n) (hz : z.1 ∈ realPoincareSpacelikeDomain n) :
    riemannSpacelikeEmbed H hUniv ⟨z.1, hz⟩ = H.embed z :=
  (Classical.choose_spec
    ((track1B_of_universal n H hUniv).2.2.1 (realPoincareSpacelikeDomain n)
      (isHolomorphicExtensionDomain_realPoincareSpacelikeDomain n))).2.2 z hz

theorem isOpenEmbedding_riemannSpacelikeEmbed {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    @Topology.IsOpenEmbedding (realPoincareSpacelikeDomain n) H.domain.carrier _ H.domain.top
      (riemannSpacelikeEmbed H hUniv) := by
  let := H.domain.top
  let Ω := univalentRiemannDomain (realPoincareSpacelikeDomain n)
    (isOpen_realPoincareSpacelikeDomain n) (isConnected_realPoincareSpacelikeDomain n)
  let φ : RiemannDomainMorphism Ω H.domain :=
    { toFun := riemannSpacelikeEmbed H hUniv
      continuous_toFun := continuous_riemannSpacelikeEmbed H hUniv
      proj_comp := riemannSpacelikeEmbed_proj H hUniv }
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_riemannSpacelikeEmbed H hUniv) ?_ (isOpenMap_riemannDomainMorphism φ)
  intro z₁ z₂ hz
  apply Subtype.ext
  rw [← riemannSpacelikeEmbed_proj H hUniv z₁, ← riemannSpacelikeEmbed_proj H hUniv z₂, hz]

theorem riemannSpacelikeEmbed_specialRealLorentz {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (R : SpecialRealLorentzGroup) (z : realPoincareSpacelikeDomain n) :
    riemannLiftLorentz H hUniv (specialRealToComplexLorentz R)
        (riemannSpacelikeEmbed H hUniv z) =
      riemannSpacelikeEmbed H hUniv
        ⟨specialRealToComplexLorentz R • z.1,
          realPoincareSpacelikeDomain_specialRealLorentz_invariant n R z.2⟩ := by
  let := H.domain.top
  let := Subtype.connectedSpace (isConnected_realPoincareSpacelikeDomain n)
  let Λ := specialRealToComplexLorentz R
  let f₁ : realPoincareSpacelikeDomain n → H.domain.carrier :=
    fun w => riemannLiftLorentz H hUniv Λ (riemannSpacelikeEmbed H hUniv w)
  let f₂ : realPoincareSpacelikeDomain n → H.domain.carrier :=
    fun w => riemannSpacelikeEmbed H hUniv
      ⟨Λ • w.1, realPoincareSpacelikeDomain_specialRealLorentz_invariant n R w.2⟩
  have hf₁ : Continuous f₁ :=
    (riemannLiftLorentz_continuous H hUniv Λ).comp (continuous_riemannSpacelikeEmbed H hUniv)
  have hf₂ : Continuous f₂ :=
    (continuous_riemannSpacelikeEmbed H hUniv).comp
      (((lorentzCfgCLM n Λ).continuous.comp continuous_subtype_val).subtype_mk _)
  let z₀ : permutedExtendedTube n := sheafBasePt n
  have hz₀ : z₀.1 ∈ realPoincareSpacelikeDomain n :=
    permutedExtendedTube_subset_realPoincareSpacelikeDomain n z₀.2
  refine connected_map_to_riemannDomain_eq_of_point H.domain hf₁ hf₂ (fun w => ?_)
    ⟨⟨z₀.1, hz₀⟩, ?_⟩ z
  · dsimp [f₁, f₂]
    rw [riemannLiftLorentz_proj, riemannSpacelikeEmbed_proj, riemannSpacelikeEmbed_proj]
  · dsimp [f₁, f₂]
    rw [riemannSpacelikeEmbed_eq_embed H hUniv z₀ hz₀, riemannLiftLorentz_embed]
    exact (riemannSpacelikeEmbed_eq_embed H hUniv
      ⟨Λ • z₀.1, permutedExtendedTube_lorentz_invariant n Λ z₀.2⟩
      (realPoincareSpacelikeDomain_specialRealLorentz_invariant n R hz₀)).symm

theorem riemannSpacelikeEmbed_perm {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π : Equiv.Perm (Fin n)) (z : realPoincareSpacelikeDomain n) :
    riemannLiftPerm H hUniv π (riemannSpacelikeEmbed H hUniv z) =
      riemannSpacelikeEmbed H hUniv
        ⟨z.1 ∘ π, realPoincareSpacelikeDomain_perm_invariant n π z.2⟩ := by
  let := H.domain.top
  let := Subtype.connectedSpace (isConnected_realPoincareSpacelikeDomain n)
  let f₁ : realPoincareSpacelikeDomain n → H.domain.carrier :=
    fun w => riemannLiftPerm H hUniv π (riemannSpacelikeEmbed H hUniv w)
  let f₂ : realPoincareSpacelikeDomain n → H.domain.carrier :=
    fun w => riemannSpacelikeEmbed H hUniv
      ⟨w.1 ∘ π, realPoincareSpacelikeDomain_perm_invariant n π w.2⟩
  have hf₁ : Continuous f₁ :=
    (riemannLiftPerm_continuous H hUniv π).comp (continuous_riemannSpacelikeEmbed H hUniv)
  have hf₂ : Continuous f₂ :=
    (continuous_riemannSpacelikeEmbed H hUniv).comp
      (((permCoordCLM π).continuous.comp continuous_subtype_val).subtype_mk _)
  let z₀ : permutedExtendedTube n := sheafBasePt n
  have hz₀ : z₀.1 ∈ realPoincareSpacelikeDomain n :=
    permutedExtendedTube_subset_realPoincareSpacelikeDomain n z₀.2
  refine connected_map_to_riemannDomain_eq_of_point H.domain hf₁ hf₂ (fun w => ?_)
    ⟨⟨z₀.1, hz₀⟩, ?_⟩ z
  · dsimp [f₁, f₂]
    rw [riemannLiftPerm_proj, riemannSpacelikeEmbed_proj, riemannSpacelikeEmbed_proj]
  · dsimp [f₁, f₂]
    rw [riemannSpacelikeEmbed_eq_embed H hUniv z₀ hz₀, riemannLiftPerm_embed]
    exact (riemannSpacelikeEmbed_eq_embed H hUniv
      ⟨z₀.1 ∘ π, permutedExtendedTube_perm_invariant n π z₀.2⟩
      (realPoincareSpacelikeDomain_perm_invariant n π hz₀)).symm

theorem riemannSpacelikeEmbed_trans {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (c : Fin 4 → ℂ) (z : realPoincareSpacelikeDomain n) :
    riemannLiftTrans H hUniv c (riemannSpacelikeEmbed H hUniv z) =
      riemannSpacelikeEmbed H hUniv
        ⟨fun i => z.1 i + c, realPoincareSpacelikeDomain_add_const n c z.2⟩ := by
  let := H.domain.top
  let := Subtype.connectedSpace (isConnected_realPoincareSpacelikeDomain n)
  let f₁ : realPoincareSpacelikeDomain n → H.domain.carrier :=
    fun w => riemannLiftTrans H hUniv c (riemannSpacelikeEmbed H hUniv w)
  let f₂ : realPoincareSpacelikeDomain n → H.domain.carrier :=
    fun w => riemannSpacelikeEmbed H hUniv
      ⟨fun i => w.1 i + c, realPoincareSpacelikeDomain_add_const n c w.2⟩
  have hf₁ : Continuous f₁ :=
    (riemannLiftTrans_continuous H hUniv c).comp (continuous_riemannSpacelikeEmbed H hUniv)
  have hf₂ : Continuous f₂ :=
    (continuous_riemannSpacelikeEmbed H hUniv).comp
      ((continuous_pi fun i =>
        ((continuous_apply i).comp continuous_subtype_val).add continuous_const).subtype_mk _)
  let z₀ : permutedExtendedTube n := sheafBasePt n
  have hz₀ : z₀.1 ∈ realPoincareSpacelikeDomain n :=
    permutedExtendedTube_subset_realPoincareSpacelikeDomain n z₀.2
  refine connected_map_to_riemannDomain_eq_of_point H.domain hf₁ hf₂ (fun w => ?_)
    ⟨⟨z₀.1, hz₀⟩, ?_⟩ z
  · dsimp [f₁, f₂]
    rw [riemannLiftTrans_proj, riemannSpacelikeEmbed_proj, riemannSpacelikeEmbed_proj]
  · dsimp [f₁, f₂]
    rw [riemannSpacelikeEmbed_eq_embed H hUniv z₀ hz₀, riemannLiftTrans_embed]
    exact (riemannSpacelikeEmbed_eq_embed H hUniv
      ⟨fun i => z₀.1 i + c, permutedExtendedTube_add_const n c z₀.2⟩
      (realPoincareSpacelikeDomain_add_const n c hz₀)).symm

theorem riemannSpacelikeEmbed_wightman_compat {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    {ιT : Type} [Fintype ιT] [DecidableEq ιT]
    (R : HolomorphicLorentzRep ιT) (W : WightmanFamily ιT) (η : ℂ) (E : TubeExtension W)
    (F_R : (Fin n → ιT) → H.domain.carrier → ℂ)
    (hFR_hol : ∀ α, IsHolomorphicOnRiemannDomain H.domain (F_R α))
    (hFR_eq : ∀ α (z : permutedExtendedTube n),
      F_R α (H.embed z) = wightmanPermutedTubeExt R W η E n α z.1)
    (F_2 : (Fin n → ιT) → Cfg n → ℂ)
    (hF2_diff : ∀ α, DifferentiableOn ℂ (F_2 α) (realPoincareSpacelikeDomain n))
    (hF2_eq : ∀ α, Set.EqOn (F_2 α) (wightmanPermutedTubeExt R W η E n α)
      (permutedExtendedTube n)) :
    ∀ (α : Fin n → ιT) (z : realPoincareSpacelikeDomain n),
      F_R α (riemannSpacelikeEmbed H hUniv z) = F_2 α z.1 := by
  classical
  let := H.domain.top
  intro α z
  let ι := riemannSpacelikeEmbed H hUniv
  let G : Cfg n → ℂ := fun w =>
    if hw : w ∈ realPoincareSpacelikeDomain n then F_R α (ι ⟨w, hw⟩) else 0
  have hG_diff : DifferentiableOn ℂ G (realPoincareSpacelikeDomain n) := by
    intro w hw
    obtain ⟨U, hU_open, hpU, g, hg_an, hU_eq⟩ := hFR_hol α (ι ⟨w, hw⟩)
    have h_pre_open : IsOpen (ι ⁻¹' U) :=
      hU_open.preimage (continuous_riemannSpacelikeEmbed H hUniv)
    obtain ⟨V₀, hV₀_open, h_pre_eq⟩ := isOpen_induced_iff.mp h_pre_open
    let V : Set (Cfg n) := V₀ ∩ realPoincareSpacelikeDomain n
    have hV_open : IsOpen V := hV₀_open.inter (isOpen_realPoincareSpacelikeDomain n)
    have hwV : w ∈ V := ⟨by
      have : (⟨w, hw⟩ : realPoincareSpacelikeDomain n) ∈ ι ⁻¹' U := hpU
      rwa [← h_pre_eq] at this, hw⟩
    have h_ev : G =ᶠ[𝓝 w] g := by
      refine Filter.eventually_of_mem (hV_open.mem_nhds hwV) ?_
      intro u ⟨huV, hu_om⟩
      have huU : ι ⟨u, hu_om⟩ ∈ U := by
        change (⟨u, hu_om⟩ : realPoincareSpacelikeDomain n) ∈ ι ⁻¹' U
        rw [← h_pre_eq]
        exact huV
      dsimp [G]
      rw [dite_eq_left hu_om, hU_eq huU]
      dsimp [ι, Function.comp]
      rw [riemannSpacelikeEmbed_proj H hUniv ⟨u, hu_om⟩]
    have hg_at : AnalyticAt ℂ g w := by
      dsimp [ι] at hg_an
      rwa [riemannSpacelikeEmbed_proj H hUniv ⟨w, hw⟩] at hg_an
    exact (hg_at.differentiableAt.congr_of_eventuallyEq h_ev).differentiableWithinAt
  have hG_pet : Set.EqOn G (wightmanPermutedTubeExt R W η E n α) (permutedExtendedTube n) := by
    intro w hw
    have hw_om : w ∈ realPoincareSpacelikeDomain n :=
      permutedExtendedTube_subset_realPoincareSpacelikeDomain n hw
    dsimp [G, ι]
    rw [dite_eq_left hw_om, riemannSpacelikeEmbed_eq_embed H hUniv ⟨w, hw⟩ hw_om, hFR_eq α ⟨w, hw⟩]
  have h_eq := holomorphicExtension_unique
    (isOpen_realPoincareSpacelikeDomain n)
    (isConnected_realPoincareSpacelikeDomain n).isPreconnected
    (isOpen_permutedExtendedTube n)
    (isConnected_permutedExtendedTube n).nonempty
    (permutedExtendedTube_subset_realPoincareSpacelikeDomain n)
    hG_diff (hF2_diff α) hG_pet (hF2_eq α) z.2
  dsimp [G] at h_eq
  rwa [dite_eq_left z.2] at h_eq

def riemannSpacelikeLorentzOrbit {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    Set H.domain.carrier :=
  ⋃ Λ : SpecialSpecialComplexLorentzGroup,
    riemannLiftLorentz H hUniv Λ '' Set.range (riemannSpacelikeEmbed H hUniv)

theorem isOpen_riemannSpacelikeLorentzOrbit {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    @IsOpen _ H.domain.top (riemannSpacelikeLorentzOrbit H hUniv) := by
  let := H.domain.top
  refine isOpen_iUnion fun Λ => ?_
  exact (riemannLiftLorentzHomeo H hUniv Λ).isOpenMap _
    (isOpenEmbedding_riemannSpacelikeEmbed H hUniv).isOpen_range

theorem embed_range_subset_riemannSpacelikeLorentzOrbit {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    Set.range H.embed ⊆ riemannSpacelikeLorentzOrbit H hUniv := by
  rintro _ ⟨z, rfl⟩
  refine Set.mem_iUnion.mpr ⟨1, riemannSpacelikeEmbed H hUniv
    ⟨z.1, permutedExtendedTube_subset_realPoincareSpacelikeDomain n z.2⟩,
    Set.mem_range_self _, ?_⟩
  rw [riemannLiftLorentz_one, riemannSpacelikeEmbed_eq_embed]

theorem spacelikeEmbed_range_subset_riemannSpacelikeLorentzOrbit {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    Set.range (riemannSpacelikeEmbed H hUniv) ⊆ riemannSpacelikeLorentzOrbit H hUniv := by
  rintro _ ⟨z, rfl⟩
  refine Set.mem_iUnion.mpr ⟨1, riemannSpacelikeEmbed H hUniv z, Set.mem_range_self _, ?_⟩
  exact riemannLiftLorentz_one H hUniv _

theorem isConnected_riemannSpacelikeLorentzOrbit {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H) :
    @IsConnected _ H.domain.top (riemannSpacelikeLorentzOrbit H hUniv) := by
  let := H.domain.top
  let := Subtype.connectedSpace (isConnected_realPoincareSpacelikeDomain n)
  let z₀ : permutedExtendedTube n := sheafBasePt n
  have hpiece_conn : ∀ Λ : SpecialSpecialComplexLorentzGroup,
      IsPreconnected (riemannLiftLorentz H hUniv Λ '' Set.range (riemannSpacelikeEmbed H hUniv)) :=
    fun Λ => by
      rw [← Set.image_univ]
      exact (isPreconnected_univ.image (riemannSpacelikeEmbed H hUniv)
        (continuous_riemannSpacelikeEmbed H hUniv).continuousOn).image
        (riemannLiftLorentz H hUniv Λ) (riemannLiftLorentz_continuous H hUniv Λ).continuousOn
  have h_inter : (⋂ Λ : SpecialSpecialComplexLorentzGroup,
      riemannLiftLorentz H hUniv Λ '' Set.range (riemannSpacelikeEmbed H hUniv)).Nonempty := by
    refine ⟨H.embed z₀, Set.mem_iInter.mpr fun Λ => ?_⟩
    have hz_inv : Λ⁻¹ • z₀.1 ∈ permutedExtendedTube n :=
      permutedExtendedTube_lorentz_invariant n Λ⁻¹ z₀.2
    have hz_om : Λ⁻¹ • z₀.1 ∈ realPoincareSpacelikeDomain n :=
      permutedExtendedTube_subset_realPoincareSpacelikeDomain n hz_inv
    refine ⟨riemannSpacelikeEmbed H hUniv ⟨Λ⁻¹ • z₀.1, hz_om⟩, Set.mem_range_self _, ?_⟩
    rw [riemannSpacelikeEmbed_eq_embed H hUniv ⟨Λ⁻¹ • z₀.1, hz_inv⟩ hz_om,
      riemannLiftLorentz_embed]
    exact congrArg H.embed (Subtype.ext (smul_inv_smul Λ z₀.1))
  refine ⟨⟨H.embed z₀, embed_range_subset_riemannSpacelikeLorentzOrbit H hUniv ⟨z₀, rfl⟩⟩, ?_⟩
  exact isPreconnected_iUnion h_inter hpiece_conn

theorem riemannSpacelikeLorentzOrbit_lorentz_invariant {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (Λ : SpecialSpecialComplexLorentzGroup) {p : H.domain.carrier}
    (hp : p ∈ riemannSpacelikeLorentzOrbit H hUniv) :
    riemannLiftLorentz H hUniv Λ p ∈ riemannSpacelikeLorentzOrbit H hUniv := by
  obtain ⟨Λ₀, ⟨q, ⟨z, rfl⟩, rfl⟩⟩ := Set.mem_iUnion.mp hp
  refine Set.mem_iUnion.mpr ⟨Λ * Λ₀, riemannSpacelikeEmbed H hUniv z, Set.mem_range_self _, ?_⟩
  exact (riemannLiftLorentz_mul H hUniv Λ Λ₀ _).symm

theorem riemannSpacelikeLorentzOrbit_trans_invariant {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (c : Fin 4 → ℂ) {p : H.domain.carrier}
    (hp : p ∈ riemannSpacelikeLorentzOrbit H hUniv) :
    riemannLiftTrans H hUniv c p ∈ riemannSpacelikeLorentzOrbit H hUniv := by
  obtain ⟨Λ₀, ⟨q, ⟨z, rfl⟩, rfl⟩⟩ := Set.mem_iUnion.mp hp
  refine Set.mem_iUnion.mpr ⟨Λ₀, riemannSpacelikeEmbed H hUniv
    ⟨fun i => z.1 i + (Λ₀⁻¹ • c), realPoincareSpacelikeDomain_add_const n (Λ₀⁻¹ • c) z.2⟩,
    Set.mem_range_self _, ?_⟩
  have hsc : Λ₀ • (Λ₀⁻¹ • c) = c := smul_inv_smul Λ₀ c
  rw [← riemannSpacelikeEmbed_trans H hUniv (Λ₀⁻¹ • c) z,
    riemannLiftLorentz_trans_semidirect H hUniv Λ₀ (Λ₀⁻¹ • c), hsc]

theorem riemannSpacelikeLorentzOrbit_perm_invariant {n : ℕ}
    (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H)
    (π : Equiv.Perm (Fin n)) {p : H.domain.carrier}
    (hp : p ∈ riemannSpacelikeLorentzOrbit H hUniv) :
    riemannLiftPerm H hUniv π p ∈ riemannSpacelikeLorentzOrbit H hUniv := by
  obtain ⟨Λ₀, ⟨q, ⟨z, rfl⟩, rfl⟩⟩ := Set.mem_iUnion.mp hp
  refine Set.mem_iUnion.mpr ⟨Λ₀, riemannSpacelikeEmbed H hUniv
    ⟨z.1 ∘ π, realPoincareSpacelikeDomain_perm_invariant n π z.2⟩, Set.mem_range_self _, ?_⟩
  rw [← riemannSpacelikeEmbed_perm H hUniv π z, riemannLiftPerm_lorentz_comm]

def Target_M2_Track1_RiemannEnvelopeDeep : Prop :=
  (∀ (n : ℕ) (hn : 3 ≤ n),
    (∀ (E : RiemannHolomorphicExtension (permutedExtendedTube n)) (p : E.domain.carrier),
      invariantMap3 (E.domain.proj p ∘ Fin.castLE hn) ∈ kw58Domain3) ∧
    (∃ U : Set (Cfg n), IsOpen U ∧ U.Nonempty ∧ U ⊆ pairwiseCutDomain n ∧
      ∀ E : RiemannHolomorphicExtension (permutedExtendedTube n),
        Disjoint (E.domain.proj '' Set.univ) U)) ∧
  (∀ n : ℕ, IsRiemannDomainOfHolomorphy
    (univalentRiemannDomain (permutedExtendedTube n)
      (isOpen_permutedExtendedTube n) (isConnected_permutedExtendedTube n)) ↔ n ≤ 2) ∧
  (∀ (n : ℕ) (H₁ H₂ : RiemannHolomorphicExtension (permutedExtendedTube n)),
    IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H₁ →
    IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H₂ →
    Nonempty (@Homeomorph H₁.domain.carrier H₂.domain.carrier H₁.domain.top H₂.domain.top)) ∧
  (∀ (n : ℕ) (H : RiemannHolomorphicExtension (permutedExtendedTube n))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube n) H),
    (3 ≤ n →
      (∃ p : H.domain.carrier, H.domain.proj p ∉ closure (permutedExtendedTube n)) ∧
      (∃ z ∈ pairwiseCutDomain n, z ∉ closure (H.domain.proj '' Set.univ))) ∧
    IsRiemannDomainOfHolomorphy H.domain ∧
    (Function.Bijective H.embed ↔ n ≤ 2) ∧
    (H.domain.proj '' Set.univ = permutedExtendedTube n ↔ n ≤ 2) ∧
    (∀ p : H.domain.carrier,
      riemannLiftTrans H hUniv 0 p = p ∧
      riemannLiftLorentz H hUniv 1 p = p ∧
      riemannLiftPerm H hUniv 1 p = p) ∧
    (∀ c₁ c₂ p, riemannLiftTrans H hUniv c₁ (riemannLiftTrans H hUniv c₂ p) =
      riemannLiftTrans H hUniv (c₁ + c₂) p) ∧
    (∀ Λ₁ Λ₂ p, riemannLiftLorentz H hUniv Λ₁ (riemannLiftLorentz H hUniv Λ₂ p) =
      riemannLiftLorentz H hUniv (Λ₁ * Λ₂) p) ∧
    (∀ π₁ π₂ p, riemannLiftPerm H hUniv π₂ (riemannLiftPerm H hUniv π₁ p) =
      riemannLiftPerm H hUniv (π₁ * π₂) p) ∧
    (∀ Λ c p, riemannLiftLorentz H hUniv Λ (riemannLiftTrans H hUniv c p) =
      riemannLiftTrans H hUniv (Λ • c) (riemannLiftLorentz H hUniv Λ p)) ∧
    (∀ π c p, riemannLiftPerm H hUniv π (riemannLiftTrans H hUniv c p) =
      riemannLiftTrans H hUniv c (riemannLiftPerm H hUniv π p)) ∧
    (∀ π Λ p, riemannLiftPerm H hUniv π (riemannLiftLorentz H hUniv Λ p) =
      riemannLiftLorentz H hUniv Λ (riemannLiftPerm H hUniv π p)) ∧
    (@Topology.IsOpenEmbedding (realPoincareSpacelikeDomain n) H.domain.carrier _ H.domain.top
      (riemannSpacelikeEmbed H hUniv)) ∧
    (∀ (R : SpecialRealLorentzGroup) (z : realPoincareSpacelikeDomain n),
      riemannLiftLorentz H hUniv (specialRealToComplexLorentz R)
        (riemannSpacelikeEmbed H hUniv z) =
        riemannSpacelikeEmbed H hUniv
          ⟨specialRealToComplexLorentz R • z.1,
            realPoincareSpacelikeDomain_specialRealLorentz_invariant n R z.2⟩) ∧
    (∀ (π : Equiv.Perm (Fin n)) (z : realPoincareSpacelikeDomain n),
      riemannLiftPerm H hUniv π (riemannSpacelikeEmbed H hUniv z) =
        riemannSpacelikeEmbed H hUniv
          ⟨z.1 ∘ π, realPoincareSpacelikeDomain_perm_invariant n π z.2⟩) ∧
    (∀ (c : Fin 4 → ℂ) (z : realPoincareSpacelikeDomain n),
      riemannLiftTrans H hUniv c (riemannSpacelikeEmbed H hUniv z) =
        riemannSpacelikeEmbed H hUniv
          ⟨fun i => z.1 i + c, realPoincareSpacelikeDomain_add_const n c z.2⟩) ∧
    (∀ {ιT : Type} [Fintype ιT] [DecidableEq ιT]
      (R : HolomorphicLorentzRep ιT) (W : WightmanFamily ιT) (η : ℂ) (E : TubeExtension W)
      (F_R : (Fin n → ιT) → H.domain.carrier → ℂ)
      (_ : ∀ α, IsHolomorphicOnRiemannDomain H.domain (F_R α))
      (_ : ∀ α (z : permutedExtendedTube n),
        F_R α (H.embed z) = wightmanPermutedTubeExt R W η E n α z.1)
      (F_2 : (Fin n → ιT) → Cfg n → ℂ)
      (_ : ∀ α, DifferentiableOn ℂ (F_2 α) (realPoincareSpacelikeDomain n))
      (_ : ∀ α, Set.EqOn (F_2 α) (wightmanPermutedTubeExt R W η E n α)
        (permutedExtendedTube n)),
      ∀ (α : Fin n → ιT) (z : realPoincareSpacelikeDomain n),
        F_R α (riemannSpacelikeEmbed H hUniv z) = F_2 α z.1) ∧
    (@IsOpen _ H.domain.top (riemannSpacelikeLorentzOrbit H hUniv) ∧
      @IsConnected _ H.domain.top (riemannSpacelikeLorentzOrbit H hUniv) ∧
      Set.range H.embed ⊆ riemannSpacelikeLorentzOrbit H hUniv ∧
      Set.range (riemannSpacelikeEmbed H hUniv) ⊆ riemannSpacelikeLorentzOrbit H hUniv ∧
      (∀ Λ, ∀ p ∈ riemannSpacelikeLorentzOrbit H hUniv,
        riemannLiftLorentz H hUniv Λ p ∈ riemannSpacelikeLorentzOrbit H hUniv) ∧
      (∀ c, ∀ p ∈ riemannSpacelikeLorentzOrbit H hUniv,
        riemannLiftTrans H hUniv c p ∈ riemannSpacelikeLorentzOrbit H hUniv) ∧
      (∀ π, ∀ p ∈ riemannSpacelikeLorentzOrbit H hUniv,
        riemannLiftPerm H hUniv π p ∈ riemannSpacelikeLorentzOrbit H hUniv))) ∧
  (∀ n : ℕ,
    let H := sheafEnvelope n
    let hUniv := sheafEnvelope_isUniversal n
    IsRiemannDomainOfHolomorphy H.domain ∧
    (Function.Bijective H.embed ↔ n ≤ 2) ∧
    (H.domain.proj '' Set.univ = permutedExtendedTube n ↔ n ≤ 2) ∧
    (@IsOpen _ H.domain.top (riemannSpacelikeLorentzOrbit H hUniv) ∧
      @IsConnected _ H.domain.top (riemannSpacelikeLorentzOrbit H hUniv) ∧
      Set.range H.embed ⊆ riemannSpacelikeLorentzOrbit H hUniv ∧
      Set.range (riemannSpacelikeEmbed H hUniv) ⊆ riemannSpacelikeLorentzOrbit H hUniv))

theorem m2_track1_riemannEnvelopeDeep : Target_M2_Track1_RiemannEnvelopeDeep := by
  refine ⟨fun n hn =>
      ⟨fun E p => riemannHolomorphicExtension_ge_three_subtuple_mem_kw58Domain3 hn E p,
        exists_open_excluded_region_ge_three hn⟩,
    isRiemannDomainOfHolomorphy_univalent_permutedExtendedTube_iff,
    fun n H₁ H₂ h₁ h₂ => ?_,
    fun n H hUniv => ?_,
    fun n => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, h_homeo⟩ := riemannEnvelope_unique_iso H₁ H₂ h₁ h₂
    exact h_homeo
  · refine ⟨fun hn => ⟨riemannEnvelope_strictly_larger_than_closure_tube_of_ge_three hn H hUniv,
        riemannEnvelope_proj_strictly_smaller_than_pairwiseCutDomain_of_ge_three hn H⟩,
      isRiemannDomainOfHolomorphy_of_universal H hUniv,
      riemannEnvelope_embed_bijective_iff H hUniv,
      riemannEnvelope_proj_image_eq_iff H hUniv,
      fun p => ⟨riemannLiftTrans_zero H hUniv p,
        riemannLiftLorentz_one H hUniv p,
        riemannLiftPerm_one H hUniv p⟩,
      fun c₁ c₂ p => riemannLiftTrans_add H hUniv c₁ c₂ p,
      fun Λ₁ Λ₂ p => riemannLiftLorentz_mul H hUniv Λ₁ Λ₂ p,
      fun π₁ π₂ p => riemannLiftPerm_mul H hUniv π₁ π₂ p,
      fun Λ c p => riemannLiftLorentz_trans_semidirect H hUniv Λ c p,
      fun π c p => riemannLiftPerm_trans_comm H hUniv π c p,
      fun π Λ p => riemannLiftPerm_lorentz_comm H hUniv π Λ p,
      isOpenEmbedding_riemannSpacelikeEmbed H hUniv,
      fun R z => riemannSpacelikeEmbed_specialRealLorentz H hUniv R z,
      fun π z => riemannSpacelikeEmbed_perm H hUniv π z,
      fun c z => riemannSpacelikeEmbed_trans H hUniv c z,
      fun R W η E F_R hFR_hol hFR_eq F_2 hF2_diff hF2_eq α z =>
        riemannSpacelikeEmbed_wightman_compat H hUniv R W η E F_R hFR_hol hFR_eq F_2 hF2_diff
          hF2_eq α z,
      isOpen_riemannSpacelikeLorentzOrbit H hUniv,
      isConnected_riemannSpacelikeLorentzOrbit H hUniv,
      embed_range_subset_riemannSpacelikeLorentzOrbit H hUniv,
      spacelikeEmbed_range_subset_riemannSpacelikeLorentzOrbit H hUniv,
      fun Λ _ hp => riemannSpacelikeLorentzOrbit_lorentz_invariant H hUniv Λ hp,
      fun c _ hp => riemannSpacelikeLorentzOrbit_trans_invariant H hUniv c hp,
      fun π _ hp => riemannSpacelikeLorentzOrbit_perm_invariant H hUniv π hp⟩
  · refine ⟨isRiemannDomainOfHolomorphy_of_universal (sheafEnvelope n)
        (sheafEnvelope_isUniversal n),
      riemannEnvelope_embed_bijective_iff (sheafEnvelope n) (sheafEnvelope_isUniversal n),
      riemannEnvelope_proj_image_eq_iff (sheafEnvelope n) (sheafEnvelope_isUniversal n),
      isOpen_riemannSpacelikeLorentzOrbit (sheafEnvelope n) (sheafEnvelope_isUniversal n),
      isConnected_riemannSpacelikeLorentzOrbit (sheafEnvelope n) (sheafEnvelope_isUniversal n),
      embed_range_subset_riemannSpacelikeLorentzOrbit (sheafEnvelope n)
        (sheafEnvelope_isUniversal n),
      spacelikeEmbed_range_subset_riemannSpacelikeLorentzOrbit (sheafEnvelope n)
        (sheafEnvelope_isUniversal n)⟩

end

end QFT
