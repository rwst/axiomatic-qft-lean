import QFT.Envelope.ThreePoint.KW58Outer
import QFT.Envelope.ThreePoint.Kontinuitat

open scoped Topology BigOperators
open Filter

namespace QFT

noncomputable section

def kw58SumLog (R : ℝ) (W : Fin 3 → ℂ) : ℂ :=
  ∑ k : Fin 3, (Complex.log (-W k) - Complex.log ((R : ℂ) - W k))

def kw58MixedSumLog (i j k : Fin 3) (R : ℝ) (W : Fin 3 → ℂ) : ℂ :=
  Complex.log ((R : ℂ) - W i) + Complex.log ((R : ℂ) - W j) -
    Complex.log (-W k) - Complex.log (R : ℂ)

def kw58ExplicitSet3 : Set (Fin 3 → ℂ) :=
  { W ∈ invariantCutDomain3 |
    (∀ R : ℝ, 0 < R → (kw58SumLog R W).im = 2 * Real.pi → (kw58SumLog R W).re < 0) ∧
    (∀ R : ℝ, 0 < R → (kw58SumLog R W).im = -(2 * Real.pi) → (kw58SumLog R W).re < 0) ∧
    (∀ R : ℝ, 0 < R → (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi →
      0 < (kw58MixedSumLog 0 1 2 R W).re) ∧
    (∀ R : ℝ, 0 < R → (kw58MixedSumLog 0 1 2 R W).im = -(2 * Real.pi) →
      0 < (kw58MixedSumLog 0 1 2 R W).re) ∧
    (∀ R : ℝ, 0 < R → (kw58MixedSumLog 1 2 0 R W).im = 2 * Real.pi →
      0 < (kw58MixedSumLog 1 2 0 R W).re) ∧
    (∀ R : ℝ, 0 < R → (kw58MixedSumLog 1 2 0 R W).im = -(2 * Real.pi) →
      0 < (kw58MixedSumLog 1 2 0 R W).re) ∧
    (∀ R : ℝ, 0 < R → (kw58MixedSumLog 2 0 1 R W).im = 2 * Real.pi →
      0 < (kw58MixedSumLog 2 0 1 R W).re) ∧
    (∀ R : ℝ, 0 < R → (kw58MixedSumLog 2 0 1 R W).im = -(2 * Real.pi) →
      0 < (kw58MixedSumLog 2 0 1 R W).re) }

def centralPolytope3 : Set (Fin 3 → ℝ) :=
  { θ ∈ logStripBase3 |
    |θ 0 + θ 1 + θ 2| ≤ 2 * Real.pi ∧
    |θ 0 + θ 1 - θ 2| ≤ 2 * Real.pi ∧
    |θ 1 + θ 2 - θ 0| ≤ 2 * Real.pi ∧
    |θ 2 + θ 0 - θ 1| ≤ 2 * Real.pi }

private lemma fin3_ne_01 : (0 : Fin 3) ≠ 1 := by simp

private lemma fin3_ne_12 : (1 : Fin 3) ≠ 2 := by simp

private lemma fin3_ne_20 : (2 : Fin 3) ≠ 0 := by simp

private lemma fin3_add_one_add_two (x : Fin 3) : x + 1 + 2 = x := by
  fin_cases x <;> rfl

private lemma sub_mem_slitPlane_of_pos_of_cut {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∉ nonnegRealRay) : (R : ℂ) - w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    have hre : w.re < 0 := by
      by_contra hle
      push Not at hle
      exact hw ⟨him, hle⟩
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  · right
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub]
    exact neg_ne_zero.mpr him

private lemma ofReal_mem_slitPlane_pos {R : ℝ} (hR : 0 < R) : (R : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simpa using hR

private lemma sub_ne_zero_of_pos_of_cut {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∉ nonnegRealRay) : (R : ℂ) - w ≠ 0 :=
  Complex.slitPlane_ne_zero (sub_mem_slitPlane_of_pos_of_cut hR hw)

private lemma conj_notMem_nonnegRealRay {w : ℂ} (hw : w ∉ nonnegRealRay) :
    starRingEnd ℂ w ∉ nonnegRealRay := by
  intro h
  refine hw ⟨?_, ?_⟩
  · simpa using neg_eq_zero.mp h.1
  · simpa using h.2

private lemma conjInv3_mem_invariantCutDomain3 {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    conjInv3 W ∈ invariantCutDomain3 :=
  fun k => conj_notMem_nonnegRealRay (hW k)

private lemma conjInv3_invol (W : Fin 3 → ℂ) : conjInv3 (conjInv3 W) = W := by
  ext k
  exact Complex.conj_conj (W k)

private lemma scale_notMem_nonnegRealRay {s : ℝ} (hs : 0 < s) {w : ℂ}
    (hw : w ∉ nonnegRealRay) : (s : ℂ) * w ∉ nonnegRealRay := by
  rintro ⟨him, hre⟩
  refine hw ⟨?_, ?_⟩
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
    exact (mul_eq_zero.mp him).resolve_left hs.ne'
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact nonneg_of_mul_nonneg_right hre hs

private lemma scale_mem_invariantCutDomain3 {s : ℝ} (hs : 0 < s) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) : (fun k => (s : ℂ) * W k) ∈ invariantCutDomain3 :=
  fun k => scale_notMem_nonnegRealRay hs (hW k)

private def permCoord3 (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) :=
  (Equiv.addRight (2 : Fin 3)).trans (π.trans (Equiv.addRight (1 : Fin 3)))

private lemma permInv3_apply_coord (π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) (k : Fin 3) :
    permInv3 π W k = W (permCoord3 π k) := rfl

private lemma permInv3_mem_cut3 (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) : permInv3 π W ∈ invariantCutDomain3 :=
  fun k => hW (permCoord3 π k)

private lemma permInv3_comp (τ π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 τ (permInv3 π W) = permInv3 (τ.trans π) W := by
  ext k
  change W (π (τ (k + 2) + 1 + 2) + 1) = W (π (τ (k + 2)) + 1)
  rw [fin3_add_one_add_two]

private lemma permInv3_one (W : Fin 3 → ℂ) : permInv3 1 W = W := by
  ext k
  fin_cases k <;> rfl

private lemma permInv3_swap01 (W : Fin 3 → ℂ) :
    permInv3 (Equiv.swap 0 1) W = ![W 0, W 2, W 1] := by
  ext k
  fin_cases k <;> rfl

private lemma permInv3_swap12 (W : Fin 3 → ℂ) :
    permInv3 (Equiv.swap 1 2) W = ![W 2, W 1, W 0] := by
  ext k
  fin_cases k <;> rfl

private def rotPerm120 : Equiv.Perm (Fin 3) :=
  (Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap (0 : Fin 3) 2)

private def rotPerm201 : Equiv.Perm (Fin 3) :=
  (Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap (0 : Fin 3) 1)

private lemma permInv3_rotPerm120 (W : Fin 3 → ℂ) :
    permInv3 rotPerm120 W = ![W 1, W 2, W 0] := by
  ext k
  fin_cases k <;> rfl

private lemma permInv3_rotPerm201 (W : Fin 3 → ℂ) :
    permInv3 rotPerm201 W = ![W 2, W 0, W 1] := by
  ext k
  fin_cases k <;> rfl

lemma kw58SumLog_re (R : ℝ) (W : Fin 3 → ℂ) :
    (kw58SumLog R W).re = ∑ k : Fin 3, (Real.log ‖W k‖ - Real.log ‖(R : ℂ) - W k‖) := by
  dsimp [kw58SumLog]
  simp only [Fin.sum_univ_three, Complex.add_re, Complex.sub_re, Complex.log_re, norm_neg]

lemma kw58SumLog_im (R : ℝ) (W : Fin 3 → ℂ) :
    (kw58SumLog R W).im = ∑ k : Fin 3, ((-W k).arg - ((R : ℂ) - W k).arg) := by
  dsimp [kw58SumLog]
  simp only [Fin.sum_univ_three, Complex.add_im, Complex.sub_im, Complex.log_im]

lemma kw58MixedSumLog_re (i j k : Fin 3) {R : ℝ} (hR : 0 < R) (W : Fin 3 → ℂ) :
    (kw58MixedSumLog i j k R W).re =
      Real.log ‖(R : ℂ) - W i‖ + Real.log ‖(R : ℂ) - W j‖ -
        Real.log ‖W k‖ - Real.log R := by
  dsimp [kw58MixedSumLog]
  simp only [Complex.log_re, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le]

lemma kw58MixedSumLog_im (i j k : Fin 3) {R : ℝ} (hR : 0 < R) (W : Fin 3 → ℂ) :
    (kw58MixedSumLog i j k R W).im =
      ((R : ℂ) - W i).arg + ((R : ℂ) - W j).arg - (-W k).arg := by
  dsimp [kw58MixedSumLog]
  simp only [Complex.log_im, Complex.arg_ofReal_of_nonneg hR.le, sub_zero]

lemma kw58SumLog_conj {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    kw58SumLog R (conjInv3 W) = starRingEnd ℂ (kw58SumLog R W) := by
  have hterm : ∀ k : Fin 3,
      Complex.log (-conjInv3 W k) - Complex.log ((R : ℂ) - conjInv3 W k) =
        starRingEnd ℂ (Complex.log (-W k) - Complex.log ((R : ℂ) - W k)) := fun k => by
    have h1 : -conjInv3 W k = starRingEnd ℂ (-W k) := by simp [conjInv3]
    have h2 : (R : ℂ) - conjInv3 W k = starRingEnd ℂ ((R : ℂ) - W k) := by simp [conjInv3]
    rw [h1, h2,
      Complex.log_conj (-W k)
        (Complex.slitPlane_arg_ne_pi (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k))),
      Complex.log_conj ((R : ℂ) - W k)
        (Complex.slitPlane_arg_ne_pi (sub_mem_slitPlane_of_pos_of_cut hR (hW k))),
      ← map_sub]
  dsimp [kw58SumLog]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hterm 0, hterm 1, hterm 2, map_add, map_add]

lemma kw58MixedSumLog_conj (i j k : Fin 3) {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    kw58MixedSumLog i j k R (conjInv3 W) = starRingEnd ℂ (kw58MixedSumLog i j k R W) := by
  have hsub : ∀ l : Fin 3,
      Complex.log ((R : ℂ) - conjInv3 W l) = starRingEnd ℂ (Complex.log ((R : ℂ) - W l)) := by
    intro l
    have h : (R : ℂ) - conjInv3 W l = starRingEnd ℂ ((R : ℂ) - W l) := by simp [conjInv3]
    rw [h, Complex.log_conj ((R : ℂ) - W l)
      (Complex.slitPlane_arg_ne_pi (sub_mem_slitPlane_of_pos_of_cut hR (hW l)))]
  have hneg : Complex.log (-conjInv3 W k) = starRingEnd ℂ (Complex.log (-W k)) := by
    have h : -conjInv3 W k = starRingEnd ℂ (-W k) := by simp [conjInv3]
    rw [h, Complex.log_conj (-W k)
      (Complex.slitPlane_arg_ne_pi (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k)))]
  have hRlog : Complex.log (R : ℂ) = starRingEnd ℂ (Complex.log (R : ℂ)) := by
    have h : (R : ℂ) = starRingEnd ℂ (R : ℂ) := by simp
    conv_lhs => rw [h]
    exact Complex.log_conj (R : ℂ) (Complex.slitPlane_arg_ne_pi (ofReal_mem_slitPlane_pos hR))
  dsimp [kw58MixedSumLog]
  rw [hsub i, hsub j, hneg]
  conv_lhs => rw [hRlog]
  simp only [map_sub, map_add]

lemma kw58SumLog_perm (π : Equiv.Perm (Fin 3)) (R : ℝ) (W : Fin 3 → ℂ) :
    kw58SumLog R (permInv3 π W) = kw58SumLog R W := by
  dsimp [kw58SumLog]
  simp only [permInv3_apply_coord]
  exact Equiv.sum_comp (permCoord3 π)
    (fun k => Complex.log (-W k) - Complex.log ((R : ℂ) - W k))

private lemma kw58MixedSumLog_swap (i j k : Fin 3) (R : ℝ) (W : Fin 3 → ℂ) :
    kw58MixedSumLog j i k R W = kw58MixedSumLog i j k R W := by
  dsimp [kw58MixedSumLog]
  ring

private lemma kw58MixedSumLog_120_eq (R : ℝ) (W : Fin 3 → ℂ) :
    kw58MixedSumLog 1 2 0 R W = kw58MixedSumLog 0 1 2 R (permInv3 rotPerm120 W) := by
  rw [permInv3_rotPerm120]
  rfl

private lemma kw58MixedSumLog_201_eq (R : ℝ) (W : Fin 3 → ℂ) :
    kw58MixedSumLog 2 0 1 R W = kw58MixedSumLog 0 1 2 R (permInv3 rotPerm201 W) := by
  rw [permInv3_rotPerm201]
  rfl

private lemma kw58MixedSumLog_distinct_eq_triple {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hki : k ≠ i) (R : ℝ) (W : Fin 3 → ℂ) :
    kw58MixedSumLog i j k R W = kw58MixedSumLog 0 1 2 R W ∨
    kw58MixedSumLog i j k R W = kw58MixedSumLog 1 2 0 R W ∨
    kw58MixedSumLog i j k R W = kw58MixedSumLog 2 0 1 R W := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij hjk hki
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (kw58MixedSumLog_swap 2 0 1 R W))
  · exact Or.inl (kw58MixedSumLog_swap 0 1 2 R W)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (kw58MixedSumLog_swap 1 2 0 R W))

lemma kw58SumLog_scale {s R : ℝ} (hs : 0 < s) (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    kw58SumLog (s * R) (fun k => (s : ℂ) * W k) = kw58SumLog R W := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hlog : ∀ z : ℂ, z ∈ Complex.slitPlane →
      Complex.log ((s : ℂ) * z) = Complex.log (s : ℂ) + Complex.log z := fun z hz =>
    Complex.log_mul hs_ne (Complex.slitPlane_ne_zero hz)
      (by
        rw [Complex.arg_ofReal_of_nonneg hs.le, zero_add]
        exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩)
  have hterm : ∀ k : Fin 3,
      Complex.log (-((s : ℂ) * W k)) - Complex.log (((s * R : ℝ) : ℂ) - (s : ℂ) * W k) =
        Complex.log (-W k) - Complex.log ((R : ℂ) - W k) := fun k => by
    have h1 : -((s : ℂ) * W k) = (s : ℂ) * (-W k) := by ring
    have h2 : (((s * R : ℝ) : ℂ) - (s : ℂ) * W k) = (s : ℂ) * ((R : ℂ) - W k) := by
      push_cast; ring
    rw [h1, h2, hlog (-W k) (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k)),
      hlog ((R : ℂ) - W k) (sub_mem_slitPlane_of_pos_of_cut hR (hW k))]
    ring
  dsimp [kw58SumLog]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]

lemma kw58MixedSumLog_scale (i j k : Fin 3) {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    kw58MixedSumLog i j k (s * R) (fun l => (s : ℂ) * W l) = kw58MixedSumLog i j k R W := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hlog : ∀ z : ℂ, z ∈ Complex.slitPlane →
      Complex.log ((s : ℂ) * z) = Complex.log (s : ℂ) + Complex.log z := fun z hz =>
    Complex.log_mul hs_ne (Complex.slitPlane_ne_zero hz)
      (by
        rw [Complex.arg_ofReal_of_nonneg hs.le, zero_add]
        exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩)
  have hsub : ∀ l : Fin 3,
      Complex.log (((s * R : ℝ) : ℂ) - (s : ℂ) * W l) =
        Complex.log (s : ℂ) + Complex.log ((R : ℂ) - W l) := fun l => by
    have h : (((s * R : ℝ) : ℂ) - (s : ℂ) * W l) = (s : ℂ) * ((R : ℂ) - W l) := by
      push_cast; ring
    rw [h, hlog ((R : ℂ) - W l) (sub_mem_slitPlane_of_pos_of_cut hR (hW l))]
  have hneg : Complex.log (-((s : ℂ) * W k)) = Complex.log (s : ℂ) + Complex.log (-W k) := by
    have h : -((s : ℂ) * W k) = (s : ℂ) * (-W k) := by ring
    rw [h, hlog (-W k) (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k))]
  have hRlog : Complex.log ((s * R : ℝ) : ℂ) = Complex.log (s : ℂ) + Complex.log (R : ℂ) := by
    push_cast
    exact hlog (R : ℂ) (ofReal_mem_slitPlane_pos hR)
  dsimp [kw58MixedSumLog]
  rw [hsub i, hsub j, hneg, hRlog]
  ring

theorem kw58ExplicitSet3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ kw58ExplicitSet3) :
    conjInv3 W ∈ kw58ExplicitSet3 := by
  have hcut := conjInv3_mem_invariantCutDomain3 hW.1
  refine ⟨hcut, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_,
    fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_⟩
  · rw [kw58SumLog_conj hR hW.1, Complex.conj_re]
    apply hW.2.2.1 R hR
    rw [kw58SumLog_conj hR hW.1, Complex.conj_im] at him
    linarith
  · rw [kw58SumLog_conj hR hW.1, Complex.conj_re]
    apply hW.2.1 R hR
    rw [kw58SumLog_conj hR hW.1, Complex.conj_im] at him
    linarith
  · rw [kw58MixedSumLog_conj 0 1 2 hR hW.1, Complex.conj_re]
    apply hW.2.2.2.2.1 R hR
    rw [kw58MixedSumLog_conj 0 1 2 hR hW.1, Complex.conj_im] at him
    linarith
  · rw [kw58MixedSumLog_conj 0 1 2 hR hW.1, Complex.conj_re]
    apply hW.2.2.2.1 R hR
    rw [kw58MixedSumLog_conj 0 1 2 hR hW.1, Complex.conj_im] at him
    linarith
  · rw [kw58MixedSumLog_conj 1 2 0 hR hW.1, Complex.conj_re]
    apply hW.2.2.2.2.2.2.1 R hR
    rw [kw58MixedSumLog_conj 1 2 0 hR hW.1, Complex.conj_im] at him
    linarith
  · rw [kw58MixedSumLog_conj 1 2 0 hR hW.1, Complex.conj_re]
    apply hW.2.2.2.2.2.1 R hR
    rw [kw58MixedSumLog_conj 1 2 0 hR hW.1, Complex.conj_im] at him
    linarith
  · rw [kw58MixedSumLog_conj 2 0 1 hR hW.1, Complex.conj_re]
    apply hW.2.2.2.2.2.2.2.2 R hR
    rw [kw58MixedSumLog_conj 2 0 1 hR hW.1, Complex.conj_im] at him
    linarith
  · rw [kw58MixedSumLog_conj 2 0 1 hR hW.1, Complex.conj_re]
    apply hW.2.2.2.2.2.2.2.1 R hR
    rw [kw58MixedSumLog_conj 2 0 1 hR hW.1, Complex.conj_im] at him
    linarith

theorem kw58ExplicitSet3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ kw58ExplicitSet3) : permInv3 π W ∈ kw58ExplicitSet3 := by
  let σ := permCoord3 π
  have hcut := permInv3_mem_cut3 π hW.1
  have hMp : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → ∀ R : ℝ, 0 < R →
      (kw58MixedSumLog i j k R (permInv3 π W)).im = 2 * Real.pi →
      0 < (kw58MixedSumLog i j k R (permInv3 π W)).re := fun i j k hij hjk hki R hR him => by
    change (kw58MixedSumLog (σ i) (σ j) (σ k) R W).im = 2 * Real.pi at him
    change 0 < (kw58MixedSumLog (σ i) (σ j) (σ k) R W).re
    rcases kw58MixedSumLog_distinct_eq_triple (σ.injective.ne hij) (σ.injective.ne hjk)
        (σ.injective.ne hki) R W with h | h | h
    · rw [h] at him ⊢; exact hW.2.2.2.1 R hR him
    · rw [h] at him ⊢; exact hW.2.2.2.2.2.1 R hR him
    · rw [h] at him ⊢; exact hW.2.2.2.2.2.2.2.1 R hR him
  have hMm : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → ∀ R : ℝ, 0 < R →
      (kw58MixedSumLog i j k R (permInv3 π W)).im = -(2 * Real.pi) →
      0 < (kw58MixedSumLog i j k R (permInv3 π W)).re := fun i j k hij hjk hki R hR him => by
    change (kw58MixedSumLog (σ i) (σ j) (σ k) R W).im = -(2 * Real.pi) at him
    change 0 < (kw58MixedSumLog (σ i) (σ j) (σ k) R W).re
    rcases kw58MixedSumLog_distinct_eq_triple (σ.injective.ne hij) (σ.injective.ne hjk)
        (σ.injective.ne hki) R W with h | h | h
    · rw [h] at him ⊢; exact hW.2.2.2.2.1 R hR him
    · rw [h] at him ⊢; exact hW.2.2.2.2.2.2.1 R hR him
    · rw [h] at him ⊢; exact hW.2.2.2.2.2.2.2.2 R hR him
  refine ⟨hcut, fun R hR him => ?_, fun R hR him => ?_,
    hMp 0 1 2 fin3_ne_01 fin3_ne_12 fin3_ne_20,
    hMm 0 1 2 fin3_ne_01 fin3_ne_12 fin3_ne_20,
    hMp 1 2 0 fin3_ne_12 fin3_ne_20 fin3_ne_01,
    hMm 1 2 0 fin3_ne_12 fin3_ne_20 fin3_ne_01,
    hMp 2 0 1 fin3_ne_20 fin3_ne_01 fin3_ne_12,
    hMm 2 0 1 fin3_ne_20 fin3_ne_01 fin3_ne_12⟩
  · rw [kw58SumLog_perm] at him ⊢
    exact hW.2.1 R hR him
  · rw [kw58SumLog_perm] at him ⊢
    exact hW.2.2.1 R hR him

theorem kw58ExplicitSet3_scale_invariant {s : ℝ} (hs : 0 < s) {W : Fin 3 → ℂ}
    (hW : W ∈ kw58ExplicitSet3) : (fun k => (s : ℂ) * W k) ∈ kw58ExplicitSet3 := by
  have hcut := scale_mem_invariantCutDomain3 hs hW.1
  refine ⟨hcut, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_,
    fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_⟩
  · have hR' : 0 < s⁻¹ * R := mul_pos (inv_pos.mpr hs) hR
    have hmul : s * (s⁻¹ * R) = R := mul_inv_cancel_left₀ hs.ne' R
    rw [← hmul, kw58SumLog_scale hs hR' hW.1] at him ⊢
    exact hW.2.1 _ hR' him
  · have hR' : 0 < s⁻¹ * R := mul_pos (inv_pos.mpr hs) hR
    have hmul : s * (s⁻¹ * R) = R := mul_inv_cancel_left₀ hs.ne' R
    rw [← hmul, kw58SumLog_scale hs hR' hW.1] at him ⊢
    exact hW.2.2.1 _ hR' him
  · have hR' : 0 < s⁻¹ * R := mul_pos (inv_pos.mpr hs) hR
    have hmul : s * (s⁻¹ * R) = R := mul_inv_cancel_left₀ hs.ne' R
    rw [← hmul, kw58MixedSumLog_scale 0 1 2 hs hR' hW.1] at him ⊢
    exact hW.2.2.2.1 _ hR' him
  · have hR' : 0 < s⁻¹ * R := mul_pos (inv_pos.mpr hs) hR
    have hmul : s * (s⁻¹ * R) = R := mul_inv_cancel_left₀ hs.ne' R
    rw [← hmul, kw58MixedSumLog_scale 0 1 2 hs hR' hW.1] at him ⊢
    exact hW.2.2.2.2.1 _ hR' him
  · have hR' : 0 < s⁻¹ * R := mul_pos (inv_pos.mpr hs) hR
    have hmul : s * (s⁻¹ * R) = R := mul_inv_cancel_left₀ hs.ne' R
    rw [← hmul, kw58MixedSumLog_scale 1 2 0 hs hR' hW.1] at him ⊢
    exact hW.2.2.2.2.2.1 _ hR' him
  · have hR' : 0 < s⁻¹ * R := mul_pos (inv_pos.mpr hs) hR
    have hmul : s * (s⁻¹ * R) = R := mul_inv_cancel_left₀ hs.ne' R
    rw [← hmul, kw58MixedSumLog_scale 1 2 0 hs hR' hW.1] at him ⊢
    exact hW.2.2.2.2.2.2.1 _ hR' him
  · have hR' : 0 < s⁻¹ * R := mul_pos (inv_pos.mpr hs) hR
    have hmul : s * (s⁻¹ * R) = R := mul_inv_cancel_left₀ hs.ne' R
    rw [← hmul, kw58MixedSumLog_scale 2 0 1 hs hR' hW.1] at him ⊢
    exact hW.2.2.2.2.2.2.2.1 _ hR' him
  · have hR' : 0 < s⁻¹ * R := mul_pos (inv_pos.mpr hs) hR
    have hmul : s * (s⁻¹ * R) = R := mul_inv_cancel_left₀ hs.ne' R
    rw [← hmul, kw58MixedSumLog_scale 2 0 1 hs hR' hW.1] at him ⊢
    exact hW.2.2.2.2.2.2.2.2 _ hR' him

private lemma sin_arg_sub_arg {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.sin (a.arg - b.arg) = (a.im * b.re - a.re * b.im) / (‖a‖ * ‖b‖) := by
  rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hb, Complex.cos_arg ha, Complex.sin_arg]
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  field_simp [hna, hnb]

private lemma arg_pos_and_lt_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) :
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

private lemma arg_neg_and_gt_neg_pi_of_im_neg {z : ℂ} (hz : z.im < 0) :
    -Real.pi < z.arg ∧ z.arg < 0 :=
  ⟨Complex.neg_pi_lt_arg z, Complex.arg_neg_iff.mpr hz⟩

private lemma arg_eq_zero_of_im_zero_of_re_pos {z : ℂ} (him : z.im = 0) (hre : 0 < z.re) :
    z.arg = 0 :=
  Complex.arg_eq_zero_iff.mpr ⟨hre.le, him⟩

private lemma pos_of_sin_pos_of_gt_neg_pi {θ : ℝ} (hlo : -Real.pi < θ)
    (hsin : 0 < Real.sin θ) : 0 < θ := by
  by_contra hle
  push Not at hle
  have hneg : 0 ≤ -θ := neg_nonneg.mpr hle
  have hle_pi : -θ ≤ Real.pi := by linarith
  have hsin_nn : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi hneg hle_pi
  rw [Real.sin_neg] at hsin_nn
  linarith

private lemma neg_of_sin_neg_of_lt_pi {θ : ℝ} (hhi : θ < Real.pi)
    (hsin : Real.sin θ < 0) : θ < 0 := by
  have h := pos_of_sin_pos_of_gt_neg_pi (θ := -θ) (by linarith)
    (by rw [Real.sin_neg]; linarith)
  linarith

private lemma deltaLogIm_pos_and_lt_pi {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w.im < 0) :
    0 < (-w).arg - ((R : ℂ) - w).arg ∧ (-w).arg - ((R : ℂ) - w).arg < Real.pi := by
  have h1 : 0 < (-w).im := by simp [hw]
  have h2 : 0 < ((R : ℂ) - w).im := by simp [hw]
  have ha1 := arg_pos_and_lt_pi_of_im_pos h1
  have ha2 := arg_pos_and_lt_pi_of_im_pos h2
  have hne1 : -w ≠ 0 := by intro h; rw [h, Complex.zero_im] at h1; exact lt_irrefl 0 h1
  have hne2 : (R : ℂ) - w ≠ 0 := by intro h; rw [h, Complex.zero_im] at h2; exact lt_irrefl 0 h2
  have hsin : 0 < Real.sin ((-w).arg - ((R : ℂ) - w).arg) := by
    rw [sin_arg_sub_arg hne1 hne2]
    have hnum : (-w).im * ((R : ℂ) - w).re - (-w).re * ((R : ℂ) - w).im = R * (-w.im) := by
      simp only [Complex.neg_im, Complex.neg_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hnum]
    exact div_pos (mul_pos hR (neg_pos.mpr hw))
      (mul_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr hne2))
  exact ⟨pos_of_sin_pos_of_gt_neg_pi (by linarith) hsin, by linarith⟩

private lemma deltaLogIm_neg_and_gt_neg_pi {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : 0 < w.im) :
    -Real.pi < (-w).arg - ((R : ℂ) - w).arg ∧ (-w).arg - ((R : ℂ) - w).arg < 0 := by
  have h1 : (-w).im < 0 := by simp [hw]
  have h2 : ((R : ℂ) - w).im < 0 := by simp [hw]
  have ha1 := arg_neg_and_gt_neg_pi_of_im_neg h1
  have ha2 := arg_neg_and_gt_neg_pi_of_im_neg h2
  have hne1 : -w ≠ 0 := by intro h; rw [h, Complex.zero_im] at h1; exact lt_irrefl 0 h1
  have hne2 : (R : ℂ) - w ≠ 0 := by intro h; rw [h, Complex.zero_im] at h2; exact lt_irrefl 0 h2
  have hsin : Real.sin ((-w).arg - ((R : ℂ) - w).arg) < 0 := by
    rw [sin_arg_sub_arg hne1 hne2]
    have hnum : (-w).im * ((R : ℂ) - w).re - (-w).re * ((R : ℂ) - w).im = -(R * w.im) := by
      simp only [Complex.neg_im, Complex.neg_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hR hw))
      (mul_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr hne2))
  exact ⟨by linarith, neg_of_sin_neg_of_lt_pi (by linarith) hsin⟩

private lemma deltaLogIm_eq_zero_of_im_zero {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∉ nonnegRealRay) (him : w.im = 0) :
    (-w).arg - ((R : ℂ) - w).arg = 0 := by
  have hre : w.re < 0 := by
    by_contra hle
    push Not at hle
    exact hw ⟨him, hle⟩
  have h1 : (-w).arg = 0 := arg_eq_zero_of_im_zero_of_re_pos (by simp [him]) (by simp [hre])
  have h2 : ((R : ℂ) - w).arg = 0 :=
    arg_eq_zero_of_im_zero_of_re_pos (by simp [him]) (by simp; linarith)
  rw [h1, h2, sub_self]

private lemma deltaLogIm_mem_Ioo {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ∉ nonnegRealRay) :
    (-w).arg - ((R : ℂ) - w).arg ∈ Set.Ioo (-Real.pi) Real.pi := by
  rcases lt_trichotomy w.im 0 with hneg | hzero | hpos
  · have h := deltaLogIm_pos_and_lt_pi hR hneg
    exact ⟨by linarith [Real.pi_pos], h.2⟩
  · rw [deltaLogIm_eq_zero_of_im_zero hR hw hzero]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  · have h := deltaLogIm_neg_and_gt_neg_pi hR hpos
    exact ⟨h.1, by linarith [Real.pi_pos]⟩

private lemma im_neg_of_deltaLogIm_pos {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ∉ nonnegRealRay)
    (hpos : 0 < (-w).arg - ((R : ℂ) - w).arg) : w.im < 0 := by
  rcases lt_trichotomy w.im 0 with hneg | hzero | himpos
  · exact hneg
  · rw [deltaLogIm_eq_zero_of_im_zero hR hw hzero] at hpos
    exact False.elim (lt_irrefl 0 hpos)
  · linarith [(deltaLogIm_neg_and_gt_neg_pi hR himpos).2]

private lemma arg_sub_strictAnti_of_im_neg {w : ℂ} (hw : w.im < 0) {R₁ R₂ : ℝ} (h12 : R₁ < R₂) :
    ((R₂ : ℂ) - w).arg < ((R₁ : ℂ) - w).arg := by
  have h1 : 0 < ((R₁ : ℂ) - w).im := by simp [hw]
  have h2 : 0 < ((R₂ : ℂ) - w).im := by simp [hw]
  have ha1 := arg_pos_and_lt_pi_of_im_pos h1
  have ha2 := arg_pos_and_lt_pi_of_im_pos h2
  have hne1 : (R₁ : ℂ) - w ≠ 0 := by intro h; rw [h, Complex.zero_im] at h1; exact lt_irrefl 0 h1
  have hne2 : (R₂ : ℂ) - w ≠ 0 := by intro h; rw [h, Complex.zero_im] at h2; exact lt_irrefl 0 h2
  have hsin : 0 < Real.sin (((R₁ : ℂ) - w).arg - ((R₂ : ℂ) - w).arg) := by
    rw [sin_arg_sub_arg hne1 hne2]
    have hnum : ((R₁ : ℂ) - w).im * ((R₂ : ℂ) - w).re -
        ((R₁ : ℂ) - w).re * ((R₂ : ℂ) - w).im = (R₂ - R₁) * (-w.im) := by
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hnum]
    exact div_pos (mul_pos (sub_pos.mpr h12) (neg_pos.mpr hw))
      (mul_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr hne2))
  have hpos := pos_of_sin_pos_of_gt_neg_pi (by linarith) hsin
  linarith

private lemma deltaLogIm_strictMono_of_im_neg {w : ℂ} (hw : w.im < 0) {R₁ R₂ : ℝ} (h12 : R₁ < R₂) :
    (-w).arg - ((R₁ : ℂ) - w).arg < (-w).arg - ((R₂ : ℂ) - w).arg :=
  sub_lt_sub_left (arg_sub_strictAnti_of_im_neg hw h12) _

private lemma arg_sub_lt_of_im_neg {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w.im < 0) :
    0 < ((R : ℂ) - w).arg ∧ ((R : ℂ) - w).arg < (-w).arg := by
  have ha := arg_pos_and_lt_pi_of_im_pos (z := (R : ℂ) - w) (by simp [hw])
  have hb := deltaLogIm_pos_and_lt_pi hR hw
  exact ⟨ha.1, by linarith⟩

private lemma arg_sub_gt_of_im_pos {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : 0 < w.im) :
    (-w).arg < ((R : ℂ) - w).arg ∧ ((R : ℂ) - w).arg < 0 := by
  have ha := arg_neg_and_gt_neg_pi_of_im_neg (z := (R : ℂ) - w) (by simp [hw])
  have hb := deltaLogIm_neg_and_gt_neg_pi hR hw
  exact ⟨by linarith, ha.2⟩

lemma kw58SumLog_im_lt_two_pi_of_not_all_im_neg {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3)
    (hnot : ¬ ∀ k : Fin 3, (W k).im < 0) {R : ℝ} (hR : 0 < R) :
    (kw58SumLog R W).im < 2 * Real.pi := by
  push Not at hnot
  obtain ⟨k₀, hk₀⟩ := hnot
  have hlt : ∀ k : Fin 3, (-W k).arg - ((R : ℂ) - W k).arg < Real.pi :=
    fun k => (deltaLogIm_mem_Ioo hR (hW k)).2
  have hk₀_le : (-W k₀).arg - ((R : ℂ) - W k₀).arg ≤ 0 := by
    rcases eq_or_lt_of_le hk₀ with him0 | himpos
    · rw [deltaLogIm_eq_zero_of_im_zero hR (hW k₀) him0.symm]
    · exact (deltaLogIm_neg_and_gt_neg_pi hR himpos).2.le
  rw [kw58SumLog_im, Fin.sum_univ_three]
  fin_cases k₀ <;> dsimp at hk₀_le <;> linarith [hlt 0, hlt 1, hlt 2]

lemma kw58SumLog_im_gt_neg_two_pi_of_not_all_im_pos {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3)
    (hnot : ¬ ∀ k : Fin 3, 0 < (W k).im) {R : ℝ} (hR : 0 < R) :
    -(2 * Real.pi) < (kw58SumLog R W).im := by
  have hnot' : ¬ ∀ k : Fin 3, (conjInv3 W k).im < 0 := fun h =>
    hnot fun k => by simpa [conjInv3] using h k
  have hlt := kw58SumLog_im_lt_two_pi_of_not_all_im_neg
    (conjInv3_mem_invariantCutDomain3 hW) hnot' hR
  rw [kw58SumLog_conj hR hW, Complex.conj_im] at hlt
  linarith

lemma kw58MixedSumLog_im_lt_two_pi_of_not_octant (i j k : Fin 3) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) (hnot : ¬ ((W i).im < 0 ∧ (W j).im < 0 ∧ 0 < (W k).im))
    {R : ℝ} (hR : 0 < R) :
    (kw58MixedSumLog i j k R W).im < 2 * Real.pi := by
  have hsub_le_pi : ∀ l : Fin 3, ((R : ℂ) - W l).arg < Real.pi := fun l =>
    lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.slitPlane_arg_ne_pi (sub_mem_slitPlane_of_pos_of_cut hR (hW l)))
  have hneg_ge : -Real.pi < (-W k).arg := Complex.neg_pi_lt_arg (-W k)
  rw [kw58MixedSumLog_im i j k hR W]
  by_cases hi : (W i).im < 0
  · by_cases hj : (W j).im < 0
    · have hk : (W k).im ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hnot ⟨hi, hj, hpos⟩
      have hk_nn : 0 ≤ (-W k).arg := by
        rcases eq_or_lt_of_le hk with him0 | himneg
        · have hre : (W k).re < 0 := by
            by_contra hle; push Not at hle; exact hW k ⟨him0, hle⟩
          rw [arg_eq_zero_of_im_zero_of_re_pos (by simp [him0]) (by simp [hre])]
        · exact (arg_pos_and_lt_pi_of_im_pos (by simp [himneg])).1.le
      linarith [hsub_le_pi i, hsub_le_pi j]
    · push Not at hj
      have hj_le : ((R : ℂ) - W j).arg ≤ 0 := by
        rcases eq_or_lt_of_le hj with him0 | himpos
        · have hre : (W j).re < 0 := by
            by_contra hle; push Not at hle; exact hW j ⟨him0.symm, hle⟩
          rw [arg_eq_zero_of_im_zero_of_re_pos (by simp [him0.symm]) (by simp; linarith)]
        · exact (arg_sub_gt_of_im_pos hR himpos).2.le
      linarith [hsub_le_pi i]
  · push Not at hi
    have hi_le : ((R : ℂ) - W i).arg ≤ 0 := by
      rcases eq_or_lt_of_le hi with him0 | himpos
      · have hre : (W i).re < 0 := by
          by_contra hle; push Not at hle; exact hW i ⟨him0.symm, hle⟩
        rw [arg_eq_zero_of_im_zero_of_re_pos (by simp [him0.symm]) (by simp; linarith)]
      · exact (arg_sub_gt_of_im_pos hR himpos).2.le
    linarith [hsub_le_pi j]

lemma kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant (i j k : Fin 3) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) (hnot : ¬ (0 < (W i).im ∧ 0 < (W j).im ∧ (W k).im < 0))
    {R : ℝ} (hR : 0 < R) :
    -(2 * Real.pi) < (kw58MixedSumLog i j k R W).im := by
  have hnot' : ¬ ((conjInv3 W i).im < 0 ∧ (conjInv3 W j).im < 0 ∧ 0 < (conjInv3 W k).im) :=
    fun h => hnot ⟨by simpa [conjInv3] using h.1, by simpa [conjInv3] using h.2.1,
      by simpa [conjInv3] using h.2.2⟩
  have hlt := kw58MixedSumLog_im_lt_two_pi_of_not_octant i j k
    (conjInv3_mem_invariantCutDomain3 hW) hnot' hR
  rw [kw58MixedSumLog_conj i j k hR hW, Complex.conj_im] at hlt
  linarith

lemma invExpMap3_im_neg_iff {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3) (k : Fin 3) :
    (invExpMap3 Z k).im < 0 ↔ 0 < (Z k).im := by
  have hk := abs_lt.mp (hZ k)
  dsimp [invExpMap3]
  rw [Complex.exp_im, neg_lt_zero]
  constructor
  · intro hmul
    have hsin : 0 < Real.sin (Z k).im :=
      pos_of_mul_pos_right hmul (Real.exp_pos _).le
    by_contra hle
    push Not at hle
    have hsn : Real.sin (Z k).im ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hk.1.le
    linarith
  · intro hpos
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hpos hk.2)

lemma invExpMap3_im_pos_iff {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3) (k : Fin 3) :
    0 < (invExpMap3 Z k).im ↔ (Z k).im < 0 := by
  have hk := abs_lt.mp (hZ k)
  dsimp [invExpMap3]
  rw [Complex.exp_im, Left.neg_pos_iff]
  constructor
  · intro hmul
    have hsin : Real.sin (Z k).im < 0 := by
      by_contra hge
      push Not at hge
      linarith [mul_nonneg (Real.exp_pos (Z k).re).le hge]
    by_contra hge
    push Not at hge
    have hsn : 0 ≤ Real.sin (Z k).im := Real.sin_nonneg_of_nonneg_of_le_pi hge hk.2.le
    linarith
  · intro hneg
    have hsin : Real.sin (Z k).im < 0 := by
      have hp : 0 < Real.sin (-(Z k).im) :=
        Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg) (by linarith)
      rw [Real.sin_neg] at hp
      linarith
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin

lemma invExpMap3_im_eq_zero_iff {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3) (k : Fin 3) :
    (invExpMap3 Z k).im = 0 ↔ (Z k).im = 0 := by
  constructor
  · intro h0
    rcases lt_trichotomy (Z k).im 0 with hneg | hz | hpos
    · linarith [(invExpMap3_im_pos_iff hZ k).mpr hneg]
    · exact hz
    · linarith [(invExpMap3_im_neg_iff hZ k).mpr hpos]
  · intro h0
    dsimp [invExpMap3]
    rw [Complex.exp_im, h0, Real.sin_zero, mul_zero, neg_zero]

lemma neg_invExpMap3_arg {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3) (k : Fin 3) :
    (-invExpMap3 Z k).arg = (Z k).im := by
  have hk := abs_lt.mp (hZ k)
  dsimp [invExpMap3]
  rw [neg_neg, ← Complex.log_im, Complex.log_exp hk.1 hk.2.le]

lemma deltaLogIm_invExpMap3_bounds {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3)
    {R : ℝ} (hR : 0 < R) (k : Fin 3) :
    (0 < (Z k).im →
      0 < (-invExpMap3 Z k).arg - ((R : ℂ) - invExpMap3 Z k).arg ∧
      (-invExpMap3 Z k).arg - ((R : ℂ) - invExpMap3 Z k).arg < (Z k).im) ∧
    ((Z k).im < 0 →
      (Z k).im < (-invExpMap3 Z k).arg - ((R : ℂ) - invExpMap3 Z k).arg ∧
      (-invExpMap3 Z k).arg - ((R : ℂ) - invExpMap3 Z k).arg < 0) ∧
    ((Z k).im = 0 → (-invExpMap3 Z k).arg - ((R : ℂ) - invExpMap3 Z k).arg = 0) := by
  have hcut := invExpMap3_mem_invariantCutDomain3 hZ
  refine ⟨fun hpos => ?_, fun hneg => ?_, fun h0 => ?_⟩
  · have him := (invExpMap3_im_neg_iff hZ k).mpr hpos
    have h1 := deltaLogIm_pos_and_lt_pi hR him
    have h2 := arg_pos_and_lt_pi_of_im_pos (z := (R : ℂ) - invExpMap3 Z k) (by simp [him])
    rw [neg_invExpMap3_arg hZ k] at h1 ⊢
    exact ⟨h1.1, by linarith⟩
  · have him := (invExpMap3_im_pos_iff hZ k).mpr hneg
    have h1 := deltaLogIm_neg_and_gt_neg_pi hR him
    have h2 := arg_neg_and_gt_neg_pi_of_im_neg (z := (R : ℂ) - invExpMap3 Z k) (by simp [him])
    rw [neg_invExpMap3_arg hZ k] at h1 ⊢
    exact ⟨by linarith, h1.2⟩
  · exact deltaLogIm_eq_zero_of_im_zero hR (hcut k) ((invExpMap3_im_eq_zero_iff hZ k).mpr h0)

lemma convex_centralPolytope3 : Convex ℝ centralPolytope3 := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  have hpi_comb : a * Real.pi + b * Real.pi = Real.pi := by linear_combination Real.pi * hab
  have h2pi_comb : a * (2 * Real.pi) + b * (2 * Real.pi) = 2 * Real.pi := by
    linear_combination (2 * Real.pi) * hab
  have hstrip : a • θ₁ + b • θ₂ ∈ logStripBase3 := fun k => by
    have h1 := abs_lt.mp (hθ₁.1 k)
    have h2 := abs_lt.mp (hθ₂.1 k)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_lt]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      constructor <;> linarith [h2.1, h2.2]
    · have hlo1 : a * (-Real.pi) < a * θ₁ k := mul_lt_mul_of_pos_left h1.1 ha_pos
      have hlo2 : b * (-Real.pi) ≤ b * θ₂ k := mul_le_mul_of_nonneg_left h2.1.le hb
      have hhi1 : a * θ₁ k < a * Real.pi := mul_lt_mul_of_pos_left h1.2 ha_pos
      have hhi2 : b * θ₂ k ≤ b * Real.pi := mul_le_mul_of_nonneg_left h2.2.le hb
      constructor <;> linarith
  have hlin : ∀ c₀ c₁ c₂ : ℝ,
      |c₀ * (a * θ₁ 0 + b * θ₂ 0) + c₁ * (a * θ₁ 1 + b * θ₂ 1) + c₂ * (a * θ₁ 2 + b * θ₂ 2)| ≤
        a * |c₀ * θ₁ 0 + c₁ * θ₁ 1 + c₂ * θ₁ 2| + b * |c₀ * θ₂ 0 + c₁ * θ₂ 1 + c₂ * θ₂ 2| := by
    intro c₀ c₁ c₂
    have heq : c₀ * (a * θ₁ 0 + b * θ₂ 0) + c₁ * (a * θ₁ 1 + b * θ₂ 1) +
        c₂ * (a * θ₁ 2 + b * θ₂ 2) =
        a * (c₀ * θ₁ 0 + c₁ * θ₁ 1 + c₂ * θ₁ 2) + b * (c₀ * θ₂ 0 + c₁ * θ₂ 1 + c₂ * θ₂ 2) := by
      ring
    rw [heq]
    calc |a * (c₀ * θ₁ 0 + c₁ * θ₁ 1 + c₂ * θ₁ 2) + b * (c₀ * θ₂ 0 + c₁ * θ₂ 1 + c₂ * θ₂ 2)|
        ≤ |a * (c₀ * θ₁ 0 + c₁ * θ₁ 1 + c₂ * θ₁ 2)| +
            |b * (c₀ * θ₂ 0 + c₁ * θ₂ 1 + c₂ * θ₂ 2)| := abs_add_le _ _
      _ = a * |c₀ * θ₁ 0 + c₁ * θ₁ 1 + c₂ * θ₁ 2| + b * |c₀ * θ₂ 0 + c₁ * θ₂ 1 + c₂ * θ₂ 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨hstrip, ?_, ?_, ?_, ?_⟩
  · have h := hlin 1 1 1
    simp only [one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    nlinarith [hθ₁.2.1, hθ₂.2.1]
  · have h := hlin 1 1 (-1)
    have h1 : (a • θ₁ + b • θ₂) 0 + (a • θ₁ + b • θ₂) 1 - (a • θ₁ + b • θ₂) 2 =
        1 * (a * θ₁ 0 + b * θ₂ 0) + 1 * (a * θ₁ 1 + b * θ₂ 1) + -1 * (a * θ₁ 2 + b * θ₂ 2) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1]
    have h2 : |1 * θ₁ 0 + 1 * θ₁ 1 + -1 * θ₁ 2| ≤ 2 * Real.pi := by
      rw [show 1 * θ₁ 0 + 1 * θ₁ 1 + -1 * θ₁ 2 = θ₁ 0 + θ₁ 1 - θ₁ 2 by ring]
      exact hθ₁.2.2.1
    have h3 : |1 * θ₂ 0 + 1 * θ₂ 1 + -1 * θ₂ 2| ≤ 2 * Real.pi := by
      rw [show 1 * θ₂ 0 + 1 * θ₂ 1 + -1 * θ₂ 2 = θ₂ 0 + θ₂ 1 - θ₂ 2 by ring]
      exact hθ₂.2.2.1
    nlinarith
  · have h := hlin (-1) 1 1
    have h1 : (a • θ₁ + b • θ₂) 1 + (a • θ₁ + b • θ₂) 2 - (a • θ₁ + b • θ₂) 0 =
        -1 * (a * θ₁ 0 + b * θ₂ 0) + 1 * (a * θ₁ 1 + b * θ₂ 1) + 1 * (a * θ₁ 2 + b * θ₂ 2) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1]
    have h2 : |-1 * θ₁ 0 + 1 * θ₁ 1 + 1 * θ₁ 2| ≤ 2 * Real.pi := by
      rw [show -1 * θ₁ 0 + 1 * θ₁ 1 + 1 * θ₁ 2 = θ₁ 1 + θ₁ 2 - θ₁ 0 by ring]
      exact hθ₁.2.2.2.1
    have h3 : |-1 * θ₂ 0 + 1 * θ₂ 1 + 1 * θ₂ 2| ≤ 2 * Real.pi := by
      rw [show -1 * θ₂ 0 + 1 * θ₂ 1 + 1 * θ₂ 2 = θ₂ 1 + θ₂ 2 - θ₂ 0 by ring]
      exact hθ₂.2.2.2.1
    nlinarith
  · have h := hlin 1 (-1) 1
    have h1 : (a • θ₁ + b • θ₂) 2 + (a • θ₁ + b • θ₂) 0 - (a • θ₁ + b • θ₂) 1 =
        1 * (a * θ₁ 0 + b * θ₂ 0) + -1 * (a * θ₁ 1 + b * θ₂ 1) + 1 * (a * θ₁ 2 + b * θ₂ 2) := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1]
    have h2 : |1 * θ₁ 0 + -1 * θ₁ 1 + 1 * θ₁ 2| ≤ 2 * Real.pi := by
      rw [show 1 * θ₁ 0 + -1 * θ₁ 1 + 1 * θ₁ 2 = θ₁ 2 + θ₁ 0 - θ₁ 1 by ring]
      exact hθ₁.2.2.2.2
    have h3 : |1 * θ₂ 0 + -1 * θ₂ 1 + 1 * θ₂ 2| ≤ 2 * Real.pi := by
      rw [show 1 * θ₂ 0 + -1 * θ₂ 1 + 1 * θ₂ 2 = θ₂ 2 + θ₂ 0 - θ₂ 1 by ring]
      exact hθ₂.2.2.2.2
    nlinarith

lemma centralPolytope3_subset_logStripBase3 : centralPolytope3 ⊆ logStripBase3 :=
  fun _ h => h.1

lemma zero_mem_centralPolytope3 : (0 : Fin 3 → ℝ) ∈ centralPolytope3 := by
  refine ⟨fun _ => by simpa [abs_zero] using Real.pi_pos, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Pi.zero_apply, add_zero, sub_zero, abs_zero] <;> positivity

lemma kw58SumLog_im_lt_two_pi_of_sum_le {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3)
    (hpos : ∀ k : Fin 3, 0 < (Z k).im) (hle : ∑ k : Fin 3, (Z k).im ≤ 2 * Real.pi)
    {R : ℝ} (hR : 0 < R) :
    (kw58SumLog R (invExpMap3 Z)).im < 2 * Real.pi := by
  have hb := fun k => (deltaLogIm_invExpMap3_bounds hZ hR k).1 (hpos k)
  rw [kw58SumLog_im, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hle
  linarith [(hb 0).2, (hb 1).2, (hb 2).2]

lemma kw58MixedSumLog_im_lt_two_pi_of_sub_le {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3)
    (h0 : 0 < (Z 0).im) (h1 : 0 < (Z 1).im)
    (hle : (Z 0).im + (Z 1).im - (Z 2).im ≤ 2 * Real.pi) {R : ℝ} (hR : 0 < R) :
    (kw58MixedSumLog 0 1 2 R (invExpMap3 Z)).im < 2 * Real.pi := by
  have ha0 := arg_sub_lt_of_im_neg hR ((invExpMap3_im_neg_iff hZ 0).mpr h0)
  have ha1 := arg_sub_lt_of_im_neg hR ((invExpMap3_im_neg_iff hZ 1).mpr h1)
  rw [neg_invExpMap3_arg hZ 0] at ha0
  rw [neg_invExpMap3_arg hZ 1] at ha1
  rw [kw58MixedSumLog_im 0 1 2 hR (invExpMap3 Z), neg_invExpMap3_arg hZ 2]
  linarith [ha0.2, ha1.2]

private lemma invExpMap3_centralPolytope3_sumLog_bounds {Z : Fin 3 → ℂ}
    (hZ : Z ∈ TubeDomain centralPolytope3) {R : ℝ} (hR : 0 < R) :
    -(2 * Real.pi) < (kw58SumLog R (invExpMap3 Z)).im ∧
    (kw58SumLog R (invExpMap3 Z)).im < 2 * Real.pi := by
  have hstrip : Z ∈ TubeDomain logStripBase3 := centralPolytope3_subset_logStripBase3 hZ
  have hcut := invExpMap3_mem_invariantCutDomain3 hstrip
  constructor
  · by_cases hpos : ∀ k : Fin 3, 0 < (invExpMap3 Z k).im
    · have him_neg : ∀ k : Fin 3, (Z k).im < 0 :=
        fun k => (invExpMap3_im_pos_iff hstrip k).mp (hpos k)
      have h0 := ((deltaLogIm_invExpMap3_bounds hstrip hR 0).2.1 (him_neg 0)).1
      have h1 := ((deltaLogIm_invExpMap3_bounds hstrip hR 1).2.1 (him_neg 1)).1
      have h2 := ((deltaLogIm_invExpMap3_bounds hstrip hR 2).2.1 (him_neg 2)).1
      rw [kw58SumLog_im, Fin.sum_univ_three]
      linarith [(abs_le.mp hZ.2.1).1]
    · exact kw58SumLog_im_gt_neg_two_pi_of_not_all_im_pos hcut hpos hR
  · by_cases hneg : ∀ k : Fin 3, (invExpMap3 Z k).im < 0
    · have him_pos : ∀ k : Fin 3, 0 < (Z k).im :=
        fun k => (invExpMap3_im_neg_iff hstrip k).mp (hneg k)
      have hle : ∑ k : Fin 3, (Z k).im ≤ 2 * Real.pi := by
        rw [Fin.sum_univ_three]
        exact (abs_le.mp hZ.2.1).2
      exact kw58SumLog_im_lt_two_pi_of_sum_le hstrip him_pos hle hR
    · exact kw58SumLog_im_lt_two_pi_of_not_all_im_neg hcut hneg hR

private lemma invExpMap3_centralPolytope3_mixed012_bounds {Z : Fin 3 → ℂ}
    (hZ : Z ∈ TubeDomain centralPolytope3) {R : ℝ} (hR : 0 < R) :
    -(2 * Real.pi) < (kw58MixedSumLog 0 1 2 R (invExpMap3 Z)).im ∧
    (kw58MixedSumLog 0 1 2 R (invExpMap3 Z)).im < 2 * Real.pi := by
  have hstrip : Z ∈ TubeDomain logStripBase3 := centralPolytope3_subset_logStripBase3 hZ
  have hcut := invExpMap3_mem_invariantCutDomain3 hstrip
  constructor
  · by_cases hoct : 0 < (invExpMap3 Z 0).im ∧ 0 < (invExpMap3 Z 1).im ∧ (invExpMap3 Z 2).im < 0
    · have ha0 := (arg_sub_gt_of_im_pos hR hoct.1).1
      have ha1 := (arg_sub_gt_of_im_pos hR hoct.2.1).1
      rw [neg_invExpMap3_arg hstrip 0] at ha0
      rw [neg_invExpMap3_arg hstrip 1] at ha1
      rw [kw58MixedSumLog_im 0 1 2 hR (invExpMap3 Z), neg_invExpMap3_arg hstrip 2]
      linarith [(abs_le.mp hZ.2.2.1).1]
    · exact kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 0 1 2 hcut hoct hR
  · by_cases hoct : (invExpMap3 Z 0).im < 0 ∧ (invExpMap3 Z 1).im < 0 ∧ 0 < (invExpMap3 Z 2).im
    · exact kw58MixedSumLog_im_lt_two_pi_of_sub_le hstrip
        ((invExpMap3_im_neg_iff hstrip 0).mp hoct.1)
        ((invExpMap3_im_neg_iff hstrip 1).mp hoct.2.1)
        (abs_le.mp hZ.2.2.1).2 hR
    · exact kw58MixedSumLog_im_lt_two_pi_of_not_octant 0 1 2 hcut hoct hR

private lemma permInv3_centralPolytope3 (π : Equiv.Perm (Fin 3)) {Z : Fin 3 → ℂ}
    (hZ : Z ∈ TubeDomain centralPolytope3) :
    ∃ Z' ∈ TubeDomain centralPolytope3, permInv3 π (invExpMap3 Z) = invExpMap3 Z' := by
  let σ := permCoord3 π
  refine ⟨fun k => Z (σ k), ?_, rfl⟩
  have hstrip : (fun k => (Z (σ k)).im) ∈ logStripBase3 := fun k => hZ.1 (σ k)
  have hsum : (Z (σ 0)).im + (Z (σ 1)).im + (Z (σ 2)).im =
      (Z 0).im + (Z 1).im + (Z 2).im := by
    have hs := Equiv.sum_comp σ (fun k => (Z k).im)
    simpa [Fin.sum_univ_three] using hs
  have hdiff : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
      |(Z i).im + (Z j).im - (Z k).im| ≤ 2 * Real.pi := fun i j k hij hjk hki => by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij hjk hki
    · exact hZ.2.2.1
    · change |(Z 0).im + (Z 2).im - (Z 1).im| ≤ 2 * Real.pi
      rw [add_comm (Z 0).im (Z 2).im]; exact hZ.2.2.2.2
    · change |(Z 1).im + (Z 0).im - (Z 2).im| ≤ 2 * Real.pi
      rw [add_comm (Z 1).im (Z 0).im]; exact hZ.2.2.1
    · exact hZ.2.2.2.1
    · exact hZ.2.2.2.2
    · change |(Z 2).im + (Z 1).im - (Z 0).im| ≤ 2 * Real.pi
      rw [add_comm (Z 2).im (Z 1).im]; exact hZ.2.2.2.1
  refine ⟨hstrip, ?_, ?_, ?_, ?_⟩
  · rw [hsum]; exact hZ.2.1
  · exact hdiff (σ 0) (σ 1) (σ 2) (σ.injective.ne fin3_ne_01)
      (σ.injective.ne fin3_ne_12) (σ.injective.ne fin3_ne_20)
  · exact hdiff (σ 1) (σ 2) (σ 0) (σ.injective.ne fin3_ne_12)
      (σ.injective.ne fin3_ne_20) (σ.injective.ne fin3_ne_01)
  · exact hdiff (σ 2) (σ 0) (σ 1) (σ.injective.ne fin3_ne_20)
      (σ.injective.ne fin3_ne_01) (σ.injective.ne fin3_ne_12)

lemma invExpMap3_tubeDomain_centralPolytope3_subset_kw58ExplicitSet3 :
    invExpMap3 '' TubeDomain centralPolytope3 ⊆ kw58ExplicitSet3 := by
  rintro _ ⟨Z, hZ, rfl⟩
  have hstrip : Z ∈ TubeDomain logStripBase3 := centralPolytope3_subset_logStripBase3 hZ
  have hcut := invExpMap3_mem_invariantCutDomain3 hstrip
  obtain ⟨Z₁, hZ₁, hperm₁⟩ := permInv3_centralPolytope3 rotPerm120 hZ
  obtain ⟨Z₂, hZ₂, hperm₂⟩ := permInv3_centralPolytope3 rotPerm201 hZ
  refine ⟨hcut, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_,
    fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_⟩
  · linarith [(invExpMap3_centralPolytope3_sumLog_bounds hZ hR).2]
  · linarith [(invExpMap3_centralPolytope3_sumLog_bounds hZ hR).1]
  · linarith [(invExpMap3_centralPolytope3_mixed012_bounds hZ hR).2]
  · linarith [(invExpMap3_centralPolytope3_mixed012_bounds hZ hR).1]
  · rw [kw58MixedSumLog_120_eq, hperm₁] at him
    linarith [(invExpMap3_centralPolytope3_mixed012_bounds hZ₁ hR).2]
  · rw [kw58MixedSumLog_120_eq, hperm₁] at him
    linarith [(invExpMap3_centralPolytope3_mixed012_bounds hZ₁ hR).1]
  · rw [kw58MixedSumLog_201_eq, hperm₂] at him
    linarith [(invExpMap3_centralPolytope3_mixed012_bounds hZ₂ hR).2]
  · rw [kw58MixedSumLog_201_eq, hperm₂] at him
    linarith [(invExpMap3_centralPolytope3_mixed012_bounds hZ₂ hR).1]

private lemma tendsto_arg_sub_nat_inv {w : ℂ} (hw : w ∉ nonnegRealRay) :
    Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - w).arg) atTop (𝓝 (-w).arg) := by
  have hslit : -w ∈ Complex.slitPlane := notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp hw
  have h0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Function.comp_def, Complex.ofReal_zero] using h1
  have hsub : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - w) atTop (𝓝 (-w)) := by
    simpa [zero_sub] using h0.sub tendsto_const_nhds
  exact (Complex.continuousAt_arg hslit).tendsto.comp hsub

private lemma tendsto_arg_sub_nat_add_two (w : ℂ) :
    Tendsto (fun n : ℕ => ((((n : ℝ) + 2 : ℝ) : ℂ) - w).arg) atTop (𝓝 0) := by
  have hpos : ∀ n : ℕ, 0 < (n : ℝ) + 2 := fun n => by positivity
  have heq : (fun n : ℕ => ((((n : ℝ) + 2 : ℝ) : ℂ) - w).arg) =
      fun n : ℕ => (1 - w / (((n : ℝ) + 2 : ℝ) : ℂ)).arg := by
    ext n
    have hne : ((((n : ℝ) + 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos n).ne'
    have hmul : ((((n : ℝ) + 2 : ℝ) : ℂ)) * (1 - w / (((n : ℝ) + 2 : ℝ) : ℂ)) =
        ((((n : ℝ) + 2 : ℝ) : ℂ)) - w := by
      field_simp [hne]
    rw [← hmul, Complex.arg_real_mul _ (hpos n)]
  rw [heq]
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => ((((n : ℝ) + 2 : ℝ) : ℂ))⁻¹) atTop (𝓝 (0 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp htop
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using h2
  have h1m : Tendsto (fun n : ℕ => (1 : ℂ) - w / (((n : ℝ) + 2 : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hdiv : Tendsto (fun n : ℕ => w * ((((n : ℝ) + 2 : ℝ) : ℂ))⁻¹) atTop (𝓝 (0 : ℂ)) := by
      simpa using tendsto_const_nhds.mul hinv
    simpa [div_eq_mul_inv, sub_zero] using tendsto_const_nhds.sub hdiv
  have harg := (Complex.continuousAt_arg (by simp : (1 : ℂ) ∈ Complex.slitPlane)).tendsto.comp h1m
  simpa only [Function.comp_def, Complex.arg_one] using harg

private lemma continuousAt_log_neg_coord (k : Fin 3) (R : ℝ) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => Complex.log (-p.2 k)) (R, W) := by
  have hlog : ContinuousAt Complex.log (-W k) :=
    (Complex.differentiableAt_log
      (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k))).continuousAt
  have harg : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => -p.2 k) (R, W) :=
    ((continuous_apply k).comp continuous_snd).neg.continuousAt
  exact ContinuousAt.comp (g := Complex.log) (f := fun p : ℝ × (Fin 3 → ℂ) => -p.2 k) hlog harg

private lemma continuousAt_log_sub_coord (k : Fin 3) {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => Complex.log ((p.1 : ℂ) - p.2 k)) (R, W) := by
  have hlog : ContinuousAt Complex.log ((R : ℂ) - W k) :=
    (Complex.differentiableAt_log (sub_mem_slitPlane_of_pos_of_cut hR (hW k))).continuousAt
  have harg : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => (p.1 : ℂ) - p.2 k) (R, W) :=
    ((Complex.continuous_ofReal.comp continuous_fst).sub
      ((continuous_apply k).comp continuous_snd)).continuousAt
  exact ContinuousAt.comp (g := Complex.log)
    (f := fun p : ℝ × (Fin 3 → ℂ) => (p.1 : ℂ) - p.2 k) hlog harg

private lemma continuousAt_kw58SumLog {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => kw58SumLog p.1 p.2) (R, W) := by
  have hterm : ∀ k : Fin 3, ContinuousAt
      (fun p : ℝ × (Fin 3 → ℂ) => Complex.log (-p.2 k) - Complex.log ((p.1 : ℂ) - p.2 k))
      (R, W) := fun k => (continuousAt_log_neg_coord k R hW).sub
        (continuousAt_log_sub_coord k hR hW)
  have hsum : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) =>
      (Complex.log (-p.2 0) - Complex.log ((p.1 : ℂ) - p.2 0)) +
      (Complex.log (-p.2 1) - Complex.log ((p.1 : ℂ) - p.2 1)) +
      (Complex.log (-p.2 2) - Complex.log ((p.1 : ℂ) - p.2 2))) (R, W) :=
    ((hterm 0).add (hterm 1)).add (hterm 2)
  simpa only [kw58SumLog, Fin.sum_univ_three] using hsum

private lemma continuousAt_kw58MixedSumLog (i j k : Fin 3) {R : ℝ} (hR : 0 < R)
    {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => kw58MixedSumLog i j k p.1 p.2) (R, W) := by
  have hRc : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => Complex.log (p.1 : ℂ)) (R, W) :=
    ContinuousAt.comp (g := Complex.log) (f := fun p : ℝ × (Fin 3 → ℂ) => (p.1 : ℂ))
      (Complex.differentiableAt_log (ofReal_mem_slitPlane_pos hR)).continuousAt
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt
  exact (((continuousAt_log_sub_coord i hR hW).add
    (continuousAt_log_sub_coord j hR hW)).sub (continuousAt_log_neg_coord k R hW)).sub hRc

lemma existsUnique_kw58SumLog_im_eq_two_pi {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3)
    (hpos : ∀ k : Fin 3, 0 < (Z k).im) (hgt : 2 * Real.pi < ∑ k : Fin 3, (Z k).im) :
    ∃! R : ℝ, 0 < R ∧ (kw58SumLog R (invExpMap3 Z)).im = 2 * Real.pi := by
  let W := invExpMap3 Z
  have hcut := invExpMap3_mem_invariantCutDomain3 hZ
  have him_neg : ∀ k : Fin 3, (W k).im < 0 := fun k => (invExpMap3_im_neg_iff hZ k).mpr (hpos k)
  have hmono : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ → (kw58SumLog R₁ W).im < (kw58SumLog R₂ W).im :=
    fun _ h12 => by
      rw [kw58SumLog_im, kw58SumLog_im, Fin.sum_univ_three, Fin.sum_univ_three]
      linarith [deltaLogIm_strictMono_of_im_neg (him_neg 0) h12,
        deltaLogIm_strictMono_of_im_neg (him_neg 1) h12,
        deltaLogIm_strictMono_of_im_neg (him_neg 2) h12]
  have hlim_lo : Tendsto (fun n : ℕ => (kw58SumLog (1 / ((n : ℝ) + 1)) W).im) atTop (𝓝 0) := by
    have hterm : ∀ k : Fin 3, Tendsto
        (fun n : ℕ => (-W k).arg - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - W k).arg) atTop (𝓝 0) :=
      fun k => by
        simpa [sub_self] using
          (tendsto_const_nhds (x := (-W k).arg)).sub (tendsto_arg_sub_nat_inv (w := W k) (hcut k))
    have h1 := ((hterm 0).add (hterm 1)).add (hterm 2)
    have heq : (fun n : ℕ => (kw58SumLog (1 / ((n : ℝ) + 1)) W).im) = fun n : ℕ =>
        ((-W 0).arg - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - W 0).arg) +
        ((-W 1).arg - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - W 1).arg) +
        ((-W 2).arg - (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - W 2).arg) := by
      ext n
      rw [kw58SumLog_im, Fin.sum_univ_three]
    rw [heq]
    simpa using h1
  have hlim_hi : Tendsto (fun n : ℕ => (kw58SumLog ((n : ℝ) + 2) W).im) atTop
      (𝓝 (∑ k : Fin 3, (Z k).im)) := by
    have hterm : ∀ k : Fin 3, Tendsto
        (fun n : ℕ => (-W k).arg - ((((n : ℝ) + 2 : ℝ) : ℂ) - W k).arg)
        atTop (𝓝 (Z k).im) := fun k => by
      have ha := tendsto_arg_sub_nat_add_two (W k)
      have hb : (-W k).arg = (Z k).im := neg_invExpMap3_arg hZ k
      rw [← hb]
      simpa using (tendsto_const_nhds (x := (-W k).arg)).sub ha
    have h1 := ((hterm 0).add (hterm 1)).add (hterm 2)
    have heq : (fun n : ℕ => (kw58SumLog ((n : ℝ) + 2) W).im) = fun n : ℕ =>
        ((-W 0).arg - ((((n : ℝ) + 2 : ℝ) : ℂ) - W 0).arg) +
        ((-W 1).arg - ((((n : ℝ) + 2 : ℝ) : ℂ) - W 1).arg) +
        ((-W 2).arg - ((((n : ℝ) + 2 : ℝ) : ℂ) - W 2).arg) := by
      ext n
      rw [kw58SumLog_im, Fin.sum_univ_three]
    rw [heq, Fin.sum_univ_three]
    exact h1
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim_lo.eventually (Iio_mem_nhds
    (mul_pos two_pos Real.pi_pos)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlim_hi.eventually (Ioi_mem_nhds hgt))
  let R₁ : ℝ := 1 / ((N₁ : ℝ) + 1)
  let R₂ : ℝ := (N₂ : ℝ) + 2
  have hR₁_pos : 0 < R₁ := by positivity
  have hR₁_lt_R₂ : R₁ ≤ R₂ := by
    have hN1_nn : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg N₁
    have hN2_nn : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg N₂
    have h1 : R₁ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hcont : ContinuousOn (fun R : ℝ => (kw58SumLog R W).im) (Set.Icc R₁ R₂) := fun R hR => by
    have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos hR.1
    have hc := Complex.continuous_im.continuousAt.comp (continuousAt_kw58SumLog hR_pos hcut)
    exact (ContinuousAt.comp (g := fun p : ℝ × (Fin 3 → ℂ) => (kw58SumLog p.1 p.2).im)
      (f := fun R' : ℝ => (R', W)) hc
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨R, hR_mem, hR_eq⟩ := intermediate_value_Icc hR₁_lt_R₂ hcont
    ⟨(hN₁ N₁ le_rfl).le, (hN₂ N₂ le_rfl).le⟩
  refine ⟨R, ⟨lt_of_lt_of_le hR₁_pos hR_mem.1, hR_eq⟩, ?_⟩
  rintro R' ⟨hR'_pos, hR'_eq⟩
  rcases lt_trichotomy R' R with hlt | heq | hgt'
  · linarith [hmono hR'_pos hlt]
  · exact heq
  · linarith [hmono (lt_of_lt_of_le hR₁_pos hR_mem.1) hgt']

lemma existsUnique_kw58MixedSumLog_im_eq_two_pi {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3)
    (h0 : 0 < (Z 0).im) (h1 : 0 < (Z 1).im) (h2 : (Z 2).im < 0)
    (hgt : 2 * Real.pi < (Z 0).im + (Z 1).im - (Z 2).im) :
    ∃! R : ℝ, 0 < R ∧ (kw58MixedSumLog 0 1 2 R (invExpMap3 Z)).im = 2 * Real.pi := by
  let W := invExpMap3 Z
  have hcut := invExpMap3_mem_invariantCutDomain3 hZ
  have him0 : (W 0).im < 0 := (invExpMap3_im_neg_iff hZ 0).mpr h0
  have him1 : (W 1).im < 0 := (invExpMap3_im_neg_iff hZ 1).mpr h1
  have hanti : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ →
      (kw58MixedSumLog 0 1 2 R₂ W).im < (kw58MixedSumLog 0 1 2 R₁ W).im := fun hR₁ h12 => by
    rw [kw58MixedSumLog_im 0 1 2 (hR₁.trans h12) W, kw58MixedSumLog_im 0 1 2 hR₁ W]
    linarith [arg_sub_strictAnti_of_im_neg him0 h12, arg_sub_strictAnti_of_im_neg him1 h12]
  have hlim_lo : Tendsto (fun n : ℕ => (kw58MixedSumLog 0 1 2 (1 / ((n : ℝ) + 1)) W).im)
      atTop (𝓝 ((Z 0).im + (Z 1).im - (Z 2).im)) := by
    have heq : (fun n : ℕ => (kw58MixedSumLog 0 1 2 (1 / ((n : ℝ) + 1)) W).im) = fun n : ℕ =>
        (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - W 0).arg +
        (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) - W 1).arg - (-W 2).arg := by
      ext n
      exact kw58MixedSumLog_im 0 1 2 (by positivity) W
    rw [heq, ← neg_invExpMap3_arg hZ 0, ← neg_invExpMap3_arg hZ 1, ← neg_invExpMap3_arg hZ 2]
    exact ((tendsto_arg_sub_nat_inv (hcut 0)).add (tendsto_arg_sub_nat_inv (hcut 1))).sub
      tendsto_const_nhds
  have hlim_hi : Tendsto (fun n : ℕ => (kw58MixedSumLog 0 1 2 ((n : ℝ) + 2) W).im)
      atTop (𝓝 (-(Z 2).im)) := by
    have heq : (fun n : ℕ => (kw58MixedSumLog 0 1 2 ((n : ℝ) + 2) W).im) = fun n : ℕ =>
        ((((n : ℝ) + 2 : ℝ) : ℂ) - W 0).arg +
        ((((n : ℝ) + 2 : ℝ) : ℂ) - W 1).arg - (-W 2).arg := by
      ext n
      exact kw58MixedSumLog_im 0 1 2 (by positivity) W
    rw [heq, ← neg_invExpMap3_arg hZ 2]
    have h := ((tendsto_arg_sub_nat_add_two (W 0)).add (tendsto_arg_sub_nat_add_two (W 1))).sub
      (tendsto_const_nhds (x := (-W 2).arg))
    simpa [zero_add, zero_sub] using h
  have h2_lt : -(Z 2).im < 2 * Real.pi := by
    have hk2 := (abs_lt.mp (hZ 2)).1
    linarith [Real.pi_pos]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim_lo.eventually (Ioi_mem_nhds hgt))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlim_hi.eventually (Iio_mem_nhds h2_lt))
  let R₁ : ℝ := 1 / ((N₁ : ℝ) + 1)
  let R₂ : ℝ := (N₂ : ℝ) + 2
  have hR₁_pos : 0 < R₁ := by positivity
  have hR₁_lt_R₂ : R₁ ≤ R₂ := by
    have hN1_nn : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg N₁
    have hN2_nn : (0 : ℝ) ≤ N₂ := Nat.cast_nonneg N₂
    have h1 : R₁ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hcont : ContinuousOn (fun R : ℝ => (kw58MixedSumLog 0 1 2 R W).im) (Set.Icc R₁ R₂) :=
    fun R hR => by
      have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos hR.1
      have hc := Complex.continuous_im.continuousAt.comp
        (continuousAt_kw58MixedSumLog 0 1 2 hR_pos hcut)
      exact (ContinuousAt.comp (g := fun p : ℝ × (Fin 3 → ℂ) => (kw58MixedSumLog 0 1 2 p.1 p.2).im)
        (f := fun R' : ℝ => (R', W)) hc
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨R, hR_mem, hR_eq⟩ := intermediate_value_Icc' hR₁_lt_R₂ hcont
    ⟨(hN₂ N₂ le_rfl).le, (hN₁ N₁ le_rfl).le⟩
  refine ⟨R, ⟨lt_of_lt_of_le hR₁_pos hR_mem.1, hR_eq⟩, ?_⟩
  rintro R' ⟨hR'_pos, hR'_eq⟩
  rcases lt_trichotomy R' R with hlt | heq | hgt'
  · linarith [hanti hR'_pos hlt]
  · exact heq
  · linarith [hanti (lt_of_lt_of_le hR₁_pos hR_mem.1) hgt']

private def kw58ExpPlus : Set (Fin 3 → ℂ) :=
  { W ∈ invariantCutDomain3 |
    ∀ R : ℝ, 0 < R → (kw58SumLog R W).im = 2 * Real.pi → (kw58SumLog R W).re < 0 }

private def kw58ExpMixed012 : Set (Fin 3 → ℂ) :=
  { W ∈ invariantCutDomain3 |
    ∀ R : ℝ, 0 < R → (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi →
      0 < (kw58MixedSumLog 0 1 2 R W).re }

private lemma kw58ExplicitSet3_eq_inter :
    kw58ExplicitSet3 =
      kw58ExpPlus ∩ (conjInv3 ⁻¹' kw58ExpPlus) ∩
      kw58ExpMixed012 ∩ (conjInv3 ⁻¹' kw58ExpMixed012) ∩
      (permInv3 rotPerm120 ⁻¹' kw58ExpMixed012) ∩
      (conjInv3 ⁻¹' (permInv3 rotPerm120 ⁻¹' kw58ExpMixed012)) ∩
      (permInv3 rotPerm201 ⁻¹' kw58ExpMixed012) ∩
      (conjInv3 ⁻¹' (permInv3 rotPerm201 ⁻¹' kw58ExpMixed012)) := by
  ext W
  constructor
  · intro hW
    have hWc := kw58ExplicitSet3_conj_invariant hW
    have hW1 := kw58ExplicitSet3_perm_invariant rotPerm120 hW
    have hW1c := kw58ExplicitSet3_conj_invariant hW1
    have hW2 := kw58ExplicitSet3_perm_invariant rotPerm201 hW
    have hW2c := kw58ExplicitSet3_conj_invariant hW2
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hW.1, hW.2.1⟩, ⟨hWc.1, hWc.2.1⟩⟩, ⟨hW.1, hW.2.2.2.1⟩⟩,
      ⟨hWc.1, hWc.2.2.2.1⟩⟩, ⟨hW1.1, hW1.2.2.2.1⟩⟩, ⟨hW1c.1, hW1c.2.2.2.1⟩⟩,
      ⟨hW2.1, hW2.2.2.2.1⟩⟩, ⟨hW2c.1, hW2c.2.2.2.1⟩⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    have hpc1 : permInv3 rotPerm120 (conjInv3 W) = conjInv3 (permInv3 rotPerm120 W) := rfl
    have hpc2 : permInv3 rotPerm201 (conjInv3 W) = conjInv3 (permInv3 rotPerm201 W) := rfl
    refine ⟨h1.1, h1.2, fun R hR him => ?_, h3.2, fun R hR him => ?_,
      fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_⟩
    · rw [← Complex.conj_re (kw58SumLog R W), ← kw58SumLog_conj hR h1.1]
      apply h2.2 R hR
      rw [kw58SumLog_conj hR h1.1, Complex.conj_im, him, neg_neg]
    · rw [← Complex.conj_re (kw58MixedSumLog 0 1 2 R W),
        ← kw58MixedSumLog_conj 0 1 2 hR h1.1]
      apply h4.2 R hR
      rw [kw58MixedSumLog_conj 0 1 2 hR h1.1, Complex.conj_im, him, neg_neg]
    · rw [kw58MixedSumLog_120_eq] at him ⊢
      exact h5.2 R hR him
    · rw [kw58MixedSumLog_120_eq] at him ⊢
      have h5c := permInv3_mem_cut3 rotPerm120 h1.1
      rw [← Complex.conj_re (kw58MixedSumLog 0 1 2 R (permInv3 rotPerm120 W)),
        ← kw58MixedSumLog_conj 0 1 2 hR h5c, ← hpc1]
      apply h6.2 R hR
      rw [hpc1, kw58MixedSumLog_conj 0 1 2 hR h5c, Complex.conj_im, him, neg_neg]
    · rw [kw58MixedSumLog_201_eq] at him ⊢
      exact h7.2 R hR him
    · rw [kw58MixedSumLog_201_eq] at him ⊢
      have h7c := permInv3_mem_cut3 rotPerm201 h1.1
      rw [← Complex.conj_re (kw58MixedSumLog 0 1 2 R (permInv3 rotPerm201 W)),
        ← kw58MixedSumLog_conj 0 1 2 hR h7c, ← hpc2]
      apply h8.2 R hR
      rw [hpc2, kw58MixedSumLog_conj 0 1 2 hR h7c, Complex.conj_im, him, neg_neg]

private lemma isOpen_of_not_exists_tendsto_notMem {U : Set (Fin 3 → ℂ)}
    (h : ∀ W ∈ U, ∀ u : ℕ → Fin 3 → ℂ, (∀ n, u n ∉ U) → ¬ Tendsto u atTop (𝓝 W)) : IsOpen U := by
  rw [Metric.isOpen_iff]
  intro W hW
  by_contra hno
  push Not at hno
  have hpick : ∀ n : ℕ, ∃ y : Fin 3 → ℂ, y ∈ Metric.ball W (1 / ((n : ℝ) + 1)) ∧ y ∉ U := fun n =>
    Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity))
  choose u hu_ball hu_not using hpick
  refine h W hW u hu_not ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  exact (Metric.mem_ball.mp (hu_ball n)).trans (hle.trans_lt hN)

private lemma exists_norm_bound_of_tendsto {u : ℕ → Fin 3 → ℂ} {W₀ : Fin 3 → ℂ}
    (hu : Tendsto u atTop (𝓝 W₀)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, ∀ k : Fin 3, ‖u n k‖ ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  let s : Finset (ℕ × Fin 3) := (Finset.range (N + 1)) ×ˢ Finset.univ
  let M₀ : ℝ := s.sup' ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
    (Nat.zero_lt_succ N), Finset.mem_univ _⟩⟩ (fun p => ‖u p.1 p.2‖)
  refine ⟨max 1 (max (‖W₀‖ + 1) M₀), le_max_left _ _, fun n k => ?_⟩
  by_cases hn : n < N + 1
  · have hmem : (n, k) ∈ s := Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn, Finset.mem_univ _⟩
    have hle : ‖u n k‖ ≤ M₀ := Finset.le_sup' (f := fun p : ℕ × Fin 3 => ‖u p.1 p.2‖) hmem
    exact hle.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hge : N ≤ n := by omega
    have hd : dist (u n) W₀ < 1 := hN n hge
    have htri : ‖u n k‖ ≤ ‖W₀‖ + 1 := by
      have h1 : ‖u n k‖ ≤ ‖u n‖ := norm_le_pi_norm (u n) k
      have h2 : ‖u n‖ ≤ ‖u n - W₀‖ + ‖W₀‖ := by
        calc ‖u n‖ = ‖(u n - W₀) + W₀‖ := by simp
          _ ≤ ‖u n - W₀‖ + ‖W₀‖ := norm_add_le _ _
      rw [dist_eq_norm] at hd
      linarith
    exact htri.trans ((le_max_left _ _).trans (le_max_right _ _))

private lemma kw58SumLog_re_neg_of_gt_two_mul {R M : ℝ} {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) (hM : ∀ k : Fin 3, ‖W k‖ ≤ M) (hgt : 2 * M < R) :
    (kw58SumLog R W).re < 0 := by
  have hterm : ∀ k : Fin 3, Real.log ‖W k‖ - Real.log ‖(R : ℂ) - W k‖ < 0 := fun k => by
    have hw_pos : 0 < ‖W k‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hW k))
    have hR_pos : 0 < R := by linarith [hM k, hw_pos]
    have htri : R - ‖W k‖ ≤ ‖(R : ℂ) - W k‖ := by
      have h1 := norm_sub_norm_le (R : ℂ) (W k)
      rwa [Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at h1
    have hlt : ‖W k‖ < ‖(R : ℂ) - W k‖ := by linarith [hM k]
    linarith [Real.log_lt_log hw_pos hlt]
  rw [kw58SumLog_re, Fin.sum_univ_three]
  linarith [hterm 0, hterm 1, hterm 2]

private lemma isOpen_kw58ExpPlus : IsOpen kw58ExpPlus := by
  refine isOpen_of_not_exists_tendsto_notMem fun W₀ hW₀ u hu_not hu_lim => ?_
  have hev_cut : ∀ᶠ n in atTop, u n ∈ invariantCutDomain3 :=
    hu_lim.eventually (isOpen_invariantCutDomain3.mem_nhds hW₀.1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_cut
  let v : ℕ → Fin 3 → ℂ := fun n => u (n + N₀)
  have hv_lim : Tendsto v atTop (𝓝 W₀) := hu_lim.comp (tendsto_add_atTop_nat N₀)
  have hv_cut : ∀ n, v n ∈ invariantCutDomain3 := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hv_bad : ∀ n, ∃ R : ℝ, 0 < R ∧ (kw58SumLog R (v n)).im = 2 * Real.pi ∧
      0 ≤ (kw58SumLog R (v n)).re := fun n => by
    have hnot : v n ∉ kw58ExpPlus := hu_not (n + N₀)
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hv_cut n, fun R hR him => hnone R hR him⟩
  choose R hR_pos hR_im hR_re using hv_bad
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_tendsto hv_lim
  have hR_bdd : ∀ n, R n ∈ Set.Icc (0 : ℝ) (2 * M) := fun n => by
    refine ⟨(hR_pos n).le, ?_⟩
    by_contra hgt
    push Not at hgt
    have hneg := kw58SumLog_re_neg_of_gt_two_mul (hv_cut n) (hM n) hgt
    linarith [hR_re n]
  obtain ⟨R₀, hR₀_mem, φ, hφ_mono, hR_lim⟩ := isCompact_Icc.tendsto_subseq hR_bdd
  have hvφ_lim : Tendsto (v ∘ φ) atTop (𝓝 W₀) := hv_lim.comp hφ_mono.tendsto_atTop
  have hpair_lim : Tendsto (fun n => (R (φ n), v (φ n))) atTop (𝓝 (R₀, W₀)) :=
    hR_lim.prodMk_nhds hvφ_lim
  rcases eq_or_lt_of_le hR₀_mem.1 with hR₀_zero | hR₀_pos
  · have hterm_lim : ∀ k : Fin 3, Tendsto
        (fun n => (-v (φ n) k).arg - ((R (φ n) : ℂ) - v (φ n) k).arg) atTop (𝓝 0) := fun k => by
      have hslit : -W₀ k ∈ Complex.slitPlane :=
        notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW₀.1 k)
      have harg_cont : ContinuousAt Complex.arg (-W₀ k) := Complex.continuousAt_arg hslit
      have h1_lim : Tendsto (fun n => -v (φ n) k) atTop (𝓝 (-W₀ k)) := by
        have h1 := (((continuous_apply k).neg).tendsto W₀).comp hvφ_lim
        exact h1
      have h2_lim : Tendsto (fun n => (R (φ n) : ℂ) - v (φ n) k) atTop (𝓝 (-W₀ k)) := by
        have hR0 : Tendsto (fun n => (R (φ n) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
          rw [← hR₀_zero] at hR_lim
          have h1 := (Complex.continuous_ofReal.tendsto 0).comp hR_lim
          simpa only [Function.comp_def, Complex.ofReal_zero] using h1
        have hv_k : Tendsto (fun n => v (φ n) k) atTop (𝓝 (W₀ k)) := by
          have h1 := ((continuous_apply k).tendsto W₀).comp hvφ_lim
          exact h1
        simpa [zero_sub] using hR0.sub hv_k
      have ha1 : Tendsto (fun n => (-v (φ n) k).arg) atTop (𝓝 (-W₀ k).arg) :=
        harg_cont.tendsto.comp h1_lim
      have ha2 : Tendsto (fun n => ((R (φ n) : ℂ) - v (φ n) k).arg) atTop (𝓝 (-W₀ k).arg) :=
        harg_cont.tendsto.comp h2_lim
      simpa [sub_self] using ha1.sub ha2
    have hsum_lim : Tendsto (fun n => (kw58SumLog (R (φ n)) (v (φ n))).im) atTop (𝓝 0) := by
      have h1 := ((hterm_lim 0).add (hterm_lim 1)).add (hterm_lim 2)
      have heq : (fun n => (kw58SumLog (R (φ n)) (v (φ n))).im) = fun n =>
          ((-v (φ n) 0).arg - ((R (φ n) : ℂ) - v (φ n) 0).arg) +
          ((-v (φ n) 1).arg - ((R (φ n) : ℂ) - v (φ n) 1).arg) +
          ((-v (φ n) 2).arg - ((R (φ n) : ℂ) - v (φ n) 2).arg) := by
        ext n
        rw [kw58SumLog_im, Fin.sum_univ_three]
      rw [heq]
      simpa using h1
    have hconst : (fun n => (kw58SumLog (R (φ n)) (v (φ n))).im) = fun _ => 2 * Real.pi :=
      funext fun n => hR_im (φ n)
    rw [hconst] at hsum_lim
    have h0eq : (2 * Real.pi : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsum_lim
    linarith [Real.pi_pos]
  · have hcont : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => kw58SumLog p.1 p.2) (R₀, W₀) :=
      continuousAt_kw58SumLog hR₀_pos hW₀.1
    have hlim : Tendsto (fun n => kw58SumLog (R (φ n)) (v (φ n))) atTop
        (𝓝 (kw58SumLog R₀ W₀)) := by
      have h1 := hcont.tendsto.comp hpair_lim
      exact h1
    have him_lim : Tendsto (fun n => (kw58SumLog (R (φ n)) (v (φ n))).im) atTop
        (𝓝 (kw58SumLog R₀ W₀).im) := (Complex.continuous_im.tendsto _).comp hlim
    have hre_lim : Tendsto (fun n => (kw58SumLog (R (φ n)) (v (φ n))).re) atTop
        (𝓝 (kw58SumLog R₀ W₀).re) := (Complex.continuous_re.tendsto _).comp hlim
    have hconst_im : (fun n => (kw58SumLog (R (φ n)) (v (φ n))).im) = fun _ => 2 * Real.pi :=
      funext fun n => hR_im (φ n)
    rw [hconst_im] at him_lim
    have him0 : (kw58SumLog R₀ W₀).im = 2 * Real.pi :=
      tendsto_nhds_unique him_lim tendsto_const_nhds
    have hre0 : 0 ≤ (kw58SumLog R₀ W₀).re :=
      ge_of_tendsto hre_lim (Filter.Eventually.of_forall fun n => hR_re (φ n))
    linarith [hW₀.2 R₀ hR₀_pos him0]

private lemma mixed_norm_prod_le_of_re_le_zero {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) (hre : (kw58MixedSumLog 0 1 2 R W).re ≤ 0) :
    ‖(R : ℂ) - W 0‖ * ‖(R : ℂ) - W 1‖ ≤ ‖W 2‖ * R := by
  have h0 : 0 < ‖(R : ℂ) - W 0‖ := norm_pos_iff.mpr (sub_ne_zero_of_pos_of_cut hR (hW 0))
  have h1 : 0 < ‖(R : ℂ) - W 1‖ := norm_pos_iff.mpr (sub_ne_zero_of_pos_of_cut hR (hW 1))
  have h2 : 0 < ‖W 2‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hW 2))
  rw [kw58MixedSumLog_re 0 1 2 hR W] at hre
  have hlog_le : Real.log (‖(R : ℂ) - W 0‖ * ‖(R : ℂ) - W 1‖) ≤ Real.log (‖W 2‖ * R) := by
    rw [Real.log_mul h0.ne' h1.ne', Real.log_mul h2.ne' hR.ne']
    linarith
  exact (Real.log_le_log_iff (mul_pos h0 h1) (mul_pos h2 hR)).mp hlog_le

private lemma mixed_R_bounds {R m M : ℝ} (hR : 0 < R) (hm : 0 < m)
    {W : Fin 3 → ℂ} (h0_lo : m ≤ ‖W 0‖) (h1_lo : m ≤ ‖W 1‖)
    (h0_hi : ‖W 0‖ ≤ M) (h1_hi : ‖W 1‖ ≤ M) (h2_hi : ‖W 2‖ ≤ M)
    (hprod : ‖(R : ℂ) - W 0‖ * ‖(R : ℂ) - W 1‖ ≤ ‖W 2‖ * R) :
    min (m / 2) (m ^ 2 / (4 * M)) ≤ R ∧ R ≤ 4 * M := by
  have h2R : ‖W 2‖ * R ≤ M * R := mul_le_mul_of_nonneg_right h2_hi hR.le
  constructor
  · by_cases hlt : R < m / 2
    · apply le_trans (min_le_right _ _)
      have htri0 : m / 2 < ‖(R : ℂ) - W 0‖ := by
        have h := norm_sub_norm_le (W 0) (R : ℂ)
        rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hR.le] at h
        linarith
      have htri1 : m / 2 < ‖(R : ℂ) - W 1‖ := by
        have h := norm_sub_norm_le (W 1) (R : ℂ)
        rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hR.le] at h
        linarith
      have hsq : (m / 2) ^ 2 < ‖(R : ℂ) - W 0‖ * ‖(R : ℂ) - W 1‖ := by
        rw [sq]
        exact mul_lt_mul htri0 htri1.le (half_pos hm) (by linarith)
      have hM_pos : 0 < M := lt_of_lt_of_le hm (h0_lo.trans h0_hi)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · exact (min_le_left _ _).trans (le_of_not_gt hlt)
  · by_contra hgt
    push Not at hgt
    have htri0 : R / 2 < ‖(R : ℂ) - W 0‖ := by
      have h := norm_sub_norm_le (R : ℂ) (W 0)
      rw [Complex.norm_real, Real.norm_of_nonneg hR.le] at h
      linarith
    have htri1 : R / 2 < ‖(R : ℂ) - W 1‖ := by
      have h := norm_sub_norm_le (R : ℂ) (W 1)
      rw [Complex.norm_real, Real.norm_of_nonneg hR.le] at h
      linarith
    have hsq : (R / 2) ^ 2 < ‖(R : ℂ) - W 0‖ * ‖(R : ℂ) - W 1‖ := by
      rw [sq]
      exact mul_lt_mul htri0 htri1.le (half_pos hR) (by linarith)
    nlinarith

private lemma isOpen_kw58ExpMixed012 : IsOpen kw58ExpMixed012 := by
  refine isOpen_of_not_exists_tendsto_notMem fun W₀ hW₀ u hu_not hu_lim => ?_
  have hev_cut : ∀ᶠ n in atTop, u n ∈ invariantCutDomain3 :=
    hu_lim.eventually (isOpen_invariantCutDomain3.mem_nhds hW₀.1)
  have h0_pos : 0 < ‖W₀ 0‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hW₀.1 0))
  have h1_pos : 0 < ‖W₀ 1‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hW₀.1 1))
  let m : ℝ := min (‖W₀ 0‖ / 2) (‖W₀ 1‖ / 2)
  have hm_pos : 0 < m := lt_min (half_pos h0_pos) (half_pos h1_pos)
  have hev_ball : ∀ᶠ n in atTop, u n ∈ Metric.ball W₀ m :=
    hu_lim.eventually (Metric.ball_mem_nhds W₀ hm_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_cut.and hev_ball)
  let v : ℕ → Fin 3 → ℂ := fun n => u (n + N₀)
  have hv_lim : Tendsto v atTop (𝓝 W₀) := hu_lim.comp (tendsto_add_atTop_nat N₀)
  have hv_cut : ∀ n, v n ∈ invariantCutDomain3 := fun n => (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
  have hv_lo0 : ∀ n, m ≤ ‖v n 0‖ := fun n => by
    have hb := Metric.mem_ball.mp (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2
    have hd : ‖v n 0 - W₀ 0‖ < m :=
      (norm_le_pi_norm (v n - W₀) 0).trans_lt (by rwa [dist_eq_norm] at hb)
    have htri := norm_le_norm_add_norm_sub' (W₀ 0) (v n 0)
    rw [norm_sub_rev] at htri
    have hm0 : m ≤ ‖W₀ 0‖ / 2 := min_le_left _ _
    linarith
  have hv_lo1 : ∀ n, m ≤ ‖v n 1‖ := fun n => by
    have hb := Metric.mem_ball.mp (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2
    have hd : ‖v n 1 - W₀ 1‖ < m :=
      (norm_le_pi_norm (v n - W₀) 1).trans_lt (by rwa [dist_eq_norm] at hb)
    have htri := norm_le_norm_add_norm_sub' (W₀ 1) (v n 1)
    rw [norm_sub_rev] at htri
    have hm1 : m ≤ ‖W₀ 1‖ / 2 := min_le_right _ _
    linarith
  have hv_bad : ∀ n, ∃ R : ℝ, 0 < R ∧ (kw58MixedSumLog 0 1 2 R (v n)).im = 2 * Real.pi ∧
      (kw58MixedSumLog 0 1 2 R (v n)).re ≤ 0 := fun n => by
    have hnot : v n ∉ kw58ExpMixed012 := hu_not (n + N₀)
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hv_cut n, fun R hR him => hnone R hR him⟩
  choose R hR_pos hR_im hR_re using hv_bad
  obtain ⟨M, _, hM⟩ := exists_norm_bound_of_tendsto hv_lim
  let rLo : ℝ := min (m / 2) (m ^ 2 / (4 * M))
  have hrLo_pos : 0 < rLo := by
    have hM_pos : 0 < M := lt_of_lt_of_le hm_pos ((hv_lo0 0).trans (hM 0 0))
    exact lt_min (half_pos hm_pos) (div_pos (sq_pos_of_pos hm_pos) (by positivity))
  have hR_bdd : ∀ n, R n ∈ Set.Icc rLo (4 * M) := fun n =>
    mixed_R_bounds (hR_pos n) hm_pos (hv_lo0 n) (hv_lo1 n)
      (hM n 0) (hM n 1) (hM n 2)
      (mixed_norm_prod_le_of_re_le_zero (hR_pos n) (hv_cut n) (hR_re n))
  obtain ⟨R₀, hR₀_mem, φ, hφ_mono, hR_lim⟩ := isCompact_Icc.tendsto_subseq hR_bdd
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hrLo_pos hR₀_mem.1
  have hvφ_lim : Tendsto (v ∘ φ) atTop (𝓝 W₀) := hv_lim.comp hφ_mono.tendsto_atTop
  have hpair_lim : Tendsto (fun n => (R (φ n), v (φ n))) atTop (𝓝 (R₀, W₀)) :=
    hR_lim.prodMk_nhds hvφ_lim
  have hcont : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => kw58MixedSumLog 0 1 2 p.1 p.2) (R₀, W₀) :=
    continuousAt_kw58MixedSumLog 0 1 2 hR₀_pos hW₀.1
  have hlim : Tendsto (fun n => kw58MixedSumLog 0 1 2 (R (φ n)) (v (φ n))) atTop
      (𝓝 (kw58MixedSumLog 0 1 2 R₀ W₀)) := by
    have h1 := hcont.tendsto.comp hpair_lim
    exact h1
  have him_lim : Tendsto (fun n => (kw58MixedSumLog 0 1 2 (R (φ n)) (v (φ n))).im) atTop
      (𝓝 (kw58MixedSumLog 0 1 2 R₀ W₀).im) := (Complex.continuous_im.tendsto _).comp hlim
  have hre_lim : Tendsto (fun n => (kw58MixedSumLog 0 1 2 (R (φ n)) (v (φ n))).re) atTop
      (𝓝 (kw58MixedSumLog 0 1 2 R₀ W₀).re) := (Complex.continuous_re.tendsto _).comp hlim
  have hconst_im : (fun n => (kw58MixedSumLog 0 1 2 (R (φ n)) (v (φ n))).im) =
      fun _ => 2 * Real.pi := funext fun n => hR_im (φ n)
  rw [hconst_im] at him_lim
  have him0 : (kw58MixedSumLog 0 1 2 R₀ W₀).im = 2 * Real.pi :=
    tendsto_nhds_unique him_lim tendsto_const_nhds
  have hre0 : (kw58MixedSumLog 0 1 2 R₀ W₀).re ≤ 0 :=
    le_of_tendsto hre_lim (Filter.Eventually.of_forall fun n => hR_re (φ n))
  linarith [hW₀.2 R₀ hR₀_pos him0]

theorem isOpen_kw58ExplicitSet3 : IsOpen kw58ExplicitSet3 := by
  rw [kw58ExplicitSet3_eq_inter]
  have hp1 : Continuous (permInv3 rotPerm120) := continuous_permInv3 rotPerm120
  have hp2 : Continuous (permInv3 rotPerm201) := continuous_permInv3 rotPerm201
  exact ((((((isOpen_kw58ExpPlus.inter (isOpen_kw58ExpPlus.preimage continuous_conjInv3)).inter
    isOpen_kw58ExpMixed012).inter (isOpen_kw58ExpMixed012.preimage continuous_conjInv3)).inter
    (isOpen_kw58ExpMixed012.preimage hp1)).inter
    ((isOpen_kw58ExpMixed012.preimage hp1).preimage continuous_conjInv3)).inter
    (isOpen_kw58ExpMixed012.preimage hp2)).inter
    ((isOpen_kw58ExpMixed012.preimage hp2).preimage continuous_conjInv3)

theorem kw58ExplicitSet3_subset_kw58SafeOpenSet3 : kw58ExplicitSet3 ⊆ kw58SafeOpenSet3 := by
  intro W hW
  refine ⟨hW.1, fun R hR => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h0
    have hsum : kw58SumLog R W = (2 * Real.pi : ℂ) * Complex.I := sub_eq_zero.mp h0
    have him : (kw58SumLog R W).im = 2 * Real.pi := by rw [hsum]; simp
    have hre : (kw58SumLog R W).re = 0 := by rw [hsum]; simp
    linarith [hW.2.1 R hR him]
  · intro h0
    have hsum : kw58SumLog R W = -((2 * Real.pi : ℂ) * Complex.I) := eq_neg_of_add_eq_zero_left h0
    have him : (kw58SumLog R W).im = -(2 * Real.pi) := by rw [hsum]; simp
    have hre : (kw58SumLog R W).re = 0 := by rw [hsum]; simp
    linarith [hW.2.2.1 R hR him]
  · intro h0
    have hsum : kw58MixedSumLog 0 1 2 R W = (2 * Real.pi : ℂ) * Complex.I := sub_eq_zero.mp h0
    have him : (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi := by rw [hsum]; simp
    have hre : (kw58MixedSumLog 0 1 2 R W).re = 0 := by rw [hsum]; simp
    linarith [hW.2.2.2.1 R hR him]
  · intro h0
    have hsum : kw58MixedSumLog 0 1 2 R W = -((2 * Real.pi : ℂ) * Complex.I) :=
      eq_neg_of_add_eq_zero_left h0
    have him : (kw58MixedSumLog 0 1 2 R W).im = -(2 * Real.pi) := by rw [hsum]; simp
    have hre : (kw58MixedSumLog 0 1 2 R W).re = 0 := by rw [hsum]; simp
    linarith [hW.2.2.2.2.1 R hR him]
  · intro h0
    have hsum : kw58MixedSumLog 1 2 0 R W = (2 * Real.pi : ℂ) * Complex.I := sub_eq_zero.mp h0
    have him : (kw58MixedSumLog 1 2 0 R W).im = 2 * Real.pi := by rw [hsum]; simp
    have hre : (kw58MixedSumLog 1 2 0 R W).re = 0 := by rw [hsum]; simp
    linarith [hW.2.2.2.2.2.1 R hR him]
  · intro h0
    have hsum : kw58MixedSumLog 1 2 0 R W = -((2 * Real.pi : ℂ) * Complex.I) :=
      eq_neg_of_add_eq_zero_left h0
    have him : (kw58MixedSumLog 1 2 0 R W).im = -(2 * Real.pi) := by rw [hsum]; simp
    have hre : (kw58MixedSumLog 1 2 0 R W).re = 0 := by rw [hsum]; simp
    linarith [hW.2.2.2.2.2.2.1 R hR him]
  · intro h0
    have hsum : kw58MixedSumLog 2 0 1 R W = (2 * Real.pi : ℂ) * Complex.I := sub_eq_zero.mp h0
    have him : (kw58MixedSumLog 2 0 1 R W).im = 2 * Real.pi := by rw [hsum]; simp
    have hre : (kw58MixedSumLog 2 0 1 R W).re = 0 := by rw [hsum]; simp
    linarith [hW.2.2.2.2.2.2.2.1 R hR him]
  · intro h0
    have hsum : kw58MixedSumLog 2 0 1 R W = -((2 * Real.pi : ℂ) * Complex.I) :=
      eq_neg_of_add_eq_zero_left h0
    have him : (kw58MixedSumLog 2 0 1 R W).im = -(2 * Real.pi) := by rw [hsum]; simp
    have hre : (kw58MixedSumLog 2 0 1 R W).re = 0 := by rw [hsum]; simp
    linarith [hW.2.2.2.2.2.2.2.2 R hR him]

private lemma kw58FPrimeMinus_eq_conj_safe {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    kw58FPrimeMinus R W = starRingEnd ℂ (kw58FPrimePlus R (conjInv3 W)) := by
  change kw58SumLog R W + (2 * Real.pi : ℂ) * Complex.I =
    starRingEnd ℂ (kw58SumLog R (conjInv3 W) - (2 * Real.pi : ℂ) * Complex.I)
  rw [← conjInv3_invol W, kw58SumLog_conj hR (conjInv3_mem_invariantCutDomain3 hW)]
  simp only [conjInv3_invol, map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma kw58MixedMinus_eq_conj_safe (i j k : Fin 3) {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    kw58MixedMinus i j k R W = starRingEnd ℂ (kw58MixedPlus i j k R (conjInv3 W)) := by
  change kw58MixedSumLog i j k R W + (2 * Real.pi : ℂ) * Complex.I =
    starRingEnd ℂ (kw58MixedSumLog i j k R (conjInv3 W) - (2 * Real.pi : ℂ) * Complex.I)
  rw [← conjInv3_invol W, kw58MixedSumLog_conj i j k hR (conjInv3_mem_invariantCutDomain3 hW)]
  simp only [conjInv3_invol, map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma kw58SafeOpenSet3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ kw58SafeOpenSet3) :
    conjInv3 W ∈ kw58SafeOpenSet3 := by
  have hWc := conjInv3_mem_invariantCutDomain3 hW.1
  refine ⟨hWc, fun R hR => ?_⟩
  have hF : kw58FPrimePlus R (conjInv3 W) ≠ 0 := fun h0 =>
    (hW.2 R hR).2.1 (by rw [kw58FPrimeMinus_eq_conj_safe hR hW.1, h0, map_zero])
  have hFm : kw58FPrimeMinus R (conjInv3 W) ≠ 0 := by
    rw [kw58FPrimeMinus_eq_conj_safe hR hWc, conjInv3_invol, ne_eq, map_eq_zero]
    exact (hW.2 R hR).1
  have hM0 : kw58MixedPlus 0 1 2 R (conjInv3 W) ≠ 0 := fun h0 =>
    (hW.2 R hR).2.2.2.1 (by rw [kw58MixedMinus_eq_conj_safe 0 1 2 hR hW.1, h0, map_zero])
  have hM0m : kw58MixedMinus 0 1 2 R (conjInv3 W) ≠ 0 := by
    rw [kw58MixedMinus_eq_conj_safe 0 1 2 hR hWc, conjInv3_invol, ne_eq, map_eq_zero]
    exact (hW.2 R hR).2.2.1
  have hM1 : kw58MixedPlus 1 2 0 R (conjInv3 W) ≠ 0 := fun h0 =>
    (hW.2 R hR).2.2.2.2.2.1 (by rw [kw58MixedMinus_eq_conj_safe 1 2 0 hR hW.1, h0, map_zero])
  have hM1m : kw58MixedMinus 1 2 0 R (conjInv3 W) ≠ 0 := by
    rw [kw58MixedMinus_eq_conj_safe 1 2 0 hR hWc, conjInv3_invol, ne_eq, map_eq_zero]
    exact (hW.2 R hR).2.2.2.2.1
  have hM2 : kw58MixedPlus 2 0 1 R (conjInv3 W) ≠ 0 := fun h0 =>
    (hW.2 R hR).2.2.2.2.2.2.2 (by rw [kw58MixedMinus_eq_conj_safe 2 0 1 hR hW.1, h0, map_zero])
  have hM2m : kw58MixedMinus 2 0 1 R (conjInv3 W) ≠ 0 := by
    rw [kw58MixedMinus_eq_conj_safe 2 0 1 hR hWc, conjInv3_invol, ne_eq, map_eq_zero]
    exact (hW.2 R hR).2.2.2.2.2.2.1
  exact ⟨hF, hFm, hM0, hM0m, hM1, hM1m, hM2, hM2m⟩

private lemma kw58MixedPlus_distinct_eq_triple {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hki : k ≠ i) (R : ℝ) (W : Fin 3 → ℂ) :
    kw58MixedPlus i j k R W = kw58MixedPlus 0 1 2 R W ∨
    kw58MixedPlus i j k R W = kw58MixedPlus 1 2 0 R W ∨
    kw58MixedPlus i j k R W = kw58MixedPlus 2 0 1 R W := by
  have h := kw58MixedSumLog_distinct_eq_triple hij hjk hki R W
  rcases h with h | h | h
  · left; change kw58MixedSumLog i j k R W - _ = kw58MixedSumLog 0 1 2 R W - _; rw [h]
  · right; left; change kw58MixedSumLog i j k R W - _ = kw58MixedSumLog 1 2 0 R W - _; rw [h]
  · right; right; change kw58MixedSumLog i j k R W - _ = kw58MixedSumLog 2 0 1 R W - _; rw [h]

private lemma kw58SafeOpenSet3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ kw58SafeOpenSet3) : permInv3 π W ∈ kw58SafeOpenSet3 := by
  let σ := permCoord3 π
  have hWπ_cut : permInv3 π W ∈ invariantCutDomain3 := permInv3_mem_cut3 π hW.1
  have hFp : ∀ R : ℝ, 0 < R → kw58FPrimePlus R (permInv3 π W) ≠ 0 := fun R hR => by
    change kw58SumLog R (permInv3 π W) - (2 * Real.pi : ℂ) * Complex.I ≠ 0
    rw [kw58SumLog_perm]
    exact (hW.2 R hR).1
  have hMplus : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → ∀ R : ℝ, 0 < R →
      kw58MixedPlus i j k R (permInv3 π W) ≠ 0 := fun i j k hij hjk hki R hR => by
    change kw58MixedPlus (σ i) (σ j) (σ k) R W ≠ 0
    rcases kw58MixedPlus_distinct_eq_triple (σ.injective.ne hij) (σ.injective.ne hjk)
        (σ.injective.ne hki) R W with h | h | h
    · rw [h]; exact (hW.2 R hR).2.2.1
    · rw [h]; exact (hW.2 R hR).2.2.2.2.1
    · rw [h]; exact (hW.2 R hR).2.2.2.2.2.2.1
  have hWc := kw58SafeOpenSet3_conj_invariant hW
  have hMminus : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i → ∀ R : ℝ, 0 < R →
      kw58MixedMinus i j k R (permInv3 π W) ≠ 0 := fun i j k hij hjk hki R hR => by
    rw [kw58MixedMinus_eq_conj_safe i j k hR hWπ_cut, ne_eq, map_eq_zero]
    have hc_eq : conjInv3 (permInv3 π W) = permInv3 π (conjInv3 W) := rfl
    rw [hc_eq]
    change kw58MixedPlus (σ i) (σ j) (σ k) R (conjInv3 W) ≠ 0
    rcases kw58MixedPlus_distinct_eq_triple (σ.injective.ne hij) (σ.injective.ne hjk)
        (σ.injective.ne hki) R (conjInv3 W) with h | h | h
    · rw [h]; exact (hWc.2 R hR).2.2.1
    · rw [h]; exact (hWc.2 R hR).2.2.2.2.1
    · rw [h]; exact (hWc.2 R hR).2.2.2.2.2.2.1
  refine ⟨hWπ_cut, fun R hR => ⟨hFp R hR, ?_,
    hMplus 0 1 2 fin3_ne_01 fin3_ne_12 fin3_ne_20 R hR,
    hMminus 0 1 2 fin3_ne_01 fin3_ne_12 fin3_ne_20 R hR,
    hMplus 1 2 0 fin3_ne_12 fin3_ne_20 fin3_ne_01 R hR,
    hMminus 1 2 0 fin3_ne_12 fin3_ne_20 fin3_ne_01 R hR,
    hMplus 2 0 1 fin3_ne_20 fin3_ne_01 fin3_ne_12 R hR,
    hMminus 2 0 1 fin3_ne_20 fin3_ne_01 fin3_ne_12 R hR⟩⟩
  rw [kw58FPrimeMinus_eq_conj_safe hR hWπ_cut, ne_eq, map_eq_zero]
  have hc_eq : conjInv3 (permInv3 π W) = permInv3 π (conjInv3 W) := rfl
  rw [hc_eq]
  change kw58SumLog R (permInv3 π (conjInv3 W)) - (2 * Real.pi : ℂ) * Complex.I ≠ 0
  rw [kw58SumLog_perm]
  exact (hWc.2 R hR).1

private lemma isOpen_kw58SafeOpenSet3_diff_kw58ExpPlus :
    IsOpen (kw58SafeOpenSet3 \ kw58ExpPlus) := by
  refine isOpen_of_not_exists_tendsto_notMem fun W₀ hW₀ u hu_not hu_lim => ?_
  have hW₀_safe : W₀ ∈ kw58SafeOpenSet3 := hW₀.1
  have hbad : ∃ R₀ : ℝ, 0 < R₀ ∧ (kw58SumLog R₀ W₀).im = 2 * Real.pi ∧
      0 ≤ (kw58SumLog R₀ W₀).re := by
    by_contra hnone
    push Not at hnone
    exact hW₀.2 ⟨hW₀_safe.1, fun R hR him => hnone R hR him⟩
  obtain ⟨R₀, hR₀_pos, hR₀_im, hR₀_re_nn⟩ := hbad
  have hR₀_re_pos : 0 < (kw58SumLog R₀ W₀).re := by
    have hne : kw58FPrimePlus R₀ W₀ ≠ 0 := (hW₀_safe.2 R₀ hR₀_pos).1
    have hre_ne : (kw58SumLog R₀ W₀).re ≠ 0 := fun hre0 => by
      apply hne
      apply Complex.ext
      · change (kw58SumLog R₀ W₀ - (2 * Real.pi : ℂ) * Complex.I).re = 0
        simp [hre0]
      · change (kw58SumLog R₀ W₀ - (2 * Real.pi : ℂ) * Complex.I).im = 0
        simp [hR₀_im]
    exact lt_of_le_of_ne hR₀_re_nn hre_ne.symm
  have hW₀_im : ∀ k : Fin 3, (W₀ k).im < 0 := fun k => by
    have hlt : ∀ l : Fin 3, (-W₀ l).arg - ((R₀ : ℂ) - W₀ l).arg < Real.pi :=
      fun l => (deltaLogIm_mem_Ioo hR₀_pos (hW₀_safe.1 l)).2
    rw [kw58SumLog_im, Fin.sum_univ_three] at hR₀_im
    refine im_neg_of_deltaLogIm_pos hR₀_pos (hW₀_safe.1 k) ?_
    fin_cases k <;> dsimp <;> linarith [hlt 0, hlt 1, hlt 2]
  have hmono_W₀ : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ →
      (kw58SumLog R₁ W₀).im < (kw58SumLog R₂ W₀).im := fun _ h12 => by
    rw [kw58SumLog_im, kw58SumLog_im, Fin.sum_univ_three, Fin.sum_univ_three]
    linarith [deltaLogIm_strictMono_of_im_neg (hW₀_im 0) h12,
      deltaLogIm_strictMono_of_im_neg (hW₀_im 1) h12,
      deltaLogIm_strictMono_of_im_neg (hW₀_im 2) h12]
  have hlo_lt : (kw58SumLog (R₀ / 2) W₀).im < 2 * Real.pi := by
    rw [← hR₀_im]; exact hmono_W₀ (half_pos hR₀_pos) (half_lt_self hR₀_pos)
  have hhi_gt : 2 * Real.pi < (kw58SumLog (2 * R₀) W₀).im := by
    rw [← hR₀_im]; exact hmono_W₀ hR₀_pos (by linarith)
  have hev_safe : ∀ᶠ n in atTop, u n ∈ kw58SafeOpenSet3 :=
    hu_lim.eventually (isOpen_kw58SafeOpenSet3.mem_nhds hW₀_safe)
  have hlo_lim : Tendsto (fun n => (kw58SumLog (R₀ / 2) (u n)).im) atTop
      (𝓝 (kw58SumLog (R₀ / 2) W₀).im) := by
    have hcont : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => (kw58SumLog p.1 p.2).im)
        (R₀ / 2, W₀) :=
      Complex.continuous_im.continuousAt.comp
        (continuousAt_kw58SumLog (half_pos hR₀_pos) hW₀_safe.1)
    have h1 := hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds hu_lim)
    exact h1
  have hhi_lim : Tendsto (fun n => (kw58SumLog (2 * R₀) (u n)).im) atTop
      (𝓝 (kw58SumLog (2 * R₀) W₀).im) := by
    have hcont : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => (kw58SumLog p.1 p.2).im)
        (2 * R₀, W₀) :=
      Complex.continuous_im.continuousAt.comp
        (continuousAt_kw58SumLog (by linarith) hW₀_safe.1)
    have h1 := hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds hu_lim)
    exact h1
  have hev_lo : ∀ᶠ n in atTop, (kw58SumLog (R₀ / 2) (u n)).im < 2 * Real.pi :=
    hlo_lim.eventually (Iio_mem_nhds hlo_lt)
  have hev_hi : ∀ᶠ n in atTop, 2 * Real.pi < (kw58SumLog (2 * R₀) (u n)).im :=
    hhi_lim.eventually (Ioi_mem_nhds hhi_gt)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_safe.and (hev_lo.and hev_hi))
  let v : ℕ → Fin 3 → ℂ := fun n => u (n + N₀)
  have hv_lim : Tendsto v atTop (𝓝 W₀) := hu_lim.comp (tendsto_add_atTop_nat N₀)
  have hv_in : ∀ n, v n ∈ kw58ExpPlus := fun n => by
    have hsafe := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    by_contra hnot
    exact hu_not (n + N₀) ⟨hsafe, hnot⟩
  have hv_ivt : ∀ n, ∃ R ∈ Set.Icc (R₀ / 2) (2 * R₀), (kw58SumLog R (v n)).im = 2 * Real.pi := by
    intro n
    have hlo_n := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.1
    have hhi_n := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.2
    have hcont_n : ContinuousOn (fun R : ℝ => (kw58SumLog R (v n)).im)
        (Set.Icc (R₀ / 2) (2 * R₀)) := fun R hR => by
      have hR_pos : 0 < R := lt_of_lt_of_le (half_pos hR₀_pos) hR.1
      have hc : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => (kw58SumLog p.1 p.2).im) (R, v n) :=
        Complex.continuous_im.continuousAt.comp (continuousAt_kw58SumLog hR_pos (hv_in n).1)
      exact (ContinuousAt.comp (g := fun p : ℝ × (Fin 3 → ℂ) => (kw58SumLog p.1 p.2).im)
        (f := fun R' : ℝ => (R', v n)) hc
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    exact intermediate_value_Icc (by linarith) hcont_n ⟨hlo_n.le, hhi_n.le⟩
  choose R hR_mem hR_im using hv_ivt
  obtain ⟨R₁, hR₁_mem, φ, hφ_mono, hR_lim⟩ := isCompact_Icc.tendsto_subseq hR_mem
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (half_pos hR₀_pos) hR₁_mem.1
  have hvφ_lim : Tendsto (v ∘ φ) atTop (𝓝 W₀) := hv_lim.comp hφ_mono.tendsto_atTop
  have hpair_lim : Tendsto (fun n => (R (φ n), v (φ n))) atTop (𝓝 (R₁, W₀)) :=
    hR_lim.prodMk_nhds hvφ_lim
  have hcont : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => kw58SumLog p.1 p.2) (R₁, W₀) :=
    continuousAt_kw58SumLog hR₁_pos hW₀_safe.1
  have hlim : Tendsto (fun n => kw58SumLog (R (φ n)) (v (φ n))) atTop
      (𝓝 (kw58SumLog R₁ W₀)) := by
    have h1 := hcont.tendsto.comp hpair_lim
    exact h1
  have him_lim : Tendsto (fun n => (kw58SumLog (R (φ n)) (v (φ n))).im) atTop
      (𝓝 (kw58SumLog R₁ W₀).im) := (Complex.continuous_im.tendsto _).comp hlim
  have hre_lim : Tendsto (fun n => (kw58SumLog (R (φ n)) (v (φ n))).re) atTop
      (𝓝 (kw58SumLog R₁ W₀).re) := (Complex.continuous_re.tendsto _).comp hlim
  have hconst_im : (fun n => (kw58SumLog (R (φ n)) (v (φ n))).im) = fun _ => 2 * Real.pi :=
    funext fun n => hR_im (φ n)
  rw [hconst_im] at him_lim
  have hR₁_im : (kw58SumLog R₁ W₀).im = 2 * Real.pi :=
    tendsto_nhds_unique him_lim tendsto_const_nhds
  have hR₁_eq : R₁ = R₀ := by
    rcases lt_trichotomy R₁ R₀ with hlt | heq | hgt
    · linarith [hmono_W₀ hR₁_pos hlt]
    · exact heq
    · linarith [hmono_W₀ hR₀_pos hgt]
  have hre_le : (kw58SumLog R₁ W₀).re ≤ 0 := by
    refine le_of_tendsto hre_lim (Filter.Eventually.of_forall fun n => ?_)
    have hRφ_pos : 0 < R (φ n) := lt_of_lt_of_le (half_pos hR₀_pos) (hR_mem (φ n)).1
    exact ((hv_in (φ n)).2 (R (φ n)) hRφ_pos (hR_im (φ n))).le
  rw [hR₁_eq] at hre_le
  linarith

private lemma isOpen_kw58SafeOpenSet3_diff_kw58ExpMixed012 :
    IsOpen (kw58SafeOpenSet3 \ kw58ExpMixed012) := by
  refine isOpen_of_not_exists_tendsto_notMem fun W₀ hW₀ u hu_not hu_lim => ?_
  have hW₀_safe : W₀ ∈ kw58SafeOpenSet3 := hW₀.1
  have hbad : ∃ R₀ : ℝ, 0 < R₀ ∧ (kw58MixedSumLog 0 1 2 R₀ W₀).im = 2 * Real.pi ∧
      (kw58MixedSumLog 0 1 2 R₀ W₀).re ≤ 0 := by
    by_contra hnone
    push Not at hnone
    exact hW₀.2 ⟨hW₀_safe.1, fun R hR him => hnone R hR him⟩
  obtain ⟨R₀, hR₀_pos, hR₀_im, hR₀_re_le⟩ := hbad
  have hR₀_re_neg : (kw58MixedSumLog 0 1 2 R₀ W₀).re < 0 := by
    have hne : kw58MixedPlus 0 1 2 R₀ W₀ ≠ 0 := (hW₀_safe.2 R₀ hR₀_pos).2.2.1
    have hre_ne : (kw58MixedSumLog 0 1 2 R₀ W₀).re ≠ 0 := fun hre0 => by
      apply hne
      apply Complex.ext
      · change (kw58MixedSumLog 0 1 2 R₀ W₀ - (2 * Real.pi : ℂ) * Complex.I).re = 0
        simp [hre0]
      · change (kw58MixedSumLog 0 1 2 R₀ W₀ - (2 * Real.pi : ℂ) * Complex.I).im = 0
        simp [hR₀_im]
    exact lt_of_le_of_ne hR₀_re_le hre_ne
  have hW₀_im0 : (W₀ 0).im < 0 := by
    rw [kw58MixedSumLog_im 0 1 2 hR₀_pos W₀] at hR₀_im
    have h1_lt : ((R₀ : ℂ) - W₀ 1).arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _)
        (Complex.slitPlane_arg_ne_pi (sub_mem_slitPlane_of_pos_of_cut hR₀_pos (hW₀_safe.1 1)))
    have h2_gt : -Real.pi < (-W₀ 2).arg := Complex.neg_pi_lt_arg (-W₀ 2)
    have h0_arg_pos : 0 < ((R₀ : ℂ) - W₀ 0).arg := by linarith
    have h0_im_pos : 0 < ((R₀ : ℂ) - W₀ 0).im := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hneg | hzero
      · linarith [Complex.arg_neg_iff.mpr hneg]
      · have hslit := sub_mem_slitPlane_of_pos_of_cut hR₀_pos (hW₀_safe.1 0)
        have hre := (Complex.mem_slitPlane_iff.mp hslit).resolve_right (not_not.mpr hzero)
        linarith [arg_eq_zero_of_im_zero_of_re_pos hzero hre]
    simpa using h0_im_pos
  have hW₀_im1 : (W₀ 1).im < 0 := by
    rw [kw58MixedSumLog_im 0 1 2 hR₀_pos W₀] at hR₀_im
    have h0_lt : ((R₀ : ℂ) - W₀ 0).arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _)
        (Complex.slitPlane_arg_ne_pi (sub_mem_slitPlane_of_pos_of_cut hR₀_pos (hW₀_safe.1 0)))
    have h2_gt : -Real.pi < (-W₀ 2).arg := Complex.neg_pi_lt_arg (-W₀ 2)
    have h1_arg_pos : 0 < ((R₀ : ℂ) - W₀ 1).arg := by linarith
    have h1_im_pos : 0 < ((R₀ : ℂ) - W₀ 1).im := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hneg | hzero
      · linarith [Complex.arg_neg_iff.mpr hneg]
      · have hslit := sub_mem_slitPlane_of_pos_of_cut hR₀_pos (hW₀_safe.1 1)
        have hre := (Complex.mem_slitPlane_iff.mp hslit).resolve_right (not_not.mpr hzero)
        linarith [arg_eq_zero_of_im_zero_of_re_pos hzero hre]
    simpa using h1_im_pos
  have hanti_W₀ : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ →
      (kw58MixedSumLog 0 1 2 R₂ W₀).im < (kw58MixedSumLog 0 1 2 R₁ W₀).im := fun hR₁ h12 => by
    rw [kw58MixedSumLog_im 0 1 2 (hR₁.trans h12) W₀, kw58MixedSumLog_im 0 1 2 hR₁ W₀]
    linarith [arg_sub_strictAnti_of_im_neg hW₀_im0 h12, arg_sub_strictAnti_of_im_neg hW₀_im1 h12]
  have hlo_gt : 2 * Real.pi < (kw58MixedSumLog 0 1 2 (R₀ / 2) W₀).im := by
    rw [← hR₀_im]; exact hanti_W₀ (half_pos hR₀_pos) (half_lt_self hR₀_pos)
  have hhi_lt : (kw58MixedSumLog 0 1 2 (2 * R₀) W₀).im < 2 * Real.pi := by
    rw [← hR₀_im]; exact hanti_W₀ hR₀_pos (by linarith)
  have hev_safe : ∀ᶠ n in atTop, u n ∈ kw58SafeOpenSet3 :=
    hu_lim.eventually (isOpen_kw58SafeOpenSet3.mem_nhds hW₀_safe)
  have hlo_lim : Tendsto (fun n => (kw58MixedSumLog 0 1 2 (R₀ / 2) (u n)).im) atTop
      (𝓝 (kw58MixedSumLog 0 1 2 (R₀ / 2) W₀).im) := by
    have hcont : ContinuousAt
        (fun p : ℝ × (Fin 3 → ℂ) => (kw58MixedSumLog 0 1 2 p.1 p.2).im) (R₀ / 2, W₀) :=
      Complex.continuous_im.continuousAt.comp
        (continuousAt_kw58MixedSumLog 0 1 2 (half_pos hR₀_pos) hW₀_safe.1)
    have h1 := hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds hu_lim)
    exact h1
  have hhi_lim : Tendsto (fun n => (kw58MixedSumLog 0 1 2 (2 * R₀) (u n)).im) atTop
      (𝓝 (kw58MixedSumLog 0 1 2 (2 * R₀) W₀).im) := by
    have hcont : ContinuousAt
        (fun p : ℝ × (Fin 3 → ℂ) => (kw58MixedSumLog 0 1 2 p.1 p.2).im) (2 * R₀, W₀) :=
      Complex.continuous_im.continuousAt.comp
        (continuousAt_kw58MixedSumLog 0 1 2 (by linarith) hW₀_safe.1)
    have h1 := hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds hu_lim)
    exact h1
  have hev_lo : ∀ᶠ n in atTop, 2 * Real.pi < (kw58MixedSumLog 0 1 2 (R₀ / 2) (u n)).im :=
    hlo_lim.eventually (Ioi_mem_nhds hlo_gt)
  have hev_hi : ∀ᶠ n in atTop, (kw58MixedSumLog 0 1 2 (2 * R₀) (u n)).im < 2 * Real.pi :=
    hhi_lim.eventually (Iio_mem_nhds hhi_lt)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_safe.and (hev_lo.and hev_hi))
  let v : ℕ → Fin 3 → ℂ := fun n => u (n + N₀)
  have hv_lim : Tendsto v atTop (𝓝 W₀) := hu_lim.comp (tendsto_add_atTop_nat N₀)
  have hv_in : ∀ n, v n ∈ kw58ExpMixed012 := fun n => by
    have hsafe := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
    by_contra hnot
    exact hu_not (n + N₀) ⟨hsafe, hnot⟩
  have hv_ivt : ∀ n, ∃ R ∈ Set.Icc (R₀ / 2) (2 * R₀),
      (kw58MixedSumLog 0 1 2 R (v n)).im = 2 * Real.pi := by
    intro n
    have hlo_n := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.1
    have hhi_n := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).2.2
    have hcont_n : ContinuousOn (fun R : ℝ => (kw58MixedSumLog 0 1 2 R (v n)).im)
        (Set.Icc (R₀ / 2) (2 * R₀)) := fun R hR => by
      have hR_pos : 0 < R := lt_of_lt_of_le (half_pos hR₀_pos) hR.1
      have hc : ContinuousAt
          (fun p : ℝ × (Fin 3 → ℂ) => (kw58MixedSumLog 0 1 2 p.1 p.2).im) (R, v n) :=
        Complex.continuous_im.continuousAt.comp
          (continuousAt_kw58MixedSumLog 0 1 2 hR_pos (hv_in n).1)
      exact (ContinuousAt.comp
        (g := fun p : ℝ × (Fin 3 → ℂ) => (kw58MixedSumLog 0 1 2 p.1 p.2).im)
        (f := fun R' : ℝ => (R', v n)) hc
        (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    exact intermediate_value_Icc' (by linarith) hcont_n ⟨hhi_n.le, hlo_n.le⟩
  choose R hR_mem hR_im using hv_ivt
  obtain ⟨R₁, hR₁_mem, φ, hφ_mono, hR_lim⟩ := isCompact_Icc.tendsto_subseq hR_mem
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (half_pos hR₀_pos) hR₁_mem.1
  have hvφ_lim : Tendsto (v ∘ φ) atTop (𝓝 W₀) := hv_lim.comp hφ_mono.tendsto_atTop
  have hpair_lim : Tendsto (fun n => (R (φ n), v (φ n))) atTop (𝓝 (R₁, W₀)) :=
    hR_lim.prodMk_nhds hvφ_lim
  have hcont : ContinuousAt
      (fun p : ℝ × (Fin 3 → ℂ) => kw58MixedSumLog 0 1 2 p.1 p.2) (R₁, W₀) :=
    continuousAt_kw58MixedSumLog 0 1 2 hR₁_pos hW₀_safe.1
  have hlim : Tendsto (fun n => kw58MixedSumLog 0 1 2 (R (φ n)) (v (φ n))) atTop
      (𝓝 (kw58MixedSumLog 0 1 2 R₁ W₀)) := by
    have h1 := hcont.tendsto.comp hpair_lim
    exact h1
  have him_lim : Tendsto (fun n => (kw58MixedSumLog 0 1 2 (R (φ n)) (v (φ n))).im) atTop
      (𝓝 (kw58MixedSumLog 0 1 2 R₁ W₀).im) := (Complex.continuous_im.tendsto _).comp hlim
  have hre_lim : Tendsto (fun n => (kw58MixedSumLog 0 1 2 (R (φ n)) (v (φ n))).re) atTop
      (𝓝 (kw58MixedSumLog 0 1 2 R₁ W₀).re) := (Complex.continuous_re.tendsto _).comp hlim
  have hconst_im : (fun n => (kw58MixedSumLog 0 1 2 (R (φ n)) (v (φ n))).im) =
      fun _ => 2 * Real.pi := funext fun n => hR_im (φ n)
  rw [hconst_im] at him_lim
  have hR₁_im : (kw58MixedSumLog 0 1 2 R₁ W₀).im = 2 * Real.pi :=
    tendsto_nhds_unique him_lim tendsto_const_nhds
  have hR₁_eq : R₁ = R₀ := by
    rcases lt_trichotomy R₁ R₀ with hlt | heq | hgt
    · linarith [hanti_W₀ hR₁_pos hlt]
    · exact heq
    · linarith [hanti_W₀ hR₀_pos hgt]
  have hre_nn : 0 ≤ (kw58MixedSumLog 0 1 2 R₁ W₀).re := by
    refine ge_of_tendsto hre_lim (Filter.Eventually.of_forall fun n => ?_)
    have hRφ_pos : 0 < R (φ n) := lt_of_lt_of_le (half_pos hR₀_pos) (hR_mem (φ n)).1
    exact ((hv_in (φ n)).2 (R (φ n)) hRφ_pos (hR_im (φ n))).le
  rw [hR₁_eq] at hre_nn
  linarith

private lemma basePointInv3_eq_invExpMap3 :
    basePointInv3 = invExpMap3 ![0, 0, (Real.log 4 : ℂ)] := by
  ext k
  fin_cases k
  · simp [basePointInv3, invExpMap3]
  · simp [basePointInv3, invExpMap3]
  · change (-4 : ℂ) = -Complex.exp (Real.log 4 : ℂ)
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    norm_num

private lemma log4Vec_im_zero :
    (fun k : Fin 3 => (![0, 0, (Real.log 4 : ℂ)] k).im) = 0 := by
  ext k
  fin_cases k <;> rfl

private lemma basePointInv3_mem_kw58ExplicitSet3 : basePointInv3 ∈ kw58ExplicitSet3 := by
  refine invExpMap3_tubeDomain_centralPolytope3_subset_kw58ExplicitSet3
    ⟨![0, 0, (Real.log 4 : ℂ)], ?_, basePointInv3_eq_invExpMap3.symm⟩
  change (fun k => (![0, 0, (Real.log 4 : ℂ)] k).im) ∈ centralPolytope3
  rw [log4Vec_im_zero]
  exact zero_mem_centralPolytope3

theorem kw58Domain3_subset_kw58ExplicitSet3 : kw58Domain3 ⊆ kw58ExplicitSet3 := by
  have h_diff_open : IsOpen (kw58SafeOpenSet3 \ kw58ExplicitSet3) := by
    have h1 : IsOpen (kw58SafeOpenSet3 \ kw58ExpPlus) := isOpen_kw58SafeOpenSet3_diff_kw58ExpPlus
    have h2 : IsOpen (kw58SafeOpenSet3 \ (conjInv3 ⁻¹' kw58ExpPlus)) := by
      have heq : kw58SafeOpenSet3 \ (conjInv3 ⁻¹' kw58ExpPlus) =
          conjInv3 ⁻¹' (kw58SafeOpenSet3 \ kw58ExpPlus) := by
        ext W
        exact ⟨fun h => ⟨kw58SafeOpenSet3_conj_invariant h.1, h.2⟩,
          fun h => ⟨by simpa [conjInv3_invol] using kw58SafeOpenSet3_conj_invariant h.1, h.2⟩⟩
      rw [heq]
      exact h1.preimage continuous_conjInv3
    have h3 : IsOpen (kw58SafeOpenSet3 \ kw58ExpMixed012) :=
      isOpen_kw58SafeOpenSet3_diff_kw58ExpMixed012
    have h4 : IsOpen (kw58SafeOpenSet3 \ (conjInv3 ⁻¹' kw58ExpMixed012)) := by
      have heq : kw58SafeOpenSet3 \ (conjInv3 ⁻¹' kw58ExpMixed012) =
          conjInv3 ⁻¹' (kw58SafeOpenSet3 \ kw58ExpMixed012) := by
        ext W
        exact ⟨fun h => ⟨kw58SafeOpenSet3_conj_invariant h.1, h.2⟩,
          fun h => ⟨by simpa [conjInv3_invol] using kw58SafeOpenSet3_conj_invariant h.1, h.2⟩⟩
      rw [heq]
      exact h3.preimage continuous_conjInv3
    have hp_diff : ∀ π : Equiv.Perm (Fin 3),
        IsOpen (kw58SafeOpenSet3 \ (permInv3 π ⁻¹' kw58ExpMixed012)) := fun π => by
      have heq : kw58SafeOpenSet3 \ (permInv3 π ⁻¹' kw58ExpMixed012) =
          permInv3 π ⁻¹' (kw58SafeOpenSet3 \ kw58ExpMixed012) := by
        ext W
        refine ⟨fun h => ⟨kw58SafeOpenSet3_perm_invariant π h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
        have hback := kw58SafeOpenSet3_perm_invariant π⁻¹ h.1
        rw [permInv3_comp, Equiv.Perm.inv_def, Equiv.symm_trans_self] at hback
        change permInv3 1 W ∈ kw58SafeOpenSet3 at hback
        rwa [permInv3_one] at hback
      rw [heq]
      exact h3.preimage (continuous_permInv3 π)
    have hpc_diff : ∀ π : Equiv.Perm (Fin 3),
        IsOpen (kw58SafeOpenSet3 \ (conjInv3 ⁻¹' (permInv3 π ⁻¹' kw58ExpMixed012))) := fun π => by
      have heq : kw58SafeOpenSet3 \ (conjInv3 ⁻¹' (permInv3 π ⁻¹' kw58ExpMixed012)) =
          conjInv3 ⁻¹' (kw58SafeOpenSet3 \ (permInv3 π ⁻¹' kw58ExpMixed012)) := by
        ext W
        exact ⟨fun h => ⟨kw58SafeOpenSet3_conj_invariant h.1, h.2⟩,
          fun h => ⟨by simpa [conjInv3_invol] using kw58SafeOpenSet3_conj_invariant h.1, h.2⟩⟩
      rw [heq]
      exact (hp_diff π).preimage continuous_conjInv3
    rw [kw58ExplicitSet3_eq_inter, Set.sdiff_inter, Set.sdiff_inter, Set.sdiff_inter,
      Set.sdiff_inter, Set.sdiff_inter, Set.sdiff_inter, Set.sdiff_inter]
    exact ((((((h1.union h2).union h3).union h4).union (hp_diff rotPerm120)).union
      (hpc_diff rotPerm120)).union (hp_diff rotPerm201)).union (hpc_diff rotPerm201)
  have hbase_safe : basePointInv3 ∈ kw58SafeOpenSet3 :=
    kw58ExplicitSet3_subset_kw58SafeOpenSet3 basePointInv3_mem_kw58ExplicitSet3
  have hsub : kw58Domain3 ⊆ kw58ExplicitSet3 ∪ (kw58SafeOpenSet3 \ kw58ExplicitSet3) := by
    intro W hW
    have hsafe : W ∈ kw58SafeOpenSet3 := connectedComponentIn_subset _ _ hW
    by_cases h : W ∈ kw58ExplicitSet3
    · exact Or.inl h
    · exact Or.inr ⟨hsafe, h⟩
  have hdisj : Disjoint kw58ExplicitSet3 (kw58SafeOpenSet3 \ kw58ExplicitSet3) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  exact isConnected_kw58Domain3.isPreconnected.subset_left_of_subset_union
    isOpen_kw58ExplicitSet3 h_diff_open hdisj hsub
    ⟨basePointInv3, mem_connectedComponentIn hbase_safe, basePointInv3_mem_kw58ExplicitSet3⟩

private lemma concaveOn_log_sin_Ioo :
    ConcaveOn ℝ (Set.Ioo 0 Real.pi) (fun x => Real.log (Real.sin x)) := by
  refine ⟨convex_Ioo 0 Real.pi, fun x hx y hy a b ha hb hab => ?_⟩
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hsin_le : a * Real.sin x + b * Real.sin y ≤ Real.sin (a * x + b * y) :=
    strictConcaveOn_sin_Icc.concaveOn.2 ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ ha hb hab
  have hlin_pos : 0 < a * Real.sin x + b * Real.sin y := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; simpa using hsy
    · have h1 : 0 < a * Real.sin x := mul_pos ha_pos hsx
      have h2 : 0 ≤ b * Real.sin y := mul_nonneg hb hsy.le
      linarith
  have hlog_conc : a * Real.log (Real.sin x) + b * Real.log (Real.sin y) ≤
      Real.log (a * Real.sin x + b * Real.sin y) :=
    strictConcaveOn_log_Ioi.concaveOn.2 hsx hsy ha hb hab
  exact hlog_conc.trans (Real.log_le_log hlin_pos hsin_le)

private lemma log_sin_jensen3 {x₀ x₁ x₂ : ℝ} (h0 : x₀ ∈ Set.Ioo 0 Real.pi)
    (h1 : x₁ ∈ Set.Ioo 0 Real.pi) (h2 : x₂ ∈ Set.Ioo 0 Real.pi) :
    Real.log (Real.sin x₀) + Real.log (Real.sin x₁) + Real.log (Real.sin x₂) ≤
      3 * Real.log (Real.sin ((x₀ + x₁ + x₂) / 3)) := by
  have hm01 : (x₀ + x₁) / 2 ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩
  have h12 : (1 / 2 : ℝ) * Real.log (Real.sin x₀) + (1 / 2 : ℝ) * Real.log (Real.sin x₁) ≤
      Real.log (Real.sin ((1 / 2 : ℝ) * x₀ + (1 / 2 : ℝ) * x₁)) :=
    concaveOn_log_sin_Ioo.2 h0 h1 (by norm_num) (by norm_num) (by norm_num)
  have heq01 : (1 / 2 : ℝ) * x₀ + (1 / 2 : ℝ) * x₁ = (x₀ + x₁) / 2 := by ring
  rw [heq01] at h12
  have h23 : (2 / 3 : ℝ) * Real.log (Real.sin ((x₀ + x₁) / 2)) +
      (1 / 3 : ℝ) * Real.log (Real.sin x₂) ≤
      Real.log (Real.sin ((2 / 3 : ℝ) * ((x₀ + x₁) / 2) + (1 / 3 : ℝ) * x₂)) :=
    concaveOn_log_sin_Ioo.2 hm01 h2 (by norm_num) (by norm_num) (by norm_num)
  have heq012 : (2 / 3 : ℝ) * ((x₀ + x₁) / 2) + (1 / 3 : ℝ) * x₂ = (x₀ + x₁ + x₂) / 3 := by ring
  rw [heq012] at h23
  linarith

private lemma sin_le_sin_half_pi {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi / 2) (hab : a ≤ b) :
    Real.sin a ≤ Real.sin b :=
  Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith [Real.pi_pos, ha], hab.trans hb⟩
    ⟨by linarith [Real.pi_pos, ha, hab], hb⟩ hab

private def wParam (α ψ : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun k => -(((Real.sin (ψ k) / Real.sin (α k - ψ k) : ℝ) : ℂ) *
    Complex.exp (((α k : ℝ) : ℂ) * Complex.I))

private lemma continuousOn_wParam (α ψ : ℝ → Fin 3 → ℝ) (s : Set ℝ)
    (hα : ContinuousOn α s) (hψ : ContinuousOn ψ s)
    (hne : ∀ t ∈ s, ∀ k : Fin 3, Real.sin (α t k - ψ t k) ≠ 0) :
    ContinuousOn (fun t => wParam (α t) (ψ t)) s := by
  refine continuousOn_pi.mpr fun k => ?_
  have hcα : ContinuousOn (fun t => α t k) s := (continuous_apply k).comp_continuousOn hα
  have hcψ : ContinuousOn (fun t => ψ t k) s := (continuous_apply k).comp_continuousOn hψ
  have hdiv : ContinuousOn
      (fun t => ((Real.sin (ψ t k) / Real.sin (α t k - ψ t k) : ℝ) : ℂ)) s :=
    Complex.continuous_ofReal.comp_continuousOn
      ((Real.continuous_sin.comp_continuousOn hcψ).div
        (Real.continuous_sin.comp_continuousOn (hcα.sub hcψ)) (fun t ht => hne t ht k))
  have hexp : ContinuousOn (fun t => Complex.exp (((α t k : ℝ) : ℂ) * Complex.I)) s :=
    Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn hcα).mul continuousOn_const)
  exact (hdiv.mul hexp).neg

private lemma wParam_diff_sub_eq {α ψ : ℝ} (hsin : Real.sin (α - ψ) ≠ 0) :
    (1 : ℂ) - (-(((Real.sin ψ / Real.sin (α - ψ) : ℝ) : ℂ) *
      Complex.exp ((α : ℂ) * Complex.I))) =
      ((Real.sin α / Real.sin (α - ψ) : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
  rw [sub_neg_eq_add]
  have hsin' : Real.sin α * Real.cos ψ - Real.cos α * Real.sin ψ ≠ 0 := by
    rwa [← Real.sin_sub]
  have hsin'' : -(Real.sin ψ * Real.cos α) + Real.sin α * Real.cos ψ ≠ 0 :=
    fun h0 => hsin' (by linarith)
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
    rw [show Real.sin (α - ψ) = -(Real.sin ψ * Real.cos α) + Real.sin α * Real.cos ψ by
      rw [Real.sin_sub]; ring]
    field_simp [hsin'']
    ring
  · rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, zero_mul,
      mul_one]
    rw [Real.sin_sub]
    field_simp [hsin']

private lemma wParam_mem_kw58ExplicitSet3 {α ψ : Fin 3 → ℝ}
    (hα : ∀ k : Fin 3, 0 < α k ∧ α k < Real.pi)
    (hψ_pos : ∀ k : Fin 3, 0 < ψ k)
    (hsum : ψ 0 + ψ 1 + ψ 2 = α 0 + α 1 + α 2 - 2 * Real.pi)
    (hre : ∑ k : Fin 3, Real.log (Real.sin (ψ k)) < ∑ k : Fin 3, Real.log (Real.sin (α k))) :
    wParam α ψ ∈ kw58ExplicitSet3 := by
  have hdiff_Ioo : ∀ k : Fin 3, 0 < α k - ψ k ∧ α k - ψ k < Real.pi := fun k => by
    refine ⟨?_, by linarith [(hα k).2, hψ_pos k]⟩
    fin_cases k <;> dsimp
    · linarith [(hα 1).2, (hα 2).2, hψ_pos 1, hψ_pos 2]
    · linarith [(hα 0).2, (hα 2).2, hψ_pos 0, hψ_pos 2]
    · linarith [(hα 0).2, (hα 1).2, hψ_pos 0, hψ_pos 1]
  have hψ_lt_α : ∀ k : Fin 3, ψ k < α k := fun k => by linarith [(hdiff_Ioo k).1]
  have hψ_lt_pi : ∀ k : Fin 3, ψ k < Real.pi := fun k => (hψ_lt_α k).trans (hα k).2
  have hsα : ∀ k : Fin 3, 0 < Real.sin (α k) :=
    fun k => Real.sin_pos_of_pos_of_lt_pi (hα k).1 (hα k).2
  have hsψ : ∀ k : Fin 3, 0 < Real.sin (ψ k) :=
    fun k => Real.sin_pos_of_pos_of_lt_pi (hψ_pos k) (hψ_lt_pi k)
  have hsd : ∀ k : Fin 3, 0 < Real.sin (α k - ψ k) :=
    fun k => Real.sin_pos_of_pos_of_lt_pi (hdiff_Ioo k).1 (hdiff_Ioo k).2
  let W := wParam α ψ
  have him_neg : ∀ k : Fin 3, (W k).im < 0 := fun k => by
    dsimp [W, wParam]
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
      zero_mul, mul_one]
    rw [zero_add]
    exact neg_lt_zero.mpr (mul_pos (div_pos (hsψ k) (hsd k)) (hsα k))
  have hcut : W ∈ invariantCutDomain3 := fun k hray => by linarith [him_neg k, hray.1]
  have harg_neg : ∀ k : Fin 3, (-W k).arg = α k := fun k => by
    dsimp [W, wParam]
    rw [neg_neg, Complex.arg_real_mul _ (div_pos (hsψ k) (hsd k)), Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [(hα k).1, Real.pi_pos], (hα k).2.le⟩
  have hsub_eq : ∀ k : Fin 3, ((1 : ℝ) : ℂ) - W k =
      ((Real.sin (α k) / Real.sin (α k - ψ k) : ℝ) : ℂ) *
        Complex.exp ((ψ k : ℂ) * Complex.I) := fun k => by
    dsimp [W, wParam]
    exact wParam_diff_sub_eq (hsd k).ne'
  have harg_sub : ∀ k : Fin 3, (((1 : ℝ) : ℂ) - W k).arg = ψ k := fun k => by
    rw [hsub_eq k, Complex.arg_real_mul _ (div_pos (hsα k) (hsd k)), Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hψ_pos k, Real.pi_pos], (hψ_lt_pi k).le⟩
  have him_one : (kw58SumLog 1 W).im = 2 * Real.pi := by
    rw [kw58SumLog_im, Fin.sum_univ_three]
    rw [harg_neg 0, harg_neg 1, harg_neg 2, harg_sub 0, harg_sub 1, harg_sub 2]
    linarith
  have hre_one : (kw58SumLog 1 W).re < 0 := by
    have hnormW : ∀ k : Fin 3, ‖W k‖ = Real.sin (ψ k) / Real.sin (α k - ψ k) := fun k => by
      dsimp [W, wParam]
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos (hsψ k) (hsd k)).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hnormS : ∀ k : Fin 3, ‖((1 : ℝ) : ℂ) - W k‖ = Real.sin (α k) / Real.sin (α k - ψ k) :=
      fun k => by
        rw [hsub_eq k, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_pos (hsα k) (hsd k)).le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hterm : ∀ k : Fin 3,
        Real.log ‖W k‖ - Real.log ‖((1 : ℝ) : ℂ) - W k‖ =
          Real.log (Real.sin (ψ k)) - Real.log (Real.sin (α k)) := fun k => by
      rw [hnormW k, hnormS k, Real.log_div (hsψ k).ne' (hsd k).ne',
        Real.log_div (hsα k).ne' (hsd k).ne']
      ring
    rw [kw58SumLog_re, Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hre
    linarith
  have hmono : ∀ {R₁ R₂ : ℝ}, R₁ < R₂ → (kw58SumLog R₁ W).im < (kw58SumLog R₂ W).im :=
    fun h12 => by
      rw [kw58SumLog_im, kw58SumLog_im, Fin.sum_univ_three, Fin.sum_univ_three]
      linarith [deltaLogIm_strictMono_of_im_neg (him_neg 0) h12,
        deltaLogIm_strictMono_of_im_neg (him_neg 1) h12,
        deltaLogIm_strictMono_of_im_neg (him_neg 2) h12]
  refine ⟨hcut, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_,
    fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_⟩
  · have hR_eq : R = 1 := by
      rcases lt_trichotomy R 1 with hlt | heq | hgt
      · linarith [hmono hlt]
      · exact heq
      · linarith [hmono hgt]
    rw [hR_eq]
    exact hre_one
  · have hb := kw58SumLog_im_gt_neg_two_pi_of_not_all_im_pos hcut
      (fun h => by linarith [h 0, him_neg 0]) hR
    change -(2 * Real.pi) < (kw58SumLog R W).im at hb
    linarith
  · have hb := kw58MixedSumLog_im_lt_two_pi_of_not_octant 0 1 2 hcut
      (fun h => by linarith [h.2.2, him_neg 2]) hR
    change (kw58MixedSumLog 0 1 2 R W).im < 2 * Real.pi at hb
    linarith
  · have hb := kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 0 1 2 hcut
      (fun h => by linarith [h.1, him_neg 0]) hR
    change -(2 * Real.pi) < (kw58MixedSumLog 0 1 2 R W).im at hb
    linarith
  · have hb := kw58MixedSumLog_im_lt_two_pi_of_not_octant 1 2 0 hcut
      (fun h => by linarith [h.2.2, him_neg 0]) hR
    change (kw58MixedSumLog 1 2 0 R W).im < 2 * Real.pi at hb
    linarith
  · have hb := kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 1 2 0 hcut
      (fun h => by linarith [h.1, him_neg 1]) hR
    change -(2 * Real.pi) < (kw58MixedSumLog 1 2 0 R W).im at hb
    linarith
  · have hb := kw58MixedSumLog_im_lt_two_pi_of_not_octant 2 0 1 hcut
      (fun h => by linarith [h.2.2, him_neg 1]) hR
    change (kw58MixedSumLog 2 0 1 R W).im < 2 * Real.pi at hb
    linarith
  · have hb := kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 2 0 1 hcut
      (fun h => by linarith [h.1, him_neg 2]) hR
    change -(2 * Real.pi) < (kw58MixedSumLog 2 0 1 R W).im at hb
    linarith

private lemma wParam_eq_of_kw58SumLog_im_eq {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain logStripBase3)
    (hpos : ∀ k : Fin 3, 0 < (Z k).im)
    (him_eq : (kw58SumLog 1 (invExpMap3 Z)).im = 2 * Real.pi) :
    let α : Fin 3 → ℝ := fun k => (Z k).im
    let ψ : Fin 3 → ℝ := fun k => (((1 : ℝ) : ℂ) - invExpMap3 Z k).arg
    invExpMap3 Z = wParam α ψ ∧
    (∀ k : Fin 3, 0 < α k ∧ α k < Real.pi) ∧
    (∀ k : Fin 3, 0 < ψ k) ∧
    ψ 0 + ψ 1 + ψ 2 = α 0 + α 1 + α 2 - 2 * Real.pi ∧
    ((kw58SumLog 1 (invExpMap3 Z)).re < 0 →
      ∑ k : Fin 3, Real.log (Real.sin (ψ k)) < ∑ k : Fin 3, Real.log (Real.sin (α k))) := by
  intro α ψ
  have hcut := invExpMap3_mem_invariantCutDomain3 hZ
  have hα : ∀ k : Fin 3, 0 < α k ∧ α k < Real.pi :=
    fun k => ⟨hpos k, (abs_lt.mp (hZ k)).2⟩
  have him_neg : ∀ k : Fin 3, (invExpMap3 Z k).im < 0 :=
    fun k => (invExpMap3_im_neg_iff hZ k).mpr (hpos k)
  have harg_neg : ∀ k : Fin 3, (-invExpMap3 Z k).arg = α k :=
    fun k => neg_invExpMap3_arg hZ k
  have hψ_bounds : ∀ k : Fin 3, 0 < ψ k ∧ ψ k < α k := fun k => by
    have h := arg_sub_lt_of_im_neg zero_lt_one (him_neg k)
    simpa [ψ, harg_neg k] using h
  have hsum : ψ 0 + ψ 1 + ψ 2 = α 0 + α 1 + α 2 - 2 * Real.pi := by
    rw [kw58SumLog_im, Fin.sum_univ_three, harg_neg 0, harg_neg 1, harg_neg 2] at him_eq
    change (α 0 - ψ 0) + (α 1 - ψ 1) + (α 2 - ψ 2) = 2 * Real.pi at him_eq
    linarith
  have hdiff_Ioo : ∀ k : Fin 3, 0 < α k - ψ k ∧ α k - ψ k < Real.pi :=
    fun k => ⟨by linarith [(hψ_bounds k).2], by linarith [(hα k).2, (hψ_bounds k).1]⟩
  have hW_eq : invExpMap3 Z = wParam α ψ := by
    ext k
    let Wk := invExpMap3 Z k
    let rk : ℝ := ‖-Wk‖
    let sk : ℝ := ‖((1 : ℝ) : ℂ) - Wk‖
    have hWk_pol : -Wk = (rk : ℂ) * Complex.exp ((α k : ℂ) * Complex.I) := by
      rw [← harg_neg k]
      exact (Complex.norm_mul_exp_arg_mul_I (-Wk)).symm
    have hSk_pol : ((1 : ℝ) : ℂ) - Wk = (sk : ℂ) * Complex.exp ((ψ k : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I (((1 : ℝ) : ℂ) - Wk)).symm
    have h1_eq : (1 : ℂ) + (rk : ℂ) * Complex.exp ((α k : ℂ) * Complex.I) =
        (sk : ℂ) * Complex.exp ((ψ k : ℂ) * Complex.I) := by
      calc (1 : ℂ) + (rk : ℂ) * Complex.exp ((α k : ℂ) * Complex.I)
          = (1 : ℂ) + (-Wk) := by rw [← hWk_pol]
        _ = ((1 : ℝ) : ℂ) - Wk := by simp only [Complex.ofReal_one]; ring
        _ = (sk : ℂ) * Complex.exp ((ψ k : ℂ) * Complex.I) := hSk_pol
    have hre1 : 1 + rk * Real.cos (α k) = sk * Real.cos (ψ k) := by
      have h := congrArg Complex.re h1_eq
      rw [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.exp_ofReal_mul_I,
        Complex.mul_re, Complex.exp_ofReal_mul_I] at h
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero] at h
      exact h
    have him1 : rk * Real.sin (α k) = sk * Real.sin (ψ k) := by
      have h := congrArg Complex.im h1_eq
      rw [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.exp_ofReal_mul_I,
        Complex.mul_im, Complex.exp_ofReal_mul_I] at h
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, zero_mul, mul_one] at h
      exact h
    have hrk_eq : rk = Real.sin (ψ k) / Real.sin (α k - ψ k) := by
      have hsd : Real.sin (α k - ψ k) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (hdiff_Ioo k).1 (hdiff_Ioo k).2).ne'
      rw [eq_div_iff hsd, Real.sin_sub]
      have hcomb : rk * (Real.sin (α k) * Real.cos (ψ k) - Real.cos (α k) * Real.sin (ψ k)) =
          Real.sin (ψ k) := by
        linear_combination Real.cos (ψ k) * him1 - Real.sin (ψ k) * hre1
      exact hcomb
    have hWk_eq : Wk = -((rk : ℂ) * Complex.exp ((α k : ℂ) * Complex.I)) := by
      rw [← hWk_pol, neg_neg]
    change Wk = wParam α ψ k
    rw [hWk_eq, hrk_eq]
    rfl
  refine ⟨hW_eq, hα, fun k => (hψ_bounds k).1, hsum, fun hre => ?_⟩
  have hsd : ∀ k : Fin 3, 0 < Real.sin (α k - ψ k) :=
    fun k => Real.sin_pos_of_pos_of_lt_pi (hdiff_Ioo k).1 (hdiff_Ioo k).2
  have hsα : ∀ k : Fin 3, 0 < Real.sin (α k) :=
    fun k => Real.sin_pos_of_pos_of_lt_pi (hα k).1 (hα k).2
  have hsψ : ∀ k : Fin 3, 0 < Real.sin (ψ k) :=
    fun k => Real.sin_pos_of_pos_of_lt_pi (hψ_bounds k).1 ((hψ_bounds k).2.trans (hα k).2)
  have hnormW : ∀ k : Fin 3, ‖invExpMap3 Z k‖ = Real.sin (ψ k) / Real.sin (α k - ψ k) := fun k => by
    rw [hW_eq]
    dsimp [wParam]
    rw [norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos (hsψ k) (hsd k)).le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnormS : ∀ k : Fin 3, ‖((1 : ℝ) : ℂ) - invExpMap3 Z k‖ =
      Real.sin (α k) / Real.sin (α k - ψ k) := fun k => by
    rw [hW_eq]
    dsimp [wParam]
    have hdiff_eq : (1 : ℂ) - (-(((Real.sin (ψ k) / Real.sin (α k - ψ k) : ℝ) : ℂ) *
        Complex.exp ((α k : ℂ) * Complex.I))) =
        ((Real.sin (α k) / Real.sin (α k - ψ k) : ℝ) : ℂ) *
          Complex.exp ((ψ k : ℂ) * Complex.I) :=
      wParam_diff_sub_eq (hsd k).ne'
    rw [hdiff_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos (hsα k) (hsd k)).le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hterm : ∀ k : Fin 3,
      Real.log ‖invExpMap3 Z k‖ - Real.log ‖((1 : ℝ) : ℂ) - invExpMap3 Z k‖ =
        Real.log (Real.sin (ψ k)) - Real.log (Real.sin (α k)) := fun k => by
    rw [hnormW k, hnormS k, Real.log_div (hsψ k).ne' (hsd k).ne',
      Real.log_div (hsα k).ne' (hsd k).ne']
    ring
  rw [kw58SumLog_re, Fin.sum_univ_three, hterm 0, hterm 1, hterm 2] at hre
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  linarith

private lemma path_in_kw58ExplicitSet3_of_interval {γ : ℝ → Fin 3 → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hmem : ∀ t ∈ Set.Icc a b, γ t ∈ kw58ExplicitSet3)
    (hb : γ b ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3) :
    γ a ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  have hpre : IsPreconnected (γ '' Set.Icc a b) := isPreconnected_Icc.image γ hcont
  have hsub : γ '' Set.Icc a b ⊆ kw58ExplicitSet3 := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmem t ht
  have hcc : connectedComponentIn kw58ExplicitSet3 (γ b) =
      connectedComponentIn kw58ExplicitSet3 basePointInv3 := (connectedComponentIn_eq hb).symm
  rw [← hcc]
  exact hpre.subset_connectedComponentIn ⟨b, ⟨hab, le_rfl⟩, rfl⟩ hsub ⟨a, ⟨le_rfl, hab⟩, rfl⟩

private lemma scale_path_to_cc {W : Fin 3 → ℂ} (hW : W ∈ kw58ExplicitSet3) {r : ℝ} (hr : 0 < r)
    (hr_cc : (fun k => (r : ℂ) * W k) ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3) :
    W ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let γ : ℝ → Fin 3 → ℂ := fun t k => (((1 - t) + t * r : ℝ) : ℂ) * W k
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    refine Continuous.continuousOn (continuous_pi fun _ => ?_)
    exact (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).add (continuous_id.mul continuous_const))).mul
      continuous_const
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ kw58ExplicitSet3 := fun t ht => by
    have hpos_t : 0 < (1 - t) + t * r := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · norm_num
      · linarith [sub_nonneg.mpr ht.2, mul_pos ht_pos hr]
    exact kw58ExplicitSet3_scale_invariant hpos_t hW
  have h0 : γ 0 = W := by ext k; simp [γ]
  have h1 : γ 1 = fun k => (r : ℂ) * W k := by ext k; simp [γ]
  rw [← h0]
  exact path_in_kw58ExplicitSet3_of_interval zero_le_one hcont hmem (by rwa [h1])

private lemma centralPolytope3_img_subset_cc :
    invExpMap3 '' TubeDomain centralPolytope3 ⊆
      connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  have hconv : Convex ℝ (TubeDomain centralPolytope3) := convex_TubeDomain convex_centralPolytope3
  have hpre : IsPreconnected (invExpMap3 '' TubeDomain centralPolytope3) :=
    hconv.isPreconnected.image invExpMap3 continuous_invExpMap3.continuousOn
  have hbase : basePointInv3 ∈ invExpMap3 '' TubeDomain centralPolytope3 := by
    refine ⟨![0, 0, (Real.log 4 : ℂ)], ?_, basePointInv3_eq_invExpMap3.symm⟩
    change (fun k => (![0, 0, (Real.log 4 : ℂ)] k).im) ∈ centralPolytope3
    rw [log4Vec_im_zero]
    exact zero_mem_centralPolytope3
  exact hpre.subset_connectedComponentIn hbase
    invExpMap3_tubeDomain_centralPolytope3_subset_kw58ExplicitSet3

private lemma cc_conj_invariant {W : Fin 3 → ℂ}
    (hW : W ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3) :
    conjInv3 W ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  have hpre : IsPreconnected (conjInv3 '' connectedComponentIn kw58ExplicitSet3 basePointInv3) :=
    isPreconnected_connectedComponentIn.image conjInv3 continuous_conjInv3.continuousOn
  have hsub : conjInv3 '' connectedComponentIn kw58ExplicitSet3 basePointInv3 ⊆
      kw58ExplicitSet3 := by
    rintro _ ⟨W', hW', rfl⟩
    exact kw58ExplicitSet3_conj_invariant (connectedComponentIn_subset _ _ hW')
  have hbase : conjInv3 basePointInv3 = basePointInv3 := by
    ext k; fin_cases k <;> simp [conjInv3, basePointInv3, map_ofNat]
  refine hpre.subset_connectedComponentIn ?_ hsub ⟨W, hW, rfl⟩
  exact ⟨basePointInv3, mem_connectedComponentIn basePointInv3_mem_kw58ExplicitSet3, hbase⟩

private lemma cc_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3) :
    permInv3 π W ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  have hpre : IsPreconnected (permInv3 π '' connectedComponentIn kw58ExplicitSet3 basePointInv3) :=
    isPreconnected_connectedComponentIn.image (permInv3 π) (continuous_permInv3 π).continuousOn
  have hsub : permInv3 π '' connectedComponentIn kw58ExplicitSet3 basePointInv3 ⊆
      kw58ExplicitSet3 := by
    rintro _ ⟨W', hW', rfl⟩
    exact kw58ExplicitSet3_perm_invariant π (connectedComponentIn_subset _ _ hW')
  have hbase_mem : permInv3 π basePointInv3 ∈ invExpMap3 '' TubeDomain centralPolytope3 := by
    have hZ : ![0, 0, (Real.log 4 : ℂ)] ∈ TubeDomain centralPolytope3 := by
      change (fun k => (![0, 0, (Real.log 4 : ℂ)] k).im) ∈ centralPolytope3
      rw [log4Vec_im_zero]
      exact zero_mem_centralPolytope3
    obtain ⟨Z', hZ', hperm⟩ := permInv3_centralPolytope3 π hZ
    rw [basePointInv3_eq_invExpMap3, hperm]
    exact ⟨Z', hZ', rfl⟩
  have hcc : connectedComponentIn kw58ExplicitSet3 (permInv3 π basePointInv3) =
      connectedComponentIn kw58ExplicitSet3 basePointInv3 :=
    (connectedComponentIn_eq (centralPolytope3_img_subset_cc hbase_mem)).symm
  rw [← hcc]
  exact hpre.subset_connectedComponentIn
    ⟨basePointInv3, mem_connectedComponentIn basePointInv3_mem_kw58ExplicitSet3, rfl⟩
    hsub ⟨W, hW, rfl⟩

private lemma three_pi_div_four_diag_mem_cc :
    (fun _ : Fin 3 => -Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)) ∈
      connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let γ : ℝ → Fin 3 → ℂ := fun t _ =>
    -Complex.exp ((((1 - t) * (3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I)
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    refine Continuous.continuousOn (continuous_pi fun _ => ?_)
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_id).mul continuous_const)).mul
        continuous_const)).neg
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ kw58ExplicitSet3 := fun t ht => by
    let αt : ℝ := (1 - t) * (3 * Real.pi / 4)
    have hαt_nn : 0 ≤ αt := mul_nonneg (sub_nonneg.mpr ht.2) (by positivity)
    have hαt_le : αt ≤ 3 * Real.pi / 4 :=
      mul_le_of_le_one_left (by positivity) (by linarith [ht.1])
    by_cases hle : αt ≤ 2 * Real.pi / 3
    · refine invExpMap3_tubeDomain_centralPolytope3_subset_kw58ExplicitSet3
        ⟨fun _ => (αt : ℂ) * Complex.I, ?_, rfl⟩
      have hstrip : (fun _ : Fin 3 => αt) ∈ logStripBase3 := fun _ => by
        rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
      have him : (fun _ : Fin 3 => ((αt : ℂ) * Complex.I).im) = fun _ => αt := by
        ext k; simp
      change (fun _ : Fin 3 => ((αt : ℂ) * Complex.I).im) ∈ centralPolytope3
      rw [him]
      refine ⟨hstrip, ?_, ?_, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      · rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      · rw [abs_le]; constructor <;> linarith [Real.pi_pos]
      · rw [abs_le]; constructor <;> linarith [Real.pi_pos]
    · push Not at hle
      let ψt : ℝ := αt - 2 * Real.pi / 3
      have hψt_pos : 0 < ψt := by dsimp [ψt]; linarith
      have hψt_le : ψt ≤ Real.pi / 12 := by dsimp [ψt]; linarith
      have hsin_lt : Real.sin ψt < Real.sin αt := by
        have h1 : Real.sin ψt ≤ Real.sin (Real.pi / 12) :=
          sin_le_sin_half_pi hψt_pos.le (by linarith [Real.pi_pos]) hψt_le
        have h2 : Real.sin (Real.pi / 12) < Real.sin (Real.pi / 4) :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
        have h3 : Real.sin (Real.pi / 4) = Real.sin (3 * Real.pi / 4) := by
          have heq : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
          rw [heq, Real.sin_pi_sub]
        have h4 : Real.sin (3 * Real.pi / 4) ≤ Real.sin αt := by
          rw [← Real.sin_pi_sub (3 * Real.pi / 4), ← Real.sin_pi_sub αt]
          exact sin_le_sin_half_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            (by linarith)
        linarith
      have hw : wParam (fun _ => αt) (fun _ => ψt) ∈ kw58ExplicitSet3 := by
        refine wParam_mem_kw58ExplicitSet3
          (fun _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
          (fun _ => hψt_pos) (by dsimp [ψt]; ring) ?_
        simp only [Fin.sum_univ_three]
        have hlog : Real.log (Real.sin ψt) < Real.log (Real.sin αt) :=
          Real.log_lt_log (Real.sin_pos_of_pos_of_lt_pi hψt_pos (by linarith [Real.pi_pos])) hsin_lt
        linarith
      have hsd : 0 < Real.sin (αt - ψt) := by
        have heq : αt - ψt = 2 * Real.pi / 3 := by dsimp [ψt]; ring
        rw [heq]
        exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      let r : ℝ := Real.sin (αt - ψt) / Real.sin ψt
      have hr_pos : 0 < r :=
        div_pos hsd (Real.sin_pos_of_pos_of_lt_pi hψt_pos (by linarith [Real.pi_pos]))
      have hscale : γ t = fun k => (r : ℂ) * wParam (fun _ => αt) (fun _ => ψt) k := by
        ext k
        dsimp [γ, wParam, r, αt]
        have h1 : Real.sin ψt ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi hψt_pos (by linarith [Real.pi_pos])).ne'
        have h2 : Real.sin (αt - ψt) ≠ 0 := hsd.ne'
        have hmul_r : r * (Real.sin ψt / Real.sin (αt - ψt)) = 1 := by
          dsimp [r]; field_simp [h1, h2]
        have hmul : (r : ℂ) * ((Real.sin ψt / Real.sin (αt - ψt) : ℝ) : ℂ) = 1 := by
          exact_mod_cast hmul_r
        have hlhs : -(1 * Complex.exp ((αt : ℂ) * Complex.I)) =
            -((r : ℂ) * ((Real.sin ψt / Real.sin (αt - ψt) : ℝ) : ℂ) *
              Complex.exp ((αt : ℂ) * Complex.I)) := by
          rw [hmul]
        rw [show ((1 - t) * (3 * Real.pi / 4) : ℝ) = αt from rfl]
        calc -Complex.exp ((αt : ℂ) * Complex.I)
            = -(1 * Complex.exp ((αt : ℂ) * Complex.I)) := by simp
          _ = -((r : ℂ) * ((Real.sin ψt / Real.sin (αt - ψt) : ℝ) : ℂ) *
                Complex.exp ((αt : ℂ) * Complex.I)) := hlhs
          _ = (r : ℂ) * -(((Real.sin ψt / Real.sin (αt - ψt) : ℝ) : ℂ) *
                Complex.exp ((αt : ℂ) * Complex.I)) := by ring
      rw [hscale]
      exact kw58ExplicitSet3_scale_invariant hr_pos hw
  have hb : γ 1 ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
    have heq : γ 1 = invExpMap3 0 := by ext k; simp [γ, invExpMap3]
    rw [heq]
    exact centralPolytope3_img_subset_cc ⟨0, zero_mem_centralPolytope3, rfl⟩
  have ha := path_in_kw58ExplicitSet3_of_interval zero_le_one hcont hmem hb
  simpa [γ] using ha

private lemma wParam_three_pi_div_four_mem_cc :
    wParam (fun _ : Fin 3 => 3 * Real.pi / 4) (fun _ : Fin 3 => Real.pi / 12) ∈
      connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let θ₁ : Fin 3 → ℝ := fun _ => 3 * Real.pi / 4
  let m₁ : Fin 3 → ℝ := fun _ => Real.pi / 12
  let r₁ : ℝ := Real.sin (Real.pi / 12) / Real.sin (2 * Real.pi / 3)
  have hr₁_pos : 0 < r₁ := div_pos
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hscale : wParam θ₁ m₁ = fun _ => (r₁ : ℂ) *
      (-Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
    ext k
    dsimp [wParam, θ₁, m₁, r₁]
    have heq : (3 * Real.pi / 4 - Real.pi / 12) = 2 * Real.pi / 3 := by ring
    rw [heq]
    ring
  have hpre : IsPreconnected ((fun t : ℝ => fun _ : Fin 3 =>
      (((1 - t) * r₁ + t * 1 : ℝ) : ℂ) *
        (-Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I))) '' Set.Icc 0 1) := by
    refine isPreconnected_Icc.image _ (Continuous.continuousOn (continuous_pi fun _ => ?_))
    exact (Complex.continuous_ofReal.comp
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))).mul continuous_const
  have hsub : ((fun t : ℝ => fun _ : Fin 3 =>
      (((1 - t) * r₁ + t * 1 : ℝ) : ℂ) *
        (-Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I))) '' Set.Icc 0 1) ⊆
      kw58ExplicitSet3 := by
    rintro _ ⟨t, ht, rfl⟩
    have hpos_t : 0 < (1 - t) * r₁ + t * 1 := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hr₁_pos
      · have h1 : 0 ≤ (1 - t) * r₁ := mul_nonneg (sub_nonneg.mpr ht.2) hr₁_pos.le
        linarith
    have h_base : (fun _ : Fin 3 => -Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)) ∈
        kw58ExplicitSet3 := connectedComponentIn_subset _ _ three_pi_div_four_diag_mem_cc
    exact kw58ExplicitSet3_scale_invariant hpos_t h_base
  have h1_eq : (fun _ : Fin 3 => (((1 - 1) * r₁ + 1 * 1 : ℝ) : ℂ) *
      (-Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I))) =
      fun _ => -Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    ext k; simp
  have h0_eq : (fun _ : Fin 3 => (((1 - 0) * r₁ + 0 * 1 : ℝ) : ℂ) *
      (-Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I))) = wParam θ₁ m₁ := by
    rw [hscale]; ext k; simp
  have hcc : connectedComponentIn kw58ExplicitSet3
      (fun _ : Fin 3 => -Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)) =
      connectedComponentIn kw58ExplicitSet3 basePointInv3 :=
    (connectedComponentIn_eq three_pi_div_four_diag_mem_cc).symm
  rw [← hcc, ← h0_eq]
  exact hpre.subset_connectedComponentIn ⟨1, ⟨zero_le_one, le_rfl⟩, h1_eq⟩ hsub
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

private lemma wParam_to_m1_mem_cc {φ₁' : Fin 3 → ℝ} (hφ₁'_pos : ∀ k : Fin 3, 0 < φ₁' k)
    (hφ₁'_sum : φ₁' 0 + φ₁' 1 + φ₁' 2 = Real.pi / 4) :
    wParam (fun _ : Fin 3 => 3 * Real.pi / 4) φ₁' ∈
      connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let θ₁ : Fin 3 → ℝ := fun _ => 3 * Real.pi / 4
  let m₁ : Fin 3 → ℝ := fun _ => Real.pi / 12
  let γ : ℝ → Fin 3 → ℂ := fun t => wParam θ₁ (fun k => (1 - t) * φ₁' k + t * m₁ k)
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    refine continuousOn_wParam (fun _ => θ₁) (fun t k => (1 - t) * φ₁' k + t * m₁ k)
      (Set.Icc 0 1) continuousOn_const
      (Continuous.continuousOn (continuous_pi fun _ =>
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))) fun t ht k => ?_
    have hkpos : ∀ l : Fin 3, 0 < (1 - t) * φ₁' l + t * m₁ l := fun l => by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hφ₁'_pos l
      · have h1 : 0 ≤ (1 - t) * φ₁' l := mul_nonneg (sub_nonneg.mpr ht.2) (hφ₁'_pos l).le
        have h2 : 0 < t * (Real.pi / 12) := mul_pos ht_pos (by positivity)
        dsimp [m₁]; linarith
    have hψ_sum : ((1 - t) * φ₁' 0 + t * m₁ 0) + ((1 - t) * φ₁' 1 + t * m₁ 1) +
        ((1 - t) * φ₁' 2 + t * m₁ 2) = Real.pi / 4 := by
      dsimp [m₁]; linear_combination (1 - t) * hφ₁'_sum
    have hψ_lt : (1 - t) * φ₁' k + t * m₁ k < Real.pi / 4 := by
      have hk0 := hkpos 0; have hk1 := hkpos 1; have hk2 := hkpos 2
      fin_cases k <;> dsimp <;> linarith
    exact (Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ₁]; linarith [Real.pi_pos, hkpos k])
      (by dsimp [θ₁]; linarith [Real.pi_pos, hkpos k])).ne'
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ kw58ExplicitSet3 := fun t ht => by
    let ψt : Fin 3 → ℝ := fun k => (1 - t) * φ₁' k + t * m₁ k
    have hψt_pos : ∀ k : Fin 3, 0 < ψt k := fun k => by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa [ψt] using hφ₁'_pos k
      · have h1 : 0 ≤ (1 - t) * φ₁' k := mul_nonneg (sub_nonneg.mpr ht.2) (hφ₁'_pos k).le
        have h2 : 0 < t * (Real.pi / 12) := mul_pos ht_pos (by positivity)
        dsimp [ψt, m₁]; linarith
    have hψt_sum : ψt 0 + ψt 1 + ψt 2 = θ₁ 0 + θ₁ 1 + θ₁ 2 - 2 * Real.pi := by
      dsimp [ψt, θ₁, m₁]
      linear_combination (1 - t) * hφ₁'_sum
    have hψt_lt : ∀ k : Fin 3, ψt k < Real.pi := fun k => by
      have hk0 := hψt_pos 0; have hk1 := hψt_pos 1; have hk2 := hψt_pos 2
      fin_cases k <;> dsimp [θ₁] at hψt_sum <;> dsimp <;> linarith [Real.pi_pos]
    refine wParam_mem_kw58ExplicitSet3
      (fun _ => ⟨by dsimp [θ₁]; positivity, by dsimp [θ₁]; linarith [Real.pi_pos]⟩)
      hψt_pos hψt_sum ?_
    have hjen := log_sin_jensen3 ⟨hψt_pos 0, hψt_lt 0⟩ ⟨hψt_pos 1, hψt_lt 1⟩
      ⟨hψt_pos 2, hψt_lt 2⟩
    have havg : (ψt 0 + ψt 1 + ψt 2) / 3 = Real.pi / 12 := by
      dsimp [θ₁] at hψt_sum; linarith
    rw [havg] at hjen
    have hsin_lt : Real.sin (Real.pi / 12) < Real.sin (3 * Real.pi / 4) := by
      have h1 : Real.sin (Real.pi / 12) < Real.sin (Real.pi / 4) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
      have h2 : Real.sin (Real.pi / 4) = Real.sin (3 * Real.pi / 4) := by
        have heq : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
        rw [heq, Real.sin_pi_sub]
      linarith
    have hlog : Real.log (Real.sin (Real.pi / 12)) < Real.log (Real.sin (3 * Real.pi / 4)) :=
      Real.log_lt_log (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
        hsin_lt
    simp only [Fin.sum_univ_three, θ₁]
    linarith
  have h0_eq : γ 0 = wParam θ₁ φ₁' := by dsimp [γ]; congr 1; ext k; ring
  have h1_eq : γ 1 = wParam θ₁ m₁ := by dsimp [γ]; congr 1; ext k; ring
  rw [← h0_eq]
  exact path_in_kw58ExplicitSet3_of_interval zero_le_one hcont hmem
    (by rw [h1_eq]; exact wParam_three_pi_div_four_mem_cc)

private lemma wParam_collar_mem_cc {α : Fin 3 → ℝ} (hα : ∀ k : Fin 3, 0 < α k ∧ α k < Real.pi)
    {c_min : ℝ} (hc_min_pos : 0 < c_min) (hc_min_le_α : ∀ k : Fin 3, c_min ≤ Real.sin (α k))
    (hc_min_le_34 : c_min ≤ Real.sin (3 * Real.pi / 4))
    (k₀ : Fin 3) {φ' : Fin 3 → ℝ} (hφ'_pos : ∀ k : Fin 3, 0 < φ' k)
    (hφ'_sum : φ' 0 + φ' 1 + φ' 2 = α 0 + α 1 + α 2 - 2 * Real.pi)
    (hφ'_c : φ' k₀ ≤ c_min ^ 3 / 2) (hφ'_pi12 : φ' k₀ < Real.pi / 12) :
    wParam α φ' ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let S : ℝ := α 0 + α 1 + α 2 - 2 * Real.pi
  let θ₁ : Fin 3 → ℝ := fun _ => 3 * Real.pi / 4
  let ε : ℝ := φ' k₀
  have hε_pos : 0 < ε := hφ'_pos k₀
  have hε_lt_S : ε < S := by
    have hk0 := hφ'_pos 0; have hk1 := hφ'_pos 1; have hk2 := hφ'_pos 2
    fin_cases k₀ <;> dsimp [ε, S] <;> linarith [hφ'_sum]
  have hε_lt_pi4 : ε < Real.pi / 4 := by linarith [Real.pi_pos]
  let α_s : ℝ → Fin 3 → ℝ := fun s k => (1 - s) * α k + s * θ₁ k
  let S_s : ℝ → ℝ := fun s => (1 - s) * S + s * (Real.pi / 4)
  let ψ_s : ℝ → Fin 3 → ℝ := fun s k =>
    if k = k₀ then ε else φ' k * ((S_s s - ε) / (S - ε))
  have hS_s_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < S_s s - ε := fun s hs => by
    have h1 : 0 ≤ (1 - s) * (S - ε) := mul_nonneg (sub_nonneg.mpr hs.2) (by linarith)
    have heq : S_s s - ε = (1 - s) * (S - ε) + s * (Real.pi / 4 - ε) := by dsimp [S_s]; ring
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [S_s]; linarith
    · have h2p : 0 < s * (Real.pi / 4 - ε) := mul_pos hs_pos (by linarith)
      linarith
  have hα_s_Ioo : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3, α_s s k ∈ Set.Ioo 0 Real.pi :=
    fun s hs k => by
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa [α_s] using hα k
      · have h1 : 0 ≤ (1 - s) * α k := mul_nonneg (sub_nonneg.mpr hs.2) (hα k).1.le
        have h2 : 0 < s * (3 * Real.pi / 4) := mul_pos hs_pos (by positivity)
        have h3 : (1 - s) * α k ≤ (1 - s) * Real.pi :=
          mul_le_mul_of_nonneg_left (hα k).2.le (sub_nonneg.mpr hs.2)
        refine ⟨by dsimp [α_s, θ₁]; linarith, ?_⟩
        dsimp [α_s, θ₁]; nlinarith [Real.pi_pos]
  have hψ_s_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3, 0 < ψ_s s k := fun s hs k => by
    dsimp [ψ_s]
    split_ifs
    · exact hε_pos
    · exact mul_pos (hφ'_pos k) (div_pos (hS_s_pos s hs) (by linarith))
  have hψ_s_sum : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ψ_s s 0 + ψ_s s 1 + ψ_s s 2 = α_s s 0 + α_s s 1 + α_s s 2 - 2 * Real.pi := fun s _ => by
    have hS_s_eq : S_s s = α_s s 0 + α_s s 1 + α_s s 2 - 2 * Real.pi := by
      dsimp [S_s, α_s, θ₁, S]; ring
    rw [← hS_s_eq]
    have hne : S - ε ≠ 0 := by linarith
    rcases (by fin_cases k₀ <;> simp : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2) with rfl | rfl | rfl
    · have h01 : φ' 1 + φ' 2 = S - ε := by dsimp [ε, S]; linarith [hφ'_sum]
      simp [ψ_s]; field_simp [hne]; linear_combination (S_s s - ε) * h01
    · have h02 : φ' 0 + φ' 2 = S - ε := by dsimp [ε, S]; linarith [hφ'_sum]
      simp [ψ_s]; field_simp [hne]; linear_combination (S_s s - ε) * h02
    · have h12 : φ' 0 + φ' 1 = S - ε := by dsimp [ε, S]; linarith [hφ'_sum]
      simp [ψ_s]; field_simp [hne]; linear_combination (S_s s - ε) * h12
  have hψ_s_lt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3, ψ_s s k < α_s s k := fun s hs k => by
    have hp0 := hψ_s_pos s hs 0; have hp1 := hψ_s_pos s hs 1; have hp2 := hψ_s_pos s hs 2
    have hm := hψ_s_sum s hs
    have ha0 := (hα_s_Ioo s hs 0).2
    have ha1 := (hα_s_Ioo s hs 1).2
    have ha2 := (hα_s_Ioo s hs 2).2
    fin_cases k <;> dsimp <;> linarith
  have hcont : ContinuousOn (fun s => wParam (α_s s) (ψ_s s)) (Set.Icc 0 1) := by
    refine continuousOn_wParam α_s ψ_s (Set.Icc 0 1)
      (Continuous.continuousOn (continuous_pi fun _ =>
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)))
      (Continuous.continuousOn (continuous_pi fun k => by
        dsimp [ψ_s]
        split_ifs
        · exact continuous_const
        · exact continuous_const.mul
            (((((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const)).sub continuous_const).div_const _)))
      fun s hs k => ?_
    have h1 := hψ_s_lt s hs k
    have h2 : α_s s k - ψ_s s k < Real.pi := by linarith [(hα_s_Ioo s hs k).2, hψ_s_pos s hs k]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) h2).ne'
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, wParam (α_s s) (ψ_s s) ∈ kw58ExplicitSet3 :=
    fun s hs => by
      refine wParam_mem_kw58ExplicitSet3 (hα_s_Ioo s hs) (hψ_s_pos s hs) (hψ_s_sum s hs) ?_
      have hψ_lt_pi : ∀ k : Fin 3, ψ_s s k < Real.pi :=
        fun k => (hψ_s_lt s hs k).trans (hα_s_Ioo s hs k).2
      have hlog_le0 : ∀ k : Fin 3, Real.log (Real.sin (ψ_s s k)) ≤ 0 := fun k =>
        Real.log_nonpos (Real.sin_pos_of_pos_of_lt_pi (hψ_s_pos s hs k) (hψ_lt_pi k)).le
          (Real.sin_le_one _)
      have hsin_eps : Real.sin ε ≤ ε := (Real.sin_lt hε_pos).le
      have hlog_eps : Real.log (Real.sin (ψ_s s k₀)) < 3 * Real.log c_min := by
        have heq : ψ_s s k₀ = ε := by simp [ψ_s]
        rw [heq]
        have h1 : Real.log (Real.sin ε) ≤ Real.log ε :=
          Real.log_le_log (Real.sin_pos_of_pos_of_lt_pi hε_pos (by linarith [Real.pi_pos]))
            hsin_eps
        have h2 : ε < c_min ^ 3 := by dsimp [ε]; linarith [pow_pos hc_min_pos 3]
        have h3 : Real.log ε < Real.log (c_min ^ 3) := Real.log_lt_log hε_pos h2
        rw [Real.log_pow] at h3
        push_cast at h3
        linarith
      have hsum_lhs : ∑ k : Fin 3, Real.log (Real.sin (ψ_s s k)) < 3 * Real.log c_min := by
        rw [Fin.sum_univ_three]
        rcases (by fin_cases k₀ <;> simp : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2) with rfl | rfl | rfl <;>
          linarith [hlog_le0 0, hlog_le0 1, hlog_le0 2]
      have hsin_α_s : ∀ k : Fin 3, c_min ≤ Real.sin (α_s s k) := fun k => by
        have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := α k) (y := θ₁ k)
          ⟨(hα k).1.le, (hα k).2.le⟩
          ⟨by dsimp [θ₁]; positivity, by dsimp [θ₁]; linarith [Real.pi_pos]⟩
          (sub_nonneg.mpr hs.2) hs.1 (by ring)
        have h1 : c_min ≤ (1 - s) * Real.sin (α k) + s * Real.sin (θ₁ k) := by
          have ha := hc_min_le_α k
          have hb : c_min ≤ Real.sin (θ₁ k) := hc_min_le_34
          nlinarith [hs.1, sub_nonneg.mpr hs.2]
        exact h1.trans hconc
      have hsum_rhs : 3 * Real.log c_min ≤ ∑ k : Fin 3, Real.log (Real.sin (α_s s k)) := by
        have hlog_k : ∀ k : Fin 3, Real.log c_min ≤ Real.log (Real.sin (α_s s k)) :=
          fun k => Real.log_le_log hc_min_pos (hsin_α_s k)
        rw [Fin.sum_univ_three]
        linarith [hlog_k 0, hlog_k 1, hlog_k 2]
      linarith
  have h0_eq : wParam (α_s 0) (ψ_s 0) = wParam α φ' := by
    congr 1
    · ext k; simp [α_s]
    · ext k; dsimp [ψ_s, S_s]
      split_ifs with h
      · simp [h, ε]
      · have hne : S - ε ≠ 0 := by linarith
        simp [hne]
  have h1_eq : wParam (α_s 1) (ψ_s 1) = wParam θ₁ (ψ_s 1) := by
    congr 1; ext k; simp [α_s]
  have h1_mem : wParam (α_s 1) (ψ_s 1) ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
    rw [h1_eq]
    refine wParam_to_m1_mem_cc (hψ_s_pos 1 ⟨zero_le_one, le_rfl⟩) ?_
    have h := hψ_s_sum 1 ⟨zero_le_one, le_rfl⟩
    dsimp [α_s, θ₁] at h
    linarith
  rw [← h0_eq]
  exact path_in_kw58ExplicitSet3_of_interval zero_le_one hcont hmem h1_mem

private lemma wParam_eq_m_mem_cc {α : Fin 3 → ℝ} (hα : ∀ k : Fin 3, 0 < α k ∧ α k < Real.pi)
    {c_min : ℝ} (hc_min_pos : 0 < c_min) (hc_min_le_α : ∀ k : Fin 3, c_min ≤ Real.sin (α k))
    (hc_min_le_34 : c_min ≤ Real.sin (3 * Real.pi / 4))
    (hS_pos : 0 < α 0 + α 1 + α 2 - 2 * Real.pi)
    (hS_lt_pi : α 0 + α 1 + α 2 - 2 * Real.pi < Real.pi)
    {W₁ : Fin 3 → ℂ} (hW₁_param : W₁ = wParam α (fun _ => (α 0 + α 1 + α 2 - 2 * Real.pi) / 3))
    (hm_re : 3 * Real.log (Real.sin ((α 0 + α 1 + α 2 - 2 * Real.pi) / 3)) <
      ∑ k : Fin 3, Real.log (Real.sin (α k))) :
    W₁ ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let S : ℝ := α 0 + α 1 + α 2 - 2 * Real.pi
  let m : Fin 3 → ℝ := fun _ => S / 3
  have hm_Ioo : S / 3 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  let ε : ℝ := min (S / 12) (min (Real.pi / 16) (c_min ^ 3 / 2))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let φ' : Fin 3 → ℝ := ![ε, ε, S - 2 * ε]
  have hφ'_pos : ∀ k : Fin 3, 0 < φ' k := fun k => by
    fin_cases k <;> dsimp [φ']
    · exact hε_pos
    · exact hε_pos
    · linarith [min_le_left (S / 12) (min (Real.pi / 16) (c_min ^ 3 / 2))]
  have hφ'_sum : φ' 0 + φ' 1 + φ' 2 = α 0 + α 1 + α 2 - 2 * Real.pi := by dsimp [φ', S]; ring
  have hφ'_c : φ' 0 ≤ c_min ^ 3 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hφ'_pi12 : φ' 0 < Real.pi / 12 := by
    have h1 : ε ≤ Real.pi / 16 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [φ']; linarith [Real.pi_pos]
  have hφ'_mem := wParam_collar_mem_cc hα hc_min_pos hc_min_le_α hc_min_le_34 0
    hφ'_pos hφ'_sum hφ'_c hφ'_pi12
  let γ : ℝ → Fin 3 → ℂ := fun t => wParam α (fun k => (1 - t) * m k + t * φ' k)
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    refine continuousOn_wParam (fun _ => α) (fun t k => (1 - t) * m k + t * φ' k)
      (Set.Icc 0 1) continuousOn_const
      (Continuous.continuousOn (continuous_pi fun _ =>
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))) fun t ht k => ?_
    have hp : ∀ l : Fin 3, 0 < (1 - t) * m l + t * φ' l := fun l => by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa [m] using hm_Ioo.1
      · have h1 : 0 ≤ (1 - t) * (S / 3) := mul_nonneg (sub_nonneg.mpr ht.2) (by linarith)
        have h2 : 0 < t * φ' l := mul_pos ht_pos (hφ'_pos l)
        dsimp [m]; linarith
    have hsum_t : ((1 - t) * m 0 + t * φ' 0) + ((1 - t) * m 1 + t * φ' 1) +
        ((1 - t) * m 2 + t * φ' 2) = S := by
      dsimp [m, S]; linear_combination t * hφ'_sum
    have hlt_α : (1 - t) * m k + t * φ' k < α k := by
      have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
      fin_cases k <;> dsimp [S] at hsum_t <;> dsimp <;> linarith [(hα 0).2, (hα 1).2, (hα 2).2]
    have hlt_pi : α k - ((1 - t) * m k + t * φ' k) < Real.pi := by linarith [(hα k).2, hp k]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt_pi).ne'
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ kw58ExplicitSet3 := fun t ht => by
    let ψt : Fin 3 → ℝ := fun k => (1 - t) * m k + t * φ' k
    have hψt_pos : ∀ k : Fin 3, 0 < ψt k := fun k => by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa [ψt, m] using hm_Ioo.1
      · have h1 : 0 ≤ (1 - t) * (S / 3) := mul_nonneg (sub_nonneg.mpr ht.2) (by linarith)
        have h2 : 0 < t * φ' k := mul_pos ht_pos (hφ'_pos k)
        dsimp [ψt, m]; linarith
    have hψt_sum : ψt 0 + ψt 1 + ψt 2 = α 0 + α 1 + α 2 - 2 * Real.pi := by
      dsimp [ψt, m, S]; linear_combination t * hφ'_sum
    have hψt_lt : ∀ k : Fin 3, ψt k < Real.pi := fun k => by
      have hk0 := hψt_pos 0; have hk1 := hψt_pos 1; have hk2 := hψt_pos 2
      have hsumS : ψt 0 + ψt 1 + ψt 2 = S := by dsimp [S]; exact hψt_sum
      fin_cases k <;> dsimp <;> linarith
    refine wParam_mem_kw58ExplicitSet3 hα hψt_pos hψt_sum ?_
    have hjen := log_sin_jensen3 ⟨hψt_pos 0, hψt_lt 0⟩ ⟨hψt_pos 1, hψt_lt 1⟩
      ⟨hψt_pos 2, hψt_lt 2⟩
    have havg : (ψt 0 + ψt 1 + ψt 2) / 3 = S / 3 := by dsimp [S] at hψt_sum ⊢; linarith
    rw [havg] at hjen
    dsimp [S] at hjen
    have h1 : ∑ k : Fin 3, Real.log (Real.sin (ψt k)) ≤
        3 * Real.log (Real.sin ((α 0 + α 1 + α 2 - 2 * Real.pi) / 3)) := by
      rw [Fin.sum_univ_three]
      exact hjen
    exact h1.trans_lt hm_re
  have h0_eq : γ 0 = W₁ := by rw [hW₁_param]; dsimp [γ, m, S]; congr 1; ext k; ring
  have h1_eq : γ 1 = wParam α φ' := by dsimp [γ]; congr 1; ext k; ring
  rw [← h0_eq]
  exact path_in_kw58ExplicitSet3_of_interval zero_le_one hcont hmem (by rwa [h1_eq])

private lemma wParam_ne_m_mem_cc {α φ : Fin 3 → ℝ} (hα : ∀ k : Fin 3, 0 < α k ∧ α k < Real.pi)
    {c_min : ℝ} (hc_min_pos : 0 < c_min) (hc_min_le_α : ∀ k : Fin 3, c_min ≤ Real.sin (α k))
    (hc_min_le_34 : c_min ≤ Real.sin (3 * Real.pi / 4))
    (hφ_pos : ∀ k : Fin 3, 0 < φ k) (hφ_sum : φ 0 + φ 1 + φ 2 = α 0 + α 1 + α 2 - 2 * Real.pi)
    (hφ_re : ∑ k : Fin 3, Real.log (Real.sin (φ k)) < ∑ k : Fin 3, Real.log (Real.sin (α k)))
    (hφ_ne : φ ≠ fun _ => (α 0 + α 1 + α 2 - 2 * Real.pi) / 3)
    {W₁ : Fin 3 → ℂ} (hW₁_param : W₁ = wParam α φ) :
    W₁ ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let S : ℝ := α 0 + α 1 + α 2 - 2 * Real.pi
  have hS_pos : 0 < S := by dsimp [S]; linarith [hφ_pos 0, hφ_pos 1, hφ_pos 2, hφ_sum]
  have hS_lt_pi : S < Real.pi := by dsimp [S]; linarith [(hα 0).2, (hα 1).2, (hα 2).2]
  have hm_Ioo : S / 3 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hex_lt : ∃ k₀ : Fin 3, φ k₀ < S / 3 ∧ ∀ k : Fin 3, φ k₀ ≤ φ k := by
    have hkmin : ∃ k₀ : Fin 3, ∀ k : Fin 3, φ k₀ ≤ φ k := by
      rcases le_total (φ 0) (φ 1) with h01 | h10
      · rcases le_total (φ 0) (φ 2) with h02 | h20
        · exact ⟨0, fun k => by fin_cases k <;> dsimp <;> linarith⟩
        · exact ⟨2, fun k => by fin_cases k <;> dsimp <;> linarith⟩
      · rcases le_total (φ 1) (φ 2) with h12 | h21
        · exact ⟨1, fun k => by fin_cases k <;> dsimp <;> linarith⟩
        · exact ⟨2, fun k => by fin_cases k <;> dsimp <;> linarith⟩
    obtain ⟨k₀, hk₀⟩ := hkmin
    refine ⟨k₀, ?_, hk₀⟩
    by_contra hge
    push Not at hge
    have hall : ∀ k : Fin 3, S / 3 ≤ φ k := fun k => hge.trans (hk₀ k)
    have heq_sum : φ 0 + φ 1 + φ 2 = S := by dsimp [S]; exact hφ_sum
    have heq_k : ∀ k : Fin 3, φ k = S / 3 := fun k => by
      fin_cases k <;> dsimp <;> linarith [hall 0, hall 1, hall 2]
    exact hφ_ne (funext heq_k)
  obtain ⟨k₀, hk₀_lt, hk₀_min⟩ := hex_lt
  let ε : ℝ := min (φ k₀ / 2) (min (Real.pi / 16) (c_min ^ 3 / 2))
  have hε_pos : 0 < ε := lt_min (half_pos (hφ_pos k₀)) (lt_min (by positivity) (by positivity))
  have hε_lt_φ : ε < φ k₀ := (min_le_left _ _).trans_lt (half_lt_self (hφ_pos k₀))
  let t₁ : ℝ := (S / 3 - ε) / (S / 3 - φ k₀)
  have ht₁_gt : 1 < t₁ := by
    dsimp [t₁]
    rw [one_lt_div (by linarith)]
    linarith
  let ψ : ℝ → Fin 3 → ℝ := fun t k => S / 3 + t * (φ k - S / 3)
  have hψ_sum : ∀ t : ℝ, ψ t 0 + ψ t 1 + ψ t 2 = S := fun t => by
    dsimp [ψ]
    have hsum_eq : φ 0 + φ 1 + φ 2 = S := by dsimp [S]; exact hφ_sum
    linear_combination t * hsum_eq
  have hψ_pos : ∀ t ∈ Set.Icc (1 : ℝ) t₁, ∀ k : Fin 3, 0 < ψ t k := fun t ht k => by
    dsimp [ψ]
    by_cases hk : φ k < S / 3
    · have hle : S / 3 - φ k ≤ S / 3 - φ k₀ := sub_le_sub_left (hk₀_min k) _
      have hmul : t * (S / 3 - φ k) ≤ t₁ * (S / 3 - φ k₀) :=
        mul_le_mul ht.2 hle (by linarith) (by linarith [ht.1])
      have ht1_eq : t₁ * (S / 3 - φ k₀) = S / 3 - ε := by
        dsimp [t₁]
        exact div_mul_cancel₀ _ (by linarith)
      linarith
    · push Not at hk
      have h1 : 0 ≤ t * (φ k - S / 3) := mul_nonneg (by linarith [ht.1]) (by linarith)
      linarith
  have hψ_k₀ : ψ t₁ k₀ = ε := by
    have hne' : S / 3 - φ k₀ ≠ 0 := by linarith
    calc ψ t₁ k₀ = S / 3 + ((S / 3 - ε) / (S / 3 - φ k₀)) * (φ k₀ - S / 3) := rfl
      _ = S / 3 - (S / 3 - ε) := by
          rw [show φ k₀ - S / 3 = -(S / 3 - φ k₀) by ring, mul_neg, div_mul_cancel₀ _ hne']
          ring
      _ = ε := by ring
  have hφ'_mem : wParam α (ψ t₁) ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
    refine wParam_collar_mem_cc hα hc_min_pos hc_min_le_α hc_min_le_34 k₀
      (hψ_pos t₁ ⟨ht₁_gt.le, le_rfl⟩) (hψ_sum t₁) ?_ ?_
    · rw [hψ_k₀]; exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [hψ_k₀]
      have h1 : ε ≤ Real.pi / 16 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [Real.pi_pos]
  let γ : ℝ → Fin 3 → ℂ := fun t => wParam α (ψ t)
  have hcont : ContinuousOn γ (Set.Icc 1 t₁) := by
    refine continuousOn_wParam (fun _ => α) ψ (Set.Icc 1 t₁) continuousOn_const
      (Continuous.continuousOn (continuous_pi fun _ =>
        continuous_const.add (continuous_id.mul continuous_const))) fun t ht k => ?_
    have hp0 := hψ_pos t ht 0; have hp1 := hψ_pos t ht 1; have hp2 := hψ_pos t ht 2
    have hsum_t := hψ_sum t
    have hlt_α : ψ t k < α k := by
      fin_cases k <;> dsimp [S] at hsum_t <;> dsimp <;> linarith [(hα 0).2, (hα 1).2, (hα 2).2]
    have hlt_pi : α k - ψ t k < Real.pi := by linarith [(hα k).2, hψ_pos t ht k]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt_pi).ne'
  have hmem : ∀ t ∈ Set.Icc (1 : ℝ) t₁, γ t ∈ kw58ExplicitSet3 := fun t ht => by
    have hp := hψ_pos t ht
    have hsum_t : ψ t 0 + ψ t 1 + ψ t 2 = α 0 + α 1 + α 2 - 2 * Real.pi := by
      dsimp [S] at hψ_sum; exact hψ_sum t
    have hlt_pi : ∀ k : Fin 3, ψ t k < Real.pi := fun k => by
      have hp0 := hp 0; have hp1 := hp 1; have hp2 := hp 2
      have hsumS := hψ_sum t
      fin_cases k <;> dsimp <;> linarith
    refine wParam_mem_kw58ExplicitSet3 hα hp hsum_t ?_
    have hm_le_φ : ∑ k : Fin 3, Real.log (Real.sin (φ k)) ≤
        3 * Real.log (Real.sin (S / 3)) := by
      have hφ_lt : ∀ k : Fin 3, φ k < Real.pi := fun k => by
        have h0 := hφ_pos 0; have h1 := hφ_pos 1; have h2 := hφ_pos 2
        fin_cases k <;> dsimp <;> linarith
      have hj := log_sin_jensen3 ⟨hφ_pos 0, hφ_lt 0⟩ ⟨hφ_pos 1, hφ_lt 1⟩
        ⟨hφ_pos 2, hφ_lt 2⟩
      have havg : (φ 0 + φ 1 + φ 2) / 3 = S / 3 := by dsimp [S]; linarith
      rw [havg] at hj
      rwa [Fin.sum_univ_three]
    have ht_pos : 0 < t := by linarith [ht.1]
    have ha_nn : 0 ≤ (t - 1) / t := div_nonneg (sub_nonneg.mpr ht.1) ht_pos.le
    have hb_pos : 0 < 1 / t := div_pos zero_lt_one ht_pos
    have hab : (t - 1) / t + 1 / t = 1 := by field_simp [ht_pos.ne']; ring
    have hcomb : ∀ k : Fin 3, ((t - 1) / t) * (S / 3) + (1 / t) * ψ t k = φ k := fun k => by
      dsimp [ψ]
      field_simp [ht_pos.ne']
      ring
    have hconc_k : ∀ k : Fin 3,
        ((t - 1) / t) * Real.log (Real.sin (S / 3)) + (1 / t) * Real.log (Real.sin (ψ t k)) ≤
          Real.log (Real.sin (φ k)) := fun k => by
      have h1 := concaveOn_log_sin_Ioo.2 hm_Ioo ⟨hp k, hlt_pi k⟩ ha_nn hb_pos.le hab
      simpa only [smul_eq_mul, hcomb k] using h1
    have hsum_conc : ((t - 1) / t) * (3 * Real.log (Real.sin (S / 3))) +
        (1 / t) * (∑ k : Fin 3, Real.log (Real.sin (ψ t k))) ≤
        ∑ k : Fin 3, Real.log (Real.sin (φ k)) := by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      linarith [hconc_k 0, hconc_k 1, hconc_k 2]
    have hmul_le : (1 / t) * (∑ k : Fin 3, Real.log (Real.sin (ψ t k))) ≤
        (1 / t) * (∑ k : Fin 3, Real.log (Real.sin (φ k))) := by
      have h1 : ((t - 1) / t) * (∑ k : Fin 3, Real.log (Real.sin (φ k))) ≤
          ((t - 1) / t) * (3 * Real.log (Real.sin (S / 3))) :=
        mul_le_mul_of_nonneg_left hm_le_φ ha_nn
      have heq : (1 / t) * (∑ k : Fin 3, Real.log (Real.sin (φ k))) =
          (∑ k : Fin 3, Real.log (Real.sin (φ k))) -
          ((t - 1) / t) * (∑ k : Fin 3, Real.log (Real.sin (φ k))) := by
        field_simp [ht_pos.ne']; ring
      linarith
    have hψ_le_φ : ∑ k : Fin 3, Real.log (Real.sin (ψ t k)) ≤
        ∑ k : Fin 3, Real.log (Real.sin (φ k)) :=
      le_of_mul_le_mul_left hmul_le hb_pos
    linarith
  have h1_eq : γ 1 = W₁ := by rw [hW₁_param]; dsimp [γ, ψ]; congr 1; ext k; ring
  rw [← h1_eq]
  exact path_in_kw58ExplicitSet3_of_interval ht₁_gt.le hcont hmem hφ'_mem

private lemma all_im_neg_mem_cc {W : Fin 3 → ℂ} (hW : W ∈ kw58ExplicitSet3)
    (hneg : ∀ k : Fin 3, (W k).im < 0) :
    W ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let Z := invLogMap3 W
  have hZ_strip : Z ∈ TubeDomain logStripBase3 := invLogMap3_mem_tubeDomain_logStripBase3 hW.1
  have hWZ : W = invExpMap3 Z := (invExpMap3_invLogMap3 hW.1).symm
  let θ : Fin 3 → ℝ := fun k => (Z k).im
  have hθ_pos : ∀ k : Fin 3, 0 < θ k := fun k => by
    rw [← invExpMap3_im_neg_iff hZ_strip k, ← hWZ]
    exact hneg k
  have hθ_lt : ∀ k : Fin 3, θ k < Real.pi := fun k => (abs_lt.mp (hZ_strip k)).2
  by_cases hsum_le : θ 0 + θ 1 + θ 2 ≤ 2 * Real.pi
  · have hZ_poly : Z ∈ TubeDomain centralPolytope3 := by
      refine ⟨hZ_strip, ?_, ?_, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [hθ_pos 0, hθ_pos 1, hθ_pos 2]
      · rw [abs_le]; constructor <;> linarith [hθ_pos 0, hθ_pos 1, hθ_pos 2, hθ_lt 2]
      · rw [abs_le]; constructor <;> linarith [hθ_pos 0, hθ_pos 1, hθ_pos 2, hθ_lt 0]
      · rw [abs_le]; constructor <;> linarith [hθ_pos 0, hθ_pos 1, hθ_pos 2, hθ_lt 1]
    rw [hWZ]
    exact centralPolytope3_img_subset_cc ⟨Z, hZ_poly, rfl⟩
  · push Not at hsum_le
    have hgt : 2 * Real.pi < ∑ k : Fin 3, (Z k).im := by rw [Fin.sum_univ_three]; exact hsum_le
    obtain ⟨R, ⟨hR_pos, hR_im⟩, _⟩ := existsUnique_kw58SumLog_im_eq_two_pi hZ_strip hθ_pos hgt
    rw [← hWZ] at hR_im
    have hR_re : (kw58SumLog R W).re < 0 := hW.2.1 R hR_pos hR_im
    let W₁ : Fin 3 → ℂ := fun k => ((R⁻¹ : ℝ) : ℂ) * W k
    have hW₁_cut : W₁ ∈ invariantCutDomain3 :=
      scale_mem_invariantCutDomain3 (inv_pos.mpr hR_pos) hW.1
    have hW₁_im : (kw58SumLog 1 W₁).im = 2 * Real.pi := by
      have hmul : R⁻¹ * R = 1 := inv_mul_cancel₀ hR_pos.ne'
      rw [← hmul, kw58SumLog_scale (inv_pos.mpr hR_pos) hR_pos hW.1]
      exact hR_im
    have hW₁_re : (kw58SumLog 1 W₁).re < 0 := by
      have hmul : R⁻¹ * R = 1 := inv_mul_cancel₀ hR_pos.ne'
      rw [← hmul, kw58SumLog_scale (inv_pos.mpr hR_pos) hR_pos hW.1]
      exact hR_re
    let Z₁ := invLogMap3 W₁
    have hZ₁_strip : Z₁ ∈ TubeDomain logStripBase3 :=
      invLogMap3_mem_tubeDomain_logStripBase3 hW₁_cut
    have hW₁Z : W₁ = invExpMap3 Z₁ := (invExpMap3_invLogMap3 hW₁_cut).symm
    have hZ₁_pos : ∀ k : Fin 3, 0 < (Z₁ k).im := fun k => by
      rw [← invExpMap3_im_neg_iff hZ₁_strip k, ← hW₁Z]
      simp only [W₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hR_pos) (hneg k)
    rw [hW₁Z] at hW₁_im hW₁_re
    obtain ⟨hW₁_param, hα, hφ_pos, hφ_sum, hφ_re_fn⟩ :=
      wParam_eq_of_kw58SumLog_im_eq hZ₁_strip hZ₁_pos hW₁_im
    have hφ_re := hφ_re_fn hW₁_re
    let α : Fin 3 → ℝ := fun k => (Z₁ k).im
    let φ : Fin 3 → ℝ := fun k => (((1 : ℝ) : ℂ) - invExpMap3 Z₁ k).arg
    change invExpMap3 Z₁ = wParam α φ at hW₁_param
    let S : ℝ := α 0 + α 1 + α 2 - 2 * Real.pi
    have hS_pos : 0 < S := by dsimp [S]; linarith [hφ_pos 0, hφ_pos 1, hφ_pos 2, hφ_sum]
    have hS_lt_pi : S < Real.pi := by dsimp [S]; linarith [(hα 0).2, (hα 1).2, (hα 2).2]
    let c_min : ℝ := min (Real.sin (α 0)) (min (Real.sin (α 1))
      (min (Real.sin (α 2)) (Real.sin (3 * Real.pi / 4))))
    have hc_min_pos : 0 < c_min := by
      have hs0 := Real.sin_pos_of_pos_of_lt_pi (hα 0).1 (hα 0).2
      have hs1 := Real.sin_pos_of_pos_of_lt_pi (hα 1).1 (hα 1).2
      have hs2 := Real.sin_pos_of_pos_of_lt_pi (hα 2).1 (hα 2).2
      have hs3 : 0 < Real.sin (3 * Real.pi / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      exact lt_min hs0 (lt_min hs1 (lt_min hs2 hs3))
    have hc_min_le_α : ∀ k : Fin 3, c_min ≤ Real.sin (α k) := fun k => by
      fin_cases k
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hc_min_le_34 : c_min ≤ Real.sin (3 * Real.pi / 4) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let m : Fin 3 → ℝ := fun _ => S / 3
    have hα' : ∀ k : Fin 3, 0 < α k ∧ α k < Real.pi := hα
    have hφ_pos' : ∀ k : Fin 3, 0 < φ k := by simpa [φ, Complex.ofReal_one] using hφ_pos
    have hφ_sum' : φ 0 + φ 1 + φ 2 = α 0 + α 1 + α 2 - 2 * Real.pi := by
      simpa [φ, α, Complex.ofReal_one] using hφ_sum
    have hφ_re' : ∑ k : Fin 3, Real.log (Real.sin (φ k)) <
        ∑ k : Fin 3, Real.log (Real.sin (α k)) := by
      simpa [φ, α, Complex.ofReal_one] using hφ_re
    have hZ₁_cc : invExpMap3 Z₁ ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
      by_cases hφ_eq_m : φ = m
      · have hm_re : 3 * Real.log (Real.sin (S / 3)) <
            ∑ k : Fin 3, Real.log (Real.sin (α k)) := by
          simpa [hφ_eq_m, m, Fin.sum_univ_three] using hφ_re'
        exact wParam_eq_m_mem_cc hα' hc_min_pos hc_min_le_α hc_min_le_34 hS_pos hS_lt_pi
          (by rw [hW₁_param, hφ_eq_m]) hm_re
      · exact @wParam_ne_m_mem_cc α φ hα' c_min hc_min_pos hc_min_le_α hc_min_le_34
          hφ_pos' hφ_sum' hφ_re' hφ_eq_m (invExpMap3 Z₁) hW₁_param
    have hW₁_cc : W₁ ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by rwa [hW₁Z]
    exact scale_path_to_cc hW (inv_pos.mpr hR_pos) hW₁_cc

private lemma mixed012_R_bound {R M₁ : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hcut : W ∈ invariantCutDomain3) (h0 : (W 0).im < 0) (h1 : (W 1).im < 0)
    (h2 : 0 < (W 2).im) (hM0 : ‖W 0‖ ≤ M₁) (hM1 : ‖W 1‖ ≤ M₁)
    (him : (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi) :
    R ≤ M₁ := by
  have ha2 := arg_neg_and_gt_neg_pi_of_im_neg (z := -W 2) (by simp [h2])
  rw [kw58MixedSumLog_im 0 1 2 hR W] at him
  have hsum_gt : Real.pi < ((R : ℂ) - W 0).arg + ((R : ℂ) - W 1).arg := by linarith [ha2.1]
  have hpi2 : Real.pi / 2 < ((R : ℂ) - W 0).arg ∨ Real.pi / 2 < ((R : ℂ) - W 1).arg := by
    by_contra hno
    push Not at hno
    linarith [hno.1, hno.2]
  rcases hpi2 with hgt | hgt
  · have hre_neg : ((R : ℂ) - W 0).re < 0 := by
      have hlt_pi : ((R : ℂ) - W 0).arg < Real.pi :=
        (arg_pos_and_lt_pi_of_im_pos (z := (R : ℂ) - W 0) (by simp [h0])).2
      have hcos_neg : Real.cos ((R : ℂ) - W 0).arg < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt (lt_trans hlt_pi (by linarith [Real.pi_pos]))
      have hre := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I ((R : ℂ) - W 0))
      rw [Complex.mul_re, Complex.exp_ofReal_mul_I] at hre
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        zero_mul, add_zero] at hre
      have hn_pos : 0 < ‖(R : ℂ) - W 0‖ :=
        norm_pos_iff.mpr (sub_ne_zero_of_pos_of_cut hR (hcut 0))
      rw [← hre]
      exact mul_neg_of_pos_of_neg hn_pos hcos_neg
    simp only [Complex.sub_re, Complex.ofReal_re] at hre_neg
    have hre_le : (W 0).re ≤ ‖W 0‖ := Complex.re_le_norm (W 0)
    linarith
  · have hre_neg : ((R : ℂ) - W 1).re < 0 := by
      have hlt_pi : ((R : ℂ) - W 1).arg < Real.pi :=
        (arg_pos_and_lt_pi_of_im_pos (z := (R : ℂ) - W 1) (by simp [h1])).2
      have hcos_neg : Real.cos ((R : ℂ) - W 1).arg < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt (lt_trans hlt_pi (by linarith [Real.pi_pos]))
      have hre := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I ((R : ℂ) - W 1))
      rw [Complex.mul_re, Complex.exp_ofReal_mul_I] at hre
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        zero_mul, add_zero] at hre
      have hn_pos : 0 < ‖(R : ℂ) - W 1‖ :=
        norm_pos_iff.mpr (sub_ne_zero_of_pos_of_cut hR (hcut 1))
      rw [← hre]
      exact mul_neg_of_pos_of_neg hn_pos hcos_neg
    simp only [Complex.sub_re, Complex.ofReal_re] at hre_neg
    have hre_le : (W 1).re ≤ ‖W 1‖ := Complex.re_le_norm (W 1)
    linarith

private lemma mem_kw58ExplicitSet3_of_mixed012 {W : Fin 3 → ℂ} (hcut : W ∈ invariantCutDomain3)
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : 0 < (W 2).im)
    (hcond : ∀ R : ℝ, 0 < R → (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi →
      0 < (kw58MixedSumLog 0 1 2 R W).re) :
    W ∈ kw58ExplicitSet3 := by
  refine ⟨hcut, fun R hR him => ?_, fun R hR him => ?_, hcond, fun R hR him => ?_,
    fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_⟩
  · have hb := kw58SumLog_im_lt_two_pi_of_not_all_im_neg hcut (fun h => by linarith [h 2]) hR
    linarith
  · have hb := kw58SumLog_im_gt_neg_two_pi_of_not_all_im_pos hcut (fun h => by linarith [h 0]) hR
    linarith
  · have hb := kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 0 1 2 hcut
      (fun h => by linarith [h.1]) hR
    linarith
  · have hb := kw58MixedSumLog_im_lt_two_pi_of_not_octant 1 2 0 hcut
      (fun h => by linarith [h.2.1]) hR
    linarith
  · have hb := kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 1 2 0 hcut
      (fun h => by linarith [h.2.2]) hR
    linarith
  · have hb := kw58MixedSumLog_im_lt_two_pi_of_not_octant 2 0 1 hcut
      (fun h => by linarith [h.1]) hR
    linarith
  · have hb := kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 2 0 1 hcut
      (fun h => by linarith [h.2.2]) hR
    linarith

private lemma mixed012_Z_0_mem_cc {θ : Fin 3 → ℝ} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1) (hθ2 : θ 2 < 0)
    (hθ_lt : ∀ k : Fin 3, |θ k| < Real.pi)
    (B : ℝ) (hB_lt_c0 : B < 2 * Real.log (min (Real.sin (θ 0)) (Real.sin (θ 1)))) :
    invExpMap3 (fun k : Fin 3 =>
      if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I else (θ k : ℂ) * Complex.I) ∈
      connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let c₀ : ℝ := min (Real.sin (θ 0)) (Real.sin (θ 1))
  have hc₀_pos : 0 < c₀ := lt_min
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (abs_lt.mp (hθ_lt 0)).2)
    (Real.sin_pos_of_pos_of_lt_pi hθ1 (abs_lt.mp (hθ_lt 1)).2)
  have hc₀_le1 : c₀ ≤ 1 := (min_le_left _ _).trans (Real.sin_le_one _)
  let Z_0 : Fin 3 → ℂ := fun k =>
    if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I else (θ k : ℂ) * Complex.I
  let Z_tgt : Fin 3 → ℂ := fun k =>
    if k = 2 then (B : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I
    else ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have hZ_tgt_cc : invExpMap3 Z_tgt ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
    refine centralPolytope3_img_subset_cc ⟨Z_tgt, ?_, rfl⟩
    have him0 : (Z_tgt 0).im = Real.pi / 2 := by simp [Z_tgt]
    have him1 : (Z_tgt 1).im = Real.pi / 2 := by simp [Z_tgt]
    have him2 : (Z_tgt 2).im = -(Real.pi / 2) := by simp [Z_tgt]
    have hstrip : (fun k => (Z_tgt k).im) ∈ logStripBase3 := fun k => by
      fin_cases k <;> dsimp
      · rw [him0]; exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [him1]; exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [him2]; exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    refine ⟨hstrip, ?_, ?_, ?_, ?_⟩ <;>
      dsimp <;> rw [him0, him1, him2, abs_le] <;> constructor <;> linarith [Real.pi_pos]
  let γ : ℝ → Fin 3 → ℂ := fun s => invExpMap3 (fun k =>
    if k = 2 then (B : ℂ) + (((1 - s) * θ 2 + s * (-(Real.pi / 2)) : ℝ) : ℂ) * Complex.I
    else (((1 - s) * θ k + s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    refine Continuous.continuousOn (continuous_invExpMap3.comp (continuous_pi fun k => ?_))
    split_ifs
    · exact continuous_const.add ((Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).mul continuous_const)
    · exact (Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).mul continuous_const
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ kw58ExplicitSet3 := fun s hs => by
    let Zs : Fin 3 → ℂ := fun k =>
      if k = 2 then (B : ℂ) + (((1 - s) * θ 2 + s * (-(Real.pi / 2)) : ℝ) : ℂ) * Complex.I
      else (((1 - s) * θ k + s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I
    let θs : Fin 3 → ℝ := fun k => (Zs k).im
    have hθs0 : θs 0 = (1 - s) * θ 0 + s * (Real.pi / 2) := by simp [θs, Zs]
    have hθs1 : θs 1 = (1 - s) * θ 1 + s * (Real.pi / 2) := by simp [θs, Zs]
    have hθs2 : θs 2 = (1 - s) * θ 2 + s * (-(Real.pi / 2)) := by simp [θs, Zs]
    have hθs0_Ioo : θs 0 ∈ Set.Ioo 0 Real.pi := by
      rw [hθs0]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using ⟨hθ0, (abs_lt.mp (hθ_lt 0)).2⟩
      · have h1 : 0 ≤ (1 - s) * θ 0 := mul_nonneg (sub_nonneg.mpr hs.2) hθ0.le
        have h2 : 0 < s * (Real.pi / 2) := mul_pos hs_pos (by positivity)
        have h3 : (1 - s) * θ 0 ≤ (1 - s) * Real.pi :=
          mul_le_mul_of_nonneg_left (abs_lt.mp (hθ_lt 0)).2.le (sub_nonneg.mpr hs.2)
        exact ⟨by linarith, by nlinarith [Real.pi_pos]⟩
    have hθs1_Ioo : θs 1 ∈ Set.Ioo 0 Real.pi := by
      rw [hθs1]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using ⟨hθ1, (abs_lt.mp (hθ_lt 1)).2⟩
      · have h1 : 0 ≤ (1 - s) * θ 1 := mul_nonneg (sub_nonneg.mpr hs.2) hθ1.le
        have h2 : 0 < s * (Real.pi / 2) := mul_pos hs_pos (by positivity)
        have h3 : (1 - s) * θ 1 ≤ (1 - s) * Real.pi :=
          mul_le_mul_of_nonneg_left (abs_lt.mp (hθ_lt 1)).2.le (sub_nonneg.mpr hs.2)
        exact ⟨by linarith, by nlinarith [Real.pi_pos]⟩
    have hθs2_Ioo : θs 2 ∈ Set.Ioo (-Real.pi) 0 := by
      rw [hθs2]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using ⟨(abs_lt.mp (hθ_lt 2)).1, hθ2⟩
      · have h1 : (1 - s) * θ 2 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hθ2.le
        have h2 : s * (-(Real.pi / 2)) < 0 :=
          mul_neg_of_pos_of_neg hs_pos (by linarith [Real.pi_pos])
        have h3 : (1 - s) * (-Real.pi) ≤ (1 - s) * θ 2 :=
          mul_le_mul_of_nonneg_left (abs_lt.mp (hθ_lt 2)).1.le (sub_nonneg.mpr hs.2)
        exact ⟨by nlinarith [Real.pi_pos], by linarith⟩
    have hZs_strip : Zs ∈ TubeDomain logStripBase3 := fun k => by
      fin_cases k <;> dsimp
      · change |θs 0| < Real.pi
        exact abs_lt.mpr ⟨by linarith [hθs0_Ioo.1, Real.pi_pos], hθs0_Ioo.2⟩
      · change |θs 1| < Real.pi
        exact abs_lt.mpr ⟨by linarith [hθs1_Ioo.1, Real.pi_pos], hθs1_Ioo.2⟩
      · change |θs 2| < Real.pi
        exact abs_lt.mpr ⟨hθs2_Ioo.1, by linarith [hθs2_Ioo.2, Real.pi_pos]⟩
    have hcut := invExpMap3_mem_invariantCutDomain3 hZs_strip
    have hw0 := (invExpMap3_im_neg_iff hZs_strip 0).mpr hθs0_Ioo.1
    have hw1 := (invExpMap3_im_neg_iff hZs_strip 1).mpr hθs1_Ioo.1
    have hw2 := (invExpMap3_im_pos_iff hZs_strip 2).mpr hθs2_Ioo.2
    refine mem_kw58ExplicitSet3_of_mixed012 hcut hw0 hw1 hw2 (fun R hR him => ?_)
    have hR_le1 : R ≤ 1 := by
      refine mixed012_R_bound hR hcut hw0 hw1 hw2 ?_ ?_ him
      · dsimp [invExpMap3, Zs]
        rw [norm_neg, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        simp [Real.exp_zero]
      · dsimp [invExpMap3, Zs]
        rw [norm_neg, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        simp [Real.exp_zero]
    have hsin0 : c₀ ≤ Real.sin (θs 0) := by
      have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := θ 0) (y := Real.pi / 2)
        ⟨hθ0.le, (abs_lt.mp (hθ_lt 0)).2.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
      have h1 : c₀ ≤ (1 - s) * Real.sin (θ 0) + s * 1 := by
        have ha := min_le_left (Real.sin (θ 0)) (Real.sin (θ 1))
        nlinarith [hs.1, sub_nonneg.mpr hs.2, hc₀_le1]
      rw [hθs0]
      simp only [smul_eq_mul, hsin_pi2] at hconc
      linarith
    have hsin1 : c₀ ≤ Real.sin (θs 1) := by
      have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := θ 1) (y := Real.pi / 2)
        ⟨hθ1.le, (abs_lt.mp (hθ_lt 1)).2.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
      have h1 : c₀ ≤ (1 - s) * Real.sin (θ 1) + s * 1 := by
        have ha := min_le_right (Real.sin (θ 0)) (Real.sin (θ 1))
        nlinarith [hs.1, sub_nonneg.mpr hs.2, hc₀_le1]
      rw [hθs1]
      simp only [smul_eq_mul, hsin_pi2] at hconc
      linarith
    have hn0 : c₀ ≤ ‖(R : ℂ) - invExpMap3 Zs 0‖ := by
      have h1 := Complex.abs_im_le_norm ((R : ℂ) - invExpMap3 Zs 0)
      have him0 : ((R : ℂ) - invExpMap3 Zs 0).im = Real.sin (θs 0) := by
        have h0 : invExpMap3 Zs 0 = -Complex.exp ((θs 0 : ℂ) * Complex.I) := by
          simp [invExpMap3, Zs, θs]
        rw [h0, sub_neg_eq_add, Complex.add_im, Complex.ofReal_im, Complex.exp_im]
        simp
      rw [him0, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθs0_Ioo.1 hθs0_Ioo.2)] at h1
      exact hsin0.trans h1
    have hn1 : c₀ ≤ ‖(R : ℂ) - invExpMap3 Zs 1‖ := by
      have h1 := Complex.abs_im_le_norm ((R : ℂ) - invExpMap3 Zs 1)
      have him1 : ((R : ℂ) - invExpMap3 Zs 1).im = Real.sin (θs 1) := by
        have h0 : invExpMap3 Zs 1 = -Complex.exp ((θs 1 : ℂ) * Complex.I) := by
          simp [invExpMap3, Zs, θs]
        rw [h0, sub_neg_eq_add, Complex.add_im, Complex.ofReal_im, Complex.exp_im]
        simp
      rw [him1, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθs1_Ioo.1 hθs1_Ioo.2)] at h1
      exact hsin1.trans h1
    have hn2 : Real.log ‖invExpMap3 Zs 2‖ = B := by
      dsimp [invExpMap3, Zs]
      rw [norm_neg, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      simp [Real.log_exp]
    rw [kw58MixedSumLog_re 0 1 2 hR (invExpMap3 Zs), hn2]
    have hl0 : Real.log c₀ ≤ Real.log ‖(R : ℂ) - invExpMap3 Zs 0‖ := Real.log_le_log hc₀_pos hn0
    have hl1 : Real.log c₀ ≤ Real.log ‖(R : ℂ) - invExpMap3 Zs 1‖ := Real.log_le_log hc₀_pos hn1
    have hlR : Real.log R ≤ 0 := Real.log_nonpos hR.le hR_le1
    linarith
  have h0_eq : γ 0 = invExpMap3 Z_0 := by
    dsimp [γ, Z_0]; congr 1; ext k; split_ifs <;> simp
  have h1_eq : γ 1 = invExpMap3 Z_tgt := by
    dsimp [γ, Z_tgt]; congr 1; ext k; split_ifs <;> simp
  rw [← h0_eq]
  exact path_in_kw58ExplicitSet3_of_interval zero_le_one hcont hmem (by rwa [h1_eq])

private lemma mixed012_Z_B_mem_cc {Z : Fin 3 → ℂ} (hZ_strip : Z ∈ TubeDomain logStripBase3)
    (hθ0 : 0 < (Z 0).im) (hθ1 : 0 < (Z 1).im) (hθ2 : (Z 2).im < 0) (B : ℝ)
    (hB_lt_bound : B < Real.log (min (Real.exp (Z 0).re) (min (Real.exp (Z 1).re) 1) *
      min (Real.sin (Z 0).im) (Real.sin (Z 1).im)) +
      Real.log (min (Real.exp (Z 0).re) (min (Real.exp (Z 1).re) 1) *
      min (Real.sin (Z 0).im) (Real.sin (Z 1).im)) -
      Real.log (max (Real.exp (Z 0).re) (max (Real.exp (Z 1).re) 1)))
    (hB_lt_c0 : B < 2 * Real.log (min (Real.sin (Z 0).im) (Real.sin (Z 1).im))) :
    invExpMap3 (fun k : Fin 3 =>
      if k = 2 then (B : ℂ) + ((Z 2).im : ℂ) * Complex.I else Z k) ∈
      connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let x : Fin 3 → ℝ := fun k => (Z k).re
  let θ : Fin 3 → ℝ := fun k => (Z k).im
  have hθ_lt : ∀ k : Fin 3, |θ k| < Real.pi := fun k => hZ_strip k
  let c₀ : ℝ := min (Real.sin (θ 0)) (Real.sin (θ 1))
  have hc₀_pos : 0 < c₀ := lt_min
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (abs_lt.mp (hθ_lt 0)).2)
    (Real.sin_pos_of_pos_of_lt_pi hθ1 (abs_lt.mp (hθ_lt 1)).2)
  let m₁ : ℝ := min (Real.exp (x 0)) (min (Real.exp (x 1)) 1)
  let M₁ : ℝ := max (Real.exp (x 0)) (max (Real.exp (x 1)) 1)
  have hm₁_pos : 0 < m₁ := lt_min (Real.exp_pos _) (lt_min (Real.exp_pos _) zero_lt_one)
  have hM₁_ge1 : 1 ≤ M₁ := (le_max_right _ _).trans (le_max_right _ _)
  let Z_B : Fin 3 → ℂ := fun k => if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I else Z k
  let Z_0 : Fin 3 → ℂ := fun k =>
    if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I else (θ k : ℂ) * Complex.I
  have hZ_0_cc : invExpMap3 Z_0 ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 :=
    mixed012_Z_0_mem_cc hθ0 hθ1 hθ2 hθ_lt B hB_lt_c0
  let γ : ℝ → Fin 3 → ℂ := fun s => invExpMap3 (fun k =>
    if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I
    else (((1 - s) * x k : ℝ) : ℂ) + (θ k : ℂ) * Complex.I)
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    refine Continuous.continuousOn (continuous_invExpMap3.comp (continuous_pi fun _ => ?_))
    split_ifs
    · exact continuous_const
    · exact (Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_id).mul continuous_const)).add continuous_const
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ kw58ExplicitSet3 := fun s hs => by
    let Zs : Fin 3 → ℂ := fun k =>
      if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I
      else (((1 - s) * x k : ℝ) : ℂ) + (θ k : ℂ) * Complex.I
    have hZs_strip : Zs ∈ TubeDomain logStripBase3 := fun k => by
      fin_cases k <;> dsimp <;> simp only [Zs, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
        Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
      · exact hZ_strip 0
      · exact hZ_strip 1
      · exact hZ_strip 2
    have hcut := invExpMap3_mem_invariantCutDomain3 hZs_strip
    have hθs0 : 0 < (Zs 0).im := by simpa [Zs] using hθ0
    have hθs1 : 0 < (Zs 1).im := by simpa [Zs] using hθ1
    have hθs2 : (Zs 2).im < 0 := by simpa [Zs] using hθ2
    have hw0 := (invExpMap3_im_neg_iff hZs_strip 0).mpr hθs0
    have hw1 := (invExpMap3_im_neg_iff hZs_strip 1).mpr hθs1
    have hw2 := (invExpMap3_im_pos_iff hZs_strip 2).mpr hθs2
    refine mem_kw58ExplicitSet3_of_mixed012 hcut hw0 hw1 hw2 (fun R hR him => ?_)
    have hle_exp : ∀ k : Fin 3, k ≠ 2 → m₁ ≤ Real.exp ((1 - s) * x k) ∧
        Real.exp ((1 - s) * x k) ≤ M₁ := fun k hk => by
      have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp_all
      have hmin : m₁ ≤ Real.exp (x k) := by
        rcases hk01 with rfl | rfl
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
      have hmin1 : m₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      have hmax : Real.exp (x k) ≤ M₁ := by
        rcases hk01 with rfl | rfl
        · exact le_max_left _ _
        · exact (le_max_left _ _).trans (le_max_right _ _)
      have hmax1 : 1 ≤ M₁ := hM₁_ge1
      have hconc := convexOn_exp.2 (Set.mem_univ (x k)) (Set.mem_univ 0)
        (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hle_M : Real.exp ((1 - s) * x k) ≤ M₁ := by
        have h1 : (1 - s) * Real.exp (x k) + s * Real.exp 0 ≤ M₁ := by
          rw [Real.exp_zero]; nlinarith [hs.1, sub_nonneg.mpr hs.2]
        have heq : (1 - s) * x k + s * 0 = (1 - s) * x k := by ring
        rw [smul_eq_mul, smul_eq_mul, heq] at hconc
        exact hconc.trans h1
      have hconv_m : m₁ ≤ Real.exp ((1 - s) * x k) := by
        rcases le_or_gt (x k) 0 with hxk_le | hxk_pos
        · have h1 : x k ≤ (1 - s) * x k := by nlinarith [hs.1]
          exact hmin.trans (Real.exp_le_exp.mpr h1)
        · have h1 : 0 ≤ (1 - s) * x k := mul_nonneg (sub_nonneg.mpr hs.2) hxk_pos.le
          have h2 : Real.exp 0 ≤ Real.exp ((1 - s) * x k) := Real.exp_le_exp.mpr h1
          rw [Real.exp_zero] at h2
          exact hmin1.trans h2
      exact ⟨hconv_m, hle_M⟩
    have hn0_norm : ‖invExpMap3 Zs 0‖ = Real.exp ((1 - s) * x 0) := by
      dsimp [invExpMap3, Zs]
      rw [norm_neg, Complex.norm_exp]
      simp
    have hn1_norm : ‖invExpMap3 Zs 1‖ = Real.exp ((1 - s) * x 1) := by
      dsimp [invExpMap3, Zs]
      rw [norm_neg, Complex.norm_exp]
      simp
    have hR_le_M : R ≤ M₁ := mixed012_R_bound hR hcut hw0 hw1 hw2
      (by rw [hn0_norm]; exact (hle_exp 0 (by simp)).2)
      (by rw [hn1_norm]; exact (hle_exp 1 (by simp)).2) him
    have hn0 : m₁ * c₀ ≤ ‖(R : ℂ) - invExpMap3 Zs 0‖ := by
      have h1 := Complex.abs_im_le_norm ((R : ℂ) - invExpMap3 Zs 0)
      have him0 : ((R : ℂ) - invExpMap3 Zs 0).im =
          Real.exp ((1 - s) * x 0) * Real.sin (θ 0) := by
        have h0 : invExpMap3 Zs 0 =
            -Complex.exp ((((1 - s) * x 0 : ℝ) : ℂ) + (θ 0 : ℂ) * Complex.I) := by
          simp [invExpMap3, Zs]
        rw [h0, sub_neg_eq_add, Complex.add_im, Complex.ofReal_im, Complex.exp_im]
        simp
      have hs0 := Real.sin_pos_of_pos_of_lt_pi hθ0 (abs_lt.mp (hθ_lt 0)).2
      rw [him0, abs_of_pos (mul_pos (Real.exp_pos _) hs0)] at h1
      have h2 : m₁ * c₀ ≤ Real.exp ((1 - s) * x 0) * Real.sin (θ 0) :=
        mul_le_mul (hle_exp 0 (by simp)).1 (min_le_left _ _) hc₀_pos.le (Real.exp_pos _).le
      exact h2.trans h1
    have hn1 : m₁ * c₀ ≤ ‖(R : ℂ) - invExpMap3 Zs 1‖ := by
      have h1 := Complex.abs_im_le_norm ((R : ℂ) - invExpMap3 Zs 1)
      have him1 : ((R : ℂ) - invExpMap3 Zs 1).im =
          Real.exp ((1 - s) * x 1) * Real.sin (θ 1) := by
        have h0 : invExpMap3 Zs 1 =
            -Complex.exp ((((1 - s) * x 1 : ℝ) : ℂ) + (θ 1 : ℂ) * Complex.I) := by
          simp [invExpMap3, Zs]
        rw [h0, sub_neg_eq_add, Complex.add_im, Complex.ofReal_im, Complex.exp_im]
        simp
      have hs1 := Real.sin_pos_of_pos_of_lt_pi hθ1 (abs_lt.mp (hθ_lt 1)).2
      rw [him1, abs_of_pos (mul_pos (Real.exp_pos _) hs1)] at h1
      have h2 : m₁ * c₀ ≤ Real.exp ((1 - s) * x 1) * Real.sin (θ 1) :=
        mul_le_mul (hle_exp 1 (by simp)).1 (min_le_right _ _) hc₀_pos.le (Real.exp_pos _).le
      exact h2.trans h1
    have hn2 : Real.log ‖invExpMap3 Zs 2‖ = B := by
      dsimp [invExpMap3, Zs]
      rw [norm_neg, Complex.norm_exp]
      simp [Real.log_exp]
    rw [kw58MixedSumLog_re 0 1 2 hR (invExpMap3 Zs), hn2]
    have hl0 : Real.log (m₁ * c₀) ≤ Real.log ‖(R : ℂ) - invExpMap3 Zs 0‖ :=
      Real.log_le_log (mul_pos hm₁_pos hc₀_pos) hn0
    have hl1 : Real.log (m₁ * c₀) ≤ Real.log ‖(R : ℂ) - invExpMap3 Zs 1‖ :=
      Real.log_le_log (mul_pos hm₁_pos hc₀_pos) hn1
    have hlR : Real.log R ≤ Real.log M₁ := Real.log_le_log hR hR_le_M
    linarith
  have h0_eq : γ 0 = invExpMap3 Z_B := by
    dsimp [γ, Z_B]; congr 1; ext k; split_ifs with h
    · rfl
    · simp [x, θ, Complex.re_add_im]
  have h1_eq : γ 1 = invExpMap3 Z_0 := by
    dsimp [γ, Z_0]; congr 1; ext k; split_ifs <;> simp
  rw [← h0_eq]
  exact path_in_kw58ExplicitSet3_of_interval zero_le_one hcont hmem (by rwa [h1_eq])

private lemma mixed012_mem_cc {W : Fin 3 → ℂ} (hW : W ∈ kw58ExplicitSet3)
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : 0 < (W 2).im) :
    W ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  let Z := invLogMap3 W
  have hZ_strip : Z ∈ TubeDomain logStripBase3 := invLogMap3_mem_tubeDomain_logStripBase3 hW.1
  have hWZ : W = invExpMap3 Z := (invExpMap3_invLogMap3 hW.1).symm
  let x : Fin 3 → ℝ := fun k => (Z k).re
  let θ : Fin 3 → ℝ := fun k => (Z k).im
  have hθ0 : 0 < θ 0 := (invExpMap3_im_neg_iff hZ_strip 0).mp (by rw [← hWZ]; exact h0)
  have hθ1 : 0 < θ 1 := (invExpMap3_im_neg_iff hZ_strip 1).mp (by rw [← hWZ]; exact h1)
  have hθ2 : θ 2 < 0 := (invExpMap3_im_pos_iff hZ_strip 2).mp (by rw [← hWZ]; exact h2)
  have hθ_lt : ∀ k : Fin 3, |θ k| < Real.pi := fun k => hZ_strip k
  by_cases hle : θ 0 + θ 1 - θ 2 ≤ 2 * Real.pi
  · have hZ_poly : Z ∈ TubeDomain centralPolytope3 := by
      refine ⟨hZ_strip, ?_, ?_, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith [(abs_lt.mp (hθ_lt 2)).1, (abs_lt.mp (hθ_lt 0)).2,
          (abs_lt.mp (hθ_lt 1)).2]
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith [(abs_lt.mp (hθ_lt 0)).2, (abs_lt.mp (hθ_lt 1)).2,
          (abs_lt.mp (hθ_lt 2)).1]
      · rw [abs_le]; constructor <;> linarith [(abs_lt.mp (hθ_lt 0)).2, (abs_lt.mp (hθ_lt 1)).2,
          (abs_lt.mp (hθ_lt 2)).1]
    rw [hWZ]
    exact centralPolytope3_img_subset_cc ⟨Z, hZ_poly, rfl⟩
  · push Not at hle
    let c₀ : ℝ := min (Real.sin (θ 0)) (Real.sin (θ 1))
    let m₁ : ℝ := min (Real.exp (x 0)) (min (Real.exp (x 1)) 1)
    let M₁ : ℝ := max (Real.exp (x 0)) (max (Real.exp (x 1)) 1)
    let B₀ : ℝ := min (Real.log (m₁ * c₀) + Real.log (m₁ * c₀) - Real.log M₁) (2 * Real.log c₀)
    let B : ℝ := min (x 2) B₀ - 1
    have hB_lt_x2 : B < x 2 := by linarith [min_le_left (x 2) B₀]
    have hB_lt_bound : B < Real.log (m₁ * c₀) + Real.log (m₁ * c₀) - Real.log M₁ := by
      have h : B₀ ≤ Real.log (m₁ * c₀) + Real.log (m₁ * c₀) - Real.log M₁ := min_le_left _ _
      linarith [min_le_right (x 2) B₀]
    have hB_lt_c0 : B < 2 * Real.log c₀ := by
      have h : B₀ ≤ 2 * Real.log c₀ := min_le_right _ _
      linarith [min_le_right (x 2) B₀]
    let Z_B : Fin 3 → ℂ := fun k => if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I else Z k
    have hZ_B_cc : invExpMap3 Z_B ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 :=
      mixed012_Z_B_mem_cc hZ_strip hθ0 hθ1 hθ2 B hB_lt_bound hB_lt_c0
    let γ : ℝ → Fin 3 → ℂ := fun t => invExpMap3 (fun k =>
      if k = 2 then (((1 - t) * x 2 + t * B : ℝ) : ℂ) + (θ 2 : ℂ) * Complex.I else Z k)
    have hcont : ContinuousOn γ (Set.Icc 0 1) := by
      refine Continuous.continuousOn (continuous_invExpMap3.comp (continuous_pi fun _ => ?_))
      split_ifs
      · exact (Complex.continuous_ofReal.comp
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))).add continuous_const
      · exact continuous_const
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ kw58ExplicitSet3 := fun t ht => by
      let Zt : Fin 3 → ℂ := fun k =>
        if k = 2 then (((1 - t) * x 2 + t * B : ℝ) : ℂ) + (θ 2 : ℂ) * Complex.I else Z k
      have hZt_strip : Zt ∈ TubeDomain logStripBase3 := fun k => by
        fin_cases k <;> dsimp <;> simp only [Zt, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
          Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
        · exact hZ_strip 0
        · exact hZ_strip 1
        · exact hZ_strip 2
      have hcut := invExpMap3_mem_invariantCutDomain3 hZt_strip
      have hw0 := (invExpMap3_im_neg_iff hZt_strip 0).mpr (by simpa [Zt] using hθ0)
      have hw1 := (invExpMap3_im_neg_iff hZt_strip 1).mpr (by simpa [Zt] using hθ1)
      have hw2 := (invExpMap3_im_pos_iff hZt_strip 2).mpr (by simpa [Zt] using hθ2)
      refine mem_kw58ExplicitSet3_of_mixed012 hcut hw0 hw1 hw2 (fun R hR him => ?_)
      have him_W : (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi := by
        rw [kw58MixedSumLog_im 0 1 2 hR W]
        rw [kw58MixedSumLog_im 0 1 2 hR (invExpMap3 Zt)] at him
        have h0_eq : invExpMap3 Zt 0 = W 0 := by rw [hWZ]; rfl
        have h1_eq : invExpMap3 Zt 1 = W 1 := by rw [hWZ]; rfl
        have h2_arg : (-invExpMap3 Zt 2).arg = (-W 2).arg := by
          rw [neg_invExpMap3_arg hZt_strip 2, hWZ, neg_invExpMap3_arg hZ_strip 2]
          simp [Zt, θ]
        rwa [h0_eq, h1_eq, h2_arg] at him
      have hre_W : 0 < (kw58MixedSumLog 0 1 2 R W).re := hW.2.2.2.1 R hR him_W
      have h0_eq : invExpMap3 Zt 0 = W 0 := by rw [hWZ]; rfl
      have h1_eq : invExpMap3 Zt 1 = W 1 := by rw [hWZ]; rfl
      have hn2_W : Real.log ‖W 2‖ = x 2 := by
        rw [hWZ]
        dsimp [invExpMap3, x]
        rw [norm_neg, Complex.norm_exp, Real.log_exp]
      have hn2_Zt : Real.log ‖invExpMap3 Zt 2‖ = (1 - t) * x 2 + t * B := by
        dsimp [invExpMap3, Zt]
        rw [norm_neg, Complex.norm_exp]
        simp [Real.log_exp]
      rw [kw58MixedSumLog_re 0 1 2 hR (invExpMap3 Zt), h0_eq, h1_eq, hn2_Zt]
      rw [kw58MixedSumLog_re 0 1 2 hR W, hn2_W] at hre_W
      have hx_le : (1 - t) * x 2 + t * B ≤ x 2 := by nlinarith [ht.1, ht.2, hB_lt_x2]
      linarith
    have h0_eq : γ 0 = W := by
      rw [hWZ]
      dsimp [γ]
      congr 1; ext k; split_ifs with h
      · rw [h]; simp [x, θ, Complex.re_add_im]
      · rfl
    have h1_eq : γ 1 = invExpMap3 Z_B := by
      dsimp [γ, Z_B]; congr 1; ext k; split_ifs <;> simp
    rw [← h0_eq]
    exact path_in_kw58ExplicitSet3_of_interval zero_le_one hcont hmem (by rwa [h1_eq])

private lemma permInv3_swap_invol (a b : Fin 3) (W : Fin 3 → ℂ) :
    permInv3 (Equiv.swap a b) (permInv3 (Equiv.swap a b) W) = W := by
  rw [permInv3_comp]
  have hid : (Equiv.swap a b).trans (Equiv.swap a b) = 1 := by
    nth_rw 2 [← Equiv.symm_swap a b]
    exact Equiv.self_trans_symm (Equiv.swap a b)
  rw [hid]
  exact permInv3_one W

private lemma kw58ExplicitSet3_subset_cc :
    kw58ExplicitSet3 ⊆ connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
  intro W hW
  let Z := invLogMap3 W
  have hZ_strip : Z ∈ TubeDomain logStripBase3 := invLogMap3_mem_tubeDomain_logStripBase3 hW.1
  have hWZ : W = invExpMap3 Z := (invExpMap3_invLogMap3 hW.1).symm
  by_cases him0 : ∃ k : Fin 3, (W k).im = 0
  · obtain ⟨k₀, hk₀⟩ := him0
    have hθk₀ : (Z k₀).im = 0 := (invExpMap3_im_eq_zero_iff hZ_strip k₀).mp (by rwa [← hWZ])
    have hθ_lt : ∀ k : Fin 3, |(Z k).im| < Real.pi := fun k => hZ_strip k
    have hZ_poly : Z ∈ TubeDomain centralPolytope3 := by
      rcases (by fin_cases k₀ <;> simp : k₀ = 0 ∨ k₀ = 1 ∨ k₀ = 2) with rfl | rfl | rfl <;>
        refine ⟨hZ_strip, ?_, ?_, ?_, ?_⟩ <;>
        rw [abs_le] <;>
        constructor <;>
        linarith [(abs_lt.mp (hθ_lt 0)).1, (abs_lt.mp (hθ_lt 0)).2,
          (abs_lt.mp (hθ_lt 1)).1, (abs_lt.mp (hθ_lt 1)).2,
          (abs_lt.mp (hθ_lt 2)).1, (abs_lt.mp (hθ_lt 2)).2, hθk₀]
    rw [hWZ]
    exact centralPolytope3_img_subset_cc ⟨Z, hZ_poly, rfl⟩
  · push Not at him0
    rcases lt_or_gt_of_ne (him0 0) with h0n | h0p <;>
      rcases lt_or_gt_of_ne (him0 1) with h1n | h1p <;>
      rcases lt_or_gt_of_ne (him0 2) with h2n | h2p
    · exact all_im_neg_mem_cc hW fun k => by fin_cases k <;> assumption
    · exact mixed012_mem_cc hW h0n h1n h2p
    · have hW' := kw58ExplicitSet3_perm_invariant (Equiv.swap 0 1) hW
      have hW'_cc : permInv3 (Equiv.swap 0 1) W ∈
          connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
        refine mixed012_mem_cc hW' ?_ ?_ ?_ <;>
          rw [permInv3_swap01] <;> simp [h0n, h2n, h1p]
      have hback := cc_perm_invariant (Equiv.swap 0 1) hW'_cc
      rwa [permInv3_swap_invol] at hback
    · have hWc := kw58ExplicitSet3_conj_invariant hW
      have hWc' := kw58ExplicitSet3_perm_invariant (Equiv.swap 1 2) hWc
      have hWc'_cc : permInv3 (Equiv.swap 1 2) (conjInv3 W) ∈
          connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
        refine mixed012_mem_cc hWc' ?_ ?_ ?_ <;>
          rw [permInv3_swap12] <;> simp [conjInv3, h0n, h1p, h2p]
      have hback := cc_perm_invariant (Equiv.swap 1 2) hWc'_cc
      rw [permInv3_swap_invol] at hback
      simpa [conjInv3_invol] using cc_conj_invariant hback
    · have hW' := kw58ExplicitSet3_perm_invariant (Equiv.swap 1 2) hW
      have hW'_cc : permInv3 (Equiv.swap 1 2) W ∈
          connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
        refine mixed012_mem_cc hW' ?_ ?_ ?_ <;>
          rw [permInv3_swap12] <;> simp [h0p, h1n, h2n]
      have hback := cc_perm_invariant (Equiv.swap 1 2) hW'_cc
      rwa [permInv3_swap_invol] at hback
    · have hWc := kw58ExplicitSet3_conj_invariant hW
      have hWc' := kw58ExplicitSet3_perm_invariant (Equiv.swap 0 1) hWc
      have hWc'_cc : permInv3 (Equiv.swap 0 1) (conjInv3 W) ∈
          connectedComponentIn kw58ExplicitSet3 basePointInv3 := by
        refine mixed012_mem_cc hWc' ?_ ?_ ?_ <;>
          rw [permInv3_swap01] <;> simp [conjInv3, h0p, h1n, h2p]
      have hback := cc_perm_invariant (Equiv.swap 0 1) hWc'_cc
      rw [permInv3_swap_invol] at hback
      simpa [conjInv3_invol] using cc_conj_invariant hback
    · have hWc := kw58ExplicitSet3_conj_invariant hW
      have hWc_cc : conjInv3 W ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 :=
        mixed012_mem_cc hWc (by simp [conjInv3, h0p]) (by simp [conjInv3, h1p])
          (by simp [conjInv3, h2n])
      simpa [conjInv3_invol] using cc_conj_invariant hWc_cc
    · have hWc := kw58ExplicitSet3_conj_invariant hW
      have hWc_cc : conjInv3 W ∈ connectedComponentIn kw58ExplicitSet3 basePointInv3 :=
        all_im_neg_mem_cc hWc fun k => by
          fin_cases k <;> simp [conjInv3, h0p, h1p, h2p]
      simpa [conjInv3_invol] using cc_conj_invariant hWc_cc

theorem isConnected_kw58ExplicitSet3 : IsConnected kw58ExplicitSet3 := by
  have heq : kw58ExplicitSet3 = connectedComponentIn kw58ExplicitSet3 basePointInv3 :=
    Set.Subset.antisymm kw58ExplicitSet3_subset_cc
      (connectedComponentIn_subset kw58ExplicitSet3 basePointInv3)
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr basePointInv3_mem_kw58ExplicitSet3

theorem kw58ExplicitSet3_eq_kw58Domain3 : kw58ExplicitSet3 = kw58Domain3 :=
  Set.Subset.antisymm
    (isConnected_kw58ExplicitSet3.isPreconnected.subset_connectedComponentIn
      basePointInv3_mem_kw58ExplicitSet3 kw58ExplicitSet3_subset_kw58SafeOpenSet3)
    kw58Domain3_subset_kw58ExplicitSet3

theorem kw58Domain3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ kw58Domain3) :
    conjInv3 W ∈ kw58Domain3 := by
  rw [← kw58ExplicitSet3_eq_kw58Domain3] at hW ⊢
  exact kw58ExplicitSet3_conj_invariant hW

end

end QFT
