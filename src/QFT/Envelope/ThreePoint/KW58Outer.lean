import QFT.Envelope.Core.Statements
import QFT.Envelope.ThreePoint.Trimming
import QFT.Envelope.ThreePoint.Barriers.HolomorphyDomain
import QFT.Envelope.Core.RiemannSheaf

open scoped Topology BigOperators
open Filter

namespace QFT

noncomputable section

def kw58FPrimePlus (R : ℝ) (W : Fin 3 → ℂ) : ℂ :=
  (∑ k : Fin 3, (Complex.log (-W k) - Complex.log ((R : ℂ) - W k))) -
    (2 * Real.pi : ℂ) * Complex.I

def kw58FPrimeMinus (R : ℝ) (W : Fin 3 → ℂ) : ℂ :=
  (∑ k : Fin 3, (Complex.log (-W k) - Complex.log ((R : ℂ) - W k))) +
    (2 * Real.pi : ℂ) * Complex.I

def kw58MixedPlus (i j k : Fin 3) (R : ℝ) (W : Fin 3 → ℂ) : ℂ :=
  Complex.log ((R : ℂ) - W i) + Complex.log ((R : ℂ) - W j) -
    Complex.log (-W k) - Complex.log (R : ℂ) - (2 * Real.pi : ℂ) * Complex.I

def kw58MixedMinus (i j k : Fin 3) (R : ℝ) (W : Fin 3 → ℂ) : ℂ :=
  Complex.log ((R : ℂ) - W i) + Complex.log ((R : ℂ) - W j) -
    Complex.log (-W k) - Complex.log (R : ℂ) + (2 * Real.pi : ℂ) * Complex.I

def kw58Poly (R : ℝ) (W : Fin 3 → ℂ) : ℂ :=
  W 0 * W 1 + W 1 * W 2 + W 2 * W 0 - (R : ℂ) * (W 0 + W 1 + W 2) + (R : ℂ) ^ 2

def kw58MixedPoly (i j k : Fin 3) (R : ℝ) (W : Fin 3 → ℂ) : ℂ :=
  (W i - (R : ℂ)) * (W j - (R : ℂ)) + (R : ℂ) * W k

def kw58SafeOpenSet3 : Set (Fin 3 → ℂ) :=
  { W ∈ invariantCutDomain3 |
    ∀ R : ℝ, 0 < R →
      kw58FPrimePlus R W ≠ 0 ∧ kw58FPrimeMinus R W ≠ 0 ∧
      kw58MixedPlus 0 1 2 R W ≠ 0 ∧ kw58MixedMinus 0 1 2 R W ≠ 0 ∧
      kw58MixedPlus 1 2 0 R W ≠ 0 ∧ kw58MixedMinus 1 2 0 R W ≠ 0 ∧
      kw58MixedPlus 2 0 1 R W ≠ 0 ∧ kw58MixedMinus 2 0 1 R W ≠ 0 }

def kw58Domain3 : Set (Fin 3 → ℂ) :=
  connectedComponentIn kw58SafeOpenSet3 basePointInv3

private def kw58SumLog (R : ℝ) (W : Fin 3 → ℂ) : ℂ :=
  ∑ k : Fin 3, (Complex.log (-W k) - Complex.log ((R : ℂ) - W k))

private def kw58MixedSumLog (i j k : Fin 3) (R : ℝ) (W : Fin 3 → ℂ) : ℂ :=
  Complex.log ((R : ℂ) - W i) + Complex.log ((R : ℂ) - W j) -
    Complex.log (-W k) - Complex.log (R : ℂ)

private lemma sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay {R : ℝ} (hR : 0 < R) {w : ℂ}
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

private lemma ofReal_mem_slitPlane_of_pos {R : ℝ} (hR : 0 < R) :
    (R : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simpa using hR

private lemma sub_ne_zero_of_pos_of_notMem_nonnegRealRay {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∉ nonnegRealRay) : (R : ℂ) - w ≠ 0 :=
  Complex.slitPlane_ne_zero (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR hw)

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

private lemma im_pos_of_deltaLogIm_neg {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : w ∉ nonnegRealRay)
    (hneg : (-w).arg - ((R : ℂ) - w).arg < 0) : 0 < w.im := by
  rcases lt_trichotomy w.im 0 with himneg | hzero | himpos
  · linarith [(deltaLogIm_pos_and_lt_pi hR himneg).1]
  · rw [deltaLogIm_eq_zero_of_im_zero hR hw hzero] at hneg
    exact False.elim (lt_irrefl 0 hneg)
  · exact himpos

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

private lemma conj_notMem_nonnegRealRay {w : ℂ} (hw : w ∉ nonnegRealRay) :
    starRingEnd ℂ w ∉ nonnegRealRay := by
  intro h
  refine hw ⟨?_, ?_⟩
  · simpa using neg_eq_zero.mp h.1
  · simpa using h.2

private lemma conjInv3_mem_invariantCutDomain3 {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    conjInv3 W ∈ invariantCutDomain3 :=
  fun k => conj_notMem_nonnegRealRay (hW k)

private lemma conjInv3_involutive (W : Fin 3 → ℂ) : conjInv3 (conjInv3 W) = W := by
  ext k
  exact Complex.conj_conj (W k)

private lemma log_conj_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.log (starRingEnd ℂ z) = starRingEnd ℂ (Complex.log z) :=
  Complex.log_conj z (Complex.slitPlane_arg_ne_pi hz)

private lemma kw58FPrimeMinus_eq_conj {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    kw58FPrimeMinus R W = starRingEnd ℂ (kw58FPrimePlus R (conjInv3 W)) := by
  have hterm : ∀ k : Fin 3,
      Complex.log (-W k) - Complex.log ((R : ℂ) - W k) =
        starRingEnd ℂ (Complex.log (-conjInv3 W k) - Complex.log ((R : ℂ) - conjInv3 W k)) := by
    intro k
    have h1 : -conjInv3 W k = starRingEnd ℂ (-W k) := by simp [conjInv3]
    have h2 : (R : ℂ) - conjInv3 W k = starRingEnd ℂ ((R : ℂ) - W k) := by
      simp [conjInv3]
    rw [h1, h2,
      log_conj_of_slitPlane (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k)),
      log_conj_of_slitPlane (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR (hW k)),
      ← map_sub, Complex.conj_conj]
  dsimp [kw58FPrimeMinus, kw58FPrimePlus]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
  simp only [map_sub, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma kw58MixedMinus_eq_conj (i j k : Fin 3) {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    kw58MixedMinus i j k R W = starRingEnd ℂ (kw58MixedPlus i j k R (conjInv3 W)) := by
  have hsub : ∀ l : Fin 3,
      Complex.log ((R : ℂ) - conjInv3 W l) = starRingEnd ℂ (Complex.log ((R : ℂ) - W l)) := by
    intro l
    have h : (R : ℂ) - conjInv3 W l = starRingEnd ℂ ((R : ℂ) - W l) := by simp [conjInv3]
    rw [h, log_conj_of_slitPlane (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR (hW l))]
  have hneg : Complex.log (-conjInv3 W k) = starRingEnd ℂ (Complex.log (-W k)) := by
    have h : -conjInv3 W k = starRingEnd ℂ (-W k) := by simp [conjInv3]
    rw [h, log_conj_of_slitPlane (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k))]
  have hRlog : Complex.log (R : ℂ) = starRingEnd ℂ (Complex.log (R : ℂ)) := by
    have h : (R : ℂ) = starRingEnd ℂ (R : ℂ) := by simp
    conv_lhs => rw [h]
    exact log_conj_of_slitPlane (ofReal_mem_slitPlane_of_pos hR)
  dsimp [kw58MixedMinus, kw58MixedPlus]
  rw [hsub i, hsub j, hneg]
  conv_rhs => rw [hRlog]
  simp only [map_sub, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_conj]
  ring

private lemma differentiableAt_coord3 (k : Fin 3) (W : Fin 3 → ℂ) :
    DifferentiableAt ℂ (fun W' : Fin 3 → ℂ => W' k) W :=
  (ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) k).differentiableAt

theorem kw58FPrimePlus_differentiableOn {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (kw58FPrimePlus R) invariantCutDomain3 := by
  intro W hW
  have hterm : ∀ k : Fin 3,
      DifferentiableAt ℂ (fun W' : Fin 3 → ℂ =>
        Complex.log (-W' k) - Complex.log ((R : ℂ) - W' k)) W := fun k => by
    have h1 := (Complex.differentiableAt_log
      (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k))).comp W
      (differentiableAt_coord3 k W).neg
    have h2 := (Complex.differentiableAt_log
      (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR (hW k))).comp W
      ((differentiableAt_const (R : ℂ)).sub (differentiableAt_coord3 k W))
    exact h1.sub h2
  have hsum : DifferentiableAt ℂ (fun W' : Fin 3 → ℂ =>
      ∑ k : Fin 3, (Complex.log (-W' k) - Complex.log ((R : ℂ) - W' k))) W := by
    simpa only [Fin.sum_univ_three] using ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2)
  exact (hsum.sub (differentiableAt_const _)).differentiableWithinAt

theorem kw58FPrimeMinus_differentiableOn {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (kw58FPrimeMinus R) invariantCutDomain3 := by
  intro W hW
  have h_eq : kw58FPrimeMinus R =
      fun W' => kw58FPrimePlus R W' + (4 * Real.pi : ℂ) * Complex.I := by
    ext W'
    dsimp [kw58FPrimeMinus, kw58FPrimePlus]
    ring
  rw [h_eq]
  exact ((kw58FPrimePlus_differentiableOn hR W hW).add (differentiableWithinAt_const _))

theorem kw58MixedPlus_differentiableOn (i j k : Fin 3) {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (kw58MixedPlus i j k R) invariantCutDomain3 := by
  intro W hW
  have hi := (Complex.differentiableAt_log
    (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR (hW i))).comp W
    ((differentiableAt_const (R : ℂ)).sub (differentiableAt_coord3 i W))
  have hj := (Complex.differentiableAt_log
    (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR (hW j))).comp W
    ((differentiableAt_const (R : ℂ)).sub (differentiableAt_coord3 j W))
  have hk := (Complex.differentiableAt_log
    (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k))).comp W
    (differentiableAt_coord3 k W).neg
  exact ((((hi.add hj).sub hk).sub (differentiableAt_const _)).sub
    (differentiableAt_const _)).differentiableWithinAt

theorem kw58MixedMinus_differentiableOn (i j k : Fin 3) {R : ℝ} (hR : 0 < R) :
    DifferentiableOn ℂ (kw58MixedMinus i j k R) invariantCutDomain3 := by
  intro W hW
  have h_eq : kw58MixedMinus i j k R =
      fun W' => kw58MixedPlus i j k R W' + (4 * Real.pi : ℂ) * Complex.I := by
    ext W'
    dsimp [kw58MixedMinus, kw58MixedPlus]
    ring
  rw [h_eq]
  exact ((kw58MixedPlus_differentiableOn i j k hR W hW).add (differentiableWithinAt_const _))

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
    (Complex.differentiableAt_log
      (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR (hW k))).continuousAt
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
      (Complex.differentiableAt_log (ofReal_mem_slitPlane_of_pos hR)).continuousAt
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt
  exact (((continuousAt_log_sub_coord i hR hW).add
    (continuousAt_log_sub_coord j hR hW)).sub (continuousAt_log_neg_coord k R hW)).sub hRc

private lemma exp_kw58SumLog {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    Complex.exp (kw58SumLog R W) =
      ((-W 0) * (-W 1) * (-W 2)) / (((R : ℂ) - W 0) * ((R : ℂ) - W 1) * ((R : ℂ) - W 2)) := by
  have hn : ∀ k : Fin 3, -W k ≠ 0 :=
    fun k => neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay (hW k))
  have hs : ∀ k : Fin 3, (R : ℂ) - W k ≠ 0 :=
    fun k => sub_ne_zero_of_pos_of_notMem_nonnegRealRay hR (hW k)
  dsimp [kw58SumLog]
  rw [Fin.sum_univ_three, Complex.exp_add, Complex.exp_add,
    Complex.exp_sub, Complex.exp_sub, Complex.exp_sub,
    Complex.exp_log (hn 0), Complex.exp_log (hn 1), Complex.exp_log (hn 2),
    Complex.exp_log (hs 0), Complex.exp_log (hs 1), Complex.exp_log (hs 2)]
  field_simp [hs 0, hs 1, hs 2]

private lemma exp_kw58SumLog_eq_one_iff {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    Complex.exp (kw58SumLog R W) = 1 ↔ kw58Poly R W = 0 := by
  have hs : ∀ k : Fin 3, (R : ℂ) - W k ≠ 0 :=
    fun k => sub_ne_zero_of_pos_of_notMem_nonnegRealRay hR (hW k)
  have hden : ((R : ℂ) - W 0) * ((R : ℂ) - W 1) * ((R : ℂ) - W 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hs 0) (hs 1)) (hs 2)
  rw [exp_kw58SumLog hR hW, div_eq_one_iff_eq hden]
  have hid : ((R : ℂ) - W 0) * ((R : ℂ) - W 1) * ((R : ℂ) - W 2) - (-W 0) * (-W 1) * (-W 2) =
      (R : ℂ) * kw58Poly R W := by
    dsimp [kw58Poly]
    ring
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  constructor
  · intro heq
    have hmul : (R : ℂ) * kw58Poly R W = 0 := by rw [← hid, heq, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hRne
  · intro hpoly
    have hsub : ((R : ℂ) - W 0) * ((R : ℂ) - W 1) * ((R : ℂ) - W 2) -
        (-W 0) * (-W 1) * (-W 2) = 0 := by rw [hid, hpoly, mul_zero]
    exact (sub_eq_zero.mp hsub).symm

private lemma kw58SumLog_im (R : ℝ) (W : Fin 3 → ℂ) :
    (kw58SumLog R W).im = ∑ k : Fin 3, ((-W k).arg - ((R : ℂ) - W k).arg) := by
  dsimp [kw58SumLog]
  simp only [Fin.sum_univ_three, Complex.add_im, Complex.sub_im, Complex.log_im]

private lemma kw58FPrimePlus_eq_zero_iff {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    kw58FPrimePlus R W = 0 ↔ (∀ k : Fin 3, (W k).im < 0) ∧ kw58Poly R W = 0 := by
  constructor
  · intro h0
    have hsum : kw58SumLog R W = (2 * Real.pi : ℂ) * Complex.I := sub_eq_zero.mp h0
    have him : ∑ k : Fin 3, ((-W k).arg - ((R : ℂ) - W k).arg) = 2 * Real.pi := by
      have h := congrArg Complex.im hsum
      rw [kw58SumLog_im] at h
      simpa using h
    have hlt : ∀ k : Fin 3, (-W k).arg - ((R : ℂ) - W k).arg < Real.pi :=
      fun k => (deltaLogIm_mem_Ioo hR (hW k)).2
    have him_neg : ∀ k : Fin 3, (W k).im < 0 := fun k => by
      refine im_neg_of_deltaLogIm_pos hR (hW k) ?_
      rw [Fin.sum_univ_three] at him
      fin_cases k <;> dsimp <;> linarith [hlt 0, hlt 1, hlt 2]
    have hexp : Complex.exp (kw58SumLog R W) = 1 := by
      rw [hsum, Complex.exp_two_pi_mul_I]
    exact ⟨him_neg, (exp_kw58SumLog_eq_one_iff hR hW).mp hexp⟩
  · rintro ⟨him_neg, hpoly⟩
    have hexp : Complex.exp (kw58SumLog R W) = 1 :=
      (exp_kw58SumLog_eq_one_iff hR hW).mpr hpoly
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have him_eq : (kw58SumLog R W).im = (n : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hn
      simpa [mul_assoc] using h
    have hpos : ∀ k : Fin 3, 0 < (-W k).arg - ((R : ℂ) - W k).arg :=
      fun k => (deltaLogIm_pos_and_lt_pi hR (him_neg k)).1
    have hlt : ∀ k : Fin 3, (-W k).arg - ((R : ℂ) - W k).arg < Real.pi :=
      fun k => (deltaLogIm_pos_and_lt_pi hR (him_neg k)).2
    have hlo : 0 < (n : ℝ) * (2 * Real.pi) := by
      rw [← him_eq, kw58SumLog_im, Fin.sum_univ_three]
      linarith [hpos 0, hpos 1, hpos 2]
    have hhi : (n : ℝ) * (2 * Real.pi) < 3 * Real.pi := by
      rw [← him_eq, kw58SumLog_im, Fin.sum_univ_three]
      linarith [hlt 0, hlt 1, hlt 2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    have hn_lt : (n : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have hn_int_pos : (0 : ℤ) < n := by exact_mod_cast hn_pos
    have hn_int_lt : n < 2 := by exact_mod_cast hn_lt
    have hn1 : n = 1 := by omega
    rw [hn1, Int.cast_one, one_mul] at hn
    dsimp [kw58FPrimePlus]
    change kw58SumLog R W - (2 * Real.pi : ℂ) * Complex.I = 0
    rw [hn]
    ring

private lemma kw58FPrimeMinus_eq_zero_iff {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    kw58FPrimeMinus R W = 0 ↔ (∀ k : Fin 3, 0 < (W k).im) ∧ kw58Poly R W = 0 := by
  rw [kw58FPrimeMinus_eq_conj hR hW, map_eq_zero,
    kw58FPrimePlus_eq_zero_iff hR (conjInv3_mem_invariantCutDomain3 hW)]
  have hpoly : kw58Poly R (conjInv3 W) = starRingEnd ℂ (kw58Poly R W) := by
    dsimp [kw58Poly, conjInv3]
    simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal]
  rw [hpoly, map_eq_zero]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨fun k => ?_, hp⟩
    have hk := h k
    simpa [conjInv3] using hk
  · rintro ⟨h, hp⟩
    refine ⟨fun k => ?_, hp⟩
    have hk := h k
    simpa [conjInv3] using hk

private lemma exp_kw58MixedSumLog (i j k : Fin 3) {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    Complex.exp (kw58MixedSumLog i j k R W) =
      (((R : ℂ) - W i) * ((R : ℂ) - W j)) / ((-W k) * (R : ℂ)) := by
  have hsi := sub_ne_zero_of_pos_of_notMem_nonnegRealRay hR (hW i)
  have hsj := sub_ne_zero_of_pos_of_notMem_nonnegRealRay hR (hW j)
  have hnk : -W k ≠ 0 := neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay (hW k))
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  dsimp [kw58MixedSumLog]
  rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_add,
    Complex.exp_log hsi, Complex.exp_log hsj, Complex.exp_log hnk, Complex.exp_log hRne]
  field_simp [hnk, hRne]

private lemma exp_kw58MixedSumLog_eq_one_iff (i j k : Fin 3) {R : ℝ} (hR : 0 < R)
    {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    Complex.exp (kw58MixedSumLog i j k R W) = 1 ↔ kw58MixedPoly i j k R W = 0 := by
  have hnk : -W k ≠ 0 := neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay (hW k))
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hden : (-W k) * (R : ℂ) ≠ 0 := mul_ne_zero hnk hRne
  rw [exp_kw58MixedSumLog i j k hR hW, div_eq_one_iff_eq hden]
  have hid : ((R : ℂ) - W i) * ((R : ℂ) - W j) - (-W k) * (R : ℂ) =
      kw58MixedPoly i j k R W := by
    dsimp [kw58MixedPoly]
    ring
  rw [← sub_eq_zero, hid]

private lemma kw58MixedSumLog_im (i j k : Fin 3) {R : ℝ} (hR : 0 < R) (W : Fin 3 → ℂ) :
    (kw58MixedSumLog i j k R W).im =
      ((R : ℂ) - W i).arg + ((R : ℂ) - W j).arg - (-W k).arg := by
  dsimp [kw58MixedSumLog]
  simp only [Complex.log_im, Complex.arg_ofReal_of_nonneg hR.le, sub_zero]

private lemma kw58MixedPlus_eq_zero_iff (i j k : Fin 3) {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    kw58MixedPlus i j k R W = 0 ↔
      (W i).im < 0 ∧ (W j).im < 0 ∧ 0 < (W k).im ∧ kw58MixedPoly i j k R W = 0 := by
  constructor
  · intro h0
    have hsum : kw58MixedSumLog i j k R W = (2 * Real.pi : ℂ) * Complex.I := sub_eq_zero.mp h0
    have him : ((R : ℂ) - W i).arg + ((R : ℂ) - W j).arg - (-W k).arg = 2 * Real.pi := by
      have h := congrArg Complex.im hsum
      rw [kw58MixedSumLog_im i j k hR W] at h
      simpa using h
    have hi_lt : ((R : ℂ) - W i).arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _)
        (Complex.slitPlane_arg_ne_pi (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR (hW i)))
    have hj_lt : ((R : ℂ) - W j).arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _)
        (Complex.slitPlane_arg_ne_pi (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR (hW j)))
    have hk_gt : -Real.pi < (-W k).arg := Complex.neg_pi_lt_arg (-W k)
    have hi_pos : 0 < ((R : ℂ) - W i).arg := by linarith
    have hj_pos : 0 < ((R : ℂ) - W j).arg := by linarith
    have hk_neg : (-W k).arg < 0 := by linarith
    have hWi : (W i).im < 0 := by
      have h : 0 < ((R : ℂ) - W i).im := by
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hneg | hzero
        · linarith [Complex.arg_neg_iff.mpr hneg]
        · have hslit := sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR (hW i)
          have hre : 0 < ((R : ℂ) - W i).re :=
            (Complex.mem_slitPlane_iff.mp hslit).resolve_right (not_not.mpr hzero)
          linarith [arg_eq_zero_of_im_zero_of_re_pos hzero hre]
      simpa using h
    have hWj : (W j).im < 0 := by
      have h : 0 < ((R : ℂ) - W j).im := by
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hneg | hzero
        · linarith [Complex.arg_neg_iff.mpr hneg]
        · have hslit := sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR (hW j)
          have hre : 0 < ((R : ℂ) - W j).re :=
            (Complex.mem_slitPlane_iff.mp hslit).resolve_right (not_not.mpr hzero)
          linarith [arg_eq_zero_of_im_zero_of_re_pos hzero hre]
      simpa using h
    have hWk : 0 < (W k).im := by
      have h : (-W k).im < 0 := Complex.arg_neg_iff.mp hk_neg
      simpa using h
    have hexp : Complex.exp (kw58MixedSumLog i j k R W) = 1 := by
      rw [hsum, Complex.exp_two_pi_mul_I]
    exact ⟨hWi, hWj, hWk, (exp_kw58MixedSumLog_eq_one_iff i j k hR hW).mp hexp⟩
  · rintro ⟨hWi, hWj, hWk, hpoly⟩
    have hexp : Complex.exp (kw58MixedSumLog i j k R W) = 1 :=
      (exp_kw58MixedSumLog_eq_one_iff i j k hR hW).mpr hpoly
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have him_eq : (kw58MixedSumLog i j k R W).im = (n : ℝ) * (2 * Real.pi) := by
      have h := congrArg Complex.im hn
      simpa [mul_assoc] using h
    have hi := arg_pos_and_lt_pi_of_im_pos (z := (R : ℂ) - W i) (by simp [hWi])
    have hj := arg_pos_and_lt_pi_of_im_pos (z := (R : ℂ) - W j) (by simp [hWj])
    have hk := arg_neg_and_gt_neg_pi_of_im_neg (z := -W k) (by simp [hWk])
    have hlo : 0 < (n : ℝ) * (2 * Real.pi) := by
      rw [← him_eq, kw58MixedSumLog_im i j k hR W]
      linarith [hi.1, hj.1, hk.2]
    have hhi : (n : ℝ) * (2 * Real.pi) < 3 * Real.pi := by
      rw [← him_eq, kw58MixedSumLog_im i j k hR W]
      linarith [hi.2, hj.2, hk.1]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
    have hn_lt : (n : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have hn_int_pos : (0 : ℤ) < n := by exact_mod_cast hn_pos
    have hn_int_lt : n < 2 := by exact_mod_cast hn_lt
    have hn1 : n = 1 := by omega
    rw [hn1, Int.cast_one, one_mul] at hn
    dsimp [kw58MixedPlus]
    change kw58MixedSumLog i j k R W - (2 * Real.pi : ℂ) * Complex.I = 0
    rw [hn]
    ring

private lemma kw58MixedMinus_eq_zero_iff (i j k : Fin 3) {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) :
    kw58MixedMinus i j k R W = 0 ↔
      0 < (W i).im ∧ 0 < (W j).im ∧ (W k).im < 0 ∧ kw58MixedPoly i j k R W = 0 := by
  rw [kw58MixedMinus_eq_conj i j k hR hW, map_eq_zero,
    kw58MixedPlus_eq_zero_iff i j k hR (conjInv3_mem_invariantCutDomain3 hW)]
  have hpoly : kw58MixedPoly i j k R (conjInv3 W) = starRingEnd ℂ (kw58MixedPoly i j k R W) := by
    dsimp [kw58MixedPoly, conjInv3]
    simp only [map_add, map_sub, map_mul, Complex.conj_ofReal]
  rw [hpoly, map_eq_zero]
  simp [conjInv3]

private def lhpSlope (z : ℂ) : ℝ :=
  z.re / (-z.im)

private lemma mul_im_eq_lhpSlope {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0) :
    (a * b).im = -((-a.im) * (-b.im) * (lhpSlope a + lhpSlope b)) := by
  dsimp [lhpSlope]
  rw [Complex.mul_im]
  field_simp [ha.ne, hb.ne]
  ring

private lemma div_im_eq_lhpSlope {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0) :
    (a / b).im = (-a.im) * (-b.im) * (lhpSlope a - lhpSlope b) / Complex.normSq b := by
  dsimp [lhpSlope]
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
  field_simp [ha.ne, hb.ne]
  ring

private lemma lhp_mul_ne_one {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0) : a * b ≠ 1 := by
  intro h1
  have him0 : (a * b).im = 0 := by rw [h1, Complex.one_im]
  rw [mul_im_eq_lhpSlope ha hb] at him0
  have hprod_pos : 0 < (-a.im) * (-b.im) := mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)
  have hsum0 : lhpSlope a + lhpSlope b = 0 := by
    have hmul0 : (-a.im) * (-b.im) * (lhpSlope a + lhpSlope b) = 0 := neg_eq_zero.mp him0
    exact (mul_eq_zero.mp hmul0).resolve_left hprod_pos.ne'
  have hre1 : (a * b).re = 1 := by rw [h1, Complex.one_re]
  have ha_re : a.re = lhpSlope a * (-a.im) := by
    dsimp [lhpSlope]
    exact (div_mul_cancel₀ a.re (neg_pos.mpr ha).ne').symm
  have hb_re : b.re = lhpSlope b * (-b.im) := by
    dsimp [lhpSlope]
    exact (div_mul_cancel₀ b.re (neg_pos.mpr hb).ne').symm
  have hre_neg : (a * b).re < 0 := by
    rw [Complex.mul_re, ha_re, hb_re]
    have h1eq : lhpSlope a * (-a.im) * (lhpSlope b * (-b.im)) - a.im * b.im =
        -((-a.im) * (-b.im) * (lhpSlope a ^ 2 + 1)) := by
      have htb : lhpSlope b = -lhpSlope a := by linarith
      rw [htb]
      ring
    rw [h1eq]
    have hsq : 0 < lhpSlope a ^ 2 + 1 := by positivity
    linarith [mul_pos hprod_pos hsq]
  linarith

private lemma invariantTube11D3_scale {W : Fin 3 → ℂ} (hW : W ∈ invariantTube11D3)
    {s : ℝ} (hs : 0 < s) :
    (fun k => (s : ℂ) * W k) ∈ invariantTube11D3 := by
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  let c : ℝ := Real.sqrt s
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hs
  have hc_sq : (c : ℂ) * (c : ℂ) = (s : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hs.le
  refine ⟨(c : ℂ) * ζ₁, (c : ℂ) * ζ₂, (c : ℂ) * ξ₁, (c : ℂ) * ξ₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Complex.mul_im] using mul_pos hc_pos hζ₁
  · simpa [Complex.mul_im] using mul_pos hc_pos hζ₂
  · simpa [Complex.mul_im] using mul_pos hc_pos hξ₁
  · simpa [Complex.mul_im] using mul_pos hc_pos hξ₂
  · dsimp only
    rw [hW0]
    calc (s : ℂ) * (ζ₁ * ζ₂) = ((c : ℂ) * (c : ℂ)) * (ζ₁ * ζ₂) := by rw [hc_sq]
      _ = (c : ℂ) * ζ₁ * ((c : ℂ) * ζ₂) := by ring
  · dsimp only
    rw [hW1]
    calc (s : ℂ) * (ξ₁ * ξ₂) = ((c : ℂ) * (c : ℂ)) * (ξ₁ * ξ₂) := by rw [hc_sq]
      _ = (c : ℂ) * ξ₁ * ((c : ℂ) * ξ₂) := by ring
  · dsimp only
    rw [hW2]
    calc (s : ℂ) * ((ζ₁ + ξ₁) * (ζ₂ + ξ₂))
        = ((c : ℂ) * (c : ℂ)) * ((ζ₁ + ξ₁) * (ζ₂ + ξ₂)) := by rw [hc_sq]
      _ = ((c : ℂ) * ζ₁ + (c : ℂ) * ξ₁) * ((c : ℂ) * ζ₂ + (c : ℂ) * ξ₂) := by ring

private lemma invariantTube11D3_conj {W : Fin 3 → ℂ} (hW : W ∈ invariantTube11D3) :
    conjInv3 W ∈ invariantTube11D3 := by
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  refine ⟨-starRingEnd ℂ ζ₁, -starRingEnd ℂ ζ₂, -starRingEnd ℂ ξ₁, -starRingEnd ℂ ξ₂,
    by simpa using hζ₁, by simpa using hζ₂, by simpa using hξ₁, by simpa using hξ₂,
    ?_, ?_, ?_⟩
  · dsimp [conjInv3]
    rw [hW0, map_mul]
    ring
  · dsimp [conjInv3]
    rw [hW1, map_mul]
    ring
  · dsimp [conjInv3]
    rw [hW2, map_mul, map_add, map_add]
    ring

private lemma kw58FPrimePlus_core_ne_zero {ζ₁ ζ₂ ξ₁ ξ₂ : ℂ}
    (hζ₁ : ζ₁.im < 0) (hζ₂ : ζ₂.im < 0) (hξ₁ : ξ₁.im < 0) (hξ₂ : ξ₂.im < 0)
    (h0 : (ζ₁ * ζ₂).im < 0) (h1 : (ξ₁ * ξ₂).im < 0) :
    ζ₁ * ζ₂ + ξ₁ * ξ₂ + ζ₁ * ξ₂ - 1 ≠ 0 := by
  intro heq
  have hsum : ζ₁ * ζ₂ + ξ₁ * ξ₂ + ζ₁ * ξ₂ = 1 := sub_eq_zero.mp heq
  have hcross_pos : 0 < (ζ₁ * ξ₂).im := by
    have him := congrArg Complex.im hsum
    simp only [Complex.add_im, Complex.one_im] at him
    linarith
  have hprod0_pos : 0 < (-ζ₁.im) * (-ζ₂.im) := mul_pos (neg_pos.mpr hζ₁) (neg_pos.mpr hζ₂)
  have hprod1_pos : 0 < (-ξ₁.im) * (-ξ₂.im) := mul_pos (neg_pos.mpr hξ₁) (neg_pos.mpr hξ₂)
  have hprodc_pos : 0 < (-ζ₁.im) * (-ξ₂.im) := mul_pos (neg_pos.mpr hζ₁) (neg_pos.mpr hξ₂)
  have ht0 : 0 < lhpSlope ζ₁ + lhpSlope ζ₂ := by
    rw [mul_im_eq_lhpSlope hζ₁ hζ₂] at h0
    nlinarith
  have ht1 : 0 < lhpSlope ξ₁ + lhpSlope ξ₂ := by
    rw [mul_im_eq_lhpSlope hξ₁ hξ₂] at h1
    nlinarith
  have htc : lhpSlope ζ₁ + lhpSlope ξ₂ < 0 := by
    rw [mul_im_eq_lhpSlope hζ₁ hξ₂] at hcross_pos
    nlinarith
  have hζ₁_ne : ζ₁ ≠ 0 := by intro h; rw [h, Complex.zero_im] at hζ₁; exact lt_irrefl 0 hζ₁
  have hξ₂_ne : ξ₂ ≠ 0 := by intro h; rw [h, Complex.zero_im] at hξ₂; exact lt_irrefl 0 hξ₂
  have hdiv : ζ₂ / ξ₂ + ξ₁ / ζ₁ + 1 = (ζ₁ * ξ₂)⁻¹ := by
    have hmul_ne : ζ₁ * ξ₂ ≠ 0 := mul_ne_zero hζ₁_ne hξ₂_ne
    apply mul_left_cancel₀ hmul_ne
    rw [mul_inv_cancel₀ hmul_ne]
    calc ζ₁ * ξ₂ * (ζ₂ / ξ₂ + ξ₁ / ζ₁ + 1)
        = ζ₁ * ζ₂ * (ξ₂ / ξ₂) + ξ₁ * ξ₂ * (ζ₁ / ζ₁) + ζ₁ * ξ₂ := by ring
      _ = ζ₁ * ζ₂ + ξ₁ * ξ₂ + ζ₁ * ξ₂ := by
          rw [div_self hξ₂_ne, div_self hζ₁_ne, mul_one, mul_one]
      _ = 1 := hsum
  have hlhs_pos : 0 < (ζ₂ / ξ₂ + ξ₁ / ζ₁ + 1).im := by
    rw [Complex.add_im, Complex.add_im, Complex.one_im, add_zero,
      div_im_eq_lhpSlope hζ₂ hξ₂, div_im_eq_lhpSlope hξ₁ hζ₁]
    have h1p : 0 < (-ζ₂.im) * (-ξ₂.im) * (lhpSlope ζ₂ - lhpSlope ξ₂) / Complex.normSq ξ₂ :=
      div_pos (mul_pos (mul_pos (neg_pos.mpr hζ₂) (neg_pos.mpr hξ₂)) (by linarith))
        (Complex.normSq_pos.mpr hξ₂_ne)
    have h2p : 0 < (-ξ₁.im) * (-ζ₁.im) * (lhpSlope ξ₁ - lhpSlope ζ₁) / Complex.normSq ζ₁ :=
      div_pos (mul_pos (mul_pos (neg_pos.mpr hξ₁) (neg_pos.mpr hζ₁)) (by linarith))
        (Complex.normSq_pos.mpr hζ₁_ne)
    linarith
  have hrhs_neg : ((ζ₁ * ξ₂)⁻¹).im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hcross_pos)
      (Complex.normSq_pos.mpr (mul_ne_zero hζ₁_ne hξ₂_ne))
  rw [hdiv] at hlhs_pos
  linarith

private lemma invariantTube11D3_subset_invariantPermutedTube3 :
    invariantTube11D3 ⊆ invariantPermutedTube3 := by
  intro W hW
  rw [invariantPermutedTube3_eq_union_perm]
  refine Set.mem_iUnion.mpr ⟨1, ?_⟩
  rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3]
  have h1 : permInv3 (1 : Equiv.Perm (Fin 3)) W = W := by ext k; fin_cases k <;> rfl
  rwa [h1]

private lemma invariantTube11D3_subset_invariantCutDomain3 :
    invariantTube11D3 ⊆ invariantCutDomain3 :=
  invariantTube11D3_subset_invariantPermutedTube3.trans
    invariantPermutedTube3_subset_invariantCutDomain3

private lemma kw58FPrimePlus_one_ne_zero_of_mem_invariantTube11D3 {W : Fin 3 → ℂ}
    (hW : W ∈ invariantTube11D3) : kw58FPrimePlus 1 W ≠ 0 := by
  have hW_cut : W ∈ invariantCutDomain3 := invariantTube11D3_subset_invariantCutDomain3 hW
  intro h0
  obtain ⟨him, hpoly⟩ := (kw58FPrimePlus_eq_zero_iff zero_lt_one hW_cut).mp h0
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  have hfac : kw58Poly 1 W =
      (ζ₁ * ζ₂ + ξ₁ * ξ₂ + ζ₁ * ξ₂ - 1) * (ζ₁ * ζ₂ + ξ₁ * ξ₂ + ζ₂ * ξ₁ - 1) := by
    dsimp [kw58Poly]
    rw [hW0, hW1, hW2]
    norm_num
    ring
  rw [hfac] at hpoly
  have h0im : (ζ₁ * ζ₂).im < 0 := by rw [← hW0]; exact him 0
  have h1im : (ξ₁ * ξ₂).im < 0 := by rw [← hW1]; exact him 1
  rcases mul_eq_zero.mp hpoly with hf1 | hf2
  · exact kw58FPrimePlus_core_ne_zero (by linarith) (by linarith) (by linarith) (by linarith)
      h0im h1im hf1
  · have hf2' : ζ₂ * ζ₁ + ξ₂ * ξ₁ + ζ₂ * ξ₁ - 1 = 0 := by linear_combination hf2
    exact kw58FPrimePlus_core_ne_zero (by linarith) (by linarith) (by linarith) (by linarith)
      (by rwa [mul_comm]) (by rwa [mul_comm]) hf2'

private lemma kw58MixedPlus_012_one_ne_zero_of_mem_invariantTube11D3 {W : Fin 3 → ℂ}
    (hW : W ∈ invariantTube11D3) : kw58MixedPlus 0 1 2 1 W ≠ 0 := by
  have hW_cut : W ∈ invariantCutDomain3 := invariantTube11D3_subset_invariantCutDomain3 hW
  intro h0
  obtain ⟨hWi, hWj, hWk, hpoly⟩ := (kw58MixedPlus_eq_zero_iff 0 1 2 zero_lt_one hW_cut).mp h0
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  have hζ₁' : ζ₁.im < 0 := by linarith
  have hζ₂' : ζ₂.im < 0 := by linarith
  have hξ₁' : ξ₁.im < 0 := by linarith
  have hξ₂' : ξ₂.im < 0 := by linarith
  have hfac : kw58MixedPoly 0 1 2 1 W = (1 + ζ₁ * ξ₂) * (1 + ζ₂ * ξ₁) := by
    dsimp [kw58MixedPoly]
    rw [hW0, hW1, hW2]
    norm_num
    ring
  rw [hfac] at hpoly
  have h0im : (ζ₁ * ζ₂).im < 0 := by rw [← hW0]; exact hWi
  have h1im : (ξ₁ * ξ₂).im < 0 := by rw [← hW1]; exact hWj
  have ht0 : 0 < lhpSlope ζ₁ + lhpSlope ζ₂ := by
    rw [mul_im_eq_lhpSlope hζ₁' hζ₂'] at h0im
    nlinarith [mul_pos (neg_pos.mpr hζ₁') (neg_pos.mpr hζ₂')]
  have ht1 : 0 < lhpSlope ξ₁ + lhpSlope ξ₂ := by
    rw [mul_im_eq_lhpSlope hξ₁' hξ₂'] at h1im
    nlinarith [mul_pos (neg_pos.mpr hξ₁') (neg_pos.mpr hξ₂')]
  have hW2_im : (W 2).im = (ζ₁ * ζ₂).im + (ξ₁ * ξ₂).im + (ζ₁ * ξ₂).im + (ζ₂ * ξ₁).im := by
    rw [hW2]
    have heq : (ζ₁ + ξ₁) * (ζ₂ + ξ₂) = ζ₁ * ζ₂ + ξ₁ * ξ₂ + ζ₁ * ξ₂ + ζ₂ * ξ₁ := by ring
    rw [heq]
    simp only [Complex.add_im]
  rcases mul_eq_zero.mp hpoly with hf1 | hf2
  · have hmul : ζ₁ * ξ₂ = -1 := by linear_combination hf1
    have hcim : (ζ₁ * ξ₂).im = 0 := by rw [hmul]; simp
    have htc : lhpSlope ζ₁ + lhpSlope ξ₂ = 0 := by
      rw [mul_im_eq_lhpSlope hζ₁' hξ₂'] at hcim
      have hp : 0 < (-ζ₁.im) * (-ξ₂.im) := mul_pos (neg_pos.mpr hζ₁') (neg_pos.mpr hξ₂')
      exact (mul_eq_zero.mp (neg_eq_zero.mp hcim)).resolve_left hp.ne'
    have hother : (ζ₂ * ξ₁).im < 0 := by
      rw [mul_im_eq_lhpSlope hζ₂' hξ₁']
      have hp : 0 < (-ζ₂.im) * (-ξ₁.im) := mul_pos (neg_pos.mpr hζ₂') (neg_pos.mpr hξ₁')
      nlinarith
    linarith
  · have hmul : ζ₂ * ξ₁ = -1 := by linear_combination hf2
    have hcim : (ζ₂ * ξ₁).im = 0 := by rw [hmul]; simp
    have htc : lhpSlope ζ₂ + lhpSlope ξ₁ = 0 := by
      rw [mul_im_eq_lhpSlope hζ₂' hξ₁'] at hcim
      have hp : 0 < (-ζ₂.im) * (-ξ₁.im) := mul_pos (neg_pos.mpr hζ₂') (neg_pos.mpr hξ₁')
      exact (mul_eq_zero.mp (neg_eq_zero.mp hcim)).resolve_left hp.ne'
    have hother : (ζ₁ * ξ₂).im < 0 := by
      rw [mul_im_eq_lhpSlope hζ₁' hξ₂']
      have hp : 0 < (-ζ₁.im) * (-ξ₂.im) := mul_pos (neg_pos.mpr hζ₁') (neg_pos.mpr hξ₂')
      nlinarith
    linarith

private lemma kw58MixedPlus_120_one_ne_zero_of_mem_invariantTube11D3 {W : Fin 3 → ℂ}
    (hW : W ∈ invariantTube11D3) : kw58MixedPlus 1 2 0 1 W ≠ 0 := by
  have hW_cut : W ∈ invariantCutDomain3 := invariantTube11D3_subset_invariantCutDomain3 hW
  intro h0
  obtain ⟨_, _, _, hpoly⟩ := (kw58MixedPlus_eq_zero_iff 1 2 0 zero_lt_one hW_cut).mp h0
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  have hfac : kw58MixedPoly 1 2 0 1 W =
      (ξ₁ * (ζ₂ + ξ₂) - 1) * (ξ₂ * (ζ₁ + ξ₁) - 1) := by
    dsimp [kw58MixedPoly]
    rw [hW0, hW1, hW2]
    norm_num
    ring
  rw [hfac] at hpoly
  rcases mul_eq_zero.mp hpoly with hf1 | hf2
  · exact lhp_mul_ne_one (by linarith) (by simp only [Complex.add_im]; linarith)
      (sub_eq_zero.mp hf1)
  · exact lhp_mul_ne_one (by linarith) (by simp only [Complex.add_im]; linarith)
      (sub_eq_zero.mp hf2)

private lemma kw58MixedPlus_201_one_ne_zero_of_mem_invariantTube11D3 {W : Fin 3 → ℂ}
    (hW : W ∈ invariantTube11D3) : kw58MixedPlus 2 0 1 1 W ≠ 0 := by
  have hW_cut : W ∈ invariantCutDomain3 := invariantTube11D3_subset_invariantCutDomain3 hW
  intro h0
  obtain ⟨_, _, _, hpoly⟩ := (kw58MixedPlus_eq_zero_iff 2 0 1 zero_lt_one hW_cut).mp h0
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  have hfac : kw58MixedPoly 2 0 1 1 W =
      (ζ₁ * (ζ₂ + ξ₂) - 1) * (ζ₂ * (ζ₁ + ξ₁) - 1) := by
    dsimp [kw58MixedPoly]
    rw [hW0, hW1, hW2]
    norm_num
    ring
  rw [hfac] at hpoly
  rcases mul_eq_zero.mp hpoly with hf1 | hf2
  · exact lhp_mul_ne_one (by linarith) (by simp only [Complex.add_im]; linarith)
      (sub_eq_zero.mp hf1)
  · exact lhp_mul_ne_one (by linarith) (by simp only [Complex.add_im]; linarith)
      (sub_eq_zero.mp hf2)

private def permCoord3 (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) :=
  (Equiv.addRight (2 : Fin 3)).trans (π.trans (Equiv.addRight (1 : Fin 3)))

private lemma permInv3_apply_eq (π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) (k : Fin 3) :
    permInv3 π W k = W (permCoord3 π k) := rfl

private lemma kw58FPrimePlus_perm (π : Equiv.Perm (Fin 3)) (R : ℝ) (W : Fin 3 → ℂ) :
    kw58FPrimePlus R (permInv3 π W) = kw58FPrimePlus R W := by
  dsimp [kw58FPrimePlus]
  congr 1
  simp only [permInv3_apply_eq]
  exact Equiv.sum_comp (permCoord3 π) (fun k => Complex.log (-W k) - Complex.log ((R : ℂ) - W k))

private lemma kw58MixedPlus_swap (i j k : Fin 3) (R : ℝ) (W : Fin 3 → ℂ) :
    kw58MixedPlus j i k R W = kw58MixedPlus i j k R W := by
  dsimp [kw58MixedPlus]
  ring

private lemma kw58MixedPlus_distinct_eq_triple {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hki : k ≠ i) (R : ℝ) (W : Fin 3 → ℂ) :
    kw58MixedPlus i j k R W = kw58MixedPlus 0 1 2 R W ∨
    kw58MixedPlus i j k R W = kw58MixedPlus 1 2 0 R W ∨
    kw58MixedPlus i j k R W = kw58MixedPlus 2 0 1 R W := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij hjk hki
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (kw58MixedPlus_swap 2 0 1 R W))
  · exact Or.inl (kw58MixedPlus_swap 0 1 2 R W)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (kw58MixedPlus_swap 1 2 0 R W))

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

private lemma kw58FPrimePlus_scale_eq_zero_iff {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    kw58FPrimePlus (s * R) (fun k => (s : ℂ) * W k) = 0 ↔ kw58FPrimePlus R W = 0 := by
  rw [kw58FPrimePlus_eq_zero_iff (mul_pos hs hR) (scale_mem_invariantCutDomain3 hs hW),
    kw58FPrimePlus_eq_zero_iff hR hW]
  have hpoly : kw58Poly (s * R) (fun k => (s : ℂ) * W k) = (s : ℂ) ^ 2 * kw58Poly R W := by
    dsimp [kw58Poly]
    push_cast
    ring
  have hs2 : (s : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs.ne')
  rw [hpoly, mul_eq_zero, or_iff_right hs2]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨fun k => ?_, hp⟩
    have hk := h k
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hk
    nlinarith
  · rintro ⟨h, hp⟩
    refine ⟨fun k => ?_, hp⟩
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_neg_of_pos_of_neg hs (h k)

private lemma kw58MixedPlus_scale_eq_zero_iff (i j k : Fin 3) {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3) :
    kw58MixedPlus i j k (s * R) (fun l => (s : ℂ) * W l) = 0 ↔
      kw58MixedPlus i j k R W = 0 := by
  rw [kw58MixedPlus_eq_zero_iff i j k (mul_pos hs hR) (scale_mem_invariantCutDomain3 hs hW),
    kw58MixedPlus_eq_zero_iff i j k hR hW]
  have hpoly : kw58MixedPoly i j k (s * R) (fun l => (s : ℂ) * W l) =
      (s : ℂ) ^ 2 * kw58MixedPoly i j k R W := by
    dsimp [kw58MixedPoly]
    push_cast
    ring
  have hs2 : (s : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs.ne')
  rw [hpoly, mul_eq_zero, or_iff_right hs2]
  have him_neg : ∀ l : Fin 3, ((s : ℂ) * W l).im < 0 ↔ (W l).im < 0 := fun l => by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hs h⟩
  have him_pos : ∀ l : Fin 3, 0 < ((s : ℂ) * W l).im ↔ 0 < (W l).im := fun l => by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact ⟨fun h => by nlinarith, fun h => mul_pos hs h⟩
  rw [him_neg i, him_neg j, him_pos k]

theorem kw58FPrimePlus_ne_zero_of_mem_invariantPermutedTube3 {R : ℝ} (hR : 0 < R)
    {W : Fin 3 → ℂ} (hW : W ∈ invariantPermutedTube3) : kw58FPrimePlus R W ≠ 0 := by
  have hW_cut := invariantPermutedTube3_subset_invariantCutDomain3 hW
  rw [invariantPermutedTube3_eq_union_perm] at hW
  rcases Set.mem_iUnion.mp hW with ⟨π, hWπ⟩
  rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3] at hWπ
  rw [← kw58FPrimePlus_perm π R W]
  intro h0
  have hWπ_cut : permInv3 π W ∈ invariantCutDomain3 := fun k => hW_cut (permCoord3 π k)
  have h1 : kw58FPrimePlus 1 (fun k => ((R⁻¹ : ℝ) : ℂ) * permInv3 π W k) = 0 := by
    have hmul : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
    rw [← hmul]
    exact (kw58FPrimePlus_scale_eq_zero_iff (inv_pos.mpr hR) hR hWπ_cut).mpr h0
  exact kw58FPrimePlus_one_ne_zero_of_mem_invariantTube11D3
    (invariantTube11D3_scale hWπ (inv_pos.mpr hR)) h1

theorem kw58FPrimeMinus_ne_zero_of_mem_invariantPermutedTube3 {R : ℝ} (hR : 0 < R)
    {W : Fin 3 → ℂ} (hW : W ∈ invariantPermutedTube3) : kw58FPrimeMinus R W ≠ 0 := by
  have hW_cut := invariantPermutedTube3_subset_invariantCutDomain3 hW
  rw [kw58FPrimeMinus_eq_conj hR hW_cut, ne_eq, map_eq_zero]
  have hconj : conjInv3 W ∈ invariantPermutedTube3 := by
    rw [invariantPermutedTube3_eq_union_perm] at hW ⊢
    rcases Set.mem_iUnion.mp hW with ⟨π, hWπ⟩
    refine Set.mem_iUnion.mpr ⟨π, ?_⟩
    rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3] at hWπ ⊢
    exact invariantTube11D3_conj hWπ
  exact kw58FPrimePlus_ne_zero_of_mem_invariantPermutedTube3 hR hconj

theorem kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3 {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) {R : ℝ} (hR : 0 < R)
    {W : Fin 3 → ℂ} (hW : W ∈ invariantPermutedTube3) : kw58MixedPlus i j k R W ≠ 0 := by
  have hW_cut := invariantPermutedTube3_subset_invariantCutDomain3 hW
  rw [invariantPermutedTube3_eq_union_perm] at hW
  rcases Set.mem_iUnion.mp hW with ⟨π, hWπ⟩
  rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3] at hWπ
  let σ := permCoord3 π
  let i' := σ.symm i
  let j' := σ.symm j
  let k' := σ.symm k
  have h_eq : kw58MixedPlus i j k R W = kw58MixedPlus i' j' k' R (permInv3 π W) := by
    dsimp [kw58MixedPlus, i', j', k', permInv3_apply_eq]
    rw [σ.apply_symm_apply, σ.apply_symm_apply, σ.apply_symm_apply]
  rw [h_eq]
  intro h0
  have hWπ_cut : permInv3 π W ∈ invariantCutDomain3 := fun l => hW_cut (σ l)
  have h1 : kw58MixedPlus i' j' k' 1 (fun l => ((R⁻¹ : ℝ) : ℂ) * permInv3 π W l) = 0 := by
    have hmul : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
    rw [← hmul]
    exact (kw58MixedPlus_scale_eq_zero_iff i' j' k' (inv_pos.mpr hR) hR hWπ_cut).mpr h0
  have hW' := invariantTube11D3_scale hWπ (inv_pos.mpr hR)
  rcases kw58MixedPlus_distinct_eq_triple (σ.symm.injective.ne hij) (σ.symm.injective.ne hjk)
      (σ.symm.injective.ne hki) 1 (fun l => ((R⁻¹ : ℝ) : ℂ) * permInv3 π W l) with h | h | h
  · rw [h] at h1
    exact kw58MixedPlus_012_one_ne_zero_of_mem_invariantTube11D3 hW' h1
  · rw [h] at h1
    exact kw58MixedPlus_120_one_ne_zero_of_mem_invariantTube11D3 hW' h1
  · rw [h] at h1
    exact kw58MixedPlus_201_one_ne_zero_of_mem_invariantTube11D3 hW' h1

theorem kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3 {i j k : Fin 3}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) {R : ℝ} (hR : 0 < R)
    {W : Fin 3 → ℂ} (hW : W ∈ invariantPermutedTube3) : kw58MixedMinus i j k R W ≠ 0 := by
  have hW_cut := invariantPermutedTube3_subset_invariantCutDomain3 hW
  rw [kw58MixedMinus_eq_conj i j k hR hW_cut, ne_eq, map_eq_zero]
  have hconj : conjInv3 W ∈ invariantPermutedTube3 := by
    rw [invariantPermutedTube3_eq_union_perm] at hW ⊢
    rcases Set.mem_iUnion.mp hW with ⟨π, hWπ⟩
    refine Set.mem_iUnion.mpr ⟨π, ?_⟩
    rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3] at hWπ ⊢
    exact invariantTube11D3_conj hWπ
  exact kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3 hij hjk hki hR hconj

private lemma invariantPermutedTube3_subset_kw58SafeOpenSet3 :
    invariantPermutedTube3 ⊆ kw58SafeOpenSet3 := by
  intro W hW
  refine ⟨invariantPermutedTube3_subset_invariantCutDomain3 hW, fun R hR => ?_⟩
  refine ⟨kw58FPrimePlus_ne_zero_of_mem_invariantPermutedTube3 hR hW,
    kw58FPrimeMinus_ne_zero_of_mem_invariantPermutedTube3 hR hW,
    kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3 (by decide) (by decide) (by decide) hR hW,
    kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3 (by decide) (by decide) (by decide) hR hW,
    kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3 (by decide) (by decide) (by decide) hR hW,
    kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3 (by decide) (by decide) (by decide) hR hW,
    kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3 (by decide) (by decide) (by decide) hR hW,
    kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3 (by decide) (by decide) (by decide) hR hW⟩

private lemma basePointInv3_mem_invariantPermutedTube3 :
    basePointInv3 ∈ invariantPermutedTube3 :=
  invariantTube11D3_subset_invariantPermutedTube3 basePointInv3_mem_invariantTube11D3

private lemma basePointInv3_mem_kw58SafeOpenSet3 :
    basePointInv3 ∈ kw58SafeOpenSet3 :=
  invariantPermutedTube3_subset_kw58SafeOpenSet3 basePointInv3_mem_invariantPermutedTube3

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
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    gcongr
  exact (Metric.mem_ball.mp (hu_ball n)).trans (hle.trans_lt hN)

private lemma continuous_kw58Poly :
    Continuous (fun p : ℝ × (Fin 3 → ℂ) => kw58Poly p.1 p.2) := by
  have hc : ∀ k : Fin 3, Continuous (fun p : ℝ × (Fin 3 → ℂ) => p.2 k) :=
    fun k => (continuous_apply k).comp continuous_snd
  have hR : Continuous (fun p : ℝ × (Fin 3 → ℂ) => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  dsimp [kw58Poly]
  exact (((((hc 0).mul (hc 1)).add ((hc 1).mul (hc 2))).add ((hc 2).mul (hc 0))).sub
    (hR.mul (((hc 0).add (hc 1)).add (hc 2)))).add (hR.pow 2)

private lemma continuous_kw58MixedPoly (i j k : Fin 3) :
    Continuous (fun p : ℝ × (Fin 3 → ℂ) => kw58MixedPoly i j k p.1 p.2) := by
  have hc : ∀ l : Fin 3, Continuous (fun p : ℝ × (Fin 3 → ℂ) => p.2 l) :=
    fun l => (continuous_apply l).comp continuous_snd
  have hR : Continuous (fun p : ℝ × (Fin 3 → ℂ) => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  dsimp [kw58MixedPoly]
  exact (((hc i).sub hR).mul ((hc j).sub hR)).add (hR.mul (hc k))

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

private lemma le_four_mul_of_sq_le {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (h : r ^ 2 ≤ r * (3 * M) + 3 * M ^ 2) : r ≤ 4 * M := by
  nlinarith

private lemma mul_norm_le_sq {a b : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖a‖ * ‖b‖ ≤ M ^ 2 := by
  rw [sq]
  exact mul_le_mul ha hb (norm_nonneg b) ((norm_nonneg a).trans ha)

private lemma isOpen_kw58FPrimePlus_safe :
    IsOpen { W ∈ invariantCutDomain3 | ∀ R : ℝ, 0 < R → kw58FPrimePlus R W ≠ 0 } := by
  refine isOpen_of_not_exists_tendsto_notMem fun W₀ hW₀ u hu_not hu_lim => ?_
  have hev_cut : ∀ᶠ n in atTop, u n ∈ invariantCutDomain3 :=
    hu_lim.eventually (isOpen_invariantCutDomain3.mem_nhds hW₀.1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_cut
  let v : ℕ → Fin 3 → ℂ := fun n => u (n + N₀)
  have hv_lim : Tendsto v atTop (𝓝 W₀) := hu_lim.comp (tendsto_add_atTop_nat N₀)
  have hv_cut : ∀ n, v n ∈ invariantCutDomain3 := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hv_zero : ∀ n, ∃ R : ℝ, 0 < R ∧ kw58FPrimePlus R (v n) = 0 := fun n => by
    have hnot : v n ∉ { W ∈ invariantCutDomain3 | ∀ R : ℝ, 0 < R → kw58FPrimePlus R W ≠ 0 } :=
      hu_not (n + N₀)
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hv_cut n, hnone⟩
  choose R hR_pos hR_zero using hv_zero
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_tendsto hv_lim
  have hM_nn : 0 ≤ M := by linarith
  have hR_bdd : ∀ n, R n ∈ Set.Icc (0 : ℝ) (4 * M) := fun n => by
    refine ⟨(hR_pos n).le, ?_⟩
    have hpoly := ((kw58FPrimePlus_eq_zero_iff (hR_pos n) (hv_cut n)).mp (hR_zero n)).2
    have hsq : ((R n : ℂ) ^ 2) = (R n : ℂ) * (v n 0 + v n 1 + v n 2) -
        (v n 0 * v n 1 + v n 1 * v n 2 + v n 2 * v n 0) := by
      dsimp [kw58Poly] at hpoly
      linear_combination hpoly
    have h1 : ‖v n 0 + v n 1 + v n 2‖ ≤ 3 * M := by
      have ha := norm_add_le (v n 0 + v n 1) (v n 2)
      have hb := norm_add_le (v n 0) (v n 1)
      linarith [hM n 0, hM n 1, hM n 2]
    have h2 : ‖v n 0 * v n 1 + v n 1 * v n 2 + v n 2 * v n 0‖ ≤ 3 * M ^ 2 := by
      have ha := norm_add_le (v n 0 * v n 1 + v n 1 * v n 2) (v n 2 * v n 0)
      have hb := norm_add_le (v n 0 * v n 1) (v n 1 * v n 2)
      rw [norm_mul] at ha
      rw [norm_mul, norm_mul] at hb
      have h01 := mul_norm_le_sq (hM n 0) (hM n 1)
      have h12 := mul_norm_le_sq (hM n 1) (hM n 2)
      have h20 := mul_norm_le_sq (hM n 2) (hM n 0)
      linarith
    have hL : ‖(R n : ℂ) ^ 2‖ = R n ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hR_pos n).le]
    have hsub := norm_sub_le ((R n : ℂ) * (v n 0 + v n 1 + v n 2))
      (v n 0 * v n 1 + v n 1 * v n 2 + v n 2 * v n 0)
    rw [← hsq, hL, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR_pos n).le] at hsub
    have hmul1 : R n * ‖v n 0 + v n 1 + v n 2‖ ≤ R n * (3 * M) :=
      mul_le_mul_of_nonneg_left h1 (hR_pos n).le
    exact le_four_mul_of_sq_le (hR_pos n) hM_nn (by linarith)
  obtain ⟨R₀, hR₀_mem, φ, hφ_mono, hR_lim⟩ := isCompact_Icc.tendsto_subseq hR_bdd
  have hvφ_lim : Tendsto (v ∘ φ) atTop (𝓝 W₀) := hv_lim.comp hφ_mono.tendsto_atTop
  have hpair_lim : Tendsto (fun n => (R (φ n), v (φ n))) atTop (𝓝 (R₀, W₀)) :=
    hR_lim.prodMk_nhds hvφ_lim
  rcases eq_or_lt_of_le hR₀_mem.1 with hR₀_zero | hR₀_pos
  · have hpoly_lim : Tendsto (fun n => kw58Poly (R (φ n)) (v (φ n))) atTop
        (𝓝 (kw58Poly R₀ W₀)) := by
      have h1 := (continuous_kw58Poly.tendsto (R₀, W₀)).comp hpair_lim
      exact h1
    have hpoly_eq0 : (fun n => kw58Poly (R (φ n)) (v (φ n))) = fun _ => 0 := funext fun n =>
      ((kw58FPrimePlus_eq_zero_iff (hR_pos (φ n)) (hv_cut (φ n))).mp (hR_zero (φ n))).2
    have hpoly0 : kw58Poly 0 W₀ = 0 := by
      rw [hR₀_zero]
      rw [hpoly_eq0] at hpoly_lim
      exact tendsto_nhds_unique hpoly_lim tendsto_const_nhds
    have hW₀_im : ∀ k : Fin 3, (W₀ k).im ≤ 0 := fun k => by
      have him_lim : Tendsto (fun n => (v (φ n) k).im) atTop (𝓝 (W₀ k).im) := by
        have h1 := ((Complex.continuous_im.comp (continuous_apply k)).tendsto W₀).comp hvφ_lim
        exact h1
      refine le_of_tendsto him_lim (Filter.Eventually.of_forall fun n => ?_)
      exact (((kw58FPrimePlus_eq_zero_iff (hR_pos (φ n)) (hv_cut (φ n))).mp
        (hR_zero (φ n))).1 k).le
    have hne : ∀ k : Fin 3, W₀ k ≠ 0 := fun k => ne_zero_of_notMem_nonnegRealRay (hW₀.1 k)
    have hsum_inv : (W₀ 0)⁻¹ + (W₀ 1)⁻¹ + (W₀ 2)⁻¹ = 0 := by
      have hprod_ne : W₀ 0 * W₀ 1 * W₀ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hne 0) (hne 1)) (hne 2)
      apply mul_left_cancel₀ hprod_ne
      rw [mul_zero]
      have hmul : W₀ 0 * W₀ 1 * W₀ 2 * ((W₀ 0)⁻¹ + (W₀ 1)⁻¹ + (W₀ 2)⁻¹) =
          W₀ 0 * W₀ 1 + W₀ 1 * W₀ 2 + W₀ 2 * W₀ 0 := by
        field_simp [hne 0, hne 1, hne 2]
        ring
      rw [hmul]
      simpa [kw58Poly] using hpoly0
    have hinv_im_nn : ∀ k : Fin 3, 0 ≤ ((W₀ k)⁻¹).im := fun k => by
      rw [Complex.inv_im]
      exact div_nonneg (neg_nonneg.mpr (hW₀_im k)) (Complex.normSq_nonneg _)
    have him_sum0 : ((W₀ 0)⁻¹).im + ((W₀ 1)⁻¹).im + ((W₀ 2)⁻¹).im = 0 := by
      simpa [Complex.add_im] using congrArg Complex.im hsum_inv
    have hW₀_im0 : ∀ k : Fin 3, (W₀ k).im = 0 := fun k => by
      have hk0 : ((W₀ k)⁻¹).im = 0 := by
        fin_cases k <;> dsimp <;> linarith [hinv_im_nn 0, hinv_im_nn 1, hinv_im_nn 2]
      rw [Complex.inv_im, div_eq_zero_iff] at hk0
      have hns : Complex.normSq (W₀ k) ≠ 0 := (Complex.normSq_pos.mpr (hne k)).ne'
      exact neg_eq_zero.mp (hk0.resolve_right hns)
    have hW₀_re_neg : ∀ k : Fin 3, (W₀ k).re < 0 := fun k => by
      by_contra hle
      push Not at hle
      exact hW₀.1 k ⟨hW₀_im0 k, hle⟩
    have hinv_re_neg : ∀ k : Fin 3, ((W₀ k)⁻¹).re < 0 := fun k => by
      rw [Complex.inv_re]
      exact div_neg_of_neg_of_pos (hW₀_re_neg k) (Complex.normSq_pos.mpr (hne k))
    have hre_sum0 : ((W₀ 0)⁻¹).re + ((W₀ 1)⁻¹).re + ((W₀ 2)⁻¹).re = 0 := by
      simpa [Complex.add_re] using congrArg Complex.re hsum_inv
    linarith [hinv_re_neg 0, hinv_re_neg 1, hinv_re_neg 2]
  · have hcont : ContinuousAt (fun p : ℝ × (Fin 3 → ℂ) => kw58FPrimePlus p.1 p.2) (R₀, W₀) :=
      (continuousAt_kw58SumLog hR₀_pos hW₀.1).sub continuousAt_const
    have hlim : Tendsto (fun n => kw58FPrimePlus (R (φ n)) (v (φ n))) atTop
        (𝓝 (kw58FPrimePlus R₀ W₀)) := by
      have h1 := hcont.tendsto.comp hpair_lim
      exact h1
    have hzero_eq : (fun n => kw58FPrimePlus (R (φ n)) (v (φ n))) = fun _ => 0 :=
      funext fun n => hR_zero (φ n)
    rw [hzero_eq] at hlim
    exact hW₀.2 R₀ hR₀_pos (tendsto_nhds_unique hlim tendsto_const_nhds)

private lemma isOpen_kw58MixedPlus_safe (i j k : Fin 3) :
    IsOpen { W ∈ invariantCutDomain3 | ∀ R : ℝ, 0 < R → kw58MixedPlus i j k R W ≠ 0 } := by
  refine isOpen_of_not_exists_tendsto_notMem fun W₀ hW₀ u hu_not hu_lim => ?_
  have hev_cut : ∀ᶠ n in atTop, u n ∈ invariantCutDomain3 :=
    hu_lim.eventually (isOpen_invariantCutDomain3.mem_nhds hW₀.1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_cut
  let v : ℕ → Fin 3 → ℂ := fun n => u (n + N₀)
  have hv_lim : Tendsto v atTop (𝓝 W₀) := hu_lim.comp (tendsto_add_atTop_nat N₀)
  have hv_cut : ∀ n, v n ∈ invariantCutDomain3 := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hv_zero : ∀ n, ∃ R : ℝ, 0 < R ∧ kw58MixedPlus i j k R (v n) = 0 := fun n => by
    have hnot : v n ∉ { W ∈ invariantCutDomain3 |
        ∀ R : ℝ, 0 < R → kw58MixedPlus i j k R W ≠ 0 } := hu_not (n + N₀)
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hv_cut n, hnone⟩
  choose R hR_pos hR_zero using hv_zero
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_tendsto hv_lim
  have hM_nn : 0 ≤ M := by linarith
  have hR_bdd : ∀ n, R n ∈ Set.Icc (0 : ℝ) (4 * M) := fun n => by
    refine ⟨(hR_pos n).le, ?_⟩
    have hpoly := ((kw58MixedPlus_eq_zero_iff i j k (hR_pos n) (hv_cut n)).mp (hR_zero n)).2.2.2
    have hsq : ((R n : ℂ) ^ 2) =
        (R n : ℂ) * (v n i + v n j - v n k) - v n i * v n j := by
      dsimp [kw58MixedPoly] at hpoly
      linear_combination hpoly
    have h1 : ‖v n i + v n j - v n k‖ ≤ 3 * M := by
      have ha := norm_sub_le (v n i + v n j) (v n k)
      have hb := norm_add_le (v n i) (v n j)
      linarith [hM n i, hM n j, hM n k]
    have h2 : ‖v n i * v n j‖ ≤ M ^ 2 := by
      rw [norm_mul]
      exact mul_norm_le_sq (hM n i) (hM n j)
    have hL : ‖(R n : ℂ) ^ 2‖ = R n ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hR_pos n).le]
    have hsub := norm_sub_le ((R n : ℂ) * (v n i + v n j - v n k)) (v n i * v n j)
    rw [← hsq, hL, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hR_pos n).le] at hsub
    have hmul1 : R n * ‖v n i + v n j - v n k‖ ≤ R n * (3 * M) :=
      mul_le_mul_of_nonneg_left h1 (hR_pos n).le
    have hM2_nn : 0 ≤ M ^ 2 := sq_nonneg M
    exact le_four_mul_of_sq_le (hR_pos n) hM_nn (by linarith)
  obtain ⟨R₀, hR₀_mem, φ, hφ_mono, hR_lim⟩ := isCompact_Icc.tendsto_subseq hR_bdd
  have hvφ_lim : Tendsto (v ∘ φ) atTop (𝓝 W₀) := hv_lim.comp hφ_mono.tendsto_atTop
  have hpair_lim : Tendsto (fun n => (R (φ n), v (φ n))) atTop (𝓝 (R₀, W₀)) :=
    hR_lim.prodMk_nhds hvφ_lim
  rcases eq_or_lt_of_le hR₀_mem.1 with hR₀_zero | hR₀_pos
  · have hpoly_lim : Tendsto (fun n => kw58MixedPoly i j k (R (φ n)) (v (φ n))) atTop
        (𝓝 (kw58MixedPoly i j k R₀ W₀)) := by
      have h1 := ((continuous_kw58MixedPoly i j k).tendsto (R₀, W₀)).comp hpair_lim
      exact h1
    have hpoly_eq0 : (fun n => kw58MixedPoly i j k (R (φ n)) (v (φ n))) = fun _ => 0 :=
      funext fun n =>
        ((kw58MixedPlus_eq_zero_iff i j k (hR_pos (φ n)) (hv_cut (φ n))).mp (hR_zero (φ n))).2.2.2
    have hpoly0 : kw58MixedPoly i j k 0 W₀ = 0 := by
      rw [hR₀_zero]
      rw [hpoly_eq0] at hpoly_lim
      exact tendsto_nhds_unique hpoly_lim tendsto_const_nhds
    have hprod0 : W₀ i * W₀ j = 0 := by simpa [kw58MixedPoly] using hpoly0
    exact mul_ne_zero (ne_zero_of_notMem_nonnegRealRay (hW₀.1 i))
      (ne_zero_of_notMem_nonnegRealRay (hW₀.1 j)) hprod0
  · have hcont : ContinuousAt
        (fun p : ℝ × (Fin 3 → ℂ) => kw58MixedPlus i j k p.1 p.2) (R₀, W₀) :=
      (continuousAt_kw58MixedSumLog i j k hR₀_pos hW₀.1).sub continuousAt_const
    have hlim : Tendsto (fun n => kw58MixedPlus i j k (R (φ n)) (v (φ n))) atTop
        (𝓝 (kw58MixedPlus i j k R₀ W₀)) := by
      have h1 := hcont.tendsto.comp hpair_lim
      exact h1
    have hzero_eq : (fun n => kw58MixedPlus i j k (R (φ n)) (v (φ n))) = fun _ => 0 :=
      funext fun n => hR_zero (φ n)
    rw [hzero_eq] at hlim
    exact hW₀.2 R₀ hR₀_pos (tendsto_nhds_unique hlim tendsto_const_nhds)

theorem isOpen_kw58SafeOpenSet3 : IsOpen kw58SafeOpenSet3 := by
  let U1 := { W ∈ invariantCutDomain3 | ∀ R : ℝ, 0 < R → kw58FPrimePlus R W ≠ 0 }
  let U2 := conjInv3 ⁻¹' U1
  let U3 := { W ∈ invariantCutDomain3 | ∀ R : ℝ, 0 < R → kw58MixedPlus 0 1 2 R W ≠ 0 }
  let U4 := conjInv3 ⁻¹' U3
  let U5 := { W ∈ invariantCutDomain3 | ∀ R : ℝ, 0 < R → kw58MixedPlus 1 2 0 R W ≠ 0 }
  let U6 := conjInv3 ⁻¹' U5
  let U7 := { W ∈ invariantCutDomain3 | ∀ R : ℝ, 0 < R → kw58MixedPlus 2 0 1 R W ≠ 0 }
  let U8 := conjInv3 ⁻¹' U7
  have h_eq : kw58SafeOpenSet3 = U1 ∩ U2 ∩ U3 ∩ U4 ∩ U5 ∩ U6 ∩ U7 ∩ U8 := by
    ext W
    constructor
    · rintro ⟨hW, hall⟩
      have hWc := conjInv3_mem_invariantCutDomain3 hW
      refine ⟨⟨⟨⟨⟨⟨⟨⟨hW, fun R hR => (hall R hR).1⟩,
        ⟨hWc, fun R hR h0 => (hall R hR).2.1
          (by rw [kw58FPrimeMinus_eq_conj hR hW, h0, map_zero])⟩⟩,
        ⟨hW, fun R hR => (hall R hR).2.2.1⟩⟩,
        ⟨hWc, fun R hR h0 => (hall R hR).2.2.2.1
          (by rw [kw58MixedMinus_eq_conj 0 1 2 hR hW, h0, map_zero])⟩⟩,
        ⟨hW, fun R hR => (hall R hR).2.2.2.2.1⟩⟩,
        ⟨hWc, fun R hR h0 => (hall R hR).2.2.2.2.2.1
          (by rw [kw58MixedMinus_eq_conj 1 2 0 hR hW, h0, map_zero])⟩⟩,
        ⟨hW, fun R hR => (hall R hR).2.2.2.2.2.2.1⟩⟩,
        ⟨hWc, fun R hR h0 => (hall R hR).2.2.2.2.2.2.2
          (by rw [kw58MixedMinus_eq_conj 2 0 1 hR hW, h0, map_zero])⟩⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      refine ⟨h1.1, fun R hR => ⟨h1.2 R hR, ?_, h3.2 R hR, ?_, h5.2 R hR, ?_, h7.2 R hR, ?_⟩⟩
      · rw [kw58FPrimeMinus_eq_conj hR h1.1, ne_eq, map_eq_zero]
        exact h2.2 R hR
      · rw [kw58MixedMinus_eq_conj 0 1 2 hR h1.1, ne_eq, map_eq_zero]
        exact h4.2 R hR
      · rw [kw58MixedMinus_eq_conj 1 2 0 hR h1.1, ne_eq, map_eq_zero]
        exact h6.2 R hR
      · rw [kw58MixedMinus_eq_conj 2 0 1 hR h1.1, ne_eq, map_eq_zero]
        exact h8.2 R hR
  rw [h_eq]
  have hU1 : IsOpen U1 := isOpen_kw58FPrimePlus_safe
  have hU3 : IsOpen U3 := isOpen_kw58MixedPlus_safe 0 1 2
  have hU5 : IsOpen U5 := isOpen_kw58MixedPlus_safe 1 2 0
  have hU7 : IsOpen U7 := isOpen_kw58MixedPlus_safe 2 0 1
  exact ((((((hU1.inter (hU1.preimage continuous_conjInv3)).inter hU3).inter
    (hU3.preimage continuous_conjInv3)).inter hU5).inter
    (hU5.preimage continuous_conjInv3)).inter hU7).inter
    (hU7.preimage continuous_conjInv3)

theorem isOpen_kw58Domain3 : IsOpen kw58Domain3 :=
  isOpen_kw58SafeOpenSet3.connectedComponentIn

theorem isConnected_kw58Domain3 : IsConnected kw58Domain3 :=
  isConnected_connectedComponentIn_iff.mpr basePointInv3_mem_kw58SafeOpenSet3

theorem kw58Domain3_subset_invariantCutDomain3 : kw58Domain3 ⊆ invariantCutDomain3 :=
  (connectedComponentIn_subset kw58SafeOpenSet3 basePointInv3).trans fun _ h => h.1

theorem invariantPermutedTube3_subset_kw58Domain3 : invariantPermutedTube3 ⊆ kw58Domain3 :=
  isConnected_invariantPermutedTube3.isPreconnected.subset_connectedComponentIn
    basePointInv3_mem_invariantPermutedTube3 invariantPermutedTube3_subset_kw58SafeOpenSet3

private lemma kw58SafeOpenSet3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ kw58SafeOpenSet3) :
    conjInv3 W ∈ kw58SafeOpenSet3 := by
  have hWc := conjInv3_mem_invariantCutDomain3 hW.1
  refine ⟨hWc, fun R hR => ?_⟩
  have hF : kw58FPrimePlus R (conjInv3 W) ≠ 0 := by
    intro h0
    exact (hW.2 R hR).2.1 (by rw [kw58FPrimeMinus_eq_conj hR hW.1, h0, map_zero])
  have hFm : kw58FPrimeMinus R (conjInv3 W) ≠ 0 := by
    rw [kw58FPrimeMinus_eq_conj hR hWc, conjInv3_involutive, ne_eq, map_eq_zero]
    exact (hW.2 R hR).1
  have hM0 : kw58MixedPlus 0 1 2 R (conjInv3 W) ≠ 0 := by
    intro h0
    exact (hW.2 R hR).2.2.2.1 (by rw [kw58MixedMinus_eq_conj 0 1 2 hR hW.1, h0, map_zero])
  have hM0m : kw58MixedMinus 0 1 2 R (conjInv3 W) ≠ 0 := by
    rw [kw58MixedMinus_eq_conj 0 1 2 hR hWc, conjInv3_involutive, ne_eq, map_eq_zero]
    exact (hW.2 R hR).2.2.1
  have hM1 : kw58MixedPlus 1 2 0 R (conjInv3 W) ≠ 0 := by
    intro h0
    exact (hW.2 R hR).2.2.2.2.2.1 (by rw [kw58MixedMinus_eq_conj 1 2 0 hR hW.1, h0, map_zero])
  have hM1m : kw58MixedMinus 1 2 0 R (conjInv3 W) ≠ 0 := by
    rw [kw58MixedMinus_eq_conj 1 2 0 hR hWc, conjInv3_involutive, ne_eq, map_eq_zero]
    exact (hW.2 R hR).2.2.2.2.1
  have hM2 : kw58MixedPlus 2 0 1 R (conjInv3 W) ≠ 0 := by
    intro h0
    exact (hW.2 R hR).2.2.2.2.2.2.2 (by rw [kw58MixedMinus_eq_conj 2 0 1 hR hW.1, h0, map_zero])
  have hM2m : kw58MixedMinus 2 0 1 R (conjInv3 W) ≠ 0 := by
    rw [kw58MixedMinus_eq_conj 2 0 1 hR hWc, conjInv3_involutive, ne_eq, map_eq_zero]
    exact (hW.2 R hR).2.2.2.2.2.2.1
  exact ⟨hF, hFm, hM0, hM0m, hM1, hM1m, hM2, hM2m⟩

private lemma kw58SafeOpenSet3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ kw58SafeOpenSet3) : permInv3 π W ∈ kw58SafeOpenSet3 := by
  let σ := permCoord3 π
  have hWπ_cut : permInv3 π W ∈ invariantCutDomain3 := fun k => hW.1 (σ k)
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
    rw [kw58MixedMinus_eq_conj i j k hR hWπ_cut, ne_eq, map_eq_zero]
    have hc_eq : conjInv3 (permInv3 π W) = permInv3 π (conjInv3 W) := rfl
    rw [hc_eq]
    change kw58MixedPlus (σ i) (σ j) (σ k) R (conjInv3 W) ≠ 0
    rcases kw58MixedPlus_distinct_eq_triple (σ.injective.ne hij) (σ.injective.ne hjk)
        (σ.injective.ne hki) R (conjInv3 W) with h | h | h
    · rw [h]; exact (hWc.2 R hR).2.2.1
    · rw [h]; exact (hWc.2 R hR).2.2.2.2.1
    · rw [h]; exact (hWc.2 R hR).2.2.2.2.2.2.1
  refine ⟨hWπ_cut, fun R hR => ?_⟩
  refine ⟨by rw [kw58FPrimePlus_perm]; exact (hW.2 R hR).1, ?_,
    hMplus 0 1 2 (by decide) (by decide) (by decide) R hR,
    hMminus 0 1 2 (by decide) (by decide) (by decide) R hR,
    hMplus 1 2 0 (by decide) (by decide) (by decide) R hR,
    hMminus 1 2 0 (by decide) (by decide) (by decide) R hR,
    hMplus 2 0 1 (by decide) (by decide) (by decide) R hR,
    hMminus 2 0 1 (by decide) (by decide) (by decide) R hR⟩
  rw [kw58FPrimeMinus_eq_conj hR hWπ_cut, ne_eq, map_eq_zero]
  have hc_eq : conjInv3 (permInv3 π W) = permInv3 π (conjInv3 W) := rfl
  rw [hc_eq, kw58FPrimePlus_perm]
  exact (hWc.2 R hR).1

private lemma permInv3_comp (τ π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 τ (permInv3 π W) = permInv3 (τ.trans π) W := by
  ext k
  change W (π (τ (k + 2) + 1 + 2) + 1) = W (π (τ (k + 2)) + 1)
  have h12 : ∀ x : Fin 3, x + 1 + 2 = x := fun x => by fin_cases x <;> decide
  rw [h12]

private lemma permInv3_mem_invariantPermutedTube3 (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantPermutedTube3) : permInv3 π W ∈ invariantPermutedTube3 := by
  rw [invariantPermutedTube3_eq_union_perm] at hW ⊢
  rcases Set.mem_iUnion.mp hW with ⟨τ, hWτ⟩
  refine Set.mem_iUnion.mpr ⟨τ.trans π.symm, ?_⟩
  rw [Set.mem_preimage, permInv3_comp]
  have hcomp : (τ.trans π.symm).trans π = τ := by
    ext x
    simp
  rw [hcomp]
  exact hWτ

theorem kw58Domain3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ kw58Domain3) : permInv3 π W ∈ kw58Domain3 := by
  have h_img_pre : IsPreconnected (permInv3 π '' kw58Domain3) :=
    isConnected_kw58Domain3.isPreconnected.image (permInv3 π) (continuous_permInv3 π).continuousOn
  have h_img_sub : permInv3 π '' kw58Domain3 ⊆ kw58SafeOpenSet3 := by
    rintro _ ⟨W', hW', rfl⟩
    exact kw58SafeOpenSet3_perm_invariant π (connectedComponentIn_subset _ _ hW')
  have h_base : permInv3 π basePointInv3 ∈ kw58Domain3 :=
    invariantPermutedTube3_subset_kw58Domain3
      (permInv3_mem_invariantPermutedTube3 π basePointInv3_mem_invariantPermutedTube3)
  have h_cc_eq : connectedComponentIn kw58SafeOpenSet3 (permInv3 π basePointInv3) = kw58Domain3 :=
    (connectedComponentIn_eq h_base).symm
  rw [← h_cc_eq]
  exact h_img_pre.subset_connectedComponentIn
    ⟨basePointInv3, mem_connectedComponentIn basePointInv3_mem_kw58SafeOpenSet3, rfl⟩
    h_img_sub ⟨W, hW, rfl⟩

private lemma kw58SafeOpenSet3_scale_invariant {s : ℝ} (hs : 0 < s) {W : Fin 3 → ℂ}
    (hW : W ∈ kw58SafeOpenSet3) : (fun k => (s : ℂ) * W k) ∈ kw58SafeOpenSet3 := by
  have hWs := scale_mem_invariantCutDomain3 hs hW.1
  have hWc := kw58SafeOpenSet3_conj_invariant hW
  have hconj_scale : conjInv3 (fun k => (s : ℂ) * W k) = fun k => (s : ℂ) * conjInv3 W k := by
    ext k
    simp [conjInv3]
  refine ⟨hWs, fun R hR => ?_⟩
  have hR' : 0 < s⁻¹ * R := mul_pos (inv_pos.mpr hs) hR
  have hmul : s * (s⁻¹ * R) = R := mul_inv_cancel_left₀ hs.ne' R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hmul, ne_eq, kw58FPrimePlus_scale_eq_zero_iff hs hR' hW.1]
    exact (hW.2 _ hR').1
  · rw [kw58FPrimeMinus_eq_conj hR hWs, hconj_scale, ← hmul, ne_eq, map_eq_zero,
      kw58FPrimePlus_scale_eq_zero_iff hs hR' hWc.1]
    exact (hWc.2 _ hR').1
  · rw [← hmul, ne_eq, kw58MixedPlus_scale_eq_zero_iff 0 1 2 hs hR' hW.1]
    exact (hW.2 _ hR').2.2.1
  · rw [kw58MixedMinus_eq_conj 0 1 2 hR hWs, hconj_scale, ← hmul, ne_eq, map_eq_zero,
      kw58MixedPlus_scale_eq_zero_iff 0 1 2 hs hR' hWc.1]
    exact (hWc.2 _ hR').2.2.1
  · rw [← hmul, ne_eq, kw58MixedPlus_scale_eq_zero_iff 1 2 0 hs hR' hW.1]
    exact (hW.2 _ hR').2.2.2.2.1
  · rw [kw58MixedMinus_eq_conj 1 2 0 hR hWs, hconj_scale, ← hmul, ne_eq, map_eq_zero,
      kw58MixedPlus_scale_eq_zero_iff 1 2 0 hs hR' hWc.1]
    exact (hWc.2 _ hR').2.2.2.2.1
  · rw [← hmul, ne_eq, kw58MixedPlus_scale_eq_zero_iff 2 0 1 hs hR' hW.1]
    exact (hW.2 _ hR').2.2.2.2.2.2.1
  · rw [kw58MixedMinus_eq_conj 2 0 1 hR hWs, hconj_scale, ← hmul, ne_eq, map_eq_zero,
      kw58MixedPlus_scale_eq_zero_iff 2 0 1 hs hR' hWc.1]
    exact (hWc.2 _ hR').2.2.2.2.2.2.1

theorem kw58Domain3_scale_invariant {s : ℝ} (hs : 0 < s) {W : Fin 3 → ℂ}
    (hW : W ∈ kw58Domain3) : (fun k => (s : ℂ) * W k) ∈ kw58Domain3 := by
  let f : (Fin 3 → ℂ) → Fin 3 → ℂ := fun W' k => (s : ℂ) * W' k
  have hf_cont : Continuous f := continuous_pi fun k => continuous_const.mul (continuous_apply k)
  have h_img_pre : IsPreconnected (f '' kw58Domain3) :=
    isConnected_kw58Domain3.isPreconnected.image f hf_cont.continuousOn
  have h_img_sub : f '' kw58Domain3 ⊆ kw58SafeOpenSet3 := by
    rintro _ ⟨W', hW', rfl⟩
    exact kw58SafeOpenSet3_scale_invariant hs (connectedComponentIn_subset _ _ hW')
  have h_base : f basePointInv3 ∈ kw58Domain3 :=
    invariantPermutedTube3_subset_kw58Domain3
      (invariantTube11D3_subset_invariantPermutedTube3
        (invariantTube11D3_scale basePointInv3_mem_invariantTube11D3 hs))
  have h_cc_eq : connectedComponentIn kw58SafeOpenSet3 (f basePointInv3) = kw58Domain3 :=
    (connectedComponentIn_eq h_base).symm
  rw [← h_cc_eq]
  exact h_img_pre.subset_connectedComponentIn
    ⟨basePointInv3, mem_connectedComponentIn basePointInv3_mem_kw58SafeOpenSet3, rfl⟩
    h_img_sub ⟨W, hW, rfl⟩

private lemma cutArg_conj_of_notMem {w : ℂ} (hw : w ∉ nonnegRealRay) :
    cutArg (starRingEnd ℂ w) = -cutArg w := by
  dsimp [cutArg]
  have hneg : -(starRingEnd ℂ w) = starRingEnd ℂ (-w) := by simp
  rw [hneg, Complex.arg_conj,
    ite_eq_right (Complex.slitPlane_arg_ne_pi (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp hw))]

private lemma kwSurface12_conj {W : Fin 3 → ℂ} (hW : W ∈ kwSurface12) :
    conjInv3 W ∈ kwSurface12 := by
  rcases hW with ⟨hcut, hang, r, hr, hpoly⟩
  refine ⟨conjInv3_mem_invariantCutDomain3 hcut, ?_, r, hr, ?_⟩
  · dsimp [conjInv3]
    rw [cutArg_conj_of_notMem (hcut 0), cutArg_conj_of_notMem (hcut 1), ← neg_add, abs_neg]
    exact hang
  · have hc : kallenWightmanPoly (conjInv3 W 0) (conjInv3 W 1) (conjInv3 W 2) r =
        starRingEnd ℂ (kallenWightmanPoly (W 0) (W 1) (W 2) r) := by
      dsimp [kallenWightmanPoly, conjInv3]
      simp only [map_add, map_sub, map_mul, map_pow, Complex.conj_ofReal]
    rw [hc, hpoly, map_zero]

private lemma kwSurface12_pos_case_mem_kw58SafeOpenSet3 {W : Fin 3 → ℂ}
    (hcut : W ∈ invariantCutDomain3) (hang : Real.pi ≤ cutArg (W 0) + cutArg (W 1))
    {r : ℝ} (hr : 0 < r) (hpoly : kallenWightmanPoly (W 0) (W 1) (W 2) r = 0) :
    W ∈ kw58SafeOpenSet3 := by
  have hθ0 := cutArg_mem_Ioo (hcut 0)
  have hθ1 := cutArg_mem_Ioo (hcut 1)
  have hθ0_pos : 0 < cutArg (W 0) := by linarith [hθ1.2]
  have hθ1_pos : 0 < cutArg (W 1) := by linarith [hθ0.2]
  have hW0_im : (W 0).im < 0 := by
    have h := eq_neg_norm_mul_exp_cutArg (W 0)
    have him := congrArg Complex.im h
    rw [Complex.neg_im, Complex.exp_ofReal_mul_I] at him
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, zero_mul, mul_one] at him
    rw [him]
    exact neg_lt_zero.mpr (mul_pos (norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hcut 0)))
      (Real.sin_pos_of_pos_of_lt_pi hθ0_pos hθ0.2))
  have hW1_im : (W 1).im < 0 := by
    have h := eq_neg_norm_mul_exp_cutArg (W 1)
    have him := congrArg Complex.im h
    rw [Complex.neg_im, Complex.exp_ofReal_mul_I] at him
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, zero_mul, mul_one] at him
    rw [him]
    exact neg_lt_zero.mpr (mul_pos (norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hcut 1)))
      (Real.sin_pos_of_pos_of_lt_pi hθ1_pos hθ1.2))
  have hprod_im : (W 0 * W 1).im ≤ 0 := by
    have hprod : W 0 * W 1 = ((‖W 0‖ * ‖W 1‖ : ℝ) : ℂ) *
        Complex.exp (((cutArg (W 0) + cutArg (W 1) : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [eq_neg_norm_mul_exp_cutArg (W 0), eq_neg_norm_mul_exp_cutArg (W 1)]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
    have him := congrArg Complex.im hprod
    rw [Complex.exp_ofReal_mul_I] at him
    rw [him]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, zero_mul, mul_one]
    have hsin : Real.sin (cutArg (W 0) + cutArg (W 1)) ≤ 0 := by
      have h1 : Real.sin (cutArg (W 0) + cutArg (W 1) - Real.pi) =
          -Real.sin (cutArg (W 0) + cutArg (W 1)) := Real.sin_sub_pi _
      have hnn : 0 ≤ Real.sin (cutArg (W 0) + cutArg (W 1) - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ0.2, hθ1.2])
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsin
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hW2_eq : W 2 = W 0 + W 1 + (r : ℂ) + W 0 * W 1 / (r : ℂ) := by
    dsimp [kallenWightmanPoly] at hpoly
    apply mul_left_cancel₀ hr_ne
    have h1 : (r : ℂ) * (W 0 + W 1 + (r : ℂ) + W 0 * W 1 / (r : ℂ)) =
        (r : ℂ) * (W 0 + W 1) + (r : ℂ) ^ 2 + W 0 * W 1 := by
      field_simp [hr_ne]
    rw [h1]
    linear_combination -hpoly
  have hdiv_im : (W 0 * W 1 / (r : ℂ)).im = (W 0 * W 1).im / r := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.normSq_ofReal]
    field_simp [hr.ne']
    ring
  have hW2_im : (W 2).im < 0 := by
    rw [hW2_eq]
    simp only [Complex.add_im, Complex.ofReal_im, add_zero, hdiv_im]
    have hdiv_le : (W 0 * W 1).im / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hprod_im hr.le
    linarith
  refine ⟨hcut, fun R hR => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hkw := ((kw58FPrimePlus_eq_zero_iff hR hcut).mp h0).2
    have hfac : kw58Poly R W =
        (W 0 + W 1 + (r : ℂ) - (R : ℂ)) *
        (W 0 + W 1 + W 0 * W 1 / (r : ℂ) - (R : ℂ)) := by
      dsimp [kw58Poly]
      rw [hW2_eq]
      field_simp [hr_ne]
      ring
    rw [hfac] at hkw
    rcases mul_eq_zero.mp hkw with hf1 | hf2
    · have him := congrArg Complex.im hf1
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.zero_im] at him
      linarith
    · have him := congrArg Complex.im hf2
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.zero_im, hdiv_im] at him
      have hdiv_le : (W 0 * W 1).im / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hprod_im hr.le
      linarith
  · intro h0
    linarith [((kw58FPrimeMinus_eq_zero_iff hR hcut).mp h0).1 0]
  · intro h0
    linarith [((kw58MixedPlus_eq_zero_iff 0 1 2 hR hcut).mp h0).2.2.1]
  · intro h0
    linarith [((kw58MixedMinus_eq_zero_iff 0 1 2 hR hcut).mp h0).1]
  · intro h0
    linarith [((kw58MixedPlus_eq_zero_iff 1 2 0 hR hcut).mp h0).2.2.1]
  · intro h0
    linarith [((kw58MixedMinus_eq_zero_iff 1 2 0 hR hcut).mp h0).1]
  · intro h0
    linarith [((kw58MixedPlus_eq_zero_iff 2 0 1 hR hcut).mp h0).2.2.1]
  · intro h0
    linarith [((kw58MixedMinus_eq_zero_iff 2 0 1 hR hcut).mp h0).1]

private lemma kwSurface12_subset_kw58SafeOpenSet3 : kwSurface12 ⊆ kw58SafeOpenSet3 := by
  rintro W ⟨hcut, hang, r, hr, hpoly⟩
  rcases le_abs.mp hang with hpos | hneg
  · exact kwSurface12_pos_case_mem_kw58SafeOpenSet3 hcut hpos hr hpoly
  · have hWc := kwSurface12_conj ⟨hcut, hang, r, hr, hpoly⟩
    have hang_c : Real.pi ≤ cutArg (conjInv3 W 0) + cutArg (conjInv3 W 1) := by
      dsimp [conjInv3]
      rw [cutArg_conj_of_notMem (hcut 0), cutArg_conj_of_notMem (hcut 1)]
      linarith
    rcases hWc with ⟨hcut_c, _, rc, hrc, hpoly_c⟩
    have hsafe_c := kwSurface12_pos_case_mem_kw58SafeOpenSet3 hcut_c hang_c hrc hpoly_c
    rw [← conjInv3_involutive W]
    exact kw58SafeOpenSet3_conj_invariant hsafe_c

private lemma neg_im_pos_of_mul_exp_neg_I {a φ : ℝ} (ha : 0 < a) (hφ0 : 0 < φ)
    (hφpi : φ < Real.pi) :
    0 < -(((a : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))).im) := by
  have heq : -((φ : ℂ) * Complex.I) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, zero_mul, mul_one, Real.sin_neg,
    mul_neg, neg_neg]
  exact mul_pos ha (Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi)

private lemma kwSurface12_pos_case_mem_closure {W : Fin 3 → ℂ}
    (hcut : W ∈ invariantCutDomain3) (hang : Real.pi ≤ cutArg (W 0) + cutArg (W 1))
    {r : ℝ} (hr : 0 < r) (hpoly : kallenWightmanPoly (W 0) (W 1) (W 2) r = 0) :
    W ∈ closure invariantPermutedTube3 := by
  have hθ0 := cutArg_mem_Ioo (hcut 0)
  have hθ1 := cutArg_mem_Ioo (hcut 1)
  have hθ0_pos : 0 < cutArg (W 0) := by linarith [hθ1.2]
  have hθ1_pos : 0 < cutArg (W 1) := by linarith [hθ0.2]
  let θ₀ : ℝ := cutArg (W 0)
  let θ₁ : ℝ := cutArg (W 1)
  let δ : ℝ := min (Real.pi - θ₀) (Real.pi - θ₁) / 2
  have hδ_pos : 0 < δ := half_pos (lt_min (by linarith [hθ0.2]) (by linarith [hθ1.2]))
  let ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => div_pos hδ_pos (by positivity)
  have hε_le : ∀ n, ε n ≤ δ := fun n => div_le_self hδ_pos.le (by linarith)
  have hδ_lt0 : δ < Real.pi - θ₀ := by
    have hm : min (Real.pi - θ₀) (Real.pi - θ₁) ≤ Real.pi - θ₀ := min_le_left _ _
    dsimp only [δ] at hδ_pos ⊢
    linarith
  have hδ_lt1 : δ < Real.pi - θ₁ := by
    have hm : min (Real.pi - θ₀) (Real.pi - θ₁) ≤ Real.pi - θ₁ := min_le_right _ _
    dsimp only [δ] at hδ_pos ⊢
    linarith
  have hε_lt_pi : ∀ n, ε n < Real.pi := fun n => by linarith [hε_le n, hδ_lt0, hθ0_pos]
  have hα0_pos : ∀ n, 0 < Real.pi - θ₀ - ε n := fun n => by linarith [hε_le n, hδ_lt0]
  have hα0_lt : ∀ n, Real.pi - θ₀ - ε n < Real.pi := fun n => by linarith [hε_pos n, hθ0_pos]
  have hα1_pos : ∀ n, 0 < Real.pi - θ₁ - ε n := fun n => by linarith [hε_le n, hδ_lt1]
  have hα1_lt : ∀ n, Real.pi - θ₁ - ε n < Real.pi := fun n => by linarith [hε_pos n, hθ1_pos]
  let ζ₁ : ℕ → ℂ := fun n => (r : ℂ) * Complex.exp (-((ε n : ℂ) * Complex.I))
  let ζ₂ : ℕ → ℂ := fun n =>
    ((‖W 0‖ / r : ℝ) : ℂ) * Complex.exp (-(((Real.pi - θ₀ - ε n : ℝ) : ℂ) * Complex.I))
  let ξ₁ : ℕ → ℂ := fun n =>
    (‖W 1‖ : ℂ) * Complex.exp (-(((Real.pi - θ₁ - ε n : ℝ) : ℂ) * Complex.I))
  let ξ₂ : ℕ → ℂ := fun n => (1 : ℂ) * Complex.exp (-((ε n : ℂ) * Complex.I))
  let u : ℕ → Fin 3 → ℂ := fun n =>
    ![ζ₁ n * ζ₂ n, ξ₁ n * ξ₂ n, (ζ₁ n + ξ₁ n) * (ζ₂ n + ξ₂ n)]
  have hr0_pos : 0 < ‖W 0‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hcut 0))
  have hr1_pos : 0 < ‖W 1‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hcut 1))
  have hu_mem : ∀ n, u n ∈ invariantPermutedTube3 := fun n => by
    refine invariantTube11D3_subset_invariantPermutedTube3
      ⟨ζ₁ n, ζ₂ n, ξ₁ n, ξ₂ n, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · exact neg_im_pos_of_mul_exp_neg_I hr (hε_pos n) (hε_lt_pi n)
    · exact neg_im_pos_of_mul_exp_neg_I (div_pos hr0_pos hr) (hα0_pos n) (hα0_lt n)
    · exact neg_im_pos_of_mul_exp_neg_I hr1_pos (hα1_pos n) (hα1_lt n)
    · simpa only [Complex.ofReal_one] using
        neg_im_pos_of_mul_exp_neg_I zero_lt_one (hε_pos n) (hε_lt_pi n)
  have hexp_neg_pi : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hu0 : ∀ n, u n 0 = W 0 := fun n => by
    change ζ₁ n * ζ₂ n = W 0
    dsimp [ζ₁, ζ₂]
    have hmul_r : (r : ℂ) * ((‖W 0‖ / r : ℝ) : ℂ) = (‖W 0‖ : ℂ) := by
      push_cast
      field_simp [hr_ne]
    calc (r : ℂ) * Complex.exp (-((ε n : ℂ) * Complex.I)) *
          (((‖W 0‖ / r : ℝ) : ℂ) *
            Complex.exp (-(((Real.pi - θ₀ - ε n : ℝ) : ℂ) * Complex.I)))
        = ((r : ℂ) * ((‖W 0‖ / r : ℝ) : ℂ)) *
            (Complex.exp (-((ε n : ℂ) * Complex.I)) *
              Complex.exp (-(((Real.pi - θ₀ - ε n : ℝ) : ℂ) * Complex.I))) := by ring
      _ = (‖W 0‖ : ℂ) * Complex.exp (((θ₀ : ℂ) * Complex.I) + (-((Real.pi : ℂ) * Complex.I))) := by
            rw [hmul_r, ← Complex.exp_add]
            congr 2
            push_cast
            ring
      _ = -((‖W 0‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) := by
            rw [Complex.exp_add, hexp_neg_pi]
            ring
      _ = W 0 := (eq_neg_norm_mul_exp_cutArg (W 0)).symm
  have hu1 : ∀ n, u n 1 = W 1 := fun n => by
    change ξ₁ n * ξ₂ n = W 1
    dsimp [ξ₁, ξ₂]
    calc (‖W 1‖ : ℂ) * Complex.exp (-(((Real.pi - θ₁ - ε n : ℝ) : ℂ) * Complex.I)) *
          (1 * Complex.exp (-((ε n : ℂ) * Complex.I)))
        = (‖W 1‖ : ℂ) *
            (Complex.exp (-(((Real.pi - θ₁ - ε n : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (-((ε n : ℂ) * Complex.I))) := by ring
      _ = (‖W 1‖ : ℂ) * Complex.exp (((θ₁ : ℂ) * Complex.I) + (-((Real.pi : ℂ) * Complex.I))) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
      _ = -((‖W 1‖ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) := by
            rw [Complex.exp_add, hexp_neg_pi]
            ring
      _ = W 1 := (eq_neg_norm_mul_exp_cutArg (W 1)).symm
  have hu2 : ∀ n, u n 2 = W 0 + W 1 +
      (r : ℂ) * Complex.exp (-((2 * ε n : ℝ) : ℂ) * Complex.I) +
      (W 0 * W 1 / (r : ℂ)) * Complex.exp (((2 * ε n : ℝ) : ℂ) * Complex.I) := fun n => by
    have hcross1 : ζ₁ n * ξ₂ n = (r : ℂ) * Complex.exp (-((2 * ε n : ℝ) : ℂ) * Complex.I) := by
      dsimp [ζ₁, ξ₂]
      calc (r : ℂ) * Complex.exp (-((ε n : ℂ) * Complex.I)) *
            (1 * Complex.exp (-((ε n : ℂ) * Complex.I)))
          = (r : ℂ) * (Complex.exp (-((ε n : ℂ) * Complex.I)) *
              Complex.exp (-((ε n : ℂ) * Complex.I))) := by ring
        _ = (r : ℂ) * Complex.exp (-((2 * ε n : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
    have hcross1_ne : ζ₁ n * ξ₂ n ≠ 0 := by
      rw [hcross1]
      exact mul_ne_zero hr_ne (Complex.exp_ne_zero _)
    have hcross2 : ζ₂ n * ξ₁ n =
        (W 0 * W 1 / (r : ℂ)) * Complex.exp (((2 * ε n : ℝ) : ℂ) * Complex.I) := by
      apply mul_left_cancel₀ hcross1_ne
      have hL : (ζ₁ n * ξ₂ n) * (ζ₂ n * ξ₁ n) = W 0 * W 1 := by
        calc (ζ₁ n * ξ₂ n) * (ζ₂ n * ξ₁ n) = (ζ₁ n * ζ₂ n) * (ξ₁ n * ξ₂ n) := by ring
          _ = u n 0 * u n 1 := rfl
          _ = W 0 * W 1 := by rw [hu0 n, hu1 n]
      rw [hL, hcross1]
      have hexp_cancel : Complex.exp (-((2 * ε n : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 * ε n : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have hzero : -((2 * ε n : ℝ) : ℂ) * Complex.I + ((2 * ε n : ℝ) : ℂ) * Complex.I = 0 := by
          ring
        rw [hzero, Complex.exp_zero]
      calc W 0 * W 1 = (W 0 * W 1 / (r : ℂ)) * (r : ℂ) * 1 := by field_simp [hr_ne]
        _ = (W 0 * W 1 / (r : ℂ)) * (r : ℂ) *
            (Complex.exp (-((2 * ε n : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((2 * ε n : ℝ) : ℂ) * Complex.I)) := by rw [hexp_cancel]
        _ = (r : ℂ) * Complex.exp (-((2 * ε n : ℝ) : ℂ) * Complex.I) *
            ((W 0 * W 1 / (r : ℂ)) * Complex.exp (((2 * ε n : ℝ) : ℂ) * Complex.I)) := by ring
    change (ζ₁ n + ξ₁ n) * (ζ₂ n + ξ₂ n) = _
    calc (ζ₁ n + ξ₁ n) * (ζ₂ n + ξ₂ n)
        = (ζ₁ n * ζ₂ n) + (ξ₁ n * ξ₂ n) + (ζ₁ n * ξ₂ n) + (ζ₂ n * ξ₁ n) := by ring
      _ = u n 0 + u n 1 + (ζ₁ n * ξ₂ n) + (ζ₂ n * ξ₁ n) := rfl
      _ = _ := by rw [hu0 n, hu1 n, hcross1, hcross2]
  have hW2_eq : W 2 = W 0 + W 1 + (r : ℂ) + W 0 * W 1 / (r : ℂ) := by
    dsimp [kallenWightmanPoly] at hpoly
    apply mul_left_cancel₀ hr_ne
    have h1 : (r : ℂ) * (W 0 + W 1 + (r : ℂ) + W 0 * W 1 / (r : ℂ)) =
        (r : ℂ) * (W 0 + W 1) + (r : ℂ) ^ 2 + W 0 * W 1 := by
      field_simp [hr_ne]
    rw [h1]
    linear_combination -hpoly
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ε, div_eq_mul_inv] using h1.const_mul δ
  have hu_lim : Tendsto u atTop (𝓝 W) := by
    rw [tendsto_pi_nhds]
    intro k
    fin_cases k
    · change Tendsto (fun n => u n 0) atTop (𝓝 (W 0))
      simpa only [hu0] using tendsto_const_nhds
    · change Tendsto (fun n => u n 1) atTop (𝓝 (W 1))
      simpa only [hu1] using tendsto_const_nhds
    · change Tendsto (fun n => u n 2) atTop (𝓝 (W 2))
      have hpos_e : Tendsto (fun n => Complex.exp (((2 * ε n : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 1) := by
        have harg : Tendsto (fun n => ((2 * ε n : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
          have h2 : Tendsto (fun n => (2 * ε n : ℝ)) atTop (𝓝 0) := by
            simpa using hε_lim.const_mul 2
          simpa using (Complex.continuous_ofReal.seqContinuous h2).mul_const Complex.I
        simpa only [Function.comp_def, Complex.exp_zero] using
          Complex.continuous_exp.seqContinuous harg
      have hneg_e : Tendsto (fun n => Complex.exp (-((2 * ε n : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 1) := by
        have harg : Tendsto (fun n => -((2 * ε n : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
          have h2 : Tendsto (fun n => (2 * ε n : ℝ)) atTop (𝓝 0) := by
            simpa using hε_lim.const_mul 2
          simpa using ((Complex.continuous_ofReal.seqContinuous h2).neg).mul_const Complex.I
        simpa only [Function.comp_def, Complex.exp_zero] using
          Complex.continuous_exp.seqContinuous harg
      have hsum : Tendsto (fun n => W 0 + W 1 +
          (r : ℂ) * Complex.exp (-((2 * ε n : ℝ) : ℂ) * Complex.I) +
          (W 0 * W 1 / (r : ℂ)) * Complex.exp (((2 * ε n : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 (W 0 + W 1 + (r : ℂ) * 1 + (W 0 * W 1 / (r : ℂ)) * 1)) :=
        ((tendsto_const_nhds.add (hneg_e.const_mul (r : ℂ))).add
          (hpos_e.const_mul (W 0 * W 1 / (r : ℂ))))
      have heq_fn : (fun n => u n 2) = fun n => W 0 + W 1 +
          (r : ℂ) * Complex.exp (-((2 * ε n : ℝ) : ℂ) * Complex.I) +
          (W 0 * W 1 / (r : ℂ)) * Complex.exp (((2 * ε n : ℝ) : ℂ) * Complex.I) :=
        funext hu2
      rw [heq_fn, hW2_eq]
      simpa only [mul_one] using hsum
  exact mem_closure_of_tendsto hu_lim (Filter.Eventually.of_forall hu_mem)

theorem kwSurface12_subset_closure_invariantPermutedTube3 :
    kwSurface12 ⊆ closure invariantPermutedTube3 := by
  rintro W ⟨hcut, hang, r, hr, hpoly⟩
  rcases le_abs.mp hang with hpos | hneg
  · exact kwSurface12_pos_case_mem_closure hcut hpos hr hpoly
  · have hWc := kwSurface12_conj ⟨hcut, hang, r, hr, hpoly⟩
    have hang_c : Real.pi ≤ cutArg (conjInv3 W 0) + cutArg (conjInv3 W 1) := by
      dsimp [conjInv3]
      rw [cutArg_conj_of_notMem (hcut 0), cutArg_conj_of_notMem (hcut 1)]
      linarith
    rcases hWc with ⟨hcut_c, _, rc, hrc, hpoly_c⟩
    have hcl_c : conjInv3 W ∈ closure invariantPermutedTube3 :=
      kwSurface12_pos_case_mem_closure hcut_c hang_c hrc hpoly_c
    have hconj_sub : conjInv3 '' invariantPermutedTube3 ⊆ invariantPermutedTube3 := by
      rintro _ ⟨W', hW', rfl⟩
      rw [invariantPermutedTube3_eq_union_perm] at hW' ⊢
      rcases Set.mem_iUnion.mp hW' with ⟨π, hWπ⟩
      refine Set.mem_iUnion.mpr ⟨π, ?_⟩
      rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3] at hWπ ⊢
      exact invariantTube11D3_conj hWπ
    have hmem : conjInv3 (conjInv3 W) ∈ closure invariantPermutedTube3 :=
      closure_mono hconj_sub
        (image_closure_subset_closure_image continuous_conjInv3 ⟨conjInv3 W, hcl_c, rfl⟩)
    rwa [conjInv3_involutive] at hmem

private lemma kwSurface12_subset_kw58Domain3 : kwSurface12 ⊆ kw58Domain3 := by
  intro W hW
  have hsafe : W ∈ kw58SafeOpenSet3 := kwSurface12_subset_kw58SafeOpenSet3 hW
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp isOpen_kw58SafeOpenSet3 W hsafe
  have hcl : W ∈ closure invariantPermutedTube3 :=
    kwSurface12_subset_closure_invariantPermutedTube3 hW
  obtain ⟨W', hW'_tube, hdist⟩ := Metric.mem_closure_iff.mp hcl ρ hρ_pos
  have hW'_ball : W' ∈ Metric.ball W ρ := Metric.mem_ball'.mpr hdist
  have hW'_dom : W' ∈ kw58Domain3 := invariantPermutedTube3_subset_kw58Domain3 hW'_tube
  have h_cc_eq : connectedComponentIn kw58SafeOpenSet3 W' = kw58Domain3 :=
    (connectedComponentIn_eq hW'_dom).symm
  rw [← h_cc_eq]
  exact (convex_ball W ρ).isPreconnected.subset_connectedComponentIn hW'_ball hρ_sub
    (Metric.mem_ball_self hρ_pos)

theorem kwBoundaryUnion3_subset_kw58Domain3 : kwBoundaryUnion3 ⊆ kw58Domain3 := by
  let π₁ : Equiv.Perm (Fin 3) := Equiv.addRight (1 : Fin 3)
  let π₂ : Equiv.Perm (Fin 3) := Equiv.addRight (2 : Fin 3)
  have hπ1_0 : ∀ W : Fin 3 → ℂ, permInv3 π₁ W 0 = W 1 := fun _ => by simp [permInv3, π₁]
  have hπ1_1 : ∀ W : Fin 3 → ℂ, permInv3 π₁ W 1 = W 2 := fun _ => by simp [permInv3, π₁]
  have hπ1_2 : ∀ W : Fin 3 → ℂ, permInv3 π₁ W 2 = W 0 := fun _ => by simp [permInv3, π₁]
  have hπ2_0 : ∀ W : Fin 3 → ℂ, permInv3 π₂ W 0 = W 2 := fun _ => by simp [permInv3, π₂]
  have hπ2_1 : ∀ W : Fin 3 → ℂ, permInv3 π₂ W 1 = W 0 := fun _ => by simp [permInv3, π₂]
  have hπ2_2 : ∀ W : Fin 3 → ℂ, permInv3 π₂ W 2 = W 1 := fun _ => by simp [permInv3, π₂]
  rintro W ((h12 | h23) | h31)
  · exact kwSurface12_subset_kw58Domain3 h12
  · have hrot : permInv3 π₁ W ∈ kwSurface12 := by
      rcases h23 with ⟨hcut, hang, r, hr, hpoly⟩
      refine ⟨fun k => hcut (permCoord3 π₁ k), ?_, r, hr, ?_⟩
      · rw [hπ1_0, hπ1_1]; exact hang
      · rw [hπ1_0, hπ1_1, hπ1_2]; exact hpoly
    have hdom : permInv3 π₁ W ∈ kw58Domain3 := kwSurface12_subset_kw58Domain3 hrot
    have hback : permInv3 π₂ (permInv3 π₁ W) = W := by
      ext k
      fin_cases k
      · exact (hπ2_0 _).trans (hπ1_2 W)
      · exact (hπ2_1 _).trans (hπ1_0 W)
      · exact (hπ2_2 _).trans (hπ1_1 W)
    rw [← hback]
    exact kw58Domain3_perm_invariant π₂ hdom
  · have hrot : permInv3 π₂ W ∈ kwSurface12 := by
      rcases h31 with ⟨hcut, hang, r, hr, hpoly⟩
      refine ⟨fun k => hcut (permCoord3 π₂ k), ?_, r, hr, ?_⟩
      · rw [hπ2_0, hπ2_1]; exact hang
      · rw [hπ2_0, hπ2_1, hπ2_2]; exact hpoly
    have hdom : permInv3 π₂ W ∈ kw58Domain3 := kwSurface12_subset_kw58Domain3 hrot
    have hback : permInv3 π₁ (permInv3 π₂ W) = W := by
      ext k
      fin_cases k
      · exact (hπ1_0 _).trans (hπ2_1 W)
      · exact (hπ1_1 _).trans (hπ2_2 W)
      · exact (hπ1_2 _).trans (hπ2_0 W)
    rw [← hback]
    exact kw58Domain3_perm_invariant π₁ hdom

private def kw58InteriorPlus : Set (Fin 3 → ℂ) :=
  { W ∈ kw58SafeOpenSet3 |
    ∀ R : ℝ, 0 < R → (kw58SumLog R W).im = 2 * Real.pi → (kw58SumLog R W).re < 0 }

private lemma kw58SumLog_re (R : ℝ) (W : Fin 3 → ℂ) :
    (kw58SumLog R W).re = ∑ k : Fin 3, (Real.log ‖W k‖ - Real.log ‖(R : ℂ) - W k‖) := by
  dsimp [kw58SumLog]
  simp only [Fin.sum_univ_three, Complex.add_re, Complex.sub_re, Complex.log_re, norm_neg]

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

private lemma isOpen_kw58InteriorPlus : IsOpen kw58InteriorPlus := by
  refine isOpen_of_not_exists_tendsto_notMem fun W₀ hW₀ u hu_not hu_lim => ?_
  have hev_safe : ∀ᶠ n in atTop, u n ∈ kw58SafeOpenSet3 :=
    hu_lim.eventually (isOpen_kw58SafeOpenSet3.mem_nhds hW₀.1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_safe
  let v : ℕ → Fin 3 → ℂ := fun n => u (n + N₀)
  have hv_lim : Tendsto v atTop (𝓝 W₀) := hu_lim.comp (tendsto_add_atTop_nat N₀)
  have hv_safe : ∀ n, v n ∈ kw58SafeOpenSet3 := fun n => hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hv_bad : ∀ n, ∃ R : ℝ, 0 < R ∧ (kw58SumLog R (v n)).im = 2 * Real.pi ∧
      0 ≤ (kw58SumLog R (v n)).re := fun n => by
    have hnot : v n ∉ kw58InteriorPlus := hu_not (n + N₀)
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hv_safe n, fun R hR him => hnone R hR him⟩
  choose R hR_pos hR_im hR_re using hv_bad
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_tendsto hv_lim
  have hR_bdd : ∀ n, R n ∈ Set.Icc (0 : ℝ) (2 * M) := fun n => by
    refine ⟨(hR_pos n).le, ?_⟩
    by_contra hgt
    push Not at hgt
    have hneg := kw58SumLog_re_neg_of_gt_two_mul (hv_safe n).1 (hM n) hgt
    linarith [hR_re n]
  obtain ⟨R₀, hR₀_mem, φ, hφ_mono, hR_lim⟩ := isCompact_Icc.tendsto_subseq hR_bdd
  have hvφ_lim : Tendsto (v ∘ φ) atTop (𝓝 W₀) := hv_lim.comp hφ_mono.tendsto_atTop
  have hpair_lim : Tendsto (fun n => (R (φ n), v (φ n))) atTop (𝓝 (R₀, W₀)) :=
    hR_lim.prodMk_nhds hvφ_lim
  rcases eq_or_lt_of_le hR₀_mem.1 with hR₀_zero | hR₀_pos
  · have hterm_lim : ∀ k : Fin 3, Tendsto
        (fun n => (-v (φ n) k).arg - ((R (φ n) : ℂ) - v (φ n) k).arg) atTop (𝓝 0) := fun k => by
      have hslit : -W₀ k ∈ Complex.slitPlane :=
        notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW₀.1.1 k)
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
      continuousAt_kw58SumLog hR₀_pos hW₀.1.1
    have hlim : Tendsto (fun n => kw58SumLog (R (φ n)) (v (φ n))) atTop
        (𝓝 (kw58SumLog R₀ W₀)) := by
      have h1 := hcont.tendsto.comp hpair_lim
      exact h1
    have him_lim : Tendsto (fun n => (kw58SumLog (R (φ n)) (v (φ n))).im) atTop
        (𝓝 (kw58SumLog R₀ W₀).im) :=
      (Complex.continuous_im.tendsto _).comp hlim
    have hre_lim : Tendsto (fun n => (kw58SumLog (R (φ n)) (v (φ n))).re) atTop
        (𝓝 (kw58SumLog R₀ W₀).re) :=
      (Complex.continuous_re.tendsto _).comp hlim
    have hconst_im : (fun n => (kw58SumLog (R (φ n)) (v (φ n))).im) = fun _ => 2 * Real.pi :=
      funext fun n => hR_im (φ n)
    rw [hconst_im] at him_lim
    have him0 : (kw58SumLog R₀ W₀).im = 2 * Real.pi :=
      tendsto_nhds_unique him_lim tendsto_const_nhds
    have hre0 : 0 ≤ (kw58SumLog R₀ W₀).re :=
      ge_of_tendsto hre_lim (Filter.Eventually.of_forall fun n => hR_re (φ n))
    linarith [hW₀.2 R₀ hR₀_pos him0]

private lemma isOpen_kw58SafeOpenSet3_diff_kw58InteriorPlus :
    IsOpen (kw58SafeOpenSet3 \ kw58InteriorPlus) := by
  refine isOpen_of_not_exists_tendsto_notMem fun W₀ hW₀ u hu_not hu_lim => ?_
  have hW₀_safe : W₀ ∈ kw58SafeOpenSet3 := hW₀.1
  have hbad : ∃ R₀ : ℝ, 0 < R₀ ∧ (kw58SumLog R₀ W₀).im = 2 * Real.pi ∧
      0 ≤ (kw58SumLog R₀ W₀).re := by
    by_contra hnone
    push Not at hnone
    exact hW₀.2 ⟨hW₀_safe, fun R hR him => hnone R hR him⟩
  obtain ⟨R₀, hR₀_pos, hR₀_im, hR₀_re_nn⟩ := hbad
  have hR₀_re_pos : 0 < (kw58SumLog R₀ W₀).re := by
    have hne : kw58FPrimePlus R₀ W₀ ≠ 0 := (hW₀_safe.2 R₀ hR₀_pos).1
    have hre_ne : (kw58SumLog R₀ W₀).re ≠ 0 := by
      intro hre0
      apply hne
      apply Complex.ext
      · dsimp [kw58FPrimePlus]
        change (kw58SumLog R₀ W₀ - (2 * Real.pi : ℂ) * Complex.I).re = 0
        simp [hre0]
      · dsimp [kw58FPrimePlus]
        change (kw58SumLog R₀ W₀ - (2 * Real.pi : ℂ) * Complex.I).im = 0
        simp [hR₀_im]
    exact lt_of_le_of_ne hR₀_re_nn hre_ne.symm
  have hW₀_im : ∀ k : Fin 3, (W₀ k).im < 0 := fun k => by
    have hlt : ∀ l : Fin 3, (-W₀ l).arg - ((R₀ : ℂ) - W₀ l).arg < Real.pi :=
      fun l => (deltaLogIm_mem_Ioo hR₀_pos (hW₀_safe.1 l)).2
    rw [kw58SumLog_im, Fin.sum_univ_three] at hR₀_im
    refine im_neg_of_deltaLogIm_pos hR₀_pos (hW₀_safe.1 k) ?_
    fin_cases k <;> dsimp <;> linarith [hlt 0, hlt 1, hlt 2]
  have hmono_W₀ : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ →
      (kw58SumLog R₁ W₀).im < (kw58SumLog R₂ W₀).im := fun hR₁ h12 => by
    rw [kw58SumLog_im, kw58SumLog_im, Fin.sum_univ_three, Fin.sum_univ_three]
    linarith [deltaLogIm_strictMono_of_im_neg (hW₀_im 0) h12,
      deltaLogIm_strictMono_of_im_neg (hW₀_im 1) h12,
      deltaLogIm_strictMono_of_im_neg (hW₀_im 2) h12]
  have hlo_lt : (kw58SumLog (R₀ / 2) W₀).im < 2 * Real.pi := by
    rw [← hR₀_im]
    exact hmono_W₀ (half_pos hR₀_pos) (half_lt_self hR₀_pos)
  have hhi_gt : 2 * Real.pi < (kw58SumLog (2 * R₀) W₀).im := by
    rw [← hR₀_im]
    exact hmono_W₀ hR₀_pos (by linarith)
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
  have hv_in : ∀ n, v n ∈ kw58InteriorPlus := fun n => by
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
        Complex.continuous_im.continuousAt.comp (continuousAt_kw58SumLog hR_pos (hv_in n).1.1)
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
  have hlim : Tendsto (fun n => kw58SumLog (R (φ n)) (v (φ n))) atTop
      (𝓝 (kw58SumLog R₁ W₀)) := by
    have h1 := (continuousAt_kw58SumLog hR₁_pos hW₀_safe.1).tendsto.comp hpair_lim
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

private lemma kw58Domain3_subset_kw58InteriorPlus : kw58Domain3 ⊆ kw58InteriorPlus := by
  have hbase : basePointInv3 ∈ kw58InteriorPlus := by
    refine ⟨basePointInv3_mem_kw58SafeOpenSet3, fun R hR him => ?_⟩
    have him0 : (kw58SumLog R basePointInv3).im = 0 := by
      rw [kw58SumLog_im, Fin.sum_univ_three]
      have h0 := deltaLogIm_eq_zero_of_im_zero hR (basePointInv3_mem_kw58SafeOpenSet3.1 0)
        (by simp [basePointInv3])
      have h1 := deltaLogIm_eq_zero_of_im_zero hR (basePointInv3_mem_kw58SafeOpenSet3.1 1)
        (by simp [basePointInv3])
      have h2 := deltaLogIm_eq_zero_of_im_zero hR (basePointInv3_mem_kw58SafeOpenSet3.1 2)
        (by simp [basePointInv3])
      rw [h0, h1, h2]
      ring
    linarith [Real.pi_pos]
  have hsub : kw58Domain3 ⊆ kw58InteriorPlus ∪ (kw58SafeOpenSet3 \ kw58InteriorPlus) := by
    intro W hW
    have hsafe : W ∈ kw58SafeOpenSet3 := connectedComponentIn_subset _ _ hW
    by_cases h : W ∈ kw58InteriorPlus
    · exact Or.inl h
    · exact Or.inr ⟨hsafe, h⟩
  have hdisj : Disjoint kw58InteriorPlus (kw58SafeOpenSet3 \ kw58InteriorPlus) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  exact isConnected_kw58Domain3.isPreconnected.subset_left_of_subset_union
    isOpen_kw58InteriorPlus isOpen_kw58SafeOpenSet3_diff_kw58InteriorPlus
    hdisj hsub
    ⟨basePointInv3, mem_connectedComponentIn basePointInv3_mem_kw58SafeOpenSet3, hbase⟩

private def kw58InteriorMixed012 : Set (Fin 3 → ℂ) :=
  { W ∈ kw58SafeOpenSet3 |
    ∀ R : ℝ, 0 < R → (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi →
      0 < (kw58MixedSumLog 0 1 2 R W).re }

private lemma kw58MixedSumLog_re {R : ℝ} (hR : 0 < R) (W : Fin 3 → ℂ) :
    (kw58MixedSumLog 0 1 2 R W).re =
      Real.log ‖(R : ℂ) - W 0‖ + Real.log ‖(R : ℂ) - W 1‖ -
        Real.log ‖W 2‖ - Real.log R := by
  dsimp [kw58MixedSumLog]
  simp only [Complex.log_re, norm_neg, Complex.norm_real, Real.norm_of_nonneg hR.le]

private lemma mixed_norm_prod_le_of_re_le_zero {R : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (hW : W ∈ invariantCutDomain3) (hre : (kw58MixedSumLog 0 1 2 R W).re ≤ 0) :
    ‖(R : ℂ) - W 0‖ * ‖(R : ℂ) - W 1‖ ≤ ‖W 2‖ * R := by
  have h0 : 0 < ‖(R : ℂ) - W 0‖ :=
    norm_pos_iff.mpr (sub_ne_zero_of_pos_of_notMem_nonnegRealRay hR (hW 0))
  have h1 : 0 < ‖(R : ℂ) - W 1‖ :=
    norm_pos_iff.mpr (sub_ne_zero_of_pos_of_notMem_nonnegRealRay hR (hW 1))
  have h2 : 0 < ‖W 2‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hW 2))
  rw [kw58MixedSumLog_re hR W] at hre
  have hlog_le : Real.log (‖(R : ℂ) - W 0‖ * ‖(R : ℂ) - W 1‖) ≤ Real.log (‖W 2‖ * R) := by
    rw [Real.log_mul h0.ne' h1.ne', Real.log_mul h2.ne' hR.ne']
    linarith
  exact (Real.log_le_log_iff (mul_pos h0 h1) (mul_pos h2 hR)).mp hlog_le

private lemma mixed_R_bounds {R m M : ℝ} (hR : 0 < R) (hm : 0 < m) (hM : 0 < M)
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

private lemma isOpen_kw58InteriorMixed012 : IsOpen kw58InteriorMixed012 := by
  refine isOpen_of_not_exists_tendsto_notMem fun W₀ hW₀ u hu_not hu_lim => ?_
  have hev_safe : ∀ᶠ n in atTop, u n ∈ kw58SafeOpenSet3 :=
    hu_lim.eventually (isOpen_kw58SafeOpenSet3.mem_nhds hW₀.1)
  have h0_pos : 0 < ‖W₀ 0‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hW₀.1.1 0))
  have h1_pos : 0 < ‖W₀ 1‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay (hW₀.1.1 1))
  let m : ℝ := min (‖W₀ 0‖ / 2) (‖W₀ 1‖ / 2)
  have hm_pos : 0 < m := lt_min (half_pos h0_pos) (half_pos h1_pos)
  have hev_ball : ∀ᶠ n in atTop, u n ∈ Metric.ball W₀ m :=
    hu_lim.eventually (Metric.ball_mem_nhds W₀ hm_pos)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_safe.and hev_ball)
  let v : ℕ → Fin 3 → ℂ := fun n => u (n + N₀)
  have hv_lim : Tendsto v atTop (𝓝 W₀) := hu_lim.comp (tendsto_add_atTop_nat N₀)
  have hv_safe : ∀ n, v n ∈ kw58SafeOpenSet3 := fun n => (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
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
    have hnot : v n ∉ kw58InteriorMixed012 := hu_not (n + N₀)
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hv_safe n, fun R hR him => hnone R hR him⟩
  choose R hR_pos hR_im hR_re using hv_bad
  obtain ⟨M, hM1, hM⟩ := exists_norm_bound_of_tendsto hv_lim
  let rLo : ℝ := min (m / 2) (m ^ 2 / (4 * M))
  have hrLo_pos : 0 < rLo :=
    lt_min (half_pos hm_pos) (div_pos (sq_pos_of_pos hm_pos) (by positivity))
  have hR_bdd : ∀ n, R n ∈ Set.Icc rLo (4 * M) := fun n =>
    mixed_R_bounds (hR_pos n) hm_pos (by linarith) (hv_lo0 n) (hv_lo1 n)
      (hM n 0) (hM n 1) (hM n 2)
      (mixed_norm_prod_le_of_re_le_zero (hR_pos n) (hv_safe n).1 (hR_re n))
  obtain ⟨R₀, hR₀_mem, φ, hφ_mono, hR_lim⟩ := isCompact_Icc.tendsto_subseq hR_bdd
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le hrLo_pos hR₀_mem.1
  have hvφ_lim : Tendsto (v ∘ φ) atTop (𝓝 W₀) := hv_lim.comp hφ_mono.tendsto_atTop
  have hpair_lim : Tendsto (fun n => (R (φ n), v (φ n))) atTop (𝓝 (R₀, W₀)) :=
    hR_lim.prodMk_nhds hvφ_lim
  have hlim : Tendsto (fun n => kw58MixedSumLog 0 1 2 (R (φ n)) (v (φ n))) atTop
      (𝓝 (kw58MixedSumLog 0 1 2 R₀ W₀)) := by
    have h1 := (continuousAt_kw58MixedSumLog 0 1 2 hR₀_pos hW₀.1.1).tendsto.comp hpair_lim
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

private lemma isOpen_kw58SafeOpenSet3_diff_kw58InteriorMixed012 :
    IsOpen (kw58SafeOpenSet3 \ kw58InteriorMixed012) := by
  refine isOpen_of_not_exists_tendsto_notMem fun W₀ hW₀ u hu_not hu_lim => ?_
  have hW₀_safe : W₀ ∈ kw58SafeOpenSet3 := hW₀.1
  have hbad : ∃ R₀ : ℝ, 0 < R₀ ∧ (kw58MixedSumLog 0 1 2 R₀ W₀).im = 2 * Real.pi ∧
      (kw58MixedSumLog 0 1 2 R₀ W₀).re ≤ 0 := by
    by_contra hnone
    push Not at hnone
    exact hW₀.2 ⟨hW₀_safe, fun R hR him => hnone R hR him⟩
  obtain ⟨R₀, hR₀_pos, hR₀_im, hR₀_re_le⟩ := hbad
  have hR₀_re_neg : (kw58MixedSumLog 0 1 2 R₀ W₀).re < 0 := by
    have hne : kw58MixedPlus 0 1 2 R₀ W₀ ≠ 0 := (hW₀_safe.2 R₀ hR₀_pos).2.2.1
    have hre_ne : (kw58MixedSumLog 0 1 2 R₀ W₀).re ≠ 0 := by
      intro hre0
      apply hne
      apply Complex.ext
      · dsimp [kw58MixedPlus]
        change (kw58MixedSumLog 0 1 2 R₀ W₀ - (2 * Real.pi : ℂ) * Complex.I).re = 0
        simp [hre0]
      · dsimp [kw58MixedPlus]
        change (kw58MixedSumLog 0 1 2 R₀ W₀ - (2 * Real.pi : ℂ) * Complex.I).im = 0
        simp [hR₀_im]
    exact lt_of_le_of_ne hR₀_re_le hre_ne
  have hW₀_im0 : (W₀ 0).im < 0 := by
    rw [kw58MixedSumLog_im 0 1 2 hR₀_pos W₀] at hR₀_im
    have h1_lt : ((R₀ : ℂ) - W₀ 1).arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _)
        (Complex.slitPlane_arg_ne_pi (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR₀_pos
          (hW₀_safe.1 1)))
    have h2_gt : -Real.pi < (-W₀ 2).arg := Complex.neg_pi_lt_arg (-W₀ 2)
    have h0_arg_pos : 0 < ((R₀ : ℂ) - W₀ 0).arg := by linarith
    have h0_im_pos : 0 < ((R₀ : ℂ) - W₀ 0).im := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hneg | hzero
      · linarith [Complex.arg_neg_iff.mpr hneg]
      · have hslit := sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR₀_pos (hW₀_safe.1 0)
        have hre := (Complex.mem_slitPlane_iff.mp hslit).resolve_right (not_not.mpr hzero)
        linarith [arg_eq_zero_of_im_zero_of_re_pos hzero hre]
    simpa using h0_im_pos
  have hW₀_im1 : (W₀ 1).im < 0 := by
    rw [kw58MixedSumLog_im 0 1 2 hR₀_pos W₀] at hR₀_im
    have h0_lt : ((R₀ : ℂ) - W₀ 0).arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi _)
        (Complex.slitPlane_arg_ne_pi (sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR₀_pos
          (hW₀_safe.1 0)))
    have h2_gt : -Real.pi < (-W₀ 2).arg := Complex.neg_pi_lt_arg (-W₀ 2)
    have h1_arg_pos : 0 < ((R₀ : ℂ) - W₀ 1).arg := by linarith
    have h1_im_pos : 0 < ((R₀ : ℂ) - W₀ 1).im := by
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hneg | hzero
      · linarith [Complex.arg_neg_iff.mpr hneg]
      · have hslit := sub_mem_slitPlane_of_pos_of_notMem_nonnegRealRay hR₀_pos (hW₀_safe.1 1)
        have hre := (Complex.mem_slitPlane_iff.mp hslit).resolve_right (not_not.mpr hzero)
        linarith [arg_eq_zero_of_im_zero_of_re_pos hzero hre]
    simpa using h1_im_pos
  have hanti_W₀ : ∀ {R₁ R₂ : ℝ}, 0 < R₁ → R₁ < R₂ →
      (kw58MixedSumLog 0 1 2 R₂ W₀).im < (kw58MixedSumLog 0 1 2 R₁ W₀).im := fun hR₁ h12 => by
    rw [kw58MixedSumLog_im 0 1 2 (hR₁.trans h12) W₀, kw58MixedSumLog_im 0 1 2 hR₁ W₀]
    linarith [arg_sub_strictAnti_of_im_neg hW₀_im0 h12, arg_sub_strictAnti_of_im_neg hW₀_im1 h12]
  have hlo_gt : 2 * Real.pi < (kw58MixedSumLog 0 1 2 (R₀ / 2) W₀).im := by
    rw [← hR₀_im]
    exact hanti_W₀ (half_pos hR₀_pos) (half_lt_self hR₀_pos)
  have hhi_lt : (kw58MixedSumLog 0 1 2 (2 * R₀) W₀).im < 2 * Real.pi := by
    rw [← hR₀_im]
    exact hanti_W₀ hR₀_pos (by linarith)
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
  have hv_in : ∀ n, v n ∈ kw58InteriorMixed012 := fun n => by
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
          (continuousAt_kw58MixedSumLog 0 1 2 hR_pos (hv_in n).1.1)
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
  have hlim : Tendsto (fun n => kw58MixedSumLog 0 1 2 (R (φ n)) (v (φ n))) atTop
      (𝓝 (kw58MixedSumLog 0 1 2 R₁ W₀)) := by
    have h1 := (continuousAt_kw58MixedSumLog 0 1 2 hR₁_pos hW₀_safe.1).tendsto.comp hpair_lim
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

private lemma kw58Domain3_subset_kw58InteriorMixed012 : kw58Domain3 ⊆ kw58InteriorMixed012 := by
  have hbase : basePointInv3 ∈ kw58InteriorMixed012 := by
    refine ⟨basePointInv3_mem_kw58SafeOpenSet3, fun R hR him => ?_⟩
    have him0 : (kw58MixedSumLog 0 1 2 R basePointInv3).im = 0 := by
      rw [kw58MixedSumLog_im 0 1 2 hR basePointInv3]
      have h0 : ((R : ℂ) - basePointInv3 0).arg = 0 :=
        arg_eq_zero_of_im_zero_of_re_pos (by simp [basePointInv3])
          (by simp [basePointInv3]; linarith)
      have h1 : ((R : ℂ) - basePointInv3 1).arg = 0 :=
        arg_eq_zero_of_im_zero_of_re_pos (by simp [basePointInv3])
          (by simp [basePointInv3]; linarith)
      have h2 : (-basePointInv3 2).arg = 0 :=
        arg_eq_zero_of_im_zero_of_re_pos (by simp [basePointInv3]) (by simp [basePointInv3])
      rw [h0, h1, h2]
      ring
    linarith [Real.pi_pos]
  have hsub : kw58Domain3 ⊆ kw58InteriorMixed012 ∪ (kw58SafeOpenSet3 \ kw58InteriorMixed012) := by
    intro W hW
    have hsafe : W ∈ kw58SafeOpenSet3 := connectedComponentIn_subset _ _ hW
    by_cases h : W ∈ kw58InteriorMixed012
    · exact Or.inl h
    · exact Or.inr ⟨hsafe, h⟩
  have hdisj : Disjoint kw58InteriorMixed012 (kw58SafeOpenSet3 \ kw58InteriorMixed012) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
  exact isConnected_kw58Domain3.isPreconnected.subset_left_of_subset_union
    isOpen_kw58InteriorMixed012 isOpen_kw58SafeOpenSet3_diff_kw58InteriorMixed012
    hdisj hsub
    ⟨basePointInv3, mem_connectedComponentIn basePointInv3_mem_kw58SafeOpenSet3, hbase⟩

private lemma negOneVec_mem_kw58Domain3 : (fun _ : Fin 3 => (-1 : ℂ)) ∈ kw58Domain3 := by
  let S : Set (Fin 3 → ℂ) := { W | ∀ k : Fin 3, (W k).im = 0 ∧ (W k).re < 0 }
  have hS_conv : Convex ℝ S := by
    intro W₁ hW₁ W₂ hW₂ a b ha hb hab k
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re, zero_mul, add_zero,
      sub_zero]
    refine ⟨by rw [(hW₁ k).1, (hW₂ k).1]; ring, ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      linarith [(hW₂ k).2]
    · have h1 : a * (W₁ k).re < 0 := mul_neg_of_pos_of_neg ha_pos (hW₁ k).2
      have h2 : b * (W₂ k).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (hW₂ k).2.le
      linarith
  have hS_sub : S ⊆ kw58SafeOpenSet3 := by
    intro W hW
    have hcut : W ∈ invariantCutDomain3 := fun k hray => by linarith [(hW k).2, hray.2]
    refine ⟨hcut, fun R hR => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro h0; linarith [((kw58FPrimePlus_eq_zero_iff hR hcut).mp h0).1 0, (hW 0).1]
    · intro h0; linarith [((kw58FPrimeMinus_eq_zero_iff hR hcut).mp h0).1 0, (hW 0).1]
    · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 0 1 2 hR hcut).mp h0).1, (hW 0).1]
    · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 0 1 2 hR hcut).mp h0).1, (hW 0).1]
    · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 1 2 0 hR hcut).mp h0).1, (hW 1).1]
    · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 1 2 0 hR hcut).mp h0).1, (hW 1).1]
    · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 2 0 1 hR hcut).mp h0).1, (hW 2).1]
    · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 2 0 1 hR hcut).mp h0).1, (hW 2).1]
  have hbase : basePointInv3 ∈ S := fun k => by fin_cases k <;> simp [basePointInv3]
  have hneg1 : (fun _ : Fin 3 => (-1 : ℂ)) ∈ S := fun _ => by simp
  exact hS_conv.isPreconnected.subset_connectedComponentIn hbase hS_sub hneg1

private def eqDiag3 (θ : ℝ) : Fin 3 → ℂ :=
  fun _ => -Complex.exp ((θ : ℂ) * Complex.I)

private lemma eqDiag3_mem_invariantCutDomain3 {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    eqDiag3 θ ∈ invariantCutDomain3 := fun _ => by
  rw [notMem_nonnegRealRay_iff_neg_mem_slitPlane, Complex.mem_slitPlane_iff]
  dsimp [eqDiag3]
  rw [neg_neg, Complex.exp_ofReal_mul_I]
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · left
    simp
  · right
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one, neg_neg]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hθpi).ne'

private lemma kw58Poly_eqDiag3_eq_zero_iff {R θ : ℝ} (hR : 0 < R) (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) :
    kw58Poly R (eqDiag3 θ) = 0 ↔ R = Real.sqrt 3 ∧ θ = 5 * Real.pi / 6 := by
  let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hpoly : kw58Poly R (eqDiag3 θ) = 3 * u ^ 2 + 3 * (R : ℂ) * u + (R : ℂ) ^ 2 := by
    dsimp [kw58Poly, eqDiag3, u]
    ring
  have hmul : kw58Poly R (eqDiag3 θ) = 0 ↔
      3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * Complex.exp (-((θ : ℂ) * Complex.I)) = 0 := by
    rw [hpoly, Complex.exp_neg]
    have hid : 3 * u ^ 2 + 3 * (R : ℂ) * u + (R : ℂ) ^ 2 =
        u * (3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * u⁻¹) := by
      field_simp [hu_ne]
    rw [hid, mul_eq_zero, or_iff_right hu_ne]
  have him : (3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * Complex.exp (-((θ : ℂ) * Complex.I))).im =
      (3 - R ^ 2) * Real.sin θ := by
    have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [u]
    rw [hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Real.sin_neg,
      sq, Complex.mul_re]
    ring
  have hre : (3 * u + 3 * (R : ℂ) + (R : ℂ) ^ 2 * Complex.exp (-((θ : ℂ) * Complex.I))).re =
      (3 + R ^ 2) * Real.cos θ + 3 * R := by
    have hneg : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp [u]
    rw [hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Real.cos_neg,
      sq, Complex.mul_im]
    ring
  have hcos56 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    have h56 : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
    rw [h56, Real.cos_pi_sub, Real.cos_pi_div_six]
  rw [hmul, Complex.ext_iff, hre, him, Complex.zero_re, Complex.zero_im]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
  constructor
  · rintro ⟨hre0, him0⟩
    have hR2 : R ^ 2 = 3 := by
      have h0 : 3 - R ^ 2 = 0 := (mul_eq_zero.mp him0).resolve_right hsin_pos.ne'
      linarith
    have hR_eq : R = Real.sqrt 3 := by
      rw [← hR2, Real.sqrt_sq hR.le]
    have hcos_eq : Real.cos θ = Real.cos (5 * Real.pi / 6) := by
      rw [hR2, hR_eq] at hre0
      rw [hcos56]
      linarith
    have hθ_eq : θ = 5 * Real.pi / 6 :=
      Real.injOn_cos ⟨hθ0.le, hθpi.le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos_eq
    exact ⟨hR_eq, hθ_eq⟩
  · rintro ⟨rfl, rfl⟩
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [hsq3, hcos56]
    constructor <;> ring

private lemma eqDiag3_mem_kw58Domain3_iff {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    eqDiag3 θ ∈ kw58Domain3 ↔ θ < 5 * Real.pi / 6 := by
  constructor
  · intro hmem
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with h56 | hgt
    · have hcut := eqDiag3_mem_invariantCutDomain3 hθ0 hθpi
      have hsafe : eqDiag3 θ ∈ kw58SafeOpenSet3 := connectedComponentIn_subset _ _ hmem
      have hzero : kw58FPrimePlus (Real.sqrt 3) (eqDiag3 θ) = 0 := by
        rw [kw58FPrimePlus_eq_zero_iff (Real.sqrt_pos.mpr (by norm_num)) hcut]
        refine ⟨fun _ => ?_, ?_⟩
        · dsimp [eqDiag3]
          rw [Complex.exp_ofReal_mul_I]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
          exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθpi)
        · exact (kw58Poly_eqDiag3_eq_zero_iff (Real.sqrt_pos.mpr (by norm_num))
            (by linarith [Real.pi_pos]) hθpi).mpr ⟨rfl, h56.symm⟩
      exact (hsafe.2 (Real.sqrt 3) (Real.sqrt_pos.mpr (by norm_num))).1 hzero
    · have hin := kw58Domain3_subset_kw58InteriorPlus hmem
      let φ : ℝ := θ - 2 * Real.pi / 3
      have hφ_pos : 0 < φ := by dsimp [φ]; linarith [Real.pi_pos]
      have hφ_lt : φ < Real.pi / 2 := by dsimp [φ]; linarith [Real.pi_pos]
      have hφ_lt_pi : φ < Real.pi := by linarith [Real.pi_pos]
      have hsinφ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt_pi
      have hsinθ_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθpi
      let Rstar : ℝ := Real.sin (2 * Real.pi / 3) / Real.sin φ
      have hRstar_pos : 0 < Rstar :=
        div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])) hsinφ_pos
      have hsub_eq : (Rstar : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I)) =
          ((Real.sin θ / Real.sin φ : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [sub_neg_eq_add]
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
          dsimp [Rstar]
          have h23 : 2 * Real.pi / 3 = θ - φ := by dsimp [φ]; ring
          rw [h23, Real.sin_sub]
          field_simp [hsinφ_pos.ne']
          ring
        · rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, zero_mul, mul_one]
          field_simp [hsinφ_pos.ne']
      have harg_neg : (-(-Complex.exp ((θ : ℂ) * Complex.I))).arg = θ := by
        rw [neg_neg, Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hθpi.le⟩
      have harg_sub : ((Rstar : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I))).arg = φ := by
        rw [hsub_eq]
        have hr_pos : 0 < Real.sin θ / Real.sin φ := div_pos hsinθ_pos hsinφ_pos
        rw [Complex.arg_real_mul _ hr_pos, Complex.exp_ofReal_mul_I, Complex.ofReal_cos,
          Complex.ofReal_sin]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hφ_lt_pi.le⟩
      have him_eq : (kw58SumLog Rstar (eqDiag3 θ)).im = 2 * Real.pi := by
        rw [kw58SumLog_im, Fin.sum_univ_three]
        dsimp [eqDiag3]
        rw [harg_neg, harg_sub]
        dsimp [φ]
        ring
      have hnorm_sub : ‖(Rstar : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I))‖ =
          Real.sin θ / Real.sin φ := by
        rw [hsub_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_pos hsinθ_pos hsinφ_pos).le, Complex.norm_exp_ofReal_mul_I,
          mul_one]
      have hsin_lt : Real.sin θ < Real.sin φ := by
        rw [← Real.sin_pi_sub θ]
        exact Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hφ_lt.le⟩
          (by dsimp [φ]; linarith)
      have hratio_lt : Real.sin θ / Real.sin φ < 1 := (div_lt_one hsinφ_pos).mpr hsin_lt
      have hlog_neg : Real.log (Real.sin θ / Real.sin φ) < 0 :=
        Real.log_neg (div_pos hsinθ_pos hsinφ_pos) hratio_lt
      have hre_pos : 0 < (kw58SumLog Rstar (eqDiag3 θ)).re := by
        rw [kw58SumLog_re, Fin.sum_univ_three]
        dsimp [eqDiag3]
        rw [norm_neg, Complex.norm_exp_ofReal_mul_I, Real.log_one, hnorm_sub]
        linarith
      linarith [hin.2 Rstar hRstar_pos him_eq]
  · intro hlt
    have hcont : Continuous eqDiag3 := continuous_pi fun _ =>
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).neg
    have hsub : eqDiag3 '' Set.Ico 0 (5 * Real.pi / 6) ⊆ kw58SafeOpenSet3 := by
      rintro _ ⟨t, ⟨ht0, ht56⟩, rfl⟩
      have htpi : t < Real.pi := by linarith [Real.pi_pos]
      have hcut := eqDiag3_mem_invariantCutDomain3 ht0 htpi
      refine ⟨hcut, fun R hR => ?_⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · have h0im : ∀ k : Fin 3, (eqDiag3 0 k).im = 0 := fun _ => by simp [eqDiag3]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h0; linarith [((kw58FPrimePlus_eq_zero_iff hR hcut).mp h0).1 0, h0im 0]
        · intro h0; linarith [((kw58FPrimeMinus_eq_zero_iff hR hcut).mp h0).1 0, h0im 0]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 0 1 2 hR hcut).mp h0).1, h0im 0]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 0 1 2 hR hcut).mp h0).1, h0im 0]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 1 2 0 hR hcut).mp h0).1, h0im 1]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 1 2 0 hR hcut).mp h0).1, h0im 1]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 2 0 1 hR hcut).mp h0).1, h0im 2]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 2 0 1 hR hcut).mp h0).1, h0im 2]
      · have him_neg : ∀ k : Fin 3, (eqDiag3 t k).im < 0 := fun _ => by
          dsimp [eqDiag3]
          rw [Complex.exp_ofReal_mul_I]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
          exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht_pos htpi)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h0
          have hp := ((kw58FPrimePlus_eq_zero_iff hR hcut).mp h0).2
          have ht_eq := ((kw58Poly_eqDiag3_eq_zero_iff hR ht_pos htpi).mp hp).2
          linarith
        · intro h0; linarith [((kw58FPrimeMinus_eq_zero_iff hR hcut).mp h0).1 0, him_neg 0]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 0 1 2 hR hcut).mp h0).2.2.1, him_neg 2]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 0 1 2 hR hcut).mp h0).1, him_neg 0]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 1 2 0 hR hcut).mp h0).2.2.1, him_neg 0]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 1 2 0 hR hcut).mp h0).1, him_neg 1]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 2 0 1 hR hcut).mp h0).2.2.1, him_neg 1]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 2 0 1 hR hcut).mp h0).1, him_neg 2]
    have h0_eq : eqDiag3 0 = fun _ : Fin 3 => (-1 : ℂ) := by
      ext k
      simp [eqDiag3]
    have h0_dom : eqDiag3 0 ∈ kw58Domain3 := by rw [h0_eq]; exact negOneVec_mem_kw58Domain3
    have hcc : connectedComponentIn kw58SafeOpenSet3 (eqDiag3 0) = kw58Domain3 :=
      (connectedComponentIn_eq h0_dom).symm
    rw [← hcc]
    exact (isPreconnected_Ico.image eqDiag3 hcont.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩ hsub ⟨θ, ⟨hθ0, hlt⟩, rfl⟩

private lemma eqDiag3_scaled_mem_kw58Domain3_iff {r : ℝ} (hr : 0 < r) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    (fun _ : Fin 3 => -((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∈ kw58Domain3 ↔
      θ < 5 * Real.pi / 6 := by
  have heq : (fun _ : Fin 3 => -((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      fun k => (r : ℂ) * eqDiag3 θ k := by
    ext k
    dsimp [eqDiag3]
    ring
  rw [heq, ← eqDiag3_mem_kw58Domain3_iff hθ0 hθpi]
  constructor
  · intro h
    have hback := kw58Domain3_scale_invariant (inv_pos.mpr hr) h
    have hinv : (fun k : Fin 3 => ((r⁻¹ : ℝ) : ℂ) * ((r : ℂ) * eqDiag3 θ k)) = eqDiag3 θ := by
      ext k
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
    rwa [hinv] at hback
  · exact kw58Domain3_scale_invariant hr

private def mixDiag3 (θ : ℝ) : Fin 3 → ℂ :=
  ![-Complex.exp ((θ : ℂ) * Complex.I), -Complex.exp ((θ : ℂ) * Complex.I),
    -Complex.exp (-(θ : ℂ) * Complex.I)]

private lemma mixDiag3_mem_invariantCutDomain3 {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    mixDiag3 θ ∈ invariantCutDomain3 := fun k => by
  rw [notMem_nonnegRealRay_iff_neg_mem_slitPlane]
  fin_cases k
  · change -(-Complex.exp ((θ : ℂ) * Complex.I)) ∈ Complex.slitPlane
    rw [neg_neg, Complex.mem_slitPlane_iff, Complex.exp_ofReal_mul_I]
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · left; simp
    · right
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hθpi).ne'
  · change -(-Complex.exp ((θ : ℂ) * Complex.I)) ∈ Complex.slitPlane
    rw [neg_neg, Complex.mem_slitPlane_iff, Complex.exp_ofReal_mul_I]
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · left; simp
    · right
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hθpi).ne'
  · change -(-Complex.exp (-(θ : ℂ) * Complex.I)) ∈ Complex.slitPlane
    have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [neg_neg, hneg, Complex.mem_slitPlane_iff, Complex.exp_ofReal_mul_I]
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · left; simp
    · right
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one, Real.sin_neg]
      exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hpos hθpi).ne'

private lemma arccos_three_fourths_bounds :
    0 < Real.arccos (3 / 4) ∧ Real.arccos (3 / 4) < Real.pi / 3 := by
  have hcos : Real.cos (Real.arccos (3 / 4)) = 3 / 4 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hnn : 0 ≤ Real.arccos (3 / 4) := Real.arccos_nonneg _
  have hle_pi : Real.arccos (3 / 4) ≤ Real.pi := Real.arccos_le_pi _
  refine ⟨lt_of_le_of_ne hnn fun h0 => ?_, ?_⟩
  · rw [← h0, Real.cos_zero] at hcos
    norm_num at hcos
  · by_contra hge
    push Not at hge
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hle_pi hge
    rw [hcos, Real.cos_pi_div_three] at hle
    norm_num at hle

private lemma kw58MixedPoly_mixDiag3_eq_zero_iff {R θ : ℝ} (hR : 0 < R) (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) :
    kw58MixedPoly 0 1 2 R (mixDiag3 θ) = 0 ↔
      R = 1 / 2 ∧ θ = Real.pi - Real.arccos (3 / 4) := by
  let α : ℝ := Real.pi - θ
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hαpi : α < Real.pi := by dsimp [α]; linarith
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hneg_u : -Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
    have h1 : ((-α : ℝ) : ℂ) * Complex.I = (θ : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I := by
      dsimp [α]; push_cast; ring
    rw [h1, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hneg_ub : -Complex.exp (-(θ : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) := by
    have h1 : (α : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I - (θ : ℂ) * Complex.I := by
      dsimp [α]; push_cast; ring
    rw [h1, Complex.exp_sub, Complex.exp_pi_mul_I, neg_div, one_div, ← Complex.exp_neg]
    congr 2
    ring
  have hpoly : kw58MixedPoly 0 1 2 R (mixDiag3 θ) =
      Complex.exp (((-2 * α : ℝ) : ℂ) * Complex.I) -
        2 * (R : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) +
        (R : ℂ) ^ 2 + (R : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    dsimp [kw58MixedPoly, mixDiag3]
    rw [hneg_u, hneg_ub]
    have hsq : Complex.exp (((-α : ℝ) : ℂ) * Complex.I) ^ 2 =
        Complex.exp (((-2 * α : ℝ) : ℂ) * Complex.I) := by
      rw [sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (Complex.exp (((-α : ℝ) : ℂ) * Complex.I) - (R : ℂ)) *
          (Complex.exp (((-α : ℝ) : ℂ) * Complex.I) - (R : ℂ)) +
          (R : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
        = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) ^ 2 -
            2 * (R : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) + (R : ℂ) ^ 2 +
            (R : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by ring
      _ = _ := by rw [hsq]
  have him : (kw58MixedPoly 0 1 2 R (mixDiag3 θ)).im =
      Real.sin α * (3 * R - 2 * Real.cos α) := by
    rw [hpoly, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      sq, Complex.mul_re, Real.sin_neg, neg_mul, Real.sin_two_mul]
    ring
  have hre : (kw58MixedPoly 0 1 2 R (mixDiag3 θ)).re =
      (2 * Real.cos α ^ 2 - 1) - R * Real.cos α + R ^ 2 := by
    rw [hpoly, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      sq, Complex.mul_im, Real.cos_neg, neg_mul, Real.cos_two_mul]
    ring
  rw [Complex.ext_iff, hre, him, Complex.zero_re, Complex.zero_im]
  have hcos_ac : Real.cos (Real.arccos (3 / 4)) = 3 / 4 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  constructor
  · rintro ⟨hre0, him0⟩
    have h3R : 3 * R = 2 * Real.cos α := by
      have h0 : 3 * R - 2 * Real.cos α = 0 := (mul_eq_zero.mp him0).resolve_left hsinα_pos.ne'
      linarith
    have hcos_pos : 0 < Real.cos α := by linarith
    have hcos_sq : Real.cos α ^ 2 = (3 / 4 : ℝ) ^ 2 := by nlinarith
    have hcos_eq : Real.cos α = Real.cos (Real.arccos (3 / 4)) := by
      rw [hcos_ac]
      nlinarith
    have hα_eq : α = Real.arccos (3 / 4) :=
      Real.injOn_cos ⟨hα0.le, hαpi.le⟩
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hcos_eq
    have hR_eq : R = 1 / 2 := by rw [hα_eq, hcos_ac] at h3R; linarith
    exact ⟨hR_eq, by dsimp [α] at hα_eq; linarith⟩
  · rintro ⟨rfl, hθ_eq⟩
    have hα_eq : α = Real.arccos (3 / 4) := by dsimp [α]; linarith
    rw [hα_eq, hcos_ac]
    constructor <;> ring

private lemma mixDiag3_mem_kw58Domain3_iff {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ < Real.pi) :
    mixDiag3 θ ∈ kw58Domain3 ↔ θ < Real.pi - Real.arccos (3 / 4) := by
  have hac := arccos_three_fourths_bounds
  have hcos_ac : Real.cos (Real.arccos (3 / 4)) = 3 / 4 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  constructor
  · intro hmem
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hcrit | hgt
    · have hcut := mixDiag3_mem_invariantCutDomain3 hθ0 hθpi
      have hsafe : mixDiag3 θ ∈ kw58SafeOpenSet3 := connectedComponentIn_subset _ _ hmem
      have hθ_pos : 0 < θ := by linarith [hac.2, Real.pi_pos]
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθpi
      have hzero : kw58MixedPlus 0 1 2 (1 / 2) (mixDiag3 θ) = 0 := by
        rw [kw58MixedPlus_eq_zero_iff 0 1 2 (by norm_num) hcut]
        refine ⟨?_, ?_, ?_, ?_⟩
        · change (-Complex.exp ((θ : ℂ) * Complex.I)).im < 0
          rw [Complex.neg_im, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
          linarith
        · change (-Complex.exp ((θ : ℂ) * Complex.I)).im < 0
          rw [Complex.neg_im, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
          linarith
        · change 0 < (-Complex.exp (-(θ : ℂ) * Complex.I)).im
          have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hneg, Complex.neg_im, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one, Real.sin_neg]
          linarith
        · exact (kw58MixedPoly_mixDiag3_eq_zero_iff (by norm_num) hθ_pos hθpi).mpr
            ⟨rfl, hcrit.symm⟩
      exact (hsafe.2 (1 / 2) (by norm_num)).2.2.1 hzero
    · have hin := kw58Domain3_subset_kw58InteriorMixed012 hmem
      let α : ℝ := Real.pi - θ
      have hα_pos : 0 < α := by dsimp [α]; linarith
      have hα_lt : α < Real.arccos (3 / 4) := by dsimp [α]; linarith
      have hα_lt_pi : α < Real.pi := by linarith [hac.2, Real.pi_pos]
      have hcos_gt : 3 / 4 < Real.cos α := by
        rw [← hcos_ac]
        exact Real.strictAntiOn_cos ⟨hα_pos.le, hα_lt_pi.le⟩
          ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hα_lt
      let Rstar : ℝ := 2 * Real.cos α - 1
      have hRstar_pos : 0 < Rstar := by dsimp [Rstar]; linarith
      have hsin_half_pos : 0 < Real.sin (α / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (half_pos hα_pos) (by linarith)
      have hsub_eq : (Rstar : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I)) =
          ((2 * Real.sin (α / 2) : ℝ) : ℂ) *
            Complex.exp ((((Real.pi + α) / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [sub_neg_eq_add]
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
          have hθ_eq : θ = Real.pi - α := by dsimp [α]; ring
          have hpa : (Real.pi + α) / 2 = α / 2 + Real.pi / 2 := by ring
          have h2a : α = 2 * (α / 2) := by ring
          rw [hθ_eq, Real.cos_pi_sub, hpa, Real.cos_add_pi_div_two]
          have hcos2 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
            conv_lhs => rw [h2a]
            rw [Real.cos_two_mul]
            linarith [Real.sin_sq_add_cos_sq (α / 2)]
          dsimp [Rstar]
          linarith
        · rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, zero_mul, mul_one]
          have hθ_eq : θ = Real.pi - α := by dsimp [α]; ring
          have hpa : (Real.pi + α) / 2 = α / 2 + Real.pi / 2 := by ring
          have h2a : α = 2 * (α / 2) := by ring
          rw [hθ_eq, Real.sin_pi_sub, hpa, Real.sin_add_pi_div_two]
          conv_lhs => rw [h2a]
          rw [Real.sin_two_mul]
      have harg_sub : ((Rstar : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I))).arg =
          (Real.pi + α) / 2 := by
        rw [hsub_eq, Complex.arg_real_mul _ (by positivity), Complex.exp_ofReal_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith⟩
      have harg_2 : (-(-Complex.exp (-(θ : ℂ) * Complex.I))).arg = -θ := by
        have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [neg_neg, hneg, Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [Real.pi_pos]⟩
      have him_eq : (kw58MixedSumLog 0 1 2 Rstar (mixDiag3 θ)).im = 2 * Real.pi := by
        rw [kw58MixedSumLog_im 0 1 2 hRstar_pos (mixDiag3 θ)]
        change ((Rstar : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I))).arg +
          ((Rstar : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I))).arg -
          (-(-Complex.exp (-(θ : ℂ) * Complex.I))).arg = 2 * Real.pi
        rw [harg_sub, harg_2]
        dsimp [α]
        ring
      have hnorm_sub : ‖(Rstar : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I))‖ =
          2 * Real.sin (α / 2) := by
        rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hnorm_2 : ‖-Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
        have hneg : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_neg, hneg, Complex.norm_exp_ofReal_mul_I]
      have hsq_lt : (2 * Real.sin (α / 2)) ^ 2 < Rstar := by
        have h2a : α = 2 * (α / 2) := by ring
        have hcos2 : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
          conv_lhs => rw [h2a]
          rw [Real.cos_two_mul]
          linarith [Real.sin_sq_add_cos_sq (α / 2)]
        dsimp [Rstar]
        linarith
      have hre_neg : (kw58MixedSumLog 0 1 2 Rstar (mixDiag3 θ)).re < 0 := by
        rw [kw58MixedSumLog_re hRstar_pos (mixDiag3 θ)]
        change Real.log ‖(Rstar : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I))‖ +
          Real.log ‖(Rstar : ℂ) - (-Complex.exp ((θ : ℂ) * Complex.I))‖ -
          Real.log ‖-Complex.exp (-(θ : ℂ) * Complex.I)‖ - Real.log Rstar < 0
        rw [hnorm_sub, hnorm_2, Real.log_one, sub_zero]
        have h2log : Real.log (2 * Real.sin (α / 2)) + Real.log (2 * Real.sin (α / 2)) =
            Real.log ((2 * Real.sin (α / 2)) ^ 2) := by
          rw [sq, ← Real.log_mul (by positivity) (by positivity)]
        rw [h2log]
        linarith [Real.log_lt_log (by positivity) hsq_lt]
      linarith [hin.2 Rstar hRstar_pos him_eq]
  · intro hlt
    have hcont : Continuous mixDiag3 := by
      refine continuous_pi fun k => ?_
      fin_cases k
      · exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).neg
      · exact (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).neg
      · exact (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.neg.mul continuous_const)).neg
    have hsub : mixDiag3 '' Set.Ico 0 (Real.pi - Real.arccos (3 / 4)) ⊆ kw58SafeOpenSet3 := by
      rintro _ ⟨t, ⟨ht0, ht_lt⟩, rfl⟩
      have htpi : t < Real.pi := by linarith [hac.1]
      have hcut := mixDiag3_mem_invariantCutDomain3 ht0 htpi
      refine ⟨hcut, fun R hR => ?_⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · have h0im : ∀ k : Fin 3, (mixDiag3 0 k).im = 0 :=
          fun k => by fin_cases k <;> simp [mixDiag3]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h0; linarith [((kw58FPrimePlus_eq_zero_iff hR hcut).mp h0).1 0, h0im 0]
        · intro h0; linarith [((kw58FPrimeMinus_eq_zero_iff hR hcut).mp h0).1 0, h0im 0]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 0 1 2 hR hcut).mp h0).1, h0im 0]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 0 1 2 hR hcut).mp h0).1, h0im 0]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 1 2 0 hR hcut).mp h0).1, h0im 1]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 1 2 0 hR hcut).mp h0).1, h0im 1]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 2 0 1 hR hcut).mp h0).1, h0im 2]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 2 0 1 hR hcut).mp h0).1, h0im 2]
      · have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos htpi
        have him0 : (mixDiag3 t 0).im < 0 := by
          change (-Complex.exp ((t : ℂ) * Complex.I)).im < 0
          rw [Complex.neg_im, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
          linarith
        have him1 : (mixDiag3 t 1).im < 0 := him0
        have him2 : 0 < (mixDiag3 t 2).im := by
          change 0 < (-Complex.exp (-(t : ℂ) * Complex.I)).im
          have hneg : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [hneg, Complex.neg_im, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one, Real.sin_neg]
          linarith
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h0; linarith [((kw58FPrimePlus_eq_zero_iff hR hcut).mp h0).1 2]
        · intro h0; linarith [((kw58FPrimeMinus_eq_zero_iff hR hcut).mp h0).1 0]
        · intro h0
          have hp := ((kw58MixedPlus_eq_zero_iff 0 1 2 hR hcut).mp h0).2.2.2
          have ht_eq := ((kw58MixedPoly_mixDiag3_eq_zero_iff hR ht_pos htpi).mp hp).2
          linarith
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 0 1 2 hR hcut).mp h0).1]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 1 2 0 hR hcut).mp h0).2.1]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 1 2 0 hR hcut).mp h0).1]
        · intro h0; linarith [((kw58MixedPlus_eq_zero_iff 2 0 1 hR hcut).mp h0).1]
        · intro h0; linarith [((kw58MixedMinus_eq_zero_iff 2 0 1 hR hcut).mp h0).2.1]
    have h0_eq : mixDiag3 0 = fun _ : Fin 3 => (-1 : ℂ) := by
      ext k
      fin_cases k <;> simp [mixDiag3]
    have h0_dom : mixDiag3 0 ∈ kw58Domain3 := by rw [h0_eq]; exact negOneVec_mem_kw58Domain3
    have hcc : connectedComponentIn kw58SafeOpenSet3 (mixDiag3 0) = kw58Domain3 :=
      (connectedComponentIn_eq h0_dom).symm
    rw [← hcc]
    exact (isPreconnected_Ico.image mixDiag3 hcont.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, by linarith [hac.2, Real.pi_pos]⟩, rfl⟩ hsub ⟨θ, ⟨hθ0, hlt⟩, rfl⟩

private lemma kw58Domain3_ssubset_invariantCutDomain3 :
    kw58Domain3 ⊂ invariantCutDomain3 := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨kw58Domain3_subset_invariantCutDomain3, fun heq => ?_⟩
  have hmem_cut : eqDiag3 (5 * Real.pi / 6) ∈ invariantCutDomain3 :=
    eqDiag3_mem_invariantCutDomain3 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [← heq] at hmem_cut
  have hlt := (eqDiag3_mem_kw58Domain3_iff (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])).mp hmem_cut
  exact lt_irrefl _ hlt

private lemma holomorphicExtensionC_subset_kw58Domain3_of_subset {D Ω : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_base : basePointInv3 ∈ D) (hD_sub : D ⊆ kw58SafeOpenSet3)
    (hΩ : IsHolomorphicExtensionDomainC D Ω) : Ω ⊆ kw58Domain3 := by
  have hD_cut : D ⊆ invariantCutDomain3 := hD_sub.trans fun _ h => h.1
  have hΩ_cut : Ω ⊆ invariantCutDomain3 :=
    holomorphicExtensionC_subset_invariantCutDomain3_of_subset hD_open ⟨basePointInv3, hD_base⟩
      hD_cut hΩ
  have hΩ_safe : Ω ⊆ kw58SafeOpenSet3 := by
    intro W hW
    refine ⟨hΩ_cut hW, fun R hR => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact holomorphicExtensionC_ne_zero_of_ne_zero hD_open ⟨basePointInv3, hD_base⟩ hΩ
        ((kw58FPrimePlus_differentiableOn hR).mono hΩ_cut)
        (fun W' hW' => ((hD_sub hW').2 R hR).1) W hW
    · exact holomorphicExtensionC_ne_zero_of_ne_zero hD_open ⟨basePointInv3, hD_base⟩ hΩ
        ((kw58FPrimeMinus_differentiableOn hR).mono hΩ_cut)
        (fun W' hW' => ((hD_sub hW').2 R hR).2.1) W hW
    · exact holomorphicExtensionC_ne_zero_of_ne_zero hD_open ⟨basePointInv3, hD_base⟩ hΩ
        ((kw58MixedPlus_differentiableOn 0 1 2 hR).mono hΩ_cut)
        (fun W' hW' => ((hD_sub hW').2 R hR).2.2.1) W hW
    · exact holomorphicExtensionC_ne_zero_of_ne_zero hD_open ⟨basePointInv3, hD_base⟩ hΩ
        ((kw58MixedMinus_differentiableOn 0 1 2 hR).mono hΩ_cut)
        (fun W' hW' => ((hD_sub hW').2 R hR).2.2.2.1) W hW
    · exact holomorphicExtensionC_ne_zero_of_ne_zero hD_open ⟨basePointInv3, hD_base⟩ hΩ
        ((kw58MixedPlus_differentiableOn 1 2 0 hR).mono hΩ_cut)
        (fun W' hW' => ((hD_sub hW').2 R hR).2.2.2.2.1) W hW
    · exact holomorphicExtensionC_ne_zero_of_ne_zero hD_open ⟨basePointInv3, hD_base⟩ hΩ
        ((kw58MixedMinus_differentiableOn 1 2 0 hR).mono hΩ_cut)
        (fun W' hW' => ((hD_sub hW').2 R hR).2.2.2.2.2.1) W hW
    · exact holomorphicExtensionC_ne_zero_of_ne_zero hD_open ⟨basePointInv3, hD_base⟩ hΩ
        ((kw58MixedPlus_differentiableOn 2 0 1 hR).mono hΩ_cut)
        (fun W' hW' => ((hD_sub hW').2 R hR).2.2.2.2.2.2.1) W hW
    · exact holomorphicExtensionC_ne_zero_of_ne_zero hD_open ⟨basePointInv3, hD_base⟩ hΩ
        ((kw58MixedMinus_differentiableOn 2 0 1 hR).mono hΩ_cut)
        (fun W' hW' => ((hD_sub hW').2 R hR).2.2.2.2.2.2.2) W hW
  exact hΩ.2.1.isPreconnected.subset_connectedComponentIn (hΩ.2.2.1 hD_base) hΩ_safe

theorem isDomainOfHolomorphyC_kw58Domain3 : IsDomainOfHolomorphyC kw58Domain3 :=
  ⟨isOpen_kw58Domain3, isConnected_kw58Domain3, fun _ hΩ =>
    Set.Subset.antisymm
      (holomorphicExtensionC_subset_kw58Domain3_of_subset isOpen_kw58Domain3
        (mem_connectedComponentIn basePointInv3_mem_kw58SafeOpenSet3)
        (connectedComponentIn_subset kw58SafeOpenSet3 basePointInv3) hΩ)
      hΩ.2.2.1⟩

theorem holomorphicExtensionC_invariantPermutedTube3_subset_kw58Domain3
    {Ω : Set (Fin 3 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω) :
    Ω ⊆ kw58Domain3 :=
  holomorphicExtensionC_subset_kw58Domain3_of_subset isOpen_invariantPermutedTube3
    basePointInv3_mem_invariantPermutedTube3 invariantPermutedTube3_subset_kw58SafeOpenSet3 hΩ

private lemma cfg_holomorphicExtension_pullback_ne_zero {Ω : Set (Fin 3 → Fin 4 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomain (permutedExtendedTube 3) Ω)
    (hΩ_cut : Ω ⊆ pairwiseCutDomain 3) {P : (Fin 3 → ℂ) → ℂ}
    (hP_diff : DifferentiableOn ℂ P invariantCutDomain3)
    (hP_ne : ∀ W ∈ invariantPermutedTube3, P W ≠ 0) :
    ∀ z ∈ Ω, P (invariantMap3 z) ≠ 0 := by
  let Q : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => P (invariantMap3 z)
  have hQ_diff : DifferentiableOn ℂ Q Ω :=
    hP_diff.comp differentiable_invariantMap3.differentiableOn
      fun z hz => (mem_pairwiseCutDomain_three_iff z).mp (hΩ_cut hz)
  have hQ_ne : ∀ z ∈ permutedExtendedTube 3, Q z ≠ 0 := fun z hz => hP_ne _ ⟨z, hz, rfl⟩
  let f : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => (Q z)⁻¹
  have hf_diff : DifferentiableOn ℂ f (permutedExtendedTube 3) :=
    (hQ_diff.mono hΩ.2.2.1).inv hQ_ne
  obtain ⟨F, hF_diff, hF_eq⟩ := hΩ.2.2.2 f hf_diff
  have heq_on : Set.EqOn (fun z => F z * Q z) (fun _ => (1 : ℂ)) Ω := by
    refine differentiableOn_eqOn_of_isPreconnected hΩ.1 hΩ.2.1.isPreconnected
      (hF_diff.mul hQ_diff) (differentiableOn_const 1) (isOpen_permutedExtendedTube 3) hΩ.2.2.1
      (isConnected_permutedExtendedTube 3).nonempty fun z hz => ?_
    rw [hF_eq hz]
    exact inv_mul_cancel₀ (hQ_ne z hz)
  intro z hz hQz
  have h1 : F z * Q z = 1 := heq_on hz
  dsimp only [Q] at h1
  rw [hQz, mul_zero] at h1
  exact zero_ne_one h1

theorem holomorphicExtension_permutedExtendedTube_subset_preimage_kw58Domain3
    {Ω : Set (Fin 3 → Fin 4 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomain (permutedExtendedTube 3) Ω) :
    Ω ⊆ invariantMap3 ⁻¹' kw58Domain3 := by
  have hΩ_cut : Ω ⊆ pairwiseCutDomain 3 :=
    holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain 3 hΩ
  have himg_safe : invariantMap3 '' Ω ⊆ kw58SafeOpenSet3 := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(mem_pairwiseCutDomain_three_iff z).mp (hΩ_cut hz), fun R hR => ?_⟩
    exact ⟨cfg_holomorphicExtension_pullback_ne_zero hΩ hΩ_cut (kw58FPrimePlus_differentiableOn hR)
        (fun W hW => kw58FPrimePlus_ne_zero_of_mem_invariantPermutedTube3 hR hW) z hz,
      cfg_holomorphicExtension_pullback_ne_zero hΩ hΩ_cut (kw58FPrimeMinus_differentiableOn hR)
        (fun W hW => kw58FPrimeMinus_ne_zero_of_mem_invariantPermutedTube3 hR hW) z hz,
      cfg_holomorphicExtension_pullback_ne_zero hΩ hΩ_cut
        (kw58MixedPlus_differentiableOn 0 1 2 hR)
        (fun W hW => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) z hz,
      cfg_holomorphicExtension_pullback_ne_zero hΩ hΩ_cut
        (kw58MixedMinus_differentiableOn 0 1 2 hR)
        (fun W hW => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) z hz,
      cfg_holomorphicExtension_pullback_ne_zero hΩ hΩ_cut
        (kw58MixedPlus_differentiableOn 1 2 0 hR)
        (fun W hW => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) z hz,
      cfg_holomorphicExtension_pullback_ne_zero hΩ hΩ_cut
        (kw58MixedMinus_differentiableOn 1 2 0 hR)
        (fun W hW => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) z hz,
      cfg_holomorphicExtension_pullback_ne_zero hΩ hΩ_cut
        (kw58MixedPlus_differentiableOn 2 0 1 hR)
        (fun W hW => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) z hz,
      cfg_holomorphicExtension_pullback_ne_zero hΩ hΩ_cut
        (kw58MixedMinus_differentiableOn 2 0 1 hR)
        (fun W hW => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) z hz⟩
  have hbase_img : basePointInv3 ∈ invariantMap3 '' Ω := by
    obtain ⟨z₀, hz₀_pet, hz₀_eq⟩ := basePointInv3_mem_invariantPermutedTube3
    exact ⟨z₀, hΩ.2.2.1 hz₀_pet, hz₀_eq⟩
  have himg_pre : IsPreconnected (invariantMap3 '' Ω) :=
    hΩ.2.1.isPreconnected.image invariantMap3 continuous_invariantMap3.continuousOn
  intro z hz
  exact himg_pre.subset_connectedComponentIn hbase_img himg_safe ⟨z, hz, rfl⟩

private lemma riemannExtension_three_proj_mem_pairwiseCutDomain
    (E : RiemannHolomorphicExtension (permutedExtendedTube 3)) (p : E.domain.carrier) :
    E.domain.proj p ∈ pairwiseCutDomain 3 := by
  obtain ⟨φ, _, _⟩ := sheafEnvelope_isUniversal 3 E
  have h := (track1B_of_universal 3 (sheafEnvelope 3) (sheafEnvelope_isUniversal 3)).1 (φ.toFun p)
  rwa [φ.proj_comp p] at h

private lemma riemannExtension_three_pullback_ne_zero
    (E : RiemannHolomorphicExtension (permutedExtendedTube 3))
    {P : (Fin 3 → ℂ) → ℂ} (hP_diff : DifferentiableOn ℂ P invariantCutDomain3)
    (hP_ne : ∀ W ∈ invariantPermutedTube3, P W ≠ 0) :
    ∀ p : E.domain.carrier, P (invariantMap3 (E.domain.proj p)) ≠ 0 := by
  let Q : Cfg 3 → ℂ := fun z => P (invariantMap3 z)
  have hcut_open : IsOpen (pairwiseCutDomain 3) := by
    rw [pairwiseCutDomain_three_eq_preimage_invariantCutDomain3]
    exact isOpen_invariantCutDomain3.preimage continuous_invariantMap3
  have hQ_diff : DifferentiableOn ℂ Q (pairwiseCutDomain 3) :=
    hP_diff.comp differentiable_invariantMap3.differentiableOn
      fun z hz => (mem_pairwiseCutDomain_three_iff z).mp hz
  have hQ_an : AnalyticOnNhd ℂ Q (pairwiseCutDomain 3) :=
    analyticOnNhd_of_differentiableOn_cfg hcut_open hQ_diff
  have hQ_ne : ∀ z ∈ permutedExtendedTube 3, Q z ≠ 0 := fun z hz => hP_ne _ ⟨z, hz, rfl⟩
  let f : Cfg 3 → ℂ := fun z => (Q z)⁻¹
  have hf_diff : DifferentiableOn ℂ f (permutedExtendedTube 3) :=
    (hQ_diff.mono (permutedExtendedTube_subset_pairwiseCutDomain 3)).inv hQ_ne
  obtain ⟨F, hF_hol, hF_eq⟩ := E.extends_all f hf_diff
  let G : E.domain.carrier → ℂ := fun q => Q (E.domain.proj q) * F q - 1
  have hG_hol : IsHolomorphicOnRiemannDomain E.domain G := by
    refine isHolomorphicOnRiemannDomain_sub ?_ (isHolomorphicOnRiemannDomain_const E.domain 1)
    let := E.domain.top
    intro q
    obtain ⟨U, hU, hqU, g, hg, heq⟩ := hF_hol q
    have hQ_at : AnalyticAt ℂ Q (E.domain.proj q) :=
      hQ_an (E.domain.proj q) (riemannExtension_three_proj_mem_pairwiseCutDomain E q)
    refine ⟨U, hU, hqU, fun z => Q z * g z, hQ_at.mul hg, fun r hr => ?_⟩
    exact congrArg (Q (E.domain.proj r) * ·) (heq hr)
  have hG_zero : ∀ z : permutedExtendedTube 3,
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

theorem riemannHolomorphicExtension_three_invariantMap3_mem_kw58Domain3
    (E : RiemannHolomorphicExtension (permutedExtendedTube 3)) (p : E.domain.carrier) :
    invariantMap3 (E.domain.proj p) ∈ kw58Domain3 := by
  let := E.domain.top
  let := E.domain.conn
  let ψ : E.domain.carrier → Fin 3 → ℂ := fun q => invariantMap3 (E.domain.proj q)
  have hψ_cont : Continuous ψ :=
    continuous_invariantMap3.comp E.domain.isLocalHomeomorph.continuous
  have hψ_safe : ψ '' Set.univ ⊆ kw58SafeOpenSet3 := by
    rintro _ ⟨q, _, rfl⟩
    refine ⟨(mem_pairwiseCutDomain_three_iff _).mp
        (riemannExtension_three_proj_mem_pairwiseCutDomain E q), fun R hR => ?_⟩
    exact ⟨riemannExtension_three_pullback_ne_zero E (kw58FPrimePlus_differentiableOn hR)
        (fun W hW => kw58FPrimePlus_ne_zero_of_mem_invariantPermutedTube3 hR hW) q,
      riemannExtension_three_pullback_ne_zero E (kw58FPrimeMinus_differentiableOn hR)
        (fun W hW => kw58FPrimeMinus_ne_zero_of_mem_invariantPermutedTube3 hR hW) q,
      riemannExtension_three_pullback_ne_zero E (kw58MixedPlus_differentiableOn 0 1 2 hR)
        (fun W hW => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q,
      riemannExtension_three_pullback_ne_zero E (kw58MixedMinus_differentiableOn 0 1 2 hR)
        (fun W hW => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q,
      riemannExtension_three_pullback_ne_zero E (kw58MixedPlus_differentiableOn 1 2 0 hR)
        (fun W hW => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q,
      riemannExtension_three_pullback_ne_zero E (kw58MixedMinus_differentiableOn 1 2 0 hR)
        (fun W hW => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q,
      riemannExtension_three_pullback_ne_zero E (kw58MixedPlus_differentiableOn 2 0 1 hR)
        (fun W hW => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q,
      riemannExtension_three_pullback_ne_zero E (kw58MixedMinus_differentiableOn 2 0 1 hR)
        (fun W hW => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hW) q⟩
  have hbase_mem : basePointInv3 ∈ ψ '' Set.univ := by
    obtain ⟨z₀, hz₀_pet, hz₀_eq⟩ := basePointInv3_mem_invariantPermutedTube3
    refine ⟨E.embed ⟨z₀, hz₀_pet⟩, Set.mem_univ _, ?_⟩
    dsimp [ψ]
    rw [E.proj_embed ⟨z₀, hz₀_pet⟩]
    exact hz₀_eq
  exact (isPreconnected_univ.image ψ hψ_cont.continuousOn).subset_connectedComponentIn
    hbase_mem hψ_safe ⟨p, Set.mem_univ p, rfl⟩

theorem m2_track4_exactKW58Outer :
    IsDomainOfHolomorphyC kw58Domain3 ∧
    kw58Domain3 ⊂ invariantCutDomain3 ∧
    invariantPermutedTube3 ⊆ kw58Domain3 ∧
    kwBoundaryUnion3 ⊆ kw58Domain3 ∧
    (∀ (π : Equiv.Perm (Fin 3)), ∀ W ∈ kw58Domain3, permInv3 π W ∈ kw58Domain3) ∧
    (∀ Ω : Set (Fin 3 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω → Ω ⊆ kw58Domain3) ∧
    (∀ r : ℝ, 0 < r → ∀ θ : ℝ, 0 ≤ θ → θ < Real.pi →
      ((fun _ : Fin 3 => -((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∈ kw58Domain3 ↔
        θ < 5 * Real.pi / 6)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ < Real.pi →
      ((![-Complex.exp ((θ : ℂ) * Complex.I), -Complex.exp ((θ : ℂ) * Complex.I),
          -Complex.exp (-(θ : ℂ) * Complex.I)] : Fin 3 → ℂ) ∈ kw58Domain3 ↔
        θ < Real.pi - Real.arccos (3 / 4))) ∧
    (∀ Ω : Set (Fin 3 → Fin 4 → ℂ),
      IsHolomorphicExtensionDomain (permutedExtendedTube 3) Ω →
        Ω ⊆ invariantMap3 ⁻¹' kw58Domain3) ∧
    (∀ E : RiemannHolomorphicExtension (permutedExtendedTube 3),
      ∀ p : E.domain.carrier, invariantMap3 (E.domain.proj p) ∈ kw58Domain3) :=
  ⟨isDomainOfHolomorphyC_kw58Domain3,
    kw58Domain3_ssubset_invariantCutDomain3,
    invariantPermutedTube3_subset_kw58Domain3,
    kwBoundaryUnion3_subset_kw58Domain3,
    fun π _ hW => kw58Domain3_perm_invariant π hW,
    fun _ hΩ => holomorphicExtensionC_invariantPermutedTube3_subset_kw58Domain3 hΩ,
    fun _ hr _ hθ0 hθpi => eqDiag3_scaled_mem_kw58Domain3_iff hr hθ0 hθpi,
    fun _ hθ0 hθpi => mixDiag3_mem_kw58Domain3_iff hθ0 hθpi,
    fun _ hΩ => holomorphicExtension_permutedExtendedTube_subset_preimage_kw58Domain3 hΩ,
    fun E p => riemannHolomorphicExtension_three_invariantMap3_mem_kw58Domain3 E p⟩

end

end QFT
