import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars

open scoped Topology BigOperators
open Filter

namespace QFT

noncomputable section

def O_ppm_KW58 : Set (Fin 3 → ℂ) :=
  { W ∈ kw58ExplicitSet3 | (W 0).im < 0 ∧ (W 1).im < 0 ∧ 0 < (W 2).im }

def O_ppm_eq : Set (Fin 3 → ℂ) :=
  { W ∈ O_ppm_KW58 | cutArg (W 0) + cutArg (W 1) - cutArg (W 2) = 2 * Real.pi }

def O_ppm_strict : Set (Fin 3 → ℂ) :=
  { W ∈ O_ppm_KW58 | 2 * Real.pi < cutArg (W 0) + cutArg (W 1) - cutArg (W 2) }

def leftShift3 (s : ℝ) (W : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k => if k = 2 then W 2 else W k - (s : ℂ)

lemma leftShift3_zero (W : Fin 3 → ℂ) : leftShift3 0 W = W := by
  ext k
  dsimp [leftShift3]
  split_ifs with hk
  · rw [hk]
  · simp

lemma leftShift3_add (s t : ℝ) (W : Fin 3 → ℂ) :
    leftShift3 s (leftShift3 t W) = leftShift3 (s + t) W := by
  ext k
  dsimp [leftShift3]
  split_ifs with hk
  · rfl
  · push_cast; ring

lemma continuous_leftShift3_eval (W : Fin 3 → ℂ) :
    Continuous fun s : ℝ => leftShift3 s W := by
  refine continuous_pi fun k => ?_
  dsimp [leftShift3]
  split_ifs
  · exact continuous_const
  · exact continuous_const.sub Complex.continuous_ofReal

lemma isOpen_O_ppm_KW58 : IsOpen O_ppm_KW58 := by
  have h0 : IsOpen { W : Fin 3 → ℂ | (W 0).im < 0 } :=
    isOpen_Iio.preimage (Complex.continuous_im.comp (continuous_apply 0))
  have h1 : IsOpen { W : Fin 3 → ℂ | (W 1).im < 0 } :=
    isOpen_Iio.preimage (Complex.continuous_im.comp (continuous_apply 1))
  have h2 : IsOpen { W : Fin 3 → ℂ | 0 < (W 2).im } :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 2))
  exact isOpen_kw58ExplicitSet3.inter (h0.inter (h1.inter h2))

private lemma O_ppm_KW58_sub_cut : O_ppm_KW58 ⊆ invariantCutDomain3 :=
  fun _ hW => hW.1.1

private lemma continuousOn_cutArg_coord (k : Fin 3) :
    ContinuousOn (fun W : Fin 3 → ℂ => cutArg (W k)) invariantCutDomain3 :=
  fun W hW => (ContinuousAt.comp (g := cutArg) (f := fun p : Fin 3 → ℂ => p k)
    (continuousAt_cutArg (hW k)) ((continuous_apply k).continuousAt (x := W))).continuousWithinAt

private lemma isOpen_O_ppm_strict : IsOpen O_ppm_strict := by
  have hc : ContinuousOn (fun W : Fin 3 → ℂ =>
      cutArg (W 0) + cutArg (W 1) - cutArg (W 2)) O_ppm_KW58 :=
    ((continuousOn_cutArg_coord 0).add (continuousOn_cutArg_coord 1)).sub
      (continuousOn_cutArg_coord 2) |>.mono O_ppm_KW58_sub_cut
  exact hc.isOpen_inter_preimage isOpen_O_ppm_KW58 isOpen_Ioi

lemma cutArg_pos_of_im_neg {w : ℂ} (hw : w.im < 0) :
    cutArg w ∈ Set.Ioo 0 Real.pi := by
  have hnot : w ∉ nonnegRealRay := fun ⟨him, _⟩ => by linarith
  have hlt := (cutArg_mem_Ioo hnot).2
  have hne : -w ≠ 0 := neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay hnot)
  have him : (-w).im = ‖-w‖ * Real.sin (cutArg w) := by
    have h := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I (-w))
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    exact h.symm
  have hneg_im : 0 < (-w).im := by simp [hw]
  have hsin : 0 < Real.sin (cutArg w) :=
    pos_of_mul_pos_right (by linarith) (norm_pos_iff.mpr hne).le
  have hnn : 0 ≤ cutArg w := by
    have hgt_pi : -Real.pi < cutArg w := Complex.neg_pi_lt_arg (-w)
    by_contra hlt0
    push Not at hlt0
    have hsn : Real.sin (-(cutArg w)) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt0) (by linarith)
    rw [Real.sin_neg] at hsn
    linarith
  have hne0 : cutArg w ≠ 0 := fun h => by rw [h, Real.sin_zero] at hsin; exact lt_irrefl 0 hsin
  exact ⟨lt_of_le_of_ne hnn hne0.symm, hlt⟩

lemma cutArg_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    cutArg w ∈ Set.Ioo (-Real.pi) 0 := by
  have hnot : w ∉ nonnegRealRay := fun ⟨him, _⟩ => by linarith
  have hgt := (cutArg_mem_Ioo hnot).1
  have hneg : (-w).im < 0 := by simp [hw]
  exact ⟨hgt, Complex.arg_neg_iff.mpr hneg⟩

private lemma cutArg_sub_real_le {w : ℂ} (hw : w.im < 0) {s : ℝ} (hs : 0 ≤ s) :
    cutArg (w - (s : ℂ)) ≤ cutArg w := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · have hws_im : (w - (s : ℂ)).im < 0 := by simpa using hw
    have h1 := cutArg_pos_of_im_neg hw
    have h2 := cutArg_pos_of_im_neg hws_im
    have hnot1 : w ∉ nonnegRealRay := fun ⟨him, _⟩ => by linarith
    have hnot2 : w - (s : ℂ) ∉ nonnegRealRay := fun ⟨him, _⟩ => by linarith
    have ha_ne : -w ≠ 0 := neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay hnot1)
    have hb_ne : -(w - (s : ℂ)) ≠ 0 := neg_ne_zero.mpr (ne_zero_of_notMem_nonnegRealRay hnot2)
    have hsin : 0 < Real.sin (cutArg w - cutArg (w - (s : ℂ))) := by
      rw [Real.sin_sub]
      have hca1 : Real.cos (cutArg w) = (-w).re / ‖-w‖ := Complex.cos_arg ha_ne
      have hsa1 : Real.sin (cutArg w) = (-w).im / ‖-w‖ := Complex.sin_arg (-w)
      have hca2 : Real.cos (cutArg (w - (s : ℂ))) = (-(w - (s : ℂ))).re / ‖-(w - (s : ℂ))‖ :=
        Complex.cos_arg hb_ne
      have hsa2 : Real.sin (cutArg (w - (s : ℂ))) = (-(w - (s : ℂ))).im / ‖-(w - (s : ℂ))‖ :=
        Complex.sin_arg (-(w - (s : ℂ)))
      dsimp [cutArg] at hca1 hsa1 hca2 hsa2 ⊢
      rw [hca1, hsa1, hca2, hsa2]
      have hna : 0 < ‖-w‖ := norm_pos_iff.mpr ha_ne
      have hnb : 0 < ‖-(w - (s : ℂ))‖ := norm_pos_iff.mpr hb_ne
      have hnum : (-w).im * (-(w - (s : ℂ))).re - (-w).re * (-(w - (s : ℂ))).im =
          s * (-w.im) := by
        simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im] at hnum ⊢
      have hdiv : (-w.im / ‖-w‖) * (-(w.re - s) / ‖-(w - (s : ℂ))‖) -
          (-w.re / ‖-w‖) * (-(w.im - 0) / ‖-(w - (s : ℂ))‖) =
          (s * (-w.im)) / (‖-w‖ * ‖-(w - (s : ℂ))‖) := by
        rw [← hnum]
        field_simp [hna.ne', hnb.ne']
      rw [hdiv]
      exact div_pos (mul_pos hs_pos (neg_pos.mpr hw)) (mul_pos hna hnb)
    by_contra hlt
    push Not at hlt
    have hneg : 0 < cutArg (w - (s : ℂ)) - cutArg w := sub_pos.mpr hlt
    have hlt_pi : cutArg (w - (s : ℂ)) - cutArg w < Real.pi := by linarith [h1.1, h2.2]
    have hs_pos' : 0 < Real.sin (cutArg (w - (s : ℂ)) - cutArg w) :=
      Real.sin_pos_of_pos_of_lt_pi hneg hlt_pi
    have hs_eq : Real.sin (cutArg (w - (s : ℂ)) - cutArg w) =
        -Real.sin (cutArg w - cutArg (w - (s : ℂ))) := by
      rw [← neg_sub (cutArg w), Real.sin_neg]
    linarith

private lemma cutArg_lt_pi_div_two_of_re_lt {w : ℂ} (hre : w.re < 0) :
    cutArg w < Real.pi / 2 := by
  dsimp [cutArg]
  rw [Complex.arg_lt_pi_div_two_iff]
  left
  simpa using neg_pos.mpr hre

private lemma mem_invExpMap3_ballX_of_cutArg {W : Fin 3 → ℂ} (hcut : W ∈ invariantCutDomain3)
    (hball : (fun k => cutArg (W k)) ∈ ballXBase3) :
    W ∈ invExpMap3 '' TubeDomain ballXBase3 := by
  refine ⟨invLogMap3 W, ?_, invExpMap3_invLogMap3 hcut⟩
  change (fun k => (Complex.log (-W k)).im) ∈ ballXBase3
  have him : (fun k => (Complex.log (-W k)).im) = fun k => cutArg (W k) := by
    ext k
    exact Complex.log_im (-W k)
  rw [him]
  exact hball

lemma mem_m5D1Domain3_of_ballX_cutArg {W : Fin 3 → ℂ} (hcut : W ∈ invariantCutDomain3)
    (hball : (fun k => cutArg (W k)) ∈ ballXBase3) : W ∈ m5D1Domain3 :=
  Or.inr (mem_invExpMap3_ballX_of_cutArg hcut hball)

lemma O_ppm_KW58_mem_ballX_iff {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_KW58) :
    (fun k => cutArg (W k)) ∈ ballXBase3 ↔
      cutArg (W 0) + cutArg (W 1) - cutArg (W 2) < 2 * Real.pi := by
  have h0 := cutArg_pos_of_im_neg hW.2.1
  have h1 := cutArg_pos_of_im_neg hW.2.2.1
  have h2 := cutArg_neg_of_im_pos hW.2.2.2
  have hsum : |cutArg (W 0)| + |cutArg (W 1)| + |cutArg (W 2)| =
      cutArg (W 0) + cutArg (W 1) - cutArg (W 2) := by
    rw [abs_of_pos h0.1, abs_of_pos h1.1, abs_of_neg h2.2]
    ring
  constructor
  · intro hb
    linarith [hb.2]
  · intro hlt
    refine ⟨fun k => abs_lt.mpr (cutArg_mem_Ioo (hW.1.1 k)), ?_⟩
    change |cutArg (W 0)| + |cutArg (W 1)| + |cutArg (W 2)| < 2 * Real.pi
    rw [hsum]
    exact hlt

private lemma leftShift3_mem_ballX_of_mem_ballX {W : Fin 3 → ℂ}
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : W 2 ∉ nonnegRealRay)
    (hball : (fun k => cutArg (W k)) ∈ ballXBase3) {s : ℝ} (hs : 0 ≤ s) :
    (fun k => cutArg (leftShift3 s W k)) ∈ ballXBase3 := by
  have hcut' : leftShift3 s W ∈ invariantCutDomain3 := fun k => by
    fin_cases k
    · exact fun ⟨him, _⟩ => by simp [leftShift3] at him; linarith
    · exact fun ⟨him, _⟩ => by simp [leftShift3] at him; linarith
    · exact h2
  refine ⟨fun k => abs_lt.mpr (cutArg_mem_Ioo (hcut' k)), ?_⟩
  have h0s : 0 < cutArg (W 0 - (s : ℂ)) :=
    (cutArg_pos_of_im_neg (by simpa using h0)).1
  have h1s : 0 < cutArg (W 1 - (s : ℂ)) :=
    (cutArg_pos_of_im_neg (by simpa using h1)).1
  have h0_pos : 0 < cutArg (W 0) := (cutArg_pos_of_im_neg h0).1
  have h1_pos : 0 < cutArg (W 1) := (cutArg_pos_of_im_neg h1).1
  have hl0 : cutArg (W 0 - (s : ℂ)) ≤ cutArg (W 0) := cutArg_sub_real_le h0 hs
  have hl1 : cutArg (W 1 - (s : ℂ)) ≤ cutArg (W 1) := cutArg_sub_real_le h1 hs
  change |cutArg (W 0 - (s : ℂ))| + |cutArg (W 1 - (s : ℂ))| + |cutArg (W 2)| < 2 * Real.pi
  rw [abs_of_pos h0s, abs_of_pos h1s]
  have hb2 := hball.2
  rw [abs_of_pos h0_pos, abs_of_pos h1_pos] at hb2
  linarith

lemma leftShift3_mem_ballX_of_large {W : Fin 3 → ℂ}
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : W 2 ∉ nonnegRealRay)
    {s : ℝ} (hs0 : (W 0).re < s) (hs1 : (W 1).re < s) :
    leftShift3 s W ∈ invExpMap3 '' TubeDomain ballXBase3 := by
  have hcut : leftShift3 s W ∈ invariantCutDomain3 := fun k => by
    fin_cases k
    · exact fun ⟨him, _⟩ => by simp [leftShift3] at him; linarith
    · exact fun ⟨him, _⟩ => by simp [leftShift3] at him; linarith
    · exact h2
  refine mem_invExpMap3_ballX_of_cutArg hcut ⟨fun k => abs_lt.mpr (cutArg_mem_Ioo (hcut k)), ?_⟩
  have ha0 : cutArg (W 0 - (s : ℂ)) < Real.pi / 2 :=
    cutArg_lt_pi_div_two_of_re_lt (by simp; linarith)
  have ha1 : cutArg (W 1 - (s : ℂ)) < Real.pi / 2 :=
    cutArg_lt_pi_div_two_of_re_lt (by simp; linarith)
  have ha0_pos : 0 < cutArg (W 0 - (s : ℂ)) :=
    (cutArg_pos_of_im_neg (by simpa using h0)).1
  have ha1_pos : 0 < cutArg (W 1 - (s : ℂ)) :=
    (cutArg_pos_of_im_neg (by simpa using h1)).1
  have ha2 : |cutArg (W 2)| < Real.pi := abs_lt.mpr (cutArg_mem_Ioo h2)
  change |cutArg (W 0 - (s : ℂ))| + |cutArg (W 1 - (s : ℂ))| + |cutArg (W 2)| < 2 * Real.pi
  rw [abs_of_pos ha0_pos, abs_of_pos ha1_pos]
  linarith

lemma mem_kw58ExplicitSet3_of_O_ppm {W : Fin 3 → ℂ} (hcut : W ∈ invariantCutDomain3)
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : 0 < (W 2).im)
    (h_mix : ∀ R : ℝ, 0 < R → (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi →
      0 < (kw58MixedSumLog 0 1 2 R W).re) :
    W ∈ kw58ExplicitSet3 := by
  refine ⟨hcut, fun R hR him => ?_, fun R hR him => ?_, h_mix, fun R hR him => ?_,
    fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_⟩
  · linarith [kw58SumLog_im_lt_two_pi_of_not_all_im_neg hcut (fun h => by linarith [h 2]) hR]
  · linarith [kw58SumLog_im_gt_neg_two_pi_of_not_all_im_pos hcut (fun h => by linarith [h 0]) hR]
  · linarith [kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 0 1 2 hcut
      (fun h => by linarith [h.1]) hR]
  · linarith [kw58MixedSumLog_im_lt_two_pi_of_not_octant 1 2 0 hcut
      (fun h => by linarith [h.2.1]) hR]
  · linarith [kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 1 2 0 hcut
      (fun h => by linarith [h.2.2]) hR]
  · linarith [kw58MixedSumLog_im_lt_two_pi_of_not_octant 2 0 1 hcut
      (fun h => by linarith [h.1]) hR]
  · linarith [kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 2 0 1 hcut
      (fun h => by linarith [h.2.2]) hR]

lemma leftShift3_mem_O_ppm_KW58 {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_KW58)
    {s : ℝ} (hs : 0 ≤ s) : leftShift3 s W ∈ O_ppm_KW58 := by
  have him0 : (leftShift3 s W 0).im < 0 := by simpa [leftShift3] using hW.2.1
  have him1 : (leftShift3 s W 1).im < 0 := by simpa [leftShift3] using hW.2.2.1
  have him2 : 0 < (leftShift3 s W 2).im := by simpa [leftShift3] using hW.2.2.2
  have hcut : leftShift3 s W ∈ invariantCutDomain3 := fun k ⟨him, _⟩ => by
    fin_cases k <;> simp [leftShift3] at him <;> linarith [hW.2.1, hW.2.2.1, hW.2.2.2]
  refine ⟨mem_kw58ExplicitSet3_of_O_ppm hcut him0 him1 him2 (fun R hR him => ?_),
    him0, him1, him2⟩
  have hRs : 0 < R + s := by linarith
  have h0_eq : (R : ℂ) - leftShift3 s W 0 = ((R + s : ℝ) : ℂ) - W 0 := by
    dsimp [leftShift3]; push_cast; ring
  have h1_eq : (R : ℂ) - leftShift3 s W 1 = ((R + s : ℝ) : ℂ) - W 1 := by
    dsimp [leftShift3]; push_cast; ring
  have h2_eq : -leftShift3 s W 2 = -W 2 := rfl
  have him_W : (kw58MixedSumLog 0 1 2 (R + s) W).im = 2 * Real.pi := by
    rw [kw58MixedSumLog_im 0 1 2 hRs W, ← h0_eq, ← h1_eq, ← h2_eq,
      ← kw58MixedSumLog_im 0 1 2 hR (leftShift3 s W)]
    exact him
  have hre_W := hW.1.2.2.2.1 (R + s) hRs him_W
  rw [kw58MixedSumLog_re 0 1 2 hR (leftShift3 s W), h0_eq, h1_eq]
  rw [kw58MixedSumLog_re 0 1 2 hRs W] at hre_W
  have hlog : Real.log R ≤ Real.log (R + s) := Real.log_le_log hR (by linarith)
  have hnorm2 : ‖leftShift3 s W 2‖ = ‖W 2‖ := rfl
  rw [hnorm2]
  linarith

private lemma quadCrit_algebra (t₁ t₂ : ℂ) :
    (-(t₁ + t₂)).im = -(t₁.im + t₂.im) ∧
    (t₁ * t₂).im ^ 2 - (-(t₁ + t₂)).re * (-(t₁ + t₂)).im * (t₁ * t₂).im +
      (t₁ * t₂).re * (-(t₁ + t₂)).im ^ 2 =
      -(t₁.im * t₂.im) * ((t₁.re - t₂.re) ^ 2 + (t₁.im + t₂.im) ^ 2) := by
  have hp_re : (-(t₁ + t₂)).re = -(t₁.re + t₂.re) := by simp
  have hp_im : (-(t₁ + t₂)).im = -(t₁.im + t₂.im) := by simp
  have hq_re : (t₁ * t₂).re = t₁.re * t₂.re - t₁.im * t₂.im := Complex.mul_re t₁ t₂
  have hq_im : (t₁ * t₂).im = t₁.re * t₂.im + t₁.im * t₂.re := Complex.mul_im t₁ t₂
  rw [hp_re, hp_im, hq_re, hq_im]
  exact ⟨rfl, by ring⟩

def quadCritVal (A B C : ℂ) : ℝ :=
  let p := (A + B - C) / A
  let q := B / A
  q.im ^ 2 - p.re * p.im * q.im + q.re * p.im ^ 2

private lemma quadRoots_im_neg_of_quadCrit {A B C : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hp_pos : 0 < ((A + B - C) / A).im) (hq_neg : quadCritVal A B C < 0) :
    ∃ t₁ t₂ : ℂ, t₁ ≠ 0 ∧ t₂ ≠ 0 ∧ t₁ + t₂ = (C - A - B) / A ∧ t₁ * t₂ = B / A ∧
      t₁.im < 0 ∧ t₂.im < 0 := by
  let p : ℂ := (A + B - C) / A
  let q : ℂ := B / A
  obtain ⟨d, hd⟩ := IsAlgClosed.isSquare (p ^ 2 - 4 * q)
  let t₁ : ℂ := (-p + d) / 2
  let t₂ : ℂ := (-p - d) / 2
  have hsum : t₁ + t₂ = (C - A - B) / A := by
    have hp_neg : -p = (C - A - B) / A := by dsimp [p]; ring
    rw [← hp_neg]
    dsimp [t₁, t₂]
    ring
  have hprod : t₁ * t₂ = B / A := by
    have hq_eq : q = B / A := rfl
    rw [← hq_eq]
    dsimp [t₁, t₂]
    calc ((-p + d) / 2) * ((-p - d) / 2) = (p ^ 2 - d * d) / 4 := by ring
      _ = (p ^ 2 - (p ^ 2 - 4 * q)) / 4 := by rw [← hd]
      _ = q := by ring
  have hprod_q : t₁ * t₂ = q := hprod
  have hq_ne : q ≠ 0 := div_ne_zero hB hA
  have ht1_ne : t₁ ≠ 0 := fun h => hq_ne (by rw [← hprod_q, h, zero_mul])
  have ht2_ne : t₂ ≠ 0 := fun h => hq_ne (by rw [← hprod_q, h, mul_zero])
  have halg := quadCrit_algebra t₁ t₂
  have hp_eq : -(t₁ + t₂) = p := by rw [hsum]; dsimp [p]; ring
  rw [hp_eq, hprod_q] at halg
  have hsum_neg : t₁.im + t₂.im < 0 := by linarith [halg.1, hp_pos]
  have hprod_pos : 0 < t₁.im * t₂.im := by
    have hneg : -(t₁.im * t₂.im) * ((t₁.re - t₂.re) ^ 2 + (t₁.im + t₂.im) ^ 2) < 0 := by
      rw [← halg.2]
      exact hq_neg
    have hsq_pos : 0 < (t₁.re - t₂.re) ^ 2 + (t₁.im + t₂.im) ^ 2 := by
      have h1 : 0 ≤ (t₁.re - t₂.re) ^ 2 := sq_nonneg _
      have h2 : 0 < (t₁.im + t₂.im) ^ 2 := sq_pos_of_neg hsum_neg
      linarith
    nlinarith
  have ht1_neg : t₁.im < 0 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with h0 | hpos
    · rw [← h0, zero_mul] at hprod_pos; exact lt_irrefl 0 hprod_pos
    · have ht2_pos : 0 < t₂.im := pos_of_mul_pos_right hprod_pos hpos.le
      linarith
  have ht2_neg : t₂.im < 0 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with h0 | hpos
    · rw [← h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
    · have ht1_pos : 0 < t₁.im := pos_of_mul_pos_left hprod_pos hpos.le
      linarith
  exact ⟨t₁, t₂, ht1_ne, ht2_ne, hsum, hprod, ht1_neg, ht2_neg⟩

private lemma arg_mul_sub_two_pi {A B : ℂ} (hA : A.im < 0) (hB : 0 < B.im)
    {t₁ t₂ : ℂ} (ht1 : t₁.im < 0) (ht2 : t₂.im < 0) (hprod : t₁ * t₂ = B / A) :
    t₁.arg + t₂.arg = B.arg - A.arg - 2 * Real.pi := by
  have ht1_rng : t₁.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg t₁, Complex.arg_neg_iff.mpr ht1⟩
  have ht2_rng : t₂.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg t₂, Complex.arg_neg_iff.mpr ht2⟩
  have hA_rng : A.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg A, Complex.arg_neg_iff.mpr hA⟩
  have hB_ne : B ≠ 0 := fun h => by rw [h, Complex.zero_im] at hB; exact lt_irrefl 0 hB
  have hA_ne : A ≠ 0 := fun h => by rw [h, Complex.zero_im] at hA; exact lt_irrefl 0 hA
  have ht1_ne : t₁ ≠ 0 := fun h => by rw [h, Complex.zero_im] at ht1; exact lt_irrefl 0 ht1
  have ht2_ne : t₂ ≠ 0 := fun h => by rw [h, Complex.zero_im] at ht2; exact lt_irrefl 0 ht2
  have hB_rng : B.arg ∈ Set.Ioo 0 Real.pi := by
    have h1 : B ∈ Complex.slitPlane := Or.inr hB.ne'
    have hlt := lt_of_le_of_ne (Complex.arg_le_pi B) (Complex.slitPlane_arg_ne_pi h1)
    have hpos : 0 < B.arg := by
      by_contra hle; push Not at hle
      rcases lt_or_eq_of_le hle with hn | hz
      · exact not_lt_of_gt hB (Complex.arg_neg_iff.mp hn)
      · exact hB.ne' (Complex.arg_eq_zero_iff.mp hz).2
    exact ⟨hpos, hlt⟩
  have hexp_eq : Complex.exp (((t₁.arg + t₂.arg : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((B.arg - A.arg - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    have h1 : (‖t₁‖ : ℂ) * (‖t₂‖ : ℂ) *
        Complex.exp (((t₁.arg + t₂.arg : ℝ) : ℂ) * Complex.I) = t₁ * t₂ := by
      calc (‖t₁‖ : ℂ) * (‖t₂‖ : ℂ) * Complex.exp (((t₁.arg + t₂.arg : ℝ) : ℂ) * Complex.I)
          = ((‖t₁‖ : ℂ) * Complex.exp ((t₁.arg : ℂ) * Complex.I)) *
              ((‖t₂‖ : ℂ) * Complex.exp ((t₂.arg : ℂ) * Complex.I)) := by
            push_cast; rw [add_mul, Complex.exp_add]; ring
        _ = t₁ * t₂ := by
            rw [Complex.norm_mul_exp_arg_mul_I t₁, Complex.norm_mul_exp_arg_mul_I t₂]
    have h2 : ((‖B‖ / ‖A‖ : ℝ) : ℂ) *
        Complex.exp (((B.arg - A.arg - 2 * Real.pi : ℝ) : ℂ) * Complex.I) = B / A := by
      have hex : Complex.exp (((B.arg - A.arg - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((B.arg : ℂ) * Complex.I) / Complex.exp ((A.arg : ℂ) * Complex.I) := by
        have hsplit : ((B.arg - A.arg - 2 * Real.pi : ℝ) : ℂ) * Complex.I =
            ((B.arg : ℂ) * Complex.I - (A.arg : ℂ) * Complex.I) - 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [hsplit, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, Complex.exp_sub]
      rw [hex]
      push_cast
      calc ((‖B‖ : ℂ) / (‖A‖ : ℂ)) *
            (Complex.exp ((B.arg : ℂ) * Complex.I) / Complex.exp ((A.arg : ℂ) * Complex.I))
          = ((‖B‖ : ℂ) * Complex.exp ((B.arg : ℂ) * Complex.I)) /
              ((‖A‖ : ℂ) * Complex.exp ((A.arg : ℂ) * Complex.I)) := by ring
        _ = B / A := by
            rw [Complex.norm_mul_exp_arg_mul_I B, Complex.norm_mul_exp_arg_mul_I A]
    have hnorm_eq : ‖t₁‖ * ‖t₂‖ = ‖B‖ / ‖A‖ := by
      rw [← norm_mul, hprod, norm_div]
    have hnorm_pos : (0 : ℂ) ≠ ((‖t₁‖ * ‖t₂‖ : ℝ) : ℂ) := by
      rw [ne_eq, eq_comm, Complex.ofReal_eq_zero]
      exact (mul_pos (norm_pos_iff.mpr ht1_ne) (norm_pos_iff.mpr ht2_ne)).ne'
    have hmul_eq : ((‖t₁‖ * ‖t₂‖ : ℝ) : ℂ) *
        Complex.exp (((t₁.arg + t₂.arg : ℝ) : ℂ) * Complex.I) =
        ((‖t₁‖ * ‖t₂‖ : ℝ) : ℂ) *
        Complex.exp (((B.arg - A.arg - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      calc ((‖t₁‖ * ‖t₂‖ : ℝ) : ℂ) *
            Complex.exp (((t₁.arg + t₂.arg : ℝ) : ℂ) * Complex.I)
          = (‖t₁‖ : ℂ) * (‖t₂‖ : ℂ) *
              Complex.exp (((t₁.arg + t₂.arg : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        _ = t₁ * t₂ := h1
        _ = B / A := hprod
        _ = ((‖B‖ / ‖A‖ : ℝ) : ℂ) *
              Complex.exp (((B.arg - A.arg - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := h2.symm
        _ = ((‖t₁‖ * ‖t₂‖ : ℝ) : ℂ) *
              Complex.exp (((B.arg - A.arg - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
            rw [hnorm_eq]
    exact mul_left_cancel₀ hnorm_pos.symm hmul_eq
  have hdiff := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  rcases hdiff with ⟨k, hk⟩
  have hre_k : t₁.arg + t₂.arg = (B.arg - A.arg - 2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by
    have hk' := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.intCast_im, Complex.intCast_re,
      mul_zero, add_zero, zero_add, mul_one, Complex.re_ofNat, Complex.im_ofNat] at hk'
    linarith
  have hk_zero : k = 0 := by
    have hlt1 : -(2 * Real.pi) < t₁.arg + t₂.arg := by linarith [ht1_rng.1, ht2_rng.1]
    have hlt2 : t₁.arg + t₂.arg < 0 := by linarith [ht1_rng.2, ht2_rng.2]
    have hba1 : -(2 * Real.pi) < B.arg - A.arg - 2 * Real.pi := by
      linarith [hB_rng.1, hA_rng.2]
    have hba2 : B.arg - A.arg - 2 * Real.pi < 0 := by
      linarith [hB_rng.2, hA_rng.1]
    have h1 : -(1 : ℝ) < (k : ℝ) := by
      nlinarith [Real.pi_pos]
    have h2 : (k : ℝ) < 1 := by
      nlinarith [Real.pi_pos]
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
    have hk2 : k < 1 := by exact_mod_cast h2
    omega
  rw [hk_zero, Int.cast_zero, zero_mul, add_zero] at hre_k
  exact hre_k

private lemma cutArg_eq_pi_add_arg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    cutArg w = Real.pi + w.arg := by
  have hw_ne : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  have harg : w.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg w, Complex.arg_neg_iff.mpr hw⟩
  have hpi : Real.pi + w.arg ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [harg.1], by linarith [harg.2]⟩
  have heq : -w = (‖w‖ : ℂ) * Complex.exp (((Real.pi + w.arg : ℝ) : ℂ) * Complex.I) := by
    have h1 : Complex.exp (((Real.pi + w.arg : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((w.arg : ℂ) * Complex.I) := by
      have hsplit : ((Real.pi + w.arg : ℝ) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I + (w.arg : ℂ) * Complex.I := by push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [h1, mul_neg, Complex.norm_mul_exp_arg_mul_I w]
  dsimp [cutArg]
  rw [heq, Complex.arg_mul (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hw_ne).ne')
    (Complex.exp_ne_zero _)]
  · rw [Complex.arg_ofReal_of_nonneg (norm_nonneg w), zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hpi.1, Real.pi_pos], hpi.2.le⟩
  · rw [Complex.arg_ofReal_of_nonneg (norm_nonneg w), zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [hpi.1, Real.pi_pos], hpi.2.le⟩]
    exact ⟨by linarith [hpi.1, Real.pi_pos], hpi.2.le⟩

lemma mem_invariantPermutedTube3_of_perm_quadCrit (π : Equiv.Perm (Fin 3))
    {W : Fin 3 → ℂ} (h0 : (permInv3 π W 0).im < 0) (h1 : 0 < (permInv3 π W 1).im)
    (hp_pos : 0 < ((permInv3 π W 0 + permInv3 π W 1 - permInv3 π W 2) /
      permInv3 π W 0).im)
    (hq_neg : quadCritVal (permInv3 π W 0) (permInv3 π W 1) (permInv3 π W 2) < 0) :
    W ∈ invariantPermutedTube3 := by
  let W' := permInv3 π W
  have h0' : (W' 0).im < 0 := h0
  have h1' : 0 < (W' 1).im := h1
  have hW'0_ne : W' 0 ≠ 0 := fun h => by rw [h, Complex.zero_im] at h0'; exact lt_irrefl 0 h0'
  have hW'1_ne : W' 1 ≠ 0 := fun h => by rw [h, Complex.zero_im] at h1'; exact lt_irrefl 0 h1'
  have hW'0_not : W' 0 ∉ nonnegRealRay := fun ⟨him, _⟩ => by linarith
  have hW'1_not : W' 1 ∉ nonnegRealRay := fun ⟨him, _⟩ => by linarith
  obtain ⟨t₁, t₂, ht1_ne, ht2_ne, hsum, hprod, ht1_neg, ht2_neg⟩ :=
    quadRoots_im_neg_of_quadCrit hW'0_ne hW'1_ne hp_pos hq_neg
  have ht1_rng : t₁.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg t₁, Complex.arg_neg_iff.mpr ht1_neg⟩
  have ht2_rng : t₂.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg t₂, Complex.arg_neg_iff.mpr ht2_neg⟩
  have hlo1 : max 0 t₁.arg < min Real.pi (Real.pi + t₁.arg) := by
    rw [max_eq_left ht1_rng.2.le]
    exact lt_min Real.pi_pos (by linarith [ht1_rng.1])
  have hlo2 : max 0 t₂.arg < min Real.pi (Real.pi + t₂.arg) := by
    rw [max_eq_left ht2_rng.2.le]
    exact lt_min Real.pi_pos (by linarith [ht2_rng.1])
  have hca0 := cutArg_pos_of_im_neg h0
  have hA0_lo : max 0 t₁.arg + max 0 t₂.arg < Real.pi - cutArg (W' 0) := by
    rw [max_eq_left ht1_rng.2.le, max_eq_left ht2_rng.2.le, add_zero]
    linarith [hca0.2]
  have hsum_arg := arg_mul_sub_two_pi h0 h1 ht1_neg ht2_neg hprod
  have hW'1_arg : 0 < (W' 1).arg := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hn | hz
    · exact not_lt_of_gt h1 (Complex.arg_neg_iff.mp hn)
    · exact h1.ne' (Complex.arg_eq_zero_iff.mp hz).2
  have hA0_hi : Real.pi - cutArg (W' 0) <
      min Real.pi (Real.pi + t₁.arg) + min Real.pi (Real.pi + t₂.arg) := by
    rw [min_eq_right (by linarith [ht1_rng.2] : Real.pi + t₁.arg ≤ Real.pi),
      min_eq_right (by linarith [ht2_rng.2] : Real.pi + t₂.arg ≤ Real.pi)]
    have hca_eq : cutArg (W' 0) = Real.pi + (W' 0).arg := cutArg_eq_pi_add_arg_of_im_neg h0
    linarith
  exact mem_invariantPermutedTube3_of_perm_quadRoots π hW'0_not hW'1_not ht1_ne ht2_ne
    hsum hprod hlo1 hlo2 hA0_lo hA0_hi

private lemma cutArg_prod_im_neg {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0)
    (hab : (a * b).im < 0) : cutArg (a * b) = Real.pi + a.arg + b.arg := by
  have ha_rng : a.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg a, Complex.arg_neg_iff.mpr ha⟩
  have hb_rng : b.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg b, Complex.arg_neg_iff.mpr hb⟩
  have ha_ne : a ≠ 0 := fun h => by rw [h, Complex.zero_im] at ha; exact lt_irrefl 0 ha
  have hb_ne : b ≠ 0 := fun h => by rw [h, Complex.zero_im] at hb; exact lt_irrefl 0 hb
  have hab_im_eq : (a * b).im = ‖a‖ * ‖b‖ * Real.sin (a.arg + b.arg) := by
    have h := congrArg Complex.im (by
      calc a * b = ((‖a‖ : ℂ) * Complex.exp ((a.arg : ℂ) * Complex.I)) *
            ((‖b‖ : ℂ) * Complex.exp ((b.arg : ℂ) * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
        _ = ((‖a‖ * ‖b‖ : ℝ) : ℂ) * Complex.exp (((a.arg + b.arg : ℝ) : ℂ) * Complex.I) := by
            push_cast; rw [add_mul, Complex.exp_add]; ring)
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    exact h
  have hsin_neg : Real.sin (a.arg + b.arg) < 0 := by
    have hnorm : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha_ne) (norm_pos_iff.mpr hb_ne)
    rw [hab_im_eq] at hab
    exact (mul_neg_iff.mp hab).resolve_right
      (by rintro ⟨h1, _⟩; exact absurd hnorm (not_lt.mpr h1.le)) |>.2
  have hab_gt : -Real.pi < a.arg + b.arg := by
    by_contra hle
    push Not at hle
    have h1 : 0 ≤ -(a.arg + b.arg) - Real.pi := by linarith
    have h2 : -(a.arg + b.arg) - Real.pi ≤ Real.pi := by linarith [ha_rng.1, hb_rng.1]
    have hsn : 0 ≤ Real.sin (-(a.arg + b.arg) - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    have heq : Real.sin (a.arg + b.arg) = Real.sin (-(a.arg + b.arg) - Real.pi) := by
      have hs1 : -(a.arg + b.arg) - Real.pi = -(a.arg + b.arg + Real.pi) := by ring
      rw [hs1, Real.sin_neg, Real.sin_add_pi, neg_neg]
    linarith
  have hpi : Real.pi + a.arg + b.arg ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith, by linarith [ha_rng.2, hb_rng.2]⟩
  rw [cutArg_eq_pi_add_arg_of_im_neg hab]
  have hsum_arg : (a * b).arg = a.arg + b.arg := by
    rw [Complex.arg_mul ha_ne hb_ne ⟨hab_gt, by linarith [ha_rng.2, hb_rng.2]⟩]
  linarith

private lemma cutArg_prod_im_pos {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0)
    (hab : 0 < (a * b).im) : cutArg (a * b) = Real.pi + a.arg + b.arg := by
  have ha_rng : a.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg a, Complex.arg_neg_iff.mpr ha⟩
  have hb_rng : b.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg b, Complex.arg_neg_iff.mpr hb⟩
  have ha_ne : a ≠ 0 := fun h => by rw [h, Complex.zero_im] at ha; exact lt_irrefl 0 ha
  have hb_ne : b ≠ 0 := fun h => by rw [h, Complex.zero_im] at hb; exact lt_irrefl 0 hb
  have hab_im_eq : (a * b).im = ‖a‖ * ‖b‖ * Real.sin (a.arg + b.arg) := by
    have h := congrArg Complex.im (by
      calc a * b = ((‖a‖ : ℂ) * Complex.exp ((a.arg : ℂ) * Complex.I)) *
            ((‖b‖ : ℂ) * Complex.exp ((b.arg : ℂ) * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
        _ = ((‖a‖ * ‖b‖ : ℝ) : ℂ) * Complex.exp (((a.arg + b.arg : ℝ) : ℂ) * Complex.I) := by
            push_cast; rw [add_mul, Complex.exp_add]; ring)
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    exact h
  have hsin_pos : 0 < Real.sin (a.arg + b.arg) := by
    have hnorm : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha_ne) (norm_pos_iff.mpr hb_ne)
    rw [hab_im_eq] at hab
    exact pos_of_mul_pos_right hab hnorm.le
  have hab_lt : a.arg + b.arg < -Real.pi := by
    by_contra hge
    push Not at hge
    have h1 : 0 ≤ -(a.arg + b.arg) := by linarith [ha_rng.2, hb_rng.2]
    have h2 : -(a.arg + b.arg) ≤ Real.pi := by linarith
    have hsn : 0 ≤ Real.sin (-(a.arg + b.arg)) := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    rw [Real.sin_neg] at hsn
    linarith
  have hpi : Real.pi + a.arg + b.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨by linarith [ha_rng.1, hb_rng.1], by linarith⟩
  have heq : -(a * b) = ((‖a‖ * ‖b‖ : ℝ) : ℂ) *
      Complex.exp (((Real.pi + a.arg + b.arg : ℝ) : ℂ) * Complex.I) := by
    have h1 : Complex.exp (((Real.pi + a.arg + b.arg : ℝ) : ℂ) * Complex.I) =
        -Complex.exp (((a.arg + b.arg : ℝ) : ℂ) * Complex.I) := by
      have hsplit : ((Real.pi + a.arg + b.arg : ℝ) : ℂ) * Complex.I =
          (Real.pi : ℂ) * Complex.I + ((a.arg + b.arg : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rw [h1, mul_neg]
    congr 1
    calc a * b = ((‖a‖ : ℂ) * Complex.exp ((a.arg : ℂ) * Complex.I)) *
          ((‖b‖ : ℂ) * Complex.exp ((b.arg : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
      _ = ((‖a‖ * ‖b‖ : ℝ) : ℂ) * Complex.exp (((a.arg + b.arg : ℝ) : ℂ) * Complex.I) := by
          push_cast; rw [add_mul, Complex.exp_add]; ring
  have hnorm_pos : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha_ne) (norm_pos_iff.mpr hb_ne)
  dsimp [cutArg]
  rw [heq, Complex.arg_mul (Complex.ofReal_ne_zero.mpr hnorm_pos.ne') (Complex.exp_ne_zero _)]
  · rw [Complex.arg_ofReal_of_nonneg hnorm_pos.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨hpi.1, by linarith [hpi.2, Real.pi_pos]⟩
  · rw [Complex.arg_ofReal_of_nonneg hnorm_pos.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨hpi.1, by linarith [hpi.2, Real.pi_pos]⟩]
    exact ⟨hpi.1, by linarith [hpi.2, Real.pi_pos]⟩

private lemma arg_add_ge_min_of_im_neg {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0) :
    min a.arg b.arg ≤ (a + b).arg := by
  have ha_rng : a.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg a, Complex.arg_neg_iff.mpr ha⟩
  have hb_rng : b.arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg b, Complex.arg_neg_iff.mpr hb⟩
  have hab_im : (a + b).im < 0 := by rw [Complex.add_im]; linarith
  have hab_rng : (a + b).arg ∈ Set.Ioo (-Real.pi) 0 :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr hab_im⟩
  have h_le : ∀ x y : ℂ, x.im < 0 → y.im < 0 → x.arg ≤ y.arg → x.arg ≤ (x + y).arg := by
    intro x y hx hy hxy
    have hx_rng : x.arg ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg x, Complex.arg_neg_iff.mpr hx⟩
    have hy_rng : y.arg ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg y, Complex.arg_neg_iff.mpr hy⟩
    have hxy_im : (x + y).im < 0 := by rw [Complex.add_im]; linarith
    have hxy_rng : (x + y).arg ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr hxy_im⟩
    have hx_ne : x ≠ 0 := fun h => by rw [h, Complex.zero_im] at hx; exact lt_irrefl 0 hx
    have hy_ne : y ≠ 0 := fun h => by rw [h, Complex.zero_im] at hy; exact lt_irrefl 0 hy
    have hxy_ne : x + y ≠ 0 := fun h => by
      rw [h, Complex.zero_im] at hxy_im; exact lt_irrefl 0 hxy_im
    let rot : ℂ := Complex.exp (((-x.arg : ℝ) : ℂ) * Complex.I)
    have hrot_x : rot * x = (‖x‖ : ℂ) := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I x]
      calc rot * ((‖x‖ : ℂ) * Complex.exp ((x.arg : ℂ) * Complex.I))
          = (‖x‖ : ℂ) * (rot * Complex.exp ((x.arg : ℂ) * Complex.I)) := by ring
        _ = (‖x‖ : ℂ) := by
            dsimp [rot]; rw [← Complex.exp_add]
            have hz : ((-x.arg : ℝ) : ℂ) * Complex.I + (x.arg : ℂ) * Complex.I = 0 := by
              push_cast; ring
            rw [hz, Complex.exp_zero, mul_one]
    have hrot_y_im : 0 ≤ (rot * y).im := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I y]
      have h1 : rot * ((‖y‖ : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I)) =
          (‖y‖ : ℂ) * Complex.exp (((y.arg - x.arg : ℝ) : ℂ) * Complex.I) := by
        dsimp [rot]; calc _ = (‖y‖ : ℂ) * (Complex.exp (((-x.arg : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((y.arg : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
      rw [h1, Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
      exact mul_nonneg (norm_nonneg y) (Real.sin_nonneg_of_nonneg_of_le_pi
        (sub_nonneg.mpr hxy) (by linarith [hx_rng.1, hy_rng.2]))
    have hrot_xy_im : 0 ≤ (rot * (x + y)).im := by
      rw [mul_add, hrot_x, Complex.add_im, Complex.ofReal_im, zero_add]
      exact hrot_y_im
    have hsin : 0 ≤ Real.sin ((x + y).arg - x.arg) := by
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (x + y)] at hrot_xy_im
      have h1 : rot * ((‖x + y‖ : ℂ) * Complex.exp (((x + y).arg : ℂ) * Complex.I)) =
          (‖x + y‖ : ℂ) * Complex.exp ((((x + y).arg - x.arg : ℝ) : ℂ) * Complex.I) := by
        dsimp [rot]; calc _ = (‖x + y‖ : ℂ) * (Complex.exp (((-x.arg : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((x + y).arg : ℂ) * Complex.I)) := by ring
          _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
      rw [h1, Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at hrot_xy_im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one] at hrot_xy_im
      exact nonneg_of_mul_nonneg_right hrot_xy_im (norm_pos_iff.mpr hxy_ne)
    by_contra hlt
    push Not at hlt
    have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < x.arg - (x + y).arg)
      (by linarith [hx_rng.2, hxy_rng.1])
    have heq : Real.sin ((x + y).arg - x.arg) = -Real.sin (x.arg - (x + y).arg) := by
      rw [← neg_sub x.arg, Real.sin_neg]
    linarith
  rcases le_total a.arg b.arg with hab | hba
  · rw [min_eq_left hab]
    exact h_le a b ha hb hab
  · rw [min_eq_right hba, add_comm]
    exact h_le b a hb ha hba

private lemma tube11D3_c2_cutArg_lt_pi {W : Fin 3 → ℂ} (hW : W ∈ invariantTube11D3)
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : 0 < (W 2).im) :
    cutArg (W 0) + cutArg (W 1) - cutArg (W 2) < Real.pi := by
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  have hζ₁' : ζ₁.im < 0 := by linarith
  have hζ₂' : ζ₂.im < 0 := by linarith
  have hξ₁' : ξ₁.im < 0 := by linarith
  have hξ₂' : ξ₂.im < 0 := by linarith
  have hsum1 : (ζ₁ + ξ₁).im < 0 := by rw [Complex.add_im]; linarith
  have hsum2 : (ζ₂ + ξ₂).im < 0 := by rw [Complex.add_im]; linarith
  have hca0 : cutArg (W 0) = Real.pi + ζ₁.arg + ζ₂.arg := by
    rw [hW0]; exact cutArg_prod_im_neg hζ₁' hζ₂' (hW0 ▸ h0)
  have hca1 : cutArg (W 1) = Real.pi + ξ₁.arg + ξ₂.arg := by
    rw [hW1]; exact cutArg_prod_im_neg hξ₁' hξ₂' (hW1 ▸ h1)
  have hca2 : cutArg (W 2) = Real.pi + (ζ₁ + ξ₁).arg + (ζ₂ + ξ₂).arg := by
    rw [hW2]; exact cutArg_prod_im_pos hsum1 hsum2 (hW2 ▸ h2)
  have hg1 := arg_add_ge_min_of_im_neg hζ₁' hξ₁'
  have hg2 := arg_add_ge_min_of_im_neg hζ₂' hξ₂'
  have hz1_neg : ζ₁.arg < 0 := Complex.arg_neg_iff.mpr hζ₁'
  have hx1_neg : ξ₁.arg < 0 := Complex.arg_neg_iff.mpr hξ₁'
  have hz2_neg : ζ₂.arg < 0 := Complex.arg_neg_iff.mpr hζ₂'
  have hx2_neg : ξ₂.arg < 0 := Complex.arg_neg_iff.mpr hξ₂'
  have h1_lt : ζ₁.arg + ξ₁.arg - (ζ₁ + ξ₁).arg < 0 := by
    rcases le_total ζ₁.arg ξ₁.arg with h | h
    · rw [min_eq_left h] at hg1; linarith
    · rw [min_eq_right h] at hg1; linarith
  have h2_lt : ζ₂.arg + ξ₂.arg - (ζ₂ + ξ₂).arg < 0 := by
    rcases le_total ζ₂.arg ξ₂.arg with h | h
    · rw [min_eq_left h] at hg2; linarith
    · rw [min_eq_right h] at hg2; linarith
  linarith

private lemma im_neg_pair_prod_eq_pos_false {a b : ℂ} {r : ℝ} (ha : a.im < 0)
    (hb : b.im < 0) (hprod : a * b = (r : ℂ)) (hr : 0 < r) : False := by
  have hne1 : a ≠ 0 := fun h => by rw [h, Complex.zero_im] at ha; exact lt_irrefl 0 ha
  have hne2 : b ≠ 0 := fun h => by rw [h, Complex.zero_im] at hb; exact lt_irrefl 0 hb
  have ha1 := Complex.neg_pi_lt_arg a
  have ha2 := Complex.arg_neg_iff.mpr ha
  have hb1 := Complex.neg_pi_lt_arg b
  have hb2 := Complex.arg_neg_iff.mpr hb
  have hab_eq : a * b = ((‖a‖ * ‖b‖ : ℝ) : ℂ) *
      Complex.exp (((a.arg + b.arg : ℝ) : ℂ) * Complex.I) := by
    calc a * b
        = ((‖a‖ : ℂ) * Complex.exp ((a.arg : ℂ) * Complex.I)) *
            ((‖b‖ : ℂ) * Complex.exp ((b.arg : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
      _ = ((‖a‖ * ‖b‖ : ℝ) : ℂ) * Complex.exp (((a.arg + b.arg : ℝ) : ℂ) * Complex.I) := by
          push_cast; rw [add_mul, Complex.exp_add]; ring
  have harg_im : (a * b).im = ‖a‖ * ‖b‖ * Real.sin (a.arg + b.arg) := by
    have h := congrArg Complex.im hab_eq
    simp only [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    exact h
  have him0 : (a * b).im = 0 := by rw [hprod]; simp
  rw [him0] at harg_im
  have hsin0 : Real.sin (a.arg + b.arg) = 0 :=
    (mul_eq_zero.mp harg_im.symm).resolve_left
      (mul_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr hne2)).ne'
  have h_pi : a.arg + b.arg = -Real.pi := by
    have hsn : Real.sin (-(a.arg + b.arg + Real.pi)) = 0 := by
      rw [Real.sin_neg, Real.sin_add_pi, hsin0, neg_zero, neg_zero]
    have hs := (Real.sin_eq_zero_iff_of_lt_of_lt
      (by linarith : -Real.pi < -(a.arg + b.arg + Real.pi))
      (by linarith : -(a.arg + b.arg + Real.pi) < Real.pi)).mp hsn
    linarith
  have hre_neg : (a * b).re < 0 := by
    have h := congrArg Complex.re hab_eq
    have h_ab_re : (a * b).re = ‖a‖ * ‖b‖ * Real.cos (a.arg + b.arg) := by
      calc (a * b).re
          = (((‖a‖ * ‖b‖ : ℝ) : ℂ) *
              Complex.exp (((a.arg + b.arg : ℝ) : ℂ) * Complex.I)).re := h
        _ = ‖a‖ * ‖b‖ * Real.cos (a.arg + b.arg) := by
            simp only [Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    rw [h_ab_re, h_pi, Real.cos_neg, Real.cos_pi]
    nlinarith [norm_pos_iff.mpr hne1, norm_pos_iff.mpr hne2]
  have hre_pos : (a * b).re = r := by rw [hprod]; simp
  linarith

private lemma neg_prod_im_neg_pair {a b : ℂ} (ha : a.im < 0) (hb : b.im < 0)
    (hdiff_pos : 0 < a.arg - b.arg) (ha_rng : a.arg ∈ Set.Ioo (-Real.pi) 0)
    (hb_rng : b.arg ∈ Set.Ioo (-Real.pi) 0) : (b / a).im < 0 := by
  have ha_ne : a ≠ 0 := fun h => by rw [h, Complex.zero_im] at ha; exact lt_irrefl 0 ha
  have hb_ne : b ≠ 0 := fun h => by rw [h, Complex.zero_im] at hb; exact lt_irrefl 0 hb
  have heq : b / a = ((‖b‖ / ‖a‖ : ℝ) : ℂ) *
      Complex.exp (((b.arg - a.arg : ℝ) : ℂ) * Complex.I) := by
    calc b / a
        = ((‖b‖ : ℂ) * Complex.exp ((b.arg : ℂ) * Complex.I)) /
            ((‖a‖ : ℂ) * Complex.exp ((a.arg : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
      _ = ((‖b‖ / ‖a‖ : ℝ) : ℂ) *
            (Complex.exp ((b.arg : ℂ) * Complex.I) / Complex.exp ((a.arg : ℂ) * Complex.I)) := by
          push_cast; ring
      _ = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * Complex.exp (((b.arg - a.arg : ℝ) : ℂ) * Complex.I) := by
          push_cast; rw [sub_mul, Complex.exp_sub]
  rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_add, add_zero, mul_one]
  have hsin_neg : Real.sin (b.arg - a.arg) < 0 := by
    have hp : 0 < Real.sin (a.arg - b.arg) :=
      Real.sin_pos_of_pos_of_lt_pi hdiff_pos (by linarith [ha_rng.2, hb_rng.1])
    rw [← neg_sub a.arg, Real.sin_neg]
    linarith
  exact mul_neg_of_pos_of_neg (div_pos (norm_pos_iff.mpr hb_ne) (norm_pos_iff.mpr ha_ne)) hsin_neg

private lemma quadCrit_real_root_fac {W0 W1 W2 ζ₁ ζ₂ ξ₁ ξ₂ : ℂ} (u₀ tr : ℝ)
    (hW0 : W0 = ζ₁ * ζ₂) (hW1 : W1 = (ζ₁ + ξ₁) * (ζ₂ + ξ₂)) (hW2 : W2 = ξ₁ * ξ₂)
    (hA_ne : W0 - (u₀ : ℂ) ≠ 0)
    (hquad : (tr : ℂ) ^ 2 + ((W0 - (u₀ : ℂ) + W2 - (W1 - (u₀ : ℂ))) / (W0 - (u₀ : ℂ))) *
      (tr : ℂ) + W2 / (W0 - (u₀ : ℂ)) = 0) :
    ((tr : ℂ) * ζ₁ - ξ₁) * ((tr : ℂ) * ζ₂ - ξ₂) = (tr : ℂ) ^ 2 * (u₀ : ℂ) := by
  have h1 : (W0 - (u₀ : ℂ)) * ((tr : ℂ) ^ 2 +
      ((W0 - (u₀ : ℂ) + W2 - (W1 - (u₀ : ℂ))) / (W0 - (u₀ : ℂ))) * (tr : ℂ) +
      W2 / (W0 - (u₀ : ℂ))) = 0 := by rw [hquad, mul_zero]
  have h2 : (W0 - (u₀ : ℂ)) * ((tr : ℂ) ^ 2 +
      ((W0 - (u₀ : ℂ) + W2 - (W1 - (u₀ : ℂ))) / (W0 - (u₀ : ℂ))) * (tr : ℂ) +
      W2 / (W0 - (u₀ : ℂ))) =
      (W0 - (u₀ : ℂ)) * (tr : ℂ) ^ 2 +
        (W0 - (u₀ : ℂ) + W2 - (W1 - (u₀ : ℂ))) * (tr : ℂ) + W2 := by
    field_simp [hA_ne]
  rw [h2] at h1
  have h3 : ((tr : ℂ) * ζ₁ - ξ₁) * ((tr : ℂ) * ζ₂ - ξ₂) = (tr : ℂ) ^ 2 * (u₀ : ℂ) +
      ((W0 - (u₀ : ℂ)) * (tr : ℂ) ^ 2 +
        (W0 - (u₀ : ℂ) + W2 - (W1 - (u₀ : ℂ))) * (tr : ℂ) + W2) := by
    rw [hW0, hW1, hW2]; ring
  rw [h3, h1, add_zero]

private lemma quadCrit_no_real_root {W : Fin 3 → ℂ} (h0 : (W 0).im < 0) (h1 : (W 1).im < 0)
    (h2 : 0 < (W 2).im) {ζ₁ ζ₂ ξ₁ ξ₂ : ℂ} (hζ₁' : ζ₁.im < 0) (hζ₂' : ζ₂.im < 0)
    (hξ₁' : ξ₁.im < 0) (hξ₂' : ξ₂.im < 0) (hW0 : W 0 = ζ₁ * ζ₂)
    (hW1 : W 1 = (ζ₁ + ξ₁) * (ζ₂ + ξ₂)) (hW2 : W 2 = ξ₁ * ξ₂) {u₀ s : ℝ}
    (hu₀_pos : 0 < u₀) (hu₀_le : u₀ ≤ s)
    (hge_s : 2 * Real.pi ≤ cutArg (W 0 - (s : ℂ)) + cutArg (W 1 - (s : ℂ)) - cutArg (W 2))
    (hf_u₀_nn : 0 ≤ ((W 0 - (u₀ : ℂ) + W 2 - (W 1 - (u₀ : ℂ))) / (W 0 - (u₀ : ℂ))).im)
    {r₁ r₂ t : ℂ} (ht_im : t.im = 0)
    (hr_sum : r₁ + r₂ = -((W 0 - (u₀ : ℂ) + W 2 - (W 1 - (u₀ : ℂ))) / (W 0 - (u₀ : ℂ))))
    (hr_prod : r₁ * r₂ = W 2 / (W 0 - (u₀ : ℂ))) (ht_mem : t = r₁ ∨ t = r₂) : False := by
  let A₀ : ℂ := W 0 - (u₀ : ℂ)
  let C₀ : ℂ := W 1 - (u₀ : ℂ)
  let p₀ : ℂ := (A₀ + W 2 - C₀) / A₀
  have himA : A₀.im < 0 := by simpa [A₀] using h0
  have himC : C₀.im < 0 := by simpa [C₀] using h1
  have hA_ne : A₀ ≠ 0 := fun h => by rw [h, Complex.zero_im] at himA; exact lt_irrefl 0 himA
  have hW2_ne : W 2 ≠ 0 := fun h => by rw [h, Complex.zero_im] at h2; exact lt_irrefl 0 h2
  let other : ℂ := r₁ + r₂ - t
  have ht_sum : t + other = -p₀ := by
    dsimp [other, p₀, A₀, C₀]; rw [hr_sum]; ring
  have ht_prod : t * other = W 2 / A₀ := by
    dsimp [other, A₀]
    rcases ht_mem with rfl | rfl <;> rw [← hr_prod] <;> ring
  let tr : ℝ := t.re
  have ht_eq : t = (tr : ℂ) := Complex.ext rfl ht_im
  have hp₀_neg : p₀ = -(t + other) := by rw [ht_sum, neg_neg]
  have hquad_t : (tr : ℂ) ^ 2 + p₀ * (tr : ℂ) + W 2 / A₀ = 0 := by
    calc (tr : ℂ) ^ 2 + p₀ * (tr : ℂ) + W 2 / A₀
        = t ^ 2 + p₀ * t + t * other := by rw [← ht_eq, ← ht_prod]
      _ = t ^ 2 - (t + other) * t + t * other := by rw [hp₀_neg]; ring
      _ = 0 := by ring
  have htr_ne : tr ≠ 0 := by
    intro htr0
    rw [htr0, Complex.ofReal_zero] at hquad_t
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add] at hquad_t
    have hW20 : W 2 = 0 := (div_eq_zero_iff.mp hquad_t).resolve_right hA_ne
    exact hW2_ne hW20
  have hfac := quadCrit_real_root_fac u₀ tr hW0 hW1 hW2 hA_ne hquad_t
  have htr_pos : 0 < tr := by
    by_contra htr_le; push Not at htr_le
    have htr_neg : tr < 0 := lt_of_le_of_ne htr_le htr_ne
    have h_u1 : (-((tr : ℂ) * ζ₁ - ξ₁)).im < 0 := by
      simp only [Complex.neg_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      nlinarith [hζ₁', hξ₁']
    have h_u2 : (-((tr : ℂ) * ζ₂ - ξ₂)).im < 0 := by
      simp only [Complex.neg_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      nlinarith [hζ₂', hξ₂']
    exact im_neg_pair_prod_eq_pos_false h_u1 h_u2
      (by rw [neg_mul_neg, hfac]; push_cast; ring)
      (mul_pos (sq_pos_of_ne_zero htr_ne) hu₀_pos)
  have hother_im : other.im ≤ 0 := by
    have ha := quadCrit_algebra r₁ r₂
    have hp_eq : -(r₁ + r₂) = p₀ := by rw [hr_sum]; dsimp [p₀, A₀, C₀]; ring
    rw [hp_eq] at ha
    have hp0_nn : 0 ≤ p₀.im := hf_u₀_nn
    have hsum_le : (r₁ + r₂).im ≤ 0 := by
      rw [Complex.add_im]; linarith [ha.1, hp0_nn]
    change (r₁ + r₂).im - t.im ≤ 0
    linarith
  rcases eq_or_lt_of_le hother_im with h0_other | hneg_other
  · have ho_eq : other = (other.re : ℂ) := Complex.ext rfl h0_other
    have hdiv_real : W 2 / A₀ = ((tr * other.re : ℝ) : ℂ) := by
      rw [← ht_prod, ht_eq]
      exact Complex.ext (by simp) (by simp [h0_other])
    have hprod_pos : 0 < tr * other.re := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h0e | hne_e
      · have hW20 : W 2 / A₀ = 0 := by rw [hdiv_real, h0e, Complex.ofReal_zero]
        exact hW2_ne ((div_eq_zero_iff.mp hW20).resolve_right hA_ne)
      · have ho_neg : other.re < 0 := by nlinarith
        have hquad_o : (other.re : ℂ) ^ 2 + p₀ * (other.re : ℂ) + W 2 / A₀ = 0 := by
          calc (other.re : ℂ) ^ 2 + p₀ * (other.re : ℂ) + W 2 / A₀
              = other ^ 2 + p₀ * other + t * other := by rw [← ho_eq, ← ht_prod]
            _ = other ^ 2 - (t + other) * other + t * other := by rw [hp₀_neg]; ring
            _ = 0 := by ring
        have hfac_o := quadCrit_real_root_fac u₀ other.re hW0 hW1 hW2 hA_ne hquad_o
        have h_u1 : (-((other.re : ℂ) * ζ₁ - ξ₁)).im < 0 := by
          simp only [Complex.neg_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          nlinarith [hζ₁', hξ₁']
        have h_u2 : (-((other.re : ℂ) * ζ₂ - ξ₂)).im < 0 := by
          simp only [Complex.neg_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
          nlinarith [hζ₂', hξ₂']
        exact im_neg_pair_prod_eq_pos_false h_u1 h_u2
          (by rw [neg_mul_neg, hfac_o]; push_cast; ring)
          (mul_pos (sq_pos_of_ne_zero ho_neg.ne) hu₀_pos)
    have hW2_eq : W 2 = ((tr * other.re : ℝ) : ℂ) * A₀ := by
      rw [← hdiv_real, div_mul_cancel₀ _ hA_ne]
    have him_c := congrArg Complex.im hW2_eq
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him_c
    nlinarith [h2, himA, hprod_pos]
  · have hdiv_im : (W 2 / A₀).im < 0 := by
      rw [← ht_prod, ht_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      exact mul_neg_of_pos_of_neg htr_pos hneg_other
    have hsin_neg : Real.sin ((W 2).arg - A₀.arg) < 0 := by
      have heq : W 2 / A₀ = ((‖W 2‖ / ‖A₀‖ : ℝ) : ℂ) *
          Complex.exp ((((W 2).arg - A₀.arg : ℝ) : ℂ) * Complex.I) := by
        calc W 2 / A₀
            = ((‖W 2‖ : ℂ) * Complex.exp (((W 2).arg : ℂ) * Complex.I)) /
                ((‖A₀‖ : ℂ) * Complex.exp ((A₀.arg : ℂ) * Complex.I)) := by
              rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
          _ = ((‖W 2‖ / ‖A₀‖ : ℝ) : ℂ) *
                (Complex.exp (((W 2).arg : ℂ) * Complex.I) /
                  Complex.exp ((A₀.arg : ℂ) * Complex.I)) := by push_cast; ring
          _ = _ := by push_cast; rw [sub_mul, Complex.exp_sub]
      rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I] at hdiv_im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_add, add_zero, mul_one] at hdiv_im
      have hnorm_pos : 0 < ‖W 2‖ / ‖A₀‖ :=
        div_pos (norm_pos_iff.mpr hW2_ne) (norm_pos_iff.mpr hA_ne)
      exact (mul_neg_iff.mp hdiv_im).resolve_right
        (by rintro ⟨h1', _⟩; exact absurd hnorm_pos (not_lt.mpr h1'.le)) |>.2
    have hW2_arg : (W 2).arg ∈ Set.Ioo 0 Real.pi := by
      have h1' : W 2 ∈ Complex.slitPlane := Or.inr h2.ne'
      have hlt := lt_of_le_of_ne (Complex.arg_le_pi (W 2)) (Complex.slitPlane_arg_ne_pi h1')
      have hpos : 0 < (W 2).arg := by
        by_contra hle; push Not at hle
        rcases lt_or_eq_of_le hle with hn | hz
        · exact not_lt_of_gt h2 (Complex.arg_neg_iff.mp hn)
        · exact h2.ne' (Complex.arg_eq_zero_iff.mp hz).2
      exact ⟨hpos, hlt⟩
    have hA_arg : A₀.arg ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr himA⟩
    have hgt_pi : Real.pi < (W 2).arg - A₀.arg := by
      by_contra hle; push Not at hle
      have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hW2_arg.1, hA_arg.2]) hle
      linarith
    have hca_A : cutArg (W 0 - (u₀ : ℂ)) = Real.pi + A₀.arg := cutArg_eq_pi_add_arg_of_im_neg himA
    have hca_W2 : cutArg (W 2) = (W 2).arg - Real.pi := by
      have h1' : -(W 2) = (‖W 2‖ : ℂ) *
          Complex.exp ((((W 2).arg - Real.pi : ℝ) : ℂ) * Complex.I) := by
        have hsplit : (((W 2).arg - Real.pi : ℝ) : ℂ) * Complex.I =
            ((W 2).arg : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I := by push_cast; ring
        rw [hsplit, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, mul_neg,
          Complex.norm_mul_exp_arg_mul_I]
      dsimp [cutArg]
      rw [h1', Complex.arg_mul (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hW2_ne).ne')
        (Complex.exp_ne_zero _)]
      · rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _), zero_add, Complex.exp_ofReal_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin]
        exact Complex.arg_cos_add_sin_mul_I
          ⟨by linarith [hW2_arg.1, Real.pi_pos], by linarith [hW2_arg.2, Real.pi_pos]⟩
      · rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _), zero_add, Complex.exp_ofReal_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.arg_cos_add_sin_mul_I
            ⟨by linarith [hW2_arg.1, Real.pi_pos], by linarith [hW2_arg.2, Real.pi_pos]⟩]
        exact ⟨by linarith [hW2_arg.1, Real.pi_pos], by linarith [hW2_arg.2, Real.pi_pos]⟩
    have hle_A : cutArg (W 0 - (s : ℂ)) ≤ cutArg (W 0 - (u₀ : ℂ)) := by
      have heq : W 0 - (s : ℂ) = (W 0 - (u₀ : ℂ)) - ((s - u₀ : ℝ) : ℂ) := by push_cast; ring
      rw [heq]
      exact cutArg_sub_real_le himA (by linarith)
    have hca1_lt : cutArg (W 1 - (s : ℂ)) < Real.pi :=
      (cutArg_pos_of_im_neg (by simpa using h1)).2
    linarith [Real.pi_pos]

private lemma leftShift3_mem_m5D1Domain3_of_perm021 {W : Fin 3 → ℂ}
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : 0 < (W 2).im)
    (hge : 2 * Real.pi ≤ cutArg (W 0) + cutArg (W 1) - cutArg (W 2))
    (h11 : ![W 0, W 2, W 1] ∈ invariantTube11D3) {s : ℝ} (hs : 0 ≤ s) :
    leftShift3 s W ∈ m5D1Domain3 := by
  have him0 : ∀ u : ℝ, (W 0 - (u : ℂ)).im < 0 := fun u => by simpa using h0
  have him1 : ∀ u : ℝ, (W 1 - (u : ℂ)).im < 0 := fun u => by simpa using h1
  have hcut_s : leftShift3 s W ∈ invariantCutDomain3 := fun k ⟨him, _⟩ => by
    fin_cases k <;> simp [leftShift3] at him <;> linarith
  by_cases hbx : (fun k => cutArg (leftShift3 s W k)) ∈ ballXBase3
  · exact mem_m5D1Domain3_of_ballX_cutArg hcut_s hbx
  · have hge_s : 2 * Real.pi ≤ cutArg (W 0 - (s : ℂ)) + cutArg (W 1 - (s : ℂ)) - cutArg (W 2) := by
      have ha0 := cutArg_pos_of_im_neg (him0 s)
      have ha1 := cutArg_pos_of_im_neg (him1 s)
      have ha2 := cutArg_neg_of_im_pos h2
      by_contra hlt
      push Not at hlt
      apply hbx
      refine ⟨fun k => abs_lt.mpr (cutArg_mem_Ioo (hcut_s k)), ?_⟩
      change |cutArg (W 0 - (s : ℂ))| + |cutArg (W 1 - (s : ℂ))| + |cutArg (W 2)| < 2 * Real.pi
      rw [abs_of_pos ha0.1, abs_of_pos ha1.1, abs_of_neg ha2.2]
      linarith
    rcases h11 with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW2, hW1⟩
    change W 0 = ζ₁ * ζ₂ at hW0
    change W 2 = ξ₁ * ξ₂ at hW2
    change W 1 = (ζ₁ + ξ₁) * (ζ₂ + ξ₂) at hW1
    have hζ₁' : ζ₁.im < 0 := by linarith
    have hζ₂' : ζ₂.im < 0 := by linarith
    have hξ₁' : ξ₁.im < 0 := by linarith
    have hξ₂' : ξ₂.im < 0 := by linarith
    have hsum1 : (ζ₁ + ξ₁).im < 0 := by rw [Complex.add_im]; linarith
    have hsum2 : (ζ₂ + ξ₂).im < 0 := by rw [Complex.add_im]; linarith
    have hζ₁_rng : ζ₁.arg ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg ζ₁, Complex.arg_neg_iff.mpr hζ₁'⟩
    have hζ₂_rng : ζ₂.arg ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg ζ₂, Complex.arg_neg_iff.mpr hζ₂'⟩
    have hξ₁_rng : ξ₁.arg ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg ξ₁, Complex.arg_neg_iff.mpr hξ₁'⟩
    have hξ₂_rng : ξ₂.arg ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg ξ₂, Complex.arg_neg_iff.mpr hξ₂'⟩
    have hs1_rng : (ζ₁ + ξ₁).arg ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr hsum1⟩
    have hs2_rng : (ζ₂ + ξ₂).arg ∈ Set.Ioo (-Real.pi) 0 :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr hsum2⟩
    have hca0 : cutArg (W 0) = Real.pi + ζ₁.arg + ζ₂.arg := by
      rw [hW0]; exact cutArg_prod_im_neg hζ₁' hζ₂' (hW0 ▸ h0)
    have hca2 : cutArg (W 2) = Real.pi + ξ₁.arg + ξ₂.arg := by
      rw [hW2]; exact cutArg_prod_im_pos hξ₁' hξ₂' (hW2 ▸ h2)
    have hca1 : cutArg (W 1) = Real.pi + (ζ₁ + ξ₁).arg + (ζ₂ + ξ₂).arg := by
      rw [hW1]; exact cutArg_prod_im_neg hsum1 hsum2 (hW1 ▸ h1)
    have hdiff_gt : Real.pi < (ζ₁.arg - ξ₁.arg) + (ζ₂.arg - ξ₂.arg) := by
      linarith [hs1_rng.2, hs2_rng.2]
    have hdiff1_pos : 0 < ζ₁.arg - ξ₁.arg := by linarith [hζ₂_rng.2, hξ₂_rng.1]
    have hdiff2_pos : 0 < ζ₂.arg - ξ₂.arg := by linarith [hζ₁_rng.2, hξ₁_rng.1]
    have ht1_0_im : (ξ₁ / ζ₁).im < 0 :=
      neg_prod_im_neg_pair hζ₁' hξ₁' hdiff1_pos hζ₁_rng hξ₁_rng
    have ht2_0_im : (ξ₂ / ζ₂).im < 0 :=
      neg_prod_im_neg_pair hζ₂' hξ₂' hdiff2_pos hζ₂_rng hξ₂_rng
    let Afun : ℝ → ℂ := fun u => W 0 - (u : ℂ)
    let Cfun : ℝ → ℂ := fun u => W 1 - (u : ℂ)
    let pfun : ℝ → ℂ := fun u => (Afun u + W 2 - Cfun u) / Afun u
    let f : ℝ → ℝ := fun u => (pfun u).im
    let g : ℝ → ℝ := fun u => quadCritVal (Afun u) (W 2) (Cfun u)
    have hA_ne : ∀ u : ℝ, Afun u ≠ 0 := fun u h => by
      have hi := congrArg Complex.im h
      simp [Afun] at hi
      linarith
    have hA_cont : Continuous Afun := continuous_const.sub Complex.continuous_ofReal
    have hC_cont : Continuous Cfun := continuous_const.sub Complex.continuous_ofReal
    have hp_cont : Continuous pfun :=
      ((hA_cont.add continuous_const).sub hC_cont).div hA_cont hA_ne
    have hq_cont : Continuous (fun u => W 2 / Afun u) :=
      (continuous_const : Continuous fun _ : ℝ => W 2).div hA_cont hA_ne
    have hf_cont : Continuous f := Complex.continuous_im.comp hp_cont
    have hg_cont : Continuous g := by
      dsimp [g, quadCritVal]
      have h1' := (Complex.continuous_im.comp hq_cont).pow 2
      have h2' := ((Complex.continuous_re.comp hp_cont).mul
        (Complex.continuous_im.comp hp_cont)).mul (Complex.continuous_im.comp hq_cont)
      have h3' := (Complex.continuous_re.comp hq_cont).mul
        ((Complex.continuous_im.comp hp_cont).pow 2)
      exact (h1'.sub h2').add h3'
    have hζ₁_ne : ζ₁ ≠ 0 := fun h => by rw [h, Complex.zero_im] at hζ₁'; exact lt_irrefl 0 hζ₁'
    have hζ₂_ne : ζ₂ ≠ 0 := fun h => by rw [h, Complex.zero_im] at hζ₂'; exact lt_irrefl 0 hζ₂'
    have hp0_eq : pfun 0 = -(ξ₁ / ζ₁ + ξ₂ / ζ₂) := by
      dsimp [pfun, Afun, Cfun]
      rw [hW0, hW1, hW2]
      field_simp [hζ₁_ne, hζ₂_ne]
      ring
    have hf0 : 0 < f 0 := by
      have halg := (quadCrit_algebra (ξ₁ / ζ₁) (ξ₂ / ζ₂)).1
      dsimp [f]
      rw [hp0_eq, halg]
      linarith
    have hg0 : g 0 < 0 := by
      have halg := (quadCrit_algebra (ξ₁ / ζ₁) (ξ₂ / ζ₂)).2
      have hq0_eq : W 2 / Afun 0 = (ξ₁ / ζ₁) * (ξ₂ / ζ₂) := by
        dsimp [Afun]
        rw [hW0, hW2]
        field_simp [hζ₁_ne, hζ₂_ne]
        ring
      dsimp [g, quadCritVal]
      change (W 2 / Afun 0).im ^ 2 - (pfun 0).re * (pfun 0).im * (W 2 / Afun 0).im +
        (W 2 / Afun 0).re * (pfun 0).im ^ 2 < 0
      rw [hp0_eq, hq0_eq, halg]
      have hsq : 0 < ((ξ₁ / ζ₁).re - (ξ₂ / ζ₂).re) ^ 2 + ((ξ₁ / ζ₁).im + (ξ₂ / ζ₂).im) ^ 2 := by
        have h1' : 0 ≤ ((ξ₁ / ζ₁).re - (ξ₂ / ζ₂).re) ^ 2 := sq_nonneg _
        have h2' : 0 < ((ξ₁ / ζ₁).im + (ξ₂ / ζ₂).im) ^ 2 := sq_pos_of_neg (by linarith)
        linarith
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos_of_neg_of_neg ht1_0_im ht2_0_im)) hsq
    have hfg_s : 0 < f s ∧ g s < 0 := by
      by_contra hbad
      have hex_nonneg : ∃ u ∈ Set.Icc 0 s, 0 ≤ g u := by
        by_cases hgs : 0 ≤ g s
        · exact ⟨s, ⟨hs, le_rfl⟩, hgs⟩
        · push Not at hgs
          have hfs_le : f s ≤ 0 := by
            by_contra hfs
            push Not at hfs
            exact hbad ⟨hfs, hgs⟩
          obtain ⟨u, hu_mem, hu_f0⟩ := intermediate_value_Icc' hs hf_cont.continuousOn
            ⟨hfs_le, hf0.le⟩
          refine ⟨u, hu_mem, ?_⟩
          dsimp [g, quadCritVal]
          change (W 2 / Afun u).im ^ 2 - (pfun u).re * (pfun u).im * (W 2 / Afun u).im +
            (W 2 / Afun u).re * (pfun u).im ^ 2 ≥ 0
          have hfu : (pfun u).im = 0 := hu_f0
          rw [hfu]
          nlinarith [sq_nonneg (W 2 / Afun u).im]
      let S_bad : Set ℝ := { u ∈ Set.Icc 0 s | 0 ≤ g u }
      have hS_closed : IsClosed S_bad := isClosed_Icc.inter (isClosed_Ici.preimage hg_cont)
      let u₀ := sInf S_bad
      have hu₀_mem : u₀ ∈ S_bad := hS_closed.csInf_mem hex_nonneg ⟨0, fun _ hx => hx.1.1⟩
      have hu₀_pos : 0 < u₀ := by
        rcases eq_or_lt_of_le hu₀_mem.1.1 with h0eq | hp
        · exfalso; linarith [hu₀_mem.2, h0eq ▸ hg0]
        · exact hp
      have hu₀_g0 : g u₀ = 0 := by
        rcases eq_or_lt_of_le hu₀_mem.2 with h0eq | hp
        · exact h0eq.symm
        · exfalso
          obtain ⟨u₁, hu₁_mem, hu₁_g0⟩ := intermediate_value_Icc hu₀_pos.le
            hg_cont.continuousOn ⟨hg0.le, hp.le⟩
          have hu₁_in : u₁ ∈ S_bad := ⟨⟨hu₁_mem.1, hu₁_mem.2.trans hu₀_mem.1.2⟩, hu₁_g0.ge⟩
          have hle : u₀ ≤ u₁ := csInf_le ⟨0, fun _ hx => hx.1.1⟩ hu₁_in
          have hu₁_lt : u₁ < u₀ := by
            rcases eq_or_lt_of_le hu₁_mem.2 with rfl | hlt
            · linarith
            · exact hlt
          linarith
      obtain ⟨d, hd⟩ := IsAlgClosed.isSquare (pfun u₀ ^ 2 - 4 * (W 2 / Afun u₀))
      let r₁ : ℂ := (-pfun u₀ + d) / 2
      let r₂ : ℂ := (-pfun u₀ - d) / 2
      have hr_sum : r₁ + r₂ = -pfun u₀ := by dsimp [r₁, r₂]; ring
      have hr_prod : r₁ * r₂ = W 2 / Afun u₀ := by
        dsimp [r₁, r₂]
        calc ((-pfun u₀ + d) / 2) * ((-pfun u₀ - d) / 2) = (pfun u₀ ^ 2 - d * d) / 4 := by ring
          _ = (pfun u₀ ^ 2 - (pfun u₀ ^ 2 - 4 * (W 2 / Afun u₀))) / 4 := by rw [← hd]
          _ = W 2 / Afun u₀ := by ring
      have halg := quadCrit_algebra r₁ r₂
      have hp_eq : -(r₁ + r₂) = pfun u₀ := by rw [hr_sum, neg_neg]
      rw [hp_eq, hr_prod] at halg
      have hprod_im_zero : r₁.im = 0 ∨ r₂.im = 0 := by
        by_contra hne
        push Not at hne
        have hg_eq : -(r₁.im * r₂.im) * ((r₁.re - r₂.re) ^ 2 + (r₁.im + r₂.im) ^ 2) = 0 := by
          rw [← halg.2]; exact hu₀_g0
        rcases mul_eq_zero.mp hg_eq with hmul0 | hsq0
        · rcases mul_eq_zero.mp (neg_eq_zero.mp hmul0) with h | h
          · exact hne.1 h
          · exact hne.2 h
        · have hre_sq : (r₁.re - r₂.re) ^ 2 = 0 ∧ (r₁.im + r₂.im) ^ 2 = 0 :=
            (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsq0
          have hre_eq : r₁.re = r₂.re := sub_eq_zero.mp (sq_eq_zero_iff.mp hre_sq.1)
          have him_eq : r₂.im = -r₁.im := by
            have := sq_eq_zero_iff.mp hre_sq.2; linarith
          have hconj : r₂ = starRingEnd ℂ r₁ := Complex.ext hre_eq.symm him_eq
          have hr_pos : W 2 / Afun u₀ = ((r₁.re ^ 2 + r₁.im ^ 2 : ℝ) : ℂ) := by
            rw [← hr_prod, hconj]
            apply Complex.ext
            · simp [sq]
            · simp [sq]; ring
          have hW2_eq : W 2 = ((r₁.re ^ 2 + r₁.im ^ 2 : ℝ) : ℂ) * Afun u₀ := by
            rw [← hr_pos, div_mul_cancel₀ _ (hA_ne u₀)]
          have him_contra := congrArg Complex.im hW2_eq
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            at him_contra
          have hnn : 0 ≤ r₁.re ^ 2 + r₁.im ^ 2 := by positivity
          have himA : (Afun u₀).im < 0 := him0 u₀
          have hle : (r₁.re ^ 2 + r₁.im ^ 2) * (Afun u₀).im ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hnn himA.le
          linarith only [h2, him_contra, hle]
      have hf_u₀_nn : 0 ≤ f u₀ := by
        by_contra hlt
        push Not at hlt
        obtain ⟨u₁, hu₁_mem, hu₁_f0⟩ := intermediate_value_Icc' hu₀_pos.le
          hf_cont.continuousOn ⟨hlt.le, hf0.le⟩
        have hgu₁_nn : 0 ≤ g u₁ := by
          dsimp [g, quadCritVal]
          change (W 2 / Afun u₁).im ^ 2 - (pfun u₁).re * (pfun u₁).im * (W 2 / Afun u₁).im +
            (W 2 / Afun u₁).re * (pfun u₁).im ^ 2 ≥ 0
          have hf1 : (pfun u₁).im = 0 := hu₁_f0
          rw [hf1]
          nlinarith [sq_nonneg (W 2 / Afun u₁).im]
        have hu₁_in : u₁ ∈ S_bad := ⟨⟨hu₁_mem.1, hu₁_mem.2.trans hu₀_mem.1.2⟩, hgu₁_nn⟩
        have hle : u₀ ≤ u₁ := csInf_le ⟨0, fun _ hx => hx.1.1⟩ hu₁_in
        have hu₁_lt : u₁ < u₀ := by
          rcases eq_or_lt_of_le hu₁_mem.2 with rfl | hlt2
          · linarith [hu₁_f0]
          · exact hlt2
        linarith
      rcases hprod_im_zero with h1z | h2z
      · exact quadCrit_no_real_root h0 h1 h2 hζ₁' hζ₂' hξ₁' hξ₂' hW0 hW1 hW2
          hu₀_pos hu₀_mem.1.2 hge_s hf_u₀_nn h1z hr_sum hr_prod (Or.inl rfl)
      · exact quadCrit_no_real_root h0 h1 h2 hζ₁' hζ₂' hξ₁' hξ₂' hW0 hW1 hW2
          hu₀_pos hu₀_mem.1.2 hge_s hf_u₀_nn h2z hr_sum hr_prod (Or.inr rfl)
    have hperm_eq : permInv3 (Equiv.swap 0 1) (leftShift3 s W) =
        ![W 0 - (s : ℂ), W 2, W 1 - (s : ℂ)] := by
      ext k; fin_cases k <;> rfl
    refine mem_m5D1Domain3_of_invariantPermutedTube3 ?_
    refine mem_invariantPermutedTube3_of_perm_quadCrit (Equiv.swap 0 1) ?_ ?_ ?_ ?_
    · rw [hperm_eq]; simpa using him0 s
    · rw [hperm_eq]; simpa using h2
    · rw [hperm_eq]; exact hfg_s.1
    · rw [hperm_eq]; exact hfg_s.2

lemma leftShift3_mem_m5D1Domain3 {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_KW58)
    (hD1 : W ∈ m5D1Domain3) {s : ℝ} (hs : 0 ≤ s) :
    leftShift3 s W ∈ m5D1Domain3 := by
  rcases hD1 with h_glob | ⟨Z, hZ, hWZ⟩
  · rcases h_glob with h_perm | h_boch
    · by_cases hbx : (fun k => cutArg (W k)) ∈ ballXBase3
      · have hcut' := (leftShift3_mem_O_ppm_KW58 hW hs).1.1
        exact mem_m5D1Domain3_of_ballX_cutArg hcut'
          (leftShift3_mem_ballX_of_mem_ballX hW.2.1 hW.2.2.1 (hW.1.1 2) hbx hs)
      · have hge : 2 * Real.pi ≤ cutArg (W 0) + cutArg (W 1) - cutArg (W 2) := by
          by_contra hlt; push Not at hlt
          exact hbx ((O_ppm_KW58_mem_ballX_iff hW).mpr hlt)
        rw [invariantPermutedTube3_eq_union_perm] at h_perm
        rcases Set.mem_iUnion.mp h_perm with ⟨π, hπ⟩
        change permInv3 π W ∈ invariantExtendedTube3 at hπ
        rw [invariantExtendedTube3_eq_invariantTube11D3] at hπ
        have hperm_cases :
            permInv3 π W = ![W 0, W 1, W 2] ∨ permInv3 π W = ![W 1, W 0, W 2] ∨
            permInv3 π W = ![W 0, W 2, W 1] ∨ permInv3 π W = ![W 2, W 0, W 1] ∨
            permInv3 π W = ![W 1, W 2, W 0] ∨ permInv3 π W = ![W 2, W 1, W 0] := by
          have ha : π 2 + 1 = 0 ∨ π 2 + 1 = 1 ∨ π 2 + 1 = 2 := by omega
          have hb : π 0 + 1 = 0 ∨ π 0 + 1 = 1 ∨ π 0 + 1 = 2 := by omega
          have hc : π 1 + 1 = 0 ∨ π 1 + 1 = 1 ∨ π 1 + 1 = 2 := by omega
          have h01 : π 2 + 1 ≠ π 0 + 1 := fun h => by
            have h20 := π.injective (add_right_cancel h); omega
          have h02 : π 2 + 1 ≠ π 1 + 1 := fun h => by
            have h21 := π.injective (add_right_cancel h); omega
          have h12 : π 0 + 1 ≠ π 1 + 1 := fun h => by
            have h01' := π.injective (add_right_cancel h); omega
          rcases ha with a0 | a1 | a2 <;> rcases hb with b0 | b1 | b2 <;>
            rcases hc with c0 | c1 | c2
          all_goals
            try exact False.elim (h01 (by rw [a0, b0]))
            try exact False.elim (h01 (by rw [a1, b1]))
            try exact False.elim (h01 (by rw [a2, b2]))
            try exact False.elim (h02 (by rw [a0, c0]))
            try exact False.elim (h02 (by rw [a1, c1]))
            try exact False.elim (h02 (by rw [a2, c2]))
            try exact False.elim (h12 (by rw [b0, c0]))
            try exact False.elim (h12 (by rw [b1, c1]))
            try exact False.elim (h12 (by rw [b2, c2]))
          · left; ext k; fin_cases k <;> simp [permInv3, a0, b1, c2]
          · right; right; left; ext k; fin_cases k <;> simp [permInv3, a0, b2, c1]
          · right; left; ext k; fin_cases k <;> simp [permInv3, a1, b0, c2]
          · right; right; right; right; left; ext k; fin_cases k <;>
              simp [permInv3, a1, b2, c0]
          · right; right; right; left; ext k; fin_cases k <;> simp [permInv3, a2, b0, c1]
          · right; right; right; right; right; ext k; fin_cases k <;>
              simp [permInv3, a2, b1, c0]
        rcases hperm_cases with heq | heq | heq | heq | heq | heq
        · rw [heq] at hπ
          have hlt := tube11D3_c2_cutArg_lt_pi hπ hW.2.1 hW.2.2.1 hW.2.2.2
          change cutArg (W 0) + cutArg (W 1) - cutArg (W 2) < Real.pi at hlt
          linarith [Real.pi_pos]
        · rw [heq] at hπ
          have hlt := tube11D3_c2_cutArg_lt_pi hπ hW.2.2.1 hW.2.1 hW.2.2.2
          change cutArg (W 1) + cutArg (W 0) - cutArg (W 2) < Real.pi at hlt
          linarith [Real.pi_pos]
        · rw [heq] at hπ
          exact leftShift3_mem_m5D1Domain3_of_perm021 hW.2.1 hW.2.2.1 hW.2.2.2 hge hπ hs
        · rw [heq] at hπ
          rcases hπ with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, h0e, h1e, h2e⟩
          dsimp at h0e h1e h2e
          have h11' : ![W 0, W 2, W 1] ∈ invariantTube11D3 :=
            ⟨ξ₁, ξ₂, ζ₁, ζ₂, hξ₁, hξ₂, hζ₁, hζ₂, h1e, h0e,
              by rw [add_comm ξ₁, add_comm ξ₂]; exact h2e⟩
          exact leftShift3_mem_m5D1Domain3_of_perm021 hW.2.1 hW.2.2.1 hW.2.2.2 hge h11' hs
        · rw [heq] at hπ
          let Wsw : Fin 3 → ℂ := permInv3 (Equiv.swap 0 2) W
          have hWsw_eq : Wsw = ![W 1, W 0, W 2] := by ext k; fin_cases k <;> rfl
          have hWsw_op : Wsw ∈ O_ppm_KW58 := ⟨kw58ExplicitSet3_perm_invariant _ hW.1,
            by rw [hWsw_eq]; exact hW.2.2.1, by rw [hWsw_eq]; exact hW.2.1,
            by rw [hWsw_eq]; exact hW.2.2.2⟩
          have hWsw_ge : 2 * Real.pi ≤ cutArg (Wsw 0) + cutArg (Wsw 1) - cutArg (Wsw 2) := by
            rw [hWsw_eq]; simpa [add_comm (cutArg (W 1))] using hge
          have h11' : ![Wsw 0, Wsw 2, Wsw 1] ∈ invariantTube11D3 := by
            rw [hWsw_eq]
            exact hπ
          have hm := leftShift3_mem_m5D1Domain3_of_perm021 hWsw_op.2.1 hWsw_op.2.2.1
            hWsw_op.2.2.2 hWsw_ge h11' hs
          have hback := m5D1Domain3_perm_invariant (Equiv.swap 0 2) hm
          have hback_eq : permInv3 (Equiv.swap 0 2) (leftShift3 s Wsw) = leftShift3 s W := by
            ext k; fin_cases k <;> rfl
          rwa [hback_eq] at hback
        · rw [heq] at hπ
          let Wsw : Fin 3 → ℂ := permInv3 (Equiv.swap 0 2) W
          have hWsw_eq : Wsw = ![W 1, W 0, W 2] := by ext k; fin_cases k <;> rfl
          have hWsw_op : Wsw ∈ O_ppm_KW58 := ⟨kw58ExplicitSet3_perm_invariant _ hW.1,
            by rw [hWsw_eq]; exact hW.2.2.1, by rw [hWsw_eq]; exact hW.2.1,
            by rw [hWsw_eq]; exact hW.2.2.2⟩
          have hWsw_ge : 2 * Real.pi ≤ cutArg (Wsw 0) + cutArg (Wsw 1) - cutArg (Wsw 2) := by
            rw [hWsw_eq]; simpa [add_comm (cutArg (W 1))] using hge
          rcases hπ with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, h0e, h1e, h2e⟩
          dsimp at h0e h1e h2e
          have h11' : ![Wsw 0, Wsw 2, Wsw 1] ∈ invariantTube11D3 := by
            rw [hWsw_eq]
            exact ⟨ξ₁, ξ₂, ζ₁, ζ₂, hξ₁, hξ₂, hζ₁, hζ₂, h1e, h0e,
              by dsimp; rw [add_comm ξ₁, add_comm ξ₂]; exact h2e⟩
          have hm := leftShift3_mem_m5D1Domain3_of_perm021 hWsw_op.2.1 hWsw_op.2.2.1
            hWsw_op.2.2.2 hWsw_ge h11' hs
          have hback := m5D1Domain3_perm_invariant (Equiv.swap 0 2) hm
          have hback_eq : permInv3 (Equiv.swap 0 2) (leftShift3 s Wsw) = leftShift3 s W := by
            ext k; fin_cases k <;> rfl
          rwa [hback_eq] at hback
    · have hball : (fun k => cutArg (W k)) ∈ ballXBase3 := by
        rw [bochnerInvDomain3_eq_image_invExpMap3] at h_boch
        rcases h_boch with ⟨Z, hZ, rfl⟩
        have hZ_strip : Z ∈ TubeDomain logStripBase3 := fun k => hZ.1 k
        have hca : (fun k => cutArg (invExpMap3 Z k)) = fun k => (Z k).im := by
          ext k; exact cutArg_invExpMap3 hZ_strip k
        rw [hca]
        exact bochnerLogBase3_subset_ballXBase3 hZ
      exact mem_m5D1Domain3_of_ballX_cutArg (leftShift3_mem_O_ppm_KW58 hW hs).1.1
        (leftShift3_mem_ballX_of_mem_ballX hW.2.1 hW.2.2.1 (hW.1.1 2) hball hs)
  · have hZ_strip : Z ∈ TubeDomain logStripBase3 := fun k => ballXBase3_subset_logStripBase3 hZ k
    have hball : (fun k => cutArg (W k)) ∈ ballXBase3 := by
      rw [← hWZ]
      have hca : (fun k => cutArg (invExpMap3 Z k)) = fun k => (Z k).im := by
        ext k; exact cutArg_invExpMap3 hZ_strip k
      rw [hca]
      exact hZ
    exact mem_m5D1Domain3_of_ballX_cutArg (leftShift3_mem_O_ppm_KW58 hW hs).1.1
      (leftShift3_mem_ballX_of_mem_ballX hW.2.1 hW.2.2.1 (hW.1.1 2) hball hs)

private lemma arcLogRot_eq (a b ρ : ℝ) (u : ℂ) :
    arcLogRot a b ρ u = Complex.I * (((b - a : ℝ) : ℂ) * Real.pi) -
      (Complex.log (1 - (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I)) -
       Complex.log (1 - (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * b : ℝ) : ℂ) * Complex.I))) := by
  dsimp [arcLogRot, lamArc]
  have he1 : (ρ : ℂ) *
      (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) * u) *
      Complex.exp (-(((Real.pi * (1 - (b - a)) : ℝ) : ℂ) * Complex.I)) =
      (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by
    calc _ = (ρ : ℂ) * u * (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((Real.pi * (1 - (b - a)) : ℝ) : ℂ) * Complex.I))) := by ring
      _ = _ := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  have he2 : (ρ : ℂ) *
      (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) * u) *
      Complex.exp (-(((Real.pi * (1 + (b - a)) : ℝ) : ℂ) * Complex.I)) =
      (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) := by
    calc _ = (ρ : ℂ) * u * (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(((Real.pi * (1 + (b - a)) : ℝ) : ℂ) * Complex.I))) := by ring
      _ = _ := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  rw [he1, he2]
  have hpi : (Real.pi * (1 + (b - a)) - Real.pi * (1 - (b - a))) / (2 * Real.pi) = b - a := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hpi]
  have hpi_inv : (Real.pi : ℂ) * ((1 / Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel Real.pi_ne_zero, Complex.ofReal_one]
  calc (Real.pi : ℂ) * (Complex.I * ((b - a : ℝ) : ℂ) - ((1 / Real.pi : ℝ) : ℂ) *
        (Complex.log (1 - (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I)) -
         Complex.log (1 - (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * b : ℝ) : ℂ) * Complex.I))))
      = (Real.pi : ℂ) * Complex.I * ((b - a : ℝ) : ℂ) -
          ((Real.pi : ℂ) * ((1 / Real.pi : ℝ) : ℂ)) *
            (Complex.log (1 - (ρ : ℂ) * u *
              Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I)) -
             Complex.log (1 - (ρ : ℂ) * u *
              Complex.exp (-((2 * Real.pi * b : ℝ) : ℂ) * Complex.I))) := by ring
    _ = Complex.I * (((b - a : ℝ) : ℂ) * Real.pi) -
          (Complex.log (1 - (ρ : ℂ) * u *
            Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I)) -
           Complex.log (1 - (ρ : ℂ) * u *
            Complex.exp (-((2 * Real.pi * b : ℝ) : ℂ) * Complex.I))) := by
        rw [hpi_inv, one_mul]; ring

private lemma arcLogRot_shift_one (a b ρ : ℝ) (u : ℂ) :
    arcLogRot (a + 1) (b + 1) ρ u = arcLogRot a b ρ u := by
  rw [arcLogRot_eq (a + 1) (b + 1) ρ u, arcLogRot_eq a b ρ u]
  have ha : Complex.exp (-((2 * Real.pi * (a + 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((2 * Real.pi * a : ℝ) : ℂ) * Complex.I) := by
    have h : -((2 * Real.pi * (a + 1) : ℝ) : ℂ) * Complex.I =
        -((2 * Real.pi * a : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by push_cast; ring
    rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  have hb : Complex.exp (-((2 * Real.pi * (b + 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) := by
    have h : -((2 * Real.pi * (b + 1) : ℝ) : ℂ) * Complex.I =
        -((2 * Real.pi * b : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by push_cast; ring
    rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [ha, hb]
  congr 1
  congr 1
  push_cast
  ring

private lemma arcLogSafe_shift_one (a b ρ w_sm : ℝ) (K : ℕ) (u : ℂ) :
    arcLogSafe (a + 1) (b + 1) ρ w_sm K u = arcLogSafe a b ρ w_sm K u := by
  have hsum : ∀ j : Fin K,
      (let s := -w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)
       arcLogRot (a + 1 + s) (b + 1 - s) ρ u) =
      (let s := -w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)
       arcLogRot (a + s) (b - s) ρ u) := fun j => by
    dsimp only
    have h1 : a + 1 + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)) =
        (a + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) + 1 := by ring
    have h2 : b + 1 - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)) =
        (b - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) + 1 := by ring
    rw [h1, h2, arcLogRot_shift_one]
  exact congrArg (fun S : ℂ => ((K : ℂ)⁻¹) * S) (Finset.sum_congr rfl fun j _ => hsum j)

private lemma arcLogSafe_add_adjacent (a b c ρ w_sm : ℝ) {K : ℕ} (hK : 0 < K) (u : ℂ) :
    arcLogSafe a b ρ w_sm K u + arcLogSafe b c ρ w_sm K u = arcLogSafe a c ρ w_sm K u := by
  dsimp [arcLogSafe]
  rw [← mul_add, ← Finset.sum_add_distrib]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let s_fun : Fin K → ℝ := fun j => -w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)
  have hs_rev : ∀ j : Fin K, s_fun (Fin.revPerm j) = -s_fun j := fun j => by
    dsimp [s_fun, Fin.revPerm, Fin.rev]
    have hj : ((K - ((j : ℕ) + 1) : ℕ) : ℝ) = (K : ℝ) - ((j : ℝ) + 1) := by
      rw [Nat.cast_sub (j.isLt : (j : ℕ) + 1 ≤ K)]; push_cast; ring
    rw [hj]
    field_simp [hK_pos.ne']
    ring
  have hs_sum : ∑ j : Fin K, s_fun j = 0 := by
    have hrev : ∑ j : Fin K, s_fun (Fin.revPerm j) = ∑ j : Fin K, s_fun j :=
      Equiv.sum_comp Fin.revPerm s_fun
    have hneg : ∑ j : Fin K, s_fun (Fin.revPerm j) = -∑ j : Fin K, s_fun j := by
      simp_rw [hs_rev, Finset.sum_neg_distrib]
    linarith
  let f : ℝ → ℂ := fun x =>
    Complex.log (1 - (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
  have h_sum_b : ∑ j : Fin K, f (b - s_fun j) = ∑ j : Fin K, f (b + s_fun j) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin K => f (b + s_fun j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs_rev j]
    ring_nf
  have h_b_diff : ∑ j : Fin K, (f (b - s_fun j) - f (b + s_fun j)) = 0 := by
    rw [Finset.sum_sub_distrib, h_sum_b, sub_self]
  have heq_j : ∀ j : Fin K,
      arcLogRot (a + s_fun j) (b - s_fun j) ρ u + arcLogRot (b + s_fun j) (c - s_fun j) ρ u =
        Complex.I * (((c - a - 4 * s_fun j : ℝ) : ℂ) * Real.pi) -
          (f (a + s_fun j) - f (c - s_fun j)) + (f (b - s_fun j) - f (b + s_fun j)) := by
    intro j
    rw [arcLogRot_eq _ _ ρ u, arcLogRot_eq _ _ ρ u]
    change Complex.I * (((b - s_fun j - (a + s_fun j) : ℝ) : ℂ) * Real.pi) -
        (f (a + s_fun j) - f (b - s_fun j)) +
      (Complex.I * (((c - s_fun j - (b + s_fun j) : ℝ) : ℂ) * Real.pi) -
        (f (b + s_fun j) - f (c - s_fun j))) = _
    push_cast
    ring
  have hsum_lhs : ∑ j : Fin K,
      (arcLogRot (a + s_fun j) (b - s_fun j) ρ u +
        arcLogRot (b + s_fun j) (c - s_fun j) ρ u) =
      ∑ j : Fin K,
        (Complex.I * (((c - a - 4 * s_fun j : ℝ) : ℂ) * Real.pi) -
          (f (a + s_fun j) - f (c - s_fun j))) := by
    rw [Finset.sum_congr rfl fun j _ => heq_j j, Finset.sum_add_distrib, h_b_diff, add_zero]
  have hsum_rhs : ∑ j : Fin K, arcLogRot (a + s_fun j) (c - s_fun j) ρ u =
      ∑ j : Fin K,
        (Complex.I * (((c - a - 2 * s_fun j : ℝ) : ℂ) * Real.pi) -
          (f (a + s_fun j) - f (c - s_fun j))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [arcLogRot_eq _ _ ρ u]
    change Complex.I * (((c - s_fun j - (a + s_fun j) : ℝ) : ℂ) * Real.pi) -
        (f (a + s_fun j) - f (c - s_fun j)) = _
    push_cast
    ring
  have hsum_diff : ∑ j : Fin K,
      (Complex.I * (((c - a - 4 * s_fun j : ℝ) : ℂ) * Real.pi) -
        (f (a + s_fun j) - f (c - s_fun j))) =
      ∑ j : Fin K,
        (Complex.I * (((c - a - 2 * s_fun j : ℝ) : ℂ) * Real.pi) -
          (f (a + s_fun j) - f (c - s_fun j))) := by
    simp only [Finset.sum_sub_distrib, sub_left_inj]
    have h4 : ∑ j : Fin K, Complex.I * (((c - a - 4 * s_fun j : ℝ) : ℂ) * Real.pi) =
        Complex.I * (((K : ℝ) * (c - a) : ℝ) : ℂ) * Real.pi := by
      have h1 : ∀ j : Fin K, Complex.I * (((c - a - 4 * s_fun j : ℝ) : ℂ) * Real.pi) =
          (Complex.I * Real.pi) * ((c - a : ℂ) - 4 * (s_fun j : ℂ)) := by
        intro j; push_cast; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hsc : ∑ j : Fin K, (s_fun j : ℂ) = 0 := by norm_cast
      rw [hsc, mul_zero, sub_zero]
      push_cast; ring
    have h2 : ∑ j : Fin K, Complex.I * (((c - a - 2 * s_fun j : ℝ) : ℂ) * Real.pi) =
        Complex.I * (((K : ℝ) * (c - a) : ℝ) : ℂ) * Real.pi := by
      have h1 : ∀ j : Fin K, Complex.I * (((c - a - 2 * s_fun j : ℝ) : ℂ) * Real.pi) =
          (Complex.I * Real.pi) * ((c - a : ℂ) - 2 * (s_fun j : ℂ)) := by
        intro j; push_cast; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hsc : ∑ j : Fin K, (s_fun j : ℂ) = 0 := by norm_cast
      rw [hsc, mul_zero, sub_zero]
      push_cast; ring
    rw [h4, h2]
  change ((K : ℂ)⁻¹) * ∑ j : Fin K,
      (arcLogRot (a + s_fun j) (b - s_fun j) ρ u +
        arcLogRot (b + s_fun j) (c - s_fun j) ρ u) =
      ((K : ℂ)⁻¹) * ∑ j : Fin K, arcLogRot (a + s_fun j) (c - s_fun j) ρ u
  congr 1
  rw [hsum_lhs, hsum_rhs, hsum_diff]

private lemma arcLogSafe_compl (a b ρ w_sm : ℝ) {K : ℕ} (hK : 0 < K) (u : ℂ) :
    arcLogSafe a b ρ w_sm K u + arcLogSafe b (a + 1) ρ w_sm K u =
      Complex.I * Real.pi := by
  rw [arcLogSafe_add_adjacent a b (a + 1) ρ w_sm hK u]
  dsimp [arcLogSafe]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let s_fun : Fin K → ℝ := fun j => -w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)
  have hs_rev : ∀ j : Fin K, s_fun (Fin.revPerm j) = -s_fun j := fun j => by
    dsimp [s_fun, Fin.revPerm, Fin.rev]
    have hj : ((K - ((j : ℕ) + 1) : ℕ) : ℝ) = (K : ℝ) - ((j : ℝ) + 1) := by
      rw [Nat.cast_sub (j.isLt : (j : ℕ) + 1 ≤ K)]; push_cast; ring
    rw [hj]
    field_simp [hK_pos.ne']
    ring
  have hs_sum : ∑ j : Fin K, s_fun j = 0 := by
    have hrev : ∑ j : Fin K, s_fun (Fin.revPerm j) = ∑ j : Fin K, s_fun j :=
      Equiv.sum_comp Fin.revPerm s_fun
    have hneg : ∑ j : Fin K, s_fun (Fin.revPerm j) = -∑ j : Fin K, s_fun j := by
      simp_rw [hs_rev, Finset.sum_neg_distrib]
    linarith
  let f : ℝ → ℂ := fun x =>
    Complex.log (1 - (ρ : ℂ) * u * Complex.exp (-((2 * Real.pi * x : ℝ) : ℂ) * Complex.I))
  have hf_per : ∀ x : ℝ, f (x + 1) = f x := fun x => by
    dsimp [f]
    have hex : Complex.exp (-((2 * Real.pi * (x + 1) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
      have h : -((2 * Real.pi * (x + 1) : ℝ) : ℂ) * Complex.I =
          -((2 * Real.pi * x : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I := by push_cast; ring
      rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hex]
  have h_sum_f : ∑ j : Fin K, f (a + 1 - s_fun j) = ∑ j : Fin K, f (a + s_fun j) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin K => f (a + s_fun j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs_rev j]
    have h1 : a + 1 - s_fun j = (a - s_fun j) + 1 := by ring
    have h2 : a + -s_fun j = a - s_fun j := by ring
    rw [h1, h2, hf_per]
  have h_term : ∀ j : Fin K, arcLogRot (a + s_fun j) (a + 1 - s_fun j) ρ u =
      Complex.I * (((1 - 2 * s_fun j : ℝ) : ℂ) * Real.pi) -
        (f (a + s_fun j) - f (a + 1 - s_fun j)) := fun j => by
    rw [arcLogRot_eq _ _ ρ u]
    congr 1
    congr 1
    push_cast
    ring
  change ((K : ℂ)⁻¹) * ∑ j : Fin K, arcLogRot (a + s_fun j) (a + 1 - s_fun j) ρ u =
    Complex.I * Real.pi
  simp_rw [h_term, Finset.sum_sub_distrib, h_sum_f, sub_self, sub_zero]
  have hsum_c : ∑ j : Fin K, Complex.I * (((1 - 2 * s_fun j : ℝ) : ℂ) * Real.pi) =
      (K : ℂ) * (Complex.I * Real.pi) := by
    have h1 : ∀ j : Fin K, Complex.I * (((1 - 2 * s_fun j : ℝ) : ℂ) * Real.pi) =
        (Complex.I * Real.pi) * (1 - 2 * (s_fun j : ℂ)) := fun j => by push_cast; ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsc : ∑ j : Fin K, (s_fun j : ℂ) = 0 := by norm_cast
    rw [hsc, mul_zero, sub_zero]
    ring
  rw [hsum_c]
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hKc]

lemma kw58_arg_sub_strictAnti {w : ℂ} (hw : w.im < 0) {R₁ R₂ : ℝ} (h12 : R₁ < R₂) :
    (((R₂ : ℂ) - w).arg) < (((R₁ : ℂ) - w).arg) := by
  have him1 : 0 < ((R₁ : ℂ) - w).im := by simp [hw]
  have him2 : 0 < ((R₂ : ℂ) - w).im := by simp [hw]
  have hne1 : (R₁ : ℂ) - w ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at him1; exact lt_irrefl 0 him1
  have hne2 : (R₂ : ℂ) - w ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at him2; exact lt_irrefl 0 him2
  have arg_Ioo : ∀ {z : ℂ}, 0 < z.im → z.arg ∈ Set.Ioo 0 Real.pi := fun {z} hz => by
    have hpos : 0 < z.arg := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with h0 | hlt
      · have := (Complex.arg_eq_zero_iff.mp h0).2; linarith
      · have := Complex.arg_neg_iff.mp hlt; linarith
    exact ⟨hpos, Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩
  have ha1 := arg_Ioo him1
  have ha2 := arg_Ioo him2
  have hsin : 0 < Real.sin (((R₁ : ℂ) - w).arg - ((R₂ : ℂ) - w).arg) := by
    rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hne1, Complex.sin_arg, Complex.cos_arg hne2]
    have hn1 : 0 < ‖(R₁ : ℂ) - w‖ := norm_pos_iff.mpr hne1
    have hn2 : 0 < ‖(R₂ : ℂ) - w‖ := norm_pos_iff.mpr hne2
    have hnum : ((R₁ : ℂ) - w).im * ((R₂ : ℂ) - w).re -
        ((R₁ : ℂ) - w).re * ((R₂ : ℂ) - w).im = (R₂ - R₁) * (-w.im) := by
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hdiv : ((R₁ : ℂ) - w).im / ‖(R₁ : ℂ) - w‖ * (((R₂ : ℂ) - w).re / ‖(R₂ : ℂ) - w‖) -
        ((R₁ : ℂ) - w).re / ‖(R₁ : ℂ) - w‖ * (((R₂ : ℂ) - w).im / ‖(R₂ : ℂ) - w‖) =
        ((R₂ - R₁) * (-w.im)) / (‖(R₁ : ℂ) - w‖ * ‖(R₂ : ℂ) - w‖) := by
      rw [← hnum]
      field_simp [hn1.ne', hn2.ne']
    rw [hdiv]
    exact div_pos (mul_pos (sub_pos.mpr h12) (neg_pos.mpr hw)) (mul_pos hn1 hn2)
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq, sub_self, Real.sin_zero] at hsin
    exact lt_irrefl 0 hsin
  · have hpos : 0 < ((R₂ : ℂ) - w).arg - ((R₁ : ℂ) - w).arg := sub_pos.mpr hlt
    have hlt_pi : ((R₂ : ℂ) - w).arg - ((R₁ : ℂ) - w).arg < Real.pi := by linarith [ha1.1, ha2.2]
    have hs_pos : 0 < Real.sin (((R₂ : ℂ) - w).arg - ((R₁ : ℂ) - w).arg) :=
      Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
    have hs_eq : Real.sin (((R₂ : ℂ) - w).arg - ((R₁ : ℂ) - w).arg) =
        -Real.sin (((R₁ : ℂ) - w).arg - ((R₂ : ℂ) - w).arg) := by
      rw [← neg_sub (((R₁ : ℂ) - w).arg), Real.sin_neg]
    linarith

lemma kw58MixedSumLog_im_strictAnti {W : Fin 3 → ℂ} (h0 : (W 0).im < 0)
    (h1 : (W 1).im < 0) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (h12 : R₁ < R₂) :
    (kw58MixedSumLog 0 1 2 R₂ W).im < (kw58MixedSumLog 0 1 2 R₁ W).im := by
  rw [kw58MixedSumLog_im 0 1 2 (hR₁.trans h12) W, kw58MixedSumLog_im 0 1 2 hR₁ W]
  linarith [kw58_arg_sub_strictAnti h0 h12, kw58_arg_sub_strictAnti h1 h12]

private lemma existsUnique_kw58MixedSumLog_O_ppm_strict {W : Fin 3 → ℂ}
    (hW : W ∈ O_ppm_strict) :
    ∃! R : ℝ, 0 < R ∧ (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi := by
  have hcut : W ∈ invariantCutDomain3 := hW.1.1.1
  let Z := invLogMap3 W
  have hZ_strip : Z ∈ TubeDomain logStripBase3 := invLogMap3_mem_tubeDomain_logStripBase3 hcut
  have hWZ : invExpMap3 Z = W := invExpMap3_invLogMap3 hcut
  have hca : ∀ k : Fin 3, (Z k).im = cutArg (W k) := fun k => by
    change (Complex.log (-W k)).im = cutArg (W k)
    exact Complex.log_im (-W k)
  have h0 : 0 < (Z 0).im := by rw [hca 0]; exact (cutArg_pos_of_im_neg hW.1.2.1).1
  have h1 : 0 < (Z 1).im := by rw [hca 1]; exact (cutArg_pos_of_im_neg hW.1.2.2.1).1
  have h2 : (Z 2).im < 0 := by rw [hca 2]; exact (cutArg_neg_of_im_pos hW.1.2.2.2).2
  have hgt : 2 * Real.pi < (Z 0).im + (Z 1).im - (Z 2).im := by
    rw [hca 0, hca 1, hca 2]
    exact hW.2
  simpa [hWZ] using existsUnique_kw58MixedSumLog_im_eq_two_pi hZ_strip h0 h1 h2 hgt

noncomputable def kw58R (W : Fin 3 → ℂ) : ℝ := by
  classical
  exact if h : ∃ R : ℝ, 0 < R ∧ (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi then
    Classical.choose h
  else 0

lemma kw58R_spec {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) :
    0 < kw58R W ∧ (kw58MixedSumLog 0 1 2 (kw58R W) W).im = 2 * Real.pi := by
  classical
  have hex : ∃ R : ℝ, 0 < R ∧ (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi :=
    (existsUnique_kw58MixedSumLog_O_ppm_strict hW).exists
  dsimp [kw58R]
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

private lemma kw58R_eq_of_im_eq {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) {R : ℝ}
    (hR : 0 < R) (him : (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi) : kw58R W = R :=
  (existsUnique_kw58MixedSumLog_O_ppm_strict hW).unique (kw58R_spec hW) ⟨hR, him⟩

lemma kw58R_lt_iff {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) {R : ℝ} (hR : 0 < R) :
    kw58R W < R ↔ (kw58MixedSumLog 0 1 2 R W).im < 2 * Real.pi := by
  have hspec := kw58R_spec hW
  constructor
  · intro hlt
    rw [← hspec.2]
    exact kw58MixedSumLog_im_strictAnti hW.1.2.1 hW.1.2.2.1 hspec.1 hlt
  · intro him
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, hspec.2] at him
      exact lt_irrefl _ him
    · have him' := kw58MixedSumLog_im_strictAnti hW.1.2.1 hW.1.2.2.1 hR hlt
      linarith [hspec.2]

private lemma lt_kw58R_iff {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) {R : ℝ} (hR : 0 < R) :
    R < kw58R W ↔ 2 * Real.pi < (kw58MixedSumLog 0 1 2 R W).im := by
  have hspec := kw58R_spec hW
  constructor
  · intro hlt
    rw [← hspec.2]
    exact kw58MixedSumLog_im_strictAnti hW.1.2.1 hW.1.2.2.1 hR hlt
  · intro him
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, hspec.2] at him
      exact lt_irrefl _ him
    · have him' := kw58MixedSumLog_im_strictAnti hW.1.2.1 hW.1.2.2.1 hspec.1 hlt
      linarith [hspec.2]

private lemma continuousAt_kw58MixedSumLog_fixedR {R : ℝ} {W : Fin 3 → ℂ}
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : W 2 ∉ nonnegRealRay) :
    ContinuousAt (fun p : Fin 3 → ℂ => kw58MixedSumLog 0 1 2 R p) W := by
  have hs0 : (R : ℂ) - W 0 ∈ Complex.slitPlane := Or.inr (by simp [neg_ne_zero.mpr h0.ne])
  have hs1 : (R : ℂ) - W 1 ∈ Complex.slitPlane := Or.inr (by simp [neg_ne_zero.mpr h1.ne])
  have hs2 : -W 2 ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra hbad
    push Not at hbad
    rcases hbad with ⟨hle, him⟩
    exact h2 ⟨by simpa using him, by simpa using hle⟩
  have hlog0 : ContinuousAt (fun p : Fin 3 → ℂ => Complex.log ((R : ℂ) - p 0)) W :=
    ContinuousAt.comp (g := Complex.log) (f := fun p : Fin 3 → ℂ => (R : ℂ) - p 0)
      (Complex.differentiableAt_log hs0).continuousAt
      (continuousAt_const.sub (continuous_apply 0).continuousAt)
  have hlog1 : ContinuousAt (fun p : Fin 3 → ℂ => Complex.log ((R : ℂ) - p 1)) W :=
    ContinuousAt.comp (g := Complex.log) (f := fun p : Fin 3 → ℂ => (R : ℂ) - p 1)
      (Complex.differentiableAt_log hs1).continuousAt
      (continuousAt_const.sub (continuous_apply 1).continuousAt)
  have hlog2 : ContinuousAt (fun p : Fin 3 → ℂ => Complex.log (-p 2)) W :=
    ContinuousAt.comp (g := Complex.log) (f := fun p : Fin 3 → ℂ => -p 2)
      (Complex.differentiableAt_log hs2).continuousAt ((continuous_apply 2).continuousAt.neg)
  change ContinuousAt (fun p : Fin 3 → ℂ =>
      Complex.log ((R : ℂ) - p 0) + Complex.log ((R : ℂ) - p 1) -
        Complex.log (-p 2) - Complex.log (R : ℂ)) W
  exact ((hlog0.add hlog1).sub hlog2).sub continuousAt_const

private lemma continuousOn_kw58R : ContinuousOn kw58R O_ppm_strict := by
  intro W hW
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hR : 0 < kw58R W := (kw58R_spec hW).1
  let R₁ : ℝ := max (kw58R W / 2) (kw58R W - ε / 2)
  let R₂ : ℝ := kw58R W + ε / 2
  have hR₁_pos : 0 < R₁ := lt_max_of_lt_left (half_pos hR)
  have hR₁_lt : R₁ < kw58R W := max_lt (half_lt_self hR) (by linarith)
  have hR₂_gt : kw58R W < R₂ := lt_add_of_pos_right _ (half_pos hε)
  have hR₂_pos : 0 < R₂ := hR.trans hR₂_gt
  have him1 : 2 * Real.pi < (kw58MixedSumLog 0 1 2 R₁ W).im :=
    (lt_kw58R_iff hW hR₁_pos).mp hR₁_lt
  have him2 : (kw58MixedSumLog 0 1 2 R₂ W).im < 2 * Real.pi :=
    (kw58R_lt_iff hW hR₂_pos).mp hR₂_gt
  have hc1 : ContinuousAt (fun p : Fin 3 → ℂ => (kw58MixedSumLog 0 1 2 R₁ p).im) W :=
    Complex.continuous_im.continuousAt.comp
      (continuousAt_kw58MixedSumLog_fixedR hW.1.2.1 hW.1.2.2.1 (hW.1.1.1 2))
  have hc2 : ContinuousAt (fun p : Fin 3 → ℂ => (kw58MixedSumLog 0 1 2 R₂ p).im) W :=
    Complex.continuous_im.continuousAt.comp
      (continuousAt_kw58MixedSumLog_fixedR hW.1.2.1 hW.1.2.2.1 (hW.1.1.1 2))
  have nhds1 : { p : Fin 3 → ℂ | 2 * Real.pi < (kw58MixedSumLog 0 1 2 R₁ p).im } ∈ 𝓝 W :=
    hc1.preimage_mem_nhds (isOpen_Ioi.mem_nhds him1)
  have nhds2 : { p : Fin 3 → ℂ | (kw58MixedSumLog 0 1 2 R₂ p).im < 2 * Real.pi } ∈ 𝓝 W :=
    hc2.preimage_mem_nhds (isOpen_Iio.mem_nhds him2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem nhds1 nhds2)
  refine ⟨δ, hδ, fun p hp_mem hp_dist => ?_⟩
  obtain ⟨hp1, hp2⟩ := hball hp_dist
  have hlo : R₁ < kw58R p := (lt_kw58R_iff hp_mem hR₁_pos).mpr hp1
  have hhi : kw58R p < R₂ := (kw58R_lt_iff hp_mem hR₂_pos).mpr hp2
  rw [Real.dist_eq, abs_lt]
  have hR₁_ge : kw58R W - ε / 2 ≤ R₁ := le_max_right _ _
  have hR₂_eq : R₂ = kw58R W + ε / 2 := rfl
  constructor <;> linarith

noncomputable def kw58Rad0 (W : Fin 3 → ℂ) : ℝ := ‖(kw58R W : ℂ) - W 0‖

noncomputable def kw58Rad1 (W : Fin 3 → ℂ) : ℝ := ‖(kw58R W : ℂ) - W 1‖

noncomputable def kw58Ang0 (W : Fin 3 → ℂ) : ℝ := ((kw58R W : ℂ) - W 0).arg

noncomputable def kw58Ang1 (W : Fin 3 → ℂ) : ℝ := ((kw58R W : ℂ) - W 1).arg

noncomputable def kw58Lam (W : Fin 3 → ℂ) : ℝ :=
  ‖W 2‖ * kw58R W / (kw58Rad0 W * kw58Rad1 W)

private noncomputable def kw58Q (W : Fin 3 → ℂ) : ℝ :=
  kw58R W * max (kw58Rad0 W) (kw58Rad1 W) /
    ((min (kw58Rad0 W) (kw58Rad1 W)) ^ 2 * (1 - kw58Lam W))

private noncomputable def kw58Eps (W : Fin 3 → ℂ) : ℝ :=
  max (Real.pi - kw58Ang0 W) (Real.pi - kw58Ang1 W)

lemma kw58Rad0_pos {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) : 0 < kw58Rad0 W := by
  have him : 0 < ((kw58R W : ℂ) - W 0).im := by simp [hW.1.2.1]
  have hne : (kw58R W : ℂ) - W 0 ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
  exact norm_pos_iff.mpr hne

lemma kw58Rad1_pos {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) : 0 < kw58Rad1 W := by
  have him : 0 < ((kw58R W : ℂ) - W 1).im := by simp [hW.1.2.2.1]
  have hne : (kw58R W : ℂ) - W 1 ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at him; exact lt_irrefl 0 him
  exact norm_pos_iff.mpr hne

lemma kw58Ang0_mem_Ioo {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) :
    kw58Ang0 W ∈ Set.Ioo 0 Real.pi := by
  have him : 0 < ((kw58R W : ℂ) - W 0).im := by simp [hW.1.2.1]
  refine ⟨?_, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hlt
  · have := (Complex.arg_eq_zero_iff.mp h0).2; linarith
  · have := Complex.arg_neg_iff.mp hlt; linarith

lemma kw58Ang1_mem_Ioo {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) :
    kw58Ang1 W ∈ Set.Ioo 0 Real.pi := by
  have him : 0 < ((kw58R W : ℂ) - W 1).im := by simp [hW.1.2.2.1]
  refine ⟨?_, Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with h0 | hlt
  · have := (Complex.arg_eq_zero_iff.mp h0).2; linarith
  · have := Complex.arg_neg_iff.mp hlt; linarith

lemma kw58Lam_mem_Ioo {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) :
    kw58Lam W ∈ Set.Ioo 0 1 := by
  have hspec := kw58R_spec hW
  have hR_pos := hspec.1
  have hr0 := kw58Rad0_pos hW
  have hr1 := kw58Rad1_pos hW
  have h2ne : W 2 ≠ 0 := fun h => by
    have him := hW.1.2.2.2
    rw [h, Complex.zero_im] at him
    exact lt_irrefl 0 him
  have hr2 : 0 < ‖W 2‖ := norm_pos_iff.mpr h2ne
  have hpos : 0 < kw58Lam W := by dsimp [kw58Lam]; positivity
  have hre : 0 < (kw58MixedSumLog 0 1 2 (kw58R W) W).re :=
    hW.1.1.2.2.2.1 (kw58R W) hspec.1 hspec.2
  rw [kw58MixedSumLog_re 0 1 2 hspec.1 W] at hre
  have hlog_eq : Real.log (kw58Rad0 W * kw58Rad1 W / (‖W 2‖ * kw58R W)) =
      Real.log ‖(kw58R W : ℂ) - W 0‖ + Real.log ‖(kw58R W : ℂ) - W 1‖ -
        Real.log ‖W 2‖ - Real.log (kw58R W) := by
    rw [Real.log_div (mul_pos hr0 hr1).ne' (mul_pos hr2 hspec.1).ne',
      Real.log_mul hr0.ne' hr1.ne', Real.log_mul hr2.ne' hspec.1.ne']
    change Real.log ‖(kw58R W : ℂ) - W 0‖ + Real.log ‖(kw58R W : ℂ) - W 1‖ -
      (Real.log ‖W 2‖ + Real.log (kw58R W)) = _
    ring
  have hlog_pos : 0 < Real.log (kw58Rad0 W * kw58Rad1 W / (‖W 2‖ * kw58R W)) := by linarith
  have hgt1 : 1 < kw58Rad0 W * kw58Rad1 W / (‖W 2‖ * kw58R W) :=
    (Real.log_pos_iff (div_pos (mul_pos hr0 hr1) (mul_pos hr2 hspec.1)).le).mp hlog_pos
  have hmul : ‖W 2‖ * kw58R W < kw58Rad0 W * kw58Rad1 W :=
    (one_lt_div (mul_pos hr2 hspec.1)).mp hgt1
  exact ⟨hpos, (div_lt_one (mul_pos hr0 hr1)).mpr hmul⟩

private lemma kw58Q_pos {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) : 0 < kw58Q W := by
  have hR := (kw58R_spec hW).1
  have hr0 := kw58Rad0_pos hW
  have hr1 := kw58Rad1_pos hW
  have hlam := kw58Lam_mem_Ioo hW
  have hmax : 0 < max (kw58Rad0 W) (kw58Rad1 W) := lt_max_of_lt_left hr0
  have hmin : 0 < min (kw58Rad0 W) (kw58Rad1 W) := lt_min hr0 hr1
  dsimp [kw58Q]
  exact div_pos (mul_pos hR hmax) (mul_pos (sq_pos_of_pos hmin) (sub_pos.mpr hlam.2))

private lemma kw58Eps_pos {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) : 0 < kw58Eps W :=
  lt_max_of_lt_left (sub_pos.mpr (kw58Ang0_mem_Ioo hW).2)

private lemma continuousOn_kw58Rad0 : ContinuousOn kw58Rad0 O_ppm_strict :=
  ((Complex.continuous_ofReal.continuousOn.comp continuousOn_kw58R (Set.mapsTo_univ _ _)).sub
    (continuous_apply 0).continuousOn).norm

private lemma continuousOn_kw58Rad1 : ContinuousOn kw58Rad1 O_ppm_strict :=
  ((Complex.continuous_ofReal.continuousOn.comp continuousOn_kw58R (Set.mapsTo_univ _ _)).sub
    (continuous_apply 1).continuousOn).norm

private lemma continuousOn_kw58Ang0 : ContinuousOn kw58Ang0 O_ppm_strict := by
  intro W hW
  have him : 0 < ((kw58R W : ℂ) - W 0).im := by simp [hW.1.2.1]
  have hs : ((kw58R W : ℂ) - W 0) ∈ Complex.slitPlane := Or.inr him.ne'
  have hc : ContinuousWithinAt (fun p : Fin 3 → ℂ => (kw58R p : ℂ) - p 0) O_ppm_strict W :=
    ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (continuousOn_kw58R W hW)).sub (continuous_apply 0).continuousWithinAt)
  exact ContinuousWithinAt.comp (g := Complex.arg)
    (Complex.continuousAt_arg hs).continuousWithinAt hc (Set.mapsTo_univ _ _)

private lemma continuousOn_kw58Ang1 : ContinuousOn kw58Ang1 O_ppm_strict := by
  intro W hW
  have him : 0 < ((kw58R W : ℂ) - W 1).im := by simp [hW.1.2.2.1]
  have hs : ((kw58R W : ℂ) - W 1) ∈ Complex.slitPlane := Or.inr him.ne'
  have hc : ContinuousWithinAt (fun p : Fin 3 → ℂ => (kw58R p : ℂ) - p 1) O_ppm_strict W :=
    ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
      (continuousOn_kw58R W hW)).sub (continuous_apply 1).continuousWithinAt)
  exact ContinuousWithinAt.comp (g := Complex.arg)
    (Complex.continuousAt_arg hs).continuousWithinAt hc (Set.mapsTo_univ _ _)

private lemma continuousOn_kw58Lam : ContinuousOn kw58Lam O_ppm_strict := by
  intro W hW
  have hr0 := kw58Rad0_pos hW
  have hr1 := kw58Rad1_pos hW
  have hnum : ContinuousWithinAt (fun p : Fin 3 → ℂ => ‖p 2‖ * kw58R p) O_ppm_strict W :=
    ((continuous_apply 2).continuousWithinAt.norm).mul (continuousOn_kw58R W hW)
  have hden : ContinuousWithinAt (fun p : Fin 3 → ℂ => kw58Rad0 p * kw58Rad1 p) O_ppm_strict W :=
    (continuousOn_kw58Rad0 W hW).mul (continuousOn_kw58Rad1 W hW)
  exact hnum.div hden (mul_pos hr0 hr1).ne'

private lemma continuousOn_kw58Q : ContinuousOn kw58Q O_ppm_strict := by
  intro W hW
  have hr0 := kw58Rad0_pos hW
  have hr1 := kw58Rad1_pos hW
  have hlam := kw58Lam_mem_Ioo hW
  have hmin : 0 < min (kw58Rad0 W) (kw58Rad1 W) := lt_min hr0 hr1
  have hnum : ContinuousWithinAt (fun p : Fin 3 → ℂ =>
      kw58R p * max (kw58Rad0 p) (kw58Rad1 p)) O_ppm_strict W :=
    (continuousOn_kw58R W hW).mul
      ((continuousOn_kw58Rad0 W hW).max (continuousOn_kw58Rad1 W hW))
  have hden : ContinuousWithinAt (fun p : Fin 3 → ℂ =>
      (min (kw58Rad0 p) (kw58Rad1 p)) ^ 2 * (1 - kw58Lam p)) O_ppm_strict W :=
    (((continuousOn_kw58Rad0 W hW).min (continuousOn_kw58Rad1 W hW)).pow 2).mul
      (continuousWithinAt_const.sub (continuousOn_kw58Lam W hW))
  exact hnum.div hden (mul_pos (sq_pos_of_pos hmin) (sub_pos.mpr hlam.2)).ne'

private lemma continuousOn_kw58Eps : ContinuousOn kw58Eps O_ppm_strict :=
  (continuous_fst.max continuous_snd).comp_continuousOn
    ((continuousOn_const.sub continuousOn_kw58Ang0).prodMk
      (continuousOn_const.sub continuousOn_kw58Ang1))

private lemma cutArg_leftShift3_eq_kw58Mixed_im {W : Fin 3 → ℂ} {s : ℝ} (hs : 0 < s) :
    cutArg (leftShift3 s W 0) + cutArg (leftShift3 s W 1) - cutArg (leftShift3 s W 2) =
      (kw58MixedSumLog 0 1 2 s W).im := by
  rw [kw58MixedSumLog_im 0 1 2 hs W]
  have h0 : -(leftShift3 s W 0) = (s : ℂ) - W 0 := by dsimp [leftShift3]; ring
  have h1 : -(leftShift3 s W 1) = (s : ℂ) - W 1 := by dsimp [leftShift3]; ring
  have h2 : -(leftShift3 s W 2) = -W 2 := rfl
  change (-leftShift3 s W 0).arg + (-leftShift3 s W 1).arg - (-leftShift3 s W 2).arg = _
  rw [h0, h1, h2]

private lemma kw58R_leftShift3 {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict)
    {s : ℝ} (hs0 : 0 ≤ s) (hsR : s < kw58R W) :
    leftShift3 s W ∈ O_ppm_strict ∧ kw58R (leftShift3 s W) = kw58R W - s := by
  have hs_kw := leftShift3_mem_O_ppm_KW58 hW.1 hs0
  have hs_strict : leftShift3 s W ∈ O_ppm_strict := by
    refine ⟨hs_kw, ?_⟩
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simpa [leftShift3_zero] using hW.2
    · rw [cutArg_leftShift3_eq_kw58Mixed_im hs_pos]
      exact (lt_kw58R_iff hW hs_pos).mp hsR
  have hRs : 0 < kw58R W - s := sub_pos.mpr hsR
  have him : (kw58MixedSumLog 0 1 2 (kw58R W - s) (leftShift3 s W)).im = 2 * Real.pi := by
    rw [kw58MixedSumLog_im 0 1 2 hRs (leftShift3 s W)]
    have h0 : ((kw58R W - s : ℝ) : ℂ) - leftShift3 s W 0 = (kw58R W : ℂ) - W 0 := by
      dsimp [leftShift3]; push_cast; ring
    have h1 : ((kw58R W - s : ℝ) : ℂ) - leftShift3 s W 1 = (kw58R W : ℂ) - W 1 := by
      dsimp [leftShift3]; push_cast; ring
    have h2 : -leftShift3 s W 2 = -W 2 := rfl
    rw [h0, h1, h2, ← kw58MixedSumLog_im 0 1 2 (kw58R_spec hW).1 W]
    exact (kw58R_spec hW).2
  exact ⟨hs_strict, kw58R_eq_of_im_eq hs_strict hRs him⟩

lemma leftShift3_at_kw58R_mem_O_ppm_eq {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict) :
    leftShift3 (kw58R W) W ∈ O_ppm_eq := by
  have hspec := kw58R_spec hW
  refine ⟨leftShift3_mem_O_ppm_KW58 hW.1 hspec.1.le, ?_⟩
  rw [cutArg_leftShift3_eq_kw58Mixed_im hspec.1, hspec.2]

private lemma leftShift3_gt_kw58R_mem_ballX {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict)
    {s : ℝ} (hs : kw58R W < s) :
    leftShift3 s W ∈ invExpMap3 '' TubeDomain ballXBase3 := by
  have hspec := kw58R_spec hW
  have hs_pos : 0 < s := hspec.1.trans hs
  have hs_kw := leftShift3_mem_O_ppm_KW58 hW.1 hs_pos.le
  refine mem_invExpMap3_ballX_of_cutArg hs_kw.1.1 ((O_ppm_KW58_mem_ballX_iff hs_kw).mpr ?_)
  rw [cutArg_leftShift3_eq_kw58Mixed_im hs_pos]
  exact (kw58R_lt_iff hW hs_pos).mp hs

private lemma kw58Params_leftShift3 {W : Fin 3 → ℂ} (hW : W ∈ O_ppm_strict)
    {s : ℝ} (hs0 : 0 ≤ s) (hsR : s < kw58R W) :
    kw58Rad0 (leftShift3 s W) = kw58Rad0 W ∧
    kw58Rad1 (leftShift3 s W) = kw58Rad1 W ∧
    kw58Ang0 (leftShift3 s W) = kw58Ang0 W ∧
    kw58Ang1 (leftShift3 s W) = kw58Ang1 W ∧
    kw58Eps (leftShift3 s W) = kw58Eps W ∧
    kw58Lam (leftShift3 s W) ≤ kw58Lam W ∧
    kw58Q (leftShift3 s W) ≤ kw58Q W := by
  obtain ⟨hstrict', hR'⟩ := kw58R_leftShift3 hW hs0 hsR
  have hR := (kw58R_spec hW).1
  have h0_eq : (kw58R (leftShift3 s W) : ℂ) - leftShift3 s W 0 = (kw58R W : ℂ) - W 0 := by
    rw [hR']; dsimp [leftShift3]; push_cast; ring
  have h1_eq : (kw58R (leftShift3 s W) : ℂ) - leftShift3 s W 1 = (kw58R W : ℂ) - W 1 := by
    rw [hR']; dsimp [leftShift3]; push_cast; ring
  have hr0 : kw58Rad0 (leftShift3 s W) = kw58Rad0 W := by dsimp [kw58Rad0]; rw [h0_eq]
  have hr1 : kw58Rad1 (leftShift3 s W) = kw58Rad1 W := by dsimp [kw58Rad1]; rw [h1_eq]
  have ha0 : kw58Ang0 (leftShift3 s W) = kw58Ang0 W := by dsimp [kw58Ang0]; rw [h0_eq]
  have ha1 : kw58Ang1 (leftShift3 s W) = kw58Ang1 W := by dsimp [kw58Ang1]; rw [h1_eq]
  have heps : kw58Eps (leftShift3 s W) = kw58Eps W := by dsimp [kw58Eps]; rw [ha0, ha1]
  have hlam : kw58Lam (leftShift3 s W) ≤ kw58Lam W := by
    dsimp [kw58Lam]
    rw [hr0, hr1, hR']
    change ‖W 2‖ * (kw58R W - s) / (kw58Rad0 W * kw58Rad1 W) ≤
      ‖W 2‖ * kw58R W / (kw58Rad0 W * kw58Rad1 W)
    refine div_le_div_of_nonneg_right ?_ (mul_pos (kw58Rad0_pos hW) (kw58Rad1_pos hW)).le
    exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have hQ : kw58Q (leftShift3 s W) ≤ kw58Q W := by
    dsimp [kw58Q]
    rw [hr0, hr1, hR']
    have hlam0 := kw58Lam_mem_Ioo hW
    have hlam' := kw58Lam_mem_Ioo hstrict'
    have hmin_pos : 0 < min (kw58Rad0 W) (kw58Rad1 W) ^ 2 :=
      sq_pos_of_pos (lt_min (kw58Rad0_pos hW) (kw58Rad1_pos hW))
    have hnum : (kw58R W - s) * max (kw58Rad0 W) (kw58Rad1 W) ≤
        kw58R W * max (kw58Rad0 W) (kw58Rad1 W) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (le_max_of_le_left (kw58Rad0_pos hW).le)
    have hden_pos : 0 < min (kw58Rad0 W) (kw58Rad1 W) ^ 2 * (1 - kw58Lam W) :=
      mul_pos hmin_pos (sub_pos.mpr hlam0.2)
    have hden_le : min (kw58Rad0 W) (kw58Rad1 W) ^ 2 * (1 - kw58Lam W) ≤
        min (kw58Rad0 W) (kw58Rad1 W) ^ 2 * (1 - kw58Lam (leftShift3 s W)) :=
      mul_le_mul_of_nonneg_left (by linarith) hmin_pos.le
    calc (kw58R W - s) * max (kw58Rad0 W) (kw58Rad1 W) /
          (min (kw58Rad0 W) (kw58Rad1 W) ^ 2 * (1 - kw58Lam (leftShift3 s W)))
        ≤ (kw58R W - s) * max (kw58Rad0 W) (kw58Rad1 W) /
            (min (kw58Rad0 W) (kw58Rad1 W) ^ 2 * (1 - kw58Lam W)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (sub_pos.mpr hsR).le (le_max_of_le_left (kw58Rad0_pos hW).le))
            hden_pos hden_le
      _ ≤ kw58R W * max (kw58Rad0 W) (kw58Rad1 W) /
            (min (kw58Rad0 W) (kw58Rad1 W) ^ 2 * (1 - kw58Lam W)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
  exact ⟨hr0, hr1, ha0, ha1, heps, hlam, hQ⟩

structure PPMDiscParams where
  R : ℝ
  r₀ : ℝ
  r₁ : ℝ
  r₂ : ℝ
  a₀ : ℝ
  a₁ : ℝ
  ov : ℝ
  e₀ : ℝ
  e₁ : ℝ
  ρ : ℝ
  w_sm : ℝ
  K : ℕ

noncomputable def ppmAHi0 (p : PPMDiscParams) : ℝ :=
  (1 - p.e₀) * Real.pi

noncomputable def ppmAHi1 (p : PPMDiscParams) : ℝ :=
  (1 - p.e₁) * Real.pi

noncomputable def ppmASum (p : PPMDiscParams) : ℝ :=
  (p.a₀ + p.a₁ - 2 * p.ov * (ppmAHi0 p + ppmAHi1 p)) / (1 - 2 * p.ov)

noncomputable def ppmALo0 (p : PPMDiscParams) : ℝ :=
  ppmASum p - ppmAHi1 p

noncomputable def ppmALo1 (p : PPMDiscParams) : ℝ :=
  ppmASum p - ppmAHi0 p

noncomputable def ppmFHi0 (p : PPMDiscParams) : ℝ :=
  (p.a₀ - ppmALo0 p) / (ppmAHi0 p - ppmALo0 p)

noncomputable def ppmFLo1 (p : PPMDiscParams) : ℝ :=
  (ppmAHi1 p - p.a₁) / (ppmAHi1 p - ppmALo1 p)

noncomputable def ppmC (p : PPMDiscParams) : ℝ :=
  (ppmAHi0 p - ppmALo0 p) / Real.pi

noncomputable def ppmCH (p : PPMDiscParams) : ℝ :=
  (39 / 40 : ℝ) * (p.e₀ + p.e₁)

noncomputable def ppmU0 (p : PPMDiscParams) (u : ℂ) : ℂ :=
  ((1 - ppmFHi0 p : ℝ) : ℂ) * arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u -
    ((ppmFHi0 p : ℝ) : ℂ) * arcLogSafe (ppmFHi0 p) 1 p.ρ p.w_sm p.K u

noncomputable def ppmU1 (p : PPMDiscParams) (u : ℂ) : ℂ :=
  let urot := u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I))
  ((1 - ppmFLo1 p : ℝ) : ℂ) * arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K urot -
    ((ppmFLo1 p : ℝ) : ℂ) * arcLogSafe (ppmFLo1 p) 1 p.ρ p.w_sm p.K urot

noncomputable def ppmHv (p : PPMDiscParams) (u : ℂ) : ℂ :=
  ((ppmCH p : ℝ) : ℂ) *
    (arcLogSafe (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm p.K u +
      arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2) p.ρ p.w_sm p.K u -
      Complex.I * Real.pi * ((4 * p.ov : ℝ) : ℂ))

noncomputable def ppmAng0 (p : PPMDiscParams) (u : ℂ) : ℂ :=
  Complex.I * (p.a₀ : ℂ) + ((ppmC p : ℝ) : ℂ) * ppmU0 p u

noncomputable def ppmAng1 (p : PPMDiscParams) (u : ℂ) : ℂ :=
  Complex.I * (p.a₁ : ℂ) - ((ppmC p : ℝ) : ℂ) * ppmU1 p u

noncomputable def ppmAng2 (p : PPMDiscParams) (u : ℂ) : ℂ :=
  ppmAng0 p u + ppmAng1 p u + ppmHv p u

noncomputable def ppmDisc (p : PPMDiscParams) (u : ℂ) : Fin 3 → ℂ :=
  ![(p.R : ℂ) - (p.r₀ : ℂ) * Complex.exp (ppmAng0 p u),
    (p.R : ℂ) - (p.r₁ : ℂ) * Complex.exp (ppmAng1 p u),
    -(p.r₂ : ℂ) * Complex.exp (ppmAng2 p u)]

noncomputable def ppmErr (p : PPMDiscParams) : ℝ :=
  2 * ((1 - p.ρ) / (1 + p.ρ)) / Real.sin (Real.pi * (p.ov / 10))

noncomputable def ppmBRe (p : PPMDiscParams) : ℝ :=
  12 + 2 * |Real.log p.w_sm|

structure PPMValid (p : PPMDiscParams) : Prop where
  hR_nonneg : 0 ≤ p.R
  hr₀_pos : 0 < p.r₀
  hr₁_pos : 0 < p.r₁
  hr₂_pos : 0 < p.r₂
  hr₂_le : p.r₂ * p.R ≤ p.r₀ * p.r₁
  ha₀_pos : 0 < p.a₀
  ha₀_lt : p.a₀ < Real.pi
  ha₁_pos : 0 < p.a₁
  ha₁_lt : p.a₁ < Real.pi
  ha_sum : Real.pi < p.a₀ + p.a₁
  he₀_pos : 0 < p.e₀
  he₁_pos : 0 < p.e₁
  he_sum_small : p.e₀ + p.e₁ ≤ 1 / 8
  he₀_lt : p.e₀ * Real.pi < Real.pi - p.a₀
  he₁_lt : p.e₁ * Real.pi < Real.pi - p.a₁
  hov_pos : 0 < p.ov
  hov_lt : p.ov < 1 / 20
  hov_sum : 4 * p.ov * Real.pi < (p.a₀ + p.a₁ - Real.pi) / 2
  hov_gap : 2 * p.ov < min (ppmFLo1 p) (1 - ppmFHi0 p)
  hw_pos : 0 < p.w_sm
  hw_le : p.w_sm ≤ p.ov / 10
  hw_half : p.w_sm ≤ 1 / 2
  hρ_lo : 1 / 2 < p.ρ
  hρ_hi : p.ρ < 1
  hK_ge : 3 ≤ p.K
  hK_log : (3 : ℝ) * |Real.log (1 - p.ρ)| ≤ (p.K : ℝ)
  herr_small : (2 * ppmC p + 2 * ppmCH p) * ppmErr p <
    min ((p.a₀ + p.a₁ - Real.pi) / 8) ((p.e₀ + p.e₁) * Real.pi / 80)
  herr_sum : (2 * ppmC p + 2 * ppmCH p) * ppmErr p <
    (2 * Real.pi - (p.a₀ + p.a₁)) / 4

lemma ppmAHi0_lt_pi {p : PPMDiscParams} (hp : PPMValid p) : ppmAHi0 p < Real.pi := by
  dsimp [ppmAHi0]
  have := hp.he₀_pos
  nlinarith [Real.pi_pos]

lemma ppmAHi1_lt_pi {p : PPMDiscParams} (hp : PPMValid p) : ppmAHi1 p < Real.pi := by
  dsimp [ppmAHi1]
  have := hp.he₁_pos
  nlinarith [Real.pi_pos]

private lemma ppmAHi0_gt_a₀ {p : PPMDiscParams} (hp : PPMValid p) : p.a₀ < ppmAHi0 p := by
  dsimp [ppmAHi0]
  linarith [hp.he₀_lt]

private lemma ppmAHi1_gt_a₁ {p : PPMDiscParams} (hp : PPMValid p) : p.a₁ < ppmAHi1 p := by
  dsimp [ppmAHi1]
  linarith [hp.he₁_lt]

lemma ppmASum_ge {p : PPMDiscParams} (hp : PPMValid p) :
    p.a₀ + p.a₁ - 4 * p.ov * Real.pi ≤ ppmASum p := by
  have hov1_pos : 0 < 1 - 2 * p.ov := by linarith [hp.hov_lt]
  dsimp [ppmASum]
  rw [le_div_iff₀ hov1_pos]
  have h0 := ppmAHi0_lt_pi hp
  have h1 := ppmAHi1_lt_pi hp
  have h2 : 2 * p.ov * (ppmAHi0 p + ppmAHi1 p) ≤ 4 * p.ov * Real.pi := by
    nlinarith [hp.hov_pos]
  have h4 : 0 ≤ p.ov * (2 * (p.a₀ + p.a₁) - 8 * p.ov * Real.pi) :=
    mul_nonneg hp.hov_pos.le (by nlinarith [hp.ha_sum, hp.hov_lt, Real.pi_pos])
  linarith

lemma ppmALo0_pos {p : PPMDiscParams} (hp : PPMValid p) : 0 < ppmALo0 p := by
  dsimp [ppmALo0]
  have hgt : Real.pi < ppmASum p := by linarith [ppmASum_ge hp, hp.hov_sum, hp.ha_sum]
  linarith [ppmAHi1_lt_pi hp]

lemma ppmALo1_pos {p : PPMDiscParams} (hp : PPMValid p) : 0 < ppmALo1 p := by
  dsimp [ppmALo1]
  have hgt : Real.pi < ppmASum p := by linarith [ppmASum_ge hp, hp.hov_sum, hp.ha_sum]
  linarith [ppmAHi0_lt_pi hp]

lemma ppmAHi_sub_ppmALo_eq (p : PPMDiscParams) :
    ppmAHi0 p - ppmALo0 p = ppmAHi1 p - ppmALo1 p ∧
      ppmAHi0 p - ppmALo0 p = ppmAHi0 p + ppmAHi1 p - ppmASum p := by
  dsimp [ppmALo0, ppmALo1]
  exact ⟨by ring, by ring⟩

private lemma ppmAHi0_sub_ppmALo0 {p : PPMDiscParams} (hp : PPMValid p) :
    ppmAHi0 p - ppmALo0 p = (ppmAHi0 p + ppmAHi1 p - p.a₀ - p.a₁) / (1 - 2 * p.ov) := by
  have hov1 : 1 - 2 * p.ov ≠ 0 := by linarith [hp.hov_lt]
  dsimp [ppmALo0, ppmASum]
  field_simp [hov1]
  ring

private lemma ppmAHi0_sub_ppmALo0_pos {p : PPMDiscParams} (hp : PPMValid p) :
    0 < ppmAHi0 p - ppmALo0 p := by
  rw [ppmAHi0_sub_ppmALo0 hp]
  exact div_pos (by linarith [ppmAHi0_gt_a₀ hp, ppmAHi1_gt_a₁ hp]) (by linarith [hp.hov_lt])

lemma ppmC_pos {p : PPMDiscParams} (hp : PPMValid p) : 0 < ppmC p :=
  div_pos (ppmAHi0_sub_ppmALo0_pos hp) Real.pi_pos

lemma ppmC_lt_one {p : PPMDiscParams} (hp : PPMValid p) : ppmC p < 1 := by
  dsimp [ppmC]
  rw [div_lt_one Real.pi_pos]
  linarith [ppmAHi0_lt_pi hp, ppmALo0_pos hp]

lemma ppmK_pos {p : PPMDiscParams} (hp : PPMValid p) : 0 < p.K :=
  lt_of_lt_of_le (by norm_num) hp.hK_ge

lemma ppmFHi0_sub_ppmFLo1 {p : PPMDiscParams} (hp : PPMValid p) :
    ppmFHi0 p - ppmFLo1 p = 2 * p.ov := by
  have hden : ppmAHi0 p - ppmALo0 p ≠ 0 := (ppmAHi0_sub_ppmALo0_pos hp).ne'
  have hov1 : 1 - 2 * p.ov ≠ 0 := by linarith [hp.hov_lt]
  have heq := (ppmAHi_sub_ppmALo_eq p).1
  dsimp [ppmFHi0, ppmFLo1]
  rw [← heq, div_sub_div_same, div_eq_iff hden, ppmAHi0_sub_ppmALo0 hp]
  dsimp [ppmALo0, ppmASum]
  field_simp [hov1]
  ring

private lemma ppmFHi0_mem_Ioo {p : PPMDiscParams} (hp : PPMValid p) :
    ppmFHi0 p ∈ Set.Ioo (2 * p.ov) 1 := by
  have h1 : 2 * p.ov < ppmFLo1 p := lt_of_lt_of_le hp.hov_gap (min_le_left _ _)
  have h2 : 2 * p.ov < 1 - ppmFHi0 p := lt_of_lt_of_le hp.hov_gap (min_le_right _ _)
  have heq := ppmFHi0_sub_ppmFLo1 hp
  exact ⟨by linarith [hp.hov_pos], by linarith [hp.hov_pos]⟩

private lemma ppmFLo1_mem_Ioo {p : PPMDiscParams} (hp : PPMValid p) :
    ppmFLo1 p ∈ Set.Ioo 0 (1 - 2 * p.ov) := by
  have h1 : 2 * p.ov < ppmFLo1 p := lt_of_lt_of_le hp.hov_gap (min_le_left _ _)
  have h2 : 2 * p.ov < 1 - ppmFHi0 p := lt_of_lt_of_le hp.hov_gap (min_le_right _ _)
  have heq := ppmFHi0_sub_ppmFLo1 hp
  exact ⟨by linarith [hp.hov_pos], by linarith [hp.hov_pos]⟩

lemma ppmFHi0_w_sm_ok {p : PPMDiscParams} (hp : PPMValid p) :
    p.w_sm < ppmFHi0 p ∧ ppmFHi0 p + p.w_sm < 1 := by
  have h1 : 2 * p.ov < ppmFLo1 p := lt_of_lt_of_le hp.hov_gap (min_le_left _ _)
  have h2 : 2 * p.ov < 1 - ppmFHi0 p := lt_of_lt_of_le hp.hov_gap (min_le_right _ _)
  have heq := ppmFHi0_sub_ppmFLo1 hp
  exact ⟨by linarith [hp.hw_le, hp.hov_pos], by linarith [hp.hw_le, hp.hov_pos]⟩

lemma ppmFLo1_w_sm_ok {p : PPMDiscParams} (hp : PPMValid p) :
    p.w_sm < ppmFLo1 p ∧ ppmFLo1 p + p.w_sm < 1 := by
  have h1 : 2 * p.ov < ppmFLo1 p := lt_of_lt_of_le hp.hov_gap (min_le_left _ _)
  have h2 : 2 * p.ov < 1 - ppmFHi0 p := lt_of_lt_of_le hp.hov_gap (min_le_right _ _)
  have heq := ppmFHi0_sub_ppmFLo1 hp
  exact ⟨by linarith [hp.hw_le, hp.hov_pos], by linarith [hp.hw_le, hp.hov_pos]⟩

lemma ppmAng0_eq {p : PPMDiscParams} (hp : PPMValid p) (u : ℂ) :
    ppmAng0 p u = Complex.I * (ppmALo0 p : ℂ) +
      ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u := by
  have hK : 0 < p.K := ppmK_pos hp
  have hcompl := arcLogSafe_compl 0 (ppmFHi0 p) p.ρ p.w_sm hK u
  rw [zero_add] at hcompl
  have hU : ppmU0 p u = arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u -
      ((ppmFHi0 p : ℝ) : ℂ) * (Complex.I * Real.pi) := by
    dsimp [ppmU0]
    have hsub : arcLogSafe (ppmFHi0 p) 1 p.ρ p.w_sm p.K u =
        Complex.I * Real.pi - arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u := eq_sub_of_add_eq' hcompl
    rw [hsub]
    push_cast
    ring
  have ha : (p.a₀ : ℂ) - ((ppmC p : ℝ) : ℂ) * ((ppmFHi0 p : ℝ) : ℂ) * Real.pi =
      (ppmALo0 p : ℂ) := by
    have hden : ppmAHi0 p - ppmALo0 p ≠ 0 := (ppmAHi0_sub_ppmALo0_pos hp).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    norm_cast
    dsimp [ppmC, ppmFHi0]
    field_simp [hden, hpi]
    ring
  dsimp [ppmAng0]
  rw [hU]
  calc Complex.I * (p.a₀ : ℂ) +
        ((ppmC p : ℝ) : ℂ) *
          (arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u -
            ((ppmFHi0 p : ℝ) : ℂ) * (Complex.I * Real.pi))
      = Complex.I * ((p.a₀ : ℂ) - ((ppmC p : ℝ) : ℂ) * ((ppmFHi0 p : ℝ) : ℂ) * Real.pi) +
          ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u := by ring
    _ = Complex.I * (ppmALo0 p : ℂ) +
          ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u := by rw [ha]

lemma ppmAng1_eq {p : PPMDiscParams} (hp : PPMValid p) (u : ℂ) :
    ppmAng1 p u = Complex.I * (ppmAHi1 p : ℂ) -
      ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K
        (u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I))) := by
  have hK : 0 < p.K := ppmK_pos hp
  let urot := u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I))
  have hcompl := arcLogSafe_compl 0 (ppmFLo1 p) p.ρ p.w_sm hK urot
  rw [zero_add] at hcompl
  have hU : ppmU1 p u = arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K urot -
      ((ppmFLo1 p : ℝ) : ℂ) * (Complex.I * Real.pi) := by
    dsimp [ppmU1]
    change ((1 - ppmFLo1 p : ℝ) : ℂ) * arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K urot -
        ((ppmFLo1 p : ℝ) : ℂ) * arcLogSafe (ppmFLo1 p) 1 p.ρ p.w_sm p.K urot = _
    have hsub : arcLogSafe (ppmFLo1 p) 1 p.ρ p.w_sm p.K urot =
        Complex.I * Real.pi - arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K urot :=
      eq_sub_of_add_eq' hcompl
    rw [hsub]
    push_cast
    ring
  have ha : (p.a₁ : ℂ) + ((ppmC p : ℝ) : ℂ) * ((ppmFLo1 p : ℝ) : ℂ) * Real.pi =
      (ppmAHi1 p : ℂ) := by
    have hden : ppmAHi1 p - ppmALo1 p ≠ 0 := by
      rw [← (ppmAHi_sub_ppmALo_eq p).1]
      exact (ppmAHi0_sub_ppmALo0_pos hp).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    norm_cast
    have heq := (ppmAHi_sub_ppmALo_eq p).1
    dsimp [ppmC, ppmFLo1]
    rw [heq]
    field_simp [hden, hpi]
    ring
  dsimp [ppmAng1]
  rw [hU]
  calc Complex.I * (p.a₁ : ℂ) -
        ((ppmC p : ℝ) : ℂ) *
          (arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K urot -
            ((ppmFLo1 p : ℝ) : ℂ) * (Complex.I * Real.pi))
      = Complex.I * ((p.a₁ : ℂ) + ((ppmC p : ℝ) : ℂ) * ((ppmFLo1 p : ℝ) : ℂ) * Real.pi) -
          ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K urot := by ring
    _ = Complex.I * (ppmAHi1 p : ℂ) -
          ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFLo1 p) p.ρ p.w_sm p.K urot := by rw [ha]

lemma ppmDisc_zero {p : PPMDiscParams} (hp : PPMValid p) :
    ppmDisc p 0 =
      ![(p.R : ℂ) - (p.r₀ : ℂ) * Complex.exp (Complex.I * (p.a₀ : ℂ)),
        (p.R : ℂ) - (p.r₁ : ℂ) * Complex.exp (Complex.I * (p.a₁ : ℂ)),
        -(p.r₂ : ℂ) * Complex.exp (Complex.I * ((p.a₀ : ℂ) + (p.a₁ : ℂ)))] := by
  have hK : 0 < p.K := ppmK_pos hp
  have hu0 : ppmU0 p 0 = 0 := by
    dsimp [ppmU0]
    rw [arcLogSafe_zero 0 (ppmFHi0 p) p.ρ p.w_sm hK,
      arcLogSafe_zero (ppmFHi0 p) 1 p.ρ p.w_sm hK]
    push_cast; ring
  have hu1 : ppmU1 p 0 = 0 := by
    dsimp [ppmU1]
    rw [zero_mul, arcLogSafe_zero 0 (ppmFLo1 p) p.ρ p.w_sm hK,
      arcLogSafe_zero (ppmFLo1 p) 1 p.ρ p.w_sm hK]
    push_cast; ring
  have hhv : ppmHv p 0 = 0 := by
    dsimp [ppmHv]
    rw [arcLogSafe_zero (-p.ov / 2) (3 * p.ov / 2) p.ρ p.w_sm hK,
      arcLogSafe_zero (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2) p.ρ p.w_sm hK]
    push_cast; ring
  have ha0 : ppmAng0 p 0 = Complex.I * (p.a₀ : ℂ) := by
    dsimp [ppmAng0]; rw [hu0, mul_zero, add_zero]
  have ha1 : ppmAng1 p 0 = Complex.I * (p.a₁ : ℂ) := by
    dsimp [ppmAng1]; rw [hu1, mul_zero, sub_zero]
  have ha2 : ppmAng2 p 0 = Complex.I * ((p.a₀ : ℂ) + (p.a₁ : ℂ)) := by
    dsimp [ppmAng2]; rw [ha0, ha1, hhv, add_zero]; ring
  dsimp [ppmDisc]
  rw [ha0, ha1, ha2]

lemma contDiffOn_ppmDisc {p : PPMDiscParams} (hp : PPMValid p) :
    ContDiffOn ℂ 1 (ppmDisc p) (Metric.ball 0 p.ρ⁻¹) := by
  have hρ : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hrot : ContDiffOn ℂ 1
      (fun u : ℂ => u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))
      (Metric.ball 0 p.ρ⁻¹) :=
    (contDiffOn_id.mul contDiffOn_const)
  have hmaps : Set.MapsTo
      (fun u : ℂ => u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)))
      (Metric.ball 0 p.ρ⁻¹) (Metric.ball 0 p.ρ⁻¹) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    rw [norm_mul]
    have hnorm : ‖Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I))‖ = 1 := by
      rw [show -(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I) =
          ((-(2 * Real.pi * p.ov) : ℝ) : ℂ) * Complex.I from by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hnorm, mul_one]
    exact hu
  have hcU0 : ContDiffOn ℂ 1 (ppmU0 p) (Metric.ball 0 p.ρ⁻¹) :=
    (contDiffOn_const.mul (contDiffOn_arcLogSafe 0 (ppmFHi0 p) hρ p.w_sm p.K)).sub
      (contDiffOn_const.mul (contDiffOn_arcLogSafe (ppmFHi0 p) 1 hρ p.w_sm p.K))
  have hcU1 : ContDiffOn ℂ 1 (ppmU1 p) (Metric.ball 0 p.ρ⁻¹) :=
    (contDiffOn_const.mul
      ((contDiffOn_arcLogSafe 0 (ppmFLo1 p) hρ p.w_sm p.K).comp hrot hmaps)).sub
      (contDiffOn_const.mul
        ((contDiffOn_arcLogSafe (ppmFLo1 p) 1 hρ p.w_sm p.K).comp hrot hmaps))
  have hcHv : ContDiffOn ℂ 1 (ppmHv p) (Metric.ball 0 p.ρ⁻¹) :=
    contDiffOn_const.mul
      (((contDiffOn_arcLogSafe (-p.ov / 2) (3 * p.ov / 2) hρ p.w_sm p.K).add
        (contDiffOn_arcLogSafe (ppmFHi0 p - 3 * p.ov / 2) (ppmFHi0 p + p.ov / 2)
          hρ p.w_sm p.K)).sub contDiffOn_const)
  have hcA0 : ContDiffOn ℂ 1 (ppmAng0 p) (Metric.ball 0 p.ρ⁻¹) :=
    contDiffOn_const.add (contDiffOn_const.mul hcU0)
  have hcA1 : ContDiffOn ℂ 1 (ppmAng1 p) (Metric.ball 0 p.ρ⁻¹) :=
    contDiffOn_const.sub (contDiffOn_const.mul hcU1)
  have hcA2 : ContDiffOn ℂ 1 (ppmAng2 p) (Metric.ball 0 p.ρ⁻¹) :=
    (hcA0.add hcA1).add hcHv
  rw [contDiffOn_pi]
  intro k
  fin_cases k
  · exact contDiffOn_const.sub (contDiffOn_const.mul hcA0.cexp)
  · exact contDiffOn_const.sub (contDiffOn_const.mul hcA1.cexp)
  · exact contDiffOn_const.mul hcA2.cexp

lemma ppmRot_mem_closedBall {p : PPMDiscParams} {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    u * Complex.exp (-(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I)) ∈
      Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
  rw [norm_mul, show -(((2 * Real.pi * p.ov : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi * p.ov) : ℝ) : ℂ) * Complex.I from by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hu

lemma ppmAng0_im_mem_Ioo {p : PPMDiscParams} (hp : PPMValid p) {u : ℂ}
    (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    (ppmAng0 p u).im ∈ Set.Ioo (ppmALo0 p) (ppmAHi0 p) := by
  have hK : 0 < p.K := ppmK_pos hp
  have hρ0 : 0 < p.ρ := by linarith [hp.hρ_lo]
  have hok := ppmFHi0_w_sm_ok hp
  have him := arcLogSafe_im_mem_Ioo_closedBall (a := 0) (b := ppmFHi0 p)
    hK hp.hw_pos (by linarith [hok.1]) (by linarith [hok.2]) hρ0 hp.hρ_hi hu
  rw [ppmAng0_eq hp u]
  have hre : (Complex.I * (ppmALo0 p : ℂ) +
      ((ppmC p : ℝ) : ℂ) * arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u).im =
      ppmALo0 p + ppmC p * (arcLogSafe 0 (ppmFHi0 p) p.ρ p.w_sm p.K u).im := by
    simp [Complex.add_im, Complex.mul_im]
  rw [hre]
  have hC := ppmC_pos hp
  have hCpi : ppmC p * Real.pi = ppmAHi0 p - ppmALo0 p := by
    dsimp [ppmC]; field_simp [Real.pi_ne_zero]
  exact ⟨by nlinarith [him.1], by nlinarith [him.2]⟩


end

end QFT
