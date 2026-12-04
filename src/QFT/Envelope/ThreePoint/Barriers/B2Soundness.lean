import QFT.Envelope.ThreePoint.Trimming
import QFT.Envelope.ThreePoint.Barriers.NormAndError

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

lemma b2HartogsDisc_base_mem_global {W : Fin 3 → ℂ} (hW : W ∈ b2BaseB0)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    b2HartogsDisc W u ∈ globalInvExtDomain3 := by
  rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
  have hZ_strip := b2_logBase_sub_strip (by norm_num) (by norm_num) (by norm_num) ⟨t, ht, hdist⟩
  dsimp [b2HartogsDisc]
  rw [invLogMap3_invExpMap3 hZ_strip]
  exact Or.inr (b2_large_t_mem_bochner ⟨by linarith [ht.1], by linarith [ht.2]⟩ hdist hu)

private lemma s62_evalUc_norm_le {ch alo ahi bc : Int} (hch_nn : 0 ≤ ch) (hch_le : ch ≤ 3)
    (hdiff : s62Abs (s62D * s62D - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2 * s62D) :
    ‖s62ToC (s62EvalUc ch alo ahi bc)‖ ≤ 1001 / 1000 := by
  have habs := hdiff
  dsimp [s62Abs] at habs
  have hsq_le : ((5 * (alo + ahi)) ^ 2 + bc ^ 2 : Int) ≤ s62D * s62D + 2 * s62D := by
    split_ifs at habs <;> omega
  have hc_sq : ‖s62ToC (s62EvalUc ch alo ahi bc)‖ ^ 2 ≤ (1001 / 1000 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hch_cases : ch = 0 ∨ ch = 1 ∨ ch = 2 ∨ ch = 3 := by omega
    have h_eq : (s62ToC (s62EvalUc ch alo ahi bc)).re *
          (s62ToC (s62EvalUc ch alo ahi bc)).re +
        (s62ToC (s62EvalUc ch alo ahi bc)).im *
          (s62ToC (s62EvalUc ch alo ahi bc)).im =
        ((((5 * (alo + ahi)) ^ 2 + bc ^ 2 : Int) : ℝ)) / 1000000000000 := by
      rcases hch_cases with rfl | rfl | rfl | rfl <;>
        · simp [s62EvalUc, s62ToC, s62Scale]; ring
    rw [h_eq]
    have h_r : (((5 * (alo + ahi)) ^ 2 + bc ^ 2 : Int) : ℝ) ≤ (1000000 ^ 2 + 2 * 1000000 : ℝ) := by
      exact_mod_cast hsq_le
    linarith [h_r]
  nlinarith [norm_nonneg (s62ToC (s62EvalUc ch alo ahi bc))]

private lemma s62_div_int_toC_err (z : S62C) {k : Int} (hk : 0 < k) :
    s62Norm1 (s62ToC (z.1 / k, z.2 / k) - (1 / (k : ℂ)) * s62ToC z) ≤ s62Scale 2 := by
  have h1 := s62_abs_ediv_sub_le (n := z.1) hk
  have h2 := s62_abs_ediv_sub_le (n := z.2) hk
  have hck : (1 / (k : ℂ)) = (((1 / (k : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  have hr : ((1 / (k : ℂ)) * s62ToC z).re = s62Scale z.1 / (k : ℝ) := by
    rw [hck, Complex.re_ofReal_mul]; simp [s62ToC, s62Scale]; ring
  have hi : ((1 / (k : ℂ)) * s62ToC z).im = s62Scale z.2 / (k : ℝ) := by
    rw [hck, Complex.im_ofReal_mul]; simp [s62ToC, s62Scale]; ring
  have hre_eq : (s62ToC (z.1 / k, z.2 / k) - (1 / (k : ℂ)) * s62ToC z).re =
      (((z.1 / k : Int) : ℝ) - (z.1 : ℝ) / (k : ℝ)) / 1000000 := by
    rw [Complex.sub_re, hr]; simp [s62ToC, s62Scale]; ring
  have him_eq : (s62ToC (z.1 / k, z.2 / k) - (1 / (k : ℂ)) * s62ToC z).im =
      (((z.2 / k : Int) : ℝ) - (z.2 : ℝ) / (k : ℝ)) / 1000000 := by
    rw [Complex.sub_im, hi]; simp [s62ToC, s62Scale]; ring
  have hnorm_def : s62Norm1 (s62ToC (z.1 / k, z.2 / k) - (1 / (k : ℂ)) * s62ToC z) =
      |(s62ToC (z.1 / k, z.2 / k) - (1 / (k : ℂ)) * s62ToC z).re| +
      |(s62ToC (z.1 / k, z.2 / k) - (1 / (k : ℂ)) * s62ToC z).im| := rfl
  rw [hnorm_def, hre_eq, him_eq, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
  dsimp [s62Scale]; linarith [h1, h2]

private lemma s62_b2V1_eq (k : Fin 3) : s62ToC (s62B2V1 k.1) = b2V1 k := by
  rcases s62_fin3_cases k with rfl | rfl | rfl <;>
    · apply Complex.ext <;> (simp [s62B2V1, b2V1, s62Vec3, s62ToC, s62Scale]; norm_num)

private lemma s62_b2V2_eq (k : Fin 3) : s62ToC (s62B2V2 k.1) = b2V2 k := by
  rcases s62_fin3_cases k with rfl | rfl | rfl <;>
    · apply Complex.ext <;> (simp [s62B2V2, b2V2, s62Vec3, s62ToC, s62Scale]; norm_num)

private lemma s62_b2WBase_eq (k : Fin 3) : s62ToC (s62B2WBase k.1) = witnessCutMinusGlobal3 k := by
  rcases s62_fin3_cases k with rfl | rfl | rfl
  · apply Complex.ext <;>
      (simp [s62B2WBase, b2_witnessCutMinusGlobal3_apply.1, s62ToC, s62Scale]; norm_num)
  · apply Complex.ext <;>
      (simp [s62B2WBase, b2_witnessCutMinusGlobal3_apply.2.1, s62ToC, s62Scale]; norm_num)
  · apply Complex.ext <;>
      (simp [s62B2WBase, b2_witnessCutMinusGlobal3_apply.2.2, s62ToC, s62Scale]; norm_num)

private lemma s62B2CheckLogBochAllT_sound {ch alo ahi bc ru : Int}
    (hch_nn : 0 ≤ ch) (hch_le : ch ≤ 3)
    (hdiff : s62Abs (s62D * s62D - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2 * s62D)
    (hru_nn : 0 ≤ ru) (hru_le : ru ≤ 100000)
    {u : ℂ} (hu_norm : ‖u‖ = 1)
    (hu_err : s62Norm1 (u - s62ToC (s62EvalUc ch alo ahi bc)) ≤ s62Scale ru)
    {Z : Fin 3 → ℂ} {t : ℝ} (ht_lo : -2 / 1000 < t) (ht_hi : t < 13 / 20)
    (hdist : ∀ k : Fin 3, dist (Z k) (b2SlideLog t k) < 1 / 10000000)
    (hchk : let uc := s62EvalUc ch alo ahi bc; let u2 := s62CmulD uc uc
      s62B2CheckLogBochAllT (s62B2ZOff uc u2 0) (s62B2ZOff uc u2 1)
        (s62B2ZOff uc u2 2) ru = true) :
    invExpMap3 (fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k) ∈ bochnerInvDomain3 := by
  set uc := s62EvalUc ch alo ahi bc
  set u2 := s62CmulD uc uc
  dsimp only [s62B2CheckLogBochAllT] at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hb0, hb1, hb2, hd01, hd02, hd12, hsum_hi, hsum_lo⟩
  change max _ _ + _ < 3141500 at hb0 hb1 hb2
  change s62Abs ((s62B2ZOff uc u2 0).2 - (s62B2ZOff uc u2 1).2) + _ < 3141500 at hd01
  change s62Abs ((s62B2ZOff uc u2 0).2 - (s62B2ZOff uc u2 2).2) + _ < 3141500 at hd02
  change s62Abs ((s62B2ZOff uc u2 1).2 - (s62B2ZOff uc u2 2).2) + _ < 3141500 at hd12
  change (2219000 + (s62B2ZOff uc u2 0).2) + (2219000 + (s62B2ZOff uc u2 1).2) +
    (2219000 + (s62B2ZOff uc u2 2).2) + 3 * ((130 * ru) / 100 + 50) < 6283000 at hsum_hi
  change (1562000 + (s62B2ZOff uc u2 0).2) + (1562000 + (s62B2ZOff uc u2 1).2) +
    (1562000 + (s62B2ZOff uc u2 2).2) - 3 * ((130 * ru) / 100 + 50) > -6283000 at hsum_lo
  have huc_n := s62_evalUc_norm_le hch_nn hch_le hdiff
  have hzoff_err : ∀ k : Fin 3,
      |(u * b2V1 k + u ^ 2 * b2V2 k).im - s62Scale (s62B2ZOff uc u2 k.1).2| +
        |(Z k).im - (b2SlideLog t k).im| ≤ s62Scale ((130 * ru) / 100 + 50) := by
    intro k
    have h_im_le : |(u * b2V1 k + u ^ 2 * b2V2 k).im - s62Scale (s62B2ZOff uc u2 k.1).2| ≤
        ‖(u * b2V1 k + u ^ 2 * b2V2 k) - s62ToC (s62B2ZOff uc u2 k.1)‖ := by
      have him := Complex.abs_im_le_norm
        ((u * b2V1 k + u ^ 2 * b2V2 k) - s62ToC (s62B2ZOff uc u2 k.1))
      have hreim : ((u * b2V1 k + u ^ 2 * b2V2 k) - s62ToC (s62B2ZOff uc u2 k.1)).im =
          (u * b2V1 k + u ^ 2 * b2V2 k).im - s62Scale (s62B2ZOff uc u2 k.1).2 := by
        simp [s62ToC]
      rwa [hreim] at him
    have hdu : ‖u - s62ToC uc‖ ≤ s62Scale ru := (s62_norm_le_norm1 _).trans hu_err
    have hid : (u * b2V1 k + u ^ 2 * b2V2 k) - s62ToC (s62B2ZOff uc u2 k.1) =
        (u - s62ToC uc) * (b2V1 k + (u + s62ToC uc) * b2V2 k) +
        (s62ToC uc ^ 2 - s62ToC u2) * b2V2 k -
        ((s62ToC (s62CmulD uc (s62B2V1 k.1)) - s62ToC uc * b2V1 k) +
          (s62ToC (s62CmulD u2 (s62B2V2 k.1)) - s62ToC u2 * b2V2 k)) := by
      dsimp [s62B2ZOff]; rw [s62_toC_add]; ring
    have hv := b2_norm_b2V1_b2V2 k
    have hm1 : ‖(u - s62ToC uc) * (b2V1 k + (u + s62ToC uc) * b2V2 k)‖ ≤
        (120 / 100 : ℝ) * s62Scale ru := by
      rw [norm_mul]
      have hlin : ‖b2V1 k + (u + s62ToC uc) * b2V2 k‖ ≤ 120 / 100 := by
        have h1 := norm_add_le (b2V1 k) ((u + s62ToC uc) * b2V2 k)
        have h2 : ‖u + s62ToC uc‖ ≤ 2001 / 1000 := by
          linarith [norm_add_le u (s62ToC uc), hu_norm, huc_n]
        rw [norm_mul] at h1
        have h3 : ‖u + s62ToC uc‖ * ‖b2V2 k‖ ≤ (2001 / 1000) * (281 / 1000) :=
          mul_le_mul h2 hv.2 (norm_nonneg _) (by norm_num)
        linarith [h1, hv.1, h3]
      exact (mul_le_mul hdu hlin (norm_nonneg _) (s62Scale_nonneg hru_nn)).trans_eq
        (mul_comm _ _)
    have hm2 : ‖(s62ToC uc ^ 2 - s62ToC u2) * b2V2 k‖ ≤ s62Scale 2 := by
      rw [norm_mul]
      have h_sq := s62_norm_le_norm1 _ |>.trans (by
        simpa [s62_norm1_neg] using s62_norm1_cmulD_sub uc uc)
      have hn : ‖s62ToC uc ^ 2 - s62ToC u2‖ ≤ s62Scale 2 := by
        simpa [← pow_two, norm_sub_rev] using h_sq
      have hm := mul_le_mul hn hv.2 (norm_nonneg _) (s62Scale_nonneg (by decide))
      dsimp [s62Scale] at hm ⊢; linarith
    have hm3 : ‖(s62ToC (s62CmulD uc (s62B2V1 k.1)) - s62ToC uc * b2V1 k) +
          (s62ToC (s62CmulD u2 (s62B2V2 k.1)) - s62ToC u2 * b2V2 k)‖ ≤ s62Scale 4 := by
      have ha : s62Norm1 (s62ToC (s62CmulD uc (s62B2V1 k.1)) - s62ToC uc * b2V1 k) ≤
          s62Scale 2 := by
        rw [← s62_b2V1_eq k]; exact s62_norm1_cmulD_sub _ _
      have hb : s62Norm1 (s62ToC (s62CmulD u2 (s62B2V2 k.1)) - s62ToC u2 * b2V2 k) ≤
          s62Scale 2 := by
        rw [← s62_b2V2_eq k]; exact s62_norm1_cmulD_sub _ _
      have hsum := le_trans (norm_add_le _ _)
        (add_le_add ((s62_norm_le_norm1 _).trans ha) ((s62_norm_le_norm1 _).trans hb))
      dsimp [s62Scale] at hsum ⊢; linarith
    have htri : ‖(u - s62ToC uc) * (b2V1 k + (u + s62ToC uc) * b2V2 k) +
          (s62ToC uc ^ 2 - s62ToC u2) * b2V2 k -
          ((s62ToC (s62CmulD uc (s62B2V1 k.1)) - s62ToC uc * b2V1 k) +
            (s62ToC (s62CmulD u2 (s62B2V2 k.1)) - s62ToC u2 * b2V2 k))‖ ≤
        ‖(u - s62ToC uc) * (b2V1 k + (u + s62ToC uc) * b2V2 k)‖ +
          ‖(s62ToC uc ^ 2 - s62ToC u2) * b2V2 k‖ +
          ‖(s62ToC (s62CmulD uc (s62B2V1 k.1)) - s62ToC uc * b2V1 k) +
            (s62ToC (s62CmulD u2 (s62B2V2 k.1)) - s62ToC u2 * b2V2 k)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h_eb_div := s62_real_div_lt_ediv_add_one (n := 130 * ru) (d := 100) (by norm_num)
    have h_eb_sc : (120 / 100 : ℝ) * s62Scale ru + s62Scale 7 ≤
        s62Scale ((130 * ru) / 100 + 50) := by
      have h_eb_sc_div := div_le_div_of_nonneg_right h_eb_div.le
        (by norm_num : (0 : ℝ) ≤ 1000000)
      dsimp [s62Scale] at h_eb_sc_div ⊢; push_cast at h_eb_sc_div ⊢
      have hru_r : (0 : ℝ) ≤ (ru : ℝ) := by exact_mod_cast hru_nn
      linarith [h_eb_sc_div, hru_r]
    have hdz : |(Z k).im - (b2SlideLog t k).im| ≤ s62Scale 1 := by
      have h1 := Complex.abs_im_le_norm (Z k - b2SlideLog t k)
      rw [← Complex.dist_eq] at h1
      change |(Z k).im - (b2SlideLog t k).im| ≤ dist (Z k) (b2SlideLog t k) at h1
      have hlt := (h1.trans_lt (hdist k)).le
      dsimp [s62Scale]; linarith
    rw [hid] at h_im_le
    have hsc7 : s62Scale 2 + s62Scale 4 + s62Scale 1 = s62Scale 7 := by
      dsimp [s62Scale]; ring
    linarith [h_im_le, htri, hm1, hm2, hm3, h_eb_sc, hdz, hsc7]
  have hz_im : ∀ k : Fin 3,
      (Z k + u * b2V1 k + u ^ 2 * b2V2 k).im =
        ((Z k).im - (b2SlideLog t k).im) + (cutArg (3 - 4 * Complex.I) - t) +
          ((u * b2V1 k + u ^ 2 * b2V2 k).im - s62Scale (s62B2ZOff uc u2 k.1).2) +
          s62Scale (s62B2ZOff uc u2 k.1).2 := by
    intro k
    have hk : (Z k + u * b2V1 k + u ^ 2 * b2V2 k).im =
        (Z k).im + (u * b2V1 k + u ^ 2 * b2V2 k).im := by rw [add_assoc, Complex.add_im]
    rw [hk]; simp [b2SlideLog, b2_centerLog0_im k]; ring
  have hc := s62_cutArg_three_sub_four_I
  have hpi_lo := s62_pi_gt_frac
  have hZ'_strip : (fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k) ∈ TubeDomain logStripBase3 := by
    intro k
    change |(Z k + u * b2V1 k + u ^ 2 * b2V2 k).im| < Real.pi
    rw [hz_im k]
    have herr := abs_add_le ((Z k).im - (b2SlideLog t k).im)
      ((u * b2V1 k + u ^ 2 * b2V2 k).im - s62Scale (s62B2ZOff uc u2 k.1).2)
    have hz_b := hzoff_err k
    have him_lo : s62Scale 1562000 < cutArg (3 - 4 * Complex.I) - t := by
      dsimp [s62Scale]; linarith [hc.1, ht_hi]
    have him_hi : cutArg (3 - 4 * Complex.I) - t < s62Scale 2219000 := by
      dsimp [s62Scale]; linarith [hc.2, ht_lo]
    have hmax : ∀ a b c : Int, max a b + c < 3141500 →
        a + c < 3141500 ∧ b + c < 3141500 := fun a b c h =>
      ⟨(Int.add_le_add_right (le_max_left a b) c).trans_lt h,
       (Int.add_le_add_right (le_max_right a b) c).trans_lt h⟩
    have hm0 := hmax _ _ _ hb0
    have hm1 := hmax _ _ _ hb1
    have hm2 := hmax _ _ _ hb2
    have hbk : (s62Abs (2219000 + (s62B2ZOff uc u2 k.1).2) + ((130 * ru) / 100 + 50) <
          3141500) ∧
        (s62Abs (1562000 + (s62B2ZOff uc u2 k.1).2) + ((130 * ru) / 100 + 50) < 3141500) := by
      rcases s62_fin3_cases k with rfl | rfl | rfl
      · change s62Abs (2219000 + (s62B2ZOff uc u2 0).2) + _ < _ ∧
          s62Abs (1562000 + (s62B2ZOff uc u2 0).2) + _ < _; exact hm0
      · change s62Abs (2219000 + (s62B2ZOff uc u2 1).2) + _ < _ ∧
          s62Abs (1562000 + (s62B2ZOff uc u2 1).2) + _ < _; exact hm1
      · change s62Abs (2219000 + (s62B2ZOff uc u2 2).2) + _ < _ ∧
          s62Abs (1562000 + (s62B2ZOff uc u2 2).2) + _ < _; exact hm2
    have h1 : s62Abs (2219000 + (s62B2ZOff uc u2 k.1).2) ≥
        2219000 + (s62B2ZOff uc u2 k.1).2 := by
      dsimp [s62Abs]; split_ifs <;> omega
    have h2 : s62Abs (1562000 + (s62B2ZOff uc u2 k.1).2) ≥
        -(1562000 + (s62B2ZOff uc u2 k.1).2) := by
      dsimp [s62Abs]; split_ifs <;> omega
    have h_ub_r : s62Scale (2219000 + (s62B2ZOff uc u2 k.1).2 + ((130 * ru) / 100 + 50)) <
        Real.pi := by
      have hs : s62Scale (2219000 + (s62B2ZOff uc u2 k.1).2 + ((130 * ru) / 100 + 50)) ≤
          s62Scale 3141500 := s62_scale_mono (by omega)
      have hsc : s62Scale 3141500 < Real.pi := by dsimp [s62Scale]; linarith [hpi_lo]
      linarith
    have h_lb_r : -Real.pi <
        s62Scale (1562000 + (s62B2ZOff uc u2 k.1).2 - ((130 * ru) / 100 + 50)) := by
      have hs : s62Scale (-3141500) ≤
          s62Scale (1562000 + (s62B2ZOff uc u2 k.1).2 - ((130 * ru) / 100 + 50)) :=
        s62_scale_mono (by omega)
      have hsc : -Real.pi < s62Scale (-3141500) := by dsimp [s62Scale]; linarith [hpi_lo]
      linarith
    rw [s62Scale_add] at h_ub_r
    rw [s62Scale_sub] at h_lb_r
    rw [s62Scale_add] at h_lb_r h_ub_r
    dsimp [logStripBase3]
    rw [abs_lt]
    have hz_b' : |(Z k).im - (b2SlideLog t k).im| +
        |(u * b2V1 k + u ^ 2 * b2V2 k).im - s62Scale (s62B2ZOff uc u2 k.1).2| ≤
        s62Scale ((130 * ru) / 100 + 50) := by linarith [hz_b]
    have h_e := abs_le.mp (herr.trans hz_b')
    rw [Complex.add_im] at h_e
    constructor
    · have ha1 : -(s62Scale ((130 * ru) / 100 + 50)) ≤
          ((Z k).im - (b2SlideLog t k).im) +
            ((u * b2V1 k).im + (u ^ 2 * b2V2 k).im - s62Scale (s62B2ZOff uc u2 k.1).2) := by
        linarith [h_e.1]
      linarith [h_lb_r, him_lo, ha1]
    · have ha2 : ((Z k).im - (b2SlideLog t k).im) +
            ((u * b2V1 k).im + (u ^ 2 * b2V2 k).im - s62Scale (s62B2ZOff uc u2 k.1).2) ≤
          s62Scale ((130 * ru) / 100 + 50) := by
        linarith [h_e.2]
      linarith [h_ub_r, him_hi, ha2]
  have hdiff_ij : ∀ i j : Fin 3,
      |(Z i + u * b2V1 i + u ^ 2 * b2V2 i).im -
        (Z j + u * b2V1 j + u ^ 2 * b2V2 j).im| < Real.pi := by
    intro i j
    have hsub : (Z i + u * b2V1 i + u ^ 2 * b2V2 i).im -
          (Z j + u * b2V1 j + u ^ 2 * b2V2 j).im =
        (((Z i).im - (b2SlideLog t i).im) +
          ((u * b2V1 i + u ^ 2 * b2V2 i).im - s62Scale (s62B2ZOff uc u2 i.1).2)) -
        (((Z j).im - (b2SlideLog t j).im) +
          ((u * b2V1 j + u ^ 2 * b2V2 j).im - s62Scale (s62B2ZOff uc u2 j.1).2)) +
        s62Scale ((s62B2ZOff uc u2 i.1).2 - (s62B2ZOff uc u2 j.1).2) := by
      rw [hz_im i, hz_im j, s62Scale_sub]; ring
    have hij_int : s62Abs ((s62B2ZOff uc u2 i.1).2 - (s62B2ZOff uc u2 j.1).2) +
        2 * ((130 * ru) / 100 + 50) < 3141500 := by
      rcases s62_fin3_cases i with rfl | rfl | rfl <;>
        rcases s62_fin3_cases j with rfl | rfl | rfl
      · simp [s62Abs]; omega
      · exact hd01
      · exact hd02
      · change s62Abs ((s62B2ZOff uc u2 1).2 - (s62B2ZOff uc u2 0).2) +
            2 * ((130 * ru) / 100 + 50) < 3141500
        have hs : s62Abs ((s62B2ZOff uc u2 1).2 - (s62B2ZOff uc u2 0).2) =
            s62Abs ((s62B2ZOff uc u2 0).2 - (s62B2ZOff uc u2 1).2) := by
          dsimp [s62Abs]; split_ifs <;> omega
        rw [hs]; exact hd01
      · simp [s62Abs]; omega
      · exact hd12
      · change s62Abs ((s62B2ZOff uc u2 2).2 - (s62B2ZOff uc u2 0).2) +
            2 * ((130 * ru) / 100 + 50) < 3141500
        have hs : s62Abs ((s62B2ZOff uc u2 2).2 - (s62B2ZOff uc u2 0).2) =
            s62Abs ((s62B2ZOff uc u2 0).2 - (s62B2ZOff uc u2 2).2) := by
          dsimp [s62Abs]; split_ifs <;> omega
        rw [hs]; exact hd02
      · change s62Abs ((s62B2ZOff uc u2 2).2 - (s62B2ZOff uc u2 1).2) +
            2 * ((130 * ru) / 100 + 50) < 3141500
        have hs : s62Abs ((s62B2ZOff uc u2 2).2 - (s62B2ZOff uc u2 1).2) =
            s62Abs ((s62B2ZOff uc u2 1).2 - (s62B2ZOff uc u2 2).2) := by
          dsimp [s62Abs]; split_ifs <;> omega
        rw [hs]; exact hd12
      · simp [s62Abs]; omega
    have h_ij_r : |s62Scale ((s62B2ZOff uc u2 i.1).2 - (s62B2ZOff uc u2 j.1).2)| +
        2 * s62Scale ((130 * ru) / 100 + 50) < Real.pi := by
      rw [s62_scale_abs_eq]
      have hsc : s62Scale (s62Abs ((s62B2ZOff uc u2 i.1).2 - (s62B2ZOff uc u2 j.1).2)) +
          2 * s62Scale ((130 * ru) / 100 + 50) =
          s62Scale (s62Abs ((s62B2ZOff uc u2 i.1).2 - (s62B2ZOff uc u2 j.1).2) +
            2 * ((130 * ru) / 100 + 50)) := by
        dsimp [s62Scale]; push_cast; ring
      rw [hsc]
      have hs := s62_scale_mono (by omega :
        s62Abs ((s62B2ZOff uc u2 i.1).2 - (s62B2ZOff uc u2 j.1).2) +
          2 * ((130 * ru) / 100 + 50) ≤ 3141500)
      have hsc3 : s62Scale 3141500 < Real.pi := by dsimp [s62Scale]; linarith [hpi_lo]
      linarith
    have hi_s : |((Z i).im - (b2SlideLog t i).im) +
        ((u * b2V1 i + u ^ 2 * b2V2 i).im - s62Scale (s62B2ZOff uc u2 i.1).2)| ≤
        s62Scale ((130 * ru) / 100 + 50) := by
      have ha := abs_add_le ((Z i).im - (b2SlideLog t i).im)
        ((u * b2V1 i + u ^ 2 * b2V2 i).im - s62Scale (s62B2ZOff uc u2 i.1).2)
      linarith [ha, hzoff_err i]
    have hj_s : |((Z j).im - (b2SlideLog t j).im) +
        ((u * b2V1 j + u ^ 2 * b2V2 j).im - s62Scale (s62B2ZOff uc u2 j.1).2)| ≤
        s62Scale ((130 * ru) / 100 + 50) := by
      have ha := abs_add_le ((Z j).im - (b2SlideLog t j).im)
        ((u * b2V1 j + u ^ 2 * b2V2 j).im - s62Scale (s62B2ZOff uc u2 j.1).2)
      linarith [ha, hzoff_err j]
    have hi_e := abs_le.mp hi_s
    have hj_e := abs_le.mp hj_s
    have h_abs := abs_le.mp (le_refl |s62Scale ((s62B2ZOff uc u2 i.1).2 -
      (s62B2ZOff uc u2 j.1).2)|)
    rw [hsub, abs_lt]
    constructor <;> linarith [hi_e.1, hi_e.2, hj_e.1, hj_e.2, h_abs.1, h_abs.2, h_ij_r]
  have hsum_im : |cutArg (invExpMap3 (fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k) 0) +
      cutArg (invExpMap3 (fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k) 1) +
      cutArg (invExpMap3 (fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k) 2)| < 2 * Real.pi := by
    rw [cutArg_invExpMap3 hZ'_strip 0, cutArg_invExpMap3 hZ'_strip 1, cutArg_invExpMap3 hZ'_strip 2]
    have h_eq : (Z 0 + u * b2V1 0 + u ^ 2 * b2V2 0).im +
          (Z 1 + u * b2V1 1 + u ^ 2 * b2V2 1).im +
          (Z 2 + u * b2V1 2 + u ^ 2 * b2V2 2).im =
        (((Z 0).im - (b2SlideLog t 0).im) +
          ((u * b2V1 0 + u ^ 2 * b2V2 0).im - s62Scale (s62B2ZOff uc u2 0).2)) +
        (((Z 1).im - (b2SlideLog t 1).im) +
          ((u * b2V1 1 + u ^ 2 * b2V2 1).im - s62Scale (s62B2ZOff uc u2 1).2)) +
        (((Z 2).im - (b2SlideLog t 2).im) +
          ((u * b2V1 2 + u ^ 2 * b2V2 2).im - s62Scale (s62B2ZOff uc u2 2).2)) +
        3 * (cutArg (3 - 4 * Complex.I) - t) +
        s62Scale ((s62B2ZOff uc u2 0).2 + (s62B2ZOff uc u2 1).2 + (s62B2ZOff uc u2 2).2) := by
      rw [hz_im 0, hz_im 1, hz_im 2, s62Scale_add, s62Scale_add]; ring
    have he0_s : |((Z 0).im - (b2SlideLog t 0).im) +
        ((u * b2V1 0 + u ^ 2 * b2V2 0).im - s62Scale (s62B2ZOff uc u2 0).2)| ≤
        s62Scale ((130 * ru) / 100 + 50) := by
      have ha := abs_add_le ((Z 0).im - (b2SlideLog t 0).im)
        ((u * b2V1 0 + u ^ 2 * b2V2 0).im - s62Scale (s62B2ZOff uc u2 0).2)
      have hz0 := hzoff_err 0
      change |(u * b2V1 0 + u ^ 2 * b2V2 0).im - s62Scale (s62B2ZOff uc u2 0).2| +
        |(Z 0).im - (b2SlideLog t 0).im| ≤ _ at hz0
      linarith [ha, hz0]
    have he1_s : |((Z 1).im - (b2SlideLog t 1).im) +
        ((u * b2V1 1 + u ^ 2 * b2V2 1).im - s62Scale (s62B2ZOff uc u2 1).2)| ≤
        s62Scale ((130 * ru) / 100 + 50) := by
      have ha := abs_add_le ((Z 1).im - (b2SlideLog t 1).im)
        ((u * b2V1 1 + u ^ 2 * b2V2 1).im - s62Scale (s62B2ZOff uc u2 1).2)
      have hz1 := hzoff_err 1
      change |(u * b2V1 1 + u ^ 2 * b2V2 1).im - s62Scale (s62B2ZOff uc u2 1).2| +
        |(Z 1).im - (b2SlideLog t 1).im| ≤ _ at hz1
      linarith [ha, hz1]
    have he2_s : |((Z 2).im - (b2SlideLog t 2).im) +
        ((u * b2V1 2 + u ^ 2 * b2V2 2).im - s62Scale (s62B2ZOff uc u2 2).2)| ≤
        s62Scale ((130 * ru) / 100 + 50) := by
      have ha := abs_add_le ((Z 2).im - (b2SlideLog t 2).im)
        ((u * b2V1 2 + u ^ 2 * b2V2 2).im - s62Scale (s62B2ZOff uc u2 2).2)
      have hz2 := hzoff_err 2
      change |(u * b2V1 2 + u ^ 2 * b2V2 2).im - s62Scale (s62B2ZOff uc u2 2).2| +
        |(Z 2).im - (b2SlideLog t 2).im| ≤ _ at hz2
      linarith [ha, hz2]
    dsimp [s62Scale] at he0_s he1_s he2_s
    have he0 := abs_le.mp he0_s
    have he1 := abs_le.mp he1_s
    have he2 := abs_le.mp he2_s
    have hhi_r : s62Scale ((2219000 + (s62B2ZOff uc u2 0).2) +
        (2219000 + (s62B2ZOff uc u2 1).2) + (2219000 + (s62B2ZOff uc u2 2).2) +
        3 * ((130 * ru) / 100 + 50)) < 2 * Real.pi := by
      have hs := s62_scale_mono (by omega :
        (2219000 + (s62B2ZOff uc u2 0).2) + (2219000 + (s62B2ZOff uc u2 1).2) +
          (2219000 + (s62B2ZOff uc u2 2).2) + 3 * ((130 * ru) / 100 + 50) ≤ 6283000)
      have hsc : s62Scale 6283000 < 2 * Real.pi := by dsimp [s62Scale]; linarith [hpi_lo]
      linarith
    have hlo_r : -2 * Real.pi < s62Scale ((1562000 + (s62B2ZOff uc u2 0).2) +
        (1562000 + (s62B2ZOff uc u2 1).2) + (1562000 + (s62B2ZOff uc u2 2).2) -
        3 * ((130 * ru) / 100 + 50)) := by
      have hs := s62_scale_mono (by omega :
        -6283000 ≤ (1562000 + (s62B2ZOff uc u2 0).2) + (1562000 + (s62B2ZOff uc u2 1).2) +
          (1562000 + (s62B2ZOff uc u2 2).2) - 3 * ((130 * ru) / 100 + 50))
      have hsc : -2 * Real.pi < s62Scale (-6283000) := by dsimp [s62Scale]; linarith [hpi_lo]
      linarith
    have him_lo : s62Scale 1562000 < cutArg (3 - 4 * Complex.I) - t := by
      dsimp [s62Scale]; linarith [hc.1, ht_hi]
    have him_hi : cutArg (3 - 4 * Complex.I) - t < s62Scale 2219000 := by
      dsimp [s62Scale]; linarith [hc.2, ht_lo]
    rw [h_eq, abs_lt]
    dsimp [s62Scale] at hhi_r hlo_r him_lo him_hi ⊢
    push_cast at hhi_r hlo_r he0 he1 he2 ⊢
    constructor
    · linarith [hlo_r, him_lo, he0.1, he1.1, he2.1]
    · linarith [hhi_r, him_hi, he0.2, he1.2, he2.2]
  refine ⟨invExpMap3_mem_invariantCutDomain3 hZ'_strip, ?_, ?_, hsum_im⟩
  · intro k
    change |cutArg (invExpMap3 (fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k) k)| < Real.pi
    rw [cutArg_invExpMap3 hZ'_strip k]; exact hZ'_strip k
  · intro i j
    change |cutArg (invExpMap3 (fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k) i) -
      cutArg (invExpMap3 (fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k) j)| < Real.pi
    rw [cutArg_invExpMap3 hZ'_strip i, cutArg_invExpMap3 hZ'_strip j]; exact hdiff_ij i j

private lemma s62_b2T4Sq_sound {zr zi : Int}
    (h2sq : (zr / 2) * (zr / 2) + (zi / 2) * (zi / 2) ≤ 85 * s62D * s62D / 100) :
    let h2d := ((zr / 2) * (zr / 2) + (zi / 2) * (zi / 2)) / s62D + 1
    let p := s62B2T4Sq zr zi
    let ezc := p.1
    let pr := p.2.1
    let pi := p.2.2
    let errp := (h2d * h2d) / (100 * s62D) + 60
    let errezl2 := ((2 * (s62Abs pr + s62Abs pi) + errp) * errp) / s62D + 300
    let errez := (71 * errezl2) / 50 + 50
    s62Norm1 (Complex.exp (s62ToC (zr, zi)) - s62ToC ezc) ≤ s62Scale errez ∧
      0 ≤ errp ∧ 0 ≤ errezl2 ∧ 0 ≤ errez ∧ errez ≤ 200000 := by
  intro h2d p ezc pr0 pi0 errp errezl2 errez
  dsimp [ezc, pr0, pi0, p, s62B2T4Sq]
  let h : S62C := (zr / 2, zi / 2)
  let h2 := s62CmulD h h
  let h3 := s62CmulD h2 h
  let h4 := s62CmulD h2 h2
  let pr : Int := s62D + h.1 + h2.1 / 2 + h3.1 / 6 + h4.1 / 24
  let pi : Int := h.2 + h2.2 / 2 + h3.2 / 6 + h4.2 / 24
  change s62Norm1 (Complex.exp (s62ToC (zr, zi)) - s62ToC (s62CmulD (pr, pi) (pr, pi))) ≤
      s62Scale ((71 * (((2 * (s62Abs pr + s62Abs pi) + errp) * errp) / s62D + 300)) / 50 + 50) ∧
    0 ≤ errp ∧ 0 ≤ ((2 * (s62Abs pr + s62Abs pi) + errp) * errp) / s62D + 300 ∧
    0 ≤ (71 * (((2 * (s62Abs pr + s62Abs pi) + errp) * errp) / s62D + 300)) / 50 + 50 ∧
    (71 * (((2 * (s62Abs pr + s62Abs pi) + errp) * errp) / s62D + 300)) / 50 + 50 ≤ 200000
  have hD : (0 : Int) < s62D := by decide
  have hh2d_nn : 0 ≤ h2d := by
    have hed : 0 ≤ ((zr / 2) * (zr / 2) + (zi / 2) * (zi / 2)) / s62D :=
      Int.ediv_nonneg (by nlinarith) hD.le
    dsimp [h2d]; linarith
  have herrp_nn : 0 ≤ errp := by
    have hed : 0 ≤ (h2d * h2d) / (100 * s62D) :=
      Int.ediv_nonneg (Int.mul_nonneg hh2d_nn hh2d_nn) (by decide)
    dsimp [errp]; linarith
  have hprpi_nn : 0 ≤ s62Abs pr + s62Abs pi :=
    Int.add_nonneg (s62_abs_nonneg_int _) (s62_abs_nonneg_int _)
  have hl2_nn : 0 ≤ ((2 * (s62Abs pr + s62Abs pi) + errp) * errp) / s62D + 300 := by
    have hlin : 0 ≤ 2 * (s62Abs pr + s62Abs pi) + errp := by linarith
    have hed := Int.ediv_nonneg (Int.mul_nonneg hlin herrp_nn) hD.le
    linarith
  have hrez_nn : 0 ≤ (71 * (((2 * (s62Abs pr + s62Abs pi) + errp) * errp) / s62D + 300)) /
      50 + 50 := by
    have hed := Int.ediv_nonneg
      (Int.mul_nonneg (by decide : (0 : Int) ≤ 71) hl2_nn) (by decide : (0 : Int) ≤ 50)
    linarith
  have hh_sq : ‖s62ToC h‖ ^ 2 ≤ ((h2d : ℝ) / 1000000) ∧ ‖s62ToC h‖ ≤ 93 / 100 := by
    have hed := s62_real_div_le_ediv_add_one (n := (zr / 2) * (zr / 2) + (zi / 2) * (zi / 2)) hD
    have hns : ‖s62ToC h‖ ^ 2 =
        ((((zr / 2) * (zr / 2) + (zi / 2) * (zi / 2) : Int) : ℝ)) / 1000000000000 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [s62ToC, s62Scale, h, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero,
        Complex.add_im, Complex.mul_im, mul_one, zero_add]
      push_cast; ring
    have hub : ‖s62ToC h‖ ^ 2 ≤ ((h2d : ℝ) / 1000000) := by
      rw [hns]; dsimp [h2d, s62D] at hed ⊢; push_cast at hed ⊢; linarith
    have h85 : ‖s62ToC h‖ ^ 2 ≤ (93 / 100 : ℝ) ^ 2 := by
      rw [hns]
      have hr : (((zr / 2) * (zr / 2) + (zi / 2) * (zi / 2) : Int) : ℝ) ≤
          ((85 * s62D * s62D / 100 : Int) : ℝ) := by exact_mod_cast h2sq
      have h85' : ((85 * s62D * s62D / 100 : Int) : ℝ) = 850000000000 := by norm_num [s62D]
      linarith
    exact ⟨hub, by nlinarith [norm_nonneg (s62ToC h)]⟩
  have hexp_h := s62_exp_t4_bound (h := s62ToC h) (hh_sq.2.trans (by norm_num))
  have htaylor4 : ‖s62ToC (pr, pi) - (1 + s62ToC h + s62ToC h ^ 2 / 2 +
      s62ToC h ^ 3 / 6 + s62ToC h ^ 4 / 24)‖ ≤ s62Scale 20 := by
    have e2 := s62_norm1_cmulD_sub h h
    have e2' : s62Norm1 (s62ToC h2 - s62ToC h ^ 2) ≤ s62Scale 2 := by
      simpa [pow_two] using e2
    have e3 : s62Norm1 (s62ToC h3 - s62ToC h ^ 3) ≤ s62Scale 5 := by
      have hid : s62ToC h3 - s62ToC h ^ 3 =
          (s62ToC h3 - s62ToC h2 * s62ToC h) + (s62ToC h2 - s62ToC h ^ 2) * s62ToC h := by ring
      rw [hid]
      have ha := s62_norm1_add (s62ToC h3 - s62ToC h2 * s62ToC h)
        ((s62ToC h2 - s62ToC h ^ 2) * s62ToC h)
      have hn1_h : s62Norm1 (s62ToC h) ≤ (71 / 50 : ℝ) * (93 / 100) :=
        (s62_norm1_le _).trans (mul_le_mul_of_nonneg_left hh_sq.2 (by norm_num))
      have hb := le_trans (s62_norm1_mul (s62ToC h2 - s62ToC h ^ 2) (s62ToC h))
        (mul_le_mul e2' hn1_h (s62_norm1_nonneg _) (s62Scale_nonneg (by decide)))
      have hc : s62Norm1 (s62ToC h3 - s62ToC h2 * s62ToC h) ≤ s62Scale 2 :=
        s62_norm1_cmulD_sub h2 h
      dsimp [s62Scale] at e2' ha hb hc ⊢
      linarith [ha, hb, hc]
    have e4 : s62Norm1 (s62ToC h4 - s62ToC h ^ 4) ≤ s62Scale 8 := by
      have hid : s62ToC h4 - s62ToC h ^ 4 =
          (s62ToC h4 - s62ToC h2 * s62ToC h2) +
          (s62ToC h2 - s62ToC h ^ 2) * (s62ToC h2 + s62ToC h ^ 2) := by ring
      rw [hid]
      have ha := s62_norm1_add (s62ToC h4 - s62ToC h2 * s62ToC h2)
        ((s62ToC h2 - s62ToC h ^ 2) * (s62ToC h2 + s62ToC h ^ 2))
      have hn2 : s62Norm1 (s62ToC h2 + s62ToC h ^ 2) ≤ 3 := by
        have ht := s62_norm1_add (s62ToC h2 - s62ToC h ^ 2) (2 * s62ToC h ^ 2)
        have heq : s62ToC h2 + s62ToC h ^ 2 = (s62ToC h2 - s62ToC h ^ 2) + 2 * s62ToC h ^ 2 := by
          ring
        have hsq_r : ‖s62ToC h ^ 2‖ ≤ (93 / 100 : ℝ) ^ 2 := by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hh_sq.2 2
        have hp2 : s62Norm1 (s62ToC h ^ 2) ≤ (71 / 50 : ℝ) * (93 / 100) ^ 2 :=
          (s62_norm1_le _).trans (mul_le_mul_of_nonneg_left hsq_r (by norm_num))
        have h2p : s62Norm1 (2 * s62ToC h ^ 2) = 2 * s62Norm1 (s62ToC h ^ 2) := by
          simpa [abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
            s62_norm1_ofReal_mul 2 (s62ToC h ^ 2)
        rw [heq]; dsimp [s62Scale] at e2'
        linarith [ht, e2', hp2, h2p]
      have hb := le_trans (s62_norm1_mul _ _)
        (mul_le_mul e2' hn2 (s62_norm1_nonneg _) (s62Scale_nonneg (by decide)))
      have hc : s62Norm1 (s62ToC h4 - s62ToC h2 * s62ToC h2) ≤ s62Scale 2 :=
        s62_norm1_cmulD_sub h2 h2
      dsimp [s62Scale] at ha hb hc ⊢
      linarith [ha, hb, hc]
    have d2 := s62_div_int_toC_err h2 (k := 2) (by decide)
    have d6 := s62_div_int_toC_err h3 (k := 6) (by decide)
    have d24 := s62_div_int_toC_err h4 (k := 24) (by decide)
    have hprpi : s62ToC (pr, pi) = s62ToC (s62D, 0) + s62ToC h +
        s62ToC (h2.1 / 2, h2.2 / 2) + s62ToC (h3.1 / 6, h3.2 / 6) +
        s62ToC (h4.1 / 24, h4.2 / 24) := by
      apply Complex.ext <;> (simp [s62ToC, s62Scale, pr, pi, h, s62D]; ring)
    have h1eq : s62ToC (s62D, 0) = (1 : ℂ) := by
      apply Complex.ext <;> simp [s62ToC, s62Scale, s62D]
    have hdiff : s62ToC (pr, pi) - (1 + s62ToC h + s62ToC h ^ 2 / 2 +
          s62ToC h ^ 3 / 6 + s62ToC h ^ 4 / 24) =
        ((s62ToC (h2.1 / 2, h2.2 / 2) - (1 / (2 : ℂ)) * s62ToC h2) +
          (1 / (2 : ℂ)) * (s62ToC h2 - s62ToC h ^ 2)) +
        ((s62ToC (h3.1 / 6, h3.2 / 6) - (1 / (6 : ℂ)) * s62ToC h3) +
          (1 / (6 : ℂ)) * (s62ToC h3 - s62ToC h ^ 3)) +
        ((s62ToC (h4.1 / 24, h4.2 / 24) - (1 / (24 : ℂ)) * s62ToC h4) +
          (1 / (24 : ℂ)) * (s62ToC h4 - s62ToC h ^ 4)) := by
      rw [hprpi, h1eq]; ring
    have hn1 := s62_norm_le_norm1 (s62ToC (pr, pi) - (1 + s62ToC h + s62ToC h ^ 2 / 2 +
      s62ToC h ^ 3 / 6 + s62ToC h ^ 4 / 24))
    rw [hdiff] at hn1 ⊢
    let t2 : ℂ := (s62ToC (h2.1 / 2, h2.2 / 2) - (1 / (2 : ℂ)) * s62ToC h2) +
      (1 / (2 : ℂ)) * (s62ToC h2 - s62ToC h ^ 2)
    let t6 : ℂ := (s62ToC (h3.1 / 6, h3.2 / 6) - (1 / (6 : ℂ)) * s62ToC h3) +
      (1 / (6 : ℂ)) * (s62ToC h3 - s62ToC h ^ 3)
    let t24 : ℂ := (s62ToC (h4.1 / 24, h4.2 / 24) - (1 / (24 : ℂ)) * s62ToC h4) +
      (1 / (24 : ℂ)) * (s62ToC h4 - s62ToC h ^ 4)
    have a1 := s62_norm1_add t2 t6
    have a0 := s62_norm1_add (t2 + t6) t24
    have b2 : s62Norm1 t2 ≤ s62Norm1 (s62ToC (h2.1 / 2, h2.2 / 2) - (1 / (2 : ℂ)) * s62ToC h2) +
        s62Norm1 ((1 / (2 : ℂ)) * (s62ToC h2 - s62ToC h ^ 2)) :=
      s62_norm1_add _ _
    have b6 : s62Norm1 t6 ≤ s62Norm1 (s62ToC (h3.1 / 6, h3.2 / 6) - (1 / (6 : ℂ)) * s62ToC h3) +
        s62Norm1 ((1 / (6 : ℂ)) * (s62ToC h3 - s62ToC h ^ 3)) :=
      s62_norm1_add _ _
    have b24 : s62Norm1 t24 ≤
        s62Norm1 (s62ToC (h4.1 / 24, h4.2 / 24) - (1 / (24 : ℂ)) * s62ToC h4) +
        s62Norm1 ((1 / (24 : ℂ)) * (s62ToC h4 - s62ToC h ^ 4)) :=
      s62_norm1_add _ _
    have hn1' : ‖t2 + t6 + t24‖ ≤ s62Norm1 (t2 + t6 + t24) := hn1
    have m2 : s62Norm1 ((1 / (2 : ℂ)) * (s62ToC h2 - s62ToC h ^ 2)) ≤ s62Scale 2 := by
      have eqr : (1 / (2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [eqr, s62_norm1_ofReal_mul, abs_of_pos (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left e2' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      dsimp [s62Scale] at hm ⊢; linarith
    have m6 : s62Norm1 ((1 / (6 : ℂ)) * (s62ToC h3 - s62ToC h ^ 3)) ≤ s62Scale 4 := by
      have eqr : (1 / (6 : ℂ)) = ((1 / 6 : ℝ) : ℂ) := by norm_num
      rw [eqr, s62_norm1_ofReal_mul, abs_of_pos (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left e3 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      dsimp [s62Scale] at hm ⊢; linarith
    have m24 : s62Norm1 ((1 / (24 : ℂ)) * (s62ToC h4 - s62ToC h ^ 4)) ≤ s62Scale 8 := by
      have eqr : (1 / (24 : ℂ)) = ((1 / 24 : ℝ) : ℂ) := by norm_num
      rw [eqr, s62_norm1_ofReal_mul, abs_of_pos (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left e4 (by norm_num : (0 : ℝ) ≤ 1 / 24)
      dsimp [s62Scale] at hm ⊢; linarith
    dsimp [s62Scale] at a0 a1 b2 b6 b24 d2 d6 d24 m2 m6 m24 hn1' ⊢
    change ‖t2 + t6 + t24‖ ≤ 20 / 1000000
    linarith [hn1', a0, a1, b2, b6, b24, d2, d6, d24, m2, m6, m24]
  have hexp_h_ub : ‖Complex.exp (s62ToC h)‖ ≤ 3 := by
    have h1 : ‖Complex.exp (s62ToC h)‖ = Real.exp (s62ToC h).re := Complex.norm_exp _
    have hre : (s62ToC h).re ≤ 1 :=
      le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm (s62ToC h)))
        (hh_sq.2.trans (by norm_num))
    have he : Real.exp 1 ≤ 3 := by
      have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      simp [Nat.factorial, Finset.sum_range_succ] at hb
      linarith [abs_le.mp hb]
    exact h1 ▸ (Real.exp_le_exp.mpr hre).trans he
  have hshift_h : ‖Complex.exp (s62ToC (zr, zi) / 2) - Complex.exp (s62ToC h)‖ ≤
      s62Scale 15 := by
    have hd : s62Norm1 (s62ToC (zr, zi) / 2 - s62ToC h) ≤ s62Scale 2 := by
      have hid : s62ToC (zr, zi) / 2 - s62ToC h =
          - (s62ToC (zr / 2, zi / 2) - (1 / (2 : ℂ)) * s62ToC (zr, zi)) := by
        dsimp [h]; ring
      rw [hid, s62_norm1_neg]
      exact s62_div_int_toC_err (zr, zi) (k := 2) (by decide)
    have hδ := (s62_norm_le_norm1 _).trans hd
    have hexp_δ := s62_exp_sub_one_le (z := s62ToC (zr, zi) / 2 - s62ToC h)
      (by dsimp [s62Scale] at hδ; linarith)
    have hid : Complex.exp (s62ToC (zr, zi) / 2) - Complex.exp (s62ToC h) =
        Complex.exp (s62ToC h) * (Complex.exp (s62ToC (zr, zi) / 2 - s62ToC h) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    rw [hid, norm_mul]
    have hm := mul_le_mul hexp_h_ub hexp_δ (norm_nonneg _) (by norm_num)
    dsimp [s62Scale] at hδ ⊢; linarith
  have h_half : ‖Complex.exp (s62ToC (zr, zi) / 2) - s62ToC (pr, pi)‖ ≤ s62Scale errp := by
    have h4 : ‖s62ToC h‖ ^ 4 / 100 ≤ s62Scale ((h2d * h2d) / (100 * s62D) + 1) := by
      have hed := div_le_div_of_nonneg_right
        (s62_real_div_le_ediv_add_one (n := h2d * h2d) (d := 100 * s62D) (by decide))
        (by norm_num : (0 : ℝ) ≤ 1000000)
      have hp : ‖s62ToC h‖ ^ 4 = (‖s62ToC h‖ ^ 2) ^ 2 := by ring
      have hsq : (‖s62ToC h‖ ^ 2) ^ 2 ≤ ((h2d : ℝ) / 1000000) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hh_sq.1 2
      have hdiv : ((h2d : ℝ) / 1000000) ^ 2 / 100 =
          ((h2d * h2d : Int) : ℝ) / ((100 * s62D : Int) : ℝ) / 1000000 := by
        dsimp [s62D]; push_cast; ring
      rw [hp]; dsimp [s62Scale, s62D] at hed ⊢; push_cast at hed ⊢; linarith
    have hid : Complex.exp (s62ToC (zr, zi) / 2) - s62ToC (pr, pi) =
        (Complex.exp (s62ToC (zr, zi) / 2) - Complex.exp (s62ToC h)) +
        (Complex.exp (s62ToC h) - (1 + s62ToC h + s62ToC h ^ 2 / 2 +
          s62ToC h ^ 3 / 6 + s62ToC h ^ 4 / 24)) -
        (s62ToC (pr, pi) - (1 + s62ToC h + s62ToC h ^ 2 / 2 +
          s62ToC h ^ 3 / 6 + s62ToC h ^ 4 / 24)) := by ring
    have ht1 := norm_sub_le ((Complex.exp (s62ToC (zr, zi) / 2) - Complex.exp (s62ToC h)) +
      (Complex.exp (s62ToC h) - (1 + s62ToC h + s62ToC h ^ 2 / 2 +
        s62ToC h ^ 3 / 6 + s62ToC h ^ 4 / 24)))
      (s62ToC (pr, pi) - (1 + s62ToC h + s62ToC h ^ 2 / 2 +
        s62ToC h ^ 3 / 6 + s62ToC h ^ 4 / 24))
    have ht2 := norm_add_le (Complex.exp (s62ToC (zr, zi) / 2) - Complex.exp (s62ToC h))
      (Complex.exp (s62ToC h) - (1 + s62ToC h + s62ToC h ^ 2 / 2 +
        s62ToC h ^ 3 / 6 + s62ToC h ^ 4 / 24))
    rw [hid]
    dsimp [s62Scale, errp] at hshift_h hexp_h h4 htaylor4 ⊢; push_cast at *
    linarith [ht1, ht2, hshift_h, hexp_h, h4, htaylor4]
  have h_sq_e : ‖Complex.exp (s62ToC (zr, zi)) - s62ToC (s62CmulD (pr, pi) (pr, pi))‖ ≤
      s62Scale errezl2 := by
    have hexp_sq : Complex.exp (s62ToC (zr, zi)) = (Complex.exp (s62ToC (zr, zi) / 2)) ^ 2 := by
      rw [pow_two, ← Complex.exp_add]; congr 1; ring
    let d := Complex.exp (s62ToC (zr, zi) / 2) - s62ToC (pr, pi)
    have hid : Complex.exp (s62ToC (zr, zi)) - s62ToC (s62CmulD (pr, pi) (pr, pi)) =
        (2 * s62ToC (pr, pi) + d) * d -
          (s62ToC (s62CmulD (pr, pi) (pr, pi)) - s62ToC (pr, pi) * s62ToC (pr, pi)) := by
      rw [hexp_sq]; dsimp [d]; ring
    have hp_n : ‖s62ToC (pr, pi)‖ ≤ s62Scale (s62Abs pr + s62Abs pi) := by
      simpa [s62CL1] using s62_norm_toC_le_s62Norm1 (pr, pi)
    have hm_d : ‖(2 * s62ToC (pr, pi) + d) * d‖ ≤
        (2 * s62Scale (s62Abs pr + s62Abs pi) + s62Scale errp) * s62Scale errp := by
      rw [norm_mul]
      have h1 : ‖2 * s62ToC (pr, pi) + d‖ ≤
          2 * s62Scale (s62Abs pr + s62Abs pi) + s62Scale errp := by
        have hn := norm_add_le (2 * s62ToC (pr, pi)) d
        have h2p : ‖(2 : ℂ) * s62ToC (pr, pi)‖ = 2 * ‖s62ToC (pr, pi)‖ := by
          rw [norm_mul]; norm_num
        linarith [hn, h2p, hp_n, h_half]
      exact mul_le_mul h1 h_half (norm_nonneg _)
        (by linarith [s62Scale_nonneg hprpi_nn, s62Scale_nonneg herrp_nn])
    have hed := div_le_div_of_nonneg_right
      (s62_real_div_le_ediv_add_one (n := (2 * (s62Abs pr + s62Abs pi) + errp) * errp) hD)
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have heq_m : (2 * s62Scale (s62Abs pr + s62Abs pi) + s62Scale errp) * s62Scale errp =
        (((2 * (s62Abs pr + s62Abs pi) + errp) * errp : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    have hcm := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub (pr, pi) (pr, pi))
    have h_mul : ‖(2 * s62ToC (pr, pi) + d) * d‖ ≤
        s62Scale ((2 * (s62Abs pr + s62Abs pi) + errp) * errp / s62D + 1) := by
      rw [heq_m] at hm_d
      dsimp [s62Scale, s62D] at hm_d hed ⊢; push_cast at hm_d hed ⊢; linarith [hm_d, hed]
    have ht_fin := (norm_sub_le _ _).trans (add_le_add h_mul hcm)
    rw [hid]
    refine ht_fin.trans ?_
    rw [show errezl2 = ((2 * (s62Abs pr + s62Abs pi) + errp) * errp) / s62D + 300 from rfl]
    dsimp [s62Scale, s62D]
    push_cast
    linarith
  have h1 := (s62_norm1_le _).trans (mul_le_mul_of_nonneg_left h_sq_e (by norm_num))
  have hed := div_le_div_of_nonneg_right
    (s62_real_div_le_ediv_add_one (n := 71 * errezl2) (d := 50) (by decide))
    (by norm_num : (0 : ℝ) ≤ 1000000)
  have h_ub : (71 / 50 : ℝ) * s62Scale errezl2 ≤
      s62Scale ((71 * errezl2) / 50 + 50) := by
    dsimp [s62Scale] at hed ⊢; push_cast at hed ⊢; linarith
  have hh2d_le : h2d ≤ 850001 := by
    have hdiv := s62_ediv_le_ediv hD h2sq
    have h85 : 85 * s62D * s62D / 100 / s62D = 850000 := by decide
    dsimp [h2d]; linarith [hdiv, h85]
  have herrp_le : errp ≤ 7300 := by
    have hsq : h2d * h2d ≤ 850001 * 850001 := by nlinarith
    have hdiv := s62_ediv_le_ediv (by decide : (0 : Int) < 100 * s62D) hsq
    have hval : (850001 * 850001 : Int) / (100 * s62D) = 7225 := by decide
    dsimp [errp]; linarith [hdiv, hval]
  have hexp_half_ub : ‖Complex.exp (s62ToC (zr, zi) / 2)‖ ≤ 4 := by
    have hid : Complex.exp (s62ToC (zr, zi) / 2) =
        Complex.exp (s62ToC h) +
          (Complex.exp (s62ToC (zr, zi) / 2) - Complex.exp (s62ToC h)) := by
      ring
    have hnt := norm_add_le (Complex.exp (s62ToC h))
      (Complex.exp (s62ToC (zr, zi) / 2) - Complex.exp (s62ToC h))
    rw [← hid] at hnt
    dsimp [s62Scale] at hshift_h
    linarith [hnt, hexp_h_ub, hshift_h]
  have hprpi_le : s62Abs pr + s62Abs pi ≤ 8 * s62D := by
    have hprpi_norm : ‖s62ToC (pr, pi)‖ ≤ 5 := by
      have hid : s62ToC (pr, pi) =
          Complex.exp (s62ToC (zr, zi) / 2) -
            (Complex.exp (s62ToC (zr, zi) / 2) - s62ToC (pr, pi)) := by
        ring
      have hnt := norm_sub_le (Complex.exp (s62ToC (zr, zi) / 2))
        (Complex.exp (s62ToC (zr, zi) / 2) - s62ToC (pr, pi))
      rw [← hid] at hnt
      have herrp_s : s62Scale errp ≤ 1 := by
        have hr : (errp : ℝ) ≤ 7300 := by exact_mod_cast herrp_le
        dsimp [s62Scale]; linarith
      linarith [hnt, hexp_half_ub, h_half, herrp_s]
    have hl1 : s62Norm1 (s62ToC (pr, pi)) ≤ (71 / 50 : ℝ) * 5 :=
      (s62_norm1_le _).trans (mul_le_mul_of_nonneg_left hprpi_norm (by norm_num))
    rw [s62_norm1_toC] at hl1
    change ((s62Abs pr + s62Abs pi : Int) : ℝ) / 1000000 ≤ (71 / 50 : ℝ) * 5 at hl1
    have hreal : ((s62Abs pr + s62Abs pi : Int) : ℝ) ≤ ((8 * s62D : Int) : ℝ) := by
      dsimp [s62D]; push_cast at hl1 ⊢; linarith
    exact_mod_cast hreal
  have hrez_le : (71 * (((2 * (s62Abs pr + s62Abs pi) + errp) * errp) / s62D + 300)) /
      50 + 50 ≤ 200000 := by
    have hm : (2 * (s62Abs pr + s62Abs pi) + errp) * errp ≤ (16 * s62D + 7300) * 7300 := by
      nlinarith [hprpi_le, herrp_le, herrp_nn, show s62D = 1000000 from rfl]
    have hd1 := s62_ediv_le_ediv hD hm
    have hv1 : ((16 * s62D + 7300) * 7300 : Int) / s62D = 116853 := by decide
    have hm2 : 71 * (((2 * (s62Abs pr + s62Abs pi) + errp) * errp) / s62D + 300) ≤
        71 * (116853 + 300) := by
      linarith [hd1, hv1]
    have hd2 := s62_ediv_le_ediv (by decide : (0 : Int) < 50) hm2
    have hv2 : (71 * (116853 + 300) : Int) / 50 = 166357 := by decide
    linarith [hd2, hv2]
  exact ⟨h1.trans h_ub, herrp_nn, hl2_nn, hrez_nn, hrez_le⟩

private lemma s62B2Coord1D_rem_bound {ch alo ahi bc da ru remu : Int}
    (hch_nn : 0 ≤ ch) (hch_le : ch ≤ 3)
    (hdiff : s62Abs (s62D * s62D - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2 * s62D)
    (hbc_lo : 500000 ≤ bc) (hda : 0 ≤ da) (hru : 0 ≤ ru) (hru_le : ru ≤ 100000) (hremu : 0 ≤ remu)
    {u : ℂ} {δa : ℝ} (k : Fin 3)
    (huc_err : s62Norm1 (u - s62ToC (s62EvalUc ch alo ahi bc)) ≤ s62Scale ru)
    (hru_err : s62Norm1 (u - s62ToC (s62EvalUc ch alo ahi bc) -
      (δa : ℂ) * s62ToC (s62EvalTau ch alo ahi bc)) ≤ s62Scale remu)
    (hδa : |δa| ≤ s62Scale da)
    {δZ : Fin 3 → ℂ} (hδZ : ∀ j : Fin 3, ‖δZ j‖ < 1 / 10000000) :
    let uc := s62EvalUc ch alo ahi bc
    let tau := s62EvalTau ch alo ahi bc
    let u2 := s62CmulD uc uc
    let zoff := s62B2ZOff uc u2 k.1
    let v12 := s62Cadd (s62B2V1 k.1) (s62CmulD (2 * uc.1, 2 * uc.2) (s62B2V2 k.1))
    let ak := s62CmulD v12 tau
    let Δz : ℂ := δZ k + (u * b2V1 k + u ^ 2 * b2V2 k - s62ToC zoff)
    let remzl2 := (130 * remu) / 100 + (35 * ((ru * ru) / s62D)) / 100 + (10 * da) / s62D + 50
    let dzub := (130 * ru) / 100 + 30
    ‖Δz‖ ≤ s62Scale dzub ∧ ‖Δz - (δa : ℂ) * s62ToC ak‖ ≤ s62Scale (remzl2 - 30) := by
  intro uc tau u2 zoff v12 ak Δz remzl2 dzub
  have hD : (0 : Int) < s62D := by decide
  have huc_n := s62_evalUc_norm_le hch_nn hch_le hdiff
  have hdu : ‖u - s62ToC uc‖ ≤ s62Scale ru := (s62_norm_le_norm1 _).trans huc_err
  have hru_n : ‖u - s62ToC uc - (δa : ℂ) * s62ToC tau‖ ≤ s62Scale remu :=
    (s62_norm_le_norm1 _).trans hru_err
  have hv := b2_norm_b2V1_b2V2 k
  have hv12_n : ‖b2V1 k + 2 * s62ToC uc * b2V2 k‖ ≤ 120 / 100 := by
    have h1 := norm_add_le (b2V1 k) (2 * s62ToC uc * b2V2 k)
    have h2 : ‖(2 : ℂ) * s62ToC uc * b2V2 k‖ = 2 * ‖s62ToC uc‖ * ‖b2V2 k‖ := by
      rw [norm_mul, norm_mul]; norm_num
    have h3 : 2 * ‖s62ToC uc‖ * ‖b2V2 k‖ ≤ 2 * (1001 / 1000) * (281 / 1000) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left huc_n (by norm_num)) hv.2 (norm_nonneg _)
        (by norm_num)
    linarith [h1, h2, h3, hv.1]
  have hzoff_uc : ‖(s62ToC uc * b2V1 k + s62ToC uc ^ 2 * b2V2 k) - s62ToC zoff‖ ≤ s62Scale 6 := by
    have e1 := (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub uc uc)
    have e2 : ‖s62ToC (s62CmulD uc (s62B2V1 k.1)) - s62ToC uc * b2V1 k‖ ≤ s62Scale 2 :=
      (s62_norm_le_norm1 _).trans (by
        rw [← s62_b2V1_eq k]; exact s62_norm1_cmulD_sub uc (s62B2V1 k.1))
    have e3 : ‖s62ToC (s62CmulD u2 (s62B2V2 k.1)) - s62ToC u2 * b2V2 k‖ ≤ s62Scale 2 :=
      (s62_norm_le_norm1 _).trans (by
        rw [← s62_b2V2_eq k]; exact s62_norm1_cmulD_sub u2 (s62B2V2 k.1))
    have hid : (s62ToC uc * b2V1 k + s62ToC uc ^ 2 * b2V2 k) - s62ToC zoff =
        (s62ToC uc * b2V1 k - s62ToC (s62CmulD uc (s62B2V1 k.1))) +
        (s62ToC u2 * b2V2 k - s62ToC (s62CmulD u2 (s62B2V2 k.1))) +
        (s62ToC uc ^ 2 - s62ToC u2) * b2V2 k := by
      dsimp [zoff, s62B2ZOff]; rw [s62_toC_add]; ring
    rw [hid]
    have ht1 := norm_add_le
      ((s62ToC uc * b2V1 k - s62ToC (s62CmulD uc (s62B2V1 k.1))) +
        (s62ToC u2 * b2V2 k - s62ToC (s62CmulD u2 (s62B2V2 k.1))))
      ((s62ToC uc ^ 2 - s62ToC u2) * b2V2 k)
    have ht2 := norm_add_le (s62ToC uc * b2V1 k - s62ToC (s62CmulD uc (s62B2V1 k.1)))
      (s62ToC u2 * b2V2 k - s62ToC (s62CmulD u2 (s62B2V2 k.1)))
    have e1' : ‖(s62ToC uc ^ 2 - s62ToC u2) * b2V2 k‖ ≤ s62Scale 2 := by
      rw [norm_mul]
      have hsq : ‖s62ToC uc ^ 2 - s62ToC u2‖ ≤ s62Scale 2 := by
        simpa [pow_two, norm_sub_rev] using e1
      have hm := mul_le_mul hsq hv.2 (norm_nonneg _) (s62Scale_nonneg (by decide))
      dsimp [s62Scale] at hm ⊢; linarith
    have e2' : ‖s62ToC uc * b2V1 k - s62ToC (s62CmulD uc (s62B2V1 k.1))‖ ≤ s62Scale 2 := by
      simpa [norm_sub_rev] using e2
    have e3' : ‖s62ToC u2 * b2V2 k - s62ToC (s62CmulD u2 (s62B2V2 k.1))‖ ≤ s62Scale 2 := by
      simpa [norm_sub_rev] using e3
    dsimp [s62Scale] at e1' e2' e3' ht1 ht2 ⊢; linarith
  have hdz_ub : ‖Δz‖ ≤ s62Scale dzub := by
    have hid : Δz = δZ k + ((u - s62ToC uc) * (b2V1 k + 2 * s62ToC uc * b2V2 k) +
        (u - s62ToC uc) ^ 2 * b2V2 k +
        ((s62ToC uc * b2V1 k + s62ToC uc ^ 2 * b2V2 k) - s62ToC zoff)) := by
      dsimp [Δz]; ring
    rw [hid]
    have ht1 := norm_add_le (δZ k)
      ((u - s62ToC uc) * (b2V1 k + 2 * s62ToC uc * b2V2 k) +
        (u - s62ToC uc) ^ 2 * b2V2 k +
        ((s62ToC uc * b2V1 k + s62ToC uc ^ 2 * b2V2 k) - s62ToC zoff))
    have ht2 := norm_add_le ((u - s62ToC uc) * (b2V1 k + 2 * s62ToC uc * b2V2 k) +
      (u - s62ToC uc) ^ 2 * b2V2 k)
      ((s62ToC uc * b2V1 k + s62ToC uc ^ 2 * b2V2 k) - s62ToC zoff)
    have ht3 := norm_add_le ((u - s62ToC uc) * (b2V1 k + 2 * s62ToC uc * b2V2 k))
      ((u - s62ToC uc) ^ 2 * b2V2 k)
    have m1 : ‖(u - s62ToC uc) * (b2V1 k + 2 * s62ToC uc * b2V2 k)‖ ≤
        (120 / 100 : ℝ) * s62Scale ru := by
      rw [norm_mul]
      exact (mul_le_mul hdu hv12_n (norm_nonneg _) (s62Scale_nonneg hru)).trans_eq (mul_comm _ _)
    have m2 : ‖(u - s62ToC uc) ^ 2 * b2V2 k‖ ≤ (3 / 100 : ℝ) * s62Scale ru := by
      rw [norm_mul, norm_pow]
      have hru_tenth : ‖u - s62ToC uc‖ ≤ 1 / 10 := by
        have hs : s62Scale ru ≤ 1 / 10 := by
          have hr : (ru : ℝ) ≤ 100000 := by exact_mod_cast hru_le
          dsimp [s62Scale]; linarith
        exact hdu.trans hs
      have hru_sc := s62Scale_nonneg hru
      have hm := mul_le_mul (mul_le_mul hru_tenth hdu (norm_nonneg _) (by norm_num)) hv.2
        (norm_nonneg _) (mul_nonneg (by norm_num) hru_sc)
      rw [pow_two]; linarith [hm, hru_sc]
    have hed := div_le_div_of_nonneg_right
      (s62_real_div_le_ediv_add_one (n := 130 * ru) (d := 100) (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have hcomb : (120 / 100 : ℝ) * s62Scale ru + (3 / 100 : ℝ) * s62Scale ru + s62Scale 7 ≤
        s62Scale dzub := by
      dsimp [s62Scale, dzub] at hed ⊢; push_cast at hed ⊢
      have hr : (0 : ℝ) ≤ (ru : ℝ) := by exact_mod_cast hru
      linarith
    dsimp [s62Scale] at m1 m2 hzoff_uc hcomb ⊢
    linarith [ht1, ht2, ht3, (hδZ k).le, m1, m2, hzoff_uc, hcomb,
      show (1 / 10000000 : ℝ) ≤ (1 : ℝ) / 1000000 by norm_num]
  have htau_n : ‖s62ToC tau‖ ≤ 3 := by
    let ac := 5 * (alo + ahi)
    let slope := (ac * s62D) / bc
    have habs : s62Abs ac ≤ 1002000 := by
      have hs : (ac ^ 2 + bc ^ 2 : Int) ≤ s62D * s62D + 2 * s62D := by
        dsimp [ac, s62Abs] at hdiff ⊢; split_ifs at hdiff <;> omega
      have hsq : ac ^ 2 ≤ 1002000 ^ 2 := by
        nlinarith [sq_nonneg bc, show s62D = 1000000 from rfl]
      have hpos : s62Abs ac * s62Abs ac = ac ^ 2 := by
        dsimp [s62Abs]; split_ifs <;> ring
      dsimp [s62Abs] at *; split_ifs <;> nlinarith
    have hslope_bnd : -2004000 ≤ slope ∧ slope ≤ 2004000 := by
      have hac_b : -1002000 ≤ ac ∧ ac ≤ 1002000 := by
        dsimp [s62Abs] at habs; split_ifs at habs <;> omega
      have hqr : bc * ((ac * s62D) / bc) + (ac * s62D) % bc = ac * s62D :=
        Int.mul_ediv_add_emod (ac * s62D) bc
      have hr0 := Int.emod_nonneg (ac * s62D) (by omega : bc ≠ 0)
      have hrbc := Int.emod_lt_of_pos (ac * s62D) (by omega : 0 < bc)
      change -2004000 ≤ (ac * s62D) / bc ∧ (ac * s62D) / bc ≤ 2004000
      constructor
      · have h1 : -2004000 * bc ≤ ac * s62D := by
          nlinarith [hac_b.1, hbc_lo, show s62D = 1000000 from rfl]
        have h2 : bc * ((ac * s62D) / bc) + bc > -2004000 * bc := by linarith
        nlinarith
      · have h1 : ac * s62D ≤ 2004000 * bc := by
          nlinarith [hac_b.2, hbc_lo, show s62D = 1000000 from rfl]
        have h2 : bc * ((ac * s62D) / bc) ≤ 2004000 * bc := by linarith
        nlinarith
    have hsq_tau : tau.1 ^ 2 + tau.2 ^ 2 ≤ (3 * s62D) ^ 2 := by
      rcases (by omega : ch = 0 ∨ ch = 1 ∨ ch = 2 ∨ ch = 3) with rfl | rfl | rfl | rfl <;>
        · dsimp [tau, s62EvalTau]
          nlinarith [hslope_bnd.1, hslope_bnd.2, show s62D = 1000000 from rfl]
    have hsq_norm : ‖s62ToC tau‖ ^ 2 ≤ 3 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [s62ToC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add]
      dsimp [s62Scale]
      have hr : ((tau.1 : ℝ) ^ 2 + (tau.2 : ℝ) ^ 2) ≤ ((3 * s62D : Int) : ℝ) ^ 2 := by
        exact_mod_cast hsq_tau
      have hd0 : ((3 * s62D : Int) : ℝ) = 3 * 1000000 := by
        dsimp [s62D]; norm_num
      nlinarith [hr, hd0]
    nlinarith [norm_nonneg (s62ToC tau)]
  let du : ℂ := u - s62ToC uc
  let rem : ℂ := du - (δa : ℂ) * s62ToC tau
  have hid : Δz - (δa : ℂ) * s62ToC ak =
      δZ k +
      ((s62ToC uc * b2V1 k + s62ToC uc ^ 2 * b2V2 k) - s62ToC zoff) +
      rem * (b2V1 k + 2 * s62ToC uc * b2V2 k) +
      du ^ 2 * b2V2 k +
      (δa : ℂ) * (s62ToC tau * (b2V1 k + 2 * s62ToC uc * b2V2 k) - s62ToC ak) := by
    dsimp [Δz, rem, du]; ring
  have t1 : ‖δZ k‖ ≤ s62Scale 1 :=
    (hδZ k).le.trans (by dsimp [s62Scale]; norm_num)
  have t3 : ‖rem * (b2V1 k + 2 * s62ToC uc * b2V2 k)‖ ≤
      s62Scale ((130 * remu) / 100 + 2) := by
    rw [norm_mul]
    have hrem' : ‖rem‖ ≤ s62Scale remu := by
      change ‖u - s62ToC uc - (δa : ℂ) * s62ToC tau‖ ≤ s62Scale remu; exact hru_n
    have hm := mul_le_mul hrem' hv12_n (norm_nonneg _) (s62Scale_nonneg hremu)
    have hed := div_le_div_of_nonneg_right
      (s62_real_div_le_ediv_add_one (n := 130 * remu) (d := 100) (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have hremu_r : (0 : ℝ) ≤ (remu : ℝ) := by exact_mod_cast hremu
    have hm2 : ‖rem‖ * ‖b2V1 k + 2 * s62ToC uc * b2V2 k‖ ≤
        (120 / 100 : ℝ) * s62Scale remu := by linarith
    dsimp [s62Scale] at hm2 hed ⊢; push_cast at hed ⊢; linarith [hm2, hed, hremu_r]
  have t4 : ‖du ^ 2 * b2V2 k‖ ≤ s62Scale ((35 * ((ru * ru) / s62D)) / 100 + 2) := by
    rw [norm_mul, norm_pow]
    have hsq : ‖du‖ ^ 2 ≤ s62Scale ((ru * ru) / s62D + 1) := by
      have h1 : ‖du‖ ^ 2 ≤ s62Scale ru * s62Scale ru := by
        have := pow_le_pow_left₀ (norm_nonneg du) hdu 2
        linarith [this, show s62Scale ru ^ 2 = s62Scale ru * s62Scale ru by ring]
      have hed := div_le_div_of_nonneg_right (s62_real_div_le_ediv_add_one (n := ru * ru) hD)
        (by norm_num : (0 : ℝ) ≤ 1000000)
      dsimp [s62Scale, s62D] at h1 hed ⊢; push_cast at hed ⊢; linarith
    have hm := mul_le_mul hsq hv.2 (norm_nonneg _) (s62Scale_nonneg (by
      exact Int.add_nonneg (Int.ediv_nonneg (Int.mul_nonneg hru hru) hD.le) (by decide)))
    have hed := div_le_div_of_nonneg_right
      (s62_real_div_le_ediv_add_one (n := 35 * ((ru * ru) / s62D)) (d := 100) (by norm_num))
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have hnn : (0 : ℝ) ≤ (((ru * ru) / s62D : Int) : ℝ) := by
      exact_mod_cast Int.ediv_nonneg (Int.mul_nonneg hru hru) hD.le
    dsimp [s62Scale] at hm hed ⊢; push_cast at hm hed ⊢
    linarith [hm, hed, hnn]
  have t5 : ‖(δa : ℂ) * (s62ToC tau * (b2V1 k + 2 * s62ToC uc * b2V2 k) - s62ToC ak)‖ ≤
      s62Scale ((10 * da) / s62D + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2u : s62ToC (2 * uc.1, 2 * uc.2) = 2 * s62ToC uc := by
      apply Complex.ext <;> (simp [s62ToC, s62Scale]; ring)
    have hv12_diff : ‖(b2V1 k + 2 * s62ToC uc * b2V2 k) - s62ToC v12‖ ≤ s62Scale 2 := by
      have heqv : (b2V1 k + 2 * s62ToC uc * b2V2 k) - s62ToC v12 =
          -(s62ToC (s62CmulD (2 * uc.1, 2 * uc.2) (s62B2V2 k.1)) -
            s62ToC (2 * uc.1, 2 * uc.2) * s62ToC (s62B2V2 k.1)) := by
        dsimp [v12]; rw [s62_toC_add, s62_b2V1_eq k, s62_b2V2_eq k, h2u]; ring
      rw [heqv, norm_neg]
      exact (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub _ _)
    have hak_diff : ‖s62ToC tau * s62ToC v12 - s62ToC ak‖ ≤ s62Scale 2 := by
      have heqv : s62ToC tau * s62ToC v12 - s62ToC ak =
          -(s62ToC (s62CmulD v12 tau) - s62ToC v12 * s62ToC tau) := by
        dsimp [ak]; ring
      rw [heqv, norm_neg]
      exact (s62_norm_le_norm1 _).trans (s62_norm1_cmulD_sub _ _)
    have htot : ‖s62ToC tau * (b2V1 k + 2 * s62ToC uc * b2V2 k) - s62ToC ak‖ ≤ s62Scale 8 := by
      have heq : s62ToC tau * (b2V1 k + 2 * s62ToC uc * b2V2 k) - s62ToC ak =
          s62ToC tau * ((b2V1 k + 2 * s62ToC uc * b2V2 k) - s62ToC v12) +
          (s62ToC tau * s62ToC v12 - s62ToC ak) := by ring
      rw [heq]
      have hnt := norm_add_le (s62ToC tau * ((b2V1 k + 2 * s62ToC uc * b2V2 k) - s62ToC v12))
        (s62ToC tau * s62ToC v12 - s62ToC ak)
      rw [norm_mul] at hnt
      have hm := mul_le_mul htau_n hv12_diff (norm_nonneg _) (by norm_num)
      dsimp [s62Scale] at hm hak_diff hnt ⊢; linarith
    have hmul : |δa| * ‖s62ToC tau * (b2V1 k + 2 * s62ToC uc * b2V2 k) - s62ToC ak‖ ≤
        s62Scale da * (8 / 1000000 : ℝ) := by
      have hm := mul_le_mul hδa htot (norm_nonneg _) (s62Scale_nonneg hda)
      simpa [s62Scale] using hm
    have hda_r : (0 : ℝ) ≤ (da : ℝ) := by exact_mod_cast hda
    have hmul2 : s62Scale da * (8 / 1000000 : ℝ) ≤
        ((10 * da : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; linarith
    have hed := div_le_div_of_nonneg_right (s62_real_div_le_ediv_add_one (n := 10 * da) hD)
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have hfin := hmul.trans hmul2
    dsimp [s62Scale, s62D] at hfin hed ⊢; push_cast at hfin hed ⊢; linarith
  have n1 := norm_add_le (δZ k + ((s62ToC uc * b2V1 k + s62ToC uc ^ 2 * b2V2 k) - s62ToC zoff) +
    rem * (b2V1 k + 2 * s62ToC uc * b2V2 k) + du ^ 2 * b2V2 k)
    ((δa : ℂ) * (s62ToC tau * (b2V1 k + 2 * s62ToC uc * b2V2 k) - s62ToC ak))
  have n2 := norm_add_le (δZ k + ((s62ToC uc * b2V1 k + s62ToC uc ^ 2 * b2V2 k) - s62ToC zoff) +
    rem * (b2V1 k + 2 * s62ToC uc * b2V2 k)) (du ^ 2 * b2V2 k)
  have n3 := norm_add_le (δZ k + ((s62ToC uc * b2V1 k + s62ToC uc ^ 2 * b2V2 k) - s62ToC zoff))
    (rem * (b2V1 k + 2 * s62ToC uc * b2V2 k))
  have n4 := norm_add_le (δZ k) ((s62ToC uc * b2V1 k + s62ToC uc ^ 2 * b2V2 k) - s62ToC zoff)
  refine ⟨hdz_ub, ?_⟩
  rw [hid]
  dsimp [s62Scale, remzl2] at t1 hzoff_uc t3 t4 t5 ⊢
  push_cast at *; linarith [n1, n2, n3, n4, t1, hzoff_uc, t3, t4, t5]

private lemma s62B2Coord1D_exp_bound
    {wck_v ak : S62C} {wc_exact Δz : ℂ} {δa : ℝ}
    {errwc wcl1 dzub remzl2 da e2l2 : Int}
    (he2l2_def : e2l2 = (wcl1 * ((dzub * dzub) / s62D + remzl2)) / s62D)
    (hda : 0 ≤ da) (hda_le : da ≤ 1000000)
    (herrwc_nn : 0 ≤ errwc) (herrwc_le : errwc ≤ 6 * s62D)
    (hwcl1_nn : 0 ≤ wcl1) (hdzub_nn : 0 ≤ dzub) (hdzub_le : dzub ≤ s62D)
    (hremzl2_nn : 0 ≤ remzl2)
    (hwc_err : s62Norm1 (wc_exact - s62ToC wck_v) ≤ s62Scale errwc)
    (hwc_n : ‖wc_exact‖ ≤ s62Scale wcl1)
    (hdz_ub : ‖Δz‖ ≤ s62Scale dzub)
    (hdz_rem : ‖Δz - (δa : ℂ) * s62ToC ak‖ ≤ s62Scale (remzl2 - 30))
    (hδa : |δa| ≤ s62Scale da) :
    let wak_v := s62CmulD wck_v ak
    let e2k := (71 * e2l2) / 50 + errwc + (errwc * ((s62CL1 ak * da) / s62D)) / s62D + 50
    s62Norm1 (wc_exact * Complex.exp Δz - (s62ToC wck_v + (δa : ℂ) * s62ToC wak_v)) ≤
      s62Scale e2k ∧ 0 ≤ e2k := by
  intro wak_v e2k
  have hD : (0 : Int) < s62D := by decide
  have he2l2_nn : 0 ≤ e2l2 := by
    rw [he2l2_def]
    exact Int.ediv_nonneg (Int.mul_nonneg hwcl1_nn (Int.add_nonneg
      (Int.ediv_nonneg (Int.mul_nonneg hdzub_nn hdzub_nn) hD.le) hremzl2_nn)) hD.le
  have he2k_nn : 0 ≤ e2k := by
    have h1 := Int.ediv_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 71) he2l2_nn)
      (by decide : (0 : Int) ≤ 50)
    have h2 := Int.ediv_nonneg (Int.mul_nonneg herrwc_nn
      (Int.ediv_nonneg (Int.mul_nonneg (s62_cl1_nonneg ak) hda) hD.le)) hD.le
    dsimp [e2k]; linarith
  have hdz_le1 : ‖Δz‖ ≤ 1 := by
    refine hdz_ub.trans ?_
    have hdz_r : (dzub : ℝ) ≤ 1000000 := by exact_mod_cast hdzub_le
    dsimp [s62Scale]; linarith
  have hexp_rem : ‖Complex.exp Δz - (1 + (δa : ℂ) * s62ToC ak)‖ ≤
      s62Scale ((dzub * dzub) / s62D + remzl2) := by
    have h_e := s62_exp_sub_one_sub_le hdz_le1
    have hsq : ‖Δz‖ ^ 2 ≤ s62Scale ((dzub * dzub) / s62D + 1) := by
      have h1 : ‖Δz‖ ^ 2 ≤ s62Scale dzub * s62Scale dzub := by
        have := pow_le_pow_left₀ (norm_nonneg Δz) hdz_ub 2
        linarith [this, show s62Scale dzub ^ 2 = s62Scale dzub * s62Scale dzub by ring]
      have hed := div_le_div_of_nonneg_right (s62_real_div_le_ediv_add_one (n := dzub * dzub) hD)
        (by norm_num : (0 : ℝ) ≤ 1000000)
      dsimp [s62Scale, s62D] at h1 hed ⊢; push_cast at hed ⊢; linarith
    have hid : Complex.exp Δz - (1 + (δa : ℂ) * s62ToC ak) =
        (Complex.exp Δz - (1 + Δz)) + (Δz - (δa : ℂ) * s62ToC ak) := by ring
    rw [hid]
    have hnt := norm_add_le (Complex.exp Δz - (1 + Δz)) (Δz - (δa : ℂ) * s62ToC ak)
    dsimp [s62Scale] at h_e hsq hdz_rem ⊢; push_cast at *; linarith
  have hmain : s62Norm1 (wc_exact * (Complex.exp Δz - (1 + (δa : ℂ) * s62ToC ak))) ≤
      s62Scale ((71 * e2l2) / 50 + 3) := by
    have hn : ‖wc_exact * (Complex.exp Δz - (1 + (δa : ℂ) * s62ToC ak))‖ ≤
        s62Scale (e2l2 + 1) := by
      rw [norm_mul]
      have hm := mul_le_mul hwc_n hexp_rem (norm_nonneg _) (s62Scale_nonneg hwcl1_nn)
      have hed := div_le_div_of_nonneg_right
        (s62_real_div_le_ediv_add_one (n := wcl1 * ((dzub * dzub) / s62D + remzl2)) hD)
        (by norm_num : (0 : ℝ) ≤ 1000000)
      rw [← he2l2_def] at hed
      dsimp [s62Scale, s62D] at hm hed ⊢; push_cast at hm hed ⊢; linarith
    have hl1 := (s62_norm1_le _).trans (mul_le_mul_of_nonneg_left hn (by norm_num))
    have hed := div_le_div_of_nonneg_right
      (s62_real_div_le_ediv_add_one (n := 71 * e2l2) (d := 50) (by decide))
      (by norm_num : (0 : ℝ) ≤ 1000000)
    dsimp [s62Scale] at hl1 hed ⊢; push_cast at hl1 hed ⊢; linarith
  have hda_mul_err : s62Norm1 ((δa : ℂ) * (wc_exact - s62ToC wck_v) * s62ToC ak) ≤
      s62Scale ((errwc * ((s62CL1 ak * da) / s62D)) / s62D + 8) := by
    have ha1 := s62_norm1_mul ((δa : ℂ) * (wc_exact - s62ToC wck_v)) (s62ToC ak)
    have ha2 : s62Norm1 ((δa : ℂ) * (wc_exact - s62ToC wck_v)) =
        |δa| * s62Norm1 (wc_exact - s62ToC wck_v) := by
      simpa using s62_norm1_ofReal_mul δa (wc_exact - s62ToC wck_v)
    rw [ha2, s62_norm1_toC] at ha1
    have h_ak_da : s62Scale da * s62Scale (s62CL1 ak) ≤ s62Scale ((s62CL1 ak * da) / s62D + 1) := by
      have hed := s62_real_div_le_ediv_add_one (n := s62CL1 ak * da) hD
      dsimp [s62Scale, s62D] at hed ⊢; push_cast at hed ⊢; linarith
    have hm1 : |δa| * s62Norm1 (wc_exact - s62ToC wck_v) * s62Scale (s62CL1 ak) ≤
        s62Scale errwc * s62Scale ((s62CL1 ak * da) / s62D + 1) := by
      have h1 : |δa| * s62Norm1 (wc_exact - s62ToC wck_v) ≤ s62Scale da * s62Scale errwc :=
        mul_le_mul hδa hwc_err (s62_norm1_nonneg _) (s62Scale_nonneg hda)
      have h2 := mul_le_mul_of_nonneg_right h1 (s62Scale_nonneg (s62_cl1_nonneg ak))
      have h3 : s62Scale da * s62Scale errwc * s62Scale (s62CL1 ak) =
          s62Scale errwc * (s62Scale da * s62Scale (s62CL1 ak)) := by ring
      rw [h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left h_ak_da (s62Scale_nonneg herrwc_nn))
    have hed2 := div_le_div_of_nonneg_right
      (s62_real_div_le_ediv_add_one (n := errwc * ((s62CL1 ak * da) / s62D)) hD)
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have hdiv6 : s62Scale errwc * s62Scale 1 ≤ s62Scale 6 := by
      have hsc : s62Scale errwc ≤ 6 := by
        have hr : (errwc : ℝ) ≤ 6000000 := by
          exact_mod_cast herrwc_le.trans (by norm_num [s62D])
        dsimp [s62Scale]; linarith
      dsimp [s62Scale] at hsc ⊢; linarith
    dsimp [s62Scale, s62D] at ha1 hm1 hed2 hdiv6 ⊢; push_cast at ha1 hm1 hed2 hdiv6 ⊢
    linarith [ha1, hm1, hed2, hdiv6]
  have hda_cmul : s62Norm1 ((δa : ℂ) * (s62ToC wak_v - s62ToC wck_v * s62ToC ak)) ≤
      s62Scale 2 := by
    rw [s62_norm1_ofReal_mul]
    have hda1 : |δa| ≤ 1 := hδa.trans (by
      have hr : (da : ℝ) ≤ 1000000 := by exact_mod_cast hda_le
      dsimp [s62Scale]; linarith)
    have hcm : s62Norm1 (s62ToC wak_v - s62ToC wck_v * s62ToC ak) ≤ s62Scale 2 :=
      s62_norm1_cmulD_sub wck_v ak
    have hm := mul_le_mul hda1 hcm (s62_norm1_nonneg _) (by norm_num)
    linarith
  have hW0_diff : wc_exact * Complex.exp Δz - (s62ToC wck_v + (δa : ℂ) * s62ToC wak_v) =
      wc_exact * (Complex.exp Δz - (1 + (δa : ℂ) * s62ToC ak)) +
      (wc_exact - s62ToC wck_v) +
      ((δa : ℂ) * (wc_exact - s62ToC wck_v) * s62ToC ak -
        (δa : ℂ) * (s62ToC wak_v - s62ToC wck_v * s62ToC ak)) := by ring
  refine ⟨?_, he2k_nn⟩
  rw [hW0_diff]
  have s1 := s62_norm1_add
    (wc_exact * (Complex.exp Δz - (1 + (δa : ℂ) * s62ToC ak)) + (wc_exact - s62ToC wck_v))
    ((δa : ℂ) * (wc_exact - s62ToC wck_v) * s62ToC ak -
      (δa : ℂ) * (s62ToC wak_v - s62ToC wck_v * s62ToC ak))
  have s2 := s62_norm1_add (wc_exact * (Complex.exp Δz - (1 + (δa : ℂ) * s62ToC ak)))
    (wc_exact - s62ToC wck_v)
  have s3 := s62_norm1_sub ((δa : ℂ) * (wc_exact - s62ToC wck_v) * s62ToC ak)
    ((δa : ℂ) * (s62ToC wak_v - s62ToC wck_v * s62ToC ak))
  dsimp [s62Scale, e2k] at hmain hwc_err hda_mul_err hda_cmul ⊢
  push_cast at *; linarith

private lemma s62B2Coord1D_sound {ch alo ahi bc da ru remu : Int}
    (hch_nn : 0 ≤ ch) (hch_le : ch ≤ 3)
    (hdiff : s62Abs (s62D * s62D - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2 * s62D)
    (hbc_lo : 500000 ≤ bc) (hda : 0 ≤ da) (hda_le : da ≤ 1000000)
    (hru : 0 ≤ ru) (hru_le : ru ≤ 100000) (hremu : 0 ≤ remu)
    {u : ℂ} {δa : ℝ}
    (huc_err : s62Norm1 (u - s62ToC (s62EvalUc ch alo ahi bc)) ≤ s62Scale ru)
    (hru_err : s62Norm1 (u - s62ToC (s62EvalUc ch alo ahi bc) -
      (δa : ℂ) * s62ToC (s62EvalTau ch alo ahi bc)) ≤ s62Scale remu)
    (hδa : |δa| ≤ s62Scale da)
    {δZ : Fin 3 → ℂ} (hδZ : ∀ j : Fin 3, ‖δZ j‖ < 1 / 10000000)
    (k : Fin 3) {wck wak : S62C} {e2k : Int}
    (hk_res : let uc := s62EvalUc ch alo ahi bc
      let tau := s62EvalTau ch alo ahi bc
      let u2 := s62CmulD uc uc
      let zoff := s62B2ZOff uc u2 k.1
      s62B2Coord1D uc tau zoff da ru remu k.1 = some (wck, wak, e2k)) :
    let W₀ : Fin 3 → ℂ := fun j => invExpMap3 (fun i =>
      b2SlideLog (-2 / 1000) i + δZ i + u * b2V1 i + u ^ 2 * b2V2 i) j
    s62Norm1 (W₀ k - (s62ToC wck + (δa : ℂ) * s62ToC wak)) ≤ s62Scale e2k ∧ 0 ≤ e2k := by
  intro W₀
  let uc := s62EvalUc ch alo ahi bc
  let tau := s62EvalTau ch alo ahi bc
  let u2 := s62CmulD uc uc
  let zoff := s62B2ZOff uc u2 k.1
  dsimp [s62B2Coord1D] at hk_res
  split_ifs at hk_res with hh2sq
  cases hk_res
  have hD : (0 : Int) < s62D := by decide
  have h2sq_le : (zoff.1 / 2) * (zoff.1 / 2) + ((2000 + zoff.2) / 2) * ((2000 + zoff.2) / 2) ≤
      85 * s62D * s62D / 100 := not_lt.mp hh2sq
  have ht4 := s62_b2T4Sq_sound h2sq_le
  set p4 := s62B2T4Sq zoff.1 (2000 + zoff.2)
  set ezc := p4.1
  set errez := (71 * (((2 * (s62Abs p4.2.1 + s62Abs p4.2.2) +
    ((((zoff.1 / 2) * (zoff.1 / 2) + ((2000 + zoff.2) / 2) * ((2000 + zoff.2) / 2)) / s62D + 1) *
      (((zoff.1 / 2) * (zoff.1 / 2) + ((2000 + zoff.2) / 2) * ((2000 + zoff.2) / 2)) / s62D + 1) /
      (100 * s62D) + 60)) *
    ((((zoff.1 / 2) * (zoff.1 / 2) + ((2000 + zoff.2) / 2) * ((2000 + zoff.2) / 2)) / s62D + 1) *
      (((zoff.1 / 2) * (zoff.1 / 2) + ((2000 + zoff.2) / 2) * ((2000 + zoff.2) / 2)) / s62D + 1) /
      (100 * s62D) + 60)) / s62D + 300)) / 50 + 50
  set wb := s62B2WBase k.1
  set wck_v := s62CmulD wb ezc
  set errwc := (s62CL1 wb * errez) / s62D + 50
  set v12 := s62Cadd (s62B2V1 k.1) (s62CmulD (2 * uc.1, 2 * uc.2) (s62B2V2 k.1))
  set ak := s62CmulD v12 tau
  set remzl2 := (130 * remu) / 100 + (35 * ((ru * ru) / s62D)) / 100 + (10 * da) / s62D + 50
  set wcl1 := s62CL1 wck_v + errwc
  set dzub := (130 * ru) / 100 + 30
  set e2l2 := (wcl1 * ((dzub * dzub) / s62D + remzl2)) / s62D
  have herrwc_nn : 0 ≤ errwc := by
    have hed := Int.ediv_nonneg (Int.mul_nonneg (s62_cl1_nonneg wb) ht4.2.2.2.1) hD.le
    dsimp [errwc]; linarith
  have hremzl2_nn : 0 ≤ remzl2 := by
    have h1 := Int.ediv_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 130) hremu)
      (by decide : (0 : Int) ≤ 100)
    have h2 := Int.ediv_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 35)
      (Int.ediv_nonneg (Int.mul_nonneg hru hru) hD.le)) (by decide : (0 : Int) ≤ 100)
    have h3 := Int.ediv_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 10) hda) hD.le
    dsimp [remzl2]; linarith
  have hdzub_nn : 0 ≤ dzub := by
    have h1 := Int.ediv_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 130) hru)
      (by decide : (0 : Int) ≤ 100)
    dsimp [dzub]; linarith
  have hdzub_le : dzub ≤ s62D := by
    have hm : 130 * ru ≤ 130 * 100000 := by linarith
    have hd := s62_ediv_le_ediv (by decide : (0 : Int) < 100) hm
    have hv1 : (130 * 100000 : Int) / 100 = 130000 := by decide
    dsimp [dzub, s62D]; linarith [hd, hv1]
  have hwcl1_nn : 0 ≤ wcl1 := Int.add_nonneg (s62_cl1_nonneg wck_v) herrwc_nn
  have herrwc_le : errwc ≤ 6 * s62D := by
    have hwb : s62CL1 wb ≤ 25 * s62D := by
      dsimp [wb]; fin_cases k <;> decide
    have hm : s62CL1 wb * errez ≤ 25 * s62D * 200000 := by
      nlinarith [hwb, ht4.2.2.2.2, ht4.2.2.2.1, show s62D = 1000000 from rfl]
    have hd := s62_ediv_le_ediv hD hm
    have hv : (25 * s62D * 200000 : Int) / s62D = 5000000 := by decide
    dsimp [errwc, s62D] at hd hv ⊢; linarith [hd, hv]
  let zc : ℂ := s62ToC (zoff.1, 2000 + zoff.2)
  let wc_exact : ℂ := witnessCutMinusGlobal3 k * Complex.exp zc
  have hwc_err : s62Norm1 (wc_exact - s62ToC wck_v) ≤ s62Scale errwc := by
    have hid : wc_exact - s62ToC wck_v =
        s62ToC wb * (Complex.exp zc - s62ToC ezc) -
          (s62ToC (s62CmulD wb ezc) - s62ToC wb * s62ToC ezc) := by
      dsimp [wc_exact, wck_v]; rw [s62_b2WBase_eq k]; ring
    rw [hid]
    have ht := s62_norm1_sub (s62ToC wb * (Complex.exp zc - s62ToC ezc))
      (s62ToC (s62CmulD wb ezc) - s62ToC wb * s62ToC ezc)
    have ht4_1 : s62Norm1 (Complex.exp zc - s62ToC ezc) ≤ s62Scale errez := ht4.1
    have hm1 := le_trans (s62_norm1_mul (s62ToC wb) (Complex.exp zc - s62ToC ezc))
      (mul_le_mul (by rw [s62_norm1_toC]) ht4_1 (s62_norm1_nonneg _)
        (s62Scale_nonneg (s62_cl1_nonneg wb)))
    have hm2 := s62_norm1_cmulD_sub wb ezc
    have hed := div_le_div_of_nonneg_right
      (s62_real_div_le_ediv_add_one (n := s62CL1 wb * errez) hD)
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have heq : s62Scale (s62CL1 wb) * s62Scale errez =
        ((s62CL1 wb * errez : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    dsimp [s62Scale, s62D, errwc] at hed hm1 hm2 ht heq ⊢
    push_cast at hed hm1 hm2 ht heq ⊢; linarith
  have hwc_n : ‖wc_exact‖ ≤ s62Scale wcl1 := by
    have h1 : ‖wc_exact‖ ≤ ‖s62ToC wck_v‖ + ‖wc_exact - s62ToC wck_v‖ := by
      have hid : wc_exact = s62ToC wck_v + (wc_exact - s62ToC wck_v) := by ring
      nth_rw 1 [hid]
      exact norm_add_le _ _
    have h2 : ‖s62ToC wck_v‖ ≤ s62Scale (s62CL1 wck_v) := s62_norm_toC_le_s62Norm1 wck_v
    have h3 : ‖wc_exact - s62ToC wck_v‖ ≤ s62Scale errwc :=
      (s62_norm_le_norm1 _).trans hwc_err
    dsimp [s62Scale, wcl1] at h1 h2 h3 ⊢; push_cast; linarith
  let Δz : ℂ := δZ k + (u * b2V1 k + u ^ 2 * b2V2 k - s62ToC zoff)
  have hW0_eq : W₀ k = wc_exact * Complex.exp Δz := by
    dsimp [W₀, invExpMap3, wc_exact, zc, Δz]
    have h_center : witnessCutMinusGlobal3 k = -Complex.exp (b2CenterLog0 k) := by
      have h_inv := invExpMap3_invLogMap3 b2_witnessCutMinusGlobal3_cut
      exact (congrArg (fun f : Fin 3 → ℂ => f k) h_inv).symm
    have hzc_eq : s62ToC (zoff.1, 2000 + zoff.2) = s62ToC zoff + (2 / 1000 : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [s62ToC, s62Scale]
      · simp [s62ToC, s62Scale]; ring
    have hslide0 : b2SlideLog (-2 / 1000) k = b2CenterLog0 k + (2 / 1000 : ℂ) * Complex.I := by
      dsimp [b2SlideLog]; push_cast; ring
    rw [h_center, hzc_eq, hslide0]
    have hexp_s : -Complex.exp (b2CenterLog0 k) * Complex.exp (s62ToC zoff + (2 / 1000 : ℂ) *
        Complex.I) * Complex.exp (δZ k + (u * b2V1 k + u ^ 2 * b2V2 k - s62ToC zoff)) =
        -Complex.exp (b2CenterLog0 k + (2 / 1000 : ℂ) * Complex.I + δZ k +
          u * b2V1 k + u ^ 2 * b2V2 k) := by
      rw [neg_mul, neg_mul, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; ring
    exact hexp_s.symm
  have hrem := s62B2Coord1D_rem_bound hch_nn hch_le hdiff hbc_lo hda hru hru_le hremu k
    huc_err hru_err hδa hδZ
  rw [hW0_eq]
  exact s62B2Coord1D_exp_bound rfl hda hda_le herrwc_nn herrwc_le hwcl1_nn hdzub_nn hdzub_le
    hremzl2_nn hwc_err hwc_n hrem.1 hrem.2 hδa

private lemma s62B2CheckLeaf1D_sound {ch alo ahi bc : Int}
    (hch_nn : 0 ≤ ch) (hch_le : ch ≤ 3)
    (halo : alo ≤ ahi) (halo_ge : -80000 ≤ alo) (hahi_le : ahi ≤ 80000)
    (hchk : s62B2CheckLeaf1D ch alo ahi bc = true)
    {u : ℂ} (hchart : s62InCircleChart ch.toNat u)
    (ha_rng : if ch = 0 ∨ ch = 1 then
        (alo : ℝ) / 100000 ≤ u.re ∧ u.re ≤ (ahi : ℝ) / 100000
      else (alo : ℝ) / 100000 ≤ u.im ∧ u.im ≤ (ahi : ℝ) / 100000)
    {t : ℝ} (ht : t ∈ Set.Ioo (-2 / 1000 : ℝ) (13 / 20))
    {δZ : Fin 3 → ℂ} (hδZ : ∀ j : Fin 3, ‖δZ j‖ < 1 / 10000000) :
    invExpMap3 (fun j => b2SlideLog t j + δZ j + u * b2V1 j + u ^ 2 * b2V2 j) ∈
      globalInvExtDomain3 := by
  dsimp [s62B2CheckLeaf1D] at hchk
  split_ifs at hchk with hbc hdiff hru hboch
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbc hdiff hru
    have hbc_lo : 500000 ≤ bc := hbc.1
    have hbc_hi : bc ≤ s62D := hbc.2
    have hdiff_le : s62Abs (s62D * s62D - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2 * s62D := by
      simpa only [← pow_two] using hdiff
    have hru_le : (s62CircleRem alo ahi ch bc).2 ≤ 100000 := hru
    have hu_norm : ‖u‖ = 1 := by
      have hu := hchart.1
      rwa [Metric.mem_sphere, dist_zero_right] at hu
    have ⟨δa, hδa, huc_err, hru_err⟩ :=
      s62_circle_param_approx hchart hch_nn hch_le hbc_lo halo ha_rng
    have hboch' : s62B2CheckLogBochAllT (s62B2ZOff (s62EvalUc ch alo ahi bc)
        (s62CmulD (s62EvalUc ch alo ahi bc) (s62EvalUc ch alo ahi bc)) 0)
        (s62B2ZOff (s62EvalUc ch alo ahi bc)
        (s62CmulD (s62EvalUc ch alo ahi bc) (s62EvalUc ch alo ahi bc)) 1)
        (s62B2ZOff (s62EvalUc ch alo ahi bc)
        (s62CmulD (s62EvalUc ch alo ahi bc) (s62EvalUc ch alo ahi bc)) 2)
        (s62CircleRem alo ahi ch bc).2 = true := hboch
    have hru_nn : 0 ≤ (s62CircleRem alo ahi ch bc).2 := by
      have h2 : (0 : ℝ) ≤ s62Scale (s62CircleRem alo ahi ch bc).2 :=
        (s62_norm1_nonneg _).trans huc_err
      dsimp [s62Scale] at h2
      exact_mod_cast (by linarith : (0 : ℝ) ≤ ((s62CircleRem alo ahi ch bc).2 : ℝ))
    have hdist' : ∀ j : Fin 3, dist (b2SlideLog t j + δZ j) (b2SlideLog t j) < 1 / 10000000 :=
      fun j => by rw [Complex.dist_eq, add_sub_cancel_left]; exact hδZ j
    have hmem_boch := s62B2CheckLogBochAllT_sound hch_nn hch_le hdiff_le
      hru_nn hru_le hu_norm huc_err ht.1 ht.2 hdist' hboch'
    exact Or.inr hmem_boch
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbc hdiff hru
    have hbc_lo : 500000 ≤ bc := hbc.1
    have hbc_hi : bc ≤ s62D := hbc.2
    have hdiff_le : s62Abs (s62D * s62D - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2 * s62D := by
      simpa only [← pow_two] using hdiff
    have hru_le : (s62CircleRem alo ahi ch bc).2 ≤ 100000 := hru
    have hda : 0 ≤ 5 * (ahi - alo) := by omega
    have hda_le : 5 * (ahi - alo) ≤ 1000000 := by omega
    have hu_norm : ‖u‖ = 1 := by
      have hu := hchart.1
      rwa [Metric.mem_sphere, dist_zero_right] at hu
    have ⟨δa, hδa, huc_err, hru_err⟩ :=
      s62_circle_param_approx hchart hch_nn hch_le hbc_lo halo ha_rng
    have hrem_ru_nn : 0 ≤ (s62CircleRem alo ahi ch bc).1 ∧
        0 ≤ (s62CircleRem alo ahi ch bc).2 := by
      have h1 : (0 : ℝ) ≤ s62Scale (s62CircleRem alo ahi ch bc).1 :=
        (s62_norm1_nonneg _).trans hru_err
      have h2 : (0 : ℝ) ≤ s62Scale (s62CircleRem alo ahi ch bc).2 :=
        (s62_norm1_nonneg _).trans huc_err
      dsimp [s62Scale] at h1 h2
      exact ⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ ((s62CircleRem alo ahi ch bc).1 : ℝ)),
        by exact_mod_cast (by linarith : (0 : ℝ) ≤ ((s62CircleRem alo ahi ch bc).2 : ℝ))⟩
    set uc := s62EvalUc ch alo ahi bc
    set tau := s62EvalTau ch alo ahi bc
    set u2 := s62CmulD uc uc
    set da := 5 * (ahi - alo)
    set remu := (s62CircleRem alo ahi ch bc).1
    set ru := (s62CircleRem alo ahi ch bc).2
    cases h0 : s62B2Coord1D uc tau (s62B2ZOff uc u2 0) da ru remu 0 with
    | none => simp [h0] at hchk
    | some p0 =>
      rcases p0 with ⟨wc0, wa0, e0⟩
      cases h1 : s62B2Coord1D uc tau (s62B2ZOff uc u2 1) da ru remu 1 with
      | none => simp [h0, h1] at hchk
      | some p1 =>
        rcases p1 with ⟨wc1, wa1, e1⟩
        cases h2 : s62B2Coord1D uc tau (s62B2ZOff uc u2 2) da ru remu 2 with
        | none => simp [h0, h1, h2] at hchk
        | some p2 =>
          rcases p2 with ⟨wc2, wa2, e2⟩
          simp only [h0, h1, h2, Bool.and_eq_true, decide_eq_true_eq] at hchk
          rcases hchk with ⟨⟨hre0, him0, hre1, him1⟩, hbr⟩
          let W₀ : Fin 3 → ℂ := fun j => invExpMap3 (fun i =>
            b2SlideLog (-2 / 1000) i + δZ i + u * b2V1 i + u ^ 2 * b2V2 i) j
          have hc0 := s62B2Coord1D_sound hch_nn hch_le hdiff_le hbc_lo hda hda_le
            hrem_ru_nn.2 hru_le hrem_ru_nn.1 huc_err hru_err hδa hδZ 0 h0
          have hc1 := s62B2Coord1D_sound hch_nn hch_le hdiff_le hbc_lo hda hda_le
            hrem_ru_nn.2 hru_le hrem_ru_nn.1 huc_err hru_err hδa hδZ 1 h1
          have hc2 := s62B2Coord1D_sound hch_nn hch_le hdiff_le hbc_lo hda hda_le
            hrem_ru_nn.2 hru_le hrem_ru_nn.1 huc_err hru_err hδa hδZ 2 h2
          have hW0_0 : s62Norm1 (W₀ 0 - (s62ToC wc0 + ((0 : ℝ) : ℂ) * s62ToC (0, 0) +
              (δa : ℂ) * s62ToC wa0)) ≤ s62Scale e0 := by
            simpa [s62ToC, s62Scale] using hc0.1
          have hW0_1 : s62Norm1 (W₀ 1 - (s62ToC wc1 + ((0 : ℝ) : ℂ) * s62ToC (0, 0) +
              (δa : ℂ) * s62ToC wa1)) ≤ s62Scale e1 := by
            simpa [s62ToC, s62Scale] using hc1.1
          have hz0 : s62Abs (0, 0).1 * (0 : Int) = 0 := by decide
          have hz1 : s62Abs (0, 0).2 * (0 : Int) = 0 := by decide
          have hre0_lt : 0 < (W₀ 0).re :=
            s62_affine_re_gt_zero (rt := 0) hW0_0 (by simp [s62Scale]) hδa
              (by rw [hz0, zero_add]; omega)
          have him0_lt : (W₀ 0).im < 0 :=
            s62_affine_im_lt_zero (rt := 0) hW0_0 (by simp [s62Scale]) hδa
              (by rw [hz1, zero_add]; omega)
          have hre1_lt : 0 < (W₀ 1).re :=
            s62_affine_re_gt_zero (rt := 0) hW0_1 (by simp [s62Scale]) hδa
              (by rw [hz0, zero_add]; omega)
          have him1_lt : (W₀ 1).im < 0 :=
            s62_affine_im_lt_zero (rt := 0) hW0_1 (by simp [s62Scale]) hδa
              (by rw [hz1, zero_add]; omega)
          have hW0_11d : W₀ ∈ invariantTube11D3 :=
            s62CheckQ4Branch1D_sound hc0.1 hc1.1 hc2.1 hδa hda hda_le hc0.2 hc1.2 hc2.2
              ⟨hre0_lt, him0_lt, hre1_lt, him1_lt⟩ hbr
          let θ : ℝ := t + 2 / 1000
          have hθ_lo : 0 ≤ θ := by dsimp [θ]; linarith [ht.1]
          have hθ_hi : θ ≤ Real.pi / 2 := by
            dsimp [θ]; linarith [ht.2, Real.pi_gt_three]
          have hrot := s62_invariantTube11D3_mul_exp_neg_I_of_q4 hW0_11d
            ⟨hre0_lt, him0_lt⟩ ⟨hre1_lt, him1_lt⟩ ⟨hθ_lo, hθ_hi⟩
          have heq_W : (fun j => Complex.exp (-(θ : ℂ) * Complex.I) * W₀ j) =
              invExpMap3 (fun j => b2SlideLog t j + δZ j + u * b2V1 j + u ^ 2 * b2V2 j) := by
            ext j
            dsimp [W₀, invExpMap3, b2SlideLog, θ]
            rw [mul_neg, neg_mul, ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [heq_W] at hrot
          exact Or.inl (invariantExtendedTube3_subset_invariantPermutedTube3
            (invariantExtendedTube3_eq_invariantTube11D3.symm ▸ hrot))

private lemma s62B2CheckTree1D_sound {ch alo ahi : Int}
    (hch_nn : 0 ≤ ch) (hch_le : ch ≤ 3)
    (halo_ge : -80000 ≤ alo) (hahi_le : ahi ≤ 80000) (halo : alo ≤ ahi)
    {tr : S62Tree1D} (hchk : s62B2CheckTree1D ch alo ahi tr = true)
    {u : ℂ} (hchart : s62InCircleChart ch.toNat u)
    (ha_rng : if ch = 0 ∨ ch = 1 then
        (alo : ℝ) / 100000 ≤ u.re ∧ u.re ≤ (ahi : ℝ) / 100000
      else (alo : ℝ) / 100000 ≤ u.im ∧ u.im ≤ (ahi : ℝ) / 100000)
    {t : ℝ} (ht : t ∈ Set.Ioo (-2 / 1000 : ℝ) (13 / 20))
    {δZ : Fin 3 → ℂ} (hδZ : ∀ j : Fin 3, ‖δZ j‖ < 1 / 10000000) :
    invExpMap3 (fun j => b2SlideLog t j + δZ j + u * b2V1 j + u ^ 2 * b2V2 j) ∈
      globalInvExtDomain3 := by
  induction tr generalizing alo ahi with
  | leaf bc =>
    exact s62B2CheckLeaf1D_sound hch_nn hch_le halo halo_ge hahi_le hchk hchart ha_rng ht hδZ
  | splitA am l r ihl ihr =>
    dsimp [s62B2CheckTree1D] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨ham_lo, ham_hi⟩, hl⟩, hr⟩
    split_ifs at ha_rng with hc01
    · by_cases hum : u.re ≤ (am : ℝ) / 100000
      · exact ihl halo_ge (by omega) ham_lo hl
          (by simp only [hc01, ↓reduceIte]; exact ⟨ha_rng.1, hum⟩)
      · exact ihr (by omega) hahi_le ham_hi hr
          (by simp only [hc01, ↓reduceIte]; exact ⟨le_of_not_ge hum, ha_rng.2⟩)
    · by_cases hum : u.im ≤ (am : ℝ) / 100000
      · exact ihl halo_ge (by omega) ham_lo hl
          (by simp only [ite_eq_right hc01]; exact ⟨ha_rng.1, hum⟩)
      · exact ihr (by omega) hahi_le ham_hi hr
          (by simp only [ite_eq_right hc01]; exact ⟨le_of_not_ge hum, ha_rng.2⟩)

lemma b2HartogsDisc_sphere_mem_global {W : Fin 3 → ℂ} (hW : W ∈ b2PierceTube3)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    b2HartogsDisc W u ∈ globalInvExtDomain3 := by
  rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
  have hstrip := b2LogTube3_sub_strip ⟨t, ht, hdist⟩
  have hdisc : b2HartogsDisc (invExpMap3 Z) u =
      invExpMap3 (fun k => b2SlideLog t k + (Z k - b2SlideLog t k) +
        u * b2V1 k + u ^ 2 * b2V2 k) := by
    ext k
    dsimp [b2HartogsDisc]
    rw [invLogMap3_invExpMap3 hstrip]
    congr 1; ext j; ring
  rw [hdisc]
  have hδZ : ∀ j : Fin 3, ‖Z j - b2SlideLog t j‖ < 1 / 10000000 := by
    intro j; rw [← Complex.dist_eq]; exact hdist j
  by_cases ht_lg : 13 / 20 ≤ t
  · have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_sphere, dist_zero_right] at hu
      exact hu.le
    have hbo := b2_large_t_mem_bochner ⟨ht_lg, ht.2⟩ hdist hu_cb
    have heq : (fun k => b2SlideLog t k + (Z k - b2SlideLog t k) + u * b2V1 k +
        u ^ 2 * b2V2 k) = (fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k) := by
      ext k; ring
    rw [heq]; exact Or.inr hbo
  · have ht_sm : t ∈ Set.Ioo (-2 / 1000 : ℝ) (13 / 20) := ⟨ht.1, lt_of_not_ge ht_lg⟩
    rcases s62_sphere_mem_charts hu with hc0 | hc1 | hc2 | hc3
    · have ha : (-80000 : Int) / 100000 ≤ u.re ∧ u.re ≤ (80000 : Int) / 100000 := by
        have hc := hc0.2; dsimp at hc; norm_num; constructor <;> linarith [hc.1, hc.2.1]
      exact s62B2CheckTree1D_sound (by decide) (by decide) (by decide) (by decide) (by decide)
        s62B2Tree0_ok (by simpa using hc0) (by simpa using ha) ht_sm hδZ
    · have ha : (-80000 : Int) / 100000 ≤ u.re ∧ u.re ≤ (80000 : Int) / 100000 := by
        have hc := hc1.2; dsimp at hc; norm_num; constructor <;> linarith [hc.1, hc.2.1]
      exact s62B2CheckTree1D_sound (by decide) (by decide) (by decide) (by decide) (by decide)
        s62B2Tree1_ok (by simpa using hc1) (by simpa using ha) ht_sm hδZ
    · have ha : (-60000 : Int) / 100000 ≤ u.im ∧ u.im ≤ (60000 : Int) / 100000 := by
        have hc := hc2.2; dsimp at hc; norm_num; constructor <;> linarith [hc.1, hc.2.1]
      exact s62B2CheckTree1D_sound (by decide) (by decide) (by decide) (by decide) (by decide)
        s62B2Tree2_ok (by simpa using hc2) (by simpa using ha) ht_sm hδZ
    · have ha : (-60000 : Int) / 100000 ≤ u.im ∧ u.im ≤ (60000 : Int) / 100000 := by
        have hc := hc3.2; dsimp at hc; norm_num; constructor <;> linarith [hc.1, hc.2.1]
      exact s62B2CheckTree1D_sound (by decide) (by decide) (by decide) (by decide) (by decide)
        s62B2Tree3_ok (by simpa using hc3) (by simpa using ha) ht_sm hδZ

lemma b2_norm_b2PierceTube3 {W : Fin 3 → ℂ} (hW : W ∈ b2PierceTube3) :
    4 < ‖W 0‖ ∧ ‖W 0‖ < 6 ∧ 4 < ‖W 1‖ ∧ ‖W 1‖ < 6 ∧ 15 < ‖W 2‖ ∧ ‖W 2‖ < 17 := by
  rcases hW with ⟨Z, ⟨t, _, hdist⟩, rfl⟩
  have hre : ∀ k : Fin 3, |(Z k).re - (b2CenterLog0 k).re| < 1 / 10000000 := by
    intro k
    have hd := Complex.abs_re_le_norm (Z k - b2SlideLog t k)
    rw [Complex.sub_re, ← Complex.dist_eq] at hd
    have hs : (b2SlideLog t k).re = (b2CenterLog0 k).re := by simp [b2SlideLog]
    rw [hs] at hd
    exact hd.trans_lt (hdist k)
  rcases b2_witnessCutMinusGlobal3_apply with ⟨hw0, hw1, hw2⟩
  have hn34 : ‖(3 : ℂ) - 4 * Complex.I‖ = 5 := by
    have hsq : ‖(3 : ℂ) - 4 * Complex.I‖ ^ 2 = 5 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
    nlinarith [norm_nonneg ((3 : ℂ) - 4 * Complex.I)]
  have hn0 : ‖witnessCutMinusGlobal3 0‖ = 5 := by rw [hw0, hn34]
  have hn1 : ‖witnessCutMinusGlobal3 1‖ = 5 := by rw [hw1, hn34]
  have hn2 : ‖witnessCutMinusGlobal3 2‖ = 16 := by
    rw [hw2, norm_mul, hn34, show ‖(16 / 5 : ℂ)‖ = 16 / 5 by norm_num]
    norm_num
  have hnorm : ∀ k : Fin 3, ‖invExpMap3 Z k‖ =
      ‖witnessCutMinusGlobal3 k‖ * Real.exp ((Z k).re - (b2CenterLog0 k).re) := by
    intro k
    dsimp [invExpMap3]
    have hre_c : (b2CenterLog0 k).re = Real.log ‖witnessCutMinusGlobal3 k‖ := by
      rcases b2_centerLog0_re with ⟨h0, h1, h2⟩
      rcases s62_fin3_cases k with rfl | rfl | rfl
      · rw [h0, hn0]
      · rw [h1, hn1]
      · rw [h2, hn2]
    have hw_ne : ‖witnessCutMinusGlobal3 k‖ ≠ 0 := by
      rcases s62_fin3_cases k with rfl | rfl | rfl
      · linarith [hn0]
      · linarith [hn1]
      · linarith [hn2]
    rw [norm_neg, Complex.norm_exp, sub_eq_add_neg, Real.exp_add, Real.exp_neg, hre_c,
      Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hw_ne.symm)]
    field_simp
  have he_lo : (999 / 1000 : ℝ) < Real.exp (-(1 / 10000000 : ℝ)) := by
    have h1 := Real.add_one_lt_exp (by norm_num : (-(1 / 10000000 : ℝ)) ≠ 0)
    linarith
  have he_hi : Real.exp (1 / 10000000 : ℝ) < 1001 / 1000 := by
    have h1 := Real.exp_bound (x := (1 / 10000000 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    simp [Nat.factorial, Finset.sum_range_succ] at h1
    linarith [abs_le.mp h1]
  have hbnd : ∀ k : Fin 3, (999 / 1000 : ℝ) < Real.exp ((Z k).re - (b2CenterLog0 k).re) ∧
      Real.exp ((Z k).re - (b2CenterLog0 k).re) < 1001 / 1000 := fun k =>
    ⟨he_lo.trans (Real.exp_strictMono (abs_lt.mp (hre k)).1),
     (Real.exp_strictMono (abs_lt.mp (hre k)).2).trans he_hi⟩
  have b0 := hbnd 0; have b1 := hbnd 1; have b2 := hbnd 2
  rw [hnorm 0, hnorm 1, hnorm 2, hn0, hn1, hn2]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma s62_stage61Tube_some_gt_17 {W : Fin 3 → ℂ}
    (hW : W ∈ stage61Tube0 ∪ stage61Tube1 ∪ stage61Tube2) :
    ∃ k : Fin 3, 17 < ‖W k‖ := by
  rcases hW with (h0 | h1) | h2
  · exact ⟨2, (s62_norm_stage61PierceTube3 h0).2.2.2.2.1⟩
  · rcases h1 with ⟨W', hW', rfl⟩
    have heq : permInv3 (Equiv.swap 1 2) W' 0 = W' 2 := rfl
    exact ⟨0, by rw [heq]; exact (s62_norm_stage61PierceTube3 hW').2.2.2.2.1⟩
  · rcases h2 with ⟨W', hW', rfl⟩
    have heq : permInv3 (Equiv.swap 0 1) W' 1 = W' 2 := rfl
    exact ⟨1, by rw [heq]; exact (s62_norm_stage61PierceTube3 hW').2.2.2.2.1⟩

private lemma b2PierceTube3_inter_stage61_eq_global :
    b2PierceTube3 ∩ stage61InvExtDomain3 = b2PierceTube3 ∩ globalInvExtDomain3 := by
  ext W
  constructor
  · rintro ⟨hWb2, hWs61⟩
    refine ⟨hWb2, ?_⟩
    rcases hWs61 with ((hgl | h0) | h1) | h2
    · exact hgl
    · exfalso
      obtain ⟨k, hk⟩ := s62_stage61Tube_some_gt_17 (Or.inl (Or.inl h0))
      have hn := b2_norm_b2PierceTube3 hWb2
      rcases s62_fin3_cases k with rfl | rfl | rfl <;>
        linarith [hn.2.1, hn.2.2.2.1, hn.2.2.2.2.2]
    · exfalso
      obtain ⟨k, hk⟩ := s62_stage61Tube_some_gt_17 (Or.inl (Or.inr h1))
      have hn := b2_norm_b2PierceTube3 hWb2
      rcases s62_fin3_cases k with rfl | rfl | rfl <;>
        linarith [hn.2.1, hn.2.2.2.1, hn.2.2.2.2.2]
    · exfalso
      obtain ⟨k, hk⟩ := s62_stage61Tube_some_gt_17 (Or.inr h2)
      have hn := b2_norm_b2PierceTube3 hWb2
      rcases s62_fin3_cases k with rfl | rfl | rfl <;>
        linarith [hn.2.1, hn.2.2.2.1, hn.2.2.2.2.2]
  · rintro ⟨hWb2, hWgl⟩
    exact ⟨hWb2, globalInvExtDomain3_ssubset_stage61InvExtDomain3.1 hWgl⟩

lemma b2BaseB0_sub_inter :
    b2BaseB0 ⊆ b2PierceTube3 ∩ stage61InvExtDomain3 := by
  rintro W ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
  refine ⟨⟨Z, ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hdist⟩, rfl⟩, ?_⟩
  have hboch : invExpMap3 Z ∈ bochnerInvDomain3 :=
    b2_large_t_mem_bochner ⟨by linarith [ht.1], by linarith [ht.2]⟩ hdist (u := 0) (by norm_num)
    |> fun h => by
      have heq : (fun k => b2SlideLog t k + (Z k - b2SlideLog t k) + 0 * b2V1 k +
          0 ^ 2 * b2V2 k) = Z := by ext k; ring
      simpa [heq] using h
  exact globalInvExtDomain3_ssubset_stage61InvExtDomain3.1 (Or.inr hboch)

lemma b2PierceTube3_inter_stage61_preconnected :
    IsPreconnected (b2PierceTube3 ∩ stage61InvExtDomain3) := by
  rw [b2PierceTube3_inter_stage61_eq_global]
  have hB0_conn : IsPreconnected b2BaseB0 := by
    have heq : b2LogBaseB0 = { Z : Fin 3 → ℂ | ∃ t ∈ Set.Ioo (11 / 10 : ℝ) (6 / 5),
        ∀ k : Fin 3, dist (Z k) (b2CenterLog0 k + t • b2SlideDir k) < 1 / 10000000 } := by
      ext Z; simp only [b2LogBaseB0, Set.mem_ofPred_eq, b2SlideLog_eq_smul]
    have hconv : Convex ℝ b2LogBaseB0 := by rw [heq]; exact s62_convex_logTubular
    exact hconv.isPreconnected.image invExpMap3 continuous_invExpMap3.continuousOn
  obtain ⟨W_star, hW_star⟩ := b2BaseB0_ne
  have hB0_sub_gl : b2BaseB0 ⊆ b2PierceTube3 ∩ globalInvExtDomain3 := by
    rw [← b2PierceTube3_inter_stage61_eq_global]; exact b2BaseB0_sub_inter
  have hB0_in_cc :
      b2BaseB0 ⊆ connectedComponentIn (b2PierceTube3 ∩ globalInvExtDomain3) W_star :=
    hB0_conn.subset_connectedComponentIn hW_star hB0_sub_gl
  have h_connect_B0 : ∀ W ∈ b2PierceTube3 ∩ globalInvExtDomain3,
      ∃ W_t ∈ b2BaseB0,
        W_t ∈ connectedComponentIn (b2PierceTube3 ∩ globalInvExtDomain3) W := by
    intro W ⟨⟨Z, ⟨t, ht, hdist⟩, hZ_eq⟩, hW_gl⟩
    subst hZ_eq
    by_cases ht_b0 : 11 / 10 < t ∧ t < 6 / 5
    · exact ⟨invExpMap3 Z, ⟨Z, ⟨t, ht_b0, hdist⟩, rfl⟩,
        mem_connectedComponentIn ⟨⟨Z, ⟨t, ht, hdist⟩, rfl⟩, hW_gl⟩⟩
    let t_tgt : ℝ := 23 / 20
    let γ : ℝ → Fin 3 → ℂ := fun s =>
      invExpMap3 (fun k => Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k)
    have hγ_cont : Continuous γ := by
      refine continuous_invExpMap3.comp (continuous_pi fun k => ?_)
      exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    have ht_s_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        t + s * (t_tgt - t) ∈ Set.Ioo (-2 / 1000 : ℝ) (5 / 4) := by
      intro s hs
      have hconv : t + s * (t_tgt - t) = (1 - s) * t + s * t_tgt := by ring
      rw [hconv]
      have h1s : 0 ≤ 1 - s := by linarith [hs.2]
      by_cases hs0 : s = 0
      · subst hs0; simp [ht.1, ht.2]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
        have ht_ge : (-2 / 1000 : ℝ) * (1 - s) ≤ t * (1 - s) :=
          mul_le_mul_of_nonneg_right ht.1.le h1s
        have ht_le : t * (1 - s) ≤ (5 / 4 : ℝ) * (1 - s) :=
          mul_le_mul_of_nonneg_right ht.2.le h1s
        have hlo : -2 / 1000 < (1 - s) * t + s * t_tgt := by
          dsimp only [t_tgt]; nlinarith [ht_ge, hs_pos]
        have hhi : (1 - s) * t + s * t_tgt < 5 / 4 := by
          dsimp only [t_tgt]; nlinarith [ht_le, hs_pos]
        exact ⟨hlo, hhi⟩
    have hγ_b2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ b2PierceTube3 := by
      intro s hs
      refine ⟨fun k => Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k,
        ⟨t + s * (t_tgt - t), ht_s_mem s hs, fun k => ?_⟩, rfl⟩
      have heq : Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k -
          b2SlideLog (t + s * (t_tgt - t)) k = Z k - b2SlideLog t k := by
        simp only [b2SlideLog, b2SlideDir, Complex.real_smul]; push_cast; ring
      rw [Complex.dist_eq, heq, ← Complex.dist_eq]
      exact hdist k
    have hc := s62_cutArg_three_sub_four_I
    have hpi := s62_pi_gt_frac
    have hγ_gl : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ globalInvExtDomain3 := by
      intro s hs
      have him_shift : ∀ k : Fin 3, (Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k).im =
          (Z k).im - s * (t_tgt - t) := by
        intro k; simp [b2SlideDir, Complex.real_smul]; ring
      have hd_ts : ∀ k : Fin 3, |(Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k).im -
          (cutArg (3 - 4 * Complex.I) - (t + s * (t_tgt - t)))| < 1 / 10000000 := by
        intro k
        have h1 := Complex.abs_im_le_norm (Z k - b2SlideLog t k)
        rw [Complex.sub_im, ← Complex.dist_eq] at h1
        have hs0 : (b2SlideLog t k).im = cutArg (3 - 4 * Complex.I) - t := by
          simp [b2SlideLog, b2_centerLog0_im k]
        rw [him_shift k]
        have heq : (Z k).im - s * (t_tgt - t) -
            (cutArg (3 - 4 * Complex.I) - (t + s * (t_tgt - t))) =
            (Z k).im - (cutArg (3 - 4 * Complex.I) - t) := by ring
        rw [heq, ← hs0]
        exact h1.trans_lt (hdist k)
      have h_im_bounds : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3,
          0 < (Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k).im ∧
            (Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k).im < Real.pi := by
        intro s' hs' k
        have hm := ht_s_mem s' hs'
        have h1 := Complex.abs_im_le_norm (Z k - b2SlideLog t k)
        rw [Complex.sub_im, ← Complex.dist_eq] at h1
        have hs0 : (b2SlideLog t k).im = cutArg (3 - 4 * Complex.I) - t := by
          simp [b2SlideLog, b2_centerLog0_im k]
        have him' : (Z k + ((s' * (t_tgt - t)) : ℝ) • b2SlideDir k).im =
            (Z k).im - s' * (t_tgt - t) := by
          simp [b2SlideDir, Complex.real_smul]; ring
        have hd' : |(Z k + ((s' * (t_tgt - t)) : ℝ) • b2SlideDir k).im -
            (cutArg (3 - 4 * Complex.I) - (t + s' * (t_tgt - t)))| < 1 / 10000000 := by
          rw [him']
          have heq : (Z k).im - s' * (t_tgt - t) -
              (cutArg (3 - 4 * Complex.I) - (t + s' * (t_tgt - t))) =
              (Z k).im - (b2SlideLog t k).im := by rw [hs0]; ring
          rw [heq]; exact h1.trans_lt (hdist k)
        exact ⟨by linarith [abs_lt.mp hd', hc.1, hm.2],
          by linarith [abs_lt.mp hd', hc.2, hm.1, hpi]⟩
      have h_in_strip : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (fun k => Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k) ∈ TubeDomain logStripBase3 := by
        intro s' hs' k
        have hb := h_im_bounds s' hs' k
        change |(Z k + ((s' * (t_tgt - t)) : ℝ) • b2SlideDir k).im| < Real.pi
        exact abs_lt.mpr ⟨by linarith [hb.1, hpi], hb.2⟩
      by_cases ht_ge : 3 / 20 ≤ t
      · refine Or.inr ⟨invExpMap3_mem_invariantCutDomain3 (h_in_strip s hs), ?_⟩
        have hts_lo : 3 / 20 ≤ t + s * (t_tgt - t) := by
          nlinarith [ht_ge, hs.1, hs.2, show (3 / 20 : ℝ) ≤ t_tgt by norm_num [t_tgt]]
        have him_k : ∀ k : Fin 3, (Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k).im ∈
            Set.Ioo (0 : ℝ) (2068 / 1000) := fun k =>
          ⟨(h_im_bounds s hs k).1, by linarith [abs_lt.mp (hd_ts k), hc.2, hts_lo]⟩
        have hca : ∀ k : Fin 3,
            cutArg (γ s k) = (Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k).im := fun k =>
          cutArg_invExpMap3 (h_in_strip s hs) k
        refine ⟨fun k => ?_, fun i j => ?_, ?_⟩
        · change |cutArg (γ s k)| < Real.pi
          rw [hca k, abs_lt]
          exact ⟨by linarith [(h_im_bounds s hs k).1, hpi], (h_im_bounds s hs k).2⟩
        · change |cutArg (γ s i) - cutArg (γ s j)| < Real.pi
          rw [hca i, hca j, abs_lt]
          exact ⟨by linarith [(h_im_bounds s hs i).1, (h_im_bounds s hs j).2],
            by linarith [(h_im_bounds s hs i).2, (h_im_bounds s hs j).1]⟩
        · change |cutArg (γ s 0) + cutArg (γ s 1) + cutArg (γ s 2)| < 2 * Real.pi
          rw [hca 0, hca 1, hca 2, abs_lt]
          exact ⟨by linarith [(h_im_bounds s hs 0).1, (h_im_bounds s hs 1).1,
              (h_im_bounds s hs 2).1, hpi],
            by linarith [(him_k 0).2, (him_k 1).2, (him_k 2).2, hpi]⟩
      · have ht_lt : t < 3 / 20 := lt_of_not_ge ht_ge
        have hdiff_nn : 0 ≤ s * (t_tgt - t) :=
          mul_nonneg hs.1 (by dsimp [t_tgt]; linarith)
        rcases hW_gl with hperm | hboch
        · refine Or.inl ?_
          have hZ_strip := b2LogTube3_sub_strip ⟨t, ht, hdist⟩
          have hq4_Z : ∀ k : Fin 3, 0 < (invExpMap3 Z k).re ∧ (invExpMap3 Z k).im < 0 := by
            intro k
            have hd0 := Complex.abs_im_le_norm (Z k - b2SlideLog t k)
            rw [Complex.sub_im, ← Complex.dist_eq] at hd0
            have hs0 : (b2SlideLog t k).im = cutArg (3 - 4 * Complex.I) - t := by
              simp [b2SlideLog, b2_centerLog0_im k]
            have him_lo : Real.pi / 2 < (Z k).im := by
              linarith [abs_lt.mp (hd0.trans_lt (hdist k)), hs0, hc.1, ht_lt, Real.pi_lt_four]
            have him_hi : (Z k).im < Real.pi := (abs_lt.mp (hZ_strip k)).2
            have hre_neg : (Complex.exp (Z k)).re < 0 := by
              rw [Complex.exp_re]
              exact mul_neg_of_pos_of_neg (Real.exp_pos _)
                (Real.cos_neg_of_pi_div_two_lt_of_lt him_lo (by linarith))
            have him_pos : 0 < (Complex.exp (Z k)).im := by
              rw [Complex.exp_im]
              exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) him_hi)
            dsimp [invExpMap3]
            exact ⟨by linarith, by linarith⟩
          rw [invariantPermutedTube3_eq_union_perm, Set.mem_iUnion] at hperm
          rcases hperm with ⟨π, hπ⟩
          rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3] at hπ
          let W' : Fin 3 → ℂ := permInv3 π (invExpMap3 Z)
          have hW'11 : W' ∈ invariantTube11D3 := hπ
          have hπ_q4 : ∀ k : Fin 3, 0 < (W' k).re ∧ (W' k).im < 0 := fun k =>
            hq4_Z (π (k + 2) + 1)
          have hθ_hi : s * (t_tgt - t) ≤ Real.pi / 2 := by
            have : s * (t_tgt - t) ≤ t_tgt + 2 / 1000 := by
              nlinarith [ht.1, hs.1, hs.2, show (0 : ℝ) ≤ t_tgt - t by dsimp [t_tgt]; linarith]
            linarith [this, Real.pi_gt_three, show t_tgt = 23 / 20 from rfl]
          have hrot : (fun j => Complex.exp (-((s * (t_tgt - t) : ℝ) : ℂ) * Complex.I) * W' j) ∈
              invariantPermutedTube3 :=
            invariantExtendedTube3_subset_invariantPermutedTube3
              (invariantExtendedTube3_eq_invariantTube11D3.symm ▸
                s62_invariantTube11D3_mul_exp_neg_I_of_q4 hW'11
                  ⟨(hπ_q4 0).1, (hπ_q4 0).2⟩ ⟨(hπ_q4 1).1, (hπ_q4 1).2⟩ ⟨hdiff_nn, hθ_hi⟩)
          have hrot_inv : permInv3 π⁻¹
              (fun j => Complex.exp (-((s * (t_tgt - t) : ℝ) : ℂ) * Complex.I) * W' j) ∈
              invariantPermutedTube3 :=
            invariantPermutedTube3_perm_invariant π⁻¹ hrot
          have h_id : permInv3 π⁻¹
              (fun j => Complex.exp (-((s * (t_tgt - t) : ℝ) : ℂ) * Complex.I) * W' j) = γ s := by
            ext k
            have heq : W' ((Equiv.symm π) (k + 2) + 1) = invExpMap3 Z k := by
              dsimp [W', permInv3]
              rw [s62_fin3_add_one_add_two]
              simp [s62_fin3_add_two_add_one]
            dsimp [permInv3, γ, invExpMap3, b2SlideDir]
            rw [heq]
            dsimp [invExpMap3]
            calc Complex.exp (-((s * (t_tgt - t) : ℝ) : ℂ) * Complex.I) * -Complex.exp (Z k)
                = -(Complex.exp (-((s * (t_tgt - t) : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (Z k)) := by ring
              _ = -Complex.exp (Z k + ↑(s * (t_tgt - t)) * -Complex.I) := by
                  rw [← Complex.exp_add]; congr 2; push_cast; ring
          rwa [← h_id]
        · refine Or.inr ⟨invExpMap3_mem_invariantCutDomain3 (h_in_strip s hs), ?_⟩
          have hboch_im : (fun k => (Z k).im) ∈ bochnerLogBase3 := by
            have h1 := hboch.2
            have hstrip := b2LogTube3_sub_strip ⟨t, ht, hdist⟩
            simpa [cutArg_invExpMap3 hstrip] using h1
          have hca : ∀ k : Fin 3,
              cutArg (γ s k) = (Z k + ((s * (t_tgt - t)) : ℝ) • b2SlideDir k).im := fun k =>
            cutArg_invExpMap3 (h_in_strip s hs) k
          refine ⟨fun k => ?_, fun i j => ?_, ?_⟩
          · change |cutArg (γ s k)| < Real.pi
            rw [hca k, abs_lt]
            exact ⟨by linarith [(h_im_bounds s hs k).1, hpi], (h_im_bounds s hs k).2⟩
          · change |cutArg (γ s i) - cutArg (γ s j)| < Real.pi
            rw [hca i, hca j, him_shift i, him_shift j]
            have heq : (Z i).im - s * (t_tgt - t) - ((Z j).im - s * (t_tgt - t)) =
                (Z i).im - (Z j).im := by ring
            rw [heq]; exact hboch_im.2.1 i j
          · change |cutArg (γ s 0) + cutArg (γ s 1) + cutArg (γ s 2)| < 2 * Real.pi
            rw [hca 0, hca 1, hca 2, him_shift 0, him_shift 1, him_shift 2, abs_lt]
            have hsum_hi := (abs_lt.mp hboch_im.2.2).2
            have hb0 := (him_shift 0) ▸ (h_im_bounds s hs 0).1
            have hb1 := (him_shift 1) ▸ (h_im_bounds s hs 1).1
            have hb2 := (him_shift 2) ▸ (h_im_bounds s hs 2).1
            exact ⟨by linarith [hb0, hb1, hb2, hpi], by linarith [hsum_hi, hdiff_nn]⟩
    have hγ_sub : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (b2PierceTube3 ∩ globalInvExtDomain3) :=
      fun s hs => ⟨hγ_b2 s hs, hγ_gl s hs⟩
    have hconn_im : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).isPreconnected.image γ hγ_cont.continuousOn
    have h0_mem : invExpMap3 Z ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by
      ext k; simp [γ]⟩
    have h1_mem_B0 : γ 1 ∈ b2BaseB0 := by
      refine ⟨fun k => Z k + ((1 * (t_tgt - t)) : ℝ) • b2SlideDir k,
        ⟨t_tgt, ⟨by norm_num [t_tgt], by norm_num [t_tgt]⟩, fun k => ?_⟩, rfl⟩
      have heq : Z k + ((1 * (t_tgt - t)) : ℝ) • b2SlideDir k - b2SlideLog t_tgt k =
          Z k - b2SlideLog t k := by
        simp only [b2SlideLog, b2SlideDir, Complex.real_smul]; push_cast; ring
      rw [Complex.dist_eq, heq, ← Complex.dist_eq]; exact hdist k
    have h1_mem_im : γ 1 ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hsub_cc : γ '' Set.Icc (0 : ℝ) 1 ⊆
        connectedComponentIn (b2PierceTube3 ∩ globalInvExtDomain3) (invExpMap3 Z) :=
      hconn_im.subset_connectedComponentIn h0_mem (by
        rintro _ ⟨s, hs, rfl⟩; exact hγ_sub hs)
    exact ⟨γ 1, h1_mem_B0, hsub_cc h1_mem_im⟩
  have hS_sub : b2PierceTube3 ∩ globalInvExtDomain3 ⊆
      connectedComponentIn (b2PierceTube3 ∩ globalInvExtDomain3) W_star := by
    intro W hW
    obtain ⟨Wt, hWt_B0, hWt_cc⟩ := h_connect_B0 W hW
    have h1 := (connectedComponentIn_eq hWt_cc).trans
      (connectedComponentIn_eq (hB0_in_cc hWt_B0)).symm
    rw [← h1]
    exact mem_connectedComponentIn hW
  have h_eq : b2PierceTube3 ∩ globalInvExtDomain3 =
      connectedComponentIn (b2PierceTube3 ∩ globalInvExtDomain3) W_star :=
    Set.Subset.antisymm hS_sub (connectedComponentIn_subset _ _)
  rw [h_eq]
  exact isPreconnected_connectedComponentIn

private lemma b2PierceTube3_swap02_eq :
    permInv3 (Equiv.swap 0 2) '' b2PierceTube3 = b2PierceTube3 := by
  have hslide_swap : ∀ t : ℝ, ∀ k : Fin 3,
      b2SlideLog t (Equiv.swap 0 2 (k + 2) + 1) = b2SlideLog t k := by
    intro t k
    dsimp [b2SlideLog, b2CenterLog0, invLogMap3]
    rcases b2_witnessCutMinusGlobal3_apply with ⟨h0, h1, _⟩
    rcases s62_fin3_cases k with rfl | rfl | rfl
    · have hi : Equiv.swap (0 : Fin 3) 2 (0 + 2) + 1 = 1 := by decide
      rw [hi]; simp [h0, h1]
    · have hi : Equiv.swap (0 : Fin 3) 2 (1 + 2) + 1 = 0 := by decide
      rw [hi]; simp [h0, h1]
    · have hi : Equiv.swap (0 : Fin 3) 2 (2 + 2) + 1 = 2 := by decide
      rw [hi]
  have h_inv : ∀ W ∈ b2PierceTube3, permInv3 (Equiv.swap 0 2) W ∈ b2PierceTube3 := by
    rintro _ ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
    refine ⟨fun k => Z (Equiv.swap 0 2 (k + 2) + 1), ⟨t, ht, fun k => ?_⟩, ?_⟩
    · rw [← hslide_swap t k]; exact hdist _
    · ext k; simp [permInv3, invExpMap3]
  ext W
  constructor
  · rintro ⟨W', hW', rfl⟩; exact h_inv W' hW'
  · intro hW
    refine ⟨permInv3 (Equiv.swap 0 2) W, h_inv W hW, ?_⟩
    ext k
    have hs : ∀ i : Fin 3, Equiv.swap (0 : Fin 3) 2 (Equiv.swap (0 : Fin 3) 2 (i + 2) + 1 + 2) +
        1 = i := fun i => by fin_cases i <;> decide
    simp [permInv3, hs k]

private def b2Tube0 : Set (Fin 3 → ℂ) := b2PierceTube3
private def b2Tube1 : Set (Fin 3 → ℂ) := permInv3 (Equiv.swap 0 1) '' b2PierceTube3
private def b2Tube2 : Set (Fin 3 → ℂ) := permInv3 (Equiv.swap 1 2) '' b2PierceTube3

def stage62MidInvExtDomain3 : Set (Fin 3 → ℂ) :=
  stage61InvExtDomain3 ∪ b2Tube0 ∪ b2Tube1 ∪ b2Tube2

private lemma b2Tube1_open : IsOpen b2Tube1 :=
  s62_isOpen_permInv3_image (Equiv.swap 0 1) b2PierceTube3_open

private lemma b2Tube2_open : IsOpen b2Tube2 :=
  s62_isOpen_permInv3_image (Equiv.swap 1 2) b2PierceTube3_open

private lemma b2Tube_norms_and_disjoint :
    Disjoint b2Tube0 b2Tube1 ∧ Disjoint (b2Tube0 ∪ b2Tube1) b2Tube2 := by
  have h01 : Disjoint b2Tube0 b2Tube1 := by
    rw [Set.disjoint_left]
    rintro W h0 ⟨W', hW', rfl⟩
    have hn0 := b2_norm_b2PierceTube3 h0
    have hn1 := b2_norm_b2PierceTube3 hW'
    have heq : ‖permInv3 (Equiv.swap 0 1) W' 2‖ = ‖W' 1‖ := rfl
    rw [heq] at hn0
    linarith [hn0.2.2.2.2.1, hn1.2.2.2.1]
  have h012 : Disjoint (b2Tube0 ∪ b2Tube1) b2Tube2 := by
    rw [Set.disjoint_left]
    rintro W (h0 | h1) ⟨W', hW', rfl⟩
    · have hn0 := b2_norm_b2PierceTube3 h0
      have hn2 := b2_norm_b2PierceTube3 hW'
      have heq : ‖permInv3 (Equiv.swap 1 2) W' 2‖ = ‖W' 0‖ := rfl
      rw [heq] at hn0
      linarith [hn0.2.2.2.2.1, hn2.2.1]
    · rcases h1 with ⟨W₁, hW₁, hW1eq⟩
      have hn1 := b2_norm_b2PierceTube3 hW₁
      have hn2 := b2_norm_b2PierceTube3 hW'
      have heq : ‖permInv3 (Equiv.swap 0 1) W₁ 0‖ = ‖permInv3 (Equiv.swap 1 2) W' 0‖ := by
        rw [hW1eq]
      have hl : ‖permInv3 (Equiv.swap 0 1) W₁ 0‖ = ‖W₁ 0‖ := rfl
      have hr : ‖permInv3 (Equiv.swap 1 2) W' 0‖ = ‖W' 2‖ := rfl
      rw [hl, hr] at heq
      linarith [hn1.2.1, hn2.2.2.2.2.1, heq]
  exact ⟨h01, h012⟩

private lemma s62_holomorphicExtensionC_union_of_disjoint {m : ℕ}
    {D T1 T2 : Set (Fin m → ℂ)} (hD_open : IsOpen D) (hT1_open : IsOpen T1)
    (hT2_open : IsOpen T2) (hconn : IsConnected (D ∪ T1 ∪ T2))
    (hdisj : Disjoint T1 T2)
    (h1 : IsHolomorphicExtensionDomainC D (D ∪ T1))
    (h2 : IsHolomorphicExtensionDomainC D (D ∪ T2)) :
    IsHolomorphicExtensionDomainC D (D ∪ T1 ∪ T2) := by
  refine ⟨(hD_open.union hT1_open).union hT2_open, hconn,
    Set.subset_union_left.trans Set.subset_union_left, fun f hf => ?_⟩
  obtain ⟨F1, hF1_diff, hF1_eq⟩ := h1.2.2.2 f hf
  obtain ⟨F2, hF2_diff, hF2_eq⟩ := h2.2.2.2 f hf
  classical
  let F : (Fin m → ℂ) → ℂ := fun z => if z ∈ D ∪ T1 then F1 z else F2 z
  have hF_eq_D : Set.EqOn F f D := fun z hz => by
    change (if z ∈ D ∪ T1 then F1 z else F2 z) = f z
    exact (ite_eq_left (Set.mem_union_left T1 hz)).trans (hF1_eq hz)
  have hF_eq_1 : Set.EqOn F F1 (D ∪ T1) := fun z hz => ite_eq_left hz
  have hF_eq_2 : Set.EqOn F F2 (D ∪ T2) := fun z hz => by
    change (if z ∈ D ∪ T1 then F1 z else F2 z) = F2 z
    by_cases hzD : z ∈ D
    · exact (ite_eq_left (Set.mem_union_left T1 hzD)).trans ((hF1_eq hzD).trans (hF2_eq hzD).symm)
    · have hzT2 : z ∈ T2 := hz.resolve_left hzD
      have hzT1 : z ∉ T1 := fun h => Set.disjoint_left.mp hdisj h hzT2
      have hnot : z ∉ D ∪ T1 := fun h => h.elim hzD hzT1
      rw [ite_eq_right hnot]
  refine ⟨F, fun z hz => ?_, hF_eq_D⟩
  rcases hz with (hzD | hzT1) | hzT2
  · have hmem : z ∈ D ∪ T1 := Or.inl hzD
    exact (((hF1_diff z hmem).differentiableAt ((hD_open.union hT1_open).mem_nhds
      hmem)).congr_of_eventuallyEq (Filter.eventually_of_mem ((hD_open.union hT1_open).mem_nhds
      hmem) fun w hw => hF_eq_1 hw)).differentiableWithinAt
  · have hmem : z ∈ D ∪ T1 := Or.inr hzT1
    exact (((hF1_diff z hmem).differentiableAt ((hD_open.union hT1_open).mem_nhds
      hmem)).congr_of_eventuallyEq (Filter.eventually_of_mem ((hD_open.union hT1_open).mem_nhds
      hmem) fun w hw => hF_eq_1 hw)).differentiableWithinAt
  · have hmem : z ∈ D ∪ T2 := Or.inr hzT2
    exact (((hF2_diff z hmem).differentiableAt ((hD_open.union hT2_open).mem_nhds
      hmem)).congr_of_eventuallyEq (Filter.eventually_of_mem ((hD_open.union hT2_open).mem_nhds
      hmem) fun w hw => hF_eq_2 hw)).differentiableWithinAt

private lemma isHolomorphicExtensionDomainC_stage61_b2Tube0 :
    IsHolomorphicExtensionDomainC stage61InvExtDomain3 (stage61InvExtDomain3 ∪ b2Tube0) := by
  exact isHolomorphicExtensionDomainC_union_of_hartogsDiscOn
    isOpen_stage61InvExtDomain3 isConnected_stage61InvExtDomain3
    b2PierceTube3_open b2PierceTube3_connected
    b2PierceTube3_inter_stage61_preconnected
    b2BaseB0_open b2BaseB0_ne b2BaseB0_sub_inter
    b2DomUW_open_and_sub_cut.1 Metric.isOpen_ball
    b2PierceTube3_sub_domU
    (fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; linarith)
    b2HartogsDisc_contDiffOn
    (fun W hW => b2HartogsDisc_zero (b2PierceTube3_sub_domU (b2BaseB0_sub_inter hW).1))
    (fun W hW u hu => globalInvExtDomain3_ssubset_stage61InvExtDomain3.1
      (b2HartogsDisc_sphere_mem_global hW hu))
    (fun W hW u hu => globalInvExtDomain3_ssubset_stage61InvExtDomain3.1
      (b2HartogsDisc_base_mem_global hW hu))

lemma isConnected_stage62MidInvExtDomain3 : IsConnected stage62MidInvExtDomain3 := by
  obtain ⟨w_s61, hw_s61⟩ := isConnected_stage61InvExtDomain3.nonempty
  obtain ⟨w0, hw0⟩ := b2BaseB0_ne
  have hw0_inter : w0 ∈ stage61InvExtDomain3 ∩ b2Tube0 :=
    ⟨(b2BaseB0_sub_inter hw0).2, (b2BaseB0_sub_inter hw0).1⟩
  have h0_conn : IsConnected (stage61InvExtDomain3 ∪ b2Tube0) :=
    ⟨⟨w_s61, Or.inl hw_s61⟩, isConnected_stage61InvExtDomain3.isPreconnected.union'
      ⟨w0, hw0_inter⟩ b2PierceTube3_connected.isPreconnected⟩
  let w1 := permInv3 (Equiv.swap 0 1) w0
  have hw1_in_s61 : w1 ∈ stage61InvExtDomain3 :=
    stage61InvExtDomain3_perm_invariant (Equiv.swap 0 1) (b2BaseB0_sub_inter hw0).2
  have hw1_in_t1 : w1 ∈ b2Tube1 := ⟨w0, (b2BaseB0_sub_inter hw0).1, rfl⟩
  have h1_conn : IsConnected b2Tube1 :=
    b2PierceTube3_connected.image (permInv3 (Equiv.swap 0 1))
      (s62_permInv3_homeomorph (Equiv.swap 0 1)).continuous.continuousOn
  have h01_conn : IsConnected (stage61InvExtDomain3 ∪ b2Tube0 ∪ b2Tube1) :=
    ⟨⟨w_s61, Or.inl (Or.inl hw_s61)⟩, h0_conn.isPreconnected.union'
      ⟨w1, Or.inl hw1_in_s61, hw1_in_t1⟩ h1_conn.isPreconnected⟩
  let w2 := permInv3 (Equiv.swap 1 2) w0
  have hw2_in_s61 : w2 ∈ stage61InvExtDomain3 :=
    stage61InvExtDomain3_perm_invariant (Equiv.swap 1 2) (b2BaseB0_sub_inter hw0).2
  have hw2_in_t2 : w2 ∈ b2Tube2 := ⟨w0, (b2BaseB0_sub_inter hw0).1, rfl⟩
  have h2_conn : IsConnected b2Tube2 :=
    b2PierceTube3_connected.image (permInv3 (Equiv.swap 1 2))
      (s62_permInv3_homeomorph (Equiv.swap 1 2)).continuous.continuousOn
  exact ⟨⟨w_s61, Or.inl (Or.inl (Or.inl hw_s61))⟩, h01_conn.isPreconnected.union'
    ⟨w2, Or.inl (Or.inl hw2_in_s61), hw2_in_t2⟩ h2_conn.isPreconnected⟩

lemma isOpen_stage62MidInvExtDomain3 : IsOpen stage62MidInvExtDomain3 :=
  ((isOpen_stage61InvExtDomain3.union b2PierceTube3_open).union b2Tube1_open).union b2Tube2_open

lemma stage62MidInvExtDomain3_subset_invariantCutDomain3 :
    stage62MidInvExtDomain3 ⊆ invariantCutDomain3 := by
  rintro W (((hs | h0) | ⟨W1, hW1, rfl⟩) | ⟨W2, hW2, rfl⟩)
  · exact stage61InvExtDomain3_subset_invariantCutDomain3 hs
  · exact b2PierceTube3_sub_cut h0
  · exact permInv3_mem_invariantCutDomain3 (Equiv.swap 0 1) (b2PierceTube3_sub_cut hW1)
  · exact permInv3_mem_invariantCutDomain3 (Equiv.swap 1 2) (b2PierceTube3_sub_cut hW2)

lemma stage62MidInvExtDomain3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ stage62MidInvExtDomain3) : permInv3 π W ∈ stage62MidInvExtDomain3 := by
  have h_fin : ∀ ρ : Equiv.Perm (Fin 3), ρ = 1 ∨ ρ = Equiv.swap 0 2 ∨ ρ = Equiv.swap 0 1 ∨
      ρ = Equiv.swap 0 2 * Equiv.swap 0 1 ∨ ρ = Equiv.swap 1 2 ∨
      ρ = Equiv.swap 0 2 * Equiv.swap 1 2 := by decide
  have h_comp : ∀ ρ₁ ρ₂ : Equiv.Perm (Fin 3), ∀ Z : Fin 3 → ℂ,
      permInv3 ρ₁ (permInv3 ρ₂ Z) = permInv3 (ρ₂ * ρ₁) Z := fun ρ₁ ρ₂ Z => by
    ext k; simp [permInv3, Equiv.Perm.mul_apply, s62_fin3_add_one_add_two]
  have h_in_b2 : ∀ ρ : Equiv.Perm (Fin 3), ∀ Z ∈ b2PierceTube3,
      permInv3 ρ Z ∈ b2Tube0 ∪ b2Tube1 ∪ b2Tube2 := by
    intro ρ Z hZ
    rcases h_fin ρ with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inl (Or.inl ?_)
      dsimp [b2Tube0]
      convert hZ using 1; ext k; dsimp [permInv3]; simp [s62_fin3_add_two_add_one]
    · refine Or.inl (Or.inl ?_)
      dsimp [b2Tube0]; rw [← b2PierceTube3_swap02_eq]; exact ⟨Z, hZ, rfl⟩
    · exact Or.inl (Or.inr ⟨Z, hZ, rfl⟩)
    · refine Or.inl (Or.inr ?_)
      have hs02 : permInv3 (Equiv.swap 0 2) Z ∈ b2PierceTube3 := by
        rw [← b2PierceTube3_swap02_eq]; exact ⟨Z, hZ, rfl⟩
      rw [← h_comp]; exact ⟨permInv3 (Equiv.swap 0 2) Z, hs02, rfl⟩
    · exact Or.inr ⟨Z, hZ, rfl⟩
    · refine Or.inr ?_
      have hs02 : permInv3 (Equiv.swap 0 2) Z ∈ b2PierceTube3 := by
        rw [← b2PierceTube3_swap02_eq]; exact ⟨Z, hZ, rfl⟩
      rw [← h_comp]; exact ⟨permInv3 (Equiv.swap 0 2) Z, hs02, rfl⟩
  rcases hW with ((hs | h0) | ⟨W1, hW1, rfl⟩) | ⟨W2, hW2, rfl⟩
  · exact Or.inl (Or.inl (Or.inl (stage61InvExtDomain3_perm_invariant π hs)))
  · have hmem := h_in_b2 π W h0
    rcases hmem with (a | b) | c
    · exact Or.inl (Or.inl (Or.inr a))
    · exact Or.inl (Or.inr b)
    · exact Or.inr c
  · rw [h_comp]
    have hmem := h_in_b2 (Equiv.swap 0 1 * π) W1 hW1
    rcases hmem with (a | b) | c
    · exact Or.inl (Or.inl (Or.inr a))
    · exact Or.inl (Or.inr b)
    · exact Or.inr c
  · rw [h_comp]
    have hmem := h_in_b2 (Equiv.swap 1 2 * π) W2 hW2
    rcases hmem with (a | b) | c
    · exact Or.inl (Or.inl (Or.inr a))
    · exact Or.inl (Or.inr b)
    · exact Or.inr c

lemma isHolomorphicExtensionDomainC_stage61_stage62Mid :
    IsHolomorphicExtensionDomainC stage61InvExtDomain3 stage62MidInvExtDomain3 := by
  have h1 : IsHolomorphicExtensionDomainC stage61InvExtDomain3 (stage61InvExtDomain3 ∪ b2Tube1) :=
    s62_attach_coset (Equiv.swap 0 1)
      (fun _ hW => stage61InvExtDomain3_perm_invariant _ hW)
      isHolomorphicExtensionDomainC_stage61_b2Tube0
  have h2 : IsHolomorphicExtensionDomainC stage61InvExtDomain3 (stage61InvExtDomain3 ∪ b2Tube2) :=
    s62_attach_coset (Equiv.swap 1 2)
      (fun _ hW => stage61InvExtDomain3_perm_invariant _ hW)
      isHolomorphicExtensionDomainC_stage61_b2Tube0
  have h01_conn : IsConnected (stage61InvExtDomain3 ∪ b2Tube0 ∪ b2Tube1) := by
    obtain ⟨w_s61, hw_s61⟩ := isConnected_stage61InvExtDomain3.nonempty
    obtain ⟨w0, hw0⟩ := b2BaseB0_ne
    have h0_conn : IsConnected (stage61InvExtDomain3 ∪ b2Tube0) :=
      ⟨⟨w_s61, Or.inl hw_s61⟩, isConnected_stage61InvExtDomain3.isPreconnected.union'
        ⟨w0, (b2BaseB0_sub_inter hw0).2, (b2BaseB0_sub_inter hw0).1⟩
        b2PierceTube3_connected.isPreconnected⟩
    let w1 := permInv3 (Equiv.swap 0 1) w0
    have hw1_in_s61 : w1 ∈ stage61InvExtDomain3 :=
      stage61InvExtDomain3_perm_invariant (Equiv.swap 0 1) (b2BaseB0_sub_inter hw0).2
    have h1_conn : IsConnected b2Tube1 :=
      b2PierceTube3_connected.image (permInv3 (Equiv.swap 0 1))
        (s62_permInv3_homeomorph (Equiv.swap 0 1)).continuous.continuousOn
    exact ⟨⟨w_s61, Or.inl (Or.inl hw_s61)⟩, h0_conn.isPreconnected.union'
      ⟨w1, Or.inl hw1_in_s61, ⟨w0, (b2BaseB0_sub_inter hw0).1, rfl⟩⟩
      h1_conn.isPreconnected⟩
  have h01 : IsHolomorphicExtensionDomainC stage61InvExtDomain3
      (stage61InvExtDomain3 ∪ b2Tube0 ∪ b2Tube1) :=
    s62_holomorphicExtensionC_union_of_disjoint isOpen_stage61InvExtDomain3
      b2PierceTube3_open b2Tube1_open h01_conn b2Tube_norms_and_disjoint.1
      isHolomorphicExtensionDomainC_stage61_b2Tube0 h1
  have hdisj2 : Disjoint (b2Tube0 ∪ b2Tube1) b2Tube2 := b2Tube_norms_and_disjoint.2
  have heq_set : stage61InvExtDomain3 ∪ b2Tube0 ∪ b2Tube1 ∪ b2Tube2 =
      stage61InvExtDomain3 ∪ (b2Tube0 ∪ b2Tube1) ∪ b2Tube2 := by
    ext W; simp [or_assoc]
  rw [show stage62MidInvExtDomain3 = stage61InvExtDomain3 ∪ (b2Tube0 ∪ b2Tube1) ∪ b2Tube2 from
    heq_set]
  refine s62_holomorphicExtensionC_union_of_disjoint isOpen_stage61InvExtDomain3
    (b2PierceTube3_open.union b2Tube1_open) b2Tube2_open ?_ hdisj2 ?_ h2
  · rw [← heq_set]; exact isConnected_stage62MidInvExtDomain3
  · rw [← show stage61InvExtDomain3 ∪ b2Tube0 ∪ b2Tube1 =
        stage61InvExtDomain3 ∪ (b2Tube0 ∪ b2Tube1) by ext W; simp [or_assoc]]
    exact h01


def equilateralPierceWitness62 : Fin 3 → ℂ :=
  ![33 - 56 * Complex.I, 33 - 56 * Complex.I, 33 - 56 * Complex.I]

def b3ThetaEq : ℝ := cutArg (33 - 56 * Complex.I)

def b3Mu0 : ℂ := ((1659 : ℂ) - 2900 * Complex.I) / 3341

def b3C1 : ℂ := ((-135000 : ℂ) - 445000 * Complex.I) / 1000000

def b3C2 : ℂ := ((-10000 : ℂ) + 135000 * Complex.I) / 1000000

def b3C3 : ℂ := ((-90000 : ℂ) + 95000 * Complex.I) / 1000000

def b3PolyP (v : ℂ) : ℂ := b3C1 * v + b3C2 * v ^ 2 + b3C3 * v ^ 3

def b3PolyDP (v : ℂ) : ℂ := b3C1 + 2 * b3C2 * v + 3 * b3C3 * v ^ 2

def b3CayleySq (h : ℂ) : ℂ :=
  ((1 + b3Mu0 * h) / (1 - starRingEnd ℂ b3Mu0 * h)) ^ 2

def b3CenterLog0 : Fin 3 → ℂ := fun _ => (Real.log 65 : ℂ)

def b3SlideDir : Fin 3 → ℂ := fun _ => (b3ThetaEq : ℂ) * Complex.I

def b3SlideLog (s : ℝ) : Fin 3 → ℂ := fun k => b3CenterLog0 k + (s : ℂ) * b3SlideDir k

def b3LogTube3 : Set (Fin 3 → ℂ) :=
  { Z | ∃ s ∈ Set.Ioo (17 / 100 : ℝ) (10005 / 10000),
    ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < 1 / 10000000000 }

def b3LogBaseB0 : Set (Fin 3 → ℂ) :=
  { Z | ∃ s ∈ Set.Ioo (171 / 1000 : ℝ) (179 / 1000),
    ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < 1 / 10000000000 }

def b3PierceTube3 : Set (Fin 3 → ℂ) := invExpMap3 '' b3LogTube3

def b3BaseB0 : Set (Fin 3 → ℂ) := invExpMap3 '' b3LogBaseB0

def b3DomUW : Set (Fin 3 → ℂ) :=
  invExpMap3 '' { Z | ∃ s ∈ Set.Ioo (169 / 1000 : ℝ) (10008 / 10000),
    ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < 1 / 5000000000 }

def b3ParamS (W : Fin 3 → ℂ) : ℂ :=
  ((invLogMap3 W 0 + invLogMap3 W 1 + invLogMap3 W 2) / 3 - (Real.log 65 : ℂ)) /
    ((b3ThetaEq : ℂ) * Complex.I)

def b3HartogsDisc (W : Fin 3 → ℂ) (u : ℂ) : Fin 3 → ℂ :=
  fun k => W k * b3CayleySq (b3ParamS W * b3PolyP (s62Omega ^ (k : ℕ) * u))

private lemma b3_thetaEq_cos_y_bounds {y y2l y2u y4l y4u y6l y6u y8l y8u : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 526 / 1000)
    (hy2 : y2l ≤ y ^ 2 ∧ y ^ 2 ≤ y2u) (hy2_nn : 0 ≤ y2l)
    (hy4 : y4l ≤ y2l ^ 2 ∧ y2u ^ 2 ≤ y4u) (hy4_nn : 0 ≤ y4l)
    (hy6 : y6l ≤ y4l * y2l ∧ y4u * y2u ≤ y6u)
    (hy8 : y8l ≤ y4l ^ 2 ∧ y4u ^ 2 ≤ y8u) :
    (1 - y2u / 2 + y4l / 24 - y6u / 720 + y8l / 40320) - 1 / 100000000 ≤ Real.cos y ∧
      Real.cos y ≤ (1 - y2l / 2 + y4u / 24 - y6l / 720 + y8u / 40320) + 1 / 100000000 := by
  have hy_le1 : y ≤ 1 := by linarith only [hy1]
  have hnorm_y : ‖(y : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hy0]
    exact hy_le1
  have hb := Complex.exp_bound hnorm_y (n := 9) (by norm_num)
  have hnorm9 : ‖(y : ℂ) * Complex.I‖ = y := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hy0]
  have hsum_re : (∑ m ∈ Finset.range 9, ((y : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)).re =
      1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_succ, Nat.cast_mul,
      Complex.add_re, Complex.one_re, pow_succ]
    norm_num [Nat.factorial]; ring
  have hre_le := (Complex.abs_re_le_norm _).trans hb
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, hsum_re, hnorm9] at hre_le
  have hc : ((Nat.succ 9 : ℕ) : ℝ) * (((Nat.factorial 9 : ℕ) : ℝ) * (9 : ℕ))⁻¹ =
      1 / 326592 := by norm_num [Nat.factorial]
  rw [hc] at hre_le
  have hy4_b : y4l ≤ y ^ 4 ∧ y ^ 4 ≤ y4u := by
    have h1 : y2l ^ 2 ≤ (y ^ 2) ^ 2 := by nlinarith only [hy2_nn, hy2.1]
    have h2 : (y ^ 2) ^ 2 ≤ y2u ^ 2 := by nlinarith only [hy2_nn, hy2.1, hy2.2]
    exact ⟨by linarith only [hy4.1, h1], by linarith only [hy4.2, h2]⟩
  have hy6_b : y6l ≤ y ^ 6 ∧ y ^ 6 ≤ y6u := by
    have h1 : y4l * y2l ≤ y ^ 4 * y ^ 2 := by
      nlinarith only [hy2_nn, hy4_nn, hy2.1, hy4_b.1]
    have h2 : y ^ 4 * y ^ 2 ≤ y4u * y2u := by
      nlinarith only [hy2_nn, hy4_nn, hy2.1, hy2.2, hy4_b.1, hy4_b.2]
    exact ⟨by linarith only [hy6.1, h1], by linarith only [hy6.2, h2]⟩
  have hy8_b : y8l ≤ y ^ 8 ∧ y ^ 8 ≤ y8u := by
    have h1 : y4l ^ 2 ≤ (y ^ 4) ^ 2 := by nlinarith only [hy4_nn, hy4_b.1]
    have h2 : (y ^ 4) ^ 2 ≤ y4u ^ 2 := by nlinarith only [hy4_nn, hy4_b.1, hy4_b.2]
    exact ⟨by linarith only [hy8.1, h1], by linarith only [hy8.2, h2]⟩
  have hy9_b : y ^ 9 / 326592 ≤ 1 / 100000000 := by
    have h9 : y ^ 9 ≤ (526 / 1000 : ℝ) ^ 9 := pow_le_pow_left₀ hy0 hy1 9
    linarith only [h9, (by norm_num : (526 / 1000 : ℝ) ^ 9 / 326592 ≤ 1 / 100000000)]
  have h1 := abs_le.mp hre_le
  constructor <;> linarith only [h1.1, h1.2, hy2.1, hy2.2, hy4_b.1, hy4_b.2, hy6_b.1, hy6_b.2,
    hy8_b.1, hy8_b.2, hy9_b]

lemma b3_thetaEq_bounds :
    (2103300 / 1000000 : ℝ) < b3ThetaEq ∧ b3ThetaEq < 2103301 / 1000000 := by
  let w : ℂ := 33 - 56 * Complex.I
  have hw_im : w.im < 0 := by simp [w]
  have hnorm : ‖w‖ = 65 := by
    have hsq : ‖w‖ ^ 2 = 65 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w]; norm_num
    nlinarith [norm_nonneg w]
  have hre : (-w).re / 65 = -33 / 65 := by simp [w]
  have hcos_quad : ∀ y cl ch : ℝ, 0 ≤ cl → cl ≤ Real.cos y → Real.cos y ≤ ch →
      (1 / 2 : ℝ) ≤ cl ^ 2 →
      2 * (2 * cl ^ 2 - 1) ^ 2 - 1 ≤ Real.cos (4 * y) ∧
        Real.cos (4 * y) ≤ 2 * (2 * ch ^ 2 - 1) ^ 2 - 1 := by
    intro y cl ch hcl0 hlo hhi hhalf
    have h4 : 4 * y = 2 * (2 * y) := by ring
    rw [h4, Real.cos_two_mul, Real.cos_two_mul]
    have hsq_lo : cl ^ 2 ≤ Real.cos y ^ 2 := by nlinarith only [hcl0, hlo]
    have hsq_hi : Real.cos y ^ 2 ≤ ch ^ 2 := by nlinarith only [hcl0, hlo, hhi]
    have h2_lo : 0 ≤ 2 * cl ^ 2 - 1 := by linarith only [hhalf]
    have h2_le : 2 * cl ^ 2 - 1 ≤ 2 * Real.cos y ^ 2 - 1 := by linarith only [hsq_lo]
    have h2_hi : 2 * Real.cos y ^ 2 - 1 ≤ 2 * ch ^ 2 - 1 := by linarith only [hsq_hi]
    constructor <;> nlinarith only [h2_lo, h2_le, h2_hi]
  have hb1 := b3_thetaEq_cos_y_bounds (y := 21033 / 40000)
    (y2l := 2764919306 / 10 ^ 10) (y2u := 2764919307 / 10 ^ 10)
    (y4l := 764477876 / 10 ^ 10) (y4u := 764477878 / 10 ^ 10)
    (y6l := 211371963 / 10 ^ 10) (y6u := 211371965 / 10 ^ 10)
    (y8l := 58442642 / 10 ^ 10) (y8u := 58442643 / 10 ^ 10)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hcos1_lo : (864910136 / 10 ^ 9 : ℝ) ≤ Real.cos (21033 / 40000) := by
    linarith only [hb1.1, (by norm_num : (864910136 / 10 ^ 9 : ℝ) ≤
      (1 - (2764919307 / 10 ^ 10 : ℝ) / 2 + (764477876 / 10 ^ 10 : ℝ) / 24 -
        (211371965 / 10 ^ 10 : ℝ) / 720 + (58442642 / 10 ^ 10 : ℝ) / 40320) - 1 / 100000000)]
  have hcos1_hi : Real.cos (21033 / 40000) ≤ 864910157 / 10 ^ 9 := by
    linarith only [hb1.2, (by norm_num :
      (1 - (2764919306 / 10 ^ 10 : ℝ) / 2 + (764477878 / 10 ^ 10 : ℝ) / 24 -
        (211371963 / 10 ^ 10 : ℝ) / 720 + (58442643 / 10 ^ 10 : ℝ) / 40320) + 1 / 100000000 ≤
      (864910157 / 10 ^ 9 : ℝ))]
  have hq1 := hcos_quad (21033 / 40000) (864910136 / 10 ^ 9) (864910157 / 10 ^ 9)
    (by norm_num) hcos1_lo hcos1_hi (by norm_num)
  have hcos_lo : (-33 / 65 : ℝ) < Real.cos (2103300 / 1000000) := by
    have heq : (2103300 / 1000000 : ℝ) = 4 * (21033 / 40000) := by norm_num
    rw [heq]; linarith only [hq1.1, (by norm_num :
      (-33 / 65 : ℝ) < 2 * (2 * (864910136 / 10 ^ 9 : ℝ) ^ 2 - 1) ^ 2 - 1)]
  have hb2 := b3_thetaEq_cos_y_bounds (y := 2103301 / 4000000)
    (y2l := 2764921935 / 10 ^ 10) (y2u := 2764921936 / 10 ^ 10)
    (y4l := 764479330 / 10 ^ 10) (y4u := 764479332 / 10 ^ 10)
    (y6l := 211372566 / 10 ^ 10) (y6u := 211372568 / 10 ^ 10)
    (y8l := 58442864 / 10 ^ 10) (y8u := 58442865 / 10 ^ 10)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num)
    ⟨by norm_num, by norm_num⟩ (by norm_num) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  have hcos2_lo : (864910011 / 10 ^ 9 : ℝ) ≤ Real.cos (2103301 / 4000000) := by
    linarith only [hb2.1, (by norm_num : (864910011 / 10 ^ 9 : ℝ) ≤
      (1 - (2764921936 / 10 ^ 10 : ℝ) / 2 + (764479330 / 10 ^ 10 : ℝ) / 24 -
        (211372568 / 10 ^ 10 : ℝ) / 720 + (58442864 / 10 ^ 10 : ℝ) / 40320) - 1 / 100000000)]
  have hcos2_hi : Real.cos (2103301 / 4000000) ≤ 864910032 / 10 ^ 9 := by
    linarith only [hb2.2, (by norm_num :
      (1 - (2764921935 / 10 ^ 10 : ℝ) / 2 + (764479332 / 10 ^ 10 : ℝ) / 24 -
        (211372566 / 10 ^ 10 : ℝ) / 720 + (58442865 / 10 ^ 10 : ℝ) / 40320) + 1 / 100000000 ≤
      (864910032 / 10 ^ 9 : ℝ))]
  have hq2 := hcos_quad (2103301 / 4000000) (864910011 / 10 ^ 9) (864910032 / 10 ^ 9)
    (by norm_num) hcos2_lo hcos2_hi (by norm_num)
  have hcos_hi : Real.cos (2103301 / 1000000) < (-33 / 65 : ℝ) := by
    have heq : (2103301 / 1000000 : ℝ) = 4 * (2103301 / 4000000) := by norm_num
    rw [heq]; linarith only [hq2.2, (by norm_num :
      2 * (2 * (864910032 / 10 ^ 9 : ℝ) ^ 2 - 1) ^ 2 - 1 < (-33 / 65 : ℝ))]
  exact s62_cutArg_bounds_of_cos hw_im hnorm (by norm_num) hre (by norm_num) (by norm_num)
    (by linarith only [s62_pi_gt_frac]) hcos_hi hcos_lo

private def s62ToS9 (z : S62C) : ℂ :=
  ((z.1 : ℝ) / 1000000000 : ℂ) + ((z.2 : ℝ) / 1000000000 : ℂ) * Complex.I

private lemma s62_toS9_cmul_sub (a b : S62C) :
    ‖s62ToS9 (s62CmulS9 a b) - s62ToS9 a * s62ToS9 b‖ ≤ 2 / 1000000000 := by
  have hd : (0 : Int) < s62S9 := by decide
  have h1 := s62_abs_ediv_sub_le (n := a.1 * b.1 - a.2 * b.2) hd
  have h2 := s62_abs_ediv_sub_le (n := a.1 * b.2 + a.2 * b.1) hd
  have hre : |(s62ToS9 (s62CmulS9 a b) - s62ToS9 a * s62ToS9 b).re| ≤ 1 / 1000000000 := by
    have heq : (s62ToS9 (s62CmulS9 a b) - s62ToS9 a * s62ToS9 b).re =
        ((((a.1 * b.1 - a.2 * b.2) / s62S9 : Int) : ℝ) -
          ((a.1 * b.1 - a.2 * b.2 : Int) : ℝ) / (s62S9 : ℝ)) / 1000000000 := by
      simp [s62ToS9, s62CmulS9, s62S9]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
    exact (div_le_div_of_nonneg_right h1 (by norm_num)).trans (by norm_num)
  have him : |(s62ToS9 (s62CmulS9 a b) - s62ToS9 a * s62ToS9 b).im| ≤ 1 / 1000000000 := by
    have heq : (s62ToS9 (s62CmulS9 a b) - s62ToS9 a * s62ToS9 b).im =
        ((((a.1 * b.2 + a.2 * b.1) / s62S9 : Int) : ℝ) -
          ((a.1 * b.2 + a.2 * b.1 : Int) : ℝ) / (s62S9 : ℝ)) / 1000000000 := by
      simp [s62ToS9, s62CmulS9, s62S9]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
    exact (div_le_div_of_nonneg_right h2 (by norm_num)).trans (by norm_num)
  refine (s62_norm_le_norm1 _).trans ?_
  dsimp only [s62Norm1]
  linarith only [hre, him]

private lemma s62_s9_sq_step {a : S62C} {z : ℂ} {ε : ℝ}
    (hz : ‖z‖ = 1) (_ : 0 ≤ ε) (hε1 : ε ≤ 1 / 1000)
    (ha : ‖s62ToS9 a - z‖ ≤ ε) :
    ‖s62ToS9 (s62CmulS9 a a) - z ^ 2‖ ≤ (2001 / 1000 : ℝ) * ε + 2 / 1000000000 := by
  have hid : s62ToS9 (s62CmulS9 a a) - z ^ 2 =
      (s62ToS9 (s62CmulS9 a a) - s62ToS9 a * s62ToS9 a) +
        (s62ToS9 a - z) * (s62ToS9 a + z) := by ring
  have hsum : ‖s62ToS9 a + z‖ ≤ 2001 / 1000 := by
    have htri : ‖s62ToS9 a + z‖ = ‖(s62ToS9 a - z) + 2 * z‖ := by ring_nf
    rw [htri]
    have h1 := norm_add_le (s62ToS9 a - z) (2 * z)
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hz, mul_one] at h1
    linarith only [h1, ha, hε1]
  have hprod : ‖(s62ToS9 a - z) * (s62ToS9 a + z)‖ ≤ (2001 / 1000 : ℝ) * ε := by
    rw [norm_mul, mul_comm]
    exact mul_le_mul hsum ha (norm_nonneg _) (by norm_num)
  rw [hid]
  linarith only [norm_add_le (s62ToS9 (s62CmulS9 a a) - s62ToS9 a * s62ToS9 a)
    ((s62ToS9 a - z) * (s62ToS9 a + z)), s62_toS9_cmul_sub a a, hprod]

lemma s62B3ExpEq32_sound {sc : Int} (hsc0 : 0 ≤ sc) (hsc1 : sc ≤ 1001000) :
    let ez := s62B3ExpEq32 sc
    let e0 : S62C := (-65 * ez.1, -65 * ez.2)
    s62Norm1 ((-65 : ℂ) * Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I) -
      s62ToC e0) ≤ s62Scale 600 := by
  intro ez e0
  let alpha9 : Int := (sc * 2103300425) / s62D
  let hi : Int := alpha9 / 32
  let h2 : Int := -((hi * hi) / s62S9)
  let h3 : Int := (h2 * hi) / s62S9
  let h4 : Int := (h2 * h2) / s62S9
  let p1 : S62C := (s62S9 + h2 / 2 + h4 / 24, hi + h3 / 6)
  have hD : (0 : Int) < s62D := by decide
  have hS9 : (0 : Int) < s62S9 := by decide
  have halpha_nn : 0 ≤ alpha9 :=
    Int.ediv_nonneg (Int.mul_nonneg hsc0 (by decide)) hD.le
  have halpha_ub : alpha9 ≤ 2106000000 := by
    have hm : sc * 2103300425 ≤ 1001000 * 2103300425 :=
      Int.mul_le_mul_of_nonneg_right hsc1 (by decide)
    have hd := s62_ediv_le_ediv hD hm
    have hv : (1001000 * 2103300425 : Int) / s62D ≤ 2106000000 := by decide
    exact hd.trans hv
  have hhi_nn : 0 ≤ hi := Int.ediv_nonneg halpha_nn (by decide)
  have hhi_ub : hi ≤ 66000000 := by
    have hd := s62_ediv_le_ediv (by decide : (0 : Int) < 32) halpha_ub
    have hv : (2106000000 : Int) / 32 ≤ 66000000 := by decide
    exact hd.trans hv
  let θ : ℝ := (hi : ℝ) / 1000000000
  have hθ0 : 0 ≤ θ := div_nonneg (by exact_mod_cast hhi_nn) (by norm_num)
  have hθ_ub : θ ≤ 66 / 1000 := by
    have h1 : (hi : ℝ) ≤ 66000000 := by exact_mod_cast hhi_ub
    dsimp [θ]; linarith only [h1]
  let h : ℂ := (θ : ℂ) * Complex.I
  have hh_norm : ‖h‖ = θ := by
    dsimp [h]; rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hθ0]
  have hh_le1 : ‖h‖ ≤ 1 := by rw [hh_norm]; linarith only [hθ_ub]
  have hexp5 := Complex.exp_bound hh_le1 (n := 5) (by norm_num)
  have hsum5 : (∑ m ∈ Finset.range 5, h ^ m / (m.factorial : ℂ)) =
      1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul]
    ring
  have hc5 : ((Nat.succ 5 : ℕ) : ℝ) * (((Nat.factorial 5 : ℕ) : ℝ) * (5 : ℕ))⁻¹ = 1 / 100 := by
    norm_num [Nat.factorial]
  rw [hsum5, hc5, hh_norm] at hexp5
  have h5_ub : θ ^ 5 / 100 ≤ 13 / 1000000000 := by
    have hp := pow_le_pow_left₀ hθ0 hθ_ub 5
    linarith only [hp, (by norm_num : (66 / 1000 : ℝ) ^ 5 / 100 ≤ 13 / 1000000000)]
  have eh2 : |((h2 : ℝ) / 1000000000) - (-(θ ^ 2))| ≤ 1 / 1000000000 := by
    have ha := s62_abs_ediv_sub_le (n := hi * hi) hS9
    have heq : (h2 : ℝ) / 1000000000 - (-(θ ^ 2)) =
        (((hi * hi : Int) : ℝ) / (s62S9 : ℝ) - ((hi * hi / s62S9 : Int) : ℝ)) / 1000000000 := by
      dsimp [h2, θ, s62S9]; push_cast; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000), abs_sub_comm]
    exact (div_le_div_of_nonneg_right ha (by norm_num)).trans (by norm_num)
  have eh3 : |((h3 : ℝ) / 1000000000) - (-(θ ^ 3))| ≤ 11 / 10000000000 := by
    have ha := s62_abs_ediv_sub_le (n := h2 * hi) hS9
    have hsplit : (h3 : ℝ) / 1000000000 - (-(θ ^ 3)) =
        (((h2 * hi / s62S9 : Int) : ℝ) - ((h2 * hi : Int) : ℝ) / (s62S9 : ℝ)) / 1000000000 +
          (((h2 : ℝ) / 1000000000) - (-(θ ^ 2))) * θ := by
      dsimp [h3, θ, s62S9]; push_cast; ring
    rw [hsplit]
    have t1 : |(((h2 * hi / s62S9 : Int) : ℝ) -
        ((h2 * hi : Int) : ℝ) / (s62S9 : ℝ)) / 1000000000| ≤ 1 / 1000000000 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
      exact (div_le_div_of_nonneg_right ha (by norm_num)).trans (by norm_num)
    have t2 : |(((h2 : ℝ) / 1000000000) - (-(θ ^ 2))) * θ| ≤ (1 / 1000000000) * (66 / 1000) := by
      rw [abs_mul, abs_of_nonneg hθ0]
      exact mul_le_mul eh2 hθ_ub hθ0 (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [t1, t2])
  have eh4 : |((h4 : ℝ) / 1000000000) - θ ^ 4| ≤ 11 / 10000000000 := by
    have ha := s62_abs_ediv_sub_le (n := h2 * h2) hS9
    have eh2_sum : |(h2 : ℝ) / 1000000000 + (-(θ ^ 2))| ≤ 2 * (66 / 1000) ^ 2 + 1 / 1000000000 := by
      have hid : (h2 : ℝ) / 1000000000 + (-(θ ^ 2)) =
          ((h2 : ℝ) / 1000000000 - (-(θ ^ 2))) + 2 * (-(θ ^ 2)) := by ring
      rw [hid]
      have hsq : |2 * (-(θ ^ 2))| ≤ 2 * (66 / 1000) ^ 2 := by
        rw [abs_mul, abs_of_pos two_pos, abs_neg, abs_of_nonneg (sq_nonneg θ)]
        nlinarith only [hθ0, hθ_ub]
      exact (abs_add_le _ _).trans (by linarith only [eh2, hsq])
    have hsplit : (h4 : ℝ) / 1000000000 - θ ^ 4 =
        (((h2 * h2 / s62S9 : Int) : ℝ) - ((h2 * h2 : Int) : ℝ) / (s62S9 : ℝ)) / 1000000000 +
          ((h2 : ℝ) / 1000000000 - (-(θ ^ 2))) * ((h2 : ℝ) / 1000000000 + (-(θ ^ 2))) := by
      dsimp [h4, s62S9]; push_cast; ring
    rw [hsplit]
    have t1 : |(((h2 * h2 / s62S9 : Int) : ℝ) -
        ((h2 * h2 : Int) : ℝ) / (s62S9 : ℝ)) / 1000000000| ≤ 1 / 1000000000 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
      exact (div_le_div_of_nonneg_right ha (by norm_num)).trans (by norm_num)
    have t2 : |((h2 : ℝ) / 1000000000 - (-(θ ^ 2))) *
        ((h2 : ℝ) / 1000000000 + (-(θ ^ 2)))| ≤
        (1 / 1000000000) * (2 * (66 / 1000) ^ 2 + 1 / 1000000000) := by
      rw [abs_mul]
      exact mul_le_mul eh2 eh2_sum (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [t1, t2])
  have hp1_re : |(s62ToS9 p1 - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24)).re| ≤
      26 / 10000000000 := by
    have hd2 := s62_abs_ediv_sub_le (n := h2) (by decide : (0 : Int) < 2)
    have hd24 := s62_abs_ediv_sub_le (n := h4) (by decide : (0 : Int) < 24)
    have hreq : (s62ToS9 p1 - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24)).re =
        (((h2 / 2 : Int) : ℝ) - (h2 : ℝ) / 2) / 1000000000 +
          (((h4 / 24 : Int) : ℝ) - (h4 : ℝ) / 24) / 1000000000 +
          ((h2 : ℝ) / 1000000000 - (-(θ ^ 2))) / 2 +
          ((h4 : ℝ) / 1000000000 - θ ^ 4) / 24 := by
      have hh2 : h ^ 2 = -((θ ^ 2 : ℝ) : ℂ) := by
        dsimp [h]; rw [mul_pow, Complex.I_sq]; push_cast; ring
      have hh3 : h ^ 3 = -((θ ^ 3 : ℝ) : ℂ) * Complex.I := by
        dsimp [h]
        calc ((θ : ℂ) * Complex.I) ^ 3 = (θ : ℂ) ^ 3 * (Complex.I ^ 2 * Complex.I) := by ring
          _ = _ := by rw [Complex.I_sq]; push_cast; ring
      have hh4 : h ^ 4 = ((θ ^ 4 : ℝ) : ℂ) := by
        dsimp [h]
        calc ((θ : ℂ) * Complex.I) ^ 4 = (θ : ℂ) ^ 4 * (Complex.I ^ 2) ^ 2 := by ring
          _ = _ := by rw [Complex.I_sq]; push_cast; ring
      rw [hh2, hh3, hh4]
      simp [s62ToS9, p1, h, s62S9, -Complex.ofReal_pow]; ring
    rw [hreq]
    have t1 : |(((h2 / 2 : Int) : ℝ) - (h2 : ℝ) / 2) / 1000000000| ≤ 1 / 1000000000 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
      exact (div_le_div_of_nonneg_right hd2 (by norm_num)).trans (by norm_num)
    have t2 : |(((h4 / 24 : Int) : ℝ) - (h4 : ℝ) / 24) / 1000000000| ≤ 1 / 1000000000 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
      exact (div_le_div_of_nonneg_right hd24 (by norm_num)).trans (by norm_num)
    have t3 : |((h2 : ℝ) / 1000000000 - (-(θ ^ 2))) / 2| ≤ (1 / 1000000000) / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_div_of_nonneg_right eh2 (by norm_num)).trans (by norm_num)
    have t4 : |((h4 : ℝ) / 1000000000 - θ ^ 4) / 24| ≤ (11 / 10000000000) / 24 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      exact (div_le_div_of_nonneg_right eh4 (by norm_num)).trans (by norm_num)
    have tri1 := abs_add_le
      ((((h2 / 2 : Int) : ℝ) - (h2 : ℝ) / 2) / 1000000000 +
        (((h4 / 24 : Int) : ℝ) - (h4 : ℝ) / 24) / 1000000000 +
        ((h2 : ℝ) / 1000000000 - (-(θ ^ 2))) / 2)
      (((h4 : ℝ) / 1000000000 - θ ^ 4) / 24)
    have tri2 := abs_add_le
      ((((h2 / 2 : Int) : ℝ) - (h2 : ℝ) / 2) / 1000000000 +
        (((h4 / 24 : Int) : ℝ) - (h4 : ℝ) / 24) / 1000000000)
      (((h2 : ℝ) / 1000000000 - (-(θ ^ 2))) / 2)
    have tri3 := abs_add_le
      ((((h2 / 2 : Int) : ℝ) - (h2 : ℝ) / 2) / 1000000000)
      ((((h4 / 24 : Int) : ℝ) - (h4 : ℝ) / 24) / 1000000000)
    linarith only [tri1, tri2, tri3, t1, t2, t3, t4]
  have hp1_im : |(s62ToS9 p1 - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24)).im| ≤
      12 / 10000000000 := by
    have hd6 := s62_abs_ediv_sub_le (n := h3) (by decide : (0 : Int) < 6)
    have hieq : (s62ToS9 p1 - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24)).im =
        (((h3 / 6 : Int) : ℝ) - (h3 : ℝ) / 6) / 1000000000 +
          ((h3 : ℝ) / 1000000000 - (-(θ ^ 3))) / 6 := by
      have hh2 : h ^ 2 = -((θ ^ 2 : ℝ) : ℂ) := by
        dsimp [h]; rw [mul_pow, Complex.I_sq]; push_cast; ring
      have hh3 : h ^ 3 = -((θ ^ 3 : ℝ) : ℂ) * Complex.I := by
        dsimp [h]
        calc ((θ : ℂ) * Complex.I) ^ 3 = (θ : ℂ) ^ 3 * (Complex.I ^ 2 * Complex.I) := by ring
          _ = _ := by rw [Complex.I_sq]; push_cast; ring
      have hh4 : h ^ 4 = ((θ ^ 4 : ℝ) : ℂ) := by
        dsimp [h]
        calc ((θ : ℂ) * Complex.I) ^ 4 = (θ : ℂ) ^ 4 * (Complex.I ^ 2) ^ 2 := by ring
          _ = _ := by rw [Complex.I_sq]; push_cast; ring
      rw [hh2, hh3, hh4]
      simp [s62ToS9, p1, h, s62S9, -Complex.ofReal_pow]; ring
    rw [hieq]
    have t1 : |(((h3 / 6 : Int) : ℝ) - (h3 : ℝ) / 6) / 1000000000| ≤ 1 / 1000000000 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000)]
      exact (div_le_div_of_nonneg_right hd6 (by norm_num)).trans (by norm_num)
    have t2 : |((h3 : ℝ) / 1000000000 - (-(θ ^ 3))) / 6| ≤ (11 / 10000000000) / 6 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact (div_le_div_of_nonneg_right eh3 (by norm_num)).trans (by norm_num)
    exact (abs_add_le _ _).trans (by linarith only [t1, t2])
  have hp1_poly : ‖s62ToS9 p1 - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24)‖ ≤
      4 / 1000000000 := by
    refine (s62_norm_le_norm1 _).trans ?_
    dsimp only [s62Norm1]
    linarith only [hp1_re, hp1_im]
  have hp1_exp : ‖s62ToS9 p1 - Complex.exp h‖ ≤ 17 / 1000000000 := by
    have hid : s62ToS9 p1 - Complex.exp h =
        (s62ToS9 p1 - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24)) -
          (Complex.exp h - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24)) := by ring
    rw [hid]
    have ht := norm_sub_le (s62ToS9 p1 - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24))
      (Complex.exp h - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24))
    linarith only [ht, hp1_poly, hexp5, h5_ub]
  have hunit : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := fun x => by
    rw [Complex.norm_exp_ofReal_mul_I]
  let p2 := s62CmulS9 p1 p1
  let p4 := s62CmulS9 p2 p2
  let p8 := s62CmulS9 p4 p4
  let p16 := s62CmulS9 p8 p8
  let p32 := s62CmulS9 p16 p16
  have hp2 : ‖s62ToS9 p2 - Complex.exp h ^ 2‖ ≤ 37 / 1000000000 :=
    (s62_s9_sq_step (hunit θ) (by norm_num) (by norm_num) hp1_exp).trans (by norm_num)
  have hp4 : ‖s62ToS9 p4 - (Complex.exp h ^ 2) ^ 2‖ ≤ 77 / 1000000000 :=
    (s62_s9_sq_step (by rw [norm_pow, hunit θ, one_pow]) (by norm_num) (by norm_num) hp2).trans
      (by norm_num)
  have hp8 : ‖s62ToS9 p8 - ((Complex.exp h ^ 2) ^ 2) ^ 2‖ ≤ 157 / 1000000000 :=
    (s62_s9_sq_step (by rw [norm_pow, norm_pow, hunit θ, one_pow, one_pow]) (by norm_num)
      (by norm_num) hp4).trans (by norm_num)
  have hp16 : ‖s62ToS9 p16 - (((Complex.exp h ^ 2) ^ 2) ^ 2) ^ 2‖ ≤ 317 / 1000000000 :=
    (s62_s9_sq_step (by rw [norm_pow, norm_pow, norm_pow, hunit θ, one_pow, one_pow, one_pow])
      (by norm_num) (by norm_num) hp8).trans (by norm_num)
  have hp32 : ‖s62ToS9 p32 - ((((Complex.exp h ^ 2) ^ 2) ^ 2) ^ 2) ^ 2‖ ≤ 637 / 1000000000 :=
    (s62_s9_sq_step (by rw [norm_pow, norm_pow, norm_pow, norm_pow, hunit θ, one_pow, one_pow,
      one_pow, one_pow]) (by norm_num) (by norm_num) hp16).trans (by norm_num)
  have hpow32 : ((((Complex.exp h ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 =
      Complex.exp (((32 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1; dsimp [h]; push_cast; ring
  rw [hpow32] at hp32
  have hez_eq : ez = (p32.1 / 1000, p32.2 / 1000) := rfl
  have hez_err : ‖s62ToC ez - s62ToS9 p32‖ ≤ 2 / 1000000 := by
    have hd1 := s62_abs_ediv_sub_le (n := p32.1) (by decide : (0 : Int) < 1000)
    have hd2 := s62_abs_ediv_sub_le (n := p32.2) (by decide : (0 : Int) < 1000)
    have hre' : |(s62ToC ez - s62ToS9 p32).re| ≤ 1 / 1000000 := by
      have heq : (s62ToC ez - s62ToS9 p32).re =
          (((p32.1 / 1000 : Int) : ℝ) - (p32.1 : ℝ) / 1000) / 1000000 := by
        rw [hez_eq]; simp [s62ToC, s62ToS9, s62Scale]; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
      exact (div_le_div_of_nonneg_right hd1 (by norm_num)).trans (by norm_num)
    have him' : |(s62ToC ez - s62ToS9 p32).im| ≤ 1 / 1000000 := by
      have heq : (s62ToC ez - s62ToS9 p32).im =
          (((p32.2 / 1000 : Int) : ℝ) - (p32.2 : ℝ) / 1000) / 1000000 := by
        rw [hez_eq]; simp [s62ToC, s62ToS9, s62Scale]; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
      exact (div_le_div_of_nonneg_right hd2 (by norm_num)).trans (by norm_num)
    refine (s62_norm_le_norm1 _).trans ?_
    dsimp only [s62Norm1]
    linarith only [hre', him']
  have hθ_diff : |s62Scale sc * b3ThetaEq - 32 * θ| ≤ 1035 / 1000000000 := by
    have ha32 := s62_abs_ediv_sub_le (n := alpha9) (by decide : (0 : Int) < 32)
    have hd_a := s62_abs_ediv_sub_le (n := sc * 2103300425) hD
    have hbth := b3_thetaEq_bounds
    have hth_err : |b3ThetaEq - 2103300425 / 1000000000| ≤ 1 / 1000000 := by
      rw [abs_le]; constructor <;> linarith only [hbth.1, hbth.2]
    have hsc_nn : 0 ≤ s62Scale sc := s62Scale_nonneg hsc0
    have hsc_ub : s62Scale sc ≤ 1001 / 1000 := by
      have h1 : (sc : ℝ) ≤ 1001000 := by exact_mod_cast hsc1
      dsimp only [s62Scale]; linarith only [h1]
    have t1 : |s62Scale sc * (b3ThetaEq - 2103300425 / 1000000000)| ≤
        (1001 / 1000) * (1 / 1000000) := by
      rw [abs_mul, abs_of_nonneg hsc_nn]
      exact mul_le_mul hsc_ub hth_err (abs_nonneg _) (by norm_num)
    have t2 : |((sc * 2103300425 : Int) : ℝ) / (s62D : ℝ) / 1000000000 -
        (alpha9 : ℝ) / 1000000000| ≤ 1 / 1000000000 := by
      have heq : ((sc * 2103300425 : Int) : ℝ) / (s62D : ℝ) / 1000000000 -
          (alpha9 : ℝ) / 1000000000 =
          (((sc * 2103300425 : Int) : ℝ) / (s62D : ℝ) - (alpha9 : ℝ)) / 1000000000 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000), abs_sub_comm]
      exact (div_le_div_of_nonneg_right hd_a (by norm_num)).trans (by norm_num)
    have t3 : |((alpha9 : ℝ) / 32 - (hi : ℝ)) * 32 / 1000000000| ≤ 32 / 1000000000 := by
      have heq : ((alpha9 : ℝ) / 32 - (hi : ℝ)) * 32 / 1000000000 =
          ((alpha9 : ℝ) / 32 - (hi : ℝ)) * (32 / 1000000000) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32 / 1000000000), abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right ha32 (by norm_num)).trans (by norm_num)
    have hsplit : s62Scale sc * b3ThetaEq - 32 * θ =
        s62Scale sc * (b3ThetaEq - 2103300425 / 1000000000) +
          (((sc * 2103300425 : Int) : ℝ) / (s62D : ℝ) / 1000000000 - (alpha9 : ℝ) / 1000000000) +
          ((alpha9 : ℝ) / 32 - (hi : ℝ)) * 32 / 1000000000 := by
      dsimp [θ, s62Scale, s62D]; push_cast; ring
    rw [hsplit]
    have ha1 := abs_add_le
      (s62Scale sc * (b3ThetaEq - 2103300425 / 1000000000) +
        (((sc * 2103300425 : Int) : ℝ) / (s62D : ℝ) / 1000000000 - (alpha9 : ℝ) / 1000000000))
      (((alpha9 : ℝ) / 32 - (hi : ℝ)) * 32 / 1000000000)
    have ha2 := abs_add_le
      (s62Scale sc * (b3ThetaEq - 2103300425 / 1000000000))
      (((sc * 2103300425 : Int) : ℝ) / (s62D : ℝ) / 1000000000 - (alpha9 : ℝ) / 1000000000)
    linarith only [ha1, ha2, t1, t2, t3]
  have hexp_diff : ‖Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((32 * θ : ℝ) : ℂ) * Complex.I)‖ ≤ 2070 / 1000000000 := by
    have h1 : Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((32 * θ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((32 * θ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((s62Scale sc * b3ThetaEq - 32 * θ : ℝ) : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel]
    rw [h1, norm_mul, hunit (32 * θ), one_mul]
    have h_norm : ‖((s62Scale sc * b3ThetaEq - 32 * θ : ℝ) : ℂ) * Complex.I‖ =
        |s62Scale sc * b3ThetaEq - 32 * θ| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    have hle := s62_exp_sub_one_le (z := ((s62Scale sc * b3ThetaEq - 32 * θ : ℝ) : ℂ) *
      Complex.I) (by rw [h_norm]; exact hθ_diff.trans (by norm_num))
    rw [h_norm] at hle
    linarith only [hle, hθ_diff]
  have htot_norm : ‖Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I) - s62ToC ez‖ ≤
      4707 / 1000000000 := by
    have hid : Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I) - s62ToC ez =
        (Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((32 * θ : ℝ) : ℂ) * Complex.I)) -
          (s62ToS9 p32 - Complex.exp (((32 * θ : ℝ) : ℂ) * Complex.I)) -
          (s62ToC ez - s62ToS9 p32) := by ring
    rw [hid]
    have t1 := norm_sub_le
      ((Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((32 * θ : ℝ) : ℂ) * Complex.I)) -
        (s62ToS9 p32 - Complex.exp (((32 * θ : ℝ) : ℂ) * Complex.I)))
      (s62ToC ez - s62ToS9 p32)
    have t2 := norm_sub_le
      (Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((32 * θ : ℝ) : ℂ) * Complex.I))
      (s62ToS9 p32 - Complex.exp (((32 * θ : ℝ) : ℂ) * Complex.I))
    linarith only [t1, t2, hexp_diff, hp32, hez_err]
  have he0_eq : s62ToC e0 = (-65 : ℂ) * s62ToC ez := by
    apply Complex.ext <;> (simp [e0, s62ToC, s62Scale]; ring)
  have hm65 : (-65 : ℂ) = ((-65 : ℝ) : ℂ) := by norm_num
  rw [he0_eq, ← mul_sub, hm65, s62_norm1_ofReal_mul]
  have h65 : |(-65 : ℝ)| = 65 := by norm_num
  rw [h65]
  have hn1 := s62_norm1_le (Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I) -
    s62ToC ez)
  have hm := mul_le_mul_of_nonneg_left htot_norm (by norm_num : (0 : ℝ) ≤ 71 / 50)
  have h600 : s62Scale 600 = 600 / 1000000 := by dsimp [s62Scale]; norm_num
  rw [h600]
  linarith only [hn1, hm]


end

end QFT
