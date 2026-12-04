import QFT.Envelope.Core.Basic
import QFT.Envelope.ThreePoint.Trimming.HartogsDiscs

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma a3Boxes_all_ok : ∀ i : Fin 26, a3BoxOk (a3Boxes i) := by
  intro i
  by_cases h0 : i.1 < 6
  · exact a3Box_ok_p0 h0
  · by_cases h1 : i.1 < 12
    · exact a3Box_ok_p1 (by omega) h1
    · by_cases h2 : i.1 < 18
      · exact a3Box_ok_p2 (by omega) h2
      · by_cases h3 : i.1 < 22
        · exact a3Box_ok_p3 (by omega) h3
        · exact a3Box_ok_p4 (by omega) i.2

private lemma a3_cov_y (k : ℕ) (hk : k = 0 ∨ k = 2) {y : ℝ} (hy_lo : -4 / 5 ≤ y)
    (hy_hi : y ≤ 3 / 20) :
    ∃ i : Fin 26, (a3Boxes i).kind = k ∧ (a3Boxes i).alo ≤ y ∧ y ≤ (a3Boxes i).ahi := by
  rcases hk with rfl | rfl
  · by_cases h1 : y ≤ -27 / 40
    · exact ⟨⟨0, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
        by norm_num [a3Boxes, a3BoxAt]; linarith⟩
    · by_cases h2 : y ≤ -11 / 20
      · exact ⟨⟨1, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
          by norm_num [a3Boxes, a3BoxAt]; linarith⟩
      · by_cases h3 : y ≤ -17 / 40
        · exact ⟨⟨2, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
            by norm_num [a3Boxes, a3BoxAt]; linarith⟩
        · by_cases h4 : y ≤ -3 / 10
          · exact ⟨⟨3, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
              by norm_num [a3Boxes, a3BoxAt]; linarith⟩
          · by_cases h5 : y ≤ -7 / 40
            · exact ⟨⟨4, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                by norm_num [a3Boxes, a3BoxAt]; linarith⟩
            · by_cases h6 : y ≤ -1 / 20
              · exact ⟨⟨5, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                  by norm_num [a3Boxes, a3BoxAt]; linarith⟩
              · by_cases h7 : y ≤ 1 / 20
                · exact ⟨⟨6, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                    by norm_num [a3Boxes, a3BoxAt]; linarith⟩
                · exact ⟨⟨7, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                    by norm_num [a3Boxes, a3BoxAt]; linarith⟩
  · by_cases h1 : y ≤ -27 / 40
    · exact ⟨⟨18, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
        by norm_num [a3Boxes, a3BoxAt]; linarith⟩
    · by_cases h2 : y ≤ -11 / 20
      · exact ⟨⟨19, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
          by norm_num [a3Boxes, a3BoxAt]; linarith⟩
      · by_cases h3 : y ≤ -17 / 40
        · exact ⟨⟨20, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
            by norm_num [a3Boxes, a3BoxAt]; linarith⟩
        · by_cases h4 : y ≤ -3 / 10
          · exact ⟨⟨21, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
              by norm_num [a3Boxes, a3BoxAt]; linarith⟩
          · by_cases h5 : y ≤ -7 / 40
            · exact ⟨⟨22, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                by norm_num [a3Boxes, a3BoxAt]; linarith⟩
            · by_cases h6 : y ≤ -1 / 20
              · exact ⟨⟨23, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                  by norm_num [a3Boxes, a3BoxAt]; linarith⟩
              · by_cases h7 : y ≤ 1 / 20
                · exact ⟨⟨24, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                    by norm_num [a3Boxes, a3BoxAt]; linarith⟩
                · exact ⟨⟨25, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                    by norm_num [a3Boxes, a3BoxAt]; linarith⟩

private lemma a3_cov_x {x : ℝ} (hx_lo : -3 / 5 ≤ x) (hx_hi : x ≤ 3 / 5) :
    ∃ i : Fin 26, (a3Boxes i).kind = 1 ∧ (a3Boxes i).alo ≤ x ∧ x ≤ (a3Boxes i).ahi := by
  by_cases h1 : x ≤ -12 / 25
  · exact ⟨⟨8, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
      by norm_num [a3Boxes, a3BoxAt]; linarith⟩
  · by_cases h2 : x ≤ -9 / 25
    · exact ⟨⟨9, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
        by norm_num [a3Boxes, a3BoxAt]; linarith⟩
    · by_cases h3 : x ≤ -6 / 25
      · exact ⟨⟨10, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
          by norm_num [a3Boxes, a3BoxAt]; linarith⟩
      · by_cases h4 : x ≤ -3 / 25
        · exact ⟨⟨11, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
            by norm_num [a3Boxes, a3BoxAt]; linarith⟩
        · by_cases h5 : x ≤ 0
          · exact ⟨⟨12, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
              by norm_num [a3Boxes, a3BoxAt]; linarith⟩
          · by_cases h6 : x ≤ 3 / 25
            · exact ⟨⟨13, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                by norm_num [a3Boxes, a3BoxAt]; linarith⟩
            · by_cases h7 : x ≤ 6 / 25
              · exact ⟨⟨14, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                  by norm_num [a3Boxes, a3BoxAt]; linarith⟩
              · by_cases h8 : x ≤ 9 / 25
                · exact ⟨⟨15, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                    by norm_num [a3Boxes, a3BoxAt]; linarith⟩
                · by_cases h9 : x ≤ 12 / 25
                  · exact ⟨⟨16, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                      by norm_num [a3Boxes, a3BoxAt]; linarith⟩
                  · exact ⟨⟨17, by decide⟩, rfl, by norm_num [a3Boxes, a3BoxAt]; linarith,
                      by norm_num [a3Boxes, a3BoxAt]; linarith⟩

private lemma a3_covers_arc {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) (him : u.im ≤ 3 / 20) :
    ∃ i : Fin 26, (a3Boxes i).xlo ≤ u.re ∧ u.re ≤ (a3Boxes i).xhi ∧
      (a3Boxes i).ylo ≤ u.im ∧ u.im ≤ (a3Boxes i).yhi := by
  rw [Metric.mem_sphere, dist_zero_right] at hu
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns : ‖u‖ ^ 2 = Complex.normSq u := (Complex.normSq_eq_norm_sq u).symm
    rw [Complex.normSq_apply, hu, one_pow] at hns
    linarith [hns]
  have hcov_y : ∀ (k : ℕ) (_ : k = 0 ∨ k = 2),
      -4 / 5 ≤ u.im → u.im ≤ 3 / 20 →
      ∃ i : Fin 26, (a3Boxes i).kind = k ∧
        (a3Boxes i).alo ≤ u.im ∧ u.im ≤ (a3Boxes i).ahi :=
    fun k hk hy_lo hy_hi => a3_cov_y k hk hy_lo hy_hi
  have hcov_x : -3 / 5 ≤ u.re → u.re ≤ 3 / 5 →
      ∃ i : Fin 26, (a3Boxes i).kind = 1 ∧
        (a3Boxes i).alo ≤ u.re ∧ u.re ≤ (a3Boxes i).ahi :=
    fun hx_lo hx_hi => a3_cov_x hx_lo hx_hi
  by_cases hx_lo : u.re < -3 / 5
  · have hy_lo : -4 / 5 ≤ u.im := by
      have hsq : u.im ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith [hu_sq]
      nlinarith
    obtain ⟨i, hk, hal, hah⟩ := hcov_y 0 (Or.inl rfl) hy_lo him
    have hok := a3Boxes_all_ok i
    have hspec := hok.2.2.2.2.2.2.2.2.2.2.2
    rw [ite_eq_left hk] at hspec
    have hyl : (a3Boxes i).ylo ≤ u.im := hspec.1 ▸ hal
    have hyh : u.im ≤ (a3Boxes i).yhi := hspec.2.1 ▸ hah
    have hy2_bnd : (if (a3Boxes i).ylo ≤ 0 ∧ 0 ≤ (a3Boxes i).yhi then 0
        else min ((a3Boxes i).ylo ^ 2) ((a3Boxes i).yhi ^ 2)) ≤ u.im ^ 2 ∧
        u.im ^ 2 ≤ max ((a3Boxes i).ylo ^ 2) ((a3Boxes i).yhi ^ 2) := by
      split_ifs with h0
      · constructor
        · exact sq_nonneg _
        · by_cases hneg : u.im ≤ 0
          · exact le_trans (by nlinarith only [hyl, hneg]) (le_max_left _ _)
          · exact le_trans (by nlinarith only [hyh, hneg]) (le_max_right _ _)
      · by_cases hneg : (a3Boxes i).yhi ≤ 0
        · constructor
          · exact le_trans (min_le_right _ _) (by nlinarith only [hyh, hneg])
          · exact le_trans (by nlinarith only [hyl, hyh, hneg]) (le_max_left _ _)
        · have hpos : 0 < (a3Boxes i).ylo := by
            by_contra hle; push Not at hle; exact h0 ⟨hle, by linarith⟩
          constructor
          · exact le_trans (min_le_left _ _) (by nlinarith only [hyl, hpos])
          · exact le_trans (by nlinarith only [hyl, hyh, hpos]) (le_max_right _ _)
    have hx_le0 : u.re ≤ 0 := by linarith
    refine ⟨i, ?_, ?_, hyl, hyh⟩
    · by_contra hlt
      push Not at hlt
      have : (a3Boxes i).xlo ^ 2 < u.re ^ 2 := by
        nlinarith only [hok.1, hspec.2.2.1, hx_le0, hlt]
      linarith only [hspec.2.2.2.1, hy2_bnd.1, hu_sq, this]
    · by_contra hgt
      push Not at hgt
      have : u.re ^ 2 < (a3Boxes i).xhi ^ 2 := by
        nlinarith only [hx_le0, hspec.2.2.1, hgt]
      linarith only [hspec.2.2.2.2, hy2_bnd.2, hu_sq, this]
  · push Not at hx_lo
    by_cases hx_hi : 3 / 5 < u.re
    · have hy_lo : -4 / 5 ≤ u.im := by
        have hsq : u.im ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by nlinarith [hu_sq]
        nlinarith
      obtain ⟨i, hk, hal, hah⟩ := hcov_y 2 (Or.inr rfl) hy_lo him
      have hok := a3Boxes_all_ok i
      have hspec := hok.2.2.2.2.2.2.2.2.2.2.2
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hspec
      have hyl : (a3Boxes i).ylo ≤ u.im := hspec.1 ▸ hal
      have hyh : u.im ≤ (a3Boxes i).yhi := hspec.2.1 ▸ hah
      have hy2_bnd : (if (a3Boxes i).ylo ≤ 0 ∧ 0 ≤ (a3Boxes i).yhi then 0
          else min ((a3Boxes i).ylo ^ 2) ((a3Boxes i).yhi ^ 2)) ≤ u.im ^ 2 ∧
          u.im ^ 2 ≤ max ((a3Boxes i).ylo ^ 2) ((a3Boxes i).yhi ^ 2) := by
        split_ifs with h0
        · constructor
          · exact sq_nonneg _
          · by_cases hneg : u.im ≤ 0
            · exact le_trans (by nlinarith only [hyl, hneg]) (le_max_left _ _)
            · exact le_trans (by nlinarith only [hyh, hneg]) (le_max_right _ _)
        · by_cases hneg : (a3Boxes i).yhi ≤ 0
          · constructor
            · exact le_trans (min_le_right _ _) (by nlinarith only [hyh, hneg])
            · exact le_trans (by nlinarith only [hyl, hyh, hneg]) (le_max_left _ _)
          · have hpos : 0 < (a3Boxes i).ylo := by
              by_contra hle; push Not at hle; exact h0 ⟨hle, by linarith⟩
            constructor
            · exact le_trans (min_le_left _ _) (by nlinarith only [hyl, hpos])
            · exact le_trans (by nlinarith only [hyl, hyh, hpos]) (le_max_right _ _)
      have hx_ge0 : 0 ≤ u.re := by linarith
      refine ⟨i, ?_, ?_, hyl, hyh⟩
      · by_contra hlt
        push Not at hlt
        have : u.re ^ 2 < (a3Boxes i).xlo ^ 2 := by
          nlinarith only [hx_ge0, hspec.2.2.1, hlt]
        linarith only [hspec.2.2.2.2, hy2_bnd.2, hu_sq, this]
      · by_contra hgt
        push Not at hgt
        have : (a3Boxes i).xhi ^ 2 < u.re ^ 2 := by
          nlinarith only [hok.1, hspec.2.2.1, hx_ge0, hgt]
        linarith only [hspec.2.2.2.1, hy2_bnd.1, hu_sq, this]
    · push Not at hx_hi
      obtain ⟨i, hk, hal, hah⟩ := hcov_x hx_lo hx_hi
      have hok := a3Boxes_all_ok i
      have hspec := hok.2.2.2.2.2.2.2.2.2.2.2
      rw [ite_eq_right (by omega), ite_eq_left hk] at hspec
      have hxl : (a3Boxes i).xlo ≤ u.re := hspec.1 ▸ hal
      have hxh : u.re ≤ (a3Boxes i).xhi := hspec.2.1 ▸ hah
      have hx2_bnd : (if (a3Boxes i).xlo ≤ 0 ∧ 0 ≤ (a3Boxes i).xhi then 0
          else min ((a3Boxes i).xlo ^ 2) ((a3Boxes i).xhi ^ 2)) ≤ u.re ^ 2 ∧
          u.re ^ 2 ≤ max ((a3Boxes i).xlo ^ 2) ((a3Boxes i).xhi ^ 2) := by
        split_ifs with h0
        · constructor
          · exact sq_nonneg _
          · by_cases hneg : u.re ≤ 0
            · exact le_trans (by nlinarith only [hxl, hneg]) (le_max_left _ _)
            · exact le_trans (by nlinarith only [hxh, hneg]) (le_max_right _ _)
        · by_cases hneg : (a3Boxes i).xhi ≤ 0
          · constructor
            · exact le_trans (min_le_right _ _) (by nlinarith only [hxh, hneg])
            · exact le_trans (by nlinarith only [hxl, hxh, hneg]) (le_max_left _ _)
          · have hpos : 0 < (a3Boxes i).xlo := by
              by_contra hle; push Not at hle; exact h0 ⟨hle, by linarith⟩
            constructor
            · exact le_trans (min_le_left _ _) (by nlinarith only [hxl, hpos])
            · exact le_trans (by nlinarith only [hxl, hxh, hpos]) (le_max_right _ _)
      have hy_neg : u.im ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hsq : u.im ^ 2 ≤ (3 / 20 : ℝ) ^ 2 := by nlinarith only [him, hpos]
        have hrx : u.re ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith only [hx_lo, hx_hi]
        linarith only [hu_sq, hsq, hrx]
      refine ⟨i, hxl, hxh, ?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have : (a3Boxes i).ylo ^ 2 < u.im ^ 2 := by
          nlinarith only [hok.2.1, hspec.2.2.1, hy_neg, hlt]
        linarith only [hspec.2.2.2.1, hx2_bnd.1, hu_sq, this]
      · by_contra hgt
        push Not at hgt
        have : u.im ^ 2 < (a3Boxes i).yhi ^ 2 := by
          nlinarith only [hy_neg, hspec.2.2.1, hgt]
        linarith only [hspec.2.2.2.2, hx2_bnd.2, hu_sq, this]

private lemma a3_q4_algSet_of_bounds {W : Fin 3 → ℂ}
    (hq4 : ∀ k : Fin 3, 0 < (W k).re ∧ (W k).im < 0)
    (hsi : 0 < (W 0 + W 1 - W 2).im)
    (hres : (W 0 * W 1).im ^ 2 - (W 0 * W 1).im * (W 0 + W 1 - W 2).re * (W 0 + W 1 - W 2).im +
      (W 0 * W 1).re * (W 0 + W 1 - W 2).im ^ 2 < 0) :
    W ∈ invariantAlgSet3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨hm, _⟩; exact (hq4 0).2.ne hm
  · intro ⟨hm, _⟩; exact (hq4 1).2.ne hm
  · intro τ hτ ⟨hm, _⟩
    have him : ((τ : ℂ) ^ 2 * W 0 + (τ : ℂ) * (W 2 - W 0 - W 1) + W 1).im =
        τ ^ 2 * (W 0).im - τ * (W 0 + W 1 - W 2).im + (W 1).im := by
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, sq]
      ring
    rw [him] at hm
    nlinarith [sq_pos_of_pos hτ, mul_pos hτ hsi, (hq4 0).2, (hq4 1).2]
  · intro r hr hpoly
    have him_eq : r * (W 0 + W 1 - W 2).im + (W 0 * W 1).im = 0 := by
      have hm := congrArg Complex.im hpoly
      rw [Complex.zero_im, kwPoly_im_eq] at hm
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im]
      linarith only [hm]
    have hre_eq : r ^ 2 + (W 0 + W 1 - W 2).re * r + (W 0 * W 1).re = 0 := by
      have hm := congrArg Complex.re hpoly
      rw [Complex.zero_re, kwPoly_re_eq] at hm
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re]
      linarith only [hm]
    have hpi_eq : (W 0 * W 1).im = -r * (W 0 + W 1 - W 2).im := by linarith
    have hres0 : (W 0 * W 1).im ^ 2 -
        (W 0 * W 1).im * (W 0 + W 1 - W 2).re * (W 0 + W 1 - W 2).im +
        (W 0 * W 1).re * (W 0 + W 1 - W 2).im ^ 2 = 0 := by
      rw [hpi_eq]
      calc (-r * (W 0 + W 1 - W 2).im) ^ 2 -
            (-r * (W 0 + W 1 - W 2).im) * (W 0 + W 1 - W 2).re * (W 0 + W 1 - W 2).im +
            (W 0 * W 1).re * (W 0 + W 1 - W 2).im ^ 2
          = (W 0 + W 1 - W 2).im ^ 2 *
              (r ^ 2 + (W 0 + W 1 - W 2).re * r + (W 0 * W 1).re) := by ring
        _ = 0 := by rw [hre_eq, mul_zero]
    linarith

private lemma a3_exp_T3_pair (ucx ucy vx vy : ℝ) :
    a3T3 (((ucx : ℂ) + (ucy : ℂ) * Complex.I) * ((vx : ℂ) + (vy : ℂ) * Complex.I) +
        (1 / 2000 : ℂ) * Complex.I) =
      ((a3TcR ucx ucy vx vy).1 : ℂ) + ((a3TcR ucx ucy vx vy).2 : ℂ) * Complex.I := by
  apply Complex.ext <;>
    · simp only [a3T3, a3TcR, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im, sq]
      ring

private lemma a3_exp_T3_01 (ucx ucy : ℝ) :
    a3T3 (((ucx : ℂ) + (ucy : ℂ) * Complex.I) * (-(1 / 20 : ℂ) * Complex.I) +
        (1 / 1000 : ℂ) * Complex.I) =
      ((a3T01cR ucx ucy).1 : ℂ) + ((a3T01cR ucx ucy).2 : ℂ) * Complex.I := by
  apply Complex.ext <;>
    · simp only [a3T3, a3T01cR, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        sq]
      ring

private lemma a3_T3_eq_poly (z : ℂ) : a3T3 z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  dsimp [a3T3]; ring

private lemma a3_ofReal_add_I_norm_le {a b r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 + b ^ 2 ≤ r ^ 2) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ r := by
  have hsq : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  nlinarith only [h, hr, hsq, norm_nonneg ((a : ℂ) + (b : ℂ) * Complex.I)]

private lemma a3_res_neg_of_interval_bounds
    {sr si pr pi sr_hi si_lo si_hi pr_c pr_e pi_c pi_e : ℝ}
    (hsi_lo_pos : 0 < si_lo) (hsi_lo : si_lo ≤ si) (hsi_hi : si ≤ si_hi)
    (hsr_hi : sr ≤ sr_hi)
    (hpr_hi : pr - pr_c ≤ pr_e) (hpr_neg : pr_c + pr_e < 0)
    (hpi_lo : -pi_e ≤ pi - pi_c) (hpi_hi : pi - pi_c ≤ pi_e)
    (hpi_neg : pi_c + pi_e < 0)
    (hmain_res : (pi_c - pi_e) ^ 2 +
      (-(pi_c - pi_e)) * max sr_hi 0 * si_hi +
      (-(pi_c + pi_e)) * min sr_hi 0 * si_lo +
      (pr_c + pr_e) * si_lo ^ 2 < 0) :
    pi ^ 2 - pi * sr * si + pr * si ^ 2 < 0 := by
  have hpi_upper : pi < 0 := by linarith only [hpi_hi, hpi_neg]
  have h1 : pi ^ 2 ≤ (pi_c - pi_e) ^ 2 := by
    nlinarith only [hpi_lo, hpi_hi, hpi_neg]
  have hpr : pr ≤ pr_c + pr_e := by linarith only [hpr_hi]
  have hsi_sq : si_lo ^ 2 ≤ si ^ 2 := by nlinarith only [hsi_lo_pos, hsi_lo]
  have hpr_si : pr * si ^ 2 ≤ (pr_c + pr_e) * si ^ 2 :=
    mul_le_mul_of_nonneg_right hpr (sq_nonneg si)
  have hpr_si2 : (pr_c + pr_e) * si ^ 2 ≤ (pr_c + pr_e) * si_lo ^ 2 :=
    mul_le_mul_of_nonpos_left hsi_sq hpr_neg.le
  have h2 : pr * si ^ 2 ≤ (pr_c + pr_e) * si_lo ^ 2 := le_trans hpr_si hpr_si2
  have h3 : -pi * sr * si ≤
      (-(pi_c - pi_e)) * max sr_hi 0 * si_hi +
      (-(pi_c + pi_e)) * min sr_hi 0 * si_lo := by
    by_cases hsr0 : 0 ≤ sr_hi
    · rw [max_eq_left hsr0, min_eq_right hsr0, mul_zero, zero_mul, add_zero]
      by_cases hsr_neg : sr ≤ 0
      · have hlhs : (-pi) * sr * si ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hpi_upper]) hsr_neg)
            (by linarith only [hsi_lo_pos, hsi_lo])
        have hrhs : 0 ≤ (-(pi_c - pi_e)) * sr_hi * si_hi :=
          mul_nonneg (mul_nonneg (by linarith only [hpi_lo, hpi_hi, hpi_neg]) hsr0)
            (by linarith only [hsi_lo_pos, hsi_lo, hsi_hi])
        linarith only [hlhs, hrhs]
      · push Not at hsr_neg
        have ha : (-pi) * sr * si ≤ (-(pi_c - pi_e)) * sr_hi * si :=
          mul_le_mul_of_nonneg_right
            (by nlinarith only [hpi_lo, hpi_neg, hpi_upper, hsr_hi, hsr_neg])
            (by linarith only [hsi_lo_pos, hsi_lo])
        have hb : (-(pi_c - pi_e)) * sr_hi * si ≤ (-(pi_c - pi_e)) * sr_hi * si_hi :=
          mul_le_mul_of_nonneg_left hsi_hi
            (mul_nonneg (by linarith only [hpi_lo, hpi_hi, hpi_neg]) hsr0)
        linarith only [ha, hb]
    · push Not at hsr0
      rw [max_eq_right hsr0.le, min_eq_left hsr0.le, mul_zero, zero_mul, zero_add]
      have ha : (-(pi_c + pi_e)) * (-sr_hi) ≤ (-pi) * (-sr) := by
        nlinarith only [hpi_hi, hpi_neg, hsr_hi, hsr0]
      have hb : (-(pi_c + pi_e)) * (-sr_hi) * si_lo ≤ (-pi) * (-sr) * si_lo :=
        mul_le_mul_of_nonneg_right ha hsi_lo_pos.le
      have hc : (-pi) * (-sr) * si_lo ≤ (-pi) * (-sr) * si :=
        mul_le_mul_of_nonneg_left hsi_lo
          (mul_nonneg (by linarith only [hpi_upper]) (by linarith only [hsr_hi, hsr0]))
      linarith only [hb, hc]
  linarith only [h1, h2, h3, hmain_res]

private lemma a3_box_algSet_of_ok (b : A3Box) (hok : a3BoxOk b)
    {δZ : Fin 3 → ℂ} (hδ : ∀ k : Fin 3, ‖δZ k‖ < 1 / 5000)
    {u : ℂ} (hxl : b.xlo ≤ u.re) (hxh : u.re ≤ b.xhi)
    (hyl : b.ylo ≤ u.im) (hyh : u.im ≤ b.yhi) :
    let W := invExpMap3 (fun k => pierceCenterLog k + (1 / 2000 : ℂ) * Complex.I +
      δZ k + u * pierceVLog k)
    W ∈ invariantAlgSet3 ∧ (∀ k : Fin 3, 0 < (W k).re ∧ (W k).im < 0) := by
  intro W
  let ucx := (b.xlo + b.xhi) / 2
  let ucy := (b.ylo + b.yhi) / 2
  let uc : ℂ := (ucx : ℂ) + (ucy : ℂ) * Complex.I
  have hdu_uc : ‖u - uc‖ ≤ b.du := by
    have hns : ‖u - uc‖ ^ 2 ≤ b.du ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (u - uc).re = u.re - ucx := by simp [uc]
      have him_u : (u - uc).im = u.im - ucy := by simp [uc]
      rw [hre, him_u]
      have hx_b : (u.re - ucx) ^ 2 ≤ ((b.xhi - b.xlo) / 2) ^ 2 := by
        have h1 : -((b.xhi - b.xlo) / 2) ≤ u.re - ucx ∧ u.re - ucx ≤ (b.xhi - b.xlo) / 2 := by
          dsimp [ucx]; constructor <;> linarith
        nlinarith [h1.1, h1.2]
      have hy_b : (u.im - ucy) ^ 2 ≤ ((b.yhi - b.ylo) / 2) ^ 2 := by
        have h1 : -((b.yhi - b.ylo) / 2) ≤ u.im - ucy ∧ u.im - ucy ≤ (b.yhi - b.ylo) / 2 := by
          dsimp [ucy]; constructor <;> linarith
        nlinarith [h1.1, h1.2]
      linarith [hok.2.2.2.2.2.2.2.1]
    nlinarith [norm_nonneg (u - uc), hok.2.2.1]
  have huc_norm : ‖uc‖ ≤ 1002 / 1000 := by
    have hns : ‖uc‖ ^ 2 ≤ (1002 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre_uc : uc.re = ucx := by simp [uc]
      have him_uc : uc.im = ucy := by simp [uc]
      rw [hre_uc, him_uc, ← sq, ← sq]
      exact hok.2.2.2.2.2.2.2.2.1
    nlinarith [norm_nonneg uc]
  have hv0_norm : ‖pierceVLog 0‖ ≤ 13 / 25 := by
    have hns : ‖pierceVLog 0‖ ^ 2 ≤ (13 / 25 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pierceVLog, vec3]; norm_num
    nlinarith [norm_nonneg (pierceVLog 0)]
  have hv1_norm : ‖pierceVLog 1‖ ≤ 47 / 100 := by
    have hns : ‖pierceVLog 1‖ ^ 2 ≤ (47 / 100 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pierceVLog, vec3]; norm_num
    nlinarith [norm_nonneg (pierceVLog 1)]
  have hv2_norm : ‖pierceVLog 2‖ ≤ 3 / 25 := by
    have hns : ‖pierceVLog 2‖ ^ 2 ≤ (3 / 25 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pierceVLog, vec3]; norm_num
    nlinarith [norm_nonneg (pierceVLog 2)]
  have hw_fact : ∀ k : Fin 3,
      W k = pierceWitness3 k * Complex.exp ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog k) *
        Complex.exp (δZ k + (u - uc) * pierceVLog k) := by
    intro k
    have h_base : invExpMap3 pierceCenterLog k = pierceWitness3 k :=
      congrFun (invExpMap3_invLogMap3 s61_pierceWitness3_cut) k
    dsimp [W, invExpMap3] at h_base ⊢
    have hsplit : pierceCenterLog k + (1 / 2000 : ℂ) * Complex.I + δZ k + u * pierceVLog k =
        pierceCenterLog k + ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog k) +
          (δZ k + (u - uc) * pierceVLog k) := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_add]
    calc -((Complex.exp (pierceCenterLog k) *
            Complex.exp ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog k)) *
          Complex.exp (δZ k + (u - uc) * pierceVLog k))
        = (-Complex.exp (pierceCenterLog k)) *
            Complex.exp ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog k) *
            Complex.exp (δZ k + (u - uc) * pierceVLog k) := by ring
      _ = _ := by rw [h_base]
  have hprod_fact : W 0 * W 1 =
      (pierceWitness3 0 * pierceWitness3 1) *
        Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) *
        Complex.exp ((δZ 0 + δZ 1) + (u - uc) * (pierceVLog 0 + pierceVLog 1)) := by
    rw [hw_fact 0, hw_fact 1]
    have he1 : Complex.exp ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 0) *
        Complex.exp ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 1) =
        Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have he2 : Complex.exp (δZ 0 + (u - uc) * pierceVLog 0) *
        Complex.exp (δZ 1 + (u - uc) * pierceVLog 1) =
        Complex.exp ((δZ 0 + δZ 1) + (u - uc) * (pierceVLog 0 + pierceVLog 1)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc (pierceWitness3 0 * Complex.exp ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 0) *
            Complex.exp (δZ 0 + (u - uc) * pierceVLog 0)) *
          (pierceWitness3 1 * Complex.exp ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 1) *
            Complex.exp (δZ 1 + (u - uc) * pierceVLog 1))
        = (pierceWitness3 0 * pierceWitness3 1) *
            (Complex.exp ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 0) *
              Complex.exp ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 1)) *
            (Complex.exp (δZ 0 + (u - uc) * pierceVLog 0) *
              Complex.exp (δZ 1 + (u - uc) * pierceVLog 1)) := by ring
      _ = _ := by rw [he1, he2]
  have hwp_norm0 : ‖pierceWitness3 0‖ = 5 := by
    have heq : pierceWitness3 0 = -(-(pierceWitness3 0)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce0]
  have hwp_norm1 : ‖pierceWitness3 1‖ = 5 := by
    have heq : pierceWitness3 1 = -(-(pierceWitness3 1)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce1]
  have hwp_norm2 : ‖pierceWitness3 2‖ ≤ 19 := by
    have heq : pierceWitness3 2 = -(-(pierceWitness3 2)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce2]; norm_num
  have hi2000 : ‖(1 / 2000 : ℂ) * Complex.I‖ = 1 / 2000 := by simp
  have hi1000 : ‖(1 / 1000 : ℂ) * Complex.I‖ = 1 / 1000 := by simp
  have h_err_gen : ∀ {wp zc del : ℂ} {v_ub zc_ub wp_ub t_ub : ℝ},
      ‖wp‖ ≤ wp_ub → 0 ≤ wp_ub →
      ‖zc‖ ≤ zc_ub → zc_ub ≤ 1 →
      ‖del‖ ≤ 1 / 5000 + b.du * v_ub → 1 / 5000 + b.du * v_ub ≤ 1 →
      ‖a3T3 zc‖ ≤ t_ub → 0 ≤ t_ub →
      ‖wp * Complex.exp zc * Complex.exp del - wp * a3T3 zc‖ ≤
        a3ErrK b.du v_ub zc_ub wp_ub t_ub := by
    intro wp zc del v_ub zc_ub wp_ub t_ub hwp hwp0 hzc hzc1 hdel hdel1 htc htc0
    have heb3 := (s61_exp_bound_3 (hzc.trans hzc1)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg zc) hzc 4) (by norm_num))
    rw [← a3_T3_eq_poly zc] at heb3
    have heb1 : ‖Complex.exp del - 1‖ ≤
        (1 / 5000 + b.du * v_ub) + (3 / 4) * (1 / 5000 + b.du * v_ub) ^ 2 :=
      (s61_exp_bound_1 (hdel.trans hdel1)).trans (by
        have h1 : ‖del‖ ^ 2 ≤ (1 / 5000 + b.du * v_ub) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg del) hdel 2
        linarith)
    have hexp_zc : ‖Complex.exp zc‖ ≤ t_ub + zc_ub ^ 4 * (5 / 96) := by
      have hsub : Complex.exp zc = (Complex.exp zc - a3T3 zc) + a3T3 zc := by ring
      rw [hsub]
      calc ‖(Complex.exp zc - a3T3 zc) + a3T3 zc‖
          ≤ ‖Complex.exp zc - a3T3 zc‖ + ‖a3T3 zc‖ := norm_add_le _ _
        _ ≤ zc_ub ^ 4 * (5 / 96) + t_ub := add_le_add heb3 htc
        _ = t_ub + zc_ub ^ 4 * (5 / 96) := add_comm _ _
    have hdiff : wp * Complex.exp zc * Complex.exp del - wp * a3T3 zc =
        wp * ((Complex.exp zc - a3T3 zc) + Complex.exp zc * (Complex.exp del - 1)) := by ring
    rw [hdiff, norm_mul]
    have hinner : ‖(Complex.exp zc - a3T3 zc) + Complex.exp zc * (Complex.exp del - 1)‖ ≤
        zc_ub ^ 4 * (5 / 96) + (t_ub + zc_ub ^ 4 * (5 / 96)) *
          ((1 / 5000 + b.du * v_ub) + (3 / 4) * (1 / 5000 + b.du * v_ub) ^ 2) := by
      refine (norm_add_le _ _).trans (add_le_add heb3 ?_)
      rw [norm_mul]
      exact mul_le_mul hexp_zc heb1 (norm_nonneg _)
        (add_nonneg htc0 (mul_nonneg (pow_nonneg (le_trans (norm_nonneg _) hzc) 4) (by norm_num)))
    exact (mul_le_mul hwp hinner (norm_nonneg _) hwp0).trans_eq rfl
  have hmain := hok.2.2.2.2.2.2.2.2.2.2.1
  dsimp only at hmain
  have hdel_le1 : 1 / 5000 + b.du * (13 / 25) ≤ 1 := hok.2.2.2.2.2.2.2.2.2.1
  have h0_err : ‖W 0 - pierceWitness3 0 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 0)‖ ≤
      a3ErrK b.du (13 / 25) (53 / 100) 5 b.t0_ub := by
    rw [hw_fact 0]
    refine h_err_gen hwp_norm0.le (by norm_num) ?_ (by norm_num) ?_ hdel_le1 ?_ hok.2.2.2.1
    · calc ‖(1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 0‖
          ≤ ‖(1 / 2000 : ℂ) * Complex.I‖ + ‖uc * pierceVLog 0‖ := norm_add_le _ _
        _ = 1 / 2000 + ‖uc‖ * ‖pierceVLog 0‖ := by rw [hi2000, norm_mul]
        _ ≤ 1 / 2000 + (1002 / 1000) * (13 / 25) := by
            have hm := mul_le_mul huc_norm hv0_norm (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 53 / 100 := by norm_num
    · calc ‖δZ 0 + (u - uc) * pierceVLog 0‖ ≤ ‖δZ 0‖ + ‖u - uc‖ * ‖pierceVLog 0‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ 1 / 5000 + b.du * (13 / 25) := by
            have hm := mul_le_mul hdu_uc hv0_norm (norm_nonneg _) hok.2.2.1
            linarith [hδ 0]
    · have htc_eq := a3_exp_T3_pair ucx ucy (1 / 10) (-1 / 2)
      have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) *
            (((1 / 10 : ℝ) : ℂ) + (((-1 / 2 : ℝ) : ℂ)) * Complex.I) +
          (1 / 2000 : ℂ) * Complex.I = (1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 0 := by
        dsimp [uc, pierceVLog, vec3]; push_cast; ring
      rw [← hzv, htc_eq]
      dsimp only [ucx, ucy]
      exact a3_ofReal_add_I_norm_le hok.2.2.2.1 hmain.1
  have h1_err : ‖W 1 - pierceWitness3 1 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 1)‖ ≤
      a3ErrK b.du (47 / 100) (12 / 25) 5 b.t1_ub := by
    rw [hw_fact 1]
    refine h_err_gen hwp_norm1.le (by norm_num) ?_ (by norm_num) ?_ (by linarith [hok.2.2.1]) ?_
      hok.2.2.2.2.1
    · calc ‖(1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 1‖
          ≤ ‖(1 / 2000 : ℂ) * Complex.I‖ + ‖uc * pierceVLog 1‖ := norm_add_le _ _
        _ = 1 / 2000 + ‖uc‖ * ‖pierceVLog 1‖ := by rw [hi2000, norm_mul]
        _ ≤ 1 / 2000 + (1002 / 1000) * (47 / 100) := by
            have hm := mul_le_mul huc_norm hv1_norm (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 12 / 25 := by norm_num
    · calc ‖δZ 1 + (u - uc) * pierceVLog 1‖ ≤ ‖δZ 1‖ + ‖u - uc‖ * ‖pierceVLog 1‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ 1 / 5000 + b.du * (47 / 100) := by
            have hm := mul_le_mul hdu_uc hv1_norm (norm_nonneg _) hok.2.2.1
            linarith [hδ 1]
    · have htc_eq := a3_exp_T3_pair ucx ucy (-1 / 10) (9 / 20)
      have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) *
            ((((-1 / 10 : ℝ) : ℂ)) + (((9 / 20 : ℝ) : ℂ)) * Complex.I) +
          (1 / 2000 : ℂ) * Complex.I = (1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 1 := by
        dsimp [uc, pierceVLog, vec3]; push_cast; ring
      rw [← hzv, htc_eq]
      dsimp only [ucx, ucy]
      exact a3_ofReal_add_I_norm_le hok.2.2.2.2.1 hmain.2.1
  have h2_err : ‖W 2 - pierceWitness3 2 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 2)‖ ≤
      a3ErrK b.du (3 / 25) (13 / 100) 19 b.t2_ub := by
    rw [hw_fact 2]
    refine h_err_gen hwp_norm2 (by norm_num) ?_ (by norm_num) ?_ (by linarith [hok.2.2.1]) ?_
      hok.2.2.2.2.2.1
    · calc ‖(1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 2‖
          ≤ ‖(1 / 2000 : ℂ) * Complex.I‖ + ‖uc * pierceVLog 2‖ := norm_add_le _ _
        _ = 1 / 2000 + ‖uc‖ * ‖pierceVLog 2‖ := by rw [hi2000, norm_mul]
        _ ≤ 1 / 2000 + (1002 / 1000) * (3 / 25) := by
            have hm := mul_le_mul huc_norm hv2_norm (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 13 / 100 := by norm_num
    · calc ‖δZ 2 + (u - uc) * pierceVLog 2‖ ≤ ‖δZ 2‖ + ‖u - uc‖ * ‖pierceVLog 2‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ 1 / 5000 + b.du * (3 / 25) := by
            have hm := mul_le_mul hdu_uc hv2_norm (norm_nonneg _) hok.2.2.1
            linarith [hδ 2]
    · have htc_eq := a3_exp_T3_pair ucx ucy (-1 / 10) (1 / 20)
      have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) *
            ((((-1 / 10 : ℝ) : ℂ)) + (((1 / 20 : ℝ) : ℂ)) * Complex.I) +
          (1 / 2000 : ℂ) * Complex.I = (1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 2 := by
        dsimp [uc, pierceVLog, vec3]; push_cast; ring
      rw [← hzv, htc_eq]
      dsimp only [ucx, ucy]
      exact a3_ofReal_add_I_norm_le hok.2.2.2.2.2.1 hmain.2.2.1
  have hP_err : ‖W 0 * W 1 - (pierceWitness3 0 * pierceWitness3 1) *
      a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))‖ ≤
      a3Err01 b.du b.t01_ub := by
    rw [hprod_fact]
    have hwp01_norm : ‖pierceWitness3 0 * pierceWitness3 1‖ ≤ 25 := by
      rw [norm_mul, hwp_norm0, hwp_norm1]; norm_num
    have hv01_eq : pierceVLog 0 + pierceVLog 1 = -(1 / 20 : ℂ) * Complex.I := by
      simp [pierceVLog, vec3]; ring
    have hv01_n : ‖-(1 / 20 : ℂ) * Complex.I‖ = 1 / 20 := by simp
    have hzc01_norm : ‖(1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)‖ ≤
        52 / 1000 := by
      rw [hv01_eq]
      calc ‖(1 / 1000 : ℂ) * Complex.I + uc * (-(1 / 20 : ℂ) * Complex.I)‖
          ≤ ‖(1 / 1000 : ℂ) * Complex.I‖ + ‖uc * (-(1 / 20 : ℂ) * Complex.I)‖ := norm_add_le _ _
        _ = 1 / 1000 + ‖uc‖ * (1 / 20) := by rw [hi1000, norm_mul, hv01_n]
        _ ≤ 1 / 1000 + (1002 / 1000) * (1 / 20) := by linarith [huc_norm]
        _ ≤ 52 / 1000 := by norm_num
    have hdel01_norm : ‖(δZ 0 + δZ 1) + (u - uc) * (pierceVLog 0 + pierceVLog 1)‖ ≤
        2 / 5000 + b.du * (1 / 20) := by
      rw [hv01_eq]
      calc ‖(δZ 0 + δZ 1) + (u - uc) * (-(1 / 20 : ℂ) * Complex.I)‖
          ≤ ‖δZ 0‖ + ‖δZ 1‖ + ‖u - uc‖ * ‖-(1 / 20 : ℂ) * Complex.I‖ := by
            have t1 := norm_add_le (δZ 0 + δZ 1) ((u - uc) * (-(1 / 20 : ℂ) * Complex.I))
            have t2 := norm_add_le (δZ 0) (δZ 1)
            rw [norm_mul] at t1
            linarith
        _ ≤ 1 / 5000 + 1 / 5000 + b.du * (1 / 20) := by
            have hm := mul_le_mul_of_nonneg_right hdu_uc (by norm_num : (0 : ℝ) ≤ 1 / 20)
            rw [hv01_n]
            linarith [hδ 0, hδ 1]
        _ = 2 / 5000 + b.du * (1 / 20) := by ring
    have ht01_bnd : ‖a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))‖ ≤
        b.t01_ub := by
      rw [hv01_eq]
      have htc_eq := a3_exp_T3_01 ucx ucy
      have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) * (-(1 / 20 : ℂ) * Complex.I) +
          (1 / 1000 : ℂ) * Complex.I =
          (1 / 1000 : ℂ) * Complex.I + uc * (-(1 / 20 : ℂ) * Complex.I) := by
        dsimp [uc]; ring
      rw [← hzv, htc_eq]
      dsimp only [ucx, ucy]
      exact a3_ofReal_add_I_norm_le hok.2.2.2.2.2.2.1 hmain.2.2.2.1
    have heb3 := (s61_exp_bound_3 (hzc01_norm.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzc01_norm 4) (by norm_num))
    rw [← a3_T3_eq_poly _] at heb3
    have heb1 : ‖Complex.exp ((δZ 0 + δZ 1) + (u - uc) * (pierceVLog 0 + pierceVLog 1)) - 1‖ ≤
        (2 / 5000 + b.du * (1 / 20)) + (3 / 4) * (2 / 5000 + b.du * (1 / 20)) ^ 2 :=
      (s61_exp_bound_1 (hdel01_norm.trans (by linarith [hdel_le1]))).trans (by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hdel01_norm 2
        linarith)
    have hexp_zc : ‖Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))‖ ≤
        b.t01_ub + (52 / 1000 : ℝ) ^ 4 * (5 / 96) := by
      have hsub : Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) =
          (Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) -
            a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))) +
          a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) := by ring
      rw [hsub]
      calc ‖(Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) -
            a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))) +
            a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))‖
          ≤ ‖Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) -
            a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))‖ +
            ‖a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))‖ :=
            norm_add_le _ _
        _ ≤ (52 / 1000 : ℝ) ^ 4 * (5 / 96) + b.t01_ub := add_le_add heb3 ht01_bnd
        _ = b.t01_ub + (52 / 1000 : ℝ) ^ 4 * (5 / 96) := add_comm _ _
    have hdiff : (pierceWitness3 0 * pierceWitness3 1) *
          Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) *
          Complex.exp ((δZ 0 + δZ 1) + (u - uc) * (pierceVLog 0 + pierceVLog 1)) -
        (pierceWitness3 0 * pierceWitness3 1) *
          a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) =
        (pierceWitness3 0 * pierceWitness3 1) *
          ((Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) -
            a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))) +
          Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) *
            (Complex.exp ((δZ 0 + δZ 1) + (u - uc) * (pierceVLog 0 + pierceVLog 1)) - 1)) := by ring
    rw [hdiff, norm_mul]
    have hinner : ‖(Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) -
            a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))) +
          Complex.exp ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1)) *
            (Complex.exp ((δZ 0 + δZ 1) + (u - uc) * (pierceVLog 0 + pierceVLog 1)) - 1)‖ ≤
        (52 / 1000 : ℝ) ^ 4 * (5 / 96) + (b.t01_ub + (52 / 1000 : ℝ) ^ 4 * (5 / 96)) *
          ((2 / 5000 + b.du * (1 / 20)) + (3 / 4) * (2 / 5000 + b.du * (1 / 20)) ^ 2) := by
      refine (norm_add_le _ _).trans (add_le_add heb3 ?_)
      rw [norm_mul]
      exact mul_le_mul hexp_zc heb1 (norm_nonneg _)
        (add_nonneg hok.2.2.2.2.2.2.1 (by norm_num))
    exact (mul_le_mul hwp01_norm hinner (norm_nonneg _) (by norm_num)).trans_eq rfl
  have hwc0_re : (pierceWitness3 0 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 0)).re =
      (a3CmulR (3, -4) (a3TcR ucx ucy (1 / 10) (-1 / 2))).1 := by
    have h1 := a3_exp_T3_pair ucx ucy (1 / 10) (-1 / 2)
    have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) *
          (((1 / 10 : ℝ) : ℂ) + (((-1 / 2 : ℝ) : ℂ)) * Complex.I) +
        (1 / 2000 : ℂ) * Complex.I = (1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 0 := by
      dsimp [uc, pierceVLog, vec3]; push_cast; ring
    rw [← hzv, h1]
    simp [pierceWitness3, vec3, a3CmulR, Complex.mul_re]
  have hwc0_im : (pierceWitness3 0 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 0)).im =
      (a3CmulR (3, -4) (a3TcR ucx ucy (1 / 10) (-1 / 2))).2 := by
    have h1 := a3_exp_T3_pair ucx ucy (1 / 10) (-1 / 2)
    have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) *
          (((1 / 10 : ℝ) : ℂ) + (((-1 / 2 : ℝ) : ℂ)) * Complex.I) +
        (1 / 2000 : ℂ) * Complex.I = (1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 0 := by
      dsimp [uc, pierceVLog, vec3]; push_cast; ring
    rw [← hzv, h1]
    simp [pierceWitness3, vec3, a3CmulR, Complex.mul_im]
  have hwc1_re : (pierceWitness3 1 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 1)).re =
      (a3CmulR (3, -4) (a3TcR ucx ucy (-1 / 10) (9 / 20))).1 := by
    have h1 := a3_exp_T3_pair ucx ucy (-1 / 10) (9 / 20)
    have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) *
          ((((-1 / 10 : ℝ) : ℂ)) + (((9 / 20 : ℝ) : ℂ)) * Complex.I) +
        (1 / 2000 : ℂ) * Complex.I = (1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 1 := by
      dsimp [uc, pierceVLog, vec3]; push_cast; ring
    rw [← hzv, h1]
    simp [pierceWitness3, vec3, a3CmulR, Complex.mul_re]
  have hwc1_im : (pierceWitness3 1 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 1)).im =
      (a3CmulR (3, -4) (a3TcR ucx ucy (-1 / 10) (9 / 20))).2 := by
    have h1 := a3_exp_T3_pair ucx ucy (-1 / 10) (9 / 20)
    have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) *
          ((((-1 / 10 : ℝ) : ℂ)) + (((9 / 20 : ℝ) : ℂ)) * Complex.I) +
        (1 / 2000 : ℂ) * Complex.I = (1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 1 := by
      dsimp [uc, pierceVLog, vec3]; push_cast; ring
    rw [← hzv, h1]
    simp [pierceWitness3, vec3, a3CmulR, Complex.mul_im]
  have hwc2_re : (pierceWitness3 2 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 2)).re =
      (a3CmulR (329 / 60, -18) (a3TcR ucx ucy (-1 / 10) (1 / 20))).1 := by
    have h1 := a3_exp_T3_pair ucx ucy (-1 / 10) (1 / 20)
    have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) *
          ((((-1 / 10 : ℝ) : ℂ)) + (((1 / 20 : ℝ) : ℂ)) * Complex.I) +
        (1 / 2000 : ℂ) * Complex.I = (1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 2 := by
      dsimp [uc, pierceVLog, vec3]; push_cast; ring
    rw [← hzv, h1]
    simp [pierceWitness3, vec3, a3CmulR, Complex.mul_re]
  have hwc2_im : (pierceWitness3 2 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 2)).im =
      (a3CmulR (329 / 60, -18) (a3TcR ucx ucy (-1 / 10) (1 / 20))).2 := by
    have h1 := a3_exp_T3_pair ucx ucy (-1 / 10) (1 / 20)
    have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) *
          ((((-1 / 10 : ℝ) : ℂ)) + (((1 / 20 : ℝ) : ℂ)) * Complex.I) +
        (1 / 2000 : ℂ) * Complex.I = (1 / 2000 : ℂ) * Complex.I + uc * pierceVLog 2 := by
      dsimp [uc, pierceVLog, vec3]; push_cast; ring
    rw [← hzv, h1]
    simp [pierceWitness3, vec3, a3CmulR, Complex.mul_im]
  have hpc_re : ((pierceWitness3 0 * pierceWitness3 1) *
      a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))).re =
      (a3CmulR (-7, -24) (a3T01cR ucx ucy)).1 := by
    have h1 := a3_exp_T3_01 ucx ucy
    have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) * (-(1 / 20 : ℂ) * Complex.I) +
        (1 / 1000 : ℂ) * Complex.I =
        (1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1) := by
      simp [uc, pierceVLog, vec3]; ring
    rw [← hzv, h1]
    simp [pierceWitness3, vec3, a3CmulR, Complex.mul_re]; ring
  have hpc_im : ((pierceWitness3 0 * pierceWitness3 1) *
      a3T3 ((1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1))).im =
      (a3CmulR (-7, -24) (a3T01cR ucx ucy)).2 := by
    have h1 := a3_exp_T3_01 ucx ucy
    have hzv : ((ucx : ℂ) + (ucy : ℂ) * Complex.I) * (-(1 / 20 : ℂ) * Complex.I) +
        (1 / 1000 : ℂ) * Complex.I =
        (1 / 1000 : ℂ) * Complex.I + uc * (pierceVLog 0 + pierceVLog 1) := by
      simp [uc, pierceVLog, vec3]; ring
    rw [← hzv, h1]
    simp [pierceWitness3, vec3, a3CmulR, Complex.mul_im]; ring
  have hW0_r := abs_le.mp ((Complex.abs_re_le_norm _).trans h0_err)
  have hW0_i := abs_le.mp ((Complex.abs_im_le_norm _).trans h0_err)
  have hW1_r := abs_le.mp ((Complex.abs_re_le_norm _).trans h1_err)
  have hW1_i := abs_le.mp ((Complex.abs_im_le_norm _).trans h1_err)
  have hW2_r := abs_le.mp ((Complex.abs_re_le_norm _).trans h2_err)
  have hW2_i := abs_le.mp ((Complex.abs_im_le_norm _).trans h2_err)
  have hP_r := abs_le.mp ((Complex.abs_re_le_norm _).trans hP_err)
  have hP_i := abs_le.mp ((Complex.abs_im_le_norm _).trans hP_err)
  simp only [Complex.sub_re, Complex.sub_im] at hW0_r hW0_i hW1_r hW1_i hW2_r hW2_i hP_r hP_i
  rw [hwc0_re] at hW0_r; rw [hwc0_im] at hW0_i
  rw [hwc1_re] at hW1_r; rw [hwc1_im] at hW1_i
  rw [hwc2_re] at hW2_r; rw [hwc2_im] at hW2_i
  rw [hpc_re] at hP_r; rw [hpc_im] at hP_i
  dsimp only [ucx, ucy] at hW0_r hW0_i hW1_r hW1_i hW2_r hW2_i hP_r hP_i
  have hq4 : ∀ k : Fin 3, 0 < (W k).re ∧ (W k).im < 0 := by
    intro k
    rcases s61_fin3_cases k with rfl | rfl | rfl
    · exact ⟨by linarith only [hW0_r.1, hmain.2.2.2.2.1],
        by linarith only [hW0_i.2, hmain.2.2.2.2.2.1]⟩
    · exact ⟨by linarith only [hW1_r.1, hmain.2.2.2.2.2.2.1],
        by linarith only [hW1_i.2, hmain.2.2.2.2.2.2.2.1]⟩
    · exact ⟨by linarith only [hW2_r.1, hmain.2.2.2.2.2.2.2.2.1],
        by linarith only [hW2_i.2, hmain.2.2.2.2.2.2.2.2.2.1]⟩
  have hsi_bnd : (a3CmulR (3, -4) (a3TcR ucx ucy (1 / 10) (-1 / 2))).2 +
      (a3CmulR (3, -4) (a3TcR ucx ucy (-1 / 10) (9 / 20))).2 -
      (a3CmulR (329 / 60, -18) (a3TcR ucx ucy (-1 / 10) (1 / 20))).2 -
      (a3ErrK b.du (13 / 25) (53 / 100) 5 b.t0_ub + a3ErrK b.du (47 / 100) (12 / 25) 5 b.t1_ub +
        a3ErrK b.du (3 / 25) (13 / 100) 19 b.t2_ub) ≤ (W 0 + W 1 - W 2).im ∧
      (W 0 + W 1 - W 2).im ≤
      (a3CmulR (3, -4) (a3TcR ucx ucy (1 / 10) (-1 / 2))).2 +
      (a3CmulR (3, -4) (a3TcR ucx ucy (-1 / 10) (9 / 20))).2 -
      (a3CmulR (329 / 60, -18) (a3TcR ucx ucy (-1 / 10) (1 / 20))).2 +
      (a3ErrK b.du (13 / 25) (53 / 100) 5 b.t0_ub + a3ErrK b.du (47 / 100) (12 / 25) 5 b.t1_ub +
        a3ErrK b.du (3 / 25) (13 / 100) 19 b.t2_ub) := by
    rw [Complex.sub_im, Complex.add_im]
    constructor <;> linarith only [hW0_i.1, hW0_i.2, hW1_i.1, hW1_i.2, hW2_i.1, hW2_i.2]
  have hsr_ub : (W 0 + W 1 - W 2).re ≤
      (a3CmulR (3, -4) (a3TcR ucx ucy (1 / 10) (-1 / 2))).1 +
      (a3CmulR (3, -4) (a3TcR ucx ucy (-1 / 10) (9 / 20))).1 -
      (a3CmulR (329 / 60, -18) (a3TcR ucx ucy (-1 / 10) (1 / 20))).1 +
      (a3ErrK b.du (13 / 25) (53 / 100) 5 b.t0_ub + a3ErrK b.du (47 / 100) (12 / 25) 5 b.t1_ub +
        a3ErrK b.du (3 / 25) (13 / 100) 19 b.t2_ub) := by
    rw [Complex.sub_re, Complex.add_re]
    linarith only [hW0_r.2, hW1_r.2, hW2_r.1]
  dsimp only [ucx, ucy] at hsi_bnd hsr_ub hP_r hP_i
  have hsi_pos : 0 < (W 0 + W 1 - W 2).im :=
    lt_of_lt_of_le hmain.2.2.2.2.2.2.2.2.2.2.1 hsi_bnd.1
  exact ⟨a3_q4_algSet_of_bounds hq4 hsi_pos
    (a3_res_neg_of_interval_bounds
      hmain.2.2.2.2.2.2.2.2.2.2.1 hsi_bnd.1 hsi_bnd.2 hsr_ub
      hP_r.2 hmain.2.2.2.2.2.2.2.2.2.2.2.1
      hP_i.1 hP_i.2 hmain.2.2.2.2.2.2.2.2.2.2.2.2.1
      hmain.2.2.2.2.2.2.2.2.2.2.2.2.2), hq4⟩

private lemma a3_arc_pt_mem_algSet {δZ : Fin 3 → ℂ} (hδ : ∀ k : Fin 3, ‖δZ k‖ < 1 / 5000)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) (him : u.im ≤ 3 / 20) :
    let W := invExpMap3 (fun k => pierceCenterLog k + (1 / 2000 : ℂ) * Complex.I +
      δZ k + u * pierceVLog k)
    W ∈ invariantAlgSet3 ∧ (∀ k : Fin 3, 0 < (W k).re ∧ (W k).im < 0) := by
  obtain ⟨i, hxl, hxh, hyl, hyh⟩ := a3_covers_arc hu him
  exact a3_box_algSet_of_ok (a3Boxes i) (a3Boxes_all_ok i) hδ hxl hxh hyl hyh

private lemma a3_anchor_mem_invariantTube11D3 :
    vec3 (3 - 4 * Complex.I) (3 - 4 * Complex.I) (12 - 16 * Complex.I) ∈ invariantTube11D3 := by
  refine ⟨2 - Complex.I, 2 - Complex.I, 2 - Complex.I, 2 - Complex.I, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · apply Complex.ext <;> simp [vec3] <;> ring
  · apply Complex.ext <;> simp [vec3] <;> ring
  · apply Complex.ext <;> simp [vec3] <;> ring

private lemma a3_negI_err_helper {wp zc dz : ℂ} {wp_ub zc_ub err : ℝ}
    (hwp : ‖wp‖ ≤ wp_ub) (hwp0 : 0 ≤ wp_ub) (hzc : ‖zc‖ ≤ zc_ub) (hzc1 : zc_ub ≤ 1)
    (hdz : ‖dz‖ ≤ 1 / 5000)
    (herr : wp_ub * (zc_ub ^ 4 * (5 / 96) + (‖a3T3 zc‖ + zc_ub ^ 4 * (5 / 96)) *
      (1 / 5000 + (3 / 4) * (1 / 5000 : ℝ) ^ 2)) ≤ err) :
    ‖wp * Complex.exp zc * Complex.exp dz - wp * a3T3 zc‖ ≤ err := by
  have heb3 := (s61_exp_bound_3 (hzc.trans hzc1)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg zc) hzc 4) (by norm_num))
  rw [← a3_T3_eq_poly zc] at heb3
  have heb1 : ‖Complex.exp dz - 1‖ ≤ 1 / 5000 + (3 / 4) * (1 / 5000 : ℝ) ^ 2 :=
    (s61_exp_bound_1 (hdz.trans (by norm_num))).trans (by
      have h1 : ‖dz‖ ^ 2 ≤ (1 / 5000 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg dz) hdz 2
      linarith)
  have hexp_zc : ‖Complex.exp zc‖ ≤ ‖a3T3 zc‖ + zc_ub ^ 4 * (5 / 96) := by
    have hsub : Complex.exp zc = (Complex.exp zc - a3T3 zc) + a3T3 zc := by ring
    rw [hsub]
    calc ‖(Complex.exp zc - a3T3 zc) + a3T3 zc‖
        ≤ ‖Complex.exp zc - a3T3 zc‖ + ‖a3T3 zc‖ := norm_add_le _ _
      _ ≤ zc_ub ^ 4 * (5 / 96) + ‖a3T3 zc‖ := add_le_add heb3 le_rfl
      _ = ‖a3T3 zc‖ + zc_ub ^ 4 * (5 / 96) := add_comm _ _
  have hdiff : wp * Complex.exp zc * Complex.exp dz - wp * a3T3 zc =
      wp * ((Complex.exp zc - a3T3 zc) + Complex.exp zc * (Complex.exp dz - 1)) := by ring
  rw [hdiff, norm_mul]
  have hinner : ‖(Complex.exp zc - a3T3 zc) + Complex.exp zc * (Complex.exp dz - 1)‖ ≤
      zc_ub ^ 4 * (5 / 96) + (‖a3T3 zc‖ + zc_ub ^ 4 * (5 / 96)) *
        (1 / 5000 + (3 / 4) * (1 / 5000 : ℝ) ^ 2) := by
    refine (norm_add_le _ _).trans (add_le_add heb3 ?_)
    rw [norm_mul]
    exact mul_le_mul hexp_zc heb1 (norm_nonneg _)
      (add_nonneg (norm_nonneg _)
        (mul_nonneg (pow_nonneg (le_trans (norm_nonneg _) hzc) 4) (by norm_num)))
  exact (mul_le_mul hwp hinner (norm_nonneg _) hwp0).trans herr

private lemma a3_anchor_seg_of_W0_bounds {W0 : Fin 3 → ℂ}
    (hw0r : 152 / 100 ≤ (W0 0).re ∧ (W0 0).re ≤ 160 / 100)
    (hw0i : -263 / 100 ≤ (W0 0).im ∧ (W0 0).im ≤ -255 / 100)
    (hw1r : 526 / 100 ≤ (W0 1).re ∧ (W0 1).re ≤ 534 / 100)
    (hw1i : -581 / 100 ≤ (W0 1).im ∧ (W0 1).im ≤ -573 / 100)
    (hw2r : 760 / 100 ≤ (W0 2).re ∧ (W0 2).re ≤ 767 / 100)
    (hw2i : -1829 / 100 ≤ (W0 2).im ∧ (W0 2).im ≤ -1821 / 100)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) • W0 + s • vec3 (3 - 4 * Complex.I) (3 - 4 * Complex.I) (12 - 16 * Complex.I) ∈
      invariantAlgSet3 := by
  let Wa : Fin 3 → ℂ := vec3 (3 - 4 * Complex.I) (3 - 4 * Complex.I) (12 - 16 * Complex.I)
  set Q := (1 - s) • W0 + s • Wa
  have hQ_re : ∀ k, (Q k).re = (1 - s) * (W0 k).re + s * (Wa k).re := fun k => by simp [Q]
  have hQ_im : ∀ k, (Q k).im = (1 - s) * (W0 k).im + s * (Wa k).im := fun k => by simp [Q]
  have hWa_q4 : (Wa 0).re = 3 ∧ (Wa 0).im = -4 ∧ (Wa 1).re = 3 ∧ (Wa 1).im = -4 ∧
      (Wa 2).re = 12 ∧ (Wa 2).im = -16 := by simp [Wa]
  have hq4 : ∀ k : Fin 3, 0 < (Q k).re ∧ (Q k).im < 0 := by
    intro k
    rw [hQ_re, hQ_im]
    rcases s61_fin3_cases k with rfl | rfl | rfl
    · exact ⟨by nlinarith only [hs.1, hs.2, hw0r.1, hWa_q4.1],
        by nlinarith only [hs.1, hs.2, hw0i.2, hWa_q4.2.1]⟩
    · exact ⟨by nlinarith only [hs.1, hs.2, hw1r.1, hWa_q4.2.2.1],
        by nlinarith only [hs.1, hs.2, hw1i.2, hWa_q4.2.2.2.1]⟩
    · exact ⟨by nlinarith only [hs.1, hs.2, hw2r.1, hWa_q4.2.2.2.2.1],
        by nlinarith only [hs.1, hs.2, hw2i.2, hWa_q4.2.2.2.2.2]⟩
  have hSre_eq : (Q 0 + Q 1 - Q 2).re =
      (1 - s) * ((W0 0).re + (W0 1).re - (W0 2).re) + s * (-6) := by
    rw [Complex.sub_re, Complex.add_re, hQ_re 0, hQ_re 1, hQ_re 2,
      hWa_q4.1, hWa_q4.2.2.1, hWa_q4.2.2.2.2.1]; ring
  have hSim_eq : (Q 0 + Q 1 - Q 2).im =
      (1 - s) * ((W0 0).im + (W0 1).im - (W0 2).im) + s * 8 := by
    rw [Complex.sub_im, Complex.add_im, hQ_im 0, hQ_im 1, hQ_im 2,
      hWa_q4.2.1, hWa_q4.2.2.2.1, hWa_q4.2.2.2.2.2]; ring
  have hPre_eq : (Q 0 * Q 1).re = (1 - s) ^ 2 * (W0 0 * W0 1).re +
      s * (1 - s) * (W0 0 * Wa 1 + Wa 0 * W0 1).re + s ^ 2 * (-7) := by
    rw [Complex.mul_re, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
      hQ_re 0, hQ_re 1, hQ_im 0, hQ_im 1, hWa_q4.1, hWa_q4.2.1, hWa_q4.2.2.1, hWa_q4.2.2.2.1]
    ring
  have hPim_eq : (Q 0 * Q 1).im = (1 - s) ^ 2 * (W0 0 * W0 1).im +
      s * (1 - s) * (W0 0 * Wa 1 + Wa 0 * W0 1).im + s ^ 2 * (-24) := by
    rw [Complex.mul_im, Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.mul_im,
      hQ_re 0, hQ_re 1, hQ_im 0, hQ_im 1, hWa_q4.1, hWa_q4.2.1, hWa_q4.2.2.1, hWa_q4.2.2.2.1]
    ring
  have hP0_r : (W0 0 * W0 1).re ≤ -6 := by
    rw [Complex.mul_re]
    nlinarith only [hw0r.1, hw0r.2, hw1r.1, hw1r.2, hw0i.1, hw0i.2, hw1i.1, hw1i.2]
  have hP0_i : -234 / 10 ≤ (W0 0 * W0 1).im ∧ (W0 0 * W0 1).im ≤ -221 / 10 := by
    rw [Complex.mul_im]; constructor <;>
      nlinarith only [hw0r.1, hw0r.2, hw1r.1, hw1r.2, hw0i.1, hw0i.2, hw1i.1, hw1i.2]
  have hPm_r : (W0 0 * Wa 1 + Wa 0 * W0 1).re ≤ -12 := by
    rw [Complex.add_re, Complex.mul_re, Complex.mul_re, hWa_q4.1, hWa_q4.2.1, hWa_q4.2.2.1,
      hWa_q4.2.2.2.1]
    linarith only [hw0r.2, hw1r.2, hw0i.2, hw1i.2]
  have hPm_i : -532 / 10 ≤ (W0 0 * Wa 1 + Wa 0 * W0 1).im ∧
      (W0 0 * Wa 1 + Wa 0 * W0 1).im ≤ -519 / 10 := by
    rw [Complex.add_im, Complex.mul_im, Complex.mul_im, hWa_q4.1, hWa_q4.2.1, hWa_q4.2.2.1,
      hWa_q4.2.2.2.1]
    constructor <;> linarith only [hw0r.1, hw0r.2, hw1r.1, hw1r.2, hw0i.1, hw0i.2, hw1i.1, hw1i.2]
  have hS0_r : (W0 0).re + (W0 1).re - (W0 2).re ≤ -66 / 100 := by
    linarith only [hw0r.2, hw1r.2, hw2r.1]
  have hS0_i : 977 / 100 ≤ (W0 0).im + (W0 1).im - (W0 2).im := by
    linarith only [hw0i.1, hw1i.1, hw2i.2]
  have hQ_pr : (Q 0 * Q 1).re ≤ -6 := by
    rw [hPre_eq]
    have hs1 : 0 ≤ (1 - s) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
    have h1 : (1 - s) ^ 2 * (W0 0 * W0 1).re ≤ (1 - s) ^ 2 * (-6) :=
      mul_le_mul_of_nonneg_left hP0_r hs1
    have h2 : s * (1 - s) * (W0 0 * Wa 1 + Wa 0 * W0 1).re ≤ s * (1 - s) * (-12) :=
      mul_le_mul_of_nonneg_left hPm_r hs2
    nlinarith only [h1, h2, sq_nonneg s]
  have hQ_pi_hi : (Q 0 * Q 1).im ≤ -22 := by
    rw [hPim_eq]
    have hs1 : 0 ≤ (1 - s) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
    have h1 : (1 - s) ^ 2 * (W0 0 * W0 1).im ≤ (1 - s) ^ 2 * (-221 / 10) :=
      mul_le_mul_of_nonneg_left hP0_i.2 hs1
    have h2 : s * (1 - s) * (W0 0 * Wa 1 + Wa 0 * W0 1).im ≤ s * (1 - s) * (-519 / 10) :=
      mul_le_mul_of_nonneg_left hPm_i.2 hs2
    have hcomb : (1 - s) ^ 2 * (-221 / 10) + s * (1 - s) * (-519 / 10) + s ^ 2 * (-24) =
        -22 - (1 / 10) * (1 - s) ^ 2 - (79 / 10) * (s * (1 - s)) - 2 * s ^ 2 := by ring
    linarith only [h1, h2, hcomb, hs1, hs2, sq_nonneg s]
  have hQ_si : 8 ≤ (Q 0 + Q 1 - Q 2).im := by
    rw [hSim_eq]
    have h1 : (1 - s) * (977 / 100) ≤ (1 - s) * ((W0 0).im + (W0 1).im - (W0 2).im) :=
      mul_le_mul_of_nonneg_left hS0_i (sub_nonneg.mpr hs.2)
    linarith only [h1, hs.2]
  have hsr_ub_q : (Q 0 + Q 1 - Q 2).re ≤ (1 - s) * (-66 / 100) + s * (-6) := by
    rw [hSre_eq]
    have h1 : (1 - s) * ((W0 0).re + (W0 1).re - (W0 2).re) ≤ (1 - s) * (-66 / 100) :=
      mul_le_mul_of_nonneg_left hS0_r (sub_nonneg.mpr hs.2)
    linarith only [h1]
  have hsi_lb_q : (1 - s) * (977 / 100) + s * 8 ≤ (Q 0 + Q 1 - Q 2).im := by
    rw [hSim_eq]
    have h1 : (1 - s) * (977 / 100) ≤ (1 - s) * ((W0 0).im + (W0 1).im - (W0 2).im) :=
      mul_le_mul_of_nonneg_left hS0_i (sub_nonneg.mpr hs.2)
    linarith only [h1]
  have hpi_lb_q : (1 - s) ^ 2 * (-234 / 10) + s * (1 - s) * (-532 / 10) + s ^ 2 * (-24) ≤
      (Q 0 * Q 1).im := by
    rw [hPim_eq]
    have hs1 : 0 ≤ (1 - s) ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
    have h1 := mul_le_mul_of_nonneg_left hP0_i.1 hs1
    have h2 := mul_le_mul_of_nonneg_left hPm_i.1 hs2
    linarith only [h1, h2]
  refine a3_q4_algSet_of_bounds hq4 (by linarith only [hQ_si]) ?_
  set sr := (Q 0 + Q 1 - Q 2).re
  set si := (Q 0 + Q 1 - Q 2).im
  set pr := (Q 0 * Q 1).re
  set pi := (Q 0 * Q 1).im
  have hsr_ub : sr ≤ (1 - s) * (-66 / 100) + s * (-6) := hsr_ub_q
  have hsi_lb : (1 - s) * (977 / 100) + s * 8 ≤ si := hsi_lb_q
  have hpi_lb : (1 - s) ^ 2 * (-234 / 10) + s * (1 - s) * (-532 / 10) + s ^ 2 * (-24) ≤ pi :=
    hpi_lb_q
  by_cases hs1 : s ≤ 3 / 10
  · have hpi_m : -248 / 10 ≤ pi := by
      have hp :
          (1 - s) ^ 2 * (-234 / 10) + s * (1 - s) * (-532 / 10) + s ^ 2 * (-24) ≥
            -248 / 10 := by
        nlinarith only [sq_nonneg (s - 3 / 10), hs.1, hs1]
      linarith only [hp, hpi_lb]
    have hsr_m : sr ≤ -66 / 100 := by linarith only [hsr_ub, hs.1]
    have hsi_m : 91 / 10 ≤ si := by linarith only [hsi_lb, hs1]
    have h1 : pi ^ 2 ≤ (248 / 10 : ℝ) ^ 2 := by nlinarith only [hpi_m, hQ_pi_hi]
    have h2 : -pi * sr * si ≤ -22 * (66 / 100) * (91 / 10) := by
      have hp1 : 22 ≤ -pi := by linarith only [hQ_pi_hi]
      have hs1' : 66 / 100 ≤ -sr := by linarith only [hsr_m]
      have hps : 22 * (66 / 100) ≤ (-pi) * (-sr) := by nlinarith only [hp1, hs1']
      nlinarith only [hps, hsi_m]
    have h3 : pr * si ^ 2 ≤ -6 * (91 / 10 : ℝ) ^ 2 := by nlinarith only [hQ_pr, hsi_m]
    linarith only [h1, h2, h3]
  · push Not at hs1
    by_cases hs2 : s ≤ 3 / 5
    · have hpi_m : -252 / 10 ≤ pi := by
        have hp :
            (1 - s) ^ 2 * (-234 / 10) + s * (1 - s) * (-532 / 10) + s ^ 2 * (-24) ≥
              -252 / 10 := by
          nlinarith only [sq_nonneg (s - 1 / 2), hs.1, hs.2]
        linarith only [hp, hpi_lb]
      have hsr_m : sr ≤ -22 / 10 := by linarith only [hsr_ub, hs1]
      have hsi_m : 86 / 10 ≤ si := by linarith only [hsi_lb, hs2]
      have h1 : pi ^ 2 ≤ (252 / 10 : ℝ) ^ 2 := by nlinarith only [hpi_m, hQ_pi_hi]
      have h2 : -pi * sr * si ≤ -22 * (22 / 10) * (86 / 10) := by
        have hp1 : 22 ≤ -pi := by linarith only [hQ_pi_hi]
        have hs1' : 22 / 10 ≤ -sr := by linarith only [hsr_m]
        have hps : 22 * (22 / 10) ≤ (-pi) * (-sr) := by nlinarith only [hp1, hs1']
        nlinarith only [hps, hsi_m]
      have h3 : pr * si ^ 2 ≤ -6 * (86 / 10 : ℝ) ^ 2 := by nlinarith only [hQ_pr, hsi_m]
      linarith only [h1, h2, h3]
    · push Not at hs2
      have hpi_m : -252 / 10 ≤ pi := by
        have hp :
            (1 - s) ^ 2 * (-234 / 10) + s * (1 - s) * (-532 / 10) + s ^ 2 * (-24) ≥
              -252 / 10 := by
          nlinarith only [sq_nonneg (s - 1 / 2), hs.1, hs.2]
        linarith only [hp, hpi_lb]
      have hsr_m : sr ≤ -38 / 10 := by linarith only [hsr_ub, hs2]
      have h1 : pi ^ 2 ≤ (252 / 10 : ℝ) ^ 2 := by nlinarith only [hpi_m, hQ_pi_hi]
      have h2 : -pi * sr * si ≤ -22 * (38 / 10) * 8 := by
        have hp1 : 22 ≤ -pi := by linarith only [hQ_pi_hi]
        have hs1' : 38 / 10 ≤ -sr := by linarith only [hsr_m]
        have hps : 22 * (38 / 10) ≤ (-pi) * (-sr) := by nlinarith only [hp1, hs1']
        nlinarith only [hps, hQ_si]
      have h3 : pr * si ^ 2 ≤ -6 * (8 : ℝ) ^ 2 := by nlinarith only [hQ_pr, hQ_si]
      linarith only [h1, h2, h3]

private lemma a3_negI_to_anchor_mem_algSet {δZ : Fin 3 → ℂ}
    (hδ : ∀ k : Fin 3, ‖δZ k‖ < 1 / 5000) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    let W0 := invExpMap3 (fun k => pierceCenterLog k + (1 / 2000 : ℂ) * Complex.I +
      δZ k + (-Complex.I) * pierceVLog k)
    let Wa := vec3 (3 - 4 * Complex.I) (3 - 4 * Complex.I) (12 - 16 * Complex.I)
    (1 - s) • W0 + s • Wa ∈ invariantAlgSet3 := by
  intro W0 Wa
  have h_base : ∀ k : Fin 3, invExpMap3 pierceCenterLog k = pierceWitness3 k :=
    fun k => congrFun (invExpMap3_invLogMap3 s61_pierceWitness3_cut) k
  have hw_fact : ∀ k : Fin 3,
      W0 k = pierceWitness3 k *
        Complex.exp ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog k) *
        Complex.exp (δZ k) := by
    intro k
    dsimp [W0, invExpMap3]
    have hsp : pierceCenterLog k + (1 / 2000 : ℂ) * Complex.I + δZ k + (-Complex.I) * pierceVLog k =
        pierceCenterLog k + ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog k) + δZ k := by
      ring
    rw [hsp, Complex.exp_add, Complex.exp_add]
    calc -((Complex.exp (pierceCenterLog k) *
            Complex.exp ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog k)) *
          Complex.exp (δZ k))
        = (-Complex.exp (pierceCenterLog k)) *
            Complex.exp ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog k) *
            Complex.exp (δZ k) := by ring
      _ = _ := by rw [← h_base k]; rfl
  have hwp_n0 : ‖pierceWitness3 0‖ = 5 := by
    have heq : pierceWitness3 0 = -(-(pierceWitness3 0)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce0]
  have hwp_n1 : ‖pierceWitness3 1‖ = 5 := by
    have heq : pierceWitness3 1 = -(-(pierceWitness3 1)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce1]
  have hwp_n2 : ‖pierceWitness3 2‖ ≤ 19 := by
    have heq : pierceWitness3 2 = -(-(pierceWitness3 2)) := (neg_neg _).symm
    rw [heq, norm_neg, s61_norm_pierce2]; norm_num
  have ht0_eq : a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 0) =
      ((a3TcR 0 (-1) (1 / 10) (-1 / 2)).1 : ℂ) +
      ((a3TcR 0 (-1) (1 / 10) (-1 / 2)).2 : ℂ) * Complex.I := by
    have ht := a3_exp_T3_pair 0 (-1) (1 / 10) (-1 / 2)
    have hz : (((0 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) *
          (((1 / 10 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I) +
        (1 / 2000 : ℂ) * Complex.I = (1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 0 := by
      dsimp [pierceVLog, vec3]; push_cast; ring
    rw [← hz, ht]
  have ht1_eq : a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 1) =
      ((a3TcR 0 (-1) (-1 / 10) (9 / 20)).1 : ℂ) +
      ((a3TcR 0 (-1) (-1 / 10) (9 / 20)).2 : ℂ) * Complex.I := by
    have ht := a3_exp_T3_pair 0 (-1) (-1 / 10) (9 / 20)
    have hz : (((0 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) *
          (((-1 / 10 : ℝ) : ℂ) + ((9 / 20 : ℝ) : ℂ) * Complex.I) + (1 / 2000 : ℂ) * Complex.I =
        (1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 1 := by
      dsimp [pierceVLog, vec3]; push_cast; ring
    rw [← hz, ht]
  have ht2_eq : a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 2) =
      ((a3TcR 0 (-1) (-1 / 10) (1 / 20)).1 : ℂ) +
      ((a3TcR 0 (-1) (-1 / 10) (1 / 20)).2 : ℂ) * Complex.I := by
    have ht := a3_exp_T3_pair 0 (-1) (-1 / 10) (1 / 20)
    have hz : (((0 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) *
          (((-1 / 10 : ℝ) : ℂ) + ((1 / 20 : ℝ) : ℂ) * Complex.I) + (1 / 2000 : ℂ) * Complex.I =
        (1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 2 := by
      dsimp [pierceVLog, vec3]; push_cast; ring
    rw [← hz, ht]
  have he0 : ‖W0 0 - pierceWitness3 0 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 0)‖ ≤ 3 / 100 := by
    rw [hw_fact 0]
    have hzc : ‖(1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 0‖ ≤ 53 / 100 := by
      have hsq : ‖(1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 0‖ ^ 2 ≤
          (53 / 100 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [pierceVLog, vec3]; norm_num
      nlinarith [norm_nonneg ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 0)]
    have htc : ‖a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 0)‖ ≤ 1 := by
      rw [ht0_eq]
      have hsq : ‖((a3TcR 0 (-1) (1 / 10) (-1 / 2)).1 : ℂ) +
            ((a3TcR 0 (-1) (1 / 10) (-1 / 2)).2 : ℂ) * Complex.I‖ ^ 2 ≤ 1 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
          mul_one, zero_add]
        norm_num [a3TcR]
      nlinarith [norm_nonneg (((a3TcR 0 (-1) (1 / 10) (-1 / 2)).1 : ℂ) +
        ((a3TcR 0 (-1) (1 / 10) (-1 / 2)).2 : ℂ) * Complex.I)]
    refine a3_negI_err_helper hwp_n0.le (by norm_num) hzc (by norm_num) (hδ 0).le ?_
    nlinarith only
      [norm_nonneg (a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 0)), htc]
  have he1 : ‖W0 1 - pierceWitness3 1 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 1)‖ ≤ 3 / 100 := by
    rw [hw_fact 1]
    have hzc : ‖(1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 1‖ ≤ 48 / 100 := by
      have hsq : ‖(1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 1‖ ^ 2 ≤
          (48 / 100 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [pierceVLog, vec3]; norm_num
      nlinarith [norm_nonneg ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 1)]
    have htc : ‖a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 1)‖ ≤ 2 := by
      rw [ht1_eq]
      have hsq : ‖((a3TcR 0 (-1) (-1 / 10) (9 / 20)).1 : ℂ) +
            ((a3TcR 0 (-1) (-1 / 10) (9 / 20)).2 : ℂ) * Complex.I‖ ^ 2 ≤ 2 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
          mul_one, zero_add]
        norm_num [a3TcR]
      nlinarith [norm_nonneg (((a3TcR 0 (-1) (-1 / 10) (9 / 20)).1 : ℂ) +
        ((a3TcR 0 (-1) (-1 / 10) (9 / 20)).2 : ℂ) * Complex.I)]
    refine a3_negI_err_helper hwp_n1.le (by norm_num) hzc (by norm_num) (hδ 1).le ?_
    nlinarith only
      [norm_nonneg (a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 1)), htc]
  have he2 : ‖W0 2 - pierceWitness3 2 *
      a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 2)‖ ≤ 3 / 100 := by
    rw [hw_fact 2]
    have hzc : ‖(1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 2‖ ≤ 13 / 100 := by
      have hsq : ‖(1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 2‖ ^ 2 ≤
          (13 / 100 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [pierceVLog, vec3]; norm_num
      nlinarith [norm_nonneg ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 2)]
    have htc : ‖a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 2)‖ ≤ 2 := by
      rw [ht2_eq]
      have hsq : ‖((a3TcR 0 (-1) (-1 / 10) (1 / 20)).1 : ℂ) +
            ((a3TcR 0 (-1) (-1 / 10) (1 / 20)).2 : ℂ) * Complex.I‖ ^ 2 ≤ 2 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
          mul_one, zero_add]
        norm_num [a3TcR]
      nlinarith [norm_nonneg (((a3TcR 0 (-1) (-1 / 10) (1 / 20)).1 : ℂ) +
        ((a3TcR 0 (-1) (-1 / 10) (1 / 20)).2 : ℂ) * Complex.I)]
    refine a3_negI_err_helper hwp_n2 (by norm_num) hzc (by norm_num) (hδ 2).le ?_
    nlinarith only
      [norm_nonneg (a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 2)), htc]
  have h0r := abs_le.mp ((Complex.abs_re_le_norm _).trans he0)
  have h0i := abs_le.mp ((Complex.abs_im_le_norm _).trans he0)
  have h1r := abs_le.mp ((Complex.abs_re_le_norm _).trans he1)
  have h1i := abs_le.mp ((Complex.abs_im_le_norm _).trans he1)
  have h2r := abs_le.mp ((Complex.abs_re_le_norm _).trans he2)
  have h2i := abs_le.mp ((Complex.abs_im_le_norm _).trans he2)
  have hc0_eq : pierceWitness3 0 * a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 0) =
      ((a3CmulR (3, -4) (a3TcR 0 (-1) (1 / 10) (-1 / 2))).1 : ℂ) +
      ((a3CmulR (3, -4) (a3TcR 0 (-1) (1 / 10) (-1 / 2))).2 : ℂ) * Complex.I := by
    rw [ht0_eq]
    apply Complex.ext <;> simp [pierceWitness3, vec3, a3CmulR, Complex.mul_re, Complex.mul_im]
  have hc1_eq : pierceWitness3 1 * a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 1) =
      ((a3CmulR (3, -4) (a3TcR 0 (-1) (-1 / 10) (9 / 20))).1 : ℂ) +
      ((a3CmulR (3, -4) (a3TcR 0 (-1) (-1 / 10) (9 / 20))).2 : ℂ) * Complex.I := by
    rw [ht1_eq]
    apply Complex.ext <;> simp [pierceWitness3, vec3, a3CmulR, Complex.mul_re, Complex.mul_im]
  have hc2_eq : pierceWitness3 2 * a3T3 ((1 / 2000 : ℂ) * Complex.I + (-Complex.I) * pierceVLog 2) =
      ((a3CmulR (329 / 60, -18) (a3TcR 0 (-1) (-1 / 10) (1 / 20))).1 : ℂ) +
      ((a3CmulR (329 / 60, -18) (a3TcR 0 (-1) (-1 / 10) (1 / 20))).2 : ℂ) * Complex.I := by
    rw [ht2_eq]
    apply Complex.ext <;> simp [pierceWitness3, vec3, a3CmulR, Complex.mul_re, Complex.mul_im]
  simp only [Complex.sub_re, Complex.sub_im] at h0r h0i h1r h1i h2r h2i
  rw [hc0_eq] at h0r h0i; rw [hc1_eq] at h1r h1i; rw [hc2_eq] at h2r h2i
  have hw0r : 152 / 100 ≤ (W0 0).re ∧ (W0 0).re ≤ 160 / 100 := by
    norm_num [a3CmulR, a3TcR] at h0r; constructor <;> linarith
  have hw0i : -263 / 100 ≤ (W0 0).im ∧ (W0 0).im ≤ -255 / 100 := by
    norm_num [a3CmulR, a3TcR] at h0i; constructor <;> linarith
  have hw1r : 526 / 100 ≤ (W0 1).re ∧ (W0 1).re ≤ 534 / 100 := by
    norm_num [a3CmulR, a3TcR] at h1r; constructor <;> linarith
  have hw1i : -581 / 100 ≤ (W0 1).im ∧ (W0 1).im ≤ -573 / 100 := by
    norm_num [a3CmulR, a3TcR] at h1i; constructor <;> linarith
  have hw2r : 760 / 100 ≤ (W0 2).re ∧ (W0 2).re ≤ 767 / 100 := by
    norm_num [a3CmulR, a3TcR] at h2r; constructor <;> linarith
  have hw2i : -1829 / 100 ≤ (W0 2).im ∧ (W0 2).im ≤ -1821 / 100 := by
    norm_num [a3CmulR, a3TcR] at h2i; constructor <;> linarith
  exact a3_anchor_seg_of_W0_bounds hw0r hw0i hw1r hw1i hw2r hw2i s hs

private lemma a3_arc_param {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) (him : u.im ≤ 3 / 20) :
    ∃ θ ∈ Set.Icc (Real.pi - Real.arcsin (3 / 20)) (2 * Real.pi + Real.arcsin (3 / 20)),
      Complex.exp ((θ : ℂ) * Complex.I) = u := by
  rw [Metric.mem_sphere, dist_zero_right] at hu
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hns : ‖u‖ ^ 2 = Complex.normSq u := (Complex.normSq_eq_norm_sq u).symm
    rw [Complex.normSq_apply, hu, one_pow] at hns
    linarith [hns]
  have hu_re : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.im]
  have hu_im : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg u.re]
  by_cases him0 : 0 ≤ u.im
  · let α : ℝ := Real.arcsin u.im
    have hα_nn : 0 ≤ α := Real.arcsin_nonneg.mpr him0
    have hα_ub : α ≤ Real.arcsin (3 / 20) := Real.arcsin_le_arcsin him
    have hα_pi2 : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hsin_α : Real.sin α = u.im := Real.sin_arcsin hu_im.1 hu_im.2
    have hcos_α : Real.cos α = Real.sqrt (1 - u.im ^ 2) := Real.cos_arcsin u.im
    have hcos_sq : Real.cos α ^ 2 = u.re ^ 2 := by
      rw [hcos_α, Real.sq_sqrt (by nlinarith [hu_im.1, hu_im.2])]
      linarith [hu_sq]
    have hcos_nn : 0 ≤ Real.cos α := by rw [hcos_α]; exact Real.sqrt_nonneg _
    by_cases hre0 : u.re ≤ 0
    · refine ⟨Real.pi - α, ⟨by linarith, by linarith [Real.pi_pos]⟩, ?_⟩
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, Real.cos_pi_sub]
        nlinarith
      · rw [Complex.exp_ofReal_mul_I]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Real.sin_pi_sub]
        linarith only [hsin_α]
    · push Not at hre0
      refine ⟨2 * Real.pi + α, ⟨by linarith [Real.pi_pos, hα_pi2], by linarith⟩, ?_⟩
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im]
        have hp2 : 2 * Real.pi + α = α + 2 * Real.pi := by ring
        rw [hp2, Real.cos_add_two_pi]
        nlinarith
      · rw [Complex.exp_ofReal_mul_I]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re]
        have hp2 : 2 * Real.pi + α = α + 2 * Real.pi := by ring
        rw [hp2, Real.sin_add_two_pi]
        linarith only [hsin_α]
  · push Not at him0
    let α : ℝ := Real.arcsin u.re
    have hα_lo : -(Real.pi / 2) ≤ α := Real.neg_pi_div_two_le_arcsin _
    have hα_hi : α ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hsin_α : Real.sin α = u.re := Real.sin_arcsin hu_re.1 hu_re.2
    have hcos_α : Real.cos α = Real.sqrt (1 - u.re ^ 2) := Real.cos_arcsin u.re
    have hcos_sq : Real.cos α ^ 2 = u.im ^ 2 := by
      rw [hcos_α, Real.sq_sqrt (by nlinarith [hu_re.1, hu_re.2])]
      linarith [hu_sq]
    have hcos_nn : 0 ≤ Real.cos α := by rw [hcos_α]; exact Real.sqrt_nonneg _
    have harcsin_nn : 0 ≤ Real.arcsin (3 / 20) := Real.arcsin_nonneg.mpr (by norm_num)
    refine ⟨3 * Real.pi / 2 + α, ⟨by linarith, by linarith⟩, ?_⟩
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      have hp1 : 3 * Real.pi / 2 + α = (Real.pi / 2 + α) + Real.pi := by ring
      rw [hp1, Real.cos_add_pi, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
      linarith [hsin_α]
    · rw [Complex.exp_ofReal_mul_I]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re]
      have hp2 : 3 * Real.pi / 2 + α = (Real.pi / 2 + α) + Real.pi := by ring
      rw [hp2, Real.sin_add_pi, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
      nlinarith

private lemma a3_arc_pt_mem_tube11D3 {δZ : Fin 3 → ℂ} (hδ : ∀ k : Fin 3, ‖δZ k‖ < 1 / 5000)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) (him : u.im ≤ 3 / 20) :
    let W := invExpMap3 (fun k => pierceCenterLog k + (1 / 2000 : ℂ) * Complex.I +
      δZ k + u * pierceVLog k)
    W ∈ invariantTube11D3 ∧ (∀ k : Fin 3, 0 < (W k).re ∧ (W k).im < 0) := by
  intro W
  have hpt := a3_arc_pt_mem_algSet hδ hu him
  refine ⟨?_, hpt.2⟩
  rw [← invariantExtendedTube3_eq_invariantTube11D3, invariantExtendedTube3_eq_connectedComponentIn]
  let g : ℝ → Fin 3 → ℂ := fun θ => invExpMap3 (fun k =>
    pierceCenterLog k + (1 / 2000 : ℂ) * Complex.I + δZ k +
      Complex.exp ((θ : ℂ) * Complex.I) * pierceVLog k)
  have hg_cont : Continuous g := by
    refine continuous_invExpMap3.comp (continuous_pi fun k => ?_)
    have he : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact continuous_const.add (he.mul continuous_const)
  have h_arc_im : ∀ θ ∈ Set.Icc (Real.pi - Real.arcsin (3 / 20))
      (2 * Real.pi + Real.arcsin (3 / 20)),
      (Complex.exp ((θ : ℂ) * Complex.I)).im ≤ 3 / 20 := by
    intro θ hθ
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re]
    have harcsin_bnd : 0 ≤ Real.arcsin (3 / 20) ∧ Real.arcsin (3 / 20) ≤ Real.pi / 2 :=
      ⟨Real.arcsin_nonneg.mpr (by norm_num), Real.arcsin_le_pi_div_two _⟩
    have hsin_eq : Real.sin (Real.arcsin (3 / 20)) = 3 / 20 :=
      Real.sin_arcsin (by norm_num) (by norm_num)
    by_cases h1 : θ ≤ Real.pi
    · have hle : Real.pi - θ ≤ Real.arcsin (3 / 20) := by linarith [hθ.1]
      have hnn : 0 ≤ Real.pi - θ := by linarith
      rw [← Real.sin_pi_sub θ]
      have hsin_mono := Real.strictMonoOn_sin.monotoneOn
      have hsin_le : Real.sin (Real.pi - θ) ≤ 3 / 20 := by
        calc Real.sin (Real.pi - θ) ≤ Real.sin (Real.arcsin (3 / 20)) :=
              hsin_mono ⟨by linarith [Real.pi_pos], by linarith [harcsin_bnd.2]⟩
                ⟨by linarith [Real.pi_pos], harcsin_bnd.2⟩ hle
          _ = 3 / 20 := hsin_eq
      linarith only [hsin_le]
    · push Not at h1
      by_cases h2 : θ ≤ 2 * Real.pi
      · have hle : Real.sin θ ≤ 0 := by
          have : θ - Real.pi ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
          have hsn := Real.sin_nonneg_of_mem_Icc this
          rw [Real.sin_sub_pi] at hsn
          linarith
        linarith
      · push Not at h2
        have hle : θ - 2 * Real.pi ≤ Real.arcsin (3 / 20) := by linarith [hθ.2]
        have hnn : 0 ≤ θ - 2 * Real.pi := by linarith
        rw [← Real.sin_sub_two_pi θ]
        have hsin_mono := Real.strictMonoOn_sin.monotoneOn
        have hsin_le : Real.sin (θ - 2 * Real.pi) ≤ 3 / 20 := by
          calc Real.sin (θ - 2 * Real.pi) ≤ Real.sin (Real.arcsin (3 / 20)) :=
                hsin_mono ⟨by linarith [Real.pi_pos], by linarith [harcsin_bnd.2]⟩
                  ⟨by linarith [Real.pi_pos], harcsin_bnd.2⟩ hle
            _ = 3 / 20 := hsin_eq
        linarith only [hsin_le]
  have hg_alg : g '' Set.Icc (Real.pi - Real.arcsin (3 / 20)) (2 * Real.pi + Real.arcsin (3 / 20)) ⊆
      invariantAlgSet3 := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact (a3_arc_pt_mem_algSet hδ (u := Complex.exp ((θ : ℂ) * Complex.I))
      (by rw [Metric.mem_sphere, dist_zero_right, Complex.norm_exp_ofReal_mul_I])
      (h_arc_im θ hθ)).1
  let Wa : Fin 3 → ℂ := vec3 (3 - 4 * Complex.I) (3 - 4 * Complex.I) (12 - 16 * Complex.I)
  let γ : ℝ → Fin 3 → ℂ := fun s => (1 - s) • g (3 * Real.pi / 2) + s • Wa
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hg32_eq : g (3 * Real.pi / 2) = invExpMap3 (fun k =>
      pierceCenterLog k + (1 / 2000 : ℂ) * Complex.I + δZ k + (-Complex.I) * pierceVLog k) := by
    have hexp_32 : Complex.exp (((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [Complex.exp_ofReal_mul_I]
      have hp3 : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
      rw [hp3, Real.cos_add_pi, Real.sin_add_pi]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    dsimp [g]; rw [hexp_32]
  have hγ_alg : γ '' Set.Icc (0 : ℝ) 1 ⊆ invariantAlgSet3 := by
    rintro _ ⟨s, hs, rfl⟩
    dsimp [γ]; rw [hg32_eq]
    exact a3_negI_to_anchor_mem_algSet hδ s hs
  have h_arc_pre : IsPreconnected (g '' Set.Icc (Real.pi - Real.arcsin (3 / 20))
      (2 * Real.pi + Real.arcsin (3 / 20))) :=
    (isPreconnected_Icc (a := Real.pi - Real.arcsin (3 / 20))
      (b := 2 * Real.pi + Real.arcsin (3 / 20))).image g hg_cont.continuousOn
  have h_seg_pre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ hγ_cont.continuousOn
  have h_32_mem : 3 * Real.pi / 2 ∈
      Set.Icc (Real.pi - Real.arcsin (3 / 20)) (2 * Real.pi + Real.arcsin (3 / 20)) := by
    have harcsin_nn : 0 ≤ Real.arcsin (3 / 20) := Real.arcsin_nonneg.mpr (by norm_num)
    constructor <;> linarith [Real.pi_pos]
  have h_Wa_in_cc : Wa ∈ connectedComponentIn invariantAlgSet3 basePointInv3 := by
    have ha_et : Wa ∈ invariantExtendedTube3 :=
      invariantExtendedTube3_eq_invariantTube11D3.symm ▸ a3_anchor_mem_invariantTube11D3
    rwa [← invariantExtendedTube3_eq_connectedComponentIn]
  have h_seg_cc : g (3 * Real.pi / 2) ∈ connectedComponentIn invariantAlgSet3 basePointInv3 := by
    have hWa_img : Wa ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩
    have h_sub := h_seg_pre.subset_connectedComponentIn hWa_img hγ_alg
    have hg0 : g (3 * Real.pi / 2) ∈ γ '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
    rw [connectedComponentIn_eq h_Wa_in_cc]
    exact h_sub hg0
  have h_sub_cc := h_arc_pre.subset_connectedComponentIn ⟨3 * Real.pi / 2, h_32_mem, rfl⟩ hg_alg
  obtain ⟨θ, hθ, hθ_eq⟩ := a3_arc_param hu him
  have hW_mem :
      W ∈ g '' Set.Icc (Real.pi - Real.arcsin (3 / 20)) (2 * Real.pi + Real.arcsin (3 / 20)) :=
    ⟨θ, hθ, by dsimp [g]; rw [hθ_eq]⟩
  rw [connectedComponentIn_eq h_seg_cc]
  exact h_sub_cc hW_mem

private lemma pierceHartogsDisc_sphere_mem_global {W : Fin 3 → ℂ} (hW : W ∈ stage61PierceTube3)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    pierceHartogsDisc W u ∈ globalInvExtDomain3 := by
  rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
  have hZ_strip := stage61LogTube3_sub_strip ⟨t, ht, hdist⟩
  have hdisc_eq : pierceHartogsDisc (invExpMap3 Z) u =
      invExpMap3 (fun k => pierceSlideLog t k + (Z k - pierceSlideLog t k) + u * pierceVLog k) := by
    dsimp [pierceHartogsDisc]
    rw [invLogMap3_invExpMap3 hZ_strip]
    congr 1; ext k; ring
  rw [hdisc_eq]
  have hδ : ∀ k : Fin 3, ‖Z k - pierceSlideLog t k‖ < 1 / 5000 :=
    fun k => by simpa [dist_eq_norm] using hdist k
  have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hu
  by_cases hcond : 9 / 50 ≤ t ∨ 3 / 20 ≤ u.im
  · exact Or.inr (stage61_large_t_or_uim_mem_bochner ht hδ hu_cb hcond)
  · push Not at hcond
    have ht_lo : -1 / 500 < t := ht.1
    have ht_hi : t < 9 / 50 := hcond.1
    have him : u.im ≤ 3 / 20 := hcond.2.le
    let W₁ := invExpMap3 (fun k => pierceCenterLog k + (1 / 2000 : ℂ) * Complex.I +
      (Z k - pierceSlideLog t k) + u * pierceVLog k)
    have hW₁ := a3_arc_pt_mem_tube11D3 hδ hu him
    let α : ℝ := (t + 1 / 500) / 4
    have hα : α ∈ Set.Icc 0 (Real.pi / 2) := by
      dsimp only [α]; exact ⟨by linarith, by linarith [Real.pi_gt_three]⟩
    have hrot_eq : (fun k => Complex.exp (-(α : ℂ) * Complex.I) * W₁ k) =
        invExpMap3
          (fun k => pierceSlideLog t k + (Z k - pierceSlideLog t k) + u * pierceVLog k) := by
      ext k
      dsimp [W₁, invExpMap3, pierceSlideLog]
      have hdir : (t : ℂ) * pierceSlideDirLog k =
          (1 / 2000 : ℂ) * Complex.I - (α : ℂ) * Complex.I := by
        dsimp [α]
        rcases s61_fin3_cases k with rfl | rfl | rfl <;>
          · simp [pierceSlideDirLog, vec3]; ring
      calc Complex.exp (-(α : ℂ) * Complex.I) * (-Complex.exp (pierceCenterLog k +
            (1 / 2000 : ℂ) * Complex.I +
            (Z k - (pierceCenterLog k + (t : ℂ) * pierceSlideDirLog k)) + u * pierceVLog k))
          = -Complex.exp ((-(α : ℂ) * Complex.I) + (pierceCenterLog k +
              (1 / 2000 : ℂ) * Complex.I +
              (Z k - (pierceCenterLog k + (t : ℂ) * pierceSlideDirLog k)) +
              u * pierceVLog k)) := by rw [mul_neg, ← Complex.exp_add]
        _ = -Complex.exp (pierceCenterLog k + (t : ℂ) * pierceSlideDirLog k +
              (Z k - (pierceCenterLog k + (t : ℂ) * pierceSlideDirLog k)) + u * pierceVLog k) := by
            congr 2; rw [hdir]; ring
    have h_rot_11d := invariantTube11D3_mul_exp_neg_I_of_q4 hW₁.1 (hW₁.2 0) (hW₁.2 1) hα
    rw [hrot_eq] at h_rot_11d
    have h_rot_et : invExpMap3 (fun k => pierceSlideLog t k + (Z k - pierceSlideLog t k) +
        u * pierceVLog k) ∈ invariantExtendedTube3 :=
      invariantExtendedTube3_eq_invariantTube11D3.symm ▸ h_rot_11d
    refine Or.inl ?_
    rw [invariantPermutedTube3_eq_union_perm]
    refine Set.mem_iUnion.mpr ⟨1, ?_⟩
    rw [Set.mem_preimage]
    have h1 : permInv3 (1 : Equiv.Perm (Fin 3))
        (invExpMap3 fun k => pierceSlideLog t k + (Z k - pierceSlideLog t k) + u * pierceVLog k) =
        invExpMap3 fun k => pierceSlideLog t k + (Z k - pierceSlideLog t k) + u * pierceVLog k := by
      ext k; dsimp [permInv3]; simp [s61_fin3_add21]
    rwa [h1]

private lemma pierceHartogsDisc_base_mem_global {W : Fin 3 → ℂ} (hW : W ∈ stage61BaseB0)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    pierceHartogsDisc W u ∈ globalInvExtDomain3 := by
  rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
  have hZ_tube : Z ∈ stage61LogTube3 := ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hdist⟩
  have hZ_strip := stage61LogTube3_sub_strip hZ_tube
  have hdisc_eq : pierceHartogsDisc (invExpMap3 Z) u =
      invExpMap3 (fun k => pierceSlideLog t k + (Z k - pierceSlideLog t k) + u * pierceVLog k) := by
    dsimp [pierceHartogsDisc]
    rw [invLogMap3_invExpMap3 hZ_strip]
    congr 1; ext k; ring
  rw [hdisc_eq]
  have hδ : ∀ k : Fin 3, ‖Z k - pierceSlideLog t k‖ < 1 / 5000 :=
    fun k => by simpa [dist_eq_norm] using hdist k
  exact Or.inr (stage61_large_t_or_uim_mem_bochner ⟨by linarith [ht.1], by linarith [ht.2]⟩
    hδ hu (Or.inl (by linarith [ht.1])))

private lemma stage61BaseB0_sub_inter :
    stage61BaseB0 ⊆ stage61PierceTube3 ∩ globalInvExtDomain3 := by
  intro W hW
  refine ⟨?_, ?_⟩
  · rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
    exact ⟨Z, ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hdist⟩, rfl⟩
  · have hW0 : pierceHartogsDisc W 0 = W := by
      rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
      have hZ_strip :=
        stage61LogTube3_sub_strip ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hdist⟩
      dsimp [pierceHartogsDisc]
      rw [invLogMap3_invExpMap3 hZ_strip]
      simp only [zero_mul, add_zero]
    rw [← hW0]
    exact pierceHartogsDisc_base_mem_global hW (Metric.mem_closedBall_self zero_le_one)

private lemma stage61PierceTube3_inter_global_preconnected :
    IsPreconnected (stage61PierceTube3 ∩ globalInvExtDomain3) := by
  have hB0_conn : IsPreconnected stage61BaseB0 := by
    have hlog_conv : Convex ℝ stage61LogBaseB0 := s61_convex_logTubular
    exact hlog_conv.isPreconnected.image invExpMap3 continuous_invExpMap3.continuousOn
  obtain ⟨W_star, hW_star⟩ := stage61BaseB0_ne
  have hB0_in_cc :
      stage61BaseB0 ⊆ connectedComponentIn (stage61PierceTube3 ∩ globalInvExtDomain3) W_star :=
    hB0_conn.subset_connectedComponentIn hW_star stage61BaseB0_sub_inter
  have h_connect_B0 : ∀ W ∈ stage61PierceTube3 ∩ globalInvExtDomain3,
      ∃ W_t ∈ stage61BaseB0,
        W_t ∈ connectedComponentIn (stage61PierceTube3 ∩ globalInvExtDomain3) W := by
    intro W ⟨⟨Z, ⟨t, ht, hdist⟩, hZ_eq⟩, hW_gl⟩
    subst hZ_eq
    by_cases ht_b0 : 2 / 5 ≤ t ∧ t ≤ 4 / 5
    · exact ⟨invExpMap3 Z, ⟨Z, ⟨t, ⟨by linarith, by linarith⟩, hdist⟩, rfl⟩,
        mem_connectedComponentIn ⟨⟨Z, ⟨t, ht, hdist⟩, rfl⟩, hW_gl⟩⟩
    let t_tgt : ℝ := 1 / 2
    let γ : ℝ → Fin 3 → ℂ := fun s =>
      invExpMap3 (fun k => Z k + ((s * (t_tgt - t)) : ℝ) • pierceSlideDirLog k)
    have hγ_cont : Continuous γ := by
      refine continuous_invExpMap3.comp (continuous_pi fun k => ?_)
      exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    have ht_ts : ∀ s ∈ Set.Icc (0 : ℝ) 1, t + s * (t_tgt - t) ∈ Set.Ioo (-1 / 500 : ℝ) 1 := by
      intro s hs
      have hlo : -1 / 500 < t + s * (t_tgt - t) := by
        have hid : t + s * (t_tgt - t) = (1 - s) * t + s * t_tgt := by ring
        rw [hid]
        by_cases hs1 : s = 1
        · subst hs1; norm_num [t_tgt]
        · have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
          have h1 : 0 < (1 - s) * (t - (-1 / 500)) :=
            mul_pos (sub_pos.mpr hs_lt) (by linarith [ht.1])
          have h2 : 0 ≤ s * (t_tgt - (-1 / 500)) := mul_nonneg hs.1 (by norm_num [t_tgt])
          nlinarith only [h1, h2]
      have hhi : t + s * (t_tgt - t) < 1 := by
        have hid : t + s * (t_tgt - t) = (1 - s) * t + s * t_tgt := by ring
        rw [hid]
        by_cases hs1 : s = 1
        · subst hs1; norm_num [t_tgt]
        · have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
          have h1 : 0 < (1 - s) * (1 - t) := mul_pos (sub_pos.mpr hs_lt) (by linarith [ht.2])
          have h2 : 0 ≤ s * (1 - t_tgt) := mul_nonneg hs.1 (by norm_num [t_tgt])
          nlinarith only [h1, h2]
      exact ⟨hlo, hhi⟩
    have hγ_tube : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ stage61PierceTube3 := by
      intro s hs
      refine ⟨fun k => Z k + ((s * (t_tgt - t)) : ℝ) • pierceSlideDirLog k,
        ⟨t + s * (t_tgt - t), ht_ts s hs, fun k => ?_⟩, rfl⟩
      have heq : (Z k + ((s * (t_tgt - t)) : ℝ) • pierceSlideDirLog k) -
          pierceSlideLog (t + s * (t_tgt - t)) k = Z k - pierceSlideLog t k := by
        dsimp [pierceSlideLog]
        simp only [Complex.ofReal_mul]
        push_cast; ring
      rw [dist_eq_norm, heq]
      exact by simpa [dist_eq_norm] using hdist k
    have hZ_strip := stage61LogTube3_sub_strip ⟨t, ht, hdist⟩
    have hγ_gl : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ globalInvExtDomain3 := by
      intro s hs
      by_cases ht_ge : t < 2 / 5
      · rcases hW_gl with hW_perm | hW_boch
        · have hW_norm := stage61PierceTube3_norm_q4 ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
          rw [invariantPermutedTube3_eq_union_perm] at hW_perm
          rcases Set.mem_iUnion.mp hW_perm with ⟨π, hπ⟩
          rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3] at hπ
          have hq4_perm : ∀ k, 0 < (permInv3 π (invExpMap3 Z) k).re ∧
              (permInv3 π (invExpMap3 Z) k).im < 0 := fun k => hW_norm.2.2.2 _
          have hn_lt := invariantTube11D3_norm_lt_two_of_q4 hπ (hq4_perm 0) (hq4_perm 1)
          have h_fin : ∀ π : Equiv.Perm (Fin 3), π = 1 ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 1 2 ∨
              π = Equiv.swap 0 2 ∨ π = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
              π = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
          have hW_11d : invExpMap3 Z ∈ invariantTube11D3 := by
            rcases h_fin π with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hπ
            · have h1 : permInv3 (Equiv.swap 0 1) (invExpMap3 Z) 1 = invExpMap3 Z 2 := rfl
              have h2 : permInv3 (Equiv.swap 0 1) (invExpMap3 Z) 2 = invExpMap3 Z 1 := rfl
              rw [h1, h2] at hn_lt; linarith [hW_norm.2.1, hW_norm.2.2.1, hn_lt.2]
            · have h1 : permInv3 (Equiv.swap 1 2) (invExpMap3 Z) 0 = invExpMap3 Z 2 := rfl
              have h2 : permInv3 (Equiv.swap 1 2) (invExpMap3 Z) 2 = invExpMap3 Z 0 := rfl
              rw [h1, h2] at hn_lt; linarith [hW_norm.1, hW_norm.2.2.1, hn_lt.1]
            · rcases hπ with ⟨ζ₁, ζ₂, ξ₁, ξ₂, h1, h2, h3, h4, e0, e1, e2⟩
              refine ⟨ξ₁, ξ₂, ζ₁, ζ₂, h3, h4, h1, h2, ?_, ?_, ?_⟩
              · have : permInv3 (Equiv.swap 0 2) (invExpMap3 Z) 1 = invExpMap3 Z 0 := rfl
                rw [← this, e1]
              · have : permInv3 (Equiv.swap 0 2) (invExpMap3 Z) 0 = invExpMap3 Z 1 := rfl
                rw [← this, e0]
              · have : permInv3 (Equiv.swap 0 2) (invExpMap3 Z) 2 = invExpMap3 Z 2 := rfl
                rw [← this, e2]; ring
            · have h1 : permInv3 (Equiv.swap 0 1 * Equiv.swap 1 2) (invExpMap3 Z) 1 =
                  invExpMap3 Z 2 := by dsimp [permInv3]; congr 1
              have h2 : permInv3 (Equiv.swap 0 1 * Equiv.swap 1 2) (invExpMap3 Z) 2 =
                  invExpMap3 Z 0 := by dsimp [permInv3]; congr 1
              rw [h1, h2] at hn_lt; linarith [hW_norm.1, hW_norm.2.2.1, hn_lt.2]
            · have h1 : permInv3 (Equiv.swap 1 2 * Equiv.swap 0 1) (invExpMap3 Z) 0 =
                  invExpMap3 Z 2 := by dsimp [permInv3]; congr 1
              have h2 : permInv3 (Equiv.swap 1 2 * Equiv.swap 0 1) (invExpMap3 Z) 2 =
                  invExpMap3 Z 1 := by dsimp [permInv3]; congr 1
              rw [h1, h2] at hn_lt; linarith [hW_norm.2.1, hW_norm.2.2.1, hn_lt.1]
          let α : ℝ := s * (t_tgt - t) / 4
          have hα : α ∈ Set.Icc 0 (Real.pi / 2) := by
            dsimp only [α, t_tgt]
            constructor
            · exact div_nonneg (mul_nonneg hs.1 (by linarith only [ht_ge])) (by norm_num)
            · have : s * (1 / 2 - t) ≤ 1 := by nlinarith only [hs.1, hs.2, ht.1, ht_ge]
              linarith only [Real.pi_gt_three, this]
          have hrot := invariantTube11D3_mul_exp_neg_I_of_q4 hW_11d
            (hW_norm.2.2.2 0) (hW_norm.2.2.2 1) hα
          have h_eq : γ s = fun k => Complex.exp (-(α : ℂ) * Complex.I) * invExpMap3 Z k := by
            ext k
            dsimp [γ, invExpMap3]
            have hdir :
                ((s * (t_tgt - t) : ℝ) : ℂ) * pierceSlideDirLog k = -(α : ℂ) * Complex.I := by
              dsimp [α]
              rcases s61_fin3_cases k with rfl | rfl | rfl <;>
                · simp [pierceSlideDirLog, vec3]; ring
            rw [hdir, Complex.exp_add]
            ring
          rw [h_eq]
          have hrot_et : (fun k => Complex.exp (-(α : ℂ) * Complex.I) * invExpMap3 Z k) ∈
              invariantExtendedTube3 :=
            invariantExtendedTube3_eq_invariantTube11D3.symm ▸ hrot
          refine Or.inl ?_
          rw [invariantPermutedTube3_eq_union_perm]
          refine Set.mem_iUnion.mpr ⟨1, ?_⟩
          rw [Set.mem_preimage]
          have h1 : permInv3 (1 : Equiv.Perm (Fin 3))
              (fun k => Complex.exp (-(α : ℂ) * Complex.I) * invExpMap3 Z k) =
              (fun k => Complex.exp (-(α : ℂ) * Complex.I) * invExpMap3 Z k) := by
            ext k; dsimp [permInv3]; simp [s61_fin3_add21]
          rwa [h1]
        · rw [bochnerInvDomain3_eq_image_invExpMap3] at hW_boch
          rcases hW_boch with ⟨Z', hZ', hZ'_eq⟩
          have hZZ' : Z' = Z := by
            have hZ'_strip : Z' ∈ TubeDomain logStripBase3 := fun k => hZ'.1 k
            calc Z' = invLogMap3 (invExpMap3 Z') := (invLogMap3_invExpMap3 hZ'_strip).symm
              _ = invLogMap3 (invExpMap3 Z) := by rw [hZ'_eq]
              _ = Z := invLogMap3_invExpMap3 hZ_strip
          have hZ_boch : Z ∈ TubeDomain bochnerLogBase3 := hZZ' ▸ hZ'
          let Zs := fun k => Z k + ((s * (t_tgt - t)) : ℝ) • pierceSlideDirLog k
          have hZs_im : ∀ k, (Zs k).im = (Z k).im - s * (t_tgt - t) / 4 := fun k => by
            rcases s61_fin3_cases k with rfl | rfl | rfl <;>
              · simp [Zs, pierceSlideDirLog, vec3, Complex.real_smul]; ring
          have h_low_im : ∀ k, Real.pi / 2 < (Zs k).im := fun k => by
            have hd := Complex.abs_im_le_norm (Z k - pierceSlideLog t k)
            rw [Complex.sub_im, ← Complex.dist_eq] at hd
            have him_slide : (pierceSlideLog t k).im = cutArg (pierceWitness3 k) - t / 4 := by
              dsimp [pierceSlideLog]; rw [s61_pierceCenterLog_im]
              rcases s61_fin3_cases k with rfl | rfl | rfl <;>
                · simp [pierceSlideDirLog, vec3]; ring
            have hdb : |(Z k).im - (cutArg (pierceWitness3 k) - t / 4)| < 1 / 5000 := by
              rw [← him_slide]; linarith [hd, hdist k]
            rw [abs_lt] at hdb
            rw [hZs_im k]
            have hbound_st : t + s * (t_tgt - t) < 3 / 5 := by
              dsimp only [t_tgt]
              nlinarith only [hs.2, ht_ge]
            rcases s61_fin3_cases k with rfl | rfl | rfl
            · linarith [s61_cutArg_pierce0.1, hdb.1]
            · linarith [s61_cutArg_pierce1.1, hdb.1]
            · linarith [s61_cutArg_pierce2.1, hdb.1]
          have hZs_log : Zs ∈ TubeDomain bochnerLogBase3 := by
            refine ⟨fun k => ?_, fun i j => ?_, ?_⟩
            · rw [abs_lt]; constructor
              · linarith [Real.pi_pos, h_low_im k]
              · dsimp only [t_tgt] at *
                linarith [hZs_im k, (abs_lt.mp (hZ_boch.1 k)).2,
                  mul_nonneg hs.1 (by linarith only [ht_ge] : 0 ≤ 1 / 2 - t)]
            · dsimp only
              have hdiff : (Zs i).im - (Zs j).im = (Z i).im - (Z j).im := by
                rw [hZs_im i, hZs_im j]; ring
              rw [hdiff]
              exact hZ_boch.2.1 i j
            · dsimp only; rw [abs_lt]
              have hsum_lo : 3 * Real.pi / 2 < (Zs 0).im + (Zs 1).im + (Zs 2).im := by
                linarith [h_low_im 0, h_low_im 1, h_low_im 2]
              have hsum_hi : (Zs 0).im + (Zs 1).im + (Zs 2).im < 2 * Real.pi := by
                rw [hZs_im 0, hZs_im 1, hZs_im 2]
                dsimp only [t_tgt] at *
                linarith [(abs_lt.mp hZ_boch.2.2).2,
                  mul_nonneg hs.1 (by linarith only [ht_ge] : 0 ≤ 1 / 2 - t)]
              exact ⟨by linarith [Real.pi_pos, hsum_lo], hsum_hi⟩
          refine Or.inr ?_
          rw [bochnerInvDomain3_eq_image_invExpMap3]
          exact ⟨Zs, hZs_log, rfl⟩
      · push Not at ht_ge
        have ht_hi4 : 4 / 5 < t := by
          by_contra hle; push Not at hle; exact ht_b0 ⟨ht_ge, hle⟩
        have hδ : ∀ k : Fin 3, ‖Z k - pierceSlideLog t k‖ < 1 / 5000 :=
          fun k => by simpa [dist_eq_norm] using hdist k
        have h_eq : γ s = invExpMap3 (fun k =>
            pierceSlideLog (t + s * (t_tgt - t)) k + (Z k - pierceSlideLog t k) +
              (0 : ℂ) * pierceVLog k) := by
          dsimp only [γ]; congr 1; ext k
          rw [Complex.real_smul]; dsimp [pierceSlideLog]; push_cast; ring
        rw [h_eq]
        have hts_ge : 9 / 50 ≤ t + s * (t_tgt - t) := by
          have hid : t + s * (t_tgt - t) = (1 - s) * t + s * t_tgt := by ring
          rw [hid]
          dsimp only [t_tgt]
          nlinarith only [hs.1, hs.2, ht_hi4]
        exact Or.inr (stage61_large_t_or_uim_mem_bochner (ht_ts s hs) hδ
          (Metric.mem_closedBall_self zero_le_one) (Or.inl hts_ge))
    have hγ_S : γ '' Set.Icc (0 : ℝ) 1 ⊆ stage61PierceTube3 ∩ globalInvExtDomain3 := by
      rintro _ ⟨s, hs, rfl⟩; exact ⟨hγ_tube s hs, hγ_gl s hs⟩
    have hγ_pre : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image γ hγ_cont.continuousOn
    have hγ0_eq : γ 0 = invExpMap3 Z := by simp [γ]
    have hγ1_B0 : γ 1 ∈ stage61BaseB0 := by
      refine ⟨fun k => Z k + (t_tgt - t : ℝ) • pierceSlideDirLog k,
        ⟨t_tgt, ⟨by norm_num [t_tgt], by norm_num [t_tgt]⟩, fun k => ?_⟩,
        by dsimp [γ]; congr 1; ext k; simp [one_mul]⟩
      have heq : (Z k + (t_tgt - t : ℝ) • pierceSlideDirLog k) - pierceSlideLog t_tgt k =
          Z k - pierceSlideLog t k := by
        rw [Complex.real_smul]; dsimp [pierceSlideLog]; push_cast; ring
      rw [dist_eq_norm, heq]; exact by simpa [dist_eq_norm] using hdist k
    refine ⟨γ 1, hγ1_B0, ?_⟩
    have hγ0_mem : invExpMap3 Z ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0_eq⟩
    have hγ1_mem : γ 1 ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    exact hγ_pre.subset_connectedComponentIn hγ0_mem hγ_S hγ1_mem
  have hS_sub : stage61PierceTube3 ∩ globalInvExtDomain3 ⊆
      connectedComponentIn (stage61PierceTube3 ∩ globalInvExtDomain3) W_star := by
    intro W hW
    obtain ⟨Wt, hWt_B0, hWt_cc⟩ := h_connect_B0 W hW
    have h1 :=
      (connectedComponentIn_eq hWt_cc).trans (connectedComponentIn_eq (hB0_in_cc hWt_B0)).symm
    rw [← h1]
    exact mem_connectedComponentIn hW
  have h_eq : stage61PierceTube3 ∩ globalInvExtDomain3 =
      connectedComponentIn (stage61PierceTube3 ∩ globalInvExtDomain3) W_star :=
    Set.Subset.antisymm hS_sub (connectedComponentIn_subset _ _)
  rw [h_eq]
  exact isPreconnected_connectedComponentIn

private lemma stage61PierceTube3_swap02_eq :
    permInv3 (Equiv.swap 0 2) '' stage61PierceTube3 = stage61PierceTube3 := by
  have h_in : ∀ W ∈ stage61PierceTube3, permInv3 (Equiv.swap 0 2) W ∈ stage61PierceTube3 := by
    rintro _ ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
    rw [permInv3_invExpMap3]
    refine ⟨fun k => Z ((Equiv.swap 0 2 (k + 2) : Fin 3) + 1), ⟨t, ht, fun k => ?_⟩, rfl⟩
    have hidx : ∀ m : Fin 3,
        pierceSlideLog t ((Equiv.swap 0 2 (m + 2) : Fin 3) + 1) = pierceSlideLog t m := by
      intro m
      fin_cases m
      · change pierceSlideLog t 1 = pierceSlideLog t 0
        rfl
      · change pierceSlideLog t 0 = pierceSlideLog t 1
        rfl
      · change pierceSlideLog t 2 = pierceSlideLog t 2
        rfl
    rw [← hidx k]
    exact hdist _
  ext W
  constructor
  · rintro ⟨W', hW', rfl⟩; exact h_in W' hW'
  · intro hW
    refine ⟨permInv3 (Equiv.swap 0 2) W, h_in W hW, ?_⟩
    ext k; dsimp [permInv3]; congr 1; fin_cases k <;> decide

private lemma stage61Tubes_disjoint :
    Disjoint stage61Tube0 stage61Tube1 ∧
    Disjoint stage61Tube0 stage61Tube2 ∧
    Disjoint stage61Tube1 stage61Tube2 := by
  have h01 : Disjoint stage61Tube0 stage61Tube1 := by
    rw [Set.disjoint_left]
    rintro W h0 ⟨W', hW', rfl⟩
    have hn0 := stage61PierceTube3_norm_q4 h0
    have hn1 := stage61PierceTube3_norm_q4 hW'
    have heq : permInv3 (Equiv.swap 1 2) W' 0 = W' 2 := rfl
    rw [heq] at hn0
    linarith [hn0.1, hn1.2.2.1]
  have h02 : Disjoint stage61Tube0 stage61Tube2 := by
    rw [Set.disjoint_left]
    rintro W h0 ⟨W', hW', rfl⟩
    have hn0 := stage61PierceTube3_norm_q4 h0
    have hn1 := stage61PierceTube3_norm_q4 hW'
    have heq : permInv3 (Equiv.swap 0 1) W' 1 = W' 2 := rfl
    rw [heq] at hn0
    linarith [hn0.2.1, hn1.2.2.1]
  have h12 : Disjoint stage61Tube1 stage61Tube2 := by
    rw [Set.disjoint_left]
    rintro W ⟨W1, hW1, rfl⟩ ⟨W2, hW2, h2⟩
    have hn1 := stage61PierceTube3_norm_q4 hW1
    have hn2 := stage61PierceTube3_norm_q4 hW2
    have heq : permInv3 (Equiv.swap 1 2) W1 0 = W1 2 := rfl
    have heq2 : permInv3 (Equiv.swap 0 1) W2 0 = W2 0 := rfl
    have h0 := congrFun h2 0
    rw [heq, heq2] at h0
    have h0n : ‖W1 2‖ = ‖W2 0‖ := (congrArg norm h0).symm
    linarith [hn1.2.2.1, hn2.1]
  exact ⟨h01, h02, h12⟩

private lemma permInv3_homeomorph (π : Equiv.Perm (Fin 3)) :
    Continuous (permInv3 π) ∧ Continuous (permInv3 π⁻¹) ∧
      (∀ W, permInv3 π (permInv3 π⁻¹ W) = W) ∧ (∀ W, permInv3 π⁻¹ (permInv3 π W) = W) := by
  refine ⟨continuous_permInv3 π, continuous_permInv3 π⁻¹, fun W => ?_, fun W => ?_⟩
  · ext k; dsimp [permInv3]; simp [s61_fin3_add12, s61_fin3_add21]
  · ext k; dsimp [permInv3]; simp [s61_fin3_add12, s61_fin3_add21]

private lemma s61_permInv3_contDiff (π : Equiv.Perm (Fin 3)) :
    ContDiff ℂ 1 (permInv3 π) :=
  contDiff_pi.mpr fun k => by
    dsimp [permInv3]; exact contDiff_apply ℂ (fun _ => ℂ) ((π (k + 2) : Fin 3) + 1)

private lemma s61_attach_coset (π : Equiv.Perm (Fin 3))
    {D : Set (Fin 3 → ℂ)} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    (h_gl_sub : globalInvExtDomain3 ⊆ D)
    (h_inter_eq : (permInv3 π '' stage61PierceTube3) ∩ D =
      (permInv3 π '' stage61PierceTube3) ∩ globalInvExtDomain3) :
    IsHolomorphicExtensionDomainC D (D ∪ permInv3 π '' stage61PierceTube3) := by
  have hm := permInv3_homeomorph π
  have h_img_eq : ∀ S : Set (Fin 3 → ℂ), permInv3 π '' S = permInv3 π⁻¹ ⁻¹' S := by
    intro S; ext W
    constructor
    · rintro ⟨W', hW', rfl⟩; rwa [Set.mem_preimage, hm.2.2.2]
    · intro hW; exact ⟨permInv3 π⁻¹ W, hW, hm.2.2.1 W⟩
  let W_p := permInv3 π '' stage61PierceTube3
  let B0_p := permInv3 π '' stage61BaseB0
  let U_p := permInv3 π '' stage61DomU
  have hWp_open : IsOpen W_p := by
    dsimp only [W_p]; rw [h_img_eq stage61PierceTube3]
    exact stage61PierceTube3_open.preimage hm.2.1
  have hWp_conn : IsConnected W_p :=
    stage61PierceTube3_connected.image (permInv3 π) hm.1.continuousOn
  have hB0p_open : IsOpen B0_p := by
    dsimp only [B0_p]; rw [h_img_eq stage61BaseB0]
    exact stage61BaseB0_open.preimage hm.2.1
  have hB0p_ne : B0_p.Nonempty := stage61BaseB0_ne.image _
  have hB0p_sub : B0_p ⊆ W_p ∩ D := by
    rintro _ ⟨W, hW, rfl⟩
    have h1 := stage61BaseB0_sub_inter hW
    exact ⟨⟨W, h1.1, rfl⟩, h_gl_sub (globalInvExtDomain3_perm_invariant π h1.2)⟩
  have hUp_open : IsOpen U_p := by
    dsimp only [U_p]; rw [h_img_eq stage61DomU]
    exact stage61DomU_open_and_sub_cut.1.preimage hm.2.1
  have hWp_sub_Up : W_p ⊆ U_p := Set.image_mono stage61PierceTube3_sub_domU
  have h_inter_pre : IsPreconnected (W_p ∩ D) := by
    rw [h_inter_eq]
    have heq : (permInv3 π '' stage61PierceTube3) ∩ globalInvExtDomain3 =
        permInv3 π '' (stage61PierceTube3 ∩ globalInvExtDomain3) := by
      ext W
      constructor
      · rintro ⟨⟨W', hW', rfl⟩, hgl⟩
        refine ⟨W', ⟨hW', ?_⟩, rfl⟩
        have hgl2 := globalInvExtDomain3_perm_invariant π⁻¹ hgl
        rwa [hm.2.2.2] at hgl2
      · rintro ⟨W', ⟨hW', hgl⟩, rfl⟩
        exact ⟨⟨W', hW', rfl⟩, globalInvExtDomain3_perm_invariant π hgl⟩
    rw [heq]
    exact stage61PierceTube3_inter_global_preconnected.image (permInv3 π) hm.1.continuousOn
  let γ_p : (Fin 3 → ℂ) → ℂ → (Fin 3 → ℂ) :=
    fun W u => permInv3 π (pierceHartogsDisc (permInv3 π⁻¹ W) u)
  have hγp_cd : ContDiffOn ℂ 1 (Function.uncurry γ_p) (U_p ×ˢ Metric.ball (0 : ℂ) (6 / 5)) := by
    have h1 : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => (permInv3 π⁻¹ p.1, p.2))
        (U_p ×ˢ Metric.ball (0 : ℂ) (6 / 5)) :=
      ((s61_permInv3_contDiff π⁻¹).comp contDiff_fst).prodMk contDiff_snd |>.contDiffOn
    have hmaps : Set.MapsTo (fun p : (Fin 3 → ℂ) × ℂ => (permInv3 π⁻¹ p.1, p.2))
        (U_p ×ˢ Metric.ball (0 : ℂ) (6 / 5)) (stage61DomU ×ˢ Metric.ball (0 : ℂ) (6 / 5)) := by
      rintro ⟨W, u⟩ ⟨⟨W', hW', hWeq⟩, hu⟩
      refine ⟨?_, hu⟩
      dsimp at hWeq ⊢
      rw [← hWeq, hm.2.2.2]
      exact hW'
    have h2 := pierceHartogsDisc_contDiffOn.comp h1 hmaps
    exact (s61_permInv3_contDiff π).comp_contDiffOn h2
  have hγp0 : ∀ W ∈ B0_p, γ_p W 0 = W := by
    rintro _ ⟨W', hW', rfl⟩
    dsimp [γ_p]; rw [hm.2.2.2]
    rcases hW' with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
    have hstrip := stage61LogTube3_sub_strip ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hdist⟩
    dsimp [pierceHartogsDisc]
    rw [invLogMap3_invExpMap3 hstrip]
    simp only [zero_mul, add_zero]
  have hγp_sph : ∀ W ∈ W_p, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ_p W u ∈ D := by
    rintro _ ⟨W', hW', rfl⟩ u hu
    dsimp [γ_p]; rw [hm.2.2.2]
    exact h_gl_sub
      (globalInvExtDomain3_perm_invariant π (pierceHartogsDisc_sphere_mem_global hW' hu))
  have hγp_cb : ∀ W ∈ B0_p, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ_p W u ∈ D := by
    rintro _ ⟨W', hW', rfl⟩ u hu
    dsimp [γ_p]; rw [hm.2.2.2]
    exact h_gl_sub (globalInvExtDomain3_perm_invariant π (pierceHartogsDisc_base_mem_global hW' hu))
  exact isHolomorphicExtensionDomainC_union_of_hartogsDiscOn
    hD_open hD_conn hWp_open hWp_conn h_inter_pre hB0p_open hB0p_ne hB0p_sub
    hUp_open Metric.isOpen_ball hWp_sub_Up
    (fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; linarith)
    hγp_cd hγp0 hγp_sph hγp_cb

theorem globalInvExtDomain3_ssubset_stage61InvExtDomain3 :
    globalInvExtDomain3 ⊂ stage61InvExtDomain3 := by
  refine ⟨?_, ?_⟩
  · intro W hW; exact Or.inl (Or.inl (Or.inl hW))
  · intro hsub
    have hmem : pierceWitness3 ∈ globalInvExtDomain3 :=
      hsub (Or.inl (Or.inl (Or.inr pierceWitness3_mem_stage61PierceTube3)))
    exact pierceWitness3_notMem_globalInvExtDomain3 hmem

theorem stage61InvExtDomain3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ stage61InvExtDomain3) : permInv3 π W ∈ stage61InvExtDomain3 := by
  have h_fin : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  have h_anti : ∀ (a b : Equiv.Perm (Fin 3)) (X : Fin 3 → ℂ),
      permInv3 a (permInv3 b X) = permInv3 (b * a) X := by
    intro a b X; ext k; dsimp [permInv3]; rw [s61_fin3_add12]
  have h_swap02_tube0 : ∀ X ∈ stage61Tube0, permInv3 (Equiv.swap 0 2) X ∈ stage61Tube0 := by
    intro X hX; dsimp only [stage61Tube0] at hX ⊢
    rw [← stage61PierceTube3_swap02_eq]; exact ⟨X, hX, rfl⟩
  have h_tube0_img : ∀ σ : Equiv.Perm (Fin 3), ∀ X ∈ stage61Tube0,
      permInv3 σ X ∈ stage61Tube0 ∪ stage61Tube1 ∪ stage61Tube2 := by
    intro σ X hX
    rcases h_fin σ with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : permInv3 (1 : Equiv.Perm (Fin 3)) X = X := by
        ext k; dsimp [permInv3]; simp [s61_fin3_add21]
      rw [h1]; exact Or.inl (Or.inl hX)
    · exact Or.inr ⟨X, hX, rfl⟩
    · exact Or.inl (Or.inr ⟨X, hX, rfl⟩)
    · exact Or.inl (Or.inl (h_swap02_tube0 X hX))
    · have heq : permInv3 (Equiv.swap 0 1 * Equiv.swap 1 2) X =
          permInv3 (Equiv.swap 0 1) (permInv3 (Equiv.swap 0 2) X) := by
        rw [h_anti]; congr 1; decide
      rw [heq]; exact Or.inr ⟨_, h_swap02_tube0 X hX, rfl⟩
    · have heq : permInv3 (Equiv.swap 1 2 * Equiv.swap 0 1) X =
          permInv3 (Equiv.swap 1 2) (permInv3 (Equiv.swap 0 2) X) := by
        rw [h_anti]; congr 1; decide
      rw [heq]; exact Or.inl (Or.inr ⟨_, h_swap02_tube0 X hX, rfl⟩)
  rcases hW with ((hgl | h0) | h1) | h2
  · exact Or.inl (Or.inl (Or.inl (globalInvExtDomain3_perm_invariant π hgl)))
  · rcases h_tube0_img π W h0 with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rcases h1 with ⟨W', hW', rfl⟩
    rw [h_anti]
    rcases h_tube0_img (Equiv.swap 1 2 * π) W' hW' with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rcases h2 with ⟨W', hW', rfl⟩
    rw [h_anti]
    rcases h_tube0_img (Equiv.swap 0 1 * π) W' hW' with (h | h) | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private lemma stage61_chain_extension :
    IsHolomorphicExtensionDomainC globalInvExtDomain3 stage61InvExtDomain3 := by
  have h1 :
      IsHolomorphicExtensionDomainC globalInvExtDomain3 (globalInvExtDomain3 ∪ stage61Tube0) := by
    have heq : stage61Tube0 = permInv3 (1 : Equiv.Perm (Fin 3)) '' stage61PierceTube3 := by
      have h1 : ∀ W : Fin 3 → ℂ, permInv3 (1 : Equiv.Perm (Fin 3)) W = W := fun W => by
        ext k; dsimp [permInv3]; simp [s61_fin3_add21]
      ext W; constructor
      · intro hW; exact ⟨W, hW, h1 W⟩
      · rintro ⟨W', hW', rfl⟩; rw [h1]; exact hW'
    rw [heq]
    exact s61_attach_coset 1 isOpen_globalInvExtDomain3 isConnected_globalInvExtDomain3
      Set.Subset.rfl rfl
  have h2 : IsHolomorphicExtensionDomainC (globalInvExtDomain3 ∪ stage61Tube0)
      ((globalInvExtDomain3 ∪ stage61Tube0) ∪ stage61Tube1) := by
    apply s61_attach_coset (Equiv.swap 1 2) h1.1 h1.2.1 (fun _ h => Or.inl h)
    ext W
    constructor
    · rintro ⟨h1W, hgl | h0⟩
      · exact ⟨h1W, hgl⟩
      · exact False.elim (Set.disjoint_left.mp stage61Tubes_disjoint.1 h0 h1W)
    · rintro ⟨h1W, hgl⟩
      exact ⟨h1W, Or.inl hgl⟩
  have h3 : IsHolomorphicExtensionDomainC ((globalInvExtDomain3 ∪ stage61Tube0) ∪ stage61Tube1)
      stage61InvExtDomain3 := by
    apply s61_attach_coset (Equiv.swap 0 1) h2.1 h2.2.1 (fun _ h => Or.inl (Or.inl h))
    ext W
    constructor
    · rintro ⟨h2W, (hgl | h0) | h1⟩
      · exact ⟨h2W, hgl⟩
      · exact False.elim (Set.disjoint_left.mp stage61Tubes_disjoint.2.1 h0 h2W)
      · exact False.elim (Set.disjoint_left.mp stage61Tubes_disjoint.2.2 h1 h2W)
    · rintro ⟨h2W, hgl⟩
      exact ⟨h2W, Or.inl (Or.inl hgl)⟩
  exact isHolomorphicExtensionDomainC_trans h1 (isHolomorphicExtensionDomainC_trans h2 h3)

theorem isOpen_stage61InvExtDomain3 : IsOpen stage61InvExtDomain3 :=
  stage61_chain_extension.1

theorem isConnected_stage61InvExtDomain3 : IsConnected stage61InvExtDomain3 :=
  stage61_chain_extension.2.1

theorem stage61InvExtDomain3_subset_invariantCutDomain3 :
    stage61InvExtDomain3 ⊆ invariantCutDomain3 := by
  rintro W (((hgl | h0) | h1) | h2)
  · exact globalInvExtDomain3_subset_invariantCutDomain3 hgl
  · exact stage61PierceTube3_sub_cut h0
  · rcases h1 with ⟨W', hW', rfl⟩
    exact permInv3_mem_invariantCutDomain3 _ (stage61PierceTube3_sub_cut hW')
  · rcases h2 with ⟨W', hW', rfl⟩
    exact permInv3_mem_invariantCutDomain3 _ (stage61PierceTube3_sub_cut hW')

theorem isOpen_stage61ConfigExtDomain3 : IsOpen stage61ConfigExtDomain3 :=
  isOpen_stage61InvExtDomain3.preimage continuous_invariantMap3

theorem isConnected_stage61ConfigExtDomain3 : IsConnected stage61ConfigExtDomain3 :=
  isConnected_preimage_invariantMap3 stage61InvExtDomain3_subset_invariantCutDomain3
    isConnected_stage61InvExtDomain3

theorem isHolomorphicExtensionDomainC_invariantPermutedTube3_stage61InvExtDomain3 :
    IsHolomorphicExtensionDomainC invariantPermutedTube3 stage61InvExtDomain3 :=
  isHolomorphicExtensionDomainC_trans
    isHolomorphicExtensionDomainC_invariantPermutedTube3_globalInvExtDomain3
    stage61_chain_extension

theorem invariant_threePoint_stage61_poincare_extension {η : ℂ}
    {f : (Fin 3 → Fin 4 → ℂ) → ℂ}
    (hf_diff : DifferentiableOn ℂ f (permutedExtendedTube 3))
    (hf_poin : IsComplexPoincareInvariantOn 3 (permutedExtendedTube 3) f)
    (hf_perm : ∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ permutedExtendedTube 3,
      f (z ∘ π) = η ^ permInversions π * f z) :
    ∃ (G : (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ G stage61InvExtDomain3 ∧
      IsPermInvariantC3 stage61InvExtDomain3 η G ∧
      AnalyticOnNhd ℂ (G ∘ invariantMap3) stage61ConfigExtDomain3 ∧
      IsComplexPoincareInvariantOn 3 stage61ConfigExtDomain3 (G ∘ invariantMap3) ∧
      (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ stage61ConfigExtDomain3,
        (G ∘ invariantMap3) (z ∘ π) = η ^ permInversions π * (G ∘ invariantMap3) z) ∧
      Set.EqOn (G ∘ invariantMap3) f (permutedExtendedTube 3) ∧
      (∀ G' : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G' stage61InvExtDomain3 →
        Set.EqOn (G' ∘ invariantMap3) f (permutedExtendedTube 3) →
        Set.EqOn G' G stage61InvExtDomain3) ∧
      (∀ F' : (Fin 3 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F' stage61ConfigExtDomain3 →
        Set.EqOn F' f (permutedExtendedTube 3) →
        Set.EqOn F' (G ∘ invariantMap3) stage61ConfigExtDomain3) := by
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
    isHolomorphicExtensionDomainC_invariantPermutedTube3_stage61InvExtDomain3.2.2.2 g hg_diff
  have hG_an : AnalyticOnNhd ℂ G stage61InvExtDomain3 :=
    analyticOnNhd_of_differentiableOnC isOpen_stage61InvExtDomain3 hG_diff
  have h_sub_perm : invariantPermutedTube3 ⊆ stage61InvExtDomain3 :=
    isHolomorphicExtensionDomainC_invariantPermutedTube3_stage61InvExtDomain3.2.2.1
  have h_sym := invariant_extension_threePoint_symmetries isOpen_invariantPermutedTube3
    isConnected_invariantPermutedTube3.nonempty h_sub_perm
    isOpen_stage61InvExtDomain3 isConnected_stage61InvExtDomain3
    stage61InvExtDomain3_subset_invariantCutDomain3
    (fun π _ hW => invariantPermutedTube3_perm_invariant π hW)
    (fun π _ hW => stage61InvExtDomain3_perm_invariant π hW)
    hG_diff hG_eq hg_perm
  have hF_an : AnalyticOnNhd ℂ (G ∘ invariantMap3) stage61ConfigExtDomain3 :=
    hG_an.comp (analyticOnNhd_invariantMap3.mono (Set.subset_univ _)) (fun _ hz => hz)
  have hF_eq : Set.EqOn (G ∘ invariantMap3) f (permutedExtendedTube 3) := fun z hz => by
    have hz' : z ∈ invariantMap3 ⁻¹' invariantPermutedTube3 := by
      rwa [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    have h1 := hG_eq hz'
    have h2 := hg_eq hz'
    dsimp [Function.comp] at h2 ⊢
    rw [h1, ← h2]
  have hpet_sub_s61 : permutedExtendedTube 3 ⊆ stage61ConfigExtDomain3 := by
    rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    exact Set.preimage_mono h_sub_perm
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
    exact holomorphicExtensionC_unique isOpen_stage61InvExtDomain3
      isConnected_stage61InvExtDomain3.isPreconnected isOpen_invariantPermutedTube3
      isConnected_invariantPermutedTube3.nonempty h_sub_perm
      hG'_diff hG_diff hG'_eq_g hG_eq
  · exact holomorphicExtension_unique isOpen_stage61ConfigExtDomain3
      isConnected_stage61ConfigExtDomain3.isPreconnected (isOpen_permutedExtendedTube 3)
      (isConnected_permutedExtendedTube 3).nonempty hpet_sub_s61
      hF'_diff hF_an.differentiableOn hF'_eq hF_eq

theorem wightman_threePoint_stage61_poincare_extension (W : WightmanFamily Unit) {η : ℂ}
    (hη : η = 1 ∨ η = -1) (E : TubeExtension W) (h_cov : TubeCovariant trivialRep E)
    (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 3 η (spinor_H_ext trivialRep W E)) :
    ∃ (G : (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ G stage61InvExtDomain3 ∧
      IsPermInvariantC3 stage61InvExtDomain3 η G ∧
      Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3 ∧
      AnalyticOnNhd ℂ (G ∘ invariantMap3) stage61ConfigExtDomain3 ∧
      IsComplexPoincareInvariantOn 3 stage61ConfigExtDomain3 (G ∘ invariantMap3) ∧
      (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ stage61ConfigExtDomain3,
        (G ∘ invariantMap3) (z ∘ π) = η ^ permInversions π * (G ∘ invariantMap3) z) ∧
      Set.EqOn (G ∘ invariantMap3)
        (wightmanPermutedTubeExt trivialRep W η E 3 default) (permutedExtendedTube 3) ∧
      (∀ G' : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G' stage61InvExtDomain3 →
        Set.EqOn G' (wightmanInvExt3 W η E) invariantPermutedTube3 →
        Set.EqOn G' G stage61InvExtDomain3) ∧
      (∀ F' : (Fin 3 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F' stage61ConfigExtDomain3 →
        Set.EqOn F' (wightmanPermutedTubeExt trivialRep W η E 3 default)
          (permutedExtendedTube 3) →
        Set.EqOn F' (G ∘ invariantMap3) stage61ConfigExtDomain3) := by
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
    invariant_threePoint_stage61_poincare_extension hf_diff hf_poin hf_perm
  have hG_eq : Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3 := fun W' hW' => by
    have h_wcut : W' ∈ invariantCutDomain3 := invariantPermutedTube3_subset_invariantCutDomain3 hW'
    have hs_pet : sectionMap3 W' ∈ permutedExtendedTube 3 := by
      rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
      change invariantMap3 (sectionMap3 W') ∈ invariantPermutedTube3
      rwa [invariantMap3_sectionMap3 h_wcut]
    have h1 := hF_eq hs_pet
    have h2 := h_desc.2.2.1 hs_pet
    dsimp [Function.comp, f] at h1 h2
    rw [invariantMap3_sectionMap3 h_wcut] at h1 h2
    exact h1.trans h2
  refine ⟨G, hG_an, hG_perm, hG_eq, hF_an, hF_poin, hF_perm, hF_eq, fun G' hG'_diff hG'_eq => ?_,
    hF_uniq⟩
  refine hG_uniq G' hG'_diff fun z hz => ?_
  have hz' : z ∈ invariantMap3 ⁻¹' invariantPermutedTube3 := by
    rwa [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
  have h1 := hG'_eq hz'
  have h2 := h_desc.2.2.1 hz
  dsimp [Function.comp, f] at h1 h2 ⊢
  rw [h1, ← h2]

theorem not_isDomainOfHolomorphyC_globalInvExtDomain3 :
    ¬ IsDomainOfHolomorphyC globalInvExtDomain3 := by
  have h_ext : IsHolomorphicExtensionDomainC globalInvExtDomain3
      (globalInvExtDomain3 ∪ stage61Tube0) := by
    have heq : stage61Tube0 = permInv3 (1 : Equiv.Perm (Fin 3)) '' stage61PierceTube3 := by
      have h1 : ∀ W : Fin 3 → ℂ, permInv3 (1 : Equiv.Perm (Fin 3)) W = W := fun W => by
        ext k; dsimp [permInv3]; simp [s61_fin3_add21]
      ext W; constructor
      · intro hW; exact ⟨W, hW, h1 W⟩
      · rintro ⟨W', hW', rfl⟩; rw [h1]; exact hW'
    rw [heq]
    exact s61_attach_coset 1 isOpen_globalInvExtDomain3 isConnected_globalInvExtDomain3
      Set.Subset.rfl rfl
  intro h_hol
  have h_eq := h_hol.2.2 (globalInvExtDomain3 ∪ stage61Tube0) h_ext
  have h_mem : pierceWitness3 ∈ globalInvExtDomain3 := by
    have h_u : pierceWitness3 ∈ globalInvExtDomain3 ∪ stage61Tube0 :=
      Or.inr pierceWitness3_mem_stage61PierceTube3
    rwa [← h_eq]
  exact pierceWitness3_notMem_globalInvExtDomain3 h_mem

theorem not_isDomainOfHolomorphy_globalConfigExtDomain3 :
    ¬ IsDomainOfHolomorphy globalConfigExtDomain3 := by
  change ¬ IsDomainOfHolomorphy (invariantMap3 ⁻¹' globalInvExtDomain3)
  exact not_isDomainOfHolomorphy_preimage_invariantMap3_of_hartogs
    isOpen_globalInvExtDomain3 isConnected_globalInvExtDomain3
    globalInvExtDomain3_subset_invariantCutDomain3
    stage61PierceTube3_open stage61PierceTube3_connected
    stage61PierceTube3_inter_global_preconnected
    stage61BaseB0_open stage61BaseB0_ne stage61BaseB0_sub_inter
    stage61DomU_open_and_sub_cut.1 Metric.isOpen_ball
    stage61PierceTube3_sub_domU stage61DomU_open_and_sub_cut.2
    (fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; linarith)
    pierceHartogsDisc_contDiffOn
    (fun W hW u hu => pierceHartogsDisc_mem_cut hW hu)
    (fun W hW => by
      rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
      have hstrip := s61_stage61LogBase_bounds (by norm_num) (by norm_num) (by norm_num)
        ⟨t, ht, hdist⟩
      dsimp [pierceHartogsDisc]
      rw [invLogMap3_invExpMap3 hstrip]
      simp only [zero_mul, add_zero])
    (fun W hW u hu => pierceHartogsDisc_sphere_mem_global hW hu)
    (fun W hW u hu => pierceHartogsDisc_base_mem_global hW hu)
    ⟨pierceWitness3_mem_stage61PierceTube3, pierceWitness3_notMem_globalInvExtDomain3⟩

private lemma s61_spinor_sum_norm_sq_gt_three_mul {ζ ξ : ℂ}
    (hζ_im : 0 < -ζ.im) (hξ_im : 0 < -ξ.im)
    (hζ_re : ‖ζ‖ / 2 < ζ.re) (hξ_re : ‖ξ‖ / 2 < ξ.re) :
    3 * ‖ζ‖ * ‖ξ‖ < ‖ζ + ξ‖ ^ 2 := by
  have hx_pos : 0 < ζ.re :=
    lt_of_le_of_lt (div_nonneg (norm_nonneg _) (by norm_num)) hζ_re
  have hu_pos : 0 < ξ.re :=
    lt_of_le_of_lt (div_nonneg (norm_nonneg _) (by norm_num)) hξ_re
  have hζ_ns : ζ.re ^ 2 + (-ζ.im) ^ 2 = ‖ζ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hξ_ns : ξ.re ^ 2 + (-ξ.im) ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hζ_cone : (-ζ.im) ^ 2 < 3 * ζ.re ^ 2 := by
    nlinarith only [hζ_re, norm_nonneg ζ, hζ_ns]
  have hξ_cone : (-ξ.im) ^ 2 < 3 * ξ.re ^ 2 := by
    nlinarith only [hξ_re, norm_nonneg ξ, hξ_ns]
  have hid :
      3 * (4 * (ζ.re * ξ.re + (-ζ.im) * (-ξ.im)) ^ 2 -
        (ζ.re ^ 2 + (-ζ.im) ^ 2) * (ξ.re ^ 2 + (-ξ.im) ^ 2)) =
      (3 * ζ.re ^ 2 - (-ζ.im) ^ 2) * (3 * ξ.re ^ 2 - (-ξ.im) ^ 2) +
        8 * (-ζ.im) ^ 2 * (-ξ.im) ^ 2 + 24 * (ζ.re * (-ζ.im)) * (ξ.re * (-ξ.im)) := by
    ring
  have h_pos1 : 0 < (3 * ζ.re ^ 2 - (-ζ.im) ^ 2) * (3 * ξ.re ^ 2 - (-ξ.im) ^ 2) :=
    mul_pos (sub_pos.mpr hζ_cone) (sub_pos.mpr hξ_cone)
  have h_pos2 : 0 < 8 * (-ζ.im) ^ 2 * (-ξ.im) ^ 2 := by
    nlinarith only [sq_pos_of_pos hζ_im, sq_pos_of_pos hξ_im]
  have h_pos3 : 0 < 24 * (ζ.re * (-ζ.im)) * (ξ.re * (-ξ.im)) :=
    mul_pos (mul_pos (by norm_num) (mul_pos hx_pos hζ_im)) (mul_pos hu_pos hξ_im)
  have h_sq_lt :
      ‖ζ‖ ^ 2 * ‖ξ‖ ^ 2 < 4 * (ζ.re * ξ.re + (-ζ.im) * (-ξ.im)) ^ 2 := by
    rw [← hζ_ns, ← hξ_ns]; linarith only [hid, h_pos1, h_pos2, h_pos3]
  have h_sq_lt' :
      (‖ζ‖ * ‖ξ‖) ^ 2 < (2 * (ζ.re * ξ.re + (-ζ.im) * (-ξ.im))) ^ 2 := by
    have h1 : (‖ζ‖ * ‖ξ‖) ^ 2 = ‖ζ‖ ^ 2 * ‖ξ‖ ^ 2 := by ring
    have h2 : (2 * (ζ.re * ξ.re + (-ζ.im) * (-ξ.im))) ^ 2 =
        4 * (ζ.re * ξ.re + (-ζ.im) * (-ξ.im)) ^ 2 := by ring
    linarith only [h_sq_lt, h1, h2]
  have h_cross : ‖ζ‖ * ‖ξ‖ < 2 * (ζ.re * ξ.re + (-ζ.im) * (-ξ.im)) := by
    nlinarith only [h_sq_lt', norm_nonneg ζ, norm_nonneg ξ,
      mul_pos hx_pos hu_pos, mul_pos hζ_im hξ_im]
  have hsum_ns : ‖ζ + ξ‖ ^ 2 =
      ‖ζ‖ ^ 2 + ‖ξ‖ ^ 2 + 2 * (ζ.re * ξ.re + (-ζ.im) * (-ξ.im)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im]
    linarith only [hζ_ns, hξ_ns,
      (by ring : (ζ.re + ξ.re) ^ 2 + (ζ.im + ξ.im) ^ 2 =
        (ζ.re ^ 2 + (-ζ.im) ^ 2) + (ξ.re ^ 2 + (-ξ.im) ^ 2) +
          2 * (ζ.re * ξ.re + (-ζ.im) * (-ξ.im)))]
  nlinarith only [hsum_ns, h_cross, sq_nonneg (‖ζ‖ - ‖ξ‖)]

private lemma s61_q4_wedge_of_cutArg_ge {w : ℂ} (hw : w ∉ nonnegRealRay)
    (hcut : 2 * Real.pi / 3 ≤ cutArg w) :
    ‖w‖ / 2 ≤ w.re ∧ w.im < 0 := by
  have hca_lt : cutArg w < Real.pi := (cutArg_mem_Ioo hw).2
  have hca_pos : 0 < cutArg w := by linarith only [hcut, Real.pi_pos]
  have hcos_le : Real.cos (cutArg w) ≤ -(1 / 2) := by
    have hle := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
      ⟨hca_pos.le, hca_lt.le⟩ hcut
    have hcos_23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have heq : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [heq, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith only [hle, hcos_23]
  have hsin_pos : 0 < Real.sin (cutArg w) :=
    Real.sin_pos_of_pos_of_lt_pi hca_pos hca_lt
  have hre_eq : w.re = -(‖w‖ * Real.cos (cutArg w)) := by
    have h := congrArg Complex.re (eq_neg_norm_mul_exp_cutArg w)
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_mul] at h
    linarith only [h]
  have him_eq : w.im = -(‖w‖ * Real.sin (cutArg w)) := by
    have h := congrArg Complex.im (eq_neg_norm_mul_exp_cutArg w)
    simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, zero_add, add_zero, zero_mul] at h
    linarith only [h]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hw)
  exact ⟨by rw [hre_eq]; nlinarith only [hw_pos, hcos_le],
    by rw [him_eq]; nlinarith only [hw_pos, hsin_pos]⟩

private lemma s61_spinor_wedge_of_mul {a b w : ℂ} (hweq : w = a * b)
    (ha : 0 < -a.im) (hb : 0 < -b.im) (hw : w ∉ nonnegRealRay)
    (hcut : 2 * Real.pi / 3 ≤ cutArg w) :
    ‖a‖ / 2 < a.re ∧ ‖b‖ / 2 < b.re := by
  have ⟨hw_re, hw_im⟩ := s61_q4_wedge_of_cutArg_ge hw hcut
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hw)
  have hw_re_pos : 0 < w.re := by linarith only [hw_pos, hw_re]
  have ⟨ha_re, hb_re⟩ := q4_spinors_of_q4_mul ha hb (hweq ▸ hw_re_pos) (hweq ▸ hw_im)
  have hnorm_w : ‖w‖ = ‖a‖ * ‖b‖ := by rw [hweq, norm_mul]
  have hre_w : w.re = a.re * b.re - (-a.im) * (-b.im) := by
    rw [hweq, Complex.mul_re]; ring
  have hmul_lt : ‖a‖ * ‖b‖ / 2 < a.re * b.re := by
    linarith only [hw_re, hnorm_w, hre_w, mul_pos ha hb]
  have ha_le : a.re ≤ ‖a‖ := Complex.re_le_norm a
  have hb_le : b.re ≤ ‖b‖ := Complex.re_le_norm b
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le ha_re ha_le
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le hb_re hb_le
  refine ⟨?_, ?_⟩
  · have h1 : a.re * b.re ≤ a.re * ‖b‖ := mul_le_mul_of_nonneg_left hb_le ha_re.le
    nlinarith only [hmul_lt, h1, hb_pos]
  · have h1 : a.re * b.re ≤ ‖a‖ * b.re := mul_le_mul_of_nonneg_right ha_le hb_re.le
    nlinarith only [hmul_lt, h1, ha_pos]

private lemma invariantTube11D3_norm_sq_gt_nine_mul_of_cutArg_ge {W : Fin 3 → ℂ}
    (hW : W ∈ invariantTube11D3) (hcut0 : W 0 ∉ nonnegRealRay) (hcut1 : W 1 ∉ nonnegRealRay)
    (harg0 : 2 * Real.pi / 3 ≤ cutArg (W 0)) (harg1 : 2 * Real.pi / 3 ≤ cutArg (W 1)) :
    9 * ‖W 0‖ * ‖W 1‖ < ‖W 2‖ ^ 2 := by
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  have ⟨hζ₁_w, hζ₂_w⟩ := s61_spinor_wedge_of_mul hW0 hζ₁ hζ₂ hcut0 harg0
  have ⟨hξ₁_w, hξ₂_w⟩ := s61_spinor_wedge_of_mul hW1 hξ₁ hξ₂ hcut1 harg1
  have h1 : 3 * ‖ζ₁‖ * ‖ξ₁‖ < ‖ζ₁ + ξ₁‖ ^ 2 :=
    s61_spinor_sum_norm_sq_gt_three_mul hζ₁ hξ₁ hζ₁_w hξ₁_w
  have h2 : 3 * ‖ζ₂‖ * ‖ξ₂‖ < ‖ζ₂ + ξ₂‖ ^ 2 :=
    s61_spinor_sum_norm_sq_gt_three_mul hζ₂ hξ₂ hζ₂_w hξ₂_w
  have h1_nn : 0 ≤ 3 * ‖ζ₁‖ * ‖ξ₁‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)
  have h2_nn : 0 ≤ 3 * ‖ζ₂‖ * ‖ξ₂‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)
  have hmul : (3 * ‖ζ₁‖ * ‖ξ₁‖) * (3 * ‖ζ₂‖ * ‖ξ₂‖) <
      ‖ζ₁ + ξ₁‖ ^ 2 * ‖ζ₂ + ξ₂‖ ^ 2 :=
    mul_lt_mul' h1.le h2 h2_nn (lt_of_le_of_lt h1_nn h1)
  have hlhs : 9 * ‖W 0‖ * ‖W 1‖ = (3 * ‖ζ₁‖ * ‖ξ₁‖) * (3 * ‖ζ₂‖ * ‖ξ₂‖) := by
    rw [hW0, hW1, norm_mul, norm_mul]; ring
  have hrhs : ‖W 2‖ ^ 2 = ‖ζ₁ + ξ₁‖ ^ 2 * ‖ζ₂ + ξ₂‖ ^ 2 := by
    rw [hW2, norm_mul, mul_pow]
  linarith only [hmul, hlhs, hrhs]

private lemma equilateral_near_pos_notMem_invariantPermutedTube3 {W : Fin 3 → ℂ}
    (hcut : W ∈ invariantCutDomain3)
    (hnorm : ∀ i j : Fin 3, ‖W i‖ ≤ 3 * ‖W j‖)
    (harg : ∀ k : Fin 3, 2 * Real.pi / 3 ≤ cutArg (W k)) :
    W ∉ invariantPermutedTube3 := by
  intro hW
  rw [invariantPermutedTube3_eq_union_perm] at hW
  rcases Set.mem_iUnion.mp hW with ⟨π, hπ⟩
  rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3] at hπ
  have hgt := invariantTube11D3_norm_sq_gt_nine_mul_of_cutArg_ge hπ
    (hcut ((π (0 + 2) : Fin 3) + 1)) (hcut ((π (1 + 2) : Fin 3) + 1))
    (harg ((π (0 + 2) : Fin 3) + 1)) (harg ((π (1 + 2) : Fin 3) + 1))
  have hle0 : ‖permInv3 π W 2‖ ≤ 3 * ‖permInv3 π W 0‖ :=
    hnorm ((π (2 + 2) : Fin 3) + 1) ((π (0 + 2) : Fin 3) + 1)
  have hle1 : ‖permInv3 π W 2‖ ≤ 3 * ‖permInv3 π W 1‖ :=
    hnorm ((π (2 + 2) : Fin 3) + 1) ((π (1 + 2) : Fin 3) + 1)
  nlinarith only [hgt, hle0, hle1, norm_nonneg (permInv3 π W 0),
    norm_nonneg (permInv3 π W 1), norm_nonneg (permInv3 π W 2)]

theorem equilateral_near_disjoint_invariantPermutedTube3 {W : Fin 3 → ℂ}
    (hcut : W ∈ invariantCutDomain3)
    (hnorm : ∀ i j : Fin 3, ‖W i‖ ≤ 3 * ‖W j‖)
    (harg : (∀ k : Fin 3, 2 * Real.pi / 3 ≤ cutArg (W k)) ∨
      (∀ k : Fin 3, cutArg (W k) ≤ -(2 * Real.pi / 3))) :
    W ∉ invariantPermutedTube3 := by
  rcases harg with hpos | hneg
  · exact equilateral_near_pos_notMem_invariantPermutedTube3 hcut hnorm hpos
  · intro hW
    let Wc : Fin 3 → ℂ := conjInv3 W
    have hWc_cut : Wc ∈ invariantCutDomain3 :=
      fun k => notMem_nonnegRealRay_conj.mpr (hcut k)
    have hWc_norm : ∀ i j : Fin 3, ‖Wc i‖ ≤ 3 * ‖Wc j‖ := by
      intro i j
      simpa [Wc, conjInv3, Complex.norm_conj] using hnorm i j
    have hWc_arg : ∀ k : Fin 3, 2 * Real.pi / 3 ≤ cutArg (Wc k) := by
      intro k
      dsimp [Wc, conjInv3]
      rw [cutArg_conj (hcut k)]
      linarith only [hneg k]
    exact equilateral_near_pos_notMem_invariantPermutedTube3 hWc_cut hWc_norm hWc_arg
      (invariantPermutedTube3_conj_invariant hW)

theorem stage6_1_kw_trimming_and_hartogs_breakthrough_summary :
    ({ W ∈ kwBoundaryUnion3 | |cutArg (W 0) + cutArg (W 1) + cutArg (W 2)| < 2 * Real.pi } ⊆
        globalInvExtDomain3) ∧
      ¬ IsDomainOfHolomorphyC kallenWightmanDomain3 ∧
      ¬ IsDomainOfHolomorphy kallenWightmanLift3 ∧
      globalInvExtDomain3 ⊂ stage61InvExtDomain3 ∧
      IsOpen stage61InvExtDomain3 ∧
      IsConnected stage61InvExtDomain3 ∧
      IsHolomorphicExtensionDomainC invariantPermutedTube3 stage61InvExtDomain3 ∧
      ¬ IsDomainOfHolomorphyC globalInvExtDomain3 ∧
      ¬ IsDomainOfHolomorphy globalConfigExtDomain3 ∧
      (∀ {W : Fin 3 → ℂ}, W ∈ invariantCutDomain3 →
        (∀ i j : Fin 3, ‖W i‖ ≤ 3 * ‖W j‖) →
        ((∀ k : Fin 3, 2 * Real.pi / 3 ≤ cutArg (W k)) ∨
          (∀ k : Fin 3, cutArg (W k) ≤ -(2 * Real.pi / 3))) →
        W ∉ invariantPermutedTube3) :=
  ⟨kwBoundaryUnion3_trimmed_subset_globalInvExtDomain3,
    not_isDomainOfHolomorphyC_kallenWightmanDomain3,
    not_isDomainOfHolomorphy_kallenWightmanLift3,
    globalInvExtDomain3_ssubset_stage61InvExtDomain3,
    isOpen_stage61InvExtDomain3,
    isConnected_stage61InvExtDomain3,
    isHolomorphicExtensionDomainC_invariantPermutedTube3_stage61InvExtDomain3,
    not_isDomainOfHolomorphyC_globalInvExtDomain3,
    not_isDomainOfHolomorphy_globalConfigExtDomain3,
    fun hcut hnorm harg => equilateral_near_disjoint_invariantPermutedTube3 hcut hnorm harg⟩

end

end QFT
