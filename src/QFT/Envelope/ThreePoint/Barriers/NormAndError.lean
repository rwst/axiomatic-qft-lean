import QFT.Envelope.ThreePoint.Trimming
import QFT.Envelope.ThreePoint.Barriers.CertTrees2

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT

lemma s62B2Tree1_ok : s62B2CheckTree1D 1 (-80000) 80000 s62B2Tree1 = true := by decide
lemma s62B2Tree2_ok : s62B2CheckTree1D 2 (-60000) 60000 s62B2Tree2 = true := by decide
lemma s62B2Tree3_ok : s62B2CheckTree1D 3 (-60000) 60000 s62B2Tree3 = true := by decide
lemma s62B3Tree0_0_ok :
    s62B3CheckTree 18000 59050 0 (-50000) (-17500) s62B3Tree0_0 = true := by decide
lemma s62B3Tree0_1_ok :
    s62B3CheckTree 18000 59050 0 (-17500) 15000 s62B3Tree0_1 = true := by decide
lemma s62B3Tree0_2_ok :
    s62B3CheckTree 59050 79575 0 (-50000) (-17500) s62B3Tree0_2 = true := by decide
lemma s62B3Tree0_3_ok :
    s62B3CheckTree 79575 89837 0 (-50000) (-33750) s62B3Tree0_3 = true := by decide
lemma s62B3Tree0_4_ok :
    s62B3CheckTree 89837 94968 0 (-50000) (-41875) s62B3Tree0_4 = true := by decide
lemma s62B3Tree0_5_ok :
    s62B3CheckTree 94968 100100 0 (-50000) (-45938) s62B3Tree0_5 = true := by decide
lemma s62B3Tree0_6_ok :
    s62B3CheckTree 94968 100100 0 (-45938) (-41875) s62B3Tree0_6 = true := by decide
lemma s62B3Tree0_7_ok :
    s62B3CheckTree 89837 94968 0 (-41875) (-33750) s62B3Tree0_7 = true := by decide
lemma s62B3Tree0_8_ok :
    s62B3CheckTree 94968 100100 0 (-41875) (-33750) s62B3Tree0_8 = true := by decide
lemma s62B3Tree0_9_ok :
    s62B3CheckTree 79575 89837 0 (-33750) (-17500) s62B3Tree0_9 = true := by decide
lemma s62B3Tree0_10_ok :
    s62B3CheckTree 89837 100100 0 (-33750) (-25625) s62B3Tree0_10 = true := by decide
lemma s62B3Tree0_11_ok :
    s62B3CheckTree 89837 100100 0 (-25625) (-17500) s62B3Tree0_11 = true := by decide
lemma s62B3Tree0_12_ok :
    s62B3CheckTree 59050 79575 0 (-17500) 15000 s62B3Tree0_12 = true := by decide
lemma s62B3Tree0_13_ok :
    s62B3CheckTree 79575 100100 0 (-17500) (-1250) s62B3Tree0_13 = true := by decide
lemma s62B3Tree0_14_ok :
    s62B3CheckTree 79575 100100 0 (-1250) 15000 s62B3Tree0_14 = true := by decide
lemma s62B3Tree0_15_ok :
    s62B3CheckTree 18000 59050 0 15000 47500 s62B3Tree0_15 = true := by decide
lemma s62B3Tree0_16_ok :
    s62B3CheckTree 18000 38525 0 47500 63750 s62B3Tree0_16 = true := by decide
lemma s62B3Tree0_17_ok :
    s62B3CheckTree 18000 38525 0 63750 80000 s62B3Tree0_17 = true := by decide
lemma s62B3Tree0_18_ok :
    s62B3CheckTree 38525 59050 0 47500 63750 s62B3Tree0_18 = true := by decide
lemma s62B3Tree0_19_ok :
    s62B3CheckTree 38525 59050 0 63750 80000 s62B3Tree0_19 = true := by decide
lemma s62B3Tree0_20_ok :
    s62B3CheckTree 59050 79575 0 15000 47500 s62B3Tree0_20 = true := by decide
lemma s62B3Tree0_21_ok :
    s62B3CheckTree 79575 89837 0 15000 31250 s62B3Tree0_21 = true := by decide
lemma s62B3Tree0_22_ok :
    s62B3CheckTree 89837 100100 0 15000 31250 s62B3Tree0_22 = true := by decide
lemma s62B3Tree0_23_ok :
    s62B3CheckTree 79575 100100 0 31250 47500 s62B3Tree0_23 = true := by decide
lemma s62B3Tree0_24_ok :
    s62B3CheckTree 59050 79575 0 47500 63750 s62B3Tree0_24 = true := by decide
lemma s62B3Tree0_25_ok :
    s62B3CheckTree 59050 79575 0 63750 80000 s62B3Tree0_25 = true := by decide
lemma s62B3Tree0_26_ok :
    s62B3CheckTree 79575 100100 0 47500 63750 s62B3Tree0_26 = true := by decide
lemma s62B3Tree0_27_ok :
    s62B3CheckTree 79575 89837 0 63750 80000 s62B3Tree0_27 = true := by decide
lemma s62B3Tree0_28_ok :
    s62B3CheckTree 89837 100100 0 63750 71875 s62B3Tree0_28 = true := by decide
lemma s62B3Tree0_29_ok :
    s62B3CheckTree 89837 100100 0 71875 80000 s62B3Tree0_29 = true := by decide
lemma s62B3Tree2_0_ok :
    s62B3CheckTree 18000 59050 2 0 30000 s62B3Tree2_0 = true := by decide
lemma s62B3Tree2_1_ok :
    s62B3CheckTree 18000 38525 2 30000 60000 s62B3Tree2_1 = true := by decide
lemma s62B3Tree2_2_ok :
    s62B3CheckTree 38525 59050 2 30000 60000 s62B3Tree2_2 = true := by decide
lemma s62B3Tree2_3_ok :
    s62B3CheckTree 59050 79575 2 0 30000 s62B3Tree2_3 = true := by decide
lemma s62B3Tree2_4_ok :
    s62B3CheckTree 79575 89837 2 0 15000 s62B3Tree2_4 = true := by decide
lemma s62B3Tree2_5_ok :
    s62B3CheckTree 89837 94968 2 0 7500 s62B3Tree2_5 = true := by decide
lemma s62B3Tree2_6_ok :
    s62B3CheckTree 94968 100100 2 0 7500 s62B3Tree2_6 = true := by decide
lemma s62B3Tree2_7_ok :
    s62B3CheckTree 89837 100100 2 7500 15000 s62B3Tree2_7 = true := by decide
lemma s62B3Tree2_8_ok :
    s62B3CheckTree 79575 89837 2 15000 30000 s62B3Tree2_8 = true := by decide
lemma s62B3Tree2_9_ok :
    s62B3CheckTree 89837 100100 2 15000 22500 s62B3Tree2_9 = true := by decide
lemma s62B3Tree2_10_ok :
    s62B3CheckTree 89837 100100 2 22500 30000 s62B3Tree2_10 = true := by decide
lemma s62B3Tree2_11_ok :
    s62B3CheckTree 59050 79575 2 30000 60000 s62B3Tree2_11 = true := by decide
lemma s62B3Tree2_12_ok :
    s62B3CheckTree 79575 89837 2 30000 45000 s62B3Tree2_12 = true := by decide
lemma s62B3Tree2_13_ok :
    s62B3CheckTree 89837 100100 2 30000 45000 s62B3Tree2_13 = true := by decide
lemma s62B3Tree2_14_ok :
    s62B3CheckTree 79575 100100 2 45000 60000 s62B3Tree2_14 = true := by decide

noncomputable section

private lemma s62_q4_spinors_of_q4_mul {a b : ℂ} (ha : 0 < -a.im) (hb : 0 < -b.im)
    (hre : 0 < (a * b).re) (him : (a * b).im < 0) : 0 < a.re ∧ 0 < b.re := by
  rw [Complex.mul_re] at hre
  rw [Complex.mul_im] at him
  by_cases ha0 : 0 < a.re
  · by_cases hb0 : 0 < b.re
    · exact ⟨ha0, hb0⟩
    · push Not at hb0; nlinarith
  · push Not at ha0
    have hb_neg : b.re < 0 := by nlinarith
    nlinarith

lemma s62_invariantTube11D3_mul_exp_neg_I_of_q4 {W : Fin 3 → ℂ} (hW : W ∈ invariantTube11D3)
    (hW0 : 0 < (W 0).re ∧ (W 0).im < 0) (hW1 : 0 < (W 1).re ∧ (W 1).im < 0)
    {α : ℝ} (hα : α ∈ Set.Icc 0 (Real.pi / 2)) :
    (fun k => Complex.exp (-(α : ℂ) * Complex.I) * W k) ∈ invariantTube11D3 := by
  rcases hW with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0_eq, hW1_eq, hW2_eq⟩
  rw [hW0_eq] at hW0
  rw [hW1_eq] at hW1
  have ⟨hζ₁_re, hζ₂_re⟩ := s62_q4_spinors_of_q4_mul hζ₁ hζ₂ hW0.1 hW0.2
  have ⟨hξ₁_re, hξ₂_re⟩ := s62_q4_spinors_of_q4_mul hξ₁ hξ₂ hW1.1 hW1.2
  let rot : ℂ := Complex.exp (((-(α / 2) : ℝ) : ℂ) * Complex.I)
  have hrot_sq : rot * rot = Complex.exp (-(α : ℂ) * Complex.I) := by
    dsimp [rot]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcos_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα.1], by linarith [Real.pi_pos, hα.2]⟩
  have hsin_nn : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith [hα.1], by linarith [Real.pi_pos, hα.2]⟩
  have hrot_eq : rot = (Real.cos (α / 2) : ℂ) - (Real.sin (α / 2) : ℂ) * Complex.I := by
    dsimp [rot]; rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hrot_im : ∀ v : ℂ, 0 < v.re → 0 < -v.im → 0 < -(rot * v).im := by
    intro v hvre hvim
    have hre_rot : rot.re = Real.cos (α / 2) := by
      rw [hrot_eq]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]
      ring
    have him_rot : rot.im = -Real.sin (α / 2) := by
      rw [hrot_eq]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re]
      ring
    rw [Complex.mul_im, hre_rot, him_rot]; nlinarith
  refine ⟨rot * ζ₁, rot * ζ₂, rot * ξ₁, rot * ξ₂,
    hrot_im ζ₁ hζ₁_re hζ₁, hrot_im ζ₂ hζ₂_re hζ₂, hrot_im ξ₁ hξ₁_re hξ₁, hrot_im ξ₂ hξ₂_re hξ₂,
    ?_, ?_, ?_⟩
  · dsimp only; rw [hW0_eq, ← hrot_sq]; ring
  · dsimp only; rw [hW1_eq, ← hrot_sq]; ring
  · dsimp only; rw [hW2_eq, ← hrot_sq]; ring

def s62Norm1 (w : ℂ) : ℝ := |w.re| + |w.im|

lemma s62_norm_le_norm1 (w : ℂ) : ‖w‖ ≤ s62Norm1 w := by
  have hsq : ‖w‖ ^ 2 ≤ s62Norm1 w ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, s62Norm1]
    nlinarith [abs_nonneg w.re, abs_nonneg w.im, sq_abs w.re, sq_abs w.im]
  have hnn : 0 ≤ s62Norm1 w := add_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith [norm_nonneg w]

lemma s62_norm1_le (w : ℂ) : s62Norm1 w ≤ (71 / 50 : ℝ) * ‖w‖ := by
  have hsq : s62Norm1 w ^ 2 ≤ ((71 / 50 : ℝ) * ‖w‖) ^ 2 := by
    rw [s62Norm1, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h2ab : 2 * |w.re| * |w.im| ≤ w.re ^ 2 + w.im ^ 2 := by
      nlinarith [sq_nonneg (|w.re| - |w.im|), sq_abs w.re, sq_abs w.im]
    nlinarith [h2ab, sq_abs w.re, sq_abs w.im]
  have hnn : 0 ≤ s62Norm1 w := add_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith [norm_nonneg w]

lemma s62_norm1_nonneg (w : ℂ) : 0 ≤ s62Norm1 w :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma s62_re_le_norm1 (w : ℂ) : |w.re| ≤ s62Norm1 w :=
  le_add_of_nonneg_right (abs_nonneg _)

private lemma s62_im_le_norm1 (w : ℂ) : |w.im| ≤ s62Norm1 w :=
  le_add_of_nonneg_left (abs_nonneg _)

lemma s62_norm1_add (a b : ℂ) : s62Norm1 (a + b) ≤ s62Norm1 a + s62Norm1 b := by
  simp only [s62Norm1, Complex.add_re, Complex.add_im]
  linarith [abs_add_le a.re b.re, abs_add_le a.im b.im]

lemma s62_norm1_neg (a : ℂ) : s62Norm1 (-a) = s62Norm1 a := by
  simp [s62Norm1, abs_neg]

lemma s62_norm1_sub (a b : ℂ) : s62Norm1 (a - b) ≤ s62Norm1 a + s62Norm1 b := by
  rw [sub_eq_add_neg]; simpa [s62_norm1_neg] using s62_norm1_add a (-b)

lemma s62_norm1_mul (a b : ℂ) : s62Norm1 (a * b) ≤ s62Norm1 a * s62Norm1 b := by
  simp only [s62Norm1, Complex.mul_re, Complex.mul_im]
  have h1 : |a.re * b.re - a.im * b.im| ≤ |a.re| * |b.re| + |a.im| * |b.im| := by
    calc |a.re * b.re - a.im * b.im|
        ≤ |a.re * b.re| + |a.im * b.im| := abs_sub _ _
      _ = |a.re| * |b.re| + |a.im| * |b.im| := by rw [abs_mul, abs_mul]
  have h2 : |a.re * b.im + a.im * b.re| ≤ |a.re| * |b.im| + |a.im| * |b.re| := by
    calc |a.re * b.im + a.im * b.re|
        ≤ |a.re * b.im| + |a.im * b.re| := abs_add_le _ _
      _ = |a.re| * |b.im| + |a.im| * |b.re| := by rw [abs_mul, abs_mul]
  linarith

lemma s62_norm1_ofReal_mul (r : ℝ) (a : ℂ) :
    s62Norm1 ((r : ℂ) * a) = |r| * s62Norm1 a := by
  simp [s62Norm1, abs_mul]; ring

def s62Scale (x : Int) : ℝ := (x : ℝ) / 1000000

def s62ToC (z : S62C) : ℂ := (s62Scale z.1 : ℂ) + (s62Scale z.2 : ℂ) * Complex.I

private lemma s62Scale_pos_of_pos {x : Int} (hx : 0 < x) : 0 < s62Scale x := by
  dsimp [s62Scale]; exact div_pos (by exact_mod_cast hx) (by norm_num)

lemma s62Scale_nonneg {x : Int} (hx : 0 ≤ x) : 0 ≤ s62Scale x := by
  dsimp [s62Scale]; exact div_nonneg (by exact_mod_cast hx) (by norm_num)

lemma s62Scale_add (a b : Int) : s62Scale (a + b) = s62Scale a + s62Scale b := by
  dsimp [s62Scale]; push_cast; ring

lemma s62Scale_sub (a b : Int) : s62Scale (a - b) = s62Scale a - s62Scale b := by
  dsimp [s62Scale]; push_cast; ring

private lemma s62Scale_mul (a b : Int) :
    s62Scale a * s62Scale b = s62Scale (a * b) / 1000000 := by
  dsimp [s62Scale]; push_cast; ring

lemma s62_toC_add (a b : S62C) : s62ToC (s62Cadd a b) = s62ToC a + s62ToC b := by
  apply Complex.ext <;> simp [s62ToC, s62Cadd, s62Scale_add]

private lemma s62_toC_sub (a b : S62C) : s62ToC (s62Csub a b) = s62ToC a - s62ToC b := by
  apply Complex.ext <;> simp [s62ToC, s62Csub, s62Scale_sub]

lemma s62_norm1_toC (z : S62C) : s62Norm1 (s62ToC z) = s62Scale (s62CL1 z) := by
  have h1 : |(s62Scale z.1 : ℝ)| = s62Scale (s62Abs z.1) := by
    dsimp [s62Scale, s62Abs]; split_ifs with h
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000), abs_of_neg (by exact_mod_cast h)]
      push_cast; ring
    · push Not at h
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000),
        abs_of_nonneg (by exact_mod_cast h)]
  have h2 : |(s62Scale z.2 : ℝ)| = s62Scale (s62Abs z.2) := by
    dsimp [s62Scale, s62Abs]; split_ifs with h
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000), abs_of_neg (by exact_mod_cast h)]
      push_cast; ring
    · push Not at h
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000),
        abs_of_nonneg (by exact_mod_cast h)]
  simp only [s62Norm1, s62ToC, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, mul_one, zero_add]
  rw [h1, h2, ← s62Scale_add]; rfl

lemma s62_abs_ediv_sub_le {n d : Int} (hd : 0 < d) :
    |((n / d : Int) : ℝ) - (n : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmod_nn : (0 : ℝ) ≤ ((n % d : Int) : ℝ) := by
    exact_mod_cast Int.emod_nonneg n (by omega)
  have hmod_lt : ((n % d : Int) : ℝ) < (d : ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos n hd
  have hed : (d : ℝ) * ((n / d : Int) : ℝ) + ((n % d : Int) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.mul_ediv_add_emod n d
  have hdm : ((n : ℝ) / (d : ℝ)) * (d : ℝ) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hd_r.ne'
  rw [abs_le]
  constructor <;> nlinarith only [hed, hdm, hmod_nn, hmod_lt, hd_r]

lemma s62_real_div_le_ediv_add_one {n d : Int} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ (((n / d + 1 : Int) : ℝ)) := by
  have h := (abs_le.mp (s62_abs_ediv_sub_le (n := n) hd)).1
  push_cast; linarith only [h]

lemma s62_real_div_lt_ediv_add_one {n d : Int} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) < (((n / d + 1 : Int) : ℝ)) := by
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hmod_lt : ((n % d : Int) : ℝ) < (d : ℝ) := by exact_mod_cast Int.emod_lt_of_pos n hd
  have hed : (d : ℝ) * ((n / d : Int) : ℝ) + ((n % d : Int) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.mul_ediv_add_emod n d
  have hdm : ((n : ℝ) / (d : ℝ)) * (d : ℝ) = (n : ℝ) := div_mul_cancel₀ (n : ℝ) hd_r.ne'
  push_cast; nlinarith only [hed, hdm, hmod_lt, hd_r]

private lemma s62_scale_ediv_le {n d : Int} (hd : 0 < d) :
    s62Scale (n / d) ≤ s62Scale n / (d : ℝ) ∧
      s62Scale n / (d : ℝ) - s62Scale 1 ≤ s62Scale (n / d) := by
  have h := abs_le.mp (s62_abs_ediv_sub_le (n := n) hd)
  have hed : (d : ℝ) * ((n / d : Int) : ℝ) + ((n % d : Int) : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.mul_ediv_add_emod n d
  have hmod_nn : (0 : ℝ) ≤ ((n % d : Int) : ℝ) := by
    exact_mod_cast Int.emod_nonneg n (by omega)
  have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  dsimp [s62Scale]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hed, hmod_nn, hd_r]
  · have h1 : (n : ℝ) / (d : ℝ) - 1 ≤ ((n / d : Int) : ℝ) := by linarith only [h.1]
    have h2 : (n : ℝ) / 1000000 / (d : ℝ) = ((n : ℝ) / (d : ℝ)) / 1000000 := by ring
    linarith only [h1, h2]

lemma s62_norm1_cmulD_sub (a b : S62C) :
    s62Norm1 (s62ToC (s62CmulD a b) - s62ToC a * s62ToC b) ≤ s62Scale 2 := by
  have hd : (0 : Int) < s62D := by decide
  have h1 := s62_abs_ediv_sub_le (n := a.1 * b.1 - a.2 * b.2) hd
  have h2 := s62_abs_ediv_sub_le (n := a.1 * b.2 + a.2 * b.1) hd
  have hre : |(s62ToC (s62CmulD a b) - s62ToC a * s62ToC b).re| ≤ s62Scale 1 := by
    have heq : (s62ToC (s62CmulD a b) - s62ToC a * s62ToC b).re =
        ((((a.1 * b.1 - a.2 * b.2) / s62D : Int) : ℝ) -
          ((a.1 * b.1 - a.2 * b.2 : Int) : ℝ) / (s62D : ℝ)) / 1000000 := by
      simp [s62ToC, s62CmulD, s62Scale, s62D]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    dsimp [s62Scale]; linarith only [h1]
  have him : |(s62ToC (s62CmulD a b) - s62ToC a * s62ToC b).im| ≤ s62Scale 1 := by
    have heq : (s62ToC (s62CmulD a b) - s62ToC a * s62ToC b).im =
        ((((a.1 * b.2 + a.2 * b.1) / s62D : Int) : ℝ) -
          ((a.1 * b.2 + a.2 * b.1 : Int) : ℝ) / (s62D : ℝ)) / 1000000 := by
      simp [s62ToC, s62CmulD, s62Scale, s62D]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    dsimp [s62Scale]; linarith only [h2]
  dsimp [s62Norm1, s62Scale] at hre him ⊢
  linarith only [hre, him]

lemma s62_exp_sub_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z)‖ ≤ ‖z‖ ^ 2 := by
  have h := Complex.exp_bound hz (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) = 1 + z := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
  have hc : ((Nat.succ 2 : ℕ) : ℝ) * (((Nat.factorial 2 : ℕ) : ℝ) * (2 : ℕ))⁻¹ = 3 / 4 := by
    norm_num [Nat.factorial]
  rw [hsum, hc] at h
  have hnn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
  linarith only [h, hnn]

lemma s62_exp_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  have h := s62_exp_sub_one_sub_le (by linarith only [hz] : ‖z‖ ≤ 1)
  have htri : ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z - (1 + z)‖ + ‖z‖ := by
    calc ‖Complex.exp z - 1‖ = ‖(Complex.exp z - (1 + z)) + z‖ := by ring_nf
      _ ≤ ‖Complex.exp z - (1 + z)‖ + ‖z‖ := norm_add_le _ _
  have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z, hz]
  linarith only [htri, h, hsq]

lemma s62_exp_t4_bound {h : ℂ} (hh : ‖h‖ ≤ 1) :
    ‖Complex.exp h - (1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24)‖ ≤ ‖h‖ ^ 4 / 100 := by
  have hb := Complex.exp_bound hh (n := 5) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 5, h ^ m / (m.factorial : ℂ)) =
      1 + h + h ^ 2 / 2 + h ^ 3 / 6 + h ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul]
    ring
  have hc : ((Nat.succ 5 : ℕ) : ℝ) * (((Nat.factorial 5 : ℕ) : ℝ) * (5 : ℕ))⁻¹ = 1 / 100 := by
    norm_num [Nat.factorial]
  rw [hsum, hc] at hb
  have h5 : ‖h‖ ^ 5 ≤ ‖h‖ ^ 4 := by
    have hp : ‖h‖ ^ 5 = ‖h‖ ^ 4 * ‖h‖ := by ring
    rw [hp]
    nlinarith [pow_nonneg (norm_nonneg h) 4, hh]
  linarith only [hb, h5]

lemma s62_circle_param_approx {ch alo ahi bc : Int} {u : ℂ}
    (hch : s62InCircleChart ch.toNat u) (hch_nn : 0 ≤ ch) (hch_le : ch ≤ 3)
    (hbc_lo : 500000 ≤ bc) (halo_hi : alo ≤ ahi)
    (ha_rng : if ch = 0 ∨ ch = 1 then
        (alo : ℝ) / 100000 ≤ u.re ∧ u.re ≤ (ahi : ℝ) / 100000
      else (alo : ℝ) / 100000 ≤ u.im ∧ u.im ≤ (ahi : ℝ) / 100000) :
    let rr := s62CircleRem alo ahi ch bc
    ∃ δa : ℝ, |δa| ≤ s62Scale (5 * (ahi - alo)) ∧
      s62Norm1 (u - s62ToC (s62EvalUc ch alo ahi bc)) ≤ s62Scale rr.2 ∧
      s62Norm1 (u - s62ToC (s62EvalUc ch alo ahi bc) -
        (δa : ℂ) * s62ToC (s62EvalTau ch alo ahi bc)) ≤ s62Scale rr.1 := by
  intro rr
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hs := hch.1
    rw [Metric.mem_sphere, dist_zero_right] at hs
    have hns := (Complex.normSq_eq_norm_sq u).symm
    rw [Complex.normSq_apply, hs, one_pow] at hns
    linarith only [hns]
  have hbc_pos : (0 : ℝ) < s62Scale bc := s62Scale_pos_of_pos (by omega)
  let ac : Int := 5 * (alo + ahi)
  let da : Int := 5 * (ahi - alo)
  have hda_nn : 0 ≤ da := by dsimp [da]; omega
  let lb : Int := if ch < 2 then 600000 else 800000
  let diff : Int := s62Abs (s62D * s62D - ac * ac - bc * bc)
  let numDb : Int := diff + 2 * s62Abs ac * da + da * da
  let db : Int := numDb / (lb + bc) + 1
  let numRem : Int := diff + da * da + db * db
  let remB : Int := numRem / (2 * bc) + 1
  have hrr_eq : rr = (remB + da / s62D + 1, da + db) := rfl
  have h_helper : ∀ (a b : ℝ) (bsign : ℝ), bsign = 1 ∨ bsign = -1 →
      a ^ 2 + b ^ 2 = 1 → (alo : ℝ) / 100000 ≤ a → a ≤ (ahi : ℝ) / 100000 →
      s62Scale lb ≤ bsign * b →
      ∃ δa : ℝ, |δa| ≤ s62Scale da ∧ |b - bsign * s62Scale bc| ≤ s62Scale db ∧
        |(b - bsign * s62Scale bc) + bsign * (s62Scale ac / s62Scale bc) * δa| ≤
          s62Scale remB ∧
        a - s62Scale ac = δa := by
    intro a b bsign hbs_eq hsq_ab ha_l ha_u hb_lb
    have ha_abs : |a - s62Scale ac| ≤ s62Scale da := by
      dsimp [s62Scale, ac, da]; push_cast; rw [abs_le]
      constructor <;> linarith only [ha_l, ha_u]
    have hsum_lb : s62Scale (lb + bc) ≤ bsign * b + s62Scale bc := by
      rw [s62Scale_add]; linarith only [hb_lb]
    have hsum_pos : 0 < bsign * b + s62Scale bc :=
      lt_of_lt_of_le (s62Scale_pos_of_pos (by dsimp [lb]; split_ifs <;> omega)) hsum_lb
    have h_id_b : (bsign * b - s62Scale bc) * (bsign * b + s62Scale bc) =
        (1 - s62Scale ac ^ 2 - s62Scale bc ^ 2) - 2 * s62Scale ac * (a - s62Scale ac) -
          (a - s62Scale ac) ^ 2 := by
      have hbs2 : bsign ^ 2 = 1 := by rcases hbs_eq with rfl | rfl <;> ring
      nlinarith only [hsq_ab, hbs2]
    have h1_diff : |1 - s62Scale ac ^ 2 - s62Scale bc ^ 2| = s62Scale diff / 1000000 := by
      dsimp [s62Scale, diff, s62Abs, s62D]
      split_ifs with h
      · have h' : (1000000 : ℝ) * 1000000 - (ac : ℝ) * ac - bc * bc < 0 := by exact_mod_cast h
        rw [abs_of_neg (by nlinarith only [h'] : 1 - ((ac : ℝ) / 1000000) ^ 2 -
          ((bc : ℝ) / 1000000) ^ 2 < 0)]
        push_cast; ring
      · push Not at h
        have h' : 0 ≤ (1000000 : ℝ) * 1000000 - (ac : ℝ) * ac - bc * bc := by exact_mod_cast h
        rw [abs_of_nonneg (by nlinarith only [h'] : 0 ≤ 1 - ((ac : ℝ) / 1000000) ^ 2 -
          ((bc : ℝ) / 1000000) ^ 2)]
        push_cast; ring
    have ha_sq : (a - s62Scale ac) ^ 2 ≤ s62Scale da ^ 2 := by
      have h' := abs_le.mp ha_abs
      exact sq_le_sq' (by linarith only [h'.1, s62Scale_nonneg hda_nn]) h'.2
    have h_num_le : |bsign * b - s62Scale bc| * (bsign * b + s62Scale bc) ≤
        s62Scale numDb / 1000000 := by
      rw [← abs_of_pos hsum_pos, ← abs_mul, h_id_b]
      have hac_abs : |s62Scale ac| = s62Scale (s62Abs ac) := by
        dsimp [s62Scale, s62Abs]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
        split_ifs with h
        · rw [abs_of_neg (by exact_mod_cast h : (ac : ℝ) < 0)]; push_cast; ring
        · push Not at h; rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ ac)]
      have h_abs_ac_nn : 0 ≤ 2 * s62Scale (s62Abs ac) := by
        have hs : 0 ≤ s62Scale (s62Abs ac) :=
          s62Scale_nonneg (by dsimp [s62Abs]; split_ifs <;> omega)
        linarith only [hs]
      have h_mid : |2 * s62Scale ac * (a - s62Scale ac)| ≤
          2 * s62Scale (s62Abs ac) * s62Scale da := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, hac_abs]
        exact mul_le_mul_of_nonneg_left ha_abs (by linarith only [h_abs_ac_nn])
      have h_tri : |(1 - s62Scale ac ^ 2 - s62Scale bc ^ 2) - 2 * s62Scale ac * (a - s62Scale ac) -
          (a - s62Scale ac) ^ 2| ≤
          |1 - s62Scale ac ^ 2 - s62Scale bc ^ 2| + |2 * s62Scale ac * (a - s62Scale ac)| +
            |(a - s62Scale ac) ^ 2| := by
        calc |(1 - s62Scale ac ^ 2 - s62Scale bc ^ 2) - 2 * s62Scale ac * (a - s62Scale ac) -
                (a - s62Scale ac) ^ 2|
            ≤ |(1 - s62Scale ac ^ 2 - s62Scale bc ^ 2) - 2 * s62Scale ac * (a - s62Scale ac)| +
                |(a - s62Scale ac) ^ 2| := abs_sub _ _
          _ ≤ (|1 - s62Scale ac ^ 2 - s62Scale bc ^ 2| +
                |2 * s62Scale ac * (a - s62Scale ac)|) + |(a - s62Scale ac) ^ 2| := by
              gcongr; exact abs_sub _ _
      rw [abs_sq] at h_tri
      have h_eq_num : s62Scale diff / 1000000 + 2 * s62Scale (s62Abs ac) * s62Scale da +
          s62Scale da ^ 2 = s62Scale numDb / 1000000 := by
        dsimp [s62Scale, numDb]; push_cast; ring
      linarith only [h_tri, h1_diff, h_mid, ha_sq, h_eq_num]
    have h_b_eq : |bsign * b - s62Scale bc| = |b - bsign * s62Scale bc| := by
      rcases hbs_eq with rfl | rfl
      · simp
      · rw [show (-1 : ℝ) * b - s62Scale bc = -(b - (-1 : ℝ) * s62Scale bc) by ring, abs_neg]
    have h_db_bound : |bsign * b - s62Scale bc| ≤ s62Scale db := by
      have h1 : |bsign * b - s62Scale bc| * s62Scale (lb + bc) ≤
          |bsign * b - s62Scale bc| * (bsign * b + s62Scale bc) :=
        mul_le_mul_of_nonneg_left hsum_lb (abs_nonneg _)
      have h2 : |bsign * b - s62Scale bc| * s62Scale (lb + bc) ≤ s62Scale numDb / 1000000 :=
        le_trans h1 h_num_le
      have hlbc : (0 : ℝ) < (lb + bc : Int) := by
        exact_mod_cast (by dsimp [lb]; split_ifs <;> omega : (0 : Int) < lb + bc)
      have h3 : |bsign * b - s62Scale bc| ≤ s62Scale numDb / ((lb + bc : Int) : ℝ) := by
        dsimp [s62Scale] at h2 ⊢; rw [le_div_iff₀ hlbc]; nlinarith only [h2]
      have hed := s62_real_div_le_ediv_add_one (n := numDb) (d := lb + bc)
        (by dsimp [lb]; split_ifs <;> omega)
      have h_reassoc : s62Scale numDb / ((lb + bc : Int) : ℝ) =
          ((numDb : ℝ) / ((lb + bc : Int) : ℝ)) / 1000000 := by
        dsimp [s62Scale]; ring
      have h4 : s62Scale numDb / ((lb + bc : Int) : ℝ) ≤ s62Scale db := by
        rw [h_reassoc]; dsimp [s62Scale, db]; linarith only [hed]
      linarith only [h3, h4]
    refine ⟨a - s62Scale ac, ha_abs, by rw [← h_b_eq]; exact h_db_bound, ?_, rfl⟩
    have hbs2 : bsign ^ 2 = 1 := by rcases hbs_eq with rfl | rfl <;> ring
    have h_tan := s62_circle_tangent_rem (a := a) (b := bsign * b) (ac := s62Scale ac)
      (bc := s62Scale bc) (da := s62Scale da) (db := s62Scale db)
      (by nlinarith only [hsq_ab, hbs2]) ha_abs h_db_bound hbc_pos
    have h_eq_rem : (|1 - s62Scale ac ^ 2 - s62Scale bc ^ 2| + s62Scale da ^ 2 +
        s62Scale db ^ 2) / (2 * s62Scale bc) = s62Scale numRem / ((2 * bc : Int) : ℝ) := by
      rw [h1_diff]; dsimp [s62Scale, numRem]; push_cast; field_simp
    have hed_rem := s62_real_div_le_ediv_add_one (n := numRem) (d := 2 * bc) (by omega)
    have h_reassoc_r : s62Scale numRem / ((2 * bc : Int) : ℝ) =
        ((numRem : ℝ) / ((2 * bc : Int) : ℝ)) / 1000000 := by
      dsimp [s62Scale]; ring
    have h_rem_le : s62Scale numRem / ((2 * bc : Int) : ℝ) ≤ s62Scale remB := by
      rw [h_reassoc_r]; dsimp [s62Scale, remB]; linarith only [hed_rem]
    have h_sign_tan : |(b - bsign * s62Scale bc) + bsign * (s62Scale ac / s62Scale bc) *
        (a - s62Scale ac)| =
        |(bsign * b - s62Scale bc) + (s62Scale ac / s62Scale bc) * (a - s62Scale ac)| := by
      rcases hbs_eq with rfl | rfl
      · simp
      · rw [show (b - (-1 : ℝ) * s62Scale bc) + (-1 : ℝ) * (s62Scale ac / s62Scale bc) *
            (a - s62Scale ac) = -(((-1 : ℝ) * b - s62Scale bc) +
            (s62Scale ac / s62Scale bc) * (a - s62Scale ac)) by ring, abs_neg]
    linarith only [h_tan, h_eq_rem, h_rem_le, h_sign_tan]
  let slope : Int := (ac * s62D) / bc
  have hslope_err : |s62Scale ac / s62Scale bc - s62Scale slope| ≤ 1 / 1000000 := by
    have hed := s62_abs_ediv_sub_le (n := ac * s62D) (d := bc) (by omega)
    have h_eq : s62Scale ac / s62Scale bc - s62Scale slope =
        (((ac * s62D : Int) : ℝ) / (bc : ℝ) - (slope : ℝ)) / 1000000 := by
      dsimp [s62Scale, slope, s62D]; push_cast; field_simp [hbc_pos.ne']
    rw [h_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000), abs_sub_comm]
    linarith only [hed]
  have h_da_err : ∀ δa : ℝ, |δa| ≤ s62Scale da →
      |(s62Scale ac / s62Scale bc - s62Scale slope) * δa| ≤ s62Scale (da / s62D + 1) := by
    intro δa hδa
    have h1 : |(s62Scale ac / s62Scale bc - s62Scale slope) * δa| ≤
        (1 / 1000000 : ℝ) * s62Scale da := by
      rw [abs_mul]; exact mul_le_mul hslope_err hδa (abs_nonneg _) (by positivity)
    have h2 : (1 / 1000000 : ℝ) * s62Scale da =
        ((da : ℝ) / (s62D : ℝ)) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    have hed := s62_real_div_le_ediv_add_one (n := da) (d := s62D) (by decide)
    have h3 : ((da : ℝ) / (s62D : ℝ)) / 1000000 ≤ s62Scale (da / s62D + 1) := by
      dsimp [s62Scale, s62D] at hed ⊢; push_cast at hed ⊢; linarith only [hed]
    linarith only [h1, h2, h3]
  have hrr1 : s62Scale rr.1 = s62Scale remB + s62Scale (da / s62D + 1) := by
    rw [hrr_eq]; dsimp [s62Scale]; push_cast; ring
  have hch_cases : ch = 0 ∨ ch = 1 ∨ ch = 2 ∨ ch = 3 := by omega
  rcases hch_cases with rfl | rfl | rfl | rfl
  · have hch0 : -4 / 5 ≤ u.re ∧ u.re ≤ 4 / 5 ∧ 3 / 5 ≤ u.im := by
      simpa [s62InCircleChart] using hch.2
    have ha0 : (alo : ℝ) / 100000 ≤ u.re ∧ u.re ≤ (ahi : ℝ) / 100000 := by simpa using ha_rng
    obtain ⟨δa, hδa, hdb, htan, heq⟩ := h_helper u.re u.im 1 (Or.inl rfl) hu_sq ha0.1 ha0.2
      (by dsimp [lb, s62Scale]; linarith [hch0.2.2])
    have huc : s62ToC (s62EvalUc 0 alo ahi bc) =
        (s62Scale ac : ℂ) + (s62Scale bc : ℂ) * Complex.I := by
      simp [s62EvalUc, s62ToC, ac]
    refine ⟨δa, hδa, ?_, ?_⟩
    · rw [huc]
      simp only [s62Norm1, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, add_zero,
        Complex.sub_im, Complex.add_im, Complex.mul_im, mul_one, zero_add]
      rw [hrr_eq, s62Scale_add, heq]
      have hdb' : |u.im - s62Scale bc| ≤ s62Scale db := by simpa using hdb
      linarith only [hδa, hdb']
    · have htau : s62ToC (s62EvalTau 0 alo ahi bc) =
          (1 : ℂ) - (s62Scale slope : ℂ) * Complex.I := by
        simp only [s62EvalTau, beq_iff_eq, ↓reduceIte, s62ToC, s62Scale, s62D]
        apply Complex.ext
        · simp
        · simp [slope, ac, s62D]; ring
      rw [huc, htau]
      simp only [s62Norm1, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, add_zero,
        Complex.one_re, mul_one, sub_zero, Complex.sub_im, Complex.add_im, Complex.mul_im,
        Complex.one_im, zero_add]
      have hre0 : u.re - s62Scale ac - (δa - 0 * (0 - s62Scale slope)) = 0 := by linarith only [heq]
      rw [hre0, abs_zero, zero_add, hrr1]
      have hid : u.im - s62Scale bc - δa * (0 - s62Scale slope) =
          ((u.im - 1 * s62Scale bc) + 1 * (s62Scale ac / s62Scale bc) * δa) -
            (s62Scale ac / s62Scale bc - s62Scale slope) * δa := by ring
      rw [hid]
      have htri := abs_sub ((u.im - 1 * s62Scale bc) + 1 * (s62Scale ac / s62Scale bc) * δa)
        ((s62Scale ac / s62Scale bc - s62Scale slope) * δa)
      linarith only [htri, htan, h_da_err δa hδa]
  · have hch1 : -4 / 5 ≤ u.re ∧ u.re ≤ 4 / 5 ∧ u.im ≤ -3 / 5 := by
      simpa [s62InCircleChart] using hch.2
    have ha1 : (alo : ℝ) / 100000 ≤ u.re ∧ u.re ≤ (ahi : ℝ) / 100000 := by simpa using ha_rng
    obtain ⟨δa, hδa, hdb, htan, heq⟩ := h_helper u.re u.im (-1) (Or.inr rfl) hu_sq ha1.1 ha1.2
      (by dsimp [lb, s62Scale]; linarith [hch1.2.2])
    have huc : s62ToC (s62EvalUc 1 alo ahi bc) =
        (s62Scale ac : ℂ) - (s62Scale bc : ℂ) * Complex.I := by
      simp [s62EvalUc, s62ToC, ac, s62Scale]; ring
    refine ⟨δa, hδa, ?_, ?_⟩
    · rw [huc]
      simp only [s62Norm1, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, sub_zero, Complex.sub_im,
        Complex.mul_im, mul_one]
      rw [hrr_eq, s62Scale_add, heq]
      have hdb' : |u.im - (0 - (s62Scale bc + 0))| ≤ s62Scale db := by
        simpa [neg_one_mul] using hdb
      linarith only [hδa, hdb']
    · have htau : s62ToC (s62EvalTau 1 alo ahi bc) =
          (1 : ℂ) + (s62Scale slope : ℂ) * Complex.I := by
        simp only [s62EvalTau, s62ToC, s62Scale, s62D]
        apply Complex.ext <;> simp [slope, ac, s62D]
      rw [huc, htau]
      simp only [s62Norm1, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, add_zero,
        Complex.one_re, mul_one, sub_zero, Complex.sub_im, Complex.add_im, Complex.mul_im,
        Complex.one_im, zero_add]
      have hre0 : u.re - s62Scale ac - (δa - 0 * s62Scale slope) = 0 := by linarith only [heq]
      rw [hre0, abs_zero, zero_add, hrr1]
      have hid : u.im - (0 - s62Scale bc) - δa * s62Scale slope =
          ((u.im - (-1) * s62Scale bc) + (-1) * (s62Scale ac / s62Scale bc) * δa) +
            (s62Scale ac / s62Scale bc - s62Scale slope) * δa := by ring
      rw [hid]
      have htri := abs_add_le
        ((u.im - (-1) * s62Scale bc) + (-1) * (s62Scale ac / s62Scale bc) * δa)
        ((s62Scale ac / s62Scale bc - s62Scale slope) * δa)
      linarith only [htri, htan, h_da_err δa hδa]
  · have hch2 : -3 / 5 ≤ u.im ∧ u.im ≤ 3 / 5 ∧ 4 / 5 ≤ u.re := by
      simpa [s62InCircleChart] using hch.2
    have ha2 : (alo : ℝ) / 100000 ≤ u.im ∧ u.im ≤ (ahi : ℝ) / 100000 := by simpa using ha_rng
    obtain ⟨δa, hδa, hdb, htan, heq⟩ := h_helper u.im u.re 1 (Or.inl rfl) (by linarith [hu_sq])
      ha2.1 ha2.2 (by dsimp [lb, s62Scale]; linarith [hch2.2.2])
    have huc : s62ToC (s62EvalUc 2 alo ahi bc) =
        (s62Scale bc : ℂ) + (s62Scale ac : ℂ) * Complex.I := by
      simp [s62EvalUc, s62ToC, ac]
    refine ⟨δa, hδa, ?_, ?_⟩
    · rw [huc]
      simp only [s62Norm1, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, add_zero,
        Complex.sub_im, Complex.add_im, Complex.mul_im, mul_one, zero_add]
      rw [hrr_eq, s62Scale_add, heq]
      have hdb' : |u.re - s62Scale bc| ≤ s62Scale db := by simpa using hdb
      linarith only [hδa, hdb']
    · have htau : s62ToC (s62EvalTau 2 alo ahi bc) = -(s62Scale slope : ℂ) + Complex.I := by
        simp only [s62EvalTau, s62ToC, s62Scale, s62D]
        apply Complex.ext
        · simp [slope, ac, s62D]; ring
        · simp
      rw [huc, htau]
      simp only [s62Norm1, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self,
        add_zero, Complex.sub_im, Complex.add_im, Complex.neg_im, neg_zero, Complex.mul_im,
        mul_one, zero_add]
      have him0 : u.im - s62Scale ac - (δa + 0 * -s62Scale slope) = 0 := by linarith only [heq]
      rw [him0, abs_zero, add_zero, hrr1]
      have hid : u.re - s62Scale bc - (δa * -s62Scale slope - 0) =
          ((u.re - 1 * s62Scale bc) + 1 * (s62Scale ac / s62Scale bc) * δa) -
            (s62Scale ac / s62Scale bc - s62Scale slope) * δa := by ring
      rw [hid]
      have htri := abs_sub ((u.re - 1 * s62Scale bc) + 1 * (s62Scale ac / s62Scale bc) * δa)
        ((s62Scale ac / s62Scale bc - s62Scale slope) * δa)
      linarith only [htri, htan, h_da_err δa hδa]
  · have hch3 : -3 / 5 ≤ u.im ∧ u.im ≤ 3 / 5 ∧ u.re ≤ -4 / 5 := by
      simpa [s62InCircleChart] using hch.2
    have ha3 : (alo : ℝ) / 100000 ≤ u.im ∧ u.im ≤ (ahi : ℝ) / 100000 := by simpa using ha_rng
    obtain ⟨δa, hδa, hdb, htan, heq⟩ := h_helper u.im u.re (-1) (Or.inr rfl) (by linarith [hu_sq])
      ha3.1 ha3.2 (by dsimp [lb, s62Scale]; linarith [hch3.2.2])
    have huc : s62ToC (s62EvalUc 3 alo ahi bc) =
        -(s62Scale bc : ℂ) + (s62Scale ac : ℂ) * Complex.I := by
      simp [s62EvalUc, s62ToC, ac, s62Scale]; ring
    refine ⟨δa, hδa, ?_, ?_⟩
    · rw [huc]
      simp only [s62Norm1, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self,
        add_zero, Complex.sub_im, Complex.add_im, Complex.neg_im, neg_zero, Complex.mul_im,
        mul_one, zero_add]
      rw [hrr_eq, s62Scale_add, heq]
      have hdb' : |u.re - (-s62Scale bc)| ≤ s62Scale db := by
        simpa [neg_one_mul] using hdb
      linarith only [hδa, hdb']
    · have htau : s62ToC (s62EvalTau 3 alo ahi bc) = (s62Scale slope : ℂ) + Complex.I := by
        simp only [s62EvalTau, s62ToC, s62Scale, s62D]
        apply Complex.ext <;> simp [slope, ac, s62D]
      rw [huc, htau]
      simp only [s62Norm1, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self,
        add_zero, Complex.sub_im, Complex.add_im, Complex.neg_im, neg_zero, Complex.mul_im,
        mul_one, zero_add]
      have him0 : u.im - s62Scale ac - (δa + 0 * s62Scale slope) = 0 := by linarith only [heq]
      rw [him0, abs_zero, add_zero, hrr1]
      have hid : u.re - -s62Scale bc - (δa * s62Scale slope - 0) =
          ((u.re - (-1) * s62Scale bc) + (-1) * (s62Scale ac / s62Scale bc) * δa) +
            (s62Scale ac / s62Scale bc - s62Scale slope) * δa := by ring
      rw [hid]
      have htri := abs_add_le
        ((u.re - (-1) * s62Scale bc) + (-1) * (s62Scale ac / s62Scale bc) * δa)
        ((s62Scale ac / s62Scale bc - s62Scale slope) * δa)
      linarith only [htri, htan, h_da_err δa hδa]

lemma s62_abs_nonneg_int (x : Int) : 0 ≤ s62Abs x := by
  dsimp [s62Abs]; split_ifs <;> omega

lemma s62_cl1_nonneg (z : S62C) : 0 ≤ s62CL1 z := by
  dsimp [s62CL1]; linarith only [s62_abs_nonneg_int z.1, s62_abs_nonneg_int z.2]

private lemma s62_norm1_I_mul (z : ℂ) : s62Norm1 (Complex.I * z) = s62Norm1 z := by
  simp [s62Norm1, abs_neg, add_comm]

lemma s62_scale_mono {a b : Int} (h : a ≤ b) : s62Scale a ≤ s62Scale b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

lemma s62_ediv_le_ediv {a b d : Int} (hd : 0 < d) (hab : a ≤ b) : a / d ≤ b / d := by
  refine Int.le_ediv_of_mul_le hd ?_
  have ha := Int.mul_ediv_add_emod a d
  have hma := Int.emod_nonneg a hd.ne'
  linarith only [ha, hma, hab]

private lemma s62_ediv_add_le (a b : Int) {d : Int} (hd : 0 < d) :
    a / d + b / d ≤ (a + b) / d := by
  refine Int.le_ediv_of_mul_le hd ?_
  have ha := Int.mul_ediv_add_emod a d
  have hb := Int.mul_ediv_add_emod b d
  have hma := Int.emod_nonneg a hd.ne'
  have hmb := Int.emod_nonneg b hd.ne'
  linarith only [ha, hb, hma, hmb]

private lemma s62_affine_dev {Z : ℂ} {Zc Zt Za : S62C} {δt δa : ℝ} {eZ rt da : Int}
    (hZ : s62Norm1 (Z - (s62ToC Zc + (δt : ℂ) * s62ToC Zt + (δa : ℂ) * s62ToC Za)) ≤ s62Scale eZ)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da) :
    s62Norm1 (Z - s62ToC Zc) ≤ s62Scale ((s62CL1 Zt * rt + s62CL1 Za * da) / s62D + eZ + 1) := by
  have hD_pos : (0 : Int) < s62D := by decide
  have h1 : Z - s62ToC Zc = (Z - (s62ToC Zc + (δt : ℂ) * s62ToC Zt + (δa : ℂ) * s62ToC Za)) +
      ((δt : ℂ) * s62ToC Zt + (δa : ℂ) * s62ToC Za) := by ring
  have h2 : s62Norm1 (Z - s62ToC Zc) ≤ s62Scale eZ +
      |δt| * s62Norm1 (s62ToC Zt) + |δa| * s62Norm1 (s62ToC Za) := by
    rw [h1]
    have ha := s62_norm1_add (Z - (s62ToC Zc + (δt : ℂ) * s62ToC Zt + (δa : ℂ) * s62ToC Za))
      ((δt : ℂ) * s62ToC Zt + (δa : ℂ) * s62ToC Za)
    have hb := s62_norm1_add ((δt : ℂ) * s62ToC Zt) ((δa : ℂ) * s62ToC Za)
    rw [s62_norm1_ofReal_mul, s62_norm1_ofReal_mul] at hb
    linarith only [ha, hb, hZ]
  have h3 : |δt| * s62Norm1 (s62ToC Zt) ≤ s62Scale rt * s62Scale (s62CL1 Zt) := by
    rw [s62_norm1_toC]
    exact mul_le_mul_of_nonneg_right hδt
      (s62Scale_nonneg (by dsimp [s62CL1, s62Abs]; split_ifs <;> omega))
  have h4 : |δa| * s62Norm1 (s62ToC Za) ≤ s62Scale da * s62Scale (s62CL1 Za) := by
    rw [s62_norm1_toC]
    exact mul_le_mul_of_nonneg_right hδa
      (s62Scale_nonneg (by dsimp [s62CL1, s62Abs]; split_ifs <;> omega))
  have hm1 : s62Scale rt * s62Scale (s62CL1 Zt) =
      ((s62CL1 Zt * rt : Int) : ℝ) / 1000000 / 1000000 := by
    dsimp [s62Scale]; push_cast; ring
  have hm2 : s62Scale da * s62Scale (s62CL1 Za) =
      ((s62CL1 Za * da : Int) : ℝ) / 1000000 / 1000000 := by
    dsimp [s62Scale]; push_cast; ring
  have hed := s62_real_div_le_ediv_add_one (n := s62CL1 Zt * rt + s62CL1 Za * da) hD_pos
  have h_comb : ((s62CL1 Zt * rt : Int) : ℝ) / 1000000 / 1000000 +
      ((s62CL1 Za * da : Int) : ℝ) / 1000000 / 1000000 ≤
      s62Scale ((s62CL1 Zt * rt + s62CL1 Za * da) / s62D + 1) := by
    dsimp [s62Scale, s62D] at hed ⊢; push_cast at hed ⊢; linarith only [hed]
  have h5 : s62Scale ((s62CL1 Zt * rt + s62CL1 Za * da) / s62D + 1) + s62Scale eZ ≤
      s62Scale ((s62CL1 Zt * rt + s62CL1 Za * da) / s62D + eZ + 1) := by
    dsimp [s62Scale]; push_cast; linarith
  linarith only [h2, h3, h4, hm1, hm2, h_comb, h5]

private lemma s62_affine_mul_tight {X Y : ℂ} {Xc Xt Xa Yc Yt Ya : S62C}
    {δt δa : ℝ} {rt da eX eY dX dY : Int}
    (hX : s62Norm1 (X - (s62ToC Xc + (δt : ℂ) * s62ToC Xt + (δa : ℂ) * s62ToC Xa)) ≤ s62Scale eX)
    (hY : s62Norm1 (Y - (s62ToC Yc + (δt : ℂ) * s62ToC Yt + (δa : ℂ) * s62ToC Ya)) ≤ s62Scale eY)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hrt_le : rt ≤ s62D) (hda_le : da ≤ s62D) (heX : 0 ≤ eX)
    (hdX_le : s62Norm1 (X - s62ToC Xc) ≤ s62Scale dX)
    (hdY_le : s62Norm1 (Y - s62ToC Yc) ≤ s62Scale dY)
    (hdX_nn : 0 ≤ dX) :
    let Pc := s62CmulD Xc Yc
    let Pt := s62Cadd (s62CmulD Xt Yc) (s62CmulD Xc Yt)
    let Pa := s62Cadd (s62CmulD Xa Yc) (s62CmulD Xc Ya)
    let eP := (dX * dY + eX * s62CL1 Yc + eY * s62CL1 Xc) / s62D + 11
    s62Norm1 (X * Y - (s62ToC Pc + (δt : ℂ) * s62ToC Pt + (δa : ℂ) * s62ToC Pa)) ≤
      s62Scale eP := by
  intro Pc Pt Pa eP
  have hD_pos : (0 : Int) < s62D := by decide
  let rX := X - (s62ToC Xc + (δt : ℂ) * s62ToC Xt + (δa : ℂ) * s62ToC Xa)
  let rY := Y - (s62ToC Yc + (δt : ℂ) * s62ToC Yt + (δa : ℂ) * s62ToC Ya)
  have hid : X * Y - (s62ToC Xc * s62ToC Yc +
      (δt : ℂ) * (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt) +
      (δa : ℂ) * (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya)) =
      (X - s62ToC Xc) * (Y - s62ToC Yc) + rX * s62ToC Yc + s62ToC Xc * rY := by
    dsimp [rX, rY]; ring
  have hdt1 : |δt| ≤ 1 := by
    have hs : s62Scale rt ≤ 1 := by
      dsimp [s62Scale, s62D] at *; exact (div_le_one (by norm_num)).mpr (by exact_mod_cast hrt_le)
    linarith only [hδt, hs]
  have hda1 : |δa| ≤ 1 := by
    have hs : s62Scale da ≤ 1 := by
      dsimp [s62Scale, s62D] at *; exact (div_le_one (by norm_num)).mpr (by exact_mod_cast hda_le)
    linarith only [hδa, hs]
  have h_core : s62Norm1 (X * Y - (s62ToC Xc * s62ToC Yc +
      (δt : ℂ) * (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt) +
      (δa : ℂ) * (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya))) ≤
      s62Scale ((dX * dY + eX * s62CL1 Yc + eY * s62CL1 Xc) / s62D + 1) := by
    rw [hid]
    have htri1 := s62_norm1_add
      ((X - s62ToC Xc) * (Y - s62ToC Yc) + rX * s62ToC Yc) (s62ToC Xc * rY)
    have htri2 := s62_norm1_add ((X - s62ToC Xc) * (Y - s62ToC Yc)) (rX * s62ToC Yc)
    have hm1 : s62Norm1 ((X - s62ToC Xc) * (Y - s62ToC Yc)) ≤ s62Scale dX * s62Scale dY :=
      le_trans (s62_norm1_mul _ _) (mul_le_mul hdX_le hdY_le (s62_norm1_nonneg _)
        (s62Scale_nonneg hdX_nn))
    have hm2 : s62Norm1 (rX * s62ToC Yc) ≤ s62Scale eX * s62Scale (s62CL1 Yc) := by
      rw [← s62_norm1_toC]
      exact le_trans (s62_norm1_mul _ _)
        (mul_le_mul hX le_rfl (s62_norm1_nonneg _) (s62Scale_nonneg heX))
    have hm3 : s62Norm1 (s62ToC Xc * rY) ≤ s62Scale (s62CL1 Xc) * s62Scale eY := by
      rw [← s62_norm1_toC]
      exact le_trans (s62_norm1_mul _ _)
        (mul_le_mul le_rfl hY (s62_norm1_nonneg _) (s62_norm1_nonneg (s62ToC Xc)))
    have hed := s62_real_div_le_ediv_add_one
      (n := dX * dY + eX * s62CL1 Yc + eY * s62CL1 Xc) hD_pos
    have h_eq : s62Scale dX * s62Scale dY + s62Scale eX * s62Scale (s62CL1 Yc) +
        s62Scale (s62CL1 Xc) * s62Scale eY =
        ((dX * dY + eX * s62CL1 Yc + eY * s62CL1 Xc : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    have h_ub : ((dX * dY + eX * s62CL1 Yc + eY * s62CL1 Xc : Int) : ℝ) / (s62D : ℝ) / 1000000 ≤
        s62Scale ((dX * dY + eX * s62CL1 Yc + eY * s62CL1 Xc) / s62D + 1) := by
      dsimp [s62Scale, s62D] at hed ⊢; push_cast at hed ⊢; linarith only [hed]
    linarith only [htri1, htri2, hm1, hm2, hm3, h_eq, h_ub]
  have h_rc : s62Norm1 (s62ToC Pc - s62ToC Xc * s62ToC Yc) ≤ s62Scale 2 := s62_norm1_cmulD_sub Xc Yc
  have h_rt : s62Norm1 ((δt : ℂ) * (s62ToC Pt - (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt))) ≤
      s62Scale 4 := by
    rw [s62_norm1_ofReal_mul]
    have h1 : s62Norm1 (s62ToC Pt - (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt)) ≤
        s62Scale 4 := by
      dsimp [Pt]; rw [s62_toC_add]
      have hid' : (s62ToC (s62CmulD Xt Yc) + s62ToC (s62CmulD Xc Yt)) -
          (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt) =
          (s62ToC (s62CmulD Xt Yc) - s62ToC Xt * s62ToC Yc) +
            (s62ToC (s62CmulD Xc Yt) - s62ToC Xc * s62ToC Yt) := by ring
      rw [hid']
      have ha := s62_norm1_add (s62ToC (s62CmulD Xt Yc) - s62ToC Xt * s62ToC Yc)
        (s62ToC (s62CmulD Xc Yt) - s62ToC Xc * s62ToC Yt)
      linarith only [ha, s62_norm1_cmulD_sub Xt Yc, s62_norm1_cmulD_sub Xc Yt,
        show s62Scale 2 + s62Scale 2 = s62Scale 4 by simp [s62Scale]; ring]
    calc |δt| * s62Norm1 _ ≤ 1 * s62Scale 4 := mul_le_mul hdt1 h1 (s62_norm1_nonneg _) zero_le_one
      _ = s62Scale 4 := one_mul _
  have h_ra : s62Norm1 ((δa : ℂ) * (s62ToC Pa - (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya))) ≤
      s62Scale 4 := by
    rw [s62_norm1_ofReal_mul]
    have h1 : s62Norm1 (s62ToC Pa - (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya)) ≤
        s62Scale 4 := by
      dsimp [Pa]; rw [s62_toC_add]
      have hid' : (s62ToC (s62CmulD Xa Yc) + s62ToC (s62CmulD Xc Ya)) -
          (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya) =
          (s62ToC (s62CmulD Xa Yc) - s62ToC Xa * s62ToC Yc) +
            (s62ToC (s62CmulD Xc Ya) - s62ToC Xc * s62ToC Ya) := by ring
      rw [hid']
      have ha := s62_norm1_add (s62ToC (s62CmulD Xa Yc) - s62ToC Xa * s62ToC Yc)
        (s62ToC (s62CmulD Xc Ya) - s62ToC Xc * s62ToC Ya)
      linarith only [ha, s62_norm1_cmulD_sub Xa Yc, s62_norm1_cmulD_sub Xc Ya,
        show s62Scale 2 + s62Scale 2 = s62Scale 4 by simp [s62Scale]; ring]
    calc |δa| * s62Norm1 _ ≤ 1 * s62Scale 4 := mul_le_mul hda1 h1 (s62_norm1_nonneg _) zero_le_one
      _ = s62Scale 4 := one_mul _
  have h_tot : X * Y - (s62ToC Pc + (δt : ℂ) * s62ToC Pt + (δa : ℂ) * s62ToC Pa) =
      (X * Y - (s62ToC Xc * s62ToC Yc +
        (δt : ℂ) * (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt) +
        (δa : ℂ) * (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya))) -
      (s62ToC Pc - s62ToC Xc * s62ToC Yc) -
      (δt : ℂ) * (s62ToC Pt - (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt)) -
      (δa : ℂ) * (s62ToC Pa - (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya)) := by ring
  rw [h_tot]
  have ht1 := s62_norm1_sub
    ((X * Y - (s62ToC Xc * s62ToC Yc +
      (δt : ℂ) * (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt) +
      (δa : ℂ) * (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya))) -
      (s62ToC Pc - s62ToC Xc * s62ToC Yc) -
      (δt : ℂ) * (s62ToC Pt - (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt)))
    ((δa : ℂ) * (s62ToC Pa - (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya)))
  have ht2 := s62_norm1_sub
    ((X * Y - (s62ToC Xc * s62ToC Yc +
      (δt : ℂ) * (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt) +
      (δa : ℂ) * (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya))) -
      (s62ToC Pc - s62ToC Xc * s62ToC Yc))
    ((δt : ℂ) * (s62ToC Pt - (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt)))
  have ht3 := s62_norm1_sub
    (X * Y - (s62ToC Xc * s62ToC Yc +
      (δt : ℂ) * (s62ToC Xt * s62ToC Yc + s62ToC Xc * s62ToC Yt) +
      (δa : ℂ) * (s62ToC Xa * s62ToC Yc + s62ToC Xc * s62ToC Ya)))
    (s62ToC Pc - s62ToC Xc * s62ToC Yc)
  have he_slack : s62Scale ((dX * dY + eX * s62CL1 Yc + eY * s62CL1 Xc) / s62D + 1) +
      s62Scale 2 + s62Scale 4 + s62Scale 4 ≤ s62Scale eP := by
    dsimp [s62Scale, eP]; push_cast; linarith
  linarith only [ht1, ht2, ht3, h_core, h_rc, h_rt, h_ra, he_slack]

private lemma s62_affine_mul_sound {X Y : ℂ} {Xc Xt Xa Yc Yt Ya : S62C}
    {δt δa : ℝ} {rt da eX eY : Int}
    (hX : s62Norm1 (X - (s62ToC Xc + (δt : ℂ) * s62ToC Xt + (δa : ℂ) * s62ToC Xa)) ≤ s62Scale eX)
    (hY : s62Norm1 (Y - (s62ToC Yc + (δt : ℂ) * s62ToC Yt + (δa : ℂ) * s62ToC Ya)) ≤ s62Scale eY)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hrt : 0 ≤ rt) (hda : 0 ≤ da) (hrt_le : rt ≤ s62D) (hda_le : da ≤ s62D) (heX : 0 ≤ eX) :
    let dX := (s62CL1 Xt * rt + s62CL1 Xa * da) / s62D + eX + 5
    let dY := (s62CL1 Yt * rt + s62CL1 Ya * da) / s62D + eY + 5
    let Pc := s62CmulD Xc Yc
    let Pt := s62Cadd (s62CmulD Xt Yc) (s62CmulD Xc Yt)
    let Pa := s62Cadd (s62CmulD Xa Yc) (s62CmulD Xc Ya)
    let eP := (dX * dY + eX * s62CL1 Yc + eY * s62CL1 Xc) / s62D + 20
    s62Norm1 (X - s62ToC Xc) ≤ s62Scale dX ∧
      s62Norm1 (Y - s62ToC Yc) ≤ s62Scale dY ∧
      s62Norm1 (X * Y - (s62ToC Pc + (δt : ℂ) * s62ToC Pt + (δa : ℂ) * s62ToC Pa)) ≤
        s62Scale eP := by
  intro dX dY Pc Pt Pa eP
  have hD_pos : (0 : Int) < s62D := by decide
  have hdX_nn : 0 ≤ dX := by
    have hed : 0 ≤ (s62CL1 Xt * rt + s62CL1 Xa * da) / s62D :=
      Int.ediv_nonneg (by nlinarith only [s62_cl1_nonneg Xt, s62_cl1_nonneg Xa, hrt, hda]) hD_pos.le
    dsimp [dX]; linarith only [hed, heX]
  have hdX : s62Norm1 (X - s62ToC Xc) ≤ s62Scale dX :=
    le_trans (s62_affine_dev hX hδt hδa) (s62_scale_mono (by omega))
  have hdY : s62Norm1 (Y - s62ToC Yc) ≤ s62Scale dY :=
    le_trans (s62_affine_dev hY hδt hδa) (s62_scale_mono (by omega))
  have ht := s62_affine_mul_tight hX hY hδt hδa hrt_le hda_le heX hdX hdY hdX_nn
  exact ⟨hdX, hdY, le_trans ht (s62_scale_mono (by dsimp [eP]; omega))⟩

lemma s62_scale_abs_eq (x : Int) : |s62Scale x| = s62Scale (s62Abs x) := by
  dsimp [s62Scale, s62Abs]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
  split_ifs with h
  · rw [abs_of_neg (by exact_mod_cast h : (x : ℝ) < 0)]; push_cast; ring
  · push Not at h; rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ x)]

lemma s62_scale_mul_div_le (a b : Int) :
    s62Scale a * s62Scale b ≤ s62Scale ((a * b) / s62D + 1) := by
  have hed := s62_real_div_le_ediv_add_one (n := a * b) (d := s62D) (by decide)
  have hm : s62Scale a * s62Scale b = ((a * b : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
    dsimp [s62Scale, s62D]; push_cast; ring
  have hs : ((a * b : Int) : ℝ) / (s62D : ℝ) / 1000000 ≤ s62Scale ((a * b) / s62D + 1) := by
    dsimp [s62Scale, s62D] at hed ⊢; push_cast at hed ⊢; linarith only [hed]
  linarith only [hm, hs]

lemma s62_affine_im_lt_zero {W : ℂ} {wc wt wa : S62C} {δt δa : ℝ} {e rt da : Int}
    (hW : s62Norm1 (W - (s62ToC wc + (δt : ℂ) * s62ToC wt + (δa : ℂ) * s62ToC wa)) ≤ s62Scale e)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hchk : wc.2 + (s62Abs wt.2 * rt + s62Abs wa.2 * da) / s62D + e + 5 < 0) :
    W.im < 0 := by
  have hD : (0 : Int) < s62D := by decide
  have him : |W.im - (s62Scale wc.2 + δt * s62Scale wt.2 + δa * s62Scale wa.2)| ≤ s62Scale e := by
    have h1 := le_trans (s62_im_le_norm1 _) hW
    simpa [s62ToC] using h1
  have hdt : |δt * s62Scale wt.2| ≤ s62Scale rt * s62Scale (s62Abs wt.2) := by
    rw [abs_mul, s62_scale_abs_eq]
    exact mul_le_mul_of_nonneg_right hδt (s62Scale_nonneg (s62_abs_nonneg_int _))
  have hda : |δa * s62Scale wa.2| ≤ s62Scale da * s62Scale (s62Abs wa.2) := by
    rw [abs_mul, s62_scale_abs_eq]
    exact mul_le_mul_of_nonneg_right hδa (s62Scale_nonneg (s62_abs_nonneg_int _))
  have hed := s62_real_div_le_ediv_add_one (n := s62Abs wt.2 * rt + s62Abs wa.2 * da) hD
  have hcomb : s62Scale rt * s62Scale (s62Abs wt.2) + s62Scale da * s62Scale (s62Abs wa.2) ≤
      s62Scale ((s62Abs wt.2 * rt + s62Abs wa.2 * da) / s62D + 1) := by
    have heq : s62Scale rt * s62Scale (s62Abs wt.2) + s62Scale da * s62Scale (s62Abs wa.2) =
        ((s62Abs wt.2 * rt + s62Abs wa.2 * da : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    rw [heq]
    dsimp [s62Scale, s62D] at hed ⊢; push_cast at hed ⊢; linarith only [hed]
  have hchk_r : s62Scale (wc.2 + (s62Abs wt.2 * rt + s62Abs wa.2 * da) / s62D + e + 5) < 0 := by
    dsimp [s62Scale]; exact div_neg_of_neg_of_pos (by exact_mod_cast hchk) (by norm_num)
  have him_r := (abs_le.mp him).2
  have h1 := (abs_le.mp hdt).2
  have h2 := (abs_le.mp hda).2
  dsimp [s62Scale] at hchk_r him_r h1 h2 hcomb ⊢
  push_cast at hchk_r hcomb
  linarith only [him_r, h1, h2, hcomb, hchk_r]

private lemma s62_affine_im_gt_zero {W : ℂ} {wc wt wa : S62C} {δt δa : ℝ} {e rt da : Int}
    (hW : s62Norm1 (W - (s62ToC wc + (δt : ℂ) * s62ToC wt + (δa : ℂ) * s62ToC wa)) ≤ s62Scale e)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hchk : 0 < wc.2 - (s62Abs wt.2 * rt + s62Abs wa.2 * da) / s62D - e) :
    0 < W.im := by
  have hD : (0 : Int) < s62D := by decide
  have him : |W.im - (s62Scale wc.2 + δt * s62Scale wt.2 + δa * s62Scale wa.2)| ≤ s62Scale e := by
    have h1 := le_trans (s62_im_le_norm1 _) hW
    simpa [s62ToC] using h1
  have hdt : |δt * s62Scale wt.2| ≤ s62Scale rt * s62Scale (s62Abs wt.2) := by
    rw [abs_mul, s62_scale_abs_eq]
    exact mul_le_mul_of_nonneg_right hδt (s62Scale_nonneg (s62_abs_nonneg_int _))
  have hda : |δa * s62Scale wa.2| ≤ s62Scale da * s62Scale (s62Abs wa.2) := by
    rw [abs_mul, s62_scale_abs_eq]
    exact mul_le_mul_of_nonneg_right hδa (s62Scale_nonneg (s62_abs_nonneg_int _))
  have hed := s62_real_div_lt_ediv_add_one (n := s62Abs wt.2 * rt + s62Abs wa.2 * da) hD
  have hcomb : s62Scale rt * s62Scale (s62Abs wt.2) + s62Scale da * s62Scale (s62Abs wa.2) <
      s62Scale ((s62Abs wt.2 * rt + s62Abs wa.2 * da) / s62D + 1) := by
    have heq : s62Scale rt * s62Scale (s62Abs wt.2) + s62Scale da * s62Scale (s62Abs wa.2) =
        ((s62Abs wt.2 * rt + s62Abs wa.2 * da : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    rw [heq]
    dsimp [s62Scale, s62D] at hed ⊢; push_cast at hed ⊢; linarith only [hed]
  have hchk_r : s62Scale ((s62Abs wt.2 * rt + s62Abs wa.2 * da) / s62D + 1 + e) ≤
      s62Scale wc.2 := by
    dsimp [s62Scale]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega :
      (s62Abs wt.2 * rt + s62Abs wa.2 * da) / s62D + 1 + e ≤ wc.2)) (by norm_num)
  have him_l := (abs_le.mp him).1
  have h1 := (abs_le.mp hdt).1
  have h2 := (abs_le.mp hda).1
  dsimp [s62Scale] at hchk_r him_l h1 h2 hcomb ⊢
  push_cast at hchk_r hcomb
  linarith only [him_l, h1, h2, hcomb, hchk_r]

lemma s62_affine_re_gt_zero {W : ℂ} {wc wt wa : S62C} {δt δa : ℝ} {e rt da : Int}
    (hW : s62Norm1 (W - (s62ToC wc + (δt : ℂ) * s62ToC wt + (δa : ℂ) * s62ToC wa)) ≤ s62Scale e)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hchk : 0 < wc.1 - (s62Abs wt.1 * rt + s62Abs wa.1 * da) / s62D - e) :
    0 < W.re := by
  have hW' : s62Norm1 ((Complex.I * W) - (s62ToC (-wc.2, wc.1) +
      (δt : ℂ) * s62ToC (-wt.2, wt.1) + (δa : ℂ) * s62ToC (-wa.2, wa.1))) ≤ s62Scale e := by
    have hid : (Complex.I * W) - (s62ToC (-wc.2, wc.1) +
        (δt : ℂ) * s62ToC (-wt.2, wt.1) + (δa : ℂ) * s62ToC (-wa.2, wa.1)) =
        Complex.I * (W - (s62ToC wc + (δt : ℂ) * s62ToC wt + (δa : ℂ) * s62ToC wa)) := by
      apply Complex.ext
      · simp [s62ToC, s62Scale]; ring
      · simp [s62ToC, s62Scale]
    rw [hid, s62_norm1_I_mul]
    exact hW
  have him := s62_affine_im_gt_zero hW' hδt hδa (by simpa [s62Abs] using hchk)
  simpa using him

private lemma s62_affine_coord_dev {W : ℂ} {wc wt wa : S62C} {δt δa : ℝ} {e rt da : Int}
    (hW : s62Norm1 (W - (s62ToC wc + (δt : ℂ) * s62ToC wt + (δa : ℂ) * s62ToC wa)) ≤ s62Scale e)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da) :
    |W.re - s62Scale wc.1| ≤ s62Scale ((s62Abs wt.1 * rt + s62Abs wa.1 * da) / s62D + e + 5) ∧
      |W.im - s62Scale wc.2| ≤ s62Scale ((s62Abs wt.2 * rt + s62Abs wa.2 * da) / s62D + e + 5) := by
  have hD : (0 : Int) < s62D := by decide
  have hre : |W.re - (s62Scale wc.1 + δt * s62Scale wt.1 + δa * s62Scale wa.1)| ≤ s62Scale e := by
    have h1 := le_trans (s62_re_le_norm1 _) hW; simpa [s62ToC] using h1
  have him : |W.im - (s62Scale wc.2 + δt * s62Scale wt.2 + δa * s62Scale wa.2)| ≤ s62Scale e := by
    have h1 := le_trans (s62_im_le_norm1 _) hW; simpa [s62ToC] using h1
  have hb : ∀ (x : ℝ) (c xt xa : Int),
      |x - (s62Scale c + δt * s62Scale xt + δa * s62Scale xa)| ≤ s62Scale e →
      |x - s62Scale c| ≤ s62Scale ((s62Abs xt * rt + s62Abs xa * da) / s62D + e + 5) := by
    intro x c xt xa hx
    have h_l : |(s62Scale c + δt * s62Scale xt + δa * s62Scale xa) - s62Scale c| ≤
        |δt| * |s62Scale xt| + |δa| * |s62Scale xa| := by
      have hid : (s62Scale c + δt * s62Scale xt + δa * s62Scale xa) - s62Scale c =
          δt * s62Scale xt + δa * s62Scale xa := by ring
      rw [hid, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
    have hm : |δt| * |s62Scale xt| + |δa| * |s62Scale xa| ≤
        s62Scale ((s62Abs xt * rt + s62Abs xa * da) / s62D + 1) := by
      rw [s62_scale_abs_eq, s62_scale_abs_eq]
      have p1 := mul_le_mul_of_nonneg_right hδt (s62Scale_nonneg (s62_abs_nonneg_int xt))
      have p2 := mul_le_mul_of_nonneg_right hδa (s62Scale_nonneg (s62_abs_nonneg_int xa))
      have hed := s62_real_div_le_ediv_add_one (n := s62Abs xt * rt + s62Abs xa * da) hD
      have heq : s62Scale rt * s62Scale (s62Abs xt) + s62Scale da * s62Scale (s62Abs xa) =
          ((s62Abs xt * rt + s62Abs xa * da : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
        dsimp [s62Scale, s62D]; push_cast; ring
      dsimp [s62Scale, s62D] at hed heq p1 p2 ⊢; push_cast at hed p1 p2 ⊢
      linarith only [p1, p2, hed, heq]
    have hs5 : s62Scale ((s62Abs xt * rt + s62Abs xa * da) / s62D + 1) + s62Scale e ≤
        s62Scale ((s62Abs xt * rt + s62Abs xa * da) / s62D + e + 5) := by
      dsimp [s62Scale]; push_cast; linarith
    have htri : |x - s62Scale c| ≤
        |x - (s62Scale c + δt * s62Scale xt + δa * s62Scale xa)| +
          |(s62Scale c + δt * s62Scale xt + δa * s62Scale xa) - s62Scale c| := by
      calc |x - s62Scale c|
          = |(x - (s62Scale c + δt * s62Scale xt + δa * s62Scale xa)) +
              ((s62Scale c + δt * s62Scale xt + δa * s62Scale xa) - s62Scale c)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith only [htri, hx, h_l, hm, hs5]
  exact ⟨hb W.re wc.1 wt.1 wa.1 hre, hb W.im wc.2 wt.2 wa.2 him⟩

private lemma s62_abs_add4 (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  linarith only [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]

private lemma s62_q4res_center_err (pic prc src sic : Int) :
    (s62Scale pic ^ 2 - s62Scale pic * s62Scale src * s62Scale sic +
        s62Scale prc * s62Scale sic ^ 2) -
      s62Scale ((pic * pic) / s62D - (((pic * src) / s62D) * sic) / s62D +
        (((prc * sic) / s62D) * sic) / s62D) ≤
      s62Scale (2 * (s62Abs sic / s62D) + 5) := by
  have hD : (0 : Int) < s62D := by decide
  set picr := s62Scale pic
  set prcr := s62Scale prc
  set srcr := s62Scale src
  set sicr := s62Scale sic
  have h_a := abs_le.mp (s62_abs_ediv_sub_le (n := pic * pic) hD)
  have h_b := abs_le.mp (s62_abs_ediv_sub_le (n := pic * src) hD)
  have h_c := abs_le.mp (s62_abs_ediv_sub_le (n := (pic * src / s62D) * sic) hD)
  have h_d := abs_le.mp (s62_abs_ediv_sub_le (n := prc * sic) hD)
  have h_e := abs_le.mp (s62_abs_ediv_sub_le (n := (prc * sic / s62D) * sic) hD)
  have ht1 : picr ^ 2 - s62Scale ((pic * pic) / s62D) ≤ s62Scale 1 := by
    have ha1 := h_a.1
    have heq : picr ^ 2 - s62Scale ((pic * pic) / s62D) =
        (((pic * pic : Int) : ℝ) / (s62D : ℝ) - ((pic * pic / s62D : Int) : ℝ)) / 1000000 := by
      dsimp [picr, s62Scale, s62D]; push_cast; ring
    rw [heq]; dsimp [s62Scale]; linarith only [ha1]
  have h_sic_div : s62Scale 1 * |sicr| ≤ s62Scale (s62Abs sic / s62D + 1) := by
    have hs : |sicr| = s62Scale (s62Abs sic) := s62_scale_abs_eq sic
    rw [hs]
    simpa only [one_mul] using s62_scale_mul_div_le 1 (s62Abs sic)
  have ht2 : s62Scale ((((pic * src) / s62D) * sic) / s62D) - picr * srcr * sicr ≤
      s62Scale (s62Abs sic / s62D + 2) := by
    have h_in : (((pic * src / s62D : Int) : ℝ) - ((pic * src : Int) : ℝ) / (s62D : ℝ)) *
        (sic : ℝ) / (s62D : ℝ) / 1000000 ≤ |sicr| / 1000000 := by
      have h1 : |(((pic * src / s62D : Int) : ℝ) -
          ((pic * src : Int) : ℝ) / (s62D : ℝ)) * sicr| ≤ 1 * |sicr| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (by rw [abs_le]; exact h_b) (abs_nonneg _)
      have h2 : (((pic * src / s62D : Int) : ℝ) -
          ((pic * src : Int) : ℝ) / (s62D : ℝ)) * sicr ≤ |sicr| := by
        linarith only [(abs_le.mp h1).2]
      have h3 := div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 1000000)
      have h3_eq : (((pic * src / s62D : Int) : ℝ) - ((pic * src : Int) : ℝ) / (s62D : ℝ)) *
          sicr / 1000000 = (((pic * src / s62D : Int) : ℝ) -
            ((pic * src : Int) : ℝ) / (s62D : ℝ)) * (sic : ℝ) / (s62D : ℝ) / 1000000 := by
        dsimp [sicr, s62Scale, s62D]; ring
      linarith only [h3, h3_eq]
    have h_out : s62Scale ((((pic * src) / s62D) * sic) / s62D) -
        ((pic * src / s62D : Int) : ℝ) * (sic : ℝ) / (s62D : ℝ) / 1000000 ≤ s62Scale 1 := by
      have hc2 := h_c.2
      push_cast at hc2
      dsimp [s62Scale]; linarith only [hc2]
    have heq_p : picr * srcr * sicr =
        (((pic * src : Int) : ℝ) / (s62D : ℝ)) * (sic : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [picr, srcr, sicr, s62Scale, s62D]; push_cast; ring
    have h_scale_sic : |sicr| / 1000000 = s62Scale 1 * |sicr| := by
      dsimp [s62Scale]; ring
    have hs12 : s62Scale (s62Abs sic / s62D + 1) + s62Scale 1 =
        s62Scale (s62Abs sic / s62D + 2) := by
      rw [← s62Scale_add]; congr 1; ring
    have h_alg : (((pic * src / s62D : Int) : ℝ) - ((pic * src : Int) : ℝ) / (s62D : ℝ)) *
        (sic : ℝ) / (s62D : ℝ) / 1000000 =
        ((pic * src / s62D : Int) : ℝ) * (sic : ℝ) / (s62D : ℝ) / 1000000 -
          ((pic * src : Int) : ℝ) / (s62D : ℝ) * (sic : ℝ) / (s62D : ℝ) / 1000000 := by ring
    have h_comb : s62Scale ((((pic * src) / s62D) * sic) / s62D) - picr * srcr * sicr =
        (s62Scale ((((pic * src) / s62D) * sic) / s62D) -
          ((pic * src / s62D : Int) : ℝ) * (sic : ℝ) / (s62D : ℝ) / 1000000) +
        ((((pic * src / s62D : Int) : ℝ) - ((pic * src : Int) : ℝ) / (s62D : ℝ)) *
          (sic : ℝ) / (s62D : ℝ) / 1000000) := by
      rw [h_alg, heq_p]; ring
    rw [h_comb, ← hs12]
    linarith only [h_in, h_out, h_sic_div, h_scale_sic]
  have ht3 : prcr * sicr ^ 2 - s62Scale ((((prc * sic) / s62D) * sic) / s62D) ≤
      s62Scale (s62Abs sic / s62D + 2) := by
    have h_in : (((prc * sic : Int) : ℝ) / (s62D : ℝ) - ((prc * sic / s62D : Int) : ℝ)) *
        sicr / 1000000 ≤ |sicr| / 1000000 := by
      have h1 : |(((prc * sic : Int) : ℝ) / (s62D : ℝ) -
          ((prc * sic / s62D : Int) : ℝ)) * sicr| ≤ 1 * |sicr| := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_sub_comm, abs_le]; exact h_d
      have h2 : (((prc * sic : Int) : ℝ) / (s62D : ℝ) -
          ((prc * sic / s62D : Int) : ℝ)) * sicr ≤ |sicr| := by
        linarith only [(abs_le.mp h1).2]
      exact div_le_div_of_nonneg_right h2 (by norm_num)
    have h_out : ((prc * sic / s62D : Int) : ℝ) * (sic : ℝ) / (s62D : ℝ) / 1000000 -
        s62Scale ((((prc * sic) / s62D) * sic) / s62D) ≤ s62Scale 1 := by
      have he1 := h_e.1
      push_cast at he1
      dsimp [s62Scale]; linarith only [he1]
    have heq_p : prcr * sicr ^ 2 = (((prc * sic : Int) : ℝ) / (s62D : ℝ)) * sicr / 1000000 := by
      dsimp [prcr, sicr, s62Scale, s62D]; push_cast; ring
    have heq_m' : ((prc * sic / s62D : Int) : ℝ) * sicr / 1000000 =
        ((prc * sic / s62D : Int) : ℝ) * (sic : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [sicr, s62Scale, s62D]; push_cast; ring
    have h_scale_sic : |sicr| / 1000000 = s62Scale 1 * |sicr| := by
      dsimp [s62Scale]; ring
    have hs12 : s62Scale (s62Abs sic / s62D + 1) + s62Scale 1 =
        s62Scale (s62Abs sic / s62D + 2) := by
      rw [← s62Scale_add]; congr 1; ring
    linarith only [h_in, h_out, heq_p, heq_m', h_scale_sic, h_sic_div, hs12]
  rw [s62Scale_add, s62Scale_sub]
  dsimp [s62Scale] at ht1 ht2 ht3 ⊢
  push_cast at ht1 ht2 ht3 ⊢
  linarith only [ht1, ht2, ht3]

private lemma s62_q4res_lin_err {P S : ℂ} {pc pt pa sc st sa : S62C}
    {δt δa : ℝ} {eP2 eS2 rt da : Int}
    (hP : s62Norm1 (P - (s62ToC pc + (δt : ℂ) * s62ToC pt + (δa : ℂ) * s62ToC pa)) ≤
      s62Scale eP2)
    (hS : s62Norm1 (S - (s62ToC sc + (δt : ℂ) * s62ToC st + (δa : ℂ) * s62ToC sa)) ≤
      s62Scale eS2)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hrt_le : rt ≤ s62D) (hda_le : da ≤ s62D)
    (heP2 : 0 ≤ eP2) (heS2 : 0 ≤ eS2) :
    let pic := pc.2
    let prc := pc.1
    let src := sc.1
    let sic := sc.2
    let gpi := 2 * pic - (src * sic) / s62D
    let gsr := -(pic * sic) / s62D
    let gsi := (2 * prc * sic - pic * src) / s62D
    let gpr := (sic * sic) / s62D
    let rest := (gpi * pt.2 + gsr * st.1 + gsi * st.2 + gpr * pt.1) / s62D
    let resa := (gpi * pa.2 + gsr * sa.1 + gsi * sa.2 + gpr * pa.1) / s62D
    let dpi := (s62Abs pt.2 * rt + s62Abs pa.2 * da) / s62D + eP2 + 5
    let dpr := (s62Abs pt.1 * rt + s62Abs pa.1 * da) / s62D + eP2 + 5
    let dsr := (s62Abs st.1 * rt + s62Abs sa.1 * da) / s62D + eS2 + 5
    let dsi := (s62Abs st.2 * rt + s62Abs sa.2 * da) / s62D + eS2 + 5
    let gpi_r := 2 * s62Scale pic - s62Scale src * s62Scale sic
    let gsr_r := -(s62Scale pic * s62Scale sic)
    let gsi_r := 2 * s62Scale prc * s62Scale sic - s62Scale pic * s62Scale src
    let gpr_r := s62Scale sic * s62Scale sic
    gpi_r * (P.im - s62Scale pic) + gsr_r * (S.re - s62Scale src) +
        gsi_r * (S.im - s62Scale sic) + gpr_r * (P.re - s62Scale prc) ≤
      s62Scale ((s62Abs rest * rt + s62Abs resa * da) / s62D) +
      s62Scale ((s62Abs gpi * eP2 + s62Abs gsr * eS2 + s62Abs gsi * eS2 +
        s62Abs gpr * eP2) / s62D) +
      s62Scale (dpi / s62D + dpr / s62D + dsr / s62D + dsi / s62D + 12) +
      s62Scale 1 + s62Scale ((2 * eP2 + 2 * eS2) / s62D + 10) := by
  intro pic prc src sic gpi gsr gsi gpr rest resa dpi dpr dsr dsi gpi_r gsr_r gsi_r gpr_r
  have hD : (0 : Int) < s62D := by decide
  have hdt1 : |δt| ≤ 1 := by
    have hs : s62Scale rt ≤ 1 := by
      dsimp [s62Scale, s62D]; exact (div_le_one (by norm_num)).mpr (by exact_mod_cast hrt_le)
    linarith only [hδt, hs]
  have hda1 : |δa| ≤ 1 := by
    have hs : s62Scale da ≤ 1 := by
      dsimp [s62Scale, s62D]; exact (div_le_one (by norm_num)).mpr (by exact_mod_cast hda_le)
    linarith only [hδa, hs]
  have hgpi_e : |gpi_r - s62Scale gpi| ≤ s62Scale 1 := by
    have h1 := s62_abs_ediv_sub_le (n := src * sic) hD
    have heq : gpi_r - s62Scale gpi =
        (((src * sic / s62D : Int) : ℝ) - ((src * sic : Int) : ℝ) / (s62D : ℝ)) / 1000000 := by
      dsimp [gpi_r, gpi, src, sic, s62Scale, s62D]; push_cast; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    dsimp [s62Scale]; linarith only [h1]
  have hgsr_e : |gsr_r - s62Scale gsr| ≤ s62Scale 1 := by
    have h1 := s62_abs_ediv_sub_le (n := -(pic * sic)) hD
    have heq : gsr_r - s62Scale gsr =
        (((-(pic * sic) : Int) : ℝ) / (s62D : ℝ) -
          ((-(pic * sic) / s62D : Int) : ℝ)) / 1000000 := by
      dsimp [gsr_r, gsr, pic, sic, s62Scale, s62D]; push_cast; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000), abs_sub_comm]
    dsimp [s62Scale]; linarith only [h1]
  have hgsi_e : |gsi_r - s62Scale gsi| ≤ s62Scale 1 := by
    have h1 := s62_abs_ediv_sub_le (n := 2 * prc * sic - pic * src) hD
    have heq : gsi_r - s62Scale gsi =
        (((2 * prc * sic - pic * src : Int) : ℝ) / (s62D : ℝ) -
          (((2 * prc * sic - pic * src) / s62D : Int) : ℝ)) / 1000000 := by
      dsimp [gsi_r, gsi, prc, sic, pic, src, s62Scale, s62D]; push_cast; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000), abs_sub_comm]
    dsimp [s62Scale]; linarith only [h1]
  have hgpr_e : |gpr_r - s62Scale gpr| ≤ s62Scale 1 := by
    have h1 := s62_abs_ediv_sub_le (n := sic * sic) hD
    have heq : gpr_r - s62Scale gpr =
        (((sic * sic : Int) : ℝ) / (s62D : ℝ) -
          ((sic * sic / s62D : Int) : ℝ)) / 1000000 := by
      dsimp [gpr_r, gpr, sic, s62Scale, s62D]; push_cast; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000), abs_sub_comm]
    dsimp [s62Scale]; linarith only [h1]
  have hrP_im : |P.im - (s62Scale pic + δt * s62Scale pt.2 + δa * s62Scale pa.2)| ≤
      s62Scale eP2 := by
    have h1 := le_trans (s62_im_le_norm1 _) hP; simpa [s62ToC, pic] using h1
  have hrP_re : |P.re - (s62Scale prc + δt * s62Scale pt.1 + δa * s62Scale pa.1)| ≤
      s62Scale eP2 := by
    have h1 := le_trans (s62_re_le_norm1 _) hP; simpa [s62ToC, prc] using h1
  have hrS_re : |S.re - (s62Scale src + δt * s62Scale st.1 + δa * s62Scale sa.1)| ≤
      s62Scale eS2 := by
    have h1 := le_trans (s62_re_le_norm1 _) hS; simpa [s62ToC, src] using h1
  have hrS_im : |S.im - (s62Scale sic + δt * s62Scale st.2 + δa * s62Scale sa.2)| ≤
      s62Scale eS2 := by
    have h1 := le_trans (s62_im_le_norm1 _) hS; simpa [s62ToC, sic] using h1
  set r_pi := P.im - (s62Scale pic + δt * s62Scale pt.2 + δa * s62Scale pa.2)
  set r_pr := P.re - (s62Scale prc + δt * s62Scale pt.1 + δa * s62Scale pa.1)
  set r_sr := S.re - (s62Scale src + δt * s62Scale st.1 + δa * s62Scale sa.1)
  set r_si := S.im - (s62Scale sic + δt * s62Scale st.2 + δa * s62Scale sa.2)
  have hlin_split :
      gpi_r * (P.im - s62Scale pic) + gsr_r * (S.re - s62Scale src) +
        gsi_r * (S.im - s62Scale sic) + gpr_r * (P.re - s62Scale prc) =
      δt * (gpi_r * s62Scale pt.2 + gsr_r * s62Scale st.1 +
        gsi_r * s62Scale st.2 + gpr_r * s62Scale pt.1) +
      δa * (gpi_r * s62Scale pa.2 + gsr_r * s62Scale sa.1 +
        gsi_r * s62Scale sa.2 + gpr_r * s62Scale pa.1) +
      (gpi_r * r_pi + gsr_r * r_sr + gsi_r * r_si + gpr_r * r_pr) := by
    dsimp [r_pi, r_pr, r_sr, r_si]; ring
  have h_bd_sum : ∀ (xt xa : Int) (eX : Int), 0 ≤ eX →
      |δt| * |s62Scale xt| + |δa| * |s62Scale xa| ≤
        s62Scale ((s62Abs xt * rt + s62Abs xa * da) / s62D + eX + 5) := by
    intro xt xa eX heX
    rw [s62_scale_abs_eq, s62_scale_abs_eq]
    have p1 := mul_le_mul_of_nonneg_right hδt (s62Scale_nonneg (s62_abs_nonneg_int xt))
    have p2 := mul_le_mul_of_nonneg_right hδa (s62Scale_nonneg (s62_abs_nonneg_int xa))
    have hed := s62_real_div_le_ediv_add_one (n := s62Abs xt * rt + s62Abs xa * da) hD
    have heq : s62Scale rt * s62Scale (s62Abs xt) + s62Scale da * s62Scale (s62Abs xa) =
        ((s62Abs xt * rt + s62Abs xa * da : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    dsimp [s62Scale, s62D] at hed heq p1 p2 ⊢; push_cast at hed p1 p2 ⊢
    have heX_r : (0 : ℝ) ≤ eX := by exact_mod_cast heX
    linarith only [p1, p2, hed, heq, heX_r]
  have hlin_da_dt :
      δt * (gpi_r * s62Scale pt.2 + gsr_r * s62Scale st.1 +
        gsi_r * s62Scale st.2 + gpr_r * s62Scale pt.1) +
      δa * (gpi_r * s62Scale pa.2 + gsr_r * s62Scale sa.1 +
        gsi_r * s62Scale sa.2 + gpr_r * s62Scale pa.1) -
      (δt * s62Scale rest + δa * s62Scale resa) ≤
      s62Scale (dpi / s62D + dpr / s62D + dsr / s62D + dsi / s62D + 12) := by
    have hd_t : |δt * ((gpi_r * s62Scale pt.2 + gsr_r * s62Scale st.1 +
          gsi_r * s62Scale st.2 + gpr_r * s62Scale pt.1) - s62Scale rest)| ≤
        |δt| * (s62Scale 1 * (|s62Scale pt.2| + |s62Scale st.1| +
          |s62Scale st.2| + |s62Scale pt.1|) + s62Scale 1) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hed := s62_abs_ediv_sub_le (n := gpi * pt.2 + gsr * st.1 + gsi * st.2 + gpr * pt.1) hD
      have h_diff1 : |(gpi_r - s62Scale gpi) * s62Scale pt.2 +
          (gsr_r - s62Scale gsr) * s62Scale st.1 +
          (gsi_r - s62Scale gsi) * s62Scale st.2 +
          (gpr_r - s62Scale gpr) * s62Scale pt.1| ≤
          s62Scale 1 * (|s62Scale pt.2| + |s62Scale st.1| + |s62Scale st.2| + |s62Scale pt.1|) := by
        have p1 : |(gpi_r - s62Scale gpi) * s62Scale pt.2| ≤ s62Scale 1 * |s62Scale pt.2| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgpi_e (abs_nonneg _)
        have p2 : |(gsr_r - s62Scale gsr) * s62Scale st.1| ≤ s62Scale 1 * |s62Scale st.1| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgsr_e (abs_nonneg _)
        have p3 : |(gsi_r - s62Scale gsi) * s62Scale st.2| ≤ s62Scale 1 * |s62Scale st.2| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgsi_e (abs_nonneg _)
        have p4 : |(gpr_r - s62Scale gpr) * s62Scale pt.1| ≤ s62Scale 1 * |s62Scale pt.1| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgpr_e (abs_nonneg _)
        have tri := s62_abs_add4 ((gpi_r - s62Scale gpi) * s62Scale pt.2)
          ((gsr_r - s62Scale gsr) * s62Scale st.1) ((gsi_r - s62Scale gsi) * s62Scale st.2)
          ((gpr_r - s62Scale gpr) * s62Scale pt.1)
        linarith only [tri, p1, p2, p3, p4]
      have h_diff2 : |(s62Scale gpi * s62Scale pt.2 + s62Scale gsr * s62Scale st.1 +
          s62Scale gsi * s62Scale st.2 + s62Scale gpr * s62Scale pt.1) - s62Scale rest| ≤
          s62Scale 1 := by
        have heq : (s62Scale gpi * s62Scale pt.2 + s62Scale gsr * s62Scale st.1 +
            s62Scale gsi * s62Scale st.2 + s62Scale gpr * s62Scale pt.1) - s62Scale rest =
            (((gpi * pt.2 + gsr * st.1 + gsi * st.2 + gpr * pt.1 : Int) : ℝ) / (s62D : ℝ) -
              ((rest : Int) : ℝ)) / 1000000 := by
          dsimp [rest, s62Scale, s62D]; push_cast; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000), abs_sub_comm]
        dsimp [s62Scale]; linarith only [hed]
      have htot : (gpi_r * s62Scale pt.2 + gsr_r * s62Scale st.1 +
          gsi_r * s62Scale st.2 + gpr_r * s62Scale pt.1) - s62Scale rest =
          ((gpi_r - s62Scale gpi) * s62Scale pt.2 + (gsr_r - s62Scale gsr) * s62Scale st.1 +
            (gsi_r - s62Scale gsi) * s62Scale st.2 + (gpr_r - s62Scale gpr) * s62Scale pt.1) +
          ((s62Scale gpi * s62Scale pt.2 + s62Scale gsr * s62Scale st.1 +
            s62Scale gsi * s62Scale st.2 + s62Scale gpr * s62Scale pt.1) - s62Scale rest) := by ring
      rw [htot]
      linarith only [abs_add_le ((gpi_r - s62Scale gpi) * s62Scale pt.2 +
        (gsr_r - s62Scale gsr) * s62Scale st.1 + (gsi_r - s62Scale gsi) * s62Scale st.2 +
        (gpr_r - s62Scale gpr) * s62Scale pt.1) ((s62Scale gpi * s62Scale pt.2 +
        s62Scale gsr * s62Scale st.1 + s62Scale gsi * s62Scale st.2 +
        s62Scale gpr * s62Scale pt.1) - s62Scale rest), h_diff1, h_diff2]
    have hd_a : |δa * ((gpi_r * s62Scale pa.2 + gsr_r * s62Scale sa.1 +
          gsi_r * s62Scale sa.2 + gpr_r * s62Scale pa.1) - s62Scale resa)| ≤
        |δa| * (s62Scale 1 * (|s62Scale pa.2| + |s62Scale sa.1| +
          |s62Scale sa.2| + |s62Scale pa.1|) + s62Scale 1) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hed := s62_abs_ediv_sub_le (n := gpi * pa.2 + gsr * sa.1 + gsi * sa.2 + gpr * pa.1) hD
      have h_diff1 : |(gpi_r - s62Scale gpi) * s62Scale pa.2 +
          (gsr_r - s62Scale gsr) * s62Scale sa.1 +
          (gsi_r - s62Scale gsi) * s62Scale sa.2 +
          (gpr_r - s62Scale gpr) * s62Scale pa.1| ≤
          s62Scale 1 * (|s62Scale pa.2| + |s62Scale sa.1| + |s62Scale sa.2| + |s62Scale pa.1|) := by
        have p1 : |(gpi_r - s62Scale gpi) * s62Scale pa.2| ≤ s62Scale 1 * |s62Scale pa.2| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgpi_e (abs_nonneg _)
        have p2 : |(gsr_r - s62Scale gsr) * s62Scale sa.1| ≤ s62Scale 1 * |s62Scale sa.1| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgsr_e (abs_nonneg _)
        have p3 : |(gsi_r - s62Scale gsi) * s62Scale sa.2| ≤ s62Scale 1 * |s62Scale sa.2| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgsi_e (abs_nonneg _)
        have p4 : |(gpr_r - s62Scale gpr) * s62Scale pa.1| ≤ s62Scale 1 * |s62Scale pa.1| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgpr_e (abs_nonneg _)
        have tri := s62_abs_add4 ((gpi_r - s62Scale gpi) * s62Scale pa.2)
          ((gsr_r - s62Scale gsr) * s62Scale sa.1) ((gsi_r - s62Scale gsi) * s62Scale sa.2)
          ((gpr_r - s62Scale gpr) * s62Scale pa.1)
        linarith only [tri, p1, p2, p3, p4]
      have h_diff2 : |(s62Scale gpi * s62Scale pa.2 + s62Scale gsr * s62Scale sa.1 +
          s62Scale gsi * s62Scale sa.2 + s62Scale gpr * s62Scale pa.1) - s62Scale resa| ≤
          s62Scale 1 := by
        have heq : (s62Scale gpi * s62Scale pa.2 + s62Scale gsr * s62Scale sa.1 +
            s62Scale gsi * s62Scale sa.2 + s62Scale gpr * s62Scale pa.1) - s62Scale resa =
            (((gpi * pa.2 + gsr * sa.1 + gsi * sa.2 + gpr * pa.1 : Int) : ℝ) / (s62D : ℝ) -
              ((resa : Int) : ℝ)) / 1000000 := by
          dsimp [resa, s62Scale, s62D]; push_cast; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000), abs_sub_comm]
        dsimp [s62Scale]; linarith only [hed]
      have htot : (gpi_r * s62Scale pa.2 + gsr_r * s62Scale sa.1 +
          gsi_r * s62Scale sa.2 + gpr_r * s62Scale pa.1) - s62Scale resa =
          ((gpi_r - s62Scale gpi) * s62Scale pa.2 + (gsr_r - s62Scale gsr) * s62Scale sa.1 +
            (gsi_r - s62Scale gsi) * s62Scale sa.2 + (gpr_r - s62Scale gpr) * s62Scale pa.1) +
          ((s62Scale gpi * s62Scale pa.2 + s62Scale gsr * s62Scale sa.1 +
            s62Scale gsi * s62Scale sa.2 + s62Scale gpr * s62Scale pa.1) - s62Scale resa) := by ring
      rw [htot]
      linarith only [abs_add_le ((gpi_r - s62Scale gpi) * s62Scale pa.2 +
        (gsr_r - s62Scale gsr) * s62Scale sa.1 + (gsi_r - s62Scale gsi) * s62Scale sa.2 +
        (gpr_r - s62Scale gpr) * s62Scale pa.1) ((s62Scale gpi * s62Scale pa.2 +
        s62Scale gsr * s62Scale sa.1 + s62Scale gsi * s62Scale sa.2 +
        s62Scale gpr * s62Scale pa.1) - s62Scale resa), h_diff1, h_diff2]
    have hm_pi := mul_le_mul_of_nonneg_left (h_bd_sum pt.2 pa.2 eP2 heP2)
      (s62Scale_nonneg zero_le_one)
    have hm_sr := mul_le_mul_of_nonneg_left (h_bd_sum st.1 sa.1 eS2 heS2)
      (s62Scale_nonneg zero_le_one)
    have hm_si := mul_le_mul_of_nonneg_left (h_bd_sum st.2 sa.2 eS2 heS2)
      (s62Scale_nonneg zero_le_one)
    have hm_pr := mul_le_mul_of_nonneg_left (h_bd_sum pt.1 pa.1 eP2 heP2)
      (s62Scale_nonneg zero_le_one)
    have s_pi := s62_scale_mul_div_le 1 dpi
    have s_sr := s62_scale_mul_div_le 1 dsr
    have s_si := s62_scale_mul_div_le 1 dsi
    have s_pr := s62_scale_mul_div_le 1 dpr
    have h_last := add_le_add (abs_le.mp hd_t).2 (abs_le.mp hd_a).2
    have hd1 : |δt| * s62Scale 1 ≤ s62Scale 1 := by
      simpa using mul_le_mul_of_nonneg_right hdt1 (s62Scale_nonneg zero_le_one)
    have hd2 : |δa| * s62Scale 1 ≤ s62Scale 1 := by
      simpa using mul_le_mul_of_nonneg_right hda1 (s62Scale_nonneg zero_le_one)
    rw [one_mul] at s_pi s_sr s_si s_pr
    have h_sl : s62Scale (dpi / s62D + 1) + s62Scale (dpr / s62D + 1) +
        s62Scale (dsr / s62D + 1) + s62Scale (dsi / s62D + 1) + s62Scale 1 + s62Scale 1 ≤
        s62Scale (dpi / s62D + dpr / s62D + dsr / s62D + dsi / s62D + 12) := by
      dsimp [s62Scale]; push_cast; linarith
    have h_sub_id : δt * (gpi_r * s62Scale pt.2 + gsr_r * s62Scale st.1 +
          gsi_r * s62Scale st.2 + gpr_r * s62Scale pt.1) +
        δa * (gpi_r * s62Scale pa.2 + gsr_r * s62Scale sa.1 +
          gsi_r * s62Scale sa.2 + gpr_r * s62Scale pa.1) -
        (δt * s62Scale rest + δa * s62Scale resa) =
        δt * ((gpi_r * s62Scale pt.2 + gsr_r * s62Scale st.1 +
          gsi_r * s62Scale st.2 + gpr_r * s62Scale pt.1) - s62Scale rest) +
        δa * ((gpi_r * s62Scale pa.2 + gsr_r * s62Scale sa.1 +
          gsi_r * s62Scale sa.2 + gpr_r * s62Scale pa.1) - s62Scale resa) := by ring
    have h_reorg : s62Scale 1 * (|δt| * |s62Scale pt.2| + |δa| * |s62Scale pa.2|) +
        s62Scale 1 * (|δt| * |s62Scale st.1| + |δa| * |s62Scale sa.1|) +
        s62Scale 1 * (|δt| * |s62Scale st.2| + |δa| * |s62Scale sa.2|) +
        s62Scale 1 * (|δt| * |s62Scale pt.1| + |δa| * |s62Scale pa.1|) +
        |δt| * s62Scale 1 + |δa| * s62Scale 1 =
        |δt| * (s62Scale 1 * (|s62Scale pt.2| + |s62Scale st.1| +
          |s62Scale st.2| + |s62Scale pt.1|) + s62Scale 1) +
        |δa| * (s62Scale 1 * (|s62Scale pa.2| + |s62Scale sa.1| +
          |s62Scale sa.2| + |s62Scale pa.1|) + s62Scale 1) := by ring
    rw [h_sub_id]
    linarith only [h_last, h_reorg, hm_pi, hm_sr, hm_si, hm_pr, s_pi, s_sr, s_si, s_pr,
      hd1, hd2, h_sl]
  have hdt_da_abs : δt * s62Scale rest + δa * s62Scale resa ≤
      s62Scale ((s62Abs rest * rt + s62Abs resa * da) / s62D + 1) := by
    have p1 : |δt * s62Scale rest| ≤ s62Scale rt * s62Scale (s62Abs rest) := by
      rw [abs_mul, s62_scale_abs_eq]
      exact mul_le_mul_of_nonneg_right hδt (s62Scale_nonneg (s62_abs_nonneg_int _))
    have p2 : |δa * s62Scale resa| ≤ s62Scale da * s62Scale (s62Abs resa) := by
      rw [abs_mul, s62_scale_abs_eq]
      exact mul_le_mul_of_nonneg_right hδa (s62Scale_nonneg (s62_abs_nonneg_int _))
    have hed := s62_real_div_le_ediv_add_one (n := s62Abs rest * rt + s62Abs resa * da) hD
    have heq : s62Scale rt * s62Scale (s62Abs rest) + s62Scale da * s62Scale (s62Abs resa) =
        ((s62Abs rest * rt + s62Abs resa * da : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    have h1 := (abs_le.mp p1).2
    have h2 := (abs_le.mp p2).2
    dsimp [s62Scale, s62D] at hed heq h1 h2 ⊢; push_cast at hed h1 h2 ⊢
    linarith only [h1, h2, hed, heq]
  have hr_err : gpi_r * r_pi + gsr_r * r_sr + gsi_r * r_si + gpr_r * r_pr ≤
      s62Scale ((s62Abs gpi * eP2 + s62Abs gsr * eS2 + s62Abs gsi * eS2 +
        s62Abs gpr * eP2) / s62D + (2 * eP2 + 2 * eS2) / s62D + 10) := by
    have h_g_abs : |gpi_r| ≤ s62Scale (s62Abs gpi + 1) ∧ |gsr_r| ≤ s62Scale (s62Abs gsr + 1) ∧
        |gsi_r| ≤ s62Scale (s62Abs gsi + 1) ∧ |gpr_r| ≤ s62Scale (s62Abs gpr + 1) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h := abs_sub_abs_le_abs_sub gpi_r (s62Scale gpi)
        rw [s62_scale_abs_eq] at h; rw [s62Scale_add]; linarith only [h, hgpi_e]
      · have h := abs_sub_abs_le_abs_sub gsr_r (s62Scale gsr)
        rw [s62_scale_abs_eq] at h; rw [s62Scale_add]; linarith only [h, hgsr_e]
      · have h := abs_sub_abs_le_abs_sub gsi_r (s62Scale gsi)
        rw [s62_scale_abs_eq] at h; rw [s62Scale_add]; linarith only [h, hgsi_e]
      · have h := abs_sub_abs_le_abs_sub gpr_r (s62Scale gpr)
        rw [s62_scale_abs_eq] at h; rw [s62Scale_add]; linarith only [h, hgpr_e]
    have b1 : gpi_r * r_pi ≤ s62Scale (s62Abs gpi + 1) * s62Scale eP2 :=
      le_trans (le_abs_self _) (by
        rw [abs_mul]; exact mul_le_mul h_g_abs.1 hrP_im (abs_nonneg _)
          (s62Scale_nonneg (by linarith only [s62_abs_nonneg_int gpi])))
    have b2 : gsr_r * r_sr ≤ s62Scale (s62Abs gsr + 1) * s62Scale eS2 :=
      le_trans (le_abs_self _) (by
        rw [abs_mul]; exact mul_le_mul h_g_abs.2.1 hrS_re (abs_nonneg _)
          (s62Scale_nonneg (by linarith only [s62_abs_nonneg_int gsr])))
    have b3 : gsi_r * r_si ≤ s62Scale (s62Abs gsi + 1) * s62Scale eS2 :=
      le_trans (le_abs_self _) (by
        rw [abs_mul]; exact mul_le_mul h_g_abs.2.2.1 hrS_im (abs_nonneg _)
          (s62Scale_nonneg (by linarith only [s62_abs_nonneg_int gsi])))
    have b4 : gpr_r * r_pr ≤ s62Scale (s62Abs gpr + 1) * s62Scale eP2 :=
      le_trans (le_abs_self _) (by
        rw [abs_mul]; exact mul_le_mul h_g_abs.2.2.2 hrP_re (abs_nonneg _)
          (s62Scale_nonneg (by linarith only [s62_abs_nonneg_int gpr])))
    have hed1 := s62_real_div_le_ediv_add_one (n := s62Abs gpi * eP2 + s62Abs gsr * eS2 +
      s62Abs gsi * eS2 + s62Abs gpr * eP2) hD
    have hed2 := s62_real_div_le_ediv_add_one (n := 2 * eP2 + 2 * eS2) hD
    have heq : s62Scale (s62Abs gpi + 1) * s62Scale eP2 +
        s62Scale (s62Abs gsr + 1) * s62Scale eS2 +
        s62Scale (s62Abs gsi + 1) * s62Scale eS2 +
        s62Scale (s62Abs gpr + 1) * s62Scale eP2 =
        ((s62Abs gpi * eP2 + s62Abs gsr * eS2 + s62Abs gsi * eS2 + s62Abs gpr * eP2 : Int) : ℝ) /
          (s62D : ℝ) / 1000000 +
        ((2 * eP2 + 2 * eS2 : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    dsimp [s62Scale, s62D] at b1 b2 b3 b4 hed1 hed2 heq ⊢
    push_cast at b1 b2 b3 b4 hed1 hed2 ⊢
    linarith only [b1, b2, b3, b4, heq, hed1, hed2]
  rw [hlin_split]
  dsimp [s62Scale] at hlin_da_dt hdt_da_abs hr_err ⊢
  push_cast at hlin_da_dt hdt_da_abs hr_err ⊢
  linarith only [hlin_da_dt, hdt_da_abs, hr_err]

private lemma s62_q4res_quad_err {d_pi d_pr d_sr d_si : ℝ} {pic prc src sic dpi dpr dsr dsi : Int}
    (hdpi : |d_pi| ≤ s62Scale dpi) (hdpr : |d_pr| ≤ s62Scale dpr)
    (hdsr : |d_sr| ≤ s62Scale dsr) (hdsi : |d_si| ≤ s62Scale dsi)
    (hdpi_nn : 0 ≤ dpi) (hdpr_nn : 0 ≤ dpr) (hdsr_nn : 0 ≤ dsr) :
    let picr := s62Scale pic
    let prcr := s62Scale prc
    let srcr := s62Scale src
    let sicr := s62Scale sic
    d_pi ^ 2 - d_pi * (srcr * d_si + sicr * d_sr + d_sr * d_si) -
        picr * (d_sr * d_si) + prcr * (d_si ^ 2) + d_pr * (2 * sicr * d_si + d_si ^ 2) ≤
      s62Scale ((dpi * dpi) / s62D +
        (dpi * ((s62Abs src * dsi + s62Abs sic * dsr + dsr * dsi) / s62D)) / s62D +
        (s62Abs pic * ((dsr * dsi) / s62D)) / s62D +
        (s62Abs prc * ((dsi * dsi) / s62D)) / s62D +
        (dpr * ((2 * s62Abs sic * dsi + dsi * dsi) / s62D)) / s62D) +
      s62Scale ((2 * dpi + s62Abs pic + s62Abs prc + 2 * dpr) / s62D + 20) := by
  intro picr prcr srcr sicr
  have hD : (0 : Int) < s62D := by decide
  have hb_sq_pi : d_pi ^ 2 ≤ s62Scale ((dpi * dpi) / s62D + 1) := by
    have hs : d_pi ^ 2 ≤ s62Scale dpi * s62Scale dpi := by
      have h := abs_le.mp hdpi
      exact (sq_le_sq' (by linarith only [h.1, s62Scale_nonneg hdpi_nn]) h.2).trans
        (le_of_eq (sq _))
    exact le_trans hs (s62_scale_mul_div_le dpi dpi)
  have hb_dsi2 : d_si ^ 2 ≤ s62Scale ((dsi * dsi) / s62D + 1) := by
    have hs : d_si ^ 2 ≤ s62Scale dsi * s62Scale dsi := by
      have h := abs_le.mp hdsi
      exact (sq_le_sq' h.1 h.2).trans
        (le_of_eq (sq _))
    exact le_trans hs (s62_scale_mul_div_le dsi dsi)
  have hb_sr_si : |d_sr * d_si| ≤ s62Scale ((dsr * dsi) / s62D + 1) := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hdsr hdsi (abs_nonneg _) (s62Scale_nonneg hdsr_nn))
      (s62_scale_mul_div_le dsr dsi)
  have hb_mid_pi : |srcr * d_si + sicr * d_sr + d_sr * d_si| ≤
      s62Scale ((s62Abs src * dsi + s62Abs sic * dsr + dsr * dsi) / s62D + 2) := by
    have p1 : |srcr * d_si| ≤ s62Scale (s62Abs src) * s62Scale dsi := by
      rw [abs_mul, show |srcr| = s62Scale (s62Abs src) from s62_scale_abs_eq src]
      exact mul_le_mul_of_nonneg_left hdsi (s62Scale_nonneg (s62_abs_nonneg_int src))
    have p2 : |sicr * d_sr| ≤ s62Scale (s62Abs sic) * s62Scale dsr := by
      rw [abs_mul, show |sicr| = s62Scale (s62Abs sic) from s62_scale_abs_eq sic]
      exact mul_le_mul_of_nonneg_left hdsr (s62Scale_nonneg (s62_abs_nonneg_int sic))
    have p3 : |d_sr * d_si| ≤ s62Scale dsr * s62Scale dsi := by
      rw [abs_mul]; exact mul_le_mul hdsr hdsi (abs_nonneg _) (s62Scale_nonneg hdsr_nn)
    have hed := s62_real_div_le_ediv_add_one
      (n := s62Abs src * dsi + s62Abs sic * dsr + dsr * dsi) hD
    have heq : s62Scale (s62Abs src) * s62Scale dsi + s62Scale (s62Abs sic) * s62Scale dsr +
        s62Scale dsr * s62Scale dsi =
        ((s62Abs src * dsi + s62Abs sic * dsr + dsr * dsi : Int) : ℝ) / (s62D : ℝ) /
          1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    have htri := abs_add_le (srcr * d_si + sicr * d_sr) (d_sr * d_si)
    have htri2 := abs_add_le (srcr * d_si) (sicr * d_sr)
    dsimp [s62Scale, s62D] at p1 p2 p3 hed heq ⊢; push_cast at p1 p2 p3 hed ⊢
    linarith only [htri, htri2, p1, p2, p3, hed, heq]
  have hb_mid_pr : |2 * sicr * d_si + d_si ^ 2| ≤
      s62Scale ((2 * s62Abs sic * dsi + dsi * dsi) / s62D + 2) := by
    have p1 : |2 * sicr * d_si| ≤ s62Scale (2 * s62Abs sic) * s62Scale dsi := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos,
        show |sicr| = s62Scale (s62Abs sic) from s62_scale_abs_eq sic]
      have heq2 : 2 * s62Scale (s62Abs sic) = s62Scale (2 * s62Abs sic) := by
        dsimp [s62Scale]; push_cast; ring
      rw [heq2]
      exact mul_le_mul_of_nonneg_left hdsi
        (s62Scale_nonneg (by linarith only [s62_abs_nonneg_int sic]))
    have p2 : |d_si ^ 2| ≤ s62Scale dsi * s62Scale dsi := by
      rw [abs_of_nonneg (sq_nonneg d_si)]
      exact le_trans (by
        have h := abs_le.mp hdsi
        exact sq_le_sq' h.1 h.2) (le_of_eq (sq _))
    have hed := s62_real_div_le_ediv_add_one (n := 2 * s62Abs sic * dsi + dsi * dsi) hD
    have heq : s62Scale (2 * s62Abs sic) * s62Scale dsi + s62Scale dsi * s62Scale dsi =
        ((2 * s62Abs sic * dsi + dsi * dsi : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    have htri := abs_add_le (2 * sicr * d_si) (d_si ^ 2)
    dsimp [s62Scale, s62D] at p1 p2 hed heq ⊢; push_cast at p1 p2 hed ⊢
    linarith only [htri, p1, p2, hed, heq]
  have ht_pi_mid : -(d_pi * (srcr * d_si + sicr * d_sr + d_sr * d_si)) ≤
      s62Scale ((dpi * ((s62Abs src * dsi + s62Abs sic * dsr + dsr * dsi) / s62D)) / s62D +
        (2 * dpi) / s62D + 2) := by
    have h_mul : -(d_pi * (srcr * d_si + sicr * d_sr + d_sr * d_si)) ≤
        s62Scale dpi * s62Scale ((s62Abs src * dsi + s62Abs sic * dsr + dsr * dsi) / s62D + 2) :=
      le_trans (neg_le_abs _) (by
        rw [abs_mul]
        exact mul_le_mul hdpi hb_mid_pi (abs_nonneg _) (s62Scale_nonneg hdpi_nn))
    set m1 := (s62Abs src * dsi + s62Abs sic * dsr + dsr * dsi) / s62D
    have hed1 := s62_real_div_le_ediv_add_one (n := dpi * m1) hD
    have hed2 := s62_real_div_le_ediv_add_one (n := 2 * dpi) hD
    have heq : s62Scale dpi * s62Scale (m1 + 2) =
        ((dpi * m1 : Int) : ℝ) / (s62D : ℝ) / 1000000 +
        ((2 * dpi : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    dsimp [s62Scale, s62D] at hed1 hed2 heq h_mul ⊢; push_cast at hed1 hed2 h_mul ⊢
    linarith only [h_mul, heq, hed1, hed2]
  have ht_pic : -(picr * (d_sr * d_si)) ≤
      s62Scale ((s62Abs pic * ((dsr * dsi) / s62D)) / s62D + s62Abs pic / s62D + 2) := by
    have h_mul : -(picr * (d_sr * d_si)) ≤
        s62Scale (s62Abs pic) * s62Scale ((dsr * dsi) / s62D + 1) :=
      le_trans (neg_le_abs _) (by
        rw [abs_mul]
        have hp : |picr| = s62Scale (s62Abs pic) := s62_scale_abs_eq pic
        rw [hp]
        exact mul_le_mul_of_nonneg_left hb_sr_si (s62Scale_nonneg (s62_abs_nonneg_int pic)))
    set m2 := (dsr * dsi) / s62D
    have hed1 := s62_real_div_le_ediv_add_one (n := s62Abs pic * m2) hD
    have hed2 := s62_real_div_le_ediv_add_one (n := s62Abs pic) hD
    have heq : s62Scale (s62Abs pic) * s62Scale (m2 + 1) =
        ((s62Abs pic * m2 : Int) : ℝ) / (s62D : ℝ) / 1000000 +
        ((s62Abs pic : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    dsimp [s62Scale, s62D] at hed1 hed2 heq h_mul ⊢; push_cast at hed1 hed2 h_mul ⊢
    linarith only [h_mul, heq, hed1, hed2]
  have ht_prc : prcr * d_si ^ 2 ≤
      s62Scale ((s62Abs prc * ((dsi * dsi) / s62D)) / s62D + s62Abs prc / s62D + 2) := by
    have h_mul : prcr * d_si ^ 2 ≤ s62Scale (s62Abs prc) * s62Scale ((dsi * dsi) / s62D + 1) := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg d_si)]
      have hp : |prcr| = s62Scale (s62Abs prc) := s62_scale_abs_eq prc
      rw [hp]
      exact mul_le_mul_of_nonneg_left hb_dsi2 (s62Scale_nonneg (s62_abs_nonneg_int prc))
    set m3 := (dsi * dsi) / s62D
    have hed1 := s62_real_div_le_ediv_add_one (n := s62Abs prc * m3) hD
    have hed2 := s62_real_div_le_ediv_add_one (n := s62Abs prc) hD
    have heq : s62Scale (s62Abs prc) * s62Scale (m3 + 1) =
        ((s62Abs prc * m3 : Int) : ℝ) / (s62D : ℝ) / 1000000 +
        ((s62Abs prc : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    dsimp [s62Scale, s62D] at hed1 hed2 heq h_mul ⊢; push_cast at hed1 hed2 h_mul ⊢
    linarith only [h_mul, heq, hed1, hed2]
  have ht_pr_mid : d_pr * (2 * sicr * d_si + d_si ^ 2) ≤
      s62Scale ((dpr * ((2 * s62Abs sic * dsi + dsi * dsi) / s62D)) / s62D +
        (2 * dpr) / s62D + 2) := by
    have h_mul : d_pr * (2 * sicr * d_si + d_si ^ 2) ≤
        s62Scale dpr * s62Scale ((2 * s62Abs sic * dsi + dsi * dsi) / s62D + 2) :=
      le_trans (le_abs_self _) (by
        rw [abs_mul]
        exact mul_le_mul hdpr hb_mid_pr (abs_nonneg _) (s62Scale_nonneg hdpr_nn))
    set m4 := (2 * s62Abs sic * dsi + dsi * dsi) / s62D
    have hed1 := s62_real_div_le_ediv_add_one (n := dpr * m4) hD
    have hed2 := s62_real_div_le_ediv_add_one (n := 2 * dpr) hD
    have heq : s62Scale dpr * s62Scale (m4 + 2) =
        ((dpr * m4 : Int) : ℝ) / (s62D : ℝ) / 1000000 +
        ((2 * dpr : Int) : ℝ) / (s62D : ℝ) / 1000000 := by
      dsimp [s62Scale, s62D]; push_cast; ring
    dsimp [s62Scale, s62D] at hed1 hed2 heq h_mul ⊢; push_cast at hed1 hed2 h_mul ⊢
    linarith only [h_mul, heq, hed1, hed2]
  have hed_tot := s62_real_div_le_ediv_add_one
    (n := 2 * dpi + s62Abs pic + s62Abs prc + 2 * dpr) hD
  have h_ed_sum : s62Scale ((2 * dpi) / s62D) + s62Scale (s62Abs pic / s62D) +
      s62Scale (s62Abs prc / s62D) + s62Scale ((2 * dpr) / s62D) ≤
      s62Scale ((2 * dpi + s62Abs pic + s62Abs prc + 2 * dpr) / s62D + 2) := by
    have h_a := s62_scale_ediv_le (n := 2 * dpi) hD
    have h_b := s62_scale_ediv_le (n := s62Abs pic) hD
    have h_c := s62_scale_ediv_le (n := s62Abs prc) hD
    have h_d := s62_scale_ediv_le (n := 2 * dpr) hD
    dsimp [s62Scale, s62D] at hed_tot h_a h_b h_c h_d ⊢; push_cast at hed_tot h_a h_b h_c h_d ⊢
    linarith only [h_a.1, h_b.1, h_c.1, h_d.1, hed_tot]
  dsimp [s62Scale] at hb_sq_pi ht_pi_mid ht_pic ht_prc ht_pr_mid h_ed_sum ⊢
  push_cast at hb_sq_pi ht_pi_mid ht_pic ht_prc ht_pr_mid h_ed_sum ⊢
  linarith only [hb_sq_pi, ht_pi_mid, ht_pic, ht_prc, ht_pr_mid, h_ed_sum]

private lemma s62_q4res_affine_sound {P S : ℂ} {pc pt pa sc st sa : S62C}
    {δt δa : ℝ} {eP2 eS2 rt da : Int}
    (hP : s62Norm1 (P - (s62ToC pc + (δt : ℂ) * s62ToC pt + (δa : ℂ) * s62ToC pa)) ≤
      s62Scale eP2)
    (hS : s62Norm1 (S - (s62ToC sc + (δt : ℂ) * s62ToC st + (δa : ℂ) * s62ToC sa)) ≤
      s62Scale eS2)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hrt : 0 ≤ rt) (hda : 0 ≤ da) (hrt_le : rt ≤ s62D) (hda_le : da ≤ s62D)
    (heP2 : 0 ≤ eP2) (heS2 : 0 ≤ eS2)
    (hchk : let pic := pc.2
      let prc := pc.1
      let src := sc.1
      let sic := sc.2
      let gpi := 2 * pic - (src * sic) / s62D
      let gsr := -(pic * sic) / s62D
      let gsi := (2 * prc * sic - pic * src) / s62D
      let gpr := (sic * sic) / s62D
      let resc := (pic * pic) / s62D - (((pic * src) / s62D) * sic) / s62D +
        (((prc * sic) / s62D) * sic) / s62D
      let rest := (gpi * pt.2 + gsr * st.1 + gsi * st.2 + gpr * pt.1) / s62D
      let resa := (gpi * pa.2 + gsr * sa.1 + gsi * sa.2 + gpr * pa.1) / s62D
      let dpi := (s62Abs pt.2 * rt + s62Abs pa.2 * da) / s62D + eP2 + 5
      let dpr := (s62Abs pt.1 * rt + s62Abs pa.1 * da) / s62D + eP2 + 5
      let dsr := (s62Abs st.1 * rt + s62Abs sa.1 * da) / s62D + eS2 + 5
      let dsi := (s62Abs st.2 * rt + s62Abs sa.2 * da) / s62D + eS2 + 5
      let remres := (s62Abs gpi * eP2 + s62Abs gsr * eS2 + s62Abs gsi * eS2 +
          s62Abs gpr * eP2) / s62D + (dpi * dpi) / s62D +
        (dpi * ((s62Abs src * dsi + s62Abs sic * dsr + dsr * dsi) / s62D)) / s62D +
        (s62Abs pic * ((dsr * dsi) / s62D)) / s62D +
        (s62Abs prc * ((dsi * dsi) / s62D)) / s62D +
        (dpr * ((2 * s62Abs sic * dsi + dsi * dsi) / s62D)) / s62D +
        (2 * s62Abs sic + s62Abs pic + s62Abs prc + 3 * dpi + 3 * dpr + dsr + 2 * dsi +
          2 * eP2 + 3 * eS2) / s62D + 200
      resc + (s62Abs rest * rt + s62Abs resa * da) / s62D + remres < 0) :
    P.im ^ 2 - P.im * S.re * S.im + P.re * S.im ^ 2 < 0 := by
  dsimp only at hchk
  have hD : (0 : Int) < s62D := by decide
  have ⟨hdpr, hdpi⟩ := s62_affine_coord_dev hP hδt hδa
  have ⟨hdsr, hdsi⟩ := s62_affine_coord_dev hS hδt hδa
  have hdpi_nn : 0 ≤ (s62Abs pt.2 * rt + s62Abs pa.2 * da) / s62D + eP2 + 5 := by
    have c : 0 ≤ (s62Abs pt.2 * rt + s62Abs pa.2 * da) / s62D := Int.ediv_nonneg (by
      have a1 := s62_abs_nonneg_int pt.2; have a2 := s62_abs_nonneg_int pa.2; nlinarith) hD.le
    linarith only [c, heP2]
  have hdpr_nn : 0 ≤ (s62Abs pt.1 * rt + s62Abs pa.1 * da) / s62D + eP2 + 5 := by
    have c : 0 ≤ (s62Abs pt.1 * rt + s62Abs pa.1 * da) / s62D := Int.ediv_nonneg (by
      have a1 := s62_abs_nonneg_int pt.1; have a2 := s62_abs_nonneg_int pa.1; nlinarith) hD.le
    linarith only [c, heP2]
  have hdsr_nn : 0 ≤ (s62Abs st.1 * rt + s62Abs sa.1 * da) / s62D + eS2 + 5 := by
    have c : 0 ≤ (s62Abs st.1 * rt + s62Abs sa.1 * da) / s62D := Int.ediv_nonneg (by
      have a1 := s62_abs_nonneg_int st.1; have a2 := s62_abs_nonneg_int sa.1; nlinarith) hD.le
    linarith only [c, heS2]
  have hdsi_nn : 0 ≤ (s62Abs st.2 * rt + s62Abs sa.2 * da) / s62D + eS2 + 5 := by
    have c : 0 ≤ (s62Abs st.2 * rt + s62Abs sa.2 * da) / s62D := Int.ediv_nonneg (by
      have a1 := s62_abs_nonneg_int st.2; have a2 := s62_abs_nonneg_int sa.2; nlinarith) hD.le
    linarith only [c, heS2]
  have h_id : P.im ^ 2 - P.im * S.re * S.im + P.re * S.im ^ 2 =
      (s62Scale pc.2 ^ 2 - s62Scale pc.2 * s62Scale sc.1 * s62Scale sc.2 +
        s62Scale pc.1 * s62Scale sc.2 ^ 2) +
      ((2 * s62Scale pc.2 - s62Scale sc.1 * s62Scale sc.2) * (P.im - s62Scale pc.2) +
        (-(s62Scale pc.2 * s62Scale sc.2)) * (S.re - s62Scale sc.1) +
        (2 * s62Scale pc.1 * s62Scale sc.2 - s62Scale pc.2 * s62Scale sc.1) *
          (S.im - s62Scale sc.2) +
        (s62Scale sc.2 * s62Scale sc.2) * (P.re - s62Scale pc.1)) +
      ((P.im - s62Scale pc.2) ^ 2 -
        (P.im - s62Scale pc.2) * (s62Scale sc.1 * (S.im - s62Scale sc.2) +
          s62Scale sc.2 * (S.re - s62Scale sc.1) +
          (S.re - s62Scale sc.1) * (S.im - s62Scale sc.2)) -
        s62Scale pc.2 * ((S.re - s62Scale sc.1) * (S.im - s62Scale sc.2)) +
        s62Scale pc.1 * (S.im - s62Scale sc.2) ^ 2 +
        (P.re - s62Scale pc.1) * (2 * s62Scale sc.2 * (S.im - s62Scale sc.2) +
          (S.im - s62Scale sc.2) ^ 2)) := by ring
  have hc := s62_q4res_center_err pc.2 pc.1 sc.1 sc.2
  have hl := s62_q4res_lin_err hP hS hδt hδa hrt_le hda_le heP2 heS2
  have hq := s62_q4res_quad_err (pic := pc.2) (prc := pc.1) (src := sc.1) (sic := sc.2)
    hdpi hdpr hdsr hdsi hdpi_nn hdpr_nn hdsr_nn
  set dpi := (s62Abs pt.2 * rt + s62Abs pa.2 * da) / s62D + eP2 + 5
  set dpr := (s62Abs pt.1 * rt + s62Abs pa.1 * da) / s62D + eP2 + 5
  set dsr := (s62Abs st.1 * rt + s62Abs sa.1 * da) / s62D + eS2 + 5
  set dsi := (s62Abs st.2 * rt + s62Abs sa.2 * da) / s62D + eS2 + 5
  have h0 := s62_ediv_add_le (s62Abs sc.2) (s62Abs sc.2) hD
  have h1 := s62_ediv_add_le dpi (2 * dpi + s62Abs pc.2 + s62Abs pc.1 + 2 * dpr) hD
  have h2 := s62_ediv_add_le dpr (dpi + (2 * dpi + s62Abs pc.2 + s62Abs pc.1 + 2 * dpr)) hD
  have h3 := s62_ediv_add_le dsr
    (dpr + (dpi + (2 * dpi + s62Abs pc.2 + s62Abs pc.1 + 2 * dpr))) hD
  have h4 := s62_ediv_add_le dsi
    (dsr + (dpr + (dpi + (2 * dpi + s62Abs pc.2 + s62Abs pc.1 + 2 * dpr)))) hD
  have h5 := s62_ediv_add_le (2 * eP2 + 2 * eS2)
    (dsi + (dsr + (dpr + (dpi + (2 * dpi + s62Abs pc.2 + s62Abs pc.1 + 2 * dpr))))) hD
  have h6 := s62_ediv_add_le (s62Abs sc.2 + s62Abs sc.2)
    ((2 * eP2 + 2 * eS2) +
      (dsi + (dsr + (dpr + (dpi + (2 * dpi + s62Abs pc.2 + s62Abs pc.1 + 2 * dpr)))))) hD
  have hm : ((s62Abs sc.2 + s62Abs sc.2) + ((2 * eP2 + 2 * eS2) +
      (dsi + (dsr + (dpr + (dpi + (2 * dpi + s62Abs pc.2 + s62Abs pc.1 + 2 * dpr))))))) /
      s62D ≤
      (2 * s62Abs sc.2 + s62Abs pc.2 + s62Abs pc.1 + 3 * dpi + 3 * dpr + dsr + 2 * dsi +
        2 * eP2 + 3 * eS2) / s62D :=
    s62_ediv_le_ediv hD (by linarith only [hdsi_nn, heS2])
  have h_sum_all : (2 * (s62Abs sc.2 / s62D) + 5) +
      (dpi / s62D + dpr / s62D + dsr / s62D + dsi / s62D + 12) + 1 +
      ((2 * eP2 + 2 * eS2) / s62D + 10) +
      ((2 * dpi + s62Abs pc.2 + s62Abs pc.1 + 2 * dpr) / s62D + 20) ≤
      (2 * s62Abs sc.2 + s62Abs pc.2 + s62Abs pc.1 + 3 * dpi + 3 * dpr + dsr + 2 * dsi +
        2 * eP2 + 3 * eS2) / s62D + 200 := by
    linarith only [h0, h1, h2, h3, h4, h5, h6, hm]
  have hs_all := s62_scale_mono h_sum_all
  have hchk_r : s62Scale ((pc.2 * pc.2) / s62D - (((pc.2 * sc.1) / s62D) * sc.2) / s62D +
      (((pc.1 * sc.2) / s62D) * sc.2) / s62D +
      (s62Abs (((2 * pc.2 - (sc.1 * sc.2) / s62D) * pt.2 +
        (-(pc.2 * sc.2) / s62D) * st.1 +
        ((2 * pc.1 * sc.2 - pc.2 * sc.1) / s62D) * st.2 +
        ((sc.2 * sc.2) / s62D) * pt.1) / s62D) * rt +
        s62Abs (((2 * pc.2 - (sc.1 * sc.2) / s62D) * pa.2 +
          (-(pc.2 * sc.2) / s62D) * sa.1 +
          ((2 * pc.1 * sc.2 - pc.2 * sc.1) / s62D) * sa.2 +
          ((sc.2 * sc.2) / s62D) * pa.1) / s62D) * da) / s62D +
      ((s62Abs (2 * pc.2 - (sc.1 * sc.2) / s62D) * eP2 +
          s62Abs (-(pc.2 * sc.2) / s62D) * eS2 +
          s62Abs ((2 * pc.1 * sc.2 - pc.2 * sc.1) / s62D) * eS2 +
          s62Abs ((sc.2 * sc.2) / s62D) * eP2) / s62D +
        (dpi * dpi) / s62D +
        (dpi * ((s62Abs sc.1 * dsi + s62Abs sc.2 * dsr + dsr * dsi) / s62D)) / s62D +
        (s62Abs pc.2 * ((dsr * dsi) / s62D)) / s62D +
        (s62Abs pc.1 * ((dsi * dsi) / s62D)) / s62D +
        (dpr * ((2 * s62Abs sc.2 * dsi + dsi * dsi) / s62D)) / s62D +
        (2 * s62Abs sc.2 + s62Abs pc.2 + s62Abs pc.1 + 3 * dpi + 3 * dpr + dsr + 2 * dsi +
          2 * eP2 + 3 * eS2) / s62D + 200)) < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hchk) (by norm_num)
  dsimp [s62Scale] at hc hl hq hs_all hchk_r
  push_cast at hc hl hq hs_all hchk_r
  rw [h_id]
  linarith only [hc, hl, hq, hs_all, hchk_r]

private lemma s62_affine_sub_add_sound {Xa Xb Xc : ℂ}
    {ca cb cc ta tb tc aa ab ac : S62C} {δt δa : ℝ} {ea eb ec : Int}
    (ha : s62Norm1 (Xa - (s62ToC ca + (δt : ℂ) * s62ToC ta + (δa : ℂ) * s62ToC aa)) ≤ s62Scale ea)
    (hb : s62Norm1 (Xb - (s62ToC cb + (δt : ℂ) * s62ToC tb + (δa : ℂ) * s62ToC ab)) ≤ s62Scale eb)
    (hc : s62Norm1 (Xc - (s62ToC cc + (δt : ℂ) * s62ToC tc + (δa : ℂ) * s62ToC ac)) ≤ s62Scale ec) :
    s62Norm1 ((Xa + Xb - Xc) - (s62ToC (s62Csub (s62Cadd ca cb) cc) +
      (δt : ℂ) * s62ToC (s62Csub (s62Cadd ta tb) tc) +
      (δa : ℂ) * s62ToC (s62Csub (s62Cadd aa ab) ac))) ≤ s62Scale (ea + eb + ec + 15) := by
  rw [s62_toC_sub, s62_toC_add, s62_toC_sub, s62_toC_add, s62_toC_sub, s62_toC_add]
  have hid : (Xa + Xb - Xc) - ((s62ToC ca + s62ToC cb - s62ToC cc) +
      (δt : ℂ) * (s62ToC ta + s62ToC tb - s62ToC tc) +
      (δa : ℂ) * (s62ToC aa + s62ToC ab - s62ToC ac)) =
      (Xa - (s62ToC ca + (δt : ℂ) * s62ToC ta + (δa : ℂ) * s62ToC aa)) +
      (Xb - (s62ToC cb + (δt : ℂ) * s62ToC tb + (δa : ℂ) * s62ToC ab)) -
      (Xc - (s62ToC cc + (δt : ℂ) * s62ToC tc + (δa : ℂ) * s62ToC ac)) := by ring
  rw [hid]
  have ht1 := s62_norm1_sub
    ((Xa - (s62ToC ca + (δt : ℂ) * s62ToC ta + (δa : ℂ) * s62ToC aa)) +
      (Xb - (s62ToC cb + (δt : ℂ) * s62ToC tb + (δa : ℂ) * s62ToC ab)))
    (Xc - (s62ToC cc + (δt : ℂ) * s62ToC tc + (δa : ℂ) * s62ToC ac))
  have ht2 := s62_norm1_add
    (Xa - (s62ToC ca + (δt : ℂ) * s62ToC ta + (δa : ℂ) * s62ToC aa))
    (Xb - (s62ToC cb + (δt : ℂ) * s62ToC tb + (δa : ℂ) * s62ToC ab))
  have hs : s62Scale ea + s62Scale eb + s62Scale ec ≤ s62Scale (ea + eb + ec + 15) := by
    dsimp [s62Scale]; push_cast; linarith
  linarith only [ht1, ht2, ha, hb, hc, hs]

private lemma s62CheckPairBoch_sound {Xa Xb : ℂ} {ca cb ta tb aa ab : S62C}
    {δt δa : ℝ} {ea eb rt da : Int}
    (ha : s62Norm1 (Xa - (s62ToC ca + (δt : ℂ) * s62ToC ta + (δa : ℂ) * s62ToC aa)) ≤ s62Scale ea)
    (hb : s62Norm1 (Xb - (s62ToC cb + (δt : ℂ) * s62ToC tb + (δa : ℂ) * s62ToC ab)) ≤ s62Scale eb)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hrt : 0 ≤ rt) (hda : 0 ≤ da) (hrt_le : rt ≤ s62D) (hda_le : da ≤ s62D)
    (hea : 0 ≤ ea)
    (hchk : s62CheckPairBoch ca cb ta tb aa ab ea eb
      ((s62CL1 ta * rt + s62CL1 aa * da) / s62D + ea + 5)
      ((s62CL1 tb * rt + s62CL1 ab * da) / s62D + eb + 5) rt da = true) :
    0 < (Xa * Xb).im := by
  dsimp [s62CheckPairBoch] at hchk
  have hchk' : 0 < (s62CmulD ca cb).2 -
      (s62Abs (s62Cadd (s62CmulD ta cb) (s62CmulD ca tb)).2 * rt +
        s62Abs (s62Cadd (s62CmulD aa cb) (s62CmulD ca ab)).2 * da) / s62D -
      (((s62CL1 ta * rt + s62CL1 aa * da) / s62D + ea + 5) *
        ((s62CL1 tb * rt + s62CL1 ab * da) / s62D + eb + 5) +
        ea * s62CL1 cb + eb * s62CL1 ca) / s62D - 20 := by
    have ht := of_decide_eq_true hchk; omega
  have hm := (s62_affine_mul_sound ha hb hδt hδa hrt hda hrt_le hda_le hea).2.2
  exact s62_affine_im_gt_zero hm hδt hδa (by omega)

private lemma s62CheckTripleBoch_sound {X0 X1 X2 : ℂ} {c0 c1 c2 t0 t1 t2 a0 a1 a2 : S62C}
    {δt δa : ℝ} {e0 e1 e2 rt da : Int}
    (h0 : s62Norm1 (X0 - (s62ToC c0 + (δt : ℂ) * s62ToC t0 + (δa : ℂ) * s62ToC a0)) ≤ s62Scale e0)
    (h1 : s62Norm1 (X1 - (s62ToC c1 + (δt : ℂ) * s62ToC t1 + (δa : ℂ) * s62ToC a1)) ≤ s62Scale e1)
    (h2 : s62Norm1 (X2 - (s62ToC c2 + (δt : ℂ) * s62ToC t2 + (δa : ℂ) * s62ToC a2)) ≤ s62Scale e2)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hrt : 0 ≤ rt) (hda : 0 ≤ da) (hrt_le : rt ≤ s62D) (hda_le : da ≤ s62D)
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1)
    (hchk : s62CheckTripleBoch c0 c1 c2 t0 t1 t2 a0 a1 a2 e0 e1 e2
      ((s62CL1 t0 * rt + s62CL1 a0 * da) / s62D + e0 + 5)
      ((s62CL1 t1 * rt + s62CL1 a1 * da) / s62D + e1 + 5)
      ((s62CL1 t2 * rt + s62CL1 a2 * da) / s62D + e2 + 5) rt da = true) :
    0 < (X0 * X1 * X2).im := by
  dsimp [s62CheckTripleBoch] at hchk
  have hD : (0 : Int) < s62D := by decide
  have hm01 := s62_affine_mul_sound h0 h1 hδt hδa hrt hda hrt_le hda_le he0
  set d0 := (s62CL1 t0 * rt + s62CL1 a0 * da) / s62D + e0 + 5
  set d1 := (s62CL1 t1 * rt + s62CL1 a1 * da) / s62D + e1 + 5
  set d2 := (s62CL1 t2 * rt + s62CL1 a2 * da) / s62D + e2 + 5
  set p01 := s62CmulD c0 c1
  set p01t := s62Cadd (s62CmulD t0 c1) (s62CmulD c0 t1)
  set p01a := s62Cadd (s62CmulD a0 c1) (s62CmulD c0 a1)
  set e01_core := (d0 * d1 + e0 * s62CL1 c1 + e1 * s62CL1 c0) / s62D + 11
  set e01 := (d0 * d1 + e0 * s62CL1 c1 + e1 * s62CL1 c0) / s62D + 20
  have hd0_nn : 0 ≤ d0 := by
    have hed : 0 ≤ (s62CL1 t0 * rt + s62CL1 a0 * da) / s62D :=
      Int.ediv_nonneg (by nlinarith only [s62_cl1_nonneg t0, s62_cl1_nonneg a0, hrt, hda]) hD.le
    dsimp [d0]; linarith only [hed, he0]
  have hd1_nn : 0 ≤ d1 := by
    have hed : 0 ≤ (s62CL1 t1 * rt + s62CL1 a1 * da) / s62D :=
      Int.ediv_nonneg (by nlinarith only [s62_cl1_nonneg t1, s62_cl1_nonneg a1, hrt, hda]) hD.le
    dsimp [d1]; linarith only [hed, he1]
  have he01_core_nn : 0 ≤ e01_core := by
    have hed : 0 ≤ (d0 * d1 + e0 * s62CL1 c1 + e1 * s62CL1 c0) / s62D :=
      Int.ediv_nonneg (by
        nlinarith only [hd0_nn, hd1_nn, he0, he1, s62_cl1_nonneg c1, s62_cl1_nonneg c0]) hD.le
    dsimp [e01_core]; linarith only [hed]
  have hm01_tight := s62_affine_mul_tight h0 h1 hδt hδa hrt_le hda_le he0 hm01.1 hm01.2.1 hd0_nn
  have hd01_core := s62_affine_dev hm01_tight hδt hδa
  set d01 := (s62CL1 p01t * rt + s62CL1 p01a * da) / s62D + e01
  have hd01_nn : 0 ≤ d01 := by
    have hed : 0 ≤ (s62CL1 p01t * rt + s62CL1 p01a * da) / s62D :=
      Int.ediv_nonneg (by
        nlinarith only [s62_cl1_nonneg p01t, s62_cl1_nonneg p01a, hrt, hda]) hD.le
    dsimp [d01, e01]; linarith only [hed, he01_core_nn]
  have hd01_le : s62Norm1 (X0 * X1 - s62ToC p01) ≤ s62Scale d01 :=
    le_trans hd01_core (s62_scale_mono (by
      dsimp [d01, p01t, p01a, e01, e01_core]; omega))
  have hd2_le : s62Norm1 (X2 - s62ToC c2) ≤ s62Scale d2 :=
    le_trans (s62_affine_dev h2 hδt hδa) (s62_scale_mono (by dsimp [d2]; omega))
  have hm012 := s62_affine_mul_tight hm01_tight h2 hδt hδa hrt_le hda_le he01_core_nn
    hd01_le hd2_le hd01_nn
  set e012 := (d01 * d2 + e01 * s62CL1 c2 + e2 * s62CL1 p01) / s62D + 20
  have he01_mono : d01 * d2 + e01_core * s62CL1 c2 + e2 * s62CL1 p01 ≤
      d01 * d2 + e01 * s62CL1 c2 + e2 * s62CL1 p01 := by
    nlinarith only [s62_cl1_nonneg c2, show e01_core ≤ e01 by omega]
  have he_div_mono : (d01 * d2 + e01_core * s62CL1 c2 + e2 * s62CL1 p01) / s62D + 11 ≤ e012 := by
    have hdv := s62_ediv_le_ediv hD he01_mono
    dsimp [e012]; omega
  have hm012' : s62Norm1 (X0 * X1 * X2 - (s62ToC (s62CmulD p01 c2) +
      (δt : ℂ) * s62ToC (s62Cadd (s62CmulD p01t c2) (s62CmulD p01 t2)) +
      (δa : ℂ) * s62ToC (s62Cadd (s62CmulD p01a c2) (s62CmulD p01 a2)))) ≤ s62Scale e012 :=
    le_trans hm012 (s62_scale_mono he_div_mono)
  have hchk' := of_decide_eq_true hchk
  exact s62_affine_im_gt_zero hm012' hδt hδa (by
    dsimp [s62Scale, p01, p01t, p01a, e01, d01, e012] at hchk' ⊢; omega)

private lemma s62CheckQ4Branch_sound (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    {a b c : Fin 3} (hpa : permInv3 π W 0 = W a) (hpb : permInv3 π W 1 = W b)
    (hpc : permInv3 π W 2 = W c)
    {wca wcb wcc wta wtb wtc waa wab wac : S62C}
    {δt δa : ℝ} {ea eb ec rt da : Int}
    (ha : s62Norm1 (W a - (s62ToC wca + (δt : ℂ) * s62ToC wta + (δa : ℂ) * s62ToC waa)) ≤
      s62Scale ea)
    (hb : s62Norm1 (W b - (s62ToC wcb + (δt : ℂ) * s62ToC wtb + (δa : ℂ) * s62ToC wab)) ≤
      s62Scale eb)
    (hc : s62Norm1 (W c - (s62ToC wcc + (δt : ℂ) * s62ToC wtc + (δa : ℂ) * s62ToC wac)) ≤
      s62Scale ec)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hrt : 0 ≤ rt) (hda : 0 ≤ da) (hrt_le : rt ≤ s62D) (hda_le : da ≤ s62D)
    (hea : 0 ≤ ea) (heb : 0 ≤ eb) (hec : 0 ≤ ec)
    (him_a : (W a).im < 0) (him_b : (W b).im < 0)
    (hchk : s62CheckQ4Branch wca wcb wcc wta wtb wtc waa wab wac ea eb ec rt da = true) :
    W ∈ invariantPermutedTube3 := by
  dsimp [s62CheckQ4Branch] at hchk
  have hD : (0 : Int) < s62D := by decide
  split_ifs at hchk with hs_pos hp_pos
  · have hS_aff := s62_affine_sub_add_sound ha hb hc
    have hS_im := s62_affine_im_gt_zero hS_aff hδt hδa hs_pos
    have hP_aff := (s62_affine_mul_sound ha hb hδt hδa hrt hda hrt_le hda_le hea).2.2
    have hP_im := s62_affine_im_gt_zero hP_aff hδt hδa hp_pos
    refine s62_mem_invariantPermutedTube3_of_perm_q4_alg π ?_ ?_ ?_ (Or.inl ?_)
    · rw [hpa]; exact him_a
    · rw [hpb]; exact him_b
    · rw [hpa, hpb, hpc]; exact hS_im
    · rw [hpa, hpb]; exact hP_im
  · have hS_aff := s62_affine_sub_add_sound ha hb hc
    have hS_im := s62_affine_im_gt_zero hS_aff hδt hδa hs_pos
    have hP_aff := (s62_affine_mul_sound ha hb hδt hδa hrt hda hrt_le hda_le hea).2.2
    have hdwa : 0 ≤ (s62CL1 wta * rt + s62CL1 waa * da) / s62D + ea + 5 := by
      have hed : 0 ≤ (s62CL1 wta * rt + s62CL1 waa * da) / s62D :=
        Int.ediv_nonneg (by nlinarith only [s62_cl1_nonneg wta, s62_cl1_nonneg waa, hrt, hda]) hD.le
      linarith only [hed, hea]
    have hdwb : 0 ≤ (s62CL1 wtb * rt + s62CL1 wab * da) / s62D + eb + 5 := by
      have hed : 0 ≤ (s62CL1 wtb * rt + s62CL1 wab * da) / s62D :=
        Int.ediv_nonneg (by nlinarith only [s62_cl1_nonneg wtb, s62_cl1_nonneg wab, hrt, hda]) hD.le
      linarith only [hed, heb]
    have heP2 : 0 ≤ (((s62CL1 wta * rt + s62CL1 waa * da) / s62D + ea + 5) *
        ((s62CL1 wtb * rt + s62CL1 wab * da) / s62D + eb + 5) +
        ea * s62CL1 wcb + eb * s62CL1 wca) / s62D + 20 := by
      have hed : 0 ≤ (((s62CL1 wta * rt + s62CL1 waa * da) / s62D + ea + 5) *
          ((s62CL1 wtb * rt + s62CL1 wab * da) / s62D + eb + 5) +
          ea * s62CL1 wcb + eb * s62CL1 wca) / s62D :=
        Int.ediv_nonneg (by
          nlinarith only [hdwa, hdwb, hea, heb, s62_cl1_nonneg wcb, s62_cl1_nonneg wca]) hD.le
      linarith only [hed]
    have heS2 : 0 ≤ ea + eb + ec + 15 := by omega
    have hres := s62_q4res_affine_sound hP_aff hS_aff hδt hδa hrt hda hrt_le hda_le heP2 heS2
      (of_decide_eq_true hchk)
    refine s62_mem_invariantPermutedTube3_of_perm_q4_alg π ?_ ?_ ?_ (Or.inr ?_)
    · rw [hpa]; exact him_a
    · rw [hpb]; exact him_b
    · rw [hpa, hpb, hpc]; exact hS_im
    · change ((permInv3 π W 0 * permInv3 π W 1).im) ^ 2 -
        (permInv3 π W 0 * permInv3 π W 1).im *
          (permInv3 π W 0 + permInv3 π W 1 - permInv3 π W 2).re *
          (permInv3 π W 0 + permInv3 π W 1 - permInv3 π W 2).im +
        (permInv3 π W 0 * permInv3 π W 1).re *
          (permInv3 π W 0 + permInv3 π W 1 - permInv3 π W 2).im ^ 2 < 0
      rw [hpa, hpb, hpc]; exact hres

lemma s62CheckQ4Branch1D_sound {W : Fin 3 → ℂ} {wc0 wc1 wc2 wa0 wa1 wa2 : S62C}
    {δa : ℝ} {e0 e1 e2 da : Int}
    (h0 : s62Norm1 (W 0 - (s62ToC wc0 + (δa : ℂ) * s62ToC wa0)) ≤ s62Scale e0)
    (h1 : s62Norm1 (W 1 - (s62ToC wc1 + (δa : ℂ) * s62ToC wa1)) ≤ s62Scale e1)
    (h2 : s62Norm1 (W 2 - (s62ToC wc2 + (δa : ℂ) * s62ToC wa2)) ≤ s62Scale e2)
    (hδa : |δa| ≤ s62Scale da) (hda : 0 ≤ da) (hda_le : da ≤ s62D)
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hq4 : 0 < (W 0).re ∧ (W 0).im < 0 ∧ 0 < (W 1).re ∧ (W 1).im < 0)
    (hchk : s62CheckQ4Branch1D wc0 wc1 wc2 wa0 wa1 wa2 e0 e1 e2 da = true) :
    W ∈ invariantTube11D3 := by
  dsimp [s62CheckQ4Branch1D] at hchk
  have hD : (0 : Int) < s62D := by decide
  have h0' : s62Norm1 (W 0 - (s62ToC wc0 + ((0 : ℝ) : ℂ) * s62ToC (0, 0) +
      (δa : ℂ) * s62ToC wa0)) ≤ s62Scale e0 := by simpa using h0
  have h1' : s62Norm1 (W 1 - (s62ToC wc1 + ((0 : ℝ) : ℂ) * s62ToC (0, 0) +
      (δa : ℂ) * s62ToC wa1)) ≤ s62Scale e1 := by simpa using h1
  have h2' : s62Norm1 (W 2 - (s62ToC wc2 + ((0 : ℝ) : ℂ) * s62ToC (0, 0) +
      (δa : ℂ) * s62ToC wa2)) ≤ s62Scale e2 := by simpa using h2
  split_ifs at hchk with hs_pos
  have hs_pos' : 0 < (s62Csub (s62Cadd wc0 wc1) wc2).2 -
      (s62Abs (s62Csub (s62Cadd (0, 0) (0, 0)) (0, 0)).2 * 0 +
        s62Abs (s62Csub (s62Cadd wa0 wa1) wa2).2 * da) / s62D - (e0 + e1 + e2 + 15) := by
    simpa [s62Cadd, s62Csub, s62Abs] using hs_pos
  have hS_aff := s62_affine_sub_add_sound h0' h1' h2'
  have hS_im := s62_affine_im_gt_zero hS_aff (by simp [s62Scale]) hδa hs_pos'
  have hP_aff := (s62_affine_mul_sound h0' h1' (by simp [s62Scale]) hδa le_rfl hda
    (by decide) hda_le he0).2.2
  have hd0 : 0 ≤ (s62CL1 wa0 * da) / s62D + e0 + 5 := by
    have hed : 0 ≤ (s62CL1 wa0 * da) / s62D :=
      Int.ediv_nonneg (Int.mul_nonneg (s62_cl1_nonneg _) hda) hD.le
    linarith only [hed, he0]
  have hd1 : 0 ≤ (s62CL1 wa1 * da) / s62D + e1 + 5 := by
    have hed : 0 ≤ (s62CL1 wa1 * da) / s62D :=
      Int.ediv_nonneg (Int.mul_nonneg (s62_cl1_nonneg _) hda) hD.le
    linarith only [hed, he1]
  have heP2 : 0 ≤ (((s62CL1 (0, 0) * 0 + s62CL1 wa0 * da) / s62D + e0 + 5) *
      ((s62CL1 (0, 0) * 0 + s62CL1 wa1 * da) / s62D + e1 + 5) +
      e0 * s62CL1 wc1 + e1 * s62CL1 wc0) / s62D + 20 := by
    have hed : 0 ≤ ((s62CL1 wa0 * da / s62D + e0 + 5) * (s62CL1 wa1 * da / s62D + e1 + 5) +
        e0 * s62CL1 wc1 + e1 * s62CL1 wc0) / s62D :=
      Int.ediv_nonneg (by
        nlinarith only [hd0, hd1, he0, he1, s62_cl1_nonneg wc1, s62_cl1_nonneg wc0]) hD.le
    have hz : s62CL1 (0, 0) * 0 = 0 := rfl
    rw [hz, zero_add, zero_add]
    linarith only [hed]
  have heS2 : 0 ≤ e0 + e1 + e2 + 15 := by omega
  have hres := s62_q4res_affine_sound hP_aff hS_aff (by simp [s62Scale]) hδa le_rfl hda
    (by decide) hda_le heP2 heS2 (by
      have ht := of_decide_eq_true hchk
      simpa [s62Cadd, s62Csub, s62CmulD, s62Abs, s62CL1, s62D] using ht)
  rw [← invariantExtendedTube3_eq_invariantTube11D3]
  exact s62_mem_invariantExtendedTube3_of_q4_alg hq4.2.1 hq4.2.2.2 hS_im (Or.inr hres)

private lemma s62_perm_cyc1_eq (W : Fin 3 → ℂ) :
    permInv3 (Equiv.swap 0 1 * Equiv.swap 1 2) W 0 = W 1 ∧
      permInv3 (Equiv.swap 0 1 * Equiv.swap 1 2) W 1 = W 2 ∧
      permInv3 (Equiv.swap 0 1 * Equiv.swap 1 2) W 2 = W 0 := by
  dsimp [permInv3]
  exact ⟨by congr 1, by congr 1, by congr 1⟩

private lemma s62_perm_cyc2_eq (W : Fin 3 → ℂ) :
    permInv3 (Equiv.swap 1 2 * Equiv.swap 0 1) W 0 = W 2 ∧
      permInv3 (Equiv.swap 1 2 * Equiv.swap 0 1) W 1 = W 0 ∧
      permInv3 (Equiv.swap 1 2 * Equiv.swap 0 1) W 2 = W 1 := by
  dsimp [permInv3]
  exact ⟨by congr 1, by congr 1, by congr 1⟩

private lemma s62_perm_id_eq (W : Fin 3 → ℂ) :
    permInv3 (1 : Equiv.Perm (Fin 3)) W 0 = W 0 ∧
      permInv3 (1 : Equiv.Perm (Fin 3)) W 1 = W 1 ∧
      permInv3 (1 : Equiv.Perm (Fin 3)) W 2 = W 2 := by
  dsimp [permInv3]; simp

lemma s62CheckGlobalBlock_sound {W : Fin 3 → ℂ}
    {wc0 wc1 wc2 wt0 wt1 wt2 wa0 wa1 wa2 : S62C} {δt δa : ℝ} {e0 e1 e2 rt da : Int}
    (h0 : s62Norm1 (W 0 - (s62ToC wc0 + (δt : ℂ) * s62ToC wt0 + (δa : ℂ) * s62ToC wa0)) ≤
      s62Scale e0)
    (h1 : s62Norm1 (W 1 - (s62ToC wc1 + (δt : ℂ) * s62ToC wt1 + (δa : ℂ) * s62ToC wa1)) ≤
      s62Scale e1)
    (h2 : s62Norm1 (W 2 - (s62ToC wc2 + (δt : ℂ) * s62ToC wt2 + (δa : ℂ) * s62ToC wa2)) ≤
      s62Scale e2)
    (hδt : |δt| ≤ s62Scale rt) (hδa : |δa| ≤ s62Scale da)
    (hrt : 0 ≤ rt) (hda : 0 ≤ da) (hrt_le : rt ≤ s62D) (hda_le : da ≤ s62D)
    (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (hchk : s62CheckGlobalBlock wc0 wc1 wc2 wt0 wt1 wt2 wa0 wa1 wa2 e0 e1 e2 rt da = true) :
    W ∈ globalInvExtDomain3 := by
  dsimp [s62CheckGlobalBlock] at hchk
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ((⟨⟨⟨hm0, hm1⟩, hm2⟩, hboch⟩ | ⟨⟨hm0, hm1⟩, hq0⟩) |
      ⟨⟨hm1, hm2⟩, hq1⟩) | ⟨⟨hm2, hm0⟩, hq2⟩
  · have him0 := s62_affine_im_lt_zero h0 hδt hδa hm0
    have him1 := s62_affine_im_lt_zero h1 hδt hδa hm1
    have him2 := s62_affine_im_lt_zero h2 hδt hδa hm2
    refine Or.inr (s62_mem_bochnerInvDomain3_of_im_neg (fun k => by fin_cases k <;> assumption) ?_)
    rcases hboch with ((hp01 | hp02) | hp12) | hp012
    · exact Or.inr (Or.inl
        (s62CheckPairBoch_sound h0 h1 hδt hδa hrt hda hrt_le hda_le he0 hp01))
    · exact Or.inr (Or.inr (Or.inl
        (s62CheckPairBoch_sound h0 h2 hδt hδa hrt hda hrt_le hda_le he0 hp02)))
    · exact Or.inr (Or.inr (Or.inr
        (s62CheckPairBoch_sound h1 h2 hδt hδa hrt hda hrt_le hda_le he1 hp12)))
    · exact Or.inl
        (s62CheckTripleBoch_sound h0 h1 h2 hδt hδa hrt hda hrt_le hda_le he0 he1 hp012)
  · have him0 := s62_affine_im_lt_zero h0 hδt hδa hm0
    have him1 := s62_affine_im_lt_zero h1 hδt hδa hm1
    have hp := s62_perm_id_eq W
    exact Or.inl (s62CheckQ4Branch_sound 1 hp.1 hp.2.1 hp.2.2 h0 h1 h2 hδt hδa hrt hda
      hrt_le hda_le he0 he1 he2 him0 him1 hq0)
  · have him1 := s62_affine_im_lt_zero h1 hδt hδa hm1
    have him2 := s62_affine_im_lt_zero h2 hδt hδa hm2
    have hp := s62_perm_cyc1_eq W
    exact Or.inl (s62CheckQ4Branch_sound (Equiv.swap 0 1 * Equiv.swap 1 2) hp.1 hp.2.1 hp.2.2
      h1 h2 h0 hδt hδa hrt hda hrt_le hda_le he1 he2 he0 him1 him2 hq1)
  · have him2 := s62_affine_im_lt_zero h2 hδt hδa hm2
    have him0 := s62_affine_im_lt_zero h0 hδt hδa hm0
    have hp := s62_perm_cyc2_eq W
    exact Or.inl (s62CheckQ4Branch_sound (Equiv.swap 1 2 * Equiv.swap 0 1) hp.1 hp.2.1 hp.2.2
      h2 h0 h1 hδt hδa hrt hda hrt_le hda_le he2 he0 he1 him2 him0 hq2)

lemma s62_norm_toC_le_s62Norm1 (z : S62C) : ‖s62ToC z‖ ≤ s62Scale (s62CL1 z) := by
  rw [← s62_norm1_toC]
  exact s62_norm_le_norm1 _

lemma s62_isOpen_invExpMap3_of_sub_strip {U : Set (Fin 3 → ℂ)}
    (hU_open : IsOpen U) (hU_sub : U ⊆ TubeDomain logStripBase3) :
    IsOpen (invExpMap3 '' U) ∧ invExpMap3 '' U ⊆ invariantCutDomain3 := by
  have h_eq : invExpMap3 '' U = invariantCutDomain3 ∩ invLogMap3 ⁻¹' U := by
    ext W
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact ⟨invExpMap3_mem_invariantCutDomain3 (hU_sub hZ),
        by rwa [Set.mem_preimage, invLogMap3_invExpMap3 (hU_sub hZ)]⟩
    · rintro ⟨hW_cut, hW_U⟩
      exact ⟨invLogMap3 W, hW_U, invExpMap3_invLogMap3 hW_cut⟩
  refine ⟨?_, fun _ ⟨Z, hZ, h⟩ => h ▸ invExpMap3_mem_invariantCutDomain3 (hU_sub hZ)⟩
  rw [h_eq, isOpen_iff_mem_nhds]
  intro W hW
  rw [← isOpen_invariantCutDomain3.nhdsWithin_eq hW.1]
  exact Filter.inter_mem self_mem_nhdsWithin
    ((continuousOn_invLogMap3 W hW.1).preimage_mem_nhdsWithin (hU_open.mem_nhds hW.2))

lemma s62_isOpen_logTubular {c d : Fin 3 → ℂ} {a b r : ℝ} :
    IsOpen { Z : Fin 3 → ℂ | ∃ t ∈ Set.Ioo a b, ∀ k : Fin 3, dist (Z k) (c k + t • d k) < r } := by
  rw [isOpen_iff_forall_mem_open]
  intro Z ⟨t, ht, hdist⟩
  let eps : ℝ := min (dist (Z 0) (c 0 + t • d 0))
    (min (dist (Z 1) (c 1 + t • d 1)) (dist (Z 2) (c 2 + t • d 2)))
  have hmax : max (dist (Z 0) (c 0 + t • d 0))
      (max (dist (Z 1) (c 1 + t • d 1)) (dist (Z 2) (c 2 + t • d 2))) < r := by
    simp only [max_lt_iff]
    exact ⟨hdist 0, hdist 1, hdist 2⟩
  clear eps
  let dmax : ℝ := max (dist (Z 0) (c 0 + t • d 0))
    (max (dist (Z 1) (c 1 + t • d 1)) (dist (Z 2) (c 2 + t • d 2)))
  refine ⟨Metric.ball Z (r - dmax), fun Z' hZ' => ⟨t, ht, fun k => ?_⟩, Metric.isOpen_ball, ?_⟩
  · have hk1 : dist (Z' k) (Z k) < r - dmax := (dist_pi_lt_iff (sub_pos.mpr hmax)).mp hZ' k
    have hk2 : dist (Z k) (c k + t • d k) ≤ dmax := by
      rcases s62_fin3_cases k with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    linarith [dist_triangle (Z' k) (Z k) (c k + t • d k)]
  · exact Metric.mem_ball_self (sub_pos.mpr hmax)

lemma s62_convex_logTubular {c d : Fin 3 → ℂ} {a b r : ℝ} :
    Convex ℝ
      { Z : Fin 3 → ℂ | ∃ t ∈ Set.Ioo a b, ∀ k : Fin 3, dist (Z k) (c k + t • d k) < r } := by
  intro Z₁ ⟨t₁, ht₁, hd₁⟩ Z₂ ⟨t₂, ht₂, hd₂⟩ c₁ c₂ hc₁ hc₂ hcc
  refine ⟨c₁ * t₁ + c₂ * t₂, ⟨?_, ?_⟩, fun k => ?_⟩
  · have heq : (c₁ * t₁ + c₂ * t₂) - a = c₁ * (t₁ - a) + c₂ * (t₂ - a) := by
      calc (c₁ * t₁ + c₂ * t₂) - a = (c₁ * t₁ + c₂ * t₂) - (c₁ + c₂) * a := by rw [hcc, one_mul]
        _ = _ := by ring
    by_cases h1 : c₁ = 0
    · rw [h1, zero_mul, zero_add]
      have h2 : c₂ = 1 := by linarith
      rw [h2, one_mul]; exact ht₂.1
    · have hc1p : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm h1)
      have hpos1 : 0 < c₁ * (t₁ - a) := mul_pos hc1p (sub_pos.mpr ht₁.1)
      have hnn2 : 0 ≤ c₂ * (t₂ - a) := mul_nonneg hc₂ (sub_nonneg.mpr ht₂.1.le)
      linarith
  · have heq : b - (c₁ * t₁ + c₂ * t₂) = c₁ * (b - t₁) + c₂ * (b - t₂) := by
      calc b - (c₁ * t₁ + c₂ * t₂) = (c₁ + c₂) * b - (c₁ * t₁ + c₂ * t₂) := by rw [hcc, one_mul]
        _ = _ := by ring
    by_cases h1 : c₁ = 0
    · rw [h1, zero_mul, zero_add]
      have h2 : c₂ = 1 := by linarith
      rw [h2, one_mul]; exact ht₂.2
    · have hc1p : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm h1)
      have hpos1 : 0 < c₁ * (b - t₁) := mul_pos hc1p (sub_pos.mpr ht₁.2)
      have hnn2 : 0 ≤ c₂ * (b - t₂) := mul_nonneg hc₂ (sub_nonneg.mpr ht₂.2.le)
      linarith
  · have hlin : (c₁ • Z₁ + c₂ • Z₂) k - (c k + (c₁ * t₁ + c₂ * t₂) • d k) =
        (c₁ : ℂ) * (Z₁ k - (c k + t₁ • d k)) + (c₂ : ℂ) * (Z₂ k - (c k + t₂ • d k)) := by
      have hcc_c : (c₁ : ℂ) + (c₂ : ℂ) = 1 := by exact_mod_cast hcc
      change (c₁ : ℂ) * Z₁ k + (c₂ : ℂ) * Z₂ k -
          (c k + ((c₁ * t₁ + c₂ * t₂ : ℝ) : ℂ) * d k) =
        (c₁ : ℂ) * (Z₁ k - (c k + (t₁ : ℂ) * d k)) +
          (c₂ : ℂ) * (Z₂ k - (c k + (t₂ : ℂ) * d k))
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
      calc (c₁ : ℂ) * Z₁ k + (c₂ : ℂ) * Z₂ k -
            (c k + ((c₁ : ℂ) * (t₁ : ℂ) + (c₂ : ℂ) * (t₂ : ℂ)) * d k)
          = (c₁ : ℂ) * Z₁ k + (c₂ : ℂ) * Z₂ k -
              (((c₁ : ℂ) + (c₂ : ℂ)) * c k +
                ((c₁ : ℂ) * (t₁ : ℂ) + (c₂ : ℂ) * (t₂ : ℂ)) * d k) := by rw [hcc_c, one_mul]
        _ = _ := by ring
    rw [dist_eq_norm, hlin]
    have htri := norm_add_le ((c₁ : ℂ) * (Z₁ k - (c k + t₁ • d k)))
      ((c₂ : ℂ) * (Z₂ k - (c k + t₂ • d k)))
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂] at htri
    have h2 : c₂ * ‖Z₂ k - (c k + t₂ • d k)‖ ≤ c₂ * r :=
      mul_le_mul_of_nonneg_left (le_of_lt (by simpa [dist_eq_norm] using hd₂ k)) hc₂
    by_cases hc1z : c₁ = 0
    · rw [hc1z] at htri ⊢
      simp only [Complex.ofReal_zero, zero_mul, zero_add] at htri ⊢
      have hc2o : c₂ = 1 := by linarith
      simp only [hc2o, Complex.ofReal_one, one_mul] at htri ⊢
      exact htri.trans_lt (by simpa [dist_eq_norm] using hd₂ k)
    · have hc1p : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc1z)
      have hm1 : c₁ * ‖Z₁ k - (c k + t₁ • d k)‖ < c₁ * r :=
        mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hd₁ k) hc1p
      have hr_sum : c₁ * r + c₂ * r = r := by rw [← add_mul, hcc, one_mul]
      linarith

lemma s62_fin3_add_one_add_two (x : Fin 3) : x + 1 + 2 = x := by
  fin_cases x <;> decide

lemma s62_fin3_add_two_add_one (x : Fin 3) : x + 2 + 1 = x := by
  fin_cases x <;> decide

def s62_permInv3_homeomorph (π : Equiv.Perm (Fin 3)) :
    (Fin 3 → ℂ) ≃ₜ (Fin 3 → ℂ) where
  toFun := permInv3 π
  invFun := permInv3 π⁻¹
  left_inv W := by
    ext k
    simp [permInv3, s62_fin3_add_one_add_two, s62_fin3_add_two_add_one]
  right_inv W := by
    ext k
    simp [permInv3, s62_fin3_add_one_add_two, s62_fin3_add_two_add_one]
  continuous_toFun := continuous_permInv3 π
  continuous_invFun := continuous_permInv3 π⁻¹

lemma s62_isOpen_permInv3_image (π : Equiv.Perm (Fin 3)) {S : Set (Fin 3 → ℂ)}
    (hS : IsOpen S) : IsOpen (permInv3 π '' S) := by
  simpa [s62_permInv3_homeomorph] using (s62_permInv3_homeomorph π).isOpenMap _ hS

lemma s62_attach_coset {D T : Set (Fin 3 → ℂ)}
    (π : Equiv.Perm (Fin 3))
    (hD_perm : ∀ W ∈ D, permInv3 π⁻¹ W ∈ D)
    (hT_ext : IsHolomorphicExtensionDomainC D (D ∪ T)) :
    IsHolomorphicExtensionDomainC D (D ∪ permInv3 π '' T) := by
  have hD_eq : D = permInv3 π '' D := by
    ext W
    constructor
    · intro hW
      refine ⟨permInv3 π⁻¹ W, hD_perm W hW, ?_⟩
      ext k; simp [permInv3, s62_fin3_add_one_add_two, s62_fin3_add_two_add_one]
    · rintro ⟨W', hW', rfl⟩
      have h_pow : ∀ j : ℕ, ∀ Z ∈ D, permInv3 ((π⁻¹) ^ j) Z ∈ D := by
        intro j
        induction j with
        | zero =>
          intro Z hZ
          have h1z : permInv3 1 Z = Z := by
            ext k; simp [permInv3, s62_fin3_add_two_add_one]
          rwa [pow_zero, h1z]
        | succ j ih =>
          intro Z hZ
          have h_comp : permInv3 ((π⁻¹) ^ (j + 1)) Z =
              permInv3 π⁻¹ (permInv3 ((π⁻¹) ^ j) Z) := by
            ext i; simp [permInv3, pow_succ, Equiv.Perm.mul_apply, s62_fin3_add_one_add_two]
          rw [h_comp]
          exact hD_perm _ (ih Z hZ)
      have hm1 : (π⁻¹) ^ (Fintype.card (Equiv.Perm (Fin 3)) - 1) = π := by
        have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
        rw [hcard]
        have h_ord : π ^ 6 = 1 := by
          have := pow_card_eq_one (x := π)
          rwa [hcard] at this
        have h1 : (π⁻¹) ^ 5 * π⁻¹ = (π⁻¹) ^ 6 := rfl
        have h2 : (π⁻¹) ^ 6 = 1 := by rw [inv_pow, h_ord, inv_one]
        rw [h2] at h1
        exact mul_inv_eq_one.mp h1
      have hmem := h_pow (Fintype.card (Equiv.Perm (Fin 3)) - 1) W' hW'
      rwa [hm1] at hmem
  have hD_sub : D ⊆ D ∪ permInv3 π '' T := Set.subset_union_left
  have hDW_open : IsOpen (D ∪ permInv3 π '' T) := by
    rw [hD_eq, ← Set.image_union]
    exact s62_isOpen_permInv3_image π hT_ext.1
  have hDW_conn : IsConnected (D ∪ permInv3 π '' T) := by
    rw [hD_eq, ← Set.image_union]
    exact hT_ext.2.1.image (permInv3 π) (continuous_permInv3 π).continuousOn
  refine ⟨hDW_open, hDW_conn, hD_sub, fun f hf => ?_⟩
  let f_pull : (Fin 3 → ℂ) → ℂ := fun W => f (permInv3 π W)
  have hf_pull_diff : DifferentiableOn ℂ f_pull D := by
    have h_comp : DifferentiableOn ℂ (f ∘ permInv3 π) D := by
      refine hf.comp (differentiable_permInv3 π).differentiableOn ?_
      intro W hW
      have : permInv3 π W ∈ permInv3 π '' D := ⟨W, hW, rfl⟩
      rwa [← hD_eq] at this
    exact h_comp
  obtain ⟨F_pull, hF_pull_diff, hF_pull_eq⟩ := hT_ext.2.2.2 f_pull hf_pull_diff
  let F : (Fin 3 → ℂ) → ℂ := fun W => F_pull (permInv3 π⁻¹ W)
  refine ⟨F, ?_, fun W hW => ?_⟩
  · have h_comp : DifferentiableOn ℂ (F_pull ∘ permInv3 π⁻¹) (D ∪ permInv3 π '' T) := by
      refine hF_pull_diff.comp (differentiable_permInv3 π⁻¹).differentiableOn ?_
      intro W hW
      rcases hW with hWD | ⟨W', hWT, rfl⟩
      · exact Or.inl (hD_perm W hWD)
      · exact Or.inr (by
          convert hWT using 1
          ext k; simp [permInv3, s62_fin3_add_one_add_two, s62_fin3_add_two_add_one])
    exact h_comp
  · have h_perm_mem : permInv3 π⁻¹ W ∈ D := hD_perm W hW
    have heq := hF_pull_eq h_perm_mem
    have hid : permInv3 π (permInv3 π⁻¹ W) = W := by
      ext k; simp [permInv3, s62_fin3_add_one_add_two, s62_fin3_add_two_add_one]
    dsimp [F, f_pull] at heq ⊢
    rwa [hid] at heq

def b2V1 : Fin 3 → ℂ :=
  s62Vec3 ((17 - 12 * Complex.I) / 40) ((10 + 23 * Complex.I) / 40) ((14 - 12 * Complex.I) / 40)

def b2V2 : Fin 3 → ℂ :=
  s62Vec3 ((5 - 10 * Complex.I) / 40) ((-10 - 3 * Complex.I) / 40) ((3 - 5 * Complex.I) / 40)

def b2HartogsDisc (W : Fin 3 → ℂ) (u : ℂ) : Fin 3 → ℂ :=
  invExpMap3 (fun k => invLogMap3 W k + u * b2V1 k + u ^ 2 * b2V2 k)

def b2CenterLog0 : Fin 3 → ℂ := invLogMap3 witnessCutMinusGlobal3

def b2SlideLog (t : ℝ) : Fin 3 → ℂ := fun k => b2CenterLog0 k - (t : ℂ) * Complex.I

def b2SlideDir : Fin 3 → ℂ := fun _ => -Complex.I

lemma b2SlideLog_eq_smul (t : ℝ) :
    b2SlideLog t = fun k => b2CenterLog0 k + t • b2SlideDir k := by
  ext k; simp [b2SlideLog, b2SlideDir, Complex.real_smul]; ring

private def b2LogTube3 : Set (Fin 3 → ℂ) :=
  { Z | ∃ t ∈ Set.Ioo (-2 / 1000 : ℝ) (5 / 4),
    ∀ k : Fin 3, dist (Z k) (b2SlideLog t k) < 1 / 10000000 }

def b2LogBaseB0 : Set (Fin 3 → ℂ) :=
  { Z | ∃ t ∈ Set.Ioo (11 / 10 : ℝ) (6 / 5),
    ∀ k : Fin 3, dist (Z k) (b2SlideLog t k) < 1 / 10000000 }

def b2PierceTube3 : Set (Fin 3 → ℂ) := invExpMap3 '' b2LogTube3

def b2BaseB0 : Set (Fin 3 → ℂ) := invExpMap3 '' b2LogBaseB0

private def b2DomUW : Set (Fin 3 → ℂ) :=
  invExpMap3 '' { Z | ∃ t ∈ Set.Ioo (-3 / 1000 : ℝ) (13 / 10),
    ∀ k : Fin 3, dist (Z k) (b2SlideLog t k) < 1 / 5000000 }

lemma b2_witnessCutMinusGlobal3_cut : witnessCutMinusGlobal3 ∈ invariantCutDomain3 :=
  witnessCutMinusGlobal3_mem_cut_diff_union.1

lemma b2_witnessCutMinusGlobal3_apply :
    witnessCutMinusGlobal3 0 = 3 - 4 * Complex.I ∧
      witnessCutMinusGlobal3 1 = 3 - 4 * Complex.I ∧
      witnessCutMinusGlobal3 2 = (16 / 5 : ℂ) * (3 - 4 * Complex.I) := by
  simp [witnessCutMinusGlobal3]

lemma b2_centerLog0_im (k : Fin 3) :
    (b2CenterLog0 k).im = cutArg (3 - 4 * Complex.I) := by
  dsimp [b2CenterLog0, invLogMap3]
  have h1 : Complex.log (-(witnessCutMinusGlobal3 k)) =
      Complex.log (-(3 - 4 * Complex.I)) ∨
      witnessCutMinusGlobal3 k = (16 / 5 : ℂ) * (3 - 4 * Complex.I) := by
    rcases s62_fin3_cases k with rfl | rfl | rfl
    · exact Or.inl (by simp [b2_witnessCutMinusGlobal3_apply.1])
    · exact Or.inl (by simp [b2_witnessCutMinusGlobal3_apply.2.1])
    · exact Or.inr b2_witnessCutMinusGlobal3_apply.2.2
  rcases h1 with h | h
  · rw [h]; simp [cutArg, Complex.log_im]
  · rw [h]
    have hpos : (0 : ℝ) < 16 / 5 := by norm_num
    have harg : (-(((16 / 5 : ℂ) * (3 - 4 * Complex.I)))).arg =
        (-(3 - 4 * Complex.I)).arg := by
      have heq : -((16 / 5 : ℂ) * (3 - 4 * Complex.I)) =
          ((16 / 5 : ℝ) : ℂ) * (-(3 - 4 * Complex.I)) := by push_cast; ring
      rw [heq, Complex.arg_real_mul _ hpos]
    simp only [Complex.log_im, cutArg, harg]

lemma b2_centerLog0_re :
    (b2CenterLog0 0).re = Real.log 5 ∧ (b2CenterLog0 1).re = Real.log 5 ∧
      (b2CenterLog0 2).re = Real.log 16 := by
  have hn0 : ‖-(witnessCutMinusGlobal3 0)‖ = 5 := by
    rw [norm_neg, b2_witnessCutMinusGlobal3_apply.1]
    have hsq : ‖3 - 4 * Complex.I‖ ^ 2 = 25 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
    nlinarith [norm_nonneg (3 - 4 * Complex.I)]
  have hn1 : ‖-(witnessCutMinusGlobal3 1)‖ = 5 := by
    rw [norm_neg, b2_witnessCutMinusGlobal3_apply.2.1]
    have hsq : ‖3 - 4 * Complex.I‖ ^ 2 = 25 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
    nlinarith [norm_nonneg (3 - 4 * Complex.I)]
  have hn2 : ‖-(witnessCutMinusGlobal3 2)‖ = 16 := by
    rw [norm_neg, b2_witnessCutMinusGlobal3_apply.2.2, norm_mul]
    have hsq : ‖3 - 4 * Complex.I‖ = 5 := by
      have hsq' : ‖3 - 4 * Complex.I‖ ^ 2 = 25 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
      nlinarith [norm_nonneg (3 - 4 * Complex.I)]
    have h16 : ‖(16 / 5 : ℂ)‖ = 16 / 5 := by norm_num
    rw [h16, hsq]; norm_num
  simp only [b2CenterLog0, invLogMap3, Complex.log_re, hn0, hn1, hn2, true_and]

lemma b2_norm_b2V1_b2V2 (k : Fin 3) :
    ‖b2V1 k‖ ≤ 63 / 100 ∧ ‖b2V2 k‖ ≤ 281 / 1000 := by
  have h1 : ‖b2V1 k‖ ^ 2 ≤ (63 / 100 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rcases s62_fin3_cases k with rfl | rfl | rfl <;> · simp [b2V1, s62Vec3]; norm_num
  have h2 : ‖b2V2 k‖ ^ 2 ≤ (281 / 1000 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rcases s62_fin3_cases k with rfl | rfl | rfl <;> · simp [b2V2, s62Vec3]; norm_num
  exact ⟨by nlinarith [norm_nonneg (b2V1 k)], by nlinarith [norm_nonneg (b2V2 k)]⟩

lemma b2_logBase_sub_strip {a b r : ℝ} (ha : -3 / 1000 ≤ a) (hb : b ≤ 13 / 10)
    (hr : r ≤ 1 / 5000000) :
    { Z : Fin 3 → ℂ | ∃ t ∈ Set.Ioo a b, ∀ k : Fin 3, dist (Z k) (b2SlideLog t k) < r } ⊆
      TubeDomain logStripBase3 := by
  intro Z ⟨t, ht, hdist⟩ k
  have him_dist : |(Z k).im - (b2SlideLog t k).im| < r := by
    have h1 := Complex.abs_im_le_norm (Z k - b2SlideLog t k)
    rw [← Complex.dist_eq] at h1
    change |(Z k).im - (b2SlideLog t k).im| ≤ dist (Z k) (b2SlideLog t k) at h1
    linarith [hdist k]
  have hslide : (b2SlideLog t k).im = cutArg (3 - 4 * Complex.I) - t := by
    simp [b2SlideLog, b2_centerLog0_im k]
  have hc := s62_cutArg_three_sub_four_I
  have hpi := Real.pi_gt_three
  rw [hslide, abs_lt] at him_dist
  dsimp only [logStripBase3]
  rw [abs_lt]
  constructor <;> linarith [ht.1, ht.2, ha, hb, hr, hc.1, hc.2, hpi, him_dist.1, him_dist.2]

lemma b2DomUW_open_and_sub_cut :
    IsOpen b2DomUW ∧ b2DomUW ⊆ invariantCutDomain3 := by
  have heq : { Z : Fin 3 → ℂ | ∃ t ∈ Set.Ioo (-3 / 1000 : ℝ) (13 / 10),
      ∀ k : Fin 3, dist (Z k) (b2SlideLog t k) < 1 / 5000000 } =
      { Z : Fin 3 → ℂ | ∃ t ∈ Set.Ioo (-3 / 1000 : ℝ) (13 / 10),
      ∀ k : Fin 3, dist (Z k) (b2CenterLog0 k + t • b2SlideDir k) < 1 / 5000000 } := by
    ext Z; simp only [Set.mem_ofPred_eq, b2SlideLog_eq_smul]
  rw [b2DomUW, heq]
  exact s62_isOpen_invExpMap3_of_sub_strip s62_isOpen_logTubular
    (by
      have hs := b2_logBase_sub_strip (a := -3 / 1000) (b := 13 / 10) (r := 1 / 5000000)
        le_rfl le_rfl le_rfl
      simpa only [b2SlideLog_eq_smul] using hs)

lemma b2LogTube3_sub_strip : b2LogTube3 ⊆ TubeDomain logStripBase3 :=
  b2_logBase_sub_strip (by norm_num) (by norm_num) (by norm_num)

lemma b2PierceTube3_open : IsOpen b2PierceTube3 := by
  have heq : b2LogTube3 = { Z : Fin 3 → ℂ | ∃ t ∈ Set.Ioo (-2 / 1000 : ℝ) (5 / 4),
      ∀ k : Fin 3, dist (Z k) (b2CenterLog0 k + t • b2SlideDir k) < 1 / 10000000 } := by
    ext Z; simp only [b2LogTube3, Set.mem_ofPred_eq, b2SlideLog_eq_smul]
  rw [b2PierceTube3, heq]
  exact (s62_isOpen_invExpMap3_of_sub_strip s62_isOpen_logTubular
    (by
      have hs := b2LogTube3_sub_strip
      simpa only [b2LogTube3, b2SlideLog_eq_smul] using hs)).1

lemma b2PierceTube3_sub_cut : b2PierceTube3 ⊆ invariantCutDomain3 :=
  fun _ ⟨_, hZ, h⟩ => h ▸ invExpMap3_mem_invariantCutDomain3 (b2LogTube3_sub_strip hZ)

lemma b2PierceTube3_sub_domU : b2PierceTube3 ⊆ b2DomUW := by
  rintro _ ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
  exact ⟨Z, ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun k => by linarith [hdist k]⟩, rfl⟩

lemma b2PierceTube3_connected : IsConnected b2PierceTube3 := by
  have hne : b2LogTube3.Nonempty :=
    ⟨b2SlideLog (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, fun k => by rw [dist_self]; norm_num⟩
  have hconv : Convex ℝ b2LogTube3 := by
    have heq : b2LogTube3 = { Z : Fin 3 → ℂ | ∃ t ∈ Set.Ioo (-2 / 1000 : ℝ) (5 / 4),
        ∀ k : Fin 3, dist (Z k) (b2CenterLog0 k + t • b2SlideDir k) < 1 / 10000000 } := by
      ext Z; simp only [b2LogTube3, Set.mem_ofPred_eq, b2SlideLog_eq_smul]
    rw [heq]; exact s62_convex_logTubular
  exact ⟨⟨_, hne.some, hne.some_mem, rfl⟩,
    hconv.isPreconnected.image invExpMap3 continuous_invExpMap3.continuousOn⟩

lemma b2BaseB0_open : IsOpen b2BaseB0 := by
  have heq : b2LogBaseB0 = { Z : Fin 3 → ℂ | ∃ t ∈ Set.Ioo (11 / 10 : ℝ) (6 / 5),
      ∀ k : Fin 3, dist (Z k) (b2CenterLog0 k + t • b2SlideDir k) < 1 / 10000000 } := by
    ext Z; simp only [b2LogBaseB0, Set.mem_ofPred_eq, b2SlideLog_eq_smul]
  rw [b2BaseB0, heq]
  exact (s62_isOpen_invExpMap3_of_sub_strip s62_isOpen_logTubular
    (by
      have hs := b2_logBase_sub_strip (a := 11 / 10) (b := 6 / 5) (r := 1 / 10000000)
        (by norm_num) (by norm_num) (by norm_num)
      simpa only [b2SlideLog_eq_smul] using hs)).1

lemma b2BaseB0_ne : b2BaseB0.Nonempty :=
  ⟨invExpMap3 (b2SlideLog (23 / 20)), b2SlideLog (23 / 20),
    ⟨23 / 20, ⟨by norm_num, by norm_num⟩, fun _ => by rw [dist_self]; norm_num⟩, rfl⟩

theorem witnessCutMinusGlobal3_mem_b2PierceTube3_diff_stage61 :
    witnessCutMinusGlobal3 ∈ b2PierceTube3 \ stage61InvExtDomain3 := by
  refine ⟨⟨b2CenterLog0, ⟨0, ⟨by norm_num, by norm_num⟩, fun k => ?_⟩,
      invExpMap3_invLogMap3 b2_witnessCutMinusGlobal3_cut⟩, ?_⟩
  · have h0 : b2SlideLog 0 k = b2CenterLog0 k := by simp [b2SlideLog]
    rw [h0, dist_self]; norm_num
  · intro hmem
    rcases hmem with ((hgl | h0) | h1) | h2
    · exact witnessCutMinusGlobal3_mem_cut_diff_union.2 (Or.inl hgl)
    · have hn := s62_norm_stage61PierceTube3 h0
      have h17 : ‖witnessCutMinusGlobal3 2‖ < 17 := by
        rw [b2_witnessCutMinusGlobal3_apply.2.2, norm_mul]
        have hsq : ‖3 - 4 * Complex.I‖ = 5 := by
          have h2 : ‖3 - 4 * Complex.I‖ ^ 2 = 25 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
          nlinarith [norm_nonneg (3 - 4 * Complex.I)]
        have h16 : ‖(16 / 5 : ℂ)‖ = 16 / 5 := by norm_num
        rw [h16, hsq]; norm_num
      linarith [hn.2.2.2.2.1, h17]
    · rcases h1 with ⟨W', hW', hEq⟩
      have hn := s62_norm_stage61PierceTube3 hW'
      have h_eq : permInv3 (Equiv.swap 1 2) W' 0 = W' 2 := by dsimp [permInv3]; rfl
      have h5 : ‖witnessCutMinusGlobal3 0‖ = 5 := by
        rw [b2_witnessCutMinusGlobal3_apply.1]
        have h2 : ‖3 - 4 * Complex.I‖ ^ 2 = 25 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
        nlinarith [norm_nonneg (3 - 4 * Complex.I)]
      have hw : ‖W' 2‖ = 5 := by
        have := congrArg (fun f : Fin 3 → ℂ => ‖f 0‖) hEq
        change ‖permInv3 (Equiv.swap 1 2) W' 0‖ = ‖witnessCutMinusGlobal3 0‖ at this
        rw [h_eq] at this; linarith [this, h5]
      linarith [hn.2.2.2.2.1, hw]
    · rcases h2 with ⟨W', hW', hEq⟩
      have hn := s62_norm_stage61PierceTube3 hW'
      have h_eq : permInv3 (Equiv.swap 0 1) W' 1 = W' 2 := by dsimp [permInv3]; rfl
      have h5 : ‖witnessCutMinusGlobal3 1‖ = 5 := by
        rw [b2_witnessCutMinusGlobal3_apply.2.1]
        have h2 : ‖3 - 4 * Complex.I‖ ^ 2 = 25 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
        nlinarith [norm_nonneg (3 - 4 * Complex.I)]
      have hw : ‖W' 2‖ = 5 := by
        have := congrArg (fun f : Fin 3 → ℂ => ‖f 1‖) hEq
        change ‖permInv3 (Equiv.swap 0 1) W' 1‖ = ‖witnessCutMinusGlobal3 1‖ at this
        rw [h_eq] at this; linarith [this, h5]
      linarith [hn.2.2.2.2.1, hw]

private lemma b2HartogsDisc_u_ball_cut {W : Fin 3 → ℂ} (hW : W ∈ b2DomUW)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (1005 / 1000)) :
    (fun k => invLogMap3 W k + u * b2V1 k + u ^ 2 * b2V2 k) ∈ TubeDomain logStripBase3 := by
  rcases hW with ⟨Z, ⟨t, ht, hdist⟩, rfl⟩
  have hZ_strip := b2_logBase_sub_strip le_rfl le_rfl le_rfl ⟨t, ht, hdist⟩
  rw [invLogMap3_invExpMap3 hZ_strip]
  rw [Metric.mem_ball, dist_zero_right] at hu
  intro k
  have hd : |(Z k).im - (b2SlideLog t k).im| < 1 / 5000000 := by
    have h1 := Complex.abs_im_le_norm (Z k - b2SlideLog t k)
    rw [← Complex.dist_eq] at h1
    change |(Z k).im - (b2SlideLog t k).im| ≤ dist (Z k) (b2SlideLog t k) at h1
    linarith [hdist k]
  have him_slide : (b2SlideLog t k).im = cutArg (3 - 4 * Complex.I) - t := by
    simp [b2SlideLog, b2_centerLog0_im k]
  have hv := b2_norm_b2V1_b2V2 k
  have hv_bnd : |(u * b2V1 k + u ^ 2 * b2V2 k).im| <
      (1005 / 1000) * (63 / 100) + (1005 / 1000) ^ 2 * (281 / 1000) := by
    have h1 : |(u * b2V1 k + u ^ 2 * b2V2 k).im| ≤ ‖u * b2V1 k + u ^ 2 * b2V2 k‖ :=
      Complex.abs_im_le_norm _
    have h2 : ‖u * b2V1 k + u ^ 2 * b2V2 k‖ ≤ ‖u‖ * ‖b2V1 k‖ + ‖u‖ ^ 2 * ‖b2V2 k‖ := by
      calc ‖u * b2V1 k + u ^ 2 * b2V2 k‖
          ≤ ‖u * b2V1 k‖ + ‖u ^ 2 * b2V2 k‖ := norm_add_le _ _
        _ = ‖u‖ * ‖b2V1 k‖ + ‖u‖ ^ 2 * ‖b2V2 k‖ := by rw [norm_mul, norm_mul, norm_pow]
    have h_mul1 : ‖u‖ * ‖b2V1 k‖ < (1005 / 1000) * (63 / 100) := by
      have hn1 : ‖b2V1 k‖ ≤ 63 / 100 := hv.1
      nlinarith [norm_nonneg u, norm_nonneg (b2V1 k), hu, hn1]
    have h_mul2 : ‖u‖ ^ 2 * ‖b2V2 k‖ < (1005 / 1000) ^ 2 * (281 / 1000) := by
      have hn2 : ‖b2V2 k‖ ≤ 281 / 1000 := hv.2
      nlinarith [norm_nonneg u, norm_nonneg (b2V2 k), hu, hn2]
    linarith [h1, h2, h_mul1, h_mul2]
  have hsum : Z k + u * b2V1 k + u ^ 2 * b2V2 k =
      Z k + (u * b2V1 k + u ^ 2 * b2V2 k) := by ring
  dsimp only [TubeDomain, logStripBase3]
  change |(Z k + u * b2V1 k + u ^ 2 * b2V2 k).im| < Real.pi
  rw [hsum, Complex.add_im, abs_lt]
  rw [him_slide, abs_lt] at hd
  rw [abs_lt] at hv_bnd
  have hc := s62_cutArg_three_sub_four_I
  have hpi := s62_pi_gt_frac
  constructor <;> linarith [ht.1, ht.2, hd.1, hd.2, hv_bnd.1, hv_bnd.2, hc.1, hc.2, hpi]

lemma b2HartogsDisc_mem_cut {W : Fin 3 → ℂ} (hW : W ∈ b2DomUW)
    {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) (1005 / 1000)) :
    b2HartogsDisc W u ∈ invariantCutDomain3 :=
  invExpMap3_mem_invariantCutDomain3 (b2HartogsDisc_u_ball_cut hW hu)

lemma b2HartogsDisc_contDiffOn :
    ContDiffOn ℂ 1 (Function.uncurry b2HartogsDisc)
      (b2DomUW ×ˢ Metric.ball (0 : ℂ) (1005 / 1000)) := by
  let g : (Fin 3 → ℂ) × ℂ → Fin 3 → ℂ :=
    fun p k => p.1 k * Complex.exp (p.2 * b2V1 k + p.2 ^ 2 * b2V2 k)
  have hg_cd : ContDiff ℂ 1 g := by
    refine contDiff_pi.mpr fun k => ?_
    have h1 : ContDiff ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => p.1 k) :=
      (contDiff_apply ℂ (fun _ => ℂ) k).comp contDiff_fst
    have h2 : ContDiff ℂ 1
        (fun p : (Fin 3 → ℂ) × ℂ => Complex.exp (p.2 * b2V1 k + p.2 ^ 2 * b2V2 k)) :=
      Complex.contDiff_exp.comp
        ((contDiff_snd.mul contDiff_const).add ((contDiff_snd.pow 2).mul contDiff_const))
    exact h1.mul h2
  refine hg_cd.contDiffOn.congr fun p hp => ?_
  ext k
  have hcut := b2DomUW_open_and_sub_cut.2 hp.1 k
  have hne : -p.1 k ≠ 0 := fun h0 => by
    have hp0 : p.1 k = 0 := neg_eq_zero.mp h0
    exact hcut (hp0 ▸ ⟨Complex.zero_im, le_rfl⟩)
  dsimp [Function.uncurry, b2HartogsDisc, invExpMap3, invLogMap3, g]
  refine (calc p.1 k * Complex.exp (p.2 * b2V1 k + p.2 ^ 2 * b2V2 k)
      = -((-p.1 k) * Complex.exp (p.2 * b2V1 k + p.2 ^ 2 * b2V2 k)) := by ring
    _ = -(Complex.exp (Complex.log (-p.1 k)) *
          Complex.exp (p.2 * b2V1 k + p.2 ^ 2 * b2V2 k)) := by
        rw [Complex.exp_log hne]
    _ = -Complex.exp (Complex.log (-p.1 k) + (p.2 * b2V1 k + p.2 ^ 2 * b2V2 k)) := by
        rw [← Complex.exp_add]
    _ = -Complex.exp (Complex.log (-p.1 k) + p.2 * b2V1 k + p.2 ^ 2 * b2V2 k) := by
        rw [add_assoc]).symm

lemma b2HartogsDisc_zero {W : Fin 3 → ℂ} (hW : W ∈ b2DomUW) :
    b2HartogsDisc W 0 = W := by
  dsimp [b2HartogsDisc]
  have hsub := b2DomUW_open_and_sub_cut.2 hW
  simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact invExpMap3_invLogMap3 hsub

lemma b2_large_t_mem_bochner {Z : Fin 3 → ℂ} {t : ℝ}
    (ht : t ∈ Set.Ico (13 / 20 : ℝ) (5 / 4))
    (hdist : ∀ k : Fin 3, dist (Z k) (b2SlideLog t k) < 1 / 10000000)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    invExpMap3 (fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k) ∈ bochnerInvDomain3 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  let Z' : Fin 3 → ℂ := fun k => Z k + u * b2V1 k + u ^ 2 * b2V2 k
  have hZ'_strip : Z' ∈ TubeDomain logStripBase3 := by
    have hZ_strip := b2LogTube3_sub_strip ⟨t, ⟨by linarith [ht.1], ht.2⟩, hdist⟩
    have hW_dom := b2PierceTube3_sub_domU ⟨Z, ⟨t, ⟨by linarith [ht.1], ht.2⟩, hdist⟩, rfl⟩
    have hbu := b2HartogsDisc_u_ball_cut hW_dom
      (by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hu (by norm_num))
    rw [invLogMap3_invExpMap3 hZ_strip] at hbu
    exact hbu
  have hd : ∀ k : Fin 3, |(Z k).im - (b2SlideLog t k).im| < 1 / 10000000 := by
    intro k
    have h1 := Complex.abs_im_le_norm (Z k - b2SlideLog t k)
    rw [← Complex.dist_eq] at h1
    change |(Z k).im - (b2SlideLog t k).im| ≤ dist (Z k) (b2SlideLog t k) at h1
    linarith [hdist k]
  have hslide : ∀ k, (b2SlideLog t k).im = cutArg (3 - 4 * Complex.I) - t := fun k => by
    simp [b2SlideLog, b2_centerLog0_im k]
  have hv_bnd : ∀ k : Fin 3, |(u * b2V1 k + u ^ 2 * b2V2 k).im| ≤ 911 / 1000 := by
    intro k
    have hv := b2_norm_b2V1_b2V2 k
    have h1 : |(u * b2V1 k + u ^ 2 * b2V2 k).im| ≤ ‖u * b2V1 k + u ^ 2 * b2V2 k‖ :=
      Complex.abs_im_le_norm _
    have h2 : ‖u * b2V1 k + u ^ 2 * b2V2 k‖ ≤ ‖u‖ * ‖b2V1 k‖ + ‖u‖ ^ 2 * ‖b2V2 k‖ := by
      calc ‖u * b2V1 k + u ^ 2 * b2V2 k‖
          ≤ ‖u * b2V1 k‖ + ‖u ^ 2 * b2V2 k‖ := norm_add_le _ _
        _ = ‖u‖ * ‖b2V1 k‖ + ‖u‖ ^ 2 * ‖b2V2 k‖ := by rw [norm_mul, norm_mul, norm_pow]
    have hm1 : ‖u‖ * ‖b2V1 k‖ ≤ 1 * (63 / 100) :=
      mul_le_mul hu hv.1 (norm_nonneg _) zero_le_one
    have hm2 : ‖u‖ ^ 2 * ‖b2V2 k‖ ≤ 1 ^ 2 * (281 / 1000) := by
      have hu2 : ‖u‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
      exact mul_le_mul hu2 hv.2 (norm_nonneg _) (by norm_num)
    linarith [h1, h2, hm1, hm2]
  have hsum_v1 : ‖b2V1 0 + b2V1 1 + b2V1 2‖ ≤ 103 / 100 := by
    have hsq : ‖b2V1 0 + b2V1 1 + b2V1 2‖ ^ 2 ≤ (103 / 100 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [b2V1, s62Vec3]; norm_num
    nlinarith [norm_nonneg (b2V1 0 + b2V1 1 + b2V1 2)]
  have hsum_v2 : ‖b2V2 0 + b2V2 1 + b2V2 2‖ ≤ 46 / 100 := by
    have hsq : ‖b2V2 0 + b2V2 1 + b2V2 2‖ ^ 2 ≤ (46 / 100 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [b2V2, s62Vec3]; norm_num
    nlinarith [norm_nonneg (b2V2 0 + b2V2 1 + b2V2 2)]
  have hsum_uv : |((u * b2V1 0 + u ^ 2 * b2V2 0) + (u * b2V1 1 + u ^ 2 * b2V2 1) +
      (u * b2V1 2 + u ^ 2 * b2V2 2)).im| ≤ 149 / 100 := by
    have hid : (u * b2V1 0 + u ^ 2 * b2V2 0) + (u * b2V1 1 + u ^ 2 * b2V2 1) +
        (u * b2V1 2 + u ^ 2 * b2V2 2) =
        u * (b2V1 0 + b2V1 1 + b2V1 2) + u ^ 2 * (b2V2 0 + b2V2 1 + b2V2 2) := by ring
    rw [hid]
    have h1 := Complex.abs_im_le_norm
      (u * (b2V1 0 + b2V1 1 + b2V1 2) + u ^ 2 * (b2V2 0 + b2V2 1 + b2V2 2))
    have h2 := norm_add_le (u * (b2V1 0 + b2V1 1 + b2V1 2)) (u ^ 2 * (b2V2 0 + b2V2 1 + b2V2 2))
    rw [norm_mul, norm_mul, norm_pow] at h2
    have hm1 : ‖u‖ * ‖b2V1 0 + b2V1 1 + b2V1 2‖ ≤ 1 * (103 / 100) :=
      mul_le_mul hu hsum_v1 (norm_nonneg _) zero_le_one
    have hm2 : ‖u‖ ^ 2 * ‖b2V2 0 + b2V2 1 + b2V2 2‖ ≤ 1 ^ 2 * (46 / 100) := by
      have hu2 : ‖u‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hu 2
      exact mul_le_mul hu2 hsum_v2 (norm_nonneg _) (by norm_num)
    linarith [h1, h2, hm1, hm2]
  have hdiff_ij : ∀ i j : Fin 3, |(Z' i).im - (Z' j).im| < Real.pi := by
    intro i j
    have hdi := abs_lt.mp (hd i); have hdj := abs_lt.mp (hd j)
    have hvi := abs_le.mp (hv_bnd i); have hvj := abs_le.mp (hv_bnd j)
    have hsi := hslide i; have hsj := hslide j
    have hpi := Real.pi_gt_three
    have hsub : (Z' i).im - (Z' j).im =
        ((Z i).im - (b2SlideLog t i).im) - ((Z j).im - (b2SlideLog t j).im) +
        (u * b2V1 i + u ^ 2 * b2V2 i).im - (u * b2V1 j + u ^ 2 * b2V2 j).im := by
      have hk : ∀ k : Fin 3, (Z' k).im = (Z k).im + (u * b2V1 k + u ^ 2 * b2V2 k).im := fun k => by
        change ((Z k + u * b2V1 k + u ^ 2 * b2V2 k).im) =
          (Z k).im + (u * b2V1 k + u ^ 2 * b2V2 k).im
        rw [Complex.add_im, Complex.add_im, Complex.add_im, add_assoc]
      rw [hk i, hk j]; linarith [hsi, hsj]
    rw [hsub, abs_lt]
    constructor <;> linarith [hdi.1, hdi.2, hdj.1, hdj.2, hvi.1, hvi.2, hvj.1, hvj.2, hpi]
  have hc := s62_cutArg_three_sub_four_I
  have hpi := s62_pi_gt_frac
  have hsum_im : |cutArg (invExpMap3 Z' 0) + cutArg (invExpMap3 Z' 1) +
      cutArg (invExpMap3 Z' 2)| < 2 * Real.pi := by
    rw [cutArg_invExpMap3 hZ'_strip 0, cutArg_invExpMap3 hZ'_strip 1, cutArg_invExpMap3 hZ'_strip 2]
    have hd0 := abs_lt.mp (hd 0); have hd1 := abs_lt.mp (hd 1); have hd2 := abs_lt.mp (hd 2)
    have hsv := abs_le.mp hsum_uv
    have h_eq : (Z' 0).im + (Z' 1).im + (Z' 2).im =
        ((Z 0).im - (b2SlideLog t 0).im) + ((Z 1).im - (b2SlideLog t 1).im) +
          ((Z 2).im - (b2SlideLog t 2).im) + 3 * (cutArg (3 - 4 * Complex.I) - t) +
          ((u * b2V1 0 + u ^ 2 * b2V2 0) + (u * b2V1 1 + u ^ 2 * b2V2 1) +
            (u * b2V1 2 + u ^ 2 * b2V2 2)).im := by
      have hk : ∀ k : Fin 3, (Z' k).im = (Z k).im + (u * b2V1 k).im + (u ^ 2 * b2V2 k).im :=
        fun k => by
          change ((Z k + u * b2V1 k + u ^ 2 * b2V2 k).im) = _
          simp only [Complex.add_im]
      rw [hk 0, hk 1, hk 2, hslide 0, hslide 1, hslide 2]
      simp only [Complex.add_im]
      ring
    rw [h_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, hc.1, hc.2, hpi, hd0.1, hd0.2, hd1.1, hd1.2,
      hd2.1, hd2.2, hsv.1, hsv.2]
  refine ⟨invExpMap3_mem_invariantCutDomain3 hZ'_strip, ?_, ?_, hsum_im⟩
  · intro k
    change |cutArg (invExpMap3 Z' k)| < Real.pi
    rw [cutArg_invExpMap3 hZ'_strip k]; exact hZ'_strip k
  · intro i j
    change |cutArg (invExpMap3 Z' i) - cutArg (invExpMap3 Z' j)| < Real.pi
    rw [cutArg_invExpMap3 hZ'_strip i, cutArg_invExpMap3 hZ'_strip j]; exact hdiff_ij i j


end

end QFT
