import QFT.Envelope.FourPoint.Base
import QFT.Envelope.ThreePoint.KW58Outer
import QFT.Envelope.Core.RiemannUnivalence

open scoped Topology BigOperators
open Filter Geometry

namespace QFT

noncomputable section

def thetaStar4 : ℝ :=
  999 / 1000 * Real.pi

def s4 : ℝ :=
  Real.exp (-Real.log 4 / 3)

def w0Star4 : ℂ :=
  -((s4 : ℂ) * Complex.exp ((thetaStar4 : ℂ) * Complex.I))

def w1Star4 : ℂ :=
  (4 : ℂ) * w0Star4

def WStar4_genuine : Fin 6 → ℂ :=
  ![w0Star4, w0Star4, w0Star4, w1Star4, w1Star4, w0Star4]

def cStar4 : ℝ :=
  6 * thetaStar4 ^ 2 - (4 / 3 : ℝ) * Real.log 4 ^ 2

def barrierP4 (W : Fin 6 → ℂ) : ℂ :=
  (∑ k : Fin 6, (Complex.log (-W k)) ^ 2) + ((cStar4 : ℝ) : ℂ)

private lemma thetaStar4_pos : 0 < thetaStar4 := by
  dsimp [thetaStar4]
  linarith [Real.pi_pos]

private lemma thetaStar4_lt_pi : thetaStar4 < Real.pi := by
  dsimp [thetaStar4]
  linarith [Real.pi_pos]

private lemma s4_pos : 0 < s4 :=
  Real.exp_pos _

private lemma w0Star4_im_neg : w0Star4.im < 0 := by
  dsimp [w0Star4]
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add]
  nlinarith [s4_pos, Real.sin_pos_of_pos_of_lt_pi thetaStar4_pos thetaStar4_lt_pi]

private lemma w1Star4_im_neg : w1Star4.im < 0 := by
  dsimp [w1Star4]
  simpa using mul_pos (by norm_num : (0 : ℝ) < 4) (neg_pos.mpr w0Star4_im_neg)

theorem WStar4_genuine_mem_invariantCutDomain4 :
    WStar4_genuine ∈ invariantCutDomain4 := by
  intro k
  fin_cases k
  · exact fun h => w0Star4_im_neg.ne h.1
  · exact fun h => w0Star4_im_neg.ne h.1
  · exact fun h => w0Star4_im_neg.ne h.1
  · exact fun h => w1Star4_im_neg.ne h.1
  · exact fun h => w1Star4_im_neg.ne h.1
  · exact fun h => w0Star4_im_neg.ne h.1

theorem differentiableOn_barrierP4 :
    DifferentiableOn ℂ barrierP4 invariantCutDomain4 := by
  intro W hW
  have hsum :
      DifferentiableAt ℂ (fun W' : Fin 6 → ℂ => ∑ k : Fin 6, (Complex.log (-W' k)) ^ 2) W := by
    refine DifferentiableAt.fun_sum fun k _ => ?_
    have hcoord : DifferentiableAt ℂ (fun W' : Fin 6 → ℂ => -W' k) W :=
      (differentiableAt_apply k W).neg
    have hslit : -W k ∈ Complex.slitPlane :=
      notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k)
    exact (hcoord.clog hslit).pow 2
  exact (hsum.add (differentiableAt_const _)).differentiableWithinAt

theorem barrierP4_WStar4_genuine_eq_zero :
    barrierP4 WStar4_genuine = 0 := by
  have log_ofReal_mul_exp_I (r : ℝ) (hr : 0 < r) :
      Complex.log ((r : ℂ) * Complex.exp ((thetaStar4 : ℂ) * Complex.I)) =
        (Real.log r : ℂ) + (thetaStar4 : ℂ) * Complex.I := by
    have hEq : (r : ℂ) * Complex.exp ((thetaStar4 : ℂ) * Complex.I) =
        Complex.exp ((Real.log r : ℂ) + (thetaStar4 : ℂ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    rw [hEq]
    apply Complex.log_exp
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      linarith [thetaStar4_pos, Real.pi_pos]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
      linarith [thetaStar4_lt_pi]
  have hlog0 : Complex.log (-w0Star4) =
      ((-Real.log 4 / 3 : ℝ) : ℂ) + (thetaStar4 : ℂ) * Complex.I := by
    have hneg : -w0Star4 = ((s4 : ℂ) * Complex.exp ((thetaStar4 : ℂ) * Complex.I)) := by
      dsimp [w0Star4]
      ring
    rw [hneg, log_ofReal_mul_exp_I s4 s4_pos]
    dsimp [s4]
    rw [Real.log_exp]
  have hlog1 : Complex.log (-w1Star4) =
      ((2 * Real.log 4 / 3 : ℝ) : ℂ) + (thetaStar4 : ℂ) * Complex.I := by
    have h4s4_pos : 0 < 4 * s4 := mul_pos (by norm_num) s4_pos
    have hneg :
        -w1Star4 = (((4 * s4 : ℝ) : ℂ) * Complex.exp ((thetaStar4 : ℂ) * Complex.I)) := by
      dsimp [w1Star4, w0Star4]
      push_cast
      ring
    rw [hneg, log_ofReal_mul_exp_I (4 * s4) h4s4_pos]
    rw [Real.log_mul (by norm_num) s4_pos.ne']
    dsimp [s4]
    rw [Real.log_exp]
    push_cast
    ring
  dsimp [barrierP4, WStar4_genuine, cStar4]
  rw [Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hlog0, hlog1]
  have hisq : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast
  calc
    ((-↑(Real.log 4) / 3 + ↑thetaStar4 * Complex.I) ^ 2 +
            (-↑(Real.log 4) / 3 + ↑thetaStar4 * Complex.I) ^ 2 +
          (-↑(Real.log 4) / 3 + ↑thetaStar4 * Complex.I) ^ 2 +
        (2 * ↑(Real.log 4) / 3 + ↑thetaStar4 * Complex.I) ^ 2 +
      (2 * ↑(Real.log 4) / 3 + ↑thetaStar4 * Complex.I) ^ 2 +
      (-↑(Real.log 4) / 3 + ↑thetaStar4 * Complex.I) ^ 2 +
      (6 * ↑thetaStar4 ^ 2 - 4 / 3 * ↑(Real.log 4) ^ 2))
      = 6 * (thetaStar4 : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by ring
    _ = 0 := by rw [hisq]; ring

private lemma permPairIdx4_bijective (π : Equiv.Perm (Fin 4)) :
    Function.Bijective (permPairIdx4 π) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨permPairIdx4 π⁻¹, ?_, ?_⟩
  · intro k
    fin_cases k
    · change permPairIdx4 π⁻¹ (pairIdx4 (π 0) (π 1)) = 0
      rw [pairIdx4_permPairIdx4 π⁻¹ (π.injective.ne (by decide))]
      change pairIdx4 (π.symm (π 0)) (π.symm (π 1)) = 0
      rw [π.symm_apply_apply, π.symm_apply_apply]
      rfl
    · change permPairIdx4 π⁻¹ (pairIdx4 (π 1) (π 2)) = 1
      rw [pairIdx4_permPairIdx4 π⁻¹ (π.injective.ne (by decide))]
      change pairIdx4 (π.symm (π 1)) (π.symm (π 2)) = 1
      rw [π.symm_apply_apply, π.symm_apply_apply]
      rfl
    · change permPairIdx4 π⁻¹ (pairIdx4 (π 2) (π 3)) = 2
      rw [pairIdx4_permPairIdx4 π⁻¹ (π.injective.ne (by decide))]
      change pairIdx4 (π.symm (π 2)) (π.symm (π 3)) = 2
      rw [π.symm_apply_apply, π.symm_apply_apply]
      rfl
    · change permPairIdx4 π⁻¹ (pairIdx4 (π 0) (π 2)) = 3
      rw [pairIdx4_permPairIdx4 π⁻¹ (π.injective.ne (by decide))]
      change pairIdx4 (π.symm (π 0)) (π.symm (π 2)) = 3
      rw [π.symm_apply_apply, π.symm_apply_apply]
      rfl
    · change permPairIdx4 π⁻¹ (pairIdx4 (π 1) (π 3)) = 4
      rw [pairIdx4_permPairIdx4 π⁻¹ (π.injective.ne (by decide))]
      change pairIdx4 (π.symm (π 1)) (π.symm (π 3)) = 4
      rw [π.symm_apply_apply, π.symm_apply_apply]
      rfl
    · change permPairIdx4 π⁻¹ (pairIdx4 (π 0) (π 3)) = 5
      rw [pairIdx4_permPairIdx4 π⁻¹ (π.injective.ne (by decide))]
      change pairIdx4 (π.symm (π 0)) (π.symm (π 3)) = 5
      rw [π.symm_apply_apply, π.symm_apply_apply]
      rfl
  · intro k
    fin_cases k
    · change permPairIdx4 π (pairIdx4 (π⁻¹ 0) (π⁻¹ 1)) = 0
      rw [pairIdx4_permPairIdx4 π (π⁻¹.injective.ne (by decide))]
      change pairIdx4 (π (π.symm 0)) (π (π.symm 1)) = 0
      rw [π.apply_symm_apply, π.apply_symm_apply]
      rfl
    · change permPairIdx4 π (pairIdx4 (π⁻¹ 1) (π⁻¹ 2)) = 1
      rw [pairIdx4_permPairIdx4 π (π⁻¹.injective.ne (by decide))]
      change pairIdx4 (π (π.symm 1)) (π (π.symm 2)) = 1
      rw [π.apply_symm_apply, π.apply_symm_apply]
      rfl
    · change permPairIdx4 π (pairIdx4 (π⁻¹ 2) (π⁻¹ 3)) = 2
      rw [pairIdx4_permPairIdx4 π (π⁻¹.injective.ne (by decide))]
      change pairIdx4 (π (π.symm 2)) (π (π.symm 3)) = 2
      rw [π.apply_symm_apply, π.apply_symm_apply]
      rfl
    · change permPairIdx4 π (pairIdx4 (π⁻¹ 0) (π⁻¹ 2)) = 3
      rw [pairIdx4_permPairIdx4 π (π⁻¹.injective.ne (by decide))]
      change pairIdx4 (π (π.symm 0)) (π (π.symm 2)) = 3
      rw [π.apply_symm_apply, π.apply_symm_apply]
      rfl
    · change permPairIdx4 π (pairIdx4 (π⁻¹ 1) (π⁻¹ 3)) = 4
      rw [pairIdx4_permPairIdx4 π (π⁻¹.injective.ne (by decide))]
      change pairIdx4 (π (π.symm 1)) (π (π.symm 3)) = 4
      rw [π.apply_symm_apply, π.apply_symm_apply]
      rfl
    · change permPairIdx4 π (pairIdx4 (π⁻¹ 0) (π⁻¹ 3)) = 5
      rw [pairIdx4_permPairIdx4 π (π⁻¹.injective.ne (by decide))]
      change pairIdx4 (π (π.symm 0)) (π (π.symm 3)) = 5
      rw [π.apply_symm_apply, π.apply_symm_apply]
      rfl

theorem barrierP4_permInv4 (π : Equiv.Perm (Fin 4)) (W : Fin 6 → ℂ) :
    barrierP4 (permInv4 π W) = barrierP4 W := by
  dsimp [barrierP4, permInv4]
  congr 1
  exact Equiv.sum_comp (Equiv.ofBijective (permPairIdx4 π) (permPairIdx4_bijective π))
    (fun k => (Complex.log (-W k)) ^ 2)

theorem barrierP4_conjInv4 {W : Fin 6 → ℂ} (hW : W ∈ invariantCutDomain4) :
    barrierP4 (conjInv4 W) = starRingEnd ℂ (barrierP4 W) := by
  have hterm : ∀ k : Fin 6,
      (Complex.log (-conjInv4 W k)) ^ 2 =
        starRingEnd ℂ ((Complex.log (-W k)) ^ 2) := fun k => by
    have hneg : -conjInv4 W k = starRingEnd ℂ (-W k) := by
      simp [conjInv4, conjVecC]
    have hslit : -W k ∈ Complex.slitPlane :=
      notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp (hW k)
    rw [hneg, Complex.log_conj (-W k) (Complex.slitPlane_arg_ne_pi hslit), map_pow]
  dsimp [barrierP4]
  simp only [hterm, map_add, map_sum, Complex.conj_ofReal]

theorem barrierP4_re_eq (W : Fin 6 → ℂ) :
    (barrierP4 W).re = cStar4 -
      (∑ k : Fin 6, cutArg (W k) ^ 2 - ∑ k : Fin 6, Real.log ‖W k‖ ^ 2) := by
  have hterm : ∀ k : Fin 6,
      ((Complex.log (-W k)) ^ 2).re = Real.log ‖W k‖ ^ 2 - cutArg (W k) ^ 2 := fun k => by
    have hre : (Complex.log (-W k)).re = Real.log ‖W k‖ := by
      rw [Complex.log_re, norm_neg]
    have him : (Complex.log (-W k)).im = cutArg (W k) := by
      rw [Complex.log_im]
      rfl
    rw [sq, Complex.mul_re, ← sq, ← sq, hre, him]
  simp only [barrierP4, Complex.add_re, Complex.ofReal_re, Complex.re_sum, hterm,
    Finset.sum_sub_distrib]
  ring

private lemma flc_add {a b : Fin 4 → ℝ}
    (ha : a ∈ forward_light_cone) (hb : b ∈ forward_light_cone) :
    a + b ∈ forward_light_cone := by
  have hmid := forward_light_cone_convex ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 : a + b = (2 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
    ext μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h2]
  refine ⟨?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_pos (by norm_num : (0 : ℝ) < 2) hmid.1
  · have hm : minkowskiInner ((2 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b))
        ((2 : ℝ) • ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)) =
        4 * minkowskiInner ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b)
          ((1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b) := by
      repeat rw [minkowskiInner_explicit]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [hm]
    exact mul_pos (by norm_num) hmid.2

private lemma forward_tube_four_diff_im_mem_cone {w : Fin 4 → Fin 4 → ℂ}
    (hw : w ∈ forward_tube_n 4) {i j : Fin 4} (hij : i < j) :
    (fun μ => -((w i - w j) μ).im) ∈ forward_light_cone := by
  have h01 : (fun μ => -((w 0 - w 1) μ).im) ∈ forward_light_cone := hw 0 (by decide)
  have h12 : (fun μ => -((w 1 - w 2) μ).im) ∈ forward_light_cone := hw 1 (by decide)
  have h23 : (fun μ => -((w 2 - w 3) μ).im) ∈ forward_light_cone := hw 2 (by decide)
  have h02 : (fun μ => -((w 0 - w 2) μ).im) ∈ forward_light_cone := by
    convert flc_add h01 h12 using 1
    ext μ
    simp only [Pi.add_apply, Pi.sub_apply, Complex.sub_im]
    ring
  have h13 : (fun μ => -((w 1 - w 3) μ).im) ∈ forward_light_cone := by
    convert flc_add h12 h23 using 1
    ext μ
    simp only [Pi.add_apply, Pi.sub_apply, Complex.sub_im]
    ring
  have h03 : (fun μ => -((w 0 - w 3) μ).im) ∈ forward_light_cone := by
    convert flc_add h02 h23 using 1
    ext μ
    simp only [Pi.add_apply, Pi.sub_apply, Complex.sub_im]
    ring
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · exact h01
  · exact h02
  · exact h03
  · exact h12
  · exact h13
  · exact h23

private lemma complexMinkowskiSq_re_eq (u : Fin 4 → ℂ) :
    (complexMinkowskiSq u).re =
      minkowskiInner (fun μ => (u μ).re) (fun μ => (u μ).re) -
        minkowskiInner (fun μ => -(u μ).im) (fun μ => -(u μ).im) := by
  rw [complexMinkowskiSq_explicit, minkowskiInner_explicit, minkowskiInner_explicit]
  simp only [Complex.sub_re, sq, Complex.mul_re]
  ring

private lemma complexMinkowskiSq_im_eq (u : Fin 4 → ℂ) :
    (complexMinkowskiSq u).im =
      -2 * minkowskiInner (fun μ => (u μ).re) (fun μ => -(u μ).im) := by
  rw [complexMinkowskiSq_explicit, minkowskiInner_explicit]
  simp only [Complex.sub_im, sq, Complex.mul_im]
  ring

private lemma lorentz_cauchy_schwarz (x : Fin 4 → ℝ) {y : Fin 4 → ℝ}
    (hy : y ∈ forward_light_cone) :
    minkowskiInner x x * minkowskiInner y y ≤ minkowskiInner x y ^ 2 := by
  let a : ℝ := minkowskiInner y y
  let b : ℝ := minkowskiInner x y
  let v : Fin 4 → ℝ := a • x - b • y
  have hvy : v 0 * y 0 = v 1 * y 1 + v 2 * y 2 + v 3 * y 3 := by
    have h0 : minkowskiInner v y = 0 := by
      dsimp [v, a, b]
      repeat rw [minkowskiInner_explicit]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [minkowskiInner_explicit] at h0
    linarith
  have hcs := cauchy_schwarz_3 (v 1) (v 2) (v 3) (y 1) (y 2) (y 3)
  have hy2 : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < y 0 ^ 2 := by
    have hyy := hy.2
    rw [minkowskiInner_explicit] at hyy
    linarith
  have hvy_sq : v 0 ^ 2 * y 0 ^ 2 ≤ (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * y 0 ^ 2 := by
    have h1 : (v 0 * y 0) ^ 2 = (v 1 * y 1 + v 2 * y 2 + v 3 * y 3) ^ 2 := by rw [hvy]
    have h2 : (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ≤
        (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * y 0 ^ 2 :=
      mul_le_mul_of_nonneg_left hy2.le (by positivity)
    nlinarith [h1, hcs, h2]
  have hy0_sq : 0 < y 0 ^ 2 := sq_pos_of_pos hy.1
  have hv_le : v 0 ^ 2 ≤ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 :=
    le_of_mul_le_mul_right hvy_sq hy0_sq
  have hvv_le : minkowskiInner v v ≤ 0 := by
    rw [minkowskiInner_explicit]
    linarith
  have hvv_eq : minkowskiInner v v = a * (a * minkowskiInner x x - b ^ 2) := by
    dsimp [v, a, b]
    repeat rw [minkowskiInner_explicit]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hvv_eq] at hvv_le
  have ha_pos : 0 < a := hy.2
  have hdiff : a * minkowskiInner x x - b ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hvv_le ha_pos
  dsimp [a, b] at hdiff
  linarith

private lemma wedge_re_gt_and_im_lt {z : ℂ} (hw : 5 * Real.pi / 6 < |cutArg z|) :
    Real.sqrt 3 / 2 * ‖z‖ < z.re ∧ 0 < z.re ∧
      |z.im| < z.re / Real.sqrt 3 ∧ ‖z‖ < 2 / Real.sqrt 3 * z.re := by
  have hz_ne : z ≠ 0 := by
    intro h0
    have hca : cutArg z = 0 := by
      simp [cutArg, h0]
    rw [hca, abs_zero] at hw
    linarith [Real.pi_pos]
  have hnz_ne : -z ≠ 0 := neg_ne_zero.mpr hz_ne
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hθ_le : |cutArg z| ≤ Real.pi :=
    abs_le.mpr ⟨(Complex.neg_pi_lt_arg (-z)).le, Complex.arg_le_pi (-z)⟩
  have hmem1 : (5 * Real.pi / 6) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmem2 : |cutArg z| ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨abs_nonneg _, hθ_le⟩
  have hcos_lt : Real.cos (cutArg z) < -(Real.sqrt 3 / 2) := by
    have hanti := Real.strictAntiOn_cos hmem1 hmem2 hw
    rw [Real.cos_abs] at hanti
    have hcos56 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
      have h56 : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
      rw [h56, Real.cos_pi_sub, Real.cos_pi_div_six]
    rwa [hcos56] at hanti
  have hcos_eq : Real.cos (cutArg z) = (-z.re) / ‖z‖ := by
    change Real.cos (-z).arg = (-z.re) / ‖z‖
    rw [Complex.cos_arg hnz_ne, Complex.neg_re, norm_neg]
  rw [hcos_eq] at hcos_lt
  have hre_gt : Real.sqrt 3 / 2 * ‖z‖ < z.re := by
    have h1 := (div_lt_iff₀ hnorm_pos).mp hcos_lt
    linarith
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hre_pos : 0 < z.re := lt_trans (mul_pos (half_pos hsqrt3_pos) hnorm_pos) hre_gt
  have hsq_norm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
  have hsq_re : (Real.sqrt 3 / 2 * ‖z‖) ^ 2 < z.re ^ 2 :=
    sq_lt_sq' (by linarith [mul_pos (half_pos hsqrt3_pos) hnorm_pos]) hre_gt
  have h3_sq : 3 / 4 * (z.re ^ 2 + z.im ^ 2) < z.re ^ 2 := by
    have hs : (Real.sqrt 3 / 2 * ‖z‖) ^ 2 = 3 / 4 * ‖z‖ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring
    linarith [hs, hsq_norm, hsq_re]
  have him_sq : z.im ^ 2 < (z.re / Real.sqrt 3) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have him_lt : |z.im| < z.re / Real.sqrt 3 := by
    have hpos : 0 < z.re / Real.sqrt 3 := div_pos hre_pos hsqrt3_pos
    rw [← sq_abs z.im] at him_sq
    by_contra hle
    push Not at hle
    nlinarith [sq_nonneg |z.im|, abs_nonneg z.im]
  have hnorm_lt : ‖z‖ < 2 / Real.sqrt 3 * z.re := by
    have hmul : ‖z‖ * (Real.sqrt 3 / 2) < z.re := by linarith
    have hdiv := (lt_div_iff₀ (half_pos hsqrt3_pos)).mpr hmul
    have heq : z.re / (Real.sqrt 3 / 2) = 2 / Real.sqrt 3 * z.re := by ring
    rwa [heq] at hdiv
  exact ⟨hre_gt, hre_pos, him_lt, hnorm_lt⟩

private lemma wedge_minkowski_bounds {x y : Fin 4 → ℝ} (hy : y ∈ forward_light_cone)
    {z : ℂ} (hre : z.re = minkowskiInner x x - minkowskiInner y y)
    (him : z.im = -2 * minkowskiInner x y) (hw : 5 * Real.pi / 6 < |cutArg z|) :
    0 < minkowskiInner x x ∧
      (4 * Real.sqrt 3 - 6) * minkowskiInner x x < ‖z‖ ∧
      ‖z‖ < 2 / Real.sqrt 3 * minkowskiInner x x := by
  obtain ⟨_, hre_pos, him_lt, hnorm_lt⟩ := wedge_re_gt_and_im_lt hw
  let A : ℝ := minkowskiInner x x
  let B : ℝ := minkowskiInner y y
  have hB_pos : 0 < B := hy.2
  have hAB : B < A := by linarith
  have hA_pos : 0 < A := lt_trans hB_pos hAB
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him_sq : z.im ^ 2 < z.re ^ 2 / 3 := by
    have h1 : |z.im| ^ 2 < (z.re / Real.sqrt 3) ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg z.im, div_pos hre_pos hsqrt3_pos]) him_lt
    rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h1
    exact h1
  have hcs := lorentz_cauchy_schwarz x hy
  have him_cs : 4 * A * B ≤ z.im ^ 2 := by
    rw [him]
    change 4 * minkowskiInner x x * minkowskiInner y y ≤ (-2 * minkowskiInner x y) ^ 2
    nlinarith
  have hre_sq : z.re ^ 2 = (A - B) ^ 2 := by
    rw [hre]
  have hquad : 0 < A ^ 2 - 14 * A * B + B ^ 2 := by
    have h1 : 4 * A * B < (A - B) ^ 2 / 3 := by linarith [him_cs, him_sq, hre_sq]
    linarith
  have hfact : (B - (7 - 4 * Real.sqrt 3) * A) * (B - (7 + 4 * Real.sqrt 3) * A) =
      A ^ 2 - 14 * A * B + B ^ 2 := by
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (B - (7 - 4 * Real.sqrt 3) * A) * (B - (7 + 4 * Real.sqrt 3) * A)
        = B ^ 2 - 14 * A * B + 49 * A ^ 2 - 16 * A ^ 2 * Real.sqrt 3 ^ 2 := by ring
      _ = A ^ 2 - 14 * A * B + B ^ 2 := by rw [hs]; ring
  have hpos_prod : 0 < (B - (7 - 4 * Real.sqrt 3) * A) * (B - (7 + 4 * Real.sqrt 3) * A) := by
    linarith
  have hneg2 : B - (7 + 4 * Real.sqrt 3) * A < 0 := by nlinarith
  have hneg1 : B - (7 - 4 * Real.sqrt 3) * A < 0 := by
    by_contra hge
    push Not at hge
    have hle := mul_nonpos_of_nonneg_of_nonpos hge hneg2.le
    linarith
  have hre_lb : (4 * Real.sqrt 3 - 6) * A < z.re := by
    rw [hre]
    change (4 * Real.sqrt 3 - 6) * A < A - B
    linarith
  have hnorm_lb : (4 * Real.sqrt 3 - 6) * A < ‖z‖ :=
    lt_of_lt_of_le hre_lb (le_trans (le_abs_self _) (Complex.abs_re_le_norm z))
  have hnorm_ub : ‖z‖ < 2 / Real.sqrt 3 * A := by
    have h1 : 2 / Real.sqrt 3 * z.re < 2 / Real.sqrt 3 * A := by
      apply mul_lt_mul_of_pos_left _ (div_pos (by norm_num) hsqrt3_pos)
      rw [hre]
      change A - B < A
      linarith
    exact lt_trans hnorm_lt h1
  exact ⟨hA_pos, hnorm_lb, hnorm_ub⟩

private lemma sort_fin4_desc (t : Fin 4 → ℝ) (ht : Function.Injective t) :
    ∃ π : Equiv.Perm (Fin 4), t (π 1) < t (π 0) ∧ t (π 2) < t (π 1) ∧ t (π 3) < t (π 2) := by
  let S : Finset ℝ := Finset.univ.image t
  have hcard : S.card = 4 := by
    rw [Finset.card_image_of_injective Finset.univ ht, Finset.card_fin]
  let e : Fin 4 ≃o S := S.orderIsoOfFin hcard
  let f : Fin 4 → S := fun i => ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun i j hij => ht (congrArg Subtype.val hij), by simp [Fintype.card_coe, hcard]⟩
  let ef : Fin 4 ≃ S := Equiv.ofBijective f hf_bij
  let π : Equiv.Perm (Fin 4) := (Fin.revOrderIso.toEquiv.trans e.toEquiv).trans ef.symm
  have hval : ∀ k : Fin 4, t (π k) = (e (Fin.rev k)).1 := fun k => by
    have h1 : f (π k) = e (Fin.rev k) := ef.apply_symm_apply (e (Fin.rev k))
    exact congrArg Subtype.val h1
  refine ⟨π, ?_, ?_, ?_⟩
  · rw [hval 1, hval 0]
    exact e.strictMono (by decide)
  · rw [hval 2, hval 1]
    exact e.strictMono (by decide)
  · rw [hval 3, hval 2]
    exact e.strictMono (by decide)

private lemma reverse_minkowski_triangle {a b : Fin 4 → ℝ}
    (ha : a ∈ forward_light_cone) (hb : b ∈ forward_light_cone) :
    (Real.sqrt (minkowskiInner a a) + Real.sqrt (minkowskiInner b b)) ^ 2 ≤
      minkowskiInner (a + b) (a + b) := by
  have hab_pos : 0 < minkowskiInner a b := forward_light_cone_inner_pos ha hb
  have hcs := lorentz_cauchy_schwarz a hb
  have hsqrt_le : Real.sqrt (minkowskiInner a a) * Real.sqrt (minkowskiInner b b) ≤
      minkowskiInner a b := by
    rw [← Real.sqrt_mul ha.2.le]
    exact Real.sqrt_le_iff.mpr ⟨hab_pos.le, by simpa [sq] using hcs⟩
  have hexp : minkowskiInner (a + b) (a + b) =
      minkowskiInner a a + 2 * minkowskiInner a b + minkowskiInner b b := by
    repeat rw [minkowskiInner_explicit]
    simp only [Pi.add_apply]
    ring
  rw [hexp]
  have hsqa : Real.sqrt (minkowskiInner a a) ^ 2 = minkowskiInner a a := Real.sq_sqrt ha.2.le
  have hsqb : Real.sqrt (minkowskiInner b b) ^ 2 = minkowskiInner b b := Real.sq_sqrt hb.2.le
  nlinarith [hsqrt_le, hsqa, hsqb]

private lemma am_gm_three {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    27 * u * v * w ≤ (u + v + w) ^ 3 := by
  have h1 : 9 * u * v * w ≤ (u + v + w) * (u * v + v * w + w * u) := by
    have hid : (u + v + w) * (u * v + v * w + w * u) - 9 * u * v * w =
        u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by ring
    nlinarith [sq_nonneg (v - w), sq_nonneg (w - u), sq_nonneg (u - v)]
  have h2 : 3 * (u * v + v * w + w * u) ≤ (u + v + w) ^ 2 := by
    have hid : (u + v + w) ^ 2 - 3 * (u * v + v * w + w * u) =
        ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) / 2 := by ring
    linarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
  nlinarith [h1, h2]

private lemma log4_lt_bound : Real.log 4 < 2 * (0.6931471808 : ℝ) := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

private lemma case1_const_pos : 0 < cStar4 - 205 / 36 * Real.pi ^ 2 := by
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog4_sq : Real.log 4 ^ 2 < (2 * (0.6931471808 : ℝ)) ^ 2 := by nlinarith [log4_lt_bound]
  have hpi_sq : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4, Real.pi_pos]
  dsimp [cStar4, thetaStar4]
  have hcoeff : 6 * (999 / 1000 * Real.pi) ^ 2 - 205 / 36 * Real.pi ^ 2 =
      (6 * (999 / 1000 : ℝ) ^ 2 - 205 / 36) * Real.pi ^ 2 := by ring
  nlinarith [hcoeff, hpi_sq, hlog4_sq]

private lemma case2_const_pos (S : ℝ) (hS : 33 / 10 < S) :
    0 < cStar4 - (6 * Real.pi ^ 2 - S) := by
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog4_sq : Real.log 4 ^ 2 < (2 * (0.6931471808 : ℝ)) ^ 2 := by nlinarith [log4_lt_bound]
  have hpi_sq : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith [Real.pi_lt_d4, Real.pi_pos]
  dsimp [cStar4, thetaStar4]
  have hfac : 6 * Real.pi ^ 2 - 6 * (999 / 1000 * Real.pi) ^ 2 =
      6 * (1 - (999 / 1000 : ℝ) ^ 2) * Real.pi ^ 2 := by ring
  nlinarith [hfac, hpi_sq, hlog4_sq, hS]

private lemma case2_cs_arith (d S : ℝ) (hd : 4 * (2 * (0.6931471803 : ℝ) + 1 / 6) < d)
    (hcs : d ^ 2 ≤ (23 / 2) * S) : 33 / 10 < S := by
  have hd_gt : (6.2116 : ℝ) < d := by linarith
  have hsq : (6.2116 : ℝ) ^ 2 < d ^ 2 := by nlinarith
  nlinarith

private lemma barrierP4_re_pos_case1 {W : Fin 6 → ℂ} {k : Fin 6}
    (hk : |cutArg (W k)| ≤ 5 * Real.pi / 6) :
    0 < (barrierP4 W).re := by
  rw [barrierP4_re_eq]
  have hle_pi : ∀ j : Fin 6, cutArg (W j) ^ 2 ≤ Real.pi ^ 2 := fun j => by
    have hj : |cutArg (W j)| ≤ Real.pi := Complex.abs_arg_le_pi (-W j)
    nlinarith [abs_nonneg (cutArg (W j)), Real.pi_pos, sq_abs (cutArg (W j))]
  have hk_sq : cutArg (W k) ^ 2 ≤ (5 * Real.pi / 6) ^ 2 := by
    nlinarith [abs_nonneg (cutArg (W k)), Real.pi_pos, sq_abs (cutArg (W k))]
  have hsum_cut : ∑ j : Fin 6, cutArg (W j) ^ 2 ≤ 205 / 36 * Real.pi ^ 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 6 => cutArg (W j) ^ 2)
      (Finset.mem_univ k)
    have herase : ∑ j ∈ Finset.univ.erase k, cutArg (W j) ^ 2 ≤
        ∑ _j ∈ Finset.univ.erase k, Real.pi ^ 2 :=
      Finset.sum_le_sum fun j _ => hle_pi j
    have hcard : (Finset.univ.erase k).card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at herase
    push_cast at herase
    linarith [hsplit, herase, hk_sq]
  have hlog_nn : 0 ≤ ∑ j : Fin 6, Real.log ‖W j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith [case1_const_pos, hsum_cut, hlog_nn]

private lemma invariantMap4_pairIdx4_lt (w : Fin 4 → Fin 4 → ℂ) {a b : Fin 4} (hab : a < b) :
    invariantMap4 w (pairIdx4 a b) = complexMinkowskiSq (w a - w b) := by
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  · exact invariantMap4_apply_zero w
  · exact invariantMap4_apply_three w
  · exact invariantMap4_apply_five w
  · exact invariantMap4_apply_one w
  · exact invariantMap4_apply_four w
  · exact invariantMap4_apply_two w

private lemma barrierP4_re_pos_case2_geom {w : Fin 4 → Fin 4 → ℂ} (hw : w ∈ forward_tube_n 4)
    (hwedge : ∀ k : Fin 6, 5 * Real.pi / 6 < |cutArg (invariantMap4 w k)|) :
    ∃ (Wp : Fin 6 → ℂ) (a : Fin 6 → ℝ),
      (∀ k : Fin 6, 0 < a k) ∧
      (∀ k : Fin 6, (4 * Real.sqrt 3 - 6) * a k < ‖Wp k‖ ∧ ‖Wp k‖ < 2 / Real.sqrt 3 * a k) ∧
      16 * a 0 * a 1 ≤ a 3 ^ 2 ∧
      16 * a 1 * a 2 ≤ a 4 ^ 2 ∧
      729 * a 0 * a 1 * a 2 ≤ a 5 ^ 3 ∧
      ∑ k : Fin 6, Real.log ‖Wp k‖ ^ 2 = ∑ k : Fin 6, Real.log ‖invariantMap4 w k‖ ^ 2 := by
  let W : Fin 6 → ℂ := invariantMap4 w
  have hpair_pos : ∀ {i j : Fin 4}, i ≠ j →
      0 < minkowskiInner (fun μ => (w i μ - w j μ).re) (fun μ => (w i μ - w j μ).re) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hy := forward_tube_four_diff_im_mem_cone hw hlt
      have hw_ij : 5 * Real.pi / 6 < |cutArg (complexMinkowskiSq (w i - w j))| := by
        rw [← invariantMap4_pairIdx4_lt w hlt]
        exact hwedge (pairIdx4 i j)
      exact (wedge_minkowski_bounds hy (complexMinkowskiSq_re_eq (w i - w j))
        (complexMinkowskiSq_im_eq (w i - w j)) hw_ij).1
    · have hy := forward_tube_four_diff_im_mem_cone hw hgt
      have hw_ji : 5 * Real.pi / 6 < |cutArg (complexMinkowskiSq (w j - w i))| := by
        rw [← invariantMap4_pairIdx4_lt w hgt]
        exact hwedge (pairIdx4 j i)
      have hpos_ji := (wedge_minkowski_bounds hy (complexMinkowskiSq_re_eq (w j - w i))
        (complexMinkowskiSq_im_eq (w j - w i)) hw_ji).1
      have heq : minkowskiInner (fun μ => (w i μ - w j μ).re) (fun μ => (w i μ - w j μ).re) =
          minkowskiInner (fun μ => (w j μ - w i μ).re) (fun μ => (w j μ - w i μ).re) := by
        repeat rw [minkowskiInner_explicit]
        simp only [Complex.sub_re]
        ring
      rwa [heq]
  have ht_inj : Function.Injective (fun i : Fin 4 => (w i 0).re) := by
    intro i j heq
    by_contra hij
    have hpos := hpair_pos hij
    rw [minkowskiInner_explicit] at hpos
    have h0 : (w i 0 - w j 0).re = 0 := by simp [Complex.sub_re, heq]
    rw [h0] at hpos
    have h1 := sq_nonneg (w i 1 - w j 1).re
    have h2 := sq_nonneg (w i 2 - w j 2).re
    have h3 := sq_nonneg (w i 3 - w j 3).re
    linarith
  obtain ⟨π, ht01, ht12, ht23⟩ := sort_fin4_desc (fun i => (w i 0).re) ht_inj
  let e : Fin 6 → (Fin 4 → ℝ) := fun k => match k with
    | 0 => fun μ => (w (π 0) μ - w (π 1) μ).re
    | 1 => fun μ => (w (π 1) μ - w (π 2) μ).re
    | 2 => fun μ => (w (π 2) μ - w (π 3) μ).re
    | 3 => fun μ => (w (π 0) μ - w (π 2) μ).re
    | 4 => fun μ => (w (π 1) μ - w (π 3) μ).re
    | 5 => fun μ => (w (π 0) μ - w (π 3) μ).re
  have he_cone : ∀ k : Fin 6, e k ∈ forward_light_cone := fun k => by
    fin_cases k
    · refine ⟨by simp [e, Complex.sub_re]; linarith, hpair_pos (π.injective.ne (by decide))⟩
    · refine ⟨by simp [e, Complex.sub_re]; linarith, hpair_pos (π.injective.ne (by decide))⟩
    · refine ⟨by simp [e, Complex.sub_re]; linarith, hpair_pos (π.injective.ne (by decide))⟩
    · refine ⟨by simp [e, Complex.sub_re]; linarith, hpair_pos (π.injective.ne (by decide))⟩
    · refine ⟨by simp [e, Complex.sub_re]; linarith, hpair_pos (π.injective.ne (by decide))⟩
    · refine ⟨by simp [e, Complex.sub_re]; linarith, hpair_pos (π.injective.ne (by decide))⟩
  let a : Fin 6 → ℝ := fun k => minkowskiInner (e k) (e k)
  have ha_pos : ∀ k : Fin 6, 0 < a k := fun k => (he_cone k).2
  let Wp : Fin 6 → ℂ := permInv4 π W
  have hWp_bounds : ∀ k : Fin 6,
      (4 * Real.sqrt 3 - 6) * a k < ‖Wp k‖ ∧ ‖Wp k‖ < 2 / Real.sqrt 3 * a k := by
    have hdiff_bounds : ∀ {i j : Fin 4} (hij : i ≠ j),
        (4 * Real.sqrt 3 - 6) *
            minkowskiInner (fun μ => (w i μ - w j μ).re) (fun μ => (w i μ - w j μ).re) <
          ‖W (pairIdx4 i j)‖ ∧
        ‖W (pairIdx4 i j)‖ <
          2 / Real.sqrt 3 *
            minkowskiInner (fun μ => (w i μ - w j μ).re) (fun μ => (w i μ - w j μ).re) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hy := forward_tube_four_diff_im_mem_cone hw hlt
        have hW_ij : W (pairIdx4 i j) = complexMinkowskiSq (w i - w j) :=
          invariantMap4_pairIdx4_lt w hlt
        rw [hW_ij]
        have hwd := hwedge (pairIdx4 i j)
        change 5 * Real.pi / 6 < |cutArg (W (pairIdx4 i j))| at hwd
        rw [hW_ij] at hwd
        have hbnds := wedge_minkowski_bounds hy (complexMinkowskiSq_re_eq (w i - w j))
          (complexMinkowskiSq_im_eq (w i - w j)) hwd
        exact ⟨hbnds.2.1, hbnds.2.2⟩
      · have hy := forward_tube_four_diff_im_mem_cone hw hgt
        have hW_ji : W (pairIdx4 i j) = complexMinkowskiSq (w j - w i) := by
          rw [pairIdx4_comm]
          exact invariantMap4_pairIdx4_lt w hgt
        have hwd := hwedge (pairIdx4 i j)
        change 5 * Real.pi / 6 < |cutArg (W (pairIdx4 i j))| at hwd
        rw [hW_ji] at hwd
        have hbnds := wedge_minkowski_bounds hy (complexMinkowskiSq_re_eq (w j - w i))
          (complexMinkowskiSq_im_eq (w j - w i)) hwd
        have heq : minkowskiInner (fun μ => (w i μ - w j μ).re) (fun μ => (w i μ - w j μ).re) =
            minkowskiInner (fun μ => (w j μ - w i μ).re) (fun μ => (w j μ - w i μ).re) := by
          repeat rw [minkowskiInner_explicit]
          simp only [Complex.sub_re]
          ring
        rw [hW_ji, heq]
        exact ⟨hbnds.2.1, hbnds.2.2⟩
    intro k
    fin_cases k
    · exact hdiff_bounds (π.injective.ne (by decide))
    · exact hdiff_bounds (π.injective.ne (by decide))
    · exact hdiff_bounds (π.injective.ne (by decide))
    · exact hdiff_bounds (π.injective.ne (by decide))
    · exact hdiff_bounds (π.injective.ne (by decide))
    · exact hdiff_bounds (π.injective.ne (by decide))
  have ha3 : 16 * a 0 * a 1 ≤ a 3 ^ 2 := by
    have hadd : e 3 = e 0 + e 1 := by
      ext μ
      simp only [e, Pi.add_apply, Complex.sub_re]
      ring
    have hrev := reverse_minkowski_triangle (he_cone 0) (he_cone 1)
    rw [← hadd] at hrev
    have h4 : 4 * (Real.sqrt (a 0) * Real.sqrt (a 1)) ≤ a 3 := by
      nlinarith [sq_nonneg (Real.sqrt (a 0) - Real.sqrt (a 1)), hrev]
    have hnn : 0 ≤ 4 * (Real.sqrt (a 0) * Real.sqrt (a 1)) := by positivity
    have hsq : (4 * (Real.sqrt (a 0) * Real.sqrt (a 1))) ^ 2 ≤ a 3 ^ 2 :=
      sq_le_sq' (by linarith [ha_pos 3, hnn]) h4
    have hsq0 : Real.sqrt (a 0) ^ 2 = a 0 := Real.sq_sqrt (ha_pos 0).le
    have hsq1 : Real.sqrt (a 1) ^ 2 = a 1 := Real.sq_sqrt (ha_pos 1).le
    nlinarith [hsq, hsq0, hsq1]
  have ha4 : 16 * a 1 * a 2 ≤ a 4 ^ 2 := by
    have hadd : e 4 = e 1 + e 2 := by
      ext μ
      simp only [e, Pi.add_apply, Complex.sub_re]
      ring
    have hrev := reverse_minkowski_triangle (he_cone 1) (he_cone 2)
    rw [← hadd] at hrev
    have h4 : 4 * (Real.sqrt (a 1) * Real.sqrt (a 2)) ≤ a 4 := by
      nlinarith [sq_nonneg (Real.sqrt (a 1) - Real.sqrt (a 2)), hrev]
    have hnn : 0 ≤ 4 * (Real.sqrt (a 1) * Real.sqrt (a 2)) := by positivity
    have hsq : (4 * (Real.sqrt (a 1) * Real.sqrt (a 2))) ^ 2 ≤ a 4 ^ 2 :=
      sq_le_sq' (by linarith [ha_pos 4, hnn]) h4
    have hsq1 : Real.sqrt (a 1) ^ 2 = a 1 := Real.sq_sqrt (ha_pos 1).le
    have hsq2 : Real.sqrt (a 2) ^ 2 = a 2 := Real.sq_sqrt (ha_pos 2).le
    nlinarith [hsq, hsq1, hsq2]
  have ha5 : 729 * a 0 * a 1 * a 2 ≤ a 5 ^ 3 := by
    have hadd3 : e 3 = e 0 + e 1 := by
      ext μ
      simp only [e, Pi.add_apply, Complex.sub_re]
      ring
    have hadd5 : e 5 = e 3 + e 2 := by
      ext μ
      simp only [e, Pi.add_apply, Complex.sub_re]
      ring
    have hrev3 := reverse_minkowski_triangle (he_cone 0) (he_cone 1)
    rw [← hadd3] at hrev3
    have hrev5 := reverse_minkowski_triangle (he_cone 3) (he_cone 2)
    rw [← hadd5] at hrev5
    have hrt3 : Real.sqrt (a 0) + Real.sqrt (a 1) ≤ Real.sqrt (a 3) :=
      Real.le_sqrt_of_sq_le hrev3
    have hrt5 : Real.sqrt (a 3) + Real.sqrt (a 2) ≤ Real.sqrt (a 5) :=
      Real.le_sqrt_of_sq_le hrev5
    have hsum_rt : Real.sqrt (a 0) + Real.sqrt (a 1) + Real.sqrt (a 2) ≤ Real.sqrt (a 5) := by
      linarith
    have ham := am_gm_three (Real.sqrt_nonneg (a 0)) (Real.sqrt_nonneg (a 1))
      (Real.sqrt_nonneg (a 2))
    have hcub : 27 * Real.sqrt (a 0) * Real.sqrt (a 1) * Real.sqrt (a 2) ≤ Real.sqrt (a 5) ^ 3 :=
      le_trans ham (pow_le_pow_left₀ (by positivity) hsum_rt 3)
    have hnn1 : 0 ≤ 27 * Real.sqrt (a 0) * Real.sqrt (a 1) * Real.sqrt (a 2) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (a 5) ^ 3 := by positivity
    have hsq6 : (27 * Real.sqrt (a 0) * Real.sqrt (a 1) * Real.sqrt (a 2)) ^ 2 ≤
        (Real.sqrt (a 5) ^ 3) ^ 2 :=
      sq_le_sq' (by linarith [hnn1, hnn2]) hcub
    have hsq0 : Real.sqrt (a 0) ^ 2 = a 0 := Real.sq_sqrt (ha_pos 0).le
    have hsq1 : Real.sqrt (a 1) ^ 2 = a 1 := Real.sq_sqrt (ha_pos 1).le
    have hsq2 : Real.sqrt (a 2) ^ 2 = a 2 := Real.sq_sqrt (ha_pos 2).le
    have hsq5 : Real.sqrt (a 5) ^ 2 = a 5 := Real.sq_sqrt (ha_pos 5).le
    have hlhs : (27 * Real.sqrt (a 0) * Real.sqrt (a 1) * Real.sqrt (a 2)) ^ 2 =
        729 * a 0 * a 1 * a 2 := by
      calc (27 * Real.sqrt (a 0) * Real.sqrt (a 1) * Real.sqrt (a 2)) ^ 2
          = 729 * Real.sqrt (a 0) ^ 2 * Real.sqrt (a 1) ^ 2 * Real.sqrt (a 2) ^ 2 := by ring
        _ = 729 * a 0 * a 1 * a 2 := by rw [hsq0, hsq1, hsq2]
    have hrhs : (Real.sqrt (a 5) ^ 3) ^ 2 = a 5 ^ 3 := by
      calc (Real.sqrt (a 5) ^ 3) ^ 2 = (Real.sqrt (a 5) ^ 2) ^ 3 := by ring
        _ = a 5 ^ 3 := by rw [hsq5]
    linarith
  have hsum_L_eq : ∑ k : Fin 6, Real.log ‖Wp k‖ ^ 2 = ∑ k : Fin 6, Real.log ‖W k‖ ^ 2 :=
    Equiv.sum_comp (Equiv.ofBijective (permPairIdx4 π) (permPairIdx4_bijective π))
      (fun k => Real.log ‖W k‖ ^ 2)
  exact ⟨Wp, a, ha_pos, hWp_bounds, ha3, ha4, ha5, hsum_L_eq⟩

private def barrierCase2C : Fin 6 → ℝ := ![-7 / 6, -5 / 3, -7 / 6, 1, 1, 2]

private lemma barrierCase2C_sq : ∑ k : Fin 6, barrierCase2C k ^ 2 = 23 / 2 := by
  rw [Fin.sum_univ_six]
  dsimp [barrierCase2C]
  norm_num

private lemma barrierCase2C_dot (L : Fin 6 → ℝ) :
    ∑ k : Fin 6, barrierCase2C k * L k =
      L 3 + L 4 + 2 * L 5 - 7 / 6 * L 0 - 5 / 3 * L 1 - 7 / 6 * L 2 := by
  rw [Fin.sum_univ_six]
  dsimp [barrierCase2C]
  ring

private lemma barrierP4_re_pos_case2_arith {W Wp : Fin 6 → ℂ} {a : Fin 6 → ℝ}
    (ha_pos : ∀ k : Fin 6, 0 < a k)
    (hWp_bounds : ∀ k : Fin 6,
      (4 * Real.sqrt 3 - 6) * a k < ‖Wp k‖ ∧ ‖Wp k‖ < 2 / Real.sqrt 3 * a k)
    (ha3 : 16 * a 0 * a 1 ≤ a 3 ^ 2) (ha4 : 16 * a 1 * a 2 ≤ a 4 ^ 2)
    (ha5 : 729 * a 0 * a 1 * a 2 ≤ a 5 ^ 3)
    (hsum_L_eq : ∑ k : Fin 6, Real.log ‖Wp k‖ ^ 2 = ∑ k : Fin 6, Real.log ‖W k‖ ^ 2) :
    0 < (barrierP4 W).re := by
  have hm_pos : 0 < 4 * Real.sqrt 3 - 6 := by
    have h1 : (6 : ℝ) < 4 * Real.sqrt 3 := by
      have hs : (6 : ℝ) ^ 2 < 4 ^ 2 * 3 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith
  have hM_pos : 0 < 2 / Real.sqrt 3 :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hn_pos : ∀ k : Fin 6, 0 < ‖Wp k‖ := fun k =>
    lt_trans (mul_pos hm_pos (ha_pos k)) (hWp_bounds k).1
  let m : ℝ := 4 * Real.sqrt 3 - 6
  let M : ℝ := 2 / Real.sqrt 3
  have hm_rat : m / M = 6 - 3 * Real.sqrt 3 := by
    dsimp [m, M]
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    nlinarith [hs]
  have hpow_prod :
      (6 * (m / M)) ^ 24 * (‖Wp 0‖ ^ 7 * ‖Wp 1‖ ^ 10 * ‖Wp 2‖ ^ 7) <
        ‖Wp 3‖ ^ 6 * ‖Wp 4‖ ^ 6 * ‖Wp 5‖ ^ 12 := by
    have ha_comb :
        6 ^ 24 * (a 0 ^ 7 * a 1 ^ 10 * a 2 ^ 7) ≤ a 3 ^ 6 * a 4 ^ 6 * a 5 ^ 12 := by
      have ha3_6 : (16 * a 0 * a 1) ^ 3 ≤ a 3 ^ 6 := by
        calc (16 * a 0 * a 1) ^ 3 ≤ (a 3 ^ 2) ^ 3 :=
              pow_le_pow_left₀ (by linarith [mul_pos (ha_pos 0) (ha_pos 1)]) ha3 3
          _ = a 3 ^ 6 := by ring
      have ha4_6 : (16 * a 1 * a 2) ^ 3 ≤ a 4 ^ 6 := by
        calc (16 * a 1 * a 2) ^ 3 ≤ (a 4 ^ 2) ^ 3 :=
              pow_le_pow_left₀ (by linarith [mul_pos (ha_pos 1) (ha_pos 2)]) ha4 3
          _ = a 4 ^ 6 := by ring
      have ha5_12 : (729 * a 0 * a 1 * a 2) ^ 4 ≤ a 5 ^ 12 := by
        calc (729 * a 0 * a 1 * a 2) ^ 4 ≤ (a 5 ^ 3) ^ 4 :=
              pow_le_pow_left₀ (by linarith [mul_pos (mul_pos (ha_pos 0) (ha_pos 1)) (ha_pos 2)])
                ha5 4
          _ = a 5 ^ 12 := by ring
      have hmul12 : (16 * a 0 * a 1) ^ 3 * (16 * a 1 * a 2) ^ 3 ≤ a 3 ^ 6 * a 4 ^ 6 :=
        mul_le_mul ha3_6 ha4_6 (pow_nonneg (mul_pos (mul_pos (by norm_num) (ha_pos 1))
          (ha_pos 2)).le 3) (pow_nonneg (ha_pos 3).le 6)
      have hmul123 :
          (16 * a 0 * a 1) ^ 3 * (16 * a 1 * a 2) ^ 3 * (729 * a 0 * a 1 * a 2) ^ 4 ≤
            a 3 ^ 6 * a 4 ^ 6 * a 5 ^ 12 :=
        mul_le_mul hmul12 ha5_12 (pow_nonneg (mul_pos (mul_pos (mul_pos (by norm_num) (ha_pos 0))
          (ha_pos 1)) (ha_pos 2)).le 4)
          (mul_nonneg (pow_nonneg (ha_pos 3).le 6) (pow_nonneg (ha_pos 4).le 6))
      have hid :
          (16 * a 0 * a 1) ^ 3 * (16 * a 1 * a 2) ^ 3 * (729 * a 0 * a 1 * a 2) ^ 4 =
            6 ^ 24 * (a 0 ^ 7 * a 1 ^ 10 * a 2 ^ 7) := by ring
      linarith
    have h0 : ‖Wp 0‖ ^ 7 < (M * a 0) ^ 7 := pow_lt_pow_left₀ (hWp_bounds 0).2 (hn_pos 0).le
      (by norm_num)
    have h1 : ‖Wp 1‖ ^ 10 < (M * a 1) ^ 10 := pow_lt_pow_left₀ (hWp_bounds 1).2 (hn_pos 1).le
      (by norm_num)
    have h2 : ‖Wp 2‖ ^ 7 < (M * a 2) ^ 7 := pow_lt_pow_left₀ (hWp_bounds 2).2 (hn_pos 2).le
      (by norm_num)
    have h01 : ‖Wp 0‖ ^ 7 * ‖Wp 1‖ ^ 10 < (M * a 0) ^ 7 * (M * a 1) ^ 10 :=
      mul_lt_mul'' h0 h1 (pow_nonneg (hn_pos 0).le 7) (pow_nonneg (hn_pos 1).le 10)
    have h012 : ‖Wp 0‖ ^ 7 * ‖Wp 1‖ ^ 10 * ‖Wp 2‖ ^ 7 <
        (M * a 0) ^ 7 * (M * a 1) ^ 10 * (M * a 2) ^ 7 :=
      mul_lt_mul'' h01 h2 (mul_nonneg (pow_nonneg (hn_pos 0).le 7) (pow_nonneg (hn_pos 1).le 10))
        (pow_nonneg (hn_pos 2).le 7)
    have h3 : (m * a 3) ^ 6 < ‖Wp 3‖ ^ 6 := pow_lt_pow_left₀ (hWp_bounds 3).1
      (mul_pos hm_pos (ha_pos 3)).le (by norm_num)
    have h4 : (m * a 4) ^ 6 < ‖Wp 4‖ ^ 6 := pow_lt_pow_left₀ (hWp_bounds 4).1
      (mul_pos hm_pos (ha_pos 4)).le (by norm_num)
    have h5 : (m * a 5) ^ 12 < ‖Wp 5‖ ^ 12 := pow_lt_pow_left₀ (hWp_bounds 5).1
      (mul_pos hm_pos (ha_pos 5)).le (by norm_num)
    have h34 : (m * a 3) ^ 6 * (m * a 4) ^ 6 < ‖Wp 3‖ ^ 6 * ‖Wp 4‖ ^ 6 :=
      mul_lt_mul'' h3 h4 (pow_nonneg (mul_pos hm_pos (ha_pos 3)).le 6)
        (pow_nonneg (mul_pos hm_pos (ha_pos 4)).le 6)
    have h345 : (m * a 3) ^ 6 * (m * a 4) ^ 6 * (m * a 5) ^ 12 <
        ‖Wp 3‖ ^ 6 * ‖Wp 4‖ ^ 6 * ‖Wp 5‖ ^ 12 :=
      mul_lt_mul'' h34 h5 (mul_nonneg (pow_nonneg (mul_pos hm_pos (ha_pos 3)).le 6)
          (pow_nonneg (mul_pos hm_pos (ha_pos 4)).le 6))
        (pow_nonneg (mul_pos hm_pos (ha_pos 5)).le 12)
    have hM_eq : (M * a 0) ^ 7 * (M * a 1) ^ 10 * (M * a 2) ^ 7 =
        M ^ 24 * (a 0 ^ 7 * a 1 ^ 10 * a 2 ^ 7) := by ring
    have hm_eq : (m * a 3) ^ 6 * (m * a 4) ^ 6 * (m * a 5) ^ 12 =
        m ^ 24 * (a 3 ^ 6 * a 4 ^ 6 * a 5 ^ 12) := by ring
    have hconst : (6 * (m / M)) ^ 24 * M ^ 24 = m ^ 24 * 6 ^ 24 := by
      have hMne : M ≠ 0 := hM_pos.ne'
      calc (6 * (m / M)) ^ 24 * M ^ 24 = (6 * (m / M) * M) ^ 24 := by rw [← mul_pow]
        _ = (6 * m) ^ 24 := by rw [mul_assoc, div_mul_cancel₀ _ hMne]
        _ = m ^ 24 * 6 ^ 24 := by ring
    have hmain : (6 * (m / M)) ^ 24 * (‖Wp 0‖ ^ 7 * ‖Wp 1‖ ^ 10 * ‖Wp 2‖ ^ 7) <
        m ^ 24 * (a 3 ^ 6 * a 4 ^ 6 * a 5 ^ 12) := by
      calc (6 * (m / M)) ^ 24 * (‖Wp 0‖ ^ 7 * ‖Wp 1‖ ^ 10 * ‖Wp 2‖ ^ 7)
          < (6 * (m / M)) ^ 24 * (M ^ 24 * (a 0 ^ 7 * a 1 ^ 10 * a 2 ^ 7)) := by
            rw [← hM_eq]
            exact mul_lt_mul_of_pos_left h012 (pow_pos (mul_pos (by norm_num)
              (div_pos hm_pos hM_pos)) 24)
        _ = m ^ 24 * (6 ^ 24 * (a 0 ^ 7 * a 1 ^ 10 * a 2 ^ 7)) := by
            rw [← mul_assoc, hconst, mul_assoc]
        _ ≤ m ^ 24 * (a 3 ^ 6 * a 4 ^ 6 * a 5 ^ 12) :=
            mul_le_mul_of_nonneg_left ha_comb (pow_nonneg hm_pos.le 24)
    rw [hm_eq] at h345
    exact lt_trans hmain h345
  have hlog_c_pos : 0 < 6 * (m / M) := mul_pos (by norm_num) (div_pos hm_pos hM_pos)
  let L : Fin 6 → ℝ := fun k => Real.log ‖Wp k‖
  have hlog_ineq : 24 * Real.log (6 * (m / M)) <
      6 * L 3 + 6 * L 4 + 12 * L 5 - 7 * L 0 - 10 * L 1 - 7 * L 2 := by
    have hlog_lt := Real.log_lt_log
      (mul_pos (pow_pos hlog_c_pos 24) (mul_pos (mul_pos (pow_pos (hn_pos 0) 7)
        (pow_pos (hn_pos 1) 10)) (pow_pos (hn_pos 2) 7))) hpow_prod
    rw [Real.log_mul (pow_pos hlog_c_pos 24).ne'
        (mul_pos (mul_pos (pow_pos (hn_pos 0) 7) (pow_pos (hn_pos 1) 10))
          (pow_pos (hn_pos 2) 7)).ne',
      Real.log_mul (mul_pos (pow_pos (hn_pos 0) 7) (pow_pos (hn_pos 1) 10)).ne'
        (pow_pos (hn_pos 2) 7).ne',
      Real.log_mul (pow_pos (hn_pos 0) 7).ne' (pow_pos (hn_pos 1) 10).ne',
      Real.log_mul (mul_pos (pow_pos (hn_pos 3) 6) (pow_pos (hn_pos 4) 6)).ne'
        (pow_pos (hn_pos 5) 12).ne',
      Real.log_mul (pow_pos (hn_pos 3) 6).ne' (pow_pos (hn_pos 4) 6).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    dsimp [L]
    linarith
  have h6mM_gt : 24 / 5 < 6 * (m / M) := by
    rw [hm_rat]
    have h3s : 3 * Real.sqrt 3 < 26 / 5 := by
      have hsq : (3 : ℝ) ^ 2 * 3 < (26 / 5) ^ 2 := by norm_num
      have hs : Real.sqrt (3 ^ 2 * 3) = 3 * Real.sqrt 3 := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [← hs]
      exact (Real.sqrt_lt' (by norm_num)).mpr hsq
    linarith
  have hlog_24_5 : 2 * (0.6931471803 : ℝ) + 1 / 6 < Real.log (24 / 5) := by
    have hsplit : (24 / 5 : ℝ) = 4 * (6 / 5) := by norm_num
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h65 : (1 / 6 : ℝ) ≤ Real.log (6 / 5) := by
      have h56 : Real.log (5 / 6) ≤ 5 / 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have hinv : Real.log (6 / 5) = -Real.log (5 / 6) := by
        rw [show (6 / 5 : ℝ) = (5 / 6)⁻¹ by norm_num, Real.log_inv]
      linarith
    linarith [h4, Real.log_two_gt_d9, h65]
  have hlog_lb : 4 * (2 * (0.6931471803 : ℝ) + 1 / 6) <
      L 3 + L 4 + 2 * L 5 - 7 / 6 * L 0 - 5 / 3 * L 1 - 7 / 6 * L 2 := by
    have h1 := Real.log_lt_log (by norm_num) h6mM_gt
    linarith [h1, hlog_24_5, hlog_ineq]
  have hcs_sum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 6)) barrierCase2C L
  have hL_sq_lb : 33 / 10 < ∑ k : Fin 6, L k ^ 2 := by
    rw [barrierCase2C_sq, barrierCase2C_dot] at hcs_sum
    exact case2_cs_arith _ _ hlog_lb hcs_sum
  have hcut_ub : ∑ k : Fin 6, cutArg (W k) ^ 2 ≤ 6 * Real.pi ^ 2 := by
    have hle_pi : ∀ k : Fin 6, cutArg (W k) ^ 2 ≤ Real.pi ^ 2 := fun k => by
      have hk : |cutArg (W k)| ≤ Real.pi := Complex.abs_arg_le_pi (-W k)
      nlinarith [abs_nonneg (cutArg (W k)), Real.pi_pos, sq_abs (cutArg (W k))]
    calc ∑ k : Fin 6, cutArg (W k) ^ 2 ≤ ∑ _k : Fin 6, Real.pi ^ 2 :=
          Finset.sum_le_sum fun k _ => hle_pi k
      _ = 6 * Real.pi ^ 2 := by simp
  obtain ⟨sc, hsc⟩ : ∃ sc : ℝ, sc = ∑ k : Fin 6, cutArg (W k) ^ 2 := ⟨_, rfl⟩
  obtain ⟨sl, hsl⟩ : ∃ sl : ℝ, sl = ∑ k : Fin 6, Real.log ‖W k‖ ^ 2 := ⟨_, rfl⟩
  have hsl_lb : 33 / 10 < sl := by rw [hsl, ← hsum_L_eq]; exact hL_sq_lb
  have hsc_ub : sc ≤ 6 * Real.pi ^ 2 := by rw [hsc]; exact hcut_ub
  rw [barrierP4_re_eq]
  change 0 < cStar4 - (∑ k : Fin 6, cutArg (W k) ^ 2 - ∑ k : Fin 6, Real.log ‖W k‖ ^ 2)
  rw [← hsc, ← hsl]
  linarith [case2_const_pos sl hsl_lb, hsc_ub]

private lemma barrierP4_re_pos_case2 {w : Fin 4 → Fin 4 → ℂ} (hw : w ∈ forward_tube_n 4)
    (hwedge : ∀ k : Fin 6, 5 * Real.pi / 6 < |cutArg (invariantMap4 w k)|) :
    0 < (barrierP4 (invariantMap4 w)).re := by
  obtain ⟨Wp, a, ha_pos, hWp_bounds, ha3, ha4, ha5, hsum_L_eq⟩ :=
    barrierP4_re_pos_case2_geom hw hwedge
  exact barrierP4_re_pos_case2_arith ha_pos hWp_bounds ha3 ha4 ha5 hsum_L_eq

theorem barrierP4_ne_zero_of_mem_invariantPermutedTube4 {W : Fin 6 → ℂ}
    (hW : W ∈ invariantPermutedTube4) :
    barrierP4 W ≠ 0 := by
  rw [invariantPermutedTube4_eq_union_perm] at hW
  rcases Set.mem_iUnion.mp hW with ⟨π, hWπ⟩
  rw [Set.mem_preimage, invariantExtendedTube4_eq_image_forward_tube] at hWπ
  rcases hWπ with ⟨w, hw_ft, hw_eq⟩
  rw [← barrierP4_permInv4 π W, ← hw_eq]
  have hre_pos : 0 < (barrierP4 (invariantMap4 w)).re := by
    by_cases hcase : ∃ k : Fin 6, |cutArg (invariantMap4 w k)| ≤ 5 * Real.pi / 6
    · rcases hcase with ⟨k, hk⟩
      exact barrierP4_re_pos_case1 hk
    · push Not at hcase
      exact barrierP4_re_pos_case2 hw_ft hcase
  intro hzero
  rw [hzero, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

theorem WStar4_genuine_subtuple_mem_invariantPermutedTube3 (m : Fin 4) :
    subtupleInv4 m WStar4_genuine ∈ invariantPermutedTube3 := by
  have hsub : subtupleInv4 m WStar4_genuine = ![w0Star4, w0Star4, w1Star4] := by
    fin_cases m <;>
    · ext k
      fin_cases k <;> simp [subtupleInv4, WStar4_genuine]
  rw [hsub]
  let sa : ℂ := ((Real.sqrt s4 : ℝ) : ℂ) * Complex.exp (((thetaStar4 / 2 : ℝ) : ℂ) * Complex.I)
  have hsa_re : 0 < sa.re := by
    dsimp [sa]
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact mul_pos (Real.sqrt_pos.mpr s4_pos)
      (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [thetaStar4_pos, Real.pi_pos], by linarith [thetaStar4_lt_pi]⟩)
  have hsa_sq : w0Star4 = -(sa ^ 2) := by
    dsimp [w0Star4, sa]
    have hsq : ((Real.sqrt s4 : ℝ) : ℂ) ^ 2 = (s4 : ℂ) := by
      exact_mod_cast Real.sq_sqrt s4_pos.le
    calc -((s4 : ℂ) * Complex.exp ((thetaStar4 : ℂ) * Complex.I))
        = -(((Real.sqrt s4 : ℝ) : ℂ) ^ 2 *
            Complex.exp (2 * (((thetaStar4 / 2 : ℝ) : ℂ) * Complex.I))) := by
          have hexp : (thetaStar4 : ℂ) * Complex.I =
              2 * (((thetaStar4 / 2 : ℝ) : ℂ) * Complex.I) := by
            push_cast
            ring
          rw [hsq, hexp]
      _ = -((((Real.sqrt s4 : ℝ) : ℂ) *
            Complex.exp (((thetaStar4 / 2 : ℝ) : ℂ) * Complex.I)) ^ 2) := by
          rw [mul_pow, ← Complex.exp_nat_mul]
          push_cast
          ring
  have hsb_sq : w1Star4 = -((sa + sa) ^ 2) := by
    dsimp [w1Star4]
    rw [hsa_sq]
    ring
  have hext : ![w0Star4, w0Star4, w1Star4] ∈ invariantExtendedTube3 := by
    refine invariantTube11D3_subset_invariantExtendedTube3 ⟨-Complex.I * sa, -Complex.I * sa,
      -Complex.I * sa, -Complex.I * sa, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Complex.mul_im] using hsa_re
    · simpa [Complex.mul_im] using hsa_re
    · simpa [Complex.mul_im] using hsa_re
    · simpa [Complex.mul_im] using hsa_re
    · change w0Star4 = (-Complex.I * sa) * (-Complex.I * sa)
      rw [hsa_sq]
      calc -(sa ^ 2) = Complex.I ^ 2 * sa ^ 2 := by rw [Complex.I_sq]; ring
        _ = (-Complex.I * sa) * (-Complex.I * sa) := by ring
    · change w0Star4 = (-Complex.I * sa) * (-Complex.I * sa)
      rw [hsa_sq]
      calc -(sa ^ 2) = Complex.I ^ 2 * sa ^ 2 := by rw [Complex.I_sq]; ring
        _ = (-Complex.I * sa) * (-Complex.I * sa) := by ring
    · change w1Star4 = (-Complex.I * sa + -Complex.I * sa) * (-Complex.I * sa + -Complex.I * sa)
      rw [hsb_sq]
      calc -((sa + sa) ^ 2) = Complex.I ^ 2 * (sa + sa) ^ 2 := by rw [Complex.I_sq]; ring
        _ = (-Complex.I * sa + -Complex.I * sa) * (-Complex.I * sa + -Complex.I * sa) := by ring
  exact invariantExtendedTube3_subset_invariantPermutedTube3 hext

theorem WStar4_genuine_mem_threeSubtupleInv4 :
    WStar4_genuine ∈ threeSubtupleInv4 :=
  fun m => WStar4_genuine_subtuple_mem_invariantPermutedTube3 m

theorem WStar4_genuine_subtuple_mem_kw58Domain3 (m : Fin 4) :
    subtupleInv4 m WStar4_genuine ∈ kw58Domain3 :=
  invariantPermutedTube3_subset_kw58Domain3 (WStar4_genuine_subtuple_mem_invariantPermutedTube3 m)

theorem gramDet4_WStar4_genuine_ne_zero : gramDet4 WStar4_genuine ≠ 0 := by
  have hdet : gramDet4 WStar4_genuine = -16 * w0Star4 ^ 3 := by
    dsimp [gramDet4]
    rw [Matrix.det_fin_three]
    simp only [gramMatrixOfInv4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, WStar4_genuine, w1Star4]
    ring
  rw [hdet]
  have hw0_ne : w0Star4 ≠ 0 := by
    intro h
    have := w0Star4_im_neg
    rw [h, Complex.zero_im] at this
    exact lt_irrefl 0 this
  exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hw0_ne)

theorem fourPoint_holomorphicExtensionC_subset_invariantCutDomain4
    {Ω : Set (Fin 6 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω) :
    Ω ⊆ invariantCutDomain4 := by
  intro W hW k hk
  let c : ℝ := (W k).re
  have hWk_eq : W k = (c : ℂ) := Complex.ext rfl hk.1
  let P : (Fin 6 → ℂ) → ℂ := fun V => V k - (c : ℂ)
  have hP_diff : DifferentiableOn ℂ P Ω :=
    ((differentiable_apply k).sub (differentiable_const (c : ℂ))).differentiableOn
  have hP_ne : ∀ V ∈ invariantPermutedTube4, P V ≠ 0 := by
    intro V hV hV0
    have hV_cut := invariantPermutedTube4_subset_invariantCutDomain4 hV k
    have hVk : V k = (c : ℂ) := sub_eq_zero.mp hV0
    exact hV_cut (by rw [hVk]; exact ⟨Complex.ofReal_im c, by simpa [c] using hk.2⟩)
  have hne := holomorphicExtensionC_ne_zero_of_ne_zero isOpen_invariantPermutedTube4
    isConnected_invariantPermutedTube4.nonempty hΩ hP_diff hP_ne W hW
  exact hne (sub_eq_zero.mpr hWk_eq)

private lemma fourPoint_subtuple_pullback_ne_zero
    {Ω : Set (Fin 6 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω)
    (hΩ_sub_cut : ∀ W ∈ Ω, ∀ m : Fin 4, subtupleInv4 m W ∈ invariantCutDomain3)
    (m : Fin 4) {P : (Fin 3 → ℂ) → ℂ}
    (hP_diff : DifferentiableOn ℂ P invariantCutDomain3)
    (hP_ne : ∀ V ∈ invariantPermutedTube3, P V ≠ 0) :
    ∀ W ∈ Ω, P (subtupleInv4 m W) ≠ 0 := by
  let Q : (Fin 6 → ℂ) → ℂ := fun W => P (subtupleInv4 m W)
  have hQ_diff : DifferentiableOn ℂ Q Ω :=
    hP_diff.comp (differentiable_subtupleInv4 m).differentiableOn
      fun W hW => hΩ_sub_cut W hW m
  have hQ_ne : ∀ V ∈ invariantPermutedTube4, Q V ≠ 0 := fun V hV =>
    hP_ne _ (invariantPermutedTube4_subset_threeSubtupleInv4 hV m)
  exact holomorphicExtensionC_ne_zero_of_ne_zero isOpen_invariantPermutedTube4
    isConnected_invariantPermutedTube4.nonempty hΩ hQ_diff hQ_ne

theorem fourPoint_holomorphicExtensionC_subtuple_mem_kw58Domain3
    {Ω : Set (Fin 6 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω) :
    ∀ W ∈ Ω, ∀ m : Fin 4, subtupleInv4 m W ∈ kw58Domain3 := by
  have hΩ_cut4 : Ω ⊆ invariantCutDomain4 :=
    fourPoint_holomorphicExtensionC_subset_invariantCutDomain4 hΩ
  have hΩ_sub_cut : ∀ W ∈ Ω, ∀ m : Fin 4, subtupleInv4 m W ∈ invariantCutDomain3 := by
    intro W hW m j
    fin_cases m <;> fin_cases j <;> exact hΩ_cut4 hW _
  intro W hW m
  have himg_safe : subtupleInv4 m '' Ω ⊆ kw58SafeOpenSet3 := by
    rintro _ ⟨W', hW', rfl⟩
    refine ⟨hΩ_sub_cut W' hW' m, fun R hR => ?_⟩
    exact ⟨fourPoint_subtuple_pullback_ne_zero hΩ hΩ_sub_cut m
        (kw58FPrimePlus_differentiableOn hR)
        (fun V hV => kw58FPrimePlus_ne_zero_of_mem_invariantPermutedTube3 hR hV) W' hW',
      fourPoint_subtuple_pullback_ne_zero hΩ hΩ_sub_cut m
        (kw58FPrimeMinus_differentiableOn hR)
        (fun V hV => kw58FPrimeMinus_ne_zero_of_mem_invariantPermutedTube3 hR hV) W' hW',
      fourPoint_subtuple_pullback_ne_zero hΩ hΩ_sub_cut m
        (kw58MixedPlus_differentiableOn 0 1 2 hR)
        (fun V hV => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hV) W' hW',
      fourPoint_subtuple_pullback_ne_zero hΩ hΩ_sub_cut m
        (kw58MixedMinus_differentiableOn 0 1 2 hR)
        (fun V hV => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hV) W' hW',
      fourPoint_subtuple_pullback_ne_zero hΩ hΩ_sub_cut m
        (kw58MixedPlus_differentiableOn 1 2 0 hR)
        (fun V hV => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hV) W' hW',
      fourPoint_subtuple_pullback_ne_zero hΩ hΩ_sub_cut m
        (kw58MixedMinus_differentiableOn 1 2 0 hR)
        (fun V hV => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hV) W' hW',
      fourPoint_subtuple_pullback_ne_zero hΩ hΩ_sub_cut m
        (kw58MixedPlus_differentiableOn 2 0 1 hR)
        (fun V hV => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hV) W' hW',
      fourPoint_subtuple_pullback_ne_zero hΩ hΩ_sub_cut m
        (kw58MixedMinus_differentiableOn 2 0 1 hR)
        (fun V hV => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
          (by decide) (by decide) (by decide) hR hV) W' hW'⟩
  obtain ⟨W₀, hW₀_tube⟩ := isConnected_invariantPermutedTube4.nonempty
  have hW₀_kw : subtupleInv4 m W₀ ∈ kw58Domain3 :=
    invariantPermutedTube3_subset_kw58Domain3
      (invariantPermutedTube4_subset_threeSubtupleInv4 hW₀_tube m)
  have hcc : kw58Domain3 = connectedComponentIn kw58SafeOpenSet3 (subtupleInv4 m W₀) :=
    connectedComponentIn_eq hW₀_kw
  rw [hcc]
  exact (hΩ.2.1.isPreconnected.image (subtupleInv4 m)
      (continuous_subtupleInv4 m).continuousOn).subset_connectedComponentIn
    ⟨W₀, hΩ.2.2.1 hW₀_tube, rfl⟩ himg_safe ⟨W, hW, rfl⟩

theorem exists_fourPoint_invariantCutDomain4_excluded_by_kw58 :
    ∃ WStar4 ∈ invariantCutDomain4,
      ∀ Ω : Set (Fin 6 → ℂ),
        IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω → WStar4 ∉ Ω := by
  let w56 : ℂ := -Complex.exp (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I)
  let WStar4 : Fin 6 → ℂ := fun _ => w56
  have hw56_im : w56.im < 0 := by
    dsimp [w56]
    rw [Complex.exp_ofReal_mul_I]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hcut : WStar4 ∈ invariantCutDomain4 := fun _ hray => hw56_im.ne hray.1
  have hsub0 : subtupleInv4 0 WStar4 = fun _ => w56 := by
    ext j
    fin_cases j <;> rfl
  have hnot : (fun _ : Fin 3 => w56) ∉ kw58Domain3 := by
    have h_iff := m2_track4_exactKW58Outer.2.2.2.2.2.2.1 1 one_pos (5 * Real.pi / 6)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have heq : (fun _ : Fin 3 => -(((1 : ℝ) : ℂ) *
        Complex.exp (((5 * Real.pi / 6 : ℝ) : ℂ) * Complex.I))) = fun _ : Fin 3 => w56 := by
      ext j
      dsimp [w56]
      push_cast
      ring
    rw [heq] at h_iff
    rw [h_iff]
    exact lt_irrefl _
  refine ⟨WStar4, hcut, fun Ω hΩ hmem => ?_⟩
  have hkw := fourPoint_holomorphicExtensionC_subtuple_mem_kw58Domain3 hΩ WStar4 hmem 0
  rw [hsub0] at hkw
  exact hnot hkw


theorem WStar4_genuine_notMem_holomorphicExtensionC {Ω : Set (Fin 6 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω) :
    WStar4_genuine ∉ Ω := by
  intro hmem
  have hΩ_cut := fourPoint_holomorphicExtensionC_subset_invariantCutDomain4 hΩ
  have hne := holomorphicExtensionC_ne_zero_of_ne_zero isOpen_invariantPermutedTube4
    isConnected_invariantPermutedTube4.nonempty hΩ (differentiableOn_barrierP4.mono hΩ_cut)
    (fun _ hV => barrierP4_ne_zero_of_mem_invariantPermutedTube4 hV) WStar4_genuine hmem
  exact hne barrierP4_WStar4_genuine_eq_zero

private lemma riemannExtension_four_proj_mem_pairwiseCutDomain
    (E : RiemannHolomorphicExtension (permutedExtendedTube 4)) (p : E.domain.carrier) :
    E.domain.proj p ∈ pairwiseCutDomain 4 := by
  obtain ⟨φ, _, _⟩ := sheafEnvelope_isUniversal 4 E
  have h := (track1B_of_universal 4 (sheafEnvelope 4) (sheafEnvelope_isUniversal 4)).1 (φ.toFun p)
  rwa [φ.proj_comp p] at h

private lemma riemannExtension_four_pullback_ne_zero
    (E : RiemannHolomorphicExtension (permutedExtendedTube 4))
    {P : (Fin 6 → ℂ) → ℂ} (hP_diff : DifferentiableOn ℂ P invariantCutDomain4)
    (hP_ne : ∀ W ∈ invariantPermutedTube4, P W ≠ 0) :
    ∀ p : E.domain.carrier, P (invariantMap4 (E.domain.proj p)) ≠ 0 := by
  let Q : Cfg 4 → ℂ := fun z => P (invariantMap4 z)
  have hQ_diff : DifferentiableOn ℂ Q (pairwiseCutDomain 4) :=
    hP_diff.comp differentiable_invariantMap4.differentiableOn
      fun z hz => (mem_pairwiseCutDomain_four_iff z).mp hz
  have hQ_an : AnalyticOnNhd ℂ Q (pairwiseCutDomain 4) :=
    analyticOnNhd_of_differentiableOn_cfg (isOpen_pairwiseCutDomain 4) hQ_diff
  have hQ_ne : ∀ z ∈ permutedExtendedTube 4, Q z ≠ 0 := fun z hz => hP_ne _ ⟨z, hz, rfl⟩
  let f : Cfg 4 → ℂ := fun z => (Q z)⁻¹
  have hf_diff : DifferentiableOn ℂ f (permutedExtendedTube 4) :=
    (hQ_diff.mono (permutedExtendedTube_subset_pairwiseCutDomain 4)).inv hQ_ne
  obtain ⟨F, hF_hol, hF_eq⟩ := E.extends_all f hf_diff
  let G : E.domain.carrier → ℂ := fun q => Q (E.domain.proj q) * F q - 1
  have hG_hol : IsHolomorphicOnRiemannDomain E.domain G := by
    refine isHolomorphicOnRiemannDomain_sub ?_ (isHolomorphicOnRiemannDomain_const E.domain 1)
    let := E.domain.top
    intro q
    obtain ⟨U, hU, hqU, g, hg, heq⟩ := hF_hol q
    have hQ_at : AnalyticAt ℂ Q (E.domain.proj q) :=
      hQ_an (E.domain.proj q) (riemannExtension_four_proj_mem_pairwiseCutDomain E q)
    refine ⟨U, hU, hqU, fun z => Q z * g z, hQ_at.mul hg, fun r hr => ?_⟩
    exact congrArg (Q (E.domain.proj r) * ·) (heq hr)
  have hG_zero : ∀ z : permutedExtendedTube 4,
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

theorem riemannExtension_four_barrierP4_ne_zero
    (E : RiemannHolomorphicExtension (permutedExtendedTube 4)) (p : E.domain.carrier) :
    barrierP4 (invariantMap4 (E.domain.proj p)) ≠ 0 :=
  riemannExtension_four_pullback_ne_zero E differentiableOn_barrierP4
    (fun _ hW => barrierP4_ne_zero_of_mem_invariantPermutedTube4 hW) p

private lemma cfg_four_barrierP4_ne_zero {Ω : Set (Fin 4 → Fin 4 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomain (permutedExtendedTube 4) Ω) :
    ∀ z ∈ Ω, barrierP4 (invariantMap4 z) ≠ 0 := by
  have hΩ_cut : Ω ⊆ pairwiseCutDomain 4 :=
    holomorphicExtension_permutedExtendedTube_subset_pairwiseCutDomain 4 hΩ
  let Q : Cfg 4 → ℂ := fun z => barrierP4 (invariantMap4 z)
  have hQ_diff : DifferentiableOn ℂ Q Ω :=
    differentiableOn_barrierP4.comp differentiable_invariantMap4.differentiableOn
      fun z hz => (mem_pairwiseCutDomain_four_iff z).mp (hΩ_cut hz)
  have hQ_ne : ∀ z ∈ permutedExtendedTube 4, Q z ≠ 0 := fun z hz =>
    barrierP4_ne_zero_of_mem_invariantPermutedTube4 ⟨z, hz, rfl⟩
  let f : Cfg 4 → ℂ := fun z => (Q z)⁻¹
  have hf_diff : DifferentiableOn ℂ f (permutedExtendedTube 4) :=
    (hQ_diff.mono hΩ.2.2.1).inv hQ_ne
  obtain ⟨F, hF_diff, hF_eq⟩ := hΩ.2.2.2 f hf_diff
  have heq_on : Set.EqOn (fun z => F z * Q z) (fun _ => (1 : ℂ)) Ω := by
    refine differentiableOn_eqOn_of_isPreconnected hΩ.1 hΩ.2.1.isPreconnected
      (hF_diff.mul hQ_diff) (differentiableOn_const 1) (isOpen_permutedExtendedTube 4) hΩ.2.2.1
      (isConnected_permutedExtendedTube 4).nonempty fun z hz => ?_
    rw [hF_eq hz]
    exact inv_mul_cancel₀ (hQ_ne z hz)
  intro z hz hQz
  have h1 : F z * Q z = 1 := heq_on hz
  dsimp only [Q] at h1
  rw [hQz, mul_zero] at h1
  exact zero_ne_one h1

theorem exists_genuine_fourPoint_obstruction_cfg :
    ∃ zStar4 : Cfg 4,
      zStar4 ∈ pairwiseCutDomain 4 ∧
      invariantMap4 zStar4 = WStar4_genuine ∧
      gramDet4 (invariantMap4 zStar4) ≠ 0 ∧
      (∀ m : Fin 4, zStar4 ∘ cycTriple4 m ∈ permutedExtendedTube 3) ∧
      (∀ Ω, IsHolomorphicExtensionDomain (permutedExtendedTube 4) Ω → zStar4 ∉ Ω) ∧
      (∀ E : RiemannHolomorphicExtension (permutedExtendedTube 4),
        zStar4 ∉ Set.range E.domain.proj) := by
  obtain ⟨zStar4, hz⟩ := surjective_invariantMap4 WStar4_genuine
  refine ⟨zStar4, (mem_pairwiseCutDomain_four_iff zStar4).mpr
      (hz ▸ WStar4_genuine_mem_invariantCutDomain4),
    hz, hz ▸ gramDet4_WStar4_genuine_ne_zero, fun m => ?_, fun Ω hΩ hmem => ?_, fun E hmem => ?_⟩
  · rw [mem_permutedExtendedTube_three_iff_invariantMap3, invariantMap3_cycTriple4 m zStar4, hz]
    exact WStar4_genuine_subtuple_mem_invariantPermutedTube3 m
  · have hne := cfg_four_barrierP4_ne_zero hΩ zStar4 hmem
    rw [hz] at hne
    exact hne barrierP4_WStar4_genuine_eq_zero
  · rcases hmem with ⟨p, hp⟩
    have hne := riemannExtension_four_barrierP4_ne_zero E p
    rw [hp, hz] at hne
    exact hne barrierP4_WStar4_genuine_eq_zero

def kw4SafeOpenSet4 : Set (Fin 6 → ℂ) :=
  { W ∈ ⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3 | barrierP4 W ≠ 0 }

def kw4OuterDomain4 : Set (Fin 6 → ℂ) :=
  connectedComponentIn kw4SafeOpenSet4 (invariantMap4 zNonPlanar4)

private lemma subtuple_kw58Domain3_subset_invariantCutDomain4 :
    (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ⊆ invariantCutDomain4 := by
  intro W hW k
  have hmem : ∀ m : Fin 4, subtupleInv4 m W ∈ kw58Domain3 := fun m => Set.mem_iInter.mp hW m
  have h3 := kw58Domain3_subset_invariantCutDomain3 (hmem 3)
  have h0 := kw58Domain3_subset_invariantCutDomain3 (hmem 0)
  have h1 := kw58Domain3_subset_invariantCutDomain3 (hmem 1)
  fin_cases k
  · exact h3 0
  · exact h3 1
  · exact h0 1
  · exact h3 2
  · exact h0 2
  · exact h1 1

private lemma zNonPlanar4_inv_mem_invariantPermutedTube4 :
    invariantMap4 zNonPlanar4 ∈ invariantPermutedTube4 :=
  ⟨zNonPlanar4, extended_tube_subset_permutedExtendedTube 4 zNonPlanar4_mem_extendedTube4, rfl⟩

private lemma invariantPermutedTube4_subset_kw4SafeOpenSet4 :
    invariantPermutedTube4 ⊆ kw4SafeOpenSet4 := fun _ hW =>
  ⟨Set.mem_iInter.mpr fun m =>
      invariantPermutedTube3_subset_kw58Domain3
        (invariantPermutedTube4_subset_threeSubtupleInv4 hW m),
    barrierP4_ne_zero_of_mem_invariantPermutedTube4 hW⟩

theorem isOpen_kw4SafeOpenSet4 : IsOpen kw4SafeOpenSet4 := by
  have hsub_open : IsOpen (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) :=
    isOpen_iInter_of_finite fun m => isOpen_kw58Domain3.preimage (continuous_subtupleInv4 m)
  rw [isOpen_iff_mem_nhds]
  intro W hW
  have hW_cut : W ∈ invariantCutDomain4 := subtuple_kw58Domain3_subset_invariantCutDomain4 hW.1
  have hP_cont : ContinuousAt barrierP4 W :=
    differentiableOn_barrierP4.continuousOn.continuousAt
      (isOpen_invariantCutDomain4.mem_nhds hW_cut)
  have hP_nhds : { V : Fin 6 → ℂ | barrierP4 V ≠ 0 } ∈ 𝓝 W :=
    hP_cont.eventually_ne hW.2
  refine Filter.mem_of_superset (Filter.inter_mem (hsub_open.mem_nhds hW.1) hP_nhds) ?_
  intro V hV
  exact ⟨hV.1, hV.2⟩

theorem isOpen_kw4OuterDomain4 : IsOpen kw4OuterDomain4 :=
  isOpen_kw4SafeOpenSet4.connectedComponentIn

theorem isConnected_kw4OuterDomain4 : IsConnected kw4OuterDomain4 :=
  isConnected_connectedComponentIn_iff.mpr
    (invariantPermutedTube4_subset_kw4SafeOpenSet4 zNonPlanar4_inv_mem_invariantPermutedTube4)

theorem kw4OuterDomain4_subset_subtuple_kw58 :
    kw4OuterDomain4 ⊆ ⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3 :=
  (connectedComponentIn_subset kw4SafeOpenSet4 (invariantMap4 zNonPlanar4)).trans fun _ h => h.1

theorem kw4OuterDomain4_subset_invariantCutDomain4 :
    kw4OuterDomain4 ⊆ invariantCutDomain4 :=
  kw4OuterDomain4_subset_subtuple_kw58.trans subtuple_kw58Domain3_subset_invariantCutDomain4

theorem invariantPermutedTube4_subset_kw4OuterDomain4 :
    invariantPermutedTube4 ⊆ kw4OuterDomain4 :=
  isConnected_invariantPermutedTube4.isPreconnected.subset_connectedComponentIn
    zNonPlanar4_inv_mem_invariantPermutedTube4 invariantPermutedTube4_subset_kw4SafeOpenSet4

private lemma kw58SafeOpenSet3_conj_mem {W : Fin 3 → ℂ} (hW : W ∈ kw58SafeOpenSet3) :
    conjInv3 W ∈ kw58SafeOpenSet3 := by
  have hWc : conjInv3 W ∈ invariantCutDomain3 := by
    intro k hray
    apply hW.1 k
    rcases hray with ⟨him, hre⟩
    refine ⟨?_, ?_⟩
    · have h' : -(W k).im = 0 := by simpa [conjInv3, conjVecC] using him
      linarith
    · simpa [conjInv3, conjVecC] using hre
  have hconj_eq : ∀ {w : ℂ}, w ∉ nonnegRealRay →
      Complex.log (-starRingEnd ℂ w) = starRingEnd ℂ (Complex.log (-w)) := fun {w} hw => by
    have h1 : -starRingEnd ℂ w = starRingEnd ℂ (-w) := by simp
    rw [h1, Complex.log_conj (-w)
      (Complex.slitPlane_arg_ne_pi (notMem_nonnegRealRay_iff_neg_mem_slitPlane.mp hw))]
  have hsub_eq : ∀ {R : ℝ}, 0 < R → ∀ {w : ℂ}, w ∉ nonnegRealRay →
      Complex.log ((R : ℂ) - starRingEnd ℂ w) = starRingEnd ℂ (Complex.log ((R : ℂ) - w)) :=
    fun {R} hR {w} hw => by
      have h1 : (R : ℂ) - starRingEnd ℂ w = starRingEnd ℂ ((R : ℂ) - w) := by simp
      have hslit : (R : ℂ) - w ∈ Complex.slitPlane := by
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
      rw [h1, Complex.log_conj ((R : ℂ) - w) (Complex.slitPlane_arg_ne_pi hslit)]
  have hF_conj : ∀ R : ℝ, 0 < R →
      kw58FPrimePlus R (conjInv3 W) = starRingEnd ℂ (kw58FPrimeMinus R W) := fun R hR => by
    dsimp [kw58FPrimePlus, kw58FPrimeMinus, conjInv3, conjVecC]
    rw [Fin.sum_univ_three, Fin.sum_univ_three,
      hconj_eq (hW.1 0), hconj_eq (hW.1 1), hconj_eq (hW.1 2),
      hsub_eq hR (hW.1 0), hsub_eq hR (hW.1 1), hsub_eq hR (hW.1 2)]
    simp only [map_sub, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hFm_conj : ∀ R : ℝ, 0 < R →
      kw58FPrimeMinus R (conjInv3 W) = starRingEnd ℂ (kw58FPrimePlus R W) := fun R hR => by
    dsimp [kw58FPrimePlus, kw58FPrimeMinus, conjInv3, conjVecC]
    rw [Fin.sum_univ_three, Fin.sum_univ_three,
      hconj_eq (hW.1 0), hconj_eq (hW.1 1), hconj_eq (hW.1 2),
      hsub_eq hR (hW.1 0), hsub_eq hR (hW.1 1), hsub_eq hR (hW.1 2)]
    simp only [map_sub, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hM_conj : ∀ (i j k : Fin 3) {R : ℝ}, 0 < R →
      kw58MixedPlus i j k R (conjInv3 W) = starRingEnd ℂ (kw58MixedMinus i j k R W) :=
    fun i j k {R} hR => by
      dsimp [kw58MixedPlus, kw58MixedMinus, conjInv3, conjVecC]
      rw [hsub_eq hR (hW.1 i), hsub_eq hR (hW.1 j), hconj_eq (hW.1 k)]
      have hRlog : Complex.log (R : ℂ) = starRingEnd ℂ (Complex.log (R : ℂ)) := by
        have h : (R : ℂ) = starRingEnd ℂ (R : ℂ) := by simp
        conv_lhs => rw [h]
        exact Complex.log_conj (R : ℂ) (Complex.slitPlane_arg_ne_pi
          (Complex.mem_slitPlane_iff.mpr (Or.inl hR)))
      conv_lhs => rw [hRlog]
      simp only [map_sub, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
  have hMm_conj : ∀ (i j k : Fin 3) {R : ℝ}, 0 < R →
      kw58MixedMinus i j k R (conjInv3 W) = starRingEnd ℂ (kw58MixedPlus i j k R W) :=
    fun i j k {R} hR => by
      dsimp [kw58MixedPlus, kw58MixedMinus, conjInv3, conjVecC]
      rw [hsub_eq hR (hW.1 i), hsub_eq hR (hW.1 j), hconj_eq (hW.1 k)]
      have hRlog : Complex.log (R : ℂ) = starRingEnd ℂ (Complex.log (R : ℂ)) := by
        have h : (R : ℂ) = starRingEnd ℂ (R : ℂ) := by simp
        conv_lhs => rw [h]
        exact Complex.log_conj (R : ℂ) (Complex.slitPlane_arg_ne_pi
          (Complex.mem_slitPlane_iff.mpr (Or.inl hR)))
      conv_lhs => rw [hRlog]
      simp only [map_sub, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
  refine ⟨hWc, fun R hR => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF_conj R hR, ne_eq, map_eq_zero]; exact (hW.2 R hR).2.1
  · rw [hFm_conj R hR, ne_eq, map_eq_zero]; exact (hW.2 R hR).1
  · rw [hM_conj 0 1 2 hR, ne_eq, map_eq_zero]; exact (hW.2 R hR).2.2.2.1
  · rw [hMm_conj 0 1 2 hR, ne_eq, map_eq_zero]; exact (hW.2 R hR).2.2.1
  · rw [hM_conj 1 2 0 hR, ne_eq, map_eq_zero]; exact (hW.2 R hR).2.2.2.2.2.1
  · rw [hMm_conj 1 2 0 hR, ne_eq, map_eq_zero]; exact (hW.2 R hR).2.2.2.2.1
  · rw [hM_conj 2 0 1 hR, ne_eq, map_eq_zero]; exact (hW.2 R hR).2.2.2.2.2.2.2
  · rw [hMm_conj 2 0 1 hR, ne_eq, map_eq_zero]; exact (hW.2 R hR).2.2.2.2.2.2.1

private lemma kw58Domain3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ kw58Domain3) :
    conjInv3 W ∈ kw58Domain3 := by
  let W₀ : Fin 3 → ℂ := subtupleInv4 0 (invariantMap4 zNonPlanar4)
  have hW₀_tube : W₀ ∈ invariantPermutedTube3 :=
    invariantPermutedTube4_subset_threeSubtupleInv4 zNonPlanar4_inv_mem_invariantPermutedTube4 0
  have hW₀_kw : W₀ ∈ kw58Domain3 := invariantPermutedTube3_subset_kw58Domain3 hW₀_tube
  have hbase_mem : conjInv3 W₀ ∈ kw58Domain3 :=
    invariantPermutedTube3_subset_kw58Domain3 (invariantPermutedTube3_conj_invariant hW₀_tube)
  have hcc : kw58Domain3 = connectedComponentIn kw58SafeOpenSet3 (conjInv3 W₀) :=
    connectedComponentIn_eq hbase_mem
  have himg_pre : IsPreconnected (conjInv3 '' kw58Domain3) :=
    (isConnected_kw58Domain3.image conjInv3 continuous_conjVecC.continuousOn).isPreconnected
  have himg_safe : conjInv3 '' kw58Domain3 ⊆ kw58SafeOpenSet3 := by
    rintro _ ⟨V, hV, rfl⟩
    exact kw58SafeOpenSet3_conj_mem (connectedComponentIn_subset kw58SafeOpenSet3 _ hV)
  have hbase_img : conjInv3 W₀ ∈ conjInv3 '' kw58Domain3 := ⟨W₀, hW₀_kw, rfl⟩
  rw [hcc]
  exact himg_pre.subset_connectedComponentIn hbase_img himg_safe ⟨W, hW, rfl⟩

private lemma fin3_inj_eq_cycTriple4_perm {ψ : Fin 3 → Fin 4} (hψ : Function.Injective ψ) :
    ∃ (m : Fin 4) (σ : Equiv.Perm (Fin 3)), ψ = cycTriple4 m ∘ σ := by
  have h_exists_m : ∃ m : Fin 4, ∀ k : Fin 3, ψ k ≠ m := by
    by_contra h_all
    push Not at h_all
    let f : Fin 4 → Fin 3 := fun m => Classical.choose (h_all m)
    have hf : Function.Injective f := fun m₁ m₂ heq => by
      have h1 : ψ (f m₁) = m₁ := Classical.choose_spec (h_all m₁)
      have h2 : ψ (f m₂) = m₂ := Classical.choose_spec (h_all m₂)
      rw [← h1, ← h2, heq]
    have hcard := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨m, hm⟩ := h_exists_m
  let S := { x : Fin 4 // x ≠ m }
  have hcardS : Fintype.card S = 3 := by
    fin_cases m <;> decide
  let g : Fin 3 → S := fun k => ⟨ψ k, hm k⟩
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨fun _ _ hij => hψ (congrArg Subtype.val hij), by rw [hcardS]; rfl⟩
  have hc_ne : ∀ k : Fin 3, cycTriple4 m k ≠ m := by
    intro k
    fin_cases m <;> fin_cases k <;> decide
  let c : Fin 3 → S := fun k => ⟨cycTriple4 m k, hc_ne k⟩
  have hc_bij : Function.Bijective c :=
    (Fintype.bijective_iff_injective_and_card c).mpr
      ⟨fun _ _ hij => cycTriple4_injective m (congrArg Subtype.val hij), by rw [hcardS]; rfl⟩
  let eg : Fin 3 ≃ S := Equiv.ofBijective g hg_bij
  let ec : Fin 3 ≃ S := Equiv.ofBijective c hc_bij
  let σ : Equiv.Perm (Fin 3) := eg.trans ec.symm
  refine ⟨m, σ, ?_⟩
  funext k
  have h_eq : c (σ k) = g k := ec.apply_symm_apply (eg k)
  exact (congrArg Subtype.val h_eq).symm

private lemma subtupleInv4_permInv4_eq (π : Equiv.Perm (Fin 4)) (m : Fin 4) :
    ∃ (m' : Fin 4) (σ : Equiv.Perm (Fin 3)),
      ∀ W : Fin 6 → ℂ, subtupleInv4 m (permInv4 π W) = permInv3 σ (subtupleInv4 m' W) := by
  have hinj : Function.Injective (π ∘ cycTriple4 m) :=
    π.injective.comp (cycTriple4_injective m)
  obtain ⟨m', σ, hcomp⟩ := fin3_inj_eq_cycTriple4_perm hinj
  refine ⟨m', σ, fun W => ?_⟩
  obtain ⟨z, rfl⟩ := surjective_invariantMap4 W
  rw [← invariantMap4_perm, ← invariantMap3_cycTriple4 m (z ∘ π)]
  have hcomp' : (z ∘ π) ∘ cycTriple4 m = (z ∘ cycTriple4 m') ∘ σ := by
    change z ∘ (π ∘ cycTriple4 m) = z ∘ (cycTriple4 m' ∘ σ)
    rw [hcomp]
  rw [hcomp', invariantMap3_perm, invariantMap3_cycTriple4 m' z]

theorem kw4OuterDomain4_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ kw4OuterDomain4) : permInv4 π W ∈ kw4OuterDomain4 := by
  have himg_safe : permInv4 π '' kw4OuterDomain4 ⊆ kw4SafeOpenSet4 := by
    rintro _ ⟨V, hV, rfl⟩
    refine ⟨Set.mem_iInter.mpr fun m => ?_, ?_⟩
    · obtain ⟨m', σ, hsub⟩ := subtupleInv4_permInv4_eq π m
      rw [Set.mem_preimage, hsub V]
      exact kw58Domain3_perm_invariant σ
        (Set.mem_iInter.mp (kw4OuterDomain4_subset_subtuple_kw58 hV) m')
    · rw [barrierP4_permInv4]
      exact (connectedComponentIn_subset kw4SafeOpenSet4 _ hV).2
  have hbase_mem : permInv4 π (invariantMap4 zNonPlanar4) ∈ kw4OuterDomain4 :=
    invariantPermutedTube4_subset_kw4OuterDomain4
      (invariantPermutedTube4_perm_invariant π zNonPlanar4_inv_mem_invariantPermutedTube4)
  have hcc : kw4OuterDomain4 =
      connectedComponentIn kw4SafeOpenSet4 (permInv4 π (invariantMap4 zNonPlanar4)) :=
    connectedComponentIn_eq hbase_mem
  have himg_pre : IsPreconnected (permInv4 π '' kw4OuterDomain4) :=
    (isConnected_kw4OuterDomain4.image (permInv4 π)
      (continuous_permInv4 π).continuousOn).isPreconnected
  have hbase_img : permInv4 π (invariantMap4 zNonPlanar4) ∈ permInv4 π '' kw4OuterDomain4 :=
    ⟨invariantMap4 zNonPlanar4,
      invariantPermutedTube4_subset_kw4OuterDomain4 zNonPlanar4_inv_mem_invariantPermutedTube4, rfl⟩
  rw [hcc]
  exact himg_pre.subset_connectedComponentIn hbase_img himg_safe ⟨W, hW, rfl⟩

theorem kw4OuterDomain4_conj_invariant {W : Fin 6 → ℂ}
    (hW : W ∈ kw4OuterDomain4) : conjInv4 W ∈ kw4OuterDomain4 := by
  have himg_safe : conjInv4 '' kw4OuterDomain4 ⊆ kw4SafeOpenSet4 := by
    rintro _ ⟨V, hV, rfl⟩
    refine ⟨Set.mem_iInter.mpr fun m => ?_, ?_⟩
    · rw [Set.mem_preimage, subtupleInv4_conjInv4]
      exact kw58Domain3_conj_invariant
        (Set.mem_iInter.mp (kw4OuterDomain4_subset_subtuple_kw58 hV) m)
    · rw [barrierP4_conjInv4 (kw4OuterDomain4_subset_invariantCutDomain4 hV), ne_eq, map_eq_zero]
      exact (connectedComponentIn_subset kw4SafeOpenSet4 _ hV).2
  have hbase_mem : conjInv4 (invariantMap4 zNonPlanar4) ∈ kw4OuterDomain4 :=
    invariantPermutedTube4_subset_kw4OuterDomain4
      (invariantPermutedTube4_conj_invariant zNonPlanar4_inv_mem_invariantPermutedTube4)
  have hcc : kw4OuterDomain4 =
      connectedComponentIn kw4SafeOpenSet4 (conjInv4 (invariantMap4 zNonPlanar4)) :=
    connectedComponentIn_eq hbase_mem
  have himg_pre : IsPreconnected (conjInv4 '' kw4OuterDomain4) :=
    (isConnected_kw4OuterDomain4.image conjInv4 continuous_conjInv4.continuousOn).isPreconnected
  have hbase_img : conjInv4 (invariantMap4 zNonPlanar4) ∈ conjInv4 '' kw4OuterDomain4 :=
    ⟨invariantMap4 zNonPlanar4,
      invariantPermutedTube4_subset_kw4OuterDomain4 zNonPlanar4_inv_mem_invariantPermutedTube4, rfl⟩
  rw [hcc]
  exact himg_pre.subset_connectedComponentIn hbase_img himg_safe ⟨W, hW, rfl⟩

private lemma holomorphicExtensionC_subset_invariantCutDomain4_of_subset
    {D Ω : Set (Fin 6 → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) (hD_cut : D ⊆ invariantCutDomain4)
    (hΩ : IsHolomorphicExtensionDomainC D Ω) :
    Ω ⊆ invariantCutDomain4 := by
  intro W hW k hk
  let c : ℝ := (W k).re
  have hWk_eq : W k = (c : ℂ) := Complex.ext rfl hk.1
  let P : (Fin 6 → ℂ) → ℂ := fun V => V k - (c : ℂ)
  have hP_diff : DifferentiableOn ℂ P Ω :=
    ((differentiable_apply k).sub (differentiable_const (c : ℂ))).differentiableOn
  have hP_ne : ∀ V ∈ D, P V ≠ 0 := by
    intro V hV hV0
    have hV_cut := hD_cut hV k
    have hVk : V k = (c : ℂ) := sub_eq_zero.mp hV0
    exact hV_cut (by rw [hVk]; exact ⟨Complex.ofReal_im c, by simpa [c] using hk.2⟩)
  have hne := holomorphicExtensionC_ne_zero_of_ne_zero hD_open hD_ne hΩ hP_diff hP_ne W hW
  exact hne (sub_eq_zero.mpr hWk_eq)

private lemma subtuple_pullback_ne_zero_of_subset
    {D Ω : Set (Fin 6 → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty)
    (hD_sub : D ⊆ ⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3)
    (hΩ : IsHolomorphicExtensionDomainC D Ω)
    (hΩ_sub_cut : ∀ W ∈ Ω, ∀ m : Fin 4, subtupleInv4 m W ∈ invariantCutDomain3)
    (m : Fin 4) {P : (Fin 3 → ℂ) → ℂ}
    (hP_diff : DifferentiableOn ℂ P invariantCutDomain3)
    (hP_ne : ∀ V ∈ kw58Domain3, P V ≠ 0) :
    ∀ W ∈ Ω, P (subtupleInv4 m W) ≠ 0 := by
  let Q : (Fin 6 → ℂ) → ℂ := fun W => P (subtupleInv4 m W)
  have hQ_diff : DifferentiableOn ℂ Q Ω :=
    hP_diff.comp (differentiable_subtupleInv4 m).differentiableOn
      fun W hW => hΩ_sub_cut W hW m
  have hQ_ne : ∀ V ∈ D, Q V ≠ 0 := fun V hV =>
    hP_ne _ (Set.mem_iInter.mp (hD_sub hV) m)
  exact holomorphicExtensionC_ne_zero_of_ne_zero hD_open hD_ne hΩ hQ_diff hQ_ne

private lemma kw58Domain3_funcs_ne_zero {V : Fin 3 → ℂ} (hV : V ∈ kw58Domain3)
    {R : ℝ} (hR : 0 < R) :
    kw58FPrimePlus R V ≠ 0 ∧ kw58FPrimeMinus R V ≠ 0 ∧
    kw58MixedPlus 0 1 2 R V ≠ 0 ∧ kw58MixedMinus 0 1 2 R V ≠ 0 ∧
    kw58MixedPlus 1 2 0 R V ≠ 0 ∧ kw58MixedMinus 1 2 0 R V ≠ 0 ∧
    kw58MixedPlus 2 0 1 R V ≠ 0 ∧ kw58MixedMinus 2 0 1 R V ≠ 0 :=
  (connectedComponentIn_subset kw58SafeOpenSet3 basePointInv3 hV).2 R hR

private lemma subtupleInv4_mem_invariantCutDomain3 {W : Fin 6 → ℂ}
    (hW : W ∈ invariantCutDomain4) (m : Fin 4) :
    subtupleInv4 m W ∈ invariantCutDomain3 := by
  intro j
  fin_cases m <;> fin_cases j <;> exact hW _

private lemma holomorphicExtensionC_subset_kw4OuterDomain4_of_subset
    {D Ω : Set (Fin 6 → ℂ)}
    (hD_open : IsOpen D) (hD_base : invariantMap4 zNonPlanar4 ∈ D)
    (hD_sub : D ⊆ kw4SafeOpenSet4)
    (hΩ : IsHolomorphicExtensionDomainC D Ω) :
    Ω ⊆ kw4OuterDomain4 := by
  have hD_sub_kw58 : D ⊆ ⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3 := fun _ h => (hD_sub h).1
  have hD_cut : D ⊆ invariantCutDomain4 :=
    hD_sub_kw58.trans subtuple_kw58Domain3_subset_invariantCutDomain4
  have hΩ_cut : Ω ⊆ invariantCutDomain4 :=
    holomorphicExtensionC_subset_invariantCutDomain4_of_subset hD_open
      ⟨invariantMap4 zNonPlanar4, hD_base⟩ hD_cut hΩ
  have hΩ_sub_cut : ∀ W ∈ Ω, ∀ m : Fin 4, subtupleInv4 m W ∈ invariantCutDomain3 :=
    fun _ hW m => subtupleInv4_mem_invariantCutDomain3 (hΩ_cut hW) m
  have hΩ_sub_kw58 : ∀ m : Fin 4, ∀ W ∈ Ω, subtupleInv4 m W ∈ kw58Domain3 := by
    intro m W hW
    have himg_safe : subtupleInv4 m '' Ω ⊆ kw58SafeOpenSet3 := by
      rintro _ ⟨W', hW', rfl⟩
      refine ⟨hΩ_sub_cut W' hW' m, fun R hR => ?_⟩
      exact ⟨subtuple_pullback_ne_zero_of_subset hD_open ⟨_, hD_base⟩ hD_sub_kw58 hΩ
          hΩ_sub_cut m (kw58FPrimePlus_differentiableOn hR)
          (fun _ hV => (kw58Domain3_funcs_ne_zero hV hR).1) W' hW',
        subtuple_pullback_ne_zero_of_subset hD_open ⟨_, hD_base⟩ hD_sub_kw58 hΩ
          hΩ_sub_cut m (kw58FPrimeMinus_differentiableOn hR)
          (fun _ hV => (kw58Domain3_funcs_ne_zero hV hR).2.1) W' hW',
        subtuple_pullback_ne_zero_of_subset hD_open ⟨_, hD_base⟩ hD_sub_kw58 hΩ
          hΩ_sub_cut m (kw58MixedPlus_differentiableOn 0 1 2 hR)
          (fun _ hV => (kw58Domain3_funcs_ne_zero hV hR).2.2.1) W' hW',
        subtuple_pullback_ne_zero_of_subset hD_open ⟨_, hD_base⟩ hD_sub_kw58 hΩ
          hΩ_sub_cut m (kw58MixedMinus_differentiableOn 0 1 2 hR)
          (fun _ hV => (kw58Domain3_funcs_ne_zero hV hR).2.2.2.1) W' hW',
        subtuple_pullback_ne_zero_of_subset hD_open ⟨_, hD_base⟩ hD_sub_kw58 hΩ
          hΩ_sub_cut m (kw58MixedPlus_differentiableOn 1 2 0 hR)
          (fun _ hV => (kw58Domain3_funcs_ne_zero hV hR).2.2.2.2.1) W' hW',
        subtuple_pullback_ne_zero_of_subset hD_open ⟨_, hD_base⟩ hD_sub_kw58 hΩ
          hΩ_sub_cut m (kw58MixedMinus_differentiableOn 1 2 0 hR)
          (fun _ hV => (kw58Domain3_funcs_ne_zero hV hR).2.2.2.2.2.1) W' hW',
        subtuple_pullback_ne_zero_of_subset hD_open ⟨_, hD_base⟩ hD_sub_kw58 hΩ
          hΩ_sub_cut m (kw58MixedPlus_differentiableOn 2 0 1 hR)
          (fun _ hV => (kw58Domain3_funcs_ne_zero hV hR).2.2.2.2.2.2.1) W' hW',
        subtuple_pullback_ne_zero_of_subset hD_open ⟨_, hD_base⟩ hD_sub_kw58 hΩ
          hΩ_sub_cut m (kw58MixedMinus_differentiableOn 2 0 1 hR)
          (fun _ hV => (kw58Domain3_funcs_ne_zero hV hR).2.2.2.2.2.2.2) W' hW'⟩
    have hbase_kw : subtupleInv4 m (invariantMap4 zNonPlanar4) ∈ kw58Domain3 :=
      Set.mem_iInter.mp (hD_sub_kw58 hD_base) m
    have hcc : kw58Domain3 =
        connectedComponentIn kw58SafeOpenSet3 (subtupleInv4 m (invariantMap4 zNonPlanar4)) :=
      connectedComponentIn_eq hbase_kw
    rw [hcc]
    exact (hΩ.2.1.isPreconnected.image (subtupleInv4 m)
        (continuous_subtupleInv4 m).continuousOn).subset_connectedComponentIn
      ⟨invariantMap4 zNonPlanar4, hΩ.2.2.1 hD_base, rfl⟩ himg_safe ⟨W, hW, rfl⟩
  have hΩ_safe : Ω ⊆ kw4SafeOpenSet4 := fun W hW =>
    ⟨Set.mem_iInter.mpr fun m => hΩ_sub_kw58 m W hW,
      holomorphicExtensionC_ne_zero_of_ne_zero hD_open ⟨_, hD_base⟩ hΩ
        (differentiableOn_barrierP4.mono hΩ_cut) (fun _ hV => (hD_sub hV).2) W hW⟩
  exact hΩ.2.1.isPreconnected.subset_connectedComponentIn (hΩ.2.2.1 hD_base) hΩ_safe

theorem isDomainOfHolomorphyC_kw4OuterDomain4 : IsDomainOfHolomorphyC kw4OuterDomain4 :=
  ⟨isOpen_kw4OuterDomain4, isConnected_kw4OuterDomain4, fun _ hΩ =>
    Set.Subset.antisymm
      (holomorphicExtensionC_subset_kw4OuterDomain4_of_subset isOpen_kw4OuterDomain4
        (mem_connectedComponentIn
          (invariantPermutedTube4_subset_kw4SafeOpenSet4
            zNonPlanar4_inv_mem_invariantPermutedTube4))
        (connectedComponentIn_subset kw4SafeOpenSet4 (invariantMap4 zNonPlanar4)) hΩ)
      hΩ.2.2.1⟩

theorem holomorphicExtensionC_subset_kw4OuterDomain4 {Ω : Set (Fin 6 → ℂ)}
    (hΩ : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω) :
    Ω ⊆ kw4OuterDomain4 :=
  holomorphicExtensionC_subset_kw4OuterDomain4_of_subset isOpen_invariantPermutedTube4
    zNonPlanar4_inv_mem_invariantPermutedTube4 invariantPermutedTube4_subset_kw4SafeOpenSet4 hΩ

private lemma riemannExtension_four_subtuple_pullback_ne_zero
    (E : RiemannHolomorphicExtension (permutedExtendedTube 4))
    (m : Fin 4) {P : (Fin 3 → ℂ) → ℂ}
    (hP_diff : DifferentiableOn ℂ P invariantCutDomain3)
    (hP_ne : ∀ V ∈ invariantPermutedTube3, P V ≠ 0) :
    ∀ p : E.domain.carrier, P (subtupleInv4 m (invariantMap4 (E.domain.proj p))) ≠ 0 :=
  riemannExtension_four_pullback_ne_zero E
    (hP_diff.comp (differentiable_subtupleInv4 m).differentiableOn
      fun _ hW => subtupleInv4_mem_invariantCutDomain3 hW m)
    (fun _ hV => hP_ne _ (invariantPermutedTube4_subset_threeSubtupleInv4 hV m))

theorem riemannExtension_four_mem_kw4OuterDomain4
    (E : RiemannHolomorphicExtension (permutedExtendedTube 4)) (p : E.domain.carrier) :
    invariantMap4 (E.domain.proj p) ∈ kw4OuterDomain4 := by
  let := E.domain.top
  let := E.domain.conn
  let ψ : E.domain.carrier → Fin 6 → ℂ := fun q => invariantMap4 (E.domain.proj q)
  have hψ_cont : Continuous ψ :=
    continuous_invariantMap4.comp E.domain.isLocalHomeomorph.continuous
  have hψ_cut : ∀ q : E.domain.carrier, ψ q ∈ invariantCutDomain4 := fun q =>
    (mem_pairwiseCutDomain_four_iff _).mp (riemannExtension_four_proj_mem_pairwiseCutDomain E q)
  have hψ_kw58 : ∀ m : Fin 4, ∀ q : E.domain.carrier, subtupleInv4 m (ψ q) ∈ kw58Domain3 := by
    intro m q
    let ψm : E.domain.carrier → Fin 3 → ℂ := fun r => subtupleInv4 m (ψ r)
    have hψm_cont : Continuous ψm := (continuous_subtupleInv4 m).comp hψ_cont
    have hψm_safe : ψm '' Set.univ ⊆ kw58SafeOpenSet3 := by
      rintro _ ⟨r, _, rfl⟩
      refine ⟨subtupleInv4_mem_invariantCutDomain3 (hψ_cut r) m, fun R hR => ?_⟩
      · exact ⟨riemannExtension_four_subtuple_pullback_ne_zero E m
            (kw58FPrimePlus_differentiableOn hR)
            (fun _ hV => kw58FPrimePlus_ne_zero_of_mem_invariantPermutedTube3 hR hV) r,
          riemannExtension_four_subtuple_pullback_ne_zero E m
            (kw58FPrimeMinus_differentiableOn hR)
            (fun _ hV => kw58FPrimeMinus_ne_zero_of_mem_invariantPermutedTube3 hR hV) r,
          riemannExtension_four_subtuple_pullback_ne_zero E m
            (kw58MixedPlus_differentiableOn 0 1 2 hR)
            (fun _ hV => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
              (by decide) (by decide) (by decide) hR hV) r,
          riemannExtension_four_subtuple_pullback_ne_zero E m
            (kw58MixedMinus_differentiableOn 0 1 2 hR)
            (fun _ hV => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
              (by decide) (by decide) (by decide) hR hV) r,
          riemannExtension_four_subtuple_pullback_ne_zero E m
            (kw58MixedPlus_differentiableOn 1 2 0 hR)
            (fun _ hV => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
              (by decide) (by decide) (by decide) hR hV) r,
          riemannExtension_four_subtuple_pullback_ne_zero E m
            (kw58MixedMinus_differentiableOn 1 2 0 hR)
            (fun _ hV => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
              (by decide) (by decide) (by decide) hR hV) r,
          riemannExtension_four_subtuple_pullback_ne_zero E m
            (kw58MixedPlus_differentiableOn 2 0 1 hR)
            (fun _ hV => kw58MixedPlus_ne_zero_of_mem_invariantPermutedTube3
              (by decide) (by decide) (by decide) hR hV) r,
          riemannExtension_four_subtuple_pullback_ne_zero E m
            (kw58MixedMinus_differentiableOn 2 0 1 hR)
            (fun _ hV => kw58MixedMinus_ne_zero_of_mem_invariantPermutedTube3
              (by decide) (by decide) (by decide) hR hV) r⟩
    let z₀ : permutedExtendedTube 4 :=
      ⟨zNonPlanar4, extended_tube_subset_permutedExtendedTube 4 zNonPlanar4_mem_extendedTube4⟩
    have hbase_kw : ψm (E.embed z₀) ∈ kw58Domain3 := by
      dsimp [ψm, ψ]
      rw [E.proj_embed z₀]
      exact invariantPermutedTube3_subset_kw58Domain3
        (invariantPermutedTube4_subset_threeSubtupleInv4
          zNonPlanar4_inv_mem_invariantPermutedTube4 m)
    have hcc : kw58Domain3 = connectedComponentIn kw58SafeOpenSet3 (ψm (E.embed z₀)) :=
      connectedComponentIn_eq hbase_kw
    rw [hcc]
    exact (isPreconnected_univ.image ψm hψm_cont.continuousOn).subset_connectedComponentIn
      ⟨E.embed z₀, Set.mem_univ _, rfl⟩ hψm_safe ⟨q, Set.mem_univ q, rfl⟩
  have hψ_safe : ψ '' Set.univ ⊆ kw4SafeOpenSet4 := by
    rintro _ ⟨q, _, rfl⟩
    exact ⟨Set.mem_iInter.mpr fun m => hψ_kw58 m q, riemannExtension_four_barrierP4_ne_zero E q⟩
  have hbase_mem : invariantMap4 zNonPlanar4 ∈ ψ '' Set.univ := by
    let z₀ : permutedExtendedTube 4 :=
      ⟨zNonPlanar4, extended_tube_subset_permutedExtendedTube 4 zNonPlanar4_mem_extendedTube4⟩
    refine ⟨E.embed z₀, Set.mem_univ _, ?_⟩
    dsimp [ψ]
    rw [E.proj_embed z₀]
  exact (isPreconnected_univ.image ψ hψ_cont.continuousOn).subset_connectedComponentIn
    hbase_mem hψ_safe ⟨p, Set.mem_univ p, rfl⟩

theorem kw4OuterDomain4_ssubset_subtuple_kw58 :
    kw4OuterDomain4 ⊂ (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) := by
  refine ⟨kw4OuterDomain4_subset_subtuple_kw58, fun hsub => ?_⟩
  have hmem : WStar4_genuine ∈ kw4OuterDomain4 :=
    hsub (Set.mem_iInter.mpr WStar4_genuine_subtuple_mem_kw58Domain3)
  have hsafe := connectedComponentIn_subset kw4SafeOpenSet4 (invariantMap4 zNonPlanar4) hmem
  exact hsafe.2 barrierP4_WStar4_genuine_eq_zero

def tetThreeQuarterPi4 : Fin 6 → ℂ :=
  fun _ => -Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)

theorem tetThreeQuarterPi4_mem_kw4OuterDomain4 :
    tetThreeQuarterPi4 ∈ kw4OuterDomain4 := by
  let γ : ℝ → Fin 6 → ℂ := fun θ _ => -Complex.exp ((θ : ℂ) * Complex.I)
  have hγ_cont : Continuous γ := continuous_pi fun _ =>
    (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const)).neg
  have hγ0 : γ 0 = symOppNeg4 1 := by
    ext k
    fin_cases k <;> simp [γ, symOppNeg4]
  have hγ0_mem : γ 0 ∈ kw4OuterDomain4 := by
    rw [hγ0]
    exact invariantPermutedTube4_subset_kw4OuterDomain4
      (symOppNeg4_mem_invariantPermutedTube4_of_lt (by norm_num) (by norm_num))
  have hγ_safe : γ '' Set.Icc 0 (3 * Real.pi / 4) ⊆ kw4SafeOpenSet4 := by
    rintro _ ⟨θ, hθ, rfl⟩
    have hθ0 : 0 ≤ θ := hθ.1
    have hθ_hi : θ ≤ 3 * Real.pi / 4 := hθ.2
    have hθ_56 : θ < 5 * Real.pi / 6 := by linarith [Real.pi_pos]
    have hθ_pi : θ < Real.pi := by linarith [Real.pi_pos]
    have hkw_sub : ∀ m : Fin 4, subtupleInv4 m (γ θ) ∈ kw58Domain3 := fun m => by
      have heq : subtupleInv4 m (γ θ) =
          fun _ : Fin 3 => -(((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        fin_cases m <;>
        · ext k
          fin_cases k <;> simp [subtupleInv4, γ]
      rw [heq]
      exact (m2_track4_exactKW58Outer.2.2.2.2.2.2.1 1 one_pos θ hθ0 hθ_pi).mpr hθ_56
    have hbar_ne : barrierP4 (γ θ) ≠ 0 := by
      have hlog_eq : ∀ k : Fin 6, Complex.log (-γ θ k) = (θ : ℂ) * Complex.I := fun k => by
        have hneg : -γ θ k = Complex.exp ((θ : ℂ) * Complex.I) := by simp [γ]
        rw [hneg]
        apply Complex.log_exp
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_zero, add_zero, mul_one]
          linarith [Real.pi_pos]
        · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_zero, add_zero, mul_one]
          exact hθ_pi.le
      have hbar_eq : barrierP4 (γ θ) = ((cStar4 - 6 * θ ^ 2 : ℝ) : ℂ) := by
        dsimp [barrierP4]
        simp only [hlog_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hisq : Complex.I ^ 2 = -1 := Complex.I_sq
        push_cast
        calc (6 : ℂ) * ((θ : ℂ) * Complex.I) ^ 2 + (cStar4 : ℂ)
            = (6 : ℂ) * (θ : ℂ) ^ 2 * Complex.I ^ 2 + (cStar4 : ℂ) := by ring
          _ = (cStar4 : ℂ) - 6 * (θ : ℂ) ^ 2 := by rw [hisq]; ring
      rw [hbar_eq, ne_eq, Complex.ofReal_eq_zero]
      have hθ_sq : 6 * θ ^ 2 ≤ 27 / 8 * Real.pi ^ 2 := by
        have h1 : θ ^ 2 ≤ (3 * Real.pi / 4) ^ 2 := sq_le_sq' (by linarith) hθ_hi
        linarith
      have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hlog4_sq : Real.log 4 ^ 2 < (2 * (0.6931471808 : ℝ)) ^ 2 := by
        nlinarith [log4_lt_bound]
      have hpi_sq : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by
        nlinarith [Real.pi_gt_d4, Real.pi_pos]
      have hpos : 0 < cStar4 - 6 * θ ^ 2 := by
        dsimp [cStar4, thetaStar4]
        have hfac : 6 * (999 / 1000 * Real.pi) ^ 2 - 27 / 8 * Real.pi ^ 2 =
            (6 * (999 / 1000 : ℝ) ^ 2 - 27 / 8) * Real.pi ^ 2 := by ring
        nlinarith [hfac, hpi_sq, hlog4_sq, hθ_sq]
      exact hpos.ne'
    exact ⟨Set.mem_iInter.mpr hkw_sub, hbar_ne⟩
  have hcc : kw4OuterDomain4 = connectedComponentIn kw4SafeOpenSet4 (γ 0) :=
    connectedComponentIn_eq hγ0_mem
  have himg_pre : IsPreconnected (γ '' Set.Icc 0 (3 * Real.pi / 4)) :=
    isPreconnected_Icc.image γ hγ_cont.continuousOn
  have hmem_img : tetThreeQuarterPi4 ∈ γ '' Set.Icc 0 (3 * Real.pi / 4) :=
    ⟨3 * Real.pi / 4, ⟨by linarith [Real.pi_pos], le_rfl⟩, rfl⟩
  rw [hcc]
  exact himg_pre.subset_connectedComponentIn
    ⟨0, ⟨le_rfl, by linarith [Real.pi_pos]⟩, rfl⟩ hγ_safe hmem_img

theorem m4_track4A_obstruction_and_outer :
    IsDomainOfHolomorphyC kw4OuterDomain4 ∧
    invariantPermutedTube4 ⊆ kw4OuterDomain4 ∧
    kw4OuterDomain4 ⊂ (⋂ m : Fin 4, subtupleInv4 m ⁻¹' kw58Domain3) ∧
    kw4OuterDomain4 ⊆ invariantCutDomain4 ∧
    (∀ (π : Equiv.Perm (Fin 4)), ∀ W ∈ kw4OuterDomain4, permInv4 π W ∈ kw4OuterDomain4) ∧
    (∀ W ∈ kw4OuterDomain4, conjInv4 W ∈ kw4OuterDomain4) ∧
    (∀ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω → Ω ⊆ kw4OuterDomain4) ∧
    (∀ E : RiemannHolomorphicExtension (permutedExtendedTube 4),
      ∀ p : E.domain.carrier, invariantMap4 (E.domain.proj p) ∈ kw4OuterDomain4) ∧
    tetThreeQuarterPi4 ∈ kw4OuterDomain4 ∧
    (WStar4_genuine ∈ invariantCutDomain4 ∧
      WStar4_genuine ∈ threeSubtupleInv4 ∧
      (∀ m : Fin 4, subtupleInv4 m WStar4_genuine ∈ kw58Domain3) ∧
      gramDet4 WStar4_genuine ≠ 0 ∧
      (∀ Ω : Set (Fin 6 → ℂ),
        IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω → WStar4_genuine ∉ Ω) ∧
      (∀ E : RiemannHolomorphicExtension (permutedExtendedTube 4),
        ∀ p : E.domain.carrier, barrierP4 (invariantMap4 (E.domain.proj p)) ≠ 0)) :=
  ⟨isDomainOfHolomorphyC_kw4OuterDomain4,
    invariantPermutedTube4_subset_kw4OuterDomain4,
    kw4OuterDomain4_ssubset_subtuple_kw58,
    kw4OuterDomain4_subset_invariantCutDomain4,
    fun π _ hW => kw4OuterDomain4_perm_invariant π hW,
    fun _ hW => kw4OuterDomain4_conj_invariant hW,
    fun _ hΩ => holomorphicExtensionC_subset_kw4OuterDomain4 hΩ,
    fun E p => riemannExtension_four_mem_kw4OuterDomain4 E p,
    tetThreeQuarterPi4_mem_kw4OuterDomain4,
    ⟨WStar4_genuine_mem_invariantCutDomain4,
      WStar4_genuine_mem_threeSubtupleInv4,
      WStar4_genuine_subtuple_mem_kw58Domain3,
      gramDet4_WStar4_genuine_ne_zero,
      fun _ hΩ => WStar4_genuine_notMem_holomorphicExtensionC hΩ,
      fun E p => riemannExtension_four_barrierP4_ne_zero E p⟩⟩

end

end QFT
