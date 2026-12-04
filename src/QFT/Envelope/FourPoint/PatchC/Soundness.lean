import QFT.Envelope.FourPoint.PatchB
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.FourPoint.PatchC.Certificates

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Filter Complex Matrix
namespace QFT
noncomputable section

def m8_theta : ℝ := 11 * Real.pi / 50

lemma m8_theta_eq : (22 * Real.pi / 100 : ℝ) = m8_theta := by
  dsimp [m8_theta]; ring

def m8_p0 (u : ℂ) : ℂ :=
  zqValC m8_c10_Z * u + zqValC m8_c20_Z * u ^ 2 + zqValC m8_c30_Z * u ^ 3

def m8_p1 (u : ℂ) : ℂ :=
  zqValC m8_c11_Z * u + zqValC m8_c21_Z * u ^ 2 + zqValC m8_c31_Z * u ^ 3

def m8_gammaC (W : Fin 6 → ℂ) (u : ℂ) : Fin 6 → ℂ :=
  fun k => if k = 1 ∨ k = 5 then Complex.exp (m8_p1 u) * W k else Complex.exp (m8_p0 u) * W k

lemma m8_gammaC_zero (W : Fin 6 → ℂ) : m8_gammaC W 0 = W := by
  ext k
  by_cases hk : k = 1 ∨ k = 5 <;> simp [m8_gammaC, m8_p0, m8_p1, hk]

lemma m8_gammaC_smul (a : ℂ) (W : Fin 6 → ℂ) (u : ℂ) :
    m8_gammaC (a • W) u = a • m8_gammaC W u := by
  ext k
  by_cases hk : k = 1 ∨ k = 5 <;> simp [m8_gammaC, hk] <;> ring

lemma m8_neg_exp_quad_err {p_c dp_c d w_q δrem : ℂ}
    {m_p m_dp r dw_q rem : ℝ}
    (hm_p_nn : 0 ≤ m_p) (hm_p1 : m_p ≤ 1) (hp_norm : ‖p_c‖ ≤ m_p)
    (hm_dp_nn : 0 ≤ m_dp) (hdp_norm : ‖dp_c‖ ≤ m_dp)
    (_hr_nn : 0 ≤ r) (hd_norm : ‖d‖ ≤ r)
    (hrem_nn : 0 ≤ rem) (hδrem : ‖δrem‖ ≤ rem * r ^ 2)
    (hdw_nn : 0 ≤ dw_q) (hdw : ‖-m7_expT4 p_c - w_q‖ ≤ dw_q)
    (hB1 : m_dp * r + rem * r ^ 2 ≤ 1) :
    let dexp := m_p ^ 5 / 100
    let B := m_dp * r + rem * r ^ 2
    let E := ‖w_q‖ + dw_q + dexp
    let Δp := dp_c * d + δrem
    ‖-(Complex.exp (p_c + Δp)) - (w_q + w_q * dp_c * d)‖ ≤
      (dw_q + dexp) * (1 + m_dp * r) + E * (rem * r ^ 2 + (3 / 4 : ℝ) * B ^ 2) := by
  intro dexp B E Δp
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hΔp_norm : ‖Δp‖ ≤ B := by
    calc ‖dp_c * d + δrem‖
        ≤ ‖dp_c * d‖ + ‖δrem‖ := norm_add_le _ _
      _ = ‖dp_c‖ * ‖d‖ + ‖δrem‖ := by rw [norm_mul]
      _ ≤ m_dp * r + rem * r ^ 2 :=
          add_le_add (mul_le_mul hdp_norm hd_norm (norm_nonneg d) hm_dp_nn) hδrem
  have hrem_c : ‖-(Complex.exp p_c) - w_q‖ ≤ dw_q + dexp := by
    rw [show -(Complex.exp p_c) - w_q = -(Complex.exp p_c - m7_expT4 p_c) + (-m7_expT4 p_c -
      w_q) by ring]
    calc ‖-(Complex.exp p_c - m7_expT4 p_c) + (-m7_expT4 p_c - w_q)‖
        ≤ ‖-(Complex.exp p_c - m7_expT4 p_c)‖ + ‖-m7_expT4 p_c - w_q‖ := norm_add_le _ _
      _ = ‖Complex.exp p_c - m7_expT4 p_c‖ + ‖-m7_expT4 p_c - w_q‖ := by rw [norm_neg]
      _ ≤ dexp + dw_q := add_le_add (m7_exp_sub_expT4_bound hm_p_nn hm_p1 hp_norm) hdw
      _ = dw_q + dexp := add_comm _ _
  have hE_ge : ‖Complex.exp p_c‖ ≤ E := by
    have heq : Complex.exp p_c = -w_q - (-(Complex.exp p_c) - w_q) := by ring
    calc ‖Complex.exp p_c‖ = ‖-w_q - (-(Complex.exp p_c) - w_q)‖ := by conv_lhs => rw [heq]
      _ ≤ ‖-w_q‖ + ‖-(Complex.exp p_c) - w_q‖ := norm_sub_le _ _
      _ = ‖w_q‖ + ‖-(Complex.exp p_c) - w_q‖ := by rw [norm_neg]
      _ ≤ ‖w_q‖ + (dw_q + dexp) := by linarith [hrem_c]
      _ = E := by ring
  have hexpΔ : ‖Complex.exp Δp - (1 + dp_c * d)‖ ≤ rem * r ^ 2 + (3 / 4 : ℝ) * B ^ 2 := by
    rw [show Complex.exp Δp - (1 + dp_c * d) =
      (Complex.exp Δp - (1 + Δp)) + δrem by dsimp [Δp]; ring]
    calc ‖(Complex.exp Δp - (1 + Δp)) + δrem‖
        ≤ ‖Complex.exp Δp - (1 + Δp)‖ + ‖δrem‖ := norm_add_le _ _
      _ ≤ (3 / 4 : ℝ) * B ^ 2 + rem * r ^ 2 :=
          add_le_add (m7_exp_sub_one_sub_bound hB_nn hB1 hΔp_norm) hδrem
      _ = rem * r ^ 2 + (3 / 4 : ℝ) * B ^ 2 := add_comm _ _
  have h1dp : ‖1 + dp_c * d‖ ≤ 1 + m_dp * r := by
    calc ‖1 + dp_c * d‖ ≤ ‖(1 : ℂ)‖ + ‖dp_c * d‖ := norm_add_le _ _
      _ = 1 + ‖dp_c‖ * ‖d‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + m_dp * r := by
          have := mul_le_mul hdp_norm hd_norm (norm_nonneg d) hm_dp_nn
          linarith
  have hsplit : -(Complex.exp (p_c + Δp)) - (w_q + w_q * dp_c * d) =
      (-(Complex.exp p_c) - w_q) * (1 + dp_c * d) - Complex.exp p_c * (Complex.exp Δp - (1 +
        dp_c * d)) := by
    rw [Complex.exp_add]; ring
  rw [hsplit]
  calc ‖(-(Complex.exp p_c) - w_q) * (1 + dp_c * d) - Complex.exp p_c * (Complex.exp Δp - (1 +
    dp_c * d))‖
      ≤ ‖(-(Complex.exp p_c) - w_q) * (1 + dp_c * d)‖ + ‖Complex.exp p_c * (Complex.exp Δp - (1 +
        dp_c * d))‖ :=
        norm_sub_le _ _
    _ = ‖-(Complex.exp p_c) - w_q‖ * ‖1 + dp_c * d‖ + ‖Complex.exp p_c‖ * ‖Complex.exp Δp - (1 +
      dp_c * d)‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ (dw_q + dexp) * (1 + m_dp * r) + E * (rem * r ^ 2 + (3 / 4 : ℝ) * B ^ 2) := by
        refine add_le_add
          (mul_le_mul hrem_c h1dp (norm_nonneg _) (by positivity))
          (mul_le_mul hE_ge hexpΔ (norm_nonneg _) (by linarith [norm_nonneg (Complex.exp p_c)]))

private lemma m8_eb_approx :
    ‖Complex.exp (((11 * Real.pi / 100 : ℝ) : ℂ) * Complex.I) - zqValC m8_eb_Z‖ ≤
      zqValR m8_eps_eb_Z := by
  let xq : ℝ := 3455752 / 10000000
  let t : ℝ := 11 * Real.pi / 100
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have htx_abs : |t - xq| ≤ (1 / 10000000 : ℝ) := by
    rw [abs_le]
    dsimp [t, xq]
    constructor <;> linarith
  have hxq_le1 : ‖((xq : ℝ) : ℂ) * Complex.I‖ ≤ (35 / 100 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    dsimp [xq]; norm_num
  have hdt_le1 : ‖(((t - xq : ℝ) : ℂ) * Complex.I)‖ ≤ (1 / 10000000 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
    exact htx_abs
  have hdiff_t_x : ‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((xq : ℂ) * Complex.I)‖ ≤
      (2 / 10000000 : ℝ) := by
    have heq : Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((xq : ℂ) * Complex.I) =
        Complex.exp ((xq : ℂ) * Complex.I) * (Complex.exp (((t - xq : ℝ) : ℂ) * Complex.I) - 1) :=
          by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 1; congr 1; push_cast; ring
    rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 : ‖(((t - xq : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := hdt_le1.trans (by norm_num)
    have hb := Complex.exp_bound h1 (n := 1) (by decide)
    have hsum : (∑ m ∈ Finset.range 1,
      (((t - xq : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) = 1 := by
      simp
    have hconst : ((Nat.succ 1 : ℝ) * ((Nat.factorial 1 : ℝ) * ((1 : ℕ) : ℝ))⁻¹) = (2 : ℝ) := by
      norm_num [Nat.factorial]
    rw [hsum, hconst, pow_one] at hb
    exact hb.trans (by linarith [hdt_le1])
  let poly5 := ∑ m ∈ Finset.range 6, (((xq : ℝ) : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
  have hpoly_bound : ‖Complex.exp ((xq : ℂ) * Complex.I) - poly5‖ ≤ (1 / 100000 : ℝ) := by
    have h1 : ‖((xq : ℝ) : ℂ) * Complex.I‖ ≤ 1 := hxq_le1.trans (by norm_num)
    have hb := Complex.exp_bound h1 (n := 6) (by decide)
    have hconst : ((Nat.succ 6 : ℝ) * ((Nat.factorial 6 : ℝ) * ((6 : ℕ) : ℝ))⁻¹) = (7 / 4320 :
      ℝ) := by
      norm_num [Nat.factorial]
    rw [hconst] at hb
    have hpow : ‖((xq : ℝ) : ℂ) * Complex.I‖ ^ 6 ≤ (35 / 100 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (norm_nonneg _) hxq_le1 6
    have hnum : (35 / 100 : ℝ) ^ 6 * (7 / 4320 : ℝ) ≤ (1 / 100000 : ℝ) := by norm_num
    have hle : ‖((xq : ℝ) : ℂ) * Complex.I‖ ^ 6 * (7 / 4320 : ℝ) ≤ (35 / 100 : ℝ) ^ 6 *
      (7 / 4320 : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (by norm_num)
    dsimp only [poly5]
    exact hb.trans (hle.trans hnum)
  have hpoly_rat : ‖poly5 - zqValC m8_eb_Z‖ ≤ (1 / 100000 : ℝ) := by
    have hpoly_simp : poly5 =
        ((1 - xq ^ 2 / 2 + xq ^ 4 / 24 : ℝ) : ℂ) +
        ((xq - xq ^ 3 / 6 + xq ^ 5 / 120 : ℝ) : ℂ) * Complex.I := by
      dsimp [poly5]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial]
      apply Complex.ext <;> simp [pow_succ] <;> ring
    have hsq : ‖poly5 - zqValC m8_eb_Z‖ ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hpoly_simp]
      dsimp [m8_eb_Z, zqValC, zqValR, xq]
      rw [Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (poly5 - zqValC m8_eb_Z)]
  have hval : zqValR m8_eps_eb_Z = (1 / 10000 : ℝ) := by norm_num [m8_eps_eb_Z, zqValR]
  rw [hval]
  calc ‖Complex.exp ((t : ℂ) * Complex.I) - zqValC m8_eb_Z‖
      = ‖(Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((xq : ℂ) * Complex.I)) +
          ((Complex.exp ((xq : ℂ) * Complex.I) - poly5) + (poly5 - zqValC m8_eb_Z))‖ := by
          congr 1; ring
    _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((xq : ℂ) * Complex.I)‖ +
          ‖(Complex.exp ((xq : ℂ) * Complex.I) - poly5) + (poly5 - zqValC m8_eb_Z)‖ :=
        norm_add_le _ _
    _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((xq : ℂ) * Complex.I)‖ +
          (‖Complex.exp ((xq : ℂ) * Complex.I) - poly5‖ + ‖poly5 - zqValC m8_eb_Z‖) := by
        linarith [norm_add_le (Complex.exp ((xq : ℂ) * Complex.I) - poly5) (poly5 - zqValC m8_eb_Z)]
    _ ≤ (2 / 10000000 : ℝ) + ((1 / 100000 : ℝ) + (1 / 100000 : ℝ)) := by
        linarith [hdiff_t_x, hpoly_bound, hpoly_rat]
    _ ≤ (1 / 10000 : ℝ) := by norm_num

private lemma m8_t_cone_interp {t : ℝ} (ht0 : 0 ≤ t) (htB : t ≤ 11 * Real.pi / 50) :
    let tB := 11 * Real.pi / 50
    let α := Real.sin ((tB - t) / 2) / Real.sin (tB / 2)
    let β := Real.sin (t / 2) / Real.sin (tB / 2)
    0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
    Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) =
      ((α : ℝ) : ℂ) * 1 + ((β : ℝ) : ℂ) * Complex.exp (((tB / 2 : ℝ) : ℂ) * Complex.I) := by
  intro tB α β
  have htB_pos : 0 < tB / 2 := by dsimp [tB]; positivity
  have htB_lt_pi : tB / 2 < Real.pi := by dsimp [tB]; linarith [Real.pi_pos]
  have hsin_tB : 0 < Real.sin (tB / 2) := Real.sin_pos_of_pos_of_lt_pi htB_pos htB_lt_pi
  have hα : 0 ≤ α :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [tB]; linarith)
      (by dsimp [tB]; linarith [Real.pi_pos])) hsin_tB.le
  have hβ : 0 ≤ β :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_pos, htB])) hsin_tB.le
  have hsum : 0 < α + β := by
    by_cases htzero : t = 0
    · have h1 : α = 1 := by dsimp [α]; rw [htzero, sub_zero, div_self hsin_tB.ne']
      linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htzero)
      have hβ_pos : 0 < β :=
        div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (by dsimp [tB] at *; linarith [Real.pi_pos])) hsin_tB
      linarith
  refine ⟨hα, hβ, hsum, ?_⟩
  apply Complex.ext
  · simp only [Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_one, Complex.exp_ofReal_mul_I_im]
    dsimp [α, β]
    field_simp [hsin_tB.ne']
    have hsin_eq := Real.sin_sub (tB / 2) (t / 2)
    have h1 : (tB - t) / 2 = tB / 2 - t / 2 := by ring
    rw [h1, hsin_eq]
    ring
  · simp only [Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_zero, add_zero, zero_mul,
      zero_add, Complex.exp_ofReal_mul_I_re]
    dsimp [β]
    field_simp [hsin_tB.ne']

private def m8_dp0Z (uc : ZQ2) : ZQ2 :=
  zqAdd m8_c10_Z (zqAdd (zqScale (2, 1) (zqMul m8_c20_Z uc)) (zqScale (3,
    1) (zqMul m8_c30_Z (zqMul uc uc))))

private def m8_dp1Z (uc : ZQ2) : ZQ2 :=
  zqAdd m8_c11_Z (zqAdd (zqScale (2, 1) (zqMul m8_c21_Z uc)) (zqScale (3,
    1) (zqMul m8_c31_Z (zqMul uc uc))))

lemma m8_ew_bound {m_p m_dp r_q dw m_w rem ew : ZQ}
    (hm_p : qpos m_p = true) (hm_dp : qpos m_dp = true) (hr_q : qpos r_q = true)
    (hdw : qpos dw = true) (hm_w : qpos m_w = true) (hrem : qpos rem = true) (hew : qpos ew = true)
    (hchk : qle (qadd (qmul (qadd dw (qmul (1, 100) (qpow5 m_p))) (qadd (1, 1) (qmul m_dp r_q)))
        (qmul (qadd m_w (qadd dw (qmul (1, 100) (qpow5 m_p))))
          (qadd (qmul rem (qsq r_q))
            (qmul (3, 4) (qsq (qadd (qmul m_dp r_q) (qmul rem (qsq r_q)))))))) ew = true) :
    (zqValR dw + 1 / 100 * zqValR m_p ^ 5) * (1 + zqValR m_dp * zqValR r_q) +
      (zqValR m_w + (zqValR dw + 1 / 100 * zqValR m_p ^ 5)) *
        (zqValR rem * zqValR r_q ^ 2 +
          3 / 4 * (zqValR m_dp * zqValR r_q + zqValR rem * zqValR r_q ^ 2) ^ 2) ≤ zqValR ew := by
  have h1_100p : qpos (1, 100) = true := by decide
  have h1_1p : qpos (1, 1) = true := by decide
  have h3_4p : qpos (3, 4) = true := by decide
  let dexp := qmul (1, 100) (qpow5 m_p)
  let t1 := qadd dw dexp
  let t2 := qadd (1, 1) (qmul m_dp r_q)
  let tE := qadd m_w t1
  let B := qadd (qmul m_dp r_q) (qmul rem (qsq r_q))
  let tR := qadd (qmul rem (qsq r_q)) (qmul (3, 4) (qsq B))
  have hdexp_p : qpos dexp = true := qmul_pos h1_100p (qpow5_pos hm_p)
  have ht1_p : qpos t1 = true := qadd_pos hdw hdexp_p
  have ht2_p : qpos t2 = true := qadd_pos h1_1p (qmul_pos hm_dp hr_q)
  have htE_p : qpos tE = true := qadd_pos hm_w ht1_p
  have hB_p : qpos B = true := qadd_pos (qmul_pos hm_dp hr_q) (qmul_pos hrem (qsq_pos hr_q))
  have htR_p : qpos tR = true :=
    qadd_pos (qmul_pos hrem (qsq_pos hr_q)) (qmul_pos h3_4p (qsq_pos hB_p))
  have hlhs_p : qpos (qadd (qmul t1 t2) (qmul tE tR)) = true :=
    qadd_pos (qmul_pos ht1_p ht2_p) (qmul_pos htE_p htR_p)
  have hle := qle_spec hlhs_p hew hchk
  have hdexp_v : zqValR dexp = 1 / 100 * zqValR m_p ^ 5 := by
    dsimp [dexp]; rw [qmul_spec, qpow5_spec]; simp [zqValR]
  have ht1_v : zqValR t1 = zqValR dw + 1 / 100 * zqValR m_p ^ 5 := by
    dsimp [t1]; rw [qadd_spec hdw hdexp_p, hdexp_v]
  have ht2_v : zqValR t2 = 1 + zqValR m_dp * zqValR r_q := by
    dsimp [t2]; rw [qadd_spec h1_1p (qmul_pos hm_dp hr_q), qmul_spec]; simp [zqValR]
  have htE_v : zqValR tE = zqValR m_w + (zqValR dw + 1 / 100 * zqValR m_p ^ 5) := by
    dsimp [tE]; rw [qadd_spec hm_w ht1_p, ht1_v]
  have hB_v : zqValR B = zqValR m_dp * zqValR r_q + zqValR rem * zqValR r_q ^ 2 := by
    dsimp [B]; rw [qadd_spec (qmul_pos hm_dp hr_q) (qmul_pos hrem (qsq_pos hr_q)),
      qmul_spec, qmul_spec, qsq_spec]
  have htR_v : zqValR tR = zqValR rem * zqValR r_q ^ 2 +
      3 / 4 * (zqValR m_dp * zqValR r_q + zqValR rem * zqValR r_q ^ 2) ^ 2 := by
    dsimp [tR]
    rw [qadd_spec (qmul_pos hrem (qsq_pos hr_q)) (qmul_pos h3_4p (qsq_pos hB_p)),
      qmul_spec, qsq_spec, qmul_spec, qsq_spec, hB_v]
    simp [zqValR]
  rw [qadd_spec (qmul_pos ht1_p ht2_p) (qmul_pos htE_p htR_p), qmul_spec, qmul_spec,
    ht1_v, ht2_v, htE_v, htR_v] at hle
  exact hle

private lemma m8_checkAlg_w_err {c : M7CertZ} (pd : M7PosData c)
    (hc_alg : m8_checkAlg c = true) (u : ℂ)
    (hx0 : zqValR c.x0 ≤ u.re) (hx1 : u.re ≤ zqValR c.x1)
    (hy0 : zqValR c.y0 ≤ u.im) (hy1 : u.im ≤ zqValR c.y1) :
    let d : ℂ := u - zqValC c.uc
    let w0_ex : ℂ := -Complex.exp (m8_p0 u)
    let w1_ex : ℂ := -Complex.exp (m8_p1 u)
    ‖d‖ ≤ zqValR c.r_q ∧
    (!![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]).det = 1 ∧
    zq2Pos (m8_dp0Z c.uc) ∧ zq2Pos (m8_dp1Z c.uc) ∧
    ‖zqValC (m8_dp0Z c.uc)‖ ≤ zqValR c.m_dp0 ∧
    ‖zqValC (m8_dp1Z c.uc)‖ ≤ zqValR c.m_dp1 ∧
    ‖w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC (m8_dp0Z c.uc) * d)‖ ≤ zqValR c.ew0 ∧
    ‖w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC (m8_dp1Z c.uc) * d)‖ ≤ zqValR c.ew1 ∧
    ‖w0_ex - zqValC c.w0‖ ≤ zqValR c.m_w0 * (zqValR c.m_dp0 * zqValR c.r_q) + zqValR c.ew0 ∧
    ‖w1_ex - zqValC c.w1‖ ≤ zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1 := by
  dsimp only [m8_checkAlg] at hc_alg
  simp only [Bool.and_eq_true, and_assoc] at hc_alg
  rcases hc_alg with ⟨
    hr_sq_le, hdet_chk,
    hp0_bd, hp1_bd, hdp0_bd, hdp1_bd,
    hB0_le1, hB1_le1,
    hdw0_bd, hdw1_bd, hmw0_bd, hmw1_bd,
    hew0_chk, hew1_chk, _⟩
  have h0_1p : qpos (0, 1) = true := by decide
  have h1_1p : qpos (1, 1) = true := by decide
  have h2_1p : qpos (2, 1) = true := by decide
  have h3_1p : qpos (3, 1) = true := by decide
  have h11_200p : qpos (11, 200) = true := by decide
  have h9_200p : qpos (9, 200) = true := by decide
  have hc0_1 : zqValR (0, 1) = 0 := by simp [zqValR]
  have hc1_1 : zqValR (1, 1) = 1 := by simp [zqValR]
  have hc11_200 : zqValR (11, 200) = 11 / 200 := by simp [zqValR]
  have hc9_200 : zqValR (9, 200) = 9 / 200 := by simp [zqValR]
  let d : ℂ := u - zqValC c.uc
  have hr_bd : ‖d‖ ≤ zqValR c.r_q := by
    let dx0 := qabs (qsub c.x0 c.uc.1)
    let dx1 := qabs (qsub c.x1 c.uc.1)
    let dy0 := qabs (qsub c.y0 c.uc.2)
    let dy1 := qabs (qsub c.y1 c.uc.2)
    let dx_abs := qmax dx0 dx1
    let dy_abs := qmax dy0 dy1
    have hdx0_p : qpos dx0 = true := qabs_pos (qsub_pos pd.hx0 pd.huc.1)
    have hdx1_p : qpos dx1 = true := qabs_pos (qsub_pos pd.hx1 pd.huc.1)
    have hdy0_p : qpos dy0 = true := qabs_pos (qsub_pos pd.hy0 pd.huc.2)
    have hdy1_p : qpos dy1 = true := qabs_pos (qsub_pos pd.hy1 pd.huc.2)
    have hdx_p : qpos dx_abs = true := qmax_pos hdx0_p hdx1_p
    have hdy_p : qpos dy_abs = true := qmax_pos hdy0_p hdy1_p
    have hle := qle_spec (qadd_pos (qsq_pos hdx_p) (qsq_pos hdy_p)) (qsq_pos pd.hr_q) hr_sq_le
    have hdx_v : zqValR dx_abs = max |zqValR c.x0 - zqValR c.uc.1| |zqValR c.x1 -
      zqValR c.uc.1| := by
      dsimp [dx_abs, dx0, dx1]
      rw [qmax_spec hdx0_p hdx1_p, qabs_spec (qsub_pos pd.hx0 pd.huc.1),
        qabs_spec (qsub_pos pd.hx1 pd.huc.1),
        qsub_spec pd.hx0 pd.huc.1, qsub_spec pd.hx1 pd.huc.1]
    have hdy_v : zqValR dy_abs = max |zqValR c.y0 - zqValR c.uc.2| |zqValR c.y1 -
      zqValR c.uc.2| := by
      dsimp [dy_abs, dy0, dy1]
      rw [qmax_spec hdy0_p hdy1_p, qabs_spec (qsub_pos pd.hy0 pd.huc.2),
        qabs_spec (qsub_pos pd.hy1 pd.huc.2),
        qsub_spec pd.hy0 pd.huc.2, qsub_spec pd.hy1 pd.huc.2]
    rw [qadd_spec (qsq_pos hdx_p) (qsq_pos hdy_p), qsq_spec, qsq_spec, qsq_spec, hdx_v,
      hdy_v] at hle
    have hdx_re : |d.re| ≤ max |zqValR c.x0 - zqValR c.uc.1| |zqValR c.x1 - zqValR c.uc.1| := by
      have hre : d.re = u.re - zqValR c.uc.1 := by dsimp [d]; simp [zqValC]
      rw [hre, abs_le]
      constructor
      · have hlo := le_max_left |zqValR c.x0 - zqValR c.uc.1| |zqValR c.x1 - zqValR c.uc.1|
        linarith [neg_abs_le (zqValR c.x0 - zqValR c.uc.1)]
      · have hhi := le_max_right |zqValR c.x0 - zqValR c.uc.1| |zqValR c.x1 - zqValR c.uc.1|
        linarith [le_abs_self (zqValR c.x1 - zqValR c.uc.1)]
    have hdy_im : |d.im| ≤ max |zqValR c.y0 - zqValR c.uc.2| |zqValR c.y1 - zqValR c.uc.2| := by
      have him : d.im = u.im - zqValR c.uc.2 := by dsimp [d]; simp [zqValC]
      rw [him, abs_le]
      constructor
      · have hlo := le_max_left |zqValR c.y0 - zqValR c.uc.2| |zqValR c.y1 - zqValR c.uc.2|
        linarith [neg_abs_le (zqValR c.y0 - zqValR c.uc.2)]
      · have hhi := le_max_right |zqValR c.y0 - zqValR c.uc.2| |zqValR c.y1 - zqValR c.uc.2|
        linarith [le_abs_self (zqValR c.y1 - zqValR c.uc.2)]
    have hnsq : ‖d‖ ^ 2 ≤ zqValR c.r_q ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hxsq := sq_le_sq' (by linarith [neg_abs_le d.re,
        hdx_re]) ((le_abs_self d.re).trans hdx_re)
      have hysq := sq_le_sq' (by linarith [neg_abs_le d.im,
        hdy_im]) ((le_abs_self d.im).trans hdy_im)
      nlinarith
    nlinarith [norm_nonneg d, pd.hr_q_pos]
  have hc10p : zq2Pos m8_c10_Z := ⟨by decide, by decide⟩
  have hc20p : zq2Pos m8_c20_Z := ⟨by decide, by decide⟩
  have hc30p : zq2Pos m8_c30_Z := ⟨by decide, by decide⟩
  have hc11p : zq2Pos m8_c11_Z := ⟨by decide, by decide⟩
  have hc21p : zq2Pos m8_c21_Z := ⟨by decide, by decide⟩
  have hc31p : zq2Pos m8_c31_Z := ⟨by decide, by decide⟩
  let uc2Z := zqMul c.uc c.uc
  let uc3Z := zqMul uc2Z c.uc
  have huc2p : zq2Pos uc2Z := zq2Mul_pos pd.huc pd.huc
  have huc3p : zq2Pos uc3Z := zq2Mul_pos huc2p pd.huc
  let p0Z := zqAdd (zqMul m8_c10_Z c.uc) (zqAdd (zqMul m8_c20_Z uc2Z) (zqMul m8_c30_Z uc3Z))
  let p1Z := zqAdd (zqMul m8_c11_Z c.uc) (zqAdd (zqMul m8_c21_Z uc2Z) (zqMul m8_c31_Z uc3Z))
  let dp0Z := m8_dp0Z c.uc
  let dp1Z := m8_dp1Z c.uc
  have hp0Z_p : zq2Pos p0Z := zq2Add_pos (zq2Mul_pos hc10p pd.huc)
    (zq2Add_pos (zq2Mul_pos hc20p huc2p) (zq2Mul_pos hc30p huc3p))
  have hp1Z_p : zq2Pos p1Z := zq2Add_pos (zq2Mul_pos hc11p pd.huc)
    (zq2Add_pos (zq2Mul_pos hc21p huc2p) (zq2Mul_pos hc31p huc3p))
  have hdp0Z_p : zq2Pos dp0Z := zq2Add_pos hc10p
    (zq2Add_pos (zq2Scale_pos h2_1p (zq2Mul_pos hc20p pd.huc)) (zq2Scale_pos h3_1p (zq2Mul_pos
      hc30p huc2p)))
  have hdp1Z_p : zq2Pos dp1Z := zq2Add_pos hc11p
    (zq2Add_pos (zq2Scale_pos h2_1p (zq2Mul_pos hc21p pd.huc)) (zq2Scale_pos h3_1p (zq2Mul_pos
      hc31p huc2p)))
  have hp0_val : zqValC p0Z = m8_p0 (zqValC c.uc) := by
    dsimp [p0Z, m8_p0, uc2Z, uc3Z]
    rw [zq2Add_val (zq2Mul_pos hc10p pd.huc) (zq2Add_pos (zq2Mul_pos hc20p huc2p) (zq2Mul_pos
      hc30p huc3p)),
      zq2Add_val (zq2Mul_pos hc20p huc2p) (zq2Mul_pos hc30p huc3p),
      zq2Mul_val hc10p pd.huc, zq2Mul_val hc20p huc2p, zq2Mul_val hc30p huc3p,
      zq2Mul_val huc2p pd.huc, zq2Mul_val pd.huc pd.huc]
    ring
  have hp1_val : zqValC p1Z = m8_p1 (zqValC c.uc) := by
    dsimp [p1Z, m8_p1, uc2Z, uc3Z]
    rw [zq2Add_val (zq2Mul_pos hc11p pd.huc) (zq2Add_pos (zq2Mul_pos hc21p huc2p) (zq2Mul_pos
      hc31p huc3p)),
      zq2Add_val (zq2Mul_pos hc21p huc2p) (zq2Mul_pos hc31p huc3p),
      zq2Mul_val hc11p pd.huc, zq2Mul_val hc21p huc2p, zq2Mul_val hc31p huc3p,
      zq2Mul_val huc2p pd.huc, zq2Mul_val pd.huc pd.huc]
    ring
  have hdp0_val_c : zqValC dp0Z =
      zqValC m8_c10_Z + 2 * zqValC m8_c20_Z * zqValC c.uc + 3 * zqValC m8_c30_Z *
        zqValC c.uc ^ 2 := by
    dsimp [dp0Z, m8_dp0Z, uc2Z]
    rw [zq2Add_val hc10p (zq2Add_pos (zq2Scale_pos h2_1p (zq2Mul_pos hc20p pd.huc))
          (zq2Scale_pos h3_1p (zq2Mul_pos hc30p huc2p))),
      zq2Add_val (zq2Scale_pos h2_1p (zq2Mul_pos hc20p pd.huc)) (zq2Scale_pos h3_1p (zq2Mul_pos
        hc30p huc2p)),
      zqScale_spec, zqScale_spec, zq2Mul_val hc20p pd.huc, zq2Mul_val hc30p huc2p,
        zq2Mul_val pd.huc pd.huc]
    have h2 : ((zqValR (2, 1) : ℝ) : ℂ) = 2 := by simp [zqValR]
    have h3 : ((zqValR (3, 1) : ℝ) : ℂ) = 3 := by simp [zqValR]
    rw [h2, h3]; ring
  have hdp1_val_c : zqValC dp1Z =
      zqValC m8_c11_Z + 2 * zqValC m8_c21_Z * zqValC c.uc + 3 * zqValC m8_c31_Z *
        zqValC c.uc ^ 2 := by
    dsimp [dp1Z, m8_dp1Z, uc2Z]
    rw [zq2Add_val hc11p (zq2Add_pos (zq2Scale_pos h2_1p (zq2Mul_pos hc21p pd.huc))
          (zq2Scale_pos h3_1p (zq2Mul_pos hc31p huc2p))),
      zq2Add_val (zq2Scale_pos h2_1p (zq2Mul_pos hc21p pd.huc)) (zq2Scale_pos h3_1p (zq2Mul_pos
        hc31p huc2p)),
      zqScale_spec, zqScale_spec, zq2Mul_val hc21p pd.huc, zq2Mul_val hc31p huc2p,
        zq2Mul_val pd.huc pd.huc]
    have h2 : ((zqValR (2, 1) : ℝ) : ℂ) = 2 := by simp [zqValR]
    have h3 : ((zqValR (3, 1) : ℝ) : ℂ) = 3 := by simp [zqValR]
    rw [h2, h3]; ring
  let δrem0 : ℂ :=
    (zqValC m8_c20_Z + 3 * zqValC m8_c30_Z * zqValC c.uc) * d ^ 2 + zqValC m8_c30_Z * d ^ 3
  let δrem1 : ℂ :=
    (zqValC m8_c21_Z + 3 * zqValC m8_c31_Z * zqValC c.uc) * d ^ 2 + zqValC m8_c31_Z * d ^ 3
  have hdp0_eq : m8_p0 u = zqValC p0Z + (zqValC dp0Z * d + δrem0) := by
    have hu_eq : u = zqValC c.uc + d := by dsimp [d]; ring
    rw [hu_eq, hp0_val, hdp0_val_c]
    dsimp [m8_p0, δrem0]; ring
  have hdp1_eq : m8_p1 u = zqValC p1Z + (zqValC dp1Z * d + δrem1) := by
    have hu_eq : u = zqValC c.uc + d := by dsimp [d]; ring
    rw [hu_eq, hp1_val, hdp1_val_c]
    dsimp [m8_p1, δrem1]; ring
  let lin20Z := zqAdd m8_c20_Z (zqScale (3, 1) (zqMul m8_c30_Z c.uc))
  let lin21Z := zqAdd m8_c21_Z (zqScale (3, 1) (zqMul m8_c31_Z c.uc))
  have hlin20p : zq2Pos lin20Z := zq2Add_pos hc20p (zq2Scale_pos h3_1p (zq2Mul_pos hc30p pd.huc))
  have hlin21p : zq2Pos lin21Z := zq2Add_pos hc21p (zq2Scale_pos h3_1p (zq2Mul_pos hc31p pd.huc))
  have hlin20L1p : qpos (zqL1 lin20Z) = true :=
    qadd_pos (qabs_pos hlin20p.1) (qabs_pos hlin20p.2)
  have hlin21L1p : qpos (zqL1 lin21Z) = true :=
    qadd_pos (qabs_pos hlin21p.1) (qabs_pos hlin21p.2)
  let rem0Z := qadd (zqL1 lin20Z) (qmul (11, 200) c.r_q)
  let rem1Z := qadd (zqL1 lin21Z) (qmul (9, 200) c.r_q)
  have hrem0p : qpos rem0Z = true := qadd_pos hlin20L1p (qmul_pos h11_200p pd.hr_q)
  have hrem1p : qpos rem1Z = true := qadd_pos hlin21L1p (qmul_pos h9_200p pd.hr_q)
  have hrem0_v : zqValR rem0Z = zqValR (zqL1 lin20Z) + (11 / 200 : ℝ) * zqValR c.r_q := by
    dsimp [rem0Z]
    rw [qadd_spec hlin20L1p (qmul_pos h11_200p pd.hr_q), qmul_spec, hc11_200]
  have hrem1_v : zqValR rem1Z = zqValR (zqL1 lin21Z) + (9 / 200 : ℝ) * zqValR c.r_q := by
    dsimp [rem1Z]
    rw [qadd_spec hlin21L1p (qmul_pos h9_200p pd.hr_q), qmul_spec, hc9_200]
  have hrem0_nn : 0 ≤ zqValR rem0Z := by
    have hL1 : 0 ≤ zqValR (zqL1 lin20Z) := by
      rw [zqL1_spec hlin20p.1 hlin20p.2]; positivity
    rw [hrem0_v]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 200) pd.hr_q_pos.le]
  have hrem1_nn : 0 ≤ zqValR rem1Z := by
    have hL1 : 0 ≤ zqValR (zqL1 lin21Z) := by
      rw [zqL1_spec hlin21p.1 hlin21p.2]; positivity
    rw [hrem1_v]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 200) pd.hr_q_pos.le]
  have hc30_norm : ‖zqValC m8_c30_Z‖ ≤ (11 / 200 : ℝ) := by
    have hsq : ‖zqValC m8_c30_Z‖ ^ 2 ≤ (11 / 200 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num [m8_c30_Z, zqValC, zqValR]
    nlinarith [norm_nonneg (zqValC m8_c30_Z)]
  have hc31_norm : ‖zqValC m8_c31_Z‖ ≤ (9 / 200 : ℝ) := by
    have hsq : ‖zqValC m8_c31_Z‖ ^ 2 ≤ (9 / 200 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num [m8_c31_Z, zqValC, zqValR]
    nlinarith [norm_nonneg (zqValC m8_c31_Z)]
  have hlin20_val : zqValC lin20Z = zqValC m8_c20_Z + 3 * zqValC m8_c30_Z * zqValC c.uc := by
    dsimp [lin20Z]
    rw [zq2Add_val hc20p (zq2Scale_pos h3_1p (zq2Mul_pos hc30p pd.huc)),
      zqScale_spec, zq2Mul_val hc30p pd.huc]
    have h3 : ((zqValR (3, 1) : ℝ) : ℂ) = 3 := by simp [zqValR]
    rw [h3]; ring
  have hlin21_val : zqValC lin21Z = zqValC m8_c21_Z + 3 * zqValC m8_c31_Z * zqValC c.uc := by
    dsimp [lin21Z]
    rw [zq2Add_val hc21p (zq2Scale_pos h3_1p (zq2Mul_pos hc31p pd.huc)),
      zqScale_spec, zq2Mul_val hc31p pd.huc]
    have h3 : ((zqValR (3, 1) : ℝ) : ℂ) = 3 := by simp [zqValR]
    rw [h3]; ring
  have hδrem0 : ‖δrem0‖ ≤ zqValR rem0Z * zqValR c.r_q ^ 2 := by
    have hL1_bd : ‖zqValC lin20Z‖ ≤ zqValR (zqL1 lin20Z) := by
      rw [zqL1_spec hlin20p.1 hlin20p.2]
      exact zqL1_norm_le
    rw [hlin20_val] at hL1_bd
    have hL1_nn : 0 ≤ zqValR (zqL1 lin20Z) := (norm_nonneg _).trans hL1_bd
    have hd2 : ‖d‖ ^ 2 ≤ zqValR c.r_q ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hr_bd 2
    have hd3 : ‖d‖ ^ 3 ≤ zqValR c.r_q ^ 3 := pow_le_pow_left₀ (norm_nonneg d) hr_bd 3
    rw [hrem0_v]
    calc ‖δrem0‖ ≤ ‖(zqValC m8_c20_Z + 3 * zqValC m8_c30_Z * zqValC c.uc) * d ^ 2‖ +
          ‖zqValC m8_c30_Z * d ^ 3‖ := norm_add_le _ _
      _ = ‖zqValC m8_c20_Z + 3 * zqValC m8_c30_Z * zqValC c.uc‖ * ‖d‖ ^ 2 +
          ‖zqValC m8_c30_Z‖ * ‖d‖ ^ 3 := by rw [norm_mul, norm_mul, norm_pow, norm_pow]
      _ ≤ zqValR (zqL1 lin20Z) * zqValR c.r_q ^ 2 + (11 / 200 : ℝ) * zqValR c.r_q ^ 3 :=
          add_le_add
            (mul_le_mul hL1_bd hd2 (sq_nonneg _) hL1_nn)
            (mul_le_mul hc30_norm hd3 (pow_nonneg (norm_nonneg d) 3) (by norm_num))
      _ = (zqValR (zqL1 lin20Z) + (11 / 200 : ℝ) * zqValR c.r_q) * zqValR c.r_q ^ 2 := by ring
  have hδrem1 : ‖δrem1‖ ≤ zqValR rem1Z * zqValR c.r_q ^ 2 := by
    have hL1_bd : ‖zqValC lin21Z‖ ≤ zqValR (zqL1 lin21Z) := by
      rw [zqL1_spec hlin21p.1 hlin21p.2]
      exact zqL1_norm_le
    rw [hlin21_val] at hL1_bd
    have hL1_nn : 0 ≤ zqValR (zqL1 lin21Z) := (norm_nonneg _).trans hL1_bd
    have hd2 : ‖d‖ ^ 2 ≤ zqValR c.r_q ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hr_bd 2
    have hd3 : ‖d‖ ^ 3 ≤ zqValR c.r_q ^ 3 := pow_le_pow_left₀ (norm_nonneg d) hr_bd 3
    rw [hrem1_v]
    calc ‖δrem1‖ ≤ ‖(zqValC m8_c21_Z + 3 * zqValC m8_c31_Z * zqValC c.uc) * d ^ 2‖ +
          ‖zqValC m8_c31_Z * d ^ 3‖ := norm_add_le _ _
      _ = ‖zqValC m8_c21_Z + 3 * zqValC m8_c31_Z * zqValC c.uc‖ * ‖d‖ ^ 2 +
          ‖zqValC m8_c31_Z‖ * ‖d‖ ^ 3 := by rw [norm_mul, norm_mul, norm_pow, norm_pow]
      _ ≤ zqValR (zqL1 lin21Z) * zqValR c.r_q ^ 2 + (9 / 200 : ℝ) * zqValR c.r_q ^ 3 :=
          add_le_add
            (mul_le_mul hL1_bd hd2 (sq_nonneg _) hL1_nn)
            (mul_le_mul hc31_norm hd3 (pow_nonneg (norm_nonneg d) 3) (by norm_num))
      _ = (zqValR (zqL1 lin21Z) + (9 / 200 : ℝ) * zqValR c.r_q) * zqValR c.r_q ^ 2 := by ring
  have hC_det : (!![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]).det = 1 := by
    have hdp1 : zq2Pos (zqMul c.c00 c.c11) := zq2Mul_pos pd.hc00 pd.hc11
    have hdp2 : zq2Pos (zqMul c.c01 c.c10) := zq2Mul_pos pd.hc01 pd.hc10
    have hsub_p : zq2Pos (zqSub (zqMul c.c00 c.c11) (zqMul c.c01 c.c10)) := zq2Sub_pos hdp1 hdp2
    dsimp [zqEq] at hdet_chk
    rw [Bool.and_eq_true] at hdet_chk
    have heq_re := qeq_spec hsub_p.1 h1_1p hdet_chk.1
    have heq_im := qeq_spec hsub_p.2 h0_1p hdet_chk.2
    have hvalC : zqValC (zqSub (zqMul c.c00 c.c11) (zqMul c.c01 c.c10)) = 1 := by
      apply Complex.ext
      · rw [zqValC_re, heq_re, Complex.one_re, hc1_1]
      · rw [zqValC_im, heq_im, Complex.one_im, hc0_1]
    rw [zq2Sub_val hdp1 hdp2, zq2Mul_val pd.hc00 pd.hc11, zq2Mul_val pd.hc01 pd.hc10] at hvalC
    rw [Matrix.det_fin_two]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hvalC
  have hp0_norm := m7_norm_sq_le_of_zqNormSq hp0Z_p pd.hm_p0 pd.hm_p0_nn hp0_bd
  have hp1_norm := m7_norm_sq_le_of_zqNormSq hp1Z_p pd.hm_p1 pd.hm_p1_nn hp1_bd
  have hdp0_norm := m7_norm_sq_le_of_zqNormSq hdp0Z_p pd.hm_dp0 pd.hm_dp0_nn hdp0_bd
  have hdp1_norm := m7_norm_sq_le_of_zqNormSq hdp1Z_p pd.hm_dp1 pd.hm_dp1_nn hdp1_bd
  have hmw0_norm := m7_norm_sq_le_of_zqNormSq pd.hw0 pd.hm_w0 pd.hm_w0_nn hmw0_bd
  have hmw1_norm := m7_norm_sq_le_of_zqNormSq pd.hw1 pd.hm_w1 pd.hm_w1_nn hmw1_bd
  have hB0_pos : qpos (qadd (qmul c.m_dp0 c.r_q) (qmul rem0Z (qsq c.r_q))) = true :=
    qadd_pos (qmul_pos pd.hm_dp0 pd.hr_q) (qmul_pos hrem0p (qsq_pos pd.hr_q))
  have hB1_pos : qpos (qadd (qmul c.m_dp1 c.r_q) (qmul rem1Z (qsq c.r_q))) = true :=
    qadd_pos (qmul_pos pd.hm_dp1 pd.hr_q) (qmul_pos hrem1p (qsq_pos pd.hr_q))
  have hB0_R : zqValR c.m_dp0 * zqValR c.r_q + zqValR rem0Z * zqValR c.r_q ^ 2 ≤ 1 := by
    have h := qle_spec hB0_pos h1_1p hB0_le1
    rw [qadd_spec (qmul_pos pd.hm_dp0 pd.hr_q) (qmul_pos hrem0p (qsq_pos pd.hr_q)),
      qmul_spec, qmul_spec, qsq_spec, hc1_1] at h
    exact h
  have hB1_R : zqValR c.m_dp1 * zqValR c.r_q + zqValR rem1Z * zqValR c.r_q ^ 2 ≤ 1 := by
    have h := qle_spec hB1_pos h1_1p hB1_le1
    rw [qadd_spec (qmul_pos pd.hm_dp1 pd.hr_q) (qmul_pos hrem1p (qsq_pos pd.hr_q)),
      qmul_spec, qmul_spec, qsq_spec, hc1_1] at h
    exact h
  have hdw0_R : ‖-m7_expT4 (zqValC p0Z) - zqValC c.w0‖ ≤ zqValR c.dw0 := by
    have hexp0 := m7_expT4Z_eq hp0Z_p
    have hsubp := zq2Sub_pos (zq2Neg_pos hexp0.1) pd.hw0
    have hle := m7_norm_sq_le_of_zqNormSq hsubp pd.hdw0 pd.hdw0_nn hdw0_bd
    rw [zq2Sub_val (zq2Neg_pos hexp0.1) pd.hw0, zqNeg_spec, hexp0.2] at hle
    exact hle
  have hdw1_R : ‖-m7_expT4 (zqValC p1Z) - zqValC c.w1‖ ≤ zqValR c.dw1 := by
    have hexp1 := m7_expT4Z_eq hp1Z_p
    have hsubp := zq2Sub_pos (zq2Neg_pos hexp1.1) pd.hw1
    have hle := m7_norm_sq_le_of_zqNormSq hsubp pd.hdw1 pd.hdw1_nn hdw1_bd
    rw [zq2Sub_val (zq2Neg_pos hexp1.1) pd.hw1, zqNeg_spec, hexp1.2] at hle
    exact hle
  let w0_ex : ℂ := -Complex.exp (m8_p0 u)
  let w1_ex : ℂ := -Complex.exp (m8_p1 u)
  have hw0_quad : ‖w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)‖ ≤ zqValR c.ew0 := by
    have hq := m8_neg_exp_quad_err pd.hm_p0_nn pd.hm_p0_le1 hp0_norm pd.hm_dp0_nn hdp0_norm
      pd.hr_q_pos.le hr_bd hrem0_nn hδrem0 pd.hdw0_nn hdw0_R hB0_R
    have hew0_R := m8_ew_bound pd.hm_p0 pd.hm_dp0 pd.hr_q pd.hdw0 pd.hm_w0 hrem0p pd.hew0 hew0_chk
    have hE_le : ‖zqValC c.w0‖ + zqValR c.dw0 + zqValR c.m_p0 ^ 5 / 100 ≤
        zqValR c.m_w0 + (zqValR c.dw0 + 1 / 100 * zqValR c.m_p0 ^ 5) := by linarith
    have hnonneg : 0 ≤ zqValR rem0Z * zqValR c.r_q ^ 2 +
        (3 / 4 : ℝ) * (zqValR c.m_dp0 * zqValR c.r_q + zqValR rem0Z * zqValR c.r_q ^ 2) ^ 2 := by
          positivity
    have hw_ex_eq : w0_ex = -Complex.exp (zqValC p0Z + (zqValC dp0Z * d + δrem0)) := by
      dsimp [w0_ex]; rw [hdp0_eq]
    rw [hw_ex_eq]
    calc ‖-Complex.exp (zqValC p0Z + (zqValC dp0Z * d + δrem0)) -
          (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)‖
        ≤ (zqValR c.dw0 + zqValR c.m_p0 ^ 5 / 100) * (1 + zqValR c.m_dp0 * zqValR c.r_q) +
            (‖zqValC c.w0‖ + zqValR c.dw0 + zqValR c.m_p0 ^ 5 / 100) *
              (zqValR rem0Z * zqValR c.r_q ^ 2 +
                (3 / 4 : ℝ) * (zqValR c.m_dp0 * zqValR c.r_q + zqValR rem0Z *
                  zqValR c.r_q ^ 2) ^ 2) := hq
      _ ≤ (zqValR c.dw0 + 1 / 100 * zqValR c.m_p0 ^ 5) * (1 + zqValR c.m_dp0 * zqValR c.r_q) +
            (zqValR c.m_w0 + (zqValR c.dw0 + 1 / 100 * zqValR c.m_p0 ^ 5)) *
              (zqValR rem0Z * zqValR c.r_q ^ 2 +
                3 / 4 * (zqValR c.m_dp0 * zqValR c.r_q + zqValR rem0Z * zqValR c.r_q ^ 2) ^ 2) := by
          have h1 : (zqValR c.dw0 + zqValR c.m_p0 ^ 5 / 100) * (1 + zqValR c.m_dp0 * zqValR c.r_q) =
              (zqValR c.dw0 + 1 / 100 * zqValR c.m_p0 ^ 5) * (1 + zqValR c.m_dp0 *
                zqValR c.r_q) := by ring
          have h2 := mul_le_mul_of_nonneg_right hE_le hnonneg
          linarith
      _ ≤ zqValR c.ew0 := hew0_R
  have hw1_quad : ‖w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)‖ ≤ zqValR c.ew1 := by
    have hq := m8_neg_exp_quad_err pd.hm_p1_nn pd.hm_p1_le1 hp1_norm pd.hm_dp1_nn hdp1_norm
      pd.hr_q_pos.le hr_bd hrem1_nn hδrem1 pd.hdw1_nn hdw1_R hB1_R
    have hew1_R := m8_ew_bound pd.hm_p1 pd.hm_dp1 pd.hr_q pd.hdw1 pd.hm_w1 hrem1p pd.hew1 hew1_chk
    have hE_le : ‖zqValC c.w1‖ + zqValR c.dw1 + zqValR c.m_p1 ^ 5 / 100 ≤
        zqValR c.m_w1 + (zqValR c.dw1 + 1 / 100 * zqValR c.m_p1 ^ 5) := by linarith
    have hnonneg : 0 ≤ zqValR rem1Z * zqValR c.r_q ^ 2 +
        (3 / 4 : ℝ) * (zqValR c.m_dp1 * zqValR c.r_q + zqValR rem1Z * zqValR c.r_q ^ 2) ^ 2 := by
          positivity
    have hw_ex_eq : w1_ex = -Complex.exp (zqValC p1Z + (zqValC dp1Z * d + δrem1)) := by
      dsimp [w1_ex]; rw [hdp1_eq]
    rw [hw_ex_eq]
    calc ‖-Complex.exp (zqValC p1Z + (zqValC dp1Z * d + δrem1)) -
          (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)‖
        ≤ (zqValR c.dw1 + zqValR c.m_p1 ^ 5 / 100) * (1 + zqValR c.m_dp1 * zqValR c.r_q) +
            (‖zqValC c.w1‖ + zqValR c.dw1 + zqValR c.m_p1 ^ 5 / 100) *
              (zqValR rem1Z * zqValR c.r_q ^ 2 +
                (3 / 4 : ℝ) * (zqValR c.m_dp1 * zqValR c.r_q + zqValR rem1Z *
                  zqValR c.r_q ^ 2) ^ 2) := hq
      _ ≤ (zqValR c.dw1 + 1 / 100 * zqValR c.m_p1 ^ 5) * (1 + zqValR c.m_dp1 * zqValR c.r_q) +
            (zqValR c.m_w1 + (zqValR c.dw1 + 1 / 100 * zqValR c.m_p1 ^ 5)) *
              (zqValR rem1Z * zqValR c.r_q ^ 2 +
                3 / 4 * (zqValR c.m_dp1 * zqValR c.r_q + zqValR rem1Z * zqValR c.r_q ^ 2) ^ 2) := by
          have h1 : (zqValR c.dw1 + zqValR c.m_p1 ^ 5 / 100) * (1 + zqValR c.m_dp1 * zqValR c.r_q) =
              (zqValR c.dw1 + 1 / 100 * zqValR c.m_p1 ^ 5) * (1 + zqValR c.m_dp1 *
                zqValR c.r_q) := by ring
          have h2 := mul_le_mul_of_nonneg_right hE_le hnonneg
          linarith
      _ ≤ zqValR c.ew1 := hew1_R
  have hw0_lin : ‖w0_ex - zqValC c.w0‖ ≤ zqValR c.m_w0 * (zqValR c.m_dp0 * zqValR c.r_q) +
    zqValR c.ew0 := by
    have hsplit : w0_ex - zqValC c.w0 = (w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)) +
        zqValC c.w0 * zqValC dp0Z * d := by ring
    rw [hsplit]
    calc ‖(w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)) + zqValC c.w0 * zqValC dp0Z * d‖
        ≤ ‖w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)‖ + ‖zqValC c.w0 * zqValC dp0Z *
          d‖ :=
          norm_add_le _ _
      _ = ‖w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)‖ + ‖zqValC c.w0‖ *
        (‖zqValC dp0Z‖ * ‖d‖) := by
          rw [norm_mul, norm_mul]; ring
      _ ≤ zqValR c.ew0 + zqValR c.m_w0 * (zqValR c.m_dp0 * zqValR c.r_q) := by
          refine add_le_add hw0_quad (mul_le_mul hmw0_norm
            (mul_le_mul hdp0_norm hr_bd (norm_nonneg d) pd.hm_dp0_nn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) pd.hm_w0_nn)
      _ = _ := add_comm _ _
  have hw1_lin : ‖w1_ex - zqValC c.w1‖ ≤ zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) +
    zqValR c.ew1 := by
    have hsplit : w1_ex - zqValC c.w1 = (w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)) +
        zqValC c.w1 * zqValC dp1Z * d := by ring
    rw [hsplit]
    calc ‖(w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)) + zqValC c.w1 * zqValC dp1Z * d‖
        ≤ ‖w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)‖ + ‖zqValC c.w1 * zqValC dp1Z *
          d‖ :=
          norm_add_le _ _
      _ = ‖w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)‖ + ‖zqValC c.w1‖ *
        (‖zqValC dp1Z‖ * ‖d‖) := by
          rw [norm_mul, norm_mul]; ring
      _ ≤ zqValR c.ew1 + zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) := by
          refine add_le_add hw1_quad (mul_le_mul hmw1_norm
            (mul_le_mul hdp1_norm hr_bd (norm_nonneg d) pd.hm_dp1_nn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) pd.hm_w1_nn)
      _ = _ := add_comm _ _
  exact ⟨hr_bd, hC_det, hdp0Z_p, hdp1Z_p, hdp0_norm, hdp1_norm, hw0_quad, hw1_quad, hw0_lin,
    hw1_lin⟩

private lemma m8_checkAlg_gam_err {c : M7CertZ} (pd : M7PosData c)
    (hc_alg : m8_checkAlg c = true) (u : ℂ)
    (hr_bd : ‖u - zqValC c.uc‖ ≤ zqValR c.r_q)
    (hdp1Z_p : zq2Pos (m8_dp1Z c.uc))
    (hw1_quad : ‖-Complex.exp (m8_p1 u) - (zqValC c.w1 + zqValC c.w1 * zqValC (m8_dp1Z c.uc) *
      (u - zqValC c.uc))‖ ≤
      zqValR c.ew1)
    (hw1_lin : ‖-Complex.exp (m8_p1 u) - zqValC c.w1‖ ≤
      zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1) :
    let w1_ex := -Complex.exp (m8_p1 u)
    let gam_ex := m7_mySqrt (-w1_ex) / 2
    4 * gam_ex ^ 2 = -w1_ex ∧
    ‖gam_ex - (zqValC (zqScale (1, 2) c.sg) + zqValC c.dg * (u - zqValC c.uc))‖ ≤ zqValR c.eg := by
  dsimp only [m8_checkAlg] at hc_alg
  simp only [Bool.and_eq_true, and_assoc] at hc_alg
  rcases hc_alg with ⟨
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hreg_pos, hsg_re_sq, _, _,
    hsg_mag_sq, _,
    hres_g_bd, _, hddg_bd, _,
    heg_chk, _⟩
  have h1_4p : qpos (1, 4) = true := by decide
  have h0_1p : qpos (0, 1) = true := by decide
  have hc0_1 : zqValR (0, 1) = 0 := by simp [zqValR]
  let d : ℂ := u - zqValC c.uc
  let w1_ex : ℂ := -Complex.exp (m8_p1 u)
  let dp1Z := m8_dp1Z c.uc
  let mw1linZ := qmul c.m_w1 (qmul c.m_dp1 c.r_q)
  have hmw1lin_p : qpos mw1linZ = true := qmul_pos pd.hm_w1 (qmul_pos pd.hm_dp1 pd.hr_q)
  let re_g_lbZ := qsub (qneg c.w1.1) (qadd mw1linZ c.ew1)
  have hre_g_lb_p : qpos re_g_lbZ = true := qsub_pos pd.hw1.1 (qadd_pos hmw1lin_p pd.hew1)
  have hre_lb_val : zqValR re_g_lbZ =
      -(zqValC c.w1).re - (zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1) := by
    dsimp [re_g_lbZ, mw1linZ]
    rw [qsub_spec (qneg_pos pd.hw1.1) (qadd_pos hmw1lin_p pd.hew1), qneg_spec,
      qadd_spec hmw1lin_p pd.hew1, qmul_spec, qmul_spec, zqValC_re]
  have hre_sub : (-w1_ex).re = -(zqValC c.w1).re - (w1_ex - zqValC c.w1).re := by simp; ring
  have habs : |(w1_ex - zqValC c.w1).re| ≤ ‖w1_ex - zqValC c.w1‖ := Complex.abs_re_le_norm _
  have hre_err := abs_le.mp (habs.trans hw1_lin)
  have hre_g_pos : 0 < (-w1_ex).re := by
    have hlb_pos : 0 < zqValR re_g_lbZ := by simpa [hc0_1] using qlt_spec h0_1p hre_g_lb_p hreg_pos
    linarith [hre_err.2]
  have hre_g_sq_le : zqValR c.sg_re ^ 2 ≤ (-w1_ex).re := by
    have hsg_re_sq_R : zqValR c.sg_re ^ 2 ≤ zqValR re_g_lbZ := by
      have h := qle_spec (qsq_pos pd.hsg_re) hre_g_lb_p hsg_re_sq
      rwa [qsq_spec] at h
    linarith [hsg_re_sq_R, hre_err.2]
  have hsg_mag_le : zqValR c.sg_mag ≤ ‖zqValC c.sg‖ :=
    m7_le_norm_of_sq_le_zqNormSq pd.hsg pd.hsg_mag hsg_mag_sq
  have hres_g_R : ‖-zqValC c.w1 - zqValC c.sg ^ 2‖ ≤ zqValR c.res_g := by
    have hp := zq2Sub_pos (zq2Neg_pos pd.hw1) (zq2Mul_pos pd.hsg pd.hsg)
    have h := m7_norm_sq_le_of_zqNormSq hp pd.hres_g pd.hres_g_nn hres_g_bd
    rwa [zq2Sub_val (zq2Neg_pos pd.hw1) (zq2Mul_pos pd.hsg pd.hsg), zqNeg_spec,
      zq2Mul_val pd.hsg pd.hsg, ← sq] at h
  have hsg_quad := m7_mySqrt_quad_err
    (w := -w1_ex) (sq := zqValC c.sg) (w_lin := -(zqValC c.w1 * zqValC dp1Z * d))
    (s_re_lb := zqValR c.sg_re) (sq_mag_lb := zqValR c.sg_mag)
    (Δ_lin := zqValR c.res_g + zqValR c.ew1)
    (Δ_full := zqValR c.res_g + (zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1))
    hre_g_pos pd.hsg_re_lb_pos.le hre_g_sq_le (by simpa [zqValC_re] using pd.hsg_re_pos)
    pd.hsg_mag_pos hsg_mag_le
    (by rw [show -w1_ex - zqValC c.sg ^ 2 - -(zqValC c.w1 * zqValC dp1Z * d) =
          (-zqValC c.w1 - zqValC c.sg ^ 2) - (w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z *
            d)) by ring]
        exact (norm_sub_le _ _).trans (add_le_add hres_g_R hw1_quad))
    (by rw [show -w1_ex - zqValC c.sg ^ 2 = (-zqValC c.w1 - zqValC c.sg ^ 2) - (w1_ex -
      zqValC c.w1) by ring]
        exact (norm_sub_le _ _).trans (add_le_add hres_g_R hw1_lin))
  let sg_ex := m7_mySqrt (-w1_ex)
  let gam_ex := sg_ex / 2
  have hgam_ex_sq : 4 * gam_ex ^ 2 = -w1_ex := by
    dsimp [gam_ex]; rw [div_pow, hsg_quad.1]; ring
  refine ⟨hgam_ex_sq, ?_⟩
  let dg_numZ := zqScale (-1, 4) (zqMul c.w1 dp1Z)
  have hdg_num_p : zq2Pos dg_numZ := zq2Scale_pos (by decide) (zq2Mul_pos pd.hw1 hdp1Z_p)
  have hdg_num_val : zqValC dg_numZ = -(zqValC c.w1 * zqValC dp1Z) / 4 := by
    dsimp [dg_numZ]; rw [zqScale_spec, zq2Mul_val pd.hw1 hdp1Z_p]
    have h14 : ((zqValR (-1, 4) : ℝ) : ℂ) = -(1 / 4 : ℂ) := by simp [zqValR]; norm_num
    rw [h14]; ring
  have hddg_R : ‖-(zqValC c.w1 * zqValC dp1Z) / 4 - zqValC c.sg * zqValC c.dg‖ ≤ zqValR c.ddg := by
    have hp := zq2Sub_pos hdg_num_p (zq2Mul_pos pd.hsg pd.hdg)
    have h := m7_norm_sq_le_of_zqNormSq hp pd.hddg pd.hddg_nn hddg_bd
    rwa [zq2Sub_val hdg_num_p (zq2Mul_pos pd.hsg pd.hdg), hdg_num_val,
      zq2Mul_val pd.hsg pd.hdg] at h
  have hsg_ne : zqValC c.sg ≠ 0 := by
    intro h0; have := hsg_mag_le; rw [h0, norm_zero] at this; linarith [pd.hsg_mag_pos]
  have hdg_coeff : ‖-(zqValC c.w1 * zqValC dp1Z) / (4 * zqValC c.sg) - zqValC c.dg‖ ≤
      zqValR c.ddg / zqValR c.sg_mag := by
    rw [show -(zqValC c.w1 * zqValC dp1Z) / (4 * zqValC c.sg) - zqValC c.dg =
      (-(zqValC c.w1 * zqValC dp1Z) / 4 - zqValC c.sg * zqValC c.dg) / zqValC c.sg by
      field_simp [hsg_ne], norm_div]
    calc ‖-(zqValC c.w1 * zqValC dp1Z) / 4 - zqValC c.sg * zqValC c.dg‖ / ‖zqValC c.sg‖
        ≤ zqValR c.ddg / ‖zqValC c.sg‖ := div_le_div_of_nonneg_right hddg_R (norm_nonneg _)
      _ ≤ zqValR c.ddg / zqValR c.sg_mag :=
          div_le_div_of_nonneg_left pd.hddg_nn pd.hsg_mag_pos hsg_mag_le
  have hgam0_val : zqValC (zqScale (1, 2) c.sg) = zqValC c.sg / 2 := by
    rw [zqScale_spec]; simp [zqValR]; ring
  have hsplit : gam_ex - (zqValC (zqScale (1, 2) c.sg) + zqValC c.dg * d) =
      (sg_ex - (zqValC c.sg + -(zqValC c.w1 * zqValC dp1Z * d) / (2 * zqValC c.sg))) / 2 +
      (-(zqValC c.w1 * zqValC dp1Z) / (4 * zqValC c.sg) - zqValC c.dg) * d := by
    rw [hgam0_val]; dsimp [gam_ex]; field_simp [hsg_ne]; ring
  rw [hsplit]
  have h1 : ‖(sg_ex - (zqValC c.sg + -(zqValC c.w1 * zqValC dp1Z * d) / (2 * zqValC c.sg))) / 2‖ ≤
      ((zqValR c.res_g + zqValR c.ew1) +
        ((zqValR c.res_g + (zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1)) /
          (zqValR c.sg_re + zqValR c.sg.1)) ^ 2) / (4 * zqValR c.sg_mag) := by
    rw [norm_div, Complex.norm_ofNat]
    have hqd := hsg_quad.2
    rw [zqValC_re] at hqd
    have hdiv : (((zqValR c.res_g + zqValR c.ew1) +
          ((zqValR c.res_g + (zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1)) /
            (zqValR c.sg_re + zqValR c.sg.1)) ^ 2) / (2 * zqValR c.sg_mag)) / 2 =
        ((zqValR c.res_g + zqValR c.ew1) +
          ((zqValR c.res_g + (zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1)) /
            (zqValR c.sg_re + zqValR c.sg.1)) ^ 2) / (4 * zqValR c.sg_mag) := by ring
    linarith [div_le_div_of_nonneg_right hqd (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : ‖(-(zqValC c.w1 * zqValC dp1Z) / (4 * zqValC c.sg) - zqValC c.dg) * d‖ ≤
      zqValR c.ddg / zqValR c.sg_mag * zqValR c.r_q := by
    rw [norm_mul]
    exact mul_le_mul hdg_coeff hr_bd (norm_nonneg d) (div_nonneg pd.hddg_nn pd.hsg_mag_pos.le)
  let dsg_denZ := qadd c.sg_re c.sg.1
  let dsg_numZ := qadd c.res_g (qadd mw1linZ c.ew1)
  have hden_p : qpos dsg_denZ = true := qadd_pos pd.hsg_re pd.hsg.1
  have hnum_p : qpos dsg_numZ = true := qadd_pos pd.hres_g (qadd_pos hmw1lin_p pd.hew1)
  have hden_pos : 0 < zqValR dsg_denZ := by
    dsimp [dsg_denZ]; rw [qadd_spec pd.hsg_re pd.hsg.1]
    linarith [pd.hsg_re_lb_pos, pd.hsg_re_pos]
  let lhs_re_t := qadd (qmul (1, 4) (qadd c.res_g c.ew1)) (qmul c.ddg c.r_q)
  let lhs_t1 := qmul lhs_re_t (qsq dsg_denZ)
  let lhs_t2 := qmul (1, 4) (qsq dsg_numZ)
  have hlhs_ret_p : qpos lhs_re_t = true :=
    qadd_pos (qmul_pos h1_4p (qadd_pos pd.hres_g pd.hew1)) (qmul_pos pd.hddg pd.hr_q)
  have hlhs_t1_p : qpos lhs_t1 = true := qmul_pos hlhs_ret_p (qsq_pos hden_p)
  have hlhs_t2_p : qpos lhs_t2 = true := qmul_pos h1_4p (qsq_pos hnum_p)
  have hrhs_p : qpos (qmul (qmul c.eg c.sg_mag) (qsq dsg_denZ)) = true :=
    qmul_pos (qmul_pos pd.heg pd.hsg_mag) (qsq_pos hden_p)
  have heg_R := qle_spec (qadd_pos hlhs_t1_p hlhs_t2_p) hrhs_p heg_chk
  have hlhs_ret_v : zqValR lhs_re_t = 1 / 4 * (zqValR c.res_g + zqValR c.ew1) + zqValR c.ddg *
    zqValR c.r_q := by
    dsimp [lhs_re_t]
    rw [qadd_spec (qmul_pos h1_4p (qadd_pos pd.hres_g pd.hew1)) (qmul_pos pd.hddg pd.hr_q),
      qmul_spec, qadd_spec pd.hres_g pd.hew1, qmul_spec]; simp [zqValR]
  have hlhs_t1_v : zqValR lhs_t1 = zqValR lhs_re_t * zqValR dsg_denZ ^ 2 := by
    dsimp [lhs_t1]; rw [qmul_spec, qsq_spec]
  have hlhs_t2_v : zqValR lhs_t2 = 1 / 4 * zqValR dsg_numZ ^ 2 := by
    dsimp [lhs_t2]; rw [qmul_spec, qsq_spec]; simp [zqValR]
  rw [qadd_spec hlhs_t1_p hlhs_t2_p, hlhs_t1_v, hlhs_ret_v, hlhs_t2_v,
    qmul_spec, qmul_spec, qsq_spec] at heg_R
  have hden_val : zqValR dsg_denZ = zqValR c.sg_re + zqValR c.sg.1 := qadd_spec pd.hsg_re pd.hsg.1
  have hnum_val : zqValR dsg_numZ =
      zqValR c.res_g + (zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1) := by
    dsimp [dsg_numZ, mw1linZ]
    rw [qadd_spec pd.hres_g (qadd_pos hmw1lin_p pd.hew1), qadd_spec hmw1lin_p pd.hew1, qmul_spec,
      qmul_spec]
  have hcombine :
      ((zqValR c.res_g + zqValR c.ew1) + (zqValR dsg_numZ / zqValR dsg_denZ) ^ 2) / (4 *
        zqValR c.sg_mag) +
        zqValR c.ddg / zqValR c.sg_mag * zqValR c.r_q ≤ zqValR c.eg := by
    have hscale : 0 < zqValR c.sg_mag * zqValR dsg_denZ ^ 2 :=
      mul_pos pd.hsg_mag_pos (sq_pos_of_pos hden_pos)
    rw [← sub_nonneg]
    have hid : zqValR c.eg -
        (((zqValR c.res_g + zqValR c.ew1) + (zqValR dsg_numZ / zqValR dsg_denZ) ^ 2) / (4 *
          zqValR c.sg_mag) +
          zqValR c.ddg / zqValR c.sg_mag * zqValR c.r_q) =
        (zqValR c.eg * zqValR c.sg_mag * zqValR dsg_denZ ^ 2 -
          ((1 / 4 * (zqValR c.res_g + zqValR c.ew1) + zqValR c.ddg * zqValR c.r_q) *
            zqValR dsg_denZ ^ 2 +
            1 / 4 * zqValR dsg_numZ ^ 2)) / (zqValR c.sg_mag * zqValR dsg_denZ ^ 2) := by
      field_simp [pd.hsg_mag_pos.ne', hden_pos.ne']; ring
    rw [hid]
    exact div_nonneg (by linarith [heg_R]) hscale.le
  calc ‖(sg_ex - (zqValC c.sg + -(zqValC c.w1 * zqValC dp1Z * d) / (2 * zqValC c.sg))) / 2 +
        (-(zqValC c.w1 * zqValC dp1Z) / (4 * zqValC c.sg) - zqValC c.dg) * d‖
      ≤ ‖(sg_ex - (zqValC c.sg + -(zqValC c.w1 * zqValC dp1Z * d) / (2 * zqValC c.sg))) / 2‖ +
          ‖(-(zqValC c.w1 * zqValC dp1Z) / (4 * zqValC c.sg) - zqValC c.dg) * d‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = ((zqValR c.res_g + zqValR c.ew1) + (zqValR dsg_numZ / zqValR dsg_denZ) ^ 2) / (4 *
      zqValR c.sg_mag) +
          zqValR c.ddg / zqValR c.sg_mag * zqValR c.r_q := by rw [hden_val, hnum_val]
    _ ≤ zqValR c.eg := hcombine

private lemma m8_checkAlg_tau_err {c : M7CertZ} (pd : M7PosData c)
    (hc_alg : m8_checkAlg c = true) (u : ℂ)
    (hr_bd : ‖u - zqValC c.uc‖ ≤ zqValR c.r_q)
    (hdp0Z_p : zq2Pos (m8_dp0Z c.uc)) (hdp1Z_p : zq2Pos (m8_dp1Z c.uc))
    (hw0_quad : ‖-Complex.exp (m8_p0 u) - (zqValC c.w0 + zqValC c.w0 * zqValC (m8_dp0Z c.uc) *
      (u - zqValC c.uc))‖ ≤
      zqValR c.ew0)
    (hw1_quad : ‖-Complex.exp (m8_p1 u) - (zqValC c.w1 + zqValC c.w1 * zqValC (m8_dp1Z c.uc) *
      (u - zqValC c.uc))‖ ≤
      zqValR c.ew1)
    (hw0_lin : ‖-Complex.exp (m8_p0 u) - zqValC c.w0‖ ≤
      zqValR c.m_w0 * (zqValR c.m_dp0 * zqValR c.r_q) + zqValR c.ew0)
    (hw1_lin : ‖-Complex.exp (m8_p1 u) - zqValC c.w1‖ ≤
      zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1) :
    let w0_ex := -Complex.exp (m8_p0 u)
    let w1_ex := -Complex.exp (m8_p1 u)
    let tau_ex := Complex.I * m7_mySqrt (w1_ex / 2 - w0_ex)
    tau_ex ^ 2 = -(w1_ex / 2 - w0_ex) ∧
    ‖tau_ex - (zqValC (zqMul ((0, 1), (1,
      1)) c.st) + zqValC c.dt * (u - zqValC c.uc))‖ ≤ zqValR c.et := by
  dsimp only [m8_checkAlg] at hc_alg
  simp only [Bool.and_eq_true, and_assoc] at hc_alg
  rcases hc_alg with ⟨
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hret_pos, hst_re_sq,
    _, hst_mag_sq,
    _, hres_t_bd, _, hddt_bd,
    _, het_chk⟩
  have h1_2p : qpos (1, 2) = true := by decide
  have h0_1p : qpos (0, 1) = true := by decide
  have hc1_2 : zqValR (1, 2) = 1 / 2 := by simp [zqValR]
  have hc0_1 : zqValR (0, 1) = 0 := by simp [zqValR]
  have hc2_1 : zqValR (2, 1) = 2 := by simp [zqValR]
  let d : ℂ := u - zqValC c.uc
  let w0_ex : ℂ := -Complex.exp (m8_p0 u)
  let w1_ex : ℂ := -Complex.exp (m8_p1 u)
  let dp0Z := m8_dp0Z c.uc
  let dp1Z := m8_dp1Z c.uc
  let mw1linZ := qmul c.m_w1 (qmul c.m_dp1 c.r_q)
  let mw0linZ := qmul c.m_w0 (qmul c.m_dp0 c.r_q)
  have hmw1lin_p : qpos mw1linZ = true := qmul_pos pd.hm_w1 (qmul_pos pd.hm_dp1 pd.hr_q)
  have hmw0lin_p : qpos mw0linZ = true := qmul_pos pd.hm_w0 (qmul_pos pd.hm_dp0 pd.hr_q)
  let diff_qZ := zqSub (zqScale (1, 2) c.w1) c.w0
  let err_diffZ := qadd (qmul (1, 2) c.ew1) c.ew0
  let m_difflinZ := qadd (qmul (1, 2) mw1linZ) mw0linZ
  have hdiff_q_p : zq2Pos diff_qZ := zq2Sub_pos (zq2Scale_pos h1_2p pd.hw1) pd.hw0
  have herr_diff_p : qpos err_diffZ = true := qadd_pos (qmul_pos h1_2p pd.hew1) pd.hew0
  have hm_difflin_p : qpos m_difflinZ = true := qadd_pos (qmul_pos h1_2p hmw1lin_p) hmw0lin_p
  let re_t_lbZ := qsub diff_qZ.1 (qadd m_difflinZ err_diffZ)
  have hre_t_lb_p : qpos re_t_lbZ = true := qsub_pos hdiff_q_p.1 (qadd_pos hm_difflin_p herr_diff_p)
  have hdiff_q_val : zqValC diff_qZ = zqValC c.w1 / 2 - zqValC c.w0 := by
    dsimp [diff_qZ]; rw [zq2Sub_val (zq2Scale_pos h1_2p pd.hw1) pd.hw0, zqScale_spec]
    simp [zqValR]; ring
  have hw_diff_quad : ‖(w1_ex / 2 - w0_ex) -
      (zqValC diff_qZ + ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) * d)‖ ≤
      zqValR err_diffZ := by
    have herr_val : zqValR err_diffZ = (1 / 2 : ℝ) * zqValR c.ew1 + zqValR c.ew0 := by
      dsimp [err_diffZ]; rw [qadd_spec (qmul_pos h1_2p pd.hew1) pd.hew0, qmul_spec, hc1_2]
    rw [herr_val, hdiff_q_val]
    have hsplit : (w1_ex / 2 - w0_ex) -
        ((zqValC c.w1 / 2 - zqValC c.w0) + ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 *
          zqValC dp0Z) * d) =
        (w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)) / 2 -
        (w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)) := by ring
    rw [hsplit]
    calc ‖(w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)) / 2 -
          (w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d))‖
        ≤ ‖(w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)) / 2‖ +
            ‖w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)‖ := norm_sub_le _ _
      _ = ‖w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)‖ / 2 +
            ‖w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)‖ := by
          rw [norm_div, Complex.norm_ofNat]
      _ ≤ (1 / 2 : ℝ) * zqValR c.ew1 + zqValR c.ew0 := by linarith [hw1_quad, hw0_quad]
  have hw_diff_lin : ‖(w1_ex / 2 - w0_ex) - zqValC diff_qZ‖ ≤
      zqValR m_difflinZ + zqValR err_diffZ := by
    have hm_val : zqValR m_difflinZ + zqValR err_diffZ =
        (1 / 2 : ℝ) * (zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1) +
        (zqValR c.m_w0 * (zqValR c.m_dp0 * zqValR c.r_q) + zqValR c.ew0) := by
      dsimp [m_difflinZ, err_diffZ, mw1linZ, mw0linZ]
      rw [qadd_spec (qmul_pos h1_2p hmw1lin_p) hmw0lin_p,
        qadd_spec (qmul_pos h1_2p pd.hew1) pd.hew0,
        qmul_spec, qmul_spec, qmul_spec, qmul_spec, qmul_spec, qmul_spec, hc1_2]
      ring
    rw [hm_val, hdiff_q_val]
    have hsplit : (w1_ex / 2 - w0_ex) - (zqValC c.w1 / 2 - zqValC c.w0) =
        (w1_ex - zqValC c.w1) / 2 - (w0_ex - zqValC c.w0) := by ring
    rw [hsplit]
    calc ‖(w1_ex - zqValC c.w1) / 2 - (w0_ex - zqValC c.w0)‖
        ≤ ‖w1_ex - zqValC c.w1‖ / 2 + ‖w0_ex - zqValC c.w0‖ := by
          simpa [norm_div] using norm_sub_le ((w1_ex - zqValC c.w1) / 2) (w0_ex - zqValC c.w0)
      _ ≤ _ := by linarith [hw1_lin, hw0_lin]
  have hre_lb_val : zqValR re_t_lbZ = (zqValC diff_qZ).re - (zqValR m_difflinZ +
    zqValR err_diffZ) := by
    dsimp [re_t_lbZ]
    rw [qsub_spec hdiff_q_p.1 (qadd_pos hm_difflin_p herr_diff_p),
      qadd_spec hm_difflin_p herr_diff_p, zqValC_re]
  have hre_sub : (w1_ex / 2 - w0_ex).re = (zqValC diff_qZ).re + ((w1_ex / 2 - w0_ex) -
    zqValC diff_qZ).re := by
    simp
  have habs : |((w1_ex / 2 - w0_ex) - zqValC diff_qZ).re| ≤ ‖(w1_ex / 2 - w0_ex) -
    zqValC diff_qZ‖ :=
    Complex.abs_re_le_norm _
  have hre_err := abs_le.mp (habs.trans hw_diff_lin)
  have hre_t_pos : 0 < (w1_ex / 2 - w0_ex).re := by
    have hlb_pos : 0 < zqValR re_t_lbZ := by simpa [hc0_1] using qlt_spec h0_1p hre_t_lb_p hret_pos
    linarith [hre_err.1]
  have hre_t_sq_le : zqValR c.st_re ^ 2 ≤ (w1_ex / 2 - w0_ex).re := by
    have hst_re_sq_R : zqValR c.st_re ^ 2 ≤ zqValR re_t_lbZ := by
      have h := qle_spec (qsq_pos pd.hst_re) hre_t_lb_p hst_re_sq
      rwa [qsq_spec] at h
    linarith [hst_re_sq_R, hre_err.1]
  have hst_mag_le : zqValR c.st_mag ≤ ‖zqValC c.st‖ :=
    m7_le_norm_of_sq_le_zqNormSq pd.hst pd.hst_mag hst_mag_sq
  have hres_t_R : ‖zqValC diff_qZ - zqValC c.st ^ 2‖ ≤ zqValR c.res_t := by
    have hp := zq2Sub_pos hdiff_q_p (zq2Mul_pos pd.hst pd.hst)
    have h := m7_norm_sq_le_of_zqNormSq hp pd.hres_t pd.hres_t_nn hres_t_bd
    rwa [zq2Sub_val hdiff_q_p (zq2Mul_pos pd.hst pd.hst), zq2Mul_val pd.hst pd.hst, ← sq] at h
  have hst_quad := m7_mySqrt_quad_err
    (w := w1_ex / 2 - w0_ex) (sq := zqValC c.st)
    (w_lin := ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) * d)
    (s_re_lb := zqValR c.st_re) (sq_mag_lb := zqValR c.st_mag)
    (Δ_lin := zqValR c.res_t + zqValR err_diffZ)
    (Δ_full := zqValR c.res_t + (zqValR m_difflinZ + zqValR err_diffZ))
    hre_t_pos pd.hst_re_lb_pos.le hre_t_sq_le (by simpa [zqValC_re] using pd.hst_re_pos)
    pd.hst_mag_pos hst_mag_le
    (by rw [show (w1_ex / 2 - w0_ex) - zqValC c.st ^ 2 -
          ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) * d =
          (zqValC diff_qZ - zqValC c.st ^ 2) + ((w1_ex / 2 - w0_ex) -
            (zqValC diff_qZ + ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) *
              d)) by ring]
        exact (norm_add_le _ _).trans (add_le_add hres_t_R hw_diff_quad))
    (by rw [show (w1_ex / 2 - w0_ex) - zqValC c.st ^ 2 =
          (zqValC diff_qZ - zqValC c.st ^ 2) + ((w1_ex / 2 - w0_ex) - zqValC diff_qZ) by ring]
        exact (norm_add_le _ _).trans (add_le_add hres_t_R hw_diff_lin))
  let st_ex := m7_mySqrt (w1_ex / 2 - w0_ex)
  let tau_ex := Complex.I * st_ex
  have htau_ex_sq : tau_ex ^ 2 = -(w1_ex / 2 - w0_ex) := by
    dsimp [tau_ex]; rw [mul_pow, Complex.I_sq, hst_quad.1]; ring
  refine ⟨htau_ex_sq, ?_⟩
  let hiZ : ZQ2 := ((0, 1), (1, 1))
  have hiZp : zq2Pos hiZ := ⟨by decide, by decide⟩
  have hiZv : zqValC hiZ = Complex.I := by simp [hiZ, zqValC, zqValR]
  let dt_numZ := zqMul hiZ (zqSub (zqScale (1, 2) (zqMul c.w1 dp1Z)) (zqMul c.w0 dp0Z))
  have hdt_num_p : zq2Pos dt_numZ :=
    zq2Mul_pos hiZp (zq2Sub_pos (zq2Scale_pos h1_2p (zq2Mul_pos pd.hw1 hdp1Z_p)) (zq2Mul_pos
      pd.hw0 hdp0Z_p))
  have hdt_num_val : zqValC dt_numZ =
      Complex.I * ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) := by
    dsimp [dt_numZ]
    rw [zq2Mul_val hiZp (zq2Sub_pos (zq2Scale_pos h1_2p (zq2Mul_pos pd.hw1 hdp1Z_p))
          (zq2Mul_pos pd.hw0 hdp0Z_p)),
      zq2Sub_val (zq2Scale_pos h1_2p (zq2Mul_pos pd.hw1 hdp1Z_p)) (zq2Mul_pos pd.hw0 hdp0Z_p),
      zqScale_spec, zq2Mul_val pd.hw1 hdp1Z_p, zq2Mul_val pd.hw0 hdp0Z_p, hiZv]
    have h12 : ((zqValR (1, 2) : ℝ) : ℂ) = (1 / 2 : ℂ) := by simp [zqValR]
    rw [h12]; ring
  have hddt_R : ‖Complex.I * ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) -
      2 * zqValC c.st * zqValC c.dt‖ ≤ zqValR c.ddt := by
    have h2_1p : qpos (2, 1) = true := by decide
    have hp := zq2Sub_pos hdt_num_p (zq2Mul_pos (zq2Scale_pos h2_1p pd.hst) pd.hdt)
    have h := m7_norm_sq_le_of_zqNormSq hp pd.hddt pd.hddt_nn hddt_bd
    rw [zq2Sub_val hdt_num_p (zq2Mul_pos (zq2Scale_pos h2_1p pd.hst) pd.hdt),
      hdt_num_val, zq2Mul_val (zq2Scale_pos h2_1p pd.hst) pd.hdt, zqScale_spec] at h
    simpa [hc2_1, mul_assoc] using h
  have hst_ne : zqValC c.st ≠ 0 := by
    intro h0; have := hst_mag_le; rw [h0, norm_zero] at this; linarith [pd.hst_mag_pos]
  have hdt_coeff :
      ‖Complex.I * ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) / (2 *
        zqValC c.st) -
        zqValC c.dt‖ ≤ zqValR c.ddt / (2 * zqValR c.st_mag) := by
    rw [show Complex.I * ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) / (2 *
      zqValC c.st) -
          zqValC c.dt =
        (Complex.I * ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) -
          2 * zqValC c.st * zqValC c.dt) / (2 * zqValC c.st) by
        field_simp [hst_ne], norm_div]
    have h2mag : 2 * zqValR c.st_mag ≤ ‖2 * zqValC c.st‖ := by
      rw [norm_mul, Complex.norm_ofNat]; linarith [hst_mag_le]
    calc ‖Complex.I * ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) -
            2 * zqValC c.st * zqValC c.dt‖ / ‖2 * zqValC c.st‖
        ≤ zqValR c.ddt / ‖2 * zqValC c.st‖ := div_le_div_of_nonneg_right hddt_R (norm_nonneg _)
      _ ≤ zqValR c.ddt / (2 * zqValR c.st_mag) :=
          div_le_div_of_nonneg_left pd.hddt_nn (by linarith [pd.hst_mag_pos]) h2mag
  have htau0_val : zqValC (zqMul ((0, 1), (1, 1)) c.st) = Complex.I * zqValC c.st := by
    rw [zq2Mul_val hiZp pd.hst, hiZv]
  have hsplit : tau_ex - (zqValC (zqMul ((0, 1), (1, 1)) c.st) + zqValC c.dt * d) =
      Complex.I * (st_ex - (zqValC c.st +
        ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) * d / (2 * zqValC c.st))) +
      (Complex.I * ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) / (2 *
        zqValC c.st) -
        zqValC c.dt) * d := by
    rw [htau0_val]; dsimp [tau_ex]; field_simp [hst_ne]; ring
  rw [hsplit]
  have h1 : ‖Complex.I * (st_ex - (zqValC c.st +
        ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) * d / (2 * zqValC c.st)))‖ ≤
      ((zqValR c.res_t + zqValR err_diffZ) +
        ((zqValR c.res_t + (zqValR m_difflinZ + zqValR err_diffZ)) /
          (zqValR c.st_re + zqValR c.st.1)) ^ 2) / (2 * zqValR c.st_mag) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hqd := hst_quad.2
    rw [zqValC_re] at hqd
    exact hqd
  have h2 : ‖(Complex.I * ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) /
        (2 * zqValC c.st) - zqValC c.dt) * d‖ ≤
      zqValR c.ddt / zqValR c.st_mag * zqValR c.r_q := by
    rw [norm_mul]
    have hle_half : zqValR c.ddt / (2 * zqValR c.st_mag) ≤ zqValR c.ddt / zqValR c.st_mag := by
      have hnn := div_nonneg pd.hddt_nn pd.hst_mag_pos.le
      rw [show zqValR c.ddt / (2 * zqValR c.st_mag) = (zqValR c.ddt / zqValR c.st_mag) / 2 by ring]
      linarith
    exact mul_le_mul (hdt_coeff.trans hle_half) hr_bd (norm_nonneg d)
      (div_nonneg pd.hddt_nn pd.hst_mag_pos.le)
  let dst_denZ := qadd c.st_re c.st.1
  let dst_numZ := qadd c.res_t (qadd m_difflinZ err_diffZ)
  have hden_p : qpos dst_denZ = true := qadd_pos pd.hst_re pd.hst.1
  have hnum_p : qpos dst_numZ = true := qadd_pos pd.hres_t (qadd_pos hm_difflin_p herr_diff_p)
  have hden_pos : 0 < zqValR dst_denZ := by
    dsimp [dst_denZ]; rw [qadd_spec pd.hst_re pd.hst.1]
    linarith [pd.hst_re_lb_pos, pd.hst_re_pos]
  let lhs_re_t := qadd (qmul (1, 2) (qadd c.res_t err_diffZ)) (qmul c.ddt c.r_q)
  let lhs_t1 := qmul lhs_re_t (qsq dst_denZ)
  let lhs_t2 := qmul (1, 2) (qsq dst_numZ)
  have hlhs_ret_p : qpos lhs_re_t = true :=
    qadd_pos (qmul_pos h1_2p (qadd_pos pd.hres_t herr_diff_p)) (qmul_pos pd.hddt pd.hr_q)
  have hlhs_t1_p : qpos lhs_t1 = true := qmul_pos hlhs_ret_p (qsq_pos hden_p)
  have hlhs_t2_p : qpos lhs_t2 = true := qmul_pos h1_2p (qsq_pos hnum_p)
  have hrhs_p : qpos (qmul (qmul c.et c.st_mag) (qsq dst_denZ)) = true :=
    qmul_pos (qmul_pos pd.het pd.hst_mag) (qsq_pos hden_p)
  have het_R := qle_spec (qadd_pos hlhs_t1_p hlhs_t2_p) hrhs_p het_chk
  have hlhs_ret_v : zqValR lhs_re_t = 1 / 2 * (zqValR c.res_t + zqValR err_diffZ) + zqValR c.ddt *
    zqValR c.r_q := by
    dsimp [lhs_re_t]
    rw [qadd_spec (qmul_pos h1_2p (qadd_pos pd.hres_t herr_diff_p)) (qmul_pos pd.hddt pd.hr_q),
      qmul_spec, qadd_spec pd.hres_t herr_diff_p, qmul_spec]; simp [zqValR]
  have hlhs_t1_v : zqValR lhs_t1 = zqValR lhs_re_t * zqValR dst_denZ ^ 2 := by
    dsimp [lhs_t1]; rw [qmul_spec, qsq_spec]
  have hlhs_t2_v : zqValR lhs_t2 = 1 / 2 * zqValR dst_numZ ^ 2 := by
    dsimp [lhs_t2]; rw [qmul_spec, qsq_spec]; simp [zqValR]
  rw [qadd_spec hlhs_t1_p hlhs_t2_p, hlhs_t1_v, hlhs_ret_v, hlhs_t2_v,
    qmul_spec, qmul_spec, qsq_spec] at het_R
  have hden_val : zqValR dst_denZ = zqValR c.st_re + zqValR c.st.1 := qadd_spec pd.hst_re pd.hst.1
  have hnum_val : zqValR dst_numZ =
      zqValR c.res_t + (zqValR m_difflinZ + zqValR err_diffZ) := by
    dsimp [dst_numZ];
    rw [qadd_spec pd.hres_t (qadd_pos hm_difflin_p herr_diff_p), qadd_spec hm_difflin_p herr_diff_p]
  have hcombine :
      ((zqValR c.res_t + zqValR err_diffZ) + (zqValR dst_numZ / zqValR dst_denZ) ^ 2) / (2 *
        zqValR c.st_mag) +
        zqValR c.ddt / zqValR c.st_mag * zqValR c.r_q ≤ zqValR c.et := by
    have hscale : 0 < zqValR c.st_mag * zqValR dst_denZ ^ 2 :=
      mul_pos pd.hst_mag_pos (sq_pos_of_pos hden_pos)
    rw [← sub_nonneg]
    have hid : zqValR c.et -
        (((zqValR c.res_t + zqValR err_diffZ) + (zqValR dst_numZ / zqValR dst_denZ) ^ 2) / (2 *
          zqValR c.st_mag) +
          zqValR c.ddt / zqValR c.st_mag * zqValR c.r_q) =
        (zqValR c.et * zqValR c.st_mag * zqValR dst_denZ ^ 2 -
          ((1 / 2 * (zqValR c.res_t + zqValR err_diffZ) + zqValR c.ddt * zqValR c.r_q) *
            zqValR dst_denZ ^ 2 +
            1 / 2 * zqValR dst_numZ ^ 2)) / (zqValR c.st_mag * zqValR dst_denZ ^ 2) := by
      field_simp [pd.hst_mag_pos.ne', hden_pos.ne']; ring
    rw [hid]
    exact div_nonneg (by linarith [het_R]) hscale.le
  calc ‖Complex.I * (st_ex - (zqValC c.st +
          ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) * d / (2 * zqValC c.st))) +
        (Complex.I * ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) / (2 *
          zqValC c.st) -
          zqValC c.dt) * d‖
      ≤ ‖Complex.I * (st_ex - (zqValC c.st +
          ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) * d / (2 * zqValC c.st)))‖ +
        ‖(Complex.I * ((zqValC c.w1 * zqValC dp1Z) / 2 - zqValC c.w0 * zqValC dp0Z) / (2 *
          zqValC c.st) -
          zqValC c.dt) * d‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = ((zqValR c.res_t + zqValR err_diffZ) + (zqValR dst_numZ / zqValR dst_denZ) ^ 2) /
          (2 * zqValR c.st_mag) + zqValR c.ddt / zqValR c.st_mag * zqValR c.r_q := by
        rw [hden_val, hnum_val]
    _ ≤ zqValR c.et := hcombine

private lemma m8_inv_gammaC_eq (c : M7CertZ) (hsgn : (c.sgn : ℝ) ^ 2 = 1)
    (C_sl : SL2C) (u gam_ex tau_ex : ℂ)
    (hgam_ex_sq : 4 * gam_ex ^ 2 = -(-Complex.exp (m8_p1 u)))
    (htau_ex_sq : tau_ex ^ 2 = -((-Complex.exp (m8_p1 u)) / 2 - -Complex.exp (m8_p0 u)))
    (t : ℝ) :
    invariantMap4 (fun i => m7_Lleft C_sl.1
      (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) •
        m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i))) =
    permInv4 (m7_perm12Equiv c.permIdx) (m8_gammaC (s1Phase4 t) u) := by
  let w0_ex : ℂ := -Complex.exp (m8_p0 u)
  let w1_ex : ℂ := -Complex.exp (m8_p1 u)
  let z_base : Fin 4 → Fin 4 → ℂ := m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex
  let e_h : ℂ := Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)
  have hlor : (fun i => m7_Lleft C_sl.1 (e_h • z_base (m7_perm12Equiv c.permIdx i))) =
      spinorPhi (C_sl, 1) • ((e_h • z_base) ∘ m7_perm12Equiv c.permIdx) := by
    ext i μ
    rw [← m7_spinorPhi_left_smul C_sl]
    rfl
  rw [hlor, invariantMap4_lorentz_invariant, invariantMap4_perm]
  have hsq : ∀ ζ : Fin 4 → ℂ, complexMinkowskiSq (e_h • ζ) = e_h ^ 2 * complexMinkowskiSq ζ := by
    intro ζ; simp [complexMinkowskiSq_explicit]; ring
  have heh2 : e_h ^ 2 = Complex.exp ((t : ℂ) * Complex.I) := by
    dsimp [e_h]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hinv_base : invariantMap4 (e_h • z_base) = m8_gammaC (s1Phase4 t) u := by
    have hb0 : invariantMap4 z_base = fun k => if k = 1 ∨ k = 5 then w1_ex else w0_ex :=
      m7_invariantMap4_symOppZ hsgn hgam_ex_sq htau_ex_sq
    ext k
    have hk : invariantMap4 (e_h • z_base) k = e_h ^ 2 * invariantMap4 z_base k := by
      rcases m7_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [invariantMap4, Pi.smul_apply, ← smul_sub]
          exact hsq _
    rw [hk, heh2, hb0]
    dsimp [m8_gammaC, s1Phase4, w0_ex, w1_ex]
    split_ifs <;> ring
  rw [hinv_base]

lemma m8_box_cert_sound (c : M7CertZ) (checkTB : Bool)
    (hc : m8_checkCertZ c checkTB = true) (u : ℂ)
    (hx0 : zqValR c.x0 ≤ u.re) (hx1 : u.re ≤ zqValR c.x1)
    (hy0 : zqValR c.y0 ≤ u.im) (hy1 : u.im ≤ zqValR c.y1) :
    m8_gammaC (s1Phase4 0) u ∈ invariantPermutedTube4 ∧
    (checkTB = true → ∀ t ∈ Set.Icc (0 : ℝ) (11 * Real.pi / 50),
      m8_gammaC (s1Phase4 t) u ∈ invariantPermutedTube4) := by
  dsimp [m8_checkCertZ] at hc
  rw [Bool.and_eq_true] at hc; obtain ⟨hc01234, hc_TB⟩ := hc
  rw [Bool.and_eq_true] at hc01234; obtain ⟨hc0123, hc_cor0⟩ := hc01234
  rw [Bool.and_eq_true] at hc0123; obtain ⟨hc012, hc_err0⟩ := hc0123
  rw [Bool.and_eq_true] at hc012; obtain ⟨hc01, hc_A⟩ := hc012
  rw [Bool.and_eq_true] at hc01; obtain ⟨hc_pos, hc_alg⟩ := hc01
  have pd := m7_checkPos_data hc_pos
  have h0_1p : qpos (0, 1) = true := by decide
  have hc0_1 : zqValR (0, 1) = 0 := by simp [zqValR]
  obtain ⟨hr_bd, hC_det, hdp0Z_p, hdp1Z_p, -, -, hw0_quad, hw1_quad, hw0_lin, hw1_lin⟩ :=
    m8_checkAlg_w_err pd hc_alg u hx0 hx1 hy0 hy1
  obtain ⟨hgam_ex_sq, hgam_err⟩ := m8_checkAlg_gam_err pd hc_alg u hr_bd hdp1Z_p hw1_quad hw1_lin
  obtain ⟨htau_ex_sq, htau_err⟩ :=
    m8_checkAlg_tau_err pd hc_alg u hr_bd hdp0Z_p hdp1Z_p hw0_quad hw1_quad hw0_lin hw1_lin
  let C_sl : SL2C := ⟨!![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11], hC_det⟩
  let w0_ex : ℂ := -Complex.exp (m8_p0 u)
  let w1_ex : ℂ := -Complex.exp (m8_p1 u)
  let gam_ex : ℂ := m7_mySqrt (-w1_ex) / 2
  let tau_ex : ℂ := Complex.I * m7_mySqrt (w1_ex / 2 - w0_ex)
  have hinv_gammaC : ∀ (t : ℝ),
      invariantMap4 (fun i => m7_Lleft C_sl.1
        (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) •
          m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i))) =
      permInv4 (m7_perm12Equiv c.permIdx) (m8_gammaC (s1Phase4 t) u) :=
    fun t => m8_inv_gammaC_eq c pd.hsgn C_sl u gam_ex tau_ex hgam_ex_sq htau_ex_sq t
  have hft0 : (fun i => m7_Lleft C_sl.1
      ((1 : ℂ) • m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i))) ∈
      forward_tube_n 4 := by
    have h1q : zq2Pos ((1, 1), (0, 1)) := ⟨by decide, by decide⟩
    have h1eq : zqValC ((1, 1), (0, 1)) = 1 := by simp [zqValC, zqValR]
    change (fun i => m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
      ((1 : ℂ) • m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i))) ∈
      forward_tube_n 4
    exact m7_box_phase_mem_FT4 (ey := (c.ey00, c.ey01, c.ey02, c.ey03)) pd h1q h0_1p
      (le_of_eq hc0_1.symm)
      pd.hey00 pd.hey01 pd.hey02 pd.hey03 pd.hey00_nn pd.hey01_nn pd.hey02_nn pd.hey03_nn
      hc_A hc_err0 hc_cor0 rfl hx0 hx1 hy0 hy1 hr_bd hgam_err htau_err norm_one
      (by rw [h1eq, sub_self, norm_zero, hc0_1])
  have hmem_0 : m8_gammaC (s1Phase4 0) u ∈ invariantPermutedTube4 := by
    have h1eq : Complex.exp (((0 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by simp
    have hpet : permInv4 (m7_perm12Equiv c.permIdx) (m8_gammaC (s1Phase4 0) u) ∈
        invariantExtendedTube4 := by
      rw [← hinv_gammaC 0, h1eq, invariantExtendedTube4_eq_image_forward_tube]
      exact ⟨_, hft0, rfl⟩
    rw [invariantPermutedTube4_eq_union_perm]
    exact Set.mem_iUnion.mpr ⟨m7_perm12Equiv c.permIdx, hpet⟩
  refine ⟨hmem_0, fun hTB => ?_⟩
  simp only [hTB, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc_TB
  let tB := 11 * Real.pi / 50
  let phB : ℂ := Complex.exp (((tB / 2 : ℝ) : ℂ) * Complex.I)
  have hphB_norm : ‖phB‖ = 1 := Complex.norm_exp_ofReal_mul_I (tB / 2)
  have hphB_err : ‖phB - zqValC m8_eb_Z‖ ≤ zqValR m8_eps_eb_Z := by
    have htB2 : tB / 2 = 11 * Real.pi / 100 := by dsimp [tB]; ring
    simpa [phB, htB2] using m8_eb_approx
  have heb_p : zq2Pos m8_eb_Z := ⟨by decide, by decide⟩
  have heps_eb_p : qpos m8_eps_eb_Z = true := by decide
  have heps_eb_nn : 0 ≤ zqValR m8_eps_eb_Z := by simp [m8_eps_eb_Z, zqValR]
  let Cmat : Matrix (Fin 2) (Fin 2) ℂ := C_sl.1
  have hftB : (fun i => m7_Lleft Cmat
      (phB • m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i))) ∈
      forward_tube_n 4 := by
    change (fun i => m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
      (phB • m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i))) ∈
      forward_tube_n 4
    exact m7_box_phase_mem_FT4 (ey := (c.eyB0, c.eyB1, c.eyB2, c.eyB3)) pd heb_p heps_eb_p
      heps_eb_nn
      pd.heyB0 pd.heyB1 pd.heyB2 pd.heyB3 pd.heyB0_nn pd.heyB1_nn pd.heyB2_nn pd.heyB3_nn
      hc_A hc_TB.1 hc_TB.2 rfl hx0 hx1 hy0 hy1 hr_bd hgam_err htau_err hphB_norm hphB_err
  intro t ht
  obtain ⟨hα, hβ, hsum, hph_t⟩ := m8_t_cone_interp ht.1 ht.2
  let z_rot_t : Fin 4 → Fin 4 → ℂ := fun i => m7_Lleft Cmat
    (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) •
      m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i))
  have hft_t : z_rot_t ∈ forward_tube_n 4 := by
    intro i hi
    let z0 := fun r => m7_Lleft Cmat ((1 : ℂ) • m7_symOppZ (c.sgn :
      ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx r))
    let zB := fun r => m7_Lleft Cmat (phB • m7_symOppZ (c.sgn :
      ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx r))
    let α := Real.sin ((11 * Real.pi / 50 - t) / 2) / Real.sin (11 * Real.pi / 50 / 2)
    let β := Real.sin (t / 2) / Real.sin (11 * Real.pi / 50 / 2)
    have hdiff_t : z_rot_t i - z_rot_t ⟨i.val + 1, hi⟩ =
        ((α : ℝ) : ℂ) • (z0 i - z0 ⟨i.val + 1, hi⟩) + ((β : ℝ) : ℂ) • (zB i - zB ⟨i.val + 1,
          hi⟩) := by
      let vdiff := m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i) -
        m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx ⟨i.val + 1, hi⟩)
      have hzrot : z_rot_t i - z_rot_t ⟨i.val + 1, hi⟩ =
          m7_Lleft Cmat (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) • vdiff) := by
        dsimp [z_rot_t, vdiff]; rw [← m7_Lleft_sub Cmat, ← smul_sub]
      have hz0 : z0 i - z0 ⟨i.val + 1, hi⟩ = m7_Lleft Cmat ((1 : ℂ) • vdiff) := by
        dsimp [z0, vdiff]; rw [← m7_Lleft_sub Cmat, ← smul_sub]
      have hzB : zB i - zB ⟨i.val + 1, hi⟩ = m7_Lleft Cmat (phB • vdiff) := by
        dsimp [zB, vdiff]; rw [← m7_Lleft_sub Cmat, ← smul_sub]
      rw [hzrot, hz0, hzB]
      have hLHS : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) • vdiff =
          (((α : ℝ) : ℂ) * (1 : ℂ)) • vdiff + (((β : ℝ) : ℂ) * phB) • vdiff := by
        rw [← add_smul]; congr 1
      rw [hLHS, m7_Lleft_add Cmat, m7_Lleft_smul Cmat, m7_Lleft_smul Cmat]
      ext μ
      simp only [m7_Lleft_smul Cmat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have him_t : (fun μ => -((z_rot_t i - z_rot_t ⟨i.val + 1, hi⟩) μ).im) =
        α • (fun μ => -((z0 i - z0 ⟨i.val + 1, hi⟩) μ).im) +
        β • (fun μ => -((zB i - zB ⟨i.val + 1, hi⟩) μ).im) := by
      ext μ
      rw [hdiff_t]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      ring
    change (fun μ => -((z_rot_t i - z_rot_t ⟨i.val + 1, hi⟩) μ).im) ∈ forward_light_cone
    rw [him_t]
    exact m7_flc_lincomb hα hβ hsum (hft0 i hi) (hftB i hi)
  have hpet : permInv4 (m7_perm12Equiv c.permIdx) (m8_gammaC (s1Phase4 t) u) ∈
      invariantExtendedTube4 := by
    rw [← hinv_gammaC t, invariantExtendedTube4_eq_image_forward_tube]
    exact ⟨z_rot_t, hft_t, rfl⟩
  rw [invariantPermutedTube4_eq_union_perm]
  exact Set.mem_iUnion.mpr ⟨m7_perm12Equiv c.permIdx, hpet⟩

lemma m8_arc_bounds_pos {a b t s lo hi : ℝ} (htsq : t ^ 2 + s ^ 2 = 1)
    (ht0 : 0 ≤ t) (hs0 : a ≤ s) (hs1 : s ≤ b) (_hlo0 : 0 ≤ lo) (_hhi0 : 0 ≤ hi)
    (hlo_a : lo ^ 2 + a ^ 2 ≤ 1) (hlo_b : lo ^ 2 + b ^ 2 ≤ 1)
    (hhi_sq : (1 ≤ hi ^ 2 ∧ a ≤ 0 ∧ 0 ≤ b) ∨ (0 ≤ a ∧ 1 ≤ hi ^ 2 + a ^ 2) ∨ (b ≤ 0 ∧
      1 ≤ hi ^ 2 + b ^ 2)) :
    lo ≤ t ∧ t ≤ hi := by
  have hs_le : s ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
    by_cases hsgn : s ≤ 0
    · exact le_trans (by nlinarith) (le_max_left _ _)
    · exact le_trans (by nlinarith) (le_max_right _ _)
  have hlo_t : lo ^ 2 ≤ t ^ 2 := by
    rcases le_max_iff.mp hs_le with ha | hb <;> linarith
  have hlo_le : lo ≤ t := by nlinarith
  have hhi_le : t ≤ hi := by
    rcases hhi_sq with ⟨_h1, _, _⟩ | ⟨_ha0, _ha1⟩ | ⟨_hb0, _hb1⟩
    · have : t ^ 2 ≤ hi ^ 2 := by nlinarith
      nlinarith
    · have : a ^ 2 ≤ s ^ 2 := by nlinarith
      have : t ^ 2 ≤ hi ^ 2 := by linarith
      nlinarith
    · have : b ^ 2 ≤ s ^ 2 := by nlinarith
      have : t ^ 2 ≤ hi ^ 2 := by linarith
      nlinarith
  exact ⟨hlo_le, hhi_le⟩

private lemma m8_sph_right_a (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (_hR : (71 / 100 : ℝ) ≤ u.re) (_hy_lo : -(71 / 100 : ℝ) ≤ u.im) (_h_split : u.im ≤
      (-89 / 500 : ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.im ≤ (-111 / 250 : ℝ)
  · by_cases hs : u.im ≤ (-311 / 500 : ℝ)
    · exact ⟨m8_sphC0, m8_sphC0_ok, by
        have harc := m8_arc_bounds_pos (a := (-71 / 100 : ℝ)) (b := (-311 / 500 : ℝ)) (t := u.re)
          (s := u.im) (lo := (7041 / 10000 : ℝ)) (hi := (979 / 1250 : ℝ)) hnorm_eq
          (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
          (by norm_num) (by
                norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
        norm_num [m8_sphC0, zqValR] at harc ⊢
        refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (-311 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (-533 / 1000 : ℝ)
      · exact ⟨m8_sphC1, m8_sphC1_ok, by
          have harc := m8_arc_bounds_pos (a := (-311 / 500 : ℝ)) (b := (-533 / 1000 : ℝ))
            (t := u.re) (s := u.im) (lo := (7829 / 10000 : ℝ)) (hi := (8463 / 10000 : ℝ)) hnorm_eq
            (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
            (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC1, zqValR] at harc ⊢
          refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (-533 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC2, m8_sphC2_ok, by
          have harc := m8_arc_bounds_pos (a := (-533 / 1000 : ℝ)) (b := (-111 / 250 : ℝ))
            (t := u.re) (s := u.im) (lo := (423 / 500 : ℝ)) (hi := (4481 / 5000 : ℝ)) hnorm_eq
            (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
            (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC2, zqValR] at harc ⊢
          refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
  · have hs' : (-111 / 250 : ℝ) ≤ u.im := le_of_not_ge hs
    by_cases hs : u.im ≤ (-71 / 200 : ℝ)
    · exact ⟨m8_sphC3, m8_sphC3_ok, by
        have harc := m8_arc_bounds_pos (a := (-111 / 250 : ℝ)) (b := (-71 / 200 : ℝ)) (t := u.re)
          (s := u.im) (lo := (8959 / 10000 : ℝ)) (hi := (187 / 200 : ℝ)) hnorm_eq
          (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
          (by norm_num) (by
                norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
        norm_num [m8_sphC3, zqValR] at harc ⊢
        refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (-71 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (-267 / 1000 : ℝ)
      · exact ⟨m8_sphC4, m8_sphC4_ok, by
          have harc := m8_arc_bounds_pos (a := (-71 / 200 : ℝ)) (b := (-267 / 1000 : ℝ)) (t := u.re)
            (s := u.im) (lo := (9347 / 10000 : ℝ)) (hi := (4819 / 5000 : ℝ)) hnorm_eq
            (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
            (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC4, zqValR] at harc ⊢
          refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (-267 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC5, m8_sphC5_ok, by
          have harc := m8_arc_bounds_pos (a := (-267 / 1000 : ℝ)) (b := (-89 / 500 : ℝ)) (t := u.re)
            (s := u.im) (lo := (1927 / 2000 : ℝ)) (hi := (4921 / 5000 : ℝ)) hnorm_eq
            (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
            (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC5, zqValR] at harc ⊢
          refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩

private lemma m8_sph_right_b (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (_hR : (71 / 100 : ℝ) ≤ u.re) (_h_split : (-89 / 500 : ℝ) ≤ u.im) (_hy_hi : u.im ≤ (71 / 100 :
      ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.im ≤ (71 / 200 : ℝ)
  · by_cases hs : u.im ≤ (0 : ℝ)
    · exact ⟨m8_sphC6, m8_sphC6_ok, by
        have harc := m8_arc_bounds_pos (a := (-89 / 500 : ℝ)) (b := (0 : ℝ)) (t := u.re) (s := u.im)
          (lo := (9839 / 10000 : ℝ)) (hi := (10001 / 10000 : ℝ)) hnorm_eq
          (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
          (by norm_num) (by
                norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
        norm_num [m8_sphC6, zqValR] at harc ⊢
        refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (0 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (177 / 1000 : ℝ)
      · exact ⟨m8_sphC7, m8_sphC7_ok, by
          have harc := m8_arc_bounds_pos (a := (0 : ℝ)) (b := (177 / 1000 : ℝ)) (t := u.re)
            (s := u.im) (lo := (9841 / 10000 : ℝ)) (hi := (10001 / 10000 : ℝ)) hnorm_eq
            (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
            (by norm_num) (by
                  norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
          norm_num [m8_sphC7, zqValR] at harc ⊢
          refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (177 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC8, m8_sphC8_ok, by
          have harc := m8_arc_bounds_pos (a := (177 / 1000 : ℝ)) (b := (71 / 200 : ℝ)) (t := u.re)
            (s := u.im) (lo := (9347 / 10000 : ℝ)) (hi := (2461 / 2500 : ℝ)) hnorm_eq
            (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
            (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC8, zqValR] at harc ⊢
          refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
  · have hs' : (71 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
    by_cases hs : u.im ≤ (133 / 250 : ℝ)
    · by_cases hs : u.im ≤ (443 / 1000 : ℝ)
      · exact ⟨m8_sphC9, m8_sphC9_ok, by
          have harc := m8_arc_bounds_pos (a := (71 / 200 : ℝ)) (b := (443 / 1000 : ℝ)) (t := u.re)
            (s := u.im) (lo := (2241 / 2500 : ℝ)) (hi := (187 / 200 : ℝ)) hnorm_eq
            (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
            (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC9, zqValR] at harc ⊢
          refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (443 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC10, m8_sphC10_ok, by
          have harc := m8_arc_bounds_pos (a := (443 / 1000 : ℝ)) (b := (133 / 250 : ℝ)) (t := u.re)
            (s := u.im) (lo := (4233 / 5000 : ℝ)) (hi := (8967 / 10000 : ℝ)) hnorm_eq
            (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
            (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC10, zqValR] at harc ⊢
          refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
    · have hs' : (133 / 250 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (621 / 1000 : ℝ)
      · exact ⟨m8_sphC11, m8_sphC11_ok, by
          have harc := m8_arc_bounds_pos (a := (133 / 250 : ℝ)) (b := (621 / 1000 : ℝ)) (t := u.re)
            (s := u.im) (lo := (7837 / 10000 : ℝ)) (hi := (8469 / 10000 : ℝ)) hnorm_eq
            (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
            (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC11, zqValR] at harc ⊢
          refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩
      · have hs' : (621 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC12, m8_sphC12_ok, by
          have harc := m8_arc_bounds_pos (a := (621 / 1000 : ℝ)) (b := (71 / 100 : ℝ)) (t := u.re)
            (s := u.im) (lo := (7041 / 10000 : ℝ)) (hi := (98 / 125 : ℝ)) hnorm_eq
            (by linarith : (0 : ℝ) ≤ u.re) (by linarith) (by linarith) (by norm_num) (by norm_num)
            (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC12, zqValR] at harc ⊢
          refine ⟨by linarith [harc.1], by linarith [harc.2], by linarith, by linarith⟩⟩

lemma m8_sph_right (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (h1 : (71 / 100 : ℝ) ≤ u.re) (h2 : -(71 / 100 : ℝ) ≤ u.im) (h3 : u.im ≤ (71 / 100 : ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.im ≤ (-89 / 500 : ℝ)
  · exact m8_sph_right_a u hnorm_eq h1 h2 hs
  · exact m8_sph_right_b u hnorm_eq h1 (le_of_not_ge hs) h3

lemma m8_sph_left_a (u : ℂ) (hnorm_eq : u.re ^ 2 + u.im ^ 2 = 1)
    (_hL : u.re ≤ -(71 / 100 : ℝ)) (_hy_lo : -(71 / 100 : ℝ) ≤ u.im) (_h_split : u.im ≤
      (443 / 1000 : ℝ)) :
    ∃ c : M7CertZ, m8_checkCertZ c true = true ∧
      zqValR c.x0 ≤ u.re ∧ u.re ≤ zqValR c.x1 ∧
      zqValR c.y0 ≤ u.im ∧ u.im ≤ zqValR c.y1 := by
  by_cases hs : u.im ≤ (-89 / 500 : ℝ)
  · by_cases hs : u.im ≤ (-533 / 1000 : ℝ)
    · exact ⟨m8_sphC30, m8_sphC30_ok, by
        have harc := m8_arc_bounds_pos (a := (-71 / 100 : ℝ)) (b := (-533 / 1000 : ℝ)) (t := -u.re)
          (s := u.im) (lo := (7041 / 10000 : ℝ)) (hi := (8463 / 10000 : ℝ))
          (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
          (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
        norm_num [m8_sphC30, zqValR] at harc ⊢
        refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
    · have hs' : (-533 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (-71 / 200 : ℝ)
      · exact ⟨m8_sphC31, m8_sphC31_ok, by
          have harc := m8_arc_bounds_pos (a := (-533 / 1000 : ℝ)) (b := (-71 / 200 : ℝ))
            (t := -u.re) (s := u.im) (lo := (423 / 500 : ℝ)) (hi := (187 / 200 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC31, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
      · have hs' : (-71 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC32, m8_sphC32_ok, by
          have harc := m8_arc_bounds_pos (a := (-71 / 200 : ℝ)) (b := (-89 / 500 : ℝ)) (t := -u.re)
            (s := u.im) (lo := (9347 / 10000 : ℝ)) (hi := (4921 / 5000 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC32, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
  · have hs' : (-89 / 500 : ℝ) ≤ u.im := le_of_not_ge hs
    by_cases hs : u.im ≤ (177 / 1000 : ℝ)
    · by_cases hs : u.im ≤ (0 : ℝ)
      · exact ⟨m8_sphC33, m8_sphC33_ok, by
          have harc := m8_arc_bounds_pos (a := (-89 / 500 : ℝ)) (b := (0 : ℝ)) (t := -u.re)
            (s := u.im) (lo := (9839 / 10000 : ℝ)) (hi := (10001 / 10000 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
          norm_num [m8_sphC33, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
      · have hs' : (0 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC34, m8_sphC34_ok, by
          have harc := m8_arc_bounds_pos (a := (0 : ℝ)) (b := (177 / 1000 : ℝ)) (t := -u.re)
            (s := u.im) (lo := (9841 / 10000 : ℝ)) (hi := (10001 / 10000 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
          norm_num [m8_sphC34, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
    · have hs' : (177 / 1000 : ℝ) ≤ u.im := le_of_not_ge hs
      by_cases hs : u.im ≤ (71 / 200 : ℝ)
      · exact ⟨m8_sphC35, m8_sphC35_ok, by
          have harc := m8_arc_bounds_pos (a := (177 / 1000 : ℝ)) (b := (71 / 200 : ℝ)) (t := -u.re)
            (s := u.im) (lo := (9347 / 10000 : ℝ)) (hi := (2461 / 2500 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC35, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩
      · have hs' : (71 / 200 : ℝ) ≤ u.im := le_of_not_ge hs
        exact ⟨m8_sphC36, m8_sphC36_ok, by
          have harc := m8_arc_bounds_pos (a := (71 / 200 : ℝ)) (b := (443 / 1000 : ℝ)) (t := -u.re)
            (s := u.im) (lo := (2241 / 2500 : ℝ)) (hi := (187 / 200 : ℝ))
            (by rw [neg_sq]; exact hnorm_eq) (by linarith : (0 : ℝ) ≤ -u.re) (by linarith)
            (by linarith) (by norm_num) (by norm_num) (by norm_num) (by
                norm_num) (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
          norm_num [m8_sphC36, zqValR] at harc ⊢
          refine ⟨by linarith [harc.2], by linarith [harc.1], by linarith, by linarith⟩⟩

end

end QFT
