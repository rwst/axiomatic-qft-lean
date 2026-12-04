import QFT.Envelope.FourPoint.Base
import QFT.Envelope.FourPoint.SymmetricPatchA
import QFT.Envelope.FourPoint.OuterDomain
import QFT.Envelope.FourPoint.NegRealOrthant
import QFT.Envelope.FourPoint.PatchB.Soundness

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Filter Complex Matrix
namespace QFT
noncomputable section

private lemma m7_checkAlg_w_err {c : M7CertZ} (pd : M7PosData c)
    (hc_alg : m7_checkAlg c = true) (u : ℂ)
    (hx0 : zqValR c.x0 ≤ u.re) (hx1 : u.re ≤ zqValR c.x1)
    (hy0 : zqValR c.y0 ≤ u.im) (hy1 : u.im ≤ zqValR c.y1) :
    let d : ℂ := u - zqValC c.uc
    let w0_ex : ℂ := -Complex.exp (m7_p0 u)
    let w1_ex : ℂ := -Complex.exp (m7_p1 u)
    ‖d‖ ≤ zqValR c.r_q ∧
    (!![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]).det = 1 ∧
    zq2Pos (m7_dp0Z c.uc) ∧ zq2Pos (m7_dp1Z c.uc) ∧
    ‖zqValC (m7_dp0Z c.uc)‖ ≤ zqValR c.m_dp0 ∧
    ‖zqValC (m7_dp1Z c.uc)‖ ≤ zqValR c.m_dp1 ∧
    ‖w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC (m7_dp0Z c.uc) * d)‖ ≤ zqValR c.ew0 ∧
    ‖w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC (m7_dp1Z c.uc) * d)‖ ≤ zqValR c.ew1 ∧
    ‖w0_ex - zqValC c.w0‖ ≤ zqValR c.m_w0 * (zqValR c.m_dp0 * zqValR c.r_q) + zqValR c.ew0 ∧
    ‖w1_ex - zqValC c.w1‖ ≤ zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1 := by
  dsimp only [m7_checkAlg] at hc_alg
  simp only [Bool.and_eq_true, and_assoc] at hc_alg
  rcases hc_alg with ⟨
    hr_sq_le, hdet_chk,
    hp0_bd, hp1_bd, hdp0_bd, hdp1_bd,
    hB0_le1, hB1_le1,
    hdw0_bd, hdw1_bd, hmw0_bd, hmw1_bd,
    hew0_chk, hew1_chk, _⟩
  have h9_200p : qpos (9, 200) = true := by decide
  have h0_1p : qpos (0, 1) = true := by decide
  have h1_1p : qpos (1, 1) = true := by decide
  have hc9_200 : zqValR (9, 200) = 9 / 200 := by simp [zqValR]
  have hc0_1 : zqValR (0, 1) = 0 := by simp [zqValR]
  have hc1_1 : zqValR (1, 1) = 1 := by simp [zqValR]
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
  let c17 : ZQ2 := ((17, 100), (3, 100))
  let c23 : ZQ2 := ((-23, 100), (3, 100))
  let c9 : ZQ2 := ((9, 200), (0, 1))
  have hc17p : zq2Pos c17 := ⟨by decide, by decide⟩
  have hc23p : zq2Pos c23 := ⟨by decide, by decide⟩
  have hc9p : zq2Pos c9 := ⟨by decide, by decide⟩
  let p0Z := zqAdd (zqMul c17 c.uc) (zqMul c9 (zqMul c.uc c.uc))
  let p1Z := zqAdd (zqMul c23 c.uc) (zqMul c9 (zqMul c.uc c.uc))
  let dp0Z := m7_dp0Z c.uc
  let dp1Z := m7_dp1Z c.uc
  have hp0Z_p : zq2Pos p0Z :=
    zq2Add_pos (zq2Mul_pos hc17p pd.huc) (zq2Mul_pos hc9p (zq2Mul_pos pd.huc pd.huc))
  have hp1Z_p : zq2Pos p1Z :=
    zq2Add_pos (zq2Mul_pos hc23p pd.huc) (zq2Mul_pos hc9p (zq2Mul_pos pd.huc pd.huc))
  have hdp0Z_p : zq2Pos dp0Z := zq2Add_pos hc17p (zq2Scale_pos (by decide) (zq2Mul_pos hc9p pd.huc))
  have hdp1Z_p : zq2Pos dp1Z := zq2Add_pos hc23p (zq2Scale_pos (by decide) (zq2Mul_pos hc9p pd.huc))
  have hp0_val : zqValC p0Z = m7_p0 (zqValC c.uc) := by
    dsimp [p0Z, m7_p0]
    rw [zq2Add_val (zq2Mul_pos hc17p pd.huc) (zq2Mul_pos hc9p (zq2Mul_pos pd.huc pd.huc)),
      zq2Mul_val hc17p pd.huc, zq2Mul_val hc9p (zq2Mul_pos pd.huc pd.huc), zq2Mul_val pd.huc pd.huc]
    simp [c17, c9, zqValC, zqValR]; ring
  have hp1_val : zqValC p1Z = m7_p1 (zqValC c.uc) := by
    dsimp [p1Z, m7_p1]
    rw [zq2Add_val (zq2Mul_pos hc23p pd.huc) (zq2Mul_pos hc9p (zq2Mul_pos pd.huc pd.huc)),
      zq2Mul_val hc23p pd.huc, zq2Mul_val hc9p (zq2Mul_pos pd.huc pd.huc), zq2Mul_val pd.huc pd.huc]
    simp [c23, c9, zqValC, zqValR]; ring
  have hdp0_val : m7_p0 u = zqValC p0Z + zqValC dp0Z * d + ((9 / 200 : ℝ) : ℂ) * d ^ 2 := by
    have hdp : zqValC dp0Z = ((17 / 100 : ℂ) + (3 / 100 : ℂ) * Complex.I) + 2 * (9 / 200 : ℂ) *
      zqValC c.uc := by
      dsimp [dp0Z, m7_dp0Z]
      rw [zq2Add_val hc17p (zq2Scale_pos (by decide) (zq2Mul_pos hc9p pd.huc)),
        zqScale_spec, zq2Mul_val hc9p pd.huc]
      simp [c17, c9, zqValC, zqValR]; ring
    have hu_eq : u = zqValC c.uc + d := by dsimp [d]; ring
    rw [hu_eq, hp0_val, hdp]
    dsimp [m7_p0]; push_cast; ring
  have hdp1_val : m7_p1 u = zqValC p1Z + zqValC dp1Z * d + ((9 / 200 : ℝ) : ℂ) * d ^ 2 := by
    have hdp : zqValC dp1Z = ((-23 / 100 : ℂ) + (3 / 100 : ℂ) * Complex.I) + 2 * (9 / 200 : ℂ) *
      zqValC c.uc := by
      dsimp [dp1Z, m7_dp1Z]
      rw [zq2Add_val hc23p (zq2Scale_pos (by decide) (zq2Mul_pos hc9p pd.huc)),
        zqScale_spec, zq2Mul_val hc9p pd.huc]
      simp [c23, c9, zqValC, zqValR]; ring
    have hu_eq : u = zqValC c.uc + d := by dsimp [d]; ring
    rw [hu_eq, hp1_val, hdp]
    dsimp [m7_p1]; push_cast; ring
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
  have hB0_pos : qpos (qadd (qmul c.m_dp0 c.r_q) (qmul (9, 200) (qsq c.r_q))) = true :=
    qadd_pos (qmul_pos pd.hm_dp0 pd.hr_q) (qmul_pos h9_200p (qsq_pos pd.hr_q))
  have hB1_pos : qpos (qadd (qmul c.m_dp1 c.r_q) (qmul (9, 200) (qsq c.r_q))) = true :=
    qadd_pos (qmul_pos pd.hm_dp1 pd.hr_q) (qmul_pos h9_200p (qsq_pos pd.hr_q))
  have hB0_R : zqValR c.m_dp0 * zqValR c.r_q + (9 / 200 : ℝ) * zqValR c.r_q ^ 2 ≤ 1 := by
    have h := qle_spec hB0_pos h1_1p hB0_le1
    rw [qadd_spec (qmul_pos pd.hm_dp0 pd.hr_q) (qmul_pos h9_200p (qsq_pos pd.hr_q)),
      qmul_spec, qmul_spec, qsq_spec, hc9_200, hc1_1] at h
    exact h
  have hB1_R : zqValR c.m_dp1 * zqValR c.r_q + (9 / 200 : ℝ) * zqValR c.r_q ^ 2 ≤ 1 := by
    have h := qle_spec hB1_pos h1_1p hB1_le1
    rw [qadd_spec (qmul_pos pd.hm_dp1 pd.hr_q) (qmul_pos h9_200p (qsq_pos pd.hr_q)),
      qmul_spec, qmul_spec, qsq_spec, hc9_200, hc1_1] at h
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
  let w0_ex : ℂ := -Complex.exp (m7_p0 u)
  let w1_ex : ℂ := -Complex.exp (m7_p1 u)
  have hw0_quad : ‖w0_ex - (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)‖ ≤ zqValR c.ew0 := by
    have hq := m7_neg_exp_quad_err pd.hm_p0_nn pd.hm_p0_le1 hp0_norm pd.hm_dp0_nn hdp0_norm
      pd.hr_q_pos.le hr_bd pd.hdw0_nn hdw0_R hB0_R
    have hew0_R := m7_ew_bound pd.hm_p0 pd.hm_dp0 pd.hr_q pd.hdw0 pd.hm_w0 pd.hew0 hew0_chk
    have hE_le : ‖zqValC c.w0‖ + zqValR c.dw0 + zqValR c.m_p0 ^ 5 / 100 ≤
        zqValR c.m_w0 + (zqValR c.dw0 + 1 / 100 * zqValR c.m_p0 ^ 5) := by linarith
    have hnonneg : 0 ≤ (9 / 200 : ℝ) * zqValR c.r_q ^ 2 +
        (3 / 4 : ℝ) * (zqValR c.m_dp0 * zqValR c.r_q + 9 / 200 * zqValR c.r_q ^ 2) ^ 2 := by
          positivity
    have hw_ex_eq : w0_ex = -Complex.exp (zqValC p0Z + (zqValC dp0Z * d + ((9 / 200 : ℝ) : ℂ) *
      d ^ 2)) := by
      dsimp [w0_ex]; rw [hdp0_val]; ring_nf
    rw [hw_ex_eq]
    calc ‖-Complex.exp (zqValC p0Z + (zqValC dp0Z * d + ((9 / 200 : ℝ) : ℂ) * d ^ 2)) -
          (zqValC c.w0 + zqValC c.w0 * zqValC dp0Z * d)‖
        ≤ (zqValR c.dw0 + zqValR c.m_p0 ^ 5 / 100) * (1 + zqValR c.m_dp0 * zqValR c.r_q) +
            (‖zqValC c.w0‖ + zqValR c.dw0 + zqValR c.m_p0 ^ 5 / 100) *
              ((9 / 200 : ℝ) * zqValR c.r_q ^ 2 +
                (3 / 4 : ℝ) * (zqValR c.m_dp0 * zqValR c.r_q + (9 / 200 : ℝ) *
                  zqValR c.r_q ^ 2) ^ 2) := hq
      _ ≤ (zqValR c.dw0 + 1 / 100 * zqValR c.m_p0 ^ 5) * (1 + zqValR c.m_dp0 * zqValR c.r_q) +
            (zqValR c.m_w0 + (zqValR c.dw0 + 1 / 100 * zqValR c.m_p0 ^ 5)) *
              (9 / 200 * zqValR c.r_q ^ 2 +
                3 / 4 * (zqValR c.m_dp0 * zqValR c.r_q + 9 / 200 * zqValR c.r_q ^ 2) ^ 2) := by
          have h1 : (zqValR c.dw0 + zqValR c.m_p0 ^ 5 / 100) * (1 + zqValR c.m_dp0 * zqValR c.r_q) =
              (zqValR c.dw0 + 1 / 100 * zqValR c.m_p0 ^ 5) * (1 + zqValR c.m_dp0 *
                zqValR c.r_q) := by ring
          have h2 := mul_le_mul_of_nonneg_right hE_le hnonneg
          linarith
      _ ≤ zqValR c.ew0 := hew0_R
  have hw1_quad : ‖w1_ex - (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)‖ ≤ zqValR c.ew1 := by
    have hq := m7_neg_exp_quad_err pd.hm_p1_nn pd.hm_p1_le1 hp1_norm pd.hm_dp1_nn hdp1_norm
      pd.hr_q_pos.le hr_bd pd.hdw1_nn hdw1_R hB1_R
    have hew1_R := m7_ew_bound pd.hm_p1 pd.hm_dp1 pd.hr_q pd.hdw1 pd.hm_w1 pd.hew1 hew1_chk
    have hE_le : ‖zqValC c.w1‖ + zqValR c.dw1 + zqValR c.m_p1 ^ 5 / 100 ≤
        zqValR c.m_w1 + (zqValR c.dw1 + 1 / 100 * zqValR c.m_p1 ^ 5) := by linarith
    have hnonneg : 0 ≤ (9 / 200 : ℝ) * zqValR c.r_q ^ 2 +
        (3 / 4 : ℝ) * (zqValR c.m_dp1 * zqValR c.r_q + 9 / 200 * zqValR c.r_q ^ 2) ^ 2 := by
          positivity
    have hw_ex_eq : w1_ex = -Complex.exp (zqValC p1Z + (zqValC dp1Z * d + ((9 / 200 : ℝ) : ℂ) *
      d ^ 2)) := by
      dsimp [w1_ex]; rw [hdp1_val]; ring_nf
    rw [hw_ex_eq]
    calc ‖-Complex.exp (zqValC p1Z + (zqValC dp1Z * d + ((9 / 200 : ℝ) : ℂ) * d ^ 2)) -
          (zqValC c.w1 + zqValC c.w1 * zqValC dp1Z * d)‖
        ≤ (zqValR c.dw1 + zqValR c.m_p1 ^ 5 / 100) * (1 + zqValR c.m_dp1 * zqValR c.r_q) +
            (‖zqValC c.w1‖ + zqValR c.dw1 + zqValR c.m_p1 ^ 5 / 100) *
              ((9 / 200 : ℝ) * zqValR c.r_q ^ 2 +
                (3 / 4 : ℝ) * (zqValR c.m_dp1 * zqValR c.r_q + (9 / 200 : ℝ) *
                  zqValR c.r_q ^ 2) ^ 2) := hq
      _ ≤ (zqValR c.dw1 + 1 / 100 * zqValR c.m_p1 ^ 5) * (1 + zqValR c.m_dp1 * zqValR c.r_q) +
            (zqValR c.m_w1 + (zqValR c.dw1 + 1 / 100 * zqValR c.m_p1 ^ 5)) *
              (9 / 200 * zqValR c.r_q ^ 2 +
                3 / 4 * (zqValR c.m_dp1 * zqValR c.r_q + 9 / 200 * zqValR c.r_q ^ 2) ^ 2) := by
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

private lemma m7_checkAlg_gam_err {c : M7CertZ} (pd : M7PosData c)
    (hc_alg : m7_checkAlg c = true) (u : ℂ)
    (hr_bd : ‖u - zqValC c.uc‖ ≤ zqValR c.r_q)
    (hdp1Z_p : zq2Pos (m7_dp1Z c.uc))
    (hw1_quad : ‖-Complex.exp (m7_p1 u) - (zqValC c.w1 + zqValC c.w1 * zqValC (m7_dp1Z c.uc) *
      (u - zqValC c.uc))‖ ≤
      zqValR c.ew1)
    (hw1_lin : ‖-Complex.exp (m7_p1 u) - zqValC c.w1‖ ≤
      zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1) :
    let w1_ex := -Complex.exp (m7_p1 u)
    let gam_ex := m7_mySqrt (-w1_ex) / 2
    4 * gam_ex ^ 2 = -w1_ex ∧
    ‖gam_ex - (zqValC (zqScale (1, 2) c.sg) + zqValC c.dg * (u - zqValC c.uc))‖ ≤ zqValR c.eg := by
  dsimp only [m7_checkAlg] at hc_alg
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
  let w1_ex : ℂ := -Complex.exp (m7_p1 u)
  let dp1Z := m7_dp1Z c.uc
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

private lemma m7_checkAlg_tau_err {c : M7CertZ} (pd : M7PosData c)
    (hc_alg : m7_checkAlg c = true) (u : ℂ)
    (hr_bd : ‖u - zqValC c.uc‖ ≤ zqValR c.r_q)
    (hdp0Z_p : zq2Pos (m7_dp0Z c.uc)) (hdp1Z_p : zq2Pos (m7_dp1Z c.uc))
    (hw0_quad : ‖-Complex.exp (m7_p0 u) - (zqValC c.w0 + zqValC c.w0 * zqValC (m7_dp0Z c.uc) *
      (u - zqValC c.uc))‖ ≤
      zqValR c.ew0)
    (hw1_quad : ‖-Complex.exp (m7_p1 u) - (zqValC c.w1 + zqValC c.w1 * zqValC (m7_dp1Z c.uc) *
      (u - zqValC c.uc))‖ ≤
      zqValR c.ew1)
    (hw0_lin : ‖-Complex.exp (m7_p0 u) - zqValC c.w0‖ ≤
      zqValR c.m_w0 * (zqValR c.m_dp0 * zqValR c.r_q) + zqValR c.ew0)
    (hw1_lin : ‖-Complex.exp (m7_p1 u) - zqValC c.w1‖ ≤
      zqValR c.m_w1 * (zqValR c.m_dp1 * zqValR c.r_q) + zqValR c.ew1) :
    let w0_ex := -Complex.exp (m7_p0 u)
    let w1_ex := -Complex.exp (m7_p1 u)
    let tau_ex := Complex.I * m7_mySqrt (w1_ex / 2 - w0_ex)
    tau_ex ^ 2 = -(w1_ex / 2 - w0_ex) ∧
    ‖tau_ex - (zqValC (zqMul ((0, 1), (1,
      1)) c.st) + zqValC c.dt * (u - zqValC c.uc))‖ ≤ zqValR c.et := by
  dsimp only [m7_checkAlg] at hc_alg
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
  let w0_ex : ℂ := -Complex.exp (m7_p0 u)
  let w1_ex : ℂ := -Complex.exp (m7_p1 u)
  let dp0Z := m7_dp0Z c.uc
  let dp1Z := m7_dp1Z c.uc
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
    dsimp [dst_numZ]; rw [qadd_spec pd.hres_t (qadd_pos hm_difflin_p herr_diff_p),
      qadd_spec hm_difflin_p herr_diff_p]
  have hcombine :
      ((zqValR c.res_t + zqValR err_diffZ) + (zqValR dst_numZ / zqValR dst_denZ) ^ 2) /
          (2 * zqValR c.st_mag) +
        zqValR c.ddt / zqValR c.st_mag * zqValR c.r_q ≤ zqValR c.et := by
    have hscale : 0 < zqValR c.st_mag * zqValR dst_denZ ^ 2 :=
      mul_pos pd.hst_mag_pos (sq_pos_of_pos hden_pos)
    rw [← sub_nonneg]
    have hid : zqValR c.et -
        (((zqValR c.res_t + zqValR err_diffZ) + (zqValR dst_numZ / zqValR dst_denZ) ^ 2) /
            (2 * zqValR c.st_mag) +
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

private lemma m7_inv_gammaB_eq (c : M7CertZ) (hsgn : (c.sgn : ℝ) ^ 2 = 1)
    (C_sl : SL2C) (u gam_ex tau_ex : ℂ)
    (hgam_ex_sq : 4 * gam_ex ^ 2 = -(-Complex.exp (m7_p1 u)))
    (htau_ex_sq : tau_ex ^ 2 = -((-Complex.exp (m7_p1 u)) / 2 - -Complex.exp (m7_p0 u)))
    (t : ℝ) :
    invariantMap4 (fun i => m7_Lleft C_sl.1
      (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) •
        m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i))) =
    permInv4 (m7_perm12Equiv c.permIdx) (m7_gammaB (s1Phase4 t) u) := by
  let w0_ex : ℂ := -Complex.exp (m7_p0 u)
  let w1_ex : ℂ := -Complex.exp (m7_p1 u)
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
  have hinv_base : invariantMap4 (e_h • z_base) = m7_gammaB (s1Phase4 t) u := by
    have hb0 : invariantMap4 z_base = fun k => if k = 1 ∨ k = 5 then w1_ex else w0_ex :=
      m7_invariantMap4_symOppZ hsgn hgam_ex_sq htau_ex_sq
    ext k
    have hk : invariantMap4 (e_h • z_base) k = e_h ^ 2 * invariantMap4 z_base k := by
      rcases m7_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [invariantMap4, Pi.smul_apply, ← smul_sub]
          exact hsq _
    rw [hk, heh2, hb0]
    dsimp [m7_gammaB, s1Phase4, w0_ex, w1_ex]
    split_ifs <;> ring
  rw [hinv_base]

private lemma m7_box_cert_sound (c : M7CertZ) (checkTB : Bool)
    (hc : m7_checkCertZ c checkTB = true) (u : ℂ)
    (hx0 : zqValR c.x0 ≤ u.re) (hx1 : u.re ≤ zqValR c.x1)
    (hy0 : zqValR c.y0 ≤ u.im) (hy1 : u.im ≤ zqValR c.y1) :
    m7_gammaB (s1Phase4 0) u ∈ invariantPermutedTube4 ∧
    (checkTB = true → ∀ t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100),
      m7_gammaB (s1Phase4 t) u ∈ invariantPermutedTube4) := by
  dsimp [m7_checkCertZ] at hc
  rw [Bool.and_eq_true] at hc; obtain ⟨hc01234, hc_TB⟩ := hc
  rw [Bool.and_eq_true] at hc01234; obtain ⟨hc0123, hc_cor0⟩ := hc01234
  rw [Bool.and_eq_true] at hc0123; obtain ⟨hc012, hc_err0⟩ := hc0123
  rw [Bool.and_eq_true] at hc012; obtain ⟨hc01, hc_A⟩ := hc012
  rw [Bool.and_eq_true] at hc01; obtain ⟨hc_pos, hc_alg⟩ := hc01
  have pd := m7_checkPos_data hc_pos
  have h0_1p : qpos (0, 1) = true := by decide
  have hc0_1 : zqValR (0, 1) = 0 := by simp [zqValR]
  obtain ⟨hr_bd, hC_det, hdp0Z_p, hdp1Z_p, -, -, hw0_quad, hw1_quad, hw0_lin, hw1_lin⟩ :=
    m7_checkAlg_w_err pd hc_alg u hx0 hx1 hy0 hy1
  obtain ⟨hgam_ex_sq, hgam_err⟩ := m7_checkAlg_gam_err pd hc_alg u hr_bd hdp1Z_p hw1_quad hw1_lin
  obtain ⟨htau_ex_sq, htau_err⟩ :=
    m7_checkAlg_tau_err pd hc_alg u hr_bd hdp0Z_p hdp1Z_p hw0_quad hw1_quad hw0_lin hw1_lin
  let C_sl : SL2C := ⟨!![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11], hC_det⟩
  let w0_ex : ℂ := -Complex.exp (m7_p0 u)
  let w1_ex : ℂ := -Complex.exp (m7_p1 u)
  let gam_ex : ℂ := m7_mySqrt (-w1_ex) / 2
  let tau_ex : ℂ := Complex.I * m7_mySqrt (w1_ex / 2 - w0_ex)
  have hinv_gammaB : ∀ (t : ℝ),
      invariantMap4 (fun i => m7_Lleft C_sl.1
        (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) •
          m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i))) =
      permInv4 (m7_perm12Equiv c.permIdx) (m7_gammaB (s1Phase4 t) u) :=
    fun t => m7_inv_gammaB_eq c pd.hsgn C_sl u gam_ex tau_ex hgam_ex_sq htau_ex_sq t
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
  have hmem_0 : m7_gammaB (s1Phase4 0) u ∈ invariantPermutedTube4 := by
    have h1eq : Complex.exp (((0 / 2 : ℝ) : ℂ) * Complex.I) = 1 := by simp
    have hpet : permInv4 (m7_perm12Equiv c.permIdx) (m7_gammaB (s1Phase4 0) u) ∈
        invariantExtendedTube4 := by
      rw [← hinv_gammaB 0, h1eq, invariantExtendedTube4_eq_image_forward_tube]
      exact ⟨_, hft0, rfl⟩
    rw [invariantPermutedTube4_eq_union_perm]
    exact Set.mem_iUnion.mpr ⟨m7_perm12Equiv c.permIdx, hpet⟩
  refine ⟨hmem_0, fun hTB => ?_⟩
  simp only [hTB, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc_TB
  let tB := 21 * Real.pi / 100
  let phB : ℂ := Complex.exp (((tB / 2 : ℝ) : ℂ) * Complex.I)
  have hphB_norm : ‖phB‖ = 1 := Complex.norm_exp_ofReal_mul_I (tB / 2)
  have hphB_err : ‖phB - zqValC m7_eb_Z‖ ≤ zqValR m7_eps_eb_Z := by
    have htB2 : tB / 2 = 21 * Real.pi / 200 := by dsimp [tB]; ring
    simpa [phB, htB2] using m7_eb_approx
  have heb_p : zq2Pos m7_eb_Z := ⟨by decide, by decide⟩
  have heps_eb_p : qpos m7_eps_eb_Z = true := by decide
  have heps_eb_nn : 0 ≤ zqValR m7_eps_eb_Z := by simp [m7_eps_eb_Z, zqValR]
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
  obtain ⟨hα, hβ, hsum, hph_t⟩ := m7_t_cone_interp ht.1 ht.2
  let z_rot_t : Fin 4 → Fin 4 → ℂ := fun i => m7_Lleft Cmat
    (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) •
      m7_symOppZ (c.sgn : ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx i))
  have hft_t : z_rot_t ∈ forward_tube_n 4 := by
    intro i hi
    let z0 := fun r => m7_Lleft Cmat ((1 : ℂ) • m7_symOppZ (c.sgn :
      ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx r))
    let zB := fun r => m7_Lleft Cmat (phB • m7_symOppZ (c.sgn :
      ℝ) gam_ex tau_ex (m7_perm12Equiv c.permIdx r))
    let α := Real.sin ((21 * Real.pi / 100 - t) / 2) / Real.sin (21 * Real.pi / 100 / 2)
    let β := Real.sin (t / 2) / Real.sin (21 * Real.pi / 100 / 2)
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
  have hpet : permInv4 (m7_perm12Equiv c.permIdx) (m7_gammaB (s1Phase4 t) u) ∈
      invariantExtendedTube4 := by
    rw [← hinv_gammaB t, invariantExtendedTube4_eq_image_forward_tube]
    exact ⟨z_rot_t, hft_t, rfl⟩
  rw [invariantPermutedTube4_eq_union_perm]
  exact Set.mem_iUnion.mpr ⟨m7_perm12Equiv c.permIdx, hpet⟩

theorem m7_gammaB_s1_zero_closedBall_mem_PET4 :
    ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      m7_gammaB (s1Phase4 0) u ∈ invariantPermutedTube4 := by
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hsq : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    have hnsq : Complex.normSq u = u.re ^ 2 + u.im ^ 2 := by rw [Complex.normSq_apply]; ring
    rw [← hnsq, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg u]
  have hx_lo : -1 ≤ u.re := by nlinarith [sq_nonneg u.im]
  have hx_hi : u.re ≤ 1 := by nlinarith [sq_nonneg u.im]
  have hy_lo : -1 ≤ u.im := by nlinarith [sq_nonneg u.re]
  have hy_hi : u.im ≤ 1 := by nlinarith [sq_nonneg u.re]
  have hbox_disc : ∀ (c : M7CertZ), m7_checkCertZ c false = true →
      zqValR c.x0 ≤ u.re → u.re ≤ zqValR c.x1 →
      zqValR c.y0 ≤ u.im → u.im ≤ zqValR c.y1 →
      m7_gammaB (s1Phase4 0) u ∈ invariantPermutedTube4 :=
    fun c hc h0 h1 h2 h3 => (m7_box_cert_sound c false hc u h0 h1 h2 h3).1
  by_cases hx1 : u.re ≤ -(1 / 3 : ℝ)
  · by_cases hy1 : u.im ≤ -(1 / 3 : ℝ)
    · exact hbox_disc m7_discC0 m7_discC0_ok (by norm_num [m7_discC0, zqValR]; linarith)
        (by norm_num [m7_discC0, zqValR]; linarith) (by norm_num [m7_discC0, zqValR]; linarith)
        (by norm_num [m7_discC0, zqValR]; linarith)
    · by_cases hy2 : u.im ≤ (1 / 3 : ℝ)
      · exact hbox_disc m7_discC1 m7_discC1_ok (by norm_num [m7_discC1, zqValR]; linarith)
          (by norm_num [m7_discC1, zqValR]; linarith) (by norm_num [m7_discC1, zqValR]; linarith)
          (by norm_num [m7_discC1, zqValR]; linarith)
      · exact hbox_disc m7_discC2 m7_discC2_ok (by norm_num [m7_discC2, zqValR]; linarith)
          (by norm_num [m7_discC2, zqValR]; linarith) (by norm_num [m7_discC2, zqValR]; linarith)
          (by norm_num [m7_discC2, zqValR]; linarith)
  · by_cases hx2 : u.re ≤ (1 / 3 : ℝ)
    · by_cases hy1 : u.im ≤ -(1 / 3 : ℝ)
      · exact hbox_disc m7_discC3 m7_discC3_ok (by norm_num [m7_discC3, zqValR]; linarith)
          (by norm_num [m7_discC3, zqValR]; linarith) (by norm_num [m7_discC3, zqValR]; linarith)
          (by norm_num [m7_discC3, zqValR]; linarith)
      · by_cases hy2 : u.im ≤ (1 / 3 : ℝ)
        · exact hbox_disc m7_discC4 m7_discC4_ok (by norm_num [m7_discC4, zqValR]; linarith)
            (by norm_num [m7_discC4, zqValR]; linarith) (by norm_num [m7_discC4, zqValR]; linarith)
            (by norm_num [m7_discC4, zqValR]; linarith)
        · exact hbox_disc m7_discC5 m7_discC5_ok (by norm_num [m7_discC5, zqValR]; linarith)
            (by norm_num [m7_discC5, zqValR]; linarith) (by norm_num [m7_discC5, zqValR]; linarith)
            (by norm_num [m7_discC5, zqValR]; linarith)
    · by_cases hy1 : u.im ≤ -(1 / 3 : ℝ)
      · exact hbox_disc m7_discC6 m7_discC6_ok (by norm_num [m7_discC6, zqValR]; linarith)
          (by norm_num [m7_discC6, zqValR]; linarith) (by norm_num [m7_discC6, zqValR]; linarith)
          (by norm_num [m7_discC6, zqValR]; linarith)
      · by_cases hy2 : u.im ≤ (1 / 3 : ℝ)
        · exact hbox_disc m7_discC7 m7_discC7_ok (by norm_num [m7_discC7, zqValR]; linarith)
            (by norm_num [m7_discC7, zqValR]; linarith) (by norm_num [m7_discC7, zqValR]; linarith)
            (by norm_num [m7_discC7, zqValR]; linarith)
        · exact hbox_disc m7_discC8 m7_discC8_ok (by norm_num [m7_discC8, zqValR]; linarith)
            (by norm_num [m7_discC8, zqValR]; linarith) (by norm_num [m7_discC8, zqValR]; linarith)
            (by norm_num [m7_discC8, zqValR]; linarith)

private lemma m7_strip_interval_y_bounds {x y a b s0 s1 : ℝ}
    (hsum : x ^ 2 + y ^ 2 = 1) (ha : a ≤ x) (hb : x ≤ b)
    (_hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1)
    (hlo : s0 ^ 2 ≤ 1 - max (a ^ 2) (b ^ 2))
    (hhi : 1 - (if a ≤ 0 ∧ 0 ≤ b then 0 else min (a ^ 2) (b ^ 2)) ≤ s1 ^ 2) :
    (0 ≤ y → s0 ≤ y ∧ y ≤ s1) ∧ (y ≤ 0 → -s1 ≤ y ∧ y ≤ -s0) := by
  have hmax : x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
    rcases le_total x 0 with hx0 | hx0
    · exact (by nlinarith : x ^ 2 ≤ a ^ 2).trans (le_max_left _ _)
    · exact (by nlinarith : x ^ 2 ≤ b ^ 2).trans (le_max_right _ _)
  have hmin : (if a ≤ 0 ∧ 0 ≤ b then 0 else min (a ^ 2) (b ^ 2)) ≤ x ^ 2 := by
    split_ifs with hab
    · exact sq_nonneg x
    · have hcase : a ^ 2 ≤ x ^ 2 ∨ b ^ 2 ≤ x ^ 2 := by
        rcases le_or_gt a 0 with ha0 | ha0
        · have hb0 : b < 0 := lt_of_not_ge fun hge => hab ⟨ha0, hge⟩
          right; nlinarith
        · left; nlinarith
      rcases hcase with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans h
  have hysq_lo : s0 ^ 2 ≤ y ^ 2 := by linarith
  have hysq_hi : y ^ 2 ≤ s1 ^ 2 := by linarith
  constructor
  · intro hy0
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hy0
    exact ⟨by nlinarith, by nlinarith⟩

private lemma m7_sph_box {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100)) {u : ℂ}
    (c : M7CertZ) (hc : m7_checkCertZ c true = true)
    (h0 : zqValR c.x0 ≤ u.re) (h1 : u.re ≤ zqValR c.x1)
    (h2 : zqValR c.y0 ≤ u.im) (h3 : u.im ≤ zqValR c.y1) :
    m7_gammaB (s1Phase4 t) u ∈ invariantPermutedTube4 :=
  (m7_box_cert_sound c true hc u h0 h1 h2 h3).2 rfl t ht

private lemma m7_sph_top {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100)) {u : ℂ}
    (hsum : u.re ^ 2 + u.im ^ 2 = 1)
    (hx_lo : (-71 / 100 : ℝ) ≤ u.re) (hx_hi : u.re ≤ (71 / 100 : ℝ))
    (hy_pos : 0 ≤ u.im) :
    m7_gammaB (s1Phase4 t) u ∈ invariantPermutedTube4 := by
  by_cases h_top_0 : u.re ≤ (-59 / 100 : ℝ)
  · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
      (-71 / 100 : ℝ)) (b := (-59 / 100 : ℝ)) (s0 := (3521 / 5000 : ℝ)) (s1 :=
        (323 / 400 :
          ℝ)) hsum hx_lo h_top_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 hy_pos
    exact m7_sph_box ht m7_sphC0 m7_sphC0_ok (by norm_num [m7_sphC0, zqValR]; linarith)
      (by norm_num [m7_sphC0, zqValR]; linarith) (by norm_num [m7_sphC0, zqValR]; linarith)
      (by norm_num [m7_sphC0, zqValR]; linarith)
  · have h_top_lo_1 : (-59 / 100 : ℝ) ≤ u.re := le_of_not_ge h_top_0
    by_cases h_top_1 : u.re ≤ (-23 / 50 : ℝ)
    · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
        (-59 / 100 : ℝ)) (b := (-23 / 50 : ℝ)) (s0 := (4037 / 5000 : ℝ)) (s1 :=
          (111 / 125 :
            ℝ)) hsum h_top_lo_1 h_top_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
              hy_pos
      exact m7_sph_box ht m7_sphC1 m7_sphC1_ok (by norm_num [m7_sphC1, zqValR]; linarith)
        (by norm_num [m7_sphC1, zqValR]; linarith) (by norm_num [m7_sphC1, zqValR]; linarith)
        (by norm_num [m7_sphC1, zqValR]; linarith)
    · have h_top_lo_2 : (-23 / 50 : ℝ) ≤ u.re := le_of_not_ge h_top_1
      by_cases h_top_2 : u.re ≤ (-1 / 5 : ℝ)
      · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
          (-23 / 50 : ℝ)) (b := (-1 / 5 : ℝ)) (s0 := (8879 / 10000 : ℝ)) (s1 :=
            (4899 / 5000 :
              ℝ)) hsum h_top_lo_2 h_top_2 (by norm_num) (by norm_num) (by norm_num) (by
                norm_num)).1 hy_pos
        exact m7_sph_box ht m7_sphC2 m7_sphC2_ok (by norm_num [m7_sphC2, zqValR]; linarith)
          (by norm_num [m7_sphC2, zqValR]; linarith) (by norm_num [m7_sphC2, zqValR]; linarith)
          (by norm_num [m7_sphC2, zqValR]; linarith)
      · have h_top_lo_3 : (-1 / 5 : ℝ) ≤ u.re := le_of_not_ge h_top_2
        by_cases h_top_3 : u.re ≤ (1 / 10 : ℝ)
        · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
            (-1 / 5 : ℝ)) (b := (1 / 10 : ℝ)) (s0 := (9797 / 10000 : ℝ)) (s1 :=
              (1 / 1 :
                ℝ)) hsum h_top_lo_3 h_top_3 (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num)).1 hy_pos
          exact m7_sph_box ht m7_sphC3 m7_sphC3_ok (by norm_num [m7_sphC3, zqValR]; linarith)
            (by norm_num [m7_sphC3, zqValR]; linarith) (by norm_num [m7_sphC3, zqValR]; linarith)
            (by norm_num [m7_sphC3, zqValR]; linarith)
        · have h_top_lo_4 : (1 / 10 : ℝ) ≤ u.re := le_of_not_ge h_top_3
          by_cases h_top_4 : u.re ≤ (2 / 5 : ℝ)
          · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
              (1 / 10 : ℝ)) (b := (2 / 5 : ℝ)) (s0 := (1833 / 2000 : ℝ)) (s1 :=
                (199 / 200 :
                  ℝ)) hsum h_top_lo_4 h_top_4 (by norm_num) (by norm_num) (by norm_num) (by
                    norm_num)).1 hy_pos
            exact m7_sph_box ht m7_sphC4 m7_sphC4_ok (by norm_num [m7_sphC4, zqValR]; linarith)
              (by norm_num [m7_sphC4, zqValR]; linarith) (by norm_num [m7_sphC4, zqValR]; linarith)
              (by norm_num [m7_sphC4, zqValR]; linarith)
          · have h_top_lo_5 : (2 / 5 : ℝ) ≤ u.re := le_of_not_ge h_top_4
            by_cases h_top_5 : u.re ≤ (17 / 25 : ℝ)
            · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
                (2 / 5 : ℝ)) (b := (17 / 25 : ℝ)) (s0 := (1833 / 2500 : ℝ)) (s1 :=
                  (4583 / 5000 :
                    ℝ)) hsum h_top_lo_5 h_top_5 (by norm_num) (by norm_num) (by norm_num) (by
                      norm_num)).1 hy_pos
              exact m7_sph_box ht m7_sphC5 m7_sphC5_ok (by norm_num [m7_sphC5, zqValR]; linarith)
                (by norm_num [m7_sphC5, zqValR]; linarith)
                (by norm_num [m7_sphC5, zqValR]; linarith)
                (by norm_num [m7_sphC5, zqValR]; linarith)
            · have h_top_last : (17 / 25 : ℝ) ≤ u.re := le_of_not_ge h_top_5
              obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
                (17 / 25 : ℝ)) (b := (71 / 100 : ℝ)) (s0 := (3521 / 5000 : ℝ)) (s1 :=
                  (7333 / 10000 :
                    ℝ)) hsum h_top_last hx_hi (by norm_num) (by norm_num) (by norm_num) (by
                      norm_num)).1 hy_pos
              exact m7_sph_box ht m7_sphC6 m7_sphC6_ok (by norm_num [m7_sphC6, zqValR]; linarith)
                (by norm_num [m7_sphC6, zqValR]; linarith)
                (by norm_num [m7_sphC6, zqValR]; linarith)
                (by norm_num [m7_sphC6, zqValR]; linarith)

private lemma m7_sph_bottom {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100)) {u : ℂ}
    (hsum : u.re ^ 2 + u.im ^ 2 = 1)
    (hx_lo : (-71 / 100 : ℝ) ≤ u.re) (hx_hi : u.re ≤ (71 / 100 : ℝ))
    (hy_neg : u.im ≤ 0) :
    m7_gammaB (s1Phase4 t) u ∈ invariantPermutedTube4 := by
  by_cases h_bottom_0 : u.re ≤ (-59 / 100 : ℝ)
  · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
      (-71 / 100 : ℝ)) (b := (-59 / 100 : ℝ)) (s0 := (3521 / 5000 : ℝ)) (s1 :=
        (323 / 400 :
          ℝ)) hsum hx_lo h_bottom_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
            hy_neg
    exact m7_sph_box ht m7_sphC13 m7_sphC13_ok (by norm_num [m7_sphC13, zqValR]; linarith)
      (by norm_num [m7_sphC13, zqValR]; linarith) (by norm_num [m7_sphC13, zqValR]; linarith)
      (by norm_num [m7_sphC13, zqValR]; linarith)
  · have h_bottom_lo_1 : (-59 / 100 : ℝ) ≤ u.re := le_of_not_ge h_bottom_0
    by_cases h_bottom_1 : u.re ≤ (-47 / 100 : ℝ)
    · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
        (-59 / 100 : ℝ)) (b := (-47 / 100 : ℝ)) (s0 := (4037 / 5000 : ℝ)) (s1 :=
          (8827 / 10000 :
            ℝ)) hsum h_bottom_lo_1 h_bottom_1 (by norm_num) (by norm_num) (by norm_num) (by
              norm_num)).2 hy_neg
      exact m7_sph_box ht m7_sphC14 m7_sphC14_ok (by norm_num [m7_sphC14, zqValR]; linarith)
        (by norm_num [m7_sphC14, zqValR]; linarith) (by norm_num [m7_sphC14, zqValR]; linarith)
        (by norm_num [m7_sphC14, zqValR]; linarith)
    · have h_bottom_lo_2 : (-47 / 100 : ℝ) ≤ u.re := le_of_not_ge h_bottom_1
      by_cases h_bottom_2 : u.re ≤ (-7 / 25 : ℝ)
      · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
          (-47 / 100 : ℝ)) (b := (-7 / 25 : ℝ)) (s0 := (4413 / 5000 : ℝ)) (s1 :=
            (24 / 25 :
              ℝ)) hsum h_bottom_lo_2 h_bottom_2 (by norm_num) (by norm_num) (by norm_num) (by
                norm_num)).2 hy_neg
        exact m7_sph_box ht m7_sphC15 m7_sphC15_ok (by norm_num [m7_sphC15, zqValR]; linarith)
          (by norm_num [m7_sphC15, zqValR]; linarith) (by norm_num [m7_sphC15, zqValR]; linarith)
          (by norm_num [m7_sphC15, zqValR]; linarith)
      · have h_bottom_lo_3 : (-7 / 25 : ℝ) ≤ u.re := le_of_not_ge h_bottom_2
        by_cases h_bottom_3 : u.re ≤ (-1 / 25 : ℝ)
        · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
            (-7 / 25 : ℝ)) (b := (-1 / 25 : ℝ)) (s0 := (24 / 25 : ℝ)) (s1 :=
              (1249 / 1250 :
                ℝ)) hsum h_bottom_lo_3 h_bottom_3 (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num)).2 hy_neg
          exact m7_sph_box ht m7_sphC16 m7_sphC16_ok (by norm_num [m7_sphC16, zqValR]; linarith)
            (by norm_num [m7_sphC16, zqValR]; linarith) (by norm_num [m7_sphC16, zqValR]; linarith)
            (by norm_num [m7_sphC16, zqValR]; linarith)
        · have h_bottom_lo_4 : (-1 / 25 : ℝ) ≤ u.re := le_of_not_ge h_bottom_3
          by_cases h_bottom_4 : u.re ≤ (21 / 100 : ℝ)
          · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
              (-1 / 25 : ℝ)) (b := (21 / 100 : ℝ)) (s0 := (9777 / 10000 : ℝ)) (s1 :=
                (1 / 1 :
                  ℝ)) hsum h_bottom_lo_4 h_bottom_4 (by norm_num) (by norm_num) (by norm_num) (by
                    norm_num)).2 hy_neg
            exact m7_sph_box ht m7_sphC17 m7_sphC17_ok (by norm_num [m7_sphC17, zqValR]; linarith)
              (by norm_num [m7_sphC17, zqValR]; linarith)
              (by norm_num [m7_sphC17, zqValR]; linarith)
              (by norm_num [m7_sphC17, zqValR]; linarith)
          · have h_bottom_lo_5 : (21 / 100 : ℝ) ≤ u.re := le_of_not_ge h_bottom_4
            by_cases h_bottom_5 : u.re ≤ (11 / 25 : ℝ)
            · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
                (21 / 100 : ℝ)) (b := (11 / 25 : ℝ)) (s0 := (8979 / 10000 : ℝ)) (s1 :=
                  (4889 / 5000 :
                    ℝ)) hsum h_bottom_lo_5 h_bottom_5 (by norm_num) (by norm_num) (by norm_num)
                      (by norm_num)).2 hy_neg
              exact m7_sph_box ht m7_sphC18 m7_sphC18_ok (by norm_num [m7_sphC18, zqValR]; linarith)
                (by norm_num [m7_sphC18, zqValR]; linarith)
                (by norm_num [m7_sphC18, zqValR]; linarith)
                (by norm_num [m7_sphC18, zqValR]; linarith)
            · have h_bottom_lo_6 : (11 / 25 : ℝ) ≤ u.re := le_of_not_ge h_bottom_5
              by_cases h_bottom_6 : u.re ≤ (59 / 100 : ℝ)
              · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
                  (11 / 25 : ℝ)) (b := (59 / 100 : ℝ)) (s0 := (4037 / 5000 : ℝ)) (s1 :=
                    (449 / 500 :
                      ℝ)) hsum h_bottom_lo_6 h_bottom_6 (by norm_num) (by norm_num) (by norm_num)
                        (by norm_num)).2 hy_neg
                exact m7_sph_box ht m7_sphC19 m7_sphC19_ok
                  (by norm_num [m7_sphC19, zqValR]; linarith)
                  (by norm_num [m7_sphC19, zqValR]; linarith)
                  (by norm_num [m7_sphC19, zqValR]; linarith)
                  (by norm_num [m7_sphC19, zqValR]; linarith)
              · have h_bottom_last : (59 / 100 : ℝ) ≤ u.re := le_of_not_ge h_bottom_6
                obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.re) (y := u.im) (a :=
                  (59 / 100 : ℝ)) (b := (71 / 100 : ℝ)) (s0 := (3521 / 5000 : ℝ)) (s1 :=
                    (323 / 400 :
                      ℝ)) hsum h_bottom_last hx_hi (by norm_num) (by norm_num) (by norm_num) (by
                        norm_num)).2 hy_neg
                exact m7_sph_box ht m7_sphC20 m7_sphC20_ok
                  (by norm_num [m7_sphC20, zqValR]; linarith)
                  (by norm_num [m7_sphC20, zqValR]; linarith)
                  (by norm_num [m7_sphC20, zqValR]; linarith)
                  (by norm_num [m7_sphC20, zqValR]; linarith)

private lemma m7_sph_right {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100)) {u : ℂ}
    (hsum' : u.im ^ 2 + u.re ^ 2 = 1)
    (hy_lo : (-71 / 100 : ℝ) ≤ u.im) (hy_hi : u.im ≤ (71 / 100 : ℝ))
    (hx_pos : 0 ≤ u.re) :
    m7_gammaB (s1Phase4 t) u ∈ invariantPermutedTube4 := by
  by_cases h_right_0 : u.im ≤ (-1 / 2 : ℝ)
  · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
      (-71 / 100 : ℝ)) (b := (-1 / 2 : ℝ)) (s0 := (3521 / 5000 : ℝ)) (s1 :=
        (8661 / 10000 :
          ℝ)) hsum' hy_lo h_right_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
            hx_pos
    exact m7_sph_box ht m7_sphC7 m7_sphC7_ok (by norm_num [m7_sphC7, zqValR]; linarith)
      (by norm_num [m7_sphC7, zqValR]; linarith) (by norm_num [m7_sphC7, zqValR]; linarith)
      (by norm_num [m7_sphC7, zqValR]; linarith)
  · have h_right_lo_1 : (-1 / 2 : ℝ) ≤ u.im := le_of_not_ge h_right_0
    by_cases h_right_1 : u.im ≤ (-21 / 100 : ℝ)
    · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
        (-1 / 2 : ℝ)) (b := (-21 / 100 : ℝ)) (s0 := (433 / 500 : ℝ)) (s1 :=
          (4889 / 5000 :
            ℝ)) hsum' h_right_lo_1 h_right_1 (by norm_num) (by norm_num) (by norm_num) (by
              norm_num)).1 hx_pos
      exact m7_sph_box ht m7_sphC8 m7_sphC8_ok (by norm_num [m7_sphC8, zqValR]; linarith)
        (by norm_num [m7_sphC8, zqValR]; linarith) (by norm_num [m7_sphC8, zqValR]; linarith)
        (by norm_num [m7_sphC8, zqValR]; linarith)
    · have h_right_lo_2 : (-21 / 100 : ℝ) ≤ u.im := le_of_not_ge h_right_1
      by_cases h_right_2 : u.im ≤ (9 / 100 : ℝ)
      · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
          (-21 / 100 : ℝ)) (b := (9 / 100 : ℝ)) (s0 := (9777 / 10000 : ℝ)) (s1 :=
            (1 / 1 :
              ℝ)) hsum' h_right_lo_2 h_right_2 (by norm_num) (by norm_num) (by norm_num) (by
                norm_num)).1 hx_pos
        exact m7_sph_box ht m7_sphC9 m7_sphC9_ok (by norm_num [m7_sphC9, zqValR]; linarith)
          (by norm_num [m7_sphC9, zqValR]; linarith) (by norm_num [m7_sphC9, zqValR]; linarith)
          (by norm_num [m7_sphC9, zqValR]; linarith)
      · have h_right_lo_3 : (9 / 100 : ℝ) ≤ u.im := le_of_not_ge h_right_2
        by_cases h_right_3 : u.im ≤ (39 / 100 : ℝ)
        · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
            (9 / 100 : ℝ)) (b := (39 / 100 : ℝ)) (s0 := (1151 / 1250 : ℝ)) (s1 :=
              (249 / 250 :
                ℝ)) hsum' h_right_lo_3 h_right_3 (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num)).1 hx_pos
          exact m7_sph_box ht m7_sphC10 m7_sphC10_ok (by norm_num [m7_sphC10, zqValR]; linarith)
            (by norm_num [m7_sphC10, zqValR]; linarith) (by norm_num [m7_sphC10, zqValR]; linarith)
            (by norm_num [m7_sphC10, zqValR]; linarith)
        · have h_right_lo_4 : (39 / 100 : ℝ) ≤ u.im := le_of_not_ge h_right_3
          by_cases h_right_4 : u.im ≤ (67 / 100 : ℝ)
          · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
              (39 / 100 : ℝ)) (b := (67 / 100 : ℝ)) (s0 := (7423 / 10000 : ℝ)) (s1 :=
                (9209 / 10000 :
                  ℝ)) hsum' h_right_lo_4 h_right_4 (by norm_num) (by norm_num) (by norm_num) (by
                    norm_num)).1 hx_pos
            exact m7_sph_box ht m7_sphC11 m7_sphC11_ok (by norm_num [m7_sphC11, zqValR]; linarith)
              (by norm_num [m7_sphC11, zqValR]; linarith)
              (by norm_num [m7_sphC11, zqValR]; linarith)
              (by norm_num [m7_sphC11, zqValR]; linarith)
          · have h_right_last : (67 / 100 : ℝ) ≤ u.im := le_of_not_ge h_right_4
            obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
              (67 / 100 : ℝ)) (b := (71 / 100 : ℝ)) (s0 := (3521 / 5000 : ℝ)) (s1 :=
                (464 / 625 :
                  ℝ)) hsum' h_right_last hy_hi (by norm_num) (by norm_num) (by norm_num) (by
                    norm_num)).1 hx_pos
            exact m7_sph_box ht m7_sphC12 m7_sphC12_ok (by norm_num [m7_sphC12, zqValR]; linarith)
              (by norm_num [m7_sphC12, zqValR]; linarith)
              (by norm_num [m7_sphC12, zqValR]; linarith)
              (by norm_num [m7_sphC12, zqValR]; linarith)

private lemma m7_sph_left {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100)) {u : ℂ}
    (hsum' : u.im ^ 2 + u.re ^ 2 = 1)
    (hy_lo : (-71 / 100 : ℝ) ≤ u.im) (hy_hi : u.im ≤ (71 / 100 : ℝ))
    (hx_neg : u.re ≤ 0) :
    m7_gammaB (s1Phase4 t) u ∈ invariantPermutedTube4 := by
  by_cases h_left_0 : u.im ≤ (-29 / 50 : ℝ)
  · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
      (-71 / 100 : ℝ)) (b := (-29 / 50 : ℝ)) (s0 := (3521 / 5000 : ℝ)) (s1 :=
        (8147 / 10000 :
          ℝ)) hsum' hy_lo h_left_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 hx_neg
    exact m7_sph_box ht m7_sphC21 m7_sphC21_ok (by norm_num [m7_sphC21, zqValR]; linarith)
      (by norm_num [m7_sphC21, zqValR]; linarith) (by norm_num [m7_sphC21, zqValR]; linarith)
      (by norm_num [m7_sphC21, zqValR]; linarith)
  · have h_left_lo_1 : (-29 / 50 : ℝ) ≤ u.im := le_of_not_ge h_left_0
    by_cases h_left_1 : u.im ≤ (-43 / 100 : ℝ)
    · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
        (-29 / 50 : ℝ)) (b := (-43 / 100 : ℝ)) (s0 := (4073 / 5000 : ℝ)) (s1 :=
          (9029 / 10000 :
            ℝ)) hsum' h_left_lo_1 h_left_1 (by norm_num) (by norm_num) (by norm_num) (by
              norm_num)).2 hx_neg
      exact m7_sph_box ht m7_sphC22 m7_sphC22_ok (by norm_num [m7_sphC22, zqValR]; linarith)
        (by norm_num [m7_sphC22, zqValR]; linarith) (by norm_num [m7_sphC22, zqValR]; linarith)
        (by norm_num [m7_sphC22, zqValR]; linarith)
    · have h_left_lo_2 : (-43 / 100 : ℝ) ≤ u.im := le_of_not_ge h_left_1
      by_cases h_left_2 : u.im ≤ (-11 / 50 : ℝ)
      · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
          (-43 / 100 : ℝ)) (b := (-11 / 50 : ℝ)) (s0 := (2257 / 2500 : ℝ)) (s1 :=
            (1951 / 2000 :
              ℝ)) hsum' h_left_lo_2 h_left_2 (by norm_num) (by norm_num) (by norm_num) (by
                norm_num)).2 hx_neg
        exact m7_sph_box ht m7_sphC23 m7_sphC23_ok (by norm_num [m7_sphC23, zqValR]; linarith)
          (by norm_num [m7_sphC23, zqValR]; linarith) (by norm_num [m7_sphC23, zqValR]; linarith)
          (by norm_num [m7_sphC23, zqValR]; linarith)
      · have h_left_lo_3 : (-11 / 50 : ℝ) ≤ u.im := le_of_not_ge h_left_2
        by_cases h_left_3 : u.im ≤ (2 / 25 : ℝ)
        · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
            (-11 / 50 : ℝ)) (b := (2 / 25 : ℝ)) (s0 := (4877 / 5000 : ℝ)) (s1 :=
              (1 / 1 :
                ℝ)) hsum' h_left_lo_3 h_left_3 (by norm_num) (by norm_num) (by norm_num) (by
                  norm_num)).2 hx_neg
          exact m7_sph_box ht m7_sphC24 m7_sphC24_ok (by norm_num [m7_sphC24, zqValR]; linarith)
            (by norm_num [m7_sphC24, zqValR]; linarith) (by norm_num [m7_sphC24, zqValR]; linarith)
            (by norm_num [m7_sphC24, zqValR]; linarith)
        · have h_left_lo_4 : (2 / 25 : ℝ) ≤ u.im := le_of_not_ge h_left_3
          by_cases h_left_4 : u.im ≤ (19 / 50 : ℝ)
          · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
              (2 / 25 : ℝ)) (b := (19 / 50 : ℝ)) (s0 := (9249 / 10000 : ℝ)) (s1 :=
                (623 / 625 :
                  ℝ)) hsum' h_left_lo_4 h_left_4 (by norm_num) (by norm_num) (by norm_num) (by
                    norm_num)).2 hx_neg
            exact m7_sph_box ht m7_sphC25 m7_sphC25_ok (by norm_num [m7_sphC25, zqValR]; linarith)
              (by norm_num [m7_sphC25, zqValR]; linarith)
              (by norm_num [m7_sphC25, zqValR]; linarith)
              (by norm_num [m7_sphC25, zqValR]; linarith)
          · have h_left_lo_5 : (19 / 50 : ℝ) ≤ u.im := le_of_not_ge h_left_4
            by_cases h_left_5 : u.im ≤ (63 / 100 : ℝ)
            · obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
                (19 / 50 : ℝ)) (b := (63 / 100 : ℝ)) (s0 := (1553 / 2000 : ℝ)) (s1 :=
                  (37 / 40 :
                    ℝ)) hsum' h_left_lo_5 h_left_5 (by norm_num) (by norm_num) (by norm_num) (by
                      norm_num)).2 hx_neg
              exact m7_sph_box ht m7_sphC26 m7_sphC26_ok (by norm_num [m7_sphC26, zqValR]; linarith)
                (by norm_num [m7_sphC26, zqValR]; linarith)
                (by norm_num [m7_sphC26, zqValR]; linarith)
                (by norm_num [m7_sphC26, zqValR]; linarith)
            · have h_left_last : (63 / 100 : ℝ) ≤ u.im := le_of_not_ge h_left_5
              obtain ⟨hxy1, hxy2⟩ := (m7_strip_interval_y_bounds (x := u.im) (y := u.re) (a :=
                (63 / 100 : ℝ)) (b := (71 / 100 : ℝ)) (s0 := (3521 / 5000 : ℝ)) (s1 :=
                  (3883 / 5000 :
                    ℝ)) hsum' h_left_last hy_hi (by norm_num) (by norm_num) (by norm_num) (by
                      norm_num)).2 hx_neg
              exact m7_sph_box ht m7_sphC27 m7_sphC27_ok (by norm_num [m7_sphC27, zqValR]; linarith)
                (by norm_num [m7_sphC27, zqValR]; linarith)
                (by norm_num [m7_sphC27, zqValR]; linarith)
                (by norm_num [m7_sphC27, zqValR]; linarith)

theorem m7_gammaB_s1_sphere_mem_PET4 :
    ∀ t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100),
    ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      m7_gammaB (s1Phase4 t) u ∈ invariantPermutedTube4 := by
  intro t ht u hu
  rw [Metric.mem_sphere, dist_zero_right] at hu
  have hsum : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hnsq : Complex.normSq u = u.re ^ 2 + u.im ^ 2 := by rw [Complex.normSq_apply]; ring
    rw [← hnsq, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hsum' : u.im ^ 2 + u.re ^ 2 = 1 := by linarith
  have hstrip : |u.re| ≤ 71 / 100 ∨ |u.im| ≤ 71 / 100 := by
    by_contra hnot
    push Not at hnot
    have hr : (71 / 100 : ℝ) ^ 2 < u.re ^ 2 := by
      have : (71 / 100 : ℝ) < |u.re| := hnot.1
      nlinarith [sq_abs u.re]
    have hi : (71 / 100 : ℝ) ^ 2 < u.im ^ 2 := by
      have : (71 / 100 : ℝ) < |u.im| := hnot.2
      nlinarith [sq_abs u.im]
    linarith
  rcases hstrip with hx_strip | hy_strip
  · obtain ⟨hx_strip_lo, hx_strip_hi⟩ := abs_le.mp hx_strip
    rcases le_total 0 u.im with hy_pos | hy_neg
    · exact m7_sph_top ht hsum (by linarith) hx_strip_hi hy_pos
    · exact m7_sph_bottom ht hsum (by linarith) hx_strip_hi hy_neg
  · obtain ⟨hy_strip_lo, hy_strip_hi⟩ := abs_le.mp hy_strip
    rcases le_total 0 u.re with hx_pos | hx_neg
    · exact m7_sph_right ht hsum' (by linarith) hy_strip_hi hx_pos
    · exact m7_sph_left ht hsum' (by linarith) hy_strip_hi hx_neg

lemma m7_isPreconnected_of_point_cover {X : Type*} [TopologicalSpace X]
    {S : Set X} {x₀ : X} (_hx₀ : x₀ ∈ S)
    (hcov : ∀ x ∈ S, ∃ C : Set X, C ⊆ S ∧ x ∈ C ∧ x₀ ∈ C ∧ IsPreconnected C) :
    IsPreconnected S := by
  intro U V hU hV hSUV ⟨xU, hxUS, hxUU⟩ ⟨xV, hxVS, hxVV⟩
  obtain ⟨CU, hCU_sub, hxUC, hx0U, hCU_pre⟩ := hcov xU hxUS
  obtain ⟨CV, hCV_sub, hxVC, hx0V, hCV_pre⟩ := hcov xV hxVS
  have hUnion : IsPreconnected (CU ∪ CV) := hCU_pre.union' ⟨x₀, hx0U, hx0V⟩ hCV_pre
  obtain ⟨w, hwUV, hwU, hwV⟩ := hUnion U V hU hV ((Set.union_subset hCU_sub hCV_sub).trans hSUV)
    ⟨xU, Or.inl hxUC, hxUU⟩ ⟨xV, Or.inr hxVC, hxVV⟩
  exact ⟨w, (Set.union_subset hCU_sub hCV_sub) hwUV, hwU, hwV⟩

lemma m7_compact_ball_radius {X : Type*} [PseudoMetricSpace X]
    {K U : Set X} (hK : IsCompact K) (hK_ne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, Metric.ball x δ ⊆ U := by
  have hrad : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U := fun x hx =>
    Metric.isOpen_iff.mp hU x (hKU hx)
  choose r hr_pos hr_sub using fun x (hx : x ∈ K) => hrad x hx
  have hcov : K ⊆ ⋃ p : K, Metric.ball p.1 (r p.1 p.2 / 2) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr_pos x hx))⟩
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun p : K => Metric.ball p.1 (r p.1 p.2 / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    obtain ⟨p, hp_t, -⟩ := Set.mem_iUnion₂.mp (ht_cov hx₀)
    exact ⟨p, hp_t⟩
  let δ : ℝ := t.inf' ht_ne (fun p => r p.1 p.2 / 2)
  have hδ_pos : 0 < δ := by
    obtain ⟨p₀, -, hp₀⟩ := t.exists_mem_eq_inf' ht_ne (fun p => r p.1 p.2 / 2)
    change δ = r p₀.1 p₀.2 / 2 at hp₀
    rw [hp₀]
    exact half_pos (hr_pos p₀.1 p₀.2)
  refine ⟨δ, hδ_pos, fun x hx z hz => ?_⟩
  obtain ⟨p, hp_t, hx_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
  have hδ_le : δ ≤ r p.1 p.2 / 2 := Finset.inf'_le (fun q : K => r q.1 q.2 / 2) hp_t
  rw [Metric.mem_ball] at hz hx_ball
  exact hr_sub p.1 p.2 ((dist_triangle z x p.1).trans_lt (by linarith))

lemma m7_continuous_s1Phase4 : Continuous s1Phase4 :=
  continuous_pi fun _ =>
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).neg

private lemma m7_contDiff_gammaB :
    ContDiffOn ℂ 1 (Function.uncurry m7_gammaB) (Set.univ ×ˢ Set.univ) := by
  rw [Set.univ_prod_univ]
  refine (contDiff_pi.mpr fun k => ?_).contDiffOn
  change ContDiff ℂ 1 (fun p : (Fin 6 → ℂ) × ℂ => m7_gammaB p.1 p.2 k)
  by_cases hk : k = 1 ∨ k = 5
  · have heq : (fun p : (Fin 6 → ℂ) × ℂ => m7_gammaB p.1 p.2 k) =
        fun p => Complex.exp (((-23 / 100 : ℂ) + (3 / 100 : ℂ) * Complex.I) * p.2 +
          (9 / 200 : ℂ) * p.2 ^ 2) * p.1 k := by
      ext p; simp [m7_gammaB, m7_p1, hk]
    rw [heq]
    fun_prop
  · have heq : (fun p : (Fin 6 → ℂ) × ℂ => m7_gammaB p.1 p.2 k) =
        fun p => Complex.exp (((17 / 100 : ℂ) + (3 / 100 : ℂ) * Complex.I) * p.2 +
          (9 / 200 : ℂ) * p.2 ^ 2) * p.1 k := by
      ext p; simp [m7_gammaB, m7_p0, hk]
    rw [heq]
    fun_prop

private lemma m7_continuous_gammaB : Continuous (Function.uncurry m7_gammaB) :=
  continuousOn_univ.mp (by simpa [Set.univ_prod_univ] using m7_contDiff_gammaB.continuousOn)

lemma m7_continuous_gramDet4 : Continuous gramDet4 := by
  have h_eq : gramDet4 = fun W : Fin 6 → ℂ => (gramMatrixOfInv4 W).det := rfl
  rw [h_eq]
  simp_rw [Matrix.det_fin_three]
  dsimp only [gramMatrixOfInv4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

lemma exists_m7_deltaW :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 500 ∧
      (∀ W ∈ Metric.ball (s1Phase4 0) δ, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
        m7_gammaB W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100),
        ∀ W ∈ Metric.ball (s1Phase4 t) δ, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
          m7_gammaB W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 20),
        Metric.ball (s1Phase4 t) δ ⊆ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100),
        ∀ W ∈ Metric.ball (s1Phase4 t) δ, gramDet4 W ≠ 0) := by
  let U_gam : Set ((Fin 6 → ℂ) × ℂ) := Function.uncurry m7_gammaB ⁻¹' invariantPermutedTube4
  have hU_gam_open : IsOpen U_gam := isOpen_invariantPermutedTube4.preimage m7_continuous_gammaB
  let K₁ : Set ((Fin 6 → ℂ) × ℂ) := ({s1Phase4 0} : Set (Fin 6 → ℂ)) ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK₁_comp : IsCompact K₁ := isCompact_singleton.prod (isCompact_closedBall 0 1)
  have hK₁_ne : K₁.Nonempty := ⟨(s1Phase4 0, 0), rfl, Metric.mem_closedBall_self zero_le_one⟩
  have hK₁_sub : K₁ ⊆ U_gam := by
    rintro ⟨W, u⟩ ⟨rfl, hu⟩
    exact m7_gammaB_s1_zero_closedBall_mem_PET4 u hu
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := m7_compact_ball_radius hK₁_comp hK₁_ne hU_gam_open hK₁_sub
  let I_B : Set ℝ := Set.Icc 0 (21 * Real.pi / 100)
  have hI_B_ne : I_B.Nonempty := ⟨0, le_rfl, by positivity⟩
  let K₂ : Set ((Fin 6 → ℂ) × ℂ) := (s1Phase4 '' I_B) ×ˢ Metric.sphere (0 : ℂ) 1
  have hK₂_comp : IsCompact K₂ :=
    (isCompact_Icc.image m7_continuous_s1Phase4).prod (isCompact_sphere 0 1)
  have hK₂_ne : K₂.Nonempty :=
    ⟨(s1Phase4 0, 1), ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, Metric.mem_sphere.mpr (by simp)⟩
  have hK₂_sub : K₂ ⊆ U_gam := by
    rintro ⟨W, u⟩ ⟨⟨t, ht, rfl⟩, hu⟩
    exact m7_gammaB_s1_sphere_mem_PET4 t ht u hu
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := m7_compact_ball_radius hK₂_comp hK₂_ne hU_gam_open hK₂_sub
  let I_A : Set ℝ := Set.Icc 0 (3 * Real.pi / 20)
  let K₃ : Set (Fin 6 → ℂ) := s1Phase4 '' I_A
  have hK₃_comp : IsCompact K₃ := isCompact_Icc.image m7_continuous_s1Phase4
  have hK₃_ne : K₃.Nonempty := ⟨s1Phase4 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩
  have hK₃_sub : K₃ ⊆ invariantPermutedTube4 := by
    rintro _ ⟨t, ht, rfl⟩
    have hcos : (4 / 5 : ℝ) < Real.cos t := by
      have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
      have hcos_lb := m7_one_sub_sq_div_two_le_cos ht.1
      have htsq : t ^ 2 ≤ (3 * 3.1416 / 20) ^ 2 :=
        pow_le_pow_left₀ ht.1 (by linarith [ht.2]) 2
      linarith
    exact s1Phase4_mem_invariantPermutedTube4_of_cos_gt
      (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos]) hcos
  obtain ⟨δ₃, hδ₃_pos, hδ₃_sub⟩ :=
    m7_compact_ball_radius hK₃_comp hK₃_ne isOpen_invariantPermutedTube4 hK₃_sub
  let K₄ : Set (Fin 6 → ℂ) := s1Phase4 '' I_B
  have hK₄_comp : IsCompact K₄ := isCompact_Icc.image m7_continuous_s1Phase4
  have hK₄_ne : K₄.Nonempty := ⟨s1Phase4 0, 0, ⟨le_rfl, by positivity⟩, rfl⟩
  have hU₄_open : IsOpen {W : Fin 6 → ℂ | gramDet4 W ≠ 0} :=
    isOpen_ne.preimage m7_continuous_gramDet4
  have hK₄_sub : K₄ ⊆ {W : Fin 6 → ℂ | gramDet4 W ≠ 0} := by
    rintro _ ⟨t, _, rfl⟩
    exact gramDet4_s1Phase4_ne_zero t
  obtain ⟨δ₄, hδ₄_pos, hδ₄_sub⟩ := m7_compact_ball_radius hK₄_comp hK₄_ne hU₄_open hK₄_sub
  let δ : ℝ := min δ₁ (min δ₂ (min δ₃ (min δ₄ (1 / 1000))))
  have hδ_pos : 0 < δ :=
    lt_min hδ₁_pos (lt_min hδ₂_pos (lt_min hδ₃_pos (lt_min hδ₄_pos (by norm_num))))
  refine ⟨δ, hδ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))) (by norm_num)
  · intro W hW u hu
    have hδ_le : δ ≤ δ₁ := min_le_left _ _
    have hp : (W, u) ∈ Metric.ball (s1Phase4 0, u) δ₁ := by
      rw [Metric.mem_ball] at hW ⊢
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hW.trans_le hδ_le) hδ₁_pos
    have hmem : (W, u) ∈ U_gam := hδ₁_sub (s1Phase4 0, u) ⟨rfl, hu⟩ hp
    exact hmem
  · intro t ht W hW u hu
    have hδ_le : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
    have hp : (W, u) ∈ Metric.ball (s1Phase4 t, u) δ₂ := by
      rw [Metric.mem_ball] at hW ⊢
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hW.trans_le hδ_le) hδ₂_pos
    have hmem : (W, u) ∈ U_gam := hδ₂_sub (s1Phase4 t, u) ⟨⟨t, ht, rfl⟩, hu⟩ hp
    exact hmem
  · intro t ht W hW
    have hδ_le : δ ≤ δ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact hδ₃_sub (s1Phase4 t) ⟨t, ht, rfl⟩ (Metric.ball_subset_ball hδ_le hW)
  · intro t ht W hW
    have hδ_le : δ ≤ δ₄ := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    exact hδ₄_sub (s1Phase4 t) ⟨t, ht, rfl⟩ (Metric.ball_subset_ball hδ_le hW)

def m7_deltaW : ℝ := Classical.choose exists_m7_deltaW

lemma m7_deltaW_spec :
    0 < m7_deltaW ∧ m7_deltaW < 1 / 500 ∧
      (∀ W ∈ Metric.ball (s1Phase4 0) m7_deltaW, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
        m7_gammaB W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100),
        ∀ W ∈ Metric.ball (s1Phase4 t) m7_deltaW, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
          m7_gammaB W u ∈ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (3 * Real.pi / 20),
        Metric.ball (s1Phase4 t) m7_deltaW ⊆ invariantPermutedTube4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100),
        ∀ W ∈ Metric.ball (s1Phase4 t) m7_deltaW, gramDet4 W ≠ 0) :=
  Classical.choose_spec exists_m7_deltaW

def m7_WBase : Set (Fin 6 → ℂ) :=
  ⋃ t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100), Metric.ball (s1Phase4 t) m7_deltaW

def m7_WCone : Set (Fin 6 → ℂ) :=
  ⋃ c ∈ Set.Ioi (0 : ℝ), (fun W : Fin 6 → ℂ => (c : ℂ) • W) '' m7_WBase

lemma isOpen_m7_WBase : IsOpen m7_WBase :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

lemma s1Phase4_mem_m7_WBase {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (21 * Real.pi / 100)) :
    s1Phase4 t ∈ m7_WBase :=
  Set.mem_biUnion ht (Metric.mem_ball_self m7_deltaW_spec.1)

lemma m7_WBase_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m7_WBase) : permInv4 π W ∈ m7_WBase := by
  obtain ⟨t, ht, hball⟩ := Set.mem_iUnion₂.mp hW
  refine Set.mem_biUnion ht ?_
  rw [Metric.mem_ball, dist_eq_norm] at hball ⊢
  rw [← s1Phase4_permInv4 π t]
  have hnorm : ‖permInv4 π W - permInv4 π (s1Phase4 t)‖ ≤ ‖W - s1Phase4 t‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    change ‖W (permPairIdx4 π k) - s1Phase4 t (permPairIdx4 π k)‖ ≤ ‖W - s1Phase4 t‖
    exact norm_le_pi_norm (W - s1Phase4 t) (permPairIdx4 π k)
  exact hnorm.trans_lt hball

lemma isConnected_m7_WBase : IsConnected m7_WBase := by
  have hx₀ : s1Phase4 0 ∈ m7_WBase := s1Phase4_mem_m7_WBase ⟨le_rfl, by positivity⟩
  refine ⟨⟨s1Phase4 0, hx₀⟩, m7_isPreconnected_of_point_cover hx₀ fun W hW => ?_⟩
  obtain ⟨t, ht, hball⟩ := Set.mem_iUnion₂.mp hW
  refine ⟨Metric.ball (s1Phase4 t) m7_deltaW ∪ s1Phase4 '' Set.Icc 0 (21 * Real.pi / 100),
    Set.union_subset (fun _ hz => Set.mem_biUnion ht hz)
      (fun _ ⟨s, hs, hse⟩ => hse ▸ s1Phase4_mem_m7_WBase hs),
    Or.inl hball, Or.inr ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, ?_⟩
  exact (convex_ball (s1Phase4 t) m7_deltaW).isPreconnected.union'
    ⟨s1Phase4 t, Metric.mem_ball_self m7_deltaW_spec.1, ⟨t, ht, rfl⟩⟩
    (isPreconnected_Icc.image s1Phase4 m7_continuous_s1Phase4.continuousOn)

lemma m7_WBase_subset_m7_WCone : m7_WBase ⊆ m7_WCone := fun W hW =>
  Set.mem_biUnion (Set.mem_Ioi.mpr (one_pos : (0 : ℝ) < 1)) ⟨W, hW, by simp⟩

lemma isOpen_m7_WCone : IsOpen m7_WCone := by
  refine isOpen_biUnion fun c (hc : 0 < c) => ?_
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hsmul : ((fun W : Fin 6 → ℂ => (c : ℂ) • W) '' m7_WBase) =
      (fun W : Fin 6 → ℂ => (c : ℂ)⁻¹ • W) ⁻¹' m7_WBase := by
    ext W
    constructor
    · rintro ⟨V, hV, rfl⟩
      change (c : ℂ)⁻¹ • (c : ℂ) • V ∈ m7_WBase
      rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    · intro hW
      refine ⟨(c : ℂ)⁻¹ • W, hW, ?_⟩
      dsimp only
      rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  rw [hsmul]
  exact isOpen_m7_WBase.preimage (continuous_id.const_smul (c : ℂ)⁻¹)

lemma m7_WCone_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m7_WCone) : permInv4 π W ∈ m7_WCone := by
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
  refine Set.mem_biUnion hc ⟨permInv4 π V, m7_WBase_perm_invariant π hV, ?_⟩
  ext k; rfl

lemma m7_WCone_scale_invariant {r : ℝ} (hr : 0 < r) {W : Fin 6 → ℂ}
    (hW : W ∈ m7_WCone) : (r : ℂ) • W ∈ m7_WCone := by
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
  refine Set.mem_biUnion (mul_pos hr hc) ⟨V, hV, ?_⟩
  change (((r * c : ℝ) : ℂ) • V) = (r : ℂ) • ((c : ℂ) • V)
  rw [smul_smul, Complex.ofReal_mul]

lemma isConnected_m7_WCone : IsConnected m7_WCone := by
  have hx₀ : s1Phase4 0 ∈ m7_WCone :=
    m7_WBase_subset_m7_WCone (s1Phase4_mem_m7_WBase ⟨le_rfl, by positivity⟩)
  refine ⟨⟨s1Phase4 0, hx₀⟩, m7_isPreconnected_of_point_cover hx₀ fun W hW => ?_⟩
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
  let ray : Set (Fin 6 → ℂ) := (fun r : ℝ => (r : ℂ) • s1Phase4 0) '' Set.Ioi 0
  have hray_pre : IsPreconnected ray :=
    isPreconnected_Ioi.image _ ((Complex.continuous_ofReal.smul continuous_const).continuousOn)
  have hray_sub : ray ⊆ m7_WCone := by
    rintro _ ⟨r, hr, rfl⟩
    exact Set.mem_biUnion hr ⟨s1Phase4 0, s1Phase4_mem_m7_WBase ⟨le_rfl, by positivity⟩, rfl⟩
  let S_c : Set (Fin 6 → ℂ) := (fun U : Fin 6 → ℂ => (c : ℂ) • U) '' m7_WBase
  have hscaled_pre : IsPreconnected S_c :=
    isConnected_m7_WBase.isPreconnected.image _ (continuous_id.const_smul (c : ℂ)).continuousOn
  have hscaled_sub : S_c ⊆ m7_WCone := fun _ hx => Set.mem_biUnion hc hx
  refine ⟨S_c ∪ ray, Set.union_subset hscaled_sub hray_sub,
    Or.inl ⟨V, hV, rfl⟩, Or.inr ⟨1, Set.mem_Ioi.mpr one_pos, by simp⟩, ?_⟩
  exact hscaled_pre.union'
    ⟨(c : ℂ) • s1Phase4 0, ⟨s1Phase4 0, s1Phase4_mem_m7_WBase ⟨le_rfl, by positivity⟩, rfl⟩,
      ⟨c, hc, rfl⟩⟩
    hray_pre

lemma isPreconnected_m7_WBase_inter_PET4 :
    IsPreconnected (m7_WBase ∩ invariantPermutedTube4) := by
  have h0_mem : s1Phase4 0 ∈ m7_WBase ∩ invariantPermutedTube4 :=
    ⟨s1Phase4_mem_m7_WBase ⟨le_rfl, by positivity⟩,
      m7_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ (Metric.mem_ball_self m7_deltaW_spec.1)⟩
  refine m7_isPreconnected_of_point_cover h0_mem fun W ⟨hW_base, hW_pet⟩ => ?_
  obtain ⟨t, ht, hW_ball⟩ := Set.mem_iUnion₂.mp hW_base
  by_cases ht_le : t ≤ 3 * Real.pi / 20
  · refine ⟨Metric.ball (s1Phase4 t) m7_deltaW ∪ s1Phase4 '' Set.Icc 0 (3 * Real.pi / 20),
      Set.union_subset
        (fun V hV => ⟨Set.mem_biUnion ht hV, m7_deltaW_spec.2.2.2.2.1 t ⟨ht.1, ht_le⟩ hV⟩)
        (fun _ ⟨s, hs, hse⟩ => hse ▸ ⟨s1Phase4_mem_m7_WBase ⟨hs.1, hs.2.trans
          (by linarith [Real.pi_pos])⟩,
            m7_deltaW_spec.2.2.2.2.1 s hs (Metric.mem_ball_self m7_deltaW_spec.1)⟩),
      Or.inl hW_ball, Or.inr ⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, ?_⟩
    exact (convex_ball (s1Phase4 t) m7_deltaW).isPreconnected.union'
      ⟨s1Phase4 t, Metric.mem_ball_self m7_deltaW_spec.1, ⟨t, ⟨ht.1, ht_le⟩, rfl⟩⟩
      (isPreconnected_Icc.image s1Phase4 m7_continuous_s1Phase4.continuousOn)
  · have ht_lo : 3 * Real.pi / 20 ≤ t := le_of_not_ge ht_le
    have ht_hi : t ≤ 11 * Real.pi / 50 := by linarith [ht.2, Real.pi_pos]
    have hW_ball_500 : dist W (s1Phase4 t) < 1 / 500 :=
      (Metric.mem_ball.mp hW_ball).trans m7_deltaW_spec.2.1
    let arc : Set (Fin 6 → ℂ) :=
      (fun s : ℝ => Complex.exp (-((s : ℂ) * Complex.I)) • W) '' Set.Icc 0 t
    have harc_cont : Continuous (fun s : ℝ => Complex.exp (-((s : ℂ) * Complex.I)) • W) :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const).neg).smul
        continuous_const
    have harc_pre : IsPreconnected arc := isPreconnected_Icc.image _ harc_cont.continuousOn
    have hrot_ball : ∀ s ∈ Set.Icc 0 t,
        Complex.exp (-((s : ℂ) * Complex.I)) • W ∈ Metric.ball (s1Phase4 (t - s)) m7_deltaW := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm] at hW_ball ⊢
      have hs1_rot : Complex.exp (-((s : ℂ) * Complex.I)) • s1Phase4 t = s1Phase4 (t - s) := by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, s1Phase4]
        rw [mul_neg, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [← hs1_rot, ← smul_sub, norm_smul]
      have hnorm1 : ‖Complex.exp (-((s : ℂ) * Complex.I))‖ = 1 := by
        rw [show -((s : ℂ) * Complex.I) = ((-s : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I (-s)
      rwa [hnorm1, one_mul]
    have harc_sub : arc ⊆ m7_WBase ∩ invariantPermutedTube4 := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨Set.mem_biUnion ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩ (hrot_ball s hs), ?_⟩
      exact s1Phase4_ball_phase_retract_mem_PET4 ht_lo ht_hi hW_ball_500 hW_pet s hs
    have hball0_sub : Metric.ball (s1Phase4 0) m7_deltaW ⊆ m7_WBase ∩ invariantPermutedTube4 :=
      fun V hV => ⟨Set.mem_biUnion ⟨le_rfl, by positivity⟩ hV,
        m7_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV⟩
    refine ⟨arc ∪ Metric.ball (s1Phase4 0) m7_deltaW, Set.union_subset harc_sub hball0_sub,
      Or.inl ⟨0, ⟨le_rfl, ht.1⟩, by simp⟩, Or.inr (Metric.mem_ball_self m7_deltaW_spec.1), ?_⟩
    exact harc_pre.union'
      ⟨Complex.exp (-((t : ℂ) * Complex.I)) • W, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩,
        by simpa [sub_self] using hrot_ball t ⟨ht.1, le_rfl⟩⟩
      (convex_ball (s1Phase4 0) m7_deltaW).isPreconnected

lemma isPreconnected_m7_WCone_inter_PET4 :
    IsPreconnected (m7_WCone ∩ invariantPermutedTube4) := by
  have h0_mem : s1Phase4 0 ∈ m7_WCone ∩ invariantPermutedTube4 :=
    ⟨m7_WBase_subset_m7_WCone (s1Phase4_mem_m7_WBase ⟨le_rfl, by positivity⟩),
      m7_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ (Metric.mem_ball_self m7_deltaW_spec.1)⟩
  refine m7_isPreconnected_of_point_cover h0_mem fun W ⟨hW_cone, hW_pet⟩ => ?_
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW_cone
  have hc_pos : 0 < c := hc
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hV_pet : V ∈ invariantPermutedTube4 := by
    have hinv := invariantPermutedTube4_pos_smul (inv_pos.mpr hc_pos) hW_pet
    rwa [Complex.ofReal_inv, smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hinv
  let S_c : Set (Fin 6 → ℂ) :=
    (fun U : Fin 6 → ℂ => (c : ℂ) • U) '' (m7_WBase ∩ invariantPermutedTube4)
  have hSc_pre : IsPreconnected S_c :=
    isPreconnected_m7_WBase_inter_PET4.image _ (continuous_id.const_smul (c : ℂ)).continuousOn
  have hSc_sub : S_c ⊆ m7_WCone ∩ invariantPermutedTube4 := by
    rintro _ ⟨U, ⟨hU_b, hU_p⟩, rfl⟩
    exact ⟨Set.mem_biUnion hc ⟨U, hU_b, rfl⟩, invariantPermutedTube4_pos_smul hc hU_p⟩
  let ray : Set (Fin 6 → ℂ) := (fun r : ℝ => (r : ℂ) • s1Phase4 0) '' Set.Ioi 0
  have hray_pre : IsPreconnected ray :=
    isPreconnected_Ioi.image _ ((Complex.continuous_ofReal.smul continuous_const).continuousOn)
  have hray_sub : ray ⊆ m7_WCone ∩ invariantPermutedTube4 := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨Set.mem_biUnion hr ⟨s1Phase4 0, s1Phase4_mem_m7_WBase ⟨le_rfl, by positivity⟩, rfl⟩,
      invariantPermutedTube4_pos_smul hr h0_mem.2⟩
  refine ⟨S_c ∪ ray, Set.union_subset hSc_sub hray_sub,
    Or.inl ⟨V, ⟨hV, hV_pet⟩, rfl⟩, Or.inr ⟨1, Set.mem_Ioi.mpr one_pos, by simp⟩, ?_⟩
  exact hSc_pre.union'
    ⟨(c : ℂ) • s1Phase4 0,
      ⟨s1Phase4 0, ⟨s1Phase4_mem_m7_WBase ⟨le_rfl, by positivity⟩, h0_mem.2⟩, rfl⟩,
      ⟨c, hc, rfl⟩⟩
    hray_pre

lemma isHolomorphicExtensionDomainC_PET4_union_m7_WCone :
    IsHolomorphicExtensionDomainC invariantPermutedTube4 (invariantPermutedTube4 ∪ m7_WCone) := by
  let B₀ : Set (Fin 6 → ℂ) := Metric.ball (s1Phase4 0) m7_deltaW
  have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
  have hB₀_ne : B₀.Nonempty := ⟨s1Phase4 0, Metric.mem_ball_self m7_deltaW_spec.1⟩
  have hB₀_sub : B₀ ⊆ m7_WCone ∩ invariantPermutedTube4 := fun V hV =>
    ⟨m7_WBase_subset_m7_WCone (Set.mem_biUnion ⟨le_rfl, by positivity⟩ hV),
      m7_deltaW_spec.2.2.2.2.1 0 ⟨le_rfl, by positivity⟩ hV⟩
  refine isHolomorphicExtensionDomainC_union_of_hartogsDiscOn
    isOpen_invariantPermutedTube4 isConnected_invariantPermutedTube4
    isOpen_m7_WCone isConnected_m7_WCone isPreconnected_m7_WCone_inter_PET4
    hB₀_open hB₀_ne hB₀_sub
    isOpen_univ isOpen_univ (Set.subset_univ _) (Set.subset_univ _)
    m7_contDiff_gammaB
    (fun W _ => m7_gammaB_zero W) ?_ ?_
  · intro W hW u hu
    obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW
    obtain ⟨t, ht, hV_ball⟩ := Set.mem_iUnion₂.mp hV
    rw [m7_gammaB_smul]
    exact invariantPermutedTube4_pos_smul hc (m7_deltaW_spec.2.2.2.1 t ht V hV_ball u hu)
  · intro W hW u hu
    exact m7_deltaW_spec.2.2.1 W hW u hu

lemma isHolomorphicExtensionDomainC_PET4_union_conj_m7_WCone :
    IsHolomorphicExtensionDomainC invariantPermutedTube4
      (invariantPermutedTube4 ∪ conjInv4 '' m7_WCone) := by
  have h_eq : invariantPermutedTube4 ∪ conjInv4 '' m7_WCone =
      conjInv4 '' (invariantPermutedTube4 ∪ m7_WCone) := by
    rw [Set.image_union]
    congr 1
    ext W
    constructor
    · intro hW
      exact ⟨conjInv4 W, invariantPermutedTube4_conj_invariant hW, conjInv4_conjInv4 W⟩
    · rintro ⟨V, hV, rfl⟩
      exact invariantPermutedTube4_conj_invariant hV
  rw [h_eq]
  exact isHolomorphicExtensionDomainC_conjInv4 isOpen_invariantPermutedTube4
    (fun _ hW => invariantPermutedTube4_conj_invariant hW)
    isHolomorphicExtensionDomainC_PET4_union_m7_WCone

lemma m7_WCone_diff_PET4_props {W : Fin 6 → ℂ}
    (hW : W ∈ m7_WCone \ invariantPermutedTube4) :
    (∀ k : Fin 6, (W k).re < 0 ∧ (W k).im < 0 ∧
      (1 / 8 : ℝ) * |(W k).re| < |(W k).im| ∧ |(W k).im| < |(W k).re|) ∧
    gramDet4 W ≠ 0 := by
  obtain ⟨c, hc, V, hV, rfl⟩ := Set.mem_iUnion₂.mp hW.1
  obtain ⟨t, ht, hV_ball⟩ := Set.mem_iUnion₂.mp hV
  have ht_gt : 3 * Real.pi / 20 < t := by
    by_contra hle
    exact hW.2 (invariantPermutedTube4_pos_smul hc
      (m7_deltaW_spec.2.2.2.2.1 t ⟨ht.1, le_of_not_gt hle⟩ hV_ball))
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  have ht_lo : (0.4712 : ℝ) ≤ t := by linarith
  have ht_hi : t ≤ (0.6598 : ℝ) := by linarith [ht.2]
  have hcos_lb : (0.78 : ℝ) < Real.cos t := by
    have h1 := m7_one_sub_sq_div_two_le_cos ht.1
    have h2 : t ^ 2 ≤ (0.6598 : ℝ) ^ 2 := pow_le_pow_left₀ ht.1 ht_hi 2
    linarith
  have hcos_ub : Real.cos t < (0.896 : ℝ) := by
    have hsin2 := m7_sub_cube_div_six_le_sin (show (0 : ℝ) ≤ t / 2 by linarith)
    have h2_lo : (0.2356 : ℝ) ≤ t / 2 := by linarith
    have h2_ub : (t / 2) ^ 3 ≤ (0.3299 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have hs_lb : (0.229 : ℝ) < Real.sin (t / 2) := by linarith
    have hsin_sq : (0.229 : ℝ) ^ 2 < Real.sin (t / 2) ^ 2 := by nlinarith
    have hd := Real.cos_two_mul' (t / 2)
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    have h2 : 2 * (t / 2) = t := by ring
    rw [h2] at hd
    linarith
  have hsin_lb : (0.42 : ℝ) < Real.sin t := by
    have h1 := m7_sub_cube_div_six_le_sin ht.1
    have h3 : t ^ 3 ≤ (0.6598 : ℝ) ^ 3 := pow_le_pow_left₀ ht.1 ht_hi 3
    linarith
  have hsin_ub : Real.sin t < (0.63 : ℝ) := by
    have hsin_nn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith
  have hV_prop : ∀ k : Fin 6, (V k).re < 0 ∧ (V k).im < 0 ∧
      (1 / 8 : ℝ) * |(V k).re| < |(V k).im| ∧ |(V k).im| < |(V k).re| := by
    intro k
    have hk_norm : ‖(V - s1Phase4 t) k‖ < 1 / 500 := by
      have h1 : ‖(V - s1Phase4 t) k‖ ≤ ‖V - s1Phase4 t‖ := norm_le_pi_norm (V - s1Phase4 t) k
      have h2 : ‖V - s1Phase4 t‖ < m7_deltaW := by simpa [dist_eq_norm] using hV_ball
      exact h1.trans_lt (h2.trans m7_deltaW_spec.2.1)
    have hre_err := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hk_norm)
    have him_err := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hk_norm)
    have hs1_re : (s1Phase4 t k).re = -Real.cos t := by simp [s1Phase4, Complex.exp_ofReal_mul_I_re]
    have hs1_im : (s1Phase4 t k).im = -Real.sin t := by simp [s1Phase4, Complex.exp_ofReal_mul_I_im]
    simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im, hs1_re, hs1_im] at hre_err him_err
    have hre_lt : (V k).re < -(0.778 : ℝ) := by linarith [hre_err.2]
    have hre_gt : -(0.898 : ℝ) < (V k).re := by linarith [hre_err.1]
    have him_lt : (V k).im < -(0.418 : ℝ) := by linarith [him_err.2]
    have him_gt : -(0.632 : ℝ) < (V k).im := by linarith [him_err.1]
    have hre_neg : (V k).re < 0 := by linarith
    have him_neg : (V k).im < 0 := by linarith
    rw [abs_of_neg hre_neg, abs_of_neg him_neg]
    exact ⟨hre_neg, him_neg, by linarith, by linarith⟩
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨hre, him, h1, h2⟩ := hV_prop k
    rw [abs_of_neg hre, abs_of_neg him] at h1 h2
    have hre_c : (((c : ℝ) : ℂ) • V) k = (c : ℂ) * V k := rfl
    have hre_val : ((((c : ℝ) : ℂ) • V) k).re = c * (V k).re := by simp [hre_c]
    have him_val : ((((c : ℝ) : ℂ) • V) k).im = c * (V k).im := by simp [hre_c]
    rw [hre_val, him_val]
    have hcre : c * (V k).re < 0 := mul_neg_of_pos_of_neg hc hre
    have hcim : c * (V k).im < 0 := mul_neg_of_pos_of_neg hc him
    rw [abs_of_neg hcre, abs_of_neg hcim]
    exact ⟨hcre, hcim, by nlinarith, by nlinarith⟩
  · rw [gramDet4_smul]
    exact mul_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hc.ne'))
      (m7_deltaW_spec.2.2.2.2.2 t ht V hV_ball)

lemma m7_conj_WCone_diff_PET4_props {W : Fin 6 → ℂ}
    (hW : W ∈ conjInv4 '' m7_WCone \ invariantPermutedTube4) :
    (∀ k : Fin 6, (W k).re < 0 ∧ 0 < (W k).im ∧
      (1 / 8 : ℝ) * |(W k).re| < |(W k).im| ∧ |(W k).im| < |(W k).re|) ∧
    gramDet4 W ≠ 0 := by
  obtain ⟨V, hV_cone, rfl⟩ := hW.1
  have hV_not_pet : V ∉ invariantPermutedTube4 := fun h =>
    hW.2 (invariantPermutedTube4_conj_invariant h)
  obtain ⟨hV_p, hV_det⟩ := m7_WCone_diff_PET4_props ⟨hV_cone, hV_not_pet⟩
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨hre, him, h1, h2⟩ := hV_p k
    have hcre : (conjInv4 V k).re = (V k).re := by simp [conjInv4, conjVecC]
    have hcim : (conjInv4 V k).im = -(V k).im := by simp [conjInv4, conjVecC]
    rw [hcre, hcim, abs_neg]
    exact ⟨hre, by linarith, h1, h2⟩
  · rw [gramDet4_conjInv4]
    exact star_ne_zero.mpr hV_det

def m7InvExtDomain4 : Set (Fin 6 → ℂ) :=
  (m4InvExtDomain4 ∪ m7_WCone) ∪ conjInv4 '' m7_WCone

def m7ConfigExtDomain4 : Set (Fin 4 → Fin 4 → ℂ) :=
  invariantMap4 ⁻¹' m7InvExtDomain4

private lemma m7_WCone_disj_m4_diff_PET4 :
    Disjoint m7_WCone (m4InvExtDomain4 \ invariantPermutedTube4) := by
  rw [Set.disjoint_left]
  intro W hW_cone hW_m4
  obtain ⟨hW_p, _⟩ := m7_WCone_diff_PET4_props ⟨hW_cone, hW_m4.2⟩
  rcases m4InvExtDomain4_diff_PET4_cone_or_gtIm hW_m4 with ⟨hcone, -⟩ | ⟨k, hk⟩
  · exact absurd (hW_p 0).2.2.1 (not_lt.mpr (hcone 0).2.le)
  · exact absurd (hW_p k).2.2.2 (not_lt.mpr hk.le)

private lemma m7_conj_WCone_disj_m4WCone_diff_PET4 :
    Disjoint (conjInv4 '' m7_WCone) ((m4InvExtDomain4 ∪ m7_WCone) \ invariantPermutedTube4) := by
  rw [Set.disjoint_left]
  intro W hW_conj hW_m4c
  obtain ⟨hW_p, _⟩ := m7_conj_WCone_diff_PET4_props ⟨hW_conj, hW_m4c.2⟩
  rcases hW_m4c.1 with hW_m4 | hW_cone
  · rcases m4InvExtDomain4_diff_PET4_cone_or_gtIm ⟨hW_m4, hW_m4c.2⟩ with ⟨hcone, -⟩ | ⟨k, hk⟩
    · exact absurd (hW_p 0).2.2.1 (not_lt.mpr (hcone 0).2.le)
    · exact absurd (hW_p k).2.2.2 (not_lt.mpr hk.le)
  · obtain ⟨hW_p2, _⟩ := m7_WCone_diff_PET4_props ⟨hW_cone, hW_m4c.2⟩
    linarith [(hW_p 0).2.1, (hW_p2 0).2.1]

theorem isHolomorphicExtensionDomainC_m7InvExtDomain4 :
    IsHolomorphicExtensionDomainC invariantPermutedTube4 m7InvExtDomain4 := by
  have hstep1 : IsHolomorphicExtensionDomainC m4InvExtDomain4 (m4InvExtDomain4 ∪ m7_WCone) :=
    m4_lift_superset isConnected_invariantPermutedTube4.nonempty
      isOpen_m4InvExtDomain4 isConnected_m4InvExtDomain4
      isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1
      m7_WCone_disj_m4_diff_PET4
      isHolomorphicExtensionDomainC_PET4_union_m7_WCone
  have hstep2 : IsHolomorphicExtensionDomainC (m4InvExtDomain4 ∪ m7_WCone) m7InvExtDomain4 :=
    m4_lift_superset isConnected_invariantPermutedTube4.nonempty
      hstep1.1 hstep1.2.1
      (isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1.trans Set.subset_union_left)
      m7_conj_WCone_disj_m4WCone_diff_PET4
      isHolomorphicExtensionDomainC_PET4_union_conj_m7_WCone
  exact isHolomorphicExtensionDomainC_trans
    isHolomorphicExtensionDomainC_m4InvExtDomain4
    (isHolomorphicExtensionDomainC_trans hstep1 hstep2)

theorem isOpen_m7InvExtDomain4 : IsOpen m7InvExtDomain4 :=
  isHolomorphicExtensionDomainC_m7InvExtDomain4.1

theorem isConnected_m7InvExtDomain4 : IsConnected m7InvExtDomain4 :=
  isHolomorphicExtensionDomainC_m7InvExtDomain4.2.1

theorem m4InvExtDomain4_subset_m7InvExtDomain4 : m4InvExtDomain4 ⊆ m7InvExtDomain4 :=
  fun _ h => Or.inl (Or.inl h)

theorem s1Phase4_21pi100_mem_m7InvExtDomain4 :
    s1Phase4 (21 * Real.pi / 100) ∈ m7InvExtDomain4 :=
  Or.inl (Or.inr (m7_WBase_subset_m7_WCone
    (s1Phase4_mem_m7_WBase ⟨by positivity, le_rfl⟩)))

theorem s1Phase4_21pi100_notMem_m4InvExtDomain4 :
    s1Phase4 (21 * Real.pi / 100) ∉ m4InvExtDomain4 := by
  intro hm4
  exact absurd (Set.disjoint_left.mp m7_WCone_disj_m4_diff_PET4
    (m7_WBase_subset_m7_WCone (s1Phase4_mem_m7_WBase ⟨by positivity, le_rfl⟩)))
    (fun h => h ⟨hm4, s1Phase4_21pi100_notMem_PET4⟩)

theorem s1Phase4_neg_21pi100_mem_m7InvExtDomain4 :
    s1Phase4 (-(21 * Real.pi / 100)) ∈ m7InvExtDomain4 := by
  rw [← s1Phase4_conjInv4]
  exact Or.inr ⟨s1Phase4 (21 * Real.pi / 100),
    m7_WBase_subset_m7_WCone (s1Phase4_mem_m7_WBase ⟨by positivity, le_rfl⟩), rfl⟩

theorem s1Phase4_neg_21pi100_notMem_m4InvExtDomain4 :
    s1Phase4 (-(21 * Real.pi / 100)) ∉ m4InvExtDomain4 := by
  intro hm4
  exact s1Phase4_21pi100_notMem_m4InvExtDomain4
    (by simpa [s1Phase4_conjInv4] using m4InvExtDomain4_conj_invariant hm4)

theorem m4InvExtDomain4_ssubset_m7InvExtDomain4 : m4InvExtDomain4 ⊂ m7InvExtDomain4 :=
  ⟨m4InvExtDomain4_subset_m7InvExtDomain4, fun h =>
    s1Phase4_21pi100_notMem_m4InvExtDomain4 (h s1Phase4_21pi100_mem_m7InvExtDomain4)⟩

theorem m7InvExtDomain4_perm_invariant (π : Equiv.Perm (Fin 4)) {W : Fin 6 → ℂ}
    (hW : W ∈ m7InvExtDomain4) : permInv4 π W ∈ m7InvExtDomain4 := by
  rcases hW with (hW | hW) | ⟨V, hV, rfl⟩
  · exact Or.inl (Or.inl (m4InvExtDomain4_perm_invariant π hW))
  · exact Or.inl (Or.inr (m7_WCone_perm_invariant π hW))
  · refine Or.inr ⟨permInv4 π V, m7_WCone_perm_invariant π hV, ?_⟩
    ext k; rfl

theorem m7InvExtDomain4_conj_invariant {W : Fin 6 → ℂ}
    (hW : W ∈ m7InvExtDomain4) : conjInv4 W ∈ m7InvExtDomain4 := by
  rcases hW with (hW | hW) | ⟨V, hV, rfl⟩
  · exact Or.inl (Or.inl (m4InvExtDomain4_conj_invariant hW))
  · exact Or.inr ⟨W, hW, rfl⟩
  · rw [conjInv4_conjInv4]
    exact Or.inl (Or.inr hV)

theorem m7InvExtDomain4_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 6 → ℂ}
    (hW : W ∈ m7InvExtDomain4) : (c : ℂ) • W ∈ m7InvExtDomain4 := by
  rcases hW with (hW | hW) | ⟨V, hV, rfl⟩
  · exact Or.inl (Or.inl (m4InvExtDomain4_scale_invariant hc hW))
  · exact Or.inl (Or.inr (m7_WCone_scale_invariant hc hW))
  · refine Or.inr ⟨(c : ℂ) • V, m7_WCone_scale_invariant hc hV, ?_⟩
    ext k
    simp only [conjInv4, conjVecC, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]

theorem negRealOrthant4_subset_m7InvExtDomain4 :
    negRealOrthant4 ⊆ m7InvExtDomain4 :=
  negRealOrthant4_subset_m4InvExtDomain4.trans m4InvExtDomain4_subset_m7InvExtDomain4

theorem realSpacelikeInv4_subset_m7InvExtDomain4 :
    realSpacelikeInv4 ⊆ m7InvExtDomain4 :=
  realSpacelikeInv4_subset_m4InvExtDomain4.trans m4InvExtDomain4_subset_m7InvExtDomain4

theorem m7InvExtDomain4_gramDet4_ne_zero_of_notMem_pet {W : Fin 6 → ℂ}
    (hW : W ∈ m7InvExtDomain4) (hnot : W ∉ invariantPermutedTube4) :
    gramDet4 W ≠ 0 := by
  rcases hW with (hW | hW) | hW
  · exact m4InvExtDomain4_gramDet4_ne_zero_of_notMem_pet hW hnot
  · exact (m7_WCone_diff_PET4_props ⟨hW, hnot⟩).2
  · exact (m7_conj_WCone_diff_PET4_props ⟨hW, hnot⟩).2

theorem tetThreeQuarterPi4_notMem_m7InvExtDomain4 :
    tetThreeQuarterPi4 ∉ m7InvExtDomain4 := by
  have hre : 0 < (tetThreeQuarterPi4 0).re := by
    have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
    have h1 := m7_one_sub_sq_div_two_le_cos (show (0 : ℝ) ≤ Real.pi / 4 by positivity)
    have hcos_lb : (0.5 : ℝ) < Real.cos (Real.pi / 4) := by
      have h2 : (Real.pi / 4) ^ 2 ≤ (3.1416 / 4 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    have hcos34 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
    simp only [tetThreeQuarterPi4, Complex.neg_re, Complex.exp_ofReal_mul_I_re, hcos34]
    linarith
  rintro ((hm4 | hcone) | hconj)
  · exact tetThreeQuarterPi4_notMem_m4InvExtDomain4 hm4
  · have hnot_pet : tetThreeQuarterPi4 ∉ invariantPermutedTube4 := fun h =>
      tetThreeQuarterPi4_notMem_m4InvExtDomain4
        (isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1 h)
    linarith [(m7_WCone_diff_PET4_props ⟨hcone, hnot_pet⟩).1 0]
  · have hnot_pet : tetThreeQuarterPi4 ∉ invariantPermutedTube4 := fun h =>
      tetThreeQuarterPi4_notMem_m4InvExtDomain4
        (isHolomorphicExtensionDomainC_m4InvExtDomain4.2.2.1 h)
    linarith [(m7_conj_WCone_diff_PET4_props ⟨hconj, hnot_pet⟩).1 0]

theorem m7InvExtDomain4_subset_kw4OuterDomain4 :
    m7InvExtDomain4 ⊆ kw4OuterDomain4 :=
  holomorphicExtensionC_subset_kw4OuterDomain4 isHolomorphicExtensionDomainC_m7InvExtDomain4

theorem m7InvExtDomain4_subset_invariantCutDomain4 :
    m7InvExtDomain4 ⊆ invariantCutDomain4 :=
  m7InvExtDomain4_subset_kw4OuterDomain4.trans kw4OuterDomain4_subset_invariantCutDomain4

end

end QFT
