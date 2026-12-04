import QFT.Envelope.FourPoint.PatchC
import QFT.Envelope.FourPoint.PatchD.CertDefs
import QFT.Envelope.FourPoint.PatchD.CertData1
import QFT.Envelope.FourPoint.PatchD.CertData2
import QFT.Envelope.FourPoint.PatchD.CertData3

open scoped Topology BigOperators
open Geometry
namespace QFT
noncomputable section

lemma qnn_spec {a : ZQ} (h : qnn a = true) : qpos a = true ∧ 0 ≤ zqValR a := by
  dsimp [qnn] at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  simpa [zqValR] using qle_spec (by decide) h.1 h.2

lemma qaddR_pos {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) :
    qpos (qaddR a b) = true := by
  dsimp [qaddR]
  split_ifs with h1 h2 h3 h4
  · exact hb
  · exact ha
  · decide
  · exact ha
  · exact qadd_pos ha hb

lemma qsubR_pos {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) :
    qpos (qsubR a b) = true :=
  qaddR_pos ha (qneg_pos hb)

lemma qmulR_pos {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) :
    qpos (qmulR a b) = true := by
  dsimp [qmulR]
  split_ifs with h1 h2 h3
  · decide
  · exact hb
  · exact ha
  · exact qmul_pos ha hb

lemma qaddR_spec {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) :
    zqValR (qaddR a b) = zqValR a + zqValR b := by
  dsimp [qaddR]
  split_ifs with h1 h2 h3 h4
  · have ha0 : a.1 = 0 := by simpa using h1
    simp [zqValR, ha0]
  · have hb0 : b.1 = 0 := by simpa using h2
    simp [zqValR, hb0]
  · have hden : a.2 = b.2 := by simpa using h3
    have hsum0 : a.1 + b.1 = 0 := by simpa using h4
    have hadd0 : (a.1 : ℝ) + (b.1 : ℝ) = 0 := by exact_mod_cast hsum0
    simp only [zqValR, ← hden]
    simp [← add_div, hadd0]
  · have hden : a.2 = b.2 := by simpa using h3
    simp only [zqValR, ← hden, Int.cast_add, add_div]
  · exact qadd_spec ha hb

lemma qsubR_spec {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) :
    zqValR (qsubR a b) = zqValR a - zqValR b := by
  dsimp [qsubR]
  rw [qaddR_spec ha (qneg_pos hb), qneg_spec]
  ring

lemma qmulR_spec {a b : ZQ} (_ha : qpos a = true) (_hb : qpos b = true) :
    zqValR (qmulR a b) = zqValR a * zqValR b := by
  dsimp [qmulR]
  split_ifs with h1 h2 h3
  · rcases Bool.or_eq_true_iff.mp h1 with h1a | h1b
    · have ha0 : a.1 = 0 := by simpa using h1a
      simp [zqValR, ha0]
    · have hb0 : b.1 = 0 := by simpa using h1b
      simp [zqValR, hb0]
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨ha1, ha2⟩
    have ha1z : a.1 = 1 := by simpa using ha1
    have ha2z : a.2 = 1 := by simpa using ha2
    simp [zqValR, ha1z, ha2z]
  · rcases Bool.and_eq_true_iff.mp h3 with ⟨hb1, hb2⟩
    have hb1z : b.1 = 1 := by simpa using hb1
    have hb2z : b.2 = 1 := by simpa using hb2
    simp [zqValR, hb1z, hb2z]
  · exact qmul_spec a b

lemma zqAddR_pos {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) : zq2Pos (zqAddR a b) :=
  ⟨qaddR_pos ha.1 hb.1, qaddR_pos ha.2 hb.2⟩

lemma zqSubR_pos {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) : zq2Pos (zqSubR a b) :=
  ⟨qsubR_pos ha.1 hb.1, qsubR_pos ha.2 hb.2⟩

lemma zqScaleR_pos {s : ZQ} {a : ZQ2} (hs : qpos s = true) (ha : zq2Pos a) :
    zq2Pos (zqScaleR s a) :=
  ⟨qmulR_pos hs ha.1, qmulR_pos hs ha.2⟩

lemma zqMulR_pos {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) : zq2Pos (zqMulR a b) :=
  ⟨qsubR_pos (qmul_pos ha.1 hb.1) (qmul_pos ha.2 hb.2),
   qaddR_pos (qmul_pos ha.1 hb.2) (qmul_pos ha.2 hb.1)⟩

lemma zqAddR_val {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) :
    zqValC (zqAddR a b) = zqValC a + zqValC b := by
  apply Complex.ext
  · simp [zqAddR, zqValC, qaddR_spec ha.1 hb.1]
  · simp [zqAddR, zqValC, qaddR_spec ha.2 hb.2]

lemma zqSubR_val {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) :
    zqValC (zqSubR a b) = zqValC a - zqValC b := by
  apply Complex.ext
  · simp [zqSubR, zqValC, qsubR_spec ha.1 hb.1]
  · simp [zqSubR, zqValC, qsubR_spec ha.2 hb.2]

lemma zqScaleR_val {s : ZQ} {a : ZQ2} (hs : qpos s = true) (ha : zq2Pos a) :
    zqValC (zqScaleR s a) = (zqValR s : ℂ) * zqValC a := by
  apply Complex.ext
  · simp [zqScaleR, zqValC, qmulR_spec hs ha.1]
  · simp [zqScaleR, zqValC, qmulR_spec hs ha.2]

lemma zqMulR_val {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) :
    zqValC (zqMulR a b) = zqValC a * zqValC b := by
  apply Complex.ext
  · simp [zqMulR, zqValC, qsubR_spec (qmul_pos ha.1 hb.1) (qmul_pos ha.2 hb.2), qmul_spec]
  · simp [zqMulR, zqValC, qaddR_spec (qmul_pos ha.1 hb.2) (qmul_pos ha.2 hb.1), qmul_spec]

lemma zqNormSqR_pos {a : ZQ2} (ha : zq2Pos a) : qpos (zqNormSqR a) = true :=
  qaddR_pos (qsq_pos ha.1) (qsq_pos ha.2)

lemma zqNormSqR_spec {a : ZQ2} (ha : zq2Pos a) :
    zqValR (zqNormSqR a) = ‖zqValC a‖ ^ 2 := by
  dsimp [zqNormSqR]
  rw [qaddR_spec (qsq_pos ha.1) (qsq_pos ha.2), ← zqNormSq_spec ha.1 ha.2]
  dsimp [zqNormSq]
  rw [qadd_spec (qsq_pos ha.1) (qsq_pos ha.2)]

lemma m9_norm_sq_le_of_zqNormSqR {z : ZQ2} {m : ZQ} (hz : zq2Pos z) (hm : qpos m = true)
    (hm_nn : 0 ≤ zqValR m) (hle : qle (zqNormSqR z) (qsq m) = true) :
    ‖zqValC z‖ ≤ zqValR m := by
  have h1 := qle_spec (zqNormSqR_pos hz) (qsq_pos hm) hle
  rw [zqNormSqR_spec hz, qsq_spec] at h1
  nlinarith [norm_nonneg (zqValC z)]

lemma m9_le_norm_of_sq_le_zqNormSqR {z : ZQ2} {m : ZQ} (hz : zq2Pos z) (hm : qpos m = true)
    (hle : qle (qsq m) (zqNormSqR z) = true) :
    zqValR m ≤ ‖zqValC z‖ := by
  have h1 := qle_spec (qsq_pos hm) (zqNormSqR_pos hz) hle
  rw [zqNormSqR_spec hz, qsq_spec] at h1
  nlinarith [norm_nonneg (zqValC z)]

lemma zqL1R_pos {a : ZQ2} (ha : zq2Pos a) : qpos (zqL1R a) = true :=
  qaddR_pos (qabs_pos ha.1) (qabs_pos ha.2)

lemma zqL1R_spec {a : ZQ2} (ha : zq2Pos a) :
    zqValR (zqL1R a) = |(zqValC a).re| + |(zqValC a).im| := by
  dsimp [zqL1R]
  rw [qaddR_spec (qabs_pos ha.1) (qabs_pos ha.2), ← zqL1_spec ha.1 ha.2]
  dsimp [zqL1]
  rw [qadd_spec (qabs_pos ha.1) (qabs_pos ha.2)]

lemma expT4ZR_pos {z : ZQ2} (hz : zq2Pos z) : zq2Pos (expT4ZR z) := by
  have h2 := zqMulR_pos hz hz
  have h3 := zqMulR_pos h2 hz
  have h4 := zqMulR_pos h3 hz
  exact zqAddR_pos ⟨by decide, by decide⟩
    (zqAddR_pos hz (zqAddR_pos (zqScaleR_pos (by decide) h2)
      (zqAddR_pos (zqScaleR_pos (by decide) h3) (zqScaleR_pos (by decide) h4))))

lemma expT4ZR_eq {z : ZQ2} (hz : zq2Pos z) :
    zqValC (expT4ZR z) = m7_expT4 (zqValC z) := by
  have h2 := zqMulR_pos hz hz
  have h3 := zqMulR_pos h2 hz
  have h4 := zqMulR_pos h3 hz
  have h1p : zq2Pos ((1, 1), (0, 1)) := ⟨by decide, by decide⟩
  dsimp [expT4ZR]
  rw [zqAddR_val h1p (zqAddR_pos hz (zqAddR_pos (zqScaleR_pos (by decide) h2)
        (zqAddR_pos (zqScaleR_pos (by decide) h3) (zqScaleR_pos (by decide) h4)))),
    zqAddR_val hz (zqAddR_pos (zqScaleR_pos (by decide) h2)
      (zqAddR_pos (zqScaleR_pos (by decide) h3) (zqScaleR_pos (by decide) h4))),
    zqAddR_val (zqScaleR_pos (by decide) h2)
      (zqAddR_pos (zqScaleR_pos (by decide) h3) (zqScaleR_pos (by decide) h4)),
    zqAddR_val (zqScaleR_pos (by decide) h3) (zqScaleR_pos (by decide) h4),
    zqScaleR_val (by decide) h2, zqScaleR_val (by decide) h3, zqScaleR_val (by decide) h4,
    zqMulR_val h3 hz, zqMulR_val h2 hz, zqMulR_val hz hz, m7_expT4_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul, div_one]
  have h1v : zqValC ((1, 1), (0, 1)) = 1 := by simp [zqValC, zqValR]
  have hr2 : ((zqValR (1, 2) : ℝ) : ℂ) = 1 / 2 := by simp [zqValR]
  have hr6 : ((zqValR (1, 6) : ℝ) : ℂ) = 1 / 6 := by simp [zqValR]
  have hr24 : ((zqValR (1, 24) : ℝ) : ℂ) = 1 / 24 := by simp [zqValR]
  rw [h1v, hr2, hr6, hr24]
  ring

lemma zq4SubR_pos {a b : ZQ4} (ha : zq4Pos a) (hb : zq4Pos b) : zq4Pos (zq4SubR a b) :=
  ⟨zqSubR_pos ha.1 hb.1, zqSubR_pos ha.2.1 hb.2.1,
   zqSubR_pos ha.2.2.1 hb.2.2.1, zqSubR_pos ha.2.2.2 hb.2.2.2⟩

lemma zq4SubR_val {a b : ZQ4} (ha : zq4Pos a) (hb : zq4Pos b) :
    zq4ValC (zq4SubR a b) = zq4ValC a - zq4ValC b := by
  ext μ
  rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [zq4SubR, zq4ValC, zqSubR_val ha.1 hb.1, zqSubR_val ha.2.1 hb.2.1,
      zqSubR_val ha.2.2.1 hb.2.2.1, zqSubR_val ha.2.2.2 hb.2.2.2]

lemma zq4MulPhR_pos {ph : ZQ2} {v : ZQ4} (hph : zq2Pos ph) (hv : zq4Pos v) :
    zq4Pos (zq4MulPhR ph v) :=
  ⟨zqMulR_pos hph hv.1, zqMulR_pos hph hv.2.1,
   zqMulR_pos hph hv.2.2.1, zqMulR_pos hph hv.2.2.2⟩

lemma zq4MulPhR_val {ph : ZQ2} {v : ZQ4} (hph : zq2Pos ph) (hv : zq4Pos v) :
    zq4ValC (zq4MulPhR ph v) = zqValC ph • zq4ValC v := by
  ext μ
  rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [zq4MulPhR, zq4ValC, zqMulR_val hph hv.1, zqMulR_val hph hv.2.1,
      zqMulR_val hph hv.2.2.1, zqMulR_val hph hv.2.2.2]

lemma lLeftZR_pos (c00 c01 c10 c11 : ZQ2) (v : ZQ4)
    (hc00 : zq2Pos c00) (hc01 : zq2Pos c01) (hc10 : zq2Pos c10) (hc11 : zq2Pos c11)
    (hv : zq4Pos v) : zq4Pos (lLeftZR c00 c01 c10 c11 v) := by
  dsimp [lLeftZR]
  have hi : zq2Pos ((0, 1), (1, 1)) := ⟨by decide, by decide⟩
  have h12 : zq2Pos ((0, 1), (1, 2)) := ⟨by decide, by decide⟩
  have hx00 := zqAddR_pos hv.1 hv.2.2.2
  have hv2i := zqMulR_pos hv.2.2.1 hi
  have hx01 := zqSubR_pos hv.2.1 hv2i
  have hx10 := zqAddR_pos hv.2.1 hv2i
  have hx11 := zqSubR_pos hv.1 hv.2.2.2
  have hy00 := zqAddR_pos (zqMulR_pos hc00 hx00) (zqMulR_pos hc01 hx10)
  have hy01 := zqAddR_pos (zqMulR_pos hc00 hx01) (zqMulR_pos hc01 hx11)
  have hy10 := zqAddR_pos (zqMulR_pos hc10 hx00) (zqMulR_pos hc11 hx10)
  have hy11 := zqAddR_pos (zqMulR_pos hc10 hx01) (zqMulR_pos hc11 hx11)
  exact ⟨zqScaleR_pos (by decide) (zqAddR_pos hy00 hy11),
    zqScaleR_pos (by decide) (zqAddR_pos hy01 hy10),
    zqMulR_pos h12 (zqSubR_pos hy01 hy10),
    zqScaleR_pos (by decide) (zqSubR_pos hy00 hy11)⟩

lemma zq4ValC_lLeftZR_eq (c00 c01 c10 c11 : ZQ2) (v : ZQ4)
    (hc00 : zq2Pos c00) (hc01 : zq2Pos c01) (hc10 : zq2Pos c10) (hc11 : zq2Pos c11)
    (hv : zq4Pos v) :
    zq4ValC (lLeftZR c00 c01 c10 c11 v) = zq4ValC (lLeftZ c00 c01 c10 c11 v) := by
  have hi : zq2Pos ((0, 1), (1, 1)) := ⟨by decide, by decide⟩
  have h12 : zq2Pos ((0, 1), (1, 2)) := ⟨by decide, by decide⟩
  have hx00p := zqAddR_pos hv.1 hv.2.2.2
  have hv2ip := zqMulR_pos hv.2.2.1 hi
  have hx01p := zqSubR_pos hv.2.1 hv2ip
  have hx10p := zqAddR_pos hv.2.1 hv2ip
  have hx11p := zqSubR_pos hv.1 hv.2.2.2
  have hy00p := zqAddR_pos (zqMulR_pos hc00 hx00p) (zqMulR_pos hc01 hx10p)
  have hy01p := zqAddR_pos (zqMulR_pos hc00 hx01p) (zqMulR_pos hc01 hx11p)
  have hy10p := zqAddR_pos (zqMulR_pos hc10 hx00p) (zqMulR_pos hc11 hx10p)
  have hy11p := zqAddR_pos (zqMulR_pos hc10 hx01p) (zqMulR_pos hc11 hx11p)
  have hx00_q := zq2Add_pos hv.1 hv.2.2.2
  have hv2i_q := zq2Mul_pos hv.2.2.1 hi
  have hx01_q := zq2Sub_pos hv.2.1 hv2i_q
  have hx10_q := zq2Add_pos hv.2.1 hv2i_q
  have hx11_q := zq2Sub_pos hv.1 hv.2.2.2
  have hy00_q := zq2Add_pos (zq2Mul_pos hc00 hx00_q) (zq2Mul_pos hc01 hx10_q)
  have hy01_q := zq2Add_pos (zq2Mul_pos hc00 hx01_q) (zq2Mul_pos hc01 hx11_q)
  have hy10_q := zq2Add_pos (zq2Mul_pos hc10 hx00_q) (zq2Mul_pos hc11 hx10_q)
  have hy11_q := zq2Add_pos (zq2Mul_pos hc10 hx01_q) (zq2Mul_pos hc11 hx11_q)
  have hx00_e : zqValC (zqAddR v.1 v.2.2.2) = zqValC (zqAdd v.1 v.2.2.2) := by
    rw [zqAddR_val hv.1 hv.2.2.2, zq2Add_val hv.1 hv.2.2.2]
  have hv2i_e : zqValC (zqMulR v.2.2.1 ((0, 1), (1, 1))) = zqValC (zqMul v.2.2.1 ((0, 1), (1,
    1))) := by
    rw [zqMulR_val hv.2.2.1 hi, zq2Mul_val hv.2.2.1 hi]
  have hx01_e : zqValC (zqSubR v.2.1 (zqMulR v.2.2.1 ((0, 1), (1, 1)))) =
      zqValC (zqSub v.2.1 (zqMul v.2.2.1 ((0, 1), (1, 1)))) := by
    rw [zqSubR_val hv.2.1 hv2ip, zq2Sub_val hv.2.1 hv2i_q, hv2i_e]
  have hx10_e : zqValC (zqAddR v.2.1 (zqMulR v.2.2.1 ((0, 1), (1, 1)))) =
      zqValC (zqAdd v.2.1 (zqMul v.2.2.1 ((0, 1), (1, 1)))) := by
    rw [zqAddR_val hv.2.1 hv2ip, zq2Add_val hv.2.1 hv2i_q, hv2i_e]
  have hx11_e : zqValC (zqSubR v.1 v.2.2.2) = zqValC (zqSub v.1 v.2.2.2) := by
    rw [zqSubR_val hv.1 hv.2.2.2, zq2Sub_val hv.1 hv.2.2.2]
  have hy00_e : zqValC (zqAddR (zqMulR c00 (zqAddR v.1 v.2.2.2))
        (zqMulR c01 (zqAddR v.2.1 (zqMulR v.2.2.1 ((0, 1), (1, 1)))))) =
      zqValC (zqAdd (zqMul c00 (zqAdd v.1 v.2.2.2))
        (zqMul c01 (zqAdd v.2.1 (zqMul v.2.2.1 ((0, 1), (1, 1)))))) := by
    rw [zqAddR_val (zqMulR_pos hc00 hx00p) (zqMulR_pos hc01 hx10p),
      zq2Add_val (zq2Mul_pos hc00 hx00_q) (zq2Mul_pos hc01 hx10_q),
      zqMulR_val hc00 hx00p, zq2Mul_val hc00 hx00_q,
      zqMulR_val hc01 hx10p, zq2Mul_val hc01 hx10_q, hx00_e, hx10_e]
  have hy01_e : zqValC (zqAddR (zqMulR c00 (zqSubR v.2.1 (zqMulR v.2.2.1 ((0, 1), (1, 1)))))
        (zqMulR c01 (zqSubR v.1 v.2.2.2))) =
      zqValC (zqAdd (zqMul c00 (zqSub v.2.1 (zqMul v.2.2.1 ((0, 1), (1, 1)))))
        (zqMul c01 (zqSub v.1 v.2.2.2))) := by
    rw [zqAddR_val (zqMulR_pos hc00 hx01p) (zqMulR_pos hc01 hx11p),
      zq2Add_val (zq2Mul_pos hc00 hx01_q) (zq2Mul_pos hc01 hx11_q),
      zqMulR_val hc00 hx01p, zq2Mul_val hc00 hx01_q,
      zqMulR_val hc01 hx11p, zq2Mul_val hc01 hx11_q, hx01_e, hx11_e]
  have hy10_e : zqValC (zqAddR (zqMulR c10 (zqAddR v.1 v.2.2.2))
        (zqMulR c11 (zqAddR v.2.1 (zqMulR v.2.2.1 ((0, 1), (1, 1)))))) =
      zqValC (zqAdd (zqMul c10 (zqAdd v.1 v.2.2.2))
        (zqMul c11 (zqAdd v.2.1 (zqMul v.2.2.1 ((0, 1), (1, 1)))))) := by
    rw [zqAddR_val (zqMulR_pos hc10 hx00p) (zqMulR_pos hc11 hx10p),
      zq2Add_val (zq2Mul_pos hc10 hx00_q) (zq2Mul_pos hc11 hx10_q),
      zqMulR_val hc10 hx00p, zq2Mul_val hc10 hx00_q,
      zqMulR_val hc11 hx10p, zq2Mul_val hc11 hx10_q, hx00_e, hx10_e]
  have hy11_e : zqValC (zqAddR (zqMulR c10 (zqSubR v.2.1 (zqMulR v.2.2.1 ((0, 1), (1, 1)))))
        (zqMulR c11 (zqSubR v.1 v.2.2.2))) =
      zqValC (zqAdd (zqMul c10 (zqSub v.2.1 (zqMul v.2.2.1 ((0, 1), (1, 1)))))
        (zqMul c11 (zqSub v.1 v.2.2.2))) := by
    rw [zqAddR_val (zqMulR_pos hc10 hx01p) (zqMulR_pos hc11 hx11p),
      zq2Add_val (zq2Mul_pos hc10 hx01_q) (zq2Mul_pos hc11 hx11_q),
      zqMulR_val hc10 hx01p, zq2Mul_val hc10 hx01_q,
      zqMulR_val hc11 hx11p, zq2Mul_val hc11 hx11_q, hx01_e, hx11_e]
  ext μ
  rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl
  · simp only [lLeftZR, lLeftZ, zq4ValC, Matrix.cons_val_zero]
    rw [zqScaleR_val (by decide) (zqAddR_pos hy00p hy11p),
      zqScale_spec, zq2Add_val hy00_q hy11_q, zqAddR_val hy00p hy11p, hy00_e, hy11_e]
  · simp only [lLeftZR, lLeftZ, zq4ValC, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zqScaleR_val (by decide) (zqAddR_pos hy01p hy10p),
      zqScale_spec, zq2Add_val hy01_q hy10_q, zqAddR_val hy01p hy10p, hy01_e, hy10_e]
  · simp only [lLeftZR, lLeftZ, zq4ValC,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [zqMulR_val h12 (zqSubR_pos hy01p hy10p),
      zq2Mul_val h12 (zq2Sub_pos hy01_q hy10_q), zqSubR_val hy01p hy10p, zq2Sub_val hy01_q hy10_q,
      hy01_e, hy10_e]
  · simp only [lLeftZR, lLeftZ, zq4ValC,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [zqScaleR_val (by decide) (zqSubR_pos hy00p hy11p),
      zqScale_spec, zq2Sub_val hy00_q hy11_q, zqSubR_val hy00p hy11p, hy00_e, hy11_e]

lemma imNegZR_lLeftZR_eq (c00 c01 c10 c11 : ZQ2) (v : ZQ4)
    (hc00 : zq2Pos c00) (hc01 : zq2Pos c01) (hc10 : zq2Pos c10) (hc11 : zq2Pos c11)
    (hv : zq4Pos v) :
    zv4ValR (imNegZR (lLeftZR c00 c01 c10 c11 v)) =
      m7_imNeg (m7_Lleft !![zqValC c00, zqValC c01; zqValC c10, zqValC c11] (zq4ValC v)) := by
  have heq := zq4ValC_lLeftZR_eq c00 c01 c10 c11 v hc00 hc01 hc10 hc11 hv
  have h7 := m7_imNeg_Lleft_eq c00 c01 c10 c11 v hc00 hc01 hc10 hc11 hv
  rw [← h7]
  ext μ
  rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl
  · have h0 : zqValR (lLeftZR c00 c01 c10 c11 v).1.2 = zqValR (lLeftZ c00 c01 c10 c11 v).1.2 := by
      simpa [zq4ValC, zqValC] using congrArg Complex.im (congr_fun heq 0)
    simp [imNegZR, imNegZ, zv4ValR, qneg_spec, h0]
  · have h1 : zqValR (lLeftZR c00 c01 c10 c11 v).2.1.2 =
      zqValR (lLeftZ c00 c01 c10 c11 v).2.1.2 := by
      simpa [zq4ValC, zqValC] using congrArg Complex.im (congr_fun heq 1)
    simp [imNegZR, imNegZ, zv4ValR, qneg_spec, h1]
  · have h2 : zqValR (lLeftZR c00 c01 c10 c11 v).2.2.1.2 =
      zqValR (lLeftZ c00 c01 c10 c11 v).2.2.1.2 := by
      simpa [zq4ValC, zqValC] using congrArg Complex.im (congr_fun heq 2)
    simp [imNegZR, imNegZ, zv4ValR, qneg_spec, h2]
  · have h3 : zqValR (lLeftZR c00 c01 c10 c11 v).2.2.2.2 =
      zqValR (lLeftZ c00 c01 c10 c11 v).2.2.2.2 := by
      simpa [zq4ValC, zqValC] using congrArg Complex.im (congr_fun heq 3)
    simp [imNegZR, imNegZ, zv4ValR, qneg_spec, h3]

def m9_omega : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma m9_omega_sq : m9_omega ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [pow_two, m9_omega, Complex.mul_re]
    nlinarith
  · simp only [pow_two, m9_omega, Complex.mul_im]
    ring

lemma m9_omega_cube : m9_omega ^ 3 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show m9_omega ^ 3 = m9_omega ^ 2 * m9_omega by ring, m9_omega_sq]
  apply Complex.ext
  · simp only [m9_omega, Complex.mul_re, Complex.one_re]
    nlinarith
  · simp only [m9_omega, Complex.mul_im, Complex.one_im]
    ring

lemma m9_omega_norm : ‖m9_omega‖ = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hns : ‖m9_omega‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [m9_omega]
    nlinarith
  nlinarith [norm_nonneg m9_omega]

lemma m9_omega2_norm : ‖m9_omega ^ 2‖ = 1 := by
  rw [norm_pow, m9_omega_norm, one_pow]

private lemma m9_sqrt3_half_bounds :
    (34641 / 40000 : ℝ) < Real.sqrt 3 / 2 ∧
    Real.sqrt 3 / 2 < (34641 / 40000 + 1 / 1000000 : ℝ) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

lemma m9_omega_approx :
    ‖m9_omega - zqValC m9_omega_Q‖ ≤ zqValR m9_eps_omega_Z := by
  obtain ⟨hlo, hhi⟩ := m9_sqrt3_half_bounds
  have hre : (m9_omega - zqValC m9_omega_Q).re = 0 := by
    simp [m9_omega, m9_omega_Q, zqValC, zqValR]; norm_num
  have him : |(m9_omega - zqValC m9_omega_Q).im| ≤ zqValR m9_eps_omega_Z := by
    simp only [Complex.sub_im, m9_omega, zqValC_im, m9_omega_Q, m9_eps_omega_Z, zqValR]
    norm_num at *
    rw [abs_le]
    constructor <;> linarith
  have hsq : ‖m9_omega - zqValC m9_omega_Q‖ ^ 2 ≤ zqValR m9_eps_omega_Z ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
    nlinarith [sq_abs (m9_omega - zqValC m9_omega_Q).im,
      abs_nonneg (m9_omega - zqValC m9_omega_Q).im]
  have heps_nn : 0 ≤ zqValR m9_eps_omega_Z := by simp [m9_eps_omega_Z, zqValR]
  nlinarith [norm_nonneg (m9_omega - zqValC m9_omega_Q)]

lemma m9_omega2_approx :
    ‖m9_omega ^ 2 - zqValC m9_omega2_Q‖ ≤ zqValR m9_eps_omega_Z := by
  obtain ⟨hlo, hhi⟩ := m9_sqrt3_half_bounds
  have hre : (m9_omega ^ 2 - zqValC m9_omega2_Q).re = 0 := by
    simp [m9_omega_sq, m9_omega2_Q, zqValC, zqValR]; norm_num
  have him : |(m9_omega ^ 2 - zqValC m9_omega2_Q).im| ≤ zqValR m9_eps_omega_Z := by
    simp only [Complex.sub_im, m9_omega_sq, zqValC_im, m9_omega2_Q, m9_eps_omega_Z, zqValR]
    norm_num at *
    rw [abs_le]
    constructor <;> linarith
  have hsq : ‖m9_omega ^ 2 - zqValC m9_omega2_Q‖ ^ 2 ≤ zqValR m9_eps_omega_Z ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
    nlinarith [sq_abs (m9_omega ^ 2 - zqValC m9_omega2_Q).im,
      abs_nonneg (m9_omega ^ 2 - zqValC m9_omega2_Q).im]
  have heps_nn : 0 ≤ zqValR m9_eps_omega_Z := by simp [m9_eps_omega_Z, zqValR]
  nlinarith [norm_nonneg (m9_omega ^ 2 - zqValC m9_omega2_Q)]

def m9_poly (u : ℂ) : ℂ :=
  zqValC m9_c1_Z * u + zqValC m9_c2_Z * u ^ 2 + zqValC m9_c3_Z * u ^ 3 + zqValC m9_c4_Z * u ^ 4

def m9_gammaD (W : Fin 6 → ℂ) (u : ℂ) : Fin 6 → ℂ := fun k =>
  if k = 0 ∨ k = 2 then Complex.exp (m9_poly u) * W k
  else if k = 1 ∨ k = 5 then Complex.exp (m9_poly (m9_omega * u)) * W k
  else Complex.exp (m9_poly (m9_omega ^ 2 * u)) * W k

lemma m9_gammaD_zero (W : Fin 6 → ℂ) : m9_gammaD W 0 = W := by
  ext k
  simp [m9_gammaD, m9_poly]

lemma m9_gammaD_smul (a : ℂ) (W : Fin 6 → ℂ) (u : ℂ) :
    m9_gammaD (a • W) u = a • m9_gammaD W u := by
  ext k
  simp only [m9_gammaD, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma m9_contDiff_gammaD :
    ContDiffOn ℂ 1 (Function.uncurry m9_gammaD) (Set.univ ×ˢ Set.univ) := by
  have hpoly : ContDiff ℂ 1 m9_poly := by
    unfold m9_poly
    fun_prop
  rw [contDiffOn_pi]
  intro k
  have hcomp : ContDiff ℂ 1 (fun p : (Fin 6 → ℂ) × ℂ => m9_gammaD p.1 p.2 k) := by
    dsimp [m9_gammaD]
    split_ifs
    · exact ((Complex.contDiff_exp.of_le le_top).comp (hpoly.comp contDiff_snd)).mul
        ((contDiff_apply ℂ (fun _ => ℂ) k).comp contDiff_fst)
    · exact ((Complex.contDiff_exp.of_le le_top).comp
        (hpoly.comp (contDiff_const.mul contDiff_snd))).mul
        ((contDiff_apply ℂ (fun _ => ℂ) k).comp contDiff_fst)
    · exact ((Complex.contDiff_exp.of_le le_top).comp
        (hpoly.comp (contDiff_const.mul contDiff_snd))).mul
        ((contDiff_apply ℂ (fun _ => ℂ) k).comp contDiff_fst)
  exact hcomp.contDiffOn

def m9_cyc3 : Equiv.Perm (Fin 4) where
  toFun := mk4 1 2 0 3
  invFun := mk4 2 0 1 3
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

private lemma m9_permPairIdx4_cyc3 :
    permPairIdx4 m9_cyc3 0 = 1 ∧
    permPairIdx4 m9_cyc3 1 = 3 ∧
    permPairIdx4 m9_cyc3 2 = 5 ∧
    permPairIdx4 m9_cyc3 3 = 0 ∧
    permPairIdx4 m9_cyc3 4 = 2 ∧
    permPairIdx4 m9_cyc3 5 = 4 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

lemma m9_permInv4_cyc3_inv (W : Fin 6 → ℂ) :
    permInv4 m9_cyc3⁻¹ (permInv4 m9_cyc3 W) = W := by
  have hi0 : permPairIdx4 m9_cyc3⁻¹ 0 = 3 := by decide
  have hi1 : permPairIdx4 m9_cyc3⁻¹ 1 = 0 := by decide
  have hi2 : permPairIdx4 m9_cyc3⁻¹ 2 = 4 := by decide
  have hi3 : permPairIdx4 m9_cyc3⁻¹ 3 = 1 := by decide
  have hi4 : permPairIdx4 m9_cyc3⁻¹ 4 = 5 := by decide
  have hi5 : permPairIdx4 m9_cyc3⁻¹ 5 = 2 := by decide
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := m9_permPairIdx4_cyc3
  ext k
  rcases m7_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [permInv4, hi0, hi1, hi2, hi3, hi4, hi5, hp0, hp1, hp2, hp3, hp4, hp5]

lemma m9_gammaD_mul_omega (t : ℝ) (u : ℂ) :
    m9_gammaD (s1Phase4 t) (m9_omega * u) = permInv4 m9_cyc3 (m9_gammaD (s1Phase4 t) u) := by
  have h01 : m9_omega * (m9_omega * u) = m9_omega ^ 2 * u := by ring
  have h02 : m9_omega ^ 2 * (m9_omega * u) = u := by
    rw [show m9_omega ^ 2 * (m9_omega * u) = m9_omega ^ 3 * u by ring, m9_omega_cube, one_mul]
  have hs1_eq : ∀ k₁ k₂ : Fin 6, s1Phase4 t k₁ = s1Phase4 t k₂ := fun _ _ => rfl
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := m9_permPairIdx4_cyc3
  ext k
  rcases m7_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [m9_gammaD, permInv4, hp0, hs1_eq 0 1]
  · simp [m9_gammaD, permInv4, hp1, h01, hs1_eq 1 3]
  · simp [m9_gammaD, permInv4, hp2, hs1_eq 2 5]
  · simp [m9_gammaD, permInv4, hp3, h02, hs1_eq 3 0]
  · simp [m9_gammaD, permInv4, hp4, h02, hs1_eq 4 2]
  · simp [m9_gammaD, permInv4, hp5, h01, hs1_eq 5 4]

lemma m9_c3_sector_reduction (u : ℂ) :
    (0 ≤ u.re ∧ u.im ^ 2 ≤ 3 * u.re ^ 2) ∨
    (0 ≤ (m9_omega * u).re ∧ (m9_omega * u).im ^ 2 ≤ 3 * (m9_omega * u).re ^ 2) ∨
    (0 ≤ (m9_omega ^ 2 * u).re ∧ (m9_omega ^ 2 * u).im ^ 2 ≤ 3 * (m9_omega ^ 2 * u).re ^ 2) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases h0 : 0 ≤ u.re ∧ u.im ^ 2 ≤ 3 * u.re ^ 2
  · exact Or.inl h0
  · have hv1_re : (m9_omega * u).re = -(1 / 2 : ℝ) * u.re - (Real.sqrt 3 / 2) * u.im := by
      simp [m9_omega, Complex.mul_re]
    have hv1_im : (m9_omega * u).im = -(1 / 2 : ℝ) * u.im + (Real.sqrt 3 / 2) * u.re := by
      simp [m9_omega, Complex.mul_im]
    have hv2_re : (m9_omega ^ 2 * u).re = -(1 / 2 : ℝ) * u.re + (Real.sqrt 3 / 2) * u.im := by
      simp [m9_omega_sq, Complex.mul_re]
    have hv2_im : (m9_omega ^ 2 * u).im = -(1 / 2 : ℝ) * u.im - (Real.sqrt 3 / 2) * u.re := by
      simp [m9_omega_sq, Complex.mul_im]; ring
    have hid1 : 3 * (m9_omega * u).re ^ 2 - (m9_omega * u).im ^ 2 =
        2 * u.im * (u.im + Real.sqrt 3 * u.re) := by
      rw [hv1_re, hv1_im]; ring_nf; rw [hsq]; ring
    have hid2 : 3 * (m9_omega ^ 2 * u).re ^ 2 - (m9_omega ^ 2 * u).im ^ 2 =
        2 * u.im * (u.im - Real.sqrt 3 * u.re) := by
      rw [hv2_re, hv2_im]; ring_nf; rw [hsq]; ring
    by_cases him : u.im ≤ 0
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · by_cases hre : 0 ≤ u.re
        · have hnot : ¬(u.im ^ 2 ≤ 3 * u.re ^ 2) := fun hs => h0 ⟨hre, hs⟩
          have hgt : 3 * u.re ^ 2 < u.im ^ 2 := lt_of_not_ge hnot
          have hlt : Real.sqrt 3 * u.re < -u.im := by nlinarith
          rw [hv1_re]; nlinarith
        · have hre_lt : u.re < 0 := lt_of_not_ge hre
          rw [hv1_re]; nlinarith
      · rw [← sub_nonneg, hid1]
        by_cases hre : 0 ≤ u.re
        · have hgt : 3 * u.re ^ 2 < u.im ^ 2 := lt_of_not_ge fun hs => h0 ⟨hre, hs⟩
          have hlt : u.im + Real.sqrt 3 * u.re < 0 := by nlinarith
          nlinarith
        · have hre_lt : u.re < 0 := lt_of_not_ge hre
          have hmul : Real.sqrt 3 * u.re < 0 := mul_neg_of_pos_of_neg hrt3_pos hre_lt
          nlinarith
    · have him_pos : 0 < u.im := lt_of_not_ge him
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · by_cases hre : 0 ≤ u.re
        · have hgt : 3 * u.re ^ 2 < u.im ^ 2 := lt_of_not_ge fun hs => h0 ⟨hre, hs⟩
          have hlt : Real.sqrt 3 * u.re < u.im := by nlinarith
          rw [hv2_re]; nlinarith
        · have hre_lt : u.re < 0 := lt_of_not_ge hre
          rw [hv2_re]; nlinarith
      · rw [← sub_nonneg, hid2]
        by_cases hre : 0 ≤ u.re
        · have hgt : 3 * u.re ^ 2 < u.im ^ 2 := lt_of_not_ge fun hs => h0 ⟨hre, hs⟩
          have hlt : 0 < u.im - Real.sqrt 3 * u.re := by nlinarith
          nlinarith
        · have hre_lt : u.re < 0 := lt_of_not_ge hre
          have hmul : Real.sqrt 3 * u.re < 0 := mul_neg_of_pos_of_neg hrt3_pos hre_lt
          nlinarith

private lemma m9_phase_approx_of_bounds {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_ub : θ ≤ 0.456)
    (q : ZQ2)
    (hre : |(1 - θ ^ 2 / 2 + θ ^ 4 / 24) - zqValR q.1| ≤ (1 / 40000 : ℝ))
    (him : |(θ - θ ^ 3 / 6 + θ ^ 5 / 120) - zqValR q.2| ≤ (1 / 40000 : ℝ)) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - zqValC q‖ ≤ (1 / 10000 : ℝ) := by
  let x : ℂ := (θ : ℂ) * Complex.I
  have hx_norm : ‖x‖ = θ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hθ_nn]
  have hx1 : ‖x‖ ≤ 1 := by rw [hx_norm]; linarith
  have hrem := Complex.exp_bound hx1 (n := 6) (by norm_num)
  have hx6_le : ‖x‖ ^ 6 ≤ (0.456 : ℝ) ^ 6 := by
    rw [hx_norm]
    exact pow_le_pow_left₀ hθ_nn hθ_ub 6
  have hfact : (((6 : ℕ).succ : ℝ) * (((6 : ℕ).factorial : ℝ) * ((6 : ℕ) : ℝ))⁻¹) = 7 / 4320 := by
    norm_num [Nat.factorial]
  rw [hfact] at hrem
  have hrem_lt : ‖Complex.exp x - ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℂ)‖ ≤
      (2 / 100000 : ℝ) := by
    have hpow : (0.456 : ℝ) ^ 6 * (7 / 4320) ≤ 2 / 100000 := by norm_num
    exact hrem.trans ((mul_le_mul_of_nonneg_right hx6_le (by norm_num)).trans hpow)
  let poly : ℂ := ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℂ)
  have hpoly_eq : poly =
      (((1 - θ ^ 2 / 2 + θ ^ 4 / 24 : ℝ) : ℂ) +
       ((θ - θ ^ 3 / 6 + θ ^ 5 / 120 : ℝ) : ℂ) * Complex.I) := by
    dsimp [poly, x]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul, div_one]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = Complex.I ^ 2 * Complex.I ^ 2 := by ring
        _ = 1 := by rw [hI2]; ring
    have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4]; ring
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hI2, hI3, hI4, hI5]
    push_cast
    ring
  have hpoly_q : ‖poly - zqValC q‖ ≤ (5 / 100000 : ℝ) := by
    have h1 := zqL1_norm_le (z := poly - zqValC q)
    have hpre : (poly - zqValC q).re = (1 - θ ^ 2 / 2 + θ ^ 4 / 24) - zqValR q.1 := by
      rw [hpoly_eq]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, zqValC_re]
      ring
    have hpim : (poly - zqValC q).im = (θ - θ ^ 3 / 6 + θ ^ 5 / 120) - zqValR q.2 := by
      rw [hpoly_eq]
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, zqValC_im]
      ring
    rw [hpre, hpim] at h1
    linarith
  have hsplit : Complex.exp x - zqValC q = (Complex.exp x - poly) + (poly - zqValC q) := by ring
  rw [show ((θ : ℂ) * Complex.I) = x from rfl, hsplit]
  calc ‖(Complex.exp x - poly) + (poly - zqValC q)‖
      ≤ ‖Complex.exp x - poly‖ + ‖poly - zqValC q‖ := norm_add_le _ _
    _ ≤ 2 / 100000 + 5 / 100000 := add_le_add hrem_lt hpoly_q
    _ ≤ 1 / 10000 := by norm_num

lemma m9_ph0_approx :
    ‖Complex.exp (((0 : ℝ) : ℂ) * Complex.I) - zqValC m9_ph0_Z‖ ≤ zqValR m9_eps_ph0_Z := by
  simp [m9_ph0_Z, m9_eps_ph0_Z, zqValC, zqValR]

lemma m9_ph1_approx :
    ‖Complex.exp (((29 * Real.pi / 600 : ℝ) : ℂ) * Complex.I) - zqValC m9_ph1_Z‖ ≤
      zqValR m9_eps_ph1_Z := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  let θ := 29 * Real.pi / 600
  have hlo : (0.1518436 : ℝ) < θ := by dsimp [θ]; linarith
  have hhi : θ < (0.1518437 : ℝ) := by dsimp [θ]; linarith
  have h2_lo : (0.1518436 : ℝ) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by norm_num) hlo.le 2
  have h2_hi : θ ^ 2 ≤ (0.1518437 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hhi.le 2
  have h3_lo : (0.1518436 : ℝ) ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ (by norm_num) hlo.le 3
  have h3_hi : θ ^ 3 ≤ (0.1518437 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi.le 3
  have h4_lo : (0.1518436 : ℝ) ^ 4 ≤ θ ^ 4 := pow_le_pow_left₀ (by norm_num) hlo.le 4
  have h4_hi : θ ^ 4 ≤ (0.1518437 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hhi.le 4
  have h5_lo : (0.1518436 : ℝ) ^ 5 ≤ θ ^ 5 := pow_le_pow_left₀ (by norm_num) hlo.le 5
  have h5_hi : θ ^ 5 ≤ (0.1518437 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hhi.le 5
  have hre : |(1 - θ ^ 2 / 2 + θ ^ 4 / 24) - zqValR m9_ph1_Z.1| ≤ (1 / 40000 : ℝ) := by
    simp only [m9_ph1_Z, zqValR]
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have him : |(θ - θ ^ 3 / 6 + θ ^ 5 / 120) - zqValR m9_ph1_Z.2| ≤ (1 / 40000 : ℝ) := by
    simp only [m9_ph1_Z, zqValR]
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  simpa [θ, m9_eps_ph1_Z, zqValR, Complex.ofReal_div, Complex.ofReal_mul] using
    m9_phase_approx_of_bounds (by linarith) (by linarith) m9_ph1_Z hre him

lemma m9_ph2_approx :
    ‖Complex.exp (((58 * Real.pi / 600 : ℝ) : ℂ) * Complex.I) - zqValC m9_ph2_Z‖ ≤
      zqValR m9_eps_ph2_Z := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  let θ := 58 * Real.pi / 600
  have hlo : (0.3036872 : ℝ) < θ := by dsimp [θ]; linarith
  have hhi : θ < (0.3036874 : ℝ) := by dsimp [θ]; linarith
  have h2_lo : (0.3036872 : ℝ) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by norm_num) hlo.le 2
  have h2_hi : θ ^ 2 ≤ (0.3036874 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hhi.le 2
  have h3_lo : (0.3036872 : ℝ) ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ (by norm_num) hlo.le 3
  have h3_hi : θ ^ 3 ≤ (0.3036874 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi.le 3
  have h4_lo : (0.3036872 : ℝ) ^ 4 ≤ θ ^ 4 := pow_le_pow_left₀ (by norm_num) hlo.le 4
  have h4_hi : θ ^ 4 ≤ (0.3036874 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hhi.le 4
  have h5_lo : (0.3036872 : ℝ) ^ 5 ≤ θ ^ 5 := pow_le_pow_left₀ (by norm_num) hlo.le 5
  have h5_hi : θ ^ 5 ≤ (0.3036874 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hhi.le 5
  have hre : |(1 - θ ^ 2 / 2 + θ ^ 4 / 24) - zqValR m9_ph2_Z.1| ≤ (1 / 40000 : ℝ) := by
    simp only [m9_ph2_Z, zqValR]
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have him : |(θ - θ ^ 3 / 6 + θ ^ 5 / 120) - zqValR m9_ph2_Z.2| ≤ (1 / 40000 : ℝ) := by
    simp only [m9_ph2_Z, zqValR]
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  simpa [θ, m9_eps_ph2_Z, zqValR, Complex.ofReal_div, Complex.ofReal_mul] using
    m9_phase_approx_of_bounds (by linarith) (by linarith) m9_ph2_Z hre him

lemma m9_ph3_approx :
    ‖Complex.exp (((87 * Real.pi / 600 : ℝ) : ℂ) * Complex.I) - zqValC m9_ph3_Z‖ ≤
      zqValR m9_eps_ph3_Z := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  let θ := 87 * Real.pi / 600
  have hlo : (0.4555308 : ℝ) < θ := by dsimp [θ]; linarith
  have hhi : θ < (0.4555310 : ℝ) := by dsimp [θ]; linarith
  have h2_lo : (0.4555308 : ℝ) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ (by norm_num) hlo.le 2
  have h2_hi : θ ^ 2 ≤ (0.4555310 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hhi.le 2
  have h3_lo : (0.4555308 : ℝ) ^ 3 ≤ θ ^ 3 := pow_le_pow_left₀ (by norm_num) hlo.le 3
  have h3_hi : θ ^ 3 ≤ (0.4555310 : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hhi.le 3
  have h4_lo : (0.4555308 : ℝ) ^ 4 ≤ θ ^ 4 := pow_le_pow_left₀ (by norm_num) hlo.le 4
  have h4_hi : θ ^ 4 ≤ (0.4555310 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hhi.le 4
  have h5_lo : (0.4555308 : ℝ) ^ 5 ≤ θ ^ 5 := pow_le_pow_left₀ (by norm_num) hlo.le 5
  have h5_hi : θ ^ 5 ≤ (0.4555310 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hhi.le 5
  have hre : |(1 - θ ^ 2 / 2 + θ ^ 4 / 24) - zqValR m9_ph3_Z.1| ≤ (1 / 40000 : ℝ) := by
    simp only [m9_ph3_Z, zqValR]
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have him : |(θ - θ ^ 3 / 6 + θ ^ 5 / 120) - zqValR m9_ph3_Z.2| ≤ (1 / 40000 : ℝ) := by
    simp only [m9_ph3_Z, zqValR]
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  simpa [θ, m9_eps_ph3_Z, zqValR, Complex.ofReal_div, Complex.ofReal_mul] using
    m9_phase_approx_of_bounds (by linarith) (by linarith) m9_ph3_Z hre him

private lemma m9_t_seg_cone_interp {tLo tHi t : ℝ} (hLt : tLo < tHi)
    (hSpan : tHi - tLo < Real.pi) (ht1 : tLo ≤ t) (ht2 : t ≤ tHi) :
    let α := Real.sin ((tHi - t) / 2) / Real.sin ((tHi - tLo) / 2)
    let β := Real.sin ((t - tLo) / 2) / Real.sin ((tHi - tLo) / 2)
    0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
    Complex.exp ((t / 2 : ℝ) * Complex.I) =
      ((α : ℝ) : ℂ) * Complex.exp ((tLo / 2 : ℝ) * Complex.I) +
      ((β : ℝ) : ℂ) * Complex.exp ((tHi / 2 : ℝ) * Complex.I) := by
  intro α β
  have hsin_den : 0 < Real.sin ((tHi - tLo) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_a : 0 ≤ Real.sin ((tHi - t) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_b : 0 ≤ Real.sin ((t - tLo) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hα : 0 ≤ α := div_nonneg hsin_a hsin_den.le
  have hβ : 0 ≤ β := div_nonneg hsin_b hsin_den.le
  have hsum : 0 < α + β := by
    by_cases heq : t = tLo
    · subst heq
      have hα1 : α = 1 := by dsimp [α]; rw [div_self hsin_den.ne']
      linarith
    · have ht_gt : tLo < t := lt_of_le_of_ne ht1 (Ne.symm heq)
      have hsin_b_pos : 0 < Real.sin ((t - tLo) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hβ_pos : 0 < β := div_pos hsin_b_pos hsin_den
      linarith
  refine ⟨hα, hβ, hsum, ?_⟩
  apply Complex.ext
  · simp only [Complex.exp_ofReal_mul_I_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_im]
    dsimp [α, β]
    field_simp [hsin_den.ne']
    have h_a : Real.sin ((tHi - t) / 2) * Real.cos (tLo / 2) =
        Real.sin (tHi / 2) * Real.cos (t / 2) * Real.cos (tLo / 2) -
        Real.cos (tHi / 2) * Real.sin (t / 2) * Real.cos (tLo / 2) := by
      rw [show (tHi - t) / 2 = tHi / 2 - t / 2 by ring, Real.sin_sub]; ring
    have h_b : Real.sin ((t - tLo) / 2) * Real.cos (tHi / 2) =
        Real.sin (t / 2) * Real.cos (tLo / 2) * Real.cos (tHi / 2) -
        Real.cos (t / 2) * Real.sin (tLo / 2) * Real.cos (tHi / 2) := by
      rw [show (t - tLo) / 2 = t / 2 - tLo / 2 by ring, Real.sin_sub]; ring
    have h_d : Real.sin ((tHi - tLo) / 2) =
        Real.sin (tHi / 2) * Real.cos (tLo / 2) - Real.cos (tHi / 2) * Real.sin (tLo / 2) := by
      rw [show (tHi - tLo) / 2 = tHi / 2 - tLo / 2 by ring, Real.sin_sub]
    rw [h_a, h_b, h_d]; ring
  · simp only [Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_re]
    dsimp [α, β]
    field_simp [hsin_den.ne']
    have h_a : Real.sin ((tHi - t) / 2) * Real.sin (tLo / 2) =
        Real.sin (tHi / 2) * Real.cos (t / 2) * Real.sin (tLo / 2) -
        Real.cos (tHi / 2) * Real.sin (t / 2) * Real.sin (tLo / 2) := by
      rw [show (tHi - t) / 2 = tHi / 2 - t / 2 by ring, Real.sin_sub]; ring
    have h_b : Real.sin ((t - tLo) / 2) * Real.sin (tHi / 2) =
        Real.sin (t / 2) * Real.cos (tLo / 2) * Real.sin (tHi / 2) -
        Real.cos (t / 2) * Real.sin (tLo / 2) * Real.sin (tHi / 2) := by
      rw [show (t - tLo) / 2 = t / 2 - tLo / 2 by ring, Real.sin_sub]; ring
    have h_d : Real.sin ((tHi - tLo) / 2) =
        Real.sin (tHi / 2) * Real.cos (tLo / 2) - Real.cos (tHi / 2) * Real.sin (tLo / 2) := by
      rw [show (tHi - tLo) / 2 = tHi / 2 - tLo / 2 by ring, Real.sin_sub]
    rw [h_a, h_b, h_d]; ring

def m9_zOf3 (sgn : ℝ) (a b c : ℂ) : Fin 4 → Fin 4 → ℂ
  | 0 => ![0, a, b, (sgn : ℂ) * c]
  | 1 => ![0, a, -b, -(sgn : ℂ) * c]
  | 2 => ![0, -a, b, -(sgn : ℂ) * c]
  | 3 => ![0, -a, -b, (sgn : ℂ) * c]

lemma m9_invariantMap4_zOf3 {sgn : ℝ} (hsgn : sgn ^ 2 = 1) {a b c wa wb wc : ℂ}
    (ha : a ^ 2 = (wa - wb - wc) / 8)
    (hb : b ^ 2 = (wc - wa - wb) / 8)
    (hc : c ^ 2 = (wb - wa - wc) / 8) :
    invariantMap4 (m9_zOf3 sgn a b c) =
      fun k => if k = 0 ∨ k = 2 then wa else if k = 1 ∨ k = 5 then wb else wc := by
  have hsgnC : ((sgn : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
  ext k
  rcases m7_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · suffices h : complexMinkowskiSq (m9_zOf3 sgn a b c 0 - m9_zOf3 sgn a b c 1) = wa by
      simpa [invariantMap4] using h
    rw [complexMinkowskiSq_explicit]
    simp only [m9_zOf3, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    calc _ = -4 * b ^ 2 - 4 * ((sgn : ℂ) ^ 2 * c ^ 2) := by ring
      _ = wa := by rw [hsgnC, one_mul, hb, hc]; ring
  · suffices h : complexMinkowskiSq (m9_zOf3 sgn a b c 1 - m9_zOf3 sgn a b c 2) = wb by
      simpa [invariantMap4] using h
    rw [complexMinkowskiSq_explicit]
    simp only [m9_zOf3, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    calc _ = -4 * a ^ 2 - 4 * b ^ 2 := by ring
      _ = wb := by rw [ha, hb]; ring
  · suffices h : complexMinkowskiSq (m9_zOf3 sgn a b c 2 - m9_zOf3 sgn a b c 3) = wa by
      simpa [invariantMap4] using h
    rw [complexMinkowskiSq_explicit]
    simp only [m9_zOf3, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    calc _ = -4 * b ^ 2 - 4 * ((sgn : ℂ) ^ 2 * c ^ 2) := by ring
      _ = wa := by rw [hsgnC, one_mul, hb, hc]; ring
  · suffices h : complexMinkowskiSq (m9_zOf3 sgn a b c 0 - m9_zOf3 sgn a b c 2) = wc by
      simpa [invariantMap4] using h
    rw [complexMinkowskiSq_explicit]
    simp only [m9_zOf3, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    calc _ = -4 * a ^ 2 - 4 * ((sgn : ℂ) ^ 2 * c ^ 2) := by ring
      _ = wc := by rw [hsgnC, one_mul, ha, hc]; ring
  · suffices h : complexMinkowskiSq (m9_zOf3 sgn a b c 1 - m9_zOf3 sgn a b c 3) = wc by
      simpa [invariantMap4] using h
    rw [complexMinkowskiSq_explicit]
    simp only [m9_zOf3, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    calc _ = -4 * a ^ 2 - 4 * ((sgn : ℂ) ^ 2 * c ^ 2) := by ring
      _ = wc := by rw [hsgnC, one_mul, ha, hc]; ring
  · suffices h : complexMinkowskiSq (m9_zOf3 sgn a b c 0 - m9_zOf3 sgn a b c 3) = wb by
      simpa [invariantMap4] using h
    rw [complexMinkowskiSq_explicit]
    simp only [m9_zOf3, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    calc _ = -4 * a ^ 2 - 4 * b ^ 2 := by ring
      _ = wb := by rw [ha, hb]; ring

def m9_perm24Equiv (idx : Fin 24) : Equiv.Perm (Fin 4) where
  toFun := perm24Fn idx
  invFun i :=
    if perm24Fn idx 0 == i then 0
    else if perm24Fn idx 1 == i then 1
    else if perm24Fn idx 2 == i then 2
    else 3
  left_inv i := by fin_cases idx <;> fin_cases i <;> decide
  right_inv i := by fin_cases idx <;> fin_cases i <;> decide

structure M9PosData (c : M9CertZ) where
  (hx0 : qpos c.x0 = true) (hx1 : qpos c.x1 = true)
  (hy0 : qpos c.y0 = true) (hy1 : qpos c.y1 = true)
  (huc : zq2Pos c.uc) (hr_q : qpos c.r_q = true) (hm_u : qpos c.m_u = true)
  (hu1 : zq2Pos c.u1) (hu2 : zq2Pos c.u2)
  (hdu1 : qpos c.du1 = true) (hdu2 : qpos c.du2 = true)
  (hc00 : zq2Pos c.c00) (hc01 : zq2Pos c.c01) (hc10 : zq2Pos c.c10) (hc11 : zq2Pos c.c11)
  (hpa : zq2Pos c.pa) (hpb : zq2Pos c.pb) (hpc : zq2Pos c.pc)
  (hdpa : zq2Pos c.dpa) (hdpb : zq2Pos c.dpb) (hdpc : zq2Pos c.dpc)
  (hdpa_q : qpos c.dpa_q = true) (hdpb_q : qpos c.dpb_q = true) (hdpc_q : qpos c.dpc_q = true)
  (hddpa_q : qpos c.ddpa_q = true) (hddpb_q : qpos c.ddpb_q = true) (hddpc_q : qpos c.ddpc_q = true)
  (hm_pa : qpos c.m_pa = true) (hm_pb : qpos c.m_pb = true) (hm_pc : qpos c.m_pc = true)
  (hm_dpa : qpos c.m_dpa = true) (hm_dpb : qpos c.m_dpb = true) (hm_dpc : qpos c.m_dpc = true)
  (hm_dpb_raw : qpos c.m_dpb_raw = true) (hm_dpc_raw : qpos c.m_dpc_raw = true)
  (he1a : zq2Pos c.e1a) (he1b : zq2Pos c.e1b) (he1c : zq2Pos c.e1c)
  (hde1a : qpos c.de1a = true) (hde1b : qpos c.de1b = true) (hde1c : qpos c.de1c = true)
  (hm_e1a : qpos c.m_e1a = true) (hm_e1b : qpos c.m_e1b = true) (hm_e1c : qpos c.m_e1c = true)
  (he2a : zq2Pos c.e2a) (he2b : zq2Pos c.e2b) (he2c : zq2Pos c.e2c)
  (hde2a : qpos c.de2a = true) (hde2b : qpos c.de2b = true) (hde2c : qpos c.de2c = true)
  (hm_e2a : qpos c.m_e2a = true) (hm_e2b : qpos c.m_e2b = true) (hm_e2c : qpos c.m_e2c = true)
  (he4a : zq2Pos c.e4a) (he4b : zq2Pos c.e4b) (he4c : zq2Pos c.e4c)
  (hde4a : qpos c.de4a = true) (hde4b : qpos c.de4b = true) (hde4c : qpos c.de4c = true)
  (hm_e4a : qpos c.m_e4a = true) (hm_e4b : qpos c.m_e4b = true) (hm_e4c : qpos c.m_e4c = true)
  (hwa : zq2Pos c.wa) (hwb : zq2Pos c.wb) (hwc : zq2Pos c.wc)
  (hdwa : qpos c.dwa = true) (hdwb : qpos c.dwb = true) (hdwc : qpos c.dwc = true)
  (hm_wa : qpos c.m_wa = true) (hm_wb : qpos c.m_wb = true) (hm_wc : qpos c.m_wc = true)
  (hewa : qpos c.ewa = true) (hewb : qpos c.ewb = true) (hewc : qpos c.ewc = true)
  (hew_sum : qpos c.ew_sum = true)
  (hm_dsa : qpos c.m_dsa = true) (hm_dsb : qpos c.m_dsb = true) (hm_dsc : qpos c.m_dsc = true)
  (hsa : zq2Pos c.sa) (hsb : zq2Pos c.sb) (hsc : zq2Pos c.sc)
  (hda : zq2Pos c.da) (hdb : zq2Pos c.db) (hdc : zq2Pos c.dc)
  (hsa_re : qpos c.sa_re = true) (hsb_re : qpos c.sb_re = true) (hsc_re : qpos c.sc_re = true)
  (hsa_mag : qpos c.sa_mag = true) (hsb_mag : qpos c.sb_mag = true) (hsc_mag : qpos c.sc_mag = true)
  (hres_a : qpos c.res_a = true) (hres_b : qpos c.res_b = true) (hres_c : qpos c.res_c = true)
  (hdda : qpos c.dda = true) (hddb : qpos c.ddb = true) (hddc : qpos c.ddc = true)
  (hea : qpos c.ea = true) (heb : qpos c.eb = true) (hec : qpos c.ec = true)
  (hey00 : qpos c.ey00 = true) (hey01 : qpos c.ey01 = true)
  (hey02 : qpos c.ey02 = true) (hey03 : qpos c.ey03 = true)
  (heyB0 : qpos c.eyB0 = true) (heyB1 : qpos c.eyB1 = true)
  (heyB2 : qpos c.eyB2 = true) (heyB3 : qpos c.eyB3 = true)
  (hr_q_pos : 0 < zqValR c.r_q) (hm_u_pos : 0 < zqValR c.m_u)
  (hsa_re_pos : 0 < zqValR c.sa_re) (hsb_re_pos : 0 < zqValR c.sb_re) (hsc_re_pos : 0 <
    zqValR c.sc_re)
  (hsa_mag_pos : 0 < zqValR c.sa_mag) (hsb_mag_pos : 0 < zqValR c.sb_mag) (hsc_mag_pos : 0 <
    zqValR c.sc_mag)
  (hsgn : (c.sgn : ℝ) ^ 2 = 1)
  (hdu1_nn : 0 ≤ zqValR c.du1) (hdu2_nn : 0 ≤ zqValR c.du2)
  (hdpa_q_nn : 0 ≤ zqValR c.dpa_q) (hdpb_q_nn : 0 ≤ zqValR c.dpb_q) (hdpc_q_nn : 0 ≤ zqValR c.dpc_q)
  (hddpa_q_nn : 0 ≤ zqValR c.ddpa_q) (hddpb_q_nn : 0 ≤ zqValR c.ddpb_q) (hddpc_q_nn : 0 ≤
    zqValR c.ddpc_q)
  (hm_pa_nn : 0 ≤ zqValR c.m_pa) (hm_pb_nn : 0 ≤ zqValR c.m_pb) (hm_pc_nn : 0 ≤ zqValR c.m_pc)
  (hm_dpa_nn : 0 ≤ zqValR c.m_dpa) (hm_dpb_nn : 0 ≤ zqValR c.m_dpb) (hm_dpc_nn : 0 ≤ zqValR c.m_dpc)
  (hm_dpb_raw_nn : 0 ≤ zqValR c.m_dpb_raw) (hm_dpc_raw_nn : 0 ≤ zqValR c.m_dpc_raw)
  (hde1a_nn : 0 ≤ zqValR c.de1a) (hde1b_nn : 0 ≤ zqValR c.de1b) (hde1c_nn : 0 ≤ zqValR c.de1c)
  (hm_e1a_nn : 0 ≤ zqValR c.m_e1a) (hm_e1b_nn : 0 ≤ zqValR c.m_e1b) (hm_e1c_nn : 0 ≤ zqValR c.m_e1c)
  (hde2a_nn : 0 ≤ zqValR c.de2a) (hde2b_nn : 0 ≤ zqValR c.de2b) (hde2c_nn : 0 ≤ zqValR c.de2c)
  (hm_e2a_nn : 0 ≤ zqValR c.m_e2a) (hm_e2b_nn : 0 ≤ zqValR c.m_e2b) (hm_e2c_nn : 0 ≤ zqValR c.m_e2c)
  (hde4a_nn : 0 ≤ zqValR c.de4a) (hde4b_nn : 0 ≤ zqValR c.de4b) (hde4c_nn : 0 ≤ zqValR c.de4c)
  (hm_e4a_nn : 0 ≤ zqValR c.m_e4a) (hm_e4b_nn : 0 ≤ zqValR c.m_e4b) (hm_e4c_nn : 0 ≤ zqValR c.m_e4c)
  (hdwa_nn : 0 ≤ zqValR c.dwa) (hdwb_nn : 0 ≤ zqValR c.dwb) (hdwc_nn : 0 ≤ zqValR c.dwc)
  (hm_wa_nn : 0 ≤ zqValR c.m_wa) (hm_wb_nn : 0 ≤ zqValR c.m_wb) (hm_wc_nn : 0 ≤ zqValR c.m_wc)
  (hewa_nn : 0 ≤ zqValR c.ewa) (hewb_nn : 0 ≤ zqValR c.ewb) (hewc_nn : 0 ≤ zqValR c.ewc)
  (hew_sum_nn : 0 ≤ zqValR c.ew_sum)
  (hm_dsa_nn : 0 ≤ zqValR c.m_dsa) (hm_dsb_nn : 0 ≤ zqValR c.m_dsb) (hm_dsc_nn : 0 ≤ zqValR c.m_dsc)
  (hres_a_nn : 0 ≤ zqValR c.res_a) (hres_b_nn : 0 ≤ zqValR c.res_b) (hres_c_nn : 0 ≤ zqValR c.res_c)
  (hdda_nn : 0 ≤ zqValR c.dda) (hddb_nn : 0 ≤ zqValR c.ddb) (hddc_nn : 0 ≤ zqValR c.ddc)
  (hea_nn : 0 ≤ zqValR c.ea) (heb_nn : 0 ≤ zqValR c.eb) (hec_nn : 0 ≤ zqValR c.ec)
  (hey00_nn : 0 ≤ zqValR c.ey00) (hey01_nn : 0 ≤ zqValR c.ey01)
  (hey02_nn : 0 ≤ zqValR c.ey02) (hey03_nn : 0 ≤ zqValR c.ey03)
  (heyB0_nn : 0 ≤ zqValR c.eyB0) (heyB1_nn : 0 ≤ zqValR c.eyB1)
  (heyB2_nn : 0 ≤ zqValR c.eyB2) (heyB3_nn : 0 ≤ zqValR c.eyB3)

private lemma m9_checkPos_data {c : M9CertZ} (hc : m9_checkPos c = true) : M9PosData c := by
  dsimp only [m9_checkPos] at hc
  simp only [Bool.and_eq_true, and_assoc] at hc
  rcases hc with ⟨
    hx0, hx1, hy0, hy1, huc1, huc2, hr_q, hm_u,
    hu11, hu12, hu21, hu22, hdu1, hdu2,
    hc001, hc002, hc011, hc012, hc101, hc102, hc111, hc112,
    hpa1, hpa2, hpb1, hpb2, hpc1, hpc2,
    hdpa1, hdpa2, hdpb1, hdpb2, hdpc1, hdpc2,
    hdpa_q, hdpb_q, hdpc_q, hddpa_q, hddpb_q, hddpc_q,
    hm_pa, hm_pb, hm_pc, hm_dpa, hm_dpb, hm_dpc, hm_dpb_raw, hm_dpc_raw,
    he1a1, he1a2, he1b1, he1b2, he1c1, he1c2,
    hde1a, hde1b, hde1c, hm_e1a, hm_e1b, hm_e1c,
    he2a1, he2a2, he2b1, he2b2, he2c1, he2c2,
    hde2a, hde2b, hde2c, hm_e2a, hm_e2b, hm_e2c,
    he4a1, he4a2, he4b1, he4b2, he4c1, he4c2,
    hde4a, hde4b, hde4c, hm_e4a, hm_e4b, hm_e4c,
    hwa1, hwa2, hwb1, hwb2, hwc1, hwc2,
    hdwa, hdwb, hdwc, hm_wa, hm_wb, hm_wc,
    hewa, hewb, hewc, hew_sum,
    hm_dsa, hm_dsb, hm_dsc,
    hsa1, hsa2, hsb1, hsb2, hsc1, hsc2,
    hda1, hda2, hdb1, hdb2, hdc1, hdc2,
    hsa_re, hsb_re, hsc_re, hsa_mag, hsb_mag, hsc_mag,
    hres_a, hres_b, hres_c, hdda, hddb, hddc, hea, heb, hec,
    hr_q_lt, hm_u_lt, hsa_re_lt, hsb_re_lt, hsc_re_lt, hsa_mag_lt, hsb_mag_lt, hsc_mag_lt,
    hsgn_b,
    hey00_nn, hey01_nn, hey02_nn, hey03_nn, heyB0_nn, heyB1_nn, heyB2_nn, heyB3_nn,
    hey00, hey01, hey02, hey03, heyB0, heyB1, heyB2, heyB3,
    _, _⟩
  have h01p : qpos (0, 1) = true := by decide
  have hc01 : zqValR (0, 1) = 0 := by simp [zqValR]
  have hsgn_sq : (c.sgn : ℝ) ^ 2 = 1 := by
    rcases Bool.or_eq_true_iff.mp hsgn_b with h1 | h1
    · have h : c.sgn = 1 := by simpa using h1
      rw [h]; norm_num
    · have h : c.sgn = -1 := by simpa using h1
      rw [h]; norm_num
  exact
    { hx0 := hx0, hx1 := hx1, hy0 := hy0, hy1 := hy1,
      huc := ⟨huc1, huc2⟩, hr_q := hr_q, hm_u := hm_u,
      hu1 := ⟨hu11, hu12⟩, hu2 := ⟨hu21, hu22⟩,
      hdu1 := (qnn_spec hdu1).1, hdu2 := (qnn_spec hdu2).1,
      hc00 := ⟨hc001, hc002⟩, hc01 := ⟨hc011, hc012⟩,
      hc10 := ⟨hc101, hc102⟩, hc11 := ⟨hc111, hc112⟩,
      hpa := ⟨hpa1, hpa2⟩, hpb := ⟨hpb1, hpb2⟩, hpc := ⟨hpc1, hpc2⟩,
      hdpa := ⟨hdpa1, hdpa2⟩, hdpb := ⟨hdpb1, hdpb2⟩, hdpc := ⟨hdpc1, hdpc2⟩,
      hdpa_q := (qnn_spec hdpa_q).1, hdpb_q := (qnn_spec hdpb_q).1, hdpc_q := (qnn_spec hdpc_q).1,
      hddpa_q := (qnn_spec hddpa_q).1, hddpb_q := (qnn_spec hddpb_q).1, hddpc_q :=
        (qnn_spec hddpc_q).1,
      hm_pa := (qnn_spec hm_pa).1, hm_pb := (qnn_spec hm_pb).1, hm_pc := (qnn_spec hm_pc).1,
      hm_dpa := (qnn_spec hm_dpa).1, hm_dpb := (qnn_spec hm_dpb).1, hm_dpc := (qnn_spec hm_dpc).1,
      hm_dpb_raw := (qnn_spec hm_dpb_raw).1, hm_dpc_raw := (qnn_spec hm_dpc_raw).1,
      he1a := ⟨he1a1, he1a2⟩, he1b := ⟨he1b1, he1b2⟩, he1c := ⟨he1c1, he1c2⟩,
      hde1a := (qnn_spec hde1a).1, hde1b := (qnn_spec hde1b).1, hde1c := (qnn_spec hde1c).1,
      hm_e1a := (qnn_spec hm_e1a).1, hm_e1b := (qnn_spec hm_e1b).1, hm_e1c := (qnn_spec hm_e1c).1,
      he2a := ⟨he2a1, he2a2⟩, he2b := ⟨he2b1, he2b2⟩, he2c := ⟨he2c1, he2c2⟩,
      hde2a := (qnn_spec hde2a).1, hde2b := (qnn_spec hde2b).1, hde2c := (qnn_spec hde2c).1,
      hm_e2a := (qnn_spec hm_e2a).1, hm_e2b := (qnn_spec hm_e2b).1, hm_e2c := (qnn_spec hm_e2c).1,
      he4a := ⟨he4a1, he4a2⟩, he4b := ⟨he4b1, he4b2⟩, he4c := ⟨he4c1, he4c2⟩,
      hde4a := (qnn_spec hde4a).1, hde4b := (qnn_spec hde4b).1, hde4c := (qnn_spec hde4c).1,
      hm_e4a := (qnn_spec hm_e4a).1, hm_e4b := (qnn_spec hm_e4b).1, hm_e4c := (qnn_spec hm_e4c).1,
      hwa := ⟨hwa1, hwa2⟩, hwb := ⟨hwb1, hwb2⟩, hwc := ⟨hwc1, hwc2⟩,
      hdwa := (qnn_spec hdwa).1, hdwb := (qnn_spec hdwb).1, hdwc := (qnn_spec hdwc).1,
      hm_wa := (qnn_spec hm_wa).1, hm_wb := (qnn_spec hm_wb).1, hm_wc := (qnn_spec hm_wc).1,
      hewa := (qnn_spec hewa).1, hewb := (qnn_spec hewb).1, hewc := (qnn_spec hewc).1,
      hew_sum := (qnn_spec hew_sum).1,
      hm_dsa := (qnn_spec hm_dsa).1, hm_dsb := (qnn_spec hm_dsb).1, hm_dsc := (qnn_spec hm_dsc).1,
      hsa := ⟨hsa1, hsa2⟩, hsb := ⟨hsb1, hsb2⟩, hsc := ⟨hsc1, hsc2⟩,
      hda := ⟨hda1, hda2⟩, hdb := ⟨hdb1, hdb2⟩, hdc := ⟨hdc1, hdc2⟩,
      hsa_re := hsa_re, hsb_re := hsb_re, hsc_re := hsc_re,
      hsa_mag := hsa_mag, hsb_mag := hsb_mag, hsc_mag := hsc_mag,
      hres_a := (qnn_spec hres_a).1, hres_b := (qnn_spec hres_b).1, hres_c := (qnn_spec hres_c).1,
      hdda := (qnn_spec hdda).1, hddb := (qnn_spec hddb).1, hddc := (qnn_spec hddc).1,
      hea := (qnn_spec hea).1, heb := (qnn_spec heb).1, hec := (qnn_spec hec).1,
      hey00 := hey00, hey01 := hey01, hey02 := hey02, hey03 := hey03,
      heyB0 := heyB0, heyB1 := heyB1, heyB2 := heyB2, heyB3 := heyB3,
      hr_q_pos := by simpa [hc01] using qlt_spec h01p hr_q hr_q_lt,
      hm_u_pos := by simpa [hc01] using qlt_spec h01p hm_u hm_u_lt,
      hsa_re_pos := by simpa [hc01] using qlt_spec h01p hsa_re hsa_re_lt,
      hsb_re_pos := by simpa [hc01] using qlt_spec h01p hsb_re hsb_re_lt,
      hsc_re_pos := by simpa [hc01] using qlt_spec h01p hsc_re hsc_re_lt,
      hsa_mag_pos := by simpa [hc01] using qlt_spec h01p hsa_mag hsa_mag_lt,
      hsb_mag_pos := by simpa [hc01] using qlt_spec h01p hsb_mag hsb_mag_lt,
      hsc_mag_pos := by simpa [hc01] using qlt_spec h01p hsc_mag hsc_mag_lt,
      hsgn := hsgn_sq,
      hdu1_nn := (qnn_spec hdu1).2, hdu2_nn := (qnn_spec hdu2).2,
      hdpa_q_nn := (qnn_spec hdpa_q).2, hdpb_q_nn := (qnn_spec hdpb_q).2, hdpc_q_nn :=
        (qnn_spec hdpc_q).2,
      hddpa_q_nn := (qnn_spec hddpa_q).2, hddpb_q_nn := (qnn_spec hddpb_q).2, hddpc_q_nn :=
        (qnn_spec hddpc_q).2,
      hm_pa_nn := (qnn_spec hm_pa).2, hm_pb_nn := (qnn_spec hm_pb).2, hm_pc_nn :=
        (qnn_spec hm_pc).2,
      hm_dpa_nn := (qnn_spec hm_dpa).2, hm_dpb_nn := (qnn_spec hm_dpb).2, hm_dpc_nn :=
        (qnn_spec hm_dpc).2,
      hm_dpb_raw_nn := (qnn_spec hm_dpb_raw).2, hm_dpc_raw_nn := (qnn_spec hm_dpc_raw).2,
      hde1a_nn := (qnn_spec hde1a).2, hde1b_nn := (qnn_spec hde1b).2, hde1c_nn :=
        (qnn_spec hde1c).2,
      hm_e1a_nn := (qnn_spec hm_e1a).2, hm_e1b_nn := (qnn_spec hm_e1b).2, hm_e1c_nn :=
        (qnn_spec hm_e1c).2,
      hde2a_nn := (qnn_spec hde2a).2, hde2b_nn := (qnn_spec hde2b).2, hde2c_nn :=
        (qnn_spec hde2c).2,
      hm_e2a_nn := (qnn_spec hm_e2a).2, hm_e2b_nn := (qnn_spec hm_e2b).2, hm_e2c_nn :=
        (qnn_spec hm_e2c).2,
      hde4a_nn := (qnn_spec hde4a).2, hde4b_nn := (qnn_spec hde4b).2, hde4c_nn :=
        (qnn_spec hde4c).2,
      hm_e4a_nn := (qnn_spec hm_e4a).2, hm_e4b_nn := (qnn_spec hm_e4b).2, hm_e4c_nn :=
        (qnn_spec hm_e4c).2,
      hdwa_nn := (qnn_spec hdwa).2, hdwb_nn := (qnn_spec hdwb).2, hdwc_nn := (qnn_spec hdwc).2,
      hm_wa_nn := (qnn_spec hm_wa).2, hm_wb_nn := (qnn_spec hm_wb).2, hm_wc_nn :=
        (qnn_spec hm_wc).2,
      hewa_nn := (qnn_spec hewa).2, hewb_nn := (qnn_spec hewb).2, hewc_nn := (qnn_spec hewc).2,
      hew_sum_nn := (qnn_spec hew_sum).2,
      hm_dsa_nn := (qnn_spec hm_dsa).2, hm_dsb_nn := (qnn_spec hm_dsb).2, hm_dsc_nn :=
        (qnn_spec hm_dsc).2,
      hres_a_nn := (qnn_spec hres_a).2, hres_b_nn := (qnn_spec hres_b).2, hres_c_nn :=
        (qnn_spec hres_c).2,
      hdda_nn := (qnn_spec hdda).2, hddb_nn := (qnn_spec hddb).2, hddc_nn := (qnn_spec hddc).2,
      hea_nn := (qnn_spec hea).2, heb_nn := (qnn_spec heb).2, hec_nn := (qnn_spec hec).2,
      hey00_nn := by simpa [hc01] using qle_spec h01p hey00 hey00_nn,
      hey01_nn := by simpa [hc01] using qle_spec h01p hey01 hey01_nn,
      hey02_nn := by simpa [hc01] using qle_spec h01p hey02 hey02_nn,
      hey03_nn := by simpa [hc01] using qle_spec h01p hey03 hey03_nn,
      heyB0_nn := by simpa [hc01] using qle_spec h01p heyB0 heyB0_nn,
      heyB1_nn := by simpa [hc01] using qle_spec h01p heyB1 heyB1_nn,
      heyB2_nn := by simpa [hc01] using qle_spec h01p heyB2 heyB2_nn,
      heyB3_nn := by simpa [hc01] using qle_spec h01p heyB3 heyB3_nn }

private lemma m9_sq_err {X Y : ℂ} {η m : ℝ} (hη : ‖X - Y‖ ≤ η) (hm : ‖Y‖ ≤ m) :
    ‖X ^ 2 - Y ^ 2‖ ≤ η * (2 * m + η) := by
  have hid : X ^ 2 - Y ^ 2 = (X - Y) * (2 * Y + (X - Y)) := by ring
  rw [hid, norm_mul]
  have h2 : ‖2 * Y + (X - Y)‖ ≤ 2 * m + η := by
    calc ‖2 * Y + (X - Y)‖ ≤ ‖(2 : ℂ) * Y‖ + ‖X - Y‖ := norm_add_le _ _
      _ = 2 * ‖Y‖ + ‖X - Y‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ ≤ 2 * m + η := add_le_add (by linarith) hη
  exact mul_le_mul hη h2 (norm_nonneg _) ((norm_nonneg _).trans hη)

private lemma m9_c4_norm_le : ‖zqValC m9_c4_Z‖ ≤ zqValR m9_c4_ub_Z := by
  have hsq : ‖zqValC m9_c4_Z‖ ^ 2 ≤ zqValR m9_c4_ub_Z ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num [m9_c4_Z, m9_c4_ub_Z, zqValC, zqValR]
  have hnn : 0 ≤ zqValR m9_c4_ub_Z := by norm_num [m9_c4_ub_Z, zqValR]
  nlinarith [norm_nonneg (zqValC m9_c4_Z)]

private lemma m9_poly4Eval_pos {z_q : ZQ2} (hz : zq2Pos z_q) :
    let (p, dp, q2, q3) := m9_poly4Eval z_q
    zq2Pos p ∧ zq2Pos dp ∧ zq2Pos q2 ∧ zq2Pos q3 := by
  have hc1p : zq2Pos m9_c1_Z := ⟨by decide, by decide⟩
  have hc2p : zq2Pos m9_c2_Z := ⟨by decide, by decide⟩
  have hc3p : zq2Pos m9_c3_Z := ⟨by decide, by decide⟩
  have hc4p : zq2Pos m9_c4_Z := ⟨by decide, by decide⟩
  have hz2 := zqMulR_pos hz hz
  have hz3 := zqMulR_pos hz2 hz
  have hz4 := zqMulR_pos hz3 hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact zqAddR_pos (zqMulR_pos hc1p hz) (zqAddR_pos (zqMulR_pos hc2p hz2)
      (zqAddR_pos (zqMulR_pos hc3p hz3) (zqMulR_pos hc4p hz4)))
  · exact zqAddR_pos hc1p (zqAddR_pos (zqScaleR_pos (by decide) (zqMulR_pos hc2p hz))
      (zqAddR_pos (zqScaleR_pos (by decide) (zqMulR_pos hc3p hz2))
        (zqScaleR_pos (by decide) (zqMulR_pos hc4p hz3))))
  · exact zqAddR_pos hc2p (zqAddR_pos (zqScaleR_pos (by decide) (zqMulR_pos hc3p hz))
      (zqScaleR_pos (by decide) (zqMulR_pos hc4p hz2)))
  · exact zqAddR_pos hc3p (zqScaleR_pos (by decide) (zqMulR_pos hc4p hz))

private lemma m9_poly4Eval_taylor {z_q : ZQ2} (hz : zq2Pos z_q) (Δ : ℂ) :
    let (p, dp, q2, q3) := m9_poly4Eval z_q
    m9_poly (zqValC z_q + Δ) =
      zqValC p + zqValC dp * Δ + zqValC q2 * Δ ^ 2 + zqValC q3 * Δ ^ 3 +
        zqValC m9_c4_Z * Δ ^ 4 := by
  have hc1p : zq2Pos m9_c1_Z := ⟨by decide, by decide⟩
  have hc2p : zq2Pos m9_c2_Z := ⟨by decide, by decide⟩
  have hc3p : zq2Pos m9_c3_Z := ⟨by decide, by decide⟩
  have hc4p : zq2Pos m9_c4_Z := ⟨by decide, by decide⟩
  have hz2 := zqMulR_pos hz hz
  have hz3 := zqMulR_pos hz2 hz
  have hz4 := zqMulR_pos hz3 hz
  dsimp only [m9_poly4Eval]
  rw [zqAddR_val (zqMulR_pos hc1p hz) (zqAddR_pos (zqMulR_pos hc2p hz2)
        (zqAddR_pos (zqMulR_pos hc3p hz3) (zqMulR_pos hc4p hz4))),
    zqAddR_val (zqMulR_pos hc2p hz2) (zqAddR_pos (zqMulR_pos hc3p hz3) (zqMulR_pos hc4p hz4)),
    zqAddR_val (zqMulR_pos hc3p hz3) (zqMulR_pos hc4p hz4),
    zqAddR_val hc1p (zqAddR_pos (zqScaleR_pos (by decide) (zqMulR_pos hc2p hz))
      (zqAddR_pos (zqScaleR_pos (by decide) (zqMulR_pos hc3p hz2))
        (zqScaleR_pos (by decide) (zqMulR_pos hc4p hz3)))),
    zqAddR_val (zqScaleR_pos (by decide) (zqMulR_pos hc2p hz))
      (zqAddR_pos (zqScaleR_pos (by decide) (zqMulR_pos hc3p hz2))
        (zqScaleR_pos (by decide) (zqMulR_pos hc4p hz3))),
    zqAddR_val (zqScaleR_pos (by decide) (zqMulR_pos hc3p hz2))
      (zqScaleR_pos (by decide) (zqMulR_pos hc4p hz3)),
    zqAddR_val hc2p (zqAddR_pos (zqScaleR_pos (by decide) (zqMulR_pos hc3p hz))
      (zqScaleR_pos (by decide) (zqMulR_pos hc4p hz2))),
    zqAddR_val (zqScaleR_pos (by decide) (zqMulR_pos hc3p hz))
      (zqScaleR_pos (by decide) (zqMulR_pos hc4p hz2)),
    zqAddR_val hc3p (zqScaleR_pos (by decide) (zqMulR_pos hc4p hz)),
    zqScaleR_val (by decide) (zqMulR_pos hc2p hz),
    zqScaleR_val (by decide) (zqMulR_pos hc3p hz2),
    zqScaleR_val (by decide) (zqMulR_pos hc4p hz3),
    zqScaleR_val (by decide) (zqMulR_pos hc3p hz),
    zqScaleR_val (by decide) (zqMulR_pos hc4p hz2),
    zqScaleR_val (by decide) (zqMulR_pos hc4p hz),
    zqMulR_val hc1p hz, zqMulR_val hc2p hz2, zqMulR_val hc3p hz3, zqMulR_val hc4p hz4,
    zqMulR_val hc2p hz, zqMulR_val hc3p hz2, zqMulR_val hc4p hz3,
    zqMulR_val hc3p hz, zqMulR_val hc4p hz2, zqMulR_val hc4p hz,
    zqMulR_val hz3 hz, zqMulR_val hz2 hz, zqMulR_val hz hz]
  have h2 : ((zqValR (2, 1) : ℝ) : ℂ) = 2 := by simp [zqValR]
  have h3 : ((zqValR (3, 1) : ℝ) : ℂ) = 3 := by simp [zqValR]
  have h4 : ((zqValR (4, 1) : ℝ) : ℂ) = 4 := by simp [zqValR]
  have h6 : ((zqValR (6, 1) : ℝ) : ℂ) = 6 := by simp [zqValR]
  rw [h2, h3, h4, h6]
  dsimp [m9_poly]
  ring

private lemma m9_checkOneExp_sound
    {r_q rk extra_rot : ZQ}
    {p_ex dp_ex q2 q3 p dp e1 e2 e4 w : ZQ2}
    {dp_q ddp_q m_p m_dp de1 m_e1 de2 m_e2 de4 m_e4 dw m_w ew : ZQ}
    (hr_q : qpos r_q = true) (hrk : qpos rk = true) (hextra : qpos extra_rot = true)
    (hp_ex : zq2Pos p_ex) (hdp_ex : zq2Pos dp_ex) (hq2 : zq2Pos q2) (hq3 : zq2Pos q3)
    (hp : zq2Pos p) (hdp : zq2Pos dp)
    (he1 : zq2Pos e1) (he2 : zq2Pos e2) (he4 : zq2Pos e4) (hw : zq2Pos w)
    (hdp_q : qpos dp_q = true) (hddp_q : qpos ddp_q = true)
    (hm_p : qpos m_p = true) (hm_dp : qpos m_dp = true)
    (hde1 : qpos de1 = true) (hm_e1 : qpos m_e1 = true)
    (hde2 : qpos de2 = true) (hm_e2 : qpos m_e2 = true)
    (hde4 : qpos de4 = true) (hm_e4 : qpos m_e4 = true)
    (hdw : qpos dw = true) (hm_w : qpos m_w = true) (hew : qpos ew = true)
    (hr_q_nn : 0 ≤ zqValR r_q) (hrk_nn : 0 ≤ zqValR rk) (_hextra_nn : 0 ≤ zqValR extra_rot)
    (hdp_q_nn : 0 ≤ zqValR dp_q) (hddp_q_nn : 0 ≤ zqValR ddp_q)
    (hm_p_nn : 0 ≤ zqValR m_p) (hm_dp_nn : 0 ≤ zqValR m_dp)
    (hde1_nn : 0 ≤ zqValR de1) (hm_e1_nn : 0 ≤ zqValR m_e1)
    (hde2_nn : 0 ≤ zqValR de2) (hm_e2_nn : 0 ≤ zqValR m_e2)
    (hde4_nn : 0 ≤ zqValR de4) (hm_e4_nn : 0 ≤ zqValR m_e4)
    (hdw_nn : 0 ≤ zqValR dw) (hm_w_nn : 0 ≤ zqValR m_w) (_hew_nn : 0 ≤ zqValR ew)
    (hc : m9_checkOneExp r_q rk extra_rot p_ex dp_ex q2 q3 p dp
      dp_q ddp_q m_p m_dp e1 e2 e4 w de1 m_e1 de2 m_e2 de4 m_e4 dw m_w ew = true)
    {z_ex Δz dp_raw d : ℂ}
    (hd_norm : ‖d‖ ≤ zqValR r_q)
    (hΔz_norm : ‖Δz‖ ≤ zqValR rk)
    (hpoly : m9_poly z_ex =
      zqValC p_ex + dp_raw * Δz + zqValC q2 * Δz ^ 2 + zqValC q3 * Δz ^ 3 +
        zqValC m9_c4_Z * Δz ^ 4)
    (hlin_rot : ‖dp_raw * Δz - zqValC dp_ex * d‖ ≤ zqValR extra_rot) :
    ‖-Complex.exp (m9_poly z_ex) - (zqValC w + zqValC w * zqValC dp * d)‖ ≤ zqValR ew := by
  dsimp only [m9_checkOneExp] at hc
  simp only [Bool.and_eq_true, and_assoc] at hc
  rcases hc with ⟨
    hp_err_chk, hdp_err_chk, hmp_chk, hmdp_chk, hmp8_chk, hB1_chk,
    he1_err_chk, hme1_chk, he2_err_chk, hme2_chk, he4_err_chk, hme4_chk,
    hw_err_chk, hmw_chk, hew_chk⟩
  have h1_8p : qpos (1, 8) = true := by decide
  have h1_100p : qpos (1, 100) = true := by decide
  have h2_1p : qpos (2, 1) = true := by decide
  have h1_1p : qpos (1, 1) = true := by decide
  have h3_4p : qpos (3, 4) = true := by decide
  have h8_1p : qpos (8, 1) = true := by decide
  have hc4ub_p : qpos m9_c4_ub_Z = true := by decide
  let r2 := qmulR rk rk
  let rem := qaddR (zqL1R q2) (qmulR (qaddR (zqL1R q3) (qmulR m9_c4_ub_Z rk)) rk)
  let delta_p := qaddR dp_q (qaddR (qmulR ddp_q r_q) (qaddR (qmulR rem r2) extra_rot))
  let B := qaddR (qmulR m_dp r_q) delta_p
  let qk := zqScaleR (1, 8) p
  let e1_ex := expT4ZR qk
  let e2_ex := zqMulR e1 e1
  let e4_ex := zqMulR e2 e2
  let w_ex := zqNeg (zqMulR e4 e4)
  let mw := qmulR (1, 8) m_p
  let eta1 := qaddR (qmulR (1, 100) (qpow5 mw)) de1
  let eta2 := qaddR (qmulR eta1 (qaddR (qmulR (2, 1) m_e1) eta1)) de2
  let eta4 := qaddR (qmulR eta2 (qaddR (qmulR (2, 1) m_e2) eta2)) de4
  let dexp := qmulR eta4 (qaddR (qmulR (2, 1) m_e4) eta4)
  let E := qaddR m_w (qaddR dw dexp)
  let ew_lhs := qaddR (qmulR (qaddR dw dexp) (qaddR (1, 1) (qmulR m_dp r_q)))
    (qmulR E (qaddR delta_p (qmulR (3, 4) (qmulR B B))))
  have hr2_p : qpos r2 = true := qmulR_pos hrk hrk
  have hrem_p : qpos rem = true :=
    qaddR_pos (zqL1R_pos hq2) (qmulR_pos (qaddR_pos (zqL1R_pos hq3) (qmulR_pos hc4ub_p hrk)) hrk)
  have hdelta_p_p : qpos delta_p = true :=
    qaddR_pos hdp_q (qaddR_pos (qmulR_pos hddp_q hr_q) (qaddR_pos (qmulR_pos hrem_p hr2_p) hextra))
  have hB_p : qpos B = true := qaddR_pos (qmulR_pos hm_dp hr_q) hdelta_p_p
  have hqk_p : zq2Pos qk := zqScaleR_pos h1_8p hp
  have he1_ex_p : zq2Pos e1_ex := expT4ZR_pos hqk_p
  have he2_ex_p : zq2Pos e2_ex := zqMulR_pos he1 he1
  have he4_ex_p : zq2Pos e4_ex := zqMulR_pos he2 he2
  have hw_ex_p : zq2Pos w_ex := zq2Neg_pos (zqMulR_pos he4 he4)
  have hmw_p : qpos mw = true := qmulR_pos h1_8p hm_p
  have heta1_p : qpos eta1 = true := qaddR_pos (qmulR_pos h1_100p (qpow5_pos hmw_p)) hde1
  have heta2_p : qpos eta2 = true :=
    qaddR_pos (qmulR_pos heta1_p (qaddR_pos (qmulR_pos h2_1p hm_e1) heta1_p)) hde2
  have heta4_p : qpos eta4 = true :=
    qaddR_pos (qmulR_pos heta2_p (qaddR_pos (qmulR_pos h2_1p hm_e2) heta2_p)) hde4
  have hdexp_p : qpos dexp = true :=
    qmulR_pos heta4_p (qaddR_pos (qmulR_pos h2_1p hm_e4) heta4_p)
  have hE_p : qpos E = true := qaddR_pos hm_w (qaddR_pos hdw hdexp_p)
  have hew_lhs_p : qpos ew_lhs = true :=
    qaddR_pos (qmulR_pos (qaddR_pos hdw hdexp_p) (qaddR_pos h1_1p (qmulR_pos hm_dp hr_q)))
      (qmulR_pos hE_p (qaddR_pos hdelta_p_p (qmulR_pos h3_4p (qmulR_pos hB_p hB_p))))
  have hp_err : ‖zqValC p_ex - zqValC p‖ ≤ zqValR dp_q := by
    have h := m9_norm_sq_le_of_zqNormSqR (zqSubR_pos hp_ex hp) hdp_q hdp_q_nn hp_err_chk
    rwa [zqSubR_val hp_ex hp] at h
  have hdp_err : ‖zqValC dp_ex - zqValC dp‖ ≤ zqValR ddp_q := by
    have h := m9_norm_sq_le_of_zqNormSqR (zqSubR_pos hdp_ex hdp) hddp_q hddp_q_nn hdp_err_chk
    rwa [zqSubR_val hdp_ex hdp] at h
  have hp_norm : ‖zqValC p‖ ≤ zqValR m_p :=
    m9_norm_sq_le_of_zqNormSqR hp hm_p hm_p_nn hmp_chk
  have hdp_norm : ‖zqValC dp‖ ≤ zqValR m_dp :=
    m9_norm_sq_le_of_zqNormSqR hdp hm_dp hm_dp_nn hmdp_chk
  have hmp8 : zqValR m_p ≤ 8 := by
    simpa [zqValR] using qle_spec hm_p h8_1p hmp8_chk
  have he1_err : ‖m7_expT4 (zqValC qk) - zqValC e1‖ ≤ zqValR de1 := by
    have h := m9_norm_sq_le_of_zqNormSqR (zqSubR_pos he1_ex_p he1) hde1 hde1_nn he1_err_chk
    rwa [zqSubR_val he1_ex_p he1, expT4ZR_eq hqk_p] at h
  have he1_norm : ‖zqValC e1‖ ≤ zqValR m_e1 :=
    m9_norm_sq_le_of_zqNormSqR he1 hm_e1 hm_e1_nn hme1_chk
  have he2_err : ‖zqValC e1 ^ 2 - zqValC e2‖ ≤ zqValR de2 := by
    have h := m9_norm_sq_le_of_zqNormSqR (zqSubR_pos he2_ex_p he2) hde2 hde2_nn he2_err_chk
    rwa [zqSubR_val he2_ex_p he2, zqMulR_val he1 he1, ← sq] at h
  have he2_norm : ‖zqValC e2‖ ≤ zqValR m_e2 :=
    m9_norm_sq_le_of_zqNormSqR he2 hm_e2 hm_e2_nn hme2_chk
  have he4_err : ‖zqValC e2 ^ 2 - zqValC e4‖ ≤ zqValR de4 := by
    have h := m9_norm_sq_le_of_zqNormSqR (zqSubR_pos he4_ex_p he4) hde4 hde4_nn he4_err_chk
    rwa [zqSubR_val he4_ex_p he4, zqMulR_val he2 he2, ← sq] at h
  have he4_norm : ‖zqValC e4‖ ≤ zqValR m_e4 :=
    m9_norm_sq_le_of_zqNormSqR he4 hm_e4 hm_e4_nn hme4_chk
  have hw_err : ‖-(zqValC e4 ^ 2) - zqValC w‖ ≤ zqValR dw := by
    have h := m9_norm_sq_le_of_zqNormSqR (zqSubR_pos hw_ex_p hw) hdw hdw_nn hw_err_chk
    rwa [zqSubR_val hw_ex_p hw, zqNeg_spec, zqMulR_val he4 he4, ← sq] at h
  have hw_norm : ‖zqValC w‖ ≤ zqValR m_w :=
    m9_norm_sq_le_of_zqNormSqR hw hm_w hm_w_nn hmw_chk
  let rem_p : ℂ := m9_poly z_ex - (zqValC p + zqValC dp * d)
  have hrem_split : rem_p = (zqValC p_ex - zqValC p) + (zqValC dp_ex - zqValC dp) * d +
      (zqValC q2 * Δz ^ 2 + zqValC q3 * Δz ^ 3 + zqValC m9_c4_Z * Δz ^ 4) +
      (dp_raw * Δz - zqValC dp_ex * d) := by
    dsimp [rem_p]; rw [hpoly]; ring
  have hq2_norm : ‖zqValC q2‖ ≤ zqValR (zqL1R q2) := by
    rw [zqL1R_spec hq2]; exact zqL1_norm_le
  have hq3_norm : ‖zqValC q3‖ ≤ zqValR (zqL1R q3) := by
    rw [zqL1R_spec hq3]; exact zqL1_norm_le
  have hrem_v : zqValR rem = (zqValR (zqL1R q2) +
      (zqValR (zqL1R q3) + zqValR m9_c4_ub_Z * zqValR rk) * zqValR rk) := by
    dsimp [rem]
    rw [qaddR_spec (zqL1R_pos hq2) (qmulR_pos (qaddR_pos (zqL1R_pos hq3) (qmulR_pos hc4ub_p hrk))
      hrk),
      qmulR_spec (qaddR_pos (zqL1R_pos hq3) (qmulR_pos hc4ub_p hrk)) hrk,
      qaddR_spec (zqL1R_pos hq3) (qmulR_pos hc4ub_p hrk), qmulR_spec hc4ub_p hrk]
  have hr2_v : zqValR r2 = zqValR rk * zqValR rk := qmulR_spec hrk hrk
  have hdelta_p_v : zqValR delta_p = zqValR dp_q + (zqValR ddp_q * zqValR r_q +
      (zqValR rem * zqValR r2 + zqValR extra_rot)) := by
    dsimp [delta_p]
    rw [qaddR_spec hdp_q (qaddR_pos (qmulR_pos hddp_q hr_q) (qaddR_pos (qmulR_pos hrem_p hr2_p)
      hextra)),
      qaddR_spec (qmulR_pos hddp_q hr_q) (qaddR_pos (qmulR_pos hrem_p hr2_p) hextra),
      qaddR_spec (qmulR_pos hrem_p hr2_p) hextra,
      qmulR_spec hddp_q hr_q, qmulR_spec hrem_p hr2_p]
  have hΔz2 : ‖Δz‖ ^ 2 ≤ zqValR rk * zqValR rk := by
    rw [pow_two]; exact mul_le_mul hΔz_norm hΔz_norm (norm_nonneg _) hrk_nn
  have hΔz3 : ‖Δz‖ ^ 3 ≤ zqValR rk * (zqValR rk * zqValR rk) := by
    rw [pow_succ']; exact mul_le_mul hΔz_norm hΔz2 (by positivity) hrk_nn
  have hΔz4 : ‖Δz‖ ^ 4 ≤ zqValR rk * (zqValR rk * (zqValR rk * zqValR rk)) := by
    rw [pow_succ']; exact mul_le_mul hΔz_norm hΔz3 (by positivity) hrk_nn
  have hrem3_bd : ‖zqValC q2 * Δz ^ 2 + zqValC q3 * Δz ^ 3 + zqValC m9_c4_Z * Δz ^ 4‖ ≤
      zqValR rem * zqValR r2 := by
    have hq2nn : 0 ≤ zqValR (zqL1R q2) := (norm_nonneg _).trans hq2_norm
    have hq3nn : 0 ≤ zqValR (zqL1R q3) := (norm_nonneg _).trans hq3_norm
    have hc4nn : 0 ≤ zqValR m9_c4_ub_Z := (norm_nonneg _).trans m9_c4_norm_le
    calc ‖zqValC q2 * Δz ^ 2 + zqValC q3 * Δz ^ 3 + zqValC m9_c4_Z * Δz ^ 4‖
        ≤ ‖zqValC q2 * Δz ^ 2‖ + ‖zqValC q3 * Δz ^ 3‖ + ‖zqValC m9_c4_Z * Δz ^ 4‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = ‖zqValC q2‖ * ‖Δz‖ ^ 2 + ‖zqValC q3‖ * ‖Δz‖ ^ 3 + ‖zqValC m9_c4_Z‖ * ‖Δz‖ ^ 4 := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      _ ≤ zqValR (zqL1R q2) * (zqValR rk * zqValR rk) +
          zqValR (zqL1R q3) * (zqValR rk * (zqValR rk * zqValR rk)) +
          zqValR m9_c4_ub_Z * (zqValR rk * (zqValR rk * (zqValR rk * zqValR rk))) := by
          refine add_le_add (add_le_add
            (mul_le_mul hq2_norm hΔz2 (by positivity) hq2nn)
            (mul_le_mul hq3_norm hΔz3 (by positivity) hq3nn))
            (mul_le_mul m9_c4_norm_le hΔz4 (by positivity) hc4nn)
      _ = zqValR rem * zqValR r2 := by rw [hrem_v, hr2_v]; ring
  have hrem_p_bd : ‖rem_p‖ ≤ zqValR delta_p := by
    rw [hrem_split]
    have hdp_mul : ‖(zqValC dp_ex - zqValC dp) * d‖ ≤ zqValR ddp_q * zqValR r_q := by
      rw [norm_mul]
      exact mul_le_mul hdp_err hd_norm (norm_nonneg d) hddp_q_nn
    calc ‖(zqValC p_ex - zqValC p) + (zqValC dp_ex - zqValC dp) * d +
            (zqValC q2 * Δz ^ 2 + zqValC q3 * Δz ^ 3 + zqValC m9_c4_Z * Δz ^ 4) +
            (dp_raw * Δz - zqValC dp_ex * d)‖
        ≤ ‖zqValC p_ex - zqValC p‖ + ‖(zqValC dp_ex - zqValC dp) * d‖ +
            ‖zqValC q2 * Δz ^ 2 + zqValC q3 * Δz ^ 3 + zqValC m9_c4_Z * Δz ^ 4‖ +
            ‖dp_raw * Δz - zqValC dp_ex * d‖ := by
          have h1 := norm_add_le ((zqValC p_ex - zqValC p) + (zqValC dp_ex - zqValC dp) * d +
              (zqValC q2 * Δz ^ 2 + zqValC q3 * Δz ^ 3 + zqValC m9_c4_Z * Δz ^ 4))
            (dp_raw * Δz - zqValC dp_ex * d)
          have h2 := norm_add_le ((zqValC p_ex - zqValC p) + (zqValC dp_ex - zqValC dp) * d)
            (zqValC q2 * Δz ^ 2 + zqValC q3 * Δz ^ 3 + zqValC m9_c4_Z * Δz ^ 4)
          have h3 := norm_add_le (zqValC p_ex - zqValC p) ((zqValC dp_ex - zqValC dp) * d)
          linarith
      _ ≤ zqValR dp_q + zqValR ddp_q * zqValR r_q + zqValR rem * zqValR r2 + zqValR extra_rot := by
          linarith
      _ = zqValR delta_p := by rw [hdelta_p_v]; ring
  let Δp : ℂ := m9_poly z_ex - zqValC p
  have hB_v : zqValR B = zqValR m_dp * zqValR r_q + zqValR delta_p := by
    dsimp [B]; rw [qaddR_spec (qmulR_pos hm_dp hr_q) hdelta_p_p, qmulR_spec hm_dp hr_q]
  have hB_nn : 0 ≤ zqValR B := by
    have hdelta_nn : 0 ≤ zqValR delta_p := (norm_nonneg rem_p).trans hrem_p_bd
    rw [hB_v]; exact add_nonneg (mul_nonneg hm_dp_nn hr_q_nn) hdelta_nn
  have hB1 : zqValR B ≤ 1 := by
    simpa [zqValR] using qle_spec hB_p h1_1p hB1_chk
  have hΔp_bd : ‖Δp‖ ≤ zqValR B := by
    have hdp_eq : Δp = zqValC dp * d + rem_p := by dsimp [Δp, rem_p]; ring
    rw [hdp_eq, hB_v]
    calc ‖zqValC dp * d + rem_p‖ ≤ ‖zqValC dp * d‖ + ‖rem_p‖ := norm_add_le _ _
      _ = ‖zqValC dp‖ * ‖d‖ + ‖rem_p‖ := by rw [norm_mul]
      _ ≤ zqValR m_dp * zqValR r_q + zqValR delta_p :=
          add_le_add (mul_le_mul hdp_norm hd_norm (norm_nonneg d) hm_dp_nn) hrem_p_bd
  have hmw_v : zqValR mw = (1 / 8 : ℝ) * zqValR m_p := by
    dsimp [mw]; rw [qmulR_spec h1_8p hm_p]; simp [zqValR]
  have hmw_nn : 0 ≤ zqValR mw := by rw [hmw_v]; positivity
  have hmw1 : zqValR mw ≤ 1 := by rw [hmw_v]; linarith
  have hqk_v : zqValC qk = ((1 / 8 : ℝ) : ℂ) * zqValC p := by
    dsimp [qk]; rw [zqScaleR_val h1_8p hp]; simp [zqValR]
  have hqk_norm : ‖zqValC qk‖ ≤ zqValR mw := by
    rw [hqk_v, norm_mul, Complex.norm_real, hmw_v, Real.norm_of_nonneg (by norm_num)]
    linarith
  have heta1_v : zqValR eta1 = 1 / 100 * zqValR mw ^ 5 + zqValR de1 := by
    dsimp [eta1]
    rw [qaddR_spec (qmulR_pos h1_100p (qpow5_pos hmw_p)) hde1, qmulR_spec h1_100p (qpow5_pos hmw_p),
      qpow5_spec]
    simp [zqValR]
  have h1s : ‖Complex.exp (zqValC qk) - zqValC e1‖ ≤ zqValR eta1 := by
    have hsplit : Complex.exp (zqValC qk) - zqValC e1 =
        (Complex.exp (zqValC qk) - m7_expT4 (zqValC qk)) + (m7_expT4 (zqValC qk) - zqValC e1) :=
          by ring
    rw [hsplit, heta1_v]
    calc ‖(Complex.exp (zqValC qk) - m7_expT4 (zqValC qk)) + (m7_expT4 (zqValC qk) - zqValC e1)‖
        ≤ ‖Complex.exp (zqValC qk) - m7_expT4 (zqValC qk)‖ + ‖m7_expT4 (zqValC qk) - zqValC e1‖ :=
          norm_add_le _ _
      _ ≤ zqValR mw ^ 5 / 100 + zqValR de1 :=
          add_le_add (m7_exp_sub_expT4_bound hmw_nn hmw1 hqk_norm) he1_err
      _ = _ := by ring
  have heta2_v : zqValR eta2 = zqValR eta1 * (2 * zqValR m_e1 + zqValR eta1) + zqValR de2 := by
    dsimp [eta2]
    rw [qaddR_spec (qmulR_pos heta1_p (qaddR_pos (qmulR_pos h2_1p hm_e1) heta1_p)) hde2,
      qmulR_spec heta1_p (qaddR_pos (qmulR_pos h2_1p hm_e1) heta1_p),
      qaddR_spec (qmulR_pos h2_1p hm_e1) heta1_p, qmulR_spec h2_1p hm_e1]
    simp [zqValR]
  have h2s : ‖Complex.exp (2 * zqValC qk) - zqValC e2‖ ≤ zqValR eta2 := by
    have hexp2 : Complex.exp (2 * zqValC qk) = Complex.exp (zqValC qk) ^ 2 := by
      rw [two_mul, Complex.exp_add, sq]
    have hsplit : Complex.exp (2 * zqValC qk) - zqValC e2 =
        (Complex.exp (zqValC qk) ^ 2 - zqValC e1 ^ 2) + (zqValC e1 ^ 2 - zqValC e2) := by
      rw [hexp2]; ring
    rw [hsplit, heta2_v]
    exact (norm_add_le _ _).trans (add_le_add (m9_sq_err h1s he1_norm) he2_err)
  have heta4_v : zqValR eta4 = zqValR eta2 * (2 * zqValR m_e2 + zqValR eta2) + zqValR de4 := by
    dsimp [eta4]
    rw [qaddR_spec (qmulR_pos heta2_p (qaddR_pos (qmulR_pos h2_1p hm_e2) heta2_p)) hde4,
      qmulR_spec heta2_p (qaddR_pos (qmulR_pos h2_1p hm_e2) heta2_p),
      qaddR_spec (qmulR_pos h2_1p hm_e2) heta2_p, qmulR_spec h2_1p hm_e2]
    simp [zqValR]
  have h4s : ‖Complex.exp (4 * zqValC qk) - zqValC e4‖ ≤ zqValR eta4 := by
    have hexp4 : Complex.exp (4 * zqValC qk) = Complex.exp (2 * zqValC qk) ^ 2 := by
      rw [show (4 : ℂ) * zqValC qk = 2 * zqValC qk + 2 * zqValC qk by ring, Complex.exp_add, sq]
    have hsplit : Complex.exp (4 * zqValC qk) - zqValC e4 =
        (Complex.exp (2 * zqValC qk) ^ 2 - zqValC e2 ^ 2) + (zqValC e2 ^ 2 - zqValC e4) := by
      rw [hexp4]; ring
    rw [hsplit, heta4_v]
    exact (norm_add_le _ _).trans (add_le_add (m9_sq_err h2s he2_norm) he4_err)
  have hdexp_v : zqValR dexp = zqValR eta4 * (2 * zqValR m_e4 + zqValR eta4) := by
    dsimp [dexp]
    rw [qmulR_spec heta4_p (qaddR_pos (qmulR_pos h2_1p hm_e4) heta4_p),
      qaddR_spec (qmulR_pos h2_1p hm_e4) heta4_p, qmulR_spec h2_1p hm_e4]
    simp [zqValR]
  have hp8_eq : Complex.exp (zqValC p) = Complex.exp (4 * zqValC qk) ^ 2 := by
    rw [show zqValC p = 4 * zqValC qk + 4 * zqValC qk by rw [hqk_v]; push_cast; ring,
      Complex.exp_add, sq]
  have hw_c : ‖-(Complex.exp (zqValC p)) - zqValC w‖ ≤ zqValR dw + zqValR dexp := by
    have hsplit : -(Complex.exp (zqValC p)) - zqValC w =
        -(Complex.exp (4 * zqValC qk) ^ 2 - zqValC e4 ^ 2) + (-(zqValC e4 ^ 2) - zqValC w) := by
      rw [hp8_eq]; ring
    rw [hsplit, add_comm (zqValR dw)]
    calc ‖-(Complex.exp (4 * zqValC qk) ^ 2 - zqValC e4 ^ 2) + (-(zqValC e4 ^ 2) - zqValC w)‖
        ≤ ‖-(Complex.exp (4 * zqValC qk) ^ 2 - zqValC e4 ^ 2)‖ + ‖-(zqValC e4 ^ 2) - zqValC w‖ :=
          norm_add_le _ _
      _ = ‖Complex.exp (4 * zqValC qk) ^ 2 - zqValC e4 ^ 2‖ + ‖-(zqValC e4 ^ 2) - zqValC w‖ := by
          rw [norm_neg]
      _ ≤ zqValR dexp + zqValR dw := by
          rw [hdexp_v]
          exact add_le_add (m9_sq_err h4s he4_norm) hw_err
  have hE_v : zqValR E = zqValR m_w + (zqValR dw + zqValR dexp) := by
    dsimp [E]; rw [qaddR_spec hm_w (qaddR_pos hdw hdexp_p), qaddR_spec hdw hdexp_p]
  have hE_ge : ‖Complex.exp (zqValC p)‖ ≤ zqValR E := by
    have heq : Complex.exp (zqValC p) = -zqValC w - (-(Complex.exp (zqValC p)) - zqValC w) := by
      ring
    calc ‖Complex.exp (zqValC p)‖
        = ‖-zqValC w - (-(Complex.exp (zqValC p)) - zqValC w)‖ := by conv_lhs => rw [heq]
      _ ≤ ‖-zqValC w‖ + ‖-(Complex.exp (zqValC p)) - zqValC w‖ := norm_sub_le _ _
      _ = ‖zqValC w‖ + ‖-(Complex.exp (zqValC p)) - zqValC w‖ := by rw [norm_neg]
      _ ≤ zqValR m_w + (zqValR dw + zqValR dexp) := add_le_add hw_norm hw_c
      _ = zqValR E := hE_v.symm
  have hexpΔ : ‖Complex.exp Δp - (1 + zqValC dp * d)‖ ≤
      zqValR delta_p + (3 / 4 : ℝ) * (zqValR B * zqValR B) := by
    have hsplit : Complex.exp Δp - (1 + zqValC dp * d) = (Complex.exp Δp - (1 + Δp)) + rem_p := by
      dsimp [Δp, rem_p]; ring
    rw [hsplit]
    calc ‖(Complex.exp Δp - (1 + Δp)) + rem_p‖
        ≤ ‖Complex.exp Δp - (1 + Δp)‖ + ‖rem_p‖ := norm_add_le _ _
      _ ≤ (3 / 4 : ℝ) * zqValR B ^ 2 + zqValR delta_p :=
          add_le_add (m7_exp_sub_one_sub_bound hB_nn hB1 hΔp_bd) hrem_p_bd
      _ = zqValR delta_p + (3 / 4 : ℝ) * (zqValR B * zqValR B) := by ring
  have h1dp : ‖1 + zqValC dp * d‖ ≤ 1 + zqValR m_dp * zqValR r_q := by
    calc ‖1 + zqValC dp * d‖ ≤ ‖(1 : ℂ)‖ + ‖zqValC dp * d‖ := norm_add_le _ _
      _ = 1 + ‖zqValC dp‖ * ‖d‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + zqValR m_dp * zqValR r_q := by
          linarith [mul_le_mul hdp_norm hd_norm (norm_nonneg d) hm_dp_nn]
  have hsplit_fin : -Complex.exp (m9_poly z_ex) - (zqValC w + zqValC w * zqValC dp * d) =
      (-(Complex.exp (zqValC p)) - zqValC w) * (1 + zqValC dp * d) -
        Complex.exp (zqValC p) * (Complex.exp Δp - (1 + zqValC dp * d)) := by
    have hp_add : m9_poly z_ex = zqValC p + Δp := by dsimp [Δp]; ring
    rw [hp_add, Complex.exp_add]; ring
  have hew_lhs_v : zqValR ew_lhs = (zqValR dw + zqValR dexp) * (1 + zqValR m_dp * zqValR r_q) +
      zqValR E * (zqValR delta_p + 3 / 4 * (zqValR B * zqValR B)) := by
    dsimp [ew_lhs]
    rw [qaddR_spec (qmulR_pos (qaddR_pos hdw hdexp_p) (qaddR_pos h1_1p (qmulR_pos hm_dp hr_q)))
        (qmulR_pos hE_p (qaddR_pos hdelta_p_p (qmulR_pos h3_4p (qmulR_pos hB_p hB_p)))),
      qmulR_spec (qaddR_pos hdw hdexp_p) (qaddR_pos h1_1p (qmulR_pos hm_dp hr_q)),
      qaddR_spec hdw hdexp_p, qaddR_spec h1_1p (qmulR_pos hm_dp hr_q), qmulR_spec hm_dp hr_q,
      qmulR_spec hE_p (qaddR_pos hdelta_p_p (qmulR_pos h3_4p (qmulR_pos hB_p hB_p))),
      qaddR_spec hdelta_p_p (qmulR_pos h3_4p (qmulR_pos hB_p hB_p)),
      qmulR_spec h3_4p (qmulR_pos hB_p hB_p), qmulR_spec hB_p hB_p]
    simp [zqValR]
  have hew_le : zqValR ew_lhs ≤ zqValR ew := qle_spec hew_lhs_p hew hew_chk
  have hwd_nn : 0 ≤ zqValR dw + zqValR dexp := (norm_nonneg _).trans hw_c
  rw [hsplit_fin]
  calc ‖(-(Complex.exp (zqValC p)) - zqValC w) * (1 + zqValC dp * d) -
          Complex.exp (zqValC p) * (Complex.exp Δp - (1 + zqValC dp * d))‖
      ≤ ‖(-(Complex.exp (zqValC p)) - zqValC w) * (1 + zqValC dp * d)‖ +
        ‖Complex.exp (zqValC p) * (Complex.exp Δp - (1 + zqValC dp * d))‖ := norm_sub_le _ _
    _ = ‖-(Complex.exp (zqValC p)) - zqValC w‖ * ‖1 + zqValC dp * d‖ +
        ‖Complex.exp (zqValC p)‖ * ‖Complex.exp Δp - (1 + zqValC dp * d)‖ := by rw [norm_mul,
          norm_mul]
    _ ≤ (zqValR dw + zqValR dexp) * (1 + zqValR m_dp * zqValR r_q) +
        zqValR E * (zqValR delta_p + (3 / 4 : ℝ) * (zqValR B * zqValR B)) :=
        add_le_add (mul_le_mul hw_c h1dp (norm_nonneg _) hwd_nn)
          (mul_le_mul hE_ge hexpΔ (norm_nonneg _) ((norm_nonneg _).trans hE_ge))
    _ = zqValR ew_lhs := hew_lhs_v.symm
    _ ≤ zqValR ew := hew_le

private lemma m9_checkOneSqrt_sound
    {r_q ew_sum : ZQ} {s_q ds_num s ds : ZQ2} {m_ds s_re s_mag res dds es : ZQ}
    (hr_q : qpos r_q = true) (hew_sum : qpos ew_sum = true)
    (hs_q : zq2Pos s_q) (hds_num : zq2Pos ds_num) (hs : zq2Pos s) (hds : zq2Pos ds)
    (hm_ds : qpos m_ds = true) (hs_re : qpos s_re = true) (hs_mag : qpos s_mag = true)
    (hres : qpos res = true) (hdds : qpos dds = true) (hes : qpos es = true)
    (_hr_q_pos : 0 < zqValR r_q) (_hew_sum_nn : 0 ≤ zqValR ew_sum)
    (_hm_ds_nn : 0 ≤ zqValR m_ds) (hs_re_pos : 0 < zqValR s_re) (hs_mag_pos : 0 < zqValR s_mag)
    (hres_nn : 0 ≤ zqValR res) (hdds_nn : 0 ≤ zqValR dds)
    (hc : m9_checkOneSqrt r_q ew_sum s_q ds_num m_ds s ds s_re s_mag res dds es = true)
    {s_arg d : ℂ}
    (hd_norm : ‖d‖ ≤ zqValR r_q)
    (hquad : ‖s_arg - zqValC s_q - zqValC ds_num * d‖ ≤ zqValR ew_sum)
    (hlin : ‖s_arg - zqValC s_q‖ ≤ zqValR m_ds * zqValR r_q + zqValR ew_sum) :
    m7_mySqrt s_arg ^ 2 = s_arg ∧
    ‖m7_mySqrt s_arg - (zqValC s + zqValC ds * d)‖ ≤ zqValR es := by
  dsimp only [m9_checkOneSqrt] at hc
  simp only [Bool.and_eq_true, and_assoc] at hc
  rcases hc with ⟨hmds_chk, hs_pos_chk, hrelb_chk, hsre_sq_chk, hsmag_sq_chk,
    hres_chk, hdds_chk, hes_chk⟩
  have h01p : qpos (0, 1) = true := by decide
  have h12p : qpos (1, 2) = true := by decide
  have h21p : qpos (2, 1) = true := by decide
  have hc01 : zqValR (0, 1) = 0 := by simp [zqValR]
  let ds_lin := qmulR m_ds r_q
  let re_lb := qsubR s_q.1 (qaddR ds_lin ew_sum)
  let den := qaddR s_re s.1
  let num := qaddR res (qaddR ds_lin ew_sum)
  let den2 := qmulR den den
  have hds_lin_p : qpos ds_lin = true := qmulR_pos hm_ds hr_q
  have hrelb_p : qpos re_lb = true := qsubR_pos hs_q.1 (qaddR_pos hds_lin_p hew_sum)
  have hden_p : qpos den = true := qaddR_pos hs_re hs.1
  have hnum_p : qpos num = true := qaddR_pos hres (qaddR_pos hds_lin_p hew_sum)
  have hden2_p : qpos den2 = true := qmulR_pos hden_p hden_p
  have hs_re_val_pos : 0 < (zqValC s).re := by
    rw [zqValC_re]; simpa [hc01] using qlt_spec h01p hs.1 hs_pos_chk
  have hrelb_pos : 0 < zqValR re_lb := by
    simpa [hc01] using qlt_spec h01p hrelb_p hrelb_chk
  have hrelb_v : zqValR re_lb = (zqValC s_q).re - (zqValR m_ds * zqValR r_q + zqValR ew_sum) := by
    dsimp [re_lb, ds_lin]
    rw [qsubR_spec hs_q.1 (qaddR_pos hds_lin_p hew_sum), qaddR_spec hds_lin_p hew_sum,
      qmulR_spec hm_ds hr_q, zqValC_re]
  have hsre_err := abs_le.mp ((Complex.abs_re_le_norm (s_arg - zqValC s_q)).trans hlin)
  have hsarg_re_sub : s_arg.re = (zqValC s_q).re + (s_arg - zqValC s_q).re := by simp
  have hsarg_re_pos : 0 < s_arg.re := by linarith [hsre_err.1]
  have hsre_sq_le : zqValR s_re ^ 2 ≤ s_arg.re := by
    have h := qle_spec (qsq_pos hs_re) hrelb_p hsre_sq_chk
    rw [qsq_spec, hrelb_v] at h
    linarith [hsre_err.1]
  have hsmag_le : zqValR s_mag ≤ ‖zqValC s‖ :=
    m9_le_norm_of_sq_le_zqNormSqR hs hs_mag hsmag_sq_chk
  have hres_R : ‖zqValC s_q - zqValC s ^ 2‖ ≤ zqValR res := by
    have h := m9_norm_sq_le_of_zqNormSqR (zqSubR_pos hs_q (zqMulR_pos hs hs)) hres hres_nn hres_chk
    rwa [zqSubR_val hs_q (zqMulR_pos hs hs), zqMulR_val hs hs, ← sq] at h
  have hdds_R : ‖zqValC ds_num - 2 * zqValC s * zqValC ds‖ ≤ zqValR dds := by
    have hp2s := zqScaleR_pos h21p hs
    have hp2sds := zqMulR_pos hp2s hds
    have h := m9_norm_sq_le_of_zqNormSqR (zqSubR_pos hds_num hp2sds) hdds hdds_nn hdds_chk
    rw [zqSubR_val hds_num hp2sds, zqMulR_val hp2s hds, zqScaleR_val h21p hs] at h
    have hc2 : ((zqValR (2, 1) : ℝ) : ℂ) = 2 := by simp [zqValR]
    rwa [hc2] at h
  have hlin_s : ‖s_arg - zqValC s ^ 2 - zqValC ds_num * d‖ ≤ zqValR res + zqValR ew_sum := by
    have hsp : s_arg - zqValC s ^ 2 - zqValC ds_num * d =
        (zqValC s_q - zqValC s ^ 2) + (s_arg - zqValC s_q - zqValC ds_num * d) := by ring
    rw [hsp]
    exact (norm_add_le _ _).trans (add_le_add hres_R hquad)
  have hfull_s : ‖s_arg - zqValC s ^ 2‖ ≤
      zqValR res + (zqValR m_ds * zqValR r_q + zqValR ew_sum) := by
    have hsp : s_arg - zqValC s ^ 2 = (zqValC s_q - zqValC s ^ 2) + (s_arg - zqValC s_q) := by ring
    rw [hsp]
    exact (norm_add_le _ _).trans (add_le_add hres_R hlin)
  have hquad_sqrt := m7_mySqrt_quad_err hsarg_re_pos hs_re_pos.le hsre_sq_le hs_re_val_pos
    hs_mag_pos hsmag_le hlin_s hfull_s
  refine ⟨hquad_sqrt.1, ?_⟩
  have hs_ne : zqValC s ≠ 0 := by
    intro h0; have := hsmag_le; rw [h0, norm_zero] at this; linarith [hs_mag_pos]
  have hdt_coeff : ‖zqValC ds_num / (2 * zqValC s) - zqValC ds‖ ≤
      zqValR dds / (2 * zqValR s_mag) := by
    rw [show zqValC ds_num / (2 * zqValC s) - zqValC ds =
        (zqValC ds_num - 2 * zqValC s * zqValC ds) / (2 * zqValC s) by field_simp [hs_ne],
      norm_div]
    have h2mag : 2 * zqValR s_mag ≤ ‖2 * zqValC s‖ := by
      rw [norm_mul, Complex.norm_ofNat]; linarith
    calc ‖zqValC ds_num - 2 * zqValC s * zqValC ds‖ / ‖2 * zqValC s‖
        ≤ zqValR dds / ‖2 * zqValC s‖ := div_le_div_of_nonneg_right hdds_R (norm_nonneg _)
      _ ≤ zqValR dds / (2 * zqValR s_mag) :=
          div_le_div_of_nonneg_left hdds_nn (by linarith) h2mag
  have hdt_term : ‖(zqValC ds_num / (2 * zqValC s) - zqValC ds) * d‖ ≤
      zqValR dds * zqValR r_q / zqValR s_mag := by
    rw [norm_mul]
    have hle_half : zqValR dds / (2 * zqValR s_mag) ≤ zqValR dds / zqValR s_mag := by
      have hnn := div_nonneg hdds_nn hs_mag_pos.le
      rw [show zqValR dds / (2 * zqValR s_mag) = (zqValR dds / zqValR s_mag) / 2 by ring]
      linarith
    calc ‖zqValC ds_num / (2 * zqValC s) - zqValC ds‖ * ‖d‖
        ≤ (zqValR dds / zqValR s_mag) * zqValR r_q :=
          mul_le_mul (hdt_coeff.trans hle_half) hd_norm (norm_nonneg d)
            (div_nonneg hdds_nn hs_mag_pos.le)
      _ = zqValR dds * zqValR r_q / zqValR s_mag := by ring
  have hsplit_end : m7_mySqrt s_arg - (zqValC s + zqValC ds * d) =
      (m7_mySqrt s_arg - (zqValC s + zqValC ds_num * d / (2 * zqValC s))) +
      (zqValC ds_num / (2 * zqValC s) - zqValC ds) * d := by ring
  have hden_v : zqValR den = zqValR s_re + (zqValC s).re := by
    dsimp [den]; rw [qaddR_spec hs_re hs.1, zqValC_re]
  have hden_pos : 0 < zqValR den := by rw [hden_v]; linarith
  have hnum_v : zqValR num = zqValR res + (zqValR m_ds * zqValR r_q + zqValR ew_sum) := by
    dsimp [num, ds_lin]
    rw [qaddR_spec hres (qaddR_pos hds_lin_p hew_sum), qaddR_spec hds_lin_p hew_sum,
      qmulR_spec hm_ds hr_q]
  have hden2_v : zqValR den2 = zqValR den * zqValR den := qmulR_spec hden_p hden_p
  let lhs_q := qaddR (qmulR (qaddR (qmulR (1, 2) (qaddR res ew_sum)) (qmulR dds r_q)) den2)
    (qmulR (1, 2) (qmulR num num))
  have hlhs_p : qpos lhs_q = true :=
    qaddR_pos (qmulR_pos (qaddR_pos (qmulR_pos h12p (qaddR_pos hres hew_sum)) (qmulR_pos hdds
      hr_q)) hden2_p)
      (qmulR_pos h12p (qmulR_pos hnum_p hnum_p))
  have hrhs_p : qpos (qmulR (qmulR es s_mag) den2) = true :=
    qmulR_pos (qmulR_pos hes hs_mag) hden2_p
  have hes_R := qle_spec hlhs_p hrhs_p hes_chk
  have hlhs_v : zqValR lhs_q =
      (1 / 2 * (zqValR res + zqValR ew_sum) + zqValR dds * zqValR r_q) * (zqValR den * zqValR den) +
      1 / 2 * (zqValR num * zqValR num) := by
    dsimp [lhs_q]
    rw [qaddR_spec (qmulR_pos (qaddR_pos (qmulR_pos h12p (qaddR_pos hres hew_sum))
          (qmulR_pos hdds hr_q)) hden2_p) (qmulR_pos h12p (qmulR_pos hnum_p hnum_p)),
      qmulR_spec (qaddR_pos (qmulR_pos h12p (qaddR_pos hres hew_sum)) (qmulR_pos hdds hr_q))
        hden2_p,
      qaddR_spec (qmulR_pos h12p (qaddR_pos hres hew_sum)) (qmulR_pos hdds hr_q),
      qmulR_spec h12p (qaddR_pos hres hew_sum), qaddR_spec hres hew_sum,
      qmulR_spec hdds hr_q, qmulR_spec h12p (qmulR_pos hnum_p hnum_p), qmulR_spec hnum_p hnum_p,
      hden2_v]
    simp [zqValR]
  have hrhs_v : zqValR (qmulR (qmulR es s_mag) den2) =
      zqValR es * zqValR s_mag * (zqValR den * zqValR den) := by
    rw [qmulR_spec (qmulR_pos hes hs_mag) hden2_p, qmulR_spec hes hs_mag, hden2_v]
  rw [hlhs_v, hrhs_v] at hes_R
  have hcomb :
      ((zqValR res + zqValR ew_sum) + (zqValR num / zqValR den) ^ 2) / (2 * zqValR s_mag) +
        zqValR dds * zqValR r_q / zqValR s_mag ≤ zqValR es := by
    have hscale : 0 < zqValR s_mag * (zqValR den * zqValR den) :=
      mul_pos hs_mag_pos (mul_pos hden_pos hden_pos)
    rw [← sub_nonneg]
    have hid : zqValR es -
        (((zqValR res + zqValR ew_sum) + (zqValR num / zqValR den) ^ 2) / (2 * zqValR s_mag) +
          zqValR dds * zqValR r_q / zqValR s_mag) =
        (zqValR es * zqValR s_mag * (zqValR den * zqValR den) -
          ((1 / 2 * (zqValR res + zqValR ew_sum) + zqValR dds * zqValR r_q) *
            (zqValR den * zqValR den) + 1 / 2 * (zqValR num * zqValR num))) /
          (zqValR s_mag * (zqValR den * zqValR den)) := by
      field_simp [hs_mag_pos.ne', hden_pos.ne']; ring
    rw [hid]
    exact div_nonneg (by linarith) hscale.le
  rw [hsplit_end]
  calc ‖(m7_mySqrt s_arg - (zqValC s + zqValC ds_num * d / (2 * zqValC s))) +
          (zqValC ds_num / (2 * zqValC s) - zqValC ds) * d‖
      ≤ ‖m7_mySqrt s_arg - (zqValC s + zqValC ds_num * d / (2 * zqValC s))‖ +
        ‖(zqValC ds_num / (2 * zqValC s) - zqValC ds) * d‖ := norm_add_le _ _
    _ ≤ ((zqValR res + zqValR ew_sum) + (zqValR num / zqValR den) ^ 2) / (2 * zqValR s_mag) +
        zqValR dds * zqValR r_q / zqValR s_mag := by
        rw [hnum_v, hden_v]
        exact add_le_add hquad_sqrt.2 hdt_term
    _ ≤ zqValR es := hcomb

private lemma m9_zVecRawZ_pos {a b cv : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) (hc : zq2Pos cv)
    (sgn : ℤ) (i : Fin 4) : zq4Pos (m9_zVecRawZ a b cv sgn i) := by
  have h0 : zq2Pos ((0, 1), (0, 1)) := ⟨by decide, by decide⟩
  have hcs : zq2Pos (if sgn == 1 then cv else zqNeg cv) := by
    split_ifs <;> [exact hc; exact zq2Neg_pos hc]
  have ha' : zq2Pos (zqNeg a) := zq2Neg_pos ha
  have hb' : zq2Pos (zqNeg b) := zq2Neg_pos hb
  have hcs' : zq2Pos (zqNeg (if sgn == 1 then cv else zqNeg cv)) := zq2Neg_pos hcs
  fin_cases i
  · exact ⟨h0, ha, hb, hcs⟩
  · exact ⟨h0, ha, hb', hcs'⟩
  · exact ⟨h0, ha', hb, hcs'⟩
  · exact ⟨h0, ha', hb', hcs⟩

private lemma m9_zVecRawZ_val {a b cv : ZQ2} (_ha : zq2Pos a) (_hb : zq2Pos b) (_hc : zq2Pos cv)
    {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) (i : Fin 4) :
    zq4ValC (m9_zVecRawZ a b cv sgn i) =
      m9_zOf3 (sgn : ℝ) (zqValC a) (zqValC b) (zqValC cv) i := by
  have h0v : zqValC ((0, 1), (0, 1)) = 0 := by simp [zqValC, zqValR]
  rcases hsgn with rfl | rfl <;> fin_cases i <;>
    (ext μ; rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      simp [m9_zVecRawZ, m9_zOf3, zq4ValC, h0v, zqNeg_spec])

private lemma m9_zDiffZ_pos (c : M9CertZ) {a b cv : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b)
    (hc : zq2Pos cv) (j : Fin 3) : zq4Pos (m9_zDiffZ c a b cv j) :=
  zq4SubR_pos (m9_zVecRawZ_pos ha hb hc c.sgn _) (m9_zVecRawZ_pos ha hb hc c.sgn _)

private lemma m9_zDiffZ_val (c : M9CertZ) {a b cv : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b)
    (hc : zq2Pos cv) (hsgn : c.sgn = 1 ∨ c.sgn = -1) (j : Fin 3) :
    zq4ValC (m9_zDiffZ c a b cv j) =
      m9_zOf3 (c.sgn : ℝ) (zqValC a) (zqValC b) (zqValC cv)
        (m9_perm24Equiv c.permIdx ⟨j.val, by omega⟩) -
      m9_zOf3 (c.sgn : ℝ) (zqValC a) (zqValC b) (zqValC cv)
        (m9_perm24Equiv c.permIdx ⟨j.val + 1, by omega⟩) := by
  dsimp [m9_zDiffZ, m9_perm24Equiv]
  rw [zq4SubR_val (m9_zVecRawZ_pos ha hb hc c.sgn _) (m9_zVecRawZ_pos ha hb hc c.sgn _),
    m9_zVecRawZ_val ha hb hc hsgn _, m9_zVecRawZ_val ha hb hc hsgn _]

private lemma m9_zOf3_diff_coord_bound {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {a1 b1 c1 a2 b2 c2 : ℂ} {ea eb ec : ℝ}
    (ha : ‖a1 - a2‖ ≤ ea) (hb : ‖b1 - b2‖ ≤ eb) (hc : ‖c1 - c2‖ ≤ ec)
    (p q : Fin 4) :
    ‖((m9_zOf3 sgn a1 b1 c1 p - m9_zOf3 sgn a1 b1 c1 q) -
       (m9_zOf3 sgn a2 b2 c2 p - m9_zOf3 sgn a2 b2 c2 q)) 0‖ = 0 ∧
    ‖((m9_zOf3 sgn a1 b1 c1 p - m9_zOf3 sgn a1 b1 c1 q) -
       (m9_zOf3 sgn a2 b2 c2 p - m9_zOf3 sgn a2 b2 c2 q)) 1‖ ≤ 2 * ea ∧
    ‖((m9_zOf3 sgn a1 b1 c1 p - m9_zOf3 sgn a1 b1 c1 q) -
       (m9_zOf3 sgn a2 b2 c2 p - m9_zOf3 sgn a2 b2 c2 q)) 2‖ ≤ 2 * eb ∧
    ‖((m9_zOf3 sgn a1 b1 c1 p - m9_zOf3 sgn a1 b1 c1 q) -
       (m9_zOf3 sgn a2 b2 c2 p - m9_zOf3 sgn a2 b2 c2 q)) 3‖ ≤ 2 * ec := by
  have hsgn_abs : ‖(sgn : ℂ)‖ = 1 := by
    rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;> norm_num
  have h0e : (0 : ℝ) ≤ ea := (norm_nonneg _).trans ha
  have h0eb : (0 : ℝ) ≤ eb := (norm_nonneg _).trans hb
  have h0ec : (0 : ℝ) ≤ ec := (norm_nonneg _).trans hc
  fin_cases p <;> fin_cases q <;>
    simp only [Pi.sub_apply, m9_zOf3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals refine ⟨by simp, ?_, ?_, ?_⟩
  all_goals first
    | (rw [show (a1 - a1) - (a2 - a2) = 0 by ring, norm_zero]; linarith)
    | (rw [show (a1 - -a1) - (a2 - -a2) = 2 * (a1 - a2) by ring, norm_mul, Complex.norm_ofNat];
        linarith)
    | (rw [show (-a1 - a1) - (-a2 - a2) = -2 * (a1 - a2) by ring, norm_mul, norm_neg,
      Complex.norm_ofNat]; linarith)
    | (rw [show (-a1 - -a1) - (-a2 - -a2) = 0 by ring, norm_zero]; linarith)
    | (rw [show (b1 - b1) - (b2 - b2) = 0 by ring, norm_zero]; linarith)
    | (rw [show (b1 - -b1) - (b2 - -b2) = 2 * (b1 - b2) by ring, norm_mul, Complex.norm_ofNat];
        linarith)
    | (rw [show (-b1 - b1) - (-b2 - b2) = -2 * (b1 - b2) by ring, norm_mul, norm_neg,
      Complex.norm_ofNat]; linarith)
    | (rw [show (-b1 - -b1) - (-b2 - -b2) = 0 by ring, norm_zero]; linarith)
    | (rw [show ((sgn : ℂ) * c1 - (sgn : ℂ) * c1) - ((sgn : ℂ) * c2 - (sgn : ℂ) * c2) = 0 by ring,
      norm_zero]; linarith)
    | (rw [show (-(sgn : ℂ) * c1 - -(sgn : ℂ) * c1) - (-(sgn : ℂ) * c2 - -(sgn : ℂ) * c2) = 0 by
      ring, norm_zero]; linarith)
    | (rw [show ((sgn : ℂ) * c1 - -(sgn : ℂ) * c1) - ((sgn : ℂ) * c2 - -(sgn : ℂ) * c2) = 2 *
      (sgn : ℂ) * (c1 - c2) by ring,
           norm_mul, norm_mul, Complex.norm_ofNat, hsgn_abs]; linarith)
    | (rw [show (-(sgn : ℂ) * c1 - (sgn : ℂ) * c1) - (-(sgn : ℂ) * c2 - (sgn : ℂ) * c2) = -2 *
      (sgn : ℂ) * (c1 - c2) by ring,
           norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, hsgn_abs]; linarith)

private lemma m9_checkCorners_at (c : M9CertZ) (ph : ZQ2) (ey : ZV4)
    (h : m9_checkCorners c ph ey = true) (j : Fin 3) :
    (let dx_lo := qsubR c.x0 c.uc.1
     let dx_hi := qsubR c.x1 c.uc.1
     let dy_lo := qsubR c.y0 c.uc.2
     let dy_hi := qsubR c.y1 c.uc.2
     let dc := m9_zDiffZ c c.sa c.sb c.sc j
     let ddc := m9_zDiffZ c c.da c.db c.dc j
     let yb := imNegZR (lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR ph dc))
     let vx := imNegZR (lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR ph ddc))
     let vy := imNegZR (lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR (zqMulR ((0, 1), (1,
       1)) ph) ddc))
     let chkCorner (dx dy : ZQ) : Bool :=
       let y0 := qaddR yb.1 (qaddR (qmulR dx vx.1) (qmulR dy vy.1))
       let y1 := qaddR yb.2.1 (qaddR (qmulR dx vx.2.1) (qmulR dy vy.2.1))
       let y2 := qaddR yb.2.2.1 (qaddR (qmulR dx vx.2.2.1) (qmulR dy vy.2.2.1))
       let y3 := qaddR yb.2.2.2 (qaddR (qmulR dx vx.2.2.2) (qmulR dy vy.2.2.2))
       let sp := qaddR (qsq (qaddR (qabs y1) ey.2.1))
         (qaddR (qsq (qaddR (qabs y2) ey.2.2.1)) (qsq (qaddR (qabs y3) ey.2.2.2)))
       qlt ey.1 y0 && qlt sp (qsq (qsubR y0 ey.1))
     chkCorner dx_lo dy_lo = true ∧ chkCorner dx_lo dy_hi = true ∧
     chkCorner dx_hi dy_lo = true ∧ chkCorner dx_hi dy_hi = true) := by
  unfold m9_checkCorners at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h01, h2⟩
  rcases Bool.and_eq_true_iff.mp h01 with ⟨h0, h1⟩
  match j with
  | 0 =>
    rcases Bool.and_eq_true_iff.mp h0 with ⟨ha, hd⟩
    rcases Bool.and_eq_true_iff.mp ha with ⟨hb, hc⟩
    rcases Bool.and_eq_true_iff.mp hb with ⟨h00, h01'⟩
    exact ⟨h00, h01', hc, hd⟩
  | 1 =>
    rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, hd⟩
    rcases Bool.and_eq_true_iff.mp ha with ⟨hb, hc⟩
    rcases Bool.and_eq_true_iff.mp hb with ⟨h00, h01'⟩
    exact ⟨h00, h01', hc, hd⟩
  | 2 =>
    rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hd⟩
    rcases Bool.and_eq_true_iff.mp ha with ⟨hb, hc⟩
    rcases Bool.and_eq_true_iff.mp hb with ⟨h00, h01'⟩
    exact ⟨h00, h01', hc, hd⟩

private lemma m9_inv_gammaD_eq (C_sl : SL2C) (perm : Equiv.Perm (Fin 4))
    {sgn : ℝ} (hsgn : sgn ^ 2 = 1) (sa_ex sb_ex sc_ex u : ℂ)
    (ha_sq : sa_ex ^ 2 = (-Complex.exp (m9_poly u) -
      -Complex.exp (m9_poly (m9_omega * u)) - -Complex.exp (m9_poly (m9_omega ^ 2 * u))) / 8)
    (hb_sq : sb_ex ^ 2 = (-Complex.exp (m9_poly (m9_omega ^ 2 * u)) -
      -Complex.exp (m9_poly u) - -Complex.exp (m9_poly (m9_omega * u))) / 8)
    (hc_sq : sc_ex ^ 2 = (-Complex.exp (m9_poly (m9_omega * u)) -
      -Complex.exp (m9_poly u) - -Complex.exp (m9_poly (m9_omega ^ 2 * u))) / 8)
    (t : ℝ) :
    invariantMap4 (fun i => m7_Lleft C_sl.1
      (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) •
        m9_zOf3 sgn sa_ex sb_ex sc_ex (perm i))) =
    permInv4 perm (m9_gammaD (s1Phase4 t) u) := by
  let z_base := m9_zOf3 sgn sa_ex sb_ex sc_ex
  let e_h := Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I)
  have hlor : (fun i => m7_Lleft C_sl.1 (e_h • z_base (perm i))) =
      spinorPhi (C_sl, 1) • ((e_h • z_base) ∘ perm) := by
    ext i μ; rw [← m7_spinorPhi_left_smul C_sl]; rfl
  rw [hlor, invariantMap4_lorentz_invariant, invariantMap4_perm]
  have hsq : ∀ ζ : Fin 4 → ℂ, complexMinkowskiSq (e_h • ζ) = e_h ^ 2 * complexMinkowskiSq ζ := by
    intro ζ; simp [complexMinkowskiSq_explicit]; ring
  have heh2 : e_h ^ 2 = Complex.exp ((t : ℂ) * Complex.I) := by
    dsimp [e_h]; rw [sq, ← Complex.exp_add]; apply congrArg Complex.exp; push_cast; ring
  have hinv_base : invariantMap4 (e_h • z_base) = m9_gammaD (s1Phase4 t) u := by
    have hb0 := m9_invariantMap4_zOf3 hsgn ha_sq hb_sq hc_sq
    ext k
    have hk : invariantMap4 (e_h • z_base) k = e_h ^ 2 * invariantMap4 z_base k := by
      rcases m7_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [invariantMap4, Pi.smul_apply, ← smul_sub]; exact hsq _
    rw [hk, heh2, hb0]
    dsimp [m9_gammaD, s1Phase4]
    split_ifs <;> ring
  rw [hinv_base]

set_option maxHeartbeats 600000 in
private lemma m9_box_phase_mem_FT4 {c : M9CertZ} (pd : M9PosData c)
    (hsgn_pm : c.sgn = 1 ∨ c.sgn = -1)
    {ph_q : ZQ2} {eps_ph : ZQ} {ey : ZV4}
    (hph_p : zq2Pos ph_q) (heps_p : qpos eps_ph = true) (heps_nn : 0 ≤ zqValR eps_ph)
    (hey0 : qpos ey.1 = true) (hey1 : qpos ey.2.1 = true)
    (hey2 : qpos ey.2.2.1 = true) (hey3 : qpos ey.2.2.2 = true)
    (hey0_nn : 0 ≤ zqValR ey.1) (hey1_nn : 0 ≤ zqValR ey.2.1)
    (hey2_nn : 0 ≤ zqValR ey.2.2.1) (hey3_nn : 0 ≤ zqValR ey.2.2.2)
    (hc_A : m9_checkA c = true) (hc_err : m9_checkErrY c eps_ph ey = true)
    (hc_cor : m9_checkCorners c ph_q ey = true)
    {u : ℂ} (hx0 : zqValR c.x0 ≤ u.re) (hx1 : u.re ≤ zqValR c.x1)
    (hy0 : zqValR c.y0 ≤ u.im) (hy1 : u.im ≤ zqValR c.y1)
    (_hdet : (!![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]).det = 1)
    {a_ex b_ex c_ex : ℂ}
    (ha_err : ‖a_ex - (zqValC c.sa + zqValC c.da * (u - zqValC c.uc))‖ ≤ zqValR c.ea)
    (hb_err : ‖b_ex - (zqValC c.sb + zqValC c.db * (u - zqValC c.uc))‖ ≤ zqValR c.eb)
    (hc_err_v : ‖c_ex - (zqValC c.sc + zqValC c.dc * (u - zqValC c.uc))‖ ≤ zqValR c.ec)
    (hr_bd : ‖u - zqValC c.uc‖ ≤ zqValR c.r_q)
    {ph : ℂ} (hph_norm : ‖ph‖ = 1) (hph_err : ‖ph - zqValC ph_q‖ ≤ zqValR eps_ph) :
    let Cmat : Matrix (Fin 2) (Fin 2) ℂ := !![zqValC c.c00, zqValC c.c01;
    zqValC c.c10, zqValC c.c11]
    (fun i => m7_Lleft Cmat
      (ph • m9_zOf3 (c.sgn : ℝ) a_ex b_ex c_ex (m9_perm24Equiv c.permIdx i))) ∈
      forward_tube_n 4 := by
  intro Cmat i hi
  let j : Fin 3 := ⟨i.val, by omega⟩
  let A : Fin 4 → Fin 4 → ℝ := fun r k => zqValR (m9_aCol c r k)
  have hA_spec : ∀ k r : Fin 4,
      qpos (m9_aCol c r k) = true ∧ 0 ≤ A r k ∧
      m7_imNeg (m7_Lleft Cmat (Pi.single k (1 : ℂ))) r ^ 2 +
      m7_imNeg (m7_Lleft Cmat (Complex.I • Pi.single k (1 : ℂ))) r ^ 2 ≤ A r k ^ 2 := by
    let e0 : ZQ4 := (((1, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)))
    let e1 : ZQ4 := (((0, 1), (0, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)))
    let e2 : ZQ4 := (((0, 1), (0, 1)), ((0, 1), (0, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 1)))
    let e3 : ZQ4 := (((0, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)), ((1, 1), (0, 1)))
    let colFn : Fin 4 → ZQ4 := ![e0, e1, e2, e3]
    let rowVal : ZQ4 → Fin 4 → ZQ
      | v, 0 => v.1.2 | v, 1 => v.2.1.2 | v, 2 => v.2.2.1.2 | v, 3 => v.2.2.2.2
    have h01p : qpos (0, 1) = true := by decide
    have hc01 : zqValR (0, 1) = 0 := by simp [zqValR]
    have hi2p : zq2Pos ((0, 1), (1, 1)) := ⟨by decide, by decide⟩
    have hiv : zqValC ((0, 1), (1, 1)) = Complex.I := by simp [zqValC, zqValR]
    have hcol_pos : ∀ k : Fin 4, zq4Pos (colFn k) := by
      intro k; fin_cases k <;> exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
        ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    have hcol_val : ∀ k : Fin 4, zq4ValC (colFn k) = Pi.single k (1 : ℂ) := by
      intro k
      fin_cases k <;> ext μ <;> fin_cases μ <;> simp [colFn, e0, e1, e2, e3, zq4ValC, zqValC,
        zqValR]
    have hrow_sq : ∀ (v : ZQ4) (hv : zq4Pos v) (r : Fin 4),
        qpos (rowVal v r) = true ∧
        zqValR (rowVal v r) ^ 2 = (zv4ValR (imNegZR v) r) ^ 2 := by
      intro v hv r
      fin_cases r
      · refine ⟨hv.1.2, ?_⟩
        simp [rowVal, imNegZR, zv4ValR, qneg_spec]
      · refine ⟨hv.2.1.2, ?_⟩
        simp [rowVal, imNegZR, zv4ValR, qneg_spec]
      · refine ⟨hv.2.2.1.2, ?_⟩
        simp [rowVal, imNegZR, zv4ValR, qneg_spec]
      · refine ⟨hv.2.2.2.2, ?_⟩
        simp [rowVal, imNegZR, zv4ValR, qneg_spec]
    have hEntry : ∀ (k r : Fin 4),
        (let a_rk := m9_aCol c r k
         let vr := lLeftZR c.c00 c.c01 c.c10 c.c11 (colFn k)
         let vi := lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR ((0, 1), (1, 1)) (colFn k))
         qpos a_rk && qle (0, 1) a_rk &&
         qle (qaddR (qsq (rowVal vr r)) (qsq (rowVal vi r))) (qsq a_rk)) = true →
        qpos (m9_aCol c r k) = true ∧ 0 ≤ A r k ∧
        m7_imNeg (m7_Lleft Cmat (Pi.single k (1 : ℂ))) r ^ 2 +
        m7_imNeg (m7_Lleft Cmat (Complex.I • Pi.single k (1 : ℂ))) r ^ 2 ≤ A r k ^ 2 := by
      intro k r hE
      dsimp only at hE
      simp only [Bool.and_eq_true, and_assoc] at hE
      rcases hE with ⟨ha_pos, ha_nn, hsq⟩
      refine ⟨ha_pos, by simpa [A, hc01] using qle_spec h01p ha_pos ha_nn, ?_⟩
      let vr := lLeftZR c.c00 c.c01 c.c10 c.c11 (colFn k)
      let vi := lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR ((0, 1), (1, 1)) (colFn k))
      have hvr_p := lLeftZR_pos c.c00 c.c01 c.c10 c.c11 (colFn k)
        pd.hc00 pd.hc01 pd.hc10 pd.hc11 (hcol_pos k)
      have hvi_p := lLeftZR_pos c.c00 c.c01 c.c10 c.c11 (zq4MulPhR ((0, 1), (1, 1)) (colFn k))
        pd.hc00 pd.hc01 pd.hc10 pd.hc11 (zq4MulPhR_pos hi2p (hcol_pos k))
      have hr1 := hrow_sq vr hvr_p r
      have hi1 := hrow_sq vi hvi_p r
      have hleR := qle_spec (qaddR_pos (qsq_pos hr1.1) (qsq_pos hi1.1)) (qsq_pos ha_pos) hsq
      rw [qaddR_spec (qsq_pos hr1.1) (qsq_pos hi1.1), qsq_spec, qsq_spec, qsq_spec,
        hr1.2, hi1.2] at hleR
      have him_r := congr_fun (imNegZR_lLeftZR_eq c.c00 c.c01 c.c10 c.c11 (colFn k)
        pd.hc00 pd.hc01 pd.hc10 pd.hc11 (hcol_pos k)) r
      have him_i := congr_fun (imNegZR_lLeftZR_eq c.c00 c.c01 c.c10 c.c11
        (zq4MulPhR ((0, 1), (1, 1)) (colFn k)) pd.hc00 pd.hc01 pd.hc10 pd.hc11
        (zq4MulPhR_pos hi2p (hcol_pos k))) r
      rw [hcol_val k] at him_r
      rw [zq4MulPhR_val hi2p (hcol_pos k), hiv, hcol_val k] at him_i
      dsimp only [vr, vi] at hleR
      rw [him_r, him_i] at hleR
      exact hleR
    have hsplit4 : ∀ a b c d : Bool, (a && b && c && d) = true →
        a = true ∧ b = true ∧ c = true ∧ d = true := by
      intro a b c d h
      simp only [Bool.and_eq_true, and_assoc] at h
      exact h
    dsimp only [m9_checkA] at hc_A
    obtain ⟨hC0, hC1, hC2, hC3⟩ := hsplit4 _ _ _ _ hc_A
    obtain ⟨h00, h01, h02, h03⟩ := hsplit4 _ _ _ _ hC0
    obtain ⟨h10, h11, h12, h13⟩ := hsplit4 _ _ _ _ hC1
    obtain ⟨h20, h21, h22, h23⟩ := hsplit4 _ _ _ _ hC2
    obtain ⟨h30, h31, h32, h33⟩ := hsplit4 _ _ _ _ hC3
    intro k r
    fin_cases k <;> fin_cases r
    · exact hEntry 0 0 h00
    · exact hEntry 0 1 h01
    · exact hEntry 0 2 h02
    · exact hEntry 0 3 h03
    · exact hEntry 1 0 h10
    · exact hEntry 1 1 h11
    · exact hEntry 1 2 h12
    · exact hEntry 1 3 h13
    · exact hEntry 2 0 h20
    · exact hEntry 2 1 h21
    · exact hEntry 2 2 h22
    · exact hEntry 2 3 h23
    · exact hEntry 3 0 h30
    · exact hEntry 3 1 h31
    · exact hEntry 3 2 h32
    · exact hEntry 3 3 h33
  let d : ℂ := u - zqValC c.uc
  let dx : ℝ := u.re - zqValR c.uc.1
  let dy : ℝ := u.im - zqValR c.uc.2
  have hd_eq : d = ((dx : ℝ) : ℂ) + ((dy : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [d, dx, dy, zqValC]
  let p0 := m9_perm24Equiv c.permIdx ⟨j.val, by omega⟩
  let p1 := m9_perm24Equiv c.permIdx ⟨j.val + 1, by omega⟩
  let a_lin := zqValC c.sa + zqValC c.da * d
  let b_lin := zqValC c.sb + zqValC c.db * d
  let c_lin := zqValC c.sc + zqValC c.dc * d
  let v_ex := m9_zOf3 (c.sgn : ℝ) a_ex b_ex c_ex p0 - m9_zOf3 (c.sgn : ℝ) a_ex b_ex c_ex p1
  let v_lin := m9_zOf3 (c.sgn : ℝ) a_lin b_lin c_lin p0 - m9_zOf3 (c.sgn : ℝ) a_lin b_lin c_lin p1
  let v_b := zq4ValC (m9_zDiffZ c c.sa c.sb c.sc j)
  let v_d := zq4ValC (m9_zDiffZ c c.da c.db c.dc j)
  have hv_lin_eq : v_lin = v_b + d • v_d := by
    dsimp [v_lin, v_b, v_d, p0, p1]
    rw [m9_zDiffZ_val c pd.hsa pd.hsb pd.hsc hsgn_pm j,
      m9_zDiffZ_val c pd.hda pd.hdb pd.hdc hsgn_pm j]
    generalize m9_perm24Equiv c.permIdx ⟨j.val, by omega⟩ = q0
    generalize m9_perm24Equiv c.permIdx ⟨j.val + 1, by omega⟩ = q1
    ext μ
    fin_cases q0 <;> fin_cases q1 <;> fin_cases μ <;>
      simp [m9_zOf3, a_lin, b_lin, c_lin] <;> ring
  have hmaxL1_bd : ∀ comp : Fin 4, ‖v_lin comp‖ ≤ zqValR (m9_maxL1 c comp) := by
    have hcomp_v : ∀ (comp : Fin 4) (jj : Fin 3),
        ‖zq4ValC (m9_zDiffZ c c.sa c.sb c.sc jj) comp‖ +
        zqValR c.r_q * ‖zq4ValC (m9_zDiffZ c c.da c.db c.dc jj) comp‖ ≤
        zqValR (qaddR (zqL1R (match comp with
          | 0 => (m9_zDiffZ c c.sa c.sb c.sc jj).1
          | 1 => (m9_zDiffZ c c.sa c.sb c.sc jj).2.1
          | 2 => (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.1
          | 3 => (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.2))
          (qmulR c.r_q (zqL1R (match comp with
          | 0 => (m9_zDiffZ c c.da c.db c.dc jj).1
          | 1 => (m9_zDiffZ c c.da c.db c.dc jj).2.1
          | 2 => (m9_zDiffZ c c.da c.db c.dc jj).2.2.1
          | 3 => (m9_zDiffZ c c.da c.db c.dc jj).2.2.2)))) := by
      intro comp jj
      have hzb := m9_zDiffZ_pos c pd.hsa pd.hsb pd.hsc jj
      have hzd := m9_zDiffZ_pos c pd.hda pd.hdb pd.hdc jj
      rcases m7_fin4_cases comp with rfl | rfl | rfl | rfl
      · rw [qaddR_spec (zqL1R_pos hzb.1) (qmulR_pos pd.hr_q (zqL1R_pos hzd.1)),
          qmulR_spec pd.hr_q (zqL1R_pos hzd.1), zqL1R_spec hzb.1, zqL1R_spec hzd.1]
        have h1 : ‖zq4ValC (m9_zDiffZ c c.sa c.sb c.sc jj) 0‖ ≤
            |(zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).1).re| +
            |(zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).1).im| := by
          simpa [zq4ValC] using zqL1_norm_le (z := zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).1)
        have h2 : ‖zq4ValC (m9_zDiffZ c c.da c.db c.dc jj) 0‖ ≤
            |(zqValC (m9_zDiffZ c c.da c.db c.dc jj).1).re| +
            |(zqValC (m9_zDiffZ c c.da c.db c.dc jj).1).im| := by
          simpa [zq4ValC] using zqL1_norm_le (z := zqValC (m9_zDiffZ c c.da c.db c.dc jj).1)
        nlinarith [pd.hr_q_pos]
      · rw [qaddR_spec (zqL1R_pos hzb.2.1) (qmulR_pos pd.hr_q (zqL1R_pos hzd.2.1)),
          qmulR_spec pd.hr_q (zqL1R_pos hzd.2.1), zqL1R_spec hzb.2.1, zqL1R_spec hzd.2.1]
        have h1 : ‖zq4ValC (m9_zDiffZ c c.sa c.sb c.sc jj) 1‖ ≤
            |(zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).2.1).re| +
            |(zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).2.1).im| := by
          simpa [zq4ValC] using zqL1_norm_le (z := zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).2.1)
        have h2 : ‖zq4ValC (m9_zDiffZ c c.da c.db c.dc jj) 1‖ ≤
            |(zqValC (m9_zDiffZ c c.da c.db c.dc jj).2.1).re| +
            |(zqValC (m9_zDiffZ c c.da c.db c.dc jj).2.1).im| := by
          simpa [zq4ValC] using zqL1_norm_le (z := zqValC (m9_zDiffZ c c.da c.db c.dc jj).2.1)
        nlinarith [pd.hr_q_pos]
      · rw [qaddR_spec (zqL1R_pos hzb.2.2.1) (qmulR_pos pd.hr_q (zqL1R_pos hzd.2.2.1)),
          qmulR_spec pd.hr_q (zqL1R_pos hzd.2.2.1), zqL1R_spec hzb.2.2.1, zqL1R_spec hzd.2.2.1]
        have h1 : ‖zq4ValC (m9_zDiffZ c c.sa c.sb c.sc jj) 2‖ ≤
            |(zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.1).re| +
            |(zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.1).im| := by
          simpa [zq4ValC] using zqL1_norm_le (z := zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.1)
        have h2 : ‖zq4ValC (m9_zDiffZ c c.da c.db c.dc jj) 2‖ ≤
            |(zqValC (m9_zDiffZ c c.da c.db c.dc jj).2.2.1).re| +
            |(zqValC (m9_zDiffZ c c.da c.db c.dc jj).2.2.1).im| := by
          simpa [zq4ValC] using zqL1_norm_le (z := zqValC (m9_zDiffZ c c.da c.db c.dc jj).2.2.1)
        nlinarith [pd.hr_q_pos]
      · rw [qaddR_spec (zqL1R_pos hzb.2.2.2) (qmulR_pos pd.hr_q (zqL1R_pos hzd.2.2.2)),
          qmulR_spec pd.hr_q (zqL1R_pos hzd.2.2.2), zqL1R_spec hzb.2.2.2, zqL1R_spec hzd.2.2.2]
        have h1 : ‖zq4ValC (m9_zDiffZ c c.sa c.sb c.sc jj) 3‖ ≤
            |(zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.2).re| +
            |(zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.2).im| := by
          simpa [zq4ValC] using zqL1_norm_le (z := zqValC (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.2)
        have h2 : ‖zq4ValC (m9_zDiffZ c c.da c.db c.dc jj) 3‖ ≤
            |(zqValC (m9_zDiffZ c c.da c.db c.dc jj).2.2.2).re| +
            |(zqValC (m9_zDiffZ c c.da c.db c.dc jj).2.2.2).im| := by
          simpa [zq4ValC] using zqL1_norm_le (z := zqValC (m9_zDiffZ c c.da c.db c.dc jj).2.2.2)
        nlinarith [pd.hr_q_pos]
    have ht_p : ∀ (comp : Fin 4) (jj : Fin 3), qpos (qaddR (zqL1R (match comp with
          | 0 => (m9_zDiffZ c c.sa c.sb c.sc jj).1
          | 1 => (m9_zDiffZ c c.sa c.sb c.sc jj).2.1
          | 2 => (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.1
          | 3 => (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.2))
          (qmulR c.r_q (zqL1R (match comp with
          | 0 => (m9_zDiffZ c c.da c.db c.dc jj).1
          | 1 => (m9_zDiffZ c c.da c.db c.dc jj).2.1
          | 2 => (m9_zDiffZ c c.da c.db c.dc jj).2.2.1
          | 3 => (m9_zDiffZ c c.da c.db c.dc jj).2.2.2)))) = true := fun comp jj => by
      have hzb := m9_zDiffZ_pos c pd.hsa pd.hsb pd.hsc jj
      have hzd := m9_zDiffZ_pos c pd.hda pd.hdb pd.hdc jj
      rcases m7_fin4_cases comp with rfl | rfl | rfl | rfl
      · exact qaddR_pos (zqL1R_pos hzb.1) (qmulR_pos pd.hr_q (zqL1R_pos hzd.1))
      · exact qaddR_pos (zqL1R_pos hzb.2.1) (qmulR_pos pd.hr_q (zqL1R_pos hzd.2.1))
      · exact qaddR_pos (zqL1R_pos hzb.2.2.1) (qmulR_pos pd.hr_q (zqL1R_pos hzd.2.2.1))
      · exact qaddR_pos (zqL1R_pos hzb.2.2.2) (qmulR_pos pd.hr_q (zqL1R_pos hzd.2.2.2))
    intro comp
    have htri : ‖v_lin comp‖ ≤ ‖v_b comp‖ + zqValR c.r_q * ‖v_d comp‖ := by
      rw [hv_lin_eq]
      calc ‖(v_b + d • v_d) comp‖ ≤ ‖v_b comp‖ + ‖d * v_d comp‖ := norm_add_le _ _
        _ = ‖v_b comp‖ + ‖d‖ * ‖v_d comp‖ := by rw [norm_mul]
        _ ≤ ‖v_b comp‖ + zqValR c.r_q * ‖v_d comp‖ := by
            nlinarith [norm_nonneg (v_d comp)]
    have hj_bd := htri.trans (hcomp_v comp j)
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by
      match j with | 0 => left; rfl | 1 => right; left; rfl | 2 => right; right; rfl
    rcases m7_fin4_cases comp with rfl | rfl | rfl | rfl
    · have h0 := ht_p 0 0; have h1 := ht_p 0 1; have h2 := ht_p 0 2
      dsimp only [m9_maxL1]; dsimp only at h0 h1 h2 hj_bd
      rw [qmax_spec h0 (qmax_pos h1 h2), qmax_spec h1 h2]
      rcases hj_cases with hj0 | hj1 | hj2
      · rw [hj0] at hj_bd; exact hj_bd.trans (le_max_left _ _)
      · rw [hj1] at hj_bd; exact hj_bd.trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [hj2] at hj_bd; exact hj_bd.trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h0 := ht_p 1 0; have h1 := ht_p 1 1; have h2 := ht_p 1 2
      dsimp only [m9_maxL1]; dsimp only at h0 h1 h2 hj_bd
      rw [qmax_spec h0 (qmax_pos h1 h2), qmax_spec h1 h2]
      rcases hj_cases with hj0 | hj1 | hj2
      · rw [hj0] at hj_bd; exact hj_bd.trans (le_max_left _ _)
      · rw [hj1] at hj_bd; exact hj_bd.trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [hj2] at hj_bd; exact hj_bd.trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h0 := ht_p 2 0; have h1 := ht_p 2 1; have h2 := ht_p 2 2
      dsimp only [m9_maxL1]; dsimp only at h0 h1 h2 hj_bd
      rw [qmax_spec h0 (qmax_pos h1 h2), qmax_spec h1 h2]
      rcases hj_cases with hj0 | hj1 | hj2
      · rw [hj0] at hj_bd; exact hj_bd.trans (le_max_left _ _)
      · rw [hj1] at hj_bd; exact hj_bd.trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [hj2] at hj_bd; exact hj_bd.trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h0 := ht_p 3 0; have h1 := ht_p 3 1; have h2 := ht_p 3 2
      dsimp only [m9_maxL1]; dsimp only at h0 h1 h2 hj_bd
      rw [qmax_spec h0 (qmax_pos h1 h2), qmax_spec h1 h2]
      rcases hj_cases with hj0 | hj1 | hj2
      · rw [hj0] at hj_bd; exact hj_bd.trans (le_max_left _ _)
      · rw [hj1] at hj_bd; exact hj_bd.trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [hj2] at hj_bd; exact hj_bd.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcomp_err : ∀ μ : Fin 4,
      ‖(ph • v_ex - zqValC ph_q • v_lin) μ‖ ≤
      match μ with
      | 0 => 0
      | 1 => 2 * zqValR c.ea + zqValR eps_ph * zqValR (m9_maxL1 c 1)
      | 2 => 2 * zqValR c.eb + zqValR eps_ph * zqValR (m9_maxL1 c 2)
      | 3 => 2 * zqValR c.ec + zqValR eps_ph * zqValR (m9_maxL1 c 3) := by
    have hsplit : ph • v_ex - zqValC ph_q • v_lin =
        ph • (v_ex - v_lin) + (ph - zqValC ph_q) • v_lin := by
      ext μ; simp; ring
    have hdiff := m9_zOf3_diff_coord_bound pd.hsgn ha_err hb_err hc_err_v p0 p1
    intro μ
    rw [hsplit]
    have h1 : ‖(ph • (v_ex - v_lin) + (ph - zqValC ph_q) • v_lin) μ‖ ≤
        ‖ph‖ * ‖(v_ex - v_lin) μ‖ + ‖ph - zqValC ph_q‖ * ‖v_lin μ‖ := by
      calc ‖ph * (v_ex - v_lin) μ + (ph - zqValC ph_q) * v_lin μ‖
          ≤ ‖ph * (v_ex - v_lin) μ‖ + ‖(ph - zqValC ph_q) * v_lin μ‖ := norm_add_le _ _
        _ = ‖ph‖ * ‖(v_ex - v_lin) μ‖ + ‖ph - zqValC ph_q‖ * ‖v_lin μ‖ := by
            rw [norm_mul, norm_mul]
    rw [hph_norm, one_mul] at h1
    rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl
    · have h0 : ‖(v_ex - v_lin) 0‖ = 0 := hdiff.1
      have h0l : ‖v_lin 0‖ = 0 := by
        dsimp [v_lin]; generalize p0 = q0; generalize p1 = q1
        fin_cases q0 <;> fin_cases q1 <;> simp [m9_zOf3]
      rw [h0, h0l, mul_zero, add_zero] at h1
      exact h1
    · exact h1.trans (add_le_add hdiff.2.1 (mul_le_mul hph_err (hmaxL1_bd 1) (norm_nonneg _)
        heps_nn))
    · exact h1.trans (add_le_add hdiff.2.2.1 (mul_le_mul hph_err (hmaxL1_bd 2) (norm_nonneg _)
        heps_nn))
    · exact h1.trans (add_le_add hdiff.2.2.2 (mul_le_mul hph_err (hmaxL1_bd 3) (norm_nonneg _)
        heps_nn))
  have hm9_maxL1_p : ∀ comp : Fin 4, qpos (m9_maxL1 c comp) = true := fun comp => by
    have ht_p : ∀ jj : Fin 3, qpos (qaddR (zqL1R (match comp with
          | 0 => (m9_zDiffZ c c.sa c.sb c.sc jj).1
          | 1 => (m9_zDiffZ c c.sa c.sb c.sc jj).2.1
          | 2 => (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.1
          | 3 => (m9_zDiffZ c c.sa c.sb c.sc jj).2.2.2))
          (qmulR c.r_q (zqL1R (match comp with
          | 0 => (m9_zDiffZ c c.da c.db c.dc jj).1
          | 1 => (m9_zDiffZ c c.da c.db c.dc jj).2.1
          | 2 => (m9_zDiffZ c c.da c.db c.dc jj).2.2.1
          | 3 => (m9_zDiffZ c c.da c.db c.dc jj).2.2.2)))) = true := fun jj => by
      have hzb := m9_zDiffZ_pos c pd.hsa pd.hsb pd.hsc jj
      have hzd := m9_zDiffZ_pos c pd.hda pd.hdb pd.hdc jj
      fin_cases comp
      · exact qaddR_pos (zqL1R_pos hzb.1) (qmulR_pos pd.hr_q (zqL1R_pos hzd.1))
      · exact qaddR_pos (zqL1R_pos hzb.2.1) (qmulR_pos pd.hr_q (zqL1R_pos hzd.2.1))
      · exact qaddR_pos (zqL1R_pos hzb.2.2.1) (qmulR_pos pd.hr_q (zqL1R_pos hzd.2.2.1))
      · exact qaddR_pos (zqL1R_pos hzb.2.2.2) (qmulR_pos pd.hr_q (zqL1R_pos hzd.2.2.2))
    exact qmax_pos (ht_p 0) (qmax_pos (ht_p 1) (ht_p 2))
  dsimp only [m9_checkErrY] at hc_err
  simp only [Bool.and_eq_true, and_assoc] at hc_err
  rcases hc_err with ⟨hrow0, hrow1, hrow2, hrow3⟩
  let d0Z : ZQ := (0, 1)
  let d1Z : ZQ := qaddR (qmulR (2, 1) c.ea) (qmulR eps_ph (m9_maxL1 c 1))
  let d2Z : ZQ := qaddR (qmulR (2, 1) c.eb) (qmulR eps_ph (m9_maxL1 c 2))
  let d3Z : ZQ := qaddR (qmulR (2, 1) c.ec) (qmulR eps_ph (m9_maxL1 c 3))
  have hd0_p : qpos d0Z = true := by decide
  have hd1_p : qpos d1Z = true :=
    qaddR_pos (qmulR_pos (by decide) pd.hea) (qmulR_pos heps_p (hm9_maxL1_p 1))
  have hd2_p : qpos d2Z = true :=
    qaddR_pos (qmulR_pos (by decide) pd.heb) (qmulR_pos heps_p (hm9_maxL1_p 2))
  have hd3_p : qpos d3Z = true :=
    qaddR_pos (qmulR_pos (by decide) pd.hec) (qmulR_pos heps_p (hm9_maxL1_p 3))
  let rowBZ := fun r : Fin 4 => qaddR (qmulR (m9_aCol c r 0) d0Z)
    (qaddR (qmulR (m9_aCol c r 1) d1Z) (qaddR (qmulR (m9_aCol c r 2) d2Z) (qmulR (m9_aCol c r 3)
      d3Z)))
  have hrowB_p : ∀ r : Fin 4, qpos (rowBZ r) = true := fun r =>
    qaddR_pos (qmulR_pos (hA_spec 0 r).1 hd0_p)
      (qaddR_pos (qmulR_pos (hA_spec 1 r).1 hd1_p)
        (qaddR_pos (qmulR_pos (hA_spec 2 r).1 hd2_p) (qmulR_pos (hA_spec 3 r).1 hd3_p)))
  have hrowB_v : ∀ r : Fin 4, zqValR (rowBZ r) =
      A r 0 * 0 + A r 1 * (2 * zqValR c.ea + zqValR eps_ph * zqValR (m9_maxL1 c 1)) +
      A r 2 * (2 * zqValR c.eb + zqValR eps_ph * zqValR (m9_maxL1 c 2)) +
      A r 3 * (2 * zqValR c.ec + zqValR eps_ph * zqValR (m9_maxL1 c 3)) := fun r => by
    dsimp [rowBZ, A, d0Z, d1Z, d2Z, d3Z]
    rw [qaddR_spec (qmulR_pos (hA_spec 0 r).1 hd0_p)
          (qaddR_pos (qmulR_pos (hA_spec 1 r).1 hd1_p)
            (qaddR_pos (qmulR_pos (hA_spec 2 r).1 hd2_p) (qmulR_pos (hA_spec 3 r).1 hd3_p))),
      qaddR_spec (qmulR_pos (hA_spec 1 r).1 hd1_p)
        (qaddR_pos (qmulR_pos (hA_spec 2 r).1 hd2_p) (qmulR_pos (hA_spec 3 r).1 hd3_p)),
      qaddR_spec (qmulR_pos (hA_spec 2 r).1 hd2_p) (qmulR_pos (hA_spec 3 r).1 hd3_p),
      qmulR_spec (hA_spec 0 r).1 hd0_p, qmulR_spec (hA_spec 1 r).1 hd1_p,
      qmulR_spec (hA_spec 2 r).1 hd2_p, qmulR_spec (hA_spec 3 r).1 hd3_p,
      qaddR_spec (qmulR_pos (by decide) pd.hea) (qmulR_pos heps_p (hm9_maxL1_p 1)),
      qaddR_spec (qmulR_pos (by decide) pd.heb) (qmulR_pos heps_p (hm9_maxL1_p 2)),
      qaddR_spec (qmulR_pos (by decide) pd.hec) (qmulR_pos heps_p (hm9_maxL1_p 3)),
      qmulR_spec (by decide) pd.hea, qmulR_spec (by decide) pd.heb, qmulR_spec (by decide) pd.hec,
      qmulR_spec heps_p (hm9_maxL1_p 1), qmulR_spec heps_p (hm9_maxL1_p 2),
        qmulR_spec heps_p (hm9_maxL1_p 3)]
    simp [zqValR]; ring
  have hey_row_bd : ∀ r : Fin 4, zqValR (rowBZ r) ≤ zv4ValR ey r := by
    intro r
    fin_cases r
    · exact qle_spec (hrowB_p 0) hey0 hrow0
    · exact qle_spec (hrowB_p 1) hey1 hrow1
    · exact qle_spec (hrowB_p 2) hey2 hrow2
    · exact qle_spec (hrowB_p 3) hey3 hrow3
  let y_exact := m7_imNeg (m7_Lleft Cmat (ph • v_ex))
  let y_lin := m7_imNeg (m7_Lleft Cmat (zqValC ph_q • v_lin))
  have hy_err : ∀ r : Fin 4, |y_exact r - y_lin r| ≤ zv4ValR ey r := by
    intro r
    have hsub : y_exact r - y_lin r =
        m7_imNeg (m7_Lleft Cmat (ph • v_ex - zqValC ph_q • v_lin)) r := by
      dsimp [y_exact, y_lin]
      change (m7_imNeg (m7_Lleft Cmat (ph • v_ex)) -
        m7_imNeg (m7_Lleft Cmat (zqValC ph_q • v_lin))) r = _
      rw [← m7_imNeg_sub, ← m7_Lleft_sub]
    rw [hsub]
    have hvec := m7_imNeg_Lleft_vec_bound Cmat A (fun ν μ => (hA_spec μ ν).2.1)
      (fun ν μ => (hA_spec μ ν).2.2) (ph • v_ex - zqValC ph_q • v_lin) r
    simp only [Fin.sum_univ_four] at hvec
    have hm0 := mul_le_mul_of_nonneg_left (hcomp_err 0) (hA_spec 0 r).2.1
    have hm1 := mul_le_mul_of_nonneg_left (hcomp_err 1) (hA_spec 1 r).2.1
    have hm2 := mul_le_mul_of_nonneg_left (hcomp_err 2) (hA_spec 2 r).2.1
    have hm3 := mul_le_mul_of_nonneg_left (hcomp_err 3) (hA_spec 3 r).2.1
    have hrB := hrowB_v r
    have hle := hey_row_bd r
    linarith
  have hi2p : zq2Pos ((0, 1), (1, 1)) := ⟨by decide, by decide⟩
  have hiv : zqValC ((0, 1), (1, 1)) = Complex.I := by simp [zqValC, zqValR]
  let dcZ := m9_zDiffZ c c.sa c.sb c.sc j
  let ddcZ := m9_zDiffZ c c.da c.db c.dc j
  have hdc_p := m9_zDiffZ_pos c pd.hsa pd.hsb pd.hsc j
  have hddc_p := m9_zDiffZ_pos c pd.hda pd.hdb pd.hdc j
  let ybZ := imNegZR (lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR ph_q dcZ))
  let vxZ := imNegZR (lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR ph_q ddcZ))
  let vyZ := imNegZR (lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR (zqMulR ((0, 1), (1,
    1)) ph_q) ddcZ))
  have hyb_val : zv4ValR ybZ = m7_imNeg (m7_Lleft Cmat (zqValC ph_q • v_b)) := by
    dsimp [ybZ]
    rw [imNegZR_lLeftZR_eq c.c00 c.c01 c.c10 c.c11 _ pd.hc00 pd.hc01 pd.hc10 pd.hc11
        (zq4MulPhR_pos hph_p hdc_p),
      zq4MulPhR_val hph_p hdc_p]
  have hvx_val : zv4ValR vxZ = m7_imNeg (m7_Lleft Cmat (zqValC ph_q • v_d)) := by
    dsimp [vxZ]
    rw [imNegZR_lLeftZR_eq c.c00 c.c01 c.c10 c.c11 _ pd.hc00 pd.hc01 pd.hc10 pd.hc11
        (zq4MulPhR_pos hph_p hddc_p),
      zq4MulPhR_val hph_p hddc_p]
  have hvy_val : zv4ValR vyZ = m7_imNeg (m7_Lleft Cmat ((Complex.I * zqValC ph_q) • v_d)) := by
    dsimp [vyZ]
    rw [imNegZR_lLeftZR_eq c.c00 c.c01 c.c10 c.c11 _ pd.hc00 pd.hc01 pd.hc10 pd.hc11
        (zq4MulPhR_pos (zqMulR_pos hi2p hph_p) hddc_p),
      zq4MulPhR_val (zqMulR_pos hi2p hph_p) hddc_p, zqMulR_val hi2p hph_p, hiv]
  have hy_lin_eq : y_lin = zv4ValR ybZ + dx • zv4ValR vxZ + dy • zv4ValR vyZ := by
    rw [hyb_val, hvx_val, hvy_val]
    have hsm : zqValC ph_q • v_lin = zqValC ph_q • v_b +
        ((dx : ℝ) : ℂ) • (zqValC ph_q • v_d) +
        ((dy : ℝ) : ℂ) • ((Complex.I * zqValC ph_q) • v_d) := by
      rw [hv_lin_eq, smul_add, hd_eq]
      ext μ; simp; ring
    have hL : m7_Lleft Cmat (zqValC ph_q • v_lin) = m7_Lleft Cmat (zqValC ph_q • v_b) +
        ((dx : ℝ) : ℂ) • m7_Lleft Cmat (zqValC ph_q • v_d) +
        ((dy : ℝ) : ℂ) • m7_Lleft Cmat ((Complex.I * zqValC ph_q) • v_d) := by
      rw [hsm, m7_Lleft_add, m7_Lleft_add]
      rw [show m7_Lleft Cmat (((dx : ℝ) : ℂ) • (zqValC ph_q • v_d)) =
            ((dx : ℝ) : ℂ) • m7_Lleft Cmat (zqValC ph_q • v_d) from m7_Lleft_smul _ _ _]
      rw [show m7_Lleft Cmat (((dy : ℝ) : ℂ) • ((Complex.I * zqValC ph_q) • v_d)) =
            ((dy : ℝ) : ℂ) • m7_Lleft Cmat ((Complex.I *
              zqValC ph_q) • v_d) from m7_Lleft_smul _ _ _]
    dsimp [y_lin]
    rw [hL, m7_imNeg_add, m7_imNeg_add, m7_imNeg_real_smul, m7_imNeg_real_smul]
  have hyb_p := lLeftZR_pos c.c00 c.c01 c.c10 c.c11 _ pd.hc00 pd.hc01 pd.hc10 pd.hc11
    (zq4MulPhR_pos hph_p hdc_p)
  have hvx_p := lLeftZR_pos c.c00 c.c01 c.c10 c.c11 _ pd.hc00 pd.hc01 pd.hc10 pd.hc11
    (zq4MulPhR_pos hph_p hddc_p)
  have hvy_p := lLeftZR_pos c.c00 c.c01 c.c10 c.c11 _ pd.hc00 pd.hc01 pd.hc10 pd.hc11
    (zq4MulPhR_pos (zqMulR_pos hi2p hph_p) hddc_p)
  have hzv_pos : ∀ z : ZQ4, zq4Pos z →
      qpos (imNegZR z).1 = true ∧ qpos (imNegZR z).2.1 = true ∧
      qpos (imNegZR z).2.2.1 = true ∧ qpos (imNegZR z).2.2.2 = true := fun z hz =>
    ⟨qneg_pos hz.1.2, qneg_pos hz.2.1.2, qneg_pos hz.2.2.1.2, qneg_pos hz.2.2.2.2⟩
  have hyb_zp := hzv_pos _ hyb_p
  have hvx_zp := hzv_pos _ hvx_p
  have hvy_zp := hzv_pos _ hvy_p
  have hcor_cone : ∀ {dxZ dyZ : ZQ}, qpos dxZ = true → qpos dyZ = true →
      (let y0 := qaddR ybZ.1 (qaddR (qmulR dxZ vxZ.1) (qmulR dyZ vyZ.1))
       let y1 := qaddR ybZ.2.1 (qaddR (qmulR dxZ vxZ.2.1) (qmulR dyZ vyZ.2.1))
       let y2 := qaddR ybZ.2.2.1 (qaddR (qmulR dxZ vxZ.2.2.1) (qmulR dyZ vyZ.2.2.1))
       let y3 := qaddR ybZ.2.2.2 (qaddR (qmulR dxZ vxZ.2.2.2) (qmulR dyZ vyZ.2.2.2))
       let sp := qaddR (qsq (qaddR (qabs y1) ey.2.1))
         (qaddR (qsq (qaddR (qabs y2) ey.2.2.1)) (qsq (qaddR (qabs y3) ey.2.2.2)))
       qlt ey.1 y0 && qlt sp (qsq (qsubR y0 ey.1))) = true →
      m7_PerturbedCone (zv4ValR ey)
        (zv4ValR ybZ + zqValR dxZ • zv4ValR vxZ + zqValR dyZ • zv4ValR vyZ) := by
    intro dxZ dyZ hdxp hdyp hchk
    dsimp only at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hy0_chk, hsp_chk⟩
    have hy0_p := qaddR_pos hyb_zp.1 (qaddR_pos (qmulR_pos hdxp hvx_zp.1) (qmulR_pos hdyp hvy_zp.1))
    have hy1_p :=
      qaddR_pos hyb_zp.2.1 (qaddR_pos (qmulR_pos hdxp hvx_zp.2.1) (qmulR_pos hdyp hvy_zp.2.1))
    have hy2_p :=
      qaddR_pos hyb_zp.2.2.1 (qaddR_pos (qmulR_pos hdxp hvx_zp.2.2.1) (qmulR_pos hdyp hvy_zp.2.2.1))
    have hy3_p :=
      qaddR_pos hyb_zp.2.2.2 (qaddR_pos (qmulR_pos hdxp hvx_zp.2.2.2) (qmulR_pos hdyp hvy_zp.2.2.2))
    have hy0_v : zqValR (qaddR ybZ.1 (qaddR (qmulR dxZ vxZ.1) (qmulR dyZ vyZ.1))) =
        (zv4ValR ybZ + zqValR dxZ • zv4ValR vxZ + zqValR dyZ • zv4ValR vyZ) 0 := by
      rw [qaddR_spec hyb_zp.1 (qaddR_pos (qmulR_pos hdxp hvx_zp.1) (qmulR_pos hdyp hvy_zp.1)),
        qaddR_spec (qmulR_pos hdxp hvx_zp.1) (qmulR_pos hdyp hvy_zp.1),
        qmulR_spec hdxp hvx_zp.1, qmulR_spec hdyp hvy_zp.1]
      simp [zv4ValR]; ring
    have hy1_v : zqValR (qaddR ybZ.2.1 (qaddR (qmulR dxZ vxZ.2.1) (qmulR dyZ vyZ.2.1))) =
        (zv4ValR ybZ + zqValR dxZ • zv4ValR vxZ + zqValR dyZ • zv4ValR vyZ) 1 := by
      rw [qaddR_spec hyb_zp.2.1 (qaddR_pos (qmulR_pos hdxp hvx_zp.2.1) (qmulR_pos hdyp hvy_zp.2.1)),
        qaddR_spec (qmulR_pos hdxp hvx_zp.2.1) (qmulR_pos hdyp hvy_zp.2.1),
        qmulR_spec hdxp hvx_zp.2.1, qmulR_spec hdyp hvy_zp.2.1]
      simp [zv4ValR]; ring
    have hy2_v : zqValR (qaddR ybZ.2.2.1 (qaddR (qmulR dxZ vxZ.2.2.1) (qmulR dyZ vyZ.2.2.1))) =
        (zv4ValR ybZ + zqValR dxZ • zv4ValR vxZ + zqValR dyZ • zv4ValR vyZ) 2 := by
      rw [qaddR_spec hyb_zp.2.2.1 (qaddR_pos (qmulR_pos hdxp hvx_zp.2.2.1) (qmulR_pos hdyp
        hvy_zp.2.2.1)),
        qaddR_spec (qmulR_pos hdxp hvx_zp.2.2.1) (qmulR_pos hdyp hvy_zp.2.2.1),
        qmulR_spec hdxp hvx_zp.2.2.1, qmulR_spec hdyp hvy_zp.2.2.1]
      simp [zv4ValR]; ring
    have hy3_v : zqValR (qaddR ybZ.2.2.2 (qaddR (qmulR dxZ vxZ.2.2.2) (qmulR dyZ vyZ.2.2.2))) =
        (zv4ValR ybZ + zqValR dxZ • zv4ValR vxZ + zqValR dyZ • zv4ValR vyZ) 3 := by
      rw [qaddR_spec hyb_zp.2.2.2 (qaddR_pos (qmulR_pos hdxp hvx_zp.2.2.2) (qmulR_pos hdyp
        hvy_zp.2.2.2)),
        qaddR_spec (qmulR_pos hdxp hvx_zp.2.2.2) (qmulR_pos hdyp hvy_zp.2.2.2),
        qmulR_spec hdxp hvx_zp.2.2.2, qmulR_spec hdyp hvy_zp.2.2.2]
      simp [zv4ValR]; ring
    have hsp_p := qaddR_pos (qsq_pos (qaddR_pos (qabs_pos hy1_p) hey1))
      (qaddR_pos (qsq_pos (qaddR_pos (qabs_pos hy2_p) hey2))
        (qsq_pos (qaddR_pos (qabs_pos hy3_p) hey3)))
    have hlt0 := qlt_spec hey0 hy0_p hy0_chk
    have hlt_sp := qlt_spec hsp_p (qsq_pos (qsubR_pos hy0_p hey0)) hsp_chk
    rw [hy0_v] at hlt0
    rw [qaddR_spec (qsq_pos (qaddR_pos (qabs_pos hy1_p) hey1))
        (qaddR_pos (qsq_pos (qaddR_pos (qabs_pos hy2_p) hey2))
          (qsq_pos (qaddR_pos (qabs_pos hy3_p) hey3))),
      qaddR_spec (qsq_pos (qaddR_pos (qabs_pos hy2_p) hey2))
        (qsq_pos (qaddR_pos (qabs_pos hy3_p) hey3)),
      qsq_spec, qsq_spec, qsq_spec, qsq_spec,
      qaddR_spec (qabs_pos hy1_p) hey1, qaddR_spec (qabs_pos hy2_p) hey2,
      qaddR_spec (qabs_pos hy3_p) hey3, qsubR_spec hy0_p hey0,
      qabs_spec hy1_p, qabs_spec hy2_p, qabs_spec hy3_p,
      hy0_v, hy1_v, hy2_v, hy3_v] at hlt_sp
    exact ⟨by simpa [zv4ValR] using hlt0, by simpa [zv4ValR, ← add_assoc] using hlt_sp⟩
  let dx_lo := qsubR c.x0 c.uc.1
  let dx_hi := qsubR c.x1 c.uc.1
  let dy_lo := qsubR c.y0 c.uc.2
  let dy_hi := qsubR c.y1 c.uc.2
  have hdx_lo_p : qpos dx_lo = true := qsubR_pos pd.hx0 pd.huc.1
  have hdx_hi_p : qpos dx_hi = true := qsubR_pos pd.hx1 pd.huc.1
  have hdy_lo_p : qpos dy_lo = true := qsubR_pos pd.hy0 pd.huc.2
  have hdy_hi_p : qpos dy_hi = true := qsubR_pos pd.hy1 pd.huc.2
  have hdx1 : zqValR dx_lo ≤ dx := by dsimp [dx_lo, dx]; rw [qsubR_spec pd.hx0 pd.huc.1]; linarith
  have hdx2 : dx ≤ zqValR dx_hi := by dsimp [dx_hi, dx]; rw [qsubR_spec pd.hx1 pd.huc.1]; linarith
  have hdy1 : zqValR dy_lo ≤ dy := by dsimp [dy_lo, dy]; rw [qsubR_spec pd.hy0 pd.huc.2]; linarith
  have hdy2 : dy ≤ zqValR dy_hi := by dsimp [dy_hi, dy]; rw [qsubR_spec pd.hy1 pd.huc.2]; linarith
  obtain ⟨hc00_b, hc01_b, hc10_b, hc11_b⟩ := m9_checkCorners_at c ph_q ey hc_cor j
  have hc00_chk := hcor_cone hdx_lo_p hdy_lo_p hc00_b
  have hc01_chk := hcor_cone hdx_lo_p hdy_hi_p hc01_b
  have hc10_chk := hcor_cone hdx_hi_p hdy_lo_p hc10_b
  have hc11_chk := hcor_cone hdx_hi_p hdy_hi_p hc11_b
  have hey_nn : ∀ μ : Fin 4, 0 ≤ zv4ValR ey μ := fun μ => by
    fin_cases μ <;> dsimp only [zv4ValR] <;> assumption
  have herr_exact : ∀ μ : Fin 4,
      |y_exact μ - (zv4ValR ybZ + dx • zv4ValR vxZ + dy • zv4ValR vyZ) μ| ≤ zv4ValR ey μ := by
    intro μ; rw [← hy_lin_eq]; exact hy_err μ
  have hflc := m7_box_corner_cone hey_nn hdx1 hdx2 hdy1 hdy2
    hc00_chk hc01_chk hc10_chk hc11_chk herr_exact
  have heq_goal : (fun μ => -((m7_Lleft Cmat (ph • m9_zOf3 (c.sgn : ℝ) a_ex b_ex c_ex
        (m9_perm24Equiv c.permIdx i)) -
      m7_Lleft Cmat (ph • m9_zOf3 (c.sgn : ℝ) a_ex b_ex c_ex
        (m9_perm24Equiv c.permIdx ⟨i.val + 1, hi⟩))) μ).im) = y_exact := by
    ext μ
    dsimp [y_exact, v_ex, p0, p1, j]
    rw [smul_sub, m7_Lleft_sub]
    rfl
  change (fun μ => -((m7_Lleft Cmat
      (ph • m9_zOf3 (c.sgn : ℝ) a_ex b_ex c_ex (m9_perm24Equiv c.permIdx i)) -
    m7_Lleft Cmat
      (ph • m9_zOf3 (c.sgn : ℝ) a_ex b_ex c_ex (m9_perm24Equiv c.permIdx ⟨i.val + 1, hi⟩))) μ).im) ∈
    forward_light_cone
  rw [heq_goal]
  exact hflc

lemma m9_box_cert_sound (c : M9CertZ)
    {phLo_Z : ZQ2} {epsLo_Z : ZQ} {phHi_Z : ZQ2} {epsHi_Z : ZQ} {checkHi : Bool}
    (hc : M9CertOK c phLo_Z epsLo_Z phHi_Z epsHi_Z checkHi)
    (hphLo_p : zq2Pos phLo_Z) (hepsLo_p : qpos epsLo_Z = true) (hepsLo_nn : 0 ≤ zqValR epsLo_Z)
    (hphHi_p : zq2Pos phHi_Z) (hepsHi_p : qpos epsHi_Z = true) (hepsHi_nn : 0 ≤ zqValR epsHi_Z)
    {tLo tHi : ℝ}
    (hphLo_approx : ‖Complex.exp (((tLo / 2 : ℝ) : ℂ) * Complex.I) - zqValC phLo_Z‖ ≤
      zqValR epsLo_Z)
    (hphHi_approx : checkHi = true →
      ‖Complex.exp (((tHi / 2 : ℝ) : ℂ) * Complex.I) - zqValC phHi_Z‖ ≤ zqValR epsHi_Z)
    (hLt : tLo < tHi) (hSpan : tHi - tLo < Real.pi)
    (u : ℂ) (hx0 : zqValR c.x0 ≤ u.re) (hx1 : u.re ≤ zqValR c.x1)
    (hy0 : zqValR c.y0 ≤ u.im) (hy1 : u.im ≤ zqValR c.y1) :
    m9_gammaD (s1Phase4 tLo) u ∈ invariantPermutedTube4 ∧
    (checkHi = true → ∀ t ∈ Set.Icc tLo tHi,
      m9_gammaD (s1Phase4 t) u ∈ invariantPermutedTube4) := by
  rcases hc with ⟨hc_pos, hc_alg, hc_A, hc_err0, hc_cor0, hc_hi⟩
  have pd := m9_checkPos_data hc_pos
  have hsgn_pm : c.sgn = 1 ∨ c.sgn = -1 := by
    have : (c.sgn : ℝ) ^ 2 = 1 := pd.hsgn
    have hc1 : ((c.sgn : ℝ) - 1) * ((c.sgn : ℝ) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hc1 with h | h
    · left; exact_mod_cast sub_eq_zero.mp h
    · right; exact_mod_cast eq_neg_of_add_eq_zero_left h
  dsimp only [m9_checkAlg] at hc_alg
  simp only [Bool.and_eq_true, and_assoc] at hc_alg
  rcases hc_alg with ⟨
    hr_sq_le, hmu_le, hdu1_le, hdu2_le, hdet_chk, hmdpb_raw_chk, hmdpc_raw_chk,
    hExpA, hExpB, hExpC, hewsum_chk, hSqrtA, hSqrtB, hSqrtC⟩
  have h01p : qpos (0, 1) = true := by decide
  have h11p : qpos (1, 1) = true := by decide
  have h18p : qpos (1, 8) = true := by decide
  have hc01 : zqValR (0, 1) = 0 := by simp [zqValR]
  have hc11 : zqValR (1, 1) = 1 := by simp [zqValR]
  have heps_w_p : qpos m9_eps_omega_Z = true := by decide
  have heps_w_nn : 0 ≤ zqValR m9_eps_omega_Z := by simp [m9_eps_omega_Z, zqValR]
  have hwQ_p : zq2Pos m9_omega_Q := ⟨by decide, by decide⟩
  have hw2Q_p : zq2Pos m9_omega2_Q := ⟨by decide, by decide⟩
  let d : ℂ := u - zqValC c.uc
  have hr_bd : ‖d‖ ≤ zqValR c.r_q := by
    let dx0 := qabs (qsubR c.x0 c.uc.1)
    let dx1 := qabs (qsubR c.x1 c.uc.1)
    let dy0 := qabs (qsubR c.y0 c.uc.2)
    let dy1 := qabs (qsubR c.y1 c.uc.2)
    let dx_abs := qmax dx0 dx1
    let dy_abs := qmax dy0 dy1
    have hdx0_p : qpos dx0 = true := qabs_pos (qsubR_pos pd.hx0 pd.huc.1)
    have hdx1_p : qpos dx1 = true := qabs_pos (qsubR_pos pd.hx1 pd.huc.1)
    have hdy0_p : qpos dy0 = true := qabs_pos (qsubR_pos pd.hy0 pd.huc.2)
    have hdy1_p : qpos dy1 = true := qabs_pos (qsubR_pos pd.hy1 pd.huc.2)
    have hdx_p : qpos dx_abs = true := qmax_pos hdx0_p hdx1_p
    have hdy_p : qpos dy_abs = true := qmax_pos hdy0_p hdy1_p
    have hle := qle_spec (qaddR_pos (qsq_pos hdx_p) (qsq_pos hdy_p)) (qsq_pos pd.hr_q) hr_sq_le
    have hdx_v : zqValR dx_abs = max |zqValR c.x0 - zqValR c.uc.1| |zqValR c.x1 -
      zqValR c.uc.1| := by
      dsimp [dx_abs, dx0, dx1]
      rw [qmax_spec hdx0_p hdx1_p, qabs_spec (qsubR_pos pd.hx0 pd.huc.1),
        qabs_spec (qsubR_pos pd.hx1 pd.huc.1), qsubR_spec pd.hx0 pd.huc.1,
          qsubR_spec pd.hx1 pd.huc.1]
    have hdy_v : zqValR dy_abs = max |zqValR c.y0 - zqValR c.uc.2| |zqValR c.y1 -
      zqValR c.uc.2| := by
      dsimp [dy_abs, dy0, dy1]
      rw [qmax_spec hdy0_p hdy1_p, qabs_spec (qsubR_pos pd.hy0 pd.huc.2),
        qabs_spec (qsubR_pos pd.hy1 pd.huc.2), qsubR_spec pd.hy0 pd.huc.2,
          qsubR_spec pd.hy1 pd.huc.2]
    rw [qaddR_spec (qsq_pos hdx_p) (qsq_pos hdy_p), qsq_spec, qsq_spec, qsq_spec, hdx_v,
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
      nlinarith only [hxsq, hysq, hle]
    nlinarith only [norm_nonneg d, pd.hr_q_pos, hnsq]
  have hC_det : (!![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]).det = 1 := by
    have hsub_p := zqSubR_pos (zqMulR_pos pd.hc00 pd.hc11) (zqMulR_pos pd.hc01 pd.hc10)
    dsimp [zqEq] at hdet_chk
    rw [Bool.and_eq_true] at hdet_chk
    have hvalC : zqValC (zqSubR (zqMulR c.c00 c.c11) (zqMulR c.c01 c.c10)) = 1 := by
      apply Complex.ext
      · rw [zqValC_re, qeq_spec hsub_p.1 h11p hdet_chk.1, Complex.one_re, hc11]
      · rw [zqValC_im, qeq_spec hsub_p.2 h01p hdet_chk.2, Complex.one_im, hc01]
    rw [zqSubR_val (zqMulR_pos pd.hc00 pd.hc11) (zqMulR_pos pd.hc01 pd.hc10),
      zqMulR_val pd.hc00 pd.hc11, zqMulR_val pd.hc01 pd.hc10] at hvalC
    rw [Matrix.det_fin_two]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hvalC
  have huc_norm : ‖zqValC c.uc‖ ≤ zqValR c.m_u :=
    m9_norm_sq_le_of_zqNormSqR pd.huc pd.hm_u pd.hm_u_pos.le hmu_le
  have hdu1_bd : ‖m9_omega * zqValC c.uc - zqValC c.u1‖ ≤
      zqValR m9_eps_omega_Z * zqValR c.m_u + zqValR c.du1 := by
    have h1 := m9_norm_sq_le_of_zqNormSqR
      (zqSubR_pos (zqMulR_pos hwQ_p pd.huc) pd.hu1) pd.hdu1 pd.hdu1_nn hdu1_le
    rw [zqSubR_val (zqMulR_pos hwQ_p pd.huc) pd.hu1, zqMulR_val hwQ_p pd.huc] at h1
    have hsp : m9_omega * zqValC c.uc - zqValC c.u1 =
        (m9_omega - zqValC m9_omega_Q) * zqValC c.uc +
        (zqValC m9_omega_Q * zqValC c.uc - zqValC c.u1) := by ring
    rw [hsp]
    calc ‖(m9_omega - zqValC m9_omega_Q) * zqValC c.uc +
            (zqValC m9_omega_Q * zqValC c.uc - zqValC c.u1)‖
        ≤ ‖m9_omega - zqValC m9_omega_Q‖ * ‖zqValC c.uc‖ +
          ‖zqValC m9_omega_Q * zqValC c.uc - zqValC c.u1‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ zqValR m9_eps_omega_Z * zqValR c.m_u + zqValR c.du1 :=
          add_le_add (mul_le_mul m9_omega_approx huc_norm (norm_nonneg _) heps_w_nn) h1
  have hdu2_bd : ‖m9_omega ^ 2 * zqValC c.uc - zqValC c.u2‖ ≤
      zqValR m9_eps_omega_Z * zqValR c.m_u + zqValR c.du2 := by
    have h1 := m9_norm_sq_le_of_zqNormSqR
      (zqSubR_pos (zqMulR_pos hw2Q_p pd.huc) pd.hu2) pd.hdu2 pd.hdu2_nn hdu2_le
    rw [zqSubR_val (zqMulR_pos hw2Q_p pd.huc) pd.hu2, zqMulR_val hw2Q_p pd.huc] at h1
    have hsp : m9_omega ^ 2 * zqValC c.uc - zqValC c.u2 =
        (m9_omega ^ 2 - zqValC m9_omega2_Q) * zqValC c.uc +
        (zqValC m9_omega2_Q * zqValC c.uc - zqValC c.u2) := by ring
    rw [hsp]
    calc ‖(m9_omega ^ 2 - zqValC m9_omega2_Q) * zqValC c.uc +
            (zqValC m9_omega2_Q * zqValC c.uc - zqValC c.u2)‖
        ≤ ‖m9_omega ^ 2 - zqValC m9_omega2_Q‖ * ‖zqValC c.uc‖ +
          ‖zqValC m9_omega2_Q * zqValC c.uc - zqValC c.u2‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ zqValR m9_eps_omega_Z * zqValR c.m_u + zqValR c.du2 :=
          add_le_add (mul_le_mul m9_omega2_approx huc_norm (norm_nonneg _) heps_w_nn) h1
  obtain ⟨hpa_p, hdpa_p, hq2a_p, hq3a_p⟩ := m9_poly4Eval_pos pd.huc
  obtain ⟨hpb_p, hdpb_r_p, hq2b_p, hq3b_p⟩ := m9_poly4Eval_pos pd.hu1
  obtain ⟨hpc_p, hdpc_r_p, hq2c_p, hq3c_p⟩ := m9_poly4Eval_pos pd.hu2
  let evA := m9_poly4Eval c.uc
  let evB := m9_poly4Eval c.u1
  let evC := m9_poly4Eval c.u2
  have hwa_err : ‖-Complex.exp (m9_poly u) - (zqValC c.wa + zqValC c.wa * zqValC c.dpa * d)‖ ≤
      zqValR c.ewa := by
    have hpolyA : m9_poly u = zqValC evA.1 + zqValC evA.2.1 * d + zqValC evA.2.2.1 * d ^ 2 +
        zqValC evA.2.2.2 * d ^ 3 + zqValC m9_c4_Z * d ^ 4 := by
      have ht := m9_poly4Eval_taylor pd.huc d
      rwa [show zqValC c.uc + d = u by dsimp [d]; ring] at ht
    exact m9_checkOneExp_sound pd.hr_q pd.hr_q h01p hpa_p hdpa_p hq2a_p hq3a_p
      pd.hpa pd.hdpa pd.he1a pd.he2a pd.he4a pd.hwa
      pd.hdpa_q pd.hddpa_q pd.hm_pa pd.hm_dpa pd.hde1a pd.hm_e1a pd.hde2a pd.hm_e2a
      pd.hde4a pd.hm_e4a pd.hdwa pd.hm_wa pd.hewa
      pd.hr_q_pos.le pd.hr_q_pos.le (by simp [hc01])
      pd.hdpa_q_nn pd.hddpa_q_nn pd.hm_pa_nn pd.hm_dpa_nn pd.hde1a_nn pd.hm_e1a_nn
      pd.hde2a_nn pd.hm_e2a_nn pd.hde4a_nn pd.hm_e4a_nn pd.hdwa_nn pd.hm_wa_nn pd.hewa_nn
      hExpA hr_bd hr_bd hpolyA (by dsimp [evA, m9_poly4Eval]; rw [sub_self, norm_zero, hc01])
  let r1 := qaddR c.r_q (qaddR (qmulR m9_eps_omega_Z c.m_u) c.du1)
  let r2 := qaddR c.r_q (qaddR (qmulR m9_eps_omega_Z c.m_u) c.du2)
  have hr1_p : qpos r1 = true :=
    qaddR_pos pd.hr_q (qaddR_pos (qmulR_pos heps_w_p pd.hm_u) pd.hdu1)
  have hr2_p : qpos r2 = true :=
    qaddR_pos pd.hr_q (qaddR_pos (qmulR_pos heps_w_p pd.hm_u) pd.hdu2)
  have hr1_v : zqValR r1 = zqValR c.r_q + (zqValR m9_eps_omega_Z * zqValR c.m_u + zqValR c.du1) :=
    by
    dsimp [r1]
    rw [qaddR_spec pd.hr_q (qaddR_pos (qmulR_pos heps_w_p pd.hm_u) pd.hdu1),
      qaddR_spec (qmulR_pos heps_w_p pd.hm_u) pd.hdu1, qmulR_spec heps_w_p pd.hm_u]
  have hr2_v : zqValR r2 = zqValR c.r_q + (zqValR m9_eps_omega_Z * zqValR c.m_u + zqValR c.du2) :=
    by
    dsimp [r2]
    rw [qaddR_spec pd.hr_q (qaddR_pos (qmulR_pos heps_w_p pd.hm_u) pd.hdu2),
      qaddR_spec (qmulR_pos heps_w_p pd.hm_u) pd.hdu2, qmulR_spec heps_w_p pd.hm_u]
  have hr1_nn : 0 ≤ zqValR r1 := by
    rw [hr1_v];
    exact add_nonneg pd.hr_q_pos.le (add_nonneg (mul_nonneg heps_w_nn pd.hm_u_pos.le) pd.hdu1_nn)
  have hr2_nn : 0 ≤ zqValR r2 := by
    rw [hr2_v];
    exact add_nonneg pd.hr_q_pos.le (add_nonneg (mul_nonneg heps_w_nn pd.hm_u_pos.le) pd.hdu2_nn)
  let xrot_b := qmulR c.m_dpb_raw (qaddR (qmulR m9_eps_omega_Z (qaddR c.r_q c.m_u)) c.du1)
  let xrot_c := qmulR c.m_dpc_raw (qaddR (qmulR m9_eps_omega_Z (qaddR c.r_q c.m_u)) c.du2)
  have hxrot_b_p : qpos xrot_b = true :=
    qmulR_pos pd.hm_dpb_raw (qaddR_pos (qmulR_pos heps_w_p (qaddR_pos pd.hr_q pd.hm_u)) pd.hdu1)
  have hxrot_c_p : qpos xrot_c = true :=
    qmulR_pos pd.hm_dpc_raw (qaddR_pos (qmulR_pos heps_w_p (qaddR_pos pd.hr_q pd.hm_u)) pd.hdu2)
  have hxrot_b_v : zqValR xrot_b = zqValR c.m_dpb_raw *
      (zqValR m9_eps_omega_Z * (zqValR c.r_q + zqValR c.m_u) + zqValR c.du1) := by
    dsimp [xrot_b]
    rw [qmulR_spec pd.hm_dpb_raw (qaddR_pos (qmulR_pos heps_w_p (qaddR_pos pd.hr_q pd.hm_u))
      pd.hdu1),
      qaddR_spec (qmulR_pos heps_w_p (qaddR_pos pd.hr_q pd.hm_u)) pd.hdu1,
      qmulR_spec heps_w_p (qaddR_pos pd.hr_q pd.hm_u), qaddR_spec pd.hr_q pd.hm_u]
  have hxrot_c_v : zqValR xrot_c = zqValR c.m_dpc_raw *
      (zqValR m9_eps_omega_Z * (zqValR c.r_q + zqValR c.m_u) + zqValR c.du2) := by
    dsimp [xrot_c]
    rw [qmulR_spec pd.hm_dpc_raw (qaddR_pos (qmulR_pos heps_w_p (qaddR_pos pd.hr_q pd.hm_u))
      pd.hdu2),
      qaddR_spec (qmulR_pos heps_w_p (qaddR_pos pd.hr_q pd.hm_u)) pd.hdu2,
      qmulR_spec heps_w_p (qaddR_pos pd.hr_q pd.hm_u), qaddR_spec pd.hr_q pd.hm_u]
  have hxrot_b_nn : 0 ≤ zqValR xrot_b := by
    rw [hxrot_b_v]; exact mul_nonneg pd.hm_dpb_raw_nn
      (add_nonneg (mul_nonneg heps_w_nn (add_nonneg pd.hr_q_pos.le pd.hm_u_pos.le)) pd.hdu1_nn)
  have hxrot_c_nn : 0 ≤ zqValR xrot_c := by
    rw [hxrot_c_v]; exact mul_nonneg pd.hm_dpc_raw_nn
      (add_nonneg (mul_nonneg heps_w_nn (add_nonneg pd.hr_q_pos.le pd.hm_u_pos.le)) pd.hdu2_nn)
  have hwb_err : ‖-Complex.exp (m9_poly (m9_omega * u)) -
      (zqValC c.wb + zqValC c.wb * zqValC c.dpb * d)‖ ≤ zqValR c.ewb := by
    let Δz := m9_omega * u - zqValC c.u1
    have hΔz_sp : Δz = m9_omega * d + (m9_omega * zqValC c.uc - zqValC c.u1) := by
      dsimp [Δz, d]; ring
    have hΔz_bd : ‖Δz‖ ≤ zqValR r1 := by
      rw [hΔz_sp, hr1_v]
      calc ‖m9_omega * d + (m9_omega * zqValC c.uc - zqValC c.u1)‖
          ≤ ‖m9_omega‖ * ‖d‖ + ‖m9_omega * zqValC c.uc - zqValC c.u1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ 1 * zqValR c.r_q + (zqValR m9_eps_omega_Z * zqValR c.m_u + zqValR c.du1) := by
            rw [m9_omega_norm]
            exact add_le_add (by linarith) hdu1_bd
        _ = _ := by ring
    have hpolyB : m9_poly (m9_omega * u) = zqValC evB.1 + zqValC evB.2.1 * Δz +
        zqValC evB.2.2.1 * Δz ^ 2 + zqValC evB.2.2.2 * Δz ^ 3 + zqValC m9_c4_Z * Δz ^ 4 := by
      have ht := m9_poly4Eval_taylor pd.hu1 Δz
      rwa [show zqValC c.u1 + Δz = m9_omega * u by dsimp [Δz]; ring] at ht
    have hdpb_raw_norm :=
      m9_norm_sq_le_of_zqNormSqR hdpb_r_p pd.hm_dpb_raw pd.hm_dpb_raw_nn hmdpb_raw_chk
    have hlin_rot : ‖zqValC evB.2.1 * Δz - zqValC (zqMulR m9_omega_Q evB.2.1) * d‖ ≤
        zqValR xrot_b := by
      rw [zqMulR_val hwQ_p (show zq2Pos evB.2.1 from hdpb_r_p)]
      have hsp : zqValC evB.2.1 * Δz - zqValC m9_omega_Q * zqValC evB.2.1 * d =
          zqValC evB.2.1 * ((m9_omega - zqValC m9_omega_Q) * d +
            (m9_omega * zqValC c.uc - zqValC c.u1)) := by
        dsimp [Δz, d]; ring
      rw [hsp, norm_mul, hxrot_b_v]
      have hin : ‖(m9_omega - zqValC m9_omega_Q) * d + (m9_omega * zqValC c.uc - zqValC c.u1)‖ ≤
          zqValR m9_eps_omega_Z * (zqValR c.r_q + zqValR c.m_u) + zqValR c.du1 := by
        calc ‖(m9_omega - zqValC m9_omega_Q) * d + (m9_omega * zqValC c.uc - zqValC c.u1)‖
            ≤ ‖m9_omega - zqValC m9_omega_Q‖ * ‖d‖ +
              ‖m9_omega * zqValC c.uc - zqValC c.u1‖ := by
              rw [← norm_mul]; exact norm_add_le _ _
          _ ≤ zqValR m9_eps_omega_Z * zqValR c.r_q +
              (zqValR m9_eps_omega_Z * zqValR c.m_u + zqValR c.du1) :=
              add_le_add (mul_le_mul m9_omega_approx hr_bd (norm_nonneg d) heps_w_nn) hdu1_bd
          _ = _ := by ring
      exact mul_le_mul hdpb_raw_norm hin (norm_nonneg _) pd.hm_dpb_raw_nn
    exact m9_checkOneExp_sound pd.hr_q hr1_p hxrot_b_p hpb_p (zqMulR_pos hwQ_p hdpb_r_p)
      hq2b_p hq3b_p pd.hpb pd.hdpb pd.he1b pd.he2b pd.he4b pd.hwb
      pd.hdpb_q pd.hddpb_q pd.hm_pb pd.hm_dpb pd.hde1b pd.hm_e1b pd.hde2b pd.hm_e2b
      pd.hde4b pd.hm_e4b pd.hdwb pd.hm_wb pd.hewb
      pd.hr_q_pos.le hr1_nn hxrot_b_nn
      pd.hdpb_q_nn pd.hddpb_q_nn pd.hm_pb_nn pd.hm_dpb_nn pd.hde1b_nn pd.hm_e1b_nn
      pd.hde2b_nn pd.hm_e2b_nn pd.hde4b_nn pd.hm_e4b_nn pd.hdwb_nn pd.hm_wb_nn pd.hewb_nn
      hExpB hr_bd hΔz_bd hpolyB hlin_rot
  have hwc_err : ‖-Complex.exp (m9_poly (m9_omega ^ 2 * u)) -
      (zqValC c.wc + zqValC c.wc * zqValC c.dpc * d)‖ ≤ zqValR c.ewc := by
    let Δz := m9_omega ^ 2 * u - zqValC c.u2
    have hΔz_sp : Δz = m9_omega ^ 2 * d + (m9_omega ^ 2 * zqValC c.uc - zqValC c.u2) := by
      dsimp [Δz, d]; ring
    have hΔz_bd : ‖Δz‖ ≤ zqValR r2 := by
      rw [hΔz_sp, hr2_v]
      calc ‖m9_omega ^ 2 * d + (m9_omega ^ 2 * zqValC c.uc - zqValC c.u2)‖
          ≤ ‖m9_omega ^ 2‖ * ‖d‖ + ‖m9_omega ^ 2 * zqValC c.uc - zqValC c.u2‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ 1 * zqValR c.r_q + (zqValR m9_eps_omega_Z * zqValR c.m_u + zqValR c.du2) := by
            rw [m9_omega2_norm]
            exact add_le_add (by linarith) hdu2_bd
        _ = _ := by ring
    have hpolyC : m9_poly (m9_omega ^ 2 * u) = zqValC evC.1 + zqValC evC.2.1 * Δz +
        zqValC evC.2.2.1 * Δz ^ 2 + zqValC evC.2.2.2 * Δz ^ 3 + zqValC m9_c4_Z * Δz ^ 4 := by
      have ht := m9_poly4Eval_taylor pd.hu2 Δz
      rwa [show zqValC c.u2 + Δz = m9_omega ^ 2 * u by dsimp [Δz]; ring] at ht
    have hdpc_raw_norm :=
      m9_norm_sq_le_of_zqNormSqR hdpc_r_p pd.hm_dpc_raw pd.hm_dpc_raw_nn hmdpc_raw_chk
    have hlin_rot : ‖zqValC evC.2.1 * Δz - zqValC (zqMulR m9_omega2_Q evC.2.1) * d‖ ≤
        zqValR xrot_c := by
      rw [zqMulR_val hw2Q_p (show zq2Pos evC.2.1 from hdpc_r_p)]
      have hsp : zqValC evC.2.1 * Δz - zqValC m9_omega2_Q * zqValC evC.2.1 * d =
          zqValC evC.2.1 * ((m9_omega ^ 2 - zqValC m9_omega2_Q) * d +
            (m9_omega ^ 2 * zqValC c.uc - zqValC c.u2)) := by
        dsimp [Δz, d]; ring
      rw [hsp, norm_mul, hxrot_c_v]
      have hin : ‖(m9_omega ^ 2 - zqValC m9_omega2_Q) * d +
            (m9_omega ^ 2 * zqValC c.uc - zqValC c.u2)‖ ≤
          zqValR m9_eps_omega_Z * (zqValR c.r_q + zqValR c.m_u) + zqValR c.du2 := by
        calc ‖(m9_omega ^ 2 - zqValC m9_omega2_Q) * d +
              (m9_omega ^ 2 * zqValC c.uc - zqValC c.u2)‖
            ≤ ‖m9_omega ^ 2 - zqValC m9_omega2_Q‖ * ‖d‖ +
              ‖m9_omega ^ 2 * zqValC c.uc - zqValC c.u2‖ := by
              rw [← norm_mul]; exact norm_add_le _ _
          _ ≤ zqValR m9_eps_omega_Z * zqValR c.r_q +
              (zqValR m9_eps_omega_Z * zqValR c.m_u + zqValR c.du2) :=
              add_le_add (mul_le_mul m9_omega2_approx hr_bd (norm_nonneg d) heps_w_nn) hdu2_bd
          _ = _ := by ring
      exact mul_le_mul hdpc_raw_norm hin (norm_nonneg _) pd.hm_dpc_raw_nn
    exact m9_checkOneExp_sound pd.hr_q hr2_p hxrot_c_p hpc_p (zqMulR_pos hw2Q_p hdpc_r_p)
      hq2c_p hq3c_p pd.hpc pd.hdpc pd.he1c pd.he2c pd.he4c pd.hwc
      pd.hdpc_q pd.hddpc_q pd.hm_pc pd.hm_dpc pd.hde1c pd.hm_e1c pd.hde2c pd.hm_e2c
      pd.hde4c pd.hm_e4c pd.hdwc pd.hm_wc pd.hewc
      pd.hr_q_pos.le hr2_nn hxrot_c_nn
      pd.hdpc_q_nn pd.hddpc_q_nn pd.hm_pc_nn pd.hm_dpc_nn pd.hde1c_nn pd.hm_e1c_nn
      pd.hde2c_nn pd.hm_e2c_nn pd.hde4c_nn pd.hm_e4c_nn pd.hdwc_nn pd.hm_wc_nn pd.hewc_nn
      hExpC hr_bd hΔz_bd hpolyC hlin_rot
  let wa_ex := -Complex.exp (m9_poly u)
  let wb_ex := -Complex.exp (m9_poly (m9_omega * u))
  let wc_ex := -Complex.exp (m9_poly (m9_omega ^ 2 * u))
  let sa_ex := m7_mySqrt ((wa_ex - wb_ex - wc_ex) / 8)
  let sb_ex := m7_mySqrt ((wc_ex - wa_ex - wb_ex) / 8)
  let sc_ex := m7_mySqrt ((wb_ex - wa_ex - wc_ex) / 8)
  let dwa := zqMulR c.wa c.dpa
  let dwb := zqMulR c.wb c.dpb
  let dwc := zqMulR c.wc c.dpc
  have hdwa_p := zqMulR_pos pd.hwa pd.hdpa
  have hdwb_p := zqMulR_pos pd.hwb pd.hdpb
  have hdwc_p := zqMulR_pos pd.hwc pd.hdpc
  let sa_q := zqScaleR (1, 8) (zqSubR (zqSubR c.wa c.wb) c.wc)
  let sb_q := zqScaleR (1, 8) (zqSubR (zqSubR c.wc c.wa) c.wb)
  let sc_q := zqScaleR (1, 8) (zqSubR (zqSubR c.wb c.wa) c.wc)
  let ds_num_a := zqScaleR (1, 8) (zqSubR (zqSubR dwa dwb) dwc)
  let ds_num_b := zqScaleR (1, 8) (zqSubR (zqSubR dwc dwa) dwb)
  let ds_num_c := zqScaleR (1, 8) (zqSubR (zqSubR dwb dwa) dwc)
  have hew_sum_R : (zqValR c.ewa + zqValR c.ewb + zqValR c.ewc) / 8 ≤ zqValR c.ew_sum := by
    have hp := qmulR_pos h18p (qaddR_pos pd.hewa (qaddR_pos pd.hewb pd.hewc))
    have hle := qle_spec hp pd.hew_sum hewsum_chk
    rw [qmulR_spec h18p (qaddR_pos pd.hewa (qaddR_pos pd.hewb pd.hewc)),
      qaddR_spec pd.hewa (qaddR_pos pd.hewb pd.hewc), qaddR_spec pd.hewb pd.hewc] at hle
    simp only [zqValR] at hle ⊢; linarith
  have hsa_q_p := zqScaleR_pos h18p (zqSubR_pos (zqSubR_pos pd.hwa pd.hwb) pd.hwc)
  have hsb_q_p := zqScaleR_pos h18p (zqSubR_pos (zqSubR_pos pd.hwc pd.hwa) pd.hwb)
  have hsc_q_p := zqScaleR_pos h18p (zqSubR_pos (zqSubR_pos pd.hwb pd.hwa) pd.hwc)
  have hdsa_n_p := zqScaleR_pos h18p (zqSubR_pos (zqSubR_pos hdwa_p hdwb_p) hdwc_p)
  have hdsb_n_p := zqScaleR_pos h18p (zqSubR_pos (zqSubR_pos hdwc_p hdwa_p) hdwb_p)
  have hdsc_n_p := zqScaleR_pos h18p (zqSubR_pos (zqSubR_pos hdwb_p hdwa_p) hdwc_p)
  have hsa_q_v : zqValC sa_q = (zqValC c.wa - zqValC c.wb - zqValC c.wc) / 8 := by
    dsimp [sa_q]
    rw [zqScaleR_val h18p (zqSubR_pos (zqSubR_pos pd.hwa pd.hwb) pd.hwc),
      zqSubR_val (zqSubR_pos pd.hwa pd.hwb) pd.hwc, zqSubR_val pd.hwa pd.hwb]
    simp [zqValR]; ring
  have hsb_q_v : zqValC sb_q = (zqValC c.wc - zqValC c.wa - zqValC c.wb) / 8 := by
    dsimp [sb_q]
    rw [zqScaleR_val h18p (zqSubR_pos (zqSubR_pos pd.hwc pd.hwa) pd.hwb),
      zqSubR_val (zqSubR_pos pd.hwc pd.hwa) pd.hwb, zqSubR_val pd.hwc pd.hwa]
    simp [zqValR]; ring
  have hsc_q_v : zqValC sc_q = (zqValC c.wb - zqValC c.wa - zqValC c.wc) / 8 := by
    dsimp [sc_q]
    rw [zqScaleR_val h18p (zqSubR_pos (zqSubR_pos pd.hwb pd.hwa) pd.hwc),
      zqSubR_val (zqSubR_pos pd.hwb pd.hwa) pd.hwc, zqSubR_val pd.hwb pd.hwa]
    simp [zqValR]; ring
  have hdsa_v : zqValC ds_num_a =
      (zqValC c.wa * zqValC c.dpa - zqValC c.wb * zqValC c.dpb - zqValC c.wc *
        zqValC c.dpc) / 8 := by
    dsimp [ds_num_a, dwa, dwb, dwc]
    rw [zqScaleR_val h18p (zqSubR_pos (zqSubR_pos hdwa_p hdwb_p) hdwc_p),
      zqSubR_val (zqSubR_pos hdwa_p hdwb_p) hdwc_p,
      zqSubR_val hdwa_p hdwb_p, zqMulR_val pd.hwa pd.hdpa, zqMulR_val pd.hwb pd.hdpb,
      zqMulR_val pd.hwc pd.hdpc]
    simp [zqValR]; ring
  have hdsb_v : zqValC ds_num_b =
      (zqValC c.wc * zqValC c.dpc - zqValC c.wa * zqValC c.dpa - zqValC c.wb *
        zqValC c.dpb) / 8 := by
    dsimp [ds_num_b, dwa, dwb, dwc]
    rw [zqScaleR_val h18p (zqSubR_pos (zqSubR_pos hdwc_p hdwa_p) hdwb_p),
      zqSubR_val (zqSubR_pos hdwc_p hdwa_p) hdwb_p,
      zqSubR_val hdwc_p hdwa_p, zqMulR_val pd.hwa pd.hdpa, zqMulR_val pd.hwb pd.hdpb,
      zqMulR_val pd.hwc pd.hdpc]
    simp [zqValR]; ring
  have hdsc_v : zqValC ds_num_c =
      (zqValC c.wb * zqValC c.dpb - zqValC c.wa * zqValC c.dpa - zqValC c.wc *
        zqValC c.dpc) / 8 := by
    dsimp [ds_num_c, dwa, dwb, dwc]
    rw [zqScaleR_val h18p (zqSubR_pos (zqSubR_pos hdwb_p hdwa_p) hdwc_p),
      zqSubR_val (zqSubR_pos hdwb_p hdwa_p) hdwc_p,
      zqSubR_val hdwb_p hdwa_p, zqMulR_val pd.hwa pd.hdpa, zqMulR_val pd.hwb pd.hdpb,
      zqMulR_val pd.hwc pd.hdpc]
    simp [zqValR]; ring
  have hsa_quad : ‖(wa_ex - wb_ex - wc_ex) / 8 - zqValC sa_q - zqValC ds_num_a * d‖ ≤
    zqValR c.ew_sum := by
    rw [hsa_q_v, hdsa_v]
    have hsp : (wa_ex - wb_ex - wc_ex) / 8 - (zqValC c.wa - zqValC c.wb - zqValC c.wc) / 8 -
        (zqValC c.wa * zqValC c.dpa - zqValC c.wb * zqValC c.dpb - zqValC c.wc *
          zqValC c.dpc) / 8 * d =
        ((wa_ex - (zqValC c.wa + zqValC c.wa * zqValC c.dpa * d)) -
         (wb_ex - (zqValC c.wb + zqValC c.wb * zqValC c.dpb * d)) -
         (wc_ex - (zqValC c.wc + zqValC c.wc * zqValC c.dpc * d))) / 8 := by ring
    rw [hsp, norm_div, show ‖(8 : ℂ)‖ = 8 by rw [Complex.norm_ofNat]]
    have ht1 := norm_sub_le ((wa_ex - (zqValC c.wa + zqValC c.wa * zqValC c.dpa * d)) -
      (wb_ex - (zqValC c.wb + zqValC c.wb * zqValC c.dpb * d)))
      (wc_ex - (zqValC c.wc + zqValC c.wc * zqValC c.dpc * d))
    have ht2 := norm_sub_le (wa_ex - (zqValC c.wa + zqValC c.wa * zqValC c.dpa * d))
      (wb_ex - (zqValC c.wb + zqValC c.wb * zqValC c.dpb * d))
    linarith [ht1, ht2, hwa_err, hwb_err, hwc_err]
  have hsb_quad : ‖(wc_ex - wa_ex - wb_ex) / 8 - zqValC sb_q - zqValC ds_num_b * d‖ ≤
    zqValR c.ew_sum := by
    rw [hsb_q_v, hdsb_v]
    have hsp : (wc_ex - wa_ex - wb_ex) / 8 - (zqValC c.wc - zqValC c.wa - zqValC c.wb) / 8 -
        (zqValC c.wc * zqValC c.dpc - zqValC c.wa * zqValC c.dpa - zqValC c.wb *
          zqValC c.dpb) / 8 * d =
        ((wc_ex - (zqValC c.wc + zqValC c.wc * zqValC c.dpc * d)) -
         (wa_ex - (zqValC c.wa + zqValC c.wa * zqValC c.dpa * d)) -
         (wb_ex - (zqValC c.wb + zqValC c.wb * zqValC c.dpb * d))) / 8 := by ring
    rw [hsp, norm_div, show ‖(8 : ℂ)‖ = 8 by rw [Complex.norm_ofNat]]
    have ht1 := norm_sub_le ((wc_ex - (zqValC c.wc + zqValC c.wc * zqValC c.dpc * d)) -
      (wa_ex - (zqValC c.wa + zqValC c.wa * zqValC c.dpa * d)))
      (wb_ex - (zqValC c.wb + zqValC c.wb * zqValC c.dpb * d))
    have ht2 := norm_sub_le (wc_ex - (zqValC c.wc + zqValC c.wc * zqValC c.dpc * d))
      (wa_ex - (zqValC c.wa + zqValC c.wa * zqValC c.dpa * d))
    linarith [ht1, ht2, hwa_err, hwb_err, hwc_err]
  have hsc_quad : ‖(wb_ex - wa_ex - wc_ex) / 8 - zqValC sc_q - zqValC ds_num_c * d‖ ≤
    zqValR c.ew_sum := by
    rw [hsc_q_v, hdsc_v]
    have hsp : (wb_ex - wa_ex - wc_ex) / 8 - (zqValC c.wb - zqValC c.wa - zqValC c.wc) / 8 -
        (zqValC c.wb * zqValC c.dpb - zqValC c.wa * zqValC c.dpa - zqValC c.wc *
          zqValC c.dpc) / 8 * d =
        ((wb_ex - (zqValC c.wb + zqValC c.wb * zqValC c.dpb * d)) -
         (wa_ex - (zqValC c.wa + zqValC c.wa * zqValC c.dpa * d)) -
         (wc_ex - (zqValC c.wc + zqValC c.wc * zqValC c.dpc * d))) / 8 := by ring
    rw [hsp, norm_div, show ‖(8 : ℂ)‖ = 8 by rw [Complex.norm_ofNat]]
    have ht1 := norm_sub_le ((wb_ex - (zqValC c.wb + zqValC c.wb * zqValC c.dpb * d)) -
      (wa_ex - (zqValC c.wa + zqValC c.wa * zqValC c.dpa * d)))
      (wc_ex - (zqValC c.wc + zqValC c.wc * zqValC c.dpc * d))
    have ht2 := norm_sub_le (wb_ex - (zqValC c.wb + zqValC c.wb * zqValC c.dpb * d))
      (wa_ex - (zqValC c.wa + zqValC c.wa * zqValC c.dpa * d))
    linarith [ht1, ht2, hwa_err, hwb_err, hwc_err]
  have hmds_a_le : ‖zqValC ds_num_a‖ ≤ zqValR c.m_dsa := by
    have hs := hSqrtA
    dsimp only [m9_checkOneSqrt] at hs
    simp only [Bool.and_eq_true, and_assoc] at hs
    exact m9_norm_sq_le_of_zqNormSqR hdsa_n_p pd.hm_dsa pd.hm_dsa_nn hs.1
  have hmds_b_le : ‖zqValC ds_num_b‖ ≤ zqValR c.m_dsb := by
    have hs := hSqrtB
    dsimp only [m9_checkOneSqrt] at hs
    simp only [Bool.and_eq_true, and_assoc] at hs
    exact m9_norm_sq_le_of_zqNormSqR hdsb_n_p pd.hm_dsb pd.hm_dsb_nn hs.1
  have hmds_c_le : ‖zqValC ds_num_c‖ ≤ zqValR c.m_dsc := by
    have hs := hSqrtC
    dsimp only [m9_checkOneSqrt] at hs
    simp only [Bool.and_eq_true, and_assoc] at hs
    exact m9_norm_sq_le_of_zqNormSqR hdsc_n_p pd.hm_dsc pd.hm_dsc_nn hs.1
  have hsa_lin : ‖(wa_ex - wb_ex - wc_ex) / 8 - zqValC sa_q‖ ≤
      zqValR c.m_dsa * zqValR c.r_q + zqValR c.ew_sum := by
    have hsp : (wa_ex - wb_ex - wc_ex) / 8 - zqValC sa_q =
        ((wa_ex - wb_ex - wc_ex) / 8 - zqValC sa_q - zqValC ds_num_a * d) + zqValC ds_num_a * d :=
          by ring
    rw [hsp]
    calc ‖_‖ ≤ ‖(wa_ex - wb_ex - wc_ex) / 8 - zqValC sa_q - zqValC ds_num_a * d‖ +
            ‖zqValC ds_num_a‖ * ‖d‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ zqValR c.ew_sum + zqValR c.m_dsa * zqValR c.r_q :=
          add_le_add hsa_quad (mul_le_mul hmds_a_le hr_bd (norm_nonneg d) pd.hm_dsa_nn)
      _ = _ := add_comm _ _
  have hsb_lin : ‖(wc_ex - wa_ex - wb_ex) / 8 - zqValC sb_q‖ ≤
      zqValR c.m_dsb * zqValR c.r_q + zqValR c.ew_sum := by
    have hsp : (wc_ex - wa_ex - wb_ex) / 8 - zqValC sb_q =
        ((wc_ex - wa_ex - wb_ex) / 8 - zqValC sb_q - zqValC ds_num_b * d) + zqValC ds_num_b * d :=
          by ring
    rw [hsp]
    calc ‖_‖ ≤ ‖(wc_ex - wa_ex - wb_ex) / 8 - zqValC sb_q - zqValC ds_num_b * d‖ +
            ‖zqValC ds_num_b‖ * ‖d‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ zqValR c.ew_sum + zqValR c.m_dsb * zqValR c.r_q :=
          add_le_add hsb_quad (mul_le_mul hmds_b_le hr_bd (norm_nonneg d) pd.hm_dsb_nn)
      _ = _ := add_comm _ _
  have hsc_lin : ‖(wb_ex - wa_ex - wc_ex) / 8 - zqValC sc_q‖ ≤
      zqValR c.m_dsc * zqValR c.r_q + zqValR c.ew_sum := by
    have hsp : (wb_ex - wa_ex - wc_ex) / 8 - zqValC sc_q =
        ((wb_ex - wa_ex - wc_ex) / 8 - zqValC sc_q - zqValC ds_num_c * d) + zqValC ds_num_c * d :=
          by ring
    rw [hsp]
    calc ‖_‖ ≤ ‖(wb_ex - wa_ex - wc_ex) / 8 - zqValC sc_q - zqValC ds_num_c * d‖ +
            ‖zqValC ds_num_c‖ * ‖d‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ zqValR c.ew_sum + zqValR c.m_dsc * zqValR c.r_q :=
          add_le_add hsc_quad (mul_le_mul hmds_c_le hr_bd (norm_nonneg d) pd.hm_dsc_nn)
      _ = _ := add_comm _ _
  obtain ⟨ha_sq, ha_err⟩ := m9_checkOneSqrt_sound pd.hr_q pd.hew_sum hsa_q_p hdsa_n_p pd.hsa pd.hda
    pd.hm_dsa pd.hsa_re pd.hsa_mag pd.hres_a pd.hdda pd.hea
    pd.hr_q_pos pd.hew_sum_nn pd.hm_dsa_nn pd.hsa_re_pos pd.hsa_mag_pos pd.hres_a_nn pd.hdda_nn
    hSqrtA hr_bd hsa_quad hsa_lin
  obtain ⟨hb_sq, hb_err⟩ := m9_checkOneSqrt_sound pd.hr_q pd.hew_sum hsb_q_p hdsb_n_p pd.hsb pd.hdb
    pd.hm_dsb pd.hsb_re pd.hsb_mag pd.hres_b pd.hddb pd.heb
    pd.hr_q_pos pd.hew_sum_nn pd.hm_dsb_nn pd.hsb_re_pos pd.hsb_mag_pos pd.hres_b_nn pd.hddb_nn
    hSqrtB hr_bd hsb_quad hsb_lin
  obtain ⟨hc_sq, hc_err_v⟩ :=
    m9_checkOneSqrt_sound pd.hr_q pd.hew_sum hsc_q_p hdsc_n_p pd.hsc pd.hdc
    pd.hm_dsc pd.hsc_re pd.hsc_mag pd.hres_c pd.hddc pd.hec
    pd.hr_q_pos pd.hew_sum_nn pd.hm_dsc_nn pd.hsc_re_pos pd.hsc_mag_pos pd.hres_c_nn pd.hddc_nn
    hSqrtC hr_bd hsc_quad hsc_lin
  let C_sl : SL2C := ⟨!![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11], hC_det⟩
  have hinv_gammaD : ∀ t : ℝ,
      invariantMap4 (fun i => m7_Lleft C_sl.1
        (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) •
          m9_zOf3 (c.sgn : ℝ) sa_ex sb_ex sc_ex (m9_perm24Equiv c.permIdx i))) =
      permInv4 (m9_perm24Equiv c.permIdx) (m9_gammaD (s1Phase4 t) u) :=
    fun t => m9_inv_gammaD_eq C_sl (m9_perm24Equiv c.permIdx) pd.hsgn sa_ex sb_ex sc_ex u
      ha_sq hb_sq hc_sq t
  let phLo := Complex.exp (((tLo / 2 : ℝ) : ℂ) * Complex.I)
  have hphLo_norm : ‖phLo‖ = 1 := Complex.norm_exp_ofReal_mul_I (tLo / 2)
  have hftLo : (fun i => m7_Lleft C_sl.1
      (phLo • m9_zOf3 (c.sgn : ℝ) sa_ex sb_ex sc_ex (m9_perm24Equiv c.permIdx i))) ∈
      forward_tube_n 4 :=
    m9_box_phase_mem_FT4 pd hsgn_pm hphLo_p hepsLo_p hepsLo_nn
      (ey := (c.ey00, c.ey01, c.ey02, c.ey03))
      pd.hey00 pd.hey01 pd.hey02 pd.hey03 pd.hey00_nn pd.hey01_nn pd.hey02_nn pd.hey03_nn
      hc_A hc_err0 hc_cor0 hx0 hx1 hy0 hy1 hC_det ha_err hb_err hc_err_v hr_bd hphLo_norm
        hphLo_approx
  have hmem_Lo : m9_gammaD (s1Phase4 tLo) u ∈ invariantPermutedTube4 := by
    have hpet : permInv4 (m9_perm24Equiv c.permIdx) (m9_gammaD (s1Phase4 tLo) u) ∈
        invariantExtendedTube4 := by
      rw [← hinv_gammaD tLo, invariantExtendedTube4_eq_image_forward_tube]
      exact ⟨_, hftLo, rfl⟩
    rw [invariantPermutedTube4_eq_union_perm]
    exact Set.mem_iUnion.mpr ⟨m9_perm24Equiv c.permIdx, hpet⟩
  refine ⟨hmem_Lo, fun hHi => ?_⟩
  obtain ⟨hc_errHi, hc_corHi⟩ := hc_hi hHi
  let phHi := Complex.exp (((tHi / 2 : ℝ) : ℂ) * Complex.I)
  have hphHi_norm : ‖phHi‖ = 1 := Complex.norm_exp_ofReal_mul_I (tHi / 2)
  have hftHi : (fun i => m7_Lleft C_sl.1
      (phHi • m9_zOf3 (c.sgn : ℝ) sa_ex sb_ex sc_ex (m9_perm24Equiv c.permIdx i))) ∈
      forward_tube_n 4 :=
    m9_box_phase_mem_FT4 pd hsgn_pm hphHi_p hepsHi_p hepsHi_nn
      (ey := (c.eyB0, c.eyB1, c.eyB2, c.eyB3))
      pd.heyB0 pd.heyB1 pd.heyB2 pd.heyB3 pd.heyB0_nn pd.heyB1_nn pd.heyB2_nn pd.heyB3_nn
      hc_A hc_errHi hc_corHi hx0 hx1 hy0 hy1 hC_det ha_err hb_err hc_err_v hr_bd hphHi_norm
      (hphHi_approx hHi)
  intro t ht
  obtain ⟨hα, hβ, hsum, hph_t⟩ := m9_t_seg_cone_interp hLt hSpan ht.1 ht.2
  let z_rot_t : Fin 4 → Fin 4 → ℂ := fun i => m7_Lleft C_sl.1
    (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) •
      m9_zOf3 (c.sgn : ℝ) sa_ex sb_ex sc_ex (m9_perm24Equiv c.permIdx i))
  have hft_t : z_rot_t ∈ forward_tube_n 4 := by
    intro i hi
    let zLo := fun r => m7_Lleft C_sl.1
      (phLo • m9_zOf3 (c.sgn : ℝ) sa_ex sb_ex sc_ex (m9_perm24Equiv c.permIdx r))
    let zHi := fun r => m7_Lleft C_sl.1
      (phHi • m9_zOf3 (c.sgn : ℝ) sa_ex sb_ex sc_ex (m9_perm24Equiv c.permIdx r))
    let α := Real.sin ((tHi - t) / 2) / Real.sin ((tHi - tLo) / 2)
    let β := Real.sin ((t - tLo) / 2) / Real.sin ((tHi - tLo) / 2)
    have hdiff_t : z_rot_t i - z_rot_t ⟨i.val + 1, hi⟩ =
        ((α : ℝ) : ℂ) • (zLo i - zLo ⟨i.val + 1, hi⟩) +
        ((β : ℝ) : ℂ) • (zHi i - zHi ⟨i.val + 1, hi⟩) := by
      let vdiff := m9_zOf3 (c.sgn : ℝ) sa_ex sb_ex sc_ex (m9_perm24Equiv c.permIdx i) -
        m9_zOf3 (c.sgn : ℝ) sa_ex sb_ex sc_ex (m9_perm24Equiv c.permIdx ⟨i.val + 1, hi⟩)
      have hzr : z_rot_t i - z_rot_t ⟨i.val + 1, hi⟩ =
          m7_Lleft C_sl.1 (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) • vdiff) := by
        dsimp [z_rot_t, vdiff]; rw [← m7_Lleft_sub, ← smul_sub]
      have hzL : zLo i - zLo ⟨i.val + 1, hi⟩ = m7_Lleft C_sl.1 (phLo • vdiff) := by
        dsimp [zLo, vdiff]; rw [← m7_Lleft_sub, ← smul_sub]
      have hzH : zHi i - zHi ⟨i.val + 1, hi⟩ = m7_Lleft C_sl.1 (phHi • vdiff) := by
        dsimp [zHi, vdiff]; rw [← m7_Lleft_sub, ← smul_sub]
      rw [hzr, hzL, hzH]
      have hLHS : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) • vdiff =
          (((α : ℝ) : ℂ) * phLo) • vdiff + (((β : ℝ) : ℂ) * phHi) • vdiff := by
        rw [← add_smul]; congr 1
      rw [hLHS, m7_Lleft_add, m7_Lleft_smul, m7_Lleft_smul]
      ext μ; simp only [m7_Lleft_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have him_t : (fun μ => -((z_rot_t i - z_rot_t ⟨i.val + 1, hi⟩) μ).im) =
        α • (fun μ => -((zLo i - zLo ⟨i.val + 1, hi⟩) μ).im) +
        β • (fun μ => -((zHi i - zHi ⟨i.val + 1, hi⟩) μ).im) := by
      ext μ; rw [hdiff_t]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    change (fun μ => -((z_rot_t i - z_rot_t ⟨i.val + 1, hi⟩) μ).im) ∈ forward_light_cone
    rw [him_t]
    exact m7_flc_lincomb hα hβ hsum (hftLo i hi) (hftHi i hi)
  have hpet : permInv4 (m9_perm24Equiv c.permIdx) (m9_gammaD (s1Phase4 t) u) ∈
      invariantExtendedTube4 := by
    rw [← hinv_gammaD t, invariantExtendedTube4_eq_image_forward_tube]
    exact ⟨z_rot_t, hft_t, rfl⟩
  rw [invariantPermutedTube4_eq_union_perm]
  exact Set.mem_iUnion.mpr ⟨m9_perm24Equiv c.permIdx, hpet⟩

end

end QFT
