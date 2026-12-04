import QFT.Envelope.FourPoint.Base
import QFT.Envelope.FourPoint.SymmetricPatchA
import QFT.Envelope.FourPoint.OuterDomain
import QFT.Envelope.FourPoint.NegRealOrthant
import QFT.Envelope.FourPoint.PatchB.Certificates

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Filter Complex Matrix
namespace QFT

noncomputable section

def zqValR (q : ZQ) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)
def zqValC (z : ZQ2) : ℂ := ((zqValR z.1 : ℝ) : ℂ) + ((zqValR z.2 : ℝ) : ℂ) * Complex.I
def zq4ValC (v : ZQ4) : Fin 4 → ℂ := ![zqValC v.1, zqValC v.2.1, zqValC v.2.2.1, zqValC v.2.2.2]
def zv4ValR (v : ZV4) : Fin 4 → ℝ := ![zqValR v.1, zqValR v.2.1, zqValR v.2.2.1, zqValR v.2.2.2]

lemma zqValC_re (z : ZQ2) : (zqValC z).re = zqValR z.1 := by simp [zqValC]
lemma zqValC_im (z : ZQ2) : (zqValC z).im = zqValR z.2 := by simp [zqValC]

lemma qpos_den_pos {a : ZQ} (h : qpos a = true) : (0 : ℝ) < (a.2 : ℝ) := by
  have hi : (0 : ℤ) < a.2 := by simpa [qpos] using h
  exact_mod_cast hi

lemma qle_spec {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true)
    (h : qle a b = true) : zqValR a ≤ zqValR b := by
  have ha0 : (0 : ℝ) < (a.2 : ℝ) := qpos_den_pos ha
  have hb0 : (0 : ℝ) < (b.2 : ℝ) := qpos_den_pos hb
  have hi : a.1 * b.2 ≤ b.1 * a.2 := by simpa [qle] using h
  have hr : (a.1 : ℝ) * (b.2 : ℝ) ≤ (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hi
  exact (div_le_div_iff₀ ha0 hb0).mpr hr

lemma qlt_spec {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true)
    (h : qlt a b = true) : zqValR a < zqValR b := by
  have ha0 : (0 : ℝ) < (a.2 : ℝ) := qpos_den_pos ha
  have hb0 : (0 : ℝ) < (b.2 : ℝ) := qpos_den_pos hb
  have hi : a.1 * b.2 < b.1 * a.2 := by simpa [qlt] using h
  have hr : (a.1 : ℝ) * (b.2 : ℝ) < (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hi
  exact (div_lt_div_iff₀ ha0 hb0).mpr hr

lemma qeq_spec {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true)
    (h : qeq a b = true) : zqValR a = zqValR b := by
  have ha0 : (0 : ℝ) < (a.2 : ℝ) := qpos_den_pos ha
  have hb0 : (0 : ℝ) < (b.2 : ℝ) := qpos_den_pos hb
  have hi : a.1 * b.2 = b.1 * a.2 := by simpa [qeq] using h
  have hr : (a.1 : ℝ) * (b.2 : ℝ) = (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hi
  exact (div_eq_div_iff ha0.ne' hb0.ne').mpr hr

lemma qadd_pos {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) : qpos (qadd a b) = true := by
  have ha0 : (0 : ℤ) < a.2 := by simpa [qpos] using ha
  have hb0 : (0 : ℤ) < b.2 := by simpa [qpos] using hb
  simp [qpos, qadd, mul_pos ha0 hb0]

lemma qsub_pos {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) : qpos (qsub a b) = true := by
  have ha0 : (0 : ℤ) < a.2 := by simpa [qpos] using ha
  have hb0 : (0 : ℤ) < b.2 := by simpa [qpos] using hb
  simp [qpos, qsub, mul_pos ha0 hb0]

lemma qmul_pos {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) : qpos (qmul a b) = true := by
  have ha0 : (0 : ℤ) < a.2 := by simpa [qpos] using ha
  have hb0 : (0 : ℤ) < b.2 := by simpa [qpos] using hb
  simp [qpos, qmul, mul_pos ha0 hb0]

lemma qneg_pos {a : ZQ} (ha : qpos a = true) : qpos (qneg a) = true := ha
lemma qabs_pos {a : ZQ} (ha : qpos a = true) : qpos (qabs a) = true := ha
lemma qmax_pos {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) : qpos (qmax a b) = true := by
  dsimp [qmax]; split_ifs <;> assumption
lemma qsq_pos {a : ZQ} (ha : qpos a = true) : qpos (qsq a) = true := qmul_pos ha ha
lemma qpow5_pos {a : ZQ} (ha : qpos a = true) : qpos (qpow5 a) = true :=
  qmul_pos ha (qmul_pos (qmul_pos ha ha) (qmul_pos ha ha))

lemma qadd_spec {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) :
    zqValR (qadd a b) = zqValR a + zqValR b := by
  have ha0 := (qpos_den_pos ha).ne'
  have hb0 := (qpos_den_pos hb).ne'
  dsimp [zqValR, qadd]; push_cast; field_simp [ha0, hb0]

lemma qsub_spec {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) :
    zqValR (qsub a b) = zqValR a - zqValR b := by
  have ha0 := (qpos_den_pos ha).ne'
  have hb0 := (qpos_den_pos hb).ne'
  dsimp [zqValR, qsub]; push_cast; field_simp [ha0, hb0]

lemma qmul_spec (a b : ZQ) : zqValR (qmul a b) = zqValR a * zqValR b := by
  dsimp [zqValR, qmul]; push_cast; ring

lemma qneg_spec (a : ZQ) : zqValR (qneg a) = -zqValR a := by
  dsimp [zqValR, qneg]; push_cast; ring

lemma qabs_spec {a : ZQ} (ha : qpos a = true) : zqValR (qabs a) = |zqValR a| := by
  have ha0 := qpos_den_pos ha
  dsimp [zqValR, qabs]
  split_ifs with h
  · have har : (a.1 : ℝ) < 0 := by exact_mod_cast h
    have hdiv : (a.1 : ℝ) / (a.2 : ℝ) < 0 := div_neg_of_neg_of_pos har ha0
    rw [abs_of_neg hdiv]; push_cast; ring
  · have har : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast not_lt.mp h
    have hdiv : 0 ≤ (a.1 : ℝ) / (a.2 : ℝ) := div_nonneg har ha0.le
    rw [abs_of_nonneg hdiv]

lemma qmax_spec {a b : ZQ} (ha : qpos a = true) (hb : qpos b = true) :
    zqValR (qmax a b) = max (zqValR a) (zqValR b) := by
  dsimp [qmax]
  split_ifs with h
  · exact (max_eq_right (qle_spec ha hb h)).symm
  · have ha0 := qpos_den_pos ha
    have hb0 := qpos_den_pos hb
    have hlt : b.1 * a.2 < a.1 * b.2 := by
      have : ¬ (a.1 * b.2 ≤ b.1 * a.2) := by simpa [qle] using h
      omega
    have hr : zqValR b < zqValR a := (div_lt_div_iff₀ hb0 ha0).mpr (by exact_mod_cast hlt)
    exact (max_eq_left hr.le).symm

lemma qsq_spec (a : ZQ) : zqValR (qsq a) = (zqValR a) ^ 2 := by
  dsimp [qsq]; rw [qmul_spec, sq]

lemma qpow5_spec (a : ZQ) : zqValR (qpow5 a) = (zqValR a) ^ 5 := by
  dsimp [qpow5]; simp only [qmul_spec]; ring

lemma zqAdd_spec {a b : ZQ2} (ha1 : qpos a.1 = true) (ha2 : qpos a.2 = true)
    (hb1 : qpos b.1 = true) (hb2 : qpos b.2 = true) :
    zqValC (zqAdd a b) = zqValC a + zqValC b := by
  apply Complex.ext <;> simp [zqValC, zqAdd, qadd_spec ha1 hb1, qadd_spec ha2 hb2]

lemma zqSub_spec {a b : ZQ2} (ha1 : qpos a.1 = true) (ha2 : qpos a.2 = true)
    (hb1 : qpos b.1 = true) (hb2 : qpos b.2 = true) :
    zqValC (zqSub a b) = zqValC a - zqValC b := by
  apply Complex.ext <;> simp [zqValC, zqSub, qsub_spec ha1 hb1, qsub_spec ha2 hb2]

lemma zqNeg_spec (a : ZQ2) : zqValC (zqNeg a) = -zqValC a := by
  apply Complex.ext <;> simp [zqValC, zqNeg, qneg_spec]

lemma zqScale_spec (s : ZQ) (a : ZQ2) :
    zqValC (zqScale s a) = ((zqValR s : ℝ) : ℂ) * zqValC a := by
  apply Complex.ext <;> simp [zqValC, zqScale, qmul_spec]

lemma zqMul_spec {a b : ZQ2} (ha1 : qpos a.1 = true) (ha2 : qpos a.2 = true)
    (hb1 : qpos b.1 = true) (hb2 : qpos b.2 = true) :
    zqValC (zqMul a b) = zqValC a * zqValC b := by
  apply Complex.ext
  · simp [zqValC, zqMul, qsub_spec (qmul_pos ha1 hb1) (qmul_pos ha2 hb2), qmul_spec]
  · simp [zqValC, zqMul, qadd_spec (qmul_pos ha1 hb2) (qmul_pos ha2 hb1), qmul_spec]

def zq2Pos (z : ZQ2) : Prop := qpos z.1 = true ∧ qpos z.2 = true

lemma zq2Add_pos {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) : zq2Pos (zqAdd a b) :=
  ⟨qadd_pos ha.1 hb.1, qadd_pos ha.2 hb.2⟩

lemma zq2Sub_pos {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) : zq2Pos (zqSub a b) :=
  ⟨qsub_pos ha.1 hb.1, qsub_pos ha.2 hb.2⟩

lemma zq2Neg_pos {a : ZQ2} (ha : zq2Pos a) : zq2Pos (zqNeg a) := ha

lemma zq2Scale_pos {s : ZQ} {a : ZQ2} (hs : qpos s = true) (ha : zq2Pos a) :
    zq2Pos (zqScale s a) := ⟨qmul_pos hs ha.1, qmul_pos hs ha.2⟩

lemma zq2Mul_pos {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) : zq2Pos (zqMul a b) :=
  ⟨qsub_pos (qmul_pos ha.1 hb.1) (qmul_pos ha.2 hb.2),
   qadd_pos (qmul_pos ha.1 hb.2) (qmul_pos ha.2 hb.1)⟩

lemma zq2Add_val {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) :
    zqValC (zqAdd a b) = zqValC a + zqValC b := zqAdd_spec ha.1 ha.2 hb.1 hb.2

lemma zq2Sub_val {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) :
    zqValC (zqSub a b) = zqValC a - zqValC b := zqSub_spec ha.1 ha.2 hb.1 hb.2

lemma zq2Mul_val {a b : ZQ2} (ha : zq2Pos a) (hb : zq2Pos b) :
    zqValC (zqMul a b) = zqValC a * zqValC b := zqMul_spec ha.1 ha.2 hb.1 hb.2

lemma zqNormSq_spec {a : ZQ2} (ha1 : qpos a.1 = true) (ha2 : qpos a.2 = true) :
    zqValR (zqNormSq a) = ‖zqValC a‖ ^ 2 := by
  have h1 : Complex.normSq (zqValC a) = (zqValR a.1) ^ 2 + (zqValR a.2) ^ 2 := by
    simp [Complex.normSq_apply, zqValC]; ring
  rw [← Complex.normSq_eq_norm_sq, h1]
  dsimp [zqNormSq]
  rw [qadd_spec (qsq_pos ha1) (qsq_pos ha2), qsq_spec, qsq_spec]

lemma zqL1_spec {a : ZQ2} (ha1 : qpos a.1 = true) (ha2 : qpos a.2 = true) :
    zqValR (zqL1 a) = |(zqValC a).re| + |(zqValC a).im| := by
  dsimp [zqL1]
  rw [qadd_spec (qabs_pos ha1) (qabs_pos ha2), qabs_spec ha1, qabs_spec ha2, zqValC_re, zqValC_im]

lemma zqL1_norm_le {z : ℂ} : ‖z‖ ≤ |z.re| + |z.im| := by
  have heq : z = ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  calc ‖z‖ = ‖((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I‖ := by rw [← heq]
    _ ≤ ‖((z.re : ℝ) : ℂ)‖ + ‖((z.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp [Complex.norm_real]

def m7_mySqrt (w : ℂ) : ℂ :=
  let R := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  let sr := Real.sqrt ((R + w.re) / 2)
  ((sr : ℝ) : ℂ) + ((w.im / (2 * sr) : ℝ) : ℂ) * Complex.I

lemma m7_mySqrt_spec {w : ℂ} (hw : 0 < w.re) :
    (m7_mySqrt w) ^ 2 = w ∧ Real.sqrt w.re ≤ (m7_mySqrt w).re := by
  let R := Real.sqrt (w.re ^ 2 + w.im ^ 2)
  let sr := Real.sqrt ((R + w.re) / 2)
  have hR_sq : R ^ 2 = w.re ^ 2 + w.im ^ 2 := Real.sq_sqrt (by positivity)
  have hR_ge : w.re ≤ R := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg w.im])
  have hhalf_ge : w.re ≤ (R + w.re) / 2 := by linarith
  have hhalf_pos : 0 < (R + w.re) / 2 := lt_of_lt_of_le hw hhalf_ge
  have hsr_pos : 0 < sr := Real.sqrt_pos.mpr hhalf_pos
  have hsr_sq : sr ^ 2 = (R + w.re) / 2 := Real.sq_sqrt hhalf_pos.le
  have hR_add_pos : 0 < R + w.re := by linarith
  have hsq : (m7_mySqrt w) ^ 2 = w := by
    have hre_val : (m7_mySqrt w).re = sr := by
      simp only [m7_mySqrt, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him_val : (m7_mySqrt w).im = w.im / (2 * sr) := by
      simp only [m7_mySqrt, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im]
      ring
    apply Complex.ext
    · rw [sq, Complex.mul_re, hre_val, him_val]
      have hsr_ne : sr ≠ 0 := hsr_pos.ne'
      have hR_ne : R + w.re ≠ 0 := hR_add_pos.ne'
      have hsub : w.im ^ 2 = R ^ 2 - w.re ^ 2 := by linarith [hR_sq]
      field_simp [hsr_ne]
      rw [show sr ^ 4 * 2 ^ 2 = (sr ^ 2) ^ 2 * 4 by ring, hsr_sq, hsub]
      field_simp [hR_ne]
      ring
    · rw [sq, Complex.mul_im, hre_val, him_val]
      field_simp [hsr_pos.ne']
      ring
  have hre : Real.sqrt w.re ≤ (m7_mySqrt w).re := by
    have heq : (m7_mySqrt w).re = sr := by
      simp only [m7_mySqrt, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [heq]
    exact Real.sqrt_le_sqrt hhalf_ge
  exact ⟨hsq, hre⟩

lemma m7_mySqrt_quad_err {w sq w_lin : ℂ} {s_re_lb sq_mag_lb Δ_lin Δ_full : ℝ}
    (hw_re : 0 < w.re)
    (hs_re_lb_nn : 0 ≤ s_re_lb) (hs_re_lb_sq : s_re_lb ^ 2 ≤ w.re)
    (hsq_re_pos : 0 < sq.re) (hsq_mag_pos : 0 < sq_mag_lb) (hsq_mag_le : sq_mag_lb ≤ ‖sq‖)
    (hlin : ‖w - sq ^ 2 - w_lin‖ ≤ Δ_lin)
    (hfull : ‖w - sq ^ 2‖ ≤ Δ_full) :
    let s := m7_mySqrt w
    s ^ 2 = w ∧
    ‖s - (sq + w_lin / (2 * sq))‖ ≤
      (Δ_lin + (Δ_full / (s_re_lb + sq.re)) ^ 2) / (2 * sq_mag_lb) := by
  intro s
  obtain ⟨hs_sq, hs_re_sqrt⟩ := m7_mySqrt_spec hw_re
  have hs_re_lb : s_re_lb ≤ s.re := (Real.le_sqrt_of_sq_le hs_re_lb_sq).trans hs_re_sqrt
  have hsum_re_pos : 0 < s_re_lb + sq.re := by linarith
  have hsum_norm_ge : s_re_lb + sq.re ≤ ‖s + sq‖ := by
    calc s_re_lb + sq.re ≤ s.re + sq.re := by linarith
      _ = (s + sq).re := by simp
      _ ≤ ‖s + sq‖ := Complex.re_le_norm _
  have hsum_ne : s + sq ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsum_norm_ge
    linarith
  have hsq_ne : sq ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hsq_re_pos
    exact hsq_re_pos.false
  have hdiff_fac : s - sq = (w - sq ^ 2) / (s + sq) := by
    rw [eq_div_iff hsum_ne, ← hs_sq]; ring
  have hds_le : ‖s - sq‖ ≤ Δ_full / (s_re_lb + sq.re) := by
    rw [hdiff_fac, norm_div]
    have hnn : 0 ≤ ‖w - sq ^ 2‖ := norm_nonneg _
    have hnum_nn : 0 ≤ Δ_full := hnn.trans hfull
    calc ‖w - sq ^ 2‖ / ‖s + sq‖ ≤ Δ_full / ‖s + sq‖ :=
          div_le_div_of_nonneg_right hfull (norm_nonneg _)
      _ ≤ Δ_full / (s_re_lb + sq.re) :=
          div_le_div_of_nonneg_left hnum_nn hsum_re_pos hsum_norm_ge
  have hident : s - (sq + w_lin / (2 * sq)) =
      (w - sq ^ 2 - w_lin - (s - sq) ^ 2) / (2 * sq) := by
    have h2sq : (2 : ℂ) * sq ≠ 0 := mul_ne_zero two_ne_zero hsq_ne
    field_simp [h2sq]
    rw [← hs_sq]; ring
  have h2sq_norm_ge : 2 * sq_mag_lb ≤ ‖2 * sq‖ := by
    rw [norm_mul, Complex.norm_ofNat]; linarith
  have hnum_le : ‖w - sq ^ 2 - w_lin - (s - sq) ^ 2‖ ≤
      Δ_lin + (Δ_full / (s_re_lb + sq.re)) ^ 2 := by
    calc ‖w - sq ^ 2 - w_lin - (s - sq) ^ 2‖
        ≤ ‖w - sq ^ 2 - w_lin‖ + ‖(s - sq) ^ 2‖ := norm_sub_le _ _
      _ = ‖w - sq ^ 2 - w_lin‖ + ‖s - sq‖ ^ 2 := by rw [norm_pow]
      _ ≤ Δ_lin + (Δ_full / (s_re_lb + sq.re)) ^ 2 :=
          add_le_add hlin (sq_le_sq' (by linarith [norm_nonneg (s - sq)]) hds_le)
  have hΔlin_nn : 0 ≤ Δ_lin := (norm_nonneg _).trans hlin
  refine ⟨hs_sq, ?_⟩
  rw [hident, norm_div]
  calc ‖w - sq ^ 2 - w_lin - (s - sq) ^ 2‖ / ‖2 * sq‖
      ≤ (Δ_lin + (Δ_full / (s_re_lb + sq.re)) ^ 2) / ‖2 * sq‖ :=
        div_le_div_of_nonneg_right hnum_le (norm_nonneg _)
    _ ≤ (Δ_lin + (Δ_full / (s_re_lb + sq.re)) ^ 2) / (2 * sq_mag_lb) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) h2sq_norm_ge

def m7_expT4 (z : ℂ) : ℂ :=
  1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24

lemma m7_expT4_eq_sum (z : ℂ) :
    m7_expT4 z = ∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, m7_expT4]
  norm_num [Nat.factorial]

lemma m7_exp_sub_expT4_bound {z : ℂ} {m : ℝ} (_hm_nn : 0 ≤ m) (hm1 : m ≤ 1) (hz : ‖z‖ ≤ m) :
    ‖Complex.exp z - m7_expT4 z‖ ≤ m ^ 5 / 100 := by
  rw [m7_expT4_eq_sum]
  have hz1 : ‖z‖ ≤ 1 := hz.trans hm1
  have h := Complex.exp_bound hz1 (n := 5) (by decide)
  have hconst : ((Nat.succ 5 : ℝ) * ((Nat.factorial 5 : ℝ) * ((5 : ℕ) : ℝ))⁻¹) = (1 / 100 : ℝ) := by
    norm_num [Nat.factorial]
  rw [hconst] at h
  have hpow : ‖z‖ ^ 5 ≤ m ^ 5 := pow_le_pow_left₀ (norm_nonneg z) hz 5
  calc ‖Complex.exp z - ∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ)‖
      ≤ ‖z‖ ^ 5 * (1 / 100) := h
    _ ≤ m ^ 5 * (1 / 100) := mul_le_mul_of_nonneg_right hpow (by norm_num)
    _ = m ^ 5 / 100 := by ring

lemma m7_exp_sub_one_sub_bound {z : ℂ} {b : ℝ} (_hb_nn : 0 ≤ b) (hb1 : b ≤ 1) (hz : ‖z‖ ≤ b) :
    ‖Complex.exp z - (1 + z)‖ ≤ (3 / 4 : ℝ) * b ^ 2 := by
  have hz1 : ‖z‖ ≤ 1 := hz.trans hb1
  have h := Complex.exp_bound hz1 (n := 2) (by decide)
  have hsum : (∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) = 1 + z := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hconst : ((Nat.succ 2 : ℝ) * ((Nat.factorial 2 : ℝ) * ((2 : ℕ) : ℝ))⁻¹) = (3 / 4 : ℝ) := by
    norm_num [Nat.factorial]
  rw [hsum, hconst] at h
  have hpow : ‖z‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  calc ‖Complex.exp z - (1 + z)‖
      ≤ ‖z‖ ^ 2 * (3 / 4) := h
    _ ≤ b ^ 2 * (3 / 4) := mul_le_mul_of_nonneg_right hpow (by norm_num)
    _ = (3 / 4 : ℝ) * b ^ 2 := by ring

lemma m7_neg_exp_quad_err {p_c dp_c d w_q : ℂ}
    {m_p m_dp r dw_q : ℝ}
    (hm_p_nn : 0 ≤ m_p) (hm_p1 : m_p ≤ 1) (hp_norm : ‖p_c‖ ≤ m_p)
    (hm_dp_nn : 0 ≤ m_dp) (hdp_norm : ‖dp_c‖ ≤ m_dp)
    (hr_nn : 0 ≤ r) (hd_norm : ‖d‖ ≤ r)
    (hdw_nn : 0 ≤ dw_q) (hdw : ‖-m7_expT4 p_c - w_q‖ ≤ dw_q)
    (hB1 : m_dp * r + (9 / 200 : ℝ) * r ^ 2 ≤ 1) :
    let dexp := m_p ^ 5 / 100
    let B := m_dp * r + (9 / 200 : ℝ) * r ^ 2
    let E := ‖w_q‖ + dw_q + dexp
    let Δp := dp_c * d + ((9 / 200 : ℝ) : ℂ) * d ^ 2
    ‖-(Complex.exp (p_c + Δp)) - (w_q + w_q * dp_c * d)‖ ≤
      (dw_q + dexp) * (1 + m_dp * r) + E * ((9 / 200 : ℝ) * r ^ 2 + (3 / 4 : ℝ) * B ^ 2) := by
  intro dexp B E Δp
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hc9 : ‖((9 / 200 : ℝ) : ℂ)‖ = (9 / 200 : ℝ) := by norm_num
  have hΔp_norm : ‖Δp‖ ≤ B := by
    calc ‖dp_c * d + ((9 / 200 : ℝ) : ℂ) * d ^ 2‖
        ≤ ‖dp_c * d‖ + ‖((9 / 200 : ℝ) : ℂ) * d ^ 2‖ := norm_add_le _ _
      _ = ‖dp_c‖ * ‖d‖ + (9 / 200 : ℝ) * ‖d‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_pow, hc9]
      _ ≤ m_dp * r + (9 / 200 : ℝ) * r ^ 2 := by
          refine add_le_add (mul_le_mul hdp_norm hd_norm (norm_nonneg d) hm_dp_nn) ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg d) hd_norm 2) (by norm_num)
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
  have hexpΔ : ‖Complex.exp Δp - (1 + dp_c * d)‖ ≤ (9 / 200 : ℝ) * r ^ 2 + (3 / 4 : ℝ) * B ^ 2 := by
    rw [show Complex.exp Δp - (1 + dp_c * d) =
      (Complex.exp Δp - (1 + Δp)) + ((9 / 200 : ℝ) : ℂ) * d ^ 2 by dsimp [Δp]; ring]
    calc ‖(Complex.exp Δp - (1 + Δp)) + ((9 / 200 : ℝ) : ℂ) * d ^ 2‖
        ≤ ‖Complex.exp Δp - (1 + Δp)‖ + ‖((9 / 200 : ℝ) : ℂ) * d ^ 2‖ := norm_add_le _ _
      _ ≤ (3 / 4 : ℝ) * B ^ 2 + (9 / 200 : ℝ) * r ^ 2 := by
          refine add_le_add (m7_exp_sub_one_sub_bound hB_nn hB1 hΔp_norm) ?_
          rw [norm_mul, norm_pow, hc9]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg d) hd_norm 2) (by norm_num)
      _ = (9 / 200 : ℝ) * r ^ 2 + (3 / 4 : ℝ) * B ^ 2 := add_comm _ _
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
    _ ≤ (dw_q + dexp) * (1 + m_dp * r) + E * ((9 / 200 : ℝ) * r ^ 2 + (3 / 4 : ℝ) * B ^ 2) := by
        refine add_le_add
          (mul_le_mul hrem_c h1dp (norm_nonneg _) (by positivity))
          (mul_le_mul hE_ge hexpΔ (norm_nonneg _) (by linarith [norm_nonneg (Complex.exp p_c)]))

lemma m7_eb_approx :
    ‖Complex.exp (((21 * Real.pi / 200 : ℝ) : ℂ) * Complex.I) - zqValC m7_eb_Z‖ ≤
      zqValR m7_eps_eb_Z := by
  let xq : ℝ := 3298672 / 10000000
  let t : ℝ := 21 * Real.pi / 200
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have htx_abs : |t - xq| ≤ (1 / 10000000 : ℝ) := by
    rw [abs_le]
    dsimp [t, xq]
    constructor <;> linarith
  have hxq_le1 : ‖((xq : ℝ) : ℂ) * Complex.I‖ ≤ (33 / 100 : ℝ) := by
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
    have hpow : ‖((xq : ℝ) : ℂ) * Complex.I‖ ^ 6 ≤ (33 / 100 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (norm_nonneg _) hxq_le1 6
    have hnum : (33 / 100 : ℝ) ^ 6 * (7 / 4320 : ℝ) ≤ (1 / 100000 : ℝ) := by norm_num
    have hle : ‖((xq : ℝ) : ℂ) * Complex.I‖ ^ 6 * (7 / 4320 : ℝ) ≤ (33 / 100 : ℝ) ^ 6 *
      (7 / 4320 : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (by norm_num)
    dsimp only [poly5]
    exact hb.trans (hle.trans hnum)
  have hpoly_rat : ‖poly5 - zqValC m7_eb_Z‖ ≤ (1 / 100000 : ℝ) := by
    have hpoly_simp : poly5 =
        ((1 - xq ^ 2 / 2 + xq ^ 4 / 24 : ℝ) : ℂ) +
        ((xq - xq ^ 3 / 6 + xq ^ 5 / 120 : ℝ) : ℂ) * Complex.I := by
      dsimp [poly5]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial]
      apply Complex.ext <;> simp [pow_succ] <;> ring
    have hsq : ‖poly5 - zqValC m7_eb_Z‖ ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hpoly_simp]
      dsimp [m7_eb_Z, zqValC, zqValR, xq]
      rw [Complex.normSq_apply]
      norm_num
    nlinarith [norm_nonneg (poly5 - zqValC m7_eb_Z)]
  have hval : zqValR m7_eps_eb_Z = (1 / 10000 : ℝ) := by norm_num [m7_eps_eb_Z, zqValR]
  rw [hval]
  calc ‖Complex.exp ((t : ℂ) * Complex.I) - zqValC m7_eb_Z‖
      = ‖(Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((xq : ℂ) * Complex.I)) +
          ((Complex.exp ((xq : ℂ) * Complex.I) - poly5) + (poly5 - zqValC m7_eb_Z))‖ := by
          congr 1; ring
    _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((xq : ℂ) * Complex.I)‖ +
          ‖(Complex.exp ((xq : ℂ) * Complex.I) - poly5) + (poly5 - zqValC m7_eb_Z)‖ :=
        norm_add_le _ _
    _ ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - Complex.exp ((xq : ℂ) * Complex.I)‖ +
          (‖Complex.exp ((xq : ℂ) * Complex.I) - poly5‖ + ‖poly5 - zqValC m7_eb_Z‖) := by
        linarith [norm_add_le (Complex.exp ((xq : ℂ) * Complex.I) - poly5) (poly5 - zqValC m7_eb_Z)]
    _ ≤ (2 / 10000000 : ℝ) + ((1 / 100000 : ℝ) + (1 / 100000 : ℝ)) := by linarith
    _ ≤ (1 / 10000 : ℝ) := by norm_num

def m7_Lleft (C : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  spinor_to_vec (C * vec_to_spinor v)

def m7_imNeg (v : Fin 4 → ℂ) : Fin 4 → ℝ :=
  fun μ => -(v μ).im

lemma m7_Lleft_add (C : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 4 → ℂ) :
    m7_Lleft C (u + v) = m7_Lleft C u + m7_Lleft C v := by
  dsimp [m7_Lleft]
  rw [vec_to_spinor_add, Matrix.mul_add, spinor_to_vec_add]

lemma m7_Lleft_sub (C : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 4 → ℂ) :
    m7_Lleft C (u - v) = m7_Lleft C u - m7_Lleft C v := by
  have h := m7_Lleft_add C u (-v)
  have hneg : m7_Lleft C (-v) = -m7_Lleft C v := by
    dsimp [m7_Lleft]
    have h1 : vec_to_spinor (-v) = (-1 : ℂ) • vec_to_spinor v := by
      rw [← vec_to_spinor_smul, neg_one_smul]
    rw [h1, Matrix.mul_smul, spinor_to_vec_smul, neg_one_smul]
  rw [sub_eq_add_neg, h, hneg, sub_eq_add_neg]

lemma m7_Lleft_smul (C : Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ) (v : Fin 4 → ℂ) :
    m7_Lleft C (a • v) = a • m7_Lleft C v := by
  dsimp [m7_Lleft]
  rw [vec_to_spinor_smul, Matrix.mul_smul, spinor_to_vec_smul]

lemma m7_imNeg_add (u v : Fin 4 → ℂ) :
    m7_imNeg (u + v) = m7_imNeg u + m7_imNeg v := by
  ext μ; simp [m7_imNeg]; ring

lemma m7_imNeg_sub (u v : Fin 4 → ℂ) :
    m7_imNeg (u - v) = m7_imNeg u - m7_imNeg v := by
  ext μ; simp [m7_imNeg]; ring

lemma m7_imNeg_real_smul (a : ℝ) (v : Fin 4 → ℂ) :
    m7_imNeg ((a : ℂ) • v) = a • m7_imNeg v := by
  ext μ; simp [m7_imNeg]

lemma m7_spinorPhi_left_smul (C : SL2C) (v : Fin 4 → ℂ) :
    spinorPhi (C, 1) • v = m7_Lleft C.1 v := by
  change spinorPhi_matrix C 1 *ᵥ v = _
  rw [spinorPhi_matrix_mulVec]
  simp [spinor_action, m7_Lleft]

lemma m7_imNeg_Lleft_entry_bound (C : Matrix (Fin 2) (Fin 2) ℂ)
    (e : Fin 4 → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (ν : Fin 4)
    (hsq : (m7_imNeg (m7_Lleft C e) ν) ^ 2 + (m7_imNeg (m7_Lleft C (Complex.I • e)) ν) ^ 2 ≤ a ^ 2)
    (c : ℂ) :
    |m7_imNeg (m7_Lleft C (c • e)) ν| ≤ a * ‖c‖ := by
  have hc : c = ((c.re : ℝ) : ℂ) + ((c.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hsplit : m7_imNeg (m7_Lleft C (c • e)) ν =
      c.re * m7_imNeg (m7_Lleft C e) ν + c.im * m7_imNeg (m7_Lleft C (Complex.I • e)) ν := by
    conv_lhs => rw [hc, add_smul, m7_Lleft_add, m7_imNeg_add]
    have hsm : (((c.im : ℝ) : ℂ) * Complex.I) • e = ((c.im : ℝ) : ℂ) • (Complex.I • e) := by
      rw [smul_smul]
    rw [hsm, m7_Lleft_smul, m7_Lleft_smul, m7_imNeg_real_smul, m7_imNeg_real_smul]
    simp
  rw [hsplit]
  have hcs : (c.re * m7_imNeg (m7_Lleft C e) ν +
      c.im * m7_imNeg (m7_Lleft C (Complex.I • e)) ν) ^ 2 ≤
      (c.re ^ 2 + c.im ^ 2) *
        ((m7_imNeg (m7_Lleft C e) ν) ^ 2 + (m7_imNeg (m7_Lleft C (Complex.I • e)) ν) ^ 2) := by
    nlinarith [sq_nonneg (c.re * m7_imNeg (m7_Lleft C (Complex.I • e)) ν -
      c.im * m7_imNeg (m7_Lleft C e) ν)]
  have hnorm_sq : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hmul : (c.re ^ 2 + c.im ^ 2) *
      ((m7_imNeg (m7_Lleft C e) ν) ^ 2 + (m7_imNeg (m7_Lleft C (Complex.I • e)) ν) ^ 2) ≤
      (a * ‖c‖) ^ 2 := by
    rw [hnorm_sq, show (a * ‖c‖) ^ 2 = ‖c‖ ^ 2 * a ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hsq_le : (c.re * m7_imNeg (m7_Lleft C e) ν +
      c.im * m7_imNeg (m7_Lleft C (Complex.I • e)) ν) ^ 2 ≤ (a * ‖c‖) ^ 2 :=
    hcs.trans hmul
  have hann : 0 ≤ a * ‖c‖ := mul_nonneg ha (norm_nonneg c)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hann)

lemma m7_imNeg_Lleft_vec_bound (C : Matrix (Fin 2) (Fin 2) ℂ) (A : Fin 4 → Fin 4 → ℝ)
    (hA_nn : ∀ ν μ, 0 ≤ A ν μ)
    (hA_sq : ∀ ν μ,
      (m7_imNeg (m7_Lleft C (Pi.single μ (1 : ℂ))) ν) ^ 2 +
      (m7_imNeg (m7_Lleft C (Complex.I • Pi.single μ (1 : ℂ))) ν) ^ 2 ≤ (A ν μ) ^ 2)
    (v : Fin 4 → ℂ) (ν : Fin 4) :
    |m7_imNeg (m7_Lleft C v) ν| ≤ ∑ μ : Fin 4, A ν μ * ‖v μ‖ := by
  have hv_sum : v = ∑ μ : Fin 4, v μ • Pi.single μ (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hL_sum : m7_Lleft C v = ∑ μ : Fin 4, m7_Lleft C (v μ • Pi.single μ (1 : ℂ)) := by
    conv_lhs => rw [hv_sum]
    simp only [Fin.sum_univ_four, m7_Lleft_add]
  have him_sum : m7_imNeg (m7_Lleft C v) ν =
      ∑ μ : Fin 4, m7_imNeg (m7_Lleft C (v μ • Pi.single μ (1 : ℂ))) ν := by
    rw [hL_sum]
    simp only [Fin.sum_univ_four, m7_imNeg_add, Pi.add_apply]
  rw [him_sum]
  simp only [Fin.sum_univ_four]
  have htri :
      |m7_imNeg (m7_Lleft C (v 0 • Pi.single 0 (1 : ℂ))) ν +
        m7_imNeg (m7_Lleft C (v 1 • Pi.single 1 (1 : ℂ))) ν +
        m7_imNeg (m7_Lleft C (v 2 • Pi.single 2 (1 : ℂ))) ν +
        m7_imNeg (m7_Lleft C (v 3 • Pi.single 3 (1 : ℂ))) ν| ≤
      |m7_imNeg (m7_Lleft C (v 0 • Pi.single 0 (1 : ℂ))) ν| +
        |m7_imNeg (m7_Lleft C (v 1 • Pi.single 1 (1 : ℂ))) ν| +
        |m7_imNeg (m7_Lleft C (v 2 • Pi.single 2 (1 : ℂ))) ν| +
        |m7_imNeg (m7_Lleft C (v 3 • Pi.single 3 (1 : ℂ))) ν| := by
    have h12 := abs_add_le
      (m7_imNeg (m7_Lleft C (v 0 • Pi.single 0 (1 : ℂ))) ν)
      (m7_imNeg (m7_Lleft C (v 1 • Pi.single 1 (1 : ℂ))) ν)
    have h123 := abs_add_le
      (m7_imNeg (m7_Lleft C (v 0 • Pi.single 0 (1 : ℂ))) ν +
        m7_imNeg (m7_Lleft C (v 1 • Pi.single 1 (1 : ℂ))) ν)
      (m7_imNeg (m7_Lleft C (v 2 • Pi.single 2 (1 : ℂ))) ν)
    have h1234 := abs_add_le
      (m7_imNeg (m7_Lleft C (v 0 • Pi.single 0 (1 : ℂ))) ν +
        m7_imNeg (m7_Lleft C (v 1 • Pi.single 1 (1 : ℂ))) ν +
        m7_imNeg (m7_Lleft C (v 2 • Pi.single 2 (1 : ℂ))) ν)
      (m7_imNeg (m7_Lleft C (v 3 • Pi.single 3 (1 : ℂ))) ν)
    linarith
  have hb0 := m7_imNeg_Lleft_entry_bound C (Pi.single 0 (1 :
    ℂ)) (A ν 0) (hA_nn ν 0) ν (hA_sq ν 0) (v 0)
  have hb1 := m7_imNeg_Lleft_entry_bound C (Pi.single 1 (1 :
    ℂ)) (A ν 1) (hA_nn ν 1) ν (hA_sq ν 1) (v 1)
  have hb2 := m7_imNeg_Lleft_entry_bound C (Pi.single 2 (1 :
    ℂ)) (A ν 2) (hA_nn ν 2) ν (hA_sq ν 2) (v 2)
  have hb3 := m7_imNeg_Lleft_entry_bound C (Pi.single 3 (1 :
    ℂ)) (A ν 3) (hA_nn ν 3) ν (hA_sq ν 3) (v 3)
  linarith

def m7_PerturbedCone (e y : Fin 4 → ℝ) : Prop :=
  e 0 < y 0 ∧
  (|y 1| + e 1) ^ 2 + (|y 2| + e 2) ^ 2 + (|y 3| + e 3) ^ 2 < (y 0 - e 0) ^ 2

lemma m7_perturbedCone_conv {e y y' : Fin 4 → ℝ} (he : ∀ μ, 0 ≤ e μ)
    (hy : m7_PerturbedCone e y) (hy' : m7_PerturbedCone e y')
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    m7_PerturbedCone e (t • y + (1 - t) • y') := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hd : 0 < y 0 - e 0 := by linarith [hy.1]
  have hd' : 0 < y' 0 - e 0 := by linarith [hy'.1]
  have h0_eq : (t • y + (1 - t) • y') 0 - e 0 = t * (y 0 - e 0) + (1 - t) * (y' 0 - e 0) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h0_pos : 0 < (t • y + (1 - t) • y') 0 - e 0 := by
    rw [h0_eq]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ht_pos hd) (mul_nonneg h1t hd'.le)
  refine ⟨by linarith, ?_⟩
  let u1 := |y 1| + e 1; let u2 := |y 2| + e 2; let u3 := |y 3| + e 3
  let v1 := |y' 1| + e 1; let v2 := |y' 2| + e 2; let v3 := |y' 3| + e 3
  have hu_le : ∀ a : Fin 4,
    |(t • y + (1 - t) • y') a| + e a ≤ t * (|y a| + e a) + (1 - t) * (|y' a| + e a) := by
    intro a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have htri : |t * y a + (1 - t) * y' a| ≤ t * |y a| + (1 - t) * |y' a| := by
      calc |t * y a + (1 - t) * y' a| ≤ |t * y a| + |(1 - t) * y' a| := abs_add_le _ _
        _ = t * |y a| + (1 - t) * |y' a| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg h1t]
    linarith [he a]
  have hcs := cauchy_schwarz_3 u1 u2 u3 v1 v2 v3
  have hprod_lt : u1 * v1 + u2 * v2 + u3 * v3 < (y 0 - e 0) * (y' 0 - e 0) := by
    have h1 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 < (y 0 - e 0) ^ 2 := hy.2
    have h2 : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 < (y' 0 - e 0) ^ 2 := hy'.2
    have hmul : (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) <
        ((y 0 - e 0) * (y' 0 - e 0)) ^ 2 := by
      have h0le : 0 ≤ u1 ^ 2 + u2 ^ 2 + u3 ^ 2 := by positivity
      have h0le' : 0 ≤ v1 ^ 2 + v2 ^ 2 + v3 ^ 2 := by positivity
      nlinarith [sq_nonneg (y 0 - e 0), sq_nonneg (y' 0 - e 0)]
    have hsq_lt : (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 < ((y 0 - e 0) * (y' 0 - e 0)) ^ 2 :=
      hcs.trans_lt hmul
    have hpos_rhs : 0 < (y 0 - e 0) * (y' 0 - e 0) := mul_pos hd hd'
    have hlt_abs := sq_lt_sq.mp hsq_lt
    rw [abs_of_pos hpos_rhs] at hlt_abs
    exact (le_abs_self _).trans_lt hlt_abs
  have hsq_step : ∀ a : Fin 4,
      (|(t • y + (1 - t) • y') a| + e a) ^ 2 ≤ (t * (|y a| + e a) + (1 - t) * (|y' a| +
        e a)) ^ 2 := by
    intro a
    have h0a : 0 ≤ |(t • y + (1 - t) • y') a| + e a := add_nonneg (abs_nonneg _) (he a)
    exact sq_le_sq' (by linarith [hu_le a]) (hu_le a)
  have hcomb_lt :
      (t * u1 + (1 - t) * v1) ^ 2 + (t * u2 + (1 - t) * v2) ^ 2 + (t * u3 + (1 - t) * v3) ^ 2 <
        (t * (y 0 - e 0) + (1 - t) * (y' 0 - e 0)) ^ 2 := by
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    have h1t2 : 0 ≤ (1 - t) ^ 2 := sq_nonneg (1 - t)
    have h2t : 0 ≤ 2 * t * (1 - t) := by positivity
    have h1 : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 < (y 0 - e 0) ^ 2 := hy.2
    have h2 : v1 ^ 2 + v2 ^ 2 + v3 ^ 2 < (y' 0 - e 0) ^ 2 := hy'.2
    have hstrict : t ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) + (1 - t) ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) <
        t ^ 2 * (y 0 - e 0) ^ 2 + (1 - t) ^ 2 * (y' 0 - e 0) ^ 2 := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 (sq_pos_of_pos ht_pos))
          (mul_le_mul_of_nonneg_left h2.le h1t2)
    have hcross : 2 * t * (1 - t) * (u1 * v1 + u2 * v2 + u3 * v3) ≤
        2 * t * (1 - t) * ((y 0 - e 0) * (y' 0 - e 0)) :=
      mul_le_mul_of_nonneg_left hprod_lt.le h2t
    have hexp_lhs :
        (t * u1 + (1 - t) * v1) ^ 2 + (t * u2 + (1 - t) * v2) ^ 2 + (t * u3 + (1 - t) * v3) ^ 2 =
          t ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) + (1 - t) ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) +
            2 * t * (1 - t) * (u1 * v1 + u2 * v2 + u3 * v3) := by ring
    have hexp_rhs :
        (t * (y 0 - e 0) + (1 - t) * (y' 0 - e 0)) ^ 2 =
          t ^ 2 * (y 0 - e 0) ^ 2 + (1 - t) ^ 2 * (y' 0 - e 0) ^ 2 +
            2 * t * (1 - t) * ((y 0 - e 0) * (y' 0 - e 0)) := by ring
    linarith [hstrict, hcross, hexp_lhs, hexp_rhs]
  rw [h0_eq]
  have hsum_le := add_le_add (add_le_add (hsq_step 1) (hsq_step 2)) (hsq_step 3)
  dsimp [u1, u2, u3, v1, v2, v3] at hcomb_lt
  linarith

lemma m7_box_corner_cone {y_b vx vy e y_exact : Fin 4 → ℝ}
    {dx_lo dx_hi dy_lo dy_hi dx dy : ℝ}
    (he : ∀ μ, 0 ≤ e μ)
    (hdx1 : dx_lo ≤ dx) (hdx2 : dx ≤ dx_hi)
    (hdy1 : dy_lo ≤ dy) (hdy2 : dy ≤ dy_hi)
    (h00 : m7_PerturbedCone e (y_b + dx_lo • vx + dy_lo • vy))
    (h01 : m7_PerturbedCone e (y_b + dx_lo • vx + dy_hi • vy))
    (h10 : m7_PerturbedCone e (y_b + dx_hi • vx + dy_lo • vy))
    (h11 : m7_PerturbedCone e (y_b + dx_hi • vx + dy_hi • vy))
    (herr : ∀ μ, |y_exact μ - (y_b + dx • vx + dy • vy) μ| ≤ e μ) :
    y_exact ∈ forward_light_cone := by
  have hx_lt_or : dx_lo = dx_hi ∨ dx_lo < dx_hi := lt_or_eq_of_le (hdx1.trans hdx2) |>.symm
  have hy_lt_or : dy_lo = dy_hi ∨ dy_lo < dy_hi := lt_or_eq_of_le (hdy1.trans hdy2) |>.symm
  have haff : m7_PerturbedCone e (y_b + dx • vx + dy • vy) := by
    have htx : ∃ tx ∈ Set.Icc (0 : ℝ) 1, dx = tx * dx_lo + (1 - tx) * dx_hi := by
      rcases eq_or_lt_of_le (hdx1.trans hdx2) with heq | hlt
      · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩; linarith
      · refine ⟨(dx_hi - dx) / (dx_hi - dx_lo), ?_, ?_⟩
        · constructor
          · exact div_nonneg (by linarith) (by linarith)
          · rw [div_le_one (by linarith)]; linarith
        · field_simp [(by linarith : dx_hi - dx_lo ≠ 0)]; ring
    have hty : ∃ ty ∈ Set.Icc (0 : ℝ) 1, dy = ty * dy_lo + (1 - ty) * dy_hi := by
      rcases eq_or_lt_of_le (hdy1.trans hdy2) with heq | hlt
      · refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩; linarith
      · refine ⟨(dy_hi - dy) / (dy_hi - dy_lo), ?_, ?_⟩
        · constructor
          · exact div_nonneg (by linarith) (by linarith)
          · rw [div_le_one (by linarith)]; linarith
        · field_simp [(by linarith : dy_hi - dy_lo ≠ 0)]; ring
    rcases htx with ⟨tx, ⟨htx0, htx1⟩, hdx_eq⟩
    rcases hty with ⟨ty, ⟨hty0, hty1⟩, hdy_eq⟩
    have hcol0 : m7_PerturbedCone e (y_b + dx_lo • vx + dy • vy) := by
      have heq : y_b + dx_lo • vx + dy • vy =
          ty • (y_b + dx_lo • vx + dy_lo • vy) + (1 - ty) • (y_b + dx_lo • vx + dy_hi • vy) := by
        ext μ; simp [hdy_eq]; ring
      rw [heq]; exact m7_perturbedCone_conv he h00 h01 hty0 hty1
    have hcol1 : m7_PerturbedCone e (y_b + dx_hi • vx + dy • vy) := by
      have heq : y_b + dx_hi • vx + dy • vy =
          ty • (y_b + dx_hi • vx + dy_lo • vy) + (1 - ty) • (y_b + dx_hi • vx + dy_hi • vy) := by
        ext μ; simp [hdy_eq]; ring
      rw [heq]; exact m7_perturbedCone_conv he h10 h11 hty0 hty1
    have heq : y_b + dx • vx + dy • vy =
        tx • (y_b + dx_lo • vx + dy • vy) + (1 - tx) • (y_b + dx_hi • vx + dy • vy) := by
      ext μ; simp [hdx_eq]; ring
    rw [heq]
    exact m7_perturbedCone_conv he hcol0 hcol1 htx0 htx1
  let y0 := (y_b + dx • vx + dy • vy)
  have h0_diff : e 0 < y0 0 := haff.1
  have h0_pos : 0 < y_exact 0 := by
    have := (abs_le.mp (herr 0)).1
    linarith
  refine ⟨h0_pos, ?_⟩
  rw [minkowskiInner_explicit]
  have ha_sq : ∀ a : Fin 4, (y_exact a) ^ 2 ≤ (|y0 a| + e a) ^ 2 := by
    intro a
    have h1 : |y_exact a| ≤ |y0 a| + e a := by
      have htri : |y_exact a| - |y0 a| ≤ |y_exact a - y0 a| := abs_sub_abs_le_abs_sub _ _
      linarith [herr a]
    have h1' := abs_le.mp h1
    exact sq_le_sq' h1'.1 h1'.2
  have hy0_gt : y0 0 - e 0 ≤ y_exact 0 := by linarith [(abs_le.mp (herr 0)).1]
  have hsq0 : (y0 0 - e 0) ^ 2 ≤ (y_exact 0) ^ 2 :=
    sq_le_sq' (by linarith [h0_diff, h0_pos]) hy0_gt
  linarith [haff.2, ha_sq 1, ha_sq 2, ha_sq 3]

lemma m7_t_cone_interp {t : ℝ} (ht0 : 0 ≤ t) (htB : t ≤ 21 * Real.pi / 100) :
    let tB := 21 * Real.pi / 100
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

def m7_p0 (u : ℂ) : ℂ :=
  ((17 / 100 : ℂ) + (3 / 100 : ℂ) * Complex.I) * u + (9 / 200 : ℂ) * u ^ 2

def m7_p1 (u : ℂ) : ℂ :=
  ((-23 / 100 : ℂ) + (3 / 100 : ℂ) * Complex.I) * u + (9 / 200 : ℂ) * u ^ 2

def m7_gammaB (W : Fin 6 → ℂ) (u : ℂ) : Fin 6 → ℂ :=
  fun k => if k = 1 ∨ k = 5 then Complex.exp (m7_p1 u) * W k else Complex.exp (m7_p0 u) * W k

lemma m7_gammaB_zero (W : Fin 6 → ℂ) : m7_gammaB W 0 = W := by
  ext k
  dsimp [m7_gammaB, m7_p0, m7_p1]
  split_ifs <;> simp

lemma m7_gammaB_smul (a : ℂ) (W : Fin 6 → ℂ) (u : ℂ) :
    m7_gammaB (a • W) u = a • m7_gammaB W u := by
  ext k
  dsimp [m7_gammaB, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

lemma m7_contDiffOn_gammaB :
    ContDiffOn ℂ 1 (Function.uncurry m7_gammaB) (Set.univ ×ˢ Set.univ) := by
  have hp0 : ContDiff ℂ 1 m7_p0 := by
    unfold m7_p0
    exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))
  have hp1 : ContDiff ℂ 1 m7_p1 := by
    unfold m7_p1
    exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))
  refine (contDiffOn_pi.mpr fun k => ?_)
  dsimp [Function.uncurry, m7_gammaB]
  split_ifs
  · exact ((Complex.contDiff_exp.comp hp1).comp contDiff_snd).contDiffOn.mul
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).contDiff).comp
        contDiff_fst).contDiffOn
  · exact ((Complex.contDiff_exp.comp hp0).comp contDiff_snd).contDiffOn.mul
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) k).contDiff).comp
        contDiff_fst).contDiffOn

lemma m7_fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega
lemma m7_fin4_cases (μ : Fin 4) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by omega
lemma m7_fin6_cases (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega

def m7_symOppZ (sgn : ℝ) (gam tau : ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![![sgn * tau, 0, gam, 0],
    ![0, gam, 0, 0],
    ![0, -gam, 0, 0],
    ![sgn * tau, 0, -gam, 0]]

lemma m7_invariantMap4_symOppZ {sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    {gam tau w0 w1 : ℂ} (hgam : 4 * gam ^ 2 = -w1) (htau : tau ^ 2 = -(w1 / 2 - w0)) :
    invariantMap4 (m7_symOppZ sgn gam tau) =
      fun k => if k = 1 ∨ k = 5 then w1 else w0 := by
  have hsgnC : ((sgn : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
  have hγ : gam ^ 2 = -w1 / 4 := by linear_combination hgam / 4
  ext k
  rcases m7_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [invariantMap4, m7_symOppZ, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, or_self, ↓reduceIte]
    calc (((sgn : ℂ) * tau - 0) ^ 2 - (0 - gam) ^ 2 - (gam - 0) ^ 2 - (0 - 0) ^ 2)
        = (sgn : ℂ) ^ 2 * tau ^ 2 - 2 * gam ^ 2 := by ring
      _ = w0 := by rw [hsgnC, htau, hγ]; ring
  · simp only [invariantMap4, m7_symOppZ, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, or_false, ↓reduceIte]
    calc ((0 - 0) ^ 2 - (gam - -gam) ^ 2 - (0 - 0) ^ 2 - (0 - 0) ^ 2)
        = -(4 * gam ^ 2) := by ring
      _ = w1 := by rw [hgam]; ring
  · simp only [invariantMap4, m7_symOppZ, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, or_self, ↓reduceIte]
    calc ((0 - (sgn : ℂ) * tau) ^ 2 - (-gam - 0) ^ 2 - (0 - -gam) ^ 2 - (0 - 0) ^ 2)
        = (sgn : ℂ) ^ 2 * tau ^ 2 - 2 * gam ^ 2 := by ring
      _ = w0 := by rw [hsgnC, htau, hγ]; ring
  · simp only [invariantMap4, m7_symOppZ, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, or_self, ↓reduceIte]
    calc (((sgn : ℂ) * tau - 0) ^ 2 - (0 - -gam) ^ 2 - (gam - 0) ^ 2 - (0 - 0) ^ 2)
        = (sgn : ℂ) ^ 2 * tau ^ 2 - 2 * gam ^ 2 := by ring
      _ = w0 := by rw [hsgnC, htau, hγ]; ring
  · simp only [invariantMap4, m7_symOppZ, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, or_self, ↓reduceIte]
    calc ((0 - (sgn : ℂ) * tau) ^ 2 - (gam - 0) ^ 2 - (0 - -gam) ^ 2 - (0 - 0) ^ 2)
        = (sgn : ℂ) ^ 2 * tau ^ 2 - 2 * gam ^ 2 := by ring
      _ = w0 := by rw [hsgnC, htau, hγ]; ring
  · simp only [invariantMap4, m7_symOppZ, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, or_true, ↓reduceIte]
    calc (((sgn : ℂ) * tau - (sgn : ℂ) * tau) ^ 2 - (0 - 0) ^ 2 - (gam - -gam) ^ 2 - (0 - 0) ^ 2)
        = -(4 * gam ^ 2) := by ring
      _ = w1 := by rw [hgam]; ring

def m7_perm12Inv : Fin 12 → Fin 4 → Fin 4
  | 0 => mk4 0 1 2 3
  | 1 => mk4 0 1 3 2
  | 2 => mk4 0 2 1 3
  | 3 => mk4 0 3 1 2
  | 4 => mk4 0 2 3 1
  | 5 => mk4 0 3 2 1
  | 6 => mk4 1 0 2 3
  | 7 => mk4 2 0 1 3
  | 8 => mk4 2 0 3 1
  | 9 => mk4 1 2 0 3
  | 10 => mk4 2 1 0 3
  | 11 => mk4 1 2 3 0

lemma m7_perm12_left_inv (idx : Fin 12) (i : Fin 4) :
    m7_perm12Inv idx (perm12Fn idx i) = i := by
  fin_cases idx <;> fin_cases i <;> rfl

lemma m7_perm12_right_inv (idx : Fin 12) (i : Fin 4) :
    perm12Fn idx (m7_perm12Inv idx i) = i := by
  fin_cases idx <;> fin_cases i <;> rfl

def m7_perm12Equiv (idx : Fin 12) : Equiv.Perm (Fin 4) where
  toFun := perm12Fn idx
  invFun := m7_perm12Inv idx
  left_inv := m7_perm12_left_inv idx
  right_inv := m7_perm12_right_inv idx

lemma m7_zVecRawZ_eq (sgn : ℤ) (g t : ZQ2) (i : Fin 4) :
    zq4ValC (zVecRawZ sgn g t i) = m7_symOppZ (sgn : ℝ) (zqValC g) (zqValC t) i := by
  ext μ
  rcases m7_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    · simp only [zVecRawZ, m7_symOppZ, zq4ValC, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      try simp only [zqScale_spec]
      try simp only [zqNeg_spec]
      first | done | (dsimp [zqValC, zqValR]; push_cast; ring)

lemma m7_zq4Sub_eq (a b : ZQ4) (ha1 : qpos a.1.1 = true) (ha2 : qpos a.1.2 = true)
    (ha3 : qpos a.2.1.1 = true) (ha4 : qpos a.2.1.2 = true)
    (ha5 : qpos a.2.2.1.1 = true) (ha6 : qpos a.2.2.1.2 = true)
    (ha7 : qpos a.2.2.2.1 = true) (ha8 : qpos a.2.2.2.2 = true)
    (hb1 : qpos b.1.1 = true) (hb2 : qpos b.1.2 = true)
    (hb3 : qpos b.2.1.1 = true) (hb4 : qpos b.2.1.2 = true)
    (hb5 : qpos b.2.2.1.1 = true) (hb6 : qpos b.2.2.1.2 = true)
    (hb7 : qpos b.2.2.2.1 = true) (hb8 : qpos b.2.2.2.2 = true) :
    zq4ValC (zq4Sub a b) = zq4ValC a - zq4ValC b := by
  ext μ
  fin_cases μ <;>
    simp [zq4ValC, zq4Sub, zqSub_spec, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8,
      hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8]

def zq4Pos (v : ZQ4) : Prop :=
  zq2Pos v.1 ∧ zq2Pos v.2.1 ∧ zq2Pos v.2.2.1 ∧ zq2Pos v.2.2.2

lemma m7_imNeg_Lleft_eq (C00 C01 C10 C11 : ZQ2) (v : ZQ4)
    (hC00 : zq2Pos C00) (hC01 : zq2Pos C01) (hC10 : zq2Pos C10) (hC11 : zq2Pos C11)
    (hv : zq4Pos v) :
    zv4ValR (imNegZ (lLeftZ C00 C01 C10 C11 v)) =
      m7_imNeg (m7_Lleft !![zqValC C00, zqValC C01; zqValC C10, zqValC C11] (zq4ValC v)) := by
  have hi : zq2Pos ((0, 1), (1, 1)) := ⟨by decide, by decide⟩
  have hL : zq4ValC (lLeftZ C00 C01 C10 C11 v) =
      m7_Lleft !![zqValC C00, zqValC C01; zqValC C10, zqValC C11] (zq4ValC v) := by
    have hx00p := zq2Add_pos hv.1 hv.2.2.2
    have hx01p := zq2Sub_pos hv.2.1 (zq2Mul_pos hv.2.2.1 hi)
    have hx10p := zq2Add_pos hv.2.1 (zq2Mul_pos hv.2.2.1 hi)
    have hx11p := zq2Sub_pos hv.1 hv.2.2.2
    have hy00p := zq2Add_pos (zq2Mul_pos hC00 hx00p) (zq2Mul_pos hC01 hx10p)
    have hy01p := zq2Add_pos (zq2Mul_pos hC00 hx01p) (zq2Mul_pos hC01 hx11p)
    have hy10p := zq2Add_pos (zq2Mul_pos hC10 hx00p) (zq2Mul_pos hC11 hx10p)
    have hy11p := zq2Add_pos (zq2Mul_pos hC10 hx01p) (zq2Mul_pos hC11 hx11p)
    have hx00v : zqValC (zqAdd v.1 v.2.2.2) = zqValC v.1 + zqValC v.2.2.2 :=
      zq2Add_val hv.1 hv.2.2.2
    have hx01v : zqValC (zqSub v.2.1 (zqMul v.2.2.1 ((0, 1), (1, 1)))) =
        zqValC v.2.1 - zqValC v.2.2.1 * Complex.I := by
      rw [zq2Sub_val hv.2.1 (zq2Mul_pos hv.2.2.1 hi), zq2Mul_val hv.2.2.1 hi]
      simp [zqValC, zqValR]
    have hx10v : zqValC (zqAdd v.2.1 (zqMul v.2.2.1 ((0, 1), (1, 1)))) =
        zqValC v.2.1 + zqValC v.2.2.1 * Complex.I := by
      rw [zq2Add_val hv.2.1 (zq2Mul_pos hv.2.2.1 hi), zq2Mul_val hv.2.2.1 hi]
      simp [zqValC, zqValR]
    have hx11v : zqValC (zqSub v.1 v.2.2.2) = zqValC v.1 - zqValC v.2.2.2 :=
      zq2Sub_val hv.1 hv.2.2.2
    ext μ
    dsimp [lLeftZ, m7_Lleft, spinor_to_vec, vec_to_spinor, zq4ValC]
    rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl
    · simp only [Matrix.cons_val_zero]
      rw [zqScale_spec, zq2Add_val hy00p hy11p,
        zq2Add_val (zq2Mul_pos hC00 hx00p) (zq2Mul_pos hC01 hx10p),
        zq2Add_val (zq2Mul_pos hC10 hx01p) (zq2Mul_pos hC11 hx11p),
        zq2Mul_val hC00 hx00p, zq2Mul_val hC01 hx10p, zq2Mul_val hC10 hx01p, zq2Mul_val hC11 hx11p,
        hx00v, hx01v, hx10v, hx11v]
      simp [zqValR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [zqScale_spec, zq2Add_val hy01p hy10p,
        zq2Add_val (zq2Mul_pos hC00 hx01p) (zq2Mul_pos hC01 hx11p),
        zq2Add_val (zq2Mul_pos hC10 hx00p) (zq2Mul_pos hC11 hx10p),
        zq2Mul_val hC00 hx01p, zq2Mul_val hC01 hx11p, zq2Mul_val hC10 hx00p, zq2Mul_val hC11 hx10p,
        hx00v, hx01v, hx10v, hx11v]
      simp [zqValR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    · simp only [Matrix.cons_val]
      rw [zq2Mul_val (⟨by decide, by decide⟩ : zq2Pos ((0, 1), (1, 2))) (zq2Sub_pos hy01p hy10p),
        zq2Sub_val hy01p hy10p, zq2Add_val (zq2Mul_pos hC00 hx01p) (zq2Mul_pos hC01 hx11p),
        zq2Add_val (zq2Mul_pos hC10 hx00p) (zq2Mul_pos hC11 hx10p),
        zq2Mul_val hC00 hx01p, zq2Mul_val hC01 hx11p, zq2Mul_val hC10 hx00p, zq2Mul_val hC11 hx10p,
        hx00v, hx01v, hx10v, hx11v]
      simp [zqValC, zqValR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
    · simp only [Matrix.cons_val]
      rw [zqScale_spec, zq2Sub_val hy00p hy11p,
        zq2Add_val (zq2Mul_pos hC00 hx00p) (zq2Mul_pos hC01 hx10p),
        zq2Add_val (zq2Mul_pos hC10 hx01p) (zq2Mul_pos hC11 hx11p),
        zq2Mul_val hC00 hx00p, zq2Mul_val hC01 hx10p, zq2Mul_val hC10 hx01p, zq2Mul_val hC11 hx11p,
        hx00v, hx01v, hx10v, hx11v]
      simp [zqValR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; ring
  ext ν
  have hLν : (zq4ValC (lLeftZ C00 C01 C10 C11 v) ν).im =
      (m7_Lleft !![zqValC C00, zqValC C01; zqValC C10, zqValC C11] (zq4ValC v) ν).im :=
    congrArg (fun f => (f ν).im) hL
  rcases m7_fin4_cases ν with rfl | rfl | rfl | rfl <;>
    · simp only [zv4ValR, imNegZ, m7_imNeg, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [← hLν]
      simp [zq4ValC, zqValC, qneg_spec]

lemma m7_expT4Z_eq {z : ZQ2} (hz : zq2Pos z) :
    zq2Pos (expT4Z z) ∧ zqValC (expT4Z z) = m7_expT4 (zqValC z) := by
  have hz2 := zq2Mul_pos hz hz
  have hz3 := zq2Mul_pos hz2 hz
  have hz4 := zq2Mul_pos hz3 hz
  have h1 : zq2Pos ((1, 1), (0, 1)) := ⟨by decide, by decide⟩
  have h24 := zq2Scale_pos (by decide : qpos (1, 24) = true) hz4
  have h6 := zq2Scale_pos (by decide : qpos (1, 6) = true) hz3
  have h2 := zq2Scale_pos (by decide : qpos (1, 2) = true) hz2
  have hs1 := zq2Add_pos h6 h24
  have hs2 := zq2Add_pos h2 hs1
  have hs3 := zq2Add_pos hz hs2
  refine ⟨zq2Add_pos h1 hs3, ?_⟩
  dsimp [expT4Z, m7_expT4]
  rw [zq2Add_val h1 hs3, zq2Add_val hz hs2, zq2Add_val h2 hs1, zq2Add_val h6 h24,
    zqScale_spec, zqScale_spec, zqScale_spec,
    zq2Mul_val hz3 hz, zq2Mul_val hz2 hz, zq2Mul_val hz hz]
  have hc1 : zqValC ((1, 1), (0, 1)) = 1 := by simp [zqValC, zqValR]
  have hc2 : ((zqValR (1, 2) : ℝ) : ℂ) = 1 / 2 := by simp [zqValR]
  have hc6 : ((zqValR (1, 6) : ℝ) : ℂ) = 1 / 6 := by simp [zqValR]
  have hc24 : ((zqValR (1, 24) : ℝ) : ℂ) = 1 / 24 := by simp [zqValR]
  rw [hc1, hc2, hc6, hc24]
  ring

lemma m7_zVecRawZ_pos (sgn : ℤ) {g t : ZQ2} (hg : zq2Pos g) (ht : zq2Pos t) (i : Fin 4) :
    zq4Pos (zVecRawZ sgn g t i) := by
  have hz0 : zq2Pos ((0, 1), (0, 1)) := ⟨by decide, by decide⟩
  have hst : zq2Pos (zqScale (sgn, 1) t) := zq2Scale_pos (by simp [qpos] : qpos (sgn, 1) = true) ht
  rcases m7_fin4_cases i with rfl | rfl | rfl | rfl
  · exact ⟨hst, hz0, hg, hz0⟩
  · exact ⟨hz0, hg, hz0, hz0⟩
  · exact ⟨hz0, zq2Neg_pos hg, hz0, hz0⟩
  · exact ⟨hst, hz0, zq2Neg_pos hg, hz0⟩

lemma m7_zq4Sub_pos {a b : ZQ4} (ha : zq4Pos a) (hb : zq4Pos b) : zq4Pos (zq4Sub a b) :=
  ⟨zq2Sub_pos ha.1 hb.1, zq2Sub_pos ha.2.1 hb.2.1,
   zq2Sub_pos ha.2.2.1 hb.2.2.1, zq2Sub_pos ha.2.2.2 hb.2.2.2⟩

lemma m7_zq4MulPh_pos {ph : ZQ2} {v : ZQ4} (hph : zq2Pos ph) (hv : zq4Pos v) :
    zq4Pos (zq4MulPh ph v) :=
  ⟨zq2Mul_pos hph hv.1, zq2Mul_pos hph hv.2.1,
   zq2Mul_pos hph hv.2.2.1, zq2Mul_pos hph hv.2.2.2⟩

lemma m7_zq4MulPh_val {ph : ZQ2} {v : ZQ4} (hph : zq2Pos ph) (hv : zq4Pos v) :
    zq4ValC (zq4MulPh ph v) = zqValC ph • zq4ValC v := by
  ext μ
  fin_cases μ <;> simp [zq4ValC, zq4MulPh, zq2Mul_val hph hv.1, zq2Mul_val hph hv.2.1,
    zq2Mul_val hph hv.2.2.1, zq2Mul_val hph hv.2.2.2]

lemma m7_zDiffZ_eq (sgn : ℤ) (pidx : Fin 12) {g t : ZQ2} (hg : zq2Pos g) (ht : zq2Pos t)
    (j : Fin 3) :
    zq4Pos (zDiffZ sgn pidx g t j) ∧
    zq4ValC (zDiffZ sgn pidx g t j) =
      m7_symOppZ (sgn : ℝ) (zqValC g) (zqValC t) (m7_perm12Equiv pidx ⟨j.val, by omega⟩) -
      m7_symOppZ (sgn : ℝ) (zqValC g) (zqValC t) (m7_perm12Equiv pidx ⟨j.val + 1, by omega⟩) := by
  have ha := m7_zVecRawZ_pos sgn hg ht (perm12Fn pidx ⟨j.val, by omega⟩)
  have hb := m7_zVecRawZ_pos sgn hg ht (perm12Fn pidx ⟨j.val + 1, by omega⟩)
  refine ⟨m7_zq4Sub_pos ha hb, ?_⟩
  dsimp [zDiffZ]
  rw [m7_zq4Sub_eq _ _ ha.1.1 ha.1.2 ha.2.1.1 ha.2.1.2 ha.2.2.1.1 ha.2.2.1.2 ha.2.2.2.1 ha.2.2.2.2
    hb.1.1 hb.1.2 hb.2.1.1 hb.2.1.2 hb.2.2.1.1 hb.2.2.1.2 hb.2.2.2.1 hb.2.2.2.2]
  rw [m7_zVecRawZ_eq, m7_zVecRawZ_eq]
  rfl

def m7_AZ (c : M7CertZ) : Fin 4 → Fin 4 → ZQ :=
  ![![c.a00, c.a01, c.a02, c.a03],
    ![c.a10, c.a11, c.a12, c.a13],
    ![c.a20, c.a21, c.a22, c.a23],
    ![c.a30, c.a31, c.a32, c.a33]]

structure M7PosData (c : M7CertZ) : Prop where
  hx0 : qpos c.x0 = true
  hx1 : qpos c.x1 = true
  hy0 : qpos c.y0 = true
  hy1 : qpos c.y1 = true
  huc : zq2Pos c.uc
  hr_q : qpos c.r_q = true
  hr_q_pos : 0 < zqValR c.r_q
  hc00 : zq2Pos c.c00
  hc01 : zq2Pos c.c01
  hc10 : zq2Pos c.c10
  hc11 : zq2Pos c.c11
  hsg : zq2Pos c.sg
  hst : zq2Pos c.st
  hw0 : zq2Pos c.w0
  hw1 : zq2Pos c.w1
  hdg : zq2Pos c.dg
  hdt : zq2Pos c.dt
  hm_p0 : qpos c.m_p0 = true
  hm_p1 : qpos c.m_p1 = true
  hm_dp0 : qpos c.m_dp0 = true
  hm_dp1 : qpos c.m_dp1 = true
  hdw0 : qpos c.dw0 = true
  hdw1 : qpos c.dw1 = true
  hm_w0 : qpos c.m_w0 = true
  hm_w1 : qpos c.m_w1 = true
  hew0 : qpos c.ew0 = true
  hew1 : qpos c.ew1 = true
  hsg_re : qpos c.sg_re = true
  hst_re : qpos c.st_re = true
  hsg_mag : qpos c.sg_mag = true
  hst_mag : qpos c.st_mag = true
  hres_g : qpos c.res_g = true
  hres_t : qpos c.res_t = true
  hddg : qpos c.ddg = true
  hddt : qpos c.ddt = true
  heg : qpos c.eg = true
  het : qpos c.et = true
  ha_pos : ∀ ν μ, qpos (m7_AZ c ν μ) = true
  ha_nn : ∀ ν μ, 0 ≤ zqValR (m7_AZ c ν μ)
  hey00 : qpos c.ey00 = true
  hey01 : qpos c.ey01 = true
  hey02 : qpos c.ey02 = true
  hey03 : qpos c.ey03 = true
  heyB0 : qpos c.eyB0 = true
  heyB1 : qpos c.eyB1 = true
  heyB2 : qpos c.eyB2 = true
  heyB3 : qpos c.eyB3 = true
  hsgn : (c.sgn : ℝ) ^ 2 = 1
  hm_p0_nn : 0 ≤ zqValR c.m_p0
  hm_p0_le1 : zqValR c.m_p0 ≤ 1
  hm_p1_nn : 0 ≤ zqValR c.m_p1
  hm_p1_le1 : zqValR c.m_p1 ≤ 1
  hm_dp0_nn : 0 ≤ zqValR c.m_dp0
  hm_dp1_nn : 0 ≤ zqValR c.m_dp1
  hdw0_nn : 0 ≤ zqValR c.dw0
  hdw1_nn : 0 ≤ zqValR c.dw1
  hm_w0_nn : 0 ≤ zqValR c.m_w0
  hm_w1_nn : 0 ≤ zqValR c.m_w1
  hew0_nn : 0 ≤ zqValR c.ew0
  hew1_nn : 0 ≤ zqValR c.ew1
  hsg_re_pos : 0 < zqValR c.sg.1
  hst_re_pos : 0 < zqValR c.st.1
  hsg_re_lb_pos : 0 < zqValR c.sg_re
  hst_re_lb_pos : 0 < zqValR c.st_re
  hsg_mag_pos : 0 < zqValR c.sg_mag
  hst_mag_pos : 0 < zqValR c.st_mag
  hres_g_nn : 0 ≤ zqValR c.res_g
  hres_t_nn : 0 ≤ zqValR c.res_t
  hddg_nn : 0 ≤ zqValR c.ddg
  hddt_nn : 0 ≤ zqValR c.ddt
  heg_nn : 0 ≤ zqValR c.eg
  het_nn : 0 ≤ zqValR c.et
  hey00_nn : 0 ≤ zqValR c.ey00
  hey01_nn : 0 ≤ zqValR c.ey01
  hey02_nn : 0 ≤ zqValR c.ey02
  hey03_nn : 0 ≤ zqValR c.ey03
  heyB0_nn : 0 ≤ zqValR c.eyB0
  heyB1_nn : 0 ≤ zqValR c.eyB1
  heyB2_nn : 0 ≤ zqValR c.eyB2
  heyB3_nn : 0 ≤ zqValR c.eyB3

lemma m7_checkPos_data {c : M7CertZ} (h : m7_checkPos c = true) : M7PosData c := by
  simp only [m7_checkPos, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] at h
  rcases h with ⟨
    hx0, hx1, hy0, hy1,
    huc1, huc2, hr_q,
    hc001, hc002, hc011, hc012,
    hc101, hc102, hc111, hc112,
    hsg1, hsg2, hst1, hst2,
    hw01, hw02, hw11, hw12,
    hdg1, hdg2, hdt1, hdt2,
    hm_p0, hm_p1, hm_dp0, hm_dp1,
    hdw0, hdw1, hm_w0, hm_w1, hew0, hew1,
    hsg_re, hst_re, hsg_mag, hst_mag,
    hres_g, hres_t, hddg, hddt, heg, het,
    ha00, ha01, ha02, ha03,
    ha10, ha11, ha12, ha13,
    ha20, ha21, ha22, ha23,
    ha30, ha31, ha32, ha33,
    hey00, hey01, hey02, hey03,
    heyB0, heyB1, heyB2, heyB3,
    hsgn_or,
    _, _, hr_q_pos_chk,
    hm_p0_nn_chk, hm_p0_le1_chk, hm_p1_nn_chk, hm_p1_le1_chk,
    hm_dp0_nn_chk, hm_dp1_nn_chk, hdw0_nn_chk, hdw1_nn_chk,
    hm_w0_nn_chk, hm_w1_nn_chk, hew0_nn_chk, hew1_nn_chk,
    hsg_re_chk, hst_re_chk, hsg_re_lb_chk, hst_re_lb_chk,
    hsg_mag_chk, hst_mag_chk,
    hres_g_chk, hres_t_chk, hddg_chk, hddt_chk,
    heg_chk, het_chk,
    ha00_nn, ha01_nn, ha02_nn, ha03_nn,
    ha10_nn, ha11_nn, ha12_nn, ha13_nn,
    ha20_nn, ha21_nn, ha22_nn, ha23_nn,
    ha30_nn, ha31_nn, ha32_nn, ha33_nn,
    hey00_nn, hey01_nn, hey02_nn, hey03_nn,
    heyB0_nn, heyB1_nn, heyB2_nn, heyB3_nn⟩
  have hz01 : zqValR (0, 1) = 0 := by simp [zqValR]
  have hz11 : zqValR (1, 1) = 1 := by simp [zqValR]
  have hp01 : qpos (0, 1) = true := by decide
  have hp11 : qpos (1, 1) = true := by decide
  refine
    { hx0 := hx0, hx1 := hx1, hy0 := hy0, hy1 := hy1
      huc := ⟨huc1, huc2⟩, hr_q := hr_q
      hr_q_pos := by simpa [hz01] using qlt_spec hp01 hr_q hr_q_pos_chk
      hc00 := ⟨hc001, hc002⟩, hc01 := ⟨hc011, hc012⟩
      hc10 := ⟨hc101, hc102⟩, hc11 := ⟨hc111, hc112⟩
      hsg := ⟨hsg1, hsg2⟩, hst := ⟨hst1, hst2⟩
      hw0 := ⟨hw01, hw02⟩, hw1 := ⟨hw11, hw12⟩
      hdg := ⟨hdg1, hdg2⟩, hdt := ⟨hdt1, hdt2⟩
      hm_p0 := hm_p0, hm_p1 := hm_p1, hm_dp0 := hm_dp0, hm_dp1 := hm_dp1
      hdw0 := hdw0, hdw1 := hdw1, hm_w0 := hm_w0, hm_w1 := hm_w1, hew0 := hew0, hew1 := hew1
      hsg_re := hsg_re, hst_re := hst_re, hsg_mag := hsg_mag, hst_mag := hst_mag
      hres_g := hres_g, hres_t := hres_t, hddg := hddg, hddt := hddt, heg := heg, het := het
      ha_pos := fun ν μ => by
        rcases m7_fin4_cases ν with rfl | rfl | rfl | rfl <;>
          rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;>
          simp [m7_AZ, ha00, ha01, ha02, ha03, ha10, ha11, ha12, ha13,
            ha20, ha21, ha22, ha23, ha30, ha31, ha32, ha33]
      ha_nn := fun ν μ => by
        rcases m7_fin4_cases ν with rfl | rfl | rfl | rfl <;>
          rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;>
          simp only [m7_AZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          first
          | simpa [hz01] using qle_spec hp01 ha00 ha00_nn
          | simpa [hz01] using qle_spec hp01 ha01 ha01_nn
          | simpa [hz01] using qle_spec hp01 ha02 ha02_nn
          | simpa [hz01] using qle_spec hp01 ha03 ha03_nn
          | simpa [hz01] using qle_spec hp01 ha10 ha10_nn
          | simpa [hz01] using qle_spec hp01 ha11 ha11_nn
          | simpa [hz01] using qle_spec hp01 ha12 ha12_nn
          | simpa [hz01] using qle_spec hp01 ha13 ha13_nn
          | simpa [hz01] using qle_spec hp01 ha20 ha20_nn
          | simpa [hz01] using qle_spec hp01 ha21 ha21_nn
          | simpa [hz01] using qle_spec hp01 ha22 ha22_nn
          | simpa [hz01] using qle_spec hp01 ha23 ha23_nn
          | simpa [hz01] using qle_spec hp01 ha30 ha30_nn
          | simpa [hz01] using qle_spec hp01 ha31 ha31_nn
          | simpa [hz01] using qle_spec hp01 ha32 ha32_nn
          | simpa [hz01] using qle_spec hp01 ha33 ha33_nn
      hey00 := hey00, hey01 := hey01, hey02 := hey02, hey03 := hey03
      heyB0 := heyB0, heyB1 := heyB1, heyB2 := heyB2, heyB3 := heyB3
      hsgn := by rcases hsgn_or with hs | hs <;> simp [hs]
      hm_p0_nn := by simpa [hz01] using qle_spec hp01 hm_p0 hm_p0_nn_chk
      hm_p0_le1 := by simpa [hz11] using qle_spec hm_p0 hp11 hm_p0_le1_chk
      hm_p1_nn := by simpa [hz01] using qle_spec hp01 hm_p1 hm_p1_nn_chk
      hm_p1_le1 := by simpa [hz11] using qle_spec hm_p1 hp11 hm_p1_le1_chk
      hm_dp0_nn := by simpa [hz01] using qle_spec hp01 hm_dp0 hm_dp0_nn_chk
      hm_dp1_nn := by simpa [hz01] using qle_spec hp01 hm_dp1 hm_dp1_nn_chk
      hdw0_nn := by simpa [hz01] using qle_spec hp01 hdw0 hdw0_nn_chk
      hdw1_nn := by simpa [hz01] using qle_spec hp01 hdw1 hdw1_nn_chk
      hm_w0_nn := by simpa [hz01] using qle_spec hp01 hm_w0 hm_w0_nn_chk
      hm_w1_nn := by simpa [hz01] using qle_spec hp01 hm_w1 hm_w1_nn_chk
      hew0_nn := by simpa [hz01] using qle_spec hp01 hew0 hew0_nn_chk
      hew1_nn := by simpa [hz01] using qle_spec hp01 hew1 hew1_nn_chk
      hsg_re_pos := by simpa [hz01] using qlt_spec hp01 hsg1 hsg_re_chk
      hst_re_pos := by simpa [hz01] using qlt_spec hp01 hst1 hst_re_chk
      hsg_re_lb_pos := by simpa [hz01] using qlt_spec hp01 hsg_re hsg_re_lb_chk
      hst_re_lb_pos := by simpa [hz01] using qlt_spec hp01 hst_re hst_re_lb_chk
      hsg_mag_pos := by simpa [hz01] using qlt_spec hp01 hsg_mag hsg_mag_chk
      hst_mag_pos := by simpa [hz01] using qlt_spec hp01 hst_mag hst_mag_chk
      hres_g_nn := by simpa [hz01] using qle_spec hp01 hres_g hres_g_chk
      hres_t_nn := by simpa [hz01] using qle_spec hp01 hres_t hres_t_chk
      hddg_nn := by simpa [hz01] using qle_spec hp01 hddg hddg_chk
      hddt_nn := by simpa [hz01] using qle_spec hp01 hddt hddt_chk
      heg_nn := by simpa [hz01] using qle_spec hp01 heg heg_chk
      het_nn := by simpa [hz01] using qle_spec hp01 het het_chk
      hey00_nn := by simpa [hz01] using qle_spec hp01 hey00 hey00_nn
      hey01_nn := by simpa [hz01] using qle_spec hp01 hey01 hey01_nn
      hey02_nn := by simpa [hz01] using qle_spec hp01 hey02 hey02_nn
      hey03_nn := by simpa [hz01] using qle_spec hp01 hey03 hey03_nn
      heyB0_nn := by simpa [hz01] using qle_spec hp01 heyB0 heyB0_nn
      heyB1_nn := by simpa [hz01] using qle_spec hp01 heyB1 heyB1_nn
      heyB2_nn := by simpa [hz01] using qle_spec hp01 heyB2 heyB2_nn
      heyB3_nn := by simpa [hz01] using qle_spec hp01 heyB3 heyB3_nn }

lemma m7_checkCorners_sound {c : M7CertZ} {ph : ZQ2} {ey : ZV4}
    (pd : M7PosData c) (hph : zq2Pos ph)
    (hchk : m7_checkCorners c ph ey = true)
    (hey0 : qpos ey.1 = true) (hey1 : qpos ey.2.1 = true)
    (hey2 : qpos ey.2.2.1 = true) (hey3 : qpos ey.2.2.2 = true)
    (hey0_nn : 0 ≤ zqValR ey.1) (hey1_nn : 0 ≤ zqValR ey.2.1)
    (hey2_nn : 0 ≤ zqValR ey.2.2.1) (hey3_nn : 0 ≤ zqValR ey.2.2.2)
    {dx dy : ℝ} (hdx1 : zqValR (qsub c.x0 c.uc.1) ≤ dx) (hdx2 : dx ≤ zqValR (qsub c.x1 c.uc.1))
    (hdy1 : zqValR (qsub c.y0 c.uc.2) ≤ dy) (hdy2 : dy ≤ zqValR (qsub c.y1 c.uc.2))
    (j : Fin 3)
    {Cmat : Matrix (Fin 2) (Fin 2) ℂ}
    (hCmat : Cmat = !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11])
    {v_exact : Fin 4 → ℂ}
    (herr : ∀ ν, |m7_imNeg (m7_Lleft Cmat v_exact) ν -
        (m7_imNeg (m7_Lleft Cmat (zqValC ph • zq4ValC (zDiffZ c.sgn c.permIdx (zqScale (1,
          2) c.sg) (zqMul ((0, 1), (1, 1)) c.st) j))) +
         dx • m7_imNeg (m7_Lleft Cmat (zqValC ph • zq4ValC (zDiffZ c.sgn c.permIdx c.dg c.dt j))) +
         dy • m7_imNeg (m7_Lleft Cmat ((Complex.I *
           zqValC ph) • zq4ValC (zDiffZ c.sgn c.permIdx c.dg c.dt j)))) ν| ≤
        zv4ValR ey ν) :
    m7_imNeg (m7_Lleft Cmat v_exact) ∈ forward_light_cone := by
  let gam := zqScale (1, 2) c.sg
  let tau := zqMul ((0, 1), (1, 1)) c.st
  have hgam_p : zq2Pos gam := zq2Scale_pos (by decide) pd.hsg
  have htau_p : zq2Pos tau := zq2Mul_pos ⟨by decide, by decide⟩ pd.hst
  have hdc_p : zq4Pos (zDiffZ c.sgn c.permIdx gam tau j) :=
    (m7_zDiffZ_eq c.sgn c.permIdx hgam_p htau_p j).1
  have hddc_p : zq4Pos (zDiffZ c.sgn c.permIdx c.dg c.dt j) :=
    (m7_zDiffZ_eq c.sgn c.permIdx pd.hdg pd.hdt j).1
  have hi_p : zq2Pos ((0, 1), (1, 1)) := ⟨by decide, by decide⟩
  have hiph_p : zq2Pos (zqMul ((0, 1), (1, 1)) ph) := zq2Mul_pos hi_p hph
  have hiph_val : zqValC (zqMul ((0, 1), (1, 1)) ph) = Complex.I * zqValC ph := by
    rw [zq2Mul_val hi_p hph]
    simp [zqValC, zqValR]
  let dc := zDiffZ c.sgn c.permIdx gam tau j
  let ddc := zDiffZ c.sgn c.permIdx c.dg c.dt j
  let ybZ := imNegZ (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh ph dc))
  let vxZ := imNegZ (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh ph ddc))
  let vyZ := imNegZ (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh (zqMul ((0, 1), (1, 1)) ph) ddc))
  have hyb_eq : zv4ValR ybZ = m7_imNeg (m7_Lleft Cmat (zqValC ph • zq4ValC dc)) := by
    rw [hCmat, m7_imNeg_Lleft_eq _ _ _ _ _ pd.hc00 pd.hc01 pd.hc10 pd.hc11
      (m7_zq4MulPh_pos hph hdc_p), m7_zq4MulPh_val hph hdc_p]
  have hvx_eq : zv4ValR vxZ = m7_imNeg (m7_Lleft Cmat (zqValC ph • zq4ValC ddc)) := by
    rw [hCmat, m7_imNeg_Lleft_eq _ _ _ _ _ pd.hc00 pd.hc01 pd.hc10 pd.hc11
      (m7_zq4MulPh_pos hph hddc_p), m7_zq4MulPh_val hph hddc_p]
  have hvy_eq : zv4ValR vyZ = m7_imNeg (m7_Lleft Cmat ((Complex.I * zqValC ph) • zq4ValC ddc)) := by
    rw [hCmat, m7_imNeg_Lleft_eq _ _ _ _ _ pd.hc00 pd.hc01 pd.hc10 pd.hc11
      (m7_zq4MulPh_pos hiph_p hddc_p), m7_zq4MulPh_val hiph_p hddc_p, hiph_val]
  have h_pos_lLeft : ∀ {w : ZQ4}, zq4Pos w →
      let res := imNegZ (lLeftZ c.c00 c.c01 c.c10 c.c11 w)
      qpos res.1 = true ∧ qpos res.2.1 = true ∧ qpos res.2.2.1 = true ∧ qpos res.2.2.2 = true := by
    intro w hw
    have hp_i : zq2Pos ((0, 1), (1, 1)) := ⟨by decide, by decide⟩
    have hx00 := zq2Add_pos hw.1 hw.2.2.2
    have hx01 := zq2Sub_pos hw.2.1 (zq2Mul_pos hw.2.2.1 hp_i)
    have hx10 := zq2Add_pos hw.2.1 (zq2Mul_pos hw.2.2.1 hp_i)
    have hx11 := zq2Sub_pos hw.1 hw.2.2.2
    have hy00 := zq2Add_pos (zq2Mul_pos pd.hc00 hx00) (zq2Mul_pos pd.hc01 hx10)
    have hy01 := zq2Add_pos (zq2Mul_pos pd.hc00 hx01) (zq2Mul_pos pd.hc01 hx11)
    have hy10 := zq2Add_pos (zq2Mul_pos pd.hc10 hx00) (zq2Mul_pos pd.hc11 hx10)
    have hy11 := zq2Add_pos (zq2Mul_pos pd.hc10 hx01) (zq2Mul_pos pd.hc11 hx11)
    have hr0 := zq2Scale_pos (by decide : qpos (1, 2) = true) (zq2Add_pos hy00 hy11)
    have hr1 := zq2Scale_pos (by decide : qpos (1, 2) = true) (zq2Add_pos hy01 hy10)
    have hr2 := zq2Mul_pos (⟨by decide, by decide⟩ : zq2Pos ((0, 1), (1, 2))) (zq2Sub_pos hy01 hy10)
    have hr3 := zq2Scale_pos (by decide : qpos (1, 2) = true) (zq2Sub_pos hy00 hy11)
    exact ⟨qneg_pos hr0.2, qneg_pos hr1.2, qneg_pos hr2.2, qneg_pos hr3.2⟩
  have hybp := h_pos_lLeft (m7_zq4MulPh_pos hph hdc_p)
  have hvxp := h_pos_lLeft (m7_zq4MulPh_pos hph hddc_p)
  have hvyp := h_pos_lLeft (m7_zq4MulPh_pos hiph_p hddc_p)
  have hcorner_sound : ∀ {qx qy : ZQ}, qpos qx = true → qpos qy = true →
      m7_cornerConeZ ybZ vxZ vyZ ey qx qy = true →
      m7_PerturbedCone (zv4ValR ey)
        (zv4ValR ybZ + zqValR qx • zv4ValR vxZ + zqValR qy • zv4ValR vyZ) := by
    intro qx qy hqx hqy hcc
    dsimp [m7_cornerConeZ] at hcc
    rw [Bool.and_eq_true] at hcc
    have hy0p := qadd_pos hybp.1 (qadd_pos (qmul_pos hqx hvxp.1) (qmul_pos hqy hvyp.1))
    have hy1p := qadd_pos hybp.2.1 (qadd_pos (qmul_pos hqx hvxp.2.1) (qmul_pos hqy hvyp.2.1))
    have hy2p := qadd_pos hybp.2.2.1 (qadd_pos (qmul_pos hqx hvxp.2.2.1) (qmul_pos hqy hvyp.2.2.1))
    have hy3p := qadd_pos hybp.2.2.2 (qadd_pos (qmul_pos hqx hvxp.2.2.2) (qmul_pos hqy hvyp.2.2.2))
    have hlt0 := qlt_spec hey0 hy0p hcc.1
    have hlt_sq := qlt_spec
      (qadd_pos (qadd_pos (qsq_pos (qadd_pos (qabs_pos hy1p) hey1))
        (qsq_pos (qadd_pos (qabs_pos hy2p) hey2))) (qsq_pos (qadd_pos (qabs_pos hy3p) hey3)))
      (qsq_pos (qsub_pos hy0p hey0)) hcc.2
    rw [qadd_spec hybp.1 (qadd_pos (qmul_pos hqx hvxp.1) (qmul_pos hqy hvyp.1)),
      qadd_spec (qmul_pos hqx hvxp.1) (qmul_pos hqy hvyp.1), qmul_spec, qmul_spec] at hlt0
    dsimp only [m7_PerturbedCone]
    simp only [zv4ValR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by dsimp only [ybZ, vxZ, vyZ] at *; linarith [hlt0], ?_⟩
    rw [qadd_spec (qadd_pos (qsq_pos (qadd_pos (qabs_pos hy1p) hey1))
        (qsq_pos (qadd_pos (qabs_pos hy2p) hey2))) (qsq_pos (qadd_pos (qabs_pos hy3p) hey3)),
      qadd_spec (qsq_pos (qadd_pos (qabs_pos hy1p) hey1)) (qsq_pos (qadd_pos (qabs_pos hy2p) hey2)),
      qsq_spec, qsq_spec, qsq_spec, qsq_spec, qsub_spec hy0p hey0,
      qadd_spec (qabs_pos hy1p) hey1, qadd_spec (qabs_pos hy2p) hey2,
        qadd_spec (qabs_pos hy3p) hey3,
      qabs_spec hy1p, qabs_spec hy2p, qabs_spec hy3p,
      qadd_spec hybp.1 (qadd_pos (qmul_pos hqx hvxp.1) (qmul_pos hqy hvyp.1)),
      qadd_spec (qmul_pos hqx hvxp.1) (qmul_pos hqy hvyp.1),
      qadd_spec hybp.2.1 (qadd_pos (qmul_pos hqx hvxp.2.1) (qmul_pos hqy hvyp.2.1)),
      qadd_spec (qmul_pos hqx hvxp.2.1) (qmul_pos hqy hvyp.2.1),
      qadd_spec hybp.2.2.1 (qadd_pos (qmul_pos hqx hvxp.2.2.1) (qmul_pos hqy hvyp.2.2.1)),
      qadd_spec (qmul_pos hqx hvxp.2.2.1) (qmul_pos hqy hvyp.2.2.1),
      qadd_spec hybp.2.2.2 (qadd_pos (qmul_pos hqx hvxp.2.2.2) (qmul_pos hqy hvyp.2.2.2)),
      qadd_spec (qmul_pos hqx hvxp.2.2.2) (qmul_pos hqy hvyp.2.2.2)] at hlt_sq
    dsimp only [ybZ, vxZ, vyZ] at *
    simpa [qmul_spec, add_assoc] using hlt_sq
  have hdxlo_p := qsub_pos pd.hx0 pd.huc.1
  have hdxhi_p := qsub_pos pd.hx1 pd.huc.1
  have hdylo_p := qsub_pos pd.hy0 pd.huc.2
  have hdyhi_p := qsub_pos pd.hy1 pd.huc.2
  dsimp [m7_checkCorners] at hchk
  simp only [Bool.and_eq_true] at hchk
  have hcj : m7_cornerConeZ ybZ vxZ vyZ ey (qsub c.x0 c.uc.1) (qsub c.y0 c.uc.2) = true ∧
      m7_cornerConeZ ybZ vxZ vyZ ey (qsub c.x0 c.uc.1) (qsub c.y1 c.uc.2) = true ∧
      m7_cornerConeZ ybZ vxZ vyZ ey (qsub c.x1 c.uc.1) (qsub c.y0 c.uc.2) = true ∧
      m7_cornerConeZ ybZ vxZ vyZ ey (qsub c.x1 c.uc.1) (qsub c.y1 c.uc.2) = true := by
    fin_cases j
    · exact ⟨hchk.1.1.1.1.1, hchk.1.1.1.1.2, hchk.1.1.1.2, hchk.1.1.2⟩
    · exact ⟨hchk.1.2.1.1.1, hchk.1.2.1.1.2, hchk.1.2.1.2, hchk.1.2.2⟩
    · exact ⟨hchk.2.1.1.1, hchk.2.1.1.2, hchk.2.1.2, hchk.2.2⟩
  have h00 := hcorner_sound hdxlo_p hdylo_p hcj.1
  have h01 := hcorner_sound hdxlo_p hdyhi_p hcj.2.1
  have h10 := hcorner_sound hdxhi_p hdylo_p hcj.2.2.1
  have h11 := hcorner_sound hdxhi_p hdyhi_p hcj.2.2.2
  rw [hyb_eq, hvx_eq, hvy_eq] at h00 h01 h10 h11
  have he_nn : ∀ ν, 0 ≤ zv4ValR ey ν := by
    intro ν; rcases m7_fin4_cases ν with rfl | rfl | rfl | rfl <;> simpa [zv4ValR]
  exact m7_box_corner_cone he_nn hdx1 hdx2 hdy1 hdy2 h00 h01 h10 h11 herr

lemma m7_checkA_sound {c : M7CertZ}
    (hc00 : zq2Pos c.c00) (hc01 : zq2Pos c.c01) (hc10 : zq2Pos c.c10) (hc11 : zq2Pos c.c11)
    (hA_p : ∀ ν μ, qpos (m7_AZ c ν μ) = true)
    (hA_chk : m7_checkA c = true) :
    ∀ ν μ : Fin 4,
      (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
        (Pi.single μ (1 : ℂ))) ν) ^ 2 +
      (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
        (Complex.I • Pi.single μ (1 : ℂ))) ν) ^ 2 ≤ (zqValR (m7_AZ c ν μ)) ^ 2 := by
  let e0 : ZQ4 := (((1, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)))
  let e1 : ZQ4 := (((0, 1), (0, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)))
  let e2 : ZQ4 := (((0, 1), (0, 1)), ((0, 1), (0, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 1)))
  let e3 : ZQ4 := (((0, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)), ((1, 1), (0, 1)))
  have he0p : zq4Pos e0 := ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by
    decide⟩, ⟨by decide, by decide⟩⟩
  have he1p : zq4Pos e1 := ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by
    decide⟩, ⟨by decide, by decide⟩⟩
  have he2p : zq4Pos e2 := ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by
    decide⟩, ⟨by decide, by decide⟩⟩
  have he3p : zq4Pos e3 := ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by
    decide⟩, ⟨by decide, by decide⟩⟩
  have hi_p : zq2Pos ((0, 1), (1, 1)) := ⟨by decide, by decide⟩
  have chkCol_sound : ∀ {e : ZQ4} {a0 a1 a2 a3 : ZQ} {μ : Fin 4},
      zq4Pos e → zq4ValC e = Pi.single μ (1 : ℂ) →
      qpos a0 = true → qpos a1 = true → qpos a2 = true → qpos a3 = true →
      (qle (qadd (qsq (lLeftZ c.c00 c.c01 c.c10 c.c11 e).1.2)
                 (qsq (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh ((0, 1), (1,
                   1)) e)).1.2)) (qsq a0) &&
       qle (qadd (qsq (lLeftZ c.c00 c.c01 c.c10 c.c11 e).2.1.2)
                 (qsq (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh ((0, 1), (1,
                   1)) e)).2.1.2)) (qsq a1) &&
       qle (qadd (qsq (lLeftZ c.c00 c.c01 c.c10 c.c11 e).2.2.1.2)
                 (qsq (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh ((0, 1), (1,
                   1)) e)).2.2.1.2)) (qsq a2) &&
       qle (qadd (qsq (lLeftZ c.c00 c.c01 c.c10 c.c11 e).2.2.2.2)
                 (qsq (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh ((0, 1), (1,
                   1)) e)).2.2.2.2)) (qsq a3)) = true →
      (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
        (Pi.single μ (1 : ℂ))) 0) ^ 2 +
      (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
        (Complex.I • Pi.single μ (1 : ℂ))) 0) ^ 2 ≤ (zqValR a0) ^ 2 ∧
      (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
        (Pi.single μ (1 : ℂ))) 1) ^ 2 +
      (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
        (Complex.I • Pi.single μ (1 : ℂ))) 1) ^ 2 ≤ (zqValR a1) ^ 2 ∧
      (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
        (Pi.single μ (1 : ℂ))) 2) ^ 2 +
      (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
        (Complex.I • Pi.single μ (1 : ℂ))) 2) ^ 2 ≤ (zqValR a2) ^ 2 ∧
      (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
        (Pi.single μ (1 : ℂ))) 3) ^ 2 +
      (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
        (Complex.I • Pi.single μ (1 : ℂ))) 3) ^ 2 ≤ (zqValR a3) ^ 2 := by
    intro e a0 a1 a2 a3 μ he hep ha0 ha1 ha2 ha3 hcc
    rw [Bool.and_eq_true] at hcc
    obtain ⟨hcc012, hcc3⟩ := hcc
    rw [Bool.and_eq_true] at hcc012
    obtain ⟨hcc01, hcc2⟩ := hcc012
    rw [Bool.and_eq_true] at hcc01
    obtain ⟨hcc0, hcc1⟩ := hcc01
    have hL_pos : ∀ {w : ZQ4}, zq4Pos w →
        let r := lLeftZ c.c00 c.c01 c.c10 c.c11 w
        qpos r.1.2 = true ∧ qpos r.2.1.2 = true ∧ qpos r.2.2.1.2 = true ∧ qpos r.2.2.2.2 = true :=
          by
      intro w hw
      have hx00 := zq2Add_pos hw.1 hw.2.2.2
      have hx01 := zq2Sub_pos hw.2.1 (zq2Mul_pos hw.2.2.1 hi_p)
      have hx10 := zq2Add_pos hw.2.1 (zq2Mul_pos hw.2.2.1 hi_p)
      have hx11 := zq2Sub_pos hw.1 hw.2.2.2
      have hy00 := zq2Add_pos (zq2Mul_pos hc00 hx00) (zq2Mul_pos hc01 hx10)
      have hy01 := zq2Add_pos (zq2Mul_pos hc00 hx01) (zq2Mul_pos hc01 hx11)
      have hy10 := zq2Add_pos (zq2Mul_pos hc10 hx00) (zq2Mul_pos hc11 hx10)
      have hy11 := zq2Add_pos (zq2Mul_pos hc10 hx01) (zq2Mul_pos hc11 hx11)
      exact ⟨(zq2Scale_pos (by decide) (zq2Add_pos hy00 hy11)).2,
             (zq2Scale_pos (by decide) (zq2Add_pos hy01 hy10)).2,
             (zq2Mul_pos ⟨by decide, by decide⟩ (zq2Sub_pos hy01 hy10)).2,
             (zq2Scale_pos (by decide) (zq2Sub_pos hy00 hy11)).2⟩
    have hrp := hL_pos he
    have hip := hL_pos (m7_zq4MulPh_pos hi_p he)
    have hvr := m7_imNeg_Lleft_eq c.c00 c.c01 c.c10 c.c11 e hc00 hc01 hc10 hc11 he
    have hvi := m7_imNeg_Lleft_eq c.c00 c.c01 c.c10 c.c11 (zq4MulPh ((0, 1), (1, 1)) e)
      hc00 hc01 hc10 hc11 (m7_zq4MulPh_pos hi_p he)
    have hip_val : zq4ValC (zq4MulPh ((0, 1), (1, 1)) e) = Complex.I • Pi.single μ (1 : ℂ) := by
      rw [m7_zq4MulPh_val hi_p he, hep]; simp [zqValC, zqValR]
    rw [hep] at hvr
    rw [hip_val] at hvi
    have mk_comp : ∀ (ν : Fin 4) (q1 q2 a : ZQ),
        qpos q1 = true → qpos q2 = true → qpos a = true →
        zv4ValR (imNegZ (lLeftZ c.c00 c.c01 c.c10 c.c11 e)) ν = -zqValR q1 →
        zv4ValR (imNegZ (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh ((0, 1), (1,
          1)) e))) ν = -zqValR q2 →
        qle (qadd (qsq q1) (qsq q2)) (qsq a) = true →
        (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
          (Pi.single μ (1 : ℂ))) ν) ^ 2 +
        (m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
          (Complex.I • Pi.single μ (1 : ℂ))) ν) ^ 2 ≤ (zqValR a) ^ 2 := by
      intro ν q1 q2 a hq1 hq2 ha h1 h2 hle
      have hr_le := qle_spec (qadd_pos (qsq_pos hq1) (qsq_pos hq2)) (qsq_pos ha) hle
      rw [qadd_spec (qsq_pos hq1) (qsq_pos hq2), qsq_spec, qsq_spec, qsq_spec] at hr_le
      have hv1 : m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
          (Pi.single μ (1 : ℂ))) ν = -zqValR q1 := by
        rw [← hvr]; exact h1
      have hv2 : m7_imNeg (m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
          (Complex.I • Pi.single μ (1 : ℂ))) ν = -zqValR q2 := by
        rw [← hvi]; exact h2
      rw [hv1, hv2]; linarith [show (-zqValR q1) ^ 2 = (zqValR q1) ^ 2 by ring,
        show (-zqValR q2) ^ 2 = (zqValR q2) ^ 2 by ring]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mk_comp 0 _ _ a0 hrp.1 hip.1 ha0 (by simp [zv4ValR, imNegZ, qneg_spec])
        (by simp [zv4ValR, imNegZ, qneg_spec]) hcc0
    · exact mk_comp 1 _ _ a1 hrp.2.1 hip.2.1 ha1 (by simp [zv4ValR, imNegZ, qneg_spec])
        (by simp [zv4ValR, imNegZ, qneg_spec]) hcc1
    · exact mk_comp 2 _ _ a2 hrp.2.2.1 hip.2.2.1 ha2 (by simp [zv4ValR, imNegZ, qneg_spec])
        (by simp [zv4ValR, imNegZ, qneg_spec]) hcc2
    · exact mk_comp 3 _ _ a3 hrp.2.2.2 hip.2.2.2 ha3 (by simp [zv4ValR, imNegZ, qneg_spec])
        (by simp [zv4ValR, imNegZ, qneg_spec]) hcc3
  dsimp [m7_checkA] at hA_chk
  rw [Bool.and_eq_true] at hA_chk
  obtain ⟨hA012, hA3⟩ := hA_chk
  rw [Bool.and_eq_true] at hA012
  obtain ⟨hA01, hA2⟩ := hA012
  rw [Bool.and_eq_true] at hA01
  obtain ⟨hA0, hA1⟩ := hA01
  have he0v : zq4ValC e0 = Pi.single (0 : Fin 4) (1 : ℂ) := by
    ext μ; rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [e0, zq4ValC, zqValC, zqValR]
  have he1v : zq4ValC e1 = Pi.single (1 : Fin 4) (1 : ℂ) := by
    ext μ; rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [e1, zq4ValC, zqValC, zqValR]
  have he2v : zq4ValC e2 = Pi.single (2 : Fin 4) (1 : ℂ) := by
    ext μ; rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [e2, zq4ValC, zqValC, zqValR]
  have he3v : zq4ValC e3 = Pi.single (3 : Fin 4) (1 : ℂ) := by
    ext μ; rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [e3, zq4ValC, zqValC, zqValR]
  have hp00 : qpos c.a00 = true := hA_p 0 0
  have hp10 : qpos c.a10 = true := hA_p 1 0
  have hp20 : qpos c.a20 = true := hA_p 2 0
  have hp30 : qpos c.a30 = true := hA_p 3 0
  have hp01 : qpos c.a01 = true := hA_p 0 1
  have hp11 : qpos c.a11 = true := hA_p 1 1
  have hp21 : qpos c.a21 = true := hA_p 2 1
  have hp31 : qpos c.a31 = true := hA_p 3 1
  have hp02 : qpos c.a02 = true := hA_p 0 2
  have hp12 : qpos c.a12 = true := hA_p 1 2
  have hp22 : qpos c.a22 = true := hA_p 2 2
  have hp32 : qpos c.a32 = true := hA_p 3 2
  have hp03 : qpos c.a03 = true := hA_p 0 3
  have hp13 : qpos c.a13 = true := hA_p 1 3
  have hp23 : qpos c.a23 = true := hA_p 2 3
  have hp33 : qpos c.a33 = true := hA_p 3 3
  have h0 := chkCol_sound he0p he0v hp00 hp10 hp20 hp30 hA0
  have h1 := chkCol_sound he1p he1v hp01 hp11 hp21 hp31 hA1
  have h2 := chkCol_sound he2p he2v hp02 hp12 hp22 hp32 hA2
  have h3 := chkCol_sound he3p he3v hp03 hp13 hp23 hp33 hA3
  intro ν μ
  rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    rcases m7_fin4_cases ν with rfl | rfl | rfl | rfl <;>
    simp only [m7_AZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact h0.1
  · exact h0.2.1
  · exact h0.2.2.1
  · exact h0.2.2.2
  · exact h1.1
  · exact h1.2.1
  · exact h1.2.2.1
  · exact h1.2.2.2
  · exact h2.1
  · exact h2.2.1
  · exact h2.2.2.1
  · exact h2.2.2.2
  · exact h3.1
  · exact h3.2.1
  · exact h3.2.2.1
  · exact h3.2.2.2

lemma m7_norm_sq_le_of_zqNormSq {z : ZQ2} {m : ZQ}
    (hz : zq2Pos z) (hm : qpos m = true) (hm_nn : 0 ≤ zqValR m)
    (hle : qle (zqNormSq z) (qsq m) = true) :
    ‖zqValC z‖ ≤ zqValR m := by
  have h1 : zqValR (zqNormSq z) ≤ zqValR (qsq m) :=
    qle_spec (qadd_pos (qsq_pos hz.1) (qsq_pos hz.2)) (qsq_pos hm) hle
  rw [zqNormSq_spec hz.1 hz.2, qsq_spec] at h1
  nlinarith [norm_nonneg (zqValC z)]

lemma m7_le_norm_of_sq_le_zqNormSq {z : ZQ2} {m : ZQ}
    (hz : zq2Pos z) (hm : qpos m = true)
    (hle : qle (qsq m) (zqNormSq z) = true) :
    zqValR m ≤ ‖zqValC z‖ := by
  have h1 : zqValR (qsq m) ≤ zqValR (zqNormSq z) :=
    qle_spec (qsq_pos hm) (qadd_pos (qsq_pos hz.1) (qsq_pos hz.2)) hle
  rw [zqNormSq_spec hz.1 hz.2, qsq_spec] at h1
  nlinarith [norm_nonneg (zqValC z)]

lemma m7_checkErrY_sound {c : M7CertZ} {ph_q : ZQ2} {eps_ph : ZQ} {ey : ZV4}
    (pd : M7PosData c) (_hph_q : zq2Pos ph_q)
    (heps_p : qpos eps_ph = true) (heps_nn : 0 ≤ zqValR eps_ph)
    (hey0 : qpos ey.1 = true) (hey1 : qpos ey.2.1 = true)
    (hey2 : qpos ey.2.2.1 = true) (hey3 : qpos ey.2.2.2 = true)
    (hchk : m7_checkErrY c eps_ph ey = true)
    {d gam_exact tau_exact ph_exact : ℂ}
    (hr : ‖d‖ ≤ zqValR c.r_q)
    (hgam_err : ‖gam_exact - (zqValC (zqScale (1, 2) c.sg) + zqValC c.dg * d)‖ ≤ zqValR c.eg)
    (htau_err : ‖tau_exact - (zqValC (zqMul ((0, 1), (1,
      1)) c.st) + zqValC c.dt * d)‖ ≤ zqValR c.et)
    (hph_norm : ‖ph_exact‖ = 1)
    (hph_err : ‖ph_exact - zqValC ph_q‖ ≤ zqValR eps_ph)
    (j : Fin 3) :
    ∀ ν : Fin 4,
      ∑ μ : Fin 4, zqValR (m7_AZ c ν μ) *
        ‖(ph_exact • (m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact (m7_perm12Equiv c.permIdx ⟨j.val,
          by omega⟩) -
            m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact (m7_perm12Equiv c.permIdx ⟨j.val + 1, by
              omega⟩)) -
          (zqValC ph_q • zq4ValC (zDiffZ c.sgn c.permIdx (zqScale (1, 2) c.sg) (zqMul ((0, 1), (1,
            1)) c.st) j) +
           ((d.re : ℝ) : ℂ) • (zqValC ph_q • zq4ValC (zDiffZ c.sgn c.permIdx c.dg c.dt j)) +
           ((d.im : ℝ) : ℂ) • ((Complex.I *
             zqValC ph_q) • zq4ValC (zDiffZ c.sgn c.permIdx c.dg c.dt j)))) μ‖ ≤
        zv4ValR ey ν := by
  let gam0Z := zqScale (1, 2) c.sg
  let tau0Z := zqMul ((0, 1), (1, 1)) c.st
  have hgam0_p : zq2Pos gam0Z := zq2Scale_pos (by decide) pd.hsg
  have htau0_p : zq2Pos tau0Z := zq2Mul_pos ⟨by decide, by decide⟩ pd.hst
  let dc := zDiffZ c.sgn c.permIdx gam0Z tau0Z j
  let ddc := zDiffZ c.sgn c.permIdx c.dg c.dt j
  have hdc_eq := m7_zDiffZ_eq c.sgn c.permIdx hgam0_p htau0_p j
  have hddc_eq := m7_zDiffZ_eq c.sgn c.permIdx pd.hdg pd.hdt j
  have hd_eq : d = ((d.re : ℝ) : ℂ) + Complex.I * ((d.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  let i1 : Fin 4 := m7_perm12Equiv c.permIdx ⟨j.val, by omega⟩
  let i2 : Fin 4 := m7_perm12Equiv c.permIdx ⟨j.val + 1, by omega⟩
  let zDiff_exact : Fin 4 → ℂ :=
    m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i1 - m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i2
  let zDiff_lin : Fin 4 → ℂ := zq4ValC dc + d • zq4ValC ddc
  have hsym_lin : ∀ k : Fin 4,
      m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d) (zqValC tau0Z + zqValC c.dt * d) k =
      m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z) (zqValC tau0Z) k +
        d • m7_symOppZ (c.sgn : ℝ) (zqValC c.dg) (zqValC c.dt) k := by
    intro k
    ext μ
    rcases m7_fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      · simp only [m7_symOppZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  have hzDiff_lin_eq : zDiff_lin =
      m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d) (zqValC tau0Z + zqValC c.dt * d) i1 -
      m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d) (zqValC tau0Z + zqValC c.dt *
        d) i2 := by
    dsimp [zDiff_lin, dc, ddc]
    rw [hdc_eq.2, hddc_eq.2, hsym_lin, hsym_lin]
    ext μ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, i1, i2]
    ring
  have hmodel_eq :
      zqValC ph_q • zq4ValC dc +
        ((d.re : ℝ) : ℂ) • (zqValC ph_q • zq4ValC ddc) +
        ((d.im : ℝ) : ℂ) • ((Complex.I * zqValC ph_q) • zq4ValC ddc) =
      zqValC ph_q • zDiff_lin := by
    ext μ
    simp only [zDiff_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    conv_rhs => rw [hd_eq]
    ring
  let l1B : Fin 3 → (ZQ4 → ZQ2) → ZQ := fun j' get =>
    qadd (zqL1 (get (zDiffZ c.sgn c.permIdx gam0Z tau0Z j')))
         (qmul c.r_q (zqL1 (get (zDiffZ c.sgn c.permIdx c.dg c.dt j'))))
  let maxL1 : (ZQ4 → ZQ2) → ZQ := fun get =>
    qmax (l1B 0 get) (qmax (l1B 1 get) (l1B 2 get))
  have h_get_pos : ∀ (get : ZQ4 → ZQ2) (hget : ∀ v, zq4Pos v → zq2Pos (get v)) (j' : Fin 3),
      qpos (l1B j' get) = true := by
    intro get hget j'
    have h1 := hget _ (m7_zDiffZ_eq c.sgn c.permIdx hgam0_p htau0_p j').1
    have h2 := hget _ (m7_zDiffZ_eq c.sgn c.permIdx pd.hdg pd.hdt j').1
    exact qadd_pos (qadd_pos (qabs_pos h1.1) (qabs_pos h1.2))
      (qmul_pos pd.hr_q (qadd_pos (qabs_pos h2.1) (qabs_pos h2.2)))
  have hmax_pos : ∀ (get : ZQ4 → ZQ2) (hget : ∀ v, zq4Pos v → zq2Pos (get v)),
      qpos (maxL1 get) = true := fun get hget =>
    qmax_pos (h_get_pos get hget 0) (qmax_pos (h_get_pos get hget 1) (h_get_pos get hget 2))
  have hl1_bound : ∀ (get : ZQ4 → ZQ2) (getC : (Fin 4 → ℂ) → ℂ)
      (hget : ∀ v, zq4Pos v → zq2Pos (get v))
      (hget_val : ∀ v, getC (zq4ValC v) = zqValC (get v)),
      ‖getC (zq4ValC dc) + d * getC (zq4ValC ddc)‖ ≤ zqValR (maxL1 get) := by
    intro get getC hget hget_val
    have h1p := hget dc hdc_eq.1
    have h2p := hget ddc hddc_eq.1
    have h1v : ‖getC (zq4ValC dc)‖ ≤ zqValR (zqL1 (get dc)) := by
      rw [hget_val, zqL1_spec h1p.1 h1p.2]
      exact zqL1_norm_le
    have h2v : ‖getC (zq4ValC ddc)‖ ≤ zqValR (zqL1 (get ddc)) := by
      rw [hget_val, zqL1_spec h2p.1 h2p.2]
      exact zqL1_norm_le
    have hl1j : ‖getC (zq4ValC dc) + d * getC (zq4ValC ddc)‖ ≤ zqValR (l1B j get) := by
      have hzq1 : qpos (zqL1 (get dc)) = true := qadd_pos (qabs_pos h1p.1) (qabs_pos h1p.2)
      have hzq2 : qpos (zqL1 (get ddc)) = true := qadd_pos (qabs_pos h2p.1) (qabs_pos h2p.2)
      change ‖getC (zq4ValC dc) + d * getC (zq4ValC ddc)‖ ≤
        zqValR (qadd (zqL1 (get dc)) (qmul c.r_q (zqL1 (get ddc))))
      rw [qadd_spec hzq1 (qmul_pos pd.hr_q hzq2), qmul_spec]
      calc ‖getC (zq4ValC dc) + d * getC (zq4ValC ddc)‖
          ≤ ‖getC (zq4ValC dc)‖ + ‖d * getC (zq4ValC ddc)‖ := norm_add_le _ _
        _ = ‖getC (zq4ValC dc)‖ + ‖d‖ * ‖getC (zq4ValC ddc)‖ := by rw [norm_mul]
        _ ≤ zqValR (zqL1 (get dc)) + zqValR c.r_q * zqValR (zqL1 (get ddc)) := by
            refine add_le_add h1v (mul_le_mul hr h2v (norm_nonneg _) pd.hr_q_pos.le)
    refine hl1j.trans ?_
    dsimp [maxL1]
    rw [qmax_spec (h_get_pos get hget 0) (qmax_pos (h_get_pos get hget 1) (h_get_pos get hget 2)),
        qmax_spec (h_get_pos get hget 1) (h_get_pos get hget 2)]
    rcases m7_fin3_cases j with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hmax0_p := hmax_pos (fun v => v.1) (fun _ hv => hv.1)
  have hmax1_p := hmax_pos (fun v => v.2.1) (fun _ hv => hv.2.1)
  have hmax2_p := hmax_pos (fun v => v.2.2.1) (fun _ hv => hv.2.2.1)
  have hmax3_p := hmax_pos (fun v => v.2.2.2) (fun _ hv => hv.2.2.2)
  have hp2 : qpos (2, 1) = true := by decide
  let d0 := qadd (qmul (2, 1) c.et) (qmul eps_ph (maxL1 (fun v => v.1)))
  let d1 := qadd (qmul (2, 1) c.eg) (qmul eps_ph (maxL1 (fun v => v.2.1)))
  let d2 := qadd (qmul (2, 1) c.eg) (qmul eps_ph (maxL1 (fun v => v.2.2.1)))
  let d3 := qmul eps_ph (maxL1 (fun v => v.2.2.2))
  have hd0p : qpos d0 = true := qadd_pos (qmul_pos hp2 pd.het) (qmul_pos heps_p hmax0_p)
  have hd1p : qpos d1 = true := qadd_pos (qmul_pos hp2 pd.heg) (qmul_pos heps_p hmax1_p)
  have hd2p : qpos d2 = true := qadd_pos (qmul_pos hp2 pd.heg) (qmul_pos heps_p hmax2_p)
  have hd3p : qpos d3 = true := qmul_pos heps_p hmax3_p
  have hc2_eq : zqValR (2, 1) = 2 := by simp [zqValR]
  have hdiff_mu : ∀ μ : Fin 4,
      ‖(ph_exact • zDiff_exact - (zqValC ph_q • zq4ValC dc +
        ((d.re : ℝ) : ℂ) • (zqValC ph_q • zq4ValC ddc) +
        ((d.im : ℝ) : ℂ) • ((Complex.I * zqValC ph_q) • zq4ValC ddc))) μ‖ ≤
      ![zqValR d0, zqValR d1, zqValR d2, zqValR d3] μ := by
    intro μ
    rw [hmodel_eq]
    have hsplit : (ph_exact • zDiff_exact - zqValC ph_q • zDiff_lin) μ =
        ph_exact * (zDiff_exact μ - zDiff_lin μ) + (ph_exact - zqValC ph_q) * zDiff_lin μ := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    have hnorm_sum : ‖ph_exact * (zDiff_exact μ - zDiff_lin μ) + (ph_exact - zqValC ph_q) *
      zDiff_lin μ‖ ≤
        ‖zDiff_exact μ - zDiff_lin μ‖ + zqValR eps_ph * ‖zDiff_lin μ‖ := by
      calc ‖ph_exact * (zDiff_exact μ - zDiff_lin μ) + (ph_exact - zqValC ph_q) * zDiff_lin μ‖
          ≤ ‖ph_exact * (zDiff_exact μ - zDiff_lin μ)‖ + ‖(ph_exact - zqValC ph_q) * zDiff_lin μ‖ :=
            norm_add_le _ _
        _ = ‖ph_exact‖ * ‖zDiff_exact μ - zDiff_lin μ‖ + ‖ph_exact - zqValC ph_q‖ *
          ‖zDiff_lin μ‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ 1 * ‖zDiff_exact μ - zDiff_lin μ‖ + zqValR eps_ph * ‖zDiff_lin μ‖ := by
            rw [hph_norm]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hph_err (norm_nonneg _))
        _ = ‖zDiff_exact μ - zDiff_lin μ‖ + zqValR eps_ph * ‖zDiff_lin μ‖ := by ring
    have hsgn_norm : ‖((c.sgn : ℝ) : ℂ)‖ = 1 := by
      have habs : |(c.sgn : ℝ)| = 1 := by
        have hsq : |(c.sgn : ℝ)| ^ 2 = 1 ^ 2 := by rw [sq_abs]; linarith [pd.hsgn]
        nlinarith [abs_nonneg (c.sgn : ℝ)]
      simpa [Complex.norm_real] using habs
    have hzDiff_bd : ∀ a b : ℂ, ‖a - b‖ ≤ ‖a‖ + ‖b‖ := fun a b => norm_sub_le a b
    rcases m7_fin4_cases μ with rfl | rfl | rfl | rfl
    · have hlin_bd : ‖zDiff_lin 0‖ ≤ zqValR (maxL1 (fun v => v.1)) :=
        hl1_bound (fun v => v.1) (fun v => v 0) (fun _ hv => hv.1) (fun v => rfl)
      have herr0 : ‖zDiff_exact 0 - zDiff_lin 0‖ ≤ 2 * zqValR c.et := by
        rw [hzDiff_lin_eq]
        dsimp [zDiff_exact]
        have hterm : ∀ row : Fin 4,
            ‖m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact row 0 -
             m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d)
               (zqValC tau0Z + zqValC c.dt * d) row 0‖ ≤ zqValR c.et := by
          intro row
          rcases m7_fin4_cases row with rfl | rfl | rfl | rfl <;>
            simp only [m7_symOppZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · rw [← mul_sub, norm_mul, hsgn_norm, one_mul]; exact htau_err
          · simpa using pd.het_nn
          · simpa using pd.het_nn
          · rw [← mul_sub, norm_mul, hsgn_norm, one_mul]; exact htau_err
        have hrearr :
            m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i1 0 - m7_symOppZ (c.sgn :
              ℝ) gam_exact tau_exact i2 0 -
              (m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d) (zqValC tau0Z +
                zqValC c.dt * d) i1 0 -
                m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d) (zqValC tau0Z +
                  zqValC c.dt * d) i2 0) =
            (m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i1 0 -
              m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d)
                (zqValC tau0Z + zqValC c.dt * d) i1 0) -
            (m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i2 0 -
              m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d)
                (zqValC tau0Z + zqValC c.dt * d) i2 0) := by
          ring
        rw [hrearr]
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ zqValR c.et + zqValR c.et := add_le_add (hterm i1) (hterm i2)
          _ = 2 * zqValR c.et := by ring
      refine hnorm_sum.trans ?_
      simp only [Matrix.cons_val_zero]
      dsimp [d0]
      rw [qadd_spec (qmul_pos hp2 pd.het) (qmul_pos heps_p hmax0_p), qmul_spec, qmul_spec, hc2_eq]
      exact add_le_add herr0 (mul_le_mul_of_nonneg_left hlin_bd heps_nn)
    · have hlin_bd : ‖zDiff_lin 1‖ ≤ zqValR (maxL1 (fun v => v.2.1)) :=
        hl1_bound (fun v => v.2.1) (fun v => v 1) (fun _ hv => hv.2.1) (fun v => rfl)
      have herr1 : ‖zDiff_exact 1 - zDiff_lin 1‖ ≤ 2 * zqValR c.eg := by
        rw [hzDiff_lin_eq]
        dsimp [zDiff_exact]
        have hterm : ∀ row : Fin 4,
            ‖m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact row 1 -
             m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d)
               (zqValC tau0Z + zqValC c.dt * d) row 1‖ ≤ zqValR c.eg := by
          intro row
          rcases m7_fin4_cases row with rfl | rfl | rfl | rfl <;>
            simp only [m7_symOppZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · simpa using pd.heg_nn
          · exact hgam_err
          · rw [show -gam_exact - -(zqValC gam0Z + zqValC c.dg * d) =
              -(gam_exact - (zqValC gam0Z + zqValC c.dg * d)) by ring, norm_neg]
            exact hgam_err
          · simpa using pd.heg_nn
        have hrearr :
            m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i1 1 - m7_symOppZ (c.sgn :
              ℝ) gam_exact tau_exact i2 1 -
              (m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d) (zqValC tau0Z +
                zqValC c.dt * d) i1 1 -
                m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d) (zqValC tau0Z +
                  zqValC c.dt * d) i2 1) =
            (m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i1 1 -
              m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d)
                (zqValC tau0Z + zqValC c.dt * d) i1 1) -
            (m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i2 1 -
              m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d)
                (zqValC tau0Z + zqValC c.dt * d) i2 1) := by
          ring
        rw [hrearr]
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ zqValR c.eg + zqValR c.eg := add_le_add (hterm i1) (hterm i2)
          _ = 2 * zqValR c.eg := by ring
      refine hnorm_sum.trans ?_
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp [d1]
      rw [qadd_spec (qmul_pos hp2 pd.heg) (qmul_pos heps_p hmax1_p), qmul_spec, qmul_spec, hc2_eq]
      exact add_le_add herr1 (mul_le_mul_of_nonneg_left hlin_bd heps_nn)
    · have hlin_bd : ‖zDiff_lin 2‖ ≤ zqValR (maxL1 (fun v => v.2.2.1)) :=
        hl1_bound (fun v => v.2.2.1) (fun v => v 2) (fun _ hv => hv.2.2.1) (fun v => rfl)
      have herr2 : ‖zDiff_exact 2 - zDiff_lin 2‖ ≤ 2 * zqValR c.eg := by
        rw [hzDiff_lin_eq]
        dsimp [zDiff_exact]
        have hterm : ∀ row : Fin 4,
            ‖m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact row 2 -
             m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d)
               (zqValC tau0Z + zqValC c.dt * d) row 2‖ ≤ zqValR c.eg := by
          intro row
          rcases m7_fin4_cases row with rfl | rfl | rfl | rfl <;>
            simp only [m7_symOppZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          · exact hgam_err
          · simpa using pd.heg_nn
          · simpa using pd.heg_nn
          · rw [show -gam_exact - -(zqValC gam0Z + zqValC c.dg * d) =
              -(gam_exact - (zqValC gam0Z + zqValC c.dg * d)) by ring, norm_neg]
            exact hgam_err
        have hrearr :
            m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i1 2 - m7_symOppZ (c.sgn :
              ℝ) gam_exact tau_exact i2 2 -
              (m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d) (zqValC tau0Z +
                zqValC c.dt * d) i1 2 -
                m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d) (zqValC tau0Z +
                  zqValC c.dt * d) i2 2) =
            (m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i1 2 -
              m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d)
                (zqValC tau0Z + zqValC c.dt * d) i1 2) -
            (m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact i2 2 -
              m7_symOppZ (c.sgn : ℝ) (zqValC gam0Z + zqValC c.dg * d)
                (zqValC tau0Z + zqValC c.dt * d) i2 2) := by
          ring
        rw [hrearr]
        calc _ ≤ _ := norm_sub_le _ _
          _ ≤ zqValR c.eg + zqValR c.eg := add_le_add (hterm i1) (hterm i2)
          _ = 2 * zqValR c.eg := by ring
      refine hnorm_sum.trans ?_
      simp only [Matrix.cons_val]
      dsimp [d2]
      rw [qadd_spec (qmul_pos hp2 pd.heg) (qmul_pos heps_p hmax2_p), qmul_spec, qmul_spec, hc2_eq]
      exact add_le_add herr2 (mul_le_mul_of_nonneg_left hlin_bd heps_nn)
    · have hlin_bd : ‖zDiff_lin 3‖ ≤ zqValR (maxL1 (fun v => v.2.2.2)) :=
        hl1_bound (fun v => v.2.2.2) (fun v => v 3) (fun _ hv => hv.2.2.2) (fun v => rfl)
      have herr3 : ‖zDiff_exact 3 - zDiff_lin 3‖ = 0 := by
        rw [hzDiff_lin_eq]
        dsimp [zDiff_exact]
        have h0 : ∀ g' t' (row : Fin 4), m7_symOppZ (c.sgn : ℝ) g' t' row 3 = 0 := by
          intro g' t' row
          rcases m7_fin4_cases row with rfl | rfl | rfl | rfl <;> rfl
        simp [h0]
      refine hnorm_sum.trans ?_
      simp only [Matrix.cons_val, herr3, zero_add]
      dsimp [d3]
      rw [qmul_spec]
      exact mul_le_mul_of_nonneg_left hlin_bd heps_nn
  dsimp [m7_checkErrY] at hchk
  rw [Bool.and_eq_true] at hchk; obtain ⟨hchk012, hchk3⟩ := hchk
  rw [Bool.and_eq_true] at hchk012; obtain ⟨hchk01, hchk2⟩ := hchk012
  rw [Bool.and_eq_true] at hchk01; obtain ⟨hchk0, hchk1⟩ := hchk01
  have hsum_row : ∀ (a0 a1 a2 a3 eyv : ZQ) (ν : Fin 4),
      a0 = m7_AZ c ν 0 → a1 = m7_AZ c ν 1 → a2 = m7_AZ c ν 2 → a3 = m7_AZ c ν 3 →
      qpos eyv = true →
      qle (qadd (qadd (qmul a0 d0) (qmul a1 d1)) (qadd (qmul a2 d2) (qmul a3 d3))) eyv = true →
      ∑ μ : Fin 4, zqValR (m7_AZ c ν μ) *
        ‖(ph_exact • zDiff_exact - (zqValC ph_q • zq4ValC dc +
          ((d.re : ℝ) : ℂ) • (zqValC ph_q • zq4ValC ddc) +
          ((d.im : ℝ) : ℂ) • ((Complex.I * zqValC ph_q) • zq4ValC ddc))) μ‖ ≤
        zqValR eyv := by
    intro a0 a1 a2 a3 eyv ν h0 h1 h2 h3 heyv hle
    have hsum_pos := qadd_pos
      (qadd_pos (qmul_pos (h0 ▸ pd.ha_pos ν 0) hd0p) (qmul_pos (h1 ▸ pd.ha_pos ν 1) hd1p))
      (qadd_pos (qmul_pos (h2 ▸ pd.ha_pos ν 2) hd2p) (qmul_pos (h3 ▸ pd.ha_pos ν 3) hd3p))
    have hle_R := qle_spec hsum_pos heyv hle
    rw [qadd_spec (qadd_pos (qmul_pos (h0 ▸ pd.ha_pos ν 0) hd0p) (qmul_pos (h1 ▸ pd.ha_pos ν 1)
      hd1p))
        (qadd_pos (qmul_pos (h2 ▸ pd.ha_pos ν 2) hd2p) (qmul_pos (h3 ▸ pd.ha_pos ν 3) hd3p)),
      qadd_spec (qmul_pos (h0 ▸ pd.ha_pos ν 0) hd0p) (qmul_pos (h1 ▸ pd.ha_pos ν 1) hd1p),
      qadd_spec (qmul_pos (h2 ▸ pd.ha_pos ν 2) hd2p) (qmul_pos (h3 ▸ pd.ha_pos ν 3) hd3p),
      qmul_spec, qmul_spec, qmul_spec, qmul_spec, h0, h1, h2, h3] at hle_R
    rw [Fin.sum_univ_four]
    have hm0 := mul_le_mul_of_nonneg_left (hdiff_mu 0) (pd.ha_nn ν 0)
    have hm1 := mul_le_mul_of_nonneg_left (hdiff_mu 1) (pd.ha_nn ν 1)
    have hm2 := mul_le_mul_of_nonneg_left (hdiff_mu 2) (pd.ha_nn ν 2)
    have hm3 := mul_le_mul_of_nonneg_left (hdiff_mu 3) (pd.ha_nn ν 3)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hm0 hm1 hm2 hm3
    linarith
  intro ν
  rcases m7_fin4_cases ν with rfl | rfl | rfl | rfl
  · exact hsum_row c.a00 c.a01 c.a02 c.a03 ey.1 0 rfl rfl rfl rfl hey0 hchk0
  · exact hsum_row c.a10 c.a11 c.a12 c.a13 ey.2.1 1 rfl rfl rfl rfl hey1 hchk1
  · exact hsum_row c.a20 c.a21 c.a22 c.a23 ey.2.2.1 2 rfl rfl rfl rfl hey2 hchk2
  · exact hsum_row c.a30 c.a31 c.a32 c.a33 ey.2.2.2 3 rfl rfl rfl rfl hey3 hchk3

lemma m7_box_phase_mem_FT4 {c : M7CertZ} {ph_q : ZQ2} {eps_ph : ZQ} {ey : ZV4}
    (pd : M7PosData c) (hph_q : zq2Pos ph_q)
    (heps_p : qpos eps_ph = true) (heps_nn : 0 ≤ zqValR eps_ph)
    (hey0 : qpos ey.1 = true) (hey1 : qpos ey.2.1 = true)
    (hey2 : qpos ey.2.2.1 = true) (hey3 : qpos ey.2.2.2 = true)
    (hey0_nn : 0 ≤ zqValR ey.1) (hey1_nn : 0 ≤ zqValR ey.2.1)
    (hey2_nn : 0 ≤ zqValR ey.2.2.1) (hey3_nn : 0 ≤ zqValR ey.2.2.2)
    (hA : m7_checkA c = true)
    (herrY : m7_checkErrY c eps_ph ey = true)
    (hcor : m7_checkCorners c ph_q ey = true)
    {u d gam_exact tau_exact ph_exact : ℂ}
    (hd : d = u - zqValC c.uc)
    (hx0 : zqValR c.x0 ≤ u.re) (hx1 : u.re ≤ zqValR c.x1)
    (hy0 : zqValR c.y0 ≤ u.im) (hy1 : u.im ≤ zqValR c.y1)
    (hr : ‖d‖ ≤ zqValR c.r_q)
    (hgam_err : ‖gam_exact - (zqValC (zqScale (1, 2) c.sg) + zqValC c.dg * d)‖ ≤ zqValR c.eg)
    (htau_err : ‖tau_exact - (zqValC (zqMul ((0, 1), (1,
      1)) c.st) + zqValC c.dt * d)‖ ≤ zqValR c.et)
    (hph_norm : ‖ph_exact‖ = 1)
    (hph_err : ‖ph_exact - zqValC ph_q‖ ≤ zqValR eps_ph) :
    (fun i => m7_Lleft !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
      (ph_exact • m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact (m7_perm12Equiv c.permIdx i))) ∈
      forward_tube_n 4 := by
  let Cmat : Matrix (Fin 2) (Fin 2) ℂ := !![zqValC c.c00, zqValC c.c01; zqValC c.c10, zqValC c.c11]
  have hA_bound := m7_checkA_sound pd.hc00 pd.hc01 pd.hc10 pd.hc11 pd.ha_pos hA
  intro i hi
  have hi3 : i.val < 3 := by omega
  let j : Fin 3 := ⟨i.val, hi3⟩
  let z_rot : Fin 4 → Fin 4 → ℂ := fun r => m7_Lleft Cmat
    (ph_exact • m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact (m7_perm12Equiv c.permIdx r))
  have hdiff_eq : z_rot i - z_rot ⟨i.val + 1, hi⟩ =
      m7_Lleft Cmat (ph_exact •
        (m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact (m7_perm12Equiv c.permIdx ⟨j.val, by omega⟩) -
         m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact (m7_perm12Equiv c.permIdx ⟨j.val + 1, by
           omega⟩))) := by
    dsimp [z_rot, j]
    rw [← m7_Lleft_sub, ← smul_sub]
  change m7_imNeg (z_rot i - z_rot ⟨i.val + 1, hi⟩) ∈ forward_light_cone
  rw [hdiff_eq]
  have herr_sum := m7_checkErrY_sound pd hph_q heps_p heps_nn hey0 hey1 hey2 hey3 herrY
    hr hgam_err htau_err hph_norm hph_err j
  let dc := zq4ValC (zDiffZ c.sgn c.permIdx (zqScale (1, 2) c.sg) (zqMul ((0, 1), (1, 1)) c.st) j)
  let ddc := zq4ValC (zDiffZ c.sgn c.permIdx c.dg c.dt j)
  let v_exact := ph_exact •
    (m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact (m7_perm12Equiv c.permIdx ⟨j.val, by omega⟩) -
     m7_symOppZ (c.sgn : ℝ) gam_exact tau_exact (m7_perm12Equiv c.permIdx ⟨j.val + 1, by omega⟩))
  let v_model := zqValC ph_q • dc + ((d.re : ℝ) : ℂ) • (zqValC ph_q • ddc) +
    ((d.im : ℝ) : ℂ) • ((Complex.I * zqValC ph_q) • ddc)
  have herr_corner : ∀ ν, |m7_imNeg (m7_Lleft Cmat v_exact) ν -
      (m7_imNeg (m7_Lleft Cmat (zqValC ph_q • dc)) +
       d.re • m7_imNeg (m7_Lleft Cmat (zqValC ph_q • ddc)) +
       d.im • m7_imNeg (m7_Lleft Cmat ((Complex.I * zqValC ph_q) • ddc))) ν| ≤ zv4ValR ey ν := by
    intro ν
    have him_model : (m7_imNeg (m7_Lleft Cmat (zqValC ph_q • dc)) +
        d.re • m7_imNeg (m7_Lleft Cmat (zqValC ph_q • ddc)) +
        d.im • m7_imNeg (m7_Lleft Cmat ((Complex.I * zqValC ph_q) • ddc))) ν =
        m7_imNeg (m7_Lleft Cmat v_model) ν := by
      simp only [v_model, m7_Lleft_add, m7_Lleft_smul, m7_imNeg_add, m7_imNeg_real_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [him_model]
    have hdiff_im : m7_imNeg (m7_Lleft Cmat v_exact) ν - m7_imNeg (m7_Lleft Cmat v_model) ν =
        m7_imNeg (m7_Lleft Cmat (v_exact - v_model)) ν := by
      change (m7_imNeg (m7_Lleft Cmat v_exact) - m7_imNeg (m7_Lleft Cmat v_model)) ν = _
      rw [← m7_imNeg_sub, ← m7_Lleft_sub]
    rw [hdiff_im]
    exact (m7_imNeg_Lleft_vec_bound Cmat (fun a b => zqValR (m7_AZ c a b))
      pd.ha_nn hA_bound (v_exact - v_model) ν).trans (herr_sum ν)
  have hdx_eq : d.re = u.re - zqValR c.uc.1 := by rw [hd]; simp [zqValC]
  have hdy_eq : d.im = u.im - zqValR c.uc.2 := by rw [hd]; simp [zqValC]
  have hdx1 : zqValR (qsub c.x0 c.uc.1) ≤ d.re := by
    rw [qsub_spec pd.hx0 pd.huc.1, hdx_eq]; linarith
  have hdx2 : d.re ≤ zqValR (qsub c.x1 c.uc.1) := by
    rw [qsub_spec pd.hx1 pd.huc.1, hdx_eq]; linarith
  have hdy1 : zqValR (qsub c.y0 c.uc.2) ≤ d.im := by
    rw [qsub_spec pd.hy0 pd.huc.2, hdy_eq]; linarith
  have hdy2 : d.im ≤ zqValR (qsub c.y1 c.uc.2) := by
    rw [qsub_spec pd.hy1 pd.huc.2, hdy_eq]; linarith
  exact m7_checkCorners_sound pd hph_q hcor hey0 hey1 hey2 hey3 hey0_nn hey1_nn hey2_nn hey3_nn
    hdx1 hdx2 hdy1 hdy2 j rfl herr_corner

lemma m7_flc_lincomb {a b : ℝ} {x y : Fin 4 → ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hx : x ∈ forward_light_cone) (hy : y ∈ forward_light_cone) :
    a • x + b • y ∈ forward_light_cone := by
  have h1 := hx.1; have h2 := hy.1
  have hcs := cauchy_schwarz_3 (|a * x 1|) (|a * x 2|) (|a * x 3|) (|b * y 1|) (|b * y 2|) (|b *
    y 3|)
  have hx_lt : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < x 0 ^ 2 := by
    have := hx.2; rw [minkowskiInner_explicit] at this; linarith
  have hy_lt : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 < y 0 ^ 2 := by
    have := hy.2; rw [minkowskiInner_explicit] at this; linarith
  have h0_pos : 0 < (a • x + b • y) 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have : 0 < b := by linarith
      nlinarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos h1) (mul_nonneg hb h2.le)
  refine ⟨h0_pos, ?_⟩
  rw [minkowskiInner_explicit]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hax_le : (a * x 1) ^ 2 + (a * x 2) ^ 2 + (a * x 3) ^ 2 ≤ (a * x 0) ^ 2 := by
    have : (a * x 1) ^ 2 + (a * x 2) ^ 2 + (a * x 3) ^ 2 = a ^ 2 * (x 1 ^ 2 + x 2 ^ 2 +
      x 3 ^ 2) := by ring
    rw [this]; nlinarith [sq_nonneg a]
  have hby_le : (b * y 1) ^ 2 + (b * y 2) ^ 2 + (b * y 3) ^ 2 ≤ (b * y 0) ^ 2 := by
    have : (b * y 1) ^ 2 + (b * y 2) ^ 2 + (b * y 3) ^ 2 = b ^ 2 * (y 1 ^ 2 + y 2 ^ 2 +
      y 3 ^ 2) := by ring
    rw [this]; nlinarith [sq_nonneg b]
  have hstrict : a ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + b ^ 2 * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) <
      (a * x 0) ^ 2 + (b * y 0) ^ 2 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      have h1 : b ^ 2 * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) < b ^ 2 * y 0 ^ 2 :=
        mul_lt_mul_of_pos_left hy_lt (sq_pos_of_pos hb_pos)
      calc (0 : ℝ) ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + b ^ 2 * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
          = b ^ 2 * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := by ring
        _ < b ^ 2 * y 0 ^ 2 := h1
        _ = (0 * x 0) ^ 2 + (b * y 0) ^ 2 := by ring
    · have h1 : a ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) < (a * x 0) ^ 2 := by
        simpa [mul_pow] using mul_lt_mul_of_pos_left hx_lt (sq_pos_of_pos ha_pos)
      have h2 : b ^ 2 * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ≤ (b * y 0) ^ 2 := by
        simpa [mul_pow] using mul_le_mul_of_nonneg_left hy_lt.le (sq_nonneg b)
      exact add_lt_add_of_lt_of_le h1 h2
  have hcross_sq : (|a * x 1| * |b * y 1| + |a * x 2| * |b * y 2| + |a * x 3| * |b * y 3|) ^ 2 ≤
      (a * x 0 * (b * y 0)) ^ 2 := by
    have h1s : |a * x 1| ^ 2 + |a * x 2| ^ 2 + |a * x 3| ^ 2 ≤ (a * x 0) ^ 2 := by
      rw [sq_abs, sq_abs, sq_abs]; exact hax_le
    have h2s : |b * y 1| ^ 2 + |b * y 2| ^ 2 + |b * y 3| ^ 2 ≤ (b * y 0) ^ 2 := by
      rw [sq_abs, sq_abs, sq_abs]; exact hby_le
    exact hcs.trans ((mul_le_mul h1s h2s (by positivity) (sq_nonneg _)).trans_eq (by ring))
  have hcross : |a * x 1| * |b * y 1| + |a * x 2| * |b * y 2| + |a * x 3| * |b * y 3| ≤
      a * x 0 * (b * y 0) := by
    have h0r : 0 ≤ a * x 0 * (b * y 0) := mul_nonneg (mul_nonneg ha h1.le) (mul_nonneg hb h2.le)
    have hle := sq_le_sq.mp hcross_sq
    rw [abs_of_nonneg h0r] at hle
    exact (le_abs_self _).trans hle
  have hxy_abs : a * x 1 * (b * y 1) + a * x 2 * (b * y 2) + a * x 3 * (b * y 3) ≤
      |a * x 1| * |b * y 1| + |a * x 2| * |b * y 2| + |a * x 3| * |b * y 3| := by
    refine add_le_add (add_le_add ?_ ?_) ?_ <;>
      · calc _ ≤ |_ * (_ * _)| := le_abs_self _
          _ = _ := abs_mul _ _
  linarith [show (a * x 1 + b * y 1) ^ 2 + (a * x 2 + b * y 2) ^ 2 + (a * x 3 + b * y 3) ^ 2 =
    (a ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + b ^ 2 * (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) +
    2 * (a * x 1 * (b * y 1) + a * x 2 * (b * y 2) + a * x 3 * (b * y 3)) by ring,
    show (a * x 0 + b * y 0) ^ 2 = (a * x 0) ^ 2 + (b * y 0) ^ 2 + 2 * (a * x 0 * (b * y 0)) by
      ring]

def m7_dp0Z (uc : ZQ2) : ZQ2 :=
  zqAdd ((17, 100), (3, 100)) (zqScale (2, 1) (zqMul ((9, 200), (0, 1)) uc))

def m7_dp1Z (uc : ZQ2) : ZQ2 :=
  zqAdd ((-23, 100), (3, 100)) (zqScale (2, 1) (zqMul ((9, 200), (0, 1)) uc))

lemma m7_ew_bound {m_p m_dp r_q dw m_w ew : ZQ}
    (hm_p : qpos m_p = true) (hm_dp : qpos m_dp = true) (hr_q : qpos r_q = true)
    (hdw : qpos dw = true) (hm_w : qpos m_w = true) (hew : qpos ew = true)
    (hchk : qle (qadd (qmul (qadd dw (qmul (1, 100) (qpow5 m_p))) (qadd (1, 1) (qmul m_dp r_q)))
        (qmul (qadd m_w (qadd dw (qmul (1, 100) (qpow5 m_p))))
          (qadd (qmul (9, 200) (qsq r_q))
            (qmul (3, 4) (qsq (qadd (qmul m_dp r_q) (qmul (9, 200) (qsq r_q)))))))) ew = true) :
    (zqValR dw + 1 / 100 * zqValR m_p ^ 5) * (1 + zqValR m_dp * zqValR r_q) +
      (zqValR m_w + (zqValR dw + 1 / 100 * zqValR m_p ^ 5)) *
        (9 / 200 * zqValR r_q ^ 2 +
          3 / 4 * (zqValR m_dp * zqValR r_q + 9 / 200 * zqValR r_q ^ 2) ^ 2) ≤ zqValR ew := by
  have h1_100p : qpos (1, 100) = true := by decide
  have h1_1p : qpos (1, 1) = true := by decide
  have h9_200p : qpos (9, 200) = true := by decide
  have h3_4p : qpos (3, 4) = true := by decide
  let dexp := qmul (1, 100) (qpow5 m_p)
  let t1 := qadd dw dexp
  let t2 := qadd (1, 1) (qmul m_dp r_q)
  let tE := qadd m_w t1
  let B := qadd (qmul m_dp r_q) (qmul (9, 200) (qsq r_q))
  let tR := qadd (qmul (9, 200) (qsq r_q)) (qmul (3, 4) (qsq B))
  have hdexp_p : qpos dexp = true := qmul_pos h1_100p (qpow5_pos hm_p)
  have ht1_p : qpos t1 = true := qadd_pos hdw hdexp_p
  have ht2_p : qpos t2 = true := qadd_pos h1_1p (qmul_pos hm_dp hr_q)
  have htE_p : qpos tE = true := qadd_pos hm_w ht1_p
  have hB_p : qpos B = true := qadd_pos (qmul_pos hm_dp hr_q) (qmul_pos h9_200p (qsq_pos hr_q))
  have htR_p : qpos tR = true :=
    qadd_pos (qmul_pos h9_200p (qsq_pos hr_q)) (qmul_pos h3_4p (qsq_pos hB_p))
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
  have hB_v : zqValR B = zqValR m_dp * zqValR r_q + 9 / 200 * zqValR r_q ^ 2 := by
    dsimp [B]; rw [qadd_spec (qmul_pos hm_dp hr_q) (qmul_pos h9_200p (qsq_pos hr_q)),
      qmul_spec, qmul_spec, qsq_spec]; simp [zqValR]
  have htR_v : zqValR tR = 9 / 200 * zqValR r_q ^ 2 +
      3 / 4 * (zqValR m_dp * zqValR r_q + 9 / 200 * zqValR r_q ^ 2) ^ 2 := by
    dsimp [tR]
    rw [qadd_spec (qmul_pos h9_200p (qsq_pos hr_q)) (qmul_pos h3_4p (qsq_pos hB_p)),
      qmul_spec, qsq_spec, qmul_spec, qsq_spec, hB_v]
    simp [zqValR]
  rw [qadd_spec (qmul_pos ht1_p ht2_p) (qmul_pos htE_p htR_p), qmul_spec, qmul_spec,
    ht1_v, ht2_v, htE_v, htR_v] at hle
  exact hle

end

end QFT
