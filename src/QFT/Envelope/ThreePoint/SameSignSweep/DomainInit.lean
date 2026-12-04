import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars
import QFT.Envelope.ThreePoint.SameSignSweep.DomBounds

noncomputable section
namespace QFT
open Complex Real Set Metric Filter Topology

lemma rotShift3_maps_m5DomExtSet {α' : ℝ} (hα0 : 0 < α')
    {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain pppStripBase3)
    (hD : invExpMap3 Z ∈ m5DomExtSet α') {s : ℝ} (hs0 : 0 ≤ s)
    (hs_lt : ∀ k : Fin 3, α' / 2 < (Z k).im - s) :
    invExpMap3 (fun k => Z k - ((s : ℂ) * Complex.I)) ∈ m5DomExtSet α' := by
  have hstrip : Z ∈ TubeDomain logStripBase3 := pppStripBase3_subset_logStripBase3 hZ
  let Z' : Fin 3 → ℂ := fun k => Z k - ((s : ℂ) * Complex.I)
  have hs_pos' : ∀ k : Fin 3, 0 < (Z k).im - s := fun k => by linarith only [hs_lt k, hα0]
  rcases hD with hm5 | hU
  · exact Or.inl (rotShift3_maps_m5D1Domain3 hZ hm5 hs0 hs_pos')
  · rcases Set.mem_iUnion.mp hU with ⟨⟨j, θc, hθ⟩, ⟨V, ⟨Z₀, hZ₀, rfl⟩, heq⟩⟩
    have hZ₀_ppp : Z₀ ∈ TubeDomain pppStripBase3 := domW_subset_pppStripBase3 hα0 _
      (domW'_subset_domW hα0 hZ₀)
    have hZ₀_log : Z₀ ∈ TubeDomain logStripBase3 := pppStripBase3_subset_logStripBase3 hZ₀_ppp
    let q := domQ j
    have hW_perm : permInv3 q⁻¹ (invExpMap3 Z) = invExpMap3 Z₀ := by
      rw [← heq, permInv3_inv_left']
    have hZ_perm : ∀ k : Fin 3, Z (Equiv.swap j 2 k) = Z₀ k := fun k => by
      have h_eq : invExpMap3 (fun i => Z (Equiv.swap j 2 i)) = invExpMap3 Z₀ := by
        ext i; dsimp [q] at hW_perm ⊢
        rw [← hW_perm, domQ_inv_apply]; rfl
      have h_strip' : (fun i => Z (Equiv.swap j 2 i)) ∈ TubeDomain logStripBase3 := fun i =>
        hstrip _
      have hZ_eq := congr_arg invLogMap3 h_eq
      rw [invLogMap3_invExpMap3 h_strip', invLogMap3_invExpMap3 hZ₀_log] at hZ_eq
      exact congr_fun hZ_eq k
    let Z'' : Fin 3 → ℂ := fun k => Z₀ k - ((s : ℂ) * Complex.I)
    have hZ''_im : ∀ k : Fin 3, (Z'' k).im = (Z₀ k).im - s := fun k => by simp [Z'']
    have hZ''_re : ∀ k : Fin 3, (Z'' k).re = (Z₀ k).re := fun k => by simp [Z'']
    have hθ'_mem : (Z'' 2).im ∈ Ioo (α' / 2) (Real.pi - α') := by
      rw [hZ''_im 2]
      refine ⟨?_, by linarith only [hZ₀.2.2.1.2, hs0]⟩
      rw [← hZ_perm 2, Equiv.swap_apply_right]; exact hs_lt j
    have hZ''_dom : Z'' ∈ domW' α' (Z'' 2).im := by
      refine ⟨?_, ?_, hθ'_mem, ?_, ?_⟩
      · rw [hZ''_im 0]; refine ⟨?_, by linarith only [hZ₀.1.2, hs0]⟩
        rw [← hZ_perm 0]; exact hs_pos' _
      · rw [hZ''_im 1]; refine ⟨?_, by linarith only [hZ₀.2.1.2, hs0]⟩
        rw [← hZ_perm 1]; exact hs_pos' _
      · simp [hα0]
      · rw [hZ''_re 0, hZ''_re 1, hZ''_re 2]; exact hZ₀.2.2.2.2
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨j, (Z'' 2).im, hθ'_mem⟩, ?_⟩)
    refine ⟨invExpMap3 Z'', ⟨Z'', hZ''_dom, rfl⟩, ?_⟩
    ext k
    rw [permInv3_eq_comp, domQ_spec j]
    have hk_eq : Z₀ (Equiv.swap j 2 k) = Z k := by
      rw [← hZ_perm (Equiv.swap j 2 k), Equiv.swap_apply_self]
    change invExpMap3 Z'' (Equiv.swap j 2 k) = invExpMap3 Z' k
    simp only [invExpMap3, Z'', Z', hk_eq]

def crossEta (α : ℝ) : ℝ := α / (64 * Real.pi)

def crossHNeed (α R_box : ℝ) : ℝ := 2 * (R_box + 4) + domM (α / 4) + 2

def crossDeltaExp (α R_box : ℝ) : ℝ :=
  min (1 / 8) (Real.exp (-(crossHNeed α R_box + 1) / crossEta α) / 4)

def crossRho0 (α R_box : ℝ) : ℝ := 1 - crossDeltaExp α R_box / 2

def crossD (α R_box : ℝ) : ℝ := crossDeltaExp α R_box / (32 * Real.pi)

def crossRhoArc (α R_box : ℝ) : ℝ := 1 - crossD α R_box ^ 2 / 4

def crossSim (α : ℝ) : ℝ := α / 64

def crossDeltaInit (α R_box : ℝ) : ℝ := 2 * crossSim α * crossD α R_box * Real.pi

def crossWplus (α R_box : ℝ) (u : ℂ) : ℂ :=
  -((crossEta α : ℂ) * Complex.log (1 - (crossRho0 α R_box : ℂ) * u ^ 2))

def crossL (α R_box : ℝ) (u : ℂ) : ℂ :=
  arcLogSafe (-crossD α R_box) (crossD α R_box) (crossRhoArc α R_box) (crossD α R_box / 4) 3 (u ^ 2)

def crossCim (α R_box : ℝ) (u : ℂ) : ℂ :=
  (crossSim α : ℂ) * (crossL α R_box u - crossL α R_box 0)

def crossGamma (α R_box : ℝ) (Z : Fin 3 → ℂ) (u : ℂ) : Fin 3 → ℂ := fun k =>
  if k = 2 then Z 2 + crossCim α R_box u + 2 * crossWplus α R_box u
  else Z k + crossCim α R_box u - crossWplus α R_box u

def crossW (α R_box : ℝ) : Set (Fin 3 → ℂ) :=
  { Z | (∀ k : Fin 3, |(Z k).re| < R_box + 2) ∧
    (∀ k : Fin 3, (Z k).im ∈ Ioo (α / 2) (Real.pi - α / 2)) ∧
    ∑ k : Fin 3, (Z k).im < 2 * Real.pi + crossDeltaInit α R_box }

def crossB0 (α R_box : ℝ) : Set (Fin 3 → ℂ) :=
  { Z ∈ crossW α R_box | ∑ k : Fin 3, (Z k).im < 2 * Real.pi - α / 4 }

def domZExt (α : ℝ) : Set (Fin 3 → ℂ) :=
  { Z ∈ TubeDomain logStripBase3 | invExpMap3 Z ∈ m5DomExtSet (α / 4) }

def crossUuRadius (α R_box : ℝ) : ℝ :=
  min (Real.sqrt (crossRho0 α R_box)⁻¹) (Real.sqrt (crossRhoArc α R_box)⁻¹)

private lemma crossParam_pos {α R_box : ℝ} (hα0 : 0 < α) :
    0 < crossEta α ∧ 0 < crossDeltaExp α R_box ∧ crossDeltaExp α R_box ≤ 1 / 8 ∧
    1 / 2 < crossRho0 α R_box ∧ crossRho0 α R_box < 1 ∧
    0 < crossD α R_box ∧ crossD α R_box < 1 / 256 ∧
    1 / 2 < crossRhoArc α R_box ∧ crossRhoArc α R_box < 1 ∧
    0 < crossSim α ∧ 0 < crossDeltaInit α R_box := by
  have hη : 0 < crossEta α := div_pos hα0 (mul_pos (by norm_num) Real.pi_pos)
  have hd_pos : 0 < crossDeltaExp α R_box :=
    lt_min (by norm_num) (div_pos (Real.exp_pos _) (by norm_num))
  have hd_le : crossDeltaExp α R_box ≤ 1 / 8 := min_le_left _ _
  have hr0_lo : 1 / 2 < crossRho0 α R_box := by dsimp [crossRho0]; linarith only [hd_le]
  have hr0_hi : crossRho0 α R_box < 1 := by dsimp [crossRho0]; linarith only [hd_pos]
  have hD_pos : 0 < crossD α R_box :=
    div_pos hd_pos (mul_pos (by norm_num) Real.pi_pos)
  have hD_lt : crossD α R_box < 1 / 256 := by
    dsimp [crossD]
    rw [div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
    have hpi3 : Real.pi > 3 := Real.pi_gt_three
    nlinarith only [hd_le, hpi3]
  have hra_lo : 1 / 2 < crossRhoArc α R_box := by
    dsimp [crossRhoArc]; nlinarith only [hD_pos, hD_lt]
  have hra_hi : crossRhoArc α R_box < 1 := by
    dsimp [crossRhoArc]; nlinarith only [hD_pos]
  have hs_pos : 0 < crossSim α := by dsimp [crossSim]; linarith only [hα0]
  have hdi_pos : 0 < crossDeltaInit α R_box := by
    dsimp [crossDeltaInit]; exact mul_pos (mul_pos (mul_pos two_pos hs_pos) hD_pos) Real.pi_pos
  exact ⟨hη, hd_pos, hd_le, hr0_lo, hr0_hi, hD_pos, hD_lt, hra_lo, hra_hi, hs_pos, hdi_pos⟩

private lemma one_lt_crossUuRadius {α R_box : ℝ} (hα0 : 0 < α) :
    1 < crossUuRadius α R_box := by
  have hp := crossParam_pos (R_box := R_box) hα0
  have h1 : 1 < Real.sqrt (crossRho0 α R_box)⁻¹ := by
    rw [Real.lt_sqrt (by norm_num), one_pow]
    exact (one_lt_inv₀ (by linarith only [hp.2.2.2.1])).mpr hp.2.2.2.2.1
  have h2 : 1 < Real.sqrt (crossRhoArc α R_box)⁻¹ := by
    rw [Real.lt_sqrt (by norm_num), one_pow]
    exact (one_lt_inv₀ (by linarith only [hp.2.2.2.2.2.2.2.1])).mpr hp.2.2.2.2.2.2.2.2.1
  exact lt_min h1 h2

private lemma crossWplus_re_im_bounds {α R_box : ℝ} (hα0 : 0 < α)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    |(crossWplus α R_box u).im| < α / 128 ∧
    ((‖u - 1‖ < crossDeltaExp α R_box / 4 ∨ ‖u + 1‖ < crossDeltaExp α R_box / 4) →
      crossHNeed α R_box < (crossWplus α R_box u).re) := by
  have hp := crossParam_pos (R_box := R_box) hα0
  have hu_le : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hu2_le : ‖u ^ 2‖ ≤ 1 := by
    rw [norm_pow]; nlinarith only [hu_le, norm_nonneg u]
  have hre_pos : 0 < (1 - (crossRho0 α R_box : ℂ) * u ^ 2).re := by
    have hre_bnd : ‖(crossRho0 α R_box : ℂ) * u ^ 2‖ ≤ crossRho0 α R_box := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hp.2.2.2.1])]
      exact mul_le_of_le_one_right (by linarith only [hp.2.2.2.1]) hu2_le
    have h1 : ((crossRho0 α R_box : ℂ) * u ^ 2).re ≤ crossRho0 α R_box :=
      (Complex.re_le_norm _).trans hre_bnd
    rw [Complex.sub_re, Complex.one_re]
    linarith only [h1, hp.2.2.2.2.1]
  have harg_lt : |(1 - (crossRho0 α R_box : ℂ) * u ^ 2).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  have him_bnd : |(crossWplus α R_box u).im| < α / 128 := by
    dsimp [crossWplus]
    rw [abs_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.log_im, abs_mul, abs_of_pos hp.1]
    have h_eq : crossEta α * (Real.pi / 2) = α / 128 := by
      dsimp [crossEta]; field_simp [Real.pi_ne_zero]; ring
    rw [← h_eq]
    exact mul_lt_mul_of_pos_left harg_lt hp.1
  refine ⟨him_bnd, fun hnear => ?_⟩
  have h1u2 : ‖1 - u ^ 2‖ < crossDeltaExp α R_box / 2 := by
    have hfac : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [hfac, norm_mul]
    rcases hnear with h1 | h2
    · have h1' : ‖1 - u‖ < crossDeltaExp α R_box / 4 := by rwa [norm_sub_rev]
      have h2' : ‖1 + u‖ ≤ 2 :=
        (norm_add_le (1 : ℂ) u).trans (by rw [norm_one]; linarith only [hu_le])
      nlinarith only [h1', h2', norm_nonneg (1 - u), norm_nonneg (1 + u)]
    · have h2' : ‖1 + u‖ < crossDeltaExp α R_box / 4 := by rwa [add_comm]
      have h1' : ‖1 - u‖ ≤ 2 :=
        (norm_sub_le (1 : ℂ) u).trans (by rw [norm_one]; linarith only [hu_le])
      nlinarith only [h1', h2', norm_nonneg (1 - u), norm_nonneg (1 + u)]
  have hnorm_lt : ‖1 - (crossRho0 α R_box : ℂ) * u ^ 2‖ < crossDeltaExp α R_box := by
    have heq : 1 - (crossRho0 α R_box : ℂ) * u ^ 2 =
        ((1 - crossRho0 α R_box : ℝ) : ℂ) + (crossRho0 α R_box : ℂ) * (1 - u ^ 2) := by
      push_cast; ring
    rw [heq]
    have htri := norm_add_le ((1 - crossRho0 α R_box : ℝ) : ℂ)
      ((crossRho0 α R_box : ℂ) * (1 - u ^ 2))
    rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [crossRho0]; linarith only [hp.2.1]),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hp.2.2.2.1])] at htri
    have h1r : 1 - crossRho0 α R_box = crossDeltaExp α R_box / 2 := by dsimp [crossRho0]; ring
    have hmul : crossRho0 α R_box * ‖1 - u ^ 2‖ < 1 * (crossDeltaExp α R_box / 2) :=
      mul_lt_mul' hp.2.2.2.2.1.le h1u2 (norm_nonneg _) zero_lt_one
    linarith only [htri, h1r, hmul]
  have hnorm_pos : 0 < ‖1 - (crossRho0 α R_box : ℂ) * u ^ 2‖ :=
    norm_pos_iff.mpr fun h => by rw [h, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hde_le : crossDeltaExp α R_box ≤
      Real.exp (-(crossHNeed α R_box + 1) / crossEta α) / 4 := min_le_right _ _
  have hlog_lt : Real.log ‖1 - (crossRho0 α R_box : ℂ) * u ^ 2‖ <
      -(crossHNeed α R_box + 1) / crossEta α := by
    rw [Real.log_lt_iff_lt_exp hnorm_pos]
    have hexp_pos : 0 < Real.exp (-(crossHNeed α R_box + 1) / crossEta α) := Real.exp_pos _
    linarith only [hnorm_lt, hde_le, hexp_pos]
  have hre_eq : (crossWplus α R_box u).re =
      -crossEta α * Real.log ‖1 - (crossRho0 α R_box : ℂ) * u ^ 2‖ := by
    dsimp [crossWplus]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.log_re]
    ring
  rw [hre_eq]
  have hmul := mul_lt_mul_of_pos_left hlog_lt hp.1
  have hc : crossEta α * (-(crossHNeed α R_box + 1) / crossEta α) =
      -(crossHNeed α R_box + 1) := by field_simp [hp.1.ne']
  linarith only [hmul, hc]

private lemma norm_sub_one_le_abs_arg {u : ℂ} (hu : ‖u‖ = 1) : ‖u - 1‖ ≤ |u.arg| := by
  have hu_eq : u = Complex.exp ((u.arg : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hsq : ‖u - 1‖ ^ 2 = 4 * Real.sin (u.arg / 2) ^ 2 := by
    nth_rw 1 [hu_eq]
    rw [Complex.exp_ofReal_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, mul_zero, add_zero, sub_zero, mul_one]
    have hcs := Real.cos_sq_add_sin_sq u.arg
    have hcos_half : Real.cos u.arg = 1 - 2 * Real.sin (u.arg / 2) ^ 2 := by
      have h := Real.cos_two_mul (u.arg / 2)
      have h2t : 2 * (u.arg / 2) = u.arg := by ring
      rw [h2t] at h
      linarith only [h, Real.cos_sq_add_sin_sq (u.arg / 2)]
    nlinarith only [hcs, hcos_half]
  have hsin_le : |Real.sin (u.arg / 2)| ≤ |u.arg / 2| := Real.abs_sin_le_abs
  have hsq_le : ‖u - 1‖ ^ 2 ≤ |u.arg| ^ 2 := by
    rw [hsq]
    have hsin_sq : Real.sin (u.arg / 2) ^ 2 ≤ (u.arg / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (u.arg / 2)), ← sq_abs (u.arg / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have h_eq : 4 * (u.arg / 2) ^ 2 = |u.arg| ^ 2 := by rw [sq_abs]; ring
    linarith only [hsin_sq, h_eq]
  exact (abs_le_of_sq_le_sq' hsq_le (abs_nonneg _)).2

private lemma abs_arg_neg_eq_pi_sub {u : ℂ} (hu : u ≠ 0) :
    |(-u).arg| = Real.pi - |u.arg| := by
  rcases lt_trichotomy u.arg 0 with hlt | heq | hgt
  · have h_mem : u.arg + Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith only [Complex.neg_pi_lt_arg u, Real.pi_pos], by linarith only [hlt]⟩
    have hu_eq : -u = ((‖u‖ : ℝ) : ℂ) *
        Complex.exp (((u.arg + Real.pi : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
      have h_m1 : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) :=
        Complex.exp_pi_mul_I.symm
      calc -(↑‖u‖ * Complex.exp (↑u.arg * Complex.I))
          = ↑‖u‖ * (Complex.exp ((Real.pi : ℂ) * Complex.I) *
              Complex.exp (↑u.arg * Complex.I)) := by rw [← h_m1]; ring
        _ = ↑‖u‖ * Complex.exp (((u.arg + Real.pi : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
    have harg : (-u).arg = u.arg + Real.pi := by
      rw [hu_eq, Complex.arg_real_mul _ (norm_pos_iff.mpr hu), Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨h_mem.1, by linarith only [h_mem.2]⟩]
    rw [harg, abs_of_neg hlt, abs_of_pos (by linarith only [Complex.neg_pi_lt_arg u])]
    ring
  · have hu_pos : -u = ((‖u‖ : ℝ) : ℂ) * (-1 : ℂ) := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [heq, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
      conv_lhs => rw [← h]
      ring
    have harg : (-u).arg = Real.pi := by
      rw [hu_pos, Complex.arg_real_mul _ (norm_pos_iff.mpr hu), Complex.arg_neg_one]
    rw [heq, harg, abs_zero, abs_of_pos Real.pi_pos, sub_zero]
  · have h_mem : u.arg - Real.pi ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith only [hgt], by linarith only [Complex.arg_le_pi u, Real.pi_pos]⟩
    have hu_eq : -u = ((‖u‖ : ℝ) : ℂ) *
        Complex.exp (((u.arg - Real.pi : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
      have h_m1 : (-1 : ℂ) = Complex.exp (-((Real.pi : ℂ) * Complex.I)) := by
        rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      calc -(↑‖u‖ * Complex.exp (↑u.arg * Complex.I))
          = ↑‖u‖ * (Complex.exp (-((Real.pi : ℂ) * Complex.I)) *
              Complex.exp (↑u.arg * Complex.I)) := by rw [← h_m1]; ring
        _ = ↑‖u‖ * Complex.exp (((u.arg - Real.pi : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
    have harg : (-u).arg = u.arg - Real.pi := by
      rw [hu_eq, Complex.arg_real_mul _ (norm_pos_iff.mpr hu), Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr ⟨h_mem.1, by linarith only [h_mem.2]⟩]
    rw [harg, abs_of_pos hgt, abs_of_nonpos (by linarith only [Complex.arg_le_pi u])]
    ring

private lemma crossCim_bounds {α R_box : ℝ} (hα0 : 0 < α)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    -(crossSim α * (2 * crossD α R_box * Real.pi)) < (crossCim α R_box u).im ∧
    (crossCim α R_box u).im < crossSim α * Real.pi ∧
    (u ∈ Metric.sphere (0 : ℂ) 1 →
      crossDeltaExp α R_box / 4 ≤ ‖u - 1‖ → crossDeltaExp α R_box / 4 ≤ ‖u + 1‖ →
      (crossCim α R_box u).im ≤ -(crossSim α * crossD α R_box * Real.pi)) := by
  have hp := crossParam_pos (R_box := R_box) hα0
  have hu_le : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have hu2_cb : u ^ 2 ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow]; nlinarith only [hu_le, norm_nonneg u]
  have hL0 : crossL α R_box 0 = Complex.I * (((2 * crossD α R_box : ℝ) : ℂ) * Real.pi) := by
    dsimp [crossL]
    rw [show (0 : ℂ) ^ 2 = 0 by ring, arcLogSafe_zero _ _ _ _ (by omega)]
    congr 2; push_cast; ring
  have hL_mem : (crossL α R_box u).im ∈ Ioo 0 Real.pi := by
    dsimp [crossL]
    refine arcLogSafe_im_mem_Ioo_closedBall (by omega) (by linarith only [hp.2.2.2.2.2.1])
      (by linarith only [hp.2.2.2.2.2.1]) ?_ (by linarith only [hp.2.2.2.2.2.2.2.1])
      hp.2.2.2.2.2.2.2.2.1 hu2_cb
    have hD_lt : crossD α R_box < 1 / 256 := hp.2.2.2.2.2.2.1
    linarith only [hD_lt]
  have hC_im : (crossCim α R_box u).im =
      crossSim α * ((crossL α R_box u).im - 2 * crossD α R_box * Real.pi) := by
    dsimp [crossCim]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im,
      hL0]
    simp
  have h_lo : -(crossSim α * (2 * crossD α R_box * Real.pi)) < (crossCim α R_box u).im := by
    rw [hC_im]; nlinarith only [hp.2.2.2.2.2.2.2.2.2.1, hL_mem.1]
  have h_hi : (crossCim α R_box u).im < crossSim α * Real.pi := by
    rw [hC_im]
    have hDp : 0 < 2 * crossD α R_box * Real.pi :=
      mul_pos (mul_pos two_pos hp.2.2.2.2.2.1) Real.pi_pos
    nlinarith only [hp.2.2.2.2.2.2.2.2.2.1, hL_mem.2, hDp]
  refine ⟨h_lo, h_hi, fun hu_sph h1 h2 => ?_⟩
  have hu_n1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
  have hu_ne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu_n1; norm_num at hu_n1
  have harg_ge : crossDeltaExp α R_box / 4 ≤ |u.arg| :=
    h1.trans (norm_sub_one_le_abs_arg hu_n1)
  have hneg_arg_ge : crossDeltaExp α R_box / 4 ≤ |(-u).arg| := by
    have hn1 : ‖-u‖ = 1 := by rw [norm_neg]; exact hu_n1
    have heq : (-u) - 1 = -(u + 1) := by ring
    have hnorm : ‖(-u) - 1‖ = ‖u + 1‖ := by rw [heq, norm_neg]
    exact (hnorm ▸ h2).trans (norm_sub_one_le_abs_arg hn1)
  rw [abs_arg_neg_eq_pi_sub hu_ne] at hneg_arg_ge
  have hu_ne0 : u.arg ≠ 0 := fun h => by
    rw [h, abs_zero] at harg_ge; linarith only [harg_ge, hp.2.1]
  let t : ℝ := if 0 < u.arg then u.arg / Real.pi else 1 + u.arg / Real.pi
  have ht_lo : crossDeltaExp α R_box / (4 * Real.pi) ≤ t := by
    dsimp [t]
    split_ifs with hp_arg
    · rw [abs_of_pos hp_arg] at harg_ge
      rw [le_div_iff₀ Real.pi_pos]
      have hdiv := harg_ge
      calc crossDeltaExp α R_box / (4 * Real.pi) * Real.pi
          = crossDeltaExp α R_box / 4 := by field_simp [Real.pi_ne_zero]
        _ ≤ u.arg := hdiv
    · have hlt : u.arg < 0 := lt_of_le_of_ne (not_lt.mp hp_arg) hu_ne0
      rw [abs_of_neg hlt] at hneg_arg_ge
      have hdiv : crossDeltaExp α R_box / (4 * Real.pi) ≤ (Real.pi + u.arg) / Real.pi := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos) Real.pi_pos]
        nlinarith only [hneg_arg_ge, Real.pi_pos]
      have heq : 1 + u.arg / Real.pi = (Real.pi + u.arg) / Real.pi := by
        field_simp [Real.pi_ne_zero]
      linarith only [hdiv, heq]
  have ht_hi : t ≤ 1 - crossDeltaExp α R_box / (4 * Real.pi) := by
    dsimp [t]
    split_ifs with hp_arg
    · rw [abs_of_pos hp_arg] at hneg_arg_ge
      have hdiv : u.arg / Real.pi ≤ (Real.pi - crossDeltaExp α R_box / 4) / Real.pi :=
        div_le_div_of_nonneg_right (by linarith only [hneg_arg_ge]) Real.pi_pos.le
      have heq : (Real.pi - crossDeltaExp α R_box / 4) / Real.pi =
          1 - crossDeltaExp α R_box / (4 * Real.pi) := by field_simp [Real.pi_ne_zero]
      linarith only [hdiv, heq]
    · have hlt : u.arg < 0 := lt_of_le_of_ne (not_lt.mp hp_arg) hu_ne0
      rw [abs_of_neg hlt] at harg_ge
      have heq : 1 + u.arg / Real.pi = 1 - (-u.arg) / Real.pi := by ring
      have hdiv : crossDeltaExp α R_box / (4 * Real.pi) ≤ (-u.arg) / Real.pi := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) Real.pi_pos) Real.pi_pos]
        nlinarith only [harg_ge, Real.pi_pos]
      linarith only [heq, hdiv]
  have hu2_eq : u ^ 2 = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    have hu_eq : u = Complex.exp ((u.arg : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_n1, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have heq2 : u ^ 2 = Complex.exp ((2 * u.arg : ℂ) * Complex.I) := by
      conv_lhs => rw [hu_eq, sq, ← Complex.exp_add]
      congr 1; ring
    rw [heq2]
    dsimp [t]
    split_ifs with hp_arg
    · have hc : 2 * Real.pi * (u.arg / Real.pi) = 2 * u.arg := by field_simp [Real.pi_ne_zero]
      rw [hc]; push_cast; rfl
    · have hc : 2 * Real.pi * (1 + u.arg / Real.pi) = 2 * u.arg + 2 * Real.pi := by
        field_simp [Real.pi_ne_zero]; ring
      rw [hc]
      have h_add : ((2 * u.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          (2 * (u.arg : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [h_add, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hd_step : crossD α R_box + (crossD α R_box / 4) / 2 + crossD α R_box / 4 ≤
      crossDeltaExp α R_box / (4 * Real.pi) := by
    have heq : crossD α R_box = crossDeltaExp α R_box / (32 * Real.pi) := rfl
    rw [heq]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [show crossDeltaExp α R_box / (32 * Real.pi) +
        crossDeltaExp α R_box / (32 * Real.pi) / 4 / 2 +
        crossDeltaExp α R_box / (32 * Real.pi) / 4 =
        (11 / 256) * (crossDeltaExp α R_box / Real.pi) by ring,
      show crossDeltaExp α R_box / (4 * Real.pi) =
        (64 / 256) * (crossDeltaExp α R_box / Real.pi) by ring]
    nlinarith only [div_pos hp.2.1 hpi]
  have hL_le := arcLogSafe_im_le_outside (a := -crossD α R_box) (b := crossD α R_box)
    (ρ := crossRhoArc α R_box) (w_sm := crossD α R_box / 4) (γ := crossD α R_box / 4)
    (t := t) (K := 3) (by omega) (by linarith only [hp.2.2.2.2.2.1])
    (by linarith only [hp.2.2.2.2.2.1]) (by linarith only [hp.2.2.2.2.2.2.2.1])
    hp.2.2.2.2.2.2.2.2.1 (by linarith only [hp.2.2.2.2.2.1])
    (le_trans hd_step ht_lo) (le_trans ht_hi (by linarith only [hd_step]))
  rw [← hu2_eq] at hL_le
  have hsin_ge : crossD α R_box / 2 ≤ Real.sin (Real.pi * (crossD α R_box / 4)) := by
    have hmul := Real.mul_le_sin (x := Real.pi * (crossD α R_box / 4))
      (by nlinarith only [Real.pi_pos, hp.2.2.2.2.2.1])
      (by nlinarith only [Real.pi_pos, hp.2.2.2.2.2.2.1])
    have heq : 2 / Real.pi * (Real.pi * (crossD α R_box / 4)) = crossD α R_box / 2 := by
      field_simp [Real.pi_ne_zero]; ring
    linarith only [hmul, heq]
  have hsin_pos : 0 < Real.sin (Real.pi * (crossD α R_box / 4)) :=
    lt_of_lt_of_le (by linarith only [hp.2.2.2.2.2.1]) hsin_ge
  have h_err_le : 2 * ((1 - crossRhoArc α R_box) / (1 + crossRhoArc α R_box)) /
      Real.sin (Real.pi * (crossD α R_box / 4)) ≤ crossD α R_box * Real.pi := by
    have hnum_le : 2 * ((1 - crossRhoArc α R_box) / (1 + crossRhoArc α R_box)) ≤
        crossD α R_box ^ 2 / 2 := by
      have h1r : 1 - crossRhoArc α R_box = crossD α R_box ^ 2 / 4 := by
        dsimp [crossRhoArc]; ring
      have hden : 1 ≤ 1 + crossRhoArc α R_box := by linarith only [hp.2.2.2.2.2.2.2.1]
      rw [h1r]
      calc 2 * ((crossD α R_box ^ 2 / 4) / (1 + crossRhoArc α R_box))
          ≤ 2 * ((crossD α R_box ^ 2 / 4) / 1) := by gcongr
        _ = crossD α R_box ^ 2 / 2 := by ring
    have hq_le : 2 * ((1 - crossRhoArc α R_box) / (1 + crossRhoArc α R_box)) /
        Real.sin (Real.pi * (crossD α R_box / 4)) ≤
        (crossD α R_box ^ 2 / 2) / (crossD α R_box / 2) :=
      div_le_div₀ (by positivity) hnum_le (by linarith only [hp.2.2.2.2.2.1]) hsin_ge
    have hsimp : (crossD α R_box ^ 2 / 2) / (crossD α R_box / 2) = crossD α R_box := by
      field_simp [hp.2.2.2.2.2.1.ne']
    have hpi3 : Real.pi > 3 := Real.pi_gt_three
    nlinarith only [hq_le, hsimp, hpi3, hp.2.2.2.2.2.1]
  have hL_le' : (crossL α R_box u).im ≤ crossD α R_box * Real.pi :=
    le_trans hL_le h_err_le
  rw [hC_im]
  nlinarith only [hp.2.2.2.2.2.2.2.2.2.1, hL_le']

private lemma differentiableAt_crossWplus_aux (eta rho : ℂ) {u : ℂ}
    (hslit : 1 - rho * u ^ 2 ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (fun v : ℂ => -(eta * Complex.log (1 - rho * v ^ 2))) u := by
  have hinner : HasDerivAt (fun v : ℂ => 1 - rho * v ^ 2) _ u :=
    ((hasDerivAt_pow 2 u).const_mul rho).const_sub 1
  exact ((hinner.clog hslit).const_mul eta).neg.differentiableAt

private lemma contDiffOn_crossGamma {α R_box : ℝ} (hα0 : 0 < α) :
    ContDiffOn ℂ 1 (Function.uncurry (crossGamma α R_box))
      (Set.univ ×ˢ Metric.ball (0 : ℂ) (crossUuRadius α R_box)) := by
  have hp := crossParam_pos (R_box := R_box) hα0
  have hdiff_Wplus : DifferentiableOn ℂ (crossWplus α R_box)
      (Metric.ball (0 : ℂ) (crossUuRadius α R_box)) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have hu_sq : ‖u‖ ^ 2 < (crossRho0 α R_box)⁻¹ := by
      have hlt := lt_of_lt_of_le hu (min_le_left _ _)
      have hsq := (Real.lt_sqrt (norm_nonneg u)).mp hlt
      linarith only [hsq]
    have hre_pos : 0 < (1 - (crossRho0 α R_box : ℂ) * u ^ 2).re := by
      have hbn : ‖(crossRho0 α R_box : ℂ) * u ^ 2‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by linarith only [hp.2.2.2.1])]
        have := mul_lt_mul_of_pos_left hu_sq (by linarith only [hp.2.2.2.1])
        rwa [mul_inv_cancel₀ (by linarith only [hp.2.2.2.1])] at this
      have := (Complex.re_le_norm _).trans_lt hbn
      rw [Complex.sub_re, Complex.one_re]
      linarith only [this]
    have hslit : 1 - (crossRho0 α R_box : ℂ) * u ^ 2 ∈ Complex.slitPlane :=
      Or.inl hre_pos
    exact (differentiableAt_crossWplus_aux _ _ hslit).differentiableWithinAt
  have hdiff_L : DifferentiableOn ℂ (crossL α R_box)
      (Metric.ball (0 : ℂ) (crossUuRadius α R_box)) := by
    intro u hu
    have hu_mem : u ^ 2 ∈ Metric.ball (0 : ℂ) (crossRhoArc α R_box)⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      have hlt := lt_of_lt_of_le hu (min_le_right _ _)
      have hsq := (Real.lt_sqrt (norm_nonneg u)).mp hlt
      rwa [norm_pow]
    have hL := differentiableOn_arcLogSafe (-crossD α R_box) (crossD α R_box)
      (by linarith only [hp.2.2.2.2.2.2.2.1]) (crossD α R_box / 4) 3 (u ^ 2) hu_mem
    have hda := hL.differentiableAt (Metric.isOpen_ball.mem_nhds hu_mem)
    exact (hda.comp u (differentiableAt_id.pow 2)).differentiableWithinAt
  have hcd_Wp : ContDiffOn ℂ 1 (crossWplus α R_box)
      (Metric.ball (0 : ℂ) (crossUuRadius α R_box)) :=
    fun u hu => (((hdiff_Wplus.analyticOnNhd Metric.isOpen_ball) u hu).contDiffAt
      (n := 1)).contDiffWithinAt
  have hcd_L : ContDiffOn ℂ 1 (crossL α R_box)
      (Metric.ball (0 : ℂ) (crossUuRadius α R_box)) :=
    fun u hu => (((hdiff_L.analyticOnNhd Metric.isOpen_ball) u hu).contDiffAt
      (n := 1)).contDiffWithinAt
  have hcd_Wp_prod : ContDiffOn ℂ 1 (fun q : (Fin 3 → ℂ) × ℂ => crossWplus α R_box q.2)
      (Set.univ ×ˢ Metric.ball (0 : ℂ) (crossUuRadius α R_box)) :=
    hcd_Wp.comp contDiff_snd.contDiffOn (fun _ hq => hq.2)
  have hcd_L_prod : ContDiffOn ℂ 1 (fun q : (Fin 3 → ℂ) × ℂ => crossL α R_box q.2)
      (Set.univ ×ˢ Metric.ball (0 : ℂ) (crossUuRadius α R_box)) :=
    hcd_L.comp contDiff_snd.contDiffOn (fun _ hq => hq.2)
  have hcd_C_prod : ContDiffOn ℂ 1 (fun q : (Fin 3 → ℂ) × ℂ => crossCim α R_box q.2)
      (Set.univ ×ˢ Metric.ball (0 : ℂ) (crossUuRadius α R_box)) := by
    have heq : (fun q : (Fin 3 → ℂ) × ℂ => crossCim α R_box q.2) =
        fun q => (crossSim α : ℂ) * (crossL α R_box q.2 - crossL α R_box 0) := rfl
    rw [heq]
    exact contDiffOn_const.mul (hcd_L_prod.sub contDiffOn_const)
  refine contDiffOn_pi.mpr fun k => ?_
  have hcd_z : ContDiffOn ℂ 1 (fun q : (Fin 3 → ℂ) × ℂ => q.1 k)
      (Set.univ ×ˢ Metric.ball (0 : ℂ) (crossUuRadius α R_box)) :=
    ((contDiff_apply ℂ (fun _ => ℂ) k).comp contDiff_fst).contDiffOn
  dsimp [Function.uncurry, crossGamma]
  split_ifs with hk
  · subst hk
    exact (hcd_z.add hcd_C_prod).add (contDiffOn_const.mul hcd_Wp_prod)
  · exact (hcd_z.add hcd_C_prod).sub hcd_Wp_prod

private lemma crossGamma_im_mem {α R_box : ℝ} (hα0 : 0 < α)
    {Z : Fin 3 → ℂ} (hZ : Z ∈ crossW α R_box)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    ∀ k : Fin 3, (crossGamma α R_box Z u k).im ∈ Ioo (α / 4) (Real.pi - α / 4) := by
  have hp := crossParam_pos (R_box := R_box) hα0
  have hWp_abs := abs_lt.mp (crossWplus_re_im_bounds (R_box := R_box) hα0 hu).1
  have hC := crossCim_bounds (R_box := R_box) hα0 hu
  have hD_lt : 2 * crossD α R_box * Real.pi < 1 / 2 := by
    have hpi_lt : Real.pi < 4 := by linarith only [Real.pi_lt_four]
    nlinarith only [hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hpi_lt, Real.pi_pos]
  have hC_lo : -(α / 128) < (crossCim α R_box u).im := by
    have h1 : crossSim α * (2 * crossD α R_box * Real.pi) < crossSim α * (1 / 2) :=
      mul_lt_mul_of_pos_left hD_lt hp.2.2.2.2.2.2.2.2.2.1
    have h2 : crossSim α * (1 / 2) = α / 128 := by dsimp [crossSim]; ring
    linarith only [hC.1, h1, h2]
  have hC_hi : (crossCim α R_box u).im < α / 16 := by
    have hpi_lt : Real.pi < 4 := by linarith only [Real.pi_lt_four]
    have h1 : crossSim α * Real.pi < crossSim α * 4 :=
      mul_lt_mul_of_pos_left hpi_lt hp.2.2.2.2.2.2.2.2.2.1
    have h2 : crossSim α * 4 = α / 16 := by dsimp [crossSim]; ring
    linarith only [hC.2.1, h1, h2]
  intro k
  dsimp [crossGamma]
  split_ifs with hk
  · rw [Complex.add_im, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero]
    exact ⟨by linarith only [(hZ.2.1 2).1, hC_lo, hWp_abs.1, hα0],
      by linarith only [(hZ.2.1 2).2, hC_hi, hWp_abs.2, hα0]⟩
  · rw [Complex.sub_im, Complex.add_im]
    exact ⟨by linarith only [(hZ.2.1 k).1, hC_lo, hWp_abs.2, hα0],
      by linarith only [(hZ.2.1 k).2, hC_hi, hWp_abs.1, hα0]⟩

private lemma crossGamma_zero {α R_box : ℝ} (Z : Fin 3 → ℂ) :
    crossGamma α R_box Z 0 = Z := by
  have hWp0 : crossWplus α R_box 0 = 0 := by dsimp [crossWplus]; simp
  have hC0 : crossCim α R_box 0 = 0 := by dsimp [crossCim]; simp
  ext k
  dsimp [crossGamma]
  split_ifs with hk
  · subst hk; simp [hWp0, hC0]
  · simp [hWp0, hC0]

private lemma crossW_subset_logStripBase3 {α R_box : ℝ} (hα0 : 0 < α) :
    crossW α R_box ⊆ TubeDomain logStripBase3 := by
  intro Z hZ k
  change |(Z k).im| < Real.pi
  exact abs_lt.mpr ⟨by linarith only [(hZ.2.1 k).1, hα0, Real.pi_pos],
    by linarith only [(hZ.2.1 k).2, hα0]⟩

private lemma crossGamma_closed_domZExt {α R_box : ℝ} (hα0 : 0 < α)
    {Z : Fin 3 → ℂ} (hZ : Z ∈ crossB0 α R_box)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    crossGamma α R_box Z u ∈ domZExt α := by
  have hp := crossParam_pos (R_box := R_box) hα0
  have him := crossGamma_im_mem hα0 hZ.1 hu
  have hC := crossCim_bounds (R_box := R_box) hα0 hu
  have hC_hi : (crossCim α R_box u).im < α / 16 := by
    have hpi_lt : Real.pi < 4 := by linarith only [Real.pi_lt_four]
    have h1 : crossSim α * Real.pi < crossSim α * 4 :=
      mul_lt_mul_of_pos_left hpi_lt hp.2.2.2.2.2.2.2.2.2.1
    have h2 : crossSim α * 4 = α / 16 := by dsimp [crossSim]; ring
    linarith only [hC.2.1, h1, h2]
  have hsum_im : (crossGamma α R_box Z u 0).im + (crossGamma α R_box Z u 1).im +
      (crossGamma α R_box Z u 2).im =
      (Z 0).im + (Z 1).im + (Z 2).im + 3 * (crossCim α R_box u).im := by
    simp only [crossGamma, Fin.reduceEq, ↓reduceIte, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    ring
  have hsum_Z : (Z 0).im + (Z 1).im + (Z 2).im = ∑ k : Fin 3, (Z k).im :=
    (Fin.sum_univ_three fun k => (Z k).im).symm
  have hball : crossGamma α R_box Z u ∈ TubeDomain ballXBase3 := by
    refine ⟨fun k => abs_lt.mpr ⟨by linarith only [(him k).1, hα0, Real.pi_pos],
      by linarith only [(him k).2, hα0]⟩, ?_⟩
    dsimp [ballXBase3]
    rw [abs_of_pos (by linarith only [(him 0).1, hα0]),
      abs_of_pos (by linarith only [(him 1).1, hα0]),
      abs_of_pos (by linarith only [(him 2).1, hα0]), hsum_im, hsum_Z]
    linarith only [hZ.2, hC_hi, hα0]
  exact ⟨fun k => hball.1 k, Or.inl (mem_m5D1Domain3_of_ballX hball)⟩

private lemma crossGamma_sphere_domZExt {α R_box : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 4)
    {Z : Fin 3 → ℂ} (hZ : Z ∈ crossW α R_box)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    crossGamma α R_box Z u ∈ domZExt α := by
  have hp := crossParam_pos (R_box := R_box) hα0
  have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hu
  have him := crossGamma_im_mem hα0 hZ hu_cb
  have hlog : crossGamma α R_box Z u ∈ TubeDomain logStripBase3 := fun k =>
    abs_lt.mpr ⟨by linarith only [(him k).1, hα0, Real.pi_pos], by linarith only [(him k).2, hα0]⟩
  refine ⟨hlog, ?_⟩
  by_cases hnear : ‖u - 1‖ < crossDeltaExp α R_box / 4 ∨ ‖u + 1‖ < crossDeltaExp α R_box / 4
  · have hWp_re := (crossWplus_re_im_bounds (R_box := R_box) hα0 hu_cb).2 hnear
    have hppp : crossGamma α R_box Z u ∈ TubeDomain pppStripBase3 := fun k =>
      ⟨by linarith only [(him k).1, hα0], by linarith only [(him k).2, hα0]⟩
    have hneg : ∀ k : Fin 3, (invExpMap3 (crossGamma α R_box Z u) k).im < 0 := fun k =>
      (invExpMap3_im_neg_iff hlog k).mpr (hppp k).1
    have harg : ∀ k : Fin 3, (-invExpMap3 (crossGamma α R_box Z u) k).arg =
        (crossGamma α R_box Z u k).im := fun k => neg_invExpMap3_arg hlog k
    have hnorm : ∀ k : Fin 3, Real.log ‖invExpMap3 (crossGamma α R_box Z u) k‖ =
        (crossGamma α R_box Z u k).re := fun k => by
      rw [invExpMap3, norm_neg, Complex.norm_exp, Real.log_exp]
    refine mem_m5DomExtSet_of_dominating (by linarith only [hα0]) hneg 2 (fun k => ?_) ?_
      (fun k hkj => ?_)
    · rw [harg k]; exact ⟨by linarith only [(him k).1, hα0], (him k).2⟩
    · rw [harg 2]; linarith only [(him 2).1, hα0]
    · rw [hnorm k, hnorm 2]
      have hre_k : (crossGamma α R_box Z u k).re =
          (Z k).re + (crossCim α R_box u).re - (crossWplus α R_box u).re := by
        dsimp [crossGamma]; rw [ite_eq_right hkj]
        simp only [Complex.sub_re, Complex.add_re]
      have hre_2 : (crossGamma α R_box Z u 2).re =
          (Z 2).re + (crossCim α R_box u).re + 2 * (crossWplus α R_box u).re := by
        dsimp [crossGamma]
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      have hz_k : -(R_box + 2) < (Z k).re := (abs_lt.mp (hZ.1 k)).1
      have hz_2 : -(R_box + 2) < (Z 2).re := (abs_lt.mp (hZ.1 2)).1
      have hz_k' : (Z k).re < R_box + 2 := (abs_lt.mp (hZ.1 k)).2
      have hM_pos : 0 < domM (α / 4) := by
        have hΔ := domDelta_ge_four (α := α / 4) (by linarith only [hα0]) (by linarith only [hαh])
        have hM := domM_gt_domDelta (α / 4)
        linarith only [hΔ, hM]
      rw [hre_k, hre_2]
      dsimp [crossHNeed] at hWp_re
      linarith only [hz_k, hz_k', hz_2, hWp_re, hM_pos]
  · push Not at hnear
    have hC := (crossCim_bounds (R_box := R_box) hα0 hu_cb).2.2 hu hnear.1 hnear.2
    have hsum_im : (crossGamma α R_box Z u 0).im + (crossGamma α R_box Z u 1).im +
        (crossGamma α R_box Z u 2).im =
        (Z 0).im + (Z 1).im + (Z 2).im + 3 * (crossCim α R_box u).im := by
      simp only [crossGamma, Fin.reduceEq, ↓reduceIte, Complex.sub_im, Complex.add_im,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
      ring
    have hsum_Z : (Z 0).im + (Z 1).im + (Z 2).im = ∑ k : Fin 3, (Z k).im :=
      (Fin.sum_univ_three fun k => (Z k).im).symm
    have hball : crossGamma α R_box Z u ∈ TubeDomain ballXBase3 := by
      refine ⟨hlog, ?_⟩
      dsimp [ballXBase3]
      rw [abs_of_pos (by linarith only [(him 0).1, hα0]),
        abs_of_pos (by linarith only [(him 1).1, hα0]),
        abs_of_pos (by linarith only [(him 2).1, hα0]), hsum_im, hsum_Z]
      have hdi : crossDeltaInit α R_box = 2 * crossSim α * crossD α R_box * Real.pi := rfl
      have hdp : 0 < crossSim α * crossD α R_box * Real.pi :=
        mul_pos (mul_pos hp.2.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.1) Real.pi_pos
      linarith only [hZ.2.2, hC, hdi, hdp]
    exact Or.inl (mem_m5D1Domain3_of_ballX hball)

private lemma isOpen_crossW (α R_box : ℝ) : IsOpen (crossW α R_box) := by
  have h1 : IsOpen { Z : Fin 3 → ℂ | ∀ k : Fin 3, |(Z k).re| < R_box + 2 } := by
    have heq : { Z : Fin 3 → ℂ | ∀ k : Fin 3, |(Z k).re| < R_box + 2 } =
        ⋂ k : Fin 3, { Z : Fin 3 → ℂ | |(Z k).re| < R_box + 2 } := by ext; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_Iio.preimage (continuous_abs.comp (Complex.continuous_re.comp (continuous_apply k)))
  have h2 : IsOpen { Z : Fin 3 → ℂ | ∀ k : Fin 3, (Z k).im ∈ Ioo (α / 2) (Real.pi - α / 2) } := by
    have heq : { Z : Fin 3 → ℂ | ∀ k : Fin 3, (Z k).im ∈ Ioo (α / 2) (Real.pi - α / 2) } =
        ⋂ k : Fin 3, { Z : Fin 3 → ℂ | (Z k).im ∈ Ioo (α / 2) (Real.pi - α / 2) } := by
      ext; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply k))
  have h3 : IsOpen
      { Z : Fin 3 → ℂ | ∑ k : Fin 3, (Z k).im < 2 * Real.pi + crossDeltaInit α R_box } :=
    isOpen_lt
      (continuous_finsetSum _ fun k _ => Complex.continuous_im.comp (continuous_apply k))
      continuous_const
  exact h1.inter (h2.inter h3)

private lemma isOpen_crossB0 (α R_box : ℝ) : IsOpen (crossB0 α R_box) := by
  rw [show crossB0 α R_box = crossW α R_box ∩
      {Z : Fin 3 → ℂ | ∑ k : Fin 3, (Z k).im < 2 * Real.pi - α / 4} by
    ext; simp [crossB0]]
  exact (isOpen_crossW α R_box).inter
    (isOpen_lt (continuous_finsetSum _ fun k _ => Complex.continuous_im.comp (continuous_apply k))
      continuous_const)

private lemma mem_Iio_lt_convex {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith only [hab]
    subst hb1; simpa using hy
  · have h1 := mul_lt_mul_of_pos_left hx ha_pos
    have h2 := mul_le_mul_of_nonneg_left hy.le hb
    have hc : a * c + b * c = c := by linear_combination c * hab
    linarith only [h1, h2, hc]

private lemma convex_crossW (α R_box : ℝ) : Convex ℝ (crossW α R_box) := by
  intro Z₁ h₁ Z₂ h₂ a b ha hb hab
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have htri : |a * (Z₁ k).re + b * (Z₂ k).re| ≤ a * |(Z₁ k).re| + b * |(Z₂ k).re| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    exact htri.trans_lt (mem_Iio_lt_convex ha hb hab (h₁.1 k) (h₂.1 k))
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mem_Ioo_convex ha hb hab (h₁.2.1 k) (h₂.2.1 k)
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact mem_Iio_lt_convex ha hb hab h₁.2.2 h₂.2.2

private lemma convex_crossB0 (α R_box : ℝ) : Convex ℝ (crossB0 α R_box) := by
  intro Z₁ h₁ Z₂ h₂ a b ha hb hab
  refine ⟨convex_crossW α R_box h₁.1 h₂.1 ha hb hab, ?_⟩
  change ∑ k : Fin 3, ((a • Z₁ + b • Z₂) k).im < 2 * Real.pi - α / 4
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  exact mem_Iio_lt_convex ha hb hab h₁.2 h₂.2

private lemma crossB0_center_mem {α R_box : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 4) (hR : 0 < R_box) :
    (fun _ : Fin 3 => Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) ∈ crossB0 α R_box := by
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hp := crossParam_pos (R_box := R_box) hα0
  refine ⟨⟨fun _ => by simp; linarith only [hR], fun _ => by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, one_mul]
      exact ⟨by linarith only [hαh, hpi3], by linarith only [hαh, hpi3]⟩, by
      dsimp
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, one_mul, zero_add, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      linarith only [hpi3, hp.2.2.2.2.2.2.2.2.2.2]⟩, by
    change ∑ _ : Fin 3, (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)).im < 2 * Real.pi - α / 4
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, one_mul, zero_add, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    linarith only [hpi3, hαh]⟩

private lemma crossB0_subset_domZExt {α R_box : ℝ} (hα0 : 0 < α) :
    crossB0 α R_box ⊆ crossW α R_box ∩ domZExt α := fun Z hZ => by
  refine ⟨hZ.1, crossW_subset_logStripBase3 hα0 hZ.1, Or.inl (mem_m5D1Domain3_of_ballX ?_)⟩
  refine ⟨crossW_subset_logStripBase3 hα0 hZ.1, ?_⟩
  dsimp [ballXBase3]
  have hp0 : 0 < (Z 0).im := by linarith only [(hZ.1.2.1 0).1, hα0]
  have hp1 : 0 < (Z 1).im := by linarith only [(hZ.1.2.1 1).1, hα0]
  have hp2 : 0 < (Z 2).im := by linarith only [(hZ.1.2.1 2).1, hα0]
  rw [abs_of_pos hp0, abs_of_pos hp1, abs_of_pos hp2]
  have hsum : (Z 0).im + (Z 1).im + (Z 2).im = ∑ k : Fin 3, (Z k).im :=
    (Fin.sum_univ_three fun k => (Z k).im).symm
  rw [hsum]; linarith only [hZ.2, hα0]

private lemma isPreconnected_crossW_inter_domZExt {α R_box : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 4)
    (hR : 0 < R_box) :
    IsPreconnected (crossW α R_box ∩ domZExt α) := by
  let Z₀ : Fin 3 → ℂ := fun _ => Complex.I * ((Real.pi / 2 : ℝ) : ℂ)
  have hZ₀_B0 : Z₀ ∈ crossB0 α R_box := crossB0_center_mem hα0 hαh hR
  have hZ₀_mem : Z₀ ∈ crossW α R_box ∩ domZExt α := crossB0_subset_domZExt hα0 hZ₀_B0
  have h_join : ∀ Z ∈ crossW α R_box ∩ domZExt α,
      JoinedIn (crossW α R_box ∩ domZExt α) Z Z₀ := fun Z ⟨hZW, hZ_log, hZ_ext⟩ => by
    have hZ_ppp : Z ∈ TubeDomain pppStripBase3 := fun k =>
      ⟨by linarith only [(hZW.2.1 k).1, hα0], by linarith only [(hZW.2.1 k).2, hα0]⟩
    let S : ℝ := ∑ k : Fin 3, (Z k).im
    let t₁ : ℝ := max 0 ((S - (2 * Real.pi - 3 * α / 8)) / 3)
    have ht₁_nn : 0 ≤ t₁ := le_max_left _ _
    let γ : ℝ → Fin 3 → ℂ := fun t k => Z k - (((t * t₁ : ℝ) : ℂ) * Complex.I)
    have hγ_cont : Continuous γ := continuous_pi fun k =>
      continuous_const.sub ((Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)).mul continuous_const)
    have hγ_in : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ crossW α R_box ∩ domZExt α := fun t ht => by
      have hs_nn : 0 ≤ t * t₁ := mul_nonneg ht.1 ht₁_nn
      have h_sum_ge : 2 * Real.pi - 3 * α / 8 ≤ S - 3 * (t * t₁) ∨ t₁ = 0 := by
        by_cases hS : S ≤ 2 * Real.pi - 3 * α / 8
        · right; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hS])
            (by norm_num))
        · left
          have ht₁_eq : t₁ = (S - (2 * Real.pi - 3 * α / 8)) / 3 :=
            max_eq_right (div_nonneg (by linarith only [not_le.mp hS]) (by norm_num))
          rw [ht₁_eq]
          nlinarith only [ht.2, not_le.mp hS]
      have him_lb : ∀ k : Fin 3, α / 2 < (γ t k).im := fun k => by
        simp only [γ, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
        rcases h_sum_ge with hge | ht0
        · have h_other : S - (Z k).im = ∑ j ∈ Finset.univ.erase k, (Z j).im := by
            dsimp [S]
            rw [← Finset.add_sum_erase Finset.univ (fun j => (Z j).im) (Finset.mem_univ k)]
            ring
          have h_sum_er : ∑ j ∈ Finset.univ.erase k, (Z j).im < 2 * (Real.pi - α / 2) := by
            have hlt : ∀ j ∈ Finset.univ.erase k, (Z j).im < Real.pi - α / 2 := fun j _ =>
              (hZW.2.1 j).2
            have hc : (Finset.univ.erase k).card = 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
            have hsum_lt := Finset.sum_lt_sum_of_nonempty (by
              rw [← Finset.card_pos, hc]; norm_num) hlt
            rw [Finset.sum_const, hc, nsmul_eq_mul] at hsum_lt
            exact hsum_lt
          have hs_eq : S - 3 * (t * t₁) =
              ((Z k).im - t * t₁) + ((S - (Z k).im) - 2 * (t * t₁)) := by ring
          linarith only [hge, hs_eq, h_other, h_sum_er, hα0, hs_nn]
        · simpa [ht0] using (hZW.2.1 k).1
      have hW_t : γ t ∈ crossW α R_box := by
        refine ⟨fun k => ?_, fun k => ⟨him_lb k, ?_⟩, ?_⟩
        · simpa [γ] using hZW.1 k
        · simp only [γ, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
          linarith only [(hZW.2.1 k).2, hs_nn]
        · simp only [γ, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          norm_num
          linarith only [hZW.2.2, hs_nn]
      refine ⟨hW_t, crossW_subset_logStripBase3 hα0 hW_t, ?_⟩
      refine rotShift3_maps_m5DomExtSet (by linarith only [hα0]) hZ_ppp hZ_ext hs_nn
        fun k => by
          have hk_im := him_lb k
          simp only [γ, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero] at hk_im
          linarith only [hk_im, hα0]
    have hγ1 : γ 1 ∈ crossB0 α R_box := by
      refine ⟨(hγ_in 1 ⟨zero_le_one, le_rfl⟩).1, ?_⟩
      simp only [γ, one_mul, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      change S - (3 : ℕ) * t₁ < 2 * Real.pi - α / 4
      norm_num
      have ht₁_ge : (S - (2 * Real.pi - 3 * α / 8)) / 3 ≤ t₁ := le_max_right _ _
      linarith only [ht₁_ge, hα0]
    have hJ1 : JoinedIn (crossW α R_box ∩ domZExt α) Z (γ 1) :=
      ⟨⟨⟨fun s => γ s.1, hγ_cont.comp continuous_subtype_val⟩,
          by ext k; simp [γ], rfl⟩,
        fun s => hγ_in s.1 s.2⟩
    have hJ2 : JoinedIn (crossW α R_box ∩ domZExt α) (γ 1) Z₀ := by
      let δ : ℝ → Fin 3 → ℂ := fun t k => ((1 - t : ℝ) : ℂ) * γ 1 k + (t : ℂ) * Z₀ k
      have hδ_cont : Continuous δ := continuous_pi fun k =>
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
          continuous_const).add
          ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
      have hδ_mem : ∀ t ∈ Icc (0 : ℝ) 1, δ t ∈ crossB0 α R_box := fun t ht => by
        have hcv := convex_crossB0 α R_box hγ1 hZ₀_B0
          (a := 1 - t) (b := t) (by linarith only [ht.2]) ht.1 (by ring)
        convert hcv using 1
      exact ⟨⟨⟨fun s => δ s.1, hδ_cont.comp continuous_subtype_val⟩,
          by ext k; simp [δ], by ext k; simp [δ]⟩,
        fun s => crossB0_subset_domZExt hα0 (hδ_mem s.1 s.2)⟩
    exact hJ1.trans hJ2
  have h_sub_cc : crossW α R_box ∩ domZExt α ⊆
      connectedComponentIn (crossW α R_box ∩ domZExt α) Z₀ := by
    intro Z hZ
    obtain ⟨p, hp⟩ := h_join Z hZ
    exact (isPreconnected_range p.continuous).subset_connectedComponentIn ⟨1, p.target⟩
      (Set.range_subset_iff.mpr hp) ⟨0, p.source⟩
  have heq : crossW α R_box ∩ domZExt α =
      connectedComponentIn (crossW α R_box ∩ domZExt α) Z₀ :=
    Set.Subset.antisymm h_sub_cc (connectedComponentIn_subset _ _)
  rw [heq]
  exact isPreconnected_connectedComponentIn

def crossPatchZ {α R_box : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 4) (hR : 0 < R_box) :
    HartogsPatchDataC 3 (domZExt α) where
  W := crossW α R_box
  W' := crossW α R_box
  B₀ := crossB0 α R_box
  U_z := Set.univ
  U_u := Metric.ball (0 : ℂ) (crossUuRadius α R_box)
  γ := crossGamma α R_box
  hW_open := isOpen_crossW α R_box
  hW_conn := ⟨⟨_, (crossB0_center_mem hα0 hαh hR).1⟩, (convex_crossW α R_box).isPreconnected⟩
  h_inter_pre := isPreconnected_crossW_inter_domZExt hα0 hαh hR
  hB₀_open := isOpen_crossB0 α R_box
  hB₀_ne := ⟨_, crossB0_center_mem hα0 hαh hR⟩
  hB₀_sub := crossB0_subset_domZExt hα0
  hUz_open := isOpen_univ
  hUu_open := Metric.isOpen_ball
  hW_sub := Set.subset_univ _
  hcb_sub := Metric.closedBall_subset_ball (one_lt_crossUuRadius hα0)
  hγ := contDiffOn_crossGamma hα0
  hγ0 := fun _ _ => crossGamma_zero _
  h_sphere := fun _ hZ _ hu => crossGamma_sphere_domZExt hα0 hαh hZ hu
  h_closed := fun _ hZ _ hu => crossGamma_closed_domZExt hα0 hZ hu
  hW'_open := isOpen_crossW α R_box
  hW'_sub := Subset.rfl

def D_init (α R_box : ℝ) : Set (Fin 3 → ℂ) :=
  m5DomExtSet (α / 4) ∪ invExpMap3 '' crossW α R_box

lemma isOpen_D_init {α R_box : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 4) :
    IsOpen (D_init α R_box) := by
  have hdom_eq : m5DomExtSet (α / 4) = m5D1Domain3 ∪ ⋃ i :
      Fin 3 × { θc : ℝ // θc ∈ Ioo ((α / 4) / 2) (Real.pi - α / 4) },
      (domPatchC (by linarith only [hα0]) (by linarith only [hαh]) i).W' := by
    dsimp [m5DomExtSet, domPatchC, permHartogsPatchC, pushforwardHartogsPatchC, domHartogsPatchZ]
  have hdom_open : IsOpen (m5DomExtSet (α / 4)) := by
    rw [hdom_eq]
    exact isOpen_m5D1Domain3.union (isOpen_iUnion fun i => (domPatchC _ _ i).hW'_open)
  exact hdom_open.union
    (isOpen_invExpMap3_image (isOpen_crossW α R_box) (crossW_subset_logStripBase3 hα0))

lemma m5D1Domain3_subset_D_init (α R_box : ℝ) : m5D1Domain3 ⊆ D_init α R_box :=
  fun _ h => Or.inl (Or.inl h)

lemma isHolomorphicExtensionDomainC_m5D1Domain3_D_init {α R_box : ℝ}
    (hα0 : 0 < α) (hαh : α ≤ 1 / 4) (hR : 0 < R_box) :
    IsHolomorphicExtensionDomainC m5D1Domain3 (D_init α R_box) := by
  have h1 : IsHolomorphicExtensionDomainC m5D1Domain3 (m5DomExtSet (α / 4)) :=
    isHolomorphicExtensionDomainC_m5D1Domain3_domExt (by linarith only [hα0])
      (by linarith only [hαh])
  have hdom_eq : m5DomExtSet (α / 4) = m5D1Domain3 ∪ ⋃ i :
      Fin 3 × { θc : ℝ // θc ∈ Ioo ((α / 4) / 2) (Real.pi - α / 4) },
      (domPatchC (by linarith only [hα0]) (by linarith only [hαh]) i).W' := by
    dsimp [m5DomExtSet, domPatchC, permHartogsPatchC, pushforwardHartogsPatchC, domHartogsPatchZ]
  have hdom_open : IsOpen (m5DomExtSet (α / 4)) := by
    rw [hdom_eq]
    exact isOpen_m5D1Domain3.union (isOpen_iUnion fun i => (domPatchC _ _ i).hW'_open)
  let P_W : Unit → HartogsPatchDataC 3 (m5DomExtSet (α / 4)) := fun _ =>
    { W := invExpMap3 '' crossW α R_box
      W' := invExpMap3 '' crossW α R_box
      B₀ := invExpMap3 '' crossB0 α R_box
      U_z := invExpMap3 '' crossW α R_box
      U_u := Metric.ball (0 : ℂ) (crossUuRadius α R_box)
      γ := fun W u => invExpMap3 (crossGamma α R_box (invLogMap3 W) u)
      hW_open := isOpen_invExpMap3_image (isOpen_crossW α R_box)
        (crossW_subset_logStripBase3 hα0)
      hW_conn := (crossPatchZ hα0 hαh hR).hW_conn.image invExpMap3
        continuous_invExpMap3.continuousOn
      h_inter_pre := by
        have heq : (invExpMap3 '' crossW α R_box) ∩ m5DomExtSet (α / 4) =
            invExpMap3 '' (crossW α R_box ∩ domZExt α) := by
          ext W; constructor
          · rintro ⟨⟨Z, hZ, rfl⟩, hW⟩
            exact ⟨Z, ⟨hZ, crossW_subset_logStripBase3 hα0 hZ, hW⟩, rfl⟩
          · rintro ⟨Z, ⟨hZ, _, hW⟩, rfl⟩
            exact ⟨⟨Z, hZ, rfl⟩, hW⟩
        rw [heq]
        exact (isPreconnected_crossW_inter_domZExt hα0 hαh hR).image invExpMap3
          continuous_invExpMap3.continuousOn
      hB₀_open := isOpen_invExpMap3_image (isOpen_crossB0 α R_box)
        ((crossB0_subset_domZExt hα0).trans
          (Set.inter_subset_left.trans (crossW_subset_logStripBase3 hα0)))
      hB₀_ne := ⟨invExpMap3 _, _, crossB0_center_mem hα0 hαh hR, rfl⟩
      hB₀_sub := by
        rintro _ ⟨Z, hZ, rfl⟩
        have h := crossB0_subset_domZExt hα0 hZ
        exact ⟨⟨Z, h.1, rfl⟩, h.2.2⟩
      hUz_open := isOpen_invExpMap3_image (isOpen_crossW α R_box)
        (crossW_subset_logStripBase3 hα0)
      hUu_open := Metric.isOpen_ball
      hW_sub := Subset.rfl
      hcb_sub := Metric.closedBall_subset_ball (one_lt_crossUuRadius hα0)
      hγ := by
        have h_log_pair : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => (invLogMap3 p.1, p.2))
            ((invExpMap3 '' crossW α R_box) ×ˢ
              Metric.ball (0 : ℂ) (crossUuRadius α R_box)) := by
          refine (contDiffOn_invLogMap3.comp contDiff_fst.contDiffOn fun p hp => ?_).prodMk
            contDiff_snd.contDiffOn
          rcases hp.1 with ⟨Z, hZ, hZ_eq⟩
          rw [← hZ_eq]
          exact invExpMap3_mem_invariantCutDomain3 (crossW_subset_logStripBase3 hα0 hZ)
        have h_inner : ContDiffOn ℂ 1
            (fun p : (Fin 3 → ℂ) × ℂ => crossGamma α R_box (invLogMap3 p.1) p.2)
            ((invExpMap3 '' crossW α R_box) ×ˢ
              Metric.ball (0 : ℂ) (crossUuRadius α R_box)) :=
          (contDiffOn_crossGamma hα0).comp h_log_pair fun p hp => ⟨Set.mem_univ _, hp.2⟩
        exact contDiff_invExpMap3.comp_contDiffOn h_inner
      hγ0 := by
        rintro _ ⟨Z, hZ, rfl⟩
        rw [invLogMap3_invExpMap3 (crossW_subset_logStripBase3 hα0 hZ.1), crossGamma_zero Z]
      h_sphere := by
        rintro _ ⟨Z, hZ, rfl⟩ u hu
        rw [invLogMap3_invExpMap3 (crossW_subset_logStripBase3 hα0 hZ)]
        exact (crossGamma_sphere_domZExt hα0 hαh hZ hu).2
      h_closed := by
        rintro _ ⟨Z, hZ, rfl⟩ u hu
        rw [invLogMap3_invExpMap3 (crossW_subset_logStripBase3 hα0 hZ.1)]
        exact (crossGamma_closed_domZExt hα0 hZ hu).2
      hW'_open := isOpen_invExpMap3_image (isOpen_crossW α R_box)
        (crossW_subset_logStripBase3 hα0)
      hW'_sub := Subset.rfl }
  have hD_eq : D_init α R_box = m5DomExtSet (α / 4) ∪ ⋃ i : Unit, (P_W i).W' := by
    ext W; simp [D_init, P_W]
  have h2 : IsHolomorphicExtensionDomainC (m5DomExtSet (α / 4)) (D_init α R_box) := by
    rw [hD_eq]
    refine isHolomorphicExtensionDomainC_simultaneous_patches hdom_open P_W ?_ ?_
    · have hconn_ext : IsConnected (m5DomExtSet (α / 4)) := h1.2.1
      have hconn_W : IsConnected (invExpMap3 '' crossW α R_box) := (P_W ()).hW_conn
      have h_ne : (m5DomExtSet (α / 4) ∩ (invExpMap3 '' crossW α R_box)).Nonempty :=
        ⟨invExpMap3 _, (crossB0_subset_domZExt hα0
          (crossB0_center_mem hα0 hαh hR)).2.2,
          ⟨_, (crossB0_center_mem hα0 hαh hR).1, rfl⟩⟩
      rw [Set.iUnion_const]
      exact ⟨⟨basePointInv3, Or.inl (Or.inl (Or.inl (Or.inl
        (jostNegOctant3_subset_invariantPermutedTube3 basePointInv3_mem_jostNegOctant3))))⟩,
        hconn_ext.isPreconnected.union' h_ne hconn_W.isPreconnected⟩
    · rintro _ _ _ ⟨⟨Z, hZ, rfl⟩, _⟩
      let S : ℝ := ∑ k : Fin 3, (Z k).im
      let t₁ : ℝ := max 0 ((S - (2 * Real.pi - 3 * α / 8)) / 3)
      have ht₁_nn : 0 ≤ t₁ := le_max_left _ _
      let γ : ℝ → Fin 3 → ℂ := fun t k => Z k - (((t * t₁ : ℝ) : ℂ) * Complex.I)
      have hγ_cont : Continuous γ := continuous_pi fun k =>
        continuous_const.sub ((Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)).mul continuous_const)
      have hγ_in : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ crossW α R_box := fun t ht => by
        have hs_nn : 0 ≤ t * t₁ := mul_nonneg ht.1 ht₁_nn
        have h_sum_ge : 2 * Real.pi - 3 * α / 8 ≤ S - 3 * (t * t₁) ∨ t₁ = 0 := by
          by_cases hS : S ≤ 2 * Real.pi - 3 * α / 8
          · right; exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith only [hS])
              (by norm_num))
          · left
            have ht₁_eq : t₁ = (S - (2 * Real.pi - 3 * α / 8)) / 3 :=
              max_eq_right (div_nonneg (by linarith only [not_le.mp hS]) (by norm_num))
            rw [ht₁_eq]
            nlinarith only [ht.2, not_le.mp hS]
        refine ⟨fun k => by simpa [γ] using hZ.1 k, fun k => ⟨?_, ?_⟩, ?_⟩
        · simp only [γ, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
          rcases h_sum_ge with hge | ht0
          · have h_other : S - (Z k).im = ∑ j ∈ Finset.univ.erase k, (Z j).im := by
              dsimp [S]
              rw [← Finset.add_sum_erase Finset.univ (fun j => (Z j).im) (Finset.mem_univ k)]
              ring
            have h_sum_er : ∑ j ∈ Finset.univ.erase k, (Z j).im < 2 * (Real.pi - α / 2) := by
              have hlt : ∀ j ∈ Finset.univ.erase k, (Z j).im < Real.pi - α / 2 := fun j _ =>
                (hZ.2.1 j).2
              have hc : (Finset.univ.erase k).card = 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
              have hsum_lt := Finset.sum_lt_sum_of_nonempty (by
                rw [← Finset.card_pos, hc]; norm_num) hlt
              rw [Finset.sum_const, hc, nsmul_eq_mul] at hsum_lt
              exact hsum_lt
            have hs_eq : S - 3 * (t * t₁) =
                ((Z k).im - t * t₁) + ((S - (Z k).im) - 2 * (t * t₁)) := by ring
            linarith only [hge, hs_eq, h_other, h_sum_er, hα0, hs_nn]
          · simpa [ht0] using (hZ.2.1 k).1
        · simp only [γ, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
          linarith only [(hZ.2.1 k).2, hs_nn]
        · simp only [γ, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          norm_num
          linarith only [hZ.2.2, hs_nn]
      have hγ1 : γ 1 ∈ crossB0 α R_box := by
        refine ⟨hγ_in 1 ⟨zero_le_one, le_rfl⟩, ?_⟩
        simp only [γ, one_mul, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        change S - (3 : ℕ) * t₁ < 2 * Real.pi - α / 4
        norm_num
        have ht₁_ge : (S - (2 * Real.pi - 3 * α / 8)) / 3 ≤ t₁ := le_max_right _ _
        linarith only [ht₁_ge, hα0]
      refine ⟨⟨fun t => invExpMap3 (γ t.1),
          (continuous_invExpMap3.comp hγ_cont).comp continuous_subtype_val⟩,
        fun t => ⟨⟨γ t.1, hγ_in t.1 t.2, rfl⟩, ⟨γ t.1, hγ_in t.1 t.2, rfl⟩⟩, ?_, ?_⟩
      · have h0 : γ 0 = Z := by ext k; simp [γ]
        change invExpMap3 (γ 0) = invExpMap3 Z
        rw [h0]
      · exact (crossB0_subset_domZExt hα0 hγ1).2.2
  exact isHolomorphicExtensionDomainC_trans h1 h2

lemma mem_D_init_of_sum_lt {α R_box : ℝ} {Z : Fin 3 → ℂ}
    (h_re : ∀ k : Fin 3, |(Z k).re| < R_box + 2)
    (h_im : ∀ k : Fin 3, (Z k).im ∈ Ioo (α / 2) (Real.pi - α / 2))
    (h_sum : ∑ k : Fin 3, (Z k).im < 2 * Real.pi + crossDeltaInit α R_box) :
    invExpMap3 Z ∈ D_init α R_box :=
  Or.inr ⟨Z, ⟨h_re, h_im, h_sum⟩, rfl⟩

lemma rotShift3_maps_D_init {α R_box : ℝ} (hα0 : 0 < α)
    {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain pppStripBase3)
    (hD : invExpMap3 Z ∈ D_init α R_box) {s : ℝ} (hs0 : 0 ≤ s)
    (hs_lt : ∀ k : Fin 3, α / 2 < (Z k).im - s) :
    invExpMap3 (fun k => Z k - ((s : ℂ) * Complex.I)) ∈ D_init α R_box := by
  have hstrip : Z ∈ TubeDomain logStripBase3 := pppStripBase3_subset_logStripBase3 hZ
  rcases hD with h_ext | ⟨Z₀, hZ₀, heq⟩
  · exact Or.inl (rotShift3_maps_m5DomExtSet (by linarith only [hα0]) hZ h_ext hs0
      fun k => by linarith only [hs_lt k, hα0])
  · have hZ_eq : Z₀ = Z := by
      have h_eq := congr_arg invLogMap3 heq
      rwa [invLogMap3_invExpMap3 (crossW_subset_logStripBase3 hα0 hZ₀),
        invLogMap3_invExpMap3 hstrip] at h_eq
    subst Z₀
    refine Or.inr ⟨fun k => Z k - ((s : ℂ) * Complex.I), ⟨fun k => ?_, fun k => ?_, ?_⟩, rfl⟩
    · simpa using hZ₀.1 k
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
      exact ⟨hs_lt k, by linarith only [(hZ₀.2.1 k).2, hs0]⟩
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
      linarith only [hZ₀.2.2, hs0]

private abbrev DomSweepIdx : Type :=
  Σ α : {α : ℝ // α ∈ Ioc (0 : ℝ) (1 / 4)},
    Fin 3 × {θc : ℝ // θc ∈ Ioo (α.1 / 2) (Real.pi - α.1)}

private noncomputable def domPatchC' (idx : DomSweepIdx) :
    HartogsPatchDataC 3 m5D1Domain3 :=
  domPatchC idx.1.2.1 (by linarith only [idx.1.2.2]) idx.2

def D_dom : Set (Fin 3 → ℂ) :=
  m5D1Domain3 ∪ ⋃ idx : DomSweepIdx, (domPatchC' idx).W'

lemma isOpen_D_dom : IsOpen D_dom :=
  isOpen_m5D1Domain3.union (isOpen_iUnion fun idx => (domPatchC' idx).hW'_open)

lemma m5D1Domain3_subset_D_dom : m5D1Domain3 ⊆ D_dom :=
  fun _ h => Or.inl h

lemma mem_D_dom_of_domW' {α θc : ℝ} (hα : α ∈ Ioc (0 : ℝ) (1 / 4))
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) (j : Fin 3) {Z : Fin 3 → ℂ} (hZ : Z ∈ domW' α θc) :
    permInv3 (domQ j) (invExpMap3 Z) ∈ D_dom := by
  refine Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨α, hα⟩, j, ⟨θc, hθ⟩⟩, ?_⟩)
  exact ⟨invExpMap3 Z, ⟨Z, hZ, rfl⟩, rfl⟩

lemma isConnected_D_dom : IsConnected D_dom := by
  have : Nonempty DomSweepIdx :=
    ⟨⟨⟨1 / 4, by norm_num, le_rfl⟩, 0,
      ⟨Real.pi / 2, by linarith only [Real.pi_gt_three], by linarith only [Real.pi_gt_three]⟩⟩⟩
  refine isConnected_union_iUnion_of_base isConnected_m5D1Domain3 (fun idx => ?_) fun idx => ?_
  · obtain ⟨⟨α, hα0, hα4⟩, j, θc, hθ0, hθpi⟩ := idx
    have hZ_conn : IsConnected (domW' α θc) :=
      ⟨⟨domCenter α θc, domCenter_mem_domW' hα0 (by linarith only [hα4]) ⟨hθ0, hθpi⟩⟩,
        (convex_domW' α θc).isPreconnected⟩
    exact (hZ_conn.image invExpMap3 continuous_invExpMap3.continuousOn).image
      (permInv3 (domQ j)) (continuous_permInv3 (domQ j)).continuousOn
  · obtain ⟨⟨α, hα0, hα4⟩, j, θc, hθ0, hθpi⟩ := idx
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    let Z : Fin 3 → ℂ := fun k => match k with
      | 0 => ((α / 4 : ℝ) : ℂ) * Complex.I
      | 1 => ((α / 4 : ℝ) : ℂ) * Complex.I
      | 2 => ((domM α + 2 : ℝ) : ℂ) + (θc : ℂ) * Complex.I
    have him0 : (Z 0).im = α / 4 := by simp [Z]
    have him1 : (Z 1).im = α / 4 := by simp [Z]
    have him2 : (Z 2).im = θc := by simp [Z]
    have hZ_dom : Z ∈ domW' α θc := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [him0]; exact ⟨by linarith only [hα0], by linarith only [hα4, hpi3]⟩
      · rw [him1]; exact ⟨by linarith only [hα0], by linarith only [hα4, hpi3]⟩
      · rw [him2]; exact ⟨hθ0, hθpi⟩
      · rw [him2]; simp only [sub_self, abs_zero]; linarith only [hα0]
      · simp [Z]
    have hZ_ball : Z ∈ TubeDomain ballXBase3 := by
      refine ⟨fun k => ?_, ?_⟩
      · change |(Z k).im| < Real.pi
        fin_cases k
        · rw [him0, abs_of_pos (by linarith only [hα0])]; linarith only [hα4, hpi3]
        · rw [him1, abs_of_pos (by linarith only [hα0])]; linarith only [hα4, hpi3]
        · rw [him2, abs_of_pos (by linarith only [hα0, hθ0])]; linarith only [hα0, hθpi]
      · change |(Z 0).im| + |(Z 1).im| + |(Z 2).im| < 2 * Real.pi
        rw [him0, him2, abs_of_pos (by linarith only [hα0]),
          abs_of_pos (by linarith only [hα0, hθ0])]
        linarith only [hα0, hθpi, hpi3]
    refine ⟨permInv3 (domQ j) (invExpMap3 Z), ?_, ?_⟩
    · exact m5D1Domain3_perm_invariant (domQ j) (mem_m5D1Domain3_of_ballX hZ_ball)
    · exact ⟨invExpMap3 Z, ⟨Z, hZ_dom, rfl⟩, rfl⟩

private lemma sin_ge_quarter_of_mem_Ioo {θ α : ℝ} (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hθ : θ ∈ Ioo (α / 2) (Real.pi - α)) : α / 4 ≤ Real.sin θ := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h_half_pos : -(Real.pi / 2) ≤ α / 2 := by linarith only [hα0, hpi3]
  have h_half_pi : α / 2 ≤ Real.pi / 2 := by linarith only [hα4, hpi3]
  have h_sin_half : α / 4 ≤ Real.sin (α / 2) := by
    have hgt : α / 2 - (α / 2) ^ 3 / 6 < Real.sin (α / 2) :=
      Real.sin_gt_sub_cube (by linarith only [hα0] : 0 < α / 2)
    have hcube : (α / 2) ^ 3 / 6 ≤ α / 4 := by
      have ha1 : α / 2 ≤ 1 / 8 := by linarith only [hα4]
      nlinarith [sq_nonneg (α / 2)]
    linarith only [hgt, hcube]
  rcases le_total θ (Real.pi / 2) with hle | hge
  · have hmono := Real.strictMonoOn_sin.monotoneOn
      ⟨h_half_pos, h_half_pi⟩ ⟨by linarith only [hα0, hθ.1, hpi3], hle⟩ hθ.1.le
    exact h_sin_half.trans hmono
  · have hpi_eq : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
    have hmono : Real.sin (α / 2) ≤ Real.sin (Real.pi - θ) :=
      Real.strictMonoOn_sin.monotoneOn ⟨h_half_pos, h_half_pi⟩
        ⟨by linarith only [hθ.2, hα0, hpi3], by linarith only [hge]⟩
        (by linarith only [hθ.2, hα0])
    rw [hpi_eq]
    exact h_sin_half.trans hmono

private lemma exp_neg_domM_lt {α : ℝ} (hα0 : 0 < α) (hα4 : α ≤ 1 / 4) :
    Real.exp (-domM α) < α ^ 3 / 1000000 := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h_arg_lt : α / (16 * Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]; linarith only [hα4, Real.pi_gt_three]
  have h_abs1 : |Real.log (α / (16 * Real.pi))| = Real.log (16 * Real.pi / α) := by
    rw [abs_of_neg (Real.log_neg (div_pos hα0 (by positivity)) h_arg_lt),
      ← Real.log_inv (α / (16 * Real.pi)), inv_div]
  have h_le : domDelta α + 32 + 2 * Real.log (16 * Real.pi / α) ≤ domM α := by
    dsimp [domM]
    rw [h_abs1]
    linarith only [abs_nonneg (Real.log (α / (32 * Real.pi)))]
  have hexp1 : Real.exp (-domM α) ≤
      Real.exp (-domDelta α) * Real.exp (-32) * (α / (16 * Real.pi)) ^ 2 := by
    have h_neg : -domM α ≤ -domDelta α + (-32) + (-2 * Real.log (16 * Real.pi / α)) := by
      linarith only [h_le]
    have h_log_eq : Real.log (16 * Real.pi / α) = -Real.log (α / (16 * Real.pi)) := by
      rw [← Real.log_inv (α / (16 * Real.pi)), inv_div]
    have h_mul : Real.exp (-2 * Real.log (16 * Real.pi / α)) = (α / (16 * Real.pi)) ^ 2 := by
      rw [h_log_eq, show -2 * -Real.log (α / (16 * Real.pi)) =
          ((2 : ℕ) : ℝ) * Real.log (α / (16 * Real.pi)) by norm_num,
        Real.exp_nat_mul, Real.exp_log (div_pos hα0 (by positivity))]
    calc Real.exp (-domM α)
        ≤ Real.exp (-domDelta α + (-32) + (-2 * Real.log (16 * Real.pi / α))) :=
          Real.exp_le_exp.mpr h_neg
      _ = Real.exp (-domDelta α) * Real.exp (-32) *
            Real.exp (-2 * Real.log (16 * Real.pi / α)) := by
          rw [Real.exp_add, Real.exp_add]
      _ = Real.exp (-domDelta α) * Real.exp (-32) * (α / (16 * Real.pi)) ^ 2 := by rw [h_mul]
  have hexp_d := exp_neg_domDelta_le hα0
  have he4 : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he32 : Real.exp (-32) < 1 / 100 := by
    have h2 : (100 : ℝ) < Real.exp 5 := by
      have h_pow : Real.exp 5 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he1 : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith only [this]
      rw [h_pow]
      have h_p5 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      linarith only [h_p5, show (100 : ℝ) < (2.7 : ℝ) ^ 5 by norm_num]
    calc Real.exp (-32)
        ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by norm_num)
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ < (100 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h2
      _ = 1 / 100 := by norm_num
  have hpi_gt : (48 : ℝ) < 16 * Real.pi := by linarith only [Real.pi_gt_three]
  have hsq : (α / (16 * Real.pi)) ^ 2 < α ^ 2 / 2000 := by
    have h1 : α / (16 * Real.pi) < α / 48 :=
      div_lt_div_of_pos_left hα0 (by norm_num) hpi_gt
    have h2 : (α / (16 * Real.pi)) ^ 2 < (α / 48) ^ 2 :=
      pow_lt_pow_left₀ h1 (div_nonneg hα0.le (by positivity)) (by norm_num)
    have h3 : (α / 48) ^ 2 < α ^ 2 / 2000 := by
      have : (α / 48) ^ 2 = α ^ 2 / 2304 := by ring
      rw [this]
      exact div_lt_div_of_pos_left (pow_pos hα0 2) (by norm_num) (by norm_num)
    exact lt_trans h2 h3
  have hbound : (α / 1024 * Real.exp (-4)) * Real.exp (-32) * (α / (16 * Real.pi)) ^ 2 <
      α ^ 3 / 1000000 := by
    have h1 : α / 1024 * Real.exp (-4) ≤ α / 1024 :=
      mul_le_of_le_one_right (div_nonneg hα0.le (by norm_num)) he4.le
    have h2 : (α / 1024 * Real.exp (-4)) * Real.exp (-32) ≤ α / 1024 * (1 / 100) :=
      mul_le_mul h1 he32.le (Real.exp_pos _).le (div_nonneg hα0.le (by norm_num))
    have h3 : (α / 1024 * Real.exp (-4)) * Real.exp (-32) * (α / (16 * Real.pi)) ^ 2 <
        (α / 1024 * (1 / 100)) * (α ^ 2 / 2000) := by
      have hsq_nn : 0 ≤ (α / (16 * Real.pi)) ^ 2 := by positivity
      have h_le1 := mul_le_mul_of_nonneg_right h2 hsq_nn
      have h_pos1 : 0 < α / 1024 * ((1 : ℝ) / 100) := by positivity
      have h_lt2 := mul_lt_mul_of_pos_left hsq h_pos1
      exact lt_of_le_of_lt h_le1 h_lt2
    have h4 : (α / 1024 * (1 / 100)) * (α ^ 2 / 2000) = α ^ 3 / 204800000 := by ring
    have h5 : α ^ 3 / 204800000 < α ^ 3 / 1000000 :=
      div_lt_div_of_pos_left (pow_pos hα0 3) (by norm_num) (by norm_num)
    exact lt_trans h3 (by rw [h4]; exact h5)
  calc Real.exp (-domM α)
      ≤ Real.exp (-domDelta α) * Real.exp (-32) * (α / (16 * Real.pi)) ^ 2 := hexp1
    _ ≤ (α / 1024 * Real.exp (-4)) * Real.exp (-32) * (α / (16 * Real.pi)) ^ 2 := by
        gcongr
    _ < α ^ 3 / 1000000 := hbound

private lemma invExpMap3_domW'_subset_O_ppp_KW58 {α θc : ℝ} (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    {Z : Fin 3 → ℂ} (hZ : Z ∈ domW' α θc) : invExpMap3 Z ∈ O_ppp_KW58 := by
  have hZ_w := domW'_subset_domW hα0 hZ
  have hZ_ppp := domW_subset_pppStripBase3 hα0 Z hZ_w
  rw [← invExpMap3_U_ppp_log_eq_O_ppp_KW58]
  refine ⟨Z, ?_, rfl⟩
  rw [invExpMap3_mem_U_ppp_log_iff hZ_ppp]
  rcases le_or_gt (∑ k : Fin 3, (Z k).im) (2 * Real.pi) with hle | hgt
  · exact Or.inl hle
  · right
    let W := invExpMap3 Z
    have hstrip := pppStripBase3_subset_logStripBase3 hZ_ppp
    have hW_neg : ∀ k : Fin 3, (W k).im < 0 := fun k =>
      (invExpMap3_im_neg_iff hstrip k).mpr (hZ_ppp k).1
    have hW_arg : ∀ k : Fin 3, (-W k).arg = (Z k).im := fun k => neg_invExpMap3_arg hstrip k
    have hgtW : 2 * Real.pi < ∑ k : Fin 3, (-W k).arg := by
      simpa [hW_arg] using hgt
    obtain ⟨hR_pos, hR_im⟩ := R_star_W_spec hW_neg hgtW
    set R := R_star_W W
    refine ⟨R, hR_pos, hR_im, ?_⟩
    have h_im_R : ∀ k : Fin 3, 0 < ((R : ℂ) - W k).im := fun k => by
      simp [hW_neg k]
    have h_arg_R : ∀ k : Fin 3, ((R : ℂ) - W k).arg ∈ Ioo 0 Real.pi := fun k =>
      arg_mem_Ioo_zero_pi_of_im_pos (h_im_R k)
    have h2_diff : 2 * α < (-W 2).arg - ((R : ℂ) - W 2).arg := by
      have him_sum := hR_im
      rw [kw58SumLog_im, Fin.sum_univ_three] at him_sum
      have h0_lt : (-W 0).arg - ((R : ℂ) - W 0).arg < Real.pi - α := by
        rw [hW_arg 0]
        linarith only [hZ.1.2, (h_arg_R 0).1]
      have h1_lt : (-W 1).arg - ((R : ℂ) - W 1).arg < Real.pi - α := by
        rw [hW_arg 1]
        linarith only [hZ.2.1.2, (h_arg_R 1).1]
      linarith only [him_sum, h0_lt, h1_lt]
    have hW2_ne : -W 2 ≠ 0 := fun h => by
      have := hW_neg 2; rw [neg_eq_zero] at h; rw [h, Complex.zero_im] at this; linarith
    have h_R_gt : α / 4 * ‖W 2‖ < R := by
      by_contra hle
      push Not at hle
      let z : ℂ := 1 + (R : ℂ) / (-W 2)
      have hz_norm : ‖z - 1‖ ≤ α / 4 := by
        rw [show z - 1 = (R : ℂ) / (-W 2) by ring, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hR_pos.le, norm_neg]
        exact (div_le_iff₀ (norm_pos_iff.mpr (by simpa using hW2_ne))).mpr hle
      have hz_arg : |z.arg| ≤ 3 * (α / 4) :=
        arg_abs_le_of_norm_sub_one_le (by linarith only [hα0]) (by linarith only [hα4]) hz_norm
      have hz_im : z.im < 0 := by
        have hdiv : ((R : ℂ) / (-W 2)).im =
            -R * (-W 2).im / Complex.normSq (-W 2) := by
          rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc]
          simp [Complex.mul_im, Complex.conj_im]; ring
        simp only [z, Complex.add_im, Complex.one_im, zero_add, hdiv]
        exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hR_pos)
          (by simpa using hW_neg 2)) (Complex.normSq_pos.mpr hW2_ne)
      have hz_neg_arg : z.arg < 0 := Complex.arg_neg_iff.mpr hz_im
      have hz_prod : (R : ℂ) - W 2 = (-W 2) * z := by
        dsimp [z]
        rw [mul_add, mul_one, mul_div_cancel₀ _ hW2_ne]
        ring
      have hz_ne : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz_im; linarith
      have h_polar : (R : ℂ) - W 2 = ((‖-W 2‖ * ‖z‖ : ℝ) : ℂ) *
          Complex.exp ((((-W 2).arg + z.arg : ℝ) : ℂ) * Complex.I) := by
        rw [hz_prod]
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (-W 2),
          ← Complex.norm_mul_exp_arg_mul_I z]
        have hmul : ((‖-W 2‖ : ℂ) * Complex.exp (((-W 2).arg : ℂ) * Complex.I)) *
              ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) =
            ((‖-W 2‖ * ‖z‖ : ℝ) : ℂ) * (Complex.exp (((-W 2).arg : ℂ) * Complex.I) *
              Complex.exp ((z.arg : ℂ) * Complex.I)) := by push_cast; ring
        rw [hmul, ← Complex.exp_add]; congr 2; push_cast; ring
      have h_sum_pos : 0 < (-W 2).arg + z.arg := by
        have him_eq : ((R : ℂ) - W 2).im =
            ‖-W 2‖ * ‖z‖ * Real.sin ((-W 2).arg + z.arg) := by
          rw [h_polar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        have him_pos := h_im_R 2
        rw [him_eq] at him_pos
        have hsin_pos : 0 < Real.sin ((-W 2).arg + z.arg) :=
          (mul_pos_iff_of_pos_left (mul_pos (norm_pos_iff.mpr hW2_ne)
            (norm_pos_iff.mpr hz_ne))).mp him_pos
        by_contra hle_sum
        push Not at hle_sum
        have hge_neg : -Real.pi ≤ (-W 2).arg + z.arg := by
          have := (abs_le.mp hz_arg).1
          rw [hW_arg 2]
          linarith only [hZ.2.2.1.1, hα0, hα4, this, Real.pi_gt_three]
        linarith only [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle_sum hge_neg, hsin_pos]
      have h_sum_lt : (-W 2).arg + z.arg < Real.pi := by
        rw [hW_arg 2]
        linarith only [hZ.2.2.1.2, hα0, hz_neg_arg]
      have h_arg_eq : ((R : ℂ) - W 2).arg = (-W 2).arg + z.arg := by
        rw [h_polar, Complex.arg_real_mul _ (mul_pos (norm_pos_iff.mpr hW2_ne)
          (norm_pos_iff.mpr hz_ne)), Complex.arg_exp_mul_I,
          (toIocMod_eq_self Real.two_pi_pos).mpr
            ⟨by linarith only [h_sum_pos, Real.pi_pos], by linarith only [h_sum_lt]⟩]
      have h_abs_eq : (-W 2).arg - ((R : ℂ) - W 2).arg = -z.arg := by linarith only [h_arg_eq]
      have h_le_34 : (-W 2).arg - ((R : ℂ) - W 2).arg ≤ 3 * (α / 4) := by
        rw [h_abs_eq, ← abs_of_neg hz_neg_arg]
        exact hz_arg
      linarith only [h2_diff, h_le_34, hα0]
    have heM := exp_neg_domM_lt hα0 hα4
    have hW_norm_eq : ∀ k : Fin 3, ‖W k‖ = Real.exp (Z k).re := fun k => by
      dsimp [W, invExpMap3]; rw [norm_neg, Complex.norm_exp]
    have hW_ratio_01 : ∀ k : Fin 3, (k = 0 ∨ k = 1) →
        ‖W k‖ / ‖(R : ℂ) - W k‖ < (8 / α) * (α ^ 3 / 1000000) := fun k hk => by
      have hre_k : (Z k).re + domM α + 1 < (Z 2).re := by
        rcases hk with rfl | rfl
        · exact lt_of_le_of_lt (add_le_add (add_le_add (le_max_left _ _) le_rfl) le_rfl)
            hZ.2.2.2.2
        · exact lt_of_le_of_lt (add_le_add (add_le_add (le_max_right _ _) le_rfl) le_rfl)
            hZ.2.2.2.2
      have hWk_le : ‖W k‖ ≤ Real.exp (-domM α) * ‖W 2‖ := by
        rw [hW_norm_eq k, hW_norm_eq 2, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hre_k])
      have hWk_lt : ‖W k‖ < (α ^ 3 / 1000000) * ‖W 2‖ :=
        lt_of_le_of_lt hWk_le (mul_lt_mul_of_pos_right heM (by rw [hW_norm_eq 2]; positivity))
      have hWk_lt_8 : ‖W k‖ < (α / 8) * ‖W 2‖ := by
        refine lt_of_lt_of_le hWk_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have h1 : α ^ 3 / 1000000 = α * (α ^ 2 / 1000000) := by ring
        have h_eq8 : α / 8 = α * (1 / 8) := by ring
        rw [h1, h_eq8]
        have h2 : α ^ 2 / 1000000 ≤ 1 / 8 := by nlinarith only [hα0, hα4]
        exact mul_le_mul_of_nonneg_left h2 hα0.le
      have hden_gt : (α / 8) * ‖W 2‖ < ‖(R : ℂ) - W k‖ := by
        have htri : R - ‖W k‖ ≤ ‖(R : ℂ) - W k‖ := by
          have := norm_sub_norm_le (R : ℂ) (W k)
          simpa [Complex.norm_real, Real.norm_of_nonneg hR_pos.le] using this
        linarith only [htri, h_R_gt, hWk_lt_8]
      have hden_pos : 0 < (α / 8) * ‖W 2‖ :=
        mul_pos (by positivity) (by rw [hW_norm_eq 2]; positivity)
      calc ‖W k‖ / ‖(R : ℂ) - W k‖
          ≤ ‖W k‖ / ((α / 8) * ‖W 2‖) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_gt.le
        _ < ((α ^ 3 / 1000000) * ‖W 2‖) / ((α / 8) * ‖W 2‖) :=
            div_lt_div_of_pos_right hWk_lt hden_pos
        _ = (8 / α) * (α ^ 3 / 1000000) := by
            have hW2_pos : 0 < ‖W 2‖ := by rw [hW_norm_eq 2]; positivity
            field_simp [hα0.ne', hW2_pos.ne']
    have hW_ratio_2 : ‖W 2‖ / ‖(R : ℂ) - W 2‖ ≤ 4 / α := by
      have him_eq : ((R : ℂ) - W 2).im = (-W 2).im := by simp
      have him_val : (-W 2).im = ‖W 2‖ * Real.sin (Z 2).im := by
        rw [← norm_neg (W 2), complex_im_eq_norm_mul_sin_arg (-W 2) hW2_ne, hW_arg 2]
      have hsin := sin_ge_quarter_of_mem_Ioo hα0 hα4 hZ.2.2.1
      have hden_ge : (α / 4) * ‖W 2‖ ≤ ‖(R : ℂ) - W 2‖ := by
        have h1 : ((R : ℂ) - W 2).im ≤ ‖(R : ℂ) - W 2‖ := Complex.im_le_norm _
        rw [him_eq, him_val] at h1
        have h2 : (α / 4) * ‖W 2‖ ≤ ‖W 2‖ * Real.sin (Z 2).im := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hsin (norm_nonneg _)
        exact h2.trans h1
      have hW2_pos : 0 < ‖W 2‖ := by rw [hW_norm_eq 2]; positivity
      have hden_pos : 0 < (α / 4) * ‖W 2‖ := mul_pos (by positivity) hW2_pos
      calc ‖W 2‖ / ‖(R : ℂ) - W 2‖
          ≤ ‖W 2‖ / ((α / 4) * ‖W 2‖) := div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_ge
        _ = 4 / α := by field_simp [hα0.ne', hW2_pos.ne']
    have hr0 : 0 < ‖W 0‖ / ‖(R : ℂ) - W 0‖ :=
      div_pos (by rw [hW_norm_eq 0]; positivity) (norm_pos_iff.mpr fun h => by
        have := h_im_R 0; rw [h, Complex.zero_im] at this; linarith)
    have hr1 : 0 < ‖W 1‖ / ‖(R : ℂ) - W 1‖ :=
      div_pos (by rw [hW_norm_eq 1]; positivity) (norm_pos_iff.mpr fun h => by
        have := h_im_R 1; rw [h, Complex.zero_im] at this; linarith)
    have hr2 : 0 < ‖W 2‖ / ‖(R : ℂ) - W 2‖ :=
      div_pos (by rw [hW_norm_eq 2]; positivity) (norm_pos_iff.mpr fun h => by
        have := h_im_R 2; rw [h, Complex.zero_im] at this; linarith)
    have hprod_lt1 :
        (‖W 0‖ / ‖(R : ℂ) - W 0‖) * (‖W 1‖ / ‖(R : ℂ) - W 1‖) *
          (‖W 2‖ / ‖(R : ℂ) - W 2‖) < 1 := by
      have hb0 := hW_ratio_01 0 (Or.inl rfl)
      have hb1 := hW_ratio_01 1 (Or.inr rfl)
      have hmul12 :
          (‖W 0‖ / ‖(R : ℂ) - W 0‖) * (‖W 1‖ / ‖(R : ℂ) - W 1‖) <
            ((8 / α) * (α ^ 3 / 1000000)) * ((8 / α) * (α ^ 3 / 1000000)) :=
        mul_lt_mul'' hb0 hb1 hr0.le hr1.le
      have hmul123 :
          (‖W 0‖ / ‖(R : ℂ) - W 0‖) * (‖W 1‖ / ‖(R : ℂ) - W 1‖) *
            (‖W 2‖ / ‖(R : ℂ) - W 2‖) <
            (((8 / α) * (α ^ 3 / 1000000)) * ((8 / α) * (α ^ 3 / 1000000))) * (4 / α) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hmul12 hr2)
          (mul_le_mul_of_nonneg_left hW_ratio_2 (by positivity))
      have hsimp : (((8 / α) * (α ^ 3 / 1000000)) * ((8 / α) * (α ^ 3 / 1000000))) * (4 / α) =
          256 * α ^ 3 / 1000000000000 := by
        field_simp [hα0.ne']; ring
      rw [hsimp] at hmul123
      have h_one : 256 * α ^ 3 / 1000000000000 < 1 := by
        have hα3 : α ^ 3 ≤ 1 := by nlinarith only [hα0, hα4, sq_nonneg α]
        linarith only [hα3]
      exact lt_trans hmul123 h_one
    rw [kw58SumLog_re, Fin.sum_univ_three]
    have hlog_eq : ∀ k : Fin 3, Real.log ‖W k‖ - Real.log ‖(R : ℂ) - W k‖ =
        Real.log (‖W k‖ / ‖(R : ℂ) - W k‖) := fun k =>
      (Real.log_div (by rw [hW_norm_eq k]; positivity) (norm_ne_zero_iff.mpr fun h => by
        have := h_im_R k; rw [h, Complex.zero_im] at this; linarith)).symm
    rw [hlog_eq 0, hlog_eq 1, hlog_eq 2, ← Real.log_mul hr0.ne' hr1.ne',
      ← Real.log_mul (mul_pos hr0 hr1).ne' hr2.ne']
    exact Real.log_neg (mul_pos (mul_pos hr0 hr1) hr2) hprod_lt1

lemma D_dom_subset_m5D1_O_ppp : D_dom ⊆ m5D1Domain3 ∪ O_ppp_KW58 := by
  rintro W (hD | hU)
  · exact Or.inl hD
  · rcases Set.mem_iUnion.mp hU with ⟨⟨⟨α, hα0, hα4⟩, j, ⟨θc, hθ⟩⟩, V, ⟨Z, hZ, rfl⟩, rfl⟩
    exact Or.inr
      (O_ppp_KW58_perm_invariant (domQ j) (invExpMap3_domW'_subset_O_ppp_KW58 hα0 hα4 hZ))

private lemma permInv3_mem_domW'_image (σ : Equiv.Perm (Fin 3)) {α θc : ℝ}
    (j : Fin 3) {Z : Fin 3 → ℂ} (hZ : Z ∈ domW' α θc) :
    ∃ j' : Fin 3, ∃ Z' ∈ domW' α θc,
      permInv3 σ (permInv3 (domQ j) (invExpMap3 Z)) = permInv3 (domQ j') (invExpMap3 Z') := by
  let p : Equiv.Perm (Fin 3) := domQ j * σ
  let q := permInv3Equiv p
  let j' : Fin 3 := q.symm 2
  let r : Equiv.Perm (Fin 3) := q * Equiv.swap j' 2
  have hr2 : r 2 = 2 := by
    dsimp [r, j']
    simp only [Equiv.swap_apply_right, Equiv.apply_symm_apply]
  let Z' : Fin 3 → ℂ := fun k => Z (r k)
  have hZ'_dom : Z' ∈ domW' α θc := by
    have hr01 : (r 0 = 0 ∧ r 1 = 1) ∨ (r 0 = 1 ∧ r 1 = 0) := by
      have h0_ne : r 0 ≠ 2 := fun h => by
        have := r.injective (h.trans hr2.symm)
        exact absurd this (Fin.ne_of_val_ne (by norm_num))
      have h1_ne : r 1 ≠ 2 := fun h => by
        have := r.injective (h.trans hr2.symm)
        exact absurd this (Fin.ne_of_val_ne (by norm_num))
      have h01_ne : r 0 ≠ r 1 := fun h => by
        have := r.injective h
        exact absurd this (Fin.ne_of_val_ne (by norm_num))
      rcases fin3_ne_two_eq h0_ne with h0 | h0 <;>
        rcases fin3_ne_two_eq h1_ne with h1 | h1 <;>
        simp_all
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases hr01 with ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp only [Z', h0]
      · exact hZ.1
      · exact hZ.2.1
    · rcases hr01 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> simp only [Z', h1]
      · exact hZ.2.1
      · exact hZ.1
    · simp only [Z', hr2]; exact hZ.2.2.1
    · simp only [Z', hr2]; exact hZ.2.2.2.1
    · simp only [Z', hr2]
      rcases hr01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
      · exact hZ.2.2.2.2
      · rw [max_comm]; exact hZ.2.2.2.2
  refine ⟨j', Z', hZ'_dom, ?_⟩
  rw [← permInv3_mul_self]
  ext k
  rw [permInv3_eq_comp, permInv3_eq_comp, domQ_spec j']
  change invExpMap3 Z (q k) = invExpMap3 Z' (Equiv.swap j' 2 k)
  simp only [invExpMap3, Z', r, Equiv.Perm.mul_apply, Equiv.swap_apply_self]

lemma D_dom_perm_invariant (σ : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ} (hW : W ∈ D_dom) :
    permInv3 σ W ∈ D_dom := by
  rcases hW with hD | hU
  · exact Or.inl (m5D1Domain3_perm_invariant σ hD)
  · rcases Set.mem_iUnion.mp hU with ⟨⟨⟨α, hα0, hα4⟩, j, ⟨θc, hθ⟩⟩, V, ⟨Z, hZ, rfl⟩, rfl⟩
    obtain ⟨j', Z', hZ', heq⟩ := permInv3_mem_domW'_image σ j hZ
    rw [heq]
    exact mem_D_dom_of_domW' ⟨hα0, hα4⟩ hθ j' hZ'

lemma D_dom_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ} (hW : W ∈ D_dom) :
    (fun k => (c : ℂ) * W k) ∈ D_dom := by
  rcases hW with hD | hU
  · exact Or.inl (m5D1Domain3_scale_invariant hc hD)
  · rcases Set.mem_iUnion.mp hU with ⟨⟨⟨α, hα0, hα4⟩, j, ⟨θc, hθ⟩⟩, V, ⟨Z, hZ, rfl⟩, rfl⟩
    let Z' : Fin 3 → ℂ := fun k => (Real.log c : ℂ) + Z k
    have hZ'_dom : Z' ∈ domW' α θc := by
      have him : ∀ k : Fin 3, (Z' k).im = (Z k).im := fun k => by simp [Z']
      have hre : ∀ k : Fin 3, (Z' k).re = Real.log c + (Z k).re := fun k => by simp [Z']
      refine ⟨by simpa [him 0] using hZ.1, by simpa [him 1] using hZ.2.1,
        by simpa [him 2] using hZ.2.2.1, by simpa [him 2] using hZ.2.2.2.1, ?_⟩
      rw [hre 0, hre 1, hre 2]
      have hmax : max (Real.log c + (Z 0).re) (Real.log c + (Z 1).re) =
          Real.log c + max (Z 0).re (Z 1).re := by
        rcases le_total (Z 0).re (Z 1).re with h | h <;>
          [simp [max_eq_right h, max_eq_right (add_le_add_right h _)];
           simp [max_eq_left h, max_eq_left (add_le_add_right h _)]]
      rw [hmax]
      linarith only [hZ.2.2.2.2]
    have heq : (fun k => (c : ℂ) * permInv3 (domQ j) (invExpMap3 Z) k) =
        permInv3 (domQ j) (invExpMap3 Z') := by
      ext k
      rw [permInv3_eq_comp, permInv3_eq_comp]
      simp only [invExpMap3, Z', Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc]
      ring
    rw [heq]
    exact mem_D_dom_of_domW' ⟨hα0, hα4⟩ hθ j hZ'_dom

theorem isHolomorphicExtensionDomainC_m5D1Domain3_D_dom :
    IsHolomorphicExtensionDomainC m5D1Domain3 D_dom := by
  refine isHolomorphicExtensionDomainC_simultaneous_patches isOpen_m5D1Domain3 domPatchC'
    isConnected_D_dom fun idx₁ idx₂ W ⟨hW₁_W', hW₂_W'⟩ => ?_
  obtain ⟨⟨α₁, hα10, hα14⟩, j₁, θ₁, hθ₁⟩ := idx₁
  obtain ⟨⟨α₂, hα20, hα24⟩, j₂, θ₂, hθ₂⟩ := idx₂
  have hα1h : α₁ ≤ 1 / 2 := by linarith only [hα14]
  have hα2h : α₂ ≤ 1 / 2 := by linarith only [hα24]
  rcases eq_or_ne j₁ j₂ with rfl | hj
  · rcases hW₁_W' with ⟨_, ⟨Z₁, hZ₁, rfl⟩, hV₁⟩
    rcases hW₂_W' with ⟨_, ⟨Z₂, hZ₂, rfl⟩, hV₂⟩
    have hZ₁_ppp := domW_subset_pppStripBase3 hα10 Z₁ (domW'_subset_domW hα10 hZ₁)
    have hZ₂_ppp := domW_subset_pppStripBase3 hα20 Z₂ (domW'_subset_domW hα20 hZ₂)
    have hZ₁_log := pppStripBase3_subset_logStripBase3 hZ₁_ppp
    have hZ₂_log := pppStripBase3_subset_logStripBase3 hZ₂_ppp
    have hZ_eq : Z₁ = Z₂ := by
      have h_inv_eq : invExpMap3 Z₁ = invExpMap3 Z₂ := by
        have h1 : permInv3 (domQ j₁)⁻¹ W = invExpMap3 Z₁ := by
          rw [← hV₁, permInv3_inv_left']
        have h2 : permInv3 (domQ j₁)⁻¹ W = invExpMap3 Z₂ := by
          rw [← hV₂, permInv3_inv_left']
        exact h1.symm.trans h2
      have h_eq := congr_arg invLogMap3 h_inv_eq
      rwa [invLogMap3_invExpMap3 hZ₁_log, invLogMap3_invExpMap3 hZ₂_log] at h_eq
    subst Z₂
    let β : ℝ := min α₁ α₂
    have hβ0 : 0 < β := lt_min hα10 hα20
    have hβ1 : β ≤ α₁ := min_le_left _ _
    have hβ2 : β ≤ α₂ := min_le_right _ _
    let Zt : ℝ → Fin 3 → ℂ := fun t k =>
      if k = 0 then ((Z₁ 0).re : ℂ) +
        (((1 - t) * (Z₁ 0).im + t * (3 * β / 16) : ℝ) : ℂ) * Complex.I
      else if k = 1 then ((Z₁ 1).re : ℂ) +
        (((1 - t) * (Z₁ 1).im + t * (3 * β / 16) : ℝ) : ℂ) * Complex.I
      else Z₁ 2
    have hZt_cont : Continuous Zt := by
      refine continuous_pi fun k => ?_
      fin_cases k
      · simp only [Zt]
        exact continuous_const.add
          ((Complex.continuous_ofReal.comp
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const))).mul continuous_const)
      · simp only [Zt]
        exact continuous_const.add
          ((Complex.continuous_ofReal.comp
            (((continuous_const.sub continuous_id).mul continuous_const).add
              (continuous_id.mul continuous_const))).mul continuous_const)
      · simp only [Zt]; exact continuous_const
    let σfun : ℝ → Fin 3 → ℂ := fun t => permInv3 (domQ j₁) (invExpMap3 (Zt t))
    have hσ_cont : Continuous σfun :=
      (continuous_permInv3 (domQ j₁)).comp (continuous_invExpMap3.comp hZt_cont)
    have hZt_in : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Zt t ∈ domW α₁ θ₁ ∩ domW α₂ θ₂ := fun t ht => by
      have hpi3 : Real.pi > 3 := Real.pi_gt_three
      have h316_1 : 3 * β / 16 ∈ Ioo 0 (Real.pi - 3 * α₁ / 4) :=
        ⟨by linarith only [hβ0], by linarith only [hβ1, hα1h, hpi3]⟩
      have h316_2 : 3 * β / 16 ∈ Ioo 0 (Real.pi - 3 * α₂ / 4) :=
        ⟨by linarith only [hβ0], by linarith only [hβ2, hα2h, hpi3]⟩
      have h0_im1 : (Zt t 0).im ∈ Ioo 0 (Real.pi - 3 * α₁ / 4) := by
        simp only [Zt, ↓reduceIte, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        exact mem_Ioo_convex (by linarith only [ht.2]) ht.1 (by ring)
          ⟨hZ₁.1.1, by linarith only [hZ₁.1.2, hα10]⟩ h316_1
      have h0_im2 : (Zt t 0).im ∈ Ioo 0 (Real.pi - 3 * α₂ / 4) := by
        simp only [Zt, ↓reduceIte, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        exact mem_Ioo_convex (by linarith only [ht.2]) ht.1 (by ring)
          ⟨hZ₂.1.1, by linarith only [hZ₂.1.2, hα20]⟩ h316_2
      have h1_im1 : (Zt t 1).im ∈ Ioo 0 (Real.pi - 3 * α₁ / 4) := by
        simp only [Zt, one_ne_zero, ↓reduceIte, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
          add_zero, zero_add]
        exact mem_Ioo_convex (by linarith only [ht.2]) ht.1 (by ring)
          ⟨hZ₁.2.1.1, by linarith only [hZ₁.2.1.2, hα10]⟩ h316_1
      have h1_im2 : (Zt t 1).im ∈ Ioo 0 (Real.pi - 3 * α₂ / 4) := by
        simp only [Zt, one_ne_zero, ↓reduceIte, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
          add_zero, zero_add]
        exact mem_Ioo_convex (by linarith only [ht.2]) ht.1 (by ring)
          ⟨hZ₂.2.1.1, by linarith only [hZ₂.2.1.2, hα20]⟩ h316_2
      have h0_re : (Zt t 0).re = (Z₁ 0).re := by simp [Zt]
      have h1_re : (Zt t 1).re = (Z₁ 1).re := by simp [Zt]
      have h2_eq : Zt t 2 = Z₁ 2 := by simp [Zt]
      have hw1 := domW'_subset_domW hα10 hZ₁
      have hw2 := domW'_subset_domW hα20 hZ₂
      exact ⟨⟨h0_im1, h1_im1, by rw [h2_eq]; exact hw1.2.2.1, by rw [h2_eq]; exact hw1.2.2.2.1,
          by rw [h0_re, h1_re, h2_eq]; exact hw1.2.2.2.2⟩,
        ⟨h0_im2, h1_im2, by rw [h2_eq]; exact hw2.2.2.1, by rw [h2_eq]; exact hw2.2.2.2.1,
          by rw [h0_re, h1_re, h2_eq]; exact hw2.2.2.2.2⟩⟩
    refine ⟨⟨fun t => σfun t.1, hσ_cont.comp continuous_subtype_val⟩, fun t => ?_, ?_, ?_⟩
    · exact ⟨⟨invExpMap3 (Zt t.1), ⟨Zt t.1, (hZt_in t.1 t.2).1, rfl⟩, rfl⟩,
        ⟨invExpMap3 (Zt t.1), ⟨Zt t.1, (hZt_in t.1 t.2).2, rfl⟩, rfl⟩⟩
    · have h0 : Zt 0 = Z₁ := by
        ext k; fin_cases k
        · simp [Zt, Complex.re_add_im]
        · simp [Zt, Complex.re_add_im]
        · simp [Zt]
      change σfun 0 = W
      dsimp [σfun]
      rw [h0]
      exact hV₁
    · have h_ball1 : Zt 1 ∈ TubeDomain ballXBase3 := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        refine ⟨fun k => ?_, ?_⟩
        · fin_cases k
          · have h0m : (Zt 1 0).im = 3 * β / 16 := by simp [Zt]
            change |(Zt 1 0).im| < Real.pi
            rw [h0m, abs_of_pos (by linarith only [hβ0])]; linarith only [hβ1, hα1h, hpi3]
          · have h1m : (Zt 1 1).im = 3 * β / 16 := by simp [Zt]
            change |(Zt 1 1).im| < Real.pi
            rw [h1m, abs_of_pos (by linarith only [hβ0])]; linarith only [hβ1, hα1h, hpi3]
          · have h2m : (Zt 1 2).im = (Z₁ 2).im := by simp [Zt]
            change |(Zt 1 2).im| < Real.pi
            rw [h2m, abs_of_pos (by linarith only [hα10, hZ₁.2.2.1.1])]
            linarith only [hα10, hZ₁.2.2.1.2]
        · have h2_im : (Zt 1 2).im = (Z₁ 2).im := by simp [Zt]
          change |(Zt 1 0).im| + |(Zt 1 1).im| + |(Zt 1 2).im| < 2 * Real.pi
          simp only [Zt, ↓reduceIte, one_ne_zero, Complex.add_im, Complex.ofReal_im,
            Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
            add_zero, zero_add]
          rw [abs_of_pos (by linarith only [hβ0]), abs_of_pos (by linarith only [hβ0]),
            h2_im, abs_of_pos (by linarith only [hα10, hZ₁.2.2.1.1])]
          linarith only [hβ1, hα1h, hZ₁.2.2.1.2, hα10, hpi3]
      exact m5D1Domain3_perm_invariant (domQ j₁) (mem_m5D1Domain3_of_ballX h_ball1)
  · exfalso
    rcases hW₁_W' with ⟨_, ⟨Z₁, hZ₁, rfl⟩, hW₁_eq⟩
    rcases hW₂_W' with ⟨_, ⟨Z₂, hZ₂, rfl⟩, hW₂_eq⟩
    have h_ne1 : Equiv.swap j₁ (2 : Fin 3) j₂ ≠ 2 := by
      intro heq
      have := (Equiv.swap j₁ (2 : Fin 3)).injective
        (heq.trans (Equiv.swap_apply_left j₁ (2 : Fin 3)).symm)
      exact hj this.symm
    have h_ne2 : Equiv.swap j₂ (2 : Fin 3) j₁ ≠ 2 := by
      intro heq
      have := (Equiv.swap j₂ (2 : Fin 3)).injective
        (heq.trans (Equiv.swap_apply_left j₂ (2 : Fin 3)).symm)
      exact hj this
    have hV1 : permInv3 (domQ j₁)⁻¹ W = invExpMap3 Z₁ := by
      rw [← hW₁_eq, permInv3_inv_left']
    have hV2 : permInv3 (domQ j₂)⁻¹ W = invExpMap3 Z₂ := by
      rw [← hW₂_eq, permInv3_inv_left']
    have h_norm1 : ∀ k : Fin 3, ‖W k‖ = Real.exp (Z₁ (Equiv.swap j₁ 2 k)).re := fun k => by
      have heq := congr_fun hV1 (Equiv.swap j₁ 2 k)
      rw [domQ_inv_apply, Equiv.swap_apply_self] at heq
      rw [heq, invExpMap3, norm_neg, Complex.norm_exp]
    have h_norm2 : ∀ k : Fin 3, ‖W k‖ = Real.exp (Z₂ (Equiv.swap j₂ 2 k)).re := fun k => by
      have heq := congr_fun hV2 (Equiv.swap j₂ 2 k)
      rw [domQ_inv_apply, Equiv.swap_apply_self] at heq
      rw [heq, invExpMap3, norm_neg, Complex.norm_exp]
    have hlog_eq1 : ∀ k : Fin 3, (Z₁ (Equiv.swap j₁ 2 k)).re = Real.log ‖W k‖ := fun k => by
      rw [h_norm1 k, Real.log_exp]
    have hlog_eq2 : ∀ k : Fin 3, (Z₂ (Equiv.swap j₂ 2 k)).re = Real.log ‖W k‖ := fun k => by
      rw [h_norm2 k, Real.log_exp]
    have hlt1 : Real.log ‖W j₂‖ + domM α₁ < Real.log ‖W j₁‖ := by
      rw [← hlog_eq1 j₂, ← hlog_eq1 j₁, Equiv.swap_apply_left]
      rcases fin3_ne_two_eq h_ne1 with h0 | h0 <;> rw [h0]
      · linarith only [le_max_left (Z₁ 0).re (Z₁ 1).re, hZ₁.2.2.2.2]
      · linarith only [le_max_right (Z₁ 0).re (Z₁ 1).re, hZ₁.2.2.2.2]
    have hlt2 : Real.log ‖W j₁‖ + domM α₂ < Real.log ‖W j₂‖ := by
      rw [← hlog_eq2 j₁, ← hlog_eq2 j₂, Equiv.swap_apply_left]
      rcases fin3_ne_two_eq h_ne2 with h0 | h0 <;> rw [h0]
      · linarith only [le_max_left (Z₂ 0).re (Z₂ 1).re, hZ₂.2.2.2.2]
      · linarith only [le_max_right (Z₂ 0).re (Z₂ 1).re, hZ₂.2.2.2.2]
    have hM1_pos : 0 < domM α₁ := by
      linarith only [domDelta_ge_four hα10 hα1h, domM_gt_domDelta α₁]
    have hM2_pos : 0 < domM α₂ := by
      linarith only [domDelta_ge_four hα20 hα2h, domM_gt_domDelta α₂]
    linarith only [hlt1, hlt2, hM1_pos, hM2_pos]

lemma rotShift3_mem_ballX_of_O_ppp_of_le {W : Fin 3 → ℂ} (hW : W ∈ O_ppp_KW58)
    {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi / 2)
    (hk : ∃ k : Fin 3, cutArg (W k) ≤ s) :
    rotShift3 s W ∈ invExpMap3 '' TubeDomain ballXBase3 := by
  have hneg : ∀ k : Fin 3, (W k).im < 0 := hW.2
  have hcut : W ∈ invariantCutDomain3 := hW.1.1
  let Z := invLogMap3 W
  have hZ_log : Z ∈ TubeDomain logStripBase3 := fun k => by
    have him : 0 < (-W k).im := by simpa using hneg k
    have ha := arg_mem_Ioo_zero_pi_of_im_pos him
    have hlog : Z k = Complex.log (-W k) := by simp [Z, invLogMap3]
    dsimp [TubeDomain, logStripBase3]
    rw [hlog, Complex.log_im]
    exact abs_lt.mpr ⟨by linarith only [ha.1, Real.pi_pos], ha.2⟩
  have hZ_ppp : Z ∈ TubeDomain pppStripBase3 := fun k => by
    have him : 0 < (Z k).im :=
      (invExpMap3_im_neg_iff hZ_log k).mp (by rw [invExpMap3_invLogMap3 hcut]; exact hneg k)
    exact ⟨him, (abs_lt.mp (hZ_log k)).2⟩
  have hca_eq : ∀ k : Fin 3, (Z k).im = cutArg (W k) := fun k => by
    rw [← cutArg_invExpMap3 hZ_log k, invExpMap3_invLogMap3 hcut]
  let Z' : Fin 3 → ℂ := fun k => Z k - ((s : ℂ) * Complex.I)
  have hrot : rotShift3 s W = invExpMap3 Z' := by
    rw [← invExpMap3_invLogMap3 hcut]
    exact invExpMap3_rotShift3_comp Z
  rw [hrot]
  refine ⟨Z', ⟨fun k => ?_, ?_⟩, rfl⟩
  · have him : (Z' k).im = (Z k).im - s := by simp [Z']
    change |(Z' k).im| < Real.pi
    rw [him]
    exact abs_lt.mpr ⟨by linarith only [(hZ_ppp k).1, hspi, Real.pi_pos],
      by linarith only [(hZ_ppp k).2, hs0]⟩
  · rcases hk with ⟨k₀, hk₀⟩
    have him : ∀ k : Fin 3, (Z' k).im = cutArg (W k) - s := fun k => by
      simp [Z', hca_eq k]
    have hca_Ioo : ∀ k : Fin 3, cutArg (W k) ∈ Ioo 0 Real.pi := fun k => by
      rw [← hca_eq k]; exact hZ_ppp k
    have h_k0 : |(Z' k₀).im| < s := by
      rw [him k₀, abs_of_nonpos (sub_nonpos.mpr hk₀)]
      linarith only [(hca_Ioo k₀).1]
    have h_other : ∀ k : Fin 3, |(Z' k).im| < Real.pi - s := fun k => by
      rw [him k, abs_lt]
      refine ⟨?_, by linarith only [(hca_Ioo k).2]⟩
      linarith only [(hca_Ioo k).1, hspi]
    change |(Z' 0).im| + |(Z' 1).im| + |(Z' 2).im| < 2 * Real.pi
    have h0 := h_other 0
    have h1 := h_other 1
    have h2 := h_other 2
    fin_cases k₀
    · change |(Z' 0).im| < s at h_k0; linarith only [h_k0, h1, h2, hs0]
    · change |(Z' 1).im| < s at h_k0; linarith only [h0, h_k0, h2, hs0]
    · change |(Z' 2).im| < s at h_k0; linarith only [h0, h1, h_k0, hs0]

lemma rotShift3_maps_D_dom_of_O_ppp {W : Fin 3 → ℂ} (hW : W ∈ D_dom) (hO : W ∈ O_ppp_KW58)
    {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi / 2) : rotShift3 s W ∈ D_dom := by
  have hneg : ∀ k : Fin 3, (W k).im < 0 := hO.2
  have hcut : W ∈ invariantCutDomain3 := hO.1.1
  let Z := invLogMap3 W
  have hZ_log : Z ∈ TubeDomain logStripBase3 := fun k => by
    have him : 0 < (-W k).im := by simpa using hneg k
    have ha := arg_mem_Ioo_zero_pi_of_im_pos him
    have hlog : Z k = Complex.log (-W k) := by simp [Z, invLogMap3]
    dsimp [TubeDomain, logStripBase3]
    rw [hlog, Complex.log_im]
    exact abs_lt.mpr ⟨by linarith only [ha.1, Real.pi_pos], ha.2⟩
  have hZ_ppp : Z ∈ TubeDomain pppStripBase3 := fun k => by
    have him : 0 < (Z k).im :=
      (invExpMap3_im_neg_iff hZ_log k).mp (by rw [invExpMap3_invLogMap3 hcut]; exact hneg k)
    exact ⟨him, (abs_lt.mp (hZ_log k)).2⟩
  have hca_eq : ∀ k : Fin 3, (Z k).im = cutArg (W k) := fun k => by
    rw [← cutArg_invExpMap3 hZ_log k, invExpMap3_invLogMap3 hcut]
  by_cases h_all : ∀ k : Fin 3, s < cutArg (W k)
  · have h_all_pos : ∀ k : Fin 3, 0 < (Z k).im - s := fun k => by
      rw [hca_eq k]; linarith only [h_all k]
    rcases hW with hD | hU
    · have hrot := rotShift3_maps_m5D1Domain3 hZ_ppp (by rw [invExpMap3_invLogMap3 hcut]; exact hD)
        hs0 h_all_pos
      rw [← invExpMap3_rotShift3_comp Z, invExpMap3_invLogMap3 hcut] at hrot
      exact Or.inl hrot
    · rcases Set.mem_iUnion.mp hU with ⟨⟨⟨α, hα0, hα4⟩, j, ⟨θc, hθ⟩⟩, V, ⟨Z₀, hZ₀, rfl⟩, hW_eq⟩
      have hZ₀_ppp := domW_subset_pppStripBase3 hα0 Z₀ (domW'_subset_domW hα0 hZ₀)
      have hZ₀_log := pppStripBase3_subset_logStripBase3 hZ₀_ppp
      have hZ_perm : ∀ k : Fin 3, Z (Equiv.swap j 2 k) = Z₀ k := fun k => by
        have hW_perm : permInv3 (domQ j)⁻¹ W = invExpMap3 Z₀ := by
          rw [← hW_eq, permInv3_inv_left']
        have h_eq : invExpMap3 (fun i => Z (Equiv.swap j 2 i)) = invExpMap3 Z₀ := by
          ext i
          rw [← hW_perm, domQ_inv_apply]
          change invExpMap3 Z (Equiv.swap j 2 i) = W (Equiv.swap j 2 i)
          rw [invExpMap3_invLogMap3 hcut]
        have h_strip' : (fun i => Z (Equiv.swap j 2 i)) ∈ TubeDomain logStripBase3 := fun i =>
          hZ_log _
        have h_eq2 := congr_arg invLogMap3 h_eq
        rw [invLogMap3_invExpMap3 h_strip', invLogMap3_invExpMap3 hZ₀_log] at h_eq2
        exact congr_fun h_eq2 k
      let Z₀' : Fin 3 → ℂ := fun k => Z₀ k - ((s : ℂ) * Complex.I)
      have hZ₀'_im : ∀ k : Fin 3, (Z₀' k).im = (Z₀ k).im - s := fun k => by simp [Z₀']
      have hZ₀'_re : ∀ k : Fin 3, (Z₀' k).re = (Z₀ k).re := fun k => by simp [Z₀']
      have hZ₀'_pos : ∀ k : Fin 3, 0 < (Z₀' k).im := fun k => by
        rw [hZ₀'_im k, ← hZ_perm k]; exact h_all_pos _
      have hrot_eq : rotShift3 s W = permInv3 (domQ j) (invExpMap3 Z₀') := by
        rw [← hW_eq]
        ext k
        dsimp [rotShift3]
        rw [permInv3_eq_comp, permInv3_eq_comp]
        dsimp [invExpMap3, Z₀']
        rw [Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, neg_mul, mul_neg]
        congr 1
        rw [mul_comm]
      rw [hrot_eq]
      by_cases h_gt_half : α / 2 < (Z₀' 2).im
      · have hθ' : (Z₀' 2).im ∈ Ioo (α / 2) (Real.pi - α) := by
          refine ⟨h_gt_half, ?_⟩
          rw [hZ₀'_im 2]; linarith only [hZ₀.2.2.1.2, hs0]
        have hZ₀'_dom : Z₀' ∈ domW' α (Z₀' 2).im := by
          refine ⟨⟨hZ₀'_pos 0, ?_⟩, ⟨hZ₀'_pos 1, ?_⟩, hθ', ?_, ?_⟩
          · rw [hZ₀'_im 0]; linarith only [hZ₀.1.2, hs0]
          · rw [hZ₀'_im 1]; linarith only [hZ₀.2.1.2, hs0]
          · simp [hα0]
          · rw [hZ₀'_re 0, hZ₀'_re 1, hZ₀'_re 2]; exact hZ₀.2.2.2.2
        exact mem_D_dom_of_domW' ⟨hα0, hα4⟩ hθ' j hZ₀'_dom
      · push Not at h_gt_half
        have h_ball : Z₀' ∈ TubeDomain ballXBase3 := by
          have h0_lt : (Z₀' 0).im < Real.pi - α := by
            rw [hZ₀'_im 0]; linarith only [hZ₀.1.2, hs0]
          have h1_lt : (Z₀' 1).im < Real.pi - α := by
            rw [hZ₀'_im 1]; linarith only [hZ₀.2.1.2, hs0]
          have h2_lt : (Z₀' 2).im < Real.pi - α := by
            rw [hZ₀'_im 2]; linarith only [hZ₀.2.2.1.2, hs0]
          refine ⟨fun k => ?_, ?_⟩
          · change |(Z₀' k).im| < Real.pi
            fin_cases k
            · change |(Z₀' 0).im| < Real.pi
              rw [abs_of_pos (hZ₀'_pos 0)]; linarith only [h0_lt, hα0]
            · change |(Z₀' 1).im| < Real.pi
              rw [abs_of_pos (hZ₀'_pos 1)]; linarith only [h1_lt, hα0]
            · change |(Z₀' 2).im| < Real.pi
              rw [abs_of_pos (hZ₀'_pos 2)]; linarith only [h2_lt, hα0]
          · change |(Z₀' 0).im| + |(Z₀' 1).im| + |(Z₀' 2).im| < 2 * Real.pi
            rw [abs_of_pos (hZ₀'_pos 0), abs_of_pos (hZ₀'_pos 1), abs_of_pos (hZ₀'_pos 2)]
            linarith only [h0_lt, h1_lt, h_gt_half, hα0]
        exact Or.inl (m5D1Domain3_perm_invariant (domQ j) (mem_m5D1Domain3_of_ballX h_ball))
  · push Not at h_all
    exact Or.inl (Or.inr (rotShift3_mem_ballX_of_O_ppp_of_le hO hs0 hspi h_all))

lemma rotShift3_cutArg {w : ℂ} (hw : w ∉ nonnegRealRay) {s : ℝ}
    (hs_mem : cutArg w - s ∈ Ioo (-Real.pi) Real.pi) :
    Complex.exp (-(s : ℂ) * Complex.I) * w ∉ nonnegRealRay ∧
      cutArg (Complex.exp (-(s : ℂ) * Complex.I) * w) = cutArg w - s := by
  have hw_ne : w ≠ 0 := ne_zero_of_notMem_nonnegRealRay hw
  have hnw_ne : -w ≠ 0 := neg_ne_zero.mpr hw_ne
  have hnorm_pos : 0 < ‖-w‖ := norm_pos_iff.mpr hnw_ne
  have hpolar : -(Complex.exp (-(s : ℂ) * Complex.I) * w) =
      ((‖-w‖ : ℝ) : ℂ) * Complex.exp (((cutArg w - s : ℝ) : ℂ) * Complex.I) := by
    have hw_eq : -w = (‖-w‖ : ℂ) * Complex.exp ((cutArg w : ℂ) * Complex.I) := by
      simpa [cutArg] using (Complex.norm_mul_exp_arg_mul_I (-w)).symm
    calc -(Complex.exp (-(s : ℂ) * Complex.I) * w)
        = Complex.exp (-(s : ℂ) * Complex.I) * (-w) := by ring
      _ = Complex.exp (-(s : ℂ) * Complex.I) *
            ((‖-w‖ : ℂ) * Complex.exp ((cutArg w : ℂ) * Complex.I)) := by nth_rw 1 [hw_eq]
      _ = ((‖-w‖ : ℝ) : ℂ) * Complex.exp (((cutArg w - s : ℝ) : ℂ) * Complex.I) := by
            rw [← mul_assoc, mul_comm (Complex.exp _) (‖-w‖ : ℂ), mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
  have harg : cutArg (Complex.exp (-(s : ℂ) * Complex.I) * w) = cutArg w - s := by
    change Complex.arg (-(Complex.exp (-(s : ℂ) * Complex.I) * w)) = cutArg w - s
    rw [hpolar, Complex.arg_real_mul _ hnorm_pos, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hs_mem.1, by linarith only [hs_mem.2]⟩]
  have hnot : Complex.exp (-(s : ℂ) * Complex.I) * w ∉ nonnegRealRay := by
    intro hmem
    have h_neg : (-(Complex.exp (-(s : ℂ) * Complex.I) * w)).im = 0 ∧
        (-(Complex.exp (-(s : ℂ) * Complex.I) * w)).re ≤ 0 := by
      dsimp [nonnegRealRay] at hmem
      refine ⟨?_, ?_⟩
      · simp only [Complex.neg_im, hmem.1, neg_zero]
      · simp only [Complex.neg_re]; linarith only [hmem.2]
    have him0 : Real.sin (cutArg w - s) = 0 := by
      have him := h_neg.1
      rw [hpolar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at him
      exact (mul_eq_zero.mp him).resolve_left hnorm_pos.ne'
    have h_zero : cutArg w - s = 0 := by
      rcases Real.sin_eq_zero_iff_cos_eq.mp him0 with hcos | hcos
      · have hre := h_neg.2
        rw [hpolar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hcos, mul_one] at hre
        linarith only [hnorm_pos, hre]
      · have hpi := Real.cos_eq_neg_one_iff.mp hcos
        rcases hpi with ⟨k, hk⟩
        have hlt1 : (-1 : ℝ) < (2 * k + 1 : ℤ) := by
          have h1 : -Real.pi < ((2 * k + 1 : ℤ) : ℝ) * Real.pi := by
            push_cast; linarith only [hs_mem.1, hk]
          nlinarith only [h1, Real.pi_pos]
        have hlt2 : ((2 * k + 1 : ℤ) : ℝ) < 1 := by
          have h2 : ((2 * k + 1 : ℤ) : ℝ) * Real.pi < Real.pi := by
            push_cast; linarith only [hs_mem.2, hk]
          nlinarith only [h2, Real.pi_pos]
        have hk0 : (-1 : ℤ) < 2 * k + 1 := by exact_mod_cast hlt1
        have hk1 : 2 * k + 1 < (1 : ℤ) := by exact_mod_cast hlt2
        omega
    have h_re_pos : 0 < (-(Complex.exp (-(s : ℂ) * Complex.I) * w)).re := by
      rw [hpolar, h_zero, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Real.cos_zero, mul_one]
      exact hnorm_pos
    linarith only [h_neg.2, h_re_pos]
  exact ⟨hnot, harg⟩

lemma invExpMap3_ballX_eq_cutArg :
    invExpMap3 '' TubeDomain ballXBase3 =
      { W ∈ invariantCutDomain3 | (fun k => cutArg (W k)) ∈ ballXBase3 } := by
  ext W
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    have hZ_strip : Z ∈ TubeDomain logStripBase3 := fun k => ballXBase3_subset_logStripBase3 hZ k
    refine ⟨invExpMap3_mem_invariantCutDomain3 hZ_strip, ?_⟩
    have hca : (fun k => cutArg (invExpMap3 Z k)) = fun k => (Z k).im := by
      ext k; exact cutArg_invExpMap3 hZ_strip k
    rw [hca]
    exact hZ
  · rintro ⟨hW_cut, hW_B⟩
    refine ⟨invLogMap3 W, ?_, invExpMap3_invLogMap3 hW_cut⟩
    change (fun k => (Complex.log (-W k)).im) ∈ ballXBase3
    have h_im : (fun k => (Complex.log (-W k)).im) = fun k => cutArg (W k) := by
      ext k; exact Complex.log_im (-W k)
    rw [h_im]
    exact hW_B

private lemma isOpen_ballXInv : IsOpen (invExpMap3 '' TubeDomain ballXBase3) := by
  rw [invExpMap3_ballX_eq_cutArg, Metric.isOpen_iff]
  rintro W ⟨hW_cut, hW_B⟩
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.isOpen_iff.mp isOpen_invariantCutDomain3 W hW_cut
  obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp isOpen_ballXBase3 (fun k => cutArg (W k)) hW_B
  have h_ca : ∀ k : Fin 3,
      ∃ δk > 0, ∀ w ∈ Metric.ball (W k) δk, |cutArg w - cutArg (W k)| < η :=
    fun k => Metric.continuousAt_iff.mp (continuousAt_cutArg (hW_cut k)) η hη
  let δ0 := Classical.choose (h_ca 0)
  let δ1 := Classical.choose (h_ca 1)
  let δ2 := Classical.choose (h_ca 2)
  have hδ0 : 0 < δ0 := (Classical.choose_spec (h_ca 0)).1
  have hδ1 : 0 < δ1 := (Classical.choose_spec (h_ca 1)).1
  have hδ2 : 0 < δ2 := (Classical.choose_spec (h_ca 2)).1
  let δ := min δ₀ (min δ0 (min δ1 δ2))
  refine ⟨δ, lt_min hδ₀ (lt_min hδ0 (lt_min hδ1 hδ2)), fun W' hW' => ?_⟩
  have hW'_lt : ‖W' - W‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hW'
  have hW'_cut : W' ∈ invariantCutDomain3 :=
    hδ₀_sub (Metric.ball_subset_ball (min_le_left _ _) hW')
  refine ⟨hW'_cut, hη_sub ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hη]
  intro k
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases k
  · exact (Classical.choose_spec (h_ca 0)).2 (W' 0)
      (by rw [Metric.mem_ball, Complex.dist_eq]
          exact (norm_le_pi_norm (W' - W) 0).trans_lt
            (hW'_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  · exact (Classical.choose_spec (h_ca 1)).2 (W' 1)
      (by rw [Metric.mem_ball, Complex.dist_eq]
          exact (norm_le_pi_norm (W' - W) 1).trans_lt
            (hW'_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_left _ _)))))
  · exact (Classical.choose_spec (h_ca 2)).2 (W' 2)
      (by rw [Metric.mem_ball, Complex.dist_eq]
          exact (norm_le_pi_norm (W' - W) 2).trans_lt
            (hW'_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
              (min_le_right _ _)))))

lemma rotShift3_maps_ballX_of_two_gt {W : Fin 3 → ℂ}
    (hW : W ∈ invExpMap3 '' TubeDomain ballXBase3)
    {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi / 2)
    (hca : ∀ k : Fin 3, cutArg (W k) ∈ Ioo (-Real.pi / 2) Real.pi)
    (htwo : ∃ i j : Fin 3, i ≠ j ∧ t < cutArg (W i) ∧ t < cutArg (W j)) :
    rotShift3 t W ∈ invExpMap3 '' TubeDomain ballXBase3 := by
  rw [invExpMap3_ballX_eq_cutArg] at hW ⊢
  rcases hW with ⟨hW_cut, hW_ball⟩
  have hrot_k : ∀ k : Fin 3,
      rotShift3 t W k ∉ nonnegRealRay ∧ cutArg (rotShift3 t W k) = cutArg (W k) - t := fun k =>
    rotShift3_cutArg (hW_cut k) ⟨by linarith only [(hca k).1, htpi],
      by linarith only [(hca k).2, ht0]⟩
  refine ⟨fun k => (hrot_k k).1, ⟨fun k => ?_, ?_⟩⟩
  · dsimp only
    rw [(hrot_k k).2, abs_lt]
    exact ⟨by linarith only [(hca k).1, htpi], by linarith only [(hca k).2, ht0]⟩
  · change |cutArg (rotShift3 t W 0)| + |cutArg (rotShift3 t W 1)| +
        |cutArg (rotShift3 t W 2)| < 2 * Real.pi
    rw [(hrot_k 0).2, (hrot_k 1).2, (hrot_k 2).2]
    rcases htwo with ⟨i, j, hij, hi, hj⟩
    have h_lt_k : ∀ k : Fin 3, t < cutArg (W k) →
        |cutArg (W k) - t| ≤ |cutArg (W k)| - t := fun k hk => by
      rw [abs_of_pos (sub_pos.mpr hk), abs_of_pos (lt_of_le_of_lt ht0 hk)]
    have h_tri_k : ∀ k : Fin 3, |cutArg (W k) - t| ≤ |cutArg (W k)| + t := fun k => by
      have := abs_sub (cutArg (W k)) t
      rwa [abs_of_nonneg ht0] at this
    have hsum_ball := hW_ball.2
    change |cutArg (W 0)| + |cutArg (W 1)| + |cutArg (W 2)| < 2 * Real.pi at hsum_ball
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · linarith only [h_lt_k 0 hi, h_lt_k 1 hj, h_tri_k 2, hsum_ball, ht0]
    · linarith only [h_lt_k 0 hi, h_tri_k 1, h_lt_k 2 hj, hsum_ball, ht0]
    · linarith only [h_lt_k 1 hi, h_lt_k 0 hj, h_tri_k 2, hsum_ball, ht0]
    · linarith only [h_tri_k 0, h_lt_k 1 hi, h_lt_k 2 hj, hsum_ball, ht0]
    · linarith only [h_lt_k 2 hi, h_lt_k 0 hj, h_tri_k 1, hsum_ball, ht0]
    · linarith only [h_tri_k 0, h_lt_k 2 hi, h_lt_k 1 hj, hsum_ball, ht0]

private lemma exists_radius_of_compact_open {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) {U : Set Y} (hU : IsOpen U) (hKU : ∀ x ∈ K, f x ∈ U) :
    ∃ r > 0, ∀ x ∈ K, Metric.ball (f x) r ⊆ U := by
  by_cases hKne : K.Nonempty
  · choose rx hrx_pos hrx_sub using fun x : K =>
      Metric.isOpen_iff.mp hU (f x.1) (hKU x.1 x.2)
    have hδ : ∀ x : K, ∃ δ > 0, ∀ y ∈ K, dist y x.1 < δ → dist (f y) (f x.1) < rx x / 2 :=
      fun x => Metric.continuousOn_iff.mp hf x.1 x.2 (rx x / 2) (half_pos (hrx_pos x))
    choose δx hδx_pos hδx_sub using hδ
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (δx x))
      (fun _ => Metric.isOpen_ball) fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδx_pos ⟨x, hx⟩)⟩
    have ht_ne : t.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩
      have hcov := ht hx₀
      rcases Set.mem_iUnion₂.mp hcov with ⟨x, hx_t, _⟩
      exact ⟨x, hx_t⟩
    let r := t.inf' ht_ne (fun x => rx x / 2)
    refine ⟨r, (Finset.lt_inf'_iff ht_ne).mpr fun x _ => half_pos (hrx_pos x), fun y hy z hz => ?_⟩
    rcases Set.mem_iUnion₂.mp (ht hy) with ⟨x, hx_t, hyx⟩
    have hr_le : r ≤ rx x / 2 := Finset.inf'_le (fun x => rx x / 2) hx_t
    have hzx : dist z (f x.1) < rx x := by
      rw [Metric.mem_ball] at hz hyx
      have h_xy := hδx_sub x y hy hyx
      linarith only [dist_triangle z (f y) (f x.1), hz, h_xy, hr_le]
    exact hrx_sub x hzx
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, zero_lt_one, fun _ hx => False.elim hx⟩

private lemma rotShift3_norm_sub_le (s₁ s₂ : ℝ) (W : Fin 3 → ℂ) :
    dist (rotShift3 s₁ W) (rotShift3 s₂ W) ≤ |s₁ - s₂| * ‖W‖ := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
  intro k
  dsimp [rotShift3]
  have heq : Complex.exp (-(s₁ : ℂ) * Complex.I) * W k -
      Complex.exp (-(s₂ : ℂ) * Complex.I) * W k =
      Complex.exp (-(s₂ : ℂ) * Complex.I) *
        (Complex.exp (((s₂ - s₁ : ℝ) : ℂ) * Complex.I) - 1) * W k := by
    have hmul_e : Complex.exp (-(s₂ : ℂ) * Complex.I) *
        Complex.exp (((s₂ - s₁ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(s₁ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_sub, mul_one, sub_mul, mul_assoc (Complex.exp _) (Complex.exp _) _,
      ← mul_assoc (Complex.exp _) (Complex.exp _) _, hmul_e]
  rw [heq, norm_mul, norm_mul,
    show -(s₂ : ℂ) * Complex.I = ((-s₂ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  have h_diff : ‖Complex.exp (((s₂ - s₁ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |s₁ - s₂| := by
    let x : ℝ := s₂ - s₁
    have hx2 : 2 * (x / 2) = x := by ring
    have hdiff_eq : Complex.exp ((x : ℂ) * Complex.I) - 1 =
        Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) *
          (((2 : ℝ) : ℂ) * Complex.I * (Real.sin (x / 2) : ℂ)) := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          mul_zero, sub_zero, add_zero]
        have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
          have hc := Real.cos_two_mul (x / 2)
          have hsc := Real.sin_sq_add_cos_sq (x / 2)
          rw [hx2] at hc
          linarith only [hc, hsc]
        rw [hcos]; ring
      · simp only [Complex.sub_im, Complex.one_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          mul_zero, sub_zero, add_zero, mul_one]
        have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
          have hs := Real.sin_two_mul (x / 2)
          rwa [hx2] at hs
        rw [hsin]; ring
    have hnorm_diff : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (x / 2)| := by
      rw [hdiff_eq, norm_mul, show Complex.exp (((x / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((x / 2 : ℝ) * Complex.I) from rfl, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
    have hsin_le : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    rw [hnorm_diff, abs_sub_comm]
    change 2 * |Real.sin (x / 2)| ≤ |x|
    calc 2 * |Real.sin (x / 2)| ≤ 2 * |x / 2| := by linarith only [hsin_le]
      _ = |x| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  exact mul_le_mul h_diff (norm_le_pi_norm W k) (norm_nonneg _) (abs_nonneg _)

lemma rotShift3_isometry (t : ℝ) (W₁ W₂ : Fin 3 → ℂ) :
    dist (rotShift3 t W₁) (rotShift3 t W₂) = dist W₁ W₂ := by
  have hnorm_k : ∀ k : Fin 3, ‖(rotShift3 t W₁ - rotShift3 t W₂) k‖ = ‖(W₁ - W₂) k‖ := fun k => by
    simp only [Pi.sub_apply, rotShift3, ← mul_sub, norm_mul]
    have hexp : ‖Complex.exp (-(t : ℂ) * Complex.I)‖ = 1 := by
      rw [show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
  simp only [dist_eq_norm]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    rw [hnorm_k k]
    exact norm_le_pi_norm (W₁ - W₂) k
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    rw [← hnorm_k k]
    exact norm_le_pi_norm (rotShift3 t W₁ - rotShift3 t W₂) k

private lemma exists_two_gt_half_pi_of_sum_ge {W : Fin 3 → ℂ}
    (hca : ∀ k : Fin 3, cutArg (W k) ∈ Ioo 0 Real.pi)
    (hsum : 2 * Real.pi ≤ ∑ k : Fin 3, cutArg (W k)) :
    ∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧ Real.pi / 2 < cutArg (W k₁) ∧ Real.pi / 2 < cutArg (W k₂) := by
  rw [Fin.sum_univ_three] at hsum
  by_cases h0 : Real.pi / 2 < cutArg (W 0) <;>
    by_cases h1 : Real.pi / 2 < cutArg (W 1) <;>
    by_cases h2 : Real.pi / 2 < cutArg (W 2)
  · exact ⟨0, 1, Fin.ne_of_val_ne (by norm_num), h0, h1⟩
  · exact ⟨0, 1, Fin.ne_of_val_ne (by norm_num), h0, h1⟩
  · exact ⟨0, 2, Fin.ne_of_val_ne (by norm_num), h0, h2⟩
  · exfalso; linarith only [hsum, (hca 0).2, h1, h2]
  · exact ⟨1, 2, Fin.ne_of_val_ne (by norm_num), h1, h2⟩
  · exfalso; linarith only [hsum, h0, (hca 1).2, h2]
  · exfalso; linarith only [hsum, h0, h1, (hca 2).2]
  · exfalso; linarith only [hsum, h0, h1, h2, Real.pi_pos]

structure RotShiftDiscSpec (D : Set (Fin 3 → ℂ)) where
  W_star : Fin 3 → ℂ
  hW_star_O : W_star ∈ O_ppp_KW58
  hW_star_sum : 2 * Real.pi ≤ ∑ k : Fin 3, cutArg (W_star k)
  U_u : Set ℂ
  hUu_open : IsOpen U_u
  hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U_u
  W_disc : ℂ → Fin 3 → ℂ
  hW_disc_cd : ContDiffOn ℂ 1 W_disc U_u
  hW_disc0 : W_disc 0 = W_star
  h_sphere : ∀ s ∈ Icc (0 : ℝ) (Real.pi / 3),
    ∀ u ∈ Metric.sphere (0 : ℂ) 1, rotShift3 s (W_disc u) ∈ D
  h_closed : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
    rotShift3 (Real.pi / 3) (W_disc u) ∈ invExpMap3 '' TubeDomain ballXBase3

structure RotShiftBuiltPatch (D : Set (Fin 3 → ℂ)) (spec : RotShiftDiscSpec D) where
  δ_s : ℝ
  ρ_W : ℝ
  hδ0 : 0 < δ_s
  hδ_lt : δ_s < Real.pi / 24
  hρ0 : 0 < ρ_W
  patch : HartogsPatchDataC 3 D
  hW_eq : patch.W =
    ⋃ s ∈ Ioo (-δ_s) (Real.pi / 3 + δ_s), Metric.ball (rotShift3 s spec.W_star) ρ_W
  hW'_eq : patch.W' =
    ⋃ s ∈ Ioo (-δ_s) (Real.pi / 3), Metric.ball (rotShift3 s spec.W_star) ρ_W
  hB₀_eq : patch.B₀ =
    ⋃ s ∈ Ioo (Real.pi / 3 - δ_s) (Real.pi / 3 + δ_s), Metric.ball (rotShift3 s spec.W_star) ρ_W
  hB₀_ballX : patch.B₀ ⊆ invExpMap3 '' TubeDomain ballXBase3
  hW'_sub_MO : patch.W' ⊆ m5D1Domain3 ∪ O_ppp_KW58
  hW_star_mem : spec.W_star ∈ patch.W'

lemma cutArg_O_ppp_KW58_mem_Ioo {W : Fin 3 → ℂ} (hW : W ∈ O_ppp_KW58) (k : Fin 3) :
    cutArg (W k) ∈ Ioo 0 Real.pi := by
  dsimp [cutArg]
  exact arg_mem_Ioo_zero_pi_of_im_pos (by simpa using hW.2 k)

private lemma rotShift3_O_ppp_mem_MO_or_ballX {W : Fin 3 → ℂ} (hW : W ∈ O_ppp_KW58)
    {s : ℝ} (hs0 : 0 ≤ s) (hspi : s ≤ Real.pi / 2) :
    rotShift3 s W ∈ O_ppp_KW58 ∪ invExpMap3 '' TubeDomain ballXBase3 := by
  by_cases h_all : ∀ k : Fin 3, s < cutArg (W k)
  · rcases rotShift3_maps_O_ppp_KW58_strong hs0 hspi hW with ⟨k, hk, _⟩ | ⟨_, hO⟩
    · exfalso
      have hcut : W ∈ invariantCutDomain3 := hW.1.1
      have hstrip : invLogMap3 W ∈ TubeDomain logStripBase3 := fun i => by
        have hca := cutArg_O_ppp_KW58_mem_Ioo hW i
        dsimp [cutArg] at hca
        dsimp [invLogMap3, TubeDomain, logStripBase3]
        rw [Complex.log_im]
        exact abs_lt.mpr ⟨by linarith only [hca.1, Real.pi_pos], hca.2⟩
      have heq : (invLogMap3 W k).im = cutArg (W k) := by
        rw [← cutArg_invExpMap3 hstrip k, invExpMap3_invLogMap3 hcut]
      linarith only [hk, heq, h_all k]
    · exact Or.inl hO
  · push Not at h_all
    exact Or.inr (rotShift3_mem_ballX_of_O_ppp_of_le hW hs0 hspi h_all)

lemma continuous_rotShift3 :
    Continuous (fun p : ℝ × (Fin 3 → ℂ) => rotShift3 p.1 p.2) :=
  continuous_pi fun k =>
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)).mul
      ((continuous_apply k).comp continuous_snd)

lemma isConnected_rotShiftStrip (W_star : Fin 3 → ℂ) {a b ρ : ℝ}
    (hab : a < b) (hρ : 0 < ρ) :
    IsConnected (⋃ s ∈ Ioo a b, Metric.ball (rotShift3 s W_star) ρ) := by
  let c : ℝ := (a + b) / 2
  have hc : c ∈ Ioo a b := by dsimp [c]; constructor <;> linarith only [hab]
  have hbase : IsConnected ((fun s : ℝ => rotShift3 s W_star) '' Ioo a b) :=
    (isConnected_Ioo hab).image _
      (continuous_rotShift3.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hsub : (fun s : ℝ => rotShift3 s W_star) '' Ioo a b ⊆
      ⋃ s ∈ Ioo a b, Metric.ball (rotShift3 s W_star) ρ := by
    rintro _ ⟨s, hs, rfl⟩
    exact Set.mem_biUnion hs (Metric.mem_ball_self hρ)
  have heq : (⋃ s ∈ Ioo a b, Metric.ball (rotShift3 s W_star) ρ) =
      ((fun s : ℝ => rotShift3 s W_star) '' Ioo a b) ∪
        ⋃ s : Ioo a b, Metric.ball (rotShift3 s.1 W_star) ρ := by
    ext W
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · rintro ⟨s, hs, hW⟩
      exact Or.inr ⟨⟨s, hs⟩, hW⟩
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hW⟩)
      · exact ⟨s, hs, Metric.mem_ball_self hρ⟩
      · exact ⟨s.1, s.2, hW⟩
  have : Nonempty (Ioo a b) := ⟨⟨c, hc⟩⟩
  rw [heq]
  refine isConnected_union_iUnion_of_base hbase (fun s => ?_) (fun s => ?_)
  · exact ⟨⟨rotShift3 s.1 W_star, Metric.mem_ball_self hρ⟩,
      (convex_ball (rotShift3 s.1 W_star) ρ).isPreconnected⟩
  · exact ⟨rotShift3 s.1 W_star, ⟨s.1, s.2, rfl⟩, Metric.mem_ball_self hρ⟩

structure RotShiftParams (D : Set (Fin 3 → ℂ)) (spec : RotShiftDiscSpec D)
    (k₁ k₂ : Fin 3) where
  δ_s : ℝ
  ρ_W : ℝ
  M_rat : ℝ
  r_sph : ℝ
  r_cb : ℝ
  hδ0 : 0 < δ_s
  hδ_lt : δ_s < Real.pi / 24
  hρ0 : 0 < ρ_W
  hM_rat1 : 1 ≤ M_rat
  hrsph0 : 0 < r_sph
  hrcb0 : 0 < r_cb
  hM_rat_bd : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ k : Fin 3,
    ‖spec.W_disc u k‖ / ‖spec.W_star k‖ ≤ M_rat
  hrsph_sub : ∀ s ∈ Icc (0 : ℝ) (Real.pi / 3), ∀ u ∈ Metric.sphere (0 : ℂ) 1,
    Metric.ball (rotShift3 s (spec.W_disc u)) r_sph ⊆ D
  hrcb_sub : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
    Metric.ball (rotShift3 (Real.pi / 3) (spec.W_disc u)) r_cb ⊆
      invExpMap3 '' TubeDomain ballXBase3
  hB0_sub_p : ∀ s ∈ Ioo (Real.pi / 3 - δ_s) (Real.pi / 3 + δ_s),
    Metric.ball (rotShift3 s spec.W_star) ρ_W ⊆ invExpMap3 '' TubeDomain ballXBase3
  hMO_sub_p : ∀ s ∈ Ioo (-δ_s) (Real.pi / 3),
    Metric.ball (rotShift3 s spec.W_star) ρ_W ⊆ m5D1Domain3 ∪ O_ppp_KW58
  hsp_sub_p : ∀ s ∈ Ioo (-δ_s) (Real.pi / 3 + δ_s),
    Metric.ball (rotShift3 s spec.W_star) ρ_W ⊆ O_ppp_KW58 ∪ invExpMap3 '' TubeDomain ballXBase3
  hcut_sub_p : ∀ s ∈ Ioo (-δ_s) (Real.pi / 3 + δ_s),
    ∀ W ∈ Metric.ball (rotShift3 s spec.W_star) ρ_W,
      W ∈ invariantCutDomain3 ∧
        (∀ k : Fin 3, cutArg (W k) ∈ Ioo (-Real.pi / 2) Real.pi) ∧
        Real.pi / 3 - s < cutArg (W k₁) ∧ Real.pi / 3 - s < cutArg (W k₂)
  hρ_sph : ρ_W ≤ r_sph / (4 * M_rat)
  hδ_sph : δ_s * ‖spec.W_star‖ ≤ r_sph / (4 * M_rat)
  hρ_cb : ρ_W ≤ r_cb / (4 * M_rat)
  hδ_cb : δ_s * ‖spec.W_star‖ ≤ r_cb / (4 * M_rat)

private lemma rotShift_exists_params {D : Set (Fin 3 → ℂ)} (hD_open : IsOpen D)
    (spec : RotShiftDiscSpec D) (k₁ k₂ : Fin 3)
    (hk1 : Real.pi / 2 < cutArg (spec.W_star k₁))
    (hk2 : Real.pi / 2 < cutArg (spec.W_star k₂)) :
    Nonempty (RotShiftParams D spec k₁ k₂) := by
  let W_star := spec.W_star
  let hW_star_O := spec.hW_star_O
  have hca := cutArg_O_ppp_KW58_mem_Ioo hW_star_O
  have hW_disc_cont : ContinuousOn spec.W_disc (Metric.closedBall 0 1) :=
    spec.hW_disc_cd.continuousOn.mono spec.hcb_sub
  have h_rat_bdd : ∃ M_rat : ℝ, 1 ≤ M_rat ∧
      ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ k : Fin 3, ‖spec.W_disc u k‖ / ‖W_star k‖ ≤ M_rat := by
    let f : ℂ → ℝ := fun u => ∑ k : Fin 3, ‖spec.W_disc u k‖ / ‖W_star k‖
    have hf_cont : ContinuousOn f (Metric.closedBall 0 1) :=
      continuousOn_finsetSum _ fun k _ =>
        ((continuous_norm.comp_continuousOn
          ((continuous_apply k).comp_continuousOn hW_disc_cont)).div_const _)
    have h_bdd := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hf_cont
    refine ⟨max 1 (sSup (f '' Metric.closedBall 0 1) + 1), le_max_left _ _, fun u hu k => ?_⟩
    have hk_le : ‖spec.W_disc u k‖ / ‖W_star k‖ ≤ f u := by
      dsimp [f]
      exact Finset.single_le_sum (fun i _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ k)
    have hfu_le : f u ≤ sSup (f '' Metric.closedBall 0 1) :=
      le_csSup h_bdd ⟨u, hu, rfl⟩
    linarith only [hk_le, hfu_le, le_max_right 1 (sSup (f '' Metric.closedBall 0 1) + 1)]
  obtain ⟨M_rat, hM_rat1, hM_rat_bd⟩ := h_rat_bdd
  have hM_rat_pos : 0 < M_rat := by linarith only [hM_rat1]
  obtain ⟨r_O, hrO0, hrO_sub⟩ := Metric.isOpen_iff.mp isOpen_O_ppp_KW58 W_star hW_star_O
  have hrB0_mem : rotShift3 (Real.pi / 3) W_star ∈ invExpMap3 '' TubeDomain ballXBase3 := by
    have h0 := spec.h_closed 0 (Metric.mem_closedBall_self zero_le_one)
    rwa [spec.hW_disc0] at h0
  obtain ⟨r_B0, hrB00, hrB0_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_ballXInv (rotShift3 (Real.pi / 3) W_star) hrB0_mem
  have hrsph_ex : ∃ r_sph > 0, ∀ s ∈ Icc (0 : ℝ) (Real.pi / 3),
      ∀ u ∈ Metric.sphere (0 : ℂ) 1, Metric.ball (rotShift3 s (spec.W_disc u)) r_sph ⊆ D := by
    have hK : IsCompact (Icc (0 : ℝ) (Real.pi / 3) ×ˢ Metric.sphere (0 : ℂ) 1) :=
      isCompact_Icc.prod (isCompact_sphere 0 1)
    have hw_sph : ContinuousOn (fun p : ℝ × ℂ => spec.W_disc p.2)
        (Icc (0 : ℝ) (Real.pi / 3) ×ˢ Metric.sphere (0 : ℂ) 1) :=
      hW_disc_cont.comp continuous_snd.continuousOn fun _ hp =>
        Metric.sphere_subset_closedBall hp.2
    have hf : ContinuousOn (fun p : ℝ × ℂ => rotShift3 p.1 (spec.W_disc p.2))
        (Icc (0 : ℝ) (Real.pi / 3) ×ˢ Metric.sphere (0 : ℂ) 1) := by
      refine continuousOn_pi.mpr fun k => ?_
      change ContinuousOn (fun p : ℝ × ℂ =>
        Complex.exp (-(p.1 : ℂ) * Complex.I) * spec.W_disc p.2 k) _
      have he : Continuous (fun p : ℝ × ℂ => Complex.exp (-(p.1 : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_fst).neg.mul continuous_const)
      exact he.continuousOn.mul ((continuous_apply k).comp_continuousOn hw_sph)
    obtain ⟨r, hr0, hr_sub⟩ := exists_radius_of_compact_open hK hf hD_open fun p hp =>
      spec.h_sphere p.1 hp.1 p.2 hp.2
    exact ⟨r, hr0, fun s hs u hu => hr_sub (s, u) ⟨hs, hu⟩⟩
  obtain ⟨r_sph, hrsph0, hrsph_sub⟩ := hrsph_ex
  have hrcb_ex : ∃ r_cb > 0, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      Metric.ball (rotShift3 (Real.pi / 3) (spec.W_disc u)) r_cb ⊆
        invExpMap3 '' TubeDomain ballXBase3 := by
    have hf : ContinuousOn (fun u : ℂ => rotShift3 (Real.pi / 3) (spec.W_disc u))
        (Metric.closedBall 0 1) := by
      refine continuousOn_pi.mpr fun k => ?_
      change ContinuousOn (fun u : ℂ =>
        Complex.exp (-((Real.pi / 3 : ℝ) : ℂ) * Complex.I) * spec.W_disc u k) _
      exact continuousOn_const.mul ((continuous_apply k).comp_continuousOn hW_disc_cont)
    exact exists_radius_of_compact_open (isCompact_closedBall 0 1) hf
      isOpen_ballXInv spec.h_closed
  obtain ⟨r_cb, hrcb0, hrcb_sub⟩ := hrcb_ex
  let m_gap : ℝ := min (Real.pi - cutArg (W_star 0))
    (min (Real.pi - cutArg (W_star 1)) (Real.pi - cutArg (W_star 2)))
  have hm_gap_pos : 0 < m_gap :=
    lt_min (sub_pos.mpr (hca 0).2) (lt_min (sub_pos.mpr (hca 1).2) (sub_pos.mpr (hca 2).2))
  let W_norm1 : ℝ := max 1 ‖W_star‖
  have hW_norm1 : 1 ≤ W_norm1 := le_max_left _ _
  have hW_norm1_pos : 0 < W_norm1 := by linarith only [hW_norm1]
  let δ_s : ℝ := min (Real.pi / 48) (min (m_gap / 2)
    (min (r_O / (4 * W_norm1)) (min (r_B0 / (4 * W_norm1))
      (min (r_sph / (4 * M_rat * W_norm1)) (r_cb / (4 * M_rat * W_norm1))))))
  have hδ0 : 0 < δ_s :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min
      (div_pos hrO0 (by positivity)) (lt_min (div_pos hrB00 (by positivity))
        (lt_min (div_pos hrsph0 (by positivity)) (div_pos hrcb0 (by positivity))))))
  have hδ_lt : δ_s < Real.pi / 24 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith only [Real.pi_pos])
  have hδ_gap : ∀ k : Fin 3, δ_s < Real.pi - cutArg (W_star k) := fun k => by
    have h1 : δ_s ≤ m_gap / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : m_gap ≤ Real.pi - cutArg (W_star k) := by
      fin_cases k
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    linarith only [h1, h2, hm_gap_pos]
  have h_rot_cut : ∀ s ∈ Icc (-δ_s) (Real.pi / 3 + δ_s), ∀ k : Fin 3,
      rotShift3 s W_star k ∉ nonnegRealRay ∧
        cutArg (rotShift3 s W_star k) = cutArg (W_star k) - s :=
    fun s hs k =>
      rotShift3_cutArg (hW_star_O.1.1 k) ⟨by linarith only [(hca k).1, hs.2, hδ_lt, Real.pi_pos],
        by linarith only [hδ_gap k, hs.1]⟩
  have h_rot_neg_O : ∀ s ∈ Icc (-δ_s) 0, rotShift3 s W_star ∈ O_ppp_KW58 := fun s hs => by
    refine hrO_sub ?_
    rw [Metric.mem_ball]
    have h0 : W_star = rotShift3 0 W_star := by ext k; simp [rotShift3]
    nth_rw 2 [h0]
    have hdist := rotShift3_norm_sub_le s 0 W_star
    have hs_abs : |s - 0| ≤ δ_s := by rw [sub_zero, abs_of_nonpos hs.2]; linarith only [hs.1]
    have hδ_O : δ_s ≤ r_O / (4 * W_norm1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h_mul : δ_s * W_norm1 ≤ r_O / 4 := by
      calc δ_s * W_norm1 ≤ (r_O / (4 * W_norm1)) * W_norm1 := by gcongr
        _ = r_O / 4 := by field_simp [hW_norm1_pos.ne']
    have h_lt : |s - 0| * ‖W_star‖ < r_O := by
      have h1 : |s - 0| * ‖W_star‖ ≤ δ_s * W_norm1 :=
        mul_le_mul hs_abs (le_max_right _ _) (norm_nonneg _) hδ0.le
      linarith only [h1, h_mul, hrO0]
    exact lt_of_le_of_lt hdist h_lt
  have h_rot_B0 : ∀ s ∈ Icc (Real.pi / 3 - δ_s) (Real.pi / 3 + δ_s),
      rotShift3 s W_star ∈ invExpMap3 '' TubeDomain ballXBase3 := fun s hs => by
    refine hrB0_sub ?_
    rw [Metric.mem_ball]
    have hdist := rotShift3_norm_sub_le s (Real.pi / 3) W_star
    have hs_abs : |s - Real.pi / 3| ≤ δ_s :=
      abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    have hδ_B : δ_s ≤ r_B0 / (4 * W_norm1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    have h_le : |s - Real.pi / 3| * ‖W_star‖ ≤ δ_s * W_norm1 :=
      mul_le_mul hs_abs (le_max_right _ _) (norm_nonneg _) hδ0.le
    have h_mul : δ_s * W_norm1 ≤ r_B0 / 4 := by
      calc δ_s * W_norm1 ≤ (r_B0 / (4 * W_norm1)) * W_norm1 := by gcongr
        _ = r_B0 / 4 := by field_simp [hW_norm1_pos.ne']
    linarith only [hdist, h_le, h_mul, hrB00]
  have h_MO_ex : ∃ r_MO > 0, ∀ s ∈ Icc (-δ_s) (Real.pi / 3),
      Metric.ball (rotShift3 s W_star) r_MO ⊆ m5D1Domain3 ∪ O_ppp_KW58 := by
    have hf : ContinuousOn (fun s : ℝ => rotShift3 s W_star) (Icc (-δ_s) (Real.pi / 3)) :=
      (continuous_rotShift3.comp (continuous_id.prodMk continuous_const)).continuousOn
    refine exists_radius_of_compact_open isCompact_Icc hf
      (isOpen_m5D1Domain3.union isOpen_O_ppp_KW58) fun s hs => ?_
    rcases le_or_gt s 0 with hs0 | hs0
    · exact Or.inr (h_rot_neg_O s ⟨hs.1, hs0⟩)
    · exact rotShift3_maps_O_ppp_KW58 hs0.le (by linarith only [hs.2, Real.pi_pos]) hW_star_O
  obtain ⟨r_MO, hrMO0, hrMO_sub⟩ := h_MO_ex
  have h_split_ex : ∃ r_sp > 0, ∀ s ∈ Icc (-δ_s) (Real.pi / 3 + δ_s),
      Metric.ball (rotShift3 s W_star) r_sp ⊆
        O_ppp_KW58 ∪ invExpMap3 '' TubeDomain ballXBase3 := by
    have hf : ContinuousOn (fun s : ℝ => rotShift3 s W_star)
        (Icc (-δ_s) (Real.pi / 3 + δ_s)) :=
      (continuous_rotShift3.comp (continuous_id.prodMk continuous_const)).continuousOn
    refine exists_radius_of_compact_open isCompact_Icc hf
      (isOpen_O_ppp_KW58.union isOpen_ballXInv) fun s hs => ?_
    rcases le_or_gt s 0 with hs0 | hs0
    · exact Or.inl (h_rot_neg_O s ⟨hs.1, hs0⟩)
    · rcases le_or_gt s (Real.pi / 3) with hspi | hspi
      · exact rotShift3_O_ppp_mem_MO_or_ballX hW_star_O hs0.le
          (by linarith only [hspi, Real.pi_pos])
      · exact Or.inr (h_rot_B0 s ⟨by linarith only [hspi, hδ0], hs.2⟩)
  obtain ⟨r_sp, hrsp0, hrsp_sub⟩ := h_split_ex
  let U_cut : Set ((Fin 3 → ℂ) × ℝ) :=
    {p | p.1 ∈ invariantCutDomain3 ∧ (∀ k : Fin 3, cutArg (p.1 k) ∈ Ioo (-Real.pi / 2) Real.pi) ∧
      p.2 < cutArg (p.1 k₁) ∧ p.2 < cutArg (p.1 k₂)}
  have hU_cut_open : IsOpen U_cut := by
    have h_k : ∀ k : Fin 3, IsOpen {p : (Fin 3 → ℂ) × ℝ |
        p.1 k ∉ nonnegRealRay ∧ cutArg (p.1 k) ∈ Ioo (-Real.pi / 2) Real.pi} := fun k => by
      rw [Metric.isOpen_iff]
      rintro ⟨W, t⟩ ⟨hW_not, hW_ca⟩
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_compl_nonnegRealRay (W k) hW_not
      have h_ev : ∀ᶠ w in 𝓝 (W k), cutArg w ∈ Ioo (-Real.pi / 2) Real.pi :=
        (continuousAt_cutArg hW_not).eventually (isOpen_Ioo.mem_nhds hW_ca)
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp h_ev
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ⟨W', t'⟩ hdist => ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm] at hdist
      have hWk_dist : dist (W' k) (W k) < min r₁ r₂ := by
        rw [Complex.dist_eq]
        exact (norm_le_pi_norm (W' - W) k).trans_lt (lt_of_le_of_lt (le_max_left _ _) hdist)
      exact ⟨hr₁_sub (lt_of_lt_of_le hWk_dist (min_le_left _ _)),
        hr₂_sub (lt_of_lt_of_le hWk_dist (min_le_right _ _))⟩
    have h_gt : ∀ j : Fin 3, IsOpen {p : (Fin 3 → ℂ) × ℝ |
        p.1 j ∉ nonnegRealRay ∧ p.2 < cutArg (p.1 j)} := fun j => by
      rw [Metric.isOpen_iff]
      rintro ⟨W, t⟩ ⟨hW_not, h_lt⟩
      let ε := (cutArg (W j) - t) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith only [h_lt]
      obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_compl_nonnegRealRay (W j) hW_not
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp
        ((continuousAt_cutArg hW_not).eventually (Ioi_mem_nhds
          (show cutArg (W j) - ε < cutArg (W j) by linarith only [hε])))
      refine ⟨min ε (min r₁ r₂), lt_min hε (lt_min hr₁ hr₂), fun ⟨W', t'⟩ hdist => ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hdist
      have h_pi : ‖W' - W‖ < min r₁ r₂ :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
      have hW_dist : dist (W' j) (W j) < min r₁ r₂ := by
        rw [Complex.dist_eq]
        exact (norm_le_pi_norm (W' - W) j).trans_lt h_pi
      have ht_dist : |t' - t| < ε :=
        lt_of_le_of_lt (le_max_right ‖W' - W‖ |t' - t|) (lt_of_lt_of_le hdist (min_le_left _ _))
      refine ⟨hr₁_sub (lt_of_lt_of_le hW_dist (min_le_left _ _)), ?_⟩
      have hca' := hr₂_sub (lt_of_lt_of_le hW_dist (min_le_right _ _))
      have ht_lt : t' < t + ε := (abs_lt.mp ht_dist).2 |> fun h => by linarith only [h]
      dsimp [ε] at hca' ht_lt
      linarith only [hca', ht_lt, h_lt]
    have heq : U_cut =
        ({p : (Fin 3 → ℂ) × ℝ | p.1 0 ∉ nonnegRealRay ∧
            cutArg (p.1 0) ∈ Ioo (-Real.pi / 2) Real.pi} ∩
         {p : (Fin 3 → ℂ) × ℝ | p.1 1 ∉ nonnegRealRay ∧
            cutArg (p.1 1) ∈ Ioo (-Real.pi / 2) Real.pi} ∩
         {p : (Fin 3 → ℂ) × ℝ | p.1 2 ∉ nonnegRealRay ∧
            cutArg (p.1 2) ∈ Ioo (-Real.pi / 2) Real.pi}) ∩
        ({p : (Fin 3 → ℂ) × ℝ | p.1 k₁ ∉ nonnegRealRay ∧ p.2 < cutArg (p.1 k₁)} ∩
         {p : (Fin 3 → ℂ) × ℝ | p.1 k₂ ∉ nonnegRealRay ∧ p.2 < cutArg (p.1 k₂)}) := by
      ext ⟨W, t⟩
      simp only [U_cut, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hcut, hca_p, hk1', hk2'⟩
        exact ⟨⟨⟨⟨hcut 0, hca_p 0⟩, ⟨hcut 1, hca_p 1⟩⟩, ⟨hcut 2, hca_p 2⟩⟩,
          ⟨⟨hcut k₁, hk1'⟩, ⟨hcut k₂, hk2'⟩⟩⟩
      · rintro ⟨⟨⟨⟨h0, hc0⟩, ⟨h1, hc1⟩⟩, ⟨h2, hc2⟩⟩, ⟨⟨_, hk1'⟩, ⟨_, hk2'⟩⟩⟩
        refine ⟨fun k => by fin_cases k <;> assumption,
          fun k => by fin_cases k <;> assumption, hk1', hk2'⟩
    rw [heq]
    exact (((h_k 0).inter (h_k 1)).inter (h_k 2)).inter ((h_gt k₁).inter (h_gt k₂))
  have h_cut_ex : ∃ r_cut > 0, ∀ s ∈ Icc (-δ_s) (Real.pi / 3 + δ_s),
      ∀ W ∈ Metric.ball (rotShift3 s W_star) r_cut,
        W ∈ invariantCutDomain3 ∧ (∀ k : Fin 3, cutArg (W k) ∈ Ioo (-Real.pi / 2) Real.pi) ∧
          Real.pi / 3 - s < cutArg (W k₁) ∧ Real.pi / 3 - s < cutArg (W k₂) := by
    have hf : ContinuousOn (fun s : ℝ => (rotShift3 s W_star, Real.pi / 3 - s))
        (Icc (-δ_s) (Real.pi / 3 + δ_s)) :=
      ((continuous_rotShift3.comp (continuous_id.prodMk continuous_const)).prodMk
        (continuous_const.sub continuous_id)).continuousOn
    obtain ⟨r, hr0, hr_sub⟩ := exists_radius_of_compact_open isCompact_Icc hf hU_cut_open
      fun s hs => by
        refine ⟨fun k => (h_rot_cut s hs k).1, fun k => ?_, ?_, ?_⟩
        · rw [(h_rot_cut s hs k).2]
          exact ⟨by linarith only [(hca k).1, hs.2, hδ_lt, Real.pi_pos],
            by linarith only [hδ_gap k, hs.1]⟩
        · rw [(h_rot_cut s hs k₁).2]
          linarith only [hk1, Real.pi_pos]
        · rw [(h_rot_cut s hs k₂).2]
          linarith only [hk2, Real.pi_pos]
    refine ⟨r, hr0, fun s hs W hW => ?_⟩
    have hmem : (W, Real.pi / 3 - s) ∈
        Metric.ball (rotShift3 s W_star, Real.pi / 3 - s) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hW, by simp [hr0]⟩
    exact hr_sub s hs hmem
  obtain ⟨r_cut, hrcut0, hrcut_sub⟩ := h_cut_ex
  let ρ_W : ℝ := min (r_B0 / 4) (min r_MO (min r_sp (min r_cut
    (min (r_sph / (4 * M_rat)) (r_cb / (4 * M_rat))))))
  have hρ0 : 0 < ρ_W :=
    lt_min (by positivity) (lt_min hrMO0 (lt_min hrsp0 (lt_min hrcut0
      (lt_min (div_pos hrsph0 (by positivity)) (div_pos hrcb0 (by positivity))))))
  refine ⟨{
    δ_s := δ_s
    ρ_W := ρ_W
    M_rat := M_rat
    r_sph := r_sph
    r_cb := r_cb
    hδ0 := hδ0
    hδ_lt := hδ_lt
    hρ0 := hρ0
    hM_rat1 := hM_rat1
    hrsph0 := hrsph0
    hrcb0 := hrcb0
    hM_rat_bd := hM_rat_bd
    hrsph_sub := hrsph_sub
    hrcb_sub := hrcb_sub
    hB0_sub_p := fun s hs W hW => by
      refine hrB0_sub ?_
      rw [Metric.mem_ball] at hW ⊢
      have hdist := rotShift3_norm_sub_le s (Real.pi / 3) W_star
      have hs_abs : |s - Real.pi / 3| ≤ δ_s :=
        abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
      have hδ_B : δ_s ≤ r_B0 / (4 * W_norm1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))
      have h_le : |s - Real.pi / 3| * ‖W_star‖ ≤ δ_s * W_norm1 :=
        mul_le_mul hs_abs (le_max_right _ _) (norm_nonneg _) hδ0.le
      have h_mul : δ_s * W_norm1 ≤ r_B0 / 4 := by
        calc δ_s * W_norm1 ≤ (r_B0 / (4 * W_norm1)) * W_norm1 := by gcongr
          _ = r_B0 / 4 := by field_simp [hW_norm1_pos.ne']
      have hρ_le : ρ_W ≤ r_B0 / 4 := min_le_left _ _
      linarith only [dist_triangle W (rotShift3 s W_star) (rotShift3 (Real.pi / 3) W_star),
        hW, hdist, h_le, h_mul, hρ_le, hrB00]
    hMO_sub_p := fun s hs W hW => by
      have hρ_le : ρ_W ≤ r_MO := (min_le_right _ _).trans (min_le_left _ _)
      exact hrMO_sub s ⟨hs.1.le, hs.2.le⟩ (Metric.ball_subset_ball hρ_le hW)
    hsp_sub_p := fun s hs W hW => by
      have hρ_le : ρ_W ≤ r_sp := (min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))
      exact hrsp_sub s ⟨hs.1.le, hs.2.le⟩ (Metric.ball_subset_ball hρ_le hW)
    hcut_sub_p := fun s hs W hW => by
      have hρ_le : ρ_W ≤ r_cut := (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      exact hrcut_sub s ⟨hs.1.le, hs.2.le⟩ W (Metric.ball_subset_ball hρ_le hW)
    hρ_sph := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    hδ_sph := by
      have hδ_le : δ_s ≤ r_sph / (4 * M_rat * W_norm1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      calc δ_s * ‖W_star‖ ≤ δ_s * W_norm1 := mul_le_mul_of_nonneg_left (le_max_right _ _) hδ0.le
        _ ≤ (r_sph / (4 * M_rat * W_norm1)) * W_norm1 := by gcongr
        _ = r_sph / (4 * M_rat) := by field_simp [hW_norm1_pos.ne']
    hρ_cb := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    hδ_cb := by
      have hδ_le : δ_s ≤ r_cb / (4 * M_rat * W_norm1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
      calc δ_s * ‖W_star‖ ≤ δ_s * W_norm1 := mul_le_mul_of_nonneg_left (le_max_right _ _) hδ0.le
        _ ≤ (r_cb / (4 * M_rat * W_norm1)) * W_norm1 := by gcongr
        _ = r_cb / (4 * M_rat) := by field_simp [hW_norm1_pos.ne']
  }⟩

noncomputable def mkRotShiftPatch {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hm5_sub : m5D1Domain3 ⊆ D)
    (hD_rot : ∀ W ∈ D ∩ O_ppp_KW58, ∀ s ∈ Icc (0 : ℝ) (Real.pi / 2), rotShift3 s W ∈ D)
    (spec : RotShiftDiscSpec D) : RotShiftBuiltPatch D spec :=
  let W_star := spec.W_star
  let hW_star_O := spec.hW_star_O
  have hca := cutArg_O_ppp_KW58_mem_Ioo hW_star_O
  have htwo_spec : ∃ k₁ k₂ : Fin 3, k₁ ≠ k₂ ∧
      Real.pi / 2 < cutArg (W_star k₁) ∧ Real.pi / 2 < cutArg (W_star k₂) :=
    exists_two_gt_half_pi_of_sum_ge hca spec.hW_star_sum
  let k₁ : Fin 3 := Classical.choose htwo_spec
  let k₂ : Fin 3 := Classical.choose (Classical.choose_spec htwo_spec)
  have hk12 : k₁ ≠ k₂ ∧ Real.pi / 2 < cutArg (W_star k₁) ∧ Real.pi / 2 < cutArg (W_star k₂) :=
    Classical.choose_spec (Classical.choose_spec htwo_spec)
  let P := Classical.choice (rotShift_exists_params hD_open spec k₁ k₂ hk12.2.1 hk12.2.2)
  let δ_s := P.δ_s
  let ρ_W := P.ρ_W
  let M_rat := P.M_rat
  let r_sph := P.r_sph
  let r_cb := P.r_cb
  have hδ0 : 0 < δ_s := P.hδ0
  have hδ_lt : δ_s < Real.pi / 24 := P.hδ_lt
  have hρ0 : 0 < ρ_W := P.hρ0
  have hM_rat1 : 1 ≤ M_rat := P.hM_rat1
  have hrsph0 : 0 < r_sph := P.hrsph0
  have hrcb0 : 0 < r_cb := P.hrcb0
  have hM_rat_bd := P.hM_rat_bd
  have hrsph_sub := P.hrsph_sub
  have hrcb_sub := P.hrcb_sub
  have hB0_sub_p := P.hB0_sub_p
  have hMO_sub_p := P.hMO_sub_p
  have hsp_sub_p := P.hsp_sub_p
  have hcut_sub_p := P.hcut_sub_p
  have hρ_sph := P.hρ_sph
  have hδ_sph := P.hδ_sph
  have hρ_cb := P.hρ_cb
  have hδ_cb := P.hδ_cb
  have hW_star_ne : ∀ k : Fin 3, W_star k ≠ 0 := fun k h => by
    have := hW_star_O.2 k
    dsimp [W_star] at h
    rw [h, Complex.zero_im] at this
    linarith
  let W_set : Set (Fin 3 → ℂ) :=
    ⋃ s ∈ Ioo (-δ_s) (Real.pi / 3 + δ_s), Metric.ball (rotShift3 s W_star) ρ_W
  let W'_set : Set (Fin 3 → ℂ) :=
    ⋃ s ∈ Ioo (-δ_s) (Real.pi / 3), Metric.ball (rotShift3 s W_star) ρ_W
  let B₀_set : Set (Fin 3 → ℂ) :=
    ⋃ s ∈ Ioo (Real.pi / 3 - δ_s) (Real.pi / 3 + δ_s), Metric.ball (rotShift3 s W_star) ρ_W
  have hB₀_ballX : B₀_set ⊆ invExpMap3 '' TubeDomain ballXBase3 := by
    rintro W hW
    rcases Set.mem_iUnion₂.mp hW with ⟨s, hs, hW_ball⟩
    exact hB0_sub_p s hs hW_ball
  have hW'_sub_MO : W'_set ⊆ m5D1Domain3 ∪ O_ppp_KW58 := by
    rintro W hW
    rcases Set.mem_iUnion₂.mp hW with ⟨s, hs, hW_ball⟩
    exact hMO_sub_p s hs hW_ball
  let γfun : (Fin 3 → ℂ) → ℂ → Fin 3 → ℂ := fun W u k =>
    W k * (spec.W_disc u k / W_star k)
  have hW_conn : IsConnected W_set :=
    isConnected_rotShiftStrip W_star (by linarith only [hδ0, Real.pi_pos]) hρ0
  have hB₀_conn : IsConnected B₀_set :=
    isConnected_rotShiftStrip W_star (by linarith only [hδ0]) hρ0
  have hB₀_sub_W : B₀_set ⊆ W_set := by
    rintro W hW
    rcases Set.mem_iUnion₂.mp hW with ⟨s, hs, hW_ball⟩
    exact Set.mem_biUnion ⟨by linarith only [hs.1, hδ_lt, Real.pi_pos], hs.2⟩ hW_ball
  have hB₀_sub : B₀_set ⊆ W_set ∩ D := fun W hW =>
    ⟨hB₀_sub_W hW, hm5_sub (Or.inr (hB₀_ballX hW))⟩
  have hW₀_mem : rotShift3 (Real.pi / 3) W_star ∈ B₀_set :=
    Set.mem_biUnion ⟨by linarith only [hδ0], by linarith only [hδ0]⟩ (Metric.mem_ball_self hρ0)
  have hB₀_cc : B₀_set ⊆ connectedComponentIn (W_set ∩ D) (rotShift3 (Real.pi / 3) W_star) :=
    hB₀_conn.isPreconnected.subset_connectedComponentIn hW₀_mem hB₀_sub
  have h_inter_sub_cc :
      W_set ∩ D ⊆ connectedComponentIn (W_set ∩ D) (rotShift3 (Real.pi / 3) W_star) := by
    intro W hW
    rcases hW with ⟨hW_W, hW_D⟩
    rcases Set.mem_iUnion₂.mp hW_W with ⟨s, hs, hW_ball⟩
    rcases lt_or_ge (Real.pi / 3 - δ_s) s with hs_B0 | hs_le
    · exact hB₀_cc (Set.mem_biUnion ⟨hs_B0, hs.2⟩ hW_ball)
    · have h_diff_pos : 0 < Real.pi / 3 - s := by linarith only [hs_le, hδ0]
      have h_diff_le : Real.pi / 3 - s < Real.pi / 2 := by
        linarith only [hs.1, hδ_lt, Real.pi_pos]
      let γ_W : ℝ → Fin 3 → ℂ := fun t => rotShift3 (t * (Real.pi / 3 - s)) W
      have hγ_cont : Continuous γ_W := by
        simpa only [Function.comp_def, Pi.mul_apply, id_eq, γ_W] using
          continuous_rotShift3.comp
            ((continuous_id.mul (continuous_const (y := Real.pi / 3 - s))).prodMk
              (continuous_const (y := W)))
      have hγ_sub : γ_W '' Icc (0 : ℝ) 1 ⊆ W_set ∩ D := by
        rintro _ ⟨t, ht, rfl⟩
        have hst_mem : s + t * (Real.pi / 3 - s) ∈ Ioo (-δ_s) (Real.pi / 3 + δ_s) :=
          ⟨by nlinarith only [hs.1, ht.1, h_diff_pos],
           by nlinarith only [ht.2, h_diff_pos, hs_le, hδ0]⟩
        have hW_mem_W : γ_W t ∈ W_set := by
          refine Set.mem_iUnion₂.mpr ⟨s + t * (Real.pi / 3 - s), hst_mem, ?_⟩
          rw [Metric.mem_ball, ← rotShift3_comp s (t * (Real.pi / 3 - s)) W_star,
            rotShift3_isometry]
          exact hW_ball
        have ht_tau : t * (Real.pi / 3 - s) ∈ Icc (0 : ℝ) (Real.pi / 2) :=
          ⟨mul_nonneg ht.1 h_diff_pos.le,
           by nlinarith only [ht.2, h_diff_pos, h_diff_le]⟩
        have hW_mem_D : γ_W t ∈ D := by
          rcases hsp_sub_p s hs hW_ball with hO | hballX
          · exact hD_rot W ⟨hW_D, hO⟩ (t * (Real.pi / 3 - s)) ht_tau
          · obtain ⟨_, hca_W, hk1_lt, hk2_lt⟩ := hcut_sub_p s hs W hW_ball
            have htau_le : t * (Real.pi / 3 - s) ≤ Real.pi / 3 - s := by
              nlinarith only [ht.2, h_diff_pos]
            exact hm5_sub (Or.inr (rotShift3_maps_ballX_of_two_gt hballX ht_tau.1 ht_tau.2 hca_W
              ⟨k₁, k₂, hk12.1, lt_of_le_of_lt htau_le hk1_lt, lt_of_le_of_lt htau_le hk2_lt⟩))
        exact ⟨hW_mem_W, hW_mem_D⟩
      have h_pre : IsPreconnected (γ_W '' Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image γ_W hγ_cont.continuousOn
      have hγ1_mem : γ_W 1 ∈ B₀_set := by
        refine Set.mem_iUnion₂.mpr ⟨Real.pi / 3,
          ⟨by linarith only [hδ0], by linarith only [hδ0]⟩, ?_⟩
        rw [Metric.mem_ball]
        dsimp [γ_W]
        rw [one_mul]
        have hpi3_eq : rotShift3 (Real.pi / 3) W_star =
            rotShift3 (Real.pi / 3 - s) (rotShift3 s W_star) := by
          rw [rotShift3_comp]; congr 1; ring
        rw [hpi3_eq, rotShift3_isometry]
        exact hW_ball
      have h_cc_eq : connectedComponentIn (W_set ∩ D) (γ_W 1) =
          connectedComponentIn (W_set ∩ D) (rotShift3 (Real.pi / 3) W_star) :=
        (connectedComponentIn_eq (hB₀_cc hγ1_mem)).symm
      have hγ0_eq : γ_W 0 = W := by ext k; simp [γ_W, rotShift3]
      have h_mem := h_pre.subset_connectedComponentIn ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ hγ_sub
        ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0_eq⟩
      rwa [h_cc_eq] at h_mem
  have h_inter_pre : IsPreconnected (W_set ∩ D) := by
    have heq : W_set ∩ D = connectedComponentIn (W_set ∩ D) (rotShift3 (Real.pi / 3) W_star) :=
      Set.Subset.antisymm h_inter_sub_cc (connectedComponentIn_subset _ _)
    rw [heq]
    exact isPreconnected_connectedComponentIn
  have hγ_shift : ∀ (s' : ℝ) (u : ℂ),
      γfun (rotShift3 s' W_star) u = rotShift3 s' (spec.W_disc u) := fun s' u => by
    ext k
    dsimp [γfun, rotShift3]
    rw [mul_assoc, mul_div_cancel₀ _ (hW_star_ne k)]
  have hγ_dist : ∀ (s' : ℝ) (W : Fin 3 → ℂ) (u : ℂ), u ∈ Metric.closedBall (0 : ℂ) 1 →
      dist (γfun W u) (rotShift3 s' (spec.W_disc u)) ≤ M_rat * dist W (rotShift3 s' W_star) :=
    fun s' W u hu => by
      rw [← hγ_shift s' u, dist_eq_norm, dist_eq_norm,
        pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith only [hM_rat1]) (norm_nonneg _))]
      intro k
      dsimp [γfun]
      rw [← sub_mul, norm_mul, norm_div]
      calc ‖W k - rotShift3 s' W_star k‖ * (‖spec.W_disc u k‖ / ‖W_star k‖)
          ≤ ‖W - rotShift3 s' W_star‖ * M_rat :=
            mul_le_mul (norm_le_pi_norm (W - rotShift3 s' W_star) k) (hM_rat_bd u hu k)
              (div_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = M_rat * ‖W - rotShift3 s' W_star‖ := mul_comm _ _
  {
    δ_s := δ_s
    ρ_W := ρ_W
    hδ0 := hδ0
    hδ_lt := hδ_lt
    hρ0 := hρ0
    patch := {
      W := W_set
      W' := W'_set
      B₀ := B₀_set
      U_z := Set.univ
      U_u := spec.U_u
      γ := γfun
      hW_open := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      hW_conn := hW_conn
      h_inter_pre := h_inter_pre
      hB₀_open := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      hB₀_ne := ⟨rotShift3 (Real.pi / 3) W_star, hW₀_mem⟩
      hB₀_sub := hB₀_sub
      hUz_open := isOpen_univ
      hUu_open := spec.hUu_open
      hW_sub := Set.subset_univ _
      hcb_sub := spec.hcb_sub
      hγ := by
        refine contDiffOn_pi.mpr fun k => ?_
        have hf1 : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => p.1 k) (Set.univ ×ˢ spec.U_u) :=
          ((contDiff_apply ℂ (fun _ => ℂ) k).comp contDiff_fst).contDiffOn
        have hf2 : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => spec.W_disc p.2 k / W_star k)
            (Set.univ ×ˢ spec.U_u) := by
          have h_wk : ContDiffOn ℂ 1 (fun u : ℂ => spec.W_disc u k) spec.U_u :=
            (contDiff_apply ℂ (fun _ => ℂ) k).comp_contDiffOn spec.hW_disc_cd
          have h_snd :
              Set.MapsTo Prod.snd ((Set.univ : Set (Fin 3 → ℂ)) ×ˢ spec.U_u) spec.U_u :=
            fun _ hp => hp.2
          exact (h_wk.comp contDiff_snd.contDiffOn h_snd).div_const (W_star k)
        exact hf1.mul hf2
      hγ0 := fun W _ => by
        ext k; dsimp [γfun]; rw [spec.hW_disc0, div_self (hW_star_ne k), mul_one]
      h_sphere := fun W hW u hu => by
        rcases Set.mem_iUnion₂.mp hW with ⟨s, hs, hW_ball⟩
        let s' : ℝ := max 0 (min s (Real.pi / 3))
        have hs' : s' ∈ Icc (0 : ℝ) (Real.pi / 3) :=
          ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩
        have hs_diff : |s - s'| ≤ δ_s := by
          dsimp [s']
          rcases le_total s 0 with hs0 | hs0
          · rw [min_eq_left (by linarith only [hs0, Real.pi_pos]), max_eq_left hs0, sub_zero,
              abs_of_nonpos hs0]
            linarith only [hs.1]
          · rcases le_total s (Real.pi / 3) with hspi | hspi
            · rw [min_eq_left hspi, max_eq_right hs0, sub_self, abs_zero]
              exact hδ0.le
            · rw [min_eq_right hspi, max_eq_right (by positivity),
                abs_of_nonneg (sub_nonneg.mpr hspi)]
              linarith only [hs.2]
        have hdist_W : dist W (rotShift3 s' W_star) < r_sph / (2 * M_rat) := by
          have h1 : dist W (rotShift3 s W_star) < ρ_W := hW_ball
          have h2 := rotShift3_norm_sub_le s s' W_star
          have h3 : |s - s'| * ‖W_star‖ ≤ δ_s * ‖W_star‖ :=
            mul_le_mul_of_nonneg_right hs_diff (norm_nonneg _)
          have h5 : r_sph / (4 * M_rat) + r_sph / (4 * M_rat) = r_sph / (2 * M_rat) := by ring
          linarith only [dist_triangle W (rotShift3 s W_star) (rotShift3 s' W_star),
            h1, h2, h3, hρ_sph, hδ_sph, h5]
        refine hrsph_sub s' hs' u hu ?_
        rw [Metric.mem_ball]
        have hgd := hγ_dist s' W u (Metric.sphere_subset_closedBall hu)
        have h_lt : M_rat * dist W (rotShift3 s' W_star) < M_rat * (r_sph / (2 * M_rat)) :=
          mul_lt_mul_of_pos_left hdist_W (by linarith only [hM_rat1])
        have h_eq : M_rat * (r_sph / (2 * M_rat)) = r_sph / 2 := by
          field_simp [(by linarith only [hM_rat1] : M_rat ≠ 0)]
        linarith only [hgd, h_lt, h_eq, hrsph0]
      h_closed := fun W hB₀ u hu => by
        rcases Set.mem_iUnion₂.mp hB₀ with ⟨s, hs, hW_ball⟩
        have hs_diff : |s - Real.pi / 3| ≤ δ_s :=
          abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
        have hdist_W : dist W (rotShift3 (Real.pi / 3) W_star) < r_cb / (2 * M_rat) := by
          have h1 : dist W (rotShift3 s W_star) < ρ_W := hW_ball
          have h2 := rotShift3_norm_sub_le s (Real.pi / 3) W_star
          have h3 : |s - Real.pi / 3| * ‖W_star‖ ≤ δ_s * ‖W_star‖ :=
            mul_le_mul_of_nonneg_right hs_diff (norm_nonneg _)
          have h5 : r_cb / (4 * M_rat) + r_cb / (4 * M_rat) = r_cb / (2 * M_rat) := by ring
          linarith only [dist_triangle W (rotShift3 s W_star) (rotShift3 (Real.pi / 3) W_star),
            h1, h2, h3, hρ_cb, hδ_cb, h5]
        refine hm5_sub (Or.inr (hrcb_sub u hu ?_))
        rw [Metric.mem_ball]
        have hgd := hγ_dist (Real.pi / 3) W u hu
        have h_lt : M_rat * dist W (rotShift3 (Real.pi / 3) W_star) <
            M_rat * (r_cb / (2 * M_rat)) :=
          mul_lt_mul_of_pos_left hdist_W (by linarith only [hM_rat1])
        have h_eq : M_rat * (r_cb / (2 * M_rat)) = r_cb / 2 := by
          field_simp [(by linarith only [hM_rat1] : M_rat ≠ 0)]
        linarith only [hgd, h_lt, h_eq, hrcb0]
      hW'_open := isOpen_biUnion fun _ _ => Metric.isOpen_ball
      hW'_sub := by
        rintro W hW
        rcases Set.mem_iUnion₂.mp hW with ⟨s, hs, hW_ball⟩
        exact Set.mem_biUnion ⟨hs.1, by linarith only [hs.2, hδ0]⟩ hW_ball
    }
    hW_eq := rfl
    hW'_eq := rfl
    hB₀_eq := rfl
    hB₀_ballX := hB₀_ballX
    hW'_sub_MO := hW'_sub_MO
    hW_star_mem := by
      refine Set.mem_iUnion₂.mpr ⟨0, ⟨by linarith only [hδ0], by positivity⟩, ?_⟩
      have h0 : rotShift3 0 W_star = W_star := by ext k; simp [rotShift3]
      rw [h0]
      exact Metric.mem_ball_self hρ0
  }

noncomputable def rotShiftUnion {ι : Type*} (D : Set (Fin 3 → ℂ))
    (hD_open : IsOpen D) (hm5_sub : m5D1Domain3 ⊆ D)
    (hD_rot : ∀ W ∈ D ∩ O_ppp_KW58, ∀ s ∈ Icc (0 : ℝ) (Real.pi / 2), rotShift3 s W ∈ D)
    (specs : ι → RotShiftDiscSpec D) : Set (Fin 3 → ℂ) :=
  D ∪ ⋃ i : ι, (mkRotShiftPatch hD_open hm5_sub hD_rot (specs i)).patch.W'

lemma subset_rotShiftUnion {ι : Type*} {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hm5_sub : m5D1Domain3 ⊆ D)
    (hD_rot : ∀ W ∈ D ∩ O_ppp_KW58, ∀ s ∈ Icc (0 : ℝ) (Real.pi / 2), rotShift3 s W ∈ D)
    (specs : ι → RotShiftDiscSpec D) :
    D ⊆ rotShiftUnion D hD_open hm5_sub hD_rot specs :=
  fun _ h => Or.inl h

lemma target_mem_rotShiftUnion {ι : Type*} {D : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hm5_sub : m5D1Domain3 ⊆ D)
    (hD_rot : ∀ W ∈ D ∩ O_ppp_KW58, ∀ s ∈ Icc (0 : ℝ) (Real.pi / 2), rotShift3 s W ∈ D)
    (specs : ι → RotShiftDiscSpec D) (i : ι) :
    (specs i).W_star ∈ rotShiftUnion D hD_open hm5_sub hD_rot specs :=
  Or.inr (Set.mem_iUnion.mpr ⟨i,
    (mkRotShiftPatch hD_open hm5_sub hD_rot (specs i)).hW_star_mem⟩)


end QFT

end
