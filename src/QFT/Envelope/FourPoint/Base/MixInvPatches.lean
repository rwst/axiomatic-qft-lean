import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import QFT.Envelope.FourPoint.Base.CrossRatioBranch

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

theorem interior_bochnerLogMaxBase4_eq_empty :
    interior bochnerLogMaxBase4 = ∅ := by
  by_contra hne
  have hB_ne : (interior bochnerLogMaxBase4).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have hB_sub : interior bochnerLogMaxBase4 ⊆ logStripBase4 :=
    interior_subset.trans fun _ h => h.1
  refine no_open_bochnerLogBase4_subset_invariantPermutedTube4 isOpen_interior hB_ne hB_sub ?_
  rintro _ ⟨Z, hZ, rfl⟩
  have hZ_max := interior_subset hZ
  let x : Fin 6 → ℝ := fun k => (Z k).re
  let y : Fin 6 → ℝ := fun k => (Z k).im
  have hZ_eq : Z = fun k => (x k : ℂ) + (y k : ℂ) * Complex.I := by
    ext k
    exact (Complex.re_add_im (Z k)).symm
  rw [hZ_eq]
  exact hZ_max.2 x

private lemma p53_fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> tauto

private lemma p53_fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> tauto

lemma p53_fin6_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> tauto

private lemma p53_fin12_cases (k : Fin 12) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
  fin_cases k <;> tauto

def complexSqrt (z : ℂ) : ℂ :=
  ((Real.sqrt ((‖z‖ + z.re) / 2) : ℝ) : ℂ) +
    ((if 0 ≤ z.im then Real.sqrt ((‖z‖ - z.re) / 2)
      else -Real.sqrt ((‖z‖ - z.re) / 2)) : ℝ) * Complex.I

lemma complexSqrt_sq (z : ℂ) : complexSqrt z ^ 2 = z := by
  let a : ℝ := Real.sqrt ((‖z‖ + z.re) / 2)
  let b : ℝ := if 0 ≤ z.im then Real.sqrt ((‖z‖ - z.re) / 2)
    else -Real.sqrt ((‖z‖ - z.re) / 2)
  have hnormSq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have ha_nn : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [(abs_le.mp hre_le).1]
  have hb_nn : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [(abs_le.mp hre_le).2]
  have ha2 : a ^ 2 = (‖z‖ + z.re) / 2 := Real.sq_sqrt ha_nn
  have hb2 : b ^ 2 = (‖z‖ - z.re) / 2 := by
    by_cases hzim : 0 ≤ z.im
    · dsimp [b]; rw [ite_eq_left hzim, Real.sq_sqrt hb_nn]
    · dsimp [b]; rw [ite_eq_right hzim, neg_sq, Real.sq_sqrt hb_nn]
  have h2ab_sq : (2 * a * b) ^ 2 = z.im ^ 2 := by
    calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
      _ = 4 * ((‖z‖ + z.re) / 2) * ((‖z‖ - z.re) / 2) := by rw [ha2, hb2]
      _ = ‖z‖ ^ 2 - z.re ^ 2 := by ring
      _ = z.im ^ 2 := by linarith [hnormSq]
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have h2ab : 2 * a * b = z.im := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2ab_sq with heq | hneg
    · exact heq
    · by_cases hzim : 0 ≤ z.im
      · have hb_nonneg : 0 ≤ b := by dsimp [b]; rw [ite_eq_left hzim]; exact Real.sqrt_nonneg _
        have hmul : 0 ≤ 2 * a * b := by positivity
        have hzim0 : z.im = 0 := by linarith
        linarith
      · push Not at hzim
        have hb_nonpos : b ≤ 0 := by
          dsimp [b]; rw [ite_eq_right hzim.not_ge]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)
        have hmul : 2 * a * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hb_nonpos
        linarith
  have hz_re : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp
  have hz_im : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
  apply Complex.ext
  · change (((a : ℂ) + (b : ℂ) * Complex.I) ^ 2).re = z.re
    rw [sq, Complex.mul_re, hz_re, hz_im]
    linarith [ha2, hb2]
  · change (((a : ℂ) + (b : ℂ) * Complex.I) ^ 2).im = z.im
    rw [sq, Complex.mul_im, hz_re, hz_im]
    linarith [h2ab]

lemma complexSqrt_im_sq (z : ℂ) : (complexSqrt z).im ^ 2 = (‖z‖ - z.re) / 2 := by
  have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hb_nn : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [(abs_le.mp hre_le).2]
  have him : (complexSqrt z).im =
      if 0 ≤ z.im then Real.sqrt ((‖z‖ - z.re) / 2)
      else -Real.sqrt ((‖z‖ - z.re) / 2) := by
    dsimp [complexSqrt]
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, zero_add, mul_one, mul_zero, add_zero]
  rw [him]
  by_cases hzim : 0 ≤ z.im
  · rw [ite_eq_left hzim, Real.sq_sqrt hb_nn]
  · rw [ite_eq_right hzim, neg_sq, Real.sq_sqrt hb_nn]

private lemma p53_cutSqrt_neg_im_sq {w : ℂ} (hw : w ∉ nonnegRealRay) :
    (cutSqrt w).im ^ 2 = (‖w‖ - w.re) / 2 := by
  have hsq : cutSqrt w ^ 2 = w := cutSqrt_sq hw
  have hre : (cutSqrt w).re ^ 2 - (cutSqrt w).im ^ 2 = w.re := by
    have h := congrArg Complex.re hsq
    simpa [sq, Complex.mul_re] using h
  have hnorm : (cutSqrt w).re ^ 2 + (cutSqrt w).im ^ 2 = ‖w‖ := by
    have h1 : ‖cutSqrt w‖ ^ 2 = (cutSqrt w).re ^ 2 + (cutSqrt w).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖cutSqrt w‖ ^ 2 = ‖w‖ := by
      rw [← norm_pow, hsq]
    linarith
  linarith

private lemma p53_norm_add_pos_lt {w : ℂ} (hw : w ∉ nonnegRealRay) {d : ℝ} (hd : 0 < d) :
    ‖w + (d : ℂ)‖ < ‖w‖ + d := by
  have hre_lt : w.re < ‖w‖ := by
    have hle : w.re ≤ ‖w‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm w)
    refine lt_of_le_of_ne hle fun heq => hw ?_
    have hnormSq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him2 : w.im ^ 2 = 0 := by
      rw [heq] at hnormSq
      linarith
    exact ⟨sq_eq_zero_iff.mp him2, heq.symm ▸ norm_nonneg w⟩
  have hsq1 : ‖w + (d : ℂ)‖ ^ 2 = ‖w‖ ^ 2 + 2 * d * w.re + d ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hnormSq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    linarith [hnormSq]
  have hsq2 : (‖w‖ + d) ^ 2 = ‖w‖ ^ 2 + 2 * d * ‖w‖ + d ^ 2 := by ring
  have hlt_sq : ‖w + (d : ℂ)‖ ^ 2 < (‖w‖ + d) ^ 2 := by nlinarith
  nlinarith [norm_nonneg (w + (d : ℂ)), norm_nonneg w]

private lemma p53_cross_base_mem_invariantExtendedTube4 {w : ℂ} (hw : w ∉ nonnegRealRay)
    {c : ℝ} (hc0 : 0 < c) (hc4 : c < 4) :
    ![-1, -(c : ℂ), -1, -1, -1, w] ∈ invariantExtendedTube4 := by
  let q : ℝ → ℝ := fun ε => Real.sqrt (1 - ε ^ 2 / c)
  let s : ℝ → ℝ := fun ε => Real.sqrt (c - ε ^ 2)
  let z0 : ℝ → ℂ := fun ε => ((1 / 2 : ℝ) : ℂ) * ((q ε : ℂ) * cutSqrt w + Complex.I * (ε : ℂ))
  let z1 : ℝ → ℂ := fun ε => (-Complex.I * (ε : ℂ) * z0 ε - ((c / 2 : ℝ) : ℂ)) / (s ε : ℂ)
  let ζ : ℝ → ℂ := fun ε => z0 ε ^ 2 - z1 ε ^ 2 + 1
  let z2 : ℝ → ℂ := fun ε => complexSqrt (ζ ε)
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hsc_ne : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsc_pos.ne'
  have hq_cont : Continuous q :=
    Real.continuous_sqrt.comp (continuous_const.sub ((continuous_id.pow 2).div_const c))
  have hq_tend : Filter.Tendsto q (𝓝 0) (𝓝 1) := by
    simpa [q] using (hq_cont.continuousAt (x := (0 : ℝ))).tendsto
  have hs_cont : Continuous s :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hs_tend : Filter.Tendsto s (𝓝 0) (𝓝 (Real.sqrt c)) := by
    simpa [s] using (hs_cont.continuousAt (x := (0 : ℝ))).tendsto
  have hz0_tend : Filter.Tendsto z0 (𝓝 0) (𝓝 (((1 / 2 : ℝ) : ℂ) * cutSqrt w)) := by
    have hq_c :
        Filter.Tendsto (fun ε : ℝ => (q ε : ℂ) * cutSqrt w) (𝓝 0) (𝓝 ((1 : ℂ) * cutSqrt w)) :=
      ((Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp hq_tend).mul
        (tendsto_const_nhds (x := cutSqrt w))
    have heps_c :
        Filter.Tendsto (fun ε : ℝ => Complex.I * (ε : ℂ)) (𝓝 0) (𝓝 (Complex.I * (0 : ℂ))) :=
      (tendsto_const_nhds (x := Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
    have h1 := hq_c.add heps_c
    simpa [z0] using (tendsto_const_nhds (x := ((1 / 2 : ℝ) : ℂ))).mul h1
  have hz1_tend : Filter.Tendsto z1 (𝓝 0) (𝓝 (-((c / 2 : ℝ) : ℂ) / (Real.sqrt c : ℂ))) := by
    have hε_c : Filter.Tendsto (fun ε : ℝ => -Complex.I * (ε : ℂ) * z0 ε) (𝓝 0)
        (𝓝 (-Complex.I * (0 : ℂ) * (((1 / 2 : ℝ) : ℂ) * cutSqrt w))) :=
      ((tendsto_const_nhds (x := -Complex.I)).mul
        (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto).mul hz0_tend
    have hnum : Filter.Tendsto (fun ε : ℝ => -Complex.I * (ε : ℂ) * z0 ε - ((c / 2 : ℝ) : ℂ))
        (𝓝 0) (𝓝 (-((c / 2 : ℝ) : ℂ))) := by
      simpa using hε_c.sub (tendsto_const_nhds (x := ((c / 2 : ℝ) : ℂ)))
    have hden : Filter.Tendsto (fun ε : ℝ => (s ε : ℂ)) (𝓝 0) (𝓝 (Real.sqrt c : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt (x := Real.sqrt c)).tendsto.comp hs_tend
    exact hnum.div hden hsc_ne
  have hζ_lim : ((1 / 2 : ℝ) : ℂ) ^ 2 * cutSqrt w ^ 2 -
      (-((c / 2 : ℝ) : ℂ) / (Real.sqrt c : ℂ)) ^ 2 + 1 = (w + ((4 - c : ℝ) : ℂ)) / 4 := by
    have hcw : cutSqrt w ^ 2 = w := cutSqrt_sq hw
    have hsc2 : ((Real.sqrt c : ℂ) ^ 2) = (c : ℂ) := by
      exact_mod_cast Real.sq_sqrt hc0.le
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
    calc ((1 / 2 : ℝ) : ℂ) ^ 2 * cutSqrt w ^ 2 - (-((c / 2 : ℝ) : ℂ) / (Real.sqrt c : ℂ)) ^ 2 + 1
        = w / 4 - ((c / 2 : ℝ) : ℂ) ^ 2 / (Real.sqrt c : ℂ) ^ 2 + 1 := by
          rw [hcw]; push_cast; ring
      _ = w / 4 - ((c / 2 : ℝ) : ℂ) ^ 2 / (c : ℂ) + 1 := by rw [hsc2]
      _ = (w + ((4 - c : ℝ) : ℂ)) / 4 := by
          field_simp [hc_ne]; push_cast; ring
  have hζ_tend : Filter.Tendsto ζ (𝓝 0) (𝓝 ((w + ((4 - c : ℝ) : ℂ)) / 4)) := by
    have h := ((hz0_tend.pow 2).sub (hz1_tend.pow 2)).add (tendsto_const_nhds (x := (1 : ℂ)))
    have h2 : (((1 / 2 : ℝ) : ℂ) * cutSqrt w) ^ 2 -
        (-((c / 2 : ℝ) : ℂ) / (Real.sqrt c : ℂ)) ^ 2 + 1 = (w + ((4 - c : ℝ) : ℂ)) / 4 := by
      simpa [mul_pow] using hζ_lim
    rwa [h2] at h
  have hz0_im_tend : Filter.Tendsto (fun ε => -(z0 ε).im) (𝓝 0) (𝓝 (-(cutSqrt w).im / 2)) := by
    have h := (Complex.continuous_im.continuousAt.tendsto.comp hz0_tend).neg
    have h_eq : -(((1 / 2 : ℝ) : ℂ) * cutSqrt w).im = -(cutSqrt w).im / 2 := by
      simp [Complex.mul_im]; ring
    rwa [h_eq] at h
  have hM_lim_pos :
      0 < (‖w‖ + (4 - c) - ‖w + ((4 - c : ℝ) : ℂ)‖) / 8 := by
    have hlt := p53_norm_add_pos_lt hw (sub_pos.mpr hc4)
    linarith
  have hM_tend : Filter.Tendsto
      (fun ε => (z0 ε).im ^ 2 - (z1 ε).im ^ 2 - (z2 ε).im ^ 2)
      (𝓝 0) (𝓝 ((‖w‖ + (4 - c) - ‖w + ((4 - c : ℝ) : ℂ)‖) / 8)) := by
    have h0' : Filter.Tendsto (fun ε => (z0 ε).im ^ 2) (𝓝 0) (𝓝 ((cutSqrt w).im ^ 2 / 4)) := by
      have h := (Complex.continuous_im.continuousAt.tendsto.comp hz0_tend).pow 2
      have h_eq : (((1 / 2 : ℝ) : ℂ) * cutSqrt w).im ^ 2 = (cutSqrt w).im ^ 2 / 4 := by
        simp [Complex.mul_im]; ring
      rwa [h_eq] at h
    have h1' : Filter.Tendsto (fun ε => (z1 ε).im ^ 2) (𝓝 0) (𝓝 0) := by
      have h := (Complex.continuous_im.continuousAt.tendsto.comp hz1_tend).pow 2
      have him0 : (-((c / 2 : ℝ) : ℂ) / (Real.sqrt c : ℂ)).im = 0 := by
        have h_eq : (-((c / 2 : ℝ) : ℂ) / (Real.sqrt c : ℂ)) =
            ((-c / 2 / Real.sqrt c : ℝ) : ℂ) := by
          push_cast; ring
        rw [h_eq, Complex.ofReal_im]
      simpa [him0] using h
    have h2' : Filter.Tendsto (fun ε => (z2 ε).im ^ 2) (𝓝 0)
        (𝓝 ((‖w + ((4 - c : ℝ) : ℂ)‖ - (w.re + (4 - c))) / 8)) := by
      have h_eq : (fun ε => (z2 ε).im ^ 2) = fun ε => (‖ζ ε‖ - (ζ ε).re) / 2 := by
        ext ε; exact complexSqrt_im_sq (ζ ε)
      rw [h_eq]
      have h := (((continuous_norm.continuousAt.tendsto.comp hζ_tend).sub
        (Complex.continuous_re.continuousAt.tendsto.comp hζ_tend)).div_const 2)
      have hnorm : ‖(w + ((4 - c : ℝ) : ℂ)) / 4‖ = ‖w + ((4 - c : ℝ) : ℂ)‖ / 4 := by
        rw [norm_div, Complex.norm_ofNat]
      have hre : ((w + ((4 - c : ℝ) : ℂ)) / 4).re = (w.re + (4 - c)) / 4 := by
        rw [div_eq_mul_inv]
        simp [Complex.mul_re, Complex.add_re]
        ring
      rw [hnorm, hre] at h
      have hid : (‖w + ((4 - c : ℝ) : ℂ)‖ / 4 - (w.re + (4 - c)) / 4) / 2 =
          (‖w + ((4 - c : ℝ) : ℂ)‖ - (w.re + (4 - c))) / 8 := by ring
      rwa [hid] at h
    have hsub := (h0'.sub h1').sub h2'
    have hlim_eq : (cutSqrt w).im ^ 2 / 4 - 0 -
        (‖w + ((4 - c : ℝ) : ℂ)‖ - (w.re + (4 - c))) / 8 =
        (‖w‖ + (4 - c) - ‖w + ((4 - c : ℝ) : ℂ)‖) / 8 := by
      rw [p53_cutSqrt_neg_im_sq hw]
      ring
    rwa [hlim_eq] at hsub
  have hev_Ioo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (Real.sqrt c) :=
    Ioo_mem_nhdsGT hsc_pos
  have hev_z0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(z0 ε).im :=
    (hz0_im_tend.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (div_pos (cutSqrt_neg_im_pos hw) two_pos))
  have hev_M : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (z0 ε).im ^ 2 - (z1 ε).im ^ 2 - (z2 ε).im ^ 2 :=
    (hM_tend.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hM_lim_pos)
  obtain ⟨ε, hε_Ioo, hε_z0, hε_M⟩ := (hev_Ioo.and (hev_z0.and hev_M)).exists
  have hε_pos : 0 < ε := hε_Ioo.1
  have hε2_lt : ε ^ 2 < c := by
    calc ε ^ 2 < Real.sqrt c ^ 2 := sq_lt_sq' (by linarith [hsc_pos]) hε_Ioo.2
      _ = c := Real.sq_sqrt hc0.le
  have hce_pos : 0 < c - ε ^ 2 := sub_pos.mpr hε2_lt
  have hs_pos : 0 < s ε := Real.sqrt_pos.mpr hce_pos
  have hs_ne : (s ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hs_sq : (s ε : ℂ) ^ 2 = (c : ℂ) - (ε : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hce_pos.le
  have hq_sq : (q ε : ℂ) ^ 2 = 1 - (ε : ℂ) ^ 2 / (c : ℂ) := by
    have hnn : 0 ≤ 1 - ε ^ 2 / c := by
      have : ε ^ 2 / c < 1 := (div_lt_one hc0).mpr hε2_lt
      linarith
    exact_mod_cast Real.sq_sqrt hnn
  have hz2_sq : z2 ε ^ 2 = z0 ε ^ 2 - z1 ε ^ 2 + 1 := complexSqrt_sq (ζ ε)
  have hcw : cutSqrt w ^ 2 = w := cutSqrt_sq hw
  let ξ0 : Fin 4 → ℂ := ![z0 ε, z1 ε, z2 ε, 0]
  let ξ1 : Fin 4 → ℂ := ![-Complex.I * (ε : ℂ), (s ε : ℂ), 0, 0]
  let ξ2 : Fin 4 → ℂ := ![z0 ε, z1 ε, -z2 ε, 0]
  let wCfg : Fin 4 → Fin 4 → ℂ := ![ξ0 + ξ1 + ξ2, ξ1 + ξ2, ξ2, 0]
  have hwCfg_fwd : wCfg ∈ forward_tube_n 4 := by
    intro i hi
    have hy0 : (fun k => -(ξ0 k).im) ∈ forward_light_cone := by
      refine ⟨by simpa [ξ0] using hε_z0, ?_⟩
      rw [minkowskiInner_explicit]
      have h0 : -(ξ0 0).im = -(z0 ε).im := rfl
      have h1 : -(ξ0 1).im = -(z1 ε).im := rfl
      have h2 : -(ξ0 2).im = -(z2 ε).im := rfl
      have h3 : -(ξ0 3).im = 0 := by simp [ξ0]
      rw [h0, h1, h2, h3]
      nlinarith [hε_M]
    have hy2 : (fun k => -(ξ2 k).im) ∈ forward_light_cone := by
      refine ⟨by simpa [ξ2] using hε_z0, ?_⟩
      rw [minkowskiInner_explicit]
      have h0 : -(ξ2 0).im = -(z0 ε).im := rfl
      have h1 : -(ξ2 1).im = -(z1 ε).im := rfl
      have h2 : -(ξ2 2).im = (z2 ε).im := by simp [ξ2]
      have h3 : -(ξ2 3).im = 0 := by simp [ξ2]
      rw [h0, h1, h2, h3]
      nlinarith [hε_M]
    have hy1 : (fun k => -(ξ1 k).im) ∈ forward_light_cone := by
      have h0 : -(ξ1 0).im = ε := by simp [ξ1]
      have h1 : -(ξ1 1).im = 0 := by simp [ξ1]
      have h2 : -(ξ1 2).im = 0 := by simp [ξ1]
      have h3 : -(ξ1 3).im = 0 := by simp [ξ1]
      refine ⟨by change 0 < -(ξ1 0).im; rw [h0]; exact hε_pos, ?_⟩
      rw [minkowskiInner_explicit, h0, h1, h2, h3]
      nlinarith [sq_pos_of_pos hε_pos]
    rcases p53_fin4_cases i with rfl | rfl | rfl | rfl
    · have hdiff : wCfg 0 - wCfg 1 = ξ0 := by ext k; simp [wCfg]
      change (fun k => -((wCfg 0 - wCfg 1) k).im) ∈ forward_light_cone
      rw [hdiff]; exact hy0
    · have hdiff : wCfg 1 - wCfg 2 = ξ1 := by ext k; simp [wCfg]
      change (fun k => -((wCfg 1 - wCfg 2) k).im) ∈ forward_light_cone
      rw [hdiff]; exact hy1
    · have hdiff : wCfg 2 - wCfg 3 = ξ2 := by ext k; simp [wCfg]
      change (fun k => -((wCfg 2 - wCfg 3) k).im) ∈ forward_light_cone
      rw [hdiff]; exact hy2
    · exact absurd hi (by decide)
  have hinv_eq : invariantMap4 wCfg = ![-1, -(c : ℂ), -1, -1, -1, w] := by
    have hz1_mul : z1 ε * (s ε : ℂ) = -Complex.I * (ε : ℂ) * z0 ε - (c : ℂ) / 2 := by
      dsimp [z1]
      rw [div_mul_cancel₀ _ hs_ne]
      push_cast
      ring
    have h2z0 : 2 * z0 ε - Complex.I * (ε : ℂ) = (q ε : ℂ) * cutSqrt w := by
      dsimp [z0]
      push_cast
      ring
    have h2z1 : (s ε : ℂ) * (2 * z1 ε + (s ε : ℂ)) =
        -Complex.I * (ε : ℂ) * ((q ε : ℂ) * cutSqrt w) := by
      calc (s ε : ℂ) * (2 * z1 ε + (s ε : ℂ)) = 2 * (z1 ε * (s ε : ℂ)) + (s ε : ℂ) ^ 2 := by ring
        _ = 2 * (-Complex.I * (ε : ℂ) * z0 ε - (c : ℂ) / 2) +
              ((c : ℂ) - (ε : ℂ) ^ 2) := by rw [hz1_mul, hs_sq]
        _ = -Complex.I * (ε : ℂ) * (2 * z0 ε - Complex.I * (ε : ℂ)) := by
              linear_combination -Complex.I_sq * (ε : ℂ) ^ 2
        _ = -Complex.I * (ε : ℂ) * ((q ε : ℂ) * cutSqrt w) := by rw [h2z0]
    ext j
    rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [invariantMap4_apply_zero, (by ext k; simp [wCfg] : wCfg 0 - wCfg 1 = ξ0),
        complexMinkowskiSq_explicit]
      change z0 ε ^ 2 - z1 ε ^ 2 - z2 ε ^ 2 - 0 ^ 2 = -1
      linear_combination -hz2_sq
    · rw [invariantMap4_apply_one, (by ext k; simp [wCfg] : wCfg 1 - wCfg 2 = ξ1),
        complexMinkowskiSq_explicit]
      change (-Complex.I * (ε : ℂ)) ^ 2 - (s ε : ℂ) ^ 2 - 0 ^ 2 - 0 ^ 2 = -(c : ℂ)
      rw [hs_sq]
      linear_combination (ε : ℂ) ^ 2 * Complex.I_sq
    · rw [invariantMap4_apply_two, (by ext k; simp [wCfg] : wCfg 2 - wCfg 3 = ξ2),
        complexMinkowskiSq_explicit]
      change z0 ε ^ 2 - z1 ε ^ 2 - (-z2 ε) ^ 2 - 0 ^ 2 = -1
      linear_combination -hz2_sq
    · rw [invariantMap4_apply_three, (by ext k; simp [wCfg] : wCfg 0 - wCfg 2 = ξ0 + ξ1),
        complexMinkowskiSq_explicit]
      change (z0 ε + (-Complex.I * (ε : ℂ))) ^ 2 - (z1 ε + (s ε : ℂ)) ^ 2 - (z2 ε + 0) ^ 2 -
          (0 + 0) ^ 2 = -1
      linear_combination -hz2_sq - 2 * hz1_mul - hs_sq + (ε : ℂ) ^ 2 * Complex.I_sq
    · rw [invariantMap4_apply_four, (by ext k; simp [wCfg] : wCfg 1 - wCfg 3 = ξ1 + ξ2),
        complexMinkowskiSq_explicit]
      change (-Complex.I * (ε : ℂ) + z0 ε) ^ 2 - ((s ε : ℂ) + z1 ε) ^ 2 - (0 + -z2 ε) ^ 2 -
          (0 + 0) ^ 2 = -1
      linear_combination -hz2_sq - 2 * hz1_mul - hs_sq + (ε : ℂ) ^ 2 * Complex.I_sq
    · rw [invariantMap4_apply_five, (by ext k; simp [wCfg] : wCfg 0 - wCfg 3 = ξ0 + ξ1 + ξ2),
        complexMinkowskiSq_explicit]
      have h_id : ((ξ0 + ξ1 + ξ2) 0) ^ 2 - ((ξ0 + ξ1 + ξ2) 1) ^ 2 -
          ((ξ0 + ξ1 + ξ2) 2) ^ 2 - ((ξ0 + ξ1 + ξ2) 3) ^ 2 =
          (2 * z0 ε - Complex.I * (ε : ℂ)) ^ 2 - (2 * z1 ε + (s ε : ℂ)) ^ 2 := by
        change (z0 ε + (-Complex.I * (ε : ℂ)) + z0 ε) ^ 2 -
            (z1 ε + (s ε : ℂ) + z1 ε) ^ 2 - (z2 ε + 0 + -z2 ε) ^ 2 - (0 + 0 + 0) ^ 2 = _
        ring
      change ((ξ0 + ξ1 + ξ2) 0) ^ 2 - ((ξ0 + ξ1 + ξ2) 1) ^ 2 -
          ((ξ0 + ξ1 + ξ2) 2) ^ 2 - ((ξ0 + ξ1 + ξ2) 3) ^ 2 = w
      rw [h_id, h2z0]
      have h_sq1 : (2 * z1 ε + (s ε : ℂ)) ^ 2 =
          ((-Complex.I * (ε : ℂ) * ((q ε : ℂ) * cutSqrt w)) ^ 2) / (s ε : ℂ) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hs_ne)]
        calc (2 * z1 ε + (s ε : ℂ)) ^ 2 * (s ε : ℂ) ^ 2
            = ((s ε : ℂ) * (2 * z1 ε + (s ε : ℂ))) ^ 2 := by ring
          _ = (-Complex.I * (ε : ℂ) * ((q ε : ℂ) * cutSqrt w)) ^ 2 := by rw [h2z1]
      have h_ce_ne : (c : ℂ) - (ε : ℂ) ^ 2 ≠ 0 := by
        rw [← hs_sq]; exact pow_ne_zero 2 hs_ne
      rw [h_sq1, hs_sq]
      calc (((q ε : ℂ) * cutSqrt w) ^ 2 -
              (-Complex.I * (ε : ℂ) * ((q ε : ℂ) * cutSqrt w)) ^ 2 / ((c : ℂ) - (ε : ℂ) ^ 2))
          = (q ε : ℂ) ^ 2 * cutSqrt w ^ 2 *
              (1 - Complex.I ^ 2 * (ε : ℂ) ^ 2 / ((c : ℂ) - (ε : ℂ) ^ 2)) := by ring
        _ = (1 - (ε : ℂ) ^ 2 / (c : ℂ)) * w *
              (1 + (ε : ℂ) ^ 2 / ((c : ℂ) - (ε : ℂ) ^ 2)) := by
              rw [hq_sq, hcw, Complex.I_sq]; ring
        _ = w := by
              field_simp [hc_ne, h_ce_ne]
              ring
  rw [invariantExtendedTube4_eq_image_forward_tube]
  exact ⟨wCfg, hwCfg_fwd, hinv_eq⟩

theorem branch6_cross_mem_invariantExtendedTubeBranch4 {w₃ : ℂ} (hw₃ : w₃ ∉ nonnegRealRay)
    {c : ℝ} (hc0 : 0 < c) (hc4 : c < 4) :
    ![-1, -1, -1, w₃, -(c : ℂ), -1] ∈ invariantExtendedTubeBranch4 6 := by
  have h_eq : permInv4 (permChainFour 6) ![-1, -1, -1, w₃, -(c : ℂ), -1] =
      ![-1, -(c : ℂ), -1, -1, -1, w₃] := by
    ext j; fin_cases j <;> rfl
  change permInv4 (permChainFour 6) ![-1, -1, -1, w₃, -(c : ℂ), -1] ∈ invariantExtendedTube4
  rw [h_eq]
  exact p53_cross_base_mem_invariantExtendedTube4 hw₃ hc0 hc4

theorem branch2_cross_mem_invariantExtendedTubeBranch4 {w₄ : ℂ} (hw₄ : w₄ ∉ nonnegRealRay)
    {c : ℝ} (hc0 : 0 < c) (hc4 : c < 4) :
    ![-1, -1, -1, -(c : ℂ), w₄, -1] ∈ invariantExtendedTubeBranch4 2 := by
  have h_eq : permInv4 (permChainFour 2) ![-1, -1, -1, -(c : ℂ), w₄, -1] =
      ![-1, -(c : ℂ), -1, -1, -1, w₄] := by
    ext j; fin_cases j <;> rfl
  change permInv4 (permChainFour 2) ![-1, -1, -1, -(c : ℂ), w₄, -1] ∈ invariantExtendedTube4
  rw [h_eq]
  exact p53_cross_base_mem_invariantExtendedTube4 hw₄ hc0 hc4

lemma invariantExtendedTube4_pos_smul {r : ℝ} (hr : 0 < r) {W : Fin 6 → ℂ}
    (hW : W ∈ invariantExtendedTube4) : ((r : ℂ) • W) ∈ invariantExtendedTube4 := by
  rw [invariantExtendedTube4_eq_image_forward_tube] at hW ⊢
  rcases hW with ⟨z, hz, rfl⟩
  let s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr
  refine ⟨(s : ℂ) • z, fun i hi => ?_, ?_⟩
  · have hsub : ((s : ℂ) • z) i - ((s : ℂ) • z) ⟨i.val + 1, hi⟩ =
        (s : ℂ) • (z i - z ⟨i.val + 1, hi⟩) := by
      ext μ; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have him : (fun k => -(((s : ℂ) • z) i - ((s : ℂ) • z) ⟨i.val + 1, hi⟩) k |>.im) =
        s • fun k => -((z i - z ⟨i.val + 1, hi⟩) k).im := by
      ext k
      rw [hsub]
      simp [Pi.smul_apply, smul_eq_mul, Complex.mul_im]
      ring
    change (fun k => -(((s : ℂ) • z) i - ((s : ℂ) • z) ⟨i.val + 1, hi⟩) k |>.im) ∈
      forward_light_cone
    rw [him]
    exact forward_light_cone_smul_pos hs_pos (hz i hi)
  · ext k
    have hs2 : (s : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
    rcases p53_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [invariantMap4_apply_zero, invariantMap4_apply_one, invariantMap4_apply_two,
        invariantMap4_apply_three, invariantMap4_apply_four, invariantMap4_apply_five,
        Pi.smul_apply, smul_eq_mul]
      rw [← smul_sub, complexMinkowskiSq_smul, hs2]

lemma invariantPermutedTube4_pos_smul {r : ℝ} (hr : 0 < r) {W : Fin 6 → ℂ}
    (hW : W ∈ invariantPermutedTube4) : ((r : ℂ) • W) ∈ invariantPermutedTube4 := by
  rw [invariantPermutedTube4_eq_union_twelve_branches] at hW ⊢
  rcases Set.mem_iUnion.mp hW with ⟨k, hk⟩
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  change permInv4 (permChainFour k) ((r : ℂ) • W) ∈ invariantExtendedTube4
  have hperm : permInv4 (permChainFour k) ((r : ℂ) • W) =
      (r : ℂ) • permInv4 (permChainFour k) W := by
    ext j; rfl
  rw [hperm]
  exact invariantExtendedTube4_pos_smul hr hk

def jeMap (z : ℂ) : ℂ :=
  -((13 / 10 : ℝ) : ℂ) * Complex.exp (Complex.cos z)

def psiMap4 (ε : ℝ) (Z : Fin 6 → ℂ) : Fin 6 → ℂ :=
  Complex.exp (Z 0) • ![
    (-1 : ℂ),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 1) - 1),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 2) - 1),
    jeMap (Z 3),
    jeMap (Z 4),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 5) - 1)]

lemma differentiable_psiMap4 (ε : ℝ) : Differentiable ℂ (psiMap4 ε) := by
  refine (Complex.differentiable_exp.comp (differentiable_apply 0)).smul ?_
  refine differentiable_pi.mpr fun k => ?_
  have h_e : ∀ j : Fin 6, Differentiable ℂ fun Z : Fin 6 → ℂ =>
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z j) - 1) := fun j =>
    (differentiable_const (-1 : ℂ)).add (differentiable_const (ε : ℂ) |>.mul
      ((Complex.differentiable_exp.comp
        ((differentiable_const Complex.I).mul (differentiable_apply j))).sub
        (differentiable_const 1)))
  have h_je : ∀ j : Fin 6, Differentiable ℂ fun Z : Fin 6 → ℂ => jeMap (Z j) := fun j =>
    (differentiable_const (-((13 / 10 : ℝ) : ℂ))).mul
      (Complex.differentiable_exp.comp (Complex.differentiable_cos.comp (differentiable_apply j)))
  fin_cases k
  · exact differentiable_const (-1 : ℂ)
  · exact h_e 1
  · exact h_e 2
  · exact h_je 3
  · exact h_je 4
  · exact h_e 5

private lemma p53_jeMap_real_mem_Ioo (x : ℝ) :
    jeMap (x : ℂ) = ((-(13 / 10 * Real.exp (Real.cos x)) : ℝ) : ℂ) ∧
      0 < 13 / 10 * Real.exp (Real.cos x) ∧ 13 / 10 * Real.exp (Real.cos x) < 4 := by
  refine ⟨?_, mul_pos (by norm_num) (Real.exp_pos _), ?_⟩
  · dsimp [jeMap]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_exp]
    push_cast
    ring
  · have h_le : Real.exp (Real.cos x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (Real.cos_le_one x)
    have h_e : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith

private lemma p53_exp_nine_fifths_lt : Real.exp (9 / 5 : ℝ) < 61 / 10 := by
  have h5 : Real.exp (9 / 5 : ℝ) ^ 5 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h1 : Real.exp 1 ^ 9 < (2.7183 : ℝ) ^ 9 :=
    pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le (by norm_num)
  have hpow : Real.exp (9 / 5 : ℝ) ^ 5 < (61 / 10 : ℝ) ^ 5 := by
    calc Real.exp (9 / 5 : ℝ) ^ 5 = Real.exp 1 ^ 9 := h5
      _ < (2.7183 : ℝ) ^ 9 := h1
      _ < (61 / 10 : ℝ) ^ 5 := by norm_num
  exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow

private lemma p53_cos_ofReal_add_ofReal_mul_I (x y : ℝ) :
    Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.cos x * Real.cosh y : ℝ) : ℂ) -
        ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I := by
  rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  push_cast
  ring

private lemma p53_jeMap_strip_notMem_nonnegRealRay {z : ℂ} (hz : |z.im| ≤ 9 / 5) :
    jeMap z ∉ nonnegRealRay := by
  intro ⟨him, hre⟩
  have hzim : |z.im| ≤ 9 / 5 := hz
  have hz_abs : z.im ≤ 9 / 5 ∧ -(9 / 5) ≤ z.im := ⟨(abs_le.mp hzim).2, (abs_le.mp hzim).1⟩
  have hexp1 : Real.exp z.im < 61 / 10 :=
    (Real.exp_le_exp.mpr hz_abs.1).trans_lt p53_exp_nine_fifths_lt
  have hexp2 : Real.exp (-z.im) < 61 / 10 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt p53_exp_nine_fifths_lt
  have hsinh_abs : |Real.sinh z.im| < 61 / 20 := by
    rw [Real.sinh_eq]
    have hdiff_lt : |Real.exp z.im - Real.exp (-z.im)| < 61 / 10 :=
      abs_lt.mpr ⟨by linarith [Real.exp_pos z.im], by linarith [Real.exp_pos (-z.im)]⟩
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcos_im : (Complex.cos z).im = -Real.sin z.re * Real.sinh z.im := by
    conv_lhs => rw [← Complex.re_add_im z, p53_cos_ofReal_add_ofReal_mul_I]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hcos_im_abs : |(Complex.cos z).im| < Real.pi := by
    rw [hcos_im, abs_mul, abs_neg]
    have h1 : |Real.sin z.re| * |Real.sinh z.im| ≤ 1 * |Real.sinh z.im| :=
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one z.re) (abs_nonneg _)
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    linarith
  have hj_im : (jeMap z).im =
      -(13 / 10) * Real.exp (Complex.cos z).re * Real.sin (Complex.cos z).im := by
    dsimp [jeMap]
    rw [Complex.mul_im, Complex.neg_re, Complex.neg_im]
    have hc_im : ((13 / 10 : ℝ) : ℂ).im = 0 := Complex.ofReal_im _
    have hc_re : ((13 / 10 : ℝ) : ℂ).re = 13 / 10 := Complex.ofReal_re _
    rw [hc_im, hc_re, Complex.exp_re, Complex.exp_im]
    ring
  have hsin0 : Real.sin (Complex.cos z).im = 0 := by
    rw [hj_im] at him
    rcases mul_eq_zero.mp him with h1 | h2
    · exfalso
      have h_ne : -(13 / 10 : ℝ) * Real.exp (Complex.cos z).re ≠ 0 := by positivity
      exact h_ne h1
    · exact h2
  have him0 : (Complex.cos z).im = 0 := by
    rcases p53_sin_eq_zero_of_abs_lt_two_pi (by linarith [Real.pi_pos]) hsin0 with h | h | h
    · exfalso; linarith [abs_lt.mp hcos_im_abs]
    · exact h
    · exfalso; linarith [abs_lt.mp hcos_im_abs]
  have hj_re : (jeMap z).re = -(13 / 10) * Real.exp (Complex.cos z).re := by
    dsimp [jeMap]
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_re, Complex.exp_im, him0, Real.cos_zero, Real.sin_zero]
    ring
  rw [hj_re] at hre
  have hneg : -(13 / 10 : ℝ) * Real.exp (Complex.cos z).re < 0 := by
    nlinarith [Real.exp_pos (Complex.cos z).re]
  linarith

def p53_box6 (b0 b1 b2 b3 b4 b5 : ℝ) : Set (Fin 6 → ℝ) :=
  { y | |y 0| < b0 ∧ |y 1| < b1 ∧ |y 2| < b2 ∧ |y 3| < b3 ∧ |y 4| < b4 ∧ |y 5| < b5 }

lemma p53_isOpen_box6 (b0 b1 b2 b3 b4 b5 : ℝ) : IsOpen (p53_box6 b0 b1 b2 b3 b4 b5) := by
  have h0 : IsOpen { y : Fin 6 → ℝ | |y 0| < b0 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 0)) continuous_const
  have h1 : IsOpen { y : Fin 6 → ℝ | |y 1| < b1 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const
  have h2 : IsOpen { y : Fin 6 → ℝ | |y 2| < b2 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const
  have h3 : IsOpen { y : Fin 6 → ℝ | |y 3| < b3 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 3)) continuous_const
  have h4 : IsOpen { y : Fin 6 → ℝ | |y 4| < b4 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 4)) continuous_const
  have h5 : IsOpen { y : Fin 6 → ℝ | |y 5| < b5 } :=
    isOpen_lt (continuous_abs.comp (continuous_apply 5)) continuous_const
  have heq : p53_box6 b0 b1 b2 b3 b4 b5 =
      { y | |y 0| < b0 } ∩ ({ y | |y 1| < b1 } ∩ ({ y | |y 2| < b2 } ∩
        ({ y | |y 3| < b3 } ∩ ({ y | |y 4| < b4 } ∩ { y | |y 5| < b5 })))) := by
    ext y; rfl
  rw [heq]
  exact h0.inter (h1.inter (h2.inter (h3.inter (h4.inter h5))))

private lemma p53_convex_box6 (b0 b1 b2 b3 b4 b5 : ℝ) :
    Convex ℝ (p53_box6 b0 b1 b2 b3 b4 b5) := by
  have h_one : ∀ (j : Fin 6) (bj : ℝ) {u v : Fin 6 → ℝ} {s t : ℝ},
      |u j| < bj → |v j| < bj → 0 ≤ s → 0 ≤ t → s + t = 1 →
      |(s • u + t • v) j| < bj := by
    intro j bj u v s t hu hv hs ht hst
    have htri : |s * u j + t * v j| ≤ s * |u j| + t * |v j| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
    have hlt : s * |u j| + t * |v j| < bj := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have ht1 : t = 1 := by linarith
        subst ht1; linarith
      · have h1 : s * |u j| < s * bj := mul_lt_mul_of_pos_left hu hs_pos
        have h2 : t * |v j| ≤ t * bj := mul_le_mul_of_nonneg_left hv.le ht
        have hst_bj : s * bj + t * bj = bj := by rw [← add_mul, hst, one_mul]
        linarith
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using htri.trans_lt hlt
  intro u hu v hv s t hs ht hst
  exact ⟨h_one 0 b0 hu.1 hv.1 hs ht hst, h_one 1 b1 hu.2.1 hv.2.1 hs ht hst,
    h_one 2 b2 hu.2.2.1 hv.2.2.1 hs ht hst, h_one 3 b3 hu.2.2.2.1 hv.2.2.2.1 hs ht hst,
    h_one 4 b4 hu.2.2.2.2.1 hv.2.2.2.2.1 hs ht hst, h_one 5 b5 hu.2.2.2.2.2 hv.2.2.2.2.2 hs ht hst⟩

private lemma p53_zero_mem_box6 {b0 b1 b2 b3 b4 b5 : ℝ}
    (h0 : 0 < b0) (h1 : 0 < b1) (h2 : 0 < b2) (h3 : 0 < b3) (h4 : 0 < b4) (h5 : 0 < b5) :
    (0 : Fin 6 → ℝ) ∈ p53_box6 b0 b1 b2 b3 b4 b5 := by
  simp [p53_box6, h0, h1, h2, h3, h4, h5]

lemma p53_compact_coord_ball {S O : Set (Fin 6 → ℂ)}
    (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ S, ∀ W : Fin 6 → ℂ, (∀ j : Fin 6, ‖W j - p j‖ < ρ) → W ∈ O := by
  by_cases hSne : S.Nonempty
  · have h_ex : ∀ p : Fin 6 → ℂ, p ∈ S →
        ∃ r : ℝ, 0 < r ∧ Metric.ball p (2 * r) ⊆ O := fun p hp => by
      obtain ⟨R, hR, hRb⟩ := Metric.isOpen_iff.mp hO p (hSO hp)
      refine ⟨R / 2, half_pos hR, fun W hW => hRb ?_⟩
      rw [Metric.mem_ball] at hW ⊢
      linarith
    choose r hr_pos hr_ball using fun (p : S) => h_ex p.1 p.2
    have hcov : S ⊆ ⋃ p : S, Metric.ball p.1 (r p) := fun p hp =>
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hr_pos ⟨p, hp⟩)⟩
    obtain ⟨T, hT⟩ := hS.elim_finite_subcover (fun p : S => Metric.ball p.1 (r p))
      (fun p => Metric.isOpen_ball) hcov
    have hT_ne : T.Nonempty := by
      rcases hSne with ⟨p₀, hp₀⟩
      have hm := hT hp₀
      simp only [Set.mem_iUnion, exists_prop] at hm
      rcases hm with ⟨p, hpT, _⟩
      exact ⟨p, hpT⟩
    let ρ : ℝ := T.inf' hT_ne r
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hT_ne).mpr fun p _ => hr_pos p
    refine ⟨ρ, hρ_pos, fun p hp W hW => ?_⟩
    have hm := hT hp
    simp only [Set.mem_iUnion, exists_prop] at hm
    rcases hm with ⟨q, hqT, hqp⟩
    have hdist_Wp : dist W p < ρ :=
      (dist_pi_lt_iff hρ_pos).mpr fun j => by rw [Complex.dist_eq]; exact hW j
    have hρ_le : ρ ≤ r q := Finset.inf'_le r hqT
    have hqp' : dist p q.1 < r q := Metric.mem_ball.mp hqp
    have hdist_Wq : dist W q.1 < 2 * r q := by
      linarith [dist_triangle W p q.1]
    exact hr_ball q (Metric.mem_ball.mpr hdist_Wq)
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    exact ⟨1, one_pos, fun _ hp => False.elim hp⟩

private lemma p53_jeMap_add_two_pi_int (x y : ℝ) (n : ℤ) :
    jeMap (((x + (2 * Real.pi) * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      jeMap ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have heq : (((x + (2 * Real.pi) * (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      ((x : ℂ) + (y : ℂ) * Complex.I) + (n : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  simp only [jeMap, heq, Complex.cos_add_int_mul_two_pi]

private lemma p53_exists_jeMap_pert {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 5 ∧
      ∀ x y : ℝ, |y| < δ → ‖jeMap ((x : ℂ) + (y : ℂ) * Complex.I) - jeMap (x : ℂ)‖ < ρ := by
  have hc0 : ContinuousAt Complex.exp 0 := Complex.continuous_exp.continuousAt
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.tendsto_nhds_nhds.mp hc0 (ρ / 4) (by positivity)
  let g : ℝ → ℝ := fun y => |Real.cosh y - 1| + |Real.sinh y|
  have hg_cont : ContinuousAt g 0 :=
    ((Real.continuous_cosh.sub continuous_const).abs.add
      Real.continuous_sinh.abs).continuousAt
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp hg_cont η hη_pos
  let δ : ℝ := min δ₁ (1 / 6)
  refine ⟨δ, lt_min hδ₁_pos (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun x y hy => ?_⟩
  have hy_d1 : dist y 0 < δ₁ := by
    simpa [Real.dist_eq] using hy.trans_le (min_le_left _ _)
  have hg_lt : g y < η := by
    have hdist := hδ₁ hy_d1
    rw [Real.dist_eq, hg0, sub_zero,
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hdist
    exact hdist
  let w₁ : ℂ := Complex.cos (x : ℂ)
  let w₂ : ℂ := Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I) - Complex.cos (x : ℂ)
  have hw₂_eq : w₂ = ((Real.cos x * (Real.cosh y - 1) : ℝ) : ℂ) -
      ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I := by
    dsimp [w₂]
    rw [p53_cos_ofReal_add_ofReal_mul_I, ← Complex.ofReal_cos]
    push_cast
    ring
  have hw₂_norm : ‖w₂‖ < η := by
    have htri : ‖((Real.cos x * (Real.cosh y - 1) : ℝ) : ℂ) -
        ((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I‖ ≤
        ‖((Real.cos x * (Real.cosh y - 1) : ℝ) : ℂ)‖ +
        ‖((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
    have h1 : ‖((Real.cos x * (Real.cosh y - 1) : ℝ) : ℂ)‖ ≤ |Real.cosh y - 1| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x)
    have h2 : ‖((Real.sin x * Real.sinh y : ℝ) : ℂ) * Complex.I‖ ≤ |Real.sinh y| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one x)
    have hsum : ‖w₂‖ ≤ g y := by
      rw [hw₂_eq]
      exact htri.trans (add_le_add h1 h2)
    exact hsum.trans_lt hg_lt
  have hexp_w₂ : ‖Complex.exp w₂ - 1‖ < ρ / 4 := by
    have := hη_ball (by simpa [dist_zero_right] using hw₂_norm)
    simpa [Complex.exp_zero, dist_eq_norm] using this
  have hcos_eq : Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I) = w₁ + w₂ := by
    dsimp [w₁, w₂]; ring
  have hdiff_eq : jeMap ((x : ℂ) + (y : ℂ) * Complex.I) - jeMap (x : ℂ) =
      -((13 / 10 : ℝ) : ℂ) * Complex.exp w₁ * (Complex.exp w₂ - 1) := by
    dsimp [jeMap]
    rw [hcos_eq, Complex.exp_add]
    dsimp [w₁]
    ring
  have hw₁_norm : ‖Complex.exp w₁‖ ≤ 2.7183 := by
    dsimp [w₁]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : Real.exp (Real.cos x) ≤ Real.exp 1 := Real.exp_le_exp.mpr (Real.cos_le_one x)
    exact hle.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  rw [hdiff_eq, norm_mul, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 10)]
  have hbound : 13 / 10 * ‖Complex.exp w₁‖ * ‖Complex.exp w₂ - 1‖ <
      13 / 10 * 2.7183 * (ρ / 4) := by
    have hmul : 13 / 10 * ‖Complex.exp w₁‖ ≤ 13 / 10 * 2.7183 := by linarith
    calc 13 / 10 * ‖Complex.exp w₁‖ * ‖Complex.exp w₂ - 1‖
        ≤ 13 / 10 * 2.7183 * ‖Complex.exp w₂ - 1‖ :=
          mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
      _ < 13 / 10 * 2.7183 * (ρ / 4) :=
          mul_lt_mul_of_pos_left hexp_w₂ (by norm_num)
  linarith

private lemma p53_jeMap_strip_norm {x y : ℝ} (hy : |y| ≤ 9 / 5) :
    ‖jeMap ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 3000 := by
  have hxy := abs_le.mp hy
  have hexp1 : Real.exp y < 61 / 10 :=
    (Real.exp_le_exp.mpr hxy.2).trans_lt p53_exp_nine_fifths_lt
  have hexp2 : Real.exp (-y) < 61 / 10 :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt p53_exp_nine_fifths_lt
  have hcosh_lt : Real.cosh y < 7 := by rw [Real.cosh_eq]; linarith
  have hcos_re : (Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)).re = Real.cos x * Real.cosh y := by
    rw [p53_cos_ofReal_add_ofReal_mul_I]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hre_le7 : (Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)).re ≤ 7 := by
    rw [hcos_re]
    calc Real.cos x * Real.cosh y ≤ 1 * Real.cosh y :=
          mul_le_mul_of_nonneg_right (Real.cos_le_one x) (Real.cosh_pos y).le
      _ ≤ 7 := by linarith
  have hexp7 : Real.exp 7 < (3 : ℝ) ^ 7 := by
    have h7 : (7 : ℝ) = (7 : ℕ) * 1 := by norm_num
    rw [h7, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le
      (by norm_num)
  dsimp [jeMap]
  rw [norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 10), Complex.norm_exp]
  have hle : Real.exp (Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)).re ≤ Real.exp 7 :=
    Real.exp_le_exp.mpr hre_le7
  nlinarith

private lemma p53_mod_two_pi_Icc (x : ℝ) :
    ∃ x' : ℝ, ∃ n : ℤ, x' ∈ Set.Icc 0 (2 * Real.pi) ∧ x = x' + (2 * Real.pi) * (n : ℝ) := by
  let n : ℤ := ⌊x / (2 * Real.pi)⌋
  let x' : ℝ := x - (2 * Real.pi) * (n : ℝ)
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hn1 : (n : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
  have hn2 : x / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hx'1 : 0 ≤ x' := by
    have := (le_div_iff₀ hpi2).mp hn1
    dsimp [x']; linarith
  have hx'2 : x' ≤ 2 * Real.pi := by
    have := (div_lt_iff₀ hpi2).mp hn2
    dsimp [x']; linarith
  exact ⟨x', n, ⟨hx'1, hx'2⟩, by dsimp [x']; ring⟩

private lemma p53_psiMap4_pert_box {ρ ε₀ ε : ℝ} (hρ_pos : 0 < ρ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ ρ / 16)
    (hexp_close : ∀ y : ℝ, |y| < ε₀ → ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ < ρ / 12000)
    (Z p₀ : Fin 6 → ℂ)
    (hy0 : |(Z 0).im| < ε₀) (hy1 : |(Z 1).im| < 1) (hy2 : |(Z 2).im| < 1) (hy5 : |(Z 5).im| < 1)
    (hp0 : p₀ 0 = -1) (hp1 : p₀ 1 = -1) (hp2 : p₀ 2 = -1) (hp5 : p₀ 5 = -1)
    (h3b : ‖p₀ 3‖ ≤ 3000) (h4b : ‖p₀ 4‖ ≤ 3000)
    (h3d : ‖jeMap (Z 3) - p₀ 3‖ < ρ / 2) (h4d : ‖jeMap (Z 4) - p₀ 4‖ < ρ / 2) (j : Fin 6) :
    ‖(Complex.exp (((Z 0).im : ℂ) * Complex.I) • ![
      (-1 : ℂ),
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 1) - 1),
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 2) - 1),
      jeMap (Z 3), jeMap (Z 4),
      -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 5) - 1)]) j - p₀ j‖ < ρ := by
  let u : ℂ := Complex.exp (((Z 0).im : ℂ) * Complex.I)
  let q : Fin 6 → ℂ := ![
    (-1 : ℂ),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 1) - 1),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 2) - 1),
    jeMap (Z 3), jeMap (Z 4),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 5) - 1)]
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu_sub : ‖u - 1‖ < ρ / 12000 := hexp_close (Z 0).im hy0
  have hp_le : ‖p₀ j‖ ≤ 3000 := by
    rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hp0]; norm_num
    · rw [hp1]; norm_num
    · rw [hp2]; norm_num
    · exact h3b
    · exact h4b
    · rw [hp5]; norm_num
  have h_e_bound : ∀ k : Fin 6, |(Z k).im| < 1 →
      ‖(-1 + (ε : ℂ) * (Complex.exp (Complex.I * Z k) - 1)) - (-1)‖ < ρ / 2 := by
    intro k hk
    have he_norm : ‖Complex.exp (Complex.I * Z k) - 1‖ ≤ 4 := by
      have h1 : ‖Complex.exp (Complex.I * Z k)‖ = Real.exp (-(Z k).im) := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re]
      have hlt1 : Real.exp (-(Z k).im) ≤ 3 := by
        have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
        linarith [Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hk).1] : -(Z k).im ≤ 1)]
      calc ‖Complex.exp (Complex.I * Z k) - 1‖ ≤ ‖Complex.exp (Complex.I * Z k)‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ ≤ 3 + 1 := by rw [h1, norm_one]; linarith
        _ = 4 := by norm_num
    calc ‖(-1 + (ε : ℂ) * (Complex.exp (Complex.I * Z k) - 1)) - (-1)‖
        = ‖(ε : ℂ) * (Complex.exp (Complex.I * Z k) - 1)‖ := by ring_nf
      _ = ε * ‖Complex.exp (Complex.I * Z k) - 1‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      _ ≤ ε * 4 := mul_le_mul_of_nonneg_left he_norm hε_pos.le
      _ ≤ (ρ / 16) * 4 := by linarith
      _ < ρ / 2 := by linarith
  have hq_diff : ‖q j - p₀ j‖ < ρ / 2 := by
    rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp [q]; rw [hp0]; simpa using div_pos hρ_pos two_pos
    · dsimp [q]; rw [hp1]; exact h_e_bound 1 hy1
    · dsimp [q]; rw [hp2]; exact h_e_bound 2 hy2
    · exact h3d
    · exact h4d
    · dsimp [q]; rw [hp5]; exact h_e_bound 5 hy5
  have hid : (u • q) j - p₀ j = (u - 1) * p₀ j + u * (q j - p₀ j) := by
    change u * q j - p₀ j = (u - 1) * p₀ j + u * (q j - p₀ j)
    ring
  rw [hid]
  have h1 : ‖(u - 1) * p₀ j‖ < ρ / 4 := by
    rw [norm_mul]
    calc ‖u - 1‖ * ‖p₀ j‖ ≤ ‖u - 1‖ * 3000 := mul_le_mul_of_nonneg_left hp_le (norm_nonneg _)
      _ < (ρ / 12000) * 3000 := by linarith
      _ = ρ / 4 := by ring
  have h2 : ‖u * (q j - p₀ j)‖ < ρ / 2 := by
    rw [norm_mul, hu_norm, one_mul]
    exact hq_diff
  calc ‖(u - 1) * p₀ j + u * (q j - p₀ j)‖ ≤ ‖(u - 1) * p₀ j‖ + ‖u * (q j - p₀ j)‖ :=
        norm_add_le _ _
    _ < ρ / 4 + ρ / 2 := add_lt_add h1 h2
    _ < ρ := by linarith

private def p53_crossF1 (t : ℝ × ℝ × ℝ) : Fin 6 → ℂ :=
  ![-1, -1, -1, jeMap ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I), -(t.2.2 : ℂ), -1]

private def p53_crossF2 (t : ℝ × ℝ × ℝ) : Fin 6 → ℂ :=
  ![-1, -1, -1, -(t.2.2 : ℂ), jeMap ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I), -1]

private lemma p53_continuous_jeMid :
    Continuous fun t : ℝ × ℝ × ℝ => jeMap ((t.1 : ℂ) + (t.2.1 : ℂ) * Complex.I) := by
  have h1 : Continuous fun t : ℝ × ℝ × ℝ => (t.1 : ℂ) :=
    Complex.continuous_ofReal.comp continuous_fst
  have h2 : Continuous fun t : ℝ × ℝ × ℝ => (t.2.1 : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul continuous_const
  dsimp [jeMap]
  exact continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_cos.comp (h1.add h2)))

private lemma p53_continuous_crossF1 : Continuous p53_crossF1 := by
  have h_end : Continuous fun t : ℝ × ℝ × ℝ => -(t.2.2 : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).neg
  refine continuous_pi fun j => ?_
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact p53_continuous_jeMid
  · exact h_end
  · exact continuous_const

private lemma p53_continuous_crossF2 : Continuous p53_crossF2 := by
  have h_end : Continuous fun t : ℝ × ℝ × ℝ => -(t.2.2 : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).neg
  refine continuous_pi fun j => ?_
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact h_end
  · exact p53_continuous_jeMid
  · exact continuous_const

private lemma p53_crossF1_subset_branch6 :
    p53_crossF1 '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-(9 / 5)) (9 / 5) ×ˢ
        Set.Icc (13 / 10 * Real.exp (-1)) (13 / 10 * Real.exp 1)) ⊆
      invariantExtendedTubeBranch4 6 := by
  have ha₄_pos : 0 < 13 / 10 * Real.exp (-1) := mul_pos (by norm_num) (Real.exp_pos _)
  have hb₄_lt : 13 / 10 * Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 2.7183)
    linarith
  rintro _ ⟨⟨x₃, y₃, c⟩, ⟨_, hy₃, hc⟩, rfl⟩
  have hy₃_abs : |(↑x₃ + ↑y₃ * Complex.I).im| ≤ 9 / 5 := by
    simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using abs_le.mpr hy₃
  exact branch6_cross_mem_invariantExtendedTubeBranch4
    (p53_jeMap_strip_notMem_nonnegRealRay hy₃_abs)
    (ha₄_pos.trans_le hc.1) (hc.2.trans_lt hb₄_lt)

private lemma p53_crossF2_subset_branch2 :
    p53_crossF2 '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-(9 / 5)) (9 / 5) ×ˢ
        Set.Icc (13 / 10 * Real.exp (-1)) (13 / 10 * Real.exp 1)) ⊆
      invariantExtendedTubeBranch4 2 := by
  have ha₄_pos : 0 < 13 / 10 * Real.exp (-1) := mul_pos (by norm_num) (Real.exp_pos _)
  have hb₄_lt : 13 / 10 * Real.exp 1 < 4 := by
    have := Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 2.7183)
    linarith
  rintro _ ⟨⟨x₄, y₄, c⟩, ⟨_, hy₄, hc⟩, rfl⟩
  have hy₄_abs : |(↑x₄ + ↑y₄ * Complex.I).im| ≤ 9 / 5 := by
    simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im] using abs_le.mpr hy₄
  exact branch2_cross_mem_invariantExtendedTubeBranch4
    (p53_jeMap_strip_notMem_nonnegRealRay hy₄_abs)
    (ha₄_pos.trans_le hc.1) (hc.2.trans_lt hb₄_lt)

private lemma p53_cross_ball_radii :
    ∃ (ρ₁ ρ₂ : ℝ), 0 < ρ₁ ∧ 0 < ρ₂ ∧
      (∀ p ∈ p53_crossF1 '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-(9 / 5)) (9 / 5) ×ˢ
          Set.Icc (13 / 10 * Real.exp (-1)) (13 / 10 * Real.exp 1)),
        ∀ W : Fin 6 → ℂ, (∀ j : Fin 6, ‖W j - p j‖ < ρ₁) →
          W ∈ invariantExtendedTubeBranch4 6) ∧
      (∀ p ∈ p53_crossF2 '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-(9 / 5)) (9 / 5) ×ˢ
          Set.Icc (13 / 10 * Real.exp (-1)) (13 / 10 * Real.exp 1)),
        ∀ W : Fin 6 → ℂ, (∀ j : Fin 6, ‖W j - p j‖ < ρ₂) →
          W ∈ invariantExtendedTubeBranch4 2) := by
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-(9 / 5)) (9 / 5) ×ˢ
    Set.Icc (13 / 10 * Real.exp (-1)) (13 / 10 * Real.exp 1)
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hO6 : IsOpen (invariantExtendedTubeBranch4 6) :=
    isOpen_invariantExtendedTube4.preimage (continuous_permInv4 (permChainFour 6))
  have hO2 : IsOpen (invariantExtendedTubeBranch4 2) :=
    isOpen_invariantExtendedTube4.preimage (continuous_permInv4 (permChainFour 2))
  obtain ⟨ρ₁, hρ₁_pos, hball₁⟩ :=
    p53_compact_coord_ball (hK_cpt.image p53_continuous_crossF1) hO6 p53_crossF1_subset_branch6
  obtain ⟨ρ₂, hρ₂_pos, hball₂⟩ :=
    p53_compact_coord_ball (hK_cpt.image p53_continuous_crossF2) hO2 p53_crossF2_subset_branch2
  exact ⟨ρ₁, ρ₂, hρ₁_pos, hρ₂_pos, hball₁, hball₂⟩

lemma p53_exists_psiMap4_tube_params :
    ∃ ε₀ ε δ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < ε ∧ ε < 1 / 4 ∧ 0 < δ ∧ δ < 1 / 5 ∧
      psiMap4 ε '' TubeDomain (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1) ⊆
        invariantPermutedTube4 := by
  let a₄ : ℝ := 13 / 10 * Real.exp (-1)
  let b₄ : ℝ := 13 / 10 * Real.exp 1
  have ha₄_pos : 0 < a₄ := mul_pos (by norm_num) (Real.exp_pos _)
  have hb₄_lt : b₄ < 4 := by
    have := Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 2.7183)
    dsimp [b₄]; linarith
  obtain ⟨ρ₁, ρ₂, hρ₁_pos, hρ₂_pos, hball₁, hball₂⟩ := p53_cross_ball_radii
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  have hc_expI : ContinuousAt (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) 0 :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  obtain ⟨ε₀', hε₀'_pos, hε₀'_ball⟩ :=
    Metric.tendsto_nhds_nhds.mp hc_expI (ρ / 12000) (by positivity)
  let ε₀ : ℝ := min ε₀' (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε₀'_pos (by norm_num)
  have hε₀_lt : ε₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ε : ℝ := min (1 / 5) (ρ / 16)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_pert⟩ := p53_exists_jeMap_pert (div_pos hρ_pos two_pos)
  refine ⟨ε₀, ε, δ, hε₀_pos, hε₀_lt, hε_pos, hε_lt, hδ_pos, hδ_lt, ?_⟩
  have hexp_close : ∀ y : ℝ, |y| < ε₀ → ‖Complex.exp ((y : ℂ) * Complex.I) - 1‖ < ρ / 12000 := by
    intro y hy
    have hdist : dist y 0 < ε₀' := by
      simpa [Real.dist_eq] using hy.trans_le (min_le_left _ _)
    simpa [dist_eq_norm] using hε₀'_ball hdist
  have hc_mem : ∀ x : ℝ, (13 / 10 * Real.exp (Real.cos x)) ∈ Set.Icc a₄ b₄ := fun x =>
    ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Real.neg_one_le_cos x)) (by norm_num),
     mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Real.cos_le_one x)) (by norm_num)⟩
  rintro _ ⟨Z, hZ, rfl⟩
  let W' : Fin 6 → ℂ := Complex.exp (((Z 0).im : ℂ) * Complex.I) • ![
    (-1 : ℂ),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 1) - 1),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 2) - 1),
    jeMap (Z 3), jeMap (Z 4),
    -1 + (ε : ℂ) * (Complex.exp (Complex.I * Z 5) - 1)]
  have hZ_exp : psiMap4 ε Z = (Real.exp (Z 0).re : ℝ) • W' := by
    have h0 : Complex.exp (Z 0) = ((Real.exp (Z 0).re : ℝ) : ℂ) *
        Complex.exp (((Z 0).im : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.re_add_im (Z 0)]
      rw [Complex.exp_add, Complex.ofReal_exp]
    ext j
    dsimp [psiMap4, W']
    rw [h0]
    exact mul_assoc _ _ _
  rw [hZ_exp]
  refine invariantPermutedTube4_pos_smul (Real.exp_pos _) ?_
  rw [invariantPermutedTube4_eq_union_twelve_branches]
  rcases hZ with hZ1 | hZ2
  · obtain ⟨x₃', n, hx₃'_Icc, hx₃_eq⟩ := p53_mod_two_pi_Icc (Z 3).re
    let c₀ : ℝ := 13 / 10 * Real.exp (Real.cos (Z 4).re)
    let p₀ : Fin 6 → ℂ := p53_crossF1 (x₃', (Z 3).im, c₀)
    have hp₀_mem : p₀ ∈ p53_crossF1 '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-(9 / 5)) (9 / 5) ×ˢ
        Set.Icc a₄ b₄) :=
      ⟨(x₃', (Z 3).im, c₀), ⟨hx₃'_Icc, ⟨(abs_le.mp hZ1.2.2.2.1.le).1, (abs_le.mp hZ1.2.2.2.1.le).2⟩,
        hc_mem (Z 4).re⟩, rfl⟩
    have hZ3_je : jeMap (Z 3) = p₀ 3 := by
      dsimp [p₀, p53_crossF1]
      have hZ3_eq : Z 3 = ((x₃' + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) + ((Z 3).im : ℂ) * Complex.I := by
        rw [← hx₃_eq]
        exact (Complex.re_add_im (Z 3)).symm
      exact (congrArg jeMap hZ3_eq).trans (p53_jeMap_add_two_pi_int x₃' (Z 3).im n)
    have hZ4_je : ‖jeMap (Z 4) - p₀ 4‖ < ρ / 2 := by
      have hZ4_eq : Z 4 = ((Z 4).re : ℂ) + ((Z 4).im : ℂ) * Complex.I :=
        (Complex.re_add_im (Z 4)).symm
      have hp4 : p₀ 4 = jeMap ((Z 4).re : ℂ) := by
        dsimp [p₀, p53_crossF1, c₀]
        rw [(p53_jeMap_real_mem_Ioo (Z 4).re).1, Complex.ofReal_neg]
      rw [hp4]
      calc ‖jeMap (Z 4) - jeMap ((Z 4).re : ℂ)‖
          = ‖jeMap (((Z 4).re : ℂ) + ((Z 4).im : ℂ) * Complex.I) - jeMap ((Z 4).re : ℂ)‖ := by
              rw [← hZ4_eq]
        _ < ρ / 2 := hδ_pert (Z 4).re (Z 4).im hZ1.2.2.2.2.1
    have hc₀_bound : ‖p₀ 4‖ ≤ 3000 := by
      dsimp [p₀, p53_crossF1, c₀]
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (ha₄_pos.le.trans (hc_mem (Z 4).re).1)]
      linarith [(hc_mem (Z 4).re).2, hb₄_lt]
    have h_dist := p53_psiMap4_pert_box hρ_pos hε_pos (min_le_right _ _) hexp_close Z p₀
      hZ1.1 hZ1.2.1 hZ1.2.2.1 hZ1.2.2.2.2.2 rfl rfl rfl rfl
      (p53_jeMap_strip_norm hZ1.2.2.2.1.le) hc₀_bound
      (by rw [hZ3_je, sub_self, norm_zero]; exact div_pos hρ_pos two_pos) hZ4_je
    exact Set.mem_iUnion.mpr ⟨6, hball₁ p₀ hp₀_mem W' fun j =>
      (h_dist j).trans_le (min_le_left ρ₁ ρ₂)⟩
  · obtain ⟨x₄', n, hx₄'_Icc, hx₄_eq⟩ := p53_mod_two_pi_Icc (Z 4).re
    let c₀ : ℝ := 13 / 10 * Real.exp (Real.cos (Z 3).re)
    let p₀ : Fin 6 → ℂ := p53_crossF2 (x₄', (Z 4).im, c₀)
    have hp₀_mem : p₀ ∈ p53_crossF2 '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-(9 / 5)) (9 / 5) ×ˢ
        Set.Icc a₄ b₄) :=
      ⟨(x₄', (Z 4).im, c₀), ⟨hx₄'_Icc, ⟨(abs_le.mp hZ2.2.2.2.2.1.le).1,
        (abs_le.mp hZ2.2.2.2.2.1.le).2⟩, hc_mem (Z 3).re⟩, rfl⟩
    have hZ4_je : jeMap (Z 4) = p₀ 4 := by
      dsimp [p₀, p53_crossF2]
      have hZ4_eq : Z 4 = ((x₄' + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) + ((Z 4).im : ℂ) * Complex.I := by
        rw [← hx₄_eq]
        exact (Complex.re_add_im (Z 4)).symm
      exact (congrArg jeMap hZ4_eq).trans (p53_jeMap_add_two_pi_int x₄' (Z 4).im n)
    have hZ3_je : ‖jeMap (Z 3) - p₀ 3‖ < ρ / 2 := by
      have hZ3_eq : Z 3 = ((Z 3).re : ℂ) + ((Z 3).im : ℂ) * Complex.I :=
        (Complex.re_add_im (Z 3)).symm
      have hp3 : p₀ 3 = jeMap ((Z 3).re : ℂ) := by
        dsimp [p₀, p53_crossF2, c₀]
        rw [(p53_jeMap_real_mem_Ioo (Z 3).re).1, Complex.ofReal_neg]
      rw [hp3]
      calc ‖jeMap (Z 3) - jeMap ((Z 3).re : ℂ)‖
          = ‖jeMap (((Z 3).re : ℂ) + ((Z 3).im : ℂ) * Complex.I) - jeMap ((Z 3).re : ℂ)‖ := by
              rw [← hZ3_eq]
        _ < ρ / 2 := hδ_pert (Z 3).re (Z 3).im hZ2.2.2.2.1
    have hc₀_bound : ‖p₀ 3‖ ≤ 3000 := by
      dsimp [p₀, p53_crossF2, c₀]
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (ha₄_pos.le.trans (hc_mem (Z 3).re).1)]
      linarith [(hc_mem (Z 3).re).2, hb₄_lt]
    have h_dist := p53_psiMap4_pert_box hρ_pos hε_pos (min_le_right _ _) hexp_close Z p₀
      hZ2.1 hZ2.2.1 hZ2.2.2.1 hZ2.2.2.2.2.2 rfl rfl rfl rfl
      hc₀_bound (p53_jeMap_strip_norm hZ2.2.2.2.2.1.le)
      hZ3_je (by rw [hZ4_je, sub_self, norm_zero]; exact div_pos hρ_pos two_pos)
    exact Set.mem_iUnion.mpr ⟨2, hball₂ p₀ hp₀_mem W' fun j =>
      (h_dist j).trans_le (min_le_right ρ₁ ρ₂)⟩

lemma p53_bochner_convexHull_psiMap4 (ε₀ ε δ : ℝ)
    (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    (hsub : psiMap4 ε '' TubeDomain (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1) ⊆
      invariantPermutedTube4)
    {f : (Fin 6 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f invariantPermutedTube4) :
    ∃ g : (Fin 6 → ℂ) → ℂ,
      DifferentiableOn ℂ g (TubeDomain (convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪
        p53_box6 ε₀ 1 1 δ (9 / 5) 1))) ∧
      Set.EqOn g (f ∘ psiMap4 ε) (TubeDomain (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪
        p53_box6 ε₀ 1 1 δ (9 / 5) 1)) := by
  let B₁ := p53_box6 ε₀ 1 1 (9 / 5) δ 1
  let B₂ := p53_box6 ε₀ 1 1 δ (9 / 5) 1
  have hB_ext := isHolomorphicExtensionDomainC_tubeDomain_convexHull_union
    (p53_isOpen_box6 ε₀ 1 1 (9 / 5) δ 1) (p53_isOpen_box6 ε₀ 1 1 δ (9 / 5) 1)
    (p53_convex_box6 ε₀ 1 1 (9 / 5) δ 1) (p53_convex_box6 ε₀ 1 1 δ (9 / 5) 1)
    ⟨0, p53_zero_mem_box6 hε₀ one_pos one_pos (by norm_num) hδ one_pos,
      p53_zero_mem_box6 hε₀ one_pos one_pos hδ (by norm_num) one_pos⟩
  have h_comp_diff : DifferentiableOn ℂ (f ∘ psiMap4 ε) (TubeDomain (B₁ ∪ B₂)) :=
    hf.comp (differentiable_psiMap4 ε).differentiableOn fun Z hZ => hsub ⟨Z, hZ, rfl⟩
  exact hB_ext.2.2.2 (f ∘ psiMap4 ε) h_comp_diff

lemma notMem_invariantExtendedTube3_of_mem_kwObstructedInv3 {V : Fin 3 → ℂ}
    (hV : V ∈ kwObstructedInv3) : V ∉ invariantExtendedTube3 := by
  rintro ⟨z, hz, rfl⟩
  have hobs : z ∈ kwObstructedSet3 (1 : Equiv.Perm (Fin 3)) := by
    simpa [kwObstructedSet3, kwObstructedInv3, invariantMap3] using hV
  have h_not : (z ∘ (1 : Equiv.Perm (Fin 3))) ∉ extended_tube_n 3 :=
    not_mem_extendedTube_of_mem_kwObstructedSet3 hobs
  exact h_not hz

lemma notMem_invariantExtendedTubeBranch4_of_tripleProj4 {k : Fin 12} {φ : Fin 3 → Fin 4}
    (hφ : StrictMono φ) {W : Fin 6 → ℂ}
    (hV : tripleProj4 φ (permInv4 (permChainFour k) W) ∈ kwObstructedInv3) :
    W ∉ invariantExtendedTubeBranch4 k := by
  intro hW
  have hperm : permInv4 (permChainFour k) W ∈ invariantExtendedTube4 := hW
  rw [invariantExtendedTube4_eq_image_forward_tube] at hperm
  rcases hperm with ⟨z, hz, hz_eq⟩
  have hz_ext4 : z ∈ extended_tube_n 4 := forward_tube_subset_extended_tube_n 4 hz
  have hz_ext3 : (z ∘ φ) ∈ extended_tube_n 3 := extended_tube_comp_strictMono hφ hz_ext4
  have htri : tripleProj4 φ (permInv4 (permChainFour k) W) ∈ invariantExtendedTube3 := by
    rw [← hz_eq, tripleProj4_invariantMap4 hφ.injective z]
    exact ⟨z ∘ φ, hz_ext3, rfl⟩
  exact notMem_invariantExtendedTube3_of_mem_kwObstructedInv3 hV htri

def w5Phase4 (α : ℝ) : Fin 6 → ℂ :=
  Complex.exp ((α : ℂ) * Complex.I) • ![-1, -1, -1, -5, -5, -1]

lemma p53_phase_triple_mem_kwObstructedInv3 {A B α : ℝ} (hA : 0 < A) (hB : 4 * A < B)
    (hα1 : -(Real.pi / 2) < α) (hα2 : α < 0) :
    Complex.exp ((α : ℂ) * Complex.I) • ![-(A : ℂ), -(B : ℂ), -(A : ℂ)] ∈ kwObstructedInv3 ∧
      Complex.exp ((α : ℂ) * Complex.I) • ![-(B : ℂ), -(A : ℂ), -(A : ℂ)] ∈ kwObstructedInv3 := by
  let e : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have he_re : e.re = Real.cos α := Complex.exp_ofReal_mul_I_re α
  have he_im : e.im = Real.sin α := Complex.exp_ofReal_mul_I_im α
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨hα1, hα2.trans (div_pos Real.pi_pos two_pos)⟩
  have hsin_neg : Real.sin α < 0 :=
    p53_sin_neg_of_neg_gt_neg_pi (by linarith [Real.pi_pos]) hα2
  have hB_pos : 0 < B := by linarith
  have h_common : ∀ {x₀ x₁ : ℝ}, 0 < x₀ → 0 < x₁ → x₀ + x₁ = A + B → x₀ * x₁ = A * B →
      e • ![-(x₀ : ℂ), -(x₁ : ℂ), -(A : ℂ)] ∈ kwObstructedInv3 := by
    intro x₀ x₁ hx₀ hx₁ hsum hprod
    let W : Fin 3 → ℂ := e • ![-(x₀ : ℂ), -(x₁ : ℂ), -(A : ℂ)]
    let S : ℂ := W 0 + W 1 - W 2
    let P : ℂ := W 0 * W 1
    have hW0_im : (W 0).im = -x₀ * Real.sin α := by
      dsimp [W]; simp [Complex.mul_im, he_im]; ring
    have hW1_im : (W 1).im = -x₁ * Real.sin α := by
      dsimp [W]; simp [Complex.mul_im, he_im]; ring
    have hS_eq : S = e * (-(B : ℂ)) := by
      dsimp [S, W]
      have hsumC : (x₀ : ℂ) + (x₁ : ℂ) = (A : ℂ) + (B : ℂ) := by exact_mod_cast hsum
      linear_combination -e * hsumC
    have hS_re : S.re = -B * Real.cos α := by
      rw [hS_eq]; simp [Complex.mul_re, he_re]; ring
    have hS_im : S.im = -B * Real.sin α := by
      rw [hS_eq]; simp [Complex.mul_im, he_im]; ring
    have hP_eq : P = e * e * ((A * B : ℝ) : ℂ) := by
      dsimp [P, W]
      have hprodC : (x₀ : ℂ) * (x₁ : ℂ) = (A : ℂ) * (B : ℂ) := by exact_mod_cast hprod
      push_cast
      calc e * -(x₀ : ℂ) * (e * -(x₁ : ℂ)) = e * e * ((x₀ : ℂ) * (x₁ : ℂ)) := by ring
        _ = e * e * ((A : ℂ) * (B : ℂ)) := by rw [hprodC]
    have hP_re : P.re = A * B * (Real.cos α ^ 2 - Real.sin α ^ 2) := by
      rw [hP_eq]
      simp [Complex.mul_re, Complex.mul_im, he_re, he_im]
      ring
    have hP_im : P.im = 2 * A * B * Real.sin α * Real.cos α := by
      rw [hP_eq]
      simp [Complex.mul_re, Complex.mul_im, he_re, he_im]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hW0_im]; nlinarith
    · rw [hW1_im]; nlinarith
    · rw [hS_im]; nlinarith
    · rw [hP_im]
      have hAB : 0 < 2 * A * B := by positivity
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hAB hsin_neg) hcos_pos
    · change P.im ^ 2 - S.re * S.im * P.im + P.re * S.im ^ 2 < 0
      rw [hP_im, hP_re, hS_re, hS_im]
      have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      have h_fact : (2 * A * B * Real.sin α * Real.cos α) ^ 2 -
          (-B * Real.cos α) * (-B * Real.sin α) * (2 * A * B * Real.sin α * Real.cos α) +
          A * B * (Real.cos α ^ 2 - Real.sin α ^ 2) * (-B * Real.sin α) ^ 2 =
          A * B ^ 2 * Real.sin α ^ 2 * (4 * A * Real.cos α ^ 2 - B) := by
        linear_combination -A * B ^ 3 * Real.sin α ^ 2 * hsc
      rw [h_fact]
      have h_c2 : Real.cos α ^ 2 ≤ 1 := by
        have := Real.abs_cos_le_one α
        nlinarith [abs_le.mp this]
      have h4B : 4 * A * Real.cos α ^ 2 - B < 0 := by nlinarith
      have hpre : 0 < A * B ^ 2 * Real.sin α ^ 2 :=
        mul_pos (mul_pos hA (sq_pos_of_pos hB_pos)) (sq_pos_of_neg hsin_neg)
      exact mul_neg_of_pos_of_neg hpre h4B
  exact ⟨h_common hA hB_pos rfl rfl, h_common hB_pos hA (add_comm B A) (mul_comm B A)⟩

theorem w5Phase4_mem_threeSubtupleInv4 {α : ℝ} (hα1 : -Real.pi < α) (hα2 : α < Real.pi) :
    w5Phase4 α ∈ threeSubtupleInv4 := by
  let c : ℂ := Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I)
  have hc_re : c.re = Real.cos (α / 2) := Complex.exp_ofReal_mul_I_re (α / 2)
  have hc2 : c ^ 2 = Complex.exp ((α : ℂ) * Complex.I) := by
    dsimp [c]
    rw [sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcos_pos : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  let ξ₀ : Fin 4 → ℂ := c • ![(-1 : ℂ) * Complex.I, 0, 0, 0]
  let ξ₁ : Fin 4 → ℂ := c • ![-((3 / 2 : ℝ) : ℂ) * Complex.I,
    -((Real.sqrt 5 / 2 : ℝ) : ℂ) * Complex.I, 0, 0]
  let w : Fin 3 → Fin 4 → ℂ := ![ξ₀ + ξ₁, ξ₁, 0]
  have hw_fwd : w ∈ forward_tube_n 3 := by
    intro i hi
    have hξ₀_cone : (fun k => -(ξ₀ k).im) ∈ forward_light_cone := by
      have him0 : -(ξ₀ 0).im = Real.cos (α / 2) := by
        dsimp [ξ₀]
        simp [Complex.mul_im, hc_re]
      have him1 : -(ξ₀ 1).im = 0 := by simp [ξ₀]
      have him2 : -(ξ₀ 2).im = 0 := by simp [ξ₀]
      have him3 : -(ξ₀ 3).im = 0 := by simp [ξ₀]
      refine ⟨by change 0 < -(ξ₀ 0).im; rw [him0]; exact hcos_pos, ?_⟩
      rw [minkowskiInner_explicit, him0, him1, him2, him3]
      nlinarith [sq_pos_of_pos hcos_pos]
    have hξ₁_cone : (fun k => -(ξ₁ k).im) ∈ forward_light_cone := by
      have him0 : -(ξ₁ 0).im = (3 / 2 : ℝ) * Real.cos (α / 2) := by
        dsimp [ξ₁]
        simp [Complex.mul_im, hc_re]
        ring
      have him1 : -(ξ₁ 1).im = (Real.sqrt 5 / 2) * Real.cos (α / 2) := by
        dsimp [ξ₁]
        simp [Complex.mul_im, hc_re]
        ring
      have him2 : -(ξ₁ 2).im = 0 := by simp [ξ₁]
      have him3 : -(ξ₁ 3).im = 0 := by simp [ξ₁]
      refine ⟨by change 0 < -(ξ₁ 0).im; rw [him0]; positivity, ?_⟩
      rw [minkowskiInner_explicit, him0, him1, him2, him3]
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith [sq_pos_of_pos hcos_pos, hsq5]
    rcases p53_fin3_cases i with rfl | rfl | rfl
    · have hdiff : w 0 - w 1 = ξ₀ := by ext k; simp [w]
      have hidx : (⟨(0 : Fin 3).val + 1, hi⟩ : Fin 3) = 1 := rfl
      rw [hidx, hdiff]
      exact hξ₀_cone
    · have hdiff : w 1 - w 2 = ξ₁ := by ext k; simp [w]
      have hidx : (⟨(1 : Fin 3).val + 1, hi⟩ : Fin 3) = 2 := rfl
      rw [hidx, hdiff]
      exact hξ₁_cone
    · exact absurd hi (by decide)
  have hinv3 : invariantMap3 w = Complex.exp ((α : ℂ) * Complex.I) • ![-1, -1, -5] := by
    have h0 : complexMinkowskiSq ξ₀ = -Complex.exp ((α : ℂ) * Complex.I) := by
      have hξ₀_eq : ξ₀ = c • ![(-1 : ℂ) * Complex.I, 0, 0, 0] := rfl
      rw [hξ₀_eq, complexMinkowskiSq_smul, hc2, complexMinkowskiSq_explicit]
      simp [Complex.I_sq]
    have h1 : complexMinkowskiSq ξ₁ = -Complex.exp ((α : ℂ) * Complex.I) := by
      have hξ₁_eq : ξ₁ = c • ![-((3 / 2 : ℝ) : ℂ) * Complex.I,
          -((Real.sqrt 5 / 2 : ℝ) : ℂ) * Complex.I, 0, 0] := rfl
      rw [hξ₁_eq, complexMinkowskiSq_smul, hc2, complexMinkowskiSq_explicit]
      have hsq5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      change Complex.exp ((α : ℂ) * Complex.I) *
            ((-((3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 -
              (-((Real.sqrt 5 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 - 0 ^ 2 - 0 ^ 2) =
          -Complex.exp ((α : ℂ) * Complex.I)
      push_cast
      calc _ = Complex.exp ((α : ℂ) * Complex.I) *
              (Complex.I ^ 2 * ((9 / 4 : ℂ) - (Real.sqrt 5 : ℂ) ^ 2 / 4)) := by ring
        _ = -Complex.exp ((α : ℂ) * Complex.I) := by rw [Complex.I_sq, hsq5]; ring
    have h2 : complexMinkowskiSq (ξ₀ + ξ₁) = -5 * Complex.exp ((α : ℂ) * Complex.I) := by
      have hsum : ξ₀ + ξ₁ = c • ![-((5 / 2 : ℝ) : ℂ) * Complex.I,
          -((Real.sqrt 5 / 2 : ℝ) : ℂ) * Complex.I, 0, 0] := by
        ext k
        rcases p53_fin4_cases k with rfl | rfl | rfl | rfl <;> simp [ξ₀, ξ₁]
        ring
      rw [hsum, complexMinkowskiSq_smul, hc2, complexMinkowskiSq_explicit]
      have hsq5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      change Complex.exp ((α : ℂ) * Complex.I) *
            ((-((5 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 -
              (-((Real.sqrt 5 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 - 0 ^ 2 - 0 ^ 2) =
          -5 * Complex.exp ((α : ℂ) * Complex.I)
      push_cast
      calc _ = Complex.exp ((α : ℂ) * Complex.I) *
              (Complex.I ^ 2 * ((25 / 4 : ℂ) - (Real.sqrt 5 : ℂ) ^ 2 / 4)) := by ring
        _ = -5 * Complex.exp ((α : ℂ) * Complex.I) := by rw [Complex.I_sq, hsq5]; ring
    ext k
    have hw01 : w 0 - w 1 = ξ₀ := by ext j; simp [w]
    have hw12 : w 1 - w 2 = ξ₁ := by ext j; simp [w]
    have hw02 : w 0 - w 2 = ξ₀ + ξ₁ := by ext j; simp [w]
    rcases p53_fin3_cases k with rfl | rfl | rfl
    · rw [invariantMap3_apply_zero, hw01, h0]; simp
    · rw [invariantMap3_apply_one, hw12, h1]; simp
    · rw [invariantMap3_apply_two, hw02, h2]; simp; ring
  have hmem3 : Complex.exp ((α : ℂ) * Complex.I) • ![-1, -1, -5] ∈ invariantPermutedTube3 := by
    rw [← hinv3, ← mem_permutedExtendedTube_three_iff_invariantMap3]
    exact forward_tube_subset_permutedExtendedTube 3 hw_fwd
  intro m
  have heq : subtupleInv4 m (w5Phase4 α) = Complex.exp ((α : ℂ) * Complex.I) • ![-1, -1, -5] := by
    rcases p53_fin4_cases m with rfl | rfl | rfl | rfl <;>
    · ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> simp [subtupleInv4, w5Phase4]
  rw [heq]
  exact hmem3

private def p53_witnessTriple4 (k : Fin 12) : Fin 3 → Fin 4 :=
  match k with
  | 0 => ![0, 2, 3]
  | 1 => ![0, 1, 2]
  | 2 => ![0, 1, 2]
  | 3 => ![0, 1, 2]
  | 4 => ![0, 1, 2]
  | 5 => ![0, 2, 3]
  | 6 => ![0, 1, 2]
  | 7 => ![0, 1, 2]
  | 8 => ![0, 1, 3]
  | 9 => ![0, 2, 3]
  | 10 => ![0, 1, 2]
  | 11 => ![0, 2, 3]

private lemma p53_witnessTriple4_strictMono (k : Fin 12) :
    StrictMono (p53_witnessTriple4 k) := by
  fin_cases k <;> decide

theorem w5Phase4_notMem_closure_invariantPermutedTube4 {α : ℝ}
    (hα1 : -(Real.pi / 2) < α) (hα2 : α < 0) :
    w5Phase4 α ∉ closure invariantPermutedTube4 := by
  have h_kw := p53_phase_triple_mem_kwObstructedInv3 (A := 1) (B := 5) one_pos (by norm_num) hα1 hα2
  have h_obs : ∀ k : Fin 12,
      tripleProj4 (p53_witnessTriple4 k) (permInv4 (permChainFour k) (w5Phase4 α)) ∈
        kwObstructedInv3 := by
    intro k
    have h_l : ∀ {V : Fin 3 → ℂ},
        V = Complex.exp ((α : ℂ) * Complex.I) • ![-1, -5, -1] → V ∈ kwObstructedInv3 :=
      fun h => h ▸ h_kw.1
    have h_r : ∀ {V : Fin 3 → ℂ},
        V = Complex.exp ((α : ℂ) * Complex.I) • ![-5, -1, -1] → V ∈ kwObstructedInv3 :=
      fun h => h ▸ h_kw.2
    rcases p53_fin12_cases k with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    · first
      | (apply h_l; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl)
      | (apply h_r; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl)
  let O : Set (Fin 6 → ℂ) := ⋂ k : Fin 12,
    (fun W : Fin 6 → ℂ =>
      tripleProj4 (p53_witnessTriple4 k) (permInv4 (permChainFour k) W)) ⁻¹' kwObstructedInv3
  have hO_open : IsOpen O := isOpen_iInter_of_finite fun k =>
    isOpen_kwObstructedInv3.preimage
      ((continuous_tripleProj4 (p53_witnessTriple4 k)).comp (continuous_permInv4 (permChainFour k)))
  have hO_mem : w5Phase4 α ∈ O := Set.mem_iInter.mpr h_obs
  have hO_disj : Disjoint O invariantPermutedTube4 := by
    rw [Set.disjoint_left]
    intro W hWO hW
    rw [invariantPermutedTube4_eq_union_twelve_branches] at hW
    rcases Set.mem_iUnion.mp hW with ⟨k, hk⟩
    exact notMem_invariantExtendedTubeBranch4_of_tripleProj4 (p53_witnessTriple4_strictMono k)
      (Set.mem_iInter.mp hWO k) hk
  intro hclos
  obtain ⟨W, hWO, hW_perm⟩ := (mem_closure_iff.mp hclos) O hO_open hO_mem
  exact (Set.disjoint_left.mp hO_disj hWO) hW_perm

def mixCfg4 (s : ℝ) (z : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  ![z 0 + (s : ℂ) • (z 0 - z 2), z 1, z 2 - (s : ℂ) • (z 0 - z 2), z 3]

def mixInv4 (s : ℝ) (W : Fin 6 → ℂ) : Fin 6 → ℂ :=
  ![(1 + (s : ℂ)) * W 0 - (s : ℂ) * W 1 + (s : ℂ) * (1 + (s : ℂ)) * W 3,
    -(s : ℂ) * W 0 + (1 + (s : ℂ)) * W 1 + (s : ℂ) * (1 + (s : ℂ)) * W 3,
    (1 + (s : ℂ)) * W 2 - (s : ℂ) * W 5 + (s : ℂ) * (1 + (s : ℂ)) * W 3,
    (1 + 2 * (s : ℂ)) ^ 2 * W 3,
    W 4,
    -(s : ℂ) * W 2 + (1 + (s : ℂ)) * W 5 + (s : ℂ) * (1 + (s : ℂ)) * W 3]

private lemma p53_sq_linComb (a b : ℂ) (x y : Fin 4 → ℂ) :
    complexMinkowskiSq (a • x + b • y) =
      a * (a - b) * complexMinkowskiSq x + b * (b - a) * complexMinkowskiSq y +
        a * b * complexMinkowskiSq (x + y) := by
  rw [complexMinkowskiSq_explicit, complexMinkowskiSq_explicit, complexMinkowskiSq_explicit,
    complexMinkowskiSq_explicit]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma invariantMap4_mixCfg4 (s : ℝ) (z : Fin 4 → Fin 4 → ℂ) :
    invariantMap4 (mixCfg4 s z) = mixInv4 s (invariantMap4 z) := by
  ext j
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · have hdiff : mixCfg4 s z 0 - mixCfg4 s z 1 =
        (1 + (s : ℂ)) • (z 0 - z 1) + (s : ℂ) • (z 1 - z 2) := by
      ext μ; simp [mixCfg4]; ring
    have hsum : (z 0 - z 1) + (z 1 - z 2) = z 0 - z 2 := by ext μ; simp
    rw [invariantMap4_apply_zero, hdiff, p53_sq_linComb, hsum]
    change (1 + (s : ℂ)) * (1 + (s : ℂ) - (s : ℂ)) * (invariantMap4 z 0) +
        (s : ℂ) * ((s : ℂ) - (1 + (s : ℂ))) * (invariantMap4 z 1) +
        (1 + (s : ℂ)) * (s : ℂ) * (invariantMap4 z 3) =
      (1 + (s : ℂ)) * invariantMap4 z 0 - (s : ℂ) * invariantMap4 z 1 +
        (s : ℂ) * (1 + (s : ℂ)) * invariantMap4 z 3
    ring
  · have hdiff : mixCfg4 s z 1 - mixCfg4 s z 2 =
        (1 + (s : ℂ)) • (z 1 - z 2) + (s : ℂ) • (z 0 - z 1) := by
      ext μ; simp [mixCfg4]; ring
    have hsum : (z 1 - z 2) + (z 0 - z 1) = z 0 - z 2 := by ext μ; simp
    rw [invariantMap4_apply_one, hdiff, p53_sq_linComb, hsum]
    change (1 + (s : ℂ)) * (1 + (s : ℂ) - (s : ℂ)) * (invariantMap4 z 1) +
        (s : ℂ) * ((s : ℂ) - (1 + (s : ℂ))) * (invariantMap4 z 0) +
        (1 + (s : ℂ)) * (s : ℂ) * (invariantMap4 z 3) =
      -(s : ℂ) * invariantMap4 z 0 + (1 + (s : ℂ)) * invariantMap4 z 1 +
        (s : ℂ) * (1 + (s : ℂ)) * invariantMap4 z 3
    ring
  · have hdiff : mixCfg4 s z 2 - mixCfg4 s z 3 =
        (1 : ℂ) • (z 2 - z 3) + (-(s : ℂ)) • (z 0 - z 2) := by
      ext μ; simp [mixCfg4]; ring
    have hsum : (z 2 - z 3) + (z 0 - z 2) = z 0 - z 3 := by ext μ; simp
    rw [invariantMap4_apply_two, hdiff, p53_sq_linComb, hsum]
    change (1 : ℂ) * ((1 : ℂ) - -(s : ℂ)) * (invariantMap4 z 2) +
        (-(s : ℂ)) * (-(s : ℂ) - (1 : ℂ)) * (invariantMap4 z 3) +
        (1 : ℂ) * (-(s : ℂ)) * (invariantMap4 z 5) =
      (1 + (s : ℂ)) * invariantMap4 z 2 - (s : ℂ) * invariantMap4 z 5 +
        (s : ℂ) * (1 + (s : ℂ)) * invariantMap4 z 3
    ring
  · have hdiff : mixCfg4 s z 0 - mixCfg4 s z 2 = (1 + 2 * (s : ℂ)) • (z 0 - z 2) := by
      ext μ; simp [mixCfg4]; ring
    rw [invariantMap4_apply_three, hdiff, complexMinkowskiSq_smul]
    rfl
  · have hdiff : mixCfg4 s z 1 - mixCfg4 s z 3 = z 1 - z 3 := by ext μ; simp [mixCfg4]
    rw [invariantMap4_apply_four, hdiff]
    rfl
  · have hdiff : mixCfg4 s z 0 - mixCfg4 s z 3 =
        (s : ℂ) • (-(z 2 - z 3)) + (1 + (s : ℂ)) • (z 0 - z 3) := by
      ext μ; simp [mixCfg4]; ring
    have hsum : -(z 2 - z 3) + (z 0 - z 3) = z 0 - z 2 := by ext μ; simp
    rw [invariantMap4_apply_five, hdiff, p53_sq_linComb, hsum, complexMinkowskiSq_neg]
    change (s : ℂ) * ((s : ℂ) - (1 + (s : ℂ))) * (invariantMap4 z 2) +
        (1 + (s : ℂ)) * (1 + (s : ℂ) - (s : ℂ)) * (invariantMap4 z 5) +
        (s : ℂ) * (1 + (s : ℂ)) * (invariantMap4 z 3) =
      -(s : ℂ) * invariantMap4 z 2 + (1 + (s : ℂ)) * invariantMap4 z 5 +
        (s : ℂ) * (1 + (s : ℂ)) * invariantMap4 z 3
    ring

lemma mixInv4_zero (W : Fin 6 → ℂ) : mixInv4 0 W = W := by
  ext j
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mixInv4]

lemma mixInv4_comp (s₁ s₂ : ℝ) (W : Fin 6 → ℂ) :
    mixInv4 s₁ (mixInv4 s₂ W) = mixInv4 (s₁ + s₂ + 2 * s₁ * s₂) W := by
  ext j
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mixInv4] <;> ring

lemma mixInv4_smul (s : ℝ) (c : ℂ) (W : Fin 6 → ℂ) :
    mixInv4 s (c • W) = c • mixInv4 s W := by
  ext j
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [mixInv4]
  all_goals ring

lemma continuous_mixInv4_uncurry :
    Continuous fun p : ℝ × (Fin 6 → ℂ) => mixInv4 p.1 p.2 := by
  have hs : Continuous fun p : ℝ × (Fin 6 → ℂ) => (p.1 : ℂ) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hW : ∀ k : Fin 6, Continuous fun p : ℝ × (Fin 6 → ℂ) => p.2 k := fun k =>
    (continuous_apply k).comp continuous_snd
  refine continuous_pi fun j => ?_
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (((continuous_const.add hs).mul (hW 0)).sub (hs.mul (hW 1))).add
      ((hs.mul (continuous_const.add hs)).mul (hW 3))
  · exact ((hs.neg.mul (hW 0)).add ((continuous_const.add hs).mul (hW 1))).add
      ((hs.mul (continuous_const.add hs)).mul (hW 3))
  · exact (((continuous_const.add hs).mul (hW 2)).sub (hs.mul (hW 5))).add
      ((hs.mul (continuous_const.add hs)).mul (hW 3))
  · exact ((continuous_const.add (continuous_const.mul hs)).pow 2).mul (hW 3)
  · exact hW 4
  · exact ((hs.neg.mul (hW 2)).add ((continuous_const.add hs).mul (hW 5))).add
      ((hs.mul (continuous_const.add hs)).mul (hW 3))

lemma p53_continuous_mixInv4 (s : ℝ) : Continuous (mixInv4 s) := by
  refine continuous_pi fun j => ?_
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((continuous_const.mul (continuous_apply 0)).sub
      (continuous_const.mul (continuous_apply 1))).add (continuous_const.mul (continuous_apply 3))
  · exact ((continuous_const.mul (continuous_apply 0)).add
      (continuous_const.mul (continuous_apply 1))).add (continuous_const.mul (continuous_apply 3))
  · exact ((continuous_const.mul (continuous_apply 2)).sub
      (continuous_const.mul (continuous_apply 5))).add (continuous_const.mul (continuous_apply 3))
  · exact continuous_const.mul (continuous_apply 3)
  · exact continuous_apply 4
  · exact ((continuous_const.mul (continuous_apply 2)).add
      (continuous_const.mul (continuous_apply 5))).add (continuous_const.mul (continuous_apply 3))

lemma p53_continuous_mixInv4_left (W₀ : Fin 6 → ℂ) :
    Continuous fun s : ℝ => mixInv4 s W₀ := by
  have hs : Continuous fun s : ℝ => (s : ℂ) := Complex.continuous_ofReal
  refine continuous_pi fun j => ?_
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (((continuous_const.add hs).mul continuous_const).sub (hs.mul continuous_const)).add
      ((hs.mul (continuous_const.add hs)).mul continuous_const)
  · exact ((hs.neg.mul continuous_const).add ((continuous_const.add hs).mul continuous_const)).add
      ((hs.mul (continuous_const.add hs)).mul continuous_const)
  · exact (((continuous_const.add hs).mul continuous_const).sub (hs.mul continuous_const)).add
      ((hs.mul (continuous_const.add hs)).mul continuous_const)
  · exact ((continuous_const.add (continuous_const.mul hs)).pow 2).mul continuous_const
  · exact continuous_const
  · exact ((hs.neg.mul continuous_const).add ((continuous_const.add hs).mul continuous_const)).add
      ((hs.mul (continuous_const.add hs)).mul continuous_const)

private def p53_mixInv4Homeomorph {s : ℝ} (hs : 1 + 2 * s ≠ 0) :
    (Fin 6 → ℂ) ≃ₜ (Fin 6 → ℂ) where
  toFun := mixInv4 s
  invFun := mixInv4 (-s / (1 + 2 * s))
  left_inv W := by
    rw [mixInv4_comp]
    have h0 : -s / (1 + 2 * s) + s + 2 * (-s / (1 + 2 * s)) * s = 0 := by
      calc -s / (1 + 2 * s) + s + 2 * (-s / (1 + 2 * s)) * s
          = -s / (1 + 2 * s) * (1 + 2 * s) + s := by ring
        _ = -s + s := by rw [div_mul_cancel₀ (-s) hs]
        _ = 0 := by ring
    rw [h0, mixInv4_zero]
  right_inv W := by
    rw [mixInv4_comp]
    have h0 : s + -s / (1 + 2 * s) + 2 * s * (-s / (1 + 2 * s)) = 0 := by
      calc s + -s / (1 + 2 * s) + 2 * s * (-s / (1 + 2 * s))
          = -s / (1 + 2 * s) * (1 + 2 * s) + s := by ring
        _ = -s + s := by rw [div_mul_cancel₀ (-s) hs]
        _ = 0 := by ring
    rw [h0, mixInv4_zero]
  continuous_toFun := p53_continuous_mixInv4 s
  continuous_invFun := p53_continuous_mixInv4 (-s / (1 + 2 * s))

lemma isOpenMap_mixInv4 {s : ℝ} (hs : 1 + 2 * s ≠ 0) : IsOpenMap (mixInv4 s) :=
  (p53_mixInv4Homeomorph hs).isOpenMap

private lemma p53_forward_light_cone_add_nonneg_smul {x y : Fin 4 → ℝ}
    (hx : x ∈ forward_light_cone) (hy : y ∈ forward_light_cone) {c : ℝ} (hc : 0 ≤ c) :
    x + c • y ∈ forward_light_cone := by
  have hx0 : 0 < x 0 := hx.1
  have hy0 : 0 < y 0 := hy.1
  have hxy : 0 < minkowskiInner x y := forward_light_cone_inner_pos hx hy
  refine ⟨by change 0 < x 0 + c * y 0; nlinarith, ?_⟩
  have hid : minkowskiInner (x + c • y) (x + c • y) =
      minkowskiInner x x + c ^ 2 * minkowskiInner y y + 2 * c * minkowskiInner x y := by
    repeat rw [minkowskiInner_explicit]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hid]
  nlinarith [hx.2, hy.2, sq_nonneg c]

private lemma p53_mixInv4_mapsTo_branch {k : Fin 12} (hk0 : permChainFour k 0 = 0)
    (hk3 : permChainFour k 3 = 2) {s : ℝ} (hs : 0 ≤ s) {W : Fin 6 → ℂ}
    (hW : W ∈ invariantExtendedTubeBranch4 k) :
    mixInv4 s W ∈ invariantExtendedTubeBranch4 k := by
  let π := permChainFour k
  have hperm : permInv4 π W ∈ invariantExtendedTube4 := hW
  rw [invariantExtendedTube4_eq_image_forward_tube] at hperm
  rcases hperm with ⟨z, hz, hz_eq⟩
  let u : Fin 4 → Fin 4 → ℂ := z ∘ (π⁻¹ : Equiv.Perm (Fin 4))
  have hu_inv : invariantMap4 u = W := by
    dsimp [u]
    rw [invariantMap4_perm, hz_eq]
    change permInv4 π⁻¹ (permInv4 π W) = W
    exact permInv4_inv_cancel π W
  have hu0 : u 0 = z 0 := by
    dsimp [u]
    have hπ0 : (π⁻¹ : Equiv.Perm (Fin 4)) 0 = 0 := (Equiv.symm_apply_eq π).mpr hk0.symm
    change z ((π⁻¹ : Equiv.Perm (Fin 4)) 0) = z 0
    rw [hπ0]
  have hu2 : u 2 = z 3 := by
    dsimp [u]
    have hπ2 : (π⁻¹ : Equiv.Perm (Fin 4)) 2 = 3 := (Equiv.symm_apply_eq π).mpr hk3.symm
    change z ((π⁻¹ : Equiv.Perm (Fin 4)) 2) = z 3
    rw [hπ2]
  let w : Fin 4 → Fin 4 → ℂ := mixCfg4 s u ∘ π
  have hw0 : w 0 = z 0 + (s : ℂ) • (z 0 - z 3) := by
    change mixCfg4 s u (π 0) = _
    have hmx : mixCfg4 s u 0 = u 0 + (s : ℂ) • (u 0 - u 2) := rfl
    rw [hk0, hmx, hu0, hu2]
  have hw1 : w 1 = z 1 := by
    change mixCfg4 s u (π 1) = z 1
    have h10 : π 1 ≠ 0 := fun h => by
      have hne : (1 : Fin 4) ≠ 0 := by decide
      exact hne (π.injective (by rw [hk0]; exact h))
    have h12 : π 1 ≠ 2 := fun h => by
      have hne : (1 : Fin 4) ≠ 3 := by decide
      exact hne (π.injective (by rw [hk3]; exact h))
    have hmx : mixCfg4 s u (π 1) = u (π 1) := by
      rcases p53_fin4_cases (π 1) with ha | ha | ha | ha
      · exact False.elim (h10 ha)
      · rw [ha]; rfl
      · exact False.elim (h12 ha)
      · rw [ha]; rfl
    rw [hmx]
    simp [u]
  have hw2 : w 2 = z 2 := by
    change mixCfg4 s u (π 2) = z 2
    have h20 : π 2 ≠ 0 := fun h => by
      have hne : (2 : Fin 4) ≠ 0 := by decide
      exact hne (π.injective (by rw [hk0]; exact h))
    have h22 : π 2 ≠ 2 := fun h => by
      have hne : (2 : Fin 4) ≠ 3 := by decide
      exact hne (π.injective (by rw [hk3]; exact h))
    have hmx : mixCfg4 s u (π 2) = u (π 2) := by
      rcases p53_fin4_cases (π 2) with ha | ha | ha | ha
      · exact False.elim (h20 ha)
      · rw [ha]; rfl
      · exact False.elim (h22 ha)
      · rw [ha]; rfl
    rw [hmx]
    simp [u]
  have hw3 : w 3 = z 3 - (s : ℂ) • (z 0 - z 3) := by
    change mixCfg4 s u (π 3) = _
    have hmx : mixCfg4 s u 2 = u 2 - (s : ℂ) • (u 0 - u 2) := rfl
    rw [hk3, hmx, hu0, hu2]
  have hy01 : (fun μ => -((z 0 - z 1) μ).im) ∈ forward_light_cone := hz 0 (by decide)
  have hy12 : (fun μ => -((z 1 - z 2) μ).im) ∈ forward_light_cone := hz 1 (by decide)
  have hy23 : (fun μ => -((z 2 - z 3) μ).im) ∈ forward_light_cone := hz 2 (by decide)
  have hy03 : (fun μ => -((z 0 - z 3) μ).im) ∈ forward_light_cone := by
    have h02 : (fun μ => -((z 0 - z 2) μ).im) ∈ forward_light_cone := by
      have heq : (fun μ => -((z 0 - z 2) μ).im) =
          (fun μ => -((z 0 - z 1) μ).im) + (1 : ℝ) • (fun μ => -((z 1 - z 2) μ).im) := by
        ext μ; simp
      rw [heq]
      exact p53_forward_light_cone_add_nonneg_smul hy01 hy12 zero_le_one
    have heq : (fun μ => -((z 0 - z 3) μ).im) =
        (fun μ => -((z 0 - z 2) μ).im) + (1 : ℝ) • (fun μ => -((z 2 - z 3) μ).im) := by
      ext μ; simp
    rw [heq]
    exact p53_forward_light_cone_add_nonneg_smul h02 hy23 zero_le_one
  have hw_fwd : w ∈ forward_tube_n 4 := by
    intro i hi
    rcases p53_fin4_cases i with rfl | rfl | rfl | rfl
    · have hidx : (⟨(0 : Fin 4).val + 1, hi⟩ : Fin 4) = 1 := rfl
      rw [hidx, hw0, hw1]
      have heq : (fun μ => -((z 0 + (s : ℂ) • (z 0 - z 3) - z 1) μ).im) =
          (fun μ => -((z 0 - z 1) μ).im) + s • (fun μ => -((z 0 - z 3) μ).im) := by
        ext μ; simp [Complex.mul_im]; ring
      rw [heq]
      exact p53_forward_light_cone_add_nonneg_smul hy01 hy03 hs
    · have hidx : (⟨(1 : Fin 4).val + 1, hi⟩ : Fin 4) = 2 := rfl
      rw [hidx, hw1, hw2]
      exact hy12
    · have hidx : (⟨(2 : Fin 4).val + 1, hi⟩ : Fin 4) = 3 := rfl
      rw [hidx, hw2, hw3]
      have heq : (fun μ => -((z 2 - (z 3 - (s : ℂ) • (z 0 - z 3))) μ).im) =
          (fun μ => -((z 2 - z 3) μ).im) + s • (fun μ => -((z 0 - z 3) μ).im) := by
        ext μ; simp [Complex.mul_im]; ring
      rw [heq]
      exact p53_forward_light_cone_add_nonneg_smul hy23 hy03 hs
    · exact absurd hi (by decide)
  change permInv4 π (mixInv4 s W) ∈ invariantExtendedTube4
  rw [← hu_inv, ← invariantMap4_mixCfg4, ← invariantMap4_perm]
  exact ⟨w, forward_tube_subset_extended_tube_n 4 hw_fwd, rfl⟩

lemma mixInv4_mapsTo_branch6 {s : ℝ} (hs : 0 ≤ s) {W : Fin 6 → ℂ}
    (hW : W ∈ invariantExtendedTubeBranch4 6) :
    mixInv4 s W ∈ invariantExtendedTubeBranch4 6 :=
  p53_mixInv4_mapsTo_branch (by decide) (by decide) hs hW

lemma mixInv4_mapsTo_branch7 {s : ℝ} (hs : 0 ≤ s) {W : Fin 6 → ℂ}
    (hW : W ∈ invariantExtendedTubeBranch4 7) :
    mixInv4 s W ∈ invariantExtendedTubeBranch4 7 :=
  p53_mixInv4_mapsTo_branch (by decide) (by decide) hs hW

def p53_q (s : ℝ) : ℝ := 1 + 5 * s + 5 * s ^ 2

def p53_a3 (s : ℝ) : ℝ := 5 * (1 + 2 * s) ^ 2 / p53_q s

def p53_a4 (s : ℝ) : ℝ := 5 / p53_q s

lemma p53_q_pos {s : ℝ} (hs : 0 ≤ s) : 1 ≤ p53_q s := by
  dsimp [p53_q]; nlinarith [sq_nonneg s]

private lemma p53_a3_gt_four {s : ℝ} (hs : 0 ≤ s) : 4 < p53_a3 s := by
  have hq : 0 < p53_q s := lt_of_lt_of_le zero_lt_one (p53_q_pos hs)
  rw [p53_a3, lt_div_iff₀ hq]
  dsimp [p53_q]
  linarith

lemma p53_a3_a4_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 13 / 200) :
    40000 / 10769 ≤ p53_a4 s ∧ p53_a4 s ≤ p53_a3 s ∧ p53_a3 s ≤ 5 := by
  have hq1 : 1 ≤ p53_q s := p53_q_pos hs0
  have hq_pos : 0 < p53_q s := lt_of_lt_of_le zero_lt_one hq1
  have hq_end : p53_q s ≤ 10769 / 8000 := by
    dsimp [p53_q]; nlinarith
  have ha4_lo : 40000 / 10769 ≤ p53_a4 s := by
    rw [p53_a4, le_div_iff₀ hq_pos]
    linarith
  have ha4_le_a3 : p53_a4 s ≤ p53_a3 s := by
    rw [p53_a4, p53_a3, div_le_div_iff₀ hq_pos hq_pos]
    nlinarith [sq_nonneg s]
  have ha3_le : p53_a3 s ≤ 5 := by
    rw [p53_a3, div_le_iff₀ hq_pos]
    dsimp [p53_q]
    nlinarith
  exact ⟨ha4_lo, ha4_le_a3, ha3_le⟩

private lemma p53_mixInv4_w5Phase4 (s α : ℝ) :
    mixInv4 s (w5Phase4 α) =
      Complex.exp ((α : ℂ) * Complex.I) •
        ![-((p53_q s : ℝ) : ℂ), -((p53_q s : ℝ) : ℂ), -((p53_q s : ℝ) : ℂ),
          -((5 * (1 + 2 * s) ^ 2 : ℝ) : ℂ), -5, -((p53_q s : ℝ) : ℂ)] := by
  rw [w5Phase4, mixInv4_smul]
  congr 1
  ext j
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mixInv4, p53_q] <;> ring

lemma p53_mixInv4_w5Phase4_ratio {s : ℝ} (hs : 0 ≤ s) (α : ℝ) :
    mixInv4 s (w5Phase4 α) =
      (p53_q s : ℝ) • (Complex.exp ((α : ℂ) * Complex.I) •
        ![(-1 : ℂ), -1, -1, -(p53_a3 s : ℂ), -(p53_a4 s : ℂ), -1]) := by
  have hq_ne : (p53_q s : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (p53_q_pos hs)).ne'
  rw [p53_mixInv4_w5Phase4]
  ext j
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · change Complex.exp ((α : ℂ) * Complex.I) * -((p53_q s : ℝ) : ℂ) =
      (p53_q s : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * -1)
    ring
  · change Complex.exp ((α : ℂ) * Complex.I) * -((p53_q s : ℝ) : ℂ) =
      (p53_q s : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * -1)
    ring
  · change Complex.exp ((α : ℂ) * Complex.I) * -((p53_q s : ℝ) : ℂ) =
      (p53_q s : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * -1)
    ring
  · change Complex.exp ((α : ℂ) * Complex.I) * -((5 * (1 + 2 * s) ^ 2 : ℝ) : ℂ) =
      (p53_q s : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * -(p53_a3 s : ℂ))
    dsimp [p53_a3]; push_cast; field_simp [hq_ne]
  · change Complex.exp ((α : ℂ) * Complex.I) * (-5 : ℂ) =
      (p53_q s : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * -(p53_a4 s : ℂ))
    dsimp [p53_a4]; push_cast; field_simp [hq_ne]
  · change Complex.exp ((α : ℂ) * Complex.I) * -((p53_q s : ℝ) : ℂ) =
      (p53_q s : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * -1)
    ring

def p53_O10 : Set (Fin 6 → ℂ) :=
  ⋂ k : Fin 12, ⋂ (_ : k ≠ 6 ∧ k ≠ 7),
    (fun W : Fin 6 → ℂ =>
      tripleProj4 (p53_witnessTriple4 k) (permInv4 (permChainFour k) W)) ⁻¹' kwObstructedInv3

lemma p53_isOpen_O10 : IsOpen p53_O10 := by
  refine isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_kwObstructedInv3.preimage
    ((continuous_tripleProj4 (p53_witnessTriple4 k)).comp (continuous_permInv4 (permChainFour k)))

lemma p53_mem_invariantPermutedTube4_iff_of_mem_O10 {W : Fin 6 → ℂ} (hW : W ∈ p53_O10) :
    W ∈ invariantPermutedTube4 ↔
      W ∈ invariantExtendedTubeBranch4 6 ∪ invariantExtendedTubeBranch4 7 := by
  constructor
  · intro hperm
    rw [invariantPermutedTube4_eq_union_twelve_branches] at hperm
    rcases Set.mem_iUnion.mp hperm with ⟨k, hk⟩
    by_cases h67 : k = 6 ∨ k = 7
    · rcases h67 with rfl | rfl
      · exact Or.inl hk
      · exact Or.inr hk
    · have hk' : k ≠ 6 ∧ k ≠ 7 := by tauto
      have h_obs := Set.mem_iInter.mp (Set.mem_iInter.mp hW k) hk'
      exact False.elim
        (notMem_invariantExtendedTubeBranch4_of_tripleProj4 (p53_witnessTriple4_strictMono k)
          h_obs hk)
  · intro h67
    rw [invariantPermutedTube4_eq_union_twelve_branches]
    rcases h67 with h6 | h7
    · exact Set.mem_iUnion.mpr ⟨6, h6⟩
    · exact Set.mem_iUnion.mpr ⟨7, h7⟩

lemma p53_mixInv4_w5Phase4_mem_O10 {s α : ℝ} (hs : 0 ≤ s)
    (hα1 : -(Real.pi / 2) < α) (hα2 : α < 0) :
    mixInv4 s (w5Phase4 α) ∈ p53_O10 := by
  have hA : 0 < p53_q s := lt_of_lt_of_le zero_lt_one (p53_q_pos hs)
  have hB : 4 * p53_q s < 5 * (1 + 2 * s) ^ 2 := by
    dsimp [p53_q]; linarith
  have h_kw := p53_phase_triple_mem_kwObstructedInv3 hA hB hα1 hα2
  have h_l : ∀ {V : Fin 3 → ℂ},
      V = Complex.exp ((α : ℂ) * Complex.I) •
        ![-((p53_q s : ℝ) : ℂ), -((5 * (1 + 2 * s) ^ 2 : ℝ) : ℂ), -((p53_q s : ℝ) : ℂ)] →
      V ∈ kwObstructedInv3 := fun h => h ▸ h_kw.1
  have h_r : ∀ {V : Fin 3 → ℂ},
      V = Complex.exp ((α : ℂ) * Complex.I) •
        ![-((5 * (1 + 2 * s) ^ 2 : ℝ) : ℂ), -((p53_q s : ℝ) : ℂ), -((p53_q s : ℝ) : ℂ)] →
      V ∈ kwObstructedInv3 := fun h => h ▸ h_kw.2
  refine Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun ⟨hk6, hk7⟩ => ?_
  change tripleProj4 (p53_witnessTriple4 k)
    (permInv4 (permChainFour k) (mixInv4 s (w5Phase4 α))) ∈ kwObstructedInv3
  rw [p53_mixInv4_w5Phase4]
  rcases p53_fin12_cases k with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · apply h_r; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl
  · apply h_r; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl
  · apply h_l; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl
  · apply h_l; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl
  · apply h_r; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl
  · apply h_r; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl
  · exact False.elim (hk6 rfl)
  · exact False.elim (hk7 rfl)
  · apply h_l; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl
  · apply h_l; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl
  · apply h_r; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl
  · apply h_r; ext j; rcases p53_fin3_cases j with rfl | rfl | rfl <;> rfl

def acoshC (z : ℂ) : ℂ :=
  Complex.log (z + Complex.exp ((1 / 2 : ℂ) * Complex.log (z ^ 2 - 1)))

private lemma p53_differentiableAt_acoshC {z : ℂ} (h1 : z ^ 2 - 1 ∈ Complex.slitPlane)
    (h2 : z + Complex.exp ((1 / 2 : ℂ) * Complex.log (z ^ 2 - 1)) ∈ Complex.slitPlane) :
    DifferentiableAt ℂ acoshC z := by
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (w ^ 2 - 1)) z :=
    ((differentiableAt_id.pow 2).sub (differentiableAt_const 1)).clog h1
  exact (differentiableAt_id.add (((differentiableAt_const (1 / 2 : ℂ)).mul hd1).cexp)).clog h2

private lemma p53_cos_I_mul_acoshC {z : ℂ} (h1 : z ^ 2 - 1 ∈ Complex.slitPlane)
    (h2 : z + Complex.exp ((1 / 2 : ℂ) * Complex.log (z ^ 2 - 1)) ∈ Complex.slitPlane) :
    Complex.cos (Complex.I * acoshC z) = z := by
  let r : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log (z ^ 2 - 1))
  let w : ℂ := z + r
  have hr2 : r ^ 2 = z ^ 2 - 1 := by
    dsimp [r]
    rw [sq, ← Complex.exp_add]
    have hsum : (1 / 2 : ℂ) * Complex.log (z ^ 2 - 1) +
        (1 / 2 : ℂ) * Complex.log (z ^ 2 - 1) = Complex.log (z ^ 2 - 1) := by ring
    rw [hsum, Complex.exp_log (Complex.slitPlane_ne_zero h1)]
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero h2
  have hprod : (z - r) * w = 1 := by
    dsimp [w]
    linear_combination -hr2
  have hinv : w⁻¹ = z - r := (eq_inv_of_mul_eq_one_left hprod).symm
  rw [mul_comm Complex.I (acoshC z), Complex.cos_mul_I]
  change (Complex.exp (Complex.log w) + Complex.exp (-Complex.log w)) / 2 = z
  rw [Complex.exp_neg, Complex.exp_log hw_ne, hinv]
  dsimp [w]
  ring

private lemma p53_acoshC_ofReal_gt_one {r : ℝ} (hr : 1 < r) :
    (r : ℂ) ^ 2 - 1 ∈ Complex.slitPlane ∧
      (r : ℂ) + Complex.exp ((1 / 2 : ℂ) * Complex.log ((r : ℂ) ^ 2 - 1)) ∈ Complex.slitPlane ∧
      acoshC (r : ℂ) = ((Real.log (r + Real.sqrt (r ^ 2 - 1)) : ℝ) : ℂ) := by
  have hu_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hu_sp : (r : ℂ) ^ 2 - 1 ∈ Complex.slitPlane := by
    have heq : (r : ℂ) ^ 2 - 1 = ((r ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [heq]
    exact Complex.ofReal_mem_slitPlane.mpr hu_pos
  have hsqrt_exp : Real.exp ((1 / 2 : ℝ) * Real.log (r ^ 2 - 1)) = Real.sqrt (r ^ 2 - 1) := by
    have hsq : (Real.exp ((1 / 2 : ℝ) * Real.log (r ^ 2 - 1))) ^ 2 = r ^ 2 - 1 := by
      have hsum : (1 / 2 : ℝ) * Real.log (r ^ 2 - 1) +
          (1 / 2 : ℝ) * Real.log (r ^ 2 - 1) = Real.log (r ^ 2 - 1) := by ring
      rw [sq, ← Real.exp_add, hsum, Real.exp_log hu_pos]
    exact ((Real.sqrt_eq_iff_eq_sq hu_pos.le (Real.exp_pos _).le).mpr hsq.symm).symm
  have hr_exp : Complex.exp ((1 / 2 : ℂ) * Complex.log ((r : ℂ) ^ 2 - 1)) =
      ((Real.sqrt (r ^ 2 - 1) : ℝ) : ℂ) := by
    have heq : (r : ℂ) ^ 2 - 1 = ((r ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, ← Complex.ofReal_log hu_pos.le]
    have hmul : (1 / 2 : ℂ) * ((Real.log (r ^ 2 - 1) : ℝ) : ℂ) =
        (((1 / 2 : ℝ) * Real.log (r ^ 2 - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hmul, ← Complex.ofReal_exp, hsqrt_exp]
  have hsum_pos : 0 < r + Real.sqrt (r ^ 2 - 1) := by positivity
  have hsum_sp : (r : ℂ) + Complex.exp ((1 / 2 : ℂ) * Complex.log ((r : ℂ) ^ 2 - 1)) ∈
      Complex.slitPlane := by
    rw [hr_exp, ← Complex.ofReal_add]
    exact Complex.ofReal_mem_slitPlane.mpr hsum_pos
  refine ⟨hu_sp, hsum_sp, ?_⟩
  dsimp [acoshC]
  rw [hr_exp, ← Complex.ofReal_add, Complex.ofReal_log hsum_pos.le]

private lemma p53_real_acosh_bounds {r : ℝ} (hr1 : 1 < r) (hr2 : r < Real.cosh (9 / 10)) :
    0 < Real.log (r + Real.sqrt (r ^ 2 - 1)) ∧ Real.log (r + Real.sqrt (r ^ 2 - 1)) < 9 / 10 := by
  have hu_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hs_pos : 0 < Real.sqrt (r ^ 2 - 1) := Real.sqrt_pos.mpr hu_pos
  have h1 : 0 < Real.log (r + Real.sqrt (r ^ 2 - 1)) := Real.log_pos (by linarith)
  let x : ℝ := Real.exp (9 / 10)
  have hx_pos : 0 < x := Real.exp_pos (9 / 10)
  have hxr : 0 < x - r := by
    have hcosh_le_x : Real.cosh (9 / 10) < x := by
      rw [Real.cosh_eq]
      have hinv : Real.exp (-(9 / 10)) < x := by
        rw [Real.exp_neg]
        have hx_gt : 1 < x := Real.one_lt_exp_iff.mpr (by norm_num)
        exact (inv_lt_one_of_one_lt₀ hx_gt).trans hx_gt
      linarith
    linarith
  have hsq : r ^ 2 - 1 < (x - r) ^ 2 := by
    have hcosh_eq : Real.cosh (9 / 10) = (x + x⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    have hdiff : (x - r) ^ 2 - (r ^ 2 - 1) = 2 * x * (Real.cosh (9 / 10) - r) := by
      rw [hcosh_eq]
      field_simp [hx_pos.ne']
      ring
    nlinarith
  have hsqrt_lt : Real.sqrt (r ^ 2 - 1) < x - r := Real.sqrt_lt' hxr |>.mpr hsq
  have hlt_x : r + Real.sqrt (r ^ 2 - 1) < Real.exp (9 / 10) := by linarith
  have h2 : Real.log (r + Real.sqrt (r ^ 2 - 1)) < 9 / 10 := by
    rw [← Real.log_exp (9 / 10)]
    exact Real.log_lt_log (by linarith) hlt_x
  exact ⟨h1, h2⟩

private lemma p53_one_lt_log_end : 1 < Real.log ((10 / 13 : ℝ) * (40000 / 10769)) := by
  rw [← Real.log_exp 1]
  refine Real.log_lt_log (Real.exp_pos 1) ?_
  have h : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
  linarith

private lemma p53_log_fifty_div_thirteen_lt_cosh :
    Real.log (50 / 13 : ℝ) < Real.cosh (9 / 10) := by
  have he_lo : (2.718 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he_hi : Real.exp 1 < (2.7183 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp9_eq : (Real.exp (9 / 10 : ℝ)) ^ 10 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; norm_num
  have hlo9 : (2.45 : ℝ) < Real.exp (9 / 10) := by
    have hpow : (2.45 : ℝ) ^ 10 < (Real.exp (9 / 10 : ℝ)) ^ 10 := by
      rw [hexp9_eq]
      have h1 : (2.45 : ℝ) ^ 10 < (2.718 : ℝ) ^ 9 := by norm_num
      have h2 : (2.718 : ℝ) ^ 9 < Real.exp 1 ^ 9 :=
        pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
      exact h1.trans h2
    exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hpow
  have hhi9 : Real.exp (9 / 10) < (2.5 : ℝ) := by
    have hpow : (Real.exp (9 / 10 : ℝ)) ^ 10 < (2.5 : ℝ) ^ 10 := by
      rw [hexp9_eq]
      have h1 : Real.exp 1 ^ 9 < (2.7183 : ℝ) ^ 9 :=
        pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
      have h2 : (2.7183 : ℝ) ^ 9 < (2.5 : ℝ) ^ 10 := by norm_num
      exact h1.trans h2
    exact lt_of_pow_lt_pow_left₀ 10 (by norm_num) hpow
  have hinv9 : (2 / 5 : ℝ) < Real.exp (-(9 / 10)) := by
    rw [Real.exp_neg, (by norm_num : (2 / 5 : ℝ) = (5 / 2 : ℝ)⁻¹)]
    exact inv_strictAnti₀ (Real.exp_pos _) (by linarith)
  have hcosh_gt : (7 / 5 : ℝ) < Real.cosh (9 / 10) := by
    rw [Real.cosh_eq]; linarith
  have hexp7_lt : (50 / 13 : ℝ) < Real.exp (7 / 5) := by
    have h5eq : (Real.exp (7 / 5 : ℝ)) ^ 5 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    have hpow : (50 / 13 : ℝ) ^ 5 < (Real.exp (7 / 5 : ℝ)) ^ 5 := by
      rw [h5eq]
      have h1 : (50 / 13 : ℝ) ^ 5 < (2.718 : ℝ) ^ 7 := by norm_num
      have h2 : (2.718 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
        pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
      exact h1.trans h2
    exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hpow
  have hlog_lt : Real.log (50 / 13 : ℝ) < 7 / 5 := by
    rw [← Real.log_exp (7 / 5)]
    exact Real.log_lt_log (by norm_num) hexp7_lt
  exact hlog_lt.trans hcosh_gt

def phiInv4 (ε : ℝ) (W : Fin 6 → ℂ) : Fin 6 → ℂ :=
  ![Complex.log (-W 0),
    -Complex.I * Complex.log (1 + (1 - W 1 / W 0) / (ε : ℂ)),
    -Complex.I * Complex.log (1 + (1 - W 2 / W 0) / (ε : ℂ)),
    Complex.I * acoshC (Complex.log ((10 / 13 : ℂ) * (W 3 / W 0))),
    Complex.I * acoshC (Complex.log ((10 / 13 : ℂ) * (W 4 / W 0))),
    -Complex.I * Complex.log (1 + (1 - W 5 / W 0) / (ε : ℂ))]

def p53_Uphi (ε : ℝ) : Set (Fin 6 → ℂ) :=
  { W | -W 0 ∈ Complex.slitPlane ∧
    1 + (1 - W 1 / W 0) / (ε : ℂ) ∈ Complex.slitPlane ∧
    1 + (1 - W 2 / W 0) / (ε : ℂ) ∈ Complex.slitPlane ∧
    1 + (1 - W 5 / W 0) / (ε : ℂ) ∈ Complex.slitPlane ∧
    (10 / 13 : ℂ) * (W 3 / W 0) ∈ Complex.slitPlane ∧
    (Complex.log ((10 / 13 : ℂ) * (W 3 / W 0))) ^ 2 - 1 ∈ Complex.slitPlane ∧
    (Complex.log ((10 / 13 : ℂ) * (W 3 / W 0)) +
      Complex.exp ((1 / 2 : ℂ) *
        Complex.log ((Complex.log ((10 / 13 : ℂ) * (W 3 / W 0))) ^ 2 - 1))) ∈ Complex.slitPlane ∧
    (10 / 13 : ℂ) * (W 4 / W 0) ∈ Complex.slitPlane ∧
    (Complex.log ((10 / 13 : ℂ) * (W 4 / W 0))) ^ 2 - 1 ∈ Complex.slitPlane ∧
    (Complex.log ((10 / 13 : ℂ) * (W 4 / W 0)) +
      Complex.exp ((1 / 2 : ℂ) *
        Complex.log ((Complex.log ((10 / 13 : ℂ) * (W 4 / W 0))) ^ 2 - 1))) ∈ Complex.slitPlane }

private lemma p53_diffAt_coord (j : Fin 6) (W : Fin 6 → ℂ) :
    DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V j) W :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) j).differentiableAt

private lemma p53_diffAt_const (c : ℂ) (W : Fin 6 → ℂ) :
    DifferentiableAt ℂ (fun _ : Fin 6 → ℂ => c) W :=
  differentiableAt_const c

private lemma p53_differentiableAt_ratio (j : Fin 6) {W : Fin 6 → ℂ} (hW0 : W 0 ≠ 0) :
    DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V j / V 0) W := by
  have hinv : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (V 0)⁻¹) W :=
    (differentiableAt_inv hW0).comp W (p53_diffAt_coord 0 W)
  simpa only [div_eq_mul_inv] using (p53_diffAt_coord j W).fun_mul hinv

lemma p53_differentiableOn_phiInv4 (ε : ℝ) :
    DifferentiableOn ℂ (phiInv4 ε) (p53_Uphi ε) := by
  intro W hW
  have hW0_ne : W 0 ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hW.1)
  have h_e : ∀ (j : Fin 6), 1 + (1 - W j / W 0) / (ε : ℂ) ∈ Complex.slitPlane →
      DifferentiableAt ℂ
        (fun V : Fin 6 → ℂ => -Complex.I * Complex.log (1 + (1 - V j / V 0) / (ε : ℂ))) W :=
    fun j hj => by
      have hsub : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => 1 - V j / V 0) W :=
        (p53_diffAt_const 1 W).fun_sub (p53_differentiableAt_ratio j hW0_ne)
      have hdiv : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (1 - V j / V 0) / (ε : ℂ)) W := by
        simpa only [div_eq_mul_inv] using hsub.mul_const ((ε : ℂ)⁻¹)
      exact (p53_diffAt_const (-Complex.I) W).fun_mul
        (((p53_diffAt_const 1 W).fun_add hdiv).clog hj)
  have h_a : ∀ (j : Fin 6),
      (10 / 13 : ℂ) * (W j / W 0) ∈ Complex.slitPlane →
      (Complex.log ((10 / 13 : ℂ) * (W j / W 0))) ^ 2 - 1 ∈ Complex.slitPlane →
      (Complex.log ((10 / 13 : ℂ) * (W j / W 0)) +
        Complex.exp ((1 / 2 : ℂ) *
          Complex.log ((Complex.log ((10 / 13 : ℂ) * (W j / W 0))) ^ 2 - 1))) ∈
        Complex.slitPlane →
      DifferentiableAt ℂ
        (fun V : Fin 6 → ℂ =>
          Complex.I * acoshC (Complex.log ((10 / 13 : ℂ) * (V j / V 0)))) W :=
    fun j h1 h2 h3 => by
      have hm : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (10 / 13 : ℂ) * (V j / V 0)) W :=
        (p53_diffAt_const (10 / 13) W).fun_mul (p53_differentiableAt_ratio j hW0_ne)
      have ha : DifferentiableAt ℂ (acoshC ∘
          fun V : Fin 6 → ℂ => Complex.log ((10 / 13 : ℂ) * (V j / V 0))) W :=
        (p53_differentiableAt_acoshC h2 h3).comp W (hm.clog h1)
      exact (p53_diffAt_const Complex.I W).fun_mul ha
  refine (differentiableAt_pi.mpr fun k => ?_).differentiableWithinAt
  rcases p53_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (p53_diffAt_coord 0 W).neg.clog hW.1
  · exact h_e 1 hW.2.1
  · exact h_e 2 hW.2.2.1
  · exact h_a 3 hW.2.2.2.2.1 hW.2.2.2.2.2.1 hW.2.2.2.2.2.2.1
  · exact h_a 4 hW.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2
  · exact h_e 5 hW.2.2.2.1

lemma p53_isOpen_Uphi (ε : ℝ) : IsOpen (p53_Uphi ε) := by
  rw [isOpen_iff_mem_nhds]
  intro W hW
  have hW0_ne : W 0 ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hW.1)
  have hr : ∀ j : Fin 6, ContinuousAt (fun V : Fin 6 → ℂ => V j / V 0) W := fun j =>
    (p53_differentiableAt_ratio j hW0_ne).continuousAt
  have hn0 : (fun V : Fin 6 → ℂ => -V 0) ⁻¹' Complex.slitPlane ∈ 𝓝 W :=
    ((p53_diffAt_coord 0 W).continuousAt.neg).preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds hW.1)
  have hne : ∀ j : Fin 6, 1 + (1 - W j / W 0) / (ε : ℂ) ∈ Complex.slitPlane →
      (fun V : Fin 6 → ℂ => 1 + (1 - V j / V 0) / (ε : ℂ)) ⁻¹' Complex.slitPlane ∈ 𝓝 W :=
    fun j hj => (continuousAt_const.add ((continuousAt_const.sub (hr j)).div_const
      (ε : ℂ))).preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hj)
  have hna : ∀ j : Fin 6,
      (10 / 13 : ℂ) * (W j / W 0) ∈ Complex.slitPlane →
      (Complex.log ((10 / 13 : ℂ) * (W j / W 0))) ^ 2 - 1 ∈ Complex.slitPlane →
      (Complex.log ((10 / 13 : ℂ) * (W j / W 0)) +
        Complex.exp ((1 / 2 : ℂ) *
          Complex.log ((Complex.log ((10 / 13 : ℂ) * (W j / W 0))) ^ 2 - 1))) ∈
        Complex.slitPlane →
      { V : Fin 6 → ℂ | (10 / 13 : ℂ) * (V j / V 0) ∈ Complex.slitPlane } ∈ 𝓝 W ∧
      { V : Fin 6 → ℂ |
        (Complex.log ((10 / 13 : ℂ) * (V j / V 0))) ^ 2 - 1 ∈ Complex.slitPlane } ∈ 𝓝 W ∧
      { V : Fin 6 → ℂ |
        (Complex.log ((10 / 13 : ℂ) * (V j / V 0)) +
          Complex.exp ((1 / 2 : ℂ) *
            Complex.log ((Complex.log ((10 / 13 : ℂ) * (V j / V 0))) ^ 2 - 1))) ∈
          Complex.slitPlane } ∈ 𝓝 W := by
    intro j h1 h2 h3
    have hd1 : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (10 / 13 : ℂ) * (V j / V 0)) W :=
      (p53_diffAt_const (10 / 13) W).mul (p53_differentiableAt_ratio j hW0_ne)
    have hdlog : DifferentiableAt ℂ
        (fun V : Fin 6 → ℂ => Complex.log ((10 / 13 : ℂ) * (V j / V 0))) W :=
      hd1.clog h1
    have hdsq : DifferentiableAt ℂ
        (fun V : Fin 6 → ℂ => (Complex.log ((10 / 13 : ℂ) * (V j / V 0))) ^ 2 - 1) W :=
      (hdlog.pow 2).sub (p53_diffAt_const 1 W)
    have hdsum : DifferentiableAt ℂ (fun V : Fin 6 → ℂ =>
        Complex.log ((10 / 13 : ℂ) * (V j / V 0)) +
        Complex.exp ((1 / 2 : ℂ) *
          Complex.log ((Complex.log ((10 / 13 : ℂ) * (V j / V 0))) ^ 2 - 1))) W :=
      hdlog.add (((p53_diffAt_const (1 / 2) W).mul (hdsq.clog h2)).cexp)
    exact ⟨hd1.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h1),
      hdsq.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h2),
      hdsum.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h3)⟩
  let S3 := hna 3 hW.2.2.2.2.1 hW.2.2.2.2.2.1 hW.2.2.2.2.2.2.1
  let S4 := hna 4 hW.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2
  exact Filter.inter_mem hn0 (Filter.inter_mem (hne 1 hW.2.1) (Filter.inter_mem (hne 2 hW.2.2.1)
    (Filter.inter_mem (hne 5 hW.2.2.2.1)
      (Filter.inter_mem S3.1 (Filter.inter_mem S3.2.1 (Filter.inter_mem S3.2.2
        (Filter.inter_mem S4.1 (Filter.inter_mem S4.2.1 S4.2.2))))))))

lemma p53_phiInv4_right_inv {ε : ℝ} (hε : ε ≠ 0) {W : Fin 6 → ℂ} (hW : W ∈ p53_Uphi ε) :
    psiMap4 ε (phiInv4 ε W) = W := by
  have hW0_ne : W 0 ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hW.1)
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hexp0 : Complex.exp (phiInv4 ε W 0) = -W 0 := by
    change Complex.exp (Complex.log (-W 0)) = -W 0
    exact Complex.exp_log (Complex.slitPlane_ne_zero hW.1)
  have h_e : ∀ j : Fin 6, 1 + (1 - W j / W 0) / (ε : ℂ) ∈ Complex.slitPlane →
      (-W 0) * (-1 + (ε : ℂ) * (Complex.exp (Complex.I * (-Complex.I *
        Complex.log (1 + (1 - W j / W 0) / (ε : ℂ)))) - 1)) = W j := by
    intro j hj
    have hII : Complex.I * (-Complex.I * Complex.log (1 + (1 - W j / W 0) / (ε : ℂ))) =
        Complex.log (1 + (1 - W j / W 0) / (ε : ℂ)) := by
      calc Complex.I * (-Complex.I * Complex.log (1 + (1 - W j / W 0) / (ε : ℂ)))
          = -(Complex.I ^ 2) * Complex.log (1 + (1 - W j / W 0) / (ε : ℂ)) := by ring
        _ = Complex.log (1 + (1 - W j / W 0) / (ε : ℂ)) := by rw [Complex.I_sq]; ring
    rw [hII, Complex.exp_log (Complex.slitPlane_ne_zero hj)]
    field_simp [hεC, hW0_ne]
    ring
  have h_a : ∀ j : Fin 6,
      (10 / 13 : ℂ) * (W j / W 0) ∈ Complex.slitPlane →
      (Complex.log ((10 / 13 : ℂ) * (W j / W 0))) ^ 2 - 1 ∈ Complex.slitPlane →
      (Complex.log ((10 / 13 : ℂ) * (W j / W 0)) +
        Complex.exp ((1 / 2 : ℂ) *
          Complex.log ((Complex.log ((10 / 13 : ℂ) * (W j / W 0))) ^ 2 - 1))) ∈
        Complex.slitPlane →
      (-W 0) * jeMap (Complex.I * acoshC (Complex.log ((10 / 13 : ℂ) * (W j / W 0)))) = W j := by
    intro j h1 h2 h3
    dsimp [jeMap]
    rw [p53_cos_I_mul_acoshC h2 h3, Complex.exp_log (Complex.slitPlane_ne_zero h1)]
    push_cast
    field_simp [hW0_ne]
  ext k
  rcases p53_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change Complex.exp (phiInv4 ε W 0) * (-1) = W 0
    rw [hexp0]; ring
  · change Complex.exp (phiInv4 ε W 0) * (-1 + (ε : ℂ) * (Complex.exp (Complex.I *
      (-Complex.I * Complex.log (1 + (1 - W 1 / W 0) / (ε : ℂ)))) - 1)) = W 1
    rw [hexp0]; exact h_e 1 hW.2.1
  · change Complex.exp (phiInv4 ε W 0) * (-1 + (ε : ℂ) * (Complex.exp (Complex.I *
      (-Complex.I * Complex.log (1 + (1 - W 2 / W 0) / (ε : ℂ)))) - 1)) = W 2
    rw [hexp0]; exact h_e 2 hW.2.2.1
  · change Complex.exp (phiInv4 ε W 0) *
      jeMap (Complex.I * acoshC (Complex.log ((10 / 13 : ℂ) * (W 3 / W 0)))) = W 3
    rw [hexp0]; exact h_a 3 hW.2.2.2.2.1 hW.2.2.2.2.2.1 hW.2.2.2.2.2.2.1
  · change Complex.exp (phiInv4 ε W 0) *
      jeMap (Complex.I * acoshC (Complex.log ((10 / 13 : ℂ) * (W 4 / W 0)))) = W 4
    rw [hexp0]; exact h_a 4 hW.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.1 hW.2.2.2.2.2.2.2.2.2
  · change Complex.exp (phiInv4 ε W 0) * (-1 + (ε : ℂ) * (Complex.exp (Complex.I *
      (-Complex.I * Complex.log (1 + (1 - W 5 / W 0) / (ε : ℂ)))) - 1)) = W 5
    rw [hexp0]; exact h_e 5 hW.2.2.2.1

noncomputable def p53_y3 (s : ℝ) : ℝ :=
  Real.log (Real.log ((10 / 13 : ℝ) * p53_a3 s) +
    Real.sqrt ((Real.log ((10 / 13 : ℝ) * p53_a3 s)) ^ 2 - 1))

noncomputable def p53_y4 (s : ℝ) : ℝ :=
  Real.log (Real.log ((10 / 13 : ℝ) * p53_a4 s) +
    Real.sqrt ((Real.log ((10 / 13 : ℝ) * p53_a4 s)) ^ 2 - 1))

lemma p53_y3_y4_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 13 / 200) :
    (0 < p53_y3 s ∧ p53_y3 s < 9 / 10) ∧ (0 < p53_y4 s ∧ p53_y4 s < 9 / 10) := by
  obtain ⟨ha4_lo, ha4_le_a3, ha3_le⟩ := p53_a3_a4_bounds hs0 hs1
  have hbnd : ∀ a : ℝ, 40000 / 10769 ≤ a → a ≤ 5 →
      1 < Real.log ((10 / 13 : ℝ) * a) ∧ Real.log ((10 / 13 : ℝ) * a) < Real.cosh (9 / 10) := by
    intro a ha1 ha2
    have h1 : 1 < Real.log ((10 / 13 : ℝ) * a) := lt_of_lt_of_le p53_one_lt_log_end
      (Real.log_le_log (by norm_num) (by linarith))
    have h2 : Real.log ((10 / 13 : ℝ) * a) < Real.cosh (9 / 10) :=
      (Real.log_le_log (by linarith) (by linarith)).trans_lt p53_log_fifty_div_thirteen_lt_cosh
    exact ⟨h1, h2⟩
  have h3 := hbnd (p53_a3 s) (ha4_lo.trans ha4_le_a3) ha3_le
  have h4 := hbnd (p53_a4 s) ha4_lo (ha4_le_a3.trans ha3_le)
  exact ⟨p53_real_acosh_bounds h3.1 h3.2, p53_real_acosh_bounds h4.1 h4.2⟩

lemma p53_curve_phiInv4 (ε : ℝ) {ε₀ δ s α : ℝ} (hδ : 0 < δ)
    (hα1 : -(Real.pi / 2) < α) (hα2 : α < 0) (hα_eps : |α| < ε₀)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 13 / 200) :
    mixInv4 s (w5Phase4 α) ∈ p53_Uphi ε ∧
      phiInv4 ε (mixInv4 s (w5Phase4 α)) =
        ![((Real.log (p53_q s) : ℝ) : ℂ) + (α : ℂ) * Complex.I,
          0, 0, ((p53_y3 s : ℝ) : ℂ) * Complex.I, ((p53_y4 s : ℝ) : ℂ) * Complex.I, 0] ∧
      phiInv4 ε (mixInv4 s (w5Phase4 α)) ∈
        TubeDomain (convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)) := by
  let W := mixInv4 s (w5Phase4 α)
  let e : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hq1 : 1 ≤ p53_q s := p53_q_pos hs0
  have hq_pos : 0 < p53_q s := lt_of_lt_of_le zero_lt_one hq1
  have hqe_ne : (p53_q s : ℂ) * e ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne') (Complex.exp_ne_zero _)
  have hW_eq : W = (p53_q s : ℝ) •
      (e • ![(-1 : ℂ), -1, -1, -(p53_a3 s : ℂ), -(p53_a4 s : ℂ), -1]) :=
    p53_mixInv4_w5Phase4_ratio hs0 α
  have hW0 : W 0 = -((p53_q s : ℂ) * e) := by
    rw [hW_eq]; simp [Complex.real_smul]
  have hnegW0_exp : -W 0 = Complex.exp ((Real.log (p53_q s) : ℂ) + (α : ℂ) * Complex.I) := by
    rw [hW0, neg_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hq_pos]
  have hnegW0_sp : -W 0 ∈ Complex.slitPlane := by
    rw [hW0, neg_neg]
    have hre_pos : 0 < ((p53_q s : ℂ) * e).re := by
      have he_re : e.re = Real.cos α := Complex.exp_ofReal_mul_I_re α
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he_re]
      exact mul_pos hq_pos (Real.cos_pos_of_mem_Ioo ⟨hα1, hα2.trans (div_pos Real.pi_pos two_pos)⟩)
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  have hlog0 : Complex.log (-W 0) = ((Real.log (p53_q s) : ℝ) : ℂ) + (α : ℂ) * Complex.I := by
    rw [hnegW0_exp]
    have him : (((Real.log (p53_q s) : ℝ) : ℂ) + (α : ℂ) * Complex.I).im = α := by
      simp [Complex.add_im, Complex.ofReal_im, Complex.mul_im]
    exact Complex.log_exp (by rw [him]; linarith [Real.pi_pos])
      (by rw [him]; linarith [Real.pi_pos])
  have hr1 : W 1 / W 0 = 1 := by
    have hW1 : W 1 = -((p53_q s : ℂ) * e) := by rw [hW_eq]; simp [Complex.real_smul]
    rw [hW1, hW0, div_self (neg_ne_zero.mpr hqe_ne)]
  have hr2 : W 2 / W 0 = 1 := by
    have hW2 : W 2 = -((p53_q s : ℂ) * e) := by rw [hW_eq]; simp [Complex.real_smul]
    rw [hW2, hW0, div_self (neg_ne_zero.mpr hqe_ne)]
  have hr5 : W 5 / W 0 = 1 := by
    have hW5 : W 5 = -((p53_q s : ℂ) * e) := by rw [hW_eq]; simp [Complex.real_smul]
    rw [hW5, hW0, div_self (neg_ne_zero.mpr hqe_ne)]
  have hr3 : W 3 / W 0 = (p53_a3 s : ℂ) := by
    have hW3 : W 3 = -((p53_a3 s : ℂ) * ((p53_q s : ℂ) * e)) := by
      rw [hW_eq]; simp [Complex.real_smul]; ring
    rw [hW3, hW0, neg_div_neg_eq, mul_div_cancel_right₀ _ hqe_ne]
  have hr4 : W 4 / W 0 = (p53_a4 s : ℂ) := by
    have hW4 : W 4 = -((p53_a4 s : ℂ) * ((p53_q s : ℂ) * e)) := by
      rw [hW_eq]; simp [Complex.real_smul]; ring
    rw [hW4, hW0, neg_div_neg_eq, mul_div_cancel_right₀ _ hqe_ne]
  obtain ⟨ha4_lo, ha4_le_a3, ha3_le⟩ := p53_a3_a4_bounds hs0 hs1
  have ha3_gt1 : 1 < Real.log ((10 / 13 : ℝ) * p53_a3 s) := lt_of_lt_of_le p53_one_lt_log_end
    (Real.log_le_log (by norm_num) (by linarith))
  have ha4_gt1 : 1 < Real.log ((10 / 13 : ℝ) * p53_a4 s) := lt_of_lt_of_le p53_one_lt_log_end
    (Real.log_le_log (by norm_num) (by linarith))
  have hw3_sp : (10 / 13 : ℂ) * (W 3 / W 0) ∈ Complex.slitPlane := by
    rw [hr3]
    have heq : (10 / 13 : ℂ) * (p53_a3 s : ℂ) = (((10 / 13 : ℝ) * p53_a3 s : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith)
  have hw4_sp : (10 / 13 : ℂ) * (W 4 / W 0) ∈ Complex.slitPlane := by
    rw [hr4]
    have heq : (10 / 13 : ℂ) * (p53_a4 s : ℂ) = (((10 / 13 : ℝ) * p53_a4 s : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith)
  have hlog3 : Complex.log ((10 / 13 : ℂ) * (W 3 / W 0)) =
      ((Real.log ((10 / 13 : ℝ) * p53_a3 s) : ℝ) : ℂ) := by
    rw [hr3]
    have heq : (10 / 13 : ℂ) * (p53_a3 s : ℂ) = (((10 / 13 : ℝ) * p53_a3 s : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.ofReal_log (by linarith)]
  have hlog4 : Complex.log ((10 / 13 : ℂ) * (W 4 / W 0)) =
      ((Real.log ((10 / 13 : ℝ) * p53_a4 s) : ℝ) : ℂ) := by
    rw [hr4]
    have heq : (10 / 13 : ℂ) * (p53_a4 s : ℂ) = (((10 / 13 : ℝ) * p53_a4 s : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.ofReal_log (by linarith)]
  have hac3 := p53_acoshC_ofReal_gt_one ha3_gt1
  have hac4 := p53_acoshC_ofReal_gt_one ha4_gt1
  have h1_sp : 1 + (1 - W 1 / W 0) / (ε : ℂ) ∈ Complex.slitPlane := by
    rw [hr1]; simp [Complex.one_mem_slitPlane]
  have h2_sp : 1 + (1 - W 2 / W 0) / (ε : ℂ) ∈ Complex.slitPlane := by
    rw [hr2]; simp [Complex.one_mem_slitPlane]
  have h5_sp : 1 + (1 - W 5 / W 0) / (ε : ℂ) ∈ Complex.slitPlane := by
    rw [hr5]; simp [Complex.one_mem_slitPlane]
  have hW_in : W ∈ p53_Uphi ε := by
    refine ⟨hnegW0_sp, h1_sp, h2_sp, h5_sp, hw3_sp, ?_, ?_, hw4_sp, ?_, ?_⟩
    · rw [hlog3]; exact hac3.1
    · rw [hlog3]; exact hac3.2.1
    · rw [hlog4]; exact hac4.1
    · rw [hlog4]; exact hac4.2.1
  have hphi_eq : phiInv4 ε W =
      ![((Real.log (p53_q s) : ℝ) : ℂ) + (α : ℂ) * Complex.I,
        0, 0, ((p53_y3 s : ℝ) : ℂ) * Complex.I, ((p53_y4 s : ℝ) : ℂ) * Complex.I, 0] := by
    ext k
    rcases p53_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hlog0
    · change -Complex.I * Complex.log (1 + (1 - W 1 / W 0) / (ε : ℂ)) = 0
      rw [hr1]; simp
    · change -Complex.I * Complex.log (1 + (1 - W 2 / W 0) / (ε : ℂ)) = 0
      rw [hr2]; simp
    · change Complex.I * acoshC (Complex.log ((10 / 13 : ℂ) * (W 3 / W 0))) =
        ((p53_y3 s : ℝ) : ℂ) * Complex.I
      rw [hlog3, hac3.2.2, mul_comm]; rfl
    · change Complex.I * acoshC (Complex.log ((10 / 13 : ℂ) * (W 4 / W 0))) =
        ((p53_y4 s : ℝ) : ℂ) * Complex.I
      rw [hlog4, hac4.2.2, mul_comm]; rfl
    · change -Complex.I * Complex.log (1 + (1 - W 5 / W 0) / (ε : ℂ)) = 0
      rw [hr5]; simp
  obtain ⟨⟨hy3_pos, hy3_lt⟩, ⟨hy4_pos, hy4_lt⟩⟩ := p53_y3_y4_bounds hs0 hs1
  have h_in_tube : phiInv4 ε W ∈
      TubeDomain (convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)) := by
    change (fun k => (phiInv4 ε W k).im) ∈
      convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)
    let v₁ : Fin 6 → ℝ := ![α, 0, 0, 2 * p53_y3 s, 0, 0]
    let v₂ : Fin 6 → ℝ := ![α, 0, 0, 0, 2 * p53_y4 s, 0]
    have hv₁ : v₁ ∈ p53_box6 ε₀ 1 1 (9 / 5) δ 1 := by
      refine ⟨hα_eps, by change |(0 : ℝ)| < 1; simp, by change |(0 : ℝ)| < 1; simp, ?_,
        by change |(0 : ℝ)| < δ; rwa [abs_zero], by change |(0 : ℝ)| < 1; simp⟩
      change |2 * p53_y3 s| < 9 / 5
      rw [abs_of_pos (mul_pos two_pos hy3_pos)]
      linarith
    have hv₂ : v₂ ∈ p53_box6 ε₀ 1 1 δ (9 / 5) 1 := by
      refine ⟨hα_eps, by change |(0 : ℝ)| < 1; simp, by change |(0 : ℝ)| < 1; simp,
        by change |(0 : ℝ)| < δ; rwa [abs_zero], ?_, by change |(0 : ℝ)| < 1; simp⟩
      change |2 * p53_y4 s| < 9 / 5
      rw [abs_of_pos (mul_pos two_pos hy4_pos)]
      linarith
    have him_eq : (fun k => (phiInv4 ε W k).im) = (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ := by
      rw [hphi_eq]
      ext k
      rcases p53_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [v₁, v₂]
      ring
    rw [him_eq]
    have hconv := convex_convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)
    exact hconv (subset_convexHull ℝ _ (Or.inl hv₁))
      (subset_convexHull ℝ _ (Or.inr hv₂)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hW_in, hphi_eq, h_in_tube⟩

private lemma p53_jeMap_y3_end :
    jeMap ((p53_y3 (13 / 200) : ℝ) * Complex.I) = -(p53_a3 (13 / 200) : ℂ) := by
  have h1 : 1 < Real.log ((10 / 13 : ℝ) * p53_a3 (13 / 200)) := by
    obtain ⟨ha4_lo, ha4_le_a3, _⟩ := p53_a3_a4_bounds (by norm_num) le_rfl
    exact lt_of_lt_of_le p53_one_lt_log_end (Real.log_le_log (by norm_num) (by linarith))
  have hac := p53_acoshC_ofReal_gt_one h1
  have hcos : Complex.cos ((p53_y3 (13 / 200) : ℂ) * Complex.I) =
      ((Real.log ((10 / 13 : ℝ) * p53_a3 (13 / 200)) : ℝ) : ℂ) := by
    have hmul : (p53_y3 (13 / 200) : ℂ) * Complex.I =
        Complex.I * acoshC ((Real.log ((10 / 13 : ℝ) * p53_a3 (13 / 200)) : ℝ) : ℂ) := by
      rw [hac.2.2, mul_comm]; rfl
    rw [hmul, p53_cos_I_mul_acoshC hac.1 hac.2.1]
  have ha3_pos : 0 < (10 / 13 : ℝ) * p53_a3 (13 / 200) := by
    obtain ⟨ha4_lo, ha4_le_a3, _⟩ := p53_a3_a4_bounds (by norm_num) le_rfl
    linarith
  dsimp [jeMap]
  rw [hcos, ← Complex.ofReal_exp, Real.exp_log ha3_pos]
  push_cast
  ring

private lemma p53_jeMap_y4_end :
    jeMap ((p53_y4 (13 / 200) : ℝ) * Complex.I) = -(p53_a4 (13 / 200) : ℂ) := by
  have h1 : 1 < Real.log ((10 / 13 : ℝ) * p53_a4 (13 / 200)) := by
    obtain ⟨ha4_lo, _, _⟩ := p53_a3_a4_bounds (by norm_num) le_rfl
    exact lt_of_lt_of_le p53_one_lt_log_end (Real.log_le_log (by norm_num) (by linarith))
  have hac := p53_acoshC_ofReal_gt_one h1
  have hcos : Complex.cos ((p53_y4 (13 / 200) : ℂ) * Complex.I) =
      ((Real.log ((10 / 13 : ℝ) * p53_a4 (13 / 200)) : ℝ) : ℂ) := by
    have hmul : (p53_y4 (13 / 200) : ℂ) * Complex.I =
        Complex.I * acoshC ((Real.log ((10 / 13 : ℝ) * p53_a4 (13 / 200)) : ℝ) : ℂ) := by
      rw [hac.2.2, mul_comm]; rfl
    rw [hmul, p53_cos_I_mul_acoshC hac.1 hac.2.1]
  have ha4_pos : 0 < (10 / 13 : ℝ) * p53_a4 (13 / 200) := by
    obtain ⟨ha4_lo, _, _⟩ := p53_a3_a4_bounds (by norm_num) le_rfl
    linarith
  dsimp [jeMap]
  rw [hcos, ← Complex.ofReal_exp, Real.exp_log ha4_pos]
  push_cast
  ring

private lemma p53_jeMap_pureImag (t : ℝ) :
    jeMap ((t : ℂ) * Complex.I) = -((13 / 10 * Real.exp (Real.cosh t) : ℝ) : ℂ) := by
  dsimp [jeMap]
  have h0 : (t : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by simp
  rw [h0, p53_cos_ofReal_add_ofReal_mul_I]
  simp [Complex.ofReal_exp]

noncomputable def p53_crossSeg4 (t : ℝ) : Fin 6 → ℂ :=
  ![-1, -1, -1, jeMap ((p53_y3 (13 / 200) : ℝ) * Complex.I), jeMap ((t : ℂ) * Complex.I), -1]

noncomputable def p53_segPt (α t : ℝ) : Fin 6 → ℂ :=
  ![((Real.log (p53_q (13 / 200)) : ℝ) : ℂ) + (α : ℂ) * Complex.I,
    0, 0, ((p53_y3 (13 / 200) : ℝ) : ℂ) * Complex.I, (t : ℂ) * Complex.I, 0]

private lemma p53_crossSeg4_mem_branch6 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ p53_y4 (13 / 200)) :
    p53_crossSeg4 t ∈ invariantExtendedTubeBranch4 6 ∧
      ∀ j : Fin 6, ‖p53_crossSeg4 t j‖ ≤ 5 := by
  obtain ⟨ha4_lo, ha4_le_a3, ha3_le⟩ := p53_a3_a4_bounds (by norm_num : (0 : ℝ) ≤ 13 / 200) le_rfl
  have ha3_pos : 0 < p53_a3 (13 / 200) := by linarith
  have hw3 : jeMap ((p53_y3 (13 / 200) : ℝ) * Complex.I) ∉ nonnegRealRay := by
    rw [p53_jeMap_y3_end]
    intro ⟨_, hre⟩
    have hre' : -p53_a3 (13 / 200) ≥ 0 := by simpa [Complex.neg_re, Complex.ofReal_re] using hre
    linarith
  have hy4_end_eq : 13 / 10 * Real.exp (Real.cosh (p53_y4 (13 / 200))) = p53_a4 (13 / 200) := by
    have h1 := p53_jeMap_pureImag (p53_y4 (13 / 200))
    have h2 := p53_jeMap_y4_end
    have hre := congrArg Complex.re (h1.symm.trans h2)
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith
  have ha4_end_lt4 : p53_a4 (13 / 200) < 4 := by
    have hq_end : p53_q (13 / 200) = 10769 / 8000 := by dsimp [p53_q]; norm_num
    rw [p53_a4, hq_end]
    norm_num
  have hc_pos : 0 < 13 / 10 * Real.exp (Real.cosh t) := mul_pos (by norm_num) (Real.exp_pos _)
  have hc_lt4 : 13 / 10 * Real.exp (Real.cosh t) < 4 := by
    have hcosh : Real.cosh t ≤ Real.cosh (p53_y4 (13 / 200)) :=
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ht0, abs_of_nonneg (ht0.trans ht1)]; exact ht1)
    have hexp : Real.exp (Real.cosh t) ≤ Real.exp (Real.cosh (p53_y4 (13 / 200))) :=
      Real.exp_le_exp.mpr hcosh
    linarith
  have hmem : p53_crossSeg4 t ∈ invariantExtendedTubeBranch4 6 := by
    dsimp [p53_crossSeg4]
    rw [p53_jeMap_pureImag t]
    exact branch6_cross_mem_invariantExtendedTubeBranch4 hw3 hc_pos hc_lt4
  have hbnd : ∀ j : Fin 6, ‖p53_crossSeg4 t j‖ ≤ 5 := by
    intro j
    rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [p53_crossSeg4]
    · simp [p53_crossSeg4]
    · simp [p53_crossSeg4]
    · dsimp [p53_crossSeg4]
      rw [p53_jeMap_y3_end, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha3_pos.le]
      exact ha3_le
    · dsimp [p53_crossSeg4]
      rw [p53_jeMap_pureImag t, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      linarith
    · simp [p53_crossSeg4]
  exact ⟨hmem, hbnd⟩

lemma p53_exists_alpha_small :
    ∃ α_small : ℝ, 0 < α_small ∧ α_small < 1 ∧
      ∀ (β t : ℝ), |β| < α_small → 0 ≤ t → t ≤ p53_y4 (13 / 200) →
        Complex.exp ((β : ℂ) * Complex.I) • p53_crossSeg4 t ∈ invariantExtendedTubeBranch4 6 := by
  have hy4_pos : 0 < p53_y4 (13 / 200) :=
    (p53_y3_y4_bounds (by norm_num : (0 : ℝ) ≤ 13 / 200) le_rfl).2.1
  have h_cont : Continuous p53_crossSeg4 := by
    have h4 : Continuous fun t : ℝ => jeMap ((t : ℂ) * Complex.I) := by
      dsimp [jeMap]
      exact continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_cos.comp (Complex.continuous_ofReal.mul continuous_const)))
    refine continuous_pi fun j => ?_
    rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact h4
    · exact continuous_const
  have hO6 : IsOpen (invariantExtendedTubeBranch4 6) :=
    isOpen_invariantExtendedTube4.preimage (continuous_permInv4 (permChainFour 6))
  have h_sub : p53_crossSeg4 '' Set.Icc 0 (p53_y4 (13 / 200)) ⊆ invariantExtendedTubeBranch4 6 := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact (p53_crossSeg4_mem_branch6 ht0 ht1).1
  obtain ⟨ρ_seg, hρ_pos, hball_seg⟩ :=
    p53_compact_coord_ball (isCompact_Icc.image h_cont) hO6 h_sub
  have hc_expI : ContinuousAt (fun y : ℝ => Complex.exp ((y : ℂ) * Complex.I)) 0 :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  obtain ⟨α', hα'_pos, hα'_ball⟩ :=
    Metric.tendsto_nhds_nhds.mp hc_expI (ρ_seg / 10) (by positivity)
  refine ⟨min α' (1 / 2), lt_min hα'_pos (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun β t hβ ht0 ht1 => ?_⟩
  have hdist : dist β 0 < α' := by
    simpa [Real.dist_eq] using hβ.trans_le (min_le_left _ _)
  have hexp_close : ‖Complex.exp ((β : ℂ) * Complex.I) - 1‖ < ρ_seg / 10 := by
    simpa [dist_eq_norm] using hα'_ball hdist
  have hp_mem : p53_crossSeg4 t ∈ p53_crossSeg4 '' Set.Icc 0 (p53_y4 (13 / 200)) :=
    ⟨t, ⟨ht0, ht1⟩, rfl⟩
  refine hball_seg (p53_crossSeg4 t) hp_mem _ fun j => ?_
  have hbnd := (p53_crossSeg4_mem_branch6 ht0 ht1).2 j
  have hid : (Complex.exp ((β : ℂ) * Complex.I) • p53_crossSeg4 t) j - p53_crossSeg4 t j =
      (Complex.exp ((β : ℂ) * Complex.I) - 1) * p53_crossSeg4 t j := by
    change Complex.exp ((β : ℂ) * Complex.I) * p53_crossSeg4 t j - p53_crossSeg4 t j = _
    ring
  rw [hid, norm_mul]
  calc ‖Complex.exp ((β : ℂ) * Complex.I) - 1‖ * ‖p53_crossSeg4 t j‖
      ≤ ‖Complex.exp ((β : ℂ) * Complex.I) - 1‖ * 5 :=
        mul_le_mul_of_nonneg_left hbnd (norm_nonneg _)
    _ < (ρ_seg / 10) * 5 := by linarith
    _ < ρ_seg := by linarith

lemma p53_psiMap4_segPt_eq (ε α t : ℝ) :
    psiMap4 ε (p53_segPt α t) =
      (p53_q (13 / 200) : ℝ) • (Complex.exp ((α : ℂ) * Complex.I) • p53_crossSeg4 t) := by
  have hq_pos : 0 < p53_q (13 / 200) := lt_of_lt_of_le zero_lt_one (p53_q_pos (by norm_num))
  have hexp0 : Complex.exp (p53_segPt α t 0) =
      ((p53_q (13 / 200) : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
    change Complex.exp (((Real.log (p53_q (13 / 200)) : ℝ) : ℂ) + (α : ℂ) * Complex.I) = _
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hq_pos]
  ext j
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp [psiMap4, p53_crossSeg4]; rw [hexp0]; simp
  · dsimp [psiMap4, p53_crossSeg4]; rw [hexp0]; dsimp [p53_segPt]; simp
  · dsimp [psiMap4, p53_crossSeg4]; rw [hexp0]; dsimp [p53_segPt]; simp
  · dsimp [psiMap4, p53_crossSeg4]; rw [hexp0]; dsimp [p53_segPt]; simp [mul_assoc]
  · dsimp [psiMap4, p53_crossSeg4]; rw [hexp0]; dsimp [p53_segPt]; simp [mul_assoc]
  · dsimp [psiMap4, p53_crossSeg4]; rw [hexp0]; dsimp [p53_segPt]; simp

lemma p53_psiMap4_segPt_mem_tubeDomain {ε₀ δ α t : ℝ} (hδ : 0 < δ)
    (hα_eps : |α| < ε₀) (ht0 : 0 ≤ t) (ht1 : t ≤ p53_y4 (13 / 200)) :
    p53_segPt α t ∈
      TubeDomain (convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)) := by
  obtain ⟨⟨hy3_pos, hy3_lt⟩, ⟨hy4_pos, hy4_lt⟩⟩ :=
    p53_y3_y4_bounds (by norm_num : (0 : ℝ) ≤ 13 / 200) le_rfl
  change (fun k => (p53_segPt α t k).im) ∈
    convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)
  let v₁ : Fin 6 → ℝ := ![α, 0, 0, 2 * p53_y3 (13 / 200), 0, 0]
  let v₂ : Fin 6 → ℝ := ![α, 0, 0, 0, 2 * t, 0]
  have hv₁ : v₁ ∈ p53_box6 ε₀ 1 1 (9 / 5) δ 1 := by
    refine ⟨hα_eps, by change |(0 : ℝ)| < 1; simp, by change |(0 : ℝ)| < 1; simp, ?_,
      by change |(0 : ℝ)| < δ; rwa [abs_zero], by change |(0 : ℝ)| < 1; simp⟩
    change |2 * p53_y3 (13 / 200)| < 9 / 5
    rw [abs_of_pos (mul_pos two_pos hy3_pos)]
    linarith
  have hv₂ : v₂ ∈ p53_box6 ε₀ 1 1 δ (9 / 5) 1 := by
    refine ⟨hα_eps, by change |(0 : ℝ)| < 1; simp, by change |(0 : ℝ)| < 1; simp,
      by change |(0 : ℝ)| < δ; rwa [abs_zero], ?_, by change |(0 : ℝ)| < 1; simp⟩
    change |2 * t| < 9 / 5
    rw [abs_of_nonneg (mul_nonneg two_pos.le ht0)]
    linarith
  have him_eq : (fun k => (p53_segPt α t k).im) = (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ := by
    ext k
    rcases p53_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [p53_segPt, v₁, v₂]
    ring
  rw [him_eq]
  have hconv := convex_convexHull ℝ (p53_box6 ε₀ 1 1 (9 / 5) δ 1 ∪ p53_box6 ε₀ 1 1 δ (9 / 5) 1)
  exact hconv (subset_convexHull ℝ _ (Or.inl hv₁))
    (subset_convexHull ℝ _ (Or.inr hv₂)) (by norm_num) (by norm_num) (by norm_num)

def p53_coordBall (W₀ : Fin 6 → ℂ) (r : ℝ) : Set (Fin 6 → ℂ) :=
  { W | ∀ j : Fin 6, ‖W j - W₀ j‖ < r }

lemma p53_isOpen_coordBall (W₀ : Fin 6 → ℂ) (r : ℝ) :
    IsOpen (p53_coordBall W₀ r) := by
  have heq : p53_coordBall W₀ r = ⋂ j : Fin 6, { W : Fin 6 → ℂ | ‖W j - W₀ j‖ < r } := by
    ext W; simp [p53_coordBall]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt ((continuous_apply j).sub continuous_const).norm continuous_const

lemma p53_convex_coordBall (W₀ : Fin 6 → ℂ) (r : ℝ) :
    Convex ℝ (p53_coordBall W₀ r) := by
  intro x hx y hy a b ha hb hab j
  have hdiff : (a • x + b • y) j - W₀ j = a • (x j - W₀ j) + b • (y j - W₀ j) := by
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    linear_combination W₀ j * habC
  rw [hdiff]
  calc ‖a • (x j - W₀ j) + b • (y j - W₀ j)‖
      ≤ ‖a • (x j - W₀ j)‖ + ‖b • (y j - W₀ j)‖ := norm_add_le _ _
    _ = a * ‖x j - W₀ j‖ + b * ‖y j - W₀ j‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hy j
        · have hxa : a * ‖x j - W₀ j‖ < a * r := mul_lt_mul_of_pos_left (hx j) ha_pos
          have hyb : b * ‖y j - W₀ j‖ ≤ b * r := mul_le_mul_of_nonneg_left (hy j).le hb
          linarith
    _ = r := by rw [← add_mul, hab, one_mul]

lemma p53_mem_coordBall_self {W₀ : Fin 6 → ℂ} {r : ℝ} (hr : 0 < r) :
    W₀ ∈ p53_coordBall W₀ r := fun j => by simp [hr]

private lemma p53_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one]

private lemma p53_abs_convex_comb {u v c B a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u - c| < B) (hv : |v - c| < B) : |a * u + b * v - c| < B := by
  have hid : a * u + b * v - c = a * (u - c) + b * (v - c) := by
    linear_combination c * hab
  rw [hid]
  calc |a * (u - c) + b * (v - c)| ≤ |a * (u - c)| + |b * (v - c)| := abs_add_le _ _
    _ = a * |u - c| + b * |v - c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ < a * B + b * B := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hv
        · have hua : a * |u - c| < a * B := mul_lt_mul_of_pos_left hu ha_pos
          have hvb : b * |v - c| ≤ b * B := mul_le_mul_of_nonneg_left hv.le hb
          linarith
    _ = B := by rw [← add_mul, hab, one_mul]

private lemma p53_abs_convex_comb_zero {u v B a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : |u| < B) (hv : |v| < B) : |a * u + b * v| < B := by
  simpa using p53_abs_convex_comb ha hb hab (c := 0) (by simpa using hu) (by simpa using hv)

noncomputable def p53_segNhd (α ρ_box : ℝ) : Set (Fin 6 → ℂ) :=
  { Z | |(Z 0).re - Real.log (p53_q (13 / 200))| < ρ_box / 2 ∧
    |(Z 0).im - α| < ρ_box / 2 ∧
    |(Z 1).re| < ρ_box / 2 ∧ |(Z 1).im| < ρ_box / 2 ∧
    |(Z 2).re| < ρ_box / 2 ∧ |(Z 2).im| < ρ_box / 2 ∧
    |(Z 3).re| < ρ_box / 2 ∧ |(Z 3).im - p53_y3 (13 / 200)| < ρ_box / 2 ∧
    |(Z 4).re| < ρ_box / 2 ∧ -(ρ_box / 2) < (Z 4).im ∧
    (Z 4).im < p53_y4 (13 / 200) + ρ_box / 2 ∧
    |(Z 5).re| < ρ_box / 2 ∧ |(Z 5).im| < ρ_box / 2 }

lemma p53_isOpen_segNhd (α ρ_box : ℝ) : IsOpen (p53_segNhd α ρ_box) := by
  have hre : ∀ j : Fin 6, Continuous fun Z : Fin 6 → ℂ => (Z j).re := fun j =>
    Complex.continuous_re.comp (continuous_apply j)
  have him : ∀ j : Fin 6, Continuous fun Z : Fin 6 → ℂ => (Z j).im := fun j =>
    Complex.continuous_im.comp (continuous_apply j)
  have h0r : IsOpen { Z : Fin 6 → ℂ | |(Z 0).re - Real.log (p53_q (13 / 200))| < ρ_box / 2 } :=
    isOpen_lt ((hre 0).sub continuous_const).abs continuous_const
  have h0i : IsOpen { Z : Fin 6 → ℂ | |(Z 0).im - α| < ρ_box / 2 } :=
    isOpen_lt ((him 0).sub continuous_const).abs continuous_const
  have h1r : IsOpen { Z : Fin 6 → ℂ | |(Z 1).re| < ρ_box / 2 } :=
    isOpen_lt (hre 1).abs continuous_const
  have h1i : IsOpen { Z : Fin 6 → ℂ | |(Z 1).im| < ρ_box / 2 } :=
    isOpen_lt (him 1).abs continuous_const
  have h2r : IsOpen { Z : Fin 6 → ℂ | |(Z 2).re| < ρ_box / 2 } :=
    isOpen_lt (hre 2).abs continuous_const
  have h2i : IsOpen { Z : Fin 6 → ℂ | |(Z 2).im| < ρ_box / 2 } :=
    isOpen_lt (him 2).abs continuous_const
  have h3r : IsOpen { Z : Fin 6 → ℂ | |(Z 3).re| < ρ_box / 2 } :=
    isOpen_lt (hre 3).abs continuous_const
  have h3i : IsOpen { Z : Fin 6 → ℂ | |(Z 3).im - p53_y3 (13 / 200)| < ρ_box / 2 } :=
    isOpen_lt ((him 3).sub continuous_const).abs continuous_const
  have h4r : IsOpen { Z : Fin 6 → ℂ | |(Z 4).re| < ρ_box / 2 } :=
    isOpen_lt (hre 4).abs continuous_const
  have h4il : IsOpen { Z : Fin 6 → ℂ | -(ρ_box / 2) < (Z 4).im } :=
    isOpen_lt continuous_const (him 4)
  have h4ir : IsOpen { Z : Fin 6 → ℂ | (Z 4).im < p53_y4 (13 / 200) + ρ_box / 2 } :=
    isOpen_lt (him 4) continuous_const
  have h5r : IsOpen { Z : Fin 6 → ℂ | |(Z 5).re| < ρ_box / 2 } :=
    isOpen_lt (hre 5).abs continuous_const
  have h5i : IsOpen { Z : Fin 6 → ℂ | |(Z 5).im| < ρ_box / 2 } :=
    isOpen_lt (him 5).abs continuous_const
  exact h0r.inter (h0i.inter (h1r.inter (h1i.inter (h2r.inter (h2i.inter
    (h3r.inter (h3i.inter (h4r.inter (h4il.inter (h4ir.inter (h5r.inter h5i)))))))))))

lemma p53_convex_segNhd (α ρ_box : ℝ) : Convex ℝ (p53_segNhd α ρ_box) := by
  intro x hx y hy a b ha hb hab
  have hre : ∀ j : Fin 6, ((a • x + b • y) j).re = a * (x j).re + b * (y j).re := fun j => by
    simp [Complex.real_smul]
  have him : ∀ j : Fin 6, ((a • x + b • y) j).im = a * (x j).im + b * (y j).im := fun j => by
    simp [Complex.real_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hre 0]; exact p53_abs_convex_comb ha hb hab hx.1 hy.1
  · rw [him 0]; exact p53_abs_convex_comb ha hb hab hx.2.1 hy.2.1
  · rw [hre 1]; exact p53_abs_convex_comb_zero ha hb hab hx.2.2.1 hy.2.2.1
  · rw [him 1]; exact p53_abs_convex_comb_zero ha hb hab hx.2.2.2.1 hy.2.2.2.1
  · rw [hre 2]; exact p53_abs_convex_comb_zero ha hb hab hx.2.2.2.2.1 hy.2.2.2.2.1
  · rw [him 2]; exact p53_abs_convex_comb_zero ha hb hab hx.2.2.2.2.2.1 hy.2.2.2.2.2.1
  · rw [hre 3]; exact p53_abs_convex_comb_zero ha hb hab hx.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.1
  · rw [him 3]; exact p53_abs_convex_comb ha hb hab hx.2.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2.1
  · rw [hre 4]; exact p53_abs_convex_comb_zero ha hb hab hx.2.2.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2.2.1
  · rw [him 4]
    have hx' : -(ρ_box / 2) < (x 4).im := hx.2.2.2.2.2.2.2.2.2.1
    have hy' : -(ρ_box / 2) < (y 4).im := hy.2.2.2.2.2.2.2.2.2.1
    have hsum : a * (-(ρ_box / 2)) + b * (-(ρ_box / 2)) = -(ρ_box / 2) := by
      linear_combination -(ρ_box / 2) * hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha1 : a * (-(ρ_box / 2)) < a * (x 4).im := mul_lt_mul_of_pos_left hx' ha_pos
      have hb1 : b * (-(ρ_box / 2)) ≤ b * (y 4).im := mul_le_mul_of_nonneg_left hy'.le hb
      linarith
  · rw [him 4]
    have hx' : (x 4).im < p53_y4 (13 / 200) + ρ_box / 2 := hx.2.2.2.2.2.2.2.2.2.2.1
    have hy' : (y 4).im < p53_y4 (13 / 200) + ρ_box / 2 := hy.2.2.2.2.2.2.2.2.2.2.1
    have hsum : a * (p53_y4 (13 / 200) + ρ_box / 2) + b * (p53_y4 (13 / 200) + ρ_box / 2) =
        p53_y4 (13 / 200) + ρ_box / 2 := by
      linear_combination (p53_y4 (13 / 200) + ρ_box / 2) * hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha1 : a * (x 4).im < a * (p53_y4 (13 / 200) + ρ_box / 2) :=
        mul_lt_mul_of_pos_left hx' ha_pos
      have hb1 : b * (y 4).im ≤ b * (p53_y4 (13 / 200) + ρ_box / 2) :=
        mul_le_mul_of_nonneg_left hy'.le hb
      linarith
  · rw [hre 5]; exact p53_abs_convex_comb_zero ha hb hab hx.2.2.2.2.2.2.2.2.2.2.2.1
      hy.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [him 5]; exact p53_abs_convex_comb_zero ha hb hab hx.2.2.2.2.2.2.2.2.2.2.2.2
      hy.2.2.2.2.2.2.2.2.2.2.2.2

lemma p53_segPt_mem_segNhd {α ρ_box t : ℝ} (hρ : 0 < ρ_box) (ht0 : 0 ≤ t)
    (ht1 : t ≤ p53_y4 (13 / 200)) : p53_segPt α t ∈ p53_segNhd α ρ_box := by
  have h2 : 0 < ρ_box / 2 := half_pos hρ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [p53_segPt, Complex.add_re, Complex.ofReal_re, Complex.mul_re] using h2
  · simpa [p53_segPt, Complex.add_im, Complex.ofReal_im, Complex.mul_im] using h2
  · simpa [p53_segPt] using h2
  · simpa [p53_segPt] using h2
  · simpa [p53_segPt] using h2
  · simpa [p53_segPt] using h2
  · simpa [p53_segPt] using h2
  · simpa [p53_segPt, Complex.mul_im] using h2
  · simpa [p53_segPt] using h2
  · simp [p53_segPt]; linarith
  · simp [p53_segPt]; linarith
  · simpa [p53_segPt] using h2
  · simpa [p53_segPt] using h2

lemma p53_segNhd_dist_segPt {α ρ_box : ℝ} {Z : Fin 6 → ℂ} (hZ : Z ∈ p53_segNhd α ρ_box) :
    let t₀ := min (max (Z 4).im 0) (p53_y4 (13 / 200))
    0 ≤ t₀ ∧ t₀ ≤ p53_y4 (13 / 200) ∧ ∀ j : Fin 6, ‖Z j - p53_segPt α t₀ j‖ < ρ_box := by
  have hy4_pos : 0 < p53_y4 (13 / 200) :=
    (p53_y3_y4_bounds (by norm_num : (0 : ℝ) ≤ 13 / 200) le_rfl).2.1
  let t₀ : ℝ := min (max (Z 4).im 0) (p53_y4 (13 / 200))
  have ht0 : 0 ≤ t₀ := le_min (le_max_right _ _) hy4_pos.le
  have ht1 : t₀ ≤ p53_y4 (13 / 200) := min_le_right _ _
  have h4im : |(Z 4).im - t₀| < ρ_box / 2 := by
    have hρ2 : 0 < ρ_box / 2 := (abs_nonneg _).trans_lt hZ.1
    have hl : -(ρ_box / 2) < (Z 4).im := hZ.2.2.2.2.2.2.2.2.2.1
    have hr : (Z 4).im < p53_y4 (13 / 200) + ρ_box / 2 := hZ.2.2.2.2.2.2.2.2.2.2.1
    by_cases hneg : (Z 4).im ≤ 0
    · have ht0' : t₀ = 0 := by
        dsimp [t₀]; rw [max_eq_right hneg, min_eq_left hy4_pos.le]
      rw [ht0', sub_zero, abs_of_nonpos hneg]
      linarith
    · by_cases hbig : p53_y4 (13 / 200) ≤ (Z 4).im
      · have ht0' : t₀ = p53_y4 (13 / 200) := by
          dsimp [t₀]; rw [max_eq_left (by linarith), min_eq_right hbig]
        rw [ht0', abs_of_nonneg (sub_nonneg.mpr hbig)]
        linarith
      · have ht0' : t₀ = (Z 4).im := by
          dsimp [t₀]; rw [max_eq_left (by linarith), min_eq_left (by linarith)]
        rw [ht0', sub_self, abs_zero]
        exact hρ2
  refine ⟨ht0, ht1, fun j => ?_⟩
  refine (p53_norm_le_abs_re_add_abs_im (Z j - p53_segPt α t₀ j)).trans_lt ?_
  rcases p53_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · have hre : |(Z 0 - p53_segPt α t₀ 0).re| < ρ_box / 2 := by
      simpa [p53_segPt, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re] using
        hZ.1
    have him : |(Z 0 - p53_segPt α t₀ 0).im| < ρ_box / 2 := by
      simpa [p53_segPt, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im]
        using hZ.2.1
    linarith
  · have hre : |(Z 1 - p53_segPt α t₀ 1).re| < ρ_box / 2 := by
      simpa [p53_segPt] using hZ.2.2.1
    have him : |(Z 1 - p53_segPt α t₀ 1).im| < ρ_box / 2 := by
      simpa [p53_segPt] using hZ.2.2.2.1
    linarith
  · have hre : |(Z 2 - p53_segPt α t₀ 2).re| < ρ_box / 2 := by
      simpa [p53_segPt] using hZ.2.2.2.2.1
    have him : |(Z 2 - p53_segPt α t₀ 2).im| < ρ_box / 2 := by
      simpa [p53_segPt] using hZ.2.2.2.2.2.1
    linarith
  · have hre : |(Z 3 - p53_segPt α t₀ 3).re| < ρ_box / 2 := by
      simpa [p53_segPt, Complex.sub_re, Complex.mul_re] using hZ.2.2.2.2.2.2.1
    have him : |(Z 3 - p53_segPt α t₀ 3).im| < ρ_box / 2 := by
      simpa [p53_segPt, Complex.sub_im, Complex.mul_im] using hZ.2.2.2.2.2.2.2.1
    linarith
  · have hre : |(Z 4 - p53_segPt α t₀ 4).re| < ρ_box / 2 := by
      simpa [p53_segPt, Complex.sub_re, Complex.mul_re] using hZ.2.2.2.2.2.2.2.2.1
    have him : |(Z 4 - p53_segPt α t₀ 4).im| < ρ_box / 2 := by
      simpa [p53_segPt, Complex.sub_im, Complex.mul_im] using h4im
    linarith
  · have hre : |(Z 5 - p53_segPt α t₀ 5).re| < ρ_box / 2 := by
      simpa [p53_segPt] using hZ.2.2.2.2.2.2.2.2.2.2.2.1
    have him : |(Z 5 - p53_segPt α t₀ 5).im| < ρ_box / 2 := by
      simpa [p53_segPt] using hZ.2.2.2.2.2.2.2.2.2.2.2.2
    linarith


end

end QFT
