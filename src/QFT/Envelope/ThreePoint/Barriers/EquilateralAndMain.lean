import QFT.Envelope.ThreePoint.Trimming
import QFT.Envelope.ThreePoint.Barriers.B3LogTube

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma s62B3Coord_sound {uc tau e0 : S62C} {sc rs da remu dh erre0 bd : Int}
    (k : Fin 3) (hsc0 : 0 ≤ sc) (hsc_hi : sc ≤ 1001000)
    (hrs0 : 0 ≤ rs) (hda0 : 0 ≤ da)
    (hremu0 : 0 ≤ remu)
    {ru : Int} (hru0 : 0 ≤ ru)
    (hdh_eq : dh = (75 * rs) / 100 + (120 * ru) / 100 + 30) (hdh_hi : dh ≤ 150000)
    (herre0 : erre0 = 600)
    (huc_b : ‖s62ToC uc‖ ≤ 1000001 / 1000000) (htau_b : ‖s62ToC tau‖ ≤ 17 / 10)
    {u : ℂ} (hu_n : ‖u‖ = 1) {δa δs s : ℝ}
    (huc_err : s62Norm1 (u - s62ToC uc) ≤ s62Scale ru)
    (hrem_err : s62Norm1 (u - s62ToC uc - (δa : ℂ) * s62ToC tau) ≤ s62Scale remu)
    (hδa : |δa| ≤ s62Scale da) (hδs : |δs| ≤ s62Scale rs)
    (hs_eq : s = s62Scale sc + δs) (hs0 : 0 ≤ s) (hs_hi : s ≤ 10005 / 10000)
    (he0_err : s62Norm1 ((-65 : ℂ) * Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) *
      Complex.I) - s62ToC e0) ≤ s62Scale erre0)
    {wck wsk wak : S62C} {e2k : Int}
    (hk_res : s62B3Coord uc tau e0 sc rs da remu dh erre0 bd k.1 = some (wck, wsk, wak, e2k)) :
    let W_sp : ℂ := (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) *
      b3CayleySq ((s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u))
    s62Norm1 (W_sp - (s62ToC wck + (δs : ℂ) * s62ToC wsk + (δa : ℂ) * s62ToC wak)) ≤
      s62Scale (e2k - 4) ∧ 4 ≤ e2k := by
  intro W_sp
  let c1 : S62C := (-135000, -445000)
  let c2 : S62C := (-10000, 135000)
  let c3 : S62C := (-90000, 95000)
  let u1 := s62CmulD (s62OmPow k.1) uc
  let u12 := s62CmulD u1 u1
  let u13 := s62CmulD u12 u1
  let p0 := s62Cadd (s62CmulD c1 u1) (s62Cadd (s62CmulD c2 u12) (s62CmulD c3 u13))
  let dp := s62Cadd c1 (s62Cadd (s62CmulD (-20000, 270000) u1)
    (s62CmulD (-270000, 285000) u12))
  let p1 := s62CmulD dp (s62CmulD (s62OmPow k.1) tau)
  let hk : S62C := ((sc * p0.1) / s62D, (sc * p0.2) / s62D)
  let mh := s62MulMu0 hk
  let cmh := s62MulConjMu0 hk
  let num : S62C := (s62D + mh.1, mh.2)
  let den : S62C := (s62D - cmh.1, -cmh.2)
  let dn2 := den.1 * den.1 + den.2 * den.2
  dsimp [s62B3Coord] at hk_res
  split_ifs at hk_res with hdn hdenlb
  cases hk_res
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hdn hdenlb
  have hdn2_lo : s62D * s62D / 10 ≤
      (s62D - (s62MulConjMu0 hk).1) * (s62D - (s62MulConjMu0 hk).1) +
        (-(s62MulConjMu0 hk).2) * (-(s62MulConjMu0 hk).2) := hdn.1.1.1
  have hbd_nn : 0 ≤ bd := hdn.1.1.2
  have hbd_sq : bd * bd ≤
      (s62D - (s62MulConjMu0 hk).1) * (s62D - (s62MulConjMu0 hk).1) +
        (-(s62MulConjMu0 hk).2) * (-(s62MulConjMu0 hk).2) := hdn.1.2
  let denlb := bd - dh - 10
  have hdenlb_lo : 150000 ≤ bd - dh - 10 := hdenlb
  have hD : (0 : Int) < s62D := by decide
  have hdh_nn : 0 ≤ dh := by
    have h1 : 0 ≤ (75 * rs) / 100 := Int.ediv_nonneg (by omega) (by decide)
    have h2 : 0 ≤ (120 * ru) / 100 := Int.ediv_nonneg (by omega) (by decide)
    omega
  have hrs_ub : rs ≤ 200001 := by
    have h2 : 0 ≤ (120 * ru) / 100 := Int.ediv_nonneg (by omega) (by decide)
    have h75 : (75 * rs) / 100 ≤ 150000 := by omega
    omega
  let invden : S62C := ((den.1 * s62D) * s62D / dn2, (-den.2 * s62D) * s62D / dn2)
  let q := s62CmulD num invden
  let f0 := s62CmulD q q
  let invden2 := s62CmulD invden invden
  let invden3 := s62CmulD invden2 invden
  let cmu := (6636 * s62D) / 3341
  let dfdh := s62CmulD ((cmu * num.1) / s62D, (cmu * num.2) / s62D) invden3
  let wck_v := s62CmulD e0 f0
  let itf0 : S62C := (-(2103500 * f0.2) / s62D, (2103500 * f0.1) / s62D)
  let wsk_v := s62CmulD e0 (s62Cadd itf0 (s62CmulD dfdh p0))
  let scP1 : S62C := ((sc * p1.1) / s62D, (sc * p1.2) / s62D)
  let wak_v := s62CmulD e0 (s62CmulD dfdh scP1)
  let inv1 := (s62D * s62D) / denlb + 1
  let inv2 := (inv1 * inv1) / s62D + 1
  let inv3 := (inv2 * inv1) / s62D + 1
  let inv4 := (inv2 * inv2) / s62D + 1
  let errwc := (erre0 * s62CL1 f0) / s62D + (20000 * max s62D inv3) / s62D + 500
  let errws := (erre0 * (s62CL1 f0 * 3 + s62CL1 (s62CmulD dfdh p0))) / s62D +
    (93 * 2500 * s62CL1 f0) / s62D + (30000 * max s62D inv4) / s62D + 500
  let errwa := (erre0 * s62CL1 (s62CmulD dfdh scP1)) / s62D +
    (50000 * max s62D inv4) / s62D + 500
  let quadh := (900 * inv4 * ((dh * dh) / s62D + 1)) / s62D
  let quads := (2000 * inv3 * ((rs * rs) / s62D + (dh * dh) / s62D + remu + 2)) / s62D
  change s62Norm1 (W_sp - (s62ToC wck_v + (δs : ℂ) * s62ToC wsk_v + (δa : ℂ) * s62ToC wak_v)) ≤
      s62Scale (quadh + quads + errwc + (errws * rs + errwa * da) / s62D + 500 - 4) ∧
    4 ≤ quadh + quads + errwc + (errws * rs + errwa * da) / s62D + 500
  let v0 : ℂ := s62Omega ^ (k : ℕ) * s62ToC uc
  let v : ℂ := s62Omega ^ (k : ℕ) * u
  have hp_v0 := s62B3_p0_p1_err uc tau k huc_b htau_b
  have hv_n : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul, hu_n]
  have hv0_n : ‖v0‖ ≤ 1000001 / 1000000 := by
    dsimp [v0]; rw [norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul]; exact huc_b
  have hvv0 : ‖v - v0‖ ≤ s62Scale ru := by
    have heq : v - v0 = s62Omega ^ (k : ℕ) * (u - s62ToC uc) := by dsimp [v, v0]; ring
    rw [heq, norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul]
    exact (s62_norm_le_norm1 _).trans huc_err
  have hsc_nn : 0 ≤ s62Scale sc := s62Scale_nonneg hsc0
  have hsc_ub : s62Scale sc ≤ 1001 / 1000 := by
    have : (sc : ℝ) ≤ 1001000 := by exact_mod_cast hsc_hi
    dsimp [s62Scale]; linarith only [this]
  have hhk_eq : ‖s62ToC hk - s62Scale sc * s62ToC p0‖ ≤ 3 / 2000000 := by
    have ha1 := s62_abs_ediv_sub_le (n := sc * p0.1) hD
    have ha2 := s62_abs_ediv_sub_le (n := sc * p0.2) hD
    have hre' : |(s62ToC hk - s62Scale sc * s62ToC p0).re| ≤ 1 / 1000000 := by
      have heq : (s62ToC hk - s62Scale sc * s62ToC p0).re =
          ((((sc * p0.1) / s62D : Int) : ℝ) - ((sc * p0.1 : Int) : ℝ) / (s62D : ℝ)) /
            1000000 := by
        dsimp [hk, s62ToC, s62Scale, s62D]; simp; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
      exact div_le_div_of_nonneg_right ha1 (by norm_num)
    have him' : |(s62ToC hk - s62Scale sc * s62ToC p0).im| ≤ 1 / 1000000 := by
      have heq : (s62ToC hk - s62Scale sc * s62ToC p0).im =
          ((((sc * p0.2) / s62D : Int) : ℝ) - ((sc * p0.2 : Int) : ℝ) / (s62D : ℝ)) /
            1000000 := by
        dsimp [hk, s62ToC, s62Scale, s62D]; simp; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
      exact div_le_div_of_nonneg_right ha2 (by norm_num)
    exact (s62_norm_of_re_im_le (by norm_num) hre' him').trans (by norm_num)
  let hc : ℂ := s62ToC hk
  let h : ℂ := (s : ℂ) * b3PolyP v
  have hhc_n : ‖hc‖ ≤ 742 / 1000 := by
    have hp0_n : ‖s62ToC p0‖ ≤ 74 / 100 + 11 / 1000000 := by
      have ht := norm_add_le (s62ToC p0 - b3PolyP v0) (b3PolyP v0)
      have hid : s62ToC p0 = (s62ToC p0 - b3PolyP v0) + b3PolyP v0 := by ring
      rw [← hid] at ht; linarith only [ht, hp_v0.1, hp_v0.2.1]
    have ht := norm_add_le (s62ToC hk - s62Scale sc * s62ToC p0)
      ((s62Scale sc : ℂ) * s62ToC p0)
    have hid : s62ToC hk = (s62ToC hk - s62Scale sc * s62ToC p0) +
        (s62Scale sc : ℂ) * s62ToC p0 := by ring
    rw [← hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsc_nn] at ht
    have hm := mul_le_mul hsc_ub hp0_n (norm_nonneg _) (by positivity)
    dsimp [hc]; linarith only [ht, hhk_eq, hm]
  have hca := s62B3_cayley_approx hhc_n hdn2_lo hbd_nn hbd_sq hdh_nn hdenlb_lo
  obtain ⟨hf0_e, hdfdh_e, hinv1_nn, hinv2_nn, hinv3_nn, hinv4_nn, hBhc_lb, hBhc_ne, hAhc_ub,
    hinv1_ub, hinv2_mul, hinv3_mul, hinv4_mul, hinv2_3, hm3_m4, hinv4_inv3, hinv3_ub, hinv4_ub,
    hdf_hc_b, hf_hc_b⟩ := hca
  have he2k_nn : 500 ≤ quadh + quads + errwc + (errws * rs + errwa * da) / s62D + 500 := by
    have hq1 : 0 ≤ quadh := Int.ediv_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hinv4_nn)
      (by have := Int.ediv_nonneg (Int.mul_nonneg hdh_nn hdh_nn) hD.le; linarith)) hD.le
    have hq2 : 0 ≤ quads := Int.ediv_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hinv3_nn)
      (by have ha := Int.ediv_nonneg (Int.mul_nonneg hrs0 hrs0) hD.le
          have hb := Int.ediv_nonneg (Int.mul_nonneg hdh_nn hdh_nn) hD.le
          linarith)) hD.le
    have hw1 : 0 ≤ errwc := by
      have ha := Int.ediv_nonneg (Int.mul_nonneg (by omega : 0 ≤ erre0) (s62_cl1_nonneg f0)) hD.le
      have hb := Int.ediv_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 20000)
        (le_max_of_le_left hD.le : 0 ≤ max s62D inv3)) hD.le
      dsimp [errwc]; linarith
    have hw2 : 0 ≤ errws := by
      have hcl_sum : 0 ≤ s62CL1 f0 * 3 + s62CL1 (s62CmulD dfdh p0) := by
        have h1 := s62_cl1_nonneg f0
        have h2 := s62_cl1_nonneg (s62CmulD dfdh p0)
        linarith only [h1, h2]
      have ha := Int.ediv_nonneg (Int.mul_nonneg (by omega : 0 ≤ erre0) hcl_sum) hD.le
      have hb : 0 ≤ (232500 * s62CL1 f0) / s62D :=
        Int.ediv_nonneg (Int.mul_nonneg (by decide) (s62_cl1_nonneg f0)) hD.le
      have hc' := Int.ediv_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 30000)
        (le_max_of_le_left hD.le : 0 ≤ max s62D inv4)) hD.le
      dsimp [errws]; linarith only [ha, hb, hc']
    have hw3 : 0 ≤ errwa := by
      have ha := Int.ediv_nonneg (Int.mul_nonneg (by omega : 0 ≤ erre0)
        (s62_cl1_nonneg (s62CmulD dfdh scP1))) hD.le
      have hb := Int.ediv_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 50000)
        (le_max_of_le_left hD.le : 0 ≤ max s62D inv4)) hD.le
      dsimp [errwa]; linarith
    have hw4 := Int.ediv_nonneg (Int.add_nonneg (Int.mul_nonneg hw2 hrs0)
      (Int.mul_nonneg hw3 hda0)) hD.le
    linarith only [hq1, hq2, hw1, hw4]
  refine ⟨?_, by linarith only [he2k_nn]⟩
  have hpv_b : ‖b3PolyP v‖ ≤ 74 / 100 := b3_polyP_bound (by rw [hv_n]; norm_num)
  have hdp_vv0 : ‖b3PolyP v - b3PolyP v0‖ ≤ (119 / 100 : ℝ) * s62Scale ru :=
    b3_polyP_diff_le hv_n hv0_n hvv0
  have hh_hc : ‖h - hc‖ ≤ s62Scale dh := by
    have hid : h - hc = (δs : ℂ) * b3PolyP v + (s62Scale sc : ℂ) * (b3PolyP v - b3PolyP v0) +
        ((s62Scale sc : ℂ) * (b3PolyP v0 - s62ToC p0) -
          (s62ToC hk - (s62Scale sc : ℂ) * s62ToC p0)) := by
      dsimp [h, hc]; rw [hs_eq]; push_cast; ring
    have t1 := norm_add_le ((δs : ℂ) * b3PolyP v + (s62Scale sc : ℂ) * (b3PolyP v - b3PolyP v0))
      ((s62Scale sc : ℂ) * (b3PolyP v0 - s62ToC p0) -
        (s62ToC hk - (s62Scale sc : ℂ) * s62ToC p0))
    have t2 := norm_add_le ((δs : ℂ) * b3PolyP v) ((s62Scale sc : ℂ) * (b3PolyP v - b3PolyP v0))
    have t3 := norm_sub_le ((s62Scale sc : ℂ) * (b3PolyP v0 - s62ToC p0))
      (s62ToC hk - (s62Scale sc : ℂ) * s62ToC p0)
    rw [← hid] at t1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at t2
    have hnorm_sc : ‖(s62Scale sc : ℂ)‖ = s62Scale sc := by
      rw [Complex.norm_real, Real.norm_of_nonneg hsc_nn]
    have p1' : |δs| * ‖b3PolyP v‖ ≤ (74 / 100 : ℝ) * s62Scale rs := by
      have hm := mul_le_mul hδs hpv_b (norm_nonneg _) (s62Scale_nonneg hrs0)
      linarith only [hm]
    have p2' : ‖(s62Scale sc : ℂ) * (b3PolyP v - b3PolyP v0)‖ ≤ (120 / 100 : ℝ) * s62Scale ru := by
      rw [norm_mul, hnorm_sc]
      have hm := mul_le_mul hsc_ub hdp_vv0 (norm_nonneg _) (by positivity)
      linarith only [hm, s62Scale_nonneg hru0]
    have p3' : ‖(s62Scale sc : ℂ) * (b3PolyP v0 - s62ToC p0)‖ ≤ 12 / 1000000 := by
      rw [norm_mul, hnorm_sc, norm_sub_rev]
      have hm := mul_le_mul hsc_ub hp_v0.1 (norm_nonneg _) (by positivity)
      linarith only [hm]
    have hrs_ed := s62_abs_ediv_sub_le (n := 75 * rs) (by decide : (0 : Int) < 100)
    have hru_ed := s62_abs_ediv_sub_le (n := 120 * ru) (by decide : (0 : Int) < 100)
    have hrs_lo : (75 * (rs : ℝ) / 100 - 1) / 1000000 ≤ s62Scale ((75 * rs) / 100) := by
      have h := div_le_div_of_nonneg_right (abs_le.mp hrs_ed).1
        (by norm_num : (0 : ℝ) ≤ 1000000)
      dsimp [s62Scale]; push_cast at h ⊢; linarith only [h]
    have hru_lo : (120 * (ru : ℝ) / 100 - 1) / 1000000 ≤ s62Scale ((120 * ru) / 100) := by
      have h := div_le_div_of_nonneg_right (abs_le.mp hru_ed).1
        (by norm_num : (0 : ℝ) ≤ 1000000)
      dsimp [s62Scale]; push_cast at h ⊢; linarith only [h]
    have hdh_lo : s62Scale ((75 * rs) / 100) + s62Scale ((120 * ru) / 100) + 30 / 1000000 =
        s62Scale dh := by
      rw [hdh_eq]; dsimp [s62Scale]; push_cast; ring
    have hrs0_r : (0 : ℝ) ≤ (rs : ℝ) := by exact_mod_cast hrs0
    dsimp [s62Scale, hc] at t1 t2 t3 hrs_lo hru_lo p1' p2' p3' hdh_lo hhk_eq ⊢
    push_cast at t1 t2 t3 hrs_lo hru_lo p1' p2' p3' hdh_lo hhk_eq ⊢
    linarith only [t1, t2, t3, p1', p2', p3', hhk_eq, hrs_lo, hru_lo, hdh_lo, hrs0_r]
  let B : ℂ → ℂ := fun z => 1 - starRingEnd ℂ b3Mu0 * z
  have hBh_lb : s62Scale denlb ≤ ‖B h‖ := by
    have htri : ‖B hc‖ - ‖B hc - B h‖ ≤ ‖B h‖ := by
      have hid : B hc = (B hc - B h) + B h := by ring
      have ht := norm_add_le (B hc - B h) (B h)
      rw [← hid] at ht; linarith only [ht]
    have hBdiff : ‖B hc - B h‖ = ‖h - hc‖ := by
      have heq : B hc - B h = starRingEnd ℂ b3Mu0 * (h - hc) := by dsimp [B]; ring
      rw [heq, norm_mul, Complex.norm_conj, b3_mu0_norm_sq.2, one_mul]
    have hdh_nn_r : (0 : ℝ) ≤ (dh : ℝ) := by exact_mod_cast hdh_nn
    have hsub : s62Scale denlb ≤ s62Scale bd - s62Scale 2 - s62Scale dh := by
      dsimp [denlb, s62Scale]; push_cast; linarith only [hdh_nn_r]
    have hBhc_tight : s62Scale bd - s62Scale 2 ≤ ‖B hc‖ := by
      have hden_lb' : s62Scale bd ≤ ‖s62ToC den‖ := by
        have h1 : (s62Scale bd) ^ 2 ≤ ‖s62ToC den‖ ^ 2 := by
          have hdn_eq : dn2 = (den.1 : Int) * den.1 + den.2 * den.2 := rfl
          have hsq : (bd : ℝ) ^ 2 ≤ (den.1 : ℝ) ^ 2 + (den.2 : ℝ) ^ 2 := by
            exact_mod_cast (by nlinarith only [hbd_sq, hdn_eq] : bd ^ 2 ≤ den.1 ^ 2 + den.2 ^ 2)
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp [s62ToC, s62Scale]; linarith only [hsq]
        nlinarith only [h1, norm_nonneg (s62ToC den), s62Scale_nonneg (by omega : 0 ≤ bd)]
      have herr_d : ‖s62ToC den - B hc‖ ≤ s62Scale 2 := by
        have hc_eq : s62ToC den - B hc = -(s62ToC cmh - starRingEnd ℂ b3Mu0 * hc) := by
          have h1 : s62ToC den = 1 - s62ToC cmh := by
            apply Complex.ext <;> simp [den, s62ToC, s62Scale, s62D] <;> ring
          dsimp [B]; rw [h1]; ring
        rw [hc_eq, norm_neg]
        dsimp [s62Scale]; exact (b3_cmul_mu0_norm hk).2.trans (by norm_num)
      have ht2 : ‖s62ToC den‖ - ‖s62ToC den - B hc‖ ≤ ‖B hc‖ := by
        have hid : s62ToC den = (s62ToC den - B hc) + B hc := by ring
        have ht := norm_add_le (s62ToC den - B hc) (B hc)
        rw [← hid] at ht; linarith only [ht]
      linarith only [ht2, hden_lb', herr_d]
    linarith only [htri, hBdiff, hh_hc, hBhc_tight, hsub]
  have hdl_pos : 0 < s62Scale denlb := by
    dsimp [s62Scale]; have : (150000 : ℝ) ≤ (denlb : ℝ) := by exact_mod_cast hdenlb_lo
    linarith only [this]
  have hBh_ne : B h ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hBh_lb; linarith only [hdl_pos, hBh_lb]
  let e0_exact : ℂ := (-65 : ℂ) * Complex.exp (((s62Scale sc * b3ThetaEq : ℝ) : ℂ) * Complex.I)
  have he0_n : ‖e0_exact‖ = 65 := by
    dsimp [e0_exact]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
  let f_hc : ℂ := b3CayleySq hc
  let df_hc : ℂ := 2 * (b3Mu0 + starRingEnd ℂ b3Mu0) * (1 + b3Mu0 * hc) / B hc ^ 3
  have hdf_n_ub : ‖s62ToC dfdh‖ ≤ (35 / 10 : ℝ) * s62Scale inv3 + 1 := by
    have ht := norm_add_le (s62ToC dfdh - df_hc) df_hc
    have hid' : s62ToC dfdh = (s62ToC dfdh - df_hc) + df_hc := by ring
    rw [← hid'] at ht
    have hm4_ub : max 1 (s62Scale inv4) ≤ 2200 := max_le (by norm_num) hinv4_ub
    linarith only [ht, hdfdh_e, hdf_hc_b, hm4_ub]
  have hwc_part := s62B3Coord_wc_part herre0 hf0_e he0_n he0_err
  have hwsk_part := s62B3Coord_wsk_part k herre0 hinv3_nn hinv4_nn hf0_e hdfdh_e hdf_n_ub
    hp_v0.1 hp_v0.2.1 hm3_m4 he0_n he0_err
  have hwak_part := s62B3Coord_wak_part k hsc0 hsc_hi herre0 hinv3_nn hinv4_nn htau_b
    hdfdh_e hdf_n_ub hp_v0.2.2.1 hp_v0.2.2.2 hm3_m4 he0_n he0_err
  have hrem_quad := s62B3Coord_rem_quad k hsc0 hsc_hi hrs0 hrs_ub hdh_nn hdh_eq hru0 hremu0
    hinv1_nn hinv2_nn hinv3_nn hinv4_nn hu_n huc_b huc_err hrem_err hδs hs_eq hs0 hs_hi
    hhc_n hh_hc hhk_eq hp_v0.1 hdl_pos hBh_lb hBhc_lb hBh_ne hBhc_ne hinv1_ub hinv2_mul
    hinv3_mul hinv4_mul hinv2_3 hinv3_ub hp_v0.2.2.2 hf_hc_b hdf_hc_b
  let dp_v0_tau : ℂ := b3PolyDP v0 * (s62Omega ^ (k : ℕ) * s62ToC tau)
  have hid_final : W_sp - (s62ToC wck_v + (δs : ℂ) * s62ToC wsk_v + (δa : ℂ) * s62ToC wak_v) =
      (W_sp - (e0_exact * f_hc +
        (δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0)) +
        (δa : ℂ) * (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau))))) +
      (e0_exact * f_hc - s62ToC wck_v) +
      (δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0) -
        s62ToC wsk_v) +
      (δa : ℂ) * (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau)) - s62ToC wak_v) := by
    ring
  rw [hid_final]
  have t1 := s62_norm1_add
    ((W_sp - (e0_exact * f_hc +
      (δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0)) +
      (δa : ℂ) * (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau))))) +
      (e0_exact * f_hc - s62ToC wck_v) +
      (δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0) -
        s62ToC wsk_v))
    ((δa : ℂ) * (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau)) - s62ToC wak_v))
  have t2 := s62_norm1_add
    ((W_sp - (e0_exact * f_hc +
      (δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0)) +
      (δa : ℂ) * (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau))))) +
      (e0_exact * f_hc - s62ToC wck_v))
    ((δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0) -
      s62ToC wsk_v))
  have t3 := s62_norm1_add
    (W_sp - (e0_exact * f_hc +
      (δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0)) +
      (δa : ℂ) * (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau)))))
    (e0_exact * f_hc - s62ToC wck_v)
  have hds_m : s62Norm1 ((δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc +
      df_hc * b3PolyP v0) - s62ToC wsk_v)) ≤ s62Scale ((errws * rs) / s62D + 1) := by
    rw [s62_norm1_ofReal_mul]
    exact (mul_le_mul hδs hwsk_part (s62_norm1_nonneg _) (s62Scale_nonneg hrs0)).trans
      (by rw [mul_comm]; exact s62_scale_mul_div_le errws rs)
  have hda_m : s62Norm1 ((δa : ℂ) * (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau)) -
      s62ToC wak_v)) ≤ s62Scale ((errwa * da) / s62D + 1) := by
    rw [s62_norm1_ofReal_mul]
    exact (mul_le_mul hδa hwak_part (s62_norm1_nonneg _) (s62Scale_nonneg hda0)).trans
      (by rw [mul_comm]; exact s62_scale_mul_div_le errwa da)
  have hwc_rem : s62Norm1 (e0_exact * f_hc - s62ToC wck_v) +
      s62Norm1 (W_sp - (e0_exact * f_hc +
        (δs : ℂ) * (e0_exact * (((b3ThetaEq : ℂ) * Complex.I) * f_hc + df_hc * b3PolyP v0)) +
        (δa : ℂ) * (e0_exact * (df_hc * ((s62Scale sc : ℂ) * dp_v0_tau))))) ≤
      s62Scale errwc + s62Scale (quadh + quads + 5) := by
    have hsum := add_le_add hwc_part hrem_quad
    linarith only [hsum]
  have hcomb : s62Scale ((errws * rs) / s62D + 1) + s62Scale ((errwa * da) / s62D + 1) ≤
      s62Scale ((errws * rs + errwa * da) / s62D + 5) := by
    have h1 := div_le_div_of_nonneg_right (abs_le.mp (s62_abs_ediv_sub_le (n := errws * rs) hD)).2
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have h2 := div_le_div_of_nonneg_right (abs_le.mp (s62_abs_ediv_sub_le (n := errwa * da) hD)).2
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have h3 := div_le_div_of_nonneg_right
      (abs_le.mp (s62_abs_ediv_sub_le (n := errws * rs + errwa * da) hD)).1
      (by norm_num : (0 : ℝ) ≤ 1000000)
    have hsplit : ((↑errws * ↑rs + ↑errwa * ↑da : ℝ) / 1000000) / 1000000 =
        (↑errws * ↑rs / 1000000 : ℝ) / 1000000 +
          (↑errwa * ↑da / 1000000 : ℝ) / 1000000 := by
      ring
    dsimp [s62Scale, s62D] at h1 h2 h3 ⊢; push_cast at h1 h2 h3 ⊢
    rw [sub_div] at h1 h2 h3
    linarith only [h1, h2, h3, hsplit]
  have hscale_tot : s62Scale errwc + s62Scale (quadh + quads + 5) +
      s62Scale ((errws * rs + errwa * da) / s62D + 5) ≤
      s62Scale (quadh + quads + errwc + (errws * rs + errwa * da) / s62D + 500 - 4) := by
    dsimp [s62Scale, s62D]; push_cast; linarith
  linarith only [t1, t2, t3, hwc_rem, hds_m, hda_m, hcomb, hscale_tot]

private lemma s62B3CheckLeaf_sound {slo shi ch alo ahi bc bd0 bd1 bd2 : Int}
    (hslo_lo : 18000 ≤ slo) (hshi_hi : shi ≤ 100100)
    (hch_nn : 0 ≤ ch) (hch_le : ch ≤ 3) (hlo_le : slo ≤ shi) (halo_le : alo ≤ ahi)
    (halo_lo : -50000 ≤ alo) (hahi_hi : ahi ≤ 80000)
    (hleaf : s62B3CheckLeaf slo shi ch alo ahi bc bd0 bd1 bd2 = true)
    {u : ℂ} (hch : s62InCircleChart ch.toNat u)
    (ha_rng : if ch = 0 ∨ ch = 1 then
        (alo : ℝ) / 100000 ≤ u.re ∧ u.re ≤ (ahi : ℝ) / 100000
      else (alo : ℝ) / 100000 ≤ u.im ∧ u.im ≤ (ahi : ℝ) / 100000)
    {s : ℝ} (hs_rng : (slo : ℝ) / 100000 ≤ s ∧ s ≤ (shi : ℝ) / 100000)
    (hs_hi : s < 10005 / 10000)
    {Z : Fin 3 → ℂ} (hdist : ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < 1 / 10000000000) :
    b3HartogsDisc (invExpMap3 Z) u ∈ globalInvExtDomain3 := by
  dsimp [s62B3CheckLeaf] at hleaf
  split_ifs at hleaf with hbc_b hdiff_b hru_b hdh_b
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbc_b hdiff_b
  simp only [not_lt] at hru_b hdh_b
  have hbc_ge : 500000 ≤ bc := hbc_b.1
  have hdiff_le : s62Abs (s62D * s62D - (5 * (alo + ahi)) ^ 2 - bc ^ 2) ≤ 2 * s62D := by
    rw [sq, sq]; dsimp [s62D] at hdiff_b ⊢; omega
  set sc := 5 * (slo + shi)
  set rs := 5 * (shi - slo)
  set da := 5 * (ahi - alo)
  set remu := (s62CircleRem alo ahi ch bc).1
  set ru := (s62CircleRem alo ahi ch bc).2
  set dh := (75 * rs) / 100 + (120 * ru) / 100 + 30
  set uc := s62EvalUc ch alo ahi bc
  set tau := s62EvalTau ch alo ahi bc
  set ez := s62B3ExpEq32 sc
  set e0 : S62C := (-65 * ez.1, -65 * ez.2)
  cases h0 : s62B3Coord uc tau e0 sc rs da remu dh 600 bd0 0 with
  | none => rw [h0] at hleaf; simp at hleaf
  | some r0 =>
    rcases r0 with ⟨wc0, ws0, wa0, e0k⟩
    cases h1 : s62B3Coord uc tau e0 sc rs da remu dh 600 bd1 1 with
    | none => rw [h0, h1] at hleaf; simp at hleaf
    | some r1 =>
      rcases r1 with ⟨wc1, ws1, wa1, e1k⟩
      cases h2 : s62B3Coord uc tau e0 sc rs da remu dh 600 bd2 2 with
      | none => rw [h0, h1, h2] at hleaf; simp at hleaf
      | some r2 =>
        rcases r2 with ⟨wc2, ws2, wa2, e2k⟩
        rw [h0, h1, h2] at hleaf
        dsimp at hleaf
        have hD : 0 < s62D := by decide
        have hac_hi : s62Abs (5 * (alo + ahi)) ≤ 800000 := by
          dsimp [s62Abs]; split_ifs <;> omega
        have huc_tau := s62B3_uc_tau_bounds (ch := ch) hdiff_le hbc_ge hac_hi
        have hc_approx := s62_circle_param_approx hch hch_nn hch_le hbc_ge halo_le ha_rng
        rcases hc_approx with ⟨δa, hδa_b, huc_err, hrem_err⟩
        have hs0 : 0 ≤ s := by
          have : (0 : ℝ) ≤ (slo : ℝ) := by exact_mod_cast (by omega : 0 ≤ slo)
          linarith only [this, hs_rng.1]
        have he0_err := s62B3ExpEq32_sound (by omega : 0 ≤ sc) (by omega : sc ≤ 1001000)
        have hδs : |s - s62Scale sc| ≤ s62Scale rs := by
          dsimp [s62Scale, sc, rs]
          rw [abs_le]
          have h1' : (slo : ℝ) / 100000 ≤ s := hs_rng.1
          have h2' : s ≤ (shi : ℝ) / 100000 := hs_rng.2
          push_cast; constructor <;> linarith only [h1', h2']
        have hrs0 : 0 ≤ rs := by omega
        have hda0 : 0 ≤ da := by omega
        have hru0 : 0 ≤ ru := by
          have h1' := s62_norm1_nonneg (u - s62ToC uc)
          have h2' := h1'.trans huc_err
          dsimp [s62Scale] at h2'
          have h3' : (0 : ℝ) ≤ (ru : ℝ) := by linarith only [h2']
          exact_mod_cast h3'
        have hremu0 : 0 ≤ remu := by
          have h1' := s62_norm1_nonneg (u - s62ToC uc - (δa : ℂ) * s62ToC tau)
          have h2' := h1'.trans hrem_err
          dsimp [s62Scale] at h2'
          have h3' : (0 : ℝ) ≤ (remu : ℝ) := by linarith only [h2']
          exact_mod_cast h3'
        have hu_n1 : ‖u‖ = 1 := by simpa [dist_zero_right] using hch.1
        have htu0 := s62B3Coord_sound 0 (by omega) (by omega) hrs0 hda0 hremu0 hru0
          rfl (by omega) rfl huc_tau.1 huc_tau.2 hu_n1 huc_err hrem_err hδa_b hδs
          (by ring) hs0 hs_hi.le he0_err h0
        have htu1 := s62B3Coord_sound 1 (by omega) (by omega) hrs0 hda0 hremu0 hru0
          rfl (by omega) rfl huc_tau.1 huc_tau.2 hu_n1 huc_err hrem_err hδa_b hδs
          (by ring) hs0 hs_hi.le he0_err h1
        have htu2 := s62B3Coord_sound 2 (by omega) (by omega) hrs0 hda0 hremu0 hru0
          rfl (by omega) rfl huc_tau.1 huc_tau.2 hu_n1 huc_err hrem_err hδa_b hδs
          (by ring) hs0 hs_hi.le he0_err h2
        have hs_ioo : s ∈ Set.Ioo (17 / 100 : ℝ) (10005 / 10000) := by
          have : (18000 : ℝ) ≤ (slo : ℝ) := by exact_mod_cast hslo_lo
          exact ⟨by linarith only [this, hs_rng.1], hs_hi⟩
        have hdisc := b3_tube_disc_approx hs_ioo hdist hu_n1.le
        have hfin : ∀ k : Fin 3, ∀ wk wtk wak : S62C, ∀ ek : Int,
            s62Norm1 ((-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) *
              b3CayleySq ((s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u)) -
              (s62ToC wk + ((s - s62Scale sc : ℝ) : ℂ) * s62ToC wtk +
                (δa : ℂ) * s62ToC wak)) ≤ s62Scale (ek - 4) →
            s62Norm1 (b3HartogsDisc (invExpMap3 Z) u k -
              (s62ToC wk + ((s - s62Scale sc : ℝ) : ℂ) * s62ToC wtk +
                (δa : ℂ) * s62ToC wak)) ≤ s62Scale ek := by
          intro k wk wtk wak ek hk_b
          have ht := s62_norm1_add
            (b3HartogsDisc (invExpMap3 Z) u k -
              (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) *
                b3CayleySq ((s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u)))
            ((-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) *
              b3CayleySq ((s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u)) -
              (s62ToC wk + ((s - s62Scale sc : ℝ) : ℂ) * s62ToC wtk +
                (δa : ℂ) * s62ToC wak))
          rw [show b3HartogsDisc (invExpMap3 Z) u k -
              (s62ToC wk + ((s - s62Scale sc : ℝ) : ℂ) * s62ToC wtk +
                (δa : ℂ) * s62ToC wak) =
              (b3HartogsDisc (invExpMap3 Z) u k -
                (-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) *
                  b3CayleySq ((s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u))) +
              ((-65 : ℂ) * Complex.exp (((s * b3ThetaEq : ℝ) : ℂ) * Complex.I) *
                b3CayleySq ((s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u)) -
                (s62ToC wk + ((s - s62Scale sc : ℝ) : ℂ) * s62ToC wtk +
                  (δa : ℂ) * s62ToC wak)) by ring]
          have h4 := hdisc k
          have hsum := le_trans ht (add_le_add h4 hk_b)
          dsimp [s62Scale] at hsum ⊢; push_cast at hsum ⊢; linarith only [hsum]
        exact s62CheckGlobalBlock_sound
          (hfin 0 wc0 ws0 wa0 e0k htu0.1)
          (hfin 1 wc1 ws1 wa1 e1k htu1.1)
          (hfin 2 wc2 ws2 wa2 e2k htu2.1)
          hδs hδa_b hrs0 hda0 (by dsimp [rs, s62D]; omega) (by dsimp [da, s62D]; omega)
          (by omega) (by omega) (by omega) hleaf

private lemma s62B3CheckTree_sound {slo shi ch alo ahi : Int} {t : S62Tree}
    (hch_nn : 0 ≤ ch) (hch_le : ch ≤ 3)
    (hslo_lo : 18000 ≤ slo) (hshi_hi : shi ≤ 100100)
    (hlo_le : slo ≤ shi) (halo_le : alo ≤ ahi)
    (halo_lo : -50000 ≤ alo) (hahi_hi : ahi ≤ 80000)
    (ht : s62B3CheckTree slo shi ch alo ahi t = true)
    {u : ℂ} (hch : s62InCircleChart ch.toNat u)
    (ha_rng : if ch = 0 ∨ ch = 1 then
        (alo : ℝ) / 100000 ≤ u.re ∧ u.re ≤ (ahi : ℝ) / 100000
      else (alo : ℝ) / 100000 ≤ u.im ∧ u.im ≤ (ahi : ℝ) / 100000)
    {s : ℝ} (hs_rng : (slo : ℝ) / 100000 ≤ s ∧ s ≤ (shi : ℝ) / 100000)
    (hs_hi : s < 10005 / 10000)
    {Z : Fin 3 → ℂ} (hdist : ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < 1 / 10000000000) :
    b3HartogsDisc (invExpMap3 Z) u ∈ globalInvExtDomain3 := by
  induction t generalizing slo shi alo ahi with
  | leaf bc bd0 bd1 bd2 =>
    exact s62B3CheckLeaf_sound hslo_lo hshi_hi hch_nn hch_le hlo_le halo_le halo_lo hahi_hi
      ht hch ha_rng hs_rng hs_hi hdist
  | splitT sm l r ihl ihr =>
    dsimp [s62B3CheckTree] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨⟨hsm_bd, hl⟩, hr⟩
    by_cases hs_m : s ≤ (sm : ℝ) / 100000
    · exact ihl hslo_lo (by omega) hsm_bd.1 halo_le halo_lo hahi_hi hl
        ha_rng ⟨hs_rng.1, hs_m⟩
    · exact ihr (by omega) hshi_hi hsm_bd.2 halo_le halo_lo hahi_hi hr
        ha_rng ⟨le_of_not_ge hs_m, hs_rng.2⟩
  | splitA am l r ihl ihr =>
    dsimp [s62B3CheckTree] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ⟨⟨ham_bd, hl⟩, hr⟩
    by_cases hch01 : ch = 0 ∨ ch = 1
    · rw [ite_eq_left hch01] at ha_rng
      by_cases ha_m : u.re ≤ (am : ℝ) / 100000
      · exact ihl hslo_lo hshi_hi hlo_le ham_bd.1 halo_lo (by omega) hl
          (by rw [ite_eq_left hch01]; exact ⟨ha_rng.1, ha_m⟩) hs_rng
      · exact ihr hslo_lo hshi_hi hlo_le ham_bd.2 (by omega) hahi_hi hr
          (by rw [ite_eq_left hch01]; exact ⟨le_of_not_ge ha_m, ha_rng.2⟩) hs_rng
    · rw [ite_eq_right hch01] at ha_rng
      by_cases ha_m : u.im ≤ (am : ℝ) / 100000
      · exact ihl hslo_lo hshi_hi hlo_le ham_bd.1 halo_lo (by omega) hl
          (by rw [ite_eq_right hch01]; exact ⟨ha_rng.1, ha_m⟩) hs_rng
      · exact ihr hslo_lo hshi_hi hlo_le ham_bd.2 (by omega) hahi_hi hr
          (by rw [ite_eq_right hch01]; exact ⟨le_of_not_ge ha_m, ha_rng.2⟩) hs_rng

private lemma b3_tree_cover_wedge {ch : Int} (hch_v : ch = 0 ∨ ch = 2)
    {u : ℂ} (hch : s62InCircleChart ch.toNat u)
    (ha_bd : if ch = 0 then (-50000 : ℝ) / 100000 ≤ u.re ∧ u.re ≤ 80000 / 100000
      else 0 ≤ u.im ∧ u.im ≤ 60000 / 100000)
    {s : ℝ} (hs_bd : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ 100100 / 100000)
    (hs_hi : s < 10005 / 10000)
    {Z : Fin 3 → ℂ} (hdist : ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < 1 / 10000000000) :
    b3HartogsDisc (invExpMap3 Z) u ∈ globalInvExtDomain3 := by
  rcases hch_v with rfl | rfl
  · rw [ite_eq_left rfl] at ha_bd
    have hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
      ⟨by linarith only [hs_bd.1], by linarith only [hs_bd.2]⟩
    have ha_cur : (-50000 : ℝ) / 100000 ≤ u.re ∧
        u.re ≤ (80000 : ℝ) / 100000 :=
      ⟨by linarith only [ha_bd.1], by linarith only [ha_bd.2]⟩
    by_cases h_a : u.re ≤ (15000 : ℝ) / 100000
    · replace ha_cur : (-50000 : ℝ) / 100000 ≤ u.re ∧
          u.re ≤ (15000 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
      by_cases h_s : s ≤ (79575 : ℝ) / 100000
      · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (79575 : ℝ) / 100000 :=
          ⟨hs_cur.1, h_s⟩
        by_cases h_s : s ≤ (59050 : ℝ) / 100000
        · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (59050 : ℝ) / 100000 :=
            ⟨hs_cur.1, h_s⟩
          by_cases h_a : u.re ≤ (-17500 : ℝ) / 100000
          · replace ha_cur : (-50000 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (-17500 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree0_0_ok hch
              (by
                rw [ite_eq_left (Or.inl rfl)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace ha_cur : (-17500 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (15000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree0_1_ok hch
              (by
                rw [ite_eq_left (Or.inl rfl)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
        · replace hs_cur : (59050 : ℝ) / 100000 ≤ s ∧ s ≤ (79575 : ℝ) / 100000 :=
            ⟨le_of_not_ge h_s, hs_cur.2⟩
          by_cases h_a : u.re ≤ (-17500 : ℝ) / 100000
          · replace ha_cur : (-50000 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (-17500 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree0_2_ok hch
              (by
                rw [ite_eq_left (Or.inl rfl)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace ha_cur : (-17500 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (15000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree0_12_ok hch
              (by
                rw [ite_eq_left (Or.inl rfl)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
      · replace hs_cur : (79575 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
          ⟨le_of_not_ge h_s, hs_cur.2⟩
        by_cases h_a : u.re ≤ (-33750 : ℝ) / 100000
        · replace ha_cur : (-50000 : ℝ) / 100000 ≤ u.re ∧
              u.re ≤ (-33750 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
          by_cases h_s : s ≤ (94968 : ℝ) / 100000
          · replace hs_cur : (79575 : ℝ) / 100000 ≤ s ∧ s ≤ (94968 : ℝ) / 100000 :=
              ⟨hs_cur.1, h_s⟩
            by_cases h_s : s ≤ (89837 : ℝ) / 100000
            · replace hs_cur : (79575 : ℝ) / 100000 ≤ s ∧ s ≤ (89837 : ℝ) / 100000 :=
                ⟨hs_cur.1, h_s⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_3_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
            · replace hs_cur : (89837 : ℝ) / 100000 ≤ s ∧ s ≤ (94968 : ℝ) / 100000 :=
                ⟨le_of_not_ge h_s, hs_cur.2⟩
              by_cases h_a : u.re ≤ (-41875 : ℝ) / 100000
              · replace ha_cur : (-50000 : ℝ) / 100000 ≤ u.re ∧
                    u.re ≤ (-41875 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
                exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) s62B3Tree0_4_ok hch
                  (by
                    rw [ite_eq_left (Or.inl rfl)]; push_cast
                    exact ⟨by linarith only [ha_cur.1],
                      by linarith only [ha_cur.2]⟩)
                  ⟨by push_cast; linarith only [hs_cur.1],
                    by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
              · replace ha_cur : (-41875 : ℝ) / 100000 ≤ u.re ∧
                    u.re ≤ (-33750 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
                exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) s62B3Tree0_7_ok hch
                  (by
                    rw [ite_eq_left (Or.inl rfl)]; push_cast
                    exact ⟨by linarith only [ha_cur.1],
                      by linarith only [ha_cur.2]⟩)
                  ⟨by push_cast; linarith only [hs_cur.1],
                    by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace hs_cur : (94968 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
              ⟨le_of_not_ge h_s, hs_cur.2⟩
            by_cases h_a : u.re ≤ (-45938 : ℝ) / 100000
            · replace ha_cur : (-50000 : ℝ) / 100000 ≤ u.re ∧
                  u.re ≤ (-45938 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_5_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
            · replace ha_cur : (-45938 : ℝ) / 100000 ≤ u.re ∧
                  u.re ≤ (-33750 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
              by_cases h_a : u.re ≤ (-41875 : ℝ) / 100000
              · replace ha_cur : (-45938 : ℝ) / 100000 ≤ u.re ∧
                    u.re ≤ (-41875 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
                exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) s62B3Tree0_6_ok hch
                  (by
                    rw [ite_eq_left (Or.inl rfl)]; push_cast
                    exact ⟨by linarith only [ha_cur.1],
                      by linarith only [ha_cur.2]⟩)
                  ⟨by push_cast; linarith only [hs_cur.1],
                    by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
              · replace ha_cur : (-41875 : ℝ) / 100000 ≤ u.re ∧
                    u.re ≤ (-33750 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
                exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) s62B3Tree0_8_ok hch
                  (by
                    rw [ite_eq_left (Or.inl rfl)]; push_cast
                    exact ⟨by linarith only [ha_cur.1],
                      by linarith only [ha_cur.2]⟩)
                  ⟨by push_cast; linarith only [hs_cur.1],
                    by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
        · replace ha_cur : (-33750 : ℝ) / 100000 ≤ u.re ∧
              u.re ≤ (15000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
          by_cases h_a : u.re ≤ (-17500 : ℝ) / 100000
          · replace ha_cur : (-33750 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (-17500 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
            by_cases h_s : s ≤ (89837 : ℝ) / 100000
            · replace hs_cur : (79575 : ℝ) / 100000 ≤ s ∧ s ≤ (89837 : ℝ) / 100000 :=
                ⟨hs_cur.1, h_s⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_9_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
            · replace hs_cur : (89837 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
                ⟨le_of_not_ge h_s, hs_cur.2⟩
              by_cases h_a : u.re ≤ (-25625 : ℝ) / 100000
              · replace ha_cur : (-33750 : ℝ) / 100000 ≤ u.re ∧
                    u.re ≤ (-25625 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
                exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) s62B3Tree0_10_ok hch
                  (by
                    rw [ite_eq_left (Or.inl rfl)]; push_cast
                    exact ⟨by linarith only [ha_cur.1],
                      by linarith only [ha_cur.2]⟩)
                  ⟨by push_cast; linarith only [hs_cur.1],
                    by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
              · replace ha_cur : (-25625 : ℝ) / 100000 ≤ u.re ∧
                    u.re ≤ (-17500 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
                exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) s62B3Tree0_11_ok hch
                  (by
                    rw [ite_eq_left (Or.inl rfl)]; push_cast
                    exact ⟨by linarith only [ha_cur.1],
                      by linarith only [ha_cur.2]⟩)
                  ⟨by push_cast; linarith only [hs_cur.1],
                    by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace ha_cur : (-17500 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (15000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
            by_cases h_a : u.re ≤ (-1250 : ℝ) / 100000
            · replace ha_cur : (-17500 : ℝ) / 100000 ≤ u.re ∧
                  u.re ≤ (-1250 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_13_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
            · replace ha_cur : (-1250 : ℝ) / 100000 ≤ u.re ∧
                  u.re ≤ (15000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_14_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
    · replace ha_cur : (15000 : ℝ) / 100000 ≤ u.re ∧
          u.re ≤ (80000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
      by_cases h_s : s ≤ (79575 : ℝ) / 100000
      · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (79575 : ℝ) / 100000 :=
          ⟨hs_cur.1, h_s⟩
        by_cases h_s : s ≤ (59050 : ℝ) / 100000
        · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (59050 : ℝ) / 100000 :=
            ⟨hs_cur.1, h_s⟩
          by_cases h_a : u.re ≤ (63750 : ℝ) / 100000
          · replace ha_cur : (15000 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (63750 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
            by_cases h_a : u.re ≤ (47500 : ℝ) / 100000
            · replace ha_cur : (15000 : ℝ) / 100000 ≤ u.re ∧
                  u.re ≤ (47500 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_15_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
            · replace ha_cur : (47500 : ℝ) / 100000 ≤ u.re ∧
                  u.re ≤ (63750 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
              by_cases h_s : s ≤ (38525 : ℝ) / 100000
              · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (38525 : ℝ) / 100000 :=
                  ⟨hs_cur.1, h_s⟩
                exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) s62B3Tree0_16_ok hch
                  (by
                    rw [ite_eq_left (Or.inl rfl)]; push_cast
                    exact ⟨by linarith only [ha_cur.1],
                      by linarith only [ha_cur.2]⟩)
                  ⟨by push_cast; linarith only [hs_cur.1],
                    by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
              · replace hs_cur : (38525 : ℝ) / 100000 ≤ s ∧ s ≤ (59050 : ℝ) / 100000 :=
                  ⟨le_of_not_ge h_s, hs_cur.2⟩
                exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) s62B3Tree0_18_ok hch
                  (by
                    rw [ite_eq_left (Or.inl rfl)]; push_cast
                    exact ⟨by linarith only [ha_cur.1],
                      by linarith only [ha_cur.2]⟩)
                  ⟨by push_cast; linarith only [hs_cur.1],
                    by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace ha_cur : (63750 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (80000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
            by_cases h_s : s ≤ (38525 : ℝ) / 100000
            · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (38525 : ℝ) / 100000 :=
                ⟨hs_cur.1, h_s⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_17_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
            · replace hs_cur : (38525 : ℝ) / 100000 ≤ s ∧ s ≤ (59050 : ℝ) / 100000 :=
                ⟨le_of_not_ge h_s, hs_cur.2⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_19_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
        · replace hs_cur : (59050 : ℝ) / 100000 ≤ s ∧ s ≤ (79575 : ℝ) / 100000 :=
            ⟨le_of_not_ge h_s, hs_cur.2⟩
          by_cases h_a : u.re ≤ (47500 : ℝ) / 100000
          · replace ha_cur : (15000 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (47500 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree0_20_ok hch
              (by
                rw [ite_eq_left (Or.inl rfl)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace ha_cur : (47500 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (80000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
            by_cases h_a : u.re ≤ (63750 : ℝ) / 100000
            · replace ha_cur : (47500 : ℝ) / 100000 ≤ u.re ∧
                  u.re ≤ (63750 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_24_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
            · replace ha_cur : (63750 : ℝ) / 100000 ≤ u.re ∧
                  u.re ≤ (80000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_25_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
      · replace hs_cur : (79575 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
          ⟨le_of_not_ge h_s, hs_cur.2⟩
        by_cases h_a : u.re ≤ (47500 : ℝ) / 100000
        · replace ha_cur : (15000 : ℝ) / 100000 ≤ u.re ∧
              u.re ≤ (47500 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
          by_cases h_a : u.re ≤ (31250 : ℝ) / 100000
          · replace ha_cur : (15000 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (31250 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
            by_cases h_s : s ≤ (89837 : ℝ) / 100000
            · replace hs_cur : (79575 : ℝ) / 100000 ≤ s ∧ s ≤ (89837 : ℝ) / 100000 :=
                ⟨hs_cur.1, h_s⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_21_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
            · replace hs_cur : (89837 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
                ⟨le_of_not_ge h_s, hs_cur.2⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_22_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace ha_cur : (31250 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (47500 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree0_23_ok hch
              (by
                rw [ite_eq_left (Or.inl rfl)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
        · replace ha_cur : (47500 : ℝ) / 100000 ≤ u.re ∧
              u.re ≤ (80000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
          by_cases h_a : u.re ≤ (63750 : ℝ) / 100000
          · replace ha_cur : (47500 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (63750 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree0_26_ok hch
              (by
                rw [ite_eq_left (Or.inl rfl)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace ha_cur : (63750 : ℝ) / 100000 ≤ u.re ∧
                u.re ≤ (80000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
            by_cases h_s : s ≤ (89837 : ℝ) / 100000
            · replace hs_cur : (79575 : ℝ) / 100000 ≤ s ∧ s ≤ (89837 : ℝ) / 100000 :=
                ⟨hs_cur.1, h_s⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree0_27_ok hch
                (by
                  rw [ite_eq_left (Or.inl rfl)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
            · replace hs_cur : (89837 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
                ⟨le_of_not_ge h_s, hs_cur.2⟩
              by_cases h_a : u.re ≤ (71875 : ℝ) / 100000
              · replace ha_cur : (63750 : ℝ) / 100000 ≤ u.re ∧
                    u.re ≤ (71875 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
                exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) s62B3Tree0_28_ok hch
                  (by
                    rw [ite_eq_left (Or.inl rfl)]; push_cast
                    exact ⟨by linarith only [ha_cur.1],
                      by linarith only [ha_cur.2]⟩)
                  ⟨by push_cast; linarith only [hs_cur.1],
                    by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
              · replace ha_cur : (71875 : ℝ) / 100000 ≤ u.re ∧
                    u.re ≤ (80000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
                exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) s62B3Tree0_29_ok hch
                  (by
                    rw [ite_eq_left (Or.inl rfl)]; push_cast
                    exact ⟨by linarith only [ha_cur.1],
                      by linarith only [ha_cur.2]⟩)
                  ⟨by push_cast; linarith only [hs_cur.1],
                    by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
  · simp only [show (2 : Int) ≠ 0 by decide, ite_false] at ha_bd
    have hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
      ⟨by linarith only [hs_bd.1], by linarith only [hs_bd.2]⟩
    have ha_cur : (0 : ℝ) / 100000 ≤ u.im ∧
        u.im ≤ (60000 : ℝ) / 100000 :=
      ⟨by linarith only [ha_bd.1], by linarith only [ha_bd.2]⟩
    by_cases h_a : u.im ≤ (30000 : ℝ) / 100000
    · replace ha_cur : (0 : ℝ) / 100000 ≤ u.im ∧
          u.im ≤ (30000 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
      by_cases h_s : s ≤ (89837 : ℝ) / 100000
      · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (89837 : ℝ) / 100000 :=
          ⟨hs_cur.1, h_s⟩
        by_cases h_s : s ≤ (79575 : ℝ) / 100000
        · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (79575 : ℝ) / 100000 :=
            ⟨hs_cur.1, h_s⟩
          by_cases h_s : s ≤ (59050 : ℝ) / 100000
          · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (59050 : ℝ) / 100000 :=
              ⟨hs_cur.1, h_s⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_0_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace hs_cur : (59050 : ℝ) / 100000 ≤ s ∧ s ≤ (79575 : ℝ) / 100000 :=
              ⟨le_of_not_ge h_s, hs_cur.2⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_3_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
        · replace hs_cur : (79575 : ℝ) / 100000 ≤ s ∧ s ≤ (89837 : ℝ) / 100000 :=
            ⟨le_of_not_ge h_s, hs_cur.2⟩
          by_cases h_a : u.im ≤ (15000 : ℝ) / 100000
          · replace ha_cur : (0 : ℝ) / 100000 ≤ u.im ∧
                u.im ≤ (15000 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_4_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace ha_cur : (15000 : ℝ) / 100000 ≤ u.im ∧
                u.im ≤ (30000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_8_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
      · replace hs_cur : (89837 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
          ⟨le_of_not_ge h_s, hs_cur.2⟩
        by_cases h_a : u.im ≤ (7500 : ℝ) / 100000
        · replace ha_cur : (0 : ℝ) / 100000 ≤ u.im ∧
              u.im ≤ (7500 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
          by_cases h_s : s ≤ (94968 : ℝ) / 100000
          · replace hs_cur : (89837 : ℝ) / 100000 ≤ s ∧ s ≤ (94968 : ℝ) / 100000 :=
              ⟨hs_cur.1, h_s⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_5_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace hs_cur : (94968 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
              ⟨le_of_not_ge h_s, hs_cur.2⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_6_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
        · replace ha_cur : (7500 : ℝ) / 100000 ≤ u.im ∧
              u.im ≤ (30000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
          by_cases h_a : u.im ≤ (15000 : ℝ) / 100000
          · replace ha_cur : (7500 : ℝ) / 100000 ≤ u.im ∧
                u.im ≤ (15000 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_7_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace ha_cur : (15000 : ℝ) / 100000 ≤ u.im ∧
                u.im ≤ (30000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
            by_cases h_a : u.im ≤ (22500 : ℝ) / 100000
            · replace ha_cur : (15000 : ℝ) / 100000 ≤ u.im ∧
                  u.im ≤ (22500 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree2_9_ok hch
                (by
                  rw [ite_eq_right (by decide)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
            · replace ha_cur : (22500 : ℝ) / 100000 ≤ u.im ∧
                  u.im ≤ (30000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
              exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) s62B3Tree2_10_ok hch
                (by
                  rw [ite_eq_right (by decide)]; push_cast
                  exact ⟨by linarith only [ha_cur.1],
                    by linarith only [ha_cur.2]⟩)
                ⟨by push_cast; linarith only [hs_cur.1],
                  by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
    · replace ha_cur : (30000 : ℝ) / 100000 ≤ u.im ∧
          u.im ≤ (60000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
      by_cases h_s : s ≤ (79575 : ℝ) / 100000
      · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (79575 : ℝ) / 100000 :=
          ⟨hs_cur.1, h_s⟩
        by_cases h_s : s ≤ (38525 : ℝ) / 100000
        · replace hs_cur : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ (38525 : ℝ) / 100000 :=
            ⟨hs_cur.1, h_s⟩
          exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) s62B3Tree2_1_ok hch
            (by
              rw [ite_eq_right (by decide)]; push_cast
              exact ⟨by linarith only [ha_cur.1],
                by linarith only [ha_cur.2]⟩)
            ⟨by push_cast; linarith only [hs_cur.1],
              by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
        · replace hs_cur : (38525 : ℝ) / 100000 ≤ s ∧ s ≤ (79575 : ℝ) / 100000 :=
            ⟨le_of_not_ge h_s, hs_cur.2⟩
          by_cases h_s : s ≤ (59050 : ℝ) / 100000
          · replace hs_cur : (38525 : ℝ) / 100000 ≤ s ∧ s ≤ (59050 : ℝ) / 100000 :=
              ⟨hs_cur.1, h_s⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_2_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace hs_cur : (59050 : ℝ) / 100000 ≤ s ∧ s ≤ (79575 : ℝ) / 100000 :=
              ⟨le_of_not_ge h_s, hs_cur.2⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_11_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
      · replace hs_cur : (79575 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
          ⟨le_of_not_ge h_s, hs_cur.2⟩
        by_cases h_a : u.im ≤ (45000 : ℝ) / 100000
        · replace ha_cur : (30000 : ℝ) / 100000 ≤ u.im ∧
              u.im ≤ (45000 : ℝ) / 100000 := ⟨ha_cur.1, h_a⟩
          by_cases h_s : s ≤ (89837 : ℝ) / 100000
          · replace hs_cur : (79575 : ℝ) / 100000 ≤ s ∧ s ≤ (89837 : ℝ) / 100000 :=
              ⟨hs_cur.1, h_s⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_12_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
          · replace hs_cur : (89837 : ℝ) / 100000 ≤ s ∧ s ≤ (100100 : ℝ) / 100000 :=
              ⟨le_of_not_ge h_s, hs_cur.2⟩
            exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) s62B3Tree2_13_ok hch
              (by
                rw [ite_eq_right (by decide)]; push_cast
                exact ⟨by linarith only [ha_cur.1],
                  by linarith only [ha_cur.2]⟩)
              ⟨by push_cast; linarith only [hs_cur.1],
                by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist
        · replace ha_cur : (45000 : ℝ) / 100000 ≤ u.im ∧
              u.im ≤ (60000 : ℝ) / 100000 := ⟨le_of_not_ge h_a, ha_cur.2⟩
          exact s62B3CheckTree_sound (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) s62B3Tree2_14_ok hch
            (by
              rw [ite_eq_right (by decide)]; push_cast
              exact ⟨by linarith only [ha_cur.1],
                by linarith only [ha_cur.2]⟩)
            ⟨by push_cast; linarith only [hs_cur.1],
              by push_cast; linarith only [hs_cur.2]⟩ hs_hi hdist

private lemma b3HartogsDisc_sphere_mem_global_ge018 {W : Fin 3 → ℂ}
    {s : ℝ} (hs_lo : 18 / 100 ≤ s) (hs_hi : s < 10005 / 10000)
    {Z : Fin 3 → ℂ} (hdist : ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < 1 / 10000000000)
    (hW : invExpMap3 Z = W)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    b3HartogsDisc W u ∈ globalInvExtDomain3 := by
  subst hW
  rcases s62_one_third_circle_cover hu with ⟨m, hm_sph, hm_im, hm_re⟩
  let u' : ℂ := s62Omega ^ (m : ℕ) * u
  let n : Fin 3 := -m
  let π : Equiv.Perm (Fin 3) := b3CycPerm ^ (n : ℕ)
  let Z' : Fin 3 → ℂ := fun k => Z (π⁻¹ (k + 2) + 1)
  have hdist' : ∀ k : Fin 3, dist (Z' k) (b3SlideLog s k) < 1 / 10000000000 := by
    intro k
    simpa [Z', b3SlideLog, b3CenterLog0, b3SlideDir] using hdist (π⁻¹ (k + 2) + 1)
  have hglobal : b3HartogsDisc (invExpMap3 Z') u' ∈ globalInvExtDomain3 := by
    have hs_bd : (18000 : ℝ) / 100000 ≤ s ∧ s ≤ 100100 / 100000 :=
      ⟨by linarith only [hs_lo], by linarith only [hs_hi]⟩
    rcases s62_sphere_mem_charts hm_sph with h0 | h1 | h2 | h3
    · have hre : -4 / 5 ≤ u'.re ∧ u'.re ≤ 4 / 5 := ⟨h0.2.1, h0.2.2.1⟩
      exact b3_tree_cover_wedge (Or.inl rfl) h0
        (by rw [ite_eq_left rfl]; constructor <;> linarith only [hm_re, hre.2])
        hs_bd hs_hi hdist'
    · exfalso
      have him_le : u'.im ≤ -3 / 5 := h1.2.2.2
      linarith only [hm_im, him_le]
    · have him : -3 / 5 ≤ u'.im ∧ u'.im ≤ 3 / 5 := ⟨h2.2.1, h2.2.2.1⟩
      exact b3_tree_cover_wedge (Or.inr rfl) h2
        (by simp only [show (2 : Int) ≠ 0 by decide, ite_false]; constructor <;>
          linarith only [hm_im, him.2])
        hs_bd hs_hi hdist'
    · exfalso
      have hre_le : u'.re ≤ -4 / 5 := h3.2.2.2
      linarith only [hm_re, hre_le]
  have hW_eq : permInv3 π⁻¹ (invExpMap3 Z) = invExpMap3 Z' := by
    ext k; simp [permInv3, invExpMap3, Z']
  have hu_eq : s62Omega ^ (n : ℕ) * u' = u := by
    dsimp [u']
    rw [← mul_assoc, ← pow_add]
    have hmn : (n : ℕ) + (m : ℕ) = 0 ∨ (n : ℕ) + (m : ℕ) = 3 := by
      fin_cases m <;> decide
    rcases hmn with h0 | h3
    · rw [h0, pow_zero, one_mul]
    · rw [h3, s62Omega_cube, one_mul]
  have hcyc := b3_hartogsDisc_cyc_equiv (invExpMap3 Z) u' n
  rw [hu_eq, hW_eq] at hcyc
  rw [hcyc]
  exact globalInvExtDomain3_perm_invariant π hglobal

private lemma b3_div_sub_linear (c m x : ℂ) (hx : 1 - m * x ≠ 0) :
    c * x / (1 - m * x) - c * x = c * m * x ^ 2 / (1 - m * x) := by
  rw [div_sub' hx]
  exact congrArg (· / _) (by ring)

private lemma b3_one_add_cayley_d (m₁ m₂ x : ℂ) (hx : 1 - m₂ * x ≠ 0) :
    1 + (m₁ + m₂) * x / (1 - m₂ * x) = (1 + m₁ * x) / (1 - m₂ * x) := by
  rw [one_add_div hx]
  exact congrArg (· / _) (by ring)

private lemma b3_polyP_bound_le1 :
    ‖b3C3‖ ≤ 131 / 1000 ∧ ∀ v : ℂ, ‖v‖ ≤ 1 → ‖b3PolyP v‖ ≤ 733 / 1000 := by
  have hc1_b : ‖b3C1‖ ≤ 466 / 1000 := by
    have hsq : ‖b3C1‖ ^ 2 ≤ (466 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C1]; norm_num
    nlinarith only [hsq, norm_nonneg b3C1]
  have hc2_b : ‖b3C2‖ ≤ 136 / 1000 := by
    have hsq : ‖b3C2‖ ^ 2 ≤ (136 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C2]; norm_num
    nlinarith only [hsq, norm_nonneg b3C2]
  have hc3_b : ‖b3C3‖ ≤ 131 / 1000 := by
    have hsq : ‖b3C3‖ ^ 2 ≤ (131 / 1000 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [b3C3]; norm_num
    nlinarith only [hsq, norm_nonneg b3C3]
  refine ⟨hc3_b, fun v hv => ?_⟩
  have t1 := norm_add_le (b3C1 * v + b3C2 * v ^ 2) (b3C3 * v ^ 3)
  have t2 := norm_add_le (b3C1 * v) (b3C2 * v ^ 2)
  rw [norm_mul, norm_pow] at t1
  rw [norm_mul, norm_mul, norm_pow] at t2
  have hv0 := norm_nonneg v
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith only [hv, hv0]
  have hv3 : ‖v‖ ^ 3 ≤ 1 := by nlinarith only [hv, hv0, hv2]
  have m1 := mul_le_mul hc1_b hv hv0 (by norm_num)
  have m2 := mul_le_mul hc2_b hv2 (sq_nonneg _) (by norm_num)
  have m3 := mul_le_mul hc3_b hv3 (by positivity) (by norm_num)
  dsimp [b3PolyP]; linarith only [t1, t2, m1, m2, m3]

private lemma b3_small_s_trig_bounds {s : ℝ}
    (hs : s ∈ Set.Ioo (17 / 100 : ℝ) (182 / 1000)) :
    (346 / 1000 : ℝ) ≤ Real.sin (s * b3ThetaEq) ∧
      (640 / 1000 : ℝ) ≤ Real.sin (2 * (s * b3ThetaEq)) := by
  let θ : ℝ := s * b3ThetaEq
  have hth_eq := b3_thetaEq_bounds
  have hθ_lo : 3575 / 10000 < θ := by
    dsimp [θ]; nlinarith only [hs.1, hth_eq.1]
  have hθ_hi : θ < 3829 / 10000 := by
    dsimp [θ]; nlinarith only [hs.1, hs.2, hth_eq.1, hth_eq.2]
  have hθ_nn : 0 ≤ θ := by linarith only [hθ_lo]
  have hθ1 : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hθ_nn]
    linarith only [hθ_hi]
  have hexp4 := Complex.exp_bound hθ1 (n := 4) (by norm_num)
  have hsum4 : (∑ m ∈ Finset.range 4, ((θ : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)) =
      1 + (θ : ℂ) * Complex.I - ((θ ^ 2 / 2 : ℝ) : ℂ) - ((θ ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.cast_mul]
    rw [show ((θ : ℂ) * Complex.I) ^ 2 = (θ : ℂ) ^ 2 * Complex.I ^ 2 by ring,
      show ((θ : ℂ) * Complex.I) ^ 3 = (θ : ℂ) ^ 3 * (Complex.I ^ 2 * Complex.I) by ring,
      Complex.I_sq]
    push_cast; ring
  have hc4 : ((Nat.succ 4 : ℕ) : ℝ) * (((Nat.factorial 4 : ℕ) : ℝ) * (4 : ℕ))⁻¹ = 5 / 96 := by
    norm_num [Nat.factorial]
  have hnorm_θ : ‖(θ : ℂ) * Complex.I‖ = θ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hθ_nn]
  rw [hsum4, hc4, hnorm_θ] at hexp4
  have hθ4_b : θ ^ 4 * (5 / 96 : ℝ) ≤ 12 / 10000 := by
    have h2 : θ ^ 2 ≤ (3829 / 10000 : ℝ) ^ 2 := by nlinarith only [hθ_nn, hθ_hi]
    have h4 : θ ^ 4 ≤ (3829 / 10000 : ℝ) ^ 4 := by
      have h4' : θ ^ 4 = θ ^ 2 * θ ^ 2 := by ring
      rw [h4']; nlinarith only [sq_nonneg θ, h2]
    linarith only [h4]
  have hθ3_b : θ ^ 3 / 6 ≤ 95 / 10000 := by
    have h2 : θ ^ 2 ≤ (3829 / 10000 : ℝ) ^ 2 := by nlinarith only [hθ_nn, hθ_hi]
    have h3 : θ ^ 3 ≤ (3829 / 10000 : ℝ) ^ 3 := by
      have h3' : θ ^ 3 = θ ^ 2 * θ := by ring
      rw [h3']; nlinarith only [sq_nonneg θ, h2, hθ_hi, hθ_nn]
    linarith only [h3]
  have hθ2_b : θ ^ 2 / 2 ≤ 734 / 10000 := by
    have h2 : θ ^ 2 ≤ (3829 / 10000 : ℝ) ^ 2 := by nlinarith only [hθ_nn, hθ_hi]
    linarith only [h2]
  have hsin_lb : (346 / 1000 : ℝ) ≤ Real.sin θ := by
    have him := (Complex.abs_im_le_norm _).trans (hexp4.trans hθ4_b)
    have him_eq : (Complex.exp ((θ : ℂ) * Complex.I) -
        (1 + (θ : ℂ) * Complex.I - ((θ ^ 2 / 2 : ℝ) : ℂ) -
          ((θ ^ 3 / 6 : ℝ) : ℂ) * Complex.I)).im = Real.sin θ - (θ - θ ^ 3 / 6) := by
      simp only [Complex.sub_im, Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.one_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [him_eq] at him
    linarith only [(abs_le.mp him).1, hθ_lo, hθ3_b]
  have hcos_lb : (925 / 1000 : ℝ) ≤ Real.cos θ := by
    have hre := (Complex.abs_re_le_norm _).trans (hexp4.trans hθ4_b)
    have hre_eq : (Complex.exp ((θ : ℂ) * Complex.I) -
        (1 + (θ : ℂ) * Complex.I - ((θ ^ 2 / 2 : ℝ) : ℂ) -
          ((θ ^ 3 / 6 : ℝ) : ℂ) * Complex.I)).re = Real.cos θ - (1 - θ ^ 2 / 2) := by
      simp only [Complex.sub_re, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre_eq] at hre
    linarith only [(abs_le.mp hre).1, hθ2_b]
  have hsin2_lb : (640 / 1000 : ℝ) ≤ Real.sin (2 * θ) := by
    rw [Real.sin_two_mul]
    nlinarith only [hsin_lb, hcos_lb]
  exact ⟨hsin_lb, hsin2_lb⟩

private lemma b3_small_s_cayley_bounds {s : ℝ}
    (hs : s ∈ Set.Ioo (17 / 100 : ℝ) (182 / 1000)) {u : ℂ} (hu : ‖u‖ ≤ 1)
    (h e : Fin 3 → ℂ)
    (hh_eq : ∀ k : Fin 3, h k = (s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u))
    (he_def : ∀ k : Fin 3, e k = b3CayleySq (h k) - 1) :
    (∀ k : Fin 3, ‖e k‖ ≤ 335 / 1000) ∧
      ‖(1 + e 0) * (1 + e 1) + (1 + e 0) * (1 + e 2) +
        (1 + e 1) * (1 + e 2) - 3‖ ≤ 1023 / 1000 := by
  let cm : ℂ := b3Mu0 + starRingEnd ℂ b3Mu0
  let d : Fin 3 → ℂ := fun k => cm * h k / (1 - starRingEnd ℂ b3Mu0 * h k)
  obtain ⟨hc3_b, hpoly_b⟩ := b3_polyP_bound_le1
  have hv_le1 : ∀ k : Fin 3, ‖s62Omega ^ (k : ℕ) * u‖ ≤ 1 := fun k => by
    rw [norm_mul, norm_pow, s62Omega_norm_one, one_pow, one_mul]; exact hu
  have hh_b : ∀ k : Fin 3, ‖h k‖ ≤ 134 / 1000 := fun k => by
    rw [hh_eq k, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
    have m1 := mul_le_mul (by linarith [hs.2] : s ≤ 182 / 1000)
      (hpoly_b _ (hv_le1 k)) (norm_nonneg _) (by norm_num)
    linarith only [m1]
  have hcm_eq : cm = (3318 / 3341 : ℂ) := by
    apply Complex.ext
    · dsimp [cm]; simp [b3Mu0]; norm_num
    · dsimp [cm]; simp [b3Mu0]
  have hcm_n : ‖cm‖ = 3318 / 3341 := by
    rw [hcm_eq]; norm_num
  have hsmu_n : ‖starRingEnd ℂ b3Mu0‖ = 1 := by
    rw [Complex.norm_conj]; exact b3_mu0_norm_sq.2
  have hden_lb : ∀ k : Fin 3, (866 / 1000 : ℝ) ≤ ‖1 - starRingEnd ℂ b3Mu0 * h k‖ := fun k => by
    have ht := norm_add_le (1 - starRingEnd ℂ b3Mu0 * h k) (starRingEnd ℂ b3Mu0 * h k)
    have hid : (1 - starRingEnd ℂ b3Mu0 * h k) + starRingEnd ℂ b3Mu0 * h k = (1 : ℂ) := by ring
    rw [hid, norm_one, norm_mul, hsmu_n, one_mul] at ht
    linarith only [ht, hh_b k]
  have hden_ne : ∀ k : Fin 3, 1 - starRingEnd ℂ b3Mu0 * h k ≠ 0 := fun k h0 => by
    have := hden_lb k; rw [h0, norm_zero] at this; linarith only [this]
  have hd_b : ∀ k : Fin 3, ‖d k‖ ≤ 155 / 1000 := fun k => by
    dsimp [d]
    rw [norm_div, norm_mul, hcm_n]
    have hnum : (3318 / 3341 : ℝ) * ‖h k‖ ≤ (3318 / 3341 : ℝ) * (134 / 1000) := by
      linarith only [hh_b k]
    have hdiv := div_le_div₀ (by positivity) hnum (by norm_num) (hden_lb k)
    linarith only [hdiv]
  have he_eq : ∀ k : Fin 3, e k = 2 * d k + d k ^ 2 := fun k => by
    have hcay : b3CayleySq (h k) = (1 + d k) ^ 2 := by
      have h1d : 1 + d k = (1 + b3Mu0 * h k) / (1 - starRingEnd ℂ b3Mu0 * h k) := by
        dsimp [d, cm]
        exact b3_one_add_cayley_d b3Mu0 (starRingEnd ℂ b3Mu0) (h k) (hden_ne k)
      dsimp [b3CayleySq]; rw [h1d]
    rw [he_def k, hcay]; ring
  have he_b : ∀ k : Fin 3, ‖e k‖ ≤ 335 / 1000 := fun k => by
    rw [he_eq k]
    have ht := norm_add_le (2 * d k) (d k ^ 2)
    rw [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num] at ht
    have hsq : ‖d k‖ ^ 2 ≤ (155 / 1000 : ℝ) ^ 2 := by nlinarith only [hd_b k, norm_nonneg (d k)]
    linarith only [ht, hd_b k, hsq]
  have hsum_h : ‖h 0 + h 1 + h 2‖ ≤ 72 / 1000 := by
    have hsum_om : 1 + s62Omega + s62Omega ^ 2 = 0 := by
      rw [s62Omega_sq]; dsimp [s62Omega]; ring
    have hsum_om2 : 1 + s62Omega ^ 2 + s62Omega ^ 4 = 0 := by
      rw [show s62Omega ^ 4 = s62Omega ^ 3 * s62Omega by ring, s62Omega_cube, one_mul]
      linear_combination hsum_om
    have hid : h 0 + h 1 + h 2 = 3 * (s : ℂ) * b3C3 * u ^ 3 := by
      rw [hh_eq 0, hh_eq 1, hh_eq 2]
      dsimp [b3PolyP]
      simp only [pow_zero, one_mul, pow_one]
      calc (s : ℂ) * (b3C1 * u + b3C2 * u ^ 2 + b3C3 * u ^ 3) +
            (s : ℂ) * (b3C1 * (s62Omega * u) + b3C2 * (s62Omega * u) ^ 2 +
              b3C3 * (s62Omega * u) ^ 3) +
            (s : ℂ) * (b3C1 * (s62Omega ^ 2 * u) + b3C2 * (s62Omega ^ 2 * u) ^ 2 +
              b3C3 * (s62Omega ^ 2 * u) ^ 3)
          = (s : ℂ) * (b3C1 * u * (1 + s62Omega + s62Omega ^ 2) +
              b3C2 * u ^ 2 * (1 + s62Omega ^ 2 + s62Omega ^ 4) +
              b3C3 * u ^ 3 * (1 + s62Omega ^ 3 + (s62Omega ^ 3) ^ 2)) := by ring
        _ = 3 * (s : ℂ) * b3C3 * u ^ 3 := by
            rw [hsum_om, hsum_om2, s62Omega_cube]; ring
    rw [hid, norm_mul, norm_mul, norm_mul, norm_pow, show ‖(3 : ℂ)‖ = 3 by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
    have hu3 : ‖u‖ ^ 3 ≤ 1 := by nlinarith only [hu, norm_nonneg u, sq_nonneg ‖u‖]
    have m1 := mul_le_mul (by linarith [hs.2] : s ≤ 182 / 1000) hc3_b (norm_nonneg _)
      (by norm_num)
    have m2 := mul_le_mul_of_nonneg_left m1 (by norm_num : (0 : ℝ) ≤ 3)
    have m3 := mul_le_mul m2 hu3 (by positivity) (by norm_num)
    linarith only [m3]
  have hd_lin : ∀ k : Fin 3, ‖d k - cm * h k‖ ≤ 21 / 1000 := fun k => by
    have hid : d k - cm * h k =
        cm * starRingEnd ℂ b3Mu0 * h k ^ 2 / (1 - starRingEnd ℂ b3Mu0 * h k) := by
      dsimp [d]; exact b3_div_sub_linear cm (starRingEnd ℂ b3Mu0) (h k) (hden_ne k)
    rw [hid, norm_div, norm_mul, norm_mul, norm_pow, hcm_n, hsmu_n, mul_one]
    have hh2 : (3318 / 3341 : ℝ) * ‖h k‖ ^ 2 ≤ (134 / 1000 : ℝ) ^ 2 := by
      have hs2 : ‖h k‖ ^ 2 ≤ (134 / 1000 : ℝ) ^ 2 := by
        nlinarith only [hh_b k, norm_nonneg (h k)]
      nlinarith only [hs2]
    have hdiv := div_le_div₀ (by positivity) hh2 (by norm_num) (hden_lb k)
    linarith only [hdiv]
  have hsum_d : ‖d 0 + d 1 + d 2‖ ≤ 135 / 1000 := by
    have hid : d 0 + d 1 + d 2 = cm * (h 0 + h 1 + h 2) +
        ((d 0 - cm * h 0) + (d 1 - cm * h 1) + (d 2 - cm * h 2)) := by ring
    rw [hid]
    have t1 := norm_add_le (cm * (h 0 + h 1 + h 2))
      ((d 0 - cm * h 0) + (d 1 - cm * h 1) + (d 2 - cm * h 2))
    have t2 := norm_add_le ((d 0 - cm * h 0) + (d 1 - cm * h 1)) (d 2 - cm * h 2)
    have t3 := norm_add_le (d 0 - cm * h 0) (d 1 - cm * h 1)
    rw [norm_mul, hcm_n] at t1
    linarith only [t1, t2, t3, hsum_h, hd_lin 0, hd_lin 1, hd_lin 2]
  have hsum_e : ‖e 0 + e 1 + e 2‖ ≤ 343 / 1000 := by
    have hid : e 0 + e 1 + e 2 =
        2 * (d 0 + d 1 + d 2) + (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
      rw [he_eq 0, he_eq 1, he_eq 2]; ring
    rw [hid]
    have t1 := norm_add_le (2 * (d 0 + d 1 + d 2)) (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)
    have t2 := norm_add_le (d 0 ^ 2 + d 1 ^ 2) (d 2 ^ 2)
    have t3 := norm_add_le (d 0 ^ 2) (d 1 ^ 2)
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at t1
    rw [norm_pow] at t2
    rw [norm_pow, norm_pow] at t3
    have hd2 : ∀ k : Fin 3, ‖d k‖ ^ 2 ≤ (155 / 1000 : ℝ) ^ 2 := fun k => by
      nlinarith only [hd_b k, norm_nonneg (d k)]
    linarith only [t1, t2, t3, hsum_d, hd2 0, hd2 1, hd2 2]
  refine ⟨he_b, ?_⟩
  have hid : (1 + e 0) * (1 + e 1) + (1 + e 0) * (1 + e 2) + (1 + e 1) * (1 + e 2) - 3 =
      2 * (e 0 + e 1 + e 2) + (e 0 * e 1 + e 0 * e 2 + e 1 * e 2) := by ring
  rw [hid]
  have t1 := norm_add_le (2 * (e 0 + e 1 + e 2)) (e 0 * e 1 + e 0 * e 2 + e 1 * e 2)
  have t2 := norm_add_le (e 0 * e 1 + e 0 * e 2) (e 1 * e 2)
  have t3 := norm_add_le (e 0 * e 1) (e 0 * e 2)
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at t1
  rw [norm_mul] at t2
  rw [norm_mul, norm_mul] at t3
  have hm : ∀ i j : Fin 3, ‖e i‖ * ‖e j‖ ≤ (335 / 1000 : ℝ) ^ 2 := fun i j =>
    (mul_le_mul (he_b i) (he_b j) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  linarith only [t1, t2, t3, hsum_e, hm 0 1, hm 0 2, hm 1 2]

private lemma b3_small_s_wsp_im (θ : ℝ) (E : ℂ) (e : Fin 3 → ℂ)
    (hE_eq : E = Complex.exp ((θ : ℂ) * Complex.I))
    (hsin2_lb : (640 / 1000 : ℝ) ≤ Real.sin (2 * θ))
    (hpair_e : ‖(1 + e 0) * (1 + e 1) + (1 + e 0) * (1 + e 2) +
      (1 + e 1) * (1 + e 2) - 3‖ ≤ 1023 / 1000) :
    3700 < (((-65 : ℂ) * E * (1 + e 0)) * ((-65 : ℂ) * E * (1 + e 1)) +
      ((-65 : ℂ) * E * (1 + e 0)) * ((-65 : ℂ) * E * (1 + e 2)) +
      ((-65 : ℂ) * E * (1 + e 1)) * ((-65 : ℂ) * E * (1 + e 2))).im := by
  have hE_n : ‖E‖ = 1 := by rw [hE_eq]; exact Complex.norm_exp_ofReal_mul_I θ
  let δ := (1 + e 0) * (1 + e 1) + (1 + e 0) * (1 + e 2) + (1 + e 1) * (1 + e 2) - 3
  have hid : ((-65 : ℂ) * E * (1 + e 0)) * ((-65 : ℂ) * E * (1 + e 1)) +
      ((-65 : ℂ) * E * (1 + e 0)) * ((-65 : ℂ) * E * (1 + e 2)) +
      ((-65 : ℂ) * E * (1 + e 1)) * ((-65 : ℂ) * E * (1 + e 2)) =
      3 * (4225 : ℂ) * E ^ 2 + (4225 : ℂ) * E ^ 2 * δ := by
    dsimp [δ]; ring
  have hE2 : E ^ 2 = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hE_eq, sq, ← Complex.exp_add]; exact congrArg Complex.exp (by push_cast; ring)
  have hE2_im : (E ^ 2).im = Real.sin (2 * θ) := by
    rw [hE2, Complex.exp_ofReal_mul_I_im]
  have hE2_n : ‖E ^ 2‖ = 1 := by rw [norm_pow, hE_n, one_pow]
  have hm_im : (3 * (4225 : ℂ) * E ^ 2).im = 12675 * Real.sin (2 * θ) := by
    have heq : 3 * (4225 : ℂ) * E ^ 2 = ((12675 : ℝ) : ℂ) * E ^ 2 := by norm_num
    rw [heq, Complex.im_ofReal_mul, hE2_im]
  have hrem : |((4225 : ℂ) * E ^ 2 * δ).im| ≤ 4225 * (1023 / 1000) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_mul, show ‖(4225 : ℂ)‖ = 4225 by norm_num, hE2_n, mul_one]
    exact mul_le_mul_of_nonneg_left hpair_e (by norm_num)
  rw [hid, Complex.add_im, hm_im]
  linarith only [hsin2_lb, (abs_le.mp hrem).1]

private lemma b3_small_s_mem_bochner {s : ℝ}
    (hs : s ∈ Set.Ioo (17 / 100 : ℝ) (182 / 1000))
    {Z : Fin 3 → ℂ} (hdist : ∀ k : Fin 3, dist (Z k) (b3SlideLog s k) < 1 / 10000000000)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    b3HartogsDisc (invExpMap3 Z) u ∈ bochnerInvDomain3 := by
  obtain ⟨W, hW_eq⟩ : ∃ f : Fin 3 → ℂ, f = b3HartogsDisc (invExpMap3 Z) u := ⟨_, rfl⟩
  obtain ⟨θ, hθ_eq⟩ : ∃ x : ℝ, x = s * b3ThetaEq := ⟨_, rfl⟩
  obtain ⟨E, hE_eq⟩ : ∃ x : ℂ, x = Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  obtain ⟨h, hh_eq⟩ : ∃ f : Fin 3 → ℂ,
      f = fun k : Fin 3 => (s : ℂ) * b3PolyP (s62Omega ^ (k : ℕ) * u) := ⟨_, rfl⟩
  obtain ⟨e, he_eq⟩ : ∃ f : Fin 3 → ℂ, f = fun k : Fin 3 => b3CayleySq (h k) - 1 := ⟨_, rfl⟩
  obtain ⟨W_sp, hWsp_eq⟩ : ∃ f : Fin 3 → ℂ,
      f = fun k : Fin 3 => (-65 : ℂ) * E * b3CayleySq (h k) := ⟨_, rfl⟩
  have hs_full : s ∈ Set.Ioo (17 / 100 : ℝ) (10005 / 10000) :=
    ⟨hs.1, by linarith [hs.2]⟩
  have happrox : ∀ k : Fin 3, ‖W k - W_sp k‖ ≤ 4 / 1000000 := fun k => by
    have h0 : s62Norm1 (W k - W_sp k) ≤ s62Scale 4 := by
      rw [hW_eq, hWsp_eq, hE_eq, hθ_eq, hh_eq]
      exact b3_tube_disc_approx hs_full hdist hu k
    have h1 := (s62_norm_le_norm1 (W k - W_sp k)).trans h0
    have h4 : s62Scale 4 = 4 / 1000000 := by dsimp [s62Scale]; norm_num
    linarith [h1, h4]
  obtain ⟨he_b, hpair_e⟩ := b3_small_s_cayley_bounds hs hu h e
    (fun k => congrFun hh_eq k) (fun k => congrFun he_eq k)
  obtain ⟨hsin_lb, hsin2_lb⟩ := b3_small_s_trig_bounds hs
  rw [← hθ_eq] at hsin_lb hsin2_lb
  have hE_n : ‖E‖ = 1 := by rw [hE_eq]; exact Complex.norm_exp_ofReal_mul_I θ
  have him_neg : ∀ k : Fin 3, (W k).im < 0 := fun k => by
    have hE_im : ((-65 : ℂ) * E).im = -65 * Real.sin θ := by
      rw [hE_eq]; simp [Complex.exp_ofReal_mul_I_im]
    have hWsp_lin : W_sp k = (-65 : ℂ) * E + (-65 : ℂ) * E * e k := by
      rw [hWsp_eq, he_eq]; ring
    have hrem : |((-65 : ℂ) * E * e k).im| ≤ 65 * (335 / 1000) := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, norm_mul, show ‖(-65 : ℂ)‖ = 65 by norm_num, hE_n, mul_one]
      exact mul_le_mul_of_nonneg_left (he_b k) (by norm_num)
    have hwsp_im : (W_sp k).im ≤ -7 / 10 := by
      rw [hWsp_lin, Complex.add_im, hE_im]
      linarith only [(abs_le.mp hrem).2, hsin_lb]
    have hdiff := (Complex.abs_im_le_norm (W k - W_sp k)).trans (happrox k)
    rw [Complex.sub_im] at hdiff
    linarith only [(abs_le.mp hdiff).2, hwsp_im]
  have hsum_wsp : 3700 < (W_sp 0 * W_sp 1 + W_sp 0 * W_sp 2 + W_sp 1 * W_sp 2).im := by
    have hWsp_e : ∀ k : Fin 3, W_sp k = (-65 : ℂ) * E * (1 + e k) := fun k => by
      rw [hWsp_eq, he_eq]; ring
    rw [hWsp_e 0, hWsp_e 1, hWsp_e 2]
    exact b3_small_s_wsp_im θ E e hE_eq hsin2_lb hpair_e
  have hwsp_n : ∀ k : Fin 3, ‖W_sp k‖ ≤ 87 := fun k => by
    have heq : W_sp k = (-65 : ℂ) * E * (1 + e k) := by rw [hWsp_eq, he_eq]; ring
    rw [heq, norm_mul, norm_mul, show ‖(-65 : ℂ)‖ = 65 by norm_num, hE_n, mul_one]
    have h1e : ‖1 + e k‖ ≤ 1 + 335 / 1000 :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith only [he_b k])
    linarith only [mul_le_mul_of_nonneg_left h1e (by norm_num : (0 : ℝ) ≤ 65)]
  have hw_pair_diff : ∀ i j : Fin 3, ‖W i * W j - W_sp i * W_sp j‖ ≤ 1 := fun i j => by
    have hid : W i * W j - W_sp i * W_sp j =
        (W i - W_sp i) * W_sp j + (W i - W_sp i) * (W j - W_sp j) +
        W_sp i * (W j - W_sp j) := by ring
    rw [hid]
    have t1 := norm_add_le ((W i - W_sp i) * W_sp j + (W i - W_sp i) * (W j - W_sp j))
      (W_sp i * (W j - W_sp j))
    have t2 := norm_add_le ((W i - W_sp i) * W_sp j) ((W i - W_sp i) * (W j - W_sp j))
    have m1 : ‖(W i - W_sp i) * W_sp j‖ ≤ (4 / 1000000 : ℝ) * 87 :=
      (norm_mul _ _).le.trans (mul_le_mul (happrox i) (hwsp_n j) (norm_nonneg _) (by norm_num))
    have m2 : ‖(W i - W_sp i) * (W j - W_sp j)‖ ≤ (4 / 1000000 : ℝ) * (4 / 1000000) :=
      (norm_mul _ _).le.trans (mul_le_mul (happrox i) (happrox j) (norm_nonneg _) (by norm_num))
    have m3 : ‖W_sp i * (W j - W_sp j)‖ ≤ 87 * (4 / 1000000 : ℝ) :=
      (norm_mul _ _).le.trans (mul_le_mul (hwsp_n i) (happrox j) (norm_nonneg _) (by norm_num))
    exact (t1.trans (add_le_add (t2.trans (add_le_add m1 m2)) m3)).trans (by norm_num)
  have hw_pos : 0 < (W 0 * W 1 + W 0 * W 2 + W 1 * W 2).im := by
    have d01 := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hw_pair_diff 0 1))).1
    have d02 := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hw_pair_diff 0 2))).1
    have d12 := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hw_pair_diff 1 2))).1
    simp only [Complex.sub_im] at d01 d02 d12
    simp only [Complex.add_im] at hsum_wsp ⊢
    linarith only [hsum_wsp, d01, d02, d12]
  have h_or : 0 < (W 0 * W 1).im ∨ 0 < (W 0 * W 2).im ∨ 0 < (W 1 * W 2).im := by
    by_contra hcon
    push Not at hcon
    simp only [Complex.add_im] at hw_pos
    linarith only [hw_pos, hcon.1, hcon.2.1, hcon.2.2]
  rw [← hW_eq]
  exact s62_mem_bochnerInvDomain3_of_im_neg him_neg (Or.inr h_or)

private lemma b3HartogsDisc_sphere_mem_global {W : Fin 3 → ℂ} (hW : W ∈ b3PierceTube3)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    b3HartogsDisc W u ∈ globalInvExtDomain3 := by
  rcases hW with ⟨Z, ⟨s, hs, hdist⟩, rfl⟩
  by_cases hs18 : (18 / 100 : ℝ) ≤ s
  · exact b3HartogsDisc_sphere_mem_global_ge018 hs18 hs.2 hdist rfl hu
  · have hu1 : ‖u‖ ≤ 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hu; exact hu.le
    exact Or.inr (b3_small_s_mem_bochner ⟨hs.1, by linarith [lt_of_not_ge hs18]⟩ hdist hu1)

private lemma b3HartogsDisc_base_mem_global {W : Fin 3 → ℂ} (hW : W ∈ b3BaseB0)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    b3HartogsDisc W u ∈ globalInvExtDomain3 := by
  rcases hW with ⟨Z, ⟨s, hs, hdist⟩, rfl⟩
  have hu1 : ‖u‖ ≤ 1 := by rwa [Metric.mem_closedBall, dist_zero_right] at hu
  exact Or.inr (b3_small_s_mem_bochner ⟨by linarith [hs.1], by linarith [hs.2]⟩ hdist hu1)

private lemma b3_norm_b3PierceTube3 {W : Fin 3 → ℂ} (hW : W ∈ b3PierceTube3) :
    ∀ k : Fin 3, 64 < ‖W k‖ ∧ ‖W k‖ < 66 := by
  rcases hW with ⟨Z, ⟨s, _, hdist⟩, rfl⟩
  intro k
  have hre : |(Z k).re - Real.log 65| < 1 / 10000000000 := by
    have hd := Complex.abs_re_le_norm (Z k - b3SlideLog s k)
    rw [Complex.sub_re, ← Complex.dist_eq] at hd
    have hs : (b3SlideLog s k).re = Real.log 65 := by
      simp only [b3SlideLog, b3CenterLog0, b3SlideDir, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
      ring
    rw [hs] at hd
    exact hd.trans_lt (hdist k)
  have hnorm : ‖invExpMap3 Z k‖ = 65 * Real.exp ((Z k).re - Real.log 65) := by
    dsimp [invExpMap3]
    rw [norm_neg, Complex.norm_exp, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
      Real.exp_log (by norm_num)]
    ring
  have he_lo : (99 / 100 : ℝ) < Real.exp (-(1 / 10000000000 : ℝ)) := by
    have h1 := Real.add_one_lt_exp (by norm_num : (-(1 / 10000000000 : ℝ)) ≠ 0)
    linarith
  have he_hi : Real.exp (1 / 10000000000 : ℝ) < 101 / 100 := by
    have h1 := Real.exp_bound (x := (1 / 10000000000 : ℝ)) (by norm_num) (n := 2) (by norm_num)
    simp [Nat.factorial, Finset.sum_range_succ] at h1
    linarith [abs_le.mp h1]
  have hbnd : (99 / 100 : ℝ) < Real.exp ((Z k).re - Real.log 65) ∧
      Real.exp ((Z k).re - Real.log 65) < 101 / 100 :=
    ⟨he_lo.trans (Real.exp_strictMono (abs_lt.mp hre).1),
     (Real.exp_strictMono (abs_lt.mp hre).2).trans he_hi⟩
  rw [hnorm]
  exact ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩

private lemma b3PierceTube3_inter_stage62Mid_eq_global :
    b3PierceTube3 ∩ stage62MidInvExtDomain3 = b3PierceTube3 ∩ globalInvExtDomain3 := by
  ext W
  constructor
  · rintro ⟨hWb3, hWmid⟩
    refine ⟨hWb3, ?_⟩
    have hn64 := (b3_norm_b3PierceTube3 hWb3 0).1
    have hn64_1 := (b3_norm_b3PierceTube3 hWb3 1).1
    have hn64_2 := (b3_norm_b3PierceTube3 hWb3 2).1
    rcases hWmid with (((((hgl | hs0) | hs1) | hs2) | hb0) | hb1) | hb2
    · exact hgl
    · exfalso; linarith [(s62_norm_stage61PierceTube3 hs0).2.1, hn64]
    · exfalso
      rcases hs1 with ⟨W', hW', rfl⟩
      have heq : permInv3 (Equiv.swap 1 2) W' 1 = W' 1 := rfl
      linarith [(s62_norm_stage61PierceTube3 hW').2.2.2.1, heq ▸ hn64_1]
    · exfalso
      rcases hs2 with ⟨W', hW', rfl⟩
      have heq : permInv3 (Equiv.swap 0 1) W' 0 = W' 0 := rfl
      linarith [(s62_norm_stage61PierceTube3 hW').2.1, heq ▸ hn64]
    · exfalso; linarith [(b2_norm_b2PierceTube3 hb0).2.1, hn64]
    · exfalso
      rcases hb1 with ⟨W', hW', rfl⟩
      have heq : permInv3 (Equiv.swap 0 1) W' 0 = W' 0 := rfl
      linarith [(b2_norm_b2PierceTube3 hW').2.1, heq ▸ hn64]
    · exfalso
      rcases hb2 with ⟨W', hW', rfl⟩
      have heq : permInv3 (Equiv.swap 1 2) W' 1 = W' 1 := rfl
      linarith [(b2_norm_b2PierceTube3 hW').2.2.2.1, heq ▸ hn64_1]
  · rintro ⟨hWb3, hWgl⟩
    exact ⟨hWb3, Or.inl (Or.inl (Or.inl (globalInvExtDomain3_ssubset_stage61InvExtDomain3.1 hWgl)))⟩

private lemma b3BaseB0_sub_inter :
    b3BaseB0 ⊆ b3PierceTube3 ∩ stage62MidInvExtDomain3 := by
  rintro W ⟨Z, ⟨s, hs, hdist⟩, rfl⟩
  refine ⟨⟨Z, ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hdist⟩, rfl⟩, ?_⟩
  have hgl : b3HartogsDisc (invExpMap3 Z) 0 ∈ globalInvExtDomain3 :=
    b3HartogsDisc_base_mem_global ⟨Z, ⟨s, hs, hdist⟩, rfl⟩
      (by rw [Metric.mem_closedBall, dist_zero_right]; norm_num)
  rw [b3HartogsDisc_zero] at hgl
  exact Or.inl (Or.inl (Or.inl (globalInvExtDomain3_ssubset_stage61InvExtDomain3.1 hgl)))

private lemma b3PierceTube3_inter_stage62Mid_preconnected :
    IsPreconnected (b3PierceTube3 ∩ stage62MidInvExtDomain3) := by
  rw [b3PierceTube3_inter_stage62Mid_eq_global]
  have hB0_conn : IsPreconnected b3BaseB0 := by
    have heq : b3LogBaseB0 = { Z : Fin 3 → ℂ | ∃ s ∈ Set.Ioo (171 / 1000 : ℝ) (179 / 1000),
        ∀ k : Fin 3, dist (Z k) (b3CenterLog0 k + s • b3SlideDir k) < 1 / 10000000000 } := by
      ext Z; simp only [b3LogBaseB0, Set.mem_ofPred_eq, b3SlideLog, Complex.real_smul]
    have hconv : Convex ℝ b3LogBaseB0 := by rw [heq]; exact s62_convex_logTubular
    exact hconv.isPreconnected.image invExpMap3 continuous_invExpMap3.continuousOn
  obtain ⟨W_star, hW_star⟩ := b3BaseB0_ne
  have hB0_sub_gl : b3BaseB0 ⊆ b3PierceTube3 ∩ globalInvExtDomain3 := by
    rw [← b3PierceTube3_inter_stage62Mid_eq_global]; exact b3BaseB0_sub_inter
  have hB0_in_cc :
      b3BaseB0 ⊆ connectedComponentIn (b3PierceTube3 ∩ globalInvExtDomain3) W_star :=
    hB0_conn.subset_connectedComponentIn hW_star hB0_sub_gl
  have h_connect_B0 : ∀ W ∈ b3PierceTube3 ∩ globalInvExtDomain3,
      ∃ W_t ∈ b3BaseB0,
        W_t ∈ connectedComponentIn (b3PierceTube3 ∩ globalInvExtDomain3) W := by
    intro W ⟨⟨Z, ⟨s, hs, hdist⟩, hZ_eq⟩, hW_gl⟩
    subst hZ_eq
    by_cases hs_b0 : 171 / 1000 < s ∧ s < 179 / 1000
    · exact ⟨invExpMap3 Z, ⟨Z, ⟨s, hs_b0, hdist⟩, rfl⟩,
        mem_connectedComponentIn ⟨⟨Z, ⟨s, hs, hdist⟩, rfl⟩, hW_gl⟩⟩
    let s_tgt : ℝ := 7 / 40
    let γ : ℝ → Fin 3 → ℂ := fun τ =>
      invExpMap3 (fun k => Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k)
    have hγ_cont : Continuous γ := by
      refine continuous_invExpMap3.comp (continuous_pi fun k => ?_)
      exact continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    have hs_τ_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        s + τ * (s_tgt - s) ∈ Set.Ioo (17 / 100 : ℝ) (10005 / 10000) := by
      intro τ hτ
      have hconv : s + τ * (s_tgt - s) = (1 - τ) * s + τ * s_tgt := by ring
      rw [hconv]
      have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
      by_cases hτ0 : τ = 0
      · subst hτ0; simpa using hs
      · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
        have hs_ge : (17 / 100 : ℝ) * (1 - τ) ≤ s * (1 - τ) :=
          mul_le_mul_of_nonneg_right hs.1.le h1τ
        have hs_le : s * (1 - τ) ≤ (10005 / 10000 : ℝ) * (1 - τ) :=
          mul_le_mul_of_nonneg_right hs.2.le h1τ
        have hlo : 17 / 100 < (1 - τ) * s + τ * s_tgt := by
          dsimp only [s_tgt]; nlinarith [hs_ge, hτ_pos]
        have hhi : (1 - τ) * s + τ * s_tgt < 10005 / 10000 := by
          dsimp only [s_tgt]; nlinarith [hs_le, hτ_pos]
        exact ⟨hlo, hhi⟩
    have hγ_b3 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ b3PierceTube3 := by
      intro τ hτ
      refine ⟨fun k => Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k,
        ⟨s + τ * (s_tgt - s), hs_τ_mem τ hτ, fun k => ?_⟩, rfl⟩
      have heq : Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k -
          b3SlideLog (s + τ * (s_tgt - s)) k = Z k - b3SlideLog s k := by
        simp only [b3SlideLog, b3SlideDir, Complex.real_smul]; push_cast; ring
      rw [Complex.dist_eq, heq, ← Complex.dist_eq]
      exact hdist k
    have hth := b3_thetaEq_bounds
    have hpi := s62_pi_gt_frac
    have him_shift : ∀ τ : ℝ, ∀ k : Fin 3,
        (Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k).im =
          (Z k).im + τ * (s_tgt - s) * b3ThetaEq := by
      intro τ k; simp [b3SlideDir]
    have hd_τs : ∀ τ : ℝ, ∀ k : Fin 3,
        |(Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k).im -
          (s + τ * (s_tgt - s)) * b3ThetaEq| < 1 / 10000000000 := by
      intro τ k
      have h1 := Complex.abs_im_le_norm (Z k - b3SlideLog s k)
      rw [Complex.sub_im, ← Complex.dist_eq] at h1
      have hs0 : (b3SlideLog s k).im = s * b3ThetaEq := by
        simp only [b3SlideLog, b3CenterLog0, b3SlideDir, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
        ring
      rw [him_shift τ k]
      have heq : (Z k).im + τ * (s_tgt - s) * b3ThetaEq - (s + τ * (s_tgt - s)) * b3ThetaEq =
          (Z k).im - (b3SlideLog s k).im := by rw [hs0]; ring
      rw [heq]; exact h1.trans_lt (hdist k)
    have h_im_bounds : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ k : Fin 3,
        0 < (Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k).im ∧
          (Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k).im < Real.pi := by
      intro τ hτ k
      have hm := hs_τ_mem τ hτ
      have hd' := abs_lt.mp (hd_τs τ k)
      have hlo : (35 / 100 : ℝ) < (s + τ * (s_tgt - s)) * b3ThetaEq := by
        nlinarith [hm.1, hth.1]
      have hhi : (s + τ * (s_tgt - s)) * b3ThetaEq < 211 / 100 := by
        nlinarith [hm.2, hth.2]
      exact ⟨by linarith [hd'.1, hlo], by linarith [hd'.2, hhi, hpi]⟩
    have h_in_strip : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        (fun k => Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k) ∈ TubeDomain logStripBase3 := by
      intro τ hτ k
      have hb := h_im_bounds τ hτ k
      change |(Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k).im| < Real.pi
      exact abs_lt.mpr ⟨by linarith [hb.1, hpi], hb.2⟩
    have hγ_gl : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ globalInvExtDomain3 := by
      intro τ hτ
      by_cases hle95 : s + τ * (s_tgt - s) ≤ 95 / 100
      · refine Or.inr ⟨invExpMap3_mem_invariantCutDomain3 (h_in_strip τ hτ), ?_⟩
        have hhi : (s + τ * (s_tgt - s)) * b3ThetaEq ≤ 2 :=
          (mul_le_mul hle95 hth.2.le (by linarith only [hth.1]) (by norm_num)).trans (by norm_num)
        have him_k : ∀ k : Fin 3, (Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k).im ∈
            Set.Ioo (0 : ℝ) (201 / 100) := fun k => by
          have hd2 : (Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k).im <
              (s + τ * (s_tgt - s)) * b3ThetaEq + 1 / 10000000000 :=
            sub_lt_iff_lt_add'.mp (abs_lt.mp (hd_τs τ k)).2
          have hhi2 : (s + τ * (s_tgt - s)) * b3ThetaEq + 1 / 10000000000 ≤ 201 / 100 :=
            (add_le_add hhi (le_refl (1 / 10000000000 : ℝ))).trans
              (by norm_num : (2 : ℝ) + 1 / 10000000000 ≤ 201 / 100)
          exact ⟨(h_im_bounds τ hτ k).1, hd2.trans_le hhi2⟩
        have hca : ∀ k : Fin 3,
            cutArg (γ τ k) = (Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k).im := fun k =>
          cutArg_invExpMap3 (h_in_strip τ hτ) k
        refine ⟨fun k => ?_, fun i j => ?_, ?_⟩
        · change |cutArg (γ τ k)| < Real.pi
          rw [hca k, abs_lt]
          exact ⟨by linarith [(h_im_bounds τ hτ k).1, hpi], (h_im_bounds τ hτ k).2⟩
        · change |cutArg (γ τ i) - cutArg (γ τ j)| < Real.pi
          rw [hca i, hca j, abs_lt]
          exact ⟨by linarith [(him_k i).1, (him_k j).2, hpi],
            by linarith [(him_k i).2, (him_k j).1, hpi]⟩
        · change |cutArg (γ τ 0) + cutArg (γ τ 1) + cutArg (γ τ 2)| < 2 * Real.pi
          rw [hca 0, hca 1, hca 2, abs_lt]
          exact ⟨by linarith [(him_k 0).1, (him_k 1).1, (him_k 2).1, hpi],
            by linarith [(him_k 0).2, (him_k 1).2, (him_k 2).2, hpi]⟩
      · have hgt95 : 95 / 100 < s + τ * (s_tgt - s) := lt_of_not_ge hle95
        have hs_gt95 : 95 / 100 < s := by
          by_contra hs_le
          have hs_le' : s ≤ 95 / 100 := le_of_not_gt hs_le
          have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
          have hconv : s + τ * (s_tgt - s) = (1 - τ) * s + τ * s_tgt := by ring
          have : (1 - τ) * s + τ * s_tgt ≤ 95 / 100 := by
            dsimp only [s_tgt]; nlinarith [hs_le', hτ.1, h1τ]
          linarith only [hgt95, hconv, this]
        let α : ℝ := -(τ * (s_tgt - s) * b3ThetaEq)
        have hdiff_nn : 0 ≤ α := by
          dsimp only [α, s_tgt]
          have hns : 0 < s - 7 / 40 := by linarith only [hs_gt95]
          have : -(τ * (7 / 40 - s) * b3ThetaEq) = τ * (s - 7 / 40) * b3ThetaEq := by ring
          rw [this]
          exact mul_nonneg (mul_nonneg hτ.1 hns.le) (by linarith only [hth.1])
        have hα_hi : α ≤ Real.pi / 2 := by
          have hlt5 : -(τ * (s_tgt - s)) ≤ 505 / 10000 := by linarith only [hgt95, hs.2]
          have hnn : 0 ≤ b3ThetaEq := by linarith only [hth.1]
          have hprod : -(τ * (s_tgt - s)) * b3ThetaEq ≤ (505 / 10000) * (2103301 / 1000000) :=
            mul_le_mul hlt5 hth.2.le hnn (by norm_num)
          have hα_bd : α ≤ (505 / 10000 : ℝ) * (2103301 / 1000000) := by
            dsimp only [α]; rw [← neg_mul]; exact hprod
          have hnum : (505 / 10000 : ℝ) * (2103301 / 1000000) ≤ 11 / 100 := by norm_num
          exact hα_bd.trans (hnum.trans (by linarith only [hpi]))
        rcases hW_gl with hperm | hboch
        · refine Or.inl ?_
          have hZ_strip := b3LogTube3_sub_strip ⟨s, hs, hdist⟩
          have hq4_Z : ∀ k : Fin 3, 0 < (invExpMap3 Z k).re ∧ (invExpMap3 Z k).im < 0 := by
            intro k
            have hd0 := abs_lt.mp (hd_τs 0 k)
            have h0eq : (Z k + ((0 * (s_tgt - s)) : ℝ) • b3SlideDir k).im = (Z k).im := by
              simp
            rw [h0eq, zero_mul, add_zero] at hd0
            have him_lo : Real.pi / 2 < (Z k).im := by
              have hlo : (95 / 100 : ℝ) * (2103300 / 1000000) < s * b3ThetaEq := by
                nlinarith only [hs_gt95, hth.1]
              linarith only [hd0.1, hlo, Real.pi_lt_d4]
            have him_hi : (Z k).im < Real.pi := (abs_lt.mp (hZ_strip k)).2
            have hre_neg : (Complex.exp (Z k)).re < 0 := by
              rw [Complex.exp_re]
              exact mul_neg_of_pos_of_neg (Real.exp_pos _)
                (Real.cos_neg_of_pi_div_two_lt_of_lt him_lo (by linarith [him_hi, hpi]))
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
          have hrot : (fun j => Complex.exp (-(α : ℂ) * Complex.I) * W' j) ∈
              invariantPermutedTube3 :=
            invariantExtendedTube3_subset_invariantPermutedTube3
              (invariantExtendedTube3_eq_invariantTube11D3.symm ▸
                s62_invariantTube11D3_mul_exp_neg_I_of_q4 hW'11
                  ⟨(hπ_q4 0).1, (hπ_q4 0).2⟩ ⟨(hπ_q4 1).1, (hπ_q4 1).2⟩ ⟨hdiff_nn, hα_hi⟩)
          have hrot_inv : permInv3 π⁻¹
              (fun j => Complex.exp (-(α : ℂ) * Complex.I) * W' j) ∈
              invariantPermutedTube3 :=
            invariantPermutedTube3_perm_invariant π⁻¹ hrot
          have h_id : permInv3 π⁻¹
              (fun j => Complex.exp (-(α : ℂ) * Complex.I) * W' j) = γ τ := by
            ext k
            have heq : W' ((Equiv.symm π) (k + 2) + 1) = invExpMap3 Z k := by
              dsimp [W', permInv3]
              rw [s62_fin3_add_one_add_two]
              simp [s62_fin3_add_two_add_one]
            dsimp [permInv3, γ, invExpMap3, b3SlideDir]
            rw [heq]
            dsimp [invExpMap3]
            calc Complex.exp (-(α : ℂ) * Complex.I) * -Complex.exp (Z k)
                = -(Complex.exp (-(α : ℂ) * Complex.I) * Complex.exp (Z k)) := by ring
              _ = -Complex.exp (Z k + (↑(τ * (s_tgt - s)) : ℂ) *
                    ((b3ThetaEq : ℂ) * Complex.I)) := by
                  rw [← Complex.exp_add]; congr 2; dsimp only [α]; push_cast; ring
          rwa [← h_id]
        · refine Or.inr ⟨invExpMap3_mem_invariantCutDomain3 (h_in_strip τ hτ), ?_⟩
          have hboch_im : (fun k => (Z k).im) ∈ bochnerLogBase3 := by
            have h1 := hboch.2
            have hstrip := b3LogTube3_sub_strip ⟨s, hs, hdist⟩
            simpa [cutArg_invExpMap3 hstrip] using h1
          have hca : ∀ k : Fin 3,
              cutArg (γ τ k) = (Z k + ((τ * (s_tgt - s)) : ℝ) • b3SlideDir k).im := fun k =>
            cutArg_invExpMap3 (h_in_strip τ hτ) k
          refine ⟨fun k => ?_, fun i j => ?_, ?_⟩
          · change |cutArg (γ τ k)| < Real.pi
            rw [hca k, abs_lt]
            exact ⟨by linarith [(h_im_bounds τ hτ k).1, hpi], (h_im_bounds τ hτ k).2⟩
          · change |cutArg (γ τ i) - cutArg (γ τ j)| < Real.pi
            rw [hca i, hca j, him_shift τ i, him_shift τ j]
            have heq : (Z i).im + τ * (s_tgt - s) * b3ThetaEq -
                ((Z j).im + τ * (s_tgt - s) * b3ThetaEq) = (Z i).im - (Z j).im := by ring
            rw [heq]; exact hboch_im.2.1 i j
          · change |cutArg (γ τ 0) + cutArg (γ τ 1) + cutArg (γ τ 2)| < 2 * Real.pi
            rw [hca 0, hca 1, hca 2, him_shift τ 0, him_shift τ 1, him_shift τ 2, abs_lt]
            have hsum_hi := (abs_lt.mp hboch_im.2.2).2
            have hb0 := (him_shift τ 0) ▸ (h_im_bounds τ hτ 0).1
            have hb1 := (him_shift τ 1) ▸ (h_im_bounds τ hτ 1).1
            have hb2 := (him_shift τ 2) ▸ (h_im_bounds τ hτ 2).1
            have hα_pos : 0 ≤ -(τ * (s_tgt - s) * b3ThetaEq) := hdiff_nn
            exact ⟨by linarith [hb0, hb1, hb2, hpi], by linarith [hsum_hi, hα_pos]⟩
    have hγ_sub : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (b3PierceTube3 ∩ globalInvExtDomain3) :=
      fun τ hτ => ⟨hγ_b3 τ hτ, hγ_gl τ hτ⟩
    have hconn_im : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).isPreconnected.image γ hγ_cont.continuousOn
    have h0_mem : invExpMap3 Z ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by
      ext k; simp [γ]⟩
    have h1_mem_B0 : γ 1 ∈ b3BaseB0 := by
      refine ⟨fun k => Z k + ((1 * (s_tgt - s)) : ℝ) • b3SlideDir k,
        ⟨s_tgt, ⟨by norm_num [s_tgt], by norm_num [s_tgt]⟩, fun k => ?_⟩, rfl⟩
      have heq : Z k + ((1 * (s_tgt - s)) : ℝ) • b3SlideDir k - b3SlideLog s_tgt k =
          Z k - b3SlideLog s k := by
        simp only [b3SlideLog, b3SlideDir, Complex.real_smul]; push_cast; ring
      rw [Complex.dist_eq, heq, ← Complex.dist_eq]; exact hdist k
    have h1_mem_im : γ 1 ∈ γ '' Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hsub_cc : γ '' Set.Icc (0 : ℝ) 1 ⊆
        connectedComponentIn (b3PierceTube3 ∩ globalInvExtDomain3) (invExpMap3 Z) :=
      hconn_im.subset_connectedComponentIn h0_mem (by
        rintro _ ⟨τ, hτ, rfl⟩; exact hγ_sub hτ)
    exact ⟨γ 1, h1_mem_B0, hsub_cc h1_mem_im⟩
  have hS_sub : b3PierceTube3 ∩ globalInvExtDomain3 ⊆
      connectedComponentIn (b3PierceTube3 ∩ globalInvExtDomain3) W_star := by
    intro W hW
    obtain ⟨Wt, hWt_B0, hWt_cc⟩ := h_connect_B0 W hW
    have h1 := (connectedComponentIn_eq hWt_cc).trans
      (connectedComponentIn_eq (hB0_in_cc hWt_B0)).symm
    rw [← h1]
    exact mem_connectedComponentIn hW
  have h_eq : b3PierceTube3 ∩ globalInvExtDomain3 =
      connectedComponentIn (b3PierceTube3 ∩ globalInvExtDomain3) W_star :=
    Set.Subset.antisymm hS_sub (connectedComponentIn_subset _ _)
  rw [h_eq]
  exact isPreconnected_connectedComponentIn

theorem equilateralPierceWitness62_cutArg_gt_two_pi_div_three :
    ∀ k : Fin 3, 2 * Real.pi / 3 < cutArg (equilateralPierceWitness62 k) := by
  intro k
  have hk : equilateralPierceWitness62 k = 33 - 56 * Complex.I := by
    fin_cases k <;> rfl
  rw [hk]
  have hth : (2103300 / 1000000 : ℝ) < cutArg (33 - 56 * Complex.I) := b3_thetaEq_bounds.1
  have hpi := Real.pi_lt_d4
  linarith only [hth, hpi]

theorem equilateralPierceWitness62_mem_kallenWightmanDomain3_diff_stage61 :
    equilateralPierceWitness62 ∈ kallenWightmanDomain3 \ stage61InvExtDomain3 := by
  let w : ℂ := 33 - 56 * Complex.I
  have hw_eq : equilateralPierceWitness62 = fun _ => w := by
    ext k; fin_cases k <;> rfl
  have hw_cut : w ∉ nonnegRealRay := by
    intro ⟨h0, _⟩
    have him : w.im = -56 := by simp [w]
    linarith only [him, h0]
  have hkw : equilateralPierceWitness62 ∈ kallenWightmanDomain3 := by
    rw [hw_eq]; exact (mem_kallenWightmanDomain3_equilateral_iff w).mpr hw_cut
  refine ⟨hkw, ?_⟩
  have hn65 : ∀ k : Fin 3, ‖equilateralPierceWitness62 k‖ = 65 := fun k => by
    have hk : equilateralPierceWitness62 k = w := by rw [hw_eq]
    have hsq : ‖w‖ ^ 2 = 65 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w]; norm_num
    rw [hk]
    nlinarith only [hsq, norm_nonneg w]
  intro hs61
  rcases hs61 with ((hgl | h0) | h1) | h2
  · rcases hgl with hperm | hboch
    · refine equilateral_near_disjoint_invariantPermutedTube3 (fun k => by rw [hw_eq]; exact hw_cut)
        (fun i j => by rw [hn65 i, hn65 j]; norm_num) ?_ hperm
      exact Or.inl fun k => (equilateralPierceWitness62_cutArg_gt_two_pi_div_three k).le
    · have hsum := (abs_lt.mp hboch.2.2.2).2
      have ha0 := equilateralPierceWitness62_cutArg_gt_two_pi_div_three 0
      have ha1 := equilateralPierceWitness62_cutArg_gt_two_pi_div_three 1
      have ha2 := equilateralPierceWitness62_cutArg_gt_two_pi_div_three 2
      linarith only [hsum, ha0, ha1, ha2]
  · linarith only [(s62_norm_stage61PierceTube3 h0).2.1, hn65 0]
  · rcases h1 with ⟨W', hW', hW_eq⟩
    have heq : permInv3 (Equiv.swap 1 2) W' 1 = W' 1 := rfl
    have h1' := congrFun hW_eq 1
    rw [heq] at h1'
    linarith only [(s62_norm_stage61PierceTube3 hW').2.2.2.1, h1' ▸ hn65 1]
  · rcases h2 with ⟨W', hW', hW_eq⟩
    have heq : permInv3 (Equiv.swap 0 1) W' 0 = W' 0 := rfl
    have h0' := congrFun hW_eq 0
    rw [heq] at h0'
    linarith only [(s62_norm_stage61PierceTube3 hW').2.1, h0' ▸ hn65 0]

theorem equilateralPierceWitness62_mem_b3PierceTube3 :
    equilateralPierceWitness62 ∈ b3PierceTube3 := by
  refine ⟨b3SlideLog 1, ⟨1, ⟨by norm_num, by norm_num⟩, fun k => ?_⟩, ?_⟩
  · simp
  · ext k
    have hk : equilateralPierceWitness62 k = 33 - 56 * Complex.I := by
      fin_cases k <;> rfl
    rw [hk]
    have hn65 : ‖(33 : ℂ) - 56 * Complex.I‖ = 65 := by
      have hsq : ‖(33 : ℂ) - 56 * Complex.I‖ ^ 2 = 65 ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
      nlinarith only [hsq, norm_nonneg ((33 : ℂ) - 56 * Complex.I)]
    have hpol := norm_mul_exp_cutArg ((33 : ℂ) - 56 * Complex.I)
    rw [hn65] at hpol
    dsimp [invExpMap3, b3SlideLog, b3CenterLog0, b3SlideDir, b3ThetaEq]
    have hexp : Complex.exp ((Real.log 65 : ℂ) +
        (1 : ℂ) * ((cutArg (33 - 56 * Complex.I) : ℂ) * Complex.I)) =
        -((33 : ℂ) - 56 * Complex.I) := by
      rw [one_mul, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (by norm_num : (0 : ℝ) < 65), hpol]
    rw [hexp, neg_neg]

def stage62InvExtDomain3 : Set (Fin 3 → ℂ) :=
  stage62MidInvExtDomain3 ∪ b3PierceTube3

def stage62ConfigExtDomain3 : Set (Fin 3 → Fin 4 → ℂ) :=
  invariantMap3 ⁻¹' stage62InvExtDomain3

theorem isOpen_stage62InvExtDomain3 : IsOpen stage62InvExtDomain3 :=
  isOpen_stage62MidInvExtDomain3.union b3PierceTube3_open

theorem isConnected_stage62InvExtDomain3 : IsConnected stage62InvExtDomain3 := by
  obtain ⟨W₀, hW₀⟩ := b3BaseB0_ne
  have hW₀_inter : W₀ ∈ stage62MidInvExtDomain3 ∩ b3PierceTube3 :=
    ⟨(b3BaseB0_sub_inter hW₀).2, (b3BaseB0_sub_inter hW₀).1⟩
  exact ⟨⟨W₀, Or.inl hW₀_inter.1⟩,
    isConnected_stage62MidInvExtDomain3.isPreconnected.union'
      ⟨W₀, hW₀_inter⟩ b3PierceTube3_connected.isPreconnected⟩

theorem stage62InvExtDomain3_subset_invariantCutDomain3 :
    stage62InvExtDomain3 ⊆ invariantCutDomain3 := by
  rintro W (hmid | hb3)
  · exact stage62MidInvExtDomain3_subset_invariantCutDomain3 hmid
  · exact b3PierceTube3_sub_cut hb3

theorem stage62InvExtDomain3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ stage62InvExtDomain3) :
    permInv3 π W ∈ stage62InvExtDomain3 := by
  rcases hW with hmid | hb3
  · exact Or.inl (stage62MidInvExtDomain3_perm_invariant π hmid)
  · exact Or.inr (b3_pierceTube3_perm_invariant π hb3)

theorem isOpen_stage62ConfigExtDomain3 : IsOpen stage62ConfigExtDomain3 :=
  isOpen_stage62InvExtDomain3.preimage continuous_invariantMap3

theorem isConnected_stage62ConfigExtDomain3 : IsConnected stage62ConfigExtDomain3 :=
  isConnected_preimage_invariantMap3
    stage62InvExtDomain3_subset_invariantCutDomain3
    isConnected_stage62InvExtDomain3

private lemma isHolomorphicExtensionDomainC_stage62Mid_stage62 :
    IsHolomorphicExtensionDomainC stage62MidInvExtDomain3 stage62InvExtDomain3 := by
  exact isHolomorphicExtensionDomainC_union_of_hartogsDiscOn
    isOpen_stage62MidInvExtDomain3 isConnected_stage62MidInvExtDomain3
    b3PierceTube3_open b3PierceTube3_connected
    b3PierceTube3_inter_stage62Mid_preconnected
    b3BaseB0_open b3BaseB0_ne b3BaseB0_sub_inter
    b3DomUW_open_and_sub_cut.1 Metric.isOpen_ball
    b3PierceTube3_sub_domU
    (fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; linarith)
    b3HartogsDisc_contDiffOn
    (fun W _ => b3HartogsDisc_zero W)
    (fun W hW u hu => Or.inl (Or.inl (Or.inl
      (globalInvExtDomain3_ssubset_stage61InvExtDomain3.1
        (b3HartogsDisc_sphere_mem_global hW hu)))))
    (fun W hW u hu => Or.inl (Or.inl (Or.inl
      (globalInvExtDomain3_ssubset_stage61InvExtDomain3.1
        (b3HartogsDisc_base_mem_global hW hu)))))

theorem isHolomorphicExtensionDomainC_stage61_stage62InvExtDomain3 :
    IsHolomorphicExtensionDomainC stage61InvExtDomain3 stage62InvExtDomain3 :=
  isHolomorphicExtensionDomainC_trans
    isHolomorphicExtensionDomainC_stage61_stage62Mid
    isHolomorphicExtensionDomainC_stage62Mid_stage62

theorem isHolomorphicExtensionDomainC_invariantPermutedTube3_stage62InvExtDomain3 :
    IsHolomorphicExtensionDomainC invariantPermutedTube3 stage62InvExtDomain3 :=
  isHolomorphicExtensionDomainC_trans
    isHolomorphicExtensionDomainC_invariantPermutedTube3_stage61InvExtDomain3
    isHolomorphicExtensionDomainC_stage61_stage62InvExtDomain3

theorem witnessCutMinusGlobal3_mem_stage62InvExtDomain3 :
    witnessCutMinusGlobal3 ∈ stage62InvExtDomain3 :=
  Or.inl (Or.inl (Or.inl (Or.inr witnessCutMinusGlobal3_mem_b2PierceTube3_diff_stage61.1)))

theorem equilateralPierceWitness62_mem_stage62InvExtDomain3 :
    equilateralPierceWitness62 ∈ stage62InvExtDomain3 :=
  Or.inr equilateralPierceWitness62_mem_b3PierceTube3

theorem stage61InvExtDomain3_ssubset_stage62InvExtDomain3 :
    stage61InvExtDomain3 ⊂ stage62InvExtDomain3 := by
  refine ⟨fun W hW => Or.inl (Or.inl (Or.inl (Or.inl hW))), fun hsub => ?_⟩
  exact witnessCutMinusGlobal3_mem_b2PierceTube3_diff_stage61.2
    (hsub witnessCutMinusGlobal3_mem_stage62InvExtDomain3)

theorem not_isDomainOfHolomorphyC_stage61InvExtDomain3 :
    ¬ IsDomainOfHolomorphyC stage61InvExtDomain3 := by
  intro h_hol
  have h_eq := h_hol.2.2 stage62InvExtDomain3
    isHolomorphicExtensionDomainC_stage61_stage62InvExtDomain3
  have hmem : witnessCutMinusGlobal3 ∈ stage61InvExtDomain3 := by
    rw [← h_eq]; exact witnessCutMinusGlobal3_mem_stage62InvExtDomain3
  exact witnessCutMinusGlobal3_mem_b2PierceTube3_diff_stage61.2 hmem

theorem not_isDomainOfHolomorphy_stage61ConfigExtDomain3 :
    ¬ IsDomainOfHolomorphy stage61ConfigExtDomain3 := by
  change ¬ IsDomainOfHolomorphy (invariantMap3 ⁻¹' stage61InvExtDomain3)
  exact not_isDomainOfHolomorphy_preimage_invariantMap3_of_hartogs
    isOpen_stage61InvExtDomain3 isConnected_stage61InvExtDomain3
    stage61InvExtDomain3_subset_invariantCutDomain3
    b2PierceTube3_open b2PierceTube3_connected
    b2PierceTube3_inter_stage61_preconnected
    b2BaseB0_open b2BaseB0_ne b2BaseB0_sub_inter
    b2DomUW_open_and_sub_cut.1 Metric.isOpen_ball
    b2PierceTube3_sub_domU b2DomUW_open_and_sub_cut.2
    (fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      rw [Metric.mem_ball, dist_zero_right]; linarith)
    b2HartogsDisc_contDiffOn
    (fun W hW u hu => b2HartogsDisc_mem_cut hW hu)
    (fun W hW => b2HartogsDisc_zero hW)
    (fun W hW u hu => globalInvExtDomain3_ssubset_stage61InvExtDomain3.1
      (b2HartogsDisc_sphere_mem_global hW hu))
    (fun W hW u hu => globalInvExtDomain3_ssubset_stage61InvExtDomain3.1
      (b2HartogsDisc_base_mem_global hW hu))
    witnessCutMinusGlobal3_mem_b2PierceTube3_diff_stage61

theorem invariant_threePoint_stage62_poincare_extension {η : ℂ}
    {f : (Fin 3 → Fin 4 → ℂ) → ℂ}
    (hf_diff : DifferentiableOn ℂ f (permutedExtendedTube 3))
    (hf_poin : IsComplexPoincareInvariantOn 3 (permutedExtendedTube 3) f)
    (hf_perm : ∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ permutedExtendedTube 3,
      f (z ∘ π) = η ^ permInversions π * f z) :
    ∃ (G : (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ G stage62InvExtDomain3 ∧
      IsPermInvariantC3 stage62InvExtDomain3 η G ∧
      AnalyticOnNhd ℂ (G ∘ invariantMap3) stage62ConfigExtDomain3 ∧
      IsComplexPoincareInvariantOn 3 stage62ConfigExtDomain3 (G ∘ invariantMap3) ∧
      (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ stage62ConfigExtDomain3,
        (G ∘ invariantMap3) (z ∘ π) = η ^ permInversions π * (G ∘ invariantMap3) z) ∧
      Set.EqOn (G ∘ invariantMap3) f (permutedExtendedTube 3) ∧
      (∀ G' : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G' stage62InvExtDomain3 →
        Set.EqOn (G' ∘ invariantMap3) f (permutedExtendedTube 3) →
        Set.EqOn G' G stage62InvExtDomain3) ∧
      (∀ F' : (Fin 3 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F' stage62ConfigExtDomain3 →
        Set.EqOn F' f (permutedExtendedTube 3) →
        Set.EqOn F' (G ∘ invariantMap3) stage62ConfigExtDomain3) := by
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
    isHolomorphicExtensionDomainC_invariantPermutedTube3_stage62InvExtDomain3.2.2.2 g hg_diff
  have hG_an : AnalyticOnNhd ℂ G stage62InvExtDomain3 :=
    analyticOnNhd_of_differentiableOnC isOpen_stage62InvExtDomain3 hG_diff
  have h_sub_perm : invariantPermutedTube3 ⊆ stage62InvExtDomain3 :=
    isHolomorphicExtensionDomainC_invariantPermutedTube3_stage62InvExtDomain3.2.2.1
  have h_sym := invariant_extension_threePoint_symmetries isOpen_invariantPermutedTube3
    isConnected_invariantPermutedTube3.nonempty h_sub_perm
    isOpen_stage62InvExtDomain3 isConnected_stage62InvExtDomain3
    stage62InvExtDomain3_subset_invariantCutDomain3
    (fun π _ hW => invariantPermutedTube3_perm_invariant π hW)
    (fun π _ hW => stage62InvExtDomain3_perm_invariant π hW)
    hG_diff hG_eq hg_perm
  have hF_an : AnalyticOnNhd ℂ (G ∘ invariantMap3) stage62ConfigExtDomain3 :=
    hG_an.comp (analyticOnNhd_invariantMap3.mono (Set.subset_univ _)) (fun _ hz => hz)
  have hF_eq : Set.EqOn (G ∘ invariantMap3) f (permutedExtendedTube 3) := fun z hz => by
    have hz' : z ∈ invariantMap3 ⁻¹' invariantPermutedTube3 := by
      rwa [← permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
    have h1 := hG_eq hz'
    have h2 := hg_eq hz'
    dsimp [Function.comp] at h2 ⊢
    rw [h1, ← h2]
  have hpet_sub_s62 : permutedExtendedTube 3 ⊆ stage62ConfigExtDomain3 := by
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
    exact holomorphicExtensionC_unique isOpen_stage62InvExtDomain3
      isConnected_stage62InvExtDomain3.isPreconnected isOpen_invariantPermutedTube3
      isConnected_invariantPermutedTube3.nonempty h_sub_perm
      hG'_diff hG_diff hG'_eq_g hG_eq
  · exact holomorphicExtension_unique isOpen_stage62ConfigExtDomain3
      isConnected_stage62ConfigExtDomain3.isPreconnected (isOpen_permutedExtendedTube 3)
      (isConnected_permutedExtendedTube 3).nonempty hpet_sub_s62
      hF'_diff hF_an.differentiableOn hF'_eq hF_eq

theorem wightman_threePoint_stage62_poincare_extension (W : WightmanFamily Unit) {η : ℂ}
    (hη : η = 1 ∨ η = -1) (E : TubeExtension W) (h_cov : TubeCovariant trivialRep E)
    (h_tr : TubeTranslationInvariant E)
    (hperm : ExtendedTubePermLocalityAt 3 η (spinor_H_ext trivialRep W E)) :
    ∃ (G : (Fin 3 → ℂ) → ℂ),
      AnalyticOnNhd ℂ G stage62InvExtDomain3 ∧
      IsPermInvariantC3 stage62InvExtDomain3 η G ∧
      Set.EqOn G (wightmanInvExt3 W η E) invariantPermutedTube3 ∧
      AnalyticOnNhd ℂ (G ∘ invariantMap3) stage62ConfigExtDomain3 ∧
      IsComplexPoincareInvariantOn 3 stage62ConfigExtDomain3 (G ∘ invariantMap3) ∧
      (∀ (π : Equiv.Perm (Fin 3)), ∀ z ∈ stage62ConfigExtDomain3,
        (G ∘ invariantMap3) (z ∘ π) = η ^ permInversions π * (G ∘ invariantMap3) z) ∧
      Set.EqOn (G ∘ invariantMap3)
        (wightmanPermutedTubeExt trivialRep W η E 3 default) (permutedExtendedTube 3) ∧
      (∀ G' : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ G' stage62InvExtDomain3 →
        Set.EqOn G' (wightmanInvExt3 W η E) invariantPermutedTube3 →
        Set.EqOn G' G stage62InvExtDomain3) ∧
      (∀ F' : (Fin 3 → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F' stage62ConfigExtDomain3 →
        Set.EqOn F' (wightmanPermutedTubeExt trivialRep W η E 3 default)
          (permutedExtendedTube 3) →
        Set.EqOn F' (G ∘ invariantMap3) stage62ConfigExtDomain3) := by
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
    invariant_threePoint_stage62_poincare_extension hf_diff hf_poin hf_perm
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

theorem stage6_2_deep_piercing_equilateral_and_barrier_summary :
    (∀ {m : ℕ} {Φ : (Fin m → ℂ) → ℝ} {M : ℝ} {D W : Set (Fin m → ℂ)}
        {γ : (Fin m → ℂ) → ℂ → (Fin m → ℂ)},
        IsBarrierUpperBoundOn Φ M D →
        SatisfiesDiscMaxPrinciple Φ γ W →
        (∀ z ∈ W, γ z 0 = z) →
        (∀ z ∈ W, ∀ u ∈ Metric.sphere (0 : ℂ) 1, γ z u ∈ D) →
        IsBarrierUpperBoundOn Φ M (D ∪ W)) ∧
      ¬ (stage61InvExtDomain3 ⊆ kallenWightmanDomain3) ∧
      ¬ (kallenWightmanDomain3 ⊆ stage61InvExtDomain3) ∧
      (∀ Ω : Set (Fin 3 → ℂ),
        IsHolomorphicExtensionDomainC invariantPermutedTube3 Ω →
        IsDomainOfHolomorphyC Ω →
        Ω ≠ kallenWightmanDomain3) ∧
      (∀ {w : ℂ}, w ∉ nonnegRealRay → ∀ {R : Fin 3 → ℝ}, (∀ k, 0 < R k) →
        (Real.sqrt (R 2) > Real.sqrt (R 0) + Real.sqrt (R 1) ∨
          Real.sqrt (R 0) > Real.sqrt (R 1) + Real.sqrt (R 2) ∨
          Real.sqrt (R 1) > Real.sqrt (R 2) + Real.sqrt (R 0)) →
        (fun k => ((R k : ℝ) : ℂ) * w) ∈ invariantPermutedTube3) ∧
      witnessCutMinusGlobal3 ∈ stage62InvExtDomain3 \ stage61InvExtDomain3 ∧
      equilateralPierceWitness62 ∈ (stage62InvExtDomain3 ∩ kallenWightmanDomain3) \
        stage61InvExtDomain3 ∧
      (∀ k : Fin 3, 2 * Real.pi / 3 < cutArg (equilateralPierceWitness62 k)) ∧
      stage61InvExtDomain3 ⊂ stage62InvExtDomain3 ∧
      IsOpen stage62InvExtDomain3 ∧
      IsConnected stage62InvExtDomain3 ∧
      IsHolomorphicExtensionDomainC invariantPermutedTube3 stage62InvExtDomain3 ∧
      ¬ IsDomainOfHolomorphyC stage61InvExtDomain3 ∧
      ¬ IsDomainOfHolomorphy stage61ConfigExtDomain3 :=
  ⟨fun hD hmax hγ0 hsph => hartogsStep_barrier_le hD hmax hγ0 hsph,
    not_stage61InvExtDomain3_subset_kallenWightmanDomain3,
    not_kallenWightmanDomain3_subset_stage61InvExtDomain3,
    not_isEnvelopeOfHolomorphyC_invariantPermutedTube3_kallenWightmanDomain3,
    fun {_} hw {_} hR hcone => mem_invariantPermutedTube3_of_equalPhase_sqrt_gt_add hw hR hcone,
    ⟨witnessCutMinusGlobal3_mem_stage62InvExtDomain3,
      witnessCutMinusGlobal3_mem_b2PierceTube3_diff_stage61.2⟩,
    ⟨⟨equilateralPierceWitness62_mem_stage62InvExtDomain3,
      equilateralPierceWitness62_mem_kallenWightmanDomain3_diff_stage61.1⟩,
      equilateralPierceWitness62_mem_kallenWightmanDomain3_diff_stage61.2⟩,
    equilateralPierceWitness62_cutArg_gt_two_pi_div_three,
    stage61InvExtDomain3_ssubset_stage62InvExtDomain3,
    isOpen_stage62InvExtDomain3,
    isConnected_stage62InvExtDomain3,
    isHolomorphicExtensionDomainC_invariantPermutedTube3_stage62InvExtDomain3,
    not_isDomainOfHolomorphyC_stage61InvExtDomain3,
    not_isDomainOfHolomorphy_stage61ConfigExtDomain3⟩

end

end QFT
