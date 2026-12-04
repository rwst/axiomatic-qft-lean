import QFT.Envelope.Core.Statements
import QFT.Envelope.Core.Spacelike.Connectedness

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Filter Complex Matrix
namespace QFT
noncomputable section

private lemma branch_conn_type1_bil_lim {n : ℕ} {y₀ : Fin n → Fin 4 → ℝ}
    {G_ref : Matrix (Fin 4) (Fin 4) ℝ}
    (hG_ref_lor : G_refᵀ * minkowskiMetricReal * G_ref = minkowskiMetricReal)
    {sgn_ref : ℝ} (hsgn_ref : sgn_ref = 1 ∨ sgn_ref = -1)
    {z_seq : ℕ → Fin n → Fin 4 → ℂ}
    (hz_lim : ∀ i μ, Tendsto (fun k => z_seq k i μ) atTop (𝓝 (coeReal n y₀ i μ)))
    {sgn_seq : ℕ → ℝ} {u4_seq : ℕ → Fin n → Fin 4 → ℂ}
    {M4_seq : ℕ → SpecialSpecialComplexLorentzGroup}
    (hsgn_seq : ∀ k, sgn_seq k = 1 ∨ sgn_seq k = -1)
    (hM4z : ∀ k, M4_seq k • u4_seq k = z_seq k) :
    ∀ a b : Fin (n - 1),
      Tendsto (fun k => (complexMinkowskiBilin (sgn_seq k • dVecC (u4_seq k) a)
        (sgn_seq k • dVecC (u4_seq k) b)).re) atTop
        (𝓝 (minkowskiInner (sgn_ref • (G_ref *ᵥ dVec y₀ a))
          (sgn_ref • (G_ref *ᵥ dVec y₀ b)))) := by
  intro a b
  have hsgn2 : ∀ k, sgn_seq k * sgn_seq k = 1 := fun k => by
    rcases hsgn_seq k with h | h <;> simp [h]
  have hsgn_ref2 : sgn_ref * sgn_ref = 1 := by rcases hsgn_ref with h | h <;> simp [h]
  have hbil_eq : ∀ k,
      complexMinkowskiBilin (sgn_seq k • dVecC (u4_seq k) a)
        (sgn_seq k • dVecC (u4_seq k) b) =
        complexMinkowskiBilin (dVecC (z_seq k) a) (dVecC (z_seq k) b) := fun k => by
    have ha : dVecC (z_seq k) a = (M4_seq k).val.val *ᵥ dVecC (u4_seq k) a := by
      rw [← dVecC_smul, hM4z k]
    have hb : dVecC (z_seq k) b = (M4_seq k).val.val *ᵥ dVecC (u4_seq k) b := by
      rw [← dVecC_smul, hM4z k]
    have hM := complexMinkowskiBilin_mulVec_eq (M4_seq k).val.val (M4_seq k).property.1
      (dVecC (u4_seq k) a) (dVecC (u4_seq k) b)
    rw [← ha, ← hb] at hM
    rw [hM]
    have heq : complexMinkowskiBilin (sgn_seq k • dVecC (u4_seq k) a)
        (sgn_seq k • dVecC (u4_seq k) b) =
        ((sgn_seq k * sgn_seq k : ℝ) : ℂ) *
          complexMinkowskiBilin (dVecC (u4_seq k) a) (dVecC (u4_seq k) b) := by
      simp only [complexMinkowskiBilin_explicit, Pi.smul_apply, Complex.real_smul,
        Complex.ofReal_mul]
      ring
    rw [heq, hsgn2 k, Complex.ofReal_one, one_mul]
  have heq_re : (fun k => (complexMinkowskiBilin (sgn_seq k • dVecC (u4_seq k) a)
      (sgn_seq k • dVecC (u4_seq k) b)).re) =
      fun k => (complexMinkowskiBilin (dVecC (z_seq k) a) (dVecC (z_seq k) b)).re := by
    ext k; exact congrArg Complex.re (hbil_eq k)
  rw [heq_re]
  have hdZ_lim : ∀ j μ, Tendsto (fun k => dVecC (z_seq k) j μ) atTop (𝓝 (dVec y₀ j μ : ℂ)) :=
    fun j μ => by
      have hj := j.isLt
      have heq : (dVec y₀ j μ : ℂ) =
          coeReal n y₀ ⟨j.val, by omega⟩ μ - coeReal n y₀ ⟨j.val + 1, by omega⟩ μ := by
        simp [dVec, coeReal]
      rw [heq]
      exact (hz_lim ⟨j.val, by omega⟩ μ).sub (hz_lim ⟨j.val + 1, by omega⟩ μ)
  have hC_lim : Tendsto (fun k => complexMinkowskiBilin (dVecC (z_seq k) a) (dVecC (z_seq k) b))
      atTop (𝓝 (complexMinkowskiBilin (fun μ => (dVec y₀ a μ : ℂ))
        (fun μ => (dVec y₀ b μ : ℂ)))) := by
    simp_rw [complexMinkowskiBilin_explicit]
    exact (((hdZ_lim a 0).mul (hdZ_lim b 0)).sub ((hdZ_lim a 1).mul (hdZ_lim b 1))).sub
      ((hdZ_lim a 2).mul (hdZ_lim b 2)) |>.sub ((hdZ_lim a 3).mul (hdZ_lim b 3))
  have hlim_val : (complexMinkowskiBilin (fun μ => (dVec y₀ a μ : ℂ))
      (fun μ => (dVec y₀ b μ : ℂ))).re =
      minkowskiInner (sgn_ref • (G_ref *ᵥ dVec y₀ a)) (sgn_ref • (G_ref *ᵥ dVec y₀ b)) := by
    rw [(complexMinkowskiBilin_re_im _ _).1]
    have him0 : (fun μ => ((dVec y₀ a μ : ℂ)).im) = 0 := by ext μ; simp
    have him1 : (fun μ => ((dVec y₀ b μ : ℂ)).im) = 0 := by ext μ; simp
    have hre0 : (fun μ => ((dVec y₀ a μ : ℂ)).re) = dVec y₀ a := by ext μ; simp
    have hre1 : (fun μ => ((dVec y₀ b μ : ℂ)).re) = dVec y₀ b := by ext μ; simp
    rw [him0, him1, hre0, hre1]
    have hmz : minkowskiInner (0 : Fin 4 → ℝ) 0 = 0 := by simp [minkowskiInner_explicit]
    rw [hmz, sub_zero, mi_smul_left, mi_smul_right, real_lorentz_preserves_inner hG_ref_lor,
      ← mul_assoc, hsgn_ref2, one_mul]
  rw [← hlim_val]
  exact (Complex.continuous_re.tendsto _).comp hC_lim

private lemma branch_conn_type1_V0_only {m : ℕ}
    {V_seq : ℕ → Fin m → Fin 4 → ℂ} {Vsum : ℕ → Fin 4 → ℂ}
    {dCanon : Fin m → Fin 4 → ℝ} {w : Fin m → ℝ} {D_seq : ℕ → ℝ} {m₀ : ℝ}
    (hm₀_pos : 0 < m₀) (hD_pos : ∀ k, 0 < D_seq k) (hD_lim : Tendsto D_seq atTop (𝓝 m₀))
    (hdC_U : ∑ j, w j • dCanon j = ![m₀, 0, 0, 0])
    (hVsum_eq : ∀ k, Vsum k = ∑ l, w l • V_seq k l)
    (hVsum_re : ∀ k, (fun μ => (Vsum k μ).re) = ![D_seq k, 0, 0, 0])
    (hVsum_im : ∀ μ, Tendsto (fun k => (Vsum k μ).im) atTop (𝓝 0))
    (hV_im : ∀ j μ, Tendsto (fun k => (V_seq k j μ).im) atTop (𝓝 0))
    (hbil_lim : ∀ a b,
      Tendsto (fun k => (complexMinkowskiBilin (V_seq k a) (V_seq k b)).re) atTop
        (𝓝 (minkowskiInner (dCanon a) (dCanon b)))) :
    ∀ j, Tendsto (fun k => (V_seq k j 0).re) atTop (𝓝 (dCanon j 0)) := fun j => by
  have hU_V_bil : Tendsto (fun k => (complexMinkowskiBilin (Vsum k) (V_seq k j)).re) atTop
      (𝓝 (m₀ * dCanon j 0)) := by
    have heq : (fun k => (complexMinkowskiBilin (Vsum k) (V_seq k j)).re) =
        fun k => ∑ l, w l * (complexMinkowskiBilin (V_seq k l) (V_seq k j)).re := by
      ext k
      rw [hVsum_eq k]
      have hlin : complexMinkowskiBilin (∑ l, w l • V_seq k l) (V_seq k j) =
          ∑ l, (w l : ℂ) * complexMinkowskiBilin (V_seq k l) (V_seq k j) := by
        simp only [complexMinkowskiBilin_explicit, Finset.sum_apply, Pi.smul_apply,
          Complex.real_smul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hlin, Complex.re_sum]
      refine Finset.sum_congr rfl fun l _ => by simp
    rw [heq]
    have hsum_val : m₀ * dCanon j 0 = ∑ l, w l * minkowskiInner (dCanon l) (dCanon j) := by
      have h1 : minkowskiInner ![m₀, 0, 0, 0] (dCanon j) = m₀ * dCanon j 0 := by
        simp [minkowskiInner_explicit]
      rw [← h1, ← hdC_U]
      simp only [minkowskiInner_explicit, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum_val]
    exact tendsto_finsetSum _ fun l _ => tendsto_const_nhds.mul (hbil_lim l j)
  have hprod_lim : Tendsto (fun k => D_seq k * (V_seq k j 0).re) atTop (𝓝 (m₀ * dCanon j 0)) := by
    have him_bil : Tendsto
        (fun k => minkowskiInner (fun μ => (Vsum k μ).im) (fun μ => (V_seq k j μ).im))
        atTop (𝓝 0) := by
      have hzero : minkowskiInner (0 : Fin 4 → ℝ) 0 = 0 := by simp [minkowskiInner_explicit]
      rw [← hzero]
      have ht : Tendsto (fun k => ((fun μ => (Vsum k μ).im), (fun μ => (V_seq k j μ).im)))
          atTop (𝓝 ((0 : Fin 4 → ℝ), (0 : Fin 4 → ℝ))) := by
        rw [nhds_prod_eq]
        exact (tendsto_pi_nhds.mpr hVsum_im).prodMk (tendsto_pi_nhds.mpr (hV_im j))
      have h_lim := (continuous_minkowskiInner.tendsto ((0 : Fin 4 → ℝ), (0 : Fin 4 → ℝ))).comp ht
      simpa only [Function.comp_def] using h_lim
    have heq : (fun k => D_seq k * (V_seq k j 0).re) = fun k =>
        (complexMinkowskiBilin (Vsum k) (V_seq k j)).re +
          minkowskiInner (fun μ => (Vsum k μ).im) (fun μ => (V_seq k j μ).im) := by
      ext k
      rw [(complexMinkowskiBilin_re_im (Vsum k) (V_seq k j)).1, hVsum_re k]
      change D_seq k * (V_seq k j 0).re =
        minkowskiInner ![D_seq k, 0, 0, 0] (fun μ => (V_seq k j μ).re) -
          minkowskiInner (fun μ => (Vsum k μ).im) (fun μ => (V_seq k j μ).im) +
          minkowskiInner (fun μ => (Vsum k μ).im) (fun μ => (V_seq k j μ).im)
      simp [minkowskiInner_explicit]
    rw [heq]
    simpa using hU_V_bil.add him_bil
  have hdiv := hprod_lim.div hD_lim hm₀_pos.ne'
  rw [mul_div_cancel_left₀ _ hm₀_pos.ne'] at hdiv
  exact hdiv.congr fun k => mul_div_cancel_left₀ _ (hD_pos k).ne'

private lemma branch_conn_type1_sp_mi {m : ℕ}
    {V_seq : ℕ → Fin m → Fin 4 → ℂ} {dCanon : Fin m → Fin 4 → ℝ}
    (hV_im : ∀ j μ, Tendsto (fun k => (V_seq k j μ).im) atTop (𝓝 0))
    (hbil_lim : ∀ a b,
      Tendsto (fun k => (complexMinkowskiBilin (V_seq k a) (V_seq k b)).re) atTop
        (𝓝 (minkowskiInner (dCanon a) (dCanon b))))
    (hV0 : ∀ j, Tendsto (fun k => (V_seq k j 0).re) atTop (𝓝 (dCanon j 0))) :
    (∀ j, Tendsto
      (fun k => (V_seq k j 1).re ^ 2 + (V_seq k j 2).re ^ 2 + (V_seq k j 3).re ^ 2)
      atTop (𝓝 (dCanon j 1 ^ 2 + dCanon j 2 ^ 2 + dCanon j 3 ^ 2))) ∧
    (∀ a b, Tendsto
      (fun k => minkowskiInner (fun μ => (V_seq k a μ).re) (fun μ => (V_seq k b μ).re))
      atTop (𝓝 (minkowskiInner (dCanon a) (dCanon b)))) := by
  have him_bil : ∀ a b, Tendsto
      (fun k => minkowskiInner (fun μ => (V_seq k a μ).im) (fun μ => (V_seq k b μ).im))
      atTop (𝓝 0) := fun a b => by
    have hzero : minkowskiInner (0 : Fin 4 → ℝ) 0 = 0 := by simp [minkowskiInner_explicit]
    rw [← hzero]
    have ht : Tendsto (fun k => ((fun μ => (V_seq k a μ).im), (fun μ => (V_seq k b μ).im)))
        atTop (𝓝 ((0 : Fin 4 → ℝ), (0 : Fin 4 → ℝ))) := by
      rw [nhds_prod_eq]
      exact (tendsto_pi_nhds.mpr (hV_im a)).prodMk (tendsto_pi_nhds.mpr (hV_im b))
    have h_lim := (continuous_minkowskiInner.tendsto ((0 : Fin 4 → ℝ), (0 : Fin 4 → ℝ))).comp ht
    simpa only [Function.comp_def] using h_lim
  refine ⟨fun j => ?_, fun a b => ?_⟩
  · have heq : (fun k => (V_seq k j 1).re ^ 2 + (V_seq k j 2).re ^ 2 + (V_seq k j 3).re ^ 2) =
        fun k => (V_seq k j 0).re ^ 2 - (complexMinkowskiBilin (V_seq k j) (V_seq k j)).re -
          minkowskiInner (fun μ => (V_seq k j μ).im) (fun μ => (V_seq k j μ).im) := by
      ext k
      rw [(complexMinkowskiBilin_re_im (V_seq k j) (V_seq k j)).1]
      simp only [minkowskiInner_explicit]; ring
    have htarget : dCanon j 1 ^ 2 + dCanon j 2 ^ 2 + dCanon j 3 ^ 2 =
        dCanon j 0 ^ 2 - minkowskiInner (dCanon j) (dCanon j) - 0 := by
      simp only [minkowskiInner_explicit]; ring
    rw [heq, htarget]
    exact (((hV0 j).pow 2).sub (hbil_lim j j)).sub (him_bil j j)
  · have heq : (fun k =>
        minkowskiInner (fun μ => (V_seq k a μ).re) (fun μ => (V_seq k b μ).re)) = fun k =>
        (complexMinkowskiBilin (V_seq k a) (V_seq k b)).re +
          minkowskiInner (fun μ => (V_seq k a μ).im) (fun μ => (V_seq k b μ).im) := by
      ext k; rw [(complexMinkowskiBilin_re_im (V_seq k a) (V_seq k b)).1]; ring
    rw [heq]
    simpa using (hbil_lim a b).add (him_bil a b)

private lemma branch_conn_type1_V12_lim {m : ℕ}
    {Vre : ℕ → Fin m → Fin 4 → ℝ} {dCanon : Fin m → Fin 4 → ℝ}
    (j₀ j₁ : Fin m)
    (hdC_j₀ : dCanon j₀ 2 = 0 ∧ dCanon j₀ 3 = 0 ∧ 0 < dCanon j₀ 1)
    (hdC_j₁ : dCanon j₁ 3 = 0 ∧ 0 < dCanon j₁ 2)
    (hj₀_2 : ∀ k, Vre k j₀ 2 = 0) (hj₀_3 : ∀ k, Vre k j₀ 3 = 0)
    (hj₀_1_nn : ∀ k, 0 ≤ Vre k j₀ 1)
    (hj₁_3 : ∀ k, Vre k j₁ 3 = 0) (hj₁_2_nn : ∀ k, 0 ≤ Vre k j₁ 2)
    (hV0_lim : ∀ j, Tendsto (fun k => Vre k j 0) atTop (𝓝 (dCanon j 0)))
    (hsp_sq_lim : ∀ j,
      Tendsto (fun k => Vre k j 1 ^ 2 + Vre k j 2 ^ 2 + Vre k j 3 ^ 2) atTop
        (𝓝 (dCanon j 1 ^ 2 + dCanon j 2 ^ 2 + dCanon j 3 ^ 2)))
    (hmi_re_lim : ∀ a b,
      Tendsto (fun k => minkowskiInner (Vre k a) (Vre k b)) atTop
        (𝓝 (minkowskiInner (dCanon a) (dCanon b)))) :
    (∀ j, Tendsto (fun k => Vre k j 1) atTop (𝓝 (dCanon j 1))) ∧
    (∀ j, Tendsto (fun k => Vre k j 2) atTop (𝓝 (dCanon j 2))) := by
  have hj₀_1_lim : Tendsto (fun k => Vre k j₀ 1) atTop (𝓝 (dCanon j₀ 1)) := by
    have hsq := hsp_sq_lim j₀
    have heq : (fun k => Vre k j₀ 1 ^ 2 + Vre k j₀ 2 ^ 2 + Vre k j₀ 3 ^ 2) =
        fun k => Vre k j₀ 1 ^ 2 := by
      ext k; rw [hj₀_2 k, hj₀_3 k]; ring
    have htgt : dCanon j₀ 1 ^ 2 + dCanon j₀ 2 ^ 2 + dCanon j₀ 3 ^ 2 = dCanon j₀ 1 ^ 2 := by
      rw [hdC_j₀.1, hdC_j₀.2.1]; ring
    rw [heq, htgt] at hsq
    have hrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun k =>
      Real.sqrt_sq (hj₀_1_nn k)
    simpa [Real.sqrt_sq hdC_j₀.2.2.le] using hrt
  have hV1_lim : ∀ j, Tendsto (fun k => Vre k j 1) atTop (𝓝 (dCanon j 1)) := fun j => by
    have hprod_lim : Tendsto (fun k => Vre k j₀ 1 * Vre k j 1) atTop
        (𝓝 (dCanon j₀ 1 * dCanon j 1)) := by
      have heq : (fun k => Vre k j₀ 1 * Vre k j 1) = fun k =>
          Vre k j₀ 0 * Vre k j 0 - minkowskiInner (Vre k j₀) (Vre k j) := by
        ext k; simp only [minkowskiInner_explicit]; rw [hj₀_2 k, hj₀_3 k]; ring
      have htgt : dCanon j₀ 1 * dCanon j 1 =
          dCanon j₀ 0 * dCanon j 0 - minkowskiInner (dCanon j₀) (dCanon j) := by
        simp only [minkowskiInner_explicit]; rw [hdC_j₀.1, hdC_j₀.2.1]; ring
      rw [heq, htgt]
      exact ((hV0_lim j₀).mul (hV0_lim j)).sub (hmi_re_lim j₀ j)
    have hdiv := hprod_lim.div hj₀_1_lim hdC_j₀.2.2.ne'
    have hfin : (fun k => Vre k j₀ 1 * Vre k j 1 / Vre k j₀ 1) =ᶠ[atTop] fun k => Vre k j 1 := by
      filter_upwards [hj₀_1_lim.eventually_ne hdC_j₀.2.2.ne'] with k hk
      exact mul_div_cancel_left₀ _ hk
    have hdiv' := hdiv.congr' hfin
    rwa [mul_div_cancel_left₀ _ hdC_j₀.2.2.ne'] at hdiv'
  have hj₁_2_lim : Tendsto (fun k => Vre k j₁ 2) atTop (𝓝 (dCanon j₁ 2)) := by
    have hsq := (hsp_sq_lim j₁).sub ((hV1_lim j₁).pow 2)
    have heq : (fun k => Vre k j₁ 1 ^ 2 + Vre k j₁ 2 ^ 2 + Vre k j₁ 3 ^ 2 - Vre k j₁ 1 ^ 2) =
        fun k => Vre k j₁ 2 ^ 2 := by
      ext k; rw [hj₁_3 k]; ring
    have htgt : dCanon j₁ 1 ^ 2 + dCanon j₁ 2 ^ 2 + dCanon j₁ 3 ^ 2 - dCanon j₁ 1 ^ 2 =
        dCanon j₁ 2 ^ 2 := by
      rw [hdC_j₁.1]; ring
    rw [heq, htgt] at hsq
    have hrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun k =>
      Real.sqrt_sq (hj₁_2_nn k)
    simpa [Real.sqrt_sq hdC_j₁.2.le] using hrt
  have hV2_lim : ∀ j, Tendsto (fun k => Vre k j 2) atTop (𝓝 (dCanon j 2)) := fun j => by
    have hprod_lim : Tendsto (fun k => Vre k j₁ 2 * Vre k j 2) atTop
        (𝓝 (dCanon j₁ 2 * dCanon j 2)) := by
      have heq : (fun k => Vre k j₁ 2 * Vre k j 2) = fun k =>
          Vre k j₁ 0 * Vre k j 0 - Vre k j₁ 1 * Vre k j 1 -
            minkowskiInner (Vre k j₁) (Vre k j) := by
        ext k; simp only [minkowskiInner_explicit]; rw [hj₁_3 k]; ring
      have htgt : dCanon j₁ 2 * dCanon j 2 =
          dCanon j₁ 0 * dCanon j 0 - dCanon j₁ 1 * dCanon j 1 -
            minkowskiInner (dCanon j₁) (dCanon j) := by
        simp only [minkowskiInner_explicit]; rw [hdC_j₁.1]; ring
      rw [heq, htgt]
      exact (((hV0_lim j₁).mul (hV0_lim j)).sub ((hV1_lim j₁).mul (hV1_lim j))).sub
        (hmi_re_lim j₁ j)
    have hdiv := hprod_lim.div hj₁_2_lim hdC_j₁.2.ne'
    have hfin : (fun k => Vre k j₁ 2 * Vre k j 2 / Vre k j₁ 2) =ᶠ[atTop] fun k => Vre k j 2 := by
      filter_upwards [hj₁_2_lim.eventually_ne hdC_j₁.2.ne'] with k hk
      exact mul_div_cancel_left₀ _ hk
    have hdiv' := hdiv.congr' hfin
    rwa [mul_div_cancel_left₀ _ hdC_j₁.2.ne'] at hdiv'
  exact ⟨hV1_lim, hV2_lim⟩

private lemma branch_conn_type1_A_bound {m : ℕ}
    {V_seq : ℕ → Fin m → Fin 4 → ℂ} {Vsum : ℕ → Fin 4 → ℂ} {D_seq : ℕ → ℝ}
    {dCanon : Fin m → Fin 4 → ℝ} {m₀ : ℝ}
    (j₀ j₁ j₂ : Fin m)
    (hD_lim : Tendsto D_seq atTop (𝓝 m₀))
    (hVsum_re : ∀ k, (fun μ => (Vsum k μ).re) = ![D_seq k, 0, 0, 0])
    (hVsum_im : ∀ μ, Tendsto (fun k => (Vsum k μ).im) atTop (𝓝 0))
    (hV_im : ∀ j μ, Tendsto (fun k => (V_seq k j μ).im) atTop (𝓝 0))
    (hV0 : ∀ j, Tendsto (fun k => (V_seq k j 0).re) atTop (𝓝 (dCanon j 0)))
    (hsp_sq : ∀ j, Tendsto
      (fun k => (V_seq k j 1).re ^ 2 + (V_seq k j 2).re ^ 2 + (V_seq k j 3).re ^ 2)
      atTop (𝓝 (dCanon j 1 ^ 2 + dCanon j 2 ^ 2 + dCanon j 3 ^ 2))) :
    ∃ B : ℝ, 0 < B ∧ ∀ k (μ ν : Fin 4),
      ‖colMat4 (Vsum k) (V_seq k j₀) (V_seq k j₁) (V_seq k j₂) μ ν‖ ≤ B := by
  have hsp_bdd : ∀ j, ∃ C > (0 : ℝ), ∀ k (μ : Fin 4), |(V_seq k j μ).re| ≤ C := fun j => by
    obtain ⟨C0, hC0, hle0⟩ := bdd_of_tendsto (hV0 j)
    obtain ⟨C1, hC1, hle1⟩ := bdd_of_tendsto (hsp_sq j)
    have hC1_nn : 0 ≤ C1 := le_trans (abs_nonneg _) (hle1 0)
    refine ⟨max C0 (Real.sqrt C1), lt_max_of_lt_left hC0, fun k μ => ?_⟩
    have hsq_le : (V_seq k j 1).re ^ 2 + (V_seq k j 2).re ^ 2 + (V_seq k j 3).re ^ 2 ≤ C1 :=
      (le_abs_self _).trans (hle1 k)
    fin_cases μ
    · exact (hle0 k).trans (le_max_left _ _)
    · have h1 : (V_seq k j 1).re ^ 2 ≤ (Real.sqrt C1) ^ 2 := by
        rw [Real.sq_sqrt hC1_nn]
        nlinarith only [hsq_le, sq_nonneg (V_seq k j 2).re, sq_nonneg (V_seq k j 3).re]
      exact (abs_le.mpr (abs_le_of_sq_le_sq' h1 (Real.sqrt_nonneg C1))).trans (le_max_right _ _)
    · have h2 : (V_seq k j 2).re ^ 2 ≤ (Real.sqrt C1) ^ 2 := by
        rw [Real.sq_sqrt hC1_nn]
        nlinarith only [hsq_le, sq_nonneg (V_seq k j 1).re, sq_nonneg (V_seq k j 3).re]
      exact (abs_le.mpr (abs_le_of_sq_le_sq' h2 (Real.sqrt_nonneg C1))).trans (le_max_right _ _)
    · have h3 : (V_seq k j 3).re ^ 2 ≤ (Real.sqrt C1) ^ 2 := by
        rw [Real.sq_sqrt hC1_nn]
        nlinarith only [hsq_le, sq_nonneg (V_seq k j 1).re, sq_nonneg (V_seq k j 2).re]
      exact (abs_le.mpr (abs_le_of_sq_le_sq' h3 (Real.sqrt_nonneg C1))).trans (le_max_right _ _)
  obtain ⟨CD, hCD, hleD⟩ := bdd_of_tendsto hD_lim
  obtain ⟨C0, hC0, hle0⟩ := hsp_bdd j₀
  obtain ⟨C1, hC1, hle1⟩ := hsp_bdd j₁
  obtain ⟨C2, hC2, hle2⟩ := hsp_bdd j₂
  choose CUim hCUim hleUim using fun μ => bdd_of_tendsto (hVsum_im μ)
  choose Cim0 hCim0 hleim0 using fun μ => bdd_of_tendsto (hV_im j₀ μ)
  choose Cim1 hCim1 hleim1 using fun μ => bdd_of_tendsto (hV_im j₁ μ)
  choose Cim2 hCim2 hleim2 using fun μ => bdd_of_tendsto (hV_im j₂ μ)
  let B0 := max CD (Finset.univ.sup' Finset.univ_nonempty CUim)
  let B1 := max C0 (Finset.univ.sup' Finset.univ_nonempty Cim0)
  let B2 := max C1 (Finset.univ.sup' Finset.univ_nonempty Cim1)
  let B3 := max C2 (Finset.univ.sup' Finset.univ_nonempty Cim2)
  let M := max (max B0 B1) (max B2 B3)
  have hM_pos : 0 < M := lt_of_lt_of_le hCD
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨2 * M, by positivity, fun k μ ν => ?_⟩
  have hnorm : ∀ z : ℂ, |z.re| ≤ M → |z.im| ≤ M → ‖z‖ ≤ 2 * M := fun z hzr hzi => by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ M + M := add_le_add hzr hzi
      _ = 2 * M := by ring
  fin_cases ν
  · refine hnorm _ ?_ ?_
    · have hre := congr_fun (hVsum_re k) μ
      dsimp only [colMat4, Matrix.of_apply]
      change |(Vsum k μ).re| ≤ M
      rw [hre]
      fin_cases μ
      · exact (hleD k).trans
          (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
      · simp [hM_pos.le]
      · simp [hM_pos.le]
      · simp [hM_pos.le]
    · exact (hleUim μ k).trans (le_trans (Finset.le_sup' CUim (Finset.mem_univ μ))
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
  · refine hnorm _ ?_ ?_
    · exact (hle0 k μ).trans
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    · exact (hleim0 μ k).trans (le_trans (Finset.le_sup' Cim0 (Finset.mem_univ μ))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
  · refine hnorm _ ?_ ?_
    · exact (hle1 k μ).trans
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    · exact (hleim1 μ k).trans (le_trans (Finset.le_sup' Cim1 (Finset.mem_univ μ))
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))
  · refine hnorm _ ?_ ?_
    · exact (hle2 k μ).trans
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact (hleim2 μ k).trans (le_trans (Finset.le_sup' Cim2 (Finset.mem_univ μ))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

private lemma branch_conn_type1_V3_nonzero {n : ℕ} {y₀ : Fin n → Fin 4 → ℝ}
    {G_ref : Matrix (Fin 4) (Fin 4) ℝ} {sgn_ref : ℝ}
    {w : Fin (n - 1) → ℝ} {m₀ : ℝ} (hm₀_pos : 0 < m₀) (j₀ j₁ j₂ : Fin (n - 1))
    (hdC_U : ∑ j, w j • (sgn_ref • (G_ref *ᵥ dVec y₀ j)) = ![m₀, 0, 0, 0])
    (hdC_j₀ : (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 2 = 0 ∧
      (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 3 = 0 ∧ 0 < (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 1)
    (hdC_j₁ : (sgn_ref • (G_ref *ᵥ dVec y₀ j₁)) 3 = 0 ∧ 0 < (sgn_ref • (G_ref *ᵥ dVec y₀ j₁)) 2)
    (hj₂_ne : (sgn_ref • (G_ref *ᵥ dVec y₀ j₂)) 3 ≠ 0)
    {z_seq : ℕ → Fin n → Fin 4 → ℂ}
    (hz_lim : ∀ i μ, Tendsto (fun k => z_seq k i μ) atTop (𝓝 (coeReal n y₀ i μ)))
    {sgn_seq D_seq : ℕ → ℝ} {u4_seq : ℕ → Fin n → Fin 4 → ℂ}
    {M4_seq L_seq : ℕ → SpecialSpecialComplexLorentzGroup}
    (hsgn_seq : ∀ k, sgn_seq k = 1 ∨ sgn_seq k = -1)
    (hM4z : ∀ k, M4_seq k • u4_seq k = z_seq k)
    (hL_eq : ∀ k, ∃ hlor hdet, L_seq k =
      realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hlor hdet * M4_seq k)
    (halign : ∀ k, (dVecC (u4_seq k) j₀ 2).re = 0 ∧ (dVecC (u4_seq k) j₀ 3).re = 0 ∧
      0 ≤ sgn_seq k * (dVecC (u4_seq k) j₀ 1).re ∧
      (dVecC (u4_seq k) j₁ 3).re = 0 ∧ 0 ≤ sgn_seq k * (dVecC (u4_seq k) j₁ 2).re)
    (hD_lim : Tendsto D_seq atTop (𝓝 m₀))
    (hV_im : ∀ j μ, Tendsto (fun k => ((sgn_seq k • dVecC (u4_seq k) j) μ).im) atTop (𝓝 0))
    (hVsum_im : ∀ μ, Tendsto (fun k => ((sgn_seq k • ∑ j, w j • dVecC (u4_seq k) j) μ).im)
      atTop (𝓝 0))
    (hVsum_re : ∀ k, (fun μ => ((sgn_seq k • ∑ j, w j • dVecC (u4_seq k) j) μ).re) =
      ![D_seq k, 0, 0, 0])
    (hV0_lim : ∀ j, Tendsto (fun k => ((sgn_seq k • dVecC (u4_seq k) j) 0).re) atTop
      (𝓝 ((sgn_ref • (G_ref *ᵥ dVec y₀ j)) 0)))
    (hV1_lim : ∀ j, Tendsto (fun k => ((sgn_seq k • dVecC (u4_seq k) j) 1).re) atTop
      (𝓝 ((sgn_ref • (G_ref *ᵥ dVec y₀ j)) 1)))
    (hV2_lim : ∀ j, Tendsto (fun k => ((sgn_seq k • dVecC (u4_seq k) j) 2).re) atTop
      (𝓝 ((sgn_ref • (G_ref *ᵥ dVec y₀ j)) 2)))
    (hsp_sq : ∀ j, Tendsto
      (fun k => ((sgn_seq k • dVecC (u4_seq k) j) 1).re ^ 2 +
        ((sgn_seq k • dVecC (u4_seq k) j) 2).re ^ 2 +
        ((sgn_seq k • dVecC (u4_seq k) j) 3).re ^ 2)
      atTop (𝓝 ((sgn_ref • (G_ref *ᵥ dVec y₀ j)) 1 ^ 2 +
        (sgn_ref • (G_ref *ᵥ dVec y₀ j)) 2 ^ 2 +
        (sgn_ref • (G_ref *ᵥ dVec y₀ j)) 3 ^ 2)))
    (hmi_re : ∀ a b, Tendsto
      (fun k => minkowskiInner (fun μ => ((sgn_seq k • dVecC (u4_seq k) a) μ).re)
        (fun μ => ((sgn_seq k • dVecC (u4_seq k) b) μ).re))
      atTop (𝓝 (minkowskiInner (sgn_ref • (G_ref *ᵥ dVec y₀ a))
        (sgn_ref • (G_ref *ᵥ dVec y₀ b))))) :
    ∀ j, Tendsto (fun k => ((sgn_seq k • dVecC (u4_seq k) j) 3).re) atTop
      (𝓝 ((sgn_ref • (G_ref *ᵥ dVec y₀ j)) 3)) := by
  let dCanon : Fin (n - 1) → Fin 4 → ℝ := fun j => sgn_ref • (G_ref *ᵥ dVec y₀ j)
  let V_seq : ℕ → Fin (n - 1) → Fin 4 → ℂ := fun k j => sgn_seq k • dVecC (u4_seq k) j
  let Vre : ℕ → Fin (n - 1) → Fin 4 → ℝ := fun k j μ => (V_seq k j μ).re
  let Vsum : ℕ → Fin 4 → ℂ := fun k => sgn_seq k • (∑ j, w j • dVecC (u4_seq k) j)
  let A_seq : ℕ → Matrix (Fin 4) (Fin 4) ℂ :=
    fun k => colMat4 (Vsum k) (V_seq k j₀) (V_seq k j₁) (V_seq k j₂)
  have hsgn2 : ∀ k, sgn_seq k * sgn_seq k = 1 := fun k => by
    rcases hsgn_seq k with h | h <;> simp [h]
  obtain ⟨B, hB_pos, hB_le⟩ := branch_conn_type1_A_bound j₀ j₁ j₂
    hD_lim hVsum_re hVsum_im hV_im hV0_lim hsp_sq
  have him_A : ∀ μ ν : Fin 4, Tendsto (fun k => (A_seq k μ ν).im) atTop (𝓝 0) := fun μ ν => by
    fin_cases ν
    · exact hVsum_im μ
    · exact hV_im j₀ μ
    · exact hV_im j₁ μ
    · exact hV_im j₂ μ
  have hdet_sub := colMat4_det_sub_re_tendsto A_seq B hB_pos hB_le him_A
  have hdZ_lim : ∀ j μ, Tendsto (fun k => dVecC (z_seq k) j μ) atTop (𝓝 (dVec y₀ j μ : ℂ)) :=
    fun j μ => by
      have hj := j.isLt
      have heq : (dVec y₀ j μ : ℂ) =
          coeReal n y₀ ⟨j.val, by omega⟩ μ - coeReal n y₀ ⟨j.val + 1, by omega⟩ μ := by
        simp [dVec, coeReal]
      rw [heq]
      exact (hz_lim ⟨j.val, by omega⟩ μ).sub (hz_lim ⟨j.val + 1, by omega⟩ μ)
  have hdet_lim : Tendsto (fun k => (A_seq k).det) atTop
      (𝓝 ((m₀ * dCanon j₀ 1 * dCanon j₁ 2 * dCanon j₂ 3 : ℝ) : ℂ)) := by
    let R_refC : Matrix (Fin 4) (Fin 4) ℂ := (sgn_ref • G_ref).map Complex.ofReal
    have hL_mul : ∀ k, (L_seq k).val.val * A_seq k =
        colMat4 (R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j)
          (R_refC *ᵥ dVecC (z_seq k) j₀) (R_refC *ᵥ dVecC (z_seq k) j₁)
          (R_refC *ᵥ dVecC (z_seq k) j₂) := fun k => by
      obtain ⟨hlor, hdet, hLk⟩ := hL_eq k
      have hL_mul_V : ∀ v : Fin 4 → ℂ, ∀ u : Fin 4 → ℂ,
          (M4_seq k).val.val *ᵥ u = v →
          (L_seq k).val.val *ᵥ (sgn_seq k • u) = R_refC *ᵥ v := fun v u huv => by
        rw [hLk]
        change ((realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hlor hdet).val.val *
          (M4_seq k).val.val) *ᵥ (sgn_seq k • u) = R_refC *ᵥ v
        rw [← Matrix.mulVec_mulVec, mulVec_real_smul, huv,
          show (realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hlor hdet).val.val =
            ((sgn_seq k : ℂ) • R_refC) from by
              ext a b
              simp only [realLorentzC, R_refC, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
                Complex.ofReal_mul]
              ring]
        rw [Matrix.smul_mulVec, mulVec_real_smul]
        ext μ
        simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        rw [← mul_assoc]
        norm_cast
        rw [hsgn2 k, Complex.ofReal_one, one_mul]
      have hL_U : (L_seq k).val.val *ᵥ Vsum k = R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j := by
        refine hL_mul_V _ (∑ j, w j • dVecC (u4_seq k) j) ?_
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [mulVec_real_smul, ← dVecC_smul, hM4z k]
      have hL_j : ∀ j, (L_seq k).val.val *ᵥ V_seq k j = R_refC *ᵥ dVecC (z_seq k) j :=
        fun j => hL_mul_V _ _ (by rw [← dVecC_smul, hM4z k])
      dsimp [A_seq]
      rw [colMat4_mul, hL_U, hL_j j₀, hL_j j₁, hL_j j₂]
    have hdet_eq : ∀ k, (A_seq k).det =
        (colMat4 (R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j)
          (R_refC *ᵥ dVecC (z_seq k) j₀) (R_refC *ᵥ dVecC (z_seq k) j₁)
          (R_refC *ᵥ dVecC (z_seq k) j₂)).det := fun k => by
      have h1 := congrArg Matrix.det (hL_mul k)
      rw [Matrix.det_mul, (L_seq k).property.2, one_mul] at h1
      exact h1
    simp_rw [hdet_eq]
    let A_canon : Matrix (Fin 4) (Fin 4) ℂ :=
      colMat4 (fun μ => (![m₀, 0, 0, 0] μ : ℂ)) (fun μ => (dCanon j₀ μ : ℂ))
        (fun μ => (dCanon j₁ μ : ℂ)) (fun μ => (dCanon j₂ μ : ℂ))
    have hA_canon_det :
        A_canon.det = ((m₀ * dCanon j₀ 1 * dCanon j₁ 2 * dCanon j₂ 3 : ℝ) : ℂ) := by
      have htri : A_canon = colMat4 ![((m₀ : ℝ) : ℂ), 0, 0, 0]
          ![((dCanon j₀ 0 : ℝ) : ℂ), ((dCanon j₀ 1 : ℝ) : ℂ), 0, 0]
          ![((dCanon j₁ 0 : ℝ) : ℂ), ((dCanon j₁ 1 : ℝ) : ℂ),
            ((dCanon j₁ 2 : ℝ) : ℂ), 0]
          ![((dCanon j₂ 0 : ℝ) : ℂ), ((dCanon j₂ 1 : ℝ) : ℂ),
            ((dCanon j₂ 2 : ℝ) : ℂ), ((dCanon j₂ 3 : ℝ) : ℂ)] := by
        ext μ ν
        fin_cases ν
        · fin_cases μ <;> simp [A_canon, colMat4]
        · fin_cases μ
          · simp [A_canon, colMat4]
          · simp [A_canon, colMat4]
          · exact Complex.ofReal_eq_zero.mpr hdC_j₀.1
          · exact Complex.ofReal_eq_zero.mpr hdC_j₀.2.1
        · fin_cases μ
          · simp [A_canon, colMat4]
          · simp [A_canon, colMat4]
          · simp [A_canon, colMat4]
          · exact Complex.ofReal_eq_zero.mpr hdC_j₁.1
        · fin_cases μ <;> simp [A_canon, colMat4]
      rw [htri, colMat4_det_lower]
      push_cast; ring
    rw [← hA_canon_det]
    have hid : Continuous (fun X : Matrix (Fin 4) (Fin 4) ℂ => X) := continuous_id
    refine (Continuous.matrix_det hid).continuousAt.tendsto.comp ?_
    refine tendsto_pi_nhds.mpr fun μ => tendsto_pi_nhds.mpr fun ν => ?_
    have hRz : ∀ j, Tendsto (fun k => (R_refC *ᵥ dVecC (z_seq k) j) μ) atTop
        (𝓝 (dCanon j μ : ℂ)) := fun j => by
      have heq_lim : (dCanon j μ : ℂ) = (R_refC *ᵥ fun ν => (dVec y₀ j ν : ℂ)) μ := by
        dsimp [dCanon, R_refC]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply,
          smul_eq_mul, Fin.sum_univ_four]
        push_cast; ring
      rw [heq_lim]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      exact (((tendsto_const_nhds.mul (hdZ_lim j 0)).add
        (tendsto_const_nhds.mul (hdZ_lim j 1))).add
        (tendsto_const_nhds.mul (hdZ_lim j 2))).add
        (tendsto_const_nhds.mul (hdZ_lim j 3))
    have hRU : Tendsto (fun k => (R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j) μ) atTop
        (𝓝 (![m₀, 0, 0, 0] μ : ℂ)) := by
      have heq_s : (fun k => (R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j) μ) =
          fun k => ∑ j, (w j : ℂ) * (R_refC *ᵥ dVecC (z_seq k) j) μ := by
        ext k; rw [Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mulVec_real_smul]; simp
      have hlim_s : (![m₀, 0, 0, 0] μ : ℂ) = ∑ j, (w j : ℂ) * (dCanon j μ : ℂ) := by
        have h1 := congr_fun hdC_U μ
        change (∑ j, w j • dCanon j) μ = ![m₀, 0, 0, 0] μ at h1
        rw [← h1, Finset.sum_apply]
        push_cast
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [heq_s, hlim_s]
      exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hRz j)
    fin_cases ν
    · exact hRU
    · exact hRz j₀
    · exact hRz j₁
    · exact hRz j₂
  have hj₀_2 : ∀ k, Vre k j₀ 2 = 0 := fun k => by
    have h2 : Vre k j₀ 2 = sgn_seq k * (dVecC (u4_seq k) j₀ 2).re := by
      simp [Vre, V_seq, Pi.smul_apply, Complex.real_smul]
    rw [h2, (halign k).1, mul_zero]
  have hj₀_3 : ∀ k, Vre k j₀ 3 = 0 := fun k => by
    have h3 : Vre k j₀ 3 = sgn_seq k * (dVecC (u4_seq k) j₀ 3).re := by
      simp [Vre, V_seq, Pi.smul_apply, Complex.real_smul]
    rw [h3, (halign k).2.1, mul_zero]
  have hj₁_3 : ∀ k, Vre k j₁ 3 = 0 := fun k => by
    have h3 : Vre k j₁ 3 = sgn_seq k * (dVecC (u4_seq k) j₁ 3).re := by
      simp [Vre, V_seq, Pi.smul_apply, Complex.real_smul]
    rw [h3, (halign k).2.2.2.1, mul_zero]
  have hj₂_3_lim : Tendsto (fun k => Vre k j₂ 3) atTop (𝓝 (dCanon j₂ 3)) := by
    have hre_det_lim : Tendsto
        (fun k => D_seq k * Vre k j₀ 1 * Vre k j₁ 2 * Vre k j₂ 3) atTop
        (𝓝 (m₀ * dCanon j₀ 1 * dCanon j₁ 2 * dCanon j₂ 3)) := by
      have hC_lim : Tendsto
          (fun k => (Matrix.of fun μ ν => ((A_seq k μ ν).re : ℂ)).det) atTop
          (𝓝 ((m₀ * dCanon j₀ 1 * dCanon j₁ 2 * dCanon j₂ 3 : ℝ) : ℂ)) := by
        have heq : (fun k => (Matrix.of fun μ ν => ((A_seq k μ ν).re : ℂ)).det) =
            fun k => (A_seq k).det -
              ((A_seq k).det - (Matrix.of fun μ ν => ((A_seq k μ ν).re : ℂ)).det) := by
          ext k; ring
        rw [heq]
        simpa using hdet_lim.sub hdet_sub
      have hR_lim := Complex.continuous_re.continuousAt.tendsto.comp hC_lim
      have heq_det : ∀ k, ((Matrix.of fun μ ν => ((A_seq k μ ν).re : ℂ)).det).re =
          D_seq k * Vre k j₀ 1 * Vre k j₁ 2 * Vre k j₂ 3 := fun k => by
        have hmat : (Matrix.of fun μ ν => ((A_seq k μ ν).re : ℂ)) =
            colMat4 ![((D_seq k : ℝ) : ℂ), 0, 0, 0]
              ![((Vre k j₀ 0 : ℝ) : ℂ), ((Vre k j₀ 1 : ℝ) : ℂ), 0, 0]
              ![((Vre k j₁ 0 : ℝ) : ℂ), ((Vre k j₁ 1 : ℝ) : ℂ),
                ((Vre k j₁ 2 : ℝ) : ℂ), 0]
              ![((Vre k j₂ 0 : ℝ) : ℂ), ((Vre k j₂ 1 : ℝ) : ℂ),
                ((Vre k j₂ 2 : ℝ) : ℂ), ((Vre k j₂ 3 : ℝ) : ℂ)] := by
          ext μ ν
          fin_cases ν
          · have h0 := congr_fun (hVsum_re k) μ
            dsimp only [colMat4, Matrix.of_apply]
            change ((Vsum k μ).re : ℂ) = (![((D_seq k : ℝ) : ℂ), 0, 0, 0] μ)
            rw [h0]
            fin_cases μ <;> simp
          · fin_cases μ <;> simp [A_seq, colMat4, Vre, hj₀_2 k, hj₀_3 k]
          · fin_cases μ <;> simp [A_seq, colMat4, Vre, hj₁_3 k]
          · fin_cases μ <;> simp [A_seq, colMat4, Vre]
        rw [hmat, colMat4_det_lower]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact hR_lim.congr fun k => heq_det k
    have hcoef_lim : Tendsto (fun k => D_seq k * Vre k j₀ 1 * Vre k j₁ 2) atTop
        (𝓝 (m₀ * dCanon j₀ 1 * dCanon j₁ 2)) :=
      (hD_lim.mul (hV1_lim j₀)).mul (hV2_lim j₁)
    have hcoef_ne : m₀ * dCanon j₀ 1 * dCanon j₁ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hm₀_pos.ne' hdC_j₀.2.2.ne') hdC_j₁.2.ne'
    have hdiv := hre_det_lim.div hcoef_lim hcoef_ne
    have hfin : (fun k => D_seq k * Vre k j₀ 1 * Vre k j₁ 2 * Vre k j₂ 3 /
        (D_seq k * Vre k j₀ 1 * Vre k j₁ 2)) =ᶠ[atTop] fun k => Vre k j₂ 3 := by
      filter_upwards [hcoef_lim.eventually_ne hcoef_ne] with k hk
      exact mul_div_cancel_left₀ _ hk
    have hdiv' := hdiv.congr' hfin
    rwa [mul_div_cancel_left₀ _ hcoef_ne] at hdiv'
  intro j
  have hprod_lim : Tendsto (fun k => Vre k j₂ 3 * Vre k j 3) atTop
      (𝓝 (dCanon j₂ 3 * dCanon j 3)) := by
    have heq : (fun k => Vre k j₂ 3 * Vre k j 3) = fun k =>
        Vre k j₂ 0 * Vre k j 0 - Vre k j₂ 1 * Vre k j 1 - Vre k j₂ 2 * Vre k j 2 -
          minkowskiInner (Vre k j₂) (Vre k j) := by
      ext k; simp only [minkowskiInner_explicit]; ring
    have htgt : dCanon j₂ 3 * dCanon j 3 =
        dCanon j₂ 0 * dCanon j 0 - dCanon j₂ 1 * dCanon j 1 - dCanon j₂ 2 * dCanon j 2 -
          minkowskiInner (dCanon j₂) (dCanon j) := by
      simp only [minkowskiInner_explicit]; ring
    rw [heq, htgt]
    exact ((((hV0_lim j₂).mul (hV0_lim j)).sub ((hV1_lim j₂).mul (hV1_lim j))).sub
      ((hV2_lim j₂).mul (hV2_lim j))).sub (hmi_re j₂ j)
  have hdiv := hprod_lim.div hj₂_3_lim hj₂_ne
  have hfin : (fun k => Vre k j₂ 3 * Vre k j 3 / Vre k j₂ 3) =ᶠ[atTop] fun k => Vre k j 3 := by
    filter_upwards [hj₂_3_lim.eventually_ne hj₂_ne] with k hk
    exact mul_div_cancel_left₀ _ hk
  have hdiv' := hdiv.congr' hfin
  rwa [mul_div_cancel_left₀ _ hj₂_ne] at hdiv'

private lemma branch_conn_type1_step_rn {n : ℕ} {y₀ : Fin n → Fin 4 → ℝ}
    {G_ref : Matrix (Fin 4) (Fin 4) ℝ}
    (hG_ref_lor : G_refᵀ * minkowskiMetricReal * G_ref = minkowskiMetricReal)
    {sgn_ref : ℝ} (hsgn_ref : sgn_ref = 1 ∨ sgn_ref = -1)
    {w : Fin (n - 1) → ℝ}
    {m₀ : ℝ} (hm₀_pos : 0 < m₀) (j₀ j₁ : Fin (n - 1))
    (hdC_U : ∑ j, w j • (sgn_ref • (G_ref *ᵥ dVec y₀ j)) = ![m₀, 0, 0, 0])
    (hdC_j₀ : (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 2 = 0 ∧
      (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 3 = 0 ∧ 0 < (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 1)
    (hdC_j₁ : (sgn_ref • (G_ref *ᵥ dVec y₀ j₁)) 3 = 0 ∧ 0 < (sgn_ref • (G_ref *ᵥ dVec y₀ j₁)) 2)
    (hdC_frame : (∀ j, (sgn_ref • (G_ref *ᵥ dVec y₀ j)) 3 = 0) ∨
      (∃ j₂ : Fin (n - 1), (sgn_ref • (G_ref *ᵥ dVec y₀ j₂)) 3 ≠ 0))
    {z_seq : ℕ → Fin n → Fin 4 → ℂ}
    (hz_lim : ∀ i μ, Tendsto (fun k => z_seq k i μ) atTop (𝓝 (coeReal n y₀ i μ)))
    {sgn_seq D_seq : ℕ → ℝ} {u4_seq : ℕ → Fin n → Fin 4 → ℂ}
    {M4_seq L_seq : ℕ → SpecialSpecialComplexLorentzGroup}
    (hsgn_seq : ∀ k, sgn_seq k = 1 ∨ sgn_seq k = -1)
    (hD_pos : ∀ k, 0 < D_seq k)
    (hM4z : ∀ k, M4_seq k • u4_seq k = z_seq k)
    (hL_eq : ∀ k, ∃ hlor hdet, L_seq k =
      realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hlor hdet * M4_seq k)
    (hU4_re : ∀ k, (fun μ => ((∑ j, w j • dVecC (u4_seq k) j) μ).re) =
      ![sgn_seq k * D_seq k, 0, 0, 0])
    (halign : ∀ k, (dVecC (u4_seq k) j₀ 2).re = 0 ∧ (dVecC (u4_seq k) j₀ 3).re = 0 ∧
      0 ≤ sgn_seq k * (dVecC (u4_seq k) j₀ 1).re ∧
      (dVecC (u4_seq k) j₁ 3).re = 0 ∧ 0 ≤ sgn_seq k * (dVecC (u4_seq k) j₁ 2).re)
    (hD_lim : Tendsto D_seq atTop (𝓝 m₀))
    (hU4_im_lim : ∀ μ : Fin 4,
      Tendsto (fun k => ((∑ j, w j • dVecC (u4_seq k) j) μ).im) atTop (𝓝 0))
    (him_dVec_lim : ∀ j μ, Tendsto (fun k => (dVecC (u4_seq k) j μ).im) atTop (𝓝 0)) :
    ∀ j μ, Tendsto (fun k => ((sgn_seq k • dVecC (u4_seq k) j) μ)) atTop
      (𝓝 ((sgn_ref • (G_ref *ᵥ dVec y₀ j)) μ : ℂ)) := by
  let V_seq : ℕ → Fin (n - 1) → Fin 4 → ℂ := fun k j => sgn_seq k • dVecC (u4_seq k) j
  let Vre : ℕ → Fin (n - 1) → Fin 4 → ℝ := fun k j μ => (V_seq k j μ).re
  let dCanon : Fin (n - 1) → Fin 4 → ℝ := fun j => sgn_ref • (G_ref *ᵥ dVec y₀ j)
  obtain ⟨hV_im, hVsum_im, hVsum_re⟩ :=
    branch_conn_type1_V_im hsgn_seq hU4_re hU4_im_lim him_dVec_lim
  have hbil_lim := branch_conn_type1_bil_lim hG_ref_lor hsgn_ref hz_lim hsgn_seq hM4z
  have hVsum_eq : ∀ k, sgn_seq k • (∑ j, w j • dVecC (u4_seq k) j) =
      ∑ l, w l • V_seq k l := fun k => by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => by dsimp [V_seq]; rw [smul_comm]
  have hV0 := branch_conn_type1_V0_only (V_seq := V_seq)
    (Vsum := fun k => sgn_seq k • ∑ j, w j • dVecC (u4_seq k) j) (dCanon := dCanon)
    hm₀_pos hD_pos hD_lim hdC_U hVsum_eq hVsum_re hVsum_im hV_im hbil_lim
  obtain ⟨hsp_sq, hmi_re⟩ := branch_conn_type1_sp_mi (V_seq := V_seq) (dCanon := dCanon)
    hV_im hbil_lim hV0
  have hj₀_2 : ∀ k, Vre k j₀ 2 = 0 := fun k => by
    simp only [Vre, V_seq, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [(halign k).1, mul_zero]
  have hj₀_3 : ∀ k, Vre k j₀ 3 = 0 := fun k => by
    simp only [Vre, V_seq, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [(halign k).2.1, mul_zero]
  have hj₀_1_nn : ∀ k, 0 ≤ Vre k j₀ 1 := fun k => by
    simp only [Vre, V_seq, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact (halign k).2.2.1
  have hj₁_3 : ∀ k, Vre k j₁ 3 = 0 := fun k => by
    simp only [Vre, V_seq, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [(halign k).2.2.2.1, mul_zero]
  have hj₁_2_nn : ∀ k, 0 ≤ Vre k j₁ 2 := fun k => by
    simp only [Vre, V_seq, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact (halign k).2.2.2.2
  obtain ⟨hV1, hV2⟩ := branch_conn_type1_V12_lim (Vre := Vre) (dCanon := dCanon) j₀ j₁
    hdC_j₀ hdC_j₁ hj₀_2 hj₀_3 hj₀_1_nn hj₁_3 hj₁_2_nn hV0 hsp_sq hmi_re
  have hV3 : ∀ j, Tendsto (fun k => ((sgn_seq k • dVecC (u4_seq k) j) 3).re) atTop
      (𝓝 ((sgn_ref • (G_ref *ᵥ dVec y₀ j)) 3)) := by
    rcases hdC_frame with hzero | ⟨j₂, hj₂_ne⟩
    · intro j
      have hsq := ((hsp_sq j).sub ((hV1 j).pow 2)).sub ((hV2 j).pow 2)
      have heq : (fun k => ((sgn_seq k • dVecC (u4_seq k) j) 1).re ^ 2 +
          ((sgn_seq k • dVecC (u4_seq k) j) 2).re ^ 2 +
          ((sgn_seq k • dVecC (u4_seq k) j) 3).re ^ 2 -
          ((sgn_seq k • dVecC (u4_seq k) j) 1).re ^ 2 -
          ((sgn_seq k • dVecC (u4_seq k) j) 2).re ^ 2) =
          fun k => ((sgn_seq k • dVecC (u4_seq k) j) 3).re ^ 2 := by
        ext k; ring
      have htgt : (sgn_ref • (G_ref *ᵥ dVec y₀ j)) 1 ^ 2 +
          (sgn_ref • (G_ref *ᵥ dVec y₀ j)) 2 ^ 2 +
          (sgn_ref • (G_ref *ᵥ dVec y₀ j)) 3 ^ 2 -
          (sgn_ref • (G_ref *ᵥ dVec y₀ j)) 1 ^ 2 -
          (sgn_ref • (G_ref *ᵥ dVec y₀ j)) 2 ^ 2 = 0 := by
        rw [hzero j]; ring
      rw [heq, htgt] at hsq
      have hnorm : Tendsto (fun k => |((sgn_seq k • dVecC (u4_seq k) j) 3).re|) atTop (𝓝 0) := by
        have hrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun k =>
          Real.sqrt_sq_eq_abs _
        simpa using hrt
      rw [hzero j]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hnorm)
    · exact branch_conn_type1_V3_nonzero hm₀_pos j₀ j₁ j₂ hdC_U hdC_j₀ hdC_j₁ hj₂_ne
        hz_lim hsgn_seq hM4z hL_eq halign hD_lim hV_im hVsum_im hVsum_re
        hV0 hV1 hV2 hsp_sq hmi_re
  intro j μ
  have hre_lim : Tendsto (fun k => ((sgn_seq k • dVecC (u4_seq k) j) μ).re) atTop
      (𝓝 ((sgn_ref • (G_ref *ᵥ dVec y₀ j)) μ)) := by
    fin_cases μ
    · exact hV0 j
    · exact hV1 j
    · exact hV2 j
    · exact hV3 j
  have heq : (fun k => ((sgn_seq k • dVecC (u4_seq k) j) μ)) =
      fun k => (((sgn_seq k • dVecC (u4_seq k) j) μ).re : ℂ) +
        Complex.I * (((sgn_seq k • dVecC (u4_seq k) j) μ).im : ℂ) := by
    ext k; apply Complex.ext <;> simp
  rw [heq]
  have h1 := (Complex.continuous_ofReal.tendsto ((sgn_ref • (G_ref *ᵥ dVec y₀ j)) μ)).comp hre_lim
  have h2 := (Complex.continuous_ofReal.tendsto 0).comp (hV_im j μ)
  simpa using h1.add (tendsto_const_nhds.mul h2)

private lemma branch_conn_type1_L_lim {n : ℕ} {y₀ : Fin n → Fin 4 → ℝ}
    {G_ref : Matrix (Fin 4) (Fin 4) ℝ} {sgn_ref : ℝ}
    {w : Fin (n - 1) → ℝ} {m₀ : ℝ} (hm₀_pos : 0 < m₀) (j₀ j₁ : Fin (n - 1))
    (hdC_U : ∑ j, w j • (sgn_ref • (G_ref *ᵥ dVec y₀ j)) = ![m₀, 0, 0, 0])
    (hdC_j₀ : (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 2 = 0 ∧
      (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 3 = 0 ∧ 0 < (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 1)
    (hdC_j₁ : (sgn_ref • (G_ref *ᵥ dVec y₀ j₁)) 3 = 0 ∧ 0 < (sgn_ref • (G_ref *ᵥ dVec y₀ j₁)) 2)
    (hdC_frame : (∀ j, (sgn_ref • (G_ref *ᵥ dVec y₀ j)) 3 = 0) ∨
      (∃ j₂ : Fin (n - 1), (sgn_ref • (G_ref *ᵥ dVec y₀ j₂)) 3 ≠ 0))
    {z_seq : ℕ → Fin n → Fin 4 → ℂ}
    (hz_lim : ∀ i μ, Tendsto (fun k => z_seq k i μ) atTop (𝓝 (coeReal n y₀ i μ)))
    {sgn_seq D_seq : ℕ → ℝ} {u4_seq : ℕ → Fin n → Fin 4 → ℂ}
    {M4_seq L_seq : ℕ → SpecialSpecialComplexLorentzGroup}
    (hsgn_seq : ∀ k, sgn_seq k = 1 ∨ sgn_seq k = -1)
    (hM4z : ∀ k, M4_seq k • u4_seq k = z_seq k)
    (hL_eq : ∀ k, ∃ hlor hdet, L_seq k =
      realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hlor hdet * M4_seq k)
    (hU4_re : ∀ k, (fun μ => ((∑ j, w j • dVecC (u4_seq k) j) μ).re) =
      ![sgn_seq k * D_seq k, 0, 0, 0])
    (hD_lim : Tendsto D_seq atTop (𝓝 m₀))
    (hU4_im_lim : ∀ μ : Fin 4,
      Tendsto (fun k => ((∑ j, w j • dVecC (u4_seq k) j) μ).im) atTop (𝓝 0))
    (hV_lim : ∀ j μ, Tendsto (fun k => ((sgn_seq k • dVecC (u4_seq k) j) μ)) atTop
      (𝓝 ((sgn_ref • (G_ref *ᵥ dVec y₀ j)) μ : ℂ))) :
    ∀ μ ν : Fin 4,
      Tendsto (fun k => (L_seq k).val.val μ ν) atTop
        (𝓝 ((1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν)) := by
  let dCanon : Fin (n - 1) → Fin 4 → ℝ := fun j => sgn_ref • (G_ref *ᵥ dVec y₀ j)
  let V_seq : ℕ → Fin (n - 1) → Fin 4 → ℂ := fun k j => sgn_seq k • dVecC (u4_seq k) j
  let Vsum : ℕ → Fin 4 → ℂ := fun k => sgn_seq k • (∑ j, w j • dVecC (u4_seq k) j)
  let R_refC : Matrix (Fin 4) (Fin 4) ℂ := (sgn_ref • G_ref).map Complex.ofReal
  have hsgn2 : ∀ k, sgn_seq k * sgn_seq k = 1 := fun k => by
    rcases hsgn_seq k with h | h <;> simp [h]
  have hdZ_lim : ∀ j μ, Tendsto (fun k => dVecC (z_seq k) j μ) atTop (𝓝 (dVec y₀ j μ : ℂ)) :=
    fun j μ => by
      have hj := j.isLt
      have heq : (dVec y₀ j μ : ℂ) =
          coeReal n y₀ ⟨j.val, by omega⟩ μ - coeReal n y₀ ⟨j.val + 1, by omega⟩ μ := by
        simp [dVec, coeReal]
      rw [heq]
      exact (hz_lim ⟨j.val, by omega⟩ μ).sub (hz_lim ⟨j.val + 1, by omega⟩ μ)
  have hRz : ∀ j μ, Tendsto (fun k => (R_refC *ᵥ dVecC (z_seq k) j) μ) atTop
      (𝓝 (dCanon j μ : ℂ)) := fun j μ => by
    have heq_lim : (dCanon j μ : ℂ) = (R_refC *ᵥ fun ν => (dVec y₀ j ν : ℂ)) μ := by
      dsimp [dCanon, R_refC]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, Fin.sum_univ_four]
      push_cast; ring
    rw [heq_lim]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    exact (((tendsto_const_nhds.mul (hdZ_lim j 0)).add
      (tendsto_const_nhds.mul (hdZ_lim j 1))).add
      (tendsto_const_nhds.mul (hdZ_lim j 2))).add
      (tendsto_const_nhds.mul (hdZ_lim j 3))
  have hRU : ∀ μ, Tendsto (fun k => (R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j) μ) atTop
      (𝓝 (![m₀, 0, 0, 0] μ : ℂ)) := fun μ => by
    have heq_s : (fun k => (R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j) μ) =
        fun k => ∑ j, (w j : ℂ) * (R_refC *ᵥ dVecC (z_seq k) j) μ := by
      ext k; rw [Matrix.mulVec_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mulVec_real_smul]; simp
    have hlim_s : (![m₀, 0, 0, 0] μ : ℂ) = ∑ j, (w j : ℂ) * (dCanon j μ : ℂ) := by
      have h1 := congr_fun hdC_U μ
      change (∑ j, w j • dCanon j) μ = ![m₀, 0, 0, 0] μ at h1
      rw [← h1, Finset.sum_apply]
      push_cast
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [heq_s, hlim_s]
    exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hRz j μ)
  have hVsum_lim : ∀ μ, Tendsto (fun k => Vsum k μ) atTop (𝓝 (![m₀, 0, 0, 0] μ : ℂ)) :=
    fun μ => by
      have heq : (fun k => Vsum k μ) = fun k =>
          ((Vsum k μ).re : ℂ) + Complex.I * ((Vsum k μ).im : ℂ) := by
        ext k; apply Complex.ext <;> simp
      have hre_lim : Tendsto (fun k => (Vsum k μ).re) atTop (𝓝 (![m₀, 0, 0, 0] μ)) := by
        have heq_r : (fun k => (Vsum k μ).re) = fun k =>
            sgn_seq k * ((∑ j, w j • dVecC (u4_seq k) j) μ).re := by
          ext k; simp [Vsum, Pi.smul_apply, Complex.real_smul]
        rw [heq_r]
        have hU : ∀ k, ((∑ j, w j • dVecC (u4_seq k) j) μ).re =
            ![sgn_seq k * D_seq k, 0, 0, 0] μ := fun k => congr_fun (hU4_re k) μ
        simp_rw [hU]
        fin_cases μ
        · have heq0 : (fun k => sgn_seq k * (sgn_seq k * D_seq k)) = D_seq := by
            ext k; rw [← mul_assoc, hsgn2 k, one_mul]
          simpa [heq0] using hD_lim
        · simp
        · simp
        · simp
      have him_lim : Tendsto (fun k => (Vsum k μ).im) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
          (g := fun k => |((∑ j, w j • dVecC (u4_seq k) j) μ).im|) (fun k => ?_) ?_)
        · rw [Real.norm_eq_abs]
          have him : (Vsum k μ).im = sgn_seq k * ((∑ j, w j • dVecC (u4_seq k) j) μ).im := by
            simp [Vsum, Pi.smul_apply, Complex.real_smul]
          have hsgn_abs : |sgn_seq k| = 1 := by rcases hsgn_seq k with h | h <;> simp [h]
          rw [him, abs_mul, hsgn_abs, one_mul]
        · simpa using (hU4_im_lim μ).abs
      rw [heq]
      have h1 := (Complex.continuous_ofReal.tendsto (![m₀, 0, 0, 0] μ)).comp hre_lim
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp him_lim
      simpa using h1.add (tendsto_const_nhds.mul h2)
  have hL_mul_V : ∀ k (v u : Fin 4 → ℂ), (M4_seq k).val.val *ᵥ u = v →
      (L_seq k).val.val *ᵥ (sgn_seq k • u) = R_refC *ᵥ v := fun k v u huv => by
    obtain ⟨hlor, hdet, hLk⟩ := hL_eq k
    rw [hLk]
    change ((realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hlor hdet).val.val *
      (M4_seq k).val.val) *ᵥ (sgn_seq k • u) = R_refC *ᵥ v
    rw [← Matrix.mulVec_mulVec, mulVec_real_smul, huv,
      show (realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hlor hdet).val.val =
        ((sgn_seq k : ℂ) • R_refC) from by
          ext a b
          simp only [realLorentzC, R_refC, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_mul]
          ring]
    rw [Matrix.smul_mulVec, mulVec_real_smul]
    ext a
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc]
    norm_cast
    rw [hsgn2 k, Complex.ofReal_one, one_mul]
  have hL_U : ∀ k, (L_seq k).val.val *ᵥ Vsum k = R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j :=
    fun k => by
      refine hL_mul_V k _ (∑ j, w j • dVecC (u4_seq k) j) ?_
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mulVec_real_smul, ← dVecC_smul, hM4z k]
  have hL_j : ∀ k j, (L_seq k).val.val *ᵥ V_seq k j = R_refC *ᵥ dVecC (z_seq k) j :=
    fun k j => hL_mul_V k _ _ (by rw [← dVecC_smul, hM4z k])
  rcases hdC_frame with _ | ⟨j₂, hj₂_ne⟩
  · let A_seq : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun k =>
      colMat4 (Vsum k) (V_seq k j₀) (V_seq k j₁) (hodge3 (Vsum k) (V_seq k j₀) (V_seq k j₁))
    let W_seq : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun k => (L_seq k).val.val * A_seq k
    let e₃ : Fin 4 → ℂ := hodge3 (fun μ => (![m₀, 0, 0, 0] μ : ℂ))
      (fun μ => (dCanon j₀ μ : ℂ)) (fun μ => (dCanon j₁ μ : ℂ))
    let A_canon : Matrix (Fin 4) (Fin 4) ℂ := colMat4 (fun μ => (![m₀, 0, 0, 0] μ : ℂ))
      (fun μ => (dCanon j₀ μ : ℂ)) (fun μ => (dCanon j₁ μ : ℂ)) e₃
    have he₃_eq : e₃ = ![0, 0, 0, -(((m₀ * dCanon j₀ 1 * dCanon j₁ 2 : ℝ) : ℂ))] := by
      have hc1 : (fun μ => (![m₀, 0, 0, 0] μ : ℂ)) = ![(m₀ : ℂ), 0, 0, 0] := by
        ext μ; fin_cases μ <;> simp
      have hc2 : (fun μ => (dCanon j₀ μ : ℂ)) =
          ![(dCanon j₀ 0 : ℂ), (dCanon j₀ 1 : ℂ), 0, 0] := by
        ext μ; fin_cases μ <;> simp [dCanon, hdC_j₀.1, hdC_j₀.2.1]
      have hc3 : (fun μ => (dCanon j₁ μ : ℂ)) =
          ![(dCanon j₁ 0 : ℂ), (dCanon j₁ 1 : ℂ), (dCanon j₁ 2 : ℂ), 0] := by
        ext μ; fin_cases μ <;> simp [dCanon, hdC_j₁.1]
      dsimp [e₃]
      rw [hc1, hc2, hc3, hodge3_canon]
      push_cast; rfl
    have hdet_canon : A_canon.det ≠ 0 := by
      have htri : A_canon = colMat4 ![((m₀ : ℝ) : ℂ), 0, 0, 0]
          ![(dCanon j₀ 0 : ℂ), (dCanon j₀ 1 : ℂ), 0, 0]
          ![(dCanon j₁ 0 : ℂ), (dCanon j₁ 1 : ℂ), (dCanon j₁ 2 : ℂ), 0]
          ![0, 0, 0, -(((m₀ * dCanon j₀ 1 * dCanon j₁ 2 : ℝ) : ℂ))] := by
        ext μ ν
        fin_cases ν
        · fin_cases μ <;> simp [A_canon, colMat4]
        · fin_cases μ
          · simp [A_canon, colMat4]
          · simp [A_canon, colMat4]
          · exact Complex.ofReal_eq_zero.mpr hdC_j₀.1
          · exact Complex.ofReal_eq_zero.mpr hdC_j₀.2.1
        · fin_cases μ
          · simp [A_canon, colMat4]
          · simp [A_canon, colMat4]
          · simp [A_canon, colMat4]
          · exact Complex.ofReal_eq_zero.mpr hdC_j₁.1
        · rw [← he₃_eq]; simp [A_canon, colMat4]
      rw [htri, colMat4_det_lower]
      have hne : m₀ * dCanon j₀ 1 * dCanon j₁ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hm₀_pos.ne' hdC_j₀.2.2.ne') hdC_j₁.2.ne'
      intro h0
      have h1 : -(((m₀ * dCanon j₀ 1 * dCanon j₁ 2 : ℝ) : ℂ) ^ 2) = 0 := by
        calc -(((m₀ * dCanon j₀ 1 * dCanon j₁ 2 : ℝ) : ℂ) ^ 2) =
            (m₀ : ℂ) * (dCanon j₀ 1 : ℂ) * (dCanon j₁ 2 : ℂ) *
              -(((m₀ * dCanon j₀ 1 * dCanon j₁ 2 : ℝ) : ℂ)) := by push_cast; ring
          _ = 0 := h0
      rw [neg_eq_zero, sq_eq_zero_iff, Complex.ofReal_eq_zero] at h1
      exact hne h1
    have hmul : ∀ k, (L_seq k).val.val * A_seq k = W_seq k := fun _ => rfl
    have hA_lim : ∀ μ ν : Fin 4, Tendsto (fun k => A_seq k μ ν) atTop (𝓝 (A_canon μ ν)) := by
      intro μ ν
      fin_cases ν
      · exact hVsum_lim μ
      · exact hV_lim j₀ μ
      · exact hV_lim j₁ μ
      · have ht : Tendsto (fun k => (Vsum k, V_seq k j₀, V_seq k j₁)) atTop
            (𝓝 ((fun μ => (![m₀, 0, 0, 0] μ : ℂ)),
              (fun μ => (dCanon j₀ μ : ℂ)), (fun μ => (dCanon j₁ μ : ℂ)))) := by
          rw [nhds_prod_eq, nhds_prod_eq]
          exact (tendsto_pi_nhds.mpr hVsum_lim).prodMk
            ((tendsto_pi_nhds.mpr (hV_lim j₀)).prodMk (tendsto_pi_nhds.mpr (hV_lim j₁)))
        have hcomp := (continuous_hodge3.tendsto _).comp ht
        exact (tendsto_pi_nhds.mp hcomp μ)
    have hW_lim : ∀ μ ν : Fin 4, Tendsto (fun k => W_seq k μ ν) atTop (𝓝 (A_canon μ ν)) := by
      intro μ ν
      have hWeq : ∀ k, W_seq k = colMat4 (R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j)
          (R_refC *ᵥ dVecC (z_seq k) j₀) (R_refC *ᵥ dVecC (z_seq k) j₁)
          (hodge3 (R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j)
            (R_refC *ᵥ dVecC (z_seq k) j₀) (R_refC *ᵥ dVecC (z_seq k) j₁)) := fun k => by
        dsimp [W_seq, A_seq]
        rw [colMat4_mul, hL_U k, hL_j k j₀, hL_j k j₁,
          hodge3_lorentz (L_seq k).property.1 (L_seq k).property.2,
          hL_U k, hL_j k j₀, hL_j k j₁]
      simp_rw [hWeq]
      fin_cases ν
      · exact hRU μ
      · exact hRz j₀ μ
      · exact hRz j₁ μ
      · have ht : Tendsto (fun k => (R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j,
            R_refC *ᵥ dVecC (z_seq k) j₀, R_refC *ᵥ dVecC (z_seq k) j₁)) atTop
            (𝓝 ((fun μ => (![m₀, 0, 0, 0] μ : ℂ)),
              (fun μ => (dCanon j₀ μ : ℂ)), (fun μ => (dCanon j₁ μ : ℂ)))) := by
          rw [nhds_prod_eq, nhds_prod_eq]
          exact (tendsto_pi_nhds.mpr hRU).prodMk
            ((tendsto_pi_nhds.mpr (hRz j₀)).prodMk (tendsto_pi_nhds.mpr (hRz j₁)))
        have hcomp := (continuous_hodge3.tendsto _).comp ht
        exact (tendsto_pi_nhds.mp hcomp μ)
    exact lorentz_limit_one_of_col_tendsto L_seq A_seq W_seq A_canon hdet_canon hmul hA_lim hW_lim
  · let A_seq : ℕ → Matrix (Fin 4) (Fin 4) ℂ :=
      fun k => colMat4 (Vsum k) (V_seq k j₀) (V_seq k j₁) (V_seq k j₂)
    let W_seq : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun k => (L_seq k).val.val * A_seq k
    let A_canon : Matrix (Fin 4) (Fin 4) ℂ := colMat4 (fun μ => (![m₀, 0, 0, 0] μ : ℂ))
      (fun μ => (dCanon j₀ μ : ℂ)) (fun μ => (dCanon j₁ μ : ℂ)) (fun μ => (dCanon j₂ μ : ℂ))
    have hdet_canon : A_canon.det ≠ 0 := by
      have htri : A_canon = colMat4 ![((m₀ : ℝ) : ℂ), 0, 0, 0]
          ![(dCanon j₀ 0 : ℂ), (dCanon j₀ 1 : ℂ), 0, 0]
          ![(dCanon j₁ 0 : ℂ), (dCanon j₁ 1 : ℂ), (dCanon j₁ 2 : ℂ), 0]
          ![(dCanon j₂ 0 : ℂ), (dCanon j₂ 1 : ℂ), (dCanon j₂ 2 : ℂ), (dCanon j₂ 3 : ℂ)] := by
        ext μ ν
        fin_cases ν
        · fin_cases μ <;> simp [A_canon, colMat4]
        · fin_cases μ
          · simp [A_canon, colMat4]
          · simp [A_canon, colMat4]
          · exact Complex.ofReal_eq_zero.mpr hdC_j₀.1
          · exact Complex.ofReal_eq_zero.mpr hdC_j₀.2.1
        · fin_cases μ
          · simp [A_canon, colMat4]
          · simp [A_canon, colMat4]
          · simp [A_canon, colMat4]
          · exact Complex.ofReal_eq_zero.mpr hdC_j₁.1
        · fin_cases μ <;> simp [A_canon, colMat4]
      rw [htri, colMat4_det_lower]
      have hne : m₀ * dCanon j₀ 1 * dCanon j₁ 2 * dCanon j₂ 3 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hm₀_pos.ne' hdC_j₀.2.2.ne') hdC_j₁.2.ne') hj₂_ne
      exact_mod_cast hne
    have hmul : ∀ k, (L_seq k).val.val * A_seq k = W_seq k := fun _ => rfl
    have hA_lim : ∀ μ ν : Fin 4, Tendsto (fun k => A_seq k μ ν) atTop (𝓝 (A_canon μ ν)) := by
      intro μ ν
      fin_cases ν
      · exact hVsum_lim μ
      · exact hV_lim j₀ μ
      · exact hV_lim j₁ μ
      · exact hV_lim j₂ μ
    have hW_lim : ∀ μ ν : Fin 4, Tendsto (fun k => W_seq k μ ν) atTop (𝓝 (A_canon μ ν)) := by
      intro μ ν
      have hWeq : ∀ k, W_seq k = colMat4 (R_refC *ᵥ ∑ j, w j • dVecC (z_seq k) j)
          (R_refC *ᵥ dVecC (z_seq k) j₀) (R_refC *ᵥ dVecC (z_seq k) j₁)
          (R_refC *ᵥ dVecC (z_seq k) j₂) := fun k => by
        dsimp [W_seq, A_seq]
        rw [colMat4_mul, hL_U k, hL_j k j₀, hL_j k j₁, hL_j k j₂]
      simp_rw [hWeq]
      fin_cases ν
      · exact hRU μ
      · exact hRz j₀ μ
      · exact hRz j₁ μ
      · exact hRz j₂ μ
    exact lorentz_limit_one_of_col_tendsto L_seq A_seq W_seq A_canon hdet_canon hmul hA_lim hW_lim

private lemma branch_conn_type1_limit {n : ℕ} (hn : 1 < n) {y₀ : Fin n → Fin 4 → ℝ}
    {G_ref : Matrix (Fin 4) (Fin 4) ℝ} (hG_ref : RealGivens.IsRealGivens G_ref)
    {sgn_ref : ℝ} (hsgn_ref : sgn_ref = 1 ∨ sgn_ref = -1)
    {w : Fin (n - 1) → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    {m₀ : ℝ} (hm₀_pos : 0 < m₀) (j₀ j₁ : Fin (n - 1))
    (hdC_U : ∑ j, w j • (sgn_ref • (G_ref *ᵥ dVec y₀ j)) = ![m₀, 0, 0, 0])
    (hdC_j₀ : (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 2 = 0 ∧
      (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 3 = 0 ∧ 0 < (sgn_ref • (G_ref *ᵥ dVec y₀ j₀)) 1)
    (hdC_j₁ : (sgn_ref • (G_ref *ᵥ dVec y₀ j₁)) 3 = 0 ∧ 0 < (sgn_ref • (G_ref *ᵥ dVec y₀ j₁)) 2)
    (hdC_frame : (∀ j, (sgn_ref • (G_ref *ᵥ dVec y₀ j)) 3 = 0) ∨
      (∃ j₂ : Fin (n - 1), (sgn_ref • (G_ref *ᵥ dVec y₀ j₂)) 3 ≠ 0))
    {z_seq : ℕ → Fin n → Fin 4 → ℂ}
    (hz_lim : ∀ i μ, Tendsto (fun k => z_seq k i μ) atTop (𝓝 (coeReal n y₀ i μ)))
    {M_seq : ℕ → SpecialSpecialComplexLorentzGroup}
    {u_seq : ℕ → Fin n → Fin 4 → ℂ}
    (hu_ft : ∀ k, u_seq k ∈ forward_tube_n n)
    (hMz : ∀ k, M_seq k • u_seq k = z_seq k)
    (hW_re : ∀ k, m₀ ^ 2 / 2 < (complexMinkowskiSq (∑ j, w j • dVecC (z_seq k) j)).re)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (sgn : ℝ)
      (hlor : ((sgn * sgn_ref) • G_ref)ᵀ * minkowskiMetricReal * ((sgn * sgn_ref) • G_ref) =
        minkowskiMetricReal)
      (hdet : ((sgn * sgn_ref) • G_ref).det = 1)
      (u4 : Fin n → Fin 4 → ℂ) (M4 L : SpecialSpecialComplexLorentzGroup),
      (sgn = 1 ∨ sgn = -1) ∧ u4 ∈ forward_tube_n n ∧ M4 • u4 = z_seq k ∧
      L = realLorentzC ((sgn * sgn_ref) • G_ref) hlor hdet * M4 ∧
      (∀ μ ν : Fin 4, ‖L.val.val μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε) ∧
      (∀ i μ, ‖u4 i μ - coeReal n (fun l => ((sgn * sgn_ref) • G_ref) *ᵥ y₀ l) i μ‖ < ε) ∧
      (∀ i μ, ‖z_seq k i μ - coeReal n y₀ i μ‖ < ε) := by
  have hG_ref_lor := (Geometry.PolarDecomposition.is_real_givens_proper G_ref hG_ref).1
  obtain ⟨sgn_seq, D_seq, u4_seq, M4_seq, L_seq, hsgn_seq, hD_pos, hu4_ft, hM4z, hL_eq,
    hU4_re, halign, hD_lim, hU4_im_lim, him_dVec_lim⟩ :=
    branch_conn_type1_step_U4 hn hG_ref hsgn_ref hw_pos hw_sum hm₀_pos j₀ j₁ hdC_U hz_lim
      hu_ft hMz hW_re
  have hV_lim := branch_conn_type1_step_rn hG_ref_lor hsgn_ref hm₀_pos j₀ j₁
    hdC_U hdC_j₀ hdC_j₁ hdC_frame hz_lim hsgn_seq hD_pos hM4z hL_eq hU4_re halign hD_lim
    hU4_im_lim him_dVec_lim
  have hL_lim := branch_conn_type1_L_lim hm₀_pos j₀ j₁ hdC_U hdC_j₀ hdC_j₁ hdC_frame hz_lim
    hsgn_seq hM4z hL_eq hU4_re hD_lim hU4_im_lim hV_lim
  have hL_inv_lim : ∀ μ ν : Fin 4,
      Tendsto (fun k => (L_seq k)⁻¹.val.val μ ν) atTop
        (𝓝 ((1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν)) := fun μ ν => by
    have heq : (fun k => (L_seq k)⁻¹.val.val μ ν) =
        fun k => (minkowskiMetric * (L_seq k).val.valᵀ * minkowskiMetric) μ ν := by
      ext k
      have hinv := complex_lorentz_inv (L_seq k).val.val (L_seq k).property.1
      have heqM : (L_seq k)⁻¹.val.val =
          minkowskiMetric * (L_seq k).val.valᵀ * minkowskiMetric := by
        have h1 : (L_seq k)⁻¹.val.val * (L_seq k).val.val = 1 := by
          exact_mod_cast Units.inv_mul (L_seq k).val
        calc (L_seq k)⁻¹.val.val =
            (L_seq k)⁻¹.val.val * ((L_seq k).val.val *
              (minkowskiMetric * (L_seq k).val.valᵀ * minkowskiMetric)) := by
              rw [hinv.1, Matrix.mul_one]
          _ = ((L_seq k)⁻¹.val.val * (L_seq k).val.val) *
              (minkowskiMetric * (L_seq k).val.valᵀ * minkowskiMetric) := by
              rw [← Matrix.mul_assoc]
          _ = minkowskiMetric * (L_seq k).val.valᵀ * minkowskiMetric := by
              rw [h1, Matrix.one_mul]
      rw [heqM]
    have hcont : Continuous (fun X : Matrix (Fin 4) (Fin 4) ℂ =>
        (minkowskiMetric * Xᵀ * minkowskiMetric) μ ν) :=
      ((continuous_apply ν).comp ((continuous_apply μ).comp
        (((continuous_const.matrix_mul continuous_id.matrix_transpose).matrix_mul
          continuous_const))))
    have ht : Tendsto (fun k => (L_seq k).val.val) atTop
        (𝓝 (1 : Matrix (Fin 4) (Fin 4) ℂ)) :=
      tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => hL_lim a b
    have hlim_val : (minkowskiMetric * (1 : Matrix (Fin 4) (Fin 4) ℂ)ᵀ * minkowskiMetric) μ ν =
        (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν := by
      rw [Matrix.transpose_one, Matrix.mul_one, minkowskiMetric_sq]
    rw [heq, ← hlim_val]
    exact (hcont.tendsto (1 : Matrix (Fin 4) (Fin 4) ℂ)).comp ht
  let R_refC : Matrix (Fin 4) (Fin 4) ℂ := (sgn_ref • G_ref).map Complex.ofReal
  have hB_R : ∃ B_R > (0 : ℝ), ∀ μ ν : Fin 4, ‖R_refC μ ν‖ ≤ B_R :=
    ⟨1 + Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 4 × Fin 4 => ‖R_refC p.1 p.2‖),
      by nlinarith only [norm_nonneg (R_refC 0 0),
        Finset.le_sup' (fun p : Fin 4 × Fin 4 => ‖R_refC p.1 p.2‖)
          (Finset.mem_univ ((0 : Fin 4), (0 : Fin 4)))],
      fun μ ν => le_trans (Finset.le_sup'
        (fun p : Fin 4 × Fin 4 => ‖R_refC p.1 p.2‖) (Finset.mem_univ (μ, ν)))
        (by linarith only)⟩
  have : Nonempty (Fin n × Fin 4) := ⟨(⟨0, by omega⟩, 0)⟩
  have hB_y : ∃ B_y > (0 : ℝ), ∀ i (μ : Fin 4), ‖coeReal n y₀ i μ‖ ≤ B_y :=
    ⟨1 + Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin 4 => ‖coeReal n y₀ p.1 p.2‖),
      by nlinarith only [norm_nonneg (coeReal n y₀ ⟨0, by omega⟩ 0),
        Finset.le_sup' (fun p : Fin n × Fin 4 => ‖coeReal n y₀ p.1 p.2‖)
          (Finset.mem_univ (⟨0, by omega⟩, (0 : Fin 4)))],
      fun i μ => le_trans (Finset.le_sup'
        (fun p : Fin n × Fin 4 => ‖coeReal n y₀ p.1 p.2‖) (Finset.mem_univ (i, μ)))
        (by linarith only)⟩
  obtain ⟨B_R, hB_R_pos, hB_R_le⟩ := hB_R
  obtain ⟨B_y, hB_y_pos, hB_y_le⟩ := hB_y
  let δL : ℝ := min (ε / (64 * (B_R + 1) * (B_y + 1))) (min ε 1)
  have hδL_pos : 0 < δL := by positivity
  let δz : ℝ := min (ε / (16 * (B_R + 1))) (min ε 1)
  have hδz_pos : 0 < δz := by positivity
  have hev_L : ∀ᶠ k in atTop, ∀ μ ν : Fin 4,
      ‖(L_seq k).val.val μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε := by
    rw [Filter.eventually_all]
    intro μ
    rw [Filter.eventually_all]
    intro ν
    exact ((hL_lim μ ν).eventually (Metric.ball_mem_nhds _ hε)).mono fun k hk => by
      simpa [Complex.dist_eq] using hk
  have hev_Linv : ∀ᶠ k in atTop, ∀ μ ν : Fin 4,
      ‖(L_seq k)⁻¹.val.val μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < δL := by
    rw [Filter.eventually_all]
    intro μ
    rw [Filter.eventually_all]
    intro ν
    exact ((hL_inv_lim μ ν).eventually (Metric.ball_mem_nhds _ hδL_pos)).mono fun k hk => by
      simpa [Complex.dist_eq] using hk
  have hev_z : ∀ᶠ k in atTop, ∀ i μ, ‖z_seq k i μ - coeReal n y₀ i μ‖ < δz := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro μ
    exact ((hz_lim i μ).eventually (Metric.ball_mem_nhds _ hδz_pos)).mono fun k hk => by
      simpa [Complex.dist_eq] using hk
  obtain ⟨k, hkL, hkLinv, hkz⟩ := (hev_L.and (hev_Linv.and hev_z)).exists
  obtain ⟨hlor, hdet, hk_eq⟩ := hL_eq k
  refine ⟨k, sgn_seq k, hlor, hdet, u4_seq k, M4_seq k, L_seq k,
    hsgn_seq k, hu4_ft k, hM4z k, hk_eq, hkL, fun i μ => ?_, fun i μ =>
      (hkz i μ).trans_le (min_le_of_right_le (min_le_left _ _))⟩
  let R_mat : Matrix (Fin 4) (Fin 4) ℂ :=
    (realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hlor hdet).val.val
  have hR_eq : R_mat = (sgn_seq k : ℂ) • R_refC := by
    ext a b
    simp only [R_mat, realLorentzC, R_refC, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
    ring
  have hR_bd : ∀ a b : Fin 4, ‖R_mat a b‖ ≤ B_R := fun a b => by
    rw [hR_eq]
    have hsgn_n : ‖(sgn_seq k : ℂ)‖ = 1 := by
      rcases hsgn_seq k with h | h <;> simp [h]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, hsgn_n, one_mul]
    exact hB_R_le a b
  have hu4_eq : u4_seq k i = (L_seq k)⁻¹.val.val *ᵥ (R_mat *ᵥ z_seq k i) := by
    have h1 : (L_seq k).val.val *ᵥ u4_seq k i = R_mat *ᵥ z_seq k i := by
      have hLm : (L_seq k) • u4_seq k =
          realLorentzC ((sgn_seq k * sgn_ref) • G_ref) hlor hdet • z_seq k := by
        rw [hk_eq]
        have hM4i : (M4_seq k • u4_seq k) = z_seq k := hM4z k
        funext l
        change ((realLorentzC _ _ _).val.val * (M4_seq k).val.val) *ᵥ u4_seq k l =
          (realLorentzC _ _ _).val.val *ᵥ z_seq k l
        rw [← Matrix.mulVec_mulVec, ← congr_fun hM4i l]
        rfl
      exact congr_fun hLm i
    calc u4_seq k i = ((L_seq k)⁻¹.val.val * (L_seq k).val.val) *ᵥ u4_seq k i := by
          have hinv : (L_seq k)⁻¹.val.val * (L_seq k).val.val = 1 := by
            exact_mod_cast Units.inv_mul (L_seq k).val
          rw [hinv, Matrix.one_mulVec]
      _ = (L_seq k)⁻¹.val.val *ᵥ ((L_seq k).val.val *ᵥ u4_seq k i) := by
          rw [← Matrix.mulVec_mulVec]
      _ = (L_seq k)⁻¹.val.val *ᵥ (R_mat *ᵥ z_seq k i) := by rw [h1]
  have hy_eq : coeReal n (fun l => ((sgn_seq k * sgn_ref) • G_ref) *ᵥ y₀ l) i =
      R_mat *ᵥ coeReal n y₀ i := by
    ext ν
    simp only [coeReal, R_mat, realLorentzC, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Fin.sum_univ_four]
    push_cast; rfl
  rw [hu4_eq, hy_eq]
  let diff_vec : Fin 4 → ℂ := R_mat *ᵥ z_seq k i - R_mat *ᵥ coeReal n y₀ i
  have hdiff_eq : ((L_seq k)⁻¹.val.val *ᵥ (R_mat *ᵥ z_seq k i)) μ - (R_mat *ᵥ coeReal n y₀ i) μ =
      (((L_seq k)⁻¹.val.val - 1) *ᵥ (R_mat *ᵥ z_seq k i)) μ + diff_vec μ := by
    dsimp [diff_vec]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    ring
  rw [hdiff_eq]
  have hz_bd : ∀ ν : Fin 4, ‖z_seq k i ν‖ ≤ B_y + 1 := fun ν => by
    calc ‖z_seq k i ν‖ = ‖(z_seq k i ν - coeReal n y₀ i ν) + coeReal n y₀ i ν‖ := by ring_nf
      _ ≤ ‖z_seq k i ν - coeReal n y₀ i ν‖ + ‖coeReal n y₀ i ν‖ := norm_add_le _ _
      _ ≤ δz + B_y := add_le_add (hkz i ν).le (hB_y_le i ν)
      _ ≤ 1 + B_y := add_le_add (min_le_of_right_le (min_le_right _ _)) le_rfl
      _ = B_y + 1 := add_comm _ _
  have hRz_bd : ∀ ν : Fin 4, ‖(R_mat *ᵥ z_seq k i) ν‖ ≤ 4 * B_R * (B_y + 1) := fun ν => by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ b : Fin 4, ‖R_mat ν b * z_seq k i b‖ ≤ B_R * (B_y + 1) := fun b => by
      rw [norm_mul]
      exact mul_le_mul (hR_bd ν b) (hz_bd b) (norm_nonneg _) hB_R_pos.le
    calc ∑ b : Fin 4, ‖R_mat ν b * z_seq k i b‖
        ≤ ∑ _ : Fin 4, B_R * (B_y + 1) := Finset.sum_le_sum fun b _ => hterm b
      _ = 4 * B_R * (B_y + 1) := by simp; ring
  have ht1 : ‖(((L_seq k)⁻¹.val.val - 1) *ᵥ (R_mat *ᵥ z_seq k i)) μ‖ ≤
      4 * δL * (4 * B_R * (B_y + 1)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ν : Fin 4,
        ‖((L_seq k)⁻¹.val.val μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν) *
          (R_mat *ᵥ z_seq k i) ν‖ ≤ δL * (4 * B_R * (B_y + 1)) := fun ν => by
      rw [norm_mul]
      exact mul_le_mul (hkLinv μ ν).le (hRz_bd ν) (norm_nonneg _) hδL_pos.le
    calc ∑ ν : Fin 4, _ ≤ ∑ _ : Fin 4, δL * (4 * B_R * (B_y + 1)) :=
          Finset.sum_le_sum fun ν _ => hterm ν
      _ = 4 * δL * (4 * B_R * (B_y + 1)) := by simp; ring
  have ht2 : ‖diff_vec μ‖ ≤ 4 * B_R * δz := by
    have heq : diff_vec = R_mat *ᵥ (z_seq k i - coeReal n y₀ i) := by
      dsimp [diff_vec]; rw [Matrix.mulVec_sub]
    rw [heq]
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ν : Fin 4, ‖R_mat μ ν * (z_seq k i ν - coeReal n y₀ i ν)‖ ≤ B_R * δz :=
      fun ν => by
        rw [norm_mul]
        exact mul_le_mul (hR_bd μ ν) (hkz i ν).le (norm_nonneg _) hB_R_pos.le
    calc ∑ ν : Fin 4, _ ≤ ∑ _ : Fin 4, B_R * δz := Finset.sum_le_sum fun ν _ => hterm ν
      _ = 4 * B_R * δz := by simp; ring
  have ht1_lt : 4 * δL * (4 * B_R * (B_y + 1)) ≤ ε / 4 := by
    have h1 : δL ≤ ε / (64 * (B_R + 1) * (B_y + 1)) := min_le_left _ _
    have hden : 0 < 64 * (B_R + 1) * (B_y + 1) := by positivity
    calc 4 * δL * (4 * B_R * (B_y + 1))
        ≤ 4 * (ε / (64 * (B_R + 1) * (B_y + 1))) * (4 * (B_R + 1) * (B_y + 1)) := by
          gcongr; linarith only
      _ = ε / 4 := by field_simp; ring
  have ht2_lt : 4 * B_R * δz ≤ ε / 4 := by
    have h1 : δz ≤ ε / (16 * (B_R + 1)) := min_le_left _ _
    calc 4 * B_R * δz ≤ 4 * (B_R + 1) * (ε / (16 * (B_R + 1))) := by
          gcongr; linarith only
      _ = ε / 4 := by field_simp; ring
  calc ‖(((L_seq k)⁻¹.val.val - 1) *ᵥ (R_mat *ᵥ z_seq k i)) μ + diff_vec μ‖
      ≤ ‖(((L_seq k)⁻¹.val.val - 1) *ᵥ (R_mat *ᵥ z_seq k i)) μ‖ + ‖diff_vec μ‖ := norm_add_le _ _
    _ ≤ 4 * δL * (4 * B_R * (B_y + 1)) + 4 * B_R * δz := add_le_add ht1 ht2
    _ ≤ ε / 4 + ε / 4 := add_le_add ht1_lt ht2_lt
    _ < ε := by linarith only [hε]

private lemma branch_conn_type1_join12 {n : ℕ}
    (y₀ : Fin n → Fin 4 → ℝ) (G_mat : Matrix (Fin 4) (Fin 4) ℝ)
    (R_L M4 L : SpecialSpecialComplexLorentzGroup)
    (u4 z₀ : Fin n → Fin 4 → ℂ) (γ : Path L 1)
    (ρ₁ ρ B_inv B_u ε_cay ε : ℝ)
    (hρ₁_pos : 0 < ρ₁) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ ρ₁)
    (hB_inv_pos : 0 < B_inv) (hB_u_ge1 : 1 ≤ B_u)
    (hε_cay_pos : 0 < ε_cay) (hε_cay_le : ε_cay ≤ ρ / (64 * B_inv * B_u))
    (hε_pos : 0 < ε) (hε_le : ε ≤ ρ / (64 * B_inv * B_u))
    (hu4_ft : u4 ∈ forward_tube_n n) (hM4z : M4 • u4 = z₀) (hk_eq : L = R_L * M4)
    (hγ : ∀ (t : unitInterval) (μ ν : Fin 4),
      ‖(γ t).val.val μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < ε_cay)
    (hku4 : ∀ i μ, ‖u4 i μ - coeReal n (fun l => G_mat *ᵥ y₀ l) i μ‖ < ε)
    (hu4_bd : ∀ i (μ : Fin 4), ‖u4 i μ‖ ≤ B_u)
    (hRinv_mul_norm : ∀ (v : Fin 4 → ℂ) (r : ℝ), 0 ≤ r → (∀ ν, ‖v ν‖ ≤ r) →
      ∀ μ, ‖(R_L⁻¹.val.val *ᵥ v) μ‖ ≤ 4 * B_inv * r)
    (hRinv_y : ∀ i, R_L⁻¹.val.val *ᵥ coeReal n (fun l => G_mat *ᵥ y₀ l) i = coeReal n y₀ i) :
    JoinedIn
      ((⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp y₀ lam)) ρ₁) ∩
        permutedExtendedTube n)
      z₀ (coeReal n y₀ + R_L⁻¹ • (fun i μ => Complex.I * ((u4 i μ).im : ℂ))) := by
  let U : Set (Fin n → Fin 4 → ℂ) :=
    (⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp y₀ lam)) ρ₁) ∩
      permutedExtendedTube n
  have hxDamp_one : xDamp y₀ 1 = y₀ := by
    ext i μ; by_cases hμ : μ = 0 <;> simp [xDamp, hμ]
  let p₁ : unitInterval → Fin n → Fin 4 → ℂ := fun t => R_L⁻¹ • (γ t • u4)
  have hp₁_cont : Continuous p₁ := by
    refine continuous_pi fun i => continuous_pi fun μ => ?_
    have hval : Continuous (fun u : Matrix.GeneralLinearGroup (Fin 4) ℂ =>
        (u.val : Matrix (Fin 4) (Fin 4) ℂ)) := Units.continuous_val
    have hγ_ent : ∀ a b : Fin 4, Continuous (fun t : unitInterval => (γ t).val.val a b) :=
      fun a b => (continuous_apply b).comp ((continuous_apply a).comp
        (hval.comp (continuous_subtype_val.comp γ.continuous)))
    have heq : (fun t : unitInterval => p₁ t i μ) = fun t =>
        ∑ ν : Fin 4, R_L⁻¹.val.val μ ν * ∑ σ : Fin 4, (γ t).val.val ν σ * u4 i σ := by
      ext t
      change (R_L⁻¹.val.val *ᵥ ((γ t).val.val *ᵥ u4 i)) μ = _
      simp only [Matrix.mulVec, dotProduct]
    rw [heq]
    exact continuous_finsetSum _ fun ν _ => continuous_const.mul
      (continuous_finsetSum _ fun σ _ => (hγ_ent ν σ).mul continuous_const)
  have hp₁_0 : p₁ 0 = z₀ := by
    funext i
    dsimp [p₁]
    change R_L⁻¹.val.val *ᵥ ((γ 0).val.val *ᵥ u4 i) = z₀ i
    rw [γ.source, hk_eq]
    have h1 : (R_L * M4).val.val = R_L.val.val * M4.val.val := rfl
    rw [h1, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    have hinv : R_L⁻¹.val.val * R_L.val.val = 1 := by
      exact_mod_cast Units.inv_mul R_L.val
    rw [hinv, Matrix.one_mul]
    exact congr_fun hM4z i
  have hp₁_1 : p₁ 1 = R_L⁻¹ • u4 := by
    funext i
    dsimp [p₁]
    change R_L⁻¹.val.val *ᵥ ((γ 1).val.val *ᵥ u4 i) = R_L⁻¹.val.val *ᵥ u4 i
    rw [γ.target, show (1 : SpecialSpecialComplexLorentzGroup).val.val = 1 from rfl,
      Matrix.one_mulVec]
  have hp₁_mem : ∀ t : unitInterval, p₁ t ∈ U := fun t => by
    refine ⟨Set.mem_iUnion₂.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
    · rw [hxDamp_one, Metric.mem_ball, dist_pi_lt_iff hρ₁_pos]
      intro i
      rw [dist_pi_lt_iff hρ₁_pos]
      intro μ
      let v : Fin 4 → ℂ := ((γ t).val.val - 1) *ᵥ u4 i +
        (u4 i - coeReal n (fun l => G_mat *ᵥ y₀ l) i)
      have hv_eq : p₁ t i - coeReal n y₀ i = R_L⁻¹.val.val *ᵥ v := by
        dsimp [p₁, v]
        change R_L⁻¹.val.val *ᵥ ((γ t).val.val *ᵥ u4 i) - coeReal n y₀ i = _
        rw [← hRinv_y i, ← Matrix.mulVec_sub]
        congr 1
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
        abel
      have hv_bd : ∀ ν : Fin 4, ‖v ν‖ ≤ 4 * ε_cay * B_u + ε := fun ν => by
        dsimp [v]
        refine (norm_add_le _ _).trans (add_le_add ?_ (hku4 i ν).le)
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ σ : Fin 4,
            ‖((γ t).val.val ν σ - (1 : Matrix (Fin 4) (Fin 4) ℂ) ν σ) * u4 i σ‖ ≤
              ε_cay * B_u := fun σ => by
          rw [norm_mul]
          exact mul_le_mul (hγ t ν σ).le (hu4_bd i σ) (norm_nonneg _) hε_cay_pos.le
        calc ∑ σ : Fin 4, _ ≤ ∑ _ : Fin 4, ε_cay * B_u := Finset.sum_le_sum fun σ _ => hterm σ
          _ = 4 * ε_cay * B_u := by simp; ring
      have hdist := hRinv_mul_norm v (4 * ε_cay * B_u + ε) (by positivity) hv_bd μ
      rw [← hv_eq] at hdist
      rw [Complex.dist_eq]
      change ‖(p₁ t i - coeReal n y₀ i) μ‖ < ρ₁
      refine hdist.trans_lt ?_
      have h1 : 4 * B_inv * (4 * ε_cay * B_u + ε) ≤ ρ / 2 := by
        have h_eq : 4 * B_inv * (4 * ε_cay * B_u) ≤ ρ / 4 := by
          calc 4 * B_inv * (4 * ε_cay * B_u)
              ≤ 4 * B_inv * (4 * (ρ / (64 * B_inv * B_u)) * B_u) := by gcongr
            _ = ρ / 4 := by field_simp; ring
        have h_eb : 4 * B_inv * ε ≤ ρ / 4 := by
          calc 4 * B_inv * ε ≤ 4 * B_inv * (ρ / (64 * B_inv * B_u)) := by gcongr
            _ = ρ / (16 * B_u) := by field_simp; ring
            _ ≤ ρ / 4 := by gcongr; linarith only [hB_u_ge1]
        linarith only [h_eq, h_eb]
      exact h1.trans_lt (by linarith only [hρ_pos, hρ_le])
    · refine extended_tube_subset_permutedExtendedTube n ?_
      refine Set.mem_iUnion.mpr ⟨R_L⁻¹ * γ t, u4, hu4_ft, ?_⟩
      funext i
      change (R_L⁻¹ * γ t) • u4 i = p₁ t i
      dsimp [p₁]
      change (R_L⁻¹.val.val * (γ t).val.val) *ᵥ u4 i =
        R_L⁻¹.val.val *ᵥ ((γ t).val.val *ᵥ u4 i)
      exact (Matrix.mulVec_mulVec _ _ _).symm
  let u_im : Fin n → Fin 4 → ℂ := fun i μ => Complex.I * ((u4 i μ).im : ℂ)
  let p₂_in : unitInterval → Fin n → Fin 4 → ℂ := fun t i μ =>
    (((1 - (t : ℝ)) * (u4 i μ).re + (t : ℝ) * (G_mat *ᵥ y₀ i) μ : ℝ) : ℂ) + u_im i μ
  let p₂ : unitInterval → Fin n → Fin 4 → ℂ := fun t => R_L⁻¹ • p₂_in t
  have hp₂_cont : Continuous p₂ := by
    refine continuous_pi fun i => continuous_pi fun μ => ?_
    have hp_in_cont : ∀ ν : Fin 4, Continuous (fun t : unitInterval => p₂_in t i ν) := fun ν => by
      dsimp [p₂_in]
      refine (Complex.continuous_ofReal.comp ?_).add continuous_const
      exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have heq : (fun t : unitInterval => p₂ t i μ) = fun t =>
        ∑ ν : Fin 4, R_L⁻¹.val.val μ ν * p₂_in t i ν := by
      ext t; change (R_L⁻¹.val.val *ᵥ p₂_in t i) μ = _; simp only [Matrix.mulVec, dotProduct]
    rw [heq]
    exact continuous_finsetSum _ fun ν _ => continuous_const.mul (hp_in_cont ν)
  have hp₂_0 : p₂ 0 = R_L⁻¹ • u4 := by
    funext i
    dsimp [p₂]
    congr 1
    ext μ
    simp only [p₂_in, u_im, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact Complex.ext (by simp) (by simp)
  have hp₂_1 : p₂ 1 = coeReal n y₀ + R_L⁻¹ • u_im := by
    funext i
    dsimp [p₂]
    have heq : p₂_in 1 i = coeReal n (fun l => G_mat *ᵥ y₀ l) i + u_im i := by
      ext μ
      simp [p₂_in, u_im, coeReal]
    change R_L⁻¹.val.val *ᵥ p₂_in 1 i = coeReal n y₀ i + R_L⁻¹.val.val *ᵥ u_im i
    rw [heq, Matrix.mulVec_add, hRinv_y i]
  have hp₂_ft : ∀ t : unitInterval, p₂_in t ∈ forward_tube_n n := fun t i hi => by
    have h1 := hu4_ft i hi
    have heq : (fun μ => -((p₂_in t i - p₂_in t ⟨i.val + 1, hi⟩) μ).im) =
        fun μ => -((u4 i - u4 ⟨i.val + 1, hi⟩) μ).im := by
      ext μ
      simp [p₂_in, u_im]
    change (fun μ => -((p₂_in t i - p₂_in t ⟨i.val + 1, hi⟩) μ).im) ∈ forward_light_cone
    rw [heq]
    exact h1
  have hp₂_mem : ∀ t : unitInterval, p₂ t ∈ U := fun t => by
    refine ⟨Set.mem_iUnion₂.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
    · rw [hxDamp_one, Metric.mem_ball, dist_pi_lt_iff hρ₁_pos]
      intro i
      rw [dist_pi_lt_iff hρ₁_pos]
      intro μ
      let v : Fin 4 → ℂ := p₂_in t i - coeReal n (fun l => G_mat *ᵥ y₀ l) i
      have hv_eq : p₂ t i - coeReal n y₀ i = R_L⁻¹.val.val *ᵥ v := by
        change R_L⁻¹.val.val *ᵥ p₂_in t i - coeReal n y₀ i =
          R_L⁻¹.val.val *ᵥ (p₂_in t i - coeReal n (fun l => G_mat *ᵥ y₀ l) i)
        rw [Matrix.mulVec_sub, hRinv_y i]
      have hv_bd : ∀ ν : Fin 4, ‖v ν‖ ≤ 2 * ε := fun ν => by
        have hre_bd : |(v ν).re| ≤ ε := by
          have h1 : (v ν).re = (1 - (t : ℝ)) * ((u4 i ν).re - (G_mat *ᵥ y₀ i) ν) := by
            simp [v, p₂_in, u_im, coeReal]; ring
          rw [h1, abs_mul]
          have ht0 : |1 - (t : ℝ)| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.mpr t.2.2)]; linarith only [t.2.1]
          have hre_le : |(u4 i ν).re - (G_mat *ᵥ y₀ i) ν| ≤ ε := by
            have heq_re : (u4 i ν).re - (G_mat *ᵥ y₀ i) ν =
                (u4 i ν - coeReal n (fun l => G_mat *ᵥ y₀ l) i ν).re := by
              simp [coeReal]
            rw [heq_re]
            exact (Complex.abs_re_le_norm _).trans (hku4 i ν).le
          calc |1 - (t : ℝ)| * |(u4 i ν).re - (G_mat *ᵥ y₀ i) ν| ≤ 1 * ε :=
                mul_le_mul ht0 hre_le (abs_nonneg _) zero_le_one
            _ = ε := one_mul _
        have him_bd : |(v ν).im| ≤ ε := by
          have heq_im : (v ν).im = (u4 i ν - coeReal n (fun l => G_mat *ᵥ y₀ l) i ν).im := by
            simp [v, p₂_in, u_im, coeReal]
          rw [heq_im]
          exact (Complex.abs_im_le_norm _).trans (hku4 i ν).le
        calc ‖v ν‖ ≤ |(v ν).re| + |(v ν).im| := Complex.norm_le_abs_re_add_abs_im _
          _ ≤ ε + ε := add_le_add hre_bd him_bd
          _ = 2 * ε := by ring
      have hdist := hRinv_mul_norm v (2 * ε) (by positivity) hv_bd μ
      rw [← hv_eq] at hdist
      rw [Complex.dist_eq]
      change ‖(p₂ t i - coeReal n y₀ i) μ‖ < ρ₁
      refine hdist.trans_lt ?_
      have h1 : 4 * B_inv * (2 * ε) ≤ ρ / 8 := by
        calc 4 * B_inv * (2 * ε) ≤ 4 * B_inv * (2 * (ρ / (64 * B_inv * B_u))) := by gcongr
          _ = ρ / (8 * B_u) := by field_simp; ring
          _ ≤ ρ / 8 := by gcongr; linarith only [hB_u_ge1]
      exact h1.trans_lt (by linarith only [hρ_pos, hρ_le])
    · exact extended_tube_subset_permutedExtendedTube n
        (Set.mem_iUnion.mpr ⟨R_L⁻¹, p₂_in t, hp₂_ft t, rfl⟩)
  exact JoinedIn.trans ⟨⟨⟨p₁, hp₁_cont⟩, hp₁_0, hp₁_1⟩, hp₁_mem⟩
    ⟨⟨⟨p₂, hp₂_cont⟩, hp₂_0, hp₂_1⟩, hp₂_mem⟩

private lemma branch_conn_type1_join34 {n : ℕ}
    (y₀ : Fin n → Fin 4 → ℝ) (G_mat : Matrix (Fin 4) (Fin 4) ℝ)
    (R_L : SpecialSpecialComplexLorentzGroup)
    (u4 : Fin n → Fin 4 → ℂ)
    (ρ₁ ρ_pet0 ρ B_inv B_u ε : ℝ)
    (hρ₁_pos : 0 < ρ₁)
    (hρ_pet0_sub : Metric.ball (coeReal n (xDamp y₀ 0)) ρ_pet0 ⊆ permutedExtendedTube n)
    (hρ_pos : 0 < ρ) (hρ_le1 : ρ ≤ ρ₁) (hρ_le2 : ρ ≤ ρ_pet0)
    (hB_inv_pos : 0 < B_inv) (hB_u_ge1 : 1 ≤ B_u)
    (hε_pos : 0 < ε) (hε_le : ε ≤ ρ / (64 * B_inv * B_u))
    (hRL_eq : ∀ v : Fin n → Fin 4 → ℝ,
      coeReal n (fun i => G_mat *ᵥ v i) = fun i => R_L.val.val *ᵥ coeReal n v i)
    (hu4_ft : u4 ∈ forward_tube_n n)
    (hku4 : ∀ i μ, ‖u4 i μ - coeReal n (fun l => G_mat *ᵥ y₀ l) i μ‖ < ε)
    (hRinv_mul_norm : ∀ (v : Fin 4 → ℂ) (r : ℝ), 0 ≤ r → (∀ ν, ‖v ν‖ ≤ r) →
      ∀ μ, ‖(R_L⁻¹.val.val *ᵥ v) μ‖ ≤ 4 * B_inv * r) :
    JoinedIn
      ((⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp y₀ lam)) ρ₁) ∩
        permutedExtendedTube n)
      (coeReal n y₀ + R_L⁻¹ • (fun i μ => Complex.I * ((u4 i μ).im : ℂ)))
      (coeReal n (xDamp y₀ 0)) := by
  let U : Set (Fin n → Fin 4 → ℂ) :=
    (⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp y₀ lam)) ρ₁) ∩
      permutedExtendedTube n
  have hxDamp_one : xDamp y₀ 1 = y₀ := by
    ext i μ; by_cases hμ : μ = 0 <;> simp [xDamp, hμ]
  let u_im : Fin n → Fin 4 → ℂ := fun i μ => Complex.I * ((u4 i μ).im : ℂ)
  let p₃ : unitInterval → Fin n → Fin 4 → ℂ := fun t =>
    coeReal n (xDamp y₀ (1 - (t : ℝ))) + R_L⁻¹ • u_im
  have hp₃_cont : Continuous p₃ := by
    refine Continuous.add ?_ continuous_const
    refine continuous_pi fun i => continuous_pi fun μ => Complex.continuous_ofReal.comp ?_
    exact ((continuous_apply μ).comp ((continuous_apply i).comp (continuous_xDamp y₀))).comp
      (continuous_const.sub continuous_subtype_val)
  have hp₃_0 : p₃ 0 = coeReal n y₀ + R_L⁻¹ • u_im := by
    dsimp [p₃]; rw [sub_zero, hxDamp_one]
  have hp₃_1 : p₃ 1 = coeReal n (xDamp y₀ 0) + R_L⁻¹ • u_im := by
    dsimp [p₃]; rw [sub_self]
  have hu_im_ft : u_im ∈ forward_tube_n n := fun i hi => by
    have h1 := hu4_ft i hi
    have heq : (fun μ => -((u_im i - u_im ⟨i.val + 1, hi⟩) μ).im) =
        fun μ => -((u4 i - u4 ⟨i.val + 1, hi⟩) μ).im := by
      ext μ; simp [u_im]
    change (fun μ => -((u_im i - u_im ⟨i.val + 1, hi⟩) μ).im) ∈ forward_light_cone
    rw [heq]
    exact h1
  have hu_im_bd : ∀ i (ν : Fin 4), ‖u_im i ν‖ ≤ ε := fun i ν => by
    have heq : ‖u_im i ν‖ = |(u4 i ν - coeReal n (fun l => G_mat *ᵥ y₀ l) i ν).im| := by
      simp [u_im, coeReal]
    rw [heq]
    exact (Complex.abs_im_le_norm _).trans (hku4 i ν).le
  have hRinv_u_im_bd : ∀ i (μ : Fin 4), ‖(R_L⁻¹ • u_im) i μ‖ ≤ 4 * B_inv * ε := fun i μ =>
    hRinv_mul_norm (u_im i) ε hε_pos.le (hu_im_bd i) μ
  have hRinv_u_im_lt : ∀ i (μ : Fin 4), ‖(R_L⁻¹ • u_im) i μ‖ < ρ := fun i μ => by
    refine (hRinv_u_im_bd i μ).trans_lt ?_
    have h1 : 4 * B_inv * ε ≤ ρ / 16 := by
      calc 4 * B_inv * ε ≤ 4 * B_inv * (ρ / (64 * B_inv * B_u)) := by gcongr
        _ = ρ / (16 * B_u) := by field_simp; ring
        _ ≤ ρ / 16 := by gcongr; linarith only [hB_u_ge1]
    exact h1.trans_lt (by linarith only [hρ_pos])
  have hp₃_mem : ∀ t : unitInterval, p₃ t ∈ U := fun t => by
    refine ⟨Set.mem_iUnion₂.mpr ⟨1 - (t : ℝ), ⟨sub_nonneg.mpr t.2.2, by linarith only [t.2.1]⟩,
        ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hρ₁_pos]
      intro i
      rw [dist_pi_lt_iff hρ₁_pos]
      intro μ
      rw [Complex.dist_eq]
      change ‖(p₃ t i - coeReal n (xDamp y₀ (1 - (t : ℝ))) i) μ‖ < ρ₁
      have heq : (p₃ t i - coeReal n (xDamp y₀ (1 - (t : ℝ))) i) μ = (R_L⁻¹ • u_im) i μ := by
        dsimp [p₃]; rw [add_sub_cancel_left]
      rw [heq]
      exact (hRinv_u_im_lt i μ).trans_le hρ_le1
    · refine extended_tube_subset_permutedExtendedTube n ?_
      let xR : Fin n → Fin 4 → ℝ := fun i => G_mat *ᵥ xDamp y₀ (1 - (t : ℝ)) i
      refine Set.mem_iUnion.mpr ⟨R_L⁻¹, fun i => u_im i + coeReal n xR i,
        forward_tube_add_real hu_im_ft xR, ?_⟩
      funext i
      change R_L⁻¹.val.val *ᵥ (u_im i + coeReal n xR i) =
        coeReal n (xDamp y₀ (1 - (t : ℝ))) i + R_L⁻¹.val.val *ᵥ u_im i
      have hxR : R_L⁻¹.val.val *ᵥ coeReal n xR i = coeReal n (xDamp y₀ (1 - (t : ℝ))) i := by
        have hx1 : coeReal n xR i = R_L.val.val *ᵥ coeReal n (xDamp y₀ (1 - (t : ℝ))) i :=
          congr_fun (hRL_eq (xDamp y₀ (1 - (t : ℝ)))) i
        rw [hx1, Matrix.mulVec_mulVec]
        have hinv : R_L⁻¹.val.val * R_L.val.val = 1 := by
          exact_mod_cast Units.inv_mul R_L.val
        rw [hinv, Matrix.one_mulVec]
      rw [Matrix.mulVec_add, hxR, add_comm]
  let p₄ : unitInterval → Fin n → Fin 4 → ℂ := fun t =>
    coeReal n (xDamp y₀ 0) + (1 - (t : ℝ)) • (R_L⁻¹ • u_im)
  have hp₄_cont : Continuous p₄ := by
    refine Continuous.add continuous_const ?_
    exact (continuous_const.sub continuous_subtype_val).smul continuous_const
  have hp₄_0 : p₄ 0 = coeReal n (xDamp y₀ 0) + R_L⁻¹ • u_im := by
    dsimp [p₄]; rw [sub_zero, one_smul]
  have hp₄_1 : p₄ 1 = coeReal n (xDamp y₀ 0) := by
    dsimp [p₄]; rw [sub_self, zero_smul, add_zero]
  have hp₄_mem : ∀ t : unitInterval, p₄ t ∈ U := fun t => by
    have hball_ρ : p₄ t ∈ Metric.ball (coeReal n (xDamp y₀ 0)) ρ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hρ_pos]
      intro i
      rw [dist_pi_lt_iff hρ_pos]
      intro μ
      rw [Complex.dist_eq]
      change ‖(p₄ t i - coeReal n (xDamp y₀ 0) i) μ‖ < ρ
      have heq : (p₄ t i - coeReal n (xDamp y₀ 0) i) μ =
          ((1 - (t : ℝ) : ℝ) : ℂ) * (R_L⁻¹ • u_im) i μ := by
        dsimp [p₄]
        rw [add_sub_cancel_left]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
      calc (1 - (t : ℝ)) * ‖(R_L⁻¹ • u_im) i μ‖ ≤ 1 * ‖(R_L⁻¹ • u_im) i μ‖ :=
            mul_le_mul_of_nonneg_right (by linarith only [t.2.1]) (norm_nonneg _)
        _ = ‖(R_L⁻¹ • u_im) i μ‖ := one_mul _
        _ < ρ := hRinv_u_im_lt i μ
    refine ⟨Set.mem_iUnion₂.mpr ⟨0, ⟨le_rfl, zero_le_one⟩,
        Metric.ball_subset_ball hρ_le1 hball_ρ⟩,
      hρ_pet0_sub (Metric.ball_subset_ball hρ_le2 hball_ρ)⟩
  exact JoinedIn.trans ⟨⟨⟨p₃, hp₃_cont⟩, hp₃_0, hp₃_1⟩, hp₃_mem⟩
    ⟨⟨⟨p₄, hp₄_cont⟩, hp₄_0, hp₄_1⟩, hp₄_mem⟩

private lemma branch_conn_type1 {n : ℕ} (hn : 1 < n)
    {y₀ : Fin n → Fin 4 → ℝ} (hy₀_ts : y₀ ∈ totallySpacelike n)
    (hy₀_not : coeReal n y₀ ∉ permutedExtendedTube n)
    (htype1 : ∃ v₀ ∈ jost_convex_hull n y₀, 0 < minkowskiInner v₀ v₀)
    {ρ₁ : ℝ} (hρ₁_pos : 0 < ρ₁) :
    ∃ δ > 0, δ ≤ ρ₁ ∧ ∀ z ∈ Metric.ball (coeReal n y₀) δ ∩ extended_tube_n n,
      JoinedIn
        ((⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp y₀ lam)) ρ₁) ∩
          permutedExtendedTube n)
        z (coeReal n (xDamp y₀ 0)) := by
  let U : Set (Fin n → Fin 4 → ℂ) :=
    (⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp y₀ lam)) ρ₁) ∩
      permutedExtendedTube n
  have hxDamp_one : xDamp y₀ 1 = y₀ := by
    ext i μ; by_cases hμ : μ = 0 <;> simp [xDamp, hμ]
  obtain ⟨G_ref, sgn_ref, w, m₀, j₀, j₁, hG_ref, hsgn_ref, hw_pos, hw_sum, hm₀_pos,
    hdC_U, hdC_j02, hdC_j03, hdC_j01, hdC_j13, hdC_j12, hdC_frame⟩ :=
    exists_ref_frame hn hy₀_ts hy₀_not htype1
  have hpet0 : coeReal n (xDamp y₀ 0) ∈ permutedExtendedTube n :=
    xDamp_zero_mem_permutedExtendedTube hn hy₀_ts
  obtain ⟨ρ_pet0, hρ_pet0_pos, hρ_pet0_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_permutedExtendedTube n) _ hpet0
  let ρ : ℝ := min ρ₁ ρ_pet0
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ_pet0_pos
  by_contra hno
  push Not at hno
  have hbad : ∀ k : ℕ, ∃ z ∈ Metric.ball (coeReal n y₀) (min ρ (1 / ((k : ℝ) + 1))) ∩
      extended_tube_n n, ¬JoinedIn U z (coeReal n (xDamp y₀ 0)) := fun k => by
    have hk_pos : 0 < min ρ (1 / ((k : ℝ) + 1)) := lt_min hρ_pos (by positivity)
    exact hno (min ρ (1 / ((k : ℝ) + 1))) hk_pos ((min_le_left _ _).trans (min_le_left _ _))
  choose z_seq hz_mem hz_njoin using hbad
  have hz_lim : ∀ i μ, Tendsto (fun k => z_seq k i μ) atTop (𝓝 (coeReal n y₀ i μ)) := by
    intro i μ
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk => ?_⟩
    have hlt1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hball : z_seq k ∈ Metric.ball (coeReal n y₀) (min ρ (1 / ((k : ℝ) + 1))) :=
      (hz_mem k).1
    rw [Metric.mem_ball, dist_pi_lt_iff (lt_min hρ_pos (by positivity))] at hball
    have hi := hball i
    rw [dist_pi_lt_iff (lt_min hρ_pos (by positivity))] at hi
    exact (hi μ).trans_le ((min_le_right _ _).trans (hlt1.trans_lt hN).le)
  have hG_ref_lor := (Geometry.PolarDecomposition.is_real_givens_proper G_ref hG_ref).1
  have hG_ref_det := (Geometry.PolarDecomposition.is_real_givens_proper G_ref hG_ref).2.1
  have hW₀_sq : (complexMinkowskiSq (∑ j, w j • dVecC (coeReal n y₀) j)).re = m₀ ^ 2 := by
    let W₀ : Fin 4 → ℝ := ∑ j, w j • dVec y₀ j
    have heqW : ∑ j, w j • dVecC (coeReal n y₀) j = fun μ => (W₀ μ : ℂ) := by
      ext μ
      simp only [W₀, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.isLt
      simp [dVecC, dVec, coeReal]
    have hW₀_eq : sgn_ref • (G_ref *ᵥ W₀) = ![m₀, 0, 0, 0] := by
      have h1 : sgn_ref • (G_ref *ᵥ W₀) = ∑ j, w j • (sgn_ref • (G_ref *ᵥ dVec y₀ j)) := by
        dsimp [W₀]; rw [Matrix.mulVec_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_smul, smul_smul, smul_smul, mul_comm]
      rwa [h1]
    have hs : sgn_ref ^ 2 = 1 := by rcases hsgn_ref with h | h <;> simp [h]
    have hmi : minkowskiInner W₀ W₀ = m₀ ^ 2 := by
      have h1 : minkowskiInner (sgn_ref • (G_ref *ᵥ W₀)) (sgn_ref • (G_ref *ᵥ W₀)) =
          minkowskiInner W₀ W₀ := by
        rw [mi_smul_left, mi_smul_right, real_lorentz_preserves_inner hG_ref_lor]
        calc sgn_ref * (sgn_ref * minkowskiInner W₀ W₀) =
              sgn_ref ^ 2 * minkowskiInner W₀ W₀ := by ring
          _ = minkowskiInner W₀ W₀ := by rw [hs, one_mul]
      rw [← h1, hW₀_eq, minkowskiInner_explicit]
      simp; ring
    rw [heqW, complexMinkowskiSq_coeReal, hmi]; norm_cast
  have hW_cont : Tendsto
      (fun k => (complexMinkowskiSq (∑ j, w j • dVecC (z_seq k) j)).re) atTop (𝓝 (m₀ ^ 2)) := by
    have hcont : Continuous (fun z : Fin n → Fin 4 → ℂ =>
        (complexMinkowskiSq (∑ j : Fin (n - 1), w j • dVecC z j)).re) := by
      refine Complex.continuous_re.comp (continuous_complexMinkowskiSq.comp ?_)
      refine continuous_finsetSum _ fun j _ => ?_
      have hj := j.isLt
      refine continuous_pi fun μ => Continuous.smul continuous_const
        (((continuous_apply μ).comp (continuous_apply (⟨j.val, by omega⟩ : Fin n))).sub
          ((continuous_apply μ).comp (continuous_apply (⟨j.val + 1, by omega⟩ : Fin n))))
    have ht : Tendsto z_seq atTop (𝓝 (coeReal n y₀)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun μ => hz_lim i μ
    rw [← hW₀_sq]
    exact (hcont.tendsto (coeReal n y₀)).comp ht
  have hW_ev : ∃ K : ℕ, ∀ k ≥ K,
      m₀ ^ 2 / 2 < (complexMinkowskiSq (∑ j, w j • dVecC (z_seq k) j)).re := by
    have hlt : m₀ ^ 2 / 2 < m₀ ^ 2 := by nlinarith only [hm₀_pos]
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hW_cont (m₀ ^ 2 / 2) (by positivity)
    refine ⟨K, fun k hk => ?_⟩
    have := hK k hk; rw [Real.dist_eq, abs_lt] at this
    linarith only [this.1]
  obtain ⟨K, hK⟩ := hW_ev
  let z_sub : ℕ → Fin n → Fin 4 → ℂ := fun k => z_seq (k + K)
  have hz_sub_lim : ∀ i μ, Tendsto (fun k => z_sub k i μ) atTop (𝓝 (coeReal n y₀ i μ)) :=
    fun i μ => (hz_lim i μ).comp (tendsto_add_atTop_nat K)
  have hz_sub_et : ∀ k, ∃ (M : SpecialSpecialComplexLorentzGroup) (u : Fin n → Fin 4 → ℂ),
      u ∈ forward_tube_n n ∧ M • u = z_sub k := fun k => by
    rcases Set.mem_iUnion.mp (hz_mem (k + K)).2 with ⟨M, u, hu, hMu⟩
    exact ⟨M, u, hu, hMu⟩
  choose M_seq u_seq hu_ft hMz using hz_sub_et
  have hW_re : ∀ k, m₀ ^ 2 / 2 < (complexMinkowskiSq (∑ j, w j • dVecC (z_sub k) j)).re :=
    fun k => hK (k + K) (by omega)
  let G_ref_inv := minkowskiMetricReal * G_refᵀ * minkowskiMetricReal
  let R_refC : Matrix (Fin 4) (Fin 4) ℂ := (sgn_ref • G_ref).map Complex.ofReal
  let R_invC : Matrix (Fin 4) (Fin 4) ℂ := (sgn_ref • G_ref_inv).map Complex.ofReal
  have : Nonempty (Fin n × Fin 4) := ⟨(⟨0, by omega⟩, 0)⟩
  let B_R : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin 4 × Fin 4 => ‖R_refC p.1 p.2‖)
  let B_inv : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin 4 × Fin 4 => ‖R_invC p.1 p.2‖)
  let B_y : ℝ := 1 + Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin n × Fin 4 => ‖coeReal n y₀ p.1 p.2‖)
  have hB_R_pos : 0 < B_R := by
    nlinarith only [norm_nonneg (R_refC 0 0),
      Finset.le_sup' (fun p : Fin 4 × Fin 4 => ‖R_refC p.1 p.2‖)
        (Finset.mem_univ ((0 : Fin 4), (0 : Fin 4)))]
  have hB_inv_pos : 0 < B_inv := by
    nlinarith only [norm_nonneg (R_invC 0 0),
      Finset.le_sup' (fun p : Fin 4 × Fin 4 => ‖R_invC p.1 p.2‖)
        (Finset.mem_univ ((0 : Fin 4), (0 : Fin 4)))]
  have hB_y_pos : 0 < B_y := by
    nlinarith only [norm_nonneg (coeReal n y₀ ⟨0, by omega⟩ 0),
      Finset.le_sup' (fun p : Fin n × Fin 4 => ‖coeReal n y₀ p.1 p.2‖)
        (Finset.mem_univ (⟨0, by omega⟩, (0 : Fin 4)))]
  have hB_R_le : ∀ μ ν : Fin 4, ‖R_refC μ ν‖ ≤ B_R := fun μ ν =>
    le_trans (Finset.le_sup' (fun p : Fin 4 × Fin 4 => ‖R_refC p.1 p.2‖)
      (Finset.mem_univ (μ, ν))) (by linarith only)
  have hB_inv_le : ∀ μ ν : Fin 4, ‖R_invC μ ν‖ ≤ B_inv := fun μ ν =>
    le_trans (Finset.le_sup' (fun p : Fin 4 × Fin 4 => ‖R_invC p.1 p.2‖)
      (Finset.mem_univ (μ, ν))) (by linarith only)
  have hB_y_le : ∀ i (μ : Fin 4), ‖coeReal n y₀ i μ‖ ≤ B_y := fun i μ =>
    le_trans (Finset.le_sup' (fun p : Fin n × Fin 4 => ‖coeReal n y₀ p.1 p.2‖)
      (Finset.mem_univ (i, μ))) (by linarith only)
  let B_u : ℝ := 4 * B_R * (B_y + 1) + 1
  have hB_u_pos : 0 < B_u := by positivity
  let ε_cay : ℝ := min (ρ / (64 * B_inv * B_u)) 1
  have hε_cay_pos : 0 < ε_cay := by positivity
  obtain ⟨r_cay, hr_cay_pos, hr_cay_path⟩ := exists_cayley_path hε_cay_pos
  let ε : ℝ := min r_cay (min (ρ / (64 * B_inv * B_u)) 1)
  have hε_pos : 0 < ε := lt_min hr_cay_pos (by positivity)
  obtain ⟨k₀, sgn, hlor, hdet, u4, M4, L, hsgn, hu4_ft, hM4z, hk_eq, hkL, hku4, _⟩ :=
    branch_conn_type1_limit hn hG_ref hsgn_ref hw_pos hw_sum hm₀_pos j₀ j₁ hdC_U
      ⟨hdC_j02, hdC_j03, hdC_j01⟩ ⟨hdC_j13, hdC_j12⟩ hdC_frame hz_sub_lim hu_ft hMz
      hW_re hε_pos
  have hkL_cay : ∀ μ ν : Fin 4, ‖L.val.val μ ν - (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν‖ < r_cay :=
    fun μ ν => (hkL μ ν).trans_le (min_le_left _ _)
  obtain ⟨γ, hγ⟩ := hr_cay_path L hkL_cay
  let G_mat : Matrix (Fin 4) (Fin 4) ℝ := (sgn * sgn_ref) • G_ref
  let R_L : SpecialSpecialComplexLorentzGroup := realLorentzC G_mat hlor hdet
  let G_mat_inv : Matrix (Fin 4) (Fin 4) ℝ := minkowskiMetricReal * G_matᵀ * minkowskiMetricReal
  have hG_mat_inv := real_lorentz_inv_props hlor hdet
  let R_L_inv : SpecialSpecialComplexLorentzGroup :=
    realLorentzC G_mat_inv hG_mat_inv.2.2.1 hG_mat_inv.2.2.2
  have hR_inv_eq : R_L⁻¹ = R_L_inv := by
    apply Subtype.ext; apply Units.ext
    have h1 : R_L⁻¹.val.val * R_L.val.val = 1 := by
      exact_mod_cast Units.inv_mul R_L.val
    have hmul2 : R_L.val.val * R_L_inv.val.val = 1 := by
      change G_mat.map Complex.ofReal * G_mat_inv.map Complex.ofReal = 1
      have hmap : G_mat.map Complex.ofReal * G_mat_inv.map Complex.ofReal =
          (G_mat * G_mat_inv).map Complex.ofReal := by
        ext a b; simp [Matrix.mul_apply]
      rw [hmap, hG_mat_inv.2.1]
      ext a b
      simp [Matrix.one_apply]
      split_ifs <;> simp
    calc R_L⁻¹.val.val = R_L⁻¹.val.val * (R_L.val.val * R_L_inv.val.val) := by
          rw [hmul2, Matrix.mul_one]
      _ = (R_L⁻¹.val.val * R_L.val.val) * R_L_inv.val.val := by rw [Matrix.mul_assoc]
      _ = R_L_inv.val.val := by rw [h1, Matrix.one_mul]
  have hsgn_abs : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with h | h <;> simp [h]
  have hR_inv_bd : ∀ μ ν : Fin 4, ‖R_L⁻¹.val.val μ ν‖ ≤ B_inv := fun μ ν => by
    rw [hR_inv_eq]
    have heq : R_L_inv.val.val = (sgn : ℂ) • R_invC := by
      ext a b
      simp only [R_L_inv, realLorentzC, G_mat_inv, G_mat, R_invC, G_ref_inv,
        Matrix.map_apply, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [heq, Matrix.smul_apply, smul_eq_mul, norm_mul, hsgn_abs, one_mul]
    exact hB_inv_le μ ν
  have hR_bd : ∀ μ ν : Fin 4, ‖R_L.val.val μ ν‖ ≤ B_R := fun μ ν => by
    have heq : R_L.val.val = (sgn : ℂ) • R_refC := by
      ext a b
      simp only [R_L, realLorentzC, G_mat, R_refC, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [heq, Matrix.smul_apply, smul_eq_mul, norm_mul, hsgn_abs, one_mul]
    exact hB_R_le μ ν
  have hε_le_bd : ε ≤ ρ / (64 * B_inv * B_u) := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_one : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hu4_bd : ∀ i (μ : Fin 4), ‖u4 i μ‖ ≤ B_u := fun i μ => by
    have hy_eq : coeReal n (fun l => G_mat *ᵥ y₀ l) i = R_L.val.val *ᵥ coeReal n y₀ i := by
      ext ν
      simp only [coeReal, R_L, realLorentzC, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Fin.sum_univ_four]
      push_cast; rfl
    have hRy : ‖(R_L.val.val *ᵥ coeReal n y₀ i) μ‖ ≤ 4 * B_R * B_y := by
      simp only [Matrix.mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ ν : Fin 4, ‖R_L.val.val μ ν * coeReal n y₀ i ν‖ ≤ B_R * B_y := fun ν => by
        rw [norm_mul]
        exact mul_le_mul (hR_bd μ ν) (hB_y_le i ν) (norm_nonneg _) hB_R_pos.le
      calc ∑ ν : Fin 4, _ ≤ ∑ _ : Fin 4, B_R * B_y := Finset.sum_le_sum fun ν _ => hterm ν
        _ = 4 * B_R * B_y := by simp; ring
    calc ‖u4 i μ‖ = ‖(u4 i μ - coeReal n (fun l => G_mat *ᵥ y₀ l) i μ) +
          coeReal n (fun l => G_mat *ᵥ y₀ l) i μ‖ := by ring_nf
      _ ≤ ‖u4 i μ - coeReal n (fun l => G_mat *ᵥ y₀ l) i μ‖ +
            ‖coeReal n (fun l => G_mat *ᵥ y₀ l) i μ‖ := norm_add_le _ _
      _ ≤ ε + 4 * B_R * B_y := by
            refine add_le_add (hku4 i μ).le ?_
            rw [hy_eq]; exact hRy
      _ ≤ 1 + 4 * B_R * (B_y + 1) := by nlinarith only [hε_le_one, hB_R_pos]
      _ = B_u := by dsimp [B_u]; ring
  have hRinv_mul_norm : ∀ (v : Fin 4 → ℂ) (r : ℝ), 0 ≤ r → (∀ ν, ‖v ν‖ ≤ r) →
      ∀ μ, ‖(R_L⁻¹.val.val *ᵥ v) μ‖ ≤ 4 * B_inv * r := fun v r hr hv μ => by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ ν : Fin 4, ‖R_L⁻¹.val.val μ ν * v ν‖ ≤ B_inv * r := fun ν => by
      rw [norm_mul]
      exact mul_le_mul (hR_inv_bd μ ν) (hv ν) (norm_nonneg _) hB_inv_pos.le
    calc ∑ ν : Fin 4, _ ≤ ∑ _ : Fin 4, B_inv * r := Finset.sum_le_sum fun ν _ => hterm ν
      _ = 4 * B_inv * r := by simp; ring
  have hRinv_y : ∀ i, R_L⁻¹.val.val *ᵥ coeReal n (fun l => G_mat *ᵥ y₀ l) i = coeReal n y₀ i :=
    fun i => by
      have hy_eq : coeReal n (fun l => G_mat *ᵥ y₀ l) i = R_L.val.val *ᵥ coeReal n y₀ i := by
        ext ν
        simp only [coeReal, R_L, realLorentzC, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Fin.sum_univ_four]
        push_cast; rfl
      rw [hy_eq, Matrix.mulVec_mulVec]
      have hinv : R_L⁻¹.val.val * R_L.val.val = 1 := by
        exact_mod_cast Units.inv_mul R_L.val
      rw [hinv, Matrix.one_mulVec]
  have hRL_eq : ∀ v : Fin n → Fin 4 → ℝ,
      coeReal n (fun i => G_mat *ᵥ v i) = fun i => R_L.val.val *ᵥ coeReal n v i := fun v => by
    funext i; ext ν
    simp only [coeReal, R_L, realLorentzC, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Fin.sum_univ_four]
    push_cast; rfl
  have hBu1 : 1 ≤ B_u := by dsimp [B_u]; nlinarith only [hB_R_pos, hB_y_pos]
  have hε_cay_le : ε_cay ≤ ρ / (64 * B_inv * B_u) := min_le_left _ _
  have hj12 := branch_conn_type1_join12 y₀ G_mat R_L M4 L u4 (z_sub k₀) γ ρ₁ ρ B_inv B_u ε_cay ε
    hρ₁_pos hρ_pos (min_le_left _ _) hB_inv_pos hBu1 hε_cay_pos hε_cay_le hε_pos hε_le_bd
    hu4_ft hM4z hk_eq hγ hku4 hu4_bd hRinv_mul_norm hRinv_y
  have hj34 := branch_conn_type1_join34 y₀ G_mat R_L u4 ρ₁ ρ_pet0 ρ B_inv B_u ε hρ₁_pos
    hρ_pet0_sub hρ_pos (min_le_left _ _) (min_le_right _ _) hB_inv_pos hBu1 hε_pos hε_le_bd
    hRL_eq hu4_ft hku4 hRinv_mul_norm
  exact hz_njoin (k₀ + K) (hj12.trans hj34)

lemma exists_local_spacelike_ball_extension {n : ℕ} (hn : 1 < n)
    {x₀ : Fin n → Fin 4 → ℝ} (hx₀ : x₀ ∈ totallySpacelike n) :
    ∃ r > (0 : ℝ), Metric.ball (coeReal n x₀) r ⊆ pairwiseCutDomain n ∧
      ∀ f : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ f (permutedExtendedTube n) →
        ∃ G : (Fin n → Fin 4 → ℂ) → ℂ,
          DifferentiableOn ℂ G (Metric.ball (coeReal n x₀) r) ∧
          Set.EqOn G f (Metric.ball (coeReal n x₀) r ∩ permutedExtendedTube n) := by
  by_cases hx₀_pet : coeReal n x₀ ∈ permutedExtendedTube n
  · obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_permutedExtendedTube n) _ hx₀_pet
    exact ⟨r, hr_pos, hr_sub.trans (permutedExtendedTube_subset_pairwiseCutDomain n),
      fun f hf => ⟨f, hf.mono hr_sub, fun _ _ => rfl⟩⟩
  · have hx₀_cut : coeReal n x₀ ∈ pairwiseCutDomain n :=
      coeReal_totallySpacelike_subset_pairwiseCutDomain n ⟨x₀, hx₀, rfl⟩
    obtain ⟨r_cut, hr_cut_pos, hr_cut_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_pairwiseCutDomain n) _ hx₀_cut
    obtain ⟨ρ₀, ρ₁, hρ₀_pos, hρ₁_pos, hρ₀_le, hB0_sub, h_hartogs⟩ :=
      exists_hartogs_cfg_extension hn hx₀
    let ρ : ℝ := min ρ₀ r_cut
    have hρ_pos : 0 < ρ := lt_min hρ₀_pos hr_cut_pos
    have hbranch : ∀ π : Equiv.Perm (Fin n), ∃ δ > (0 : ℝ), δ ≤ ρ ∧
        ∀ z ∈ Metric.ball (coeReal n (x₀ ∘ π)) δ ∩ extended_tube_n n,
          JoinedIn
            ((⋃ lam ∈ Set.Icc (0 : ℝ) 1,
                Metric.ball (coeReal n (xDamp (x₀ ∘ π) lam)) ρ) ∩
              permutedExtendedTube n)
            z (coeReal n (xDamp (x₀ ∘ π) 0)) := fun π => by
      let y₀ : Fin n → Fin 4 → ℝ := x₀ ∘ π
      have hy₀_ts : y₀ ∈ totallySpacelike n := fun i j hij => hx₀ (π i) (π j) (π.injective.ne hij)
      have hy₀_not : coeReal n y₀ ∉ permutedExtendedTube n := by
        intro hmem
        have heq : coeReal n x₀ = coeReal n y₀ ∘ π.symm := by
          ext i μ; simp [coeReal, y₀]
        apply hx₀_pet
        rw [heq]
        exact permutedExtendedTube_perm_invariant n π⁻¹ hmem
      by_cases htype1 : ∃ v₀ ∈ jost_convex_hull n y₀, 0 < minkowskiInner v₀ v₀
      · exact branch_conn_type1 hn hy₀_ts hy₀_not htype1 hρ_pos
      · push Not at htype1
        exact branch_conn_nonpos hn hy₀_ts hy₀_not htype1 hρ_pos
    choose δ_fun hδ_pos hδ_le hδ_join using hbranch
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_fun
    have hδ_pos' : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun π _ => hδ_pos π
    have hδ_le_π : ∀ π : Equiv.Perm (Fin n), δ ≤ δ_fun π := fun π =>
      Finset.inf'_le _ (Finset.mem_univ π)
    have hδ_le_ρ : δ ≤ ρ := (hδ_le_π 1).trans (hδ_le 1)
    have hδ_le_rcut : δ ≤ r_cut := hδ_le_ρ.trans (min_le_right _ _)
    have hδ_le_ρ₀ : δ ≤ ρ₀ := hδ_le_ρ.trans (min_le_left _ _)
    have hδ_le_ρ₁ : δ ≤ ρ₁ := hδ_le_ρ₀.trans hρ₀_le
    let W_cfg : Set (Fin n → Fin 4 → ℂ) :=
      ⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp x₀ lam)) ρ₁
    have hxDamp_one : xDamp x₀ 1 = x₀ := by
      ext i μ; by_cases hμ : μ = 0 <;> simp [xDamp, hμ]
    have hB_sub_W : Metric.ball (coeReal n x₀) δ ⊆ W_cfg := fun z hz =>
      Set.mem_iUnion₂.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, by
        rw [hxDamp_one]
        exact Metric.ball_subset_ball hδ_le_ρ₁ hz⟩
    refine ⟨δ, hδ_pos', (Metric.ball_subset_ball hδ_le_rcut).trans hr_cut_sub, fun f hf => ?_⟩
    obtain ⟨G_cfg, hG_diff, hG_B0⟩ := h_hartogs f hf
    refine ⟨G_cfg, hG_diff.mono hB_sub_W, fun z ⟨hz_ball, hz_pet⟩ => ?_⟩
    obtain ⟨π, hzπ⟩ := Set.mem_iUnion.mp hz_pet
    have hzπ_et : z ∘ π ∈ extended_tube_n n := hzπ
    have hzπ_ball : z ∘ π ∈ Metric.ball (coeReal n (x₀ ∘ π)) (δ_fun π) := by
      rw [Metric.mem_ball, dist_pi_lt_iff (hδ_pos π)]
      intro i
      rw [dist_pi_lt_iff (hδ_pos π)]
      intro μ
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos'] at hz_ball
      have hi := hz_ball (π i)
      rw [dist_pi_lt_iff hδ_pos'] at hi
      exact (hi μ).trans_le (hδ_le_π π)
    have hjoin_π := hδ_join π (z ∘ π) ⟨hzπ_ball, hzπ_et⟩
    let U_ρ : Set (Fin n → Fin 4 → ℂ) :=
      (⋃ lam ∈ Set.Icc (0 : ℝ) 1, Metric.ball (coeReal n (xDamp x₀ lam)) ρ) ∩
        permutedExtendedTube n
    have hjoin : JoinedIn U_ρ z (coeReal n (xDamp x₀ 0)) := by
      rcases hjoin_π with ⟨γ, hγ_mem⟩
      let q : unitInterval → Fin n → Fin 4 → ℂ := fun t => γ t ∘ π.symm
      have hq_cont : Continuous q :=
        continuous_pi fun i => (continuous_apply (π.symm i)).comp γ.continuous
      have hq_0 : q 0 = z := by
        ext i μ; dsimp [q]; rw [γ.source]; simp
      have hq_1 : q 1 = coeReal n (xDamp x₀ 0) := by
        ext i μ; dsimp [q]; rw [γ.target]; simp [coeReal, xDamp]
      have hq_mem : ∀ t : unitInterval, q t ∈ U_ρ := fun t => by
        obtain ⟨ht_ball, ht_pet⟩ := hγ_mem t
        refine ⟨?_, ?_⟩
        · rcases Set.mem_iUnion₂.mp ht_ball with ⟨lam, hlam, ht_b⟩
          refine Set.mem_iUnion₂.mpr ⟨lam, hlam, ?_⟩
          rw [Metric.mem_ball, dist_pi_lt_iff hρ_pos]
          intro i
          rw [dist_pi_lt_iff hρ_pos]
          intro μ
          rw [Metric.mem_ball, dist_pi_lt_iff hρ_pos] at ht_b
          have hi := ht_b (π.symm i)
          rw [dist_pi_lt_iff hρ_pos] at hi
          have heq_d : coeReal n (xDamp (x₀ ∘ π) lam) (π.symm i) μ =
              coeReal n (xDamp x₀ lam) i μ := by
            by_cases hμ : μ = 0 <;> simp [coeReal, xDamp, hμ]
          simpa [q, heq_d] using hi μ
        · exact permutedExtendedTube_perm_invariant n π⁻¹ ht_pet
      exact ⟨⟨⟨q, hq_cont⟩, hq_0, hq_1⟩, hq_mem⟩
    let V : Set (Fin n → Fin 4 → ℂ) := W_cfg ∩ permutedExtendedTube n
    have hUρ_sub_V : U_ρ ⊆ V := fun w ⟨hw_b, hw_p⟩ => by
      refine ⟨?_, hw_p⟩
      rcases Set.mem_iUnion₂.mp hw_b with ⟨lam, hlam, hwb⟩
      exact Set.mem_iUnion₂.mpr ⟨lam, hlam,
        Metric.ball_subset_ball (min_le_left _ _ |>.trans hρ₀_le) hwb⟩
    have hV_open : IsOpen V :=
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball).inter (isOpen_permutedExtendedTube n)
    let C : Set (Fin n → Fin 4 → ℂ) := connectedComponentIn V (coeReal n (xDamp x₀ 0))
    have hC_open : IsOpen C := hV_open.connectedComponentIn
    have hC_pre : IsPreconnected C := isPreconnected_connectedComponentIn
    have hC_sub_V : C ⊆ V := connectedComponentIn_subset V _
    have hB0_sub_C : Metric.ball (coeReal n (xDamp x₀ 0)) ρ₀ ⊆ C :=
      (convex_ball (coeReal n (xDamp x₀ 0)) ρ₀).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hρ₀_pos) hB0_sub
    have hz_mem_C : z ∈ C := by
      rcases hjoin.mono hUρ_sub_V with ⟨q₀, hq₀_mem⟩
      have hrange : Set.range q₀ ⊆ C :=
        (isConnected_range q₀.continuous).isPreconnected.subset_connectedComponentIn
          ⟨1, q₀.target⟩ (Set.range_subset_iff.mpr hq₀_mem)
      exact hrange ⟨0, q₀.source⟩
    have heq_C : Set.EqOn G_cfg f C := differentiableOn_eqOn_of_isPreconnected
      hC_open hC_pre (hG_diff.mono (fun _ hw => (hC_sub_V hw).1))
      (hf.mono (fun _ hw => (hC_sub_V hw).2)) Metric.isOpen_ball hB0_sub_C
      ⟨coeReal n (xDamp x₀ 0), Metric.mem_ball_self hρ₀_pos⟩ hG_B0
    exact heq_C hz_mem_C

def BoxCfg {n : ℕ} (w : Fin n → Fin 4 → ℂ) (ρ : ℝ) : Set (Fin n → Fin 4 → ℂ) :=
  { z | ∀ i μ, |(z i μ - w i μ).re| < ρ ∧ |(z i μ - w i μ).im| < ρ }

lemma isOpen_BoxCfg {n : ℕ} (w : Fin n → Fin 4 → ℂ) (ρ : ℝ) :
    IsOpen (BoxCfg w ρ) := by
  have hset : BoxCfg w ρ =
      ⋂ i : Fin n, ⋂ μ : Fin 4,
        ((fun z : Fin n → Fin 4 → ℂ => |(z i μ - w i μ).re|) ⁻¹' Set.Iio ρ ∩
          (fun z : Fin n → Fin 4 → ℂ => |(z i μ - w i μ).im|) ⁻¹' Set.Iio ρ) := by
    ext z
    simp [BoxCfg]
  rw [hset]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun μ => IsOpen.inter ?_ ?_
  · refine isOpen_Iio.preimage (Continuous.abs (Complex.continuous_re.comp ?_))
    have hi : Continuous (fun z : Fin n → Fin 4 → ℂ => z i) := continuous_apply i
    exact ((continuous_apply μ).comp hi).sub continuous_const
  · refine isOpen_Iio.preimage (Continuous.abs (Complex.continuous_im.comp ?_))
    have hi : Continuous (fun z : Fin n → Fin 4 → ℂ => z i) := continuous_apply i
    exact ((continuous_apply μ).comp hi).sub continuous_const

lemma convex_BoxCfg {n : ℕ} (w : Fin n → Fin 4 → ℂ) (ρ : ℝ) :
    Convex ℝ (BoxCfg w ρ) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab i μ
  have hre_eq : ((a • z₁ + b • z₂) i μ - w i μ).re =
      a * (z₁ i μ - w i μ).re + b * (z₂ i μ - w i μ).re := by
    calc ((a • z₁ + b • z₂) i μ - w i μ).re
        = a * (z₁ i μ).re + b * (z₂ i μ).re - (a + b) * (w i μ).re := by
          simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.sub_re,
            Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          rw [hab, one_mul]
      _ = a * (z₁ i μ - w i μ).re + b * (z₂ i μ - w i μ).re := by
          simp only [Complex.sub_re]; ring
  have him_eq : ((a • z₁ + b • z₂) i μ - w i μ).im =
      a * (z₁ i μ - w i μ).im + b * (z₂ i μ - w i μ).im := by
    calc ((a • z₁ + b • z₂) i μ - w i μ).im
        = a * (z₁ i μ).im + b * (z₂ i μ).im - (a + b) * (w i μ).im := by
          simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.sub_im,
            Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          rw [hab, one_mul]
      _ = a * (z₁ i μ - w i μ).im + b * (z₂ i μ - w i μ).im := by
          simp only [Complex.sub_im]; ring
  have hlin : ∀ u v : ℝ, |u| < ρ → |v| < ρ → |a * u + b * v| < ρ := fun u v hu hv => by
    have htr : |a * u + b * v| ≤ a * |u| + b * |v| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    refine htr.trans_lt ?_
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith only [hab, ha0]
      subst ha0; subst hb1; simpa using hv
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      calc a * |u| + b * |v| < a * ρ + b * ρ :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha_pos)
              (mul_le_mul_of_nonneg_left hv.le hb)
        _ = ρ := by rw [← add_mul, hab, one_mul]
  exact ⟨hre_eq ▸ hlin _ _ (hz₁ i μ).1 (hz₂ i μ).1,
    him_eq ▸ hlin _ _ (hz₁ i μ).2 (hz₂ i μ).2⟩

lemma mem_BoxCfg_self {n : ℕ} (w : Fin n → Fin 4 → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    w ∈ BoxCfg w ρ := fun _ _ => by
  simp [hρ]

lemma BoxCfg_subset_ball {n : ℕ} (w : Fin n → Fin 4 → ℂ) {r : ℝ} (hr : 0 < r) :
    BoxCfg w (r / 2) ⊆ Metric.ball w r := fun z hz => by
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  rw [dist_pi_lt_iff hr]
  intro μ
  rw [Complex.dist_eq]
  have h1 : ‖z i μ - w i μ‖ ≤ |(z i μ - w i μ).re| + |(z i μ - w i μ).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  linarith only [h1, (hz i μ).1, (hz i μ).2]

lemma isConnected_union_iUnion_of_inter {α : Type*} [TopologicalSpace α]
    {ι : Type*} [Nonempty ι] {D : Set α} {B : ι → Set α}
    (hD : IsConnected D) (hB : ∀ i, IsPreconnected (B i))
    (hinter : ∀ i, (D ∩ B i).Nonempty) :
    IsConnected (D ∪ ⋃ i, B i) := by
  refine ⟨hD.nonempty.mono Set.subset_union_left, ?_⟩
  have heq : D ∪ ⋃ i, B i = ⋃₀ Set.range (fun i => D ∪ B i) := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact ⟨D ∪ B i₀, ⟨i₀, rfl⟩, Or.inl hx⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact ⟨D ∪ B i, ⟨i, rfl⟩, Or.inr hi⟩
    · rintro ⟨_, ⟨i, rfl⟩, (hx | hx)⟩
      · exact Or.inl hx
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hx⟩)
  rw [heq]
  obtain ⟨d₀, hd₀⟩ := hD.nonempty
  refine isPreconnected_sUnion d₀ _ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact Or.inl hd₀
  · rintro _ ⟨i, rfl⟩
    obtain ⟨d, hdD, hdB⟩ := hinter i
    exact hD.isPreconnected.union d hdD hdB (hB i)

lemma totallySpacelike_perm {n : ℕ} {x : Fin n → Fin 4 → ℝ}
    (hx : x ∈ totallySpacelike n) (π : Equiv.Perm (Fin n)) :
    (x ∘ π) ∈ totallySpacelike n := fun i j hij =>
  hx (π i) (π j) (π.injective.ne hij)

lemma glue_boxes_holomorphic {n : ℕ} {P : Type*} [Nonempty P]
    (B : P → Set (Fin n → Fin 4 → ℂ))
    (hB_open : ∀ p, IsOpen (B p))
    (hB_pre : ∀ p, IsPreconnected (B p))
    (hB_pre_inter : ∀ p₁ p₂, IsPreconnected (B p₁ ∩ B p₂))
    (hB_inter : ∀ p₁ p₂, (B p₁ ∩ B p₂).Nonempty →
      ((B p₁ ∩ B p₂) ∩ permutedExtendedTube n).Nonempty)
    (hB_pet : ∀ p, (permutedExtendedTube n ∩ B p).Nonempty)
    (hext : ∀ p (f : (Fin n → Fin 4 → ℂ) → ℂ),
      DifferentiableOn ℂ f (permutedExtendedTube n) →
      ∃ g : (Fin n → Fin 4 → ℂ) → ℂ,
        DifferentiableOn ℂ g (B p) ∧ Set.EqOn g f (B p ∩ permutedExtendedTube n)) :
    IsHolomorphicExtensionDomain (permutedExtendedTube n)
      (permutedExtendedTube n ∪ ⋃ p : P, B p) := by
  have hΩ_open : IsOpen (permutedExtendedTube n ∪ ⋃ p : P, B p) :=
    (isOpen_permutedExtendedTube n).union (isOpen_iUnion hB_open)
  have hΩ_conn : IsConnected (permutedExtendedTube n ∪ ⋃ p : P, B p) :=
    isConnected_union_iUnion_of_inter (isConnected_permutedExtendedTube n) hB_pre hB_pet
  refine ⟨hΩ_open, hΩ_conn, Set.subset_union_left, fun f hf => ?_⟩
  let hg := fun p : P => hext p f hf
  let g : P → (Fin n → Fin 4 → ℂ) → ℂ := fun p => (hg p).choose
  have hg_diff : ∀ p : P, DifferentiableOn ℂ (g p) (B p) := fun p => (hg p).choose_spec.1
  have hg_eq : ∀ p : P, Set.EqOn (g p) f (B p ∩ permutedExtendedTube n) :=
    fun p => (hg p).choose_spec.2
  have h_ov : ∀ p₁ p₂ : P, ∀ z ∈ B p₁ ∩ B p₂, g p₁ z = g p₂ z := fun p₁ p₂ z hz => by
    let S : Set (Fin n → Fin 4 → ℂ) := B p₁ ∩ B p₂
    have hS_open : IsOpen S := (hB_open p₁).inter (hB_open p₂)
    have hD_ne : (S ∩ permutedExtendedTube n).Nonempty := hB_inter p₁ p₂ ⟨z, hz⟩
    have h_sub1 : S ∩ permutedExtendedTube n ⊆ B p₁ ∩ permutedExtendedTube n :=
      fun _ hw => ⟨hw.1.1, hw.2⟩
    have h_sub2 : S ∩ permutedExtendedTube n ⊆ B p₂ ∩ permutedExtendedTube n :=
      fun _ hw => ⟨hw.1.2, hw.2⟩
    have h_eq1 : Set.EqOn (g p₁) f (S ∩ permutedExtendedTube n) := (hg_eq p₁).mono h_sub1
    have h_eq2 : Set.EqOn (g p₂) f (S ∩ permutedExtendedTube n) := (hg_eq p₂).mono h_sub2
    exact holomorphicExtension_unique hS_open (hB_pre_inter p₁ p₂)
      (hS_open.inter (isOpen_permutedExtendedTube n)) hD_ne Set.inter_subset_left
      ((hg_diff p₁).mono Set.inter_subset_left) ((hg_diff p₂).mono Set.inter_subset_right)
      h_eq1 h_eq2 hz
  classical
  let G : (Fin n → Fin 4 → ℂ) → ℂ := fun z =>
    if z ∈ permutedExtendedTube n then f z
    else if h : ∃ p : P, z ∈ B p then g h.choose z else 0
  refine ⟨G, fun z hz => ?_, fun z hz => by dsimp [G]; rw [ite_eq_left hz]⟩
  by_cases hz_pet : z ∈ permutedExtendedTube n
  · have hG_nhd : G =ᶠ[𝓝 z] f :=
      Filter.eventually_of_mem ((isOpen_permutedExtendedTube n).mem_nhds hz_pet) fun v hv => by
        dsimp [G]; rw [ite_eq_left hv]
    have hf_at : DifferentiableAt ℂ f z :=
      hf.differentiableAt ((isOpen_permutedExtendedTube n).mem_nhds hz_pet)
    exact (hf_at.congr_of_eventuallyEq hG_nhd).differentiableWithinAt
  · have hz_U : z ∈ ⋃ p : P, B p := hz.resolve_left hz_pet
    obtain ⟨p₀, hzp₀⟩ := Set.mem_iUnion.mp hz_U
    have hG_nhd : G =ᶠ[𝓝 z] g p₀ :=
      Filter.eventually_of_mem ((hB_open p₀).mem_nhds hzp₀) fun v hv => by
        by_cases hv_pet : v ∈ permutedExtendedTube n
        · dsimp [G]; rw [ite_eq_left hv_pet]; exact (hg_eq p₀ ⟨hv, hv_pet⟩).symm
        · have hv_ex : ∃ p : P, v ∈ B p := ⟨p₀, hv⟩
          dsimp [G]; rw [ite_eq_right hv_pet, dite_eq_left hv_ex]
          exact h_ov hv_ex.choose p₀ v ⟨hv_ex.choose_spec, hv⟩
    have hg_at : DifferentiableAt ℂ (g p₀) z :=
      (hg_diff p₀).differentiableAt ((hB_open p₀).mem_nhds hzp₀)
    exact (hg_at.congr_of_eventuallyEq hG_nhd).differentiableWithinAt

noncomputable def localBallRadius {n : ℕ} (hn : 1 < n)
    (x : { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n }) : ℝ :=
  (exists_local_spacelike_ball_extension hn x.2).choose

lemma localBallRadius_spec {n : ℕ} (hn : 1 < n)
    (x : { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n }) :
    0 < localBallRadius hn x ∧
      Metric.ball (coeReal n x.1) (localBallRadius hn x) ⊆ pairwiseCutDomain n ∧
      ∀ f : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ f (permutedExtendedTube n) →
        ∃ G : (Fin n → Fin 4 → ℂ) → ℂ,
          DifferentiableOn ℂ G (Metric.ball (coeReal n x.1) (localBallRadius hn x)) ∧
          Set.EqOn G f
            (Metric.ball (coeReal n x.1) (localBallRadius hn x) ∩ permutedExtendedTube n) :=
  (exists_local_spacelike_ball_extension hn x.2).choose_spec

noncomputable def symBallRadius {n : ℕ} (hn : 1 < n)
    (x : { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n }) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun σ : Equiv.Perm (Fin n) =>
      localBallRadius hn ⟨x.1 ∘ ⇑σ, totallySpacelike_perm x.2 σ⟩)

lemma symBallRadius_pos {n : ℕ} (hn : 1 < n)
    (x : { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n }) :
    0 < symBallRadius hn x := by
  dsimp [symBallRadius]
  rw [Finset.lt_inf'_iff]
  exact fun σ _ => (localBallRadius_spec hn ⟨x.1 ∘ ⇑σ, totallySpacelike_perm x.2 σ⟩).1

lemma symBallRadius_le {n : ℕ} (hn : 1 < n)
    (x : { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n }) :
    symBallRadius hn x ≤ localBallRadius hn x :=
  Finset.inf'_le
    (fun σ : Equiv.Perm (Fin n) =>
      localBallRadius hn ⟨x.1 ∘ ⇑σ, totallySpacelike_perm x.2 σ⟩)
    (Finset.mem_univ (1 : Equiv.Perm (Fin n)))

lemma symBallRadius_perm {n : ℕ} (hn : 1 < n)
    (x : { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n })
    (π : Equiv.Perm (Fin n)) :
    symBallRadius hn ⟨x.1 ∘ ⇑π, totallySpacelike_perm x.2 π⟩ = symBallRadius hn x := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun σ _ => ?_
    have heq :
        (⟨(x.1 ∘ ⇑π) ∘ ⇑(π⁻¹ * σ),
          totallySpacelike_perm (totallySpacelike_perm x.2 π) (π⁻¹ * σ)⟩ :
          { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n }) =
        ⟨x.1 ∘ ⇑σ, totallySpacelike_perm x.2 σ⟩ := by
      apply Subtype.ext; ext i μ
      simp [Function.comp_apply]
    have hle := Finset.inf'_le
      (fun τ : Equiv.Perm (Fin n) =>
        localBallRadius hn
          ⟨(x.1 ∘ ⇑π) ∘ ⇑τ, totallySpacelike_perm (totallySpacelike_perm x.2 π) τ⟩)
      (Finset.mem_univ (π⁻¹ * σ))
    rw [heq] at hle
    exact hle
  · refine Finset.le_inf' _ _ fun σ _ => ?_
    have heq :
        (⟨x.1 ∘ ⇑(π * σ), totallySpacelike_perm x.2 (π * σ)⟩ :
          { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n }) =
        ⟨(x.1 ∘ ⇑π) ∘ ⇑σ,
          totallySpacelike_perm (totallySpacelike_perm x.2 π) σ⟩ := by
      apply Subtype.ext; ext i μ
      simp [Function.comp_apply]
    have hle := Finset.inf'_le
      (fun τ : Equiv.Perm (Fin n) =>
        localBallRadius hn ⟨x.1 ∘ ⇑τ, totallySpacelike_perm x.2 τ⟩)
      (Finset.mem_univ (π * σ))
    rw [heq] at hle
    exact hle

lemma spacelike_witness_mem (n : ℕ) :
    (fun (i : Fin n) (μ : Fin 4) => if μ = 1 then (i.val : ℝ) else 0) ∈ totallySpacelike n := by
  intro i j hij
  have hne : (i.val : ℝ) ≠ (j.val : ℝ) := by exact_mod_cast Fin.val_ne_of_ne hij
  change minkowskiInner ((fun k μ => if μ = 1 then (k.val : ℝ) else 0) i -
    (fun k μ => if μ = 1 then (k.val : ℝ) else 0) j)
    ((fun k μ => if μ = 1 then (k.val : ℝ) else 0) i -
    (fun k μ => if μ = 1 then (k.val : ℝ) else 0) j) < 0
  rw [minkowskiInner_explicit]
  simp only [Pi.sub_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, sub_self]
  have hpos : 0 < ((i.val : ℝ) - (j.val : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith only [hpos]

lemma box_inter_nonempty_pet {n : ℕ} (hn : 0 < n)
    {w₁ w₂ : Fin n → Fin 4 → ℂ} {ρ₁ ρ₂ : ℝ}
    (hw₁ : ∀ i j μ, (w₁ i μ).im = (w₁ j μ).im)
    (hw₂ : ∀ i j μ, (w₂ i μ).im = (w₂ j μ).im)
    (hne : (BoxCfg w₁ ρ₁ ∩ BoxCfg w₂ ρ₂).Nonempty) :
    ((BoxCfg w₁ ρ₁ ∩ BoxCfg w₂ ρ₂) ∩ permutedExtendedTube n).Nonempty := by
  obtain ⟨z, hz1, hz2⟩ := hne
  let i₀ : Fin n := ⟨0, hn⟩
  let zr : Fin n → Fin 4 → ℂ := fun i μ =>
    ((z i μ).re : ℂ) + Complex.I * ((z i₀ μ).im : ℂ)
  have hzr_box : ∀ w : Fin n → Fin 4 → ℂ, ∀ ρ : ℝ,
      (∀ i j μ, (w i μ).im = (w j μ).im) → z ∈ BoxCfg w ρ → zr ∈ BoxCfg w ρ :=
    fun w ρ hwim hz i μ => by
      have hre : (zr i μ - w i μ).re = (z i μ - w i μ).re := by
        simp [zr]
      have him : (zr i μ - w i μ).im = (z i₀ μ - w i₀ μ).im := by
        simp [zr, hwim i i₀ μ]
      rw [hre, him]
      exact ⟨(hz i μ).1, (hz i₀ μ).2⟩
  have hzr_in : zr ∈ BoxCfg w₁ ρ₁ ∩ BoxCfg w₂ ρ₂ :=
    ⟨hzr_box w₁ ρ₁ hw₁ hz1, hzr_box w₂ ρ₂ hw₂ hz2⟩
  have hzr_cl : zr ∈ closure (permutedExtendedTube n) :=
    mem_closure_permutedExtendedTube_of_im_const fun i j μ => by simp [zr]
  exact mem_closure_iff_nhds.mp hzr_cl (BoxCfg w₁ ρ₁ ∩ BoxCfg w₂ ρ₂)
    (((isOpen_BoxCfg w₁ ρ₁).inter (isOpen_BoxCfg w₂ ρ₂)).mem_nhds hzr_in)

lemma box_shift_sub_ball {n : ℕ} (x : Fin n → Fin 4 → ℝ) (c : Fin 4 → ℂ)
    {r_sym r_raw : ℝ} (hpos : 0 < r_sym) (hle : r_sym ≤ r_raw)
    {z : Fin n → Fin 4 → ℂ} (hz : z ∈ BoxCfg (fun i => coeReal n x i + c) (r_sym / 2)) :
    (fun i => z i - c) ∈ Metric.ball (coeReal n x) r_raw := by
  have hz_box : (fun i => z i - c) ∈ BoxCfg (coeReal n x) (r_sym / 2) := by
    intro i μ
    have hi := hz i μ
    have heq : (z i μ - c μ) - coeReal n x i μ = z i μ - (coeReal n x i + c) μ := by
      simp only [Pi.add_apply]; ring
    simpa [heq] using hi
  exact Metric.ball_subset_ball hle (BoxCfg_subset_ball (coeReal n x) hpos hz_box)

lemma box_local_ext {n : ℕ} (hn : 1 < n)
    (x : { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n }) (c : Fin 4 → ℂ)
    (f : (Fin n → Fin 4 → ℂ) → ℂ) (hf : DifferentiableOn ℂ f (permutedExtendedTube n)) :
    ∃ g : (Fin n → Fin 4 → ℂ) → ℂ,
      DifferentiableOn ℂ g (BoxCfg (fun i => coeReal n x.1 i + c) (symBallRadius hn x / 2)) ∧
      Set.EqOn g f
        (BoxCfg (fun i => coeReal n x.1 i + c) (symBallRadius hn x / 2) ∩
          permutedExtendedTube n) := by
  have hf_shift : DifferentiableOn ℂ (fun u : Fin n → Fin 4 → ℂ => f (fun i => u i + c))
      (permutedExtendedTube n) := by
    refine hf.comp ?_ (fun u hu => permutedExtendedTube_add_const n c hu)
    exact Differentiable.differentiableOn
      (differentiable_pi.mpr fun i => (differentiable_apply i).add (differentiable_const c))
  obtain ⟨G₀, hG₀_diff, hG₀_eq⟩ :=
    (localBallRadius_spec hn x).2.2 (fun u => f (fun i => u i + c)) hf_shift
  refine ⟨fun z => G₀ (fun i => z i - c), ?_, ?_⟩
  · refine hG₀_diff.comp ?_
      (fun z hz => box_shift_sub_ball x.1 c (symBallRadius_pos hn x) (symBallRadius_le hn x) hz)
    exact Differentiable.differentiableOn
      (differentiable_pi.mpr fun i => (differentiable_apply i).sub (differentiable_const c))
  · intro z hz
    have hz_shift : (fun i => z i - c) ∈
        Metric.ball (coeReal n x.1) (localBallRadius hn x) ∩ permutedExtendedTube n := by
      refine ⟨box_shift_sub_ball x.1 c (symBallRadius_pos hn x) (symBallRadius_le hn x) hz.1, ?_⟩
      have hz' := permutedExtendedTube_add_const n (-c) hz.2
      simpa [sub_eq_add_neg] using hz'
    have h1 := hG₀_eq hz_shift
    simpa [sub_add_cancel] using h1

private lemma track2A_of_ge_two {n : ℕ} (hn : 1 < n) :
    Target_Track2A_UnivalentSpacelikeDomain n := by
  let TS := { x : Fin n → Fin 4 → ℝ // x ∈ totallySpacelike n }
  let P := TS × (Fin 4 → ℂ)
  let w : P → Fin n → Fin 4 → ℂ := fun p i => coeReal n p.1.1 i + p.2
  let B : P → Set (Fin n → Fin 4 → ℂ) := fun p => BoxCfg (w p) (symBallRadius hn p.1 / 2)
  have hB_open : ∀ p : P, IsOpen (B p) := fun p => isOpen_BoxCfg (w p) (symBallRadius hn p.1 / 2)
  have hB_pre : ∀ p : P, IsPreconnected (B p) := fun p =>
    (convex_BoxCfg (w p) (symBallRadius hn p.1 / 2)).isPreconnected
  have hB_pre_inter : ∀ p₁ p₂ : P, IsPreconnected (B p₁ ∩ B p₂) := fun p₁ p₂ =>
    ((convex_BoxCfg (w p₁) (symBallRadius hn p₁.1 / 2)).inter
      (convex_BoxCfg (w p₂) (symBallRadius hn p₂.1 / 2))).isPreconnected
  have hw_im : ∀ p : P, ∀ i j : Fin n, ∀ μ : Fin 4, (w p i μ).im = (w p j μ).im :=
    fun p i j μ => by simp [w, coeReal]
  have hB_cut : ∀ p : P, B p ⊆ pairwiseCutDomain n := fun p z hz => by
    have hz1 : (fun i => z i - p.2) ∈ pairwiseCutDomain n :=
      (localBallRadius_spec hn p.1).2.1
        (box_shift_sub_ball p.1.1 p.2 (symBallRadius_pos hn p.1) (symBallRadius_le hn p.1) hz)
    have hz2 := pairwiseCutDomain_add_const n p.2 hz1
    simpa [sub_add_cancel] using hz2
  have hB_inter : ∀ p₁ p₂ : P, (B p₁ ∩ B p₂).Nonempty →
      ((B p₁ ∩ B p₂) ∩ permutedExtendedTube n).Nonempty := fun p₁ p₂ hne =>
    box_inter_nonempty_pet (by omega) (hw_im p₁) (hw_im p₂) hne
  have hB_pet : ∀ p : P, (permutedExtendedTube n ∩ B p).Nonempty := fun p => by
    have hw : w p ∈ B p := mem_BoxCfg_self (w p) (half_pos (symBallRadius_pos hn p.1))
    obtain ⟨z, hzB, hzpet⟩ := hB_inter p p ⟨w p, hw, hw⟩
    exact ⟨z, hzpet, hzB.1⟩
  let ts0 : TS := ⟨_, spacelike_witness_mem n⟩
  have : Nonempty P := ⟨⟨ts0, 0⟩⟩
  let Ω : Set (Fin n → Fin 4 → ℂ) := permutedExtendedTube n ∪ ⋃ p : P, B p
  have hΩ_hol : IsHolomorphicExtensionDomain (permutedExtendedTube n) Ω :=
    glue_boxes_holomorphic B hB_open hB_pre hB_pre_inter hB_inter hB_pet
      (fun p f hf => box_local_ext hn p.1 p.2 f hf)
  have hΩ_cut : Ω ⊆ pairwiseCutDomain n :=
    Set.union_subset (permutedExtendedTube_subset_pairwiseCutDomain n) (Set.iUnion_subset hB_cut)
  have hΩ_an : IsAnalyticExtensionDomain (permutedExtendedTube n) Ω :=
    (isAnalyticExtensionDomain_iff_isHolomorphicExtensionDomain
      (isOpen_permutedExtendedTube n)).mpr hΩ_hol
  have hΩ_ts : coeReal n '' totallySpacelike n ⊆ Ω := by
    rintro z ⟨x, hx, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨(⟨x, hx⟩, 0), ?_⟩)
    have hweq : w (⟨x, hx⟩, 0) = coeReal n x := by
      ext i μ; simp [w]
    rw [← hweq]
    exact mem_BoxCfg_self (w (⟨x, hx⟩, 0)) (half_pos (symBallRadius_pos hn ⟨x, hx⟩))
  have hΩ_perm : ∀ (π : Equiv.Perm (Fin n)), ∀ z ∈ Ω, (z ∘ π) ∈ Ω := by
    intro π z hz
    rcases hz with hz | hz
    · exact Or.inl (permutedExtendedTube_perm_invariant n π hz)
    · obtain ⟨p, hzp⟩ := Set.mem_iUnion.mp hz
      refine Or.inr (Set.mem_iUnion.mpr ⟨(⟨p.1.1 ∘ π, totallySpacelike_perm p.1.2 π⟩, p.2), ?_⟩)
      intro i μ
      rw [symBallRadius_perm hn p.1 π]
      have heq : (z ∘ π) i μ - w (⟨p.1.1 ∘ π, totallySpacelike_perm p.1.2 π⟩, p.2) i μ =
          z (π i) μ - w p (π i) μ := by
        simp [w, coeReal, Function.comp_apply]
      rw [heq]
      exact hzp (π i) μ
  have hΩ_add : ∀ (c : Fin 4 → ℂ), ∀ z ∈ Ω, (fun i => z i + c) ∈ Ω := by
    intro c z hz
    rcases hz with hz | hz
    · exact Or.inl (permutedExtendedTube_add_const n c hz)
    · obtain ⟨p, hzp⟩ := Set.mem_iUnion.mp hz
      refine Or.inr (Set.mem_iUnion.mpr ⟨(p.1, p.2 + c), ?_⟩)
      intro i μ
      have heq : (fun i => z i + c) i μ - w (p.1, p.2 + c) i μ = z i μ - w p i μ := by
        dsimp [w]; ring
      rw [heq]
      exact hzp i μ
  exact ⟨Ω, hΩ_hol, hΩ_an, hΩ_cut, hΩ_ts, hΩ_perm, hΩ_add⟩

theorem track2_generalNSpacelike : Target_Track2_GeneralNSpacelike := by
  intro n
  by_cases hn : n ≤ 1
  · have hA : Target_Track2A_UnivalentSpacelikeDomain n := track2A_of_le_one hn
    exact ⟨hA, track2B_of_track2A hA⟩
  · have hn' : 1 < n := Nat.lt_of_not_ge hn
    have hA : Target_Track2A_UnivalentSpacelikeDomain n := track2A_of_ge_two hn'
    exact ⟨hA, track2B_of_track2A hA⟩

end

end QFT
