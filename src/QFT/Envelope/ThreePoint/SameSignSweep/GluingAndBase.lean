import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars

noncomputable section

namespace QFT

open Complex Real Set Metric Filter Topology

lemma isHolomorphicExtensionDomainC_of_base_subset {m : ℕ} {D A B : Set (Fin m → ℂ)}
    (hD_open : IsOpen D) (hD_ne : D.Nonempty) (hDA : IsHolomorphicExtensionDomainC D A)
    (hDB : IsHolomorphicExtensionDomainC D B) (hAB : A ⊆ B) :
    IsHolomorphicExtensionDomainC A B := by
  refine ⟨hDB.1, hDB.2.1, hAB, fun f hf => ?_⟩
  obtain ⟨F, hF_diff, hF_eq⟩ := hDB.2.2.2 f (hf.mono hDA.2.2.1)
  refine ⟨F, hF_diff, ?_⟩
  exact holomorphicExtensionC_unique hDA.1 hDA.2.1.isPreconnected hD_open hD_ne hDA.2.2.1
    (hF_diff.mono hAB) hf hF_eq (fun _ _ => rfl)

lemma isConnected_iUnion_of_base {α : Type*} [TopologicalSpace α] {D : Set α}
    {S : ℕ → Set α} (hD_ne : D.Nonempty) (hS_conn : ∀ n : ℕ, IsConnected (S n))
    (hD_sub : ∀ n : ℕ, D ⊆ S n) : IsConnected (⋃ n : ℕ, S n) := by
  obtain ⟨x₀, hx₀⟩ := hD_ne
  refine ⟨⟨x₀, mem_iUnion.mpr ⟨0, hD_sub 0 hx₀⟩⟩, ?_⟩
  exact isPreconnected_iUnion ⟨x₀, mem_iInter.mpr fun n => hD_sub n hx₀⟩
    (fun n => (hS_conn n).isPreconnected)

lemma sq_identity_triple_pi (p q : ℝ) :
    (1 - p ^ 2) * (1 - q ^ 2) - (1 - p ^ 2 - q ^ 2) * (p + q) ^ 2 =
      (1 - p ^ 2 - p * q - q ^ 2) ^ 2 := by
  ring

lemma sqrt_strict_ineq_of_vieta_cube {a b c R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R)
    (haR : a < R) (hbR : b < R) (hRc : R < c)
    (hprod : a * b * c < (R - a) * (R - b) * (c - R)) :
    Real.sqrt a + Real.sqrt b < Real.sqrt c := by
  set p := Real.sqrt (a / R)
  set q := Real.sqrt (b / R)
  set s := Real.sqrt (c / R)
  have hp0 : 0 < p := Real.sqrt_pos.mpr (div_pos ha hR)
  have hq0 : 0 < q := Real.sqrt_pos.mpr (div_pos hb hR)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (div_pos (lt_trans hR hRc) hR)
  have hp2 : p ^ 2 = a / R := Real.sq_sqrt (div_pos ha hR).le
  have hq2 : q ^ 2 = b / R := Real.sq_sqrt (div_pos hb hR).le
  have hs2 : s ^ 2 = c / R := Real.sq_sqrt (div_pos (lt_trans hR hRc) hR).le
  have hp_lt1 : p ^ 2 < 1 := by rw [hp2, div_lt_one hR]; exact haR
  have hq_lt1 : q ^ 2 < 1 := by rw [hq2, div_lt_one hR]; exact hbR
  have ha_eq : a = R * p ^ 2 := by rw [hp2]; field_simp
  have hb_eq : b = R * q ^ 2 := by rw [hq2]; field_simp
  have hc_eq : c = R * s ^ 2 := by rw [hs2]; field_simp
  have hscaled : p ^ 2 * q ^ 2 * s ^ 2 < (1 - p ^ 2) * (1 - q ^ 2) * (s ^ 2 - 1) := by
    have hR3 : 0 < R ^ 3 := pow_pos hR 3
    have hmul :
        R ^ 3 * (p ^ 2 * q ^ 2 * s ^ 2) <
          R ^ 3 * ((1 - p ^ 2) * (1 - q ^ 2) * (s ^ 2 - 1)) := by
      have hl : R ^ 3 * (p ^ 2 * q ^ 2 * s ^ 2) = a * b * c := by
        rw [ha_eq, hb_eq, hc_eq]; ring
      have hr : R ^ 3 * ((1 - p ^ 2) * (1 - q ^ 2) * (s ^ 2 - 1)) =
          (R - a) * (R - b) * (c - R) := by
        rw [ha_eq, hb_eq, hc_eq]; ring
      rw [hl, hr]; exact hprod
    exact lt_of_mul_lt_mul_left hmul hR3.le
  have hrearr : (1 - p ^ 2) * (1 - q ^ 2) < (1 - p ^ 2 - q ^ 2) * s ^ 2 := by nlinarith
  have hden_pos : 0 < 1 - p ^ 2 - q ^ 2 := by
    have hpos12 : 0 < (1 - p ^ 2) * (1 - q ^ 2) := mul_pos (sub_pos.mpr hp_lt1) (sub_pos.mpr hq_lt1)
    nlinarith
  have hs_gt_pq2 : (1 - p ^ 2 - q ^ 2) * (p + q) ^ 2 < (1 - p ^ 2 - q ^ 2) * s ^ 2 := by
    have hid := sq_identity_triple_pi p q
    have hsq0 : 0 ≤ (1 - p ^ 2 - p * q - q ^ 2) ^ 2 := sq_nonneg _
    linarith
  have hs_gt_pq_sq : (p + q) ^ 2 < s ^ 2 := lt_of_mul_lt_mul_left hs_gt_pq2 hden_pos.le
  have hpq_lt_s : p + q < s := by
    nlinarith [sq_nonneg (s - (p + q)), add_pos hp0 hq0]
  have hmulR : Real.sqrt R * (p + q) < Real.sqrt R * s :=
    mul_lt_mul_of_pos_left hpq_lt_s (Real.sqrt_pos.mpr hR)
  have hpa : Real.sqrt R * p = Real.sqrt a := by
    rw [← Real.sqrt_mul hR.le]; congr 1; field_simp
  have hqb : Real.sqrt R * q = Real.sqrt b := by
    rw [← Real.sqrt_mul hR.le]; congr 1; field_simp
  have hsc : Real.sqrt R * s = Real.sqrt c := by
    rw [← Real.sqrt_mul hR.le]; congr 1; field_simp
  linarith

def O_ppp_KW58 : Set (Fin 3 → ℂ) :=
  {W ∈ kw58ExplicitSet3 | ∀ k : Fin 3, (W k).im < 0}

def O_mmm_KW58 : Set (Fin 3 → ℂ) :=
  {W ∈ kw58ExplicitSet3 | ∀ k : Fin 3, 0 < (W k).im}

def m5SameSignExtDomain3 : Set (Fin 3 → ℂ) :=
  m5D1Domain3 ∪ O_ppp_KW58 ∪ O_mmm_KW58

lemma isOpen_O_ppp_KW58 : IsOpen O_ppp_KW58 := by
  rw [show O_ppp_KW58 =
      kw58ExplicitSet3 ∩ ⋂ k : Fin 3, {W : Fin 3 → ℂ | (W k).im < 0} by
    ext W; simp [O_ppp_KW58]]
  exact isOpen_kw58ExplicitSet3.inter (isOpen_iInter_of_finite fun k =>
    isOpen_lt (Complex.continuous_im.comp (continuous_apply k)) continuous_const)

lemma isOpen_O_mmm_KW58 : IsOpen O_mmm_KW58 := by
  rw [show O_mmm_KW58 =
      kw58ExplicitSet3 ∩ ⋂ k : Fin 3, {W : Fin 3 → ℂ | 0 < (W k).im} by
    ext W; simp [O_mmm_KW58]]
  exact isOpen_kw58ExplicitSet3.inter (isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply k)))

lemma isOpen_m5SameSignExtDomain3 : IsOpen m5SameSignExtDomain3 :=
  (isOpen_m5D1Domain3.union isOpen_O_ppp_KW58).union isOpen_O_mmm_KW58

lemma m5D1Domain3_subset_m5SameSignExtDomain3 : m5D1Domain3 ⊆ m5SameSignExtDomain3 :=
  fun _ h => Or.inl (Or.inl h)

lemma O_ppp_KW58_subset_kw58ExplicitSet3 : O_ppp_KW58 ⊆ kw58ExplicitSet3 :=
  fun _ h => h.1

lemma O_mmm_KW58_subset_kw58ExplicitSet3 : O_mmm_KW58 ⊆ kw58ExplicitSet3 :=
  fun _ h => h.1

lemma m5D1Domain3_subset_kw58ExplicitSet3 : m5D1Domain3 ⊆ kw58ExplicitSet3 := by
  rw [kw58ExplicitSet3_eq_kw58Domain3]
  exact m5D1Domain3_subset_kw58Domain3

lemma m5SameSignExtDomain3_subset_kw58ExplicitSet3 :
    m5SameSignExtDomain3 ⊆ kw58ExplicitSet3 := by
  rintro W ((h | h) | h)
  · exact m5D1Domain3_subset_kw58ExplicitSet3 h
  · exact h.1
  · exact h.1

lemma m5SameSignExtDomain3_subset_invariantCutDomain3 :
    m5SameSignExtDomain3 ⊆ invariantCutDomain3 := by
  rintro W ((h | h) | h)
  · exact m5D1Domain3_subset_invariantCutDomain3 h
  · exact h.1.1
  · exact h.1.1

lemma conjInv3_involutive (W : Fin 3 → ℂ) : conjInv3 (conjInv3 W) = W := by
  ext k; simp [conjInv3]

lemma O_mmm_KW58_eq_conjInv3_image : O_mmm_KW58 = conjInv3 '' O_ppp_KW58 := by
  ext W
  constructor
  · rintro ⟨hW, him⟩
    refine ⟨conjInv3 W, ⟨kw58ExplicitSet3_conj_invariant hW, fun k => ?_⟩, conjInv3_involutive W⟩
    simpa [conjInv3] using him k
  · rintro ⟨V, ⟨hV, him⟩, rfl⟩
    refine ⟨kw58ExplicitSet3_conj_invariant hV, fun k => ?_⟩
    simpa [conjInv3] using him k

lemma disjoint_O_ppp_KW58_conjInv3_image : Disjoint O_ppp_KW58 (conjInv3 '' O_ppp_KW58) := by
  rw [← O_mmm_KW58_eq_conjInv3_image, Set.disjoint_left]
  intro W h1 h2
  linarith [h1.2 0, h2.2 0]

lemma O_ppp_KW58_perm_invariant (σ : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ O_ppp_KW58) : permInv3 σ W ∈ O_ppp_KW58 :=
  ⟨kw58ExplicitSet3_perm_invariant σ hW.1, fun _ => hW.2 _⟩

lemma O_mmm_KW58_perm_invariant (σ : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ O_mmm_KW58) : permInv3 σ W ∈ O_mmm_KW58 :=
  ⟨kw58ExplicitSet3_perm_invariant σ hW.1, fun _ => hW.2 _⟩

lemma m5SameSignExtDomain3_perm_invariant (σ : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ m5SameSignExtDomain3) : permInv3 σ W ∈ m5SameSignExtDomain3 := by
  rcases hW with (h | h) | h
  · exact Or.inl (Or.inl (m5D1Domain3_perm_invariant σ h))
  · exact Or.inl (Or.inr (O_ppp_KW58_perm_invariant σ h))
  · exact Or.inr (O_mmm_KW58_perm_invariant σ h)

lemma m5SameSignExtDomain3_conj_invariant {W : Fin 3 → ℂ}
    (hW : W ∈ m5SameSignExtDomain3) : conjInv3 W ∈ m5SameSignExtDomain3 := by
  rcases hW with (h | h) | h
  · exact Or.inl (Or.inl (m5D1Domain3_conj_invariant h))
  · refine Or.inr ⟨kw58ExplicitSet3_conj_invariant h.1, fun k => ?_⟩
    simpa [conjInv3] using h.2 k
  · refine Or.inl (Or.inr ⟨kw58ExplicitSet3_conj_invariant h.1, fun k => ?_⟩)
    simpa [conjInv3] using h.2 k

lemma m5SameSignExtDomain3_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ}
    (hW : W ∈ m5SameSignExtDomain3) : (fun k => (c : ℂ) * W k) ∈ m5SameSignExtDomain3 := by
  rcases hW with (h | h) | h
  · exact Or.inl (Or.inl (m5D1Domain3_scale_invariant hc h))
  · refine Or.inl (Or.inr ⟨kw58ExplicitSet3_scale_invariant hc h.1, fun k => ?_⟩)
    simpa [Complex.mul_im] using mul_neg_of_pos_of_neg hc (h.2 k)
  · refine Or.inr ⟨kw58ExplicitSet3_scale_invariant hc h.1, fun k => ?_⟩
    simpa [Complex.mul_im] using mul_pos hc (h.2 k)

def pppStripBase3 : Set (Fin 3 → ℝ) :=
  {θ | ∀ k : Fin 3, θ k ∈ Ioo 0 Real.pi}

lemma pppStripBase3_subset_logStripBase3 : pppStripBase3 ⊆ logStripBase3 := by
  intro θ hθ k
  exact abs_lt.mpr ⟨by linarith [(hθ k).1, Real.pi_pos], (hθ k).2⟩

lemma isOpen_pppStripBase3 : IsOpen pppStripBase3 := by
  have heq : pppStripBase3 = ⋂ k : Fin 3, {θ : Fin 3 → ℝ | θ k ∈ Ioo 0 Real.pi} := by
    ext θ; simp [pppStripBase3]
  rw [heq]
  exact isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (continuous_apply k)

def U_ppp_log : Set (Fin 3 → ℂ) :=
  {Z ∈ TubeDomain pppStripBase3 | invExpMap3 Z ∈ kw58ExplicitSet3}

lemma isOpen_U_ppp_log : IsOpen U_ppp_log := by
  refine (isOpen_pppStripBase3.preimage ?_).inter (isOpen_kw58ExplicitSet3.preimage ?_)
  · exact continuous_pi fun k => Complex.continuous_im.comp (continuous_apply k)
  · exact continuous_pi fun k =>
      (Complex.continuous_exp.comp (continuous_apply k)).neg

lemma invariantCutDomain3_of_all_im_neg {W : Fin 3 → ℂ} (hneg : ∀ k : Fin 3, (W k).im < 0) :
    W ∈ invariantCutDomain3 := fun k hmem => by
  have him : (W k).im = 0 := hmem.1
  linarith [hneg k]

lemma mem_kw58ExplicitSet3_of_all_im_neg {W : Fin 3 → ℂ} (hcut : W ∈ invariantCutDomain3)
    (hneg : ∀ k : Fin 3, (W k).im < 0)
    (hplus : ∀ R : ℝ, 0 < R → (kw58SumLog R W).im = 2 * Real.pi → (kw58SumLog R W).re < 0) :
    W ∈ kw58ExplicitSet3 := by
  refine ⟨hcut, hplus, fun R hR _ => ?_, fun R hR _ => ?_, fun R hR _ => ?_,
    fun R hR _ => ?_, fun R hR _ => ?_, fun R hR _ => ?_, fun R hR _ => ?_⟩
  · exfalso
    have hnot : ¬∀ k : Fin 3, 0 < (W k).im := fun h => by linarith [h 0, hneg 0]
    linarith [kw58SumLog_im_gt_neg_two_pi_of_not_all_im_pos hcut hnot hR]
  · exfalso
    have hnot : ¬((W 0).im < 0 ∧ (W 1).im < 0 ∧ 0 < (W 2).im) := fun h => by
      linarith [h.2.2, hneg 2]
    linarith [kw58MixedSumLog_im_lt_two_pi_of_not_octant 0 1 2 hcut hnot hR]
  · exfalso
    have hnot : ¬(0 < (W 0).im ∧ 0 < (W 1).im ∧ (W 2).im < 0) := fun h => by
      linarith [h.1, hneg 0]
    linarith [kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 0 1 2 hcut hnot hR]
  · exfalso
    have hnot : ¬((W 1).im < 0 ∧ (W 2).im < 0 ∧ 0 < (W 0).im) := fun h => by
      linarith [h.2.2, hneg 0]
    linarith [kw58MixedSumLog_im_lt_two_pi_of_not_octant 1 2 0 hcut hnot hR]
  · exfalso
    have hnot : ¬(0 < (W 1).im ∧ 0 < (W 2).im ∧ (W 0).im < 0) := fun h => by
      linarith [h.1, hneg 1]
    linarith [kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 1 2 0 hcut hnot hR]
  · exfalso
    have hnot : ¬((W 2).im < 0 ∧ (W 0).im < 0 ∧ 0 < (W 1).im) := fun h => by
      linarith [h.2.2, hneg 1]
    linarith [kw58MixedSumLog_im_lt_two_pi_of_not_octant 2 0 1 hcut hnot hR]
  · exfalso
    have hnot : ¬(0 < (W 2).im ∧ 0 < (W 0).im ∧ (W 1).im < 0) := fun h => by
      linarith [h.1, hneg 2]
    linarith [kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 2 0 1 hcut hnot hR]

lemma complex_im_eq_norm_mul_sin_arg (z : ℂ) (hz : z ≠ 0) : z.im = ‖z‖ * Real.sin z.arg := by
  rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

lemma complex_re_eq_norm_mul_cos_arg (z : ℂ) (hz : z ≠ 0) : z.re = ‖z‖ * Real.cos z.arg := by
  rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

lemma arg_mem_Ioo_zero_pi_of_im_pos {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Ioo 0 Real.pi := by
  have hnz : z ≠ 0 := fun h => by simp [h] at hz
  have h1 : 0 ≤ z.arg := by
    by_contra hlt
    push Not at hlt
    have : z.im < 0 := Complex.arg_neg_iff.mp hlt
    linarith
  have h0 : z.arg ≠ 0 := by
    intro h
    have him := complex_im_eq_norm_mul_sin_arg z hnz
    rw [h, Real.sin_zero, mul_zero] at him
    linarith
  have hpi : z.arg ≠ Real.pi := by
    intro h
    have him := complex_im_eq_norm_mul_sin_arg z hnz
    rw [h, Real.sin_pi, mul_zero] at him
    linarith
  exact ⟨lt_of_le_of_ne h1 h0.symm, lt_of_le_of_ne (Complex.arg_le_pi z) hpi⟩

lemma slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ Complex.slitPlane :=
  Or.inr hz.ne'

lemma arg_lt_of_im_pos_of_sin_sub_pos {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im)
    (hcross : 0 < (z₁ * starRingEnd ℂ z₂).im) : z₂.arg < z₁.arg := by
  have ha₁ := arg_mem_Ioo_zero_pi_of_im_pos hz₁
  have ha₂ := arg_mem_Ioo_zero_pi_of_im_pos hz₂
  have hnz₁ : z₁ ≠ 0 := fun h => by simp [h] at hz₁
  have hnz₂ : z₂ ≠ 0 := fun h => by simp [h] at hz₂
  have hmul : (z₁ * starRingEnd ℂ z₂).im =
      ‖z₁‖ * ‖z₂‖ * Real.sin (z₁.arg - z₂.arg) := by
    calc (z₁ * starRingEnd ℂ z₂).im
        = z₁.im * z₂.re - z₁.re * z₂.im := by
          simp [Complex.mul_im]; ring
      _ = (‖z₁‖ * Real.sin z₁.arg) * (‖z₂‖ * Real.cos z₂.arg) -
            (‖z₁‖ * Real.cos z₁.arg) * (‖z₂‖ * Real.sin z₂.arg) := by
          rw [← complex_im_eq_norm_mul_sin_arg z₁ hnz₁,
              ← complex_im_eq_norm_mul_sin_arg z₂ hnz₂,
              ← complex_re_eq_norm_mul_cos_arg z₁ hnz₁,
              ← complex_re_eq_norm_mul_cos_arg z₂ hnz₂]
      _ = ‖z₁‖ * ‖z₂‖ * (Real.sin z₁.arg * Real.cos z₂.arg -
            Real.cos z₁.arg * Real.sin z₂.arg) := by ring
      _ = ‖z₁‖ * ‖z₂‖ * Real.sin (z₁.arg - z₂.arg) := by
          rw [Real.sin_sub]
  rw [hmul] at hcross
  have hsin : 0 < Real.sin (z₁.arg - z₂.arg) :=
    pos_of_mul_pos_right hcross (mul_nonneg (norm_nonneg z₁) (norm_nonneg z₂))
  by_contra hle
  push Not at hle
  have hd_mem : z₂.arg - z₁.arg ∈ Icc 0 Real.pi := ⟨sub_nonneg.mpr hle, by linarith [ha₁.1, ha₂.2]⟩
  have hsin_nonneg : 0 ≤ Real.sin (z₂.arg - z₁.arg) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd_mem.1 hd_mem.2
  have hneg : Real.sin (z₂.arg - z₁.arg) = -Real.sin (z₁.arg - z₂.arg) := by
    rw [← Real.sin_neg]; ring_nf
  linarith

lemma kw58SumLog_im_strictMono {W : Fin 3 → ℂ} (hneg : ∀ k : Fin 3, (W k).im < 0) :
    StrictMono (fun R : ℝ => (kw58SumLog R W).im) := by
  intro R₁ R₂ hlt
  simp only [kw58SumLog_im]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => ?_
  have hz₁ : 0 < ((R₁ : ℂ) - W k).im := by simp; linarith [hneg k]
  have hz₂ : 0 < ((R₂ : ℂ) - W k).im := by simp; linarith [hneg k]
  have hcross : 0 < (((R₁ : ℂ) - W k) * starRingEnd ℂ ((R₂ : ℂ) - W k)).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hneg k]
  linarith [arg_lt_of_im_pos_of_sin_sub_pos hz₁ hz₂ hcross]

lemma neg_arg_sum_gt_two_pi_of_kw58SumLog_im_eq {W : Fin 3 → ℂ}
    (hneg : ∀ k : Fin 3, (W k).im < 0) {R : ℝ}
    (him : (kw58SumLog R W).im = 2 * Real.pi) :
    2 * Real.pi < ∑ k : Fin 3, (-W k).arg := by
  rw [kw58SumLog_im] at him
  have hpos : ∀ k : Fin 3, 0 < ((R : ℂ) - W k).arg := fun k => by
    have him' : 0 < ((R : ℂ) - W k).im := by simp; linarith [hneg k]
    exact (arg_mem_Ioo_zero_pi_of_im_pos him').1
  have hsum_pos : 0 < ∑ k : Fin 3, ((R : ℂ) - W k).arg :=
    Finset.sum_pos (fun k _ => hpos k) Finset.univ_nonempty
  simp only [Finset.sum_sub_distrib] at him
  linarith

lemma invExpMap3_mem_U_ppp_log_iff {Z : Fin 3 → ℂ}
    (hZ : Z ∈ TubeDomain pppStripBase3) :
    Z ∈ U_ppp_log ↔
      (∑ k : Fin 3, (Z k).im ≤ 2 * Real.pi) ∨
        ∃ R : ℝ, 0 < R ∧ (kw58SumLog R (invExpMap3 Z)).im = 2 * Real.pi ∧
          (kw58SumLog R (invExpMap3 Z)).re < 0 := by
  have hstrip : Z ∈ TubeDomain logStripBase3 := pppStripBase3_subset_logStripBase3 hZ
  have him_neg : ∀ k : Fin 3, (invExpMap3 Z k).im < 0 := fun k =>
    (invExpMap3_im_neg_iff hstrip k).mpr (hZ k).1
  have hcut : invExpMap3 Z ∈ invariantCutDomain3 := invExpMap3_mem_invariantCutDomain3 hstrip
  constructor
  · intro hU
    rcases le_or_gt (∑ k : Fin 3, (Z k).im) (2 * Real.pi) with hle | hgt
    · exact Or.inl hle
    · right
      obtain ⟨R, ⟨hR, him⟩, _⟩ :=
        existsUnique_kw58SumLog_im_eq_two_pi hstrip (fun k => (hZ k).1) hgt
      exact ⟨R, hR, him, hU.2.2.1 R hR him⟩
  · intro hdisj
    refine ⟨hZ, mem_kw58ExplicitSet3_of_all_im_neg hcut him_neg fun R hR him => ?_⟩
    rcases hdisj with hle | ⟨R', hR', him', hre'⟩
    · exfalso
      linarith [kw58SumLog_im_lt_two_pi_of_sum_le hstrip (fun k => (hZ k).1) hle hR]
    · rcases le_or_gt (∑ k : Fin 3, (Z k).im) (2 * Real.pi) with hle | hgt
      · exfalso
        linarith [kw58SumLog_im_lt_two_pi_of_sum_le hstrip (fun k => (hZ k).1) hle hR]
      · obtain ⟨R₀, _, huniq⟩ :=
          existsUnique_kw58SumLog_im_eq_two_pi hstrip (fun k => (hZ k).1) hgt
        have hEq1 : R = R₀ := huniq R ⟨hR, him⟩
        have hEq2 : R' = R₀ := huniq R' ⟨hR', him'⟩
        rw [hEq1, ← hEq2]
        exact hre'

lemma invExpMap3_U_ppp_log_eq_O_ppp_KW58 : invExpMap3 '' U_ppp_log = O_ppp_KW58 := by
  ext W
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    have hstrip : Z ∈ TubeDomain logStripBase3 := pppStripBase3_subset_logStripBase3 hZ.1
    exact ⟨hZ.2, fun k => (invExpMap3_im_neg_iff hstrip k).mpr (hZ.1 k).1⟩
  · rintro ⟨hW_kw, him_neg⟩
    refine ⟨invLogMap3 W, ⟨fun k => ?_, ?_⟩, invExpMap3_invLogMap3 hW_kw.1⟩
    · have hstrip : invLogMap3 W ∈ TubeDomain logStripBase3 := by
        intro j
        have him_w : 0 < (-W j).im := by simpa using him_neg j
        have hlog : invLogMap3 W j = Complex.log (-W j) := by
          simp [invLogMap3]
        dsimp [TubeDomain, logStripBase3]
        rw [hlog, Complex.log_im]
        have ha := arg_mem_Ioo_zero_pi_of_im_pos him_w
        exact abs_lt.mpr ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
      have him_pos : 0 < (invLogMap3 W k).im :=
        (invExpMap3_im_neg_iff hstrip k).mp (by rw [invExpMap3_invLogMap3 hW_kw.1]; exact him_neg k)
      exact ⟨him_pos, (abs_lt.mp (hstrip k)).2⟩
    · rw [invExpMap3_invLogMap3 hW_kw.1]; exact hW_kw

def kw58SumLogExistsProp (W : Fin 3 → ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ (kw58SumLog R W).im = 2 * Real.pi

def R_star_W (W : Fin 3 → ℂ) : ℝ := by
  classical
  exact if h : kw58SumLogExistsProp W then Classical.choose h else 1

def R_star (Z : Fin 3 → ℂ) : ℝ :=
  R_star_W (invExpMap3 Z)

def F_KW58_W (W : Fin 3 → ℂ) : ℝ :=
  (kw58SumLog (R_star_W W) W).re

def F_KW58 (Z : Fin 3 → ℂ) : ℝ :=
  F_KW58_W (invExpMap3 Z)

lemma existsUnique_kw58SumLog_im_eq_two_pi_W {W : Fin 3 → ℂ}
    (hneg : ∀ k : Fin 3, (W k).im < 0) (hgt : 2 * Real.pi < ∑ k : Fin 3, (-W k).arg) :
    ∃! R : ℝ, 0 < R ∧ (kw58SumLog R W).im = 2 * Real.pi := by
  have hcut : W ∈ invariantCutDomain3 := invariantCutDomain3_of_all_im_neg hneg
  set Z := invLogMap3 W
  have hZ_log : Z ∈ TubeDomain logStripBase3 := by
    intro k
    have him : 0 < (-W k).im := by simpa using hneg k
    have ha := arg_mem_Ioo_zero_pi_of_im_pos him
    have hlog : Z k = Complex.log (-W k) := by simp [Z, invLogMap3]
    dsimp [TubeDomain, logStripBase3]
    rw [hlog, Complex.log_im]
    exact abs_lt.mpr ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
  have hZ_pos : ∀ k : Fin 3, 0 < (Z k).im := fun k =>
    (invExpMap3_im_neg_iff hZ_log k).mp (by rw [invExpMap3_invLogMap3 hcut]; exact hneg k)
  have hZ_gt : 2 * Real.pi < ∑ k : Fin 3, (Z k).im := by
    have harg : ∀ k : Fin 3, (Z k).im = (-W k).arg := fun k => by
      have := neg_invExpMap3_arg hZ_log k
      rw [invExpMap3_invLogMap3 hcut] at this
      exact this.symm
    simpa [harg] using hgt
  have hu := existsUnique_kw58SumLog_im_eq_two_pi hZ_log hZ_pos hZ_gt
  simpa [Z, invExpMap3_invLogMap3 hcut] using hu

lemma R_star_W_spec {W : Fin 3 → ℂ} (hneg : ∀ k : Fin 3, (W k).im < 0)
    (hgt : 2 * Real.pi < ∑ k : Fin 3, (-W k).arg) :
    0 < R_star_W W ∧ (kw58SumLog (R_star_W W) W).im = 2 * Real.pi := by
  classical
  obtain ⟨R, hR, _⟩ := existsUnique_kw58SumLog_im_eq_two_pi_W hneg hgt
  have hex : kw58SumLogExistsProp W := ⟨R, hR⟩
  simpa [R_star_W, dite_eq_left hex] using Classical.choose_spec hex

lemma R_star_W_unique {W : Fin 3 → ℂ} (hneg : ∀ k : Fin 3, (W k).im < 0) {R : ℝ}
    (hR : 0 < R) (him : (kw58SumLog R W).im = 2 * Real.pi) : R_star_W W = R := by
  have hgt := neg_arg_sum_gt_two_pi_of_kw58SumLog_im_eq hneg him
  obtain ⟨_, _, huniq⟩ := existsUnique_kw58SumLog_im_eq_two_pi_W hneg hgt
  have hsp := R_star_W_spec hneg hgt
  exact (huniq (R_star_W W) hsp).trans (huniq R ⟨hR, him⟩).symm

lemma F_KW58_W_lt_zero_iff {W : Fin 3 → ℂ} (hneg : ∀ k : Fin 3, (W k).im < 0)
    (hgt : 2 * Real.pi < ∑ k : Fin 3, (-W k).arg) :
    W ∈ O_ppp_KW58 ↔ F_KW58_W W < 0 := by
  have hcut : W ∈ invariantCutDomain3 := invariantCutDomain3_of_all_im_neg hneg
  have hsp := R_star_W_spec hneg hgt
  constructor
  · intro hW
    exact hW.1.2.1 (R_star_W W) hsp.1 hsp.2
  · intro hF
    refine ⟨mem_kw58ExplicitSet3_of_all_im_neg hcut hneg fun R hR him => ?_, hneg⟩
    rw [← R_star_W_unique hneg hR him]
    exact hF

lemma F_KW58_lt_zero_iff {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain pppStripBase3)
    (hgt : 2 * Real.pi < ∑ k : Fin 3, (Z k).im) :
    Z ∈ U_ppp_log ↔ F_KW58 Z < 0 := by
  have hstrip : Z ∈ TubeDomain logStripBase3 := pppStripBase3_subset_logStripBase3 hZ
  have hneg : ∀ k : Fin 3, (invExpMap3 Z k).im < 0 := fun k =>
    (invExpMap3_im_neg_iff hstrip k).mpr (hZ k).1
  have hgtW : 2 * Real.pi < ∑ k : Fin 3, (-invExpMap3 Z k).arg := by
    simpa [neg_invExpMap3_arg hstrip] using hgt
  have hiff := F_KW58_W_lt_zero_iff hneg hgtW
  constructor
  · intro hU
    exact hiff.mp ⟨hU.2, hneg⟩
  · intro hF
    exact ⟨hZ, (hiff.mpr hF).1⟩

def rotShift3 (α : ℝ) (W : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k => Complex.exp (-(α : ℂ) * Complex.I) * W k

def leftShiftAll3 (r : ℝ) (W : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k => W k - (r : ℂ)

def invShiftAll3 (t : ℝ) (W : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k => W k / (1 - (t : ℂ) * W k)

def phiShift3 (α r t : ℝ) (W : Fin 3 → ℂ) : Fin 3 → ℂ :=
  rotShift3 α (leftShiftAll3 r (invShiftAll3 t W))

def invPhiShift3 (α r t : ℝ) (W : Fin 3 → ℂ) : Fin 3 → ℂ :=
  fun k =>
    let u := Complex.exp ((α : ℂ) * Complex.I) * W k + (r : ℂ)
    u / (1 + (t : ℂ) * u)

lemma leftShiftAll3_im_neg {r : ℝ} {W : Fin 3 → ℂ} (hneg : ∀ k : Fin 3, (W k).im < 0) :
    ∀ k : Fin 3, (leftShiftAll3 r W k).im < 0 := fun k => by
  simp [leftShiftAll3, hneg k]

lemma invShiftAll3_denom_ne_zero {t : ℝ} {w : ℂ} (hw : w.im < 0) :
    1 - (t : ℂ) * w ≠ 0 := by
  intro h
  have him : (1 - (t : ℂ) * w).im = 0 := by rw [h]; simp
  simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, zero_sub] at him
  have hmul : t * w.im = 0 := by linarith
  rcases mul_eq_zero.mp hmul with ht0 | hw0
  · rw [ht0] at h; norm_num at h
  · linarith

lemma invShiftAll3_im_neg {t : ℝ} {W : Fin 3 → ℂ} (hneg : ∀ k : Fin 3, (W k).im < 0) :
    ∀ k : Fin 3, (invShiftAll3 t W k).im < 0 := fun k => by
  have hd := invShiftAll3_denom_ne_zero (t := t) (hneg k)
  have hdiv : (W k / (1 - (t : ℂ) * W k)).im =
      (W k * starRingEnd ℂ (1 - (t : ℂ) * W k)).im / Complex.normSq (1 - (t : ℂ) * W k) := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      div_eq_mul_inv]
  simp only [invShiftAll3]
  rw [hdiv]
  have hnum : (W k * starRingEnd ℂ (1 - (t : ℂ) * W k)).im = (W k).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    ring
  rw [hnum]
  exact div_neg_of_neg_of_pos (hneg k) (Complex.normSq_pos.mpr hd)

lemma invShiftAll3_comp (t₁ t₂ : ℝ) {W : Fin 3 → ℂ}
    (h1 : ∀ k : Fin 3, 1 - (t₁ : ℂ) * W k ≠ 0)
    (h2 : ∀ k : Fin 3, 1 - ((t₁ + t₂ : ℝ) : ℂ) * W k ≠ 0) :
    invShiftAll3 t₂ (invShiftAll3 t₁ W) = invShiftAll3 (t₁ + t₂) W := by
  ext k
  simp only [invShiftAll3]
  have hk1 := h1 k
  have hk1' : 1 - W k * (t₁ : ℂ) ≠ 0 := by rw [mul_comm]; exact hk1
  have hk2 := h2 k
  have hk2' : 1 - W k * (t₁ : ℂ) - W k * (t₂ : ℂ) ≠ 0 := by
    convert hk2 using 1; push_cast; ring
  have hk3 : 1 - (t₂ : ℂ) * (W k / (1 - (t₁ : ℂ) * W k)) =
      (1 - ((t₁ + t₂ : ℝ) : ℂ) * W k) / (1 - (t₁ : ℂ) * W k) := by
    push_cast; field_simp [hk1, hk1']; ring
  rw [hk3, div_div_eq_mul_div, div_mul_cancel₀ _ hk1]

lemma leftShiftAll3_comp (r₁ r₂ : ℝ) (W : Fin 3 → ℂ) :
    leftShiftAll3 r₂ (leftShiftAll3 r₁ W) = leftShiftAll3 (r₁ + r₂) W := by
  ext k; simp [leftShiftAll3]; ring

lemma rotShift3_comp (α₁ α₂ : ℝ) (W : Fin 3 → ℂ) :
    rotShift3 α₂ (rotShift3 α₁ W) = rotShift3 (α₁ + α₂) W := by
  ext k
  simp only [rotShift3, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma invShiftAll3_maps_O_ppp_KW58 {t : ℝ} (ht : 0 ≤ t) {W : Fin 3 → ℂ}
    (hW : W ∈ O_ppp_KW58) : invShiftAll3 t W ∈ O_ppp_KW58 := by
  have hneg : ∀ k : Fin 3, (W k).im < 0 := hW.2
  have hneg' : ∀ k : Fin 3, (invShiftAll3 t W k).im < 0 := invShiftAll3_im_neg hneg
  have hcut' : invShiftAll3 t W ∈ invariantCutDomain3 := invariantCutDomain3_of_all_im_neg hneg'
  refine ⟨mem_kw58ExplicitSet3_of_all_im_neg hcut' hneg' fun R' hR' him' => ?_, hneg'⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have heq : invShiftAll3 0 W = W := by ext k; simp [invShiftAll3]
    rw [heq] at him' ⊢
    exact hW.1.2.1 R' hR' him'
  · have hden_pos : 0 < 1 + t * R' := by nlinarith
    set R : ℝ := R' / (1 + t * R')
    have hR : 0 < R := div_pos hR' hden_pos
    have hsub_pos : 0 < 1 - t * R := by
      have : 1 - t * R = 1 / (1 + t * R') := by
        dsimp [R]; field_simp; ring
      rw [this]
      exact one_div_pos.mpr hden_pos
    have hR_eq : R' = R / (1 - t * R) := by
      dsimp [R]; field_simp; ring
    have harg_eq : ∀ k : Fin 3,
        (-invShiftAll3 t W k).arg - ((R' : ℂ) - invShiftAll3 t W k).arg =
          (-W k).arg - ((R : ℂ) - W k).arg := by
      intro k
      have hd := invShiftAll3_denom_ne_zero (t := t) (hneg k)
      have ha1 : 0 < (-invShiftAll3 t W k).im := by simpa using hneg' k
      have hb1 : 0 < ((R' : ℂ) - invShiftAll3 t W k).im := by simpa using hneg' k
      have ha2 : 0 < (-W k).im := by simpa using hneg k
      have hb2 : 0 < ((R : ℂ) - W k).im := by simpa using hneg k
      have harg_div : ∀ {u v : ℂ}, 0 < u.im → 0 < v.im → u.arg - v.arg = (u / v).arg := by
        intro u v hu hv
        have hau := arg_mem_Ioo_zero_pi_of_im_pos hu
        have hav := arg_mem_Ioo_zero_pi_of_im_pos hv
        have hnz_u : u ≠ 0 := fun h => by simp [h] at hu
        have hnz_v : v ≠ 0 := fun h => by simp [h] at hv
        have hnorm_pos : 0 < ‖u‖ / ‖v‖ := div_pos (norm_pos_iff.mpr hnz_u) (norm_pos_iff.mpr hnz_v)
        have hrep : u / v = ((‖u‖ / ‖v‖ : ℝ) : ℂ) *
            Complex.exp (((u.arg - v.arg : ℝ) : ℂ) * Complex.I) := by
          have hu_eq := Complex.norm_mul_exp_arg_mul_I u
          have hv_eq := Complex.norm_mul_exp_arg_mul_I v
          conv_lhs => rw [← hu_eq, ← hv_eq]
          rw [mul_div_mul_comm, ← Complex.exp_sub]
          push_cast
          ring_nf
        rw [hrep, Complex.arg_real_mul _ hnorm_pos, Complex.arg_exp_mul_I]
        rw [(toIocMod_eq_self Real.two_pi_pos).mpr]
        exact ⟨by linarith [hau.1, hav.2], by linarith [hau.2, hav.1]⟩
      rw [harg_div ha1 hb1, harg_div ha2 hb2]
      have hquot : (-invShiftAll3 t W k) / ((R' : ℂ) - invShiftAll3 t W k) =
          ((1 - t * R : ℝ) : ℂ) * ((-W k) / ((R : ℂ) - W k)) := by
        have hc1 : ((1 - t * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsub_pos.ne'
        have hRw_ne : (R : ℂ) - W k ≠ 0 := fun h => by
          have : ((R : ℂ) - W k).im = 0 := by rw [h]; simp
          simp at this; linarith [hneg k]
        have hnum_eq : -invShiftAll3 t W k = (-W k) / (1 - (t : ℂ) * W k) := by
          simp [invShiftAll3, neg_div]
        have hden_eq : (R' : ℂ) - invShiftAll3 t W k =
            ((R : ℂ) - W k) / (((1 - t * R : ℝ) : ℂ) * (1 - (t : ℂ) * W k)) := by
          have hc1' : 1 - (t : ℂ) * (R : ℂ) ≠ 0 := by
            convert hc1 using 1; push_cast; rfl
          have hR'c : (R' : ℂ) = (R : ℂ) / ((1 - t * R : ℝ) : ℂ) := by
            rw [hR_eq]; push_cast; rfl
          simp only [invShiftAll3]
          rw [hR'c, div_sub_div _ _ hc1 hd]
          congr 1
          push_cast; ring
        have hd' : 1 - W k * (t : ℂ) ≠ 0 := by rw [mul_comm]; exact hd
        rw [hnum_eq, hden_eq]
        field_simp [hd, hd', hRw_ne, hc1]
      rw [hquot, Complex.arg_real_mul _ hsub_pos]
    have him : (kw58SumLog R W).im = 2 * Real.pi := by
      rw [kw58SumLog_im]
      rw [kw58SumLog_im] at him'
      simpa [harg_eq] using him'
    have hre_lt : (kw58SumLog R W).re < 0 := hW.1.2.1 R hR him
    have hre_eq : (kw58SumLog R' (invShiftAll3 t W)).re =
        (kw58SumLog R W).re + 3 * Real.log (1 - t * R) := by
      rw [kw58SumLog_re, kw58SumLog_re]
      have hterm : ∀ k : Fin 3,
          Real.log ‖invShiftAll3 t W k‖ - Real.log ‖(R' : ℂ) - invShiftAll3 t W k‖ =
            (Real.log ‖W k‖ - Real.log ‖(R : ℂ) - W k‖) + Real.log (1 - t * R) := by
        intro k
        have hd := invShiftAll3_denom_ne_zero (t := t) (hneg k)
        have hnz_w : W k ≠ 0 := fun h => by
          have := hneg k; rw [h] at this; simp at this
        have hnz_Rw : (R : ℂ) - W k ≠ 0 := fun h => by
          have : ((R : ℂ) - W k).im = 0 := by rw [h]; simp
          simp at this; linarith [hneg k]
        have hnorm1 : ‖invShiftAll3 t W k‖ = ‖W k‖ / ‖1 - (t : ℂ) * W k‖ := by
          dsimp [invShiftAll3]; rw [norm_div]
        have hnorm2 : ‖(R' : ℂ) - invShiftAll3 t W k‖ =
            ‖(R : ℂ) - W k‖ / ((1 - t * R) * ‖1 - (t : ℂ) * W k‖) := by
          have hc1 : (1 - (t : ℂ) * (R : ℂ)) ≠ 0 := by
            have : 1 - (t : ℂ) * (R : ℂ) = ((1 - t * R : ℝ) : ℂ) := by push_cast; rfl
            rw [this]
            exact Complex.ofReal_ne_zero.mpr hsub_pos.ne'
          have hc1' : (1 - (R : ℂ) * (t : ℂ)) ≠ 0 := by rw [mul_comm]; exact hc1
          have heq : (R' : ℂ) - invShiftAll3 t W k =
              ((R : ℂ) - W k) / (((1 - t * R : ℝ) : ℂ) * (1 - (t : ℂ) * W k)) := by
            simp only [invShiftAll3]
            rw [hR_eq]
            push_cast
            field_simp [hc1, hc1', hd]
            ring
          rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsub_pos.le]
        rw [hnorm1, hnorm2, Real.log_div (norm_ne_zero_iff.mpr hnz_w) (norm_ne_zero_iff.mpr hd),
          Real.log_div (norm_ne_zero_iff.mpr hnz_Rw)
            (mul_ne_zero hsub_pos.ne' (norm_ne_zero_iff.mpr hd)),
          Real.log_mul hsub_pos.ne' (norm_ne_zero_iff.mpr hd)]
        ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      norm_num
    have hlog_neg : Real.log (1 - t * R) < 0 := by
      refine Real.log_neg hsub_pos ?_
      have : 0 < t * R := mul_pos ht_pos hR
      linarith
    rw [hre_eq]
    linarith

lemma sum_inv_neg_mul_conj_sum_inv_im_neg {W : Fin 3 → ℂ} (hneg : ∀ k : Fin 3, (W k).im < 0)
    {R : ℝ} (hR : 0 < R) (him : (kw58SumLog R W).im = 2 * Real.pi) :
    ((∑ k : Fin 3, (-W k)⁻¹) * starRingEnd ℂ (∑ k : Fin 3, ((R : ℂ) - W k)⁻¹)).im < 0 := by
  let c : Fin 3 → ℂ := fun k => (-W k) / ((R : ℂ) - W k)
  have hc_im : ∀ k : Fin 3, 0 < (c k).im := fun k => by
    have hnz : (R : ℂ) - W k ≠ 0 := fun h => by
      have : ((R : ℂ) - W k).im = 0 := by rw [h]; simp
      simp at this; linarith [hneg k]
    have hdiv : (c k).im =
        ((-W k) * starRingEnd ℂ ((R : ℂ) - W k)).im / Complex.normSq ((R : ℂ) - W k) := by
      dsimp [c]
      rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        div_eq_mul_inv]
    rw [hdiv]
    have hnum : 0 < ((-W k) * starRingEnd ℂ ((R : ℂ) - W k)).im := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [hneg k]
    exact div_pos hnum (Complex.normSq_pos.mpr hnz)
  have hc_ne : ∀ k : Fin 3, c k ≠ 0 := fun k h => by
    have := hc_im k; rw [h] at this; simp at this
  have hprod_pos : ∏ k : Fin 3, c k = ((Real.exp (kw58SumLog R W).re : ℝ) : ℂ) := by
    have hexp : Complex.exp (kw58SumLog R W) = ∏ k : Fin 3, c k := by
      simp only [kw58SumLog, Complex.exp_sum, Complex.exp_sub]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hnw : -W k ≠ 0 := fun h => by
        have := hneg k; rw [neg_eq_zero.mp h] at this; simp at this
      have hRw : (R : ℂ) - W k ≠ 0 := fun h => by
        have : ((R : ℂ) - W k).im = 0 := by rw [h]; simp
        simp at this; linarith [hneg k]
      dsimp [c]
      rw [Complex.exp_log hnw, Complex.exp_log hRw]
    rw [← hexp]
    conv_lhs => rw [← Complex.re_add_im (kw58SumLog R W), him]
    rw [Complex.exp_add]
    rw [show (((2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      (2 * Real.pi : ℂ) * Complex.I by push_cast; rfl]
    rw [Complex.exp_two_pi_mul_I, mul_one]
    exact (Complex.ofReal_exp (kw58SumLog R W).re).symm
  let r : Fin 3 → ℝ := fun k => ‖c k‖
  let u : Fin 3 → ℂ := fun k => c k / (r k : ℂ)
  have hr_pos : ∀ k : Fin 3, 0 < r k := fun k => norm_pos_iff.mpr (hc_ne k)
  have hu_norm : ∀ k : Fin 3, ‖u k‖ = 1 := fun k => by
    simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr_pos k).le]
    exact div_self (hr_pos k).ne'
  have hu_im : ∀ k : Fin 3, 0 < (u k).im := fun k => by
    have heq : (u k).im = (c k).im * (r k)⁻¹ := by
      simp only [u, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
    rw [heq]
    exact mul_pos (hc_im k) (inv_pos.mpr (hr_pos k))
  have hu_re_lt : ∀ k : Fin 3, (u k).re < 1 := fun k => by
    have hsq : (u k).re ^ 2 + (u k).im ^ 2 = 1 := by
      have hn : Complex.normSq (u k) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hu_norm k]; norm_num
      simpa [Complex.normSq_apply, sq] using hn
    nlinarith [sq_pos_of_pos (hu_im k)]
  have hu_prod : u 0 * u 1 * u 2 = 1 := by
    have hnorm_prod : r 0 * r 1 * r 2 = Real.exp (kw58SumLog R W).re := by
      have h1 : ‖∏ k : Fin 3, c k‖ = ‖((Real.exp (kw58SumLog R W).re : ℝ) : ℂ)‖ := by
        rw [hprod_pos]
      rw [norm_prod, Fin.prod_univ_three, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      exact h1
    have h3 : (u 0 * u 1 * u 2) * ((r 0 * r 1 * r 2 : ℝ) : ℂ) = c 0 * c 1 * c 2 := by
      simp only [u]
      have h0 : (r 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos 0).ne'
      have h1 : (r 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos 1).ne'
      have h2 : (r 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos 2).ne'
      push_cast
      field_simp
    have hp3 : c 0 * c 1 * c 2 = ∏ k : Fin 3, c k := by rw [Fin.prod_univ_three]
    rw [hp3, hprod_pos, ← hnorm_prod] at h3
    have hnz : ((r 0 * r 1 * r 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos (hr_pos 0) (hr_pos 1)) (hr_pos 2)).ne'
    exact mul_right_cancel₀ hnz (by simpa using h3)
  have hu_conj : ∀ k : Fin 3, starRingEnd ℂ (u k) = (u k)⁻¹ := fun k => by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu_norm k]
    simp
  have hu01 : (u 0 * u 1).im = -(u 2).im := by
    have h : u 0 * u 1 = starRingEnd ℂ (u 2) := by
      rw [hu_conj 2]
      exact eq_inv_of_mul_eq_one_left hu_prod
    rw [h, Complex.conj_im]
  have hu12 : (u 1 * u 2).im = -(u 0).im := by
    have h : u 1 * u 2 = starRingEnd ℂ (u 0) := by
      rw [hu_conj 0]
      apply eq_inv_of_mul_eq_one_left
      calc (u 1 * u 2) * u 0 = u 0 * u 1 * u 2 := by ring
        _ = 1 := hu_prod
    rw [h, Complex.conj_im]
  have hu20 : (u 2 * u 0).im = -(u 1).im := by
    have h : u 2 * u 0 = starRingEnd ℂ (u 1) := by
      rw [hu_conj 1]
      apply eq_inv_of_mul_eq_one_left
      calc (u 2 * u 0) * u 1 = u 0 * u 1 * u 2 := by ring
        _ = 1 := hu_prod
    rw [h, Complex.conj_im]
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hc_A : ∀ k : Fin 3, (-W k)⁻¹ = ((c k)⁻¹ - 1) / (R : ℂ) := fun k => by
    have hRw : (R : ℂ) - W k ≠ 0 := fun h => by
      have : ((R : ℂ) - W k).im = 0 := by rw [h]; simp
      simp at this; linarith [hneg k]
    have hnw : -W k ≠ 0 := fun h => by
      have := hneg k; rw [neg_eq_zero.mp h] at this; simp at this
    have hwk : W k ≠ 0 := fun h => by
      have := hneg k; rw [h] at this; simp at this
    dsimp [c]
    rw [inv_div]
    field_simp [hnw, hR0, hwk]
    ring
  have hc_B : ∀ k : Fin 3, ((R : ℂ) - W k)⁻¹ = (1 - c k) / (R : ℂ) := fun k => by
    have hRw : (R : ℂ) - W k ≠ 0 := fun h => by
      have : ((R : ℂ) - W k).im = 0 := by rw [h]; simp
      simp at this; linarith [hneg k]
    dsimp [c]
    field_simp [hRw, hR0]
    ring
  let S : ℂ := ∑ k : Fin 3, c k
  let T : ℂ := ∑ k : Fin 3, (c k)⁻¹
  have hA_eq : (∑ k : Fin 3, (-W k)⁻¹) = (T - 3) / (R : ℂ) := by
    simp only [hc_A, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    norm_num [T]
  have hB_eq : (∑ k : Fin 3, ((R : ℂ) - W k)⁻¹) = (3 - S) / (R : ℂ) := by
    simp only [hc_B, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    norm_num [S]
  have hAB_eq : ((∑ k : Fin 3, (-W k)⁻¹) * starRingEnd ℂ (∑ k : Fin 3, ((R : ℂ) - W k)⁻¹)).im =
      ((T - 3) * (3 - starRingEnd ℂ S)).im / R ^ 2 := by
    rw [hA_eq, hB_eq, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq]
    have hr2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hr2, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv, map_sub, map_ofNat]
  rw [hAB_eq]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hR)
  have hexp_im : ((T - 3) * (3 - starRingEnd ℂ S)).im =
      3 * T.im - 3 * S.im - (T * starRingEnd ℂ S).im := by
    have heq : (T - 3) * (3 - starRingEnd ℂ S) =
        3 * T + 3 * starRingEnd ℂ S - T * starRingEnd ℂ S - 9 := by
      ring
    rw [heq]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, sub_zero]
    ring
  rw [hexp_im]
  have hc_ru : ∀ k : Fin 3, c k = (r k : ℂ) * u k := fun k => by
    dsimp [u]
    have hk : (r k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos k).ne'
    field_simp
  have hc_inv_ru : ∀ k : Fin 3, (c k)⁻¹ = (((r k)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (u k) := fun k => by
    rw [hc_ru k, mul_inv, Complex.ofReal_inv, hu_conj k, mul_comm]
  have hc_conj_ru : ∀ k : Fin 3,
      starRingEnd ℂ (c k) = (r k : ℂ) * starRingEnd ℂ (u k) := fun k => by
    rw [hc_ru k, map_mul, Complex.conj_ofReal]
  have hS_im : S.im = ∑ k : Fin 3, r k * (u k).im := by
    simp only [S, Complex.im_sum, hc_ru, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
  have hT_im : T.im = -∑ k : Fin 3, (r k)⁻¹ * (u k).im := by
    simp only [T, Complex.im_sum, hc_inv_ru, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.conj_im, mul_neg, Finset.sum_neg_distrib]
  have hTS_im : -(T * starRingEnd ℂ S).im =
      ∑ j : Fin 3, ∑ k : Fin 3, (r k / r j) * (u j * u k).im := by
    have hprod : T * starRingEnd ℂ S =
        ∑ j : Fin 3, ∑ k : Fin 3, ((r k / r j : ℝ) : ℂ) * starRingEnd ℂ (u j * u k) := by
      simp only [T, S, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc_inv_ru j, hc_conj_ru k, map_mul]
      push_cast
      ring
    rw [hprod, Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.im_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    ring
  have hdiag : ∀ k : Fin 3, (u k * u k).im = 2 * (u k).re * (u k).im := fun k => by
    simp [Complex.mul_im]; ring
  have hcross_le : ∀ {x y : ℝ}, 0 < x → 0 < y → 2 ≤ x / y + y / x := fun {x y} hx hy => by
    have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    rw [div_add_div _ _ hy.ne' hx.ne', le_div_iff₀ (mul_pos hy hx)]
    nlinarith
  have hTS_bound : -(T * starRingEnd ℂ S).im ≤
      2 * ∑ k : Fin 3, ((u k).re - 1) * (u k).im := by
    rw [hTS_im]
    simp only [Fin.sum_univ_three]
    rw [div_self (hr_pos 0).ne', div_self (hr_pos 1).ne', div_self (hr_pos 2).ne']
    rw [hdiag 0, hdiag 1, hdiag 2]
    have h01 : (r 1 / r 0) * (u 0 * u 1).im + (r 0 / r 1) * (u 1 * u 0).im ≤ -2 * (u 2).im := by
      rw [mul_comm (u 1) (u 0), hu01]
      have h2 := hcross_le (hr_pos 1) (hr_pos 0)
      nlinarith [hu_im 2]
    have h12 : (r 2 / r 1) * (u 1 * u 2).im + (r 1 / r 2) * (u 2 * u 1).im ≤ -2 * (u 0).im := by
      rw [mul_comm (u 2) (u 1), hu12]
      have h2 := hcross_le (hr_pos 2) (hr_pos 1)
      nlinarith [hu_im 0]
    have h20 : (r 0 / r 2) * (u 2 * u 0).im + (r 2 / r 0) * (u 0 * u 2).im ≤ -2 * (u 1).im := by
      rw [mul_comm (u 0) (u 2), hu20]
      have h2 := hcross_le (hr_pos 0) (hr_pos 2)
      nlinarith [hu_im 1]
    rw [one_mul, one_mul, one_mul]
    linarith
  have hTS_neg : -(T * starRingEnd ℂ S).im < 0 := by
    refine lt_of_le_of_lt hTS_bound ?_
    have hsum_neg : ∑ k : Fin 3, ((u k).re - 1) * (u k).im < 0 := by
      refine Finset.sum_neg (fun k _ => ?_) Finset.univ_nonempty
      exact mul_neg_of_neg_of_pos (sub_neg.mpr (hu_re_lt k)) (hu_im k)
    linarith
  have hT_neg : T.im < 0 := by
    rw [hT_im]
    refine neg_neg_of_pos (Finset.sum_pos (fun k _ => mul_pos (inv_pos.mpr (hr_pos k)) (hu_im k))
      Finset.univ_nonempty)
  have hS_pos : 0 < S.im := by
    rw [hS_im]
    exact Finset.sum_pos (fun k _ => mul_pos (hr_pos k) (hu_im k)) Finset.univ_nonempty
  linarith

lemma hasDerivAt_clog_real {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (hx : f x ∈ Complex.slitPlane) :
    HasDerivAt (fun t => Complex.log (f t)) (f' / f x) x := by
  have h1 := ((Complex.hasDerivAt_log hx).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hf
  exact h1.congr_deriv (by simp [div_eq_mul_inv])

lemma hasDerivAt_R_star_and_F_KW58_along_curve {γ dγ : ℝ → Fin 3 → ℂ} {s₀ : ℝ}
    (hγ_deriv : ∀ k : Fin 3, HasDerivAt (fun s => γ s k) (dγ s₀ k) s₀)
    (hneg₀ : ∀ k : Fin 3, (γ s₀ k).im < 0)
    (hgt₀ : 2 * Real.pi < ∑ k : Fin 3, (-γ s₀ k).arg) :
    let R₀ := R_star_W (γ s₀)
    let U := ∑ k : Fin 3, (dγ s₀ k / γ s₀ k + dγ s₀ k / ((R₀ : ℂ) - γ s₀ k))
    let B := ∑ k : Fin 3, ((R₀ : ℂ) - γ s₀ k)⁻¹
    let m₀ := U.im / B.im
    HasDerivAt (fun s => R_star_W (γ s)) m₀ s₀ ∧
      HasDerivAt (fun s => F_KW58_W (γ s)) (-(U * starRingEnd ℂ B).im / B.im) s₀ := by
  intro R₀ U B m₀
  have hsp₀ := R_star_W_spec hneg₀ hgt₀
  change 0 < R₀ ∧ (kw58SumLog R₀ (γ s₀)).im = 2 * Real.pi at hsp₀
  have hB_im_neg : B.im < 0 := by
    dsimp [B]
    rw [Complex.im_sum]
    refine Finset.sum_neg (fun k _ => ?_) Finset.univ_nonempty
    have hRw : 0 < ((R₀ : ℂ) - γ s₀ k).im := by simpa using hneg₀ k
    have hnz : (R₀ : ℂ) - γ s₀ k ≠ 0 := fun h => by rw [h] at hRw; simp at hRw
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hRw) (Complex.normSq_pos.mpr hnz)
  have hB_im_ne : B.im ≠ 0 := hB_im_neg.ne
  have hlin_deriv : ∀ (m : ℝ) (k : Fin 3),
      HasDerivAt (fun s =>
        Complex.log (-γ s k) - Complex.log (((R₀ + m * (s - s₀) : ℝ) : ℂ) - γ s k))
        ((dγ s₀ k / γ s₀ k + dγ s₀ k / ((R₀ : ℂ) - γ s₀ k)) -
          (m : ℂ) * ((R₀ : ℂ) - γ s₀ k)⁻¹) s₀ := by
    intro m k
    have h1 : HasDerivAt (fun s => -γ s k) (-dγ s₀ k) s₀ := (hγ_deriv k).neg
    have h1_slit : -γ s₀ k ∈ Complex.slitPlane := slitPlane_of_im_pos (by simpa using hneg₀ k)
    have hlog1 : HasDerivAt (fun s => Complex.log (-γ s k)) (-dγ s₀ k / (-γ s₀ k)) s₀ :=
      hasDerivAt_clog_real h1 h1_slit
    have hRlin : HasDerivAt (fun s => (((R₀ + m * (s - s₀) : ℝ) : ℂ))) (m : ℂ) s₀ := by
      have hr : HasDerivAt (fun s : ℝ => R₀ + m * (s - s₀)) m s₀ := by
        simpa using ((hasDerivAt_id s₀).sub_const s₀).const_mul m |>.const_add R₀
      exact hr.ofReal_comp
    have h2 : HasDerivAt (fun s => ((R₀ + m * (s - s₀) : ℝ) : ℂ) - γ s k)
        ((m : ℂ) - dγ s₀ k) s₀ := hRlin.sub (hγ_deriv k)
    have h2_slit : ((R₀ + m * (s₀ - s₀) : ℝ) : ℂ) - γ s₀ k ∈ Complex.slitPlane := by
      refine slitPlane_of_im_pos ?_
      simpa using hneg₀ k
    have hlog2 := hasDerivAt_clog_real h2 h2_slit
    refine (hlog1.sub hlog2).congr_deriv ?_
    rw [sub_self, mul_zero, add_zero, neg_div_neg_eq]
    ring
  have hsum_deriv : ∀ m : ℝ,
      HasDerivAt (fun s => kw58SumLog (R₀ + m * (s - s₀)) (γ s)) (U - (m : ℂ) * B) s₀ := by
    intro m
    have h := HasDerivAt.sum (u := Finset.univ) fun k _ => hlin_deriv m k
    refine h.congr_deriv ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have him_deriv : ∀ m : ℝ,
      HasDerivAt (fun s => (kw58SumLog (R₀ + m * (s - s₀)) (γ s)).im) (-m * B.im + U.im) s₀ := by
    intro m
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s₀ (hsum_deriv m)
    refine h.congr_deriv ?_
    simp only [Complex.imCLM_apply, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    ring
  have hnear_neg : ∀ᶠ s in 𝓝 s₀, ∀ k : Fin 3, (γ s k).im < 0 := by
    have : ∀ k : Fin 3, ∀ᶠ s in 𝓝 s₀, (γ s k).im < 0 := fun k =>
      (Complex.continuous_im.continuousAt.comp (hγ_deriv k).continuousAt).eventually
        (isOpen_Iio.mem_nhds (hneg₀ k))
    exact eventually_all.mpr this
  have hnear_gt : ∀ᶠ s in 𝓝 s₀, 2 * Real.pi < ∑ k : Fin 3, (-γ s k).arg := by
    have harg_cont : ∀ k : Fin 3, ContinuousAt (fun s => (-γ s k).arg) s₀ := fun k => by
      refine (Complex.continuousAt_arg ?_).comp (hγ_deriv k).continuousAt.neg
      exact slitPlane_of_im_pos (by simpa using hneg₀ k)
    have hsum_cont : ContinuousAt (fun s => ∑ k : Fin 3, (-γ s k).arg) s₀ := by
      simp_rw [Fin.sum_univ_three]
      exact ((harg_cont 0).add (harg_cont 1)).add (harg_cont 2)
    exact hsum_cont.eventually (isOpen_Ioi.mem_nhds hgt₀)
  have hR_deriv : HasDerivAt (fun s => R_star_W (γ s)) m₀ s₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    have hderiv_p := (him_deriv (m₀ + ε / 2)).tendsto_slope_zero
    have hderiv_m := (him_deriv (m₀ - ε / 2)).tendsto_slope_zero
    have hp_val : -(m₀ + ε / 2) * B.im + U.im = -(ε / 2) * B.im := by
      dsimp [m₀]; field_simp; ring
    have hm_val : -(m₀ - ε / 2) * B.im + U.im = (ε / 2) * B.im := by
      dsimp [m₀]; field_simp; ring
    have hpos_val : 0 < -(ε / 2) * B.im := by nlinarith
    have hneg_val : (ε / 2) * B.im < 0 := by nlinarith
    have hp_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        0 < t⁻¹ * ((kw58SumLog (R₀ + (m₀ + ε / 2) * t) (γ (s₀ + t))).im -
          (kw58SumLog R₀ (γ s₀)).im) := by
      rw [hp_val] at hderiv_p
      have hev := hderiv_p.eventually (Ioi_mem_nhds hpos_val)
      simpa only [Set.mem_Ioi, smul_eq_mul, add_sub_cancel_left, sub_self, mul_zero,
        add_zero, zero_add] using hev
    have hm_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        t⁻¹ * ((kw58SumLog (R₀ + (m₀ - ε / 2) * t) (γ (s₀ + t))).im -
          (kw58SumLog R₀ (γ s₀)).im) < 0 := by
      rw [hm_val] at hderiv_m
      have hev := hderiv_m.eventually (Iio_mem_nhds hneg_val)
      simpa only [Set.mem_Iio, smul_eq_mul, add_sub_cancel_left, sub_self, mul_zero,
        add_zero, zero_add] using hev
    have hmap : Tendsto (fun t : ℝ => s₀ + t) (𝓝[≠] (0 : ℝ)) (𝓝 s₀) := by
      have hct : ContinuousAt (fun t : ℝ => s₀ + t) 0 := by fun_prop
      simpa using hct.tendsto.mono_left nhdsWithin_le_nhds
    have hnear_neg_t := hmap.eventually hnear_neg
    have hnear_gt_t := hmap.eventually hnear_gt
    filter_upwards [hp_ev, hm_ev, hnear_neg_t, hnear_gt_t, self_mem_nhdsWithin]
      with t htp htm hnt hgt_t ht0
    have htne : t ≠ 0 := ht0
    have hsp_t := R_star_W_spec hnt hgt_t
    have hmono := kw58SumLog_im_strictMono hnt
    have him_eq : (kw58SumLog R₀ (γ s₀)).im =
        (kw58SumLog (R_star_W (γ (s₀ + t))) (γ (s₀ + t))).im :=
      hsp₀.2.trans hsp_t.2.symm
    rw [him_eq] at htp htm
    have hbound : m₀ - ε / 2 < t⁻¹ * (R_star_W (γ (s₀ + t)) - R₀) ∧
        t⁻¹ * (R_star_W (γ (s₀ + t)) - R₀) < m₀ + ε / 2 := by
      rcases lt_or_gt_of_ne htne with ht_neg | ht_pos
      · have hp1 : (kw58SumLog (R₀ + (m₀ + ε / 2) * t) (γ (s₀ + t))).im <
            (kw58SumLog (R_star_W (γ (s₀ + t))) (γ (s₀ + t))).im := by
          have := mul_lt_mul_of_neg_left htp ht_neg
          rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ htne, one_mul] at this
          linarith
        have hm1 : (kw58SumLog (R_star_W (γ (s₀ + t))) (γ (s₀ + t))).im <
            (kw58SumLog (R₀ + (m₀ - ε / 2) * t) (γ (s₀ + t))).im := by
          have := mul_lt_mul_of_neg_left htm ht_neg
          rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ htne, one_mul] at this
          linarith
        have hRp_lt : R₀ + (m₀ + ε / 2) * t < R_star_W (γ (s₀ + t)) := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq] at hp1; exact lt_irrefl _ hp1
          · exact lt_asymm hp1 (hmono hlt)
        have hRm_gt : R_star_W (γ (s₀ + t)) < R₀ + (m₀ - ε / 2) * t := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq] at hm1; exact lt_irrefl _ hm1
          · exact lt_asymm hm1 (hmono hlt)
        have hinv_neg : t⁻¹ < 0 := inv_neg''.mpr ht_neg
        have ha : (m₀ + ε / 2) * t < R_star_W (γ (s₀ + t)) - R₀ := by linarith
        have hb : R_star_W (γ (s₀ + t)) - R₀ < (m₀ - ε / 2) * t := by linarith
        have ha' := mul_lt_mul_of_neg_left ha hinv_neg
        have hb' := mul_lt_mul_of_neg_left hb hinv_neg
        have hc1 : t⁻¹ * ((m₀ + ε / 2) * t) = m₀ + ε / 2 := by field_simp
        have hc2 : t⁻¹ * ((m₀ - ε / 2) * t) = m₀ - ε / 2 := by field_simp
        rw [hc1] at ha'
        rw [hc2] at hb'
        exact ⟨hb', ha'⟩
      · have hp1 : (kw58SumLog (R_star_W (γ (s₀ + t))) (γ (s₀ + t))).im <
            (kw58SumLog (R₀ + (m₀ + ε / 2) * t) (γ (s₀ + t))).im := by
          have := mul_lt_mul_of_pos_left htp ht_pos
          rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ htne, one_mul] at this
          linarith
        have hm1 : (kw58SumLog (R₀ + (m₀ - ε / 2) * t) (γ (s₀ + t))).im <
            (kw58SumLog (R_star_W (γ (s₀ + t))) (γ (s₀ + t))).im := by
          have := mul_lt_mul_of_pos_left htm ht_pos
          rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ htne, one_mul] at this
          linarith
        have hRp_gt : R_star_W (γ (s₀ + t)) < R₀ + (m₀ + ε / 2) * t := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq] at hp1; exact lt_irrefl _ hp1
          · exact lt_asymm hp1 (hmono hlt)
        have hRm_lt : R₀ + (m₀ - ε / 2) * t < R_star_W (γ (s₀ + t)) := by
          by_contra hle; push Not at hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq] at hm1; exact lt_irrefl _ hm1
          · exact lt_asymm hm1 (hmono hlt)
        have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
        have ha : R_star_W (γ (s₀ + t)) - R₀ < (m₀ + ε / 2) * t := by linarith
        have hb : (m₀ - ε / 2) * t < R_star_W (γ (s₀ + t)) - R₀ := by linarith
        have ha' := mul_lt_mul_of_pos_left ha hinv_pos
        have hb' := mul_lt_mul_of_pos_left hb hinv_pos
        have hc1 : t⁻¹ * ((m₀ + ε / 2) * t) = m₀ + ε / 2 := by field_simp
        have hc2 : t⁻¹ * ((m₀ - ε / 2) * t) = m₀ - ε / 2 := by field_simp
        rw [hc1] at ha'
        rw [hc2] at hb'
        exact ⟨hb', ha'⟩
    rw [Real.dist_eq, smul_eq_mul, abs_lt]
    exact ⟨by linarith [hbound.1], by linarith [hbound.2]⟩
  have hF_deriv :
      HasDerivAt (fun s => kw58SumLog (R_star_W (γ s)) (γ s)) (U - (m₀ : ℂ) * B) s₀ := by
    have hterm : ∀ k : Fin 3,
        HasDerivAt
          (fun s => Complex.log (-γ s k) - Complex.log (((R_star_W (γ s) : ℝ) : ℂ) - γ s k))
          ((dγ s₀ k / γ s₀ k + dγ s₀ k / ((R₀ : ℂ) - γ s₀ k)) -
            (m₀ : ℂ) * ((R₀ : ℂ) - γ s₀ k)⁻¹) s₀ := by
      intro k
      have h1 : HasDerivAt (fun s => -γ s k) (-dγ s₀ k) s₀ := (hγ_deriv k).neg
      have h1_slit : -γ s₀ k ∈ Complex.slitPlane := slitPlane_of_im_pos (by simpa using hneg₀ k)
      have hlog1 : HasDerivAt (fun s => Complex.log (-γ s k)) (-dγ s₀ k / (-γ s₀ k)) s₀ :=
        hasDerivAt_clog_real h1 h1_slit
      have h2 : HasDerivAt (fun s => ((R_star_W (γ s) : ℝ) : ℂ) - γ s k)
          ((m₀ : ℂ) - dγ s₀ k) s₀ := hR_deriv.ofReal_comp.sub (hγ_deriv k)
      have h2_slit : ((R_star_W (γ s₀) : ℝ) : ℂ) - γ s₀ k ∈ Complex.slitPlane :=
        slitPlane_of_im_pos (by simpa using hneg₀ k)
      have hlog2 := hasDerivAt_clog_real h2 h2_slit
      refine (hlog1.sub hlog2).congr_deriv ?_
      rw [neg_div_neg_eq]
      ring
    have hsum := HasDerivAt.sum (u := Finset.univ) fun k _ => hterm k
    refine hsum.congr_deriv ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hFre_deriv := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀ hF_deriv
  refine ⟨hR_deriv, hFre_deriv.congr_deriv ?_⟩
  simp only [Complex.reCLM_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have him_eq : (U * starRingEnd ℂ B).im = U.im * B.re - U.re * B.im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [him_eq]
  dsimp [m₀]
  field_simp
  ring

lemma leftShiftAll3_maps_O_ppp_KW58 {r : ℝ} (hr : 0 ≤ r) {W : Fin 3 → ℂ}
    (hW : W ∈ O_ppp_KW58) : leftShiftAll3 r W ∈ O_ppp_KW58 := by
  have hneg : ∀ k : Fin 3, (W k).im < 0 := hW.2
  have hneg' : ∀ k : Fin 3, (leftShiftAll3 r W k).im < 0 := leftShiftAll3_im_neg hneg
  have hcut' : leftShiftAll3 r W ∈ invariantCutDomain3 := invariantCutDomain3_of_all_im_neg hneg'
  refine ⟨mem_kw58ExplicitSet3_of_all_im_neg hcut' hneg' fun R' hR' him' => ?_, hneg'⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have heq : leftShiftAll3 0 W = W := by ext k; simp [leftShiftAll3]
    rw [heq] at him' ⊢
    exact hW.1.2.1 R' hR' him'
  · let γ : ℝ → Fin 3 → ℂ := fun s => leftShiftAll3 s W
    let dγ : ℝ → Fin 3 → ℂ := fun _ _ => -1
    have hγ_im : ∀ s : ℝ, ∀ k : Fin 3, (γ s k).im < 0 := fun s => leftShiftAll3_im_neg hneg
    have harg_mono : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ →
        ∑ k : Fin 3, (-γ s₂ k).arg ≤ ∑ k : Fin 3, (-γ s₁ k).arg := by
      intro s₁ s₂ hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · refine Finset.sum_le_sum fun k _ => ?_
        have hz₁ : 0 < (-γ s₁ k).im := by simpa using hγ_im s₁ k
        have hz₂ : 0 < (-γ s₂ k).im := by simpa using hγ_im s₂ k
        have hcross : 0 < ((-γ s₁ k) * starRingEnd ℂ (-γ s₂ k)).im := by
          simp only [γ, leftShiftAll3, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im]
          nlinarith [hneg k]
        exact (arg_lt_of_im_pos_of_sin_sub_pos hz₁ hz₂ hcross).le
    have hgt_r : 2 * Real.pi < ∑ k : Fin 3, (-γ r k).arg :=
      neg_arg_sum_gt_two_pi_of_kw58SumLog_im_eq hneg' him'
    have hgt_all : ∀ s ∈ Icc 0 r, 2 * Real.pi < ∑ k : Fin 3, (-γ s k).arg := fun s hs =>
      lt_of_lt_of_le hgt_r (harg_mono hs.2)
    have hγ_deriv : ∀ s : ℝ, ∀ k : Fin 3, HasDerivAt (fun x => γ x k) (dγ s k) s := by
      intro s k
      have hsub : HasDerivAt (fun x : ℝ => W k - (x : ℂ)) (0 - 1) s :=
        (hasDerivAt_const s (W k)).sub (hasDerivAt_id s).ofReal_comp
      simpa [γ, leftShiftAll3, dγ] using hsub
    have hderiv_neg : ∀ s ∈ Icc 0 r,
        HasDerivAt (fun x => F_KW58_W (γ x))
          (-( (∑ k : Fin 3, (dγ s k / γ s k + dγ s k / ((R_star_W (γ s) : ℂ) - γ s k))) *
            starRingEnd ℂ (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹) ).im /
            (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹).im) s ∧
          -( (∑ k : Fin 3, (dγ s k / γ s k + dγ s k / ((R_star_W (γ s) : ℂ) - γ s k))) *
            starRingEnd ℂ (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹) ).im /
            (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹).im < 0 := by
      intro s hs
      have hsp_s := R_star_W_spec (hγ_im s) (hgt_all s hs)
      have hd := hasDerivAt_R_star_and_F_KW58_along_curve (hγ_deriv s) (hγ_im s) (hgt_all s hs)
      refine ⟨hd.2, ?_⟩
      let B := ∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹
      let A := ∑ k : Fin 3, (-γ s k)⁻¹
      have hU_eq : (∑ k : Fin 3, (dγ s k / γ s k + dγ s k / ((R_star_W (γ s) : ℂ) - γ s k))) =
          A - B := by
        simp only [dγ, A, B]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hB_im : B.im < 0 := by
        dsimp [B]
        rw [Complex.im_sum]
        refine Finset.sum_neg (fun k _ => ?_) Finset.univ_nonempty
        have hRw : 0 < ((R_star_W (γ s) : ℂ) - γ s k).im := by simpa using hγ_im s k
        rw [Complex.inv_im]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos hRw)
          (Complex.normSq_pos.mpr fun h => by simp [h] at hRw)
      have hAB_im : (A * starRingEnd ℂ B).im < 0 :=
        sum_inv_neg_mul_conj_sum_inv_im_neg (hγ_im s) hsp_s.1 hsp_s.2
      have hnum : ((A - B) * starRingEnd ℂ B).im = (A * starRingEnd ℂ B).im := by
        rw [sub_mul]
        have hBn : (B * starRingEnd ℂ B).im = 0 := by
          simp [Complex.mul_im]; ring
        rw [Complex.sub_im, hBn, sub_zero]
      rw [hU_eq]
      change -( ((A - B) * starRingEnd ℂ B).im ) / B.im < 0
      rw [hnum]
      exact div_neg_of_pos_of_neg (neg_pos.mpr hAB_im) hB_im
    have hcont : ContinuousOn (fun x => F_KW58_W (γ x)) (Icc 0 r) := fun s hs =>
      (hderiv_neg s hs).1.continuousAt.continuousWithinAt
    have hanti : StrictAntiOn (fun x => F_KW58_W (γ x)) (Icc 0 r) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 r) hcont fun s hs => ?_
      rw [interior_Icc] at hs
      have hs' : s ∈ Icc 0 r := Ioo_subset_Icc_self hs
      rw [(hderiv_neg s hs').1.deriv]
      exact (hderiv_neg s hs').2
    have hFr_lt : F_KW58_W (γ r) < F_KW58_W (γ 0) :=
      hanti ⟨le_rfl, hr_pos.le⟩ ⟨hr_pos.le, le_rfl⟩ hr_pos
    have hγ0 : γ 0 = W := by ext k; simp [γ, leftShiftAll3]
    have hgt0 : 2 * Real.pi < ∑ k : Fin 3, (-W k).arg := by
      simpa [hγ0] using hgt_all 0 ⟨le_rfl, hr_pos.le⟩
    have hF0_lt : F_KW58_W W < 0 := (F_KW58_W_lt_zero_iff hneg hgt0).mp hW
    rw [hγ0] at hFr_lt
    rw [← R_star_W_unique hneg' hR' him']
    exact hFr_lt.trans hF0_lt

lemma rotShift3_maps_O_ppp_KW58_strong {α : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi / 2)
    {W : Fin 3 → ℂ} (hW : W ∈ O_ppp_KW58) :
    (∃ k : Fin 3, (invLogMap3 W k).im ≤ α ∧ rotShift3 α W ∈ m5D1Domain3) ∨
      ((∀ k : Fin 3, α < (invLogMap3 W k).im) ∧ rotShift3 α W ∈ O_ppp_KW58) := by
  have hneg : ∀ k : Fin 3, (W k).im < 0 := hW.2
  have hcut : W ∈ invariantCutDomain3 := hW.1.1
  set Z := invLogMap3 W
  have hZ_log : Z ∈ TubeDomain logStripBase3 := by
    intro k
    have him : 0 < (-W k).im := by simpa using hneg k
    have ha := arg_mem_Ioo_zero_pi_of_im_pos him
    have hlog : Z k = Complex.log (-W k) := by simp [Z, invLogMap3]
    dsimp [TubeDomain, logStripBase3]
    rw [hlog, Complex.log_im]
    exact abs_lt.mpr ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
  have hZ_ppp : Z ∈ TubeDomain pppStripBase3 := fun k => by
    have him : 0 < (Z k).im :=
      (invExpMap3_im_neg_iff hZ_log k).mp (by rw [invExpMap3_invLogMap3 hcut]; exact hneg k)
    exact ⟨him, (abs_lt.mp (hZ_log k)).2⟩
  have hinvZ : invExpMap3 Z = W := invExpMap3_invLogMap3 hcut
  let Z' : Fin 3 → ℂ := fun k => Z k - ((α : ℂ) * Complex.I)
  have hrot_eq : rotShift3 α W = invExpMap3 Z' := by
    ext k
    conv_lhs => rw [← hinvZ]
    simp only [rotShift3, invExpMap3, Z', Complex.exp_sub, div_eq_mul_inv,
      ← Complex.exp_neg]
    ring_nf
  by_cases hex_le : ∃ k : Fin 3, (Z k).im ≤ α
  · obtain ⟨k₀, hk₀⟩ := hex_le
    left
    refine ⟨k₀, hk₀, ?_⟩
    rw [hrot_eq]
    refine mem_m5D1Domain3_of_ballX ?_
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · exfalso; linarith [(hZ_ppp k₀).1]
    · have hZ'_im : ∀ k : Fin 3, (Z' k).im = (Z k).im - α := fun k => by simp [Z']
      have hZ'_abs : ∀ k : Fin 3, |(Z' k).im| < Real.pi - α := fun k => by
        rw [hZ'_im k, abs_lt]
        have hk := hZ_ppp k
        exact ⟨by linarith [hk.1, hαpi], by linarith [hk.2]⟩
      have hZ'_strip : Z' ∈ TubeDomain logStripBase3 := fun k => by
        dsimp [TubeDomain, logStripBase3]
        have := hZ'_abs k
        linarith
      refine ⟨hZ'_strip, ?_⟩
      have hk₀_abs : |(Z' k₀).im| < α := by
        rw [hZ'_im k₀, abs_lt]
        exact ⟨by linarith [(hZ_ppp k₀).1], by linarith [hα_pos]⟩
      fin_cases k₀ <;> dsimp at hk₀_abs ⊢
      · linarith [hZ'_abs 1, hZ'_abs 2, hα_pos]
      · linarith [hZ'_abs 0, hZ'_abs 2, hα_pos]
      · linarith [hZ'_abs 0, hZ'_abs 1, hα_pos]
  · push Not at hex_le
    right
    refine ⟨hex_le, ?_⟩
    rcases eq_or_lt_of_le hα0 with rfl | hα_pos
    · have heq : rotShift3 0 W = W := by ext k; simp [rotShift3]
      rwa [heq]
    · have hZ'_ppp : Z' ∈ TubeDomain pppStripBase3 := fun k => by
        simp only [Z', Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
        exact ⟨sub_pos.mpr (hex_le k), by linarith [(hZ_ppp k).2, hα_pos]⟩
      have hZ'_log : Z' ∈ TubeDomain logStripBase3 := pppStripBase3_subset_logStripBase3 hZ'_ppp
      rw [hrot_eq]
      refine ⟨?_, fun k => (invExpMap3_im_neg_iff hZ'_log k).mpr (hZ'_ppp k).1⟩
      rcases le_or_gt (∑ k : Fin 3, (Z' k).im) (2 * Real.pi) with hle | hgt
      · exact ((invExpMap3_mem_U_ppp_log_iff hZ'_ppp).mpr (Or.inl hle)).2
      · let γ : ℝ → Fin 3 → ℂ := fun s => rotShift3 s W
        let dγ : ℝ → Fin 3 → ℂ := fun s k => -Complex.I * γ s k
        have hZ_s_ppp : ∀ s ∈ Icc 0 α, (fun k => Z k - ((s : ℂ) * Complex.I)) ∈
            TubeDomain pppStripBase3 := fun s hs k => by
          simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
          exact ⟨by linarith [hex_le k, hs.2], by linarith [(hZ_ppp k).2, hs.1]⟩
        have hγ_im : ∀ s ∈ Icc 0 α, ∀ k : Fin 3, (γ s k).im < 0 := fun s hs k => by
          have hZs_log : (fun k => Z k - ((s : ℂ) * Complex.I)) ∈ TubeDomain logStripBase3 :=
            pppStripBase3_subset_logStripBase3 (hZ_s_ppp s hs)
          have heq_s : γ s = invExpMap3 (fun j => Z j - ((s : ℂ) * Complex.I)) := by
            ext j
            conv_lhs => simp only [γ, rotShift3]; rw [← hinvZ]
            simp only [invExpMap3, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
            ring_nf
          rw [heq_s]
          exact (invExpMap3_im_neg_iff hZs_log k).mpr (hZ_s_ppp s hs k).1
        have hgt_all : ∀ s ∈ Icc 0 α, 2 * Real.pi < ∑ k : Fin 3, (-γ s k).arg := fun s hs => by
          have hZs_log : (fun k => Z k - ((s : ℂ) * Complex.I)) ∈ TubeDomain logStripBase3 :=
            pppStripBase3_subset_logStripBase3 (hZ_s_ppp s hs)
          have heq_s : γ s = invExpMap3 (fun j => Z j - ((s : ℂ) * Complex.I)) := by
            ext j
            conv_lhs => simp only [γ, rotShift3]; rw [← hinvZ]
            simp only [invExpMap3, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
            ring_nf
          rw [heq_s]
          have hsum_gt : 2 * Real.pi < ∑ k : Fin 3, (Z k - ((s : ℂ) * Complex.I)).im := by
            have hle_s : ∑ k : Fin 3, (Z' k).im ≤
                ∑ k : Fin 3, (Z k - ((s : ℂ) * Complex.I)).im := by
              refine Finset.sum_le_sum fun k _ => ?_
              simp only [Z', Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
              linarith [hs.2]
            exact lt_of_lt_of_le hgt hle_s
          simpa [neg_invExpMap3_arg hZs_log] using hsum_gt
        have hγ_deriv : ∀ s : ℝ, ∀ k : Fin 3, HasDerivAt (fun x => γ x k) (dγ s k) s := by
          intro s k
          have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * Complex.I) (-Complex.I) s := by
            simpa using (((hasDerivAt_id s).ofReal_comp.neg).mul_const Complex.I)
          have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * Complex.I) * W k)
              (Complex.exp (-(s : ℂ) * Complex.I) * -Complex.I * W k) s :=
            (h1.cexp).mul_const (W k)
          exact h2.congr_deriv (by dsimp [dγ, γ, rotShift3]; ring)
        have hderiv_neg : ∀ s ∈ Icc 0 α,
            HasDerivAt (fun x => F_KW58_W (γ x))
              (-( (∑ k : Fin 3, (dγ s k / γ s k + dγ s k / ((R_star_W (γ s) : ℂ) - γ s k))) *
                starRingEnd ℂ (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹) ).im /
                (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹).im) s ∧
              -( (∑ k : Fin 3, (dγ s k / γ s k + dγ s k / ((R_star_W (γ s) : ℂ) - γ s k))) *
                starRingEnd ℂ (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹) ).im /
                (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹).im < 0 := by
          intro s hs
          have hsp_s := R_star_W_spec (hγ_im s hs) (hgt_all s hs)
          have hd := hasDerivAt_R_star_and_F_KW58_along_curve (hγ_deriv s) (hγ_im s hs)
            (hgt_all s hs)
          refine ⟨hd.2, ?_⟩
          let B := ∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹
          have hU_eq :
              (∑ k : Fin 3, (dγ s k / γ s k + dγ s k / ((R_star_W (γ s) : ℂ) - γ s k))) =
                -Complex.I * (R_star_W (γ s) : ℂ) * B := by
            dsimp [B, dγ]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hnz1 : γ s k ≠ 0 := fun h => by
              have := hγ_im s hs k; rw [h] at this; simp at this
            have hnz2 : (R_star_W (γ s) : ℂ) - γ s k ≠ 0 := fun h => by
              have := hγ_im s hs k
              have h0 : ((R_star_W (γ s) : ℂ) - γ s k).im = 0 := by rw [h]; simp
              simp at h0; linarith
            field_simp
            ring
          have hB_im : B.im < 0 := by
            dsimp [B]
            rw [Complex.im_sum]
            refine Finset.sum_neg (fun k _ => ?_) Finset.univ_nonempty
            have hRw : 0 < ((R_star_W (γ s) : ℂ) - γ s k).im := by simpa using hγ_im s hs k
            rw [Complex.inv_im]
            exact div_neg_of_neg_of_pos (neg_neg_of_pos hRw)
              (Complex.normSq_pos.mpr fun h => by simp [h] at hRw)
          have hB_ne : B ≠ 0 := fun h => by simp [h] at hB_im
          have hprod : (-Complex.I * (R_star_W (γ s) : ℂ) * B * starRingEnd ℂ B).im =
              -(R_star_W (γ s) * Complex.normSq B) := by
            rw [mul_assoc, mul_assoc]
            have hBB : B * starRingEnd ℂ B = ((Complex.normSq B : ℝ) : ℂ) := by
              rw [Complex.mul_conj]
            rw [hBB]
            simp [Complex.mul_im]
          rw [hU_eq, hprod]
          have hnum_pos : 0 < -(-(R_star_W (γ s) * Complex.normSq B)) := by
            nlinarith [hsp_s.1, Complex.normSq_pos.mpr hB_ne]
          exact div_neg_of_pos_of_neg hnum_pos hB_im
        have hcont : ContinuousOn (fun x => F_KW58_W (γ x)) (Icc 0 α) := fun s hs =>
          (hderiv_neg s hs).1.continuousAt.continuousWithinAt
        have hanti : StrictAntiOn (fun x => F_KW58_W (γ x)) (Icc 0 α) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc 0 α) hcont fun s hs => ?_
          rw [interior_Icc] at hs
          have hs' : s ∈ Icc 0 α := Ioo_subset_Icc_self hs
          rw [(hderiv_neg s hs').1.deriv]
          exact (hderiv_neg s hs').2
        have hFα_lt : F_KW58_W (γ α) < F_KW58_W (γ 0) :=
          hanti ⟨le_rfl, hα_pos.le⟩ ⟨hα_pos.le, le_rfl⟩ hα_pos
        have hγ0 : γ 0 = W := by ext k; simp [γ, rotShift3]
        have hgt0 : 2 * Real.pi < ∑ k : Fin 3, (-W k).arg := by
          simpa [hγ0] using hgt_all 0 ⟨le_rfl, hα_pos.le⟩
        have hF0_lt : F_KW58_W W < 0 := (F_KW58_W_lt_zero_iff hneg hgt0).mp hW
        rw [hγ0] at hFα_lt
        have hWα : γ α ∈ O_ppp_KW58 :=
          (F_KW58_W_lt_zero_iff (hγ_im α ⟨hα_pos.le, le_rfl⟩)
            (hgt_all α ⟨hα_pos.le, le_rfl⟩)).mpr (hFα_lt.trans hF0_lt)
        rw [← hrot_eq]
        exact hWα.1

lemma rotShift3_maps_O_ppp_KW58 {α : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi / 2)
    {W : Fin 3 → ℂ} (hW : W ∈ O_ppp_KW58) :
    rotShift3 α W ∈ m5D1Domain3 ∪ O_ppp_KW58 := by
  rcases rotShift3_maps_O_ppp_KW58_strong hα0 hαpi hW with ⟨_, _, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

lemma phiShift3_maps_O_ppp_KW58 {α r t : ℝ} (hα0 : 0 ≤ α) (hαpi : α ≤ Real.pi / 2)
    (hr : 0 ≤ r) (ht : 0 ≤ t) {W : Fin 3 → ℂ} (hW : W ∈ O_ppp_KW58) :
    phiShift3 α r t W ∈ m5D1Domain3 ∪ O_ppp_KW58 :=
  rotShift3_maps_O_ppp_KW58 hα0 hαpi
    (leftShiftAll3_maps_O_ppp_KW58 hr (invShiftAll3_maps_O_ppp_KW58 ht hW))

lemma invShiftAll3_image_mono {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    invShiftAll3 t₂ '' O_ppp_KW58 ⊆ invShiftAll3 t₁ '' O_ppp_KW58 := by
  rintro _ ⟨W, hW, rfl⟩
  have ht21 : 0 ≤ t₂ - t₁ := sub_nonneg.mpr hle
  refine ⟨invShiftAll3 (t₂ - t₁) W, invShiftAll3_maps_O_ppp_KW58 ht21 hW, ?_⟩
  have hcomp := invShiftAll3_comp (t₂ - t₁) t₁
    (fun k => invShiftAll3_denom_ne_zero (hW.2 k))
    (fun k => by rw [sub_add_cancel]; exact invShiftAll3_denom_ne_zero (hW.2 k))
  rw [hcomp, sub_add_cancel]

lemma phiShift3_image_mono_t {α r t₁ t₂ : ℝ} (hle : t₁ ≤ t₂) :
    phiShift3 α r t₂ '' O_ppp_KW58 ⊆ phiShift3 α r t₁ '' O_ppp_KW58 := by
  rintro _ ⟨W, hW, rfl⟩
  have hsub := invShiftAll3_image_mono hle ⟨W, hW, rfl⟩
  rcases hsub with ⟨W', hW', hW'_eq⟩
  exact ⟨W', hW', by simp only [phiShift3, hW'_eq]⟩

lemma rotLeftShift_image_mono_r {α r₁ r₂ : ℝ} (hle : r₁ ≤ r₂) :
    (rotShift3 α ∘ leftShiftAll3 r₂) '' O_ppp_KW58 ⊆
      (rotShift3 α ∘ leftShiftAll3 r₁) '' O_ppp_KW58 := by
  rintro _ ⟨W, hW, rfl⟩
  have hr21 : 0 ≤ r₂ - r₁ := sub_nonneg.mpr hle
  refine ⟨leftShiftAll3 (r₂ - r₁) W, leftShiftAll3_maps_O_ppp_KW58 hr21 hW, ?_⟩
  simp only [Function.comp_apply, leftShiftAll3_comp, sub_add_cancel]

lemma rotShift3_image_mono_α {α₁ α₂ : ℝ} (hα1 : 0 ≤ α₁) (hle : α₁ ≤ α₂)
    (hα2pi : α₂ ≤ Real.pi / 2) :
    rotShift3 α₂ '' O_ppp_KW58 ⊆ m5D1Domain3 ∪ rotShift3 α₁ '' O_ppp_KW58 := by
  rintro _ ⟨W, hW, rfl⟩
  rcases rotShift3_maps_O_ppp_KW58_strong (le_trans hα1 hle) hα2pi hW with
    ⟨_, _, hD1⟩ | ⟨hgt, _⟩
  · exact Or.inl hD1
  · have hα21 : 0 ≤ α₂ - α₁ := sub_nonneg.mpr hle
    have hα21pi : α₂ - α₁ ≤ Real.pi / 2 := by linarith
    rcases rotShift3_maps_O_ppp_KW58_strong hα21 hα21pi hW with
      ⟨k₀, hk₀, _⟩ | ⟨_, hO⟩
    · exfalso; linarith [hgt k₀]
    · exact Or.inr ⟨rotShift3 (α₂ - α₁) W, hO, by rw [rotShift3_comp, sub_add_cancel]⟩

lemma invPhiShift3_right_inv {α r t : ℝ} (W : Fin 3 → ℂ)
    (hden : ∀ k : Fin 3, 1 + (t : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * W k + (r : ℂ)) ≠ 0) :
    phiShift3 α r t (invPhiShift3 α r t W) = W := by
  ext k
  have hk := hden k
  set u := Complex.exp ((α : ℂ) * Complex.I) * W k + (r : ℂ)
  have hk' : 1 + u * (t : ℂ) ≠ 0 := by rw [mul_comm]; exact hk
  have heq : 1 - (t : ℂ) * (u / (1 + (t : ℂ) * u)) = 1 / (1 + (t : ℂ) * u) := by
    field_simp; ring
  have h1 : u / (1 + (t : ℂ) * u) / (1 - (t : ℂ) * (u / (1 + (t : ℂ) * u))) = u := by
    rw [heq]
    field_simp [hk, hk']
  simp only [phiShift3, rotShift3, leftShiftAll3, invShiftAll3, invPhiShift3]
  change Complex.exp (-(α : ℂ) * Complex.I) *
      (u / (1 + (t : ℂ) * u) / (1 - (t : ℂ) * (u / (1 + (t : ℂ) * u))) - (r : ℂ)) = W k
  rw [h1]
  simp only [u, add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]
  have h0 : -(α : ℂ) * Complex.I + (α : ℂ) * Complex.I = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

lemma O_ppp_KW58_mem_phiShift3_eventually {W : Fin 3 → ℂ} (hW : W ∈ O_ppp_KW58) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0), W ∈ phiShift3 p.1 p.2.1 p.2.2 '' O_ppp_KW58 := by
  have hcont_inv :
      ContinuousAt (fun p : ℝ × ℝ × ℝ => invPhiShift3 p.1 p.2.1 p.2.2 W) (0, 0, 0) := by
    refine continuousAt_pi.mpr fun k => ?_
    have hnum : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
        Complex.exp ((p.1 : ℂ) * Complex.I) * W k + (p.2.1 : ℂ)) (0, 0, 0) := by
      fun_prop
    have hden : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
        1 + (p.2.2 : ℂ) * (Complex.exp ((p.1 : ℂ) * Complex.I) * W k + (p.2.1 : ℂ))) (0, 0, 0) := by
      fun_prop
    exact hnum.div hden (by simp)
  have hval : invPhiShift3 0 0 0 W = W := by
    ext k; simp [invPhiShift3]
  have hmem : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0), invPhiShift3 p.1 p.2.1 p.2.2 W ∈ O_ppp_KW58 := by
    have : invPhiShift3 0 0 0 W ∈ O_ppp_KW58 := by rw [hval]; exact hW
    exact hcont_inv.eventually (isOpen_O_ppp_KW58.mem_nhds this)
  have hden_ev : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (0, 0, 0), ∀ k : Fin 3,
      1 + (p.2.2 : ℂ) * (Complex.exp ((p.1 : ℂ) * Complex.I) * W k + (p.2.1 : ℂ)) ≠ 0 := by
    refine eventually_all.mpr fun k => ?_
    have hct : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
        1 + (p.2.2 : ℂ) * (Complex.exp ((p.1 : ℂ) * Complex.I) * W k + (p.2.1 : ℂ))) (0, 0, 0) := by
      fun_prop
    exact hct.eventually_ne (by simp)
  filter_upwards [hmem, hden_ev] with p hp hden
  exact ⟨invPhiShift3 p.1 p.2.1 p.2.2 W, hp, invPhiShift3_right_inv W hden⟩

lemma invExpMap3_rotShift3_comp {α : ℝ} (Z : Fin 3 → ℂ) :
    rotShift3 α (invExpMap3 Z) = invExpMap3 (fun k => Z k - ((α : ℂ) * Complex.I)) := by
  ext k
  simp only [rotShift3, invExpMap3, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
  ring_nf

lemma arg_abs_le_of_norm_sub_one_le {z : ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hz : ‖z - 1‖ ≤ δ) : |z.arg| ≤ 3 * δ := by
  have hre : 3 / 4 ≤ z.re := by
    have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
      simpa using Complex.abs_re_le_norm (z - 1)
    linarith [abs_le.mp (le_trans h1 hz)]
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
  have hnorm_ge : 3 / 4 ≤ ‖z‖ := le_trans hre (Complex.re_le_norm z)
  have him_le : |z.im| ≤ δ := by
    have h1 : |z.im| ≤ ‖z - 1‖ := by
      simpa using Complex.abs_im_le_norm (z - 1)
    exact le_trans h1 hz
  have hcos : 0 < z.re := by linarith
  have harg_half : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hcos)
  have harg_lt := abs_lt.mp harg_half
  have hsin_eq : Real.sin |z.arg| = |z.im| / ‖z‖ := by
    rcases le_total 0 z.arg with h0 | h0
    · rw [abs_of_nonneg h0, Complex.sin_arg, abs_of_nonneg]
      have := complex_im_eq_norm_mul_sin_arg z hz_ne
      rw [this]
      exact mul_nonneg (norm_nonneg z) (Real.sin_nonneg_of_nonneg_of_le_pi h0 (Complex.arg_le_pi z))
    · rw [abs_of_nonpos h0, Real.sin_neg, Complex.sin_arg, ← neg_div]
      congr 1
      have him_nonpos : z.im ≤ 0 := by
        have := complex_im_eq_norm_mul_sin_arg z hz_ne
        rw [this]
        have hsin_le : Real.sin z.arg ≤ 0 := by
          have : 0 ≤ Real.sin (-z.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
            (by linarith)
          rw [Real.sin_neg] at this; linarith
        exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) hsin_le
      rw [abs_of_nonpos him_nonpos]
  have hsin_le : Real.sin |z.arg| ≤ 4 / 3 * δ := by
    rw [hsin_eq, div_le_iff₀ (by linarith)]
    calc |z.im| ≤ δ := him_le
      _ = 4 / 3 * δ * (3 / 4) := by ring
      _ ≤ 4 / 3 * δ * ‖z‖ := mul_le_mul_of_nonneg_left hnorm_ge (by linarith)
  have hmul_sin := Real.mul_le_sin (abs_nonneg z.arg) harg_half.le
  have hpi_le : Real.pi < 4 := Real.pi_lt_four
  have h2_le : 2 / Real.pi * |z.arg| ≤ 4 / 3 * δ := le_trans hmul_sin hsin_le
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmul : 2 * |z.arg| ≤ 4 / 3 * δ * Real.pi := by
    calc 2 * |z.arg| = Real.pi * (2 / Real.pi * |z.arg|) := by field_simp
      _ ≤ Real.pi * (4 / 3 * δ) := mul_le_mul_of_nonneg_left h2_le hpi_pos.le
      _ = 4 / 3 * δ * Real.pi := by ring
  nlinarith

lemma sqrt_one_sub_bound {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    let r := Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - w))
    r ^ 2 = 1 - w ∧ r ≠ 0 ∧ ‖r - 1‖ ≤ ‖w‖ := by
  intro r
  have hw_re : 3 / 4 ≤ (1 - w).re := by
    have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
    simp only [Complex.sub_re, Complex.one_re]
    linarith [abs_le.mp (le_trans h1 hw)]
  have h1w_ne : 1 - w ≠ 0 := fun h => by rw [h] at hw_re; norm_num at hw_re
  have hr_sq : r ^ 2 = 1 - w := by
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    have hex : ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (1 - w)) = Complex.log (1 - w) := by
      push_cast; ring
    rw [hex, Complex.exp_log h1w_ne]
  have hr_ne : r ≠ 0 := Complex.exp_ne_zero _
  have harg_w : |(1 - w).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have hr_im : (((1 / 2 : ℂ) * Complex.log (1 - w)).im) = (1 / 2) * (1 - w).arg := by
    simp [Complex.log_im]
  have hr_re_pos : 0 < r.re := by
    dsimp [r]
    rw [Complex.exp_re, hr_im]
    refine mul_pos (Real.exp_pos _) ?_
    refine Real.cos_pos_of_mem_Ioo ?_
    have := abs_lt.mp harg_w
    exact ⟨by linarith, by linarith⟩
  have hr_add_norm : 1 < ‖r + 1‖ := by
    have hre1 : 1 < (r + 1).re := by simpa using hr_re_pos
    exact lt_of_lt_of_le hre1 (Complex.re_le_norm (r + 1))
  have hdiff : (r - 1) * (r + 1) = -w := by
    have : (r - 1) * (r + 1) = r ^ 2 - 1 := by ring
    rw [this, hr_sq]
    ring
  have hbound : ‖r - 1‖ ≤ ‖w‖ := by
    have hnorm : ‖r - 1‖ * ‖r + 1‖ = ‖w‖ := by
      rw [← norm_mul, hdiff, norm_neg]
    have hle : ‖r - 1‖ * 1 ≤ ‖r - 1‖ * ‖r + 1‖ :=
      mul_le_mul_of_nonneg_left hr_add_norm.le (norm_nonneg _)
    linarith
  exact ⟨hr_sq, hr_ne, hbound⟩

lemma exp_neg_four_lt : Real.exp (-4 : ℝ) < 1 / 50 := by
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he4 : (50 : ℝ) < Real.exp 4 := by
    have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h27 : (50 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
    have hlt : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by
      nlinarith [sq_nonneg (Real.exp 1 - 2.7), sq_nonneg (Real.exp 1 + 2.7)]
    linarith
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) he4

lemma mem_invariantPermutedTube3_of_dom {Z : Fin 3 → ℂ} {Δ margin : ℝ}
    (hZ : Z ∈ TubeDomain logStripBase3) (hΔ : 4 ≤ Δ) (hm0 : 0 < margin)
    (hm_err : 32 * Real.exp (-Δ) ≤ margin)
    (hdom : max (Z 0).re (Z 1).re + Δ ≤ (Z 2).re)
    (hθ_k : ∀ k : Fin 3, (Z k).im ∈ Ioo (-Real.pi + margin) (Real.pi - margin))
    (hθ_12 : |(Z 1).im - (Z 2).im| < Real.pi - margin)
    (hθ_20 : |(Z 2).im - (Z 0).im| < Real.pi - margin)
    (hθ_012 : |(Z 0).im + (Z 1).im - (Z 2).im| < Real.pi - margin) :
    invExpMap3 Z ∈ invariantPermutedTube3 := by
  set W := invExpMap3 Z
  have hcut : W ∈ invariantCutDomain3 := invExpMap3_mem_invariantCutDomain3 hZ
  have hW_norm : ∀ k : Fin 3, ‖W k‖ = Real.exp ((Z k).re) := fun k => by
    simp [W, invExpMap3, Complex.norm_exp]
  have hW_ne : ∀ k : Fin 3, W k ≠ 0 := fun k => by
    simp [W, invExpMap3, Complex.exp_ne_zero]
  have he_lt : Real.exp (-Δ) < 1 / 50 := by
    have : -Δ ≤ (-4 : ℝ) := by linarith
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr this) exp_neg_four_lt
  have hratio0 : ‖W 0 / W 2‖ ≤ Real.exp (-Δ) := by
    rw [norm_div, hW_norm 0, hW_norm 2, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [le_max_left (Z 0).re (Z 1).re])
  have hratio1 : ‖W 1 / W 2‖ ≤ Real.exp (-Δ) := by
    rw [norm_div, hW_norm 1, hW_norm 2, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [le_max_right (Z 0).re (Z 1).re])
  set f₀ : ℂ := 1 - (W 0 + W 1) / W 2
  have hf₀_diff : ‖f₀ - 1‖ ≤ 2 * Real.exp (-Δ) := by
    have heq : f₀ - 1 = -((W 0 / W 2) + (W 1 / W 2)) := by
      dsimp [f₀]; ring
    rw [heq, norm_neg]
    exact le_trans (norm_add_le _ _) (by linarith)
  have hf₀_le : ‖f₀‖ ≤ 26 / 25 := by
    have h1 : ‖f₀‖ - ‖(1 : ℂ)‖ ≤ ‖f₀ - 1‖ := norm_sub_norm_le f₀ 1
    simp only [norm_one] at h1
    linarith
  have hf₀_ge : 24 / 25 ≤ ‖f₀‖ := by
    have h1 : ‖(1 : ℂ)‖ - ‖f₀‖ ≤ ‖1 - f₀‖ := norm_sub_norm_le 1 f₀
    rw [norm_sub_rev 1 f₀, norm_one] at h1
    linarith
  have hf₀_ne : f₀ ≠ 0 := fun h => by rw [h, norm_zero] at hf₀_ge; norm_num at hf₀_ge
  set S : ℂ := (W 2 - W 0 - W 1) / W 0
  set p : ℂ := W 1 / W 0
  have hS_eq : S = (W 2 / W 0) * f₀ := by
    dsimp [S, f₀]
    field_simp [hW_ne 0, hW_ne 2]
    ring
  have hS_ne : S ≠ 0 := by
    rw [hS_eq]
    exact mul_ne_zero (div_ne_zero (hW_ne 2) (hW_ne 0)) hf₀_ne
  set w : ℂ := 4 * p / S ^ 2
  have hw_bound : ‖w‖ ≤ 5 * Real.exp (-2 * Δ) := by
    have hw_norm : ‖w‖ = 4 * (Real.exp ((Z 1).re - (Z 0).re)) /
        (Real.exp (2 * ((Z 2).re - (Z 0).re)) * ‖f₀‖ ^ 2) := by
      rw [show w = 4 * (W 1 / W 0) / ((W 2 / W 0) * f₀) ^ 2 by rw [← hS_eq]]
      rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, norm_mul,
        norm_div, norm_div, hW_norm 0, hW_norm 1, hW_norm 2, ← Real.exp_sub, ← Real.exp_sub,
        mul_pow, ← Real.exp_nat_mul]
      push_cast; rfl
    rw [hw_norm]
    have hexp : Real.exp ((Z 1).re - (Z 0).re) / Real.exp (2 * ((Z 2).re - (Z 0).re)) ≤
        Real.exp (-2 * Δ) := by
      rw [← Real.exp_sub]
      refine Real.exp_le_exp.mpr ?_
      have h0 : (Z 0).re - (Z 2).re ≤ -Δ := by linarith [le_max_left (Z 0).re (Z 1).re]
      have h1 : (Z 1).re - (Z 2).re ≤ -Δ := by linarith [le_max_right (Z 0).re (Z 1).re]
      linarith
    have hden_ge : 576 / 625 ≤ ‖f₀‖ ^ 2 := by nlinarith
    have hexp_pos : 0 < Real.exp (2 * ((Z 2).re - (Z 0).re)) := Real.exp_pos _
    calc 4 * Real.exp ((Z 1).re - (Z 0).re) / (Real.exp (2 * ((Z 2).re - (Z 0).re)) * ‖f₀‖ ^ 2)
        = 4 * (Real.exp ((Z 1).re - (Z 0).re) / Real.exp (2 * ((Z 2).re - (Z 0).re))) /
            ‖f₀‖ ^ 2 := by ring
      _ ≤ 4 * Real.exp (-2 * Δ) / (576 / 625) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
      _ ≤ 5 * Real.exp (-2 * Δ) := by
          have : 0 < Real.exp (-2 * Δ) := Real.exp_pos _
          linarith
  have he2_lt : Real.exp (-2 * Δ) ≤ Real.exp (-Δ) / 50 := by
    have : Real.exp (-2 * Δ) = Real.exp (-Δ) * Real.exp (-Δ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left he_lt.le (Real.exp_pos _).le
  have hw_quarter : ‖w‖ ≤ 1 / 4 := by linarith [hw_bound, he2_lt, he_lt]
  have hrt := sqrt_one_sub_bound hw_quarter
  set r := Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - w))
  set q₂ : ℂ := (1 + r) / 2
  have hq₂_diff : ‖q₂ - 1‖ ≤ Real.exp (-Δ) / 20 := by
    have heq : q₂ - 1 = (r - 1) / 2 := by dsimp [q₂]; ring
    rw [heq, norm_div, Complex.norm_ofNat]
    have h1 : ‖r - 1‖ ≤ ‖w‖ := hrt.2.2
    linarith [hw_bound, he2_lt]
  have hq₂_ne : q₂ ≠ 0 := by
    intro h
    have h1 : ‖q₂ - 1‖ = 1 := by rw [h]; norm_num
    linarith [hq₂_diff, he_lt]
  set fq : ℂ := f₀ * q₂
  have hfq_diff : ‖fq - 1‖ ≤ 3 * Real.exp (-Δ) := by
    have heq : fq - 1 = f₀ * (q₂ - 1) + (f₀ - 1) := by dsimp [fq]; ring
    rw [heq]
    calc ‖f₀ * (q₂ - 1) + (f₀ - 1)‖
        ≤ ‖f₀ * (q₂ - 1)‖ + ‖f₀ - 1‖ := norm_add_le _ _
      _ = ‖f₀‖ * ‖q₂ - 1‖ + ‖f₀ - 1‖ := by rw [norm_mul]
      _ ≤ (26 / 25) * (Real.exp (-Δ) / 20) + 2 * Real.exp (-Δ) :=
          add_le_add (mul_le_mul hf₀_le hq₂_diff (norm_nonneg _) (by norm_num)) hf₀_diff
      _ ≤ 3 * Real.exp (-Δ) := by
          have : 0 < Real.exp (-Δ) := Real.exp_pos _
          linarith
  have hfq_quarter : ‖fq - 1‖ ≤ 1 / 4 := by linarith [hfq_diff, he_lt]
  have hfq_arg : |fq.arg| ≤ 9 * Real.exp (-Δ) := by
    have hδ0 : 0 ≤ 3 * Real.exp (-Δ) := by positivity
    have hδ4 : 3 * Real.exp (-Δ) ≤ 1 / 4 := by linarith [he_lt]
    have := arg_abs_le_of_norm_sub_one_le hδ0 hδ4 hfq_diff
    linarith
  have hfq_ne : fq ≠ 0 := fun h => by
    rw [h, zero_sub, norm_neg, norm_one] at hfq_quarter; norm_num at hfq_quarter
  set t₂ : ℂ := (S / 2) * (1 + r)
  set t₁ : ℂ := p / t₂
  have ht₂_eq : t₂ = (W 2 / W 0) * fq := by
    dsimp [t₂, fq, q₂]
    rw [hS_eq]
    ring
  have ht₂_ne : t₂ ≠ 0 := by
    rw [ht₂_eq]
    exact mul_ne_zero (div_ne_zero (hW_ne 2) (hW_ne 0)) hfq_ne
  have ht₁_ne : t₁ ≠ 0 := div_ne_zero (div_ne_zero (hW_ne 1) (hW_ne 0)) ht₂_ne
  have hsum : t₁ + t₂ = S := by
    have hprod_t : t₂ * ((S / 2) * (1 - r)) = p := by
      dsimp [t₂]
      have : (S / 2) * (1 + r) * ((S / 2) * (1 - r)) = (S ^ 2 / 4) * (1 - r ^ 2) := by ring
      rw [this, hrt.1]
      dsimp [w]
      field_simp [hS_ne]
      ring
    have ht₁_alt : t₁ = (S / 2) * (1 - r) := by
      dsimp [t₁]
      rw [div_eq_iff ht₂_ne, mul_comm, hprod_t]
    rw [ht₁_alt]
    dsimp [t₂]
    ring
  have hprod : t₁ * t₂ = p := div_mul_cancel₀ p ht₂_ne
  have hW_polar : ∀ k : Fin 3,
      W k = -(((Real.exp (Z k).re : ℝ) : ℂ) *
        Complex.exp (((Z k).im : ℂ) * Complex.I)) := fun k => by
    simp only [W, invExpMap3]
    conv_lhs => rw [← Complex.re_add_im (Z k)]
    rw [Complex.exp_add, ← Complex.ofReal_exp]
  have hW20 : W 2 / W 0 = ((Real.exp ((Z 2).re - (Z 0).re) : ℝ) : ℂ) *
      Complex.exp (((((Z 2).im - (Z 0).im : ℝ) : ℂ)) * Complex.I) := by
    rw [hW_polar 2, hW_polar 0, neg_div_neg_eq, mul_div_mul_comm, ← Complex.ofReal_div,
      ← Real.exp_sub, ← Complex.exp_sub]
    congr 2
    push_cast; ring
  have hW12 : W 1 / W 2 = ((Real.exp ((Z 1).re - (Z 2).re) : ℝ) : ℂ) *
      Complex.exp (((((Z 1).im - (Z 2).im : ℝ) : ℂ)) * Complex.I) := by
    rw [hW_polar 1, hW_polar 2, neg_div_neg_eq, mul_div_mul_comm, ← Complex.ofReal_div,
      ← Real.exp_sub, ← Complex.exp_sub]
    congr 2
    push_cast; ring
  set φ₂ : ℝ := (Z 2).im - (Z 0).im + fq.arg
  set φ₁ : ℝ := (Z 1).im - (Z 2).im - fq.arg
  have ht₂_polar : t₂ = (‖t₂‖ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    have hfq_pol := (Complex.norm_mul_exp_arg_mul_I fq).symm
    have hnorm2 : ‖t₂‖ = Real.exp ((Z 2).re - (Z 0).re) * ‖fq‖ := by
      rw [ht₂_eq, norm_mul, norm_div, hW_norm 2, hW_norm 0, ← Real.exp_sub]
    rw [hnorm2, Complex.ofReal_mul]
    rw [ht₂_eq, hW20]
    conv_lhs => rw [hfq_pol]
    dsimp [φ₂]
    rw [show (((Z 2).im - (Z 0).im + fq.arg : ℝ) : ℂ) * Complex.I =
        (((Z 2).im - (Z 0).im : ℝ) : ℂ) * Complex.I + (fq.arg : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add]
    ring
  have ht₁_polar : t₁ = (‖t₁‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) := by
    have ht₁_eq : t₁ = (W 1 / W 2) * fq⁻¹ := by
      dsimp [t₁, p]
      rw [ht₂_eq]
      field_simp [hW_ne 0, hW_ne 2, hfq_ne]
    have hfq_inv_pol : fq⁻¹ = ((‖fq‖⁻¹ : ℝ) : ℂ) * Complex.exp (-(fq.arg : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I fq]
      rw [mul_inv, ← Complex.exp_neg, ← Complex.ofReal_inv]
      ring_nf
    have hnorm1 : ‖t₁‖ = Real.exp ((Z 1).re - (Z 2).re) * ‖fq‖⁻¹ := by
      rw [ht₁_eq, norm_mul, norm_inv, norm_div, hW_norm 1, hW_norm 2, ← Real.exp_sub]
    rw [hnorm1, Complex.ofReal_mul]
    rw [ht₁_eq, hW12, hfq_inv_pol]
    dsimp [φ₁]
    rw [show (((Z 1).im - (Z 2).im - fq.arg : ℝ) : ℂ) * Complex.I =
        (((Z 1).im - (Z 2).im : ℝ) : ℂ) * Complex.I + (-(fq.arg : ℂ) * Complex.I) by
          push_cast; ring,
      Complex.exp_add]
    ring
  have hperm1 : permInv3 1 W = W := by
    ext k; fin_cases k <;> rfl
  have hcut0 : permInv3 1 W 0 ∉ nonnegRealRay := by rw [hperm1]; exact hcut 0
  have hcut1 : permInv3 1 W 1 ∉ nonnegRealRay := by rw [hperm1]; exact hcut 1
  have hcarg : cutArg (permInv3 1 W 0) = (Z 0).im := by
    rw [hperm1]; exact neg_invExpMap3_arg hZ 0
  have hφ_err : |fq.arg| < margin / 2 := by
    have : 0 < Real.exp (-Δ) := Real.exp_pos _
    linarith [hfq_arg, hm_err]
  have hφ₁_abs : |φ₁| < Real.pi - margin / 2 := by
    dsimp [φ₁]
    have := abs_sub ((Z 1).im - (Z 2).im) fq.arg
    linarith [abs_le.mp hfq_arg, hθ_12]
  have hφ₂_abs : |φ₂| < Real.pi - margin / 2 := by
    dsimp [φ₂]
    have := abs_add_le ((Z 2).im - (Z 0).im) fq.arg
    linarith [abs_le.mp hfq_arg, hθ_20]
  have hφ₁_Ioo : φ₁ ∈ Ioo (-Real.pi) Real.pi := by
    have := abs_lt.mp hφ₁_abs; exact ⟨by linarith, by linarith⟩
  have hφ₂_Ioo : φ₂ ∈ Ioo (-Real.pi) Real.pi := by
    have := abs_lt.mp hφ₂_abs; exact ⟨by linarith, by linarith⟩
  have hlo1 : max 0 φ₁ < min Real.pi (Real.pi + φ₁) := by
    rcases le_total 0 φ₁ with h | h
    · rw [max_eq_right h, min_eq_left (by linarith)]; exact hφ₁_Ioo.2
    · rw [max_eq_left h, min_eq_right (by linarith)]; linarith [hφ₁_Ioo.1]
  have hlo2 : max 0 φ₂ < min Real.pi (Real.pi + φ₂) := by
    rcases le_total 0 φ₂ with h | h
    · rw [max_eq_right h, min_eq_left (by linarith)]; exact hφ₂_Ioo.2
    · rw [max_eq_left h, min_eq_right (by linarith)]; linarith [hφ₂_Ioo.1]
  have h0_mem := hθ_k 0
  have h1_mem := hθ_k 1
  have h2_mem := hθ_k 2
  have h012_mem := abs_lt.mp hθ_012
  have hfg := abs_lt.mp hφ_err
  have hA0_lo : max 0 φ₁ + max 0 φ₂ < Real.pi - cutArg (permInv3 1 W 0) := by
    rw [hcarg]
    rcases max_cases (0 : ℝ) φ₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases max_cases (0 : ℝ) φ₂ with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2]
    · linarith [h0_mem.2]
    · dsimp [φ₂]; linarith [h2_mem.2]
    · dsimp [φ₁]; linarith [h012_mem.2]
    · dsimp [φ₁, φ₂]; linarith [h1_mem.2]
  have hA0_hi : Real.pi - cutArg (permInv3 1 W 0) <
      min Real.pi (Real.pi + φ₁) + min Real.pi (Real.pi + φ₂) := by
    rw [hcarg]
    rcases min_cases Real.pi (Real.pi + φ₁) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases min_cases Real.pi (Real.pi + φ₂) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2]
    · linarith [h0_mem.1]
    · dsimp [φ₂]; linarith [h2_mem.1]
    · dsimp [φ₁]; linarith [h012_mem.1]
    · dsimp [φ₁, φ₂]; linarith [h1_mem.1]
  refine mem_invariantPermutedTube3_of_perm_quadRoots_phase 1 hcut0 hcut1 ht₁_ne ht₂_ne φ₁ φ₂
    ht₁_polar ht₂_polar ?_ ?_ hlo1 hlo2 hA0_lo hA0_hi
  · rw [hperm1]; exact hsum
  · rw [hperm1]; exact hprod

def domDelta (α : ℝ) : ℝ :=
  Real.log (1024 / α) + 4

def domM (α : ℝ) : ℝ :=
  domDelta α + 32 + 2 * |Real.log (α / (16 * Real.pi))| + 2 * |Real.log (α / (32 * Real.pi))|

def domW (α θc : ℝ) : Set (Fin 3 → ℂ) :=
  {Z | (Z 0).im ∈ Ioo 0 (Real.pi - 3 * α / 4) ∧
    (Z 1).im ∈ Ioo 0 (Real.pi - 3 * α / 4) ∧
    (Z 2).im ∈ Ioo (α / 3) (Real.pi - 3 * α / 4) ∧
    |(Z 2).im - θc| < α / 16 ∧
    max (Z 0).re (Z 1).re + domM α < (Z 2).re}

def domW' (α θc : ℝ) : Set (Fin 3 → ℂ) :=
  {Z | (Z 0).im ∈ Ioo 0 (Real.pi - α) ∧
    (Z 1).im ∈ Ioo 0 (Real.pi - α) ∧
    (Z 2).im ∈ Ioo (α / 2) (Real.pi - α) ∧
    |(Z 2).im - θc| < α / 32 ∧
    max (Z 0).re (Z 1).re + domM α + 1 < (Z 2).re}

def domB0 (α θc : ℝ) : Set (Fin 3 → ℂ) :=
  {Z ∈ domW α θc | (Z 0).im ∈ Ioo (α / 8) (α / 4) ∧ (Z 1).im ∈ Ioo (α / 8) (α / 4)}

def domZ : Set (Fin 3 → ℂ) :=
  {Z ∈ TubeDomain logStripBase3 | invExpMap3 Z ∈ m5D1Domain3}

lemma domDelta_ge_four {α : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2) : 4 ≤ domDelta α := by
  dsimp [domDelta]
  have hgt : 1 < 1024 / α := by rw [one_lt_div hα0]; linarith
  linarith [Real.log_pos hgt]

lemma domM_gt_domDelta (α : ℝ) : domDelta α + 32 ≤ domM α := by
  dsimp [domM]
  linarith [abs_nonneg (Real.log (α / (16 * Real.pi))),
    abs_nonneg (Real.log (α / (32 * Real.pi)))]

lemma exp_neg_domDelta_le {α : ℝ} (hα0 : 0 < α) :
    Real.exp (-domDelta α) ≤ α / 1024 * Real.exp (-4) := by
  dsimp [domDelta]
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hα0), inv_div]

private lemma mem_gt_convex {a b u x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : u < x) (hy : u < y) : u < a * x + b * y := by
  rcases le_total x y with h | h
  · have h1 : b * x ≤ b * y := mul_le_mul_of_nonneg_left h hb
    have h2 : a * x + b * x = x := by linear_combination x * hab
    linarith
  · have h1 : a * y ≤ a * x := mul_le_mul_of_nonneg_left h ha
    have h2 : a * y + b * y = y := by linear_combination y * hab
    linarith

lemma mem_Ioo_convex {a b u v x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ∈ Ioo u v) (hy : y ∈ Ioo u v) : a * x + b * y ∈ Ioo u v :=
  ⟨mem_gt_convex ha hb hab hx.1 hy.1, by
    have h := mem_gt_convex ha hb hab (neg_lt_neg hx.2) (neg_lt_neg hy.2)
    linarith⟩

lemma isOpen_domW (α θc : ℝ) : IsOpen (domW α θc) := by
  have heq : domW α θc =
      ({Z : Fin 3 → ℂ | (Z 0).im ∈ Ioo 0 (Real.pi - 3 * α / 4)} ∩
       {Z : Fin 3 → ℂ | (Z 1).im ∈ Ioo 0 (Real.pi - 3 * α / 4)}) ∩
      ({Z : Fin 3 → ℂ | (Z 2).im ∈ Ioo (α / 3) (Real.pi - 3 * α / 4)} ∩
       {Z : Fin 3 → ℂ | |(Z 2).im - θc| < α / 16}) ∩
      ({Z : Fin 3 → ℂ | (Z 0).re + domM α < (Z 2).re} ∩
       {Z : Fin 3 → ℂ | (Z 1).re + domM α < (Z 2).re}) := by
    ext Z
    simp only [domW, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      exact ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩,
        ⟨lt_of_le_of_lt (add_le_add_left (le_max_left _ _) _) h4,
         lt_of_le_of_lt (add_le_add_left (le_max_right _ _) _) h4⟩⟩
    · rintro ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨h4a, h4b⟩⟩
      exact ⟨h0, h1, h2, h3, by
        rcases le_total (Z 0).re (Z 1).re with h | h <;>
          [simpa [max_eq_right h] using h4b; simpa [max_eq_left h] using h4a]⟩
  rw [heq]
  refine ((IsOpen.inter ?_ ?_).inter (IsOpen.inter ?_ ?_)).inter (IsOpen.inter ?_ ?_)
  · exact isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply 0))
  · exact isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply 1))
  · exact isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply 2))
  · exact isOpen_lt (continuous_abs.comp ((Complex.continuous_im.comp (continuous_apply 2)).sub
      continuous_const)) continuous_const
  · exact isOpen_lt ((Complex.continuous_re.comp (continuous_apply 0)).add continuous_const)
      (Complex.continuous_re.comp (continuous_apply 2))
  · exact isOpen_lt ((Complex.continuous_re.comp (continuous_apply 1)).add continuous_const)
      (Complex.continuous_re.comp (continuous_apply 2))

lemma isOpen_domW' (α θc : ℝ) : IsOpen (domW' α θc) := by
  have heq : domW' α θc =
      ({Z : Fin 3 → ℂ | (Z 0).im ∈ Ioo 0 (Real.pi - α)} ∩
       {Z : Fin 3 → ℂ | (Z 1).im ∈ Ioo 0 (Real.pi - α)}) ∩
      ({Z : Fin 3 → ℂ | (Z 2).im ∈ Ioo (α / 2) (Real.pi - α)} ∩
       {Z : Fin 3 → ℂ | |(Z 2).im - θc| < α / 32}) ∩
      ({Z : Fin 3 → ℂ | (Z 0).re + domM α + 1 < (Z 2).re} ∩
       {Z : Fin 3 → ℂ | (Z 1).re + domM α + 1 < (Z 2).re}) := by
    ext Z
    simp only [domW', Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      exact ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩,
        ⟨lt_of_le_of_lt (by linarith [le_max_left (Z 0).re (Z 1).re]) h4,
         lt_of_le_of_lt (by linarith [le_max_right (Z 0).re (Z 1).re]) h4⟩⟩
    · rintro ⟨⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ⟨h4a, h4b⟩⟩
      exact ⟨h0, h1, h2, h3, by
        rcases le_total (Z 0).re (Z 1).re with h | h <;>
          [linarith [max_eq_right h]; linarith [max_eq_left h]]⟩
  rw [heq]
  refine ((IsOpen.inter ?_ ?_).inter (IsOpen.inter ?_ ?_)).inter (IsOpen.inter ?_ ?_)
  · exact isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply 0))
  · exact isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply 1))
  · exact isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply 2))
  · exact isOpen_lt (continuous_abs.comp ((Complex.continuous_im.comp (continuous_apply 2)).sub
      continuous_const)) continuous_const
  · exact isOpen_lt (((Complex.continuous_re.comp (continuous_apply 0)).add continuous_const).add
      continuous_const) (Complex.continuous_re.comp (continuous_apply 2))
  · exact isOpen_lt (((Complex.continuous_re.comp (continuous_apply 1)).add continuous_const).add
      continuous_const) (Complex.continuous_re.comp (continuous_apply 2))

private lemma mem_max_add_lt_convex {a b c x0 x1 x2 y0 y1 y2 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx : max x0 x1 + c < x2) (hy : max y0 y1 + c < y2) :
    max (a * x0 + b * y0) (a * x1 + b * y1) + c < a * x2 + b * y2 := by
  have hx0 : c < x2 - x0 := by linarith [le_max_left x0 x1]
  have hx1 : c < x2 - x1 := by linarith [le_max_right x0 x1]
  have hy0 : c < y2 - y0 := by linarith [le_max_left y0 y1]
  have hy1 : c < y2 - y1 := by linarith [le_max_right y0 y1]
  have h0 : c < a * (x2 - x0) + b * (y2 - y0) := mem_gt_convex ha hb hab hx0 hy0
  have h1 : c < a * (x2 - x1) + b * (y2 - y1) := mem_gt_convex ha hb hab hx1 hy1
  rcases le_total (a * x0 + b * y0) (a * x1 + b * y1) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma convex_domW (α θc : ℝ) : Convex ℝ (domW α θc) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      mem_Ioo_convex ha hb hab hx.1 hy.1
  · simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      mem_Ioo_convex ha hb hab hx.2.1 hy.2.1
  · simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      mem_Ioo_convex ha hb hab hx.2.2.1 hy.2.2.1
  · rw [abs_lt]
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hsub : a * (x 2).im + b * (y 2).im - θc =
        a * ((x 2).im - θc) + b * ((y 2).im - θc) := by
      calc a * (x 2).im + b * (y 2).im - θc
          = a * (x 2).im + b * (y 2).im - (a + b) * θc := by rw [hab, one_mul]
        _ = a * ((x 2).im - θc) + b * ((y 2).im - θc) := by ring
    rw [hsub]
    exact mem_Ioo_convex ha hb hab (abs_lt.mp hx.2.2.2.1) (abs_lt.mp hy.2.2.2.1)
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mem_max_add_lt_convex ha hb hab hx.2.2.2.2 hy.2.2.2.2

lemma convex_domW' (α θc : ℝ) : Convex ℝ (domW' α θc) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      mem_Ioo_convex ha hb hab hx.1 hy.1
  · simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      mem_Ioo_convex ha hb hab hx.2.1 hy.2.1
  · simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      mem_Ioo_convex ha hb hab hx.2.2.1 hy.2.2.1
  · rw [abs_lt]
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have hsub : a * (x 2).im + b * (y 2).im - θc =
        a * ((x 2).im - θc) + b * ((y 2).im - θc) := by
      calc a * (x 2).im + b * (y 2).im - θc
          = a * (x 2).im + b * (y 2).im - (a + b) * θc := by rw [hab, one_mul]
        _ = a * ((x 2).im - θc) + b * ((y 2).im - θc) := by ring
    rw [hsub]
    exact mem_Ioo_convex ha hb hab (abs_lt.mp hx.2.2.2.1) (abs_lt.mp hy.2.2.2.1)
  · simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : max (x 0).re (x 1).re + (domM α + 1) < (x 2).re := by linarith [hx.2.2.2.2]
    have hy' : max (y 0).re (y 1).re + (domM α + 1) < (y 2).re := by linarith [hy.2.2.2.2]
    linarith [mem_max_add_lt_convex ha hb hab hx' hy']

lemma domW'_subset_domW {α θc : ℝ} (hα : 0 < α) : domW' α θc ⊆ domW α θc := by
  intro Z hZ
  refine ⟨⟨hZ.1.1, by linarith [hZ.1.2]⟩, ⟨hZ.2.1.1, by linarith [hZ.2.1.2]⟩,
    ⟨by linarith [hZ.2.2.1.1], by linarith [hZ.2.2.1.2]⟩,
    by linarith [hZ.2.2.2.1], by linarith [hZ.2.2.2.2]⟩

lemma domW_subset_pppStripBase3 {α θc : ℝ} (hα : 0 < α) (Z : Fin 3 → ℂ) (hZ : Z ∈ domW α θc) :
    Z ∈ TubeDomain pppStripBase3 := by
  intro k
  fin_cases k <;> dsimp [pppStripBase3]
  · exact ⟨hZ.1.1, by linarith [hZ.1.2, hα]⟩
  · exact ⟨hZ.2.1.1, by linarith [hZ.2.1.2, hα]⟩
  · exact ⟨by linarith [hZ.2.2.1.1, hα], by linarith [hZ.2.2.1.2, hα]⟩

lemma isOpen_domB0 (α θc : ℝ) : IsOpen (domB0 α θc) := by
  rw [show domB0 α θc = domW α θc ∩
      ({Z : Fin 3 → ℂ | (Z 0).im ∈ Ioo (α / 8) (α / 4)} ∩
        {Z : Fin 3 → ℂ | (Z 1).im ∈ Ioo (α / 8) (α / 4)}) by
    ext Z; simp [domB0, and_assoc]; tauto]
  refine (isOpen_domW α θc).inter (IsOpen.inter ?_ ?_)
  · exact isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply 0))
  · exact isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_apply 1))

lemma convex_domB0 (α θc : ℝ) : Convex ℝ (domB0 α θc) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_domW α θc hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      mem_Ioo_convex ha hb hab hx.2.1 hy.2.1
  · simpa only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using
      mem_Ioo_convex ha hb hab hx.2.2 hy.2.2

def domCenter (α θc : ℝ) : Fin 3 → ℂ :=
  fun k =>
    if k = 0 then (3 * α / 16 : ℝ) * Complex.I
    else if k = 1 then (3 * α / 16 : ℝ) * Complex.I
    else ((domM α + 2 : ℝ) : ℂ) + (θc : ℂ) * Complex.I

lemma domCenter_mem_domW' {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) : domCenter α θc ∈ domW' α θc := by
  have hpi : Real.pi > 3 := Real.pi_gt_three
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [domCenter, ↓reduceIte, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    exact ⟨by linarith, by linarith⟩
  · simp only [domCenter, ↓reduceIte, Fin.isValue, one_ne_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
      add_zero]
    exact ⟨by linarith, by linarith⟩
  · simp only [domCenter, Fin.isValue, Fin.reduceEq, ↓reduceIte, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add]
    exact ⟨hθ.1, hθ.2⟩
  · simp only [domCenter, Fin.isValue, Fin.reduceEq, ↓reduceIte, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.I_re, mul_zero, add_zero, zero_add, sub_self, abs_zero]
    linarith
  · simp only [domCenter, ↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_zero, Complex.add_re, max_self]
    linarith

lemma domCenter_mem_domB0 {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) : domCenter α θc ∈ domB0 α θc := by
  refine ⟨domW'_subset_domW hα0 (domCenter_mem_domW' hα0 hαh hθ), ?_, ?_⟩
  · simp only [domCenter, ↓reduceIte, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    exact ⟨by linarith, by linarith⟩
  · simp only [domCenter, ↓reduceIte, Fin.isValue, one_ne_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
      add_zero]
    exact ⟨by linarith, by linarith⟩

lemma domB0_subset_domZ {α θc : ℝ} (hα0 : 0 < α) :
    domB0 α θc ⊆ domW α θc ∩ domZ := by
  intro Z ⟨hW, h0, h1⟩
  have hppp : Z ∈ TubeDomain pppStripBase3 := domW_subset_pppStripBase3 hα0 Z hW
  have hball : Z ∈ TubeDomain ballXBase3 := by
    refine ⟨pppStripBase3_subset_logStripBase3 hppp, ?_⟩
    have h0pos : 0 < (Z 0).im := (hppp 0).1
    have h1pos : 0 < (Z 1).im := (hppp 1).1
    have h2pos : 0 < (Z 2).im := (hppp 2).1
    dsimp [TubeDomain, ballXBase3]
    rw [abs_of_pos h0pos, abs_of_pos h1pos, abs_of_pos h2pos]
    linarith [h0.2, h1.2, hW.2.2.1.2]
  exact ⟨hW, pppStripBase3_subset_logStripBase3 hppp, mem_m5D1Domain3_of_ballX hball⟩

lemma im_neg_arg_neg {z : ℂ} (hz : z.im < 0) :
    -Real.pi < z.arg ∧ z.arg < 0 := by
  have h1 := Complex.arg_mem_Ioc z
  have hlt : z.arg < 0 := by
    by_contra h
    push Not at h
    have him : 0 ≤ z.im := by
      rw [← Complex.norm_mul_sin_arg z]
      exact mul_nonneg (norm_nonneg z) (Real.sin_nonneg_of_nonneg_of_le_pi h h1.2)
    linarith
  have hgt : -Real.pi < z.arg := by
    by_contra h
    push Not at h
    have hle : z.arg = -Real.pi := le_antisymm (by linarith) h1.1.le
    have hneg : z.arg ∈ Set.Ioc (-Real.pi) Real.pi := h1
    exact absurd hle hneg.1.ne'
  exact ⟨hgt, hlt⟩

private lemma sin_nonpos_of_pi_le_two_pi (x : ℝ) (h1 : Real.pi ≤ x) (h2 : x ≤ 2 * Real.pi) :
    Real.sin x ≤ 0 := by
  have h : 0 ≤ Real.sin (x - Real.pi) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at h
  linarith

lemma exp_ofReal_mul_I_im (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
  rw [Complex.exp_mul_I, Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_im, Complex.I_re]
  ring

lemma im_pos_arg_mem_Ioo {w : ℂ} (hw : 0 < w.im) : w.arg ∈ Ioo 0 Real.pi := by
  have h1 := Complex.arg_mem_Ioc w
  have hgt : 0 < w.arg := by
    by_contra hle; push Not at hle
    have him : w.im ≤ 0 := by
      rw [← Complex.norm_mul_sin_arg w]
      have hsin : Real.sin w.arg ≤ 0 := by
        have hpos : 0 ≤ Real.sin (-w.arg) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h1.1])
        rw [Real.sin_neg] at hpos; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hsin
    linarith
  have hlt : w.arg < Real.pi := by
    by_contra hge; push Not at hge
    have heq : w.arg = Real.pi := le_antisymm h1.2 hge
    have : w.im = 0 := by rw [← Complex.norm_mul_sin_arg w, heq, Real.sin_pi, mul_zero]
    linarith
  exact ⟨hgt, hlt⟩

lemma neg_mul_im_pos_iff_arg {u v : ℂ} (hu : u.im < 0) (hv : v.im < 0) :
    0 < (-(u * v)).im ↔ (-u.arg) + (-v.arg) < Real.pi := by
  have hau := im_neg_arg_neg hu
  have hav := im_neg_arg_neg hv
  have hzu : u = (‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I u).symm
  have hzv : v = (‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I v).symm
  have hu_ne : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hu; linarith)
  have hv_ne : 0 < ‖v‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hv; linarith)
  have him : (-(u * v)).im = ‖u‖ * ‖v‖ * Real.sin ((-u.arg) + (-v.arg)) := by
    have hp : u * v = ((‖u‖ * ‖v‖ : ℝ) : ℂ) *
        Complex.exp (((u.arg + v.arg : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hzu, hzv]
      have : ((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I)) *
            ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) =
          ((‖u‖ * ‖v‖ : ℝ) : ℂ) *
            (Complex.exp ((u.arg : ℂ) * Complex.I) * Complex.exp ((v.arg : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [this, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [Complex.neg_im, hp, Complex.im_ofReal_mul, exp_ofReal_mul_I_im]
    rw [show (-u.arg) + (-v.arg) = -(u.arg + v.arg) by ring, Real.sin_neg]
    ring
  rw [him, mul_pos_iff_of_pos_left (mul_pos hu_ne hv_ne)]
  have hs_pos : 0 < (-u.arg) + (-v.arg) := by linarith
  have hs_lt2 : (-u.arg) + (-v.arg) < 2 * Real.pi := by linarith
  constructor
  · intro hsin
    by_contra hge; push Not at hge
    linarith [sin_nonpos_of_pi_le_two_pi ((-u.arg) + (-v.arg)) hge hs_lt2.le]
  · intro hlt
    exact Real.sin_pos_of_pos_of_lt_pi hs_pos hlt

lemma neg_mul_rot_im_pos_iff_arg {u v : ℂ} {c : ℝ} (hu : u.im < 0) (hv : v.im < 0)
    (hc0 : 0 < c) (hcpi : c < Real.pi) (hpos : 0 < (-(u * v)).im) :
    0 < ((-(u * v)) * Complex.exp ((c : ℂ) * Complex.I)).im ↔
      c < (-u.arg) + (-v.arg) := by
  have hau := im_neg_arg_neg hu
  have hav := im_neg_arg_neg hv
  have hsum_lt := (neg_mul_im_pos_iff_arg hu hv).mp hpos
  have hzu : u = (‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I u).symm
  have hzv : v = (‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I v).symm
  have hu_ne : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hu; linarith)
  have hv_ne : 0 < ‖v‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hv; linarith)
  have hneg1 : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by rw [Complex.exp_pi_mul_I]
  have him : ((-(u * v)) * Complex.exp ((c : ℂ) * Complex.I)).im =
      ‖u‖ * ‖v‖ * Real.sin (Real.pi - ((-u.arg) + (-v.arg) - c)) := by
    have hprod : (-(u * v)) * Complex.exp ((c : ℂ) * Complex.I) =
        ((‖u‖ * ‖v‖ : ℝ) : ℂ) *
          Complex.exp (((Real.pi - ((-u.arg) + (-v.arg) - c) : ℝ) : ℂ) * Complex.I) := by
      calc (-(u * v)) * Complex.exp ((c : ℂ) * Complex.I)
          = (-1 : ℂ) * (u * v) * Complex.exp ((c : ℂ) * Complex.I) := by ring
        _ = Complex.exp ((Real.pi : ℂ) * Complex.I) *
              (((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I)) *
               ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I))) *
              Complex.exp ((c : ℂ) * Complex.I) := by
            conv_lhs => rw [hneg1, hzu, hzv]
        _ = ((‖u‖ * ‖v‖ : ℝ) : ℂ) *
              (Complex.exp ((Real.pi : ℂ) * Complex.I) *
               Complex.exp ((u.arg : ℂ) * Complex.I) *
               Complex.exp ((v.arg : ℂ) * Complex.I) *
               Complex.exp ((c : ℂ) * Complex.I)) := by
            push_cast; ring
        _ = ((‖u‖ * ‖v‖ : ℝ) : ℂ) *
              Complex.exp (((Real.pi - ((-u.arg) + (-v.arg) - c) : ℝ) : ℂ) * Complex.I) := by
            congr 1
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; push_cast; ring
    rw [hprod, Complex.im_ofReal_mul, exp_ofReal_mul_I_im]
  rw [him, mul_pos_iff_of_pos_left (mul_pos hu_ne hv_ne)]
  constructor
  · intro hsin
    by_contra hle; push Not at hle
    have hnp := sin_nonpos_of_pi_le_two_pi (Real.pi - ((-u.arg) + (-v.arg) - c))
      (by linarith) (by linarith)
    linarith
  · intro hlt
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma neg_mul_im_pos_and_rot_iff {u v : ℂ} {c : ℝ} (hu : u.im < 0) (hv : v.im < 0)
    (hc0 : 0 < c) (hcpi : c < Real.pi) :
    (0 < (-(u * v)).im ∧ 0 < ((-(u * v)) * Complex.exp ((c : ℂ) * Complex.I)).im) ↔
      (-u.arg) + (-v.arg) ∈ Ioo c Real.pi := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(neg_mul_rot_im_pos_iff_arg hu hv hc0 hcpi h1).mp h2,
      (neg_mul_im_pos_iff_arg hu hv).mp h1⟩
  · rintro ⟨hgt, hlt⟩
    have h1 : 0 < (-(u * v)).im := (neg_mul_im_pos_iff_arg hu hv).mpr hlt
    exact ⟨h1, (neg_mul_rot_im_pos_iff_arg hu hv hc0 hcpi h1).mpr hgt⟩

lemma im_neg_iff_exp_arg {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain pppStripBase3)
    (k : Fin 3) : (invExpMap3 Z k).im < 0 := by
  have hk : (Z k).im ∈ Ioo 0 Real.pi := hZ k
  dsimp [invExpMap3]
  rw [Complex.exp_im]
  have hpos : 0 < Real.exp (Z k).re * Real.sin (Z k).im :=
    mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hk.1 hk.2)
  linarith

lemma neg_invExpMap3_eq_exp_sub_pi {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain pppStripBase3)
    (k : Fin 3) : (invExpMap3 Z k).arg = (Z k).im - Real.pi := by
  have hk : (Z k).im ∈ Ioo 0 Real.pi := hZ k
  have hinv : invExpMap3 Z k =
      ((Real.exp (Z k).re : ℝ) : ℂ) *
        Complex.exp ((((Z k).im - Real.pi : ℝ) : ℂ) * Complex.I) := by
    dsimp [invExpMap3]
    conv_lhs =>
      rw [show Z k = ((Z k).re : ℂ) + ((Z k).im : ℂ) * Complex.I from
        (Complex.re_add_im (Z k)).symm]
      rw [Complex.exp_add, ← Complex.ofReal_exp]
    have hpi : Complex.exp ((-Real.pi : ℂ) * Complex.I) = -1 := by
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    calc -(((Real.exp (Z k).re : ℝ) : ℂ) * Complex.exp (((Z k).im : ℂ) * Complex.I))
        = ((Real.exp (Z k).re : ℝ) : ℂ) *
            (Complex.exp (((Z k).im : ℂ) * Complex.I) * (-1)) := by ring
      _ = ((Real.exp (Z k).re : ℝ) : ℂ) *
            (Complex.exp (((Z k).im : ℂ) * Complex.I) *
             Complex.exp ((-Real.pi : ℂ) * Complex.I)) := by rw [hpi]
      _ = ((Real.exp (Z k).re : ℝ) : ℂ) *
            Complex.exp ((((Z k).im - Real.pi : ℝ) : ℂ) * Complex.I) := by
          congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hinv, Complex.arg_real_mul _ (Real.exp_pos _), Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).mpr]
  exact ⟨by linarith [hk.1], by linarith [hk.2, Real.pi_pos]⟩

lemma im_neg_sin_arg_bounds {z : ℂ} (hz : z.im < 0) :
    Real.sin (-z.arg) = -z.im / ‖z‖ := by
  have hz_ne : ‖z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (fun h => by rw [h, Complex.zero_im] at hz; linarith)
  have h1 : z.im = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  rw [Real.sin_neg, h1]
  field_simp [hz_ne]

lemma invExpMap3_mem_domW_iff_mul {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (W : Fin 3 → ℂ) (hW_im : ∀ k : Fin 3, (W k).im < 0)
    (h0_rot : 0 < ((-(W 0)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im)
    (h1_rot : 0 < ((-(W 1)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im)
    (h2_θ : (-W 2).arg ∈ Ioo (α / 3) (Real.pi - 3 * α / 4) ∧ |(-W 2).arg - θc| < α / 16)
    (h_re : max (Real.log ‖W 0‖) (Real.log ‖W 1‖) + domM α < Real.log ‖W 2‖) :
    invLogMap3 W ∈ domW α θc := by
  have hlog_re : ∀ k, (invLogMap3 W k).re = Real.log ‖W k‖ := fun k => by
    dsimp [invLogMap3]; rw [Complex.log_re, norm_neg]
  have hlog_im : ∀ k, (invLogMap3 W k).im = (-W k).arg := fun k => by
    dsimp [invLogMap3]; exact Complex.log_im (-W k)
  have harg0_mem : (-W 0).arg ∈ Ioo 0 Real.pi := im_pos_arg_mem_Ioo (by simp [hW_im 0])
  have harg1_mem : (-W 1).arg ∈ Ioo 0 Real.pi := im_pos_arg_mem_Ioo (by simp [hW_im 1])
  have harg_lt : ∀ k : Fin 3,
      (k = 0 ∨ k = 1) → (-W k).arg < Real.pi - 3 * α / 4 := by
    intro k hk
    have hpi : 3 * α / 4 < Real.pi := by linarith [Real.pi_gt_three]
    have hposk : (-W k).arg ∈ Ioo 0 Real.pi := by
      rcases hk with rfl | rfl <;> first | exact harg0_mem | exact harg1_mem
    have hrotk : 0 < ((-(W k)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
      rcases hk with rfl | rfl <;> first | exact h0_rot | exact h1_rot
    have hmul : (-(W k)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I) =
        ((‖-W k‖ : ℝ) : ℂ) *
          Complex.exp (((((-W k).arg + 3 * α / 4 : ℝ) : ℂ)) * Complex.I) := by
      conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I (-W k)).symm]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hmul, Complex.im_ofReal_mul, exp_ofReal_mul_I_im] at hrotk
    have hn : 0 < ‖-W k‖ := norm_pos_iff.mpr (fun h => by
      simp only [neg_eq_zero] at h
      have := hW_im k; rw [h, Complex.zero_im] at this; linarith)
    have hsin : 0 < Real.sin ((-W k).arg + 3 * α / 4) := (mul_pos_iff_of_pos_left hn).mp hrotk
    by_contra hge; push Not at hge
    linarith [sin_nonpos_of_pi_le_two_pi ((-W k).arg + 3 * α / 4)
      (by linarith) (by linarith [hposk.2, hpi])]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hlog_im 0]; exact ⟨harg0_mem.1, harg_lt 0 (Or.inl rfl)⟩
  · rw [hlog_im 1]; exact ⟨harg1_mem.1, harg_lt 1 (Or.inr rfl)⟩
  · rw [hlog_im 2]; exact h2_θ.1
  · rw [hlog_im 2]; exact h2_θ.2
  · rw [hlog_re 0, hlog_re 1, hlog_re 2]; exact h_re

lemma im_neg_mul_arg {u v : ℂ} (hu : u.im < 0) (hv : v.im < 0)
    (hpos : 0 < (-(u * v)).im) : (u * v).arg = u.arg + v.arg := by
  have hau := im_neg_arg_neg hu
  have hav := im_neg_arg_neg hv
  have hlt := (neg_mul_im_pos_iff_arg hu hv).mp hpos
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => by
    rw [h, Complex.zero_im] at hu; linarith)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (fun h => by
    rw [h, Complex.zero_im] at hv; linarith)
  have hprod : u * v =
      ((‖u‖ * ‖v‖ : ℝ) : ℂ) * Complex.exp (((u.arg + v.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u, ← Complex.norm_mul_exp_arg_mul_I v]
    have hmul : ((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I)) *
          ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)) =
        ((‖u‖ * ‖v‖ : ℝ) : ℂ) *
          (Complex.exp ((u.arg : ℂ) * Complex.I) * Complex.exp ((v.arg : ℂ) * Complex.I)) := by
      push_cast; ring
    rw [hmul, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hprod, Complex.arg_real_mul _ (mul_pos hu_pos hv_pos), Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).mpr]
  exact ⟨by linarith, by linarith⟩

private lemma inv11D_slot0_theta_lt {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    {Z : Fin 3 → ℂ} (hZ : Z ∈ domW α θc) {k1 : Fin 3}
    {u₁ u₂ v₁ v₂ : ℂ} (hu₁ : u₁.im < 0) (hu₂ : u₂.im < 0)
    (hv₁ : v₁.im < 0) (hv₂ : v₂.im < 0)
    (hZ2 : invExpMap3 Z 2 = u₁ * u₂) (hZ1 : invExpMap3 Z k1 = v₁ * v₂)
    (hU2_b : ‖(u₁ + v₁) * (u₂ + v₂)‖ ≤ Real.exp (-domM α) * ‖u₁ * u₂‖)
    (hv1_b : ‖v₁‖ ≤ Real.exp (-domM α / 2) * ‖u₁‖) :
    (Z k1).im < α / 8 := by
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hppp : Z ∈ TubeDomain pppStripBase3 := domW_subset_pppStripBase3 hα0 Z hZ
  have heM_lt : Real.exp (-domM α) ≤ α / 1024 * Real.exp (-36) := by
    have hM : domDelta α + 32 ≤ domM α := domM_gt_domDelta α
    have h1 : Real.exp (-domM α) ≤ Real.exp (-domDelta α) * Real.exp (-32) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-domM α) ≤ (α / 1024 * Real.exp (-4)) * Real.exp (-32) :=
          le_trans h1 (mul_le_mul_of_nonneg_right (exp_neg_domDelta_le hα0) (Real.exp_pos _).le)
      _ = α / 1024 * Real.exp (-36) := by rw [mul_assoc, ← Real.exp_add]; congr 2; norm_num
  have he36 : Real.exp (-36) < 1 / 10000 := by
    have h2 : Real.exp (-36) = (Real.exp (-4)) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_four_lt.le 9)
      (by norm_num)
  have heM_tiny : Real.exp (-domM α) < α / 10000000 := by
    have := mul_lt_mul_of_pos_left he36 (by positivity : 0 < α / 1024); linarith
  have heM_half_lt : Real.exp (-domM α / 2) < 1 / 100 := by
    have hsq : Real.exp (-domM α / 2) ^ 2 = Real.exp (-domM α) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have heM2 : Real.exp (-domM α) < 1 / 10000 := by linarith [heM_tiny]
    nlinarith only [Real.exp_pos (-domM α / 2), hsq, heM2]
  have hu1_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr (fun h => by
    rw [h, Complex.zero_im] at hu₁; linarith)
  have hu2_pos : 0 < ‖u₂‖ := norm_pos_iff.mpr (fun h => by
    rw [h, Complex.zero_im] at hu₂; linarith)
  have hsum1_ge_half : (1 / 2) * ‖u₁‖ ≤ ‖u₁ + v₁‖ := by
    have htri := norm_sub_norm_le u₁ (-v₁)
    rw [sub_neg_eq_add, norm_neg] at htri
    have h1 : (1 - Real.exp (-domM α / 2)) * ‖u₁‖ ≤ ‖u₁ + v₁‖ := by linarith
    have h2 : (1 / 2) * ‖u₁‖ ≤ (1 - Real.exp (-domM α / 2)) * ‖u₁‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hu1_pos.le
    linarith
  have hsum2_le : ‖u₂ + v₂‖ ≤ 2 * Real.exp (-domM α) * ‖u₂‖ := by
    rw [norm_mul, norm_mul] at hU2_b
    have h1 : ((1 / 2) * ‖u₁‖) * ‖u₂ + v₂‖ ≤ Real.exp (-domM α) * (‖u₁‖ * ‖u₂‖) :=
      le_trans (mul_le_mul_of_nonneg_right hsum1_ge_half (norm_nonneg _)) hU2_b
    have h2 : ‖u₁‖ * ((1 / 2) * ‖u₂ + v₂‖) ≤ ‖u₁‖ * (Real.exp (-domM α) * ‖u₂‖) := by linarith
    have h3 : (1 / 2) * ‖u₂ + v₂‖ ≤ Real.exp (-domM α) * ‖u₂‖ :=
      le_of_mul_le_mul_left h2 hu1_pos
    linarith
  have hu2_im_le : -u₂.im ≤ 2 * Real.exp (-domM α) * ‖u₂‖ := by
    have h1 : -u₂.im < -(u₂ + v₂).im := by simp only [Complex.add_im]; linarith
    have h3 : -(u₂ + v₂).im ≤ ‖u₂ + v₂‖ := le_trans (neg_le_abs _) (Complex.abs_im_le_norm _)
    linarith
  have hv2_im_le : -v₂.im ≤ 2 * Real.exp (-domM α) * ‖u₂‖ := by
    have h1 : -v₂.im < -(u₂ + v₂).im := by simp only [Complex.add_im]; linarith
    have h3 : -(u₂ + v₂).im ≤ ‖u₂ + v₂‖ := le_trans (neg_le_abs _) (Complex.abs_im_le_norm _)
    linarith
  have hv2_norm_ge : (1 / 2) * ‖u₂‖ ≤ ‖v₂‖ := by
    have htri : ‖u₂‖ - ‖v₂‖ ≤ ‖u₂ + v₂‖ := by
      have := norm_sub_norm_le u₂ (-v₂); rw [sub_neg_eq_add, norm_neg] at this; exact this
    have hb : 2 * Real.exp (-domM α) * ‖u₂‖ ≤ (1 / 2) * ‖u₂‖ :=
      mul_le_mul_of_nonneg_right (by linarith [heM_tiny]) hu2_pos.le
    linarith
  have hZ2_arg : (-u₁.arg) + (-u₂.arg) = Real.pi - (Z 2).im := by
    have hpos2 : 0 < (-(u₁ * u₂)).im := by rw [← hZ2]; exact neg_pos.mpr (im_neg_iff_exp_arg hppp 2)
    have hinv2 := neg_invExpMap3_eq_exp_sub_pi hppp 2
    rw [hZ2, im_neg_mul_arg hu₁ hu₂ hpos2] at hinv2
    linarith
  have hZ1_arg : (-v₁.arg) + (-v₂.arg) = Real.pi - (Z k1).im := by
    have hpos1 : 0 < (-(v₁ * v₂)).im := by
      rw [← hZ1]; exact neg_pos.mpr (im_neg_iff_exp_arg hppp k1)
    have hinv1 := neg_invExpMap3_eq_exp_sub_pi hppp k1
    rw [hZ1, im_neg_mul_arg hv₁ hv₂ hpos1] at hinv1
    linarith
  have hau1 := im_neg_arg_neg hu₁; have hau2 := im_neg_arg_neg hu₂
  have hav1 := im_neg_arg_neg hv₁; have hav2 := im_neg_arg_neg hv₂
  have hu2_arg_lt : -u₂.arg < Real.pi - α / 3 := by linarith [hZ.2.2.1.1]
  have hsin_u2 : Real.sin (-u₂.arg) ≤ 2 * Real.exp (-domM α) := by
    rw [im_neg_sin_arg_bounds hu₂]; exact (div_le_iff₀ hu2_pos).mpr hu2_im_le
  have hu2_arg_half : -u₂.arg < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hs1 : 2 / Real.pi * (Real.pi - (-u₂.arg)) ≤ Real.sin (Real.pi - (-u₂.arg)) :=
      Real.mul_le_sin (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at hs1
    have hs2 : 2 / Real.pi * (α / 3) < 2 / Real.pi * (Real.pi - (-u₂.arg)) :=
      mul_lt_mul_of_pos_left (by linarith) (div_pos two_pos Real.pi_pos)
    have hdiv : (2 : ℝ) / 4 < 2 / Real.pi := div_lt_div_of_pos_left two_pos Real.pi_pos hpi4
    have hs4 : α / 6 < 2 / Real.pi * (α / 3) := by nlinarith only [hα0, hdiv]
    linarith [heM_tiny]
  have hu2_re_gt : (9 / 10 : ℝ) * ‖u₂‖ < u₂.re := by
    have hre_nn : 0 ≤ u₂.re := by
      rw [← Complex.norm_mul_cos_arg u₂]
      exact mul_nonneg hu2_pos.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    have h_im_le : -u₂.im ≤ (1 / 100) * ‖u₂‖ :=
      le_trans hu2_im_le (mul_le_mul_of_nonneg_right (by linarith [heM_tiny]) hu2_pos.le)
    have hsq_im : u₂.im ^ 2 ≤ ((1 / 100) * ‖u₂‖) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith [neg_pos.mpr hu₂])
    have hsq : u₂.re ^ 2 + u₂.im ^ 2 = ‖u₂‖ ^ 2 := by
      simpa [sq, Complex.normSq_apply] using Complex.normSq_eq_norm_sq u₂
    have hre_sq : ((9 / 10 : ℝ) * ‖u₂‖) ^ 2 < u₂.re ^ 2 := by
      have : (81 / 100 : ℝ) * ‖u₂‖ ^ 2 < (1 - 1 / 10000 : ℝ) * ‖u₂‖ ^ 2 :=
        mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hu2_pos)
      linarith [show ((9 / 10 : ℝ) * ‖u₂‖) ^ 2 = (81 / 100 : ℝ) * ‖u₂‖ ^ 2 by ring,
        show ((1 / 100 : ℝ) * ‖u₂‖) ^ 2 = (1 / 10000 : ℝ) * ‖u₂‖ ^ 2 by ring]
    nlinarith only [hre_nn, hre_sq, hu2_pos]
  have hv2_re_neg : v₂.re < -(8 / 10 : ℝ) * ‖u₂‖ := by
    have hsum_re : (u₂ + v₂).re ≤ ‖u₂ + v₂‖ := Complex.re_le_norm (u₂ + v₂)
    have hle : (u₂ + v₂).re ≤ (1 / 100) * ‖u₂‖ :=
      le_trans hsum_re (le_trans hsum2_le
        (mul_le_mul_of_nonneg_right (by linarith [heM_tiny]) hu2_pos.le))
    have heq : (u₂ + v₂).re = u₂.re + v₂.re := Complex.add_re u₂ v₂
    linarith
  have hv2_arg_gt : Real.pi / 2 < -v₂.arg := by
    by_contra hle; push Not at hle
    have hv2_re_nn : 0 ≤ v₂.re := by
      rw [← Complex.norm_mul_cos_arg v₂]
      exact mul_nonneg (norm_nonneg _) (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    linarith [mul_pos (by norm_num : (0 : ℝ) < 8 / 10) hu2_pos]
  have hsin_v2 : Real.sin (Real.pi - (-v₂.arg)) ≤ 4 * Real.exp (-domM α) := by
    rw [Real.sin_pi_sub, im_neg_sin_arg_bounds hv₂, div_le_iff₀ (by linarith)]
    have h1 : 4 * Real.exp (-domM α) * ((1 / 2) * ‖u₂‖) ≤ 4 * Real.exp (-domM α) * ‖v₂‖ :=
      mul_le_mul_of_nonneg_left hv2_norm_ge (by positivity)
    linarith
  have hpi_sub_v2 : Real.pi - (-v₂.arg) ≤ 2 * Real.pi * Real.exp (-domM α) := by
    have hs := Real.mul_le_sin (by linarith : 0 ≤ Real.pi - (-v₂.arg)) (by linarith)
    have : 2 / Real.pi * (Real.pi - (-v₂.arg)) ≤ 4 * Real.exp (-domM α) := by linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    calc Real.pi - (-v₂.arg)
        = (Real.pi / 2) * (2 / Real.pi * (Real.pi - (-v₂.arg))) := by field_simp
      _ ≤ (Real.pi / 2) * (4 * Real.exp (-domM α)) := by gcongr
      _ = 2 * Real.pi * Real.exp (-domM α) := by ring
  have hpi_sub_lt : 2 * Real.pi * Real.exp (-domM α) < α / 8 := by
    have h1 : 2 * Real.pi * Real.exp (-domM α) < 8 * Real.exp (-domM α) :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
    linarith [heM_tiny]
  linarith

lemma ballX_of_invariant11D_slot0 {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    {Z : Fin 3 → ℂ} (hZ : Z ∈ domW α θc) (σ : Equiv.Perm (Fin 3)) (hσ : σ 0 = 2)
    {ζ₁ ζ₂ ξ₁ ξ₂ : ℂ} (hζ₁ : ζ₁.im < 0) (hζ₂ : ζ₂.im < 0) (hξ₁ : ξ₁.im < 0) (hξ₂ : ξ₂.im < 0)
    (h0 : invExpMap3 Z (σ 0) = ζ₁ * ζ₂) (h1 : invExpMap3 Z (σ 1) = ξ₁ * ξ₂)
    (h2 : invExpMap3 Z (σ 2) = (ζ₁ + ξ₁) * (ζ₂ + ξ₂)) :
    Z ∈ TubeDomain ballXBase3 := by
  have hppp : Z ∈ TubeDomain pppStripBase3 := domW_subset_pppStripBase3 hα0 Z hZ
  have hW_norm : ∀ k : Fin 3, ‖invExpMap3 Z k‖ = Real.exp (Z k).re := fun k => by
    dsimp [invExpMap3]; rw [norm_neg, Complex.norm_exp]
  have h_diff_re : ∀ k : Fin 3, (k = 0 ∨ k = 1) → (Z k).re - (Z 2).re < -domM α := by
    intro k hk; rcases hk with rfl | rfl
    · linarith [le_max_left (Z 0).re (Z 1).re, hZ.2.2.2.2]
    · linarith [le_max_right (Z 0).re (Z 1).re, hZ.2.2.2.2]
  have hσ_ne01 : σ 1 ≠ σ 0 := σ.injective.ne (by omega)
  have hσ_ne02 : σ 2 ≠ σ 0 := σ.injective.ne (by omega)
  have h012 : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1 := fun j hj => by
    fin_cases j <;> simp at hj ⊢
  have hσ1_is : σ 1 = 0 ∨ σ 1 = 1 := h012 (σ 1) (fun h => hσ_ne01 (h.trans hσ.symm))
  have hσ2_is : σ 2 = 0 ∨ σ 2 = 1 := h012 (σ 2) (fun h => hσ_ne02 (h.trans hσ.symm))
  have hU1_bound : ‖ξ₁ * ξ₂‖ ≤ Real.exp (-domM α) * ‖ζ₁ * ζ₂‖ := by
    rw [← h1, ← h0, hσ, hW_norm (σ 1), hW_norm 2]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h_diff_re (σ 1) hσ1_is])
  have hU2_bound : ‖(ζ₁ + ξ₁) * (ζ₂ + ξ₂)‖ ≤ Real.exp (-domM α) * ‖ζ₁ * ζ₂‖ := by
    rw [← h2, ← h0, hσ, hW_norm (σ 2), hW_norm 2, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [h_diff_re (σ 2) hσ2_is])
  have hζ₁_pos : 0 < ‖ζ₁‖ := norm_pos_iff.mpr (fun h => by
    rw [h, Complex.zero_im] at hζ₁; linarith)
  have hθ_σ1_lt : (Z (σ 1)).im < α / 8 := by
    by_cases hle : ‖ξ₁‖ ≤ Real.exp (-domM α / 2) * ‖ζ₁‖
    · exact inv11D_slot0_theta_lt hα0 hαh hZ hζ₁ hζ₂ hξ₁ hξ₂ (by rw [← h0, hσ]) h1 hU2_bound hle
    · push Not at hle
      have hξ₂_pos : 0 < ‖ξ₂‖ := norm_pos_iff.mpr (fun h => by
        rw [h, Complex.zero_im] at hξ₂; linarith)
      have hle2 : ‖ξ₂‖ ≤ Real.exp (-domM α / 2) * ‖ζ₂‖ := by
        have h1' : ‖ξ₁‖ * ‖ξ₂‖ ≤ Real.exp (-domM α) * (‖ζ₁‖ * ‖ζ₂‖) := by
          simpa only [norm_mul] using hU1_bound
        have h2' : (Real.exp (-domM α / 2) * ‖ζ₁‖) * ‖ξ₂‖ < ‖ξ₁‖ * ‖ξ₂‖ :=
          mul_lt_mul_of_pos_right hle hξ₂_pos
        have hsq : Real.exp (-domM α) = Real.exp (-domM α / 2) * Real.exp (-domM α / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3' : (Real.exp (-domM α / 2) * ‖ζ₁‖) * ‖ξ₂‖ ≤
            (Real.exp (-domM α / 2) * ‖ζ₁‖) * (Real.exp (-domM α / 2) * ‖ζ₂‖) := by
          rw [hsq] at h1'; linarith
        exact le_of_mul_le_mul_left h3' (mul_pos (Real.exp_pos _) hζ₁_pos)
      have hZ2' : invExpMap3 Z 2 = ζ₂ * ζ₁ := by
        calc invExpMap3 Z 2 = invExpMap3 Z (σ 0) := by rw [hσ]
          _ = ζ₁ * ζ₂ := h0
          _ = ζ₂ * ζ₁ := mul_comm _ _
      have hU2_bound' : ‖(ζ₂ + ξ₂) * (ζ₁ + ξ₁)‖ ≤ Real.exp (-domM α) * ‖ζ₂ * ζ₁‖ := by
        simpa only [mul_comm, add_comm] using hU2_bound
      exact inv11D_slot0_theta_lt hα0 hαh hZ hζ₂ hζ₁ hξ₂ hξ₁
        hZ2' (by rw [h1, mul_comm]) hU2_bound' hle2
  refine ⟨pppStripBase3_subset_logStripBase3 hppp, ?_⟩
  dsimp [ballXBase3]
  rw [abs_of_pos (hppp 0).1, abs_of_pos (hppp 1).1, abs_of_pos (hppp 2).1]
  have hsum_perm : (Z 0).im + (Z 1).im + (Z 2).im = (Z (σ 1)).im + (Z (σ 2)).im + (Z 2).im := by
    rcases hσ1_is with h1s | h1s <;> rcases hσ2_is with h2s | h2s
    · exact absurd (σ.injective (h1s.trans h2s.symm)) (by omega)
    · rw [h1s, h2s]
    · rw [h1s, h2s]; ring
    · exact absurd (σ.injective (h1s.trans h2s.symm)) (by omega)
  have hσ2_lt : (Z (σ 2)).im < Real.pi - 3 * α / 4 := by
    rcases hσ2_is with h2s | h2s <;> [rw [h2s]; rw [h2s]] <;> [exact hZ.1.2; exact hZ.2.1.2]
  linarith [hZ.2.2.1.2]


end QFT

end
