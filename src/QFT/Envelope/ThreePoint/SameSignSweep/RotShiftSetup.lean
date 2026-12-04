import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars
import QFT.Envelope.ThreePoint.SameSignSweep.GluingAndBase

noncomputable section
namespace QFT
open Complex Real Set Metric Filter Topology

private lemma exp_neg_domM_le {α : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2) :
    Real.exp (-domM α) ≤ α ^ 3 / 1000000000 := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h16 : α / (16 * Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three]
  have h32 : α / (32 * Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [Real.pi_gt_three]
  have hlog16 : |Real.log (α / (16 * Real.pi))| = Real.log (16 * Real.pi / α) := by
    rw [abs_of_neg (Real.log_neg (by positivity) h16), ← Real.log_inv, inv_div]
  have he16 : Real.exp (-2 * |Real.log (α / (16 * Real.pi))|) = (α / (16 * Real.pi)) ^ 2 := by
    rw [hlog16, show (-2 : ℝ) * Real.log (16 * Real.pi / α) =
      2 * Real.log (α / (16 * Real.pi)) by
      have hinv : -Real.log (16 * Real.pi / α) = Real.log (α / (16 * Real.pi)) := by
        rw [← Real.log_inv, inv_div]
      linarith]
    rw [show (2 : ℝ) * Real.log (α / (16 * Real.pi)) =
      ((2 : ℕ) : ℝ) * Real.log (α / (16 * Real.pi)) by norm_num]
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have h36 : Real.exp (-36) < 1 / 10000 := by
    have h2 : Real.exp (-36) = (Real.exp (-4)) ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_four_lt.le 9)
      (by norm_num)
  have hsplit : Real.exp (-domM α) ≤
      Real.exp (-domDelta α) * Real.exp (-32) *
        Real.exp (-2 * |Real.log (α / (16 * Real.pi))|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    dsimp [domM]
    linarith [abs_nonneg (Real.log (α / (32 * Real.pi)))]
  have h_re_lt : (α / (16 * Real.pi)) ^ 2 ≤ α ^ 2 / 2304 := by
    have hpi3 : 48 < 16 * Real.pi := by linarith [Real.pi_gt_three]
    have hdiv : α / (16 * Real.pi) ≤ α / 48 :=
      div_le_div_of_nonneg_left hα0.le (by norm_num) hpi3.le
    calc (α / (16 * Real.pi)) ^ 2 ≤ (α / 48) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiv 2
      _ = α ^ 2 / 2304 := by ring
  have he_delta := exp_neg_domDelta_le hα0
  have h_prod1 : Real.exp (-domDelta α) * Real.exp (-32) ≤ α / 1024 * Real.exp (-36) := by
    calc Real.exp (-domDelta α) * Real.exp (-32)
        ≤ (α / 1024 * Real.exp (-4)) * Real.exp (-32) :=
          mul_le_mul_of_nonneg_right he_delta (Real.exp_pos _).le
      _ = α / 1024 * Real.exp (-36) := by rw [mul_assoc, ← Real.exp_add]; congr 2; norm_num
  have h_prod2 : Real.exp (-domM α) ≤ (α / 1024 * (1 / 10000)) * (α ^ 2 / 2304) := by
    refine le_trans hsplit ?_
    rw [he16]
    refine mul_le_mul (le_trans h_prod1 (mul_le_mul_of_nonneg_left h36.le (by positivity)))
      h_re_lt (by positivity) (by positivity)
  linarith [show (α / 1024 * (1 / 10000)) * (α ^ 2 / 2304) ≤ α ^ 3 / 1000000000 by
    have hα3 : 0 ≤ α ^ 3 := by positivity
    nlinarith only [hα3]]

lemma fin3_ne_two_eq {j : Fin 3} (hj : j ≠ 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp at hj ⊢

lemma fin3_add_one_two (a : Fin 3) : (a + 1 : Fin 3) + 2 = a := by fin_cases a <;> rfl
lemma fin3_add_two_one (a : Fin 3) : (a + 2 : Fin 3) + 1 = a := by fin_cases a <;> rfl

def permInv3Equiv (q : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) where
  toFun k := q (k + 2) + 1
  invFun k := q⁻¹ (k + 2) + 1
  left_inv k := by
    dsimp only
    rw [fin3_add_one_two, show q⁻¹ (q (k + 2)) = k + 2 from q.symm_apply_apply _, fin3_add_two_one]
  right_inv k := by
    dsimp only
    rw [fin3_add_one_two, show q (q⁻¹ (k + 2)) = k + 2 from q.apply_symm_apply _, fin3_add_two_one]

lemma permInv3_eq_comp (q : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) (k : Fin 3) :
    permInv3 q W k = W (permInv3Equiv q k) := rfl

lemma permInv3Equiv_surj (p : Equiv.Perm (Fin 3)) :
    ∃ q : Equiv.Perm (Fin 3), permInv3Equiv q = p := by
  refine ⟨⟨fun a => p (a + 1) + 2, fun a => p⁻¹ (a + 1) + 2,
    fun a => by dsimp; rw [fin3_add_two_one, p.symm_apply_apply, fin3_add_one_two],
    fun a => by dsimp; rw [fin3_add_two_one, p.apply_symm_apply, fin3_add_one_two]⟩, ?_⟩
  ext k
  dsimp [permInv3Equiv]
  rw [fin3_add_two_one, fin3_add_two_one]

private noncomputable def map11DToZ (p : Equiv.Perm (Fin 3))
    (ζ₁ ζ₂ ξ₁ ξ₂ : ℂ) : Fin 3 → ℂ :=
  invLogMap3 (fun k => (![ζ₁ * ζ₂, ξ₁ * ξ₂, (ζ₁ + ξ₁) * (ζ₂ + ξ₂)] : Fin 3 → ℂ) (p⁻¹ k))

private lemma map11DToZ_mem {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (p : Equiv.Perm (Fin 3)) (hp2 : p 2 = 2)
    {W_2 : ℂ} (hW2_im : W_2.im < 0)
    (h2_θ : (-W_2).arg ∈ Ioo (α / 3) (Real.pi - 3 * α / 4) ∧ |(-W_2).arg - θc| < α / 16)
    {U0_init U1_init : ℂ}
    (h_re_init : max (Real.log ‖U0_init‖) (Real.log ‖U1_init‖) + domM α < Real.log ‖W_2‖)
    {ζ₁ ζ₂ ξ₁ ξ₂ : ℂ} (hζ₁ : ζ₁.im < 0) (hζ₂ : ζ₂.im < 0) (hξ₁ : ξ₁.im < 0) (hξ₂ : ξ₂.im < 0)
    (hprod2 : (ζ₁ + ξ₁) * (ζ₂ + ξ₂) = W_2)
    (h0_im : (ζ₁ * ζ₂).im < 0)
    (h0_rot : 0 < ((-(ζ₁ * ζ₂)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im)
    (h1_im : (ξ₁ * ξ₂).im < 0)
    (h1_rot : 0 < ((-(ξ₁ * ξ₂)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im)
    (h0_norm : ‖ζ₁ * ζ₂‖ ≤ ‖U0_init‖) (h1_norm : ‖ξ₁ * ξ₂‖ ≤ ‖U1_init‖) :
    map11DToZ p ζ₁ ζ₂ ξ₁ ξ₂ ∈ domW α θc ∩ domZ := by
  let U : Fin 3 → ℂ := ![ζ₁ * ζ₂, ξ₁ * ξ₂, (ζ₁ + ξ₁) * (ζ₂ + ξ₂)]
  let W : Fin 3 → ℂ := fun k => U (p⁻¹ k)
  have hp2_inv : p⁻¹ 2 = 2 := by
    have : p (p⁻¹ 2) = p 2 := by simp [hp2]
    exact p.injective this
  have hp01_inv : ∀ k : Fin 3, k = 0 ∨ k = 1 → p⁻¹ k = 0 ∨ p⁻¹ k = 1 := fun k hk =>
    fin3_ne_two_eq (by
      have hne : p⁻¹ k ≠ p⁻¹ 2 := p⁻¹.injective.ne (by rcases hk with rfl | rfl <;> omega)
      rwa [hp2_inv] at hne)
  have hU_im : ∀ i : Fin 3, (U i).im < 0 := fun i => by
    fin_cases i
    · exact h0_im
    · exact h1_im
    · dsimp [U]; rw [hprod2]; exact hW2_im
  have hW_im : ∀ k : Fin 3, (W k).im < 0 := fun k => hU_im (p⁻¹ k)
  have hW_cut : ∀ k : Fin 3, W k ∉ nonnegRealRay := fun k hk => by
    have hk1 : (W k).im = 0 := hk.1
    linarith [hW_im k]
  have h01_rot : ∀ k : Fin 3, k = 0 ∨ k = 1 →
      0 < ((-(W k)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
    intro k hk
    change 0 < ((-(U (p⁻¹ k))) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im
    rcases hp01_inv k hk with h | h <;> rw [h]
    · exact h0_rot
    · exact h1_rot
  have hW2_eq : W 2 = W_2 := by
    change U (p⁻¹ 2) = W_2; rw [hp2_inv]; exact hprod2
  have hre : max (Real.log ‖W 0‖) (Real.log ‖W 1‖) + domM α < Real.log ‖W 2‖ := by
    rw [hW2_eq]
    have hlog_le : ∀ k : Fin 3, k = 0 ∨ k = 1 →
        Real.log ‖W k‖ ≤ max (Real.log ‖U0_init‖) (Real.log ‖U1_init‖) := by
      intro k hk
      change Real.log ‖U (p⁻¹ k)‖ ≤ _
      have hU0_nz : 0 < ‖ζ₁ * ζ₂‖ := norm_pos_iff.mpr (fun h => by
        rw [h, Complex.zero_im] at h0_im; linarith)
      have hU1_nz : 0 < ‖ξ₁ * ξ₂‖ := norm_pos_iff.mpr (fun h => by
        rw [h, Complex.zero_im] at h1_im; linarith)
      rcases hp01_inv k hk with h | h <;> rw [h]
      · exact le_trans (Real.log_le_log hU0_nz h0_norm) (le_max_left _ _)
      · exact le_trans (Real.log_le_log hU1_nz h1_norm) (le_max_right _ _)
    have h0' := hlog_le 0 (Or.inl rfl)
    have h1' := hlog_le 1 (Or.inr rfl)
    rcases le_total (Real.log ‖W 0‖) (Real.log ‖W 1‖) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hdomW : map11DToZ p ζ₁ ζ₂ ξ₁ ξ₂ ∈ domW α θc :=
    invExpMap3_mem_domW_iff_mul hα0 hαh W hW_im (h01_rot 0 (Or.inl rfl))
      (h01_rot 1 (Or.inr rfl)) (by rw [hW2_eq]; exact h2_θ) hre
  have hlog_strip : map11DToZ p ζ₁ ζ₂ ξ₁ ξ₂ ∈ TubeDomain logStripBase3 :=
    pppStripBase3_subset_logStripBase3 (domW_subset_pppStripBase3 hα0 _ hdomW)
  obtain ⟨q, hq⟩ := permInv3Equiv_surj p
  have hW_11 : permInv3 q W ∈ invariantTube11D3 := by
    have hperm : permInv3 q W = U := by
      ext k; rw [permInv3_eq_comp, hq]; dsimp [W]; simp
    rw [hperm]
    exact ⟨ζ₁, ζ₂, ξ₁, ξ₂, neg_pos.mpr hζ₁, neg_pos.mpr hζ₂, neg_pos.mpr hξ₁, neg_pos.mpr hξ₂,
      rfl, rfl, rfl⟩
  have hW_perm : W ∈ invariantPermutedTube3 := by
    rw [invariantPermutedTube3_eq_union_perm]
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    rw [Set.mem_preimage, invariantExtendedTube3_eq_invariantTube11D3]
    exact hW_11
  have hW_m5 : invExpMap3 (map11DToZ p ζ₁ ζ₂ ξ₁ ξ₂) ∈ m5D1Domain3 := by
    change invExpMap3 (invLogMap3 W) ∈ m5D1Domain3
    rw [invExpMap3_invLogMap3 hW_cut]
    exact mem_m5D1Domain3_of_invariantPermutedTube3 hW_perm
  exact ⟨hdomW, hlog_strip, hW_m5⟩

private lemma joinedIn_map11DToZ_linear {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (p : Equiv.Perm (Fin 3)) (hp2 : p 2 = 2)
    {w₁ w₂ : ℂ} (h2_θ : (-(w₁ * w₂)).arg ∈ Ioo (α / 3) (Real.pi - 3 * α / 4) ∧
      |(-(w₁ * w₂)).arg - θc| < α / 16)
    (hw12_im : (w₁ * w₂).im < 0)
    {U0_init U1_init : ℂ}
    (h_re_init : max (Real.log ‖U0_init‖) (Real.log ‖U1_init‖) + domM α < Real.log ‖w₁ * w₂‖)
    (ξ₁₀ ξ₁₁ ζ₂₀ ζ₂₁ : ℂ)
    (h_all : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let ξ₁t := ((1 - t : ℝ) : ℂ) * ξ₁₀ + (t : ℂ) * ξ₁₁
      let ζ₂t := ((1 - t : ℝ) : ℂ) * ζ₂₀ + (t : ℂ) * ζ₂₁
      (w₁ - ξ₁t).im < 0 ∧ ζ₂t.im < 0 ∧ ξ₁t.im < 0 ∧ (w₂ - ζ₂t).im < 0 ∧
      ((w₁ - ξ₁t) * ζ₂t).im < 0 ∧
      0 < ((-((w₁ - ξ₁t) * ζ₂t)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im ∧
      (ξ₁t * (w₂ - ζ₂t)).im < 0 ∧
      0 < ((-(ξ₁t * (w₂ - ζ₂t))) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im ∧
      ‖(w₁ - ξ₁t) * ζ₂t‖ ≤ ‖U0_init‖ ∧ ‖ξ₁t * (w₂ - ζ₂t)‖ ≤ ‖U1_init‖) :
    JoinedIn (domW α θc ∩ domZ)
      (map11DToZ p (w₁ - ξ₁₀) ζ₂₀ ξ₁₀ (w₂ - ζ₂₀))
      (map11DToZ p (w₁ - ξ₁₁) ζ₂₁ ξ₁₁ (w₂ - ζ₂₁)) := by
  let ξf : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * ξ₁₀ + (t : ℂ) * ξ₁₁
  let ζf : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * ζ₂₀ + (t : ℂ) * ζ₂₁
  let g : ℝ → Fin 3 → ℂ := fun t k =>
    (![(w₁ - ξf t) * ζf t, ξf t * (w₂ - ζf t),
      ((w₁ - ξf t) + ξf t) * (ζf t + (w₂ - ζf t))] : Fin 3 → ℂ) (p⁻¹ k)
  have hg_cont : Continuous g := by
    have hξf : Continuous ξf :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
    have hζf : Continuous ζf :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
    have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by fin_cases j <;> simp
    refine continuous_pi fun k => ?_
    change Continuous fun t => (![(w₁ - ξf t) * ζf t, ξf t * (w₂ - ζf t),
      ((w₁ - ξf t) + ξf t) * (ζf t + (w₂ - ζf t))] : Fin 3 → ℂ) (p⁻¹ k)
    rcases hfin (p⁻¹ k) with h | h | h <;> rw [h] <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · exact (continuous_const.sub hξf).mul hζf
    · exact hξf.mul (continuous_const.sub hζf)
    · exact ((continuous_const.sub hξf).add hξf).mul (hζf.add (continuous_const.sub hζf))
  have hg_cut : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ invariantCutDomain3 := by
    intro t ht k
    have hp := h_all t ht
    have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by fin_cases j <;> simp
    have him : (g t k).im < 0 := by
      change ((![(w₁ - ξf t) * ζf t, ξf t * (w₂ - ζf t),
        ((w₁ - ξf t) + ξf t) * (ζf t + (w₂ - ζf t))] : Fin 3 → ℂ) (p⁻¹ k)).im < 0
      rcases hfin (p⁻¹ k) with h | h | h <;> rw [h] <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
      · exact hp.2.2.2.2.1
      · exact hp.2.2.2.2.2.2.1
      · rw [sub_add_cancel, add_sub_cancel]; exact hw12_im
    intro hray
    linarith [hray.1]
  have hγ_cont : Continuous (fun t : unitInterval => map11DToZ p
      (w₁ - ξf t) (ζf t) (ξf t) (w₂ - ζf t)) := by
    have heq : (fun t : unitInterval => map11DToZ p (w₁ - ξf t) (ζf t) (ξf t) (w₂ - ζf t)) =
        fun t : unitInterval => invLogMap3 (g (t : ℝ)) := rfl
    rw [heq]
    refine continuousOn_invLogMap3.comp_continuous (hg_cont.comp continuous_subtype_val)
      (fun t => hg_cut t t.2)
  refine ⟨⟨⟨fun t => map11DToZ p (w₁ - ξf t) (ζf t) (ξf t) (w₂ - ζf t), hγ_cont⟩, ?_, ?_⟩, ?_⟩
  · dsimp [ξf, ζf]; simp
  · dsimp [ξf, ζf]; simp
  · intro t
    have hp := h_all (t : ℝ) t.2
    exact map11DToZ_mem hα0 hαh p hp2 hw12_im h2_θ h_re_init
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 (by rw [sub_add_cancel, add_sub_cancel])
      hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1
      hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2

private lemma linear_prod_rot_im_pos {c u₀ u₁ v₀ v₁ : ℂ} {δ t : ℝ}
    (hc_norm : ‖c‖ = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h0 : 0 < ((-c) * (u₀ * v₀)).im) (h1 : δ ≤ ((-c) * (u₁ * v₁)).im)
    (herr : ‖u₁ - u₀‖ * ‖v₁ - v₀‖ < δ) :
    0 < ((-c) * ((((1 - t : ℝ) : ℂ) * u₀ + (t : ℂ) * u₁) *
      (((1 - t : ℝ) : ℂ) * v₀ + (t : ℂ) * v₁))).im := by
  have hid : (((1 - t : ℝ) : ℂ) * u₀ + (t : ℂ) * u₁) *
        (((1 - t : ℝ) : ℂ) * v₀ + (t : ℂ) * v₁) =
      ((1 - t : ℝ) : ℂ) * (u₀ * v₀) + (t : ℂ) * (u₁ * v₁) -
        ((t * (1 - t) : ℝ) : ℂ) * ((u₁ - u₀) * (v₁ - v₀)) := by
    push_cast; ring
  rw [hid, mul_sub, mul_add, mul_left_comm (-c) ((1 - t : ℝ) : ℂ),
    mul_left_comm (-c) (t : ℂ), mul_left_comm (-c) ((t * (1 - t) : ℝ) : ℂ)]
  simp only [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul]
  have hnorm_err : |((-c) * ((u₁ - u₀) * (v₁ - v₀))).im| ≤ ‖u₁ - u₀‖ * ‖v₁ - v₀‖ := by
    calc |((-c) * ((u₁ - u₀) * (v₁ - v₀))).im|
        ≤ ‖(-c) * ((u₁ - u₀) * (v₁ - v₀))‖ := Complex.abs_im_le_norm _
      _ = ‖c‖ * (‖u₁ - u₀‖ * ‖v₁ - v₀‖) := by rw [norm_mul, norm_neg, norm_mul]
      _ = ‖u₁ - u₀‖ * ‖v₁ - v₀‖ := by rw [hc_norm, one_mul]
  have h_err_bnd : ((-c) * ((u₁ - u₀) * (v₁ - v₀))).im ≤ ‖u₁ - u₀‖ * ‖v₁ - v₀‖ :=
    le_trans (le_abs_self _) hnorm_err
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact h0
  · have h_1mt_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have h_term1 : 0 ≤ (1 - t) * ((-c) * (u₀ * v₀)).im := mul_nonneg h_1mt_nn h0.le
    have h_diff : ((-c) * (u₁ * v₁)).im - (1 - t) * ((-c) * (u₀ * v₀ + 0)).im + 0 =
        ((-c) * (u₁ * v₁)).im - (1 - t) * ((-c) * (u₀ * v₀ + 0)).im := by ring
    have h_mid : 0 < δ - (1 - t) * (‖u₁ - u₀‖ * ‖v₁ - v₀‖) := by
      have hle : (1 - t) * (‖u₁ - u₀‖ * ‖v₁ - v₀‖) ≤ 1 * (‖u₁ - u₀‖ * ‖v₁ - v₀‖) := by
        rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg (u₁ - u₀)) (norm_nonneg (v₁ - v₀))) with
          he0 | he_pos
        · rw [← he0]; simp
        · exact mul_le_mul_of_nonneg_right (by linarith) he_pos.le
      linarith
    have h_sub : (1 - t) * ((-c) * ((u₁ - u₀) * (v₁ - v₀))).im ≤
        (1 - t) * (‖u₁ - u₀‖ * ‖v₁ - v₀‖) :=
      mul_le_mul_of_nonneg_left h_err_bnd h_1mt_nn
    have h_term2 : 0 < t * (((-c) * (u₁ * v₁)).im -
        (1 - t) * ((-c) * ((u₁ - u₀) * (v₁ - v₀))).im) :=
      mul_pos ht_pos (by linarith)
    linarith

private lemma neg_invExpMap3_arg_eq {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain pppStripBase3)
    (k : Fin 3) : (-(invExpMap3 Z k)).arg = (Z k).im := by
  have hk : (Z k).im ∈ Ioo 0 Real.pi := hZ k
  have heq : -(invExpMap3 Z k) =
      ((Real.exp (Z k).re : ℝ) : ℂ) * Complex.exp (((Z k).im : ℂ) * Complex.I) := by
    dsimp [invExpMap3]
    conv_lhs =>
      rw [neg_neg, show Z k = ((Z k).re : ℂ) + ((Z k).im : ℂ) * Complex.I from
        (Complex.re_add_im (Z k)).symm]
      rw [Complex.exp_add, ← Complex.ofReal_exp]
  rw [heq, Complex.arg_real_mul _ (Real.exp_pos _), Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).mpr]
  exact ⟨by linarith [hk.1, Real.pi_pos], by linarith [hk.2, Real.pi_pos]⟩

private lemma im_pos_arg_lt_of_neg_rot {W : ℂ} {c : ℝ} (hW : 0 < W.im) (hc0 : 0 < c)
    (hrot : (W * Complex.exp (((-c : ℝ) : ℂ) * Complex.I)).im < 0) :
    W.arg < c := by
  have hmem := im_pos_arg_mem_Ioo hW
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hW; linarith)
  have heq : W * Complex.exp (((-c : ℝ) : ℂ) * Complex.I) =
      (‖W‖ : ℂ) * Complex.exp (((W.arg - c : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I W).symm]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [heq, Complex.im_ofReal_mul, exp_ofReal_mul_I_im] at hrot
  by_contra hge; push Not at hge
  have hs : 0 ≤ Real.sin (W.arg - c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hmem.2])
  have hnn : 0 ≤ ‖W‖ * Real.sin (W.arg - c) := mul_nonneg hW_pos.le hs
  linarith

private lemma star_vec_im_neg_and_rot {w : ℂ} {α c r : ℝ}
    (hα0 : 0 < α) (hαh : α ≤ 1 / 2) (hw : w.im < 0) (hr : 0 < r)
    (hη_lo : α / 8 < Real.pi - (-w.arg) - α / 16)
    (hη_hi : Real.pi - (-w.arg) - α / 16 < Real.pi - α / 16)
    (hc : c = 0 ∨ c = 3 * α / 4) :
    let η : ℝ := Real.pi - (-w.arg) - α / 16
    let z_star : ℂ := (r : ℂ) * Complex.exp (((-η : ℝ) : ℂ) * Complex.I)
    z_star.im < 0 ∧
      r * ‖w‖ * (α / (8 * Real.pi)) ≤
        ((-Complex.exp ((c : ℂ) * Complex.I)) * (w * z_star)).im := by
  intro η z_star
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hη_mem : η ∈ Set.Ioo 0 Real.pi := by dsimp [η]; exact ⟨by linarith, by linarith⟩
  have hz_im : z_star.im = -r * Real.sin η := by
    dsimp [z_star]
    rw [Complex.im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have hz_neg : z_star.im < 0 := by
    rw [hz_im]
    have hs := Real.sin_pos_of_pos_of_lt_pi hη_mem.1 hη_mem.2
    nlinarith
  have haw := im_neg_arg_neg hw
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw; linarith)
  have hneg1 : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by rw [Complex.exp_pi_mul_I]
  have hprod : (-Complex.exp ((c : ℂ) * Complex.I)) * (w * z_star) =
      ((‖w‖ * r : ℝ) : ℂ) * Complex.exp (((c + α / 16 : ℝ) : ℂ) * Complex.I) := by
    have hzw : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    conv_lhs => rw [hzw]
    dsimp [z_star]
    have h_re : (-Complex.exp ((c : ℂ) * Complex.I)) *
          (((‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I)) *
           ((r : ℂ) * Complex.exp (((-η : ℝ) : ℂ) * Complex.I))) =
        ((‖w‖ * r : ℝ) : ℂ) *
          (Complex.exp ((Real.pi : ℂ) * Complex.I) *
           Complex.exp ((c : ℂ) * Complex.I) *
           Complex.exp ((w.arg : ℂ) * Complex.I) *
           Complex.exp (((-η : ℝ) : ℂ) * Complex.I)) := by
      have hm : (-Complex.exp ((c : ℂ) * Complex.I)) =
          Complex.exp ((Real.pi : ℂ) * Complex.I) * Complex.exp ((c : ℂ) * Complex.I) := by
        rw [← hneg1]; ring
      rw [hm]; push_cast; ring
    rw [h_re, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; dsimp [η]; push_cast; ring
  have him_rot : ((-Complex.exp ((c : ℂ) * Complex.I)) * (w * z_star)).im =
      ‖w‖ * r * Real.sin (c + α / 16) := by
    rw [hprod, Complex.im_ofReal_mul, exp_ofReal_mul_I_im]
  have hsin_ge : α / (8 * Real.pi) ≤ Real.sin (c + α / 16) := by
    rcases hc with rfl | rfl
    · rw [zero_add]
      have hm := Real.mul_le_sin (by linarith : 0 ≤ α / 16) (by linarith)
      linarith [show 2 / Real.pi * (α / 16) = α / (8 * Real.pi) by ring]
    · have hm := Real.mul_le_sin (by linarith : 0 ≤ 3 * α / 4 + α / 16) (by linarith)
      have hle : 2 / Real.pi * (α / 16) ≤ 2 / Real.pi * (3 * α / 4 + α / 16) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [show 2 / Real.pi * (α / 16) = α / (8 * Real.pi) by ring]
  refine ⟨hz_neg, ?_⟩
  rw [him_rot]
  have h1 : r * ‖w‖ * (α / (8 * Real.pi)) = ‖w‖ * r * (α / (8 * Real.pi)) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left hsin_ge (mul_nonneg hw_pos.le hr.le)

private lemma domW_inv11D_setup {α θc : ℝ} (hα0 : 0 < α)
    (σ : Equiv.Perm (Fin 3)) (hσ2 : σ 2 = 2)
    {Z : Fin 3 → ℂ} (hZ : Z ∈ domW α θc)
    {ζ₁ ζ₂ ξ₁ ξ₂ : ℂ} (h0 : invExpMap3 Z (σ 0) = ζ₁ * ζ₂) (h1 : invExpMap3 Z (σ 1) = ξ₁ * ξ₂)
    (h2 : invExpMap3 Z 2 = (ζ₁ + ξ₁) * (ζ₂ + ξ₂)) :
    0 < ‖ζ₁ * ζ₂‖ ∧ 0 < ‖ξ₁ * ξ₂‖ ∧
    max (Real.log ‖ζ₁ * ζ₂‖) (Real.log ‖ξ₁ * ξ₂‖) + domM α < Real.log ‖(ζ₁ + ξ₁) * (ζ₂ + ξ₂)‖ ∧
    (-((ζ₁ + ξ₁) * (ζ₂ + ξ₂))).arg ∈ Ioo (α / 3) (Real.pi - 3 * α / 4) ∧
    |(-((ζ₁ + ξ₁) * (ζ₂ + ξ₂))).arg - θc| < α / 16 ∧
    0 < ((-(ζ₁ * ζ₂)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im ∧
    0 < ((-(ξ₁ * ξ₂)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im ∧
    (-(ζ₁ * ζ₂)).im > 0 ∧ (-(ξ₁ * ξ₂)).im > 0 := by
  have hppp : Z ∈ TubeDomain pppStripBase3 := domW_subset_pppStripBase3 hα0 Z hZ
  have hW_im : ∀ k : Fin 3, (invExpMap3 Z k).im < 0 := im_neg_iff_exp_arg hppp
  have hσ0_is : σ 0 = 0 ∨ σ 0 = 1 :=
    fin3_ne_two_eq (fun h => absurd (σ.injective (h.trans hσ2.symm)) (by omega))
  have hσ1_is : σ 1 = 0 ∨ σ 1 = 1 :=
    fin3_ne_two_eq (fun h => absurd (σ.injective (h.trans hσ2.symm)) (by omega))
  have hrot_Z : ∀ k : Fin 3, (k = 0 ∨ k = 1) →
      0 < ((-(invExpMap3 Z k)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
    intro k hk
    have hθk : (Z k).im ∈ Ioo 0 (Real.pi - 3 * α / 4) := by
      rcases hk with rfl | rfl <;> first | exact hZ.1 | exact hZ.2.1
    have hmul : (-(invExpMap3 Z k)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I) =
        ((Real.exp (Z k).re : ℝ) : ℂ) *
          Complex.exp ((((Z k).im + 3 * α / 4 : ℝ) : ℂ) * Complex.I) := by
      dsimp [invExpMap3]
      conv_lhs =>
        rw [neg_neg, show Z k = ((Z k).re : ℂ) + ((Z k).im : ℂ) * Complex.I from
          (Complex.re_add_im (Z k)).symm]
        rw [Complex.exp_add, ← Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hmul, Complex.im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθk.1]) (by linarith [hθk.2]))
  have hlog_eq : ∀ k : Fin 3, Real.log ‖invExpMap3 Z k‖ = (Z k).re := fun k => by
    dsimp [invExpMap3]; rw [norm_neg, Complex.norm_exp, Real.log_exp]
  have h2_arg : (-((ζ₁ + ξ₁) * (ζ₂ + ξ₂))).arg = (Z 2).im := by
    rw [← h2]; exact neg_invExpMap3_arg_eq hppp 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h0]; exact norm_pos_iff.mpr (fun h => by
      have := hW_im (σ 0); rw [h, Complex.zero_im] at this; linarith)
  · rw [← h1]; exact norm_pos_iff.mpr (fun h => by
      have := hW_im (σ 1); rw [h, Complex.zero_im] at this; linarith)
  · rw [← h0, ← h1, ← h2, hlog_eq, hlog_eq, hlog_eq]
    rcases hσ0_is with h0s | h0s <;> rcases hσ1_is with h1s | h1s <;>
      [exact absurd (σ.injective (h0s.trans h1s.symm)) (by omega);
       (rw [h0s, h1s]; exact hZ.2.2.2.2);
       (rw [h0s, h1s, max_comm]; exact hZ.2.2.2.2);
       exact absurd (σ.injective (h0s.trans h1s.symm)) (by omega)]
  · rw [h2_arg]; exact hZ.2.2.1
  · rw [h2_arg]; exact hZ.2.2.2.1
  · rw [← h0]; exact hrot_Z (σ 0) hσ0_is
  · rw [← h1]; exact hrot_Z (σ 1) hσ1_is
  · rw [← h0]; exact neg_pos.mpr (hW_im (σ 0))
  · rw [← h1]; exact neg_pos.mpr (hW_im (σ 1))

private lemma map11DToZ_ballX_of_star {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (p : Equiv.Perm (Fin 3)) (hp2 : p 2 = 2)
    {Z : Fin 3 → ℂ} (hZ : Z ∈ domW α θc)
    {w₁ w₂ : ℂ} (hw1 : w₁.im < 0) (hw2 : w₂.im < 0)
    (h2_prod : invExpMap3 Z 2 = w₁ * w₂)
    {r₁ r₂ : ℝ} (hr1 : 0 < r₁) (hr2 : 0 < r₂)
    (hr1_le : r₁ ≤ Real.exp (-domM α) * ‖w₁‖) (hr2_le : r₂ ≤ Real.exp (-domM α) * ‖w₂‖) :
    let η₁ : ℝ := Real.pi - (-w₂.arg) - α / 16
    let η₂ : ℝ := Real.pi - (-w₁.arg) - α / 16
    let ξ₁_s : ℂ := (r₁ : ℂ) * Complex.exp (((-η₁ : ℝ) : ℂ) * Complex.I)
    let ζ₂_s : ℂ := (r₂ : ℂ) * Complex.exp (((-η₂ : ℝ) : ℂ) * Complex.I)
    map11DToZ p (w₁ - ξ₁_s) ζ₂_s ξ₁_s (w₂ - ζ₂_s) ∈ TubeDomain ballXBase3 := by
  intro η₁ η₂ ξ₁_s ζ₂_s
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hppp : Z ∈ TubeDomain pppStripBase3 := domW_subset_pppStripBase3 hα0 Z hZ
  have hW_im : ∀ k : Fin 3, (invExpMap3 Z k).im < 0 := im_neg_iff_exp_arg hppp
  have hw12_arg : (-w₁.arg) + (-w₂.arg) = Real.pi - (Z 2).im := by
    have hpos : 0 < (-(w₁ * w₂)).im := by rw [← h2_prod]; exact neg_pos.mpr (hW_im 2)
    have hinv2 := neg_invExpMap3_eq_exp_sub_pi hppp 2
    rw [h2_prod, im_neg_mul_arg hw1 hw2 hpos] at hinv2
    linarith
  have haw1 := im_neg_arg_neg hw1
  have haw2 := im_neg_arg_neg hw2
  have hw1_hi : -w₁.arg < Real.pi - α / 3 := by linarith [hZ.2.2.1.1]
  have hw2_hi : -w₂.arg < Real.pi - α / 3 := by linarith [hZ.2.2.1.1]
  have hs10 := star_vec_im_neg_and_rot hα0 hαh hw2 hr1 (by linarith) (by linarith) (Or.inl rfl)
  have hs20 := star_vec_im_neg_and_rot hα0 hαh hw1 hr2 (by linarith) (by linarith) (Or.inl rfl)
  have heM_le : Real.exp (-domM α) ≤ α ^ 3 / 1000000000 := exp_neg_domM_le hα0 hαh
  have hw1_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw1; linarith)
  have hw2_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw2; linarith)
  have hsin_gt : Real.exp (-domM α) < α / (8 * Real.pi) := by
    have h1 : Real.exp (-domM α) ≤ α / 1000000000 := by
      have ha2 : α ^ 2 ≤ 1 / 4 := by nlinarith
      have : α ^ 3 ≤ α := by nlinarith
      linarith
    have h2 : α / 1000000000 < α / 32 := by linarith
    have h3 : α / 32 < α / (8 * Real.pi) := div_lt_div_of_pos_left hα0 (by positivity) (by linarith)
    linarith
  have hnorm_ξ1 : ‖ξ₁_s‖ = r₁ := by
    dsimp [ξ₁_s]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr1,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_ζ2 : ‖ζ₂_s‖ = r₂ := by
    dsimp [ζ₂_s]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr2,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hU0_im : ((w₁ - ξ₁_s) * ζ₂_s).im < 0 := by
    have heq : -((w₁ - ξ₁_s) * ζ₂_s) = -(w₁ * ζ₂_s) + ξ₁_s * ζ₂_s := by ring
    have him1 : r₂ * ‖w₁‖ * (α / (8 * Real.pi)) ≤ (-(w₁ * ζ₂_s)).im := by
      have h_st := hs20.2
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, neg_one_mul] at h_st
      exact h_st
    have herr : |((ξ₁_s * ζ₂_s)).im| ≤ r₁ * r₂ := by
      calc |(ξ₁_s * ζ₂_s).im| ≤ ‖ξ₁_s * ζ₂_s‖ := Complex.abs_im_le_norm _
        _ = r₁ * r₂ := by rw [norm_mul, hnorm_ξ1, hnorm_ζ2]
    have hbound : r₁ * r₂ < r₂ * ‖w₁‖ * (α / (8 * Real.pi)) := by
      have : r₁ * r₂ ≤ (Real.exp (-domM α) * ‖w₁‖) * r₂ :=
        mul_le_mul_of_nonneg_right hr1_le hr2.le
      have : (Real.exp (-domM α) * ‖w₁‖) * r₂ < r₂ * ‖w₁‖ * (α / (8 * Real.pi)) := by
        calc (Real.exp (-domM α) * ‖w₁‖) * r₂
            = r₂ * ‖w₁‖ * Real.exp (-domM α) := by ring
          _ < r₂ * ‖w₁‖ * (α / (8 * Real.pi)) := by gcongr
      linarith
    have hpos_neg : 0 < (-((w₁ - ξ₁_s) * ζ₂_s)).im := by
      rw [heq, Complex.add_im]
      linarith [neg_le_abs (ξ₁_s * ζ₂_s).im]
    linarith [Complex.neg_im ((w₁ - ξ₁_s) * ζ₂_s)]
  have hU1_im : (ξ₁_s * (w₂ - ζ₂_s)).im < 0 := by
    have heq : -(ξ₁_s * (w₂ - ζ₂_s)) = -(w₂ * ξ₁_s) + ξ₁_s * ζ₂_s := by ring
    have herr : |(ξ₁_s * ζ₂_s).im| ≤ r₁ * r₂ := by
      calc |(ξ₁_s * ζ₂_s).im| ≤ ‖ξ₁_s * ζ₂_s‖ := Complex.abs_im_le_norm _
        _ = r₁ * r₂ := by rw [norm_mul, hnorm_ξ1, hnorm_ζ2]
    have hbound : r₁ * r₂ < r₁ * ‖w₂‖ * (α / (8 * Real.pi)) := by
      have : r₁ * r₂ ≤ r₁ * (Real.exp (-domM α) * ‖w₂‖) :=
        mul_le_mul_of_nonneg_left hr2_le hr1.le
      have : r₁ * (Real.exp (-domM α) * ‖w₂‖) < r₁ * ‖w₂‖ * (α / (8 * Real.pi)) := by
        calc r₁ * (Real.exp (-domM α) * ‖w₂‖)
            = r₁ * ‖w₂‖ * Real.exp (-domM α) := by ring
          _ < r₁ * ‖w₂‖ * (α / (8 * Real.pi)) := by gcongr
      linarith
    have hpos_neg : 0 < (-(ξ₁_s * (w₂ - ζ₂_s))).im := by
      rw [heq, Complex.add_im]
      have h_st := hs10.2
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, neg_one_mul] at h_st
      have : r₁ * ‖w₂‖ * (α / (8 * Real.pi)) > 0 := by positivity
      linarith [neg_le_abs (ξ₁_s * ζ₂_s).im]
    linarith [Complex.neg_im (ξ₁_s * (w₂ - ζ₂_s))]
  have hrot_neg_bnd : ∀ {ru nz : ℝ} (_hru : 0 < ru) (hnz : 0 < nz)
      (hru_le : ru ≤ Real.exp (-domM α) * nz),
      ∀ {w_z : ℂ}, ‖w_z‖ = nz → ∀ {u_s : ℂ}, ‖u_s‖ = ru →
      ∀ {z_s : ℂ}, (-w_z * z_s) = ((nz * ‖z_s‖ : ℝ) : ℂ) *
        Complex.exp (((α / 16 : ℝ) : ℂ) * Complex.I) → 0 < ‖z_s‖ →
      (-((w_z - u_s) * z_s) * Complex.exp (((-(α / 8) : ℝ) : ℂ) * Complex.I)).im < 0 := by
    intro ru nz _hru hnz hru_le w_z _hw_norm u_s hu_norm z_s hz_prod hzs_pos
    have hexp : (-((w_z - u_s) * z_s)) * Complex.exp (((-(α / 8) : ℝ) : ℂ) * Complex.I) =
        ((-w_z * z_s) * Complex.exp (((-(α / 8) : ℝ) : ℂ) * Complex.I)) +
          (u_s * z_s * Complex.exp (((-(α / 8) : ℝ) : ℂ) * Complex.I)) := by ring
    rw [hexp, Complex.add_im, hz_prod]
    have hmain : (((nz * ‖z_s‖ : ℝ) : ℂ) * Complex.exp (((α / 16 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(α / 8) : ℝ) : ℂ) * Complex.I)).im =
        -(nz * ‖z_s‖ * Real.sin (α / 16)) := by
      have hm : ((nz * ‖z_s‖ : ℝ) : ℂ) * Complex.exp (((α / 16 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(α / 8) : ℝ) : ℂ) * Complex.I) =
          ((nz * ‖z_s‖ : ℝ) : ℂ) * Complex.exp (((-(α / 16) : ℝ) : ℂ) * Complex.I) := by
        rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [hm, Complex.im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]; ring
    have herr : |(u_s * z_s * Complex.exp (((-(α / 8) : ℝ) : ℂ) * Complex.I)).im| ≤
        ru * ‖z_s‖ := by
      calc |(u_s * z_s * Complex.exp (((-(α / 8) : ℝ) : ℂ) * Complex.I)).im|
          ≤ ‖u_s * z_s * Complex.exp (((-(α / 8) : ℝ) : ℂ) * Complex.I)‖ :=
            Complex.abs_im_le_norm _
        _ = ru * ‖z_s‖ := by
            rw [norm_mul, norm_mul, hu_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsin_16 : α / (8 * Real.pi) ≤ Real.sin (α / 16) := by
      have hm := Real.mul_le_sin (by linarith : 0 ≤ α / 16) (by linarith)
      linarith [show 2 / Real.pi * (α / 16) = α / (8 * Real.pi) by ring]
    have h_diff : ru * ‖z_s‖ < nz * ‖z_s‖ * Real.sin (α / 16) := by
      calc ru * ‖z_s‖ ≤ (Real.exp (-domM α) * nz) * ‖z_s‖ :=
            mul_le_mul_of_nonneg_right hru_le hzs_pos.le
        _ = nz * ‖z_s‖ * Real.exp (-domM α) := by ring
        _ < nz * ‖z_s‖ * (α / (8 * Real.pi)) := by gcongr
        _ ≤ nz * ‖z_s‖ * Real.sin (α / 16) :=
            mul_le_mul_of_nonneg_left hsin_16 (mul_nonneg hnz.le hzs_pos.le)
    rw [hmain]
    linarith [(abs_le.mp herr).2]
  have hprod_w1 : (-w₁ * ζ₂_s) = ((‖w₁‖ * ‖ζ₂_s‖ : ℝ) : ℂ) *
      Complex.exp (((α / 16 : ℝ) : ℂ) * Complex.I) := by
    have hzw : w₁ = (‖w₁‖ : ℂ) * Complex.exp ((w₁.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w₁).symm
    have hneg1 : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      rw [Complex.exp_pi_mul_I]
    conv_lhs => rw [hzw]
    dsimp [ζ₂_s]
    rw [hnorm_ζ2]
    have hm : -((‖w₁‖ : ℂ) * Complex.exp ((w₁.arg : ℂ) * Complex.I)) *
          ((r₂ : ℂ) * Complex.exp (((-η₂ : ℝ) : ℂ) * Complex.I)) =
        ((‖w₁‖ * r₂ : ℝ) : ℂ) *
          (Complex.exp ((Real.pi : ℂ) * Complex.I) *
           Complex.exp ((w₁.arg : ℂ) * Complex.I) *
           Complex.exp (((-η₂ : ℝ) : ℂ) * Complex.I)) := by
      have : (-1 : ℂ) * ((‖w₁‖ : ℂ) * Complex.exp ((w₁.arg : ℂ) * Complex.I)) *
            ((r₂ : ℂ) * Complex.exp (((-η₂ : ℝ) : ℂ) * Complex.I)) =
          ((‖w₁‖ * r₂ : ℝ) : ℂ) * ((-1 : ℂ) * Complex.exp ((w₁.arg : ℂ) * Complex.I) *
            Complex.exp (((-η₂ : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      calc -((‖w₁‖ : ℂ) * Complex.exp ((w₁.arg : ℂ) * Complex.I)) *
            ((r₂ : ℂ) * Complex.exp (((-η₂ : ℝ) : ℂ) * Complex.I))
          = (-1 : ℂ) * ((‖w₁‖ : ℂ) * Complex.exp ((w₁.arg : ℂ) * Complex.I)) *
            ((r₂ : ℂ) * Complex.exp (((-η₂ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = _ := by rw [this, ← hneg1]
    rw [hm, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; dsimp [η₂]; push_cast; ring
  have hprod_w2 : (-w₂ * ξ₁_s) = ((‖w₂‖ * ‖ξ₁_s‖ : ℝ) : ℂ) *
      Complex.exp (((α / 16 : ℝ) : ℂ) * Complex.I) := by
    have hzw : w₂ = (‖w₂‖ : ℂ) * Complex.exp ((w₂.arg : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w₂).symm
    have hneg1 : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      rw [Complex.exp_pi_mul_I]
    conv_lhs => rw [hzw]
    dsimp [ξ₁_s]
    rw [hnorm_ξ1]
    have hm : -((‖w₂‖ : ℂ) * Complex.exp ((w₂.arg : ℂ) * Complex.I)) *
          ((r₁ : ℂ) * Complex.exp (((-η₁ : ℝ) : ℂ) * Complex.I)) =
        ((‖w₂‖ * r₁ : ℝ) : ℂ) *
          (Complex.exp ((Real.pi : ℂ) * Complex.I) *
           Complex.exp ((w₂.arg : ℂ) * Complex.I) *
           Complex.exp (((-η₁ : ℝ) : ℂ) * Complex.I)) := by
      have : (-1 : ℂ) * ((‖w₂‖ : ℂ) * Complex.exp ((w₂.arg : ℂ) * Complex.I)) *
            ((r₁ : ℂ) * Complex.exp (((-η₁ : ℝ) : ℂ) * Complex.I)) =
          ((‖w₂‖ * r₁ : ℝ) : ℂ) * ((-1 : ℂ) * Complex.exp ((w₂.arg : ℂ) * Complex.I) *
            Complex.exp (((-η₁ : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
      calc -((‖w₂‖ : ℂ) * Complex.exp ((w₂.arg : ℂ) * Complex.I)) *
            ((r₁ : ℂ) * Complex.exp (((-η₁ : ℝ) : ℂ) * Complex.I))
          = (-1 : ℂ) * ((‖w₂‖ : ℂ) * Complex.exp ((w₂.arg : ℂ) * Complex.I)) *
            ((r₁ : ℂ) * Complex.exp (((-η₁ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = _ := by rw [this, ← hneg1]
    rw [hm, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; dsimp [η₁]; push_cast; ring
  have hU0_arg_lt : (-((w₁ - ξ₁_s) * ζ₂_s)).arg < α / 8 :=
    im_pos_arg_lt_of_neg_rot (neg_pos.mpr hU0_im) (by linarith)
      (hrot_neg_bnd hr1 hw1_pos hr1_le rfl hnorm_ξ1 hprod_w1 (by rw [hnorm_ζ2]; exact hr2))
  have hU1_arg_lt : (-(ξ₁_s * (w₂ - ζ₂_s))).arg < α / 8 := by
    rw [mul_comm ξ₁_s (w₂ - ζ₂_s)]
    exact im_pos_arg_lt_of_neg_rot (by rw [mul_comm]; exact neg_pos.mpr hU1_im)
      (by linarith)
      (hrot_neg_bnd hr2 hw2_pos hr2_le rfl hnorm_ζ2 hprod_w2 (by rw [hnorm_ξ1]; exact hr1))
  let U : Fin 3 → ℂ := ![(w₁ - ξ₁_s) * ζ₂_s, ξ₁_s * (w₂ - ζ₂_s),
    ((w₁ - ξ₁_s) + ξ₁_s) * (ζ₂_s + (w₂ - ζ₂_s))]
  let W : Fin 3 → ℂ := fun k => U (p⁻¹ k)
  have hW_im : ∀ k : Fin 3, (W k).im < 0 := fun k => by
    have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by fin_cases j <;> simp
    change ((![(w₁ - ξ₁_s) * ζ₂_s, ξ₁_s * (w₂ - ζ₂_s),
      ((w₁ - ξ₁_s) + ξ₁_s) * (ζ₂_s + (w₂ - ζ₂_s))] : Fin 3 → ℂ) (p⁻¹ k)).im < 0
    rcases hfin (p⁻¹ k) with h | h | h <;> rw [h] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · exact hU0_im
    · exact hU1_im
    · rw [sub_add_cancel, add_sub_cancel, ← h2_prod]; exact hW_im 2
  have hlog_im : ∀ k : Fin 3, (map11DToZ p (w₁ - ξ₁_s) ζ₂_s ξ₁_s (w₂ - ζ₂_s) k).im =
      (-W k).arg := fun k => by
    dsimp [map11DToZ, invLogMap3, W, U]; exact Complex.log_im _
  have hθ_mem : ∀ k : Fin 3, (map11DToZ p (w₁ - ξ₁_s) ζ₂_s ξ₁_s (w₂ - ζ₂_s) k).im ∈
      Ioo 0 Real.pi := fun k => by
    rw [hlog_im k]; exact im_pos_arg_mem_Ioo (neg_pos.mpr (hW_im k))
  have hp2_inv : p⁻¹ 2 = 2 := p.injective (by simp [hp2])
  have hp01_inv : ∀ k : Fin 3, k = 0 ∨ k = 1 → p⁻¹ k = 0 ∨ p⁻¹ k = 1 := fun k hk =>
    fin3_ne_two_eq (by
      have hne : p⁻¹ k ≠ p⁻¹ 2 := p⁻¹.injective.ne (by rcases hk with rfl | rfl <;> omega)
      rwa [hp2_inv] at hne)
  have hθ0_lt : (map11DToZ p (w₁ - ξ₁_s) ζ₂_s ξ₁_s (w₂ - ζ₂_s) 0).im < α / 8 := by
    rw [hlog_im 0]; change (-U (p⁻¹ 0)).arg < α / 8
    rcases hp01_inv 0 (Or.inl rfl) with h | h <;> rw [h]
    · exact hU0_arg_lt
    · exact hU1_arg_lt
  have hθ1_lt : (map11DToZ p (w₁ - ξ₁_s) ζ₂_s ξ₁_s (w₂ - ζ₂_s) 1).im < α / 8 := by
    rw [hlog_im 1]; change (-U (p⁻¹ 1)).arg < α / 8
    rcases hp01_inv 1 (Or.inr rfl) with h | h <;> rw [h]
    · exact hU0_arg_lt
    · exact hU1_arg_lt
  have hθ2_lt : (map11DToZ p (w₁ - ξ₁_s) ζ₂_s ξ₁_s (w₂ - ζ₂_s) 2).im = (Z 2).im := by
    rw [hlog_im 2]; change (-U (p⁻¹ 2)).arg = (Z 2).im
    rw [hp2_inv, show U 2 = (w₁ - ξ₁_s + ξ₁_s) * (ζ₂_s + (w₂ - ζ₂_s)) from rfl,
      sub_add_cancel, add_sub_cancel, ← h2_prod]
    exact neg_invExpMap3_arg_eq hppp 2
  dsimp [TubeDomain, ballXBase3]
  refine ⟨fun k => ?_, ?_⟩
  · rw [abs_of_pos (hθ_mem k).1]; exact (hθ_mem k).2
  · rw [abs_of_pos (hθ_mem 0).1, abs_of_pos (hθ_mem 1).1, abs_of_pos (hθ_mem 2).1, hθ2_lt]
    linarith [hZ.2.2.1.2]

private lemma joinedIn_domW_inter_domZ_of_ballX {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) {Z : Fin 3 → ℂ} (hW : Z ∈ domW α θc)
    (hball : Z ∈ TubeDomain ballXBase3) :
    JoinedIn (domW α θc ∩ domZ) Z (domCenter α θc) := by
  have hC_B0 : domCenter α θc ∈ domB0 α θc := domCenter_mem_domB0 hα0 hαh hθ
  have hC_dom : domCenter α θc ∈ domW α θc ∩ domZ := domB0_subset_domZ hα0 hC_B0
  have hC_ball : domCenter α θc ∈ TubeDomain ballXBase3 := by
    refine ⟨pppStripBase3_subset_logStripBase3 (domW_subset_pppStripBase3 hα0 _ hC_dom.1), ?_⟩
    have h0im : (domCenter α θc 0).im = 3 * α / 16 := by simp [domCenter]
    have h1im : (domCenter α θc 1).im = 3 * α / 16 := by simp [domCenter]
    have h2im : (domCenter α θc 2).im = θc := by simp [domCenter]
    dsimp [TubeDomain, ballXBase3]
    rw [h0im, h1im, h2im, abs_of_pos (by linarith), abs_of_pos (by linarith [hα0, hθ.1])]
    linarith only [hα0, hθ.2, Real.pi_pos]
  let γ : ℝ → Fin 3 → ℂ := fun t => (1 - t) • Z + t • domCenter α θc
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  refine ⟨⟨⟨fun t => γ (t : ℝ), hγ_cont.comp continuous_subtype_val⟩,
    by dsimp [γ]; simp, by dsimp [γ]; simp⟩, fun t => ?_⟩
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hsum : (1 - (t : ℝ)) + (t : ℝ) = 1 := sub_add_cancel 1 (t : ℝ)
  have hγW : γ (t : ℝ) ∈ domW α θc := convex_domW α θc hW hC_dom.1 ht1 ht0 hsum
  have hγ_ball : γ (t : ℝ) ∈ TubeDomain ballXBase3 :=
    convex_TubeDomain convex_ballXBase3 hball hC_ball ht1 ht0 hsum
  exact ⟨hγW, ballXBase3_subset_logStripBase3 hγ_ball, mem_m5D1Domain3_of_ballX hγ_ball⟩

private lemma norm_exp_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, mul_zero, mul_one, add_zero, sub_zero,
      Complex.mul_re]
    have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith [Real.cos_sq_add_sin_sq (θ / 2)]
    have h2 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [mul_pow, sq_abs]
    nlinarith [h1, h2]
  have hrt : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    nlinarith [sq_nonneg (‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ - 2 * |Real.sin (θ / 2)|),
      norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg (Real.sin (θ / 2)), hsq]
  rw [hrt]
  have hs := Real.abs_sin_le_abs (x := θ / 2)
  have hd : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith

private lemma neg_arg_sub_abs_le_of_norm_div_sub_one_le {u v : ℂ} {δ : ℝ}
    (hu : u.im < 0) (hv : v.im < 0) (hδ0 : 0 ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hdiv : ‖v / u - 1‖ ≤ δ) :
    |(-v.arg) - (-u.arg)| ≤ 3 * δ := by
  have hau := im_neg_arg_neg hu
  have hav := im_neg_arg_neg hv
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hu; linarith)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hv; linarith)
  have hrep : v / u = ((‖v‖ / ‖u‖ : ℝ) : ℂ) *
      Complex.exp (((v.arg - u.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs =>
      rw [(Complex.norm_mul_exp_arg_mul_I v).symm, (Complex.norm_mul_exp_arg_mul_I u).symm]
    rw [mul_div_mul_comm, ← Complex.exp_sub, ← Complex.ofReal_div,
      ← sub_mul, ← Complex.ofReal_sub]
  have harg : (v / u).arg = v.arg - u.arg := by
    rw [hrep, Complex.arg_real_mul _ (div_pos hv_pos hu_pos), Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr]
    exact ⟨by linarith [hav.1, hau.2], by linarith [hav.2, hau.1]⟩
  have h_abs : |(-v.arg) - (-u.arg)| = |(v / u).arg| := by
    rw [harg, ← abs_neg (v.arg - u.arg)]
    congr 1; ring
  rw [h_abs]
  exact arg_abs_le_of_norm_sub_one_le hδ0 hδ4 hdiv

private lemma im_neg_mul_exp_arg {z : ℂ} {θ : ℝ} (hz : z.im < 0)
    (hlo : 0 < -z.arg - θ) (hhi : -z.arg - θ < Real.pi) :
    (z * Complex.exp ((θ : ℂ) * Complex.I)).im < 0 ∧
      -(z * Complex.exp ((θ : ℂ) * Complex.I)).arg = -z.arg - θ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hz; linarith)
  have heq : z * Complex.exp ((θ : ℂ) * Complex.I) =
      (‖z‖ : ℂ) * Complex.exp (((z.arg + θ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I z).symm]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have him : (z * Complex.exp ((θ : ℂ) * Complex.I)).im < 0 := by
    rw [heq, Complex.im_ofReal_mul, exp_ofReal_mul_I_im]
    have hsin : Real.sin (z.arg + θ) < 0 := by
      have : -Real.sin (-z.arg - θ) = Real.sin (z.arg + θ) := by
        rw [show z.arg + θ = -(-z.arg - θ) by ring, Real.sin_neg]
      rw [← this]
      linarith [Real.sin_pos_of_pos_of_lt_pi hlo hhi]
    exact mul_neg_of_pos_of_neg hz_pos hsin
  refine ⟨him, ?_⟩
  rw [heq, Complex.arg_real_mul _ hz_pos, Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).mpr]
  · ring
  · exact ⟨by linarith, by linarith⟩

private lemma norm_lam_sub_rot_le {w ξ : ℂ} {lam θ : ℝ}
    (hlam0 : 1 / 2 ≤ lam) (hlam1 : lam ≤ 1) (hξ : ‖ξ‖ ≤ ‖w‖ / 1000)
    (hθ : |θ| ≤ (1 - lam) / 100) :
    ‖(lam : ℂ) * (w - (lam : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * ξ)‖ ≤ ‖w - ξ‖ := by
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · have hwnz : w = 0 := norm_eq_zero.mp hw0.symm
    have hξnz : ξ = 0 := norm_eq_zero.mp (by linarith [norm_nonneg ξ, hwnz ▸ hξ])
    simp [hwnz, hξnz]
  let u : ℂ := (lam : ℂ) * (w - (lam : ℂ) * ξ)
  let e : ℂ := (lam : ℂ) ^ 2 * (Complex.exp ((θ : ℂ) * Complex.I) - 1) * ξ
  have hid : (lam : ℂ) * (w - (lam : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * ξ) = u - e := by
    dsimp [u, e]; ring
  rw [hid]
  have h1ml : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hlam_nn : 0 ≤ lam := by linarith
  have hdiff_sq : ‖w - ξ‖ ^ 2 - ‖u‖ ^ 2 ≥ (1 - lam) * (1 / 2) * ‖w‖ ^ 2 := by
    have heq_u : ‖u‖ ^ 2 = lam ^ 2 * ‖w - (lam : ℂ) * ξ‖ ^ 2 := by
      dsimp [u]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_nn, mul_pow]
    have hexp_sq : ∀ (a : ℝ) (z₁ z₂ : ℂ),
        ‖z₁ - (a : ℂ) * z₂‖ ^ 2 =
          ‖z₁‖ ^ 2 - 2 * a * (z₁ * starRingEnd ℂ z₂).re + a ^ 2 * ‖z₂‖ ^ 2 := by
      intro a z₁ z₂
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
        zero_mul, sub_zero, add_zero]
      ring
    have h1 := hexp_sq 1 w ξ
    simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at h1
    have h2 := hexp_sq lam w ξ
    rw [heq_u, h1, h2]
    set c : ℝ := (w * starRingEnd ℂ ξ).re
    have hc_abs : |c| ≤ ‖w‖ * ‖ξ‖ := by
      calc |c| ≤ ‖w * starRingEnd ℂ ξ‖ := Complex.abs_re_le_norm _
        _ = ‖w‖ * ‖ξ‖ := by rw [norm_mul, Complex.norm_conj]
    have hc_bnd : -((‖w‖ ^ 2) / 1000) ≤ c ∧ c ≤ ‖w‖ ^ 2 / 1000 := by
      have hmul : ‖w‖ * ‖ξ‖ ≤ ‖w‖ * (‖w‖ / 1000) := mul_le_mul_of_nonneg_left hξ hw_pos.le
      rw [abs_le] at hc_abs
      exact ⟨by linarith [show ‖w‖ * (‖w‖ / 1000) = ‖w‖ ^ 2 / 1000 by ring],
        by linarith [show ‖w‖ * (‖w‖ / 1000) = ‖w‖ ^ 2 / 1000 by ring]⟩
    have hl_sq : 1 - lam ^ 2 ≥ 1 - lam := by nlinarith
    have hl_cb : |1 - lam ^ 3| ≤ 3 * (1 - lam) := by
      have heq : 1 - lam ^ 3 = (1 - lam) * (1 + lam + lam ^ 2) := by ring
      rw [heq, abs_mul, abs_of_nonneg h1ml, abs_of_nonneg (by positivity)]
      nlinarith
    have hterm_c : -(2 * (1 - lam ^ 3) * c) ≥ -6 * (1 - lam) * (‖w‖ ^ 2 / 1000) := by
      have hc_bnd2 : |c| ≤ ‖w‖ ^ 2 / 1000 := by
        have hmul : ‖w‖ * ‖ξ‖ ≤ ‖w‖ * (‖w‖ / 1000) := mul_le_mul_of_nonneg_left hξ hw_pos.le
        linarith only [hc_abs, hmul, show ‖w‖ * (‖w‖ / 1000) = ‖w‖ ^ 2 / 1000 by ring]
      have h_abs : |2 * (1 - lam ^ 3) * c| ≤ 6 * (1 - lam) * (‖w‖ ^ 2 / 1000) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        calc 2 * |1 - lam ^ 3| * |c|
            ≤ 2 * (3 * (1 - lam)) * (‖w‖ ^ 2 / 1000) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hl_cb two_pos.le) hc_bnd2
                (abs_nonneg c) (by positivity)
          _ = 6 * (1 - lam) * (‖w‖ ^ 2 / 1000) := by ring
      linarith only [(abs_le.mp h_abs).2]
    have hl4 : (1 - lam ^ 4) * ‖ξ‖ ^ 2 ≥ 0 := by
      have : 0 ≤ 1 - lam ^ 4 := by nlinarith
      positivity
    have hmain : ‖w‖ ^ 2 - 2 * c + ‖ξ‖ ^ 2 -
        lam ^ 2 * (‖w‖ ^ 2 - 2 * lam * c + lam ^ 2 * ‖ξ‖ ^ 2) =
        (1 - lam ^ 2) * ‖w‖ ^ 2 - 2 * (1 - lam ^ 3) * c + (1 - lam ^ 4) * ‖ξ‖ ^ 2 := by ring
    rw [hmain]
    nlinarith [sq_nonneg ‖w‖]
  have hsum_le : ‖w - ξ‖ + ‖u‖ ≤ 3 * ‖w‖ := by
    have h1 : ‖w - ξ‖ ≤ ‖w‖ + ‖ξ‖ := norm_sub_le w ξ
    have h2 : ‖u‖ ≤ ‖w‖ + ‖ξ‖ := by
      dsimp [u]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
      have h2a : ‖w - (lam : ℂ) * ξ‖ ≤ ‖w‖ + ‖ξ‖ := by
        calc ‖w - (lam : ℂ) * ξ‖ ≤ ‖w‖ + ‖(lam : ℂ) * ξ‖ := norm_sub_le _ _
          _ = ‖w‖ + lam * ‖ξ‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
          _ ≤ ‖w‖ + ‖ξ‖ := by nlinarith [norm_nonneg ξ]
      nlinarith [norm_nonneg w, norm_nonneg ξ]
    linarith
  have hdiff_le : (1 - lam) * (1 / 6) * ‖w‖ ≤ ‖w - ξ‖ - ‖u‖ := by
    have h1 : (‖w - ξ‖ - ‖u‖) * (‖w - ξ‖ + ‖u‖) = ‖w - ξ‖ ^ 2 - ‖u‖ ^ 2 := by ring
    have h2 : ((1 - lam) * (1 / 6) * ‖w‖) * (3 * ‖w‖) = (1 - lam) * (1 / 2) * ‖w‖ ^ 2 := by ring
    have hsum_pos : 0 < ‖w - ξ‖ + ‖u‖ := by
      have : (1 / 2) * ‖w‖ ≤ ‖w - ξ‖ := by
        have := norm_sub_norm_le w ξ; linarith
      linarith [norm_nonneg u]
    nlinarith [mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (1 - lam) * (1 / 6) * ‖w‖ by positivity)]
  have he_le : ‖e‖ ≤ (1 - lam) * (1 / 100000) * ‖w‖ := by
    dsimp [e]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
    have hl2 : lam ^ 2 ≤ 1 := by nlinarith
    have he1 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ (1 - lam) / 100 :=
      (norm_exp_mul_I_sub_one_le θ).trans hθ
    calc lam ^ 2 * ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ * ‖ξ‖
        ≤ 1 * ((1 - lam) / 100) * (‖w‖ / 1000) := by
          refine mul_le_mul (mul_le_mul hl2 he1 (norm_nonneg _) zero_le_one) hξ (norm_nonneg _)
            (by positivity)
      _ = (1 - lam) * (1 / 100000) * ‖w‖ := by ring
  have hcmp : (1 - lam) * (1 / 100000) * ‖w‖ ≤ (1 - lam) * (1 / 6) * ‖w‖ := by
    nlinarith [h1ml, hw_pos.le]
  calc ‖u - e‖ ≤ ‖u‖ + ‖e‖ := norm_sub_le u e
    _ ≤ ‖w - ξ‖ := by linarith

private lemma domW_witness_rot {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (p : Equiv.Perm (Fin 3)) (hp2 : p 2 = 2) {Z : Fin 3 → ℂ} (hZ : Z ∈ domW α θc)
    {w₁ w₂ ξ₁ ζ₂ : ℂ} (hw1 : w₁.im < 0) (hw2 : w₂.im < 0)
    (hξ1 : ξ₁.im < 0) (hζ2 : ζ₂.im < 0)
    (hw1_sub : (w₁ - ξ₁).im < 0) (hw2_sub : (w₂ - ζ₂).im < 0)
    (hξ1_le : ‖ξ₁‖ ≤ 2 * Real.exp (-domM α) * ‖w₁‖)
    (hζ2_le : ‖ζ₂‖ ≤ 2 * Real.exp (-domM α) * ‖w₂‖)
    (h0 : invExpMap3 Z (p 0) = (w₁ - ξ₁) * ζ₂)
    (h1 : invExpMap3 Z (p 1) = ξ₁ * (w₂ - ζ₂))
    (h2 : invExpMap3 Z 2 = w₁ * w₂) :
    ∃ w₁' w₂' ξ₁' ζ₂' : ℂ,
      w₁'.im < 0 ∧ w₂'.im < 0 ∧ ξ₁'.im < 0 ∧ ζ₂'.im < 0 ∧
      (w₁' - ξ₁').im < 0 ∧ (w₂' - ζ₂').im < 0 ∧
      ‖ξ₁'‖ ≤ 2 * Real.exp (-domM α) * ‖w₁'‖ ∧
      ‖ζ₂'‖ ≤ 2 * Real.exp (-domM α) * ‖w₂'‖ ∧
      (w₁' - ξ₁') * ζ₂' = invExpMap3 Z (p 0) ∧
      ξ₁' * (w₂' - ζ₂') = invExpMap3 Z (p 1) ∧
      w₁' * w₂' = invExpMap3 Z 2 ∧
      α / 8 ≤ -w₁'.arg ∧ -w₁'.arg ≤ Real.pi - α / 8 ∧
      α / 8 ≤ -w₂'.arg ∧ -w₂'.arg ≤ Real.pi - α / 8 := by
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hppp : Z ∈ TubeDomain pppStripBase3 := domW_subset_pppStripBase3 hα0 Z hZ
  have heM : Real.exp (-domM α) ≤ α ^ 3 / 1000000000 := exp_neg_domM_le hα0 hαh
  have ha3 : α ^ 3 ≤ α := by nlinarith [sq_nonneg α]
  have heM_tiny : Real.exp (-domM α) ≤ α / 1000000000 := le_trans heM (by linarith)
  have hw1_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw1; linarith)
  have hw2_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw2; linarith)
  have hw1_ne : w₁ ≠ 0 := norm_pos_iff.mp hw1_pos
  have hw2_ne : w₂ ≠ 0 := norm_pos_iff.mp hw2_pos
  have h_arg_sub1 : |-(w₁ - ξ₁).arg - (-w₁.arg)| ≤ α / 32 := by
    have hdiv : ‖(w₁ - ξ₁) / w₁ - 1‖ ≤ 2 * Real.exp (-domM α) := by
      have : (w₁ - ξ₁) / w₁ - 1 = -(ξ₁ / w₁) := by field_simp [hw1_ne]; ring
      rw [this, norm_neg, norm_div, div_le_iff₀ hw1_pos]
      exact hξ1_le
    have h4 : 2 * Real.exp (-domM α) ≤ 1 / 4 := by linarith
    have hb := neg_arg_sub_abs_le_of_norm_div_sub_one_le hw1 hw1_sub (by positivity) h4 hdiv
    linarith
  have h_arg_sub2 : |-(w₂ - ζ₂).arg - (-w₂.arg)| ≤ α / 32 := by
    have hdiv : ‖(w₂ - ζ₂) / w₂ - 1‖ ≤ 2 * Real.exp (-domM α) := by
      have : (w₂ - ζ₂) / w₂ - 1 = -(ζ₂ / w₂) := by field_simp [hw2_ne]; ring
      rw [this, norm_neg, norm_div, div_le_iff₀ hw2_pos]
      exact hζ2_le
    have h4 : 2 * Real.exp (-domM α) ≤ 1 / 4 := by linarith
    have hb := neg_arg_sub_abs_le_of_norm_div_sub_one_le hw2 hw2_sub (by positivity) h4 hdiv
    linarith
  have hW_im : ∀ k : Fin 3, (invExpMap3 Z k).im < 0 := im_neg_iff_exp_arg hppp
  have hw12_arg : (-w₁.arg) + (-w₂.arg) = Real.pi - (Z 2).im := by
    have hpos : 0 < (-(w₁ * w₂)).im := by rw [← h2]; exact neg_pos.mpr (hW_im 2)
    have hinv2 := neg_invExpMap3_eq_exp_sub_pi hppp 2
    rw [h2, im_neg_mul_arg hw1 hw2 hpos] at hinv2
    linarith
  have hp0_is : p 0 = 0 ∨ p 0 = 1 :=
    fin3_ne_two_eq (fun h => absurd (p.injective (h.trans hp2.symm)) (by omega))
  have hp1_is : p 1 = 0 ∨ p 1 = 1 :=
    fin3_ne_two_eq (fun h => absurd (p.injective (h.trans hp2.symm)) (by omega))
  have hp0_lt : (Z (p 0)).im < Real.pi - 3 * α / 4 := by
    rcases hp0_is with h | h <;> rw [h] <;> [exact hZ.1.2; exact hZ.2.1.2]
  have hp1_lt : (Z (p 1)).im < Real.pi - 3 * α / 4 := by
    rcases hp1_is with h | h <;> rw [h] <;> [exact hZ.1.2; exact hZ.2.1.2]
  have hp0_pos : 0 < (Z (p 0)).im := (hppp (p 0)).1
  have hp1_pos : 0 < (Z (p 1)).im := (hppp (p 1)).1
  have hU0_arg : (-(w₁ - ξ₁).arg) + (-ζ₂.arg) = Real.pi - (Z (p 0)).im := by
    have hpos : 0 < (-((w₁ - ξ₁) * ζ₂)).im := by rw [← h0]; exact neg_pos.mpr (hW_im (p 0))
    have hinv0 := neg_invExpMap3_eq_exp_sub_pi hppp (p 0)
    rw [h0, im_neg_mul_arg hw1_sub hζ2 hpos] at hinv0
    linarith
  have hU1_arg : (-ξ₁.arg) + (-(w₂ - ζ₂).arg) = Real.pi - (Z (p 1)).im := by
    have hpos : 0 < (-(ξ₁ * (w₂ - ζ₂))).im := by rw [← h1]; exact neg_pos.mpr (hW_im (p 1))
    have hinv1 := neg_invExpMap3_eq_exp_sub_pi hppp (p 1)
    rw [h1, im_neg_mul_arg hξ1 hw2_sub hpos] at hinv1
    linarith
  have h12_sum : (-w₁.arg) + (-w₂.arg) ∈ Ioo (3 * α / 4) (Real.pi - α / 3) := by
    rw [hw12_arg]
    exact ⟨by linarith [hZ.2.2.1.2], by linarith [hZ.2.2.1.1]⟩
  have haw1 := im_neg_arg_neg hw1
  have haw2 := im_neg_arg_neg hw2
  have haξ1 := im_neg_arg_neg hξ1
  have haζ2 := im_neg_arg_neg hζ2
  have haw1s := im_neg_arg_neg hw1_sub
  have haw2s := im_neg_arg_neg hw2_sub
  have has1 := abs_le.mp h_arg_sub1
  have has2 := abs_le.mp h_arg_sub2
  have hrot_case : ∀ (θ : ℝ) (w₁' w₂' ξ₁' ζ₂' : ℂ),
      w₁' = w₁ * Complex.exp ((θ : ℂ) * Complex.I) →
      w₂' = w₂ * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) →
      ξ₁' = ξ₁ * Complex.exp ((θ : ℂ) * Complex.I) →
      ζ₂' = ζ₂ * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) →
      0 < -w₁.arg - θ → -w₁.arg - θ < Real.pi →
      0 < -w₂.arg + θ → -w₂.arg + θ < Real.pi →
      0 < -ξ₁.arg - θ → -ξ₁.arg - θ < Real.pi →
      0 < -ζ₂.arg + θ → -ζ₂.arg + θ < Real.pi →
      0 < -(w₁ - ξ₁).arg - θ → -(w₁ - ξ₁).arg - θ < Real.pi →
      0 < -(w₂ - ζ₂).arg + θ → -(w₂ - ζ₂).arg + θ < Real.pi →
      α / 8 ≤ -w₁.arg - θ → -w₁.arg - θ ≤ Real.pi - α / 8 →
      α / 8 ≤ -w₂.arg + θ → -w₂.arg + θ ≤ Real.pi - α / 8 →
      ∃ a b c d : ℂ,
        a.im < 0 ∧ b.im < 0 ∧ c.im < 0 ∧ d.im < 0 ∧
        (a - c).im < 0 ∧ (b - d).im < 0 ∧
        ‖c‖ ≤ 2 * Real.exp (-domM α) * ‖a‖ ∧
        ‖d‖ ≤ 2 * Real.exp (-domM α) * ‖b‖ ∧
        (a - c) * d = invExpMap3 Z (p 0) ∧
        c * (b - d) = invExpMap3 Z (p 1) ∧
        a * b = invExpMap3 Z 2 ∧
        α / 8 ≤ -a.arg ∧ -a.arg ≤ Real.pi - α / 8 ∧
        α / 8 ≤ -b.arg ∧ -b.arg ≤ Real.pi - α / 8 := by
    intro θ w₁' w₂' ξ₁' ζ₂' ew1 ew2 eξ1 eζ2 h1lo h1hi h2lo h2hi
      h3lo h3hi h4lo h4hi h5lo h5hi h6lo h6hi ha1l ha1u ha2l ha2u
    have hw1' := im_neg_mul_exp_arg hw1 h1lo h1hi
    have hw2' := im_neg_mul_exp_arg hw2 (by linarith : 0 < -w₂.arg - (-θ))
      (by linarith : -w₂.arg - (-θ) < Real.pi)
    have hξ1' := im_neg_mul_exp_arg hξ1 h3lo h3hi
    have hζ2' := im_neg_mul_exp_arg hζ2 (by linarith : 0 < -ζ₂.arg - (-θ))
      (by linarith : -ζ₂.arg - (-θ) < Real.pi)
    have hsub1_eq : w₁' - ξ₁' = (w₁ - ξ₁) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [ew1, eξ1]; ring
    have hsub2_eq : w₂' - ζ₂' = (w₂ - ζ₂) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [ew2, eζ2]; ring
    have hw1s' := im_neg_mul_exp_arg hw1_sub h5lo h5hi
    have hw2s' := im_neg_mul_exp_arg hw2_sub (by linarith : 0 < -(w₂ - ζ₂).arg - (-θ))
      (by linarith : -(w₂ - ζ₂).arg - (-θ) < Real.pi)
    have hcancel : Complex.exp ((θ : ℂ) * Complex.I) *
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    refine ⟨w₁', w₂', ξ₁', ζ₂', ew1 ▸ hw1'.1, ew2 ▸ hw2'.1, eξ1 ▸ hξ1'.1, eζ2 ▸ hζ2'.1,
      hsub1_eq ▸ hw1s'.1, hsub2_eq ▸ hw2s'.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ew1, eξ1, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
      exact hξ1_le
    · rw [ew2, eζ2, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
      exact hζ2_le
    · rw [hsub1_eq, eζ2]
      calc (w₁ - ξ₁) * Complex.exp ((θ : ℂ) * Complex.I) *
            (ζ₂ * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))
          = (w₁ - ξ₁) * ζ₂ * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = invExpMap3 Z (p 0) := by rw [hcancel, mul_one, ← h0]
    · rw [eξ1, hsub2_eq]
      calc ξ₁ * Complex.exp ((θ : ℂ) * Complex.I) *
            ((w₂ - ζ₂) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))
          = ξ₁ * (w₂ - ζ₂) * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = invExpMap3 Z (p 1) := by rw [hcancel, mul_one, ← h1]
    · rw [ew1, ew2]
      calc w₁ * Complex.exp ((θ : ℂ) * Complex.I) *
            (w₂ * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))
          = w₁ * w₂ * (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = invExpMap3 Z 2 := by rw [hcancel, mul_one, ← h2]
    · rw [ew1, hw1'.2]; exact ha1l
    · rw [ew1, hw1'.2]; exact ha1u
    · rw [ew2, hw2'.2]; linarith
    · rw [ew2, hw2'.2]; linarith
  by_cases hw1_lt : -w₁.arg < α / 8
  · refine hrot_case (-(α / 4))
      (w₁ * Complex.exp (((-(α / 4) : ℝ) : ℂ) * Complex.I))
      (w₂ * Complex.exp (((-(-(α / 4)) : ℝ) : ℂ) * Complex.I))
      (ξ₁ * Complex.exp (((-(α / 4) : ℝ) : ℂ) * Complex.I))
      (ζ₂ * Complex.exp (((-(-(α / 4)) : ℝ) : ℂ) * Complex.I))
      rfl rfl rfl rfl
      (by linarith [haw1.2]) (by linarith [haw1.1])
      (by linarith [h12_sum.1]) (by linarith [h12_sum.2, haw1.2])
      (by linarith [haξ1.2]) (by linarith [hU1_arg, h12_sum.1, hp1_pos, has2.1])
      (by linarith [hU0_arg, hp0_lt, has1.2]) (by linarith [haζ2.1])
      (by linarith [haw1s.2]) (by linarith [has1.2])
      (by linarith [h12_sum.1, has2.1]) (by linarith [h12_sum.2, haw1.2, has2.2])
      (by linarith) (by linarith)
      (by linarith [h12_sum.1]) (by linarith [h12_sum.2, haw1.2])
  · push Not at hw1_lt
    by_cases hw2_lt : -w₂.arg < α / 8
    · refine hrot_case (α / 4)
        (w₁ * Complex.exp (((α / 4 : ℝ) : ℂ) * Complex.I))
        (w₂ * Complex.exp (((-(α / 4) : ℝ) : ℂ) * Complex.I))
        (ξ₁ * Complex.exp (((α / 4 : ℝ) : ℂ) * Complex.I))
        (ζ₂ * Complex.exp (((-(α / 4) : ℝ) : ℂ) * Complex.I))
        rfl rfl rfl rfl
        (by linarith [h12_sum.1]) (by linarith [h12_sum.2, haw2.2])
        (by linarith [haw2.2]) (by linarith [haw2.1])
        (by linarith [hU1_arg, hp1_lt, has2.2]) (by linarith [haξ1.1])
        (by linarith [haζ2.2]) (by linarith [hU0_arg, h12_sum.1, hp0_pos, has1.1])
        (by linarith [h12_sum.1, has1.1]) (by linarith [h12_sum.2, haw2.2, has1.2])
        (by linarith [haw2s.2]) (by linarith [has2.2])
        (by linarith [h12_sum.1]) (by linarith [h12_sum.2, haw2.2])
        (by linarith) (by linarith)
    · push Not at hw2_lt
      exact ⟨w₁, w₂, ξ₁, ζ₂, hw1, hw2, hξ1, hζ2, hw1_sub, hw2_sub, hξ1_le, hζ2_le,
        h0.symm, h1.symm, h2.symm, hw1_lt, by linarith [h12_sum.2], hw2_lt,
        by linarith [h12_sum.2]⟩

private lemma neg_mul_arg_eq_sub_sum {u v : ℂ} (hu : u.im < 0) (hv : v.im < 0)
    (hpos : 0 < (-(u * v)).im) :
    (-(u * v)).arg = Real.pi - ((-u.arg) + (-v.arg)) := by
  have hsum := (neg_mul_im_pos_iff_arg hu hv).mp hpos
  have hau := im_neg_arg_neg hu
  have hav := im_neg_arg_neg hv
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hu; linarith)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hv; linarith)
  have hneg1 : (-1 : ℂ) = Complex.exp ((Real.pi : ℂ) * Complex.I) := Complex.exp_pi_mul_I.symm
  have hprod : -(u * v) = ((‖u‖ * ‖v‖ : ℝ) : ℂ) *
      Complex.exp (((Real.pi - ((-u.arg) + (-v.arg)) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs =>
      rw [← Complex.norm_mul_exp_arg_mul_I u, ← Complex.norm_mul_exp_arg_mul_I v]
    calc -(((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I)) *
          ((‖v‖ : ℂ) * Complex.exp ((v.arg : ℂ) * Complex.I)))
        = ((‖u‖ * ‖v‖ : ℝ) : ℂ) *
            (Complex.exp ((Real.pi : ℂ) * Complex.I) *
             Complex.exp ((u.arg : ℂ) * Complex.I) *
             Complex.exp ((v.arg : ℂ) * Complex.I)) := by
          rw [← hneg1]; push_cast; ring
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hprod, Complex.arg_real_mul _ (mul_pos hu_pos hv_pos), Complex.arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).mpr]
  exact ⟨by linarith [hsum], by linarith [hau.2, hav.2]⟩

private lemma domW_step1_sub_arg_diff {α : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    {w u : ℂ} (hw_sub : (w - u).im < 0)
    (hu_le : ‖u‖ ≤ 2 * Real.exp (-domM α) * ‖w‖)
    {s t δ_rot : ℝ} (hs_bnd : |s| ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hδ0 : 0 ≤ δ_rot) (hδ_bnd : δ_rot ≤ 1 / 100)
    (hw_pos : 0 < ‖w‖)
    (hw_ut_im : (w - (((1 - t / 2 : ℝ) : ℂ) *
      Complex.exp (((-s * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * u)).im < 0) :
    |-(w - (((1 - t / 2 : ℝ) : ℂ) *
      Complex.exp (((-s * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * u)).arg -
      (-(w - u).arg)| ≤ 24 * (t / 2) * Real.exp (-domM α) := by
  let lam : ℝ := 1 - t / 2
  let ut : ℂ := (lam : ℂ) * Complex.exp (((-s * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * u
  have heM : Real.exp (-domM α) ≤ α ^ 3 / 1000000000 := exp_neg_domM_le hα0 hαh
  have ha3 : α ^ 3 ≤ α := by
    have ha2 : α ^ 2 ≤ 1 := by nlinarith only [hα0, hαh]
    nlinarith only [ha2, hα0]
  have heM_tiny : Real.exp (-domM α) ≤ α / 1000000000 := by linarith only [heM, ha3]
  have hlam_lo : 1 / 2 ≤ lam := by dsimp [lam]; linarith only [ht.2]
  have hlam_hi : lam ≤ 1 := by dsimp [lam]; linarith only [ht.1]
  have hlam_pos : 0 < lam := by linarith only [hlam_lo]
  have hws_ge : (1 / 2) * ‖w‖ ≤ ‖w - u‖ := by
    have hns := norm_sub_norm_le w u
    have hsc := mul_le_mul_of_nonneg_right
      (show 2 * Real.exp (-domM α) ≤ 1 / 2 by linarith only [heM_tiny, hαh]) hw_pos.le
    linarith only [hns, hu_le, hsc]
  have hws_pos : 0 < ‖w - u‖ := by linarith only [hws_ge, hw_pos]
  have ht0 : 0 ≤ t / 2 := by linarith only [ht.1]
  have he_bnd : ‖1 - Complex.exp (((-s * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I)‖ ≤
      (t / 2) * δ_rot := by
    rw [norm_sub_rev]
    refine (norm_exp_mul_I_sub_one_le _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht0, abs_of_nonneg hδ0]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht0 hs_bnd) hδ0
  have heq : u - ut = ((t / 2 : ℝ) : ℂ) * u + ((lam : ℂ) *
      (1 - Complex.exp (((-s * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I))) * u := by
    dsimp [ut, lam]; push_cast; ring
  have hn1 : ‖((t / 2 : ℝ) : ℂ) * u‖ = (t / 2) * ‖u‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have hn2 : ‖((lam : ℂ) *
      (1 - Complex.exp (((-s * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I))) * u‖ ≤
      (t / 2) * δ_rot * ‖u‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    calc lam * ‖1 - Complex.exp _‖ * ‖u‖ ≤ 1 * ((t / 2) * δ_rot) * ‖u‖ := by
          refine mul_le_mul (mul_le_mul hlam_hi he_bnd (norm_nonneg _) zero_le_one) le_rfl
            (norm_nonneg _) (mul_nonneg zero_le_one (mul_nonneg ht0 hδ0))
      _ = (t / 2) * δ_rot * ‖u‖ := by ring
  have hδ_mul : (t / 2) * δ_rot * ‖u‖ ≤ (t / 2) * 1 * ‖u‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hδ_bnd]) ht0) (norm_nonneg u)
  have hu_w : 2 * (t / 2) * ‖u‖ ≤ 4 * (t / 2) * Real.exp (-domM α) * ‖w‖ := by
    have hsc := mul_le_mul_of_nonneg_left hu_le (show 0 ≤ 2 * (t / 2) by linarith only [ht0])
    linarith only [hsc]
  have hdiff_u : ‖u - ut‖ ≤ 4 * (t / 2) * Real.exp (-domM α) * ‖w‖ := by
    calc ‖u - ut‖ ≤ ‖((t / 2 : ℝ) : ℂ) * u‖ + ‖((lam : ℂ) *
          (1 - Complex.exp (((-s * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I))) * u‖ := by
          rw [heq]; exact norm_add_le _ _
      _ ≤ (t / 2) * ‖u‖ + (t / 2) * δ_rot * ‖u‖ := add_le_add hn1.le hn2
      _ ≤ 2 * (t / 2) * ‖u‖ := by linarith only [hδ_mul]
      _ ≤ 4 * (t / 2) * Real.exp (-domM α) * ‖w‖ := hu_w
  have ht_exp_nonneg : 0 ≤ (t / 2) * Real.exp (-domM α) :=
    mul_nonneg ht0 (Real.exp_pos (-domM α)).le
  have ht_exp_le : (t / 2) * Real.exp (-domM α) ≤ Real.exp (-domM α) / 2 := by
    have hsc := mul_le_mul_of_nonneg_right
      (show t / 2 ≤ 1 / 2 by linarith only [ht.2]) (Real.exp_pos (-domM α)).le
    linarith only [hsc]
  have hsub_diff : ‖(w - ut) / (w - u) - 1‖ ≤ 8 * (t / 2) * Real.exp (-domM α) := by
    have hdiv_eq : (w - ut) / (w - u) - 1 = (u - ut) / (w - u) := by
      field_simp [norm_pos_iff.mp hws_pos]; ring
    rw [hdiv_eq, norm_div, div_le_iff₀ hws_pos]
    have hsc := mul_le_mul_of_nonneg_left hws_ge
      (show 0 ≤ 8 * (t / 2) * Real.exp (-domM α) by
        rw [mul_assoc]; exact mul_nonneg (by norm_num) ht_exp_nonneg)
    linarith only [hdiff_u, hsc]
  have h0 : 0 ≤ 8 * (t / 2) * Real.exp (-domM α) := by
    rw [mul_assoc]; exact mul_nonneg (by norm_num) ht_exp_nonneg
  have h4 : 8 * (t / 2) * Real.exp (-domM α) ≤ 1 / 4 := by
    rw [mul_assoc]; linarith only [ht_exp_le, heM_tiny, hαh]
  have h := neg_arg_sub_abs_le_of_norm_div_sub_one_le hw_sub hw_ut_im h0 h4 hsub_diff
  linarith only [h]

private lemma domW_step1_sum_bnd {α θ a₁ a₂ a₁_0 a₂_0 t : ℝ}
    (hα0 : 0 < α) (hαh : α ≤ 1 / 2) (hpi3 : Real.pi > 3)
    (hθ0 : 0 < θ) (hθ_hi : θ < Real.pi - 3 * α / 4)
    (hU : a₁_0 + a₂_0 = Real.pi - θ)
    (heM_tiny : Real.exp (-domM α) ≤ α / 1000000000)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (ha1 : |a₁ - a₁_0| ≤ 24 * (t / 2) * Real.exp (-domM α))
    (ha2 : a₂ = a₂_0 + (if θ < α / 8 then (-1 : ℝ)
      else if θ ≤ Real.pi - 7 * α / 8 then 0 else 1) * (t / 2) * (64 * Real.exp (-domM α))) :
    3 * α / 4 < a₁ + a₂ ∧ a₁ + a₂ < Real.pi := by
  have ht_exp_nonneg : 0 ≤ (t / 2) * Real.exp (-domM α) :=
    mul_nonneg (by linarith only [ht.1]) (Real.exp_pos (-domM α)).le
  have ht_exp_le : (t / 2) * Real.exp (-domM α) ≤ Real.exp (-domM α) / 2 := by
    have hsc := mul_le_mul_of_nonneg_right
      (show t / 2 ≤ 1 / 2 by linarith only [ht.2]) (Real.exp_pos (-domM α)).le
    linarith only [hsc]
  have ha1m := abs_le.mp ha1
  have ha1' : -24 * ((t / 2) * Real.exp (-domM α)) ≤ a₁ - a₁_0 ∧
      a₁ - a₁_0 ≤ 24 * ((t / 2) * Real.exp (-domM α)) :=
    ⟨by linarith only [ha1m.1], by linarith only [ha1m.2]⟩
  have heq : a₁ + a₂ = Real.pi - θ + (if θ < α / 8 then (-1 : ℝ)
      else if θ ≤ Real.pi - 7 * α / 8 then 0 else 1) * (t / 2) * (64 * Real.exp (-domM α)) +
      (a₁ - a₁_0) := by
    rw [ha2]; linarith only [hU]
  rw [heq]
  split_ifs with hlt hle
  · rw [show (-1 : ℝ) * (t / 2) * (64 * Real.exp (-domM α)) =
      -64 * ((t / 2) * Real.exp (-domM α)) by ring]
    exact ⟨by linarith only [ha1'.1, hlt, ht_exp_le, heM_tiny, hα0, hαh, hpi3],
      by linarith only [ha1'.2, hθ0, ht_exp_nonneg]⟩
  · rw [show (0 : ℝ) * (t / 2) * (64 * Real.exp (-domM α)) = 0 by ring]
    exact ⟨by linarith only [ha1'.1, hle, ht_exp_le, heM_tiny, hα0],
      by linarith only [ha1'.2, hlt, ht_exp_le, heM_tiny, hα0]⟩
  · rw [show (1 : ℝ) * (t / 2) * (64 * Real.exp (-domM α)) =
      64 * ((t / 2) * Real.exp (-domM α)) by ring]
    exact ⟨by linarith only [ha1'.1, hθ_hi, ht_exp_nonneg],
      by linarith only [ha1'.2, hle, ht_exp_le, heM_tiny, hα0, hαh, hpi3]⟩

private lemma joinedIn_domW_step1_all {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (p : Equiv.Perm (Fin 3)) (hp2 : p 2 = 2) {Z : Fin 3 → ℂ} (hZ : Z ∈ domW α θc)
    {w₁ w₂ ξ₁ ζ₂ : ℂ} (hw1 : w₁.im < 0) (hw2 : w₂.im < 0)
    (hξ1 : ξ₁.im < 0) (hζ2 : ζ₂.im < 0)
    (hw1_sub : (w₁ - ξ₁).im < 0) (hw2_sub : (w₂ - ζ₂).im < 0)
    (hξ1_le : ‖ξ₁‖ ≤ 2 * Real.exp (-domM α) * ‖w₁‖)
    (hζ2_le : ‖ζ₂‖ ≤ 2 * Real.exp (-domM α) * ‖w₂‖)
    (hw1_arg_lo : α / 8 ≤ -w₁.arg) (hw1_arg_hi : -w₁.arg ≤ Real.pi - α / 8)
    (hw2_arg_lo : α / 8 ≤ -w₂.arg) (hw2_arg_hi : -w₂.arg ≤ Real.pi - α / 8)
    (h0 : invExpMap3 Z (p 0) = (w₁ - ξ₁) * ζ₂)
    (h1 : invExpMap3 Z (p 1) = ξ₁ * (w₂ - ζ₂))
    (h2 : invExpMap3 Z 2 = w₁ * w₂) :
    let δ_rot : ℝ := 64 * Real.exp (-domM α)
    let s₀ : ℝ := if (Z (p 0)).im < α / 8 then -1
      else if (Z (p 0)).im ≤ Real.pi - 7 * α / 8 then 0 else 1
    let s₁ : ℝ := if (Z (p 1)).im < α / 8 then -1
      else if (Z (p 1)).im ≤ Real.pi - 7 * α / 8 then 0 else 1
    let ξf : ℝ → ℂ := fun t =>
      ((1 - t / 2 : ℝ) : ℂ) *
        Complex.exp (((-s₁ * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * ξ₁
    let ζf : ℝ → ℂ := fun t =>
      ((1 - t / 2 : ℝ) : ℂ) *
        Complex.exp (((-s₀ * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * ζ₂
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (w₁ - ξf t).im < 0 ∧ (ζf t).im < 0 ∧ (ξf t).im < 0 ∧ (w₂ - ζf t).im < 0 ∧
      ((w₁ - ξf t) * ζf t).im < 0 ∧
      0 < ((-((w₁ - ξf t) * ζf t)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im ∧
      (ξf t * (w₂ - ζf t)).im < 0 ∧
      0 < ((-(ξf t * (w₂ - ζf t))) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im ∧
      ‖(w₁ - ξf t) * ζf t‖ ≤ ‖(w₁ - ξ₁) * ζ₂‖ ∧
      ‖ξf t * (w₂ - ζf t)‖ ≤ ‖ξ₁ * (w₂ - ζ₂)‖ ∧
      (-((w₁ - ξf t) * ζf t)).arg = Real.pi - ((-(w₁ - ξf t).arg) + (-(ζf t).arg)) ∧
      (-(ξf t * (w₂ - ζf t))).arg = Real.pi - ((-(ξf t).arg) + (-(w₂ - ζf t).arg)) ∧
      |-(w₁ - ξf t).arg - (-(w₁ - ξ₁).arg)| ≤ 24 * (t / 2) * Real.exp (-domM α) ∧
      |-(w₂ - ζf t).arg - (-(w₂ - ζ₂).arg)| ≤ 24 * (t / 2) * Real.exp (-domM α) ∧
      -(ξf t).arg = -ξ₁.arg + s₁ * (t / 2) * δ_rot ∧
      -(ζf t).arg = -ζ₂.arg + s₀ * (t / 2) * δ_rot := by
  intro δ_rot s₀ s₁ ξf ζf
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hppp : Z ∈ TubeDomain pppStripBase3 := domW_subset_pppStripBase3 hα0 Z hZ
  have heM : Real.exp (-domM α) ≤ α ^ 3 / 1000000000 := exp_neg_domM_le hα0 hαh
  have ha3 : α ^ 3 ≤ α := by nlinarith [sq_nonneg α]
  have heM_tiny : Real.exp (-domM α) ≤ α / 1000000000 := le_trans heM (by linarith)
  have hW_im : ∀ k : Fin 3, (invExpMap3 Z k).im < 0 := im_neg_iff_exp_arg hppp
  have hw1_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw1; linarith)
  have hw2_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw2; linarith)
  have hξ1_pos : 0 < ‖ξ₁‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hξ1; linarith)
  have hζ2_pos : 0 < ‖ζ₂‖ := norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hζ2; linarith)
  have hw12_arg : (-w₁.arg) + (-w₂.arg) = Real.pi - (Z 2).im := by
    have hpos : 0 < (-(w₁ * w₂)).im := by rw [← h2]; exact neg_pos.mpr (hW_im 2)
    have hinv2 := neg_invExpMap3_eq_exp_sub_pi hppp 2
    rw [h2, im_neg_mul_arg hw1 hw2 hpos] at hinv2
    linarith
  have hp0_lt : (Z (p 0)).im < Real.pi - 3 * α / 4 := by
    have hne : p 0 ≠ 2 := fun h => by
      have h02 : (0 : ℕ) = 2 := congrArg Fin.val (p.injective (h.trans hp2.symm))
      omega
    rcases fin3_ne_two_eq hne with h | h <;> rw [h]
    · exact hZ.1.2
    · exact hZ.2.1.2
  have hp1_lt : (Z (p 1)).im < Real.pi - 3 * α / 4 := by
    have hne : p 1 ≠ 2 := fun h => by
      have h12 : (1 : ℕ) = 2 := congrArg Fin.val (p.injective (h.trans hp2.symm))
      omega
    rcases fin3_ne_two_eq hne with h | h <;> rw [h]
    · exact hZ.1.2
    · exact hZ.2.1.2
  have hw1_upper : -w₁.arg < Real.pi - 11 * α / 24 :=
    by linarith only [hw12_arg, hZ.2.2.1.1, hw2_arg_lo]
  have hw2_upper : -w₂.arg < Real.pi - 11 * α / 24 :=
    by linarith only [hw12_arg, hZ.2.2.1.1, hw1_arg_lo]
  have hw1_im_bnd : (α / (4 * Real.pi)) * ‖w₁‖ ≤ -w₁.im := by
    have hsin : Real.sin (α / 8) ≤ Real.sin (-w₁.arg) := by
      rcases le_total (-w₁.arg) (Real.pi / 2) with hl | hr
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [hα0, hpi3]) hl hw1_arg_lo
      · rw [← Real.sin_pi_sub (-w₁.arg)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [hα0, hpi3]) (by linarith only [hr]) (by linarith only [hw1_arg_hi])
    have hm := Real.mul_le_sin (by linarith only [hα0] : 0 ≤ α / 8) (by linarith only [hαh, hpi3])
    have hsin_eq : -w₁.im = ‖w₁‖ * Real.sin (-w₁.arg) := by
      rw [im_neg_sin_arg_bounds hw1, mul_div_cancel₀ _ hw1_pos.ne']
    rw [hsin_eq, mul_comm ‖w₁‖]
    have h_div : α / (4 * Real.pi) ≤ Real.sin (-w₁.arg) := by
      linarith only [hm, hsin, show 2 / Real.pi * (α / 8) = α / (4 * Real.pi) by ring]
    exact mul_le_mul_of_nonneg_right h_div hw1_pos.le
  have hw2_im_bnd : (α / (4 * Real.pi)) * ‖w₂‖ ≤ -w₂.im := by
    have hsin : Real.sin (α / 8) ≤ Real.sin (-w₂.arg) := by
      rcases le_total (-w₂.arg) (Real.pi / 2) with hl | hr
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [hα0, hpi3]) hl hw2_arg_lo
      · rw [← Real.sin_pi_sub (-w₂.arg)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [hα0, hpi3]) (by linarith only [hr]) (by linarith only [hw2_arg_hi])
    have hm := Real.mul_le_sin (by linarith only [hα0] : 0 ≤ α / 8) (by linarith only [hαh, hpi3])
    have hsin_eq : -w₂.im = ‖w₂‖ * Real.sin (-w₂.arg) := by
      rw [im_neg_sin_arg_bounds hw2, mul_div_cancel₀ _ hw2_pos.ne']
    rw [hsin_eq, mul_comm ‖w₂‖]
    have h_div : α / (4 * Real.pi) ≤ Real.sin (-w₂.arg) := by
      linarith only [hm, hsin, show 2 / Real.pi * (α / 8) = α / (4 * Real.pi) by ring]
    exact mul_le_mul_of_nonneg_right h_div hw2_pos.le
  have h2e_lt_alpha : 2 * Real.exp (-domM α) < α / (4 * Real.pi) := by
    have hpi100 : α / 1000000000 < α / (8 * Real.pi) :=
      div_lt_div_of_pos_left hα0 (by positivity) (by linarith only [hpi4])
    have hpi_pos8 : 0 < α / (8 * Real.pi) := by positivity
    linarith only [heM_tiny, hpi100, hpi_pos8,
      show α / (4 * Real.pi) = 2 * (α / (8 * Real.pi)) by ring]
  have h_sub1_arg : |-(w₁ - ξ₁).arg - (-w₁.arg)| ≤ 6 * Real.exp (-domM α) := by
    have hdiv : ‖(w₁ - ξ₁) / w₁ - 1‖ ≤ 2 * Real.exp (-domM α) := by
      have : (w₁ - ξ₁) / w₁ - 1 = -(ξ₁ / w₁) := by
        field_simp [norm_pos_iff.mp hw1_pos]; ring
      rw [this, norm_neg, norm_div, div_le_iff₀ hw1_pos]; exact hξ1_le
    have hb := neg_arg_sub_abs_le_of_norm_div_sub_one_le hw1 hw1_sub (by positivity)
      (by linarith only [heM_tiny, hαh]) hdiv
    linarith only [hb]
  have h_sub2_arg : |-(w₂ - ζ₂).arg - (-w₂.arg)| ≤ 6 * Real.exp (-domM α) := by
    have hdiv : ‖(w₂ - ζ₂) / w₂ - 1‖ ≤ 2 * Real.exp (-domM α) := by
      have : (w₂ - ζ₂) / w₂ - 1 = -(ζ₂ / w₂) := by
        field_simp [norm_pos_iff.mp hw2_pos]; ring
      rw [this, norm_neg, norm_div, div_le_iff₀ hw2_pos]; exact hζ2_le
    have hb := neg_arg_sub_abs_le_of_norm_div_sub_one_le hw2 hw2_sub (by positivity)
      (by linarith only [heM_tiny, hαh]) hdiv
    linarith only [hb]
  have hU0_arg : (-(w₁ - ξ₁).arg) + (-ζ₂.arg) = Real.pi - (Z (p 0)).im := by
    have hpos : 0 < (-((w₁ - ξ₁) * ζ₂)).im := by rw [← h0]; exact neg_pos.mpr (hW_im (p 0))
    have hinv0 := neg_invExpMap3_eq_exp_sub_pi hppp (p 0)
    rw [h0, im_neg_mul_arg hw1_sub hζ2 hpos] at hinv0
    linarith only [hinv0]
  have hU1_arg : (-ξ₁.arg) + (-(w₂ - ζ₂).arg) = Real.pi - (Z (p 1)).im := by
    have hpos : 0 < (-(ξ₁ * (w₂ - ζ₂))).im := by rw [← h1]; exact neg_pos.mpr (hW_im (p 1))
    have hinv1 := neg_invExpMap3_eq_exp_sub_pi hppp (p 1)
    rw [h1, im_neg_mul_arg hξ1 hw2_sub hpos] at hinv1
    linarith only [hinv1]
  have hs0_bnd : |s₀| ≤ 1 := by dsimp [s₀]; split_ifs <;> norm_num
  have hs1_bnd : |s₁| ≤ 1 := by dsimp [s₁]; split_ifs <;> norm_num
  have hδ_rot_bnd : δ_rot ≤ 1 / 100 := by dsimp [δ_rot]; linarith only [heM_tiny, hαh]
  intro t ht
  · let lam : ℝ := 1 - t / 2
    have hlam_lo : 1 / 2 ≤ lam := by dsimp [lam]; linarith only [ht.2]
    have hlam_hi : lam ≤ 1 := by dsimp [lam]; linarith only [ht.1]
    have hlam_pos : 0 < lam := by linarith only [hlam_lo]
    have h1ml : 1 - lam = t / 2 := by dsimp [lam]; ring
    have hξt_norm : ‖ξf t‖ ≤ ‖ξ₁‖ := by
      dsimp [ξf]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) hlam_hi
    have hζt_norm : ‖ζf t‖ ≤ ‖ζ₂‖ := by
      dsimp [ζf]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) hlam_hi
    have hw1s_t : (w₁ - ξf t).im < 0 := by
      have h1 : (w₁ - ξf t).im ≤ w₁.im + ‖ξf t‖ := by
        simp only [Complex.sub_im]; linarith [neg_le_abs (ξf t).im, Complex.abs_im_le_norm (ξf t)]
      have h2 : ‖ξf t‖ < -w₁.im := by
        calc ‖ξf t‖ ≤ ‖ξ₁‖ := hξt_norm
          _ ≤ 2 * Real.exp (-domM α) * ‖w₁‖ := hξ1_le
          _ < (α / (4 * Real.pi)) * ‖w₁‖ := mul_lt_mul_of_pos_right h2e_lt_alpha hw1_pos
          _ ≤ -w₁.im := hw1_im_bnd
      linarith
    have hw2s_t : (w₂ - ζf t).im < 0 := by
      have h1 : (w₂ - ζf t).im ≤ w₂.im + ‖ζf t‖ := by
        simp only [Complex.sub_im]; linarith [neg_le_abs (ζf t).im, Complex.abs_im_le_norm (ζf t)]
      have h2 : ‖ζf t‖ < -w₂.im := by
        calc ‖ζf t‖ ≤ ‖ζ₂‖ := hζt_norm
          _ ≤ 2 * Real.exp (-domM α) * ‖w₂‖ := hζ2_le
          _ < (α / (4 * Real.pi)) * ‖w₂‖ := mul_lt_mul_of_pos_right h2e_lt_alpha hw2_pos
          _ ≤ -w₂.im := hw2_im_bnd
      linarith
    have haξ1 := im_neg_arg_neg hξ1
    have haζ2 := im_neg_arg_neg hζ2
    have hs1_rng : 0 < -ξ₁.arg + s₁ * (t / 2) * δ_rot ∧
        -ξ₁.arg + s₁ * (t / 2) * δ_rot < Real.pi := by
      have has2 := abs_le.mp h_sub2_arg
      have hlt2 : -(w₂ - ζ₂).arg < Real.pi - α / 3 := by
        linarith only [hw2_upper, has2.2, heM_tiny, hα0]
      have hδ_le_α : δ_rot ≤ α / 100 := by
        dsimp [δ_rot]; linarith only [heM_tiny, hα0]
      have htδ : (t / 2) * δ_rot ≤ α / 200 := by
        have hδ0 : 0 ≤ δ_rot := by dsimp [δ_rot]; positivity
        calc (t / 2) * δ_rot ≤ (1 / 2) * (α / 100) :=
              mul_le_mul (by linarith only [ht.2]) hδ_le_α hδ0 (by norm_num)
          _ = α / 200 := by ring
      dsimp [s₁]
      split_ifs with hlt hle
      · have hξ_lo : α / 5 < -ξ₁.arg := by linarith only [hU1_arg, hlt, hlt2, hα0]
        have h0_le : 0 ≤ (t / 2) * δ_rot := by
          have : 0 ≤ δ_rot := by dsimp [δ_rot]; positivity
          exact mul_nonneg (by linarith only [ht.1]) this
        exact ⟨by linarith only [hξ_lo, htδ, hα0], by linarith only [haξ1.1, h0_le]⟩
      · exact ⟨by linarith only [haξ1.2], by linarith only [haξ1.1]⟩
      · have hξ_hi : -ξ₁.arg < 7 * α / 8 :=
          by linarith only [hU1_arg, (hppp (p 1)).2, hle, (im_neg_arg_neg hw2_sub).2]
        have h0_le : 0 ≤ (t / 2) * δ_rot := by
          have : 0 ≤ δ_rot := by dsimp [δ_rot]; positivity
          exact mul_nonneg (by linarith only [ht.1]) this
        exact ⟨by linarith only [haξ1.2, h0_le], by linarith only [hξ_hi, htδ, hαh, hpi3]⟩
    have hs0_rng : 0 < -ζ₂.arg + s₀ * (t / 2) * δ_rot ∧
        -ζ₂.arg + s₀ * (t / 2) * δ_rot < Real.pi := by
      have has1 := abs_le.mp h_sub1_arg
      have hlt1 : -(w₁ - ξ₁).arg < Real.pi - α / 3 := by
        linarith only [hw1_upper, has1.2, heM_tiny, hα0]
      have hδ_le_α : δ_rot ≤ α / 100 := by
        dsimp [δ_rot]; linarith only [heM_tiny, hα0]
      have htδ : (t / 2) * δ_rot ≤ α / 200 := by
        have hδ0 : 0 ≤ δ_rot := by dsimp [δ_rot]; positivity
        calc (t / 2) * δ_rot ≤ (1 / 2) * (α / 100) :=
              mul_le_mul (by linarith only [ht.2]) hδ_le_α hδ0 (by norm_num)
          _ = α / 200 := by ring
      dsimp [s₀]
      split_ifs with hlt hle
      · have hζ_lo : α / 5 < -ζ₂.arg := by linarith only [hU0_arg, hlt, hlt1, hα0]
        have h0_le : 0 ≤ (t / 2) * δ_rot := by
          have : 0 ≤ δ_rot := by dsimp [δ_rot]; positivity
          exact mul_nonneg (by linarith only [ht.1]) this
        exact ⟨by linarith only [hζ_lo, htδ, hα0], by linarith only [haζ2.1, h0_le]⟩
      · exact ⟨by linarith only [haζ2.2], by linarith only [haζ2.1]⟩
      · have hζ_hi : -ζ₂.arg < 7 * α / 8 :=
          by linarith only [hU0_arg, (hppp (p 0)).2, hle, (im_neg_arg_neg hw1_sub).2]
        have h0_le : 0 ≤ (t / 2) * δ_rot := by
          have : 0 ≤ δ_rot := by dsimp [δ_rot]; positivity
          exact mul_nonneg (by linarith only [ht.1]) this
        exact ⟨by linarith only [haζ2.2, h0_le], by linarith only [hζ_hi, htδ, hαh, hpi3]⟩
    have hξt_rot := im_neg_mul_exp_arg hξ1 (θ := -s₁ * (t / 2) * δ_rot)
      (by linarith [hs1_rng.1]) (by linarith [hs1_rng.2])
    have hζt_rot := im_neg_mul_exp_arg hζ2 (θ := -s₀ * (t / 2) * δ_rot)
      (by linarith [hs0_rng.1]) (by linarith [hs0_rng.2])
    have hξt_im : (ξf t).im < 0 := by
      have heq : ξf t = (lam : ℂ) * (ξ₁ * Complex.exp (((-s₁ * (t / 2) * δ_rot : ℝ) : ℂ) *
          Complex.I)) := by dsimp [ξf, lam]; ring
      rw [heq, Complex.im_ofReal_mul]
      exact mul_neg_of_pos_of_neg hlam_pos hξt_rot.1
    have hζt_im : (ζf t).im < 0 := by
      have heq : ζf t = (lam : ℂ) * (ζ₂ * Complex.exp (((-s₀ * (t / 2) * δ_rot : ℝ) : ℂ) *
          Complex.I)) := by dsimp [ζf, lam]; ring
      rw [heq, Complex.im_ofReal_mul]
      exact mul_neg_of_pos_of_neg hlam_pos hζt_rot.1
    have hξt_arg : -(ξf t).arg = -ξ₁.arg + s₁ * (t / 2) * δ_rot := by
      have heq : ξf t = (lam : ℂ) * (ξ₁ * Complex.exp (((-s₁ * (t / 2) * δ_rot : ℝ) : ℂ) *
          Complex.I)) := by dsimp [ξf, lam]; ring
      rw [heq, Complex.arg_real_mul _ hlam_pos]
      linarith [hξt_rot.2]
    have hζt_arg : -(ζf t).arg = -ζ₂.arg + s₀ * (t / 2) * δ_rot := by
      have heq : ζf t = (lam : ℂ) * (ζ₂ * Complex.exp (((-s₀ * (t / 2) * δ_rot : ℝ) : ℂ) *
          Complex.I)) := by dsimp [ζf, lam]; ring
      rw [heq, Complex.arg_real_mul _ hlam_pos]
      linarith [hζt_rot.2]
    have hnorm0 : ‖(w₁ - ξf t) * ζf t‖ ≤ ‖(w₁ - ξ₁) * ζ₂‖ := by
      rw [norm_mul (w₁ - ξf t) (ζf t), norm_mul (w₁ - ξ₁) ζ₂]
      have h_a : ‖w₁ - ξf t‖ =
          ‖(w₁ - (lam : ℂ) * Complex.exp (((-s₁ * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) *
            ξ₁)‖ := by dsimp [ξf, lam]
      have h_lam_a : ‖(lam : ℂ) * (w₁ - (lam : ℂ) *
          Complex.exp (((-s₁ * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * ξ₁)‖ ≤ ‖w₁ - ξ₁‖ := by
        have hξ_1000 : ‖ξ₁‖ ≤ ‖w₁‖ / 1000 := by
          have hsc := mul_le_mul_of_nonneg_right
            (show 2 * Real.exp (-domM α) ≤ 1 / 1000 by linarith only [heM_tiny, hαh]) hw1_pos.le
          linarith only [hξ1_le, hsc]
        refine norm_lam_sub_rot_le hlam_lo hlam_hi hξ_1000 ?_
        have ht0 : 0 ≤ t / 2 := by linarith only [ht.1]
        have hδ0 : 0 ≤ δ_rot := by dsimp [δ_rot]; positivity
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht0, abs_of_nonneg hδ0]
        have h1 : |s₁| * (t / 2) ≤ t / 2 := mul_le_of_le_one_left ht0 hs1_bnd
        have h2 : (|s₁| * (t / 2)) * δ_rot ≤ (t / 2) * (1 / 100) :=
          mul_le_mul h1 hδ_rot_bnd hδ0 ht0
        rw [h1ml]; linarith only [h2]
      have h_lam_b : ‖ζf t‖ = lam * ‖ζ₂‖ := by
        dsimp [ζf, lam]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h_lam_b, ← mul_assoc, mul_comm ‖w₁ - ξf t‖ lam]
      rw [show (lam * ‖w₁ - ξf t‖) = ‖(lam : ℂ) * (w₁ - (lam : ℂ) *
          Complex.exp (((-s₁ * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * ξ₁)‖ by
        dsimp [ξf, lam]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]]
      exact mul_le_mul_of_nonneg_right h_lam_a (norm_nonneg _)
    have hnorm1 : ‖ξf t * (w₂ - ζf t)‖ ≤ ‖ξ₁ * (w₂ - ζ₂)‖ := by
      rw [norm_mul (ξf t) (w₂ - ζf t), norm_mul ξ₁ (w₂ - ζ₂)]
      have h_lam_b : ‖(lam : ℂ) * (w₂ - (lam : ℂ) *
          Complex.exp (((-s₀ * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * ζ₂)‖ ≤ ‖w₂ - ζ₂‖ := by
        have hζ_1000 : ‖ζ₂‖ ≤ ‖w₂‖ / 1000 := by
          have hsc := mul_le_mul_of_nonneg_right
            (show 2 * Real.exp (-domM α) ≤ 1 / 1000 by linarith only [heM_tiny, hαh]) hw2_pos.le
          linarith only [hζ2_le, hsc]
        refine norm_lam_sub_rot_le hlam_lo hlam_hi hζ_1000 ?_
        have ht0 : 0 ≤ t / 2 := by linarith only [ht.1]
        have hδ0 : 0 ≤ δ_rot := by dsimp [δ_rot]; positivity
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht0, abs_of_nonneg hδ0]
        have h1 : |s₀| * (t / 2) ≤ t / 2 := mul_le_of_le_one_left ht0 hs0_bnd
        have h2 : (|s₀| * (t / 2)) * δ_rot ≤ (t / 2) * (1 / 100) :=
          mul_le_mul h1 hδ_rot_bnd hδ0 ht0
        rw [h1ml]; linarith only [h2]
      have h_lam_a : ‖ξf t‖ = lam * ‖ξ₁‖ := by
        dsimp [ξf, lam]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [h_lam_a, mul_comm lam ‖ξ₁‖, mul_assoc]
      rw [show lam * ‖w₂ - ζf t‖ = ‖(lam : ℂ) * (w₂ - (lam : ℂ) *
          Complex.exp (((-s₀ * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * ζ₂)‖ by
        dsimp [ζf, lam]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]]
      exact mul_le_mul_of_nonneg_left h_lam_b (norm_nonneg _)
    have ht_exp_nonneg : 0 ≤ (t / 2) * Real.exp (-domM α) :=
      mul_nonneg (by linarith only [ht.1]) (Real.exp_pos (-domM α)).le
    have ht_exp_le : (t / 2) * Real.exp (-domM α) ≤ Real.exp (-domM α) / 2 := by
      have hsc := mul_le_mul_of_nonneg_right
        (show t / 2 ≤ 1 / 2 by linarith only [ht.2]) (Real.exp_pos (-domM α)).le
      linarith only [hsc]
    have hδ0 : 0 ≤ δ_rot := by dsimp [δ_rot]; positivity
    have ht_exp_nonneg : 0 ≤ (t / 2) * Real.exp (-domM α) :=
      mul_nonneg (by linarith only [ht.1]) (Real.exp_pos (-domM α)).le
    have ht_exp_le : (t / 2) * Real.exp (-domM α) ≤ Real.exp (-domM α) / 2 := by
      have hsc := mul_le_mul_of_nonneg_right
        (show t / 2 ≤ 1 / 2 by linarith only [ht.2]) (Real.exp_pos (-domM α)).le
      linarith only [hsc]
    have h_a1_err : |-(w₁ - ξf t).arg - (-(w₁ - ξ₁).arg)| ≤
        24 * (t / 2) * Real.exp (-domM α) :=
      domW_step1_sub_arg_diff hα0 hαh hw1_sub hξ1_le hs1_bnd ht hδ0 hδ_rot_bnd hw1_pos hw1s_t
    have h_a2_err : |-(w₂ - ζf t).arg - (-(w₂ - ζ₂).arg)| ≤
        24 * (t / 2) * Real.exp (-domM α) :=
      domW_step1_sub_arg_diff hα0 hαh hw2_sub hζ2_le hs0_bnd ht hδ0 hδ_rot_bnd hw2_pos hw2s_t
    have hsum0_bnd : 3 * α / 4 < (-(w₁ - ξf t).arg) + (-(ζf t).arg) ∧
        (-(w₁ - ξf t).arg) + (-(ζf t).arg) < Real.pi :=
      domW_step1_sum_bnd hα0 hαh hpi3 (hppp (p 0)).1 hp0_lt hU0_arg heM_tiny ht h_a1_err
        hζt_arg
    have hsum1_bnd : 3 * α / 4 < (-(ξf t).arg) + (-(w₂ - ζf t).arg) ∧
        (-(ξf t).arg) + (-(w₂ - ζf t).arg) < Real.pi := by
      rw [add_comm (-(ξf t).arg) (-(w₂ - ζf t).arg)]
      exact domW_step1_sum_bnd hα0 hαh hpi3 (hppp (p 1)).1 hp1_lt
        (by linarith only [hU1_arg]) heM_tiny ht h_a2_err hξt_arg
    have hU0_im : ((w₁ - ξf t) * ζf t).im < 0 := by
      have hp := (neg_mul_im_pos_iff_arg hw1s_t hζt_im).mpr hsum0_bnd.2
      linarith only [hp, Complex.neg_im ((w₁ - ξf t) * ζf t)]
    have hU1_im : (ξf t * (w₂ - ζf t)).im < 0 := by
      have hp := (neg_mul_im_pos_iff_arg hξt_im hw2s_t).mpr hsum1_bnd.2
      linarith only [hp, Complex.neg_im (ξf t * (w₂ - ζf t))]
    have hU0_rot : 0 < ((-((w₁ - ξf t) * ζf t)) *
        Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
      have hpos : 0 < (-((w₁ - ξf t) * ζf t)).im := by
        rw [Complex.neg_im]; exact neg_pos.mpr hU0_im
      rw [show (3 * α / 4 : ℂ) = ((3 * α / 4 : ℝ) : ℂ) by push_cast; ring]
      exact (neg_mul_rot_im_pos_iff_arg hw1s_t hζt_im (by linarith only [hα0])
        (by linarith only [hαh, hpi3]) hpos).mpr hsum0_bnd.1
    have hU1_rot : 0 < ((-(ξf t * (w₂ - ζf t))) *
        Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
      have hpos : 0 < (-(ξf t * (w₂ - ζf t))).im := by
        rw [Complex.neg_im]; exact neg_pos.mpr hU1_im
      rw [show (3 * α / 4 : ℂ) = ((3 * α / 4 : ℝ) : ℂ) by push_cast; ring]
      exact (neg_mul_rot_im_pos_iff_arg hξt_im hw2s_t (by linarith only [hα0])
        (by linarith only [hαh, hpi3]) hpos).mpr hsum1_bnd.1
    have hU0_arg_eq : (-((w₁ - ξf t) * ζf t)).arg =
        Real.pi - ((-(w₁ - ξf t).arg) + (-(ζf t).arg)) :=
      neg_mul_arg_eq_sub_sum hw1s_t hζt_im (by rw [Complex.neg_im]; exact neg_pos.mpr hU0_im)
    have hU1_arg_eq : (-(ξf t * (w₂ - ζf t))).arg =
        Real.pi - ((-(ξf t).arg) + (-(w₂ - ζf t).arg)) :=
      neg_mul_arg_eq_sub_sum hξt_im hw2s_t (by rw [Complex.neg_im]; exact neg_pos.mpr hU1_im)
    exact ⟨hw1s_t, hζt_im, hξt_im, hw2s_t, hU0_im, hU0_rot, hU1_im, hU1_rot,
      hnorm0, hnorm1, hU0_arg_eq, hU1_arg_eq, h_a1_err, h_a2_err, hξt_arg, hζt_arg⟩

private lemma joinedIn_domW_step1 {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (p : Equiv.Perm (Fin 3)) (hp2 : p 2 = 2) {Z : Fin 3 → ℂ} (hZ : Z ∈ domW α θc)
    {w₁ w₂ ξ₁ ζ₂ : ℂ} (hw1 : w₁.im < 0) (hw2 : w₂.im < 0)
    (hξ1 : ξ₁.im < 0) (hζ2 : ζ₂.im < 0)
    (hw1_sub : (w₁ - ξ₁).im < 0) (hw2_sub : (w₂ - ζ₂).im < 0)
    (hξ1_le : ‖ξ₁‖ ≤ 2 * Real.exp (-domM α) * ‖w₁‖)
    (hζ2_le : ‖ζ₂‖ ≤ 2 * Real.exp (-domM α) * ‖w₂‖)
    (hw1_arg_lo : α / 8 ≤ -w₁.arg) (hw1_arg_hi : -w₁.arg ≤ Real.pi - α / 8)
    (hw2_arg_lo : α / 8 ≤ -w₂.arg) (hw2_arg_hi : -w₂.arg ≤ Real.pi - α / 8)
    (h0 : invExpMap3 Z (p 0) = (w₁ - ξ₁) * ζ₂)
    (h1 : invExpMap3 Z (p 1) = ξ₁ * (w₂ - ζ₂))
    (h2 : invExpMap3 Z 2 = w₁ * w₂)
    (hZ_eq : Z = map11DToZ p (w₁ - ξ₁) ζ₂ ξ₁ (w₂ - ζ₂)) :
    ∃ ξ₁_half ζ₂_half : ℂ,
      JoinedIn (domW α θc ∩ domZ) Z
        (map11DToZ p (w₁ - ξ₁_half) ζ₂_half ξ₁_half (w₂ - ζ₂_half)) ∧
      ‖ξ₁_half‖ = ‖ξ₁‖ / 2 ∧ ‖ζ₂_half‖ = ‖ζ₂‖ / 2 ∧
      ξ₁_half.im < 0 ∧ ζ₂_half.im < 0 ∧
      (w₁ - ξ₁_half).im < 0 ∧ (w₂ - ζ₂_half).im < 0 ∧
      ((w₁ - ξ₁_half) * ζ₂_half).im < 0 ∧
      0 < ((-((w₁ - ξ₁_half) * ζ₂_half)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im ∧
      (ξ₁_half * (w₂ - ζ₂_half)).im < 0 ∧
      0 < ((-(ξ₁_half * (w₂ - ζ₂_half))) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im ∧
      (if (Z (p 0)).im < α / 8 then
          (Z (p 0)).im + 20 * Real.exp (-domM α) ≤ (-((w₁ - ξ₁_half) * ζ₂_half)).arg ∧
          (-((w₁ - ξ₁_half) * ζ₂_half)).arg < Real.pi - 3 * α / 4 - α / 8
        else if (Z (p 0)).im ≤ Real.pi - 7 * α / 8 then
          α / 16 < (-((w₁ - ξ₁_half) * ζ₂_half)).arg ∧
          (-((w₁ - ξ₁_half) * ζ₂_half)).arg < Real.pi - 3 * α / 4 - α / 16
        else
          α / 8 < (-((w₁ - ξ₁_half) * ζ₂_half)).arg ∧
          (-((w₁ - ξ₁_half) * ζ₂_half)).arg ≤ (Z (p 0)).im - 20 * Real.exp (-domM α)) ∧
      (if (Z (p 1)).im < α / 8 then
          (Z (p 1)).im + 20 * Real.exp (-domM α) ≤ (-(ξ₁_half * (w₂ - ζ₂_half))).arg ∧
          (-(ξ₁_half * (w₂ - ζ₂_half))).arg < Real.pi - 3 * α / 4 - α / 8
        else if (Z (p 1)).im ≤ Real.pi - 7 * α / 8 then
          α / 16 < (-(ξ₁_half * (w₂ - ζ₂_half))).arg ∧
          (-(ξ₁_half * (w₂ - ζ₂_half))).arg < Real.pi - 3 * α / 4 - α / 16
        else
          α / 8 < (-(ξ₁_half * (w₂ - ζ₂_half))).arg ∧
          (-(ξ₁_half * (w₂ - ζ₂_half))).arg ≤ (Z (p 1)).im - 20 * Real.exp (-domM α)) := by
  let δ_rot : ℝ := 64 * Real.exp (-domM α)
  let s₀ : ℝ := if (Z (p 0)).im < α / 8 then -1
    else if (Z (p 0)).im ≤ Real.pi - 7 * α / 8 then 0 else 1
  let s₁ : ℝ := if (Z (p 1)).im < α / 8 then -1
    else if (Z (p 1)).im ≤ Real.pi - 7 * α / 8 then 0 else 1
  let ξ₁_half : ℂ := ((1 / 2 : ℝ) : ℂ) *
    Complex.exp (((-s₁ * (1 / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * ξ₁
  let ζ₂_half : ℂ := ((1 / 2 : ℝ) : ℂ) *
    Complex.exp (((-s₀ * (1 / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * ζ₂
  let ξf : ℝ → ℂ := fun t =>
    ((1 - t / 2 : ℝ) : ℂ) *
      Complex.exp (((-s₁ * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * ξ₁
  let ζf : ℝ → ℂ := fun t =>
    ((1 - t / 2 : ℝ) : ℂ) *
      Complex.exp (((-s₀ * (t / 2) * δ_rot : ℝ) : ℂ) * Complex.I) * ζ₂
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hppp : Z ∈ TubeDomain pppStripBase3 := domW_subset_pppStripBase3 hα0 Z hZ
  have heM : Real.exp (-domM α) ≤ α ^ 3 / 1000000000 := exp_neg_domM_le hα0 hαh
  have ha3 : α ^ 3 ≤ α := by nlinarith [sq_nonneg α]
  have heM_tiny : Real.exp (-domM α) ≤ α / 1000000000 := le_trans heM (by linarith)
  have hsetup := domW_inv11D_setup hα0 p hp2 hZ h0 h1
    (by simpa only [sub_add_cancel, add_sub_cancel] using h2)
  have hW_im : ∀ k : Fin 3, (invExpMap3 Z k).im < 0 := im_neg_iff_exp_arg hppp
  have hU0_arg : (-(w₁ - ξ₁).arg) + (-ζ₂.arg) = Real.pi - (Z (p 0)).im := by
    have hpos : 0 < (-((w₁ - ξ₁) * ζ₂)).im := by rw [← h0]; exact neg_pos.mpr (hW_im (p 0))
    have hinv0 := neg_invExpMap3_eq_exp_sub_pi hppp (p 0)
    rw [h0, im_neg_mul_arg hw1_sub hζ2 hpos] at hinv0
    linarith only [hinv0]
  have hU1_arg : (-ξ₁.arg) + (-(w₂ - ζ₂).arg) = Real.pi - (Z (p 1)).im := by
    have hpos : 0 < (-(ξ₁ * (w₂ - ζ₂))).im := by rw [← h1]; exact neg_pos.mpr (hW_im (p 1))
    have hinv1 := neg_invExpMap3_eq_exp_sub_pi hppp (p 1)
    rw [h1, im_neg_mul_arg hξ1 hw2_sub hpos] at hinv1
    linarith only [hinv1]
  have h_all := joinedIn_domW_step1_all hα0 hαh p hp2 hZ hw1 hw2 hξ1 hζ2 hw1_sub hw2_sub
    hξ1_le hζ2_le hw1_arg_lo hw1_arg_hi hw2_arg_lo hw2_arg_hi h0 h1 h2
  have hw12_θ : (-(w₁ * w₂)).arg ∈ Ioo (α / 3) (Real.pi - 3 * α / 4) ∧
      |(-(w₁ * w₂)).arg - θc| < α / 16 := by
    have ha := hsetup.2.2.2.1
    have hb := hsetup.2.2.2.2.1
    rw [sub_add_cancel, add_sub_cancel] at ha hb
    exact ⟨ha, hb⟩
  have hre_init : max (Real.log ‖(w₁ - ξ₁) * ζ₂‖) (Real.log ‖ξ₁ * (w₂ - ζ₂)‖) + domM α <
      Real.log ‖w₁ * w₂‖ := by
    have hc := hsetup.2.2.1
    rw [sub_add_cancel, add_sub_cancel] at hc
    exact hc
  let g : ℝ → Fin 3 → ℂ := fun t k =>
    (![(w₁ - ξf t) * ζf t, ξf t * (w₂ - ζf t),
      ((w₁ - ξf t) + ξf t) * (ζf t + (w₂ - ζf t))] : Fin 3 → ℂ) (p⁻¹ k)
  have hg_cont : Continuous g := by
    have hξf_c : Continuous ξf :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const 2))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_id.div_const 2)).mul continuous_const)).mul
          continuous_const))).mul continuous_const
    have hζf_c : Continuous ζf :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.div_const 2))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_id.div_const 2)).mul continuous_const)).mul
          continuous_const))).mul continuous_const
    have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by fin_cases j <;> simp
    refine continuous_pi fun k => ?_
    change Continuous fun t => (![(w₁ - ξf t) * ζf t, ξf t * (w₂ - ζf t),
      ((w₁ - ξf t) + ξf t) * (ζf t + (w₂ - ζf t))] : Fin 3 → ℂ) (p⁻¹ k)
    rcases hfin (p⁻¹ k) with h | h | h <;> rw [h] <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · exact (continuous_const.sub hξf_c).mul hζf_c
    · exact hξf_c.mul (continuous_const.sub hζf_c)
    · exact ((continuous_const.sub hξf_c).add hξf_c).mul (hζf_c.add (continuous_const.sub hζf_c))
  have hg_cut : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ invariantCutDomain3 := by
    intro t ht k
    have hp := h_all t ht
    have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by fin_cases j <;> simp
    have him : (g t k).im < 0 := by
      change ((![(w₁ - ξf t) * ζf t, ξf t * (w₂ - ζf t),
        ((w₁ - ξf t) + ξf t) * (ζf t + (w₂ - ζf t))] : Fin 3 → ℂ) (p⁻¹ k)).im < 0
      rcases hfin (p⁻¹ k) with h | h | h <;> rw [h] <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
      · exact hp.2.2.2.2.1
      · exact hp.2.2.2.2.2.2.1
      · rw [sub_add_cancel, add_sub_cancel, ← h2]; exact hW_im 2
    intro hray; linarith [hray.1]
  have hγ_cont : Continuous (fun t : unitInterval => map11DToZ p
      (w₁ - ξf (t : ℝ)) (ζf (t : ℝ)) (ξf (t : ℝ)) (w₂ - ζf (t : ℝ))) :=
    continuousOn_invLogMap3.comp_continuous (hg_cont.comp continuous_subtype_val)
      (fun t => hg_cut t t.2)
  have hp1 := h_all 1 ⟨zero_le_one, le_rfl⟩
  have hξ_eq : ξf 1 = ξ₁_half := by dsimp [ξf, ξ₁_half]; norm_num
  have hζ_eq : ζf 1 = ζ₂_half := by dsimp [ζf, ζ₂_half]; norm_num
  have hξ_0 : ξf 0 = ξ₁ := by dsimp [ξf]; simp
  have hζ_0 : ζf 0 = ζ₂ := by dsimp [ζf]; simp
  refine ⟨ξ₁_half, ζ₂_half, ⟨⟨⟨fun t => map11DToZ p (w₁ - ξf (t : ℝ)) (ζf (t : ℝ))
      (ξf (t : ℝ)) (w₂ - ζf (t : ℝ)), hγ_cont⟩, ?_, ?_⟩, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hξ_0, hζ_0, ← hZ_eq]
  · simp [hξ_eq, hζ_eq]
  · intro t
    have hp := h_all (t : ℝ) t.2
    exact map11DToZ_mem hα0 hαh p hp2 (W_2 := w₁ * w₂) (by rw [← h2]; exact hW_im 2)
      hw12_θ (U0_init := (w₁ - ξ₁) * ζ₂) (U1_init := ξ₁ * (w₂ - ζ₂)) hre_init
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
      (by rw [sub_add_cancel, add_sub_cancel]) hp.2.2.2.2.1 hp.2.2.2.2.2.1
      hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1
  · dsimp [ξ₁_half]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      Complex.norm_exp_ofReal_mul_I, mul_one]; ring
  · dsimp [ζ₂_half]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      Complex.norm_exp_ofReal_mul_I, mul_one]; ring
  · rw [← hξ_eq]; exact hp1.2.2.1
  · rw [← hζ_eq]; exact hp1.2.1
  · rw [← hξ_eq]; exact hp1.1
  · rw [← hζ_eq]; exact hp1.2.2.2.1
  · rw [← hξ_eq, ← hζ_eq]; exact hp1.2.2.2.2.1
  · rw [← hξ_eq, ← hζ_eq]; exact hp1.2.2.2.2.2.1
  · rw [← hξ_eq, ← hζ_eq]; exact hp1.2.2.2.2.2.2.1
  · rw [← hξ_eq, ← hζ_eq]; exact hp1.2.2.2.2.2.2.2.1
  · rw [← hξ_eq, ← hζ_eq]
    have ha1_raw : |-(w₁ - ξf 1).arg - (-(w₁ - ξ₁).arg)| ≤ 12 * Real.exp (-domM α) := by
      have h24 : 24 * ((1 : ℝ) / 2) * Real.exp (-domM α) = 12 * Real.exp (-domM α) := by ring
      have h_le : |-(w₁ - ξf 1).arg - (-(w₁ - ξ₁).arg)| ≤
          24 * ((1 : ℝ) / 2) * Real.exp (-domM α) := hp1.2.2.2.2.2.2.2.2.2.2.2.2.1
      linarith only [h_le, h24]
    have ha1 := abs_le.mp ha1_raw
    have hU0_eq : (-((w₁ - ξf 1) * ζf 1)).arg =
        Real.pi - ((-(w₁ - ξf 1).arg) + (-ζ₂.arg + s₀ * (1 / 2) * δ_rot)) := by
      have heq1 : (-((w₁ - ξf 1) * ζf 1)).arg =
          Real.pi - ((-(w₁ - ξf 1).arg) + (-(ζf 1).arg)) := hp1.2.2.2.2.2.2.2.2.2.2.1
      have heq2 : -(ζf 1).arg = -ζ₂.arg + s₀ * (1 / 2) * δ_rot :=
        hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [heq1, heq2]
    rw [hU0_eq]
    by_cases hlt : (Z (p 0)).im < α / 8
    · rw [ite_eq_left hlt]
      have hs0v : s₀ = -1 := ite_eq_left hlt
      rw [hs0v]
      dsimp [δ_rot]
      rw [show (-1 : ℝ) * (1 / 2) * (64 * Real.exp (-domM α)) = -32 * Real.exp (-domM α) by ring]
      exact ⟨by linarith only [ha1.2, hU0_arg],
        by linarith only [ha1.1, hU0_arg, hlt, heM_tiny, hα0, hαh, hpi3]⟩
    · rw [ite_eq_right hlt]
      by_cases hle : (Z (p 0)).im ≤ Real.pi - 7 * α / 8
      · rw [ite_eq_left hle]
        have hs0v : s₀ = 0 := by dsimp [s₀]; rw [ite_eq_right hlt, ite_eq_left hle]
        rw [hs0v]
        dsimp [δ_rot]
        rw [show (0 : ℝ) * (1 / 2) * (64 * Real.exp (-domM α)) = 0 by ring]
        exact ⟨by linarith only [ha1.2, hU0_arg, hlt, heM_tiny, hα0],
          by linarith only [ha1.1, hU0_arg, hle, heM_tiny, hα0]⟩
      · rw [ite_eq_right hle]
        have hs0v : s₀ = 1 := by dsimp [s₀]; rw [ite_eq_right hlt, ite_eq_right hle]
        rw [hs0v]
        dsimp [δ_rot]
        rw [show (1 : ℝ) * (1 / 2) * (64 * Real.exp (-domM α)) = 32 * Real.exp (-domM α) by ring]
        exact ⟨by linarith only [ha1.2, hU0_arg, hle, heM_tiny, hα0, hαh, hpi3],
          by linarith only [ha1.1, hU0_arg]⟩
  · rw [← hξ_eq, ← hζ_eq]
    have ha2_raw : |-(w₂ - ζf 1).arg - (-(w₂ - ζ₂).arg)| ≤ 12 * Real.exp (-domM α) := by
      have h24 : 24 * ((1 : ℝ) / 2) * Real.exp (-domM α) = 12 * Real.exp (-domM α) := by ring
      have h_le : |-(w₂ - ζf 1).arg - (-(w₂ - ζ₂).arg)| ≤
          24 * ((1 : ℝ) / 2) * Real.exp (-domM α) := hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      linarith only [h_le, h24]
    have ha2 := abs_le.mp ha2_raw
    have hU1_eq : (-(ξf 1 * (w₂ - ζf 1))).arg =
        Real.pi - ((-ξ₁.arg + s₁ * (1 / 2) * δ_rot) + (-(w₂ - ζf 1).arg)) := by
      have heq1 : (-(ξf 1 * (w₂ - ζf 1))).arg =
          Real.pi - ((-(ξf 1).arg) + (-(w₂ - ζf 1).arg)) := hp1.2.2.2.2.2.2.2.2.2.2.2.1
      have heq2 : -(ξf 1).arg = -ξ₁.arg + s₁ * (1 / 2) * δ_rot :=
        hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [heq1, heq2]
    rw [hU1_eq]
    by_cases hlt : (Z (p 1)).im < α / 8
    · rw [ite_eq_left hlt]
      have hs1v : s₁ = -1 := ite_eq_left hlt
      rw [hs1v]
      dsimp [δ_rot]
      rw [show (-1 : ℝ) * (1 / 2) * (64 * Real.exp (-domM α)) = -32 * Real.exp (-domM α) by ring]
      exact ⟨by linarith only [ha2.2, hU1_arg],
        by linarith only [ha2.1, hU1_arg, hlt, heM_tiny, hα0, hαh, hpi3]⟩
    · rw [ite_eq_right hlt]
      by_cases hle : (Z (p 1)).im ≤ Real.pi - 7 * α / 8
      · rw [ite_eq_left hle]
        have hs1v : s₁ = 0 := by dsimp [s₁]; rw [ite_eq_right hlt, ite_eq_left hle]
        rw [hs1v]
        dsimp [δ_rot]
        rw [show (0 : ℝ) * (1 / 2) * (64 * Real.exp (-domM α)) = 0 by ring]
        exact ⟨by linarith only [ha2.2, hU1_arg, hlt, heM_tiny, hα0],
          by linarith only [ha2.1, hU1_arg, hle, heM_tiny, hα0]⟩
      · rw [ite_eq_right hle]
        have hs1v : s₁ = 1 := by dsimp [s₁]; rw [ite_eq_right hlt, ite_eq_right hle]
        rw [hs1v]
        dsimp [δ_rot]
        rw [show (1 : ℝ) * (1 / 2) * (64 * Real.exp (-domM α)) = 32 * Real.exp (-domM α) by ring]
        exact ⟨by linarith only [ha2.2, hU1_arg, hle, heM_tiny, hα0, hαh, hpi3],
          by linarith only [ha2.1, hU1_arg]⟩

private lemma star_arg_bounds {w ζ : ℂ} {α r_s : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hr : 0 < r_s) (hw_lo : α / 8 ≤ -w.arg) (hw_hi : -w.arg ≤ Real.pi - α / 8)
    (h_sub : (w - ζ).im < 0) (h_arg_diff : |-(w - ζ).arg - (-w.arg)| ≤ α / 32) :
    let η : ℝ := Real.pi - (-w.arg) - α / 16
    let z_s : ℂ := (r_s : ℂ) * Complex.exp (((-η : ℝ) : ℂ) * Complex.I)
    z_s.im < 0 ∧ ‖z_s‖ = r_s ∧
    ((w - ζ) * z_s).im < 0 ∧
    0 < ((-((w - ζ) * z_s)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im ∧
    (∀ z_other : ℂ, z_other.im < 0 → |-(w - z_other).arg - (-w.arg)| ≤ α / 32 →
      Real.pi - ((-(z_s.arg)) + (-(w - z_other).arg)) ∈
        Ioo (α / 64) (7 * α / 64)) := by
  intro η z_s
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hη_mem : η ∈ Ioo 0 Real.pi := by dsimp [η]; exact ⟨by linarith, by linarith⟩
  have hz_im : z_s.im < 0 := by
    dsimp [z_s]
    rw [Complex.im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg]
    have hs := Real.sin_pos_of_pos_of_lt_pi hη_mem.1 hη_mem.2
    nlinarith
  have hz_norm : ‖z_s‖ = r_s := by
    dsimp [z_s]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_arg : -z_s.arg = η := by
    dsimp [z_s]
    rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).mpr]
    · ring
    · exact ⟨by linarith [hη_mem.2], by linarith [hη_mem.1]⟩
  have has := abs_le.mp h_arg_diff
  have hsum_mem : (-z_s.arg) + (-(w - ζ).arg) ∈ Ioo (3 * α / 4) Real.pi := by
    rw [hz_arg]; dsimp [η]; constructor <;> linarith
  have hprod_im : ((w - ζ) * z_s).im < 0 := by
    have hp := (neg_mul_im_pos_iff_arg h_sub hz_im).mpr
      (by rw [add_comm]; exact hsum_mem.2)
    linarith [Complex.neg_im ((w - ζ) * z_s)]
  have hprod_rot : 0 < ((-((w - ζ) * z_s)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
    rw [mul_comm (w - ζ) z_s, show (3 * α / 4 : ℂ) = ((3 * α / 4 : ℝ) : ℂ) by push_cast; ring]
    exact (neg_mul_rot_im_pos_iff_arg hz_im h_sub (by linarith) (by linarith)
      (by rw [mul_comm]; exact neg_pos.mpr hprod_im)).mpr hsum_mem.1
  refine ⟨hz_im, hz_norm, hprod_im, hprod_rot, fun z_other _ hdiff => ?_⟩
  have ha := abs_le.mp hdiff
  rw [hz_arg]; dsimp [η]
  exact ⟨by linarith only [hα0, ha.2], by linarith only [hα0, ha.1]⟩

private lemma joinedIn_domW_step23 {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (p : Equiv.Perm (Fin 3)) (hp2 : p 2 = 2) {Z : Fin 3 → ℂ} (hZ : Z ∈ domW α θc)
    {w₁ w₂ ξ₁ ζ₂ : ℂ} (hw1 : w₁.im < 0) (hw2 : w₂.im < 0)
    (hξ1 : ξ₁.im < 0) (hζ2 : ζ₂.im < 0)
    (hw1_sub : (w₁ - ξ₁).im < 0) (hw2_sub : (w₂ - ζ₂).im < 0)
    (hξ1_le : ‖ξ₁‖ ≤ 2 * Real.exp (-domM α) * ‖w₁‖)
    (hζ2_le : ‖ζ₂‖ ≤ 2 * Real.exp (-domM α) * ‖w₂‖)
    (hw1_arg_lo : α / 8 ≤ -w₁.arg) (hw1_arg_hi : -w₁.arg ≤ Real.pi - α / 8)
    (hw2_arg_lo : α / 8 ≤ -w₂.arg) (hw2_arg_hi : -w₂.arg ≤ Real.pi - α / 8)
    (h0 : invExpMap3 Z (p 0) = (w₁ - ξ₁) * ζ₂)
    (h1 : invExpMap3 Z (p 1) = ξ₁ * (w₂ - ζ₂))
    (h2 : invExpMap3 Z 2 = w₁ * w₂)
    (hZ_eq : Z = map11DToZ p (w₁ - ξ₁) ζ₂ ξ₁ (w₂ - ζ₂)) :
    let r₁ : ℝ := min (‖ξ₁‖ / 4) ((Real.exp (-domM α) / 2) * ‖w₁‖)
    let r₂ : ℝ := min (‖ζ₂‖ / 4) ((Real.exp (-domM α) / 2) * ‖w₂‖)
    let η₁ : ℝ := Real.pi - (-w₂.arg) - α / 16
    let η₂ : ℝ := Real.pi - (-w₁.arg) - α / 16
    let ξ₁_s : ℂ := (r₁ : ℂ) * Complex.exp (((-η₁ : ℝ) : ℂ) * Complex.I)
    let ζ₂_s : ℂ := (r₂ : ℂ) * Complex.exp (((-η₂ : ℝ) : ℂ) * Complex.I)
    JoinedIn (domW α θc ∩ domZ) Z
      (map11DToZ p (w₁ - ξ₁_s) ζ₂_s ξ₁_s (w₂ - ζ₂_s)) := by
  intro r₁ r₂ η₁ η₂ ξ₁_s ζ₂_s
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hppp : Z ∈ TubeDomain pppStripBase3 := domW_subset_pppStripBase3 hα0 Z hZ
  have hW_im : ∀ k : Fin 3, (invExpMap3 Z k).im < 0 := im_neg_iff_exp_arg hppp
  have hsetup := domW_inv11D_setup hα0 p hp2 hZ h0 h1
    (by simpa only [sub_add_cancel, add_sub_cancel] using h2)
  have heM : Real.exp (-domM α) ≤ α ^ 3 / 1000000000 := exp_neg_domM_le hα0 hαh
  have ha3 : α ^ 3 ≤ α := by
    have ha2 : α ^ 2 ≤ 1 := by nlinarith only [hα0, hαh]
    nlinarith only [ha2, hα0]
  have heM_tiny : Real.exp (-domM α) ≤ α / 1000000000 := by linarith only [heM, ha3]
  have hw1_pos : 0 < ‖w₁‖ :=
    norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw1; linarith only [hw1])
  have hw2_pos : 0 < ‖w₂‖ :=
    norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw2; linarith only [hw2])
  have hξ1_pos : 0 < ‖ξ₁‖ :=
    norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hξ1; linarith only [hξ1])
  have hζ2_pos : 0 < ‖ζ₂‖ :=
    norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hζ2; linarith only [hζ2])
  have hexp_pos : 0 < Real.exp (-domM α) / 2 := div_pos (Real.exp_pos _) (by norm_num)
  have hr1_pos : 0 < r₁ := lt_min (div_pos hξ1_pos (by norm_num)) (mul_pos hexp_pos hw1_pos)
  have hr2_pos : 0 < r₂ := lt_min (div_pos hζ2_pos (by norm_num)) (mul_pos hexp_pos hw2_pos)
  have hr1_le_ξ : r₁ ≤ ‖ξ₁‖ / 4 := min_le_left _ _
  have hr2_le_ζ : r₂ ≤ ‖ζ₂‖ / 4 := min_le_left _ _
  have hr1_le_w : r₁ ≤ 2 * Real.exp (-domM α) * ‖w₁‖ :=
    le_trans (min_le_right _ _)
      (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_pos (-domM α)]) hw1_pos.le)
  have hr2_le_w : r₂ ≤ 2 * Real.exp (-domM α) * ‖w₂‖ :=
    le_trans (min_le_right _ _)
      (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_pos (-domM α)]) hw2_pos.le)
  obtain ⟨ξ₁_half, ζ₂_half, hstep1_j, hξ_half_norm, hζ_half_norm, hξ_half_im, hζ_half_im,
    hw1_half_im, hw2_half_im, hU0_half_im, hU0_half_rot, hU1_half_im, hU1_half_rot,
    h0_bnd, _h1_bnd⟩ := joinedIn_domW_step1 hα0 hαh p hp2 hZ hw1 hw2 hξ1 hζ2
    hw1_sub hw2_sub hξ1_le hζ2_le hw1_arg_lo hw1_arg_hi hw2_arg_lo hw2_arg_hi h0 h1 h2 hZ_eq
  have hw1_im_bnd : (α / (4 * Real.pi)) * ‖w₁‖ ≤ -w₁.im := by
    have hsin : Real.sin (α / 8) ≤ Real.sin (-w₁.arg) := by
      rcases le_total (-w₁.arg) (Real.pi / 2) with hl | hr
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [hα0, hpi3]) hl hw1_arg_lo
      · rw [← Real.sin_pi_sub (-w₁.arg)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [hα0, hpi3]) (by linarith only [hr]) (by linarith only [hw1_arg_hi])
    have hm := Real.mul_le_sin (by linarith only [hα0] : 0 ≤ α / 8) (by linarith only [hαh, hpi3])
    have hsin_eq : -w₁.im = ‖w₁‖ * Real.sin (-w₁.arg) := by
      rw [im_neg_sin_arg_bounds hw1, mul_div_cancel₀ _ hw1_pos.ne']
    rw [hsin_eq, mul_comm ‖w₁‖]
    have h_div : α / (4 * Real.pi) ≤ Real.sin (-w₁.arg) := by
      linarith only [hm, hsin, show 2 / Real.pi * (α / 8) = α / (4 * Real.pi) by ring]
    exact mul_le_mul_of_nonneg_right h_div hw1_pos.le
  have hw2_im_bnd : (α / (4 * Real.pi)) * ‖w₂‖ ≤ -w₂.im := by
    have hsin : Real.sin (α / 8) ≤ Real.sin (-w₂.arg) := by
      rcases le_total (-w₂.arg) (Real.pi / 2) with hl | hr
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [hα0, hpi3]) hl hw2_arg_lo
      · rw [← Real.sin_pi_sub (-w₂.arg)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith only [hα0, hpi3]) (by linarith only [hr]) (by linarith only [hw2_arg_hi])
    have hm := Real.mul_le_sin (by linarith only [hα0] : 0 ≤ α / 8) (by linarith only [hαh, hpi3])
    have hsin_eq : -w₂.im = ‖w₂‖ * Real.sin (-w₂.arg) := by
      rw [im_neg_sin_arg_bounds hw2, mul_div_cancel₀ _ hw2_pos.ne']
    rw [hsin_eq, mul_comm ‖w₂‖]
    have h_div : α / (4 * Real.pi) ≤ Real.sin (-w₂.arg) := by
      linarith only [hm, hsin, show 2 / Real.pi * (α / 8) = α / (4 * Real.pi) by ring]
    exact mul_le_mul_of_nonneg_right h_div hw2_pos.le
  have h2e_lt_alpha : 2 * Real.exp (-domM α) < α / (4 * Real.pi) := by
    have hpi100 : α / 1000000000 < α / (8 * Real.pi) :=
      div_lt_div_of_pos_left hα0 (by positivity) (by linarith only [hpi4])
    have hpi_pos8 : 0 < α / (8 * Real.pi) := by positivity
    linarith only [heM_tiny, hpi100, hpi_pos8,
      show α / (4 * Real.pi) = 2 * (α / (8 * Real.pi)) by ring]
  have hsub_arg_bnd : ∀ {w u : ℂ}, w.im < 0 → 0 < ‖w‖ →
      (α / (4 * Real.pi)) * ‖w‖ ≤ -w.im → ‖u‖ ≤ 2 * Real.exp (-domM α) * ‖w‖ →
      (w - u).im < 0 ∧ |-(w - u).arg - (-w.arg)| ≤ 6 * Real.exp (-domM α) := by
    intro w u hw hw_pos hw_imb hu_le
    have hw_sub : (w - u).im < 0 := by
      have h1 : (w - u).im ≤ w.im + ‖u‖ := by
        simp only [Complex.sub_im]
        linarith only [neg_le_abs u.im, Complex.abs_im_le_norm u]
      have h2 : ‖u‖ < -w.im :=
        lt_of_le_of_lt hu_le (lt_of_lt_of_le (mul_lt_mul_of_pos_right h2e_lt_alpha hw_pos) hw_imb)
      linarith only [h1, h2]
    have hdiv : ‖(w - u) / w - 1‖ ≤ 2 * Real.exp (-domM α) := by
      have : (w - u) / w - 1 = -(u / w) := by field_simp [norm_pos_iff.mp hw_pos]; ring
      rw [this, norm_neg, norm_div, div_le_iff₀ hw_pos]; exact hu_le
    exact ⟨hw_sub, by
      have hb := neg_arg_sub_abs_le_of_norm_div_sub_one_le hw hw_sub
        (mul_nonneg zero_le_two (Real.exp_pos _).le) (by linarith only [heM_tiny, hαh]) hdiv
      linarith only [hb]⟩
  have hstar1 := star_arg_bounds hα0 hαh hr1_pos hw2_arg_lo hw2_arg_hi hw2_half_im
    (by
      have hb := (hsub_arg_bnd hw2 hw2_pos hw2_im_bnd
        (by rw [hζ_half_norm]; linarith only [hζ2_le, norm_nonneg ζ₂])).2
      linarith only [hb, heM_tiny, hα0])
  have hstar2 := star_arg_bounds hα0 hαh hr2_pos hw1_arg_lo hw1_arg_hi hw1_half_im
    (by
      have hb := (hsub_arg_bnd hw1 hw1_pos hw1_im_bnd
        (by rw [hξ_half_norm]; linarith only [hξ1_le, norm_nonneg ξ₁])).2
      linarith only [hb, heM_tiny, hα0])
  have hξs_im : ξ₁_s.im < 0 := hstar1.1
  have hζs_im : ζ₂_s.im < 0 := hstar2.1
  have hξs_norm : ‖ξ₁_s‖ = r₁ := hstar1.2.1
  have hζs_norm : ‖ζ₂_s‖ = r₂ := hstar2.2.1
  have hw1_s_sub := hsub_arg_bnd hw1 hw1_pos hw1_im_bnd (by rw [hξs_norm]; exact hr1_le_w)
  have hw2_s_sub := hsub_arg_bnd hw2 hw2_pos hw2_im_bnd (by rw [hζs_norm]; exact hr2_le_w)
  have hw1s_im : (w₁ - ξ₁_s).im < 0 := hw1_s_sub.1
  have hw2s_im : (w₂ - ζ₂_s).im < 0 := hw2_s_sub.1
  have hstar1_s := star_arg_bounds hα0 hαh hr1_pos hw2_arg_lo hw2_arg_hi hw2s_im
    (by linarith only [hw2_s_sub.2, heM_tiny, hα0])
  have hstar2_s := star_arg_bounds hα0 hαh hr2_pos hw1_arg_lo hw1_arg_hi hw1s_im
    (by linarith only [hw1_s_sub.2, heM_tiny, hα0])
  have hU0_s_half_im_rot : ((w₁ - ξ₁_s) * ζ₂_half).im < 0 ∧
      0 < ((-((w₁ - ξ₁_s) * ζ₂_half)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
    have hp0_lt : (Z (p 0)).im < Real.pi - 3 * α / 4 := by
      have hne : p 0 ≠ 2 := fun h => by
        have h02 : (0 : ℕ) = 2 := congrArg Fin.val (p.injective (h.trans hp2.symm))
        omega
      rcases fin3_ne_two_eq hne with h | h <;> rw [h]
      · exact hZ.1.2
      · exact hZ.2.1.2
    have hw1_half_sub := hsub_arg_bnd hw1 hw1_pos hw1_im_bnd
      (by rw [hξ_half_norm]; linarith only [hξ1_le, norm_nonneg ξ₁])
    have hdiv : ‖(w₁ - ξ₁_s) / (w₁ - ξ₁_half) - 1‖ ≤ 3 * Real.exp (-domM α) := by
      have hw1h_ge : (1 / 2) * ‖w₁‖ ≤ ‖w₁ - ξ₁_half‖ := by
        have hns := norm_sub_norm_le w₁ ξ₁_half
        rw [hξ_half_norm] at hns
        have hξw : ‖ξ₁‖ / 2 ≤ ‖w₁‖ / 2 := by
          have hsc := mul_le_mul_of_nonneg_right
            (show 2 * Real.exp (-domM α) ≤ 1 by linarith only [heM_tiny, hαh]) hw1_pos.le
          linarith only [hξ1_le, hsc]
        linarith only [hns, hξw]
      have hw1h_pos : 0 < ‖w₁ - ξ₁_half‖ := by linarith only [hw1h_ge, hw1_pos]
      have hdiff : ‖ξ₁_half - ξ₁_s‖ ≤ (3 / 2) * Real.exp (-domM α) * ‖w₁‖ := by
        calc ‖ξ₁_half - ξ₁_s‖ ≤ ‖ξ₁_half‖ + ‖ξ₁_s‖ := norm_sub_le _ _
          _ = ‖ξ₁‖ / 2 + r₁ := by rw [hξ_half_norm, hξs_norm]
          _ ≤ (2 * Real.exp (-domM α) * ‖w₁‖) / 2 + (‖ξ₁‖ / 4) :=
              by linarith only [hξ1_le, hr1_le_ξ]
          _ ≤ Real.exp (-domM α) * ‖w₁‖ + (2 * Real.exp (-domM α) * ‖w₁‖) / 4 :=
              by linarith only [hξ1_le]
          _ = (3 / 2) * Real.exp (-domM α) * ‖w₁‖ := by ring
      have heq : (w₁ - ξ₁_s) / (w₁ - ξ₁_half) - 1 = (ξ₁_half - ξ₁_s) / (w₁ - ξ₁_half) := by
        field_simp [norm_pos_iff.mp hw1h_pos]; ring
      rw [heq, norm_div, div_le_iff₀ hw1h_pos]
      have hle_exp : (3 / 2) * Real.exp (-domM α) * ‖w₁‖ ≤
          3 * Real.exp (-domM α) * ‖w₁ - ξ₁_half‖ := by
        have hsc := mul_le_mul_of_nonneg_left hw1h_ge
          (show 0 ≤ 3 * Real.exp (-domM α) by
            exact mul_nonneg zero_le_three (Real.exp_pos (-domM α)).le)
        linarith only [hsc]
      exact le_trans hdiff hle_exp
    have h_diff := neg_arg_sub_abs_le_of_norm_div_sub_one_le hw1_half_im hw1s_im
      (mul_nonneg zero_le_three (Real.exp_pos (-domM α)).le)
      (by linarith only [heM_tiny, hαh]) hdiv
    have h_abs := abs_le.mp h_diff
    have hsum_half : (-(w₁ - ξ₁_half).arg) + (-ζ₂_half.arg) =
        Real.pi - (-((w₁ - ξ₁_half) * ζ₂_half)).arg := by
      have hpos : 0 < (-((w₁ - ξ₁_half) * ζ₂_half)).im := by
        rw [Complex.neg_im]; exact neg_pos.mpr hU0_half_im
      rw [neg_mul_arg_eq_sub_sum hw1_half_im hζ_half_im hpos]; ring
    have hsum_s : (-(w₁ - ξ₁_s).arg) + (-ζ₂_half.arg) =
        (-(w₁ - ξ₁_s).arg - (-(w₁ - ξ₁_half).arg)) +
          ((-(w₁ - ξ₁_half).arg) + (-ζ₂_half.arg)) := by ring
    have h_mem : (-(w₁ - ξ₁_s).arg) + (-ζ₂_half.arg) ∈ Ioo (3 * α / 4) Real.pi := by
      rw [hsum_s, hsum_half]
      split_ifs at h0_bnd with hlt hle
      · exact ⟨by linarith only [h_abs.1, h0_bnd.2, heM_tiny, hα0],
          by linarith only [h_abs.2, h0_bnd.1, (hppp (p 0)).1, (Real.exp_pos (-domM α)).le]⟩
      · exact ⟨by linarith only [h_abs.1, h0_bnd.2, heM_tiny, hα0],
          by linarith only [h_abs.2, h0_bnd.1, heM_tiny, hα0]⟩
      · exact ⟨by linarith only [h_abs.1, h0_bnd.2, hp0_lt, (Real.exp_pos (-domM α)).le],
          by linarith only [h_abs.2, h0_bnd.1, heM_tiny, hα0]⟩
    have h_im : ((w₁ - ξ₁_s) * ζ₂_half).im < 0 := by
      have hp := (neg_mul_im_pos_iff_arg hw1s_im hζ_half_im).mpr h_mem.2
      linarith only [hp, Complex.neg_im ((w₁ - ξ₁_s) * ζ₂_half)]
    have h_im_neg : 0 < (-((w₁ - ξ₁_s) * ζ₂_half)).im := by
      rw [Complex.neg_im]; exact neg_pos.mpr h_im
    have hiff := (neg_mul_rot_im_pos_iff_arg hw1s_im hζ_half_im
      (by linarith only [hα0]) (by linarith only [hαh, hpi3]) h_im_neg).mpr h_mem.1
    refine ⟨h_im, ?_⟩
    convert hiff using 4
    push_cast; ring
  have hU1_s_half_im_rot : (ξ₁_s * (w₂ - ζ₂_half)).im < 0 ∧
      0 < ((-(ξ₁_s * (w₂ - ζ₂_half))) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
    rw [mul_comm ξ₁_s (w₂ - ζ₂_half)]
    exact ⟨hstar1.2.2.1, hstar1.2.2.2.1⟩
  have hU0_ss_im_rot : ((w₁ - ξ₁_s) * ζ₂_s).im < 0 ∧
      0 < ((-((w₁ - ξ₁_s) * ζ₂_s)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im :=
    ⟨hstar2_s.2.2.1, hstar2_s.2.2.2.1⟩
  have hU1_ss_im_rot : (ξ₁_s * (w₂ - ζ₂_s)).im < 0 ∧
      0 < ((-(ξ₁_s * (w₂ - ζ₂_s))) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
    rw [mul_comm ξ₁_s (w₂ - ζ₂_s)]
    exact ⟨hstar1_s.2.2.1, hstar1_s.2.2.2.1⟩
  have h_norm_mid_step : ∀ {w u₀ u₁ v₀ : ℂ}, 0 < ‖w‖ →
      ‖u₀‖ ≤ ‖ξ₁‖ / 2 → ‖u₁‖ ≤ ‖ξ₁‖ / 2 →
      ‖v₀‖ ≤ ‖ζ₂‖ / 2 → ‖ξ₁‖ ≤ 2 * Real.exp (-domM α) * ‖w₁‖ →
      ‖ζ₂‖ ≤ 2 * Real.exp (-domM α) * ‖w₂‖ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let ut := ((1 - t : ℝ) : ℂ) * u₀ + (t : ℂ) * u₁
      ‖ut‖ ≤ ‖ξ₁‖ / 2 := by
    intro w u₀ u₁ v₀ _ hu0 hu1 _ _ _ t ht ut
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h2 : 0 ≤ t := ht.1
    calc ‖ut‖ ≤ ‖((1 - t : ℝ) : ℂ) * u₀‖ + ‖(t : ℂ) * u₁‖ := norm_add_le _ _
      _ = (1 - t) * ‖u₀‖ + t * ‖u₁‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
      _ ≤ (1 - t) * (‖ξ₁‖ / 2) + t * (‖ξ₁‖ / 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hu0 h1) (mul_le_mul_of_nonneg_left hu1 h2)
      _ = ‖ξ₁‖ / 2 := by ring
  have h_norm_step23 : ∀ {u v : ℂ}, ‖u‖ ≤ ‖ξ₁‖ / 2 → ‖v‖ ≤ ‖ζ₂‖ / 2 →
      ‖(w₁ - u) * v‖ ≤ ‖(w₁ - ξ₁) * ζ₂‖ ∧ ‖u * (w₂ - v)‖ ≤ ‖ξ₁ * (w₂ - ζ₂)‖ := by
    intro u v hu hv
    have hw1_ge : (1 - 2 * Real.exp (-domM α)) * ‖w₁‖ ≤ ‖w₁ - ξ₁‖ := by
      have hns := norm_sub_norm_le w₁ ξ₁
      linarith only [hns, hξ1_le]
    have hw2_ge : (1 - 2 * Real.exp (-domM α)) * ‖w₂‖ ≤ ‖w₂ - ζ₂‖ := by
      have hns := norm_sub_norm_le w₂ ζ₂
      linarith only [hns, hζ2_le]
    have hw1u_le : ‖w₁ - u‖ ≤ (1 + Real.exp (-domM α)) * ‖w₁‖ := by
      have hns := norm_sub_le w₁ u
      have h1 : ‖u‖ ≤ Real.exp (-domM α) * ‖w₁‖ := by linarith only [hu, hξ1_le]
      linarith only [hns, h1]
    have hw2v_le : ‖w₂ - v‖ ≤ (1 + Real.exp (-domM α)) * ‖w₂‖ := by
      have hns := norm_sub_le w₂ v
      have h1 : ‖v‖ ≤ Real.exp (-domM α) * ‖w₂‖ := by linarith only [hv, hζ2_le]
      linarith only [hns, h1]
    have hhalf_ratio1 : (1 + Real.exp (-domM α)) * ‖w₁‖ * (1 / 2) ≤ ‖w₁ - ξ₁‖ := by
      have hsc := mul_le_mul_of_nonneg_right
        (show (1 + Real.exp (-domM α)) * (1 / 2) ≤ 1 - 2 * Real.exp (-domM α) by
          linarith only [heM_tiny, hαh]) hw1_pos.le
      linarith only [hsc, hw1_ge]
    have hhalf_ratio2 : (1 + Real.exp (-domM α)) * ‖w₂‖ * (1 / 2) ≤ ‖w₂ - ζ₂‖ := by
      have hsc := mul_le_mul_of_nonneg_right
        (show (1 + Real.exp (-domM α)) * (1 / 2) ≤ 1 - 2 * Real.exp (-domM α) by
          linarith only [heM_tiny, hαh]) hw2_pos.le
      linarith only [hsc, hw2_ge]
    constructor
    · rw [norm_mul, norm_mul]
      calc ‖w₁ - u‖ * ‖v‖
          ≤ ((1 + Real.exp (-domM α)) * ‖w₁‖) * (‖ζ₂‖ / 2) :=
            mul_le_mul hw1u_le hv (norm_nonneg _) (by positivity)
        _ = ((1 + Real.exp (-domM α)) * ‖w₁‖ * (1 / 2)) * ‖ζ₂‖ := by ring
        _ ≤ ‖w₁ - ξ₁‖ * ‖ζ₂‖ := mul_le_mul_of_nonneg_right hhalf_ratio1 (norm_nonneg _)
    · rw [norm_mul, norm_mul]
      calc ‖u‖ * ‖w₂ - v‖
          ≤ (‖ξ₁‖ / 2) * ((1 + Real.exp (-domM α)) * ‖w₂‖) :=
            mul_le_mul hu hw2v_le (norm_nonneg _) (by positivity)
        _ = ‖ξ₁‖ * ((1 + Real.exp (-domM α)) * ‖w₂‖ * (1 / 2)) := by ring
        _ ≤ ‖ξ₁‖ * ‖w₂ - ζ₂‖ := mul_le_mul_of_nonneg_left hhalf_ratio2 (norm_nonneg _)
  have hstep2 : JoinedIn (domW α θc ∩ domZ)
      (map11DToZ p (w₁ - ξ₁_half) ζ₂_half ξ₁_half (w₂ - ζ₂_half))
      (map11DToZ p (w₁ - ξ₁_s) ζ₂_half ξ₁_s (w₂ - ζ₂_half)) := by
    refine joinedIn_map11DToZ_linear hα0 hαh p hp2
      ⟨by simpa only [sub_add_cancel, add_sub_cancel] using hsetup.2.2.2.1,
        by simpa only [sub_add_cancel, add_sub_cancel] using hsetup.2.2.2.2.1⟩
      (by rw [← h2]; exact hW_im 2)
      (by simpa only [sub_add_cancel, add_sub_cancel] using hsetup.2.2.1)
      ξ₁_half ξ₁_s ζ₂_half ζ₂_half fun t ht => ?_
    set ξ₁t := ((1 - t : ℝ) : ℂ) * ξ₁_half + (t : ℂ) * ξ₁_s
    have hζ_eq : ((1 - t : ℝ) : ℂ) * ζ₂_half + (t : ℂ) * ζ₂_half = ζ₂_half := by
      push_cast; ring
    rw [hζ_eq]
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hξt_norm : ‖ξ₁t‖ ≤ ‖ξ₁‖ / 2 :=
      h_norm_mid_step hw1_pos (le_of_eq hξ_half_norm)
        (by rw [hξs_norm]; linarith only [hr1_le_ξ, norm_nonneg ξ₁])
        (le_of_eq hζ_half_norm) hξ1_le hζ2_le t ht
    have hw1t_im : (w₁ - ξ₁t).im < 0 :=
      (hsub_arg_bnd hw1 hw1_pos hw1_im_bnd
        (by linarith only [hξt_norm, hξ1_le, norm_nonneg ξ₁])).1
    have hξt_im : ξ₁t.im < 0 := by
      dsimp [ξ₁t]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hξ_half_im
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simpa using hξs_im
        · simp only [Complex.im_ofReal_mul]
          exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr ht1) hξ_half_im)
            (mul_neg_of_pos_of_neg ht_pos hξs_im)
    have hc_rot : ‖Complex.exp ((3 * α / 4 : ℂ) * Complex.I)‖ = 1 := by
      rw [show (3 * α / 4 : ℂ) = ((3 * α / 4 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (3 * α / 4)
    have hU0_t_im : ((w₁ - ξ₁t) * ζ₂_half).im < 0 := by
      have hid : (w₁ - ξ₁t) * ζ₂_half = (((1 - t : ℝ) : ℂ) * (w₁ - ξ₁_half) +
          (t : ℂ) * (w₁ - ξ₁_s)) * (((1 - t : ℝ) : ℂ) * ζ₂_half + (t : ℂ) * ζ₂_half) := by
        rw [hζ_eq]; dsimp [ξ₁t]; push_cast; ring
      rw [hid]
      have hpos : 0 < ((-1 : ℂ) * ((((1 - t : ℝ) : ℂ) * (w₁ - ξ₁_half) +
          (t : ℂ) * (w₁ - ξ₁_s)) *
          (((1 - t : ℝ) : ℂ) * ζ₂_half + (t : ℂ) * ζ₂_half))).im := by
        refine linear_prod_rot_im_pos (c := 1) norm_one ht.1 ht.2 ?_ (le_refl _) ?_
        · simpa using neg_pos.mpr hU0_half_im
        · rw [sub_self, norm_zero, mul_zero]; simpa using neg_pos.mpr hU0_s_half_im_rot.1
      rw [neg_one_mul, Complex.neg_im] at hpos
      linarith only [hpos]
    have hU0_t_rot : 0 < ((-((w₁ - ξ₁t) * ζ₂_half)) *
        Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
      have hid : -((w₁ - ξ₁t) * ζ₂_half) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I) =
          ((-Complex.exp ((3 * α / 4 : ℂ) * Complex.I)) * ((((1 - t : ℝ) : ℂ) * (w₁ - ξ₁_half) +
          (t : ℂ) * (w₁ - ξ₁_s)) *
          (((1 - t : ℝ) : ℂ) * ζ₂_half + (t : ℂ) * ζ₂_half))) := by
        rw [hζ_eq]; dsimp [ξ₁t]; push_cast; ring
      rw [hid]
      refine linear_prod_rot_im_pos hc_rot ht.1 ht.2 ?_ (le_refl _) ?_
      · simpa only [neg_mul, mul_neg] using by convert hU0_half_rot using 2; ring
      · rw [sub_self, norm_zero, mul_zero]
        simpa only [neg_mul, mul_neg] using by convert hU0_s_half_im_rot.2 using 2; ring
    have hU1_t_im : (ξ₁t * (w₂ - ζ₂_half)).im < 0 := by
      have hid : ξ₁t * (w₂ - ζ₂_half) = (((1 - t : ℝ) : ℂ) * ξ₁_half + (t : ℂ) * ξ₁_s) *
          (((1 - t : ℝ) : ℂ) * (w₂ - ζ₂_half) + (t : ℂ) * (w₂ - ζ₂_half)) := by
        have : ((1 - t : ℝ) : ℂ) * (w₂ - ζ₂_half) + (t : ℂ) * (w₂ - ζ₂_half) = w₂ - ζ₂_half := by
          push_cast; ring
        rw [this]
      rw [hid]
      have hpos : 0 < ((-1 : ℂ) * ((((1 - t : ℝ) : ℂ) * ξ₁_half + (t : ℂ) * ξ₁_s) *
          (((1 - t : ℝ) : ℂ) * (w₂ - ζ₂_half) + (t : ℂ) * (w₂ - ζ₂_half)))).im := by
        refine linear_prod_rot_im_pos (c := 1) norm_one ht.1 ht.2 ?_ (le_refl _) ?_
        · simpa using neg_pos.mpr hU1_half_im
        · rw [sub_self, norm_zero, mul_zero]; simpa using neg_pos.mpr hU1_s_half_im_rot.1
      rw [neg_one_mul, Complex.neg_im] at hpos
      linarith only [hpos]
    have hU1_t_rot : 0 < ((-(ξ₁t * (w₂ - ζ₂_half))) *
        Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
      have hid : -(ξ₁t * (w₂ - ζ₂_half)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I) =
          ((-Complex.exp ((3 * α / 4 : ℂ) * Complex.I)) * ((((1 - t : ℝ) : ℂ) * ξ₁_half +
          (t : ℂ) * ξ₁_s) *
          (((1 - t : ℝ) : ℂ) * (w₂ - ζ₂_half) + (t : ℂ) * (w₂ - ζ₂_half)))) := by
        have : ((1 - t : ℝ) : ℂ) * (w₂ - ζ₂_half) + (t : ℂ) * (w₂ - ζ₂_half) = w₂ - ζ₂_half := by
          push_cast; ring
        rw [this]; ring
      rw [hid]
      refine linear_prod_rot_im_pos hc_rot ht.1 ht.2 ?_ (le_refl _) ?_
      · simpa only [neg_mul, mul_neg] using by convert hU1_half_rot using 2; ring
      · rw [sub_self, norm_zero, mul_zero]
        simpa only [neg_mul, mul_neg] using by convert hU1_s_half_im_rot.2 using 2; ring
    have hnb := h_norm_step23 hξt_norm (le_of_eq hζ_half_norm)
    exact ⟨hw1t_im, hζ_half_im, hξt_im, hw2_half_im, hU0_t_im, hU0_t_rot, hU1_t_im, hU1_t_rot,
      hnb.1, hnb.2⟩
  have hstep3 : JoinedIn (domW α θc ∩ domZ)
      (map11DToZ p (w₁ - ξ₁_s) ζ₂_half ξ₁_s (w₂ - ζ₂_half))
      (map11DToZ p (w₁ - ξ₁_s) ζ₂_s ξ₁_s (w₂ - ζ₂_s)) := by
    refine joinedIn_map11DToZ_linear hα0 hαh p hp2
      ⟨by simpa only [sub_add_cancel, add_sub_cancel] using hsetup.2.2.2.1,
        by simpa only [sub_add_cancel, add_sub_cancel] using hsetup.2.2.2.2.1⟩
      (by rw [← h2]; exact hW_im 2)
      (by simpa only [sub_add_cancel, add_sub_cancel] using hsetup.2.2.1)
      ξ₁_s ξ₁_s ζ₂_half ζ₂_s fun t ht => ?_
    set ζ₂t := ((1 - t : ℝ) : ℂ) * ζ₂_half + (t : ℂ) * ζ₂_s
    have hξ_eq : ((1 - t : ℝ) : ℂ) * ξ₁_s + (t : ℂ) * ξ₁_s = ξ₁_s := by push_cast; ring
    rw [hξ_eq]
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hζt_norm : ‖ζ₂t‖ ≤ ‖ζ₂‖ / 2 := by
      have h1 : 0 ≤ 1 - t := h1mt
      have h2 : 0 ≤ t := ht.1
      calc ‖ζ₂t‖ ≤ ‖((1 - t : ℝ) : ℂ) * ζ₂_half‖ + ‖(t : ℂ) * ζ₂_s‖ := norm_add_le _ _
        _ = (1 - t) * ‖ζ₂_half‖ + t * ‖ζ₂_s‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
        _ ≤ (1 - t) * (‖ζ₂‖ / 2) + t * (‖ζ₂‖ / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_of_eq hζ_half_norm) h1)
              (mul_le_mul_of_nonneg_left
                (by rw [hζs_norm]; linarith only [hr2_le_ζ, norm_nonneg ζ₂]) h2)
        _ = ‖ζ₂‖ / 2 := by ring
    have hw2t_im : (w₂ - ζ₂t).im < 0 :=
      (hsub_arg_bnd hw2 hw2_pos hw2_im_bnd
        (by linarith only [hζt_norm, hζ2_le, norm_nonneg ζ₂])).1
    have hζt_im : ζ₂t.im < 0 := by
      dsimp [ζ₂t]
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using hζ_half_im
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simpa using hζs_im
        · simp only [Complex.im_ofReal_mul]
          exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr ht1) hζ_half_im)
            (mul_neg_of_pos_of_neg ht_pos hζs_im)
    have hc_rot : ‖Complex.exp ((3 * α / 4 : ℂ) * Complex.I)‖ = 1 := by
      rw [show (3 * α / 4 : ℂ) = ((3 * α / 4 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (3 * α / 4)
    have hU0_t_im : ((w₁ - ξ₁_s) * ζ₂t).im < 0 := by
      have hid : (w₁ - ξ₁_s) * ζ₂t =
          (((1 - t : ℝ) : ℂ) * (w₁ - ξ₁_s) + (t : ℂ) * (w₁ - ξ₁_s)) *
          (((1 - t : ℝ) : ℂ) * ζ₂_half + (t : ℂ) * ζ₂_s) := by
        have : ((1 - t : ℝ) : ℂ) * (w₁ - ξ₁_s) + (t : ℂ) * (w₁ - ξ₁_s) = w₁ - ξ₁_s := by
          push_cast; ring
        rw [this]
      rw [hid]
      have hpos : 0 < ((-1 : ℂ) * ((((1 - t : ℝ) : ℂ) * (w₁ - ξ₁_s) + (t : ℂ) * (w₁ - ξ₁_s)) *
          (((1 - t : ℝ) : ℂ) * ζ₂_half + (t : ℂ) * ζ₂_s))).im := by
        refine linear_prod_rot_im_pos (c := 1) norm_one ht.1 ht.2 ?_ (le_refl _) ?_
        · simpa using neg_pos.mpr hU0_s_half_im_rot.1
        · rw [sub_self, norm_zero, zero_mul]; simpa using neg_pos.mpr hU0_ss_im_rot.1
      rw [neg_one_mul, Complex.neg_im] at hpos
      linarith only [hpos]
    have hU0_t_rot : 0 < ((-((w₁ - ξ₁_s) * ζ₂t)) *
        Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
      have hid : -((w₁ - ξ₁_s) * ζ₂t) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I) =
          ((-Complex.exp ((3 * α / 4 : ℂ) * Complex.I)) *
            ((((1 - t : ℝ) : ℂ) * (w₁ - ξ₁_s) + (t : ℂ) * (w₁ - ξ₁_s)) *
            (((1 - t : ℝ) : ℂ) * ζ₂_half + (t : ℂ) * ζ₂_s))) := by
        have : ((1 - t : ℝ) : ℂ) * (w₁ - ξ₁_s) + (t : ℂ) * (w₁ - ξ₁_s) = w₁ - ξ₁_s := by
          push_cast; ring
        rw [this]; ring
      rw [hid]
      refine linear_prod_rot_im_pos hc_rot ht.1 ht.2 ?_ (le_refl _) ?_
      · simpa only [neg_mul, mul_neg] using by convert hU0_s_half_im_rot.2 using 2; ring
      · rw [sub_self, norm_zero, zero_mul]
        simpa only [neg_mul, mul_neg] using by convert hU0_ss_im_rot.2 using 2; ring
    have hU1_t_im : (ξ₁_s * (w₂ - ζ₂t)).im < 0 := by
      have hid : ξ₁_s * (w₂ - ζ₂t) =
          (((1 - t : ℝ) : ℂ) * ξ₁_s + (t : ℂ) * ξ₁_s) *
          (((1 - t : ℝ) : ℂ) * (w₂ - ζ₂_half) + (t : ℂ) * (w₂ - ζ₂_s)) := by
        rw [hξ_eq]; dsimp [ζ₂t]; push_cast; ring
      rw [hid]
      have hpos : 0 < ((-1 : ℂ) * ((((1 - t : ℝ) : ℂ) * ξ₁_s + (t : ℂ) * ξ₁_s) *
          (((1 - t : ℝ) : ℂ) * (w₂ - ζ₂_half) + (t : ℂ) * (w₂ - ζ₂_s)))).im := by
        refine linear_prod_rot_im_pos (c := 1) norm_one ht.1 ht.2 ?_ (le_refl _) ?_
        · simpa using neg_pos.mpr hU1_s_half_im_rot.1
        · rw [sub_self, norm_zero, zero_mul]; simpa using neg_pos.mpr hU1_ss_im_rot.1
      rw [neg_one_mul, Complex.neg_im] at hpos
      linarith only [hpos]
    have hU1_t_rot : 0 < ((-(ξ₁_s * (w₂ - ζ₂t))) *
        Complex.exp ((3 * α / 4 : ℂ) * Complex.I)).im := by
      have hid : -(ξ₁_s * (w₂ - ζ₂t)) * Complex.exp ((3 * α / 4 : ℂ) * Complex.I) =
          ((-Complex.exp ((3 * α / 4 : ℂ) * Complex.I)) *
            ((((1 - t : ℝ) : ℂ) * ξ₁_s + (t : ℂ) * ξ₁_s) *
            (((1 - t : ℝ) : ℂ) * (w₂ - ζ₂_half) + (t : ℂ) * (w₂ - ζ₂_s)))) := by
        rw [hξ_eq]; dsimp [ζ₂t]; push_cast; ring
      rw [hid]
      refine linear_prod_rot_im_pos hc_rot ht.1 ht.2 ?_ (le_refl _) ?_
      · simpa only [neg_mul, mul_neg] using by convert hU1_s_half_im_rot.2 using 2; ring
      · rw [sub_self, norm_zero, zero_mul]
        simpa only [neg_mul, mul_neg] using by convert hU1_ss_im_rot.2 using 2; ring
    have hnb := h_norm_step23 (by rw [hξs_norm]; linarith only [hr1_le_ξ, norm_nonneg ξ₁]) hζt_norm
    exact ⟨hw1s_im, hζt_im, hξs_im, hw2t_im, hU0_t_im, hU0_t_rot, hU1_t_im, hU1_t_rot,
      hnb.1, hnb.2⟩
  exact hstep1_j.trans (hstep2.trans hstep3)

lemma isPreconnected_domW_inter_domZ {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) :
    IsPreconnected (domW α θc ∩ domZ) := by
  have hC_B0 : domCenter α θc ∈ domB0 α θc := domCenter_mem_domB0 hα0 hαh hθ
  have hC_dom : domCenter α θc ∈ domW α θc ∩ domZ := domB0_subset_domZ hα0 hC_B0
  have h_join : ∀ Z ∈ domW α θc ∩ domZ, JoinedIn (domW α θc ∩ domZ) Z (domCenter α θc) := by
    intro Z ⟨hW, hZ_log, hZ_m5⟩
    have h_ball_or_perm : Z ∈ TubeDomain ballXBase3 ∨
        invExpMap3 Z ∈ invariantPermutedTube3 := by
      rcases hZ_m5 with (h_perm | h_boch) | h_ball
      · exact Or.inr h_perm
      · left
        rw [bochnerInvDomain3_eq_image_invExpMap3] at h_boch
        rcases h_boch with ⟨Z', hZ', heq⟩
        have hZ'_ball : Z' ∈ TubeDomain ballXBase3 := bochnerLogBase3_subset_ballXBase3 hZ'
        have h_eqZ : Z = Z' := by
          calc Z = invLogMap3 (invExpMap3 Z) := (invLogMap3_invExpMap3 hZ_log).symm
            _ = invLogMap3 (invExpMap3 Z') := by rw [heq]
            _ = Z' := invLogMap3_invExpMap3 (ballXBase3_subset_logStripBase3 hZ'_ball)
        rwa [h_eqZ]
      · left
        rcases h_ball with ⟨Z', hZ', heq⟩
        have h_eqZ : Z = Z' := by
          calc Z = invLogMap3 (invExpMap3 Z) := (invLogMap3_invExpMap3 hZ_log).symm
            _ = invLogMap3 (invExpMap3 Z') := by rw [heq]
            _ = Z' := invLogMap3_invExpMap3 (ballXBase3_subset_logStripBase3 hZ')
        rwa [h_eqZ]
    rcases h_ball_or_perm with h_ball | h_perm
    · exact joinedIn_domW_inter_domZ_of_ballX hα0 hαh hθ hW h_ball
    · rw [invariantPermutedTube3_eq_union_perm] at h_perm
      rcases Set.mem_iUnion.mp h_perm with ⟨q, hq⟩
      change permInv3 q (invExpMap3 Z) ∈ invariantExtendedTube3 at hq
      rw [invariantExtendedTube3_eq_invariantTube11D3] at hq
      rcases hq with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, h0, h1, h2⟩
      have hζ1' : ζ₁.im < 0 := by linarith
      have hζ2' : ζ₂.im < 0 := by linarith
      have hξ1' : ξ₁.im < 0 := by linarith
      have hξ2' : ξ₂.im < 0 := by linarith
      set p := permInv3Equiv q
      have hp0 : invExpMap3 Z (p 0) = ζ₁ * ζ₂ := by
        rw [← permInv3_eq_comp q (invExpMap3 Z) 0]; exact h0
      have hp1 : invExpMap3 Z (p 1) = ξ₁ * ξ₂ := by
        rw [← permInv3_eq_comp q (invExpMap3 Z) 1]; exact h1
      have hp2_val : invExpMap3 Z (p 2) = (ζ₁ + ξ₁) * (ζ₂ + ξ₂) := by
        rw [← permInv3_eq_comp q (invExpMap3 Z) 2]; exact h2
      by_cases hp02 : p 0 = 2
      · exact joinedIn_domW_inter_domZ_of_ballX hα0 hαh hθ hW
          (ballX_of_invariant11D_slot0 hα0 hαh hW p hp02 hζ1' hζ2' hξ1' hξ2' hp0 hp1 hp2_val)
      · by_cases hp12 : p 1 = 2
        · let p' : Equiv.Perm (Fin 3) := p * Equiv.swap 0 1
          have hp'0 : p' 0 = 2 := by dsimp [p']; simp [hp12]
          have h0' : invExpMap3 Z (p' 0) = ξ₁ * ξ₂ := by dsimp [p']; simp [hp1]
          have h1' : invExpMap3 Z (p' 1) = ζ₁ * ζ₂ := by dsimp [p']; simp [hp0]
          have h2' : invExpMap3 Z (p' 2) = (ξ₁ + ζ₁) * (ξ₂ + ζ₂) := by
            have hsw : p' 2 = p 2 := by
              change p ((Equiv.swap (0 : Fin 3) 1) 2) = p 2
              rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
            rw [hsw, hp2_val, add_comm ξ₁ ζ₁, add_comm ξ₂ ζ₂]
          exact joinedIn_domW_inter_domZ_of_ballX hα0 hαh hθ hW
            (ballX_of_invariant11D_slot0 hα0 hαh hW p' hp'0 hξ1' hξ2' hζ1' hζ2' h0' h1' h2')
        · have hp2 : p 2 = 2 := by
            by_contra hp2_ne
            rcases fin3_ne_two_eq hp02 with h0' | h0' <;>
              rcases fin3_ne_two_eq hp12 with h1' | h1' <;>
              rcases fin3_ne_two_eq hp2_ne with h2' | h2' <;>
              first
              | exact absurd (p.injective (h0'.trans h1'.symm)) (by omega)
              | exact absurd (p.injective (h0'.trans h2'.symm)) (by omega)
              | exact absurd (p.injective (h1'.trans h2'.symm)) (by omega)
          have hw_main : ∀ (p_m : Equiv.Perm (Fin 3)) (hp_m2 : p_m 2 = 2)
              (ζ₁_m ζ₂_m ξ₁_m ξ₂_m : ℂ),
              ζ₁_m.im < 0 → ζ₂_m.im < 0 → ξ₁_m.im < 0 → ξ₂_m.im < 0 →
              invExpMap3 Z (p_m 0) = ζ₁_m * ζ₂_m →
              invExpMap3 Z (p_m 1) = ξ₁_m * ξ₂_m →
              invExpMap3 Z 2 = (ζ₁_m + ξ₁_m) * (ζ₂_m + ξ₂_m) →
              ‖ξ₁_m‖ ≤ ‖ζ₁_m + ξ₁_m‖ / 2 → ‖ζ₂_m‖ ≤ ‖ζ₂_m + ξ₂_m‖ / 2 →
              JoinedIn (domW α θc ∩ domZ) Z (domCenter α θc) := by
            intro p_m hp_m2 ζ₁_m ζ₂_m ξ₁_m ξ₂_m hζ1m hζ2m hξ1m hξ2m hm0 hm1 hm2 hle1 hle2
            set w₁ := ζ₁_m + ξ₁_m
            set w₂ := ζ₂_m + ξ₂_m
            have hw1 : w₁.im < 0 := by simp [w₁]; linarith
            have hw2 : w₂.im < 0 := by simp [w₂]; linarith
            have hsetup := domW_inv11D_setup hα0 p_m hp_m2 hW hm0 hm1 hm2
            have heM : Real.exp (-domM α) ≤ α ^ 3 / 1000000000 := exp_neg_domM_le hα0 hαh
            have hw1_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr (fun h => by
              rw [h, Complex.zero_im] at hw1; linarith)
            have hw2_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr (fun h => by
              rw [h, Complex.zero_im] at hw2; linarith)
            have hw1m_sub : w₁ - ξ₁_m = ζ₁_m := by dsimp [w₁]; ring
            have hw2m_sub : w₂ - ζ₂_m = ξ₂_m := by dsimp [w₂]; ring
            have hw12_eq : w₁ * w₂ = (ζ₁_m + ξ₁_m) * (ζ₂_m + ξ₂_m) := rfl
            have h_b0 : ‖(w₁ - ξ₁_m) * ζ₂_m‖ ≤ Real.exp (-domM α) * ‖w₁ * w₂‖ := by
              have hlt := hsetup.2.2.1
              have he1 : Real.log ‖(w₁ - ξ₁_m) * ζ₂_m‖ + domM α < Real.log ‖w₁ * w₂‖ := by
                rw [hw1m_sub, hw12_eq]
                exact lt_of_le_of_lt
                  (add_le_add
                    (le_max_left (Real.log ‖ζ₁_m * ζ₂_m‖) (Real.log ‖ξ₁_m * ξ₂_m‖)) le_rfl) hlt
              have hpos0 : 0 < ‖(w₁ - ξ₁_m) * ζ₂_m‖ := by
                rw [hw1m_sub]; exact hsetup.1
              have hpos2 : 0 < ‖w₁ * w₂‖ := by rw [norm_mul]; exact mul_pos hw1_pos hw2_pos
              rw [← Real.exp_log hpos0, ← Real.exp_log hpos2, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith only [he1])
            have h_b1 : ‖ξ₁_m * (w₂ - ζ₂_m)‖ ≤ Real.exp (-domM α) * ‖w₁ * w₂‖ := by
              have hlt := hsetup.2.2.1
              have he1 : Real.log ‖ξ₁_m * (w₂ - ζ₂_m)‖ + domM α < Real.log ‖w₁ * w₂‖ := by
                rw [hw2m_sub, hw12_eq]
                exact lt_of_le_of_lt
                  (add_le_add
                    (le_max_right (Real.log ‖ζ₁_m * ζ₂_m‖) (Real.log ‖ξ₁_m * ξ₂_m‖)) le_rfl) hlt
              have hpos1 : 0 < ‖ξ₁_m * (w₂ - ζ₂_m)‖ := by
                rw [hw2m_sub]; exact hsetup.2.1
              have hpos2 : 0 < ‖w₁ * w₂‖ := by rw [norm_mul]; exact mul_pos hw1_pos hw2_pos
              rw [← Real.exp_log hpos1, ← Real.exp_log hpos2, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith only [he1])
            have hξ1_le : ‖ξ₁_m‖ ≤ 2 * Real.exp (-domM α) * ‖w₁‖ := by
              have hw2s_ge : ‖w₂‖ / 2 ≤ ‖w₂ - ζ₂_m‖ := by
                have := norm_sub_norm_le w₂ ζ₂_m; linarith
              rw [norm_mul, norm_mul] at h_b1
              have h1 : ‖ξ₁_m‖ * (‖w₂‖ / 2) ≤ Real.exp (-domM α) * (‖w₁‖ * ‖w₂‖) :=
                le_trans (mul_le_mul_of_nonneg_left hw2s_ge (norm_nonneg _)) h_b1
              have h2 : (‖ξ₁_m‖ / 2) * ‖w₂‖ ≤ (Real.exp (-domM α) * ‖w₁‖) * ‖w₂‖ := by linarith
              linarith [le_of_mul_le_mul_right h2 hw2_pos]
            have hζ2_le : ‖ζ₂_m‖ ≤ 2 * Real.exp (-domM α) * ‖w₂‖ := by
              have hw1s_ge : ‖w₁‖ / 2 ≤ ‖w₁ - ξ₁_m‖ := by
                have := norm_sub_norm_le w₁ ξ₁_m; linarith
              rw [norm_mul, norm_mul] at h_b0
              have h1 : (‖w₁‖ / 2) * ‖ζ₂_m‖ ≤ Real.exp (-domM α) * (‖w₁‖ * ‖w₂‖) :=
                le_trans (mul_le_mul_of_nonneg_right hw1s_ge (norm_nonneg _)) h_b0
              have h2 : ‖w₁‖ * (‖ζ₂_m‖ / 2) ≤ ‖w₁‖ * (Real.exp (-domM α) * ‖w₂‖) := by linarith
              linarith [le_of_mul_le_mul_left h2 hw1_pos]
            obtain ⟨w₁', w₂', ξ₁', ζ₂', hw1', hw2', hξ1', hζ2', hw1s', hw2s', hξ1'_le, hζ2'_le,
              h0', h1', h2', ha1l, ha1u, ha2l, ha2u⟩ :=
              domW_witness_rot hα0 hαh p_m hp_m2 hW hw1 hw2 hξ1m hζ2m
                (by simpa [w₁] using hζ1m) (by simpa [w₂] using hξ2m) hξ1_le hζ2_le
                (by simpa [w₁] using hm0) (by simpa [w₂] using hm1) hm2
            have hZ_eq : Z = map11DToZ p_m (w₁' - ξ₁') ζ₂' ξ₁' (w₂' - ζ₂') := by
              have hU_eq : (fun k => (![(w₁' - ξ₁') * ζ₂', ξ₁' * (w₂' - ζ₂'),
                  ((w₁' - ξ₁') + ξ₁') * (ζ₂' + (w₂' - ζ₂'))] : Fin 3 → ℂ) (p_m⁻¹ k)) =
                  invExpMap3 Z := by
                funext k
                have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j => by fin_cases j <;> simp
                rcases hfin (p_m⁻¹ k) with hk | hk | hk
                · have hk_app : p_m 0 = k := by rw [← hk]; exact p_m.apply_symm_apply k
                  rw [hk]; simp only [Matrix.cons_val_zero]
                  rw [← hk_app, ← h0']
                · have hk_app : p_m 1 = k := by rw [← hk]; exact p_m.apply_symm_apply k
                  rw [hk]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
                  rw [← hk_app, ← h1']
                · have hk_app : p_m 2 = k := by rw [← hk]; exact p_m.apply_symm_apply k
                  rw [hk]; simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
                  rw [sub_add_cancel, add_sub_cancel, h2', ← hp_m2, hk_app]
              rw [map11DToZ, hU_eq, invLogMap3_invExpMap3 hZ_log]
            have hstep := joinedIn_domW_step23 hα0 hαh p_m hp_m2 hW hw1' hw2' hξ1' hζ2'
              hw1s' hw2s' hξ1'_le hζ2'_le ha1l ha1u ha2l ha2u h0'.symm h1'.symm h2'.symm hZ_eq
            set r₁ := min (‖ξ₁'‖ / 4) ((Real.exp (-domM α) / 2) * ‖w₁'‖)
            set r₂ := min (‖ζ₂'‖ / 4) ((Real.exp (-domM α) / 2) * ‖w₂'‖)
            set η₁ := Real.pi - (-w₂'.arg) - α / 16
            set η₂ := Real.pi - (-w₁'.arg) - α / 16
            set ξ₁_s : ℂ := (r₁ : ℂ) * Complex.exp (((-η₁ : ℝ) : ℂ) * Complex.I)
            set ζ₂_s : ℂ := (r₂ : ℂ) * Complex.exp (((-η₂ : ℝ) : ℂ) * Complex.I)
            have hw1'_pos : 0 < ‖w₁'‖ :=
              norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw1'; linarith)
            have hw2'_pos : 0 < ‖w₂'‖ :=
              norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hw2'; linarith)
            have hξ1'_pos : 0 < ‖ξ₁'‖ :=
              norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hξ1'; linarith)
            have hζ2'_pos : 0 < ‖ζ₂'‖ :=
              norm_pos_iff.mpr (fun h => by rw [h, Complex.zero_im] at hζ2'; linarith)
            have hr1_pos : 0 < r₁ := lt_min (div_pos hξ1'_pos (by norm_num)) (by positivity)
            have hr2_pos : 0 < r₂ := lt_min (div_pos hζ2'_pos (by norm_num)) (by positivity)
            have hr1_le : r₁ ≤ Real.exp (-domM α) * ‖w₁'‖ :=
              le_trans (min_le_right _ _)
                (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_pos (-domM α)])
                  (norm_nonneg w₁'))
            have hr2_le : r₂ ≤ Real.exp (-domM α) * ‖w₂'‖ :=
              le_trans (min_le_right _ _)
                (mul_le_mul_of_nonneg_right (by linarith only [Real.exp_pos (-domM α)])
                  (norm_nonneg w₂'))
            have hstar_ball := map11DToZ_ballX_of_star hα0 hαh p_m hp_m2 hW hw1' hw2' h2'.symm
              hr1_pos hr2_pos hr1_le hr2_le
            have hstar_mem : map11DToZ p_m (w₁' - ξ₁_s) ζ₂_s ξ₁_s (w₂' - ζ₂_s) ∈ domW α θc :=
              (hstep.target_mem).1
            exact hstep.trans (joinedIn_domW_inter_domZ_of_ballX hα0 hαh hθ hstar_mem hstar_ball)
          set w₁ := ζ₁ + ξ₁
          set w₂ := ζ₂ + ξ₂
          have hw1 : w₁.im < 0 := by simp [w₁]; linarith
          have hw2 : w₂.im < 0 := by simp [w₂]; linarith
          have hsetup := domW_inv11D_setup hα0 p hp2 hW hp0 hp1 (by rwa [hp2] at hp2_val)
          have heM : Real.exp (-domM α) ≤ α ^ 3 / 1000000000 := exp_neg_domM_le hα0 hαh
          have heM4 : Real.exp (-domM α) < 1 / 4 := by
            have ha3 : α ^ 3 ≤ 1 / 8 := by nlinarith [sq_nonneg α]
            linarith
          have hw1_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr (fun h => by
            rw [h, Complex.zero_im] at hw1; linarith)
          have hw2_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr (fun h => by
            rw [h, Complex.zero_im] at hw2; linarith)
          have h_b0 : ‖ζ₁ * ζ₂‖ ≤ Real.exp (-domM α) * ‖w₁ * w₂‖ := by
            have he1 : Real.log ‖ζ₁ * ζ₂‖ + domM α < Real.log ‖w₁ * w₂‖ :=
              lt_of_le_of_lt (add_le_add (le_max_left _ _) le_rfl) hsetup.2.2.1
            have hpos2 : 0 < ‖w₁ * w₂‖ := by rw [norm_mul]; exact mul_pos hw1_pos hw2_pos
            rw [← Real.exp_log hsetup.1, ← Real.exp_log hpos2, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith only [he1])
          have h_b1 : ‖ξ₁ * ξ₂‖ ≤ Real.exp (-domM α) * ‖w₁ * w₂‖ := by
            have he1 : Real.log ‖ξ₁ * ξ₂‖ + domM α < Real.log ‖w₁ * w₂‖ :=
              lt_of_le_of_lt (add_le_add (le_max_right _ _) le_rfl) hsetup.2.2.1
            have hpos2 : 0 < ‖w₁ * w₂‖ := by rw [norm_mul]; exact mul_pos hw1_pos hw2_pos
            rw [← Real.exp_log hsetup.2.1, ← Real.exp_log hpos2, ← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith only [he1])
          rcases le_or_gt ‖ξ₁‖ (‖w₁‖ / 2) with hle1 | hgt1 <;>
            rcases le_or_gt ‖ζ₂‖ (‖w₂‖ / 2) with hle2 | hgt2
          · exact hw_main p hp2 ζ₁ ζ₂ ξ₁ ξ₂ hζ1' hζ2' hξ1' hξ2' hp0 hp1
              (by rwa [hp2] at hp2_val) hle1 hle2
          · exfalso
            have hζ1_ge : ‖w₁‖ / 2 ≤ ‖ζ₁‖ := by
              have := norm_sub_norm_le w₁ ξ₁
              rw [show w₁ - ξ₁ = ζ₁ by dsimp [w₁]; ring] at this; linarith
            rw [norm_mul, norm_mul] at h_b0
            have : (‖w₁‖ / 2) * (‖w₂‖ / 2) < Real.exp (-domM α) * (‖w₁‖ * ‖w₂‖) := by
              have h1 := mul_lt_mul_of_pos_right hgt2 hw1_pos
              have h2 := mul_le_mul_of_nonneg_right hζ1_ge (norm_nonneg ζ₂)
              linarith
            nlinarith [mul_pos hw1_pos hw2_pos]
          · exfalso
            have hξ2_ge : ‖w₂‖ / 2 ≤ ‖ξ₂‖ := by
              have := norm_sub_norm_le w₂ ζ₂
              rw [show w₂ - ζ₂ = ξ₂ by dsimp [w₂]; ring] at this; linarith
            rw [norm_mul, norm_mul] at h_b1
            have : (‖w₁‖ / 2) * (‖w₂‖ / 2) < Real.exp (-domM α) * (‖w₁‖ * ‖w₂‖) := by
              have hξ2_pos : 0 < ‖ξ₂‖ := norm_pos_iff.mpr (fun h => by
                rw [h, Complex.zero_im] at hξ2'; linarith)
              have h1 := mul_lt_mul_of_pos_right hgt1 hξ2_pos
              have h2 := mul_le_mul_of_nonneg_left hξ2_ge (by positivity : 0 ≤ ‖w₁‖ / 2)
              linarith
            nlinarith [mul_pos hw1_pos hw2_pos]
          · have hζ1_lt : ‖ζ₁‖ ≤ ‖w₁‖ / 2 := by
              rw [norm_mul, norm_mul] at h_b0
              have h1 : ‖ζ₁‖ * (‖w₂‖ / 2) ≤ Real.exp (-domM α) * (‖w₁‖ * ‖w₂‖) :=
                le_trans (mul_le_mul_of_nonneg_left hgt2.le (norm_nonneg _)) h_b0
              have h2 : (‖ζ₁‖ / 2) * ‖w₂‖ ≤ (Real.exp (-domM α) * ‖w₁‖) * ‖w₂‖ := by linarith
              have h3 := le_of_mul_le_mul_right h2 hw2_pos
              have h4 : 2 * Real.exp (-domM α) * ‖w₁‖ ≤ (1 / 2) * ‖w₁‖ :=
                mul_le_mul_of_nonneg_right (by linarith only [heM4]) hw1_pos.le
              linarith only [h3, h4]
            have hξ2_lt : ‖ξ₂‖ ≤ ‖w₂‖ / 2 := by
              rw [norm_mul, norm_mul] at h_b1
              have h1 : (‖w₁‖ / 2) * ‖ξ₂‖ ≤ Real.exp (-domM α) * (‖w₁‖ * ‖w₂‖) :=
                le_trans (mul_le_mul_of_nonneg_right hgt1.le (norm_nonneg _)) h_b1
              have h2 : ‖w₁‖ * (‖ξ₂‖ / 2) ≤ ‖w₁‖ * (Real.exp (-domM α) * ‖w₂‖) := by linarith
              have h3 := le_of_mul_le_mul_left h2 hw1_pos
              have h4 : 2 * Real.exp (-domM α) * ‖w₂‖ ≤ (1 / 2) * ‖w₂‖ :=
                mul_le_mul_of_nonneg_right (by linarith only [heM4]) hw2_pos.le
              linarith only [h3, h4]
            let p' : Equiv.Perm (Fin 3) := p * Equiv.swap 0 1
            have hp'2 : p' 2 = 2 := by
              change p ((Equiv.swap (0 : Fin 3) 1) 2) = 2
              rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp), hp2]
            have hp'0 : invExpMap3 Z (p' 0) = ξ₁ * ξ₂ := by simp [p', hp1]
            have hp'1 : invExpMap3 Z (p' 1) = ζ₁ * ζ₂ := by simp [p', hp0]
            have hp'2v : invExpMap3 Z 2 = (ξ₁ + ζ₁) * (ξ₂ + ζ₂) := by
              rw [add_comm ξ₁ ζ₁, add_comm ξ₂ ζ₂, ← hp2, hp2_val]
            exact hw_main p' hp'2 ξ₁ ξ₂ ζ₁ ζ₂ hξ1' hξ2' hζ1' hζ2' hp'0 hp'1 hp'2v
              (by rwa [add_comm ξ₁ ζ₁]) (by rwa [add_comm ξ₂ ζ₂])
  have h_sub_cc : domW α θc ∩ domZ ⊆ connectedComponentIn (domW α θc ∩ domZ) (domCenter α θc) := by
    intro Z hZ
    obtain ⟨γ, hγ⟩ := h_join Z hZ
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨1, γ.target⟩
      (Set.range_subset_iff.mpr hγ) ⟨0, γ.source⟩
  have h_eq : domW α θc ∩ domZ = connectedComponentIn (domW α θc ∩ domZ) (domCenter α θc) :=
    Set.Subset.antisymm h_sub_cc (connectedComponentIn_subset _ _)
  rw [h_eq]
  exact isPreconnected_connectedComponentIn


end QFT

end
