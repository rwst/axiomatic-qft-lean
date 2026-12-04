import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube
import QFT.Envelope.ThreePoint.BaseCollars
import QFT.Envelope.ThreePoint.SameSignSweep.RotShiftSetup

noncomputable section
namespace QFT
open Complex Real Set Metric Filter Topology

private noncomputable def domRho (α : ℝ) : ℝ :=
  1 - α ^ 2 / 131072

private noncomputable def domK (α : ℝ) : ℕ :=
  Nat.ceil (3 * |Real.log (1 - domRho α)|) + 3

private noncomputable def domA2 (α : ℝ) : ℝ :=
  α / (8 * Real.pi)

private noncomputable def domB2 (α θc : ℝ) : ℝ :=
  (θc - α / 16) / (Real.pi - 5 * α / 16)

private noncomputable def domWsm1 (α : ℝ) : ℝ :=
  α / (16 * Real.pi)

private noncomputable def domWsm2 (α : ℝ) : ℝ :=
  α / (32 * Real.pi)

private noncomputable def domDelta1 (α : ℝ) : ℝ :=
  3 * α / (32 * Real.pi)

private noncomputable def domC2 (α : ℝ) : ℝ :=
  (Real.pi - 5 * α / 16) / Real.pi

private noncomputable def domLa (α : ℝ) (u : ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) *
    arcLogSafe (domA2 α - domDelta1 α) (domA2 α + domDelta1 α)
      (domRho α) (domWsm1 α) (domK α) u

private noncomputable def domLb (α θc : ℝ) (u : ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) *
    arcLogSafe (domB2 α θc - domDelta1 α) (domB2 α θc + domDelta1 α)
      (domRho α) (domWsm1 α) (domK α) u

private noncomputable def domLab (α θc : ℝ) (u : ℂ) : ℂ :=
  domLa α u + domLb α θc u

private noncomputable def domL2 (α θc : ℝ) (u : ℂ) : ℂ :=
  (domC2 α : ℂ) *
    arcLogSafe (domA2 α) (domB2 α θc) (domRho α) (domWsm2 α) (domK α) u

private noncomputable def domGamma (α θc : ℝ) (Z : Fin 3 → ℂ) (u : ℂ) : Fin 3 → ℂ :=
  fun k =>
    if k = 0 then Z 0 - (domLab α θc u - domLab α θc 0)
    else if k = 1 then Z 1 - (domLab α θc u - domLab α θc 0)
    else Z 2 + (domL2 α θc u - domL2 α θc 0)

private lemma domRho_bounds {α : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2) :
    1 / 2 < domRho α ∧ domRho α < 1 := by
  dsimp [domRho]
  have ha2 : 0 < α ^ 2 ∧ α ^ 2 ≤ 1 / 4 := ⟨sq_pos_of_pos hα0, by nlinarith only [hα0, hαh]⟩
  exact ⟨by linarith only [ha2.2], by linarith only [ha2.1]⟩

private lemma domK_bounds (α : ℝ) :
    3 ≤ domK α ∧ 0 < domK α ∧ (3 : ℝ) * |Real.log (1 - domRho α)| ≤ (domK α : ℝ) := by
  have h1 : 3 ≤ domK α := by dsimp [domK]; omega
  have h2 : 0 < domK α := by omega
  have h3 : (3 : ℝ) * |Real.log (1 - domRho α)| ≤ (domK α : ℝ) := by
    dsimp [domK]
    have hc := Nat.le_ceil (3 * |Real.log (1 - domRho α)|)
    push_cast
    linarith only [hc]
  exact ⟨h1, h2, h3⟩

private lemma domParams_bounds {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) :
    0 < domWsm1 α ∧ domWsm1 α ≤ 1 / 2 ∧
    0 < domWsm2 α ∧ domWsm2 α ≤ 1 / 2 ∧
    domWsm1 α < (domA2 α + domDelta1 α) - (domA2 α - domDelta1 α) ∧
    (domA2 α + domDelta1 α) - (domA2 α - domDelta1 α) + domWsm1 α < 1 ∧
    domWsm1 α < (domB2 α θc + domDelta1 α) - (domB2 α θc - domDelta1 α) ∧
    (domB2 α θc + domDelta1 α) - (domB2 α θc - domDelta1 α) + domWsm1 α < 1 ∧
    domWsm2 α < domB2 α θc - domA2 α ∧
    domB2 α θc - domA2 α + domWsm2 α < 1 ∧
    0 < domC2 α ∧ domC2 α < 1 ∧
    7 * α / (16 * Real.pi) < domB2 α θc ∧
    domB2 α θc < 1 - 3 * α / (4 * Real.pi) := by
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hw1_0 : 0 < domWsm1 α := by dsimp [domWsm1]; positivity
  have hw1_h : domWsm1 α ≤ 1 / 2 := by
    dsimp [domWsm1]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hαh, hpi3]
  have hw2_0 : 0 < domWsm2 α := by dsimp [domWsm2]; positivity
  have hw2_h : domWsm2 α ≤ 1 / 2 := by
    dsimp [domWsm2]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hαh, hpi3]
  have hda : (domA2 α + domDelta1 α) - (domA2 α - domDelta1 α) = 6 * α / (32 * Real.pi) := by
    dsimp [domA2, domDelta1]; ring
  have hdb : (domB2 α θc + domDelta1 α) - (domB2 α θc - domDelta1 α) =
      6 * α / (32 * Real.pi) := by
    dsimp [domB2, domDelta1]; ring
  have hw1_lt : domWsm1 α < 6 * α / (32 * Real.pi) := by
    dsimp [domWsm1]
    have hdiv : α / (16 * Real.pi) = 2 * α / (32 * Real.pi) := by ring
    rw [hdiv]
    exact div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
  have h_sum1 : 6 * α / (32 * Real.pi) + domWsm1 α < 1 := by
    dsimp [domWsm1]
    have heq : 6 * α / (32 * Real.pi) + α / (16 * Real.pi) = α / (4 * Real.pi) := by ring
    rw [heq, div_lt_one (by positivity)]
    nlinarith only [hαh, hpi3]
  have hden_pos : 0 < Real.pi - 5 * α / 16 := by linarith only [hαh, hpi3]
  have hb_lo : 7 * α / (16 * Real.pi) < domB2 α θc := by
    dsimp [domB2]
    calc 7 * α / (16 * Real.pi)
        = (7 * α / 16) / Real.pi := by ring
      _ < (θc - α / 16) / Real.pi := div_lt_div_of_pos_right (by linarith only [hθ.1]) Real.pi_pos
      _ ≤ (θc - α / 16) / (Real.pi - 5 * α / 16) := by
          exact div_le_div_of_nonneg_left (by linarith only [hα0, hθ.1]) hden_pos
            (by linarith only [hα0])
  have hb_hi : domB2 α θc < 1 - 3 * α / (4 * Real.pi) := by
    dsimp [domB2]
    have h1 : θc - α / 16 < (Real.pi - 5 * α / 16) - 3 * α / 4 := by
      linarith only [hθ.2]
    have h2 : (θc - α / 16) / (Real.pi - 5 * α / 16) <
        1 - (3 * α / 4) / (Real.pi - 5 * α / 16) := by
      rw [div_lt_iff₀ hden_pos]
      have heq : (1 - (3 * α / 4) / (Real.pi - 5 * α / 16)) * (Real.pi - 5 * α / 16) =
          (Real.pi - 5 * α / 16) - 3 * α / 4 := by
        rw [one_sub_mul, div_mul_cancel₀ _ hden_pos.ne']
      linarith only [h1, heq]
    have h3 : (3 * α / 4) / Real.pi ≤ (3 * α / 4) / (Real.pi - 5 * α / 16) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith only [hα0])
    linarith only [h2, h3, show 3 * α / (4 * Real.pi) = (3 * α / 4) / Real.pi by ring]
  have hw2_lt : domWsm2 α < domB2 α θc - domA2 α := by
    dsimp [domWsm2, domA2]
    have h1 : α / (32 * Real.pi) < 7 * α / (16 * Real.pi) - α / (8 * Real.pi) := by
      have : 7 * α / (16 * Real.pi) - α / (8 * Real.pi) = 10 * α / (32 * Real.pi) := by ring
      rw [this]
      exact div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
    linarith only [h1, hb_lo]
  have h_sum2 : domB2 α θc - domA2 α + domWsm2 α < 1 := by
    have hsub : -(α / (8 * Real.pi)) + α / (32 * Real.pi) < 0 := by
      have : -(α / (8 * Real.pi)) + α / (32 * Real.pi) = -(3 * α) / (32 * Real.pi) := by ring
      rw [this, div_neg_iff]
      right; exact ⟨by linarith only [hα0], by positivity⟩
    have hpos3 : 0 < 3 * α / (4 * Real.pi) := by positivity
    dsimp [domA2, domWsm2]
    linarith only [hb_hi, hsub, hpos3]
  have hc2 : 0 < domC2 α ∧ domC2 α < 1 := by
    dsimp [domC2]
    exact ⟨div_pos hden_pos Real.pi_pos,
      (div_lt_one Real.pi_pos).mpr (by linarith only [hα0])⟩
  refine ⟨hw1_0, hw1_h, hw2_0, hw2_h, ?_, ?_, ?_, ?_, hw2_lt, h_sum2, hc2.1, hc2.2, hb_lo, hb_hi⟩
  · rw [hda]; exact hw1_lt
  · rw [hda]; exact h_sum1
  · rw [hdb]; exact hw1_lt
  · rw [hdb]; exact h_sum1

private lemma dom_err_bounds {α : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2) :
    2 * ((1 - domRho α) / (1 + domRho α)) / Real.sin (Real.pi * (α / (64 * Real.pi))) ≤
      α / 512 ∧
    2 * ((1 - domRho α) / (1 + domRho α)) / Real.sin (Real.pi * (α / (256 * Real.pi))) ≤
      α / 128 := by
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hρ := domRho_bounds hα0 hαh
  have h1ρ : 1 - domRho α = α ^ 2 / 131072 := by dsimp [domRho]; ring
  have h1p : 1 ≤ 1 + domRho α := by linarith only [hρ.1]
  have hratio : (1 - domRho α) / (1 + domRho α) ≤ α ^ 2 / 131072 := by
    rw [h1ρ]
    exact div_le_self (by positivity) h1p
  have hsin1 : α / (32 * Real.pi) ≤ Real.sin (Real.pi * (α / (64 * Real.pi))) := by
    have heq : Real.pi * (α / (64 * Real.pi)) = α / 64 := by field_simp [Real.pi_ne_zero]
    rw [heq]
    have hm := Real.mul_le_sin (by positivity : 0 ≤ α / 64) (by linarith only [hαh, hpi3])
    linarith only [hm, show 2 / Real.pi * (α / 64) = α / (32 * Real.pi) by ring]
  have hsin2 : α / (128 * Real.pi) ≤ Real.sin (Real.pi * (α / (256 * Real.pi))) := by
    have heq : Real.pi * (α / (256 * Real.pi)) = α / 256 := by field_simp [Real.pi_ne_zero]
    rw [heq]
    have hm := Real.mul_le_sin (by positivity : 0 ≤ α / 256) (by linarith only [hαh, hpi3])
    linarith only [hm, show 2 / Real.pi * (α / 256) = α / (128 * Real.pi) by ring]
  have hs1_pos : 0 < α / (32 * Real.pi) := by positivity
  have hs2_pos : 0 < α / (128 * Real.pi) := by positivity
  constructor
  · calc 2 * ((1 - domRho α) / (1 + domRho α)) / Real.sin (Real.pi * (α / (64 * Real.pi)))
        ≤ 2 * (α ^ 2 / 131072) / (α / (32 * Real.pi)) :=
          div_le_div₀ (by positivity) (by linarith only [hratio]) hs1_pos hsin1
      _ = α * Real.pi / 2048 := by field_simp [hα0.ne', Real.pi_ne_zero]; ring
      _ ≤ α / 512 := by nlinarith only [hα0, hpi4]
  · calc 2 * ((1 - domRho α) / (1 + domRho α)) / Real.sin (Real.pi * (α / (256 * Real.pi)))
        ≤ 2 * (α ^ 2 / 131072) / (α / (128 * Real.pi)) :=
          div_le_div₀ (by positivity) (by linarith only [hratio]) hs2_pos hsin2
      _ = α * Real.pi / 512 := by field_simp [hα0.ne', Real.pi_ne_zero]; ring
      _ ≤ α / 128 := by nlinarith only [hα0, hpi4]

private lemma sphere_mem_eq_exp_Ico {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) (a : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    ∃ t ∈ Set.Ico a (a + 1),
      w = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  have hn : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  have harg := Complex.arg_mem_Ioc w
  let t₀ : ℝ := w.arg / (2 * Real.pi)
  have ht0_lo : -(1 / 2) < t₀ := by
    dsimp [t₀]
    rw [lt_div_iff₀ Real.two_pi_pos]
    linarith only [harg.1]
  have ht0_hi : t₀ ≤ 1 / 2 := by
    dsimp [t₀]
    rw [div_le_iff₀ Real.two_pi_pos]
    linarith only [harg.2]
  by_cases hlt : t₀ < a
  · refine ⟨t₀ + 1, ⟨by linarith only [ht0_lo, ha1], by linarith only [hlt]⟩, ?_⟩
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have heq2 : ((2 : ℂ) * (Real.pi : ℂ) * ((t₀ + 1 : ℝ) : ℂ)) * Complex.I =
        ((w.arg : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
      dsimp [t₀]; push_cast; field_simp [Real.pi_ne_zero]
    rw [heq2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simpa [hn] using (Complex.norm_mul_exp_arg_mul_I w).symm
  · refine ⟨t₀, ⟨not_lt.mp hlt, by linarith only [ht0_hi, ha0]⟩, ?_⟩
    have heq : (2 * Real.pi * t₀ : ℝ) = w.arg := by
      dsimp [t₀]; field_simp [Real.pi_ne_zero]
    rw [heq]
    simpa [hn] using (Complex.norm_mul_exp_arg_mul_I w).symm

private lemma domLab_sphere_im_le {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    (domLab α θc w).im ≤ Real.pi / 2 + α / 1024 := by
  have hp := domParams_bounds hα0 hαh hθ
  have hρ := domRho_bounds hα0 hαh
  have hK := domK_bounds α
  have herr := (dom_err_bounds hα0 hαh).1
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have ha0 : 0 < domA2 α - domDelta1 α := by
    dsimp [domA2, domDelta1]
    have : α / (8 * Real.pi) - 3 * α / (32 * Real.pi) = α / (32 * Real.pi) := by ring
    rw [this]; positivity
  have ha1 : domA2 α - domDelta1 α < 1 / 2 := by
    dsimp [domA2, domDelta1]
    have : α / (8 * Real.pi) - 3 * α / (32 * Real.pi) = α / (32 * Real.pi) := by ring
    rw [this, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hαh, hpi3]
  obtain ⟨t, ht, rfl⟩ := sphere_mem_eq_exp_Ico hw (domA2 α - domDelta1 α) ha0 ha1
  have hcb_mem : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ∈ Metric.closedBall (0 : ℂ) 1 :=
    Metric.mem_closedBall.mpr (by rw [dist_zero_right, Complex.norm_exp_ofReal_mul_I])
  have hLa_mem := arcLogSafe_im_mem_Ioo_closedBall hK.2.1 hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
    (by linarith only [hρ.1]) hρ.2 hcb_mem
  have hLb_mem := arcLogSafe_im_mem_Ioo_closedBall hK.2.1 hp.1 hp.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.1 (by linarith only [hρ.1]) hρ.2 hcb_mem
  have him_sum : (domLab α θc (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im =
      (1 / 2) * (arcLogSafe (domA2 α - domDelta1 α) (domA2 α + domDelta1 α) (domRho α)
        (domWsm1 α) (domK α) (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im +
      (1 / 2) * (arcLogSafe (domB2 α θc - domDelta1 α) (domB2 α θc + domDelta1 α) (domRho α)
        (domWsm1 α) (domK α) (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im := by
    rw [domLab, domLa, domLb, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  rw [him_sum]
  let γ₁ : ℝ := α / (64 * Real.pi)
  have hγ1 : 0 < γ₁ := by dsimp [γ₁]; positivity
  let m_ab : ℝ := 72 * α / (256 * Real.pi)
  let m_wrap : ℝ := 1 - 80 * α / (256 * Real.pi)
  have hb_a_hi : (domA2 α + domDelta1 α) + domWsm1 α / 2 + γ₁ < m_ab := by
    dsimp [domA2, domDelta1, domWsm1, γ₁, m_ab]
    have : α / (8 * Real.pi) + 3 * α / (32 * Real.pi) + α / (16 * Real.pi) / 2 +
        α / (64 * Real.pi) = 68 * α / (256 * Real.pi) := by ring
    rw [this]
    exact div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
  have ha_b_lo : m_ab < (domB2 α θc - domDelta1 α) - domWsm1 α / 2 - γ₁ := by
    dsimp [domDelta1, domWsm1, γ₁, m_ab]
    have hb_l : 112 * α / (256 * Real.pi) < domB2 α θc := by
      have heq : 112 * α / (256 * Real.pi) = 7 * α / (16 * Real.pi) := by ring
      rw [heq]; exact hp.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 : (domB2 α θc - 3 * α / (32 * Real.pi)) - α / (16 * Real.pi) / 2 -
        α / (64 * Real.pi) = domB2 α θc - 36 * α / (256 * Real.pi) := by ring
    rw [h1]
    have h2 : 72 * α / (256 * Real.pi) + 36 * α / (256 * Real.pi) =
        108 * α / (256 * Real.pi) := by ring
    have h3 : 108 * α / (256 * Real.pi) < 112 * α / (256 * Real.pi) :=
      div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
    linarith only [hb_l, h2, h3]
  have hb_b_hi : (domB2 α θc + domDelta1 α) + domWsm1 α / 2 + γ₁ < m_wrap := by
    dsimp [domDelta1, domWsm1, γ₁, m_wrap]
    have hb_u : domB2 α θc < 1 - 192 * α / (256 * Real.pi) := by
      have heq : 192 * α / (256 * Real.pi) = 3 * α / (4 * Real.pi) := by ring
      rw [heq]; exact hp.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h1 : domB2 α θc + 3 * α / (32 * Real.pi) + α / (16 * Real.pi) / 2 +
        α / (64 * Real.pi) = domB2 α θc + 36 * α / (256 * Real.pi) := by ring
    rw [h1]
    have h2 : 1 - 192 * α / (256 * Real.pi) + 36 * α / (256 * Real.pi) =
        1 - 156 * α / (256 * Real.pi) := by ring
    have h3 : 80 * α / (256 * Real.pi) < 156 * α / (256 * Real.pi) :=
      div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
    linarith only [hb_u, h2, h3]
  have ha_a_wrap : m_wrap < (domA2 α - domDelta1 α) - domWsm1 α / 2 + 1 - γ₁ := by
    dsimp [domA2, domDelta1, domWsm1, γ₁, m_wrap]
    have h1 : α / (8 * Real.pi) - 3 * α / (32 * Real.pi) - α / (16 * Real.pi) / 2 + 1 -
        α / (64 * Real.pi) = 1 - 4 * α / (256 * Real.pi) := by ring
    rw [h1]
    have h2 : 4 * α / (256 * Real.pi) < 80 * α / (256 * Real.pi) :=
      div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
    linarith only [h2]
  by_cases h_mid : m_ab < t ∧ t < m_wrap
  · have h_out := arcLogSafe_im_le_outside (t := t) hK.2.1 hp.1 hp.2.2.2.2.1
      (by linarith only [hρ.1]) hρ.2 hγ1 (by linarith only [hb_a_hi, h_mid.1])
      (by linarith only [ha_a_wrap, h_mid.2])
    have h_bnd : (arcLogSafe (domA2 α - domDelta1 α) (domA2 α + domDelta1 α) (domRho α)
        (domWsm1 α) (domK α) (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im ≤
        α / 512 := le_trans h_out herr
    linarith only [h_bnd, hLb_mem.2]
  · have hLb_out : (arcLogSafe (domB2 α θc - domDelta1 α) (domB2 α θc + domDelta1 α)
        (domRho α) (domWsm1 α) (domK α)
        (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im ≤ α / 512 := by
      rcases le_or_gt m_wrap t with ht_hi | ht_lo
      · have h_out := arcLogSafe_im_le_outside (t := t) hK.2.1 hp.1 hp.2.2.2.2.2.2.1
          (by linarith only [hρ.1]) hρ.2 hγ1 (by linarith only [hb_b_hi, ht_hi])
          (by linarith only [ht.2, ha_b_lo, hb_a_hi, hp.1, hp.2.2.2.2.1, hγ1])
        exact le_trans h_out herr
      · have ht_le : t ≤ m_ab := by
          by_contra hgt
          exact h_mid ⟨not_le.mp hgt, ht_lo⟩
        have hper : Complex.exp ((2 * Real.pi * (t + 1) : ℝ) * Complex.I) =
            Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
          have heq : ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
              ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
            push_cast; ring
          rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have hm_wrap_lt : m_wrap < 1 := by
          dsimp [m_wrap]; linarith only [show 0 < 80 * α / (256 * Real.pi) by positivity]
        have hbb_lt_one : (domB2 α θc + domDelta1 α) + domWsm1 α / 2 + γ₁ < 1 :=
          lt_trans hb_b_hi hm_wrap_lt
        rw [← hper]
        have h_out := arcLogSafe_im_le_outside (t := t + 1) hK.2.1 hp.1 hp.2.2.2.2.2.2.1
          (by linarith only [hρ.1]) hρ.2 hγ1
          (by linarith only [hbb_lt_one, ht.1, ha0])
          (by linarith only [ht_le, ha_b_lo])
        exact le_trans h_out herr
    linarith only [hLb_out, hLa_mem.2]

private lemma domLab_im_bounds_closedBall {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    0 < (domLab α θc u).im ∧ (domLab α θc u).im ≤ Real.pi / 2 + α / 1024 := by
  have hp := domParams_bounds hα0 hαh hθ
  have hρ := domRho_bounds hα0 hαh
  have hK := domK_bounds α
  have hLa := arcLogSafe_im_mem_Ioo_closedBall hK.2.1 hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1
    (by linarith only [hρ.1]) hρ.2 hu
  have hLb := arcLogSafe_im_mem_Ioo_closedBall hK.2.1 hp.1 hp.2.2.2.2.2.2.1
    hp.2.2.2.2.2.2.2.1 (by linarith only [hρ.1]) hρ.2 hu
  have h_pos : 0 < (domLab α θc u).im := by
    rw [domLab, domLa, domLb, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    linarith only [hLa.1, hLb.1]
  have hR : 1 < (domRho α)⁻¹ := (one_lt_inv₀ (by linarith only [hρ.1])).mpr hρ.2
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) (domRho α)⁻¹ :=
    Metric.closedBall_subset_ball hR
  have hdiff_lab : DifferentiableOn ℂ (domLab α θc) (Metric.ball (0 : ℂ) (domRho α)⁻¹) := by
    have ha := (differentiableOn_arcLogSafe (domA2 α - domDelta1 α) (domA2 α + domDelta1 α)
      (by linarith only [hρ.1]) (domWsm1 α) (domK α)).const_mul ((1 / 2 : ℝ) : ℂ)
    have hb := (differentiableOn_arcLogSafe (domB2 α θc - domDelta1 α)
      (domB2 α θc + domDelta1 α) (by linarith only [hρ.1]) (domWsm1 α) (domK α)).const_mul
      ((1 / 2 : ℝ) : ℂ)
    exact ha.add hb
  have hg : DiffContOnCl ℂ (fun z => Complex.exp (-Complex.I * domLab α θc z))
      (Metric.ball (0 : ℂ) 1) := by
    have hd := Complex.differentiable_exp.comp_differentiableOn
      ((differentiableOn_const (-Complex.I)).mul (hdiff_lab.mono hsub))
    exact (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  obtain ⟨w, hw_fr, hw_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    Metric.isBounded_ball (Metric.nonempty_ball.mpr zero_lt_one) hg
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hw_fr
  have hcl : u ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rwa [closure_ball (0 : ℂ) one_ne_zero]
  have hle_norm : ‖Complex.exp (-Complex.I * domLab α θc u)‖ ≤
      ‖Complex.exp (-Complex.I * domLab α θc w)‖ := hw_max hcl
  have hre_negI : ∀ z : ℂ, (-Complex.I * z).re = z.im := fun z => by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, Complex.norm_exp, hre_negI, hre_negI, Real.exp_le_exp] at hle_norm
  exact ⟨h_pos, le_trans hle_norm (domLab_sphere_im_le hα0 hαh hθ hw_fr)⟩

private lemma domL2_im_bounds_closedBall {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    (domL2 α θc u).im ∈ Ioo 0 (Real.pi - 5 * α / 16) := by
  rcases domParams_bounds hα0 hαh hθ with
    ⟨_, _, hw2_0, _, _, _, _, _, h2_w, h2_s, hc2_0, _, _, _⟩
  have hρ := domRho_bounds hα0 hαh
  have hK := domK_bounds α
  have hL := arcLogSafe_im_mem_Ioo_closedBall hK.2.1 hw2_0 h2_w h2_s
    (by linarith only [hρ.1]) hρ.2 hu
  have him : (domL2 α θc u).im = domC2 α *
      (arcLogSafe (domA2 α) (domB2 α θc) (domRho α) (domWsm2 α) (domK α) u).im := by
    rw [domL2, Complex.im_ofReal_mul]
  have hc_pi : domC2 α * Real.pi = Real.pi - 5 * α / 16 := by
    dsimp [domC2]; field_simp [Real.pi_ne_zero]
  rw [him]
  exact ⟨mul_pos hc2_0 hL.1, by
    calc domC2 α * (arcLogSafe (domA2 α) (domB2 α θc) (domRho α) (domWsm2 α) (domK α) u).im
        < domC2 α * Real.pi := mul_lt_mul_of_pos_left hL.2 hc2_0
      _ = Real.pi - 5 * α / 16 := hc_pi⟩

private lemma domLab_zero_eq {α θc : ℝ} :
    (domLab α θc 0).re = 0 ∧ (domLab α θc 0).im = 3 * α / 16 := by
  have hK := domK_bounds α
  have h1 := arcLogSafe_zero (domA2 α - domDelta1 α) (domA2 α + domDelta1 α)
    (domRho α) (domWsm1 α) hK.2.1
  have h2 := arcLogSafe_zero (domB2 α θc - domDelta1 α) (domB2 α θc + domDelta1 α)
    (domRho α) (domWsm1 α) hK.2.1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [domLab, domLa, domLb, h1, h2]
  have him_eq : (1 / 2 : ℝ) * (((domA2 α + domDelta1 α) - (domA2 α - domDelta1 α)) * Real.pi) +
      (1 / 2 : ℝ) * (((domB2 α θc + domDelta1 α) - (domB2 α θc - domDelta1 α)) * Real.pi) =
      3 * α / 16 := by
    dsimp [domDelta1]; field_simp [hpi]; ring
  have hc_mul : ∀ x : ℝ, Complex.I * ((x : ℂ) * (Real.pi : ℂ)) =
      ((x * Real.pi : ℝ) : ℂ) * Complex.I := fun x => by
    push_cast; ring
  rw [hc_mul, hc_mul]
  constructor
  · simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · simpa [Complex.add_im, Complex.im_ofReal_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, one_mul, zero_add] using him_eq

private lemma domL2_zero_eq {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2) :
    (domL2 α θc 0).re = 0 ∧
    θc - 3 * α / 16 ≤ (domL2 α θc 0).im ∧
    (domL2 α θc 0).im ≤ θc - 3 * α / 16 + α / 128 := by
  have hK := domK_bounds α
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have hden_ne : Real.pi - 5 * α / 16 ≠ 0 := by linarith only [hαh, hpi3]
  have h1 := arcLogSafe_zero (domA2 α) (domB2 α θc) (domRho α) (domWsm2 α) hK.2.1
  rw [domL2, h1]
  have hc_mul : Complex.I * (((domB2 α θc - domA2 α : ℝ) : ℂ) * (Real.pi : ℂ)) =
      (((domB2 α θc - domA2 α) * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hc_mul]
  have him : (((domC2 α : ℂ) * ((((domB2 α θc - domA2 α) * Real.pi : ℝ) : ℂ) *
      Complex.I))).im = θc - 3 * α / 16 + 5 * α ^ 2 / (128 * Real.pi) := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_re, mul_one, zero_mul, add_zero, sub_zero]
    have hcb : domC2 α * domB2 α θc * Real.pi = θc - α / 16 := by
      dsimp [domC2, domB2]
      rw [mul_comm ((Real.pi - 5 * α / 16) / Real.pi), div_mul_div_cancel₀ hden_ne,
        div_mul_cancel₀ _ Real.pi_ne_zero]
    have hca : domC2 α * domA2 α * Real.pi = α / 8 - 5 * α ^ 2 / (128 * Real.pi) := by
      dsimp [domC2, domA2]
      field_simp [Real.pi_ne_zero]; ring
    linarith only [hcb, hca, show domC2 α * ((domB2 α θc - domA2 α) * Real.pi) =
      domC2 α * domB2 α θc * Real.pi - domC2 α * domA2 α * Real.pi by ring]
  have hrem0 : 0 ≤ 5 * α ^ 2 / (128 * Real.pi) := by positivity
  have hrem1 : 5 * α ^ 2 / (128 * Real.pi) ≤ α / 128 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hα0, hαh, hpi3]
  refine ⟨?_, ?_, ?_⟩
  · simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · linarith only [him, hrem0]
  · linarith only [him, hrem1]

private lemma domLab_re_abs_le {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    |(domLab α θc u).re| ≤ 12 + 2 * |Real.log (α / (16 * Real.pi))| := by
  rcases domParams_bounds hα0 hαh hθ with ⟨hw1_0, hw1_h, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hρ := domRho_bounds hα0 hαh
  have hK := domK_bounds α
  have ha := arcLogSafe_re_abs_le hK.1 hw1_0 hw1_h hρ.1 hρ.2 hK.2.2 hu
    (a := domA2 α - domDelta1 α) (b := domA2 α + domDelta1 α)
  have hb := arcLogSafe_re_abs_le hK.1 hw1_0 hw1_h hρ.1 hρ.2 hK.2.2 hu
    (a := domB2 α θc - domDelta1 α) (b := domB2 α θc + domDelta1 α)
  have hre : (domLab α θc u).re = (1 / 2) *
      (arcLogSafe (domA2 α - domDelta1 α) (domA2 α + domDelta1 α) (domRho α)
        (domWsm1 α) (domK α) u).re + (1 / 2) *
      (arcLogSafe (domB2 α θc - domDelta1 α) (domB2 α θc + domDelta1 α) (domRho α)
        (domWsm1 α) (domK α) u).re := by
    rw [domLab, domLa, domLb, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [hre]
  have h1 := abs_add_le
    ((1 / 2) * (arcLogSafe (domA2 α - domDelta1 α) (domA2 α + domDelta1 α) (domRho α)
      (domWsm1 α) (domK α) u).re)
    ((1 / 2) * (arcLogSafe (domB2 α θc - domDelta1 α) (domB2 α θc + domDelta1 α) (domRho α)
      (domWsm1 α) (domK α) u).re)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
  dsimp [domWsm1] at h1 ha hb ⊢
  linarith only [h1, ha, hb]

private lemma domL2_re_abs_le {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    |(domL2 α θc u).re| ≤ 12 + 2 * |Real.log (α / (32 * Real.pi))| := by
  rcases domParams_bounds hα0 hαh hθ with
    ⟨_, _, hw2_0, hw2_h, _, _, _, _, _, _, hc2_0, hc2_1, _, _⟩
  have hρ := domRho_bounds hα0 hαh
  have hK := domK_bounds α
  have hl := arcLogSafe_re_abs_le hK.1 hw2_0 hw2_h hρ.1 hρ.2 hK.2.2 hu
    (a := domA2 α) (b := domB2 α θc)
  rw [domL2, Complex.re_ofReal_mul, abs_mul, abs_of_pos hc2_0]
  have hle : domC2 α * |(arcLogSafe (domA2 α) (domB2 α θc) (domRho α) (domWsm2 α)
      (domK α) u).re| ≤ 1 * |(arcLogSafe (domA2 α) (domB2 α θc) (domRho α)
      (domWsm2 α) (domK α) u).re| :=
    mul_le_mul_of_nonneg_right hc2_1.le (abs_nonneg _)
  dsimp [domWsm2] at hle hl ⊢
  linarith only [hle, hl]

private lemma domGamma_re_and_im_bounds {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) {Z : Fin 3 → ℂ} (hZ : Z ∈ domW α θc)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    max (domGamma α θc Z u 0).re (domGamma α θc Z u 1).re + domDelta α ≤
      (domGamma α θc Z u 2).re ∧
    (domGamma α θc Z u 0).im ∈ Ioo (-Real.pi + α / 16) (Real.pi - 9 * α / 16) ∧
    (domGamma α θc Z u 1).im ∈ Ioo (-Real.pi + α / 16) (Real.pi - 9 * α / 16) ∧
    (domGamma α θc Z u 2).im ∈ Ioo (α / 16) (Real.pi - α / 16) ∧
    domGamma α θc Z u ∈ TubeDomain logStripBase3 := by
  have hLab_im := domLab_im_bounds_closedBall hα0 hαh hθ hu
  have hL2_im := domL2_im_bounds_closedBall hα0 hαh hθ hu
  have hLab0 := domLab_zero_eq (α := α) (θc := θc)
  have hL20 := domL2_zero_eq (θc := θc) hα0 hαh
  have hLab_re := abs_le.mp (domLab_re_abs_le hα0 hαh hθ hu)
  have hL2_re := abs_le.mp (domL2_re_abs_le hα0 hαh hθ hu)
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have h0re : (domGamma α θc Z u 0).re ≤
      (Z 0).re + (12 + 2 * |Real.log (α / (16 * Real.pi))|) := by
    simp only [domGamma, ↓reduceIte, Complex.sub_re, hLab0.1, sub_zero]
    linarith only [hLab_re.1]
  have h1re : (domGamma α θc Z u 1).re ≤
      (Z 1).re + (12 + 2 * |Real.log (α / (16 * Real.pi))|) := by
    simp only [domGamma, one_ne_zero, ↓reduceIte, Complex.sub_re, hLab0.1, sub_zero]
    linarith only [hLab_re.1]
  have h2re : (Z 2).re - (12 + 2 * |Real.log (α / (32 * Real.pi))|) ≤
      (domGamma α θc Z u 2).re := by
    simp only [domGamma, Fin.reduceEq, ↓reduceIte, Complex.add_re, Complex.sub_re, hL20.1,
      sub_zero]
    linarith only [hL2_re.1]
  have hZre0 : (Z 0).re + domM α < (Z 2).re :=
    lt_of_le_of_lt (add_le_add (le_max_left (Z 0).re (Z 1).re) le_rfl) hZ.2.2.2.2
  have hZre1 : (Z 1).re + domM α < (Z 2).re :=
    lt_of_le_of_lt (add_le_add (le_max_right (Z 0).re (Z 1).re) le_rfl) hZ.2.2.2.2
  have hM_def : domM α = domDelta α + 32 + 2 * |Real.log (α / (16 * Real.pi))| +
      2 * |Real.log (α / (32 * Real.pi))| := rfl
  have hdom_re : max (domGamma α θc Z u 0).re (domGamma α θc Z u 1).re + domDelta α ≤
      (domGamma α θc Z u 2).re := by
    refine add_le_of_le_sub_right (max_le ?_ ?_)
    · linarith only [h0re, h2re, hZre0, hM_def]
    · linarith only [h1re, h2re, hZre1, hM_def]
  have h0im_eq : (domGamma α θc Z u 0).im = (Z 0).im + 3 * α / 16 - (domLab α θc u).im := by
    simp only [domGamma, ↓reduceIte, Complex.sub_im, hLab0.2]; ring
  have h1im_eq : (domGamma α θc Z u 1).im = (Z 1).im + 3 * α / 16 - (domLab α θc u).im := by
    simp only [domGamma, one_ne_zero, ↓reduceIte, Complex.sub_im, hLab0.2]; ring
  have h2im_eq : (domGamma α θc Z u 2).im = (Z 2).im - (domL2 α θc 0).im + (domL2 α θc u).im := by
    simp only [domGamma, Fin.reduceEq, ↓reduceIte, Complex.add_im, Complex.sub_im]; ring
  have h2_abs := abs_lt.mp hZ.2.2.2.1
  have h0im : (domGamma α θc Z u 0).im ∈ Ioo (-Real.pi + α / 16) (Real.pi - 9 * α / 16) := by
    rw [h0im_eq]
    exact ⟨by linarith only [hZ.1.1, hLab_im.2, hα0, hαh, hpi3],
      by linarith only [hZ.1.2, hLab_im.1]⟩
  have h1im : (domGamma α θc Z u 1).im ∈ Ioo (-Real.pi + α / 16) (Real.pi - 9 * α / 16) := by
    rw [h1im_eq]
    exact ⟨by linarith only [hZ.2.1.1, hLab_im.2, hα0, hαh, hpi3],
      by linarith only [hZ.2.1.2, hLab_im.1]⟩
  have h2im : (domGamma α θc Z u 2).im ∈ Ioo (α / 16) (Real.pi - α / 16) := by
    rw [h2im_eq]
    exact ⟨by linarith only [h2_abs.1, hL20.2.2, hL2_im.1, hα0],
      by linarith only [h2_abs.2, hL20.2.1, hL2_im.2]⟩
  have hstrip : domGamma α θc Z u ∈ TubeDomain logStripBase3 := fun k => by
    fin_cases k <;> dsimp
    · exact abs_lt.mpr ⟨by linarith only [h0im.1, hα0], by linarith only [h0im.2, hα0]⟩
    · exact abs_lt.mpr ⟨by linarith only [h1im.1, hα0], by linarith only [h1im.2, hα0]⟩
    · exact abs_lt.mpr ⟨by linarith only [h2im.1, hα0, hpi3], by linarith only [h2im.2, hα0]⟩
  exact ⟨hdom_re, h0im, h1im, h2im, hstrip⟩

private lemma domGamma_closedBall {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) {Z : Fin 3 → ℂ} (hZ : Z ∈ domB0 α θc)
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    domGamma α θc Z u ∈ domZ := by
  have hB := domGamma_re_and_im_bounds hα0 hαh hθ hZ.1 hu
  have hLab_im := domLab_im_bounds_closedBall hα0 hαh hθ hu
  have hLab0 := domLab_zero_eq (α := α) (θc := θc)
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have h0im : (domGamma α θc Z u 0).im ∈
      Ioo (-(Real.pi / 2) + 5 * α / 16 - α / 1024) (7 * α / 16) := by
    simp only [domGamma, ↓reduceIte, Complex.sub_im, hLab0.2]
    exact ⟨by linarith only [hZ.2.1.1, hLab_im.2], by linarith only [hZ.2.1.2, hLab_im.1]⟩
  have h1im : (domGamma α θc Z u 1).im ∈
      Ioo (-(Real.pi / 2) + 5 * α / 16 - α / 1024) (7 * α / 16) := by
    simp only [domGamma, one_ne_zero, ↓reduceIte, Complex.sub_im, hLab0.2]
    exact ⟨by linarith only [hZ.2.2.1, hLab_im.2], by linarith only [hZ.2.2.2, hLab_im.1]⟩
  have h0abs : |(domGamma α θc Z u 0).im| < Real.pi / 2 - α / 4 :=
    abs_lt.mpr ⟨by linarith only [h0im.1, hα0], by linarith only [h0im.2, hαh, hpi3]⟩
  have h1abs : |(domGamma α θc Z u 1).im| < Real.pi / 2 - α / 4 :=
    abs_lt.mpr ⟨by linarith only [h1im.1, hα0], by linarith only [h1im.2, hαh, hpi3]⟩
  have h2abs : |(domGamma α θc Z u 2).im| < Real.pi - α / 16 :=
    abs_lt.mpr ⟨by linarith only [hB.2.2.2.1.1, hα0, hpi3], hB.2.2.2.1.2⟩
  have hball : domGamma α θc Z u ∈ TubeDomain ballXBase3 := by
    refine ⟨hB.2.2.2.2, ?_⟩
    dsimp [TubeDomain, ballXBase3]
    linarith only [h0abs, h1abs, h2abs, hα0]
  exact ⟨hB.2.2.2.2, mem_m5D1Domain3_of_ballX hball⟩

private lemma domGamma_sphere {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) {Z : Fin 3 → ℂ} (hZ : Z ∈ domW α θc)
    {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) 1) :
    domGamma α θc Z u ∈ domZ := by
  have hu_cb : u ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hu
  have hB := domGamma_re_and_im_bounds hα0 hαh hθ hZ hu_cb
  have hLab_im := domLab_im_bounds_closedBall hα0 hαh hθ hu_cb
  have hLab0 := domLab_zero_eq (α := α) (θc := θc)
  have hL20 := domL2_zero_eq (θc := θc) hα0 hαh
  have h2_abs := abs_lt.mp hZ.2.2.2.1
  have hpi3 : Real.pi > 3 := Real.pi_gt_three
  have h0im_eq : (domGamma α θc Z u 0).im = (Z 0).im + 3 * α / 16 - (domLab α θc u).im := by
    simp only [domGamma, ↓reduceIte, Complex.sub_im, hLab0.2]; ring
  have h1im_eq : (domGamma α θc Z u 1).im = (Z 1).im + 3 * α / 16 - (domLab α θc u).im := by
    simp only [domGamma, one_ne_zero, ↓reduceIte, Complex.sub_im, hLab0.2]; ring
  have h2im_eq : (domGamma α θc Z u 2).im = (Z 2).im - (domL2 α θc 0).im + (domL2 α θc u).im := by
    simp only [domGamma, Fin.reduceEq, ↓reduceIte, Complex.add_im, Complex.sub_im]; ring
  have h2_pos_abs : |(domGamma α θc Z u 2).im| < Real.pi - α / 16 :=
    abs_lt.mpr ⟨by linarith only [hB.2.2.2.1.1, hα0, hpi3], hB.2.2.2.1.2⟩
  by_cases hneg_01 : (domGamma α θc Z u 0).im ≤ 0 ∨ (domGamma α θc Z u 1).im ≤ 0
  · have hsum_01 : |(domGamma α θc Z u 0).im| + |(domGamma α θc Z u 1).im| <
        Real.pi - 3 * α / 8 + α / 512 := by
      rcases hneg_01 with h0le | h1le
      · have h0a : |(domGamma α θc Z u 0).im| < (domLab α θc u).im - 3 * α / 16 := by
          rw [abs_of_nonpos h0le, h0im_eq]; linarith only [hZ.1.1]
        rcases le_or_gt (domGamma α θc Z u 1).im 0 with h1le | h1gt
        · have h1a : |(domGamma α θc Z u 1).im| < (domLab α θc u).im - 3 * α / 16 := by
            rw [abs_of_nonpos h1le, h1im_eq]; linarith only [hZ.2.1.1]
          linarith only [h0a, h1a, hLab_im.2]
        · have h1a : |(domGamma α θc Z u 1).im| <
              Real.pi - 9 * α / 16 - (domLab α θc u).im := by
            rw [abs_of_pos h1gt, h1im_eq]; linarith only [hZ.2.1.2]
          linarith only [h0a, h1a, hα0]
      · have h1a : |(domGamma α θc Z u 1).im| < (domLab α θc u).im - 3 * α / 16 := by
          rw [abs_of_nonpos h1le, h1im_eq]; linarith only [hZ.2.1.1]
        rcases le_or_gt (domGamma α θc Z u 0).im 0 with h0le | h0gt
        · have h0a : |(domGamma α θc Z u 0).im| < (domLab α θc u).im - 3 * α / 16 := by
            rw [abs_of_nonpos h0le, h0im_eq]; linarith only [hZ.1.1]
          linarith only [h0a, h1a, hLab_im.2]
        · have h0a : |(domGamma α θc Z u 0).im| <
              Real.pi - 9 * α / 16 - (domLab α θc u).im := by
            rw [abs_of_pos h0gt, h0im_eq]; linarith only [hZ.1.2]
          linarith only [h0a, h1a, hα0]
    have hball : domGamma α θc Z u ∈ TubeDomain ballXBase3 :=
      ⟨hB.2.2.2.2, by dsimp [TubeDomain, ballXBase3]; linarith only [hsum_01, h2_pos_abs, hα0]⟩
    exact ⟨hB.2.2.2.2, mem_m5D1Domain3_of_ballX hball⟩
  · push Not at hneg_01
    rcases domParams_bounds hα0 hαh hθ with
      ⟨hw1_0, _, hw2_0, _, ha_w, ha_s, hb_w, hb_s, h2_w, h2_s, hc2_0, hc2_1, hb_l0, hb_u0⟩
    have hρ := domRho_bounds hα0 hαh
    have hK := domK_bounds α
    have herr := dom_err_bounds hα0 hαh
    have ha0 : 0 < domA2 α - domDelta1 α := by
      dsimp [domA2, domDelta1]
      have : α / (8 * Real.pi) - 3 * α / (32 * Real.pi) = α / (32 * Real.pi) := by ring
      rw [this]; positivity
    have ha1 : domA2 α - domDelta1 α < 1 / 2 := by
      dsimp [domA2, domDelta1]
      have : α / (8 * Real.pi) - 3 * α / (32 * Real.pi) = α / (32 * Real.pi) := by ring
      rw [this, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hαh, hpi3]
    obtain ⟨t, ht, rfl⟩ := sphere_mem_eq_exp_Ico hu (domA2 α - domDelta1 α) ha0 ha1
    let γ₂ : ℝ := α / (256 * Real.pi)
    have hγ2 : 0 < γ₂ := by dsimp [γ₂]; positivity
    let a₂_lo : ℝ := domA2 α - domWsm2 α / 2 - γ₂
    let a₂_hi : ℝ := domA2 α + domWsm2 α / 2 + γ₂
    let b₂_lo : ℝ := domB2 α θc - domWsm2 α / 2 - γ₂
    let b₂_hi : ℝ := domB2 α θc + domWsm2 α / 2 + γ₂
    have h_ord1 : domA2 α - domDelta1 α < a₂_lo := by
      dsimp [a₂_lo, domDelta1, domWsm2, γ₂]
      have h1 : 3 * α / (32 * Real.pi) = 24 * α / (256 * Real.pi) := by ring
      have h2 : α / (32 * Real.pi) / 2 + α / (256 * Real.pi) = 5 * α / (256 * Real.pi) := by ring
      have h3 : 5 * α / (256 * Real.pi) < 24 * α / (256 * Real.pi) :=
        div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
      linarith only [h1, h2, h3]
    have h_ord2 : a₂_hi < b₂_lo := by
      dsimp [a₂_hi, b₂_lo, domA2, domWsm2, γ₂]
      have hb_l : 112 * α / (256 * Real.pi) < domB2 α θc := by
        have heq : 112 * α / (256 * Real.pi) = 7 * α / (16 * Real.pi) := by ring
        rw [heq]; exact hb_l0
      have h1 : α / (8 * Real.pi) + α / (32 * Real.pi) / 2 + α / (256 * Real.pi) =
          37 * α / (256 * Real.pi) := by ring
      have h2 : α / (32 * Real.pi) / 2 + α / (256 * Real.pi) = 5 * α / (256 * Real.pi) := by ring
      have h3 : 37 * α / (256 * Real.pi) + 5 * α / (256 * Real.pi) < 112 * α / (256 * Real.pi) := by
        have heq : 37 * α / (256 * Real.pi) + 5 * α / (256 * Real.pi) =
            42 * α / (256 * Real.pi) := by ring
        rw [heq]
        exact div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
      linarith only [hb_l, h1, h2, h3]
    have h_ord3 : b₂_hi < domA2 α - domDelta1 α + 1 := by
      dsimp [b₂_hi, domB2, domA2, domDelta1, domWsm2, γ₂]
      have hb_u : domB2 α θc < 1 - 192 * α / (256 * Real.pi) := by
        have heq : 192 * α / (256 * Real.pi) = 3 * α / (4 * Real.pi) := by ring
        rw [heq]; exact hb_u0
      have h1 : α / (32 * Real.pi) / 2 + α / (256 * Real.pi) = 5 * α / (256 * Real.pi) := by ring
      have h2 : α / (8 * Real.pi) - 3 * α / (32 * Real.pi) = α / (32 * Real.pi) := by ring
      have h3 : 5 * α / (256 * Real.pi) < 192 * α / (256 * Real.pi) + α / (32 * Real.pi) := by
        have : 192 * α / (256 * Real.pi) + α / (32 * Real.pi) = 200 * α / (256 * Real.pi) := by
          ring
        rw [this]
        exact div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
      dsimp [domB2] at hb_u
      linarith only [hb_u, h1, h2, h3]
    by_cases h_in : a₂_hi ≤ t ∧ t ≤ b₂_lo
    · have hL2_in := arcLogSafe_im_ge_inside (t := t) hK.2.1 hw2_0 h2_s
        (by linarith only [hρ.1]) hρ.2 hγ2 h_in.1 h_in.2
      have hL2_lo : (domL2 α θc (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im ≥
          Real.pi - 5 * α / 16 - α / 128 := by
        rw [domL2, Complex.im_ofReal_mul]
        have h1 : (Real.pi - α / 128) ≤
            (arcLogSafe (domA2 α) (domB2 α θc) (domRho α) (domWsm2 α) (domK α)
              (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im :=
          le_trans (by linarith only [herr.2]) hL2_in
        have hc_mul := mul_le_mul_of_nonneg_left h1 hc2_0.le
        have hc_eq : domC2 α * Real.pi = Real.pi - 5 * α / 16 := by
          dsimp [domC2]; field_simp [Real.pi_ne_zero]
        have hc_err : domC2 α * (α / 128) ≤ 1 * (α / 128) :=
          mul_le_mul_of_nonneg_right hc2_1.le (by positivity)
        linarith only [hc_mul, hc_eq, hc_err, show domC2 α * (Real.pi - α / 128) =
          domC2 α * Real.pi - domC2 α * (α / 128) by ring]
      have h2_ge : Real.pi - α / 4 - α / 128 <
          (domGamma α θc Z (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) 2).im := by
        rw [h2im_eq]
        linarith only [h2_abs.1, hL20.2.2, hL2_lo, hα0]
      have hΔ : 4 ≤ domDelta α := domDelta_ge_four hα0 hαh
      have hm_err : 32 * Real.exp (-domDelta α) ≤ α / 32 := by
        have he := exp_neg_domDelta_le hα0
        have he4 : Real.exp (-4 : ℝ) < 1 / 50 := exp_neg_four_lt
        nlinarith only [he, he4, hα0]
      refine ⟨hB.2.2.2.2, mem_m5D1Domain3_of_invariantPermutedTube3
        (mem_invariantPermutedTube3_of_dom hB.2.2.2.2 hΔ (by linarith only [hα0]) hm_err hB.1
          ?_ ?_ ?_ ?_)⟩
      · intro k
        fin_cases k <;> dsimp
        · exact ⟨by linarith only [hB.2.1.1, hα0], by linarith only [hB.2.1.2, hα0]⟩
        · exact ⟨by linarith only [hB.2.2.1.1, hα0], by linarith only [hB.2.2.1.2, hα0]⟩
        · exact ⟨by linarith only [hB.2.2.2.1.1, hα0, hpi3], by linarith only [hB.2.2.2.1.2, hα0]⟩
      · exact abs_lt.mpr ⟨by linarith only [hneg_01.2, hB.2.2.2.1.2, hα0],
          by linarith only [hB.2.2.1.2, hB.2.2.2.1.1, hα0]⟩
      · exact abs_lt.mpr ⟨by linarith only [hB.2.2.2.1.1, hB.2.1.2, hα0],
          by linarith only [hB.2.2.2.1.2, hneg_01.1, hα0]⟩
      · exact abs_lt.mpr ⟨by linarith only [hneg_01.1, hneg_01.2, hB.2.2.2.1.2, hα0],
          by linarith only [hB.2.1.2, hB.2.2.1.2, h2_ge, hα0]⟩
    · by_cases h_out : t ≤ a₂_lo ∨ b₂_hi ≤ t
      · have hL2_le : (domL2 α θc (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im ≤
            α / 128 := by
          rw [domL2, Complex.im_ofReal_mul]
          have h_le1 : (arcLogSafe (domA2 α) (domB2 α θc) (domRho α) (domWsm2 α) (domK α)
              (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im ≤ α / 128 := by
            rcases h_out with htl | hth
            · have hper : Complex.exp ((2 * Real.pi * (t + 1) : ℝ) * Complex.I) =
                  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
                have heq : ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
                    ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
                  push_cast; ring
                rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
              rw [← hper]
              have h_o := arcLogSafe_im_le_outside (t := t + 1) hK.2.1 hw2_0 h2_w
                (by linarith only [hρ.1]) hρ.2 hγ2
                (by dsimp [b₂_hi] at h_ord3; linarith only [ht.1, h_ord3, h2_abs.1, h_ord1, h_ord2])
                (by dsimp [a₂_lo] at htl; linarith only [htl])
              exact le_trans h_o herr.2
            · have h_o := arcLogSafe_im_le_outside (t := t) hK.2.1 hw2_0 h2_w
                (by linarith only [hρ.1]) hρ.2 hγ2
                (by dsimp [b₂_hi] at hth; exact hth)
                (by dsimp [a₂_lo] at h_ord1; linarith only [ht.2, h_ord1, hα0])
              exact le_trans h_o herr.2
          have hc_mul := mul_le_mul_of_nonneg_left h_le1 hc2_0.le
          have hc_le1 : domC2 α * (α / 128) ≤ 1 * (α / 128) :=
            mul_le_mul_of_nonneg_right hc2_1.le (by positivity)
          linarith only [hc_mul, hc_le1]
        have h2_hi : (domGamma α θc Z (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) 2).im <
            α / 4 + α / 128 := by
          rw [h2im_eq]; linarith only [h2_abs.2, hL20.2.1, hL2_le]
        have h0abs : |(domGamma α θc Z (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) 0).im| <
            Real.pi - 9 * α / 16 := by
          rw [abs_of_pos hneg_01.1]; exact hB.2.1.2
        have h1abs : |(domGamma α θc Z (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) 1).im| <
            Real.pi - 9 * α / 16 := by
          rw [abs_of_pos hneg_01.2]; exact hB.2.2.1.2
        have h2abs : |(domGamma α θc Z (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) 2).im| <
            α / 4 + α / 128 := by
          rw [abs_of_pos (lt_trans (by positivity) hB.2.2.2.1.1)]; exact h2_hi
        have hball : domGamma α θc Z (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) ∈
            TubeDomain ballXBase3 :=
          ⟨hB.2.2.2.2, by dsimp [TubeDomain, ballXBase3]; linarith only [h0abs, h1abs, h2abs, hα0]⟩
        exact ⟨hB.2.2.2.2, mem_m5D1Domain3_of_ballX hball⟩
      · push Not at h_out
        have h_trans : (a₂_lo < t ∧ t < a₂_hi) ∨ (b₂_lo < t ∧ t < b₂_hi) := by
          rcases le_or_gt a₂_hi t with h1 | h1
          · right
            refine ⟨?_, h_out.2⟩
            by_contra hle
            exact h_in ⟨h1, not_lt.mp hle⟩
          · left; exact ⟨h_out.1, h1⟩
        have hLab_ge : Real.pi / 2 - α / 1024 ≤
            (domLab α θc (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im := by
          have him_sum : (domLab α θc (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im =
              (1 / 2) * (arcLogSafe (domA2 α - domDelta1 α) (domA2 α + domDelta1 α) (domRho α)
                (domWsm1 α) (domK α) (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im +
              (1 / 2) * (arcLogSafe (domB2 α θc - domDelta1 α) (domB2 α θc + domDelta1 α)
                (domRho α) (domWsm1 α) (domK α)
                (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im := by
            rw [domLab, domLa, domLb, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
          have hLa_mem := arcLogSafe_im_mem_Ioo_closedBall hK.2.1 hw1_0 ha_w
            ha_s (by linarith only [hρ.1]) hρ.2 hu_cb
          have hLb_mem := arcLogSafe_im_mem_Ioo_closedBall hK.2.1 hw1_0 hb_w
            hb_s (by linarith only [hρ.1]) hρ.2 hu_cb
          let γ₁ : ℝ := α / (64 * Real.pi)
          have hγ1 : 0 < γ₁ := by dsimp [γ₁]; positivity
          rcases h_trans with htA | htB
          · have h_inA := arcLogSafe_im_ge_inside (t := t) hK.2.1 hw1_0 ha_s
              (by linarith only [hρ.1]) hρ.2 hγ1
              (by
                dsimp [a₂_lo, domDelta1, domWsm1, domWsm2, γ₁, γ₂] at htA ⊢
                have h1 : α / (32 * Real.pi) / 2 + α / (256 * Real.pi) =
                    5 * α / (256 * Real.pi) := by ring
                have h2 : -(3 * α / (32 * Real.pi)) + α / (16 * Real.pi) / 2 +
                    α / (64 * Real.pi) = -(12 * α / (256 * Real.pi)) := by ring
                have h3 : 5 * α / (256 * Real.pi) < 12 * α / (256 * Real.pi) :=
                  div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
                linarith only [htA.1, h1, h2, h3])
              (by
                dsimp [a₂_hi, domDelta1, domWsm1, domWsm2, γ₁, γ₂] at htA ⊢
                have h1 : α / (32 * Real.pi) / 2 + α / (256 * Real.pi) =
                    5 * α / (256 * Real.pi) := by ring
                have h2 : 3 * α / (32 * Real.pi) - α / (16 * Real.pi) / 2 -
                    α / (64 * Real.pi) = 12 * α / (256 * Real.pi) := by ring
                have h3 : 5 * α / (256 * Real.pi) < 12 * α / (256 * Real.pi) :=
                  div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
                linarith only [htA.2, h1, h2, h3])
            linarith only [him_sum, h_inA, herr.1, hLb_mem.1]
          · have h_inB := arcLogSafe_im_ge_inside (t := t) hK.2.1 hw1_0 hb_s
              (by linarith only [hρ.1]) hρ.2 hγ1
              (by
                dsimp [b₂_lo, domDelta1, domWsm1, domWsm2, γ₁, γ₂] at htB ⊢
                have h1 : α / (32 * Real.pi) / 2 + α / (256 * Real.pi) =
                    5 * α / (256 * Real.pi) := by ring
                have h2 : -(3 * α / (32 * Real.pi)) + α / (16 * Real.pi) / 2 +
                    α / (64 * Real.pi) = -(12 * α / (256 * Real.pi)) := by ring
                have h3 : 5 * α / (256 * Real.pi) < 12 * α / (256 * Real.pi) :=
                  div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
                linarith only [htB.1, h1, h2, h3])
              (by
                dsimp [b₂_hi, domDelta1, domWsm1, domWsm2, γ₁, γ₂] at htB ⊢
                have h1 : α / (32 * Real.pi) / 2 + α / (256 * Real.pi) =
                    5 * α / (256 * Real.pi) := by ring
                have h2 : 3 * α / (32 * Real.pi) - α / (16 * Real.pi) / 2 -
                    α / (64 * Real.pi) = 12 * α / (256 * Real.pi) := by ring
                have h3 : 5 * α / (256 * Real.pi) < 12 * α / (256 * Real.pi) :=
                  div_lt_div_of_pos_right (by linarith only [hα0]) (by positivity)
                linarith only [htB.2, h1, h2, h3])
            linarith only [him_sum, h_inB, herr.1, hLa_mem.1]
        have h0abs : |(domGamma α θc Z (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) 0).im| <
            Real.pi / 2 - 9 * α / 16 + α / 1024 := by
          rw [abs_of_pos hneg_01.1, h0im_eq]; linarith only [hZ.1.2, hLab_ge]
        have h1abs : |(domGamma α θc Z (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) 1).im| <
            Real.pi / 2 - 9 * α / 16 + α / 1024 := by
          rw [abs_of_pos hneg_01.2, h1im_eq]; linarith only [hZ.2.1.2, hLab_ge]
        have hball : domGamma α θc Z (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) ∈
            TubeDomain ballXBase3 :=
          ⟨hB.2.2.2.2, by dsimp [TubeDomain, ballXBase3]; linarith only [h0abs, h1abs, h2_pos_abs,
            hα0]⟩
        exact ⟨hB.2.2.2.2, mem_m5D1Domain3_of_ballX hball⟩

noncomputable def domHartogsPatchZ {α θc : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (hθ : θc ∈ Ioo (α / 2) (Real.pi - α)) : HartogsPatchDataC 3 domZ where
  W := domW α θc
  W' := domW' α θc
  B₀ := domB0 α θc
  U_z := domW α θc
  U_u := Metric.ball (0 : ℂ) (domRho α)⁻¹
  γ := domGamma α θc
  hW_open := isOpen_domW α θc
  hW_conn := ⟨⟨domCenter α θc, domW'_subset_domW hα0 (domCenter_mem_domW' hα0 hαh hθ)⟩,
    (convex_domW α θc).isPreconnected⟩
  h_inter_pre := isPreconnected_domW_inter_domZ hα0 hαh hθ
  hB₀_open := isOpen_domB0 α θc
  hB₀_ne := ⟨domCenter α θc, domCenter_mem_domB0 hα0 hαh hθ⟩
  hB₀_sub := domB0_subset_domZ hα0
  hUz_open := isOpen_domW α θc
  hUu_open := Metric.isOpen_ball
  hW_sub := Set.Subset.rfl
  hcb_sub := Metric.closedBall_subset_ball
    ((one_lt_inv₀ (by linarith only [(domRho_bounds hα0 hαh).1])).mpr (domRho_bounds hα0 hαh).2)
  hγ := by
    have hρ := domRho_bounds hα0 hαh
    have h_lab : ContDiffOn ℂ 1 (domLab α θc) (Metric.ball (0 : ℂ) (domRho α)⁻¹) :=
      (contDiffOn_const.mul (contDiffOn_arcLogSafe (domA2 α - domDelta1 α)
        (domA2 α + domDelta1 α) (by linarith only [hρ.1]) (domWsm1 α) (domK α))).add
      (contDiffOn_const.mul (contDiffOn_arcLogSafe (domB2 α θc - domDelta1 α)
        (domB2 α θc + domDelta1 α) (by linarith only [hρ.1]) (domWsm1 α) (domK α)))
    have h_l2 : ContDiffOn ℂ 1 (domL2 α θc) (Metric.ball (0 : ℂ) (domRho α)⁻¹) :=
      contDiffOn_const.mul (contDiffOn_arcLogSafe (domA2 α) (domB2 α θc)
        (by linarith only [hρ.1]) (domWsm2 α) (domK α))
    have h_snd : Set.MapsTo Prod.snd (domW α θc ×ˢ Metric.ball (0 : ℂ) (domRho α)⁻¹)
        (Metric.ball (0 : ℂ) (domRho α)⁻¹) := fun _ hp => hp.2
    refine contDiffOn_pi.mpr fun k => ?_
    fin_cases k
    · exact ((contDiff_apply ℂ (fun _ => ℂ) 0).comp contDiff_fst).contDiffOn.sub
        ((h_lab.comp contDiff_snd.contDiffOn h_snd).sub contDiffOn_const)
    · exact ((contDiff_apply ℂ (fun _ => ℂ) 1).comp contDiff_fst).contDiffOn.sub
        ((h_lab.comp contDiff_snd.contDiffOn h_snd).sub contDiffOn_const)
    · exact ((contDiff_apply ℂ (fun _ => ℂ) 2).comp contDiff_fst).contDiffOn.add
        ((h_l2.comp contDiff_snd.contDiffOn h_snd).sub contDiffOn_const)
  hγ0 := fun Z _ => by
    ext k; fin_cases k <;> simp [domGamma]
  h_sphere := fun Z hZ u hu => domGamma_sphere hα0 hαh hθ hZ hu
  h_closed := fun Z hZ u hu => domGamma_closedBall hα0 hαh hθ hZ hu
  hW'_open := isOpen_domW' α θc
  hW'_sub := domW'_subset_domW hα0

lemma permInv3_mul_self (q₁ q₂ : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 (q₁ * q₂) W = permInv3 q₂ (permInv3 q₁ W) := by
  ext k
  simp only [permInv3, Equiv.Perm.mul_apply, fin3_add_one_two]

private lemma permInv3_one_self (W : Fin 3 → ℂ) : permInv3 1 W = W := by
  ext k; simp [permInv3, fin3_add_two_one]

lemma permInv3_inv_left' (q : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 q⁻¹ (permInv3 q W) = W := by
  rw [← permInv3_mul_self, mul_inv_cancel, permInv3_one_self]

lemma permInv3_inv_right' (q : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 q (permInv3 q⁻¹ W) = W := by
  rw [← permInv3_mul_self, inv_mul_cancel, permInv3_one_self]

private lemma permInv3_image_eq_preimage' (q : Equiv.Perm (Fin 3)) (S : Set (Fin 3 → ℂ)) :
    permInv3 q '' S = permInv3 q⁻¹ ⁻¹' S := by
  ext W
  constructor
  · rintro ⟨W', hW', rfl⟩
    simpa only [Set.mem_preimage, permInv3_inv_left'] using hW'
  · intro hW
    exact ⟨permInv3 q⁻¹ W, hW, permInv3_inv_right' q W⟩

noncomputable def permHartogsPatchC {D : Set (Fin 3 → ℂ)} (q : Equiv.Perm (Fin 3))
    (hD_perm : ∀ W ∈ D, permInv3 q W ∈ D) (hD_inv : ∀ W ∈ D, permInv3 q⁻¹ W ∈ D)
    (P : HartogsPatchDataC 3 D) : HartogsPatchDataC 3 D where
  W := permInv3 q '' P.W
  W' := permInv3 q '' P.W'
  B₀ := permInv3 q '' P.B₀
  U_z := permInv3 q '' P.U_z
  U_u := P.U_u
  γ := fun W u => permInv3 q (P.γ (permInv3 q⁻¹ W) u)
  hW_open := by
    rw [permInv3_image_eq_preimage']
    exact P.hW_open.preimage (continuous_permInv3 q⁻¹)
  hW_conn := P.hW_conn.image (permInv3 q) (continuous_permInv3 q).continuousOn
  h_inter_pre := by
    have heq : (permInv3 q '' P.W) ∩ D = permInv3 q '' (P.W ∩ D) := by
      ext W
      constructor
      · rintro ⟨⟨W', hW', rfl⟩, hD⟩
        exact ⟨W', ⟨hW', by simpa [permInv3_inv_left'] using hD_inv _ hD⟩, rfl⟩
      · rintro ⟨W', ⟨hW', hD⟩, rfl⟩
        exact ⟨⟨W', hW', rfl⟩, hD_perm W' hD⟩
    rw [heq]
    exact P.h_inter_pre.image (permInv3 q) (continuous_permInv3 q).continuousOn
  hB₀_open := by
    rw [permInv3_image_eq_preimage']
    exact P.hB₀_open.preimage (continuous_permInv3 q⁻¹)
  hB₀_ne := P.hB₀_ne.image (permInv3 q)
  hB₀_sub := by
    rintro _ ⟨W, hW, rfl⟩
    exact ⟨⟨W, (P.hB₀_sub hW).1, rfl⟩, hD_perm W (P.hB₀_sub hW).2⟩
  hUz_open := by
    rw [permInv3_image_eq_preimage']
    exact P.hUz_open.preimage (continuous_permInv3 q⁻¹)
  hUu_open := P.hUu_open
  hW_sub := Set.image_mono P.hW_sub
  hcb_sub := P.hcb_sub
  hγ := by
    have hcd : ∀ r : Equiv.Perm (Fin 3), ContDiff ℂ 1 (permInv3 r) := fun r =>
      contDiff_pi.mpr fun k => contDiff_apply ℂ (fun _ => ℂ) _
    have hp : ContDiffOn ℂ 1 (fun p : (Fin 3 → ℂ) × ℂ => (permInv3 q⁻¹ p.1, p.2))
        ((permInv3 q '' P.U_z) ×ˢ P.U_u) :=
      ((hcd q⁻¹).comp contDiff_fst).contDiffOn.prodMk contDiff_snd.contDiffOn
    have h_inner : ContDiffOn ℂ 1
        (fun p : (Fin 3 → ℂ) × ℂ => P.γ (permInv3 q⁻¹ p.1) p.2)
        ((permInv3 q '' P.U_z) ×ˢ P.U_u) := by
      refine P.hγ.comp hp fun p hp_mem => ⟨?_, hp_mem.2⟩
      rcases hp_mem.1 with ⟨W, hW, hp1⟩
      dsimp
      rw [← hp1, permInv3_inv_left']
      exact hW
    exact (hcd q).comp_contDiffOn h_inner
  hγ0 := by
    rintro _ ⟨W, hW, rfl⟩
    rw [permInv3_inv_left', P.hγ0 W hW]
  h_sphere := by
    rintro _ ⟨W, hW, rfl⟩ u hu
    rw [permInv3_inv_left']
    exact hD_perm _ (P.h_sphere W hW u hu)
  h_closed := by
    rintro _ ⟨W, hW, rfl⟩ u hu
    rw [permInv3_inv_left']
    exact hD_perm _ (P.h_closed W hW u hu)
  hW'_open := by
    rw [permInv3_image_eq_preimage']
    exact P.hW'_open.preimage (continuous_permInv3 q⁻¹)
  hW'_sub := Set.image_mono P.hW'_sub

noncomputable def domQ (j : Fin 3) : Equiv.Perm (Fin 3) :=
  Classical.choose (permInv3Equiv_surj (Equiv.swap j 2))

lemma domQ_spec (j : Fin 3) : permInv3Equiv (domQ j) = Equiv.swap j 2 :=
  Classical.choose_spec (permInv3Equiv_surj (Equiv.swap j 2))

lemma domQ_inv_apply (j : Fin 3) (W : Fin 3 → ℂ) (k : Fin 3) :
    permInv3 (domQ j)⁻¹ W k = W (Equiv.swap j 2 k) := by
  have h3 := congr_arg (fun f : Fin 3 → ℂ => f (Equiv.swap j 2 k))
    (show permInv3 (domQ j) (permInv3 (domQ j)⁻¹ W) = W from permInv3_inv_right' _ _)
  rw [permInv3_eq_comp, domQ_spec j, Equiv.swap_apply_self] at h3
  exact h3

noncomputable def domPatchC {α : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 2)
    (i : Fin 3 × { θc : ℝ // θc ∈ Ioo (α / 2) (Real.pi - α) }) :
    HartogsPatchDataC 3 m5D1Domain3 :=
  permHartogsPatchC (domQ i.1)
    (fun _ hW => m5D1Domain3_perm_invariant (domQ i.1) hW)
    (fun _ hW => m5D1Domain3_perm_invariant (domQ i.1)⁻¹ hW)
    (pushforwardHartogsPatchC (domHartogsPatchZ hα0 hαh i.2.2)
      (fun _ hZ => pppStripBase3_subset_logStripBase3 (domW_subset_pppStripBase3 hα0 _ hZ))
      (by rintro _ ⟨Z, hZ, rfl⟩; exact hZ.2)
      (fun Z hZ hm =>
        ⟨pppStripBase3_subset_logStripBase3 (domW_subset_pppStripBase3 hα0 _ hZ), hm⟩))

def m5DomExtSet (α : ℝ) : Set (Fin 3 → ℂ) :=
  m5D1Domain3 ∪ ⋃ i : Fin 3 × { θc : ℝ // θc ∈ Ioo (α / 2) (Real.pi - α) },
    permInv3 (domQ i.1) '' (invExpMap3 '' domW' α i.2.1)

lemma isConnected_union_iUnion_of_base {α : Type*} [TopologicalSpace α] {ι : Type*}
    [Nonempty ι] {D : Set α} {S : ι → Set α} (hD_conn : IsConnected D)
    (hS_conn : ∀ i : ι, IsConnected (S i)) (h_inter : ∀ i : ι, (D ∩ S i).Nonempty) :
    IsConnected (D ∪ ⋃ i : ι, S i) := by
  obtain ⟨x₀, hx₀⟩ := hD_conn.nonempty
  refine ⟨⟨x₀, Or.inl hx₀⟩, ?_⟩
  rw [Set.union_iUnion]
  exact isPreconnected_iUnion ⟨x₀, Set.mem_iInter.mpr fun i => Or.inl hx₀⟩ fun i =>
    hD_conn.isPreconnected.union' (h_inter i) (hS_conn i).isPreconnected

lemma isHolomorphicExtensionDomainC_m5D1Domain3_domExt {α : ℝ} (hα0 : 0 < α)
    (hαh : α ≤ 1 / 2) :
    IsHolomorphicExtensionDomainC m5D1Domain3 (m5DomExtSet α) := by
  have h_eq : m5DomExtSet α =
      m5D1Domain3 ∪ ⋃ i : Fin 3 × { θc : ℝ // θc ∈ Ioo (α / 2) (Real.pi - α) },
        (domPatchC hα0 hαh i).W' := by
    dsimp [m5DomExtSet, domPatchC, permHartogsPatchC, pushforwardHartogsPatchC, domHartogsPatchZ]
  rw [h_eq]
  have : Nonempty (Fin 3 × { θc : ℝ // θc ∈ Ioo (α / 2) (Real.pi - α) }) :=
    ⟨⟨0, ⟨3 * α / 4, by linarith only [hα0], by linarith only [hαh, Real.pi_gt_three]⟩⟩⟩
  refine isHolomorphicExtensionDomainC_simultaneous_patches isOpen_m5D1Domain3
    (domPatchC hα0 hαh) ?_ ?_
  · refine isConnected_union_iUnion_of_base isConnected_m5D1Domain3
      (fun i => ?_) (fun i => ?_)
    · have hconn_Z : IsConnected (domW' α i.2.1) :=
        ⟨⟨domCenter α i.2.1, domCenter_mem_domW' hα0 hαh i.2.2⟩,
          (convex_domW' α i.2.1).isPreconnected⟩
      exact (hconn_Z.image invExpMap3 continuous_invExpMap3.continuousOn).image
        (permInv3 (domQ i.1)) (continuous_permInv3 (domQ i.1)).continuousOn
    · refine ⟨permInv3 (domQ i.1) (invExpMap3 (domCenter α i.2.1)), ?_, ?_⟩
      · exact m5D1Domain3_perm_invariant (domQ i.1)
          (domB0_subset_domZ hα0 (domCenter_mem_domB0 hα0 hαh i.2.2)).2.2
      · exact ⟨invExpMap3 (domCenter α i.2.1),
          ⟨domCenter α i.2.1, domCenter_mem_domW' hα0 hαh i.2.2, rfl⟩, rfl⟩
  · rintro ⟨j₁, θ₁, hθ₁⟩ ⟨j₂, θ₂, hθ₂⟩ W ⟨hW₁, hW₂⟩
    have hW₁_W : W ∈ (domPatchC hα0 hαh ⟨j₁, θ₁, hθ₁⟩).W :=
      (domPatchC hα0 hαh ⟨j₁, θ₁, hθ₁⟩).hW'_sub hW₁
    have hW₂_W : W ∈ (domPatchC hα0 hαh ⟨j₂, θ₂, hθ₂⟩).W :=
      (domPatchC hα0 hαh ⟨j₂, θ₂, hθ₂⟩).hW'_sub hW₂
    by_cases hj : j₁ = j₂
    · subst hj
      rcases hW₁ with ⟨V₁, ⟨Z₁, hZ₁, rfl⟩, hV₁⟩
      rcases hW₂ with ⟨V₂, ⟨Z₂, hZ₂, rfl⟩, hV₂⟩
      have hVeq : invExpMap3 Z₁ = invExpMap3 Z₂ := by
        have := congr_arg (permInv3 (domQ j₁)⁻¹) (hV₁.trans hV₂.symm)
        simpa [permInv3_inv_left'] using this
      have hZ1_log : Z₁ ∈ TubeDomain logStripBase3 :=
        pppStripBase3_subset_logStripBase3 (domW_subset_pppStripBase3 hα0 _
          (domW'_subset_domW hα0 hZ₁))
      have hZ2_log : Z₂ ∈ TubeDomain logStripBase3 :=
        pppStripBase3_subset_logStripBase3 (domW_subset_pppStripBase3 hα0 _
          (domW'_subset_domW hα0 hZ₂))
      have hZeq : Z₁ = Z₂ := by
        have := congr_arg invLogMap3 hVeq
        rwa [invLogMap3_invExpMap3 hZ1_log, invLogMap3_invExpMap3 hZ2_log] at this
      subst hZeq
      let Zt : ℝ → Fin 3 → ℂ := fun t k =>
        if k = 0 then ((Z₁ 0).re : ℂ) +
          ((((1 - t) * (Z₁ 0).im + t * (3 * α / 16) : ℝ) : ℂ) * Complex.I)
        else if k = 1 then ((Z₁ 1).re : ℂ) +
          ((((1 - t) * (Z₁ 1).im + t * (3 * α / 16) : ℝ) : ℂ) * Complex.I)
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
          Zt t ∈ domW α θ₁ ∩ domW α θ₂ := fun t ht => by
        have hpi3 : Real.pi > 3 := Real.pi_gt_three
        have h316 : 3 * α / 16 ∈ Ioo 0 (Real.pi - 3 * α / 4) :=
          ⟨by linarith only [hα0], by linarith only [hαh, hpi3]⟩
        have h0_im : (Zt t 0).im ∈ Ioo 0 (Real.pi - 3 * α / 4) := by
          simp only [Zt, ↓reduceIte, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          exact mem_Ioo_convex (by linarith only [ht.2]) ht.1 (by ring)
            ⟨hZ₁.1.1, by linarith only [hZ₁.1.2, hα0]⟩ h316
        have h1_im : (Zt t 1).im ∈ Ioo 0 (Real.pi - 3 * α / 4) := by
          simp only [Zt, one_ne_zero, ↓reduceIte, Complex.add_im, Complex.ofReal_im,
            Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
            add_zero, zero_add]
          exact mem_Ioo_convex (by linarith only [ht.2]) ht.1 (by ring)
            ⟨hZ₁.2.1.1, by linarith only [hZ₁.2.1.2, hα0]⟩ h316
        have h0_re : (Zt t 0).re = (Z₁ 0).re := by simp [Zt]
        have h1_re : (Zt t 1).re = (Z₁ 1).re := by simp [Zt]
        have h2_eq : Zt t 2 = Z₁ 2 := by simp [Zt]
        have hw1 := domW'_subset_domW hα0 hZ₁
        have hw2 := domW'_subset_domW hα0 hZ₂
        exact ⟨⟨h0_im, h1_im, by rw [h2_eq]; exact hw1.2.2.1, by rw [h2_eq]; exact hw1.2.2.2.1,
            by rw [h0_re, h1_re, h2_eq]; exact hw1.2.2.2.2⟩,
          ⟨h0_im, h1_im, by rw [h2_eq]; exact hw2.2.2.1, by rw [h2_eq]; exact hw2.2.2.2.1,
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
      · have hB0 : Zt 1 ∈ domB0 α θ₁ := by
          refine ⟨(hZt_in 1 ⟨zero_le_one, le_rfl⟩).1, ?_, ?_⟩
          · simpa [Zt] using ⟨by linarith only [hα0], by linarith only [hα0]⟩
          · simpa [Zt] using ⟨by linarith only [hα0], by linarith only [hα0]⟩
        exact m5D1Domain3_perm_invariant (domQ j₁) (domB0_subset_domZ hα0 hB0).2.2
    · exfalso
      rcases hW₁_W with ⟨_, ⟨Z₁, hZ₁, rfl⟩, hW₁_eq⟩
      rcases hW₂_W with ⟨_, ⟨Z₂, hZ₂, rfl⟩, hW₂_eq⟩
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
      have hlt1 : Real.log ‖W j₂‖ + domM α < Real.log ‖W j₁‖ := by
        rw [← hlog_eq1 j₂, ← hlog_eq1 j₁, Equiv.swap_apply_left]
        rcases fin3_ne_two_eq h_ne1 with h0 | h0 <;> rw [h0]
        · exact lt_of_le_of_lt (add_le_add (le_max_left _ _) le_rfl) hZ₁.2.2.2.2
        · exact lt_of_le_of_lt (add_le_add (le_max_right _ _) le_rfl) hZ₁.2.2.2.2
      have hlt2 : Real.log ‖W j₁‖ + domM α < Real.log ‖W j₂‖ := by
        rw [← hlog_eq2 j₁, ← hlog_eq2 j₂, Equiv.swap_apply_left]
        rcases fin3_ne_two_eq h_ne2 with h0 | h0 <;> rw [h0]
        · exact lt_of_le_of_lt (add_le_add (le_max_left _ _) le_rfl) hZ₂.2.2.2.2
        · exact lt_of_le_of_lt (add_le_add (le_max_right _ _) le_rfl) hZ₂.2.2.2.2
      have hM_pos : 0 < domM α := by
        have hΔ := domDelta_ge_four hα0 hαh
        have hM := domM_gt_domDelta α
        linarith only [hΔ, hM]
      linarith only [hlt1, hlt2, hM_pos]

lemma mem_m5DomExtSet_of_dominating {α : ℝ} (hα0 : 0 < α)
    {W : Fin 3 → ℂ} (hneg : ∀ k : Fin 3, (W k).im < 0) (j : Fin 3)
    (h_arg : ∀ k : Fin 3, (-W k).arg ∈ Ioo 0 (Real.pi - α))
    (hj_arg : α / 2 < (-W j).arg)
    (h_dom : ∀ k : Fin 3, k ≠ j → Real.log ‖W k‖ + domM α + 1 < Real.log ‖W j‖) :
    W ∈ m5DomExtSet α := by
  let Z : Fin 3 → ℂ := fun k => invLogMap3 (fun i => W (Equiv.swap j 2 i)) k
  have hW_cut : (fun i => W (Equiv.swap j 2 i)) ∈ invariantCutDomain3 :=
    invariantCutDomain3_of_all_im_neg fun i => hneg _
  have hZ_log : Z ∈ TubeDomain logStripBase3 := fun k => by
    have him : 0 < (-W (Equiv.swap j 2 k)).im := by simpa using hneg _
    have ha := arg_mem_Ioo_zero_pi_of_im_pos him
    have hz : Z k = Complex.log (-W (Equiv.swap j 2 k)) := by simp [Z, invLogMap3]
    change |(Z k).im| < Real.pi
    rw [hz, Complex.log_im]
    exact abs_lt.mpr ⟨by linarith only [ha.1, Real.pi_pos], ha.2⟩
  have hZ_re : ∀ k : Fin 3, (Z k).re = Real.log ‖W (Equiv.swap j 2 k)‖ := fun k => by
    have hz : Z k = Complex.log (-W (Equiv.swap j 2 k)) := by simp [Z, invLogMap3]
    rw [hz, Complex.log_re, norm_neg]
  have hZ_im : ∀ k : Fin 3, (Z k).im = (-W (Equiv.swap j 2 k)).arg := fun k => by
    have hz : Z k = Complex.log (-W (Equiv.swap j 2 k)) := by simp [Z, invLogMap3]
    rw [hz, Complex.log_im]
  have hθ_mem : (Z 2).im ∈ Ioo (α / 2) (Real.pi - α) := by
    rw [hZ_im 2, Equiv.swap_apply_right]
    exact ⟨hj_arg, (h_arg j).2⟩
  have hZ_domW' : Z ∈ domW' α (Z 2).im := by
    refine ⟨?_, ?_, hθ_mem, by simp [hα0], ?_⟩
    · rw [hZ_im 0]; exact h_arg _
    · rw [hZ_im 1]; exact h_arg _
    · rw [hZ_re 0, hZ_re 1, hZ_re 2, Equiv.swap_apply_right]
      have h0_ne : Equiv.swap j 2 (0 : Fin 3) ≠ j := by
        intro heq
        have := (Equiv.swap j (2 : Fin 3)).injective
          (heq.trans (Equiv.swap_apply_right j (2 : Fin 3)).symm)
        omega
      have h1_ne : Equiv.swap j 2 (1 : Fin 3) ≠ j := by
        intro heq
        have := (Equiv.swap j (2 : Fin 3)).injective
          (heq.trans (Equiv.swap_apply_right j (2 : Fin 3)).symm)
        omega
      rw [← max_add_add_right, ← max_add_add_right]
      exact max_lt_iff.mpr ⟨h_dom _ h0_ne, h_dom _ h1_ne⟩
  refine Or.inr (Set.mem_iUnion.mpr ⟨⟨j, (Z 2).im, hθ_mem⟩, ?_⟩)
  refine ⟨invExpMap3 Z, ⟨Z, hZ_domW', rfl⟩, ?_⟩
  ext k
  rw [permInv3_eq_comp, domQ_spec j]
  change (invExpMap3 (invLogMap3 (fun i => W (Equiv.swap j 2 i)))) (Equiv.swap j 2 k) = W k
  rw [invExpMap3_invLogMap3 hW_cut]
  change W (Equiv.swap j 2 (Equiv.swap j 2 k)) = W k
  rw [Equiv.swap_apply_self]

def O_ppp_sub (ε : ℝ) : Set (Fin 3 → ℂ) :=
  {V ∈ O_ppp_KW58 | ((∑ k : Fin 3, (-V k).arg ≤ 2 * Real.pi) ∨ F_KW58_W V < -ε) ∧
    ∀ k : Fin 3, (-V k).arg < Real.pi - ε}

def S_sub (α r t ε : ℝ) : Set (Fin 3 → ℂ) :=
  phiShift3 α r t '' O_ppp_sub ε

lemma continuousOn_kw58SumLog_re_im (R : ℝ) :
    ContinuousOn (fun V : Fin 3 → ℂ => kw58SumLog R V)
      {V | ∀ k : Fin 3, (V k).im < 0} := by
  intro V hV
  dsimp [kw58SumLog]
  simp_rw [Fin.sum_univ_three]
  have hterm : ∀ k : Fin 3,
      ContinuousAt (fun U : Fin 3 → ℂ => Complex.log (-U k) - Complex.log ((R : ℂ) - U k)) V :=
    fun k => by
    have hnw : -V k ∈ Complex.slitPlane := slitPlane_of_im_pos (by simpa using hV k)
    have hRw : (R : ℂ) - V k ∈ Complex.slitPlane := slitPlane_of_im_pos (by simpa using hV k)
    have h1 : ContinuousAt (fun U : Fin 3 → ℂ => Complex.log (-U k)) V :=
      ContinuousAt.comp (f := fun U : Fin 3 → ℂ => -U k) (g := Complex.log)
        (Complex.differentiableAt_log hnw).continuousAt (continuous_apply k).continuousAt.neg
    have h2 : ContinuousAt (fun U : Fin 3 → ℂ => Complex.log ((R : ℂ) - U k)) V :=
      ContinuousAt.comp (f := fun U : Fin 3 → ℂ => (R : ℂ) - U k) (g := Complex.log)
        (Complex.differentiableAt_log hRw).continuousAt
        (continuousAt_const.sub (continuous_apply k).continuousAt)
    exact h1.sub h2
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).continuousWithinAt

lemma continuousAt_R_star_W {V₀ : Fin 3 → ℂ} (hneg₀ : ∀ k : Fin 3, (V₀ k).im < 0)
    (hgt₀ : 2 * Real.pi < ∑ k : Fin 3, (-V₀ k).arg) :
    ContinuousAt R_star_W V₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set R₀ := R_star_W V₀
  have hsp₀ := R_star_W_spec hneg₀ hgt₀
  change 0 < R₀ ∧ (kw58SumLog R₀ V₀).im = 2 * Real.pi at hsp₀
  let R₁ := max (R₀ / 2) (R₀ - ε / 2)
  let R₂ := R₀ + ε / 2
  have hR1_lt : R₁ < R₀ := max_lt (by linarith only [hsp₀.1]) (by linarith only [hε])
  have hR2_gt : R₀ < R₂ := by dsimp [R₂]; linarith only [hε]
  have him_strict := kw58SumLog_im_strictMono hneg₀
  have him1 : (kw58SumLog R₁ V₀).im < 2 * Real.pi := by
    rw [← hsp₀.2]; exact him_strict hR1_lt
  have him2 : 2 * Real.pi < (kw58SumLog R₂ V₀).im := by
    rw [← hsp₀.2]; exact him_strict hR2_gt
  have hisOpen_neg : IsOpen {V : Fin 3 → ℂ | ∀ k : Fin 3, (V k).im < 0} := by
    have heq : {V : Fin 3 → ℂ | ∀ k : Fin 3, (V k).im < 0} =
        ⋂ k : Fin 3, {V : Fin 3 → ℂ | (V k).im < 0} := by ext; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt (Complex.continuous_im.comp (continuous_apply k)) continuous_const
  have him_cont : ∀ R : ℝ,
      ContinuousAt (fun V : Fin 3 → ℂ => (kw58SumLog R V).im) V₀ := fun R =>
    Complex.continuous_im.continuousAt.comp
      ((continuousOn_kw58SumLog_re_im R).continuousAt (hisOpen_neg.mem_nhds hneg₀))
  have h_neg_ev : ∀ᶠ V in 𝓝 V₀, ∀ k : Fin 3, (V k).im < 0 := by
    refine eventually_all.mpr fun k => ?_
    exact (Complex.continuous_im.continuousAt.comp (continuousAt_apply k V₀)).eventually
      (isOpen_Iio.mem_nhds (hneg₀ k))
  have h_im1_ev : ∀ᶠ V in 𝓝 V₀, (kw58SumLog R₁ V).im < 2 * Real.pi :=
    (him_cont R₁).eventually (isOpen_Iio.mem_nhds him1)
  have h_im2_ev : ∀ᶠ V in 𝓝 V₀, 2 * Real.pi < (kw58SumLog R₂ V).im :=
    (him_cont R₂).eventually (isOpen_Ioi.mem_nhds him2)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
    (h_neg_ev.and (h_im1_ev.and h_im2_ev))
  refine ⟨δ, hδ_pos, fun V hV_dist => ?_⟩
  rcases hδ_sub hV_dist with ⟨hV_neg, hV_im1, hV_im2⟩
  have hgt_V : 2 * Real.pi < ∑ k : Fin 3, (-V k).arg := by
    have hlt_all : (kw58SumLog R₂ V).im < ∑ k : Fin 3, (-V k).arg := by
      rw [kw58SumLog_im]
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨0, Finset.mem_univ 0, ?_⟩
      · have : 0 < ((R₂ : ℂ) - V k).im := by simpa using hV_neg k
        linarith only [(arg_mem_Ioo_zero_pi_of_im_pos this).1]
      · have : 0 < ((R₂ : ℂ) - V 0).im := by simpa using hV_neg 0
        linarith only [(arg_mem_Ioo_zero_pi_of_im_pos this).1]
    exact lt_trans hV_im2 hlt_all
  have hsp_V := R_star_W_spec hV_neg hgt_V
  have him_V := kw58SumLog_im_strictMono hV_neg
  have hR_gt : R₁ < R_star_W V := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · rw [heq] at hsp_V; linarith only [hsp_V.2, hV_im1]
    · have := him_V hlt
      dsimp only at this
      rw [hsp_V.2] at this; exact absurd (lt_trans this hV_im1) (lt_irrefl _)
  have hR_lt : R_star_W V < R₂ := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · rw [← heq] at hsp_V; linarith only [hsp_V.2, hV_im2]
    · have := him_V hlt
      dsimp only at this
      rw [hsp_V.2] at this; exact absurd (lt_trans hV_im2 this) (lt_irrefl _)
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have : R₀ - ε / 2 ≤ R₁ := le_max_right _ _
    linarith only [hR_gt, this, hε]
  · dsimp [R₂] at hR_lt; linarith only [hR_lt, hε]

lemma continuousAt_F_KW58_W {V₀ : Fin 3 → ℂ} (hneg₀ : ∀ k : Fin 3, (V₀ k).im < 0)
    (hgt₀ : 2 * Real.pi < ∑ k : Fin 3, (-V₀ k).arg) :
    ContinuousAt F_KW58_W V₀ := by
  have hR_cont : ContinuousAt R_star_W V₀ := continuousAt_R_star_W hneg₀ hgt₀
  change ContinuousAt (fun V : Fin 3 → ℂ => (kw58SumLog (R_star_W V) V).re) V₀
  have hterm : ∀ k : Fin 3, ContinuousAt
      (fun V : Fin 3 → ℂ => (Complex.log (-V k) - Complex.log ((R_star_W V : ℂ) - V k)).re)
      V₀ := fun k => by
    have hnw : -V₀ k ∈ Complex.slitPlane := slitPlane_of_im_pos (by simpa using hneg₀ k)
    have hRw : (R_star_W V₀ : ℂ) - V₀ k ∈ Complex.slitPlane :=
      slitPlane_of_im_pos (by simpa using hneg₀ k)
    have h1 : ContinuousAt (fun V : Fin 3 → ℂ => Complex.log (-V k)) V₀ :=
      ContinuousAt.comp (f := fun V : Fin 3 → ℂ => -V k) (g := Complex.log)
        (Complex.differentiableAt_log hnw).continuousAt
        (continuous_apply k).continuousAt.neg
    have h2 : ContinuousAt (fun V : Fin 3 → ℂ => Complex.log ((R_star_W V : ℂ) - V k)) V₀ :=
      ContinuousAt.comp (f := fun V : Fin 3 → ℂ => (R_star_W V : ℂ) - V k) (g := Complex.log)
        (Complex.differentiableAt_log hRw).continuousAt
        ((Complex.continuous_ofReal.continuousAt.comp hR_cont).sub
          (continuous_apply k).continuousAt)
    exact ContinuousAt.comp (g := Complex.re) Complex.continuous_re.continuousAt (h1.sub h2)
  have hsum : ContinuousAt (fun V : Fin 3 → ℂ =>
      ((Complex.log (-V 0) - Complex.log ((R_star_W V : ℂ) - V 0)).re +
       (Complex.log (-V 1) - Complex.log ((R_star_W V : ℂ) - V 1)).re) +
      (Complex.log (-V 2) - Complex.log ((R_star_W V : ℂ) - V 2)).re) V₀ :=
    ((hterm 0).add (hterm 1)).add (hterm 2)
  refine hsum.congr (Eventually.of_forall fun V => ?_)
  dsimp [kw58SumLog]
  rw [Fin.sum_univ_three, Complex.add_re, Complex.add_re]
  simp only [Complex.sub_re]

private lemma norm_one_sub_ge_sin {z : ℂ} {ε : ℝ} (hz : z.im < 0)
    (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2) (harg : (-z).arg < Real.pi - ε) :
    (1 / 2) * Real.sin ε ≤ ‖1 - z‖ ∧ Real.sin ε * ‖z‖ ≤ ‖1 - z‖ := by
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith only [hεpi, Real.pi_pos])
  have hsin_le1 : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have him_neg_pos : 0 < (-z).im := by simpa using hz
  have hnz : -z ≠ 0 := fun h => by rw [h] at him_neg_pos; simp at him_neg_pos
  have ha := arg_mem_Ioo_zero_pi_of_im_pos him_neg_pos
  rcases le_or_gt z.re 0 with hre | hre
  · have hnsq : 1 + ‖z‖ ^ 2 ≤ ‖1 - z‖ ^ 2 := by
      have hsq1 : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + (-z.im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
        ring
      have hsqz : ‖z‖ ^ 2 = z.re ^ 2 + (-z.im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      nlinarith only [hre, hsq1, hsqz]
    have h1_le : 1 ≤ ‖1 - z‖ := by nlinarith only [hnsq, norm_nonneg z, norm_nonneg (1 - z)]
    have hz_le : ‖z‖ ≤ ‖1 - z‖ := by nlinarith only [hnsq, norm_nonneg z, norm_nonneg (1 - z)]
    exact ⟨by nlinarith only [h1_le, hsin_le1],
      le_trans (mul_le_of_le_one_left (norm_nonneg z) hsin_le1) hz_le⟩
  · have hcos_neg : (-z).re < 0 := by simpa using hre
    have harg_gt : Real.pi / 2 < (-z).arg := by
      by_contra hle
      have h_le_pi2 : (-z).arg ≤ Real.pi / 2 := not_lt.mp hle
      have hcos_nn : 0 ≤ Real.cos (-z).arg :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ha.1, Real.pi_pos], h_le_pi2⟩
      have hre_nn : 0 ≤ (-z).re := by
        rw [complex_re_eq_norm_mul_cos_arg (-z) hnz]
        exact mul_nonneg (norm_nonneg _) hcos_nn
      linarith only [hcos_neg, hre_nn]
    have hsin_ge : Real.sin ε ≤ Real.sin (-z).arg := by
      rw [← Real.sin_pi_sub (-z).arg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [hε0, Real.pi_pos]) (by linarith only [harg_gt]) (by linarith only [harg])
    have him_ge : Real.sin ε * ‖z‖ ≤ |(1 - z).im| := by
      have him_eq : |(1 - z).im| = (-z).im := by
        simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
        rw [abs_of_neg hz]; simp
      rw [him_eq, complex_im_eq_norm_mul_sin_arg (-z) hnz, norm_neg]
      rw [mul_comm (Real.sin ε) ‖z‖]
      exact mul_le_mul_of_nonneg_left hsin_ge (norm_nonneg z)
    have h_abs_im : |(1 - z).im| ≤ ‖1 - z‖ := Complex.abs_im_le_norm (1 - z)
    have hz_le_norm := le_trans him_ge h_abs_im
    refine ⟨?_, hz_le_norm⟩
    rcases le_or_gt ‖z‖ (1 / 2) with hzn | hzn
    · have h1 : 1 / 2 ≤ ‖1 - z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) z
        rw [norm_one] at htri
        linarith only [htri, hzn]
      linarith only [h1, hsin_le1]
    · have hmul := mul_le_mul_of_nonneg_left hzn.le hsin_pos.le
      linarith only [hmul, hz_le_norm]

private lemma neg_arg_invShiftAll3_lt {t : ℝ} (ht : 0 ≤ t) {w : ℂ} (hw : w.im < 0) :
    (-(w / (1 - (t : ℂ) * w))).arg ≤ (-w).arg := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hden := invShiftAll3_denom_ne_zero (t := t) hw
    have ha : 0 < (-w).im := by simpa using hw
    have hb : 0 < (1 - (t : ℂ) * w).im := by
      rw [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linarith only [mul_pos ht_pos (neg_pos.mpr hw)]
    have hau := arg_mem_Ioo_zero_pi_of_im_pos ha
    have hav := arg_mem_Ioo_zero_pi_of_im_pos hb
    have hnw : -w ≠ 0 := fun h => by simp [h] at ha
    have hrep : (-w) / (1 - (t : ℂ) * w) =
        ((‖-w‖ / ‖1 - (t : ℂ) * w‖ : ℝ) : ℂ) *
          Complex.exp ((((-w).arg - (1 - (t : ℂ) * w).arg : ℝ) : ℂ) * Complex.I) := by
      have hu := Complex.norm_mul_exp_arg_mul_I (-w)
      have hv := Complex.norm_mul_exp_arg_mul_I (1 - (t : ℂ) * w)
      conv_lhs => rw [← hu, ← hv]
      rw [mul_div_mul_comm, ← Complex.exp_sub]
      push_cast; ring_nf
    have hnp : 0 < ‖-w‖ / ‖1 - (t : ℂ) * w‖ :=
      div_pos (norm_pos_iff.mpr hnw) (norm_pos_iff.mpr hden)
    have harg_div : ((-w) / (1 - (t : ℂ) * w)).arg = (-w).arg - (1 - (t : ℂ) * w).arg := by
      rw [hrep, Complex.arg_real_mul _ hnp, Complex.arg_exp_mul_I,
        (toIocMod_eq_self Real.two_pi_pos).mpr]
      exact ⟨by linarith only [hau.1, hav.2], by linarith only [hau.2, hav.1]⟩
    have heq : -(w / (1 - (t : ℂ) * w)) = (-w) / (1 - (t : ℂ) * w) := (neg_div _ _).symm
    rw [heq, harg_div]
    linarith only [hav.1]

private lemma neg_arg_leftShiftAll3_lt {r : ℝ} (hr : 0 ≤ r) {w : ℂ} (hw : w.im < 0) :
    (-(w - (r : ℂ))).arg ≤ (-w).arg := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have h1 : 0 < (-w).im := by simpa using hw
    have h2 : 0 < (-(w - (r : ℂ))).im := by simpa using hw
    have ha1 := arg_mem_Ioo_zero_pi_of_im_pos h1
    have ha2 := arg_mem_Ioo_zero_pi_of_im_pos h2
    have hnw : -w ≠ 0 := fun h => by simp [h] at h1
    have hnw' : -(w - (r : ℂ)) ≠ 0 := fun h => by simp [h] at h2
    by_contra hgt
    have hlt : (-w).arg < (-(w - (r : ℂ))).arg := not_le.mp hgt
    have hsin : 0 < Real.sin ((-(w - (r : ℂ))).arg - (-w).arg) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith only [ha1.1, ha2.2])
    have hcross : (-(w - (r : ℂ))).im * (-w).re - (-(w - (r : ℂ))).re * (-w).im =
        ‖-(w - (r : ℂ))‖ * ‖-w‖ * Real.sin ((-(w - (r : ℂ))).arg - (-w).arg) := by
      rw [complex_im_eq_norm_mul_sin_arg _ hnw', complex_re_eq_norm_mul_cos_arg _ hnw,
        complex_re_eq_norm_mul_cos_arg _ hnw', complex_im_eq_norm_mul_sin_arg _ hnw,
        Real.sin_sub]
      ring
    have hpos_lhs : 0 < (-(w - (r : ℂ))).im * (-w).re - (-(w - (r : ℂ))).re * (-w).im := by
      rw [hcross]
      exact mul_pos (mul_pos (norm_pos_iff.mpr hnw') (norm_pos_iff.mpr hnw)) hsin
    have hlhs : (-(w - (r : ℂ))).im * (-w).re - (-(w - (r : ℂ))).re * (-w).im = r * w.im := by
      simp [Complex.sub_re, Complex.sub_im]; ring
    rw [hlhs] at hpos_lhs
    nlinarith only [hr_pos, hw, hpos_lhs]

lemma S_sub_bounds {α r t ε : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 4)
    (hr0 : 0 < r) (ht0 : 0 < t) (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2)
    {V : Fin 3 → ℂ} (hV : V ∈ O_ppp_sub ε) :
    let W := phiShift3 α r t V
    (∀ k : Fin 3, (r / 2) * Real.sin ε ≤ ‖W k‖ ∧ ‖W k‖ ≤ 1 / (t * Real.sin ε) + r) ∧
    (W ∉ m5D1Domain3 →
      (∀ k : Fin 3, (-W k).arg ∈ Ioo (2 * α) (Real.pi - α - ε)) ∧
      2 * Real.pi ≤ ∑ k : Fin 3, (-W k).arg ∧
      2 * Real.pi + 3 * α ≤ ∑ k : Fin 3, (-V k).arg ∧
      F_KW58_W V < -ε ∧ (2 * Real.pi < ∑ k : Fin 3, (-W k).arg → F_KW58_W W < -ε)) := by
  intro W
  have hnegV : ∀ k : Fin 3, (V k).im < 0 := hV.1.2
  have hU0 : invShiftAll3 t V ∈ O_ppp_KW58 := invShiftAll3_maps_O_ppp_KW58 ht0.le hV.1
  have hU1 : leftShiftAll3 r (invShiftAll3 t V) ∈ O_ppp_KW58 :=
    leftShiftAll3_maps_O_ppp_KW58 hr0.le hU0
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith only [hεpi, Real.pi_pos])
  have hsin_le1 : Real.sin ε ≤ 1 := Real.sin_le_one ε
  have hnorm_bnd : ∀ k : Fin 3,
      (r / 2) * Real.sin ε ≤ ‖W k‖ ∧ ‖W k‖ ≤ 1 / (t * Real.sin ε) + r := fun k => by
    have hW_norm : ‖W k‖ = ‖invShiftAll3 t V k - (r : ℂ)‖ := by
      dsimp [W, phiShift3, rotShift3, leftShiftAll3]
      rw [norm_mul, show -(α : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hW_norm]
    have hzt : ((t : ℂ) * V k).im < 0 := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith only [ht0, hnegV k]
    have hzt_arg : (-((t : ℂ) * V k)).arg < Real.pi - ε := by
      have heq : -((t : ℂ) * V k) = (t : ℂ) * (-V k) := by ring
      rw [heq, Complex.arg_real_mul _ ht0]
      exact hV.2.2 k
    have h1z := norm_one_sub_ge_sin hzt hε0 hεpi hzt_arg
    have hU0_hi : ‖invShiftAll3 t V k‖ ≤ 1 / (t * Real.sin ε) := by
      dsimp [invShiftAll3]
      rw [norm_div]
      have hden_pos : 0 < ‖1 - (t : ℂ) * V k‖ := by linarith only [h1z.1, hsin_pos]
      rw [div_le_iff₀ hden_pos]
      have hmul : ‖V k‖ * (t * Real.sin ε) = Real.sin ε * ‖(t : ℂ) * V k‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]; ring
      rw [← mul_le_mul_iff_left₀ (mul_pos ht0 hsin_pos)]
      calc ‖V k‖ * (t * Real.sin ε)
          = Real.sin ε * ‖(t : ℂ) * V k‖ := hmul
        _ ≤ ‖1 - (t : ℂ) * V k‖ := h1z.2
        _ = 1 * ‖1 - (t : ℂ) * V k‖ := (one_mul _).symm
        _ ≤ _ := by
          have : 1 = (1 / (t * Real.sin ε)) * (t * Real.sin ε) := by
            field_simp [ht0.ne', hsin_pos.ne']
          conv_lhs => rw [this]
          exact le_of_eq (by ring)
    have h_hi : ‖invShiftAll3 t V k - (r : ℂ)‖ ≤ 1 / (t * Real.sin ε) + r := by
      calc ‖invShiftAll3 t V k - (r : ℂ)‖
          ≤ ‖invShiftAll3 t V k‖ + ‖(r : ℂ)‖ := norm_sub_le _ _
        _ = ‖invShiftAll3 t V k‖ + r := by
            rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
        _ ≤ 1 / (t * Real.sin ε) + r := by linarith only [hU0_hi]
    have hu_im : (invShiftAll3 t V k).im < 0 := hU0.2 k
    have hu_arg : (-invShiftAll3 t V k).arg < Real.pi - ε :=
      lt_of_le_of_lt (neg_arg_invShiftAll3_lt ht0.le (hnegV k)) (hV.2.2 k)
    have him_neg_pos : 0 < (-invShiftAll3 t V k).im := by simpa using hu_im
    have hnu : -invShiftAll3 t V k ≠ 0 := fun h => by rw [h] at him_neg_pos; simp at him_neg_pos
    have h_lo : (r / 2) * Real.sin ε ≤ ‖invShiftAll3 t V k - (r : ℂ)‖ := by
      rcases le_or_gt (invShiftAll3 t V k).re 0 with hre | hre
      · have hre_ge : r ≤ (r - invShiftAll3 t V k).re := by simp; linarith only [hre]
        have hn_ge : r ≤ ‖invShiftAll3 t V k - (r : ℂ)‖ := by
          rw [norm_sub_rev]; exact le_trans hre_ge (Complex.re_le_norm _)
        nlinarith only [hn_ge, hsin_le1, hr0]
      · rcases le_or_gt ‖invShiftAll3 t V k‖ (r / 2) with hnr | hnr
        · have htri := norm_sub_norm_le (r : ℂ) (invShiftAll3 t V k)
          rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hr0.le] at htri
          nlinarith only [htri, hnr, hsin_le1, hr0]
        · have hcos_neg : (-invShiftAll3 t V k).re < 0 := by simpa using hre
          have ha := arg_mem_Ioo_zero_pi_of_im_pos him_neg_pos
          have harg_gt : Real.pi / 2 < (-invShiftAll3 t V k).arg := by
            by_contra hle
            have hcos_nn : 0 ≤ Real.cos (-invShiftAll3 t V k).arg :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith only [ha.1, Real.pi_pos], not_lt.mp hle⟩
            have hre_nn : 0 ≤ (-invShiftAll3 t V k).re := by
              rw [complex_re_eq_norm_mul_cos_arg _ hnu]
              exact mul_nonneg (norm_nonneg _) hcos_nn
            linarith only [hcos_neg, hre_nn]
          have hsin_ge : Real.sin ε ≤ Real.sin (-invShiftAll3 t V k).arg := by
            rw [← Real.sin_pi_sub (-invShiftAll3 t V k).arg]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith only [hε0, Real.pi_pos]) (by linarith only [harg_gt])
              (by linarith only [hu_arg])
          have him_eq : |(invShiftAll3 t V k - (r : ℂ)).im| = (-invShiftAll3 t V k).im := by
            simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
            rw [abs_of_neg hu_im]; simp
          have h_im_ge : (r / 2) * Real.sin ε ≤ |(invShiftAll3 t V k - (r : ℂ)).im| := by
            rw [him_eq, complex_im_eq_norm_mul_sin_arg _ hnu, norm_neg]
            exact mul_le_mul hnr.le hsin_ge hsin_pos.le (norm_nonneg _)
          exact le_trans h_im_ge (Complex.abs_im_le_norm _)
    exact ⟨h_lo, h_hi⟩
  refine ⟨hnorm_bnd, fun hnot => ?_⟩
  have hstrong := rotShift3_maps_O_ppp_KW58_strong hα0.le (by linarith only [hαh, Real.pi_gt_three])
    hU1
  have hU1_cut : leftShiftAll3 r (invShiftAll3 t V) ∈ invariantCutDomain3 := hU1.1.1
  have hU1_log : invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) ∈ TubeDomain logStripBase3 := by
    intro k
    have him : 0 < (-leftShiftAll3 r (invShiftAll3 t V) k).im := by simpa using hU1.2 k
    have ha := arg_mem_Ioo_zero_pi_of_im_pos him
    have hz : invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) k =
        Complex.log (-leftShiftAll3 r (invShiftAll3 t V) k) := rfl
    dsimp [TubeDomain, logStripBase3]
    rw [hz, Complex.log_im]
    exact abs_lt.mpr ⟨by linarith only [ha.1, Real.pi_pos], ha.2⟩
  have hW_case : (∀ k : Fin 3, α < (invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) k).im) ∧
      W ∈ O_ppp_KW58 := by
    rcases hstrong with ⟨k₀, _, hD⟩ | h_good
    · exact absurd hD hnot
    · exact h_good
  have hU1_arg : ∀ k : Fin 3,
      (invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) k).im =
        (-leftShiftAll3 r (invShiftAll3 t V) k).arg := fun k => by
    have := neg_invExpMap3_arg hU1_log k
    rw [invExpMap3_invLogMap3 hU1_cut] at this
    exact this.symm
  have hW_neg : ∀ k : Fin 3, (W k).im < 0 := hW_case.2.2
  have hW_cut : W ∈ invariantCutDomain3 := invariantCutDomain3_of_all_im_neg hW_neg
  have hW_log : invLogMap3 W ∈ TubeDomain logStripBase3 := by
    intro k
    have him : 0 < (-W k).im := by simpa using hW_neg k
    have ha := arg_mem_Ioo_zero_pi_of_im_pos him
    have hz : invLogMap3 W k = Complex.log (-W k) := rfl
    dsimp [TubeDomain, logStripBase3]
    rw [hz, Complex.log_im]
    exact abs_lt.mpr ⟨by linarith only [ha.1, Real.pi_pos], ha.2⟩
  have hW_arg_eq : ∀ k : Fin 3,
      (-W k).arg = (-leftShiftAll3 r (invShiftAll3 t V) k).arg - α := fun k => by
    have hZ : invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) ∈ TubeDomain pppStripBase3 := fun j =>
      ⟨by linarith only [hW_case.1 j, hα0], (abs_lt.mp (hU1_log j)).2⟩
    have heq : W = invExpMap3 (fun j =>
        invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) j - ((α : ℂ) * Complex.I)) := by
      dsimp [W, phiShift3]
      rw [← invExpMap3_invLogMap3 hU1_cut, invExpMap3_rotShift3_comp, invExpMap3_invLogMap3 hU1_cut]
    have hZ' : (fun j => invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) j -
        ((α : ℂ) * Complex.I)) ∈ TubeDomain logStripBase3 := fun j => by
      have him_eq : (invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) j -
          ((α : ℂ) * Complex.I)).im =
          (invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) j).im - α := by simp
      change |(invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) j -
          ((α : ℂ) * Complex.I)).im| < Real.pi
      rw [him_eq]
      exact abs_lt.mpr ⟨by linarith only [hW_case.1 j, Real.pi_pos],
        by linarith only [(hZ j).2, hα0]⟩
    rw [heq, neg_invExpMap3_arg hZ', ← hU1_arg k]
    simp
  have hU1_lt_V : ∀ k : Fin 3, (-leftShiftAll3 r (invShiftAll3 t V) k).arg ≤ (-V k).arg := fun k =>
    le_trans (neg_arg_leftShiftAll3_lt hr0.le (hU0.2 k))
      (neg_arg_invShiftAll3_lt ht0.le (hnegV k))
  have hW_lt_top : ∀ k : Fin 3, (-W k).arg < Real.pi - α - ε := fun k => by
    rw [hW_arg_eq k]
    linarith only [hU1_lt_V k, hV.2.2 k]
  have hW_sum_ge : 2 * Real.pi ≤ ∑ k : Fin 3, (-W k).arg := by
    by_contra hlt
    have hsum_lt : ∑ k : Fin 3, (-W k).arg < 2 * Real.pi := not_le.mp hlt
    have hball : invLogMap3 W ∈ TubeDomain ballXBase3 := by
      refine ⟨hW_log, ?_⟩
      have harg_im : ∀ k : Fin 3, (invLogMap3 W k).im = (-W k).arg := fun k => by
        have hneg := neg_invExpMap3_arg hW_log k
        rw [invExpMap3_invLogMap3 hW_cut] at hneg
        exact hneg.symm
      have hpos_im : ∀ k : Fin 3, 0 < (-W k).arg := fun k => by
        rw [hW_arg_eq k, ← hU1_arg k]; linarith only [hW_case.1 k]
      dsimp [TubeDomain, ballXBase3]
      rw [harg_im 0, harg_im 1, harg_im 2, abs_of_pos (hpos_im 0), abs_of_pos (hpos_im 1),
        abs_of_pos (hpos_im 2)]
      simpa [Fin.sum_univ_three] using hsum_lt
    have hW_mem := mem_m5D1Domain3_of_ballX hball
    rw [invExpMap3_invLogMap3 hW_cut] at hW_mem
    exact hnot hW_mem
  have hW_mem_Ioo : ∀ k : Fin 3, (-W k).arg ∈ Ioo (2 * α) (Real.pi - α - ε) := fun k => by
    refine ⟨?_, hW_lt_top k⟩
    have hs : (-W 0).arg + (-W 1).arg + (-W 2).arg = ∑ j : Fin 3, (-W j).arg :=
      (Fin.sum_univ_three fun j => (-W j).arg).symm
    fin_cases k <;> dsimp <;>
      linarith only [hW_sum_ge, hs, hW_lt_top 0, hW_lt_top 1, hW_lt_top 2, hε0]
  have hV_sum_ge : 2 * Real.pi + 3 * α ≤ ∑ k : Fin 3, (-V k).arg := by
    have hs1 : ∑ k : Fin 3, (-leftShiftAll3 r (invShiftAll3 t V) k).arg =
        ∑ k : Fin 3, (-W k).arg + 3 * α := by
      simp only [Fin.sum_univ_three, hW_arg_eq]; ring
    have hs2 : ∑ k : Fin 3, (-leftShiftAll3 r (invShiftAll3 t V) k).arg ≤
        ∑ k : Fin 3, (-V k).arg :=
      Finset.sum_le_sum fun k _ => hU1_lt_V k
    linarith only [hW_sum_ge, hs1, hs2]
  have hFV_lt : F_KW58_W V < -ε := by
    rcases hV.2.1 with hle | hlt
    · exfalso; linarith only [hle, hV_sum_ge, hα0]
    · exact hlt
  have hgt_U0 : 2 * Real.pi < ∑ k : Fin 3, (-invShiftAll3 t V k).arg := by
    have hs1 : ∑ k : Fin 3, (-leftShiftAll3 r (invShiftAll3 t V) k).arg ≤
        ∑ k : Fin 3, (-invShiftAll3 t V k).arg :=
      Finset.sum_le_sum fun k _ => neg_arg_leftShiftAll3_lt hr0.le (hU0.2 k)
    have hs0 : ∑ k : Fin 3, (-leftShiftAll3 r (invShiftAll3 t V) k).arg =
        ∑ k : Fin 3, (-W k).arg + 3 * α := by
      simp only [Fin.sum_univ_three, hW_arg_eq]; ring
    linarith only [hW_sum_ge, hs0, hs1, hα0]
  have hgt_U1 : 2 * Real.pi < ∑ k : Fin 3, (-leftShiftAll3 r (invShiftAll3 t V) k).arg := by
    have hs0 : ∑ k : Fin 3, (-leftShiftAll3 r (invShiftAll3 t V) k).arg =
        ∑ k : Fin 3, (-W k).arg + 3 * α := by
      simp only [Fin.sum_univ_three, hW_arg_eq]; ring
    linarith only [hW_sum_ge, hs0, hα0]
  have hFU0_le : F_KW58_W (invShiftAll3 t V) ≤ F_KW58_W V := by
    have hsp0 := R_star_W_spec hU0.2 hgt_U0
    set R' := R_star_W (invShiftAll3 t V)
    let R : ℝ := R' / (1 + t * R')
    have hden_pos : 0 < 1 + t * R' := by nlinarith only [ht0, hsp0.1]
    have hR : 0 < R := div_pos hsp0.1 hden_pos
    have hsub_pos : 0 < 1 - t * R := by
      have : 1 - t * R = 1 / (1 + t * R') := by dsimp [R]; field_simp; ring
      rw [this]; exact one_div_pos.mpr hden_pos
    have hR_eq : R' = R / (1 - t * R) := by
      have heq : 1 - t * R = 1 / (1 + t * R') := by dsimp [R]; field_simp; ring
      have hden' : 1 + R' * t ≠ 0 := by linarith only [hden_pos]
      rw [heq]; dsimp [R]; field_simp [hden_pos.ne', hden']
    have harg_eq : ∀ k : Fin 3,
        (-invShiftAll3 t V k).arg - ((R' : ℂ) - invShiftAll3 t V k).arg =
          (-V k).arg - ((R : ℂ) - V k).arg := fun k => by
      have hd := invShiftAll3_denom_ne_zero (t := t) (hnegV k)
      have ha1 : 0 < (-invShiftAll3 t V k).im := by simpa using hU0.2 k
      have hb1 : 0 < ((R' : ℂ) - invShiftAll3 t V k).im := by simpa using hU0.2 k
      have ha2 : 0 < (-V k).im := by simpa using hnegV k
      have hb2 : 0 < ((R : ℂ) - V k).im := by simpa using hnegV k
      have harg_div : ∀ {u v : ℂ}, 0 < u.im → 0 < v.im → u.arg - v.arg = (u / v).arg := by
        intro u v hu hv
        have hau := arg_mem_Ioo_zero_pi_of_im_pos hu
        have hav := arg_mem_Ioo_zero_pi_of_im_pos hv
        have hnz_u : u ≠ 0 := fun h => by simp [h] at hu
        have hnz_v : v ≠ 0 := fun h => by simp [h] at hv
        have hnp : 0 < ‖u‖ / ‖v‖ := div_pos (norm_pos_iff.mpr hnz_u) (norm_pos_iff.mpr hnz_v)
        have hrep : u / v = ((‖u‖ / ‖v‖ : ℝ) : ℂ) *
            Complex.exp (((u.arg - v.arg : ℝ) : ℂ) * Complex.I) := by
          have hu_eq := Complex.norm_mul_exp_arg_mul_I u
          have hv_eq := Complex.norm_mul_exp_arg_mul_I v
          conv_lhs => rw [← hu_eq, ← hv_eq]
          rw [mul_div_mul_comm, ← Complex.exp_sub]; push_cast; ring_nf
        rw [hrep, Complex.arg_real_mul _ hnp, Complex.arg_exp_mul_I,
          (toIocMod_eq_self Real.two_pi_pos).mpr]
        exact ⟨by linarith only [hau.1, hav.2], by linarith only [hau.2, hav.1]⟩
      rw [harg_div ha1 hb1, harg_div ha2 hb2]
      have hquot : (-invShiftAll3 t V k) / ((R' : ℂ) - invShiftAll3 t V k) =
          ((1 - t * R : ℝ) : ℂ) * ((-V k) / ((R : ℂ) - V k)) := by
        have hc1 : ((1 - t * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsub_pos.ne'
        have hRw_ne : (R : ℂ) - V k ≠ 0 := fun h => by
          have him : ((R : ℂ) - V k).im = 0 := by rw [h]; simp
          simp at him; linarith only [him, hnegV k]
        have hnum_eq : -invShiftAll3 t V k = (-V k) / (1 - (t : ℂ) * V k) := by
          simp [invShiftAll3, neg_div]
        have hden_eq : (R' : ℂ) - invShiftAll3 t V k =
            ((R : ℂ) - V k) / (((1 - t * R : ℝ) : ℂ) * (1 - (t : ℂ) * V k)) := by
          have hR'c : (R' : ℂ) = (R : ℂ) / ((1 - t * R : ℝ) : ℂ) := by
            rw [hR_eq]; push_cast; rfl
          simp only [invShiftAll3]
          rw [hR'c, div_sub_div _ _ hc1 hd]
          congr 1; push_cast; ring
        have hd' : 1 - V k * (t : ℂ) ≠ 0 := by rw [mul_comm]; exact hd
        rw [hnum_eq, hden_eq]
        field_simp [hd, hd', hRw_ne, hc1]
      rw [hquot, Complex.arg_real_mul _ hsub_pos]
    have him_V : (kw58SumLog R V).im = 2 * Real.pi := by
      have him' := hsp0.2
      rw [kw58SumLog_im] at him' ⊢
      simpa [harg_eq] using him'
    have hR_eq_star : R_star_W V = R := R_star_W_unique hnegV hR him_V
    have hre_eq : F_KW58_W (invShiftAll3 t V) = F_KW58_W V + 3 * Real.log (1 - t * R) := by
      dsimp [F_KW58_W]; rw [hR_eq_star, kw58SumLog_re, kw58SumLog_re]
      have hterm : ∀ k : Fin 3,
          Real.log ‖invShiftAll3 t V k‖ - Real.log ‖(R' : ℂ) - invShiftAll3 t V k‖ =
            (Real.log ‖V k‖ - Real.log ‖(R : ℂ) - V k‖) + Real.log (1 - t * R) := fun k => by
        have hd := invShiftAll3_denom_ne_zero (t := t) (hnegV k)
        have hnz_w : V k ≠ 0 := fun h => by have := hnegV k; rw [h] at this; simp at this
        have hnz_Rw : (R : ℂ) - V k ≠ 0 := fun h => by
          have him : ((R : ℂ) - V k).im = 0 := by rw [h]; simp
          simp at him; linarith only [him, hnegV k]
        have hnorm1 : ‖invShiftAll3 t V k‖ = ‖V k‖ / ‖1 - (t : ℂ) * V k‖ := by
          dsimp [invShiftAll3]; rw [norm_div]
        have hnorm2 : ‖(R' : ℂ) - invShiftAll3 t V k‖ =
            ‖(R : ℂ) - V k‖ / ((1 - t * R) * ‖1 - (t : ℂ) * V k‖) := by
          have hc1 : (1 - (t : ℂ) * (R : ℂ)) ≠ 0 := by
            have : 1 - (t : ℂ) * (R : ℂ) = ((1 - t * R : ℝ) : ℂ) := by push_cast; rfl
            rw [this]; exact Complex.ofReal_ne_zero.mpr hsub_pos.ne'
          have hc1' : (1 - (R : ℂ) * (t : ℂ)) ≠ 0 := by rw [mul_comm]; exact hc1
          have heq : (R' : ℂ) - invShiftAll3 t V k =
              ((R : ℂ) - V k) / (((1 - t * R : ℝ) : ℂ) * (1 - (t : ℂ) * V k)) := by
            simp only [invShiftAll3]; rw [hR_eq]; push_cast; field_simp [hc1, hc1', hd]; ring
          rw [heq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsub_pos.le]
        rw [hnorm1, hnorm2, Real.log_div (norm_ne_zero_iff.mpr hnz_w) (norm_ne_zero_iff.mpr hd),
          Real.log_div (norm_ne_zero_iff.mpr hnz_Rw)
            (mul_ne_zero hsub_pos.ne' (norm_ne_zero_iff.mpr hd)),
          Real.log_mul hsub_pos.ne' (norm_ne_zero_iff.mpr hd)]
        ring
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      ring
    have hlog_neg : Real.log (1 - t * R) < 0 :=
      Real.log_neg hsub_pos (by linarith only [mul_pos ht0 hR])
    linarith only [hre_eq, hlog_neg]
  have hFU1_le : F_KW58_W (leftShiftAll3 r (invShiftAll3 t V)) ≤ F_KW58_W (invShiftAll3 t V) := by
    let γ : ℝ → Fin 3 → ℂ := fun s => leftShiftAll3 s (invShiftAll3 t V)
    let dγ : ℝ → Fin 3 → ℂ := fun _ _ => -1
    have hγ_im : ∀ s : ℝ, ∀ k : Fin 3, (γ s k).im < 0 := fun s => leftShiftAll3_im_neg hU0.2
    have hgt_all : ∀ s ∈ Icc 0 r, 2 * Real.pi < ∑ k : Fin 3, (-γ s k).arg := fun s hs => by
      have hs_mono : ∀ k : Fin 3, (-γ r k).arg ≤ (-γ s k).arg := fun k => by
        have heq : γ r k = γ s k - ((r - s : ℝ) : ℂ) := by
          dsimp [γ, leftShiftAll3]; push_cast; ring
        rw [heq]
        exact neg_arg_leftShiftAll3_lt (sub_nonneg.mpr hs.2) (hγ_im s k)
      exact lt_of_lt_of_le hgt_U1 (Finset.sum_le_sum fun k _ => hs_mono k)
    have hγ_deriv : ∀ s : ℝ, ∀ k : Fin 3, HasDerivAt (fun x => γ x k) (dγ s k) s := fun s k => by
      dsimp [γ, leftShiftAll3, dγ]
      exact ((hasDerivAt_const s _).sub (hasDerivAt_id s).ofReal_comp).congr_deriv
        (by push_cast; ring)
    have hanti : StrictAntiOn (fun x => F_KW58_W (γ x)) (Icc 0 r) := by
      have hderiv_neg : ∀ s ∈ Icc 0 r,
          HasDerivAt (fun x => F_KW58_W (γ x))
            (-( (∑ k : Fin 3, (dγ s k / γ s k + dγ s k / ((R_star_W (γ s) : ℂ) - γ s k))) *
              starRingEnd ℂ (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹) ).im /
              (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹).im) s ∧
            -( (∑ k : Fin 3, (dγ s k / γ s k + dγ s k / ((R_star_W (γ s) : ℂ) - γ s k))) *
              starRingEnd ℂ (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹) ).im /
              (∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹).im < 0 := fun s hs => by
        have hsp_s := R_star_W_spec (hγ_im s) (hgt_all s hs)
        have hd := hasDerivAt_R_star_and_F_KW58_along_curve (hγ_deriv s) (hγ_im s) (hgt_all s hs)
        refine ⟨hd.2, ?_⟩
        let B := ∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹
        let A := ∑ k : Fin 3, (-γ s k)⁻¹
        have hU_eq : (∑ k : Fin 3, (dγ s k / γ s k + dγ s k / ((R_star_W (γ s) : ℂ) - γ s k))) =
            A - B := by
          simp only [dγ, A, B]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_; ring
        have hB_im : B.im < 0 := by
          dsimp [B]; rw [Complex.im_sum]
          refine Finset.sum_neg (fun k _ => ?_) Finset.univ_nonempty
          have hRw : 0 < ((R_star_W (γ s) : ℂ) - γ s k).im := by simpa using hγ_im s k
          rw [Complex.inv_im]
          exact div_neg_of_neg_of_pos (neg_neg_of_pos hRw)
            (Complex.normSq_pos.mpr fun h => by simp [h] at hRw)
        have hAB_im : (A * starRingEnd ℂ B).im < 0 :=
          sum_inv_neg_mul_conj_sum_inv_im_neg (hγ_im s) hsp_s.1 hsp_s.2
        have hnum : ((A - B) * starRingEnd ℂ B).im = (A * starRingEnd ℂ B).im := by
          rw [sub_mul]
          have hBn : (B * starRingEnd ℂ B).im = 0 := by simp [Complex.mul_im]; ring
          rw [Complex.sub_im, hBn, sub_zero]
        rw [hU_eq]
        change -( ((A - B) * starRingEnd ℂ B).im ) / B.im < 0
        rw [hnum]
        exact div_neg_of_pos_of_neg (neg_pos.mpr hAB_im) hB_im
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 r)
        (fun s hs => (hderiv_neg s hs).1.continuousAt.continuousWithinAt) fun s hs => ?_
      rw [interior_Icc] at hs
      rw [(hderiv_neg s (Ioo_subset_Icc_self hs)).1.deriv]
      exact (hderiv_neg s (Ioo_subset_Icc_self hs)).2
    have h0 : γ 0 = invShiftAll3 t V := by ext k; simp [γ, leftShiftAll3]
    have hlt := hanti ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0
    change F_KW58_W (γ r) < F_KW58_W (γ 0) at hlt
    rw [h0] at hlt
    exact hlt.le
  have hFW_lt : 2 * Real.pi < ∑ k : Fin 3, (-W k).arg →
      F_KW58_W W < F_KW58_W (leftShiftAll3 r (invShiftAll3 t V)) := fun hW_gt => by
    let U₁ := leftShiftAll3 r (invShiftAll3 t V)
    let γ : ℝ → Fin 3 → ℂ := fun s => rotShift3 s U₁
    let dγ : ℝ → Fin 3 → ℂ := fun s k => -Complex.I * γ s k
    have hZ_ppp : invLogMap3 U₁ ∈ TubeDomain pppStripBase3 := fun k =>
      ⟨by linarith only [hW_case.1 k, hα0], (abs_lt.mp (hU1_log k)).2⟩
    have hZ_s_ppp : ∀ s ∈ Icc 0 α, (fun k => invLogMap3 U₁ k - ((s : ℂ) * Complex.I)) ∈
        TubeDomain pppStripBase3 := fun s hs k => by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
      exact ⟨by linarith only [hW_case.1 k, hs.2], by linarith only [(hZ_ppp k).2, hs.1]⟩
    have hγ_im : ∀ s ∈ Icc 0 α, ∀ k : Fin 3, (γ s k).im < 0 := fun s hs k => by
      have hZs_log := pppStripBase3_subset_logStripBase3 (hZ_s_ppp s hs)
      have heq_s : γ s = invExpMap3 (fun j => invLogMap3 U₁ j - ((s : ℂ) * Complex.I)) := by
        dsimp [γ, U₁]
        rw [← invExpMap3_invLogMap3 hU1_cut, invExpMap3_rotShift3_comp,
          invExpMap3_invLogMap3 hU1_cut]
      rw [heq_s]; exact (invExpMap3_im_neg_iff hZs_log k).mpr (hZ_s_ppp s hs k).1
    have hgt_all : ∀ s ∈ Icc 0 α, 2 * Real.pi < ∑ k : Fin 3, (-γ s k).arg := fun s hs => by
      have hZs_log := pppStripBase3_subset_logStripBase3 (hZ_s_ppp s hs)
      have heq_s : γ s = invExpMap3 (fun j => invLogMap3 U₁ j - ((s : ℂ) * Complex.I)) := by
        dsimp [γ, U₁]
        rw [← invExpMap3_invLogMap3 hU1_cut, invExpMap3_rotShift3_comp,
          invExpMap3_invLogMap3 hU1_cut]
      rw [heq_s]
      have hsum_gt : 2 * Real.pi < ∑ k : Fin 3, (invLogMap3 U₁ k - ((s : ℂ) * Complex.I)).im := by
        have hle_s : ∑ k : Fin 3, (-W k).arg ≤
            ∑ k : Fin 3, (invLogMap3 U₁ k - ((s : ℂ) * Complex.I)).im :=
          Finset.sum_le_sum fun k _ => by
            simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
            rw [hW_arg_eq k, ← hU1_arg k]; linarith only [hs.2]
        exact lt_of_lt_of_le hW_gt hle_s
      simpa [neg_invExpMap3_arg hZs_log] using hsum_gt
    have hγ_deriv : ∀ s : ℝ, ∀ k : Fin 3, HasDerivAt (fun x => γ x k) (dγ s k) s := fun s k => by
      have h1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * Complex.I) (-Complex.I) s := by
        simpa using (((hasDerivAt_id s).ofReal_comp.neg).mul_const Complex.I)
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * Complex.I) * U₁ k)
          (Complex.exp (-(s : ℂ) * Complex.I) * -Complex.I * U₁ k) s :=
        (h1.cexp).mul_const (U₁ k)
      exact h2.congr_deriv (by dsimp [dγ, γ, rotShift3]; ring)
    have hderiv_neg : ∀ s ∈ Icc 0 α,
        ∃ d : ℝ, HasDerivAt (fun x => F_KW58_W (γ x)) d s ∧ d < 0 := fun s hs => by
      have hsp_s := R_star_W_spec (hγ_im s hs) (hgt_all s hs)
      have hd := hasDerivAt_R_star_and_F_KW58_along_curve (hγ_deriv s) (hγ_im s hs) (hgt_all s hs)
      refine ⟨_, hd.2, ?_⟩
      let B := ∑ k : Fin 3, ((R_star_W (γ s) : ℂ) - γ s k)⁻¹
      have hU_eq :
          (∑ k : Fin 3, (dγ s k / γ s k + dγ s k / ((R_star_W (γ s) : ℂ) - γ s k))) =
            -Complex.I * (R_star_W (γ s) : ℂ) * B := by
        dsimp [B, dγ]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hnz1 : γ s k ≠ 0 := fun h => by have := hγ_im s hs k; rw [h] at this; simp at this
        have hnz2 : (R_star_W (γ s) : ℂ) - γ s k ≠ 0 := fun h => by
          have := hγ_im s hs k
          have h0 : ((R_star_W (γ s) : ℂ) - γ s k).im = 0 := by rw [h]; simp
          simp at h0; linarith only [this, h0]
        field_simp; ring
      have hB_im : B.im < 0 := by
        dsimp [B]; rw [Complex.im_sum]
        refine Finset.sum_neg (fun k _ => ?_) Finset.univ_nonempty
        have hRw : 0 < ((R_star_W (γ s) : ℂ) - γ s k).im := by simpa using hγ_im s hs k
        rw [Complex.inv_im]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos hRw)
          (Complex.normSq_pos.mpr fun h => by simp [h] at hRw)
      have hB_ne : B ≠ 0 := fun h => by simp [h] at hB_im
      have hprod : (-Complex.I * (R_star_W (γ s) : ℂ) * B * starRingEnd ℂ B).im =
          -(R_star_W (γ s) * Complex.normSq B) := by
        rw [mul_assoc, mul_assoc, Complex.mul_conj]; simp [Complex.mul_im]
      rw [hU_eq, hprod]
      have hnum_pos : 0 < -(-(R_star_W (γ s) * Complex.normSq B)) :=
        neg_pos.mpr (neg_neg_of_pos (mul_pos hsp_s.1 (Complex.normSq_pos.mpr hB_ne)))
      exact div_neg_of_pos_of_neg hnum_pos hB_im
    have hanti : StrictAntiOn (fun x => F_KW58_W (γ x)) (Icc 0 α) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 α)
        (fun s hs => by
          obtain ⟨_, hd, _⟩ := hderiv_neg s hs
          exact hd.continuousAt.continuousWithinAt) fun s hs => ?_
      rw [interior_Icc] at hs
      obtain ⟨d, hd_deriv, hd_neg⟩ := hderiv_neg s (Ioo_subset_Icc_self hs)
      rw [hd_deriv.deriv]
      exact hd_neg
    have h0 : γ 0 = U₁ := by ext k; simp [γ, rotShift3]
    have hlt := hanti ⟨le_rfl, hα0.le⟩ ⟨hα0.le, le_rfl⟩ hα0
    change F_KW58_W (γ α) < F_KW58_W (γ 0) at hlt
    rw [h0] at hlt
    exact hlt
  refine ⟨hW_mem_Ioo, hW_sum_ge, hV_sum_ge, hFV_lt, fun hW_gt => ?_⟩
  exact lt_trans (hFW_lt hW_gt) (lt_of_le_of_lt (le_trans hFU1_le hFU0_le) hFV_lt)

lemma isOpen_m5D1Domain3_union_S_sub {α r t ε : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 4)
    (hr0 : 0 < r) (ht0 : 0 < t) (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2) :
    IsOpen (m5D1Domain3 ∪ S_sub α r t ε) := by
  rw [Metric.isOpen_iff]
  intro W hW
  rcases hW with hD | hS
  · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_m5D1Domain3 W hD
    exact ⟨δ, hδ, hsub.trans Set.subset_union_left⟩
  · by_cases hD : W ∈ m5D1Domain3
    · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_m5D1Domain3 W hD
      exact ⟨δ, hδ, hsub.trans Set.subset_union_left⟩
    · rcases hS with ⟨V₀, hV₀, rfl⟩
      have h_bnds := (S_sub_bounds hα0 hαh hr0 ht0 hε0 hεpi hV₀).2 hD
      let W₀ := phiShift3 α r t V₀
      have hV₀_eq : invPhiShift3 α r t W₀ = V₀ := by
        ext k
        have heq : Complex.exp ((α : ℂ) * Complex.I) * W₀ k + (r : ℂ) = invShiftAll3 t V₀ k := by
          dsimp [W₀, phiShift3, rotShift3, leftShiftAll3]
          rw [← mul_assoc, ← Complex.exp_add,
            show (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 by ring,
            Complex.exp_zero, one_mul, sub_add_cancel]
        have hd := invShiftAll3_denom_ne_zero (t := t) (hV₀.1.2 k)
        have hd' : 1 - V₀ k * (t : ℂ) ≠ 0 := by rw [mul_comm]; exact hd
        have h1 : 1 + (t : ℂ) * (V₀ k / (1 - (t : ℂ) * V₀ k)) = 1 / (1 - (t : ℂ) * V₀ k) := by
          field_simp [hd]; ring
        dsimp [invPhiShift3]
        rw [heq]
        dsimp [invShiftAll3] at h1 ⊢
        rw [h1]
        field_simp [hd, hd']
      have hcont_V : ContinuousAt (invPhiShift3 α r t) W₀ := by
        refine continuousAt_pi.mpr fun k => ?_
        have hnum : ContinuousAt (fun W : Fin 3 → ℂ =>
            Complex.exp ((α : ℂ) * Complex.I) * W k + (r : ℂ)) W₀ :=
          (continuousAt_const.mul (continuousAt_apply k W₀)).add continuousAt_const
        have hden : ContinuousAt (fun W : Fin 3 → ℂ =>
            1 + (t : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * W k + (r : ℂ))) W₀ :=
          continuousAt_const.add (continuousAt_const.mul hnum)
        have hnz : 1 + (t : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * W₀ k + (r : ℂ)) ≠ 0 := by
          have heq : Complex.exp ((α : ℂ) * Complex.I) * W₀ k + (r : ℂ) = invShiftAll3 t V₀ k := by
            dsimp [W₀, phiShift3, rotShift3, leftShiftAll3]
            rw [← mul_assoc, ← Complex.exp_add,
              show (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 by ring,
              Complex.exp_zero, one_mul, sub_add_cancel]
          rw [heq]
          have hd := invShiftAll3_denom_ne_zero (t := t) (hV₀.1.2 k)
          have h1 : 1 + (t : ℂ) * (V₀ k / (1 - (t : ℂ) * V₀ k)) = 1 / (1 - (t : ℂ) * V₀ k) := by
            field_simp [hd]; ring
          dsimp [invShiftAll3]
          rw [h1]; exact one_div_ne_zero hd
        exact hnum.div hden hnz
      have hgt0 : 2 * Real.pi < ∑ k : Fin 3, (-V₀ k).arg := by linarith only [h_bnds.2.2.1, hα0]
      have hev : ∀ᶠ W' in 𝓝 W₀,
          (∀ k : Fin 3, (invPhiShift3 α r t W' k).im < 0) ∧
          2 * Real.pi < ∑ k : Fin 3, (-invPhiShift3 α r t W' k).arg ∧
          F_KW58_W (invPhiShift3 α r t W') < -ε ∧
          (∀ k : Fin 3, (-invPhiShift3 α r t W' k).arg < Real.pi - ε) ∧
          (∀ k : Fin 3,
            1 + (t : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * W' k + (r : ℂ)) ≠ 0) := by
        have h1 : ∀ᶠ W' in 𝓝 W₀, ∀ k : Fin 3, (invPhiShift3 α r t W' k).im < 0 :=
          eventually_all.mpr fun k =>
            ((Complex.continuous_im.continuousAt.comp
              ((continuousAt_apply k (invPhiShift3 α r t W₀)).comp hcont_V)).eventually
              (isOpen_Iio.mem_nhds (by dsimp; rw [hV₀_eq]; exact hV₀.1.2 k)))
        have harg_c : ∀ k : Fin 3, ContinuousAt (fun W' => (-invPhiShift3 α r t W' k).arg) W₀ :=
          fun k => (Complex.continuousAt_arg (slitPlane_of_im_pos (by
            simpa [hV₀_eq] using hV₀.1.2 k))).comp
            ((continuousAt_apply k (invPhiShift3 α r t W₀)).comp hcont_V).neg
        have h2 : ∀ᶠ W' in 𝓝 W₀, 2 * Real.pi < ∑ k : Fin 3, (-invPhiShift3 α r t W' k).arg := by
          have hsum_c :
              ContinuousAt (fun W' => ∑ k : Fin 3, (-invPhiShift3 α r t W' k).arg) W₀ := by
            simp_rw [Fin.sum_univ_three]
            exact ((harg_c 0).add (harg_c 1)).add (harg_c 2)
          exact hsum_c.eventually (isOpen_Ioi.mem_nhds (by simpa [hV₀_eq] using hgt0))
        have h3 : ∀ᶠ W' in 𝓝 W₀, F_KW58_W (invPhiShift3 α r t W') < -ε :=
          ((hV₀_eq.symm ▸ continuousAt_F_KW58_W hV₀.1.2 hgt0).comp hcont_V).eventually
            (isOpen_Iio.mem_nhds (by dsimp; rw [hV₀_eq]; exact h_bnds.2.2.2.1))
        have h4 : ∀ᶠ W' in 𝓝 W₀, ∀ k : Fin 3, (-invPhiShift3 α r t W' k).arg < Real.pi - ε :=
          eventually_all.mpr fun k =>
            (harg_c k).eventually (isOpen_Iio.mem_nhds (by dsimp; rw [hV₀_eq]; exact hV₀.2.2 k))
        have h5 : ∀ᶠ W' in 𝓝 W₀, ∀ k : Fin 3,
            1 + (t : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * W' k + (r : ℂ)) ≠ 0 := by
          refine eventually_all.mpr fun k => ?_
          have hden : ContinuousAt (fun W : Fin 3 → ℂ =>
              1 + (t : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * W k + (r : ℂ))) W₀ :=
            continuousAt_const.add (continuousAt_const.mul
              ((continuousAt_const.mul (continuous_apply k).continuousAt).add continuousAt_const))
          refine hden.eventually_ne ?_
          have heq : Complex.exp ((α : ℂ) * Complex.I) * W₀ k + (r : ℂ) = invShiftAll3 t V₀ k := by
            dsimp [W₀, phiShift3, rotShift3, leftShiftAll3]
            rw [← mul_assoc, ← Complex.exp_add,
              show (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 by ring,
              Complex.exp_zero, one_mul, sub_add_cancel]
          rw [heq]
          have hd := invShiftAll3_denom_ne_zero (t := t) (hV₀.1.2 k)
          have h1 : 1 + (t : ℂ) * (V₀ k / (1 - (t : ℂ) * V₀ k)) = 1 / (1 - (t : ℂ) * V₀ k) := by
            field_simp [hd]; ring
          dsimp [invShiftAll3]; rw [h1]; exact one_div_ne_zero hd
        exact h1.and (h2.and (h3.and (h4.and h5)))
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hev
      refine ⟨δ, hδ, fun W' hW' => Or.inr ?_⟩
      rcases hsub hW' with ⟨h_neg, h_gt, h_F, h_arg, h_den⟩
      refine ⟨invPhiShift3 α r t W', ⟨?_, Or.inr h_F, h_arg⟩, invPhiShift3_right_inv W' h_den⟩
      exact (F_KW58_W_lt_zero_iff h_neg h_gt).mpr (by linarith only [h_F, hε0])

lemma isConnected_m5D1Domain3_union_S_sub {α r t ε : ℝ} (hα0 : 0 < α) (hαh : α ≤ 1 / 4)
    (hr0 : 0 < r) (ht0 : 0 < t) :
    IsConnected (m5D1Domain3 ∪ S_sub α r t ε) := by
  let Ω := m5D1Domain3 ∪ S_sub α r t ε
  have hbase_mem : basePointInv3 ∈ Ω :=
    Set.mem_union_left _ (Or.inl (Or.inl (jostNegOctant3_subset_invariantPermutedTube3
      basePointInv3_mem_jostNegOctant3)))
  have hm5_cc : m5D1Domain3 ⊆ connectedComponentIn Ω basePointInv3 :=
    isConnected_m5D1Domain3.isPreconnected.subset_connectedComponentIn
      (Or.inl (Or.inl (jostNegOctant3_subset_invariantPermutedTube3
        basePointInv3_mem_jostNegOctant3))) Set.subset_union_left
  refine ⟨⟨basePointInv3, hbase_mem⟩, ?_⟩
  have h_sub_cc : Ω ⊆ connectedComponentIn Ω basePointInv3 := by
    rintro W (hD | ⟨V, hV, rfl⟩)
    · exact hm5_cc hD
    · by_cases h_le : ∃ k : Fin 3, (-V k).arg ≤ α
      · have hU0 := invShiftAll3_maps_O_ppp_KW58 ht0.le hV.1
        have hU1 := leftShiftAll3_maps_O_ppp_KW58 hr0.le hU0
        obtain ⟨k₀, hk₀⟩ := h_le
        have h_u1_le : (-leftShiftAll3 r (invShiftAll3 t V) k₀).arg ≤ α :=
          le_trans (neg_arg_leftShiftAll3_lt hr0.le (hU0.2 k₀))
            (le_trans (neg_arg_invShiftAll3_lt ht0.le (hV.1.2 k₀)) hk₀)
        have hU1_cut : leftShiftAll3 r (invShiftAll3 t V) ∈ invariantCutDomain3 := hU1.1.1
        have hU1_log : invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) ∈
            TubeDomain logStripBase3 := fun k => by
          have him : 0 < (-leftShiftAll3 r (invShiftAll3 t V) k).im := by simpa using hU1.2 k
          have ha := arg_mem_Ioo_zero_pi_of_im_pos him
          have hz : invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) k =
              Complex.log (-leftShiftAll3 r (invShiftAll3 t V) k) := rfl
          dsimp [TubeDomain, logStripBase3]; rw [hz, Complex.log_im]
          exact abs_lt.mpr ⟨by linarith only [ha.1, Real.pi_pos], ha.2⟩
        have hU1_im : (invLogMap3 (leftShiftAll3 r (invShiftAll3 t V)) k₀).im ≤ α := by
          have := neg_invExpMap3_arg hU1_log k₀
          rw [invExpMap3_invLogMap3 hU1_cut] at this
          linarith only [this, h_u1_le]
        have hstrong := rotShift3_maps_O_ppp_KW58_strong hα0.le
          (by linarith only [hαh, Real.pi_gt_three]) hU1
        rcases hstrong with ⟨_, _, hD1⟩ | ⟨hgt_all, _⟩
        · exact hm5_cc hD1
        · exfalso; linarith only [hgt_all k₀, hU1_im]
      · push Not at h_le
        let m₀ : ℝ := min ((-V 0).arg) (min ((-V 1).arg) ((-V 2).arg))
        have hm0_gt : α < m₀ := lt_min (h_le 0) (lt_min (h_le 1) (h_le 2))
        let s₁ : ℝ := m₀ - α / 2
        have hs1_pos : 0 < s₁ := by dsimp [s₁]; linarith only [hm0_gt, hα0]
        have hs1_lt : ∀ k : Fin 3, s₁ < (-V k).arg := fun k => by
          dsimp [s₁, m₀]
          fin_cases k <;> dsimp
          · have hm : min (-V 0).arg (min (-V 1).arg (-V 2).arg) ≤ (-V 0).arg := min_le_left _ _
            linarith only [hm, hα0]
          · have hm : min (-V 0).arg (min (-V 1).arg (-V 2).arg) ≤ (-V 1).arg :=
              le_trans (min_le_right _ _) (min_le_left _ _)
            linarith only [hm, hα0]
          · have hm : min (-V 0).arg (min (-V 1).arg (-V 2).arg) ≤ (-V 2).arg :=
              le_trans (min_le_right _ _) (min_le_right _ _)
            linarith only [hm, hα0]
        have hV_cut : V ∈ invariantCutDomain3 := hV.1.1.1
        have hV_log : invLogMap3 V ∈ TubeDomain logStripBase3 := fun k => by
          have him : 0 < (-V k).im := by simpa using hV.1.2 k
          have ha := arg_mem_Ioo_zero_pi_of_im_pos him
          have hz : invLogMap3 V k = Complex.log (-V k) := rfl
          dsimp [TubeDomain, logStripBase3]; rw [hz, Complex.log_im]
          exact abs_lt.mpr ⟨by linarith only [ha.1, Real.pi_pos], ha.2⟩
        have hV_arg : ∀ k : Fin 3, (invLogMap3 V k).im = (-V k).arg := fun k => by
          have hneg := neg_invExpMap3_arg hV_log k
          rw [invExpMap3_invLogMap3 hV_cut] at hneg
          exact hneg.symm
        let γ : ℝ → Fin 3 → ℂ := fun s => phiShift3 α r t (rotShift3 s V)
        have h_rot_im : ∀ s ∈ Icc 0 s₁, ∀ k : Fin 3, (rotShift3 s V k).im < 0 := fun s hs k => by
          have hZs : (fun j => invLogMap3 V j - ((s : ℂ) * Complex.I)) ∈
              TubeDomain pppStripBase3 := fun j => by
            simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
            have := hV_arg j
            have hj_lt := hs1_lt j
            exact ⟨by linarith only [this, hj_lt, hs.2],
              by linarith only [this, (abs_lt.mp (hV_log j)).2, hs.1]⟩
          have heq : rotShift3 s V =
              invExpMap3 (fun j => invLogMap3 V j - ((s : ℂ) * Complex.I)) := by
            rw [← invExpMap3_invLogMap3 hV_cut, invExpMap3_rotShift3_comp,
              invExpMap3_invLogMap3 hV_cut]
          rw [heq]
          exact (invExpMap3_im_neg_iff (pppStripBase3_subset_logStripBase3 hZs) k).mpr (hZs k).1
        have h_rot_arg : ∀ s ∈ Icc 0 s₁, ∀ k : Fin 3,
            (-rotShift3 s V k).arg = (-V k).arg - s := fun s hs k => by
          have hZs : (fun j => invLogMap3 V j - ((s : ℂ) * Complex.I)) ∈
              TubeDomain logStripBase3 := fun j => by
            dsimp [TubeDomain, logStripBase3]
            simp only [abs_lt, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
            have := hV_arg j
            have hj_lt := hs1_lt j
            exact ⟨by linarith only [this, hj_lt, hs.2, Real.pi_pos],
              by linarith only [this, (abs_lt.mp (hV_log j)).2, hs.1]⟩
          have heq : rotShift3 s V =
              invExpMap3 (fun j => invLogMap3 V j - ((s : ℂ) * Complex.I)) := by
            rw [← invExpMap3_invLogMap3 hV_cut, invExpMap3_rotShift3_comp,
              invExpMap3_invLogMap3 hV_cut]
          rw [heq, neg_invExpMap3_arg hZs, ← hV_arg k]
          simp
        have hγ_cont : ContinuousOn γ (Icc 0 s₁) := by
          have h_rot : Continuous fun s : ℝ => rotShift3 s V :=
            continuous_pi fun k => ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp continuous_id).neg.mul continuous_const)).mul
              continuous_const)
          have h_inv : ContinuousOn (fun s : ℝ => invShiftAll3 t (rotShift3 s V)) (Icc 0 s₁) := by
            refine continuousOn_pi.mpr fun k s hs => ?_
            exact (((continuousAt_apply k _).comp h_rot.continuousAt).div
              (continuousAt_const.sub (continuousAt_const.mul
                ((continuousAt_apply k _).comp h_rot.continuousAt)))
              (invShiftAll3_denom_ne_zero (h_rot_im s hs k))).continuousWithinAt
          have h_left : Continuous fun W' : Fin 3 → ℂ => leftShiftAll3 r W' :=
            continuous_pi fun k => (continuous_apply k).sub continuous_const
          have h_ra : Continuous fun W' : Fin 3 → ℂ => rotShift3 α W' :=
            continuous_pi fun k => continuous_const.mul (continuous_apply k)
          exact h_ra.continuousOn.comp (h_left.continuousOn.comp h_inv (Set.mapsTo_univ _ _))
            (Set.mapsTo_univ _ _)
        have h_rot_mem : ∀ s ∈ Icc 0 s₁, rotShift3 s V ∈ O_ppp_sub ε := fun s hs => by
          have hcut_s : rotShift3 s V ∈ invariantCutDomain3 :=
            invariantCutDomain3_of_all_im_neg (h_rot_im s hs)
          have harg_lt : ∀ k : Fin 3, (-rotShift3 s V k).arg < Real.pi - ε := fun k => by
            rw [h_rot_arg s hs k]; linarith only [hV.2.2 k, hs.1]
          rcases le_or_gt (∑ k : Fin 3, (-rotShift3 s V k).arg) (2 * Real.pi) with hle | hgt
          · have hZs : (fun j => invLogMap3 V j - ((s : ℂ) * Complex.I)) ∈
                TubeDomain pppStripBase3 := fun j => by
              simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
              have := hV_arg j
              have hj_lt := hs1_lt j
              exact ⟨by linarith only [this, hj_lt, hs.2],
                by linarith only [this, (abs_lt.mp (hV_log j)).2, hs.1]⟩
            have heq : rotShift3 s V =
                invExpMap3 (fun j => invLogMap3 V j - ((s : ℂ) * Complex.I)) := by
              rw [← invExpMap3_invLogMap3 hV_cut, invExpMap3_rotShift3_comp,
                invExpMap3_invLogMap3 hV_cut]
            have hsum_le : ∑ j : Fin 3, (invLogMap3 V j - ((s : ℂ) * Complex.I)).im ≤
                2 * Real.pi := by
              have hs_eq : ∀ j : Fin 3, (invLogMap3 V j - ((s : ℂ) * Complex.I)).im =
                  (-rotShift3 s V j).arg := fun j => by
                rw [h_rot_arg s hs j, ← hV_arg j]; simp
              simpa [hs_eq] using hle
            have hmem := (invExpMap3_mem_U_ppp_log_iff hZs).mpr (Or.inl hsum_le)
            have hmem2 : invExpMap3 (fun j => invLogMap3 V j - ((s : ℂ) * Complex.I)) ∈
                kw58ExplicitSet3 := hmem.2
            rw [← heq] at hmem2
            exact ⟨⟨hmem2, h_rot_im s hs⟩, Or.inl hle, harg_lt⟩
          · rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
            · have hrot0 : rotShift3 0 V = V := by ext k; simp [rotShift3]
              simpa [hrot0] using hV
            · have hgt_x : ∀ x ∈ Icc 0 s, 2 * Real.pi < ∑ k : Fin 3, (-rotShift3 x V k).arg :=
                fun x hx => by
                have hx' : x ∈ Icc 0 s₁ := ⟨hx.1, le_trans hx.2 hs.2⟩
                have hs_le : ∑ k : Fin 3, (-rotShift3 s V k).arg ≤
                    ∑ k : Fin 3, (-rotShift3 x V k).arg :=
                  Finset.sum_le_sum fun k _ => by
                    rw [h_rot_arg s hs k, h_rot_arg x hx' k]; linarith only [hx.2]
                exact lt_of_lt_of_le hgt hs_le
              have hV_gt : 2 * Real.pi < ∑ k : Fin 3, (-V k).arg := by
                simpa [rotShift3] using hgt_x 0 ⟨le_rfl, hs_pos.le⟩
              have hFV_lt : F_KW58_W V < -ε := by
                rcases hV.2.1 with hle | hlt
                · exfalso; linarith only [hle, hV_gt]
                · exact hlt
              let γV : ℝ → Fin 3 → ℂ := fun x => rotShift3 x V
              let dγV : ℝ → Fin 3 → ℂ := fun x k => -Complex.I * γV x k
              have hγV_deriv : ∀ x : ℝ, ∀ k : Fin 3,
                  HasDerivAt (fun y => γV y k) (dγV x k) x := fun x k => by
                have h1 : HasDerivAt (fun y : ℝ => -(y : ℂ) * Complex.I) (-Complex.I) x := by
                  simpa using (((hasDerivAt_id x).ofReal_comp.neg).mul_const Complex.I)
                have h2 : HasDerivAt (fun y : ℝ => Complex.exp (-(y : ℂ) * Complex.I) * V k)
                    (Complex.exp (-(x : ℂ) * Complex.I) * -Complex.I * V k) x :=
                  (h1.cexp).mul_const (V k)
                exact h2.congr_deriv (by dsimp [dγV, γV, rotShift3]; ring)
              have hderiv_neg : ∀ x ∈ Icc 0 s,
                  HasDerivAt (fun y => F_KW58_W (γV y))
                    (-( (∑ k : Fin 3, (dγV x k / γV x k +
                        dγV x k / ((R_star_W (γV x) : ℂ) - γV x k))) *
                      starRingEnd ℂ (∑ k : Fin 3, ((R_star_W (γV x) : ℂ) - γV x k)⁻¹) ).im /
                      (∑ k : Fin 3, ((R_star_W (γV x) : ℂ) - γV x k)⁻¹).im) x ∧
                    -( (∑ k : Fin 3, (dγV x k / γV x k +
                        dγV x k / ((R_star_W (γV x) : ℂ) - γV x k))) *
                      starRingEnd ℂ (∑ k : Fin 3, ((R_star_W (γV x) : ℂ) - γV x k)⁻¹) ).im /
                      (∑ k : Fin 3, ((R_star_W (γV x) : ℂ) - γV x k)⁻¹).im < 0 := fun x hx => by
                have hx' : x ∈ Icc 0 s₁ := ⟨hx.1, le_trans hx.2 hs.2⟩
                have hsp_x := R_star_W_spec (h_rot_im x hx') (hgt_x x hx)
                have hd := hasDerivAt_R_star_and_F_KW58_along_curve (hγV_deriv x) (h_rot_im x hx')
                  (hgt_x x hx)
                refine ⟨hd.2, ?_⟩
                let B := ∑ k : Fin 3, ((R_star_W (γV x) : ℂ) - γV x k)⁻¹
                have hU_eq : (∑ k : Fin 3, (dγV x k / γV x k +
                    dγV x k / ((R_star_W (γV x) : ℂ) - γV x k))) =
                    -Complex.I * (R_star_W (γV x) : ℂ) * B := by
                  dsimp [B, dγV]; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  have hnz1 : γV x k ≠ 0 := fun h => by
                    have him := h_rot_im x hx' k
                    dsimp [γV] at h; rw [h] at him; simp at him
                  have hnz2 : (R_star_W (γV x) : ℂ) - γV x k ≠ 0 := fun h => by
                    have him := h_rot_im x hx' k
                    have h0 : ((R_star_W (γV x) : ℂ) - γV x k).im = 0 := by rw [h]; simp
                    dsimp [γV] at h0; simp at h0; linarith only [him, h0]
                  field_simp; ring
                have hB_im : B.im < 0 := by
                  dsimp [B]; rw [Complex.im_sum]
                  refine Finset.sum_neg (fun k _ => ?_) Finset.univ_nonempty
                  have hRw : 0 < ((R_star_W (γV x) : ℂ) - γV x k).im := by
                    simpa using h_rot_im x hx' k
                  rw [Complex.inv_im]
                  exact div_neg_of_neg_of_pos (neg_neg_of_pos hRw)
                    (Complex.normSq_pos.mpr fun h => by simp [h] at hRw)
                have hB_ne : B ≠ 0 := fun h => by simp [h] at hB_im
                have hprod : (-Complex.I * (R_star_W (γV x) : ℂ) * B * starRingEnd ℂ B).im =
                    -(R_star_W (γV x) * Complex.normSq B) := by
                  rw [mul_assoc, mul_assoc, Complex.mul_conj]; simp [Complex.mul_im]
                rw [hU_eq, hprod]
                have hnum_pos : 0 < -(-(R_star_W (γV x) * Complex.normSq B)) :=
                  neg_pos.mpr (neg_neg_of_pos (mul_pos hsp_x.1 (Complex.normSq_pos.mpr hB_ne)))
                exact div_neg_of_pos_of_neg hnum_pos hB_im
              have hanti : StrictAntiOn (fun y => F_KW58_W (γV y)) (Icc 0 s) := by
                refine strictAntiOn_of_deriv_neg (convex_Icc 0 s)
                  (fun x hx => (hderiv_neg x hx).1.continuousAt.continuousWithinAt) fun x hx => ?_
                rw [interior_Icc] at hx
                rw [(hderiv_neg x (Ioo_subset_Icc_self hx)).1.deriv]
                exact (hderiv_neg x (Ioo_subset_Icc_self hx)).2
              have h0 : γV 0 = V := by ext k; simp [γV, rotShift3]
              have hF0_neg : F_KW58_W V < 0 := (F_KW58_W_lt_zero_iff hV.1.2 hV_gt).mp hV.1
              have hFs_neg : F_KW58_W (rotShift3 s V) < 0 := by
                have hlt := hanti ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos
                change F_KW58_W (γV s) < F_KW58_W (γV 0) at hlt
                rw [h0] at hlt
                exact lt_trans hlt hF0_neg
              have hFs_lt : F_KW58_W (rotShift3 s V) < -ε := by
                have hlt := hanti ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos
                change F_KW58_W (γV s) < F_KW58_W (γV 0) at hlt
                rw [h0] at hlt
                exact lt_trans hlt hFV_lt
              have hmem_s := (F_KW58_W_lt_zero_iff (h_rot_im s hs) hgt).mpr hFs_neg
              exact ⟨hmem_s, Or.inr hFs_lt, harg_lt⟩
        have hγ_sub : γ '' Icc 0 s₁ ⊆ Ω := fun _ ⟨s, hs, hsq⟩ =>
          hsq ▸ Or.inr ⟨rotShift3 s V, h_rot_mem s hs, rfl⟩
        have hγ_s1 : γ s₁ ∈ m5D1Domain3 := by
          have hVs1 := h_rot_mem s₁ ⟨hs1_pos.le, le_rfl⟩
          have hU0 := invShiftAll3_maps_O_ppp_KW58 ht0.le hVs1.1
          have hU1 := leftShiftAll3_maps_O_ppp_KW58 hr0.le hU0
          have h_min_eq : ∃ k₀ : Fin 3, (-V k₀).arg = m₀ := by
            rcases min_cases ((-V 0).arg) (min ((-V 1).arg) ((-V 2).arg)) with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact ⟨0, hm.symm⟩
            · rcases min_cases ((-V 1).arg) ((-V 2).arg) with ⟨hm2, _⟩ | ⟨hm2, _⟩
              · exact ⟨1, (hm.trans hm2).symm⟩
              · exact ⟨2, (hm.trans hm2).symm⟩
          obtain ⟨k₀, hk₀⟩ := h_min_eq
          have hs1_arg : (-rotShift3 s₁ V k₀).arg ≤ α := by
            rw [h_rot_arg s₁ ⟨hs1_pos.le, le_rfl⟩ k₀, hk₀]
            dsimp [s₁]; linarith only [hα0]
          have h_u1_le : (-leftShiftAll3 r (invShiftAll3 t (rotShift3 s₁ V)) k₀).arg ≤ α :=
            le_trans (neg_arg_leftShiftAll3_lt hr0.le (hU0.2 k₀))
              (le_trans (neg_arg_invShiftAll3_lt ht0.le (hVs1.1.2 k₀)) hs1_arg)
          have hU1_cut := hU1.1.1
          have hU1_log : invLogMap3 (leftShiftAll3 r (invShiftAll3 t (rotShift3 s₁ V))) ∈
              TubeDomain logStripBase3 := fun k => by
            have him : 0 < (-leftShiftAll3 r (invShiftAll3 t (rotShift3 s₁ V)) k).im := by
              simpa using hU1.2 k
            have ha := arg_mem_Ioo_zero_pi_of_im_pos him
            have hz : invLogMap3 (leftShiftAll3 r (invShiftAll3 t (rotShift3 s₁ V))) k =
                Complex.log (-leftShiftAll3 r (invShiftAll3 t (rotShift3 s₁ V)) k) := rfl
            dsimp [TubeDomain, logStripBase3]; rw [hz, Complex.log_im]
            exact abs_lt.mpr ⟨by linarith only [ha.1, Real.pi_pos], ha.2⟩
          have hU1_im :
              (invLogMap3 (leftShiftAll3 r (invShiftAll3 t (rotShift3 s₁ V))) k₀).im ≤ α := by
            have := neg_invExpMap3_arg hU1_log k₀
            rw [invExpMap3_invLogMap3 hU1_cut] at this
            linarith only [this, h_u1_le]
          have hstrong := rotShift3_maps_O_ppp_KW58_strong hα0.le
            (by linarith only [hαh, Real.pi_gt_three]) hU1
          rcases hstrong with ⟨_, _, hD1⟩ | ⟨hgt_all, _⟩
          · exact hD1
          · exfalso; linarith only [hgt_all k₀, hU1_im]
        have hγ0 : γ 0 = phiShift3 α r t V := by
          have : rotShift3 0 V = V := by ext k; simp [rotShift3]
          simp [γ, this]
        have h_pre : IsPreconnected (γ '' Icc 0 s₁) :=
          isPreconnected_Icc.image γ hγ_cont
        have h_cc_s1 : connectedComponentIn Ω (γ s₁) = connectedComponentIn Ω basePointInv3 :=
          (connectedComponentIn_eq (hm5_cc hγ_s1)).symm
        have h_mem := h_pre.subset_connectedComponentIn ⟨s₁, ⟨hs1_pos.le, le_rfl⟩, rfl⟩ hγ_sub
          ⟨0, ⟨le_rfl, hs1_pos.le⟩, hγ0⟩
        rwa [h_cc_s1] at h_mem
  have heq : Ω = connectedComponentIn Ω basePointInv3 :=
    Set.Subset.antisymm h_sub_cc (connectedComponentIn_subset Ω basePointInv3)
  change IsPreconnected Ω
  rw [heq]
  exact isPreconnected_connectedComponentIn

private lemma neg_mul_neg_arg_of_im_neg {u v : ℂ} (hu : u.im < 0) (hv : v.im < 0) :
    (-(u * v)).arg = (-u).arg + (-v).arg - Real.pi ∧
      (-(u * v)).arg < (-u).arg ∧ (-(u * v)).arg < (-v).arg := by
  have hu_pos : 0 < (-u).im := by simpa using hu
  have hv_pos : 0 < (-v).im := by simpa using hv
  have hau := arg_mem_Ioo_zero_pi_of_im_pos hu_pos
  have hav := arg_mem_Ioo_zero_pi_of_im_pos hv_pos
  have hnu : -u ≠ 0 := fun h => by simp [h] at hu_pos
  have hnv : -v ≠ 0 := fun h => by simp [h] at hv_pos
  have h_prod : -(u * v) = ((‖-u‖ * ‖-v‖ : ℝ) : ℂ) *
      Complex.exp ((((-u).arg + (-v).arg - Real.pi : ℝ) : ℂ) * Complex.I) := by
    have hu_eq := Complex.norm_mul_exp_arg_mul_I (-u)
    have hv_eq := Complex.norm_mul_exp_arg_mul_I (-v)
    have h_m1 : (-1 : ℂ) = Complex.exp (-((Real.pi : ℂ) * Complex.I)) := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    calc -(u * v) = (-1 : ℂ) * ((-u) * (-v)) := by ring
      _ = Complex.exp (-((Real.pi : ℂ) * Complex.I)) *
            ((↑‖-u‖ * Complex.exp (↑(-u).arg * Complex.I)) *
              (↑‖-v‖ * Complex.exp (↑(-v).arg * Complex.I))) := by
            rw [h_m1, hu_eq, hv_eq]
      _ = ((‖-u‖ * ‖-v‖ : ℝ) : ℂ) *
            Complex.exp ((((-u).arg + (-v).arg - Real.pi : ℝ) : ℂ) * Complex.I) := by
            have he := Complex.exp_add (-((Real.pi : ℂ) * Complex.I))
              ((((-u).arg : ℝ) : ℂ) * Complex.I + (((-v).arg : ℝ) : ℂ) * Complex.I)
            have he2 := Complex.exp_add ((((-u).arg : ℝ) : ℂ) * Complex.I)
              ((((-v).arg : ℝ) : ℂ) * Complex.I)
            rw [he2] at he
            have hexp : Complex.exp (-((Real.pi : ℂ) * Complex.I)) *
                  (Complex.exp (↑(-u).arg * Complex.I) * Complex.exp (↑(-v).arg * Complex.I)) =
                Complex.exp ((((-u).arg + (-v).arg - Real.pi : ℝ) : ℂ) * Complex.I) := by
              rw [← he]; congr 1; push_cast; ring
            rw [← hexp]; push_cast; ring
  have hnp : 0 < ‖-u‖ * ‖-v‖ := mul_pos (norm_pos_iff.mpr hnu) (norm_pos_iff.mpr hnv)
  have harg : (-(u * v)).arg = (-u).arg + (-v).arg - Real.pi := by
    rw [h_prod, Complex.arg_real_mul _ hnp, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr]
    exact ⟨by linarith only [hau.1, hav.1], by linarith only [hau.2, hav.2]⟩
  exact ⟨harg, by linarith only [harg, hav.2], by linarith only [harg, hau.2]⟩

private lemma rot_neg_im_neg {z : ℂ} {s : ℝ} (hz : z.im < 0) (hs0 : 0 ≤ s)
    (hs_lt : s < (-z).arg) :
    (Complex.exp (-((s : ℂ) * Complex.I)) * z).im < 0 := by
  have hzp : 0 < (-z).im := by simpa using hz
  have ha := arg_mem_Ioo_zero_pi_of_im_pos hzp
  have hnz : -z ≠ 0 := fun h => by simp [h] at hzp
  have hneg_eq : -(Complex.exp (-((s : ℂ) * Complex.I)) * z) =
      ((‖-z‖ : ℝ) : ℂ) * Complex.exp ((((-z).arg - s : ℝ) : ℂ) * Complex.I) := by
    have hz_eq := Complex.norm_mul_exp_arg_mul_I (-z)
    calc -(Complex.exp (-((s : ℂ) * Complex.I)) * z)
        = Complex.exp (-((s : ℂ) * Complex.I)) * (-z) := by ring
      _ = Complex.exp (-((s : ℂ) * Complex.I)) *
            ((‖-z‖ : ℂ) * Complex.exp (↑(-z).arg * Complex.I)) := by rw [hz_eq]
      _ = ((‖-z‖ : ℝ) : ℂ) * Complex.exp ((((-z).arg - s : ℝ) : ℂ) * Complex.I) := by
            rw [← mul_assoc, mul_comm (Complex.exp _) (‖-z‖ : ℂ), mul_assoc, ← Complex.exp_add]
            push_cast; ring_nf
  have hpos : 0 < (-(Complex.exp (-((s : ℂ) * Complex.I)) * z)).im := by
    rw [hneg_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    exact mul_pos (norm_pos_iff.mpr hnz)
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs_lt) (by linarith only [ha.2, hs0]))
  have h1 : (Complex.exp (-((s : ℂ) * Complex.I)) * z).im =
      -(-(Complex.exp (-((s : ℂ) * Complex.I)) * z)).im := by simp
  linarith only [h1, hpos]

lemma rotShift3_maps_m5D1Domain3 {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain pppStripBase3)
    (hD : invExpMap3 Z ∈ m5D1Domain3) {s : ℝ} (hs0 : 0 ≤ s)
    (hs_lt : ∀ k : Fin 3, 0 < (Z k).im - s) :
    invExpMap3 (fun k => Z k - ((s : ℂ) * Complex.I)) ∈ m5D1Domain3 := by
  have hstrip : Z ∈ TubeDomain logStripBase3 := pppStripBase3_subset_logStripBase3 hZ
  let Z' : Fin 3 → ℂ := fun k => Z k - ((s : ℂ) * Complex.I)
  have hZ'_im : ∀ k : Fin 3, (Z' k).im = (Z k).im - s := fun k => by simp [Z']
  have hZ'_ppp : Z' ∈ TubeDomain pppStripBase3 := fun k => by
    change (Z' k).im ∈ Ioo 0 Real.pi
    rw [hZ'_im k]; exact ⟨hs_lt k, by linarith only [(hZ k).2, hs0]⟩
  have hZ'_log : Z' ∈ TubeDomain logStripBase3 := pppStripBase3_subset_logStripBase3 hZ'_ppp
  rcases hD with (h_perm | h_boch) | ⟨Z₀, hZ₀, heq⟩
  · have hrot : invExpMap3 Z' = rotShift3 s (invExpMap3 Z) := by
      rw [invExpMap3_rotShift3_comp]
    rw [hrot]
    refine Or.inl (Or.inl ?_)
    rw [invariantPermutedTube3_eq_union_perm] at h_perm ⊢
    rcases Set.mem_iUnion.mp h_perm with ⟨q, hq⟩
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    change permInv3 q (invExpMap3 Z) ∈ invariantExtendedTube3 at hq
    rw [invariantExtendedTube3_eq_invariantTube11D3] at hq ⊢
    rcases hq with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, h0, h1, h2⟩
    let p := permInv3Equiv q
    have hp0 : invExpMap3 Z (p 0) = ζ₁ * ζ₂ := by
      rw [← permInv3_eq_comp q (invExpMap3 Z) 0]; exact h0
    have hp1 : invExpMap3 Z (p 1) = ξ₁ * ξ₂ := by
      rw [← permInv3_eq_comp q (invExpMap3 Z) 1]; exact h1
    have hW_arg : ∀ k : Fin 3, (-invExpMap3 Z k).arg = (Z k).im := fun k =>
      neg_invExpMap3_arg hstrip k
    have hs_half_0 : s / 2 < (-ζ₁).arg ∧ s / 2 < (-ζ₂).arg := by
      have hm := neg_mul_neg_arg_of_im_neg (by linarith only [hζ₁]) (by linarith only [hζ₂])
      rw [← hp0, hW_arg (p 0)] at hm
      have hsp0 : s < (Z (p 0)).im := by linarith only [hs_lt (p 0)]
      exact ⟨by linarith only [hm.2.1, hsp0, hs0], by linarith only [hm.2.2, hsp0, hs0]⟩
    have hs_half_1 : s / 2 < (-ξ₁).arg ∧ s / 2 < (-ξ₂).arg := by
      have hm := neg_mul_neg_arg_of_im_neg (by linarith only [hξ₁]) (by linarith only [hξ₂])
      rw [← hp1, hW_arg (p 1)] at hm
      have hsp1 : s < (Z (p 1)).im := by linarith only [hs_lt (p 1)]
      exact ⟨by linarith only [hm.2.1, hsp1, hs0], by linarith only [hm.2.2, hsp1, hs0]⟩
    let e := Complex.exp (-(((s / 2 : ℝ) : ℂ) * Complex.I))
    have he2 : e * e = Complex.exp (-((s : ℂ) * Complex.I)) := by
      dsimp [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    refine ⟨e * ζ₁, e * ζ₂, e * ξ₁, e * ξ₂,
      neg_pos.mpr (rot_neg_im_neg (by linarith only [hζ₁]) (by linarith only [hs0]) hs_half_0.1),
      neg_pos.mpr (rot_neg_im_neg (by linarith only [hζ₂]) (by linarith only [hs0]) hs_half_0.2),
      neg_pos.mpr (rot_neg_im_neg (by linarith only [hξ₁]) (by linarith only [hs0]) hs_half_1.1),
      neg_pos.mpr (rot_neg_im_neg (by linarith only [hξ₂]) (by linarith only [hs0]) hs_half_1.2),
      ?_, ?_, ?_⟩
    · calc permInv3 q (rotShift3 s (invExpMap3 Z)) 0
          = Complex.exp (-((s : ℂ) * Complex.I)) * (permInv3 q (invExpMap3 Z) 0) := by
              rw [permInv3_eq_comp, permInv3_eq_comp]; dsimp [rotShift3]; rw [neg_mul]
        _ = (e * e) * (ζ₁ * ζ₂) := by rw [he2, h0]
        _ = (e * ζ₁) * (e * ζ₂) := by ring
    · calc permInv3 q (rotShift3 s (invExpMap3 Z)) 1
          = Complex.exp (-((s : ℂ) * Complex.I)) * (permInv3 q (invExpMap3 Z) 1) := by
              rw [permInv3_eq_comp, permInv3_eq_comp]; dsimp [rotShift3]; rw [neg_mul]
        _ = (e * e) * (ξ₁ * ξ₂) := by rw [he2, h1]
        _ = (e * ξ₁) * (e * ξ₂) := by ring
    · calc permInv3 q (rotShift3 s (invExpMap3 Z)) 2
          = Complex.exp (-((s : ℂ) * Complex.I)) * (permInv3 q (invExpMap3 Z) 2) := by
              rw [permInv3_eq_comp, permInv3_eq_comp]; dsimp [rotShift3]; rw [neg_mul]
        _ = (e * e) * ((ζ₁ + ξ₁) * (ζ₂ + ξ₂)) := by rw [he2, h2]
        _ = (e * ζ₁ + e * ξ₁) * (e * ζ₂ + e * ξ₂) := by ring
  · rw [bochnerInvDomain3_eq_image_invExpMap3] at h_boch
    rcases h_boch with ⟨Z₀, hZ₀, heq⟩
    have hZ₀_ball := bochnerLogBase3_subset_ballXBase3 hZ₀
    have hZ_eq : Z₀ = Z := by
      have h_eq := congr_arg invLogMap3 heq
      rwa [invLogMap3_invExpMap3 (ballXBase3_subset_logStripBase3 hZ₀_ball),
        invLogMap3_invExpMap3 hstrip] at h_eq
    subst Z₀
    refine mem_m5D1Domain3_of_ballX ⟨hZ'_log, ?_⟩
    dsimp [TubeDomain, ballXBase3] at hZ₀_ball ⊢
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp only [Complex.ofReal_zero, zero_mul, Complex.zero_im, sub_zero]; exact hZ₀_ball.2
    · have h_abs_lt : ∀ k : Fin 3, |(Z k).im - ((s : ℂ) * Complex.I).im| < |(Z k).im| :=
        fun k => by
          rw [← Complex.sub_im]; change |(Z' k).im| < |(Z k).im|
          rw [hZ'_im k, abs_of_pos (hs_lt k), abs_of_pos (hZ k).1]; linarith only [hs_pos]
      linarith only [h_abs_lt 0, h_abs_lt 1, h_abs_lt 2, hZ₀_ball.2]
  · have hZ_eq : Z₀ = Z := by
      have h_eq := congr_arg invLogMap3 heq
      rwa [invLogMap3_invExpMap3 (ballXBase3_subset_logStripBase3 hZ₀),
        invLogMap3_invExpMap3 hstrip] at h_eq
    subst Z₀
    refine mem_m5D1Domain3_of_ballX ⟨hZ'_log, ?_⟩
    dsimp [TubeDomain, ballXBase3] at hZ₀ ⊢
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp only [Complex.ofReal_zero, zero_mul, Complex.zero_im, sub_zero]; exact hZ₀.2
    · have hlt : ∀ k : Fin 3, |(Z k).im - ((s : ℂ) * Complex.I).im| < |(Z k).im| := fun k => by
        rw [← Complex.sub_im]; change |(Z' k).im| < |(Z k).im|
        rw [hZ'_im k, abs_of_pos (hs_lt k), abs_of_pos (hZ k).1]; linarith only [hs_pos]
      linarith only [hlt 0, hlt 1, hlt 2, hZ₀.2]


end QFT

end
