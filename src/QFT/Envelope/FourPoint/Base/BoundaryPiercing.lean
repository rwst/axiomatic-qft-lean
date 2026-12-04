import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import QFT.Envelope.FourPoint.Base.SpacelikeBox6

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma p55_convexHull_box6_sub_strip {ε₀ δ : ℝ} (hδ : δ < 1 / 5) :
    convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪ p55_box6 ε₀ 1 1 δ 1 1) ⊆
      { y : Fin 6 → ℝ | |y 3| < 1 ∧ |y 4| < 1 } := by
  refine convexHull_min (Set.union_subset ?_ ?_) ?_
  · intro y hy
    exact ⟨hy.2.2.2.1, hy.2.2.2.2.1.trans (by linarith)⟩
  · intro y hy
    exact ⟨hy.2.2.2.1.trans (by linarith), hy.2.2.2.2.1⟩
  · intro u hu v hv s t hs ht hst
    have h_one : ∀ j : Fin 6, |u j| < 1 → |v j| < 1 → |(s • u + t • v) j| < 1 := by
      intro j huj hvj
      have htri : |s * u j + t * v j| ≤ s * |u j| + t * |v j| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
      have hlt : s * |u j| + t * |v j| < 1 := by
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · have ht1 : t = 1 := by linarith
          subst ht1; linarith
        · have h1 : s * |u j| < s * 1 := mul_lt_mul_of_pos_left huj hs_pos
          have h2 : t * |v j| ≤ t * 1 := mul_le_mul_of_nonneg_left hvj.le ht
          linarith
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using htri.trans_lt hlt
    exact ⟨h_one 3 hu.1 hv.1, h_one 4 hu.2 hv.2⟩

private lemma p55_bochner_convexHull_psiMap4 (ε₀ ε δ : ℝ)
    (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hδ_lt : δ < 1 / 5)
    (hsub : p55_psiMap4 ε '' TubeDomain (p55_box6 ε₀ 1 1 1 δ 1 ∪ p55_box6 ε₀ 1 1 δ 1 1) ⊆
      invariantPermutedTube4)
    {f : (Fin 6 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f invariantPermutedTube4) :
    ∃ g : (Fin 6 → ℂ) → ℂ,
      DifferentiableOn ℂ g (TubeDomain (convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪
        p55_box6 ε₀ 1 1 δ 1 1))) ∧
      Set.EqOn g (f ∘ p55_psiMap4 ε) (TubeDomain (p55_box6 ε₀ 1 1 1 δ 1 ∪
        p55_box6 ε₀ 1 1 δ 1 1)) := by
  let B₁ := p55_box6 ε₀ 1 1 1 δ 1
  let B₂ := p55_box6 ε₀ 1 1 δ 1 1
  have hB_ext := isHolomorphicExtensionDomainC_tubeDomain_convexHull_union
    (p55_isOpen_box6 ε₀ 1 1 1 δ 1) (p55_isOpen_box6 ε₀ 1 1 δ 1 1)
    (p55_convex_box6 ε₀ 1 1 1 δ 1) (p55_convex_box6 ε₀ 1 1 δ 1 1)
    ⟨0, p55_zero_mem_box6 hε₀ one_pos one_pos one_pos hδ one_pos,
      p55_zero_mem_box6 hε₀ one_pos one_pos hδ one_pos one_pos⟩
  have hstrip : TubeDomain (B₁ ∪ B₂) ⊆ { Z : Fin 6 → ℂ | |(Z 3).im| < 1 ∧ |(Z 4).im| < 1 } :=
    fun Z hZ => p55_convexHull_box6_sub_strip hδ_lt (subset_convexHull ℝ _ hZ)
  have h_comp_diff : DifferentiableOn ℂ (f ∘ p55_psiMap4 ε) (TubeDomain (B₁ ∪ B₂)) :=
    hf.comp ((p55_differentiableOn_psiMap4 ε).mono hstrip) fun Z hZ => hsub ⟨Z, hZ, rfl⟩
  exact hB_ext.2.2.2 (f ∘ p55_psiMap4 ε) h_comp_diff

def p55_sqrt (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z / 2)

lemma p55_sqrt_sq {z : ℂ} (hz : z ≠ 0) : p55_sqrt z ^ 2 = z := by
  dsimp [p55_sqrt]
  rw [← Complex.exp_nat_mul]
  have h : (2 : ℕ) * (Complex.log z / 2) = Complex.log z := by push_cast; ring
  rw [h, Complex.exp_log hz]

lemma p55_sqrt_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (p55_sqrt z).re := by
  have harg : |Complex.arg z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hlog : (Complex.log z / 2).im = Complex.arg z / 2 := by
    simp [Complex.log_im]
  have him_abs : |(Complex.log z / 2).im| < Real.pi / 2 := by
    rw [hlog, abs_div, abs_two]
    linarith [Real.pi_pos]
  have hcos : 0 < Real.cos (Complex.log z / 2).im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp him_abs], by linarith [abs_lt.mp him_abs]⟩
  dsimp [p55_sqrt]
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) hcos

lemma p55_sqrt_ofReal {x : ℝ} (hx : 0 < x) : p55_sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hz_pos : 0 < (x : ℂ).re := by simpa using hx
  have h1 : (p55_sqrt (x : ℂ)) ^ 2 = (Real.sqrt x : ℂ) ^ 2 := by
    rw [p55_sqrt_sq (Complex.ofReal_ne_zero.mpr hx.ne')]
    exact_mod_cast (Real.sq_sqrt hx.le).symm
  have hmul : (p55_sqrt (x : ℂ) - (Real.sqrt x : ℂ)) * (p55_sqrt (x : ℂ) + (Real.sqrt x : ℂ)) =
      0 := by
    linear_combination h1
  rcases mul_eq_zero.mp hmul with h | h
  · exact sub_eq_zero.mp h
  · exfalso
    have hre_sum : (p55_sqrt (x : ℂ) + (Real.sqrt x : ℂ)).re = 0 := by rw [h]; simp
    have h1re : 0 < (p55_sqrt (x : ℂ)).re := p55_sqrt_re_pos hz_pos
    have h2re : 0 < ((Real.sqrt x : ℂ)).re := by simpa using Real.sqrt_pos.mpr hx
    rw [Complex.add_re] at hre_sum
    linarith

lemma p55_differentiableAt_sqrt {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ p55_sqrt z := by
  have hdlog : DifferentiableAt ℂ Complex.log z := Complex.differentiableAt_log (Or.inl hz)
  exact (hdlog.div_const 2).cexp

private def p55_uF (w : ℂ) : ℂ :=
  (8 / 5 : ℂ) - p55_sqrt (-((27 / 20 : ℝ) : ℂ) / w)

private def p55_invF (w : ℂ) : ℂ :=
  Complex.I * Complex.log (p55_uF w + p55_sqrt (p55_uF w ^ 2 - 1))

private def p55_Uinv1 : Set ℂ :=
  { w : ℂ | w.re < 0 ∧ 1 < (p55_uF w).re ∧ 0 < (p55_uF w ^ 2 - 1).re }

private lemma p55_neg_ratio_re_pos {w : ℂ} (hw : w.re < 0) :
    0 < (-((27 / 20 : ℝ) : ℂ) / w).re := by
  have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr fun h0 => by
    rw [h0, Complex.zero_re] at hw; linarith
  have hre : (-((27 / 20 : ℝ) : ℂ) / w).re = -((27 / 20 : ℝ) * w.re) / Complex.normSq w := by
    rw [Complex.div_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  exact div_pos (by nlinarith) hns

private lemma p55_isOpen_Uinv1 : IsOpen p55_Uinv1 := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hw_ne : w ≠ 0 := fun h0 => by
    have h1 := hw.1; rw [h0, Complex.zero_re] at h1; linarith
  have h1_nhd : { v : ℂ | v.re < 0 } ∈ 𝓝 w :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw.1
  have hdiv_diff : DifferentiableAt ℂ (fun v : ℂ => -((27 / 20 : ℝ) : ℂ) / v) w := by
    have h_eq : (fun v : ℂ => -((27 / 20 : ℝ) : ℂ) / v) =
        fun v : ℂ => -((27 / 20 : ℝ) : ℂ) * v⁻¹ := by
      ext v; exact div_eq_mul_inv _ _
    rw [h_eq]
    exact (differentiableAt_const _).fun_mul (differentiableAt_inv hw_ne)
  have hu_diff : DifferentiableAt ℂ p55_uF w :=
    (differentiableAt_const (8 / 5 : ℂ)).sub
      ((p55_differentiableAt_sqrt (p55_neg_ratio_re_pos hw.1)).comp w hdiv_diff)
  have hu_nhd : { v : ℂ | 1 < (p55_uF v).re } ∈ 𝓝 w :=
    (Complex.continuous_re.continuousAt.comp hu_diff.continuousAt).preimage_mem_nhds
      ((isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).mem_nhds hw.2.1)
  have husq_nhd : { v : ℂ | 0 < (p55_uF v ^ 2 - 1).re } ∈ 𝓝 w :=
    (Complex.continuous_re.continuousAt.comp
      (((hu_diff.pow 2).sub (differentiableAt_const 1)).continuousAt)).preimage_mem_nhds
      ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hw.2.2)
  exact Filter.inter_mem h1_nhd (Filter.inter_mem hu_nhd husq_nhd)

private lemma p55_differentiableOn_invF : DifferentiableOn ℂ p55_invF p55_Uinv1 := by
  intro w hw
  have hw_ne : w ≠ 0 := fun h0 => by
    have h1 := hw.1; rw [h0, Complex.zero_re] at h1; linarith
  have hdiv_diff : DifferentiableAt ℂ (fun v : ℂ => -((27 / 20 : ℝ) : ℂ) / v) w := by
    have h_eq : (fun v : ℂ => -((27 / 20 : ℝ) : ℂ) / v) =
        fun v : ℂ => -((27 / 20 : ℝ) : ℂ) * v⁻¹ := by
      ext v; exact div_eq_mul_inv _ _
    rw [h_eq]
    exact (differentiableAt_const _).fun_mul (differentiableAt_inv hw_ne)
  have hu_diff : DifferentiableAt ℂ p55_uF w :=
    (differentiableAt_const (8 / 5 : ℂ)).sub
      ((p55_differentiableAt_sqrt (p55_neg_ratio_re_pos hw.1)).comp w hdiv_diff)
  have hs_diff : DifferentiableAt ℂ (p55_sqrt ∘ fun v : ℂ => p55_uF v ^ 2 - 1) w :=
    (p55_differentiableAt_sqrt hw.2.2).comp w ((hu_diff.pow 2).sub (differentiableAt_const 1))
  have harg_re : 0 < (p55_uF w + p55_sqrt (p55_uF w ^ 2 - 1)).re := by
    rw [Complex.add_re]
    linarith [hw.2.1, p55_sqrt_re_pos hw.2.2]
  have hlog_diff : DifferentiableAt ℂ
      (fun v : ℂ => Complex.log (p55_uF v + p55_sqrt (p55_uF v ^ 2 - 1))) w :=
    (hu_diff.add hs_diff).clog (Or.inl harg_re)
  exact ((differentiableAt_const Complex.I).fun_mul hlog_diff).differentiableWithinAt

private lemma p55_F_invF {w : ℂ} (hw : w ∈ p55_Uinv1) : p55_F (p55_invF w) = w := by
  have hw_ne : w ≠ 0 := fun h0 => by
    have h1 := hw.1; rw [h0, Complex.zero_re] at h1; linarith
  let u : ℂ := p55_uF w
  let s : ℂ := p55_sqrt (u ^ 2 - 1)
  have hus_ne : u ^ 2 - 1 ≠ 0 := fun h0 => by
    have h := hw.2.2
    change 0 < (u ^ 2 - 1).re at h
    rw [h0, Complex.zero_re] at h
    linarith
  have hs_sq : s ^ 2 = u ^ 2 - 1 := p55_sqrt_sq hus_ne
  have hq_re : 0 < (u + s).re := by
    rw [Complex.add_re]
    linarith [hw.2.1, p55_sqrt_re_pos hw.2.2]
  have hq_ne : u + s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hq_re; linarith
  have hexp_pos : Complex.exp (Complex.log (u + s)) = u + s := Complex.exp_log hq_ne
  have hinv_eq : (u + s)⁻¹ = u - s := by
    rw [inv_eq_of_mul_eq_one_right]
    calc (u + s) * (u - s) = u ^ 2 - s ^ 2 := by ring
      _ = u ^ 2 - (u ^ 2 - 1) := by rw [hs_sq]
      _ = 1 := by ring
  have hexp_neg : Complex.exp (-Complex.log (u + s)) = u - s := by
    rw [Complex.exp_neg, hexp_pos, hinv_eq]
  have hcos_eq : Complex.cos (p55_invF w) = u := by
    change Complex.cos (Complex.I * Complex.log (u + s)) = u
    rw [mul_comm, Complex.cos_mul_I, Complex.cosh, hexp_pos, hexp_neg]
    ring
  have hsub_eq : (8 / 5 : ℂ) - Complex.cos (p55_invF w) = p55_sqrt (-((27 / 20 : ℝ) : ℂ) / w) := by
    rw [hcos_eq]
    dsimp [u, p55_uF]
    ring
  have hratio_ne : -((27 / 20 : ℝ) : ℂ) / w ≠ 0 := div_ne_zero (by norm_num) hw_ne
  have hden_sq : ((8 / 5 : ℂ) - Complex.cos (p55_invF w)) ^ 2 = -((27 / 20 : ℝ) : ℂ) / w := by
    rw [hsub_eq, p55_sqrt_sq hratio_ne]
  dsimp [p55_F]
  rw [hden_sq]
  field_simp [hw_ne]

private def p55_yReal (c : ℝ) : ℝ :=
  let u := 8 / 5 - Real.sqrt (27 / (20 * c))
  Real.log (u + Real.sqrt (u ^ 2 - 1))

private lemma p55_yReal_props {c : ℝ} (hc1 : 39 / 10 ≤ c) (hc2 : c ≤ 5) :
    -(c : ℂ) ∈ p55_Uinv1 ∧
      p55_invF (-(c : ℂ)) = Complex.I * ((p55_yReal c : ℝ) : ℂ) ∧
      0 < p55_yReal c ∧ p55_yReal c < 1 / 2 := by
  have hc_pos : 0 < c := by linarith
  let r : ℝ := 27 / (20 * c)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < (3 / 5) ^ 2 := by
    dsimp [r]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hr_gt : (1 / 2 : ℝ) ^ 2 < r := by
    dsimp [r]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hsr_lt : Real.sqrt r < 3 / 5 := (Real.sqrt_lt' (by norm_num)).mpr hr_lt
  have hsr_gt : 1 / 2 < Real.sqrt r := Real.lt_sqrt_of_sq_lt hr_gt
  let u : ℝ := 8 / 5 - Real.sqrt r
  have hu_gt : 1 < u := by dsimp [u]; linarith
  have hu_lt : u < 11 / 10 := by dsimp [u]; linarith
  have husq_pos : 0 < u ^ 2 - 1 := by nlinarith
  have husq_lt : u ^ 2 - 1 < (1 / 2 : ℝ) ^ 2 := by nlinarith
  have hs_pos : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr husq_pos
  have hs_lt : Real.sqrt (u ^ 2 - 1) < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr husq_lt
  have hus_gt : 1 < u + Real.sqrt (u ^ 2 - 1) := by linarith
  have hus_lt : u + Real.sqrt (u ^ 2 - 1) < 16 / 10 := by linarith
  have hy_pos : 0 < p55_yReal c := Real.log_pos hus_gt
  have hy_lt : p55_yReal c < 1 / 2 := by
    have hpow : (u + Real.sqrt (u ^ 2 - 1)) ^ 2 < Real.exp 1 := by
      calc (u + Real.sqrt (u ^ 2 - 1)) ^ 2 < (16 / 10 : ℝ) ^ 2 := by nlinarith
        _ < 2.7182818283 := by norm_num
        _ < Real.exp 1 := Real.exp_one_gt_d9
    have hexp_half : u + Real.sqrt (u ^ 2 - 1) < Real.exp (1 / 2) := by
      have hesq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    rw [← Real.log_exp (1 / 2)]
    exact Real.log_lt_log (by linarith) hexp_half
  have hneg_div : -((27 / 20 : ℝ) : ℂ) / (-(c : ℂ)) = (r : ℂ) := by
    dsimp [r]; push_cast; field_simp [hc_pos.ne']
  have hu_eq : p55_uF (-(c : ℂ)) = (u : ℂ) := by
    dsimp [p55_uF, u]
    rw [hneg_div, p55_sqrt_ofReal hr_pos]
    push_cast
    ring
  have husq_eq : p55_uF (-(c : ℂ)) ^ 2 - 1 = ((u ^ 2 - 1 : ℝ) : ℂ) := by
    rw [hu_eq]
    push_cast
    ring
  have hmem : -(c : ℂ) ∈ p55_Uinv1 := by
    refine ⟨by simpa using hc_pos, ?_, ?_⟩
    · rw [hu_eq, Complex.ofReal_re]; exact hu_gt
    · rw [husq_eq, Complex.ofReal_re]; exact husq_pos
  have hinv_eq : p55_invF (-(c : ℂ)) = Complex.I * ((p55_yReal c : ℝ) : ℂ) := by
    dsimp [p55_invF]
    rw [husq_eq, hu_eq, p55_sqrt_ofReal husq_pos, ← Complex.ofReal_add,
      ← Complex.ofReal_log (by linarith)]
    rfl
  exact ⟨hmem, hinv_eq, hy_pos, hy_lt⟩

private def p55_phiInv4 (ε : ℝ) (W : Fin 6 → ℂ) : Fin 6 → ℂ :=
  ![Complex.log (-W 0),
    -Complex.I * Complex.log (1 + (1 - W 1 / W 0) / (ε : ℂ)),
    -Complex.I * Complex.log (1 + (1 - W 2 / W 0) / (ε : ℂ)),
    p55_invF (-W 3 / W 0),
    p55_invF (-W 4 / W 0),
    -Complex.I * Complex.log (1 + (1 - W 5 / W 0) / (ε : ℂ))]

private def p55_Uphi (ε : ℝ) : Set (Fin 6 → ℂ) :=
  { W | 0 < (-W 0).re ∧
    0 < (1 + (1 - W 1 / W 0) / (ε : ℂ)).re ∧
    0 < (1 + (1 - W 2 / W 0) / (ε : ℂ)).re ∧
    0 < (1 + (1 - W 5 / W 0) / (ε : ℂ)).re ∧
    -W 3 / W 0 ∈ p55_Uinv1 ∧
    -W 4 / W 0 ∈ p55_Uinv1 }

private lemma p55_differentiableAt_ratio (j : Fin 6) {W : Fin 6 → ℂ} (hW0 : W 0 ≠ 0) :
    DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V j / V 0) W := by
  have h0 : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V 0) W :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 0).differentiableAt
  have hj : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V j) W :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) j).differentiableAt
  simpa only [div_eq_mul_inv] using hj.fun_mul (h0.fun_inv hW0)

private lemma p55_isOpen_Uphi (ε : ℝ) : IsOpen (p55_Uphi ε) := by
  rw [isOpen_iff_mem_nhds]
  intro W hW
  have hW0_ne : W 0 ≠ 0 := fun h0 => by
    have := hW.1; rw [h0, neg_zero, Complex.zero_re] at this; linarith
  have hr : ∀ j : Fin 6, ContinuousAt (fun V : Fin 6 → ℂ => V j / V 0) W := fun j =>
    (p55_differentiableAt_ratio j hW0_ne).continuousAt
  have hn0_at : ContinuousAt (fun V : Fin 6 → ℂ => -V 0) W :=
    (continuous_apply (0 : Fin 6) : Continuous fun V : Fin 6 → ℂ => V 0).continuousAt.neg
  have hn0 : { V : Fin 6 → ℂ | 0 < (-V 0).re } ∈ 𝓝 W :=
    (Complex.continuous_re.continuousAt.comp hn0_at).preimage_mem_nhds
      ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hW.1)
  have hne : ∀ j : Fin 6, 0 < (1 + (1 - W j / W 0) / (ε : ℂ)).re →
      { V : Fin 6 → ℂ | 0 < (1 + (1 - V j / V 0) / (ε : ℂ)).re } ∈ 𝓝 W := fun j hj => by
    have hc : ContinuousAt (fun V : Fin 6 → ℂ => 1 + (1 - V j / V 0) / (ε : ℂ)) W :=
      continuousAt_const.add ((continuousAt_const.sub (hr j)).div_const (ε : ℂ))
    exact (Complex.continuous_re.continuousAt.comp hc).preimage_mem_nhds
      ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).mem_nhds hj)
  have hni : ∀ j : Fin 6, -W j / W 0 ∈ p55_Uinv1 →
      { V : Fin 6 → ℂ | -V j / V 0 ∈ p55_Uinv1 } ∈ 𝓝 W := fun j hj => by
    have h_eq : (fun V : Fin 6 → ℂ => -V j / V 0) = fun V => -(V j / V 0) := by
      ext V; exact neg_div _ _
    have hc : ContinuousAt (fun V : Fin 6 → ℂ => -V j / V 0) W := by
      rw [h_eq]; exact (hr j).neg
    exact hc.preimage_mem_nhds (p55_isOpen_Uinv1.mem_nhds hj)
  exact Filter.inter_mem hn0 (Filter.inter_mem (hne 1 hW.2.1) (Filter.inter_mem (hne 2 hW.2.2.1)
    (Filter.inter_mem (hne 5 hW.2.2.2.1)
      (Filter.inter_mem (hni 3 hW.2.2.2.2.1) (hni 4 hW.2.2.2.2.2)))))

private lemma p55_differentiableOn_phiInv4 (ε : ℝ) :
    DifferentiableOn ℂ (p55_phiInv4 ε) (p55_Uphi ε) := by
  intro W hW
  have hW0_ne : W 0 ≠ 0 := fun h0 => by
    have := hW.1; rw [h0, neg_zero, Complex.zero_re] at this; linarith
  have h0_diff : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => V 0) W :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 6 => ℂ) 0).differentiableAt
  have h_e : ∀ j : Fin 6, 0 < (1 + (1 - W j / W 0) / (ε : ℂ)).re →
      DifferentiableAt ℂ
        (fun V : Fin 6 → ℂ => -Complex.I * Complex.log (1 + (1 - V j / V 0) / (ε : ℂ))) W :=
    fun j hj => by
      have hsub : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => 1 - V j / V 0) W :=
        (differentiableAt_const 1).sub (p55_differentiableAt_ratio j hW0_ne)
      have hdiv : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => (1 - V j / V 0) / (ε : ℂ)) W := by
        simpa only [div_eq_mul_inv] using hsub.mul_const ((ε : ℂ)⁻¹)
      exact (differentiableAt_const (-Complex.I)).fun_mul
        (((differentiableAt_const 1).fun_add hdiv).clog (Or.inl hj))
  have h_i : ∀ j : Fin 6, -W j / W 0 ∈ p55_Uinv1 →
      DifferentiableAt ℂ (p55_invF ∘ fun V : Fin 6 → ℂ => -V j / V 0) W := fun j hj => by
    have h_eq : (fun V : Fin 6 → ℂ => -V j / V 0) = fun V => -(V j / V 0) := by
      ext V; exact neg_div _ _
    have hneg_diff : DifferentiableAt ℂ (fun V : Fin 6 → ℂ => -V j / V 0) W := by
      rw [h_eq]; exact (p55_differentiableAt_ratio j hW0_ne).neg
    have hinv_at : DifferentiableAt ℂ p55_invF (-W j / W 0) :=
      p55_differentiableOn_invF.differentiableAt (p55_isOpen_Uinv1.mem_nhds hj)
    exact hinv_at.comp W hneg_diff
  refine (differentiableAt_pi.mpr fun k => ?_).differentiableWithinAt
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0_diff.neg.clog (Or.inl hW.1)
  · exact h_e 1 hW.2.1
  · exact h_e 2 hW.2.2.1
  · exact h_i 3 hW.2.2.2.2.1
  · exact h_i 4 hW.2.2.2.2.2
  · exact h_e 5 hW.2.2.2.1

private lemma p55_phiInv4_right_inv {ε : ℝ} (hε : ε ≠ 0) {W : Fin 6 → ℂ} (hW : W ∈ p55_Uphi ε) :
    p55_psiMap4 ε (p55_phiInv4 ε W) = W := by
  have hW0_ne : W 0 ≠ 0 := fun h0 => by
    have := hW.1; rw [h0, neg_zero, Complex.zero_re] at this; linarith
  have hnW0_ne : -W 0 ≠ 0 := neg_ne_zero.mpr hW0_ne
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hexp0 : Complex.exp (p55_phiInv4 ε W 0) = -W 0 := by
    change Complex.exp (Complex.log (-W 0)) = -W 0
    exact Complex.exp_log hnW0_ne
  have h_e : ∀ j : Fin 6, 0 < (1 + (1 - W j / W 0) / (ε : ℂ)).re →
      (-W 0) * (-1 + (ε : ℂ) * (Complex.exp (Complex.I * (-Complex.I *
        Complex.log (1 + (1 - W j / W 0) / (ε : ℂ)))) - 1)) = W j := by
    intro j hj
    have hne : 1 + (1 - W j / W 0) / (ε : ℂ) ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_re] at hj; linarith
    have hII : Complex.I * (-Complex.I * Complex.log (1 + (1 - W j / W 0) / (ε : ℂ))) =
        Complex.log (1 + (1 - W j / W 0) / (ε : ℂ)) := by
      calc Complex.I * (-Complex.I * Complex.log (1 + (1 - W j / W 0) / (ε : ℂ)))
          = -(Complex.I ^ 2) * Complex.log (1 + (1 - W j / W 0) / (ε : ℂ)) := by ring
        _ = Complex.log (1 + (1 - W j / W 0) / (ε : ℂ)) := by rw [Complex.I_sq]; ring
    rw [hII, Complex.exp_log hne]
    field_simp [hεC, hW0_ne]
    ring
  have h_i : ∀ j : Fin 6, -W j / W 0 ∈ p55_Uinv1 →
      (-W 0) * p55_F (p55_invF (-W j / W 0)) = W j := by
    intro j hj
    rw [p55_F_invF hj]
    field_simp [hW0_ne]
  ext k
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change Complex.exp (p55_phiInv4 ε W 0) * (-1) = W 0
    rw [hexp0]; ring
  · change Complex.exp (p55_phiInv4 ε W 0) * _ = W 1
    rw [hexp0]; exact h_e 1 hW.2.1
  · change Complex.exp (p55_phiInv4 ε W 0) * _ = W 2
    rw [hexp0]; exact h_e 2 hW.2.2.1
  · change Complex.exp (p55_phiInv4 ε W 0) * p55_F (p55_invF (-W 3 / W 0)) = W 3
    rw [hexp0]; exact h_i 3 hW.2.2.2.2.1
  · change Complex.exp (p55_phiInv4 ε W 0) * p55_F (p55_invF (-W 4 / W 0)) = W 4
    rw [hexp0]; exact h_i 4 hW.2.2.2.2.2
  · change Complex.exp (p55_phiInv4 ε W 0) * _ = W 5
    rw [hexp0]; exact h_e 5 hW.2.2.2.1

private lemma p55_im_pair_mem_convexHull_box6 {ε₀ δ a b : ℝ}
    (hε₀ : 0 < ε₀) (hδ : 0 < δ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a + b < 1) :
    (![0, 0, 0, a, b, 0] : Fin 6 → ℝ) ∈
      convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪ p55_box6 ε₀ 1 1 δ 1 1) := by
  let y₁ : Fin 6 → ℝ := ![0, 0, 0, a + b, 0, 0]
  let y₂ : Fin 6 → ℝ := ![0, 0, 0, 0, a + b, 0]
  have hy1 : y₁ ∈ p55_box6 ε₀ 1 1 1 δ 1 := by
    refine ⟨by simpa [y₁], by simp [y₁], by simp [y₁], ?_, by simpa [y₁], by simp [y₁]⟩
    change |a + b| < 1
    rwa [abs_of_nonneg (by linarith)]
  have hy2 : y₂ ∈ p55_box6 ε₀ 1 1 δ 1 1 := by
    refine ⟨by simpa [y₂], by simp [y₂], by simp [y₂], by simpa [y₂], ?_, by simp [y₂]⟩
    change |a + b| < 1
    rwa [abs_of_nonneg (by linarith)]
  by_cases hs : a + b = 0
  · have ha_z : a = 0 := by linarith
    have hb_z : b = 0 := by linarith
    have hz : (![0, 0, 0, a, b, 0] : Fin 6 → ℝ) = 0 := by
      ext j; rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha_z, hb_z]
    rw [hz]
    exact subset_convexHull ℝ _ (Or.inl (p55_zero_mem_box6 hε₀ one_pos one_pos one_pos hδ one_pos))
  · have hs_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hs)
    let t₁ : ℝ := a / (a + b)
    let t₂ : ℝ := b / (a + b)
    have ht1 : 0 ≤ t₁ := div_nonneg ha0 hs_pos.le
    have ht2 : 0 ≤ t₂ := div_nonneg hb0 hs_pos.le
    have hsum : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; field_simp [hs_pos.ne']
    have hcomb : t₁ • y₁ + t₂ • y₂ = ![0, 0, 0, a, b, 0] := by
      ext j
      rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [y₁, y₂]
      · simp [y₁, y₂]
      · simp [y₁, y₂]
      · change t₁ * (a + b) + t₂ * 0 = a
        dsimp [t₁]; rw [div_mul_cancel₀ _ hs_pos.ne']; ring
      · change t₁ * 0 + t₂ * (a + b) = b
        dsimp [t₂]; rw [div_mul_cancel₀ _ hs_pos.ne']; ring
      · simp [y₁, y₂]
    rw [← hcomb]
    exact convex_convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪ p55_box6 ε₀ 1 1 δ 1 1)
      (subset_convexHull ℝ _ (Or.inl hy1)) (subset_convexHull ℝ _ (Or.inr hy2)) ht1 ht2 hsum

private def p55_segPt (t : ℝ) : Fin 6 → ℂ :=
  ![0, 0, 0, Complex.I * ((p55_yReal (39 / 10) : ℝ) : ℂ),
    Complex.I * ((t * p55_yReal (39 / 10) : ℝ) : ℂ), 0]

private lemma p55_cosh_yReal {c : ℝ} (hc1 : 39 / 10 ≤ c) :
    Real.cosh (p55_yReal c) = 8 / 5 - Real.sqrt (27 / (20 * c)) := by
  have hc_pos : 0 < c := by linarith
  have hr_lt : 27 / (20 * c) < (3 / 5) ^ 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  let u : ℝ := 8 / 5 - Real.sqrt (27 / (20 * c))
  have hu_gt : 1 < u := by
    dsimp [u]; linarith [(Real.sqrt_lt' (by norm_num)).mpr hr_lt]
  have husq_pos : 0 < u ^ 2 - 1 := by nlinarith
  let s : ℝ := Real.sqrt (u ^ 2 - 1)
  have hs_sq : s ^ 2 = u ^ 2 - 1 := Real.sq_sqrt husq_pos.le
  have hus_pos : 0 < u + s := by linarith [Real.sqrt_pos.mpr husq_pos]
  have hinv : (u + s)⁻¹ = u - s := by
    rw [inv_eq_of_mul_eq_one_right]
    calc (u + s) * (u - s) = u ^ 2 - s ^ 2 := by ring
      _ = 1 := by rw [hs_sq]; ring
  rw [p55_yReal, Real.cosh_eq, Real.exp_neg, Real.exp_log hus_pos, hinv]
  change ((u + s) + (u - s)) / 2 = u
  ring

private lemma p55_symOppNeg4_curve_in_phiInv4 {ε₀ ε δ : ℝ}
    (hε₀ : 0 < ε₀) (hδ : 0 < δ) {c : ℝ} (hc1 : 39 / 10 ≤ c) (hc2 : c ≤ 5) :
    symOppNeg4 c ∈ p55_Uphi ε ∧
      p55_phiInv4 ε (symOppNeg4 c) = ![0, 0, 0, Complex.I * ((p55_yReal c : ℝ) : ℂ),
        Complex.I * ((p55_yReal c : ℝ) : ℂ), 0] ∧
      p55_phiInv4 ε (symOppNeg4 c) ∈ TubeDomain (convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪
        p55_box6 ε₀ 1 1 δ 1 1)) ∧
      symOppNeg4 c ∈ invariantCutDomain4 := by
  have hy := p55_yReal_props hc1 hc2
  have hc_pos : 0 < c := by linarith
  have hW0 : symOppNeg4 c 0 = -1 := rfl
  have hW1 : symOppNeg4 c 1 = -1 := rfl
  have hW2 : symOppNeg4 c 2 = -1 := rfl
  have hW3 : symOppNeg4 c 3 = -(c : ℂ) := rfl
  have hW4 : symOppNeg4 c 4 = -(c : ℂ) := rfl
  have hW5 : symOppNeg4 c 5 = -1 := rfl
  have hratio_neg1 : ∀ w : ℂ, w = -1 → 1 + (1 - w / (-1 : ℂ)) / (ε : ℂ) = 1 := by
    intro w hw; subst hw; simp
  have hratio_c : -(-(c : ℂ)) / (-1 : ℂ) = -(c : ℂ) := by ring
  have hU : symOppNeg4 c ∈ p55_Uphi ε := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hW0]; norm_num
    · rw [hW0, hratio_neg1 _ hW1]; norm_num
    · rw [hW0, hratio_neg1 _ hW2]; norm_num
    · rw [hW0, hratio_neg1 _ hW5]; norm_num
    · rw [hW0, hW3, hratio_c]; exact hy.1
    · rw [hW0, hW4, hratio_c]; exact hy.1
  have hphi : p55_phiInv4 ε (symOppNeg4 c) = ![0, 0, 0, Complex.I * ((p55_yReal c : ℝ) : ℂ),
      Complex.I * ((p55_yReal c : ℝ) : ℂ), 0] := by
    ext j
    rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · change Complex.log (-symOppNeg4 c 0) = 0; rw [hW0]; norm_num
    · change -Complex.I * Complex.log (1 + (1 - symOppNeg4 c 1 / symOppNeg4 c 0) / (ε : ℂ)) = 0
      rw [hW0, hratio_neg1 _ hW1]; simp
    · change -Complex.I * Complex.log (1 + (1 - symOppNeg4 c 2 / symOppNeg4 c 0) / (ε : ℂ)) = 0
      rw [hW0, hratio_neg1 _ hW2]; simp
    · change p55_invF (-symOppNeg4 c 3 / symOppNeg4 c 0) = _
      rw [hW0, hW3, hratio_c]; exact hy.2.1
    · change p55_invF (-symOppNeg4 c 4 / symOppNeg4 c 0) = _
      rw [hW0, hW4, hratio_c]; exact hy.2.1
    · change -Complex.I * Complex.log (1 + (1 - symOppNeg4 c 5 / symOppNeg4 c 0) / (ε : ℂ)) = 0
      rw [hW0, hratio_neg1 _ hW5]; simp
  have him_eq : (fun j : Fin 6 => (p55_phiInv4 ε (symOppNeg4 c) j).im) =
      ![0, 0, 0, p55_yReal c, p55_yReal c, 0] := by
    rw [hphi]
    ext j
    rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have htube : p55_phiInv4 ε (symOppNeg4 c) ∈ TubeDomain (convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪
      p55_box6 ε₀ 1 1 δ 1 1)) := by
    change (fun j : Fin 6 => (p55_phiInv4 ε (symOppNeg4 c) j).im) ∈
      convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪ p55_box6 ε₀ 1 1 δ 1 1)
    rw [him_eq]
    exact p55_im_pair_mem_convexHull_box6 hε₀ hδ hy.2.2.1.le hy.2.2.1.le (by linarith [hy.2.2.2])
  have hcut : symOppNeg4 c ∈ invariantCutDomain4 := by
    intro j
    rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · intro ⟨_, hre⟩; simp [symOppNeg4] at hre; linarith
  exact ⟨hU, hphi, htube, hcut⟩

private lemma p55_segPt_props {ε₀ ε δ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hδ_lt : δ < 1 / 5)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p55_segPt t ∈ TubeDomain (convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪ p55_box6 ε₀ 1 1 δ 1 1)) ∧
      |(p55_segPt t 3).im| < 1 ∧ |(p55_segPt t 4).im| < 1 ∧
      p55_psiMap4 ε (p55_segPt t) ∈ invariantExtendedTubeBranch4 6 := by
  let c39 : ℝ := 39 / 10
  have hy := p55_yReal_props (c := c39) le_rfl (by norm_num)
  have hy0 : 0 < p55_yReal (39 / 10) := hy.2.2.1
  have hy_half : p55_yReal (39 / 10) < 1 / 2 := hy.2.2.2
  have him_eq : (fun j : Fin 6 => (p55_segPt t j).im) =
      ![0, 0, 0, p55_yReal (39 / 10), t * p55_yReal (39 / 10), 0] := by
    ext j
    rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p55_segPt]
  have hsum_lt : p55_yReal (39 / 10) + t * p55_yReal (39 / 10) < 1 := by nlinarith
  have htube : p55_segPt t ∈ TubeDomain (convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪
      p55_box6 ε₀ 1 1 δ 1 1)) := by
    change (fun j : Fin 6 => (p55_segPt t j).im) ∈
      convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪ p55_box6 ε₀ 1 1 δ 1 1)
    rw [him_eq]
    exact p55_im_pair_mem_convexHull_box6 hε₀ hδ hy0.le (mul_nonneg ht0 hy0.le) hsum_lt
  have hstrip := p55_convexHull_box6_sub_strip hδ_lt htube
  let y39 : ℝ := p55_yReal c39
  have hF3 : p55_F (Complex.I * (y39 : ℂ)) = -(39 / 10 : ℂ) := by
    have heq : p55_F (Complex.I * (y39 : ℂ)) = p55_F (p55_invF (-(c39 : ℂ))) :=
      congrArg p55_F hy.2.1.symm
    have heq2 : p55_F (p55_invF (-(c39 : ℂ))) = -(c39 : ℂ) := p55_F_invF hy.1
    rw [heq, heq2]
    norm_num [c39]
  have hF4 : p55_F (Complex.I * ((t * y39 : ℝ) : ℂ)) =
      -((27 / 20 : ℝ) / (8 / 5 - Real.cosh (t * y39)) ^ 2 : ℂ) := by
    have hcos : Complex.cos (Complex.I * ((t * y39 : ℝ) : ℂ)) = (Real.cosh (t * y39) : ℂ) := by
      rw [mul_comm, Complex.cos_mul_I, ← Complex.ofReal_cosh]
    dsimp [p55_F]
    rw [hcos]
    push_cast
    ring
  have hcosh_le : Real.cosh (t * y39) ≤ Real.cosh y39 := by
    refine Real.cosh_le_cosh.mpr ?_
    rw [abs_of_nonneg (mul_nonneg ht0 hy0.le), abs_of_pos hy0]
    nlinarith
  have hcosh_ge : 1 ≤ Real.cosh (t * y39) := Real.one_le_cosh _
  have hcosh39 : Real.cosh y39 = 8 / 5 - Real.sqrt (27 / 78) := by
    have h20 : (20 : ℝ) * c39 = 78 := by norm_num [c39]
    dsimp [y39]
    rw [p55_cosh_yReal (by norm_num [c39]), h20]
  have hden_lo_sq : 27 / 78 ≤ (8 / 5 - Real.cosh (t * y39)) ^ 2 := by
    have hge : Real.sqrt (27 / 78) ≤ 8 / 5 - Real.cosh (t * y39) := by linarith
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27 / 78)
    nlinarith [Real.sqrt_nonneg (27 / 78)]
  have hden_hi : 8 / 5 - Real.cosh (t * y39) ≤ 3 / 5 := by linarith
  have hden_pos : 0 < 8 / 5 - Real.cosh (t * y39) := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 27 / 78)]
  let c₄ : ℝ := (27 / 20 : ℝ) / (8 / 5 - Real.cosh (t * y39)) ^ 2
  have hc4_pos : 0 < c₄ := by dsimp [c₄]; positivity
  have hc4_lt : c₄ < 4 := by
    dsimp [c₄]
    rw [div_lt_iff₀ (sq_pos_of_pos hden_pos)]
    linarith
  have hpsi_eq : p55_psiMap4 ε (p55_segPt t) =
      ![-1, -1, -1, -(39 / 10 : ℂ), -(c₄ : ℂ), -1] := by
    ext j
    rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [p55_psiMap4, p55_segPt]
    · simp [p55_psiMap4, p55_segPt]
    · simp [p55_psiMap4, p55_segPt]
    · change Complex.exp 0 * p55_F (Complex.I * (y39 : ℂ)) = -(39 / 10 : ℂ)
      rw [Complex.exp_zero, one_mul, hF3]
    · change Complex.exp 0 * p55_F (Complex.I * ((t * y39 : ℝ) : ℂ)) = -(c₄ : ℂ)
      rw [Complex.exp_zero, one_mul, hF4]
      dsimp [c₄]
      push_cast
      ring
    · simp [p55_psiMap4, p55_segPt]
  have hcut3 : (-(39 / 10 : ℂ)) ∉ nonnegRealRay := by
    intro ⟨_, hre⟩; norm_num at hre
  have hbr6 : p55_psiMap4 ε (p55_segPt t) ∈ invariantExtendedTubeBranch4 6 := by
    rw [hpsi_eq]
    exact branch6_cross_mem_invariantExtendedTubeBranch4 hcut3 hc4_pos hc4_lt
  exact ⟨htube, hstrip.1, hstrip.2, hbr6⟩

private lemma p55_exists_sectionR_package :
    ∃ (ε₀ ε δ R_tube R_int : ℝ),
      0 < ε₀ ∧ ε₀ < 1 ∧ 0 < ε ∧ ε < 1 / 4 ∧ 0 < δ ∧ δ < 1 / 5 ∧
      0 < R_tube ∧ 0 < R_int ∧ R_int ≤ R_tube ∧
      (∀ c ∈ Set.Icc (39 / 10 : ℝ) 5, ∀ W ∈ Metric.ball (symOppNeg4 c) R_tube,
        W ∈ p55_Uphi ε ∧
        p55_phiInv4 ε W ∈ TubeDomain (convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪
          p55_box6 ε₀ 1 1 δ 1 1)) ∧
        W ∈ invariantCutDomain4) ∧
      Metric.ball (symOppNeg4 (39 / 10)) R_int ⊆ invariantPermutedTube4 ∧
      (∀ {f : (Fin 6 → ℂ) → ℂ}, DifferentiableOn ℂ f invariantPermutedTube4 →
        ∃ g : (Fin 6 → ℂ) → ℂ,
          DifferentiableOn ℂ g (TubeDomain (convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪
            p55_box6 ε₀ 1 1 δ 1 1))) ∧
          Set.EqOn (g ∘ p55_phiInv4 ε) f (Metric.ball (symOppNeg4 (39 / 10)) R_int)) := by
  obtain ⟨ε₀, ε, δ, hε₀_pos, hε₀_lt, hε_pos, hε_lt, hδ_pos, hδ_lt, hsub_tube⟩ :=
    p55_exists_psiMap4_tube_params
  let B₁ := p55_box6 ε₀ 1 1 1 δ 1
  let B₂ := p55_box6 ε₀ 1 1 δ 1 1
  let C : Set (Fin 6 → ℝ) := convexHull ℝ (B₁ ∪ B₂)
  let G_good : Set (Fin 6 → ℂ) :=
    p55_Uphi ε ∩ (p55_phiInv4 ε ⁻¹' TubeDomain C) ∩ invariantCutDomain4
  have hC_open : IsOpen C :=
    ((p55_isOpen_box6 ε₀ 1 1 1 δ 1).union (p55_isOpen_box6 ε₀ 1 1 δ 1 1)).convexHull
  have hGgood_open : IsOpen G_good := by
    have hpre_open : IsOpen (p55_Uphi ε ∩ p55_phiInv4 ε ⁻¹' TubeDomain C) := by
      rw [isOpen_iff_mem_nhds]
      intro W hW
      have hca : ContinuousAt (p55_phiInv4 ε) W :=
        ((p55_differentiableOn_phiInv4 ε W hW.1).differentiableAt
          ((p55_isOpen_Uphi ε).mem_nhds hW.1)).continuousAt
      exact Filter.inter_mem ((p55_isOpen_Uphi ε).mem_nhds hW.1)
        (hca.preimage_mem_nhds ((isOpen_TubeDomain hC_open).mem_nhds hW.2))
    exact hpre_open.inter isOpen_invariantCutDomain4
  have hsym_cont : Continuous symOppNeg4 := by
    refine continuous_pi fun j => ?_
    rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_ofReal.neg
    · exact Complex.continuous_ofReal.neg
    · exact continuous_const
  have hsym_sub : symOppNeg4 '' Set.Icc (39 / 10 : ℝ) 5 ⊆ G_good := by
    rintro _ ⟨c, hc, rfl⟩
    have hp := p55_symOppNeg4_curve_in_phiInv4 (ε := ε) (δ := δ) hε₀_pos hδ_pos hc.1 hc.2
    exact ⟨⟨hp.1, hp.2.2.1⟩, hp.2.2.2⟩
  obtain ⟨R_tube, hRtube_pos, hRtube_ball⟩ :=
    p55_compact_coord_ball (isCompact_Icc.image hsym_cont) hGgood_open hsym_sub
  let O_Z : Set (Fin 6 → ℂ) :=
    TubeDomain C ∩ { Z : Fin 6 → ℂ | |(Z 3).im| < 1 ∧ |(Z 4).im| < 1 } ∩
      p55_psiMap4 ε ⁻¹' invariantPermutedTube4
  have hOZ_open : IsOpen O_Z := by
    have hstrip_open : IsOpen { Z : Fin 6 → ℂ | |(Z 3).im| < 1 ∧ |(Z 4).im| < 1 } :=
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 3)))
        continuous_const).inter
        (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp (continuous_apply 4)))
          continuous_const)
    have h1_open : IsOpen (TubeDomain C ∩ { Z : Fin 6 → ℂ | |(Z 3).im| < 1 ∧ |(Z 4).im| < 1 }) :=
      (isOpen_TubeDomain hC_open).inter hstrip_open
    rw [isOpen_iff_mem_nhds]
    intro Z hZ
    have hd : DifferentiableAt ℂ (p55_psiMap4 ε) Z :=
      (p55_differentiableOn_psiMap4 ε Z hZ.1.2).differentiableAt
        (hstrip_open.mem_nhds hZ.1.2)
    exact Filter.inter_mem (h1_open.mem_nhds hZ.1)
      (hd.continuousAt.preimage_mem_nhds (isOpen_invariantPermutedTube4.mem_nhds hZ.2))
  let C_Z : Set (Fin 6 → ℂ) := connectedComponentIn O_Z (p55_segPt 0)
  have hseg_sub : p55_segPt '' Set.Icc (0 : ℝ) 1 ⊆ O_Z := by
    rintro _ ⟨t, ht, rfl⟩
    have hsp := p55_segPt_props hε₀_pos hδ_pos hδ_lt (ε := ε) ht.1 ht.2
    refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1⟩, ?_⟩
    change p55_psiMap4 ε (p55_segPt t) ∈ invariantPermutedTube4
    rw [invariantPermutedTube4_eq_union_twelve_branches]
    exact Set.mem_iUnion.mpr ⟨6, hsp.2.2.2⟩
  have hseg0_OZ : p55_segPt 0 ∈ O_Z := hseg_sub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hseg1_CZ : p55_segPt 1 ∈ C_Z := by
    have hcont : Continuous p55_segPt := by
      refine continuous_pi fun j => ?_
      rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const))
      · exact continuous_const
    exact (isPreconnected_Icc.image p55_segPt hcont.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hseg_sub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hCZ_open : IsOpen C_Z := hOZ_open.connectedComponentIn
  have hCZ_pre : IsPreconnected C_Z := isPreconnected_connectedComponentIn
  have hCZ_sub : C_Z ⊆ O_Z := connectedComponentIn_subset O_Z (p55_segPt 0)
  have hseg1_eq : p55_phiInv4 ε (symOppNeg4 (39 / 10)) = p55_segPt 1 := by
    have hp := (p55_symOppNeg4_curve_in_phiInv4 (ε := ε) hε₀_pos hδ_pos
      (c := 39 / 10) le_rfl (by norm_num)).2.1
    rw [hp]
    ext j
    rcases p55_fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [p55_segPt]
  have hU39 : symOppNeg4 (39 / 10) ∈ p55_Uphi ε :=
    (p55_symOppNeg4_curve_in_phiInv4 (ε := ε) hε₀_pos hδ_pos
      (c := 39 / 10) le_rfl (by norm_num)).1
  have hinv_cont : ContinuousAt (p55_phiInv4 ε) (symOppNeg4 (39 / 10)) :=
    ((p55_differentiableOn_phiInv4 ε (symOppNeg4 (39 / 10)) hU39).differentiableAt
      ((p55_isOpen_Uphi ε).mem_nhds hU39)).continuousAt
  have hnhd_39 : (p55_phiInv4 ε ⁻¹' C_Z ∩ p55_Uphi ε ∩ invariantPermutedTube4) ∈
      𝓝 (symOppNeg4 (39 / 10)) := by
    have h1 : p55_phiInv4 ε ⁻¹' C_Z ∈ 𝓝 (symOppNeg4 (39 / 10)) :=
      hinv_cont.preimage_mem_nhds (hCZ_open.mem_nhds (hseg1_eq ▸ hseg1_CZ))
    have h2 : symOppNeg4 (39 / 10) ∈ p55_Uphi ε := hU39
    have h3 : symOppNeg4 (39 / 10) ∈ invariantPermutedTube4 :=
      symOppNeg4_mem_invariantPermutedTube4_of_lt (by norm_num) (by norm_num)
    exact Filter.inter_mem (Filter.inter_mem h1 ((p55_isOpen_Uphi ε).mem_nhds h2))
      (isOpen_invariantPermutedTube4.mem_nhds h3)
  obtain ⟨R_int', hRint'_pos, hRint'_ball⟩ := Metric.mem_nhds_iff.mp hnhd_39
  let R_int : ℝ := min R_int' R_tube
  have hRint_pos : 0 < R_int := lt_min hRint'_pos hRtube_pos
  have hRint_ball : Metric.ball (symOppNeg4 (39 / 10)) R_int ⊆
      p55_phiInv4 ε ⁻¹' C_Z ∩ p55_Uphi ε ∩ invariantPermutedTube4 :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hRint'_ball
  refine ⟨ε₀, ε, δ, R_tube, R_int, hε₀_pos, hε₀_lt, hε_pos, hε_lt, hδ_pos, hδ_lt,
    hRtube_pos, hRint_pos, min_le_right _ _, ?_, fun W hW => (hRint_ball hW).2, ?_⟩
  · intro c hc W hW
    have hdist : ∀ j : Fin 6, ‖W j - symOppNeg4 c j‖ < R_tube := fun j => by
      have hm := (dist_pi_lt_iff hRtube_pos).mp (Metric.mem_ball.mp hW) j
      simpa [Complex.dist_eq] using hm
    have hG := hRtube_ball (symOppNeg4 c) ⟨c, hc, rfl⟩ W hdist
    exact ⟨hG.1.1, hG.1.2, hG.2⟩
  · intro f hf
    obtain ⟨g, hg_diff, hg_eq⟩ :=
      p55_bochner_convexHull_psiMap4 ε₀ ε δ hε₀_pos hδ_pos hδ_lt hsub_tube hf
    let W_Z : Set (Fin 6 → ℂ) := C_Z ∩ TubeDomain (B₁ ∪ B₂)
    have hWZ_open : IsOpen W_Z :=
      hCZ_open.inter (isOpen_TubeDomain ((p55_isOpen_box6 ε₀ 1 1 1 δ 1).union
        (p55_isOpen_box6 ε₀ 1 1 δ 1 1)))
    have hWZ_ne : W_Z.Nonempty := by
      refine ⟨p55_segPt 0, mem_connectedComponentIn hseg0_OZ, Or.inl ?_⟩
      have hy := p55_yReal_props (c := 39 / 10) le_rfl (by norm_num)
      refine ⟨by simp [p55_segPt, hε₀_pos], by simp [p55_segPt], by simp [p55_segPt], ?_,
        by simp [p55_segPt, hδ_pos], by simp [p55_segPt]⟩
      change |(p55_segPt 0 3).im| < 1
      have him3 : (p55_segPt 0 3).im = p55_yReal (39 / 10) := by simp [p55_segPt]
      rw [him3, abs_of_pos hy.2.2.1]
      linarith [hy.2.2.2]
    have hCZ_diff : DifferentiableOn ℂ (fun Z => g Z - f (p55_psiMap4 ε Z)) C_Z := by
      refine (hg_diff.mono fun Z hZ => (hCZ_sub hZ).1.1).sub ?_
      have hstrip_CZ : C_Z ⊆ { Z : Fin 6 → ℂ | |(Z 3).im| < 1 ∧ |(Z 4).im| < 1 } :=
        fun Z hZ => ⟨(hCZ_sub hZ).1.2.1, (hCZ_sub hZ).1.2.2⟩
      exact hf.comp ((p55_differentiableOn_psiMap4 ε).mono hstrip_CZ) fun Z hZ => (hCZ_sub hZ).2
    have hCZ_eq : Set.EqOn g (f ∘ p55_psiMap4 ε) C_Z := fun Z hZ => sub_eq_zero.mp
      (differentiableOnC_eqOn_zero_of_isPreconnected hCZ_open hCZ_pre hCZ_diff hWZ_open
        Set.inter_subset_left hWZ_ne (fun V hV => sub_eq_zero.mpr (hg_eq hV.2)) hZ)
    refine ⟨g, hg_diff, fun W hW => ?_⟩
    have hW_sub := hRint_ball hW
    change g (p55_phiInv4 ε W) = f W
    rw [hCZ_eq hW_sub.1.1, Function.comp_apply, p55_phiInv4_right_inv hε_pos.ne' hW_sub.1.2]

private def p55_givens_yz (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  RealGivens.givens_xy 0 1 * RealGivens.givens_zx c s * RealGivens.givens_xy 0 (-1)

private lemma p55_givens_yz_isRealGivens {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    RealGivens.IsRealGivens (p55_givens_yz c s) :=
  RealGivens.IsRealGivens.mul
    (RealGivens.IsRealGivens.mul (RealGivens.IsRealGivens.xy 0 1 (by norm_num))
      (RealGivens.IsRealGivens.zx c s h))
    (RealGivens.IsRealGivens.xy 0 (-1) (by norm_num))

private lemma p55_givens_yz_mulVec (c s : ℝ) (v : Fin 4 → ℝ) :
    p55_givens_yz c s *ᵥ v = ![v 0, v 1, c * v 2 + s * v 3, -s * v 2 + c * v 3] := by
  dsimp [p55_givens_yz]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, RealGivens.givens_xy_mulVec,
    RealGivens.givens_zx_mulVec, RealGivens.givens_xy_mulVec]
  ext μ
  rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp

private lemma p55_exists_sign_cos (sgn x : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ s = 0 ∧ 0 ≤ sgn * (c * x) := by
  by_cases h : 0 ≤ sgn * x
  · refine ⟨1, 0, by norm_num, rfl, by simpa using h⟩
  · push Not at h
    refine ⟨-1, 0, by norm_num, rfl, ?_⟩
    nlinarith

private lemma p55_mulVec_assoc {α : Type*} [CommRing α]
    (M N : Matrix (Fin 4) (Fin 4) α) (v : Fin 4 → α) :
    (M * N) *ᵥ v = M *ᵥ (N *ᵥ v) :=
  (Matrix.mulVec_mulVec v M N).symm

private lemma p55_exists_realGivens_align_frame
    (U A B : Fin 4 → ℝ) (hU : minkowskiInner U U > 0) :
    ∃ (G : Matrix (Fin 4) (Fin 4) ℝ) (sgn : ℝ),
      RealGivens.IsRealGivens G ∧
      (sgn = 1 ∨ sgn = -1) ∧
      G *ᵥ U = ![sgn * Real.sqrt (minkowskiInner U U), 0, 0, 0] ∧
      (G *ᵥ A) 2 = 0 ∧ (G *ᵥ A) 3 = 0 ∧ 0 ≤ sgn * (G *ᵥ A) 1 ∧
      (G *ᵥ B) 3 = 0 ∧ 0 ≤ sgn * (G *ᵥ B) 2 := by
  let m : ℝ := Real.sqrt (minkowskiInner U U)
  have hm_pos : 0 < m := Real.sqrt_pos.mpr hU
  have hm_sq : m ^ 2 = minkowskiInner U U := Real.sq_sqrt hU.le
  have hU0_sq : U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2 < U 0 ^ 2 := by
    rw [minkowskiInner_explicit] at hU
    nlinarith
  have hU0_ne : U 0 ≠ 0 := by
    intro h0
    rw [h0] at hU0_sq
    nlinarith [sq_nonneg (U 1), sq_nonneg (U 2), sq_nonneg (U 3)]
  let sgn : ℝ := if 0 < U 0 then 1 else -1
  have hsgn_or : sgn = 1 ∨ sgn = -1 := by
    dsimp [sgn]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn_or with h | h <;> simp [h]
  have hsgn_U0 : 0 < sgn * U 0 := by
    dsimp [sgn]
    split_ifs with h0
    · linarith
    · have hle : U 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) hU0_ne
      linarith
  let u : Fin 4 → ℝ := (sgn / m) • U
  have hu_mass : u 0 ^ 2 - (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) = 1 := by
    have h1 : minkowskiInner u u = (sgn / m) ^ 2 * minkowskiInner U U := by
      simp only [minkowskiInner_explicit, u, Pi.smul_apply, smul_eq_mul]; ring
    have h2 : minkowskiInner u u = 1 := by
      rw [h1, div_pow, hsgn_sq, hm_sq, one_div, inv_mul_cancel₀ hU.ne']
    rw [minkowskiInner_explicit] at h2
    linarith
  have hu0_pos : u 0 > 0 := by
    dsimp [u, Pi.smul_apply, smul_eq_mul]
    have hmul : sgn / m * U 0 = (sgn * U 0) / m := by ring
    rw [hmul]
    exact div_pos hsgn_U0 hm_pos
  obtain ⟨G1, hG1, hG1_u⟩ := RealGivens.reduce_to_e0 u hu_mass hu0_pos
  have hG1_U : G1 *ᵥ U = ![sgn * m, 0, 0, 0] := by
    have hmul : G1 *ᵥ u = (sgn / m) • (G1 *ᵥ U) := Matrix.mulVec_smul G1 (sgn / m) U
    rw [hG1_u] at hmul
    ext μ
    have hμ := congrFun hmul μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · change 1 = (sgn / m) * (G1 *ᵥ U) 0 at hμ
      have : (G1 *ᵥ U) 0 = (m / sgn) * 1 := by
        rw [hμ]
        have hsgn_ne : sgn ≠ 0 := by rcases hsgn_or with h | h <;> simp [h]
        field_simp [hm_pos.ne', hsgn_ne]
      have hdiv : m / sgn = sgn * m := by
        rcases hsgn_or with h | h <;>
        · rw [h]
          ring
      simpa [hdiv] using this
    · have : (sgn / m) ≠ 0 := by
        rcases hsgn_or with h | h <;> simp [h, hm_pos.ne']
      have := mul_eq_zero.mp (hμ.symm : (sgn / m) * (G1 *ᵥ U) 1 = 0)
      simpa using this.resolve_left ‹_›
    · have : (sgn / m) ≠ 0 := by
        rcases hsgn_or with h | h <;> simp [h, hm_pos.ne']
      have := mul_eq_zero.mp (hμ.symm : (sgn / m) * (G1 *ᵥ U) 2 = 0)
      simpa using this.resolve_left ‹_›
    · have : (sgn / m) ≠ 0 := by
        rcases hsgn_or with h | h <;> simp [h, hm_pos.ne']
      have := mul_eq_zero.mp (hμ.symm : (sgn / m) * (G1 *ᵥ U) 3 = 0)
      simpa using this.resolve_left ‹_›
  let A1 := G1 *ᵥ A
  obtain ⟨c2a, s2a, hc2a, hs2a, _⟩ := RealGivens.reduce_v3_to_0 (A1 0) (A1 1) (A1 3)
  let G2a := RealGivens.givens_zx c2a s2a
  have hG2a : RealGivens.IsRealGivens G2a := RealGivens.IsRealGivens.zx c2a s2a hc2a
  let A2 := G2a *ᵥ A1
  have hA2_3 : A2 3 = 0 := by dsimp [A2, G2a]; rw [RealGivens.givens_zx_mulVec]; exact hs2a
  obtain ⟨c2b, s2b, hc2b, hs2b, _⟩ := RealGivens.reduce_v2_to_0 (A2 0) (A2 1) (A2 2) (A2 3)
  let G2b := RealGivens.givens_xy c2b s2b
  have hG2b : RealGivens.IsRealGivens G2b := RealGivens.IsRealGivens.xy c2b s2b hc2b
  let A3 := G2b *ᵥ A2
  have hA3_2 : A3 2 = 0 := by dsimp [A3, G2b]; rw [RealGivens.givens_xy_mulVec]; exact hs2b
  have hA3_3 : A3 3 = 0 := by dsimp [A3, G2b]; rw [RealGivens.givens_xy_mulVec]; exact hA2_3
  obtain ⟨c2c, s2c, hc2c, hs2c, hpos2c⟩ := p55_exists_sign_cos sgn (A3 1)
  let G2c := RealGivens.givens_xy c2c s2c
  have hG2c : RealGivens.IsRealGivens G2c := RealGivens.IsRealGivens.xy c2c s2c hc2c
  let A4 := G2c *ᵥ A3
  have hA4_2 : A4 2 = 0 := by
    dsimp [A4, G2c]; rw [RealGivens.givens_xy_mulVec, hs2c, hA3_2]; simp
  have hA4_3 : A4 3 = 0 := by dsimp [A4, G2c]; rw [RealGivens.givens_xy_mulVec]; exact hA3_3
  have hA4_1 : 0 ≤ sgn * A4 1 := by
    dsimp [A4, G2c]; rw [RealGivens.givens_xy_mulVec, hs2c, hA3_2]; simpa using hpos2c
  let G2 := G2c * G2b * G2a
  have hG2 : RealGivens.IsRealGivens G2 :=
    RealGivens.IsRealGivens.mul (RealGivens.IsRealGivens.mul hG2c hG2b) hG2a
  have hG2_fix : ∀ t : ℝ, G2 *ᵥ ![t, 0, 0, 0] = ![t, 0, 0, 0] := fun t => by
    dsimp [G2, G2c, G2b, G2a]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, RealGivens.givens_zx_mulVec,
      RealGivens.givens_xy_mulVec, RealGivens.givens_xy_mulVec]
    ext μ; rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
  let B2 := (G2 * G1) *ᵥ B
  obtain ⟨c3a, s3a, hc3a, hs3a, _⟩ := RealGivens.reduce_v3_to_0 0 (B2 2) (B2 3)
  let G3a := p55_givens_yz c3a s3a
  have hG3a : RealGivens.IsRealGivens G3a := p55_givens_yz_isRealGivens hc3a
  let B3 := G3a *ᵥ B2
  have hB3_3 : B3 3 = 0 := by dsimp [B3, G3a]; rw [p55_givens_yz_mulVec]; exact hs3a
  obtain ⟨c3b, s3b, hc3b, hs3b, hpos3b⟩ := p55_exists_sign_cos sgn (B3 2)
  let G3b := p55_givens_yz c3b s3b
  have hG3b : RealGivens.IsRealGivens G3b := p55_givens_yz_isRealGivens hc3b
  let B4 := G3b *ᵥ B3
  have hB4_3 : B4 3 = 0 := by
    dsimp [B4, G3b]; rw [p55_givens_yz_mulVec, hs3b, hB3_3]; simp
  have hB4_2 : 0 ≤ sgn * B4 2 := by
    dsimp [B4, G3b]; rw [p55_givens_yz_mulVec, hs3b, hB3_3]; simpa using hpos3b
  let G3 := G3b * G3a
  have hG3 : RealGivens.IsRealGivens G3 := RealGivens.IsRealGivens.mul hG3b hG3a
  have hG3_fix01 : ∀ x0 x1 : ℝ, G3 *ᵥ ![x0, x1, 0, 0] = ![x0, x1, 0, 0] := fun x0 x1 => by
    dsimp [G3, G3b, G3a]
    rw [p55_mulVec_assoc, p55_givens_yz_mulVec, p55_givens_yz_mulVec]
    ext μ; rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
  have hA4_eq : G2 *ᵥ A1 = A4 :=
    (p55_mulVec_assoc (G2c * G2b) G2a A1).trans (p55_mulVec_assoc G2c G2b A2)
  have hA4_vec : A4 = ![A4 0, A4 1, 0, 0] := by
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [hA4_2, hA4_3]
  have hA_final : (G3 * (G2 * G1)) *ᵥ A = ![A4 0, A4 1, 0, 0] := by
    calc (G3 * (G2 * G1)) *ᵥ A
        = G3 *ᵥ ((G2 * G1) *ᵥ A) := p55_mulVec_assoc G3 (G2 * G1) A
      _ = G3 *ᵥ (G2 *ᵥ (G1 *ᵥ A)) := congrArg (G3 *ᵥ ·) (p55_mulVec_assoc G2 G1 A)
      _ = G3 *ᵥ A4 := congrArg (G3 *ᵥ ·) hA4_eq
      _ = G3 *ᵥ ![A4 0, A4 1, 0, 0] := congrArg (G3 *ᵥ ·) hA4_vec
      _ = ![A4 0, A4 1, 0, 0] := hG3_fix01 (A4 0) (A4 1)
  have hB_final : (G3 * (G2 * G1)) *ᵥ B = B4 :=
    (p55_mulVec_assoc G3 (G2 * G1) B).trans (p55_mulVec_assoc G3b G3a B2)
  refine ⟨G3 * (G2 * G1), sgn,
    RealGivens.IsRealGivens.mul hG3 (RealGivens.IsRealGivens.mul hG2 hG1),
    hsgn_or, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (G3 * (G2 * G1)) *ᵥ U
        = G3 *ᵥ ((G2 * G1) *ᵥ U) := p55_mulVec_assoc G3 (G2 * G1) U
      _ = G3 *ᵥ (G2 *ᵥ (G1 *ᵥ U)) := congrArg (G3 *ᵥ ·) (p55_mulVec_assoc G2 G1 U)
      _ = G3 *ᵥ (G2 *ᵥ ![sgn * m, 0, 0, 0]) := by rw [hG1_U]
      _ = G3 *ᵥ ![sgn * m, 0, 0, 0] := by rw [hG2_fix (sgn * m)]
      _ = ![sgn * m, 0, 0, 0] := hG3_fix01 (sgn * m) 0
  · rw [hA_final]; rfl
  · rw [hA_final]; rfl
  · rw [hA_final]; simpa using hA4_1
  · rw [hB_final]; exact hB4_3
  · rw [hB_final]; exact hB4_2

def p55_coeRealVec (v : Fin 4 → ℝ) : Fin 4 → ℂ := fun μ => (v μ : ℂ)

def p55_coeRealCfg (x : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → ℂ := fun i μ => (x i μ : ℂ)

def p55_realDiffs (x : Fin 4 → Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![x 0 - x 1, x 1 - x 2, x 2 - x 3]

private def p55_invOfDiffs (d : Fin 3 → Fin 4 → ℂ) : Fin 6 → ℂ :=
  ![complexMinkowskiSq (d 0), complexMinkowskiSq (d 1), complexMinkowskiSq (d 2),
    complexMinkowskiSq (d 0 + d 1), complexMinkowskiSq (d 1 + d 2),
    complexMinkowskiSq (d 0 + d 1 + d 2)]

private lemma p55_invOfDiffs_diffTuple4 (z : Fin 4 → Fin 4 → ℂ) :
    p55_invOfDiffs (diffTuple4 z) = invariantMap4 z := by
  have h01 : diffTuple4 z 0 + diffTuple4 z 1 = z 0 - z 2 := by
    ext μ; simp [diffTuple4]
  have h12 : diffTuple4 z 1 + diffTuple4 z 2 = z 1 - z 3 := by
    ext μ; simp [diffTuple4]
  have h012 : diffTuple4 z 0 + diffTuple4 z 1 + diffTuple4 z 2 = z 0 - z 3 := by
    ext μ; simp [diffTuple4]
  ext k
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (invariantMap4_apply_zero z).symm
  · exact (invariantMap4_apply_one z).symm
  · exact (invariantMap4_apply_two z).symm
  · change complexMinkowskiSq (diffTuple4 z 0 + diffTuple4 z 1) = _
    rw [h01]; exact (invariantMap4_apply_three z).symm
  · change complexMinkowskiSq (diffTuple4 z 1 + diffTuple4 z 2) = _
    rw [h12]; exact (invariantMap4_apply_four z).symm
  · change complexMinkowskiSq (diffTuple4 z 0 + diffTuple4 z 1 + diffTuple4 z 2) = _
    rw [h012]; exact (invariantMap4_apply_five z).symm

private lemma p55_invOfDiffs_neg (d : Fin 3 → Fin 4 → ℂ) :
    p55_invOfDiffs (-d) = p55_invOfDiffs d := by
  ext k
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact complexMinkowskiSq_neg _
  · exact complexMinkowskiSq_neg _
  · exact complexMinkowskiSq_neg _
  · change complexMinkowskiSq (-d 0 + -d 1) = complexMinkowskiSq (d 0 + d 1)
    have hneg : -d 0 + -d 1 = -(d 0 + d 1) := by ext μ; simp; ring
    rw [hneg, complexMinkowskiSq_neg]
  · change complexMinkowskiSq (-d 1 + -d 2) = complexMinkowskiSq (d 1 + d 2)
    have hneg : -d 1 + -d 2 = -(d 1 + d 2) := by ext μ; simp; ring
    rw [hneg, complexMinkowskiSq_neg]
  · change complexMinkowskiSq (-d 0 + -d 1 + -d 2) = complexMinkowskiSq (d 0 + d 1 + d 2)
    have hneg : -d 0 + -d 1 + -d 2 = -(d 0 + d 1 + d 2) := by ext μ; simp; ring
    rw [hneg, complexMinkowskiSq_neg]

private lemma p55_continuous_invOfDiffs : Continuous p55_invOfDiffs := by
  have hc : Continuous complexMinkowskiSq := differentiable_complexMinkowskiSq.continuous
  refine continuous_pi fun k => ?_
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc.comp (continuous_apply 0)
  · exact hc.comp (continuous_apply 1)
  · exact hc.comp (continuous_apply 2)
  · exact hc.comp ((continuous_apply 0).add (continuous_apply 1))
  · exact hc.comp ((continuous_apply 1).add (continuous_apply 2))
  · exact hc.comp (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))

private def p55_reVec (ζ : Fin 4 → ℂ) : Fin 4 → ℝ := fun μ => (ζ μ).re

private def p55_negImVec (ζ : Fin 4 → ℂ) : Fin 4 → ℝ := fun μ => -(ζ μ).im

private lemma p55_complexMinkowskiBilin_re_im (ζ₁ ζ₂ : Fin 4 → ℂ) :
    (complexMinkowskiBilin ζ₁ ζ₂).re =
      minkowskiInner (p55_reVec ζ₁) (p55_reVec ζ₂) -
      minkowskiInner (p55_negImVec ζ₁) (p55_negImVec ζ₂) ∧
    (complexMinkowskiBilin ζ₁ ζ₂).im =
      -(minkowskiInner (p55_reVec ζ₁) (p55_negImVec ζ₂) +
        minkowskiInner (p55_negImVec ζ₁) (p55_reVec ζ₂)) := by
  have hbil : complexMinkowskiBilin ζ₁ ζ₂ =
      ζ₁ 0 * ζ₂ 0 - ζ₁ 1 * ζ₂ 1 - ζ₁ 2 * ζ₂ 2 - ζ₁ 3 * ζ₂ 3 := by
    simp [complexMinkowskiBilin, dotProduct, mulVec, minkowskiMetric, Fin.sum_univ_four]; ring
  constructor
  · rw [hbil, minkowskiInner_explicit, minkowskiInner_explicit]
    simp only [Complex.sub_re, Complex.mul_re, p55_reVec, p55_negImVec]
    ring
  · rw [hbil, minkowskiInner_explicit, minkowskiInner_explicit]
    simp only [Complex.sub_im, Complex.mul_im, p55_reVec, p55_negImVec]
    ring

lemma p55_complexMinkowskiBilin_coeRealVec (u v : Fin 4 → ℝ) :
    ((minkowskiInner u v : ℝ) : ℂ) =
      complexMinkowskiBilin (p55_coeRealVec u) (p55_coeRealVec v) := by
  have hri := p55_complexMinkowskiBilin_re_im (p55_coeRealVec u) (p55_coeRealVec v)
  have hre1 : p55_reVec (p55_coeRealVec u) = u := by
    ext μ; simp [p55_reVec, p55_coeRealVec]
  have hre2 : p55_reVec (p55_coeRealVec v) = v := by
    ext μ; simp [p55_reVec, p55_coeRealVec]
  have him1 : p55_negImVec (p55_coeRealVec u) = 0 := by
    ext μ; simp [p55_negImVec, p55_coeRealVec]
  have him2 : p55_negImVec (p55_coeRealVec v) = 0 := by
    ext μ; simp [p55_negImVec, p55_coeRealVec]
  have hz0 : minkowskiInner (0 : Fin 4 → ℝ) (0 : Fin 4 → ℝ) = 0 := by
    simp [minkowskiInner_explicit]
  have hz1 : minkowskiInner u (0 : Fin 4 → ℝ) = 0 := by
    simp [minkowskiInner_explicit]
  have hz2 : minkowskiInner (0 : Fin 4 → ℝ) v = 0 := by
    simp [minkowskiInner_explicit]
  apply Complex.ext
  · rw [Complex.ofReal_re, hri.1, hre1, hre2, him1, him2, hz0, sub_zero]
  · rw [Complex.ofReal_im, hri.2, hre1, hre2, him1, him2, hz1, hz2, add_zero, neg_zero]

private lemma p55_forward_light_cone_coord_bound {v : Fin 4 → ℝ} (hv : v ∈ forward_light_cone)
    (μ : Fin 4) : |v μ| ≤ v 0 := by
  have hv0 : 0 < v 0 := hv.1
  have hv2 := hv.2
  rw [minkowskiInner_explicit] at hv2
  have hsq : v μ ^ 2 ≤ v 0 ^ 2 := by
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have habs : |v μ| ^ 2 ≤ (v 0) ^ 2 := by simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (v μ)]

private lemma p55_forward_light_cone_sum_pos_weights {w : Fin 3 → ℝ} (hw : ∀ j, 0 < w j)
    {v : Fin 3 → Fin 4 → ℝ} (hv : ∀ j, v j ∈ forward_light_cone) :
    (∑ j : Fin 3, w j • v j) ∈ forward_light_cone := by
  rw [Fin.sum_univ_three]
  exact forward_light_cone_add
    (forward_light_cone_add (forward_light_cone_smul_pos (hw 0) (hv 0))
      (forward_light_cone_smul_pos (hw 1) (hv 1)))
    (forward_light_cone_smul_pos (hw 2) (hv 2))

private lemma p55_realGivens_diffTuple4 (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : RealGivens.IsRealGivens G) (z : Fin 4 → Fin 4 → ℂ) (j : Fin 3) :
    diffTuple4 ((real_to_complex_lorentz (real_givens_pol G hG)) • z) j =
      (real_to_complex_lorentz (real_givens_pol G hG)) • diffTuple4 z j := by
  let M : Matrix (Fin 4) (Fin 4) ℂ := RingHom.mapMatrix (algebraMap ℝ ℂ) G
  have hsub : ∀ a b : Fin 4,
      (real_to_complex_lorentz (real_givens_pol G hG) • z) a -
      (real_to_complex_lorentz (real_givens_pol G hG) • z) b =
      (real_to_complex_lorentz (real_givens_pol G hG)) • (z a - z b) := fun a b => by
    change M *ᵥ z a - M *ᵥ z b = M *ᵥ (z a - z b)
    rw [Matrix.mulVec_sub]
  rcases p55_fin3_cases j with rfl | rfl | rfl
  · exact hsub 0 1
  · exact hsub 1 2
  · exact hsub 2 3

private lemma p55_realGivens_re_im (G : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : RealGivens.IsRealGivens G) (ζ : Fin 4 → ℂ) :
    p55_reVec ((real_to_complex_lorentz (real_givens_pol G hG)) • ζ) = G *ᵥ p55_reVec ζ ∧
    p55_negImVec ((real_to_complex_lorentz (real_givens_pol G hG)) • ζ) = G *ᵥ p55_negImVec ζ := by
  constructor
  · ext μ
    change (∑ ν : Fin 4, (G μ ν : ℂ) * ζ ν).re = ∑ ν : Fin 4, G μ ν * (ζ ν).re
    simp [Complex.mul_re]
  · ext μ
    change -(∑ ν : Fin 4, (G μ ν : ℂ) * ζ ν).im = ∑ ν : Fin 4, G μ ν * -(ζ ν).im
    simp [Complex.mul_im, Finset.sum_neg_distrib]

private def p55_slideCfg (z₂ : Fin 4 → Fin 4 → ℂ) (xCanon : ℝ → Fin 4 → Fin 4 → ℝ)
    (sgn c : ℝ) : Fin 4 → Fin 4 → ℂ :=
  fun i μ => z₂ i μ + ((sgn * (xCanon c i μ - xCanon 5 i μ) : ℝ) : ℂ)

private lemma p55_slideCfg_five (z₂ : Fin 4 → Fin 4 → ℂ) (xCanon : ℝ → Fin 4 → Fin 4 → ℝ)
    (sgn : ℝ) : p55_slideCfg z₂ xCanon sgn 5 = z₂ := by
  ext i μ
  simp [p55_slideCfg]

private lemma p55_slideCfg_mem_forwardTube {z₂ : Fin 4 → Fin 4 → ℂ} (hz₂ : z₂ ∈ forward_tube_n 4)
    (xCanon : ℝ → Fin 4 → Fin 4 → ℝ) (sgn c : ℝ) :
    p55_slideCfg z₂ xCanon sgn c ∈ forward_tube_n 4 := by
  intro i hi
  have him : (fun μ => -(p55_slideCfg z₂ xCanon sgn c i μ -
        p55_slideCfg z₂ xCanon sgn c ⟨i.val + 1, hi⟩ μ).im) =
      (fun μ => -(z₂ i μ - z₂ ⟨i.val + 1, hi⟩ μ).im) := by
    ext μ
    simp [p55_slideCfg]
  change (fun μ => -(p55_slideCfg z₂ xCanon sgn c i μ -
      p55_slideCfg z₂ xCanon sgn c ⟨i.val + 1, hi⟩ μ).im) ∈ forward_light_cone
  rw [him]
  exact hz₂ i hi

private lemma p55_diffTuple4_slideCfg (z₂ : Fin 4 → Fin 4 → ℂ) (xCanon : ℝ → Fin 4 → Fin 4 → ℝ)
    (sgn c : ℝ) :
    diffTuple4 (p55_slideCfg z₂ xCanon sgn c) =
      (fun j μ => (diffTuple4 z₂ j μ - ((sgn * p55_realDiffs (xCanon 5) j μ : ℝ) : ℂ)) +
        ((sgn * p55_realDiffs (xCanon c) j μ : ℝ) : ℂ)) := by
  ext j μ
  rcases p55_fin3_cases j with rfl | rfl | rfl <;>
  · simp [diffTuple4, p55_slideCfg, p55_realDiffs, Complex.ofReal_sub, Complex.ofReal_mul]
    ring

private lemma p55_minkowskiInner_symm (x y : Fin 4 → ℝ) :
    minkowskiInner x y = minkowskiInner y x := by
  simp only [minkowskiInner_explicit]; ring

lemma p55_minkowskiInner_sum_left (w : Fin 3 → ℝ) (r : Fin 3 → Fin 4 → ℝ)
    (y : Fin 4 → ℝ) :
    minkowskiInner (∑ j : Fin 3, w j • r j) y = ∑ j : Fin 3, w j * minkowskiInner (r j) y := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [minkowskiInner_explicit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma p55_minkowskiInner_sum_right (r : Fin 3 → Fin 4 → ℝ) (w : Fin 3 → ℝ)
    (y : Fin 4 → ℝ) :
    minkowskiInner y (∑ k : Fin 3, w k • r k) = ∑ k : Fin 3, w k * minkowskiInner y (r k) := by
  rw [p55_minkowskiInner_symm, p55_minkowskiInner_sum_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [p55_minkowskiInner_symm]

private lemma p55_continuous_gramMatrixOfInv4 (j k : Fin 3) :
    Continuous (fun W : Fin 6 → ℂ => gramMatrixOfInv4 W j k) := by
  have h0 : Continuous fun W : Fin 6 → ℂ => W 0 := continuous_apply 0
  have h1 : Continuous fun W : Fin 6 → ℂ => W 1 := continuous_apply 1
  have h2 : Continuous fun W : Fin 6 → ℂ => W 2 := continuous_apply 2
  have h01 : Continuous fun W : Fin 6 → ℂ => (W 3 - W 0 - W 1) / 2 :=
    (((continuous_apply 3).sub h0).sub h1).div_const 2
  have h12 : Continuous fun W : Fin 6 → ℂ => (W 4 - W 1 - W 2) / 2 :=
    (((continuous_apply 4).sub h1).sub h2).div_const 2
  have h02 : Continuous fun W : Fin 6 → ℂ => (W 5 - W 3 - W 4 + W 1) / 2 :=
    ((((continuous_apply 5).sub (continuous_apply 3)).sub
      (continuous_apply 4)).add h1).div_const 2
  rcases p55_fin3_cases j with rfl | rfl | rfl <;>
    rcases p55_fin3_cases k with rfl | rfl | rfl
  · exact h0
  · exact h01
  · exact h02
  · exact h01
  · exact h1
  · exact h12
  · exact h02
  · exact h12
  · exact h2

private lemma p55_minkowskiInner_smul_left (s : ℝ) (x y : Fin 4 → ℝ) :
    minkowskiInner (s • x) y = s * minkowskiInner x y := by
  simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]; ring

private lemma p55_minkowskiInner_smul_right (s : ℝ) (x y : Fin 4 → ℝ) :
    minkowskiInner x (s • y) = s * minkowskiInner x y := by
  simp only [minkowskiInner_explicit, Pi.smul_apply, smul_eq_mul]; ring

private lemma p55_aligned_seq_im_and_norm_tendsto
    (w : Fin 3 → ℝ) (hw_pos : ∀ j, 0 < w j) (σ : Equiv.Perm (Fin 3))
    (dCanon5 : Fin 3 → Fin 4 → ℝ) (m₀ : ℝ) (hm0_pos : 0 < m₀)
    (hUcanon : (∑ j : Fin 3, w j • dCanon5 j) = ![m₀, 0, 0, 0])
    (zn : ℕ → Fin 4 → Fin 4 → ℂ) (hzn_ft : ∀ n, zn n ∈ forward_tube_n 4)
    (hgram_tend : ∀ j k : Fin 3,
      Filter.Tendsto (fun n => complexMinkowskiBilin (diffTuple4 (zn n) j)
        (diffTuple4 (zn n) k)) Filter.atTop
        (𝓝 ((minkowskiInner (dCanon5 j) (dCanon5 k) : ℝ) : ℂ))) :
    ∃ (N₀ : ℕ) (z2n : ℕ → Fin 4 → Fin 4 → ℂ) (sgnn : ℕ → ℝ) (Mn : ℕ → ℝ),
      (∀ n, z2n n ∈ forward_tube_n 4) ∧
      (∀ n, sgnn n = 1 ∨ sgnn n = -1) ∧
      (∀ n, invariantMap4 (z2n n) = invariantMap4 (zn (n + N₀))) ∧
      (∀ n, (∑ j : Fin 3, w j • (sgnn n • p55_reVec (diffTuple4 (z2n n) j))) = ![Mn n, 0, 0, 0]) ∧
      (∀ n, (sgnn n • p55_reVec (diffTuple4 (z2n n) (σ 0))) 2 = 0 ∧
        (sgnn n • p55_reVec (diffTuple4 (z2n n) (σ 0))) 3 = 0 ∧
        0 ≤ (sgnn n • p55_reVec (diffTuple4 (z2n n) (σ 0))) 1 ∧
        (sgnn n • p55_reVec (diffTuple4 (z2n n) (σ 1))) 3 = 0 ∧
        0 ≤ (sgnn n • p55_reVec (diffTuple4 (z2n n) (σ 1))) 2) ∧
      Filter.Tendsto Mn Filter.atTop (𝓝 m₀) ∧
      (∀ j : Fin 3, ∀ μ : Fin 4,
        Filter.Tendsto (fun n => p55_negImVec (diffTuple4 (z2n n) j) μ) Filter.atTop (𝓝 0)) ∧
      (∀ j k : Fin 3, Filter.Tendsto (fun n =>
          minkowskiInner (sgnn n • p55_reVec (diffTuple4 (z2n n) j))
            (sgnn n • p55_reVec (diffTuple4 (z2n n) k)))
        Filter.atTop (𝓝 (minkowskiInner (dCanon5 j) (dCanon5 k)))) := by
  have hm0_sq : m₀ ^ 2 =
      minkowskiInner (∑ j : Fin 3, w j • dCanon5 j) (∑ j : Fin 3, w j • dCanon5 j) := by
    rw [hUcanon]
    simp [minkowskiInner_explicit]
    ring
  let un : ℕ → Fin 4 → ℂ := fun n => ∑ j : Fin 3, (w j : ℂ) • diffTuple4 (zn n) j
  have hu_sq_tend : Filter.Tendsto (fun n => complexMinkowskiSq (un n)) Filter.atTop
      (𝓝 ((m₀ ^ 2 : ℝ) : ℂ)) := by
    have h_id : ∀ d : Fin 3 → Fin 4 → ℂ,
        complexMinkowskiSq (∑ j : Fin 3, (w j : ℂ) • d j) =
        ∑ j : Fin 3, ∑ k : Fin 3, (w j : ℂ) * (w k : ℂ) *
          complexMinkowskiBilin (d j) (d k) := fun d => by
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, complexMinkowskiSq, complexMinkowskiBilin, dotProduct,
        mulVec, minkowskiMetric, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h_ref_id : ((m₀ ^ 2 : ℝ) : ℂ) = ∑ j : Fin 3, ∑ k : Fin 3,
        (w j : ℂ) * (w k : ℂ) * ((minkowskiInner (dCanon5 j) (dCanon5 k) : ℝ) : ℂ) := by
      have h_real : m₀ ^ 2 = ∑ j : Fin 3, ∑ k : Fin 3,
          w j * w k * minkowskiInner (dCanon5 j) (dCanon5 k) := by
        rw [hm0_sq, p55_minkowskiInner_sum_left]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [p55_minkowskiInner_sum_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h_real]
      push_cast
      rfl
    have hsum : Filter.Tendsto (fun n => ∑ j : Fin 3, ∑ k : Fin 3,
        (w j : ℂ) * (w k : ℂ) *
          complexMinkowskiBilin (diffTuple4 (zn n) j) (diffTuple4 (zn n) k))
        Filter.atTop (𝓝 (∑ j : Fin 3, ∑ k : Fin 3,
          (w j : ℂ) * (w k : ℂ) * ((minkowskiInner (dCanon5 j) (dCanon5 k) : ℝ) : ℂ))) :=
      tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_const_nhds.mul (hgram_tend j k)
    have hfun : (fun n => complexMinkowskiSq (un n)) = fun n => ∑ j : Fin 3, ∑ k : Fin 3,
        (w j : ℂ) * (w k : ℂ) *
          complexMinkowskiBilin (diffTuple4 (zn n) j) (diffTuple4 (zn n) k) := by
      ext n; exact h_id (diffTuple4 (zn n))
    rw [hfun, h_ref_id]
    exact hsum
  have hu_re_tend : Filter.Tendsto (fun n => (complexMinkowskiSq (un n)).re)
      Filter.atTop (𝓝 (m₀ ^ 2)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp hu_sq_tend
    rwa [Complex.ofReal_re] at h
  have hu_im_tend : Filter.Tendsto (fun n => (complexMinkowskiSq (un n)).im)
      Filter.atTop (𝓝 0) := by
    have h := Complex.continuous_im.continuousAt.tendsto.comp hu_sq_tend
    rwa [Complex.ofReal_im] at h
  have hV_un : ∀ n, p55_negImVec (un n) ∈ forward_light_cone := fun n => by
    have h_eq : p55_negImVec (un n) =
        ∑ j : Fin 3, w j • p55_negImVec (diffTuple4 (zn n) j) := by
      ext μ
      dsimp [un]
      rw [Finset.sum_apply, Fin.sum_univ_three]
      simp [p55_negImVec, Fin.sum_univ_three]
    rw [h_eq]
    refine p55_forward_light_cone_sum_pos_weights hw_pos fun j => ?_
    have hj := hzn_ft n
    rcases p55_fin3_cases j with rfl | rfl | rfl
    · convert hj 0 (by decide) using 1
      ext μ; simp [p55_negImVec, diffTuple4]
    · convert hj 1 (by decide) using 1
      ext μ; simp [p55_negImVec, diffTuple4]
    · convert hj 2 (by decide) using 1
      ext μ; simp [p55_negImVec, diffTuple4]
  have hu_re_pos_ev : ∀ᶠ n in Filter.atTop, m₀ ^ 2 / 2 < (complexMinkowskiSq (un n)).re :=
    (hu_re_tend.eventually (Ioi_mem_nhds (by linarith [sq_pos_of_pos hm0_pos])))
  have hUre_pos : ∀ᶠ n in Filter.atTop, m₀ ^ 2 / 2 <
      minkowskiInner (p55_reVec (un n)) (p55_reVec (un n)) :=
    hu_re_pos_ev.mono fun n hn => by
      have hdecomp := (p55_complexMinkowskiBilin_re_im (un n) (un n)).1
      change (complexMinkowskiSq (un n)).re =
        minkowskiInner (p55_reVec (un n)) (p55_reVec (un n)) -
        minkowskiInner (p55_negImVec (un n)) (p55_negImVec (un n)) at hdecomp
      linarith [(hV_un n).2]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hUre_pos
  have h_aln : ∀ n : ℕ, ∃ (G : Matrix (Fin 4) (Fin 4) ℝ) (sgn : ℝ),
      RealGivens.IsRealGivens G ∧ (sgn = 1 ∨ sgn = -1) ∧
      G *ᵥ p55_reVec (un (n + N₀)) =
        ![sgn * Real.sqrt (minkowskiInner (p55_reVec (un (n + N₀)))
          (p55_reVec (un (n + N₀)))), 0, 0, 0] ∧
      (G *ᵥ p55_reVec (diffTuple4 (zn (n + N₀)) (σ 0))) 2 = 0 ∧
      (G *ᵥ p55_reVec (diffTuple4 (zn (n + N₀)) (σ 0))) 3 = 0 ∧
      0 ≤ sgn * (G *ᵥ p55_reVec (diffTuple4 (zn (n + N₀)) (σ 0))) 1 ∧
      (G *ᵥ p55_reVec (diffTuple4 (zn (n + N₀)) (σ 1))) 3 = 0 ∧
      0 ≤ sgn * (G *ᵥ p55_reVec (diffTuple4 (zn (n + N₀)) (σ 1))) 2 := fun n =>
    p55_exists_realGivens_align_frame
      (p55_reVec (un (n + N₀))) (p55_reVec (diffTuple4 (zn (n + N₀)) (σ 0)))
      (p55_reVec (diffTuple4 (zn (n + N₀)) (σ 1)))
      (lt_trans (div_pos (sq_pos_of_pos hm0_pos) two_pos)
        (hN₀ (n + N₀) (Nat.le_add_left N₀ n)))
  choose Gn sgnn hGn hsgnn_or hprops using h_aln
  let z2n : ℕ → Fin 4 → Fin 4 → ℂ := fun n =>
    (real_to_complex_lorentz (real_givens_pol (Gn n) (hGn n))) • zn (n + N₀)
  have hz2n_ft : ∀ n, z2n n ∈ forward_tube_n 4 := fun n =>
    real_lorentz_preserves_tube 4 (real_givens_pol (Gn n) (hGn n)) (zn (n + N₀))
      (hzn_ft (n + N₀))
  have hz2n_inv : ∀ n, invariantMap4 (z2n n) = invariantMap4 (zn (n + N₀)) := fun n =>
    invariantMap4_lorentz_invariant (real_to_complex_lorentz (real_givens_pol (Gn n) (hGn n)))
      (zn (n + N₀))
  let rn : ℕ → Fin 3 → Fin 4 → ℝ := fun n j => sgnn n • p55_reVec (diffTuple4 (z2n n) j)
  let vn : ℕ → Fin 3 → Fin 4 → ℝ := fun n j => p55_negImVec (diffTuple4 (z2n n) j)
  have hsgnn_sq : ∀ n, sgnn n ^ 2 = 1 := fun n => by rcases hsgnn_or n with h | h <;> simp [h]
  let Mn : ℕ → ℝ := fun n =>
    Real.sqrt (minkowskiInner (p55_reVec (un (n + N₀))) (p55_reVec (un (n + N₀))))
  have hMn_ge : ∀ n, m₀ / 2 < Mn n := fun n => by
    have h1 : (m₀ / 2) ^ 2 < minkowskiInner (p55_reVec (un (n + N₀)))
        (p55_reVec (un (n + N₀))) := by
      linarith [hN₀ (n + N₀) (Nat.le_add_left N₀ n), sq_pos_of_pos hm0_pos]
    exact (Real.lt_sqrt (by linarith)).mpr h1
  have hUre_rn : ∀ n, (∑ j : Fin 3, w j • rn n j) = ![Mn n, 0, 0, 0] := fun n => by
    have h_id : (∑ j : Fin 3, w j • rn n j) =
        sgnn n • (Gn n *ᵥ p55_reVec (un (n + N₀))) := by
      have h_eq : ∀ j, p55_reVec (diffTuple4 (z2n n) j) =
          Gn n *ᵥ p55_reVec (diffTuple4 (zn (n + N₀)) j) := fun j => by
        dsimp [z2n]
        rw [p55_realGivens_diffTuple4]
        exact (p55_realGivens_re_im (Gn n) (hGn n) _).1
      ext μ
      simp_rw [rn, h_eq, Pi.smul_apply, smul_eq_mul]
      have hu_re : p55_reVec (un (n + N₀)) =
          ∑ j : Fin 3, w j • p55_reVec (diffTuple4 (zn (n + N₀)) j) := by
        ext ν
        simp only [p55_reVec, un, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
      rw [Fin.sum_univ_three]
      rw [hu_re, Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h_id, (hprops n).1]
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · change sgnn n * (sgnn n * Mn n) = Mn n
      calc sgnn n * (sgnn n * Mn n) = sgnn n ^ 2 * Mn n := by ring
        _ = Mn n := by rw [hsgnn_sq n, one_mul]
    · simp
    · simp
    · simp
  have hre2_eq : ∀ n j, p55_reVec (diffTuple4 (z2n n) j) =
      Gn n *ᵥ p55_reVec (diffTuple4 (zn (n + N₀)) j) := fun n j => by
    dsimp [z2n]; rw [p55_realGivens_diffTuple4]; exact (p55_realGivens_re_im _ _ _).1
  have hrn_A2 : ∀ n, rn n (σ 0) 2 = 0 := fun n => by
    dsimp [rn]; rw [hre2_eq, (hprops n).2.1]; simp
  have hrn_A3 : ∀ n, rn n (σ 0) 3 = 0 := fun n => by
    dsimp [rn]; rw [hre2_eq, (hprops n).2.2.1]; simp
  have hrn_A1_nn : ∀ n, 0 ≤ rn n (σ 0) 1 := fun n => by
    dsimp [rn]; rw [hre2_eq]; exact (hprops n).2.2.2.1
  have hrn_B3 : ∀ n, rn n (σ 1) 3 = 0 := fun n => by
    dsimp [rn]; rw [hre2_eq, (hprops n).2.2.2.2.1]; simp
  have hrn_B2_nn : ∀ n, 0 ≤ rn n (σ 1) 2 := fun n => by
    dsimp [rn]; rw [hre2_eq]; exact (hprops n).2.2.2.2.2
  have hvn_cone : ∀ n j, vn n j ∈ forward_light_cone := fun n j => by
    have hj := hz2n_ft n
    rcases p55_fin3_cases j with rfl | rfl | rfl
    · convert hj 0 (by decide) using 1
      ext μ; simp [vn, p55_negImVec, diffTuple4]
    · convert hj 1 (by decide) using 1
      ext μ; simp [vn, p55_negImVec, diffTuple4]
    · convert hj 2 (by decide) using 1
      ext μ; simp [vn, p55_negImVec, diffTuple4]
  let V2n : ℕ → Fin 4 → ℝ := fun n => ∑ j : Fin 3, w j • vn n j
  have hV2n_eq : ∀ n, V2n n = Gn n *ᵥ p55_negImVec (un (n + N₀)) := fun n => by
    have h_id : p55_negImVec (un (n + N₀)) =
        ∑ j : Fin 3, w j • p55_negImVec (diffTuple4 (zn (n + N₀)) j) := by
      ext μ
      dsimp [un]
      rw [Finset.sum_apply, Fin.sum_univ_three]
      simp [p55_negImVec, Fin.sum_univ_three]
    have h_v : ∀ j, vn n j = Gn n *ᵥ p55_negImVec (diffTuple4 (zn (n + N₀)) j) := fun j => by
      dsimp [vn, z2n]; rw [p55_realGivens_diffTuple4]; exact (p55_realGivens_re_im _ _ _).2
    dsimp [V2n]
    simp_rw [h_v]
    rw [h_id, Fin.sum_univ_three, Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hu_im_eq : ∀ n, (complexMinkowskiSq (un (n + N₀))).im =
      -2 * sgnn n * Mn n * V2n n 0 := fun n => by
    have hmet := RealGivens.IsRealGivens_lorentz (hGn n)
    have hsq := (p55_complexMinkowskiBilin_re_im (un (n + N₀)) (un (n + N₀))).2
    rw [p55_minkowskiInner_symm (p55_negImVec (un (n + N₀)))] at hsq
    have h_inn : minkowskiInner (p55_reVec (un (n + N₀))) (p55_negImVec (un (n + N₀))) =
        minkowskiInner (Gn n *ᵥ p55_reVec (un (n + N₀)))
          (Gn n *ᵥ p55_negImVec (un (n + N₀))) :=
      (minkowskiInner_mulVec_eq (Gn n) hmet _ _).symm
    have h_e0 : minkowskiInner ![sgnn n * Mn n, 0, 0, 0] (V2n n) = sgnn n * Mn n * V2n n 0 := by
      simp [minkowskiInner_explicit]
    have hprop1 : Gn n *ᵥ p55_reVec (un (n + N₀)) = ![sgnn n * Mn n, 0, 0, 0] := (hprops n).1
    rw [h_inn, hprop1, ← hV2n_eq n, h_e0] at hsq
    change (complexMinkowskiSq (un (n + N₀))).im = _ at hsq
    rw [hsq]
    ring
  have hV2n_0_tend : Filter.Tendsto (fun n => V2n n 0) Filter.atTop (𝓝 0) := by
    have him_shift : Filter.Tendsto (fun n => |(complexMinkowskiSq (un (n + N₀))).im|)
        Filter.atTop (𝓝 0) := by
      have h : Filter.Tendsto (fun n => |(complexMinkowskiSq (un (n + N₀))).im|)
          Filter.atTop (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto.comp
          (hu_im_tend.comp (Filter.tendsto_add_atTop_nat N₀))
      rwa [abs_zero] at h
    have hbound : ∀ n, 0 ≤ V2n n 0 ∧ V2n n 0 ≤ |(complexMinkowskiSq (un (n + N₀))).im| / m₀ :=
      fun n => by
      have hpos_sum : 0 ≤ V2n n 0 := by
        dsimp [V2n]
        rw [Finset.sum_apply]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (hw_pos j).le (hvn_cone n j).1.le
      have hsgn_abs : |sgnn n| = 1 := by rcases hsgnn_or n with h | h <;> simp [h]
      have habs_eq : |(complexMinkowskiSq (un (n + N₀))).im| = 2 * Mn n * V2n n 0 := by
        rw [hu_im_eq n, abs_mul, abs_mul, abs_mul, abs_neg, abs_two, hsgn_abs,
          abs_of_pos (lt_trans (half_pos hm0_pos) (hMn_ge n)), abs_of_nonneg hpos_sum]
        ring
      have hle_m : m₀ ≤ 2 * Mn n := by linarith [hMn_ge n]
      refine ⟨hpos_sum, ?_⟩
      rw [le_div_iff₀ hm0_pos, habs_eq]
      calc V2n n 0 * m₀ ≤ V2n n 0 * (2 * Mn n) := mul_le_mul_of_nonneg_left hle_m hpos_sum
        _ = 2 * Mn n * V2n n 0 := by ring
    have hd := him_shift.div_const m₀
    rw [zero_div] at hd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun n => (hbound n).1) (fun n => (hbound n).2)
  have hvn_tend : ∀ j μ, Filter.Tendsto (fun n => vn n j μ) Filter.atTop (𝓝 0) := by
    intro j μ
    have hj_pos : 0 < w j := hw_pos j
    have hbound : ∀ n, -(V2n n 0 / w j) ≤ vn n j μ ∧ vn n j μ ≤ V2n n 0 / w j := fun n => by
      have hle0 : w j * vn n j 0 ≤ V2n n 0 := by
        change w j * vn n j 0 ≤ (∑ k : Fin 3, w k • vn n k) 0
        rw [Finset.sum_apply]
        exact Finset.single_le_sum (f := fun k : Fin 3 => (w k • vn n k) 0)
          (fun k _ => mul_nonneg (hw_pos k).le (hvn_cone n k).1.le) (Finset.mem_univ j)
      have hv0_le : vn n j 0 ≤ V2n n 0 / w j := (le_div_iff₀' hj_pos).mpr hle0
      have hcoord := p55_forward_light_cone_coord_bound (hvn_cone n j) μ
      rcases abs_le.mp hcoord with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have ht1 := (hV2n_0_tend.div_const (w j)).neg
    rw [zero_div, neg_zero] at ht1
    have ht2 := hV2n_0_tend.div_const (w j)
    rw [zero_div] at ht2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht1 ht2
      (fun n => (hbound n).1) (fun n => (hbound n).2)
  have hV2n_sq_tend : Filter.Tendsto (fun n => minkowskiInner (V2n n) (V2n n))
      Filter.atTop (𝓝 0) := by
    have h_eq : ∀ n, minkowskiInner (V2n n) (V2n n) =
        (∑ j : Fin 3, w j * vn n j 0) ^ 2 - (∑ j : Fin 3, w j * vn n j 1) ^ 2 -
        (∑ j : Fin 3, w j * vn n j 2) ^ 2 - (∑ j : Fin 3, w j * vn n j 3) ^ 2 := fun n => by
      simp only [minkowskiInner_explicit, V2n, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        ← sq]
    have hcoord_tend : ∀ μ : Fin 4,
        Filter.Tendsto (fun n => ∑ j : Fin 3, w j * vn n j μ) Filter.atTop (𝓝 0) := fun μ => by
      have h : Filter.Tendsto (fun n => ∑ j : Fin 3, w j * vn n j μ)
          Filter.atTop (𝓝 (∑ j : Fin 3, w j * (0 : ℝ))) :=
        tendsto_finsetSum Finset.univ fun j _ => tendsto_const_nhds.mul (hvn_tend j μ)
      have hsum0 : (∑ j : Fin 3, w j * (0 : ℝ)) = 0 := by simp
      rwa [hsum0] at h
    simp_rw [h_eq]
    have h0 : Filter.Tendsto (fun n => ((∑ j : Fin 3, w j * vn n j 0) ^ 2 -
        (∑ j : Fin 3, w j * vn n j 1) ^ 2 - (∑ j : Fin 3, w j * vn n j 2) ^ 2 -
        (∑ j : Fin 3, w j * vn n j 3) ^ 2)) Filter.atTop (𝓝 (0 ^ 2 - 0 ^ 2 - 0 ^ 2 - 0 ^ 2)) :=
      (((hcoord_tend 0).pow 2).sub ((hcoord_tend 1).pow 2) |>.sub
        ((hcoord_tend 2).pow 2)).sub ((hcoord_tend 3).pow 2)
    have h0z : (0 ^ 2 - 0 ^ 2 - 0 ^ 2 - 0 ^ 2 : ℝ) = 0 := by norm_num
    rwa [h0z] at h0
  have hMn_sq_tend : Filter.Tendsto (fun n => minkowskiInner (p55_reVec (un (n + N₀)))
      (p55_reVec (un (n + N₀)))) Filter.atTop (𝓝 (m₀ ^ 2)) := by
    have hmet := fun n => RealGivens.IsRealGivens_lorentz (hGn n)
    have hV_eq : ∀ n, minkowskiInner (p55_negImVec (un (n + N₀)))
        (p55_negImVec (un (n + N₀))) = minkowskiInner (V2n n) (V2n n) := fun n => by
      rw [hV2n_eq n, minkowskiInner_mulVec_eq (Gn n) (hmet n)]
    have hre_eq : ∀ n, minkowskiInner (p55_reVec (un (n + N₀))) (p55_reVec (un (n + N₀))) =
        (complexMinkowskiSq (un (n + N₀))).re + minkowskiInner (V2n n) (V2n n) := fun n => by
      have hdecomp := (p55_complexMinkowskiBilin_re_im (un (n + N₀)) (un (n + N₀))).1
      change (complexMinkowskiSq (un (n + N₀))).re = _ at hdecomp
      rw [hV_eq n] at hdecomp
      linarith
    have h_add := (hu_re_tend.comp (Filter.tendsto_add_atTop_nat N₀)).add hV2n_sq_tend
    rw [add_zero] at h_add
    simp_rw [hre_eq]
    exact h_add
  have hMn_tend : Filter.Tendsto Mn Filter.atTop (𝓝 m₀) := by
    have hsq := hMn_sq_tend.sqrt
    rwa [Real.sqrt_sq hm0_pos.le] at hsq
  have hrn_inner_tend : ∀ j k : Fin 3,
      Filter.Tendsto (fun n => minkowskiInner (rn n j) (rn n k)) Filter.atTop
        (𝓝 (minkowskiInner (dCanon5 j) (dCanon5 k))) := by
    intro j k
    have hB_eq : ∀ n, complexMinkowskiBilin (diffTuple4 (z2n n) j) (diffTuple4 (z2n n) k) =
        complexMinkowskiBilin (diffTuple4 (zn (n + N₀)) j) (diffTuple4 (zn (n + N₀)) k) :=
      fun n => by
      dsimp [z2n]
      rw [p55_realGivens_diffTuple4, p55_realGivens_diffTuple4]
      change complexMinkowskiBilin (_ *ᵥ _) (_ *ᵥ _) = _
      exact complexMinkowskiBilin_mulVec_eq _ (real_to_complex_lorentz _).property.1 _ _
    have hr_eq : ∀ n, minkowskiInner (rn n j) (rn n k) =
        (complexMinkowskiBilin (diffTuple4 (zn (n + N₀)) j) (diffTuple4 (zn (n + N₀)) k)).re +
        minkowskiInner (vn n j) (vn n k) := fun n => by
      rw [← hB_eq n]
      have hdec := (p55_complexMinkowskiBilin_re_im (diffTuple4 (z2n n) j)
        (diffTuple4 (z2n n) k)).1
      have h_inn_sgn : minkowskiInner (rn n j) (rn n k) =
          minkowskiInner (p55_reVec (diffTuple4 (z2n n) j))
            (p55_reVec (diffTuple4 (z2n n) k)) := by
        dsimp [rn]
        rw [p55_minkowskiInner_smul_left, p55_minkowskiInner_smul_right]
        rw [← mul_assoc, ← sq, hsgnn_sq n, one_mul]
      rw [h_inn_sgn]
      change (complexMinkowskiBilin (diffTuple4 (z2n n) j) (diffTuple4 (z2n n) k)).re =
        minkowskiInner (p55_reVec (diffTuple4 (z2n n) j)) (p55_reVec (diffTuple4 (z2n n) k)) -
        minkowskiInner (vn n j) (vn n k) at hdec
      linarith
    have hBre : Filter.Tendsto (fun n =>
        (complexMinkowskiBilin (diffTuple4 (zn (n + N₀)) j) (diffTuple4 (zn (n + N₀)) k)).re)
        Filter.atTop (𝓝 (minkowskiInner (dCanon5 j) (dCanon5 k))) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp
        ((hgram_tend j k).comp (Filter.tendsto_add_atTop_nat N₀))
      rwa [Complex.ofReal_re] at h
    have hv_inn : Filter.Tendsto (fun n => minkowskiInner (vn n j) (vn n k))
        Filter.atTop (𝓝 0) := by
      simp_rw [minkowskiInner_explicit]
      have hz : Filter.Tendsto (fun n => vn n j 0 * vn n k 0 - vn n j 1 * vn n k 1 -
          vn n j 2 * vn n k 2 - vn n j 3 * vn n k 3) Filter.atTop
          (𝓝 (0 * 0 - 0 * 0 - 0 * 0 - 0 * 0)) :=
        (((hvn_tend j 0).mul (hvn_tend k 0)).sub ((hvn_tend j 1).mul (hvn_tend k 1)) |>.sub
          ((hvn_tend j 2).mul (hvn_tend k 2))).sub ((hvn_tend j 3).mul (hvn_tend k 3))
      have hz0 : (0 * 0 - 0 * 0 - 0 * 0 - 0 * 0 : ℝ) = 0 := by norm_num
      rwa [hz0] at hz
    have hs := hBre.add hv_inn
    rw [add_zero] at hs
    simp_rw [hr_eq]
    exact hs
  exact ⟨N₀, z2n, sgnn, Mn, hz2n_ft, hsgnn_or, hz2n_inv, hUre_rn,
    fun n => ⟨hrn_A2 n, hrn_A3 n, hrn_A1_nn n, hrn_B3 n, hrn_B2_nn n⟩,
    hMn_tend, hvn_tend, hrn_inner_tend⟩

private lemma p55_aligned_seq_coords_tendsto
    (w : Fin 3 → ℝ) (hw_pos : ∀ j, 0 < w j) (σ : Equiv.Perm (Fin 3))
    (dCanon5 : Fin 3 → Fin 4 → ℝ) (m₀ : ℝ) (hm0_pos : 0 < m₀)
    (hUcanon : (∑ j : Fin 3, w j • dCanon5 j) = ![m₀, 0, 0, 0])
    (hdCanon_A2 : dCanon5 (σ 0) 2 = 0) (hdCanon_A3 : dCanon5 (σ 0) 3 = 0)
    (hdCanon_A1_pos : 0 < dCanon5 (σ 0) 1)
    (hdCanon_B3 : dCanon5 (σ 1) 3 = 0) (hdCanon_B2_nn : 0 ≤ dCanon5 (σ 1) 2)
    (rn : ℕ → Fin 3 → Fin 4 → ℝ) (Mn : ℕ → ℝ)
    (hUre_rn : ∀ n, (∑ j : Fin 3, w j • rn n j) = ![Mn n, 0, 0, 0])
    (hrn_A2 : ∀ n, rn n (σ 0) 2 = 0) (hrn_A3 : ∀ n, rn n (σ 0) 3 = 0)
    (hrn_A1_nn : ∀ n, 0 ≤ rn n (σ 0) 1) (hrn_B3 : ∀ n, rn n (σ 1) 3 = 0)
    (hrn_B2_nn : ∀ n, 0 ≤ rn n (σ 1) 2)
    (hMn_tend : Filter.Tendsto Mn Filter.atTop (𝓝 m₀))
    (hrn_inner_tend : ∀ j k : Fin 3,
      Filter.Tendsto (fun n => minkowskiInner (rn n j) (rn n k)) Filter.atTop
        (𝓝 (minkowskiInner (dCanon5 j) (dCanon5 k)))) :
    ∀ j : Fin 3, ∀ μ : Fin 4,
      Filter.Tendsto (fun n => rn n j μ) Filter.atTop (𝓝 (dCanon5 j μ)) := by
  have hdCanon_0_eq : ∀ j, m₀ * dCanon5 j 0 =
      ∑ k : Fin 3, w k * minkowskiInner (dCanon5 k) (dCanon5 j) := fun j => by
    have h1 : minkowskiInner ![m₀, 0, 0, 0] (dCanon5 j) = m₀ * dCanon5 j 0 := by
      simp [minkowskiInner_explicit]
    rw [← h1, ← hUcanon, p55_minkowskiInner_sum_left]
  have hdCanon_A1_sq : dCanon5 (σ 0) 1 ^ 2 = dCanon5 (σ 0) 0 ^ 2 -
      minkowskiInner (dCanon5 (σ 0)) (dCanon5 (σ 0)) := by
    rw [minkowskiInner_explicit, hdCanon_A2, hdCanon_A3]; ring
  have hrn_0_tend : ∀ j : Fin 3,
      Filter.Tendsto (fun n => rn n j 0) Filter.atTop (𝓝 (dCanon5 j 0)) := by
    intro j
    have hev_Mn : ∀ᶠ n in Filter.atTop, m₀ / 2 < Mn n :=
      hMn_tend.eventually (Ioi_mem_nhds (half_lt_self hm0_pos))
    have h_ev_id : ∀ᶠ n in Filter.atTop,
        rn n j 0 = (∑ k : Fin 3, w k * minkowskiInner (rn n k) (rn n j)) / Mn n :=
      hev_Mn.mono fun n hn => by
        have hMn_ne : Mn n ≠ 0 := by linarith [hm0_pos]
        have h1 : Mn n * rn n j 0 = minkowskiInner ![Mn n, 0, 0, 0] (rn n j) := by
          simp [minkowskiInner_explicit]
        rw [← hUre_rn n, p55_minkowskiInner_sum_left] at h1
        exact eq_div_of_mul_eq hMn_ne ((mul_comm (rn n j 0) (Mn n)).trans h1)
    have hnum : Filter.Tendsto (fun n => ∑ k : Fin 3, w k * minkowskiInner (rn n k) (rn n j))
        Filter.atTop (𝓝 (m₀ * dCanon5 j 0)) := by
      rw [hdCanon_0_eq j]
      exact tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_const_nhds.mul (hrn_inner_tend k j)
    have hquot := hnum.div hMn_tend hm0_pos.ne'
    rw [mul_div_cancel_left₀ _ hm0_pos.ne'] at hquot
    exact hquot.congr' (h_ev_id.mono fun _ h => h.symm)
  have hrn_A1_tend : Filter.Tendsto (fun n => rn n (σ 0) 1) Filter.atTop
      (𝓝 (dCanon5 (σ 0) 1)) := by
    have h_id : ∀ n, rn n (σ 0) 1 =
        Real.sqrt (rn n (σ 0) 0 ^ 2 - minkowskiInner (rn n (σ 0)) (rn n (σ 0))) := fun n => by
      have h := minkowskiInner_explicit (rn n (σ 0)) (rn n (σ 0))
      rw [hrn_A2 n, hrn_A3 n] at h
      have hsq : rn n (σ 0) 0 ^ 2 - minkowskiInner (rn n (σ 0)) (rn n (σ 0)) =
          rn n (σ 0) 1 ^ 2 := by linarith
      rw [hsq, Real.sqrt_sq (hrn_A1_nn n)]
    have h_inside : Filter.Tendsto (fun n =>
        rn n (σ 0) 0 ^ 2 - minkowskiInner (rn n (σ 0)) (rn n (σ 0))) Filter.atTop
        (𝓝 (dCanon5 (σ 0) 1 ^ 2)) := by
      rw [hdCanon_A1_sq]
      exact ((hrn_0_tend (σ 0)).pow 2).sub (hrn_inner_tend (σ 0) (σ 0))
    simp_rw [h_id]
    have hsq := h_inside.sqrt
    rwa [Real.sqrt_sq hdCanon_A1_pos.le] at hsq
  have hrn_B1_tend : Filter.Tendsto (fun n => rn n (σ 1) 1) Filter.atTop
      (𝓝 (dCanon5 (σ 1) 1)) := by
    have hev_pos : ∀ᶠ n in Filter.atTop, dCanon5 (σ 0) 1 / 2 < rn n (σ 0) 1 :=
      hrn_A1_tend.eventually (Ioi_mem_nhds (half_lt_self hdCanon_A1_pos))
    have h_ev_id : ∀ᶠ n in Filter.atTop, rn n (σ 1) 1 =
        (rn n (σ 0) 0 * rn n (σ 1) 0 - minkowskiInner (rn n (σ 0)) (rn n (σ 1))) /
          rn n (σ 0) 1 := hev_pos.mono fun n hn => by
      have hA1_ne : rn n (σ 0) 1 ≠ 0 := by linarith [hdCanon_A1_pos]
      have h := minkowskiInner_explicit (rn n (σ 0)) (rn n (σ 1))
      rw [hrn_A2 n, hrn_A3 n, hrn_B3 n] at h
      have heq : rn n (σ 1) 1 * rn n (σ 0) 1 =
          rn n (σ 0) 0 * rn n (σ 1) 0 - minkowskiInner (rn n (σ 0)) (rn n (σ 1)) := by linarith
      exact eq_div_of_mul_eq hA1_ne heq
    have hquot : Filter.Tendsto (fun n =>
        (rn n (σ 0) 0 * rn n (σ 1) 0 - minkowskiInner (rn n (σ 0)) (rn n (σ 1))) /
          rn n (σ 0) 1) Filter.atTop
        (𝓝 ((dCanon5 (σ 0) 0 * dCanon5 (σ 1) 0 -
          minkowskiInner (dCanon5 (σ 0)) (dCanon5 (σ 1))) / dCanon5 (σ 0) 1)) :=
      (((hrn_0_tend (σ 0)).mul (hrn_0_tend (σ 1))).sub
        (hrn_inner_tend (σ 0) (σ 1))).div hrn_A1_tend hdCanon_A1_pos.ne'
    have hlim_eq : (dCanon5 (σ 0) 0 * dCanon5 (σ 1) 0 -
        minkowskiInner (dCanon5 (σ 0)) (dCanon5 (σ 1))) / dCanon5 (σ 0) 1 =
        dCanon5 (σ 1) 1 := by
      have heq : dCanon5 (σ 1) 1 * dCanon5 (σ 0) 1 =
          dCanon5 (σ 0) 0 * dCanon5 (σ 1) 0 -
          minkowskiInner (dCanon5 (σ 0)) (dCanon5 (σ 1)) := by
        rw [minkowskiInner_explicit, hdCanon_A2, hdCanon_A3, hdCanon_B3]; ring
      exact (eq_div_of_mul_eq hdCanon_A1_pos.ne' heq).symm
    rw [hlim_eq] at hquot
    exact hquot.congr' (h_ev_id.mono fun _ h => h.symm)
  have hrn_B2_tend : Filter.Tendsto (fun n => rn n (σ 1) 2) Filter.atTop
      (𝓝 (dCanon5 (σ 1) 2)) := by
    have h_id : ∀ n, rn n (σ 1) 2 = Real.sqrt (rn n (σ 1) 0 ^ 2 - rn n (σ 1) 1 ^ 2 -
        minkowskiInner (rn n (σ 1)) (rn n (σ 1))) := fun n => by
      have h := minkowskiInner_explicit (rn n (σ 1)) (rn n (σ 1))
      rw [hrn_B3 n] at h
      have hsq : rn n (σ 1) 0 ^ 2 - rn n (σ 1) 1 ^ 2 - minkowskiInner (rn n (σ 1)) (rn n (σ 1)) =
          rn n (σ 1) 2 ^ 2 := by linarith
      rw [hsq, Real.sqrt_sq (hrn_B2_nn n)]
    have h_inside : Filter.Tendsto (fun n =>
        rn n (σ 1) 0 ^ 2 - rn n (σ 1) 1 ^ 2 - minkowskiInner (rn n (σ 1)) (rn n (σ 1)))
        Filter.atTop (𝓝 (dCanon5 (σ 1) 2 ^ 2)) := by
      have hsq_ref : dCanon5 (σ 1) 2 ^ 2 = dCanon5 (σ 1) 0 ^ 2 - dCanon5 (σ 1) 1 ^ 2 -
          minkowskiInner (dCanon5 (σ 1)) (dCanon5 (σ 1)) := by
        rw [minkowskiInner_explicit, hdCanon_B3]; ring
      rw [hsq_ref]
      exact (((hrn_0_tend (σ 1)).pow 2).sub (hrn_B1_tend.pow 2)).sub
        (hrn_inner_tend (σ 1) (σ 1))
    simp_rw [h_id]
    have hsq := h_inside.sqrt
    rwa [Real.sqrt_sq hdCanon_B2_nn] at hsq
  have hrn_A_sp : ∀ μ : Fin 4, μ ≠ 0 →
      Filter.Tendsto (fun n => rn n (σ 0) μ) Filter.atTop (𝓝 (dCanon5 (σ 0) μ)) := by
    intro μ hμ0
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact False.elim (hμ0 rfl)
    · exact hrn_A1_tend
    · simp_rw [hrn_A2, hdCanon_A2]; exact tendsto_const_nhds
    · simp_rw [hrn_A3, hdCanon_A3]; exact tendsto_const_nhds
  have hrn_B_sp : ∀ μ : Fin 4, μ ≠ 0 →
      Filter.Tendsto (fun n => rn n (σ 1) μ) Filter.atTop (𝓝 (dCanon5 (σ 1) μ)) := by
    intro μ hμ0
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact False.elim (hμ0 rfl)
    · exact hrn_B1_tend
    · exact hrn_B2_tend
    · simp_rw [hrn_B3, hdCanon_B3]; exact tendsto_const_nhds
  have hrn_C_sp : ∀ μ : Fin 4, μ ≠ 0 →
      Filter.Tendsto (fun n => rn n (σ 2) μ) Filter.atTop (𝓝 (dCanon5 (σ 2) μ)) := by
    intro μ hμ0
    have hwC_ne : w (σ 2) ≠ 0 := (hw_pos (σ 2)).ne'
    have h_perm_sum : ∀ (f : Fin 3 → ℝ), (∑ j : Fin 3, f j) = f (σ 0) + f (σ 1) + f (σ 2) :=
      fun f => by rw [← Equiv.sum_comp σ f, Fin.sum_univ_three]
    have h_rn_id : ∀ n, rn n (σ 2) μ =
        -(w (σ 0) * rn n (σ 0) μ + w (σ 1) * rn n (σ 1) μ) / w (σ 2) := fun n => by
      have h0 := congrFun (hUre_rn n) μ
      have hμ_val : (![Mn n, (0 : ℝ), 0, 0] : Fin 4 → ℝ) μ = 0 := by
        rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
        · exact False.elim (hμ0 rfl)
        · rfl
        · rfl
        · rfl
      rw [Finset.sum_apply] at h0
      simp only [Pi.smul_apply, smul_eq_mul] at h0
      rw [h_perm_sum (fun j => w j * rn n j μ), hμ_val] at h0
      have heq : rn n (σ 2) μ * w (σ 2) = -(w (σ 0) * rn n (σ 0) μ + w (σ 1) * rn n (σ 1) μ) :=
        by linarith
      exact eq_div_of_mul_eq hwC_ne heq
    have h_ref_id : dCanon5 (σ 2) μ =
        -(w (σ 0) * dCanon5 (σ 0) μ + w (σ 1) * dCanon5 (σ 1) μ) / w (σ 2) := by
      have h0 := congrFun hUcanon μ
      have hμ_val : (![m₀, (0 : ℝ), 0, 0] : Fin 4 → ℝ) μ = 0 := by
        rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
        · exact False.elim (hμ0 rfl)
        · rfl
        · rfl
        · rfl
      rw [Finset.sum_apply] at h0
      simp only [Pi.smul_apply, smul_eq_mul] at h0
      rw [h_perm_sum (fun j => w j * dCanon5 j μ), hμ_val] at h0
      have heq : dCanon5 (σ 2) μ * w (σ 2) =
          -(w (σ 0) * dCanon5 (σ 0) μ + w (σ 1) * dCanon5 (σ 1) μ) := by linarith
      exact eq_div_of_mul_eq hwC_ne heq
    simp_rw [h_rn_id, h_ref_id]
    exact (((tendsto_const_nhds.mul (hrn_A_sp μ hμ0)).add
      (tendsto_const_nhds.mul (hrn_B_sp μ hμ0))).neg).div_const (w (σ 2))
  intro j μ
  by_cases hμ0 : μ = 0
  · subst hμ0; exact hrn_0_tend j
  · have hj : ∃ a : Fin 3, σ a = j := ⟨σ.symm j, σ.apply_symm_apply j⟩
    rcases hj with ⟨a, rfl⟩
    rcases p55_fin3_cases a with rfl | rfl | rfl
    · exact hrn_A_sp μ hμ0
    · exact hrn_B_sp μ hμ0
    · exact hrn_C_sp μ hμ0

lemma p55_exists_aligned_slide
    (xRef : ℝ → Fin 4 → Fin 4 → ℝ)
    (hxCont : ContinuousOn xRef (Set.Icc (39 / 10 : ℝ) 5))
    (w : Fin 3 → ℝ) (hw_pos : ∀ j, 0 < w j) (σ : Equiv.Perm (Fin 3))
    (hU5_pos : 0 < minkowskiInner (∑ j : Fin 3, w j • p55_realDiffs (xRef 5) j)
      (∑ j : Fin 3, w j • p55_realDiffs (xRef 5) j))
    (hA5_pos : 0 < (minkowskiInner (p55_realDiffs (xRef 5) (σ 0))
        (∑ j : Fin 3, w j • p55_realDiffs (xRef 5) j)) ^ 2 -
      minkowskiInner (p55_realDiffs (xRef 5) (σ 0)) (p55_realDiffs (xRef 5) (σ 0)) *
      minkowskiInner (∑ j : Fin 3, w j • p55_realDiffs (xRef 5) j)
        (∑ j : Fin 3, w j • p55_realDiffs (xRef 5) j)) :
    ∀ R_target : ℝ, 0 < R_target → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ forward_tube_n 4, dist (invariantMap4 z) (invariantMap4 (p55_coeRealCfg (xRef 5))) < δ →
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) ∧
          γ 5 = invariantMap4 z ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) 5,
            γ c ∈ invariantExtendedTube4 ∧
            dist (γ c) (invariantMap4 (p55_coeRealCfg (xRef c))) < R_target := by
  intro R_target hRt
  let dRef : ℝ → Fin 3 → Fin 4 → ℝ := fun c => p55_realDiffs (xRef c)
  let U5 : Fin 4 → ℝ := ∑ j : Fin 3, w j • dRef 5 j
  obtain ⟨G_ref, sgn_ref, hGref, hsgn_ref, hGref_U, hGref_A2, hGref_A3, hGref_A1,
    hGref_B3, hGref_B2⟩ :=
    p55_exists_realGivens_align_frame U5 (dRef 5 (σ 0)) (dRef 5 (σ 1)) hU5_pos
  have hsgn_ref_sq : sgn_ref ^ 2 = 1 := by rcases hsgn_ref with h | h <;> simp [h]
  let xCanon : ℝ → Fin 4 → Fin 4 → ℝ := fun c i => sgn_ref • (G_ref *ᵥ xRef c i)
  let dCanon : ℝ → Fin 3 → Fin 4 → ℝ := fun c => p55_realDiffs (xCanon c)
  let m₀ : ℝ := Real.sqrt (minkowskiInner U5 U5)
  have hm0_pos : 0 < m₀ := Real.sqrt_pos.mpr hU5_pos
  have hm0_sq : m₀ ^ 2 = minkowskiInner U5 U5 := Real.sq_sqrt hU5_pos.le
  have hdCanon_eq : ∀ c j, dCanon c j = sgn_ref • (G_ref *ᵥ dRef c j) := fun c j => by
    ext μ
    rcases p55_fin3_cases j with rfl | rfl | rfl <;>
    · change sgn_ref * (G_ref *ᵥ xRef c _) μ - sgn_ref * (G_ref *ᵥ xRef c _) μ =
        sgn_ref * (G_ref *ᵥ (xRef c _ - xRef c _)) μ
      rw [Matrix.mulVec_sub]
      simp [Pi.sub_apply]
      ring
  have hUcanon : (∑ j : Fin 3, w j • dCanon 5 j) = ![m₀, 0, 0, 0] := by
    have h1 : (∑ j : Fin 3, w j • dCanon 5 j) = sgn_ref • (G_ref *ᵥ U5) := by
      simp_rw [hdCanon_eq]
      rw [Fin.sum_univ_three]
      dsimp [U5]
      rw [Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
      ext μ
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, hGref_U]
    ext μ
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
    · change sgn_ref * (sgn_ref * m₀) = m₀
      calc sgn_ref * (sgn_ref * m₀) = sgn_ref ^ 2 * m₀ := by ring
        _ = m₀ := by rw [hsgn_ref_sq, one_mul]
    · simp
    · simp
    · simp
  have hGref_met := RealGivens.IsRealGivens_lorentz hGref
  have hdCanon_inner : ∀ j k, minkowskiInner (dCanon 5 j) (dCanon 5 k) =
      minkowskiInner (dRef 5 j) (dRef 5 k) := fun j k => by
    rw [hdCanon_eq, hdCanon_eq, p55_minkowskiInner_smul_left, p55_minkowskiInner_smul_right,
      minkowskiInner_mulVec_eq G_ref hGref_met]
    calc sgn_ref * (sgn_ref * minkowskiInner (dRef 5 j) (dRef 5 k))
        = sgn_ref ^ 2 * minkowskiInner (dRef 5 j) (dRef 5 k) := by ring
      _ = minkowskiInner (dRef 5 j) (dRef 5 k) := by rw [hsgn_ref_sq, one_mul]
  have hdCanon_A2 : dCanon 5 (σ 0) 2 = 0 := by rw [hdCanon_eq]; simp [hGref_A2]
  have hdCanon_A3 : dCanon 5 (σ 0) 3 = 0 := by rw [hdCanon_eq]; simp [hGref_A3]
  have hdCanon_A1_nn : 0 ≤ dCanon 5 (σ 0) 1 := by rw [hdCanon_eq]; simpa using hGref_A1
  have hdCanon_B3 : dCanon 5 (σ 1) 3 = 0 := by rw [hdCanon_eq]; simp [hGref_B3]
  have hdCanon_B2_nn : 0 ≤ dCanon 5 (σ 1) 2 := by rw [hdCanon_eq]; simpa using hGref_B2
  have hdCanon_0_eq : ∀ j, m₀ * dCanon 5 j 0 = minkowskiInner (dRef 5 j) U5 := fun j => by
    have h1 : minkowskiInner ![m₀, 0, 0, 0] (dCanon 5 j) = m₀ * dCanon 5 j 0 := by
      simp [minkowskiInner_explicit]
    rw [← h1, ← hUcanon, p55_minkowskiInner_sum_left]
    simp_rw [hdCanon_inner]
    rw [← p55_minkowskiInner_sum_left, p55_minkowskiInner_symm]
  have hdCanon_A1_sq : dCanon 5 (σ 0) 1 ^ 2 = dCanon 5 (σ 0) 0 ^ 2 -
      minkowskiInner (dRef 5 (σ 0)) (dRef 5 (σ 0)) := by
    have h := hdCanon_inner (σ 0) (σ 0)
    rw [minkowskiInner_explicit, hdCanon_A2, hdCanon_A3] at h
    linarith
  have hdCanon_A1_pos : 0 < dCanon 5 (σ 0) 1 := by
    have hm4_pos : 0 < m₀ ^ 2 := sq_pos_of_pos hm0_pos
    have hmul : m₀ ^ 2 * dCanon 5 (σ 0) 1 ^ 2 =
        (minkowskiInner (dRef 5 (σ 0)) U5) ^ 2 -
        minkowskiInner (dRef 5 (σ 0)) (dRef 5 (σ 0)) * minkowskiInner U5 U5 := by
      calc m₀ ^ 2 * dCanon 5 (σ 0) 1 ^ 2
          = (m₀ * dCanon 5 (σ 0) 0) ^ 2 -
            minkowskiInner (dRef 5 (σ 0)) (dRef 5 (σ 0)) * m₀ ^ 2 := by rw [hdCanon_A1_sq]; ring
        _ = (minkowskiInner (dRef 5 (σ 0)) U5) ^ 2 -
            minkowskiInner (dRef 5 (σ 0)) (dRef 5 (σ 0)) * minkowskiInner U5 U5 := by
            rw [hdCanon_0_eq, hm0_sq]
    have hsq_pos : 0 < dCanon 5 (σ 0) 1 ^ 2 := by nlinarith
    exact lt_of_le_of_ne hdCanon_A1_nn (fun h0 => by rw [← h0] at hsq_pos; norm_num at hsq_pos)
  have hxCanon_cont : ContinuousOn xCanon (Set.Icc (39 / 10 : ℝ) 5) := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun μ => ?_
    have hxi : ContinuousOn (fun c => (G_ref *ᵥ xRef c i) μ) (Set.Icc (39 / 10 : ℝ) 5) := by
      change ContinuousOn (fun c => ∑ ν : Fin 4, G_ref μ ν * xRef c i ν) (Set.Icc (39 / 10 : ℝ) 5)
      exact continuousOn_finsetSum Finset.univ fun ν _ =>
        continuousOn_const.mul ((continuous_apply ν).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hxCont))
    exact continuousOn_const.mul hxi
  let dC_fun : ℝ → Fin 3 → Fin 4 → ℂ := fun c j μ => ((dCanon c j μ : ℝ) : ℂ)
  have hdCanon_cont : ContinuousOn dC_fun (Set.Icc (39 / 10 : ℝ) 5) := by
    refine continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun μ => ?_
    refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    rcases p55_fin3_cases j with rfl | rfl | rfl <;>
    · refine ((continuous_apply μ).comp_continuousOn
          ((continuous_apply _).comp_continuousOn hxCanon_cont)).sub
        ((continuous_apply μ).comp_continuousOn
          ((continuous_apply _).comp_continuousOn hxCanon_cont))
  have hinv_c : ∀ c : ℝ, p55_invOfDiffs (dC_fun c) =
      invariantMap4 (p55_coeRealCfg (xRef c)) := fun c => by
    have h1 : dC_fun c = diffTuple4 (p55_coeRealCfg (xCanon c)) := by
      ext j μ
      rcases p55_fin3_cases j with rfl | rfl | rfl <;>
      · simp [dC_fun, dCanon, p55_realDiffs, diffTuple4, p55_coeRealCfg]
    have h2 : p55_coeRealCfg (xCanon c) =
        (real_to_complex_lorentz (real_givens_pol G_ref hGref)) •
          (((sgn_ref : ℂ) • p55_coeRealCfg (xRef c))) := by
      ext i μ
      change ((sgn_ref * (G_ref *ᵥ xRef c i) μ : ℝ) : ℂ) =
        ∑ ν : Fin 4, (G_ref μ ν : ℂ) * ((sgn_ref : ℂ) * (xRef c i ν : ℂ))
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
      congr 1; ext ν; ring
    rw [h1, p55_invOfDiffs_diffTuple4, h2, invariantMap4_lorentz_invariant, invariantMap4_smul]
    have hsq1 : (sgn_ref : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn_ref_sq
    rw [hsq1, one_smul]
  let S_d : Set (Fin 3 → Fin 4 → ℂ) := dC_fun '' Set.Icc (39 / 10 : ℝ) 5
  let T_d : Set (Fin 3 → Fin 4 → ℂ) := S_d ∪ Neg.neg '' S_d
  have hSd_cpt : IsCompact S_d := isCompact_Icc.image_of_continuousOn hdCanon_cont
  have hTd_cpt : IsCompact T_d := hSd_cpt.union (hSd_cpt.image continuous_neg)
  have hTd_ne : T_d.Nonempty := ⟨dC_fun 5, Or.inl ⟨5, ⟨by norm_num, le_rfl⟩, rfl⟩⟩
  have hball_pt : ∀ p : T_d, ∃ r : ℝ, 0 < r ∧
      ∀ q ∈ Metric.ball p.1 r, dist (p55_invOfDiffs q) (p55_invOfDiffs p.1) < R_target / 2 :=
    fun p =>
      Metric.tendsto_nhds_nhds.mp p55_continuous_invOfDiffs.continuousAt (R_target / 2)
        (half_pos hRt)
  choose r hr_pos hr_ball using hball_pt
  have hcov : T_d ⊆ ⋃ p : T_d, Metric.ball p.1 (r p / 2) := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨p, hp⟩))⟩
  obtain ⟨F_cov, hF_cov⟩ := hTd_cpt.elim_finite_subcover (fun p : T_d => Metric.ball p.1 (r p / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hF_ne : F_cov.Nonempty := by
    rcases hTd_ne with ⟨p₀, hp₀⟩
    have hm := hF_cov hp₀
    simp only [Set.mem_iUnion, exists_prop] at hm
    rcases hm with ⟨p, hpF, _⟩
    exact ⟨p, hpF⟩
  let ε : ℝ := F_cov.inf' hF_ne (fun p => r p / 2)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hF_ne).mpr fun p _ => half_pos (hr_pos p)
  have hε_bound : ∀ d₀ ∈ T_d, ∀ err : Fin 3 → Fin 4 → ℂ, (∀ j μ, ‖err j μ‖ < ε) →
      dist (p55_invOfDiffs (fun j μ => err j μ + d₀ j μ)) (p55_invOfDiffs d₀) < R_target := by
    intro d₀ hd₀ err herr
    have hm := hF_cov hd₀
    simp only [Set.mem_iUnion, exists_prop] at hm
    rcases hm with ⟨p, hpF, hdp⟩
    have hε_le : ε ≤ r p / 2 := Finset.inf'_le (fun q : T_d => r q / 2) hpF
    have h1 : d₀ ∈ Metric.ball p.1 (r p) :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp hdp).trans_le (by linarith [hr_pos p]))
    have hd_err : dist (fun j μ => err j μ + d₀ j μ) d₀ < ε := by
      rw [dist_pi_lt_iff hε_pos]; intro j
      rw [dist_pi_lt_iff hε_pos]; intro μ
      simpa [Complex.dist_eq] using herr j μ
    have h2 : (fun j μ => err j μ + d₀ j μ) ∈ Metric.ball p.1 (r p) :=
      Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle _ d₀ p.1)
        (by linarith [Metric.mem_ball.mp hdp]))
    have hd1 := hr_ball p d₀ h1
    have hd2 := hr_ball p (fun j μ => err j μ + d₀ j μ) h2
    exact lt_of_le_of_lt (dist_triangle_right _ _ (p55_invOfDiffs p.1)) (by linarith)
  have hδ_align : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ forward_tube_n 4,
      dist (invariantMap4 z) (invariantMap4 (p55_coeRealCfg (xRef 5))) < δ →
      ∃ (z₂ : Fin 4 → Fin 4 → ℂ) (sgn : ℝ),
        z₂ ∈ forward_tube_n 4 ∧ (sgn = 1 ∨ sgn = -1) ∧
        invariantMap4 z₂ = invariantMap4 z ∧
        ∀ j μ, ‖diffTuple4 z₂ j μ - ((sgn * dCanon 5 j μ : ℝ) : ℂ)‖ < ε := by
    by_contra hnot
    push Not at hnot
    let U5C : Fin 6 → ℂ := invariantMap4 (p55_coeRealCfg (xRef 5))
    have hstep : ∀ n : ℕ, ∃ z : Fin 4 → Fin 4 → ℂ, z ∈ forward_tube_n 4 ∧
        dist (invariantMap4 z) U5C < 1 / ((n : ℝ) + 1) ∧
        ∀ (z₂ : Fin 4 → Fin 4 → ℂ) (sgn : ℝ), z₂ ∈ forward_tube_n 4 → (sgn = 1 ∨ sgn = -1) →
          invariantMap4 z₂ = invariantMap4 z →
          ∃ j μ, ε ≤ ‖diffTuple4 z₂ j μ - ((sgn * dCanon 5 j μ : ℝ) : ℂ)‖ := fun n => by
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simpa [U5C] using hnot (1 / ((n : ℝ) + 1)) hn
    choose zn hzn_ft hzn_dist hzn_bad using hstep
    have hinv_tend : Filter.Tendsto (fun n => invariantMap4 (zn n)) Filter.atTop (𝓝 U5C) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun n hn => (hzn_dist n).trans_le ?_⟩
      have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) h1
      exact h2.trans hN.le
    have hgram_tend : ∀ j k : Fin 3,
        Filter.Tendsto (fun n => complexMinkowskiBilin (diffTuple4 (zn n) j)
          (diffTuple4 (zn n) k)) Filter.atTop
          (𝓝 ((minkowskiInner (dCanon 5 j) (dCanon 5 k) : ℝ) : ℂ)) := by
      intro j k
      rw [hdCanon_inner j k]
      have heq_n : ∀ n, complexMinkowskiBilin (diffTuple4 (zn n) j) (diffTuple4 (zn n) k) =
          gramMatrixOfInv4 (invariantMap4 (zn n)) j k := fun n => by
        rw [gramMatrixOfInv4_invariantMap4_eq_gramMatrix4]; rfl
      have heq_ref : ((minkowskiInner (dRef 5 j) (dRef 5 k) : ℝ) : ℂ) =
          gramMatrixOfInv4 U5C j k := by
        dsimp [U5C]
        rw [gramMatrixOfInv4_invariantMap4_eq_gramMatrix4]
        change ((minkowskiInner (dRef 5 j) (dRef 5 k) : ℝ) : ℂ) =
          complexMinkowskiBilin (diffTuple4 (p55_coeRealCfg (xRef 5)) j)
            (diffTuple4 (p55_coeRealCfg (xRef 5)) k)
        have hd_real : ∀ a : Fin 3, diffTuple4 (p55_coeRealCfg (xRef 5)) a =
            p55_coeRealVec (dRef 5 a) := fun a => by
          ext μ
          rcases p55_fin3_cases a with rfl | rfl | rfl <;>
          · simp [diffTuple4, p55_coeRealCfg, p55_coeRealVec, dRef, p55_realDiffs]
        rw [hd_real j, hd_real k]
        exact p55_complexMinkowskiBilin_coeRealVec (dRef 5 j) (dRef 5 k)
      have hcont_g : Continuous (fun W : Fin 6 → ℂ => gramMatrixOfInv4 W j k) :=
        p55_continuous_gramMatrixOfInv4 j k
      simp_rw [heq_n]
      rw [heq_ref]
      exact (hcont_g.continuousAt.tendsto).comp hinv_tend
    obtain ⟨N₀, z2n, sgnn, Mn, hz2n_ft, hsgnn_or, hz2n_inv, hUre_rn, hrn_props,
      hMn_tend, hvn_tend, hrn_inner_tend⟩ :=
      p55_aligned_seq_im_and_norm_tendsto w hw_pos σ (dCanon 5) m₀ hm0_pos hUcanon
        zn hzn_ft hgram_tend
    have hrn_all_tend := p55_aligned_seq_coords_tendsto w hw_pos σ (dCanon 5) m₀ hm0_pos hUcanon
      hdCanon_A2 hdCanon_A3 hdCanon_A1_pos hdCanon_B3 hdCanon_B2_nn
      (fun n j => sgnn n • p55_reVec (diffTuple4 (z2n n) j)) Mn
      hUre_rn (fun n => (hrn_props n).1) (fun n => (hrn_props n).2.1)
      (fun n => (hrn_props n).2.2.1) (fun n => (hrn_props n).2.2.2.1)
      (fun n => (hrn_props n).2.2.2.2) hMn_tend hrn_inner_tend
    have hnorm_tend : ∀ j : Fin 3, ∀ μ : Fin 4,
        Filter.Tendsto (fun n => ‖diffTuple4 (z2n n) j μ - ((sgnn n * dCanon 5 j μ : ℝ) : ℂ)‖)
          Filter.atTop (𝓝 0) := by
      intro j μ
      let rn_elt : ℕ → ℝ := fun n => (sgnn n • p55_reVec (diffTuple4 (z2n n) j)) μ
      let vn_elt : ℕ → ℝ := fun n => p55_negImVec (diffTuple4 (z2n n) j) μ
      have hsgnn_sq : ∀ n, sgnn n ^ 2 = 1 := fun n => by rcases hsgnn_or n with h | h <;> simp [h]
      have h_bound : ∀ n, ‖diffTuple4 (z2n n) j μ - ((sgnn n * dCanon 5 j μ : ℝ) : ℂ)‖ ≤
          |rn_elt n - dCanon 5 j μ| + |vn_elt n| := fun n => by
        have h_decomp : diffTuple4 (z2n n) j μ - ((sgnn n * dCanon 5 j μ : ℝ) : ℂ) =
            ((sgnn n * (rn_elt n - dCanon 5 j μ) : ℝ) : ℂ) -
              ((vn_elt n : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · have hr_eq : (diffTuple4 (z2n n) j μ).re = sgnn n * rn_elt n := by
              change p55_reVec (diffTuple4 (z2n n) j) μ =
                sgnn n * (sgnn n * p55_reVec (diffTuple4 (z2n n) j) μ)
              rw [← mul_assoc, ← sq, hsgnn_sq n, one_mul]
            simp [hr_eq]
            ring
          · have hi_eq : (diffTuple4 (z2n n) j μ).im = -vn_elt n := by
              change (diffTuple4 (z2n n) j μ).im = -(-(diffTuple4 (z2n n) j μ).im)
              ring
            simp [hi_eq]
        rw [h_decomp]
        have hsgn_abs : |sgnn n| = 1 := by rcases hsgnn_or n with h | h <;> simp [h]
        have hA : ‖((sgnn n * (rn_elt n - dCanon 5 j μ) : ℝ) : ℂ)‖ = |rn_elt n - dCanon 5 j μ| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul]
        have hB : ‖((vn_elt n : ℝ) : ℂ) * Complex.I‖ = |vn_elt n| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        calc ‖((sgnn n * (rn_elt n - dCanon 5 j μ) : ℝ) : ℂ) - ((vn_elt n : ℝ) : ℂ) * Complex.I‖
            ≤ ‖((sgnn n * (rn_elt n - dCanon 5 j μ) : ℝ) : ℂ)‖ +
              ‖((vn_elt n : ℝ) : ℂ) * Complex.I‖ := norm_sub_le _ _
          _ = |rn_elt n - dCanon 5 j μ| + |vn_elt n| := by rw [hA, hB]
      have h_rhs : Filter.Tendsto (fun n => |rn_elt n - dCanon 5 j μ| + |vn_elt n|)
          Filter.atTop (𝓝 0) := by
        have h1 : Filter.Tendsto (fun n => |rn_elt n - dCanon 5 j μ|) Filter.atTop (𝓝 0) := by
          have h : Filter.Tendsto (fun n => |rn_elt n - dCanon 5 j μ|)
              Filter.atTop (𝓝 |dCanon 5 j μ - dCanon 5 j μ|) :=
            continuous_abs.continuousAt.tendsto.comp ((hrn_all_tend j μ).sub tendsto_const_nhds)
          rwa [sub_self, abs_zero] at h
        have h2 : Filter.Tendsto (fun n => |vn_elt n|) Filter.atTop (𝓝 0) := by
          have h : Filter.Tendsto (fun n => |vn_elt n|) Filter.atTop (𝓝 |(0 : ℝ)|) :=
            continuous_abs.continuousAt.tendsto.comp (hvn_tend j μ)
          rwa [abs_zero] at h
        have h_add := h1.add h2
        rwa [add_zero] at h_add
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
        (fun n => norm_nonneg _) h_bound
    have hev_all : ∀ᶠ n in Filter.atTop,
        ∀ j : Fin 3, ∀ μ : Fin 4,
          ‖diffTuple4 (z2n n) j μ - ((sgnn n * dCanon 5 j μ : ℝ) : ℂ)‖ < ε := by
      have h_j : ∀ j : Fin 3, ∀ᶠ n in Filter.atTop, ∀ μ : Fin 4,
          ‖diffTuple4 (z2n n) j μ - ((sgnn n * dCanon 5 j μ : ℝ) : ℂ)‖ < ε := fun j =>
        Filter.eventually_all.mpr fun μ =>
          (hnorm_tend j μ).eventually (Iio_mem_nhds hε_pos)
      exact Filter.eventually_all.mpr h_j
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_all
    obtain ⟨j₀, μ₀, hjμ⟩ := hzn_bad (N₁ + N₀) (z2n N₁) (sgnn N₁)
      (hz2n_ft N₁) (hsgnn_or N₁) (hz2n_inv N₁)
    exact absurd (hN₁ N₁ le_rfl j₀ μ₀) (not_lt.mpr hjμ)
  obtain ⟨δ, hδ_pos, hδ_fn⟩ := hδ_align
  refine ⟨δ, hδ_pos, fun z hz hdist => ?_⟩
  obtain ⟨z₂, sgn, hz₂_ft, hsgn, hz₂_inv, herr⟩ := hδ_fn z hz hdist
  let γ : ℝ → Fin 6 → ℂ := fun c => invariantMap4 (p55_slideCfg z₂ xCanon sgn c)
  have hγ_cont : ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) := by
    refine continuousOn_pi.mpr fun k => ?_
    have hslide_cont : ContinuousOn (p55_slideCfg z₂ xCanon sgn) (Set.Icc (39 / 10 : ℝ) 5) := by
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun μ => ?_
      have hx : ContinuousOn (fun c => xCanon c i μ) (Set.Icc (39 / 10 : ℝ) 5) :=
        (continuous_apply μ).comp_continuousOn ((continuous_apply i).comp_continuousOn hxCanon_cont)
      exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_const.mul (hx.sub continuousOn_const)) (Set.mapsTo_univ _ _))
    exact (continuous_apply k).comp_continuousOn
      (continuous_invariantMap4.continuousOn.comp hslide_cont (Set.mapsTo_univ _ _))
  refine ⟨γ, hγ_cont, ?_, fun c hc => ?_⟩
  · dsimp [γ]; rw [p55_slideCfg_five, hz₂_inv]
  · refine ⟨⟨p55_slideCfg z₂ xCanon sgn c,
      forward_tube_subset_extended_tube_n 4 (p55_slideCfg_mem_forwardTube hz₂_ft xCanon sgn c),
      rfl⟩, ?_⟩
    dsimp [γ]
    rw [← p55_invOfDiffs_diffTuple4, p55_diffTuple4_slideCfg]
    let d₀ : Fin 3 → Fin 4 → ℂ := fun j μ => ((sgn * dCanon c j μ : ℝ) : ℂ)
    have hd₀_mem : d₀ ∈ T_d := by
      rcases hsgn with rfl | rfl
      · exact Or.inl ⟨c, hc, by ext j μ; simp [d₀, dC_fun]⟩
      · exact Or.inr ⟨dC_fun c, ⟨c, hc, rfl⟩, by ext j μ; simp [d₀, dC_fun]⟩
    have hinv_d0 : p55_invOfDiffs d₀ = invariantMap4 (p55_coeRealCfg (xRef c)) := by
      rcases hsgn with rfl | rfl
      · simpa [d₀, dC_fun] using hinv_c c
      · have hd0_eq : d₀ = -dC_fun c := by ext j μ; simp [d₀, dC_fun]
        rw [hd0_eq, p55_invOfDiffs_neg, hinv_c c]
    rw [← hinv_d0]
    exact hε_bound d₀ hd₀_mem
      (fun j μ => diffTuple4 z₂ j μ - ((sgn * dCanon 5 j μ : ℝ) : ℂ)) herr

def p55_xSaddleR (c : ℝ) : Fin 4 → Fin 4 → ℝ :=
  let a : ℝ := Real.sqrt ((c - 2) / 8)
  let b : ℝ := Real.sqrt c / 2
  ![![a, b, 0, 0], ![-a, 0, b, 0], ![a, -b, 0, 0], ![-a, 0, -b, 0]]

lemma p55_continuous_xSaddleR : Continuous p55_xSaddleR := by
  have ha : Continuous fun c : ℝ => Real.sqrt ((c - 2) / 8) :=
    Real.continuous_sqrt.comp ((continuous_id.sub continuous_const).div_const 8)
  have hb : Continuous fun c : ℝ => Real.sqrt c / 2 := Real.continuous_sqrt.div_const 2
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  rcases p55_fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp only [p55_xSaddleR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact ha
  · exact hb
  · exact continuous_const
  · exact continuous_const
  · exact ha.neg
  · exact continuous_const
  · exact hb
  · exact continuous_const
  · exact ha
  · exact hb.neg
  · exact continuous_const
  · exact continuous_const
  · exact ha.neg
  · exact continuous_const
  · exact hb.neg
  · exact continuous_const

lemma p55_invariantMap4_xSaddleR {c : ℝ} (hc : 2 ≤ c) :
    invariantMap4 (p55_coeRealCfg (p55_xSaddleR c)) = symOppNeg4 c := by
  have ha_sq : ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ^ 2 = ((c - 2 : ℝ) : ℂ) / 8 := by
    have h0 : Real.sqrt ((c - 2) / 8) ^ 2 = (c - 2) / 8 := Real.sq_sqrt (by linarith)
    exact_mod_cast h0
  have hb_sq : ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 = (c : ℂ) / 4 := by
    have h0 : (Real.sqrt c / 2) ^ 2 = c / 4 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]
      norm_num
    exact_mod_cast h0
  ext k
  rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [invariantMap4_apply_zero]
    simp only [p55_coeRealCfg, p55_xSaddleR, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_neg,
      Complex.ofReal_zero]
    calc (((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - -((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (((Real.sqrt c / 2 : ℝ) : ℂ) - 0) ^ 2 - (0 - ((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2
        = 4 * ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ^ 2 - 2 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by
          ring
      _ = 4 * (((c - 2 : ℝ) : ℂ) / 8) - 2 * ((c : ℂ) / 4) := by rw [ha_sq, hb_sq]
      _ = -1 := by push_cast; ring
  · rw [invariantMap4_apply_one]
    simp only [p55_coeRealCfg, p55_xSaddleR, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_neg,
      Complex.ofReal_zero]
    calc (-((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (0 - -((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 - (((Real.sqrt c / 2 : ℝ) : ℂ) - 0) ^ 2 -
          (0 - 0) ^ 2
        = 4 * ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ^ 2 - 2 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by
          ring
      _ = 4 * (((c - 2 : ℝ) : ℂ) / 8) - 2 * ((c : ℂ) / 4) := by rw [ha_sq, hb_sq]
      _ = -1 := by push_cast; ring
  · rw [invariantMap4_apply_two]
    simp only [p55_coeRealCfg, p55_xSaddleR, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_neg,
      Complex.ofReal_zero]
    calc (((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - -((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (-((Real.sqrt c / 2 : ℝ) : ℂ) - 0) ^ 2 - (0 - -((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2
        = 4 * ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ^ 2 - 2 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by
          ring
      _ = 4 * (((c - 2 : ℝ) : ℂ) / 8) - 2 * ((c : ℂ) / 4) := by rw [ha_sq, hb_sq]
      _ = -1 := by push_cast; ring
  · rw [invariantMap4_apply_three]
    simp only [p55_coeRealCfg, p55_xSaddleR, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_neg,
      Complex.ofReal_zero]
    calc (((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (((Real.sqrt c / 2 : ℝ) : ℂ) - -((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2 - (0 - 0) ^ 2
        = -4 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by ring
      _ = -4 * ((c : ℂ) / 4) := by rw [hb_sq]
      _ = -(c : ℂ) := by ring
  · rw [invariantMap4_apply_four]
    simp only [p55_coeRealCfg, p55_xSaddleR, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_neg,
      Complex.ofReal_zero]
    calc (-((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - -((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2 -
          (((Real.sqrt c / 2 : ℝ) : ℂ) - -((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2
        = -4 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by ring
      _ = -4 * ((c : ℂ) / 4) := by rw [hb_sq]
      _ = -(c : ℂ) := by ring
  · rw [invariantMap4_apply_five]
    simp only [p55_coeRealCfg, p55_xSaddleR, symOppNeg4, complexMinkowskiSq_explicit, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_neg,
      Complex.ofReal_zero]
    calc (((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) - -((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ)) ^ 2 -
          (((Real.sqrt c / 2 : ℝ) : ℂ) - 0) ^ 2 - (0 - -((Real.sqrt c / 2 : ℝ) : ℂ)) ^ 2 -
          (0 - 0) ^ 2
        = 4 * ((Real.sqrt ((c - 2) / 8) : ℝ) : ℂ) ^ 2 - 2 * ((Real.sqrt c / 2 : ℝ) : ℂ) ^ 2 := by
          ring
      _ = 4 * (((c - 2 : ℝ) : ℂ) / 8) - 2 * ((c : ℂ) / 4) := by rw [ha_sq, hb_sq]
      _ = -1 := by push_cast; ring

private lemma p55_minkowskiInner_xSaddleR5_perm (π : Equiv.Perm (Fin 4)) (j k : Fin 3) :
    ((minkowskiInner (p55_realDiffs (p55_xSaddleR 5 ∘ π) j)
      (p55_realDiffs (p55_xSaddleR 5 ∘ π) k) : ℝ) : ℂ) =
      gramMatrixOfInv4 (permInv4 π (symOppNeg4 5)) j k := by
  have h1 : p55_coeRealCfg (p55_xSaddleR 5 ∘ π) = p55_coeRealCfg (p55_xSaddleR 5) ∘ π := rfl
  have hd : ∀ a : Fin 3, diffTuple4 (p55_coeRealCfg (p55_xSaddleR 5 ∘ π)) a =
      p55_coeRealVec (p55_realDiffs (p55_xSaddleR 5 ∘ π) a) := fun a => by
    ext μ; rcases p55_fin3_cases a with rfl | rfl | rfl <;>
    · simp [diffTuple4, p55_coeRealCfg, p55_coeRealVec, p55_realDiffs]
  have hbil : ((minkowskiInner (p55_realDiffs (p55_xSaddleR 5 ∘ π) j)
      (p55_realDiffs (p55_xSaddleR 5 ∘ π) k) : ℝ) : ℂ) =
      complexMinkowskiBilin (diffTuple4 (p55_coeRealCfg (p55_xSaddleR 5 ∘ π)) j)
        (diffTuple4 (p55_coeRealCfg (p55_xSaddleR 5 ∘ π)) k) := by
    rw [hd j, hd k]
    exact p55_complexMinkowskiBilin_coeRealVec _ _
  rw [hbil]
  change gramMatrix4 (p55_coeRealCfg (p55_xSaddleR 5 ∘ π)) j k = _
  rw [← gramMatrixOfInv4_invariantMap4_eq_gramMatrix4, h1, invariantMap4_perm,
    p55_invariantMap4_xSaddleR (by norm_num)]

private lemma p55_exists_aligned_slide_of_perm (π : Equiv.Perm (Fin 4))
    (w : Fin 3 → ℝ) (hw_pos : ∀ j, 0 < w j) (σ : Equiv.Perm (Fin 3))
    (G : Fin 3 → Fin 3 → ℝ)
    (hG_eq : ∀ j k : Fin 3, (gramMatrixOfInv4 (permInv4 π (symOppNeg4 5)) j k).re = G j k)
    {uSq hA : ℝ}
    (huSq_eq : (∑ j : Fin 3, ∑ k : Fin 3, w j * w k * G j k) = uSq)
    (hA_eq : (∑ k : Fin 3, w k * G (σ 0) k) = hA)
    (h_u_pos : 0 < uSq)
    (h_a_pos : 0 < hA ^ 2 - G (σ 0) (σ 0) * uSq) :
    ∀ R_target : ℝ, 0 < R_target → ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ forward_tube_n 4,
        dist (invariantMap4 z) (permInv4 π (symOppNeg4 5)) < δ →
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) ∧
          γ 5 = invariantMap4 z ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) 5,
            γ c ∈ invariantExtendedTube4 ∧
            dist (γ c) (permInv4 π (symOppNeg4 c)) < R_target := by
  let xRef : ℝ → Fin 4 → Fin 4 → ℝ := fun c => p55_xSaddleR c ∘ π
  have hxCont : ContinuousOn xRef (Set.Icc (39 / 10 : ℝ) 5) :=
    (continuous_pi fun i => (continuous_apply (π i)).comp p55_continuous_xSaddleR).continuousOn
  have hinv_perm : ∀ c : ℝ, 2 ≤ c →
      invariantMap4 (p55_coeRealCfg (xRef c)) = permInv4 π (symOppNeg4 c) := fun c hc => by
    have h1 : p55_coeRealCfg (xRef c) = p55_coeRealCfg (p55_xSaddleR c) ∘ π := rfl
    rw [h1, invariantMap4_perm, p55_invariantMap4_xSaddleR hc]
  have hgram_eq : ∀ j k : Fin 3,
      minkowskiInner (p55_realDiffs (xRef 5) j) (p55_realDiffs (xRef 5) k) = G j k := fun j k => by
    have h := congrArg Complex.re (p55_minkowskiInner_xSaddleR5_perm π j k)
    simpa [hG_eq j k] using h
  let d5 := p55_realDiffs (xRef 5)
  let U5v := ∑ j : Fin 3, w j • d5 j
  have hU_sum : minkowskiInner U5v U5v = uSq := by
    rw [← huSq_eq]
    dsimp [U5v]
    rw [p55_minkowskiInner_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [p55_minkowskiInner_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hgram_eq j k]; ring
  have hdA_sum : minkowskiInner (d5 (σ 0)) U5v = hA := by
    rw [← hA_eq]
    dsimp [U5v]
    rw [p55_minkowskiInner_sum_right]
    refine Finset.sum_congr rfl fun k _ => by rw [hgram_eq (σ 0) k]
  have hU5_pos' : 0 < minkowskiInner U5v U5v := by rw [hU_sum]; exact h_u_pos
  have hA5_pos' : 0 < (minkowskiInner (d5 (σ 0)) U5v) ^ 2 -
      minkowskiInner (d5 (σ 0)) (d5 (σ 0)) * minkowskiInner U5v U5v := by
    rw [hdA_sum, hgram_eq, hU_sum]; exact h_a_pos
  intro R_target hRt
  obtain ⟨δ, hδ_pos, hslide⟩ :=
    p55_exists_aligned_slide xRef hxCont w hw_pos σ hU5_pos' hA5_pos' R_target hRt
  refine ⟨δ, hδ_pos, fun z hz hdist => ?_⟩
  rw [← hinv_perm 5 (by norm_num)] at hdist
  obtain ⟨γ, hγ_cont, hγ5, hγc⟩ := hslide z hz hdist
  refine ⟨γ, hγ_cont, hγ5, fun c hc => ?_⟩
  have hmem := hγc c hc
  rw [hinv_perm c (by linarith [hc.1])] at hmem
  exact hmem

private lemma p55_dist_permInv4_le (π : Equiv.Perm (Fin 4)) (W₁ W₂ : Fin 6 → ℂ) :
    dist (permInv4 π W₁) (permInv4 π W₂) ≤ dist W₁ W₂ := by
  rw [dist_pi_le_iff dist_nonneg]
  intro k
  exact dist_le_pi_dist W₁ W₂ (permPairIdx4 π k)

lemma p55_dist_permInv4_eq (π : Equiv.Perm (Fin 4)) (W₁ W₂ : Fin 6 → ℂ) :
    dist (permInv4 π W₁) (permInv4 π W₂) = dist W₁ W₂ := by
  refine le_antisymm (p55_dist_permInv4_le π W₁ W₂) ?_
  have h1 := p55_dist_permInv4_le π⁻¹ (permInv4 π W₁) (permInv4 π W₂)
  rwa [permInv4_inv_cancel, permInv4_inv_cancel] at h1

private lemma p55_symOppNeg4_perm_eq {π₁ π₂ : Equiv.Perm (Fin 4)}
    (h : ∀ j : Fin 6, (permPairIdx4 π₁ j = 3 ∨ permPairIdx4 π₁ j = 4) ↔
      (permPairIdx4 π₂ j = 3 ∨ permPairIdx4 π₂ j = 4)) (c : ℝ) :
    permInv4 π₁ (symOppNeg4 c) = permInv4 π₂ (symOppNeg4 c) := by
  ext j
  have hv : ∀ i : Fin 6, symOppNeg4 c i = if i = 3 ∨ i = 4 then -(c : ℂ) else -1 := by
    intro i; fin_cases i <;> simp [symOppNeg4]
  simp only [permInv4, hv, h j]

private lemma p55_symOppNeg4_five_apply (i : Fin 6) :
    symOppNeg4 5 i = if i = 3 ∨ i = 4 then (-5 : ℂ) else -1 := by
  fin_cases i <;> simp [symOppNeg4]

private lemma p55_slideA (R_target : ℝ) (hRt : 0 < R_target) :
    ∃ δ > 0, ∀ z ∈ forward_tube_n 4,
      dist (invariantMap4 z) (permInv4 (1 : Equiv.Perm (Fin 4)) (symOppNeg4 5)) < δ →
      ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) ∧
        γ 5 = invariantMap4 z ∧
        ∀ c ∈ Set.Icc (39 / 10 : ℝ) 5,
          γ c ∈ invariantExtendedTube4 ∧
            dist (γ c) (permInv4 (1 : Equiv.Perm (Fin 4)) (symOppNeg4 c)) < R_target := by
  let U5A : Fin 6 → ℂ := ![-1, -1, -1, -5, -5, -1]
  let GA : Fin 3 → Fin 3 → ℝ := ![![-1, -3 / 2, 4], ![-3 / 2, -1, -3 / 2], ![4, -3 / 2, -1]]
  have hσAB0 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 := by decide
  have hUA : permInv4 (1 : Equiv.Perm (Fin 4)) (symOppNeg4 5) = U5A := by
    ext j
    have h : permPairIdx4 (1 : Equiv.Perm (Fin 4)) j = ![0, 1, 2, 3, 4, 5] j := by
      fin_cases j <;> decide
    rw [permInv4, h, p55_symOppNeg4_five_apply]
    fin_cases j <;> simp [U5A]
  have hGA : ∀ j k : Fin 3,
      (gramMatrixOfInv4 (permInv4 (1 : Equiv.Perm (Fin 4)) (symOppNeg4 5)) j k).re = GA j k :=
    fun j k => by
      rw [hUA]
      rcases p55_fin3_cases j with rfl | rfl | rfl <;>
        rcases p55_fin3_cases k with rfl | rfl | rfl <;>
        simp [gramMatrixOfInv4, GA, U5A]
      all_goals norm_num
  exact p55_exists_aligned_slide_of_perm (1 : Equiv.Perm (Fin 4)) ![2, 1, 2]
    (fun j => by fin_cases j <;> norm_num) (Equiv.swap 1 2) GA hGA (uSq := 11) (hA := 9 / 2)
    (by simp [Fin.sum_univ_three, GA]; norm_num)
    (by rw [hσAB0]; simp [Fin.sum_univ_three, GA]; norm_num)
    (by norm_num) (by rw [hσAB0]; simp [GA]; norm_num) R_target hRt

private lemma p55_slideB (R_target : ℝ) (hRt : 0 < R_target) :
    ∃ δ > 0, ∀ z ∈ forward_tube_n 4,
      dist (invariantMap4 z)
        (permInv4 (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (symOppNeg4 5)) < δ →
      ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) ∧
        γ 5 = invariantMap4 z ∧
        ∀ c ∈ Set.Icc (39 / 10 : ℝ) 5,
          γ c ∈ invariantExtendedTube4 ∧
            dist (γ c)
              (permInv4 (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (symOppNeg4 c)) < R_target := by
  let U5B : Fin 6 → ℂ := ![-5, -1, -5, -1, -1, -1]
  let GB : Fin 3 → Fin 3 → ℝ := ![![-5, 5 / 2, 0], ![5 / 2, -1, 5 / 2], ![0, 5 / 2, -5]]
  have hσAB0 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 := by decide
  have hUB : permInv4 (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (symOppNeg4 5) = U5B := by
    ext j
    have h : permPairIdx4 (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) j = ![3, 1, 4, 0, 2, 5] j := by
      fin_cases j <;> decide
    rw [permInv4, h, p55_symOppNeg4_five_apply]
    fin_cases j <;> simp [U5B]
  have hGB : ∀ j k : Fin 3,
      (gramMatrixOfInv4 (permInv4 (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) (symOppNeg4 5)) j k).re =
        GB j k := fun j k => by
    rw [hUB]
    rcases p55_fin3_cases j with rfl | rfl | rfl <;>
      rcases p55_fin3_cases k with rfl | rfl | rfl <;>
      · simp [gramMatrixOfInv4, GB, U5B]
  exact p55_exists_aligned_slide_of_perm (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) ![1, 2, 1]
    (fun j => by fin_cases j <;> norm_num) (Equiv.swap 1 2) GB hGB (uSq := 6) (hA := 0)
    (by simp [Fin.sum_univ_three, GB]; norm_num)
    (by rw [hσAB0]; simp [Fin.sum_univ_three, GB]; norm_num)
    (by norm_num) (by rw [hσAB0]; simp [GB]) R_target hRt

private lemma p55_slideC (R_target : ℝ) (hRt : 0 < R_target) :
    ∃ δ > 0, ∀ z ∈ forward_tube_n 4,
      dist (invariantMap4 z)
        (permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 5)) < δ →
      ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) ∧
        γ 5 = invariantMap4 z ∧
        ∀ c ∈ Set.Icc (39 / 10 : ℝ) 5,
          γ c ∈ invariantExtendedTube4 ∧
            dist (γ c)
              (permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 c)) < R_target := by
  let U5C : Fin 6 → ℂ := ![-1, -5, -1, -1, -1, -5]
  let GC : Fin 3 → Fin 3 → ℝ := ![![-1, 5 / 2, -4], ![5 / 2, -5, 5 / 2], ![-4, 5 / 2, -1]]
  have hUC : permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 5) = U5C := by
    ext j
    have h : permPairIdx4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) j = ![0, 3, 2, 1, 5, 4] j := by
      fin_cases j <;> decide
    rw [permInv4, h, p55_symOppNeg4_five_apply]
    fin_cases j <;> simp [U5C]
  have hGC : ∀ j k : Fin 3,
      (gramMatrixOfInv4 (permInv4 (Equiv.swap 0 1 : Equiv.Perm (Fin 4)) (symOppNeg4 5)) j k).re =
        GC j k := fun j k => by
    rw [hUC]
    rcases p55_fin3_cases j with rfl | rfl | rfl <;>
      rcases p55_fin3_cases k with rfl | rfl | rfl <;>
      simp [gramMatrixOfInv4, GC, U5C]
    all_goals norm_num
  have hσC0 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 1 := by decide
  exact p55_exists_aligned_slide_of_perm (Equiv.swap 0 1 : Equiv.Perm (Fin 4))
    ![1, 13, 25]
    (fun j => by fin_cases j <;> norm_num) (Equiv.swap 0 1 * Equiv.swap 1 2) GC hGC
    (uSq := 19) (hA := 0)
    (by simp [Fin.sum_univ_three, GC]; norm_num)
    (by rw [hσC0]; simp [Fin.sum_univ_three, GC]; norm_num)
    (by norm_num) (by rw [hσC0]; simp [GC]) R_target hRt

lemma p55_exists_twelve_branch_slide (R_target : ℝ) (hRt : 0 < R_target) :
    ∃ r_slide : ℝ, 0 < r_slide ∧
      ∀ W ∈ Metric.ball (w5Phase4 0) r_slide ∩ invariantPermutedTube4,
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) ∧
          γ 5 = W ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) 5,
            γ c ∈ invariantPermutedTube4 ∧ dist (γ c) (symOppNeg4 c) < R_target := by
  obtain ⟨δA, hδA_pos, hfnA⟩ := p55_slideA R_target hRt
  obtain ⟨δB, hδB_pos, hfnB⟩ := p55_slideB R_target hRt
  obtain ⟨δC, hδC_pos, hfnC⟩ := p55_slideC R_target hRt
  let r_slide : ℝ := min δA (min δB δC)
  have hr_pos : 0 < r_slide := lt_min hδA_pos (lt_min hδB_pos hδC_pos)
  refine ⟨r_slide, hr_pos, fun W ⟨hW_ball, hW_pt⟩ => ?_⟩
  rw [← symOppNeg4_five_eq_w5Phase4_zero] at hW_ball
  rw [invariantPermutedTube4_eq_union_twelve_branches] at hW_pt
  rcases Set.mem_iUnion.mp hW_pt with ⟨k, hk⟩
  have hrun : ∀ (π₀ : Equiv.Perm (Fin 4)) (δ₀ : ℝ)
      (hfn : ∀ z ∈ forward_tube_n 4, dist (invariantMap4 z) (permInv4 π₀ (symOppNeg4 5)) < δ₀ →
        ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) ∧
          γ 5 = invariantMap4 z ∧
          ∀ c ∈ Set.Icc (39 / 10 : ℝ) 5,
            γ c ∈ invariantExtendedTube4 ∧ dist (γ c) (permInv4 π₀ (symOppNeg4 c)) < R_target),
      r_slide ≤ δ₀ →
      (∀ c : ℝ, permInv4 (permChainFour k) (symOppNeg4 c) = permInv4 π₀ (symOppNeg4 c)) →
      ∃ γ : ℝ → Fin 6 → ℂ, ContinuousOn γ (Set.Icc (39 / 10 : ℝ) 5) ∧ γ 5 = W ∧
        ∀ c ∈ Set.Icc (39 / 10 : ℝ) 5,
          γ c ∈ invariantPermutedTube4 ∧ dist (γ c) (symOppNeg4 c) < R_target := by
    intro π₀ δ₀ hfn hle hperm_eq
    have hk_et : permInv4 (permChainFour k) W ∈ invariantExtendedTube4 := hk
    rw [invariantExtendedTube4_eq_image_forward_tube] at hk_et
    rcases hk_et with ⟨z, hz_ft, hz_eq⟩
    have hdist_z : dist (invariantMap4 z) (permInv4 π₀ (symOppNeg4 5)) < δ₀ := by
      rw [hz_eq, ← hperm_eq 5, p55_dist_permInv4_eq]
      exact (Metric.mem_ball.mp hW_ball).trans_le hle
    obtain ⟨γ₀, hγ₀_cont, hγ₀_5, hγ₀_c⟩ := hfn z hz_ft hdist_z
    let γ : ℝ → Fin 6 → ℂ := fun c => permInv4 (permChainFour k)⁻¹ (γ₀ c)
    refine ⟨γ, (continuous_permInv4 _).continuousOn.comp hγ₀_cont (Set.mapsTo_univ _ _), ?_,
      fun c hc => ?_⟩
    · dsimp [γ]; rw [hγ₀_5, hz_eq, permInv4_inv_cancel]
    · obtain ⟨h_et, h_dist⟩ := hγ₀_c c hc
      refine ⟨?_, ?_⟩
      · rw [invariantPermutedTube4_eq_union_twelve_branches]
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        change permInv4 (permChainFour k) (permInv4 (permChainFour k)⁻¹ (γ₀ c)) ∈
          invariantExtendedTube4
        rwa [permInv4_cancel_inv]
      · dsimp [γ]
        rw [← permInv4_inv_cancel (permChainFour k) (symOppNeg4 c), p55_dist_permInv4_eq,
          hperm_eq c]
        exact h_dist
  rcases p55_fin12_cases k with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact hrun 1 δA hfnA (min_le_left _ _) (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun (Equiv.swap 1 2) δB hfnB ((min_le_right _ _).trans (min_le_left _ _))
      (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun (Equiv.swap 0 1) δC hfnC ((min_le_right _ _).trans (min_le_right _ _))
      (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun (Equiv.swap 0 1) δC hfnC ((min_le_right _ _).trans (min_le_right _ _))
      (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun (Equiv.swap 1 2) δB hfnB ((min_le_right _ _).trans (min_le_left _ _))
      (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun 1 δA hfnA (min_le_left _ _) (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun (Equiv.swap 0 1) δC hfnC ((min_le_right _ _).trans (min_le_right _ _))
      (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun (Equiv.swap 0 1) δC hfnC ((min_le_right _ _).trans (min_le_right _ _))
      (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun 1 δA hfnA (min_le_left _ _) (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun (Equiv.swap 1 2) δB hfnB ((min_le_right _ _).trans (min_le_left _ _))
      (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun (Equiv.swap 1 2) δB hfnB ((min_le_right _ _).trans (min_le_left _ _))
      (p55_symOppNeg4_perm_eq (by decide))
  · exact hrun 1 δA hfnA (min_le_left _ _) (p55_symOppNeg4_perm_eq (by decide))

theorem exists_fourPoint_holomorphicExtension_through_w5Phase4_zero :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω ∧
      IsAnalyticExtensionDomainC invariantPermutedTube4 Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      w5Phase4 0 ∈ Ω ∧
      w5Phase4 0 ∈
        (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4 := by
  obtain ⟨ε₀, ε, δ, R_tube, R_int, _, _, _, _, _, _, _, hRint_pos, hR_le, hballs_good,
    hBint_sub, hExt_fn⟩ := p55_exists_sectionR_package
  obtain ⟨r_slide, hr_slide_pos, hslide⟩ := p55_exists_twelve_branch_slide R_int hRint_pos
  let r_small : ℝ := min r_slide R_int
  have hr_small_pos : 0 < r_small := lt_min hr_slide_pos hRint_pos
  let B₅ : Set (Fin 6 → ℂ) := Metric.ball (w5Phase4 0) r_small
  let Ω : Set (Fin 6 → ℂ) := invariantPermutedTube4 ∪ B₅
  have hΩ_open : IsOpen Ω := isOpen_invariantPermutedTube4.union Metric.isOpen_ball
  have hΩ_cut : Ω ⊆ invariantCutDomain4 := by
    intro W hW
    rcases hW with hW_pt | hW_B5
    · exact invariantPermutedTube4_subset_invariantCutDomain4 hW_pt
    · have hW5 : W ∈ Metric.ball (symOppNeg4 5) R_tube := by
        rw [Metric.mem_ball, symOppNeg4_five_eq_w5Phase4_zero]
        exact (Metric.mem_ball.mp hW_B5).trans_le ((min_le_right _ _).trans hR_le)
      exact (hballs_good 5 ⟨by norm_num, le_rfl⟩ W hW5).2.2
  have h_ov : (invariantPermutedTube4 ∩ B₅).Nonempty := by
    have hcl0 : w5Phase4 0 ∈ closure (invariantExtendedTubeBranch4 0) :=
      Set.mem_iInter.mp w5Phase4_zero_mem_common_boundary.1 0
    have hbr0_sub : invariantExtendedTubeBranch4 0 ⊆ invariantPermutedTube4 := by
      rw [invariantPermutedTube4_eq_union_twelve_branches]
      exact Set.subset_iUnion _ 0
    have hcl : w5Phase4 0 ∈ closure invariantPermutedTube4 := closure_mono hbr0_sub hcl0
    obtain ⟨W₀, hW₀_pt, hW₀_ball⟩ := Metric.mem_closure_iff.mp hcl r_small hr_small_pos
    exact ⟨W₀, hW₀_pt, Metric.mem_ball.mpr (by rwa [dist_comm])⟩
  have hΩ_conn : IsConnected Ω :=
    IsConnected.union h_ov isConnected_invariantPermutedTube4
      ((convex_ball (w5Phase4 0) r_small).isConnected (Metric.nonempty_ball.mpr hr_small_pos))
  have hΩ_hol : IsHolomorphicExtensionDomainC invariantPermutedTube4 Ω := by
    classical
    refine ⟨hΩ_open, hΩ_conn, Set.subset_union_left, fun f hf => ?_⟩
    obtain ⟨g, hg_diff, hg_eq_int⟩ := hExt_fn hf
    let C : Set (Fin 6 → ℝ) :=
      convexHull ℝ (p55_box6 ε₀ 1 1 1 δ 1 ∪ p55_box6 ε₀ 1 1 δ 1 1)
    let U_seg : Set (Fin 6 → ℂ) :=
      ⋃ c ∈ Set.Icc (39 / 10 : ℝ) 5, Metric.ball (symOppNeg4 c) R_int
    have hUseg_open : IsOpen U_seg := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hUseg_good : ∀ V ∈ U_seg, V ∈ p55_Uphi ε ∧ p55_phiInv4 ε V ∈ TubeDomain C := by
      intro V hV
      rcases Set.mem_iUnion₂.mp hV with ⟨c, hc, hVc⟩
      have hVc_tube : V ∈ Metric.ball (symOppNeg4 c) R_tube :=
        Metric.mem_ball.mpr ((Metric.mem_ball.mp hVc).trans_le hR_le)
      exact ⟨(hballs_good c hc V hVc_tube).1, (hballs_good c hc V hVc_tube).2.1⟩
    have hGloc_diff : DifferentiableOn ℂ (g ∘ p55_phiInv4 ε) U_seg :=
      hg_diff.comp ((p55_differentiableOn_phiInv4 ε).mono fun V hV => (hUseg_good V hV).1)
        fun V hV => (hUseg_good V hV).2
    let B_start : Set (Fin 6 → ℂ) := Metric.ball (symOppNeg4 (39 / 10)) R_int
    let O : Set (Fin 6 → ℂ) := U_seg ∩ invariantPermutedTube4
    have hO_open : IsOpen O := hUseg_open.inter isOpen_invariantPermutedTube4
    have hBstart_sub_O : B_start ⊆ O := by
      intro V hV
      refine ⟨Set.mem_iUnion₂.mpr ⟨39 / 10, ⟨le_rfl, by norm_num⟩, hV⟩, hBint_sub hV⟩
    have hB5_sub_Useg : B₅ ⊆ U_seg := by
      intro V hV
      refine Set.mem_iUnion₂.mpr ⟨5, ⟨by norm_num, le_rfl⟩, ?_⟩
      rw [Metric.mem_ball, symOppNeg4_five_eq_w5Phase4_zero]
      exact (Metric.mem_ball.mp hV).trans_le (min_le_right _ _)
    have h_agree : ∀ W ∈ B₅ ∩ invariantPermutedTube4, (g ∘ p55_phiInv4 ε) W = f W := by
      rintro W ⟨hW_B5, hW_pt⟩
      have hW_slide : W ∈ Metric.ball (w5Phase4 0) r_slide ∩ invariantPermutedTube4 :=
        ⟨Metric.ball_subset_ball (min_le_left _ _) hW_B5, hW_pt⟩
      obtain ⟨γ, hγ_cont, hγ_5, hγ_c⟩ := hslide W hW_slide
      let K : Set (Fin 6 → ℂ) := connectedComponentIn O (γ (39 / 10))
      have hK_open : IsOpen K := by
        rw [Metric.isOpen_iff]
        intro V hV
        obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
          Metric.isOpen_iff.mp hO_open V (connectedComponentIn_subset O _ hV)
        refine ⟨ρ, hρ_pos, ?_⟩
        have hV_sub : Metric.ball V ρ ⊆ connectedComponentIn O V :=
          (convex_ball V ρ).isPreconnected.subset_connectedComponentIn
            (Metric.mem_ball_self hρ_pos) hρ_sub
        rw [← connectedComponentIn_eq hV] at hV_sub
        exact hV_sub
      have hP_sub_O : γ '' Set.Icc (39 / 10 : ℝ) 5 ⊆ O := by
        rintro _ ⟨c, hc, rfl⟩
        obtain ⟨h_pt, h_dist⟩ := hγ_c c hc
        exact ⟨Set.mem_iUnion₂.mpr ⟨c, hc, Metric.mem_ball.mpr h_dist⟩, h_pt⟩
      have hγ39_Bstart : γ (39 / 10) ∈ B_start :=
        Metric.mem_ball.mpr (hγ_c (39 / 10) ⟨le_rfl, by norm_num⟩).2
      have hBstart_sub_K : B_start ⊆ K :=
        (convex_ball (symOppNeg4 (39 / 10)) R_int).isPreconnected.subset_connectedComponentIn
          hγ39_Bstart hBstart_sub_O
      have hW_mem_K : W ∈ K := by
        have hImg_sub : γ '' Set.Icc (39 / 10 : ℝ) 5 ⊆ K :=
          (isPreconnected_Icc.image γ hγ_cont).subset_connectedComponentIn
            ⟨39 / 10, ⟨le_rfl, by norm_num⟩, rfl⟩ hP_sub_O
        exact hImg_sub ⟨5, ⟨by norm_num, le_rfl⟩, hγ_5⟩
      have hK_sub_O : K ⊆ O := connectedComponentIn_subset O _
      have h_diff_diff : DifferentiableOn ℂ (fun V => (g ∘ p55_phiInv4 ε) V - f V) K :=
        (hGloc_diff.mono (hK_sub_O.trans Set.inter_subset_left)).sub
          (hf.mono (hK_sub_O.trans Set.inter_subset_right))
      have h_zero_K := differentiableOnC_eqOn_zero_of_isPreconnected hK_open
        (isPreconnected_connectedComponentIn : IsPreconnected K) h_diff_diff Metric.isOpen_ball
        hBstart_sub_K ⟨symOppNeg4 (39 / 10), Metric.mem_ball_self hRint_pos⟩
        fun V hV => sub_eq_zero.mpr (hg_eq_int hV)
      exact sub_eq_zero.mp (h_zero_K hW_mem_K)
    let G : (Fin 6 → ℂ) → ℂ := fun W =>
      if W ∈ invariantPermutedTube4 then f W else (g ∘ p55_phiInv4 ε) W
    refine ⟨G, fun W hW => ?_, fun W hW => by dsimp only [G]; exact ite_eq_left hW⟩
    rcases hW with hW_pt | hW_B5
    · have h_ev : G =ᶠ[nhds W] f :=
        Filter.eventually_of_mem (isOpen_invariantPermutedTube4.mem_nhds hW_pt)
          fun V hV => by dsimp only [G]; exact ite_eq_left hV
      exact ((hf.differentiableAt (isOpen_invariantPermutedTube4.mem_nhds
        hW_pt)).congr_of_eventuallyEq h_ev).differentiableWithinAt
    · have h_eq_B5 : ∀ V ∈ B₅, G V = (g ∘ p55_phiInv4 ε) V := by
        intro V hV_B5
        by_cases hV_pt : V ∈ invariantPermutedTube4
        · dsimp only [G]; rw [ite_eq_left hV_pt]; exact (h_agree V ⟨hV_B5, hV_pt⟩).symm
        · dsimp only [G]; exact ite_eq_right hV_pt
      have h_ev : G =ᶠ[nhds W] (g ∘ p55_phiInv4 ε) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hW_B5) h_eq_B5
      have hG_at := hGloc_diff.differentiableAt (hUseg_open.mem_nhds (hB5_sub_Useg hW_B5))
      exact (hG_at.congr_of_eventuallyEq h_ev).differentiableWithinAt
  have hΩ_an : IsAnalyticExtensionDomainC invariantPermutedTube4 Ω :=
    (isAnalyticExtensionDomainC_iff_isHolomorphicExtensionDomainC
      isOpen_invariantPermutedTube4).mpr hΩ_hol
  exact ⟨Ω, hΩ_hol, hΩ_an, hΩ_cut, Or.inr (Metric.mem_ball_self hr_small_pos),
    w5Phase4_zero_mem_common_boundary⟩

theorem exists_fourPoint_wightman_extension_through_w5Phase4_zero :
    ∃ Ω : Set (Fin 6 → ℂ),
      IsOpen Ω ∧
      IsConnected Ω ∧
      invariantPermutedTube4 ⊆ Ω ∧
      Ω ⊆ invariantCutDomain4 ∧
      w5Phase4 0 ∈ Ω ∧
      w5Phase4 0 ∈
        (⋂ k : Fin 12, closure (invariantExtendedTubeBranch4 k)) \ invariantPermutedTube4 ∧
      (∃ z₀ : Fin 4 → Fin 4 → ℂ,
        (∀ i μ, (z₀ i μ).im = 0) ∧
        (∀ i j : Fin 4, i ≠ j →
          (complexMinkowskiSq (z₀ i - z₀ j)).im = 0 ∧
          (complexMinkowskiSq (z₀ i - z₀ j)).re < 0) ∧
        invariantMap4 z₀ = w5Phase4 0 ∧
        z₀ ∈ invariantMap4 ⁻¹' Ω ∧
        z₀ ∈ closure (permutedExtendedTube 4) ∧
        z₀ ∉ permutedExtendedTube 4) ∧
      ∀ (W : WightmanFamily Unit) {η : ℂ}, η = 1 ∨ η = -1 →
        ∀ (E : TubeExtension W), TubeCovariant trivialRep E → TubeTranslationInvariant E →
          ExtendedTubePermLocalityAt 4 η (spinor_H_ext trivialRep W E) →
          ∃ F : (Fin 4 → Fin 4 → ℂ) → ℂ,
            DifferentiableOn ℂ F (invariantMap4 ⁻¹' Ω) ∧
            IsComplexPoincareInvariantOn 4 (invariantMap4 ⁻¹' Ω) F ∧
            Set.EqOn F (wightmanPermutedTubeExt trivialRep W η E 4 default)
              (permutedExtendedTube 4) := by
  obtain ⟨Ω, hΩ_hol, _, hΩ_cut, hw5_mem, hw5_bd⟩ :=
    exists_fourPoint_holomorphicExtension_through_w5Phase4_zero
  let z₀ : Fin 4 → Fin 4 → ℂ := p55_coeRealCfg (p55_xSaddleR 5)
  have hz0_im : ∀ i μ, (z₀ i μ).im = 0 := fun i μ => Complex.ofReal_im _
  have hz0_inv : invariantMap4 z₀ = w5Phase4 0 :=
    (p55_invariantMap4_xSaddleR (by norm_num)).trans symOppNeg4_five_eq_w5Phase4_zero
  have hinv_vals : ∀ k : Fin 6, (invariantMap4 z₀ k).im = 0 ∧ (invariantMap4 z₀ k).re < 0 :=
    fun k => by
      rw [hz0_inv, ← symOppNeg4_five_eq_w5Phase4_zero]
      rcases p55_fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [symOppNeg4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Complex.neg_im, Complex.ofReal_im, Complex.one_im, Complex.neg_re, Complex.ofReal_re,
          Complex.one_re, neg_zero]
        norm_num
  have hz0_sp_lt : ∀ {i j : Fin 4}, i < j →
      (complexMinkowskiSq (z₀ i - z₀ j)).im = 0 ∧
      (complexMinkowskiSq (z₀ i - z₀ j)).re < 0 := by
    intro i j hij
    rcases p55_fin4_cases i with rfl | rfl | rfl | rfl <;>
      rcases p55_fin4_cases j with rfl | rfl | rfl | rfl
    · exact False.elim (by omega)
    · exact hinv_vals 0
    · exact hinv_vals 3
    · exact hinv_vals 5
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact hinv_vals 1
    · exact hinv_vals 4
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact hinv_vals 2
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
    · exact False.elim (by omega)
  have hz0_sp : ∀ i j : Fin 4, i ≠ j →
      (complexMinkowskiSq (z₀ i - z₀ j)).im = 0 ∧
      (complexMinkowskiSq (z₀ i - z₀ j)).re < 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hz0_sp_lt h
    · have hneg : z₀ i - z₀ j = -(z₀ j - z₀ i) := (neg_sub _ _).symm
      rw [hneg, complexMinkowskiSq_neg]
      exact hz0_sp_lt h
  have hz0_pre : z₀ ∈ invariantMap4 ⁻¹' Ω := by
    change invariantMap4 z₀ ∈ Ω
    rwa [hz0_inv]
  have hz0_not_pet : z₀ ∉ permutedExtendedTube 4 := by
    rw [mem_permutedExtendedTube_four_iff_invariantMap4, hz0_inv]
    exact hw5_bd.2
  have hz0_clos : z₀ ∈ closure (permutedExtendedTube 4) := by
    let seq : ℕ → Fin 4 → Fin 4 → ℂ := fun n i μ =>
      if μ = 0 then
        z₀ i 0 - Complex.I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) *
          (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ)
      else z₀ i μ
    have hft : ∀ n : ℕ, seq n ∈ forward_tube_n 4 := by
      intro n j hj
      let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let d : Fin 4 → ℂ := seq n j - seq n ⟨j.val + 1, hj⟩
      have him0 : -(d 0).im = ε := by
        change -(seq n j 0 - seq n ⟨j.val + 1, hj⟩ 0).im = ε
        have h1 : seq n j 0 = z₀ j 0 -
            Complex.I * (ε : ℂ) * (((3 : ℝ) - (j.val : ℝ) : ℝ) : ℂ) := rfl
        have h2 : seq n ⟨j.val + 1, hj⟩ 0 = z₀ ⟨j.val + 1, hj⟩ 0 -
            Complex.I * (ε : ℂ) *
              (((3 : ℝ) - ((⟨j.val + 1, hj⟩ : Fin 4).val : ℝ) : ℝ) : ℂ) := rfl
        rw [h1, h2]
        have hx1 : (z₀ j 0).im = 0 := hz0_im j 0
        have hx2 : (z₀ ⟨j.val + 1, hj⟩ 0).im = 0 := hz0_im ⟨j.val + 1, hj⟩ 0
        simp only [Nat.cast_add, Nat.cast_one, Complex.sub_im, Complex.sub_re,
          Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_sub,
          Complex.ofReal_re, Complex.ofReal_im, hx1, hx2]
        ring
      have him1 : -(d 1).im = 0 := by
        change -(z₀ j 1 - z₀ ⟨j.val + 1, hj⟩ 1).im = 0
        simp [hz0_im]
      have him2 : -(d 2).im = 0 := by
        change -(z₀ j 2 - z₀ ⟨j.val + 1, hj⟩ 2).im = 0
        simp [hz0_im]
      have him3 : -(d 3).im = 0 := by
        change -(z₀ j 3 - z₀ ⟨j.val + 1, hj⟩ 3).im = 0
        simp [hz0_im]
      refine ⟨?_, ?_⟩
      · change 0 < -(d 0).im
        rw [him0]
        exact hε
      · rw [minkowskiInner_explicit]
        change (-(d 0).im) * (-(d 0).im) - (-(d 1).im) * (-(d 1).im) -
            (-(d 2).im) * (-(d 2).im) - (-(d 3).im) * (-(d 3).im) > 0
        rw [him0, him1, him2, him3]
        nlinarith [sq_pos_of_pos hε]
    have hmem : ∀ n : ℕ, seq n ∈ permutedExtendedTube 4 := fun n =>
      extended_tube_subset_permutedExtendedTube 4 (forward_tube_subset_extended_tube_n 4 (hft n))
    have htend : Filter.Tendsto seq Filter.atTop (𝓝 z₀) := by
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro μ
      rcases p55_fin4_cases μ with rfl | rfl | rfl | rfl
      · have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h0 : Filter.Tendsto (fun n : ℕ => z₀ i 0 -
            Complex.I * (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) *
              (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ)) Filter.atTop
            (𝓝 (z₀ i 0 - Complex.I * ((0 : ℝ) : ℂ) * (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ))) :=
          tendsto_const_nhds.sub ((tendsto_const_nhds.mul
            (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv)).mul tendsto_const_nhds)
        have hlim : z₀ i 0 -
            Complex.I * ((0 : ℝ) : ℂ) * (((3 : ℝ) - (i.val : ℝ) : ℝ) : ℂ) = z₀ i 0 := by
          simp
        simpa [seq, hlim] using h0
      · simp [seq]
      · simp [seq]
      · simp [seq]
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)
  refine ⟨Ω, hΩ_hol.1, hΩ_hol.2.1, hΩ_hol.2.2.1, hΩ_cut, hw5_mem, hw5_bd,
    ⟨z₀, hz0_im, hz0_sp, hz0_inv, hz0_pre, hz0_clos, hz0_not_pet⟩, ?_⟩
  intro W η hη E h_cov h_tr hperm
  have hd := wightmanInvExt4_descent W hη E h_cov h_tr hperm
  obtain ⟨G, hG_diff, hG_eq⟩ := hΩ_hol.2.2.2 (wightmanInvExt4 W η E) hd.1.differentiableOn
  exact (wightman_fourPoint_invariant_extension_iff W hη E h_cov h_tr hperm hΩ_hol.1
    hΩ_hol.2.2.1 hΩ_cut).mp ⟨G, hG_diff, hG_eq⟩


end

end QFT
