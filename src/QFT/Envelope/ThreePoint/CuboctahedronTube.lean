import QFT.Envelope.Core.Basic
import QFT.Envelope.ThreePoint.Kontinuitat
import QFT.Envelope.ThreePoint.KW58Outer

open scoped Topology BigOperators
open Filter

namespace QFT

noncomputable section

def ballXBase3 : Set (Fin 3 → ℝ) :=
  { θ | (∀ k : Fin 3, |θ k| < Real.pi) ∧ |θ 0| + |θ 1| + |θ 2| < 2 * Real.pi }

def m5D1Domain3 : Set (Fin 3 → ℂ) :=
  globalInvExtDomain3 ∪ invExpMap3 '' TubeDomain ballXBase3

private lemma m5_convex_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
  · have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have hc : a * c + b * c = c := by linear_combination c * hab
    linarith

theorem isOpen_ballXBase3 : IsOpen ballXBase3 := by
  have h1 : IsOpen { θ : Fin 3 → ℝ | ∀ k : Fin 3, |θ k| < Real.pi } := by
    have heq : { θ : Fin 3 → ℝ | ∀ k : Fin 3, |θ k| < Real.pi } =
        ⋂ k : Fin 3, { θ : Fin 3 → ℝ | |θ k| < Real.pi } := by ext; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_Iio.preimage (continuous_abs.comp (continuous_apply k))
  have h2 : IsOpen { θ : Fin 3 → ℝ | |θ 0| + |θ 1| + |θ 2| < 2 * Real.pi } :=
    isOpen_Iio.preimage
      (((continuous_abs.comp (continuous_apply 0)).add
        (continuous_abs.comp (continuous_apply 1))).add
        (continuous_abs.comp (continuous_apply 2)))
  exact h1.inter h2

theorem convex_ballXBase3 : Convex ℝ ballXBase3 := by
  intro θ₁ h₁ θ₂ h₂ a b ha hb hab
  refine ⟨fun k => ?_, ?_⟩
  · have htri : |(a • θ₁ + b • θ₂) k| ≤ a * |θ₁ k| + b * |θ₂ k| := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * θ₁ k + b * θ₂ k| ≤ |a * θ₁ k| + |b * θ₂ k| := abs_add_le _ _
        _ = a * |θ₁ k| + b * |θ₂ k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact htri.trans_lt (m5_convex_lt ha hb hab (h₁.1 k) (h₂.1 k))
  · have h_le : ∀ k : Fin 3, |(a • θ₁ + b • θ₂) k| ≤ a * |θ₁ k| + b * |θ₂ k| := fun k => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |a * θ₁ k + b * θ₂ k| ≤ |a * θ₁ k| + |b * θ₂ k| := abs_add_le _ _
        _ = a * |θ₁ k| + b * |θ₂ k| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hsum : |(a • θ₁ + b • θ₂) 0| + |(a • θ₁ + b • θ₂) 1| + |(a • θ₁ + b • θ₂) 2| ≤
        a * (|θ₁ 0| + |θ₁ 1| + |θ₁ 2|) + b * (|θ₂ 0| + |θ₂ 1| + |θ₂ 2|) := by
      linarith [h_le 0, h_le 1, h_le 2]
    exact hsum.trans_lt (m5_convex_lt ha hb hab h₁.2 h₂.2)

theorem ballXBase3_subset_logStripBase3 : ballXBase3 ⊆ logStripBase3 :=
  fun _ hθ => hθ.1

theorem bochnerLogBase3_subset_ballXBase3 : bochnerLogBase3 ⊆ ballXBase3 := by
  intro θ hθ
  refine ⟨hθ.1, ?_⟩
  have hsum := abs_lt.mp hθ.2.2
  rcases le_total 0 (θ 0) with h0 | h0 <;>
    rcases le_total 0 (θ 1) with h1 | h1 <;>
    rcases le_total 0 (θ 2) with h2 | h2
  · rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2]
    exact hsum.2
  · rw [abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonpos h2]
    linarith [(abs_lt.mp (hθ.2.1 0 2)).2, (abs_lt.mp (hθ.1 1)).2]
  · rw [abs_of_nonneg h0, abs_of_nonpos h1, abs_of_nonneg h2]
    linarith [(abs_lt.mp (hθ.2.1 0 1)).2, (abs_lt.mp (hθ.1 2)).2]
  · rw [abs_of_nonneg h0, abs_of_nonpos h1, abs_of_nonpos h2]
    linarith [(abs_lt.mp (hθ.2.1 0 1)).2, (abs_lt.mp (hθ.1 2)).1]
  · rw [abs_of_nonpos h0, abs_of_nonneg h1, abs_of_nonneg h2]
    linarith [(abs_lt.mp (hθ.2.1 1 0)).2, (abs_lt.mp (hθ.1 2)).2]
  · rw [abs_of_nonpos h0, abs_of_nonneg h1, abs_of_nonpos h2]
    linarith [(abs_lt.mp (hθ.2.1 1 0)).2, (abs_lt.mp (hθ.1 2)).1]
  · rw [abs_of_nonpos h0, abs_of_nonpos h1, abs_of_nonneg h2]
    linarith [(abs_lt.mp (hθ.2.1 2 0)).2, (abs_lt.mp (hθ.1 1)).1]
  · rw [abs_of_nonpos h0, abs_of_nonpos h1, abs_of_nonpos h2]
    linarith [hsum.1]

private lemma ballXBase3_neg {θ : Fin 3 → ℝ} (hθ : θ ∈ ballXBase3) : (-θ) ∈ ballXBase3 := by
  refine ⟨fun k => by simpa using hθ.1 k, ?_⟩
  simpa [Pi.neg_apply, abs_neg] using hθ.2

private lemma ballXBase3_comp_perm (σ : Equiv.Perm (Fin 3)) {θ : Fin 3 → ℝ}
    (hθ : θ ∈ ballXBase3) : (fun k => θ (σ k)) ∈ ballXBase3 := by
  refine ⟨fun k => hθ.1 (σ k), ?_⟩
  have h_sum : |θ (σ 0)| + |θ (σ 1)| + |θ (σ 2)| = |θ 0| + |θ 1| + |θ 2| := by
    have hs := Equiv.sum_comp σ (fun k : Fin 3 => |θ k|)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
    simpa [add_assoc] using hs
  change |θ (σ 0)| + |θ (σ 1)| + |θ (σ 2)| < 2 * Real.pi
  rw [h_sum]
  exact hθ.2

private lemma invExpMap3_tubeDomain_eq_cutArg {B : Set (Fin 3 → ℝ)}
    (hB_sub : B ⊆ logStripBase3) :
    invExpMap3 '' TubeDomain B =
      { W ∈ invariantCutDomain3 | (fun k => cutArg (W k)) ∈ B } := by
  ext W
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    have hZ_strip : Z ∈ TubeDomain logStripBase3 := fun k => hB_sub hZ k
    refine ⟨invExpMap3_mem_invariantCutDomain3 hZ_strip, ?_⟩
    have hca : (fun k => cutArg (invExpMap3 Z k)) = fun k => (Z k).im := by
      ext k
      exact cutArg_invExpMap3 hZ_strip k
    rw [hca]
    exact hZ
  · rintro ⟨hW_cut, hW_B⟩
    refine ⟨invLogMap3 W, ?_, invExpMap3_invLogMap3 hW_cut⟩
    change (fun k => (Complex.log (-W k)).im) ∈ B
    have h_im : (fun k => (Complex.log (-W k)).im) = fun k => cutArg (W k) := by
      ext k
      exact Complex.log_im (-W k)
    rw [h_im]
    exact hW_B

private lemma isOpen_invExpMap3_tubeDomain {B : Set (Fin 3 → ℝ)}
    (hB_open : IsOpen B) (hB_sub : B ⊆ logStripBase3) :
    IsOpen (invExpMap3 '' TubeDomain B) := by
  rw [invExpMap3_tubeDomain_eq_cutArg hB_sub, Metric.isOpen_iff]
  rintro W ⟨hW_cut, hW_B⟩
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.isOpen_iff.mp isOpen_invariantCutDomain3 W hW_cut
  obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hB_open (fun k => cutArg (W k)) hW_B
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

def antipodalStrip3 : Set (Fin 3 → ℝ) :=
  { θ | 0 < θ 0 ∧ θ 0 < Real.pi ∧ -Real.pi < θ 1 ∧ θ 1 < 0 ∧
    θ 1 < θ 2 ∧ θ 2 < θ 0 ∧ θ 0 - θ 2 < Real.pi ∧ θ 2 - θ 1 < Real.pi }

def antipodalBox3 (t : ℝ) : Set (Fin 3 → ℝ) :=
  antipodalStrip3 ∩
    { θ | |θ 0 - t| < Real.pi ∧ |θ 1 + t| < Real.pi ∧ |θ 2| < Real.pi }

lemma isOpen_antipodalStrip3 : IsOpen antipodalStrip3 := by
  have h1 : IsOpen { θ : Fin 3 → ℝ | 0 < θ 0 } :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen { θ : Fin 3 → ℝ | θ 0 < Real.pi } :=
    isOpen_lt (continuous_apply 0) continuous_const
  have h3 : IsOpen { θ : Fin 3 → ℝ | -Real.pi < θ 1 } :=
    isOpen_lt continuous_const (continuous_apply 1)
  have h4 : IsOpen { θ : Fin 3 → ℝ | θ 1 < 0 } :=
    isOpen_lt (continuous_apply 1) continuous_const
  have h5 : IsOpen { θ : Fin 3 → ℝ | θ 1 < θ 2 } :=
    isOpen_lt (continuous_apply 1) (continuous_apply 2)
  have h6 : IsOpen { θ : Fin 3 → ℝ | θ 2 < θ 0 } :=
    isOpen_lt (continuous_apply 2) (continuous_apply 0)
  have h7 : IsOpen { θ : Fin 3 → ℝ | θ 0 - θ 2 < Real.pi } :=
    isOpen_Iio.preimage ((continuous_apply 0).sub (continuous_apply 2))
  have h8 : IsOpen { θ : Fin 3 → ℝ | θ 2 - θ 1 < Real.pi } :=
    isOpen_Iio.preimage ((continuous_apply 2).sub (continuous_apply 1))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

lemma convex_antipodalStrip3 : Convex ℝ antipodalStrip3 := fun x hx y hy a b ha hb hab => by
  simp only [antipodalStrip3, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := m5_convex_lt ha hb hab (neg_lt_zero.mpr hx.1) (neg_lt_zero.mpr hy.1)
    linarith
  · exact m5_convex_lt ha hb hab hx.2.1 hy.2.1
  · have h := m5_convex_lt ha hb hab (neg_lt.mp hx.2.2.1) (neg_lt.mp hy.2.2.1)
    linarith
  · exact m5_convex_lt ha hb hab hx.2.2.2.1 hy.2.2.2.1
  · have h := m5_convex_lt ha hb hab (sub_lt_zero.mpr hx.2.2.2.2.1) (sub_lt_zero.mpr hy.2.2.2.2.1)
    linarith
  · have h := m5_convex_lt ha hb hab (sub_lt_zero.mpr hx.2.2.2.2.2.1)
      (sub_lt_zero.mpr hy.2.2.2.2.2.1)
    linarith
  · have heq : (a * x 0 + b * y 0) - (a * x 2 + b * y 2) = a * (x 0 - x 2) + b * (y 0 - y 2) := by
      ring
    rw [heq]
    exact m5_convex_lt ha hb hab hx.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.1
  · have heq : (a * x 2 + b * y 2) - (a * x 1 + b * y 1) = a * (x 2 - x 1) + b * (y 2 - y 1) := by
      ring
    rw [heq]
    exact m5_convex_lt ha hb hab hx.2.2.2.2.2.2.2 hy.2.2.2.2.2.2.2

lemma antipodalStrip3_subset_ballXBase3 : antipodalStrip3 ⊆ ballXBase3 := by
  intro θ hθ
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact abs_lt.mpr ⟨(neg_lt_zero.mpr Real.pi_pos).trans hθ.1, hθ.2.1⟩
    · exact abs_lt.mpr ⟨hθ.2.2.1, hθ.2.2.2.1.trans Real.pi_pos⟩
    · exact abs_lt.mpr ⟨hθ.2.2.1.trans hθ.2.2.2.2.1, hθ.2.2.2.2.2.1.trans hθ.2.1⟩
  · rw [abs_of_pos hθ.1, abs_of_neg hθ.2.2.2.1]
    rcases le_total 0 (θ 2) with h2 | h2
    · rw [abs_of_nonneg h2]
      linarith [hθ.2.1, hθ.2.2.2.2.2.2.2]
    · rw [abs_of_nonpos h2]
      linarith [hθ.2.2.1, hθ.2.2.2.2.2.2.1]

lemma antipodalStrip3_subset_logStripBase3 : antipodalStrip3 ⊆ logStripBase3 :=
  antipodalStrip3_subset_ballXBase3.trans ballXBase3_subset_logStripBase3

lemma antipodalBox3_subset_antipodalStrip3 (t : ℝ) : antipodalBox3 t ⊆ antipodalStrip3 :=
  Set.inter_subset_left

lemma antipodalBox3_subset_logStripBase3 (t : ℝ) : antipodalBox3 t ⊆ logStripBase3 :=
  (antipodalBox3_subset_antipodalStrip3 t).trans antipodalStrip3_subset_logStripBase3

lemma isOpen_antipodalBox3 (t : ℝ) : IsOpen (antipodalBox3 t) := by
  have h1 : IsOpen { θ : Fin 3 → ℝ | |θ 0 - t| < Real.pi } :=
    isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply 0).sub continuous_const))
  have h2 : IsOpen { θ : Fin 3 → ℝ | |θ 1 + t| < Real.pi } :=
    isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply 1).add continuous_const))
  have h3 : IsOpen { θ : Fin 3 → ℝ | |θ 2| < Real.pi } :=
    isOpen_Iio.preimage (continuous_abs.comp (continuous_apply 2))
  exact isOpen_antipodalStrip3.inter (h1.inter (h2.inter h3))

lemma convex_antipodalBox3 (t : ℝ) : Convex ℝ (antipodalBox3 t) := by
  refine convex_antipodalStrip3.inter fun x hx y hy a b ha hb hab => ?_
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · have htri : |(a * x 0 + b * y 0) - t| ≤ a * |x 0 - t| + b * |y 0 - t| := by
      have heq : (a * x 0 + b * y 0) - t = a * (x 0 - t) + b * (y 0 - t) := by
        linear_combination t * hab
      rw [heq]
      calc |a * (x 0 - t) + b * (y 0 - t)| ≤ |a * (x 0 - t)| + |b * (y 0 - t)| := abs_add_le _ _
        _ = a * |x 0 - t| + b * |y 0 - t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact htri.trans_lt (m5_convex_lt ha hb hab hx.1 hy.1)
  · have htri : |(a * x 1 + b * y 1) + t| ≤ a * |x 1 + t| + b * |y 1 + t| := by
      have heq : (a * x 1 + b * y 1) + t = a * (x 1 + t) + b * (y 1 + t) := by
        linear_combination -t * hab
      rw [heq]
      calc |a * (x 1 + t) + b * (y 1 + t)| ≤ |a * (x 1 + t)| + |b * (y 1 + t)| := abs_add_le _ _
        _ = a * |x 1 + t| + b * |y 1 + t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact htri.trans_lt (m5_convex_lt ha hb hab hx.2.1 hy.2.1)
  · have htri : |a * x 2 + b * y 2| ≤ a * |x 2| + b * |y 2| := by
      calc |a * x 2 + b * y 2| ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
        _ = a * |x 2| + b * |y 2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact htri.trans_lt (m5_convex_lt ha hb hab hx.2.2 hy.2.2)

lemma antipodal_ray_mem_antipodalBox3 {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ![t, -t, 0] ∈ antipodalBox3 t := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith [ht.1, ht.2]
  · simp [Real.pi_pos]

private lemma m5_neg_mul_cexp_rot_im (α β r : ℝ) :
    (Complex.exp (((-α : ℝ) : ℂ) * Complex.I) *
      (-((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)))).im = -r * Real.sin (β - α) := by
  have he : Complex.exp (((-α : ℝ) : ℂ) * Complex.I) *
      (-((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I))) =
      -((r : ℂ) * Complex.exp (((β - α : ℝ) : ℂ) * Complex.I)) := by
    calc Complex.exp (((-α : ℝ) : ℂ) * Complex.I) *
          (-((r : ℂ) * Complex.exp ((β : ℂ) * Complex.I)))
        = -((r : ℂ) * (Complex.exp (((-α : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((β : ℂ) * Complex.I))) := by ring
      _ = -((r : ℂ) * Complex.exp (((β - α : ℝ) : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]
          congr 3
          push_cast
          ring
  rw [he, Complex.neg_im, Complex.mul_im, Complex.exp_ofReal_mul_I]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, sub_zero,
    zero_mul, mul_one]
  ring

private lemma m5_cexp_mul_ofReal_im (α t : ℝ) :
    (Complex.exp (((-α : ℝ) : ℂ) * Complex.I) * (t : ℂ)).im = -t * Real.sin α := by
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, Real.sin_neg]
  ring

private lemma m5_cexp_neg_mul_cexp (θ : ℝ) :
    Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]
  have h : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h, Complex.exp_zero]

private lemma m5_arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Set.Ioo 0 Real.pi := by
  have hpos : 0 < Complex.arg z := by
    by_contra hnp
    push Not at hnp
    have him : z.im = ‖z‖ * Real.sin z.arg := by
      have hi := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
      simp only [Complex.exp_ofReal_mul_I, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add,
        mul_one, add_zero] at hi
      exact hi.symm
    have hsp : Real.sin z.arg ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hnp
      (Complex.neg_pi_lt_arg z).le
    have hle : z.im ≤ 0 := by rw [him]; exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hsp
    linarith
  have hslit : z ∈ Complex.slitPlane := Or.inr hz.ne'
  exact ⟨hpos, lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hslit)⟩

private lemma m5_arg_neg_of_im_neg {z : ℂ} (hz : z.im < 0) : z.arg ∈ Set.Ioo (-Real.pi) 0 := by
  refine ⟨Complex.neg_pi_lt_arg z, ?_⟩
  by_contra hnn
  push Not at hnn
  have him : z.im = ‖z‖ * Real.sin z.arg := by
    have hi := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    simp only [Complex.exp_ofReal_mul_I, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, zero_add,
      mul_one, add_zero] at hi
    exact hi.symm
  have hsn : 0 ≤ Real.sin z.arg := Real.sin_nonneg_of_nonneg_of_le_pi hnn (Complex.arg_le_pi z)
  have hle : 0 ≤ z.im := by rw [him]; exact mul_nonneg (norm_nonneg _) hsn
  linarith [hz, hle]

private lemma m5_sin_pos_of_mul_cexp_im_pos {θ φ : ℝ}
    (h_rng : φ - θ ∈ Set.Ioo 0 (2 * Real.pi))
    (him : 0 < (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((φ : ℂ) * Complex.I)).im) :
    φ - θ ∈ Set.Ioo 0 Real.pi := by
  have hmul : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp (((φ - θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hmul, Complex.exp_ofReal_mul_I] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add] at him
  refine ⟨h_rng.1, ?_⟩
  by_contra hge
  push Not at hge
  have hsn : Real.sin (φ - θ) ≤ 0 := by
    have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hge) (by linarith [h_rng.2])
    have h2 : Real.sin (φ - θ) = -Real.sin (φ - θ - Real.pi) := by
      have h_eq : φ - θ = (φ - θ - Real.pi) + Real.pi := by ring
      conv_lhs => rw [h_eq]
      exact Real.sin_add_pi _
    linarith
  linarith

private lemma m5_sin_neg_of_mul_cexp_im_neg {θ φ : ℝ}
    (h_rng : θ - φ ∈ Set.Ioo 0 (2 * Real.pi))
    (him : (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((φ : ℂ) * Complex.I)).im < 0) :
    θ - φ ∈ Set.Ioo 0 Real.pi := by
  have hmul : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp (((-(θ - φ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hmul, Complex.exp_ofReal_mul_I, Real.sin_neg] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add] at him
  refine ⟨h_rng.1, ?_⟩
  by_contra hge
  push Not at hge
  have hsn : Real.sin (θ - φ) ≤ 0 := by
    have h1 := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hge) (by linarith [h_rng.2])
    have h2 : Real.sin (θ - φ) = -Real.sin (θ - φ - Real.pi) := by
      have h_eq : θ - φ = (θ - φ - Real.pi) + Real.pi := by ring
      conv_lhs => rw [h_eq]
      exact Real.sin_add_pi _
    linarith
  linarith

private lemma invExpMap3_antipodalStrip3_subset_invariantAlgSet3 :
    invExpMap3 '' TubeDomain antipodalStrip3 ⊆ invariantAlgSet3 := by
  rintro W ⟨Z, hZ, rfl⟩
  have hZ_strip : Z ∈ TubeDomain logStripBase3 := antipodalStrip3_subset_logStripBase3 hZ
  have hcut := invExpMap3_mem_invariantCutDomain3 hZ_strip
  obtain ⟨h0_pos, h0_lt, h1_gt, h1_neg, h12, h20, h02_pi, h21_pi⟩ := hZ
  let r₀ : ℝ := Real.exp (Z 0).re
  let r₁ : ℝ := Real.exp (Z 1).re
  let r₂ : ℝ := Real.exp (Z 2).re
  have hr₀ : 0 < r₀ := Real.exp_pos _
  have hr₁ : 0 < r₁ := Real.exp_pos _
  have hr₂ : 0 < r₂ := Real.exp_pos _
  let θ₀ : ℝ := (Z 0).im
  let θ₁ : ℝ := (Z 1).im
  let θ₂ : ℝ := (Z 2).im
  have hW_eq : ∀ k : Fin 3,
      invExpMap3 Z k = -((Real.exp (Z k).re : ℂ) * Complex.exp (((Z k).im : ℂ) * Complex.I)) := by
    intro k
    dsimp [invExpMap3]
    have hre_im := Complex.re_add_im (Z k)
    conv_lhs => rw [← hre_im, Complex.exp_add, ← Complex.ofReal_exp]
  have hW0_eq : invExpMap3 Z 0 = -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) := hW_eq 0
  have hW1_eq : invExpMap3 Z 1 = -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) := hW_eq 1
  have hW2_eq : invExpMap3 Z 2 = -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) := hW_eq 2
  have hsin0 : 0 < Real.sin θ₀ := Real.sin_pos_of_pos_of_lt_pi h0_pos h0_lt
  have hsin1 : Real.sin θ₁ < 0 := by
    have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h1_neg) (by linarith)
    rw [Real.sin_neg] at h
    linarith
  have hW_im : ∀ r θ : ℝ,
      (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im = -r * Real.sin θ := by
    intro r θ
    rw [Complex.neg_im, Complex.mul_im, Complex.exp_ofReal_mul_I]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      add_zero, mul_one]
    ring
  refine ⟨hcut 0, hcut 1, fun s hs => ?_, fun r hr hkw0 => ?_⟩
  · let Q : ℂ := (s : ℂ) ^ 2 * invExpMap3 Z 0 +
        (s : ℂ) * (invExpMap3 Z 2 - invExpMap3 Z 0 - invExpMap3 Z 1) + invExpMap3 Z 1
    have hQ_eq : Q = ((s * (s - 1) : ℝ) : ℂ) * invExpMap3 Z 0 +
        ((1 - s : ℝ) : ℂ) * invExpMap3 Z 1 + (s : ℂ) * invExpMap3 Z 2 := by
      dsimp [Q]; push_cast; ring
    rintro ⟨hq_im, hq_re⟩
    let t : ℝ := Q.re
    have ht_nn : 0 ≤ t := hq_re
    have hQt : Q = (t : ℂ) := Complex.ext rfl hq_im
    have hQ_im : Q.im = s * (s - 1) * (-r₀ * Real.sin θ₀) + (1 - s) * (-r₁ * Real.sin θ₁) +
        s * (-r₂ * Real.sin θ₂) := by
      rw [hQ_eq, Complex.add_im, Complex.add_im, hW0_eq, hW1_eq, hW2_eq]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        hW_im]
    let e2 : ℂ := Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I)
    have he2_Q_im : (e2 * Q).im =
        -(s * (s - 1)) * r₀ * Real.sin (θ₀ - θ₂) + -(1 - s) * r₁ * Real.sin (θ₁ - θ₂) := by
      rw [hQ_eq, mul_add, mul_add, Complex.add_im, Complex.add_im, hW0_eq, hW1_eq, hW2_eq]
      have hm0 : (e2 * (((s * (s - 1) : ℝ) : ℂ) *
          -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)))).im =
          -(s * (s - 1)) * r₀ * Real.sin (θ₀ - θ₂) := by
        have ha : e2 * (((s * (s - 1) : ℝ) : ℂ) *
            -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) =
            ((s * (s - 1) : ℝ) : ℂ) * (e2 * -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) := by
          ring
        rw [ha, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re,
          m5_neg_mul_cexp_rot_im]
        ring
      have hm1 : (e2 * (((1 - s : ℝ) : ℂ) *
          -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)))).im =
          -(1 - s) * r₁ * Real.sin (θ₁ - θ₂) := by
        have ha : e2 * (((1 - s : ℝ) : ℂ) *
            -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))) =
            ((1 - s : ℝ) : ℂ) * (e2 * -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))) := by
          ring
        rw [ha, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re,
          m5_neg_mul_cexp_rot_im]
        ring
      have hm2 : (e2 * ((s : ℂ) * -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)))).im = 0 := by
        have hex : e2 * ((s : ℂ) * -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) =
            -(((s * r₂ : ℝ) : ℂ)) := by
          dsimp [e2]
          calc Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I) *
                ((s : ℂ) * -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)))
              = -((s * r₂ : ℝ) : ℂ) *
                  (Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I) *
                    Complex.exp ((θ₂ : ℂ) * Complex.I)) := by push_cast; ring
            _ = -((s * r₂ : ℝ) : ℂ) := by rw [m5_cexp_neg_mul_cexp, mul_one]
        rw [hex, Complex.neg_im, Complex.ofReal_im, neg_zero]
      rw [hm0, hm1, hm2, add_zero]
    have hsin02 : 0 < Real.sin (θ₀ - θ₂) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h20) h02_pi
    have hsin12 : Real.sin (θ₁ - θ₂) < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h12) h21_pi
      have hs : Real.sin (θ₁ - θ₂) = -Real.sin (θ₂ - θ₁) := by
        rw [← neg_sub θ₂ θ₁, Real.sin_neg]
      linarith
    rcases lt_trichotomy s 1 with hs_lt | rfl | hs_gt
    · rcases le_or_gt θ₂ 0 with h2_np | h2_pos
      · have hsin2 : Real.sin θ₂ ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le h2_np (by linarith)
        have ht0 : 0 < s * (s - 1) * (-r₀ * Real.sin θ₀) :=
          mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs (sub_neg.mpr hs_lt))
            (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr₀) hsin0)
        have ht1 : 0 < (1 - s) * (-r₁ * Real.sin θ₁) :=
          mul_pos (sub_pos.mpr hs_lt) (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr₁) hsin1)
        have ht2 : 0 ≤ s * (-r₂ * Real.sin θ₂) :=
          mul_nonneg hs.le (mul_nonneg_of_nonpos_of_nonpos (neg_lt_zero.mpr hr₂).le hsin2)
        have h_pos : 0 < Q.im := by rw [hQ_im]; linarith
        linarith [hq_im]
      · have hsin2 : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi h2_pos (by linarith)
        have him_t : (e2 * (t : ℂ)).im ≤ 0 := by
          rw [m5_cexp_mul_ofReal_im]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht_nn) hsin2.le
        have ht0 : 0 < -(s * (s - 1)) * r₀ * Real.sin (θ₀ - θ₂) :=
          mul_pos (mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hs (sub_neg.mpr hs_lt))) hr₀)
            hsin02
        have ht1 : 0 < -(1 - s) * r₁ * Real.sin (θ₁ - θ₂) :=
          mul_pos_of_neg_of_neg
            (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr hs_lt)) hr₁) hsin12
        have him_pos : 0 < (e2 * Q).im := by rw [he2_Q_im]; linarith
        rw [hQt] at him_pos
        linarith
    · have hQ1 : Q = invExpMap3 Z 2 := by dsimp [Q]; ring
      have hQ1_im : (invExpMap3 Z 2).im = 0 := by rw [← hQ1]; exact hq_im
      have hQ1_re : 0 ≤ (invExpMap3 Z 2).re := by rw [← hQ1]; exact hq_re
      exact hcut 2 ⟨hQ1_im, hQ1_re⟩
    · rcases le_or_gt 0 θ₂ with h2_nn | h2_neg
      · have hsin2 : 0 ≤ Real.sin θ₂ :=
          Real.sin_nonneg_of_nonneg_of_le_pi h2_nn (by linarith)
        have ht0 : s * (s - 1) * (-r₀ * Real.sin θ₀) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hs (sub_pos.mpr hs_gt))
            (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr₀) hsin0)
        have ht1 : (1 - s) * (-r₁ * Real.sin θ₁) < 0 :=
          mul_neg_of_neg_of_pos (sub_neg.mpr hs_gt)
            (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr₁) hsin1)
        have ht2 : s * (-r₂ * Real.sin θ₂) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs.le
            (mul_nonpos_of_nonpos_of_nonneg (neg_lt_zero.mpr hr₂).le hsin2)
        have h_neg : Q.im < 0 := by rw [hQ_im]; linarith
        linarith [hq_im]
      · have hsin2 : Real.sin θ₂ < 0 := by
          have h := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h2_neg) (by linarith)
          rw [Real.sin_neg] at h
          linarith
        have him_t : 0 ≤ (e2 * (t : ℂ)).im := by
          rw [m5_cexp_mul_ofReal_im]
          exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht_nn) hsin2.le
        have ht0 : -(s * (s - 1)) * r₀ * Real.sin (θ₀ - θ₂) < 0 :=
          mul_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hs (sub_pos.mpr hs_gt))) hr₀) hsin02
        have ht1 : -(1 - s) * r₁ * Real.sin (θ₁ - θ₂) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos (neg_pos.mpr (sub_neg.mpr hs_gt)) hr₁) hsin12
        have him_neg : (e2 * Q).im < 0 := by rw [he2_Q_im]; linarith
        rw [hQt] at him_neg
        linarith
  · let z₀ : ℂ := (r : ℂ) + invExpMap3 Z 0
    let z₁ : ℂ := (r : ℂ) + invExpMap3 Z 1
    have hz0_im : z₀.im < 0 := by
      have h0 : z₀.im = -r₀ * Real.sin θ₀ := by
        dsimp [z₀]
        rw [zero_add, hW0_eq, hW_im]
      rw [h0]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr₀) hsin0
    have hz1_im : 0 < z₁.im := by
      have h1 : z₁.im = -r₁ * Real.sin θ₁ := by
        dsimp [z₁]
        rw [zero_add, hW1_eq, hW_im]
      rw [h1]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr₁) hsin1
    let φ₀ : ℝ := z₀.arg
    let φ₁ : ℝ := z₁.arg
    have hφ0_rng : φ₀ ∈ Set.Ioo (-Real.pi) 0 := m5_arg_neg_of_im_neg hz0_im
    have hφ1_rng : φ₁ ∈ Set.Ioo 0 Real.pi := m5_arg_pos_of_im_pos hz1_im
    have hz0_norm : 0 < ‖z₀‖ := norm_pos_iff.mpr fun h => by
      rw [h, Complex.zero_im] at hz0_im; exact lt_irrefl 0 hz0_im
    have hz1_norm : 0 < ‖z₁‖ := norm_pos_iff.mpr fun h => by
      rw [h, Complex.zero_im] at hz1_im; exact lt_irrefl 0 hz1_im
    let e0 : ℂ := Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I)
    have he0_z0_im : (e0 * z₀).im < 0 := by
      have h_id : e0 * z₀ = e0 * (r : ℂ) - (r₀ : ℂ) := by
        dsimp [z₀, e0]
        rw [mul_add, hW0_eq]
        calc Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) * (r : ℂ) +
              Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) *
                -((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))
            = Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) * (r : ℂ) -
                (r₀ : ℂ) * (Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp ((θ₀ : ℂ) * Complex.I)) := by ring
          _ = Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) * (r : ℂ) - (r₀ : ℂ) := by
              rw [m5_cexp_neg_mul_cexp, mul_one]
      rw [h_id, Complex.sub_im, Complex.ofReal_im, sub_zero, m5_cexp_mul_ofReal_im]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) hsin0
    have hφ0_lo : θ₀ - Real.pi < φ₀ := by
      have he0_im2 : (e0 * Complex.exp ((φ₀ : ℂ) * Complex.I)).im < 0 := by
        have h_eq : e0 * z₀ = (‖z₀‖ : ℂ) * (e0 * Complex.exp ((φ₀ : ℂ) * Complex.I)) := by
          conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I z₀).symm]
          ring
        rw [h_eq, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re]
          at he0_z0_im
        exact (mul_neg_iff.mp he0_z0_im).resolve_right (by
          rintro ⟨h1, _⟩; exact absurd hz0_norm (not_lt.mpr h1.le)) |>.2
      have hdiff_rng : θ₀ - φ₀ ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨by linarith [h0_pos, hφ0_rng.2], by linarith [h0_lt, hφ0_rng.1]⟩
      linarith [(m5_sin_neg_of_mul_cexp_im_neg hdiff_rng he0_im2).2]
    let e1 : ℂ := Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I)
    have he1_z1_im : 0 < (e1 * z₁).im := by
      have h_id : e1 * z₁ = e1 * (r : ℂ) - (r₁ : ℂ) := by
        dsimp [z₁, e1]
        rw [mul_add, hW1_eq]
        calc Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) * (r : ℂ) +
              Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) *
                -((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))
            = Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) * (r : ℂ) -
                (r₁ : ℂ) * (Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) *
                  Complex.exp ((θ₁ : ℂ) * Complex.I)) := by ring
          _ = Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) * (r : ℂ) - (r₁ : ℂ) := by
              rw [m5_cexp_neg_mul_cexp, mul_one]
      rw [h_id, Complex.sub_im, Complex.ofReal_im, sub_zero, m5_cexp_mul_ofReal_im]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr hr) hsin1
    have hφ1_hi : φ₁ < Real.pi + θ₁ := by
      have he1_im2 : 0 < (e1 * Complex.exp ((φ₁ : ℂ) * Complex.I)).im := by
        have h_eq : e1 * z₁ = (‖z₁‖ : ℂ) * (e1 * Complex.exp ((φ₁ : ℂ) * Complex.I)) := by
          conv_lhs => rw [(Complex.norm_mul_exp_arg_mul_I z₁).symm]
          ring
        rw [h_eq, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re]
          at he1_z1_im
        exact (mul_pos_iff_of_pos_left hz1_norm).mp he1_z1_im
      have hdiff_rng : φ₁ - θ₁ ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨by linarith [hφ1_rng.1, h1_neg], by linarith [hφ1_rng.2, h1_gt]⟩
      linarith [(m5_sin_pos_of_mul_cexp_im_pos hdiff_rng he1_im2).2]
    have hprod_eq : z₀ * z₁ = (r : ℂ) * invExpMap3 Z 2 := by
      dsimp [z₀, z₁]
      dsimp [kallenWightmanPoly] at hkw0
      linear_combination hkw0
    let e2 : ℂ := Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I)
    have hlhs_eq : e2 * (z₀ * z₁) =
        ((‖z₀‖ * ‖z₁‖ : ℝ) : ℂ) * Complex.exp (((φ₀ + φ₁ - θ₂ : ℝ) : ℂ) * Complex.I) := by
      conv_lhs =>
        rw [(Complex.norm_mul_exp_arg_mul_I z₀).symm, (Complex.norm_mul_exp_arg_mul_I z₁).symm]
      calc e2 * (((‖z₀‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I)) *
            ((‖z₁‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)))
          = ((‖z₀‖ * ‖z₁‖ : ℝ) : ℂ) * (e2 * (Complex.exp ((φ₀ : ℂ) * Complex.I) *
              Complex.exp ((φ₁ : ℂ) * Complex.I))) := by push_cast; ring
        _ = ((‖z₀‖ * ‖z₁‖ : ℝ) : ℂ) *
              Complex.exp (((φ₀ + φ₁ - θ₂ : ℝ) : ℂ) * Complex.I) := by
            congr 1
            dsimp [e2]
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1
            push_cast
            ring
    have hrhs_eq : e2 * ((r : ℂ) * invExpMap3 Z 2) = -(((r * r₂ : ℝ) : ℂ)) := by
      rw [hW2_eq]
      dsimp [e2]
      calc Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I) *
            ((r : ℂ) * -((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)))
          = -(((r * r₂ : ℝ) : ℂ)) * (Complex.exp (((-θ₂ : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((θ₂ : ℂ) * Complex.I)) := by push_cast; ring
        _ = -(((r * r₂ : ℝ) : ℂ)) := by rw [m5_cexp_neg_mul_cexp, mul_one]
    have heq_side : ((‖z₀‖ * ‖z₁‖ : ℝ) : ℂ) *
        Complex.exp (((φ₀ + φ₁ - θ₂ : ℝ) : ℂ) * Complex.I) = -(((r * r₂ : ℝ) : ℂ)) := by
      rw [← hlhs_eq, hprod_eq, hrhs_eq]
    have him_zero : ‖z₀‖ * ‖z₁‖ * Real.sin (φ₀ + φ₁ - θ₂) = 0 := by
      have hi := congrArg Complex.im heq_side
      rw [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_im, Complex.ofReal_im, neg_zero] at hi
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, mul_one, zero_add] at hi
      exact hi
    have hsin0 : Real.sin (φ₀ + φ₁ - θ₂) = 0 :=
      (mul_eq_zero.mp him_zero).resolve_left (mul_pos hz0_norm hz1_norm).ne'
    have h_diff0 : φ₀ + φ₁ - θ₂ = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt
        (by linarith [hφ0_lo, hφ1_rng.1, h20])
        (by linarith [hφ0_rng.2, hφ1_hi, h12])).mp hsin0
    have hre_side := congrArg Complex.re heq_side
    rw [h_diff0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.ofReal_re, Complex.neg_re, Complex.ofReal_re] at hre_side
    have hlhs_pos : 0 < ‖z₀‖ * ‖z₁‖ := mul_pos hz0_norm hz1_norm
    have hrhs_neg : -(r * r₂) < 0 := neg_lt_zero.mpr (mul_pos hr hr₂)
    linarith

private lemma base_antipodalStrip3_witness :
    let W₀ : Fin 3 → ℂ := ![-1 - Complex.I, -1 + Complex.I, -4]
    W₀ ∈ invariantTube11D3 ∧ invLogMap3 W₀ ∈ TubeDomain antipodalStrip3 := by
  intro W₀
  refine ⟨⟨1 - Complex.I, -Complex.I, -1 - Complex.I, -Complex.I, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · dsimp [W₀]; linear_combination -Complex.I_sq
  · dsimp [W₀]; linear_combination -Complex.I_sq
  · dsimp [W₀]; linear_combination -4 * Complex.I_sq
  · have harg0 : (invLogMap3 W₀ 0).im = Real.pi / 4 := by
      dsimp [invLogMap3]
      rw [Complex.log_im]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have heq : -W₀ 0 = (Real.sqrt 2 : ℂ) *
          Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
        apply Complex.ext
        · simp [W₀]; ring_nf; rw [hsq]; norm_num
        · simp [W₀]; ring_nf; rw [hsq]; norm_num
      rw [heq, Complex.arg_mul (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
        (Complex.exp_ne_zero _), Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _), zero_add]
      · rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _), zero_add, Complex.exp_ofReal_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have harg1 : (invLogMap3 W₀ 1).im = -(Real.pi / 4) := by
      dsimp [invLogMap3]
      rw [Complex.log_im]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have heq : -W₀ 1 = (Real.sqrt 2 : ℂ) *
          Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_four, Real.sin_neg,
          Real.sin_pi_div_four]
        apply Complex.ext
        · simp [W₀]; ring_nf; rw [hsq]; norm_num
        · simp [W₀]; ring_nf; rw [hsq]; norm_num
      rw [heq, Complex.arg_mul (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
        (Complex.exp_ne_zero _), Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _), zero_add]
      · rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg _), zero_add, Complex.exp_ofReal_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin,
          Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have harg2 : (invLogMap3 W₀ 2).im = 0 := by
      dsimp [invLogMap3]
      rw [Complex.log_im]
      have heq : -W₀ 2 = ((4 : ℝ) : ℂ) := by dsimp [W₀]; ring
      rw [heq]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only; simp only [harg0, harg1, harg2]; linarith [Real.pi_pos])

lemma invExpMap3_antipodalStrip3_subset_invariantExtendedTube3 :
    invExpMap3 '' TubeDomain antipodalStrip3 ⊆ invariantExtendedTube3 := by
  obtain ⟨hW_11, hZ_mem⟩ := base_antipodalStrip3_witness
  let W₀ : Fin 3 → ℂ := ![-1 - Complex.I, -1 + Complex.I, -4]
  have hW₀_cut : W₀ ∈ invariantCutDomain3 := fun k ⟨him, hre⟩ => by
    fin_cases k
    · simp [W₀] at him
    · simp [W₀] at him
    · simp [W₀] at hre; linarith
  have hW₀_img : W₀ ∈ invExpMap3 '' TubeDomain antipodalStrip3 :=
    ⟨invLogMap3 W₀, hZ_mem, invExpMap3_invLogMap3 hW₀_cut⟩
  have h_pre : IsPreconnected (invExpMap3 '' TubeDomain antipodalStrip3) :=
    (convex_TubeDomain convex_antipodalStrip3).isPreconnected.image
      invExpMap3 continuous_invExpMap3.continuousOn
  have hW₀_ext : W₀ ∈ invariantExtendedTube3 :=
    invariantTube11D3_subset_invariantExtendedTube3 hW_11
  have h_sub_cc := h_pre.subset_connectedComponentIn hW₀_img
    invExpMap3_antipodalStrip3_subset_invariantAlgSet3
  have h_cc_eq : connectedComponentIn invariantAlgSet3 W₀ =
      connectedComponentIn invariantAlgSet3 basePointInv3 := by
    rw [invariantExtendedTube3_eq_connectedComponentIn] at hW₀_ext
    exact (connectedComponentIn_eq hW₀_ext).symm
  intro W hW
  rw [invariantExtendedTube3_eq_connectedComponentIn, ← h_cc_eq]
  exact h_sub_cc hW

lemma invExpMap3_antipodalBox3_subset_invariantPermutedTube3 (t : ℝ) :
    invExpMap3 '' TubeDomain (antipodalBox3 t) ⊆ invariantPermutedTube3 := by
  rintro W ⟨Z, hZ, rfl⟩
  have h_ext : invExpMap3 Z ∈ invariantExtendedTube3 :=
    invExpMap3_antipodalStrip3_subset_invariantExtendedTube3
      ⟨Z, antipodalBox3_subset_antipodalStrip3 t hZ, rfl⟩
  rw [invariantPermutedTube3_eq_union_perm]
  refine Set.mem_iUnion.mpr ⟨1, ?_⟩
  have h1 : permInv3 1 (invExpMap3 Z) = invExpMap3 Z := by
    ext k; fin_cases k <;> rfl
  rw [Set.mem_preimage, h1]
  exact h_ext

private def m5PermDual (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) where
  toFun i := σ (i + 1) + 2
  invFun j := σ⁻¹ (j + 1) + 2
  left_inv i := by
    have h1 : ∀ x : Fin 3, x + 2 + 1 = x := fun x => by fin_cases x <;> rfl
    have h2 : ∀ x : Fin 3, x + 1 + 2 = x := fun x => by fin_cases x <;> rfl
    dsimp only
    simp only [h1, Equiv.Perm.inv_def, σ.symm_apply_apply, h2]
  right_inv j := by
    have h1 : ∀ x : Fin 3, x + 2 + 1 = x := fun x => by fin_cases x <;> rfl
    have h2 : ∀ x : Fin 3, x + 1 + 2 = x := fun x => by fin_cases x <;> rfl
    dsimp only
    simp only [h1, Equiv.Perm.inv_def, σ.apply_symm_apply, h2]

private lemma permInv3_m5PermDual (σ : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 (m5PermDual σ) W = W ∘ σ := by
  ext k
  dsimp [permInv3, m5PermDual, Function.comp]
  have h1 : ∀ x : Fin 3, x + 2 + 1 = x := fun x => by fin_cases x <;> rfl
  rw [h1, h1]

private def antipodalPermStrip3 (σ : Equiv.Perm (Fin 3)) : Set (Fin 3 → ℝ) :=
  { θ | (fun k => θ (σ k)) ∈ antipodalStrip3 }

private lemma isOpen_antipodalPermStrip3 (σ : Equiv.Perm (Fin 3)) :
    IsOpen (antipodalPermStrip3 σ) :=
  isOpen_antipodalStrip3.preimage (continuous_pi fun k => continuous_apply (σ k))

private lemma convex_antipodalPermStrip3 (σ : Equiv.Perm (Fin 3)) :
    Convex ℝ (antipodalPermStrip3 σ) := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v k => v (σ k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact convex_antipodalStrip3.linear_preimage L

private lemma antipodalPermStrip3_subset_ballXBase3 (σ : Equiv.Perm (Fin 3)) :
    antipodalPermStrip3 σ ⊆ ballXBase3 := by
  intro θ hθ
  have h1 : (fun k => θ (σ k)) ∈ ballXBase3 := antipodalStrip3_subset_ballXBase3 hθ
  have h2 := ballXBase3_comp_perm σ⁻¹ h1
  have h_id : (fun k => θ (σ (σ⁻¹ k))) = θ := by ext k; simp
  rwa [h_id] at h2

private lemma invExpMap3_antipodalPermStrip3_subset_invariantPermutedTube3
    (σ : Equiv.Perm (Fin 3)) :
    invExpMap3 '' TubeDomain (antipodalPermStrip3 σ) ⊆ invariantPermutedTube3 := by
  rintro _ ⟨Z, hZ, rfl⟩
  have hZ' : (fun k => Z (σ k)) ∈ TubeDomain antipodalStrip3 := hZ
  have h1 : invExpMap3 (fun k => Z (σ k)) ∈ invariantExtendedTube3 :=
    invExpMap3_antipodalStrip3_subset_invariantExtendedTube3 ⟨fun k => Z (σ k), hZ', rfl⟩
  have h2 : permInv3 (m5PermDual σ) (invExpMap3 Z) = invExpMap3 (fun k => Z (σ k)) := by
    rw [permInv3_m5PermDual]
    rfl
  rw [invariantPermutedTube3_eq_union_perm]
  refine Set.mem_iUnion.mpr ⟨m5PermDual σ, ?_⟩
  rw [Set.mem_preimage, h2]
  exact h1

private def ballXSeedPerm : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => 1
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 0 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 0 2
  | 5 => Equiv.swap 0 2 * Equiv.swap 0 1

private lemma m5_fin3_cases (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by
  fin_cases t <;> simp

private lemma perm_fin3_mem_range_ballXSeedPerm (σ : Equiv.Perm (Fin 3)) :
    ∃ m : Fin 6, ballXSeedPerm m = σ := by
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by omega)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by omega)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by omega)
  rcases m5_fin3_cases (σ 0) with a | a | a <;>
    rcases m5_fin3_cases (σ 1) with b | b | b <;>
    rcases m5_fin3_cases (σ 2) with c | c | c
  all_goals
    try exact False.elim (h01 (a.trans b.symm))
    try exact False.elim (h02 (a.trans c.symm))
    try exact False.elim (h12 (b.trans c.symm))
  · refine ⟨0, ?_⟩; ext k; fin_cases k <;> simp [ballXSeedPerm, a, b, c]
  · refine ⟨2, ?_⟩; ext k; fin_cases k <;> simp [ballXSeedPerm, a, b, c]; rfl
  · refine ⟨1, ?_⟩; ext k; fin_cases k <;> simp [ballXSeedPerm, a, b, c]; rfl
  · refine ⟨5, ?_⟩; ext k; fin_cases k <;> simp [ballXSeedPerm, a, b, c] <;> rfl
  · refine ⟨4, ?_⟩; ext k; fin_cases k <;> simp [ballXSeedPerm, a, b, c] <;> rfl
  · refine ⟨3, ?_⟩; ext k; fin_cases k <;> simp [ballXSeedPerm, a, b, c]; rfl

private def ballXSeedChain3 : Fin 13 → Set (Fin 3 → ℝ)
  | 0 => bochnerLogBase3
  | 1 => antipodalPermStrip3 (ballXSeedPerm 0)
  | 2 => bochnerLogBase3
  | 3 => antipodalPermStrip3 (ballXSeedPerm 1)
  | 4 => bochnerLogBase3
  | 5 => antipodalPermStrip3 (ballXSeedPerm 2)
  | 6 => bochnerLogBase3
  | 7 => antipodalPermStrip3 (ballXSeedPerm 3)
  | 8 => bochnerLogBase3
  | 9 => antipodalPermStrip3 (ballXSeedPerm 4)
  | 10 => bochnerLogBase3
  | 11 => antipodalPermStrip3 (ballXSeedPerm 5)
  | 12 => bochnerLogBase3

private lemma isOpen_ballXSeedChain3 (i : Fin 13) : IsOpen (ballXSeedChain3 i) := by
  fin_cases i
  all_goals first | exact isOpen_bochnerLogBase3 | exact isOpen_antipodalPermStrip3 _

private lemma convex_ballXSeedChain3 (i : Fin 13) : Convex ℝ (ballXSeedChain3 i) := by
  fin_cases i
  all_goals first | exact convex_bochnerLogBase3 | exact convex_antipodalPermStrip3 _

private lemma bochner_antipodal_inter_nonempty (σ : Equiv.Perm (Fin 3)) :
    (bochnerLogBase3 ∩ antipodalPermStrip3 σ).Nonempty := by
  let p₀ : Fin 3 → ℝ := ![Real.pi / 4, -(Real.pi / 4), 0]
  have hp₀_boch : p₀ ∈ bochnerLogBase3 := by
    refine ⟨fun k => ?_, fun i j => ?_, ?_⟩
    · fin_cases k <;> simp [p₀, abs_of_pos, abs_of_neg, Real.pi_pos] <;> linarith [Real.pi_pos]
    · fin_cases i <;> fin_cases j <;> dsimp [p₀] <;> rw [abs_lt] <;>
        constructor <;> linarith [Real.pi_pos]
    · simp [p₀, Real.pi_pos]
  have hp₀_anti : p₀ ∈ antipodalStrip3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [p₀] <;> linarith [Real.pi_pos]
  let p : Fin 3 → ℝ := fun k => p₀ (σ⁻¹ k)
  refine ⟨p, ⟨fun k => hp₀_boch.1 _, fun i j => hp₀_boch.2.1 _ _, ?_⟩, ?_⟩
  · have h_sum : p 0 + p 1 + p 2 = p₀ 0 + p₀ 1 + p₀ 2 := by
      have hs := Equiv.sum_comp σ⁻¹ p₀
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
      simpa [p, add_assoc] using hs
    rw [h_sum]
    exact hp₀_boch.2.2
  · change (fun k => p (σ k)) ∈ antipodalStrip3
    have h_eq : (fun k => p (σ k)) = p₀ := by ext k; simp [p]
    rw [h_eq]
    exact hp₀_anti

private lemma ballXSeedChain3_adj_nonempty (i : Fin 12) :
    (ballXSeedChain3 i.castSucc ∩ ballXSeedChain3 i.succ).Nonempty := by
  fin_cases i
  · exact bochner_antipodal_inter_nonempty (ballXSeedPerm 0)
  · rw [Set.inter_comm]; exact bochner_antipodal_inter_nonempty (ballXSeedPerm 0)
  · exact bochner_antipodal_inter_nonempty (ballXSeedPerm 1)
  · rw [Set.inter_comm]; exact bochner_antipodal_inter_nonempty (ballXSeedPerm 1)
  · exact bochner_antipodal_inter_nonempty (ballXSeedPerm 2)
  · rw [Set.inter_comm]; exact bochner_antipodal_inter_nonempty (ballXSeedPerm 2)
  · exact bochner_antipodal_inter_nonempty (ballXSeedPerm 3)
  · rw [Set.inter_comm]; exact bochner_antipodal_inter_nonempty (ballXSeedPerm 3)
  · exact bochner_antipodal_inter_nonempty (ballXSeedPerm 4)
  · rw [Set.inter_comm]; exact bochner_antipodal_inter_nonempty (ballXSeedPerm 4)
  · exact bochner_antipodal_inter_nonempty (ballXSeedPerm 5)
  · rw [Set.inter_comm]; exact bochner_antipodal_inter_nonempty (ballXSeedPerm 5)

private lemma ballXSeedChain3_union_eq :
    (⋃ i : Fin 13, ballXSeedChain3 i) =
      bochnerLogBase3 ∪ ⋃ σ : Equiv.Perm (Fin 3), antipodalPermStrip3 σ := by
  ext θ
  constructor
  · intro hθ
    rcases Set.mem_iUnion.mp hθ with ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Set.mem_iUnion.mpr ⟨ballXSeedPerm 0, hi⟩)
    · exact Or.inl hi
    · exact Or.inr (Set.mem_iUnion.mpr ⟨ballXSeedPerm 1, hi⟩)
    · exact Or.inl hi
    · exact Or.inr (Set.mem_iUnion.mpr ⟨ballXSeedPerm 2, hi⟩)
    · exact Or.inl hi
    · exact Or.inr (Set.mem_iUnion.mpr ⟨ballXSeedPerm 3, hi⟩)
    · exact Or.inl hi
    · exact Or.inr (Set.mem_iUnion.mpr ⟨ballXSeedPerm 4, hi⟩)
    · exact Or.inl hi
    · exact Or.inr (Set.mem_iUnion.mpr ⟨ballXSeedPerm 5, hi⟩)
    · exact Or.inl hi
  · rintro (hboch | hanti)
    · exact Set.mem_iUnion.mpr ⟨0, hboch⟩
    · rcases Set.mem_iUnion.mp hanti with ⟨σ, hσ⟩
      obtain ⟨m, rfl⟩ := perm_fin3_mem_range_ballXSeedPerm σ
      fin_cases m
      · exact Set.mem_iUnion.mpr ⟨1, hσ⟩
      · exact Set.mem_iUnion.mpr ⟨3, hσ⟩
      · exact Set.mem_iUnion.mpr ⟨5, hσ⟩
      · exact Set.mem_iUnion.mpr ⟨7, hσ⟩
      · exact Set.mem_iUnion.mpr ⟨9, hσ⟩
      · exact Set.mem_iUnion.mpr ⟨11, hσ⟩

private lemma bochnerLogBase3_neg {θ : Fin 3 → ℝ} (hθ : θ ∈ bochnerLogBase3) :
    (-θ) ∈ bochnerLogBase3 := by
  refine ⟨fun k => by simpa using hθ.1 k, fun i j => ?_, ?_⟩
  · have h1 := hθ.2.1 j i
    simpa [sub_eq_add_neg, add_comm] using h1
  · have h_id : (-θ) 0 + (-θ) 1 + (-θ) 2 = -(θ 0 + θ 1 + θ 2) := by
      simp only [Pi.neg_apply]; ring
    rw [h_id, abs_neg]
    exact hθ.2.2

private lemma bochnerLogBase3_comp_perm (σ : Equiv.Perm (Fin 3)) {θ : Fin 3 → ℝ}
    (hθ : θ ∈ bochnerLogBase3) : (fun k => θ (σ k)) ∈ bochnerLogBase3 := by
  refine ⟨fun k => hθ.1 (σ k), fun i j => hθ.2.1 (σ i) (σ j), ?_⟩
  have h_sum : θ (σ 0) + θ (σ 1) + θ (σ 2) = θ 0 + θ 1 + θ 2 := by
    have hs := Equiv.sum_comp σ θ
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs
    simpa [add_assoc] using hs
  change |θ (σ 0) + θ (σ 1) + θ (σ 2)| < 2 * Real.pi
  rw [h_sum]
  exact hθ.2.2

private lemma ballXSeed_neg {θ : Fin 3 → ℝ}
    (hθ : θ ∈ bochnerLogBase3 ∪ ⋃ σ : Equiv.Perm (Fin 3), antipodalPermStrip3 σ) :
    (-θ) ∈ bochnerLogBase3 ∪ ⋃ σ : Equiv.Perm (Fin 3), antipodalPermStrip3 σ := by
  rcases hθ with hboch | hanti
  · exact Or.inl (bochnerLogBase3_neg hboch)
  · rcases Set.mem_iUnion.mp hanti with ⟨σ, hσ⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨σ * Equiv.swap (0 : Fin 3) 1, ?_⟩)
    change (fun k => (-θ) ((σ * Equiv.swap (0 : Fin 3) 1) k)) ∈ antipodalStrip3
    have h0 : (σ * Equiv.swap (0 : Fin 3) 1) 0 = σ 1 := rfl
    have h1 : (σ * Equiv.swap (0 : Fin 3) 1) 1 = σ 0 := rfl
    have h2 : (σ * Equiv.swap (0 : Fin 3) 1) 2 = σ 2 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Pi.neg_apply, h0, h1, h2] <;>
      linarith [hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.1, hσ.2.2.2.2.1,
        hσ.2.2.2.2.2.1, hσ.2.2.2.2.2.2.1, hσ.2.2.2.2.2.2.2]

private lemma ballXSeed_comp_perm (π : Equiv.Perm (Fin 3)) {θ : Fin 3 → ℝ}
    (hθ : θ ∈ bochnerLogBase3 ∪ ⋃ σ : Equiv.Perm (Fin 3), antipodalPermStrip3 σ) :
    (fun k => θ (π k)) ∈
      bochnerLogBase3 ∪ ⋃ σ : Equiv.Perm (Fin 3), antipodalPermStrip3 σ := by
  rcases hθ with hboch | hanti
  · exact Or.inl (bochnerLogBase3_comp_perm π hboch)
  · rcases Set.mem_iUnion.mp hanti with ⟨σ, hσ⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨π⁻¹ * σ, ?_⟩)
    change (fun k => θ (π ((π⁻¹ * σ) k))) ∈ antipodalStrip3
    have h_eq : (fun k => θ (π ((π⁻¹ * σ) k))) = fun k => θ (σ k) := by
      ext k
      simp [Equiv.Perm.mul_apply]
    rw [h_eq]
    exact hσ

private lemma neg_mem_convexHull_ballXSeed {θ : Fin 3 → ℝ}
    (hθ : θ ∈ convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i)) :
    (-θ) ∈ convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i) := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := -LinearMap.id
  have h_pre : (⋃ i : Fin 13, ballXSeedChain3 i) ⊆
      L ⁻¹' convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i) := fun v hv => by
    rw [ballXSeedChain3_union_eq] at hv
    have hv' := ballXSeed_neg hv
    rw [← ballXSeedChain3_union_eq] at hv'
    exact subset_convexHull ℝ _ hv'
  exact convexHull_min h_pre
    ((convex_convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i)).linear_preimage L) hθ

private lemma comp_perm_mem_convexHull_ballXSeed (π : Equiv.Perm (Fin 3)) {θ : Fin 3 → ℝ}
    (hθ : θ ∈ convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i)) :
    (fun k => θ (π k)) ∈ convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i) := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v k => v (π k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h_pre : (⋃ i : Fin 13, ballXSeedChain3 i) ⊆
      L ⁻¹' convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i) := fun v hv => by
    rw [ballXSeedChain3_union_eq] at hv
    have hv' := ballXSeed_comp_perm π hv
    rw [← ballXSeedChain3_union_eq] at hv'
    exact subset_convexHull ℝ _ hv'
  exact convexHull_min h_pre
    ((convex_convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i)).linear_preimage L) hθ

private lemma ballX_sorted_half_mem {θ : Fin 3 → ℝ}
    (hθ : θ ∈ ballXBase3) (h01 : θ 0 ≤ θ 1) (h12 : θ 1 ≤ θ 2) (h02 : 0 ≤ θ 0 + θ 2) :
    θ ∈ convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i) := by
  let U : Set (Fin 3 → ℝ) := ⋃ i : Fin 13, ballXSeedChain3 i
  have hC := convex_convexHull ℝ U
  have h_in_U : ∀ {v : Fin 3 → ℝ},
      v ∈ bochnerLogBase3 ∪ ⋃ σ : Equiv.Perm (Fin 3), antipodalPermStrip3 σ →
      v ∈ convexHull ℝ U := fun hv =>
    subset_convexHull ℝ U (by dsimp [U]; rw [ballXSeedChain3_union_eq]; exact hv)
  have h_zero : (0 : Fin 3 → ℝ) ∈ convexHull ℝ U :=
    h_in_U (Or.inl ⟨fun _ => by simpa using Real.pi_pos,
      fun _ _ => by simpa using Real.pi_pos, by simpa using Real.pi_pos⟩)
  have h_00d : ∀ {d : ℝ}, 0 < d → d < Real.pi → ![0, 0, d] ∈ convexHull ℝ U := by
    intro d hd0 hdpi
    refine h_in_U (Or.inl ⟨fun k => ?_, fun i j => ?_, ?_⟩)
    · fin_cases k <;> simp [abs_of_pos, hd0, Real.pi_pos, hdpi]
    · fin_cases i <;> fin_cases j <;> simp [abs_of_pos, hd0, Real.pi_pos, hdpi]
    · simp [abs_of_pos, hd0]; linarith
  have h_0ss : ∀ {s : ℝ}, 0 < s → s < Real.pi → ![0, s, s] ∈ convexHull ℝ U := by
    intro s hs0 hspi
    refine h_in_U (Or.inl ⟨fun k => ?_, fun i j => ?_, ?_⟩)
    · fin_cases k <;> simp [abs_of_pos, hs0, Real.pi_pos, hspi]
    · fin_cases i <;> fin_cases j <;> simp [abs_of_pos, hs0, Real.pi_pos, hspi]
    · simp [abs_of_pos, hs0]; linarith
  have h_nss0 : ∀ {s : ℝ}, 0 < s → s < Real.pi → ![-s, -s, 0] ∈ convexHull ℝ U := by
    intro s hs0 hspi
    refine h_in_U (Or.inl ⟨fun k => ?_, fun i j => ?_, ?_⟩)
    · fin_cases k <;> simp [abs_of_pos, hs0, Real.pi_pos, hspi]
    · fin_cases i <;> fin_cases j <;> simp [abs_of_pos, hs0, Real.pi_pos, hspi]
    · dsimp; rw [abs_of_neg (by linarith)]; linarith
  have h_ns0s : ∀ {s : ℝ}, 0 < s → s < Real.pi → ![-s, 0, s] ∈ convexHull ℝ U := by
    intro s hs0 hspi
    refine h_in_U (Or.inr (Set.mem_iUnion.mpr ⟨ballXSeedPerm 4, ?_⟩))
    have hs40 : ballXSeedPerm 4 0 = 2 := rfl
    have hs41 : ballXSeedPerm 4 1 = 0 := rfl
    have hs42 : ballXSeedPerm 4 2 = 1 := rfl
    change (fun k => (![-s, 0, s] : Fin 3 → ℝ) (ballXSeedPerm 4 k)) ∈ antipodalStrip3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hs40, hs41, hs42] <;> linarith
  have h_nss_alt : ∀ {s : ℝ}, 0 < s → s < Real.pi → ![-s, s, 0] ∈ convexHull ℝ U := by
    intro s hs0 hspi
    refine h_in_U (Or.inr (Set.mem_iUnion.mpr ⟨Equiv.swap 0 1, ?_⟩))
    have hsw0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := rfl
    have hsw1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := rfl
    have hsw2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := rfl
    change (fun k => (![-s, s, 0] : Fin 3 → ℝ) (Equiv.swap 0 1 k)) ∈ antipodalStrip3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hsw0, hsw1, hsw2] <;> linarith
  have h_0nss : ∀ {s : ℝ}, 0 < s → s < Real.pi → ![0, -s, s] ∈ convexHull ℝ U := by
    intro s hs0 hspi
    refine h_in_U (Or.inr (Set.mem_iUnion.mpr ⟨Equiv.swap 0 2, ?_⟩))
    have hsw0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := rfl
    have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
    have hsw2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := rfl
    change (fun k => (![0, -s, s] : Fin 3 → ℝ) (Equiv.swap 0 2 k)) ∈ antipodalStrip3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hsw0, hsw1, hsw2] <;> linarith
  by_cases h0_nn : 0 ≤ θ 0
  · refine h_in_U (Or.inl ⟨hθ.1, fun i j => ?_, ?_⟩)
    · have hi : 0 ≤ θ i ∧ θ i < Real.pi := by
        fin_cases i
        · exact ⟨h0_nn, (abs_lt.mp (hθ.1 0)).2⟩
        · exact ⟨h0_nn.trans h01, (abs_lt.mp (hθ.1 1)).2⟩
        · exact ⟨h0_nn.trans (h01.trans h12), (abs_lt.mp (hθ.1 2)).2⟩
      have hj : 0 ≤ θ j ∧ θ j < Real.pi := by
        fin_cases j
        · exact ⟨h0_nn, (abs_lt.mp (hθ.1 0)).2⟩
        · exact ⟨h0_nn.trans h01, (abs_lt.mp (hθ.1 1)).2⟩
        · exact ⟨h0_nn.trans (h01.trans h12), (abs_lt.mp (hθ.1 2)).2⟩
      rw [abs_lt]
      constructor <;> linarith
    · have h1_nn : 0 ≤ θ 1 := h0_nn.trans h01
      have h2_nn : 0 ≤ θ 2 := h1_nn.trans h12
      rw [abs_of_nonneg (by linarith), ← abs_of_nonneg h0_nn, ← abs_of_nonneg h1_nn,
        ← abs_of_nonneg h2_nn]
      exact hθ.2
  · push Not at h0_nn
    let a : ℝ := -θ 0
    let b : ℝ := |θ 1|
    let c : ℝ := θ 2
    have ha_pos : 0 < a := by dsimp [a]; linarith
    have hb_nn : 0 ≤ b := abs_nonneg _
    have hc_lt : c < Real.pi := (abs_lt.mp (hθ.1 2)).2
    have ha_le_c : a ≤ c := by dsimp [a, c]; linarith [h02]
    have hb_le_c : b ≤ c := by
      dsimp [b, c]
      rcases le_total 0 (θ 1) with h1 | h1
      · rw [abs_of_nonneg h1]; exact h12
      · rw [abs_of_nonpos h1]; linarith
    have habc_lt : a + b + c < 2 * Real.pi := by
      have h2_nn : 0 ≤ θ 2 := by linarith
      have h_eq : a + b + c = |θ 0| + |θ 1| + |θ 2| := by
        dsimp [a, b, c]
        rw [abs_of_neg h0_nn, abs_of_nonneg h2_nn]
      rw [h_eq]
      exact hθ.2
    by_cases hcab : c ≤ a + b
    · let M : ℝ := max c ((a + b + c) / 2)
      have hM_lt : M < Real.pi := max_lt hc_lt (by linarith)
      let s : ℝ := (M + Real.pi) / 2
      have hs_pos : 0 < s := by
        have hM_pos : 0 < M := lt_of_lt_of_le (lt_of_lt_of_le ha_pos ha_le_c) (le_max_left _ _)
        dsimp [s]; linarith
      have hs_lt : s < Real.pi := by dsimp [s]; linarith
      have hM_lt_s : M < s := by dsimp [s]; linarith
      have habc_lt_2s : a + b + c < 2 * s := by
        have : (a + b + c) / 2 ≤ M := le_max_right _ _
        linarith
      let α : ℝ := (a + b - c) / (2 * s)
      let β : ℝ := (a + c - b) / (2 * s)
      let γ : ℝ := (b + c - a) / (2 * s)
      let δ : ℝ := 1 - (α + β + γ)
      have h2s_pos : 0 < 2 * s := by linarith
      have hα_nn : 0 ≤ α := div_nonneg (by linarith) h2s_pos.le
      have hβ_nn : 0 ≤ β := div_nonneg (by linarith) h2s_pos.le
      have hγ_nn : 0 ≤ γ := div_nonneg (by linarith) h2s_pos.le
      have hαβγ_lt : α + β + γ < 1 := by
        dsimp [α, β, γ]
        rw [← add_div, ← add_div, div_lt_one h2s_pos]
        linarith
      have hδ_nn : 0 ≤ δ := by dsimp [δ]; linarith
      have h_comb4 : ∀ p₁ p₂ p₃ : Fin 3 → ℝ,
          p₁ ∈ convexHull ℝ U → p₂ ∈ convexHull ℝ U → p₃ ∈ convexHull ℝ U →
          α • p₁ + β • p₂ + γ • p₃ + δ • (0 : Fin 3 → ℝ) ∈ convexHull ℝ U := by
        intro p₁ p₂ p₃ hp₁ hp₂ hp₃
        by_cases h13 : α + β + γ = 0
        · have hα0 : α = 0 := by linarith
          have hβ0 : β = 0 := by linarith
          have hγ0 : γ = 0 := by linarith
          have hδ1 : δ = 1 := by dsimp [δ]; linarith
          rw [hα0, hβ0, hγ0, hδ1]
          simpa using h_zero
        · have h13_pos : 0 < α + β + γ := lt_of_le_of_ne (by linarith) (Ne.symm h13)
          let c₁ := α / (α + β + γ)
          let c₂ := β / (α + β + γ)
          let c₃ := γ / (α + β + γ)
          have hβγ_pos : 0 < β + γ := by
            dsimp [β, γ]
            rw [← add_div]
            exact div_pos (by linarith) h2s_pos
          have h23_pos : 0 < c₂ + c₃ := by
            dsimp [c₂, c₃]
            rw [← add_div]
            exact div_pos hβγ_pos h13_pos
          have hp23 : (c₂ / (c₂ + c₃)) • p₂ + (c₃ / (c₂ + c₃)) • p₃ ∈ convexHull ℝ U :=
            hC hp₂ hp₃
              (div_nonneg (div_nonneg hβ_nn h13_pos.le) h23_pos.le)
              (div_nonneg (div_nonneg hγ_nn h13_pos.le) h23_pos.le)
              (by rw [← add_div, div_self h23_pos.ne'])
          have hp123 : c₁ • p₁ + c₂ • p₂ + c₃ • p₃ ∈ convexHull ℝ U := by
            have heq : c₁ • p₁ + c₂ • p₂ + c₃ • p₃ =
                c₁ • p₁ + (c₂ + c₃) • ((c₂ / (c₂ + c₃)) • p₂ + (c₃ / (c₂ + c₃)) • p₃) := by
              rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23_pos.ne',
                mul_div_cancel₀ _ h23_pos.ne', add_assoc]
            rw [heq]
            refine hC hp₁ hp23 (div_nonneg hα_nn h13_pos.le) h23_pos.le ?_
            dsimp [c₁, c₂, c₃]
            rw [← add_assoc, ← add_div, ← add_div, div_self h13_pos.ne']
          have heq : α • p₁ + β • p₂ + γ • p₃ + δ • (0 : Fin 3 → ℝ) =
              (α + β + γ) • (c₁ • p₁ + c₂ • p₂ + c₃ • p₃) + δ • (0 : Fin 3 → ℝ) := by
            dsimp [c₁, c₂, c₃]
            rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
              mul_div_cancel₀ _ h13_pos.ne', mul_div_cancel₀ _ h13_pos.ne',
              mul_div_cancel₀ _ h13_pos.ne']
          rw [heq]
          exact hC hp123 h_zero h13_pos.le hδ_nn (by dsimp [δ]; ring)
      rcases le_or_gt 0 (θ 1) with h1_nn | h1_neg
      · have h_eq : θ = α • ![-s, s, 0] + β • ![-s, 0, s] + γ • ![0, s, s] + δ • 0 := by
          ext k
          have hb_eq : b = θ 1 := abs_of_nonneg h1_nn
          fin_cases k
          · simp [α, β, a]; field_simp [hs_pos.ne']; ring
          · simp [α, γ, hb_eq]; field_simp [hs_pos.ne']; ring
          · simp [β, γ, c]; field_simp [hs_pos.ne']; ring
        rw [h_eq]
        exact h_comb4 _ _ _ (h_nss_alt hs_pos hs_lt) (h_ns0s hs_pos hs_lt)
          (h_0ss hs_pos hs_lt)
      · have h_eq : θ = α • ![-s, -s, 0] + β • ![-s, 0, s] + γ • ![0, -s, s] + δ • 0 := by
          ext k
          have hb_eq : b = -θ 1 := abs_of_neg h1_neg
          fin_cases k
          · dsimp [α, β, a]; field_simp [hs_pos.ne']; ring
          · dsimp [α, γ]
            have h1_neg_b : θ 1 = -b := by linarith
            rw [h1_neg_b]; field_simp [hs_pos.ne']; ring
          · dsimp [β, γ, c]; field_simp [hs_pos.ne']; ring
        rw [h_eq]
        exact h_comb4 _ _ _ (h_nss0 hs_pos hs_lt) (h_ns0s hs_pos hs_lt)
          (h_0nss hs_pos hs_lt)
    · push Not at hcab
      have hab_pos : 0 < a + b := by linarith
      have hden_pos : 0 < Real.pi - c + a + b := by linarith
      let s_min : ℝ := Real.pi * (a + b) / (Real.pi - c + a + b)
      have hsmin_gt : a + b < s_min := by
        dsimp [s_min]
        rw [lt_div_iff₀ hden_pos]
        nlinarith
      have hsmin_lt : s_min < Real.pi := by
        dsimp [s_min]
        rw [div_lt_iff₀ hden_pos]
        nlinarith [Real.pi_pos]
      let s : ℝ := (s_min + Real.pi) / 2
      have hs_gt : a + b < s := by dsimp [s]; linarith
      have hs_gt_smin : s_min < s := by dsimp [s]; linarith
      have hs_pos : 0 < s := lt_trans hab_pos hs_gt
      have hs_lt : s < Real.pi := by dsimp [s]; linarith
      let μ₁ : ℝ := a / s
      let μ₂ : ℝ := b / s
      let μ₃ : ℝ := 1 - (a + b) / s
      have hμ1 : 0 ≤ μ₁ := div_nonneg ha_pos.le hs_pos.le
      have hμ2 : 0 ≤ μ₂ := div_nonneg hb_nn hs_pos.le
      have hμ3_pos : 0 < μ₃ := by
        dsimp [μ₃]
        rw [sub_pos, div_lt_one hs_pos]
        exact hs_gt
      let d : ℝ := (c - (a + b)) / μ₃
      have hd_pos : 0 < d := div_pos (by linarith) hμ3_pos
      have hd_lt : d < Real.pi := by
        dsimp [d]
        rw [div_lt_iff₀ hμ3_pos]
        have h_mul : Real.pi * (a + b) < s * (Real.pi - c + a + b) := by
          have : s_min * (Real.pi - c + a + b) = Real.pi * (a + b) := by
            dsimp [s_min]; exact div_mul_cancel₀ _ hden_pos.ne'
          nlinarith
        have h_eq : Real.pi * μ₃ = (s * Real.pi - Real.pi * (a + b)) / s := by
          dsimp [μ₃]; field_simp [hs_pos.ne']
        rw [h_eq, lt_div_iff₀ hs_pos]
        nlinarith
      have h_comb3 : ∀ p₁ p₂ p₃ : Fin 3 → ℝ,
          p₁ ∈ convexHull ℝ U → p₂ ∈ convexHull ℝ U → p₃ ∈ convexHull ℝ U →
          μ₁ • p₁ + μ₂ • p₂ + μ₃ • p₃ ∈ convexHull ℝ U := by
        intro p₁ p₂ p₃ hp₁ hp₂ hp₃
        have h12_pos : 0 < μ₁ + μ₂ := by
          dsimp [μ₁, μ₂]; rw [← add_div]; exact div_pos hab_pos hs_pos
        have hp12 : (μ₁ / (μ₁ + μ₂)) • p₁ + (μ₂ / (μ₁ + μ₂)) • p₂ ∈ convexHull ℝ U :=
          hC hp₁ hp₂ (div_nonneg hμ1 h12_pos.le) (div_nonneg hμ2 h12_pos.le)
            (by rw [← add_div, div_self h12_pos.ne'])
        have heq : μ₁ • p₁ + μ₂ • p₂ + μ₃ • p₃ =
            (μ₁ + μ₂) • ((μ₁ / (μ₁ + μ₂)) • p₁ + (μ₂ / (μ₁ + μ₂)) • p₂) + μ₃ • p₃ := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12_pos.ne',
            mul_div_cancel₀ _ h12_pos.ne']
        rw [heq]
        refine hC hp12 hp₃ h12_pos.le hμ3_pos.le ?_
        dsimp [μ₁, μ₂, μ₃]
        ring
      rcases le_or_gt 0 (θ 1) with h1_nn | h1_neg
      · have h_eq : θ = μ₁ • ![-s, 0, s] + μ₂ • ![0, s, s] + μ₃ • ![0, 0, d] := by
          ext k
          have hb_eq : b = θ 1 := abs_of_nonneg h1_nn
          fin_cases k
          · change θ 0 = μ₁ * (-s) + μ₂ * 0 + μ₃ * 0
            dsimp [μ₁, a]; field_simp [hs_pos.ne']; ring
          · change θ 1 = μ₁ * 0 + μ₂ * s + μ₃ * 0
            dsimp [μ₂]; rw [← hb_eq]; field_simp [hs_pos.ne']; ring
          · change θ 2 = μ₁ * s + μ₂ * s + μ₃ * d
            have h1 : μ₁ * s = a := by dsimp [μ₁]; exact div_mul_cancel₀ _ hs_pos.ne'
            have h2 : μ₂ * s = b := by dsimp [μ₂]; exact div_mul_cancel₀ _ hs_pos.ne'
            have h3 : μ₃ * d = c - (a + b) := by
              dsimp [d]; exact mul_div_cancel₀ _ hμ3_pos.ne'
            have hc_eq : c = θ 2 := rfl
            linarith
        rw [h_eq]
        exact h_comb3 _ _ _ (h_ns0s hs_pos hs_lt) (h_0ss hs_pos hs_lt) (h_00d hd_pos hd_lt)
      · have h_eq : θ = μ₁ • ![-s, 0, s] + μ₂ • ![0, -s, s] + μ₃ • ![0, 0, d] := by
          ext k
          have hb_eq : b = -θ 1 := abs_of_neg h1_neg
          fin_cases k
          · change θ 0 = μ₁ * (-s) + μ₂ * 0 + μ₃ * 0
            dsimp [μ₁, a]; field_simp [hs_pos.ne']; ring
          · change θ 1 = μ₁ * 0 + μ₂ * (-s) + μ₃ * 0
            have h1_neg_b : θ 1 = -b := by linarith
            rw [h1_neg_b]; dsimp [μ₂]; field_simp [hs_pos.ne']; ring
          · change θ 2 = μ₁ * s + μ₂ * s + μ₃ * d
            have h1 : μ₁ * s = a := by dsimp [μ₁]; exact div_mul_cancel₀ _ hs_pos.ne'
            have h2 : μ₂ * s = b := by dsimp [μ₂]; exact div_mul_cancel₀ _ hs_pos.ne'
            have h3 : μ₃ * d = c - (a + b) := by
              dsimp [d]; exact mul_div_cancel₀ _ hμ3_pos.ne'
            have hc_eq : c = θ 2 := rfl
            linarith
        rw [h_eq]
        exact h_comb3 _ _ _ (h_ns0s hs_pos hs_lt) (h_0nss hs_pos hs_lt) (h_00d hd_pos hd_lt)

private lemma convexHull_ballXSeedChain3_eq :
    convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i) = ballXBase3 := by
  apply Set.Subset.antisymm
  · refine convexHull_min (fun _ hθ => ?_) convex_ballXBase3
    rw [ballXSeedChain3_union_eq] at hθ
    rcases hθ with hboch | hanti
    · exact bochnerLogBase3_subset_ballXBase3 hboch
    · rcases Set.mem_iUnion.mp hanti with ⟨σ, hσ⟩
      exact antipodalPermStrip3_subset_ballXBase3 σ hσ
  · intro θ hθ
    have h_sorted : ∀ (σ : Equiv.Perm (Fin 3)),
        θ (σ 0) ≤ θ (σ 1) → θ (σ 1) ≤ θ (σ 2) →
        θ ∈ convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i) := by
      intro σ h01 h12
      let θ' : Fin 3 → ℝ := fun k => θ (σ k)
      have hθ' : θ' ∈ ballXBase3 := ballXBase3_comp_perm σ hθ
      have h_mem' : θ' ∈ convexHull ℝ (⋃ i : Fin 13, ballXSeedChain3 i) := by
        rcases le_or_gt 0 (θ' 0 + θ' 2) with hpos | hneg
        · exact ballX_sorted_half_mem hθ' h01 h12 hpos
        · have h_neg_base : (-θ') ∈ ballXBase3 := ballXBase3_neg hθ'
          let θ'' : Fin 3 → ℝ := fun k => (-θ') (Equiv.swap 0 2 k)
          have hsw0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := rfl
          have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := rfl
          have hsw2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := rfl
          have h_neg_sort : θ'' 0 ≤ θ'' 1 ∧ θ'' 1 ≤ θ'' 2 := by
            dsimp [θ'']
            simp only [hsw0, hsw1, hsw2]
            exact ⟨by linarith, by linarith⟩
          have hθ'' : θ'' ∈ ballXBase3 := ballXBase3_comp_perm (Equiv.swap 0 2) h_neg_base
          have h_pos'' : 0 ≤ θ'' 0 + θ'' 2 := by
            dsimp [θ'']
            simp only [hsw0, hsw2]
            linarith
          have hm := ballX_sorted_half_mem hθ'' h_neg_sort.1 h_neg_sort.2 h_pos''
          have h_sw := comp_perm_mem_convexHull_ballXSeed (Equiv.swap 0 2) hm
          have h_id : (fun k => θ'' (Equiv.swap 0 2 k)) = -θ' := by
            ext k; fin_cases k <;> rfl
          rw [h_id] at h_sw
          have h_back := neg_mem_convexHull_ballXSeed h_sw
          rwa [neg_neg] at h_back
      have h_un := comp_perm_mem_convexHull_ballXSeed σ⁻¹ h_mem'
      have h_id : (fun k => θ' (σ⁻¹ k)) = θ := by ext k; dsimp [θ']; simp
      rwa [h_id] at h_un
    rcases le_total (θ 0) (θ 1) with h01 | h10
    · rcases le_total (θ 1) (θ 2) with h12 | h21
      · exact h_sorted 1 h01 h12
      · rcases le_total (θ 0) (θ 2) with h02 | h20
        · exact h_sorted (Equiv.swap 1 2) h02 h21
        · let πa : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2
          have hp0 : πa 0 = 2 := rfl
          have hp1 : πa 1 = 0 := rfl
          have hp2 : πa 2 = 1 := rfl
          exact h_sorted πa (by rw [hp0, hp1]; exact h20) (by rw [hp1, hp2]; exact h01)
    · rcases le_total (θ 0) (θ 2) with h02 | h20
      · exact h_sorted (Equiv.swap 0 1) h10 h02
      · rcases le_total (θ 1) (θ 2) with h12 | h21
        · let πb : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
          have hp0 : πb 0 = 1 := rfl
          have hp1 : πb 1 = 2 := rfl
          have hp2 : πb 2 = 0 := rfl
          exact h_sorted πb (by rw [hp0, hp1]; exact h12) (by rw [hp1, hp2]; exact h20)
        · exact h_sorted (Equiv.swap 0 2) h21 h10

private noncomputable def m5SincFun (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

private lemma m5SincFun_zero : m5SincFun 0 = 1 := ite_eq_left rfl

private lemma m5SincFun_neg (x : ℝ) : m5SincFun (-x) = m5SincFun x := by
  by_cases hx : x = 0
  · subst hx; simp [m5SincFun]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    dsimp [m5SincFun]
    rw [ite_eq_right hnx, ite_eq_right hx, Real.sin_neg, neg_div_neg_eq]

private lemma mul_m5SincFun (x : ℝ) : x * m5SincFun x = Real.sin x := by
  dsimp [m5SincFun]
  split_ifs with hx
  · simp [hx]
  · exact mul_div_cancel₀ _ hx

private lemma m5SincFun_pos_of_abs_lt_pi {x : ℝ} (hx : |x| < Real.pi) : 0 < m5SincFun x := by
  dsimp [m5SincFun]
  split_ifs with h0
  · exact zero_lt_one
  · rcases lt_or_gt_of_ne h0 with hn | hp
    · have hpos : 0 < -x := neg_pos.mpr hn
      have hlt : -x < Real.pi := (abs_lt.mp hx).1 |> fun h => by linarith
      have hsin : 0 < Real.sin (-x) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      rw [Real.sin_neg] at hsin
      exact div_pos_of_neg_of_neg (by linarith) hn
    · exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (abs_lt.mp hx).2) hp

private lemma continuous_m5SincFun : Continuous m5SincFun := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx0 : x₀ = 0
  · subst hx0
    rw [Metric.continuousAt_iff]
    intro ε hε
    have h_deriv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    rw [Real.cos_zero] at h_deriv
    rcases Metric.tendsto_nhdsWithin_nhds.mp h_deriv ε hε with ⟨δ, hδ_pos, hδ_sub⟩
    refine ⟨δ, hδ_pos, fun x hx => ?_⟩
    by_cases hx' : x = 0
    · subst hx'
      simpa [m5SincFun_zero, Real.dist_eq] using hε
    · have h_mem : x ∈ ({0} : Set ℝ)ᶜ := hx'
      have h_dist := hδ_sub h_mem hx
      have h_eq : m5SincFun x = x⁻¹ • (Real.sin (0 + x) - Real.sin 0) := by
        dsimp [m5SincFun]
        rw [ite_eq_right hx', zero_add, Real.sin_zero, sub_zero]
        ring
      rw [m5SincFun_zero, h_eq]
      exact h_dist
  · have h_ev : m5SincFun =ᶠ[𝓝 x₀] fun x => Real.sin x / x :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx0) fun x hx =>
        by dsimp [m5SincFun]; exact ite_eq_right hx
    have h_ca : ContinuousAt (fun x : ℝ => Real.sin x / x) x₀ :=
      Real.continuous_sin.continuousAt.div continuousAt_id hx0
    exact h_ca.congr h_ev.symm

private lemma m5_halfPlane_homotopy {ζ ξ : ℂ} (hζ : 0 < -ζ.im) (hξ : 0 < -ξ.im) :
    ∃ (ζLam ξLam : ℝ → ℂ) (a b g : ℝ) (rLam sLam tLam : ℝ → ℝ),
      Continuous ζLam ∧ Continuous ξLam ∧
      ζLam 1 = ζ ∧ ξLam 1 = ξ ∧
      a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      g ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        0 < rLam u ∧ 0 < sLam u ∧ 0 < tLam u ∧
        0 < -(ζLam u).im ∧ 0 < -(ξLam u).im ∧
        ζLam u = -Complex.I * ((rLam u : ℝ) : ℂ) * Complex.exp (((u * a : ℝ) : ℂ) * Complex.I) ∧
        ξLam u = -Complex.I * ((sLam u : ℝ) : ℂ) * Complex.exp (((u * b : ℝ) : ℂ) * Complex.I) ∧
        ζLam u + ξLam u = -Complex.I * ((tLam u : ℝ) : ℂ) *
          Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) := by
  let w₁ : ℂ := Complex.I * ζ
  let w₂ : ℂ := Complex.I * ξ
  let w₃ : ℂ := Complex.I * (ζ + ξ)
  have hw1_re : 0 < w₁.re := by simp [w₁, hζ]
  have hw2_re : 0 < w₂.re := by simp [w₂, hξ]
  have hw3_re : 0 < w₃.re := by simp [w₃]; linarith
  let r : ℝ := ‖w₁‖
  let s : ℝ := ‖w₂‖
  let t : ℝ := ‖w₃‖
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h => by rw [h, Complex.zero_re] at hw1_re; linarith
  have hs_pos : 0 < s := norm_pos_iff.mpr fun h => by rw [h, Complex.zero_re] at hw2_re; linarith
  have ht_pos : 0 < t := norm_pos_iff.mpr fun h => by rw [h, Complex.zero_re] at hw3_re; linarith
  let a : ℝ := w₁.arg
  let b : ℝ := w₂.arg
  let g : ℝ := w₃.arg
  have ha : a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw1_re))
  have hb : b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw2_re))
  have hg : g ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw3_re))
  have hw1_pol : w₁ = (r : ℂ) * Complex.exp ((a : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w₁).symm
  have hw2_pol : w₂ = (s : ℂ) * Complex.exp ((b : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w₂).symm
  have hw3_pol : w₃ = (t : ℂ) * Complex.exp ((g : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I w₃).symm
  have hbg_pos : 0 < m5SincFun (b - g) := m5SincFun_pos_of_abs_lt_pi (abs_lt.mpr
    ⟨by linarith [hb.1, hg.2], by linarith [hb.2, hg.1]⟩)
  have hga_pos : 0 < m5SincFun (g - a) := m5SincFun_pos_of_abs_lt_pi (abs_lt.mpr
    ⟨by linarith [hg.1, ha.2], by linarith [hg.2, ha.1]⟩)
  have h_sin_bal : r * Real.sin (a - g) + s * Real.sin (b - g) = 0 := by
    let eg : ℂ := Complex.exp (((-g : ℝ) : ℂ) * Complex.I)
    have h_eq : (w₁ + w₂) * eg = (t : ℂ) := by
      have h12 : w₁ + w₂ = w₃ := by dsimp [w₁, w₂, w₃]; ring
      rw [h12, hw3_pol]
      have heg : Complex.exp ((g : ℂ) * Complex.I) * eg = 1 := by
        dsimp [eg]; rw [← Complex.exp_add]
        have : (g : ℂ) * Complex.I + ((-g : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      rw [mul_assoc, heg, mul_one]
    have hi := congrArg Complex.im h_eq
    have he1 : w₁ * eg = (r : ℂ) * Complex.exp (((a - g : ℝ) : ℂ) * Complex.I) := by
      rw [hw1_pol, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have he2 : w₂ * eg = (s : ℂ) * Complex.exp (((b - g : ℝ) : ℂ) * Complex.I) := by
      rw [hw2_pol, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [add_mul, he1, he2, Complex.add_im] at hi
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I,
      Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] at hi
    exact hi
  let rLam : ℝ → ℝ := fun u => r * m5SincFun (u * (b - g)) / m5SincFun (b - g)
  let sLam : ℝ → ℝ := fun u => s * m5SincFun (u * (g - a)) / m5SincFun (g - a)
  let ζLam : ℝ → ℂ := fun u =>
    -Complex.I * ((rLam u : ℝ) : ℂ) * Complex.exp (((u * a : ℝ) : ℂ) * Complex.I)
  let ξLam : ℝ → ℂ := fun u =>
    -Complex.I * ((sLam u : ℝ) : ℂ) * Complex.exp (((u * b : ℝ) : ℂ) * Complex.I)
  let tLam : ℝ → ℝ := fun u =>
    ((((rLam u : ℝ) : ℂ) * Complex.exp (((u * a : ℝ) : ℂ) * Complex.I) +
      ((sLam u : ℝ) : ℂ) * Complex.exp (((u * b : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((-(u * g) : ℝ) : ℂ) * Complex.I)).re
  refine ⟨ζLam, ξLam, a, b, g, rLam, sLam, tLam, ?_, ?_, ?_, ?_, ha, hb, hg, fun u hu => ?_⟩
  · have hr_cont : Continuous rLam :=
      (continuous_const.mul
        (continuous_m5SincFun.comp (continuous_id.mul continuous_const))).div_const _
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hr_cont)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)).mul continuous_const))
  · have hs_cont : Continuous sLam :=
      (continuous_const.mul
        (continuous_m5SincFun.comp (continuous_id.mul continuous_const))).div_const _
    exact (continuous_const.mul (Complex.continuous_ofReal.comp hs_cont)).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)).mul continuous_const))
  · dsimp [ζLam, rLam]
    rw [one_mul, one_mul, mul_div_cancel_right₀ _ hbg_pos.ne', mul_assoc, ← hw1_pol]
    dsimp [w₁]
    calc -Complex.I * (Complex.I * ζ) = (-Complex.I ^ 2) * ζ := by ring
      _ = ζ := by rw [Complex.I_sq]; ring
  · dsimp [ξLam, sLam]
    rw [one_mul, one_mul, mul_div_cancel_right₀ _ hga_pos.ne', mul_assoc, ← hw2_pol]
    dsimp [w₂]
    calc -Complex.I * (Complex.I * ξ) = (-Complex.I ^ 2) * ξ := by ring
      _ = ξ := by rw [Complex.I_sq]; ring
  · have hlam_bg : |u * (b - g)| < Real.pi := by
      rw [abs_mul, abs_of_nonneg hu.1]
      have h1 : |b - g| < Real.pi := abs_lt.mpr ⟨by linarith [hb.1, hg.2], by linarith [hb.2, hg.1]⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt h1
    have hlam_ga : |u * (g - a)| < Real.pi := by
      rw [abs_mul, abs_of_nonneg hu.1]
      have h1 : |g - a| < Real.pi := abs_lt.mpr ⟨by linarith [hg.1, ha.2], by linarith [hg.2, ha.1]⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt h1
    have hrL : 0 < rLam u :=
      div_pos (mul_pos hr_pos (m5SincFun_pos_of_abs_lt_pi hlam_bg)) hbg_pos
    have hsL : 0 < sLam u :=
      div_pos (mul_pos hs_pos (m5SincFun_pos_of_abs_lt_pi hlam_ga)) hga_pos
    have h_la : u * a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp (by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt (abs_lt.mpr ha))
    have h_lb : u * b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp (by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt (abs_lt.mpr hb))
    have h_lg : u * g ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp (by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans_lt (abs_lt.mpr hg))
    have hcos_a : 0 < Real.cos (u * a) := Real.cos_pos_of_mem_Ioo h_la
    have hcos_b : 0 < Real.cos (u * b) := Real.cos_pos_of_mem_Ioo h_lb
    have hcos_g : 0 < Real.cos (u * g) := Real.cos_pos_of_mem_Ioo h_lg
    have hζ_im : 0 < -(ζLam u).im := by
      have him : -(ζLam u).im = rLam u * Real.cos (u * a) := by
        dsimp [ζLam]; rw [Complex.exp_ofReal_mul_I]
        simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
          zero_mul, sub_zero, mul_zero, one_mul, add_zero]
        ring
      rw [him]; exact mul_pos hrL hcos_a
    have hξ_im : 0 < -(ξLam u).im := by
      have him : -(ξLam u).im = sLam u * Real.cos (u * b) := by
        dsimp [ξLam]; rw [Complex.exp_ofReal_mul_I]
        simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
          zero_mul, sub_zero, mul_zero, one_mul, add_zero]
        ring
      rw [him]; exact mul_pos hsL hcos_b
    let uL : ℂ := ((rLam u : ℝ) : ℂ) * Complex.exp (((u * a : ℝ) : ℂ) * Complex.I) +
      ((sLam u : ℝ) : ℂ) * Complex.exp (((u * b : ℝ) : ℂ) * Complex.I)
    let egL : ℂ := Complex.exp (((-(u * g) : ℝ) : ℂ) * Complex.I)
    have huL_im : (uL * egL).im = 0 := by
      have he1 : ((rLam u : ℝ) : ℂ) * Complex.exp (((u * a : ℝ) : ℂ) * Complex.I) * egL =
          ((rLam u : ℝ) : ℂ) * Complex.exp (((u * (a - g) : ℝ) : ℂ) * Complex.I) := by
        dsimp [egL]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have he2 : ((sLam u : ℝ) : ℂ) * Complex.exp (((u * b : ℝ) : ℂ) * Complex.I) * egL =
          ((sLam u : ℝ) : ℂ) * Complex.exp (((u * (b - g) : ℝ) : ℂ) * Complex.I) := by
        dsimp [egL]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have him : (uL * egL).im =
          rLam u * Real.sin (u * (a - g)) + sLam u * Real.sin (u * (b - g)) := by
        dsimp [uL]; rw [add_mul, he1, he2, Complex.add_im]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I,
          Complex.add_im, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, add_zero, zero_add, mul_one]
      rw [him, ← mul_m5SincFun (u * (a - g)), ← mul_m5SincFun (u * (b - g))]
      have hsinc_ag : m5SincFun (u * (g - a)) = m5SincFun (u * (a - g)) := by
        rw [← m5SincFun_neg (u * (g - a))]; congr 1; ring
      have hsinc_ga : m5SincFun (g - a) = m5SincFun (a - g) := by
        rw [← m5SincFun_neg (g - a)]; congr 1; ring
      dsimp [rLam, sLam]
      rw [hsinc_ag, hsinc_ga]
      have hbal2 : r * ((a - g) * m5SincFun (a - g)) + s * ((b - g) * m5SincFun (b - g)) = 0 := by
        rw [mul_m5SincFun, mul_m5SincFun]; exact h_sin_bal
      have hga_ne : m5SincFun (a - g) ≠ 0 := by rw [← hsinc_ga]; exact hga_pos.ne'
      calc r * m5SincFun (u * (b - g)) / m5SincFun (b - g) *
              (u * (a - g) * m5SincFun (u * (a - g))) +
            s * m5SincFun (u * (a - g)) / m5SincFun (a - g) *
              (u * (b - g) * m5SincFun (u * (b - g)))
          = u * m5SincFun (u * (b - g)) * m5SincFun (u * (a - g)) /
              (m5SincFun (b - g) * m5SincFun (a - g)) *
              (r * ((a - g) * m5SincFun (a - g)) + s * ((b - g) * m5SincFun (b - g))) := by
            field_simp [hbg_pos.ne', hga_ne]
        _ = 0 := by rw [hbal2, mul_zero]
    have huL_re : 0 < uL.re := by
      dsimp [uL]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero,
        add_zero]
      exact add_pos (mul_pos hrL hcos_a) (mul_pos hsL hcos_b)
    have huL_eq : uL = (tLam u : ℂ) * Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) := by
      have h1 : uL * egL = (tLam u : ℂ) := Complex.ext rfl huL_im
      have h2 : egL * Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) = 1 := by
        dsimp [egL]; rw [← Complex.exp_add]
        have : ((-(u * g) : ℝ) : ℂ) * Complex.I + ((u * g : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast; ring
        rw [this, Complex.exp_zero]
      calc uL = (uL * egL) * Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) := by
            rw [mul_assoc, h2, mul_one]
        _ = (tLam u : ℂ) * Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) := by rw [h1]
    have htL : 0 < tLam u := by
      have hre := congrArg Complex.re huL_eq
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I,
        Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, mul_zero,
        add_zero] at hre
      nlinarith [huL_re, hcos_g]
    have hsum_eq : ζLam u + ξLam u = -Complex.I * ((tLam u : ℝ) : ℂ) *
        Complex.exp (((u * g : ℝ) : ℂ) * Complex.I) := by
      have hL : ζLam u + ξLam u = -Complex.I * uL := by dsimp [ζLam, ξLam, uL]; ring
      rw [hL, huL_eq]; ring
    exact ⟨hrL, hsL, htL, hζ_im, hξ_im, rfl, rfl, hsum_eq⟩

private lemma m5_cutArg_neg_mul_Ioo {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    cutArg (-((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = θ := by
  dsimp [cutArg]
  rw [neg_neg, Complex.arg_mul (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)]
  · rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
  · rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add, Complex.exp_ofReal_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩]
    exact ⟨hθ.1, hθ.2.le⟩

private lemma m5_negI_prod {r₁ r₂ θ₁ θ₂ : ℝ} :
    (-Complex.I * (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) *
      (-Complex.I * (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) =
      -(((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) := by
  calc (-Complex.I * (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) *
        (-Complex.I * (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))
      = Complex.I ^ 2 * (((r₁ * r₂ : ℝ) : ℂ) * (Complex.exp ((θ₁ : ℂ) * Complex.I) *
          Complex.exp ((θ₂ : ℂ) * Complex.I))) := by push_cast; ring
    _ = -(((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.I_sq, ← Complex.exp_add]
        have he : (θ₁ : ℂ) * Complex.I + (θ₂ : ℂ) * Complex.I =
            ((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [he]; ring

private lemma ballX_inter_tube11_to_jost {W : Fin 3 → ℂ}
    (hW_ball : W ∈ invExpMap3 '' TubeDomain ballXBase3) (hW_11 : W ∈ invariantTube11D3) :
    ∃ γ : ℝ → Fin 3 → ℂ, Continuous γ ∧ γ 1 = W ∧ γ 0 ∈ jostNegOctant3 ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        γ u ∈ (invExpMap3 '' TubeDomain ballXBase3) ∩ invariantTube11D3 := by
  have hW_cut_ball : W ∈ invariantCutDomain3 ∧ (fun k => cutArg (W k)) ∈ ballXBase3 := by
    rw [invExpMap3_tubeDomain_eq_cutArg ballXBase3_subset_logStripBase3] at hW_ball
    exact hW_ball
  rcases hW_11 with ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁, hζ₂, hξ₁, hξ₂, hW0, hW1, hW2⟩
  obtain ⟨zL₁, xL₁, a₁, b₁, g₁, rL₁, sL₁, tL₁, hz₁_c, hx₁_c, hz₁_1, hx₁_1,
      ha₁, hb₁, hg₁, hH₁⟩ := m5_halfPlane_homotopy hζ₁ hξ₁
  obtain ⟨zL₂, xL₂, a₂, b₂, g₂, rL₂, sL₂, tL₂, hz₂_c, hx₂_c, hz₂_1, hx₂_1,
      ha₂, hb₂, hg₂, hH₂⟩ := m5_halfPlane_homotopy hζ₂ hξ₂
  let γ : ℝ → Fin 3 → ℂ := fun u k =>
    if k = 0 then zL₁ u * zL₂ u
    else if k = 1 then xL₁ u * xL₂ u
    else (zL₁ u + xL₁ u) * (zL₂ u + xL₂ u)
  have hγ_cont : Continuous γ := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact hz₁_c.mul hz₂_c
    · exact hx₁_c.mul hx₂_c
    · exact (hz₁_c.add hx₁_c).mul (hz₂_c.add hx₂_c)
  have hγ1 : γ 1 = W := by
    ext k
    fin_cases k
    · change zL₁ 1 * zL₂ 1 = W 0; rw [hz₁_1, hz₂_1, hW0]
    · change xL₁ 1 * xL₂ 1 = W 1; rw [hx₁_1, hx₂_1, hW1]
    · change (zL₁ 1 + xL₁ 1) * (zL₂ 1 + xL₂ 1) = W 2; rw [hz₁_1, hx₁_1, hz₂_1, hx₂_1, hW2]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγ_all : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      γ u ∈ invariantTube11D3 ∧ (∀ k : Fin 3, cutArg (γ u k) = u * cutArg (W k)) := by
    intro u hu
    obtain ⟨hr1, hs1, ht1, hz1_im, hx1_im, hzp1, hxp1, hsum1⟩ := hH₁ u hu
    obtain ⟨hr2, hs2, ht2, hz2_im, hx2_im, hzp2, hxp2, hsum2⟩ := hH₂ u hu
    have h11 : γ u ∈ invariantTube11D3 :=
      ⟨zL₁ u, zL₂ u, xL₁ u, xL₂ u, hz1_im, hz2_im, hx1_im, hx2_im, rfl, rfl, rfl⟩
    have hγW0 : γ u 0 = -(((rL₁ u * rL₂ u : ℝ) : ℂ) *
        Complex.exp (((u * (a₁ + a₂) : ℝ) : ℂ) * Complex.I)) := by
      change zL₁ u * zL₂ u = _; rw [hzp1, hzp2, m5_negI_prod]; congr 2; congr 1; push_cast; ring
    have hγW1 : γ u 1 = -(((sL₁ u * sL₂ u : ℝ) : ℂ) *
        Complex.exp (((u * (b₁ + b₂) : ℝ) : ℂ) * Complex.I)) := by
      change xL₁ u * xL₂ u = _; rw [hxp1, hxp2, m5_negI_prod]; congr 2; congr 1; push_cast; ring
    have hγW2 : γ u 2 = -(((tL₁ u * tL₂ u : ℝ) : ℂ) *
        Complex.exp (((u * (g₁ + g₂) : ℝ) : ℂ) * Complex.I)) := by
      change (zL₁ u + xL₁ u) * (zL₂ u + xL₂ u) = _
      rw [hsum1, hsum2, m5_negI_prod]; congr 2; congr 1; push_cast; ring
    have ha12 : a₁ + a₂ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [ha₁.1, ha₂.1], by linarith [ha₁.2, ha₂.2]⟩
    have hb12 : b₁ + b₂ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hb₁.1, hb₂.1], by linarith [hb₁.2, hb₂.2]⟩
    have hg12 : g₁ + g₂ ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hg₁.1, hg₂.1], by linarith [hg₁.2, hg₂.2]⟩
    have hla12 : u * (a₁ + a₂) ∈ Set.Ioo (-Real.pi) Real.pi := by
      rcases eq_or_lt_of_le hu.1 with rfl | hp
      · simp [Real.pi_pos]
      · exact ⟨by nlinarith [ha12.1, hu.2, Real.pi_pos], by nlinarith [ha12.2, hu.2, Real.pi_pos]⟩
    have hlb12 : u * (b₁ + b₂) ∈ Set.Ioo (-Real.pi) Real.pi := by
      rcases eq_or_lt_of_le hu.1 with rfl | hp
      · simp [Real.pi_pos]
      · exact ⟨by nlinarith [hb12.1, hu.2, Real.pi_pos], by nlinarith [hb12.2, hu.2, Real.pi_pos]⟩
    have hlg12 : u * (g₁ + g₂) ∈ Set.Ioo (-Real.pi) Real.pi := by
      rcases eq_or_lt_of_le hu.1 with rfl | hp
      · simp [Real.pi_pos]
      · exact ⟨by nlinarith [hg12.1, hu.2, Real.pi_pos], by nlinarith [hg12.2, hu.2, Real.pi_pos]⟩
    have hca0 : cutArg (γ u 0) = u * (a₁ + a₂) := by
      rw [hγW0]; exact m5_cutArg_neg_mul_Ioo (mul_pos hr1 hr2) hla12
    have hca1 : cutArg (γ u 1) = u * (b₁ + b₂) := by
      rw [hγW1]; exact m5_cutArg_neg_mul_Ioo (mul_pos hs1 hs2) hlb12
    have hca2 : cutArg (γ u 2) = u * (g₁ + g₂) := by
      rw [hγW2]; exact m5_cutArg_neg_mul_Ioo (mul_pos ht1 ht2) hlg12
    refine ⟨h11, fun k => ?_⟩
    rcases m5_fin3_cases k with rfl | rfl | rfl
    · rw [hca0]
      have hW0_arg : cutArg (W 0) = a₁ + a₂ := by
        have := congrFun hγ1 0
        rw [← this]
        obtain ⟨hr1', _, _, _, _, hzp1', _, _⟩ := hH₁ 1 h1_mem
        obtain ⟨hr2', _, _, _, _, hzp2', _, _⟩ := hH₂ 1 h1_mem
        change cutArg (zL₁ 1 * zL₂ 1) = a₁ + a₂
        rw [hzp1', hzp2', m5_negI_prod]
        simp only [one_mul]
        exact m5_cutArg_neg_mul_Ioo (mul_pos hr1' hr2') ha12
      rw [hW0_arg]
    · rw [hca1]
      have hW1_arg : cutArg (W 1) = b₁ + b₂ := by
        have := congrFun hγ1 1
        rw [← this]
        obtain ⟨_, hs1', _, _, _, _, hxp1', _⟩ := hH₁ 1 h1_mem
        obtain ⟨_, hs2', _, _, _, _, hxp2', _⟩ := hH₂ 1 h1_mem
        change cutArg (xL₁ 1 * xL₂ 1) = b₁ + b₂
        rw [hxp1', hxp2', m5_negI_prod]
        simp only [one_mul]
        exact m5_cutArg_neg_mul_Ioo (mul_pos hs1' hs2') hb12
      rw [hW1_arg]
    · rw [hca2]
      have hW2_arg : cutArg (W 2) = g₁ + g₂ := by
        have := congrFun hγ1 2
        rw [← this]
        obtain ⟨_, _, ht1', _, _, _, _, hsum1'⟩ := hH₁ 1 h1_mem
        obtain ⟨_, _, ht2', _, _, _, _, hsum2'⟩ := hH₂ 1 h1_mem
        change cutArg ((zL₁ 1 + xL₁ 1) * (zL₂ 1 + xL₂ 1)) = g₁ + g₂
        rw [hsum1', hsum2', m5_negI_prod]
        simp only [one_mul]
        exact m5_cutArg_neg_mul_Ioo (mul_pos ht1' ht2') hg12
      rw [hW2_arg]
  have hγ0_jost : γ 0 ∈ jostNegOctant3 := by
    obtain ⟨h11_0, hca⟩ := hγ_all 0 h0_mem
    intro k
    have hca0 : cutArg (γ 0 k) = 0 := by rw [hca k, zero_mul]
    have hcut : γ 0 k ∉ nonnegRealRay :=
      invariantPermutedTube3_subset_invariantCutDomain3
        (by rw [invariantPermutedTube3_eq_union_perm]
            exact Set.mem_iUnion.mpr ⟨1, by
              have he : permInv3 1 (γ 0) = γ 0 := by ext t; fin_cases t <;> rfl
              rw [Set.mem_preimage, he, invariantExtendedTube3_eq_invariantTube11D3]
              exact h11_0⟩) k
    have hnorm : 0 < ‖γ 0 k‖ := norm_pos_iff.mpr (ne_zero_of_notMem_nonnegRealRay hcut)
    have hpol := eq_neg_norm_mul_exp_cutArg (γ 0 k)
    rw [hca0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hpol
    rw [hpol]
    exact ⟨by simp, by simpa using neg_lt_zero.mpr hnorm⟩
  refine ⟨γ, hγ_cont, hγ1, hγ0_jost, fun u hu => ⟨?_, (hγ_all u hu).1⟩⟩
  rw [invExpMap3_tubeDomain_eq_cutArg ballXBase3_subset_logStripBase3]
  have hcut : γ u ∈ invariantCutDomain3 :=
    invariantPermutedTube3_subset_invariantCutDomain3
      (by rw [invariantPermutedTube3_eq_union_perm]
          exact Set.mem_iUnion.mpr ⟨1, by
            have he : permInv3 1 (γ u) = γ u := by ext t; fin_cases t <;> rfl
            rw [Set.mem_preimage, he, invariantExtendedTube3_eq_invariantTube11D3]
            exact (hγ_all u hu).1⟩)
  have h_log : (fun k => cutArg (γ u k)) ∈ ballXBase3 := by
    have h0_ball : (0 : Fin 3 → ℝ) ∈ ballXBase3 :=
      ⟨fun _ => by simpa using Real.pi_pos, by simpa using Real.pi_pos⟩
    have h_eq : (fun k => cutArg (γ u k)) =
        (1 - u) • (0 : Fin 3 → ℝ) + u • (fun k => cutArg (W k)) := by
      ext k; simp [(hγ_all u hu).2 k]
    rw [h_eq]
    exact convex_ballXBase3 h0_ball hW_cut_ball.2 (by linarith [hu.2]) hu.1 (by ring)
  exact ⟨hcut, h_log⟩

private lemma isConnected_ballXInv_inter_invariantPermutedTube3 :
    IsConnected ((invExpMap3 '' TubeDomain ballXBase3) ∩ invariantPermutedTube3) := by
  let X_dom : Set (Fin 3 → ℂ) := invExpMap3 '' TubeDomain ballXBase3
  let S : Set (Fin 3 → ℂ) := X_dom ∩ invariantPermutedTube3
  have hjost_sub : jostNegOctant3 ⊆ S := fun W hW =>
    ⟨by dsimp [X_dom]
        rw [invExpMap3_tubeDomain_eq_cutArg ballXBase3_subset_logStripBase3]
        refine ⟨fun k ⟨_, hre⟩ => by linarith [(hW k).2], ?_⟩
        have h_eq : (fun k => cutArg (W k)) = 0 := by
          ext k
          dsimp [cutArg]
          have : -W k = ((- (W k).re : ℝ) : ℂ) := Complex.ext rfl (by simp [(hW k).1])
          rw [this]
          exact Complex.arg_ofReal_of_nonneg (by linarith [(hW k).2])
        rw [h_eq]
        exact ⟨fun _ => by simpa using Real.pi_pos, by simpa using Real.pi_pos⟩,
     jostNegOctant3_subset_invariantPermutedTube3 hW⟩
  have hbase_S : basePointInv3 ∈ S := hjost_sub basePointInv3_mem_jostNegOctant3
  have hjost_cc : jostNegOctant3 ⊆ connectedComponentIn S basePointInv3 :=
    convex_jostNegOctant3.isPreconnected.subset_connectedComponentIn
      basePointInv3_mem_jostNegOctant3 hjost_sub
  have hS_sub_cc : S ⊆ connectedComponentIn S basePointInv3 := by
    rintro W ⟨hW_ball, hW_perm⟩
    rw [invariantPermutedTube3_eq_union_perm] at hW_perm
    rcases Set.mem_iUnion.mp hW_perm with ⟨π, hπ_ext⟩
    change permInv3 π W ∈ invariantExtendedTube3 at hπ_ext
    rw [invariantExtendedTube3_eq_invariantTube11D3] at hπ_ext
    have hπ_ball : permInv3 π W ∈ X_dom := by
      dsimp [X_dom] at hW_ball ⊢
      rw [invExpMap3_tubeDomain_eq_cutArg ballXBase3_subset_logStripBase3] at hW_ball ⊢
      refine ⟨fun k => hW_ball.1 _, ?_⟩
      let σ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective (fun k : Fin 3 => (π (k + 2) : Fin 3) + 1)
          ((Finite.injective_iff_bijective).mp fun a b hab => by
            have := add_right_cancel hab
            have := π.injective this
            fin_cases a <;> fin_cases b <;> simp_all)
      have h_eq : (fun k => cutArg (permInv3 π W k)) = fun k => cutArg (W (σ k)) := rfl
      rw [h_eq]
      exact ballXBase3_comp_perm σ hW_ball.2
    obtain ⟨γ, hγ_cont, hγ1, hγ0, hγ_in⟩ := ballX_inter_tube11_to_jost hπ_ball hπ_ext
    let γ' : ℝ → Fin 3 → ℂ := fun u => permInv3 π⁻¹ (γ u)
    have hγ'_cont : Continuous γ' := (continuous_permInv3 π⁻¹).comp hγ_cont
    have h_id : ∀ W' : Fin 3 → ℂ, permInv3 π⁻¹ (permInv3 π W') = W' := fun W' => by
      ext k; dsimp [permInv3]
      have h1 : ∀ y : Fin 3, y + 1 + 2 = y := fun y => by fin_cases y <;> rfl
      have h2 : ∀ y : Fin 3, y + 2 + 1 = y := fun y => by fin_cases y <;> rfl
      simp only [h1, π.apply_symm_apply, h2]
    have hγ'1 : γ' 1 = W := by dsimp [γ']; rw [hγ1, h_id]
    have hγ'0_jost : γ' 0 ∈ jostNegOctant3 := fun k => hγ0 _
    have hγ'_sub : γ' '' Set.Icc (0 : ℝ) 1 ⊆ S := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨h_b, h_11⟩ := hγ_in u hu
      refine ⟨?_, ?_⟩
      · dsimp [X_dom]
        rw [invExpMap3_tubeDomain_eq_cutArg ballXBase3_subset_logStripBase3] at h_b ⊢
        refine ⟨fun k => h_b.1 _, ?_⟩
        let σ : Equiv.Perm (Fin 3) :=
          Equiv.ofBijective (fun k : Fin 3 => (π⁻¹ (k + 2) : Fin 3) + 1)
            ((Finite.injective_iff_bijective).mp fun a b hab => by
              have := add_right_cancel hab
              have := π⁻¹.injective this
              fin_cases a <;> fin_cases b <;> simp_all)
        have h_eq : (fun k => cutArg (permInv3 π⁻¹ (γ u) k)) = fun k => cutArg (γ u (σ k)) := rfl
        rw [h_eq]
        exact ballXBase3_comp_perm σ h_b.2
      · rw [invariantPermutedTube3_eq_union_perm]
        refine Set.mem_iUnion.mpr ⟨π, ?_⟩
        change permInv3 π (permInv3 π⁻¹ (γ u)) ∈ invariantExtendedTube3
        have h_id2 : permInv3 π (permInv3 π⁻¹ (γ u)) = γ u := by
          ext k; dsimp [permInv3]
          have h1 : ∀ y : Fin 3, y + 1 + 2 = y := fun y => by fin_cases y <;> rfl
          have h2 : ∀ y : Fin 3, y + 2 + 1 = y := fun y => by fin_cases y <;> rfl
          simp only [h1, π.symm_apply_apply, h2]
        rw [h_id2, invariantExtendedTube3_eq_invariantTube11D3]
        exact h_11
    have h_pre : IsPreconnected (γ' '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ' hγ'_cont.continuousOn
    have h_cc_eq : connectedComponentIn S (γ' 0) = connectedComponentIn S basePointInv3 :=
      (connectedComponentIn_eq (hjost_cc hγ'0_jost)).symm
    have h_mem_cc := h_pre.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hγ'_sub
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [hγ'1, h_cc_eq] at h_mem_cc
    exact h_mem_cc
  have hS_eq : S = connectedComponentIn S basePointInv3 :=
    Set.Subset.antisymm hS_sub_cc (connectedComponentIn_subset S basePointInv3)
  change IsConnected S
  rw [hS_eq]
  exact ⟨⟨basePointInv3, mem_connectedComponentIn hbase_S⟩, isPreconnected_connectedComponentIn⟩

theorem isOpen_m5D1Domain3 : IsOpen m5D1Domain3 :=
  isOpen_globalInvExtDomain3.union
    (isOpen_invExpMap3_tubeDomain isOpen_ballXBase3 ballXBase3_subset_logStripBase3)

theorem isConnected_m5D1Domain3 : IsConnected m5D1Domain3 := by
  have h0_mem : (0 : Fin 3 → ℝ) ∈ ballXBase3 :=
    ⟨fun _ => by simpa using Real.pi_pos, by simpa using Real.pi_pos⟩
  have hT_conn : IsConnected (TubeDomain ballXBase3) :=
    ⟨⟨0, h0_mem⟩, (convex_TubeDomain convex_ballXBase3).isPreconnected⟩
  have hX_conn : IsConnected (invExpMap3 '' TubeDomain ballXBase3) :=
    hT_conn.image invExpMap3 continuous_invExpMap3.continuousOn
  have hbase_X : basePointInv3 ∈ invExpMap3 '' TubeDomain ballXBase3 := by
    rw [invExpMap3_tubeDomain_eq_cutArg ballXBase3_subset_logStripBase3]
    exact ⟨basePointInv3_mem_bochnerInvDomain3.1,
      bochnerLogBase3_subset_ballXBase3 basePointInv3_mem_bochnerInvDomain3.2⟩
  exact ⟨⟨basePointInv3, Or.inl (Or.inl (jostNegOctant3_subset_invariantPermutedTube3
      basePointInv3_mem_jostNegOctant3))⟩,
    isConnected_globalInvExtDomain3.isPreconnected.union'
      ⟨basePointInv3, Or.inr basePointInv3_mem_bochnerInvDomain3, hbase_X⟩
      hX_conn.isPreconnected⟩

theorem isHolomorphicExtensionDomainC_globalInvExtDomain3_m5D1Domain3 :
    IsHolomorphicExtensionDomainC globalInvExtDomain3 m5D1Domain3 := by
  refine ⟨isOpen_m5D1Domain3, isConnected_m5D1Domain3, Set.subset_union_left, ?_⟩
  intro f hf
  let U : Set (Fin 3 → ℝ) := ⋃ i : Fin 13, ballXSeedChain3 i
  have hS0_ne : (ballXSeedChain3 0).Nonempty :=
    ⟨0, ⟨fun _ => by simpa using Real.pi_pos,
      fun _ _ => by simpa using Real.pi_pos, by simpa using Real.pi_pos⟩⟩
  have h_chain := isHolomorphicExtensionDomainC_tubeDomain_convexHull_fin_chain ballXSeedChain3
    isOpen_ballXSeedChain3 convex_ballXSeedChain3 ballXSeedChain3_adj_nonempty hS0_ne
  change IsHolomorphicExtensionDomainC (TubeDomain U) (TubeDomain (convexHull ℝ U)) at h_chain
  rw [convexHull_ballXSeedChain3_eq] at h_chain
  have hU_sub_ball : U ⊆ ballXBase3 := fun θ hθ => by
    dsimp [U] at hθ
    rw [ballXSeedChain3_union_eq] at hθ
    rcases hθ with hboch | hanti
    · exact bochnerLogBase3_subset_ballXBase3 hboch
    · rcases Set.mem_iUnion.mp hanti with ⟨σ, hσ⟩
      exact antipodalPermStrip3_subset_ballXBase3 σ hσ
  have hU_sub_global : invExpMap3 '' TubeDomain U ⊆ globalInvExtDomain3 := by
    rintro _ ⟨Z, hZ, rfl⟩
    change (fun k => (Z k).im) ∈ U at hZ
    dsimp [U] at hZ
    rw [ballXSeedChain3_union_eq] at hZ
    rcases hZ with hboch | hanti
    · refine Or.inr ?_
      rw [bochnerInvDomain3_eq_image_invExpMap3]
      exact ⟨Z, hboch, rfl⟩
    · rcases Set.mem_iUnion.mp hanti with ⟨σ, hσ⟩
      exact Or.inl (invExpMap3_antipodalPermStrip3_subset_invariantPermutedTube3 σ ⟨Z, hσ, rfl⟩)
  let g : (Fin 3 → ℂ) → ℂ := f ∘ invExpMap3
  have hg_diff : DifferentiableOn ℂ g (TubeDomain U) :=
    hf.comp differentiable_invExpMap3.differentiableOn fun Z hZ => hU_sub_global ⟨Z, hZ, rfl⟩
  obtain ⟨G_log, hG_log_diff, hG_log_eq⟩ := h_chain.2.2.2 g hg_diff
  let X_dom : Set (Fin 3 → ℂ) := invExpMap3 '' TubeDomain ballXBase3
  let G_B : (Fin 3 → ℂ) → ℂ := G_log ∘ invLogMap3
  have hGB_diff : DifferentiableOn ℂ G_B X_dom := by
    refine hG_log_diff.comp (differentiableOn_invLogMap3.mono fun W hW => ?_) fun W hW => ?_
    · dsimp [X_dom] at hW
      rw [invExpMap3_tubeDomain_eq_cutArg ballXBase3_subset_logStripBase3] at hW
      exact hW.1
    · dsimp [X_dom] at hW
      rw [invExpMap3_tubeDomain_eq_cutArg ballXBase3_subset_logStripBase3] at hW
      change (fun k => (Complex.log (-W k)).im) ∈ ballXBase3
      have h_im : (fun k => (Complex.log (-W k)).im) = fun k => cutArg (W k) := by
        ext k; exact Complex.log_im (-W k)
      rw [h_im]
      exact hW.2
  let U_dom : Set (Fin 3 → ℂ) := invExpMap3 '' TubeDomain U
  have hU_open : IsOpen U := isOpen_iUnion isOpen_ballXSeedChain3
  have hU_dom_open : IsOpen U_dom :=
    isOpen_invExpMap3_tubeDomain hU_open (hU_sub_ball.trans ballXBase3_subset_logStripBase3)
  have hU_dom_ne : U_dom.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := hS0_ne
    refine ⟨invExpMap3 (Complex.I • fun k => (θ₀ k : ℂ)),
      Complex.I • fun k => (θ₀ k : ℂ), ?_, rfl⟩
    change (fun k => (Complex.I * (θ₀ k : ℂ)).im) ∈ U
    have h_eq : (fun k => (Complex.I * (θ₀ k : ℂ)).im) = θ₀ := by ext k; simp
    rw [h_eq]
    exact Set.mem_iUnion.mpr ⟨0, hθ₀⟩
  have hU_dom_sub : U_dom ⊆ globalInvExtDomain3 ∩ X_dom := by
    rintro _ ⟨Z, hZ, rfl⟩
    exact ⟨hU_sub_global ⟨Z, hZ, rfl⟩, Z, hU_sub_ball hZ, rfl⟩
  have hGB_seed : Set.EqOn G_B f U_dom := by
    rintro _ ⟨Z, hZ, rfl⟩
    have hZ_strip : Z ∈ TubeDomain logStripBase3 := fun k =>
      ballXBase3_subset_logStripBase3 (hU_sub_ball hZ) k
    dsimp [G_B, Function.comp]
    rw [invLogMap3_invExpMap3 hZ_strip]
    exact hG_log_eq hZ
  have h_inter_eq_set :
      globalInvExtDomain3 ∩ X_dom = (X_dom ∩ invariantPermutedTube3) ∪ bochnerInvDomain3 := by
    ext W
    constructor
    · rintro ⟨hW_perm | hW_boch, hW_X⟩
      · exact Or.inl ⟨hW_X, hW_perm⟩
      · exact Or.inr hW_boch
    · rintro (⟨hW_X, hW_perm⟩ | hW_boch)
      · exact ⟨Or.inl hW_perm, hW_X⟩
      · refine ⟨Or.inr hW_boch, ?_⟩
        rw [bochnerInvDomain3_eq_image_invExpMap3] at hW_boch
        rcases hW_boch with ⟨Z, hZ, rfl⟩
        exact ⟨Z, bochnerLogBase3_subset_ballXBase3 hZ, rfl⟩
  have h_inter_open : IsOpen (globalInvExtDomain3 ∩ X_dom) :=
    isOpen_globalInvExtDomain3.inter
      (isOpen_invExpMap3_tubeDomain isOpen_ballXBase3 ballXBase3_subset_logStripBase3)
  have h_inter_pre : IsPreconnected (globalInvExtDomain3 ∩ X_dom) := by
    rw [h_inter_eq_set]
    exact isConnected_ballXInv_inter_invariantPermutedTube3.isPreconnected.union'
      ⟨basePointInv3, ⟨by
        dsimp [X_dom]
        rw [invExpMap3_tubeDomain_eq_cutArg ballXBase3_subset_logStripBase3]
        exact ⟨basePointInv3_mem_bochnerInvDomain3.1,
          bochnerLogBase3_subset_ballXBase3 basePointInv3_mem_bochnerInvDomain3.2⟩,
        jostNegOctant3_subset_invariantPermutedTube3 basePointInv3_mem_jostNegOctant3⟩,
        basePointInv3_mem_bochnerInvDomain3⟩
      isConnected_bochnerInvDomain3.isPreconnected
  have h_inter_eq : Set.EqOn G_B f (globalInvExtDomain3 ∩ X_dom) := by
    have h_zero : Set.EqOn (fun W => G_B W - f W) 0 (globalInvExtDomain3 ∩ X_dom) :=
      differentiableOnC_eqOn_zero_of_isPreconnected h_inter_open h_inter_pre
        ((hGB_diff.mono Set.inter_subset_right).sub (hf.mono Set.inter_subset_left))
        hU_dom_open hU_dom_sub hU_dom_ne (fun W hW => by simp [hGB_seed hW])
    intro W hW
    exact sub_eq_zero.mp (h_zero hW)
  classical
  let G : (Fin 3 → ℂ) → ℂ := fun W => if W ∈ globalInvExtDomain3 then f W else G_B W
  have hX_open : IsOpen X_dom :=
    isOpen_invExpMap3_tubeDomain isOpen_ballXBase3 ballXBase3_subset_logStripBase3
  have hG_diff : DifferentiableOn ℂ G m5D1Domain3 := by
    intro W hW
    rcases hW with hW_glob | hW_X
    · have h_da := (hf W hW_glob).differentiableAt (isOpen_globalInvExtDomain3.mem_nhds hW_glob)
      have h_ev : G =ᶠ[𝓝 W] f :=
        Filter.eventually_of_mem (isOpen_globalInvExtDomain3.mem_nhds hW_glob) fun W' hW' =>
          ite_eq_left hW'
      exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
    · have h_da := (hGB_diff W hW_X).differentiableAt (hX_open.mem_nhds hW_X)
      have h_ev : G =ᶠ[𝓝 W] G_B := by
        filter_upwards [hX_open.mem_nhds hW_X] with W' hW'
        dsimp [G]
        split_ifs with hW'_glob
        · exact (h_inter_eq ⟨hW'_glob, hW'⟩).symm
        · rfl
      exact (h_da.congr_of_eventuallyEq h_ev).differentiableWithinAt
  exact ⟨G, hG_diff, fun W hW => ite_eq_left hW⟩

theorem m5D1Domain3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ m5D1Domain3) : permInv3 π W ∈ m5D1Domain3 := by
  rcases hW with hW_glob | ⟨Z, hZ, rfl⟩
  · exact Or.inl (globalInvExtDomain3_perm_invariant π hW_glob)
  · refine Or.inr ⟨fun k => Z ((π (k + 2) : Fin 3) + 1), ?_, (permInv3_invExpMap3 π Z).symm⟩
    let σ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective (fun k : Fin 3 => (π (k + 2) : Fin 3) + 1)
        ((Finite.injective_iff_bijective).mp fun a b hab => by
          have := add_right_cancel hab
          have := π.injective this
          fin_cases a <;> fin_cases b <;> simp_all)
    exact ballXBase3_comp_perm σ hZ

theorem m5D1Domain3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ m5D1Domain3) :
    conjInv3 W ∈ m5D1Domain3 := by
  rcases hW with hW_glob | ⟨Z, hZ, rfl⟩
  · exact Or.inl (globalInvExtDomain3_conj_invariant hW_glob)
  · refine Or.inr ⟨fun k => starRingEnd ℂ (Z k), ?_, (conjInv3_invExpMap3 Z).symm⟩
    change (fun k => -(Z k).im) ∈ ballXBase3
    exact ballXBase3_neg hZ

theorem m5D1Domain3_subset_invariantCutDomain3 : m5D1Domain3 ⊆ invariantCutDomain3 := by
  rintro W (hW_glob | ⟨Z, hZ, rfl⟩)
  · exact globalInvExtDomain3_subset_invariantCutDomain3 hW_glob
  · exact invExpMap3_mem_invariantCutDomain3 fun k => ballXBase3_subset_logStripBase3 hZ k

theorem m5D1Domain3_subset_kw58Domain3 : m5D1Domain3 ⊆ kw58Domain3 :=
  holomorphicExtensionC_invariantPermutedTube3_subset_kw58Domain3
    (isHolomorphicExtensionDomainC_trans
      isHolomorphicExtensionDomainC_invariantPermutedTube3_globalInvExtDomain3
      isHolomorphicExtensionDomainC_globalInvExtDomain3_m5D1Domain3)

end

end QFT
