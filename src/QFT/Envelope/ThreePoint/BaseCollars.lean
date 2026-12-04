import QFT.Envelope.ThreePoint.SimultaneousHartogs
import QFT.Envelope.ThreePoint.KW58Explicit
import QFT.Envelope.ThreePoint.CuboctahedronTube

open scoped Topology BigOperators
open Filter

namespace QFT

noncomputable section

private lemma m5_fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma m5_fin3_add_one_add_two (x : Fin 3) : x + 1 + 2 = x := by
  fin_cases x <;> rfl

private lemma m5_fin3_add_two_add_one (x : Fin 3) : x + 2 + 1 = x := by
  fin_cases x <;> rfl

private lemma m5_permInv3_one (W : Fin 3 → ℂ) : permInv3 (1 : Equiv.Perm (Fin 3)) W = W := by
  ext k
  dsimp [permInv3]
  simp only [m5_fin3_add_two_add_one]

private lemma m5_permInv3_mul (π σ : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 (π * σ) W = permInv3 σ (permInv3 π W) := by
  ext k
  dsimp [permInv3]
  simp only [m5_fin3_add_one_add_two]

private lemma m5_permInv3_inv_left (π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 π⁻¹ (permInv3 π W) = W := by
  rw [← m5_permInv3_mul, mul_inv_cancel, m5_permInv3_one]

private lemma m5_permInv3_inv_right (π : Equiv.Perm (Fin 3)) (W : Fin 3 → ℂ) :
    permInv3 π (permInv3 π⁻¹ W) = W := by
  rw [← m5_permInv3_mul, inv_mul_cancel, m5_permInv3_one]

private lemma m5_cexp_neg_I_im_neg {α : ℝ} (h0 : 0 < α) (hpi : α < Real.pi) :
    0 < -(Complex.exp (-((α : ℂ) * Complex.I))).im := by
  have h1 : -((α : ℂ) * Complex.I) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, mul_one, Real.sin_neg, neg_neg]
  exact Real.sin_pos_of_pos_of_lt_pi h0 hpi

lemma mem_m5D1Domain3_of_invariantPermutedTube3 {W : Fin 3 → ℂ}
    (hW : W ∈ invariantPermutedTube3) : W ∈ m5D1Domain3 :=
  Or.inl (Or.inl hW)

lemma mem_m5D1Domain3_of_ballX {Z : Fin 3 → ℂ} (hZ : Z ∈ TubeDomain ballXBase3) :
    invExpMap3 Z ∈ m5D1Domain3 :=
  Or.inr ⟨Z, hZ, rfl⟩

lemma m5D1Domain3_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ}
    (hW : W ∈ m5D1Domain3) : (fun k => (c : ℂ) * W k) ∈ m5D1Domain3 := by
  rcases hW with hW_glob | ⟨Z, hZ, rfl⟩
  · exact Or.inl (globalInvExtDomain3_scale_invariant hc hW_glob)
  · refine Or.inr ⟨fun k => (Real.log c : ℂ) + Z k, ?_, ?_⟩
    · have hZ' : (fun k => (Z k).im) ∈ ballXBase3 := hZ
      change (fun k => ((Real.log c : ℂ) + Z k).im) ∈ ballXBase3
      simpa [Complex.add_im] using hZ'
    · ext k
      dsimp [invExpMap3]
      have hexp : Complex.exp (Real.log c : ℂ) = c := by
        rw [← Complex.ofReal_exp, Real.exp_log hc]
      rw [Complex.exp_add, hexp]
      ring

private lemma eq_norm_mul_exp_neg_A0 {w : ℂ} :
    w = (‖w‖ : ℂ) * Complex.exp (-(((Real.pi - cutArg w : ℝ) : ℂ) * Complex.I)) := by
  have h1 : Complex.exp (-(((Real.pi - cutArg w : ℝ) : ℂ) * Complex.I)) =
      -Complex.exp ((cutArg w : ℂ) * Complex.I) := by
    have harg : -(((Real.pi - cutArg w : ℝ) : ℂ) * Complex.I) =
        (cutArg w : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  rw [h1, mul_neg, norm_mul_exp_cutArg w, neg_neg]

theorem mem_invariantTube11D3_of_quadRoots_phase {W : Fin 3 → ℂ}
    (hW0 : W 0 ∉ nonnegRealRay) (hW1 : W 1 ∉ nonnegRealRay)
    {t₁ t₂ : ℂ} (ht1_ne : t₁ ≠ 0) (ht2_ne : t₂ ≠ 0) (φ₁ φ₂ : ℝ)
    (ht1_eq : t₁ = (‖t₁‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
    (ht2_eq : t₂ = (‖t₂‖ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I))
    (hsum : t₁ + t₂ = (W 2 - W 0 - W 1) / W 0) (hprod : t₁ * t₂ = W 1 / W 0)
    (hlo1 : max 0 φ₁ < min Real.pi (Real.pi + φ₁))
    (hlo2 : max 0 φ₂ < min Real.pi (Real.pi + φ₂))
    (hA0_lo : max 0 φ₁ + max 0 φ₂ < Real.pi - cutArg (W 0))
    (hA0_hi : Real.pi - cutArg (W 0) < min Real.pi (Real.pi + φ₁) +
      min Real.pi (Real.pi + φ₂)) :
    W ∈ invariantTube11D3 := by
  let L₁ : ℝ := max 0 φ₁
  let U₁ : ℝ := min Real.pi (Real.pi + φ₁)
  let L₂ : ℝ := max 0 φ₂
  let U₂ : ℝ := min Real.pi (Real.pi + φ₂)
  let A₀ : ℝ := Real.pi - cutArg (W 0)
  let denom : ℝ := (U₁ - L₁) + (U₂ - L₂)
  have hdenom_pos : 0 < denom := by dsimp [denom]; linarith
  let s : ℝ := (A₀ - (L₁ + L₂)) / denom
  have hs_pos : 0 < s := div_pos (by linarith) hdenom_pos
  have hs_lt : s < 1 := (div_lt_one hdenom_pos).mpr (by dsimp [denom]; linarith)
  let α₁ : ℝ := (1 - s) * L₁ + s * U₁
  let α₂ : ℝ := (1 - s) * L₂ + s * U₂
  have hα1_gt : L₁ < α₁ := by
    have h : α₁ - L₁ = s * (U₁ - L₁) := by dsimp [α₁]; ring
    linarith [mul_pos hs_pos (sub_pos.mpr hlo1)]
  have hα1_lt : α₁ < U₁ := by
    have h : U₁ - α₁ = (1 - s) * (U₁ - L₁) := by dsimp [α₁]; ring
    linarith [mul_pos (sub_pos.mpr hs_lt) (sub_pos.mpr hlo1)]
  have hα2_gt : L₂ < α₂ := by
    have h : α₂ - L₂ = s * (U₂ - L₂) := by dsimp [α₂]; ring
    linarith [mul_pos hs_pos (sub_pos.mpr hlo2)]
  have hα2_lt : α₂ < U₂ := by
    have h : U₂ - α₂ = (1 - s) * (U₂ - L₂) := by dsimp [α₂]; ring
    linarith [mul_pos (sub_pos.mpr hs_lt) (sub_pos.mpr hlo2)]
  have hα_sum : α₁ + α₂ = A₀ := by
    calc α₁ + α₂ = L₁ + L₂ + s * denom := by dsimp [α₁, α₂, denom]; ring
      _ = A₀ := by dsimp [s]; rw [div_mul_cancel₀ _ hdenom_pos.ne']; ring
  have hα1_pos : 0 < α₁ := (le_max_left 0 φ₁).trans_lt hα1_gt
  have hα1_pi : α₁ < Real.pi := hα1_lt.trans_le (min_le_left _ _)
  have hα2_pos : 0 < α₂ := (le_max_left 0 φ₂).trans_lt hα2_gt
  have hα2_pi : α₂ < Real.pi := hα2_lt.trans_le (min_le_left _ _)
  have hβ1_pos : 0 < α₁ - φ₁ := by linarith [le_max_right (0 : ℝ) φ₁]
  have hβ1_pi : α₁ - φ₁ < Real.pi := by linarith [min_le_right Real.pi (Real.pi + φ₁)]
  have hβ2_pos : 0 < α₂ - φ₂ := by linarith [le_max_right (0 : ℝ) φ₂]
  have hβ2_pi : α₂ - φ₂ < Real.pi := by linarith [min_le_right Real.pi (Real.pi + φ₂)]
  have hW0_ne : W 0 ≠ 0 := fun h => hW0 (by rw [h]; exact ⟨rfl, le_rfl⟩)
  have hW1_ne : W 1 ≠ 0 := fun h => hW1 (by rw [h]; exact ⟨rfl, le_rfl⟩)
  have hr0_pos : 0 < Real.sqrt ‖W 0‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr hW0_ne)
  let r₀ : ℝ := Real.sqrt ‖W 0‖
  let ζ₁ : ℂ := (r₀ : ℂ) * Complex.exp (-((α₁ : ℂ) * Complex.I))
  let ζ₂ : ℂ := (r₀ : ℂ) * Complex.exp (-((α₂ : ℂ) * Complex.I))
  let ξ₁ : ℂ := ζ₁ * t₁
  let ξ₂ : ℂ := ζ₂ * t₂
  have h_re_neg_im : ∀ a : ℝ, 0 < a → a < Real.pi → ∀ m : ℝ, 0 < m →
      0 < -(((m : ℂ) * Complex.exp (-((a : ℂ) * Complex.I))).im) := by
    intro a ha0 hapi m hm
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [show -(m * (Complex.exp (-((a : ℂ) * Complex.I))).im) =
        m * -(Complex.exp (-((a : ℂ) * Complex.I))).im from by ring]
    exact mul_pos hm (m5_cexp_neg_I_im_neg ha0 hapi)
  have hζ₁_im : 0 < -ζ₁.im := h_re_neg_im α₁ hα1_pos hα1_pi r₀ hr0_pos
  have hζ₂_im : 0 < -ζ₂.im := h_re_neg_im α₂ hα2_pos hα2_pi r₀ hr0_pos
  have hξ₁_eq : ξ₁ = ((r₀ * ‖t₁‖ : ℝ) : ℂ) *
      Complex.exp (-(((α₁ - φ₁ : ℝ) : ℂ) * Complex.I)) := by
    dsimp [ξ₁, ζ₁]
    nth_rw 1 [ht1_eq]
    push_cast
    calc (r₀ : ℂ) * Complex.exp (-((α₁ : ℂ) * Complex.I)) *
          ((‖t₁‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
        = (r₀ : ℂ) * (‖t₁‖ : ℂ) *
            (Complex.exp (-((α₁ : ℂ) * Complex.I)) * Complex.exp ((φ₁ : ℂ) * Complex.I)) := by
            ring
      _ = (r₀ : ℂ) * (‖t₁‖ : ℂ) * Complex.exp (-(((α₁ : ℂ) - (φ₁ : ℂ)) * Complex.I)) := by
            rw [← Complex.exp_add]
            congr 2
            ring
  have hξ₂_eq : ξ₂ = ((r₀ * ‖t₂‖ : ℝ) : ℂ) *
      Complex.exp (-(((α₂ - φ₂ : ℝ) : ℂ) * Complex.I)) := by
    dsimp [ξ₂, ζ₂]
    nth_rw 1 [ht2_eq]
    push_cast
    calc (r₀ : ℂ) * Complex.exp (-((α₂ : ℂ) * Complex.I)) *
          ((‖t₂‖ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I))
        = (r₀ : ℂ) * (‖t₂‖ : ℂ) *
            (Complex.exp (-((α₂ : ℂ) * Complex.I)) * Complex.exp ((φ₂ : ℂ) * Complex.I)) := by
            ring
      _ = (r₀ : ℂ) * (‖t₂‖ : ℂ) * Complex.exp (-(((α₂ : ℂ) - (φ₂ : ℂ)) * Complex.I)) := by
            rw [← Complex.exp_add]
            congr 2
            ring
  have hξ₁_im : 0 < -ξ₁.im := by
    rw [hξ₁_eq]
    exact h_re_neg_im (α₁ - φ₁) hβ1_pos hβ1_pi (r₀ * ‖t₁‖)
      (mul_pos hr0_pos (norm_pos_iff.mpr ht1_ne))
  have hξ₂_im : 0 < -ξ₂.im := by
    rw [hξ₂_eq]
    exact h_re_neg_im (α₂ - φ₂) hβ2_pos hβ2_pi (r₀ * ‖t₂‖)
      (mul_pos hr0_pos (norm_pos_iff.mpr ht2_ne))
  have hprod_zeta : ζ₁ * ζ₂ = W 0 := by
    dsimp [ζ₁, ζ₂]
    have hr0_sq : (r₀ : ℂ) * (r₀ : ℂ) = (‖W 0‖ : ℂ) := by
      dsimp [r₀]
      norm_cast
      exact Real.mul_self_sqrt (norm_nonneg _)
    calc ((r₀ : ℂ) * Complex.exp (-((α₁ : ℂ) * Complex.I))) *
          ((r₀ : ℂ) * Complex.exp (-((α₂ : ℂ) * Complex.I)))
        = ((r₀ : ℂ) * (r₀ : ℂ)) *
            (Complex.exp (-((α₁ : ℂ) * Complex.I)) * Complex.exp (-((α₂ : ℂ) * Complex.I))) := by
            ring
      _ = (‖W 0‖ : ℂ) * Complex.exp (-(((α₁ + α₂ : ℝ) : ℂ) * Complex.I)) := by
            rw [hr0_sq, ← Complex.exp_add]
            congr 2
            push_cast
            ring
      _ = (‖W 0‖ : ℂ) * Complex.exp (-((A₀ : ℂ) * Complex.I)) := by rw [hα_sum]
      _ = W 0 := eq_norm_mul_exp_neg_A0.symm
  refine ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁_im, hζ₂_im, hξ₁_im, hξ₂_im, hprod_zeta.symm, ?_, ?_⟩
  · change W 1 = (ζ₁ * t₁) * (ζ₂ * t₂)
    calc W 1 = W 0 * (W 1 / W 0) := by field_simp [hW0_ne]
      _ = (ζ₁ * ζ₂) * (t₁ * t₂) := by rw [hprod_zeta, hprod]
      _ = (ζ₁ * t₁) * (ζ₂ * t₂) := by ring
  · change W 2 = (ζ₁ + ζ₁ * t₁) * (ζ₂ + ζ₂ * t₂)
    calc W 2 = W 0 * (1 + (W 2 - W 0 - W 1) / W 0 + W 1 / W 0) := by
          field_simp [hW0_ne]; ring
      _ = (ζ₁ * ζ₂) * (1 + (t₁ + t₂) + t₁ * t₂) := by rw [hprod_zeta, hsum, hprod]
      _ = (ζ₁ + ζ₁ * t₁) * (ζ₂ + ζ₂ * t₂) := by ring

theorem mem_invariantTube11D3_of_quadRoots {W : Fin 3 → ℂ}
    (hW0 : W 0 ∉ nonnegRealRay) (hW1 : W 1 ∉ nonnegRealRay)
    {t₁ t₂ : ℂ} (ht1_ne : t₁ ≠ 0) (ht2_ne : t₂ ≠ 0)
    (hsum : t₁ + t₂ = (W 2 - W 0 - W 1) / W 0) (hprod : t₁ * t₂ = W 1 / W 0)
    (hlo1 : max 0 t₁.arg < min Real.pi (Real.pi + t₁.arg))
    (hlo2 : max 0 t₂.arg < min Real.pi (Real.pi + t₂.arg))
    (hA0_lo : max 0 t₁.arg + max 0 t₂.arg < Real.pi - cutArg (W 0))
    (hA0_hi : Real.pi - cutArg (W 0) < min Real.pi (Real.pi + t₁.arg) +
      min Real.pi (Real.pi + t₂.arg)) :
    W ∈ invariantTube11D3 :=
  mem_invariantTube11D3_of_quadRoots_phase hW0 hW1 ht1_ne ht2_ne t₁.arg t₂.arg
    (Complex.norm_mul_exp_arg_mul_I t₁).symm (Complex.norm_mul_exp_arg_mul_I t₂).symm
    hsum hprod hlo1 hlo2 hA0_lo hA0_hi

theorem mem_invariantPermutedTube3_of_perm_quadRoots_phase (π : Equiv.Perm (Fin 3))
    {W : Fin 3 → ℂ} (hW0 : permInv3 π W 0 ∉ nonnegRealRay)
    (hW1 : permInv3 π W 1 ∉ nonnegRealRay)
    {t₁ t₂ : ℂ} (ht1_ne : t₁ ≠ 0) (ht2_ne : t₂ ≠ 0) (φ₁ φ₂ : ℝ)
    (ht1_eq : t₁ = (‖t₁‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I))
    (ht2_eq : t₂ = (‖t₂‖ : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I))
    (hsum : t₁ + t₂ = (permInv3 π W 2 - permInv3 π W 0 - permInv3 π W 1) / permInv3 π W 0)
    (hprod : t₁ * t₂ = permInv3 π W 1 / permInv3 π W 0)
    (hlo1 : max 0 φ₁ < min Real.pi (Real.pi + φ₁))
    (hlo2 : max 0 φ₂ < min Real.pi (Real.pi + φ₂))
    (hA0_lo : max 0 φ₁ + max 0 φ₂ < Real.pi - cutArg (permInv3 π W 0))
    (hA0_hi : Real.pi - cutArg (permInv3 π W 0) <
      min Real.pi (Real.pi + φ₁) + min Real.pi (Real.pi + φ₂)) :
    W ∈ invariantPermutedTube3 := by
  have h11 : permInv3 π W ∈ invariantTube11D3 :=
    mem_invariantTube11D3_of_quadRoots_phase hW0 hW1 ht1_ne ht2_ne φ₁ φ₂ ht1_eq ht2_eq
      hsum hprod hlo1 hlo2 hA0_lo hA0_hi
  have hperm : permInv3 π W ∈ invariantPermutedTube3 :=
    invariantExtendedTube3_subset_invariantPermutedTube3
      (invariantTube11D3_subset_invariantExtendedTube3 h11)
  have hback := invariantPermutedTube3_perm_invariant π⁻¹ hperm
  rwa [m5_permInv3_inv_left] at hback

theorem mem_invariantPermutedTube3_of_perm_quadRoots (π : Equiv.Perm (Fin 3))
    {W : Fin 3 → ℂ} (hW0 : permInv3 π W 0 ∉ nonnegRealRay)
    (hW1 : permInv3 π W 1 ∉ nonnegRealRay)
    {t₁ t₂ : ℂ} (ht1_ne : t₁ ≠ 0) (ht2_ne : t₂ ≠ 0)
    (hsum : t₁ + t₂ = (permInv3 π W 2 - permInv3 π W 0 - permInv3 π W 1) / permInv3 π W 0)
    (hprod : t₁ * t₂ = permInv3 π W 1 / permInv3 π W 0)
    (hlo1 : max 0 t₁.arg < min Real.pi (Real.pi + t₁.arg))
    (hlo2 : max 0 t₂.arg < min Real.pi (Real.pi + t₂.arg))
    (hA0_lo : max 0 t₁.arg + max 0 t₂.arg < Real.pi - cutArg (permInv3 π W 0))
    (hA0_hi : Real.pi - cutArg (permInv3 π W 0) <
      min Real.pi (Real.pi + t₁.arg) + min Real.pi (Real.pi + t₂.arg)) :
    W ∈ invariantPermutedTube3 :=
  mem_invariantPermutedTube3_of_perm_quadRoots_phase π hW0 hW1 ht1_ne ht2_ne t₁.arg t₂.arg
    (Complex.norm_mul_exp_arg_mul_I t₁).symm (Complex.norm_mul_exp_arg_mul_I t₂).symm
    hsum hprod hlo1 hlo2 hA0_lo hA0_hi

theorem mem_invariantPermutedTube3_of_sqrt_strict_ineq {r₀ r₁ r₂ d : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hsqrt : Real.sqrt r₁ + Real.sqrt r₂ < Real.sqrt r₀)
    (hd0 : 0 < d) (hd_pi : d < Real.pi) :
    (fun k : Fin 3 =>
      let r := if k = 0 then r₀ else if k = 1 then r₁ else r₂
      (r : ℂ) * Complex.exp (-((d : ℂ) * Complex.I))) ∈ invariantPermutedTube3 := by
  let s₁ : ℝ := Real.sqrt r₁
  let s₂ : ℝ := Real.sqrt r₂
  have hs1 : 0 < s₁ := Real.sqrt_pos.mpr hr₁
  have hs2 : 0 < s₂ := Real.sqrt_pos.mpr hr₂
  have hs_sq : (s₁ + s₂) ^ 2 < (Real.sqrt r₀) ^ 2 :=
    sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hr₀]) hsqrt
  rw [Real.sq_sqrt hr₀.le] at hs_sq
  have hr_gap : r₁ + r₂ + 2 * s₁ * s₂ < r₀ := by
    have h1 : (s₁ + s₂) ^ 2 = s₁ ^ 2 + s₂ ^ 2 + 2 * s₁ * s₂ := by ring
    have hs1_sq : s₁ ^ 2 = r₁ := Real.sq_sqrt hr₁.le
    have hs2_sq : s₂ ^ 2 = r₂ := Real.sq_sqrt hr₂.le
    linarith
  let A₀ : ℝ := (r₀ - r₁ - r₂) / (2 * s₁ * s₂)
  have hA0_gt1 : 1 < A₀ := by
    dsimp [A₀]
    rw [one_lt_div (by positivity)]
    linarith
  let lam : ℝ := A₀ + Real.sqrt (A₀ ^ 2 - 1)
  have hdisc_pos : 0 < A₀ ^ 2 - 1 := by nlinarith
  have hlam_gt1 : 1 < lam := by
    have hs_pos : 0 < Real.sqrt (A₀ ^ 2 - 1) := Real.sqrt_pos.mpr hdisc_pos
    dsimp [lam]; linarith
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  have hlam_inv : lam + lam⁻¹ = 2 * A₀ := by
    have hprod : (A₀ + Real.sqrt (A₀ ^ 2 - 1)) * (A₀ - Real.sqrt (A₀ ^ 2 - 1)) = 1 := by
      have hsq : Real.sqrt (A₀ ^ 2 - 1) ^ 2 = A₀ ^ 2 - 1 := Real.sq_sqrt hdisc_pos.le
      nlinarith
    have hlam_def : lam = A₀ + Real.sqrt (A₀ ^ 2 - 1) := rfl
    have hinv : lam⁻¹ = A₀ - Real.sqrt (A₀ ^ 2 - 1) := inv_eq_of_mul_eq_one_right hprod
    rw [hinv, hlam_def]
    ring
  let α : ℝ := d / 2
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hα_pi : α < Real.pi := by dsimp [α]; linarith
  let ζ₁ : ℂ := (Real.sqrt (lam * r₁) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))
  let ζ₂ : ℂ := (Real.sqrt (r₁ / lam) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))
  let ξ₁ : ℂ := (Real.sqrt (r₂ / lam) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))
  let ξ₂ : ℂ := (Real.sqrt (lam * r₂) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))
  have h_re_neg_im : ∀ m : ℝ, 0 < m →
      0 < -(((m : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))).im) := fun m hm => by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [show -(m * (Complex.exp (-((α : ℂ) * Complex.I))).im) =
        m * -(Complex.exp (-((α : ℂ) * Complex.I))).im from by ring]
    exact mul_pos hm (m5_cexp_neg_I_im_neg hα0 hα_pi)
  have hζ₁_im : 0 < -ζ₁.im :=
    h_re_neg_im (Real.sqrt (lam * r₁)) (Real.sqrt_pos.mpr (mul_pos hlam_pos hr₁))
  have hζ₂_im : 0 < -ζ₂.im :=
    h_re_neg_im (Real.sqrt (r₁ / lam)) (Real.sqrt_pos.mpr (div_pos hr₁ hlam_pos))
  have hξ₁_im : 0 < -ξ₁.im :=
    h_re_neg_im (Real.sqrt (r₂ / lam)) (Real.sqrt_pos.mpr (div_pos hr₂ hlam_pos))
  have hξ₂_im : 0 < -ξ₂.im :=
    h_re_neg_im (Real.sqrt (lam * r₂)) (Real.sqrt_pos.mpr (mul_pos hlam_pos hr₂))
  have hexp_sq : Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp (-((α : ℂ) * Complex.I)) =
      Complex.exp (-((d : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 2
    dsimp [α]
    push_cast
    ring
  have hW0_eq : ζ₁ * ζ₂ = (r₁ : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)) := by
    dsimp [ζ₁, ζ₂]
    have hcoeff : Real.sqrt (lam * r₁) * Real.sqrt (r₁ / lam) = r₁ := by
      rw [← Real.sqrt_mul (mul_pos hlam_pos hr₁).le]
      have hmul : (lam * r₁) * (r₁ / lam) = r₁ ^ 2 := by field_simp [hlam_pos.ne']
      rw [hmul, Real.sqrt_sq hr₁.le]
    calc ((Real.sqrt (lam * r₁) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))) *
          ((Real.sqrt (r₁ / lam) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)))
        = ((Real.sqrt (lam * r₁) * Real.sqrt (r₁ / lam) : ℝ) : ℂ) *
            (Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp (-((α : ℂ) * Complex.I))) := by
            push_cast; ring
      _ = (r₁ : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)) := by rw [hcoeff, hexp_sq]
  have hW1_eq : ξ₁ * ξ₂ = (r₂ : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)) := by
    dsimp [ξ₁, ξ₂]
    have hcoeff : Real.sqrt (r₂ / lam) * Real.sqrt (lam * r₂) = r₂ := by
      rw [← Real.sqrt_mul (div_pos hr₂ hlam_pos).le]
      have hmul : (r₂ / lam) * (lam * r₂) = r₂ ^ 2 := by field_simp [hlam_pos.ne']
      rw [hmul, Real.sqrt_sq hr₂.le]
    calc ((Real.sqrt (r₂ / lam) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))) *
          ((Real.sqrt (lam * r₂) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)))
        = ((Real.sqrt (r₂ / lam) * Real.sqrt (lam * r₂) : ℝ) : ℂ) *
            (Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp (-((α : ℂ) * Complex.I))) := by
            push_cast; ring
      _ = (r₂ : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)) := by rw [hcoeff, hexp_sq]
  have hW2_eq : (ζ₁ + ξ₁) * (ζ₂ + ξ₂) = (r₀ : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)) := by
    dsimp [ζ₁, ζ₂, ξ₁, ξ₂]
    have hc1 : Real.sqrt (lam * r₁) * Real.sqrt (r₁ / lam) = r₁ := by
      rw [← Real.sqrt_mul (mul_pos hlam_pos hr₁).le]
      have hmul : (lam * r₁) * (r₁ / lam) = r₁ ^ 2 := by field_simp [hlam_pos.ne']
      rw [hmul, Real.sqrt_sq hr₁.le]
    have hc2 : Real.sqrt (r₂ / lam) * Real.sqrt (lam * r₂) = r₂ := by
      rw [← Real.sqrt_mul (div_pos hr₂ hlam_pos).le]
      have hmul : (r₂ / lam) * (lam * r₂) = r₂ ^ 2 := by field_simp [hlam_pos.ne']
      rw [hmul, Real.sqrt_sq hr₂.le]
    have hc3 : Real.sqrt (lam * r₁) * Real.sqrt (lam * r₂) = lam * (s₁ * s₂) := by
      have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam_pos.le
      rw [Real.sqrt_mul hlam_pos.le r₁, Real.sqrt_mul hlam_pos.le r₂]
      calc (Real.sqrt lam * Real.sqrt r₁) * (Real.sqrt lam * Real.sqrt r₂)
          = (Real.sqrt lam * Real.sqrt lam) * (Real.sqrt r₁ * Real.sqrt r₂) := by ring
        _ = lam * (s₁ * s₂) := by rw [hsq]
    have hc4 : Real.sqrt (r₂ / lam) * Real.sqrt (r₁ / lam) = lam⁻¹ * (s₁ * s₂) := by
      rw [Real.sqrt_div hr₂.le, Real.sqrt_div hr₁.le]
      have hsq_lam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam_pos.le
      dsimp [s₁, s₂]
      calc (Real.sqrt r₂ / Real.sqrt lam) * (Real.sqrt r₁ / Real.sqrt lam)
          = (Real.sqrt r₁ * Real.sqrt r₂) / (Real.sqrt lam ^ 2) := by ring
        _ = lam⁻¹ * (Real.sqrt r₁ * Real.sqrt r₂) := by rw [hsq_lam]; ring
    have hcoeff :
        (Real.sqrt (lam * r₁) + Real.sqrt (r₂ / lam)) *
          (Real.sqrt (r₁ / lam) + Real.sqrt (lam * r₂)) = r₀ := by
      calc (Real.sqrt (lam * r₁) + Real.sqrt (r₂ / lam)) *
            (Real.sqrt (r₁ / lam) + Real.sqrt (lam * r₂))
          = Real.sqrt (lam * r₁) * Real.sqrt (r₁ / lam) +
              Real.sqrt (r₂ / lam) * Real.sqrt (lam * r₂) +
              (Real.sqrt (lam * r₁) * Real.sqrt (lam * r₂) +
                Real.sqrt (r₂ / lam) * Real.sqrt (r₁ / lam)) := by ring
        _ = r₁ + r₂ + (lam + lam⁻¹) * (s₁ * s₂) := by rw [hc1, hc2, hc3, hc4]; ring
        _ = r₁ + r₂ + (2 * A₀) * (s₁ * s₂) := by rw [hlam_inv]
        _ = r₀ := by
            dsimp [A₀]
            field_simp [hs1.ne', hs2.ne']
            ring
    calc ((Real.sqrt (lam * r₁) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)) +
            (Real.sqrt (r₂ / lam) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I))) *
          ((Real.sqrt (r₁ / lam) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)) +
            (Real.sqrt (lam * r₂) : ℂ) * Complex.exp (-((α : ℂ) * Complex.I)))
        = (((Real.sqrt (lam * r₁) + Real.sqrt (r₂ / lam)) *
              (Real.sqrt (r₁ / lam) + Real.sqrt (lam * r₂)) : ℝ) : ℂ) *
            (Complex.exp (-((α : ℂ) * Complex.I)) * Complex.exp (-((α : ℂ) * Complex.I))) := by
            push_cast; ring
      _ = (r₀ : ℂ) * Complex.exp (-((d : ℂ) * Complex.I)) := by rw [hcoeff, hexp_sq]
  let W' : Fin 3 → ℂ := fun k =>
    if k = 0 then (r₁ : ℂ) * Complex.exp (-((d : ℂ) * Complex.I))
    else if k = 1 then (r₂ : ℂ) * Complex.exp (-((d : ℂ) * Complex.I))
    else (r₀ : ℂ) * Complex.exp (-((d : ℂ) * Complex.I))
  have hW'_11 : W' ∈ invariantTube11D3 :=
    ⟨ζ₁, ζ₂, ξ₁, ξ₂, hζ₁_im, hζ₂_im, hξ₁_im, hξ₂_im, hW0_eq.symm, hW1_eq.symm, hW2_eq.symm⟩
  have hW'_perm : W' ∈ invariantPermutedTube3 :=
    invariantExtendedTube3_subset_invariantPermutedTube3
      (invariantTube11D3_subset_invariantExtendedTube3 hW'_11)
  let σ : Equiv.Perm (Fin 3) :=
    ⟨![2, 0, 1], ![1, 2, 0], fun k => by fin_cases k <;> rfl, fun k => by fin_cases k <;> rfl⟩
  have hperm := invariantPermutedTube3_perm_invariant σ hW'_perm
  have heq : permInv3 σ W' = (fun k : Fin 3 =>
      let r := if k = 0 then r₀ else if k = 1 then r₁ else r₂
      (r : ℂ) * Complex.exp (-((d : ℂ) * Complex.I))) := by
    ext k
    fin_cases k <;> simp [permInv3, σ, W']
  rwa [heq] at hperm

private lemma m5_one_sub_mul_exp_I_factor (r θ : ℝ) :
    1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((θ - Real.pi) / 2 : ℝ) * Complex.I) *
        ((((1 + r) * Real.sin (θ / 2) : ℝ) : ℂ) +
          (((1 - r) * Real.cos (θ / 2) : ℝ) : ℂ) * Complex.I) := by
  have hexp_half : Complex.exp (((θ - Real.pi) / 2 : ℝ) * Complex.I) =
      -Complex.I * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    have hpi2 : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      have h1 : -((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
        Real.sin_pi_div_two]
      simp
    have hsplit : (((θ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, hpi2]
  have hexp_full : Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by
    rw [pow_two, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp_half, hexp_full, Complex.exp_ofReal_mul_I]
  set c : ℂ := ((Real.cos (θ / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (θ / 2) : ℝ) : ℂ)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; norm_cast; exact Real.cos_sq_add_sin_sq (θ / 2)
  have h_lhs : 1 - (r : ℂ) * (c + s * Complex.I) ^ 2 =
      (1 - (r : ℂ)) * c ^ 2 + (1 + (r : ℂ)) * s ^ 2 - 2 * (r : ℂ) * c * s * Complex.I := by
    calc 1 - (r : ℂ) * (c + s * Complex.I) ^ 2
        = (c ^ 2 + s ^ 2) - (r : ℂ) * (c ^ 2 + 2 * c * s * Complex.I + s ^ 2 * Complex.I ^ 2) := by
            rw [hcs]; ring
      _ = (c ^ 2 + s ^ 2) - (r : ℂ) * (c ^ 2 + 2 * c * s * Complex.I - s ^ 2) := by
            rw [Complex.I_sq]; ring
      _ = (1 - (r : ℂ)) * c ^ 2 + (1 + (r : ℂ)) * s ^ 2 - 2 * (r : ℂ) * c * s * Complex.I := by
            ring
  have h_rot : -Complex.I * (c + s * Complex.I) = s - c * Complex.I := by
    calc -Complex.I * (c + s * Complex.I) = -c * Complex.I - s * Complex.I ^ 2 := by ring
      _ = s - c * Complex.I := by rw [Complex.I_sq]; ring
  have h_rhs : -Complex.I * (c + s * Complex.I) *
        ((((1 + r) * Real.sin (θ / 2) : ℝ) : ℂ) +
          (((1 - r) * Real.cos (θ / 2) : ℝ) : ℂ) * Complex.I) =
      (1 - (r : ℂ)) * c ^ 2 + (1 + (r : ℂ)) * s ^ 2 - 2 * (r : ℂ) * c * s * Complex.I := by
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
    change -Complex.I * (c + s * Complex.I) *
      ((1 + (r : ℂ)) * s + (1 - (r : ℂ)) * c * Complex.I) = _
    rw [h_rot]
    calc (s - c * Complex.I) * ((1 + (r : ℂ)) * s + (1 - (r : ℂ)) * c * Complex.I)
        = (1 + (r : ℂ)) * s ^ 2 - (1 - (r : ℂ)) * c ^ 2 * Complex.I ^ 2 -
            2 * (r : ℂ) * c * s * Complex.I := by ring
      _ = (1 - (r : ℂ)) * c ^ 2 + (1 + (r : ℂ)) * s ^ 2 - 2 * (r : ℂ) * c * s * Complex.I := by
            rw [Complex.I_sq]; ring
  exact h_lhs.trans h_rhs.symm

private lemma m5_arg_one_sub_mul_exp_I {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Complex.arg (1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (θ - Real.pi) / 2 +
        Real.arctan (((1 - r) / (1 + r)) * (Real.cos (θ / 2) / Real.sin (θ / 2))) := by
  have hθ2 : θ / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2
  let a : ℝ := (1 + r) * Real.sin (θ / 2)
  let b : ℝ := (1 - r) * Real.cos (θ / 2)
  have ha : 0 < a := mul_pos (by linarith) hsin
  let y : ℝ := ((1 - r) / (1 + r)) * (Real.cos (θ / 2) / Real.sin (θ / 2))
  let v : ℝ := Real.arctan y
  have hy : b = a * y := by dsimp [a, b, y]; field_simp [hsin.ne', (by linarith : (1 + r) ≠ 0)]
  let R : ℝ := a * Real.sqrt (1 + y ^ 2)
  have hR_pos : 0 < R := mul_pos ha (Real.sqrt_pos.mpr (by positivity))
  have hcos_v : R * Real.cos v = a := by
    dsimp [R, v]; rw [Real.cos_arctan]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
  have hsin_v : R * Real.sin v = b := by
    dsimp [R, v]; rw [Real.sin_arctan, hy]; field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
  have hw_eq : (a : ℂ) + (b : ℂ) * Complex.I = (R : ℂ) * Complex.exp ((v : ℂ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I]
    have hc := congrArg Complex.ofReal hcos_v
    have hs := congrArg Complex.ofReal hsin_v
    push_cast at hc hs ⊢
    rw [← hc, ← hs]; ring
  let φ : ℝ := (θ - Real.pi) / 2 + v
  have hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi := by
    dsimp [φ]
    exact ⟨by linarith [hθ.1, Real.neg_pi_div_two_lt_arctan y],
      by linarith [hθ.2, Real.arctan_lt_pi_div_two y]⟩
  have h_prod : 1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      (R : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [m5_one_sub_mul_exp_I_factor r θ]
    change Complex.exp (((θ - Real.pi) / 2 : ℝ) * Complex.I) * ((a : ℂ) + (b : ℂ) * Complex.I) = _
    rw [hw_eq, ← mul_assoc, mul_comm (Complex.exp (((θ - Real.pi) / 2 : ℝ) * Complex.I)) (R : ℂ),
      mul_assoc, ← Complex.exp_add]
    congr 2; dsimp [φ]; push_cast; ring
  rw [h_prod]
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hcexp_arg : (Complex.exp ((φ : ℂ) * Complex.I)).arg = φ := by
    rw [Complex.exp_ofReal_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_cos_add_sin_mul_I ⟨hφ.1, hφ.2.le⟩
  have hmul_mem : ((R : ℂ).arg + (Complex.exp ((φ : ℂ) * Complex.I)).arg) ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hR_pos.le, zero_add, hcexp_arg]
    exact ⟨hφ.1, hφ.2.le⟩
  rw [Complex.arg_mul hR_ne (Complex.exp_ne_zero _) hmul_mem,
    Complex.arg_ofReal_of_nonneg hR_pos.le, zero_add, hcexp_arg]

def arcLogRot (a b ρ : ℝ) (u : ℂ) : ℂ :=
  (Real.pi : ℂ) * lamArc (Real.pi * (1 - (b - a))) (Real.pi * (1 + (b - a))) ρ
    (Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) * u)

def arcLogSafe (a b ρ w_sm : ℝ) (K : ℕ) (u : ℂ) : ℂ :=
  ((K : ℂ)⁻¹) * ∑ j : Fin K,
    let s := -w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)
    arcLogRot (a + s) (b - s) ρ u

lemma arcLogRot_zero (a b ρ : ℝ) :
    arcLogRot a b ρ 0 = Complex.I * (((b - a : ℝ) : ℂ) * Real.pi) := by
  dsimp [arcLogRot]
  rw [mul_zero, lamArc_zero]
  have hdiff : Real.pi * (1 + (b - a)) - Real.pi * (1 - (b - a)) = 2 * Real.pi * (b - a) := by
    ring
  rw [hdiff]
  have hpi : (2 * Real.pi * (b - a)) / (2 * Real.pi) = b - a := by
    field_simp [Real.pi_ne_zero]
  rw [hpi]
  ring

lemma arcLogSafe_zero (a b ρ w_sm : ℝ) {K : ℕ} (hK : 0 < K) :
    arcLogSafe a b ρ w_sm K 0 = Complex.I * (((b - a : ℝ) : ℂ) * Real.pi) := by
  dsimp [arcLogSafe]
  have hsum_s : ∑ j : Fin K, (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)) = 0 := by
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    have hidx : ∀ n : ℕ, 0 < n → ∑ j : Fin n, ((j : ℝ) + 1 / 2) = (n : ℝ) ^ 2 / 2 := by
      intro n hn
      have hs : ∑ j : Fin n, (j : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          push_cast
          rcases eq_or_ne m 0 with rfl | hm
          · simp
          · have ih' : ∑ x : Fin m, (x : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 :=
              ih (Nat.pos_of_ne_zero hm)
            rw [ih']
            ring
      rw [Finset.sum_add_distrib, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_div, ← Finset.mul_sum, hidx K hK]
    field_simp [hK_ne]
    ring
  have hterm : ∀ j : Fin K,
      arcLogRot (a + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
        (b - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ 0 =
        Complex.I * (((b - a - 2 * (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)) : ℝ) : ℂ) *
          Real.pi) := fun j => by
    rw [arcLogRot_zero]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum_c : (∑ j : Fin K,
      ((b - a - 2 * (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)) : ℝ) : ℂ)) =
      ((K : ℂ) * ((b - a : ℝ) : ℂ)) := by
    have hr : ∑ j : Fin K,
        (b - a - 2 * (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) = (K : ℝ) * (b - a) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_s]
      ring
    norm_cast
  rw [hsum_c]
  field_simp [hKc]

private lemma arcLogRot_norm_rot (c : ℝ) (u : ℂ) :
    ‖Complex.exp ((c : ℂ) * Complex.I) * u‖ = ‖u‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma differentiableOn_arcLogRot (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    DifferentiableOn ℂ (arcLogRot a b ρ) (Metric.ball 0 ρ⁻¹) := by
  let rot : ℂ := Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I)
  let α : ℝ := Real.pi * (1 - (b - a))
  let β : ℝ := Real.pi * (1 + (b - a))
  have hmul_diff : DifferentiableOn ℂ (fun u : ℂ => rot * u) (Metric.ball 0 ρ⁻¹) :=
    ((differentiable_const rot).mul differentiable_id).differentiableOn
  have hmap : Set.MapsTo (fun u : ℂ => rot * u) (Metric.ball 0 ρ⁻¹) (Metric.ball 0 ρ⁻¹) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢
    dsimp [rot]
    rwa [arcLogRot_norm_rot]
  have hcomp := (differentiableOn_lamArc α β hρ).comp hmul_diff hmap
  exact (differentiableOn_const (Real.pi : ℂ)).mul hcomp

lemma differentiableOn_arcLogSafe (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (w_sm : ℝ) (K : ℕ) :
    DifferentiableOn ℂ (arcLogSafe a b ρ w_sm K) (Metric.ball 0 ρ⁻¹) := by
  refine DifferentiableOn.const_mul ?_ _
  exact DifferentiableOn.fun_sum fun j _ => differentiableOn_arcLogRot _ _ hρ

lemma contDiffOn_arcLogSafe (a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (w_sm : ℝ) (K : ℕ) :
    ContDiffOn ℂ 1 (arcLogSafe a b ρ w_sm K) (Metric.ball 0 ρ⁻¹) := by
  have han : AnalyticOnNhd ℂ (arcLogSafe a b ρ w_sm K) (Metric.ball 0 ρ⁻¹) :=
    (differentiableOn_arcLogSafe a b hρ w_sm K).analyticOnNhd Metric.isOpen_ball
  intro u hu
  exact ((han u hu).contDiffAt (n := 1)).contDiffWithinAt

lemma arcLogRot_im_circleMap (a b ρ φ : ℝ) :
    (arcLogRot a b ρ (circleMap 0 1 φ)).im =
      Real.pi * (lamArc (Real.pi * (1 - (b - a))) (Real.pi * (1 + (b - a))) ρ
        (circleMap 0 1 (φ + Real.pi * (1 - a - b)))).im := by
  dsimp [arcLogRot]
  have hcirc : Complex.exp (((Real.pi * (1 - a - b) : ℝ) : ℂ) * Complex.I) * circleMap 0 1 φ =
      circleMap 0 1 (φ + Real.pi * (1 - a - b)) := by
    rw [circleMap, zero_add, Complex.ofReal_one, one_mul, circleMap, zero_add,
      Complex.ofReal_one, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hcirc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

lemma arcLogRot_im_mem_Ioo_circleMap {a b ρ : ℝ} (hab0 : 0 < b - a) (hab1 : b - a < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (φ : ℝ) :
    (arcLogRot a b ρ (circleMap 0 1 φ)).im ∈ Set.Ioo 0 Real.pi := by
  rw [arcLogRot_im_circleMap]
  have hα : 0 < Real.pi * (1 - (b - a)) := mul_pos Real.pi_pos (by linarith)
  have hαβ : Real.pi * (1 - (b - a)) < Real.pi * (1 + (b - a)) := by
    nlinarith [Real.pi_pos]
  have hβ : Real.pi * (1 + (b - a)) < 2 * Real.pi := by nlinarith [Real.pi_pos]
  have hm := lamArc_im_mem_Ioo hα hαβ hβ hρ0 hρ1 (φ + Real.pi * (1 - a - b))
  exact ⟨mul_pos Real.pi_pos hm.1, (mul_lt_iff_lt_one_right Real.pi_pos).mpr hm.2⟩

private lemma m5_mem_sphere_eq_circleMap {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    w = circleMap 0 1 w.arg := by
  have hn : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  simp only [circleMap, zero_add]
  simpa [hn] using (Complex.norm_mul_exp_arg_mul_I w).symm

lemma arcLogRot_im_mem_Ioo_closedBall {a b ρ : ℝ} (hab0 : 0 < b - a) (hab1 : b - a < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    (arcLogRot a b ρ u).im ∈ Set.Ioo 0 Real.pi := by
  have hR : 1 < ρ⁻¹ := one_lt_inv₀ hρ0 |>.mpr hρ1
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) ρ⁻¹ :=
    Metric.closedBall_subset_ball hR
  have hdiff := differentiableOn_arcLogRot a b hρ0
  have h_pos_sphere : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1),
      ‖Complex.exp (Complex.I * arcLogRot a b ρ w)‖ < 1 := by
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    rw [m5_mem_sphere_eq_circleMap hw, Complex.norm_exp, Complex.mul_re, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, Real.exp_lt_one_iff, neg_lt_zero]
    exact (arcLogRot_im_mem_Ioo_circleMap hab0 hab1 hρ0 hρ1 w.arg).1
  have h_lt_sphere : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1),
      ‖Complex.exp (-Complex.I * arcLogRot a b ρ w) * Complex.exp ((Real.pi : ℂ) * Complex.I)‖ <
        Real.exp Real.pi := by
    intro w hw
    rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    rw [m5_mem_sphere_eq_circleMap hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, neg_zero, zero_mul, Real.exp_lt_exp]
    have hlt := (arcLogRot_im_mem_Ioo_circleMap hab0 hab1 hρ0 hρ1 w.arg).2
    linarith
  have hg1 : DiffContOnCl ℂ (fun z => Complex.exp (Complex.I * arcLogRot a b ρ z))
      (Metric.ball (0 : ℂ) 1) := by
    have hd := Complex.differentiable_exp.comp_differentiableOn
      ((differentiableOn_const Complex.I).mul (hdiff.mono hsub))
    exact (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  obtain ⟨w₁, hw₁_fr, hw₁_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    Metric.isBounded_ball (Metric.nonempty_ball.mpr zero_lt_one) hg1
  have h1_lt : ‖Complex.exp (Complex.I * arcLogRot a b ρ u)‖ < 1 := by
    have hcl : u ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    exact (hw₁_max hcl).trans_lt (h_pos_sphere w₁ hw₁_fr)
  have hg2 : DiffContOnCl ℂ
      (fun z => Complex.exp (-Complex.I * arcLogRot a b ρ z) *
        Complex.exp ((Real.pi : ℂ) * Complex.I)) (Metric.ball (0 : ℂ) 1) := by
    have hd : DifferentiableOn ℂ
        (fun z => Complex.exp (-Complex.I * arcLogRot a b ρ z) *
          Complex.exp ((Real.pi : ℂ) * Complex.I)) (Metric.closedBall (0 : ℂ) 1) :=
      (Complex.differentiable_exp.comp_differentiableOn
        ((differentiableOn_const (-Complex.I)).mul (hdiff.mono hsub))).mul
        (differentiableOn_const (Complex.exp ((Real.pi : ℂ) * Complex.I)))
    exact (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  obtain ⟨w₂, hw₂_fr, hw₂_max⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    Metric.isBounded_ball (Metric.nonempty_ball.mpr zero_lt_one) hg2
  have h2_lt : ‖Complex.exp (-Complex.I * arcLogRot a b ρ u) *
      Complex.exp ((Real.pi : ℂ) * Complex.I)‖ < Real.exp Real.pi := by
    have hcl : u ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rwa [closure_ball (0 : ℂ) one_ne_zero]
    exact (hw₂_max hcl).trans_lt (h_lt_sphere w₂ hw₂_fr)
  rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Real.exp_lt_one_iff, neg_lt_zero] at h1_lt
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp, Complex.mul_re,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero, zero_mul,
    Real.exp_lt_exp] at h2_lt
  exact ⟨h1_lt, by linarith⟩

lemma arcLogSafe_im_mem_Ioo_closedBall {a b ρ w_sm : ℝ} {K : ℕ} (hK : 0 < K)
    (hw0 : 0 < w_sm) (hwb : w_sm < b - a) (hab1 : b - a + w_sm < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    (arcLogSafe a b ρ w_sm K u).im ∈ Set.Ioo 0 Real.pi := by
  dsimp [arcLogSafe]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have him : (((K : ℂ)⁻¹) * ∑ j : Fin K,
      arcLogRot (a + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
        (b - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im =
      (K : ℝ)⁻¹ * ∑ j : Fin K,
        (arcLogRot (a + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
          (b - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im := by
    have hKc : ((K : ℂ)⁻¹) = (((K : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hKc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.im_sum]
  rw [him]
  have hterm : ∀ j : Fin K,
      (arcLogRot (a + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
        (b - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im ∈ Set.Ioo 0 Real.pi := by
    intro j
    let s : ℝ := -w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)
    have hs_lo : -w_sm / 2 ≤ s := by
      dsimp [s]
      have hnn : 0 ≤ w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ) := by positivity
      linarith
    have hs_hi : s ≤ w_sm / 2 := by
      dsimp [s]
      have hj : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (j.isLt : (j : ℕ) + 1 ≤ K)
      have hdiv : w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ w_sm := by
        rw [div_le_iff₀ hK_pos]
        nlinarith [hw0, hj]
      linarith
    change (arcLogRot (a + s) (b - s) ρ u).im ∈ Set.Ioo 0 Real.pi
    exact arcLogRot_im_mem_Ioo_closedBall (by linarith) (by linarith) hρ0 hρ1 hu
  have hsum_gt : 0 < ∑ j : Fin K,
      (arcLogRot (a + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
        (b - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im :=
    Finset.sum_pos (fun j _ => (hterm j).1) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ j : Fin K,
      (arcLogRot (a + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
        (b - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).im < (K : ℝ) * Real.pi := by
    calc ∑ j : Fin K, _ < ∑ _ : Fin K, Real.pi :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun j _ => (hterm j).2
      _ = (K : ℝ) * Real.pi := by simp [Finset.card_univ, nsmul_eq_mul]
  refine ⟨mul_pos (inv_pos.mpr hK_pos) hsum_gt, ?_⟩
  rw [← div_eq_inv_mul, div_lt_iff₀ hK_pos]
  linarith

lemma arcLogRot_im_le_outside {a b ρ γ t : ℝ} (hab0 : 0 < b - a) (hab1 : b - a < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ_lo : b + γ ≤ t) (hγ_hi : t ≤ a + 1 - γ) :
    (arcLogRot a b ρ (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im ≤
      2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) := by
  have hcirc : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) =
      circleMap 0 1 (2 * Real.pi * t) := by
    simp [circleMap]
  rw [hcirc, arcLogRot_im_circleMap]
  have hα : 0 < Real.pi * (1 - (b - a)) := mul_pos Real.pi_pos (by linarith)
  have hαβ : Real.pi * (1 - (b - a)) < Real.pi * (1 + (b - a)) := by
    nlinarith [Real.pi_pos]
  have hβ : Real.pi * (1 + (b - a)) < 2 * Real.pi := by nlinarith [Real.pi_pos]
  have hg0 : 0 < 2 * Real.pi * γ := by positivity
  have hgpi : 2 * Real.pi * γ ≤ Real.pi := by nlinarith [Real.pi_pos, hγ_lo, hγ_hi, hab0]
  have hφ1 : Real.pi * (1 + (b - a)) + 2 * Real.pi * γ ≤
      2 * Real.pi * t + Real.pi * (1 - a - b) := by
    nlinarith [Real.pi_pos]
  have hφ2 : 2 * Real.pi * t + Real.pi * (1 - a - b) ≤
      Real.pi * (1 - (b - a)) + 2 * Real.pi - 2 * Real.pi * γ := by
    nlinarith [Real.pi_pos]
  have hle := lamArc_im_le_outside hα hαβ hβ hρ0 hρ1 hg0 hgpi hφ1 hφ2
  have hsin : (2 * Real.pi * γ) / 2 = Real.pi * γ := by ring
  rw [hsin] at hle
  calc Real.pi * (lamArc (Real.pi * (1 - (b - a))) (Real.pi * (1 + (b - a))) ρ
        (circleMap 0 1 (2 * Real.pi * t + Real.pi * (1 - a - b)))).im
      ≤ Real.pi * ((2 / Real.pi) * ((1 - ρ) / (1 + ρ)) * (1 / Real.sin (Real.pi * γ))) :=
        mul_le_mul_of_nonneg_left hle Real.pi_pos.le
    _ = 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) := by
        field_simp [Real.pi_ne_zero]

lemma arcLogRot_im_ge_inside {a b ρ γ t : ℝ} (hab0 : 0 < b - a) (hab1 : b - a < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ_lo : a + γ ≤ t) (hγ_hi : t ≤ b - γ) :
    Real.pi - 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) ≤
      (arcLogRot a b ρ (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im := by
  have hcirc : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) =
      circleMap 0 1 (2 * Real.pi * t) := by
    simp [circleMap]
  rw [hcirc, arcLogRot_im_circleMap]
  let α : ℝ := Real.pi * (1 - (b - a))
  let β : ℝ := Real.pi * (1 + (b - a))
  let φ : ℝ := 2 * Real.pi * t + Real.pi * (1 - a - b)
  let δ : ℝ := β - α
  let u : ℝ := φ - α
  let v : ℝ := u + 2 * Real.pi - δ
  have hu_ge : 2 * Real.pi * γ ≤ u := by dsimp [u, φ, α]; nlinarith [Real.pi_pos]
  have hu_le : u ≤ δ - 2 * Real.pi * γ := by dsimp [u, φ, α, δ, β]; nlinarith [Real.pi_pos]
  have hγ_le_half : 2 * γ ≤ b - a := by linarith
  have h2g_pi : 2 * Real.pi * γ ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hδ_lt : δ < 2 * Real.pi := by dsimp [δ, α, β]; nlinarith [Real.pi_pos]
  have hu_mem : u ∈ Set.Ioo 0 (2 * Real.pi) := by
    have hp : 0 < 2 * Real.pi * γ := by positivity
    exact ⟨hp.trans_le hu_ge, by linarith⟩
  have hv_ge : 2 * Real.pi * γ ≤ v := by dsimp [v]; linarith
  have hv_le : v ≤ 2 * Real.pi - 2 * Real.pi * γ := by dsimp [v]; linarith
  have hv_mem : v ∈ Set.Ioo 0 (2 * Real.pi) := by
    have hp : 0 < 2 * Real.pi * γ := by positivity
    exact ⟨hp.trans_le hv_ge, by linarith⟩
  have hlam_im : (lamArc α β ρ (circleMap 0 1 φ)).im =
      1 - (Real.arctan (((1 - ρ) / (1 + ρ)) * (Real.cos (u / 2) / Real.sin (u / 2))) -
        Real.arctan (((1 - ρ) / (1 + ρ)) * (Real.cos (v / 2) / Real.sin (v / 2)))) / Real.pi := by
    have hl1 : lamArc α β ρ (circleMap 0 1 φ) =
        Complex.I * (((β - α) / (2 * Real.pi) : ℝ) : ℂ) - ((1 / Real.pi : ℝ) : ℂ) *
          (Complex.log (1 - (ρ : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) -
            Complex.log (1 - (ρ : ℂ) * Complex.exp ((v : ℂ) * Complex.I))) := by
      have hc : circleMap (0 : ℂ) 1 φ = Complex.exp ((φ : ℂ) * Complex.I) := by simp [circleMap]
      have h1 : (ρ : ℂ) * circleMap 0 1 φ * Complex.exp (-((α : ℂ) * Complex.I)) =
          (ρ : ℂ) * Complex.exp ((u : ℂ) * Complex.I) := by
        rw [hc, mul_assoc, ← Complex.exp_add]; congr 2; dsimp [u]; push_cast; ring
      have h2 : (ρ : ℂ) * circleMap 0 1 φ * Complex.exp (-((β : ℂ) * Complex.I)) =
          (ρ : ℂ) * Complex.exp ((v : ℂ) * Complex.I) := by
        have hexp : Complex.exp ((v : ℂ) * Complex.I) =
            Complex.exp (((φ - β : ℝ) : ℂ) * Complex.I) := by
          have heq : (v : ℂ) * Complex.I =
              ((φ - β : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
            dsimp [v, u, δ]; push_cast; ring
          rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [hc, mul_assoc, ← Complex.exp_add, hexp]
        congr 2
        push_cast
        ring
      dsimp [lamArc]
      rw [h1, h2]
    rw [hl1]
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.log_im, mul_zero, zero_mul, add_zero, zero_add]
    rw [m5_arg_one_sub_mul_exp_I hρ0 hρ1 hu_mem, m5_arg_one_sub_mul_exp_I hρ0 hρ1 hv_mem]
    have huv : u - v = (β - α) - 2 * Real.pi := by dsimp [v, δ]; ring
    field_simp [Real.pi_ne_zero]
    linarith [huv]
  have hsin_g : 0 < Real.sin (Real.pi * γ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hγ0) (by nlinarith [Real.pi_pos])
  have h_bnd : ∀ x : ℝ, 2 * Real.pi * γ ≤ x → x ≤ 2 * Real.pi - 2 * Real.pi * γ →
      |Real.arctan (((1 - ρ) / (1 + ρ)) * (Real.cos (x / 2) / Real.sin (x / 2)))| ≤
        ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) := fun x hx1 hx2 => by
    have hsx_ge : Real.sin (Real.pi * γ) ≤ Real.sin (x / 2) := by
      rcases le_total (x / 2) (Real.pi / 2) with hl | hr
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by nlinarith [Real.pi_pos]) hl (by linarith)
      · rw [← Real.sin_pi_sub (x / 2)]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by nlinarith [Real.pi_pos]) (by linarith) (by linarith)
    have hsx_pos : 0 < Real.sin (x / 2) := hsin_g.trans_le hsx_ge
    have hc_nn : 0 ≤ (1 - ρ) / (1 + ρ) := div_nonneg (by linarith) (by linarith)
    have harctan : ∀ y : ℝ, |Real.arctan y| ≤ |y| := fun y => by
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg (Real.arctan_nonneg.mpr hy), abs_of_nonneg hy]
        calc Real.arctan y ≤ Real.tan (Real.arctan y) :=
              Real.le_tan (Real.arctan_nonneg.mpr hy) (Real.arctan_lt_pi_div_two y)
          _ = y := Real.tan_arctan y
      · rw [abs_of_nonpos (Real.arctan_le_zero.mpr hy), abs_of_nonpos hy, ← Real.arctan_neg]
        have hny : 0 ≤ -y := by linarith
        have ha' := Real.arctan_nonneg.mpr hny
        calc Real.arctan (-y) ≤ Real.tan (Real.arctan (-y)) :=
              Real.le_tan ha' (Real.arctan_lt_pi_div_two (-y))
          _ = -y := Real.tan_arctan (-y)
    calc |Real.arctan (((1 - ρ) / (1 + ρ)) * (Real.cos (x / 2) / Real.sin (x / 2)))|
        ≤ |((1 - ρ) / (1 + ρ)) * (Real.cos (x / 2) / Real.sin (x / 2))| := harctan _
      _ = (1 - ρ) / (1 + ρ) * (|Real.cos (x / 2)| / Real.sin (x / 2)) := by
          rw [abs_mul, abs_of_nonneg hc_nn, abs_div, abs_of_pos hsx_pos]
      _ ≤ (1 - ρ) / (1 + ρ) * (1 / Real.sin (Real.pi * γ)) := by
          gcongr
          exact Real.abs_cos_le_one (x / 2)
      _ = ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) := by ring
  have hbu := (abs_le.mp (h_bnd u hu_ge (by linarith))).2
  have hbv := (abs_le.mp (h_bnd v hv_ge hv_le)).1
  rw [hlam_im]
  have hsub : Real.arctan (((1 - ρ) / (1 + ρ)) * (Real.cos (u / 2) / Real.sin (u / 2))) -
      Real.arctan (((1 - ρ) / (1 + ρ)) * (Real.cos (v / 2) / Real.sin (v / 2))) ≤
      2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) := by
    rw [show 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) =
      2 * (((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ)) by ring]
    linarith
  have hmul : Real.pi * (1 -
      (Real.arctan (((1 - ρ) / (1 + ρ)) * (Real.cos (u / 2) / Real.sin (u / 2))) -
        Real.arctan (((1 - ρ) / (1 + ρ)) * (Real.cos (v / 2) / Real.sin (v / 2)))) / Real.pi) =
      Real.pi -
        (Real.arctan (((1 - ρ) / (1 + ρ)) * (Real.cos (u / 2) / Real.sin (u / 2))) -
          Real.arctan (((1 - ρ) / (1 + ρ)) * (Real.cos (v / 2) / Real.sin (v / 2)))) := by
    field_simp [Real.pi_ne_zero]
  rw [hmul]
  linarith

private lemma norm_one_sub_mul_exp_ge_sin {r θ : ℝ} (hr0 : 0 ≤ r) :
    1 - r ≤ ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
      2 * Real.sqrt r * |Real.sin (θ / 2)| ≤ ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
  have h1 : 1 - r ≤ ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    have hn : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0]
    rw [norm_one, hn] at htri
    exact htri
  have h2 : 2 * Real.sqrt r * |Real.sin (θ / 2)| ≤
      ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    have hsq_eq : ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
        (1 - r) ^ 2 + 4 * r * Real.sin (θ / 2) ^ 2 := by
      rw [Complex.exp_ofReal_mul_I, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, add_zero, sub_zero, mul_one, zero_sub]
      have hcos_sq := Real.cos_sq_add_sin_sq θ
      have hcos_half : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have h := Real.cos_two_mul (θ / 2)
        have h2t : 2 * (θ / 2) = θ := by ring
        rw [h2t] at h
        linarith [Real.cos_sq_add_sin_sq (θ / 2)]
      nlinarith [hcos_sq, hcos_half]
    have hsq_le : (2 * Real.sqrt r * |Real.sin (θ / 2)|) ^ 2 ≤
        ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 := by
      rw [hsq_eq, mul_pow, mul_pow, Real.sq_sqrt hr0, sq_abs]
      nlinarith [sq_nonneg (1 - r)]
    exact (abs_le_of_sq_le_sq' hsq_le (norm_nonneg _)).2
  exact ⟨h1, h2⟩

private lemma real_sin_abs_ge_of_dist_two_pi {θ : ℝ} {k : ℤ}
    (hlo : -Real.pi ≤ θ - (k : ℝ) * (2 * Real.pi))
    (hhi : θ - (k : ℝ) * (2 * Real.pi) ≤ Real.pi) :
    |θ - (k : ℝ) * (2 * Real.pi)| / Real.pi ≤ |Real.sin (θ / 2)| := by
  let ψ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hsin_eq : |Real.sin (θ / 2)| = Real.sin (|ψ| / 2) := by
    have hθ_eq : θ / 2 = ψ / 2 + k * Real.pi := by dsimp [ψ]; ring
    rw [hθ_eq, Real.sin_add_int_mul_pi, abs_mul, show |((-1 : ℝ) ^ k)| = 1 by simp, one_mul]
    rcases le_total 0 ψ with hψ | hψ
    · rw [abs_of_nonneg hψ, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by positivity) (by linarith))]
    · have hnp : Real.sin (ψ / 2) ≤ 0 := by
        rw [← neg_neg (ψ / 2), Real.sin_neg]
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi (x := -(ψ / 2)) (by linarith) (by linarith)]
      rw [abs_of_nonpos hψ, neg_div, Real.sin_neg, abs_of_nonpos hnp]
  rw [hsin_eq]
  have h_abs : |ψ| ≤ Real.pi := abs_le.mpr ⟨hlo, hhi⟩
  have h_le := Real.mul_le_sin (x := |ψ| / 2) (by positivity) (by linarith)
  have heq : |ψ| / Real.pi = 2 / Real.pi * (|ψ| / 2) := by ring
  rw [heq]
  exact h_le

private lemma log_div_sum_le (K : ℕ) :
    ∑ i ∈ Finset.range K, Real.log ((K : ℝ) / ((i : ℝ) + 1)) ≤ (K : ℝ) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hfact_le : ((K : ℝ) ^ K) / ((K.factorial : ℕ) : ℝ) ≤ Real.exp (K : ℝ) :=
    Real.pow_div_factorial_le_exp (K : ℝ) (Nat.cast_nonneg K) K
  have hprod_eq : ∏ i ∈ Finset.range K, ((K : ℝ) / ((i : ℝ) + 1)) =
      ((K : ℝ) ^ K) / ((K.factorial : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    exact_mod_cast (Finset.prod_range_add_one_eq_factorial K)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hpos_all : ∀ i ∈ Finset.range K, (K : ℝ) / ((i : ℝ) + 1) ≠ 0 := fun i _ =>
    div_ne_zero hK_pos.ne' (by positivity)
  rw [← Real.log_prod (f := fun i : ℕ => (K : ℝ) / ((i : ℝ) + 1)) hpos_all, hprod_eq]
  calc Real.log (((K : ℝ) ^ K) / ((K.factorial : ℕ) : ℝ)) ≤ Real.log (Real.exp (K : ℝ)) :=
        Real.log_le_log (by positivity) hfact_le
    _ = (K : ℝ) := Real.log_exp (K : ℝ)

private lemma card_filter_halfOpen_le_one {K : ℕ} {f : Fin K → ℝ} {h L : ℝ}
    (hgap : ∀ a b : Fin K, a ≠ b → h ≤ |f a - f b|) :
    (Finset.univ.filter fun j : Fin K => L ≤ f j ∧ f j < L + h).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hdiff_lt : |f a - f b| < h := by rw [abs_lt]; constructor <;> linarith
  linarith [hgap a b hab]

private lemma card_filter_openBall_le_two {K : ℕ} {f : Fin K → ℝ} {h c : ℝ}
    (hgap : ∀ a b : Fin K, a ≠ b → h ≤ |f a - f b|) :
    (Finset.univ.filter fun j : Fin K => |f j - c| < h).card ≤ 2 := by
  let S₁ := Finset.univ.filter fun j : Fin K => (c - h) ≤ f j ∧ f j < (c - h) + h
  let S₂ := Finset.univ.filter fun j : Fin K => c ≤ f j ∧ f j < c + h
  have hsub : (Finset.univ.filter fun j : Fin K => |f j - c| < h) ⊆ S₁ ∪ S₂ := by
    intro j hj
    have hj' := abs_lt.mp (Finset.mem_filter.mp hj).2
    rcases lt_or_ge (f j) c with hlt | hge
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith, by linarith⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge, by linarith⟩)
  calc (Finset.univ.filter fun j : Fin K => |f j - c| < h).card
      ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (card_filter_halfOpen_le_one hgap)
        (card_filter_halfOpen_le_one hgap)
    _ = 2 := by ring

private lemma riemann_log_avg_bound (φ₀ w_sm ρ : ℝ) {K : ℕ} (hK : 3 ≤ K)
    (hw0 : 0 < w_sm) (hw_half : w_sm ≤ 1 / 2) (hρ0 : 1 / 2 < ρ) (hρ1 : ρ < 1)
    {r_u : ℝ} (hru0 : 0 ≤ r_u) (hru1 : r_u ≤ 1)
    (hK_ge : (3 : ℝ) * |Real.log (1 - ρ)| ≤ (K : ℝ)) :
    (K : ℝ)⁻¹ * ∑ j : Fin K,
        |Real.log ‖1 - ((ρ * r_u : ℝ) : ℂ) *
          Complex.exp (((φ₀ + 2 * Real.pi * (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)) : ℝ) :
            ℂ) * Complex.I)‖| ≤ 6 + |Real.log w_sm| := by
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hK1)
  let r : ℝ := ρ * r_u
  have hr0 : 0 ≤ r := mul_nonneg (by linarith) hru0
  have hr1 : r ≤ 1 := (mul_le_of_le_one_left hru0 hρ1.le).trans hru1
  rcases le_or_gt r (1 / 2) with hr_half | hr_gt_half
  · have hterm : ∀ j : Fin K,
        |Real.log ‖1 - (r : ℂ) * Complex.exp
          (((φ₀ + 2 * Real.pi * (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)) : ℝ) : ℂ) *
            Complex.I)‖| ≤ Real.log 2 := fun j => by
      let θ := φ₀ + 2 * Real.pi * (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))
      have hge := (norm_one_sub_mul_exp_ge_sin hr0 (θ := θ)).1
      have hlo : 1 / 2 ≤ ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by linarith
      have hhi : ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 2 := by
        calc ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
            ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ = 1 + r := by
              rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg hr0]
          _ ≤ 2 := by linarith
      rw [abs_le]
      have hl1 : -Real.log 2 ≤ Real.log ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := by
        rw [← Real.log_inv]
        exact Real.log_le_log (by positivity) (by norm_num; exact hlo)
      have hl2 : Real.log ‖1 - (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ Real.log 2 :=
        Real.log_le_log (by linarith) hhi
      exact ⟨hl1, hl2⟩
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hdiv : (K : ℝ)⁻¹ * ∑ j : Fin K,
        |Real.log ‖1 - (r : ℂ) * Complex.exp
          (((φ₀ + 2 * Real.pi * (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)) : ℝ) : ℂ) *
            Complex.I)‖| ≤ Real.log 2 := by
      calc (K : ℝ)⁻¹ * ∑ j : Fin K, _ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hK_pos.le)
        _ = Real.log 2 := by field_simp [hK_pos.ne']
    have hlog2 : Real.log 2 ≤ 6 + |Real.log w_sm| := by
      have hl2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp zero_lt_two]
        linarith [Real.exp_one_gt_d9]
      linarith [abs_nonneg (Real.log w_sm)]
    exact hdiv.trans hlog2
  · let θ : ℕ → ℝ := fun j =>
      φ₀ + 2 * Real.pi * (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))
    let k₀ : ℤ := ⌊(θ 0) / (2 * Real.pi)⌋
    let h_step : ℝ := 2 * Real.pi * w_sm / (K : ℝ)
    have hh_pos : 0 < h_step := by positivity
    have hθ_step : ∀ j : ℕ, θ j = θ 0 + (j : ℝ) * h_step := fun j => by
      dsimp [θ, h_step]
      ring
    let ψ : ℕ → ℝ := fun j => θ j - (k₀ : ℝ) * (2 * Real.pi)
    have hψ0_ge : 0 ≤ ψ 0 := by
      have hk : (k₀ : ℝ) ≤ θ 0 / (2 * Real.pi) := Int.floor_le _
      have hk' := (le_div_iff₀ Real.two_pi_pos).mp hk
      dsimp [ψ]
      linarith
    have hψ0_lt : ψ 0 < 2 * Real.pi := by
      have hk : θ 0 / (2 * Real.pi) < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have hk' := (div_lt_iff₀ Real.two_pi_pos).mp hk
      dsimp [ψ]
      linarith
    have hψ_step : ∀ j : ℕ, ψ j = ψ 0 + (j : ℝ) * h_step := fun j => by
      dsimp [ψ]
      rw [hθ_step j]
      ring
    have hψ_ub : ∀ j ∈ Finset.range K, ψ j < 3 * Real.pi := fun j hj => by
      have hj_le : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      have h_inc : (j : ℝ) * h_step ≤ (K : ℝ) * h_step :=
        mul_le_mul_of_nonneg_right hj_le hh_pos.le
      have hK_eq : (K : ℝ) * h_step = 2 * Real.pi * w_sm := by
        dsimp [h_step]; field_simp [hK_pos.ne']
      have hw_pi : 2 * Real.pi * w_sm ≤ Real.pi := by nlinarith [Real.pi_pos, hw_half]
      rw [hψ_step j]
      linarith [hψ0_lt, hK_eq]
    have hstep_gap : ∀ a b : Fin K, a ≠ b → h_step ≤ |ψ a - ψ b| := fun a b hab => by
      have hab_nat : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
      have h_abs : |(a : ℝ) - (b : ℝ)| * h_step = |ψ a - ψ b| := by
        rw [← abs_of_pos hh_pos, ← abs_mul, hψ_step (a : ℕ), hψ_step (b : ℕ)]
        congr 1
        ring
      have hge1 : 1 ≤ |(a : ℝ) - (b : ℝ)| := by
        rcases lt_or_gt_of_ne hab_nat with hlt | hlt
        · have h1r : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (hlt : (a : ℕ) + 1 ≤ b)
          rw [abs_of_neg (by linarith)]; linarith
        · have h1r : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (hlt : (b : ℕ) + 1 ≤ a)
          rw [abs_of_nonneg (by linarith)]; linarith
      rw [← h_abs]; nlinarith [hh_pos]
    let m₁ : ℝ := 0
    let m₂ : ℝ := 2 * Real.pi
    let dist_to_2pi : ℕ → ℝ := fun j => min |ψ j - m₁| |ψ j - m₂|
    have hsin_lb : ∀ j ∈ Finset.range K, dist_to_2pi j / Real.pi ≤ |Real.sin (θ j / 2)| := by
      intro j hj
      have hj_ub := hψ_ub j hj
      have hj_lb : 0 ≤ ψ j := by rw [hψ_step j]; exact add_nonneg hψ0_ge (by positivity)
      rcases le_total (ψ j) Real.pi with h1 | h2
      · have hd : dist_to_2pi j ≤ |ψ j - m₁| := min_le_left _ _
        have h_eq : |ψ j - m₁| = |θ j - (k₀ : ℝ) * (2 * Real.pi)| := by dsimp [m₁, ψ]; ring_nf
        have hsin := real_sin_abs_ge_of_dist_two_pi (θ := θ j) (k := k₀)
          (by change -Real.pi ≤ ψ j; linarith) (by change ψ j ≤ Real.pi; exact h1)
        exact (div_le_div_of_nonneg_right (hd.trans_eq h_eq) Real.pi_pos.le).trans hsin
      · have hd : dist_to_2pi j ≤ |ψ j - m₂| := min_le_right _ _
        have hk1 : θ j - ((k₀ + 1 : ℤ) : ℝ) * (2 * Real.pi) = ψ j - m₂ := by
          dsimp [ψ, m₂]; push_cast; ring
        have hsin := real_sin_abs_ge_of_dist_two_pi (θ := θ j) (k := k₀ + 1)
          (by rw [hk1]; dsimp [m₂]; linarith) (by rw [hk1]; dsimp [m₂]; linarith)
        rw [hk1] at hsin
        exact (div_le_div_of_nonneg_right hd Real.pi_pos.le).trans hsin
    let bad : Finset (Fin K) := Finset.univ.filter fun j => dist_to_2pi j < h_step
    have hbad_card : bad.card ≤ 3 := by
      let f_near1 : Finset (Fin K) := Finset.univ.filter fun j : Fin K =>
        m₁ ≤ ψ j ∧ ψ j < m₁ + h_step
      let f_near2 : Finset (Fin K) := Finset.univ.filter fun j : Fin K => |ψ j - m₂| < h_step
      have hbad_sub : bad ⊆ f_near1 ∪ f_near2 := by
        intro j hj
        have hlt : dist_to_2pi j < h_step := (Finset.mem_filter.mp hj).2
        rcases min_cases |ψ j - m₁| |ψ j - m₂| with ⟨hm, _⟩ | ⟨hm, _⟩
        · have hj0 : 0 ≤ ψ j := by rw [hψ_step]; exact add_nonneg hψ0_ge (by positivity)
          have h1 : |ψ j - m₁| < h_step := by linarith
          dsimp [m₁] at h1
          rw [sub_zero, abs_of_nonneg hj0] at h1
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by dsimp [m₁]; exact ⟨hj0, by linarith⟩⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith⟩)
      have hc1 : f_near1.card ≤ 1 :=
        card_filter_halfOpen_le_one (fun a b hab => hstep_gap a b hab)
      have hc2 : f_near2.card ≤ 2 :=
        card_filter_openBall_le_two (fun a b hab => hstep_gap a b hab)
      calc bad.card ≤ (f_near1 ∪ f_near2).card := Finset.card_le_card hbad_sub
        _ ≤ f_near1.card + f_near2.card := Finset.card_union_le _ _
        _ ≤ 1 + 2 := Nat.add_le_add hc1 hc2
        _ = 3 := by ring
    let g : Fin K → ℝ := fun j => |Real.log ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖|
    have hg_bad : ∀ j ∈ bad, g j ≤ |Real.log (1 - ρ)| + Real.log 2 := fun j _ => by
      have hge := (norm_one_sub_mul_exp_ge_sin hr0 (θ := θ j)).1
      have hr_le_ρ : r ≤ ρ := mul_le_of_le_one_right (by linarith) hru1
      have hlo : 1 - ρ ≤ ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ := by linarith
      have hhi : ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ ≤ 2 := by
        calc ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖
            ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ = 1 + r := by
              rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg hr0]
          _ ≤ 2 := by linarith
      have hl1 : Real.log (1 - ρ) ≤ Real.log ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ :=
        Real.log_le_log (by linarith) hlo
      have hl2 : Real.log ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ ≤ Real.log 2 :=
        Real.log_le_log (by linarith) hhi
      have hl2_pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      have h1p_neg : Real.log (1 - ρ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      rw [abs_le]
      constructor
      · linarith [abs_of_nonpos h1p_neg]
      · linarith [abs_nonneg (Real.log (1 - ρ))]
    have hsplit : ∑ j : Fin K, g j = (∑ j ∈ bad, g j) + (∑ j ∈ Finset.univ \ bad, g j) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ bad)]
      ring
    have h_bad_sum : ∑ j ∈ bad, g j ≤ 3 * (|Real.log (1 - ρ)| + Real.log 2) := by
      calc ∑ j ∈ bad, g j ≤ ∑ _ ∈ bad, (|Real.log (1 - ρ)| + Real.log 2) :=
            Finset.sum_le_sum fun j hj => hg_bad j hj
        _ = (bad.card : ℝ) * (|Real.log (1 - ρ)| + Real.log 2) := by simp; ring
        _ ≤ 3 * (|Real.log (1 - ρ)| + Real.log 2) := by
            have hc3 : (bad.card : ℝ) ≤ 3 := by exact_mod_cast hbad_card
            gcongr
    let m_idx : Fin K → ℕ := fun j =>
      min K (min (Nat.floor (ψ j / h_step)) (Nat.floor (|ψ j - m₂| / h_step)))
    have hm_ge1 : ∀ j : Fin K, j ∉ bad → 1 ≤ m_idx j := fun j hj => by
      have hj_ge : h_step ≤ dist_to_2pi j := by
        by_contra hlt
        push Not at hlt
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      have hj_lb : 0 ≤ ψ j := by rw [hψ_step]; exact add_nonneg hψ0_ge (by positivity)
      have hm1 : 1 ≤ Nat.floor (ψ j / h_step) := by
        rw [Nat.one_le_floor_iff, le_div_iff₀ hh_pos, one_mul]
        have h1 : dist_to_2pi j ≤ |ψ j - m₁| := min_le_left _ _
        have h2 : |ψ j - m₁| = ψ j := by dsimp [m₁]; rw [sub_zero, abs_of_nonneg hj_lb]
        linarith
      have hm2 : 1 ≤ Nat.floor (|ψ j - m₂| / h_step) := by
        rw [Nat.one_le_floor_iff, le_div_iff₀ hh_pos, one_mul]
        exact hj_ge.trans (min_le_right _ _)
      exact le_min hK1 (le_min hm1 hm2)
    have hm_leK : ∀ j : Fin K, m_idx j ≤ K := fun j => min_le_left _ _
    have hg_sharp : ∀ j : Fin K, j ∉ bad →
        g j ≤ Real.log ((K : ℝ) / (m_idx j : ℝ)) - Real.log w_sm + Real.log 2 := fun j hj => by
      have hm1 := hm_ge1 j hj
      have hm_pos : (0 : ℝ) < (m_idx j : ℝ) := by exact_mod_cast hm1
      have hj_lb : 0 ≤ ψ j := by rw [hψ_step]; exact add_nonneg hψ0_ge (by positivity)
      have h_dist_ge : (m_idx j : ℝ) * h_step ≤ dist_to_2pi j := by
        have hfl1 : (m_idx j : ℝ) ≤ ψ j / h_step := by
          have hm_fl : m_idx j ≤ Nat.floor (ψ j / h_step) :=
            (min_le_right _ _).trans (min_le_left _ _)
          have hj_nn : 0 ≤ ψ j / h_step := div_nonneg hj_lb hh_pos.le
          exact (Nat.cast_le (α := ℝ).mpr hm_fl).trans (Nat.floor_le hj_nn)
        have hfl2 : (m_idx j : ℝ) ≤ |ψ j - m₂| / h_step := by
          have hm_fl : m_idx j ≤ Nat.floor (|ψ j - m₂| / h_step) :=
            (min_le_right _ _).trans (min_le_right _ _)
          exact (Nat.cast_le (α := ℝ).mpr hm_fl).trans (Nat.floor_le (by positivity))
        have h1 : (m_idx j : ℝ) * h_step ≤ |ψ j - m₁| := by
          dsimp [m₁]; rw [sub_zero, abs_of_nonneg hj_lb]
          exact (le_div_iff₀ hh_pos).mp hfl1
        have h2 : (m_idx j : ℝ) * h_step ≤ |ψ j - m₂| := (le_div_iff₀ hh_pos).mp hfl2
        exact le_min h1 h2
      have hsin_j := hsin_lb j (Finset.mem_range.mpr j.isLt)
      have h_ge_sin := (norm_one_sub_mul_exp_ge_sin hr0 (θ := θ j)).2
      have hsr_ge1 : 1 ≤ 2 * Real.sqrt r := by
        have hsqrt_ge : (1 : ℝ) / 2 < Real.sqrt r := by
          have h4 : (1 / 4 : ℝ) < r := by linarith
          rw [← Real.sqrt_one_div_four]
          exact Real.sqrt_lt_sqrt (by norm_num) h4
        linarith
      have hw_K_le : w_sm * (m_idx j : ℝ) / (K : ℝ) ≤
          ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ := by
        have hstep_div : (2 * w_sm * (m_idx j : ℝ)) / (K : ℝ) ≤ dist_to_2pi j / Real.pi := by
          have h1 : (m_idx j : ℝ) * h_step / Real.pi ≤ dist_to_2pi j / Real.pi :=
            div_le_div_of_nonneg_right h_dist_ge Real.pi_pos.le
          have h2 : (m_idx j : ℝ) * h_step / Real.pi = 2 * w_sm * (m_idx j : ℝ) / (K : ℝ) := by
            dsimp [h_step]; field_simp [Real.pi_ne_zero]
          linarith
        have hw_pos : 0 < w_sm * (m_idx j : ℝ) / (K : ℝ) := by positivity
        have hsin_ge : w_sm * (m_idx j : ℝ) / (K : ℝ) ≤ |Real.sin (θ j / 2)| := by
          have h2_le : w_sm * (m_idx j : ℝ) / (K : ℝ) ≤
              2 * w_sm * (m_idx j : ℝ) / (K : ℝ) := by
            rw [show 2 * w_sm * (m_idx j : ℝ) / (K : ℝ) =
              2 * (w_sm * (m_idx j : ℝ) / (K : ℝ)) by ring]
            linarith
          exact h2_le.trans (hstep_div.trans hsin_j)
        calc w_sm * (m_idx j : ℝ) / (K : ℝ) ≤ 1 * |Real.sin (θ j / 2)| := by linarith
          _ ≤ (2 * Real.sqrt r) * |Real.sin (θ j / 2)| :=
              mul_le_mul_of_nonneg_right hsr_ge1 (abs_nonneg _)
          _ ≤ ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ := h_ge_sin
      have hhi : ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ ≤ 2 := by
        calc ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖
            ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ = 1 + r := by
              rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg hr0]
          _ ≤ 2 := by linarith
      have hl1 : Real.log (w_sm * (m_idx j : ℝ) / (K : ℝ)) ≤
          Real.log ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ :=
        Real.log_le_log (by positivity) hw_K_le
      have hl2 : Real.log ‖1 - (r : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ ≤ Real.log 2 :=
        Real.log_le_log (by
          linarith [show (0 : ℝ) < w_sm * (m_idx j : ℝ) / (K : ℝ) by positivity]) hhi
      have hlog_div : Real.log (w_sm * (m_idx j : ℝ) / (K : ℝ)) =
          -(Real.log ((K : ℝ) / (m_idx j : ℝ)) - Real.log w_sm) := by
        rw [Real.log_div (mul_pos hw0 hm_pos).ne' hK_pos.ne', Real.log_mul hw0.ne' hm_pos.ne',
          Real.log_div hK_pos.ne' hm_pos.ne']
        ring
      rw [hlog_div] at hl1
      have hkm_nn : 0 ≤ Real.log ((K : ℝ) / (m_idx j : ℝ)) :=
        Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hm_leK j))
      have hw_np : Real.log w_sm ≤ 0 := Real.log_nonpos hw0.le (by linarith)
      rw [abs_le]
      constructor <;> linarith [Real.log_nonneg one_le_two]
    have h_fiber_card : ∀ m : ℕ, 1 ≤ m → m < K →
        (Finset.univ.filter fun j : Fin K => m_idx j = m).card ≤ 3 := fun m _ hmK => by
      let S₁ : Finset (Fin K) := Finset.univ.filter fun j : Fin K =>
        (m : ℝ) * h_step ≤ ψ j ∧ ψ j < (m : ℝ) * h_step + h_step
      let S₂ : Finset (Fin K) := Finset.univ.filter fun j : Fin K =>
        (m₂ - ((m : ℝ) + 1) * h_step) < ψ j ∧ ψ j ≤ (m₂ - (m : ℝ) * h_step)
      let S₃ : Finset (Fin K) := Finset.univ.filter fun j : Fin K =>
        (m₂ + (m : ℝ) * h_step) ≤ ψ j ∧ ψ j < (m₂ + (m : ℝ) * h_step) + h_step
      have hsub : (Finset.univ.filter fun j : Fin K => m_idx j = m) ⊆ S₁ ∪ (S₂ ∪ S₃) := by
        intro j hj
        have hmj : m_idx j = m := (Finset.mem_filter.mp hj).2
        have hm_notK : m_idx j ≠ K := fun h => hmK.ne (hmj ▸ h)
        have hmin_eq : min (Nat.floor (ψ j / h_step)) (Nat.floor (|ψ j - m₂| / h_step)) = m := by
          dsimp [m_idx] at hmj hm_notK
          omega
        rcases min_cases (Nat.floor (ψ j / h_step)) (Nat.floor (|ψ j - m₂| / h_step)) with
          ⟨h1, _⟩ | ⟨h2, _⟩
        · have hj_nn : 0 ≤ ψ j / h_step :=
            div_nonneg (by rw [hψ_step]; exact add_nonneg hψ0_ge (by positivity)) hh_pos.le
          have hmem := (Nat.floor_eq_iff hj_nn).mp (h1.symm.trans hmin_eq)
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
            (le_div_iff₀ hh_pos).mp hmem.1, by linarith [(div_lt_iff₀ hh_pos).mp hmem.2]⟩)
        · have hmem := (Nat.floor_eq_iff (a := |ψ j - m₂| / h_step) (by positivity)).mp
            (h2.symm.trans hmin_eq)
          have hm_lo : (m : ℝ) * h_step ≤ |ψ j - m₂| := (le_div_iff₀ hh_pos).mp hmem.1
          have hm_hi : |ψ j - m₂| < ((m : ℝ) + 1) * h_step := (div_lt_iff₀ hh_pos).mp hmem.2
          rcases le_total (ψ j) m₂ with hle | hge
          · rw [abs_of_nonpos (by linarith)] at hm_lo hm_hi
            exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith, by linarith⟩))
          · rw [abs_of_nonneg (by linarith)] at hm_lo hm_hi
            exact Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by linarith, by linarith⟩))
      have hc1 : S₁.card ≤ 1 :=
        card_filter_halfOpen_le_one (fun a b hab => hstep_gap a b hab)
      have hc3 : S₃.card ≤ 1 :=
        card_filter_halfOpen_le_one (fun a b hab => hstep_gap a b hab)
      have hc2 : S₂.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        by_contra hab
        have hpa := (Finset.mem_filter.mp ha).2
        have hpb := (Finset.mem_filter.mp hb).2
        have hdiff_lt : |ψ a - ψ b| < h_step := by rw [abs_lt]; constructor <;> linarith
        linarith [hstep_gap a b hab]
      calc (Finset.univ.filter fun j : Fin K => m_idx j = m).card
          ≤ (S₁ ∪ (S₂ ∪ S₃)).card := Finset.card_le_card hsub
        _ ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
        _ ≤ S₁.card + (S₂.card + S₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ 3 := by omega
    have h_good_sum : ∑ j ∈ Finset.univ \ bad, g j ≤
        (K : ℝ) * (-Real.log w_sm + Real.log 2) + 3 * (K : ℝ) := by
      let good := Finset.univ \ bad
      have h1 : ∑ j ∈ good, g j ≤
          ∑ j ∈ good, (Real.log ((K : ℝ) / (m_idx j : ℝ)) + (-Real.log w_sm + Real.log 2)) :=
        Finset.sum_le_sum fun j hj => by
          have hgj := hg_sharp j (Finset.mem_sdiff.mp hj).2
          linarith
      rw [Finset.sum_add_distrib] at h1
      have hconst_le : ∑ _ ∈ good, (-Real.log w_sm + Real.log 2) ≤
          (K : ℝ) * (-Real.log w_sm + Real.log 2) := by
        have hc : (good.card : ℝ) ≤ (K : ℝ) := by
          have hsub : good.card ≤ (Finset.univ : Finset (Fin K)).card :=
            Finset.card_le_card Finset.sdiff_subset
          simpa using (Nat.cast_le (α := ℝ).mpr hsub)
        have hw_np : Real.log w_sm ≤ 0 := Real.log_nonpos hw0.le (by linarith)
        have hnn : 0 ≤ -Real.log w_sm + Real.log 2 := by linarith [Real.log_nonneg one_le_two]
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc hnn
      have hlog_sum : ∑ j ∈ good, Real.log ((K : ℝ) / (m_idx j : ℝ)) ≤ 3 * (K : ℝ) := by
        have h_by_fib : ∑ j ∈ good, Real.log ((K : ℝ) / (m_idx j : ℝ)) ≤
            ∑ m ∈ Finset.Icc 1 K,
              ((Finset.univ.filter fun j : Fin K => m_idx j = m).card : ℝ) *
                Real.log ((K : ℝ) / (m : ℝ)) := by
          have h_eq : ∑ m ∈ Finset.Icc 1 K,
              ∑ j ∈ good.filter (fun j => m_idx j = m), Real.log ((K : ℝ) / (m_idx j : ℝ)) =
              ∑ j ∈ good, Real.log ((K : ℝ) / (m_idx j : ℝ)) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := m_idx) (t := Finset.Icc 1 K)]
            intro j hj
            exact Finset.mem_Icc.mpr ⟨hm_ge1 j (Finset.mem_sdiff.mp hj).2, hm_leK j⟩
          rw [← h_eq]
          refine Finset.sum_le_sum fun m hm => ?_
          have hcongr : ∑ j ∈ good.filter (fun j => m_idx j = m),
              Real.log ((K : ℝ) / (m_idx j : ℝ)) =
              ((good.filter (fun j => m_idx j = m)).card : ℝ) * Real.log ((K : ℝ) / (m : ℝ)) := by
            rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2],
              Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          have hm_mem := Finset.mem_Icc.mp hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_mem.1
          have hlog_nn : 0 ≤ Real.log ((K : ℝ) / (m : ℝ)) :=
            Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hm_mem.2))
          have hcard_le : (good.filter (fun j => m_idx j = m)).card ≤
              (Finset.univ.filter fun j : Fin K => m_idx j = m).card :=
            Finset.card_le_card fun j hj =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlog_nn
        have h_term_le : ∑ m ∈ Finset.Icc 1 K,
              ((Finset.univ.filter fun j : Fin K => m_idx j = m).card : ℝ) *
                Real.log ((K : ℝ) / (m : ℝ)) ≤
            3 * ∑ m ∈ Finset.Icc 1 K, Real.log ((K : ℝ) / (m : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_mem := Finset.mem_Icc.mp hm
          rcases eq_or_lt_of_le hm_mem.2 with rfl | hm_lt
          · simp [div_self hK_pos.ne']
          · have hcard := h_fiber_card m hm_mem.1 hm_lt
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_mem.1
            have hlog_nn : 0 ≤ Real.log ((K : ℝ) / (m : ℝ)) :=
              Real.log_nonneg ((one_le_div hm_pos).mpr (by exact_mod_cast hm_lt.le))
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nn
        have h_icc_eq : ∑ m ∈ Finset.Icc 1 K, Real.log ((K : ℝ) / (m : ℝ)) =
            ∑ i ∈ Finset.range K, Real.log ((K : ℝ) / ((i : ℝ) + 1)) := by
          have h_nat : Finset.Icc 1 K = (Finset.range K).map ⟨Nat.succ, Nat.succ_injective⟩ := by
            ext m
            simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨hm1, hmK⟩; exact ⟨m - 1, by omega, by omega⟩
            · rintro ⟨i, hi, rfl⟩; omega
          rw [h_nat, Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ => by simp [Nat.cast_succ]
        rw [h_icc_eq] at h_term_le
        have hk_sum := log_div_sum_le K
        linarith
      linarith
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp zero_lt_two]
      linarith [Real.exp_one_gt_d9]
    have h_abs_w : -Real.log w_sm = |Real.log w_sm| := by
      have hw_np : Real.log w_sm ≤ 0 := Real.log_nonpos hw0.le (by linarith)
      rw [abs_of_nonpos hw_np]
    have h_bad_le_K : (3 : ℝ) * (|Real.log (1 - ρ)| + Real.log 2) ≤
        (K : ℝ) + (3 : ℝ) * Real.log 2 := by linarith
    have hk3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h3_le_K : (3 : ℝ) * Real.log 2 ≤ (K : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hk3 (Real.log_nonneg one_le_two)
    have htot : ∑ j : Fin K, g j ≤
        (K : ℝ) * (4 + 2 * Real.log 2 + |Real.log w_sm|) := by
      have hk_mul : 4 * (K : ℝ) + 2 * (K : ℝ) * Real.log 2 + (K : ℝ) * |Real.log w_sm| =
          (K : ℝ) * (4 + 2 * Real.log 2 + |Real.log w_sm|) := by ring
      have hgood' : ∑ j ∈ Finset.univ \ bad, g j ≤
          (K : ℝ) * |Real.log w_sm| + (K : ℝ) * Real.log 2 + 3 * (K : ℝ) := by
        have hg := h_good_sum
        rw [show (K : ℝ) * (-Real.log w_sm + Real.log 2) + 3 * (K : ℝ) =
          (K : ℝ) * (-Real.log w_sm) + (K : ℝ) * Real.log 2 + 3 * (K : ℝ) by ring, h_abs_w] at hg
        exact hg
      rw [← hk_mul]
      linarith [hsplit, h_bad_sum, hgood', h_bad_le_K, h3_le_K]
    have hlog2_le : Real.log 2 ≤ 1 := hlog2_lt1.le
    calc (K : ℝ)⁻¹ * ∑ j : Fin K, g j
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (4 + 2 * Real.log 2 + |Real.log w_sm|)) :=
          mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hK_pos.le)
      _ = 4 + 2 * Real.log 2 + |Real.log w_sm| := by field_simp [hK_pos.ne']
      _ ≤ 6 + |Real.log w_sm| := by linarith
  where
    Real.sqrt_one_div_four : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by norm_num

lemma arcLogSafe_re_abs_le {a b ρ w_sm : ℝ} {K : ℕ} (hK : 3 ≤ K)
    (hw0 : 0 < w_sm) (hw_half : w_sm ≤ 1 / 2) (hρ0 : 1 / 2 < ρ) (hρ1 : ρ < 1)
    (hK_ge : (3 : ℝ) * |Real.log (1 - ρ)| ≤ (K : ℝ))
    {u : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) :
    |(arcLogSafe a b ρ w_sm K u).re| ≤ 12 + 2 * |Real.log w_sm| := by
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hK1)
  have hu_le : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
  have h_re_eq : (arcLogSafe a b ρ w_sm K u).re =
      (K : ℝ)⁻¹ * ∑ j : Fin K,
        (arcLogRot (a + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
          (b - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ u).re := by
    dsimp [arcLogSafe]
    have hKc : ((K : ℂ)⁻¹) = (((K : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hKc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
  let φ_a : ℝ := u.arg - 2 * Real.pi * a
  let φ_b : ℝ := u.arg - 2 * Real.pi * b
  have h_rot_re : ∀ s : ℝ,
      (arcLogRot (a + s) (b - s) ρ u).re =
        -(Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
            Complex.exp (((φ_a - 2 * Real.pi * s : ℝ) : ℂ) * Complex.I)‖ -
          Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
            Complex.exp (((φ_b + 2 * Real.pi * s : ℝ) : ℂ) * Complex.I)‖) := fun s => by
    dsimp [arcLogRot, lamArc]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, sub_zero, zero_sub, Complex.log_re]
    have he1 : (ρ : ℂ) *
        (Complex.exp (((Real.pi * (1 - (a + s) - (b - s)) : ℝ) : ℂ) * Complex.I) * u) *
        Complex.exp (-(((Real.pi * (1 - (b - s - (a + s))) : ℝ) : ℂ) * Complex.I)) =
        ((ρ * ‖u‖ : ℝ) : ℂ) * Complex.exp (((φ_a - 2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I u]
        calc (ρ : ℂ) *
              (Complex.exp (((Real.pi * (1 - (a + s) - (b - s)) : ℝ) : ℂ) * Complex.I) *
                ((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I))) *
              Complex.exp (-(((Real.pi * (1 - (b - s - (a + s))) : ℝ) : ℂ) * Complex.I))
            = (ρ : ℂ) * (‖u‖ : ℂ) *
                (Complex.exp (((Real.pi * (1 - (a + s) - (b - s)) : ℝ) : ℂ) * Complex.I) *
                  Complex.exp ((u.arg : ℂ) * Complex.I) *
                  Complex.exp (-(((Real.pi * (1 - (b - s - (a + s))) : ℝ) : ℂ) * Complex.I))) := by
                ring
          _ = ((ρ * ‖u‖ : ℝ) : ℂ) *
                Complex.exp (((φ_a - 2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
                have harg1 :
                    ((Real.pi * (1 - (a + s) - (b - s)) : ℝ) : ℂ) * Complex.I +
                      (u.arg : ℂ) * Complex.I +
                      -(((Real.pi * (1 - (b - s - (a + s))) : ℝ) : ℂ) * Complex.I) =
                    ((φ_a - 2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
                  dsimp [φ_a]
                  push_cast
                  ring
                have hmul : (ρ : ℂ) * (‖u‖ : ℂ) = ((ρ * ‖u‖ : ℝ) : ℂ) :=
                  (Complex.ofReal_mul ρ ‖u‖).symm
                rw [← Complex.exp_add, ← Complex.exp_add, harg1, hmul]
    have he2 : (ρ : ℂ) *
        (Complex.exp (((Real.pi * (1 - (a + s) - (b - s)) : ℝ) : ℂ) * Complex.I) * u) *
        Complex.exp (-(((Real.pi * (1 + (b - s - (a + s))) : ℝ) : ℂ) * Complex.I)) =
        ((ρ * ‖u‖ : ℝ) : ℂ) * Complex.exp (((φ_b + 2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I u]
        calc (ρ : ℂ) *
              (Complex.exp (((Real.pi * (1 - (a + s) - (b - s)) : ℝ) : ℂ) * Complex.I) *
                ((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I))) *
              Complex.exp (-(((Real.pi * (1 + (b - s - (a + s))) : ℝ) : ℂ) * Complex.I))
            = (ρ : ℂ) * (‖u‖ : ℂ) *
                (Complex.exp (((Real.pi * (1 - (a + s) - (b - s)) : ℝ) : ℂ) * Complex.I) *
                  Complex.exp ((u.arg : ℂ) * Complex.I) *
                  Complex.exp (-(((Real.pi * (1 + (b - s - (a + s))) : ℝ) : ℂ) * Complex.I))) := by
                ring
          _ = ((ρ * ‖u‖ : ℝ) : ℂ) *
                Complex.exp (((φ_b + 2 * Real.pi * s : ℝ) : ℂ) * Complex.I) := by
                have harg2 :
                    ((Real.pi * (1 - (a + s) - (b - s)) : ℝ) : ℂ) * Complex.I +
                      (u.arg : ℂ) * Complex.I +
                      -(((Real.pi * (1 + (b - s - (a + s))) : ℝ) : ℂ) * Complex.I) =
                    ((φ_b + 2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
                  dsimp [φ_b]
                  push_cast
                  ring
                have hmul : (ρ : ℂ) * (‖u‖ : ℂ) = ((ρ * ‖u‖ : ℝ) : ℂ) :=
                  (Complex.ofReal_mul ρ ‖u‖).symm
                rw [← Complex.exp_add, ← Complex.exp_add, harg2, hmul]
    rw [he1, he2]
    field_simp [Real.pi_ne_zero]
    ring
  let s_fun : Fin K → ℝ := fun j => -w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)
  have h1 : (K : ℝ)⁻¹ * ∑ j : Fin K,
      |Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
        Complex.exp (((φ_a - 2 * Real.pi * s_fun j : ℝ) : ℂ) * Complex.I)‖| ≤
      6 + |Real.log w_sm| := by
    let rev : Fin K ≃ Fin K := Fin.revPerm
    have hs_rev : ∀ j : Fin K, s_fun (rev j) = -s_fun j := fun j => by
      dsimp [s_fun, rev, Fin.revPerm, Fin.rev]
      have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
      have hj : ((K - ((j : ℕ) + 1) : ℕ) : ℝ) = (K : ℝ) - ((j : ℝ) + 1) := by
        have hlt : (j : ℕ) + 1 ≤ K := j.isLt
        rw [Nat.cast_sub hlt]
        push_cast
        ring
      rw [hj]
      field_simp [hK_ne]
      ring
    have hsum_eq : ∑ j : Fin K,
        |Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
          Complex.exp (((φ_a - 2 * Real.pi * s_fun j : ℝ) : ℂ) * Complex.I)‖| =
        ∑ j : Fin K,
        |Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
          Complex.exp (((φ_a + 2 * Real.pi * s_fun j : ℝ) : ℂ) * Complex.I)‖| := by
      rw [← Equiv.sum_comp rev]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs_rev j]
      have harg3 : φ_a - 2 * Real.pi * (-s_fun j) = φ_a + 2 * Real.pi * s_fun j := by ring
      rw [harg3]
    rw [hsum_eq]
    exact riemann_log_avg_bound φ_a w_sm ρ hK hw0 hw_half hρ0 hρ1 (norm_nonneg u) hu_le hK_ge
  have h2 : (K : ℝ)⁻¹ * ∑ j : Fin K,
      |Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
        Complex.exp (((φ_b + 2 * Real.pi * s_fun j : ℝ) : ℂ) * Complex.I)‖| ≤
      6 + |Real.log w_sm| :=
    riemann_log_avg_bound φ_b w_sm ρ hK hw0 hw_half hρ0 hρ1 (norm_nonneg u) hu_le hK_ge
  rw [h_re_eq]
  have htri : |(K : ℝ)⁻¹ * ∑ j : Fin K, (arcLogRot (a + s_fun j) (b - s_fun j) ρ u).re| ≤
      (K : ℝ)⁻¹ * ∑ j : Fin K, |(arcLogRot (a + s_fun j) (b - s_fun j) ρ u).re| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hK_pos.le)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hK_pos.le)
  have hsum_bnd : ∑ j : Fin K, |(arcLogRot (a + s_fun j) (b - s_fun j) ρ u).re| ≤
      ∑ j : Fin K,
        |Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
          Complex.exp (((φ_a - 2 * Real.pi * s_fun j : ℝ) : ℂ) * Complex.I)‖| +
      ∑ j : Fin K,
        |Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
          Complex.exp (((φ_b + 2 * Real.pi * s_fun j : ℝ) : ℂ) * Complex.I)‖| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [h_rot_re (s_fun j), abs_neg]
    exact abs_sub _ _
  calc |(K : ℝ)⁻¹ * ∑ j : Fin K, (arcLogRot (a + s_fun j) (b - s_fun j) ρ u).re|
      ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, |(arcLogRot (a + s_fun j) (b - s_fun j) ρ u).re| := htri
    _ ≤ (K : ℝ)⁻¹ * (∑ j : Fin K,
          |Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
            Complex.exp (((φ_a - 2 * Real.pi * s_fun j : ℝ) : ℂ) * Complex.I)‖| +
        ∑ j : Fin K,
          |Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
            Complex.exp (((φ_b + 2 * Real.pi * s_fun j : ℝ) : ℂ) * Complex.I)‖|) :=
        mul_le_mul_of_nonneg_left hsum_bnd (inv_nonneg.mpr hK_pos.le)
    _ = (K : ℝ)⁻¹ * ∑ j : Fin K,
          |Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
            Complex.exp (((φ_a - 2 * Real.pi * s_fun j : ℝ) : ℂ) * Complex.I)‖| +
        (K : ℝ)⁻¹ * ∑ j : Fin K,
          |Real.log ‖1 - ((ρ * ‖u‖ : ℝ) : ℂ) *
            Complex.exp (((φ_b + 2 * Real.pi * s_fun j : ℝ) : ℂ) * Complex.I)‖| := by ring
    _ ≤ 12 + 2 * |Real.log w_sm| := by linarith

lemma arcLogSafe_im_le_outside {a b ρ w_sm γ t : ℝ} {K : ℕ} (hK : 0 < K)
    (hw0 : 0 < w_sm) (hwb : w_sm < b - a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 < γ) (hγ_lo : b + w_sm / 2 + γ ≤ t) (hγ_hi : t ≤ a - w_sm / 2 + 1 - γ) :
    (arcLogSafe a b ρ w_sm K (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im ≤
      2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) := by
  dsimp [arcLogSafe]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKc : ((K : ℂ)⁻¹) = (((K : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hKc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  have hterm : ∀ j : Fin K,
      (arcLogRot (a + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
        (b - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ
        (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im ≤
        2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) := fun j => by
    let s : ℝ := -w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)
    have hs_lo : -w_sm / 2 ≤ s := by
      dsimp [s]
      have hnn : 0 ≤ w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ) := by positivity
      linarith
    have hs_hi : s ≤ w_sm / 2 := by
      dsimp [s]
      have hj : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (j.isLt : (j : ℕ) + 1 ≤ K)
      have hdiv : w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ w_sm := by
        rw [div_le_iff₀ hK_pos]; nlinarith [hw0, hj]
      linarith
    change (arcLogRot (a + s) (b - s) ρ (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im ≤
      2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ)
    exact arcLogRot_im_le_outside (by linarith) (by linarith) hρ0 hρ1 hγ0
      (by linarith) (by linarith)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc (K : ℝ)⁻¹ * ∑ j : Fin K, _
      ≤ (K : ℝ)⁻¹ * ((K : ℝ) * (2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ))) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hK_pos.le)
    _ = 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) := by field_simp [hK_pos.ne']

lemma arcLogSafe_im_ge_inside {a b ρ w_sm γ t : ℝ} {K : ℕ} (hK : 0 < K)
    (hw0 : 0 < w_sm) (hab1 : b - a + w_sm < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ0 : 0 < γ) (hγ_lo : a + w_sm / 2 + γ ≤ t) (hγ_hi : t ≤ b - w_sm / 2 - γ) :
    Real.pi - 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) ≤
      (arcLogSafe a b ρ w_sm K (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im := by
  dsimp [arcLogSafe]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKc : ((K : ℂ)⁻¹) = (((K : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hKc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.im_sum]
  have hterm : ∀ j : Fin K,
      Real.pi - 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) ≤
      (arcLogRot (a + (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)))
        (b - (-w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ))) ρ
        (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im := fun j => by
    let s : ℝ := -w_sm / 2 + w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ)
    have hs_lo : -w_sm / 2 ≤ s := by
      dsimp [s]
      have hnn : 0 ≤ w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ) := by positivity
      linarith
    have hs_hi : s ≤ w_sm / 2 := by
      dsimp [s]
      have hj : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (j.isLt : (j : ℕ) + 1 ≤ K)
      have hdiv : w_sm * ((j : ℝ) + 1 / 2) / (K : ℝ) ≤ w_sm := by
        rw [div_le_iff₀ hK_pos]; nlinarith [hw0, hj]
      linarith
    change Real.pi - 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ) ≤
      (arcLogRot (a + s) (b - s) ρ (Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))).im
    exact arcLogRot_im_ge_inside (by linarith) (by linarith) hρ0 hρ1 hγ0
      (by linarith) (by linarith)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc Real.pi - 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ)
      = (K : ℝ)⁻¹ * ((K : ℝ) * (Real.pi - 2 * ((1 - ρ) / (1 + ρ)) / Real.sin (Real.pi * γ))) := by
        field_simp [hK_pos.ne']
    _ ≤ (K : ℝ)⁻¹ * ∑ j : Fin K, _ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hK_pos.le)

def m5MixedExtDomain3 : Set (Fin 3 → ℂ) :=
  m5D1Domain3 ∪
    { W ∈ kw58ExplicitSet3 | ¬(∀ k : Fin 3, (W k).im < 0) ∧ ¬(∀ k : Fin 3, 0 < (W k).im) }

lemma m5D1Domain3_subset_m5MixedExtDomain3 : m5D1Domain3 ⊆ m5MixedExtDomain3 :=
  Set.subset_union_left

lemma m5MixedExtDomain3_subset_kw58ExplicitSet3 : m5MixedExtDomain3 ⊆ kw58ExplicitSet3 := by
  rintro W (hW_d1 | ⟨hW_exp, _⟩)
  · rw [kw58ExplicitSet3_eq_kw58Domain3]
    exact m5D1Domain3_subset_kw58Domain3 hW_d1
  · exact hW_exp

lemma m5MixedExtDomain3_subset_invariantCutDomain3 :
    m5MixedExtDomain3 ⊆ invariantCutDomain3 := fun _ hW =>
  (m5MixedExtDomain3_subset_kw58ExplicitSet3 hW).1

private lemma mem_m5D1Domain3_of_im_zero {W : Fin 3 → ℂ} (hW : W ∈ invariantCutDomain3)
    {k₀ : Fin 3} (hk₀ : (W k₀).im = 0) : W ∈ m5D1Domain3 := by
  let Z := invLogMap3 W
  have hZ_strip : Z ∈ TubeDomain logStripBase3 := invLogMap3_mem_tubeDomain_logStripBase3 hW
  have hWZ : invExpMap3 Z = W := invExpMap3_invLogMap3 hW
  have hθ0 : (Z k₀).im = 0 := (invExpMap3_im_eq_zero_iff hZ_strip k₀).mp (by rwa [hWZ])
  have hθ_lt : ∀ k : Fin 3, |(Z k).im| < Real.pi := fun k => hZ_strip k
  have h_ballX : Z ∈ TubeDomain ballXBase3 := by
    refine ⟨hZ_strip, ?_⟩
    change |(Z 0).im| + |(Z 1).im| + |(Z 2).im| < 2 * Real.pi
    rcases m5_fin3_cases k₀ with rfl | rfl | rfl <;>
      · rw [hθ0, abs_zero]
        linarith [hθ_lt 0, hθ_lt 1, hθ_lt 2]
  rw [← hWZ]
  exact mem_m5D1Domain3_of_ballX h_ballX

theorem isOpen_m5MixedExtDomain3 : IsOpen m5MixedExtDomain3 := by
  let U : Set (Fin 3 → ℂ) :=
    kw58ExplicitSet3 ∩
      (⋃ a : Fin 3, { W : Fin 3 → ℂ | (W a).im < 0 }) ∩
      (⋃ b : Fin 3, { W : Fin 3 → ℂ | 0 < (W b).im })
  have hU_open : IsOpen U :=
    (isOpen_kw58ExplicitSet3.inter (isOpen_iUnion fun a =>
      isOpen_Iio.preimage (Complex.continuous_im.comp (continuous_apply a)))).inter
      (isOpen_iUnion fun b =>
        (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage
          (Complex.continuous_im.comp (continuous_apply b : Continuous fun W : Fin 3 → ℂ => W b)))
  have h_eq : m5MixedExtDomain3 = m5D1Domain3 ∪ U := by
    ext W
    constructor
    · rintro (hW_d1 | ⟨hW_exp, h_nneg, h_npos⟩)
      · exact Or.inl hW_d1
      · by_cases h0 : ∃ k : Fin 3, (W k).im = 0
        · obtain ⟨k₀, hk₀⟩ := h0
          exact Or.inl (mem_m5D1Domain3_of_im_zero hW_exp.1 hk₀)
        · push Not at h0
          have ha : ∃ a : Fin 3, 0 ≤ (W a).im := by
            by_contra h_all; push Not at h_all; exact h_nneg h_all
          have hb : ∃ b : Fin 3, (W b).im ≤ 0 := by
            by_contra h_all; push Not at h_all; exact h_npos h_all
          obtain ⟨a, ha⟩ := ha
          obtain ⟨b, hb⟩ := hb
          refine Or.inr ⟨⟨hW_exp, ?_⟩, ?_⟩
          · exact Set.mem_iUnion.mpr ⟨b, lt_of_le_of_ne hb (h0 b)⟩
          · exact Set.mem_iUnion.mpr ⟨a, lt_of_le_of_ne ha (h0 a).symm⟩
    · rintro (hW_d1 | ⟨⟨hW_exp, ha⟩, hb⟩)
      · exact Or.inl hW_d1
      · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp ha
        obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hb
        dsimp at ha hb
        refine Or.inr ⟨hW_exp, ?_, ?_⟩
        · intro h_all; linarith [h_all b]
        · intro h_all; linarith [h_all a]
  rw [h_eq]
  exact isOpen_m5D1Domain3.union hU_open

theorem m5MixedExtDomain3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ m5MixedExtDomain3) : permInv3 π W ∈ m5MixedExtDomain3 := by
  rcases hW with hW_d1 | ⟨hW_exp, h_nneg, h_npos⟩
  · exact Or.inl (m5D1Domain3_perm_invariant π hW_d1)
  · refine Or.inr ⟨kw58ExplicitSet3_perm_invariant π hW_exp, ?_, ?_⟩
    · intro h_all
      apply h_nneg
      intro k
      have hk := h_all (π⁻¹ (k + 2) + 1)
      have h_eq : permInv3 π W (π⁻¹ (k + 2) + 1) = W k := by
        dsimp [permInv3]
        rw [m5_fin3_add_one_add_two, Equiv.apply_symm_apply, m5_fin3_add_two_add_one]
      rwa [h_eq] at hk
    · intro h_all
      apply h_npos
      intro k
      have hk := h_all (π⁻¹ (k + 2) + 1)
      have h_eq : permInv3 π W (π⁻¹ (k + 2) + 1) = W k := by
        dsimp [permInv3]
        rw [m5_fin3_add_one_add_two, Equiv.apply_symm_apply, m5_fin3_add_two_add_one]
      rwa [h_eq] at hk

theorem m5MixedExtDomain3_conj_invariant {W : Fin 3 → ℂ} (hW : W ∈ m5MixedExtDomain3) :
    conjInv3 W ∈ m5MixedExtDomain3 := by
  rcases hW with hW_d1 | ⟨hW_exp, h_nneg, h_npos⟩
  · exact Or.inl (m5D1Domain3_conj_invariant hW_d1)
  · refine Or.inr ⟨kw58ExplicitSet3_conj_invariant hW_exp, ?_, ?_⟩
    · intro h_all
      apply h_npos
      intro k
      have hk := h_all k
      change (-(W k).im) < 0 at hk
      linarith
    · intro h_all
      apply h_nneg
      intro k
      have hk := h_all k
      change 0 < -(W k).im at hk
      linarith

theorem m5MixedExtDomain3_scale_invariant {c : ℝ} (hc : 0 < c) {W : Fin 3 → ℂ}
    (hW : W ∈ m5MixedExtDomain3) : (fun k => (c : ℂ) * W k) ∈ m5MixedExtDomain3 := by
  rcases hW with hW_d1 | ⟨hW_exp, h_nneg, h_npos⟩
  · exact Or.inl (m5D1Domain3_scale_invariant hc hW_d1)
  · refine Or.inr ⟨kw58ExplicitSet3_scale_invariant hc hW_exp, ?_, ?_⟩
    · intro h_all
      apply h_nneg
      intro k
      have hk := h_all k
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hk
      exact neg_of_mul_neg_right hk hc.le
    · intro h_all
      apply h_npos
      intro k
      have hk := h_all k
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hk
      exact pos_of_mul_pos_right hk hc.le

private lemma basePointInv3_mem_m5MixedExtDomain3 : basePointInv3 ∈ m5MixedExtDomain3 :=
  m5D1Domain3_subset_m5MixedExtDomain3 (Or.inl (Or.inr basePointInv3_mem_bochnerInvDomain3))

private lemma m5D1Domain3_subset_cc_m5MixedExtDomain3 :
    m5D1Domain3 ⊆ connectedComponentIn m5MixedExtDomain3 basePointInv3 :=
  isConnected_m5D1Domain3.isPreconnected.subset_connectedComponentIn
    (Or.inl (Or.inr basePointInv3_mem_bochnerInvDomain3)) m5D1Domain3_subset_m5MixedExtDomain3

private lemma cc_m5MixedExtDomain3_conj_invariant {W : Fin 3 → ℂ}
    (hW : W ∈ connectedComponentIn m5MixedExtDomain3 basePointInv3) :
    conjInv3 W ∈ connectedComponentIn m5MixedExtDomain3 basePointInv3 := by
  have hsub : conjInv3 '' connectedComponentIn m5MixedExtDomain3 basePointInv3 ⊆
      m5MixedExtDomain3 := by
    rintro _ ⟨X, hX, rfl⟩
    exact m5MixedExtDomain3_conj_invariant (connectedComponentIn_subset _ _ hX)
  have hpre : IsPreconnected (conjInv3 '' connectedComponentIn m5MixedExtDomain3 basePointInv3) :=
    isPreconnected_connectedComponentIn.image conjInv3 continuous_conjInv3.continuousOn
  have hbase : basePointInv3 ∈
      conjInv3 '' connectedComponentIn m5MixedExtDomain3 basePointInv3 := by
    refine ⟨basePointInv3, mem_connectedComponentIn basePointInv3_mem_m5MixedExtDomain3, ?_⟩
    ext k
    dsimp [conjInv3, basePointInv3]
    rcases eq_or_ne k 2 with rfl | hk
    · rw [ite_eq_left rfl, map_neg, map_ofNat]
    · rw [ite_eq_right hk, map_neg, map_one]
  exact hpre.subset_connectedComponentIn hbase hsub ⟨W, hW, rfl⟩

private lemma cc_m5MixedExtDomain3_perm_invariant (π : Equiv.Perm (Fin 3)) {W : Fin 3 → ℂ}
    (hW : W ∈ connectedComponentIn m5MixedExtDomain3 basePointInv3) :
    permInv3 π W ∈ connectedComponentIn m5MixedExtDomain3 basePointInv3 := by
  have hsub : permInv3 π '' connectedComponentIn m5MixedExtDomain3 basePointInv3 ⊆
      m5MixedExtDomain3 := by
    rintro _ ⟨X, hX, rfl⟩
    exact m5MixedExtDomain3_perm_invariant π (connectedComponentIn_subset _ _ hX)
  have hpre : IsPreconnected
      (permInv3 π '' connectedComponentIn m5MixedExtDomain3 basePointInv3) :=
    isPreconnected_connectedComponentIn.image (permInv3 π) (continuous_permInv3 π).continuousOn
  have h_inv_mem : permInv3 π⁻¹ basePointInv3 ∈
      connectedComponentIn m5MixedExtDomain3 basePointInv3 :=
    m5D1Domain3_subset_cc_m5MixedExtDomain3 (m5D1Domain3_perm_invariant π⁻¹
      (Or.inl (Or.inr basePointInv3_mem_bochnerInvDomain3)))
  have hbase : basePointInv3 ∈
      permInv3 π '' connectedComponentIn m5MixedExtDomain3 basePointInv3 :=
    ⟨permInv3 π⁻¹ basePointInv3, h_inv_mem, m5_permInv3_inv_right π basePointInv3⟩
  exact hpre.subset_connectedComponentIn hbase hsub ⟨W, hW, rfl⟩

private lemma path_in_m5MixedExtDomain3_of_interval {γ : ℝ → Fin 3 → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hmem : ∀ t ∈ Set.Icc a b, γ t ∈ m5MixedExtDomain3)
    (hb : γ b ∈ connectedComponentIn m5MixedExtDomain3 basePointInv3) :
    γ a ∈ connectedComponentIn m5MixedExtDomain3 basePointInv3 := by
  have hpre : IsPreconnected (γ '' Set.Icc a b) :=
    (convex_Icc a b).isPreconnected.image γ hcont
  have himg_sub : γ '' Set.Icc a b ⊆ m5MixedExtDomain3 := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmem t ht
  have ha_cc : γ a ∈ connectedComponentIn m5MixedExtDomain3 (γ b) :=
    (hpre.subset_connectedComponentIn ⟨b, ⟨hab, le_rfl⟩, rfl⟩ himg_sub)
      ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  have hcc_eq : connectedComponentIn m5MixedExtDomain3 (γ b) =
      connectedComponentIn m5MixedExtDomain3 basePointInv3 :=
    (connectedComponentIn_eq hb).symm
  rwa [hcc_eq] at ha_cc

private lemma mem_kw58ExplicitSet3_of_mixed012 {W : Fin 3 → ℂ} (hcut : W ∈ invariantCutDomain3)
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : 0 < (W 2).im)
    (h_mix012 : ∀ R : ℝ, 0 < R → (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi →
      0 < (kw58MixedSumLog 0 1 2 R W).re) :
    W ∈ kw58ExplicitSet3 := by
  refine ⟨hcut, fun R hR him => ?_, fun R hR him => ?_, h_mix012, fun R hR him => ?_,
    fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_, fun R hR him => ?_⟩
  · have hb := kw58SumLog_im_lt_two_pi_of_not_all_im_neg hcut (fun h => by linarith [h 2]) hR
    linarith
  · have hb := kw58SumLog_im_gt_neg_two_pi_of_not_all_im_pos hcut (fun h => by linarith [h 0]) hR
    linarith
  · have hb := kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 0 1 2 hcut
      (fun h => by linarith [h.1]) hR
    linarith
  · have hb := kw58MixedSumLog_im_lt_two_pi_of_not_octant 1 2 0 hcut
      (fun h => by linarith [h.2.1]) hR
    linarith
  · have hb := kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 1 2 0 hcut
      (fun h => by linarith [h.2.2]) hR
    linarith
  · have hb := kw58MixedSumLog_im_lt_two_pi_of_not_octant 2 0 1 hcut
      (fun h => by linarith [h.1]) hR
    linarith
  · have hb := kw58MixedSumLog_im_gt_neg_two_pi_of_not_octant 2 0 1 hcut
      (fun h => by linarith [h.2.2]) hR
    linarith

private lemma m5_mixed012_R_bound {R M₁ : ℝ} (hR : 0 < R) {W : Fin 3 → ℂ}
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0)
    (hn0 : ‖W 0‖ ≤ M₁) (hn1 : ‖W 1‖ ≤ M₁)
    (him : (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi) : R ≤ M₁ := by
  by_contra hlt
  push Not at hlt
  have ha0 : 0 < ((R : ℂ) - W 0).arg := by
    have hp : 0 < ((R : ℂ) - W 0).im := by simp [h0]
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hn | hz
    · exact not_lt_of_gt hp (Complex.arg_neg_iff.mp hn)
    · exact hp.ne' (Complex.arg_eq_zero_iff.mp hz).2
  have ha1 : 0 < ((R : ℂ) - W 1).arg := by
    have hp : 0 < ((R : ℂ) - W 1).im := by simp [h1]
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hn | hz
    · exact not_lt_of_gt hp (Complex.arg_neg_iff.mp hn)
    · exact hp.ne' (Complex.arg_eq_zero_iff.mp hz).2
  have ha0_re : 0 < ((R : ℂ) - W 0).re := by
    have hr := (Complex.re_le_norm (W 0)).trans hn0
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have ha1_re : 0 < ((R : ℂ) - W 1).re := by
    have hr := (Complex.re_le_norm (W 1)).trans hn1
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have ha0_lt : ((R : ℂ) - W 0).arg < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl ha0_re)
  have ha1_lt : ((R : ℂ) - W 1).arg < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl ha1_re)
  have h2neg : -Real.pi < (-W 2).arg := Complex.neg_pi_lt_arg (-W 2)
  rw [kw58MixedSumLog_im 0 1 2 hR W] at him
  linarith

private lemma m5_mixed012_Z_0_mem_cc {θ : Fin 3 → ℝ} (hθ0 : 0 < θ 0) (hθ1 : 0 < θ 1)
    (hθ2 : θ 2 < 0) (hθ_lt : ∀ k : Fin 3, |θ k| < Real.pi) {B : ℝ}
    (hB_lt_c0 : B < 2 * Real.log (min (Real.sin (θ 0)) (Real.sin (θ 1)))) :
    invExpMap3 (fun k : Fin 3 =>
      if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I else (θ k : ℂ) * Complex.I) ∈
      connectedComponentIn m5MixedExtDomain3 basePointInv3 := by
  let c₀ : ℝ := min (Real.sin (θ 0)) (Real.sin (θ 1))
  have hc₀_pos : 0 < c₀ := lt_min
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (abs_lt.mp (hθ_lt 0)).2)
    (Real.sin_pos_of_pos_of_lt_pi hθ1 (abs_lt.mp (hθ_lt 1)).2)
  have hc₀_le1 : c₀ ≤ 1 := (min_le_left _ _).trans (Real.sin_le_one _)
  let Z_0 : Fin 3 → ℂ := fun k =>
    if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I else (θ k : ℂ) * Complex.I
  let Z_tgt : Fin 3 → ℂ := fun k =>
    if k = 2 then (B : ℂ) + ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I
    else ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have hZ_tgt_cc : invExpMap3 Z_tgt ∈ connectedComponentIn m5MixedExtDomain3 basePointInv3 := by
    refine m5D1Domain3_subset_cc_m5MixedExtDomain3 (mem_m5D1Domain3_of_ballX ?_)
    have him0 : (Z_tgt 0).im = Real.pi / 2 := by simp [Z_tgt]
    have him1 : (Z_tgt 1).im = Real.pi / 2 := by simp [Z_tgt]
    have him2 : (Z_tgt 2).im = -(Real.pi / 2) := by simp [Z_tgt]
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k <;> dsimp
      · rw [him0]; exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [him1]; exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · rw [him2]; exact abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · dsimp
      rw [him0, him1, him2, abs_of_pos (by positivity : 0 < Real.pi / 2),
        abs_of_neg (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0)]
      linarith [Real.pi_pos]
  let γ : ℝ → Fin 3 → ℂ := fun s => invExpMap3 (fun k =>
    if k = 2 then (B : ℂ) + (((1 - s) * θ 2 + s * (-(Real.pi / 2)) : ℝ) : ℂ) * Complex.I
    else (((1 - s) * θ k + s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I)
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    refine Continuous.continuousOn (continuous_invExpMap3.comp (continuous_pi fun _ => ?_))
    split_ifs
    · exact continuous_const.add ((Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).mul continuous_const)
    · exact (Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).mul continuous_const
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ m5MixedExtDomain3 := fun s hs => by
    let Zs : Fin 3 → ℂ := fun k =>
      if k = 2 then (B : ℂ) + (((1 - s) * θ 2 + s * (-(Real.pi / 2)) : ℝ) : ℂ) * Complex.I
      else (((1 - s) * θ k + s * (Real.pi / 2) : ℝ) : ℂ) * Complex.I
    let θs : Fin 3 → ℝ := fun k => (Zs k).im
    have hθs0 : θs 0 = (1 - s) * θ 0 + s * (Real.pi / 2) := by simp [θs, Zs]
    have hθs1 : θs 1 = (1 - s) * θ 1 + s * (Real.pi / 2) := by simp [θs, Zs]
    have hθs2 : θs 2 = (1 - s) * θ 2 + s * (-(Real.pi / 2)) := by simp [θs, Zs]
    have hθs0_Ioo : θs 0 ∈ Set.Ioo 0 Real.pi := by
      rw [hθs0]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using ⟨hθ0, (abs_lt.mp (hθ_lt 0)).2⟩
      · have h1 : 0 ≤ (1 - s) * θ 0 := mul_nonneg (sub_nonneg.mpr hs.2) hθ0.le
        have h2 : 0 < s * (Real.pi / 2) := mul_pos hs_pos (by positivity)
        have h3 : (1 - s) * θ 0 ≤ (1 - s) * Real.pi :=
          mul_le_mul_of_nonneg_left (abs_lt.mp (hθ_lt 0)).2.le (sub_nonneg.mpr hs.2)
        exact ⟨by linarith, by nlinarith [Real.pi_pos]⟩
    have hθs1_Ioo : θs 1 ∈ Set.Ioo 0 Real.pi := by
      rw [hθs1]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using ⟨hθ1, (abs_lt.mp (hθ_lt 1)).2⟩
      · have h1 : 0 ≤ (1 - s) * θ 1 := mul_nonneg (sub_nonneg.mpr hs.2) hθ1.le
        have h2 : 0 < s * (Real.pi / 2) := mul_pos hs_pos (by positivity)
        have h3 : (1 - s) * θ 1 ≤ (1 - s) * Real.pi :=
          mul_le_mul_of_nonneg_left (abs_lt.mp (hθ_lt 1)).2.le (sub_nonneg.mpr hs.2)
        exact ⟨by linarith, by nlinarith [Real.pi_pos]⟩
    have hθs2_Ioo : θs 2 ∈ Set.Ioo (-Real.pi) 0 := by
      rw [hθs2]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa using ⟨(abs_lt.mp (hθ_lt 2)).1, hθ2⟩
      · have h1 : (1 - s) * θ 2 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.2) hθ2.le
        have h2 : s * (-(Real.pi / 2)) < 0 :=
          mul_neg_of_pos_of_neg hs_pos (by linarith [Real.pi_pos])
        have h3 : (1 - s) * (-Real.pi) ≤ (1 - s) * θ 2 :=
          mul_le_mul_of_nonneg_left (abs_lt.mp (hθ_lt 2)).1.le (sub_nonneg.mpr hs.2)
        exact ⟨by nlinarith [Real.pi_pos], by linarith⟩
    have hZs_strip : Zs ∈ TubeDomain logStripBase3 := fun k => by
      fin_cases k <;> dsimp
      · change |θs 0| < Real.pi
        exact abs_lt.mpr ⟨by linarith [hθs0_Ioo.1, Real.pi_pos], hθs0_Ioo.2⟩
      · change |θs 1| < Real.pi
        exact abs_lt.mpr ⟨by linarith [hθs1_Ioo.1, Real.pi_pos], hθs1_Ioo.2⟩
      · change |θs 2| < Real.pi
        exact abs_lt.mpr ⟨hθs2_Ioo.1, by linarith [hθs2_Ioo.2, Real.pi_pos]⟩
    have hcut := invExpMap3_mem_invariantCutDomain3 hZs_strip
    have hw0 := (invExpMap3_im_neg_iff hZs_strip 0).mpr hθs0_Ioo.1
    have hw1 := (invExpMap3_im_neg_iff hZs_strip 1).mpr hθs1_Ioo.1
    have hw2 := (invExpMap3_im_pos_iff hZs_strip 2).mpr hθs2_Ioo.2
    have hexp_mem : invExpMap3 Zs ∈ kw58ExplicitSet3 := by
      refine mem_kw58ExplicitSet3_of_mixed012 hcut hw0 hw1 hw2 (fun R hR him => ?_)
      have hR_le1 : R ≤ 1 := by
        refine m5_mixed012_R_bound hR hw0 hw1 ?_ ?_ him <;>
        · dsimp [invExpMap3, Zs]
          rw [norm_neg, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          simp [Real.exp_zero]
      have hsin0 : c₀ ≤ Real.sin (θs 0) := by
        have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := θ 0) (y := Real.pi / 2)
          ⟨hθ0.le, (abs_lt.mp (hθ_lt 0)).2.le⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (sub_nonneg.mpr hs.2) hs.1 (by ring)
        have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
        have h1 : c₀ ≤ (1 - s) * Real.sin (θ 0) + s * 1 := by
          have ha := min_le_left (Real.sin (θ 0)) (Real.sin (θ 1))
          nlinarith [hs.1, sub_nonneg.mpr hs.2, hc₀_le1]
        rw [hθs0]
        simp only [smul_eq_mul, hsin_pi2] at hconc
        linarith
      have hsin1 : c₀ ≤ Real.sin (θs 1) := by
        have hconc := strictConcaveOn_sin_Icc.concaveOn.2 (x := θ 1) (y := Real.pi / 2)
          ⟨hθ1.le, (abs_lt.mp (hθ_lt 1)).2.le⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ (sub_nonneg.mpr hs.2) hs.1 (by ring)
        have hsin_pi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
        have h1 : c₀ ≤ (1 - s) * Real.sin (θ 1) + s * 1 := by
          have ha := min_le_right (Real.sin (θ 0)) (Real.sin (θ 1))
          nlinarith [hs.1, sub_nonneg.mpr hs.2, hc₀_le1]
        rw [hθs1]
        simp only [smul_eq_mul, hsin_pi2] at hconc
        linarith
      have hn0 : c₀ ≤ ‖(R : ℂ) - invExpMap3 Zs 0‖ := by
        have h1 := Complex.abs_im_le_norm ((R : ℂ) - invExpMap3 Zs 0)
        have him0 : ((R : ℂ) - invExpMap3 Zs 0).im = Real.sin (θs 0) := by
          have h0 : invExpMap3 Zs 0 = -Complex.exp ((θs 0 : ℂ) * Complex.I) := by
            simp [invExpMap3, Zs, θs]
          rw [h0, sub_neg_eq_add, Complex.add_im, Complex.ofReal_im, Complex.exp_im]
          simp
        rw [him0, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθs0_Ioo.1 hθs0_Ioo.2)] at h1
        exact hsin0.trans h1
      have hn1 : c₀ ≤ ‖(R : ℂ) - invExpMap3 Zs 1‖ := by
        have h1 := Complex.abs_im_le_norm ((R : ℂ) - invExpMap3 Zs 1)
        have him1 : ((R : ℂ) - invExpMap3 Zs 1).im = Real.sin (θs 1) := by
          have h0 : invExpMap3 Zs 1 = -Complex.exp ((θs 1 : ℂ) * Complex.I) := by
            simp [invExpMap3, Zs, θs]
          rw [h0, sub_neg_eq_add, Complex.add_im, Complex.ofReal_im, Complex.exp_im]
          simp
        rw [him1, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθs1_Ioo.1 hθs1_Ioo.2)] at h1
        exact hsin1.trans h1
      have hn2 : Real.log ‖invExpMap3 Zs 2‖ = B := by
        dsimp [invExpMap3, Zs]
        rw [norm_neg, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        simp [Real.log_exp]
      rw [kw58MixedSumLog_re 0 1 2 hR (invExpMap3 Zs), hn2]
      have hl0 : Real.log c₀ ≤ Real.log ‖(R : ℂ) - invExpMap3 Zs 0‖ := Real.log_le_log hc₀_pos hn0
      have hl1 : Real.log c₀ ≤ Real.log ‖(R : ℂ) - invExpMap3 Zs 1‖ := Real.log_le_log hc₀_pos hn1
      have hlR : Real.log R ≤ 0 := Real.log_nonpos hR.le hR_le1
      linarith
    exact Or.inr ⟨hexp_mem, fun h => by linarith [h 2], fun h => by linarith [h 0]⟩
  have h0_eq : γ 0 = invExpMap3 Z_0 := by dsimp [γ, Z_0]; congr 1; ext k; split_ifs <;> simp
  have h1_eq : γ 1 = invExpMap3 Z_tgt := by dsimp [γ, Z_tgt]; congr 1; ext k; split_ifs <;> simp
  rw [← h0_eq]
  exact path_in_m5MixedExtDomain3_of_interval zero_le_one hcont hmem (by rwa [h1_eq])

private lemma m5_mixed012_Z_B_mem_cc {Z : Fin 3 → ℂ} (hZ_strip : Z ∈ TubeDomain logStripBase3)
    (hθ0 : 0 < (Z 0).im) (hθ1 : 0 < (Z 1).im) (hθ2 : (Z 2).im < 0) (B : ℝ)
    (hB_lt_bound : B < Real.log (min (Real.exp (Z 0).re) (min (Real.exp (Z 1).re) 1) *
      min (Real.sin (Z 0).im) (Real.sin (Z 1).im)) +
      Real.log (min (Real.exp (Z 0).re) (min (Real.exp (Z 1).re) 1) *
      min (Real.sin (Z 0).im) (Real.sin (Z 1).im)) -
      Real.log (max (Real.exp (Z 0).re) (max (Real.exp (Z 1).re) 1)))
    (hB_lt_c0 : B < 2 * Real.log (min (Real.sin (Z 0).im) (Real.sin (Z 1).im))) :
    invExpMap3 (fun k : Fin 3 =>
      if k = 2 then (B : ℂ) + ((Z 2).im : ℂ) * Complex.I else Z k) ∈
      connectedComponentIn m5MixedExtDomain3 basePointInv3 := by
  let x : Fin 3 → ℝ := fun k => (Z k).re
  let θ : Fin 3 → ℝ := fun k => (Z k).im
  have hθ_lt : ∀ k : Fin 3, |θ k| < Real.pi := fun k => hZ_strip k
  let c₀ : ℝ := min (Real.sin (θ 0)) (Real.sin (θ 1))
  have hc₀_pos : 0 < c₀ := lt_min
    (Real.sin_pos_of_pos_of_lt_pi hθ0 (abs_lt.mp (hθ_lt 0)).2)
    (Real.sin_pos_of_pos_of_lt_pi hθ1 (abs_lt.mp (hθ_lt 1)).2)
  let m₁ : ℝ := min (Real.exp (x 0)) (min (Real.exp (x 1)) 1)
  let M₁ : ℝ := max (Real.exp (x 0)) (max (Real.exp (x 1)) 1)
  have hm₁_pos : 0 < m₁ := lt_min (Real.exp_pos _) (lt_min (Real.exp_pos _) zero_lt_one)
  have hM₁_ge1 : 1 ≤ M₁ := (le_max_right _ _).trans (le_max_right _ _)
  let Z_B : Fin 3 → ℂ := fun k => if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I else Z k
  let Z_0 : Fin 3 → ℂ := fun k =>
    if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I else (θ k : ℂ) * Complex.I
  have hZ_0_cc : invExpMap3 Z_0 ∈ connectedComponentIn m5MixedExtDomain3 basePointInv3 :=
    m5_mixed012_Z_0_mem_cc hθ0 hθ1 hθ2 hθ_lt hB_lt_c0
  let γ : ℝ → Fin 3 → ℂ := fun s => invExpMap3 (fun k =>
    if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I
    else (((1 - s) * x k : ℝ) : ℂ) + (θ k : ℂ) * Complex.I)
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    refine Continuous.continuousOn (continuous_invExpMap3.comp (continuous_pi fun _ => ?_))
    split_ifs
    · exact continuous_const
    · exact (Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_id).mul continuous_const)).add continuous_const
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ m5MixedExtDomain3 := fun s hs => by
    let Zs : Fin 3 → ℂ := fun k =>
      if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I
      else (((1 - s) * x k : ℝ) : ℂ) + (θ k : ℂ) * Complex.I
    have hZs_strip : Zs ∈ TubeDomain logStripBase3 := fun k => by
      fin_cases k <;> simp [Zs, θ, hZ_strip 0, hZ_strip 1, hZ_strip 2]
    have hcut := invExpMap3_mem_invariantCutDomain3 hZs_strip
    have hw0 := (invExpMap3_im_neg_iff hZs_strip 0).mpr (by simpa [Zs] using hθ0)
    have hw1 := (invExpMap3_im_neg_iff hZs_strip 1).mpr (by simpa [Zs] using hθ1)
    have hw2 := (invExpMap3_im_pos_iff hZs_strip 2).mpr (by simpa [Zs] using hθ2)
    have hexp_mem : invExpMap3 Zs ∈ kw58ExplicitSet3 := by
      refine mem_kw58ExplicitSet3_of_mixed012 hcut hw0 hw1 hw2 (fun R hR him => ?_)
      have hle_exp : ∀ k : Fin 3, k ≠ 2 → m₁ ≤ Real.exp ((1 - s) * x k) ∧
          Real.exp ((1 - s) * x k) ≤ M₁ := fun k hk => by
        have hk01 : k = 0 ∨ k = 1 := by fin_cases k <;> simp_all
        have hmin : m₁ ≤ Real.exp (x k) := by
          rcases hk01 with rfl | rfl
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (min_le_left _ _)
        have hmin1 : m₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
        have hmax : Real.exp (x k) ≤ M₁ := by
          rcases hk01 with rfl | rfl
          · exact le_max_left _ _
          · exact (le_max_left _ _).trans (le_max_right _ _)
        have hconc := convexOn_exp.2 (Set.mem_univ (x k)) (Set.mem_univ 0)
          (sub_nonneg.mpr hs.2) hs.1 (by ring)
        have hle_M : Real.exp ((1 - s) * x k) ≤ M₁ := by
          have h1 : (1 - s) * Real.exp (x k) + s * Real.exp 0 ≤ M₁ := by
            rw [Real.exp_zero]; nlinarith [hs.1, sub_nonneg.mpr hs.2]
          have heq : (1 - s) * x k + s * 0 = (1 - s) * x k := by ring
          rw [smul_eq_mul, smul_eq_mul, heq] at hconc
          exact hconc.trans h1
        have hconv_m : m₁ ≤ Real.exp ((1 - s) * x k) := by
          rcases le_or_gt (x k) 0 with hxk_le | hxk_pos
          · have h1 : x k ≤ (1 - s) * x k := by nlinarith [hs.1]
            exact hmin.trans (Real.exp_le_exp.mpr h1)
          · have h1 : 0 ≤ (1 - s) * x k := mul_nonneg (sub_nonneg.mpr hs.2) hxk_pos.le
            have h2 : Real.exp 0 ≤ Real.exp ((1 - s) * x k) := Real.exp_le_exp.mpr h1
            rw [Real.exp_zero] at h2
            exact hmin1.trans h2
        exact ⟨hconv_m, hle_M⟩
      have hn0_norm : ‖invExpMap3 Zs 0‖ = Real.exp ((1 - s) * x 0) := by
        dsimp [invExpMap3, Zs]; rw [norm_neg, Complex.norm_exp]; simp
      have hn1_norm : ‖invExpMap3 Zs 1‖ = Real.exp ((1 - s) * x 1) := by
        dsimp [invExpMap3, Zs]; rw [norm_neg, Complex.norm_exp]; simp
      have hR_le_M : R ≤ M₁ := m5_mixed012_R_bound hR hw0 hw1
        (by rw [hn0_norm]; exact (hle_exp 0 (by simp)).2)
        (by rw [hn1_norm]; exact (hle_exp 1 (by simp)).2) him
      have hn0 : m₁ * c₀ ≤ ‖(R : ℂ) - invExpMap3 Zs 0‖ := by
        have h1 := Complex.abs_im_le_norm ((R : ℂ) - invExpMap3 Zs 0)
        have him0 : ((R : ℂ) - invExpMap3 Zs 0).im =
            Real.exp ((1 - s) * x 0) * Real.sin (θ 0) := by
          have h0 : invExpMap3 Zs 0 =
              -Complex.exp ((((1 - s) * x 0 : ℝ) : ℂ) + (θ 0 : ℂ) * Complex.I) := by
            simp [invExpMap3, Zs]
          rw [h0, sub_neg_eq_add, Complex.add_im, Complex.ofReal_im, Complex.exp_im]; simp
        have hs0 := Real.sin_pos_of_pos_of_lt_pi hθ0 (abs_lt.mp (hθ_lt 0)).2
        rw [him0, abs_of_pos (mul_pos (Real.exp_pos _) hs0)] at h1
        exact (mul_le_mul (hle_exp 0 (by simp)).1 (min_le_left _ _) hc₀_pos.le
          (Real.exp_pos _).le).trans h1
      have hn1 : m₁ * c₀ ≤ ‖(R : ℂ) - invExpMap3 Zs 1‖ := by
        have h1 := Complex.abs_im_le_norm ((R : ℂ) - invExpMap3 Zs 1)
        have him1 : ((R : ℂ) - invExpMap3 Zs 1).im =
            Real.exp ((1 - s) * x 1) * Real.sin (θ 1) := by
          have h0 : invExpMap3 Zs 1 =
              -Complex.exp ((((1 - s) * x 1 : ℝ) : ℂ) + (θ 1 : ℂ) * Complex.I) := by
            simp [invExpMap3, Zs]
          rw [h0, sub_neg_eq_add, Complex.add_im, Complex.ofReal_im, Complex.exp_im]; simp
        have hs1 := Real.sin_pos_of_pos_of_lt_pi hθ1 (abs_lt.mp (hθ_lt 1)).2
        rw [him1, abs_of_pos (mul_pos (Real.exp_pos _) hs1)] at h1
        exact (mul_le_mul (hle_exp 1 (by simp)).1 (min_le_right _ _) hc₀_pos.le
          (Real.exp_pos _).le).trans h1
      have hn2 : Real.log ‖invExpMap3 Zs 2‖ = B := by
        dsimp [invExpMap3, Zs]; rw [norm_neg, Complex.norm_exp]; simp [Real.log_exp]
      rw [kw58MixedSumLog_re 0 1 2 hR (invExpMap3 Zs), hn2]
      have hl0 := Real.log_le_log (mul_pos hm₁_pos hc₀_pos) hn0
      have hl1 := Real.log_le_log (mul_pos hm₁_pos hc₀_pos) hn1
      have hlR := Real.log_le_log hR hR_le_M
      linarith
    exact Or.inr ⟨hexp_mem, fun h => by linarith [h 2], fun h => by linarith [h 0]⟩
  have h0_eq : γ 0 = invExpMap3 Z_B := by
    dsimp [γ, Z_B]; congr 1; ext k; split_ifs with h
    · rfl
    · simp [x, θ, Complex.re_add_im]
  have h1_eq : γ 1 = invExpMap3 Z_0 := by dsimp [γ, Z_0]; congr 1; ext k; split_ifs <;> simp
  rw [← h0_eq]
  exact path_in_m5MixedExtDomain3_of_interval zero_le_one hcont hmem (by rwa [h1_eq])

private lemma mixed012_mem_cc_m5MixedExtDomain3 {W : Fin 3 → ℂ} (hW : W ∈ kw58ExplicitSet3)
    (h0 : (W 0).im < 0) (h1 : (W 1).im < 0) (h2 : 0 < (W 2).im) :
    W ∈ connectedComponentIn m5MixedExtDomain3 basePointInv3 := by
  let Z := invLogMap3 W
  have hZ_strip : Z ∈ TubeDomain logStripBase3 := invLogMap3_mem_tubeDomain_logStripBase3 hW.1
  have hWZ : W = invExpMap3 Z := (invExpMap3_invLogMap3 hW.1).symm
  let x : Fin 3 → ℝ := fun k => (Z k).re
  let θ : Fin 3 → ℝ := fun k => (Z k).im
  have hθ0 : 0 < θ 0 := (invExpMap3_im_neg_iff hZ_strip 0).mp (by rw [← hWZ]; exact h0)
  have hθ1 : 0 < θ 1 := (invExpMap3_im_neg_iff hZ_strip 1).mp (by rw [← hWZ]; exact h1)
  have hθ2 : θ 2 < 0 := (invExpMap3_im_pos_iff hZ_strip 2).mp (by rw [← hWZ]; exact h2)
  let c₀ : ℝ := min (Real.sin (θ 0)) (Real.sin (θ 1))
  let m₁ : ℝ := min (Real.exp (x 0)) (min (Real.exp (x 1)) 1)
  let M₁ : ℝ := max (Real.exp (x 0)) (max (Real.exp (x 1)) 1)
  let B₀ : ℝ := min (Real.log (m₁ * c₀) + Real.log (m₁ * c₀) - Real.log M₁) (2 * Real.log c₀)
  let B : ℝ := min (x 2) B₀ - 1
  have hB_lt_x2 : B < x 2 := by linarith [min_le_left (x 2) B₀]
  have hB_lt_bound : B < Real.log (m₁ * c₀) + Real.log (m₁ * c₀) - Real.log M₁ := by
    have h : B₀ ≤ Real.log (m₁ * c₀) + Real.log (m₁ * c₀) - Real.log M₁ := min_le_left _ _
    linarith [min_le_right (x 2) B₀]
  have hB_lt_c0 : B < 2 * Real.log c₀ := by
    have h : B₀ ≤ 2 * Real.log c₀ := min_le_right _ _
    linarith [min_le_right (x 2) B₀]
  let Z_B : Fin 3 → ℂ := fun k => if k = 2 then (B : ℂ) + (θ 2 : ℂ) * Complex.I else Z k
  have hZ_B_cc : invExpMap3 Z_B ∈ connectedComponentIn m5MixedExtDomain3 basePointInv3 :=
    m5_mixed012_Z_B_mem_cc hZ_strip hθ0 hθ1 hθ2 B hB_lt_bound hB_lt_c0
  let γ : ℝ → Fin 3 → ℂ := fun t => invExpMap3 (fun k =>
    if k = 2 then (((1 - t) * x 2 + t * B : ℝ) : ℂ) + (θ 2 : ℂ) * Complex.I else Z k)
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    refine Continuous.continuousOn (continuous_invExpMap3.comp (continuous_pi fun _ => ?_))
    split_ifs
    · exact (Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))).add continuous_const
    · exact continuous_const
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ m5MixedExtDomain3 := fun t ht => by
    let Zt : Fin 3 → ℂ := fun k =>
      if k = 2 then (((1 - t) * x 2 + t * B : ℝ) : ℂ) + (θ 2 : ℂ) * Complex.I else Z k
    have hZt_strip : Zt ∈ TubeDomain logStripBase3 := fun k => by
      fin_cases k <;> simp [Zt, θ, hZ_strip 0, hZ_strip 1, hZ_strip 2]
    have hcut := invExpMap3_mem_invariantCutDomain3 hZt_strip
    have hw0 := (invExpMap3_im_neg_iff hZt_strip 0).mpr (by simpa [Zt] using hθ0)
    have hw1 := (invExpMap3_im_neg_iff hZt_strip 1).mpr (by simpa [Zt] using hθ1)
    have hw2 := (invExpMap3_im_pos_iff hZt_strip 2).mpr (by simpa [Zt] using hθ2)
    have hexp_mem : invExpMap3 Zt ∈ kw58ExplicitSet3 := by
      refine mem_kw58ExplicitSet3_of_mixed012 hcut hw0 hw1 hw2 (fun R hR him => ?_)
      have him_W : (kw58MixedSumLog 0 1 2 R W).im = 2 * Real.pi := by
        rw [kw58MixedSumLog_im 0 1 2 hR W]
        rw [kw58MixedSumLog_im 0 1 2 hR (invExpMap3 Zt)] at him
        have h0_eq : invExpMap3 Zt 0 = W 0 := by rw [hWZ]; rfl
        have h1_eq : invExpMap3 Zt 1 = W 1 := by rw [hWZ]; rfl
        have h2_arg : (-invExpMap3 Zt 2).arg = (-W 2).arg := by
          rw [neg_invExpMap3_arg hZt_strip 2, hWZ, neg_invExpMap3_arg hZ_strip 2]
          simp [Zt, θ]
        rwa [h0_eq, h1_eq, h2_arg] at him
      have hre_W : 0 < (kw58MixedSumLog 0 1 2 R W).re := hW.2.2.2.1 R hR him_W
      have h0_eq : invExpMap3 Zt 0 = W 0 := by rw [hWZ]; rfl
      have h1_eq : invExpMap3 Zt 1 = W 1 := by rw [hWZ]; rfl
      have hn2_W : Real.log ‖W 2‖ = x 2 := by
        rw [hWZ]; dsimp [invExpMap3, x]; rw [norm_neg, Complex.norm_exp, Real.log_exp]
      have hn2_Zt : Real.log ‖invExpMap3 Zt 2‖ = (1 - t) * x 2 + t * B := by
        dsimp [invExpMap3, Zt]; rw [norm_neg, Complex.norm_exp]; simp [Real.log_exp]
      rw [kw58MixedSumLog_re 0 1 2 hR (invExpMap3 Zt), h0_eq, h1_eq, hn2_Zt]
      rw [kw58MixedSumLog_re 0 1 2 hR W, hn2_W] at hre_W
      have hx_le : (1 - t) * x 2 + t * B ≤ x 2 := by nlinarith [ht.1, ht.2, hB_lt_x2]
      linarith
    exact Or.inr ⟨hexp_mem, fun h => by linarith [h 2], fun h => by linarith [h 0]⟩
  have h0_eq : γ 0 = W := by
    rw [hWZ]; dsimp [γ]; congr 1; ext k; split_ifs with h
    · rw [h]; simp [x, θ, Complex.re_add_im]
    · rfl
  have h1_eq : γ 1 = invExpMap3 Z_B := by dsimp [γ, Z_B]; congr 1; ext k; split_ifs <;> simp
  rw [← h0_eq]
  exact path_in_m5MixedExtDomain3_of_interval zero_le_one hcont hmem (by rwa [h1_eq])

private lemma conjInv3_invol_m5 (W : Fin 3 → ℂ) : conjInv3 (conjInv3 W) = W := by
  ext k; exact Complex.conj_conj (W k)

theorem isConnected_m5MixedExtDomain3 : IsConnected m5MixedExtDomain3 := by
  have h_sub : m5MixedExtDomain3 ⊆ connectedComponentIn m5MixedExtDomain3 basePointInv3 := by
    rintro W (hW_d1 | ⟨hW_exp, h_nneg, h_npos⟩)
    · exact m5D1Domain3_subset_cc_m5MixedExtDomain3 hW_d1
    · by_cases him0 : ∃ k : Fin 3, (W k).im = 0
      · obtain ⟨k₀, hk₀⟩ := him0
        exact m5D1Domain3_subset_cc_m5MixedExtDomain3 (mem_m5D1Domain3_of_im_zero hW_exp.1 hk₀)
      · push Not at him0
        rcases lt_or_gt_of_ne (him0 0) with h0n | h0p <;>
          rcases lt_or_gt_of_ne (him0 1) with h1n | h1p <;>
          rcases lt_or_gt_of_ne (him0 2) with h2n | h2p
        · exact False.elim (h_nneg fun k => by fin_cases k <;> assumption)
        · exact mixed012_mem_cc_m5MixedExtDomain3 hW_exp h0n h1n h2p
        · have hW' := kw58ExplicitSet3_perm_invariant (Equiv.swap 0 1) hW_exp
          have h01_swap : ∀ k : Fin 3, permInv3 (Equiv.swap 0 1) W k =
              if k = 0 then W 0 else if k = 1 then W 2 else W 1 := fun k => by
            fin_cases k <;> rfl
          have hcc := mixed012_mem_cc_m5MixedExtDomain3 hW'
            (by rw [h01_swap]; simpa using h0n)
            (by rw [h01_swap]; simpa using h2n)
            (by rw [h01_swap]; simpa using h1p)
          have hback := cc_m5MixedExtDomain3_perm_invariant (Equiv.swap 0 1) hcc
          have hsw : permInv3 (Equiv.swap 0 1) (permInv3 (Equiv.swap 0 1) W) = W := by
            rw [← m5_permInv3_mul, Equiv.swap_mul_self, m5_permInv3_one]
          rwa [hsw] at hback
        · have hWc := kw58ExplicitSet3_conj_invariant hW_exp
          have hWc' := kw58ExplicitSet3_perm_invariant (Equiv.swap 1 2) hWc
          have h12_swap : ∀ k : Fin 3, permInv3 (Equiv.swap 1 2) (conjInv3 W) k =
              if k = 0 then conjInv3 W 2 else if k = 1 then conjInv3 W 1
              else conjInv3 W 0 := fun k => by fin_cases k <;> rfl
          have hcc := mixed012_mem_cc_m5MixedExtDomain3 hWc'
            (by rw [h12_swap]; simpa [conjInv3] using h2p)
            (by rw [h12_swap]; simpa [conjInv3] using h1p)
            (by rw [h12_swap]; simpa [conjInv3] using h0n)
          have hback := cc_m5MixedExtDomain3_perm_invariant (Equiv.swap 1 2) hcc
          have hsw : permInv3 (Equiv.swap 1 2) (permInv3 (Equiv.swap 1 2) (conjInv3 W)) =
              conjInv3 W := by
            rw [← m5_permInv3_mul, Equiv.swap_mul_self, m5_permInv3_one]
          rw [hsw] at hback
          simpa [conjInv3_invol_m5] using cc_m5MixedExtDomain3_conj_invariant hback
        · have hW' := kw58ExplicitSet3_perm_invariant (Equiv.swap 1 2) hW_exp
          have h12_swap : ∀ k : Fin 3, permInv3 (Equiv.swap 1 2) W k =
              if k = 0 then W 2 else if k = 1 then W 1 else W 0 := fun k => by
            fin_cases k <;> rfl
          have hcc := mixed012_mem_cc_m5MixedExtDomain3 hW'
            (by rw [h12_swap]; simpa using h2n)
            (by rw [h12_swap]; simpa using h1n)
            (by rw [h12_swap]; simpa using h0p)
          have hback := cc_m5MixedExtDomain3_perm_invariant (Equiv.swap 1 2) hcc
          have hsw : permInv3 (Equiv.swap 1 2) (permInv3 (Equiv.swap 1 2) W) = W := by
            rw [← m5_permInv3_mul, Equiv.swap_mul_self, m5_permInv3_one]
          rwa [hsw] at hback
        · have hWc := kw58ExplicitSet3_conj_invariant hW_exp
          have hWc' := kw58ExplicitSet3_perm_invariant (Equiv.swap 0 1) hWc
          have h01_swap : ∀ k : Fin 3, permInv3 (Equiv.swap 0 1) (conjInv3 W) k =
              if k = 0 then conjInv3 W 0 else if k = 1 then conjInv3 W 2
              else conjInv3 W 1 := fun k => by fin_cases k <;> rfl
          have hcc := mixed012_mem_cc_m5MixedExtDomain3 hWc'
            (by rw [h01_swap]; simpa [conjInv3] using h0p)
            (by rw [h01_swap]; simpa [conjInv3] using h2p)
            (by rw [h01_swap]; simpa [conjInv3] using h1n)
          have hback := cc_m5MixedExtDomain3_perm_invariant (Equiv.swap 0 1) hcc
          have hsw : permInv3 (Equiv.swap 0 1) (permInv3 (Equiv.swap 0 1) (conjInv3 W)) =
              conjInv3 W := by
            rw [← m5_permInv3_mul, Equiv.swap_mul_self, m5_permInv3_one]
          rw [hsw] at hback
          simpa [conjInv3_invol_m5] using cc_m5MixedExtDomain3_conj_invariant hback
        · have hWc := kw58ExplicitSet3_conj_invariant hW_exp
          have hcc := mixed012_mem_cc_m5MixedExtDomain3 hWc
            (by simp [conjInv3, h0p]) (by simp [conjInv3, h1p]) (by simp [conjInv3, h2n])
          simpa [conjInv3_invol_m5] using cc_m5MixedExtDomain3_conj_invariant hcc
        · exact False.elim (h_npos fun k => by fin_cases k <;> assumption)
  have heq : m5MixedExtDomain3 = connectedComponentIn m5MixedExtDomain3 basePointInv3 :=
    Set.Subset.antisymm h_sub (connectedComponentIn_subset _ _)
  rw [heq]
  exact isConnected_connectedComponentIn_iff.mpr basePointInv3_mem_m5MixedExtDomain3

end

end QFT
