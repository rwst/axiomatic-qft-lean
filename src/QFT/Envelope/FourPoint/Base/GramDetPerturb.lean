import QFT.Envelope.Core.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import QFT.Envelope.FourPoint.Base.GramDet4

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix
namespace QFT
noncomputable section

private lemma p52_invariantMap4_drop23_of_proportional {z : Fin 4 → Fin 4 → ℂ}
    (hprop : ∀ a : Fin 3, diffTuple4 z a 3 = Complex.I * diffTuple4 z a 2) :
    invariantMap4 (p52_drop23 z) = invariantMap4 z := by
  have hdiff : ∀ a : Fin 3,
      diffTuple4 (p52_drop23 z) a = p52_drop23Vec (diffTuple4 z a) := by
    intro a
    ext μ
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
      rcases p52_fin3_cases a with rfl | rfl | rfl <;>
      simp [diffTuple4, p52_drop23, p52_drop23Vec]
  have hbil : ∀ a b : Fin 3,
      complexMinkowskiBilin (diffTuple4 (p52_drop23 z) a) (diffTuple4 (p52_drop23 z) b) =
        complexMinkowskiBilin (diffTuple4 z a) (diffTuple4 z b) := by
    intro a b
    rw [hdiff a, hdiff b, p52_complexMinkowskiBilin_explicit, p52_complexMinkowskiBilin_explicit]
    dsimp [p52_drop23Vec]
    rw [hprop a, hprop b]
    have hid : diffTuple4 z a 2 * diffTuple4 z b 2 +
        Complex.I * diffTuple4 z a 2 * (Complex.I * diffTuple4 z b 2) = 0 := by
      calc diffTuple4 z a 2 * diffTuple4 z b 2 +
            Complex.I * diffTuple4 z a 2 * (Complex.I * diffTuple4 z b 2)
          = (1 + Complex.I ^ 2) * (diffTuple4 z a 2 * diffTuple4 z b 2) := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
    linear_combination hid
  exact p52_gramMatrix4_eq_of_diffs _ _ hbil

private lemma p52_yzScale_sq {s : ℂ} (hs : s ≠ 0) :
    ((s + s⁻¹) / 2) ^ 2 + ((s - s⁻¹) / (2 * Complex.I)) ^ 2 = 1 := by
  field_simp [hs, Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

private noncomputable def p52_yzScale (s : ℂ) (hs : s ≠ 0) : SpecialSpecialComplexLorentzGroup :=
  givensToSpecialComplexLorentz
    (IsGivens.yz ((s + s⁻¹) / 2) ((s - s⁻¹) / (2 * Complex.I)) (p52_yzScale_sq hs))

private lemma p52_yzScale_fixes_first2 (s : ℂ) (hs : s ≠ 0) (x0 x1 : ℂ) :
    (p52_yzScale s hs) • ![x0, x1, 0, 0] = ![x0, x1, 0, 0] := by
  change givens_yz ((s + s⁻¹) / 2) ((s - s⁻¹) / (2 * Complex.I)) *ᵥ ![x0, x1, 0, 0] = _
  rw [givens_yz_mulVec]
  ext μ
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp

private lemma p52_yzScale_mul_plus (s : ℂ) (hs : s ≠ 0) (y : ℂ) :
    (p52_yzScale s hs) • ![0, 0, y, Complex.I * y] =
      ![0, 0, s⁻¹ * y, Complex.I * (s⁻¹ * y)] := by
  change givens_yz ((s + s⁻¹) / 2) ((s - s⁻¹) / (2 * Complex.I)) *ᵥ
    ![0, 0, y, Complex.I * y] = _
  rw [givens_yz_mulVec]
  ext μ
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
  · simp
  · simp
  · change ((s + s⁻¹) / 2) * y - ((s - s⁻¹) / (2 * Complex.I)) * (Complex.I * y) = s⁻¹ * y
    field_simp [hs, Complex.I_ne_zero]
    ring
  · change ((s - s⁻¹) / (2 * Complex.I)) * y + ((s + s⁻¹) / 2) * (Complex.I * y) =
      Complex.I * (s⁻¹ * y)
    field_simp [hs, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring

private lemma p52_yzScale_mul_minus (s : ℂ) (hs : s ≠ 0) (y : ℂ) :
    (p52_yzScale s hs) • ![0, 0, y, -(Complex.I * y)] =
      ![0, 0, s * y, -(Complex.I * (s * y))] := by
  change givens_yz ((s + s⁻¹) / 2) ((s - s⁻¹) / (2 * Complex.I)) *ᵥ
    ![0, 0, y, -(Complex.I * y)] = _
  rw [givens_yz_mulVec]
  ext μ
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
  · simp
  · simp
  · change ((s + s⁻¹) / 2) * y - ((s - s⁻¹) / (2 * Complex.I)) * (-(Complex.I * y)) = s * y
    field_simp [hs, Complex.I_ne_zero]
    ring
  · change ((s - s⁻¹) / (2 * Complex.I)) * y + ((s + s⁻¹) / 2) * (-(Complex.I * y)) =
      -(Complex.I * (s * y))
    field_simp [hs, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring

private lemma p52_norm_mulVec_bound (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin 4 → ℂ, ‖M *ᵥ x‖ ≤ C * ‖x‖ := by
  let C : ℝ := 1 + ∑ i : Fin 4, ∑ j : Fin 4, ‖M i j‖
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun x => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_pos.le (norm_nonneg x))]
  intro i
  change ‖∑ j : Fin 4, M i j * x j‖ ≤ C * ‖x‖
  calc
    ‖∑ j : Fin 4, M i j * x j‖ ≤ ∑ j : Fin 4, ‖M i j * x j‖ := norm_sum_le _ _
    _ = ∑ j : Fin 4, ‖M i j‖ * ‖x j‖ := by simp only [norm_mul]
    _ ≤ ∑ j : Fin 4, ‖M i j‖ * ‖x‖ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)
    _ = (∑ j : Fin 4, ‖M i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right
          (le_trans (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (Finset.mem_univ i)) (le_add_of_nonneg_left zero_le_one))
          (norm_nonneg _)

private lemma p52_exists_givens_null_spatial_target {u : Fin 4 → ℂ}
    (hu_null : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0)
    (hu_ne : ¬ (u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0))
    {ρ : ℂ} (hρ : ρ ≠ 0) :
    ∃ G : Matrix (Fin 4) (Fin 4) ℂ, IsGivens G ∧ (∀ α : ℂ, G *ᵥ ![α, 0, 0, 0] = ![α, 0, 0, 0]) ∧
      G *ᵥ u = ![u 0, ρ, 0, Complex.I * ρ] := by
  have h_step0 : ∃ G0 : Matrix (Fin 4) (Fin 4) ℂ, IsGivens G0 ∧
      (∀ α : ℂ, G0 *ᵥ ![α, 0, 0, 0] = ![α, 0, 0, 0]) ∧
      (G0 *ᵥ u) 0 = u 0 ∧ (G0 *ᵥ u) 1 ≠ 0 ∧
      (G0 *ᵥ u) 1 ^ 2 + (G0 *ᵥ u) 2 ^ 2 + (G0 *ᵥ u) 3 ^ 2 = 0 := by
    by_cases h1 : u 1 ≠ 0
    · refine ⟨1, IsGivens.one, fun _ => Matrix.one_mulVec _, ?_, ?_, ?_⟩ <;>
        simp [Matrix.one_mulVec, h1, hu_null]
    · push Not at h1
      by_cases h2 : u 2 ≠ 0
      · refine ⟨givens_xy 0 (-1), IsGivens.xy 0 (-1) (by norm_num), fun α => ?_, ?_, ?_, ?_⟩
        · rw [givens_xy_mulVec]; ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
        · rw [givens_xy_mulVec]; rfl
        · rw [givens_xy_mulVec]; simpa [h1] using h2
        · rw [givens_xy_mulVec]
          change (0 * u 1 - (-1) * u 2) ^ 2 + ((-1) * u 1 + 0 * u 2) ^ 2 + u 3 ^ 2 = 0
          linear_combination hu_null
      · push Not at h2
        have h3 : u 3 ≠ 0 := fun h30 => hu_ne ⟨h1, h2, h30⟩
        refine ⟨givens_zx 0 1, IsGivens.zx 0 1 (by norm_num), fun α => ?_, ?_, ?_, ?_⟩
        · rw [givens_zx_mulVec]; ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
        · rw [givens_zx_mulVec]; rfl
        · rw [givens_zx_mulVec]; simpa [h1] using h3
        · rw [givens_zx_mulVec]
          change (0 * u 1 + 1 * u 3) ^ 2 + u 2 ^ 2 + (-(1) * u 1 + 0 * u 3) ^ 2 = 0
          linear_combination hu_null
  obtain ⟨G0, hG0, hG0_e0, hw0, hw1, hw_null⟩ := h_step0
  let w := G0 *ᵥ u
  have hw1' : w 1 ≠ 0 := hw1
  change w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 0 at hw_null
  let q := Complex.I * w 1
  have hq_ne : q ≠ 0 := mul_ne_zero Complex.I_ne_zero hw1'
  let c := w 3 / q
  let s := w 2 / q
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s, q]
    field_simp [hw1', Complex.I_ne_zero]
    rw [Complex.I_sq]
    linear_combination hw_null
  let G1 := givens_yz c s
  have hG1 : IsGivens G1 := IsGivens.yz c s hcs
  have hG1_e0 : ∀ α : ℂ, G1 *ᵥ ![α, 0, 0, 0] = ![α, 0, 0, 0] := fun α => by
    dsimp [G1]; rw [givens_yz_mulVec]
    ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
  have hG1_w : G1 *ᵥ w = ![u 0, w 1, 0, Complex.I * w 1] := by
    dsimp [G1]; rw [givens_yz_mulVec]
    ext μ
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · exact hw0
    · rfl
    · change c * w 2 - s * w 3 = 0
      dsimp [c, s]; ring
    · change s * w 2 + c * w 3 = Complex.I * w 1
      dsimp [c, s, q]
      field_simp [hw1', Complex.I_ne_zero]
      rw [Complex.I_sq]
      linear_combination hw_null
  let cd := (ρ / w 1 + w 1 / ρ) / 2
  let sd := -(Complex.I * (ρ / w 1 - w 1 / ρ) / 2)
  have hcd : cd ^ 2 + sd ^ 2 = 1 := by
    dsimp [cd, sd]
    field_simp [hw1', hρ, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  let G2 := givens_zx cd sd
  have hG2 : IsGivens G2 := IsGivens.zx cd sd hcd
  have hG2_e0 : ∀ α : ℂ, G2 *ᵥ ![α, 0, 0, 0] = ![α, 0, 0, 0] := fun α => by
    dsimp [G2]; rw [givens_zx_mulVec]
    ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
  refine ⟨G2 * (G1 * G0), IsGivens.mul hG2 (IsGivens.mul hG1 hG0), fun α => ?_, ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hG0_e0, hG1_e0, hG2_e0]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change G2 *ᵥ (G1 *ᵥ w) = ![u 0, ρ, 0, Complex.I * ρ]
    rw [hG1_w]
    dsimp [G2]
    rw [givens_zx_mulVec]
    ext μ
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
    · simp
    · change cd * w 1 + sd * (Complex.I * w 1) = ρ
      dsimp [cd, sd]
      field_simp [hw1', hρ, Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    · simp
    · change -sd * w 1 + cd * (Complex.I * w 1) = Complex.I * ρ
      dsimp [cd, sd]
      field_simp [hw1', hρ, Complex.I_ne_zero]
      ring

private lemma p52_reduce_pair_e0_e1 {u0 u1 : Fin 4 → ℂ} {α β s : ℂ}
    (hα : α ≠ 0) (hs : s ≠ 0)
    (hu0 : complexMinkowskiSq u0 = α ^ 2)
    (hu01 : complexMinkowskiBilin u0 u1 = α * β)
    (hu1 : complexMinkowskiSq u1 = β ^ 2 - s ^ 2) :
    ∃ Λ : SpecialSpecialComplexLorentzGroup,
      Λ • u0 = ![α, 0, 0, 0] ∧ Λ • u1 = ![β, s, 0, 0] := by
  have he0 : (α⁻¹ • u0) 0 ^ 2 -
      ((α⁻¹ • u0) 1 ^ 2 + (α⁻¹ • u0) 2 ^ 2 + (α⁻¹ • u0) 3 ^ 2) = 1 := by
    rw [complexMinkowskiSq_explicit] at hu0
    simp only [Pi.smul_apply, smul_eq_mul]
    calc (α⁻¹ * u0 0) ^ 2 -
          ((α⁻¹ * u0 1) ^ 2 + (α⁻¹ * u0 2) ^ 2 + (α⁻¹ * u0 3) ^ 2)
        = (u0 0 ^ 2 - u0 1 ^ 2 - u0 2 ^ 2 - u0 3 ^ 2) / α ^ 2 := by ring
      _ = α ^ 2 / α ^ 2 := by rw [hu0]
      _ = 1 := div_self (pow_ne_zero 2 hα)
  obtain ⟨G1, hG1, hG1_e0⟩ := reduce_to_e0 (α⁻¹ • u0) he0
  let Λ1 := givensToSpecialComplexLorentz hG1
  have hΛ1_u0 : Λ1 • u0 = ![α, 0, 0, 0] := by
    have hmul : α • (Λ1 • (α⁻¹ • u0)) = α • ![1, 0, 0, 0] := congrArg (α • ·) hG1_e0
    have hsc : Λ1 • (α⁻¹ • u0) = α⁻¹ • (Λ1 • u0) := by
      change G1 *ᵥ (α⁻¹ • u0) = α⁻¹ • (G1 *ᵥ u0)
      exact Matrix.mulVec_smul G1 α⁻¹ u0
    rw [hsc, smul_smul, mul_inv_cancel₀ hα, one_smul] at hmul
    rw [hmul]
    ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
  let v := Λ1 • u1
  have hv0 : v 0 = β := by
    have hbil := p52_complexMinkowskiBilin_lorentz_invariant Λ1 u0 u1
    rw [hΛ1_u0, hu01, p52_complexMinkowskiBilin_explicit] at hbil
    change α * v 0 - 0 * v 1 - 0 * v 2 - 0 * v 3 = α * β at hbil
    have heq : α * v 0 = α * β := by linear_combination hbil
    exact mul_left_cancel₀ hα heq
  have hv_sq : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = s ^ 2 := by
    have hsq := complexMinkowskiSq_lorentz_invariant Λ1 u1
    change complexMinkowskiSq v = complexMinkowskiSq u1 at hsq
    rw [complexMinkowskiSq_explicit, hv0, hu1] at hsq
    linear_combination -hsq
  let w : Fin 4 → ℂ := s⁻¹ • ![0, v 1, v 2, v 3]
  have hw0 : w 0 = 0 := by dsimp [w]; simp
  have hwm : w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 = 1 := by
    have hw1 : w 1 = s⁻¹ * v 1 := rfl
    have hw2 : w 2 = s⁻¹ * v 2 := rfl
    have hw3 : w 3 = s⁻¹ * v 3 := rfl
    rw [hw1, hw2, hw3]
    calc (s⁻¹ * v 1) ^ 2 + (s⁻¹ * v 2) ^ 2 + (s⁻¹ * v 3) ^ 2
        = (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / s ^ 2 := by ring
      _ = s ^ 2 / s ^ 2 := by rw [hv_sq]
      _ = 1 := div_self (pow_ne_zero 2 hs)
  obtain ⟨G2, hG2, hG2_0, hG2_w0, hG2_w1, hG2_w2, hG2_w3⟩ :=
    reduce_spatial_3d_to_e1 w hw0 hwm
  let Λ2 := givensToSpecialComplexLorentz hG2
  refine ⟨Λ2 * Λ1, ?_, ?_⟩
  · rw [p52_complexLorentz_mul_smul, hΛ1_u0]
    change G2 *ᵥ ![α, 0, 0, 0] = ![α, 0, 0, 0]
    have hdec : ![α, 0, 0, 0] = α • ![1, 0, 0, 0] := by
      ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
    have hGe0 : G2 *ᵥ ![1, 0, 0, 0] = ![1, 0, 0, 0] := hG2_0
    rw [hdec, Matrix.mulVec_smul, hGe0]
  · rw [p52_complexLorentz_mul_smul]
    change G2 *ᵥ v = ![β, s, 0, 0]
    have hv_dec : v = β • ![1, 0, 0, 0] + s • w := by
      ext μ
      rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
        simp [w, hv0, mul_inv_cancel_left₀ hs]
    rw [hv_dec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hGe0 : G2 *ᵥ ![1, 0, 0, 0] = ![1, 0, 0, 0] := hG2_0
    have hGw : G2 *ᵥ w = ![0, 1, 0, 0] := by
      ext μ
      rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
      · exact hG2_w0
      · exact hG2_w1
      · exact hG2_w2
      · exact hG2_w3
    rw [hGe0, hGw]
    ext μ
    rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp

private lemma p52_rank2_approx {u0 u1 n v0 v1 : Fin 4 → ℂ} {α β Δ : ℂ}
    (hα : α ≠ 0) (hΔ : Δ ≠ 0)
    (hu0 : complexMinkowskiSq u0 = α ^ 2) (hv0 : complexMinkowskiSq v0 = α ^ 2)
    (hu01 : complexMinkowskiBilin u0 u1 = α * β) (hv01 : complexMinkowskiBilin v0 v1 = α * β)
    (hu1 : complexMinkowskiSq u1 = β ^ 2 - Δ) (hv1 : complexMinkowskiSq v1 = β ^ 2 - Δ)
    (hn0 : complexMinkowskiBilin u0 n = 0) (hn1 : complexMinkowskiBilin u1 n = 0)
    (hnn : complexMinkowskiSq n = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ : SpecialSpecialComplexLorentzGroup,
      Λ • u0 = v0 ∧ Λ • u1 = v1 ∧ ‖Λ • n‖ < ε := by
  let s := p52_csqrt Δ
  have hs_sq : s ^ 2 = Δ := p52_csqrt_sq Δ
  have hs_ne : s ≠ 0 := fun h0 => hΔ (by rw [← hs_sq, h0]; ring)
  rw [← hs_sq] at hu1 hv1
  obtain ⟨Λu, hΛu0, hΛu1⟩ := p52_reduce_pair_e0_e1 hα hs_ne hu0 hu01 hu1
  obtain ⟨Λv, hΛv0, hΛv1⟩ := p52_reduce_pair_e0_e1 hα hs_ne hv0 hv01 hv1
  obtain ⟨C, hC_pos, hC⟩ := p52_norm_mulVec_bound (Λv⁻¹).val.val
  let m := Λu • n
  have hm0 : m 0 = 0 := by
    have hbil := p52_complexMinkowskiBilin_lorentz_invariant Λu u0 n
    rw [hΛu0, hn0, p52_complexMinkowskiBilin_explicit] at hbil
    change α * m 0 - 0 * m 1 - 0 * m 2 - 0 * m 3 = 0 at hbil
    have heq : α * m 0 = 0 := by linear_combination hbil
    exact (mul_eq_zero.mp heq).resolve_left hα
  have hm1 : m 1 = 0 := by
    have hbil := p52_complexMinkowskiBilin_lorentz_invariant Λu u1 n
    rw [hΛu1, hn1, p52_complexMinkowskiBilin_explicit] at hbil
    change β * m 0 - s * m 1 - 0 * m 2 - 0 * m 3 = 0 at hbil
    rw [hm0] at hbil
    have heq : s * m 1 = 0 := by linear_combination -hbil
    exact (mul_eq_zero.mp heq).resolve_left hs_ne
  have hm_sq : m 2 ^ 2 + m 3 ^ 2 = 0 := by
    have hsq := complexMinkowskiSq_lorentz_invariant Λu n
    change complexMinkowskiSq m = complexMinkowskiSq n at hsq
    rw [complexMinkowskiSq_explicit, hnn, hm0, hm1] at hsq
    linear_combination -hsq
  have hfac : (m 3 - Complex.I * m 2) * (m 3 + Complex.I * m 2) = 0 := by
    calc (m 3 - Complex.I * m 2) * (m 3 + Complex.I * m 2)
        = m 3 ^ 2 - Complex.I ^ 2 * m 2 ^ 2 := by ring
      _ = m 2 ^ 2 + m 3 ^ 2 := by rw [Complex.I_sq]; ring
      _ = 0 := hm_sq
  let δ : ℝ := ε / (2 * C)
  have hδ_pos : 0 < δ := by positivity
  let tR : ℝ := max 1 ((‖m 2‖ + 1) / δ)
  have htR_pos : 0 < tR := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_ne : (tR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htR_pos)
  have hm_form : m = ![0, 0, m 2, Complex.I * m 2] ∨ m = ![0, 0, m 2, -(Complex.I * m 2)] := by
    rcases mul_eq_zero.mp hfac with h_pl | h_mn
    · left; ext μ
      rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
      · exact hm0
      · exact hm1
      · rfl
      · exact sub_eq_zero.mp h_pl
    · right; ext μ
      rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
      · exact hm0
      · exact hm1
      · rfl
      · exact eq_neg_of_add_eq_zero_left h_mn
  have h_scale_exists : ∃ S : SpecialSpecialComplexLorentzGroup,
      S • ![α, 0, 0, 0] = ![α, 0, 0, 0] ∧ S • ![β, s, 0, 0] = ![β, s, 0, 0] ∧
      ‖S • m‖ ≤ δ := by
    rcases hm_form with hmp | hmm
    · refine ⟨p52_yzScale (tR : ℂ) ht_ne, p52_yzScale_fixes_first2 _ _ α 0,
        p52_yzScale_fixes_first2 _ _ β s, ?_⟩
      rw [hmp, p52_yzScale_mul_plus]
      rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
      have hm2_le : ‖m 2‖ / tR ≤ δ := by
        have h1 : (‖m 2‖ + 1) / δ ≤ tR := le_max_right _ _
        have h2 : ‖m 2‖ ≤ δ * tR := by
          have := mul_le_mul_of_nonneg_right h1 hδ_pos.le
          rw [div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at this
          linarith
        exact (div_le_iff₀ htR_pos).mpr h2
      intro μ
      rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
      · simp [hδ_pos.le]
      · simp [hδ_pos.le]
      · change ‖(tR : ℂ)⁻¹ * m 2‖ ≤ δ
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg htR_pos.le,
          inv_mul_eq_div]
        exact hm2_le
      · change ‖Complex.I * ((tR : ℂ)⁻¹ * m 2)‖ ≤ δ
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg htR_pos.le, inv_mul_eq_div]
        exact hm2_le
    · have htinv_ne : ((tR⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt htR_pos))
      refine ⟨p52_yzScale ((tR⁻¹ : ℝ) : ℂ) htinv_ne, p52_yzScale_fixes_first2 _ _ α 0,
        p52_yzScale_fixes_first2 _ _ β s, ?_⟩
      rw [hmm, p52_yzScale_mul_minus]
      rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
      have hm2_le : ‖m 2‖ / tR ≤ δ := by
        have h1 : (‖m 2‖ + 1) / δ ≤ tR := le_max_right _ _
        have h2 : ‖m 2‖ ≤ δ * tR := by
          have := mul_le_mul_of_nonneg_right h1 hδ_pos.le
          rw [div_mul_cancel₀ _ (ne_of_gt hδ_pos)] at this
          linarith
        exact (div_le_iff₀ htR_pos).mpr h2
      intro μ
      rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
      · simp [hδ_pos.le]
      · simp [hδ_pos.le]
      · change ‖((tR⁻¹ : ℝ) : ℂ) * m 2‖ ≤ δ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr htR_pos.le),
          inv_mul_eq_div]
        exact hm2_le
      · change ‖-(Complex.I * (((tR⁻¹ : ℝ) : ℂ) * m 2))‖ ≤ δ
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr htR_pos.le), inv_mul_eq_div]
        exact hm2_le
  obtain ⟨S, hS0, hS1, hSm⟩ := h_scale_exists
  refine ⟨Λv⁻¹ * (S * Λu), ?_, ?_, ?_⟩
  · rw [p52_complexLorentz_mul_smul, p52_complexLorentz_mul_smul, hΛu0, hS0, ← hΛv0,
      p52_complexLorentz_inv_smul_smul]
  · rw [p52_complexLorentz_mul_smul, p52_complexLorentz_mul_smul, hΛu1, hS1, ← hΛv1,
      p52_complexLorentz_inv_smul_smul]
  · rw [p52_complexLorentz_mul_smul, p52_complexLorentz_mul_smul]
    change ‖(Λv⁻¹).val.val *ᵥ (S • m)‖ < ε
    calc ‖(Λv⁻¹).val.val *ᵥ (S • m)‖ ≤ C * ‖S • m‖ := hC (S • m)
      _ ≤ C * δ := mul_le_mul_of_nonneg_left hSm hC_pos.le
      _ = ε / 2 := by dsimp [δ]; field_simp [ne_of_gt hC_pos]
      _ < ε := half_lt_self hε

private def p52_shift3 (x : Fin 4 → Fin 4 → ℂ) : Fin 4 → Fin 4 → ℂ :=
  fun i => x i - x 3

private lemma p52_extendedTube_add_const_iff (z : Fin 4 → Fin 4 → ℂ) (a : Fin 4 → ℂ) :
    (fun i => z i + a) ∈ extended_tube_n 4 ↔ z ∈ extended_tube_n 4 := by
  constructor
  · intro h
    have h2 := extended_tube_add_const 4 (-a) h
    have heq : (fun i => (z i + a) + -a) = z := by ext i μ; simp
    rwa [heq] at h2
  · exact extended_tube_add_const 4 a

private lemma p52_extendedTube_of_approx_shift3 {z w : Fin 4 → Fin 4 → ℂ}
    (hw : w ∈ forward_tube_n 4)
    (happrox : ∀ ε > 0, ∃ Λ : SpecialSpecialComplexLorentzGroup,
      ‖Λ • p52_shift3 z - p52_shift3 w‖ < ε) :
    z ∈ extended_tube_n 4 := by
  have hw_sh : p52_shift3 w ∈ extended_tube_n 4 :=
    (p52_extendedTube_add_const_iff w (-w 3)).mpr (forward_tube_subset_extended_tube_n 4 hw)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (extended_tube_is_open 4) (p52_shift3 w) hw_sh
  obtain ⟨Λ, hΛ⟩ := happrox ε hε
  have hmem : Λ • p52_shift3 z ∈ Metric.ball (p52_shift3 w) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hΛ
  have hsh : p52_shift3 z ∈ extended_tube_n 4 :=
    (extended_tube_n_smul_iff 4 Λ (p52_shift3 z)).mp (hball hmem)
  exact (p52_extendedTube_add_const_iff z (-z 3)).mp hsh

private lemma p52_shift3_eq_diffsToCfg (x : Fin 4 → Fin 4 → ℂ) :
    p52_shift3 x = p52_diffsToCfg (diffTuple4 x 0) (diffTuple4 x 1) (diffTuple4 x 2) := by
  ext i μ
  rcases p52_fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [p52_shift3, p52_diffsToCfg, diffTuple4]

private lemma p52_drop23Vec_linear (c d : ℂ) (x y : Fin 4 → ℂ) :
    p52_drop23Vec (c • x + d • y) = c • p52_drop23Vec x + d • p52_drop23Vec y := by
  ext μ
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [p52_drop23Vec]

private lemma p52_drop23Vec_sub (x y : Fin 4 → ℂ) :
    p52_drop23Vec (x - y) = p52_drop23Vec x - p52_drop23Vec y := by
  ext μ
  rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [p52_drop23Vec]

private lemma p52_rank2_saturation_aux {z w : Fin 4 → Fin 4 → ℂ}
    (hw : w ∈ forward_tube_n 4)
    (c01 c02 d01 d02 a1 b1 g1 a2 b2 g2 α β Δ k0 k1 : ℂ)
    (hα : α ≠ 0) (hΔ : Δ ≠ 0)
    (hrec : ∀ x : Fin 4 → Fin 4 → ℂ,
      let u0 := diffTuple4 x 0
      let u1 := c01 • diffTuple4 x 1 + c02 • diffTuple4 x 2
      let r := d01 • diffTuple4 x 1 + d02 • diffTuple4 x 2
      diffTuple4 x 1 = a1 • u0 + b1 • u1 + g1 • r ∧
      diffTuple4 x 2 = a2 • u0 + b2 • u1 + g2 • r)
    (hu0_sq : ∀ x, x = z ∨ x = w → complexMinkowskiSq (diffTuple4 x 0) = α ^ 2)
    (hu01_bil : ∀ x, x = z ∨ x = w →
      complexMinkowskiBilin (diffTuple4 x 0) (c01 • diffTuple4 x 1 + c02 • diffTuple4 x 2) =
        α * β)
    (hu1_sq : ∀ x, x = z ∨ x = w →
      complexMinkowskiSq (c01 • diffTuple4 x 1 + c02 • diffTuple4 x 2) = β ^ 2 - Δ)
    (hn0 : ∀ x, x = z ∨ x = w →
      complexMinkowskiBilin (diffTuple4 x 0)
        ((d01 • diffTuple4 x 1 + d02 • diffTuple4 x 2) - k0 • diffTuple4 x 0 -
          k1 • (c01 • diffTuple4 x 1 + c02 • diffTuple4 x 2)) = 0)
    (hn1 : ∀ x, x = z ∨ x = w →
      complexMinkowskiBilin (c01 • diffTuple4 x 1 + c02 • diffTuple4 x 2)
        ((d01 • diffTuple4 x 1 + d02 • diffTuple4 x 2) - k0 • diffTuple4 x 0 -
          k1 • (c01 • diffTuple4 x 1 + c02 • diffTuple4 x 2)) = 0)
    (hnn : ∀ x, x = z ∨ x = w →
      complexMinkowskiSq
        ((d01 • diffTuple4 x 1 + d02 • diffTuple4 x 2) - k0 • diffTuple4 x 0 -
          k1 • (c01 • diffTuple4 x 1 + c02 • diffTuple4 x 2)) = 0) :
    z ∈ extended_tube_n 4 := by
  let u0Fn : (Fin 4 → Fin 4 → ℂ) → Fin 4 → ℂ := fun x => diffTuple4 x 0
  let u1Fn : (Fin 4 → Fin 4 → ℂ) → Fin 4 → ℂ :=
    fun x => c01 • diffTuple4 x 1 + c02 • diffTuple4 x 2
  let rFn : (Fin 4 → Fin 4 → ℂ) → Fin 4 → ℂ :=
    fun x => d01 • diffTuple4 x 1 + d02 • diffTuple4 x 2
  let nFn : (Fin 4 → Fin 4 → ℂ) → Fin 4 → ℂ :=
    fun x => rFn x - k0 • u0Fn x - k1 • u1Fn x
  have hdiff_perp_w : ∀ {n : Fin 4 → ℂ},
      complexMinkowskiBilin (u0Fn w) n = 0 →
      complexMinkowskiBilin (u1Fn w) n = 0 →
      complexMinkowskiBilin (rFn w) n = 0 →
      ∀ a : Fin 3, complexMinkowskiBilin (diffTuple4 w a) n = 0 := by
    intro n h0 h1 hr a
    have hrec_w := hrec w
    rcases p52_fin3_cases a with rfl | rfl | rfl
    · exact h0
    · rw [hrec_w.1]
      dsimp [u0Fn, u1Fn, rFn] at h0 h1 hr
      repeat rw [p52_complexMinkowskiBilin_explicit] at h0 h1 hr ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 hr ⊢
      linear_combination a1 * h0 + b1 * h1 + g1 * hr
    · rw [hrec_w.2]
      dsimp [u0Fn, u1Fn, rFn] at h0 h1 hr
      repeat rw [p52_complexMinkowskiBilin_explicit] at h0 h1 hr ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 hr ⊢
      linear_combination a2 * h0 + b2 * h1 + g2 * hr
  have hbil_r : ∀ x, x = z ∨ x = w → complexMinkowskiBilin (rFn x) (nFn x) = 0 := by
    intro x hx
    have e0 := hn0 x hx
    have e1 := hn1 x hx
    have enn := hnn x hx
    rw [← p52_complexMinkowskiBilin_self] at enn
    dsimp [nFn] at enn ⊢
    repeat rw [p52_complexMinkowskiBilin_explicit] at e0 e1 enn ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e0 e1 enn ⊢
    linear_combination enn + k0 * e0 + k1 * e1
  have hw_pl_exists : ∃ w_pl : Fin 4 → Fin 4 → ℂ, w_pl ∈ forward_tube_n 4 ∧
      nFn w_pl = 0 ∧
      complexMinkowskiSq (u0Fn w_pl) = α ^ 2 ∧
      complexMinkowskiBilin (u0Fn w_pl) (u1Fn w_pl) = α * β ∧
      complexMinkowskiSq (u1Fn w_pl) = β ^ 2 - Δ := by
    by_cases hnw : nFn w = 0
    · exact ⟨w, hw, hnw, hu0_sq w (Or.inr rfl), hu01_bil w (Or.inr rfl),
        hu1_sq w (Or.inr rfl)⟩
    · have hw0_ft : diffTuple4 w 0 ∈ forward_tube := hw 0 (by decide)
      obtain ⟨R, r0, hr0_pos, hRn⟩ := exists_real_lorentz_null_canonical hnw
        (hnn w (Or.inr rfl))
        ⟨diffTuple4 w 0, hw0_ft, (p52_complexMinkowskiBilin_comm _ _).trans (hn0 w (Or.inr rfl))⟩
      let ΛR := real_to_complex_lorentz R
      let w' := ΛR • w
      have hw'_ft : w' ∈ forward_tube_n 4 := real_lorentz_preserves_tube 4 R w hw
      have hd_R : ∀ a : Fin 3, diffTuple4 w' a = ΛR • diffTuple4 w a := fun a => by
        rcases p52_fin3_cases a with rfl | rfl | rfl <;>
          exact p52_complexLorentz_smul_sub ΛR _ _
      have hprop : ∀ a : Fin 3, diffTuple4 w' a 3 = Complex.I * diffTuple4 w' a 2 := by
        intro a
        have hperp : complexMinkowskiBilin (diffTuple4 w a) (nFn w) = 0 :=
          hdiff_perp_w (hn0 w (Or.inr rfl)) (hn1 w (Or.inr rfl)) (hbil_r w (Or.inr rfl)) a
        have hperp' : complexMinkowskiBilin (diffTuple4 w' a) (ΛR • nFn w) = 0 := by
          rw [hd_R a, p52_complexMinkowskiBilin_lorentz_invariant, hperp]
        rw [hRn, p52_complexMinkowskiBilin_explicit] at hperp'
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_zero, sub_zero, zero_sub] at hperp'
        have hr0_ne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0_pos)
        have hid : -(diffTuple4 w' a 2 * (r0 : ℂ) +
            diffTuple4 w' a 3 * ((r0 : ℂ) * Complex.I)) = 0 := by linear_combination hperp'
        have hfac : -(r0 : ℂ) * (diffTuple4 w' a 2 + Complex.I * diffTuple4 w' a 3) = 0 := by
          linear_combination hid
        have hsum0 : diffTuple4 w' a 2 + Complex.I * diffTuple4 w' a 3 = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr hr0_ne)
        calc diffTuple4 w' a 3 = -(Complex.I ^ 2) * diffTuple4 w' a 3 := by
              rw [Complex.I_sq]; ring
          _ = -Complex.I * (Complex.I * diffTuple4 w' a 3) := by ring
          _ = -Complex.I * (-diffTuple4 w' a 2) := by
                rw [eq_neg_of_add_eq_zero_right hsum0]
          _ = Complex.I * diffTuple4 w' a 2 := by ring
      let w_pl := p52_drop23 w'
      have hdiff_pl : ∀ a : Fin 3, diffTuple4 w_pl a = p52_drop23Vec (diffTuple4 w' a) := by
        intro a; ext μ
        rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
          rcases p52_fin3_cases a with rfl | rfl | rfl <;>
          simp [w_pl, diffTuple4, p52_drop23, p52_drop23Vec]
      have hn_R : nFn w' = ΛR • nFn w := by
        dsimp [nFn, rFn, u0Fn, u1Fn]
        rw [hd_R 0, hd_R 1, hd_R 2]
        ext μ
        change (d01 • (ΛR.val.val *ᵥ diffTuple4 w 1) + d02 • (ΛR.val.val *ᵥ diffTuple4 w 2) -
            k0 • (ΛR.val.val *ᵥ diffTuple4 w 0) -
            k1 • (c01 • (ΛR.val.val *ᵥ diffTuple4 w 1) +
              c02 • (ΛR.val.val *ᵥ diffTuple4 w 2))) μ =
          (ΛR.val.val *ᵥ (d01 • diffTuple4 w 1 + d02 • diffTuple4 w 2 -
            k0 • diffTuple4 w 0 - k1 • (c01 • diffTuple4 w 1 + c02 • diffTuple4 w 2))) μ
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hnw_pl : nFn w_pl = 0 := by
        have hdrop : nFn w_pl = p52_drop23Vec (nFn w') := by
          ext μ
          rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
            dsimp [nFn, rFn, u0Fn, u1Fn] <;>
            simp [hdiff_pl 0, hdiff_pl 1, hdiff_pl 2, p52_drop23Vec] <;>
            ring
        rw [hdrop, hn_R, hRn]
        ext μ
        rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [p52_drop23Vec]
      have hinv_pl : invariantMap4 w_pl = invariantMap4 w := by
        calc invariantMap4 w_pl = invariantMap4 w' :=
              p52_invariantMap4_drop23_of_proportional hprop
          _ = invariantMap4 w := invariantMap4_lorentz_invariant ΛR w
      have hgram_pl : gramMatrix4 w_pl = gramMatrix4 w := by
        rw [← gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 w_pl, hinv_pl,
          gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 w]
      have hbil_pl : ∀ a b : Fin 3,
          complexMinkowskiBilin (diffTuple4 w_pl a) (diffTuple4 w_pl b) =
            complexMinkowskiBilin (diffTuple4 w a) (diffTuple4 w b) := fun a b =>
        congrFun (congrFun hgram_pl a) b
      refine ⟨w_pl, p52_drop23_mem_forwardTube4 hw'_ft, hnw_pl, ?_, ?_, ?_⟩
      · change complexMinkowskiSq (diffTuple4 w_pl 0) = α ^ 2
        rw [← p52_complexMinkowskiBilin_self]
        exact (hbil_pl 0 0).trans (by
          rw [p52_complexMinkowskiBilin_self]; exact hu0_sq w (Or.inr rfl))
      · have hu := hu01_bil w (Or.inr rfl)
        dsimp [u0Fn, u1Fn] at hu ⊢
        have e01 := hbil_pl 0 1
        have e02 := hbil_pl 0 2
        rw [p52_complexMinkowskiBilin_explicit] at hu ⊢
        rw [p52_complexMinkowskiBilin_explicit, p52_complexMinkowskiBilin_explicit] at e01 e02
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢
        linear_combination hu + c01 * e01 + c02 * e02
      · have hu := hu1_sq w (Or.inr rfl)
        dsimp [u1Fn] at hu ⊢
        have e11 := hbil_pl 1 1
        have e12 := hbil_pl 1 2
        have e22 := hbil_pl 2 2
        rw [complexMinkowskiSq_explicit] at hu ⊢
        repeat rw [p52_complexMinkowskiBilin_explicit] at e11 e12 e22
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu ⊢
        linear_combination hu + c01 ^ 2 * e11 + 2 * c01 * c02 * e12 + c02 ^ 2 * e22
  obtain ⟨w_pl, hw_pl_ft, hnw_pl, hw_pl_u0, hw_pl_01, hw_pl_u1⟩ := hw_pl_exists
  refine p52_extendedTube_of_approx_shift3 hw_pl_ft fun ε hε => ?_
  let M : ℝ := 1 + ‖g1 + g2‖ + ‖g2‖
  have hM_pos : 0 < M := by positivity
  obtain ⟨Λ, hΛu0, hΛu1, hΛn⟩ := p52_rank2_approx hα hΔ
    (hu0_sq z (Or.inl rfl)) hw_pl_u0 (hu01_bil z (Or.inl rfl)) hw_pl_01
    (hu1_sq z (Or.inl rfl)) hw_pl_u1 (hn0 z (Or.inl rfl)) (hn1 z (Or.inl rfl))
    (hnn z (Or.inl rfl)) (div_pos hε hM_pos)
  refine ⟨Λ, ?_⟩
  have hdz : ∀ a : Fin 3, diffTuple4 (Λ • p52_shift3 z) a = Λ • diffTuple4 z a := fun a => by
    have hsh : Λ • p52_shift3 z = p52_shift3 (Λ • z) := by
      ext i μ
      change (Λ.val.val *ᵥ (z i - z 3)) μ = (Λ.val.val *ᵥ z i - Λ.val.val *ᵥ z 3) μ
      rw [Matrix.mulVec_sub]
    rw [hsh]
    rcases p52_fin3_cases a with rfl | rfl | rfl <;>
      exact (by ext μ; simp [p52_shift3, diffTuple4, p52_complexLorentz_smul_sub])
  have hsh_diff : ∀ a : Fin 3,
      Λ • diffTuple4 z a - diffTuple4 w_pl a =
        (if a = 0 then 0 else if a = 1 then g1 else g2) • (Λ • nFn z) := by
    have h_z1 : diffTuple4 z 1 =
        (a1 + g1 * k0) • u0Fn z + (b1 + g1 * k1) • u1Fn z + g1 • nFn z := by
      rw [(hrec z).1]; ext μ
      dsimp only [u0Fn, u1Fn, rFn, nFn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h_z2 : diffTuple4 z 2 =
        (a2 + g2 * k0) • u0Fn z + (b2 + g2 * k1) • u1Fn z + g2 • nFn z := by
      rw [(hrec z).2]; ext μ
      dsimp only [u0Fn, u1Fn, rFn, nFn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h_w1 : diffTuple4 w_pl 1 =
        (a1 + g1 * k0) • u0Fn w_pl + (b1 + g1 * k1) • u1Fn w_pl := by
      rw [(hrec w_pl).1]; ext μ
      have hnm := congrFun hnw_pl μ
      dsimp only [u0Fn, u1Fn, rFn, nFn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at hnm ⊢
      linear_combination g1 * hnm
    have h_w2 : diffTuple4 w_pl 2 =
        (a2 + g2 * k0) • u0Fn w_pl + (b2 + g2 * k1) • u1Fn w_pl := by
      rw [(hrec w_pl).2]; ext μ
      have hnm := congrFun hnw_pl μ
      dsimp only [u0Fn, u1Fn, rFn, nFn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at hnm ⊢
      linear_combination g2 * hnm
    have h_act_u0 : Λ • u0Fn z = u0Fn w_pl := hΛu0
    have h_act_u1 : Λ • u1Fn z = u1Fn w_pl := hΛu1
    have h_act_n : Λ • nFn z = Λ • rFn z - k0 • u0Fn w_pl - k1 • u1Fn w_pl := by
      have hn_eq : Λ • nFn z = Λ • rFn z - k0 • (Λ • u0Fn z) - k1 • (Λ • u1Fn z) := by
        dsimp [nFn]
        change Λ.val.val *ᵥ (rFn z - k0 • u0Fn z - k1 • u1Fn z) =
          Λ.val.val *ᵥ rFn z - k0 • (Λ.val.val *ᵥ u0Fn z) - k1 • (Λ.val.val *ᵥ u1Fn z)
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
      rw [hn_eq, h_act_u0, h_act_u1]
    intro a
    rcases p52_fin3_cases a with rfl | rfl | rfl
    · dsimp [u0Fn] at hΛu0
      simp only [↓reduceIte, zero_smul]
      rw [hΛu0, sub_self]
    · simp only [Fin.reduceEq, ↓reduceIte]
      change Λ.val.val *ᵥ diffTuple4 z 1 - diffTuple4 w_pl 1 = g1 • (Λ • nFn z)
      rw [h_z1, h_w1]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      change (a1 + g1 * k0) • (Λ • u0Fn z) + (b1 + g1 * k1) • (Λ • u1Fn z) +
          g1 • (Λ • nFn z) - ((a1 + g1 * k0) • u0Fn w_pl + (b1 + g1 * k1) • u1Fn w_pl) =
        g1 • (Λ • nFn z)
      rw [h_act_u0, h_act_u1]
      abel
    · simp only [Fin.reduceEq, ite_false]
      change Λ.val.val *ᵥ diffTuple4 z 2 - diffTuple4 w_pl 2 = g2 • (Λ • nFn z)
      rw [h_z2, h_w2]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      change (a2 + g2 * k0) • (Λ • u0Fn z) + (b2 + g2 * k1) • (Λ • u1Fn z) +
          g2 • (Λ • nFn z) - ((a2 + g2 * k0) • u0Fn w_pl + (b2 + g2 * k1) • u1Fn w_pl) =
        g2 • (Λ • nFn z)
      rw [h_act_u0, h_act_u1]
      abel
  have hd_le : ∀ i : Fin 4, ‖(Λ • p52_shift3 z - p52_shift3 w_pl) i‖ ≤
      (‖g1 + g2‖ + ‖g2‖) * ‖Λ • nFn z‖ := by
    have hsh_sub : ∀ x : Fin 4 → Fin 4 → ℂ, p52_shift3 x 0 =
        diffTuple4 x 0 + diffTuple4 x 1 + diffTuple4 x 2 ∧
        p52_shift3 x 1 = diffTuple4 x 1 + diffTuple4 x 2 ∧
        p52_shift3 x 2 = diffTuple4 x 2 ∧ p52_shift3 x 3 = 0 := fun x => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext μ <;> simp [p52_shift3, diffTuple4]
    have hzL : (Λ • p52_shift3 z) = fun i => Λ • p52_shift3 z i := rfl
    have he1 := hsh_diff 1
    have he2 := hsh_diff 2
    have he0 := hsh_diff 0
    simp only [↓reduceIte, Fin.reduceEq, zero_smul] at he0 he1 he2
    intro i
    rcases p52_fin4_cases i with rfl | rfl | rfl | rfl
    · have hrow : (Λ • p52_shift3 z - p52_shift3 w_pl) 0 = (g1 + g2) • (Λ • nFn z) := by
        rw [Pi.sub_apply, hzL]
        dsimp only
        rw [(hsh_sub z).1, (hsh_sub w_pl).1]
        change Λ.val.val *ᵥ (diffTuple4 z 0 + diffTuple4 z 1 + diffTuple4 z 2) -
            (diffTuple4 w_pl 0 + diffTuple4 w_pl 1 + diffTuple4 w_pl 2) =
          (g1 + g2) • (Λ • nFn z)
        rw [Matrix.mulVec_add, Matrix.mulVec_add]
        have hadd := congrArg₂ (· + ·) he0 (congrArg₂ (· + ·) he1 he2)
        have hid : ∀ p q r a b c : Fin 4 → ℂ,
            (p - a) + ((q - b) + (r - c)) = (p + q + r) - (a + b + c) := by
          intro p q r a b c; ext μ; simp; ring
        rw [hid, zero_add, ← add_smul] at hadd
        exact hadd
      rw [hrow, norm_smul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
    · have hrow : (Λ • p52_shift3 z - p52_shift3 w_pl) 1 = (g1 + g2) • (Λ • nFn z) := by
        rw [Pi.sub_apply, hzL]
        dsimp only
        rw [(hsh_sub z).2.1, (hsh_sub w_pl).2.1]
        change Λ.val.val *ᵥ (diffTuple4 z 1 + diffTuple4 z 2) -
            (diffTuple4 w_pl 1 + diffTuple4 w_pl 2) =
          (g1 + g2) • (Λ • nFn z)
        rw [Matrix.mulVec_add]
        have hadd := congrArg₂ (· + ·) he1 he2
        have hid : ∀ q r b c : Fin 4 → ℂ, (q - b) + (r - c) = (q + r) - (b + c) := by
          intro q r b c; ext μ; simp; ring
        rw [hid, ← add_smul] at hadd
        exact hadd
      rw [hrow, norm_smul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
    · have hrow : (Λ • p52_shift3 z - p52_shift3 w_pl) 2 = g2 • (Λ • nFn z) := by
        rw [Pi.sub_apply, hzL]
        dsimp only
        rw [(hsh_sub z).2.2.1, (hsh_sub w_pl).2.2.1]
        exact he2
      rw [hrow, norm_smul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
    · have hrow : (Λ • p52_shift3 z - p52_shift3 w_pl) 3 = 0 := by
        rw [Pi.sub_apply, hzL]
        dsimp only
        rw [(hsh_sub z).2.2.2, (hsh_sub w_pl).2.2.2]
        change Λ.val.val *ᵥ 0 - 0 = 0
        rw [Matrix.mulVec_zero, sub_zero]
      rw [hrow, norm_zero]
      positivity
  have hnorm : ‖Λ • p52_shift3 z - p52_shift3 w_pl‖ ≤ (‖g1 + g2‖ + ‖g2‖) * ‖Λ • nFn z‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hd_le
  have hlt : (‖g1 + g2‖ + ‖g2‖) * ‖Λ • nFn z‖ < ε := by
    calc (‖g1 + g2‖ + ‖g2‖) * ‖Λ • nFn z‖ ≤ M * ‖Λ • nFn z‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hΛn hM_pos
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hM_pos)
  exact lt_of_le_of_lt hnorm hlt

private lemma p52_collinear_shift3_norm_le {Λ : SpecialSpecialComplexLorentzGroup}
    {z w : Fin 4 → Fin 4 → ℂ} {u1 u2 : Fin 4 → ℂ}
    (h0 : Λ • diffTuple4 z 0 = diffTuple4 w 0)
    (h1 : Λ • diffTuple4 z 1 - diffTuple4 w 1 = u1)
    (h2 : Λ • diffTuple4 z 2 - diffTuple4 w 2 = u2) :
    ‖Λ • p52_shift3 z - p52_shift3 w‖ ≤ ‖u1‖ + ‖u2‖ := by
  have mul_add : ∀ a b : Fin 4 → ℂ, Λ • (a + b) = Λ • a + Λ • b := fun a b =>
    Matrix.mulVec_add _ a b
  have hsh_sub : ∀ x : Fin 4 → Fin 4 → ℂ, p52_shift3 x 0 =
      diffTuple4 x 0 + diffTuple4 x 1 + diffTuple4 x 2 ∧
      p52_shift3 x 1 = diffTuple4 x 1 + diffTuple4 x 2 ∧
      p52_shift3 x 2 = diffTuple4 x 2 ∧ p52_shift3 x 3 = 0 := fun x => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext μ <;> simp [p52_shift3, diffTuple4]
  have hrow_le : ∀ i : Fin 4,
      ‖(Λ • p52_shift3 z - p52_shift3 w) i‖ ≤ ‖u1‖ + ‖u2‖ := by
    intro i
    have hzL : (Λ • p52_shift3 z) = fun j => Λ • p52_shift3 z j := rfl
    rcases p52_fin4_cases i with rfl | rfl | rfl | rfl
    · rw [Pi.sub_apply, hzL]
      dsimp only
      rw [(hsh_sub z).1, (hsh_sub w).1, mul_add, mul_add,
        ← sub_add_cancel (Λ • diffTuple4 z 1) (diffTuple4 w 1), h1,
        ← sub_add_cancel (Λ • diffTuple4 z 2) (diffTuple4 w 2), h2, h0]
      have hid : diffTuple4 w 0 + (u1 + diffTuple4 w 1) + (u2 + diffTuple4 w 2) -
          (diffTuple4 w 0 + diffTuple4 w 1 + diffTuple4 w 2) = u1 + u2 := by abel
      rw [hid]
      exact norm_add_le _ _
    · rw [Pi.sub_apply, hzL]
      dsimp only
      rw [(hsh_sub z).2.1, (hsh_sub w).2.1, mul_add,
        ← sub_add_cancel (Λ • diffTuple4 z 1) (diffTuple4 w 1), h1,
        ← sub_add_cancel (Λ • diffTuple4 z 2) (diffTuple4 w 2), h2]
      have hid : u1 + diffTuple4 w 1 + (u2 + diffTuple4 w 2) -
          (diffTuple4 w 1 + diffTuple4 w 2) = u1 + u2 := by abel
      rw [hid]
      exact norm_add_le _ _
    · rw [Pi.sub_apply, hzL]
      dsimp only
      rw [(hsh_sub z).2.2.1, (hsh_sub w).2.2.1, h2]
      exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [Pi.sub_apply, hzL]
      dsimp only
      rw [(hsh_sub z).2.2.2, (hsh_sub w).2.2.2, p52_complexLorentz_smul_zero, sub_zero, norm_zero]
      positivity
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hrow_le

private lemma p52_rank1_mem_extended_tube_four {z w₀ : Fin 4 → Fin 4 → ℂ} {W : Fin 6 → ℂ}
    (hw₀_ft : w₀ ∈ forward_tube_n 4) (hW_cut : W ∈ invariantCutDomain4)
    (hW : W = invariantMap4 z) (hw₀_eq : invariantMap4 w₀ = W)
    (h1 : invDelta1 W = 0) (h2 : invDelta2 W = 0) (hdet_red : invSigma4 W = 0) :
    z ∈ extended_tube_n 4 := by
  have hW0 : W 0 ∉ nonnegRealRay := hW_cut 0
  have hα_sq := p52_invAlpha4_sq hW0
  have hα_ne := p52_invAlpha4_ne_zero hW0
  have h01 := p52_invAlpha4_mul_invBeta4 hW0
  have h02 := p52_invAlpha4_mul_invGamma4 hW0
  have hgram_eq : ∀ x, x = z ∨ x = w₀ → gramMatrix4 x = gramMatrixOfInv4 W := by
    rintro x (hx | hx) <;> rw [hx]
    · rw [hW]; exact (gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 z).symm
    · rw [← gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 w₀, hw₀_eq]
  have hbil_entry : ∀ x, x = z ∨ x = w₀ → ∀ a b : Fin 3,
      complexMinkowskiBilin (diffTuple4 x a) (diffTuple4 x b) = gramMatrixOfInv4 W a b :=
    fun x hx a b => congrFun (congrFun (hgram_eq x hx) a) b
  have hsq_entry : ∀ x, x = z ∨ x = w₀ → ∀ a : Fin 3,
      complexMinkowskiSq (diffTuple4 x a) = gramMatrixOfInv4 W a a := fun x hx a => by
    rw [← p52_complexMinkowskiBilin_self]; exact hbil_entry x hx a a
  let c1 : ℂ := invBeta4 W / invAlpha4 W
  let c2 : ℂ := invGamma4 W / invAlpha4 W
  let n1Fn : (Fin 4 → Fin 4 → ℂ) → Fin 4 → ℂ :=
    fun x => diffTuple4 x 1 - c1 • diffTuple4 x 0
  let n2Fn : (Fin 4 → Fin 4 → ℂ) → Fin 4 → ℂ :=
    fun x => diffTuple4 x 2 - c2 • diffTuple4 x 0
  have hn12_props : ∀ x, x = z ∨ x = w₀ →
      complexMinkowskiBilin (diffTuple4 x 0) (n1Fn x) = 0 ∧
      complexMinkowskiBilin (diffTuple4 x 0) (n2Fn x) = 0 ∧
      complexMinkowskiSq (n1Fn x) = 0 ∧
      complexMinkowskiSq (n2Fn x) = 0 ∧
      complexMinkowskiBilin (n1Fn x) (n2Fn x) = 0 := by
    intro x hx
    have e00 := hbil_entry x hx 0 0
    have e01 := hbil_entry x hx 0 1
    have e02 := hbil_entry x hx 0 2
    have e11 := hbil_entry x hx 1 1
    have e12 := hbil_entry x hx 1 2
    have e22 := hbil_entry x hx 2 2
    have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
    have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
    have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
    have hW1 : W 1 = invBeta4 W ^ 2 := by dsimp [invDelta1] at h1; linear_combination -h1
    have hW2 : W 2 = invGamma4 W ^ 2 := by dsimp [invDelta2] at h2; linear_combination -h2
    have hW12 : gramMatrixOfInv4 W 1 2 = invBeta4 W * invGamma4 W := by
      dsimp [invSigma4] at hdet_red; linear_combination -hdet_red
    rw [hg00, ← hα_sq] at e00
    rw [← h01] at e01
    rw [← h02] at e02
    rw [hg11, hW1] at e11
    rw [hW12] at e12
    rw [hg22, hW2] at e22
    rw [p52_complexMinkowskiBilin_explicit] at e00 e01 e02 e11 e12 e22
    repeat rw [p52_complexMinkowskiBilin_explicit]
    repeat rw [complexMinkowskiSq_explicit]
    simp only [n1Fn, n2Fn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [c1]; field_simp [hα_ne]
      linear_combination invAlpha4 W * e01 - invBeta4 W * e00
    · dsimp [c2]; field_simp [hα_ne]
      linear_combination invAlpha4 W * e02 - invGamma4 W * e00
    · dsimp [c1]; field_simp [hα_ne]
      linear_combination invAlpha4 W ^ 2 * e11 - 2 * invAlpha4 W * invBeta4 W * e01 +
        invBeta4 W ^ 2 * e00
    · dsimp [c2]; field_simp [hα_ne]
      linear_combination invAlpha4 W ^ 2 * e22 - 2 * invAlpha4 W * invGamma4 W * e02 +
        invGamma4 W ^ 2 * e00
    · dsimp [c1, c2]; field_simp [hα_ne]
      linear_combination invAlpha4 W ^ 2 * e12 - invAlpha4 W * invGamma4 W * e01 -
        invAlpha4 W * invBeta4 W * e02 + invBeta4 W * invGamma4 W * e00
  have h_iso : ∀ u v : Fin 4 → ℂ, u 0 = 0 → v 0 = 0 →
      u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 → v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 →
      u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = 0 →
      ∃ (p : Fin 4 → ℂ) (l1 l2 : ℂ), p 0 = 0 ∧ p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 0 ∧
        u = l1 • p ∧ v = l2 • p := by
    intro u v hu0 hv0 hu_sq hv_sq huv
    let u3 : Fin 3 → ℂ := ![u 1, u 2, u 3]
    let v3 : Fin 3 → ℂ := ![v 1, v 2, v 3]
    have hu3 : u3 0 ^ 2 + u3 1 ^ 2 + u3 2 ^ 2 = 0 := hu_sq
    have hv3 : v3 0 ^ 2 + v3 1 ^ 2 + v3 2 ^ 2 = 0 := hv_sq
    have huv3 : u3 0 * v3 0 + u3 1 * v3 1 + u3 2 * v3 2 = 0 := huv
    obtain ⟨a, b, hab, hcomb⟩ := p52_complex_vec3_isotropic_dep hu3 hv3 huv3
    rcases hab with ha_ne | hb_ne
    · refine ⟨v, -b / a, 1, hv0, hv_sq, ?_, (one_smul _ _).symm⟩
      ext μ
      rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
      · simp [hu0, hv0]
      · have hc0 := congrFun hcomb 0
        change a * u 1 + b * v 1 = 0 at hc0
        change u 1 = (-b / a) * v 1
        field_simp [ha_ne]; linear_combination hc0
      · have hc1 := congrFun hcomb 1
        change a * u 2 + b * v 2 = 0 at hc1
        change u 2 = (-b / a) * v 2
        field_simp [ha_ne]; linear_combination hc1
      · have hc2 := congrFun hcomb 2
        change a * u 3 + b * v 3 = 0 at hc2
        change u 3 = (-b / a) * v 3
        field_simp [ha_ne]; linear_combination hc2
    · refine ⟨u, 1, -a / b, hu0, hu_sq, (one_smul _ _).symm, ?_⟩
      ext μ
      rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
      · simp [hu0, hv0]
      · have hc0 := congrFun hcomb 0
        change a * u 1 + b * v 1 = 0 at hc0
        change v 1 = (-a / b) * u 1
        field_simp [hb_ne]; linear_combination hc0
      · have hc1 := congrFun hcomb 1
        change a * u 2 + b * v 2 = 0 at hc1
        change v 2 = (-a / b) * u 2
        field_simp [hb_ne]; linear_combination hc1
      · have hc2 := congrFun hcomb 2
        change a * u 3 + b * v 3 = 0 at hc2
        change v 3 = (-a / b) * u 3
        field_simp [hb_ne]; linear_combination hc2
  have hreduce_col : ∀ x, x = z ∨ x = w₀ →
      ∃ (Λ : SpecialSpecialComplexLorentzGroup) (p : Fin 4 → ℂ) (l1 l2 : ℂ),
        Λ • diffTuple4 x 0 = ![invAlpha4 W, 0, 0, 0] ∧
        p 0 = 0 ∧ p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 0 ∧
        Λ • n1Fn x = l1 • p ∧ Λ • n2Fn x = l2 • p := by
    intro x hx
    have he0 : ((invAlpha4 W)⁻¹ • diffTuple4 x 0) 0 ^ 2 -
        (((invAlpha4 W)⁻¹ • diffTuple4 x 0) 1 ^ 2 +
          ((invAlpha4 W)⁻¹ • diffTuple4 x 0) 2 ^ 2 +
          ((invAlpha4 W)⁻¹ • diffTuple4 x 0) 3 ^ 2) = 1 := by
      have h0x := hsq_entry x hx 0
      have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
      rw [hg00, ← hα_sq, complexMinkowskiSq_explicit] at h0x
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ((invAlpha4 W)⁻¹ * diffTuple4 x 0 0) ^ 2 -
            (((invAlpha4 W)⁻¹ * diffTuple4 x 0 1) ^ 2 +
              ((invAlpha4 W)⁻¹ * diffTuple4 x 0 2) ^ 2 +
              ((invAlpha4 W)⁻¹ * diffTuple4 x 0 3) ^ 2)
          = (diffTuple4 x 0 0 ^ 2 - diffTuple4 x 0 1 ^ 2 -
              diffTuple4 x 0 2 ^ 2 - diffTuple4 x 0 3 ^ 2) / invAlpha4 W ^ 2 := by ring
        _ = 1 := by rw [h0x, div_self (pow_ne_zero 2 hα_ne)]
    obtain ⟨G, hG, hG_e0⟩ := reduce_to_e0 ((invAlpha4 W)⁻¹ • diffTuple4 x 0) he0
    let Λ := givensToSpecialComplexLorentz hG
    have hΛ0 : Λ • diffTuple4 x 0 = ![invAlpha4 W, 0, 0, 0] := by
      have hmul : invAlpha4 W • (Λ • ((invAlpha4 W)⁻¹ • diffTuple4 x 0)) =
          invAlpha4 W • ![1, 0, 0, 0] := congrArg (invAlpha4 W • ·) hG_e0
      have hsc : Λ • ((invAlpha4 W)⁻¹ • diffTuple4 x 0) =
          (invAlpha4 W)⁻¹ • (Λ • diffTuple4 x 0) := by
        change G *ᵥ _ = _; exact Matrix.mulVec_smul G _ _
      rw [hsc, smul_smul, mul_inv_cancel₀ hα_ne, one_smul] at hmul
      rw [hmul]; ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
    let u := Λ • n1Fn x
    let v := Λ • n2Fn x
    have hpr := hn12_props x hx
    have hu0 : u 0 = 0 := by
      have hb := p52_complexMinkowskiBilin_lorentz_invariant Λ (diffTuple4 x 0) (n1Fn x)
      rw [hΛ0, hpr.1, p52_complexMinkowskiBilin_explicit] at hb
      change invAlpha4 W * u 0 - 0 * u 1 - 0 * u 2 - 0 * u 3 = 0 at hb
      exact (mul_eq_zero.mp (by linear_combination hb)).resolve_left hα_ne
    have hv0 : v 0 = 0 := by
      have hb := p52_complexMinkowskiBilin_lorentz_invariant Λ (diffTuple4 x 0) (n2Fn x)
      rw [hΛ0, hpr.2.1, p52_complexMinkowskiBilin_explicit] at hb
      change invAlpha4 W * v 0 - 0 * v 1 - 0 * v 2 - 0 * v 3 = 0 at hb
      exact (mul_eq_zero.mp (by linear_combination hb)).resolve_left hα_ne
    have hu_sq : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by
      have hs := complexMinkowskiSq_lorentz_invariant Λ (n1Fn x)
      change complexMinkowskiSq u = complexMinkowskiSq (n1Fn x) at hs
      rw [complexMinkowskiSq_explicit, hpr.2.2.1, hu0] at hs
      linear_combination -hs
    have hv_sq : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 := by
      have hs := complexMinkowskiSq_lorentz_invariant Λ (n2Fn x)
      change complexMinkowskiSq v = complexMinkowskiSq (n2Fn x) at hs
      rw [complexMinkowskiSq_explicit, hpr.2.2.2.1, hv0] at hs
      linear_combination -hs
    have huv : u 1 * v 1 + u 2 * v 2 + u 3 * v 3 = 0 := by
      have hb := p52_complexMinkowskiBilin_lorentz_invariant Λ (n1Fn x) (n2Fn x)
      change complexMinkowskiBilin u v = complexMinkowskiBilin (n1Fn x) (n2Fn x) at hb
      rw [p52_complexMinkowskiBilin_explicit, hpr.2.2.2.2, hu0, hv0] at hb
      linear_combination -hb
    obtain ⟨p, l1, l2, hp0, hp_sq, hup, hvp⟩ := h_iso u v hu0 hv0 hu_sq hv_sq huv
    exact ⟨Λ, p, l1, l2, hΛ0, hp0, hp_sq, hup, hvp⟩
  obtain ⟨Λw, pw, lw1, lw2, hΛw0, hpw0, hpw_sq, hw_n1, hw_n2⟩ := hreduce_col w₀ (Or.inr rfl)
  have hw_col_exists : ∃ w_col : Fin 4 → Fin 4 → ℂ, w_col ∈ forward_tube_n 4 ∧
      n1Fn w_col = 0 ∧ n2Fn w_col = 0 ∧
      complexMinkowskiSq (diffTuple4 w_col 0) = invAlpha4 W ^ 2 := by
    by_cases hpw_zero : pw = 0
    · refine ⟨w₀, hw₀_ft, ?_, ?_, ?_⟩
      · have h1 : Λw • n1Fn w₀ = 0 := by
          rw [hw_n1, hpw_zero, smul_zero]
        have hinv := congrArg (Λw⁻¹ • ·) h1
        rw [p52_complexLorentz_inv_smul_smul, p52_complexLorentz_smul_zero] at hinv
        exact hinv
      · have h2 : Λw • n2Fn w₀ = 0 := by
          rw [hw_n2, hpw_zero, smul_zero]
        have hinv := congrArg (Λw⁻¹ • ·) h2
        rw [p52_complexLorentz_inv_smul_smul, p52_complexLorentz_smul_zero] at hinv
        exact hinv
      · rw [hsq_entry w₀ (Or.inr rfl) 0]
        have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
        rw [hg00, hα_sq]
    · let p₀ := Λw⁻¹ • pw
      have hp₀_ne : p₀ ≠ 0 := fun h0 => by
        apply hpw_zero
        have := congrArg (Λw • ·) h0
        rw [p52_complexLorentz_smul_inv_smul, p52_complexLorentz_smul_zero] at this
        exact this
      have hp₀_sq : complexMinkowskiSq p₀ = 0 := by
        dsimp [p₀]
        rw [complexMinkowskiSq_lorentz_invariant, complexMinkowskiSq_explicit, hpw0]
        linear_combination -hpw_sq
      have hp₀_perp : complexMinkowskiBilin p₀ (diffTuple4 w₀ 0) = 0 := by
        dsimp [p₀]
        rw [p52_complexMinkowskiBilin_comm,
          ← p52_complexMinkowskiBilin_lorentz_invariant Λw,
          p52_complexLorentz_smul_inv_smul, hΛw0, p52_complexMinkowskiBilin_explicit, hpw0]
        have hvp := p52_vec4_proj (invAlpha4 W) 0 0 0
        rw [hvp.2.1, hvp.2.2.1, hvp.2.2.2]
        ring
      obtain ⟨R, r0, hr0_pos, hRp⟩ := exists_real_lorentz_null_canonical hp₀_ne hp₀_sq
        ⟨diffTuple4 w₀ 0, hw₀_ft 0 (by decide), hp₀_perp⟩
      let ΛR := real_to_complex_lorentz R
      let w' := ΛR • w₀
      have hw'_ft : w' ∈ forward_tube_n 4 := real_lorentz_preserves_tube 4 R w₀ hw₀_ft
      have hd_R : ∀ a : Fin 3, diffTuple4 w' a = ΛR • diffTuple4 w₀ a := fun a => by
        rcases p52_fin3_cases a with rfl | rfl | rfl <;>
          exact p52_complexLorentz_smul_sub ΛR _ _
      have hn1_w' : n1Fn w' = lw1 • (ΛR • p₀) := by
        dsimp [n1Fn]
        rw [hd_R 1, hd_R 0]
        have h_old : n1Fn w₀ = lw1 • p₀ := by
          have hinv := congrArg (Λw⁻¹ • ·) hw_n1
          rw [p52_complexLorentz_inv_smul_smul] at hinv
          rw [hinv]
          change Λw⁻¹.val.val *ᵥ (lw1 • pw) = lw1 • (Λw⁻¹.val.val *ᵥ pw)
          exact Matrix.mulVec_smul _ _ _
        change ΛR.val.val *ᵥ diffTuple4 w₀ 1 -
            c1 • (ΛR.val.val *ᵥ diffTuple4 w₀ 0) = _
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        change ΛR • n1Fn w₀ = _
        rw [h_old]
        change ΛR.val.val *ᵥ (lw1 • p₀) = lw1 • (ΛR.val.val *ᵥ p₀)
        exact Matrix.mulVec_smul _ _ _
      have hn2_w' : n2Fn w' = lw2 • (ΛR • p₀) := by
        dsimp [n2Fn]
        rw [hd_R 2, hd_R 0]
        have h_old : n2Fn w₀ = lw2 • p₀ := by
          have hinv := congrArg (Λw⁻¹ • ·) hw_n2
          rw [p52_complexLorentz_inv_smul_smul] at hinv
          rw [hinv]
          change Λw⁻¹.val.val *ᵥ (lw2 • pw) = lw2 • (Λw⁻¹.val.val *ᵥ pw)
          exact Matrix.mulVec_smul _ _ _
        change ΛR.val.val *ᵥ diffTuple4 w₀ 2 -
            c2 • (ΛR.val.val *ᵥ diffTuple4 w₀ 0) = _
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
        change ΛR • n2Fn w₀ = _
        rw [h_old]
        change ΛR.val.val *ᵥ (lw2 • p₀) = lw2 • (ΛR.val.val *ᵥ p₀)
        exact Matrix.mulVec_smul _ _ _
      have hp0_perp_d : ∀ a : Fin 3,
          complexMinkowskiBilin (diffTuple4 w₀ a) p₀ = 0 := fun a => by
        rcases p52_fin3_cases a with rfl | rfl | rfl
        · rw [p52_complexMinkowskiBilin_comm]; exact hp₀_perp
        · have h_n1 : diffTuple4 w₀ 1 = c1 • diffTuple4 w₀ 0 + lw1 • p₀ := by
            have h_old : n1Fn w₀ = lw1 • p₀ := by
              have hinv := congrArg (Λw⁻¹ • ·) hw_n1
              rw [p52_complexLorentz_inv_smul_smul] at hinv
              rw [hinv]
              change Λw⁻¹.val.val *ᵥ (lw1 • pw) = lw1 • (Λw⁻¹.val.val *ᵥ pw)
              exact Matrix.mulVec_smul _ _ _
            dsimp [n1Fn] at h_old
            ext μ
            have hcm := congrFun h_old μ
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcm ⊢
            linear_combination hcm
          rw [h_n1]
          have hb : complexMinkowskiBilin p₀ p₀ = 0 := by
            rw [p52_complexMinkowskiBilin_self]; exact hp₀_sq
          repeat rw [p52_complexMinkowskiBilin_explicit] at hp₀_perp hb ⊢
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination c1 * hp₀_perp + lw1 * hb
        · have h_n2 : diffTuple4 w₀ 2 = c2 • diffTuple4 w₀ 0 + lw2 • p₀ := by
            have h_old : n2Fn w₀ = lw2 • p₀ := by
              have hinv := congrArg (Λw⁻¹ • ·) hw_n2
              rw [p52_complexLorentz_inv_smul_smul] at hinv
              rw [hinv]
              change Λw⁻¹.val.val *ᵥ (lw2 • pw) = lw2 • (Λw⁻¹.val.val *ᵥ pw)
              exact Matrix.mulVec_smul _ _ _
            dsimp [n2Fn] at h_old
            ext μ
            have hcm := congrFun h_old μ
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcm ⊢
            linear_combination hcm
          rw [h_n2]
          have hb : complexMinkowskiBilin p₀ p₀ = 0 := by
            rw [p52_complexMinkowskiBilin_self]; exact hp₀_sq
          repeat rw [p52_complexMinkowskiBilin_explicit] at hp₀_perp hb ⊢
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination c2 * hp₀_perp + lw2 * hb
      have hprop : ∀ a : Fin 3, diffTuple4 w' a 3 = Complex.I * diffTuple4 w' a 2 := by
        intro a
        have hbil : complexMinkowskiBilin (diffTuple4 w' a) (ΛR • p₀) = 0 := by
          rw [hd_R a, p52_complexMinkowskiBilin_lorentz_invariant, hp0_perp_d a]
        rw [hRp, p52_complexMinkowskiBilin_explicit] at hbil
        have hvp := p52_vec4_proj (0 : ℂ) 0 (r0 : ℂ) ((r0 : ℂ) * Complex.I)
        rw [hvp.1, hvp.2.1, hvp.2.2.1, hvp.2.2.2] at hbil
        have hr0_ne : (r0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0_pos)
        have hsum0 : diffTuple4 w' a 2 + Complex.I * diffTuple4 w' a 3 = 0 :=
          (mul_eq_zero.mp (by linear_combination hbil)).resolve_left
            (neg_ne_zero.mpr hr0_ne)
        calc diffTuple4 w' a 3 = -(Complex.I ^ 2) * diffTuple4 w' a 3 := by
              rw [Complex.I_sq]; ring
          _ = -Complex.I * (-diffTuple4 w' a 2) := by
                rw [← eq_neg_of_add_eq_zero_right hsum0]; ring
          _ = Complex.I * diffTuple4 w' a 2 := by ring
      let w_col := p52_drop23 w'
      have hdiff_col : ∀ a : Fin 3,
          diffTuple4 w_col a = p52_drop23Vec (diffTuple4 w' a) := fun a => by
        ext μ
        rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;>
          rcases p52_fin3_cases a with rfl | rfl | rfl <;>
          simp [w_col, diffTuple4, p52_drop23, p52_drop23Vec]
      have hn1_col : n1Fn w_col = 0 := by
        have hdrop : n1Fn w_col = p52_drop23Vec (n1Fn w') := by
          dsimp [n1Fn]
          rw [hdiff_col 1, hdiff_col 0, p52_drop23Vec_sub]
          congr 1
          ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [p52_drop23Vec]
        rw [hdrop, hn1_w', hRp]
        ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [p52_drop23Vec]
      have hn2_col : n2Fn w_col = 0 := by
        have hdrop : n2Fn w_col = p52_drop23Vec (n2Fn w') := by
          dsimp [n2Fn]
          rw [hdiff_col 2, hdiff_col 0, p52_drop23Vec_sub]
          congr 1
          ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [p52_drop23Vec]
        rw [hdrop, hn2_w', hRp]
        ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp [p52_drop23Vec]
      have hinv_col : invariantMap4 w_col = W := by
        calc invariantMap4 w_col = invariantMap4 w' :=
              p52_invariantMap4_drop23_of_proportional hprop
          _ = invariantMap4 w₀ := invariantMap4_lorentz_invariant ΛR w₀
          _ = W := hw₀_eq
      refine ⟨w_col, p52_drop23_mem_forwardTube4 hw'_ft, hn1_col, hn2_col, ?_⟩
      have h0c := congrFun hinv_col 0
      rw [invariantMap4_apply_zero] at h0c
      dsimp [diffTuple4]
      rw [h0c, hα_sq]
  obtain ⟨w_col, hw_col_ft, hn1_col, hn2_col, hw_col_0⟩ := hw_col_exists
  have he0_col : ((invAlpha4 W)⁻¹ • diffTuple4 w_col 0) 0 ^ 2 -
      (((invAlpha4 W)⁻¹ • diffTuple4 w_col 0) 1 ^ 2 +
        ((invAlpha4 W)⁻¹ • diffTuple4 w_col 0) 2 ^ 2 +
        ((invAlpha4 W)⁻¹ • diffTuple4 w_col 0) 3 ^ 2) = 1 := by
    rw [complexMinkowskiSq_explicit] at hw_col_0
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ((invAlpha4 W)⁻¹ * diffTuple4 w_col 0 0) ^ 2 -
          (((invAlpha4 W)⁻¹ * diffTuple4 w_col 0 1) ^ 2 +
            ((invAlpha4 W)⁻¹ * diffTuple4 w_col 0 2) ^ 2 +
            ((invAlpha4 W)⁻¹ * diffTuple4 w_col 0 3) ^ 2)
        = (diffTuple4 w_col 0 0 ^ 2 - diffTuple4 w_col 0 1 ^ 2 -
            diffTuple4 w_col 0 2 ^ 2 - diffTuple4 w_col 0 3 ^ 2) / invAlpha4 W ^ 2 := by
          ring
      _ = 1 := by rw [hw_col_0, div_self (pow_ne_zero 2 hα_ne)]
  obtain ⟨Gc, hGc, hGc_e0⟩ := reduce_to_e0 ((invAlpha4 W)⁻¹ • diffTuple4 w_col 0) he0_col
  let Λc := givensToSpecialComplexLorentz hGc
  have hΛc0 : Λc • diffTuple4 w_col 0 = ![invAlpha4 W, 0, 0, 0] := by
    have hmul : invAlpha4 W • (Λc • ((invAlpha4 W)⁻¹ • diffTuple4 w_col 0)) =
        invAlpha4 W • ![1, 0, 0, 0] := congrArg (invAlpha4 W • ·) hGc_e0
    have hsc : Λc • ((invAlpha4 W)⁻¹ • diffTuple4 w_col 0) =
        (invAlpha4 W)⁻¹ • (Λc • diffTuple4 w_col 0) := by
      change Gc *ᵥ _ = _; exact Matrix.mulVec_smul Gc _ _
    rw [hsc, smul_smul, mul_inv_cancel₀ hα_ne, one_smul] at hmul
    rw [hmul]; ext μ; rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨Λz, pz, lz1, lz2, hΛz0, hpz0, hpz_sq, hz_n1, hz_n2⟩ := hreduce_col z (Or.inl rfl)
  obtain ⟨C, hC_pos, hC⟩ := p52_norm_mulVec_bound (Λc⁻¹).val.val
  refine p52_extendedTube_of_approx_shift3 hw_col_ft fun ε hε => ?_
  have h_shrunk : ∃ Λs : SpecialSpecialComplexLorentzGroup,
      Λs • ![invAlpha4 W, 0, 0, 0] = ![invAlpha4 W, 0, 0, 0] ∧
      ‖Λs • pz‖ ≤ ε / (C * (1 + ‖lz1‖ + ‖lz2‖) * 4) := by
    by_cases hpz_ne : ¬ (pz 1 = 0 ∧ pz 2 = 0 ∧ pz 3 = 0)
    · let δ : ℝ := ε / (C * (1 + ‖lz1‖ + ‖lz2‖) * 4)
      have hδ_pos : 0 < δ := by positivity
      have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδ_pos)
      obtain ⟨Gs, hGs, hGs_e0, hGs_pz⟩ :=
        p52_exists_givens_null_spatial_target hpz_sq hpz_ne hδ_ne
      refine ⟨givensToSpecialComplexLorentz hGs, hGs_e0 (invAlpha4 W), ?_⟩
      change ‖Gs *ᵥ pz‖ ≤ δ
      rw [hGs_pz, hpz0]
      rw [pi_norm_le_iff_of_nonneg hδ_pos.le]
      intro μ
      rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
      · simp [hδ_pos.le]
      · simp [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      · simp [hδ_pos.le]
      · simp [Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    · push Not at hpz_ne
      have hpz_zero : pz = 0 := by
        ext μ
        rcases p52_fin4_cases μ with rfl | rfl | rfl | rfl
        · exact hpz0
        · exact hpz_ne.1
        · exact hpz_ne.2.1
        · exact hpz_ne.2.2
      refine ⟨1, p52_complexLorentz_one_smul _, ?_⟩
      rw [p52_complexLorentz_one_smul, hpz_zero, norm_zero]
      positivity
  obtain ⟨Λs, hΛs0, hΛs_pz⟩ := h_shrunk
  have hΛ_pack : ∃ Λ : SpecialSpecialComplexLorentzGroup,
      ‖Λ • n1Fn z‖ ≤ ‖lz1‖ * (C * ‖Λs • pz‖) ∧
      ‖Λ • n2Fn z‖ ≤ ‖lz2‖ * (C * ‖Λs • pz‖) ∧
      Λ • diffTuple4 z 0 = diffTuple4 w_col 0 := by
    let Λ := Λc⁻¹ * (Λs * Λz)
    refine ⟨Λ, ?_, ?_, ?_⟩
    · dsimp [Λ]
      rw [p52_complexLorentz_mul_smul, p52_complexLorentz_mul_smul, hz_n1]
      change ‖(Λc⁻¹).val.val *ᵥ (Λs.val.val *ᵥ (lz1 • pz))‖ ≤ _
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · dsimp [Λ]
      rw [p52_complexLorentz_mul_smul, p52_complexLorentz_mul_smul, hz_n2]
      change ‖(Λc⁻¹).val.val *ᵥ (Λs.val.val *ᵥ (lz2 • pz))‖ ≤ _
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · dsimp [Λ]
      rw [p52_complexLorentz_mul_smul, p52_complexLorentz_mul_smul,
        hΛz0, hΛs0, ← hΛc0, p52_complexLorentz_inv_smul_smul]
  obtain ⟨Λ, h_n1_le, h_n2_le, h0_eq⟩ := hΛ_pack
  refine ⟨Λ, ?_⟩
  have h1_diff : Λ • diffTuple4 z 1 - diffTuple4 w_col 1 = Λ • n1Fn z := by
    have hdw : diffTuple4 w_col 1 = c1 • diffTuple4 w_col 0 := by
      have h0 := hn1_col; dsimp [n1Fn] at h0; exact sub_eq_zero.mp h0
    have hdz : diffTuple4 z 1 = c1 • diffTuple4 z 0 + n1Fn z := by
      dsimp [n1Fn]; abel
    rw [hdz, hdw]
    change Λ.val.val *ᵥ (c1 • diffTuple4 z 0 + n1Fn z) - c1 • diffTuple4 w_col 0 = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    change c1 • (Λ • diffTuple4 z 0) + Λ • n1Fn z - c1 • diffTuple4 w_col 0 = _
    rw [h0_eq]
    abel
  have h2_diff : Λ • diffTuple4 z 2 - diffTuple4 w_col 2 = Λ • n2Fn z := by
    have hdw : diffTuple4 w_col 2 = c2 • diffTuple4 w_col 0 := by
      have h0 := hn2_col; dsimp [n2Fn] at h0; exact sub_eq_zero.mp h0
    have hdz : diffTuple4 z 2 = c2 • diffTuple4 z 0 + n2Fn z := by
      dsimp [n2Fn]; abel
    rw [hdz, hdw]
    change Λ.val.val *ᵥ (c2 • diffTuple4 z 0 + n2Fn z) - c2 • diffTuple4 w_col 0 = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    change c2 • (Λ • diffTuple4 z 0) + Λ • n2Fn z - c2 • diffTuple4 w_col 0 = _
    rw [h0_eq]
    abel
  have hnorm : ‖Λ • p52_shift3 z - p52_shift3 w_col‖ ≤ ‖Λ • n1Fn z‖ + ‖Λ • n2Fn z‖ :=
    p52_collinear_shift3_norm_le h0_eq h1_diff h2_diff
  have hsum_le : ‖Λ • n1Fn z‖ + ‖Λ • n2Fn z‖ ≤
      (1 + ‖lz1‖ + ‖lz2‖) * (C * ‖Λs • pz‖) := by
    have h12 := add_le_add h_n1_le h_n2_le
    have hpos : 0 ≤ C * ‖Λs • pz‖ := by positivity
    calc ‖Λ • n1Fn z‖ + ‖Λ • n2Fn z‖ ≤ ‖lz1‖ * (C * ‖Λs • pz‖) +
          ‖lz2‖ * (C * ‖Λs • pz‖) := h12
      _ = (‖lz1‖ + ‖lz2‖) * (C * ‖Λs • pz‖) := by ring
      _ ≤ (1 + ‖lz1‖ + ‖lz2‖) * (C * ‖Λs • pz‖) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
  have h_bd : (1 + ‖lz1‖ + ‖lz2‖) * (C * ‖Λs • pz‖) < ε := by
    have hmul : C * (1 + ‖lz1‖ + ‖lz2‖) > 0 := by positivity
    calc (1 + ‖lz1‖ + ‖lz2‖) * (C * ‖Λs • pz‖)
        = (C * (1 + ‖lz1‖ + ‖lz2‖)) * ‖Λs • pz‖ := by ring
      _ ≤ (C * (1 + ‖lz1‖ + ‖lz2‖)) * (ε / (C * (1 + ‖lz1‖ + ‖lz2‖) * 4)) :=
          mul_le_mul_of_nonneg_left hΛs_pz hmul.le
      _ = ε / 4 := by field_simp [ne_of_gt hmul]
      _ < ε := by linarith
  exact lt_of_le_of_lt (hnorm.trans hsum_le) h_bd

theorem mem_extended_tube_four_iff_invariantMap4 (z : Fin 4 → Fin 4 → ℂ) :
    z ∈ extended_tube_n 4 ↔ invariantMap4 z ∈ invariantExtendedTube4 := by
  constructor
  · intro hz
    exact ⟨z, hz, rfl⟩
  · rintro ⟨w, hw_ext, hzw⟩
    obtain ⟨w₀, hw₀_ft, hw₀_eq⟩ := by
      have : invariantMap4 z ∈ invariantMap4 '' forward_tube_n 4 := by
        rw [← invariantExtendedTube4_eq_image_forward_tube]
        exact ⟨w, hw_ext, hzw⟩
      exact this
    let W := invariantMap4 z
    have hW_cut : W ∈ invariantCutDomain4 := by
      dsimp [W]
      rw [← hw₀_eq]
      exact invariantExtendedTube4_subset_invariantCutDomain4
        ⟨w₀, forward_tube_subset_extended_tube_n 4 hw₀_ft, rfl⟩
    have hW0 : W 0 ∉ nonnegRealRay := hW_cut 0
    have hα_sq := p52_invAlpha4_sq hW0
    have hα_ne := p52_invAlpha4_ne_zero hW0
    have h01 := p52_invAlpha4_mul_invBeta4 hW0
    have h02 := p52_invAlpha4_mul_invGamma4 hW0
    have hgram_eq : ∀ x, x = z ∨ x = w₀ → gramMatrix4 x = gramMatrixOfInv4 W := by
      rintro x (hx | hx) <;> rw [hx]
      · exact (gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 z).symm
      · rw [← gramMatrixOfInv4_invariantMap4_eq_gramMatrix4 w₀, hw₀_eq]
    have hbil_entry : ∀ x, x = z ∨ x = w₀ → ∀ a b : Fin 3,
        complexMinkowskiBilin (diffTuple4 x a) (diffTuple4 x b) = gramMatrixOfInv4 W a b :=
      fun x hx a b => congrFun (congrFun (hgram_eq x hx) a) b
    have hsq_entry : ∀ x, x = z ∨ x = w₀ → ∀ a : Fin 3,
        complexMinkowskiSq (diffTuple4 x a) = gramMatrixOfInv4 W a a := fun x hx a => by
      rw [← p52_complexMinkowskiBilin_self]; exact hbil_entry x hx a a
    by_cases hdet : gramDet4 W ≠ 0
    · obtain ⟨Λ, c, h_eq⟩ := exists_poincare_eq_of_invariantMap4_eq_of_gramDet4_ne_zero hw₀_eq
        (by dsimp [W] at hdet; rw [hw₀_eq]; exact hdet)
      rw [h_eq, p52_extendedTube_add_const_iff]
      change Λ • w₀ ∈ extended_tube_n 4
      rw [extended_tube_n_smul_iff]
      exact forward_tube_subset_extended_tube_n 4 hw₀_ft
    · push Not at hdet
      rw [gramDet4_eq_mul_delta hW0] at hdet
      have hW0_ne : W 0 ≠ 0 := fun h0 =>
        hW0 ⟨by rw [h0, Complex.zero_im], by rw [h0, Complex.zero_re]⟩
      have hdet_red : invDelta1 W * invDelta2 W - invSigma4 W ^ 2 = 0 :=
        (mul_eq_zero.mp hdet).resolve_left hW0_ne
      by_cases h1 : invDelta1 W ≠ 0
      · refine p52_rank2_saturation_aux hw₀_ft 1 0 0 1 0 1 0 0 0 1
          (invAlpha4 W) (invBeta4 W) (invDelta1 W) (invGamma4 W / invAlpha4 W -
            (invSigma4 W / invDelta1 W) * (invBeta4 W / invAlpha4 W))
          (invSigma4 W / invDelta1 W) hα_ne h1
          (fun x => by refine ⟨?_, ?_⟩ <;> ext μ <;> simp)
          (fun x hx => by
            rw [hsq_entry x hx 0]
            have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
            rw [hg00, hα_sq])
          (fun x hx => by
            simp only [one_smul, zero_smul, add_zero]
            rw [hbil_entry x hx 0 1, ← h01])
          (fun x hx => by
            simp only [one_smul, zero_smul, add_zero]
            rw [hsq_entry x hx 1]
            have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
            rw [hg11]; dsimp [invDelta1]; ring)
          (fun x hx => by
            have e00 := hbil_entry x hx 0 0
            have e01 := hbil_entry x hx 0 1
            have e02 := hbil_entry x hx 0 2
            rw [p52_complexMinkowskiBilin_explicit] at e00 e01 e02 ⊢
            simp only [zero_smul, one_smul, zero_add, add_zero, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul]
            have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
            calc _ = gramMatrixOfInv4 W 0 2 -
                  (invGamma4 W / invAlpha4 W - invSigma4 W / invDelta1 W *
                    (invBeta4 W / invAlpha4 W)) * gramMatrixOfInv4 W 0 0 -
                  (invSigma4 W / invDelta1 W) * gramMatrixOfInv4 W 0 1 := by
                    linear_combination e02 -
                      (invGamma4 W / invAlpha4 W - invSigma4 W / invDelta1 W *
                        (invBeta4 W / invAlpha4 W)) * e00 -
                      (invSigma4 W / invDelta1 W) * e01
              _ = 0 := by
                    rw [hg00, ← hα_sq, ← h01, ← h02]
                    field_simp [hα_ne, h1]; ring)
          (fun x hx => by
            have e01 := hbil_entry x hx 0 1
            have e11 := hbil_entry x hx 1 1
            have e12 := hbil_entry x hx 1 2
            rw [p52_complexMinkowskiBilin_explicit] at e01 e11 e12 ⊢
            simp only [zero_smul, one_smul, zero_add, add_zero, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul]
            have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
            have hd1 : W 1 = invBeta4 W ^ 2 - invDelta1 W := by dsimp [invDelta1]; ring
            have h12 : gramMatrixOfInv4 W 1 2 = invBeta4 W * invGamma4 W - invSigma4 W := by
              dsimp [invSigma4]; ring
            calc _ = gramMatrixOfInv4 W 1 2 -
                  (invGamma4 W / invAlpha4 W - invSigma4 W / invDelta1 W *
                    (invBeta4 W / invAlpha4 W)) * gramMatrixOfInv4 W 0 1 -
                  (invSigma4 W / invDelta1 W) * gramMatrixOfInv4 W 1 1 := by
                    linear_combination e12 -
                      (invGamma4 W / invAlpha4 W - invSigma4 W / invDelta1 W *
                        (invBeta4 W / invAlpha4 W)) * e01 -
                      (invSigma4 W / invDelta1 W) * e11
              _ = 0 := by
                    rw [hg11, ← h01, hd1, h12]
                    field_simp [hα_ne, h1]; ring)
          (fun x hx => by
            have e00 := hbil_entry x hx 0 0
            have e01 := hbil_entry x hx 0 1
            have e02 := hbil_entry x hx 0 2
            have e11 := hbil_entry x hx 1 1
            have e12 := hbil_entry x hx 1 2
            have e22 := hbil_entry x hx 2 2
            rw [complexMinkowskiSq_explicit]
            rw [p52_complexMinkowskiBilin_explicit] at e00 e01 e02 e11 e12 e22
            simp only [zero_smul, one_smul, zero_add, add_zero, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul]
            have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
            have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
            have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
            have h00 : diffTuple4 x 0 0 * diffTuple4 x 0 0 -
                diffTuple4 x 0 1 * diffTuple4 x 0 1 - diffTuple4 x 0 2 * diffTuple4 x 0 2 -
                diffTuple4 x 0 3 * diffTuple4 x 0 3 = W 0 := by rw [← hg00]; exact e00
            have h11s : diffTuple4 x 1 0 * diffTuple4 x 1 0 -
                diffTuple4 x 1 1 * diffTuple4 x 1 1 - diffTuple4 x 1 2 * diffTuple4 x 1 2 -
                diffTuple4 x 1 3 * diffTuple4 x 1 3 = W 1 := by rw [← hg11]; exact e11
            have h22s : diffTuple4 x 2 0 * diffTuple4 x 2 0 -
                diffTuple4 x 2 1 * diffTuple4 x 2 1 - diffTuple4 x 2 2 * diffTuple4 x 2 2 -
                diffTuple4 x 2 3 * diffTuple4 x 2 3 = W 2 := by rw [← hg22]; exact e22
            have hW1 : W 1 = invBeta4 W ^ 2 - invDelta1 W := by dsimp [invDelta1]; ring
            have hW2 : W 2 = invGamma4 W ^ 2 - invDelta2 W := by dsimp [invDelta2]; ring
            have hg12 : gramMatrixOfInv4 W 1 2 = invBeta4 W * invGamma4 W - invSigma4 W := by
              dsimp [invSigma4]; ring
            calc
              _ = W 2 - 2 * ((invGamma4 W / invAlpha4 W - invSigma4 W / invDelta1 W *
                    (invBeta4 W / invAlpha4 W)) * gramMatrixOfInv4 W 0 2 +
                    (invSigma4 W / invDelta1 W) * gramMatrixOfInv4 W 1 2) +
                    (invGamma4 W / invAlpha4 W - invSigma4 W / invDelta1 W *
                      (invBeta4 W / invAlpha4 W)) ^ 2 * W 0 +
                    2 * (invGamma4 W / invAlpha4 W - invSigma4 W / invDelta1 W *
                      (invBeta4 W / invAlpha4 W)) * (invSigma4 W / invDelta1 W) *
                      gramMatrixOfInv4 W 0 1 +
                    (invSigma4 W / invDelta1 W) ^ 2 * W 1 := by
                      linear_combination h22s -
                        2 * (invGamma4 W / invAlpha4 W - invSigma4 W / invDelta1 W *
                          (invBeta4 W / invAlpha4 W)) * e02 -
                        2 * (invSigma4 W / invDelta1 W) * e12 +
                        (invGamma4 W / invAlpha4 W - invSigma4 W / invDelta1 W *
                          (invBeta4 W / invAlpha4 W)) ^ 2 * h00 +
                        2 * (invGamma4 W / invAlpha4 W - invSigma4 W / invDelta1 W *
                          (invBeta4 W / invAlpha4 W)) * (invSigma4 W / invDelta1 W) * e01 +
                        (invSigma4 W / invDelta1 W) ^ 2 * h11s
              _ = 0 := by
                    rw [hW1, hW2, hg12, ← hα_sq, ← h01, ← h02]
                    field_simp [hα_ne, h1]
                    linear_combination (-invDelta1 W) * hdet_red)
      · by_cases h2 : invDelta2 W ≠ 0
        · refine p52_rank2_saturation_aux hw₀_ft 0 1 1 0 0 0 1 0 1 0
            (invAlpha4 W) (invGamma4 W) (invDelta2 W) (invBeta4 W / invAlpha4 W -
              (invSigma4 W / invDelta2 W) * (invGamma4 W / invAlpha4 W))
            (invSigma4 W / invDelta2 W) hα_ne h2
            (fun x => by refine ⟨?_, ?_⟩ <;> ext μ <;> simp)
            (fun x hx => by
              rw [hsq_entry x hx 0]
              have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
              rw [hg00, hα_sq])
            (fun x hx => by
              simp only [zero_smul, one_smul, zero_add]
              rw [hbil_entry x hx 0 2, ← h02])
            (fun x hx => by
              simp only [zero_smul, one_smul, zero_add]
              rw [hsq_entry x hx 2]
              have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
              rw [hg22]; dsimp [invDelta2]; ring)
            (fun x hx => by
              have e00 := hbil_entry x hx 0 0
              have e01 := hbil_entry x hx 0 1
              have e02 := hbil_entry x hx 0 2
              rw [p52_complexMinkowskiBilin_explicit] at e00 e01 e02 ⊢
              simp only [zero_smul, one_smul, zero_add, add_zero, Pi.sub_apply, Pi.smul_apply,
                smul_eq_mul]
              have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
              calc _ = gramMatrixOfInv4 W 0 1 -
                    (invBeta4 W / invAlpha4 W - invSigma4 W / invDelta2 W *
                      (invGamma4 W / invAlpha4 W)) * gramMatrixOfInv4 W 0 0 -
                    (invSigma4 W / invDelta2 W) * gramMatrixOfInv4 W 0 2 := by
                      linear_combination e01 -
                        (invBeta4 W / invAlpha4 W - invSigma4 W / invDelta2 W *
                          (invGamma4 W / invAlpha4 W)) * e00 -
                        (invSigma4 W / invDelta2 W) * e02
                _ = 0 := by
                      rw [hg00, ← hα_sq, ← h01, ← h02]
                      field_simp [hα_ne, h2]; ring)
            (fun x hx => by
              have e02 := hbil_entry x hx 0 2
              have e12 := hbil_entry x hx 1 2
              have e22 := hbil_entry x hx 2 2
              rw [p52_complexMinkowskiBilin_explicit] at e02 e12 e22 ⊢
              simp only [zero_smul, one_smul, zero_add, add_zero, Pi.sub_apply, Pi.smul_apply,
                smul_eq_mul]
              have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
              have hd2 : W 2 = invGamma4 W ^ 2 - invDelta2 W := by dsimp [invDelta2]; ring
              have h12 : gramMatrixOfInv4 W 1 2 = invBeta4 W * invGamma4 W - invSigma4 W := by
                dsimp [invSigma4]; ring
              calc _ = gramMatrixOfInv4 W 1 2 -
                    (invBeta4 W / invAlpha4 W - invSigma4 W / invDelta2 W *
                      (invGamma4 W / invAlpha4 W)) * gramMatrixOfInv4 W 0 2 -
                    (invSigma4 W / invDelta2 W) * gramMatrixOfInv4 W 2 2 := by
                      linear_combination e12 -
                        (invBeta4 W / invAlpha4 W - invSigma4 W / invDelta2 W *
                          (invGamma4 W / invAlpha4 W)) * e02 -
                        (invSigma4 W / invDelta2 W) * e22
                _ = 0 := by
                      rw [hg22, ← h02, hd2, h12]
                      field_simp [hα_ne, h2]; ring)
            (fun x hx => by
              have e00 := hbil_entry x hx 0 0
              have e01 := hbil_entry x hx 0 1
              have e02 := hbil_entry x hx 0 2
              have e11 := hbil_entry x hx 1 1
              have e12 := hbil_entry x hx 1 2
              have e22 := hbil_entry x hx 2 2
              rw [complexMinkowskiSq_explicit]
              rw [p52_complexMinkowskiBilin_explicit] at e00 e01 e02 e11 e12 e22
              simp only [zero_smul, one_smul, zero_add, add_zero, Pi.sub_apply, Pi.smul_apply,
                smul_eq_mul]
              have hg00 : gramMatrixOfInv4 W 0 0 = W 0 := rfl
              have hg11 : gramMatrixOfInv4 W 1 1 = W 1 := rfl
              have hg22 : gramMatrixOfInv4 W 2 2 = W 2 := rfl
              have h00 : diffTuple4 x 0 0 * diffTuple4 x 0 0 -
                  diffTuple4 x 0 1 * diffTuple4 x 0 1 - diffTuple4 x 0 2 * diffTuple4 x 0 2 -
                  diffTuple4 x 0 3 * diffTuple4 x 0 3 = W 0 := by rw [← hg00]; exact e00
              have h11s : diffTuple4 x 1 0 * diffTuple4 x 1 0 -
                  diffTuple4 x 1 1 * diffTuple4 x 1 1 - diffTuple4 x 1 2 * diffTuple4 x 1 2 -
                  diffTuple4 x 1 3 * diffTuple4 x 1 3 = W 1 := by rw [← hg11]; exact e11
              have h22s : diffTuple4 x 2 0 * diffTuple4 x 2 0 -
                  diffTuple4 x 2 1 * diffTuple4 x 2 1 - diffTuple4 x 2 2 * diffTuple4 x 2 2 -
                  diffTuple4 x 2 3 * diffTuple4 x 2 3 = W 2 := by rw [← hg22]; exact e22
              have hW1 : W 1 = invBeta4 W ^ 2 - invDelta1 W := by dsimp [invDelta1]; ring
              have hW2 : W 2 = invGamma4 W ^ 2 - invDelta2 W := by dsimp [invDelta2]; ring
              have hg12 : gramMatrixOfInv4 W 1 2 = invBeta4 W * invGamma4 W - invSigma4 W := by
                dsimp [invSigma4]; ring
              calc
                _ = W 1 - 2 * ((invBeta4 W / invAlpha4 W - invSigma4 W / invDelta2 W *
                      (invGamma4 W / invAlpha4 W)) * gramMatrixOfInv4 W 0 1 +
                      (invSigma4 W / invDelta2 W) * gramMatrixOfInv4 W 1 2) +
                      (invBeta4 W / invAlpha4 W - invSigma4 W / invDelta2 W *
                        (invGamma4 W / invAlpha4 W)) ^ 2 * W 0 +
                      2 * (invBeta4 W / invAlpha4 W - invSigma4 W / invDelta2 W *
                        (invGamma4 W / invAlpha4 W)) * (invSigma4 W / invDelta2 W) *
                        gramMatrixOfInv4 W 0 2 +
                      (invSigma4 W / invDelta2 W) ^ 2 * W 2 := by
                        linear_combination h11s -
                          2 * (invBeta4 W / invAlpha4 W - invSigma4 W / invDelta2 W *
                            (invGamma4 W / invAlpha4 W)) * e01 -
                          2 * (invSigma4 W / invDelta2 W) * e12 +
                          (invBeta4 W / invAlpha4 W - invSigma4 W / invDelta2 W *
                            (invGamma4 W / invAlpha4 W)) ^ 2 * h00 +
                          2 * (invBeta4 W / invAlpha4 W - invSigma4 W / invDelta2 W *
                            (invGamma4 W / invAlpha4 W)) * (invSigma4 W / invDelta2 W) * e02 +
                          (invSigma4 W / invDelta2 W) ^ 2 * h22s
                _ = 0 := by
                      rw [hW1, hW2, hg12, ← hα_sq, ← h01, ← h02]
                      field_simp [hα_ne, h2]
                      linear_combination (-invDelta2 W) * hdet_red)
        · push Not at h1 h2
          rw [h1, zero_mul, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hdet_red
          exact p52_rank1_mem_extended_tube_four hw₀_ft hW_cut rfl hw₀_eq h1 h2 hdet_red

theorem extended_tube_four_eq_preimage_invariantExtendedTube4 :
    extended_tube_n 4 = invariantMap4 ⁻¹' invariantExtendedTube4 := by
  ext z
  exact mem_extended_tube_four_iff_invariantMap4 z

theorem mem_permutedExtendedTube_four_iff_invariantMap4 (z : Fin 4 → Fin 4 → ℂ) :
    z ∈ permutedExtendedTube 4 ↔ invariantMap4 z ∈ invariantPermutedTube4 := by
  rw [mem_permutedExtendedTube_iff, invariantPermutedTube4_eq_union_perm]
  simp only [Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rintro ⟨π, hzπ⟩
    refine ⟨π, ?_⟩
    rw [← invariantMap4_perm]
    exact (mem_extended_tube_four_iff_invariantMap4 (z ∘ π)).mp hzπ
  · rintro ⟨π, hWπ⟩
    refine ⟨π, ?_⟩
    rw [mem_extended_tube_four_iff_invariantMap4, invariantMap4_perm]
    exact hWπ

theorem permutedExtendedTube_four_eq_preimage_invariantPermutedTube4 :
    permutedExtendedTube 4 = invariantMap4 ⁻¹' invariantPermutedTube4 := by
  ext z
  exact mem_permutedExtendedTube_four_iff_invariantMap4 z

theorem isOpen_iff_preimage_invariantMap4 {Ω : Set (Fin 6 → ℂ)}
    (hΩ_sub : Ω ⊆ invariantCutDomain4) :
    IsOpen Ω ↔ IsOpen (invariantMap4 ⁻¹' Ω) := by
  constructor
  · intro hΩ
    exact hΩ.preimage continuous_invariantMap4
  · intro h_pre
    rw [isOpen_iff_mem_nhds]
    intro W hW
    obtain ⟨s, hs_cont, hs_eq⟩ := exists_continuousAt_section_invariantMap4 (hΩ_sub hW)
    have h_sW : s W ∈ invariantMap4 ⁻¹' Ω := by
      rw [Set.mem_preimage, hs_eq.self_of_nhds]
      exact hW
    have h_nhds : s ⁻¹' (invariantMap4 ⁻¹' Ω) ∈ 𝓝 W :=
      hs_cont.preimage_mem_nhds (h_pre.mem_nhds h_sW)
    refine Filter.mem_of_superset (Filter.inter_mem hs_eq h_nhds) ?_
    rintro W' ⟨hinv, hpre⟩
    rw [Set.mem_preimage, Set.mem_preimage, hinv] at hpre
    exact hpre

theorem isOpen_invariantExtendedTube4 : IsOpen invariantExtendedTube4 := by
  rw [isOpen_iff_preimage_invariantMap4 invariantExtendedTube4_subset_invariantCutDomain4,
    ← extended_tube_four_eq_preimage_invariantExtendedTube4]
  exact extended_tube_is_open 4

theorem isOpen_invariantPermutedTube4 : IsOpen invariantPermutedTube4 := by
  rw [isOpen_iff_preimage_invariantMap4 invariantPermutedTube4_subset_invariantCutDomain4,
    ← permutedExtendedTube_four_eq_preimage_invariantPermutedTube4]
  exact isOpen_permutedExtendedTube 4

lemma gramDet4_add_smul_e5 (W : Fin 6 → ℂ) (t : ℂ) :
    gramDet4 (W + t • Pi.single 5 1) =
      -(W 1 / 4) * t ^ 2 +
        (gramMatrixOfInv4 W 0 1 * gramMatrixOfInv4 W 1 2 -
          W 1 * gramMatrixOfInv4 W 0 2) * t +
        gramDet4 W := by
  have hg00 : gramMatrixOfInv4 (W + t • Pi.single 5 1) 0 0 = gramMatrixOfInv4 W 0 0 := by
    change W 0 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 0 = W 0; simp
  have hg11 : gramMatrixOfInv4 (W + t • Pi.single 5 1) 1 1 = gramMatrixOfInv4 W 1 1 := by
    change W 1 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 1 = W 1; simp
  have hg22 : gramMatrixOfInv4 (W + t • Pi.single 5 1) 2 2 = gramMatrixOfInv4 W 2 2 := by
    change W 2 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 2 = W 2; simp
  have hg01 : gramMatrixOfInv4 (W + t • Pi.single 5 1) 0 1 = gramMatrixOfInv4 W 0 1 := by
    change ((W 3 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 3) -
      (W 0 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 0) -
      (W 1 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 1)) / 2 =
      (W 3 - W 0 - W 1) / 2
    simp
  have hg12 : gramMatrixOfInv4 (W + t • Pi.single 5 1) 1 2 = gramMatrixOfInv4 W 1 2 := by
    change ((W 4 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 4) -
      (W 1 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 1) -
      (W 2 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 2)) / 2 =
      (W 4 - W 1 - W 2) / 2
    simp
  have hg02 : gramMatrixOfInv4 (W + t • Pi.single 5 1) 0 2 =
      gramMatrixOfInv4 W 0 2 + t / 2 := by
    change ((W 5 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 5) -
      (W 3 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 3) -
      (W 4 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 4) +
      (W 1 + t * Pi.single (M := fun _ : Fin 6 => ℂ) 5 1 1)) / 2 =
      (W 5 - W 3 - W 4 + W 1) / 2 + t / 2
    simp; ring
  have h10 : ∀ U, gramMatrixOfInv4 U 1 0 = gramMatrixOfInv4 U 0 1 := fun U =>
    congrFun (congrFun (gramMatrixOfInv4_transpose U) 0) 1
  have h20 : ∀ U, gramMatrixOfInv4 U 2 0 = gramMatrixOfInv4 U 0 2 := fun U =>
    congrFun (congrFun (gramMatrixOfInv4_transpose U) 0) 2
  have h21 : ∀ U, gramMatrixOfInv4 U 2 1 = gramMatrixOfInv4 U 1 2 := fun U =>
    congrFun (congrFun (gramMatrixOfInv4_transpose U) 1) 2
  have hg11W : gramMatrixOfInv4 W 1 1 = W 1 := rfl
  dsimp [gramDet4]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  rw [h10, h20, h21, h10, h20, h21, hg00, hg11, hg22, hg01, hg12, hg02, hg11W]
  ring

private lemma p52_cubic_ne_zero_of_four_roots {c0 c1 c2 c3 : ℂ}
    (h0 : c0 ≠ 0) {t1 t2 t3 t4 : ℂ}
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4)
    (hf1 : c0 + c1 * t1 + c2 * t1 ^ 2 + c3 * t1 ^ 3 = 0)
    (hf2 : c0 + c1 * t2 + c2 * t2 ^ 2 + c3 * t2 ^ 3 = 0)
    (hf3 : c0 + c1 * t3 + c2 * t3 ^ 2 + c3 * t3 ^ 3 = 0)
    (hf4 : c0 + c1 * t4 + c2 * t4 ^ 2 + c3 * t4 ^ 3 = 0) : False := by
  have hd : ∀ a b : ℂ, a ≠ b →
      c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3 = 0 →
      c0 + c1 * b + c2 * b ^ 2 + c3 * b ^ 3 = 0 →
      c1 + c2 * (a + b) + c3 * (a ^ 2 + a * b + b ^ 2) = 0 := by
    intro a b hab ha hb
    have hfac : (a - b) * (c1 + c2 * (a + b) + c3 * (a ^ 2 + a * b + b ^ 2)) = 0 := by
      linear_combination ha - hb
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hab)
  have q12 := hd t1 t2 h12 hf1 hf2
  have q13 := hd t1 t3 h13 hf1 hf3
  have q14 := hd t1 t4 h14 hf1 hf4
  have hl : ∀ b c : ℂ, b ≠ c →
      c1 + c2 * (t1 + b) + c3 * (t1 ^ 2 + t1 * b + b ^ 2) = 0 →
      c1 + c2 * (t1 + c) + c3 * (t1 ^ 2 + t1 * c + c ^ 2) = 0 →
      c2 + c3 * (t1 + b + c) = 0 := by
    intro b c hbc hb hc
    have hfac : (b - c) * (c2 + c3 * (t1 + b + c)) = 0 := by linear_combination hb - hc
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hbc)
  have l23 := hl t2 t3 h23 q12 q13
  have l24 := hl t2 t4 h24 q12 q14
  have hc3_fac : (t3 - t4) * c3 = 0 := by linear_combination l23 - l24
  have hc3 : c3 = 0 := (mul_eq_zero.mp hc3_fac).resolve_left (sub_ne_zero.mpr h34)
  rw [hc3, zero_mul, add_zero] at l23
  rw [l23, hc3, zero_mul, zero_mul, add_zero, add_zero] at q12
  rw [q12, l23, hc3] at hf1
  exact h0 (by linear_combination hf1)

private lemma p52_gramDet4_cubic (A v : Fin 6 → ℂ) :
    ∃ c1 c2 c3 : ℂ, ∀ t : ℂ,
      gramDet4 (A + t • v) = gramDet4 A + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 := by
  have hg00 : ∀ t : ℂ,
      gramMatrixOfInv4 (A + t • v) 0 0 = gramMatrixOfInv4 A 0 0 + t * gramMatrixOfInv4 v 0 0 :=
    fun _ => rfl
  have hg11 : ∀ t : ℂ,
      gramMatrixOfInv4 (A + t • v) 1 1 = gramMatrixOfInv4 A 1 1 + t * gramMatrixOfInv4 v 1 1 :=
    fun _ => rfl
  have hg22 : ∀ t : ℂ,
      gramMatrixOfInv4 (A + t • v) 2 2 = gramMatrixOfInv4 A 2 2 + t * gramMatrixOfInv4 v 2 2 :=
    fun _ => rfl
  have hg01 : ∀ t : ℂ,
      gramMatrixOfInv4 (A + t • v) 0 1 = gramMatrixOfInv4 A 0 1 + t * gramMatrixOfInv4 v 0 1 :=
    fun t => by
      change (A 3 + t * v 3 - (A 0 + t * v 0) - (A 1 + t * v 1)) / 2 =
        (A 3 - A 0 - A 1) / 2 + t * ((v 3 - v 0 - v 1) / 2)
      ring
  have hg12 : ∀ t : ℂ,
      gramMatrixOfInv4 (A + t • v) 1 2 = gramMatrixOfInv4 A 1 2 + t * gramMatrixOfInv4 v 1 2 :=
    fun t => by
      change (A 4 + t * v 4 - (A 1 + t * v 1) - (A 2 + t * v 2)) / 2 =
        (A 4 - A 1 - A 2) / 2 + t * ((v 4 - v 1 - v 2) / 2)
      ring
  have hg02 : ∀ t : ℂ,
      gramMatrixOfInv4 (A + t • v) 0 2 = gramMatrixOfInv4 A 0 2 + t * gramMatrixOfInv4 v 0 2 :=
    fun t => by
      change (A 5 + t * v 5 - (A 3 + t * v 3) - (A 4 + t * v 4) + (A 1 + t * v 1)) / 2 =
        (A 5 - A 3 - A 4 + A 1) / 2 + t * ((v 5 - v 3 - v 4 + v 1) / 2)
      ring
  let a00 := gramMatrixOfInv4 A 0 0
  let a01 := gramMatrixOfInv4 A 0 1
  let a02 := gramMatrixOfInv4 A 0 2
  let a11 := gramMatrixOfInv4 A 1 1
  let a12 := gramMatrixOfInv4 A 1 2
  let a22 := gramMatrixOfInv4 A 2 2
  let b00 := gramMatrixOfInv4 v 0 0
  let b01 := gramMatrixOfInv4 v 0 1
  let b02 := gramMatrixOfInv4 v 0 2
  let b11 := gramMatrixOfInv4 v 1 1
  let b12 := gramMatrixOfInv4 v 1 2
  let b22 := gramMatrixOfInv4 v 2 2
  refine ⟨
    b00 * a11 * a22 + a00 * b11 * a22 + a00 * a11 * b22 +
      2 * (b01 * a12 * a02 + a01 * b12 * a02 + a01 * a12 * b02) -
      (b00 * a12 ^ 2 + a00 * (2 * a12 * b12)) -
      (a22 * (2 * a01 * b01) + b22 * a01 ^ 2) -
      (a11 * (2 * a02 * b02) + b11 * a02 ^ 2),
    (b00 * b11 * a22 + b00 * a11 * b22 + a00 * b11 * b22) +
      2 * (b01 * b12 * a02 + b01 * a12 * b02 + a01 * b12 * b02) -
      (a00 * b12 ^ 2 + 2 * b00 * a12 * b12) -
      (a22 * b01 ^ 2 + 2 * b22 * a01 * b01) -
      (a11 * b02 ^ 2 + 2 * b11 * a02 * b02),
    b00 * b11 * b22 + 2 * b01 * b12 * b02 - b00 * b12 ^ 2 - b22 * b01 ^ 2 - b11 * b02 ^ 2,
    fun t => ?_⟩
  have htr : ∀ U, gramMatrixOfInv4 U 1 0 = gramMatrixOfInv4 U 0 1 ∧
      gramMatrixOfInv4 U 2 0 = gramMatrixOfInv4 U 0 2 ∧
      gramMatrixOfInv4 U 2 1 = gramMatrixOfInv4 U 1 2 := fun U =>
    ⟨congrFun (congrFun (gramMatrixOfInv4_transpose U) 0) 1,
      congrFun (congrFun (gramMatrixOfInv4_transpose U) 0) 2,
      congrFun (congrFun (gramMatrixOfInv4_transpose U) 1) 2⟩
  dsimp [gramDet4]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  rw [(htr (A + t • v)).1, (htr (A + t • v)).2.1, (htr (A + t • v)).2.2,
    (htr A).1, (htr A).2.1, (htr A).2.2]
  rw [hg00 t, hg01 t, hg02 t, hg11 t, hg12 t, hg22 t]
  ring

private lemma p52_dense_diff_gramDet4_zero {Ω : Set (Fin 6 → ℂ)}
    (hΩ_sub : Ω ⊆ invariantCutDomain4) {W : Fin 6 → ℂ} (hW : W ∈ Ω) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball W r ⊆ Ω) :
    (Metric.ball W r ∩ (Ω \ { U | gramDet4 U = 0 })).Nonempty := by
  have hW1_ne : W 1 ≠ 0 := fun h1 =>
    hΩ_sub hW 1 ⟨by rw [h1, Complex.zero_im], by rw [h1, Complex.zero_re]⟩
  have hn_e5 : ‖(Pi.single 5 (1 : ℂ) : Fin 6 → ℂ)‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    · have hle := norm_le_pi_norm (Pi.single 5 (1 : ℂ) : Fin 6 → ℂ) 5
      simpa using hle
  have hmem : ∀ t : ℂ, ‖t‖ < r → W + t • Pi.single 5 1 ∈ Metric.ball W r := fun t ht => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn_e5, mul_one]
    exact ht
  have ht0 : ‖(0 : ℂ)‖ < r := by simpa using hr
  have ht1 : ‖((r / 2 : ℝ) : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have ht2 : ‖((r / 3 : ℝ) : ℂ)‖ < r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  by_contra hnone
  push Not at hnone
  have h_zero : ∀ t : ℂ, ‖t‖ < r → gramDet4 (W + t • Pi.single 5 1) = 0 := by
    intro t ht
    by_contra hne
    have hmem' : W + t • Pi.single 5 1 ∈ Metric.ball W r ∩ (Ω \ { U | gramDet4 U = 0 }) :=
      ⟨hmem t ht, hball (hmem t ht), hne⟩
    rwa [hnone] at hmem'
  have hz0 := h_zero 0 ht0
  have hz1 := h_zero ((r / 2 : ℝ) : ℂ) ht1
  have hz2 := h_zero ((r / 3 : ℝ) : ℂ) ht2
  rw [gramDet4_add_smul_e5] at hz0 hz1 hz2
  have hc0 : gramDet4 W = 0 := by linear_combination hz0
  rw [hc0, add_zero] at hz1 hz2
  have h12 : ((r / 2 : ℝ) : ℂ) * ((r / 3 : ℝ) : ℂ) *
      (((r / 2 : ℝ) : ℂ) - ((r / 3 : ℝ) : ℂ)) * (W 1 / 4) = 0 := by
    linear_combination ((r / 2 : ℝ) : ℂ) * hz2 - ((r / 3 : ℝ) : ℂ) * hz1
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hW1_zero : W 1 = 0 := by
    rcases mul_eq_zero.mp h12 with hleft | hW14
    · exfalso
      push_cast at hleft
      have hid : (r : ℂ) ^ 3 / 36 = 0 := by linear_combination hleft
      exact pow_ne_zero 3 hr_ne
        (mul_right_cancel₀ (by norm_num : (1 / 36 : ℂ) ≠ 0) (by linear_combination hid))
    · linear_combination 4 * hW14
  exact hW1_ne hW1_zero

theorem isConnected_diff_gramDet4_zero {Ω : Set (Fin 6 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_sub : Ω ⊆ invariantCutDomain4) :
    IsConnected (Ω \ { W | gramDet4 W = 0 }) := by
  let Ω₀ : Set (Fin 6 → ℂ) := Ω \ { W | gramDet4 W = 0 }
  have hΩ₀_open : IsOpen Ω₀ :=
    hΩ_open.sdiff (isClosed_eq differentiable_gramDet4.continuous continuous_const)
  have hΩ₀_ne : Ω₀.Nonempty := by
    obtain ⟨W₀, hW₀⟩ := hΩ_conn.nonempty
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open W₀ hW₀
    obtain ⟨W₁, _, hW₁⟩ := p52_dense_diff_gramDet4_zero hΩ_sub hW₀ hr hball
    exact ⟨W₁, hW₁⟩
  have h_ball_pre : ∀ W₀ ∈ Ω, ∀ r : ℝ, 0 < r → Metric.ball W₀ r ⊆ Ω →
      IsPreconnected (Metric.ball W₀ r ∩ Ω₀) := by
    intro W₀ hW₀ r hr hball
    let B := Metric.ball W₀ r ∩ Ω₀
    have h_arc : ∀ A ∈ B, ∀ C ∈ B,
        ∃ γ : ℝ → Fin 6 → ℂ, Continuous γ ∧ γ 0 = A ∧ γ 1 = C ∧
          ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ B := by
      intro A hA C hC
      let m := max (dist A W₀) (dist C W₀)
      have hm_lt : m < r := max_lt (Metric.mem_ball.mp hA.1) (Metric.mem_ball.mp hC.1)
      let ε : ℝ := (r - m) / (2 * (‖C - A‖ + 1))
      have hε_pos : 0 < ε := by positivity
      let sFn : Fin 4 → ℝ := fun k => ε / ((k.val : ℝ) + 1)
      let tArc : Fin 4 → ℝ → ℂ := fun k u =>
        (u : ℂ) + Complex.I * (sFn k : ℂ) * (u : ℂ) * (1 - (u : ℂ))
      have ht_split : ∀ k u, tArc k u =
          ((u : ℝ) : ℂ) + ((sFn k * u * (1 - u) : ℝ) : ℂ) * Complex.I := fun k u => by
        dsimp [tArc]; push_cast; ring
      have hre_t : ∀ k u, (tArc k u).re = u := fun k u => by rw [ht_split]; simp
      have him_t : ∀ k u, (tArc k u).im = sFn k * u * (1 - u) := fun k u => by
        rw [ht_split]; simp
      obtain ⟨c1, c2, c3, hpoly⟩ := p52_gramDet4_cubic A (C - A)
      have h_avoid : ∃ k : Fin 4, ∀ u ∈ Set.Icc (0 : ℝ) 1,
          gramDet4 (A + tArc k u • (C - A)) ≠ 0 := by
        by_contra hnone
        push Not at hnone
        choose u_fn hu_mem hu_root using hnone
        have hu01 : ∀ k : Fin 4, tArc k (u_fn k) ≠ 0 ∧ tArc k (u_fn k) ≠ 1 ∧
            0 < u_fn k ∧ u_fn k < 1 := fun k => by
          have hk_mem := hu_mem k
          have hk0 : u_fn k ≠ 0 := fun h0 => by
            have hz := hu_root k
            rw [h0] at hz
            have ht0 : tArc k 0 = 0 := by dsimp [tArc]; simp
            rw [ht0, zero_smul, add_zero] at hz
            exact hA.2.2 hz
          have hk1 : u_fn k ≠ 1 := fun h1 => by
            have hz := hu_root k
            rw [h1] at hz
            have ht1 : tArc k 1 = 1 := by dsimp [tArc]; simp
            rw [ht1, one_smul, add_sub_cancel] at hz
            exact hC.2.2 hz
          have hu_pos : 0 < u_fn k := lt_of_le_of_ne hk_mem.1 (Ne.symm hk0)
          have hu_lt : u_fn k < 1 := lt_of_le_of_ne hk_mem.2 hk1
          refine ⟨?_, ?_, hu_pos, hu_lt⟩
          · intro h0
            have hre := congrArg Complex.re h0
            rw [hre_t, Complex.zero_re] at hre
            linarith
          · intro h1
            have hre := congrArg Complex.re h1
            rw [hre_t, Complex.one_re] at hre
            linarith
        have h_inj : ∀ j k : Fin 4, j ≠ k → tArc j (u_fn j) ≠ tArc k (u_fn k) := by
          intro j k hjk heq
          have hre := congrArg Complex.re heq
          have him := congrArg Complex.im heq
          rw [hre_t, hre_t] at hre
          rw [him_t, him_t] at him
          rw [hre] at him
          have hpos_uk : 0 < u_fn k * (1 - u_fn k) :=
            mul_pos (hu01 k).2.2.1 (sub_pos.mpr (hu01 k).2.2.2)
          have hs_eq : sFn j = sFn k := mul_right_cancel₀ (ne_of_gt hpos_uk) (by linarith)
          dsimp [sFn] at hs_eq
          have hne_denom : ((j.val : ℝ) + 1) ≠ ((k.val : ℝ) + 1) := fun hd =>
            hjk (Fin.ext (by exact_mod_cast (add_right_cancel hd)))
          have hs_ne : ε / ((j.val : ℝ) + 1) ≠ ε / ((k.val : ℝ) + 1) := fun h_div => by
            have hposj : (j.val : ℝ) + 1 ≠ 0 := by positivity
            have hposk : (k.val : ℝ) + 1 ≠ 0 := by positivity
            have hmul := (div_eq_div_iff hposj hposk).mp h_div
            exact hne_denom (mul_left_cancel₀ (ne_of_gt hε_pos) hmul).symm
          exact hs_ne hs_eq
        refine p52_cubic_ne_zero_of_four_roots (c1 := c1) (c2 := c2) (c3 := c3) hA.2.2
          (h_inj 0 1 (by decide)) (h_inj 0 2 (by decide)) (h_inj 0 3 (by decide))
          (h_inj 1 2 (by decide)) (h_inj 1 3 (by decide)) (h_inj 2 3 (by decide))
          ?_ ?_ ?_ ?_
        · rw [← hpoly]; exact hu_root 0
        · rw [← hpoly]; exact hu_root 1
        · rw [← hpoly]; exact hu_root 2
        · rw [← hpoly]; exact hu_root 3
      obtain ⟨k, hk⟩ := h_avoid
      let γ : ℝ → Fin 6 → ℂ := fun u => A + tArc k u • (C - A)
      have h_tarc_cont : Continuous (fun u : ℝ => tArc k u) := by
        have hc_split : (fun u : ℝ => tArc k u) =
            fun u => ((u : ℝ) : ℂ) + ((sFn k * u * (1 - u) : ℝ) : ℂ) * Complex.I :=
          funext (ht_split k)
        rw [hc_split]
        refine (Complex.continuous_ofReal.comp continuous_id).add ?_
        exact (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul
            (continuous_const.sub continuous_id))).mul continuous_const
      refine ⟨γ, continuous_const.add (h_tarc_cont.smul continuous_const), ?_, ?_, ?_⟩
      · have ht0 : tArc k 0 = 0 := by dsimp [tArc]; simp
        change A + tArc k 0 • (C - A) = A
        rw [ht0, zero_smul, add_zero]
      · have ht1 : tArc k 1 = 1 := by dsimp [tArc]; simp
        change A + tArc k 1 • (C - A) = C
        rw [ht1, one_smul, add_sub_cancel]
      · intro u hu
        have h_in_ball : γ u ∈ Metric.ball W₀ r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdecomp : γ u - W₀ =
              (((1 - u : ℝ) : ℂ) • (A - W₀) + (u : ℂ) • (C - W₀)) +
              (Complex.I * (sFn k : ℂ) * (u : ℂ) * (1 - (u : ℂ))) • (C - A) := by
            dsimp [γ, tArc]
            ext μ; simp; ring
          rw [hdecomp]
          have hlin_le : ‖((1 - u : ℝ) : ℂ) • (A - W₀) + (u : ℂ) • (C - W₀)‖ ≤ m := by
            calc _ ≤ ‖((1 - u : ℝ) : ℂ) • (A - W₀)‖ + ‖(u : ℂ) • (C - W₀)‖ :=
                  norm_add_le _ _
              _ = (1 - u) * dist A W₀ + u * dist C W₀ := by
                  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_of_nonneg hu.1,
                    dist_eq_norm, dist_eq_norm]
              _ ≤ (1 - u) * m + u * m :=
                  add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hu.2))
                    (mul_le_mul_of_nonneg_left (le_max_right _ _) hu.1)
              _ = m := by ring
          have him_le : ‖(Complex.I * (sFn k : ℂ) * (u : ℂ) *
                (1 - (u : ℂ))) • (C - A)‖ < r - m := by
            have hs_pos : 0 < sFn k := div_pos hε_pos (by positivity)
            have hs_le : sFn k ≤ ε :=
              div_le_self hε_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k.val])
            have htu : u * (1 - u) ≤ 1 := by nlinarith [hu.1, hu.2]
            have htu_nn : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
            rw [norm_smul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
            have heq_t : ‖(u : ℂ)‖ * ‖1 - (u : ℂ)‖ = u * (1 - u) := by
              have h1sub : (1 : ℂ) - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; ring
              rw [h1sub, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu.1,
                Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
            rw [mul_assoc (sFn k), heq_t, ← mul_assoc]
            have hne : ‖C - A‖ + 1 ≠ 0 := by positivity
            calc sFn k * u * (1 - u) * ‖C - A‖
                = sFn k * (u * (1 - u)) * ‖C - A‖ := by ring
              _ ≤ ε * 1 * ‖C - A‖ :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hs_le htu htu_nn hε_pos.le) (norm_nonneg _)
              _ = ((r - m) / 2) * (‖C - A‖ / (‖C - A‖ + 1)) := by
                  dsimp [ε]; field_simp [hne]
              _ < ((r - m) / 2) * 1 := by
                  have hfrac : ‖C - A‖ / (‖C - A‖ + 1) < 1 :=
                    (div_lt_one (by positivity)).mpr (by linarith)
                  exact mul_lt_mul_of_pos_left hfrac (by linarith)
              _ < r - m := by linarith
          exact (norm_add_le _ _).trans_lt
            (add_lt_add_of_le_of_lt hlin_le him_le |>.trans_eq (by ring))
        exact ⟨h_in_ball, hball h_in_ball, hk u hu⟩
    intro U V hU hV hcov ⟨A, hAB, hAU⟩ ⟨C, hCB, hCV⟩
    obtain ⟨γ, hγ_cont, hγ0, hγ1, hγB⟩ := h_arc A hAB C hCB
    have hpre_arc : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).isPreconnected.image γ hγ_cont.continuousOn
    obtain ⟨W, ⟨u, hu, hW_eq⟩, hUV⟩ := hpre_arc U V hU hV
      (fun _ ⟨u, hu, h⟩ => h ▸ hcov (hγB u hu))
      ⟨A, ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩, hAU⟩
      ⟨C, ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩, hCV⟩
    exact ⟨W, hW_eq ▸ hγB u hu, hUV⟩
  refine ⟨hΩ₀_ne, fun U V hU hV hcov ⟨A₀, hA₀, hA₀U⟩ ⟨C₀, hC₀, hC₀V⟩ => ?_⟩
  by_contra h_empty
  have hdisj : Ω₀ ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.mp h_empty
  let U_t : Set (Fin 6 → ℂ) :=
    { W ∈ Ω | ∃ r : ℝ, 0 < r ∧ Metric.ball W r ⊆ Ω ∧ Metric.ball W r ∩ Ω₀ ⊆ U }
  let V_t : Set (Fin 6 → ℂ) :=
    { W ∈ Ω | ∃ r : ℝ, 0 < r ∧ Metric.ball W r ⊆ Ω ∧ Metric.ball W r ∩ Ω₀ ⊆ V }
  have hUt_open : IsOpen U_t := by
    refine Metric.isOpen_iff.mpr fun W hW => ?_
    rcases hW with ⟨_, r, hr, hball, hsub⟩
    refine ⟨r, hr, fun W' hW' => ⟨hball hW', r - dist W' W, sub_pos.mpr (Metric.mem_ball.mp hW'),
      fun X hX => hball (Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hX]) hX),
      fun X hX => hsub ⟨Metric.ball_subset_ball'
        (by linarith [Metric.mem_ball.mp hX.1]) hX.1, hX.2⟩⟩⟩
  have hVt_open : IsOpen V_t := by
    refine Metric.isOpen_iff.mpr fun W hW => ?_
    rcases hW with ⟨_, r, hr, hball, hsub⟩
    refine ⟨r, hr, fun W' hW' => ⟨hball hW', r - dist W' W, sub_pos.mpr (Metric.mem_ball.mp hW'),
      fun X hX => hball (Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hX]) hX),
      fun X hX => hsub ⟨Metric.ball_subset_ball'
        (by linarith [Metric.mem_ball.mp hX.1]) hX.1, hX.2⟩⟩⟩
  have hΩ_cov : Ω ⊆ U_t ∪ V_t := by
    intro W hW
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open W hW
    by_cases h_noV : (Metric.ball W r ∩ Ω₀) ∩ V = ∅
    · left
      refine ⟨hW, r, hr, hball, fun X hX => ?_⟩
      rcases hcov hX.2 with hXU | hXV
      · exact hXU
      · exfalso; have hm : X ∈ (Metric.ball W r ∩ Ω₀) ∩ V := ⟨hX, hXV⟩; rwa [h_noV] at hm
    · by_cases h_noU : (Metric.ball W r ∩ Ω₀) ∩ U = ∅
      · right
        refine ⟨hW, r, hr, hball, fun X hX => ?_⟩
        rcases hcov hX.2 with hXU | hXV
        · exfalso; have hm : X ∈ (Metric.ball W r ∩ Ω₀) ∩ U := ⟨hX, hXU⟩; rwa [h_noU] at hm
        · exact hXV
      · exfalso
        obtain ⟨W', hW'_ball, hW'_UV⟩ := h_ball_pre W hW r hr hball U V hU hV
          (fun X hX => hcov hX.2)
          (Set.nonempty_iff_ne_empty.mpr h_noU)
          (Set.nonempty_iff_ne_empty.mpr h_noV)
        have hm : W' ∈ Ω₀ ∩ (U ∩ V) := ⟨hW'_ball.2, hW'_UV⟩
        rwa [hdisj] at hm
  obtain ⟨rA, hrA, hballA⟩ := Metric.isOpen_iff.mp (hΩ_open.inter hU) A₀ ⟨hA₀.1, hA₀U⟩
  obtain ⟨rC, hrC, hballC⟩ := Metric.isOpen_iff.mp (hΩ_open.inter hV) C₀ ⟨hC₀.1, hC₀V⟩
  have hA_ne : (Ω ∩ U_t).Nonempty := ⟨A₀, hA₀.1, hA₀.1, rA, hrA,
    fun _ hX => (hballA hX).1, fun _ hX => (hballA hX.1).2⟩
  have hC_ne : (Ω ∩ V_t).Nonempty := ⟨C₀, hC₀.1, hC₀.1, rC, hrC,
    fun _ hX => (hballC hX).1, fun _ hX => (hballC hX.1).2⟩
  obtain ⟨W, hWΩ, ⟨_, r1, hr1, hb1, hsub1⟩, ⟨_, r2, hr2, _, hsub2⟩⟩ :=
    hΩ_conn.isPreconnected U_t V_t hUt_open hVt_open hΩ_cov hA_ne hC_ne
  obtain ⟨W₁, hW₁_ball, hW₁_Ω₀⟩ := p52_dense_diff_gramDet4_zero hΩ_sub hWΩ
    (lt_min hr1 hr2) (fun X hX => hb1 (Metric.ball_subset_ball (min_le_left _ _) hX))
  have hU₁ : W₁ ∈ U := hsub1 ⟨Metric.ball_subset_ball (min_le_left _ _) hW₁_ball, hW₁_Ω₀⟩
  have hV₁ : W₁ ∈ V := hsub2 ⟨Metric.ball_subset_ball (min_le_right _ _) hW₁_ball, hW₁_Ω₀⟩
  have hm : W₁ ∈ Ω₀ ∩ (U ∩ V) := ⟨hW₁_Ω₀, hU₁, hV₁⟩
  rwa [hdisj] at hm

lemma p52_mem_closure_preimage_diff_gramDet4_zero {Ω : Set (Fin 6 → ℂ)}
    (hΩ_open : IsOpen Ω) :
    invariantMap4 ⁻¹' Ω ⊆ closure (invariantMap4 ⁻¹' (Ω \ { W | gramDet4 W = 0 })) := by
  intro z hz
  let γ : ℂ → Fin 4 → Fin 4 → ℂ := fun t => z + t • (zNonPlanar4 - z)
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ_diff : Differentiable ℂ γ := by
    have ht : Differentiable ℂ (fun t : ℂ => t) := differentiable_id
    exact (differentiable_const z).add (ht.smul (differentiable_const (zNonPlanar4 - z)))
  have h_open_pre : IsOpen { t : ℂ | invariantMap4 (γ t) ∈ Ω } :=
    hΩ_open.preimage (continuous_invariantMap4.comp hγ_cont)
  have h0_mem : (0 : ℂ) ∈ { t : ℂ | invariantMap4 (γ t) ∈ Ω } := by
    have hγ0 : γ 0 = z := by dsimp [γ]; simp
    rw [Set.mem_ofPred_eq, hγ0]
    exact hz
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp h_open_pre 0 h0_mem
  let φ : (Fin 1 → ℂ) → ℂ := fun u => gramDet4 (invariantMap4 (γ (u 0)))
  have hφ_diff : Differentiable ℂ φ := by
    have hγ1 : Differentiable ℂ (fun u : Fin 1 → ℂ => γ (u 0)) :=
      hγ_diff.comp (differentiable_apply 0)
    exact differentiable_gramDet4.comp (differentiable_invariantMap4.comp hγ1)
  have h_ex : ∀ n : ℕ, ∃ t : ℂ, ‖t‖ < min (δ / 2) (((n : ℝ) + 1)⁻¹) ∧
      gramDet4 (invariantMap4 (γ t)) ≠ 0 := by
    intro n
    by_contra h_none
    push Not at h_none
    let r := min (δ / 2) (((n : ℝ) + 1)⁻¹)
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    have hφ_zero : Set.EqOn φ 0 (Metric.ball (0 : Fin 1 → ℂ) r) := by
      intro u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hu0 : ‖u 0‖ < r := (norm_le_pi_norm u 0).trans_lt hu
      exact h_none (u 0) hu0
    have hφ_univ := differentiableOnC_eqOn_zero_of_isPreconnected (m := 1)
      isOpen_univ (convex_univ (𝕜 := ℝ) (E := Fin 1 → ℂ)).isPreconnected
      hφ_diff.differentiableOn Metric.isOpen_ball (Set.subset_univ _)
      ⟨0, Metric.mem_ball_self hr_pos⟩ hφ_zero
    have h1 := hφ_univ (Set.mem_univ (fun _ : Fin 1 => (1 : ℂ)))
    have hγ1 : γ 1 = zNonPlanar4 := by dsimp [γ]; simp
    dsimp [φ] at h1
    rw [hγ1] at h1
    exact gramDet4_zNonPlanar4_ne_zero h1
  choose t_seq ht_norm ht_ne using h_ex
  have ht_lim : Tendsto t_seq atTop (𝓝 (0 : ℂ)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (ht_norm n).le.trans (min_le_right _ _)) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by rw [one_div]
  have hγ_lim : Tendsto (fun n => γ (t_seq n)) atTop (𝓝 z) := by
    have h0 : γ 0 = z := by dsimp [γ]; simp
    rw [← h0]
    exact hγ_cont.continuousAt.tendsto.comp ht_lim
  refine mem_closure_of_tendsto hγ_lim (Eventually.of_forall fun n => ?_)
  have h_ball : t_seq n ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (ht_norm n).trans_le (le_trans (min_le_left _ _) (by linarith))
  exact ⟨hδ_ball h_ball, ht_ne n⟩

theorem isConnected_preimage_invariantMap4 {Ω : Set (Fin 6 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_sub : Ω ⊆ invariantCutDomain4) :
    IsConnected (invariantMap4 ⁻¹' Ω) := by
  let Ω₀ : Set (Fin 6 → ℂ) := Ω \ { W | gramDet4 W = 0 }
  have hΩ₀_conn : IsConnected Ω₀ := isConnected_diff_gramDet4_zero hΩ_open hΩ_conn hΩ_sub
  have h_fiber_pre : ∀ W ∈ Ω₀, IsPreconnected { z : Fin 4 → Fin 4 → ℂ | invariantMap4 z = W } := by
    intro W hW
    obtain ⟨w, hw⟩ := surjective_invariantMap4 W
    let act : SpecialSpecialComplexLorentzGroup × (Fin 4 → ℂ) → Fin 4 → Fin 4 → ℂ :=
      fun p i => p.1 • w i + p.2
    have h_mat : Continuous (fun p : SpecialSpecialComplexLorentzGroup × (Fin 4 → ℂ) =>
        p.1.val.val) :=
      (Units.continuous_val.comp continuous_subtype_val).comp continuous_fst
    have h_cont : Continuous act := by
      refine continuous_pi fun i => continuous_pi fun μ => ?_
      have h_eq : (fun p : SpecialSpecialComplexLorentzGroup × (Fin 4 → ℂ) => act p i μ) =
          fun p =>
            (p.1.val.val μ 0 * w i 0 + p.1.val.val μ 1 * w i 1 +
              p.1.val.val μ 2 * w i 2 + p.1.val.val μ 3 * w i 3) + p.2 μ := by
        ext p
        change (p.1.val.val *ᵥ w i) μ + p.2 μ = _
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc]
      rw [h_eq]
      have h_term : ∀ ν : Fin 4, Continuous
          (fun p : SpecialSpecialComplexLorentzGroup × (Fin 4 → ℂ) =>
            p.1.val.val μ ν * w i ν) := fun ν =>
        (((continuous_apply ν).comp (continuous_apply μ)).comp h_mat).mul continuous_const
      exact ((((h_term 0).add (h_term 1)).add (h_term 2)).add (h_term 3)).add
        ((continuous_apply μ).comp continuous_snd)
    have h_eq : { z : Fin 4 → Fin 4 → ℂ | invariantMap4 z = W } = act '' Set.univ := by
      ext z
      refine ⟨fun hz => ?_, ?_⟩
      · have hzw : invariantMap4 w = invariantMap4 z := hw.trans hz.symm
        have hdet : gramDet4 (invariantMap4 w) ≠ 0 := by rw [hw]; exact hW.2
        obtain ⟨Λ, c, h_orbit⟩ :=
          exists_poincare_eq_of_invariantMap4_eq_of_gramDet4_ne_zero hzw hdet
        exact ⟨(Λ, c), Set.mem_univ _, h_orbit.symm⟩
      · rintro ⟨⟨Λ, c⟩, _, rfl⟩
        change invariantMap4 (fun i => (Λ • w) i + c) = W
        rw [invariantMap4_add_const, invariantMap4_lorentz_invariant, hw]
    rw [h_eq, ← Set.univ_prod_univ]
    exact (complex_lorentz_connected.prod isConnected_univ).isPreconnected.image act
      h_cont.continuousOn
  have hpre₀_conn : IsConnected (invariantMap4 ⁻¹' Ω₀) := by
    obtain ⟨W₀, hW₀⟩ := hΩ₀_conn.nonempty
    obtain ⟨z₀, hz₀⟩ := surjective_invariantMap4 W₀
    refine ⟨⟨z₀, by rw [Set.mem_preimage, hz₀]; exact hW₀⟩,
      fun U V hU hV hcov ⟨zU, hzU_pre, hzU_U⟩ ⟨zV, hzV_pre, hzV_V⟩ => ?_⟩
    by_contra h_none
    have hdisj : (invariantMap4 ⁻¹' Ω₀) ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.mp h_none
    let U₀ : Set (Fin 6 → ℂ) := { W ∈ Ω₀ | ∃ z, invariantMap4 z = W ∧ z ∈ U }
    let V₀ : Set (Fin 6 → ℂ) := { W ∈ Ω₀ | ∃ z, invariantMap4 z = W ∧ z ∈ V }
    have h_fiber_split : ∀ W ∈ Ω₀,
        { z | invariantMap4 z = W } ⊆ U ∨ { z | invariantMap4 z = W } ⊆ V := by
      intro W hW
      by_cases h_noV : { z | invariantMap4 z = W } ∩ V = ∅
      · left
        intro z hz
        rcases hcov (by rw [Set.mem_preimage, hz]; exact hW) with hzU | hzV
        · exact hzU
        · exfalso; have hm : z ∈ { z | invariantMap4 z = W } ∩ V := ⟨hz, hzV⟩; rwa [h_noV] at hm
      · by_cases h_noU : { z | invariantMap4 z = W } ∩ U = ∅
        · right
          intro z hz
          rcases hcov (by rw [Set.mem_preimage, hz]; exact hW) with hzU | hzV
          · exfalso; have hm : z ∈ { z | invariantMap4 z = W } ∩ U := ⟨hz, hzU⟩; rwa [h_noU] at hm
          · exact hzV
        · exfalso
          obtain ⟨z, hzW, hzUV⟩ := h_fiber_pre W hW U V hU hV
            (fun z hz => hcov (by rw [Set.mem_preimage, hz]; exact hW))
            (Set.nonempty_iff_ne_empty.mpr h_noU)
            (Set.nonempty_iff_ne_empty.mpr h_noV)
          have hm : z ∈ (invariantMap4 ⁻¹' Ω₀) ∩ (U ∩ V) :=
            ⟨by rw [Set.mem_preimage, hzW]; exact hW, hzUV⟩
          rwa [hdisj] at hm
    have hΩ₀_open : IsOpen Ω₀ :=
      hΩ_open.sdiff (isClosed_eq differentiable_gramDet4.continuous continuous_const)
    have hU₀_open : IsOpen U₀ := by
      refine isOpen_iff_mem_nhds.mpr fun W hW => ?_
      rcases hW with ⟨hWΩ₀, z, hzW, hzU⟩
      obtain ⟨s, hs_cont, hs_eq⟩ := exists_continuousAt_section_invariantMap4 (hΩ_sub hWΩ₀.1)
      have hs_in_U : s W ∈ U := by
        have hsW_eq : invariantMap4 (s W) = W := hs_eq.self_of_nhds
        rcases h_fiber_split W hWΩ₀ with hFU | hFV
        · exact hFU hsW_eq
        · exfalso
          have hmem : z ∈ (invariantMap4 ⁻¹' Ω₀) ∩ (U ∩ V) :=
            ⟨by rw [Set.mem_preimage, hzW]; exact hWΩ₀, hzU, hFV hzW⟩
          rwa [hdisj] at hmem
      have h_sU : s ⁻¹' U ∈ 𝓝 W := hs_cont.preimage_mem_nhds (hU.mem_nhds hs_in_U)
      refine Filter.mem_of_superset
        (Filter.inter_mem (hΩ₀_open.mem_nhds hWΩ₀) (Filter.inter_mem hs_eq h_sU)) ?_
      rintro W' ⟨hW'₀, hinv, hU'⟩
      exact ⟨hW'₀, s W', hinv, hU'⟩
    have hV₀_open : IsOpen V₀ := by
      refine isOpen_iff_mem_nhds.mpr fun W hW => ?_
      rcases hW with ⟨hWΩ₀, z, hzW, hzV⟩
      obtain ⟨s, hs_cont, hs_eq⟩ := exists_continuousAt_section_invariantMap4 (hΩ_sub hWΩ₀.1)
      have hs_in_V : s W ∈ V := by
        have hsW_eq : invariantMap4 (s W) = W := hs_eq.self_of_nhds
        rcases h_fiber_split W hWΩ₀ with hFU | hFV
        · exfalso
          have hmem : z ∈ (invariantMap4 ⁻¹' Ω₀) ∩ (U ∩ V) :=
            ⟨by rw [Set.mem_preimage, hzW]; exact hWΩ₀, hFU hzW, hzV⟩
          rwa [hdisj] at hmem
        · exact hFV hsW_eq
      have h_sV : s ⁻¹' V ∈ 𝓝 W := hs_cont.preimage_mem_nhds (hV.mem_nhds hs_in_V)
      refine Filter.mem_of_superset
        (Filter.inter_mem (hΩ₀_open.mem_nhds hWΩ₀) (Filter.inter_mem hs_eq h_sV)) ?_
      rintro W' ⟨hW'₀, hinv, hV'⟩
      exact ⟨hW'₀, s W', hinv, hV'⟩
    have hΩ₀_cov : Ω₀ ⊆ U₀ ∪ V₀ := by
      intro W hW
      obtain ⟨z, hz⟩ := surjective_invariantMap4 W
      rcases hcov (by rw [Set.mem_preimage, hz]; exact hW) with hzU | hzV
      · exact Or.inl ⟨hW, z, hz, hzU⟩
      · exact Or.inr ⟨hW, z, hz, hzV⟩
    obtain ⟨W, hW_Ω₀, ⟨_, z₁, hz₁, hU₁⟩, ⟨_, z₂, hz₂, hV₂⟩⟩ :=
      hΩ₀_conn.isPreconnected U₀ V₀ hU₀_open hV₀_open hΩ₀_cov
        ⟨invariantMap4 zU, hzU_pre, hzU_pre, zU, rfl, hzU_U⟩
        ⟨invariantMap4 zV, hzV_pre, hzV_pre, zV, rfl, hzV_V⟩
    rcases h_fiber_split W hW_Ω₀ with hFU | hFV
    · have hm : z₂ ∈ (invariantMap4 ⁻¹' Ω₀) ∩ (U ∩ V) :=
        ⟨by rw [Set.mem_preimage, hz₂]; exact hW_Ω₀, hFU hz₂, hV₂⟩
      rwa [hdisj] at hm
    · have hm : z₁ ∈ (invariantMap4 ⁻¹' Ω₀) ∩ (U ∩ V) :=
        ⟨by rw [Set.mem_preimage, hz₁]; exact hW_Ω₀, hU₁, hFV hz₁⟩
      rwa [hdisj] at hm
  have h_cl : invariantMap4 ⁻¹' Ω ⊆ closure (invariantMap4 ⁻¹' Ω₀) :=
    p52_mem_closure_preimage_diff_gramDet4_zero hΩ_open
  exact ⟨hpre₀_conn.nonempty.mono (Set.preimage_mono Set.sdiff_subset),
    hpre₀_conn.isPreconnected.subset_closure (Set.preimage_mono Set.sdiff_subset) h_cl⟩

theorem isConnected_pairwiseCutDomain_four : IsConnected (pairwiseCutDomain 4) := by
  rw [pairwiseCutDomain_four_eq_preimage_invariantCutDomain4]
  exact isConnected_preimage_invariantMap4 isOpen_invariantCutDomain4
    isConnected_invariantCutDomain4 Set.Subset.rfl

theorem isDomainOfHolomorphy_pairwiseCutDomain_four :
    IsDomainOfHolomorphy (pairwiseCutDomain 4) := by
  refine ⟨isOpen_pairwiseCutDomain 4, isConnected_pairwiseCutDomain_four, fun Ω hΩ => ?_⟩
  by_cases h_sub : Ω ⊆ pairwiseCutDomain 4
  · exact Set.Subset.antisymm h_sub hΩ.2.2.1
  · obtain ⟨z₀, hz₀_Ω, hz₀_cut⟩ := Set.not_subset.mp h_sub
    have h_ex : ∃ i j : Fin 4, i ≠ j ∧ complexMinkowskiSq (z₀ i - z₀ j) ∈ nonnegRealRay := by
      by_contra h_none
      push Not at h_none
      exact hz₀_cut h_none
    obtain ⟨i, j, hij, hray⟩ := h_ex
    let c : ℝ := (complexMinkowskiSq (z₀ i - z₀ j)).re
    have hc_nn : 0 ≤ c := hray.2
    have h_hit : complexMinkowskiSq (z₀ i - z₀ j) = (c : ℂ) := Complex.ext rfl hray.1
    exact False.elim (no_differentiableOn_extension_of_zero (isOpen_pairwiseCutDomain 4)
      isConnected_pairwiseCutDomain_four.nonempty hΩ.1 hΩ.2.1 hΩ.2.2.1
      (differentiable_pairwiseCutPoly 4 i j c)
      (fun z hz => pairwiseCutPoly_ne_zero_of_mem_pairwiseCutDomain hij hc_nn hz)
      hz₀_Ω (sub_eq_zero.mpr h_hit) hΩ)

def p52_diagV4 : Fin 6 → ℂ := ![1, 1, 1, 0, 0, 0]

lemma p52_norm_diagV4_le : ‖p52_diagV4‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  fin_cases k <;> simp [p52_diagV4]

private lemma p52_gramDet4_diag_cubic (W : Fin 6 → ℂ) :
    ∃ c0 c1 c2 : ℂ, ∀ t : ℂ,
      gramDet4 (W + t • p52_diagV4) = -(1 / 4 : ℂ) * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 := by
  let g00 := W 0
  let g11 := W 1
  let g22 := W 2
  let g01 := (W 3 - W 0 - W 1) / 2
  let g12 := (W 4 - W 1 - W 2) / 2
  let g02 := (W 5 - W 3 - W 4 + W 1) / 2
  let c0 := 2 * g01 * g12 * g02 - g22 * g01 ^ 2 - g11 * g02 ^ 2 - g00 * g12 ^ 2 +
    g00 * g11 * g22
  let c1 := -g02 ^ 2 - 2 * g12 * g02 - g12 ^ 2 - 2 * g01 * g02 + g01 * g12 - g01 ^ 2 +
    2 * g22 * g01 - g11 * g02 + g11 * g22 + 2 * g00 * g12 + g00 * g22 + g00 * g11
  let c2 := g02 + g12 + g01 + (3 / 4 : ℂ) * g11
  refine ⟨c0, c1, c2, fun t => ?_⟩
  have h00 : gramMatrixOfInv4 (W + t • p52_diagV4) 0 0 = g00 + t := by
    simp [gramMatrixOfInv4, p52_diagV4, g00]
  have h11 : gramMatrixOfInv4 (W + t • p52_diagV4) 1 1 = g11 + t := by
    simp [gramMatrixOfInv4, p52_diagV4, g11]
  have h22 : gramMatrixOfInv4 (W + t • p52_diagV4) 2 2 = g22 + t := by
    simp [gramMatrixOfInv4, p52_diagV4, g22]
  have h01 : gramMatrixOfInv4 (W + t • p52_diagV4) 0 1 = g01 - t := by
    simp [gramMatrixOfInv4, p52_diagV4, g01]; ring
  have h10 : gramMatrixOfInv4 (W + t • p52_diagV4) 1 0 = g01 - t := by
    simp [gramMatrixOfInv4, p52_diagV4, g01]; ring
  have h12 : gramMatrixOfInv4 (W + t • p52_diagV4) 1 2 = g12 - t := by
    simp [gramMatrixOfInv4, p52_diagV4, g12]; ring
  have h21 : gramMatrixOfInv4 (W + t • p52_diagV4) 2 1 = g12 - t := by
    simp [gramMatrixOfInv4, p52_diagV4, g12]; ring
  have h02 : gramMatrixOfInv4 (W + t • p52_diagV4) 0 2 = g02 + t / 2 := by
    simp [gramMatrixOfInv4, p52_diagV4, g02]; ring
  have h20 : gramMatrixOfInv4 (W + t • p52_diagV4) 2 0 = g02 + t / 2 := by
    simp [gramMatrixOfInv4, p52_diagV4, g02]; ring
  dsimp [gramDet4]
  rw [Matrix.det_fin_three, h00, h11, h22, h01, h10, h12, h21, h02, h20]
  dsimp [c0, c1, c2]
  ring

lemma p52_gramDet4_diag_roots (W : Fin 6 → ℂ) :
    ∃ R : Finset ℂ, ∀ t : ℂ, t ∈ R ↔ gramDet4 (W + t • p52_diagV4) = 0 := by
  obtain ⟨c0, c1, c2, hc⟩ := p52_gramDet4_diag_cubic W
  let P : Polynomial ℂ := Polynomial.C (-(1 / 4 : ℂ)) * Polynomial.X ^ 3 +
    Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C c0
  have hP_ne : P ≠ 0 := by
    intro hP
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff 3) hP
    simp [P, Polynomial.coeff_X_pow] at hcoeff
  refine ⟨P.roots.toFinset, fun t => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
  change P.eval t = 0 ↔ gramDet4 (W + t • p52_diagV4) = 0
  simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [hc t]

private lemma p52_dense_gramDet4_ne_zero {U : Set (Fin 6 → ℂ)} (hU : IsOpen U)
    {W₀ : Fin 6 → ℂ} (hW₀ : W₀ ∈ U) :
    W₀ ∈ closure (U \ { W | gramDet4 W = 0 }) := by
  rw [mem_closure_iff_nhds]
  intro V hV
  obtain ⟨V₀, hV₀_sub, hV₀_open, hW₀V₀⟩ := mem_nhds_iff.mp hV
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hV₀_open.inter hU) W₀ ⟨hW₀V₀, hW₀⟩
  obtain ⟨R, hR⟩ := p52_gramDet4_diag_roots W₀
  have h_inf : ((fun t : ℝ => (t : ℂ)) '' Set.Ioo (0 : ℝ) (δ / 2)).Infinite :=
    (Set.Ioo_infinite (by positivity : (0 : ℝ) < δ / 2)).image
      Complex.ofReal_injective.injOn
  obtain ⟨z, ⟨t, ht_mem, rfl⟩, hzR⟩ := h_inf.exists_notMem_finset R
  have hmem_ball : W₀ + (t : ℂ) • p52_diagV4 ∈ Metric.ball W₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht_mem.1.le]
    calc t * ‖p52_diagV4‖ ≤ t * 1 := mul_le_mul_of_nonneg_left p52_norm_diagV4_le ht_mem.1.le
      _ = t := mul_one t
      _ < δ / 2 := ht_mem.2
      _ < δ := by linarith
  refine ⟨W₀ + (t : ℂ) • p52_diagV4, hV₀_sub (hball hmem_ball).1,
    (hball hmem_ball).2, fun hzero => hzR ((hR _).mpr hzero)⟩

lemma p52_eqOn_of_eqOn_diff_gramDet4_zero {Ω : Set (Fin 6 → ℂ)} (hΩ : IsOpen Ω)
    {g₁ g₂ : (Fin 6 → ℂ) → ℂ} (hg₁ : ContinuousOn g₁ Ω) (hg₂ : ContinuousOn g₂ Ω)
    (heq : Set.EqOn g₁ g₂ (Ω \ { W | gramDet4 W = 0 })) :
    Set.EqOn g₁ g₂ Ω := by
  intro W₀ hW₀
  have hnb : (𝓝[Ω \ { W | gramDet4 W = 0 }] W₀).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (p52_dense_gramDet4_ne_zero hΩ hW₀)
  have ht1 : Tendsto g₁ (𝓝[Ω \ { W | gramDet4 W = 0 }] W₀) (𝓝 (g₁ W₀)) :=
    (hg₁.continuousAt (hΩ.mem_nhds hW₀)).continuousWithinAt
  have ht2 : Tendsto g₂ (𝓝[Ω \ { W | gramDet4 W = 0 }] W₀) (𝓝 (g₂ W₀)) :=
    (hg₂.continuousAt (hΩ.mem_nhds hW₀)).continuousWithinAt
  have ht1' : Tendsto g₁ (𝓝[Ω \ { W | gramDet4 W = 0 }] W₀) (𝓝 (g₂ W₀)) :=
    ht2.congr' (eventually_nhdsWithin_of_forall fun W hW => (heq hW).symm)
  exact tendsto_nhds_unique ht1 ht1'

private lemma p52_removable_finset :
    ∀ (R : Finset ℂ) {s : Set ℂ}, IsOpen s → ∀ {f : ℂ → ℂ},
      DifferentiableOn ℂ f (s \ (R : Set ℂ)) →
      BddAbove (norm ∘ f '' (s \ (R : Set ℂ))) →
      ∃ f' : ℂ → ℂ, DifferentiableOn ℂ f' s ∧ Set.EqOn f' f (s \ (R : Set ℂ)) := by
  intro R
  induction R using Finset.induction_on with
  | empty =>
    intro s _ f hf _
    exact ⟨f, by simpa using hf, fun _ _ => rfl⟩
  | @insert a R' ha ih =>
    intro s hs f hf hbdd
    have hs'_open : IsOpen (s \ {a}) := hs.sdiff isClosed_singleton
    have h_set_eq : (s \ {a}) \ (R' : Set ℂ) = s \ ((insert a R' : Finset ℂ) : Set ℂ) := by
      ext z
      simp [Finset.coe_insert]
      tauto
    have hf' : DifferentiableOn ℂ f ((s \ {a}) \ (R' : Set ℂ)) := by
      rw [h_set_eq]; exact hf
    have hbdd' : BddAbove (norm ∘ f '' ((s \ {a}) \ (R' : Set ℂ))) := by
      rw [h_set_eq]; exact hbdd
    obtain ⟨f₁, hf₁_diff, hf₁_eq⟩ := ih hs'_open hf' hbdd'
    by_cases has : a ∈ s
    · let U : Set ℂ := s \ (R' : Set ℂ)
      have hU_open : IsOpen U := hs.sdiff R'.finite_toSet.isClosed
      have haU : a ∈ U := ⟨has, ha⟩
      have hU_sub : U \ {a} = s \ ((insert a R' : Finset ℂ) : Set ℂ) := by
        ext z
        simp [U, Finset.coe_insert]
        tauto
      have hf₁_diff_punct : DifferentiableOn ℂ f₁ (U \ {a}) := by
        refine hf₁_diff.mono ?_
        intro z hz
        exact ⟨hz.1.1, hz.2⟩
      have hf₁_bdd_punct : BddAbove (norm ∘ f₁ '' (U \ {a})) := by
        rcases hbdd with ⟨M, hM⟩
        refine ⟨M, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        have hz_eq : z ∈ s \ ((insert a R' : Finset ℂ) : Set ℂ) := hU_sub ▸ hz
        have hfeq : f₁ z = f z := hf₁_eq (h_set_eq ▸ hz_eq)
        change ‖f₁ z‖ ≤ M
        rw [hfeq]
        exact hM ⟨z, hz_eq, rfl⟩
      have hf'_ball := Complex.differentiableOn_update_limUnder_of_bddAbove
        (hU_open.mem_nhds haU) hf₁_diff_punct hf₁_bdd_punct
      let f' := Function.update f₁ a ((𝓝[≠] a).limUnder f₁)
      refine ⟨f', ?_, ?_⟩
      · intro z hz
        by_cases hza : z = a
        · subst hza
          exact ((hf'_ball z haU).differentiableAt (hU_open.mem_nhds haU)).differentiableWithinAt
        · have hz_s' : z ∈ s \ {a} := ⟨hz, hza⟩
          have hf₁_at : DifferentiableAt ℂ f₁ z :=
            (hf₁_diff z hz_s').differentiableAt (hs'_open.mem_nhds hz_s')
          have hev : f' =ᶠ[𝓝 z] f₁ := by
            filter_upwards [hs'_open.mem_nhds hz_s'] with y hy
            exact Function.update_of_ne hy.2 _ f₁
          exact (hf₁_at.congr_of_eventuallyEq hev).differentiableWithinAt
      · intro z hz
        have hza : z ≠ a := fun h => hz.2 (by simp [Finset.coe_insert, h])
        have h1 : f' z = f₁ z := Function.update_of_ne hza _ f₁
        rw [h1]
        exact hf₁_eq (h_set_eq ▸ hz)
    · have hs_eq : s \ {a} = s := Set.sdiff_singleton_eq_self has
      rw [hs_eq] at hf₁_diff hf₁_eq h_set_eq
      refine ⟨f₁, hf₁_diff, ?_⟩
      intro z hz
      exact hf₁_eq (h_set_eq ▸ hz)

noncomputable def p52_cauchyDiag (g : (Fin 6 → ℂ) → ℂ) (r : ℝ)
    (W : Fin 6 → ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
      (fun θ => g (W + circleMap 0 r θ • p52_diagV4))

lemma p52_cauchyDiag_eq {Ω : Set (Fin 6 → ℂ)}
    {g : (Fin 6 → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g (Ω \ { W | gramDet4 W = 0 }))
    {W : Fin 6 → ℂ} {r : ℝ} (hr : 0 < r)
    (hball_sub : ∀ t ∈ Metric.ball (0 : ℂ) (3 * r / 2), W + t • p52_diagV4 ∈ Ω)
    (hbdd : BddAbove (norm ∘ g '' { X ∈ Ω \ { X | gramDet4 X = 0 } |
      ∃ t ∈ Metric.ball (0 : ℂ) (3 * r / 2), X = W + t • p52_diagV4 }))
    (hsphere : ∀ t ∈ Metric.sphere (0 : ℂ) r, gramDet4 (W + t • p52_diagV4) ≠ 0)
    (hW : gramDet4 W ≠ 0) :
    p52_cauchyDiag g r W = g W := by
  let f : ℂ → ℂ := fun t => g (W + t • p52_diagV4)
  obtain ⟨R, hR⟩ := p52_gramDet4_diag_roots W
  have hline_diff : Differentiable ℂ (fun t : ℂ => W + t • p52_diagV4) :=
    (differentiable_const W).add (differentiable_id.smul_const p52_diagV4)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) (3 * r / 2) \ (R : Set ℂ)) := by
    refine hg_diff.comp hline_diff.differentiableOn ?_
    intro t ht
    refine ⟨hball_sub t ht.1, fun hdet => ht.2 ((hR t).mpr hdet)⟩
  have hf_bdd : BddAbove (norm ∘ f '' (Metric.ball (0 : ℂ) (3 * r / 2) \ (R : Set ℂ))) := by
    rcases hbdd with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hmem : W + t • p52_diagV4 ∈ { X ∈ Ω \ { X | gramDet4 X = 0 } |
        ∃ t' ∈ Metric.ball (0 : ℂ) (3 * r / 2), X = W + t' • p52_diagV4 } :=
      ⟨⟨hball_sub t ht.1, fun hdet => ht.2 ((hR t).mpr hdet)⟩, t, ht.1, rfl⟩
    exact hM ⟨_, hmem, rfl⟩
  obtain ⟨f', hf'_diff, hf'_eq⟩ := p52_removable_finset R Metric.isOpen_ball hf_diff hf_bdd
  have hcb_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) (3 * r / 2) := by
    intro t ht
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at ht ⊢
    linarith
  have hf'_cb : DifferentiableOn ℂ f' (Metric.closedBall (0 : ℂ) r) := hf'_diff.mono hcb_sub
  have hcauchy := hf'_cb.circleIntegral_sub_inv_smul (Metric.mem_ball_self hr)
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (3 * r / 2) \ (R : Set ℂ) := by
    refine ⟨Metric.mem_ball_self (by positivity), fun h0 => hW ?_⟩
    have h0' := (hR 0).mp h0
    simpa using h0'
  have hf'0 : f' 0 = g W := by
    have h := hf'_eq h0_mem
    simpa [f] using h
  have hci_eq : circleIntegral (fun z => (z - 0)⁻¹ • f' z) 0 r =
      I * MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
        (fun θ => g (W + circleMap 0 r θ • p52_diagV4)) := by
    dsimp [circleIntegral]
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap 0 r) θ * ((circleMap 0 r θ - 0)⁻¹ * f' (circleMap 0 r θ))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          I * g (W + circleMap 0 r θ • p52_diagV4) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hsp : circleMap 0 r θ ∈ Metric.sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr.le θ
      have hne_det : gramDet4 (W + circleMap 0 r θ • p52_diagV4) ≠ 0 := hsphere _ hsp
      have hc_mem : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) (3 * r / 2) \ (R : Set ℂ) := by
        refine ⟨hcb_sub (Metric.sphere_subset_closedBall hsp), fun hc => hne_det ((hR _).mp hc)⟩
      have hfeq : f' (circleMap 0 r θ) = g (W + circleMap 0 r θ • p52_diagV4) := hf'_eq hc_mem
      have hne0 : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr.ne'
      rw [hfeq, deriv_circleMap, sub_zero]
      field_simp [hne0]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [hci_eq, hf'0] at hcauchy
  have hpi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  dsimp [p52_cauchyDiag]
  have hmul := congrArg (fun x : ℂ => (2 * Real.pi * I)⁻¹ * x) hcauchy
  rw [smul_eq_mul] at hmul
  have hl : (2 * Real.pi * I)⁻¹ * (I *
      MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
        (fun θ => g (W + circleMap 0 r θ • p52_diagV4))) =
      (2 * Real.pi : ℂ)⁻¹ *
        MeasureTheory.integral (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
          (fun θ => g (W + circleMap 0 r θ • p52_diagV4)) := by
    field_simp [hpi_ne, Complex.I_ne_zero]
  have hrhs : (2 * Real.pi * I)⁻¹ * ((2 * ↑Real.pi * I) * g W) = g W := by
    field_simp [hpi_ne, Complex.I_ne_zero]
  rw [hl, hrhs] at hmul
  exact hmul

lemma p52_cauchyDiag_diff {U : Set (Fin 6 → ℂ)} (hU_open : IsOpen U)
    {g : (Fin 6 → ℂ) → ℂ} (hg_diff : DifferentiableOn ℂ g U)
    {W₀ : Fin 6 → ℂ} {r δ : ℝ} (hr : 0 ≤ r)
    (hmem_U : ∀ W ∈ Metric.closedBall W₀ δ, ∀ t ∈ Metric.sphere (0 : ℂ) r,
      W + t • p52_diagV4 ∈ U) :
    DifferentiableOn ℂ (p52_cauchyDiag g r) (Metric.ball W₀ δ) := by
  let K := Metric.closedBall W₀ δ ×ˢ Metric.sphere (0 : ℂ) r
  have hK_comp : IsCompact K := (isCompact_closedBall W₀ δ).prod (isCompact_sphere 0 r)
  have hfderiv_cont : ContinuousOn (fderiv ℂ g) U :=
    Distribution.continuousOn_fderiv_of_differentiableOn hU_open hg_diff
  have hmap_cont : Continuous (fun p : (Fin 6 → ℂ) × ℂ => p.1 + p.2 • p52_diagV4) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hcomp_cont : ContinuousOn
      (fun p : (Fin 6 → ℂ) × ℂ => ‖fderiv ℂ g (p.1 + p.2 • p52_diagV4)‖) K := by
    have hcomp : ContinuousOn
        (fun p : (Fin 6 → ℂ) × ℂ => fderiv ℂ g (p.1 + p.2 • p52_diagV4)) K :=
      hfderiv_cont.comp hmap_cont.continuousOn fun p hp => hmem_U p.1 hp.1 p.2 hp.2
    exact hcomp.norm
  obtain ⟨M, hM⟩ := hK_comp.bddAbove_image hcomp_cont
  intro W₁ hW₁
  let μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let F : (Fin 6 → ℂ) → ℝ → ℂ := fun W θ => g (W + circleMap 0 r θ • p52_diagV4)
  let F' : (Fin 6 → ℂ) → ℝ → (Fin 6 → ℂ) →L[ℂ] ℂ :=
    fun W θ => fderiv ℂ g (W + circleMap 0 r θ • p52_diagV4)
  have hs_nhds : Metric.ball W₀ δ ∈ 𝓝 W₁ := Metric.isOpen_ball.mem_nhds hW₁
  have hF_meas : ∀ᶠ W in 𝓝 W₁, MeasureTheory.AEStronglyMeasurable (F W) μ := by
    filter_upwards [hs_nhds] with W hW
    have hθ : Continuous (fun θ : ℝ => W + circleMap 0 r θ • p52_diagV4) :=
      continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)
    have hg_cont : Continuous (F W) :=
      hg_diff.continuousOn.comp_continuous hθ fun θ =>
        hmem_U W (Metric.ball_subset_closedBall hW) _ (circleMap_mem_sphere 0 hr θ)
    exact hg_cont.aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F W₁) μ := by
    have hθ : Continuous (fun θ : ℝ => W₁ + circleMap 0 r θ • p52_diagV4) :=
      continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)
    have hg_cont : Continuous (F W₁) :=
      hg_diff.continuousOn.comp_continuous hθ fun θ =>
        hmem_U W₁ (Metric.ball_subset_closedBall hW₁) _ (circleMap_mem_sphere 0 hr θ)
    exact hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' W₁) μ := by
    have hθ : Continuous (fun θ : ℝ => W₁ + circleMap 0 r θ • p52_diagV4) :=
      continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)
    have hfd_cont : Continuous (F' W₁) :=
      hfderiv_cont.comp_continuous hθ fun θ =>
        hmem_U W₁ (Metric.ball_subset_closedBall hW₁) _ (circleMap_mem_sphere 0 hr θ)
    exact hfd_cont.aestronglyMeasurable
  have h_bd : ∀ᵐ θ ∂μ, ∀ W ∈ Metric.ball W₀ δ, ‖F' W θ‖ ≤ M := by
    refine Filter.Eventually.of_forall fun θ W hW => ?_
    exact hM ⟨(W, circleMap 0 r θ),
      ⟨Metric.ball_subset_closedBall hW, circleMap_mem_sphere 0 hr θ⟩, rfl⟩
  have hbound_int : MeasureTheory.Integrable (fun _ : ℝ => M) μ :=
    continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h_diff : ∀ᵐ θ ∂μ, ∀ W ∈ Metric.ball W₀ δ,
      HasFDerivAt (fun X => F X θ) (F' W θ) W := by
    refine Filter.Eventually.of_forall fun θ W hW => ?_
    have hpt : W + circleMap 0 r θ • p52_diagV4 ∈ U :=
      hmem_U W (Metric.ball_subset_closedBall hW) _ (circleMap_mem_sphere 0 hr θ)
    have hg_at : HasFDerivAt g (F' W θ) (W + circleMap 0 r θ • p52_diagV4) :=
      ((hg_diff _ hpt).differentiableAt (hU_open.mem_nhds hpt)).hasFDerivAt
    have hadd_at : HasFDerivAt (fun X : Fin 6 → ℂ => X + circleMap 0 r θ • p52_diagV4)
        (ContinuousLinearMap.id ℂ (Fin 6 → ℂ)) W :=
      (hasFDerivAt_id W).add_const (circleMap 0 r θ • p52_diagV4)
    have hc := hg_at.comp W hadd_at
    rwa [ContinuousLinearMap.comp_id] at hc
  have hint := hasFDerivAt_integral_of_dominated_of_fderiv_le hs_nhds hF_meas hF_int hF'_meas
    h_bd hbound_int h_diff
  have hsmul := hint.const_smul ((2 * Real.pi : ℂ)⁻¹)
  have heq_fn : ((2 * Real.pi : ℂ)⁻¹ •
      fun W => MeasureTheory.integral μ (F W)) = p52_cauchyDiag g r := by
    ext W; simp [p52_cauchyDiag, μ, F, smul_eq_mul]
  rw [heq_fn] at hsmul
  exact hsmul.differentiableAt.differentiableWithinAt

lemma p52_gramMatrixOfInv4_entry_norm_le {X : Fin 6 → ℂ} {B : ℝ}
    (hB : ‖X‖ ≤ B) (a b : Fin 3) :
    ‖gramMatrixOfInv4 X a b‖ ≤ 2 * B := by
  have hX : ∀ k : Fin 6, ‖X k‖ ≤ B := fun k => (norm_le_pi_norm X k).trans hB
  have hB_nn : 0 ≤ B := (norm_nonneg X).trans hB
  have hhalf : ∀ z : ℂ, ‖z / 2‖ = ‖z‖ / 2 := fun z => by
    rw [norm_div, Complex.norm_ofNat]
  rcases p52_fin3_cases a with rfl | rfl | rfl <;>
    rcases p52_fin3_cases b with rfl | rfl | rfl
  · exact (hX 0).trans (by linarith)
  · change ‖(X 3 - X 0 - X 1) / 2‖ ≤ 2 * B
    rw [hhalf]
    have h1 := norm_sub_le (X 3 - X 0) (X 1)
    have h2 := norm_sub_le (X 3) (X 0)
    linarith [hX 3, hX 0, hX 1]
  · change ‖(X 5 - X 3 - X 4 + X 1) / 2‖ ≤ 2 * B
    rw [hhalf]
    have h1 := norm_add_le (X 5 - X 3 - X 4) (X 1)
    have h2 := norm_sub_le (X 5 - X 3) (X 4)
    have h3 := norm_sub_le (X 5) (X 3)
    linarith [hX 5, hX 3, hX 4, hX 1]
  · change ‖(X 3 - X 0 - X 1) / 2‖ ≤ 2 * B
    rw [hhalf]
    have h1 := norm_sub_le (X 3 - X 0) (X 1)
    have h2 := norm_sub_le (X 3) (X 0)
    linarith [hX 3, hX 0, hX 1]
  · exact (hX 1).trans (by linarith)
  · change ‖(X 4 - X 1 - X 2) / 2‖ ≤ 2 * B
    rw [hhalf]
    have h1 := norm_sub_le (X 4 - X 1) (X 2)
    have h2 := norm_sub_le (X 4) (X 1)
    linarith [hX 4, hX 1, hX 2]
  · change ‖(X 5 - X 3 - X 4 + X 1) / 2‖ ≤ 2 * B
    rw [hhalf]
    have h1 := norm_add_le (X 5 - X 3 - X 4) (X 1)
    have h2 := norm_sub_le (X 5 - X 3) (X 4)
    have h3 := norm_sub_le (X 5) (X 3)
    linarith [hX 5, hX 3, hX 4, hX 1]
  · change ‖(X 4 - X 1 - X 2) / 2‖ ≤ 2 * B
    rw [hhalf]
    have h1 := norm_sub_le (X 4 - X 1) (X 2)
    have h2 := norm_sub_le (X 4) (X 1)
    linarith [hX 4, hX 1, hX 2]
  · exact (hX 2).trans (by linarith)

lemma p52_gramMatrixOfInv4_sub_entry (X Y : Fin 6 → ℂ) (a b : Fin 3) :
    gramMatrixOfInv4 X a b - gramMatrixOfInv4 Y a b = gramMatrixOfInv4 (X - Y) a b := by
  rcases p52_fin3_cases a with rfl | rfl | rfl <;>
    rcases p52_fin3_cases b with rfl | rfl | rfl <;>
    simp [gramMatrixOfInv4] <;> ring

lemma p52_norm_mul3_sub_le {a1 a2 a3 b1 b2 b3 : ℂ} {M ε : ℝ}
    (hM : 0 ≤ M) (ha2 : ‖a2‖ ≤ M) (ha3 : ‖a3‖ ≤ M)
    (hb1 : ‖b1‖ ≤ M) (hb2 : ‖b2‖ ≤ M)
    (h1 : ‖a1 - b1‖ ≤ ε) (h2 : ‖a2 - b2‖ ≤ ε) (h3 : ‖a3 - b3‖ ≤ ε) :
    ‖a1 * a2 * a3 - b1 * b2 * b3‖ ≤ 3 * M ^ 2 * ε := by
  have hid : a1 * a2 * a3 - b1 * b2 * b3 =
      (a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3 + b1 * b2 * (a3 - b3) := by ring
  rw [hid]
  have hn1 : ‖(a1 - b1) * a2 * a3‖ ≤ M ^ 2 * ε := by
    rw [norm_mul, norm_mul]
    have hε : 0 ≤ ε := (norm_nonneg _).trans h1
    calc ‖a1 - b1‖ * ‖a2‖ * ‖a3‖ ≤ ε * M * M := by
          refine mul_le_mul (mul_le_mul h1 ha2 (norm_nonneg _) hε) ha3 (norm_nonneg _) ?_
          exact mul_nonneg hε hM
      _ = M ^ 2 * ε := by ring
  have hn2 : ‖b1 * (a2 - b2) * a3‖ ≤ M ^ 2 * ε := by
    rw [norm_mul, norm_mul]
    have hε : 0 ≤ ε := (norm_nonneg _).trans h2
    calc ‖b1‖ * ‖a2 - b2‖ * ‖a3‖ ≤ M * ε * M := by
          refine mul_le_mul (mul_le_mul hb1 h2 (norm_nonneg _) hM) ha3 (norm_nonneg _) ?_
          exact mul_nonneg hM hε
      _ = M ^ 2 * ε := by ring
  have hn3 : ‖b1 * b2 * (a3 - b3)‖ ≤ M ^ 2 * ε := by
    rw [norm_mul, norm_mul]
    calc ‖b1‖ * ‖b2‖ * ‖a3 - b3‖ ≤ M * M * ε := by
          refine mul_le_mul (mul_le_mul hb1 hb2 (norm_nonneg _) hM) h3 (norm_nonneg _) ?_
          exact mul_nonneg hM hM
      _ = M ^ 2 * ε := by ring
  have htri1 := norm_add_le ((a1 - b1) * a2 * a3 + b1 * (a2 - b2) * a3) (b1 * b2 * (a3 - b3))
  have htri2 := norm_add_le ((a1 - b1) * a2 * a3) (b1 * (a2 - b2) * a3)
  linarith


end

end QFT
