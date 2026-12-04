import QFT.Envelope.ThreePoint.Trimming
import QFT.Envelope.ThreePoint.Kontinuitat
import Math.SCV.Frechet
import QFT.Envelope.ThreePoint.KW58Gluing

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Geometry.PolarDecomposition Filter Complex Matrix

namespace QFT

noncomputable section

private lemma m6_fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

private def sl2cTranspose (A : SL2C) : SL2C :=
  ⟨A.1ᵀ, by rw [Matrix.det_transpose, A.2]⟩

private def sl2cInvMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

private lemma sl2c_invMat_mul {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det = 1) :
    sl2cInvMat M * M = 1 := by
  rw [Matrix.det_fin_two] at hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2cInvMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hM
  · ring
  · ring
  · linear_combination hM

private lemma sl2c_inv_coe (A : SL2C) : (A⁻¹).1 = sl2cInvMat A.1 := by
  have h1 : A.1 * (A⁻¹).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h2 : sl2cInvMat A.1 * A.1 = 1 := sl2c_invMat_mul A.2
  calc (A⁻¹).1 = 1 * (A⁻¹).1 := (Matrix.one_mul _).symm
    _ = (sl2cInvMat A.1 * A.1) * (A⁻¹).1 := by rw [h2]
    _ = sl2cInvMat A.1 * (A.1 * (A⁻¹).1) := Matrix.mul_assoc _ _ _
    _ = sl2cInvMat A.1 := by rw [h1, Matrix.mul_one]

private def sl2cInvT (A : SL2C) : SL2C := sl2cTranspose A⁻¹

private lemma sl2cInvT_coe (A : SL2C) :
    (sl2cInvT A).1 = !![A.1 1 1, -A.1 1 0; -A.1 0 1, A.1 0 0] := by
  dsimp [sl2cInvT, sl2cTranspose]
  change (A⁻¹).1ᵀ = _
  rw [sl2c_inv_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2cInvMat]

private lemma sl2cInvT_mul (A : SL2C) : A.1 * (sl2cInvT A).1ᵀ = 1 := by
  change A.1 * ((A⁻¹).1ᵀ)ᵀ = 1
  rw [Matrix.transpose_transpose, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one]

private lemma sl2cInvT_neg_one_mul (A : SL2C) :
    sl2cInvT ((-1 : SL2C) * A) = (-1 : SL2C) * sl2cInvT A := by
  apply Subtype.ext
  change (sl2cInvT ((-1 : SL2C) * A)).1 = ((-1 : SL2C) * sl2cInvT A).1
  have hL : ((-1 : SL2C) * A).1 = -A.1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * A.1 = -A.1
    rw [Matrix.neg_mul, Matrix.one_mul]
  have hR : ((-1 : SL2C) * sl2cInvT A).1 = -(sl2cInvT A).1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (sl2cInvT A).1 = -(sl2cInvT A).1
    rw [Matrix.neg_mul, Matrix.one_mul]
  rw [sl2cInvT_coe, hL, hR, sl2cInvT_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma spinorPhi_smul_vec_iff (g : SL2C × SL2C) (v w : Fin 4 → ℂ) :
    spinorPhi g • v = w ↔
      g.1.1 * vec_to_spinor v * g.2.1ᵀ = vec_to_spinor w := by
  have h_act : spinorPhi g • v = spinor_to_vec (g.1.1 * vec_to_spinor v * g.2.1ᵀ) := by
    change spinorPhi_matrix g.1 g.2 *ᵥ v = _
    rw [spinorPhi_matrix_mulVec]
    rfl
  rw [h_act]
  constructor
  · intro h
    have hv := congrArg vec_to_spinor h
    rwa [vec_to_spinor_right_inv] at hv
  · intro h
    rw [h, spinor_to_vec_left_inv]

private lemma vec_to_spinor_sectionDiff1 (W : Fin 3 → ℂ) :
    vec_to_spinor (sectionDiff1 W) = sectionAlpha3 W • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sectionDiff1]

private lemma vec_to_spinor_sectionDiff2Param_one (W : Fin 3 → ℂ) :
    vec_to_spinor (sectionDiff2Param 1 W) =
      !![sectionBeta3 W, sectionDelta3 W; 1, sectionBeta3 W] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sectionDiff2Param]
  · have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring
  · have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring

private lemma sectionMap3_diff01 (W : Fin 3 → ℂ) :
    sectionMap3 W 0 - sectionMap3 W 1 = sectionDiff1 W := by
  ext μ
  simp [sectionMap3, sectionMap3Param]

private lemma sectionMap3_diff12 (W : Fin 3 → ℂ) :
    sectionMap3 W 1 - sectionMap3 W 2 = sectionDiff2Param 1 W := by
  ext μ
  simp [sectionMap3, sectionMap3Param]

private lemma sectionMap3_two (W : Fin 3 → ℂ) : sectionMap3 W 2 = 0 := rfl

private lemma sscl_mul_smul_vec (a b : SpecialSpecialComplexLorentzGroup) (v : Fin 4 → ℂ) :
    (a * b) • v = a • (b • v) := by
  change (a.val.val * b.val.val) *ᵥ v = a.val.val *ᵥ (b.val.val *ᵥ v)
  rw [Matrix.mulVec_mulVec]

private lemma sscl_inv_smul_vec (a : SpecialSpecialComplexLorentzGroup) (v : Fin 4 → ℂ) :
    a⁻¹ • (a • v) = v := inv_smul_smul a v

def stabU_mat (s Δ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let d := 1 - s ^ 2 * Δ
  !![(1 + s ^ 2 * Δ) / d, (2 * s * Δ) / d; (2 * s) / d, (1 + s ^ 2 * Δ) / d]

lemma stabU_mat_det {s Δ : ℂ} (hd : 1 - s ^ 2 * Δ ≠ 0) :
    (stabU_mat s Δ).det = 1 := by
  dsimp [stabU_mat]
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hd]
  ring

def stabU (s : ℂ) (w : Fin 3 → ℂ) (hd : 1 - s ^ 2 * sectionDelta3 w ≠ 0) : SL2C :=
  ⟨stabU_mat s (sectionDelta3 w), stabU_mat_det hd⟩

private lemma stabU_entries (s : ℂ) (w : Fin 3 → ℂ) (hd : 1 - s ^ 2 * sectionDelta3 w ≠ 0) :
    (stabU s w hd).1 0 0 = (1 + s ^ 2 * sectionDelta3 w) / (1 - s ^ 2 * sectionDelta3 w) ∧
    (stabU s w hd).1 0 1 = (2 * s * sectionDelta3 w) / (1 - s ^ 2 * sectionDelta3 w) ∧
    (stabU s w hd).1 1 0 = (2 * s) / (1 - s ^ 2 * sectionDelta3 w) ∧
    (stabU s w hd).1 1 1 = (1 + s ^ 2 * sectionDelta3 w) / (1 - s ^ 2 * sectionDelta3 w) := by
  simp only [stabU, stabU_mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, and_self]

def stabG (s : ℂ) (w : Fin 3 → ℂ) (hd : 1 - s ^ 2 * sectionDelta3 w ≠ 0) : SL2C × SL2C :=
  (stabU s w hd, sl2cInvT (stabU s w hd))

private lemma neg_stabU_eq_of_entries {w : Fin 3 → ℂ} {U : SL2C} {s : ℂ}
    (hd : 1 - s ^ 2 * sectionDelta3 w ≠ 0)
    (ha : U.1 0 0 = -1) (h11 : U.1 1 1 = U.1 0 0)
    (h01 : U.1 0 1 = U.1 1 0 * sectionDelta3 w)
    (hs : s = -(U.1 1 0) / 2)
    (hs2Δ : s ^ 2 * sectionDelta3 w = 0) :
    ((-1 : SL2C) * stabU s w hd) = U := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (stabU s w hd).1 = U.1
  rw [Matrix.neg_mul, Matrix.one_mul]
  rcases stabU_entries s w hd with ⟨hs00, hs01, hs10, hs11⟩
  refine Matrix.ext fun i j => ?_
  match i, j with
  | 0, 0 => change -(stabU s w hd).1 0 0 = U.1 0 0; rw [hs00, hs2Δ, ha]; ring
  | 0, 1 => change -(stabU s w hd).1 0 1 = U.1 0 1; rw [hs01, hs2Δ, h01, hs]; ring
  | 1, 0 => change -(stabU s w hd).1 1 0 = U.1 1 0; rw [hs10, hs2Δ, hs]; ring
  | 1, 1 => change -(stabU s w hd).1 1 1 = U.1 1 1; rw [hs11, hs2Δ, h11, ha]; ring

private lemma stabU_eq_of_entries {w : Fin 3 → ℂ} {U : SL2C} {s : ℂ}
    (hd : 1 - s ^ 2 * sectionDelta3 w ≠ 0)
    (ha : U.1 0 0 + 1 ≠ 0) (h11 : U.1 1 1 = U.1 0 0)
    (h01 : U.1 0 1 = U.1 1 0 * sectionDelta3 w)
    (hs : s = U.1 1 0 / (U.1 0 0 + 1))
    (h_d_id : 1 - s ^ 2 * sectionDelta3 w = 2 / (U.1 0 0 + 1))
    (h_n_id : 1 + s ^ 2 * sectionDelta3 w = 2 * U.1 0 0 / (U.1 0 0 + 1)) :
    stabU s w hd = U := by
  apply Subtype.ext
  change (stabU s w hd).1 = U.1
  rcases stabU_entries s w hd with ⟨hs00, hs01, hs10, hs11⟩
  refine Matrix.ext fun i j => ?_
  match i, j with
  | 0, 0 =>
      change (stabU s w hd).1 0 0 = U.1 0 0; rw [hs00, h_n_id, h_d_id]; field_simp [ha]
  | 0, 1 =>
      change (stabU s w hd).1 0 1 = U.1 0 1; rw [hs01, h_d_id, h01, hs]; field_simp [ha]
  | 1, 0 =>
      change (stabU s w hd).1 1 0 = U.1 1 0; rw [hs10, h_d_id, hs]; field_simp [ha]
  | 1, 1 =>
      change (stabU s w hd).1 1 1 = U.1 1 1; rw [hs11, h_n_id, h_d_id, h11]; field_simp [ha]

lemma stabG_fixes_sectionMap3 {s : ℂ} {w : Fin 3 → ℂ}
    (hd : 1 - s ^ 2 * sectionDelta3 w ≠ 0) :
    spinorPhi (stabG s w hd) • sectionMap3 w = sectionMap3 w := by
  let g := stabG s w hd
  have h_diff1 : spinorPhi g • sectionDiff1 w = sectionDiff1 w := by
    rw [spinorPhi_smul_vec_iff, vec_to_spinor_sectionDiff1]
    change (stabU s w hd).1 * (sectionAlpha3 w • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (sl2cInvT (stabU s w hd)).1ᵀ = sectionAlpha3 w • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, sl2cInvT_mul]
  have h_diff2 : spinorPhi g • sectionDiff2Param 1 w = sectionDiff2Param 1 w := by
    rw [spinorPhi_smul_vec_iff, vec_to_spinor_sectionDiff2Param_one]
    let U := stabU s w hd
    let β := sectionBeta3 w
    let Δ := sectionDelta3 w
    have h_inv_comm : U.1 * !![β, Δ; 1, β] = !![β, Δ; 1, β] * U.1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, stabU, stabU_mat, β, Δ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    change U.1 * !![β, Δ; 1, β] * (sl2cInvT U).1ᵀ = !![β, Δ; 1, β]
    rw [h_inv_comm, Matrix.mul_assoc, sl2cInvT_mul, Matrix.mul_one]
  ext i μ
  fin_cases i
  · have h0 : sectionMap3 w 0 = sectionDiff1 w + sectionDiff2Param 1 w := by
      ext ν
      simp [sectionMap3, sectionMap3Param]
    change ((spinorPhi g).val.val *ᵥ (sectionMap3 w 0)) μ = sectionMap3 w 0 μ
    rw [h0, Matrix.mulVec_add]
    have h1 := congrFun h_diff1 μ
    have h2 := congrFun h_diff2 μ
    change ((spinorPhi g).val.val *ᵥ sectionDiff1 w) μ = sectionDiff1 w μ at h1
    change ((spinorPhi g).val.val *ᵥ sectionDiff2Param 1 w) μ = sectionDiff2Param 1 w μ at h2
    simp only [Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]
  · have h1 : sectionMap3 w 1 = sectionDiff2Param 1 w := by
      ext ν
      simp [sectionMap3, sectionMap3Param]
    change ((spinorPhi g).val.val *ᵥ sectionMap3 w 1) μ = sectionMap3 w 1 μ
    rw [h1]
    exact congrFun h_diff2 μ
  · have h2 : sectionMap3 w 2 = 0 := sectionMap3_two w
    change ((spinorPhi g).val.val *ᵥ sectionMap3 w 2) μ = sectionMap3 w 2 μ
    rw [h2, Matrix.mulVec_zero]

private lemma isConnected_stabFiber (Δ : ℂ) :
    IsConnected { s : ℂ | 1 - s ^ 2 * Δ ≠ 0 } := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    simpa using isConnected_univ
  · obtain ⟨r, hr_sq, _⟩ := Geometry.complex_exists_sq_of_ne_zero (inv_ne_zero hΔ)
    have h_eq : { s : ℂ | 1 - s ^ 2 * Δ ≠ 0 } = ({r, -r} : Set ℂ)ᶜ := by
      ext s
      simp only [Set.mem_ofPred_eq, ne_eq, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · intro h hs
        apply h
        rcases hs with rfl | rfl
        · rw [hr_sq, inv_mul_cancel₀ hΔ, sub_self]
        · rw [neg_sq, hr_sq, inv_mul_cancel₀ hΔ, sub_self]
      · intro hs h0
        apply hs
        have hs2 : s ^ 2 = r ^ 2 := by
          rw [hr_sq]
          have h1 : s ^ 2 * Δ = 1 := (sub_eq_zero.mp h0).symm
          calc s ^ 2 = s ^ 2 * (Δ * Δ⁻¹) := by rw [mul_inv_cancel₀ hΔ, mul_one]
            _ = (s ^ 2 * Δ) * Δ⁻¹ := by ring
            _ = Δ⁻¹ := by rw [h1, one_mul]
        exact sq_eq_sq_iff_eq_or_eq_neg.mp hs2
    rw [h_eq]
    have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]
      norm_num
    exact Set.Countable.isConnected_compl_of_one_lt_rank hrank
      (Set.toFinite ({r, -r} : Set ℂ)).countable

private def snoc3 (u : Fin 3 → ℂ) (t : ℂ) : Fin 4 → ℂ :=
  fun i => if h : i.val < 3 then u ⟨i.val, h⟩ else t

private lemma snoc3_init (u : Fin 3 → ℂ) (t : ℂ) : Fin.init (snoc3 u t) = u := by
  ext i
  simp [snoc3, Fin.init]

private lemma snoc3_last (u : Fin 3 → ℂ) (t : ℂ) : snoc3 u t 3 = t := by
  simp [snoc3]

private lemma snoc3_init_self (X : Fin 4 → ℂ) : snoc3 (Fin.init X) (X 3) = X := by
  ext i
  fin_cases i <;> simp [snoc3, Fin.init]

private def traceless2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M - ((M 0 0 + M 1 1) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

private lemma traceless2_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    traceless2 (M + N) = traceless2 M + traceless2 N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceless2] <;> ring

private lemma traceless2_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    traceless2 (c • M) = c • traceless2 M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [traceless2] <;> ring

private lemma sl2cInvMat_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2cInvMat (M + N) = sl2cInvMat M + sl2cInvMat N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2cInvMat] <;> ring

private lemma sl2cInvMat_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2cInvMat (c • M) = c • sl2cInvMat M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2cInvMat]

private lemma mat2_mul_sl2cInvMat (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M * sl2cInvMat M = M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2cInvMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sl2cInvMat_mul_mat2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2cInvMat M * M = M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2cInvMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def xiPerp3 (z : Fin 3 → Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  traceless2 (vec_to_spinor (z 1 - z 2) * sl2cInvMat (vec_to_spinor (z 0 - z 1)))

private lemma differentiable_vec_to_spinor_entry (k : Fin 3) (a b : Fin 2) :
    Differentiable ℂ (fun z : Fin 3 → Fin 4 → ℂ => vec_to_spinor (z k) a b) := by
  have h_eq : (fun z : Fin 3 → Fin 4 → ℂ => vec_to_spinor (z k) a b) =
      fun z => z k 0 * sigma_0 a b + z k 1 * sigma_1 a b +
        z k 2 * sigma_2 a b + z k 3 * sigma_3 a b := rfl
  rw [h_eq]
  have hk : Differentiable ℂ (fun z : Fin 3 → Fin 4 → ℂ => z k) := differentiable_apply k
  exact (((((differentiable_apply (0 : Fin 4)).comp hk).mul_const _).add
    (((differentiable_apply (1 : Fin 4)).comp hk).mul_const _)).add
    (((differentiable_apply (2 : Fin 4)).comp hk).mul_const _)).add
    (((differentiable_apply (3 : Fin 4)).comp hk).mul_const _)

private lemma differentiable_vec_to_spinor_diff (i j : Fin 3) (a b : Fin 2) :
    Differentiable ℂ (fun z : Fin 3 → Fin 4 → ℂ => vec_to_spinor (z i - z j) a b) := by
  have h_eq : (fun z : Fin 3 → Fin 4 → ℂ => vec_to_spinor (z i - z j) a b) =
      fun z => vec_to_spinor (z i) a b - vec_to_spinor (z j) a b := by
    ext z
    have hsub : z i - z j = z i + (-1 : ℂ) • z j := by
      ext μ
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul,
        sub_eq_add_neg]
    rw [hsub, vec_to_spinor_add, vec_to_spinor_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg]
  rw [h_eq]
  exact (differentiable_vec_to_spinor_entry i a b).sub (differentiable_vec_to_spinor_entry j a b)

private lemma differentiable_xiPerp3_entry (a b : Fin 2) :
    Differentiable ℂ (fun z : Fin 3 → Fin 4 → ℂ => xiPerp3 z a b) := by
  let M2 : (Fin 3 → Fin 4 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ := fun z => vec_to_spinor (z 1 - z 2)
  let N1 : (Fin 3 → Fin 4 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun z => sl2cInvMat (vec_to_spinor (z 0 - z 1))
  have hM2 : ∀ i j, Differentiable ℂ (fun z => M2 z i j) :=
    fun i j => differentiable_vec_to_spinor_diff 1 2 i j
  have hN1 : ∀ i j, Differentiable ℂ (fun z => N1 z i j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact differentiable_vec_to_spinor_diff 0 1 1 1
    · exact (differentiable_vec_to_spinor_diff 0 1 0 1).neg
    · exact (differentiable_vec_to_spinor_diff 0 1 1 0).neg
    · exact differentiable_vec_to_spinor_diff 0 1 0 0
  have hProd : ∀ i j, Differentiable ℂ (fun z => (M2 z * N1 z) i j) := by
    intro i j
    have h_eq : (fun z => (M2 z * N1 z) i j) =
        fun z => M2 z i 0 * N1 z 0 j + M2 z i 1 * N1 z 1 j := by
      ext z
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h_eq]
    exact ((hM2 i 0).mul (hN1 0 j)).add ((hM2 i 1).mul (hN1 1 j))
  have h_tr : Differentiable ℂ
      (fun z => ((M2 z * N1 z) 0 0 + (M2 z * N1 z) 1 1) / (2 : ℂ)) := by
    simp_rw [div_eq_mul_inv]
    exact ((hProd 0 0).add (hProd 1 1)).mul_const (2 : ℂ)⁻¹
  rcases m6_fin2_cases a with rfl | rfl <;> rcases m6_fin2_cases b with rfl | rfl
  · have h_eq : (fun z => xiPerp3 z 0 0) =
        fun z => (M2 z * N1 z) 0 0 - ((M2 z * N1 z) 0 0 + (M2 z * N1 z) 1 1) / (2 : ℂ) := by
      ext z
      simp [xiPerp3, traceless2, M2, N1]
    rw [h_eq]
    exact (hProd 0 0).sub h_tr
  · have h_eq : (fun z => xiPerp3 z 0 1) = fun z => (M2 z * N1 z) 0 1 := by
      ext z
      simp [xiPerp3, traceless2, M2, N1]
    rw [h_eq]
    exact hProd 0 1
  · have h_eq : (fun z => xiPerp3 z 1 0) = fun z => (M2 z * N1 z) 1 0 := by
      ext z
      simp [xiPerp3, traceless2, M2, N1]
    rw [h_eq]
    exact hProd 1 0
  · have h_eq : (fun z => xiPerp3 z 1 1) =
        fun z => (M2 z * N1 z) 1 1 - ((M2 z * N1 z) 0 0 + (M2 z * N1 z) 1 1) / (2 : ℂ) := by
      ext z
      simp [xiPerp3, traceless2, M2, N1]
    rw [h_eq]
    exact (hProd 1 1).sub h_tr

lemma continuous_xiPerp3 : Continuous xiPerp3 :=
  continuous_pi fun a => continuous_pi fun b => (differentiable_xiPerp3_entry a b).continuous

def regLocus3 (Ω : Set (Fin 3 → ℂ)) : Set (Fin 3 → Fin 4 → ℂ) :=
  { z ∈ invariantMap3 ⁻¹' Ω | xiPerp3 z ≠ 0 }

lemma isOpen_regLocus3 {Ω : Set (Fin 3 → ℂ)} (hΩ_open : IsOpen Ω) :
    IsOpen (regLocus3 Ω) :=
  (hΩ_open.preimage continuous_invariantMap3).inter (isOpen_ne.preimage continuous_xiPerp3)

lemma sectionMap3_mem_regLocus3 {Ω : Set (Fin 3 → ℂ)}
    (hΩ_cut : Ω ⊆ invariantCutDomain3) {w : Fin 3 → ℂ} (hw : w ∈ Ω) :
    sectionMap3 w ∈ regLocus3 Ω := by
  have hw_cut : w ∈ invariantCutDomain3 := hΩ_cut hw
  refine ⟨by change invariantMap3 (sectionMap3 w) ∈ Ω; rwa [invariantMap3_sectionMap3 hw_cut], ?_⟩
  intro h0
  have h10 := congrFun (congrFun h0 1) 0
  have hα_ne : sectionAlpha3 w ≠ 0 := cutSqrt_ne_zero (hw_cut 0)
  have h_calc : xiPerp3 (sectionMap3 w) 1 0 = sectionAlpha3 w := by
    dsimp [xiPerp3]
    rw [sectionMap3_diff01, sectionMap3_diff12, vec_to_spinor_sectionDiff1,
      vec_to_spinor_sectionDiff2Param_one]
    have h_inv1 : sl2cInvMat (sectionAlpha3 w • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        sectionAlpha3 w • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sl2cInvMat]
    rw [h_inv1, Matrix.mul_smul, Matrix.mul_one, traceless2_smul]
    simp [traceless2]
  rw [h_calc] at h10
  exact hα_ne h10

private def conjMatP (k : Fin 3) : SL2C :=
  match k with
  | 0 => 1
  | 1 => ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
  | 2 => ⟨!![0, -1; 1, 1], by rw [Matrix.det_fin_two]; norm_num⟩

lemma exists_local_section_at_regLocus3 {Ω : Set (Fin 3 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_cut : Ω ⊆ invariantCutDomain3)
    {z₀ : Fin 3 → Fin 4 → ℂ} (hz₀ : z₀ ∈ regLocus3 Ω) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball z₀ δ ⊆ regLocus3 Ω ∧
      ∃ g_loc : (Fin 3 → Fin 4 → ℂ) → SL2C × SL2C,
        (∀ a b : Fin 2, DifferentiableOn ℂ
          (fun z => ((g_loc z).1 : Matrix (Fin 2) (Fin 2) ℂ) a b) (Metric.ball z₀ δ)) ∧
        (∀ a b : Fin 2, DifferentiableOn ℂ
          (fun z => ((g_loc z).2 : Matrix (Fin 2) (Fin 2) ℂ) a b) (Metric.ball z₀ δ)) ∧
        ∀ z ∈ Metric.ball z₀ δ,
          spinorPhi (g_loc z) • (sectionMap3 (invariantMap3 z) 0 -
            sectionMap3 (invariantMap3 z) 1) = z 0 - z 1 ∧
          spinorPhi (g_loc z) • (sectionMap3 (invariantMap3 z) 1 -
            sectionMap3 (invariantMap3 z) 2) = z 1 - z 2 := by
  classical
  let U := invariantMap3 ⁻¹' Ω
  have hU_open : IsOpen U := hΩ_open.preimage continuous_invariantMap3
  let α_fn : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => sectionAlpha3 (invariantMap3 z)
  let β_fn : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => sectionBeta3 (invariantMap3 z)
  let Δ_fn : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => sectionDelta3 (invariantMap3 z)
  have hα_diff : DifferentiableOn ℂ α_fn U := fun z hz =>
    ((differentiableAt_sectionAlpha3 (hΩ_cut hz 0)).comp z
      (differentiable_invariantMap3 z)).differentiableWithinAt
  have hα_ne : ∀ z ∈ U, α_fn z ≠ 0 := fun z hz => cutSqrt_ne_zero (hΩ_cut hz 0)
  have hα_sq : ∀ z ∈ U, α_fn z ^ 2 = (invariantMap3 z) 0 := fun z hz => cutSqrt_sq (hΩ_cut hz 0)
  let M₁_fn : (Fin 3 → Fin 4 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun z => (α_fn z)⁻¹ • vec_to_spinor (z 0 - z 1)
  have hM₁_det : ∀ z ∈ U, (M₁_fn z).det = 1 := by
    intro z hz
    dsimp [M₁_fn]
    rw [Matrix.det_smul, Fintype.card_fin, vec_to_spinor_det]
    have hW0 : ((z 0 - z 1) 0) ^ 2 - ((z 0 - z 1) 1) ^ 2 - ((z 0 - z 1) 2) ^ 2 -
        ((z 0 - z 1) 3) ^ 2 = (invariantMap3 z) 0 := by
      rw [invariantMap3_apply_zero, complexMinkowskiSq_explicit]
    rw [hW0, ← hα_sq z hz, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (hα_ne z hz))
  have hM₁_diff : ∀ a b : Fin 2, DifferentiableOn ℂ (fun z => M₁_fn z a b) U := by
    intro a b
    have hα_inv : DifferentiableOn ℂ (fun z => (α_fn z)⁻¹) U := fun z hz =>
      ((hα_diff z hz).differentiableAt (hU_open.mem_nhds hz)).inv
        (hα_ne z hz) |>.differentiableWithinAt
    exact hα_inv.mul (differentiable_vec_to_spinor_diff 0 1 a b).differentiableOn
  let Y₀_fn : (Fin 3 → Fin 4 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun z => (α_fn z)⁻¹ • xiPerp3 z
  have hY₀_ne0 : Y₀_fn z₀ ≠ 0 := by
    intro h0
    have hxi0 : xiPerp3 z₀ = 0 := by
      calc xiPerp3 z₀ = α_fn z₀ • Y₀_fn z₀ := by
            dsimp [Y₀_fn]
            rw [smul_smul, mul_inv_cancel₀ (hα_ne z₀ hz₀.1), one_smul]
        _ = α_fn z₀ • 0 := by rw [h0]
        _ = 0 := smul_zero _
    exact hz₀.2 hxi0
  have hY₀_diff : ∀ a b : Fin 2, DifferentiableOn ℂ (fun z => Y₀_fn z a b) U := by
    intro a b
    have hα_inv : DifferentiableOn ℂ (fun z => (α_fn z)⁻¹) U := fun z hz =>
      ((hα_diff z hz).differentiableAt (hU_open.mem_nhds hz)).inv
        (hα_ne z hz) |>.differentiableWithinAt
    exact hα_inv.mul (differentiable_xiPerp3_entry a b).differentiableOn
  have hY₀_tr : ∀ z, Y₀_fn z 0 0 + Y₀_fn z 1 1 = 0 := by
    intro z
    simp [Y₀_fn, xiPerp3, traceless2]
    ring
  have hK_eq : ∀ z ∈ U,
      vec_to_spinor (z 1 - z 2) * sl2cInvMat (M₁_fn z) =
        β_fn z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Y₀_fn z := by
    intro z hz
    let K := vec_to_spinor (z 1 - z 2) * sl2cInvMat (M₁_fn z)
    have hK_inv_M1 : sl2cInvMat (M₁_fn z) =
        (α_fn z)⁻¹ • sl2cInvMat (vec_to_spinor (z 0 - z 1)) := by
      dsimp [M₁_fn]
      rw [sl2cInvMat_smul]
    have hK_Y0 : traceless2 K = Y₀_fn z := by
      dsimp [K, Y₀_fn, xiPerp3]
      rw [hK_inv_M1, Matrix.mul_smul, traceless2_smul]
    have hK_det : K.det = (invariantMap3 z) 1 := by
      dsimp [K]
      rw [Matrix.det_mul]
      have h_det_inv : (sl2cInvMat (M₁_fn z)).det = 1 := by
        have h_mul := sl2cInvMat_mul_mat2 (M₁_fn z)
        rw [hM₁_det z hz, one_smul] at h_mul
        have hd := congrArg Matrix.det h_mul
        rw [Matrix.det_mul, hM₁_det z hz, mul_one, Matrix.det_one] at hd
        exact hd
      rw [h_det_inv, mul_one, vec_to_spinor_det, invariantMap3_apply_one,
        complexMinkowskiSq_explicit]
    have hK_plus_det : (K + α_fn z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        (invariantMap3 z) 2 := by
      have h_eq : K + α_fn z • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          vec_to_spinor (z 0 - z 2) * sl2cInvMat (M₁_fn z) := by
        have h_diff : z 0 - z 2 = (z 1 - z 2) + (z 0 - z 1) := by
          ext μ
          simp
        have h_m1 : α_fn z • M₁_fn z = vec_to_spinor (z 0 - z 1) := by
          dsimp [M₁_fn]
          rw [smul_smul, mul_inv_cancel₀ (hα_ne z hz), one_smul]
        rw [h_diff, vec_to_spinor_add, Matrix.add_mul, ← h_m1, Matrix.smul_mul,
          mat2_mul_sl2cInvMat, hM₁_det z hz, one_smul]
      rw [h_eq, Matrix.det_mul]
      have h_det_inv : (sl2cInvMat (M₁_fn z)).det = 1 := by
        have h_mul := sl2cInvMat_mul_mat2 (M₁_fn z)
        rw [hM₁_det z hz, one_smul] at h_mul
        have hd := congrArg Matrix.det h_mul
        rw [Matrix.det_mul, hM₁_det z hz, mul_one, Matrix.det_one] at hd
        exact hd
      rw [h_det_inv, mul_one, vec_to_spinor_det, invariantMap3_apply_two,
        complexMinkowskiSq_explicit]
    have hK_det_exp : (K + α_fn z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
        K.det + α_fn z * (K 0 0 + K 1 1) + α_fn z ^ 2 := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp
      ring
    have hK_tr : (K 0 0 + K 1 1) / 2 = β_fn z := by
      rw [hK_det_exp, hK_det, hα_sq z hz] at hK_plus_det
      dsimp [β_fn, sectionBeta3]
      have h2α : 2 * α_fn z ≠ 0 := mul_ne_zero (by norm_num) (hα_ne z hz)
      have h_id : 2 * α_fn z * ((K 0 0 + K 1 1) / 2) =
          (invariantMap3 z) 2 - (invariantMap3 z) 0 - (invariantMap3 z) 1 := by
        linear_combination hK_plus_det
      change _ = ((invariantMap3 z) 2 - (invariantMap3 z) 0 - (invariantMap3 z) 1) / (2 * α_fn z)
      rw [← h_id]
      field_simp [h2α, hα_ne z hz]
    rw [← hK_Y0, ← hK_tr]
    dsimp [traceless2]
    abel
  have hY₀_det : ∀ z ∈ U, (Y₀_fn z).det = -Δ_fn z := by
    intro z hz
    let K := vec_to_spinor (z 1 - z 2) * sl2cInvMat (M₁_fn z)
    have hK_det : K.det = (invariantMap3 z) 1 := by
      dsimp [K]
      rw [Matrix.det_mul]
      have h_det_inv : (sl2cInvMat (M₁_fn z)).det = 1 := by
        have h_mul := sl2cInvMat_mul_mat2 (M₁_fn z)
        rw [hM₁_det z hz, one_smul] at h_mul
        have hd := congrArg Matrix.det h_mul
        rw [Matrix.det_mul, hM₁_det z hz, mul_one, Matrix.det_one] at hd
        exact hd
      rw [h_det_inv, mul_one, vec_to_spinor_det, invariantMap3_apply_one,
        complexMinkowskiSq_explicit]
    have h_rel : K = β_fn z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Y₀_fn z := hK_eq z hz
    have h_tr_Y : Y₀_fn z 0 0 + Y₀_fn z 1 1 = 0 := hY₀_tr z
    have hd1 : K.det = β_fn z ^ 2 + β_fn z * (Y₀_fn z 0 0 + Y₀_fn z 1 1) + (Y₀_fn z).det := by
      rw [h_rel, Matrix.det_fin_two, Matrix.det_fin_two]
      simp
      ring
    rw [h_tr_Y, mul_zero, add_zero, hK_det] at hd1
    dsimp [Δ_fn, sectionDelta3, β_fn]
    linear_combination -hd1
  have h_exists_k : ∃ k : Fin 3,
      ((conjMatP k).1 * Y₀_fn z₀ * ((conjMatP k)⁻¹).1) 1 0 ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have h10 : Y₀_fn z₀ 1 0 = 0 := by simpa [conjMatP] using h_all 0
    have h01 : Y₀_fn z₀ 0 1 = 0 := by
      have h1 := h_all 1
      have h_inv1 : ((conjMatP 1)⁻¹).1 = sl2cInvMat (conjMatP 1).1 := sl2c_inv_coe (conjMatP 1)
      rw [h_inv1] at h1
      simp only [conjMatP, sl2cInvMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h1
      linear_combination -h1
    have h00 : Y₀_fn z₀ 0 0 = 0 := by
      have h2 := h_all 2
      have h_inv2 : ((conjMatP 2)⁻¹).1 = sl2cInvMat (conjMatP 2).1 := sl2c_inv_coe (conjMatP 2)
      rw [h_inv2] at h2
      have h_tr := hY₀_tr z₀
      simp only [conjMatP, sl2cInvMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h2
      linear_combination (h2 - h10 + h01 + h_tr) / 2
    have h11 : Y₀_fn z₀ 1 1 = 0 := by
      have h_tr := hY₀_tr z₀
      rw [h00, zero_add] at h_tr
      exact h_tr
    apply hY₀_ne0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  obtain ⟨k, hk_ne⟩ := h_exists_k
  let P : SL2C := conjMatP k
  let YP_fn : (Fin 3 → Fin 4 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun z => P.1 * Y₀_fn z * (P⁻¹).1
  let ζ_fn : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z => YP_fn z 1 0
  have hYP_diff : ∀ a b : Fin 2, DifferentiableOn ℂ (fun z => YP_fn z a b) U := by
    intro a b
    have h_eq : (fun z => YP_fn z a b) = fun z =>
        ∑ m : Fin 2, ∑ l : Fin 2, P.1 a l * Y₀_fn z l m * (P⁻¹).1 m b := by
      ext z
      dsimp [YP_fn]
      simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [h_eq]
    refine DifferentiableOn.fun_sum fun m _ => DifferentiableOn.fun_sum fun l _ => ?_
    exact ((differentiableOn_const _).mul (hY₀_diff l m)).mul (differentiableOn_const _)
  have hζ_cont : ContinuousWithinAt (fun z => ζ_fn z / ζ_fn z₀) (regLocus3 Ω) z₀ := by
    have h_diff_at : DifferentiableAt ℂ ζ_fn z₀ :=
      (hYP_diff 1 0 z₀ hz₀.1).differentiableAt (hU_open.mem_nhds hz₀.1)
    simp_rw [div_eq_mul_inv]
    exact (h_diff_at.mul_const (ζ_fn z₀)⁻¹).continuousAt.continuousWithinAt
  have h_ball_pre : (fun z => ζ_fn z / ζ_fn z₀) ⁻¹' Metric.ball (1 : ℂ) 1 ∈
      𝓝[regLocus3 Ω] z₀ := by
    have h_at1 : ζ_fn z₀ / ζ_fn z₀ = 1 := div_self hk_ne
    have h_nhds : Metric.ball (1 : ℂ) 1 ∈ 𝓝 (ζ_fn z₀ / ζ_fn z₀) := by
      rw [h_at1]
      exact Metric.ball_mem_nhds 1 zero_lt_one
    exact hζ_cont.preimage_mem_nhdsWithin h_nhds
  rcases Metric.mem_nhdsWithin_iff.mp h_ball_pre with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
  rcases Metric.isOpen_iff.mp (isOpen_regLocus3 hΩ_open) z₀ hz₀ with ⟨δ₂, hδ₂_pos, hδ₂_sub⟩
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hB_sub_reg : Metric.ball z₀ δ ⊆ regLocus3 Ω :=
    (Metric.ball_subset_ball (min_le_right δ₁ δ₂)).trans hδ₂_sub
  have hB_sub_U : Metric.ball z₀ δ ⊆ U := fun _ hz => (hB_sub_reg hz).1
  have hB_slit : ∀ z ∈ Metric.ball z₀ δ, ζ_fn z / ζ_fn z₀ ∈ Complex.slitPlane := by
    intro z hz
    obtain ⟨w, hw_eq⟩ : ∃ w : ℂ, w = ζ_fn z / ζ_fn z₀ := ⟨_, rfl⟩
    have h1 := hδ₁_sub ⟨Metric.ball_subset_ball (min_le_left δ₁ δ₂) hz, hB_sub_reg hz⟩
    have h_norm : ‖w - 1‖ < 1 := by
      rw [hw_eq]
      simpa [Metric.mem_ball, dist_eq_norm] using h1
    have h_re : 0 < w.re := by
      have h1' : |w.re - 1| ≤ ‖w - 1‖ := by
        simpa using Complex.abs_re_le_norm (w - 1)
      linarith [(abs_lt.mp (lt_of_le_of_lt h1' h_norm)).1]
    rw [← hw_eq]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl h_re)
  have hζ_ne : ∀ z ∈ Metric.ball z₀ δ, ζ_fn z ≠ 0 := by
    intro z hz h0
    have h_mem := hB_slit z hz
    rw [h0, zero_div] at h_mem
    exact Complex.zero_notMem_slitPlane h_mem
  obtain ⟨s₀, hs₀_sq, hs₀_ne⟩ := Geometry.complex_exists_sq_of_ne_zero hk_ne
  let s_fn : (Fin 3 → Fin 4 → ℂ) → ℂ :=
    fun z => s₀ * Complex.exp (Complex.log (ζ_fn z / ζ_fn z₀) / 2)
  have hs_diff : DifferentiableOn ℂ s_fn (Metric.ball z₀ δ) := by
    have h_eq : s_fn =
        fun z => s₀ * Complex.exp (Complex.log (ζ_fn z * (ζ_fn z₀)⁻¹) * (2 : ℂ)⁻¹) := by
      ext z
      simp [s_fn, div_eq_mul_inv]
    rw [h_eq]
    intro z hz
    have hζ_at : DifferentiableAt ℂ ζ_fn z :=
      (hYP_diff 1 0 z (hB_sub_U hz)).differentiableAt (hU_open.mem_nhds (hB_sub_U hz))
    have h_div_at : DifferentiableAt ℂ (fun w => ζ_fn w * (ζ_fn z₀)⁻¹) z :=
      hζ_at.mul_const (ζ_fn z₀)⁻¹
    have h_log_at : DifferentiableAt ℂ Complex.log (ζ_fn z * (ζ_fn z₀)⁻¹) := by
      rw [← div_eq_mul_inv]
      exact Complex.differentiableAt_log (hB_slit z hz)
    have h_res_at :=
      (((h_log_at.comp z h_div_at).mul_const (2 : ℂ)⁻¹).cexp.const_mul s₀)
    exact h_res_at.differentiableWithinAt
  have hs_ne : ∀ z ∈ Metric.ball z₀ δ, s_fn z ≠ 0 := fun z _ =>
    mul_ne_zero hs₀_ne (Complex.exp_ne_zero _)
  have hs_sq : ∀ z ∈ Metric.ball z₀ δ, s_fn z ^ 2 = ζ_fn z := by
    intro z hz
    dsimp [s_fn]
    have h_div_ne : ζ_fn z / ζ_fn z₀ ≠ 0 := div_ne_zero (hζ_ne z hz) hk_ne
    calc (s₀ * Complex.exp (Complex.log (ζ_fn z / ζ_fn z₀) / 2)) ^ 2
        = s₀ ^ 2 * Complex.exp (2 * (Complex.log (ζ_fn z / ζ_fn z₀) / 2)) := by
          rw [mul_pow, ← Complex.exp_nat_mul]
          norm_num
      _ = ζ_fn z₀ * Complex.exp (Complex.log (ζ_fn z / ζ_fn z₀)) := by
          rw [hs₀_sq]
          change ζ_fn z₀ * _ = _
          ring_nf
      _ = ζ_fn z₀ * (ζ_fn z / ζ_fn z₀) := by rw [Complex.exp_log h_div_ne]
      _ = ζ_fn z := mul_div_cancel₀ _ hk_ne
  let A_base_mat : (Fin 3 → Fin 4 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun z => !![(s_fn z)⁻¹, YP_fn z 0 0 * (s_fn z)⁻¹; 0, s_fn z]
  have hA_base_det : ∀ z ∈ Metric.ball z₀ δ, (A_base_mat z).det = 1 := by
    intro z hz
    dsimp [A_base_mat]
    rw [Matrix.det_fin_two]
    simp [inv_mul_cancel₀ (hs_ne z hz)]
  let A_fn : (Fin 3 → Fin 4 → ℂ) → SL2C := fun z =>
    if hz : z ∈ Metric.ball z₀ δ then P⁻¹ * ⟨A_base_mat z, hA_base_det z hz⟩ else 1
  let M₁_sl : (Fin 3 → Fin 4 → ℂ) → SL2C := fun z =>
    if hz : z ∈ Metric.ball z₀ δ then ⟨M₁_fn z, hM₁_det z (hB_sub_U hz)⟩ else 1
  let B_fn : (Fin 3 → Fin 4 → ℂ) → SL2C := fun z => sl2cTranspose ((A_fn z)⁻¹ * M₁_sl z)
  let g_loc : (Fin 3 → Fin 4 → ℂ) → SL2C × SL2C := fun z => (A_fn z, B_fn z)
  have hA_base_diff : ∀ a b : Fin 2, DifferentiableOn ℂ (fun z => A_base_mat z a b)
      (Metric.ball z₀ δ) := by
    intro a b
    have hs_inv : DifferentiableOn ℂ (fun z => (s_fn z)⁻¹) (Metric.ball z₀ δ) := fun z hz =>
      ((hs_diff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).inv
        (hs_ne z hz) |>.differentiableWithinAt
    rcases m6_fin2_cases a with rfl | rfl <;> rcases m6_fin2_cases b with rfl | rfl
    · exact hs_inv
    · exact ((hYP_diff 0 0).mono hB_sub_U).mul hs_inv
    · exact differentiableOn_const 0
    · exact hs_diff
  have hA_diff : ∀ a b : Fin 2, DifferentiableOn ℂ
      (fun z => ((g_loc z).1 : Matrix (Fin 2) (Fin 2) ℂ) a b) (Metric.ball z₀ δ) := by
    intro a b
    have h_eq : Set.EqOn (fun z => ((g_loc z).1 : Matrix (Fin 2) (Fin 2) ℂ) a b)
        (fun z => (P⁻¹).1 a 0 * A_base_mat z 0 b + (P⁻¹).1 a 1 * A_base_mat z 1 b)
        (Metric.ball z₀ δ) := by
      intro z hz
      let A_base : SL2C := ⟨A_base_mat z, hA_base_det z hz⟩
      have hA : A_fn z = P⁻¹ * A_base := by
        dsimp [A_fn]; exact dite_eq_left hz
      change (A_fn z).1 a b = _
      rw [hA, Matrix.SpecialLinearGroup.coe_mul]
      simp [A_base, Matrix.mul_apply, Fin.sum_univ_two]
    exact (((differentiableOn_const _).mul (hA_base_diff 0 b)).add
      ((differentiableOn_const _).mul (hA_base_diff 1 b))).congr h_eq
  have hB_diff : ∀ a b : Fin 2, DifferentiableOn ℂ
      (fun z => ((g_loc z).2 : Matrix (Fin 2) (Fin 2) ℂ) a b) (Metric.ball z₀ δ) := by
    intro a b
    have hA_inv_diff : ∀ c d : Fin 2, DifferentiableOn ℂ
        (fun z => (((A_fn z)⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) c d) (Metric.ball z₀ δ) := by
      intro c d
      have h_eq : Set.EqOn (fun z => (((A_fn z)⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) c d)
          (fun z => sl2cInvMat (A_fn z).1 c d) (Metric.ball z₀ δ) := fun z _ => by
        change ((A_fn z)⁻¹).1 c d = _
        rw [sl2c_inv_coe]
      refine DifferentiableOn.congr ?_ h_eq
      fin_cases c <;> fin_cases d
      · exact hA_diff 1 1
      · exact (hA_diff 0 1).neg
      · exact (hA_diff 1 0).neg
      · exact hA_diff 0 0
    have h_eqB : Set.EqOn (fun z => ((g_loc z).2 : Matrix (Fin 2) (Fin 2) ℂ) a b)
        (fun z => (((A_fn z)⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) b 0 * M₁_fn z 0 a +
          (((A_fn z)⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) b 1 * M₁_fn z 1 a)
        (Metric.ball z₀ δ) := by
      intro z hz
      change (B_fn z).1 a b = _
      dsimp [B_fn, sl2cTranspose]
      change (((A_fn z)⁻¹ * M₁_sl z).1ᵀ) a b = _
      let M1 : SL2C := ⟨M₁_fn z, hM₁_det z (hB_sub_U hz)⟩
      have hM1 : M₁_sl z = M1 := by
        dsimp [M₁_sl]; exact dite_eq_left hz
      rw [Matrix.transpose_apply, hM1, Matrix.SpecialLinearGroup.coe_mul]
      simp [M1, Matrix.mul_apply, Fin.sum_univ_two]
    exact (((hA_inv_diff b 0).mul ((hM₁_diff 0 a).mono hB_sub_U)).add
      ((hA_inv_diff b 1).mul ((hM₁_diff 1 a).mono hB_sub_U))).congr h_eqB
  refine ⟨δ, hδ_pos, hB_sub_reg, g_loc, hA_diff, hB_diff, fun z hz => ?_⟩
  have hzU : z ∈ U := hB_sub_U hz
  have hB_t : (B_fn z).1ᵀ = ((A_fn z)⁻¹).1 * M₁_fn z := by
    dsimp [B_fn, sl2cTranspose]
    change (((A_fn z)⁻¹ * M₁_sl z).1ᵀ)ᵀ = _
    let M1 : SL2C := ⟨M₁_fn z, hM₁_det z hzU⟩
    have hM1 : M₁_sl z = M1 := by
      dsimp [M₁_sl]; exact dite_eq_left hz
    rw [Matrix.transpose_transpose, hM1, Matrix.SpecialLinearGroup.coe_mul]
    rfl
  have hA_inv_mul : (A_fn z).1 * ((A_fn z)⁻¹).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have h01 : spinorPhi (g_loc z) • (sectionMap3 (invariantMap3 z) 0 -
      sectionMap3 (invariantMap3 z) 1) = z 0 - z 1 := by
    rw [spinorPhi_smul_vec_iff, sectionMap3_diff01, vec_to_spinor_sectionDiff1]
    change (A_fn z).1 * (α_fn z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (B_fn z).1ᵀ =
      vec_to_spinor (z 0 - z 1)
    rw [hB_t, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Matrix.mul_assoc, hA_inv_mul,
      Matrix.one_mul]
    dsimp [M₁_fn]
    rw [smul_smul, mul_inv_cancel₀ (hα_ne z hzU), one_smul]
  have h_conj_YP : A_base_mat z * !![0, Δ_fn z; 1, 0] = YP_fn z * A_base_mat z := by
    have h_inv_P_coe : (P⁻¹).1 = sl2cInvMat P.1 := sl2c_inv_coe P
    have hYP_tr : YP_fn z 1 1 = -YP_fn z 0 0 := by
      have h_tr0 : YP_fn z 0 0 + YP_fn z 1 1 = 0 := by
        have h_trace_eq : ∀ Q R : Matrix (Fin 2) (Fin 2) ℂ,
            (Q * R) 0 0 + (Q * R) 1 1 = (R * Q) 0 0 + (R * Q) 1 1 := fun Q R => by
          simp only [Matrix.mul_apply, Fin.sum_univ_two]
          ring
        have h_inv_P : sl2cInvMat P.1 * P.1 = 1 := by
          rw [sl2cInvMat_mul_mat2, P.2, one_smul]
        have h_yp_eq : YP_fn z = (P.1 * Y₀_fn z) * sl2cInvMat P.1 := by
          change P.1 * Y₀_fn z * (P⁻¹).1 = _
          rw [h_inv_P_coe]
        rw [h_yp_eq, h_trace_eq (P.1 * Y₀_fn z) (sl2cInvMat P.1),
          ← Matrix.mul_assoc (sl2cInvMat P.1) P.1 (Y₀_fn z), h_inv_P, Matrix.one_mul]
        exact hY₀_tr z
      linear_combination h_tr0
    have hYP_det : YP_fn z 0 0 ^ 2 + YP_fn z 0 1 * YP_fn z 1 0 = Δ_fn z := by
      have hd_YP : (YP_fn z).det = -Δ_fn z := by
        have h_det_inv_P : (sl2cInvMat P.1).det = 1 := by
          have hm := sl2cInvMat_mul_mat2 P.1
          rw [P.2, one_smul] at hm
          have hd := congrArg Matrix.det hm
          rw [Matrix.det_mul, P.2, mul_one, Matrix.det_one] at hd
          exact hd
        have h_yp_eq : YP_fn z = P.1 * Y₀_fn z * sl2cInvMat P.1 := by
          change P.1 * Y₀_fn z * (P⁻¹).1 = _
          rw [h_inv_P_coe]
        rw [h_yp_eq, Matrix.det_mul, Matrix.det_mul, P.2, h_det_inv_P, one_mul, mul_one]
        exact hY₀_det z hzU
      rw [Matrix.det_fin_two, hYP_tr] at hd_YP
      linear_combination -hd_YP
    have hs_eq : YP_fn z 1 0 = s_fn z ^ 2 := (hs_sq z hz).symm
    ext i j
    have hne := hs_ne z hz
    fin_cases i <;> fin_cases j
    · simp [A_base_mat, Matrix.mul_apply, Fin.sum_univ_two]
    · suffices (s_fn z)⁻¹ * Δ_fn z =
          YP_fn z 0 0 * (YP_fn z 0 0 * (s_fn z)⁻¹) + YP_fn z 0 1 * s_fn z by
        simpa [A_base_mat, Matrix.mul_apply, Fin.sum_univ_two] using this
      rw [← hYP_det, hs_eq]
      field_simp [hne]
    · suffices s_fn z = YP_fn z 1 0 * (s_fn z)⁻¹ by
        simpa [A_base_mat, Matrix.mul_apply, Fin.sum_univ_two] using this
      rw [hs_eq]
      field_simp [hne]
    · suffices 0 = YP_fn z 1 0 * (YP_fn z 0 0 * (s_fn z)⁻¹) + YP_fn z 1 1 * s_fn z by
        simpa [A_base_mat, Matrix.mul_apply, Fin.sum_univ_two] using this
      rw [hYP_tr, hs_eq]
      field_simp [hne]
      ring
  have h_conj_Y₀ : (A_fn z).1 * !![0, Δ_fn z; 1, 0] * ((A_fn z)⁻¹).1 = Y₀_fn z := by
    let A_base : SL2C := ⟨A_base_mat z, hA_base_det z hz⟩
    have hA_val : (A_fn z).1 = (P⁻¹).1 * A_base_mat z := by
      have h1 : A_fn z = P⁻¹ * A_base := by
        dsimp [A_fn]
        exact dite_eq_left hz
      rw [h1, Matrix.SpecialLinearGroup.coe_mul]
    have hA_inv_val : ((A_fn z)⁻¹).1 = sl2cInvMat (A_base_mat z) * P.1 := by
      have h1 : A_fn z = P⁻¹ * A_base := by
        dsimp [A_fn]
        exact dite_eq_left hz
      have h2 : (A_fn z)⁻¹ = A_base⁻¹ * P := by
        rw [h1, _root_.mul_inv_rev, inv_inv]
      rw [h2, Matrix.SpecialLinearGroup.coe_mul, sl2c_inv_coe]
    have hP_inv_P : (P⁻¹).1 * P.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hAb_inv : A_base_mat z * sl2cInvMat (A_base_mat z) = 1 := by
      rw [mat2_mul_sl2cInvMat, hA_base_det z hz, one_smul]
    calc (A_fn z).1 * !![0, Δ_fn z; 1, 0] * ((A_fn z)⁻¹).1
        = ((P⁻¹).1 * (A_base_mat z * !![0, Δ_fn z; 1, 0])) *
            (sl2cInvMat (A_base_mat z) * P.1) := by
          rw [hA_val, hA_inv_val]
          simp only [Matrix.mul_assoc]
      _ = ((P⁻¹).1 * (YP_fn z * A_base_mat z)) * (sl2cInvMat (A_base_mat z) * P.1) := by
          rw [h_conj_YP]
      _ = (P⁻¹).1 * (YP_fn z * (A_base_mat z * sl2cInvMat (A_base_mat z))) * P.1 := by
          simp only [Matrix.mul_assoc]
      _ = (P⁻¹).1 * ((P.1 * Y₀_fn z * (P⁻¹).1) * 1) * P.1 := by rw [hAb_inv]
      _ = ((P⁻¹).1 * P.1) * Y₀_fn z * ((P⁻¹).1 * P.1) := by
          rw [Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = Y₀_fn z := by rw [hP_inv_P, Matrix.one_mul, Matrix.mul_one]
  have h12 : spinorPhi (g_loc z) • (sectionMap3 (invariantMap3 z) 1 -
      sectionMap3 (invariantMap3 z) 2) = z 1 - z 2 := by
    rw [spinorPhi_smul_vec_iff, sectionMap3_diff12, vec_to_spinor_sectionDiff2Param_one]
    change (A_fn z).1 * !![β_fn z, Δ_fn z; 1, β_fn z] * (B_fn z).1ᵀ = vec_to_spinor (z 1 - z 2)
    have h_split : !![β_fn z, Δ_fn z; 1, β_fn z] =
        β_fn z • (1 : Matrix (Fin 2) (Fin 2) ℂ) + !![0, Δ_fn z; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have h_mul1 : β_fn z • M₁_fn z = (β_fn z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * M₁_fn z := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [hB_t, h_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, ← Matrix.mul_assoc (A_fn z).1, hA_inv_mul, Matrix.one_mul,
      ← Matrix.mul_assoc ((A_fn z).1 * !![0, Δ_fn z; 1, 0]), h_conj_Y₀,
      h_mul1, ← Matrix.add_mul, ← hK_eq z hzU, Matrix.mul_assoc, sl2cInvMat_mul_mat2,
      hM₁_det z hzU, one_smul, Matrix.mul_one]
  exact ⟨h01, h12⟩

private lemma xiPerp3_add_smul (z w : Fin 3 → Fin 4 → ℂ) (u : ℂ) :
    xiPerp3 (z + u • w) = xiPerp3 z +
      u • traceless2 (vec_to_spinor (z 1 - z 2) * sl2cInvMat (vec_to_spinor (w 0 - w 1)) +
        vec_to_spinor (w 1 - w 2) * sl2cInvMat (vec_to_spinor (z 0 - z 1))) +
      u ^ 2 • traceless2
        (vec_to_spinor (w 1 - w 2) * sl2cInvMat (vec_to_spinor (w 0 - w 1))) := by
  have h12 : z 1 + u • w 1 - (z 2 + u • w 2) = (z 1 - z 2) + u • (w 1 - w 2) := by
    ext μ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h01 : z 0 + u • w 0 - (z 1 + u • w 1) = (z 0 - z 1) + u • (w 0 - w 1) := by
    ext μ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  dsimp [xiPerp3]
  rw [h12, h01, vec_to_spinor_add, vec_to_spinor_add, vec_to_spinor_smul, vec_to_spinor_smul,
    sl2cInvMat_add, sl2cInvMat_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    traceless2_add, traceless2_add, traceless2_add, traceless2_smul, traceless2_smul,
    traceless2_smul, ← pow_two]
  rw [add_assoc, ← add_assoc (u • traceless2 _), ← smul_add, ← traceless2_add, ← add_assoc]

private def segPath (s t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then ((2 * t : ℝ) : ℂ) * (1 / 2 + (s : ℂ) * Complex.I)
  else ((2 - 2 * t : ℝ) : ℂ) * (1 / 2 + (s : ℂ) * Complex.I) + ((2 * t - 1 : ℝ) : ℂ)

private lemma continuous_segPath (s : ℝ) : Continuous (segPath s) := by
  have hp1 : Continuous fun t : ℝ => ((2 * t : ℝ) : ℂ) * (1 / 2 + (s : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hp2 : Continuous fun t : ℝ =>
      ((2 - 2 * t : ℝ) : ℂ) * (1 / 2 + (s : ℂ) * Complex.I) + ((2 * t - 1 : ℝ) : ℂ) :=
    ((Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_const.mul continuous_id))).mul continuous_const).add
      (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).sub continuous_const))
  refine Continuous.if_le hp1 hp2 continuous_id continuous_const fun t ht => ?_
  have ht' : t = 1 / 2 := ht
  subst ht'
  norm_num

private lemma segPath_zero (s : ℝ) : segPath s 0 = 0 := by
  dsimp [segPath]
  rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

private lemma segPath_one (s : ℝ) : segPath s 1 = 1 := by
  dsimp [segPath]
  rw [ite_eq_right (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
  norm_num

private def tOp3 (z : Fin 3 → Fin 4 → ℂ) (v : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  traceless2 (vec_to_spinor v * sl2cInvMat (vec_to_spinor (z 0 - z 1)))

private lemma continuous_tOp3 (v : Fin 4 → ℂ) : Continuous (fun z => tOp3 z v) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  let N1 : (Fin 3 → Fin 4 → ℂ) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun z => sl2cInvMat (vec_to_spinor (z 0 - z 1))
  have hN1 : ∀ i j, Continuous (fun z => N1 z i j) := by
    intro i j
    rcases m6_fin2_cases i with rfl | rfl <;> rcases m6_fin2_cases j with rfl | rfl
    · exact (differentiable_vec_to_spinor_diff 0 1 1 1).continuous
    · exact (differentiable_vec_to_spinor_diff 0 1 0 1).neg.continuous
    · exact (differentiable_vec_to_spinor_diff 0 1 1 0).neg.continuous
    · exact (differentiable_vec_to_spinor_diff 0 1 0 0).continuous
  have hProd : ∀ i j, Continuous (fun z => (vec_to_spinor v * N1 z) i j) := by
    intro i j
    have h_eq : (fun z => (vec_to_spinor v * N1 z) i j) =
        fun z => vec_to_spinor v i 0 * N1 z 0 j + vec_to_spinor v i 1 * N1 z 1 j := by
      ext z
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h_eq]
    exact (continuous_const.mul (hN1 0 j)).add (continuous_const.mul (hN1 1 j))
  have h_tr : Continuous (fun z => ((vec_to_spinor v * N1 z) 0 0 +
      (vec_to_spinor v * N1 z) 1 1) / (2 : ℂ)) :=
    ((hProd 0 0).add (hProd 1 1)).div_const (2 : ℂ)
  rcases m6_fin2_cases a with rfl | rfl <;> rcases m6_fin2_cases b with rfl | rfl
  · have h_eq : (fun z => tOp3 z v 0 0) =
        (fun z => (vec_to_spinor v * N1 z) 0 0) -
          (fun z => ((vec_to_spinor v * N1 z) 0 0 + (vec_to_spinor v * N1 z) 1 1) / (2 : ℂ)) :=
      funext fun z => by simp [tOp3, traceless2, N1]
    rw [h_eq]
    exact Continuous.sub (hProd 0 0) h_tr
  · have h_eq : (fun z => tOp3 z v 0 1) = fun z => (vec_to_spinor v * N1 z) 0 1 :=
      funext fun z => by simp [tOp3, traceless2, N1]
    rw [h_eq]
    exact hProd 0 1
  · have h_eq : (fun z => tOp3 z v 1 0) = fun z => (vec_to_spinor v * N1 z) 1 0 :=
      funext fun z => by simp [tOp3, traceless2, N1]
    rw [h_eq]
    exact hProd 1 0
  · have h_eq : (fun z => tOp3 z v 1 1) =
        (fun z => (vec_to_spinor v * N1 z) 1 1) -
          (fun z => ((vec_to_spinor v * N1 z) 0 0 + (vec_to_spinor v * N1 z) 1 1) / (2 : ℂ)) :=
      funext fun z => by simp [tOp3, traceless2, N1]
    rw [h_eq]
    exact Continuous.sub (hProd 1 1) h_tr

private def mat2Vec (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 2 → Fin 2 → ℂ := fun i j => M i j

private lemma mat2Vec_add (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    mat2Vec (A + B) = mat2Vec A + mat2Vec B := rfl

private lemma mat2Vec_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    mat2Vec (c • A) = c • mat2Vec A := rfl

private lemma mat2Vec_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ} : mat2Vec A = 0 ↔ A = 0 :=
  ⟨fun h => Matrix.ext fun i j => congrFun (congrFun h i) j, fun h => by rw [h]; rfl⟩

private lemma continuous_mat2Vec_xiPerp3 :
    Continuous (fun z : Fin 3 → Fin 4 → ℂ => mat2Vec (xiPerp3 z)) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_xiPerp3)

private lemma continuous_mat2Vec_tOp3 (v : Fin 4 → ℂ) :
    Continuous (fun z : Fin 3 → Fin 4 → ℂ => mat2Vec (tOp3 z v)) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_tOp3 v))

private lemma xiPerp3_shift01 (z : Fin 3 → Fin 4 → ℂ) (c : ℂ) (v : Fin 4 → ℂ) :
    xiPerp3 (fun i => if i = 2 then z 2 else z i + c • v) = xiPerp3 z + c • tOp3 z v := by
  have h01 : (fun i : Fin 3 => if i = 2 then z 2 else z i + c • v) 0 -
      (fun i : Fin 3 => if i = 2 then z 2 else z i + c • v) 1 = z 0 - z 1 := by
    ext μ
    simp only [Pi.sub_apply]
    simp
  have h12 : (fun i : Fin 3 => if i = 2 then z 2 else z i + c • v) 1 -
      (fun i : Fin 3 => if i = 2 then z 2 else z i + c • v) 2 = (z 1 - z 2) + c • v := by
    ext μ
    change (if (1 : Fin 3) = 2 then z 2 μ else (z 1 + c • v) μ) -
      (if (2 : Fin 3) = 2 then z 2 μ else (z 2 + c • v) μ) = (z 1 - z 2 + c • v) μ
    simp only [Fin.reduceEq, ↓reduceIte, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change traceless2
      (vec_to_spinor ((fun i : Fin 3 => if i = 2 then z 2 else z i + c • v) 1 -
        (fun i : Fin 3 => if i = 2 then z 2 else z i + c • v) 2) *
        sl2cInvMat (vec_to_spinor ((fun i : Fin 3 => if i = 2 then z 2 else z i + c • v) 0 -
          (fun i : Fin 3 => if i = 2 then z 2 else z i + c • v) 1))) = _
  rw [h01, h12, vec_to_spinor_add, vec_to_spinor_smul, Matrix.add_mul, Matrix.smul_mul,
    traceless2_add, traceless2_smul]
  rfl

private lemma exists_two_transverse_basis (d : Fin 4 → ℂ) (hd : complexMinkowskiSq d ≠ 0) :
    ∃ (μ₁ μ₂ : Fin 4) (ν₀ : Fin 4), μ₁ ≠ μ₂ ∧ μ₁ ≠ ν₀ ∧ μ₂ ≠ ν₀ ∧ d ν₀ ≠ 0 := by
  have h_ne0 : d ≠ 0 := by
    intro h0
    apply hd
    rw [h0, complexMinkowskiSq_explicit]
    simp
  have h_ex : ∃ ν₀ : Fin 4, d ν₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact h_ne0 (funext h_all)
  obtain ⟨ν₀, hν₀⟩ := h_ex
  fin_cases ν₀
  · exact ⟨1, 2, 0, by simp, by simp, by simp, hν₀⟩
  · exact ⟨0, 2, 1, by simp, by simp, by simp, hν₀⟩
  · exact ⟨0, 1, 2, by simp, by simp, by simp, hν₀⟩
  · exact ⟨0, 1, 3, by simp, by simp, by simp, hν₀⟩

private lemma tOp3_basis_linear_indep {z : Fin 3 → Fin 4 → ℂ}
    (hz_sq : complexMinkowskiSq (z 0 - z 1) ≠ 0)
    {μ₁ μ₂ ν₀ : Fin 4} (h12 : μ₁ ≠ μ₂) (h10 : μ₁ ≠ ν₀) (h20 : μ₂ ≠ ν₀)
    (hd : (z 0 - z 1) ν₀ ≠ 0) (a b : ℂ)
    (h_lin : a • tOp3 z (Pi.single μ₁ (1 : ℂ)) + b • tOp3 z (Pi.single μ₂ (1 : ℂ)) = 0) :
    a = 0 ∧ b = 0 := by
  let v₁ : Fin 4 → ℂ := Pi.single μ₁ (1 : ℂ)
  let v₂ : Fin 4 → ℂ := Pi.single μ₂ (1 : ℂ)
  let D := vec_to_spinor (z 0 - z 1)
  have hD_det : D.det ≠ 0 := by
    dsimp [D]
    rw [vec_to_spinor_det]
    simpa [complexMinkowskiSq_explicit] using hz_sq
  let M := vec_to_spinor (a • v₁ + b • v₂) * sl2cInvMat D
  have hM_tr : traceless2 M = 0 := by
    have h_eq : traceless2 M = a • tOp3 z v₁ + b • tOp3 z v₂ := by
      dsimp [M, tOp3, D]
      rw [vec_to_spinor_add, vec_to_spinor_smul, vec_to_spinor_smul, Matrix.add_mul,
        Matrix.smul_mul, Matrix.smul_mul, traceless2_add, traceless2_smul, traceless2_smul]
    rw [h_eq]
    exact h_lin
  let c : ℂ := (M 0 0 + M 1 1) / 2
  have hM_eq : M = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := sub_eq_zero.mp hM_tr
  have h_mul_D : D.det • vec_to_spinor (a • v₁ + b • v₂) = c • D := by
    calc D.det • vec_to_spinor (a • v₁ + b • v₂)
        = vec_to_spinor (a • v₁ + b • v₂) * (D.det • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
      _ = vec_to_spinor (a • v₁ + b • v₂) * (sl2cInvMat D * D) := by rw [sl2cInvMat_mul_mat2]
      _ = M * D := by rw [← Matrix.mul_assoc]
      _ = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * D := by rw [hM_eq]
      _ = c • D := by rw [Matrix.smul_mul, Matrix.one_mul]
  have h_vec : D.det • (a • v₁ + b • v₂) = c • (z 0 - z 1) := by
    have h1 := congrArg spinor_to_vec h_mul_D
    rw [spinor_to_vec_smul, spinor_to_vec_smul, spinor_to_vec_left_inv,
      spinor_to_vec_left_inv] at h1
    exact h1
  have hc0 : c = 0 := by
    have hv := congrFun h_vec ν₀
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, v₁, v₂,
      Pi.single_eq_of_ne h10.symm, Pi.single_eq_of_ne h20.symm, mul_zero, add_zero] at hv
    exact eq_zero_of_ne_zero_of_mul_right_eq_zero hd hv.symm
  rw [hc0, zero_smul] at h_vec
  have h_ab : a • v₁ + b • v₂ = 0 :=
    smul_right_injective (Fin 4 → ℂ) hD_det (h_vec.trans (smul_zero D.det).symm)
  exact ⟨by simpa [v₁, v₂, Pi.single_eq_same, Pi.single_eq_of_ne h12] using congrFun h_ab μ₁,
    by simpa [v₁, v₂, Pi.single_eq_same, Pi.single_eq_of_ne h12.symm] using congrFun h_ab μ₂⟩

lemma isPreconnected_ball_inter_regLocus3 {Ω : Set (Fin 3 → ℂ)}
    {z₀ : Fin 3 → Fin 4 → ℂ} {δ : ℝ}
    (hB_sub : Metric.ball z₀ δ ⊆ invariantMap3 ⁻¹' Ω) :
    IsPreconnected (Metric.ball z₀ δ ∩ regLocus3 Ω) := by
  classical
  have hS_eq : Metric.ball z₀ δ ∩ regLocus3 Ω = { z ∈ Metric.ball z₀ δ | xiPerp3 z ≠ 0 } := by
    ext z
    simp only [Set.mem_inter_iff, regLocus3, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hzB, _, hxi⟩ => ⟨hzB, hxi⟩, fun ⟨hzB, hxi⟩ => ⟨hzB, hB_sub hzB, hxi⟩⟩
  rw [hS_eq]
  let S : Set (Fin 3 → Fin 4 → ℂ) := { z ∈ Metric.ball z₀ δ | xiPerp3 z ≠ 0 }
  by_cases hS_ne : S.Nonempty
  · obtain ⟨z_base, hz_base⟩ := hS_ne
    have hJoin : ∀ z₁ ∈ S, ∀ z₂ ∈ S, JoinedIn S z₁ z₂ := by
      intro z₁ hz₁ z₂ hz₂
      by_cases h12 : z₁ = z₂
      · subst h12
        exact JoinedIn.refl hz₁
      · let M : ℝ := max (dist z₁ z₀) (dist z₂ z₀)
        have hM_pos : 0 < M := by
          by_contra hM_le
          have hM0 : M ≤ 0 := not_lt.mp hM_le
          have h1 : dist z₁ z₀ = 0 := le_antisymm ((le_max_left _ _).trans hM0) dist_nonneg
          have h2 : dist z₂ z₀ = 0 := le_antisymm ((le_max_right _ _).trans hM0) dist_nonneg
          exact h12 ((dist_eq_zero.mp h1).trans (dist_eq_zero.mp h2).symm)
        have hM_lt : M < δ := max_lt (Metric.mem_ball.mp hz₁.1) (Metric.mem_ball.mp hz₂.1)
        let θ : ℝ := min (1 / 2) ((δ - M) / (4 * M))
        have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (sub_pos.mpr hM_lt) (by positivity))
        have hθ_bound : (1 + 2 * θ) * M < δ := by
          have h1 : θ ≤ (δ - M) / (4 * M) := min_le_right _ _
          have h2 : 2 * θ * M ≤ (δ - M) / 2 := by
            calc 2 * θ * M ≤ 2 * ((δ - M) / (4 * M)) * M := by gcongr
              _ = (δ - M) / 2 := by field_simp [hM_pos.ne']; ring
          linarith
        let w : Fin 3 → Fin 4 → ℂ := z₂ - z₁
        let L : ℂ → (Fin 3 → Fin 4 → ℂ) := fun u => z₁ + u • w
        have hL_cont : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
        have hL_dist : ∀ u : ℂ, dist (L u) z₀ ≤ (‖1 - u‖ + ‖u‖) * M := by
          intro u
          have h_diff : L u - z₀ = (1 - u) • (z₁ - z₀) + u • (z₂ - z₀) := by
            ext i μ
            simp only [L, w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [dist_eq_norm, h_diff]
          calc ‖(1 - u) • (z₁ - z₀) + u • (z₂ - z₀)‖
              ≤ ‖(1 - u) • (z₁ - z₀)‖ + ‖u • (z₂ - z₀)‖ := norm_add_le _ _
            _ = ‖1 - u‖ * dist z₁ z₀ + ‖u‖ * dist z₂ z₀ := by
                rw [norm_smul, norm_smul, dist_eq_norm, dist_eq_norm]
            _ ≤ ‖1 - u‖ * M + ‖u‖ * M := by
                gcongr
                · exact le_max_left _ _
                · exact le_max_right _ _
            _ = (‖1 - u‖ + ‖u‖) * M := by ring
        have h_ab : ∃ ab : Fin 2 × Fin 2, xiPerp3 z₁ ab.1 ab.2 ≠ 0 := by
          by_contra h_all
          push Not at h_all
          apply hz₁.2
          ext i j
          exact h_all (i, j)
        obtain ⟨⟨a, b⟩, hab⟩ := h_ab
        let A₁ : Matrix (Fin 2) (Fin 2) ℂ :=
          traceless2 (vec_to_spinor (z₁ 1 - z₁ 2) * sl2cInvMat (vec_to_spinor (w 0 - w 1)) +
            vec_to_spinor (w 1 - w 2) * sl2cInvMat (vec_to_spinor (z₁ 0 - z₁ 1)))
        let A₂ : Matrix (Fin 2) (Fin 2) ℂ :=
          traceless2 (vec_to_spinor (w 1 - w 2) * sl2cInvMat (vec_to_spinor (w 0 - w 1)))
        let Q : Polynomial ℂ :=
          Polynomial.C (xiPerp3 z₁ a b) + Polynomial.C (A₁ a b) * Polynomial.X +
            Polynomial.C (A₂ a b) * Polynomial.X ^ 2
        have hQ_eval : ∀ u : ℂ, Q.eval u = xiPerp3 (L u) a b := by
          intro u
          dsimp [L, Q]
          rw [xiPerp3_add_smul z₁ w u]
          simp [A₁, A₂]
          ring
        have hQ_ne : Q ≠ 0 := by
          intro h0
          exact hab (by simpa [Q] using congrArg (fun P : Polynomial ℂ => P.eval 0) h0)
        let φ : ℂ → ℝ := fun u =>
          if u.re ≤ 1 / 2 then u.im / (2 * u.re) else u.im / (2 * (1 - u.re))
        have h_bad_fin : (φ '' (Q.roots.toFinset : Set ℂ)).Finite :=
          (Q.roots.toFinset.finite_toSet).image φ
        obtain ⟨s, hs_Ioo, hs_not_bad⟩ := ((Set.Ioo_infinite hθ_pos).sdiff h_bad_fin).nonempty
        have hp_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖1 - segPath s t‖ + ‖segPath s t‖ ≤ 1 + 2 * θ := by
          intro t ⟨ht0, ht1⟩
          have hs_le : s ≤ θ := hs_Ioo.2.le
          have hs_pos : 0 < s := hs_Ioo.1
          by_cases ht : t ≤ 1 / 2
          · have hps : segPath s t = ((t : ℂ)) + ((2 * t * s : ℝ) : ℂ) * Complex.I := by
              dsimp [segPath]
              rw [ite_eq_left ht]
              push_cast
              ring
            have h1ps : 1 - segPath s t =
                ((1 - t : ℝ) : ℂ) + ((-(2 * t * s) : ℝ) : ℂ) * Complex.I := by
              rw [hps]
              push_cast
              ring
            have h_np : ‖segPath s t‖ ≤ t + 2 * t * s := by
              rw [hps]
              calc ‖(t : ℂ) + ((2 * t * s : ℝ) : ℂ) * Complex.I‖
                  ≤ ‖(t : ℂ)‖ + ‖((2 * t * s : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
                _ = t + 2 * t * s := by
                    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
                    simp only [Real.norm_eq_abs, abs_of_nonneg ht0,
                      abs_of_nonneg (by positivity : 0 ≤ 2 * t * s)]
            have h_n1p : ‖1 - segPath s t‖ ≤ (1 - t) + 2 * t * s := by
              rw [h1ps]
              calc ‖((1 - t : ℝ) : ℂ) + ((-(2 * t * s) : ℝ) : ℂ) * Complex.I‖
                  ≤ ‖((1 - t : ℝ) : ℂ)‖ +
                      ‖((-(2 * t * s) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
                _ = (1 - t) + 2 * t * s := by
                    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
                    simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_neg,
                      abs_of_nonneg (by positivity : 0 ≤ 2 * t * s)]
            have hts : 4 * t * s ≤ 2 * θ := by nlinarith
            linarith
          · have hps : segPath s t = ((t : ℂ)) + (((2 - 2 * t) * s : ℝ) : ℂ) * Complex.I := by
              dsimp [segPath]
              rw [ite_eq_right ht]
              push_cast
              ring
            have h1ps : 1 - segPath s t =
                ((1 - t : ℝ) : ℂ) + ((-((2 - 2 * t) * s) : ℝ) : ℂ) * Complex.I := by
              rw [hps]
              push_cast
              ring
            have h2t : 0 ≤ 2 - 2 * t := by linarith
            have h_np : ‖segPath s t‖ ≤ t + (2 - 2 * t) * s := by
              rw [hps]
              calc ‖(t : ℂ) + (((2 - 2 * t) * s : ℝ) : ℂ) * Complex.I‖
                  ≤ ‖(t : ℂ)‖ + ‖(((2 - 2 * t) * s : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
                _ = t + (2 - 2 * t) * s := by
                    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
                    simp only [Real.norm_eq_abs, abs_of_nonneg ht0,
                      abs_of_nonneg (by positivity : 0 ≤ (2 - 2 * t) * s)]
            have h_n1p : ‖1 - segPath s t‖ ≤ (1 - t) + (2 - 2 * t) * s := by
              rw [h1ps]
              calc ‖((1 - t : ℝ) : ℂ) + ((-((2 - 2 * t) * s) : ℝ) : ℂ) * Complex.I‖
                  ≤ ‖((1 - t : ℝ) : ℂ)‖ +
                      ‖((-((2 - 2 * t) * s) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
                _ = (1 - t) + (2 - 2 * t) * s := by
                    rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
                    simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_neg,
                      abs_of_nonneg (by positivity : 0 ≤ (2 - 2 * t) * s)]
            have hts : 2 * ((2 - 2 * t) * s) ≤ 2 * θ := by nlinarith
            linarith
        have hp_phi : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ (segPath s t) = s := by
          intro t ⟨ht0, ht1⟩
          by_cases ht : t ≤ 1 / 2
          · have hre : (segPath s t).re = t := by
              dsimp [segPath]
              rw [ite_eq_left ht]
              simp
              ring
            have him : (segPath s t).im = 2 * t * s := by
              dsimp [segPath]
              rw [ite_eq_left ht]
              simp
            dsimp [φ]
            rw [ite_eq_left (by linarith), hre, him]
            field_simp [ht0.ne']
          · have hre : (segPath s t).re = t := by
              dsimp [segPath]
              rw [ite_eq_right ht]
              simp
              ring
            have him : (segPath s t).im = (2 - 2 * t) * s := by
              dsimp [segPath]
              rw [ite_eq_right ht]
              simp
            dsimp [φ]
            rw [ite_eq_right (by linarith), hre, him]
            have h1t_ne : (1 - t : ℝ) ≠ 0 := by linarith
            field_simp [h1t_ne]
        refine ⟨⟨⟨fun t => L (segPath s t),
          hL_cont.comp ((continuous_segPath s).comp continuous_subtype_val)⟩,
          by simp [L, segPath_zero], by simp [L, segPath_one, w]⟩, fun t => ?_⟩
        dsimp only [Path.coe_mk_mk]
        have ht_icc : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := t.2
        have h_in_ball : L (segPath s t) ∈ Metric.ball z₀ δ := by
          rw [Metric.mem_ball]
          calc dist (L (segPath s t)) z₀
              ≤ (‖1 - segPath s t‖ + ‖segPath s t‖) * M := hL_dist (segPath s t)
            _ ≤ (1 + 2 * θ) * M := mul_le_mul_of_nonneg_right (hp_norm t ht_icc) hM_pos.le
            _ < δ := hθ_bound
        refine ⟨h_in_ball, ?_⟩
        rcases eq_or_lt_of_le ht_icc.1 with ht0 | ht0_pos
        · rw [ht0.symm, segPath_zero]
          simpa [L] using hz₁.2
        · rcases eq_or_lt_of_le ht_icc.2 with ht1 | ht1_lt
          · rw [ht1, segPath_one]
            have hL1 : L 1 = z₂ := by simp [L, w]
            rw [hL1]
            exact hz₂.2
          · intro hxi0
            have hQ0 : Q.eval (segPath s t) = 0 := by
              rw [hQ_eval (segPath s t), hxi0]
              rfl
            apply hs_not_bad
            exact ⟨segPath s t, by
              rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne,
                Polynomial.IsRoot.def]
              exact hQ0, hp_phi t ⟨ht0_pos, ht1_lt⟩⟩
    have hP : IsPathConnected S := ⟨z_base, hz_base, hJoin z_base hz_base⟩
    exact hP.isConnected.isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    change IsPreconnected S
    rw [hS_ne]
    exact isPreconnected_empty

lemma ball_inter_regLocus3_nonempty {Ω : Set (Fin 3 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_cut : Ω ⊆ invariantCutDomain3)
    {z₀ : Fin 3 → Fin 4 → ℂ} (hz₀ : z₀ ∈ invariantMap3 ⁻¹' Ω) {δ : ℝ} (hδ : 0 < δ) :
    (Metric.ball z₀ δ ∩ regLocus3 Ω).Nonempty := by
  by_cases hz₀_reg : z₀ ∈ regLocus3 Ω
  · exact ⟨z₀, Metric.mem_ball_self hδ, hz₀_reg⟩
  · have hxi0 : xiPerp3 z₀ = 0 := by
      by_contra hne
      exact hz₀_reg ⟨hz₀, hne⟩
    have h_sq : complexMinkowskiSq (z₀ 0 - z₀ 1) ≠ 0 := by
      have h0 := hΩ_cut hz₀ 0
      intro h0'
      apply h0
      rw [invariantMap3_apply_zero, h0']
      exact ⟨rfl, le_rfl⟩
    obtain ⟨μ₁, μ₂, ν₀, h12, h10, h20, hd⟩ := exists_two_transverse_basis (z₀ 0 - z₀ 1) h_sq
    let v₁ : Fin 4 → ℂ := Pi.single μ₁ (1 : ℂ)
    have hT_ne : tOp3 z₀ v₁ ≠ 0 := fun h0 =>
      one_ne_zero (tOp3_basis_linear_indep h_sq h12 h10 h20 hd 1 0
        (by rw [h0, one_smul, zero_smul, add_zero])).1
    rcases Metric.isOpen_iff.mp (hΩ_open.preimage continuous_invariantMap3) z₀ hz₀ with
      ⟨r, hr_pos, hr_sub⟩
    let t : ℝ := min (δ / 2) (r / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos hr_pos)
    let z₁ : Fin 3 → Fin 4 → ℂ := fun i => if i = 2 then z₀ 2 else z₀ i + (t : ℂ) • v₁
    have h_dist : dist z₁ z₀ ≤ t := by
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg ht_pos.le]
      intro i
      by_cases hi : i = 2
      · simp [z₁, hi, ht_pos.le]
      · have hv₁_norm : ‖v₁‖ = 1 := by
          dsimp [v₁]
          rw [Pi.norm_single]
          simp
        simp [z₁, hi, norm_smul, abs_of_pos ht_pos, hv₁_norm]
    exact ⟨z₁,
      by rw [Metric.mem_ball]
         exact lt_of_le_of_lt h_dist (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)),
      hr_sub (by
        rw [Metric.mem_ball]
        exact lt_of_le_of_lt h_dist (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos))),
      by have h_eq := xiPerp3_shift01 z₀ (t : ℂ) v₁
         change xiPerp3 z₁ = _ at h_eq
         rw [h_eq, hxi0, zero_add]
         exact smul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') hT_ne⟩

private lemma exists_hartogs_extension_at_regLocus3
    {Ω : Set (Fin 3 → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_cut : Ω ⊆ invariantCutDomain3)
    {F_reg : (Fin 3 → Fin 4 → ℂ) → ℂ} (hF_reg : DifferentiableOn ℂ F_reg (regLocus3 Ω))
    {z₀ : Fin 3 → Fin 4 → ℂ} (hz₀_U : z₀ ∈ invariantMap3 ⁻¹' Ω) (hz₀_nreg : z₀ ∉ regLocus3 Ω) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball z₀ δ ⊆ invariantMap3 ⁻¹' Ω ∧
      ∃ G : (Fin 3 → Fin 4 → ℂ) → ℂ,
        DifferentiableOn ℂ G (Metric.ball z₀ δ) ∧
        Set.EqOn G F_reg (Metric.ball z₀ δ ∩ regLocus3 Ω) := by
  have hxi0 : xiPerp3 z₀ = 0 := by
    by_contra hne
    exact hz₀_nreg ⟨hz₀_U, hne⟩
  have h_sq : complexMinkowskiSq (z₀ 0 - z₀ 1) ≠ 0 := by
    have h0 := hΩ_cut hz₀_U 0
    intro h0'
    apply h0
    rw [invariantMap3_apply_zero, h0']
    exact ⟨rfl, le_rfl⟩
  obtain ⟨μ₁, μ₂, ν₀, h12, h10, h20, hd⟩ := exists_two_transverse_basis (z₀ 0 - z₀ 1) h_sq
  let v₁ : Fin 4 → ℂ := Pi.single μ₁ (1 : ℂ)
  let v₂ : Fin 4 → ℂ := Pi.single μ₂ (1 : ℂ)
  have hv₁_norm : ‖v₁‖ = 1 := by
    dsimp [v₁]
    rw [Pi.norm_single]
    simp
  have hv₂_norm : ‖v₂‖ = 1 := by
    dsimp [v₂]
    rw [Pi.norm_single]
    simp
  have hT_indep : ∀ a b : ℂ, a • tOp3 z₀ v₁ + b • tOp3 z₀ v₂ = 0 → a = 0 ∧ b = 0 :=
    tOp3_basis_linear_indep h_sq h12 h10 h20 hd
  have hT₁_ne : tOp3 z₀ v₁ ≠ 0 := fun h0 =>
    one_ne_zero (hT_indep 1 0 (by rw [h0, one_smul, zero_smul, add_zero])).1
  let U := invariantMap3 ⁻¹' Ω
  have hU_open : IsOpen U := hΩ_open.preimage continuous_invariantMap3
  rcases Metric.isOpen_iff.mp hU_open z₀ hz₀_U with ⟨R₀, hR₀_pos, hR₀_sub⟩
  let ε : ℝ := R₀ / 4
  have hε_pos : 0 < ε := by positivity
  let γ : (Fin 3 → Fin 4 → ℂ) → ℂ → (Fin 3 → Fin 4 → ℂ) :=
    fun z u i => if i = 2 then z 2 else z i + (u * (ε : ℂ)) • v₁
  have hγ_contDiff : ContDiff ℂ 1 (Function.uncurry γ) := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun μ => ?_
    by_cases hi : i = 2
    · have h_eq : (fun p : (Fin 3 → Fin 4 → ℂ) × ℂ => Function.uncurry γ p i μ) =
          fun p => p.1 2 μ := by
        ext p
        simp [Function.uncurry, γ, hi]
      rw [h_eq]
      exact (contDiff_apply ℂ (fun _ => ℂ) μ).comp
        ((contDiff_apply ℂ (fun _ => Fin 4 → ℂ) 2).comp contDiff_fst)
    · have h_eq : (fun p : (Fin 3 → Fin 4 → ℂ) × ℂ => Function.uncurry γ p i μ) =
          fun p => p.1 i μ + p.2 * ((ε : ℂ) * v₁ μ) := by
        ext p
        simp [Function.uncurry, γ, hi]
        ring
      rw [h_eq]
      exact ((contDiff_apply ℂ (fun _ => ℂ) μ).comp
        ((contDiff_apply ℂ (fun _ => Fin 4 → ℂ) i).comp contDiff_fst)).add
        (contDiff_snd.mul contDiff_const)
  have hγ_mem_U : ∀ z ∈ Metric.ball z₀ (R₀ / 2),
      ∀ u ∈ Metric.closedBall (0 : ℂ) 1, γ z u ∈ U := by
    intro z hz u hu
    apply hR₀_sub
    rw [Metric.mem_ball] at hz ⊢
    have h_dist_γz : dist (γ z u) z ≤ ε := by
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hε_pos.le]
      intro i
      by_cases hi : i = 2
      · simp [γ, hi, hε_pos.le]
      · have hu_le : ‖u‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hu
        simp only [Pi.sub_apply, γ, hi, ↓reduceIte, add_sub_cancel_left, norm_smul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos, hv₁_norm, mul_one]
        exact mul_le_of_le_one_left hε_pos.le hu_le
    calc dist (γ z u) z₀ ≤ dist (γ z u) z + dist z z₀ := dist_triangle _ _ _
      _ < ε + R₀ / 2 := add_lt_add_of_le_of_lt h_dist_γz hz
      _ < R₀ := by dsimp [ε]; linarith
  have hT₁_vec_ne : mat2Vec (tOp3 z₀ v₁) ≠ 0 := fun h0 => hT₁_ne (mat2Vec_eq_zero.mp h0)
  have h_xi_small : { z | ‖mat2Vec (xiPerp3 z)‖ < ε * ‖mat2Vec (tOp3 z₀ v₁)‖ / 4 } ∈ 𝓝 z₀ := by
    have h_lim : Tendsto (fun z => ‖mat2Vec (xiPerp3 z)‖) (𝓝 z₀)
        (𝓝 ‖mat2Vec (xiPerp3 z₀)‖) :=
      (continuous_mat2Vec_xiPerp3.norm.continuousAt).tendsto
    rw [mat2Vec_eq_zero.mpr hxi0, norm_zero] at h_lim
    exact h_lim (Iio_mem_nhds
      (div_pos (mul_pos hε_pos (norm_pos_iff.mpr hT₁_vec_ne)) (by norm_num : (0 : ℝ) < 4)))
  have h_T_small : { z | ‖mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 z₀ v₁)‖ <
      ‖mat2Vec (tOp3 z₀ v₁)‖ / 4 } ∈ 𝓝 z₀ := by
    have h_lim : Tendsto (fun z => ‖mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 z₀ v₁)‖) (𝓝 z₀)
        (𝓝 ‖mat2Vec (tOp3 z₀ v₁) - mat2Vec (tOp3 z₀ v₁)‖) :=
      (((continuous_mat2Vec_tOp3 v₁).sub continuous_const).norm.continuousAt).tendsto
    rw [sub_self, norm_zero] at h_lim
    exact h_lim (Iio_mem_nhds
      (div_pos (norm_pos_iff.mpr hT₁_vec_ne) (by norm_num : (0 : ℝ) < 4)))
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem h_xi_small h_T_small) with
    ⟨r₁, hr₁_pos, hr₁_sub⟩
  let δ := min (R₀ / 2) r₁
  have hδ_pos : 0 < δ := lt_min (half_pos hR₀_pos) hr₁_pos
  have hB_sub_U : Metric.ball z₀ δ ⊆ U := fun _ hz =>
    hR₀_sub (lt_of_lt_of_le (Metric.mem_ball.mp hz) (by linarith [min_le_left (R₀ / 2) r₁]))
  have h_sphere : ∀ z ∈ Metric.ball z₀ δ, ∀ u ∈ Metric.sphere (0 : ℂ) 1,
      γ z u ∈ regLocus3 Ω := by
    intro z hz u hu
    refine ⟨hγ_mem_U z (Metric.ball_subset_ball (min_le_left _ _) hz) u
      (Metric.sphere_subset_closedBall hu), ?_⟩
    have hz_cond := hr₁_sub (Metric.ball_subset_ball (min_le_right _ _) hz)
    have h_xi_lt : ‖mat2Vec (xiPerp3 z)‖ < ε * ‖mat2Vec (tOp3 z₀ v₁)‖ / 4 := hz_cond.1
    have h_T_lt : ‖mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 z₀ v₁)‖ <
        ‖mat2Vec (tOp3 z₀ v₁)‖ / 4 := hz_cond.2
    have hT_gt : 3 * ‖mat2Vec (tOp3 z₀ v₁)‖ / 4 < ‖mat2Vec (tOp3 z v₁)‖ := by
      have h_tri := norm_sub_norm_le (mat2Vec (tOp3 z₀ v₁)) (mat2Vec (tOp3 z v₁))
      rw [norm_sub_rev] at h_tri
      linarith
    have hu_norm : ‖u‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hu
    have h_term_norm : ‖(u * (ε : ℂ)) • mat2Vec (tOp3 z v₁)‖ =
        ε * ‖mat2Vec (tOp3 z v₁)‖ := by
      rw [norm_smul, norm_mul, hu_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε_pos]
    have h_xi_eq : mat2Vec (xiPerp3 (γ z u)) =
        mat2Vec (xiPerp3 z) + (u * (ε : ℂ)) • mat2Vec (tOp3 z v₁) := by
      have hx := xiPerp3_shift01 z (u * (ε : ℂ)) v₁
      change xiPerp3 (γ z u) = _ at hx
      rw [hx, mat2Vec_add, mat2Vec_smul]
    intro h0
    have h_norm_eq : ‖(u * (ε : ℂ)) • mat2Vec (tOp3 z v₁)‖ = ‖mat2Vec (xiPerp3 z)‖ := by
      have h_neg : (u * (ε : ℂ)) • mat2Vec (tOp3 z v₁) = -mat2Vec (xiPerp3 z) :=
        eq_neg_of_add_eq_zero_right (h_xi_eq.symm.trans (mat2Vec_eq_zero.mpr h0))
      rw [h_neg, norm_neg]
    rw [h_term_norm] at h_norm_eq
    have h_mul : 3 * (ε * ‖mat2Vec (tOp3 z₀ v₁)‖) / 4 < ε * ‖mat2Vec (tOp3 z v₁)‖ := by
      nlinarith [mul_lt_mul_of_pos_left hT_gt hε_pos]
    have h_nonneg : 0 ≤ ε * ‖mat2Vec (tOp3 z₀ v₁)‖ := mul_nonneg hε_pos.le (norm_nonneg _)
    linarith
  let G : (Fin 3 → Fin 4 → ℂ) → ℂ := hartogsDiscIntegral F_reg γ
  have hG_diff : DifferentiableOn ℂ G (Metric.ball z₀ δ) :=
    differentiableOn_hartogsDiscIntegral (isOpen_regLocus3 hΩ_open) Metric.isOpen_ball
      hF_reg hγ_contDiff h_sphere
  let s₀ : ℝ := δ / 4
  have hs₀_pos : 0 < s₀ := by positivity
  let b₀ : Fin 3 → Fin 4 → ℂ := fun i => if i = 2 then z₀ 2 else z₀ i + (s₀ : ℂ) • v₂
  have hb₀_dist : dist b₀ z₀ ≤ s₀ := by
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hs₀_pos.le]
    intro i
    by_cases hi : i = 2
    · simp [b₀, hi, hs₀_pos.le]
    · simp [b₀, hi, norm_smul, abs_of_pos hs₀_pos, hv₂_norm]
  have hb₀_B : b₀ ∈ Metric.ball z₀ (δ / 2) := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt hb₀_dist (by dsimp [s₀]; linarith)
  let f_b0 : ℂ → ℝ := fun u => ‖mat2Vec (xiPerp3 (γ b₀ u))‖
  have hf_b0_cont : Continuous f_b0 :=
    (continuous_mat2Vec_xiPerp3.comp ((hγ_contDiff.continuous).comp
      (continuous_const.prodMk continuous_id))).norm
  have hf_b0_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, 0 < f_b0 u := by
    intro u _
    have h_eq : xiPerp3 (γ b₀ u) = (u * (ε : ℂ)) • tOp3 z₀ v₁ + (s₀ : ℂ) • tOp3 z₀ v₂ := by
      have hb0_01 : b₀ 0 - b₀ 1 = z₀ 0 - z₀ 1 := by
        ext μ
        simp [b₀]
      have hTb0 : tOp3 b₀ v₁ = tOp3 z₀ v₁ := by simp [tOp3, hb0_01]
      have hb0_xi : xiPerp3 b₀ = (s₀ : ℂ) • tOp3 z₀ v₂ :=
        (xiPerp3_shift01 z₀ (s₀ : ℂ) v₂).trans (by rw [hxi0, zero_add])
      have h_sh := xiPerp3_shift01 b₀ (u * (ε : ℂ)) v₁
      change xiPerp3 (γ b₀ u) = _ at h_sh
      rw [h_sh, hb0_xi, hTb0, add_comm]
    dsimp [f_b0]
    rw [norm_pos_iff]
    intro h0
    have h0' : xiPerp3 (γ b₀ u) = 0 := mat2Vec_eq_zero.mp h0
    rw [h_eq] at h0'
    exact (Complex.ofReal_ne_zero.mpr hs₀_pos.ne')
      (hT_indep (u * (ε : ℂ)) (s₀ : ℂ) h0').2
  obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hf_b0_cont.continuousOn
  let m₀ : ℝ := f_b0 u_min
  have hm₀_pos : 0 < m₀ := hf_b0_pos u_min hu_min_mem
  have hm₀_le : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, m₀ ≤ ‖mat2Vec (xiPerp3 (γ b₀ u))‖ :=
    fun u hu => hu_min hu
  have h_xi_b0 : { z | ‖mat2Vec (xiPerp3 z) - mat2Vec (xiPerp3 b₀)‖ < m₀ / 4 } ∈ 𝓝 b₀ := by
    have h_lim : Tendsto (fun z => ‖mat2Vec (xiPerp3 z) - mat2Vec (xiPerp3 b₀)‖) (𝓝 b₀)
        (𝓝 ‖mat2Vec (xiPerp3 b₀) - mat2Vec (xiPerp3 b₀)‖) :=
      ((continuous_mat2Vec_xiPerp3.sub continuous_const).norm.continuousAt).tendsto
    rw [sub_self, norm_zero] at h_lim
    exact h_lim (Iio_mem_nhds (div_pos hm₀_pos (by norm_num : (0 : ℝ) < 4)))
  have h_T_b0 :
      { z | ‖mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 b₀ v₁)‖ < m₀ / (4 * ε) } ∈ 𝓝 b₀ := by
    have h_lim : Tendsto (fun z => ‖mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 b₀ v₁)‖) (𝓝 b₀)
        (𝓝 ‖mat2Vec (tOp3 b₀ v₁) - mat2Vec (tOp3 b₀ v₁)‖) :=
      (((continuous_mat2Vec_tOp3 v₁).sub continuous_const).norm.continuousAt).tendsto
    rw [sub_self, norm_zero] at h_lim
    exact h_lim (Iio_mem_nhds (div_pos hm₀_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hε_pos)))
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem h_xi_b0 h_T_b0) with
    ⟨r₂, hr₂_pos, hr₂_sub⟩
  let ρ : ℝ := min (δ / 4) r₂
  have hρ_pos : 0 < ρ := lt_min (by positivity) hr₂_pos
  let B₀ : Set (Fin 3 → Fin 4 → ℂ) := Metric.ball b₀ ρ
  have hB₀_sub_B : B₀ ⊆ Metric.ball z₀ δ := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    calc dist z z₀ ≤ dist z b₀ + dist b₀ z₀ := dist_triangle _ _ _
      _ < δ / 4 + δ / 2 := add_lt_add (lt_of_lt_of_le hz (min_le_left _ _)) hb₀_B
      _ < δ := by linarith
  have hB₀_closed : ∀ z ∈ B₀, ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      γ z u ∈ regLocus3 Ω := by
    intro z hz u hu
    refine ⟨hγ_mem_U z (Metric.ball_subset_ball (min_le_left _ _) (hB₀_sub_B hz)) u hu, ?_⟩
    have hz_cond := hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hu_le : ‖u‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have h_diff_eq : mat2Vec (xiPerp3 (γ z u)) - mat2Vec (xiPerp3 (γ b₀ u)) =
        (mat2Vec (xiPerp3 z) - mat2Vec (xiPerp3 b₀)) +
          (u * (ε : ℂ)) • (mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 b₀ v₁)) := by
      have hz1 := xiPerp3_shift01 z (u * (ε : ℂ)) v₁
      have hb1 := xiPerp3_shift01 b₀ (u * (ε : ℂ)) v₁
      change xiPerp3 (γ z u) = _ at hz1
      change xiPerp3 (γ b₀ u) = _ at hb1
      rw [hz1, hb1, mat2Vec_add, mat2Vec_add, mat2Vec_smul, mat2Vec_smul, smul_sub]
      abel
    have h_diff_lt :
        ‖mat2Vec (xiPerp3 (γ z u)) - mat2Vec (xiPerp3 (γ b₀ u))‖ < m₀ / 2 := by
      rw [h_diff_eq]
      have h_norm2 :
          ‖(u * (ε : ℂ)) • (mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 b₀ v₁))‖ < m₀ / 4 := by
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
        calc ‖u‖ * ε * ‖mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 b₀ v₁)‖
            ≤ 1 * ε * ‖mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 b₀ v₁)‖ := by gcongr
          _ < ε * (m₀ / (4 * ε)) := by
              rw [one_mul]
              exact mul_lt_mul_of_pos_left hz_cond.2 hε_pos
          _ = m₀ / 4 := by field_simp [hε_pos.ne']
      calc ‖(mat2Vec (xiPerp3 z) - mat2Vec (xiPerp3 b₀)) +
              (u * (ε : ℂ)) • (mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 b₀ v₁))‖
          ≤ ‖mat2Vec (xiPerp3 z) - mat2Vec (xiPerp3 b₀)‖ +
              ‖(u * (ε : ℂ)) • (mat2Vec (tOp3 z v₁) - mat2Vec (tOp3 b₀ v₁))‖ := norm_add_le _ _
        _ < m₀ / 4 + m₀ / 4 := add_lt_add hz_cond.1 h_norm2
        _ = m₀ / 2 := by ring
    have h_tri :=
      norm_sub_norm_le (mat2Vec (xiPerp3 (γ b₀ u))) (mat2Vec (xiPerp3 (γ z u)))
    rw [norm_sub_rev] at h_tri
    have h_pos : 0 < ‖mat2Vec (xiPerp3 (γ z u))‖ := by linarith [hm₀_le u hu]
    intro h0
    rw [mat2Vec_eq_zero.mpr h0, norm_zero] at h_pos
    exact lt_irrefl 0 h_pos
  have hB₀_sub_inter : B₀ ⊆ Metric.ball z₀ δ ∩ regLocus3 Ω := fun z hz =>
    ⟨hB₀_sub_B hz, by
      have h0 := hB₀_closed z hz 0 (Metric.mem_closedBall_self zero_le_one)
      have hγ0 : γ z 0 = z := by
        ext i μ
        by_cases hi : i = 2 <;> simp [γ, hi]
      rwa [hγ0] at h0⟩
  have hG_eq_B₀ : Set.EqOn G F_reg B₀ := by
    intro z hz
    have hγz_diff : DifferentiableOn ℂ (γ z) (Metric.closedBall (0 : ℂ) 1) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
        (hγ_contDiff.differentiable one_ne_zero).comp_differentiableOn
          ((differentiable_const z).prodMk differentiable_id).differentiableOn
    have hγ0 : γ z 0 = z := by
      ext i μ
      by_cases hi : i = 2 <;> simp [γ, hi]
    exact hartogsDiscIntegral_eq_self hF_reg hγz_diff hγ0 (hB₀_closed z hz)
  have hG_eq_inter : Set.EqOn G F_reg (Metric.ball z₀ δ ∩ regLocus3 Ω) :=
    differentiableOn_eqOn_of_isPreconnected
      (Metric.isOpen_ball.inter (isOpen_regLocus3 hΩ_open))
      (isPreconnected_ball_inter_regLocus3 hB_sub_U)
      (hG_diff.mono Set.inter_subset_left) (hF_reg.mono Set.inter_subset_right)
      Metric.isOpen_ball hB₀_sub_inter ⟨b₀, Metric.mem_ball_self hρ_pos⟩ hG_eq_B₀
  exact ⟨δ, hδ_pos, hB_sub_U, G, hG_diff, hG_eq_inter⟩

theorem extend_from_regLocus3 {Ω : Set (Fin 3 → ℂ)}
    (hΩ_open : IsOpen Ω) (hΩ_cut : Ω ⊆ invariantCutDomain3)
    {F_reg : (Fin 3 → Fin 4 → ℂ) → ℂ} (hF_reg : DifferentiableOn ℂ F_reg (regLocus3 Ω)) :
    ∃ F : (Fin 3 → Fin 4 → ℂ) → ℂ,
      DifferentiableOn ℂ F (invariantMap3 ⁻¹' Ω) ∧
      Set.EqOn F F_reg (regLocus3 Ω) := by
  classical
  let U := invariantMap3 ⁻¹' Ω
  have hU_open : IsOpen U := hΩ_open.preimage continuous_invariantMap3
  have h_ext : ∀ z₀ : { z : Fin 3 → Fin 4 → ℂ // z ∈ U ∧ z ∉ regLocus3 Ω },
      ∃ δ : ℝ, 0 < δ ∧ Metric.ball z₀.1 δ ⊆ U ∧
        ∃ G : (Fin 3 → Fin 4 → ℂ) → ℂ,
          DifferentiableOn ℂ G (Metric.ball z₀.1 δ) ∧
          Set.EqOn G F_reg (Metric.ball z₀.1 δ ∩ regLocus3 Ω) :=
    fun z₀ => exists_hartogs_extension_at_regLocus3 hΩ_open hΩ_cut hF_reg z₀.2.1 z₀.2.2
  choose δ_fn hδ_pos hB_sub G_fn hG_diff hG_eq using h_ext
  let F : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z =>
    if hz : z ∈ regLocus3 Ω then F_reg z
    else if hz' : z ∈ U then G_fn ⟨z, hz', hz⟩ z
    else 0
  have hF_reg_eq : Set.EqOn F F_reg (regLocus3 Ω) := fun z hz => dite_eq_left hz
  have hG_overlap : ∀ (z₁ z₂ : { z // z ∈ U ∧ z ∉ regLocus3 Ω }),
      Set.EqOn (G_fn z₁) (G_fn z₂)
        (Metric.ball z₁.1 (δ_fn z₁) ∩ Metric.ball z₂.1 (δ_fn z₂)) := by
    intro z₁ z₂ w hw
    let V := Metric.ball z₁.1 (δ_fn z₁) ∩ Metric.ball z₂.1 (δ_fn z₂)
    have hV_open : IsOpen V := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hV_conv : Convex ℝ V :=
      (convex_ball z₁.1 (δ_fn z₁)).inter (convex_ball z₂.1 (δ_fn z₂))
    rcases Metric.isOpen_iff.mp hV_open w hw with ⟨r, hr_pos, hr_sub⟩
    obtain ⟨w_reg, hw_reg_ball, hw_reg⟩ :=
      ball_inter_regLocus3_nonempty hΩ_open hΩ_cut (hB_sub z₁ hw.1) hr_pos
    have h_eq_Vreg : Set.EqOn (G_fn z₁) (G_fn z₂) (V ∩ regLocus3 Ω) := fun u ⟨huV, hu_reg⟩ =>
      (hG_eq z₁ ⟨huV.1, hu_reg⟩).trans (hG_eq z₂ ⟨huV.2, hu_reg⟩).symm
    exact differentiableOn_eqOn_of_isPreconnected hV_open hV_conv.isPreconnected
      ((hG_diff z₁).mono Set.inter_subset_left) ((hG_diff z₂).mono Set.inter_subset_right)
      (hV_open.inter (isOpen_regLocus3 hΩ_open)) Set.inter_subset_left
      ⟨w_reg, hr_sub hw_reg_ball, hw_reg⟩ h_eq_Vreg hw
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z hz
    by_cases hz_reg : z ∈ regLocus3 Ω
    · have h_nhds : regLocus3 Ω ∈ 𝓝 z := (isOpen_regLocus3 hΩ_open).mem_nhds hz_reg
      have h_at : DifferentiableAt ℂ F_reg z := (hF_reg z hz_reg).differentiableAt h_nhds
      have h_congr := h_at.congr_of_eventuallyEq (Filter.eventually_of_mem h_nhds hF_reg_eq)
      exact h_congr.differentiableWithinAt
    · let z₁ : { w // w ∈ U ∧ w ∉ regLocus3 Ω } := ⟨z, hz, hz_reg⟩
      have h_nhds : Metric.ball z₁.1 (δ_fn z₁) ∈ 𝓝 z :=
        Metric.ball_mem_nhds z (hδ_pos z₁)
      have h_eq_ball : F =ᶠ[𝓝 z] G_fn z₁ := by
        refine Filter.eventually_of_mem h_nhds fun w hw => ?_
        by_cases hw_reg : w ∈ regLocus3 Ω
        · rw [hF_reg_eq hw_reg]
          exact (hG_eq z₁ ⟨hw, hw_reg⟩).symm
        · have hwU : w ∈ U := hB_sub z₁ hw
          dsimp [F]
          rw [dite_eq_right hw_reg, dite_eq_left hwU]
          exact hG_overlap ⟨w, hwU, hw_reg⟩ z₁
            ⟨Metric.mem_ball_self (hδ_pos ⟨w, hwU, hw_reg⟩), hw⟩
      have h_at : DifferentiableAt ℂ (G_fn z₁) z :=
        (hG_diff z₁ z (Metric.mem_ball_self (hδ_pos z₁))).differentiableAt h_nhds
      exact (h_at.congr_of_eventuallyEq h_eq_ball).differentiableWithinAt
  exact ⟨F, hF_diff, hF_reg_eq⟩

theorem lift_extension_operator_to_cfg3
    {D Ω : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hD_cut : D ⊆ invariantCutDomain3)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_cut : Ω ⊆ invariantCutDomain3)
    (hD_sub : D ⊆ Ω)
    (f : (Fin 3 → Fin 4 → ℂ) → ℂ) (hf : DifferentiableOn ℂ f (invariantMap3 ⁻¹' D))
    (Φ : (SL2C × SL2C) → (Fin 4 → ℂ) → (Fin 3 → ℂ) → ℂ)
    (hΦ_eq_D : ∀ g c, ∀ W ∈ D, Φ g c W = f (fun i => spinorPhi g • sectionMap3 W i + c))
    (hΦ_W_diff : ∀ g c, DifferentiableOn ℂ (Φ g c) Ω)
    (hΦ_stab_diff : ∀ g c, DifferentiableOn ℂ
      (fun X : Fin 4 → ℂ =>
        if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
          Φ (g * stabG (X 3) (Fin.init X) hX) c (Fin.init X)
        else 0)
      { X : Fin 4 → ℂ | Fin.init X ∈ Ω ∧ 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 })
    (hΦ_reg_diff : ∀ z₀ ∈ regLocus3 Ω, ∃ δ > 0, Metric.ball z₀ δ ⊆ regLocus3 Ω ∧
      ∃ g_loc : (Fin 3 → Fin 4 → ℂ) → SL2C × SL2C,
        (∀ z ∈ Metric.ball z₀ δ,
          spinorPhi (g_loc z) • (sectionMap3 (invariantMap3 z) 0 -
            sectionMap3 (invariantMap3 z) 1) = z 0 - z 1 ∧
          spinorPhi (g_loc z) • (sectionMap3 (invariantMap3 z) 1 -
            sectionMap3 (invariantMap3 z) 2) = z 1 - z 2) ∧
        DifferentiableOn ℂ (fun z => Φ (g_loc z) (z 2) (invariantMap3 z)) (Metric.ball z₀ δ)) :
    ∃ F : (Fin 3 → Fin 4 → ℂ) → ℂ,
      DifferentiableOn ℂ F (invariantMap3 ⁻¹' Ω) ∧ Set.EqOn F f (invariantMap3 ⁻¹' D) := by
  classical
  have h_stab_inv : ∀ (g : SL2C × SL2C) (c : Fin 4 → ℂ) {w : Fin 3 → ℂ} (hw : w ∈ Ω)
      {s : ℂ} (hd : 1 - s ^ 2 * sectionDelta3 w ≠ 0),
      Φ g c w = Φ (g * stabG s w hd) c w := by
    intro g c w hw s hd
    let U4 : Set (Fin 4 → ℂ) :=
      { X | Fin.init X ∈ Ω ∧ 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 }
    let D4 : Set (Fin 4 → ℂ) :=
      { X | Fin.init X ∈ D ∧ 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 }
    have h_init_cont : Continuous (Fin.init : (Fin 4 → ℂ) → (Fin 3 → ℂ)) :=
      continuous_pi fun i => continuous_apply i.castSucc
    have h_init_diff : Differentiable ℂ (Fin.init : (Fin 4 → ℂ) → (Fin 3 → ℂ)) :=
      differentiable_pi.mpr fun i => differentiable_apply i.castSucc
    have hU4_open : IsOpen U4 := by
      rw [isOpen_iff_mem_nhds]
      intro X hX
      have h_pre : ((Fin.init : (Fin 4 → ℂ) → (Fin 3 → ℂ)) ⁻¹' Ω) ∈ 𝓝 X :=
        (hΩ_open.preimage h_init_cont).mem_nhds hX.1
      have h_ca : ContinuousAt
          (fun Y : Fin 4 → ℂ => 1 - (Y 3) ^ 2 * sectionDelta3 (Fin.init Y)) X :=
        ((differentiableAt_const 1).sub (((differentiable_apply (3 : Fin 4) X).pow 2).mul
          ((differentiableAt_sectionDelta3 (hΩ_cut hX.1 0)).comp X
            (h_init_diff X)))).continuousAt
      exact Filter.inter_mem h_pre (h_ca.preimage_mem_nhds (isOpen_ne.mem_nhds hX.2))
    have hD4_open : IsOpen D4 := by
      rw [isOpen_iff_mem_nhds]
      intro X hX
      have h_pre : ((Fin.init : (Fin 4 → ℂ) → (Fin 3 → ℂ)) ⁻¹' D) ∈ 𝓝 X :=
        (hD_open.preimage h_init_cont).mem_nhds hX.1
      have h_ca : ContinuousAt
          (fun Y : Fin 4 → ℂ => 1 - (Y 3) ^ 2 * sectionDelta3 (Fin.init Y)) X :=
        ((differentiableAt_const 1).sub (((differentiable_apply (3 : Fin 4) X).pow 2).mul
          ((differentiableAt_sectionDelta3 (hD_cut hX.1 0)).comp X
            (h_init_diff X)))).continuousAt
      exact Filter.inter_mem h_pre (h_ca.preimage_mem_nhds (isOpen_ne.mem_nhds hX.2))
    have hD4_sub : D4 ⊆ U4 := fun _ ⟨h1, h2⟩ => ⟨hD_sub h1, h2⟩
    have hD4_ne : D4.Nonempty := by
      obtain ⟨w₀, hw₀⟩ := hD_conn.nonempty
      exact ⟨snoc3 w₀ 0, by simp [D4, snoc3_init, snoc3_last, hw₀]⟩
    have hU4_pre : IsPreconnected U4 := by
      let spine : Set (Fin 4 → ℂ) := (fun u : Fin 3 → ℂ => snoc3 u 0) '' Ω
      have h_snoc0_cont : Continuous (fun u : Fin 3 → ℂ => snoc3 u 0) :=
        continuous_pi fun i => by
          fin_cases i <;> [exact continuous_apply 0; exact continuous_apply 1;
            exact continuous_apply 2; exact continuous_const]
      have h_spine_pre : IsPreconnected spine :=
        hΩ_conn.isPreconnected.image _ h_snoc0_cont.continuousOn
      have h_spine_sub : spine ⊆ U4 := by
        rintro _ ⟨u, hu, rfl⟩
        simp [U4, snoc3_init, snoc3_last, hu]
      let fib : (Fin 3 → ℂ) → Set (Fin 4 → ℂ) := fun u =>
        (fun t : ℂ => snoc3 u t) '' { t : ℂ | 1 - t ^ 2 * sectionDelta3 u ≠ 0 }
      have hU4_eq : U4 = ⋃ u : Ω, (spine ∪ fib u.1) := by
        ext X
        constructor
        · intro ⟨hX1, hX2⟩
          exact Set.mem_iUnion.mpr ⟨⟨Fin.init X, hX1⟩, Or.inr ⟨X 3, hX2, snoc3_init_self X⟩⟩
        · intro hX
          rcases Set.mem_iUnion.mp hX with ⟨⟨u, huΩ⟩, hsp | ⟨t, ht, rfl⟩⟩
          · exact h_spine_sub hsp
          · simp only [U4, Set.mem_ofPred_eq, snoc3_init, snoc3_last]
            exact ⟨huΩ, ht⟩
      rw [hU4_eq]
      obtain ⟨u₀, hu₀⟩ := hΩ_conn.nonempty
      refine isPreconnected_iUnion (s := fun u : Ω => spine ∪ fib u.1)
        ⟨snoc3 u₀ 0, Set.mem_iInter.mpr fun _ => Or.inl ⟨u₀, hu₀, rfl⟩⟩ fun u => ?_
      have h_fib_cont : Continuous (fun t : ℂ => snoc3 u.1 t) :=
        continuous_pi fun i => by
          fin_cases i <;> [exact continuous_const; exact continuous_const;
            exact continuous_const; exact continuous_id]
      have h_fib_pre : IsPreconnected (fib u.1) :=
        (isConnected_stabFiber (sectionDelta3 u.1)).isPreconnected.image _ h_fib_cont.continuousOn
      exact h_spine_pre.union'
        ⟨snoc3 u.1 0, ⟨u.1, u.2, rfl⟩, ⟨0, by norm_num, rfl⟩⟩ h_fib_pre
    let L4 : (Fin 4 → ℂ) → ℂ := fun X => Φ g c (Fin.init X)
    let R4 : (Fin 4 → ℂ) → ℂ := fun X =>
      if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
        Φ (g * stabG (X 3) (Fin.init X) hX) c (Fin.init X)
      else 0
    have hL4_diff : DifferentiableOn ℂ L4 U4 := fun X hX =>
      (((hΦ_W_diff g c (Fin.init X) hX.1).differentiableAt (hΩ_open.mem_nhds hX.1)).comp
        X (h_init_diff X)).differentiableWithinAt
    have hR4_diff : DifferentiableOn ℂ R4 U4 := hΦ_stab_diff g c
    have h_on_D4 : Set.EqOn L4 R4 D4 := by
      intro X hX
      dsimp [L4, R4]
      rw [dite_eq_left hX.2, hΦ_eq_D g c _ hX.1,
        hΦ_eq_D (g * stabG (X 3) (Fin.init X) hX.2) c _ hX.1]
      refine congrArg f ?_
      ext i μ
      change (spinorPhi g • sectionMap3 (Fin.init X) i) μ + c μ =
        (spinorPhi (g * stabG (X 3) (Fin.init X) hX.2) • sectionMap3 (Fin.init X) i) μ + c μ
      have hmul :
          spinorPhi (g * stabG (X 3) (Fin.init X) hX.2) • sectionMap3 (Fin.init X) i =
          spinorPhi g •
            (spinorPhi (stabG (X 3) (Fin.init X) hX.2) • sectionMap3 (Fin.init X) i) := by
        rw [map_mul]
        exact sscl_mul_smul_vec (spinorPhi g) (spinorPhi (stabG (X 3) (Fin.init X) hX.2)) _
      have hfix :
          spinorPhi (stabG (X 3) (Fin.init X) hX.2) • sectionMap3 (Fin.init X) i =
          sectionMap3 (Fin.init X) i :=
        congrFun (stabG_fixes_sectionMap3 hX.2) i
      rw [hmul, hfix]
    have h_res := holomorphicExtensionC_unique hU4_open hU4_pre hD4_open hD4_ne hD4_sub
      hL4_diff hR4_diff (fun _ _ => rfl) h_on_D4.symm
    have h_mem : snoc3 w s ∈ U4 := by simp [U4, snoc3_init, snoc3_last, hw, hd]
    have h_eval := h_res h_mem
    dsimp [L4, R4] at h_eval
    have hinit : Fin.init (snoc3 w s) = w := snoc3_init w s
    have hlast : snoc3 w s 3 = s := snoc3_last w s
    rw [dite_eq_left (by simpa [hinit, hlast] using hd)] at h_eval
    have h_stab_eq : ∀ s' w' hd', s' = s → w' = w → stabG s' w' hd' = stabG s w hd := by
      rintro _ _ _ rfl rfl
      rfl
    rw [h_stab_eq _ _ _ hlast hinit, hinit] at h_eval
    exact h_eval
  have h_full_stab : ∀ (c : Fin 4 → ℂ) {w : Fin 3 → ℂ} (hw : w ∈ Ω) (g₁ g₂ : SL2C × SL2C),
      spinorPhi g₁ • (sectionMap3 w 0 - sectionMap3 w 1) =
        spinorPhi g₂ • (sectionMap3 w 0 - sectionMap3 w 1) →
      spinorPhi g₁ • (sectionMap3 w 1 - sectionMap3 w 2) =
        spinorPhi g₂ • (sectionMap3 w 1 - sectionMap3 w 2) →
      Φ g₁ c w = Φ g₂ c w := by
    intro c w hw g₁ g₂ h01 h12
    let h : SL2C × SL2C := g₁⁻¹ * g₂
    have hh01 : spinorPhi h • sectionDiff1 w = sectionDiff1 w := by
      rw [← sectionMap3_diff01]
      change spinorPhi (g₁⁻¹ * g₂) • (sectionMap3 w 0 - sectionMap3 w 1) = _
      rw [map_mul, map_inv, sscl_mul_smul_vec, ← h01, sscl_inv_smul_vec]
    have hh12 : spinorPhi h • sectionDiff2Param 1 w = sectionDiff2Param 1 w := by
      rw [← sectionMap3_diff12]
      change spinorPhi (g₁⁻¹ * g₂) • (sectionMap3 w 1 - sectionMap3 w 2) = _
      rw [map_mul, map_inv, sscl_mul_smul_vec, ← h12, sscl_inv_smul_vec]
    have hα_ne : sectionAlpha3 w ≠ 0 := cutSqrt_ne_zero (hΩ_cut hw 0)
    rw [spinorPhi_smul_vec_iff, vec_to_spinor_sectionDiff1] at hh01
    have hAB : h.1.1 * h.2.1ᵀ = 1 := by
      have h_sm : sectionAlpha3 w • (h.1.1 * h.2.1ᵀ) =
          sectionAlpha3 w • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        calc sectionAlpha3 w • (h.1.1 * h.2.1ᵀ)
            = h.1.1 * (sectionAlpha3 w • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * h.2.1ᵀ := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          _ = sectionAlpha3 w • (1 : Matrix (Fin 2) (Fin 2) ℂ) := hh01
      exact smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) hα_ne h_sm
    have hh2 : h.2 = sl2cInvT h.1 := by
      apply Subtype.ext
      have h_t : h.2.1ᵀ = (h.1⁻¹).1 := by
        calc h.2.1ᵀ = 1 * h.2.1ᵀ := (Matrix.one_mul _).symm
          _ = ((h.1⁻¹).1 * h.1.1) * h.2.1ᵀ := by
            rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one]
          _ = (h.1⁻¹).1 * (h.1.1 * h.2.1ᵀ) := Matrix.mul_assoc _ _ _
          _ = (h.1⁻¹).1 := by rw [hAB, Matrix.mul_one]
      have h_tt := congrArg Matrix.transpose h_t
      rw [Matrix.transpose_transpose] at h_tt
      exact h_tt
    rw [spinorPhi_smul_vec_iff, vec_to_spinor_sectionDiff2Param_one] at hh12
    have h_comm : h.1.1 * !![sectionBeta3 w, sectionDelta3 w; 1, sectionBeta3 w] =
        !![sectionBeta3 w, sectionDelta3 w; 1, sectionBeta3 w] * h.1.1 := by
      have h_rhs : h.2.1ᵀ * h.1.1 = 1 := by
        rw [hh2]
        change ((h.1⁻¹).1ᵀ)ᵀ * h.1.1 = 1
        rw [Matrix.transpose_transpose, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      calc h.1.1 * !![sectionBeta3 w, sectionDelta3 w; 1, sectionBeta3 w]
          = (h.1.1 * !![sectionBeta3 w, sectionDelta3 w; 1, sectionBeta3 w]) *
              (h.2.1ᵀ * h.1.1) := by rw [h_rhs, Matrix.mul_one]
        _ = (h.1.1 * !![sectionBeta3 w, sectionDelta3 w; 1, sectionBeta3 w] *
              h.2.1ᵀ) * h.1.1 := by
            simp only [Matrix.mul_assoc]
        _ = !![sectionBeta3 w, sectionDelta3 w; 1, sectionBeta3 w] * h.1.1 := by rw [hh12]
    have h11_eq : h.1.1 1 1 = h.1.1 0 0 := by
      have h_e := congrFun (congrFun h_comm 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h_e
      linear_combination h_e
    have h01_eq : h.1.1 0 1 = h.1.1 1 0 * sectionDelta3 w := by
      have h_e := congrFun (congrFun h_comm 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] at h_e
      linear_combination h_e
    set a := h.1.1 0 0
    set s10 := h.1.1 1 0
    set Δ := sectionDelta3 w
    have h_det : a ^ 2 - s10 ^ 2 * Δ = 1 := by
      have hd := h.1.2
      rw [Matrix.det_fin_two, h11_eq, h01_eq] at hd
      linear_combination hd
    have hg2 : g₂ = g₁ * h := (mul_inv_cancel_left g₁ g₂).symm
    rw [hg2]
    by_cases ha : a + 1 = 0
    · have ha_neg : a = -1 := by linear_combination ha
      have hc2Δ : s10 ^ 2 * Δ = 0 := by
        rw [ha_neg] at h_det
        linear_combination -h_det
      let s : ℂ := -s10 / 2
      have hd_s : 1 - s ^ 2 * Δ ≠ 0 := by
        have hs2Δ : s ^ 2 * Δ = 0 := by
          dsimp [s]
          calc (-s10 / 2) ^ 2 * Δ = (s10 ^ 2 * Δ) / 4 := by ring
            _ = 0 := by rw [hc2Δ]; ring
        rw [hs2Δ, sub_zero]
        exact one_ne_zero
      have h_g_eq : (-1, -1) * stabG s w hd_s = h := by
        have hs2Δ : s ^ 2 * Δ = 0 := by
          dsimp [s]
          calc (-s10 / 2) ^ 2 * Δ = (s10 ^ 2 * Δ) / 4 := by ring
            _ = 0 := by rw [hc2Δ]; ring
        have h1_eq : ((-1 : SL2C) * stabU s w hd_s) = h.1 :=
          neg_stabU_eq_of_entries hd_s ha_neg h11_eq h01_eq rfl hs2Δ
        refine Prod.ext h1_eq ?_
        change (-1 : SL2C) * sl2cInvT (stabU s w hd_s) = h.2
        rw [hh2, ← sl2cInvT_neg_one_mul, h1_eq]
      rw [← h_g_eq, ← mul_assoc]
      have h_neg_eq : Φ (g₁ * (-1, -1)) c w = Φ g₁ c w := by
        have h_diff_neg :
            DifferentiableOn ℂ (fun W' => Φ (g₁ * (-1, -1)) c W' - Φ g₁ c W') Ω :=
          (hΦ_W_diff (g₁ * (-1, -1)) c).sub (hΦ_W_diff g₁ c)
        have h_zero_D : Set.EqOn (fun W' => Φ (g₁ * (-1, -1)) c W' - Φ g₁ c W') 0 D := by
          intro W' hW'
          dsimp [Pi.zero_apply]
          rw [hΦ_eq_D (g₁ * (-1, -1)) c W' hW', hΦ_eq_D g₁ c W' hW']
          have h_phi : spinorPhi (g₁ * (-1, -1)) = spinorPhi g₁ := by
            have h11 : ((-1 : SL2C), (-1 : SL2C)) = (-(1 : SL2C), -(1 : SL2C)) := rfl
            rw [map_mul, h11,
              Geometry.PolarDecomposition.spinorPhi_neg_neg (1 : SL2C) (1 : SL2C)]
            change spinorPhi g₁ * spinorPhi (1 : SL2C × SL2C) = spinorPhi g₁
            rw [map_one, mul_one]
          rw [h_phi, sub_self]
        exact sub_eq_zero.mp (differentiableOnC_eqOn_zero_of_isPreconnected hΩ_open
          hΩ_conn.isPreconnected h_diff_neg hD_open hD_sub hD_conn.nonempty h_zero_D hw)
      rw [← h_stab_inv (g₁ * (-1, -1)) c hw hd_s, h_neg_eq]
    · let s : ℂ := s10 / (a + 1)
      have hd_s : 1 - s ^ 2 * Δ ≠ 0 := by
        have h_id : 1 - s ^ 2 * Δ = 2 / (a + 1) := by
          dsimp [s]
          field_simp [ha]
          linear_combination h_det
        rw [h_id]
        exact div_ne_zero (by norm_num) ha
      have h_g_eq : stabG s w hd_s = h := by
        have h1_eq : stabU s w hd_s = h.1 := by
          have h_d_id : 1 - s ^ 2 * Δ = 2 / (a + 1) := by
            dsimp [s]
            field_simp [ha]
            linear_combination h_det
          have h_n_id : 1 + s ^ 2 * Δ = 2 * a / (a + 1) := by
            dsimp [s]
            field_simp [ha]
            linear_combination -h_det
          exact stabU_eq_of_entries hd_s ha h11_eq h01_eq rfl h_d_id h_n_id
        exact Prod.ext h1_eq (by change sl2cInvT (stabU s w hd_s) = h.2; rw [hh2, h1_eq])
      rw [← h_g_eq, ← h_stab_inv g₁ c hw hd_s]
  let hasSec (z : Fin 3 → Fin 4 → ℂ) : Prop :=
    z ∈ regLocus3 Ω ∧ ∃ g : SL2C × SL2C,
      spinorPhi g • (sectionMap3 (invariantMap3 z) 0 -
        sectionMap3 (invariantMap3 z) 1) = z 0 - z 1 ∧
      spinorPhi g • (sectionMap3 (invariantMap3 z) 1 -
        sectionMap3 (invariantMap3 z) 2) = z 1 - z 2
  let F_reg : (Fin 3 → Fin 4 → ℂ) → ℂ := fun z =>
    if hz : hasSec z then Φ (Classical.choose hz.2) (z 2) (invariantMap3 z) else 0
  have hF_reg_of_sec : ∀ {z : Fin 3 → Fin 4 → ℂ} (hz : z ∈ regLocus3 Ω) (g : SL2C × SL2C),
      spinorPhi g • (sectionMap3 (invariantMap3 z) 0 -
        sectionMap3 (invariantMap3 z) 1) = z 0 - z 1 →
      spinorPhi g • (sectionMap3 (invariantMap3 z) 1 -
        sectionMap3 (invariantMap3 z) 2) = z 1 - z 2 →
      F_reg z = Φ g (z 2) (invariantMap3 z) := by
    intro z hz g h01 h12
    have hex : hasSec z := ⟨hz, g, h01, h12⟩
    dsimp [F_reg]
    rw [dite_eq_left hex]
    have hg' := Classical.choose_spec hex.2
    exact h_full_stab (z 2) hz.1 (Classical.choose hex.2) g
      (hg'.1.trans h01.symm) (hg'.2.trans h12.symm)
  have hF_reg_diff : DifferentiableOn ℂ F_reg (regLocus3 Ω) := by
    intro z₀ hz₀
    obtain ⟨δ, hδ_pos, hB_sub, g_loc, hg_eq, hΦ_diff_loc⟩ := hΦ_reg_diff z₀ hz₀
    have h_ev : F_reg =ᶠ[𝓝 z₀] fun z => Φ (g_loc z) (z 2) (invariantMap3 z) := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hδ_pos) fun z hz => ?_
      exact hF_reg_of_sec (hB_sub hz) (g_loc z) (hg_eq z hz).1 (hg_eq z hz).2
    have h_at : DifferentiableAt ℂ (fun z => Φ (g_loc z) (z 2) (invariantMap3 z)) z₀ :=
      (hΦ_diff_loc z₀ (Metric.mem_ball_self hδ_pos)).differentiableAt
        (Metric.ball_mem_nhds z₀ hδ_pos)
    exact (h_at.congr_of_eventuallyEq h_ev).differentiableWithinAt
  obtain ⟨F, hF_diff, hF_eq_reg⟩ := extend_from_regLocus3 hΩ_open hΩ_cut hF_reg_diff
  refine ⟨F, hF_diff, ?_⟩
  have h_eq_regD : Set.EqOn F f (regLocus3 D) := by
    intro z hz
    have hzΩ : z ∈ regLocus3 Ω := ⟨hD_sub hz.1, hz.2⟩
    rw [hF_eq_reg hzΩ]
    obtain ⟨δ, hδ_pos, _, g_loc, _, _, hg_eq⟩ :=
      exists_local_section_at_regLocus3 hD_open hD_cut hz
    obtain ⟨h01, h12⟩ := hg_eq z (Metric.mem_ball_self hδ_pos)
    rw [hF_reg_of_sec hzΩ (g_loc z) h01 h12, hΦ_eq_D (g_loc z) (z 2) (invariantMap3 z) hz.1]
    congr 1
    ext i μ
    fin_cases i
    · have hz0 : z 0 - z 2 = (z 0 - z 1) + (z 1 - z 2) := by
        ext ν
        simp
      have hs0 : sectionMap3 (invariantMap3 z) 0 =
          (sectionMap3 (invariantMap3 z) 0 - sectionMap3 (invariantMap3 z) 1) +
          (sectionMap3 (invariantMap3 z) 1 - sectionMap3 (invariantMap3 z) 2) := by
        ext ν
        simp [sectionMap3_two]
      have h_act0 : spinorPhi (g_loc z) • sectionMap3 (invariantMap3 z) 0 = z 0 - z 2 := by
        change (spinorPhi (g_loc z)).val.val *ᵥ sectionMap3 (invariantMap3 z) 0 = z 0 - z 2
        rw [hs0, Matrix.mulVec_add]
        change spinorPhi (g_loc z) •
            (sectionMap3 (invariantMap3 z) 0 - sectionMap3 (invariantMap3 z) 1) +
            spinorPhi (g_loc z) •
            (sectionMap3 (invariantMap3 z) 1 - sectionMap3 (invariantMap3 z) 2) = z 0 - z 2
        rw [h01, h12, ← hz0]
      change (spinorPhi (g_loc z) • sectionMap3 (invariantMap3 z) 0) μ + z 2 μ = z 0 μ
      rw [h_act0]
      simp
    · have hs1 : sectionMap3 (invariantMap3 z) 1 =
          sectionMap3 (invariantMap3 z) 1 - sectionMap3 (invariantMap3 z) 2 := by
        ext ν
        simp [sectionMap3_two]
      have h_act1 : spinorPhi (g_loc z) • sectionMap3 (invariantMap3 z) 1 = z 1 - z 2 := by
        rw [hs1]
        exact h12
      change (spinorPhi (g_loc z) • sectionMap3 (invariantMap3 z) 1) μ + z 2 μ = z 1 μ
      rw [h_act1]
      simp
    · have hs2 : sectionMap3 (invariantMap3 z) 2 = 0 := sectionMap3_two _
      have h_act2 : spinorPhi (g_loc z) • sectionMap3 (invariantMap3 z) 2 = 0 := by
        change (spinorPhi (g_loc z)).val.val *ᵥ sectionMap3 (invariantMap3 z) 2 = 0
        rw [hs2, Matrix.mulVec_zero]
      change (spinorPhi (g_loc z) • sectionMap3 (invariantMap3 z) 2) μ + z 2 μ = z 2 μ
      rw [h_act2]
      simp
  have hD_pre_conn : IsConnected (invariantMap3 ⁻¹' D) :=
    isConnected_preimage_invariantMap3 hD_cut hD_conn
  have h_regD_ne : (regLocus3 D).Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hD_conn.nonempty
    exact ⟨sectionMap3 w₀, sectionMap3_mem_regLocus3 hD_cut hw₀⟩
  exact holomorphicExtension_unique (hD_open.preimage continuous_invariantMap3)
    hD_pre_conn.isPreconnected (isOpen_regLocus3 hD_open) h_regD_ne
    (fun _ hz => hz.1) (hF_diff.mono (Set.preimage_mono hD_sub)) hf h_eq_regD (fun _ _ => rfl)

private lemma differentiableOn_spinorAction {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {g : E → SL2C × SL2C} {v : E → Fin 4 → ℂ}
    (hg1 : ∀ a b : Fin 2,
      DifferentiableOn ℂ (fun x => ((g x).1 : Matrix (Fin 2) (Fin 2) ℂ) a b) S)
    (hg2 : ∀ a b : Fin 2,
      DifferentiableOn ℂ (fun x => ((g x).2 : Matrix (Fin 2) (Fin 2) ℂ) a b) S)
    (hv : DifferentiableOn ℂ v S) :
    DifferentiableOn ℂ (fun x => spinorPhi (g x) • v x) S := by
  refine differentiableOn_pi.mpr fun μ => ?_
  have h_eq : (fun x => (spinorPhi (g x) • v x) μ) =
      fun x => spinor_to_vec ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) μ := by
    ext x
    change (spinorPhi_matrix (g x).1 (g x).2 *ᵥ v x) μ = _
    rw [spinorPhi_matrix_mulVec]
    rfl
  rw [h_eq]
  have hv_c : ∀ ν : Fin 4, DifferentiableOn ℂ (fun x => v x ν) S :=
    fun ν => differentiableOn_pi.mp hv ν
  have hvec : ∀ a b : Fin 2, DifferentiableOn ℂ (fun x => vec_to_spinor (v x) a b) S :=
    fun a b => by
      have h_v : (fun x => vec_to_spinor (v x) a b) =
          fun x => v x 0 * sigma_0 a b + v x 1 * sigma_1 a b +
            v x 2 * sigma_2 a b + v x 3 * sigma_3 a b := rfl
      rw [h_v]
      exact ((((hv_c 0).mul_const _).add ((hv_c 1).mul_const _)).add
        ((hv_c 2).mul_const _)).add ((hv_c 3).mul_const _)
  have hAB : ∀ a b : Fin 2,
      DifferentiableOn ℂ (fun x => ((g x).1.1 * vec_to_spinor (v x)) a b) S :=
    fun a b => by
      have h_m : (fun x => ((g x).1.1 * vec_to_spinor (v x)) a b) =
          fun x => (g x).1.1 a 0 * vec_to_spinor (v x) 0 b +
            (g x).1.1 a 1 * vec_to_spinor (v x) 1 b := by
        ext x
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h_m]
      exact ((hg1 a 0).mul (hvec 0 b)).add ((hg1 a 1).mul (hvec 1 b))
  have hABC : ∀ a b : Fin 2,
      DifferentiableOn ℂ (fun x => ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) a b) S :=
    fun a b => by
      have h_m : (fun x => ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) a b) =
          fun x => ((g x).1.1 * vec_to_spinor (v x)) a 0 * (g x).2.1 b 0 +
            ((g x).1.1 * vec_to_spinor (v x)) a 1 * (g x).2.1 b 1 := by
        ext x
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h_m]
      exact ((hAB a 0).mul (hg2 b 0)).add ((hAB a 1).mul (hg2 b 1))
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by
    fin_cases μ <;> simp
  rcases hμ with rfl | rfl | rfl | rfl
  · have h_m : (fun x => spinor_to_vec ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 0) =
        fun x => ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 0 0 * (2 : ℂ)⁻¹ +
          ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 1 1 * (2 : ℂ)⁻¹ := by
      ext x
      simp [spinor_to_vec]
      ring
    rw [h_m]
    exact ((hABC 0 0).mul_const (2 : ℂ)⁻¹).add ((hABC 1 1).mul_const (2 : ℂ)⁻¹)
  · have h_m : (fun x => spinor_to_vec ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 1) =
        fun x => ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 0 1 * (2 : ℂ)⁻¹ +
          ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 1 0 * (2 : ℂ)⁻¹ := by
      ext x
      simp [spinor_to_vec]
      ring
    rw [h_m]
    exact ((hABC 0 1).mul_const (2 : ℂ)⁻¹).add ((hABC 1 0).mul_const (2 : ℂ)⁻¹)
  · have h_m : (fun x => spinor_to_vec ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 2) =
        fun x => (((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 0 1 -
          ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 1 0) * (Complex.I / 2) := by
      ext x
      simp [spinor_to_vec]
      ring
    rw [h_m]
    exact ((hABC 0 1).sub (hABC 1 0)).mul_const (Complex.I / 2)
  · have h_m : (fun x => spinor_to_vec ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 3) =
        fun x => ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 0 0 * (2 : ℂ)⁻¹ -
          ((g x).1.1 * vec_to_spinor (v x) * (g x).2.1ᵀ) 1 1 * (2 : ℂ)⁻¹ := by
      ext x
      simp [spinor_to_vec]
      ring
    rw [h_m]
    exact ((hABC 0 0).mul_const (2 : ℂ)⁻¹).sub ((hABC 1 1).mul_const (2 : ℂ)⁻¹)

private lemma preimage_hPhi_stab_diff
    {D Ω : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hD_cut : D ⊆ invariantCutDomain3)
    (hΩ_open : IsOpen Ω) (hΩ_cut : Ω ⊆ invariantCutDomain3)
    (hExt : IsHolomorphicExtensionDomainC D Ω)
    {f : (Fin 3 → Fin 4 → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (invariantMap3 ⁻¹' D))
    (g : SL2C × SL2C) (c : Fin 4 → ℂ) :
    DifferentiableOn ℂ
      (fun X : Fin 4 → ℂ =>
        if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
          extendHolomorphicC hExt
            (fun Y => f (fun i =>
              spinorPhi (g * stabG (X 3) (Fin.init X) hX) • sectionMap3 Y i + c))
            (Fin.init X)
        else 0)
      { X : Fin 4 → ℂ | Fin.init X ∈ Ω ∧ 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 } := by
  classical
  let P : Set (Fin 4 → ℂ) :=
    { X | Fin.init X ∈ Ω ∧ 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 }
  have h_init_cont : Continuous (Fin.init : (Fin 4 → ℂ) → (Fin 3 → ℂ)) :=
    continuous_pi fun i => continuous_apply i.castSucc
  have h_init_diff : Differentiable ℂ (Fin.init : (Fin 4 → ℂ) → (Fin 3 → ℂ)) :=
    differentiable_pi.mpr fun i => differentiable_apply i.castSucc
  have hP_open : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro X hX
    have h_pre : ((Fin.init : (Fin 4 → ℂ) → (Fin 3 → ℂ)) ⁻¹' Ω) ∈ 𝓝 X :=
      (hΩ_open.preimage h_init_cont).mem_nhds hX.1
    have h_ca : ContinuousAt
        (fun Y : Fin 4 → ℂ => 1 - (Y 3) ^ 2 * sectionDelta3 (Fin.init Y)) X :=
      ((differentiableAt_const 1).sub (((differentiable_apply (3 : Fin 4) X).pow 2).mul
        ((differentiableAt_sectionDelta3 (hΩ_cut hX.1 0)).comp X
          (h_init_diff X)))).continuousAt
    exact Filter.inter_mem h_pre (h_ca.preimage_mem_nhds (isOpen_ne.mem_nhds hX.2))
  let gStab : (Fin 4 → ℂ) → SL2C × SL2C := fun X =>
    if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
      g * stabG (X 3) (Fin.init X) hX
    else 1
  have hP_diff_d : DifferentiableOn ℂ
      (fun X : Fin 4 → ℂ => 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X)) P := fun X hX =>
    ((differentiableAt_const 1).sub (((differentiable_apply (3 : Fin 4) X).pow 2).mul
      ((differentiableAt_sectionDelta3 (hΩ_cut hX.1 0)).comp X
        (h_init_diff X)))).differentiableWithinAt
  have hΔ_diff : DifferentiableOn ℂ
      (fun X : Fin 4 → ℂ => sectionDelta3 (Fin.init X)) P := fun X hX =>
    ((differentiableAt_sectionDelta3 (hΩ_cut hX.1 0)).comp X
      (h_init_diff X)).differentiableWithinAt
  have hx3_diff : DifferentiableOn ℂ (fun X : Fin 4 → ℂ => X 3) P :=
    (differentiable_apply (3 : Fin 4)).differentiableOn
  have hd_inv : DifferentiableOn ℂ
      (fun X : Fin 4 → ℂ => (1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X))⁻¹) P :=
    fun X hX => ((hP_diff_d X hX).differentiableAt (hP_open.mem_nhds hX)).inv
      hX.2 |>.differentiableWithinAt
  have h_stab1 : ∀ a b : Fin 2, DifferentiableOn ℂ
      (fun X : Fin 4 → ℂ =>
        if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
          ((stabG (X 3) (Fin.init X) hX).1 : Matrix (Fin 2) (Fin 2) ℂ) a b
        else 0) P := by
    intro a b
    let num_fn : (Fin 4 → ℂ) → ℂ := match a, b with
      | 0, 0 => fun X => 1 + (X 3) ^ 2 * sectionDelta3 (Fin.init X)
      | 0, 1 => fun X => 2 * X 3 * sectionDelta3 (Fin.init X)
      | 1, 0 => fun X => 2 * X 3
      | 1, 1 => fun X => 1 + (X 3) ^ 2 * sectionDelta3 (Fin.init X)
    have hnum_diff : DifferentiableOn ℂ num_fn P := by
      rcases m6_fin2_cases a with rfl | rfl <;> rcases m6_fin2_cases b with rfl | rfl
      · exact (differentiableOn_const 1).add ((hx3_diff.pow 2).mul hΔ_diff)
      · exact ((differentiableOn_const 2).mul hx3_diff).mul hΔ_diff
      · exact (differentiableOn_const 2).mul hx3_diff
      · exact (differentiableOn_const 1).add ((hx3_diff.pow 2).mul hΔ_diff)
    refine (hnum_diff.mul hd_inv).congr fun X hX => ?_
    rw [dite_eq_left hX.2]
    dsimp [stabG, stabU, stabU_mat, num_fn]
    rcases m6_fin2_cases a with rfl | rfl <;> rcases m6_fin2_cases b with rfl | rfl <;>
      simp [div_eq_mul_inv]
  have h_stab2 : ∀ a b : Fin 2, DifferentiableOn ℂ
      (fun X : Fin 4 → ℂ =>
        if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
          ((stabG (X 3) (Fin.init X) hX).2 : Matrix (Fin 2) (Fin 2) ℂ) a b
        else 0) P := by
    intro a b
    have h_eq : Set.EqOn
        (fun X : Fin 4 → ℂ =>
          if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
            ((stabG (X 3) (Fin.init X) hX).2 : Matrix (Fin 2) (Fin 2) ℂ) a b
          else 0)
        (fun X => match a, b with
          | 0, 0 => if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
              ((stabG (X 3) (Fin.init X) hX).1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 else 0
          | 0, 1 => -(if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
              ((stabG (X 3) (Fin.init X) hX).1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 else 0)
          | 1, 0 => -(if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
              ((stabG (X 3) (Fin.init X) hX).1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 else 0)
          | 1, 1 => if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
              ((stabG (X 3) (Fin.init X) hX).1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 else 0)
        P := by
      intro X hX
      rcases m6_fin2_cases a with rfl | rfl <;> rcases m6_fin2_cases b with rfl | rfl <;>
        simp only [dite_eq_left hX.2, stabG, sl2cInvT_coe] <;> simp
    refine DifferentiableOn.congr ?_ h_eq
    rcases m6_fin2_cases a with rfl | rfl <;> rcases m6_fin2_cases b with rfl | rfl
    · exact h_stab1 1 1
    · exact (h_stab1 1 0).neg
    · exact (h_stab1 0 1).neg
    · exact h_stab1 0 0
  have hgStab1 : ∀ a b : Fin 2, DifferentiableOn ℂ
      (fun X => ((gStab X).1 : Matrix (Fin 2) (Fin 2) ℂ) a b) P := by
    intro a b
    have h_eq : Set.EqOn (fun X => ((gStab X).1 : Matrix (Fin 2) (Fin 2) ℂ) a b)
        (fun X => (g.1.1 a 0 * (if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
            ((stabG (X 3) (Fin.init X) hX).1 : Matrix (Fin 2) (Fin 2) ℂ) 0 b else 0)) +
          (g.1.1 a 1 * (if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
            ((stabG (X 3) (Fin.init X) hX).1 : Matrix (Fin 2) (Fin 2) ℂ) 1 b else 0))) P := by
      intro X hX
      dsimp [gStab]
      simp only [dite_eq_left hX.2]
      change (g.1.1 * (stabG (X 3) (Fin.init X) hX.2).1) a b = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact (((differentiableOn_const _).mul (h_stab1 0 b)).add
      ((differentiableOn_const _).mul (h_stab1 1 b))).congr h_eq
  have hgStab2 : ∀ a b : Fin 2, DifferentiableOn ℂ
      (fun X => ((gStab X).2 : Matrix (Fin 2) (Fin 2) ℂ) a b) P := by
    intro a b
    have h_eq : Set.EqOn (fun X => ((gStab X).2 : Matrix (Fin 2) (Fin 2) ℂ) a b)
        (fun X => (g.2.1 a 0 * (if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
            ((stabG (X 3) (Fin.init X) hX).2 : Matrix (Fin 2) (Fin 2) ℂ) 0 b else 0)) +
          (g.2.1 a 1 * (if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
            ((stabG (X 3) (Fin.init X) hX).2 : Matrix (Fin 2) (Fin 2) ℂ) 1 b else 0))) P := by
      intro X hX
      dsimp [gStab]
      simp only [dite_eq_left hX.2]
      change (g.2.1 * (stabG (X 3) (Fin.init X) hX.2).2) a b = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact (((differentiableOn_const _).mul (h_stab2 0 b)).add
      ((differentiableOn_const _).mul (h_stab2 1 b))).congr h_eq
  let ψ : (Fin 4 → ℂ) → (Fin 3 → ℂ) → ℂ := fun X W =>
    f (fun i => spinorPhi (gStab X) • sectionMap3 W i + c)
  have hψ_diff : DifferentiableOn ℂ (Function.uncurry ψ) (P ×ˢ D) := by
    have h_map : Set.MapsTo
        (fun p : (Fin 4 → ℂ) × (Fin 3 → ℂ) =>
          fun i => spinorPhi (gStab p.1) • sectionMap3 p.2 i + c)
        (P ×ˢ D) (invariantMap3 ⁻¹' D) := by
      intro p hp
      change invariantMap3 (fun i => spinorPhi (gStab p.1) • sectionMap3 p.2 i + c) ∈ D
      have h_sm : (fun i => spinorPhi (gStab p.1) • sectionMap3 p.2 i) =
          spinorPhi (gStab p.1) • sectionMap3 p.2 := rfl
      rw [invariantMap3_add_const, h_sm, invariantMap3_lorentz_invariant,
        invariantMap3_sectionMap3 (hD_cut hp.2)]
      exact hp.2
    have h_arg : DifferentiableOn ℂ
        (fun p : (Fin 4 → ℂ) × (Fin 3 → ℂ) =>
          fun i => spinorPhi (gStab p.1) • sectionMap3 p.2 i + c)
        (P ×ˢ D) := by
      refine differentiableOn_pi.mpr fun i => ?_
      have h_snd : Set.MapsTo Prod.snd (P ×ˢ D) D := fun _ hp => hp.2
      have h_sec : DifferentiableOn ℂ
          (fun p : (Fin 4 → ℂ) × (Fin 3 → ℂ) => sectionMap3 p.2 i) (P ×ˢ D) :=
        differentiableOn_pi.mp ((differentiableOn_sectionMap3.mono hD_cut).comp
          differentiable_snd.differentiableOn h_snd) i
      have hg1_p : ∀ a b : Fin 2, DifferentiableOn ℂ
          (fun p : (Fin 4 → ℂ) × (Fin 3 → ℂ) =>
            ((gStab p.1).1 : Matrix (Fin 2) (Fin 2) ℂ) a b) (P ×ˢ D) := fun a b =>
        (hgStab1 a b).comp differentiable_fst.differentiableOn
          fun (_ : (Fin 4 → ℂ) × (Fin 3 → ℂ)) hp => hp.1
      have hg2_p : ∀ a b : Fin 2, DifferentiableOn ℂ
          (fun p : (Fin 4 → ℂ) × (Fin 3 → ℂ) =>
            ((gStab p.1).2 : Matrix (Fin 2) (Fin 2) ℂ) a b) (P ×ˢ D) := fun a b =>
        (hgStab2 a b).comp differentiable_fst.differentiableOn
          fun (_ : (Fin 4 → ℂ) × (Fin 3 → ℂ)) hp => hp.1
      exact (differentiableOn_spinorAction hg1_p hg2_p h_sec).add
        (differentiableOn_const _)
    exact hf.comp h_arg h_map
  have hψ_fderiv : ContinuousOn (fderiv ℂ (Function.uncurry ψ)) (P ×ˢ D) :=
    continuousOn_fderiv_of_differentiableOn_fin_prod (hP_open.prod hD_open) hψ_diff
  let Φ_prod : (Fin 4 → ℂ) × (Fin 3 → ℂ) → ℂ :=
    Function.uncurry fun X W => extendHolomorphicC hExt (ψ X) W
  have h_ext_prod : DifferentiableOn ℂ Φ_prod (P ×ˢ Ω) :=
    differentiableOn_parameterized_extensionC hP_open hD_open hD_conn.nonempty hExt
      hψ_diff hψ_fderiv
  have h_map_prod : DifferentiableOn ℂ (fun X : Fin 4 → ℂ => (X, Fin.init X)) P :=
    ((differentiable_id : Differentiable ℂ (fun X : Fin 4 → ℂ => X)).prodMk
      h_init_diff).differentiableOn
  have h_comp : DifferentiableOn ℂ (Φ_prod ∘ fun X : Fin 4 → ℂ => (X, Fin.init X)) P :=
    h_ext_prod.comp h_map_prod fun X hX => ⟨hX, hX.1⟩
  refine h_comp.congr fun X hX => ?_
  dsimp only [Function.comp_apply, Φ_prod, Function.uncurry_apply_pair]
  rw [dite_eq_left hX.2]
  have hg_eq : gStab X = g * stabG (X 3) (Fin.init X) hX.2 := dite_eq_left hX.2
  dsimp [ψ]
  rw [hg_eq]

theorem isHolomorphicExtensionDomain_preimage_of_isHolomorphicExtensionDomainC
    {D Ω : Set (Fin 3 → ℂ)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hD_cut : D ⊆ invariantCutDomain3)
    (hΩ_cut : Ω ⊆ invariantCutDomain3)
    (hExt : IsHolomorphicExtensionDomainC D Ω) :
    IsHolomorphicExtensionDomain (invariantMap3 ⁻¹' D) (invariantMap3 ⁻¹' Ω) := by
  have hΩ_open : IsOpen Ω := hExt.1
  have hΩ_conn : IsConnected Ω := hExt.2.1
  have hD_sub : D ⊆ Ω := hExt.2.2.1
  refine ⟨hΩ_open.preimage continuous_invariantMap3,
    isConnected_preimage_invariantMap3 hΩ_cut hΩ_conn,
    Set.preimage_mono hD_sub, fun f hf => ?_⟩
  let Φ : (SL2C × SL2C) → (Fin 4 → ℂ) → (Fin 3 → ℂ) → ℂ := fun g c W =>
    extendHolomorphicC hExt (fun X => f (fun i => spinorPhi g • sectionMap3 X i + c)) W
  have hfg_diff : ∀ g c, DifferentiableOn ℂ
      (fun X => f (fun i => spinorPhi g • sectionMap3 X i + c)) D := by
    intro g c
    have h_map : Set.MapsTo (fun X => fun i => spinorPhi g • sectionMap3 X i + c)
        D (invariantMap3 ⁻¹' D) := by
      intro X hX
      change invariantMap3 (fun i => spinorPhi g • sectionMap3 X i + c) ∈ D
      have h_sm : (fun i => spinorPhi g • sectionMap3 X i) = spinorPhi g • sectionMap3 X := rfl
      rw [invariantMap3_add_const, h_sm, invariantMap3_lorentz_invariant,
        invariantMap3_sectionMap3 (hD_cut hX)]
      exact hX
    have h_arg : DifferentiableOn ℂ
        (fun X => fun i => spinorPhi g • sectionMap3 X i + c) D := by
      refine differentiableOn_pi.mpr fun i => ?_
      have h_sec : DifferentiableOn ℂ (fun X => sectionMap3 X i) D :=
        differentiableOn_pi.mp (differentiableOn_sectionMap3.mono hD_cut) i
      exact (differentiableOn_spinorAction
        (fun _ _ => differentiableOn_const _) (fun _ _ => differentiableOn_const _)
        h_sec).add (differentiableOn_const _)
    exact hf.comp h_arg h_map
  have hΦ_eq_D : ∀ g c, ∀ W ∈ D,
      Φ g c W = f (fun i => spinorPhi g • sectionMap3 W i + c) :=
    fun g c _ hW => extendHolomorphicC_eqOn hExt (hfg_diff g c) hW
  have hΦ_W_diff : ∀ g c, DifferentiableOn ℂ (Φ g c) Ω :=
    fun g c => extendHolomorphicC_differentiableOn hExt (hfg_diff g c)
  have hΦ_stab_diff : ∀ g c, DifferentiableOn ℂ
      (fun X : Fin 4 → ℂ =>
        if hX : 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 then
          Φ (g * stabG (X 3) (Fin.init X) hX) c (Fin.init X)
        else 0)
      { X : Fin 4 → ℂ | Fin.init X ∈ Ω ∧ 1 - (X 3) ^ 2 * sectionDelta3 (Fin.init X) ≠ 0 } :=
    fun g c => preimage_hPhi_stab_diff hD_open hD_conn hD_cut hΩ_open hΩ_cut hExt hf g c
  have hΦ_reg_diff : ∀ z₀ ∈ regLocus3 Ω, ∃ δ > 0, Metric.ball z₀ δ ⊆ regLocus3 Ω ∧
      ∃ g_loc : (Fin 3 → Fin 4 → ℂ) → SL2C × SL2C,
        (∀ z ∈ Metric.ball z₀ δ,
          spinorPhi (g_loc z) • (sectionMap3 (invariantMap3 z) 0 -
            sectionMap3 (invariantMap3 z) 1) = z 0 - z 1 ∧
          spinorPhi (g_loc z) • (sectionMap3 (invariantMap3 z) 1 -
            sectionMap3 (invariantMap3 z) 2) = z 1 - z 2) ∧
        DifferentiableOn ℂ (fun z => Φ (g_loc z) (z 2) (invariantMap3 z))
          (Metric.ball z₀ δ) := by
    intro z₀ hz₀
    obtain ⟨δ, hδ_pos, hB_sub, g_loc, hg1_diff, hg2_diff, hg_eq⟩ :=
      exists_local_section_at_regLocus3 hΩ_open hΩ_cut hz₀
    refine ⟨δ, hδ_pos, hB_sub, g_loc, hg_eq, ?_⟩
    let P : Set (Fin 3 → Fin 4 → ℂ) := Metric.ball z₀ δ
    let ψ : (Fin 3 → Fin 4 → ℂ) → (Fin 3 → ℂ) → ℂ := fun z W =>
      f (fun i => spinorPhi (g_loc z) • sectionMap3 W i + z 2)
    have hψ_diff : DifferentiableOn ℂ (Function.uncurry ψ) (P ×ˢ D) := by
      have h_map : Set.MapsTo
          (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin 3 → ℂ) =>
            fun i => spinorPhi (g_loc p.1) • sectionMap3 p.2 i + p.1 2)
          (P ×ˢ D) (invariantMap3 ⁻¹' D) := by
        intro p hp
        change invariantMap3 (fun i => spinorPhi (g_loc p.1) • sectionMap3 p.2 i + p.1 2) ∈ D
        have h_sm : (fun i => spinorPhi (g_loc p.1) • sectionMap3 p.2 i) =
            spinorPhi (g_loc p.1) • sectionMap3 p.2 := rfl
        rw [invariantMap3_add_const, h_sm, invariantMap3_lorentz_invariant,
          invariantMap3_sectionMap3 (hD_cut hp.2)]
        exact hp.2
      have h_arg : DifferentiableOn ℂ
          (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin 3 → ℂ) =>
            fun i => spinorPhi (g_loc p.1) • sectionMap3 p.2 i + p.1 2)
          (P ×ˢ D) := by
        refine differentiableOn_pi.mpr fun i => ?_
        have h_snd : Set.MapsTo Prod.snd (P ×ˢ D) D := fun _ hp => hp.2
        have h_sec : DifferentiableOn ℂ
            (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin 3 → ℂ) => sectionMap3 p.2 i) (P ×ˢ D) :=
          differentiableOn_pi.mp ((differentiableOn_sectionMap3.mono hD_cut).comp
            differentiable_snd.differentiableOn h_snd) i
        have hg1_p : ∀ a b : Fin 2, DifferentiableOn ℂ
            (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin 3 → ℂ) =>
              ((g_loc p.1).1 : Matrix (Fin 2) (Fin 2) ℂ) a b) (P ×ˢ D) := fun a b =>
          (hg1_diff a b).comp differentiable_fst.differentiableOn
            fun (_ : (Fin 3 → Fin 4 → ℂ) × (Fin 3 → ℂ)) hp => hp.1
        have hg2_p : ∀ a b : Fin 2, DifferentiableOn ℂ
            (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin 3 → ℂ) =>
              ((g_loc p.1).2 : Matrix (Fin 2) (Fin 2) ℂ) a b) (P ×ˢ D) := fun a b =>
          (hg2_diff a b).comp differentiable_fst.differentiableOn
            fun (_ : (Fin 3 → Fin 4 → ℂ) × (Fin 3 → ℂ)) hp => hp.1
        have hz2_p : DifferentiableOn ℂ
            (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin 3 → ℂ) => p.1 2) (P ×ˢ D) :=
          differentiableOn_pi.mp
            (differentiable_fst : Differentiable ℂ
              (fun p : (Fin 3 → Fin 4 → ℂ) × (Fin 3 → ℂ) => p.1)).differentiableOn (2 : Fin 3)
        exact (differentiableOn_spinorAction hg1_p hg2_p h_sec).add hz2_p
      exact hf.comp h_arg h_map
    have hψ_fderiv : ContinuousOn (fderiv ℂ (Function.uncurry ψ)) (P ×ˢ D) :=
      continuousOn_fderiv_of_differentiableOn_cfg_prod
        ((Metric.isOpen_ball : IsOpen P).prod hD_open) hψ_diff
    let Φ_reg : (Fin 3 → Fin 4 → ℂ) × (Fin 3 → ℂ) → ℂ :=
      Function.uncurry fun z W => extendHolomorphicC hExt (ψ z) W
    have h_ext_prod : DifferentiableOn ℂ Φ_reg (P ×ˢ Ω) :=
      differentiableOn_parameterized_extensionC Metric.isOpen_ball hD_open hD_conn.nonempty
        hExt hψ_diff hψ_fderiv
    have h_map_reg : DifferentiableOn ℂ
        (fun z : Fin 3 → Fin 4 → ℂ => (z, invariantMap3 z)) P :=
      ((differentiable_id : Differentiable ℂ (fun z : Fin 3 → Fin 4 → ℂ => z)).prodMk
        differentiable_invariantMap3).differentiableOn
    have h_comp : DifferentiableOn ℂ
        (Φ_reg ∘ fun z : Fin 3 → Fin 4 → ℂ => (z, invariantMap3 z)) P :=
      h_ext_prod.comp h_map_reg fun z hz => ⟨hz, (hB_sub hz).1⟩
    exact h_comp.congr fun z _ => rfl
  exact lift_extension_operator_to_cfg3 hD_open hD_conn hD_cut hΩ_open hΩ_conn hΩ_cut hD_sub
    f hf Φ hΦ_eq_D hΦ_W_diff hΦ_stab_diff hΦ_reg_diff

theorem isHolomorphicExtensionDomain_permutedExtendedTube3_preimage_kw58Domain3 :
    IsHolomorphicExtensionDomain (permutedExtendedTube 3) (invariantMap3 ⁻¹' kw58Domain3) := by
  rw [permutedExtendedTube_three_eq_preimage_invariantPermutedTube3]
  exact isHolomorphicExtensionDomain_preimage_of_isHolomorphicExtensionDomainC
    isOpen_invariantPermutedTube3 isConnected_invariantPermutedTube3
    invariantPermutedTube3_subset_invariantCutDomain3
    kw58Domain3_subset_invariantCutDomain3
    isHolomorphicExtensionDomainC_invariantPermutedTube3_kw58Domain3

theorem riemannEnvelope_three_univalent_eq_preimage_kw58Domain3
    (H : RiemannHolomorphicExtension (permutedExtendedTube 3))
    (hUniv : IsRiemannEnvelopeOfHolomorphy (permutedExtendedTube 3) H) :
    Function.Injective H.domain.proj ∧
      Set.range H.domain.proj = invariantMap3 ⁻¹' kw58Domain3 ∧
      Nonempty (@Homeomorph H.domain.carrier (invariantMap3 ⁻¹' kw58Domain3) H.domain.top _) := by
  obtain ⟨hinj, hrange⟩ :=
    (isHolomorphicExtensionDomain_preimage_kw58Domain3_iff_riemannUnivalent H hUniv).mp
      isHolomorphicExtensionDomain_permutedExtendedTube3_preimage_kw58Domain3
  have hhomeo := (univalent_range_of_injective_proj H hUniv hinj).2.2
  rw [hrange] at hhomeo
  exact ⟨hinj, hrange, hhomeo⟩

theorem m6_threePoint_configEnvelope_unique_maximal :
    ∀ Ω : Set (Fin 3 → Fin 4 → ℂ),
      IsHolomorphicExtensionDomain (permutedExtendedTube 3) Ω →
      IsDomainOfHolomorphy Ω → Ω = invariantMap3 ⁻¹' kw58Domain3 := by
  intro Ω hΩ hHol
  have hΩ_sub : Ω ⊆ invariantMap3 ⁻¹' kw58Domain3 :=
    holomorphicExtension_permutedExtendedTube_subset_preimage_kw58Domain3 hΩ
  have h_ext_kw := isHolomorphicExtensionDomain_permutedExtendedTube3_preimage_kw58Domain3
  have hΩ_kw : IsHolomorphicExtensionDomain Ω (invariantMap3 ⁻¹' kw58Domain3) := by
    refine ⟨h_ext_kw.1, h_ext_kw.2.1, hΩ_sub, fun f hf => ?_⟩
    obtain ⟨F, hF_diff, hF_eq⟩ := h_ext_kw.2.2.2 f (hf.mono hΩ.2.2.1)
    refine ⟨F, hF_diff, ?_⟩
    exact holomorphicExtension_unique hΩ.1 hΩ.2.1.isPreconnected
      (isOpen_permutedExtendedTube 3) (isConnected_permutedExtendedTube 3).nonempty hΩ.2.2.1
      (hF_diff.mono hΩ_sub) hf hF_eq (fun _ _ => rfl)
  exact (hHol.2.2 (invariantMap3 ⁻¹' kw58Domain3) hΩ_kw).symm

end

end QFT
